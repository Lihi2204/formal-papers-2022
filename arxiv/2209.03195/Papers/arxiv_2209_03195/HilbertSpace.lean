module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simion Breaz, Cristian Rafiliu,
   "Decompositions of matrices by using commutators", arXiv:2209.03195 (v1),
   https://arxiv.org/abs/2209.03195. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2209_03195.MatrixCommutator

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.lpHolder
import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Polynomial and Automorphism Decompositions of Operators on Infinite-Dimensional Hilbert Spaces

This module formalizes Section 3.1 (*Infinite dimensional (complex) Hilbert spaces*) of Simion
Breaz and Cristian Rafiliu, *Decompositions of matrices by using commutators*
(`arXiv:2209.03195v1`), entirely under standard Lean axioms without separability restrictions or
external pillar axioms.

Starting from the unilateral shift realization of block-compressed operators on
`lp (fun _ : ℕ ↦ K) 2` as single commutators, we prove Halmos's commutator theorem that every
bounded linear operator `T : H →L[ℂ] H` on an arbitrary infinite-dimensional complex Hilbert space
`H` is a sum of two commutators (`Papers.arxiv_2209_03195.IsSumOfCommutators 2 T`). Using
Hilbert-basis reindexing to establish a `ℂ`-algebra isomorphism
`(H →L[ℂ] H) ≃ₐ[ℂ] Matrix (Fin 3) (Fin 3) (H →L[ℂ] H)` and combining two applications of
`Papers.arxiv_2209_03195.exists_triangular_add_decomp_of_trace` over `ℂ`, we prove that every
`B : H →L[ℂ] H` decomposes as a sum of four bounded linear operators annihilated by any four
prescribed degree-`3` complex polynomials, and deduce both the four-term cube-zero nilpotent
decomposition and the four-term decomposition into continuous linear automorphisms (`H ≃L[ℂ] H`) of
exact multiplicative order `3`.

## Main declarations

- `Papers.arxiv_2209_03195.isCommutator_of_eq_starProjection_mul`: every bounded operator `M`
  supported on a closed subspace `W` (`M = P * M * P` for `P = W.starProjection`) with
  `¬ FiniteDimensional ℂ Wᗮ` and `Nonempty (W ≃ₗᵢ[ℂ] Wᗮ)` is a commutator in `H →L[ℂ] H`.
- `Papers.arxiv_2209_03195.isSumOfCommutators_two`: Halmos's theorem that every bounded linear
  operator on an infinite-dimensional complex Hilbert space is a sum of two commutators.
- `Papers.arxiv_2209_03195.piLpMatrixAlgEquiv`: canonical `ℂ`-algebra equivalence between
  bounded linear endomorphisms of `PiLp 2 (fun _ : ι ↦ H)` and `Matrix ι ι (H →L[ℂ] H)` for finite
  `ι`.
- `Papers.arxiv_2209_03195.hilbertPiLpThreeEquiv`,
  `Papers.arxiv_2209_03195.algEquivMatrixThree`: linear isometric equivalence
  `H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 3 ↦ H)` and induced `ℂ`-algebra equivalence
  `(H →L[ℂ] H) ≃ₐ[ℂ] Matrix (Fin 3) (Fin 3) (H →L[ℂ] H)` for infinite-dimensional `H`.
- `Papers.arxiv_2209_03195.exists_four_add_aeval_eq_zero_of_degree_eq_three`,
  `Papers.arxiv_2209_03195.exists_four_add_aeval_eq_zero_of_natDegree_eq_three`: four-term complex
  cubic polynomial decomposition of any bounded linear operator on an infinite-dimensional complex
  Hilbert space.
- `Papers.arxiv_2209_03195.exists_four_add_pow_three_eq_zero`,
  `Papers.arxiv_2209_03195.exists_four_aut_orderOf_eq_three_add_eq`,
  `Papers.arxiv_2209_03195.exists_four_pow_three_eq_zero_and_aut_orderOf_eq_three`: decomposition
  of every `A : H →L[ℂ] H` into four cube-zero operators and into four continuous linear
  automorphisms of exact multiplicative order `3`.
- `Papers.arxiv_2209_03195.not_finiteDimensional_nat_complex`,
  `Papers.arxiv_2209_03195.not_isCommutator_one_nat_complex`,
  `Papers.arxiv_2209_03195.exists_noncomm_witness_hilbert_decompositions`: intended-domain
  infinite-dimensionality, Wintner–Wielandt single-commutator sharpness, and joint non-vacuity
  witnesses on `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`).

## Source correspondence

- `main.tex`, Section 3.1 (lines 261–283):
  - Proof ingredients on line 271 (Halmos sum-of-two-commutators theorem and `B(H) ≅ B(H)₃`):
    `Papers.arxiv_2209_03195.isCommutator_of_eq_starProjection_mul`,
    `Papers.arxiv_2209_03195.isSumOfCommutators_two`,
    `Papers.arxiv_2209_03195.piLpMatrixAlgEquiv`,
    `Papers.arxiv_2209_03195.hilbertPiLpThreeEquiv`,
    `Papers.arxiv_2209_03195.algEquivMatrixThree`.
  - `\label{prop:hilbert-dec}` (lines 265–278):
    `Papers.arxiv_2209_03195.exists_four_add_aeval_eq_zero_of_degree_eq_three`,
    `Papers.arxiv_2209_03195.exists_four_add_aeval_eq_zero_of_natDegree_eq_three`.
  - Unlabelled Corollary in Section 3.1 (lines 280–282):
    `Papers.arxiv_2209_03195.exists_four_add_pow_three_eq_zero`,
    `Papers.arxiv_2209_03195.exists_four_aut_orderOf_eq_three_add_eq`,
    `Papers.arxiv_2209_03195.exists_four_pow_three_eq_zero_and_aut_orderOf_eq_three`.

## Formalization Notes

None in Section 3.1.
-/

namespace Papers.arxiv_2209_03195

public section

open scoped ENNReal InnerProductSpace Cardinal
open ContinuousLinearMap

/-! ### 1. Unilateral-shift commutator realization on `lp (fun _ : ℕ ↦ K) 2` -/

section UnilateralShiftNorm

variable {K : Type*} [NormedAddCommGroup K]

private def lpFwdFun (c : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => c n

private lemma hasSum_lpFwdFun (c : lp (fun _ : ℕ ↦ K) 2) :
    HasSum (fun n : ℕ ↦ ‖lpFwdFun c n‖ ^ (2 : ℝ≥0∞).toReal) (‖c‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hc := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
  refine (Nat.succ_injective.hasSum_iff ?_).1 ?_
  · rintro (_ | n) hn
    · simp [lpFwdFun]
    · exact (hn ⟨n, rfl⟩).elim
  · convert hc using 1
    ext n
    rfl

private noncomputable def lpBwdVec (c : lp (fun _ : ℕ ↦ K) 2) : lp (fun _ : ℕ ↦ K) 2 :=
  ⟨fun n ↦ c (n + 1),
    memℓp_gen (((lp.memℓp c).summable (by norm_num)).comp_injective Nat.succ_injective)⟩

private lemma norm_sq_lpBwdVec_add (c : lp (fun _ : ℕ ↦ K) 2) :
    ‖c 0‖ ^ 2 + ‖lpBwdVec c‖ ^ 2 = ‖c‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := ((lp.memℓp c).summable hp).tsum_eq_zero_add
  have hL := lp.norm_rpow_eq_tsum hp (lpBwdVec c)
  have hC := lp.norm_rpow_eq_tsum hp c
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simp only [htwo, Real.rpow_natCast] at hsum hL hC
  rw [hC, hL]
  exact hsum.symm

private lemma norm_lpBwdVec_le (c : lp (fun _ : ℕ ↦ K) 2) : ‖lpBwdVec c‖ ≤ ‖c‖ := by
  have hsq : ‖lpBwdVec c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    have h0 : 0 ≤ ‖c 0‖ ^ 2 := sq_nonneg _
    linarith [norm_sq_lpBwdVec_add c]
  nlinarith [norm_nonneg (lpBwdVec c), norm_nonneg c]

end UnilateralShiftNorm

section UnilateralShiftCommutator

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

private noncomputable def lpFwdIsometry :
    lp (fun _ : ℕ ↦ K) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ K) 2 where
  toFun c := ⟨lpFwdFun c, memℓp_gen ⟨_, hasSum_lpFwdFun c⟩⟩
  map_add' c d := lp.ext <| funext fun n ↦ by
    cases n with
    | zero => exact (add_zero 0).symm
    | succ m => rfl
  map_smul' a c := lp.ext <| funext fun n ↦ by
    cases n with
    | zero => exact (smul_zero a).symm
    | succ m => rfl
  norm_map' c :=
    (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
      (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp
        ((lp.hasSum_norm (by norm_num)
          (⟨lpFwdFun c, memℓp_gen ⟨_, hasSum_lpFwdFun c⟩⟩ : lp (fun _ : ℕ ↦ K) 2)).unique
            (hasSum_lpFwdFun c))

private noncomputable def lpFwdShift : lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2 :=
  lpFwdIsometry.toContinuousLinearMap

private lemma lpFwdShift_apply_zero (c : lp (fun _ : ℕ ↦ K) 2) : lpFwdShift c 0 = 0 := rfl

private lemma lpFwdShift_apply_succ (c : lp (fun _ : ℕ ↦ K) 2) (n : ℕ) :
    lpFwdShift c (n + 1) = c n := rfl

private noncomputable def lpBwdShift : lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2 :=
  LinearMap.mkContinuous
    { toFun := lpBwdVec
      map_add' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl }
    1 (fun c ↦ by simpa using norm_lpBwdVec_le c)

private lemma lpBwdShift_apply (c : lp (fun _ : ℕ ↦ K) 2) (n : ℕ) :
    lpBwdShift c n = c (n + 1) := rfl

private noncomputable def lpDiagOp (Q : K →L[ℂ] K) :
    lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2 :=
  lp.mapCLM 2 (fun _ : ℕ ↦ Q) (norm_nonneg Q) (fun _ ↦ le_rfl)

private lemma lpDiagOp_apply (Q : K →L[ℂ] K) (c : lp (fun _ : ℕ ↦ K) 2) (n : ℕ) :
    lpDiagOp Q c n = Q (c n) := rfl

private noncomputable def lpConsEquiv :
    WithLp 2 (K × lp (fun _ : ℕ ↦ K) 2) ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ K) 2 where
  toFun p := lp.single 2 0 p.fst + lpFwdShift p.snd
  invFun c := WithLp.toLp 2 (c 0, lpBwdShift c)
  left_inv p := by
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ (lp.ext <| funext fun n ↦ ?_)
    · simp [lpFwdShift_apply_zero]
    · simp [lpBwdShift_apply, lpFwdShift_apply_succ, lp.single_apply]
  right_inv c := lp.ext <| funext fun n ↦ by
    cases n with
    | zero => simp [lpFwdShift_apply_zero]
    | succ m => simp [lpFwdShift_apply_succ, lpBwdShift_apply, lp.single_apply]
  map_add' p q := lp.ext <| funext fun n ↦ by
    cases n with
    | zero => simp [lpFwdShift_apply_zero, add_comm, add_left_comm, add_assoc]
    | succ m => simp [lpFwdShift_apply_succ, lp.single_apply, add_comm, add_left_comm, add_assoc]
  map_smul' a p := lp.ext <| funext fun n ↦ by
    cases n <;> simp
  norm_map' p := by
    dsimp only
    set c : lp (fun _ : ℕ ↦ K) 2 := lp.single 2 0 p.fst + lpFwdShift p.snd
    have hc0 : c 0 = p.fst := by simp [c, lpFwdShift_apply_zero]
    have hcb : lpBwdVec c = p.snd := lp.ext <| funext fun n ↦ by
      change c (n + 1) = p.snd n
      simp [c, lpFwdShift_apply_succ, lp.single_apply]
    have hsq : ‖c‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [← norm_sq_lpBwdVec_add c, hc0, hcb, WithLp.prod_norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg c) (norm_nonneg p)).mp hsq

private lemma isCommutator_withLpProdMap_zero (Q : K →L[ℂ] K) :
    IsCommutator
      (Q.withLpProdMap 2 (0 : lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2)) := by
  let B := lpBwdShift (K := K)
  let Y := lpFwdShift (K := K) * lpDiagOp Q
  let e : (WithLp 2 (K × lp (fun _ : ℕ ↦ K) 2) →L[ℂ] WithLp 2 (K × lp (fun _ : ℕ ↦ K) 2)) ≃ₐ[ℂ]
      (lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2) :=
    (lpConsEquiv (K := K)).toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv
  have hcomm : e.toRingEquiv
      (Q.withLpProdMap 2 (0 : lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2)) =
      B * Y - Y * B := by
    ext c n
    have heval : e.toRingEquiv (Q.withLpProdMap 2 0) c = lp.single 2 0 (Q (c 0)) := by
      change lpConsEquiv ((Q.withLpProdMap 2 0) (lpConsEquiv.symm c)) = lp.single 2 0 (Q (c 0))
      simp [lpConsEquiv]
      rfl
    rw [heval]
    cases n with
    | zero =>
      simp [B, Y, sub_apply, mul_apply_eq_comp, lpBwdShift_apply, lpFwdShift_apply_zero,
        lpFwdShift_apply_succ, lpDiagOp_apply]
    | succ m =>
      simp [B, Y, sub_apply, mul_apply_eq_comp, lpBwdShift_apply, lpFwdShift_apply_succ,
        lpDiagOp_apply, lp.single_apply]
  refine (isCommutator_equiv_iff e.toRingEquiv).mp ?_
  rw [hcomm, isCommutator_iff]
  exact ⟨B, Y, rfl⟩

end UnilateralShiftCommutator

/-! ### 2. Hilbert-basis reindexing, cardinal arithmetic, and block-projection commutators -/

section HilbertBasisHelpers

private noncomputable def hilbertBasisReindex {ι ι' E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) (e : ι' ≃ ι) : HilbertBasis ι' ℂ E :=
  HilbertBasis.mk (b.orthonormal.comp _ e.injective) <| by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact b.dense_span.ge

private noncomputable def lpNatHilbertBasis {ι K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis ι ℂ K) :
    HilbertBasis (ℕ × ι) ℂ (lp (fun _ : ℕ ↦ K) 2) := by
  classical
  let v : ℕ × ι → lp (fun _ : ℕ ↦ K) 2 := fun p ↦ lp.single 2 p.1 (b p.2)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨n, i⟩ ⟨m, j⟩
    simp only [v, lp.inner_single_left]
    by_cases hnm : n = m
    · subst hnm
      simpa using orthonormal_iff_ite.mp b.orthonormal i j
    · simp [lp.single_apply, hnm]
  refine HilbertBasis.mkOfOrthogonalEqBot hv ?_
  rw [Submodule.eq_bot_iff]
  intro f hf
  ext n
  refine (map_eq_zero_iff b.repr b.repr.injective).mp ?_
  ext i
  rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
  have hmem : v (n, i) ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨(n, i), rfl⟩
  have h0 : ⟪v (n, i), f⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ f).mp hf _ hmem)
  simpa [v, lp.inner_single_left] using h0

private noncomputable def piLpHilbertBasis {ι κ K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis κ ℂ K) :
    HilbertBasis (ι × κ) ℂ (PiLp 2 (fun _ : ι ↦ K)) := by
  classical
  let v : ι × κ → PiLp 2 (fun _ : ι ↦ K) := fun p ↦ PiLp.single 2 p.1 (b p.2)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, i⟩ ⟨l, j⟩
    simp only [v, PiLp.inner_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [Finset.sum_eq_single k]
      · simpa using orthonormal_iff_ite.mp b.orthonormal i j
      · intro m _ hmk
        simp [hmk]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    · simp only [Prod.mk.injEq, hkl, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmk : m = k
      · subst hmk
        simp [hkl]
      · simp [hmk]
  refine HilbertBasis.mkOfOrthogonalEqBot hv ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext k
  refine (map_eq_zero_iff b.repr b.repr.injective).mp ?_
  ext i
  rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
  have hmem : v (k, i) ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨(k, i), rfl⟩
  have h0 : ⟪v (k, i), x⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ x).mp hx _ hmem)
  have hsum : ⟪v (k, i), x⟫_ℂ = ⟪b i, x k⟫_ℂ := by
    simp only [v, PiLp.inner_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      simp [hmk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  rwa [← hsum]

private lemma infinite_of_not_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (hE : ¬ FiniteDimensional ℂ E) :
    Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  cases nonempty_fintype ι
  exact hE (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

private lemma not_finiteDimensional_of_infinite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Infinite ι] (b : HilbertBasis ι ℂ E) :
    ¬ FiniteDimensional ℂ E := by
  intro hfd
  have _ : Finite ι := b.orthonormal.linearIndependent.finite
  exact not_finite ι

private lemma nonempty_nat_prod_equiv {w : Type*} [Infinite w] :
    Nonempty (ℕ × w ≃ w) := by
  have hw : ℵ₀ ≤ #w := Cardinal.aleph0_le_mk w
  have hcard : #(ULift ℕ × w) = #w := by
    rw [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mul_eq_right hw hw Cardinal.aleph0_ne_zero]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  exact ⟨(Equiv.ulift.symm.prodCongr (Equiv.refl w)).trans e⟩

private lemma nonempty_fin_three_prod_equiv {w : Type*} [Infinite w] :
    Nonempty (Fin 3 × w ≃ w) := by
  have hw : ℵ₀ ≤ #w := Cardinal.aleph0_le_mk w
  have hsum : #((w ⊕ w) ⊕ w) = #w := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.add_eq_self hw, Cardinal.add_eq_self hw]
  obtain ⟨e⟩ := Cardinal.eq.mp hsum
  let eFin : Fin 3 × w ≃ (w ⊕ w) ⊕ w :=
    { toFun := fun p ↦ match p.1 with
        | 0 => Sum.inl (Sum.inl p.2)
        | 1 => Sum.inl (Sum.inr p.2)
        | 2 => Sum.inr p.2
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl x) => (0, x)
        | Sum.inl (Sum.inr x) => (1, x)
        | Sum.inr x => (2, x)
      left_inv := fun ⟨k, x⟩ ↦ by fin_cases k <;> rfl
      right_inv := fun s ↦ by rcases s with (x | x) | x <;> rfl }
  exact ⟨eFin.trans e⟩

/-- If `W` is a closed subspace of a complex Hilbert space `H` whose orthogonal complement `Wᗮ` is
infinite-dimensional and linearly isometric to `W`, then every bounded linear operator `M` on `H`
satisfying `M = W.starProjection * M * W.starProjection` is a commutator in `H →L[ℂ] H`. -/
theorem isCommutator_of_eq_starProjection_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Submodule ℂ H) [CompleteSpace W] (hW : ¬ FiniteDimensional ℂ Wᗮ)
    (he : Nonempty (W ≃ₗᵢ[ℂ] Wᗮ)) {M : H →L[ℂ] H}
    (hM : M = W.starProjection * M * W.starProjection) :
    IsCommutator M := by
  obtain ⟨eW⟩ := he
  obtain ⟨w, bPerp, -⟩ := exists_hilbertBasis ℂ Wᗮ
  have hw_inf : Infinite w := infinite_of_not_finiteDimensional bPerp hW
  obtain ⟨eNat⟩ := nonempty_nat_prod_equiv (w := w)
  let bW : HilbertBasis w ℂ W := bPerp.mapₗᵢ eW.symm
  let eOrth : lp (fun _ : ℕ ↦ W) 2 ≃ₗᵢ[ℂ] Wᗮ :=
    (lpNatHilbertBasis bW).repr.trans (hilbertBasisReindex bPerp eNat).repr.symm
  let eProd : WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℂ] WithLp 2 (W × lp (fun _ : ℕ ↦ W) 2) :=
    LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℂ W) eOrth.symm
  let eH : H ≃ₗᵢ[ℂ] WithLp 2 (W × lp (fun _ : ℕ ↦ W) 2) :=
    W.orthogonalDecomposition.trans eProd
  let Q : W →L[ℂ] W := W.orthogonalProjectionOnto ∘L M ∘L W.subtypeL
  let Φ : (H →L[ℂ] H) ≃ₐ[ℂ]
      (WithLp 2 (W × lp (fun _ : ℕ ↦ W) 2) →L[ℂ] WithLp 2 (W × lp (fun _ : ℕ ↦ W) 2)) :=
    eH.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv
  have hΦ : Φ.symm.toRingEquiv (Q.withLpProdMap 2 0) = M := by
    ext x
    change eH.symm ((Q.withLpProdMap 2 0) (eH x)) = M x
    have heHx : eH x = WithLp.toLp 2
        (W.orthogonalProjectionOnto x, eOrth.symm (Wᗮ.orthogonalProjectionOnto x)) := by
      simp [eH, eProd]
    rw [heHx, ContinuousLinearMap.withLpProdMap_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply]
    have hsymm : eH.symm (WithLp.toLp 2 (Q (W.orthogonalProjectionOnto x), 0)) =
        (Q (W.orthogonalProjectionOnto x) : H) := by
      simp [eH, eProd]
      rfl
    rw [hsymm]
    simp only [Q, comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    conv_rhs => rw [hM]
    rfl
  rw [← hΦ, isCommutator_equiv_iff Φ.symm.toRingEquiv]
  exact isCommutator_withLpProdMap_zero Q

end HilbertBasisHelpers

/-! ### 3. Halmos's Theorem (1954): every bounded operator is a sum of two commutators -/

section HalmosTheorem

private def IsHalmosSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (S : Set H) : Prop :=
  Orthonormal ℂ ((↑) : S → H) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪T x, y⟫_ℂ = 0 ∧ ⟪x, T y⟫_ℂ = 0

private lemma exists_maximal_isHalmosSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    ∃ S : Set H, Maximal (IsHalmosSet T) S := by
  classical
  refine zorn_subset {S : Set H | IsHalmosSet T S} fun c hc hchain ↦ ⟨⋃₀ c, ?_, fun s hs ↦
    Set.subset_sUnion_of_mem hs⟩
  refine ⟨?_, ?_⟩
  · rw [orthonormal_iff_ite]
    rintro ⟨x, S₁, hS₁, hx₁⟩ ⟨y, S₂, hS₂, hy₂⟩
    by_cases hxy : x = y
    · subst hxy
      simp [(hc hS₁).1.1 ⟨x, hx₁⟩]
    · have hne_sub : (⟨x, S₁, hS₁, hx₁⟩ : ⋃₀ c) ≠ ⟨y, S₂, hS₂, hy₂⟩ :=
        fun h ↦ hxy (congrArg Subtype.val h)
      simp only [hne_sub, ↓reduceIte]
      rcases hchain.total hS₁ hS₂ with h12 | h21
      · exact @(hc hS₂).1.2 ⟨x, h12 hx₁⟩ ⟨y, hy₂⟩ (fun h ↦ hxy (congrArg Subtype.val h))
      · exact @(hc hS₁).1.2 ⟨x, hx₁⟩ ⟨y, h21 hy₂⟩ (fun h ↦ hxy (congrArg Subtype.val h))
  · rintro x ⟨S₁, hS₁, hx₁⟩ y ⟨S₂, hS₂, hy₂⟩ hxy
    rcases hchain.total hS₁ hS₂ with h12 | h21
    · exact (hc hS₂).2 x (h12 hx₁) y hy₂ hxy
    · exact (hc hS₁).2 x hx₁ y (h21 hy₂) hxy

private lemma isHalmosSet_insert_of_inner_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {S : Set H} (hS : IsHalmosSet T S) {u : H} (hu_norm : ‖u‖ = 1)
    (huU : ∀ v ∈ S ∪ T '' S ∪ T.adjoint '' S, ⟪u, v⟫_ℂ = 0) :
    u ∉ S ∧ IsHalmosSet T (insert u S) := by
  classical
  have hu_notMem : u ∉ S := by
    intro huS
    have h0 : ⟪u, u⟫_ℂ = 0 := huU u (Or.inl (Or.inl huS))
    rw [inner_self_eq_zero] at h0
    simp [h0] at hu_norm
  refine ⟨hu_notMem, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hxy : x = y
    · subst hxy
      rcases hx with rfl | hxS
      · simp [hu_norm]
      · simp [hS.1.1 ⟨x, hxS⟩]
    · have hne : (⟨x, hx⟩ : ↑(insert u S)) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      simp only [hne, ↓reduceIte]
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact (hxy rfl).elim
      · exact huU y (Or.inl (Or.inl hyS))
      · exact inner_eq_zero_symm.mp (huU x (Or.inl (Or.inl hxS)))
      · exact @hS.1.2 ⟨x, hxS⟩ ⟨y, hyS⟩ (fun h ↦ hxy (congrArg Subtype.val h))
  · intro x hx y hy hxy
    rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
    · exact (hxy rfl).elim
    · refine ⟨?_, huU (T y) (Or.inl (Or.inr ⟨y, hyS, rfl⟩))⟩
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact huU (T.adjoint y) (Or.inr ⟨y, hyS, rfl⟩)
    · refine ⟨inner_eq_zero_symm.mp (huU (T x) (Or.inl (Or.inr ⟨x, hxS, rfl⟩))), ?_⟩
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact inner_eq_zero_symm.mp (huU (T.adjoint x) (Or.inr ⟨x, hxS, rfl⟩))
    · exact hS.2 x hxS y hyS hxy

private lemma card_hilbertBasis_le_maximal_isHalmosSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {w : Set H} (b : HilbertBasis w ℂ H)
    {T : H →L[ℂ] H} {S : Set H} (hmax : Maximal (IsHalmosSet T) S) :
    #w ≤ #S := by
  by_contra! hlt
  let U : Set H := S ∪ T '' S ∪ T.adjoint '' S
  suffices ∃ u : H, ‖u‖ = 1 ∧ ∀ v ∈ U, ⟪u, v⟫_ℂ = 0 by
    rcases this with ⟨u, hu_norm, huU⟩
    rcases isHalmosSet_insert_of_inner_eq_zero hmax.prop hu_norm huU with ⟨huS, hins⟩
    exact huS (hmax.eq_of_subset hins (Set.subset_insert u S) ▸ Set.mem_insert u S)
  by_cases hSfin : S.Finite
  · have hUfin : U.Finite := (hSfin.union (hSfin.image T)).union (hSfin.image T.adjoint)
    let V : Submodule ℂ H := Submodule.span ℂ U
    have hVfd : FiniteDimensional ℂ V := Module.Finite.iff_fg.mpr (Submodule.fg_span hUfin)
    have hVc : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    have hVtop : V ≠ ⊤ := by
      intro htop
      have eTop : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H := Submodule.topEquiv
      rw [htop] at hVfd
      exact hH (Module.Finite.equiv eTop)
    have hVperp : Vᗮ ≠ ⊥ := mt V.orthogonal_eq_bot_iff.mp hVtop
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff Vᗮ).mp hVperp
    refine ⟨(‖v‖⁻¹ : ℝ) • v, norm_smul_inv_norm hv_ne, fun z hzU ↦ ?_⟩
    have huv : (‖v‖⁻¹ : ℝ) • v ∈ V.orthogonal :=
      (V.orthogonal).smul_of_tower_mem ‖v‖⁻¹ hv_mem
    exact inner_eq_zero_symm.mp ((V.mem_orthogonal _).mp huv z (Submodule.subset_span hzU))
  · have hSinf : Infinite S := Set.infinite_coe_iff.mpr hSfin
    have hSaleph : ℵ₀ ≤ #S := Cardinal.aleph0_le_mk S
    have hUcard : #U ≤ #S := by
      calc
        #U ≤ #(S ∪ T '' S : Set H) + #(T.adjoint '' S : Set H) := Cardinal.mk_union_le _ _
        _ ≤ (#S + #(T '' S : Set H)) + #(T.adjoint '' S : Set H) := by
          gcongr; exact Cardinal.mk_union_le _ _
        _ ≤ (#S + #S) + #S := by gcongr <;> exact Cardinal.mk_image_le
        _ = #S := by rw [Cardinal.add_eq_self hSaleph, Cardinal.add_eq_self hSaleph]
    let supp : U → Set w := fun v ↦ {i : w | ⟪b i, (v : H)⟫_ℂ ≠ 0}
    have hsupp_cnt : ∀ v : U, #(supp v) ≤ ℵ₀ := by
      intro v
      rw [Cardinal.mk_le_aleph0_iff]
      refine (((b.orthonormal.inner_products_summable (x := (v : H))).countable_support).mono
        ?_).to_subtype
      intro i hi
      simpa [supp] using hi
    have hUnion_lt : #(⋃ v : U, supp v) < #w := by
      calc
        #(⋃ v : U, supp v) ≤ Cardinal.sum (fun v : U ↦ #(supp v)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : U ↦ (ℵ₀ : Cardinal)) := Cardinal.sum_le_sum _ _ hsupp_cnt
        _ = #U * ℵ₀ := Cardinal.sum_const' U ℵ₀
        _ ≤ #S * ℵ₀ := by gcongr
        _ = #S := Cardinal.mul_eq_left hSaleph hSaleph Cardinal.aleph0_ne_zero
        _ < #w := hlt
    have hne_univ : (⋃ v : U, supp v) ≠ Set.univ := by
      intro huniv
      rw [huniv, Cardinal.mk_univ] at hUnion_lt
      exact lt_irrefl _ hUnion_lt
    obtain ⟨i₀, hi₀⟩ := Set.nonempty_compl.mpr hne_univ
    refine ⟨b i₀, b.orthonormal.1 i₀, fun v hv ↦ ?_⟩
    by_contra hne
    exact hi₀ (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hne⟩)

private lemma card_subspace_hilbertBasis_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {w : Set H} (b : HilbertBasis w ℂ H) [Infinite w]
    (M : Submodule ℂ H) {κ : Set M} (c : HilbertBasis κ ℂ M) :
    #κ ≤ #w := by
  have hw : ℵ₀ ≤ #w := Cardinal.aleph0_le_mk w
  have hg : Orthonormal ℂ (fun k : κ ↦ (c k : H)) :=
    M.subtypeₗᵢ.orthonormal_comp_iff.mpr c.orthonormal
  let K : w → Set κ := fun i ↦ {k : κ | ⟪(c k : H), b i⟫_ℂ ≠ 0}
  have hK_cnt : ∀ i : w, #(K i) ≤ ℵ₀ := by
    intro i
    rw [Cardinal.mk_le_aleph0_iff]
    refine (((hg.inner_products_summable (x := b i)).countable_support).mono ?_).to_subtype
    intro k hk
    simpa [K] using hk
  have huniv : (⋃ i : w, K i) = Set.univ := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_contra! hall
    have hzero : b.repr (c k : H) = 0 := by
      ext i
      rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
      have hk0 : ¬ ⟪(c k : H), b i⟫_ℂ ≠ 0 := hall i
      push Not at hk0
      exact inner_eq_zero_symm.mp hk0
    have hck : (c k : H) = 0 := b.repr.map_eq_zero_iff.mp hzero
    have hnorm := hg.1 k
    simp [hck] at hnorm
  calc
    #κ = #(Set.univ : Set κ) := Cardinal.mk_univ.symm
    _ = #(⋃ i : w, K i) := by rw [huniv]
    _ ≤ Cardinal.sum (fun i : w ↦ #(K i)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : w ↦ (ℵ₀ : Cardinal)) := Cardinal.sum_le_sum _ _ hK_cnt
    _ = #w * ℵ₀ := Cardinal.sum_const' w ℵ₀
    _ = #w := Cardinal.mul_eq_left hw hw Cardinal.aleph0_ne_zero

private lemma inner_clm_eq_zero_of_mem_closure_span
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : H →L[ℂ] H) {A B : Set H} (hAB : ∀ a ∈ A, ∀ b ∈ B, ⟪a, L b⟫_ℂ = 0)
    {x y : H} (hx : x ∈ (Submodule.span ℂ A).topologicalClosure)
    (hy : y ∈ (Submodule.span ℂ B).topologicalClosure) :
    ⟪x, L y⟫_ℂ = 0 := by
  have hay : ∀ a ∈ A, ⟪a, L y⟫_ℂ = 0 := by
    intro a ha
    have hle : (Submodule.span ℂ B).topologicalClosure ≤ ((innerSL ℂ a).comp L).ker :=
      (Submodule.span ℂ B).topologicalClosure_minimal
        (Submodule.span_le.mpr fun b hb ↦ by
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          exact hAB a ha b hb)
        (((innerSL ℂ a).comp L).isClosed_ker)
    exact LinearMap.mem_ker.mp (hle hy)
  have hle' : (Submodule.span ℂ A).topologicalClosure ≤ (innerSL ℂ (L y)).ker :=
    (Submodule.span ℂ A).topologicalClosure_minimal
      (Submodule.span_le.mpr fun a ha ↦ by
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        exact inner_eq_zero_symm.mp (hay a ha))
      ((innerSL ℂ (L y)).isClosed_ker)
  exact inner_eq_zero_symm.mp (LinearMap.mem_ker.mp (hle' hx))

private lemma starProjection_mul_clm_mul_starProjection_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : Set H} (T : H →L[ℂ] H) (hAB : ∀ a ∈ A, ∀ b ∈ B, ⟪a, T b⟫_ℂ = 0) :
    let KA := (Submodule.span ℂ A).topologicalClosure
    let KB := (Submodule.span ℂ B).topologicalClosure
    ∀ [KA.HasOrthogonalProjection] [KB.HasOrthogonalProjection],
      KA.starProjection * T * KB.starProjection = 0 := by
  intro KA KB _ _
  ext z
  set w₀ : H := KA.starProjection (T (KB.starProjection z))
  change w₀ = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have hw₀_mem : w₀ ∈ KA := KA.starProjection_apply_mem (T (KB.starProjection z))
  have hproj_eq : KA.starProjection w₀ = w₀ := KA.starProjection_eq_self_iff.mpr hw₀_mem
  calc
    ⟪w₀, w₀⟫_ℂ = ⟪KA.starProjection (T (KB.starProjection z)), w₀⟫_ℂ := rfl
    _ = ⟪T (KB.starProjection z), KA.starProjection w₀⟫_ℂ :=
      Submodule.inner_starProjection_left_eq_right KA _ _
    _ = ⟪T (KB.starProjection z), w₀⟫_ℂ := by rw [hproj_eq]
    _ = 0 := inner_eq_zero_symm.mp
      (inner_clm_eq_zero_of_mem_closure_span T hAB hw₀_mem (KB.starProjection_apply_mem z))

private lemma isCommutator_of_orthonormal_pair_compression
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : Set H} (b : HilbertBasis w ℂ H) [Infinite w]
    {vK vPerp : w → H} (hvK : Orthonormal ℂ vK) (hvPerp : Orthonormal ℂ vPerp)
    (horth : ∀ i j : w, ⟪vPerp i, vK j⟫_ℂ = 0)
    {M : H →L[ℂ] H}
    (hM : M = (1 - (Submodule.span ℂ (Set.range vK)).topologicalClosure.starProjection) * M *
      (1 - (Submodule.span ℂ (Set.range vK)).topologicalClosure.starProjection)) :
    IsCommutator M := by
  classical
  let K : Submodule ℂ H := (Submodule.span ℂ (Set.range vK)).topologicalClosure
  have hK_comp : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let W : Submodule ℂ H := Kᗮ
  have hMW : M = W.starProjection * M * W.starProjection := by
    rwa [K.starProjection_orthogonal']
  have hvK_mem : ∀ i : w, vK i ∈ K := fun i ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  let uK : w → K := fun i ↦ ⟨vK i, hvK_mem i⟩
  have huK_ortho : Orthonormal ℂ uK := (K.subtypeₗᵢ.orthonormal_comp_iff).mp hvK
  let bK : HilbertBasis w ℂ K := HilbertBasis.mkOfOrthogonalEqBot huK_ortho <| by
    rw [Submodule.eq_bot_iff]
    rintro ⟨y, hy⟩ hy_orth
    ext
    change y = 0
    have hy_ker : K ≤ (innerSL ℂ y).ker :=
      (Submodule.span ℂ (Set.range vK)).topologicalClosure_minimal
        (Submodule.span_le.mpr <| by
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          have h0 : ⟪uK i, (⟨y, hy⟩ : K)⟫_ℂ = 0 :=
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ (⟨y, hy⟩ : K)).mp hy_orth (uK i)
              (Submodule.subset_span ⟨i, rfl⟩))
          exact inner_eq_zero_symm.mp h0)
        ((innerSL ℂ y).isClosed_ker)
    exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp (hy_ker hy))
  let eWK : Wᗮ ≃ₗᵢ[ℂ] K :=
    { toFun := fun x ↦ ⟨x.1, K.orthogonal_orthogonal ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, K.le_orthogonal_orthogonal x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  let bWperp : HilbertBasis w ℂ Wᗮ := bK.mapₗᵢ eWK.symm
  have hW_inf : ¬ FiniteDimensional ℂ Wᗮ := not_finiteDimensional_of_infinite bWperp
  have hvPerp_mem : ∀ i : w, vPerp i ∈ W := by
    intro i
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hle : K ≤ (innerSL ℂ (vPerp i)).ker :=
      (Submodule.span ℂ (Set.range vK)).topologicalClosure_minimal
        (Submodule.span_le.mpr <| by
          rintro _ ⟨j, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          exact horth i j)
        ((innerSL ℂ (vPerp i)).isClosed_ker)
    exact inner_eq_zero_symm.mp (LinearMap.mem_ker.mp (hle hy))
  let uW : w → W := fun i ↦ ⟨vPerp i, hvPerp_mem i⟩
  have huW_ortho : Orthonormal ℂ uW := (W.subtypeₗᵢ.orthonormal_comp_iff).mp hvPerp
  have huW_inj : Function.Injective uW := huW_ortho.linearIndependent.injective
  let sW : Set W := Set.range uW
  have hsW_ortho : Orthonormal ℂ ((↑) : sW → W) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      simp [huW_ortho.1]
    · have hne : (⟨uW i, ⟨i, rfl⟩⟩ : sW) ≠ ⟨uW j, ⟨j, rfl⟩⟩ :=
        fun h ↦ hij (huW_inj (congrArg Subtype.val h))
      simp [hne, huW_ortho.2 hij]
  obtain ⟨κ, cW, hsW_sub, -⟩ := hsW_ortho.exists_hilbertBasis_extension
  have hcard_eq : #κ = #w := by
    have hrng : #sW = #w := by
      have h := Cardinal.mk_range_eq_of_injective huW_inj
      simpa only [Cardinal.lift_id] using h
    refine le_antisymm (card_subspace_hilbertBasis_le b W cW) ?_
    rw [← hrng]
    exact Cardinal.mk_le_mk_of_subset hsW_sub
  obtain ⟨eκ⟩ := Cardinal.eq.mp hcard_eq
  let bW : HilbertBasis w ℂ W := hilbertBasisReindex cW eκ.symm
  exact isCommutator_of_eq_starProjection_mul W hW_inf ⟨bW.repr.trans bWperp.repr.symm⟩ hMW

/-- Every bounded linear operator on an infinite-dimensional complex Hilbert space `H` is a sum of
two commutators in `H →L[ℂ] H`. -/
theorem isSumOfCommutators_two
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    IsSumOfCommutators 2 T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hw_inf : Infinite w := infinite_of_not_finiteDimensional b hH
  have hw_aleph : ℵ₀ ≤ #w := Cardinal.aleph0_le_mk w
  obtain ⟨S, hmax⟩ := exists_maximal_isHalmosSet T
  have hwS : #w ≤ #S := card_hilbertBasis_le_maximal_isHalmosSet hH b hmax
  have hsum_le : #(w ⊕ w) ≤ #S := by
    rwa [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self hw_aleph]
  obtain ⟨f⟩ := (Cardinal.le_def (w ⊕ w) S).mp hsum_le
  let v₁ : w → H := fun i ↦ (f (Sum.inl i) : H)
  let v₂ : w → H := fun i ↦ (f (Sum.inr i) : H)
  have hv₁ : Orthonormal ℂ v₁ := hmax.prop.1.comp _ (f.injective.comp Sum.inl_injective)
  have hv₂ : Orthonormal ℂ v₂ := hmax.prop.1.comp _ (f.injective.comp Sum.inr_injective)
  have hv_ne : ∀ i j : w, v₁ i ≠ v₂ j := fun i j h ↦ Sum.inl_ne_inr (f.injective (Subtype.ext h))
  have horth₁₂ : ∀ i j : w, ⟪v₁ i, v₂ j⟫_ℂ = 0 := fun i j ↦
    @hmax.prop.1.2 (f (Sum.inl i)) (f (Sum.inr j)) (fun h ↦ Sum.inl_ne_inr (f.injective h))
  have horth₂₁ : ∀ i j : w, ⟪v₂ i, v₁ j⟫_ℂ = 0 := fun i j ↦ inner_eq_zero_symm.mp (horth₁₂ j i)
  let H₁ : Submodule ℂ H := (Submodule.span ℂ (Set.range v₁)).topologicalClosure
  let H₂ : Submodule ℂ H := (Submodule.span ℂ (Set.range v₂)).topologicalClosure
  have hH₁_comp : CompleteSpace H₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hH₂_comp : CompleteSpace H₂ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let P₁ : H →L[ℂ] H := H₁.starProjection
  let P₂ : H →L[ℂ] H := H₂.starProjection
  let P₃ : H →L[ℂ] H := 1 - P₁ - P₂
  have hP₁P₂ : P₁ * P₂ = 0 := by
    simpa [P₁, P₂, H₁, H₂] using
      starProjection_mul_clm_mul_starProjection_eq_zero (1 : H →L[ℂ] H)
        (A := Set.range v₁) (B := Set.range v₂)
        (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact horth₁₂ i j)
  have hP₂P₁ : P₂ * P₁ = 0 := by
    simpa [P₁, P₂, H₁, H₂] using
      starProjection_mul_clm_mul_starProjection_eq_zero (1 : H →L[ℂ] H)
        (A := Set.range v₂) (B := Set.range v₁)
        (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact horth₂₁ i j)
  have hP₁P₁ : P₁ * P₁ = P₁ := H₁.isIdempotentElem_starProjection.eq
  have hP₂P₂ : P₂ * P₂ = P₂ := H₂.isIdempotentElem_starProjection.eq
  have hP₁TP₂ : P₁ * T * P₂ = 0 :=
    starProjection_mul_clm_mul_starProjection_eq_zero T
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
          exact (hmax.prop.2 (v₁ i) (f (Sum.inl i)).2 (v₂ j) (f (Sum.inr j)).2 (hv_ne i j)).2)
  have hP₂TP₁ : P₂ * T * P₁ = 0 :=
    starProjection_mul_clm_mul_starProjection_eq_zero T
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
          exact (hmax.prop.2 (v₂ i) (f (Sum.inr i)).2 (v₁ j) (f (Sum.inl j)).2
            (hv_ne j i).symm).2)
  let M₁ : H →L[ℂ] H := P₁ * T * P₁ + P₁ * T * P₃ + P₃ * T * P₁
  let M₂ : H →L[ℂ] H := P₂ * T * P₂ + P₂ * T * P₃ + P₃ * T * P₂ + P₃ * T * P₃
  have hsum_one : P₁ + P₂ + P₃ = 1 := by simp [P₃]
  have hT_eq : T = M₁ + M₂ := by
    calc
      T = (P₁ + P₂ + P₃) * T * (P₁ + P₂ + P₃) := by rw [hsum_one, one_mul, mul_one]
      _ = M₁ + M₂ + P₁ * T * P₂ + P₂ * T * P₁ := by dsimp only [M₁, M₂]; noncomm_ring
      _ = M₁ + M₂ := by rw [hP₁TP₂, hP₂TP₁, add_zero, add_zero]
  have hM₁_comp : M₁ = (1 - P₂) * M₁ * (1 - P₂) := by
    have h₁ : (1 - P₂) * P₁ = P₁ := by rw [sub_mul, one_mul, hP₂P₁, sub_zero]
    have h₂ : P₁ * (1 - P₂) = P₁ := by rw [mul_sub, mul_one, hP₁P₂, sub_zero]
    have h₃ : (1 - P₂) * P₃ = P₃ := by
      dsimp only [P₃]
      calc (1 - P₂) * (1 - P₁ - P₂) = 1 - P₁ - P₂ - P₂ + P₂ * P₁ + P₂ * P₂ := by noncomm_ring
        _ = 1 - P₁ - P₂ := by rw [hP₂P₁, hP₂P₂]; abel
    have h₄ : P₃ * (1 - P₂) = P₃ := by
      dsimp only [P₃]
      calc (1 - P₁ - P₂) * (1 - P₂) = 1 - P₁ - P₂ - P₂ + P₁ * P₂ + P₂ * P₂ := by noncomm_ring
        _ = 1 - P₁ - P₂ := by rw [hP₁P₂, hP₂P₂]; abel
    dsimp only [M₁]
    calc
      P₁ * T * P₁ + P₁ * T * P₃ + P₃ * T * P₁
        = ((1 - P₂) * P₁) * T * (P₁ * (1 - P₂)) + ((1 - P₂) * P₁) * T * (P₃ * (1 - P₂)) +
            ((1 - P₂) * P₃) * T * (P₁ * (1 - P₂)) := by rw [h₁, h₂, h₃, h₄]
      _ = (1 - P₂) * (P₁ * T * P₁ + P₁ * T * P₃ + P₃ * T * P₁) * (1 - P₂) := by noncomm_ring
  have hM₂_comp : M₂ = (1 - P₁) * M₂ * (1 - P₁) := by
    have h₁ : (1 - P₁) * P₂ = P₂ := by rw [sub_mul, one_mul, hP₁P₂, sub_zero]
    have h₂ : P₂ * (1 - P₁) = P₂ := by rw [mul_sub, mul_one, hP₂P₁, sub_zero]
    have h₃ : (1 - P₁) * P₃ = P₃ := by
      dsimp only [P₃]
      calc (1 - P₁) * (1 - P₁ - P₂) = 1 - P₁ - P₂ - P₁ + P₁ * P₁ + P₁ * P₂ := by noncomm_ring
        _ = 1 - P₁ - P₂ := by rw [hP₁P₁, hP₁P₂]; abel
    have h₄ : P₃ * (1 - P₁) = P₃ := by
      dsimp only [P₃]
      calc (1 - P₁ - P₂) * (1 - P₁) = 1 - P₁ - P₂ - P₁ + P₁ * P₁ + P₂ * P₁ := by noncomm_ring
        _ = 1 - P₁ - P₂ := by rw [hP₁P₁, hP₂P₁]; abel
    dsimp only [M₂]
    calc
      P₂ * T * P₂ + P₂ * T * P₃ + P₃ * T * P₂ + P₃ * T * P₃
        = ((1 - P₁) * P₂) * T * (P₂ * (1 - P₁)) + ((1 - P₁) * P₂) * T * (P₃ * (1 - P₁)) +
            ((1 - P₁) * P₃) * T * (P₂ * (1 - P₁)) + ((1 - P₁) * P₃) * T * (P₃ * (1 - P₁)) := by
          rw [h₁, h₂, h₃, h₄]
      _ = (1 - P₁) * (P₂ * T * P₂ + P₂ * T * P₃ + P₃ * T * P₂ + P₃ * T * P₃) * (1 - P₁) := by
        noncomm_ring
  exact isSumOfCommutators_two_iff.mpr
    ⟨M₁, M₂, isCommutator_of_orthonormal_pair_compression b hv₂ hv₁ horth₁₂ hM₁_comp,
      isCommutator_of_orthonormal_pair_compression b hv₁ hv₂ horth₂₁ hM₂_comp, hT_eq⟩

end HalmosTheorem

/-! ### 4. `3 × 3` operator matrix `ℂ`-algebra equivalence -/

section MatrixAlgEquiv

/-- Canonical `ℂ`-algebra equivalence between bounded linear endomorphisms of the finite Hilbert
direct sum `PiLp 2 (fun _ : ι ↦ H)` and `ι × ι` operator matrices `Matrix ι ι (H →L[ℂ] H)`. -/
noncomputable def piLpMatrixAlgEquiv
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [DecidableEq ι] :
    (PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) ≃ₐ[ℂ] Matrix ι ι (H →L[ℂ] H) where
  toFun T := Matrix.of fun i j ↦ T.piLpEntry i j
  invFun A :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ ∑ j, (A i j).comp (PiLp.proj 2 (fun _ : ι ↦ H) j)
  left_inv T := by
    ext w i
    change (∑ j : ι, (T.piLpEntry i j).comp (PiLp.proj 2 (fun _ : ι ↦ H) j)) w = T w i
    simp [T.apply_eq_sum_piLpEntry w i]
  right_inv A := by
    ext i j x
    simp only [Matrix.of_apply, ContinuousLinearMap.piLpEntry_apply]
    change (∑ k : ι, (A i k).comp (PiLp.proj 2 (fun _ : ι ↦ H) k)) (PiLp.single 2 j x) = A i j x
    simp only [sum_apply, comp_apply, PiLp.proj_apply, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  map_mul' T₁ T₂ := by
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, ContinuousLinearMap.piLpEntry_apply, sum_apply,
      mul_apply_eq_comp]
    simpa only [ContinuousLinearMap.piLpEntry_apply] using
      T₁.apply_eq_sum_piLpEntry (T₂ (PiLp.single 2 j x)) i
  map_add' T₁ T₂ := by
    ext i j x
    simp
  commutes' c := by
    ext i j x
    by_cases hij : i = j
    · subst hij
      simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, hij]

@[simp, grind =]
theorem piLpMatrixAlgEquiv_apply
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [DecidableEq ι]
    (T : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) (i j : ι) (x : H) :
    piLpMatrixAlgEquiv T i j x = T (PiLp.single 2 j x) i := by
  simp [piLpMatrixAlgEquiv]

@[simp, grind =]
theorem piLpMatrixAlgEquiv_symm_apply
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (H →L[ℂ] H)) (w : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    (piLpMatrixAlgEquiv.symm A w) i = ∑ j, A i j (w j) := by
  simp [piLpMatrixAlgEquiv]

/-- Every infinite-dimensional complex Hilbert space `H` is linearly isometric to the `L²` direct
sum `PiLp 2 (fun _ : Fin 3 ↦ H)` of three copies of itself. -/
noncomputable def hilbertPiLpThreeEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 3 ↦ H) := by
  let w : Set H := Classical.choose (exists_hilbertBasis ℂ H)
  let b : HilbertBasis w ℂ H := Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ H))
  have hw_inf : Infinite w := infinite_of_not_finiteDimensional b hH
  let e₃ : Fin 3 × w ≃ w := Classical.choice (nonempty_fin_three_prod_equiv (w := w))
  exact (hilbertBasisReindex b e₃).repr.trans (piLpHilbertBasis (ι := Fin 3) b).repr.symm

/-- For every infinite-dimensional complex Hilbert space `H`, the `ℂ`-algebra `H →L[ℂ] H` of
bounded linear operators on `H` is `ℂ`-algebra isomorphic to the `3 × 3` operator matrix algebra
`Matrix (Fin 3) (Fin 3) (H →L[ℂ] H)`. -/
@[expose]
noncomputable def algEquivMatrixThree
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    (H →L[ℂ] H) ≃ₐ[ℂ] Matrix (Fin 3) (Fin 3) (H →L[ℂ] H) :=
  (hilbertPiLpThreeEquiv hH).toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.trans
    piLpMatrixAlgEquiv

theorem algEquivMatrixThree_def
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    algEquivMatrixThree hH =
      (hilbertPiLpThreeEquiv hH).toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.trans
        piLpMatrixAlgEquiv :=
  rfl

end MatrixAlgEquiv

/-! ### 5. Four-term cubic polynomial, nilpotent, and order-`3` automorphism decompositions -/

section CubicAndAutDecompositions

private lemma algebraMap_complex_eq_scalar {R : Type*} [Ring R] [Algebra ℂ R] (z : ℂ) :
    algebraMap ℂ (Matrix (Fin 3) (Fin 3) R) z = Matrix.scalar (Fin 3) (algebraMap ℂ R z) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.algebraMap_matrix_apply]
  · simp [Matrix.algebraMap_matrix_apply, hij]

private lemma algebraMap_complex_mem_center {R : Type*} [Ring R] [Algebra ℂ R] (z : ℂ) :
    algebraMap ℂ R z ∈ Subring.center R :=
  Subring.mem_center_iff.mpr fun g ↦ (Algebra.commutes z g).symm

private lemma exists_four_matrix_cubic_decomp
    {R : Type*} [Ring R] [Algebra ℂ R]
    (hcomm : ∀ x : R, IsSumOfCommutators 2 x)
    (A : Matrix (Fin 3) (Fin 3) R) (α β γ : Fin 4 → ℂ) :
    ∃ M_decomp : Fin 4 → Matrix (Fin 3) (Fin 3) R,
      A = M_decomp 0 + M_decomp 1 + M_decomp 2 + M_decomp 3 ∧
      (∀ i : Fin 4,
        Polynomial.aeval (M_decomp i)
          ((Polynomial.X - Polynomial.C (α i)) *
            (Polynomial.X - Polynomial.C (β i)) *
            (Polynomial.X - Polynomial.C (γ i))) = 0) ∧
      ((∀ i : Fin 4, algebraMap ℂ R (β i) ≠ 1) → ∀ i : Fin 4, M_decomp i ≠ 1) := by
  let s₁ : R := algebraMap ℂ R (α 0 + β 0 + γ 0 + α 1 + β 1 + γ 1)
  let s₂ : R := algebraMap ℂ R (α 2 + β 2 + γ 2 + α 3 + β 3 + γ 3)
  rcases isSumOfCommutators_two_iff.mp (hcomm (A.trace - (s₁ + s₂))) with
    ⟨C₁, C₂, hC₁, hC₂, htr_diff⟩
  let M : Matrix (Fin 3) (Fin 3) R := Matrix.single 0 0 (C₁ + s₁)
  let N : Matrix (Fin 3) (Fin 3) R := A - M
  have hMN : A = M + N := by simp [N]
  have hM_tr : M.trace = C₁ + s₁ := by simp [M, Matrix.trace]
  have hN_tr : N.trace = C₂ + s₂ := by
    rw [Matrix.trace_sub, hM_tr, sub_eq_iff_eq_add.mp htr_diff]
    abel
  let sM : Fin 3 → R := ![algebraMap ℂ R (α 0), algebraMap ℂ R (α 1), 0]
  let tM : Fin 3 → R := ![algebraMap ℂ R (β 0), algebraMap ℂ R (β 1), 0]
  let uM : Fin 3 → R := ![algebraMap ℂ R (γ 0), algebraMap ℂ R (γ 1), 0]
  have hM_comm : IsCommutator (M.trace - ∑ k : Fin 3, (sM k + tM k + uM k)) := by
    have hsumM : ∑ k : Fin 3, (sM k + tM k + uM k) = s₁ := by
      simp only [Fin.sum_univ_three, sM, tM, uM, s₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add]
      abel_nf
    rw [hM_tr, hsumM, add_sub_cancel_right]
    exact hC₁
  rcases exists_triangular_add_decomp_of_trace M sM tM uM hM_comm with
    ⟨U, T₁, T₂, L_zero, hT₁, hd₁, hT₂, hd₂, hL_zero, hdL_zero, hM_eq⟩
  let sN : Fin 3 → R := ![algebraMap ℂ R (α 2), 0, algebraMap ℂ R (α 3)]
  let tN : Fin 3 → R := ![algebraMap ℂ R (β 2), 0, algebraMap ℂ R (β 3)]
  let uN : Fin 3 → R := ![algebraMap ℂ R (γ 2), 0, algebraMap ℂ R (γ 3)]
  have hN_comm : IsCommutator (N.trace - ∑ k : Fin 3, (sN k + tN k + uN k)) := by
    have hsumN : ∑ k : Fin 3, (sN k + tN k + uN k) = s₂ := by
      simp only [Fin.sum_univ_three, sN, tN, uN, s₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add]
      abel_nf
    rw [hN_tr, hsumN, add_sub_cancel_right]
    exact hC₂
  rcases exists_triangular_add_decomp_of_trace N sN tN uN hN_comm with
    ⟨V, T₃, T_zero, L₄, hT₃, hd₃, hT_zero, hdT_zero, hL₄, hdL₄, hN_eq⟩
  let A₀ : Matrix (Fin 3) (Fin 3) R :=
    (U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)
  let A₁ : Matrix (Fin 3) (Fin 3) R := T₂ + T_zero
  let A₂ : Matrix (Fin 3) (Fin 3) R :=
    (V : Matrix (Fin 3) (Fin 3) R) * T₃ * (↑V⁻¹ : Matrix (Fin 3) (Fin 3) R)
  let A₃ : Matrix (Fin 3) (Fin 3) R := L_zero + L₄
  have hA₁_up : A₁.IsUpperTriangular := fun i j hij ↦ by simp [A₁, hT₂ hij, hT_zero hij]
  have hA₁_diag : A₁.diag =
      ![algebraMap ℂ R (α 1), algebraMap ℂ R (β 1), algebraMap ℂ R (γ 1)] := by
    ext k
    have h2 := congr_fun hd₂ k
    have h0 := congr_fun hdT_zero k
    fin_cases k <;> simp [A₁, sM, tM, uM, sN, tN, uN] at h2 h0 ⊢ <;> simp [h2, h0]
  have hA₃_low : A₃.IsLowerTriangular := fun i j hij ↦ by simp [A₃, hL_zero hij, hL₄ hij]
  have hA₃_diag : A₃.diag =
      ![algebraMap ℂ R (γ 3), algebraMap ℂ R (β 3), algebraMap ℂ R (α 3)] := by
    ext k
    have h0 := congr_fun hdL_zero k
    have h4 := congr_fun hdL₄ k
    fin_cases k <;> simp [A₃, sM, tM, uM, sN, tN, uN] at h0 h4 ⊢ <;> simp [h0, h4]
  refine ⟨![A₀, A₁, A₂, A₃], ?_, ?_, ?_⟩
  · rw [hMN, hM_eq, hN_eq]
    dsimp only [A₀, A₁, A₂, A₃, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) + T₂ + L_zero +
        ((V : Matrix (Fin 3) (Fin 3) R) * T₃ * (↑V⁻¹ : Matrix (Fin 3) (Fin 3) R) + T_zero + L₄) =
      (U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) + (T₂ + T_zero) +
        (V : Matrix (Fin 3) (Fin 3) R) * T₃ * (↑V⁻¹ : Matrix (Fin 3) (Fin 3) R) + (L_zero + L₄)
    abel
  · intro i
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      algebraMap_complex_eq_scalar]
    fin_cases i
    · exact conj_units_sub_scalar_cubic_eq_zero_of_isUpperTriangular U hT₁ hd₁
        (algebraMap_complex_mem_center (α 0))
        (algebraMap_complex_mem_center (β 0))
        (algebraMap_complex_mem_center (γ 0))
    · exact sub_scalar_cubic_eq_zero_of_isUpperTriangular hA₁_up hA₁_diag
    · exact conj_units_sub_scalar_cubic_eq_zero_of_isUpperTriangular V hT₃ hd₃
        (algebraMap_complex_mem_center (α 2))
        (algebraMap_complex_mem_center (β 2))
        (algebraMap_complex_mem_center (γ 2))
    · exact sub_scalar_cubic_eq_zero_of_isLowerTriangular hA₃_low hA₃_diag
  · intro hβ i
    fin_cases i
    · intro (h0 : A₀ = 1)
      have hT₁_one : T₁ = 1 := by
        calc
          T₁ = (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) * A₀ * (U : Matrix (Fin 3) (Fin 3) R) := by
            dsimp only [A₀]
            rw [← mul_assoc, Units.inv_mul_cancel_left, mul_assoc, Units.inv_mul, mul_one]
          _ = 1 := by rw [h0, mul_one, Units.inv_mul]
      have h11 : T₁.diag 1 = (1 : Matrix (Fin 3) (Fin 3) R).diag 1 := by rw [hT₁_one]
      rw [hd₁] at h11
      exact hβ 0 h11
    · intro (h1 : A₁ = 1)
      have h11 : A₁.diag 1 = (1 : Matrix (Fin 3) (Fin 3) R).diag 1 := by rw [h1]
      rw [hA₁_diag] at h11
      exact hβ 1 h11
    · intro (h2 : A₂ = 1)
      have hT₃_one : T₃ = 1 := by
        calc
          T₃ = (↑V⁻¹ : Matrix (Fin 3) (Fin 3) R) * A₂ * (V : Matrix (Fin 3) (Fin 3) R) := by
            dsimp only [A₂]
            rw [← mul_assoc, Units.inv_mul_cancel_left, mul_assoc, Units.inv_mul, mul_one]
          _ = 1 := by rw [h2, mul_one, Units.inv_mul]
      have h11 : T₃.diag 1 = (1 : Matrix (Fin 3) (Fin 3) R).diag 1 := by rw [hT₃_one]
      rw [hd₃] at h11
      exact hβ 2 h11
    · intro (h3 : A₃ = 1)
      have h11 : A₃.diag 1 = (1 : Matrix (Fin 3) (Fin 3) R).diag 1 := by rw [h3]
      rw [hA₃_diag] at h11
      exact hβ 3 h11

private lemma exists_cubic_roots_complex (q : Polynomial ℂ) (hq : q.natDegree = 3) :
    ∃ c α β γ : ℂ, c ≠ 0 ∧
      q = Polynomial.C c *
        ((Polynomial.X - Polynomial.C α) *
          (Polynomial.X - Polynomial.C β) *
          (Polynomial.X - Polynomial.C γ)) := by
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq
    omega
  have hcard : q.roots.card = 3 := IsAlgClosed.card_roots_eq_natDegree.trans hq
  rcases Multiset.card_eq_three.mp hcard with ⟨α, β, γ, hroots⟩
  refine ⟨q.leadingCoeff, α, β, γ, Polynomial.leadingCoeff_ne_zero.mpr hq_ne, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots, hroots]
  simp [mul_assoc]

/-- Every bounded linear operator `B` on an infinite-dimensional complex Hilbert space `H`
decomposes as a sum `B 0 + B 1 + B 2 + B 3` of four bounded linear operators annihilated by any
four prescribed complex polynomials `p 0, p 1, p 2, p 3` of `natDegree` equal to `3`. -/
theorem exists_four_add_aeval_eq_zero_of_natDegree_eq_three
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (p : Fin 4 → Polynomial ℂ)
    (hp : ∀ i : Fin 4, (p i).natDegree = 3) (B : H →L[ℂ] H) :
    ∃ B_decomp : Fin 4 → (H →L[ℂ] H),
      B = B_decomp 0 + B_decomp 1 + B_decomp 2 + B_decomp 3 ∧
        ∀ i : Fin 4, Polynomial.aeval (B_decomp i) (p i) = 0 := by
  have hfac : ∀ i : Fin 4, ∃ c α β γ : ℂ, c ≠ 0 ∧
      p i = Polynomial.C c *
        ((Polynomial.X - Polynomial.C α) *
          (Polynomial.X - Polynomial.C β) *
          (Polynomial.X - Polynomial.C γ)) :=
    fun i ↦ exists_cubic_roots_complex (p i) (hp i)
  choose c α β γ _ hp_eq using hfac
  let Φ := algEquivMatrixThree hH
  rcases exists_four_matrix_cubic_decomp (isSumOfCommutators_two hH) (Φ B) α β γ with
    ⟨M_decomp, hsum, haeval, -⟩
  refine ⟨fun i ↦ Φ.symm (M_decomp i), ?_, fun i ↦ ?_⟩
  · apply Φ.injective
    simp only [map_add, AlgEquiv.apply_symm_apply]
    exact hsum
  · rw [hp_eq i, map_mul, Polynomial.aeval_C]
    have hzero : Polynomial.aeval (Φ.symm (M_decomp i))
        ((Polynomial.X - Polynomial.C (α i)) *
          (Polynomial.X - Polynomial.C (β i)) *
          (Polynomial.X - Polynomial.C (γ i))) = 0 := by
      rw [Polynomial.aeval_algHom_apply Φ.symm (M_decomp i), haeval i, map_zero]
    rw [hzero, mul_zero]

/-- Every bounded linear operator `B` on an infinite-dimensional complex Hilbert space `H`
decomposes as a sum `B 0 + B 1 + B 2 + B 3` of four bounded linear operators annihilated by any
four prescribed complex polynomials `p 0, p 1, p 2, p 3` of degree `3`. -/
theorem exists_four_add_aeval_eq_zero_of_degree_eq_three
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (p : Fin 4 → Polynomial ℂ)
    (hp : ∀ i : Fin 4, (p i).degree = 3) (B : H →L[ℂ] H) :
    ∃ B_decomp : Fin 4 → (H →L[ℂ] H),
      B = B_decomp 0 + B_decomp 1 + B_decomp 2 + B_decomp 3 ∧
        ∀ i : Fin 4, Polynomial.aeval (B_decomp i) (p i) = 0 :=
  exists_four_add_aeval_eq_zero_of_natDegree_eq_three hH p
    (fun i ↦ (Polynomial.degree_eq_iff_natDegree_eq_of_pos (by positivity : 0 < 3)).mp (hp i)) B

/-- Every bounded linear operator `A` on an infinite-dimensional complex Hilbert space `H`
decomposes as a sum of four nilpotent bounded linear operators of nilpotency index at most `3`
(`B i ^ 3 = 0`). -/
theorem exists_four_add_pow_three_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (A : H →L[ℂ] H) :
    ∃ B : Fin 4 → (H →L[ℂ] H),
      A = B 0 + B 1 + B 2 + B 3 ∧ ∀ i : Fin 4, B i ^ 3 = 0 := by
  rcases exists_four_add_aeval_eq_zero_of_natDegree_eq_three hH
      (fun _ ↦ (Polynomial.X : Polynomial ℂ) ^ 3)
      (fun _ ↦ Polynomial.natDegree_X_pow 3) A with ⟨B, hA, hB⟩
  exact ⟨B, hA, fun i ↦ by simpa using hB i⟩

private noncomputable def primCubeRoot : ℂ :=
  (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

private lemma primCubeRoot_ne_one : primCubeRoot ≠ 1 := by
  intro h
  have hre : primCubeRoot.re = (1 : ℂ).re := congrArg Complex.re h
  simp only [primCubeRoot, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.one_re,
    Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
    add_zero] at hre
  norm_num at hre

private lemma primCubeRoot_sq_add_self_add_one :
    primCubeRoot ^ 2 + primCubeRoot + 1 = 0 := by
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    primCubeRoot ^ 2 + primCubeRoot + 1
      = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) +
          Complex.I ^ 2 * ((Real.sqrt 3 : ℂ)) ^ 2 +
          2 * (-1 + Complex.I * (Real.sqrt 3 : ℂ)) + 4) / 4 := by
        dsimp only [primCubeRoot]
        ring
    _ = 0 := by rw [Complex.I_sq, hsq]; ring

private lemma primCubeRoot_pow_three : primCubeRoot ^ 3 = 1 := by
  calc
    primCubeRoot ^ 3
      = (primCubeRoot - 1) * (primCubeRoot ^ 2 + primCubeRoot + 1) + 1 := by ring
    _ = 1 := by rw [primCubeRoot_sq_add_self_add_one, mul_zero, zero_add]

private lemma cubic_X_pow_three_sub_one_factor :
    (Polynomial.X - Polynomial.C (1 : ℂ)) *
      (Polynomial.X - Polynomial.C primCubeRoot) *
      (Polynomial.X - Polynomial.C (primCubeRoot ^ 2)) =
      (Polynomial.X : Polynomial ℂ) ^ 3 - 1 := by
  have hc1 : Polynomial.C (1 : ℂ) + Polynomial.C primCubeRoot +
      Polynomial.C (primCubeRoot ^ 2) = 0 := by
    rw [← map_add, ← map_add]
    have h0 : (1 : ℂ) + primCubeRoot + primCubeRoot ^ 2 = 0 := by
      linear_combination primCubeRoot_sq_add_self_add_one
    rw [h0, map_zero]
  have hc2 : Polynomial.C primCubeRoot * Polynomial.C (1 : ℂ) +
      Polynomial.C (primCubeRoot ^ 2) * Polynomial.C (1 : ℂ) +
      Polynomial.C primCubeRoot * Polynomial.C (primCubeRoot ^ 2) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
    have h0 : primCubeRoot * 1 + primCubeRoot ^ 2 * 1 + primCubeRoot * primCubeRoot ^ 2 = 0 := by
      have hp3 : primCubeRoot * primCubeRoot ^ 2 = 1 := by
        calc primCubeRoot * primCubeRoot ^ 2 = primCubeRoot ^ 3 := by ring
          _ = 1 := primCubeRoot_pow_three
      rw [hp3]
      linear_combination primCubeRoot_sq_add_self_add_one
    rw [h0, map_zero]
  have hc3 : Polynomial.C (1 : ℂ) * Polynomial.C primCubeRoot *
      Polynomial.C (primCubeRoot ^ 2) = 1 := by
    rw [← map_mul, ← map_mul]
    have hp3 : (1 : ℂ) * primCubeRoot * primCubeRoot ^ 2 = 1 := by
      calc (1 : ℂ) * primCubeRoot * primCubeRoot ^ 2 = primCubeRoot ^ 3 := by ring
        _ = 1 := primCubeRoot_pow_three
    rw [hp3, map_one]
  calc
    (Polynomial.X - Polynomial.C (1 : ℂ)) *
        (Polynomial.X - Polynomial.C primCubeRoot) *
        (Polynomial.X - Polynomial.C (primCubeRoot ^ 2))
      = Polynomial.X ^ 3 -
          (Polynomial.C (1 : ℂ) + Polynomial.C primCubeRoot +
            Polynomial.C (primCubeRoot ^ 2)) * Polynomial.X ^ 2 +
          (Polynomial.C primCubeRoot * Polynomial.C (1 : ℂ) +
            Polynomial.C (primCubeRoot ^ 2) * Polynomial.C (1 : ℂ) +
            Polynomial.C primCubeRoot * Polynomial.C (primCubeRoot ^ 2)) * Polynomial.X -
          Polynomial.C (1 : ℂ) * Polynomial.C primCubeRoot *
            Polynomial.C (primCubeRoot ^ 2) := by ring
    _ = Polynomial.X ^ 3 - 1 := by rw [hc1, hc2, hc3]; ring

/-- Every bounded linear operator `A` on an infinite-dimensional complex Hilbert space `H`
decomposes as a sum of four continuous linear automorphisms `u : Fin 4 → (H ≃L[ℂ] H)` each having
exact multiplicative order `3` (`orderOf (u i) = 3`). -/
theorem exists_four_aut_orderOf_eq_three_add_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (A : H →L[ℂ] H) :
    ∃ u : Fin 4 → (H ≃L[ℂ] H),
      A = (u 0 : H →L[ℂ] H) + (u 1 : H →L[ℂ] H) + (u 2 : H →L[ℂ] H) + (u 3 : H →L[ℂ] H) ∧
        ∀ i : Fin 4, orderOf (u i) = 3 := by
  have hNontrivH : Nontrivial H := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hH inferInstance
  have hω_ne_one : algebraMap ℂ (H →L[ℂ] H) primCubeRoot ≠ 1 := by
    intro h
    rw [← map_one (algebraMap ℂ (H →L[ℂ] H))] at h
    exact primCubeRoot_ne_one ((RingHom.injective (algebraMap ℂ (H →L[ℂ] H))) h)
  let Φ := algEquivMatrixThree hH
  rcases exists_four_matrix_cubic_decomp (isSumOfCommutators_two hH) (Φ A)
      (fun _ ↦ 1) (fun _ ↦ primCubeRoot) (fun _ ↦ primCubeRoot ^ 2) with
    ⟨M_decomp, hsum, haeval, hne_mat⟩
  have hM_ne_one : ∀ i : Fin 4, M_decomp i ≠ 1 := hne_mat (fun _ ↦ hω_ne_one)
  let g : Fin 4 → (H →L[ℂ] H) := fun i ↦ Φ.symm (M_decomp i)
  have hg_pow : ∀ i : Fin 4, g i ^ 3 = 1 := by
    intro i
    have h0 := haeval i
    rw [cubic_X_pow_three_sub_one_factor, map_sub, map_pow, Polynomial.aeval_X, map_one,
      sub_eq_zero] at h0
    calc
      g i ^ 3 = Φ.symm (M_decomp i ^ 3) := (map_pow Φ.symm (M_decomp i) 3).symm
      _ = 1 := by rw [h0, map_one]
  have hg_ne_one : ∀ i : Fin 4, g i ≠ 1 := by
    intro i h1
    apply hM_ne_one i
    calc
      M_decomp i = Φ (g i) := (Φ.apply_symm_apply (M_decomp i)).symm
      _ = 1 := by rw [h1, map_one]
  let gUnit : Fin 4 → (H →L[ℂ] H)ˣ := fun i ↦
    { val := g i
      inv := g i ^ 2
      val_inv := by rw [← pow_succ', hg_pow i]
      inv_val := by rw [← pow_succ, hg_pow i] }
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let u : Fin 4 → (H ≃L[ℂ] H) := fun i ↦ ContinuousLinearEquiv.unitsEquiv ℂ H (gUnit i)
  refine ⟨u, ?_, fun i ↦ ?_⟩
  · have hcoe : ∀ i : Fin 4, (u i : H →L[ℂ] H) = g i := fun _ ↦ rfl
    rw [hcoe 0, hcoe 1, hcoe 2, hcoe 3]
    apply Φ.injective
    simp only [g, map_add, AlgEquiv.apply_symm_apply]
    exact hsum
  · rw [MulEquiv.orderOf_eq (ContinuousLinearEquiv.unitsEquiv ℂ H) (gUnit i)]
    refine orderOf_eq_prime ?_ ?_
    · exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using hg_pow i)
    · intro h1
      exact hg_ne_one i (congrArg Units.val h1)

/-- Combined statement of the cube-zero and order-`3` automorphism decompositions: on any
infinite-dimensional complex Hilbert space `H`, every bounded linear operator `A : H →L[ℂ] H` is
both a sum of four cube-zero bounded linear operators and a sum of four continuous linear
automorphisms of exact multiplicative order `3`. -/
theorem exists_four_pow_three_eq_zero_and_aut_orderOf_eq_three
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (A : H →L[ℂ] H) :
    (∃ B : Fin 4 → (H →L[ℂ] H),
      A = B 0 + B 1 + B 2 + B 3 ∧ ∀ i : Fin 4, B i ^ 3 = 0) ∧
    (∃ u : Fin 4 → (H ≃L[ℂ] H),
      A = (u 0 : H →L[ℂ] H) + (u 1 : H →L[ℂ] H) + (u 2 : H →L[ℂ] H) + (u 3 : H →L[ℂ] H) ∧
        ∀ i : Fin 4, orderOf (u i) = 3) :=
  ⟨exists_four_add_pow_three_eq_zero hH A, exists_four_aut_orderOf_eq_three_add_eq hH A⟩

end CubicAndAutDecompositions

/-! ### 6. Intended-domain infinite-dimensionality, sharpness, and non-vacuity on `ℓ²(ℕ, ℂ)` -/

/-- The sequence Hilbert space `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`) is infinite-dimensional over
`ℂ`. -/
theorem not_finiteDimensional_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfd
  have hb : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  have _ : Finite ℕ := hb.orthonormal.linearIndependent.finite
  exact not_finite ℕ

private lemma comm_pow_succ_of_comm_eq_one
    {A : Type*} [Ring A] {X Y : A} (hXY : X * Y - Y * X = 1) (n : ℕ) :
    X * Y ^ (n + 1) - Y ^ (n + 1) * X = (n + 1 : ℕ) • Y ^ n := by
  induction n with
  | zero => simpa using hXY
  | succ m ih =>
    calc
      X * Y ^ (m + 2) - Y ^ (m + 2) * X
        = (X * Y ^ (m + 1) - Y ^ (m + 1) * X) * Y + Y ^ (m + 1) * (X * Y - Y * X) := by
          rw [pow_succ (a := Y) (n := m + 1)]
          noncomm_ring
      _ = ((m + 1 : ℕ) • Y ^ m) * Y + Y ^ (m + 1) * 1 := by rw [ih, hXY]
      _ = (m + 2 : ℕ) • Y ^ (m + 1) := by
        rw [nsmul_eq_mul, nsmul_eq_mul, mul_assoc, ← pow_succ, mul_one]
        push_cast
        noncomm_ring

/-- **Wintner–Wielandt sharpness on `ℓ²(ℕ, ℂ)`**: the identity operator on `lp (fun _ : ℕ ↦ ℂ) 2`
is not a single commutator in `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`, showing that the
bound `2` in `Papers.arxiv_2209_03195.isSumOfCommutators_two` is sharp. -/
theorem not_isCommutator_one_nat_complex :
    ¬ IsCommutator
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [isCommutator_iff]
  rintro ⟨X, Y, h1⟩
  have hXY : X * Y - Y * X = 1 := h1.symm
  have hne0 : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 := by
    intro h0
    have heval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      T (lp.single 2 0 1) 0) h0
    simp at heval
  by_cases hpow : ∃ n : ℕ, Y ^ n = 0
  · classical
    let n := Nat.find hpow
    have hn_zero : Y ^ n = 0 := Nat.find_spec hpow
    have hn_pos : 0 < n := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [h0, pow_zero] at hn_zero
      exact hne0 hn_zero
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hlt : m < n := by omega
    have hm1 : m + 1 = n := by omega
    have hm_ne : Y ^ m ≠ 0 := Nat.find_min hpow hlt
    have hid := comm_pow_succ_of_comm_eq_one hXY m
    rw [hm1, hn_zero, mul_zero, zero_mul, sub_self, ← Nat.cast_smul_eq_nsmul ℂ] at hid
    have hc_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    exact hm_ne ((smul_eq_zero.mp hid.symm).resolve_left hc_ne)
  · push Not at hpow
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖X‖ * ‖Y‖)
    have hpos : 0 < ‖Y ^ n‖ := norm_pos_iff.mpr (hpow n)
    have hid := comm_pow_succ_of_comm_eq_one hXY n
    have hnorm_lhs : ‖((n + 1 : ℕ) • Y ^ n)‖ = (n + 1 : ℝ) * ‖Y ^ n‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      push_cast
      rfl
    have hnorm_rhs : ‖X * Y ^ (n + 1) - Y ^ (n + 1) * X‖ ≤ 2 * ‖X‖ * ‖Y‖ * ‖Y ^ n‖ := by
      calc
        ‖X * Y ^ (n + 1) - Y ^ (n + 1) * X‖
          ≤ ‖X * Y ^ (n + 1)‖ + ‖Y ^ (n + 1) * X‖ := norm_sub_le _ _
        _ ≤ ‖X‖ * ‖Y ^ (n + 1)‖ + ‖Y ^ (n + 1)‖ * ‖X‖ := by
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖X‖ * (‖Y ^ n‖ * ‖Y‖) + (‖Y ^ n‖ * ‖Y‖) * ‖X‖ := by
          rw [pow_succ]
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        _ = 2 * ‖X‖ * ‖Y‖ * ‖Y ^ n‖ := by ring
    rw [hid, hnorm_lhs] at hnorm_rhs
    have hle : (n + 1 : ℝ) ≤ 2 * ‖X‖ * ‖Y‖ := le_of_mul_le_mul_right hnorm_rhs hpos
    linarith

/-- Intended-domain joint non-vacuity witness on the infinite-dimensional complex Hilbert space
`H = lp (fun _ : ℕ ↦ ℂ) 2`: the non-commuting shift operator algebra satisfies Halmos's sharp
two-commutator theorem (`1` is a sum of `2` commutators and not `1`), four-term cubic annihilation
for distinct degree-`3` complex polynomials, four-term cube-zero decomposition, and four-term
exact order-`3` continuous linear automorphism decomposition. -/
theorem exists_noncomm_witness_hilbert_decompositions :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ¬ IsCommutator (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
    IsSumOfCommutators 2 (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
    (∃ S B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      S * B ≠ B * S ∧
      (∃ decomp : Fin 4 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        S = decomp 0 + decomp 1 + decomp 2 + decomp 3 ∧
          ∀ i : Fin 4,
            Polynomial.aeval (decomp i)
              ((Polynomial.X : Polynomial ℂ) ^ 3 - Polynomial.C (i : ℂ)) = 0) ∧
      (∃ N : Fin 4 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        S = N 0 + N 1 + N 2 + N 3 ∧ ∀ i : Fin 4, N i ^ 3 = 0) ∧
      (∃ u : Fin 4 → (lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        S = (u 0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) +
            (u 1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) +
            (u 2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) +
            (u 3 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
          ∀ i : Fin 4, orderOf (u i) = 3)) := by
  have hfd := not_finiteDimensional_nat_complex
  refine ⟨hfd, not_isCommutator_one_nat_complex,
    isSumOfCommutators_two hfd 1, ?_⟩
  let P₀ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)
  let E₀₁ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1)
  have hnoncomm : P₀ * E₀₁ ≠ E₀₁ * P₀ := by
    intro heq
    have hval := congrArg
      (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T (lp.single 2 1 1) 0) heq
    have hLHS : (P₀ * E₀₁) (lp.single 2 1 1) 0 = 1 := by
      change lp.single (E := fun _ : ℕ ↦ ℂ) 2 0
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) 1) 0 = 1
      simp [lp.single_apply]
    have hRHS : (E₀₁ * P₀) (lp.single 2 1 1) 0 = 0 := by
      change lp.single (E := fun _ : ℕ ↦ ℂ) 2 0
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) 0) 0 = 0
      simp [lp.single_apply]
    rw [hLHS, hRHS] at hval
    exact one_ne_zero hval
  have hp_deg :
      ∀ i : Fin 4, ((Polynomial.X : Polynomial ℂ) ^ 3 - Polynomial.C (i : ℂ)).degree = 3 :=
    fun i ↦ Polynomial.degree_X_pow_sub_C (by positivity : 0 < 3) (i : ℂ)
  exact ⟨P₀, E₀₁, hnoncomm,
    exists_four_add_aeval_eq_zero_of_degree_eq_three hfd
      (fun i ↦ (Polynomial.X : Polynomial ℂ) ^ 3 - Polynomial.C (i : ℂ)) hp_deg P₀,
    exists_four_add_pow_three_eq_zero hfd P₀,
    exists_four_aut_orderOf_eq_three_add_eq hfd P₀⟩

end

end Papers.arxiv_2209_03195
