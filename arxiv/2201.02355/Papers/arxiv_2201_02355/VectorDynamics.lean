module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02355.MatrixMaps

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Vector PEDS Dynamics, Ordering Independence, and Multivariate Banality

Multivariate PEDS dynamics, ordering independence under the uniform mean-field projector, and
asymptotic fixed-point characterizations from Sections 3.3 and 3.5 of Caravelli, Traversa, Bonnin,
and Bonani, *Projective Embedding of Dynamical Systems: uniform mean field equations*
(`arXiv:2201.02355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02355.prop_independence`, `Papers.arxiv_2201_02355.cor_independence`.
- `Papers.arxiv_2201_02355.coro_multibanality_comm_equilibrium_iff`,
  `Papers.arxiv_2201_02355.coro_multibanality_noncomm_equilibrium_iff`,
  `Papers.arxiv_2201_02355.coro_multibanality_mixedComm_equilibrium_iff`.
- `Papers.arxiv_2201_02355.coro_multibanality_comm_tendsto_equilibrium`,
  `Papers.arxiv_2201_02355.coro_multibanality_noncomm_tendsto_equilibrium`,
  `Papers.arxiv_2201_02355.coro_multibanality_mixedComm_tendsto_equilibrium`,
  `Papers.arxiv_2201_02355.mixedComm_not_equilibrium_at_signed_target_fixedPoint`.

## Source correspondence

- `Draft_JNS.tex:744-792` (Corollary 3.7 , ,
  ): `mvPedsCommField_homogeneous_eval`, `mvPedsNoncommField_homogeneous_eval`,
  `mvPedsMixedCommField_homogeneous_eval`, `coro_multibanality_comm_homogeneous_equilibrium_iff`,
  `coro_multibanality_noncomm_homogeneous_equilibrium_iff`,
  `coro_multibanality_mixedComm_homogeneous_equilibrium_iff`,
  `coro_multibanality_deviation_eq_exp_smul`, `coro_multibanality_deviation_tendsto_zero`,
  `coro_multibanality_comm_equilibrium_iff`, `coro_multibanality_noncomm_equilibrium_iff`,
  `coro_multibanality_mixedComm_equilibrium_iff`, `coro_multibanality_comm_tendsto_equilibrium`,
  `coro_multibanality_noncomm_tendsto_equilibrium`,
  `coro_multibanality_mixedComm_tendsto_equilibrium`,
  `mixedComm_not_equilibrium_at_signed_target_fixedPoint`.
- `Draft_JNS.tex:1253-1303` (Proposition 3.12 , Corollary 3.13
  ): `matrixFactorProduct_uniformMeanFieldProj_mulVec_ones`,
  `orderedMatrixMonomial_uniformMeanFieldProj_mulVec_ones`, `prop_independence`,
  `mvNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones`, `cor_independence`.

## Formalization Notes

In Corollary 3.7, real equilibrium equivalence for the mixed
commutative map holds on the nonnegative orthant `0 ≤ X_{r,s}` (whereas signed equilibria with
negative even-degree monomial products admit no real even root; counterexample
`mixedComm_not_equilibrium_at_signed_target_fixedPoint`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Filter
open scoped BigOperators Topology

/-! ### Monomial and dynamical ordering independence for `Ω₁` -/

/-- `(Ω₁ X_{σ(1)})^{α_{σ(1)}} ⋯ (Ω₁ X_{σ(m)})^{α_{σ(m)}} *ᵥ 1 = (∏ r, ⟨X_r⟩^{α_r}) • 1`. -/
theorem matrixFactorProduct_uniformMeanFieldProj_mulVec_ones {m N : ℕ} (X : Fin m → Fin N → ℝ)
    (α : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    matrixFactorProduct (uniformMeanFieldProj N) X α σ *ᵥ onesVec N =
      (∏ r : Fin m, meanVal (X r) ^ α r) • onesVec N := by
  have hl : ∀ l : List (Fin m),
      (l.map fun r ↦ (uniformMeanFieldProj N * diagMat (X (σ r))) ^ α (σ r)).prod *ᵥ onesVec N =
        (l.map fun r ↦ meanVal (X (σ r)) ^ α (σ r)).prod • onesVec N := fun l ↦ by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul,
        pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, smul_smul, List.map_cons,
        List.prod_cons, mul_comm]
  rw [matrixFactorProduct_def, List.ofFn_eq_map, hl, ← List.ofFn_eq_map, List.prod_ofFn,
    Equiv.prod_comp σ (fun r ↦ meanVal (X r) ^ α r)]

private lemma finset_sum_mulVec {ι : Type*} {N : ℕ} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    (∑ a ∈ s, M a) *ᵥ v = ∑ a ∈ s, M a *ᵥ v :=
  map_sum (AddMonoidHom.mk' (fun A ↦ A *ᵥ v) fun A B ↦ Matrix.add_mulVec A B v) M s

/-- For every ordering `S`, `orderedMatrixMonomial S Ω₁ X α *ᵥ 1 = (∏ r, ⟨X_r⟩^{α_r}) • 1`. -/
theorem orderedMatrixMonomial_uniformMeanFieldProj_mulVec_ones {m N : ℕ} (S : VariableOrdering m)
    (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) :
    orderedMatrixMonomial S (uniformMeanFieldProj N) X α *ᵥ onesVec N =
      (∏ r : Fin m, meanVal (X r) ^ α r) • onesVec N := by
  rw [orderedMatrixMonomial_def, finset_sum_mulVec]
  simp_rw [Matrix.smul_mulVec, matrixFactorProduct_uniformMeanFieldProj_mulVec_ones,
    ← Finset.sum_smul, S.sum_weights, one_smul]

/-- Monomial ordering independence for `uniformMeanFieldProj N` on `onesVec N`. -/
theorem prop_independence {m N : ℕ} (S₁ S₂ : VariableOrdering m) (X : Fin m → Fin N → ℝ)
    (α : Fin m → ℕ) :
    orderedMatrixMonomial S₁ (uniformMeanFieldProj N) X α *ᵥ onesVec N =
      orderedMatrixMonomial S₂ (uniformMeanFieldProj N) X α *ᵥ onesVec N := by
  simp only [orderedMatrixMonomial_uniformMeanFieldProj_mulVec_ones]

private lemma hasSum_mulVec {N : ℕ} {f : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hf : HasSum f M) (v : Fin N → ℝ) :
    HasSum (fun k ↦ f k *ᵥ v) (M *ᵥ v) := by
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun A ↦ A *ᵥ v, map_add' := fun A B ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }
  exact L.toContinuousLinearMap.hasSum hf

private lemma summable_mvNoncomm_slice {m N : ℕ} {φ : MvPowerSeries (Fin m) ℝ}
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin m → Fin N → ℝ)
    (hconv : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm φ k * R ^ k)) :
    Summable (fun k : ℕ ↦ ∑ α ∈ homogeneousFinsupps m k,
      MvPowerSeries.coeff α φ • orderedMatrixMonomial S Ω X (fun r ↦ α r)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact summable_zero.congr fun _ ↦ Subsingleton.elim _ _
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  open scoped Norms.Operator in
  set R : ℝ := ∑ r : Fin m, ‖Ω * diagMat (X r)‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle_R : ∀ r, ‖Ω * diagMat (X r)‖ ≤ R := fun r ↦
    Finset.single_le_sum (f := fun j ↦ ‖Ω * diagMat (X j)‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ r)
  let C_S : ℝ := ∑ σ : Equiv.Perm (Fin m), |S.weights σ|
  have hlist : ∀ (l : List (Fin m)) (σ : Equiv.Perm (Fin m)) (α : Fin m → ℕ),
      ‖(l.map fun r ↦ (Ω * diagMat (X (σ r))) ^ α (σ r)).prod‖ ≤
        (l.map fun r ↦ R ^ α (σ r)).prod := fun l σ α ↦ by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hle_R (σ hd)) _)) ih
        (norm_nonneg _) (pow_nonneg hR _))
  refine Summable.of_norm_bounded ((hconv R hR).mul_left C_S) fun k ↦ (norm_sum_le _ _).trans ?_
  rw [mvDegreeNorm_def, mul_comm C_S, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, orderedMatrixMonomial_def, mul_comm (R ^ k)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, matrixFactorProduct_def, List.ofFn_eq_map]
  refine mul_le_mul_of_nonneg_left ((hlist _ σ _).trans ?_) (abs_nonneg _)
  rw [← List.ofFn_eq_map, List.prod_ofFn, Equiv.prod_comp σ (fun r ↦ R ^ α r),
    Finset.prod_pow_eq_pow_sum, mem_homogeneousFinsupps_iff.mp hα]

/-- `mvNoncommMatrixMap φ S Ω₁ X *ᵥ 1 = f (⟨X₁⟩, …, ⟨Xₘ⟩) • 1` for every ordering `S`. -/
theorem mvNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones {m N : ℕ}
    {φ : MvPowerSeries (Fin m) ℝ} {f : (Fin m → ℝ) → ℝ} (S : VariableOrdering m)
    (X : Fin m → Fin N → ℝ) (hconv : ∀ R : ℝ, 0 ≤ R → Summable (fun k ↦ mvDegreeNorm φ k * R ^ k))
    (hf : HasSum (fun k : ℕ ↦ mvHomogeneousEval φ k (fun r ↦ meanVal (X r)))
      (f (fun r ↦ meanVal (X r)))) :
    mvNoncommMatrixMap φ S (uniformMeanFieldProj N) X *ᵥ onesVec N =
      f (fun r ↦ meanVal (X r)) • onesVec N := by
  have hmat := hasSum_mulVec (summable_mvNoncomm_slice S (uniformMeanFieldProj N) X hconv).hasSum
    (onesVec N)
  rw [← mvNoncommMatrixMap_def] at hmat
  have hterm : (fun k : ℕ ↦ (∑ α ∈ homogeneousFinsupps m k, MvPowerSeries.coeff α φ •
        orderedMatrixMonomial S (uniformMeanFieldProj N) X (fun r ↦ α r)) *ᵥ onesVec N) =
      fun k : ℕ ↦ mvHomogeneousEval φ k (fun r ↦ meanVal (X r)) • onesVec N := by
    ext1 k; rw [finset_sum_mulVec]; simp_rw [Matrix.smul_mulVec,
      orderedMatrixMonomial_uniformMeanFieldProj_mulVec_ones, smul_smul, ← Finset.sum_smul,
      ← mvHomogeneousEval_def]
  rw [hterm] at hmat; exact hmat.unique (hf.smul_const (onesVec N))

/-- Dynamical ordering independence for `mvPedsNoncommField` with `uniformMeanFieldProj N`. -/
theorem cor_independence {m N : ℕ} [NeZero N] (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (f : Fin m → (Fin m → ℝ) → ℝ) (S₁ S₂ : VariableOrdering m)
    (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ)) (X : Fin m → Fin N → ℝ)
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ i : Fin m, HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k (fun r ↦ meanVal (X r)))
      (f i (fun r ↦ meanVal (X r)))) :
    mvPedsNoncommField φ S₁ (uniformMeanFieldProj N) G (fun _ ↦ onesVec N) X =
      mvPedsNoncommField φ S₂ (uniformMeanFieldProj N) G (fun _ ↦ onesVec N) X ∧
    ∀ i : Fin m, mvPedsNoncommField φ S₁ (uniformMeanFieldProj N) G (fun _ ↦ onesVec N) X i =
      f i (fun r ↦ meanVal (X r)) • onesVec N + G i (X i) := by
  have heval : ∀ (S : VariableOrdering m) (i : Fin m),
      mvPedsNoncommField φ S (uniformMeanFieldProj N) G (fun _ ↦ onesVec N) X i =
        f i (fun r ↦ meanVal (X r)) • onesVec N + G i (X i) := fun S i ↦ by
    rw [mvPedsNoncommField_apply, mvNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones S X
      (hconv i) (hf i), Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones]
  exact ⟨funext fun i ↦ (heval S₁ i).trans (heval S₂ i).symm, heval S₁⟩

/-! ### Multivariate banality of the mean value and asymptotic fixed points -/

private lemma standardDecay_uniformMeanFieldProj_smul_ones {N : ℕ} [NeZero N] (α c : ℝ) :
    standardDecay α (uniformMeanFieldProj N) (c • onesVec N) = 0 := by
  rw [standardDecay_def, Matrix.mulVec_smul, one_sub_uniformMeanFieldProj_mulVec_ones,
    smul_zero, smul_zero]

private lemma list_prod_pow_smul_idempotent {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) {ι : Type*} (l : List ι) (y : ι → ℝ) (e : ι → ℕ)
    (hpos : 0 < (l.map e).sum) :
    (l.map fun r ↦ (y r • Ω) ^ e r).prod = (l.map fun r ↦ y r ^ e r).prod • Ω := by
  have hzero : ∀ tl : List ι, (tl.map e).sum = 0 →
      (tl.map fun r ↦ (y r • Ω) ^ e r).prod = 1 ∧ (tl.map fun r ↦ y r ^ e r).prod = 1 := by
    intro tl htl; induction tl with
    | nil => simp
    | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at htl
      obtain ⟨p1, p2⟩ := iha htl.2; simp [htl.1, p1, p2]
  induction l with
  | nil => simp at hpos
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hpos ⊢
    rcases Nat.eq_zero_or_pos (e hd) with he0 | hep
    · rw [he0, pow_zero, pow_zero, one_mul, one_mul]; exact ih (by simpa [he0] using hpos)
    · obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero hep.ne'
      have hhd : (y hd • Ω) ^ e hd = (y hd ^ e hd) • Ω := by rw [smul_pow, hd_eq, hΩ.pow_succ_eq]
      rcases Nat.eq_zero_or_pos (tl.map e).sum with htl0 | htlp
      · obtain ⟨p1, p2⟩ := hzero tl htl0; rw [hhd, p1, p2, mul_one, mul_one]
      · rw [hhd, ih htlp, smul_mul_smul_comm, hΩ.eq]

/-- Evaluating `mvPedsCommField` with `Ω₁` and `standardDecay` on `r ↦ x r • onesVec N`. -/
theorem mvPedsCommField_homogeneous_eval {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (α : ℝ) (x : Fin m → ℝ)
    (hf : ∀ i : Fin m, HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsCommField φ (uniformMeanFieldProj N) (fun _ ↦ standardDecay α (uniformMeanFieldProj N))
      (fun _ ↦ onesVec N) (fun r ↦ x r • onesVec N) = fun i ↦ f i x • onesVec N := by
  ext i s
  have hcoord : ∀ j : Fin N, (fun r : Fin m ↦ (x r • onesVec N) j) = x := fun _ ↦ by ext r; simp
  have hf' : ∀ j : Fin N, HasSum (fun k ↦ mvHomogeneousEval (φ i) k (fun r ↦ (x r • onesVec N) j))
      (f i (fun r ↦ (x r • onesVec N) j)) := fun j ↦ by simpa only [hcoord j] using hf i
  rw [mvPedsCommField_apply, mvCommMatrixMap_eq_diagMat hf',
    standardDecay_uniformMeanFieldProj_smul_ones, add_zero]
  have hdiag : diagMat (fun j : Fin N ↦ f i (fun r ↦ (x r • onesVec N) j)) = f i x • 1 := by
    simp_rw [hcoord]; ext a b; simp [diagMat_apply, Matrix.one_apply]
  rw [hdiag, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    uniformMeanFieldProj_mulVec_ones]

private lemma const_add_smul_uniformMeanFieldProj_mulVec_ones {N : ℕ} [NeZero N] (c₀ val : ℝ) :
    uniformMeanFieldProj N *ᵥ ((c₀ • (1 : Matrix (Fin N) (Fin N) ℝ) +
      (val - c₀) • uniformMeanFieldProj N) *ᵥ onesVec N) = val • onesVec N := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    uniformMeanFieldProj_mulVec_ones, ← add_smul, add_sub_cancel, Matrix.mulVec_smul,
    uniformMeanFieldProj_mulVec_ones]

/-- Evaluating `mvPedsNoncommField` with `Ω₁` and `standardDecay` on `r ↦ x r • onesVec N`. -/
theorem mvPedsNoncommField_homogeneous_eval {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (S : VariableOrdering m)
    (α : ℝ) (x : Fin m → ℝ)
    (hf : ∀ i : Fin m, HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsNoncommField φ S (uniformMeanFieldProj N)
      (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N)
      (fun r ↦ x r • onesVec N) = fun i ↦ f i x • onesVec N := by
  ext i s; rw [mvPedsNoncommField_apply, standardDecay_uniformMeanFieldProj_smul_ones, add_zero]
  let g : ℕ → Matrix (Fin N) (Fin N) ℝ := fun k ↦ ∑ β ∈ homogeneousFinsupps m k,
    MvPowerSeries.coeff β (φ i) •
      orderedMatrixMonomial S (uniformMeanFieldProj N) (fun r ↦ x r • onesVec N) (fun r ↦ β r)
  have hg0 : g 0 = MvPowerSeries.constantCoeff (φ i) • 1 := by
    simp [g, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hg_succ : ∀ k, g (k + 1) = mvHomogeneousEval (φ i) (k + 1) x • uniformMeanFieldProj N :=
    fun k ↦ by
      have hmon : ∀ β ∈ homogeneousFinsupps m (k + 1), orderedMatrixMonomial S
          (uniformMeanFieldProj N) (fun r ↦ x r • onesVec N) (fun r ↦ β r) =
          (∏ r : Fin m, x r ^ β r) • uniformMeanFieldProj N := fun β hβ ↦ by
        have hfac : ∀ σ : Equiv.Perm (Fin m), matrixFactorProduct (uniformMeanFieldProj N)
            (fun r ↦ x r • onesVec N) (fun r ↦ β r) σ =
            (∏ r : Fin m, x r ^ β r) • uniformMeanFieldProj N := fun σ ↦ by
          rw [matrixFactorProduct_def, List.ofFn_eq_map]
          have hstep : (List.finRange m).map (fun r ↦
                (uniformMeanFieldProj N * diagMat (x (σ r) • onesVec N)) ^ β (σ r)) =
              (List.finRange m).map (fun r ↦ (x (σ r) • uniformMeanFieldProj N) ^ β (σ r)) :=
            List.map_congr_left fun r _ ↦ by rw [diagMat_smul_ones, mul_smul_comm, mul_one]
          have hs : ((List.finRange m).map (fun r ↦ β (σ r))).sum = k + 1 := by
            rw [← List.ofFn_eq_map, List.sum_ofFn, Equiv.sum_comp σ (fun r ↦ β r),
              mem_homogeneousFinsupps_iff.mp hβ]
          rw [hstep, list_prod_pow_smul_idempotent (isIdempotentElem_uniformMeanFieldProj N) _ _ _
            (by omega), ← List.ofFn_eq_map, List.prod_ofFn, Equiv.prod_comp σ (fun r ↦ x r ^ β r)]
        rw [orderedMatrixMonomial_def]
        simp_rw [hfac, smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, S.sum_weights, one_mul]
      rw [mvHomogeneousEval_def, Finset.sum_smul]
      exact Finset.sum_congr rfl fun β hβ ↦ by rw [hmon β hβ, smul_smul]
  have hshift : HasSum (fun k ↦ mvHomogeneousEval (φ i) (k + 1) x)
      (f i x - MvPowerSeries.constantCoeff (φ i)) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (hf i)
  have hg_hasSum : HasSum g (MvPowerSeries.constantCoeff (φ i) • 1 +
      (f i x - MvPowerSeries.constantCoeff (φ i)) • uniformMeanFieldProj N) := by
    refine (hasSum_nat_add_iff' 1).mp ?_; rw [Finset.sum_range_one, hg0, add_sub_cancel_left]
    simpa only [hg_succ] using hshift.smul_const (uniformMeanFieldProj N)
  rw [mvNoncommMatrixMap_def, hg_hasSum.tsum_eq, const_add_smul_uniformMeanFieldProj_mulVec_ones]

/-- On `0 ≤ x_r`, evaluating `mvPedsMixedCommField` on `r ↦ x r • 1` gives `i ↦ f_i(x) • 1`. -/
theorem mvPedsMixedCommField_homogeneous_eval {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (α : ℝ) (x : Fin m → ℝ)
    (hx : ∀ r : Fin m, 0 ≤ x r)
    (hf : ∀ i : Fin m, HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsMixedCommField φ (uniformMeanFieldProj N)
      (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N)
      (fun r ↦ x r • onesVec N) = fun i ↦ f i x • onesVec N := by
  ext i s; rw [mvPedsMixedCommField_apply, standardDecay_uniformMeanFieldProj_smul_ones, add_zero]
  have hslice : ∀ k : ℕ, (∑ β ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff β (φ i) •
        (uniformMeanFieldProj N * diagMat (fun j ↦
          (∏ r : Fin m, (x r • onesVec N) j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹))) ^ (k + 1)) =
      mvHomogeneousEval (φ i) (k + 1) x • uniformMeanFieldProj N := fun k ↦ by
    rw [mvHomogeneousEval_def, Finset.sum_smul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hp : 0 ≤ ∏ r : Fin m, x r ^ β r := Finset.prod_nonneg fun r _ ↦ pow_nonneg (hx r) _
    have hdiag : diagMat (fun j : Fin N ↦
          (∏ r : Fin m, (x r • onesVec N) j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) =
        ((∏ r : Fin m, x r ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) • 1 := by
      ext a b; simp [diagMat_apply, Matrix.one_apply]
    rw [hdiag, mul_smul_comm, mul_one, smul_pow, uniformMeanFieldProj_pow_succ,
      ← Real.rpow_natCast, ← Real.rpow_mul hp,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), Real.rpow_one, smul_smul]
  have hshift : HasSum (fun k ↦ mvHomogeneousEval (φ i) (k + 1) x)
      (f i x - MvPowerSeries.constantCoeff (φ i)) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (hf i)
  rw [mvMixedCommMatrixMap_def]; simp_rw [hslice]
  rw [(hshift.smul_const (uniformMeanFieldProj N)).tsum_eq,
    const_add_smul_uniformMeanFieldProj_mulVec_ones]

/-- Homogeneous equilibrium equivalence for `mvPedsCommField` with `Ω₁` and `standardDecay`. -/
theorem coro_multibanality_comm_homogeneous_equilibrium_iff {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (α : ℝ) (x : Fin m → ℝ)
    (hf : ∀ i : Fin m, HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsCommField φ (uniformMeanFieldProj N) (fun _ ↦ standardDecay α (uniformMeanFieldProj N))
      (fun _ ↦ onesVec N) (fun r ↦ x r • onesVec N) = 0 ↔ ∀ i : Fin m, f i x = 0 := by
  rw [mvPedsCommField_homogeneous_eval φ f α x hf, funext_iff]
  exact forall_congr' fun _ ↦ by simp [smul_eq_zero, onesVec_ne_zero]

/-- Homogeneous equilibrium equivalence for `mvPedsNoncommField` with `Ω₁` and `standardDecay`. -/
theorem coro_multibanality_noncomm_homogeneous_equilibrium_iff {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (S : VariableOrdering m)
    (α : ℝ) (x : Fin m → ℝ) (hf : ∀ i, HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsNoncommField φ S (uniformMeanFieldProj N)
      (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N)
      (fun r ↦ x r • onesVec N) = 0 ↔ ∀ i : Fin m, f i x = 0 := by
  rw [mvPedsNoncommField_homogeneous_eval φ f S α x hf, funext_iff]
  exact forall_congr' fun _ ↦ by simp [smul_eq_zero, onesVec_ne_zero]

/-- Homogeneous equilibrium equivalence for `mvPedsMixedCommField` on `0 ≤ x_r`. -/
theorem coro_multibanality_mixedComm_homogeneous_equilibrium_iff {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (α : ℝ) (x : Fin m → ℝ)
    (hx : ∀ r, 0 ≤ x r) (hf : ∀ i, HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsMixedCommField φ (uniformMeanFieldProj N)
      (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N)
      (fun r ↦ x r • onesVec N) = 0 ↔ ∀ i : Fin m, f i x = 0 := by
  rw [mvPedsMixedCommField_homogeneous_eval φ f α x hx hf, funext_iff]
  exact forall_congr' fun _ ↦ by simp [smul_eq_zero, onesVec_ne_zero]

private lemma one_sub_mulVec_pedsStep_standardDecay {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (F : Matrix (Fin N) (Fin N) ℝ) (b Y : Fin N → ℝ) (α : ℝ) :
    (1 - Ω) *ᵥ pedsStep Ω F b (standardDecay α Ω Y) = -α • ((1 - Ω) *ᵥ Y) := by
  rw [pedsStep_def, standardDecay_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    show (1 - Ω) * Ω = 0 by rw [sub_mul, one_mul, hΩ.eq, sub_self], Matrix.zero_mulVec, zero_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ.one_sub.eq]

/-- Exponential decay `(1 - Ω) *ᵥ X t i = e^{-α t} • ((1 - Ω) *ᵥ X 0 i)` of PEDS deviations. -/
theorem coro_multibanality_deviation_eq_exp_smul {m N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) {F : ℝ → Fin m → Matrix (Fin N) (Fin N) ℝ} {b : Fin m → Fin N → ℝ}
    {α : ℝ} {X : ℝ → Fin m → Fin N → ℝ} (hX : ∀ (t : ℝ) (i : Fin m),
      HasDerivAt (fun s ↦ X s i) (pedsStep Ω (F t i) (b i) (standardDecay α Ω (X t i))) t)
    (t : ℝ) (i : Fin m) : (1 - Ω) *ᵥ X t i = Real.exp (-α * t) • ((1 - Ω) *ᵥ X 0 i) := by
  let L := (1 - Ω).mulVecLin.toContinuousLinearMap
  have hdev : ∀ s : ℝ, HasDerivAt (fun r ↦ (1 - Ω) *ᵥ X r i) (-α • ((1 - Ω) *ᵥ X s i)) s := by
    intro s; have hd := HasFDerivAt.comp_hasDerivAt s L.hasFDerivAt (hX s i)
    change HasDerivAt (fun r ↦ (1 - Ω) *ᵥ X r i)
      ((1 - Ω) *ᵥ pedsStep Ω (F s i) (b i) (standardDecay α Ω (X s i))) s at hd
    rwa [one_sub_mulVec_pedsStep_standardDecay hΩ] at hd
  ext j; let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * ((1 - Ω) *ᵥ X s i) j
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hc : HasDerivAt (fun r ↦ ((1 - Ω) *ᵥ X r i) j) (-α * ((1 - Ω) *ᵥ X s i) j) s := by
      simpa [Pi.smul_apply] using (hasDerivAt_pi.mp (hdev s)) j
    convert (by simpa [mul_one] using ((hasDerivAt_id s).const_mul α).exp :
      HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s).mul hc using 1; ring
  simpa [g, ← mul_assoc, ← Real.exp_add] using congr_arg (Real.exp (-α * t) * ·)
    (is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0)

/-- For `0 < α`, the complementary deviation `(1 - Ω) *ᵥ X t i` converges to `0` as `t → +∞`. -/
theorem coro_multibanality_deviation_tendsto_zero {m N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) {F : ℝ → Fin m → Matrix (Fin N) (Fin N) ℝ} {b : Fin m → Fin N → ℝ}
    {α : ℝ} (hα : 0 < α) {X : ℝ → Fin m → Fin N → ℝ} (hX : ∀ (t : ℝ) (i : Fin m),
      HasDerivAt (fun s ↦ X s i) (pedsStep Ω (F t i) (b i) (standardDecay α Ω (X t i))) t)
    (i : Fin m) : Tendsto (fun t ↦ (1 - Ω) *ᵥ X t i) atTop (𝓝 0) := by
  rw [funext fun t ↦ coro_multibanality_deviation_eq_exp_smul hΩ hX t i]
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)).smul_const
    ((1 - Ω) *ᵥ X 0 i)

private lemma eq_smul_ones_of_pedsStep_uniformMeanFieldProj_eq_zero {N : ℕ} [NeZero N]
    {F : Matrix (Fin N) (Fin N) ℝ} {b Y : Fin N → ℝ} {α : ℝ} (hα : α ≠ 0)
    (h0 : pedsStep (uniformMeanFieldProj N) F b
      (standardDecay α (uniformMeanFieldProj N) Y) = 0) :
    Y = pedsProjection (uniformMeanFieldProj N) Y • onesVec N := by
  have h1 := congr_arg ((1 - uniformMeanFieldProj N) *ᵥ ·) h0
  rwa [one_sub_mulVec_pedsStep_standardDecay (isIdempotentElem_uniformMeanFieldProj N),
    Matrix.mulVec_zero, smul_eq_zero, neg_eq_zero, or_iff_right hα,
    one_sub_uniformMeanFieldProj_mulVec, sub_eq_zero, ← pedsProjection_uniformMeanFieldProj] at h1

private lemma peds_equilibrium_iff {m N : ℕ} {V : (Fin m → Fin N → ℝ) → Fin m → Fin N → ℝ}
    {f : Fin m → (Fin m → ℝ) → ℝ} {XStar : Fin m → Fin N → ℝ}
    (hstep : V XStar = 0 →
      ∀ i, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N)
    (hhom : V (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r) • onesVec N) = 0 ↔
      ∀ i, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0) :
    V XStar = 0 ↔
      (∀ i : Fin m, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N) ∧
        ∀ i : Fin m, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0 :=
  ⟨fun h0 ↦ let hh := hstep h0; ⟨hh, hhom.mp (by rwa [← funext hh])⟩,
   fun ⟨hh, hf0⟩ ↦ by rw [funext hh]; exact hhom.mpr hf0⟩

/-- Equilibrium characterization for `mvPedsCommField` with `Ω₁` and `α ≠ 0`. -/
theorem coro_multibanality_comm_equilibrium_iff {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) {α : ℝ} (hα : α ≠ 0)
    (XStar : Fin m → Fin N → ℝ)
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsCommField φ (uniformMeanFieldProj N) (fun _ ↦ standardDecay α (uniformMeanFieldProj N))
      (fun _ ↦ onesVec N) XStar = 0 ↔
      (∀ i : Fin m, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N) ∧
        ∀ i : Fin m, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0 :=
  peds_equilibrium_iff (fun h0 i ↦ eq_smul_ones_of_pedsStep_uniformMeanFieldProj_eq_zero hα
    (by have hi := congr_fun h0 i; rwa [mvPedsCommField_def, Pi.zero_apply] at hi))
    (coro_multibanality_comm_homogeneous_equilibrium_iff φ f α _ fun i ↦ hf i _)

/-- Equilibrium characterization for `mvPedsNoncommField` with `Ω₁` and `α ≠ 0`. -/
theorem coro_multibanality_noncomm_equilibrium_iff {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (S : VariableOrdering m)
    {α : ℝ} (hα : α ≠ 0) (XStar : Fin m → Fin N → ℝ)
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsNoncommField φ S (uniformMeanFieldProj N)
      (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N) XStar = 0 ↔
      (∀ i : Fin m, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N) ∧
        ∀ i : Fin m, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0 :=
  peds_equilibrium_iff (fun h0 i ↦ eq_smul_ones_of_pedsStep_uniformMeanFieldProj_eq_zero hα
    (by have hi := congr_fun h0 i; rwa [mvPedsNoncommField_def, Pi.zero_apply] at hi))
    (coro_multibanality_noncomm_homogeneous_equilibrium_iff φ f S α _ fun i ↦ hf i _)

/-- Equilibrium characterization for `mvPedsMixedCommField` on `0 ≤ XStar r s` with `α ≠ 0`. -/
theorem coro_multibanality_mixedComm_equilibrium_iff {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) {α : ℝ} (hα : α ≠ 0)
    (XStar : Fin m → Fin N → ℝ) (hX : ∀ (r : Fin m) (s : Fin N), 0 ≤ XStar r s)
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x)) :
    mvPedsMixedCommField φ (uniformMeanFieldProj N)
      (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N) XStar = 0 ↔
      (∀ i : Fin m, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N) ∧
        ∀ i : Fin m, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0 := by
  have hx_nn : ∀ r : Fin m, 0 ≤ pedsProjection (uniformMeanFieldProj N) (XStar r) := fun r ↦ by
    rw [pedsProjection_uniformMeanFieldProj, meanVal_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun s _ ↦ hX r s)
  exact peds_equilibrium_iff (fun h0 i ↦ eq_smul_ones_of_pedsStep_uniformMeanFieldProj_eq_zero hα
    (by have hi := congr_fun h0 i; rwa [mvPedsMixedCommField_def, Pi.zero_apply] at hi))
    (coro_multibanality_mixedComm_homogeneous_equilibrium_iff φ f α _ hx_nn fun i ↦ hf i _)

private lemma abs_monomial_le {m : ℕ} (x : Fin m → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ r, |x r| ≤ R) (α : Fin m → ℕ) : |∏ r : Fin m, x r ^ α r| ≤ R ^ ∑ r : Fin m, α r := by
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  suffices ∀ s : Finset (Fin m), (∏ r ∈ s, |x r ^ α r|) ≤ ∏ r ∈ s, R ^ α r from this _
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx a) _) ih
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg hR _)

private lemma continuous_of_entire_mvPowerSeries {m : ℕ} {φ : MvPowerSeries (Fin m) ℝ}
    {f : (Fin m → ℝ) → ℝ} (hconv : ∀ R : ℝ, 0 ≤ R → Summable (fun k ↦ mvDegreeNorm φ k * R ^ k))
    (hf : ∀ x, HasSum (fun k : ℕ ↦ mvHomogeneousEval φ k x) (f x)) : Continuous f := by
  rw [show f = fun x ↦ ∑' k, mvHomogeneousEval φ k x from funext fun x ↦ (hf x).tsum_eq.symm,
    continuous_iff_continuousAt]
  intro x₀; let R : ℝ := ‖x₀‖ + 1; have hR_pos : 0 < R := by positivity
  have hck : ∀ k : ℕ, ContinuousOn (mvHomogeneousEval φ k) (Metric.closedBall 0 R) := fun k ↦ by
    rw [show mvHomogeneousEval φ k = fun x ↦ ∑ α ∈ homogeneousFinsupps m k,
      MvPowerSeries.coeff α φ * ∏ r : Fin m, x r ^ α r from funext (mvHomogeneousEval_def φ k)]
    exact (by fun_prop : Continuous _).continuousOn
  have hbd : ∀ (k : ℕ) (x : Fin m → ℝ), x ∈ Metric.closedBall (0 : Fin m → ℝ) R →
      ‖mvHomogeneousEval φ k x‖ ≤ mvDegreeNorm φ k * R ^ k := fun k x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [mvHomogeneousEval_def]
    refine (norm_sum_le _ _).trans ?_; rw [mvDegreeNorm_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun α hα ↦ ?_; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [mem_homogeneousFinsupps_iff.mp hα] using
      abs_monomial_le x hR_pos.le (fun r ↦ (norm_le_pi_norm x r).trans hx) (fun r ↦ α r)
  exact (continuousOn_tsum hck (hconv R hR_pos.le) hbd).continuousAt
    (Metric.closedBall_mem_nhds_of_mem (by simp [R, dist_zero_right]))

private lemma eq_zero_of_trajectory_tendsto {m N : ℕ}
    {V : (Fin m → Fin N → ℝ) → Fin m → Fin N → ℝ} {X : ℝ → Fin m → Fin N → ℝ}
    {XStar : Fin m → Fin N → ℝ}
    (hVlim : ∀ (i : Fin m) (s : Fin N), Tendsto (fun t ↦ V (X t) i s) atTop (𝓝 (V XStar i s)))
    (hX : ∀ (t : ℝ) (i : Fin m), HasDerivAt (fun r ↦ X r i) (V (X t) i) t)
    (hlim : Tendsto X atTop (𝓝 XStar)) : V XStar = 0 := by
  ext i s; let g : ℝ → ℝ := fun t ↦ X t i s; let L : ℝ := V XStar i s
  have hg : ∀ t : ℝ, HasDerivAt g (V (X t) i s) t := fun t ↦ (hasDerivAt_pi.mp (hX t i)) s
  have hgli : Tendsto g atTop (𝓝 (XStar i s)) :=
    ((by fun_prop : Continuous fun Y : Fin m → Fin N → ℝ ↦ Y i s).tendsto XStar).comp hlim
  have hshift : Tendsto (fun t : ℝ ↦ g (t + 1)) atTop (𝓝 (XStar i s)) :=
    hgli.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hd1 : Tendsto (fun t : ℝ ↦ g (t + 1) - g t) atTop (𝓝 0) := by
    simpa only [sub_self] using hshift.sub hgli
  have hd2 : Tendsto (fun t : ℝ ↦ g (t + 1) - g t) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (hVlim i s)) (ε / 2) (half_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩; let h : ℝ → ℝ := fun r ↦ g r - L * r
    have hh : ∀ r ∈ Set.Icc t (t + 1),
        HasDerivWithinAt h (V (X r) i s - L) (Set.Icc t (t + 1)) r := fun r _ ↦
      ((hg r).sub (by simpa [mul_one] using (hasDerivAt_id r).const_mul L)).hasDerivWithinAt
    have hmvt := (convex_Icc t (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le hh
      (fun r hr ↦ (hT r (ht.trans hr.1)).le) (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
    have heq : h (t + 1) - h t = (g (t + 1) - g t) - L := by dsimp [h]; ring
    rw [show ‖(t + 1 : ℝ) - t‖ = 1 by simp, mul_one] at hmvt; rw [dist_eq_norm, ← heq]; linarith
  exact tendsto_nhds_unique hd2 hd1

/-- Trajectory-limit fixed-point theorem for `mvPedsCommField` with `Ω₁` and `0 < α`. -/
theorem coro_multibanality_comm_tendsto_equilibrium {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) {α : ℝ} (hα : 0 < α)
    {X : ℝ → Fin m → Fin N → ℝ} {XStar : Fin m → Fin N → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (hX : ∀ (t : ℝ) (i : Fin m), HasDerivAt (fun s ↦ X s i) (mvPedsCommField φ
      (uniformMeanFieldProj N) (fun _ ↦ standardDecay α (uniformMeanFieldProj N))
      (fun _ ↦ onesVec N) (X t) i) t) (hlim : Tendsto X atTop (𝓝 XStar)) :
    (∀ i : Fin m, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N) ∧
      mvPedsCommField φ (uniformMeanFieldProj N)
        (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N) XStar = 0 ∧
      ∀ i : Fin m, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0 := by
  let V := mvPedsCommField φ (uniformMeanFieldProj N)
    (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N)
  have hcont : ∀ (i : Fin m) (s : Fin N), Continuous (fun Y ↦ V Y i s) := fun i s ↦ by
    have := continuous_of_entire_mvPowerSeries (hconv i) (hf i)
    have hrew : (fun Y ↦ V Y i s) = fun Y ↦ (N : ℝ)⁻¹ * (∑ j : Fin N, f i (fun r ↦ Y r j)) +
        (-α * (Y i s - (N : ℝ)⁻¹ * ∑ j : Fin N, Y i j)) := by
      ext1 Y; dsimp [V]; rw [mvPedsCommField_apply, mvCommMatrixMap_eq_diagMat (fun j ↦ hf i _),
        diagMat_mulVec_ones, uniformMeanFieldProj_mulVec, standardDecay_def,
        one_sub_uniformMeanFieldProj_mulVec, meanVal_def, meanVal_def]; simp
    rw [hrew]; fun_prop
  have hV0 := eq_zero_of_trajectory_tendsto (fun i s ↦ ((hcont i s).tendsto _).comp hlim) hX hlim
  have heq := (coro_multibanality_comm_equilibrium_iff φ f hα.ne' XStar hf).mp hV0
  exact ⟨heq.1, hV0, heq.2⟩

/-- Trajectory-limit fixed-point theorem for `mvPedsNoncommField` with `Ω₁` and `0 < α`. -/
theorem coro_multibanality_noncomm_tendsto_equilibrium {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) (S : VariableOrdering m)
    {α : ℝ} (hα : 0 < α) {X : ℝ → Fin m → Fin N → ℝ} {XStar : Fin m → Fin N → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (hX : ∀ (t : ℝ) (i : Fin m), HasDerivAt (fun s ↦ X s i) (mvPedsNoncommField φ S
      (uniformMeanFieldProj N) (fun _ ↦ standardDecay α (uniformMeanFieldProj N))
      (fun _ ↦ onesVec N) (X t) i) t) (hlim : Tendsto X atTop (𝓝 XStar)) :
    (∀ i : Fin m, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N) ∧
      mvPedsNoncommField φ S (uniformMeanFieldProj N)
        (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N) XStar = 0 ∧
      ∀ i : Fin m, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0 := by
  let V := mvPedsNoncommField φ S (uniformMeanFieldProj N)
    (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N)
  have hcont : ∀ (i : Fin m) (s : Fin N), Continuous (fun Y ↦ V Y i s) := fun i s ↦ by
    have := continuous_of_entire_mvPowerSeries (hconv i) (hf i)
    have hrew : (fun Y ↦ V Y i s) = fun Y ↦ f i (fun r ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, Y r j) +
        (-α * (Y i s - (N : ℝ)⁻¹ * ∑ j : Fin N, Y i j)) := by
      ext1 Y; dsimp [V]; rw [(cor_independence φ f S S _ Y hconv (fun j ↦ hf j _)).2 i,
        standardDecay_def, one_sub_uniformMeanFieldProj_mulVec]; simp [meanVal_def]
    rw [hrew]; fun_prop
  have hV0 := eq_zero_of_trajectory_tendsto (fun i s ↦ ((hcont i s).tendsto _).comp hlim) hX hlim
  have heq := (coro_multibanality_noncomm_equilibrium_iff φ f S hα.ne' XStar hf).mp hV0
  exact ⟨heq.1, hV0, heq.2⟩

private lemma rpow_prod_nonneg_le {m N : ℕ} {Y : Fin m → Fin N → ℝ} (hYK : ∀ r j, 0 ≤ Y r j)
    {B : ℝ} (hB : 0 ≤ B) (hYB : ∀ r j, Y r j ≤ B) {k : ℕ} {β : Fin m →₀ ℕ}
    (hβ : β ∈ homogeneousFinsupps m (k + 1)) (j : Fin N) :
    0 ≤ (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹) ∧
      (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹) ≤ B := by
  have hp0 : 0 ≤ ∏ r : Fin m, Y r j ^ β r := Finset.prod_nonneg fun r _ ↦ pow_nonneg (hYK r j) _
  have hpB : ∏ r : Fin m, Y r j ^ β r ≤ B ^ (k + 1) := by
    have habs := abs_monomial_le (fun r ↦ Y r j) hB
      (fun r ↦ by rw [abs_of_nonneg (hYK r j)]; exact hYB r j) (fun r ↦ β r)
    rwa [abs_of_nonneg hp0, mem_homogeneousFinsupps_iff.mp hβ] at habs
  refine ⟨Real.rpow_nonneg hp0 _, (Real.rpow_le_rpow hp0 hpB (by positivity)).trans_eq ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), Real.rpow_one]

private lemma norm_mixedComm_scalar_slice_le {m N : ℕ} [NeZero N] (φ : MvPowerSeries (Fin m) ℝ)
    {Y : Fin m → Fin N → ℝ} (hYK : ∀ r j, 0 ≤ Y r j) {B : ℝ} (hB : 0 ≤ B)
    (hYB : ∀ r j, Y r j ≤ B) (k : ℕ) :
    ‖∑ β ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff β φ *
      meanVal (fun j ↦ (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ^ (k + 1)‖ ≤
      mvDegreeNorm φ (k + 1) * B ^ (k + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  refine (norm_sum_le _ _).trans ?_; rw [mvDegreeNorm_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun β hβ ↦ ?_; simp only [norm_mul, Real.norm_eq_abs, abs_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (abs_nonneg _)
  have hmean0 : 0 ≤ meanVal (fun j ↦ (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) := by
    rw [meanVal_def]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ (rpow_prod_nonneg_le hYK hB hYB hβ j).1)
  rw [abs_of_nonneg hmean0, meanVal_def]
  have hs : (∑ j : Fin N, (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ≤ N * B :=
    (Finset.sum_le_sum fun j _ ↦ (rpow_prod_nonneg_le hYK hB hYB hβ j).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (inv_mul_cancel_left₀ hN_pos.ne' B)

/-- Trajectory-limit fixed-point theorem for `mvPedsMixedCommField` on `0 ≤ X t r s`. -/
theorem coro_multibanality_mixedComm_tendsto_equilibrium {m N : ℕ} [NeZero N]
    (φ : Fin m → MvPowerSeries (Fin m) ℝ) (f : Fin m → (Fin m → ℝ) → ℝ) {α : ℝ} (hα : 0 < α)
    {X : ℝ → Fin m → Fin N → ℝ} {XStar : Fin m → Fin N → ℝ}
    (hnonneg : ∀ (t : ℝ) (r : Fin m) (s : Fin N), 0 ≤ X t r s)
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (hX : ∀ (t : ℝ) (i : Fin m), HasDerivAt (fun s ↦ X s i) (mvPedsMixedCommField φ
      (uniformMeanFieldProj N) (fun _ ↦ standardDecay α (uniformMeanFieldProj N))
      (fun _ ↦ onesVec N) (X t) i) t) (hlim : Tendsto X atTop (𝓝 XStar)) :
    (∀ i : Fin m, XStar i = pedsProjection (uniformMeanFieldProj N) (XStar i) • onesVec N) ∧
      mvPedsMixedCommField φ (uniformMeanFieldProj N)
        (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N) XStar = 0 ∧
      ∀ i : Fin m, f i (fun r ↦ pedsProjection (uniformMeanFieldProj N) (XStar r)) = 0 := by
  let V := mvPedsMixedCommField φ (uniformMeanFieldProj N)
    (fun _ ↦ standardDecay α (uniformMeanFieldProj N)) (fun _ ↦ onesVec N)
  let K : Set (Fin m → Fin N → ℝ) := {Y | ∀ r j, 0 ≤ Y r j}
  have hXStar_nn : XStar ∈ K := fun r s ↦ ge_of_tendsto
    (((by fun_prop : Continuous fun Y : Fin m → Fin N → ℝ ↦ Y r s).tendsto XStar).comp hlim)
    (Filter.Eventually.of_forall fun t ↦ hnonneg t r s)
  have hVlim : ∀ (i : Fin m) (s : Fin N), Tendsto (fun t ↦ V (X t) i s) atTop
      (𝓝 (V XStar i s)) := fun i s ↦ by
    let term (k : ℕ) (Y : Fin m → Fin N → ℝ) : ℝ := ∑ β ∈ homogeneousFinsupps m (k + 1),
      MvPowerSeries.coeff β (φ i) *
        meanVal (fun j ↦ (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ^ (k + 1)
    let g : (Fin m → Fin N → ℝ) → ℝ := fun Y ↦ (MvPowerSeries.constantCoeff (φ i) +
      ∑' k : ℕ, term k Y) + (-α * (Y i s - (N : ℝ)⁻¹ * ∑ j : Fin N, Y i j))
    have hrew : ∀ Y ∈ K, V Y i s = g Y := fun Y hYK ↦ by
      have hYB : ∀ r j, Y r j ≤ ‖Y‖ + 1 := fun r j ↦ ((le_abs_self _).trans
        ((norm_le_pi_norm (Y r) j).trans (norm_le_pi_norm Y r))).trans (by linarith)
      have hsum_k : Summable (fun k : ℕ ↦ ∑ β ∈ homogeneousFinsupps m (k + 1),
          MvPowerSeries.coeff β (φ i) • (uniformMeanFieldProj N * diagMat (fun j ↦
            (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹))) ^ (k + 1)) := by
        have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
        open scoped Norms.Operator in
        refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
          (hconv i (‖uniformMeanFieldProj N‖ * (‖Y‖ + 1)) (by positivity))) fun k ↦ ?_
        refine (norm_sum_le _ _).trans ?_; rw [mvDegreeNorm_def, Finset.sum_mul]
        refine Finset.sum_le_sum fun β hβ ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) ?_ _)) (abs_nonneg _)
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [diagMat_def, Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
        intro j; obtain ⟨h0, hle⟩ := rpow_prod_nonneg_le hYK (by positivity) hYB hβ j
        rwa [Real.norm_eq_abs, abs_of_nonneg h0]
      have hsc_sum : Summable (fun k ↦ term k Y) := Summable.of_norm_bounded
        ((summable_nat_add_iff 1).mpr (hconv i (‖Y‖ + 1) (by positivity)))
        (norm_mixedComm_scalar_slice_le (φ i) hYK (by positivity) hYB)
      have hm := hasSum_mulVec hsum_k.hasSum (onesVec N)
      have hterm : (fun k : ℕ ↦ (∑ β ∈ homogeneousFinsupps m (k + 1),
            MvPowerSeries.coeff β (φ i) • (uniformMeanFieldProj N * diagMat (fun j ↦
              (∏ r : Fin m, Y r j ^ β r) ^ (((k + 1 : ℕ) : ℝ)⁻¹))) ^ (k + 1)) *ᵥ onesVec N) =
          fun k : ℕ ↦ term k Y • onesVec N := by
        ext1 k; rw [finset_sum_mulVec]; simp_rw [Matrix.smul_mulVec,
          pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, smul_smul, ← Finset.sum_smul]; rfl
      rw [hterm] at hm; dsimp [V]
      rw [mvPedsMixedCommField_apply, mvMixedCommMatrixMap_def, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hm.unique (hsc_sum.hasSum.smul_const (onesVec N)),
        ← add_smul, Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones, standardDecay_def,
        one_sub_uniformMeanFieldProj_mulVec]; simp [g, term, meanVal_def]
    let R : ℝ := ‖XStar‖ + 1; let S_nbd : Set (Fin m → Fin N → ℝ) := K ∩ Metric.closedBall 0 R
    have hck : ∀ k : ℕ, ContinuousOn (term k) S_nbd := fun k ↦ by
      dsimp only [term]; simp_rw [meanVal_def]
      refine Continuous.continuousOn ?_; fun_prop (disch := exact Or.inr (by positivity))
    have htsum_cont : ContinuousOn (fun Y ↦ ∑' k : ℕ, term k Y) S_nbd :=
      continuousOn_tsum hck ((summable_nat_add_iff 1).mpr (hconv i R (by positivity)))
        fun k Y hY ↦ norm_mixedComm_scalar_slice_le (φ i) hY.1 (by positivity) (fun r j ↦
          ((le_abs_self _).trans ((norm_le_pi_norm (Y r) j).trans (norm_le_pi_norm Y r))).trans
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hY.2)) k
    have hg_cont : ContinuousOn g S_nbd :=
      (continuousOn_const.add htsum_cont).add (by fun_prop : Continuous _).continuousOn
    have hX_S : Tendsto X atTop (𝓝[S_nbd] XStar) := tendsto_nhdsWithin_iff.mpr ⟨hlim,
      (Filter.Eventually.of_forall fun t ↦ hnonneg t).and (hlim.eventually
        (Metric.closedBall_mem_nhds_of_mem (by simp [R, dist_zero_right])))⟩
    simpa only [Function.comp_def, ← hrew _ hXStar_nn, ← fun t ↦ hrew (X t) (hnonneg t)] using
      (hg_cont.continuousWithinAt ⟨hXStar_nn,
        Metric.mem_closedBall.mpr (by simp [R, dist_zero_right])⟩).tendsto.comp hX_S
  have hV0 := eq_zero_of_trajectory_tendsto hVlim hX hlim
  have heq := (coro_multibanality_mixedComm_equilibrium_iff φ f hα.ne' XStar hXStar_nn hf).mp hV0
  exact ⟨heq.1, hV0, heq.2⟩

private lemma coeff_two_monomials (a b β : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff β ((MvPolynomial.monomial a (1 : ℝ) +
      MvPolynomial.monomial b 1).toMvPowerSeries) =
      (if β = a then 1 else 0) + (if β = b then 1 else 0) := by
  classical change (MvPolynomial.monomial a (1 : ℝ) + MvPolynomial.monomial b 1).coeff β = _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]; congr 1 <;> split_ifs with h1 h2 <;> simp_all

/-- Counterexample showing that at `x* = (1, -1)` of `f₀(x) = 1 + x₀ x₁`, `f₁(x) = x₀ + x₁`,
`x* ⊗ 1` is not an equilibrium of `mvPedsMixedCommField`, nor for any real root map `ρ`. -/
theorem mixedComm_not_equilibrium_at_signed_target_fixedPoint :
    let φ : Fin 2 → MvPowerSeries (Fin 2) ℝ :=
      ![(1 + MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).toMvPowerSeries,
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).toMvPowerSeries]
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun x ↦ 1 + x 0 * x 1, fun x ↦ x 0 + x 1]
    let xStar : Fin 2 → ℝ := ![1, -1]
    (∀ (i : Fin 2) (x : Fin 2 → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x)) ∧
      (∀ i : Fin 2, f i xStar = 0) ∧
      mvPedsMixedCommField φ (uniformMeanFieldProj 2)
        (fun _ ↦ standardDecay 1 (uniformMeanFieldProj 2)) (fun _ ↦ onesVec 2)
        (fun r ↦ xStar r • onesVec 2) 0 ≠ 0 ∧
      ∀ ρ : ℝ → ℝ, ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (uniformMeanFieldProj 2 * diagMat (fun _ ↦ ρ (xStar 0 * xStar 1))) ^ 2) *ᵥ
        onesVec 2 ≠ 0 := by
  dsimp only; let e₀₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set z : ℝ := (![1, -1] : Fin 2 → ℝ) 0 * (![1, -1] : Fin 2 → ℝ) 1
  have htwo : ∀ (a b : Fin 2 →₀ ℕ) (x : Fin 2 → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval
      ((MvPolynomial.monomial a (1 : ℝ) + MvPolynomial.monomial b 1).toMvPowerSeries) k x)
      ((∏ r : Fin 2, x r ^ a r) + ∏ r : Fin 2, x r ^ b r) := fun a b x ↦ by
    have heval : ∀ k : ℕ, mvHomogeneousEval
        ((MvPolynomial.monomial a (1 : ℝ) + MvPolynomial.monomial b 1).toMvPowerSeries) k x =
        (if k = ∑ r : Fin 2, a r then ∏ r : Fin 2, x r ^ a r else 0) +
          (if k = ∑ r : Fin 2, b r then ∏ r : Fin 2, x r ^ b r else 0) := fun k ↦ by
      classical rw [mvHomogeneousEval_def]; simp_rw [coeff_two_monomials, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        mem_homogeneousFinsupps_iff, eq_comm]
    simp_rw [heval]; exact (hasSum_ite_eq _ _).add (hasSum_ite_eq _ _)
  have hP₀ : (1 + MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial 0 1 + MvPolynomial.monomial e₀₁ 1 := by simp [e₀₁, MvPolynomial.X]
  have hP₁ : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 +
        MvPolynomial.monomial (Finsupp.single 1 1) 1 := by simp [MvPolynomial.X]
  have hρ : ∀ ρ : ℝ → ℝ, ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (uniformMeanFieldProj 2 * diagMat (fun _ ↦ ρ z)) ^ 2) *ᵥ onesVec 2 ≠ 0 := fun ρ h0 ↦ by
    have hval := congr_fun h0 0
    rw [Matrix.add_mulVec, Matrix.one_mulVec, pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones,
      meanVal_def, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul,
      mul_one, Pi.zero_apply, show ((2 : ℕ) : ℝ)⁻¹ * (ρ z + ρ z) = ρ z by norm_num; ring] at hval
    nlinarith [sq_nonneg (ρ z)]
  refine ⟨fun i x ↦ ?_, fun i ↦ by fin_cases i <;> norm_num, ?_, hρ⟩
  · fin_cases i
    · simpa [hP₀, e₀₁, Fin.prod_univ_two] using htwo 0 e₀₁ x
    · simpa [hP₁, Fin.prod_univ_two] using htwo (Finsupp.single 0 1) (Finsupp.single 1 1) x
  · rw [mvPedsMixedCommField_apply, Matrix.cons_val_zero,
      standardDecay_uniformMeanFieldProj_smul_ones, add_zero]
    have he₀₁_mem : e₀₁ ∈ homogeneousFinsupps 2 2 := by
      rw [mem_homogeneousFinsupps_iff, Fin.sum_univ_two]; simp [e₀₁]
    have hmc : mvMixedCommMatrixMap
        (1 + MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).toMvPowerSeries
        (uniformMeanFieldProj 2) (fun r ↦ (![1, -1] : Fin 2 → ℝ) r • onesVec 2) =
        1 + (uniformMeanFieldProj 2 * diagMat (fun _ ↦ z ^ (2⁻¹ : ℝ))) ^ 2 := by
      rw [mvMixedCommMatrixMap_def, show MvPowerSeries.constantCoeff
        (1 + MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).toMvPowerSeries = 1
        by simp, one_smul, hP₀]; congr 1; rw [tsum_eq_single 1]
      · rw [Finset.sum_eq_single e₀₁]
        · have he0 : e₀₁ ≠ 0 := by intro h; have := Finsupp.ext_iff.mp h 0; simp [e₀₁] at this
          rw [coeff_two_monomials]; simp only [he0, ↓reduceIte, zero_add, one_smul]
          congr 2; ext s; simp [e₀₁, z, Fin.prod_univ_two]
        · intro β hβ hne; have hb0 : β ≠ 0 := by rintro rfl; simp at hβ
          rw [coeff_two_monomials]; simp [hb0, hne]
        · exact fun habs ↦ (habs he₀₁_mem).elim
      · intro k hk; refine Finset.sum_eq_zero fun β hβ ↦ ?_
        have hb0 : β ≠ 0 := fun h0 ↦ Nat.succ_ne_zero k
          (by simpa [h0] using mem_homogeneousFinsupps_iff.mp hβ)
        have hbe : β ≠ e₀₁ := fun he ↦ by
          have := (mem_homogeneousFinsupps_iff.mp hβ).symm.trans
            (he ▸ mem_homogeneousFinsupps_iff.mp he₀₁_mem); omega
        rw [coeff_two_monomials]; simp [hb0, hbe]
    rw [hmc]; intro hzero; refine hρ (fun y ↦ y ^ (2⁻¹ : ℝ)) ?_
    rw [Matrix.add_mulVec, Matrix.one_mulVec, pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones]
      at hzero ⊢
    rwa [Matrix.mulVec_add, Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones] at hzero

end Papers.arxiv_2201_02355
