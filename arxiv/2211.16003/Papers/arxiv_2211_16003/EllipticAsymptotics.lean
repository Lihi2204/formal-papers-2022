module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.EllipticExtrema
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Ball Average and Shift-Difference Asymptotics for Smooth Test Functions (Elliptic Case)

Establishes the local integral-average asymptotic expansions at scale $\varepsilon \to 0^+$ for a
$C^2$ test function $\phi$ on $\mathbb{R}^N$ under standard Lean axioms:
* Ball mean value asymptotic expansion in terms of $\Delta \phi(x)$
  (`elliptic_ballAverage_asymptotic`).
* Symmetric shift-difference ball average expansion in terms of $\langle \nabla \phi(x), v \rangle$
  (`elliptic_shiftDiff_ballAverage_asymptotic`).

## Main declarations

* `Papers.arxiv_2211_16003.elliptic_ballAverage_asymptotic`: ball average asymptotic
  expansion in terms of $\Delta \phi(x)$.
* `Papers.arxiv_2211_16003.elliptic_shiftDiff_ballAverage_asymptotic`: symmetric shift
  difference ball average expansion in terms of $\langle \nabla \phi(x), v \rangle$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Section 2:
* : `elliptic_ballAverage_asymptotic`.
* : `elliptic_shiftDiff_ballAverage_asymptotic`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Laplacian Pointwise

/-! ### Ball Average Asymptotic Expansion -/

section BallAverage

variable {N : ℕ}

private def coordFlipCLE (i : Fin N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := (WithLp.equiv 2 (Fin N → ℝ)).symm fun k ↦ if k = i then -x k else x k
  invFun x := (WithLp.equiv 2 (Fin N → ℝ)).symm fun k ↦ if k = i then -x k else x k
  left_inv x := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply]
    split_ifs <;> ring)
  right_inv x := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply]
    split_ifs <;> ring)
  map_add' x y := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, PiLp.add_apply]
    split_ifs <;> ring)
  map_smul' c x := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    change ((WithLp.equiv 2 (Fin N → ℝ)).symm fun m ↦ if m = i then -x m else x m) k ^ 2 = x k ^ 2
    simp only [WithLp.equiv_symm_apply]
    split_ifs <;> ring

private def coordSwapCLE (i j : Fin N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := (WithLp.equiv 2 (Fin N → ℝ)).symm fun k ↦ x (Equiv.swap i j k)
  invFun x := (WithLp.equiv 2 (Fin N → ℝ)).symm fun k ↦ x (Equiv.swap i j k)
  left_inv x := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp [WithLp.equiv_apply, WithLp.equiv_symm_apply])
  right_inv x := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp [WithLp.equiv_apply, WithLp.equiv_symm_apply])
  map_add' x y := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp [WithLp.equiv_apply, WithLp.equiv_symm_apply])
  map_smul' c x := (WithLp.equiv 2 (Fin N → ℝ)).injective (funext fun k ↦ by
    simp [WithLp.equiv_apply, WithLp.equiv_symm_apply])
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Equiv.sum_comp (Equiv.swap i j) (fun k ↦ ‖x k‖ ^ 2)

private lemma continuous_integrableOn_unitBall {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin N) → F} (hf : Continuous f) :
    IntegrableOn f (Metric.ball 0 1) volume :=
  (hf.continuousOn.integrableOn_compact (ProperSpace.isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall

private lemma integrableOn_finset_sum_unitBall {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Metric.ball 0 1) volume) :
    IntegrableOn (fun z ↦ ∑ i ∈ s, f i z) (Metric.ball 0 1) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_unitBall {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Metric.ball 0 1) volume) :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∑ i ∈ s, f i z) =
      ∑ i ∈ s, ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_unitBall s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_unitBall_coord_mul_eq_zero {i j : Fin N} (hij : i ≠ j) :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i * z j) = 0 := by
  let σ := coordFlipCLE i
  have hmp : MeasurePreserving σ volume volume := σ.measurePreserving
  have hpre : σ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  have hint :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i * z j) =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, σ z i * σ z j := by
    have h1 := hmp.setIntegral_preimage_emb σ.toHomeomorph.measurableEmbedding
      (fun z ↦ z i * z j) (Metric.ball 0 1)
    rw [hpre] at h1
    exact h1.symm
  have hneg :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, σ z i * σ z j) =
        -(∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i * z j) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    simp [σ, coordFlipCLE, hij.symm]
  linarith

private lemma setIntegral_unitBall_coord_sq_eq (i j : Fin N) :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i ^ 2) =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z j ^ 2 := by
  let τ := coordSwapCLE i j
  have hmp : MeasurePreserving τ volume volume := τ.measurePreserving
  have hpre : τ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  have hint :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i ^ 2) =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, τ z i ^ 2 := by
    have h1 := hmp.setIntegral_preimage_emb τ.toHomeomorph.measurableEmbedding
      (fun z ↦ z i ^ 2) (Metric.ball 0 1)
    rw [hpre] at h1
    exact h1.symm
  rw [hint]
  refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  simp [τ, coordSwapCLE]

private lemma setIntegral_unitBall_norm_sq (hN : 1 ≤ N) :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖z‖ ^ 2) =
      ((N : ℝ) / ((N : ℝ) + 2)) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hint_on : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2)
      (Metric.ball 0 1) volume :=
    continuous_integrableOn_unitBall (by fun_prop)
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_on]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  rw [hfin]
  let μS := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  have hsphere :
      (∫ s in Ioo (0 : ℝ) 1, s ^ (N - 1) •
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μS) =
        (∫ s in Ioo (0 : ℝ) 1, s ^ (N + 1)) * μS.real univ := by
    have h1 :
        (∫ s in Ioo (0 : ℝ) 1, s ^ (N - 1) •
            ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μS) =
          ∫ s in Ioo (0 : ℝ) 1, (s ^ (N + 1) * μS.real univ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hθ :
          (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μS) =
            s ^ 2 * μS.real univ := by
        have hconst :
            (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
                ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μS) =
              ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, s ^ 2 ∂μS := by
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs.1), mem_sphere_zero_iff_norm.mp θ.2,
            mul_one]
        rw [hconst, integral_const, smul_eq_mul, mul_comm]
      rw [smul_eq_mul, hθ, ← mul_assoc, ← pow_add]
      have hexp : N - 1 + 2 = N + 1 := by omega
      rw [hexp]
    rw [h1, integral_mul_const]
  rw [hsphere]
  have hvol_sphere :
      (∫ s in Ioo (0 : ℝ) 1, s ^ (N - 1)) * μS.real univ =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    simpa [hfin, μS] using
      (TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (R := 1))
  have hint_pow : ∀ k : ℕ, (∫ s in Ioo (0 : ℝ) 1, s ^ k) = 1 / ((k : ℝ) + 1) := by
    intro k
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  rw [hint_pow (N - 1)] at hvol_sphere
  rw [hint_pow (N + 1)]
  have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hN]
    simp
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  rw [hN_cast] at hvol_sphere
  have hsphere_val : μS.real univ =
      (N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    have hmul := congrArg (fun t : ℝ ↦ (N : ℝ) * t) hvol_sphere
    field_simp [hN_ne] at hmul
    linarith
  rw [hsphere_val]
  push_cast
  field_simp [hNp2_ne]
  ring

private lemma setAverage_unitBall_coord_sq (hN : 1 ≤ N) (i : Fin N) :
    (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i ^ 2) =
      1 / ((N : ℝ) + 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  have hsum :
      (N : ℝ) * (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i ^ 2) =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖z‖ ^ 2 := by
    have h1 :
        ∑ k : Fin N, (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z k ^ 2) =
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∑ k : Fin N, z k ^ 2 := by
      refine (setIntegral_finset_sum_unitBall Finset.univ fun k _ ↦ ?_).symm
      exact continuous_integrableOn_unitBall (by fun_prop)
    have h2 :
        ∑ k : Fin N, (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z k ^ 2) =
          (N : ℝ) * (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i ^ 2) := by
      simp [setIntegral_unitBall_coord_sq_eq _ i]
    rw [← h2, h1]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [setAverage_eq, smul_eq_mul]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol_ne : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ 0 := ne_of_gt hvol_pos
  have hint_i :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i ^ 2) =
        (1 / ((N : ℝ) + 2)) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    rw [setIntegral_unitBall_norm_sq hN] at hsum
    have hmul := congrArg (fun t : ℝ ↦ (N : ℝ)⁻¹ * t) hsum
    field_simp [hN_ne, hNp2_ne] at hmul ⊢
    linarith
  rw [hint_i]
  field_simp [hvol_ne]

private lemma setAverage_unitBall_hessian (hN : 1 ≤ N)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪TauCeti.hessianOperator φ x z, z⟫_ℝ) =
      (1 / ((N : ℝ) + 2)) * Δ φ x := by
  let H := TauCeti.hessianOperator φ x
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hexpand : ∀ z : EuclideanSpace ℝ (Fin N),
      ⟪H z, z⟫_ℝ = ∑ i : Fin N, ∑ j : Fin N, (z i * z j) * ⟪H (b i), b j⟫_ℝ := by
    intro z
    have hz : z = ∑ i : Fin N, z i • b i := by
      simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr z).symm
    conv_lhs =>
      arg 2
      rw [hz]
    conv_lhs =>
      arg 3
      rw [hz]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have havg_sum :
      (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪H z, z⟫_ℝ) =
        ∑ i : Fin N, ∑ j : Fin N,
          (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i * z j) * ⟪H (b i), b j⟫_ℝ := by
    have hcongr :
        (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪H z, z⟫_ℝ) =
          ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ∑ i : Fin N, ∑ j : Fin N, (z i * z j) * ⟪H (b i), b j⟫_ℝ := by
      refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z _ ↦ hexpand z)
    rw [hcongr, setAverage_eq, smul_eq_mul, setIntegral_finset_sum_unitBall Finset.univ]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_finset_sum_unitBall Finset.univ, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_mul_const, setAverage_eq, smul_eq_mul]
        ring
      · intro j _
        exact continuous_integrableOn_unitBall (by fun_prop)
    · intro i _
      refine integrableOn_finset_sum_unitBall Finset.univ fun j _ ↦ ?_
      exact continuous_integrableOn_unitBall (by fun_prop)
  rw [havg_sum]
  have hdiag :
      (∑ i : Fin N, ∑ j : Fin N,
        (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i * z j) * ⟪H (b i), b j⟫_ℝ) =
      ∑ i : Fin N, (1 / ((N : ℝ) + 2)) * ⟪H (b i), b i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hsq :
          (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i * z i) =
            1 / ((N : ℝ) + 2) := by
        simpa [sq] using setAverage_unitBall_coord_sq hN i
      rw [hsq]
    · intro j _ hji
      have hzero :
          (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z i * z j) = 0 := by
        rw [setAverage_eq, smul_eq_mul, setIntegral_unitBall_coord_mul_eq_zero hji.symm, mul_zero]
      rw [hzero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiag, ← Finset.mul_sum]
  congr 1
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, TauCeti.inner_hessianOperator_left]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma setIntegral_ball_eq_ball_zero_add
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) :
    ∫ x in Metric.ball x₀ R, f x =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, f (y + x₀) := by
  simpa using ((measurePreserving_add_right volume x₀).setIntegral_preimage_emb
    (MeasurableEquiv.addRight x₀).measurableEmbedding f (Metric.ball x₀ R)).symm

private lemma smul_unitBall_of_pos {ε : ℝ} (hε : 0 < ε) :
    ε • Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε := by
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  ext y
  simp only [Set.mem_smul_set, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hε0]
    nlinarith
  · intro hy
    refine ⟨ε⁻¹ • y, ?_, smul_inv_smul₀ hε_ne y⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0)]
    calc ε⁻¹ * ‖y‖ < ε⁻¹ * ε := mul_lt_mul_of_pos_left hy (inv_pos.mpr hε)
      _ = 1 := inv_mul_cancel₀ hε_ne

private lemma setIntegral_unitBall_id_eq_zero :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z) = 0 := by
  let negIso : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearIsometryEquiv.neg ℝ
  have hmp : MeasurePreserving negIso volume volume := negIso.measurePreserving
  have hpre : negIso ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  have hint :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z) =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, -z := by
    have h1 := hmp.setIntegral_preimage_emb negIso.toHomeomorph.measurableEmbedding
      (fun z : EuclideanSpace ℝ (Fin N) ↦ z) (Metric.ball 0 1)
    rw [hpre] at h1
    exact h1.symm
  rw [integral_neg, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at hint
  exact (smul_eq_zero.mp hint).resolve_left two_ne_zero

private lemma volume_real_ball_of_pos (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N))
    {ε : ℝ} (hε : 0 < ε) :
    volume.real (Metric.ball x ε) =
      ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hball := Measure.addHaar_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    x (le_of_lt hε)
  simp only [Measure.real, hball, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hε) _)]

private lemma ballAverage_eq_unitBall_average (hN : 1 ≤ N) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.ballAverage volume ε φ x =
      ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ (x + ε • z) := by
  rw [TauCeti.ballAverage_eq_setAverage_ball_zero, setAverage_eq, setAverage_eq,
    smul_eq_mul, smul_eq_mul]
  have hscale := Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (fun w ↦ φ (w + x)) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) hε
  rw [smul_unitBall_of_pos hε] at hscale
  have hvol_ball := volume_real_ball_of_pos hN (0 : EuclideanSpace ℝ (Fin N)) hε
  have hε_pow_ne : ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt hε)
  have hcongr1 :
      (∫ e in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε, φ (x + e)) =
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε, φ (w + x) := by
    refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ by rw [add_comm]
  have hcongr2 :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ (x + ε • z)) =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ (ε • z + x) := by
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [add_comm]
  rw [hcongr1, hcongr2, hscale, hvol_ball, smul_eq_mul]
  field_simp [hε_pow_ne]

/-- Ball average asymptotic expansion in terms of the Laplacian for a $C^2$ function at $x$. -/
theorem elliptic_ballAverage_asymptotic (hN : 1 ≤ N) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ -φ x + TauCeti.ballAverage volume ε φ x -
        (ε ^ 2 / (2 * ((N : ℝ) + 2))) * Δ φ x)
      (fun ε ↦ ε ^ 2) := by
  rw [isLittleO_iff]
  intro c hc
  have hrem := (isLittleO_iff.mp (isLittleO_taylorTwoRem hf)) hc
  rcases Metric.eventually_nhds_iff.mp hrem with ⟨δ, hδ0, hδ⟩
  have hcont := eventually_continuousOn_closedBall hf
  filter_upwards [Ioo_mem_nhdsGT hδ0, hcont] with ε hε hεc
  have hεpos : 0 < ε := hε.1
  have hε0 : 0 ≤ ε := le_of_lt hεpos
  have hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin N) ↦ x + ε • z)
      (Metric.closedBall 0 1) (Metric.closedBall x ε) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε0]
    have hz1 : ‖z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    nlinarith
  have hcont_unit : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • z))
      (Metric.closedBall 0 1) :=
    hεc.comp (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ x + ε • z).continuousOn
      hmaps
  have hint_phi : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • z))
      (Metric.ball 0 1) volume :=
    (hcont_unit.integrableOn_compact (ProperSpace.isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hint_lin : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ⟪∇ φ x, ε • z⟫_ℝ)
      (Metric.ball 0 1) volume :=
    continuous_integrableOn_unitBall (by fun_prop)
  have hint_quad : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin N) ↦
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ε • z), ε • z⟫_ℝ)
      (Metric.ball 0 1) volume :=
    continuous_integrableOn_unitBall (by fun_prop)
  have hint_rem : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ taylorTwoRem φ x (x + ε • z))
      (Metric.ball 0 1) volume := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ taylorTwoRem φ x (x + ε • z)) =
        fun z ↦ φ (x + ε • z) - φ x - ⟪∇ φ x, ε • z⟫_ℝ -
          (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ε • z), ε • z⟫_ℝ := by
      ext z
      simp [taylorTwoRem_def]
    rw [hfun]
    exact ((hint_phi.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).sub hint_lin).sub
      hint_quad
  have hlin_zero : (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪∇ φ x, ε • z⟫_ℝ) = 0 := by
    rw [setAverage_eq, smul_eq_mul]
    have hcongr :
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪∇ φ x, ε • z⟫_ℝ) =
          ⟪∇ φ x, ε • ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z⟫_ℝ := by
      have h1 :
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪∇ φ x, ε • z⟫_ℝ) =
            ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ φ x)) (ε • z) := by
        refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
        rw [InnerProductSpace.toDual_apply_apply]
      rw [h1, ContinuousLinearMap.integral_comp_comm _
        (continuous_integrableOn_unitBall (by fun_prop)),
        integral_smul, InnerProductSpace.toDual_apply_apply]
    rw [hcongr, setIntegral_unitBall_id_eq_zero, smul_zero, inner_zero_right, mul_zero]
  have hquad_val :
      (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ε • z), ε • z⟫_ℝ) =
        (ε ^ 2 / (2 * ((N : ℝ) + 2))) * Δ φ x := by
    rw [setAverage_eq, smul_eq_mul]
    have hcongr :
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ε • z), ε • z⟫_ℝ) =
          ((1 / 2 : ℝ) * ε ^ 2) *
            ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              ⟪TauCeti.hessianOperator φ x z, z⟫_ℝ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    have havg_eq :
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪TauCeti.hessianOperator φ x z, z⟫_ℝ =
          ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪TauCeti.hessianOperator φ x z, z⟫_ℝ := by
      rw [setAverage_eq, smul_eq_mul]
    rw [hcongr, ← mul_assoc, mul_comm (volume.real (Metric.ball 0 1))⁻¹ _, mul_assoc,
      havg_eq, setAverage_unitBall_hessian hN φ x]
    have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hNp2_ne]
  have hexpand_avg :
      -φ x + TauCeti.ballAverage volume ε φ x - (ε ^ 2 / (2 * ((N : ℝ) + 2))) * Δ φ x =
        ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, taylorTwoRem φ x (x + ε • z) := by
    rw [ballAverage_eq_unitBall_average hN φ x hεpos]
    have hsplit :
        (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ (x + ε • z)) =
          (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ x) +
            (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪∇ φ x, ε • z⟫_ℝ) +
            (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ε • z), ε • z⟫_ℝ) +
            (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              taylorTwoRem φ x (x + ε • z)) := by
      have hsum_fun :
          (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • z)) =
            (fun _ ↦ φ x) + (fun z ↦ ⟪∇ φ x, ε • z⟫_ℝ) +
              (fun z ↦ (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ε • z), ε • z⟫_ℝ) +
              (fun z ↦ taylorTwoRem φ x (x + ε • z)) := by
        ext z
        simp only [Pi.add_apply, taylorTwoRem_def, add_sub_cancel_left]
        ring
      have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ φ x)
          (Metric.ball 0 1) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      rw [hsum_fun, setAverage_add ((hint_c.add hint_lin).add hint_quad) hint_rem,
        setAverage_add (hint_c.add hint_lin) hint_quad, setAverage_add hint_c hint_lin]
    have hconst_avg :
        (⨍ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ x) = φ x := by
      rw [setAverage_const (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne]
    rw [hsplit, hconst_avg, hlin_zero, hquad_val]
    ring
  rw [hexpand_avg, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε)]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
  have hint_le :
      |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, taylorTwoRem φ x (x + ε • z)| ≤
        (c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    calc |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, taylorTwoRem φ x (x + ε • z)|
        ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖taylorTwoRem φ x (x + ε • z)‖ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun z : EuclideanSpace ℝ (Fin N) ↦ taylorTwoRem φ x (x + ε • z))
      _ ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, (c * ε ^ 2) := by
          refine setIntegral_mono_on hint_rem.norm
            (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun z hz ↦ ?_
          have hz1 : ‖z‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
          have hdist : dist (x + ε • z) x < δ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0]
            nlinarith [hε.2]
          have hrem_z := hδ hdist
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0,
            Real.norm_of_nonneg (sq_nonneg _)] at hrem_z
          have hsq_le : (ε * ‖z‖) ^ 2 ≤ ε ^ 2 := by
            have hmul : ε * ‖z‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hz1 hε0
            nlinarith [mul_nonneg hε0 (norm_nonneg z)]
          exact hrem_z.trans (mul_le_mul_of_nonneg_left hsq_le (le_of_lt hc))
      _ = (c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
        |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, taylorTwoRem φ x (x + ε • z)|
      ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          ((c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hvol_pos))
    _ = c * ε ^ 2 := by
        field_simp [ne_of_gt hvol_pos]

end BallAverage

/-! ### Symmetric Shift Difference Ball Average Expansion -/

section ShiftDiffAverage

variable {N : ℕ}

private lemma shiftDiffBallMean_eq_unitBall_average (hN : 1 ≤ N)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin N)) :
    shiftDiffBallMean φ x ε v =
      ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        (φ (x + ε • (z + v)) - φ (x + ε • (z - v))) := by
  rw [shiftDiffBallMean_def, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  rw [setIntegral_ball_eq_ball_zero_add]
  have hscale := Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (fun w ↦ φ (w + x + ε • v) - φ (w + x - ε • v))
    (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) hε
  rw [smul_unitBall_of_pos hε] at hscale
  have hvol_ball := volume_real_ball_of_pos hN x hε
  have hε_pow_ne : ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt hε)
  have hcongr :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          (φ (x + ε • (z + v)) - φ (x + ε • (z - v)))) =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          (φ (ε • z + x + ε • v) - φ (ε • z + x - ε • v)) := by
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    have h1 : x + ε • (z + v) = ε • z + x + ε • v := by
      rw [smul_add]
      abel
    have h2 : x + ε • (z - v) = ε • z + x - ε • v := by
      rw [smul_sub]
      abel
    rw [h1, h2]
  rw [hcongr, hscale, hvol_ball, smul_eq_mul]
  field_simp [hε_pow_ne]

/-- Symmetric shift-difference ball average expansion in terms of
$\langle \nabla \phi(x), v \rangle$ for a $C^2$ function at $x$. -/
theorem elliptic_shiftDiff_ballAverage_asymptotic (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ 2 φ x) (v : EuclideanSpace ℝ (Fin N)) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ shiftDiffBallMean φ x ε v - 2 * ε * ⟪∇ φ x, v⟫_ℝ)
      (fun ε ↦ ε ^ 2) := by
  rw [isLittleO_iff]
  intro c hc
  let M : ℝ := 1 + ‖v‖
  have hM_pos : 0 < M := by positivity
  let c' : ℝ := c / (2 * M ^ 2)
  have hc' : 0 < c' := by positivity
  have hrem := (isLittleO_iff.mp (isLittleO_taylorTwoRem hf)) hc'
  rcases Metric.eventually_nhds_iff.mp hrem with ⟨δ, hδ0, hδ⟩
  have hcont_at : ∀ᶠ y in 𝓝 x, ContinuousAt φ y :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.continuousAt
  rcases Metric.eventually_nhds_iff.mp hcont_at with ⟨r, hr0, hr⟩
  let R : ℝ := min δ r
  have hR0 : 0 < R := lt_min hδ0 hr0
  have hRM_pos : 0 < R / M := div_pos hR0 hM_pos
  let H := TauCeti.hessianOperator φ x
  have hH_symm : ∀ u w : EuclideanSpace ℝ (Fin N), ⟪H u, w⟫_ℝ = ⟪H w, u⟫_ℝ := by
    intro u w
    simpa [H, real_inner_comm] using hf.isSelfAdjoint_hessianOperator.isSymmetric u w
  filter_upwards [Ioo_mem_nhdsGT hRM_pos] with ε hε
  have hεpos : 0 < ε := hε.1
  have hε0 : 0 ≤ ε := le_of_lt hεpos
  have hεM : ε * M < R := (lt_div_iff₀ hM_pos).mp hε.2
  have hshift_ball : ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ ≤ ‖v‖ →
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
        x + ε • (z + w) ∈ Metric.ball x R := by
    intro w hw z hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε0]
    have hz1 : ‖z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hzw : ‖z + w‖ ≤ M := by
      calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
        _ ≤ 1 + ‖v‖ := add_le_add hz1 hw
    calc ε * ‖z + w‖ ≤ ε * M := mul_le_mul_of_nonneg_left hzw hε0
      _ < R := hεM
  have hint_shift : ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ ≤ ‖v‖ →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • (z + w)))
        (Metric.ball 0 1) volume := by
    intro w hw
    have hcont_ball : ContinuousOn φ (Metric.ball x R) :=
      fun y hy ↦ (hr (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right δ r))).continuousWithinAt
    have hcont_map : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ x + ε • (z + w) := by
      fun_prop
    have hcont_on : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • (z + w)))
        (Metric.closedBall 0 1) :=
      hcont_ball.comp hcont_map.continuousOn (hshift_ball w hw)
    exact (hcont_on.integrableOn_compact (ProperSpace.isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hint_phi_pos :
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • (z + v)))
        (Metric.ball 0 1) volume :=
    hint_shift v le_rfl
  have hint_phi_neg :
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • (z - v)))
        (Metric.ball 0 1) volume := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (x + ε • (z - v))) =
        fun z ↦ φ (x + ε • (z + (-v))) := by
      ext z
      rw [sub_eq_add_neg]
    rw [hfun]
    exact hint_shift (-v) (by rw [norm_neg])
  have hint_cross :
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ 2 * ε ^ 2 * ⟪H z, v⟫_ℝ)
        (Metric.ball 0 1) volume :=
    continuous_integrableOn_unitBall (by fun_prop)
  let remDiff : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    taylorTwoRem φ x (x + ε • (z + v)) - taylorTwoRem φ x (x + ε • (z - v))
  have hexpand_pt : ∀ z : EuclideanSpace ℝ (Fin N),
      φ (x + ε • (z + v)) - φ (x + ε • (z - v)) =
        2 * ε * ⟪∇ φ x, v⟫_ℝ + 2 * ε ^ 2 * ⟪H z, v⟫_ℝ + remDiff z := by
    intro z
    have hlin :
        ⟪∇ φ x, ε • (z + v)⟫_ℝ - ⟪∇ φ x, ε • (z - v)⟫_ℝ = 2 * ε * ⟪∇ φ x, v⟫_ℝ := by
      simp only [real_inner_smul_right, inner_add_right, inner_sub_right]
      ring
    have hquad :
        (1 / 2 : ℝ) * ⟪H (ε • (z + v)), ε • (z + v)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪H (ε • (z - v)), ε • (z - v)⟫_ℝ =
          2 * ε ^ 2 * ⟪H z, v⟫_ℝ := by
      simp only [map_smul, map_add, map_sub, real_inner_smul_left, real_inner_smul_right,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hH_symm v z]
      ring
    dsimp only [remDiff, H]
    rw [taylorTwoRem_def, taylorTwoRem_def]
    simp only [add_sub_cancel_left]
    linarith [hlin, hquad]
  have hint_remDiff : IntegrableOn remDiff (Metric.ball 0 1) volume := by
    have hfun : remDiff = fun z ↦
        (φ (x + ε • (z + v)) - φ (x + ε • (z - v))) -
          2 * ε * ⟪∇ φ x, v⟫_ℝ - 2 * ε ^ 2 * ⟪H z, v⟫_ℝ := by
      ext z
      linarith [hexpand_pt z]
    rw [hfun]
    exact ((hint_phi_pos.sub hint_phi_neg).sub
      (integrableOn_const (hs := measure_ball_lt_top.ne))).sub hint_cross
  have hcross_zero :
      (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 2 * ε ^ 2 * ⟪H z, v⟫_ℝ) = 0 := by
    rw [setAverage_eq, smul_eq_mul, integral_const_mul]
    have hcongr :
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪H z, v⟫_ℝ) =
          ⟪H (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z), v⟫_ℝ := by
      have h1 :
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪H z, v⟫_ℝ) =
            ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v).comp H) z := by
        refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [h1, ContinuousLinearMap.integral_comp_comm _
        (continuous_integrableOn_unitBall (by fun_prop)),
        ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
      simp [real_inner_comm]
    rw [hcongr, setIntegral_unitBall_id_eq_zero, map_zero, inner_zero_left, mul_zero,
      mul_zero]
  have havg_eq :
      shiftDiffBallMean φ x ε v - 2 * ε * ⟪∇ φ x, v⟫_ℝ =
        ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, remDiff z := by
    rw [shiftDiffBallMean_eq_unitBall_average hN φ x hεpos v]
    have hcongr :
        (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            (φ (x + ε • (z + v)) - φ (x + ε • (z - v)))) =
          ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            (2 * ε * ⟪∇ φ x, v⟫_ℝ + 2 * ε ^ 2 * ⟪H z, v⟫_ℝ + remDiff z) := by
      refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z _ ↦ hexpand_pt z)
    have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ 2 * ε * ⟪∇ φ x, v⟫_ℝ)
        (Metric.ball 0 1) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hconst_avg :
        (⨍ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 2 * ε * ⟪∇ φ x, v⟫_ℝ) =
          2 * ε * ⟪∇ φ x, v⟫_ℝ := by
      rw [setAverage_const (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne]
    have hsum_fn :
        (fun z : EuclideanSpace ℝ (Fin N) ↦
            2 * ε * ⟪∇ φ x, v⟫_ℝ + 2 * ε ^ 2 * ⟪H z, v⟫_ℝ + remDiff z) =
          (fun _ ↦ 2 * ε * ⟪∇ φ x, v⟫_ℝ) +
            (fun z ↦ 2 * ε ^ 2 * ⟪H z, v⟫_ℝ) + remDiff := by
      ext z
      rfl
    rw [hcongr, hsum_fn, setAverage_add (hint1.add hint_cross) hint_remDiff,
      setAverage_add hint1 hint_cross, hconst_avg, hcross_zero]
    ring
  have hrem_bound : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ‖remDiff z‖ ≤ c * ε ^ 2 := by
    intro z hz
    have hz_cl : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      Metric.ball_subset_closedBall hz
    have hrem_w : ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ ≤ ‖v‖ →
        |taylorTwoRem φ x (x + ε • (z + w))| ≤ (c / 2) * ε ^ 2 := by
      intro w hw
      have hball_δ : dist (x + ε • (z + w)) x < δ :=
        lt_of_lt_of_le (Metric.mem_ball.mp (hshift_ball w hw z hz_cl)) (min_le_left δ r)
      have h1 := hδ hball_δ
      rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0,
        Real.norm_of_nonneg (sq_nonneg _)] at h1
      have hz1 : ‖z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz_cl
      have hzw : ‖z + w‖ ≤ M := by
        calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
          _ ≤ 1 + ‖v‖ := add_le_add hz1 hw
      have hsq : (ε * ‖z + w‖) ^ 2 ≤ ε ^ 2 * M ^ 2 := by
        have hmul : ε * ‖z + w‖ ≤ ε * M := mul_le_mul_of_nonneg_left hzw hε0
        nlinarith [mul_nonneg hε0 (norm_nonneg (z + w)), mul_nonneg hε0 (le_of_lt hM_pos)]
      have hc'M : c' * (ε ^ 2 * M ^ 2) = (c / 2) * ε ^ 2 := by
        dsimp only [c']
        field_simp [ne_of_gt hM_pos]
      nlinarith
    have hp := hrem_w v le_rfl
    have hn := hrem_w (-v) (by rw [norm_neg])
    rw [Real.norm_eq_abs]
    dsimp only [remDiff]
    rw [sub_eq_add_neg z v]
    have habs : |taylorTwoRem φ x (x + ε • (z + v)) - taylorTwoRem φ x (x + ε • (z + -v))| ≤
        |taylorTwoRem φ x (x + ε • (z + v))| + |taylorTwoRem φ x (x + ε • (z + -v))| :=
      abs_sub _ _
    linarith
  rw [havg_eq, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε)]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
  have hint_le :
      |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, remDiff z| ≤
        (c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    calc |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, remDiff z|
        ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖remDiff z‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm remDiff
      _ ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, (c * ε ^ 2) :=
          setIntegral_mono_on hint_remDiff.norm (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball hrem_bound
      _ = (c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
        |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, remDiff z|
      ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          ((c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hvol_pos))
    _ = c * ε ^ 2 := by
        field_simp [ne_of_gt hvol_pos]

end ShiftDiffAverage

end Papers.arxiv_2211_16003
