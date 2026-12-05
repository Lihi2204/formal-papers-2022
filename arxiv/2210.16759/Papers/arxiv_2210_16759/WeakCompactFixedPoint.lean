module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16759.PolarNormal
public import Papers.arxiv_2210_16759.BanachCartanRigidity
import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Weak-Star Compact Fixed-Point Existence and Eigenvector Fixed Points

Formalizes Section 5 (first half) of `arXiv:2210.16759v1`:
1. Existence of fixed points in the closed unit ball $\overline{\mathcal{B}}$ of
   $B(\mathbb{C}^n, H)$ for every holomorphic automorphism of $\mathcal{B}$ (Franzoni's
   Corollary 2.4, `main.tex` lines 619–621), proved via weak-$*$ compactness in
   $(\mathrm{WeakDual}\ \mathbb{C}\ H)^n$ and the Fan–Glicksberg / Tychonoff fixed-point theorem.
2. Invertibility of $C^* A + E$ and $C^* U A + E V$ for $A \in \overline{\mathcal{B}}$
   (`main.tex` lines 623–633, 637).
3. Eigenvector fixed points (`\label{d1}`, `main.tex` lines 129–137), the fixed-point eigenvector
   characterization (Proposition `\label{P}`, `main.tex` lines 636–682), the boundary eigenvector
   criterion (Remark `\label{R1}`, `main.tex` lines 781–789), and the construction of non-generic
   fixed points when $U|_{(\mathrm{ran}\,C)^\perp}$ and $V|_{{K'}^\perp}$ share an eigenvalue
   (`main.tex` lines 809–813).

## Main declarations
* `Papers.«arxiv-2210.16759».exists_fixedPt_operatorMoebius_comp_closedBall`
* `Papers.«arxiv-2210.16759».exists_continuousExtension_fixedPt_of_isBiholomorphicOn_unitBall`
* `Papers.«arxiv-2210.16759».exists_fixedPt_closedBall_of_isBiholomorphicOn_unitBall`
* `Papers.«arxiv-2210.16759».IsPseudoUnitary.exists_fixedPt_moebiusAction_closedBall`
* `Papers.«arxiv-2210.16759».IsPseudoUnitary.isUnit_polarC_adj_comp_add_polarE`
* `Papers.«arxiv-2210.16759».IsPseudoUnitary`
  `.isUnit_polarC_adj_comp_polarU_comp_add_polarE_comp_polarV`
* `Papers.«arxiv-2210.16759».IsEigenvectorFixedPoint`
* `Papers.«arxiv-2210.16759».IsEigenvectorFixedPoint.isFixedPt_moebiusAction`
* `Papers.«arxiv-2210.16759».isEigenvectorFixedPoint_of_isFixedPt_moebiusAction`
* `Papers.«arxiv-2210.16759».IsPseudoUnitary.isEigenvector_of_mem_orthogonal_range_ker_polarC`
* `Papers.«arxiv-2210.16759».IsPseudoUnitary`
  `.exists_nonGeneric_eigenvectorFixedPoint_of_common_eigenvalue`

## Source correspondence
* `main.tex` lines 619–621: `exists_fixedPt_operatorMoebius_comp_closedBall`,
  `exists_continuousExtension_fixedPt_of_isBiholomorphicOn_unitBall`,
  `exists_fixedPt_closedBall_of_isBiholomorphicOn_unitBall`,
  `IsPseudoUnitary.exists_fixedPt_moebiusAction_closedBall`.
* `main.tex` lines 623–633, 637: `IsPseudoUnitary.isUnit_polarC_adj_comp_add_polarE`,
  `IsPseudoUnitary.isUnit_polarC_adj_comp_polarU_comp_add_polarE_comp_polarV`.
* `\label{d1}` (`main.tex` lines 129–137): `IsEigenvectorFixedPoint`, `isEigenvectorFixedPoint_def`,
  `isEigenvectorFixedPoint_iff`, `IsPseudoUnitary.isEigenvectorFixedPoint_iff_ne_zero`.
* `\label{P}` (`main.tex` lines 636–682): `IsEigenvectorFixedPoint.isFixedPt_moebiusAction`,
  `isEigenvectorFixedPoint_of_isFixedPt_moebiusAction`.
* `\label{R1}` & `main.tex` lines 809–813:
  `IsPseudoUnitary.isEigenvector_of_mem_orthogonal_range_ker_polarC`,
  `IsPseudoUnitary.exists_nonGeneric_eigenvectorFixedPoint_of_common_eigenvalue`.

## Formalization notes
None.
-/

public section

open ContinuousLinearMap Filter Metric Set
open scoped InnerProductSpace InnerProduct Topology

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

section LocalHelpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma one_comp_eq (f : L[F, E]) : (1 : L[E, E]) ∘L f = f := id_comp f

private lemma comp_one_eq (f : L[F, E]) : f ∘L (1 : L[F, F]) = f := comp_id f

private lemma mul_ringInverse_eq (P : L[E, E]) (hP : IsUnit P) :
    P ∘L Ring.inverse P = 1 :=
  Ring.mul_inverse_cancel P hP

private lemma ringInverse_mul_eq (P : L[E, E]) (hP : IsUnit P) :
    Ring.inverse P ∘L P = 1 :=
  Ring.inverse_mul_cancel P hP

end LocalHelpers

/-! ### 1. Weak-star compactness and Franzoni's fixed-point theorem (`main.tex` lines 619–621) -/

section WeakStarFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def toWeakTuple {n : ℕ} (A : L[EuclideanSpace ℂ (Fin n), H]) :
    Fin n → WeakDual ℂ H :=
  fun j ↦ StrongDual.toWeakDual
    (InnerProductSpace.toDual ℂ H (A (EuclideanSpace.single j 1)))

private lemma toWeakTuple_apply_apply {n : ℕ} (A : L[EuclideanSpace ℂ (Fin n), H])
    (j : Fin n) (v : H) :
    toWeakTuple A j v = ⟪A (EuclideanSpace.single j 1), v⟫_ℂ := rfl

private def ofWeakTupleLM {n : ℕ} (f : Fin n → WeakDual ℂ H) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H where
  toFun z := ∑ j : Fin n, (z j) •
    ((InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (f j)))
  map_add' z w := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private def ofWeakTuple {n : ℕ} (f : Fin n → WeakDual ℂ H) :
    L[EuclideanSpace ℂ (Fin n), H] :=
  (ofWeakTupleLM f).toContinuousLinearMap

private lemma ofWeakTuple_apply {n : ℕ} (f : Fin n → WeakDual ℂ H)
    (z : EuclideanSpace ℂ (Fin n)) :
    ofWeakTuple f z = ∑ j : Fin n, (z j) •
      ((InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (f j))) := rfl

private lemma euclideanSpace_sum_single {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ∑ j : Fin n, z j • EuclideanSpace.single j (1 : ℂ) = z := by
  have h := (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr z
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h

private lemma ofWeakTuple_toWeakTuple {n : ℕ} (A : L[EuclideanSpace ℂ (Fin n), H]) :
    ofWeakTuple (toWeakTuple A) = A := by
  ext z
  rw [ofWeakTuple_apply]
  have hy : ∀ j : Fin n,
      (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (toWeakTuple A j)) =
        A (EuclideanSpace.single j 1) := fun j ↦ by
    simp [toWeakTuple]
  simp_rw [hy, ← map_smul, ← map_sum, euclideanSpace_sum_single]

private lemma toWeakTuple_ofWeakTuple {n : ℕ} (f : Fin n → WeakDual ℂ H) :
    toWeakTuple (ofWeakTuple f) = f := by
  ext j
  refine DFunLike.ext _ _ fun v ↦ ?_
  rw [toWeakTuple_apply_apply, ofWeakTuple_apply]
  have hsum :
      (∑ i : Fin n, (EuclideanSpace.single j (1 : ℂ) i) •
        ((InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (f i)))) =
      (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (f j)) := by
    simp [PiLp.single_apply]
  rw [hsum, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]

private lemma inner_ofWeakTuple {n : ℕ} (f : Fin n → WeakDual ℂ H)
    (z : EuclideanSpace ℂ (Fin n)) (v : H) :
    ⟪ofWeakTuple f z, v⟫_ℂ = ∑ j : Fin n, starRingEnd ℂ (z j) * (f j) v := by
  rw [ofWeakTuple_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]

private lemma opNorm_le_one_iff_forall_inner_le_one {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : L[E, F]) :
    ‖A‖ ≤ 1 ↔ ∀ z : E, ‖z‖ ≤ 1 → ∀ v : F, ‖v‖ ≤ 1 → ‖⟪A z, v⟫_ℂ‖ ≤ 1 := by
  refine ⟨fun hA z hz v hv ↦ ?_, fun h ↦ A.opNorm_le_bound zero_le_one fun z ↦ ?_⟩
  · calc ‖⟪A z, v⟫_ℂ‖ ≤ ‖A z‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖z‖) * ‖v‖ := by gcongr; exact A.le_opNorm z
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by ring
  · rw [one_mul]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let z₁ : E := ((‖z‖⁻¹ : ℝ) : ℂ) • z
      have hz₁_norm : ‖z₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hz_pos.ne']
      have hz_eq : z = ((‖z‖ : ℝ) : ℂ) • z₁ := by
        simp [z₁, smul_smul, mul_inv_cancel₀ hz_pos.ne']
      rcases eq_or_ne (A z₁) 0 with hAz₁ | hAz₁
      · have hAz0 : A z = 0 := by rw [hz_eq, map_smul, hAz₁, smul_zero]
        rw [hAz0, norm_zero]; exact norm_nonneg z
      · have hAz₁_pos : 0 < ‖A z₁‖ := norm_pos_iff.mpr hAz₁
        let v₁ : F := ((‖A z₁‖⁻¹ : ℝ) : ℂ) • (A z₁)
        have hv₁_norm : ‖v₁‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hAz₁_pos.ne']
        have hinner : ‖⟪A z₁, v₁⟫_ℂ‖ = ‖A z₁‖ := by
          have h1 : ⟪A z₁, v₁⟫_ℂ = ((‖A z₁‖ : ℝ) : ℂ) := by
            dsimp only [v₁]
            rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
            change ((‖A z₁‖⁻¹ : ℝ) : ℂ) * ((‖A z₁‖ ^ 2 : ℝ) : ℂ) = ((‖A z₁‖ : ℝ) : ℂ)
            rw [← Complex.ofReal_mul, sq, ← mul_assoc, inv_mul_cancel₀ hAz₁_pos.ne', one_mul]
          rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_norm]
        have hle1 : ‖A z₁‖ ≤ 1 := by
          rw [← hinner]; exact h z₁ hz₁_norm.le v₁ hv₁_norm.le
        calc ‖A z‖ = ‖((‖z‖ : ℝ) : ℂ) • A z₁‖ := by
              conv_lhs => rw [hz_eq]
              rw [map_smul]
          _ = ‖z‖ * ‖A z₁‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
          _ ≤ ‖z‖ * 1 := by gcongr
          _ = ‖z‖ := mul_one _

private def weakClosedBall (n : ℕ) : Set (Fin n → WeakDual ℂ H) :=
  toWeakTuple '' operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n))

private lemma mem_weakClosedBall_iff {n : ℕ} {f : Fin n → WeakDual ℂ H} :
    f ∈ weakClosedBall (H := H) n ↔
      ∀ (z : EuclideanSpace ℂ (Fin n)), ‖z‖ ≤ 1 → ∀ v : H, ‖v‖ ≤ 1 →
        ‖∑ j : Fin n, starRingEnd ℂ (z j) * (f j) v‖ ≤ 1 := by
  have himg : f ∈ weakClosedBall (H := H) n ↔
      ofWeakTuple f ∈ operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)) :=
    ⟨by rintro ⟨A, hA, rfl⟩; rwa [ofWeakTuple_toWeakTuple],
      fun hf ↦ ⟨ofWeakTuple f, hf, toWeakTuple_ofWeakTuple f⟩⟩
  rw [himg, mem_operatorClosedUnitBall_iff, opNorm_le_one_iff_forall_inner_le_one]
  simp_rw [inner_ofWeakTuple]

private lemma isClosed_weakClosedBall (n : ℕ) :
    IsClosed (weakClosedBall (H := H) n) := by
  have heq : weakClosedBall (H := H) n =
      ⋂ (z : EuclideanSpace ℂ (Fin n)) (_ : ‖z‖ ≤ 1) (v : H) (_ : ‖v‖ ≤ 1),
        {f : Fin n → WeakDual ℂ H |
          ‖∑ j : Fin n, starRingEnd ℂ (z j) * (f j) v‖ ≤ 1} := by
    ext f; simp [mem_weakClosedBall_iff]
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun v ↦
    isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous fun f : Fin n → WeakDual ℂ H ↦
      ‖∑ j : Fin n, starRingEnd ℂ (z j) * (f j) v‖ :=
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((WeakDual.eval_continuous v).comp (continuous_apply j))).norm
  exact isClosed_Iic.preimage hcont

private lemma isCompact_weakClosedBall (n : ℕ) :
    IsCompact (weakClosedBall (H := H) n) := by
  let box : Set (Fin n → WeakDual ℂ H) :=
    Set.pi Set.univ fun _ : Fin n ↦
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) 1
  have hbox_cpt : IsCompact box :=
    isCompact_univ_pi fun _ ↦ WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) 1
  have hsub : weakClosedBall (H := H) n ⊆ box := by
    intro f hf j _
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    refine (WeakDual.toStrongDual (f j)).opNorm_le_bound zero_le_one fun v ↦ ?_
    rw [one_mul]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let v₁ : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hv₁_norm : ‖v₁‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hv_pos.ne']
      have hej_norm : ‖EuclideanSpace.single j (1 : ℂ)‖ ≤ 1 := by
        rw [PiLp.norm_single, norm_one]
      have h1 := mem_weakClosedBall_iff.mp hf (EuclideanSpace.single j 1) hej_norm v₁ hv₁_norm
      have hsum :
          (∑ i : Fin n, starRingEnd ℂ (EuclideanSpace.single j (1 : ℂ) i) * (f i) v₁) =
            (f j) v₁ := by
        simp [PiLp.single_apply]
      rw [hsum] at h1
      have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • v₁ := by
        simp [v₁, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      calc ‖WeakDual.toStrongDual (f j) v‖
          = ‖(f j) (((‖v‖ : ℝ) : ℂ) • v₁)‖ := by rw [WeakDual.toStrongDual_apply, ← hv_eq]
        _ = ‖((‖v‖ : ℝ) : ℂ) * (f j) v₁‖ := by rw [map_smul, smul_eq_mul]
        _ = ‖v‖ * ‖(f j) v₁‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
        _ ≤ ‖v‖ * 1 := by gcongr
        _ = ‖v‖ := mul_one _
  exact hbox_cpt.of_isClosed_subset (isClosed_weakClosedBall n) hsub

private lemma nonempty_weakClosedBall (n : ℕ) :
    (weakClosedBall (H := H) n).Nonempty :=
  ⟨toWeakTuple 0, 0, by simp, rfl⟩

private lemma convex_weakClosedBall (n : ℕ) :
    Convex ℝ (weakClosedBall (H := H) n) := by
  let toWeakLinear : L[EuclideanSpace ℂ (Fin n), H] →ₗ[ℝ] (Fin n → WeakDual ℂ H) :=
    { toFun := toWeakTuple
      map_add' := fun A₁ A₂ ↦ by
        ext j
        refine DFunLike.ext _ _ fun v ↦ ?_
        change toWeakTuple (A₁ + A₂) j v = toWeakTuple A₁ j v + toWeakTuple A₂ j v
        simp only [toWeakTuple_apply_apply, add_apply, inner_add_left]
      map_smul' := fun r A ↦ by
        ext j
        refine DFunLike.ext _ _ fun v ↦ ?_
        change ⟪((r : ℝ) : ℂ) • A (EuclideanSpace.single j 1), v⟫_ℂ =
          ((r : ℝ) : ℂ) * ⟪A (EuclideanSpace.single j 1), v⟫_ℂ
        rw [inner_smul_left, Complex.conj_ofReal] }
  have hball : operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)) =
      Metric.closedBall (0 : L[EuclideanSpace ℂ (Fin n), H]) 1 :=
    operatorClosedUnitBall_def H (EuclideanSpace ℂ (Fin n))
  change Convex ℝ (toWeakLinear '' operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)))
  rw [hball]
  exact (convex_closedBall (0 : L[EuclideanSpace ℂ (Fin n), H]) 1).linear_image toWeakLinear

private def singleCoordCLM {n : ℕ} (j : Fin n) : H →L[ℂ] L[EuclideanSpace ℂ (Fin n), H] :=
  let φ : H →ₗ[ℂ] L[EuclideanSpace ℂ (Fin n), H] :=
    { toFun := fun y ↦
        ({ toFun := fun z : EuclideanSpace ℂ (Fin n) ↦ z j • y
           map_add' := fun z w ↦ by simp [PiLp.add_apply, add_smul]
           map_smul' := fun c z ↦ by
             simp [PiLp.smul_apply, smul_eq_mul, mul_smul] } :
          EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H).toContinuousLinearMap
      map_add' := fun y₁ y₂ ↦ by
        ext z; simp [smul_add]
      map_smul' := fun c y ↦ by
        ext z; simp [smul_comm c] }
  φ.mkContinuous 1 fun y ↦ by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun z ↦ ?_
    change ‖z j • y‖ ≤ ‖y‖ * ‖z‖
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z j) (norm_nonneg y)

omit [CompleteSpace H] in
private lemma singleCoordCLM_apply {n : ℕ} (j : Fin n) (y : H)
    (z : EuclideanSpace ℂ (Fin n)) :
    singleCoordCLM j y z = z j • y := rfl

private lemma continuous_ofWeakTuple_clm_scalar {n : ℕ}
    (φ : L[EuclideanSpace ℂ (Fin n), H] →L[ℂ] ℂ) :
    Continuous fun f : Fin n → WeakDual ℂ H ↦ φ (ofWeakTuple f) := by
  let w : Fin n → H := fun j ↦ (InnerProductSpace.toDual ℂ H).symm (φ ∘L singleCoordCLM j)
  have heq : (fun f : Fin n → WeakDual ℂ H ↦ φ (ofWeakTuple f)) =
      fun f ↦ ∑ j : Fin n, starRingEnd ℂ ((f j) (w j)) := by
    ext f
    have hdecomp : ofWeakTuple f = ∑ j : Fin n,
        singleCoordCLM j ((InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (f j))) := by
      ext z
      simp [ofWeakTuple_apply, singleCoordCLM_apply]
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : φ (singleCoordCLM j
        ((InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (f j)))) =
        (φ ∘L singleCoordCLM j)
          ((InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (f j))) := rfl
    rw [h1, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ), ← inner_conj_symm,
      InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
  rw [heq]
  exact continuous_finsetSum _ fun j _ ↦
    Complex.conjCLE.continuous.comp ((WeakDual.eval_continuous (w j)).comp (continuous_apply j))

private lemma continuous_ofWeakTuple_clm_end {n : ℕ}
    (M : L[EuclideanSpace ℂ (Fin n), H] →L[ℂ]
      L[EuclideanSpace ℂ (Fin n), EuclideanSpace ℂ (Fin n)]) :
    Continuous fun f : Fin n → WeakDual ℂ H ↦ M (ofWeakTuple f) := by
  let K := EuclideanSpace ℂ (Fin n)
  let b := Module.finBasis ℂ L[K, K]
  have heq : (fun f : Fin n → WeakDual ℂ H ↦ M (ofWeakTuple f)) =
      fun f ↦ ∑ α, ((b.coord α).toContinuousLinearMap ∘L M) (ofWeakTuple f) • b α :=
    funext fun f ↦ (b.sum_repr (M (ofWeakTuple f))).symm
  rw [heq]
  exact continuous_finsetSum _ fun α _ ↦
    (continuous_ofWeakTuple_clm_scalar ((b.coord α).toContinuousLinearMap ∘L M)).smul
      continuous_const

/-- **Franzoni's fixed-point theorem for operator Möbius maps composed with linear isometries**
(`main.tex` lines 619–621). -/
theorem exists_fixedPt_operatorMoebius_comp_closedBall {n : ℕ}
    {B : L[EuclideanSpace ℂ (Fin n), H]}
    (hB : B ∈ operatorUnitBall H (EuclideanSpace ℂ (Fin n)))
    (L : L[EuclideanSpace ℂ (Fin n), H] ≃ₗᵢ[ℂ] L[EuclideanSpace ℂ (Fin n), H]) :
    ∃ F ∈ operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)),
      operatorMoebius B (L F) = F := by
  let K := EuclideanSpace ℂ (Fin n)
  let E := Fin n → WeakDual ℂ H
  let K_weak : Set E := weakClosedBall (H := H) n
  let L_clm : L[K, H] →L[ℂ] L[K, H] := L.toContinuousLinearEquiv.toContinuousLinearMap
  let M : L[K, H] →L[ℂ] L[K, K] := (ContinuousLinearMap.compL ℂ K H K (B†)) ∘L L_clm
  let SK : L[K, K] := ((1 : L[K, K]) - B† ∘L B).posSqrt
  let SHinv : L[H, H] := Ring.inverse ((1 : L[H, H]) - B ∘L B†).posSqrt
  let Q : E → L[K, K] := fun f ↦ Ring.inverse ((1 : L[K, K]) + M (ofWeakTuple f)) ∘L SK
  let f_weak : E → E := fun f ↦ toWeakTuple (operatorMoebius B (L (ofWeakTuple f)))
  have hQ_cont : ContinuousOn Q K_weak := by
    intro f hf
    have hof_mem : ofWeakTuple f ∈ operatorClosedUnitBall H K := by
      rcases hf with ⟨A, hA, rfl⟩; rwa [ofWeakTuple_toWeakTuple]
    have hL_mem : L (ofWeakTuple f) ∈ operatorClosedUnitBall H K := by
      rw [mem_operatorClosedUnitBall_iff] at hof_mem ⊢
      simpa only [LinearIsometryEquiv.norm_map] using hof_mem
    have hunit : IsUnit ((1 : L[K, K]) + M (ofWeakTuple f)) :=
      isUnit_one_add_adjoint_comp hB hL_mem
    obtain ⟨u, hu⟩ := hunit
    have hinner_cont : Continuous fun g : E ↦ (1 : L[K, K]) + M (ofWeakTuple g) :=
      continuous_const.add (continuous_ofWeakTuple_clm_end M)
    have hinv_u : ContinuousAt Ring.inverse ((1 : L[K, K]) + M (ofWeakTuple f)) :=
      hu ▸ NormedRing.inverse_continuousAt u
    have hinv_at : ContinuousAt (fun g : E ↦ Ring.inverse ((1 : L[K, K]) + M (ofWeakTuple g))) f :=
      ContinuousAt.comp (g := Ring.inverse) (f := fun g : E ↦ (1 : L[K, K]) + M (ofWeakTuple g))
        hinv_u hinner_cont.continuousAt
    exact (hinv_at.mul continuous_const.continuousAt).continuousWithinAt
  have hf_cont : ContinuousOn f_weak K_weak := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hsub : Continuous fun p : K_weak ↦ f_weak p.1 i := by
      refine WeakDual.continuous_of_continuous_eval fun v ↦ ?_
      have hexp : (fun p : K_weak ↦ (f_weak p.1 i) v) =
          fun p : K_weak ↦ ∑ j : Fin n,
            starRingEnd ℂ (Q p.1 (EuclideanSpace.single i 1) j) *
              ⟪(L (ofWeakTuple p.1) + B) (EuclideanSpace.single j 1), (SHinv†) v⟫_ℂ := by
        ext p
        dsimp only [f_weak, Q]
        rw [toWeakTuple_apply_apply, operatorMoebius_def]
        have happ :
            (SHinv ∘L (L (ofWeakTuple p.1) + B) ∘L
              Ring.inverse ((1 : L[K, K]) + B† ∘L L (ofWeakTuple p.1)) ∘L SK)
              (EuclideanSpace.single i 1) =
            SHinv ((L (ofWeakTuple p.1) + B) (Q p.1 (EuclideanSpace.single i 1))) := rfl
        rw [happ, ← adjoint_inner_right SHinv _ v]
        conv_lhs =>
          rw [← euclideanSpace_sum_single (Q p.1 (EuclideanSpace.single i 1)),
            map_sum, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, inner_smul_left]
      rw [hexp]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      have h1 : Continuous fun p : K_weak ↦
          starRingEnd ℂ (Q p.1 (EuclideanSpace.single i 1) j) := by
        have hQ_sub : Continuous fun p : K_weak ↦ Q p.1 :=
          continuousOn_iff_continuous_domRestrict.mp hQ_cont
        have heval_i : Continuous fun X : L[K, K] ↦ X (EuclideanSpace.single i 1) :=
          (ContinuousLinearMap.apply ℂ K (EuclideanSpace.single i 1)).continuous
        have hcoord_j : Continuous fun z : K ↦ z j :=
          PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) j
        exact Complex.conjCLE.continuous.comp (hcoord_j.comp (heval_i.comp hQ_sub))
      let ψ : L[K, H] →L[ℂ] ℂ :=
        (InnerProductSpace.toDual ℂ H ((SHinv†) v)) ∘L
          (ContinuousLinearMap.apply ℂ H (EuclideanSpace.single j 1)) ∘L L_clm
      have h2 : Continuous fun p : K_weak ↦
          ⟪(L (ofWeakTuple p.1) + B) (EuclideanSpace.single j 1), (SHinv†) v⟫_ℂ := by
        have hlin : (fun p : K_weak ↦
            ⟪(L (ofWeakTuple p.1) + B) (EuclideanSpace.single j 1), (SHinv†) v⟫_ℂ) =
            fun p : K_weak ↦ starRingEnd ℂ (ψ (ofWeakTuple p.1)) +
              ⟪B (EuclideanSpace.single j 1), (SHinv†) v⟫_ℂ := by
          ext p
          have hψ : starRingEnd ℂ (ψ (ofWeakTuple p.1)) =
              ⟪(L (ofWeakTuple p.1)) (EuclideanSpace.single j 1), (SHinv†) v⟫_ℂ := by
            dsimp only [ψ, comp_apply, L_clm]
            rw [InnerProductSpace.toDual_apply_apply, inner_conj_symm]
            rfl
          rw [add_apply, inner_add_left, hψ]
        rw [hlin]
        exact (Complex.conjCLE.continuous.comp
          ((continuous_ofWeakTuple_clm_scalar ψ).comp continuous_subtype_val)).add
          continuous_const
      exact h1.mul h2
    exact continuousOn_iff_continuous_domRestrict.mpr hsub
  have hf_maps : Set.MapsTo f_weak K_weak K_weak := by
    intro f hf
    have hof_mem : ofWeakTuple f ∈ operatorClosedUnitBall H K := by
      rcases hf with ⟨A, hA, rfl⟩; rwa [ofWeakTuple_toWeakTuple]
    have hL_mem : L (ofWeakTuple f) ∈ operatorClosedUnitBall H K := by
      rw [mem_operatorClosedUnitBall_iff] at hof_mem ⊢
      simpa only [LinearIsometryEquiv.norm_map] using hof_mem
    have hMB_mem : operatorMoebius B (L (ofWeakTuple f)) ∈ operatorClosedUnitBall H K := by
      rw [← moebiusAction_moebiusDilation hB]
      exact (isPseudoUnitary_moebiusDilation hB).mapsTo_moebiusAction_closedBall hL_mem
    exact ⟨operatorMoebius B (L (ofWeakTuple f)), hMB_mem, rfl⟩
  have : IsScalarTower ℝ ℂ (WeakDual ℂ H) :=
    ⟨fun x y z ↦ DFunLike.ext _ _ fun v ↦ smul_assoc x y (z v)⟩
  let instSMul : ContinuousSMul ℝ (Fin n → WeakDual ℂ H) :=
    ⟨continuous_pi fun j ↦ (WeakDual.instContinuousSMul ℝ).continuous_smul.comp
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))⟩
  let instLC : LocallyConvexSpace ℝ (Fin n → WeakDual ℂ H) :=
    (withSeminorms_pi fun _ : Fin n ↦ WeakDual.withSeminorms ℂ H).toLocallyConvexSpace
  obtain ⟨fStar, hfStar_mem, hfStar_fix⟩ :=
    @exists_isFixedPt_of_locallyConvexSpace (Fin n → WeakDual ℂ H)
      _ _ _ _ instSMul instLC _ K_weak f_weak
      (nonempty_weakClosedBall n) (isCompact_weakClosedBall n) (convex_weakClosedBall n)
      hf_cont hf_maps
  have hF_mem : ofWeakTuple fStar ∈ operatorClosedUnitBall H K := by
    rcases hfStar_mem with ⟨A, hA, rfl⟩; rwa [ofWeakTuple_toWeakTuple]
  refine ⟨ofWeakTuple fStar, hF_mem, ?_⟩
  have hfix := congrArg ofWeakTuple hfStar_fix
  simpa only [f_weak, ofWeakTuple_toWeakTuple] using hfix

/-- **Franzoni's Corollary 2.4 (continuous extension form, `main.tex` lines 619–621)**: every
biholomorphic automorphism `h` of the open unit ball $\mathcal{B} \subseteq B(\mathbb{C}^n, H)$
admits a continuous extension `hExt` to $\overline{\mathcal{B}}$ having a fixed point in
$\overline{\mathcal{B}}$. -/
theorem exists_continuousExtension_fixedPt_of_isBiholomorphicOn_unitBall {n : ℕ}
    {h : L[EuclideanSpace ℂ (Fin n), H] → L[EuclideanSpace ℂ (Fin n), H]}
    (hh : Complex.IsBiholomorphicOn h
      (operatorUnitBall H (EuclideanSpace ℂ (Fin n)))
      (operatorUnitBall H (EuclideanSpace ℂ (Fin n)))) :
    ∃ hExt : L[EuclideanSpace ℂ (Fin n), H] → L[EuclideanSpace ℂ (Fin n), H],
      ContinuousOn hExt (operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n))) ∧
      EqOn hExt h (operatorUnitBall H (EuclideanSpace ℂ (Fin n))) ∧
      ∃ F ∈ operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)), hExt F = F := by
  let K := EuclideanSpace ℂ (Fin n)
  have h0_mem : (0 : L[K, H]) ∈ operatorUnitBall H K := by simp
  have hB : h 0 ∈ operatorUnitBall H K := (Complex.isBiholomorphicOn_iff.mp hh).2.1.mapsTo h0_mem
  have hnB : -h 0 ∈ operatorUnitBall H K := neg_mem_operatorUnitBall_iff.mpr hB
  let g : L[K, H] → L[K, H] := operatorMoebius (-h 0) ∘ h
  have hg_bihol : Complex.IsBiholomorphicOn g (operatorUnitBall H K) (operatorUnitBall H K) :=
    (isBiholomorphicOn_operatorMoebius hnB).comp hh
  have hg0 : g 0 = 0 := operatorMoebius_self (h 0)
  have hg_ball : Complex.IsBiholomorphicOn g (Metric.ball 0 1) (Metric.ball 0 1) := by
    rwa [← operatorUnitBall_def H K]
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero hg_ball hg0
  let hExt : L[K, H] → L[K, H] := fun x ↦ operatorMoebius (h 0) (L x)
  have hhExt_cont : ContinuousOn hExt (operatorClosedUnitBall H K) := by
    have hMB_cont : ContinuousOn (operatorMoebius (h 0)) (operatorClosedUnitBall H K) :=
      (isPseudoUnitary_moebiusDilation hB).continuousOn_moebiusAction_closedBall.congr
        fun x _ ↦ (moebiusAction_moebiusDilation hB x).symm
    have hL_maps : MapsTo L (operatorClosedUnitBall H K) (operatorClosedUnitBall H K) := by
      intro x hx
      rw [mem_operatorClosedUnitBall_iff] at hx ⊢
      simpa only [LinearIsometryEquiv.norm_map] using hx
    exact hMB_cont.comp L.continuous.continuousOn hL_maps
  have hhExt_eq : EqOn hExt h (operatorUnitBall H K) := by
    intro x hx
    dsimp only [hExt]
    have hx_ball : x ∈ Metric.ball (0 : L[K, H]) 1 := by
      rwa [← operatorUnitBall_def H K]
    rw [← hL x hx_ball]
    have hinv := operatorMoebius_neg_comp hnB
      (operatorUnitBall_subset_operatorClosedUnitBall
        ((Complex.isBiholomorphicOn_iff.mp hh).2.1.mapsTo hx))
    rwa [neg_neg] at hinv
  obtain ⟨F, hF_mem, hF_fix⟩ := exists_fixedPt_operatorMoebius_comp_closedBall hB L
  exact ⟨hExt, hhExt_cont, hhExt_eq, F, hF_mem, hF_fix⟩

/-- **Franzoni's Corollary 2.4 (`main.tex` lines 619–621)**: every biholomorphic automorphism `h`
of the open unit ball $\mathcal{B} \subseteq B(\mathbb{C}^n, H)$ that extends continuously to
$\overline{\mathcal{B}}$ has a fixed point in $\overline{\mathcal{B}}$. -/
theorem exists_fixedPt_closedBall_of_isBiholomorphicOn_unitBall {n : ℕ}
    {h : L[EuclideanSpace ℂ (Fin n), H] → L[EuclideanSpace ℂ (Fin n), H]}
    (hh : Complex.IsBiholomorphicOn h
      (operatorUnitBall H (EuclideanSpace ℂ (Fin n)))
      (operatorUnitBall H (EuclideanSpace ℂ (Fin n))))
    (hh_cont : ContinuousOn h (operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)))) :
    ∃ F ∈ operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)), h F = F := by
  let K := EuclideanSpace ℂ (Fin n)
  obtain ⟨hExt, hhExt_cont, hhExt_eq, F, hF_mem, hF_fix⟩ :=
    exists_continuousExtension_fixedPt_of_isBiholomorphicOn_unitBall hh
  let M := operatorClosedUnitBall H K
  let s : Set M := {x : M | (x : L[K, H]) ∈ operatorUnitBall H K}
  have hs_dense : closure s = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    rcases isOpen_induced_iff.mp hU with ⟨V, hVo, rfl⟩
    have hx_clos : (x : L[K, H]) ∈ closure (operatorUnitBall H K) := by
      rw [closure_operatorUnitBall]; exact x.2
    rcases _root_.mem_closure_iff.mp hx_clos V hVo hxU with ⟨y, hyV, hyB⟩
    exact ⟨⟨y, operatorUnitBall_subset_operatorClosedUnitBall hyB⟩, hyV, hyB⟩
  have heq_sub : EqOn (M.domRestrict hExt) (M.domRestrict h) s :=
    fun x hx ↦ hhExt_eq hx
  have heq_univ : EqOn (M.domRestrict hExt) (M.domRestrict h) Set.univ := by
    rw [← hs_dense]
    exact heq_sub.closure (continuousOn_iff_continuous_domRestrict.mp hhExt_cont)
      (continuousOn_iff_continuous_domRestrict.mp hh_cont)
  refine ⟨F, hF_mem, ?_⟩
  have hF_eq : hExt F = h F := heq_univ (x := ⟨F, hF_mem⟩) trivial
  rw [← hF_eq, hF_fix]

/-- Every pseudo-unitary operator $T \in \mathcal{G}$ on $H \oplus \mathbb{C}^n$ has a fixed
point $F \in \overline{\mathcal{B}}$ under the linear fractional action `moebiusAction T`. -/
theorem IsPseudoUnitary.exists_fixedPt_moebiusAction_closedBall {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    ∃ F ∈ operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)),
      moebiusAction T F = F :=
  exists_fixedPt_closedBall_of_isBiholomorphicOn_unitBall
    hT.isBiholomorphicOn_moebiusAction hT.continuousOn_moebiusAction_closedBall

end WeakStarFixedPoint

/-! ### 2. Invertibility of `C† A + E` and `C† U A + E V` (`main.tex` lines 623–633, 637) -/

section PolarDenominatorInvertibility

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For every pseudo-unitary $T \in \mathcal{G}$ and every $A \in \overline{\mathcal{B}}$, the
operator $C^* A + E$ is invertible (`main.tex` lines 623–633). -/
theorem IsPseudoUnitary.isUnit_polarC_adj_comp_add_polarE {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) {A : L[K, H]} (hA : A ∈ operatorClosedUnitBall H K) :
    IsUnit ((polarC T)† ∘L A + polarE T) := by
  set U := polarU T; set V := polarV T; set C := polarC T; set E := polarE T
  obtain ⟨_, hUU⟩ := Unitary.mem_iff.mp hT.polarU_mem_unitary
  obtain ⟨hVV1, hVV⟩ := Unitary.mem_iff.mp hT.polarV_mem_unitary
  change U ∘L U† = 1 at hUU
  change V† ∘L V = 1 at hVV1; change V ∘L V† = 1 at hVV
  have hUnorm : ‖U†‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      have h := congr(RCLike.re
        $(Unitary.inner_map_map (⟨U, hT.polarU_mem_unitary⟩ : unitary L[H, H]) x x))
      simp only [inner_self_eq_norm_sq] at h
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h).le
  have hVnorm : ‖V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      have h := congr(RCLike.re
        $(Unitary.inner_map_map (⟨V, hT.polarV_mem_unitary⟩ : unitary L[K, K]) x x))
      simp only [inner_self_eq_norm_sq] at h
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h).le
  let A' : L[K, H] := U† ∘L A ∘L V
  have hA' : A' ∈ operatorClosedUnitBall H K := by
    rw [mem_operatorClosedUnitBall_iff] at hA ⊢
    calc ‖U† ∘L A ∘L V‖ ≤ ‖U†‖ * ‖A ∘L V‖ := opNorm_comp_le _ _
      _ ≤ ‖U†‖ * (‖A‖ * ‖V‖) := by gcongr; exact opNorm_comp_le _ _
      _ ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by ring
  have hblock : ((C† ∘L A + E) ∘L V) = blockEntry21 T ∘L A' + blockEntry22 T := by
    have h21 : blockEntry21 T = C† ∘L U := by
      conv_lhs => rw [hT.polar_eq]; simp [C, U]
    have h22 : blockEntry22 T = E ∘L V := by
      conv_lhs => rw [hT.polar_eq]; simp [E, V]
    rw [h21, h22, add_comp]
    congr 1
    calc (C† ∘L A) ∘L V = C† ∘L ((U ∘L U†) ∘L A ∘L V) := by
          rw [hUU, one_comp_eq, comp_assoc]
      _ = (C† ∘L U) ∘L A' := by simp only [A', comp_assoc]
  have hV_unit : IsUnit V := ⟨⟨V, V†, hVV, hVV1⟩, rfl⟩
  have hprod : IsUnit (((C† ∘L A + E) ∘L V) ∘L V†) := by
    rw [hblock]
    exact (hT.isUnit_blockEntry21_comp_add_blockEntry22 hA').mul hV_unit.star
  rwa [comp_assoc, hVV, comp_one_eq] at hprod

/-- For every pseudo-unitary $T \in \mathcal{G}$ and every $A \in \overline{\mathcal{B}}$, the
operator $C^* U A + E V$ is invertible (`main.tex` line 637). -/
theorem IsPseudoUnitary.isUnit_polarC_adj_comp_polarU_comp_add_polarE_comp_polarV
    {T : End₂[H, K]} (hT : IsPseudoUnitary T) {A : L[K, H]}
    (hA : A ∈ operatorClosedUnitBall H K) :
    IsUnit ((polarC T)† ∘L polarU T ∘L A + polarE T ∘L polarV T) := by
  have h21 : blockEntry21 T = (polarC T)† ∘L polarU T := by
    conv_lhs => rw [hT.polar_eq]; simp
  have h22 : blockEntry22 T = polarE T ∘L polarV T := by
    conv_lhs => rw [hT.polar_eq]; simp
  rw [← comp_assoc, ← h21, ← h22]
  exact hT.isUnit_blockEntry21_comp_add_blockEntry22 hA

end PolarDenominatorInvertibility

/-! ### 3. Eigenvector fixed points (`\label{d1}`), Proposition `\label{P}`, and non-generic
fixed points -/

section EigenvectorFixedPoints

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator $F \in B(\mathbb{C}^n, H)$ is an **eigenvector fixed point** of
$T \in \mathcal{G}$ if there exists a basis $\{\mathbf{z}_r\}_{r=1}^n$ of $\mathbb{C}^n$ such that
$(F(\mathbf{z}_r), \mathbf{z}_r)$ are eigenvectors of $T$ (`\label{d1}`, `main.tex` lines 129–137).
-/
def IsEigenvectorFixedPoint {n : ℕ}
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (F : L[EuclideanSpace ℂ (Fin n), H]) : Prop :=
  ∃ z : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
    ∀ r : Fin n, ∃ μ : ℂ,
      T (WithLp.toLp 2 (F (z r), z r)) = μ • WithLp.toLp 2 (F (z r), z r)

lemma isEigenvectorFixedPoint_def {n : ℕ}
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (F : L[EuclideanSpace ℂ (Fin n), H]) :
    IsEigenvectorFixedPoint T F =
      (∃ z : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ∀ r : Fin n, ∃ μ : ℂ,
          T (WithLp.toLp 2 (F (z r), z r)) = μ • WithLp.toLp 2 (F (z r), z r)) := by rfl

@[simp, grind =] lemma isEigenvectorFixedPoint_iff {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {F : L[EuclideanSpace ℂ (Fin n), H]} :
    IsEigenvectorFixedPoint T F ↔
      ∃ z : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ∀ r : Fin n, ∃ μ : ℂ,
          T (WithLp.toLp 2 (F (z r), z r)) = μ • WithLp.toLp 2 (F (z r), z r) := by rfl

end Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- For a pseudo-unitary $T \in \mathcal{G}$, eigenvalues of $(F(\mathbf{z}_r), \mathbf{z}_r)$
are automatically nonzero. -/
theorem IsPseudoUnitary.isEigenvectorFixedPoint_iff_ne_zero {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {F : L[EuclideanSpace ℂ (Fin n), H]} :
    IsEigenvectorFixedPoint T F ↔
      ∃ z : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ∀ r : Fin n, ∃ μ : ℂ, μ ≠ 0 ∧
          T (WithLp.toLp 2 (F (z r), z r)) = μ • WithLp.toLp 2 (F (z r), z r) := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, fun r ↦ ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z, fun r ↦ by
    obtain ⟨μ, _, hμ⟩ := hz r; exact ⟨μ, hμ⟩⟩⟩
  obtain ⟨μ, hμ⟩ := hz r
  refine ⟨μ, ?_, hμ⟩
  rintro rfl
  rw [zero_smul] at hμ
  have h0 : WithLp.toLp 2 (F (z r), z r) = 0 :=
    (isPseudoUnitary_iff.mp hT).1.1 (hμ.trans (map_zero T).symm)
  exact z.ne_zero r (congrArg (fun x : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ x.ofLp.2) h0)

private lemma isUnit_of_basis_apply_eq_smul {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {ι : Type*} [Finite ι]
    (z : Module.Basis ι ℂ K) {D : L[K, K]} {μ : ι → ℂ} (hμ_ne : ∀ r, μ r ≠ 0)
    (hD : ∀ r, D (z r) = μ r • z r) : IsUnit D := by
  have : Fintype ι := Fintype.ofFinite ι
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  have hinj : Function.Injective (D : K →ₗ[ℂ] K) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hsum : D (∑ r, z.repr x r • z r) = 0 := by rwa [z.sum_repr]
    rw [map_sum] at hsum
    simp_rw [map_smul, hD, smul_smul] at hsum
    have hcoeff := Fintype.linearIndependent_iff.mp z.linearIndependent
      (fun r ↦ z.repr x r * μ r) hsum
    rw [← z.sum_repr x]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [(mul_eq_zero.mp (hcoeff r)).resolve_right (hμ_ne r), zero_smul]
  have hker : LinearMap.ker (D : K →ₗ[ℂ] K) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrange : LinearMap.range (D : K →ₗ[ℂ] K) = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top (f := (D : K →ₗ[ℂ] K))).mp hker
  let e : K ≃L[ℂ] K := ContinuousLinearEquiv.ofBijective D hker hrange
  exact ⟨⟨D, e.symm.toContinuousLinearMap,
    ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x,
    ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x⟩, rfl⟩

omit [CompleteSpace H] in
/-- If $T \in \mathcal{G}$ and $F$ is an eigenvector fixed point of $T$, then
$T_{21} F + T_{22} = C^* U F + E V$ is automatically invertible. -/
theorem IsPseudoUnitary.isUnit_den_of_isEigenvectorFixedPoint {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {F : L[EuclideanSpace ℂ (Fin n), H]} (hF : IsEigenvectorFixedPoint T F) :
    IsUnit (blockEntry21 T ∘L F + blockEntry22 T) := by
  obtain ⟨z, hz⟩ := hT.isEigenvectorFixedPoint_iff_ne_zero.mp hF
  choose μ hμ_ne hμ using hz
  refine isUnit_of_basis_apply_eq_smul z hμ_ne fun r ↦ ?_
  have h2 := congrArg (fun x : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ x.ofLp.2) (hμ r)
  have hT_eq : T = blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) :=
    (blockOp_blockEntries T).symm
  rw [hT_eq] at h2
  simpa only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Prod.smul_snd, add_apply, comp_apply] using h2

omit [CompleteSpace H] in
/-- **Proposition `\label{P}` (forward direction, `main.tex` lines 636–643)**: every eigenvector
fixed point $F$ of $T \in \mathcal{G}$ is a fixed point of the Möbius action `moebiusAction T`. -/
theorem IsEigenvectorFixedPoint.isFixedPt_moebiusAction {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {F : L[EuclideanSpace ℂ (Fin n), H]} (hF : IsEigenvectorFixedPoint T F) :
    Function.IsFixedPt (moebiusAction T) F := by
  obtain ⟨z, hz⟩ := hF
  choose μ hμ using hz
  have hT_eq : T = blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) :=
    (blockOp_blockEntries T).symm
  have hrel_lm :
      ((blockEntry11 T ∘L F + blockEntry12 T : L[EuclideanSpace ℂ (Fin n), H]) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) =
      ((F ∘L (blockEntry21 T ∘L F + blockEntry22 T) : L[EuclideanSpace ℂ (Fin n), H]) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
    refine z.ext fun r ↦ ?_
    have h1 := congrArg (fun y : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ y.ofLp.1) (hμ r)
    have h2 := congrArg (fun y : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ y.ofLp.2) (hμ r)
    rw [hT_eq] at h1 h2
    simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd] at h1 h2
    change blockEntry11 T (F (z r)) + blockEntry12 T (z r) =
      F (blockEntry21 T (F (z r)) + blockEntry22 T (z r))
    rw [h2, map_smul, h1]
  have hrel : blockEntry11 T ∘L F + blockEntry12 T = F ∘L (blockEntry21 T ∘L F + blockEntry22 T) :=
    ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hrel_lm x
  have hden_unit : IsUnit (blockEntry21 T ∘L F + blockEntry22 T) :=
    hT.isUnit_den_of_isEigenvectorFixedPoint ⟨z, fun r ↦ ⟨μ r, hμ r⟩⟩
  rw [Function.IsFixedPt, moebiusAction_def, hrel, comp_assoc,
    mul_ringInverse_eq _ hden_unit, comp_one_eq]

/-- **Proposition `\label{P}` (converse direction, `main.tex` lines 644–648)**: if $F$ is a
fixed point of `moebiusAction T` and $C^* U F + E V$ admits an eigenbasis of $\mathbb{C}^n$, then
$F$ is an eigenvector fixed point of $T$. -/
theorem isEigenvectorFixedPoint_of_isFixedPt_moebiusAction {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {F : L[EuclideanSpace ℂ (Fin n), H]} (hFix : Function.IsFixedPt (moebiusAction T) F)
    (z : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (hz : ∀ r : Fin n, ∃ μ : ℂ,
      ((polarC T)† ∘L polarU T ∘L F + polarE T ∘L polarV T) (z r) = μ • z r) :
    IsEigenvectorFixedPoint T F := by
  let D : L[EuclideanSpace ℂ (Fin n), EuclideanSpace ℂ (Fin n)] :=
    blockEntry21 T ∘L F + blockEntry22 T
  have hD_eq : D = (polarC T)† ∘L polarU T ∘L F + polarE T ∘L polarV T := by
    have h21 : blockEntry21 T = (polarC T)† ∘L polarU T := by
      conv_lhs => rw [hT.polar_eq]; simp
    have h22 : blockEntry22 T = polarE T ∘L polarV T := by
      conv_lhs => rw [hT.polar_eq]; simp
    simp only [D, h21, h22, comp_assoc]
  have hD_unit : IsUnit D := by
    by_contra hnot
    have hF0 : F = 0 := by
      rw [← hFix, moebiusAction_def]
      change (blockEntry11 T ∘L F + blockEntry12 T) ∘L Ring.inverse D = 0
      rw [Ring.inverse_non_unit D hnot, comp_zero]
    have hD22 : D = blockEntry22 T := by simp [D, hF0]
    exact hnot (hD22 ▸ hT.isUnit_blockEntry22)
  have hrel : blockEntry11 T ∘L F + blockEntry12 T = F ∘L D := by
    calc blockEntry11 T ∘L F + blockEntry12 T
        = ((blockEntry11 T ∘L F + blockEntry12 T) ∘L Ring.inverse D) ∘L D := by
            rw [comp_assoc, ringInverse_mul_eq D hD_unit, comp_one_eq]
      _ = F ∘L D := by rw [← moebiusAction_def, hFix]
  refine ⟨z, fun r ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := hz r
  rw [← hD_eq] at hμ
  refine ⟨μ, ?_⟩
  have hT_eq : T = blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) :=
    (blockOp_blockEntries T).symm
  rw [hT_eq]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Prod.smul_fst]
    calc blockEntry11 T (F (z r)) + blockEntry12 T (z r)
        = (blockEntry11 T ∘L F + blockEntry12 T) (z r) := rfl
      _ = (F ∘L D) (z r) := by rw [hrel]
      _ = μ • F (z r) := by simp [comp_apply, hμ, map_smul]
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Prod.smul_snd]
    exact hμ

private lemma apply_eq_self_of_pos_sq_apply_eq_self {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : L[E, E]} (hP : 0 ≤ P) {x : E} (hx : P (P x) = x) : P x = x := by
  have hPpos : P.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hP
  let d : E := P x - x
  have hPd : (P + 1) d = 0 := by
    simp only [d, add_apply, one_apply_eq_self, map_sub, hx]
    abel
  have hinner0 : RCLike.re ⟪(P + 1) d, d⟫_ℂ = 0 := by simp [hPd]
  have hre : RCLike.re ⟪(P + 1) d, d⟫_ℂ = RCLike.re ⟪P d, d⟫_ℂ + ‖d‖ ^ 2 := by
    simp only [add_apply, one_apply_eq_self, inner_add_left, map_add,
      inner_self_eq_norm_sq]
  have hd0 : ‖d‖ = 0 := by
    have hPnn : 0 ≤ RCLike.re ⟪P d, d⟫_ℂ := hPpos.re_inner_nonneg_left d
    nlinarith [norm_nonneg d]
  exact sub_eq_zero.mp (norm_eq_zero.mp hd0)

private lemma polarB_apply_eq_self_of_mem_orthogonal_range {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : K →ₗ[ℂ] H))ᗮ) :
    polarB T h = h := by
  have hCad : ((polarC T)† : L[H, K]) h = 0 := by
    have hmem : h ∈ (polarC T).rangeᗮ := hh
    rw [ContinuousLinearMap.orthogonal_range] at hmem
    exact hmem
  have hsq : polarB T (polarB T h) = h := by
    have h1 := congr($(hT.polarB_sq_sub_polarC_adj) h)
    simp only [sub_apply, comp_apply, one_apply_eq_self, hCad, map_zero,
      sub_zero] at h1
    exact h1
  rw [polarB_def] at hsq ⊢
  exact apply_eq_self_of_pos_sq_apply_eq_self (posSqrt_nonneg _) hsq

private lemma polarE_apply_eq_self_of_mem_ker {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    {z : K} (hz : z ∈ LinearMap.ker (polarC T : K →ₗ[ℂ] H)) :
    polarE T z = z := by
  have hCz : polarC T z = 0 := hz
  have hsq : polarE T (polarE T z) = z := by
    have h1 := congr($(hT.polarE_sq_sub_adj_polarC) z)
    simp only [sub_apply, comp_apply, one_apply_eq_self, hCz, map_zero,
      sub_zero] at h1
    exact h1
  rw [polarE_def] at hsq ⊢
  exact apply_eq_self_of_pos_sq_apply_eq_self (posSqrt_nonneg _) hsq

private lemma polarC_adj_comp_polarU_eq_of_isStarNormal {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : End₂[H, K]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T) :
    ((polarC T)† : L[H, K]) ∘L polarU T = polarV T ∘L ((polarC T)† : L[H, K]) := by
  obtain ⟨_, hUC, _⟩ := hT.isStarNormal_iff.mp hN
  obtain ⟨hU1, _⟩ := Unitary.mem_iff.mp hT.polarU_mem_unitary
  obtain ⟨_, hV2⟩ := Unitary.mem_iff.mp hT.polarV_mem_unitary
  change ((polarU T)† : L[H, H]) ∘L polarU T = 1 at hU1
  change polarV T ∘L ((polarV T)† : L[K, K]) = 1 at hV2
  have hadj : ((polarC T)† : L[H, K]) ∘L ((polarU T)† : L[H, H]) =
      ((polarV T)† : L[K, K]) ∘L ((polarC T)† : L[H, K]) := by
    have h := congrArg ContinuousLinearMap.adjoint hUC
    change (polarU T ∘L polarC T)† = (polarC T ∘L polarV T)† at h
    rw [adjoint_comp, adjoint_comp] at h
    exact h
  calc ((polarC T)† : L[H, K]) ∘L polarU T
      = (polarV T ∘L ((polarV T)† : L[K, K])) ∘L
          (((polarC T)† : L[H, K]) ∘L polarU T) := by rw [hV2, one_comp_eq]
    _ = polarV T ∘L
          ((((polarV T)† : L[K, K]) ∘L ((polarC T)† : L[H, K])) ∘L polarU T) := by
        simp only [comp_assoc]
    _ = polarV T ∘L
          (((polarC T)† : L[H, K]) ∘L (((polarU T)† : L[H, H]) ∘L polarU T)) := by
        rw [← hadj]; simp only [comp_assoc]
    _ = polarV T ∘L ((polarC T)† : L[H, K]) := by rw [hU1, comp_one_eq]

/-- **Remark `\label{R1}` (`main.tex` lines 781–789)**: for a normal pseudo-unitary operator
$T \in \mathcal{G}$, a vector $(h, \mathbf{z}) \in (\mathrm{ran}\,C)^\perp \oplus \ker C$ is an
eigenvector of $T$ with eigenvalue $\mu$ if and only if $U(h) = \mu h$ and
$V(\mathbf{z}) = \mu \mathbf{z}$. -/
theorem IsPseudoUnitary.isEigenvector_of_mem_orthogonal_range_ker_polarC
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : End₂[H, K]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : K →ₗ[ℂ] H))ᗮ)
    {z : K} (hz : z ∈ LinearMap.ker (polarC T : K →ₗ[ℂ] H)) (μ : ℂ) :
    T (WithLp.toLp 2 (h, z)) = μ • WithLp.toLp 2 (h, z) ↔
      polarU T h = μ • h ∧ polarV T z = μ • z := by
  obtain ⟨_, hUC, _⟩ := hT.isStarNormal_iff.mp hN
  have hCad_h : ((polarC T)† : L[H, K]) h = 0 := by
    have hmem : h ∈ (polarC T).rangeᗮ := hh
    rw [ContinuousLinearMap.orthogonal_range] at hmem
    exact hmem
  have hC_z : polarC T z = 0 := hz
  have hUh_mem : polarU T h ∈ (LinearMap.range (polarC T : K →ₗ[ℂ] H))ᗮ := by
    change polarU T h ∈ (polarC T).rangeᗮ
    rw [ContinuousLinearMap.orthogonal_range, LinearMap.mem_ker, coe_coe]
    have h1 := congr($(polarC_adj_comp_polarU_eq_of_isStarNormal hT hN) h)
    simp only [comp_apply, hCad_h, map_zero] at h1
    exact h1
  have hVz_mem : polarV T z ∈ LinearMap.ker (polarC T : K →ₗ[ℂ] H) := by
    rw [LinearMap.mem_ker, coe_coe]
    have h1 := congr($hUC z)
    simp only [comp_apply, hC_z, map_zero] at h1
    exact h1.symm
  have hT_hz : T (WithLp.toLp 2 (h, z)) = WithLp.toLp 2 (polarU T h, polarV T z) := by
    conv_lhs => rw [hT.polar_eq]
    simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, comp_apply,
      polarB_apply_eq_self_of_mem_orthogonal_range hT hUh_mem,
      polarE_apply_eq_self_of_mem_ker hT hVz_mem]
    have hCVz : polarC T (polarV T z) = 0 := hVz_mem
    have hCadUh : ((polarC T)† : L[H, K]) (polarU T h) = 0 := by
      rw [ContinuousLinearMap.orthogonal_range] at hUh_mem
      exact hUh_mem
    rw [hCVz, hCadUh, add_zero, zero_add]
  rw [hT_hz]
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact ⟨congrArg (fun x : Lp₂[H, K] ↦ x.ofLp.1) heq,
      congrArg (fun x : Lp₂[H, K] ↦ x.ofLp.2) heq⟩
  · apply WithLp.ofLp_injective; refine Prod.ext ?_ ?_ <;> simp [h1, h2]

private lemma isStarNormal_of_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : L[E, E]} (hU : U ∈ unitary L[E, E]) :
    IsStarNormal U := by
  rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint]
  intro x
  have h1 := congr(RCLike.re
    $(Unitary.inner_map_map (⟨U, hU⟩ : unitary L[E, E]) x x))
  have h2 := congr(RCLike.re
    $(Unitary.inner_map_map (⟨(U† : L[E, E]), Unitary.star_mem hU⟩ : unitary L[E, E]) x x))
  simp only [inner_self_eq_norm_sq] at h1 h2
  have hn1 : ‖U x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hn2 : ‖(U† : L[E, E]) x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  exact hn1.trans hn2.symm

private lemma isStarNormal_toLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {A : L[E, E]}
    (hA : IsStarNormal A) :
    IsStarNormal (A : E →ₗ[ℂ] E) := by
  have hcomm : (A† : L[E, E]) ∘L A = A ∘L (A† : L[E, E]) := hA.star_comm_self.eq
  have hstar_eq : (star (A : E →ₗ[ℂ] E)).toContinuousLinearMap = (A† : L[E, E]) :=
    LinearMap.toContinuousLinearMap_star (A : E →ₗ[ℂ] E)
  have heq : star (A : E →ₗ[ℂ] E) * (A : E →ₗ[ℂ] E) =
      (A : E →ₗ[ℂ] E) * star (A : E →ₗ[ℂ] E) := by
    apply (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).injective
    ext x
    have hL : ((star (A : E →ₗ[ℂ] E) * (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x =
        ((A† : L[E, E]) ∘L A) x := by
      change (star (A : E →ₗ[ℂ] E)) (A x) = (A† : L[E, E]) (A x)
      rw [← hstar_eq]; rfl
    have hR : (((A : E →ₗ[ℂ] E) * star (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x =
        (A ∘L (A† : L[E, E])) x := by
      change A ((star (A : E →ₗ[ℂ] E)) x) = A ((A† : L[E, E]) x)
      rw [← hstar_eq]; rfl
    change ((star (A : E →ₗ[ℂ] E) * (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x =
      (((A : E →ₗ[ℂ] E) * star (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x
    rw [hL, hR, hcomm]
  exact ⟨heq⟩

private lemma exists_orthonormalBasis_isStarNormal_submodule {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K] (U : Submodule ℂ K)
    {A : L[K, K]} (hA : IsStarNormal A) (hU : ∀ x ∈ U, A x ∈ U)
    (hU' : ∀ x ∈ U, (A† : L[K, K]) x ∈ U) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U)
      (eig : Fin (Module.finrank ℂ U) → ℂ),
      ∀ j, A (b j : K) = eig j • (b j : K) := by
  let A_U : U →L[ℂ] U := A.restrict hU
  have hA_U : IsStarNormal (A_U : U →ₗ[ℂ] U) :=
    isStarNormal_toLinearMap (hA.restrict hU hU')
  obtain ⟨b, eig, hb⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    (A_U : U →ₗ[ℂ] U) (ι := Fin (Module.finrank ℂ U)) (Fintype.card_fin _)
  exact ⟨b, eig, fun j ↦ congrArg Subtype.val (hb j)⟩

private lemma exists_orthonormalBasis_commute_submodule {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K] (U : Submodule ℂ K)
    {A B : L[K, K]} (hA : IsStarNormal A) (hB : IsStarNormal B)
    (hAU : ∀ x ∈ U, A x ∈ U) (hA'U : ∀ x ∈ U, (A† : L[K, K]) x ∈ U)
    (hBU : ∀ x ∈ U, B x ∈ U) (hB'U : ∀ x ∈ U, (B† : L[K, K]) x ∈ U)
    (hAB : A ∘L B = B ∘L A) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U)
      (eigA eigB : Fin (Module.finrank ℂ U) → ℂ),
      (∀ j, A (b j : K) = eigA j • (b j : K)) ∧
      (∀ j, B (b j : K) = eigB j • (b j : K)) := by
  let A_U : U →L[ℂ] U := A.restrict hAU
  let B_U : U →L[ℂ] U := B.restrict hBU
  have hA_U : IsStarNormal (A_U : U →ₗ[ℂ] U) :=
    isStarNormal_toLinearMap (hA.restrict hAU hA'U)
  have hB_U : IsStarNormal (B_U : U →ₗ[ℂ] U) :=
    isStarNormal_toLinearMap (hB.restrict hBU hB'U)
  have hAB_U : Commute (A_U : U →ₗ[ℂ] U) (B_U : U →ₗ[ℂ] U) := by
    rw [Commute, SemiconjBy]
    refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    exact congr($hAB x)
  obtain ⟨b, eig, hb⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    (fun b : Bool ↦ if b then (A_U : U →ₗ[ℂ] U) else (B_U : U →ₗ[ℂ] U))
    (fun b ↦ by cases b <;> assumption)
    (fun a b hab ↦ by
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hAB_U.symm
      · exact hAB_U
      · exact absurd rfl hab)
    (κ := Fin (Module.finrank ℂ U)) (Fintype.card_fin _)
  exact ⟨b, eig true, eig false,
    fun j ↦ congrArg Subtype.val (hb true j),
    fun j ↦ congrArg Subtype.val (hb false j)⟩

omit [CompleteSpace H] in
private lemma exists_contraction_of_orthonormal_frames {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {ι : Type*} [Fintype ι]
    (z : OrthonormalBasis ι ℂ K) (img : ι → H)
    (horth : ∀ p q : ι, p ≠ q → ⟪img p, img q⟫_ℂ = 0)
    (hnorm : ∀ q : ι, ‖img q‖ ≤ 1) :
    ∃ F : L[K, H], ‖F‖ ≤ 1 ∧ ∀ q : ι, F (z q) = img q := by
  classical
  let F_lm : K →ₗ[ℂ] H := z.toBasis.constr ℂ img
  let F : L[K, H] := F_lm.toContinuousLinearMap
  have hF_apply : ∀ q : ι, F (z q) = img q := fun q ↦ by
    change F_lm (z.toBasis q) = img q
    exact z.toBasis.constr_basis ℂ img q
  refine ⟨F, ?_, hF_apply⟩
  refine F.opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hFx : F x = ∑ q : ι, z.repr x q • img q := by
    conv_lhs => rw [← z.sum_repr x]
    rw [map_sum]
    simp_rw [map_smul, hF_apply]
  have hsq_le : ‖F x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hFx, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    have hdiag : (∑ q : ι, ⟪z.repr x q • img q, ∑ p : ι, z.repr x p • img p⟫_ℂ).re =
        ∑ q : ι, ‖z.repr x q‖ ^ 2 * ‖img q‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single q]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
          ← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow]
        change (((‖(z.repr x).ofLp q‖ ^ 2 : ℝ) : ℂ) * ((‖img q‖ ^ 2 : ℝ) : ℂ)).re =
          ‖(z.repr x).ofLp q‖ ^ 2 * ‖img q‖ ^ 2
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      · intro p _ hpq
        rw [inner_smul_left, inner_smul_right, horth q p hpq.symm, mul_zero]
        simp
      · intro hq_not
        exact absurd (Finset.mem_univ q) hq_not
    change (∑ q : ι, ⟪z.repr x q • img q, ∑ p : ι, z.repr x p • img p⟫_ℂ).re ≤ ‖x‖ ^ 2
    rw [hdiag, ← z.sum_sq_norm_inner_right x]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [z.repr_apply_apply]
    have h1 : ‖img q‖ ^ 2 ≤ 1 := by
      nlinarith [hnorm q, norm_nonneg (img q)]
    nlinarith [sq_nonneg ‖⟪z q, x⟫_ℂ‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

/-- **Non-generic fixed points from shared boundary eigenvalues (`main.tex` lines 809–813)**:
when $T \in \mathcal{G}$ is normal on $H \oplus \mathbb{C}^n$ and
$U|_{(\mathrm{ran}\,C)^\perp}$ and $V|_{(\ker C)}$ share an eigenvalue $\mu$ (with nonzero
eigenvectors $h_0 \in (\mathrm{ran}\,C)^\perp$ and $z_0 \in \ker C$), $T$ admits an eigenvector
fixed point $F \in \overline{\mathcal{B}}$ that acts non-trivially on $\ker C$ (hence is not of
generic type). -/
theorem IsPseudoUnitary.exists_nonGeneric_eigenvectorFixedPoint_of_common_eigenvalue {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {μ : ℂ} {h₀ : H} (hh₀_mem : h₀ ∈ (LinearMap.range (polarC T :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ)
    (hh₀_ne : h₀ ≠ 0) (hh₀_eig : polarU T h₀ = μ • h₀)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀_mem : z₀ ∈ LinearMap.ker (polarC T :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))
    (hz₀_ne : z₀ ≠ 0) (hz₀_eig : polarV T z₀ = μ • z₀) :
    ∃ F ∈ operatorClosedUnitBall H (EuclideanSpace ℂ (Fin n)),
      IsEigenvectorFixedPoint T F ∧ Function.IsFixedPt (moebiusAction T) F ∧
      ∃ v ∈ LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H), F v ≠ 0 := by
  let K := EuclideanSpace ℂ (Fin n)
  let U := polarU T; let V := polarV T; let C := polarC T; let B := polarB T; let E := polarE T
  obtain ⟨_, hUC, hVE⟩ := hT.isStarNormal_iff.mp hN
  obtain ⟨hU1, _⟩ := Unitary.mem_iff.mp hT.polarU_mem_unitary
  obtain ⟨_, hV2⟩ := Unitary.mem_iff.mp hT.polarV_mem_unitary
  change (U† : L[H, H]) ∘L U = 1 at hU1
  change V ∘L (V† : L[K, K]) = 1 at hV2
  have hCU : (C† : L[H, K]) ∘L U = V ∘L (C† : L[H, K]) :=
    polarC_adj_comp_polarU_eq_of_isStarNormal hT hN
  let K₀ : Submodule ℂ K := LinearMap.ker (C : K →ₗ[ℂ] H)
  let K' : Submodule ℂ K := K₀ᗮ
  have hV_K₀ : ∀ x ∈ K₀, V x ∈ K₀ := fun x hx ↦ by
    have hCx : C x = 0 := hx
    have h1 := congr($hUC x)
    change C (V x) = 0
    calc C (V x) = (C ∘L V) x := rfl
      _ = (U ∘L C) x := by rw [← h1]
      _ = U (C x) := rfl
      _ = 0 := by rw [hCx, map_zero]
  have hVadj_K₀ : ∀ x ∈ K₀, (V† : L[K, K]) x ∈ K₀ := fun x hx ↦ by
    have hCx : C x = 0 := hx
    have hVVx : V ((V† : L[K, K]) x) = x := by
      simpa only [comp_apply, one_apply_eq_self] using congr($hV2 x)
    have h1 := congr($hUC ((V† : L[K, K]) x))
    have hUCVx : U (C ((V† : L[K, K]) x)) = 0 := by
      calc U (C ((V† : L[K, K]) x)) = (U ∘L C) ((V† : L[K, K]) x) := rfl
        _ = (C ∘L V) ((V† : L[K, K]) x) := h1
        _ = C (V ((V† : L[K, K]) x)) := rfl
        _ = 0 := by rw [hVVx, hCx]
    change C ((V† : L[K, K]) x) = 0
    calc C ((V† : L[K, K]) x)
        = ((U† : L[H, H]) ∘L U) (C ((V† : L[K, K]) x)) := by
            rw [hU1, one_apply_eq_self]
      _ = (U† : L[H, H]) (U (C ((V† : L[K, K]) x))) := rfl
      _ = 0 := by rw [hUCVx, map_zero]
  have hV_K' : ∀ x ∈ K', V x ∈ K' := fun x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← adjoint_inner_left V]
    exact hx ((V† : L[K, K]) u) (hVadj_K₀ u hu)
  have hVadj_K' : ∀ x ∈ K', (V† : L[K, K]) x ∈ K' := fun x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [adjoint_inner_right V]
    exact hx (V u) (hV_K₀ u hu)
  have hE_K' : ∀ x ∈ K', E x ∈ K' := fun x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    have hadj : (E† : L[K, K]) = E := adjoint_polarE T
    rw [← adjoint_inner_left E, hadj, polarE_apply_eq_self_of_mem_ker hT hu]
    exact hx u hu
  have hEadj_K' : ∀ x ∈ K', (E† : L[K, K]) x ∈ K' := fun x hx ↦ by
    have hadj : (E† : L[K, K]) = E := adjoint_polarE T
    rw [hadj]
    exact hE_K' x hx
  have hV_norm : IsStarNormal V := isStarNormal_of_mem_unitary hT.polarV_mem_unitary
  have hE_norm : IsStarNormal E := by
    dsimp only [E]; rw [polarE_def]; exact (isSelfAdjoint_posSqrt _).isStarNormal
  obtain ⟨b₁, eigV₁, eigE₁, hV_b₁, hE_b₁⟩ :=
    exists_orthonormalBasis_commute_submodule K' hV_norm hE_norm hV_K' hVadj_K' hE_K' hEadj_K' hVE
  obtain ⟨b₀, ν, hV_b₀⟩ :=
    exists_orthonormalBasis_isStarNormal_submodule K₀ hV_norm hV_K₀ hVadj_K₀
  let k : ℕ := Module.finrank ℂ K'
  let m : ℕ := Module.finrank ℂ K₀
  have hkm : k + m = n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K₀
    rw [finrank_euclideanSpace_fin] at hsum
    linarith
  let v_sum : Fin k ⊕ Fin m → K :=
    Sum.elim (fun j : Fin k ↦ (b₁ j : K)) (fun s : Fin m ↦ (b₀ s : K))
  have hv_orth : Orthonormal ℂ v_sum := by
    rw [orthonormal_iff_ite]
    rintro (j | s) (j' | s')
    · simp only [v_sum, Sum.elim_inl, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp b₁.orthonormal j j'
    · simp only [v_sum, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (b₀ s').2 ((b₁ j).2 : (b₁ j : K) ∈ K₀ᗮ)
    · simp only [v_sum, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (b₀ s).2 ((b₁ j').2 : (b₁ j' : K) ∈ K₀ᗮ)
    · simp only [v_sum, Sum.elim_inr, Sum.inr.injEq]
      exact orthonormal_iff_ite.mp b₀.orthonormal s s'
  have hcard_sum : Fintype.card (Fin k ⊕ Fin m) = Module.finrank ℂ K := by
    simp [K, hkm]
  have : Nonempty (Fin k ⊕ Fin m) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hkm]
    exact Nat.pos_of_ne_zero fun hn0 ↦ hz₀_ne (by subst hn0; exact Subsingleton.elim _ _))
  let z_sum_basis : Module.Basis (Fin k ⊕ Fin m) ℂ K :=
    basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent hcard_sum
  let z_sum_onb : OrthonormalBasis (Fin k ⊕ Fin m) ℂ K :=
    z_sum_basis.toOrthonormalBasis (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])
  let e_idx : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  let z_onb : OrthonormalBasis (Fin n) ℂ K := z_sum_onb.reindex e_idx.symm
  have hz_sum_apply : ∀ q : Fin k ⊕ Fin m, z_sum_onb q = v_sum q := fun q ↦ by
    simp [z_sum_onb, z_sum_basis]
  have hz₀_eig_exist : ∃ s₀ : Fin m, ν s₀ = μ := by
    let V₀ : K₀ →L[ℂ] K₀ := V.restrict hV_K₀
    have hV₀_b₀ : ∀ s : Fin m, V₀ (b₀ s) = ν s • b₀ s := fun s ↦ Subtype.ext (hV_b₀ s)
    let z₀_sub : K₀ := ⟨z₀, hz₀_mem⟩
    have hz₀_sub_ne : z₀_sub ≠ 0 := fun h0 ↦ hz₀_ne (congrArg Subtype.val h0)
    have hex : ∃ s₀ : Fin m, b₀.repr z₀_sub s₀ ≠ 0 := by
      by_contra! hall
      apply hz₀_sub_ne
      rw [← b₀.sum_repr z₀_sub]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [hall s]
    obtain ⟨s₀, hs₀⟩ := hex
    refine ⟨s₀, ?_⟩
    have hV₀_z₀ : V₀ z₀_sub = μ • z₀_sub := by
      apply Subtype.ext; exact hz₀_eig
    have hcoord1 : b₀.repr (V₀ z₀_sub) s₀ = μ * b₀.repr z₀_sub s₀ := by
      rw [hV₀_z₀, map_smul, PiLp.smul_apply, smul_eq_mul]
    have hcoord2 : b₀.repr (V₀ z₀_sub) s₀ = ν s₀ * b₀.repr z₀_sub s₀ := by
      conv_lhs => rw [← b₀.sum_repr z₀_sub]
      rw [map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s₀]
      · rw [map_smul, hV₀_b₀ s₀, map_smul, map_smul, b₀.repr_self, PiLp.smul_apply,
          PiLp.smul_apply, PiLp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      · intro s _ hs
        rw [map_smul, hV₀_b₀ s, map_smul, map_smul, b₀.repr_self, PiLp.smul_apply,
          PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs),
          smul_eq_mul, smul_eq_mul, mul_zero, mul_zero]
      · intro hs₀_not
        exact absurd (Finset.mem_univ s₀) hs₀_not
    exact mul_right_cancel₀ hs₀ (hcoord2.symm.trans hcoord1)
  obtain ⟨s₀, hs₀_eig⟩ := hz₀_eig_exist
  have hh₀_pos : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀_ne
  let u₀ : H := ((‖h₀‖⁻¹ : ℝ) : ℂ) • h₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hh₀_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  have hu₀_mem : u₀ ∈ (LinearMap.range (C : K →ₗ[ℂ] H))ᗮ :=
    Submodule.smul_mem _ _ hh₀_mem
  have hu₀_eig : U u₀ = μ • u₀ := by
    dsimp only [u₀]
    rw [map_smul, hh₀_eig, smul_comm]
  have hCb₁_ne : ∀ j : Fin k, C (b₁ j : K) ≠ 0 := fun j hC0 ↦ by
    have hmemK₀ : (b₁ j : K) ∈ K₀ := hC0
    have h0 := Submodule.inner_right_of_mem_orthogonal hmemK₀ ((b₁ j).2 : (b₁ j : K) ∈ K₀ᗮ)
    rw [inner_self_eq_zero] at h0
    have hn := b₁.norm_eq_one j
    rw [← Submodule.norm_coe, h0, norm_zero] at hn
    exact zero_ne_one hn
  have hCb₁_pos : ∀ j : Fin k, 0 < ‖C (b₁ j : K)‖ := fun j ↦ norm_pos_iff.mpr (hCb₁_ne j)
  have hCadC_b₁ : ∀ j : Fin k,
      ((C† : L[H, K]) (C (b₁ j : K))) =
        ((‖C (b₁ j : K)‖ ^ 2 : ℝ) : ℂ) • (b₁ j : K) ∧
      eigE₁ j ^ 2 - 1 = ((‖C (b₁ j : K)‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    let w : K := (b₁ j : K)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [Submodule.norm_coe]
      exact b₁.norm_eq_one j
    have hE2 := congr($(hT.polarE_sq_sub_adj_polarC) w)
    simp only [sub_apply, comp_apply, one_apply_eq_self] at hE2
    have hEEw : E (E w) = (eigE₁ j ^ 2) • w := by
      rw [hE_b₁ j, map_smul, hE_b₁ j, smul_smul, sq]
    have hCadCw : ((C† : L[H, K]) (C w)) = (eigE₁ j ^ 2 - 1) • w := by
      have hsub : (eigE₁ j ^ 2) • w - ((C† : L[H, K]) (C w)) = w := by
        simpa only [E, C, hEEw] using hE2
      calc ((C† : L[H, K]) (C w))
          = (eigE₁ j ^ 2) • w - ((eigE₁ j ^ 2) • w - ((C† : L[H, K]) (C w))) := by abel
        _ = (eigE₁ j ^ 2) • w - w := by rw [hsub]
        _ = (eigE₁ j ^ 2 - 1) • w := by rw [sub_smul, one_smul]
    have hinner := congrArg (fun x : K ↦ ⟪w, x⟫_ℂ) hCadCw
    rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hw_norm] at hinner
    simp only [RCLike.ofReal_one, one_pow, mul_one] at hinner
    rw [← RCLike.ofReal_pow] at hinner
    rw [← hinner] at hCadCw
    exact ⟨hCadCw, hinner.symm⟩
  let img_sum : Fin k ⊕ Fin m → H := Sum.elim
    (fun j : Fin k ↦ ((‖C (b₁ j : K)‖⁻¹ : ℝ) : ℂ) • C (b₁ j : K))
    (fun s : Fin m ↦ if s = s₀ then u₀ else 0)
  have horth_img : ∀ p q : Fin k ⊕ Fin m, p ≠ q → ⟪img_sum p, img_sum q⟫_ℂ = 0 := by
    rintro (j | s) (j' | s') hpq
    · have hjj' : j ≠ j' := fun h ↦ hpq (congrArg Sum.inl h)
      have horth_jj' : ⟪(b₁ j : K), (b₁ j' : K)⟫_ℂ = 0 := b₁.inner_eq_zero hjj'
      simp only [img_sum, Sum.elim_inl, inner_smul_left, inner_smul_right]
      rw [← adjoint_inner_right, (hCadC_b₁ j').1, inner_smul_right,
        horth_jj', mul_zero, mul_zero, mul_zero]
    · simp only [img_sum, Sum.elim_inl, Sum.elim_inr, inner_smul_left]
      split_ifs with hs
      · have hmem_ran : C (b₁ j : K) ∈ LinearMap.range (C : K →ₗ[ℂ] H) := ⟨(b₁ j : K), rfl⟩
        rw [Submodule.inner_right_of_mem_orthogonal hmem_ran hu₀_mem, mul_zero]
      · simp
    · simp only [img_sum, Sum.elim_inr, Sum.elim_inl, inner_smul_right]
      split_ifs with hs
      · have hmem_ran : C (b₁ j' : K) ∈ LinearMap.range (C : K →ₗ[ℂ] H) := ⟨(b₁ j' : K), rfl⟩
        rw [Submodule.inner_left_of_mem_orthogonal hmem_ran hu₀_mem, mul_zero]
      · simp
    · have hss' : s ≠ s' := fun h ↦ hpq (congrArg Sum.inr h)
      simp only [img_sum, Sum.elim_inr]
      split_ifs with hs hs'
      · exact absurd (hs.trans hs'.symm) hss'
      · simp
      · simp
      · simp
  have hnorm_img : ∀ q : Fin k ⊕ Fin m, ‖img_sum q‖ ≤ 1 := by
    rintro (j | s)
    · simp only [img_sum, Sum.elim_inl, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (hCb₁_pos j).ne', le_rfl]
    · simp only [img_sum, Sum.elim_inr]
      split_ifs
      · exact hu₀_norm.le
      · simp
  obtain ⟨F, hF_norm_le, hF_apply_sum⟩ :=
    exists_contraction_of_orthonormal_frames z_sum_onb img_sum horth_img hnorm_img
  have hF_b₁ : ∀ j : Fin k, F (b₁ j : K) =
      ((‖C (b₁ j : K)‖⁻¹ : ℝ) : ℂ) • C (b₁ j : K) := fun j ↦ by
    have h := hF_apply_sum (Sum.inl j)
    simpa [hz_sum_apply, v_sum, img_sum] using h
  have hF_b₀ : ∀ s : Fin m, F (b₀ s : K) = if s = s₀ then u₀ else 0 := fun s ↦ by
    have h := hF_apply_sum (Sum.inr s)
    simpa [hz_sum_apply, v_sum, img_sum] using h
  have hF_eig : IsEigenvectorFixedPoint T F := by
    refine ⟨z_onb.toBasis, fun r ↦ ?_⟩
    have hzr : z_onb.toBasis r = z_sum_onb (e_idx r) := by
      simp [z_onb]
    rw [hzr]
    rcases hq : e_idx r with j | s
    · rw [hz_sum_apply]
      dsimp only [v_sum, Sum.elim_inl]
      let w : K := (b₁ j : K)
      let lam : ℂ := eigV₁ j
      let a : ℂ := eigE₁ j
      let d : ℝ := ‖C w‖
      have hd_pos : 0 < d := hCb₁_pos j
      have hFw : F w = ((d⁻¹ : ℝ) : ℂ) • C w := hF_b₁ j
      have hVw : V w = lam • w := hV_b₁ j
      have hEw : E w = a • w := hE_b₁ j
      have hUCw : U (C w) = lam • C w := by
        have h1 := congr($hUC w)
        change U (C w) = C (V w) at h1
        rw [h1, hVw, map_smul]
      have hBCw : B (C w) = a • C w := by
        have h1 := congr($hT.polarB_comp_polarC_eq w)
        change B (C w) = C (E w) at h1
        rw [h1, hEw, map_smul]
      have hCadUCw : ((C† : L[H, K]) (U (C w))) = (lam * ((d ^ 2 : ℝ) : ℂ)) • w := by
        rw [hUCw, map_smul, (hCadC_b₁ j).1, smul_smul]
      refine ⟨lam * (a + (d : ℂ)), ?_⟩
      conv_lhs => rw [hT.polar_eq]
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
          WithLp.ofLp_smul, Prod.smul_fst, comp_apply]
        change B (U (F w)) + C (V w) = (lam * (a + (d : ℂ))) • F w
        rw [hFw, map_smul, map_smul, hUCw, map_smul, hBCw, hVw, map_smul,
          smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        have hd_inv : ((d⁻¹ : ℝ) : ℂ) * (d : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hd_pos.ne', Complex.ofReal_one]
        calc ((d⁻¹ : ℝ) : ℂ) * lam * a + lam
            = ((d⁻¹ : ℝ) : ℂ) * lam * a + lam * (((d⁻¹ : ℝ) : ℂ) * (d : ℂ)) := by
                rw [hd_inv, mul_one]
          _ = lam * (a + (d : ℂ)) * ((d⁻¹ : ℝ) : ℂ) := by ring
      · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
          WithLp.ofLp_smul, Prod.smul_snd, comp_apply]
        change (C† : L[H, K]) (U (F w)) + E (V w) = (lam * (a + (d : ℂ))) • w
        rw [hFw, map_smul, map_smul, hCadUCw, hVw, map_smul, hEw,
          smul_smul, smul_smul, ← add_smul]
        congr 1
        have hd_inv : ((d⁻¹ : ℝ) : ℂ) * (d : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hd_pos.ne', Complex.ofReal_one]
        rw [Complex.ofReal_pow]
        calc ((d⁻¹ : ℝ) : ℂ) * (lam * (d : ℂ) ^ 2) + lam * a
            = lam * (((d⁻¹ : ℝ) : ℂ) * (d : ℂ)) * (d : ℂ) + lam * a := by ring
          _ = lam * (a + (d : ℂ)) := by rw [hd_inv]; ring
    · rw [hz_sum_apply]
      dsimp only [v_sum, Sum.elim_inr]
      rw [hF_b₀ s]
      split_ifs with hs
      · subst hs
        refine ⟨μ, (hT.isEigenvector_of_mem_orthogonal_range_ker_polarC hN hu₀_mem
          (b₀ s).2 μ).mpr ⟨hu₀_eig, hs₀_eig ▸ hV_b₀ s⟩⟩
      · refine ⟨ν s, (hT.isEigenvector_of_mem_orthogonal_range_ker_polarC hN
          (Submodule.zero_mem _) (b₀ s).2 (ν s)).mpr ⟨by simp, hV_b₀ s⟩⟩
  refine ⟨F, mem_operatorClosedUnitBall_iff.mpr hF_norm_le, hF_eig,
    hF_eig.isFixedPt_moebiusAction hT, (b₀ s₀ : K), (b₀ s₀).2, ?_⟩
  rw [hF_b₀ s₀]
  simpa using hu₀_ne

end EigenvectorFixedPoints

end

end Papers.arxiv_2210_16759
