module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, "Bases equivalent to the
   unit vector basis of $c_0$ or $\ell_p$", arXiv:2202.07057v1, https://arxiv.org/abs/2202.07057.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnconditionalBasisRigidity.Subsymmetric
public import Mathlib.Analysis.Normed.Module.Completion

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort

/-!
# Garling's Space $g(w, 1)$ and its Subsymmetric Basis

This module constructs Garling's sequence space $g(w, 1)$ with decreasing weight
`w k = 1 / Real.sqrt (k + 1)` over an `RCLike` scalar field `𝕜 : Type u`, as the
`UniformSpace.Completion` of finitely supported sequences `ℕ →₀ 𝕜` equipped with the Garling norm
`‖x‖ = ⨆ (k : ℕ) (φ : Fin k ↪o ℕ), ∑ j : Fin k, w j * ‖x (φ j)‖`.

The canonical unit vector basis `garlingBasis 𝕜 : UnconditionalSchauderBasis ℕ 𝕜 (GarlingSpace 𝕜)`
is `1`-unconditional, normalized, and `1`-subsymmetric (`garlingBasis_isSubsymmetric`), providing
the classical counterexample of a subsymmetric basis that is not symmetric (used in Remark 1.6 of
`arXiv:2202.07057v1`, `main.tex:126-130`).

## Main declarations

- `Papers.arxiv_2202_07057.garlingWeight`: the Garling weight `k ↦ 1 / Real.sqrt (k + 1)`.
- `Papers.arxiv_2202_07057.GarlingPre` and `Papers.arxiv_2202_07057.garlingNorm`: the finitely
  supported sequence pre-space and Garling norm.
- `Papers.arxiv_2202_07057.GarlingSpace`: the Banach completion `UniformSpace.Completion`.
- `Papers.arxiv_2202_07057.garlingBasis`: the canonical unconditional Schauder basis of
  `GarlingSpace 𝕜`.
- `Papers.arxiv_2202_07057.garlingBasis_subseq_norm_eq` and
  `Papers.arxiv_2202_07057.garlingBasis_isSubsymmetric`: `1`-subsymmetry of `garlingBasis 𝕜`.

## References

- D. J. H. Garling, *A class of reflexive symmetric BK-spaces*, Canad. J. Math. **21** (1969),
  602–608.
- P. G. Casazza, *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*,
  `arXiv:2202.07057v1`, Remark 1.6 (`main.tex:126-130`).
-/

namespace Papers.arxiv_2202_07057

public section

universe u

section Weight

/-- The Garling weight `w k = 1 / Real.sqrt (k + 1)` for `k : ℕ`. -/
noncomputable def garlingWeight (k : ℕ) : ℝ :=
  1 / Real.sqrt ((k : ℝ) + 1)

theorem garlingWeight_def (k : ℕ) :
    garlingWeight k = 1 / Real.sqrt ((k : ℝ) + 1) := by
  rfl

theorem garlingWeight_zero : garlingWeight 0 = 1 := by
  simp [garlingWeight]

theorem garlingWeight_pos (k : ℕ) : 0 < garlingWeight k := by
  unfold garlingWeight
  positivity

theorem garlingWeight_nonneg (k : ℕ) : 0 ≤ garlingWeight k :=
  (garlingWeight_pos k).le

theorem garlingWeight_antitone : Antitone garlingWeight := by
  intro m n hmn
  unfold garlingWeight
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.add_le_add_right hmn 1

theorem garlingWeight_le_one (k : ℕ) : garlingWeight k ≤ 1 := by
  simpa only [garlingWeight_zero] using garlingWeight_antitone (Nat.zero_le k)

end Weight

section GarlingPreSpace

/-- Finitely supported sequences `ℕ →₀ 𝕜` equipped with the Garling norm `g(w, 1)`. -/
@[ext]
structure GarlingPre (𝕜 : Type u) [Zero 𝕜] where
  /-- Underlying finitely supported sequence `ℕ →₀ 𝕜`. -/
  toFinsupp : ℕ →₀ 𝕜

namespace GarlingPre

section Algebraic

variable {𝕜 : Type u}

/-- Basis unit vector at index `i` in `GarlingPre 𝕜`. -/
@[expose] noncomputable def single [Zero 𝕜] (i : ℕ) (c : 𝕜) : GarlingPre 𝕜 :=
  ⟨Finsupp.single i c⟩

@[simp]
theorem toFinsupp_single [Zero 𝕜] (i : ℕ) (c : 𝕜) :
    (single i c).toFinsupp = Finsupp.single i c := rfl

noncomputable instance [AddCommGroup 𝕜] : AddCommGroup (GarlingPre 𝕜) where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  add_assoc x y z := GarlingPre.ext (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero := ⟨0⟩
  zero_add x := GarlingPre.ext (zero_add x.toFinsupp)
  add_zero x := GarlingPre.ext (add_zero x.toFinsupp)
  nsmul n x := ⟨n • x.toFinsupp⟩
  nsmul_zero x := GarlingPre.ext (zero_nsmul x.toFinsupp)
  nsmul_succ n x := GarlingPre.ext (AddMonoid.nsmul_succ n x.toFinsupp)
  neg x := ⟨-x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  zsmul_zero' x := GarlingPre.ext (zero_zsmul x.toFinsupp)
  zsmul_succ' n x := GarlingPre.ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := GarlingPre.ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := GarlingPre.ext (neg_add_cancel x.toFinsupp)
  add_comm x y := GarlingPre.ext (add_comm x.toFinsupp y.toFinsupp)

@[simp]
theorem toFinsupp_zero [AddCommGroup 𝕜] : (0 : GarlingPre 𝕜).toFinsupp = 0 := rfl

@[simp]
theorem toFinsupp_add [AddCommGroup 𝕜] (x y : GarlingPre 𝕜) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp]
theorem toFinsupp_neg [AddCommGroup 𝕜] (x : GarlingPre 𝕜) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp]
theorem toFinsupp_sub [AddCommGroup 𝕜] (x y : GarlingPre 𝕜) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by
  rw [sub_eq_add_neg, toFinsupp_add, toFinsupp_neg, sub_eq_add_neg]

noncomputable instance [Ring 𝕜] : Module 𝕜 (GarlingPre 𝕜) where
  smul c x := ⟨c • x.toFinsupp⟩
  one_smul x := GarlingPre.ext (one_smul 𝕜 x.toFinsupp)
  mul_smul c d x := GarlingPre.ext (mul_smul c d x.toFinsupp)
  smul_zero c := GarlingPre.ext (smul_zero c)
  smul_add c x y := GarlingPre.ext (smul_add c x.toFinsupp y.toFinsupp)
  add_smul c d x := GarlingPre.ext (add_smul c d x.toFinsupp)
  zero_smul x := GarlingPre.ext (zero_smul 𝕜 x.toFinsupp)

@[simp]
theorem toFinsupp_smul [Ring 𝕜] (c : 𝕜) (x : GarlingPre 𝕜) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

/-- The Garling norm on finitely supported sequences:
`⨆ (k : ℕ) (φ : Fin k ↪o ℕ), ∑ j : Fin k, garlingWeight j * ‖x (φ j)‖`. -/
@[expose] noncomputable def garlingNorm [NormedAddCommGroup 𝕜] (x : GarlingPre 𝕜) : ℝ :=
  ⨆ (k : ℕ) (φ : Fin k ↪o ℕ), ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖

theorem garlingNorm_eq_iSup [NormedAddCommGroup 𝕜] (x : GarlingPre 𝕜) :
    garlingNorm x =
      ⨆ (k : ℕ) (φ : Fin k ↪o ℕ), ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖ := by
  rfl

noncomputable instance [NormedAddCommGroup 𝕜] : Norm (GarlingPre 𝕜) where
  norm := garlingNorm

theorem norm_eq_garlingNorm [NormedAddCommGroup 𝕜] (x : GarlingPre 𝕜) :
    ‖x‖ = garlingNorm x := rfl

private def finValEmb (k : ℕ) : Fin k ↪o ℕ :=
  OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono

private instance (k : ℕ) : Nonempty (Fin k ↪o ℕ) :=
  ⟨finValEmb k⟩

private lemma garlingSum_le_sum_support [NormedAddCommGroup 𝕜]
    (x : GarlingPre 𝕜) (k : ℕ) (φ : Fin k ↪o ℕ) :
    ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖ ≤
      ∑ n ∈ x.toFinsupp.support, ‖x.toFinsupp n‖ := by
  let B : Finset (Fin k) := Finset.univ.filter (fun j ↦ φ j ∈ x.toFinsupp.support)
  calc ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖
      = ∑ j ∈ B, garlingWeight j * ‖x.toFinsupp (φ j)‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin k ↦ φ j ∈ x.toFinsupp.support)]
        have hzero :
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ φ j ∉ x.toFinsupp.support),
              garlingWeight j * ‖x.toFinsupp (φ j)‖ = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hnot : φ j ∉ x.toFinsupp.support := (Finset.mem_filter.mp hj).2
          rw [Finsupp.notMem_support_iff.mp hnot]
          simp
        rw [hzero, add_zero]
    _ ≤ ∑ j ∈ B, ‖x.toFinsupp (φ j)‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_of_le_one_left (norm_nonneg _) (garlingWeight_le_one j)
    _ = ∑ n ∈ B.image φ, ‖x.toFinsupp n‖ := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact φ.injective hab
    _ ≤ ∑ n ∈ x.toFinsupp.support, ‖x.toFinsupp n‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
        · intro _ _ _
          exact norm_nonneg _

private lemma bddAbove_garlingSum [NormedAddCommGroup 𝕜] (x : GarlingPre 𝕜) (k : ℕ) :
    BddAbove (Set.range fun φ : Fin k ↪o ℕ ↦
      ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖) := by
  refine ⟨∑ n ∈ x.toFinsupp.support, ‖x.toFinsupp n‖, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact garlingSum_le_sum_support x k φ

private lemma bddAbove_garlingNorm_outer [NormedAddCommGroup 𝕜] (x : GarlingPre 𝕜) :
    BddAbove (Set.range fun k : ℕ ↦
      ⨆ φ : Fin k ↪o ℕ, ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖) := by
  refine ⟨∑ n ∈ x.toFinsupp.support, ‖x.toFinsupp n‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact ciSup_le fun φ ↦ garlingSum_le_sum_support x k φ

theorem garlingSum_le_garlingNorm [NormedAddCommGroup 𝕜]
    (x : GarlingPre 𝕜) (k : ℕ) (φ : Fin k ↪o ℕ) :
    ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖ ≤ garlingNorm x := by
  unfold garlingNorm
  exact le_trans (le_ciSup (bddAbove_garlingSum x k) φ)
    (le_ciSup (bddAbove_garlingNorm_outer x) k)

theorem garlingNorm_nonneg [NormedAddCommGroup 𝕜] (x : GarlingPre 𝕜) : 0 ≤ garlingNorm x := by
  have h := garlingSum_le_garlingNorm x 0 (finValEmb 0)
  simpa using h

theorem norm_apply_le_garlingNorm [NormedAddCommGroup 𝕜] (x : GarlingPre 𝕜) (n : ℕ) :
    ‖x.toFinsupp n‖ ≤ garlingNorm x := by
  let φ : Fin 1 ↪o ℕ := ⟨⟨fun _ ↦ n, fun a b _ ↦ Subsingleton.elim a b⟩, by
    intro a b
    simp [Subsingleton.elim a b]⟩
  have h := garlingSum_le_garlingNorm x 1 φ
  rw [Fin.sum_univ_one] at h
  have h0 : ((0 : Fin 1) : ℕ) = 0 := rfl
  have hφ0 : φ 0 = n := rfl
  rw [h0, garlingWeight_zero, one_mul, hφ0] at h
  exact h

private lemma garlingNorm_zero [NormedAddCommGroup 𝕜] :
    garlingNorm (0 : GarlingPre 𝕜) = 0 := by
  apply le_antisymm _ (garlingNorm_nonneg 0)
  unfold garlingNorm
  exact ciSup_le fun k ↦ ciSup_le fun φ ↦ by simp

private lemma garlingNorm_add_le [NormedAddCommGroup 𝕜] (x y : GarlingPre 𝕜) :
    garlingNorm (x + y) ≤ garlingNorm x + garlingNorm y := by
  unfold garlingNorm
  refine ciSup_le fun k ↦ ciSup_le fun φ ↦ ?_
  calc ∑ j : Fin k, garlingWeight j * ‖(x + y).toFinsupp (φ j)‖
      ≤ ∑ j : Fin k, garlingWeight j * (‖x.toFinsupp (φ j)‖ + ‖y.toFinsupp (φ j)‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [toFinsupp_add, Finsupp.add_apply]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (garlingWeight_nonneg j)
    _ = (∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖) +
          (∑ j : Fin k, garlingWeight j * ‖y.toFinsupp (φ j)‖) := by
        simp [mul_add, Finset.sum_add_distrib]
    _ ≤ garlingNorm x + garlingNorm y :=
        add_le_add (garlingSum_le_garlingNorm x k φ) (garlingSum_le_garlingNorm y k φ)

private lemma eq_zero_of_garlingNorm_eq_zero [NormedAddCommGroup 𝕜] {x : GarlingPre 𝕜}
    (hx : garlingNorm x = 0) : x = 0 := by
  ext n
  have hle : ‖x.toFinsupp n‖ ≤ 0 := hx ▸ norm_apply_le_garlingNorm x n
  have h0 : ‖x.toFinsupp n‖ = 0 := le_antisymm hle (norm_nonneg _)
  rw [toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact norm_eq_zero.mp h0

private lemma garlingNorm_smul [NormedField 𝕜] (c : 𝕜) (x : GarlingPre 𝕜) :
    garlingNorm (c • x) = ‖c‖ * garlingNorm x := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_mul]
    exact garlingNorm_zero
  · apply le_antisymm
    · unfold garlingNorm
      refine ciSup_le fun k ↦ ciSup_le fun φ ↦ ?_
      calc ∑ j : Fin k, garlingWeight j * ‖(c • x).toFinsupp (φ j)‖
          = ∑ j : Fin k, ‖c‖ * (garlingWeight j * ‖x.toFinsupp (φ j)‖) := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [toFinsupp_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
            ring
        _ = ‖c‖ * ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖ := by
            rw [← Finset.mul_sum]
        _ ≤ ‖c‖ * garlingNorm x :=
            mul_le_mul_of_nonneg_left (garlingSum_le_garlingNorm x k φ) (norm_nonneg c)
    · have hcinv : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_inv_mul_iff₀ hcinv]
      unfold garlingNorm
      refine ciSup_le fun k ↦ ciSup_le fun φ ↦ ?_
      have hterm :
          ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖ =
            ‖c‖⁻¹ * ∑ j : Fin k, garlingWeight j * ‖(c • x).toFinsupp (φ j)‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [toFinsupp_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
        rw [mul_left_comm ‖c‖⁻¹, ← mul_assoc ‖c‖⁻¹ ‖c‖, inv_mul_cancel₀ hcinv.ne', one_mul]
      rw [hterm]
      exact mul_le_mul_of_nonneg_left (garlingSum_le_garlingNorm (c • x) k φ)
        (inv_nonneg.mpr (norm_nonneg c))

theorem garlingNorm_core [NormedField 𝕜] : NormedSpace.Core 𝕜 (GarlingPre 𝕜) where
  norm_nonneg x := garlingNorm_nonneg x
  norm_smul c x := garlingNorm_smul c x
  norm_triangle x y := garlingNorm_add_le x y
  norm_eq_zero_iff _ := ⟨eq_zero_of_garlingNorm_eq_zero, fun hx ↦ hx ▸ garlingNorm_zero⟩

noncomputable instance [NormedField 𝕜] : NormedAddCommGroup (GarlingPre 𝕜) :=
  NormedAddCommGroup.ofCore garlingNorm_core

noncomputable instance [NormedField 𝕜] : NormedSpace 𝕜 (GarlingPre 𝕜) :=
  NormedSpace.ofCore garlingNorm_core

theorem norm_le_of_forall_norm_le [NormedField 𝕜] (x y : GarlingPre 𝕜)
    (hxy : ∀ n : ℕ, ‖x.toFinsupp n‖ ≤ ‖y.toFinsupp n‖) : ‖x‖ ≤ ‖y‖ := by
  rw [norm_eq_garlingNorm, norm_eq_garlingNorm]
  unfold garlingNorm
  refine ciSup_le fun k ↦ ciSup_le fun φ ↦ ?_
  calc ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖
      ≤ ∑ j : Fin k, garlingWeight j * ‖y.toFinsupp (φ j)‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hxy (φ j)) (garlingWeight_nonneg j)
    _ ≤ garlingNorm y := garlingSum_le_garlingNorm y k φ

theorem norm_single [NormedField 𝕜] (i : ℕ) (c : 𝕜) :
    ‖single i c‖ = ‖c‖ := by
  apply le_antisymm
  · rw [norm_eq_garlingNorm]
    unfold garlingNorm
    refine ciSup_le fun k ↦ ciSup_le fun φ ↦ ?_
    calc ∑ j : Fin k, garlingWeight j * ‖(single i c).toFinsupp (φ j)‖
        ≤ ∑ n ∈ (single i c).toFinsupp.support, ‖(single i c).toFinsupp n‖ :=
          garlingSum_le_sum_support (single i c) k φ
      _ ≤ ∑ n ∈ ({i} : Finset ℕ), ‖(single i c).toFinsupp n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by simpa [single] using Finsupp.support_single_subset)
            (fun _ _ _ ↦ norm_nonneg _)
      _ = ‖c‖ := by simp [single]
  · rw [norm_eq_garlingNorm]
    simpa [single] using norm_apply_le_garlingNorm (single i c) i

end Algebraic

section Operators

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Evaluation at coordinate `i` as a continuous linear functional of norm `≤ 1` on
`GarlingPre 𝕜`. -/
noncomputable def coordPre (i : ℕ) : GarlingPre 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.toFinsupp i
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    1
    fun x ↦ by
      rw [one_mul, norm_eq_garlingNorm]
      exact norm_apply_le_garlingNorm x i

@[simp]
theorem coordPre_apply (i : ℕ) (x : GarlingPre 𝕜) : coordPre i x = x.toFinsupp i := by
  simp [coordPre]
  rfl

/-- Finite coordinate projection onto `A : Finset ℕ` as a contractive linear map on
`GarlingPre 𝕜`. -/
noncomputable def projPre (A : Finset ℕ) : GarlingPre 𝕜 →L[𝕜] GarlingPre 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i ∈ A, (x.toFinsupp i) • single i 1
      map_add' := fun x y ↦ by
        simp only [toFinsupp_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [toFinsupp_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.smul_sum, smul_smul] }
    1
    fun x ↦ by
      rw [one_mul]
      apply norm_le_of_forall_norm_le
      intro n
      have hcoord : (∑ i ∈ A, x.toFinsupp i • single i (1 : 𝕜)).toFinsupp n =
          if n ∈ A then x.toFinsupp n else 0 := by
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, toFinsupp_add, Finsupp.add_apply, toFinsupp_smul,
            Finsupp.coe_smul, Pi.smul_apply, toFinsupp_single, Finsupp.single_apply, smul_eq_mul,
            ih]
          by_cases hna : n = a
          · subst hna
            simp [has]
          · simp [hna, eq_comm]
      change ‖(∑ i ∈ A, x.toFinsupp i • single i (1 : 𝕜)).toFinsupp n‖ ≤ ‖x.toFinsupp n‖
      rw [hcoord]
      split_ifs <;> simp

theorem projPre_apply (A : Finset ℕ) (x : GarlingPre 𝕜) :
    projPre A x = ∑ i ∈ A, (x.toFinsupp i) • single i 1 := by
  simp [projPre]
  rfl

theorem projPre_toFinsupp_apply (A : Finset ℕ) (x : GarlingPre 𝕜) (n : ℕ) :
    (projPre A x).toFinsupp n = if n ∈ A then x.toFinsupp n else 0 := by
  rw [projPre_apply]
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, toFinsupp_add, Finsupp.add_apply, toFinsupp_smul,
      Finsupp.coe_smul, Pi.smul_apply, toFinsupp_single, Finsupp.single_apply, smul_eq_mul, ih]
    by_cases hna : n = a
    · subst hna
      simp [has]
    · simp [hna, eq_comm]

theorem projPre_eq_self_of_support_subset {A : Finset ℕ} {x : GarlingPre 𝕜}
    (hAx : x.toFinsupp.support ⊆ A) : projPre A x = x := by
  ext n
  rw [projPre_toFinsupp_apply]
  split_ifs with hn
  · rfl
  · exact (Finsupp.notMem_support_iff.mp fun h ↦ hn (hAx h)).symm

/-- Pushing forward a finitely supported sequence along a strictly increasing map `φ : ℕ → ℕ`. -/
noncomputable def pushPre (φ : ℕ → ℕ) (x : GarlingPre 𝕜) : GarlingPre 𝕜 :=
  ⟨x.toFinsupp.mapDomain φ⟩

@[simp]
theorem toFinsupp_pushPre (φ : ℕ → ℕ) (x : GarlingPre 𝕜) :
    (pushPre φ x).toFinsupp = x.toFinsupp.mapDomain φ := by
  simp [pushPre]

theorem pushPre_single {φ : ℕ → ℕ} (i : ℕ) (c : 𝕜) :
    pushPre φ (single i c) = single (φ i) c := by
  ext n
  simp [pushPre, single]

theorem pushPre_add (φ : ℕ → ℕ) (x y : GarlingPre 𝕜) :
    pushPre φ (x + y) = pushPre φ x + pushPre φ y := by
  ext n
  simp [pushPre, Finsupp.mapDomain_add]

theorem pushPre_smul (φ : ℕ → ℕ) (c : 𝕜) (x : GarlingPre 𝕜) :
    pushPre φ (c • x) = c • pushPre φ x := by
  ext n
  simp [pushPre, Finsupp.mapDomain_smul]

theorem pushPre_sum {ι : Type*} (φ : ℕ → ℕ) (s : Finset ι) (f : ι → GarlingPre 𝕜) :
    pushPre φ (∑ i ∈ s, f i) = ∑ i ∈ s, pushPre φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    simp [pushPre]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, pushPre_add, ih, Finset.sum_insert hat]

theorem orderEmbedding_val_le {m k : ℕ} (e : Fin m ↪o Fin k) (s : Fin m) :
    (s : ℕ) ≤ (e s : ℕ) := by
  rcases s with ⟨s, hs⟩
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have hs' : s < m := Nat.lt_of_succ_lt hs
    have hlt : (e ⟨s, hs'⟩ : ℕ) < (e ⟨s + 1, hs⟩ : ℕ) :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s))
    have hprev : s ≤ (e ⟨s, hs'⟩ : ℕ) := ih hs'
    change s + 1 ≤ (e ⟨s + 1, hs⟩ : ℕ)
    omega

/-- Pushing forward along any strictly increasing map `φ : ℕ → ℕ` is an exact isometry on
`GarlingPre 𝕜`. -/
theorem norm_pushPre_eq {φ : ℕ → ℕ} (hφ : StrictMono φ) (x : GarlingPre 𝕜) :
    ‖pushPre φ x‖ = ‖x‖ := by
  classical
  rw [norm_eq_garlingNorm, norm_eq_garlingNorm]
  let φEmb : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono φ hφ
  apply le_antisymm
  · unfold garlingNorm
    refine ciSup_le fun k ↦ ciSup_le fun ψ ↦ ?_
    let B : Finset (Fin k) := Finset.univ.filter (fun j ↦ ψ j ∈ Set.range φ)
    let m : ℕ := B.card
    let e : Fin m ≃o B := B.orderIsoOfFin rfl
    let eEmb : Fin m ↪o Fin k := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
    have hrange : ∀ s : Fin m, ∃ n : ℕ, φ n = ψ (eEmb s) := by
      intro s
      have hs : (e s : Fin k) ∈ B := (e s).property
      exact (Finset.mem_filter.mp hs).2
    let invFn : Fin m → ℕ := fun s ↦ Classical.choose (hrange s)
    have hinvFn : ∀ s : Fin m, φ (invFn s) = ψ (eEmb s) := fun s ↦ Classical.choose_spec (hrange s)
    let invEmb : Fin m ↪o ℕ :=
      OrderEmbedding.ofStrictMono invFn fun s₁ s₂ hs ↦ by
        have hψ : ψ (eEmb s₁) < ψ (eEmb s₂) := ψ.strictMono (eEmb.strictMono hs)
        rw [← hinvFn s₁, ← hinvFn s₂] at hψ
        exact hφ.lt_iff_lt.mp hψ
    have hzero_outside :
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ψ j ∉ Set.range φ),
          garlingWeight j * ‖(pushPre φ x).toFinsupp (ψ j)‖ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hnot : ψ j ∉ Set.range φ := (Finset.mem_filter.mp hj).2
      have hval0 : (pushPre φ x).toFinsupp (ψ j) = 0 := by
        rw [toFinsupp_pushPre]
        exact Finsupp.mapDomain_of_notMem_range x.toFinsupp (ψ j) hnot
      rw [hval0, norm_zero, mul_zero]
    calc ∑ j : Fin k, garlingWeight j * ‖(pushPre φ x).toFinsupp (ψ j)‖
        = ∑ j ∈ B, garlingWeight j * ‖(pushPre φ x).toFinsupp (ψ j)‖ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin k ↦ ψ j ∈ Set.range φ)]
          rw [hzero_outside, add_zero]
      _ = ∑ j : B, garlingWeight j * ‖(pushPre φ x).toFinsupp (ψ j)‖ := by
          rw [← Finset.sum_coe_sort B]
      _ = ∑ s : Fin m, garlingWeight (eEmb s) * ‖(pushPre φ x).toFinsupp (ψ (eEmb s))‖ := by
          rw [← e.toEquiv.sum_comp]
          rfl
      _ = ∑ s : Fin m, garlingWeight (eEmb s) * ‖x.toFinsupp (invEmb s)‖ := by
          apply Finset.sum_congr rfl
          intro s _
          change garlingWeight (eEmb s) * ‖(pushPre φ x).toFinsupp (ψ (eEmb s))‖ =
            garlingWeight (eEmb s) * ‖x.toFinsupp (invFn s)‖
          rw [← hinvFn s, toFinsupp_pushPre]
          have hmap : (Finsupp.mapDomain φ x.toFinsupp) (φ (invFn s)) = x.toFinsupp (invFn s) := by
            rw [Finsupp.mapDomain_apply, Finsupp.sum]
            rw [Finset.sum_eq_single (invFn s)]
            · simp
            · intro a _ ha
              simp [hφ.injective.ne ha]
            · intro hnot
              simp [Finsupp.notMem_support_iff.mp hnot]
          rw [hmap]
      _ ≤ ∑ s : Fin m, garlingWeight s * ‖x.toFinsupp (invEmb s)‖ := by
          apply Finset.sum_le_sum
          intro s _
          exact mul_le_mul_of_nonneg_right
            (garlingWeight_antitone (orderEmbedding_val_le eEmb s)) (norm_nonneg _)
      _ ≤ garlingNorm x := garlingSum_le_garlingNorm x m invEmb
  · unfold garlingNorm
    refine ciSup_le fun k ↦ ciSup_le fun ψ ↦ ?_
    let ψ' : Fin k ↪o ℕ := ψ.trans φEmb
    calc ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (ψ j)‖
        = ∑ j : Fin k, garlingWeight j * ‖(pushPre φ x).toFinsupp (ψ' j)‖ := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [ψ', φEmb]
          rw [toFinsupp_pushPre]
          have hmap : (Finsupp.mapDomain φ x.toFinsupp) (φ (ψ j)) = x.toFinsupp (ψ j) := by
            rw [Finsupp.mapDomain_apply, Finsupp.sum]
            rw [Finset.sum_eq_single (ψ j)]
            · simp
            · intro a _ ha
              simp [hφ.injective.ne ha]
            · intro hnot
              simp [Finsupp.notMem_support_iff.mp hnot]
          rw [hmap]
      _ ≤ garlingNorm (pushPre φ x) := garlingSum_le_garlingNorm (pushPre φ x) k ψ'

end Operators

end GarlingPre

end GarlingPreSpace

section GarlingCompletion

open UniformSpace

/-- Garling's Banach space `g(w, 1)` as the completion of `GarlingPre 𝕜`. -/
abbrev GarlingSpace (𝕜 : Type u) [RCLike 𝕜] :=
  UniformSpace.Completion (GarlingPre 𝕜)

section BasisConstruction

variable (𝕜 : Type u) [RCLike 𝕜]

private noncomputable def garlingVec (i : ℕ) : GarlingSpace 𝕜 :=
  (GarlingPre.single i (1 : 𝕜) : GarlingSpace 𝕜)

private noncomputable def garlingCoord (i : ℕ) : StrongDual 𝕜 (GarlingSpace 𝕜) :=
  (GarlingPre.coordPre (𝕜 := 𝕜) i).fromCompletion

private noncomputable def garlingProjCompl (A : Finset ℕ) :
    GarlingSpace 𝕜 →L[𝕜] GarlingSpace 𝕜 :=
  (GarlingPre.projPre (𝕜 := 𝕜) A).completion

private lemma garlingProjCompl_apply_coe (A : Finset ℕ) (x : GarlingPre 𝕜) :
    garlingProjCompl 𝕜 A (x : GarlingSpace 𝕜) =
      ((GarlingPre.projPre (𝕜 := 𝕜) A x : GarlingPre 𝕜) : GarlingSpace 𝕜) :=
  ContinuousLinearMap.completion_apply_coe _ _

private lemma norm_garlingProjCompl_le (A : Finset ℕ) (x : GarlingSpace 𝕜) :
    ‖garlingProjCompl 𝕜 A x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le ((garlingProjCompl 𝕜 A).continuous.norm) continuous_norm
  | ih x =>
    rw [garlingProjCompl_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact (GarlingPre.projPre (𝕜 := 𝕜) A).le_opNorm x |>.trans
      (mul_le_of_le_one_left (norm_nonneg x)
        (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private lemma garlingProjCompl_eq_sum (A : Finset ℕ) (x : GarlingSpace 𝕜) :
    garlingProjCompl 𝕜 A x = ∑ i ∈ A, garlingCoord 𝕜 i x • garlingVec 𝕜 i := by
  induction x using Completion.induction_on with
  | hp =>
    refine isClosed_eq (garlingProjCompl 𝕜 A).continuous ?_
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact ((garlingCoord 𝕜 a).continuous.smul continuous_const).add ih
  | ih x =>
    rw [garlingProjCompl_apply_coe, GarlingPre.projPre_apply]
    change ((Completion.toComplL : GarlingPre 𝕜 →L[𝕜] GarlingSpace 𝕜)
      (∑ i ∈ A, x.toFinsupp i • GarlingPre.single i (1 : 𝕜)) : GarlingSpace 𝕜) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Completion.coe_toComplL, garlingCoord, garlingVec]

private lemma garling_expansion (x : GarlingSpace 𝕜) :
    HasSum (fun i ↦ garlingCoord 𝕜 i x • garlingVec 𝕜 i) x := by
  change Filter.Tendsto
    (fun A : Finset ℕ ↦ ∑ i ∈ A, garlingCoord 𝕜 i x • garlingVec 𝕜 i) Filter.atTop (nhds x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : DenseRange ((↑) : GarlingPre 𝕜 → GarlingSpace 𝕜) := Completion.denseRange_coe
  obtain ⟨x₀, hx₀⟩ := Metric.mem_closure_range_iff.mp (hdense x) (ε / 2) (half_pos hε)
  refine ⟨x₀.toFinsupp.support, fun A hA ↦ ?_⟩
  have hx₀_proj : garlingProjCompl 𝕜 A (x₀ : GarlingSpace 𝕜) = (x₀ : GarlingSpace 𝕜) := by
    rw [garlingProjCompl_apply_coe, GarlingPre.projPre_eq_self_of_support_subset hA]
  have hdiff :
      (∑ i ∈ A, garlingCoord 𝕜 i x • garlingVec 𝕜 i) - x =
        garlingProjCompl 𝕜 A (x - (x₀ : GarlingSpace 𝕜)) + ((x₀ : GarlingSpace 𝕜) - x) := by
    rw [← garlingProjCompl_eq_sum, map_sub, hx₀_proj]
    abel
  rw [dist_eq_norm, hdiff]
  have hdist : ‖x - (x₀ : GarlingSpace 𝕜)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hx₀
  calc ‖garlingProjCompl 𝕜 A (x - (x₀ : GarlingSpace 𝕜)) + ((x₀ : GarlingSpace 𝕜) - x)‖
      ≤ ‖garlingProjCompl 𝕜 A (x - (x₀ : GarlingSpace 𝕜))‖ + ‖(x₀ : GarlingSpace 𝕜) - x‖ :=
        norm_add_le _ _
    _ ≤ ‖x - (x₀ : GarlingSpace 𝕜)‖ + ‖x - (x₀ : GarlingSpace 𝕜)‖ := by
        rw [norm_sub_rev (x₀ : GarlingSpace 𝕜) x]
        gcongr
        exact norm_garlingProjCompl_le 𝕜 A _
    _ < ε / 2 + ε / 2 := add_lt_add hdist hdist
    _ = ε := add_halves ε

/-- The canonical unconditional Schauder basis of Garling's space `GarlingSpace 𝕜`. -/
noncomputable def garlingBasis : UnconditionalSchauderBasis ℕ 𝕜 (GarlingSpace 𝕜) where
  basis := garlingVec 𝕜
  coord := garlingCoord 𝕜
  ortho i j := by
    classical
    simp [garlingVec, garlingCoord, GarlingPre.single, Pi.single_apply,
      Finsupp.single_apply, eq_comm]
  expansion := garling_expansion 𝕜

@[simp]
theorem garlingBasis_apply (i : ℕ) :
    garlingBasis 𝕜 i = (GarlingPre.single i (1 : 𝕜) : GarlingSpace 𝕜) := by
  simp [garlingBasis, garlingVec]

@[simp]
theorem garlingBasis_coord_apply (i : ℕ) (x₀ : GarlingPre 𝕜) :
    (garlingBasis 𝕜).coord i (x₀ : GarlingSpace 𝕜) = x₀.toFinsupp i := by
  simp [garlingBasis, garlingCoord]

theorem norm_garlingBasis (i : ℕ) : ‖garlingBasis 𝕜 i‖ = 1 := by
  rw [garlingBasis_apply, Completion.norm_coe, GarlingPre.norm_single]
  simp

theorem norm_proj_garlingBasis_le (A : Finset ℕ) :
    ‖(garlingBasis 𝕜).proj A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, GeneralSchauderBasis.proj_apply]
  have hsum : ∑ i ∈ A, (garlingBasis 𝕜).coord i x • garlingBasis 𝕜 i =
      garlingProjCompl 𝕜 A x := by
    rw [garlingProjCompl_eq_sum]
    simp [garlingBasis]
  rw [hsum]
  exact norm_garlingProjCompl_le 𝕜 A x

theorem sum_smul_garlingBasis_comp_eq_coe (φ : ℕ → ℕ) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ∑ i ∈ A, a i • garlingBasis 𝕜 (φ i) =
      ((∑ i ∈ A, a i • GarlingPre.single (φ i) (1 : 𝕜) : GarlingPre 𝕜) : GarlingSpace 𝕜) := by
  change _ = ((Completion.toComplL : GarlingPre 𝕜 →L[𝕜] GarlingSpace 𝕜)
    (∑ i ∈ A, a i • GarlingPre.single (φ i) (1 : 𝕜)) : GarlingSpace 𝕜)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [garlingBasis_apply, Completion.coe_toComplL]

theorem sum_smul_garlingBasis_eq_coe (A : Finset ℕ) (a : ℕ → 𝕜) :
    ∑ i ∈ A, a i • garlingBasis 𝕜 i =
      ((∑ i ∈ A, a i • GarlingPre.single i (1 : 𝕜) : GarlingPre 𝕜) : GarlingSpace 𝕜) :=
  sum_smul_garlingBasis_comp_eq_coe 𝕜 id A a

theorem toFinsupp_sum_single (A : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ A, a i • GarlingPre.single i (1 : 𝕜)).toFinsupp n = if n ∈ A then a n else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, GarlingPre.toFinsupp_add, Finsupp.add_apply,
      GarlingPre.toFinsupp_smul, Finsupp.coe_smul, Pi.smul_apply, GarlingPre.toFinsupp_single,
      Finsupp.single_apply, smul_eq_mul, ih]
    by_cases hnj : n = j
    · subst hnj
      simp [hj]
    · simp [hnj, eq_comm]

theorem norm_sum_smul_garlingBasis_comp_eq (φ : ℕ → ℕ) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • garlingBasis 𝕜 (φ i)‖ =
      ‖∑ i ∈ A, a i • GarlingPre.single (φ i) (1 : 𝕜)‖ := by
  rw [sum_smul_garlingBasis_comp_eq_coe, Completion.norm_coe]

theorem norm_sum_smul_garlingBasis_eq (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • garlingBasis 𝕜 i‖ =
      ‖∑ i ∈ A, a i • GarlingPre.single i (1 : 𝕜)‖ :=
  norm_sum_smul_garlingBasis_comp_eq 𝕜 id A a

theorem garlingBasis_subseq_norm_eq {φ : ℕ → ℕ} (hφ : StrictMono φ) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • garlingBasis 𝕜 (φ i)‖ = ‖∑ i ∈ A, a i • garlingBasis 𝕜 i‖ := by
  rw [norm_sum_smul_garlingBasis_comp_eq, norm_sum_smul_garlingBasis_eq]
  have hpush :
      ∑ i ∈ A, a i • GarlingPre.single (φ i) (1 : 𝕜) =
        GarlingPre.pushPre φ (∑ i ∈ A, a i • GarlingPre.single i (1 : 𝕜)) := by
    rw [GarlingPre.pushPre_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [GarlingPre.pushPre_smul, GarlingPre.pushPre_single]
  rw [hpush, GarlingPre.norm_pushPre_eq hφ]

/-- `garlingBasis 𝕜` is `1`-subsymmetric (hence subsymmetric). -/
theorem garlingBasis_isSubsymmetric : (garlingBasis 𝕜).IsSubsymmetric := by
  rw [UnconditionalSchauderBasis.isSubsymmetric_def]
  refine ⟨1, le_rfl, fun φ hφ ↦ ?_⟩
  rw [UnconditionalSchauderBasis.isKEquivalentToSeq_def]
  refine ⟨le_rfl, fun A a ↦ ?_⟩
  have hnorm := garlingBasis_subseq_norm_eq 𝕜 hφ A a
  rw [one_div_one, one_mul]
  change ‖∑ i ∈ A, a i • garlingBasis 𝕜 (φ i)‖ ≤ ‖∑ i ∈ A, a i • garlingBasis 𝕜 i‖ ∧
    ‖∑ i ∈ A, a i • garlingBasis 𝕜 i‖ ≤ ‖∑ i ∈ A, a i • garlingBasis 𝕜 (φ i)‖
  rw [hnorm]
  exact ⟨le_rfl, le_rfl⟩

private lemma sum_harmonic_two_pow_ge (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.range (2 ^ (m + 1)) =
        Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ico] at hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpow2 : (2 ^ (m + 1) : ℕ) = 2 * 2 ^ m := by ring
    have htail : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hk.2
      calc (1 : ℝ) / 2 = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            push_cast [hpow2]
            have hpow_pos : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp
        _ = ∑ _ ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
              (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, hpow2, show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega,
              nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) :=
            Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma sum_garlingWeight_le_two_sqrt (p : ℕ) :
    ∑ s ∈ Finset.range p, garlingWeight s ≤ 2 * Real.sqrt (p : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    have hle : garlingWeight p ≤ 2 * (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) := by
      unfold garlingWeight
      have hs_pos : 0 < Real.sqrt ((p : ℝ) + 1) := by positivity
      have hs_ge : Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdiff :
          (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) *
              (Real.sqrt ((p : ℝ) + 1) + Real.sqrt (p : ℝ)) = 1 := by
        nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1),
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ))]
      rw [div_le_iff₀ hs_pos]
      calc (1 : ℝ) = (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) *
            (Real.sqrt ((p : ℝ) + 1) + Real.sqrt (p : ℝ)) := hdiff.symm
        _ ≤ (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) * (2 * Real.sqrt ((p : ℝ) + 1)) := by
            gcongr
            linarith
        _ = 2 * (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) + 1) := by ring
    push_cast
    linarith

private lemma sum_garlingWeight_conv_le (p : ℕ) :
    ∑ s ∈ Finset.range p, garlingWeight s * garlingWeight (p - 1 - s) ≤ 4 * Real.sqrt 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hp_pos : (0 : ℝ) < p := by positivity
    have hterm : ∀ s ∈ Finset.range p,
        garlingWeight s * garlingWeight (p - 1 - s) ≤
          Real.sqrt (2 / p) * (garlingWeight s + garlingWeight (p - 1 - s)) := by
      intro s hs
      have hsp : s < p := Finset.mem_range.mp hs
      have hsub_eq : ((p - 1 - s : ℕ) : ℝ) + 1 = (p : ℝ) - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      have hhalf : p ≤ 2 * (s + 1) ∨ p ≤ 2 * (p - s) := by omega
      rcases hhalf with hs1 | hs2
      · have hw : garlingWeight s ≤ Real.sqrt (2 / p) := by
          unfold garlingWeight
          rw [one_div, ← Real.sqrt_inv, Real.sqrt_le_sqrt_iff (by positivity)]
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hp_pos]
          have hle : (p : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast hs1
          linarith
        calc garlingWeight s * garlingWeight (p - 1 - s)
            ≤ Real.sqrt (2 / p) * garlingWeight (p - 1 - s) :=
              mul_le_mul_of_nonneg_right hw (garlingWeight_nonneg _)
          _ ≤ Real.sqrt (2 / p) * (garlingWeight s + garlingWeight (p - 1 - s)) := by
              gcongr
              linarith [garlingWeight_nonneg s]
      · have hw : garlingWeight (p - 1 - s) ≤ Real.sqrt (2 / p) := by
          unfold garlingWeight
          rw [hsub_eq, one_div, ← Real.sqrt_inv, Real.sqrt_le_sqrt_iff (by positivity)]
          have hps_pos : (0 : ℝ) < (p : ℝ) - s := by
            have : (s : ℝ) < p := by exact_mod_cast hsp
            linarith
          rw [inv_eq_one_div, div_le_div_iff₀ hps_pos hp_pos]
          have hcast : ((p - s : ℕ) : ℝ) = (p : ℝ) - s := by
            rw [Nat.cast_sub hsp.le]
          linarith [show (p : ℝ) ≤ 2 * ((p - s : ℕ) : ℝ) from by exact_mod_cast hs2]
        calc garlingWeight s * garlingWeight (p - 1 - s)
            ≤ garlingWeight s * Real.sqrt (2 / p) :=
              mul_le_mul_of_nonneg_left hw (garlingWeight_nonneg s)
          _ = Real.sqrt (2 / p) * garlingWeight s := mul_comm _ _
          _ ≤ Real.sqrt (2 / p) * (garlingWeight s + garlingWeight (p - 1 - s)) := by
              gcongr
              linarith [garlingWeight_nonneg (p - 1 - s)]
    have hreflect :
        ∑ s ∈ Finset.range p, garlingWeight (p - 1 - s) = ∑ s ∈ Finset.range p, garlingWeight s :=
      Finset.sum_range_reflect garlingWeight p
    calc ∑ s ∈ Finset.range p, garlingWeight s * garlingWeight (p - 1 - s)
        ≤ ∑ s ∈ Finset.range p,
            Real.sqrt (2 / p) * (garlingWeight s + garlingWeight (p - 1 - s)) :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt (2 / p) *
            ((∑ s ∈ Finset.range p, garlingWeight s) +
              (∑ s ∈ Finset.range p, garlingWeight (p - 1 - s))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * Real.sqrt (2 / p) * ∑ s ∈ Finset.range p, garlingWeight s := by
          rw [hreflect]
          ring
      _ ≤ 2 * Real.sqrt (2 / p) * (2 * Real.sqrt (p : ℝ)) := by
          gcongr
          exact sum_garlingWeight_le_two_sqrt p
      _ = 4 * (Real.sqrt (2 / p) * Real.sqrt (p : ℝ)) := by ring
      _ = 4 * Real.sqrt 2 := by
          rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hp_pos.ne']

private lemma strictMono_fin_add_le {p : ℕ} {f : Fin p → ℕ} (hf : StrictMono f)
    (s : Fin p) : f s + (p - 1 - (s : ℕ)) ≤ f ⟨p - 1, Nat.sub_lt (Fin.pos s) Nat.one_pos⟩ := by
  have hdiff : ∀ (d : ℕ) (hs : (s : ℕ) + d < p),
      f s + d ≤ f ⟨(s : ℕ) + d, hs⟩ := by
    intro d
    induction d with
    | zero => intro hs; simp
    | succ d ih =>
      intro hs
      have hs' : (s : ℕ) + d < p := by omega
      have hlt : f ⟨(s : ℕ) + d, hs'⟩ < f ⟨(s : ℕ) + (d + 1), hs⟩ :=
        hf (Fin.mk_lt_mk.mpr (by omega))
      have := ih hs'
      omega
  have hlen : (s : ℕ) + (p - 1 - (s : ℕ)) = p - 1 := by omega
  have hs_lt : (s : ℕ) + (p - 1 - (s : ℕ)) < p := by omega
  have hres := hdiff (p - 1 - (s : ℕ)) hs_lt
  simpa [hlen] using hres

/-- Lower bound `(m : ℝ) / 2` for the decreasing Garling vector
`∑ k < 2 ^ m, garlingWeight k • garlingBasis 𝕜 k`. -/
theorem norm_decreasing_garling_ge (m : ℕ) :
    (m : ℝ) / 2 ≤
      ‖∑ k ∈ Finset.range (2 ^ m), ((garlingWeight k : ℝ) : 𝕜) • garlingBasis 𝕜 k‖ := by
  rw [norm_sum_smul_garlingBasis_eq, GarlingPre.norm_eq_garlingNorm]
  let φ : Fin (2 ^ m) ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  have hle := GarlingPre.garlingSum_le_garlingNorm
    (∑ k ∈ Finset.range (2 ^ m), ((garlingWeight k : ℝ) : 𝕜) • GarlingPre.single k (1 : 𝕜))
    (2 ^ m) φ
  have hsum_eq :
      ∑ j : Fin (2 ^ m), garlingWeight j *
          ‖(∑ k ∈ Finset.range (2 ^ m),
            ((garlingWeight k : ℝ) : 𝕜) • GarlingPre.single k (1 : 𝕜)).toFinsupp (φ j)‖ =
        ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / ((k : ℝ) + 1) := by
    have hterm : ∀ j : Fin (2 ^ m),
        garlingWeight j *
            ‖(∑ k ∈ Finset.range (2 ^ m),
              ((garlingWeight k : ℝ) : 𝕜) • GarlingPre.single k (1 : 𝕜)).toFinsupp (φ j)‖ =
          (1 : ℝ) / (((j : ℕ) : ℝ) + 1) := by
      intro j
      have hmem : (φ j : ℕ) ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr j.isLt
      rw [toFinsupp_sum_single, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      have hφj : φ j = (j : ℕ) := rfl
      rw [hφj, RCLike.norm_ofReal, abs_of_nonneg (garlingWeight_nonneg _)]
      change garlingWeight j * garlingWeight j = _
      unfold garlingWeight
      have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      rw [one_div_mul_one_div, Real.mul_self_sqrt hpos]
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) (2 ^ m)
  rw [hsum_eq] at hle
  exact le_trans (sum_harmonic_two_pow_ge m) hle

/-- Uniform upper bound `4 * Real.sqrt 2` for the reversed-weight Garling vector
`∑ r < 2 ^ m, garlingWeight (2 ^ m - 1 - r) • garlingBasis 𝕜 r`. -/
theorem norm_reversed_garling_le (m : ℕ) :
    ‖∑ r ∈ Finset.range (2 ^ m),
        ((garlingWeight (2 ^ m - 1 - r) : ℝ) : 𝕜) • garlingBasis 𝕜 r‖ ≤ 4 * Real.sqrt 2 := by
  classical
  rw [norm_sum_smul_garlingBasis_eq, GarlingPre.norm_eq_garlingNorm]
  unfold GarlingPre.garlingNorm
  refine ciSup_le fun k ↦ ciSup_le fun φ ↦ ?_
  let coeff : ℕ → 𝕜 := fun r ↦ ((garlingWeight (2 ^ m - 1 - r) : ℝ) : 𝕜)
  let x : GarlingPre 𝕜 := ∑ r ∈ Finset.range (2 ^ m), coeff r • GarlingPre.single r (1 : 𝕜)
  let B : Finset (Fin k) := Finset.univ.filter (fun j ↦ φ j < 2 ^ m)
  let p : ℕ := B.card
  let e : Fin p ≃o B := B.orderIsoOfFin rfl
  let eEmb : Fin p ↪o Fin k := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hzero_outside :
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ φ j < 2 ^ m),
        garlingWeight j * ‖x.toFinsupp (φ j)‖ = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hnot : ¬ φ j < 2 ^ m := (Finset.mem_filter.mp hj).2
    have hx0 : x.toFinsupp (φ j) = 0 := by
      dsimp [x]
      rw [toFinsupp_sum_single]
      simp [Finset.mem_range, hnot]
    rw [hx0, norm_zero, mul_zero]
  have hf_strict : StrictMono (fun s : Fin p ↦ φ (eEmb s)) := fun s₁ s₂ hs ↦
    φ.strictMono (eEmb.strictMono hs)
  have hf_lt : ∀ s : Fin p, φ (eEmb s) < 2 ^ m := fun s ↦
    (Finset.mem_filter.mp (e s).property).2
  have hsub_le : ∀ s : Fin p, p - 1 - (s : ℕ) ≤ 2 ^ m - 1 - φ (eEmb s) := by
    intro s
    have hlast := strictMono_fin_add_le hf_strict s
    have hlast_lt := hf_lt ⟨p - 1, Nat.sub_lt (Fin.pos s) Nat.one_pos⟩
    omega
  calc ∑ j : Fin k, garlingWeight j * ‖x.toFinsupp (φ j)‖
      = ∑ j ∈ B, garlingWeight j * ‖x.toFinsupp (φ j)‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ φ j < 2 ^ m),
          hzero_outside, add_zero]
    _ = ∑ j : B, garlingWeight j * ‖x.toFinsupp (φ j)‖ := (Finset.sum_coe_sort B _).symm
    _ = ∑ s : Fin p, garlingWeight (eEmb s) * ‖x.toFinsupp (φ (eEmb s))‖ := by
        rw [← e.toEquiv.sum_comp]
        rfl
    _ = ∑ s : Fin p, garlingWeight (eEmb s) * garlingWeight (2 ^ m - 1 - φ (eEmb s)) := by
        apply Finset.sum_congr rfl
        intro s _
        dsimp [x]
        have hmem : φ (eEmb s) ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (hf_lt s)
        rw [toFinsupp_sum_single, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
        dsimp [coeff]
        rw [RCLike.norm_ofReal, abs_of_nonneg (garlingWeight_nonneg _)]
    _ ≤ ∑ s : Fin p, garlingWeight s * garlingWeight (p - 1 - (s : ℕ)) := by
        apply Finset.sum_le_sum
        intro s _
        exact mul_le_mul
          (garlingWeight_antitone (GarlingPre.orderEmbedding_val_le eEmb s))
          (garlingWeight_antitone (hsub_le s))
          (garlingWeight_nonneg _)
          (garlingWeight_nonneg _)
    _ = ∑ s ∈ Finset.range p, garlingWeight s * garlingWeight (p - 1 - s) :=
        Fin.sum_univ_eq_sum_range (fun s ↦ garlingWeight s * garlingWeight (p - 1 - s)) p
    _ ≤ 4 * Real.sqrt 2 := sum_garlingWeight_conv_le p

end BasisConstruction

end GarlingCompletion

end
end Papers.arxiv_2202_07057
