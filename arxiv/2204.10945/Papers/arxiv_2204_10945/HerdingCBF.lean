module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaskaran Grover, Nishant Mohanty, Wenhao
   Luo, Changliu Liu, Katia Sycara, "Noncooperative Herding With Control Barrier Functions:
   Theory and Experiments", arXiv:2204.10945 (v1), https://arxiv.org/abs/2204.10945. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_10945.Dynamics
import PaperLib.Analysis.ODE.ControlBarrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Relative-Degree-2 Exponential Control Barrier Functions for Noncooperative Herding

Formalization of the control barrier function (CBF) controller synthesis, second-order time
derivatives, exponential CBF invariance guarantees, minimum-norm quadratic program (QP), and
multi-zone compositionality from Section IV of Grover, Mohanty, Luo, Liu, and Sycara,
*Noncooperative Herding With Control Barrier Functions: Theory and Experiments*
(`arXiv:2204.10945v1`).

## Main declarations

* `Papers.arxiv_2204_10945.DogVelSpace`: Hilbert space `PiLp 2 (fun _ : Fin m ↦ Vec2)` of
  collective dog velocities $\boldsymbol{u}_D^{all} \in \mathbb{R}^{2m}$.
* `Papers.arxiv_2204_10945.zoneBarrierDot`, `auxZoneBarrier`, and `zoneBarrierDDot`: first
  time derivative $\dot{h}_i$, auxiliary barrier $v_i = \dot{h}_i + p_1 h_i$, and second time
  derivative $\ddot{h}_i$.
* `Papers.arxiv_2204_10945.secondOrderCBF_protectedZone_invariant` and
  `secondOrderCBF_zoneBarrier_nonneg`: forward invariance of the safe exterior $\mathcal{P}^c$ and
  non-negativity $h_i(t) \ge 0$ under the second-order CBF inequality
  $\ddot{h}_i + (p_1 + p_2)\dot{h}_i + p_1 p_2 h_i \ge 0$ and initial pole conditions.
* `Papers.arxiv_2204_10945.herdingConstraintLHS`, `herdingConstraintRHS`, and
  `herdingFeasibleSet`: affine velocity constraints $A_i^H \boldsymbol{u}_D^{all} \le b_i^H$.
* `Papers.arxiv_2204_10945.existsUnique_minNorm_herdingControl`: existence and uniqueness of
  the minimum-norm QP velocity controller whenever `herdingFeasibleSet` is nonempty.
* `Papers.arxiv_2204_10945.multiZoneHerdingFeasibleSet`,
  `isClosed_multiZoneHerdingFeasibleSet`, `convex_multiZoneHerdingFeasibleSet`,
  `existsUnique_minNorm_multiZoneHerdingControl`, and `multiZone_herding_invariant`: composed
  multi-zone feasible velocity set, unique minimum-norm QP controller, and simultaneous forward
  invariance of multiple protected zones.
* `Papers.arxiv_2204_10945.secondOrderCBF_and_multiZone_nonvacuity`: unconditional non-degenerate
  joint-hypothesis witness for the second-order CBF and multi-zone herding QP.
* `Papers.arxiv_2204_10945.paper_eq_hdd_index_typo_counterexample`: explicit two-sheep,
  one-dog counterexample refuting the printed index $\boldsymbol{f}_i$ in Eq. (14).

## Source correspondence

* `root.tex`, Section IV,
  Eqs. (6)–(17) (`root.tex:180-272`).

## Formalization Notes

In `root.tex:230-231` (Eq. (14)), the inner summation writes $\mathbb{J}_{ji}^S
\boldsymbol{f}_i$ instead of $\mathbb{J}_{ji}^S \boldsymbol{f}_j$; Eq. (15)
(`root.tex:249`) uses the exact chain-rule term $\sum_{j=1}^n \mathbb{J}_{ji}^S \boldsymbol{f}_j$,
which is formalized in `zoneBarrierDDot` and separated from the printed formula by
`paper_eq_hdd_index_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2204_10945

open Filter Set Topology
open scoped RealInnerProductSpace

/-- Hilbert space $\mathbb{R}^{2m}$ of collective dog velocities
$\boldsymbol{u}_D^{all} = (\boldsymbol{u}_{D_1}, \dots, \boldsymbol{u}_{D_m})$. -/
abbrev DogVelSpace (m : ℕ) := PiLp 2 (fun _ : Fin m ↦ Vec2)

/-- First time derivative $\dot{h}_i(\boldsymbol{x}_S, \boldsymbol{x}_D) =
2(\boldsymbol{x}_{S_i} - \boldsymbol{x}_p)^T \boldsymbol{f}_i(\boldsymbol{x}_S,
\boldsymbol{x}_D)$ of the protected-zone safety index. -/
noncomputable def zoneBarrierDot {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) : ℝ :=
  2 * ⟪xS i - xP, sheepField kS kG kD rS xG i xS xD⟫

theorem zoneBarrierDot_def {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    zoneBarrierDot kS kG kD rS xG xP i xS xD =
      2 * ⟪xS i - xP, sheepField kS kG kD rS xG i xS xD⟫ := by rfl

/-- Along any forward trajectory solving $\dot{\boldsymbol{x}}_{S_i} = \boldsymbol{f}_i$,
the safety index $h_i(\boldsymbol{x}_{S_i}(t))$ has right derivative `zoneBarrierDot`. -/
theorem hasDerivWithinAt_zoneBarrier_comp {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (rP : ℝ)
    (i : Fin n) {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2}
    (hxS : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s i)
      (sheepField kS kG kD rS xG i (xS t) (xD t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ zoneBarrier xP rP (xS s i))
      (zoneBarrierDot kS kG kD rS xG xP i (xS t) (xD t)) (Ici 0) t := by
  have hd := (hasFDerivAt_zoneBarrier xP rP (xS t i)).comp_hasDerivWithinAt t (hxS t ht)
  refine hd.congr_deriv ?_
  change 2 • ⟪xS t i - xP, sheepField kS kG kD rS xG i (xS t) (xD t)⟫ = _
  rw [zoneBarrierDot_def, nsmul_eq_mul]
  norm_num

/-- Auxiliary relative-degree-2 control barrier function
$v_i(\boldsymbol{x}_S, \boldsymbol{x}_D) = \dot{h}_i + p_1 h_i$. -/
noncomputable def auxZoneBarrier {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (rP p₁ : ℝ)
    (i : Fin n) (xS : Fin n → Vec2) (xD : Fin m → Vec2) : ℝ :=
  zoneBarrierDot kS kG kD rS xG xP i xS xD + p₁ * zoneBarrier xP rP (xS i)

theorem auxZoneBarrier_def {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (rP p₁ : ℝ)
    (i : Fin n) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    auxZoneBarrier kS kG kD rS xG xP rP p₁ i xS xD =
      zoneBarrierDot kS kG kD rS xG xP i xS xD + p₁ * zoneBarrier xP rP (xS i) := by rfl

/-- Initial pole condition on $p_1$ (Eq. (8), `root.tex:198`): for $h_i(0) > 0$,
$p_1 > -\dot{h}_i(0) / h_i(0)$ holds iff $v_i(0) > 0$. -/
theorem pole1_cond_iff {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (rP p₁ : ℝ) (i : Fin n)
    (xS₀ : Fin n → Vec2) (xD₀ : Fin m → Vec2) (hh₀ : 0 < zoneBarrier xP rP (xS₀ i)) :
    -zoneBarrierDot kS kG kD rS xG xP i xS₀ xD₀ / zoneBarrier xP rP (xS₀ i) < p₁ ↔
      0 < auxZoneBarrier kS kG kD rS xG xP rP p₁ i xS₀ xD₀ := by
  rw [auxZoneBarrier_def, div_lt_iff₀ hh₀]
  constructor <;> intro h <;> linarith

/-- Second time derivative $\ddot{h}_i(\boldsymbol{x}_S, \boldsymbol{x}_D, \boldsymbol{u}_D) =
2\|\boldsymbol{f}_i\|^2 + 2(\boldsymbol{x}_{S_i} - \boldsymbol{x}_p)^T \left(\sum_{j=1}^n
\mathbb{J}_{ji}^S \boldsymbol{f}_j + \sum_{k=1}^m \mathbb{J}_{ki}^D \boldsymbol{u}_{D_k}
\right)$ along the closed-loop dynamics. -/
noncomputable def zoneBarrierDDot {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) : ℝ :=
  let fi := sheepField kS kG kD rS xG i xS xD
  2 * ‖fi‖ ^ 2 +
    2 * ⟪xS i - xP,
      (∑ j : Fin n, (jacobianSheep kS kG kD rS j i xS xD).toEuclideanLin
        (sheepField kS kG kD rS xG j xS xD)) +
      (∑ k : Fin m, (jacobianDog kD (xS i) (xD k)).toEuclideanLin (uD k))⟫

theorem zoneBarrierDDot_def {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    zoneBarrierDDot kS kG kD rS xG xP i xS xD uD =
      2 * ‖sheepField kS kG kD rS xG i xS xD‖ ^ 2 +
        2 * ⟪xS i - xP,
          (∑ j : Fin n, (jacobianSheep kS kG kD rS j i xS xD).toEuclideanLin
            (sheepField kS kG kD rS xG j xS xD)) +
          (∑ k : Fin m, (jacobianDog kD (xS i) (xD k)).toEuclideanLin (uD k))⟫ := by rfl

/-- Initial pole condition on $p_2$ (Eq. (11), `root.tex:213`): for $v_i(0) > 0$,
$p_2 > -(\ddot{h}_i(0) + p_1 \dot{h}_i(0)) / v_i(0)$ holds iff
$\ddot{h}_i(0) + (p_1 + p_2)\dot{h}_i(0) + p_1 p_2 h_i(0) > 0$. -/
theorem pole2_cond_iff {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2) (rP p₁ p₂ : ℝ) (i : Fin n)
    (xS₀ : Fin n → Vec2) (xD₀ : Fin m → Vec2) (uD₀ : DogVelSpace m)
    (hv₀ : 0 < auxZoneBarrier kS kG kD rS xG xP rP p₁ i xS₀ xD₀) :
    -(zoneBarrierDDot kS kG kD rS xG xP i xS₀ xD₀ uD₀ +
        p₁ * zoneBarrierDot kS kG kD rS xG xP i xS₀ xD₀) /
        auxZoneBarrier kS kG kD rS xG xP rP p₁ i xS₀ xD₀ < p₂ ↔
      0 < zoneBarrierDDot kS kG kD rS xG xP i xS₀ xD₀ uD₀ +
        (p₁ + p₂) * zoneBarrierDot kS kG kD rS xG xP i xS₀ xD₀ +
        (p₁ * p₂) * zoneBarrier xP rP (xS₀ i) := by
  rw [auxZoneBarrier_def] at hv₀ ⊢
  rw [div_lt_iff₀ hv₀]
  constructor <;> intro h <;> linarith

private lemma hasDerivWithinAt_finset_sum_vec2 {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Vec2} {d : ι → Vec2} {D : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (d i) D t) :
    HasDerivWithinAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, d i) D t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasDerivWithinAt_const t D (0 : Vec2)
  | insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    · ext x
      simp only [Finset.sum_insert ha, Pi.add_apply]
    · simp only [Finset.sum_insert ha]

private lemma hasDerivWithinAt_sheepField_comp {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (i : Fin n) {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2} {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hSS : ∀ l : Fin n, l ≠ i → xS t l ≠ xS t i)
    (hSD : ∀ k : Fin m, xS t i ≠ xD t k) :
    HasDerivWithinAt (fun s ↦ sheepField kS kG kD rS xG i (xS s) (xD s))
      ((∑ j : Fin n, (jacobianSheep kS kG kD rS j i (xS t) (xD t)).toEuclideanLin
        (sheepField kS kG kD rS xG j (xS t) (xD t))) +
       (∑ k : Fin m, (jacobianDog kD (xS t i) (xD t k)).toEuclideanLin (uD t k)))
      (Ici 0) t := by
  have heq : (fun s ↦ sheepField kS kG kD rS xG i (xS s) (xD s)) =
      fun s ↦ (∑ l ∈ Finset.univ.erase i, cohesionForce kS rS (xS s i) (xS s l)) +
        kG • (xG - xS s i) + ∑ k : Fin m, repulsionForce kD (xS s i) (xD s k) := by
    ext s
    simp only [sheepField_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), cohesionForce_self, zero_add]
  rw [heq]
  have hcoh : ∀ l ∈ Finset.univ.erase i,
      HasDerivWithinAt (fun s ↦ cohesionForce kS rS (xS s i) (xS s l))
        ((kS • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (kS * rS ^ 3) • invCubeJacobianMatrix (xS t l - xS t i)).toEuclideanLin
            (sheepField kS kG kD rS xG l (xS t) (xD t)) +
         ((-kS) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (kS * rS ^ 3) • invCubeJacobianMatrix (xS t l - xS t i)).toEuclideanLin
            (sheepField kS kG kD rS xG i (xS t) (xD t)))
        (Ici 0) t := by
    intro l hl
    have hli : l ≠ i := Finset.ne_of_mem_erase hl
    have hne : xS t l - xS t i ≠ 0 := sub_ne_zero.mpr (hSS l hli)
    have hdiff : HasDerivWithinAt (fun s ↦ xS s l - xS s i)
        (sheepField kS kG kD rS xG l (xS t) (xD t) -
          sheepField kS kG kD rS xG i (xS t) (xD t)) (Ici 0) t :=
      (hxS l t ht).sub (hxS i t ht)
    have hlin : HasDerivWithinAt (fun s ↦ kS • (xS s l - xS s i))
        (kS • (sheepField kS kG kD rS xG l (xS t) (xD t) -
          sheepField kS kG kD rS xG i (xS t) (xD t))) (Ici 0) t :=
      hdiff.const_smul kS
    have hinv := (hasFDerivAt_invCubeForce (kS * rS ^ 3) hne).comp_hasDerivWithinAt t hdiff
    have hsub := hlin.sub hinv
    have hfun : (fun s ↦ cohesionForce kS rS (xS s i) (xS s l)) =
        fun s ↦ kS • (xS s l - xS s i) -
          ((kS * rS ^ 3) / ‖xS s l - xS s i‖ ^ 3) • (xS s l - xS s i) := by
      ext s
      simp only [cohesionForce_def, mul_sub, mul_one, sub_smul, mul_div_assoc]
    rw [hfun]
    refine hsub.congr_deriv ?_
    have hone : ∀ v : Vec2, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by
      intro v
      ext j
      change (∑ b : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j b * v.ofLp b) = v.ofLp j
      simp only [Fin.sum_univ_two]
      fin_cases j
      · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * v.ofLp 0 +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * v.ofLp 1 = v.ofLp 0
        simp
      · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * v.ofLp 0 +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * v.ofLp 1 = v.ofLp 1
        simp
    simp only [map_sub, map_add, map_smul, FunLike.coe_smul,
      LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Pi.smul_apply, hone]
    module
  have hgoal : HasDerivWithinAt (fun s ↦ kG • (xG - xS s i))
      (((-kG) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
        (sheepField kS kG kD rS xG i (xS t) (xD t))) (Ici 0) t := by
    have hd := ((hxS i t ht).const_sub xG).const_smul kG
    refine hd.congr_deriv ?_
    simp [map_smul, neg_smul]
  have hrep : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      HasDerivWithinAt (fun s ↦ repulsionForce kD (xS s i) (xD s k))
        ((kD • invCubeJacobianMatrix (xS t i - xD t k)).toEuclideanLin
          (sheepField kS kG kD rS xG i (xS t) (xD t)) +
         (jacobianDog kD (xS t i) (xD t k)).toEuclideanLin (uD t k))
        (Ici 0) t := by
    intro k _
    have hne : xS t i - xD t k ≠ 0 := sub_ne_zero.mpr (hSD k)
    have hdiff : HasDerivWithinAt (fun s ↦ xS s i - xD s k)
        (sheepField kS kG kD rS xG i (xS t) (xD t) - uD t k) (Ici 0) t :=
      (hxS i t ht).sub (hxD k t ht)
    have hd := (hasFDerivAt_invCubeForce kD hne).comp_hasDerivWithinAt t hdiff
    have hfun : (fun s ↦ repulsionForce kD (xS s i) (xD s k)) =
        (fun y ↦ (kD / ‖y‖ ^ 3) • y) ∘ fun s ↦ xS s i - xD s k := by
      ext s
      simp only [Function.comp_apply, repulsionForce_def]
    rw [hfun]
    refine hd.congr_deriv ?_
    simp only [jacobianDog_def, FunLike.coe_smul, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, LinearMap.neg_apply, Pi.smul_apply, map_smul, neg_smul,
      sub_eq_add_neg, map_add, map_neg]
  have htot := ((hasDerivWithinAt_finset_sum_vec2 (Finset.univ.erase i) hcoh).add hgoal).add
    (hasDerivWithinAt_finset_sum_vec2 Finset.univ hrep)
  refine htot.congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have herase_jac :
      (∑ j : Fin n, (jacobianSheep kS kG kD rS j i (xS t) (xD t)).toEuclideanLin
        (sheepField kS kG kD rS xG j (xS t) (xD t))) =
      ((-kG) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
        (sheepField kS kG kD rS xG i (xS t) (xD t)) +
      (∑ l ∈ Finset.univ.erase i,
        ((-kS) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (kS * rS ^ 3) • invCubeJacobianMatrix (xS t l - xS t i)).toEuclideanLin
            (sheepField kS kG kD rS xG i (xS t) (xD t))) +
      (∑ k : Fin m, (kD • invCubeJacobianMatrix (xS t i - xD t k)).toEuclideanLin
        (sheepField kS kG kD rS xG i (xS t) (xD t))) +
      (∑ l ∈ Finset.univ.erase i,
        (kS • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (kS * rS ^ 3) • invCubeJacobianMatrix (xS t l - xS t i)).toEuclideanLin
            (sheepField kS kG kD rS xG l (xS t) (xD t))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), jacobianSheep_self]
    have hsum_inner :
        (∑ l : Fin n, if l = i then (0 : Matrix (Fin 2) (Fin 2) ℝ) else
          (-kS) • 1 + (kS * rS ^ 3) • invCubeJacobianMatrix (xS t l - xS t i)) =
          ∑ l ∈ Finset.univ.erase i,
            ((-kS) • 1 + (kS * rS ^ 3) • invCubeJacobianMatrix (xS t l - xS t i)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true, zero_add]
      exact Finset.sum_congr rfl fun l hl ↦ by simp only [Finset.ne_of_mem_erase hl, ite_false]
    rw [hsum_inner, LinearEquiv.map_add, LinearEquiv.map_add, map_sum, map_sum]
    simp only [LinearMap.add_apply, LinearMap.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [jacobianSheep_of_ne kS kG kD rS (Finset.ne_of_mem_erase hl)]
  rw [herase_jac]
  abel_nf
  have hcomm2 : ∀ x : Fin n, invCubeJacobianMatrix (xS t x + -1 • xS t i) =
      invCubeJacobianMatrix (-1 • xS t i + xS t x) := fun x ↦ by
    congr 1
    exact add_comm _ _
  simp only [hcomm2]
  abel_nf

/-- Along any non-colliding trajectory solving $\dot{\boldsymbol{x}}_S = \boldsymbol{f}$ and
$\dot{\boldsymbol{x}}_D = \boldsymbol{u}_D$, the first time derivative $\dot{h}_i$ has
right derivative `zoneBarrierDDot`. -/
theorem hasDerivWithinAt_zoneBarrierDot_comp {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (i : Fin n) {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2} {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hSS : ∀ l : Fin n, l ≠ i → xS t l ≠ xS t i)
    (hSD : ∀ k : Fin m, xS t i ≠ xD t k) :
    HasDerivWithinAt (fun s ↦ zoneBarrierDot kS kG kD rS xG xP i (xS s) (xD s))
      (zoneBarrierDDot kS kG kD rS xG xP i (xS t) (xD t) (uD t)) (Ici 0) t := by
  have h1 : HasDerivWithinAt (fun s ↦ xS s i - xP)
      (sheepField kS kG kD rS xG i (xS t) (xD t)) (Ici 0) t :=
    (hxS i t ht).sub_const xP
  have h2 := hasDerivWithinAt_sheepField_comp kS kG kD rS xG i hxS hxD ht hSS hSD
  have hinner := (h1.inner ℝ h2).const_mul 2
  refine hinner.congr_deriv ?_
  rw [zoneBarrierDDot_def, real_inner_self_eq_norm_sq, mul_add]
  ring

/-- Along any non-colliding trajectory solving the closed-loop dynamics, the auxiliary barrier
$v_i = \dot{h}_i + p_1 h_i$ has right derivative $\ddot{h}_i + p_1 \dot{h}_i$. -/
theorem hasDerivWithinAt_auxZoneBarrier_comp {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP p₁ : ℝ) (i : Fin n) {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2}
    {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hSS : ∀ l : Fin n, l ≠ i → xS t l ≠ xS t i)
    (hSD : ∀ k : Fin m, xS t i ≠ xD t k) :
    HasDerivWithinAt (fun s ↦ auxZoneBarrier kS kG kD rS xG xP rP p₁ i (xS s) (xD s))
      (zoneBarrierDDot kS kG kD rS xG xP i (xS t) (xD t) (uD t) +
        p₁ * zoneBarrierDot kS kG kD rS xG xP i (xS t) (xD t)) (Ici 0) t :=
  (hasDerivWithinAt_zoneBarrierDot_comp kS kG kD rS xG xP i hxS hxD ht hSS hSD).add
    ((hasDerivWithinAt_zoneBarrier_comp kS kG kD rS xG xP rP i (hxS i) ht).const_mul p₁)

/-- **Second-order exponential CBF comparison bound**: if $\ddot{h}_i + (p_1 + p_2)\dot{h}_i +
p_1 p_2 h_i \ge 0$ along a non-colliding trajectory on $[0, \infty)$ and $v_i(0) \ge 0$, then
$v_i(t) \ge v_i(0) e^{-p_2 t} \ge 0$ and $h_i(t) \ge h_i(0) e^{-p_1 t}$ for all $t \ge 0$. -/
theorem secondOrderCBF_exp_lower_bound {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP p₁ p₂ : ℝ) (i : Fin n) {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2}
    {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    (hSS : ∀ t ∈ Ici (0 : ℝ), ∀ l : Fin n, l ≠ i → xS t l ≠ xS t i)
    (hSD : ∀ t ∈ Ici (0 : ℝ), ∀ k : Fin m, xS t i ≠ xD t k)
    (hcbf : ∀ t ∈ Ici (0 : ℝ), 0 ≤ zoneBarrierDDot kS kG kD rS xG xP i (xS t) (xD t) (uD t) +
      (p₁ + p₂) * zoneBarrierDot kS kG kD rS xG xP i (xS t) (xD t) +
      (p₁ * p₂) * zoneBarrier xP rP (xS t i))
    (hv₀ : 0 ≤ auxZoneBarrier kS kG kD rS xG xP rP p₁ i (xS 0) (xD 0))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ auxZoneBarrier kS kG kD rS xG xP rP p₁ i (xS t) (xD t) ∧
      zoneBarrier xP rP (xS 0 i) * Real.exp (-p₁ * t) ≤ zoneBarrier xP rP (xS t i) := by
  let v : ℝ → ℝ := fun s ↦ auxZoneBarrier kS kG kD rS xG xP rP p₁ i (xS s) (xD s)
  let h : ℝ → ℝ := fun s ↦ zoneBarrier xP rP (xS s i)
  have hv_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v
      (zoneBarrierDDot kS kG kD rS xG xP i (xS s) (xD s) (uD s) +
        p₁ * zoneBarrierDot kS kG kD rS xG xP i (xS s) (xD s)) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_auxZoneBarrier_comp kS kG kD rS xG xP rP p₁ i hxS hxD hs (hSS s hs) (hSD s hs)
  have hv_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ v s := by
    intro s hs
    have hnegvs := ODE.barrier_le_mul_exp_of_hasDerivWithinAt (g := fun u ↦ -v u)
      (g' := fun u ↦ -(zoneBarrierDDot kS kG kD rS xG xP i (xS u) (xD u) (uD u) +
        p₁ * zoneBarrierDot kS kG kD rS xG xP i (xS u) (xD u))) (α := p₂)
      (fun u hu ↦ (hv_deriv u hu).neg.continuousWithinAt)
      (fun u hu ↦ ((hv_deriv u hu).neg).mono (Ici_subset_Ici.mpr hu))
      (fun u hu ↦ by
        have h1 := hcbf u hu
        have hlin : zoneBarrierDDot kS kG kD rS xG xP i (xS u) (xD u) (uD u) +
            p₁ * zoneBarrierDot kS kG kD rS xG xP i (xS u) (xD u) + p₂ * v u =
            zoneBarrierDDot kS kG kD rS xG xP i (xS u) (xD u) (uD u) +
            (p₁ + p₂) * zoneBarrierDot kS kG kD rS xG xP i (xS u) (xD u) +
            (p₁ * p₂) * zoneBarrier xP rP (xS u i) := by
          change _ + p₂ * (_ + p₁ * _) = _
          ring
        linarith)
      hs
    have h0 : v 0 * Real.exp (-p₂ * s) ≤ v s := by linarith [hnegvs.1]
    exact (mul_nonneg hv₀ (Real.exp_pos _).le).trans h0
  have hh_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt h (zoneBarrierDot kS kG kD rS xG xP i (xS s) (xD s)) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_zoneBarrier_comp kS kG kD rS xG xP rP i (hxS i) hs
  have hnegh := ODE.barrier_le_mul_exp_of_hasDerivWithinAt (g := fun s ↦ -h s)
    (g' := fun s ↦ -zoneBarrierDot kS kG kD rS xG xP i (xS s) (xD s)) (α := p₁)
    (fun s hs ↦ (hh_deriv s hs).neg.continuousWithinAt)
    (fun s hs ↦ ((hh_deriv s hs).neg).mono (Ici_subset_Ici.mpr hs))
    (fun s hs ↦ by
      have hv_ge := hv_nonneg s hs
      have hv_def : v s = zoneBarrierDot kS kG kD rS xG xP i (xS s) (xD s) + p₁ * h s := by rfl
      linarith)
    ht
  exact ⟨hv_nonneg t ht, by linarith [hnegh.1]⟩

/-- **Protected-zone forward invariance under the second-order CBF**: if $R_p \ge 0$, every
sheep starts in $\mathcal{P}^c$, $p_1 > -\dot{h}_i(0) / h_i(0)$ (Eq. (8), `root.tex:198`),
and $\ddot{h}_i + (p_1 + p_2)\dot{h}_i + p_1 p_2 h_i \ge 0$ for all $t \ge 0$, then
$\boldsymbol{x}_{S_i}(t) \in \mathcal{P}^c$ for all $t \ge 0$ and all $i$. -/
theorem secondOrderCBF_protectedZone_invariant {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP p₁ p₂ : ℝ) (hrP : 0 ≤ rP)
    {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2} {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    (hSS : ∀ t ∈ Ici (0 : ℝ), ∀ l j : Fin n, l ≠ j → xS t l ≠ xS t j)
    (hSD : ∀ t ∈ Ici (0 : ℝ), ∀ j : Fin n, ∀ k : Fin m, xS t j ≠ xD t k)
    (hp₁ : ∀ i : Fin n,
      -zoneBarrierDot kS kG kD rS xG xP i (xS 0) (xD 0) / zoneBarrier xP rP (xS 0 i) < p₁)
    (hcbf : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n,
      0 ≤ zoneBarrierDDot kS kG kD rS xG xP i (xS t) (xD t) (uD t) +
        (p₁ + p₂) * zoneBarrierDot kS kG kD rS xG xP i (xS t) (xD t) +
        (p₁ * p₂) * zoneBarrier xP rP (xS t i)) :
    IsProtectedZoneInvariant xP rP xS := by
  rw [isProtectedZoneInvariant_iff]
  intro hinit t ht i
  have hh₀ : 0 < zoneBarrier xP rP (xS 0 i) := (zoneBarrier_pos_iff hrP).mpr (hinit i)
  have hv₀ : 0 ≤ auxZoneBarrier kS kG kD rS xG xP rP p₁ i (xS 0) (xD 0) :=
    ((pole1_cond_iff kS kG kD rS xG xP rP p₁ i (xS 0) (xD 0) hh₀).mp (hp₁ i)).le
  have hbd := (secondOrderCBF_exp_lower_bound kS kG kD rS xG xP rP p₁ p₂ i hxS hxD
    (fun s hs l hli ↦ hSS s hs l i hli) (fun s hs k ↦ hSD s hs i k)
    (fun s hs ↦ hcbf s hs i) hv₀ ht).2
  refine (zoneBarrier_pos_iff hrP).mp ?_
  exact (mul_pos hh₀ (Real.exp_pos (-p₁ * t))).trans_le hbd

/-- Left-hand side $A_i^H \boldsymbol{u}_D^{all} = \sum_{k=1}^m (\boldsymbol{x}_p -
\boldsymbol{x}_{S_i})^T \mathbb{J}_{ki}^D \boldsymbol{u}_{D_k}$ of the affine herding
constraint (Eq. (15), `root.tex:239-247`). -/
noncomputable def herdingConstraintLHS {n m : ℕ} (kD : ℝ) (xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) : ℝ :=
  ∑ k : Fin m, ⟪xP - xS i, (jacobianDog kD (xS i) (xD k)).toEuclideanLin (uD k)⟫

theorem herdingConstraintLHS_def {n m : ℕ} (kD : ℝ) (xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    herdingConstraintLHS kD xP i xS xD uD =
      ∑ k : Fin m, ⟪xP - xS i, (jacobianDog kD (xS i) (xD k)).toEuclideanLin (uD k)⟫ := by rfl

/-- Right-hand side $b_i^H = \|\boldsymbol{f}_i\|^2 + (\boldsymbol{x}_{S_i} -
\boldsymbol{x}_p)^T \sum_{j=1}^n \mathbb{J}_{ji}^S \boldsymbol{f}_j +
\alpha(\boldsymbol{x}_{S_i} - \boldsymbol{x}_p)^T \boldsymbol{f}_i + \beta \frac{h_i}{2}$
of the affine herding constraint (Eq. (15), `root.tex:239-251`). -/
noncomputable def herdingConstraintRHS {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (i : Fin n) (xS : Fin n → Vec2) (xD : Fin m → Vec2) : ℝ :=
  let fi := sheepField kS kG kD rS xG i xS xD
  ‖fi‖ ^ 2 +
    ⟪xS i - xP, ∑ j : Fin n, (jacobianSheep kS kG kD rS j i xS xD).toEuclideanLin
      (sheepField kS kG kD rS xG j xS xD)⟫ +
    α * ⟪xS i - xP, fi⟫ +
    β * (zoneBarrier xP rP (xS i) / 2)

theorem herdingConstraintRHS_def {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (i : Fin n) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD =
      ‖sheepField kS kG kD rS xG i xS xD‖ ^ 2 +
        ⟪xS i - xP, ∑ j : Fin n, (jacobianSheep kS kG kD rS j i xS xD).toEuclideanLin
          (sheepField kS kG kD rS xG j xS xD)⟫ +
        α * ⟪xS i - xP, sheepField kS kG kD rS xG i xS xD⟫ +
        β * (zoneBarrier xP rP (xS i) / 2) := by rfl

/-- Exact equivalence between the affine dog-velocity inequality $A_i^H \boldsymbol{u}_D^{all}
\le b_i^H$ (Eq. (15), `root.tex:239-251`) and the second-order CBF inequality
$\ddot{h}_i + \alpha \dot{h}_i + \beta h_i \ge 0$ (Eq. (12), `root.tex:219`). -/
theorem herdingConstraint_iff_secondOrderCBF {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (i : Fin n) (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    herdingConstraintLHS kD xP i xS xD uD ≤
      herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD ↔
      0 ≤ zoneBarrierDDot kS kG kD rS xG xP i xS xD uD +
        α * zoneBarrierDot kS kG kD rS xG xP i xS xD +
        β * zoneBarrier xP rP (xS i) := by
  rw [herdingConstraintLHS_def, herdingConstraintRHS_def, zoneBarrierDDot_def, zoneBarrierDot_def]
  have hflip :
      (∑ k : Fin m, ⟪xP - xS i, (jacobianDog kD (xS i) (xD k)).toEuclideanLin (uD k)⟫) =
      -⟪xS i - xP, ∑ k : Fin m, (jacobianDog kD (xS i) (xD k)).toEuclideanLin (uD k)⟫ := by
    rw [inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← neg_sub (xS i) xP, inner_neg_left]
  rw [hflip, inner_add_right]
  constructor <;> intro h <;> linarith

/-- Polyhedral feasible velocity set $\{\boldsymbol{u}_D^{all} \in \mathbb{R}^{2m} \mid
\mathcal{A}^H \boldsymbol{u}_D^{all} \le \boldsymbol{b}^H\}$ (Eq. (16), `root.tex:253-264`) for
defending a single protected zone $(\boldsymbol{x}_p, R_p)$ against all $n$ sheep. -/
noncomputable def herdingFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) : Set (DogVelSpace m) :=
  {uD : DogVelSpace m | ∀ i : Fin n,
    herdingConstraintLHS kD xP i xS xD uD ≤
      herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD}

theorem herdingFeasibleSet_def {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD =
      {uD : DogVelSpace m | ∀ i : Fin n,
        herdingConstraintLHS kD xP i xS xD uD ≤
          herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD} := by rfl

@[simp]
theorem mem_herdingFeasibleSet_iff {n m : ℕ} {kS kG kD rS : ℝ} {xG xP : Vec2}
    {rP α β : ℝ} {xS : Fin n → Vec2} {xD : Fin m → Vec2} {uD : DogVelSpace m} :
    uD ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ↔
      ∀ i : Fin n, herdingConstraintLHS kD xP i xS xD uD ≤
        herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD := by exact Iff.rfl

/-- `herdingConstraintLHS` is an ℝ-linear functional on `DogVelSpace m`. -/
noncomputable def herdingConstraintLinearMap {n m : ℕ} (kD : ℝ) (xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) : DogVelSpace m →ₗ[ℝ] ℝ where
  toFun uD := herdingConstraintLHS kD xP i xS xD uD
  map_add' u₁ u₂ := by
    simp only [herdingConstraintLHS_def, PiLp.add_apply, map_add, inner_add_right,
      Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [herdingConstraintLHS_def, PiLp.smul_apply, map_smul, inner_smul_right,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem herdingConstraintLinearMap_apply {n m : ℕ} (kD : ℝ) (xP : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    herdingConstraintLinearMap kD xP i xS xD uD = herdingConstraintLHS kD xP i xS xD uD := by rfl

/-- The herding feasible velocity set `herdingFeasibleSet` is closed in `DogVelSpace m`. -/
theorem isClosed_herdingFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    IsClosed (herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD) := by
  have heq : herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD =
      ⋂ i : Fin n, {uD : DogVelSpace m |
        herdingConstraintLHS kD xP i xS xD uD ≤
          herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD} := by
    ext uD
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  unfold herdingConstraintLHS
  have hproj : ∀ k : Fin m, Continuous (fun uD : DogVelSpace m ↦ uD k) := fun k ↦
    LipschitzWith.continuous (K := 1) fun u v ↦ by
      simpa only [edist_dist, dist_eq_norm, ENNReal.coe_one, one_mul, PiLp.sub_apply] using
        ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (u - v) k)
  have hterm : ∀ k : Fin m, Continuous (fun uD : DogVelSpace m ↦
      ⟪xP - xS i, (jacobianDog kD (xS i) (xD k)).toEuclideanLin (uD k)⟫) := fun k ↦
    Continuous.inner continuous_const
      ((jacobianDog kD (xS i) (xD k)).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (hproj k))
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    convert (hterm a).add ih using 1
    ext uD
    simp only [Finset.sum_insert ha, Pi.add_apply]

/-- The herding feasible velocity set `herdingFeasibleSet` is convex in `DogVelSpace m`. -/
theorem convex_herdingFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    Convex ℝ (herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD) := by
  have heq : herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD =
      ⋂ i : Fin n, {uD : DogVelSpace m |
        herdingConstraintLinearMap kD xP i xS xD uD ≤
          herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD} := by
    ext uD
    simp [herdingConstraintLinearMap_apply]
  rw [heq]
  exact convex_iInter fun i ↦ convex_halfSpace_le
    (herdingConstraintLinearMap kD xP i xS xD).isLinear
    (herdingConstraintRHS kS kG kD rS xG xP rP α β i xS xD)

/-- General Hilbert-space minimum-norm quadratic program attainment and uniqueness: every
nonempty closed convex subset `K` of a real Hilbert space admits a unique minimum-norm element. -/
theorem existsUnique_minNorm_of_isClosed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    ∃! uStar : H, uStar ∈ K ∧ ∀ u ∈ K, ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  obtain ⟨uStar, huStarK, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  have hle_norm : ∀ u ∈ K, ‖uStar‖ ≤ ‖u‖ := by
    intro u hu
    have h1 : ‖(0 : H) - uStar‖ ≤ ‖(0 : H) - u‖ := by
      rw [hmin]
      exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨u, hu⟩ : K)
    simpa [sub_zero, norm_neg] using h1
  refine ⟨uStar, ⟨huStarK, fun u hu ↦ sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hle_norm u hu)⟩, ?_⟩
  rintro u ⟨huK, hu_min⟩
  have hnorm_eq : ‖u‖ = ‖uStar‖ := le_antisymm
    (le_of_sq_le_sq (hu_min uStar huStarK) (norm_nonneg _)) (hle_norm u huK)
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uStar ∈ K :=
    hconv huK huStarK (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : ‖uStar‖ ≤ ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uStar‖ := hle_norm _ hmid
  have hpar : ‖u + uStar‖ ^ 2 + ‖u - uStar‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖uStar‖ ^ 2) :=
    parallelogram_law_with_norm ℝ u uStar
  have hhalf : ‖u + uStar‖ = 2 * ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uStar‖ := by
    have heq : u + uStar = (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uStar) := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hsq_zero : ‖u - uStar‖ ^ 2 ≤ 0 := by
    have hsq : ‖uStar‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uStar‖ ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact hmid_ge)
    have h4 : 4 * ‖uStar‖ ^ 2 ≤ ‖u + uStar‖ ^ 2 := by
      rw [hhalf]
      linarith
    rw [hnorm_eq] at hpar
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (by simpa using hsq_zero) le_rfl) (norm_nonneg _)))

/-- **Existence and uniqueness of the minimum-norm herding QP controller** (Eq. (17),
`root.tex:266-270`): whenever `herdingFeasibleSet` is nonempty, there exists a unique velocity
vector $\boldsymbol{u}_D^{*all}$ minimizing $\|\boldsymbol{u}_D^{all}\|^2$. -/
theorem existsUnique_minNorm_herdingControl {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2)
    (hne : (herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD).Nonempty) :
    ∃! uStar : DogVelSpace m,
      uStar ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ∧
      ∀ u ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD, ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  existsUnique_minNorm_of_isClosed_convex hne
    (isClosed_herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD)
    (convex_herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD)

/-- Composed feasible velocity set for simultaneously defending $L$ circular protected zones
$(\boldsymbol{x}_{p,\ell}, R_{p,\ell})_{\ell \in \mathrm{Fin}\, L}$ with zone-indexed
CBF parameters $(\alpha_\ell, \beta_\ell)_{\ell \in \mathrm{Fin}\, L}$ (`root.tex:272`). -/
noncomputable def multiZoneHerdingFeasibleSet {L n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (xP : Fin L → Vec2) (rP α β : Fin L → ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) : Set (DogVelSpace m) :=
  ⋂ l : Fin L, herdingFeasibleSet kS kG kD rS xG (xP l) (rP l) (α l) (β l) xS xD

theorem multiZoneHerdingFeasibleSet_def {L n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (xP : Fin L → Vec2) (rP α β : Fin L → ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD =
      ⋂ l : Fin L, herdingFeasibleSet kS kG kD rS xG (xP l) (rP l) (α l) (β l) xS xD := by rfl

/-- **Multi-zone compositionality** (`root.tex:272`): any dog velocity controller remaining in
`multiZoneHerdingFeasibleSet` with zone-indexed parameters $\alpha_\ell = p_{1,\ell} + p_{2,\ell}$
and $\beta_\ell = p_{1,\ell} p_{2,\ell}$ simultaneously guarantees forward invariance of
$\mathcal{P}_\ell^c$ for all $\ell \in \mathrm{Fin}\, L$ and all $n$ sheep. -/
theorem multiZone_herding_invariant {L n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (xP : Fin L → Vec2) (rP p₁ p₂ : Fin L → ℝ) (hrP : ∀ l : Fin L, 0 ≤ rP l)
    {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2} {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    (hSS : ∀ t ∈ Ici (0 : ℝ), ∀ a b : Fin n, a ≠ b → xS t a ≠ xS t b)
    (hSD : ∀ t ∈ Ici (0 : ℝ), ∀ j : Fin n, ∀ k : Fin m, xS t j ≠ xD t k)
    (hp₁ : ∀ l : Fin L, ∀ i : Fin n,
      -zoneBarrierDot kS kG kD rS xG (xP l) i (xS 0) (xD 0) /
        zoneBarrier (xP l) (rP l) (xS 0 i) < p₁ l)
    (hfeas : ∀ t ∈ Ici (0 : ℝ),
      uD t ∈ multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP
        (fun l ↦ p₁ l + p₂ l) (fun l ↦ p₁ l * p₂ l) (xS t) (xD t)) :
    ∀ l : Fin L, IsProtectedZoneInvariant (xP l) (rP l) xS := by
  intro l
  refine secondOrderCBF_protectedZone_invariant kS kG kD rS xG (xP l) (rP l) (p₁ l) (p₂ l)
    (hrP l) hxS hxD hSS hSD (hp₁ l) ?_
  intro t ht i
  have hmem : uD t ∈ herdingFeasibleSet kS kG kD rS xG (xP l) (rP l) (p₁ l + p₂ l)
      (p₁ l * p₂ l) (xS t) (xD t) :=
    mem_iInter.mp (hfeas t ht) l
  exact (herdingConstraint_iff_secondOrderCBF kS kG kD rS xG (xP l) (rP l)
    (p₁ l + p₂ l) (p₁ l * p₂ l) i (xS t) (xD t) (uD t)).mp (mem_herdingFeasibleSet_iff.mp hmem i)

/-- Boundary-inclusive forward non-negativity of the safety index (`root.tex:183`): if
$h_i(0) \ge 0$, $v_i(0) \ge 0$, and $\ddot{h}_i + (p_1 + p_2)\dot{h}_i + p_1 p_2 h_i \ge 0$ along
a non-colliding trajectory on $[0, \infty)$, then $h_i(t) \ge 0$ for all $t \ge 0$. -/
theorem secondOrderCBF_zoneBarrier_nonneg {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP p₁ p₂ : ℝ)
    {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2} {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    (hSS : ∀ t ∈ Ici (0 : ℝ), ∀ l j : Fin n, l ≠ j → xS t l ≠ xS t j)
    (hSD : ∀ t ∈ Ici (0 : ℝ), ∀ j : Fin n, ∀ k : Fin m, xS t j ≠ xD t k)
    (hh₀ : ∀ i : Fin n, 0 ≤ zoneBarrier xP rP (xS 0 i))
    (hv₀ : ∀ i : Fin n, 0 ≤ auxZoneBarrier kS kG kD rS xG xP rP p₁ i (xS 0) (xD 0))
    (hcbf : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n,
      0 ≤ zoneBarrierDDot kS kG kD rS xG xP i (xS t) (xD t) (uD t) +
        (p₁ + p₂) * zoneBarrierDot kS kG kD rS xG xP i (xS t) (xD t) +
        (p₁ * p₂) * zoneBarrier xP rP (xS t i)) :
    ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n, 0 ≤ zoneBarrier xP rP (xS t i) := by
  intro t ht i
  have hbd := (secondOrderCBF_exp_lower_bound kS kG kD rS xG xP rP p₁ p₂ i hxS hxD
    (fun s hs l hli ↦ hSS s hs l i hli) (fun s hs k ↦ hSD s hs i k)
    (fun s hs ↦ hcbf s hs i) (hv₀ i) ht).2
  exact (mul_nonneg (hh₀ i) (Real.exp_pos (-p₁ * t)).le).trans hbd

/-- The multi-zone herding feasible velocity set `multiZoneHerdingFeasibleSet` is closed in
`DogVelSpace m`. -/
theorem isClosed_multiZoneHerdingFeasibleSet {L n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (xP : Fin L → Vec2) (rP α β : Fin L → ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    IsClosed (multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD) := by
  rw [multiZoneHerdingFeasibleSet_def]
  exact isClosed_iInter fun l ↦
    isClosed_herdingFeasibleSet kS kG kD rS xG (xP l) (rP l) (α l) (β l) xS xD

/-- The multi-zone herding feasible velocity set `multiZoneHerdingFeasibleSet` is convex in
`DogVelSpace m`. -/
theorem convex_multiZoneHerdingFeasibleSet {L n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (xP : Fin L → Vec2) (rP α β : Fin L → ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    Convex ℝ (multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD) := by
  rw [multiZoneHerdingFeasibleSet_def]
  exact convex_iInter fun l ↦
    convex_herdingFeasibleSet kS kG kD rS xG (xP l) (rP l) (α l) (β l) xS xD

/-- **Existence and uniqueness of the minimum-norm multi-zone herding QP controller**
(`root.tex:272`): whenever `multiZoneHerdingFeasibleSet` is nonempty, there exists a unique
velocity vector $\boldsymbol{u}_D^{*all}$ minimizing $\|\boldsymbol{u}_D^{all}\|^2$. -/
theorem existsUnique_minNorm_multiZoneHerdingControl {L n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (xP : Fin L → Vec2) (rP α β : Fin L → ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2)
    (hne : (multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD).Nonempty) :
    ∃! uStar : DogVelSpace m,
      uStar ∈ multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ∧
      ∀ u ∈ multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD, ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  existsUnique_minNorm_of_isClosed_convex hne
    (isClosed_multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD)
    (convex_multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP α β xS xD)

private lemma vec2_zero : (0 : Vec2) = WithLp.toLp 2 ![0, 0] := by
  ext j; fin_cases j <;> rfl

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    WithLp.toLp 2 (![a₁, b₁] : Fin 2 → ℝ) - WithLp.toLp 2 ![a₂, b₂] =
      WithLp.toLp 2 ![a₁ - a₂, b₁ - b₂] := by
  ext j; fin_cases j <;> rfl

private lemma vec2_add_fst (a₁ a₂ : ℝ) :
    WithLp.toLp 2 (![a₁, 0] : Fin 2 → ℝ) + WithLp.toLp 2 ![a₂, 0] =
      WithLp.toLp 2 ![a₁ + a₂, 0] := by
  ext j; fin_cases j <;> simp

private lemma vec2_sub_fst (a₁ a₂ : ℝ) :
    WithLp.toLp 2 (![a₁, 0] : Fin 2 → ℝ) - WithLp.toLp 2 ![a₂, 0] =
      WithLp.toLp 2 ![a₁ - a₂, 0] := by
  ext j; fin_cases j <;> simp

private lemma vec2_smul_fst (c a : ℝ) :
    c • WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ) = WithLp.toLp 2 ![c * a, 0] := by
  ext j; fin_cases j <;> simp

private lemma vec2_norm_sq (a b : ℝ) :
    ‖WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma vec2_norm_fst (a : ℝ) :
    ‖WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ)‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma vec2_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪WithLp.toLp 2 (![a₁, b₁] : Fin 2 → ℝ), WithLp.toLp 2 ![a₂, b₂]⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring

private lemma vec2_fst_eq {a b : ℝ} (h : a = b) :
    WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ) = WithLp.toLp 2 ![b, 0] := by
  rw [h]

private lemma vec2_ne_of_fst_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) :
    WithLp.toLp 2 (![a₁, b₁] : Fin 2 → ℝ) ≠ WithLp.toLp 2 ![a₂, b₂] :=
  fun heq ↦ h (congr_fun (congr_arg WithLp.ofLp heq) 0)

private lemma toEuclideanLin_one_apply (w : Vec2) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w = w := by
  ext j
  change (∑ b : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j b * w.ofLp b) = w.ofLp j
  simp only [Fin.sum_univ_two]
  fin_cases j
  · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * w.ofLp 0 +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * w.ofLp 1 = w.ofLp 0
    simp
  · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * w.ofLp 0 +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * w.ofLp 1 = w.ofLp 1
    simp

/-- Concrete counterexample documenting the typographical index $\boldsymbol{f}_i$ in
`root.tex:230-231` (Eq. (14)): for $n = 2$ sheep at $\boldsymbol{x}_{S_0} = (2, 0)$ and
$\boldsymbol{x}_{S_1} = (4, 0)$, $m = 1$ dog at $\boldsymbol{x}_{D_0} = (1, 0)$ with
$\boldsymbol{u}_D = \boldsymbol{0}$, $k_S = k_G = k_D = r_S = R_p = 1$, and
$\boldsymbol{x}_G = \boldsymbol{x}_p = (0, 0)$, all non-collision and protected-zone
conditions hold, yet `zoneBarrierDDot` differs from the printed Eq. (14) sum by
$2\langle \boldsymbol{x}_{S_0} - \boldsymbol{x}_p, \mathbb{J}_{10}^S (\boldsymbol{f}_1 -
\boldsymbol{f}_0)\rangle = -575/18 \neq 0$. -/
theorem paper_eq_hdd_index_typo_counterexample :
    let xG : Vec2 := 0
    let xP : Vec2 := 0
    let xS : Fin 2 → Vec2 := ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![4, 0]]
    let xD : Fin 1 → Vec2 := ![WithLp.toLp 2 ![1, 0]]
    (∀ i : Fin 2, xS i ∈ protectedZoneCompl xP 1) ∧
      (∀ a b : Fin 2, a ≠ b → xS a ≠ xS b) ∧
      (∀ (i : Fin 2) (k : Fin 1), xS i ≠ xD k) ∧
      zoneBarrierDDot 1 1 1 1 xG xP 0 xS xD 0 ≠
        2 * ‖sheepField 1 1 1 1 xG 0 xS xD‖ ^ 2 +
          2 * ⟪xS 0 - xP,
            (∑ j : Fin 2, (jacobianSheep 1 1 1 1 j 0 xS xD).toEuclideanLin
              (sheepField 1 1 1 1 xG 0 xS xD)) +
            (∑ k : Fin 1,
              (jacobianDog 1 (xS 0) (xD k)).toEuclideanLin ((0 : DogVelSpace 1) k))⟫ := by
  intro xG xP xS xD
  have hxG0 : xG = WithLp.toLp 2 ![0, 0] := vec2_zero
  have hxP0 : xP = WithLp.toLp 2 ![0, 0] := vec2_zero
  have hxS0 : xS 0 = WithLp.toLp 2 ![2, 0] := rfl
  have hxS1 : xS 1 = WithLp.toLp 2 ![4, 0] := rfl
  have hxD0 : xD 0 = WithLp.toLp 2 ![1, 0] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two, mem_protectedZoneCompl_iff, hxS0, hxS1, hxP0,
      vec2_sub_fst, vec2_norm_fst]
    norm_num
  · simp only [Fin.forall_fin_two, hxS0, hxS1]
    exact ⟨⟨fun h ↦ absurd rfl h, fun _ ↦ vec2_ne_of_fst_ne (by norm_num)⟩,
      ⟨fun _ ↦ vec2_ne_of_fst_ne (by norm_num), fun h ↦ absurd rfl h⟩⟩
  · simp only [Fin.forall_fin_two, Fin.forall_fin_one, hxS0, hxS1, hxD0]
    exact ⟨vec2_ne_of_fst_ne (by norm_num), vec2_ne_of_fst_ne (by norm_num)⟩
  · intro heq
    rw [zoneBarrierDDot_def] at heq
    have hinner_eq :
        ⟪xS 0 - xP, (jacobianSheep 1 1 1 1 1 0 xS xD).toEuclideanLin
          (sheepField 1 1 1 1 xG 1 xS xD - sheepField 1 1 1 1 xG 0 xS xD)⟫ = 0 := by
      have h1 := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (add_left_cancel heq)
      rw [inner_add_right, inner_add_right] at h1
      have h2 := add_right_cancel h1
      simp only [Fin.sum_univ_two, Fin.isValue, inner_add_right] at h2
      rw [map_sub, inner_sub_right, sub_eq_zero]
      exact add_left_cancel h2
    have hf₀ : sheepField 1 1 1 1 xG 0 xS xD = WithLp.toLp 2 ![3 / 4, 0] := by
      simp only [sheepField_def, Fin.sum_univ_two, Fin.sum_univ_one, cohesionForce_def,
        repulsionForce_def, hxS0, hxS1, hxD0, hxG0,
        vec2_sub_fst, vec2_norm_fst, vec2_smul_fst, vec2_add_fst]
      exact vec2_fst_eq (by norm_num)
    have hf₁ : sheepField 1 1 1 1 xG 1 xS xD = WithLp.toLp 2 ![-203 / 36, 0] := by
      simp only [sheepField_def, Fin.sum_univ_two, Fin.sum_univ_one, cohesionForce_def,
        repulsionForce_def, hxS0, hxS1, hxD0, hxG0,
        vec2_sub_fst, vec2_norm_fst, vec2_smul_fst, vec2_add_fst]
      exact vec2_fst_eq (by norm_num)
    have hf_sub : sheepField 1 1 1 1 xG 1 xS xD - sheepField 1 1 1 1 xG 0 xS xD =
        WithLp.toLp 2 ![-115 / 18, 0] := by
      rw [hf₁, hf₀, vec2_sub_fst]; exact vec2_fst_eq (by norm_num)
    have hz_eq : xS 1 - xS 0 = WithLp.toLp 2 ![2, 0] := by
      rw [hxS1, hxS0, vec2_sub_fst]; exact vec2_fst_eq (by norm_num)
    have hz_ne : xS 1 - xS 0 ≠ 0 := by
      rw [hz_eq, vec2_zero]; exact vec2_ne_of_fst_ne (by norm_num)
    have hjac :
        (jacobianSheep 1 1 1 1 1 0 xS xD).toEuclideanLin
          (sheepField 1 1 1 1 xG 1 xS xD - sheepField 1 1 1 1 xG 0 xS xD) =
        WithLp.toLp 2 ![-575 / 72, 0] := by
      rw [jacobianSheep_of_ne 1 1 1 1 (by decide : (1 : Fin 2) ≠ 0) xS xD, hf_sub]
      simp only [map_sub, LinearEquiv.map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_one_apply]
      rw [invCubeJacobianMatrix_mulVec hz_ne, hz_eq]
      simp only [vec2_norm_fst, vec2_inner, vec2_smul_fst, vec2_sub_fst]
      exact vec2_fst_eq (by norm_num)
    have hxP_eq : xS 0 - xP = WithLp.toLp 2 ![2, 0] := by
      rw [hxS0, hxP0, vec2_sub_fst]; exact vec2_fst_eq (by norm_num)
    rw [hjac, hxP_eq, vec2_inner] at hinner_eq
    norm_num at hinner_eq

/-- Unconditional non-degenerate joint-hypothesis witness for
`secondOrderCBF_protectedZone_invariant` and `multiZone_herding_invariant` (`root.tex:272`):
exhibits $L = 2$ protected zones, $n = 2$ sheep, $m = 2$ dogs, strictly positive gains
$(k_S, k_G, k_D, r_S) = (64, 1, 1854, 1)$, distinct zone-indexed poles
$(p_{1,0}, p_{2,0}) = (1, 1)$ and $(p_{1,1}, p_{2,1}) = (2, 3)$, and a stationary equilibrium
configuration satisfying all hypotheses of `multiZone_herding_invariant`, initial safe-exterior
membership, nonemptiness of `multiZoneHerdingFeasibleSet` (witnessed by $\boldsymbol{0}$), and
simultaneous forward invariance of both protected zones. -/
theorem secondOrderCBF_and_multiZone_nonvacuity :
    let kS : ℝ := 64
    let kG : ℝ := 1
    let kD : ℝ := 1854
    let rS : ℝ := 1
    let p₁ : Fin 2 → ℝ := ![1, 2]
    let p₂ : Fin 2 → ℝ := ![1, 3]
    let xG : Vec2 := 0
    let xP : Fin 2 → Vec2 := ![0, WithLp.toLp 2 ![0, 5]]
    let rP : Fin 2 → ℝ := ![1, 1]
    let xS : ℝ → Fin 2 → Vec2 := fun _ ↦ ![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![-4, 0]]
    let xD : ℝ → Fin 2 → Vec2 := fun _ ↦ ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-2, 0]]
    let uD : ℝ → DogVelSpace 2 := fun _ ↦ 0
    ((∀ l : Fin 2, 0 ≤ rP l) ∧
      (∀ j : Fin 2, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
        (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t) ∧
      (∀ k : Fin 2, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ a b : Fin 2, a ≠ b → xS t a ≠ xS t b) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ j : Fin 2, ∀ k : Fin 2, xS t j ≠ xD t k) ∧
      (∀ l : Fin 2, ∀ i : Fin 2,
        -zoneBarrierDot kS kG kD rS xG (xP l) i (xS 0) (xD 0) /
          zoneBarrier (xP l) (rP l) (xS 0 i) < p₁ l) ∧
      (∀ t ∈ Ici (0 : ℝ), uD t ∈
        multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP
          (fun l ↦ p₁ l + p₂ l) (fun l ↦ p₁ l * p₂ l) (xS t) (xD t))) ∧
    (∀ l : Fin 2, ∀ i : Fin 2, xS 0 i ∈ protectedZoneCompl (xP l) (rP l)) ∧
    (multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP
      (fun l ↦ p₁ l + p₂ l) (fun l ↦ p₁ l * p₂ l) (xS 0) (xD 0)).Nonempty ∧
    (∀ l : Fin 2, IsProtectedZoneInvariant (xP l) (rP l) xS) := by
  intro kS kG kD rS p₁ p₂ xG xP rP xS xD uD
  have hxG0 : xG = WithLp.toLp 2 ![0, 0] := vec2_zero
  have hxP0 : xP 0 = WithLp.toLp 2 ![0, 0] := vec2_zero
  have hxP1 : xP 1 = WithLp.toLp 2 ![0, 5] := rfl
  have hrP0 : rP 0 = 1 := rfl
  have hrP1 : rP 1 = 1 := rfl
  have hxS0 : ∀ t : ℝ, xS t 0 = WithLp.toLp 2 ![4, 0] := fun _ ↦ rfl
  have hxS1 : ∀ t : ℝ, xS t 1 = WithLp.toLp 2 ![-4, 0] := fun _ ↦ rfl
  have hxD0 : ∀ t : ℝ, xD t 0 = WithLp.toLp 2 ![2, 0] := fun _ ↦ rfl
  have hxD1 : ∀ t : ℝ, xD t 1 = WithLp.toLp 2 ![-2, 0] := fun _ ↦ rfl
  have hsheep_zero : ∀ t : ℝ, ∀ i : Fin 2, sheepField kS kG kD rS xG i (xS t) (xD t) = 0 := by
    intro t
    simp only [Fin.forall_fin_two, sheepField_def, Fin.sum_univ_two, cohesionForce_def,
      repulsionForce_def, hxS0, hxS1, hxD0, hxD1, hxG0,
      vec2_sub_fst, vec2_norm_fst, vec2_smul_fst, vec2_add_fst, vec2_zero]
    constructor <;> exact vec2_fst_eq (by norm_num [kS, kG, kD, rS])
  have hrP : ∀ l : Fin 2, 0 ≤ rP l := by
    simp only [Fin.forall_fin_two, hrP0, hrP1]; norm_num
  have hxS : ∀ j : Fin 2, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t := fun j t _ ↦ by
    rw [hsheep_zero t j]; exact hasDerivWithinAt_const t (Ici 0) (xS 0 j)
  have hxD : ∀ k : Fin 2, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t :=
    fun k t _ ↦ hasDerivWithinAt_const t (Ici 0) (xD 0 k)
  have hSS : ∀ t ∈ Ici (0 : ℝ), ∀ a b : Fin 2, a ≠ b → xS t a ≠ xS t b := by
    intro t _
    simp only [Fin.forall_fin_two, hxS0, hxS1]
    exact ⟨⟨fun h ↦ absurd rfl h, fun _ ↦ vec2_ne_of_fst_ne (by norm_num)⟩,
      ⟨fun _ ↦ vec2_ne_of_fst_ne (by norm_num), fun h ↦ absurd rfl h⟩⟩
  have hSD : ∀ t ∈ Ici (0 : ℝ), ∀ j : Fin 2, ∀ k : Fin 2, xS t j ≠ xD t k := by
    intro t _
    simp only [Fin.forall_fin_two, hxS0, hxS1, hxD0, hxD1]
    exact ⟨⟨vec2_ne_of_fst_ne (by norm_num), vec2_ne_of_fst_ne (by norm_num)⟩,
      ⟨vec2_ne_of_fst_ne (by norm_num), vec2_ne_of_fst_ne (by norm_num)⟩⟩
  have hzone_pos : ∀ t : ℝ, ∀ l : Fin 2, ∀ i : Fin 2,
      0 < zoneBarrier (xP l) (rP l) (xS t i) := by
    intro t
    simp only [Fin.forall_fin_two, zoneBarrier_def, hxS0, hxS1, hxP0, hxP1, hrP0, hrP1,
      vec2_sub, vec2_norm_sq]
    norm_num
  have hinit_compl : ∀ l : Fin 2, ∀ i : Fin 2, xS 0 i ∈ protectedZoneCompl (xP l) (rP l) :=
    fun l i ↦ (zoneBarrier_pos_iff (hrP l)).mp (hzone_pos 0 l i)
  have hp₁ : ∀ l : Fin 2, ∀ i : Fin 2,
      -zoneBarrierDot kS kG kD rS xG (xP l) i (xS 0) (xD 0) /
        zoneBarrier (xP l) (rP l) (xS 0 i) < p₁ l := fun l i ↦ by
    rw [zoneBarrierDot_def, hsheep_zero 0 i, inner_zero_right, mul_zero, neg_zero, zero_div]
    fin_cases l <;> norm_num [p₁]
  have hzero_mem : ∀ t : ℝ, (0 : DogVelSpace 2) ∈
      multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP
        (fun l ↦ p₁ l + p₂ l) (fun l ↦ p₁ l * p₂ l) (xS t) (xD t) := by
    intro t
    rw [multiZoneHerdingFeasibleSet_def, mem_iInter]
    intro l
    rw [mem_herdingFeasibleSet_iff]
    intro i
    have hlhs : herdingConstraintLHS kD (xP l) i (xS t) (xD t) 0 = 0 := by
      simp [herdingConstraintLHS_def]
    have hrhs : herdingConstraintRHS kS kG kD rS xG (xP l) (rP l) (p₁ l + p₂ l) (p₁ l * p₂ l) i
        (xS t) (xD t) = (p₁ l * p₂ l) * (zoneBarrier (xP l) (rP l) (xS t i) / 2) := by
      simp [herdingConstraintRHS_def, hsheep_zero t]
    have hprod_pos : 0 ≤ p₁ l * p₂ l := by
      fin_cases l <;> norm_num [p₁, p₂]
    rw [hlhs, hrhs]
    exact mul_nonneg hprod_pos (div_nonneg (hzone_pos t l i).le (by norm_num))
  have hfeas : ∀ t ∈ Ici (0 : ℝ), uD t ∈
      multiZoneHerdingFeasibleSet kS kG kD rS xG xP rP
        (fun l ↦ p₁ l + p₂ l) (fun l ↦ p₁ l * p₂ l) (xS t) (xD t) :=
    fun t _ ↦ hzero_mem t
  exact ⟨⟨hrP, hxS, hxD, hSS, hSD, hp₁, hfeas⟩, hinit_compl, ⟨0, hzero_mem 0⟩,
    multiZone_herding_invariant kS kG kD rS xG xP rP p₁ p₂ hrP hxS hxD hSS hSD hp₁ hfeas⟩

end Papers.arxiv_2204_10945
