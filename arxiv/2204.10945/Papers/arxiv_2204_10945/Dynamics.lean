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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Multi-Agent Noncooperative Herding Dynamics and Protected Zones

Formalization of the multi-agent sheep-dog interaction model, circular protected zone, safety
index, and exact Jacobian matrices from Section III and Section IV of Grover, Mohanty, Luo,
Liu, and Sycara, *Noncooperative Herding With Control Barrier Functions: Theory and Experiments*
(`arXiv:2204.10945v1`).

## Main declarations

* `Papers.arxiv_2204_10945.Vec2`: planar Euclidean state space `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2204_10945.protectedZone` and `protectedZoneCompl`: circular protected zone
  $\mathcal{P}$ and its safe complement $\mathcal{P}^c$.
* `Papers.arxiv_2204_10945.zoneBarrier`: quadratic safety index
  $h_i(\boldsymbol{x}_{S_i}) = \|\boldsymbol{x}_{S_i} - \boldsymbol{x}_p\|^2 - R_p^2$.
* `Papers.arxiv_2204_10945.sheepField` and `singleSheepField`: sheep flocking and dog-repulsion
  vector fields for $n$ sheep and $m$ dogs and the single-sheep/single-dog specialization.
* `Papers.arxiv_2204_10945.jacobianSheep` and `jacobianDog`: analytic $2 \times 2$ Jacobian
  matrices $\mathbb{J}_{ji}^S$ and $\mathbb{J}_{ki}^D$ together with Fréchet derivative proofs.
* `Papers.arxiv_2204_10945.IsProtectedZoneInvariant` and `IsFiniteTimeHerded`: forward
  invariance and finite-time herding specifications.

## Source correspondence

* `root.tex`, Section III,
  Eqs. (1)–(3) (`root.tex:137-149`), Eq. (4) (`root.tex:156-159`), and
  Definition 1 (`root.tex:166-169`).
* `root.tex`, Section IV,
  safety index Eq. (5) (`root.tex:181`), Jacobians (`root.tex:234-237`), and Eq. (18)
  (`root.tex:279-283`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for source discrepancies (an index
typo in Eq. (14) at `root.tex:230-231`, two exponent typos in the proof of Theorem 1 at
`root.tex:297` and `root.tex:316`, and implicit non-degeneracy hypotheses in Theorem 1 at
`root.tex:273-276`).
-/

public section

namespace Papers.arxiv_2204_10945

open scoped RealInnerProductSpace

/-- Canonical planar Euclidean space $\mathbb{R}^2$. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Circular protected zone $\mathcal{P} = \{\boldsymbol{x} \in \mathbb{R}^2 \mid
\|\boldsymbol{x} - \boldsymbol{x}_p\| \le R_p\}$. -/
def protectedZone (xP : Vec2) (rP : ℝ) : Set Vec2 :=
  {x : Vec2 | ‖x - xP‖ ≤ rP}

/-- Safe exterior $\mathcal{P}^c = \mathbb{R}^2 \setminus \mathcal{P}$ of the protected zone. -/
def protectedZoneCompl (xP : Vec2) (rP : ℝ) : Set Vec2 :=
  (protectedZone xP rP)ᶜ

theorem protectedZone_def (xP : Vec2) (rP : ℝ) :
    protectedZone xP rP = {x : Vec2 | ‖x - xP‖ ≤ rP} := by rfl

theorem protectedZoneCompl_def (xP : Vec2) (rP : ℝ) :
    protectedZoneCompl xP rP = (protectedZone xP rP)ᶜ := by rfl

@[simp]
theorem mem_protectedZone_iff {xP x : Vec2} {rP : ℝ} :
    x ∈ protectedZone xP rP ↔ ‖x - xP‖ ≤ rP := by exact Iff.rfl

@[simp]
theorem mem_protectedZoneCompl_iff {xP x : Vec2} {rP : ℝ} :
    x ∈ protectedZoneCompl xP rP ↔ rP < ‖x - xP‖ := by
  rw [protectedZoneCompl_def, Set.mem_compl_iff, mem_protectedZone_iff, not_le]

/-- Quadratic safety index $h(\boldsymbol{x}_S) = \|\boldsymbol{x}_S - \boldsymbol{x}_p\|^2
- R_p^2$ associated with the circular protected zone. -/
noncomputable def zoneBarrier (xP : Vec2) (rP : ℝ) (xS : Vec2) : ℝ :=
  ‖xS - xP‖ ^ 2 - rP ^ 2

theorem zoneBarrier_def (xP : Vec2) (rP : ℝ) (xS : Vec2) :
    zoneBarrier xP rP xS = ‖xS - xP‖ ^ 2 - rP ^ 2 := by rfl

/-- For `0 ≤ rP`, `0 ≤ zoneBarrier xP rP xS` holds iff `xS` lies on the boundary or outside
the protected zone. -/
theorem zoneBarrier_nonneg_iff {xP xS : Vec2} {rP : ℝ} (hrP : 0 ≤ rP) :
    0 ≤ zoneBarrier xP rP xS ↔ rP ≤ ‖xS - xP‖ := by
  rw [zoneBarrier_def, sub_nonneg, sq_le_sq₀ hrP (norm_nonneg _)]

/-- For `0 ≤ rP`, `0 < zoneBarrier xP rP xS` holds iff `xS ∈ protectedZoneCompl xP rP`. -/
theorem zoneBarrier_pos_iff {xP xS : Vec2} {rP : ℝ} (hrP : 0 ≤ rP) :
    0 < zoneBarrier xP rP xS ↔ xS ∈ protectedZoneCompl xP rP := by
  rw [zoneBarrier_def, sub_pos, sq_lt_sq₀ hrP (norm_nonneg _), mem_protectedZoneCompl_iff]

/-- The Fréchet derivative of `zoneBarrier xP rP` at `xS` is `2 • innerSL ℝ (xS - xP)`. -/
theorem hasFDerivAt_zoneBarrier (xP : Vec2) (rP : ℝ) (xS : Vec2) :
    HasFDerivAt (zoneBarrier xP rP) (2 • innerSL ℝ (xS - xP)) xS := by
  exact (TauCeti.hasFDerivAt_norm_sq_sub xP xS).sub_const (rP ^ 2)

/-- Pairwise sheep cohesion/collision-avoidance force exerted on sheep at `xSi` by sheep at
`xSj`: $k_S (1 - R_S^3 / \|\boldsymbol{x}_{S_j} - \boldsymbol{x}_{S_i}\|^3)
(\boldsymbol{x}_{S_j} - \boldsymbol{x}_{S_i})$. -/
noncomputable def cohesionForce (kS rS : ℝ) (xSi xSj : Vec2) : Vec2 :=
  (kS * (1 - rS ^ 3 / ‖xSj - xSi‖ ^ 3)) • (xSj - xSi)

theorem cohesionForce_def (kS rS : ℝ) (xSi xSj : Vec2) :
    cohesionForce kS rS xSi xSj = (kS * (1 - rS ^ 3 / ‖xSj - xSi‖ ^ 3)) • (xSj - xSi) := by rfl

@[simp]
theorem cohesionForce_self (kS rS : ℝ) (xS : Vec2) :
    cohesionForce kS rS xS xS = 0 := by
  simp [cohesionForce_def]

/-- Inverse-cube repulsion force exerted on sheep at `xS` by dog at `xD`:
$k_D (\boldsymbol{x}_S - \boldsymbol{x}_D) / \|\boldsymbol{x}_S - \boldsymbol{x}_D\|^3$. -/
noncomputable def repulsionForce (kD : ℝ) (xS xD : Vec2) : Vec2 :=
  (kD / ‖xS - xD‖ ^ 3) • (xS - xD)

theorem repulsionForce_def (kD : ℝ) (xS xD : Vec2) :
    repulsionForce kD xS xD = (kD / ‖xS - xD‖ ^ 3) • (xS - xD) := by rfl

@[simp]
theorem repulsionForce_self (kD : ℝ) (x : Vec2) :
    repulsionForce kD x x = 0 := by
  simp [repulsionForce_def]

/-- Full multi-agent velocity field $\boldsymbol{f}_i(\boldsymbol{x}_S, \boldsymbol{x}_D)$ of
the $i$-th sheep under inter-sheep cohesion, goal attraction, and dog repulsion. -/
noncomputable def sheepField {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) : Vec2 :=
  (∑ j : Fin n, cohesionForce kS rS (xS i) (xS j)) +
    kG • (xG - xS i) +
    (∑ k : Fin m, repulsionForce kD (xS i) (xD k))

theorem sheepField_def {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    sheepField kS kG kD rS xG i xS xD =
      (∑ j : Fin n, cohesionForce kS rS (xS i) (xS j)) +
        kG • (xG - xS i) +
        (∑ k : Fin m, repulsionForce kD (xS i) (xD k)) := by rfl

/-- Single-sheep, single-dog velocity field
$\boldsymbol{f}(\boldsymbol{x}_S, \boldsymbol{x}_D) = k_G(\boldsymbol{x}_G - \boldsymbol{x}_S)
+ k_D (\boldsymbol{x}_S - \boldsymbol{x}_D) / \|\boldsymbol{x}_S - \boldsymbol{x}_D\|^3$. -/
noncomputable def singleSheepField (kG kD : ℝ) (xG xS xD : Vec2) : Vec2 :=
  kG • (xG - xS) + repulsionForce kD xS xD

theorem singleSheepField_def (kG kD : ℝ) (xG xS xD : Vec2) :
    singleSheepField kG kD xG xS xD = kG • (xG - xS) + repulsionForce kD xS xD := by rfl

/-- For `n = 1` and `m = 1`, `sheepField` specializes identically to `singleSheepField`. -/
theorem sheepField_one_one (kS kG kD rS : ℝ) (xG : Vec2) (xS : Fin 1 → Vec2)
    (xD : Fin 1 → Vec2) :
    sheepField kS kG kD rS xG 0 xS xD = singleSheepField kG kD xG (xS 0) (xD 0) := by
  simp [sheepField_def, singleSheepField_def]

/-- Radial dipole Jacobian matrix
$D(\boldsymbol{z}) = \|\boldsymbol{z}\|^{-5} (\|\boldsymbol{z}\|^2 I_2 - 3 \boldsymbol{z}
\boldsymbol{z}^T) \in \mathbb{R}^{2 \times 2}$ of the map
$\boldsymbol{z} \mapsto \boldsymbol{z} / \|\boldsymbol{z}\|^3$. -/
noncomputable def invCubeJacobianMatrix (z : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    (if a = b then ‖z‖ ^ 2 else 0) / ‖z‖ ^ 5 - 3 * z a * z b / ‖z‖ ^ 5

theorem invCubeJacobianMatrix_apply (z : Vec2) (a b : Fin 2) :
    invCubeJacobianMatrix z a b =
      (if a = b then ‖z‖ ^ 2 else 0) / ‖z‖ ^ 5 - 3 * z a * z b / ‖z‖ ^ 5 := by rfl

@[simp]
theorem invCubeJacobianMatrix_neg (z : Vec2) :
    invCubeJacobianMatrix (-z) = invCubeJacobianMatrix z := by
  ext a b
  simp only [invCubeJacobianMatrix_apply, norm_neg, PiLp.neg_apply, mul_neg, neg_mul, neg_neg]

/-- Action of `invCubeJacobianMatrix z` on a planar vector `w` via `Matrix.toEuclideanLin`. -/
theorem invCubeJacobianMatrix_mulVec {z : Vec2} (hz : z ≠ 0) (w : Vec2) :
    (invCubeJacobianMatrix z).toEuclideanLin w =
      (1 / ‖z‖ ^ 3) • w - (3 * ⟪z, w⟫ / ‖z‖ ^ 5) • z := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  ext a
  change (∑ b : Fin 2, invCubeJacobianMatrix z a b * w.ofLp b) =
    (1 / ‖z‖ ^ 3) * w.ofLp a -
      (3 * (∑ b : Fin 2, w.ofLp b * z.ofLp b) / ‖z‖ ^ 5) * z.ofLp a
  simp only [invCubeJacobianMatrix_apply, Fin.sum_univ_two, Fin.isValue]
  fin_cases a <;> simp <;> field_simp [hzn] <;> ring

private lemma hasFDerivAt_invCubeForce_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (c : ℝ) {z : F} (hz : z ≠ 0) :
    HasFDerivAt (fun y : F ↦ (c / ‖y‖ ^ 3) • y)
      ((c / ‖z‖ ^ 3) • ContinuousLinearMap.id ℝ F -
        ((3 * c / ‖z‖ ^ 5) • innerSL ℝ z).smulRight z) z := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm : HasFDerivAt (fun y : F ↦ ‖y‖) ((‖z‖⁻¹) • innerSL ℝ z) z := by
    convert TauCeti.hasFDerivAt_norm_of_ne hz using 2
  have hpow : HasFDerivAt (fun y : F ↦ ‖y‖ ^ 3)
      ((3 * ‖z‖ ^ 2) • ((‖z‖⁻¹) • innerSL ℝ z)) z := by
    convert hnorm.pow 3 using 2
    norm_num
  have hinv : HasFDerivAt (fun y : F ↦ (‖y‖ ^ 3)⁻¹)
      (-((‖z‖ ^ 3) ^ 2)⁻¹ • ((3 * ‖z‖ ^ 2) • ((‖z‖⁻¹) • innerSL ℝ z))) z :=
    (hasDerivAt_inv (pow_ne_zero 3 hzn)).comp_hasFDerivAt z hpow
  have hdiv : HasFDerivAt (fun y : F ↦ c / ‖y‖ ^ 3)
      (c • (-((‖z‖ ^ 3) ^ 2)⁻¹ • ((3 * ‖z‖ ^ 2) • ((‖z‖⁻¹) • innerSL ℝ z)))) z := by
    simpa only [div_eq_mul_inv] using hinv.const_mul c
  have hprod := hdiv.smul (hasFDerivAt_id z)
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, id_eq, smul_eq_mul, sub_eq_add_neg, neg_smul]
  congr 1
  rw [← neg_smul]
  congr 1
  field_simp [hzn]

/-- Fréchet derivative of `z ↦ (c / ‖z‖ ^ 3) • z` away from `z = 0`. -/
theorem hasFDerivAt_invCubeForce (c : ℝ) {z : Vec2} (hz : z ≠ 0) :
    HasFDerivAt (fun y : Vec2 ↦ (c / ‖y‖ ^ 3) • y)
      (c • (invCubeJacobianMatrix z).toEuclideanLin.toContinuousLinearMap) z := by
  refine (hasFDerivAt_invCubeForce_inner c hz).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
    LinearMap.coe_toContinuousLinearMap', invCubeJacobianMatrix_mulVec hz, smul_sub, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma hasFDerivAt_invCubeForce_sub_right (c : ℝ) {x₀ x : Vec2} (hx : x ≠ x₀) :
    HasFDerivAt (fun y : Vec2 ↦ (c / ‖y - x₀‖ ^ 3) • (y - x₀))
      (c • (invCubeJacobianMatrix (x - x₀)).toEuclideanLin.toContinuousLinearMap) x := by
  have hsub : HasFDerivAt (fun y : Vec2 ↦ y - x₀) (ContinuousLinearMap.id ℝ Vec2) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hd : HasFDerivAt ((fun y : Vec2 ↦ (c / ‖y‖ ^ 3) • y) ∘ fun y : Vec2 ↦ y - x₀)
      (((c / ‖x - x₀‖ ^ 3) • ContinuousLinearMap.id ℝ Vec2 -
        ((3 * c / ‖x - x₀‖ ^ 5) • innerSL ℝ (x - x₀)).smulRight (x - x₀)).comp
        (ContinuousLinearMap.id ℝ Vec2)) x :=
    (hasFDerivAt_invCubeForce_inner c (sub_ne_zero.mpr hx)).comp x hsub
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
    LinearMap.coe_toContinuousLinearMap', invCubeJacobianMatrix_mulVec (sub_ne_zero.mpr hx),
    smul_sub, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1 <;> · congr 1; simp only [smul_eq_mul]; ring

private lemma hasFDerivAt_invCubeForce_sub_left (c : ℝ) {x₀ x : Vec2} (hx : x₀ ≠ x) :
    HasFDerivAt (fun y : Vec2 ↦ (c / ‖x₀ - y‖ ^ 3) • (x₀ - y))
      ((-c) • (invCubeJacobianMatrix (x₀ - x)).toEuclideanLin.toContinuousLinearMap) x := by
  have heq : (fun y : Vec2 ↦ (c / ‖x₀ - y‖ ^ 3) • (x₀ - y)) =
      fun y : Vec2 ↦ -((c / ‖y - x₀‖ ^ 3) • (y - x₀)) := by
    ext y
    rw [norm_sub_rev, ← neg_sub y x₀, smul_neg]
  rw [heq]
  have hd := (hasFDerivAt_invCubeForce_sub_right c hx.symm).neg
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  have hneg : x - x₀ = -(x₀ - x) := (neg_sub x₀ x).symm
  simp only [neg_apply, smul_apply, LinearMap.coe_toContinuousLinearMap', hneg,
    invCubeJacobianMatrix_neg, neg_smul]

/-- Analytic $2 \times 2$ Jacobian $\mathbb{J}_{ki}^D = \nabla_{\boldsymbol{x}_{D_k}}
\boldsymbol{f}_i$ of sheep $i$'s dynamics with respect to dog $k$'s position. -/
noncomputable def jacobianDog (kD : ℝ) (xSi xDk : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-kD) • invCubeJacobianMatrix (xSi - xDk)

theorem jacobianDog_def (kD : ℝ) (xSi xDk : Vec2) :
    jacobianDog kD xSi xDk = (-kD) • invCubeJacobianMatrix (xSi - xDk) := by rfl

/-- Analytic $2 \times 2$ Jacobian $\mathbb{J}_{ji}^S = \nabla_{\boldsymbol{x}_{S_j}}
\boldsymbol{f}_i$ of sheep $i$'s dynamics with respect to sheep $j$'s position. -/
noncomputable def jacobianSheep {n m : ℕ} (kS kG kD rS : ℝ) (j i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j = i then
    (-kG) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (∑ l : Fin n, if l = i then 0 else
        (-kS) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (kS * rS ^ 3) • invCubeJacobianMatrix (xS l - xS i)) +
      ∑ k : Fin m, kD • invCubeJacobianMatrix (xS i - xD k)
  else
    kS • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (kS * rS ^ 3) • invCubeJacobianMatrix (xS j - xS i)

theorem jacobianSheep_self {n m : ℕ} (kS kG kD rS : ℝ) (i : Fin n)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    jacobianSheep kS kG kD rS i i xS xD =
      (-kG) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (∑ l : Fin n, if l = i then 0 else
          (-kS) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (kS * rS ^ 3) • invCubeJacobianMatrix (xS l - xS i)) +
        ∑ k : Fin m, kD • invCubeJacobianMatrix (xS i - xD k) := by
  simp [jacobianSheep]

theorem jacobianSheep_of_ne {n m : ℕ} (kS kG kD rS : ℝ) {j i : Fin n} (hji : j ≠ i)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    jacobianSheep kS kG kD rS j i xS xD =
      kS • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (kS * rS ^ 3) • invCubeJacobianMatrix (xS j - xS i) := by
  simp [jacobianSheep, hji]

/-- Single-sheep, single-dog Jacobian $\mathbb{J}_{11}^S = \nabla_{\boldsymbol{x}_S}
\boldsymbol{f}(\boldsymbol{x}_S, \boldsymbol{x}_D)$. -/
noncomputable def singleJacobianSheep (kG kD : ℝ) (xS xD : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-kG) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + kD • invCubeJacobianMatrix (xS - xD)

theorem singleJacobianSheep_def (kG kD : ℝ) (xS xD : Vec2) :
    singleJacobianSheep kG kD xS xD =
      (-kG) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + kD • invCubeJacobianMatrix (xS - xD) := by rfl

/-- Single-sheep, single-dog Jacobian $\mathbb{J}_{11}^D = \nabla_{\boldsymbol{x}_D}
\boldsymbol{f}(\boldsymbol{x}_S, \boldsymbol{x}_D)$. -/
noncomputable def singleJacobianDog (kD : ℝ) (xS xD : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianDog kD xS xD

theorem singleJacobianDog_def (kD : ℝ) (xS xD : Vec2) :
    singleJacobianDog kD xS xD = jacobianDog kD xS xD := by rfl

/-- For `n = 1` and `m = 1`, `jacobianSheep` coincides with `singleJacobianSheep`. -/
theorem jacobianSheep_one_one (kS kG kD rS : ℝ) (xS : Fin 1 → Vec2) (xD : Fin 1 → Vec2) :
    jacobianSheep kS kG kD rS 0 0 xS xD = singleJacobianSheep kG kD (xS 0) (xD 0) := by
  simp [jacobianSheep_self, singleJacobianSheep_def]

private lemma hasFDerivAt_cohesionForce_right (kS rS : ℝ) {xSi xSj : Vec2} (hji : xSj ≠ xSi) :
    HasFDerivAt (fun y : Vec2 ↦ cohesionForce kS rS xSi y)
      ((kS • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (kS * rS ^ 3) • invCubeJacobianMatrix (xSj - xSi)).toEuclideanLin.toContinuousLinearMap)
      xSj := by
  have heq : (fun y : Vec2 ↦ cohesionForce kS rS xSi y) =
      fun y : Vec2 ↦ kS • (y - xSi) - ((kS * rS ^ 3) / ‖y - xSi‖ ^ 3) • (y - xSi) := by
    ext y
    simp only [cohesionForce_def, mul_sub, mul_one, sub_smul, mul_div_assoc]
  rw [heq]
  have h1 : HasFDerivAt (fun y : Vec2 ↦ kS • (y - xSi))
      (kS • ContinuousLinearMap.id ℝ Vec2) xSj :=
    ((hasFDerivAt_id xSj).sub_const xSi).const_smul kS
  have h2 := hasFDerivAt_invCubeForce_sub_right (kS * rS ^ 3) hji
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [map_sub, map_smul]

private lemma hasFDerivAt_cohesionForce_left (kS rS : ℝ) {xSi xSj : Vec2} (hji : xSj ≠ xSi) :
    HasFDerivAt (fun y : Vec2 ↦ cohesionForce kS rS y xSj)
      (((-kS) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (kS * rS ^ 3) • invCubeJacobianMatrix (xSj - xSi)).toEuclideanLin.toContinuousLinearMap)
      xSi := by
  have heq : (fun y : Vec2 ↦ cohesionForce kS rS y xSj) =
      fun y : Vec2 ↦ kS • (xSj - y) - ((kS * rS ^ 3) / ‖xSj - y‖ ^ 3) • (xSj - y) := by
    ext y
    simp only [cohesionForce_def, mul_sub, mul_one, sub_smul, mul_div_assoc]
  rw [heq]
  have h1 : HasFDerivAt (fun y : Vec2 ↦ kS • (xSj - y))
      (kS • (-ContinuousLinearMap.id ℝ Vec2)) xSi :=
    ((hasFDerivAt_id xSi).const_sub xSj).const_smul kS
  have h2 := hasFDerivAt_invCubeForce_sub_left (kS * rS ^ 3) hji
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [map_add, map_smul, sub_eq_add_neg, neg_smul]

/-- Fréchet derivative of `singleSheepField` with respect to the sheep position `xS`. -/
theorem hasFDerivAt_singleSheepField_sheep (kG kD : ℝ) (xG xS xD : Vec2) (hSD : xS ≠ xD) :
    HasFDerivAt (fun y : Vec2 ↦ singleSheepField kG kD xG y xD)
      ((singleJacobianSheep kG kD xS xD).toEuclideanLin.toContinuousLinearMap) xS := by
  have h1 : HasFDerivAt (fun y : Vec2 ↦ kG • (xG - y))
      (kG • (-ContinuousLinearMap.id ℝ Vec2)) xS :=
    ((hasFDerivAt_id xS).const_sub xG).const_smul kG
  have h2 := hasFDerivAt_invCubeForce_sub_right kD hSD
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [singleJacobianSheep_def, map_add, map_smul, neg_smul]

/-- Fréchet derivative of `singleSheepField` with respect to the dog position `xD`. -/
theorem hasFDerivAt_singleSheepField_dog (kG kD : ℝ) (xG xS xD : Vec2) (hSD : xS ≠ xD) :
    HasFDerivAt (fun y : Vec2 ↦ singleSheepField kG kD xG xS y)
      ((singleJacobianDog kD xS xD).toEuclideanLin.toContinuousLinearMap) xD := by
  have hd := hasFDerivAt_invCubeForce_sub_left kD hSD
  have htot := (hasFDerivAt_const (kG • (xG - xS)) xD).add hd
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [singleJacobianDog_def, jacobianDog_def, map_smul, neg_smul]

/-- Partial Fréchet derivative of `sheepField` for sheep `i` with respect to dog `k`'s
position `xD k`. -/
theorem hasFDerivAt_sheepField_dog {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (i : Fin n) (k : Fin m) (xS : Fin n → Vec2) (xD : Fin m → Vec2) (hSD : xS i ≠ xD k) :
    HasFDerivAt (fun y : Vec2 ↦ sheepField kS kG kD rS xG i xS (Function.update xD k y))
      ((jacobianDog kD (xS i) (xD k)).toEuclideanLin.toContinuousLinearMap) (xD k) := by
  have hsum : ∀ y : Vec2,
      (∑ l : Fin m, repulsionForce kD (xS i) (Function.update xD k y l)) =
        repulsionForce kD (xS i) y +
          ∑ l ∈ Finset.univ.erase k, repulsionForce kD (xS i) (xD l) := by
    intro y
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  let c₀ : Vec2 := (∑ j : Fin n, cohesionForce kS rS (xS i) (xS j)) + kG • (xG - xS i) +
    ∑ l ∈ Finset.univ.erase k, repulsionForce kD (xS i) (xD l)
  have heq : (fun y : Vec2 ↦ sheepField kS kG kD rS xG i xS (Function.update xD k y)) =
      fun y : Vec2 ↦ c₀ + repulsionForce kD (xS i) y := by
    ext y
    simp only [c₀, sheepField_def, hsum]
    abel_nf
  rw [heq]
  have hd := hasFDerivAt_invCubeForce_sub_left kD hSD
  have htot := (hasFDerivAt_const c₀ (xD k)).add hd
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [jacobianDog_def, map_smul, neg_smul]

private lemma hasFDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → Vec2 → Vec2} {f' : ι → Vec2 →L[ℝ] Vec2} {x : Vec2}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y : Vec2 ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : Vec2) x
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using HasFDerivAt.fun_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_vec2_add {f g : Vec2 → Vec2} {f' g' : Vec2 →L[ℝ] Vec2} {x : Vec2}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y : Vec2 ↦ f y + g y) (f' + g') x := by
  convert hf.add hg using 1

/-- Partial Fréchet derivative of `sheepField` for sheep `i` with respect to sheep `j`'s
position `xS j`. -/
theorem hasFDerivAt_sheepField_sheep {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (j i : Fin n) (xS : Fin n → Vec2) (xD : Fin m → Vec2)
    (hSS : ∀ l : Fin n, l ≠ i → xS l ≠ xS i) (hSD : ∀ k : Fin m, xS i ≠ xD k) :
    HasFDerivAt (fun y : Vec2 ↦ sheepField kS kG kD rS xG i (Function.update xS j y) xD)
      ((jacobianSheep kS kG kD rS j i xS xD).toEuclideanLin.toContinuousLinearMap) (xS j) := by
  by_cases hji : j = i
  · subst hji
    have heq : (fun y : Vec2 ↦ sheepField kS kG kD rS xG j (Function.update xS j y) xD) =
        fun y : Vec2 ↦
          (∑ l ∈ Finset.univ.erase j, cohesionForce kS rS y (xS l)) +
            kG • (xG - y) + ∑ k : Fin m, repulsionForce kD y (xD k) := by
      ext y
      simp only [sheepField_def, Function.update_self]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
        cohesionForce_self, zero_add]
      have hcongr : (∑ l ∈ Finset.univ.erase j,
          cohesionForce kS rS y (Function.update xS j y l)) =
          ∑ l ∈ Finset.univ.erase j, cohesionForce kS rS y (xS l) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hcongr]
    rw [heq]
    have h1 := hasFDerivAt_finset_sum (Finset.univ.erase j) fun l hl ↦
      hasFDerivAt_cohesionForce_left kS rS (hSS l (Finset.ne_of_mem_erase hl))
    have h2 : HasFDerivAt (fun y : Vec2 ↦ kG • (xG - y))
        (kG • (-ContinuousLinearMap.id ℝ Vec2)) (xS j) :=
      ((hasFDerivAt_id (xS j)).const_sub xG).const_smul kG
    have h3 := hasFDerivAt_finset_sum (Finset.univ : Finset (Fin m)) fun k _ ↦
      hasFDerivAt_invCubeForce_sub_right kD (hSD k)
    refine (hasFDerivAt_vec2_add (hasFDerivAt_vec2_add h1 h2) h3).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    have hsum_erase :
        (∑ l : Fin n, if l = j then (0 : Matrix (Fin 2) (Fin 2) ℝ) else
          (-kS) • 1 + (kS * rS ^ 3) • invCubeJacobianMatrix (xS l - xS j)) =
          ∑ l ∈ Finset.univ.erase j,
            ((-kS) • 1 + (kS * rS ^ 3) • invCubeJacobianMatrix (xS l - xS j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [ite_true, zero_add]
      exact Finset.sum_congr rfl fun l hl ↦ by simp only [Finset.ne_of_mem_erase hl, ite_false]
    rw [jacobianSheep_self, hsum_erase]
    simp only [add_apply, sum_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', map_add, map_sum, map_smul, neg_smul]
    rw [add_comm (∑ x ∈ Finset.univ.erase j, _)]
    simp
  · let c₀ : Vec2 := (∑ l ∈ Finset.univ.erase j, cohesionForce kS rS (xS i) (xS l)) +
      kG • (xG - xS i) + ∑ k : Fin m, repulsionForce kD (xS i) (xD k)
    have heq : (fun y : Vec2 ↦ sheepField kS kG kD rS xG i (Function.update xS j y) xD) =
        fun y : Vec2 ↦ c₀ + cohesionForce kS rS (xS i) y := by
      ext y
      simp only [c₀, sheepField_def, Function.update_of_ne (Ne.symm hji)]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hcongr : (∑ l ∈ Finset.univ.erase j,
          cohesionForce kS rS (xS i) (Function.update xS j y l)) =
          ∑ l ∈ Finset.univ.erase j, cohesionForce kS rS (xS i) (xS l) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hcongr]
      abel_nf
    rw [heq]
    have htot := (hasFDerivAt_const c₀ (xS j)).add
      (hasFDerivAt_cohesionForce_right kS rS (hSS j hji))
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [jacobianSheep_of_ne kS kG kD rS hji]

/-- Forward invariance of the safe exterior $\mathcal{P}^c$ for all $n$ sheep trajectories
(Definition 1, initial condition $\boldsymbol{x}_{S_i}(0) \in \mathcal{P}^c$). -/
def IsProtectedZoneInvariant {n : ℕ} (xP : Vec2) (rP : ℝ) (xS : ℝ → Fin n → Vec2) : Prop :=
  (∀ i, xS 0 i ∈ protectedZoneCompl xP rP) →
    ∀ t : ℝ, 0 ≤ t → ∀ i, xS t i ∈ protectedZoneCompl xP rP

theorem isProtectedZoneInvariant_iff {n : ℕ} {xP : Vec2} {rP : ℝ}
    {xS : ℝ → Fin n → Vec2} :
    IsProtectedZoneInvariant xP rP xS ↔
      ((∀ i, xS 0 i ∈ protectedZoneCompl xP rP) →
        ∀ t : ℝ, 0 ≤ t → ∀ i, xS t i ∈ protectedZoneCompl xP rP) := by
  exact Iff.rfl

/-- Finite-time convergence of all $n$ sheep trajectories into $\mathcal{P}^c$
(Definition 1, recovery case $\boldsymbol{x}_S^{all}(0) \notin \mathcal{P}^c$). -/
def IsFiniteTimeHerded {n : ℕ} (xP : Vec2) (rP : ℝ) (xS : ℝ → Fin n → Vec2) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ i, xS t i ∈ protectedZoneCompl xP rP

theorem isFiniteTimeHerded_iff {n : ℕ} {xP : Vec2} {rP : ℝ} {xS : ℝ → Fin n → Vec2} :
    IsFiniteTimeHerded xP rP xS ↔
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ i, xS t i ∈ protectedZoneCompl xP rP := by
  exact Iff.rfl

/-- Any trajectory remaining in $\mathcal{P}^c$ for all $t \ge 0$ satisfies `IsFiniteTimeHerded`
with horizon $T = 0$. -/
theorem isFiniteTimeHerded_of_mem_compl {n : ℕ} {xP : Vec2} {rP : ℝ}
    {xS : ℝ → Fin n → Vec2}
    (h : ∀ t : ℝ, 0 ≤ t → ∀ i, xS t i ∈ protectedZoneCompl xP rP) :
    IsFiniteTimeHerded xP rP xS := by
  rw [isFiniteTimeHerded_iff]
  exact ⟨0, le_rfl, h⟩

/-- Concrete non-vacuity witness for `IsFiniteTimeHerded` in the recovery regime
($\boldsymbol{x}_S(0) \in \mathcal{P}$, entering $\mathcal{P}^c$ for $t \ge 2$). -/
theorem isFiniteTimeHerded_recovery_witness :
    let xP : Vec2 := 0
    let rP : ℝ := 1
    let xS : ℝ → Fin 1 → Vec2 := fun t _ ↦ WithLp.toLp 2 ![t, 0]
    xS 0 0 ∈ protectedZone xP rP ∧ IsFiniteTimeHerded xP rP xS := by
  intro xP rP xS
  have hnorm : ∀ t : ℝ, ‖xS t 0 - xP‖ = |t| := by
    intro t
    have hsub : xS t 0 - xP = WithLp.toLp 2 ![t, 0] := by
      ext j
      fin_cases j <;> simp [xS, xP]
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  refine ⟨?_, ⟨2, by norm_num, fun t ht i ↦ ?_⟩⟩
  · rw [mem_protectedZone_iff, hnorm 0]
    norm_num [rP]
  · fin_cases i
    rw [mem_protectedZoneCompl_iff, hnorm t]
    have habs : t ≤ |t| := le_abs_self t
    linarith

end Papers.arxiv_2204_10945
