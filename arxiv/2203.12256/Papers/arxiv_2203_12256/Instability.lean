module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12256.Attractivity
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Dynamics.Flow.UnstableStableNull
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Instability and Measure-Zero Basins of Undesired Equilibria (Corollary 2)

Formalization of Corollary 2 of A. Tayyebi and F. Dörfler, *Hybrid
Angle Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids*
(`arXiv:2203.12256v1`):

1. **Equilibrium linearization (`HybridGrid.fJacobianAtEq`, `HybridGrid.jacobianAtEq`,
   `HybridGrid.hasFDerivAt_vectorField_at_eq`)**:
   explicit Fréchet derivative $A = K^{-1} Df(x^\star)$ of `p.vectorField` at any lifted
   equilibrium $x^\star \in \Omega^\star_{\mathrm{lift}}$ with angle offsets
   $\delta_j^\star = \delta_{\mathrm{r}, j} + 2\pi k_j$ and signs $s_j = (-1)^{k_j}$.
2. **Symmetric Lyapunov form (`HybridGrid.lyapunovFormS`, `HybridGrid.isSymmetric_lyapunovFormS`,
   `HybridGrid.inner_lyapunovFormS_jacobianAtEq`,
   `HybridGrid.lyapunovForm_coercive_of_stabilityCond`,
   `HybridGrid.exists_inner_lyapunovFormS_pos_of_odd`)**:
   the diagonal symmetric operator $S = \mathrm{diag}(-s_j / \eta_j, -P)$ satisfies
   $\langle S A v, v \rangle = -\mathrm{quadDissipationExpr}$ and hence $c \|v\|^2 \le
   \langle S A v, v \rangle$ under `HasStabilityCond`, while every odd $k_{j_0}$ yields a
   strictly $S$-positive direction $v_0$ with $\langle S v_0, v_0 \rangle = 1/\eta_{j_0} > 0$.
3. **Lifted and manifold instability with measure-zero basins
   (`HybridGrid.not_lyapunovStable_of_mem_liftedUndesired`,
   `HybridGrid.measure_stableSet_eq_zero_of_mem_liftedUndesired`,
   `HybridGrid.volume_eq_zero_of_volume_preimage_projectState_eq_zero`,
   `HybridGrid.tendsto_lift_of_tendsto_projectState_equilibrium`,
   `HybridGrid.not_lyapunovStable_of_mem_undesiredEquilibriumSet`,
   `HybridGrid.measure_stableSet_eq_zero_of_mem_undesiredEquilibriumSet`,
   `HybridGrid.measure_union_undesiredEquilibriumSet_basins_eq_zero`,
   `HybridGrid.sampleTwoGridBalanced_undesired_instability`)**:
   combining `Dynamics.not_lyapunovStable_of_lyapunovForm` and
   `Dynamics.measure_stableSet_eq_zero_of_lyapunovForm` with chart measure pushforward from
   $\mathbb{M}^n \times \mathbb{R}^{10n + m}$ and continuous trajectory lifting yields Lyapunov
   instability and zero Lebesgue measure of the region of attraction of $\Omega^\star_{\mathrm{u}}$.

## Main declarations

* `HybridGrid.fJacobianAtEq`
* `HybridGrid.jacobianAtEq`
* `HybridGrid.hasFDerivAt_vectorField_at_eq`
* `HybridGrid.lyapunovFormS`
* `HybridGrid.isSymmetric_lyapunovFormS`
* `HybridGrid.inner_lyapunovFormS_jacobianAtEq`
* `HybridGrid.lyapunovForm_coercive_of_stabilityCond`
* `HybridGrid.exists_inner_lyapunovFormS_pos_of_odd`
* `HybridGrid.not_lyapunovStable_of_mem_liftedUndesired`
* `HybridGrid.measure_stableSet_eq_zero_of_mem_liftedUndesired`
* `HybridGrid.volume_eq_zero_of_volume_preimage_projectState_eq_zero`
* `HybridGrid.tendsto_lift_of_tendsto_projectState_equilibrium`
* `HybridGrid.not_lyapunovStable_of_mem_undesiredEquilibriumSet`
* `HybridGrid.measure_stableSet_eq_zero_of_mem_undesiredEquilibriumSet`
* `HybridGrid.measure_union_undesiredEquilibriumSet_basins_eq_zero`
* `HybridGrid.sampleTwoGridBalanced_undesired_instability`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`), Section III.B:
  - Corollary 2 (lines 668–671): instability and zero-Lebesgue-measure
    region of attraction of every equilibrium in $\Omega^\star_{\mathrm{u}}$.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_12256

open scoped Papers.arxiv_2203_12256

namespace HybridGrid

section EquilibriumJacobian

variable {n m : ℕ} (p : HybridGrid n m)

private noncomputable def coordCLM {n m : ℕ} (idx : FullIdx n m) : FullState n m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullIdx n m ↦ ℝ) idx).comp
    ((WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).toContinuousLinearEquiv :
      FullState n m →L[ℝ] (FullIdx n m → ℝ))

private lemma coordCLM_apply {n m : ℕ} (idx : FullIdx n m) (x : FullState n m) :
    coordCLM idx x = x idx := rfl

private lemma hasFDerivAt_deltaOf {n m : ℕ} (j : Fin n) (x : FullState n m) :
    HasFDerivAt (fun w : FullState n m ↦ deltaOf w j) (coordCLM (Sum.inl j)) x := by
  rw [show (fun w : FullState n m ↦ deltaOf w j) = coordCLM (Sum.inl j) from
    funext fun w ↦ deltaOf_eq w j]
  exact (coordCLM (Sum.inl j)).hasFDerivAt

private lemma hasFDerivAt_nonAngle {n m : ℕ} (g : NonAngleState n m → ℝ)
    (idx : NonAngleIdx n m) (hg : ∀ y, g y = y idx) (x : FullState n m) :
    HasFDerivAt (fun w : FullState n m ↦ g (nonAnglePart w))
      (coordCLM (Sum.inr idx)) x := by
  rw [show (fun w : FullState n m ↦ g (nonAnglePart w)) = coordCLM (Sum.inr idx) from
    funext fun w ↦ by rw [hg, nonAnglePart_apply, coordCLM_apply]]
  exact (coordCLM (Sum.inr idx)).hasFDerivAt

private lemma hasFDerivAt_gyro {n m : ℕ} (g : NonAngleState n m → Fin 2 → ℝ)
    (idxOf : Fin 2 → NonAngleIdx n m) (hg : ∀ y b, g y b = y (idxOf b))
    (j : Fin n) (a : Fin 2) (c : ℝ) (xStar : FullState n m) :
    HasFDerivAt (fun x : FullState n m ↦
        c * omegaGOf (nonAnglePart x) j *
          (J2 a 0 * g (nonAnglePart x) 0 + J2 a 1 * g (nonAnglePart x) 1))
      ((c * omegaGOf (nonAnglePart xStar) j) •
          (J2 a 0 • coordCLM (Sum.inr (idxOf 0)) + J2 a 1 • coordCLM (Sum.inr (idxOf 1))) +
        (J2 a 0 * g (nonAnglePart xStar) 0 + J2 a 1 * g (nonAnglePart xStar) 1) •
          (c • coordCLM (Sum.inr (.omegaG j)))) xStar :=
  (((hasFDerivAt_nonAngle _ (.omegaG j) (fun y ↦ omegaGOf_eq y j) xStar).const_mul c).mul
    (((hasFDerivAt_nonAngle _ (idxOf 0) (fun y ↦ hg y 0) xStar).const_mul (J2 a 0)).add
      ((hasFDerivAt_nonAngle _ (idxOf 1) (fun y ↦ hg y 1) xStar).const_mul (J2 a 1))))

/-- Linearization `Df(x^\star)` of `p.f` at an equilibrium `xStar ∈ p.liftedEquilibriumSet` with
angle signs `signVec j = (-1) ^ k_j`. -/
noncomputable def fJacobianAtEq (signVec : Fin n → ℝ) :
    FullState n m →L[ℝ] FullState n m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        let δ := deltaOf v
        let y := nonAnglePart v
        let iDcN := iDcNOf y
        let iDcG := iDcGOf y
        let vDc := vDcOf y
        let iFilt := iFiltOf y
        let vFilt := vFiltOf y
        let iGrid := iGridOf y
        let ω := omegaGOf y
        let Tm := TmOf y
        toFullState
          (fun j ↦ p.eta j * vDc j - (p.gamma j / 2) * signVec j * δ j - ω j)
          (mkNonAngle
            (fun k ↦ -((p.Bᵀ *ᵥ vDc) k) - p.Rdc k * iDcN k)
            (fun j ↦ -(p.kappaDc j * vDc j) - iDcG j)
            (fun j ↦ iDcG j + (p.B *ᵥ iDcN) j - p.Gdc j * vDc j -
              ((fun a ↦ δ j * (J2 *ᵥ modVec p j (p.deltaR j)) a) ⬝ᵥ p.iStar j) -
              (modVec p j (p.deltaR j) ⬝ᵥ iFilt j))
            (fun j a ↦ δ j * (J2 *ᵥ modVec p j (p.deltaR j)) a * p.vDcR j +
              modVec p j (p.deltaR j) a * vDc j -
              (p.R j * iFilt j a - p.L j * ω j * (J2 *ᵥ p.iStar j) a -
                p.L j * p.omegaR j * (J2 *ᵥ iFilt j) a) - vFilt j a)
            (fun j a ↦ iFilt j a -
              (p.G j * vFilt j a - p.C j * ω j * (J2 *ᵥ p.vStar j) a -
                p.C j * p.omegaR j * (J2 *ᵥ vFilt j) a) - iGrid j a)
            (fun j a ↦ vFilt j a -
              (p.Rg j * iGrid j a - p.Lg j * ω j * (J2 *ᵥ p.iGridStar j) a -
                p.Lg j * p.omegaR j * (J2 *ᵥ iGrid j) a) - psiVec p j a * ω j)
            (fun j ↦ Tm j - p.D j * ω j + (psiVec p j ⬝ᵥ iGrid j))
            (fun j ↦ -(p.kappaG j * ω j) - Tm j))
      map_add' := fun v₁ v₂ ↦ by
        ext idx
        rcases idx with j | idx
        · simp only [toFullState_apply_inl, PiLp.add_apply, deltaOf_add, nonAnglePart_add,
            vDcOf_add, omegaGOf_add]; ring
        · cases idx with
          | iDcN k =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← iDcNOf_eq, iDcNOf_mkNonAngle]
            simp only [Matrix.mulVec, dotProduct, vDcOf_eq, iDcNOf_eq, nonAnglePart_add,
              PiLp.add_apply, mul_add, Finset.sum_add_distrib]; ring
          | iDcG j =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← iDcGOf_eq, iDcGOf_mkNonAngle,
              nonAnglePart_add, vDcOf_add, iDcGOf_add]; ring
          | vDc j =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← vDcOf_eq, vDcOf_mkNonAngle]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaOf_add, iDcGOf_eq,
              iDcNOf_eq, vDcOf_eq, iFiltOf_eq, nonAnglePart_add, PiLp.add_apply, mul_add, add_mul,
              Finset.sum_add_distrib]; ring
          | iFilt j a =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← iFiltOf_eq, iFiltOf_mkNonAngle]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaOf_add, vDcOf_eq,
              iFiltOf_eq, omegaGOf_eq, vFiltOf_eq, nonAnglePart_add, PiLp.add_apply]; ring
          | vFilt j a =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← vFiltOf_eq, vFiltOf_mkNonAngle]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, iFiltOf_eq, vFiltOf_eq,
              omegaGOf_eq, iGridOf_eq, nonAnglePart_add, PiLp.add_apply]; ring
          | iGrid j a =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← iGridOf_eq, iGridOf_mkNonAngle]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vFiltOf_eq, iGridOf_eq,
              omegaGOf_eq, nonAnglePart_add, PiLp.add_apply]; ring
          | omegaG j =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← omegaGOf_eq, omegaGOf_mkNonAngle]
            simp only [dotProduct, Fin.sum_univ_two, TmOf_eq, omegaGOf_eq, iGridOf_eq,
              nonAnglePart_add, PiLp.add_apply]; ring
          | Tm j =>
            simp only [toFullState_apply_inr, PiLp.add_apply, ← TmOf_eq, TmOf_mkNonAngle,
              nonAnglePart_add, omegaGOf_add, TmOf_add]; ring
      map_smul' := fun r v ↦ by
        ext idx
        rcases idx with j | idx
        · simp only [toFullState_apply_inl, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
            deltaOf_smul, nonAnglePart_smul, vDcOf_eq, omegaGOf_eq]; ring
        · cases idx with
          | iDcN k =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← iDcNOf_eq,
              iDcNOf_mkNonAngle, smul_eq_mul]
            simp only [Matrix.mulVec, dotProduct, vDcOf_eq, iDcNOf_eq, nonAnglePart_smul,
              PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; ring
          | iDcG j =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← iDcGOf_eq,
              iDcGOf_mkNonAngle, smul_eq_mul]
            simp only [nonAnglePart_smul, PiLp.smul_apply, smul_eq_mul, vDcOf_eq, iDcGOf_eq]; ring
          | vDc j =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← vDcOf_eq,
              vDcOf_mkNonAngle, smul_eq_mul]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaOf_smul, iDcGOf_eq,
              iDcNOf_eq, vDcOf_eq, iFiltOf_eq, nonAnglePart_smul, PiLp.smul_apply, smul_eq_mul,
              mul_left_comm, ← Finset.mul_sum]; ring
          | iFilt j a =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← iFiltOf_eq,
              iFiltOf_mkNonAngle, smul_eq_mul]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaOf_smul, vDcOf_eq,
              iFiltOf_eq, omegaGOf_eq, vFiltOf_eq, nonAnglePart_smul, PiLp.smul_apply,
              smul_eq_mul]; ring
          | vFilt j a =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← vFiltOf_eq,
              vFiltOf_mkNonAngle, smul_eq_mul]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, iFiltOf_eq, vFiltOf_eq,
              omegaGOf_eq, iGridOf_eq, nonAnglePart_smul, PiLp.smul_apply, smul_eq_mul]; ring
          | iGrid j a =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← iGridOf_eq,
              iGridOf_mkNonAngle, smul_eq_mul]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vFiltOf_eq, iGridOf_eq,
              omegaGOf_eq, nonAnglePart_smul, PiLp.smul_apply, smul_eq_mul]; ring
          | omegaG j =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← omegaGOf_eq,
              omegaGOf_mkNonAngle, smul_eq_mul]
            simp only [dotProduct, Fin.sum_univ_two, TmOf_eq, omegaGOf_eq, iGridOf_eq,
              nonAnglePart_smul, PiLp.smul_apply, smul_eq_mul]; ring
          | Tm j =>
            simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply, ← TmOf_eq,
              TmOf_mkNonAngle, smul_eq_mul]
            simp only [nonAnglePart_smul, PiLp.smul_apply, smul_eq_mul, omegaGOf_eq, TmOf_eq]
            ring }

lemma fJacobianAtEq_apply_inl (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.fJacobianAtEq signVec v (Sum.inl j) =
      p.eta j * vDcOf (nonAnglePart v) j - (p.gamma j / 2) * signVec j * deltaOf v j -
        omegaGOf (nonAnglePart v) j := rfl

lemma fJacobianAtEq_apply_iDcN (signVec : Fin n → ℝ) (v : FullState n m) (k : Fin m) :
    p.fJacobianAtEq signVec v (Sum.inr (.iDcN k)) =
      -((p.Bᵀ *ᵥ vDcOf (nonAnglePart v)) k) - p.Rdc k * iDcNOf (nonAnglePart v) k := rfl

lemma fJacobianAtEq_apply_iDcG (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.fJacobianAtEq signVec v (Sum.inr (.iDcG j)) =
      -(p.kappaDc j * vDcOf (nonAnglePart v) j) - iDcGOf (nonAnglePart v) j := rfl

lemma fJacobianAtEq_apply_vDc (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.fJacobianAtEq signVec v (Sum.inr (.vDc j)) =
      iDcGOf (nonAnglePart v) j + (p.B *ᵥ iDcNOf (nonAnglePart v)) j -
        p.Gdc j * vDcOf (nonAnglePart v) j -
        ((fun a ↦ deltaOf v j * (J2 *ᵥ modVec p j (p.deltaR j)) a) ⬝ᵥ p.iStar j) -
        (modVec p j (p.deltaR j) ⬝ᵥ iFiltOf (nonAnglePart v) j) := rfl

lemma fJacobianAtEq_apply_iFilt (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n)
    (a : Fin 2) :
    p.fJacobianAtEq signVec v (Sum.inr (.iFilt j a)) =
      deltaOf v j * (J2 *ᵥ modVec p j (p.deltaR j)) a * p.vDcR j +
        modVec p j (p.deltaR j) a * vDcOf (nonAnglePart v) j -
        (p.R j * iFiltOf (nonAnglePart v) j a -
          p.L j * omegaGOf (nonAnglePart v) j * (J2 *ᵥ p.iStar j) a -
          p.L j * p.omegaR j * (J2 *ᵥ iFiltOf (nonAnglePart v) j) a) -
        vFiltOf (nonAnglePart v) j a := rfl

lemma fJacobianAtEq_apply_vFilt (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n)
    (a : Fin 2) :
    p.fJacobianAtEq signVec v (Sum.inr (.vFilt j a)) =
      iFiltOf (nonAnglePart v) j a -
        (p.G j * vFiltOf (nonAnglePart v) j a -
          p.C j * omegaGOf (nonAnglePart v) j * (J2 *ᵥ p.vStar j) a -
          p.C j * p.omegaR j * (J2 *ᵥ vFiltOf (nonAnglePart v) j) a) -
        iGridOf (nonAnglePart v) j a := rfl

lemma fJacobianAtEq_apply_iGrid (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n)
    (a : Fin 2) :
    p.fJacobianAtEq signVec v (Sum.inr (.iGrid j a)) =
      vFiltOf (nonAnglePart v) j a -
        (p.Rg j * iGridOf (nonAnglePart v) j a -
          p.Lg j * omegaGOf (nonAnglePart v) j * (J2 *ᵥ p.iGridStar j) a -
          p.Lg j * p.omegaR j * (J2 *ᵥ iGridOf (nonAnglePart v) j) a) -
        psiVec p j a * omegaGOf (nonAnglePart v) j := rfl

lemma fJacobianAtEq_apply_omegaG (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.fJacobianAtEq signVec v (Sum.inr (.omegaG j)) =
      TmOf (nonAnglePart v) j - p.D j * omegaGOf (nonAnglePart v) j +
        (psiVec p j ⬝ᵥ iGridOf (nonAnglePart v) j) := rfl

lemma fJacobianAtEq_apply_Tm (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.fJacobianAtEq signVec v (Sum.inr (.Tm j)) =
      -(p.kappaG j * omegaGOf (nonAnglePart v) j) - TmOf (nonAnglePart v) j := rfl

/-- Full Jacobian `A = K^{-1} Df(x^\star)` of `p.vectorField` at an equilibrium `xStar`. -/
noncomputable def jacobianAtEq (signVec : Fin n → ℝ) :
    FullState n m →L[ℝ] FullState n m :=
  p.KInvCLM.comp (p.fJacobianAtEq signVec)

lemma jacobianAtEq_def (signVec : Fin n → ℝ) :
    p.jacobianAtEq signVec = p.KInvCLM.comp (p.fJacobianAtEq signVec) := rfl

lemma jacobianAtEq_apply_inl (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.jacobianAtEq signVec v (Sum.inl j) = p.fJacobianAtEq signVec v (Sum.inl j) := rfl

lemma jacobianAtEq_apply_iDcN (signVec : Fin n → ℝ) (v : FullState n m) (k : Fin m) :
    p.jacobianAtEq signVec v (Sum.inr (.iDcN k)) =
      (p.Ldc k)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.iDcN k)) := rfl

lemma jacobianAtEq_apply_iDcG (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.jacobianAtEq signVec v (Sum.inr (.iDcG j)) =
      (p.tauDc j)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.iDcG j)) := rfl

lemma jacobianAtEq_apply_vDc (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.jacobianAtEq signVec v (Sum.inr (.vDc j)) =
      (p.Cdc j)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.vDc j)) := rfl

lemma jacobianAtEq_apply_iFilt (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n)
    (a : Fin 2) :
    p.jacobianAtEq signVec v (Sum.inr (.iFilt j a)) =
      (p.L j)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.iFilt j a)) := rfl

lemma jacobianAtEq_apply_vFilt (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n)
    (a : Fin 2) :
    p.jacobianAtEq signVec v (Sum.inr (.vFilt j a)) =
      (p.C j)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.vFilt j a)) := rfl

lemma jacobianAtEq_apply_iGrid (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n)
    (a : Fin 2) :
    p.jacobianAtEq signVec v (Sum.inr (.iGrid j a)) =
      (p.Lg j)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.iGrid j a)) := rfl

lemma jacobianAtEq_apply_omegaG (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.jacobianAtEq signVec v (Sum.inr (.omegaG j)) =
      (p.J j)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.omegaG j)) := rfl

lemma jacobianAtEq_apply_Tm (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.jacobianAtEq signVec v (Sum.inr (.Tm j)) =
      (p.tauG j)⁻¹ * p.fJacobianAtEq signVec v (Sum.inr (.Tm j)) := rfl

private lemma hasFDerivAt_modVec {xStar : FullState n m} {k : Fin n → ℤ}
    (hk : ∀ j, deltaOf xStar j = p.deltaR j + (k j : ℝ) * (2 * Real.pi))
    (j : Fin n) (a : Fin 2) :
    HasFDerivAt (fun x : FullState n m ↦ modVec p j (deltaOf x j) a)
      ((J2 *ᵥ modVec p j (p.deltaR j)) a • coordCLM (Sum.inl j)) xStar := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · rw [show (fun x : FullState n m ↦ modVec p j (deltaOf x j) 0) =
        fun x ↦ p.mu j * Real.cos (deltaOf x j) from
      funext fun x ↦ by rw [modVec_apply, rotVec_zero_idx]]
    refine (((Real.hasDerivAt_cos (deltaOf xStar j)).comp_hasFDerivAt xStar
      (hasFDerivAt_deltaOf j xStar)).const_mul (p.mu j)).congr_fderiv ?_
    ext v
    rw [hk j]
    simp only [smul_apply, smul_eq_mul, coordCLM_apply, J2_mulVec_zero, modVec_apply,
      rotVec_one_idx, Real.sin_add_int_mul_two_pi]
    ring
  · rw [show (fun x : FullState n m ↦ modVec p j (deltaOf x j) 1) =
        fun x ↦ p.mu j * Real.sin (deltaOf x j) from
      funext fun x ↦ by rw [modVec_apply, rotVec_one_idx]]
    refine (((Real.hasDerivAt_sin (deltaOf xStar j)).comp_hasFDerivAt xStar
      (hasFDerivAt_deltaOf j xStar)).const_mul (p.mu j)).congr_fderiv ?_
    ext v
    rw [hk j]
    simp only [smul_apply, smul_eq_mul, coordCLM_apply, J2_mulVec_one, modVec_apply,
      rotVec_zero_idx, Real.cos_add_int_mul_two_pi]
    ring

/-- Fréchet differentiability of `p.vectorField` at any lifted equilibrium `xStar`, with exact
linearization `p.jacobianAtEq signVec`. -/
theorem hasFDerivAt_vectorField_at_eq {xStar : FullState n m} {k : Fin n → ℤ}
    {signVec : Fin n → ℝ}
    (hk : ∀ j, deltaOf xStar j = p.deltaR j + (k j : ℝ) * (2 * Real.pi))
    (hy : nonAnglePart xStar = p.refNonAngleEq)
    (hs : ∀ j, signVec j = (-1 : ℝ) ^ (k j)) :
    HasFDerivAt p.vectorField (p.jacobianAtEq signVec) xStar := by
  let e : (FullIdx n m → ℝ) ≃L[ℝ] FullState n m :=
    (WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).symm.toContinuousLinearEquiv
  have hf_coord : ∀ idx : FullIdx n m,
      HasFDerivAt (fun x : FullState n m ↦ p.f x idx)
        ((coordCLM idx).comp (p.fJacobianAtEq signVec)) xStar := by
    intro idx
    rcases idx with j | idx
    · rw [show (fun x : FullState n m ↦ p.f x (Sum.inl j)) =
          fun x ↦ p.omegaR j + p.eta j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
            p.gamma j * Real.sin ((deltaOf x j - p.deltaR j) / 2) -
            omegaGOf (nonAnglePart x) j from funext fun x ↦ p.f_apply_inl x j]
      have harg : HasFDerivAt (fun x : FullState n m ↦ (deltaOf x j - p.deltaR j) / 2)
          ((2 : ℝ)⁻¹ • coordCLM (Sum.inl j)) xStar := by
        simpa [div_eq_inv_mul] using ((hasFDerivAt_deltaOf j xStar).sub_const _).const_mul (2 : ℝ)⁻¹
      have hsin := ((Real.hasDerivAt_sin ((deltaOf xStar j - p.deltaR j) / 2)).comp_hasFDerivAt
        xStar harg).const_mul (p.gamma j)
      have hvdc := hasFDerivAt_nonAngle _ (.vDc j) (fun y ↦ vDcOf_eq y j) xStar
      have homg := hasFDerivAt_nonAngle _ (.omegaG j) (fun y ↦ omegaGOf_eq y j) xStar
      refine (((((hasFDerivAt_const (p.omegaR j) xStar).add
        ((hvdc.sub_const _).const_mul (p.eta j))).sub hsin).sub homg)).congr_fderiv ?_
      ext v
      have hcos : Real.cos ((deltaOf xStar j - p.deltaR j) / 2) = signVec j := by
        rw [hk j, show (p.deltaR j + (k j : ℝ) * (2 * Real.pi) - p.deltaR j) / 2 =
            (k j : ℝ) * Real.pi by ring, Real.cos_int_mul_pi, hs j]
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
        zero_apply, Function.comp_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hcos]
      simp only [coordCLM_apply, fJacobianAtEq_apply_inl, deltaOf_eq, vDcOf_eq, omegaGOf_eq,
        nonAnglePart_apply]
      ring
    · cases idx with
      | iDcN k' =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.iDcN k'))) =
            fun x ↦ -(∑ i : Fin n, p.Bᵀ k' i * vDcOf (nonAnglePart x) i) -
              p.Rdc k' * iDcNOf (nonAnglePart x) k' from funext fun x ↦ p.f_apply_iDcN x k']
        have hsum : HasFDerivAt
            (fun x : FullState n m ↦ ∑ i : Fin n, p.Bᵀ k' i * vDcOf (nonAnglePart x) i)
            (∑ i : Fin n, p.Bᵀ k' i • coordCLM (Sum.inr (.vDc i))) xStar :=
          HasFDerivAt.fun_sum fun i _ ↦
            (hasFDerivAt_nonAngle _ (.vDc i) (fun y ↦ vDcOf_eq y i) xStar).const_mul _
        have hidcn := hasFDerivAt_nonAngle _ (.iDcN k') (fun y ↦ iDcNOf_eq y k') xStar
        refine (hsum.neg.sub (hidcn.const_mul _)).congr_fderiv ?_
        ext v
        simp only [FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_sum, FunLike.coe_smul,
          ContinuousLinearMap.coe_comp, Function.comp_apply, Pi.sub_apply, Pi.neg_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordCLM_apply, fJacobianAtEq_apply_iDcN,
          Matrix.mulVec, dotProduct, vDcOf_eq, iDcNOf_eq, nonAnglePart_apply]
      | iDcG j =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.iDcG j))) =
            fun x ↦ p.iDcR j - p.kappaDc j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
              iDcGOf (nonAnglePart x) j from funext fun x ↦ p.f_apply_iDcG x j]
        have hvdc := hasFDerivAt_nonAngle _ (.vDc j) (fun y ↦ vDcOf_eq y j) xStar
        have hidcg := hasFDerivAt_nonAngle _ (.iDcG j) (fun y ↦ iDcGOf_eq y j) xStar
        refine (((hasFDerivAt_const (p.iDcR j) xStar).sub
          ((hvdc.sub_const _).const_mul (p.kappaDc j))).sub hidcg).congr_fderiv ?_
        ext v
        simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
          zero_apply, Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, coordCLM_apply, fJacobianAtEq_apply_iDcG, vDcOf_eq, iDcGOf_eq,
          nonAnglePart_apply]
        ring
      | vDc j =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.vDc j))) =
            fun x ↦ iDcGOf (nonAnglePart x) j +
              (∑ k' : Fin m, p.B j k' * iDcNOf (nonAnglePart x) k') -
              p.Gdc j * vDcOf (nonAnglePart x) j -
              (modVec p j (deltaOf x j) 0 * iFiltOf (nonAnglePart x) j 0 +
                modVec p j (deltaOf x j) 1 * iFiltOf (nonAnglePart x) j 1) from
          funext fun x ↦ by
            rw [p.f_apply_vDc x j, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two]]
        have hsum : HasFDerivAt
            (fun x : FullState n m ↦ ∑ k' : Fin m, p.B j k' * iDcNOf (nonAnglePart x) k')
            (∑ k' : Fin m, p.B j k' • coordCLM (Sum.inr (.iDcN k'))) xStar :=
          HasFDerivAt.fun_sum fun k' _ ↦
            (hasFDerivAt_nonAngle _ (.iDcN k') (fun y ↦ iDcNOf_eq y k') xStar).const_mul _
        have hm0 := (p.hasFDerivAt_modVec hk j 0).mul
          (hasFDerivAt_nonAngle _ (.iFilt j 0) (fun y ↦ iFiltOf_eq y j 0) xStar)
        have hm1 := (p.hasFDerivAt_modVec hk j 1).mul
          (hasFDerivAt_nonAngle _ (.iFilt j 1) (fun y ↦ iFiltOf_eq y j 1) xStar)
        have hidcg := hasFDerivAt_nonAngle _ (.iDcG j) (fun y ↦ iDcGOf_eq y j) xStar
        have hvdc := hasFDerivAt_nonAngle _ (.vDc j) (fun y ↦ vDcOf_eq y j) xStar
        refine (((hidcg.add hsum).sub (hvdc.const_mul (p.Gdc j))).sub (hm0.add hm1)).congr_fderiv
          ?_
        ext v
        have hmod : modVec p j (deltaOf xStar j) = modVec p j (p.deltaR j) := by
          rw [hk j, modVec_add_int_mul_two_pi]
        have hi0 : iFiltOf (nonAnglePart xStar) j 0 = p.iStar j 0 := by
          rw [hy, iFiltOf_refNonAngleEq, iStar_apply]
        have hi1 : iFiltOf (nonAnglePart xStar) j 1 = p.iStar j 1 := by
          rw [hy, iFiltOf_refNonAngleEq, iStar_apply]
        simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul,
          ContinuousLinearMap.coe_comp, Function.comp_apply, Pi.sub_apply, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordCLM_apply, fJacobianAtEq_apply_vDc,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hmod, hi0, hi1]
        simp only [deltaOf_eq, iDcGOf_eq, iDcNOf_eq, vDcOf_eq, iFiltOf_eq, nonAnglePart_apply]
        ring
      | iFilt j a =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.iFilt j a))) =
            fun x ↦ modVec p j (deltaOf x j) a * vDcOf (nonAnglePart x) j -
              (p.R j * iFiltOf (nonAnglePart x) j a -
                p.L j * omegaGOf (nonAnglePart x) j *
                  (J2 a 0 * iFiltOf (nonAnglePart x) j 0 +
                    J2 a 1 * iFiltOf (nonAnglePart x) j 1)) -
              vFiltOf (nonAnglePart x) j a from
          funext fun x ↦ by
            rw [p.f_apply_iFilt x j a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
        have hmv := (p.hasFDerivAt_modVec hk j a).mul
          (hasFDerivAt_nonAngle _ (.vDc j) (fun y ↦ vDcOf_eq y j) xStar)
        have hL := hasFDerivAt_gyro (fun y b ↦ iFiltOf y j b) (fun b ↦ .iFilt j b)
          (fun y b ↦ iFiltOf_eq y j b) j a (p.L j) xStar
        have hif := hasFDerivAt_nonAngle _ (.iFilt j a) (fun y ↦ iFiltOf_eq y j a) xStar
        have hvf := hasFDerivAt_nonAngle _ (.vFilt j a) (fun y ↦ vFiltOf_eq y j a) xStar
        refine ((hmv.sub ((hif.const_mul (p.R j)).sub hL)).sub hvf).congr_fderiv ?_
        ext v
        have hmod : modVec p j (deltaOf xStar j) a = modVec p j (p.deltaR j) a := by
          rw [hk j, modVec_add_int_mul_two_pi]
        have hvdc : vDcOf (nonAnglePart xStar) j = p.vDcR j := by rw [hy, vDcOf_refNonAngleEq]
        have homg : omegaGOf (nonAnglePart xStar) j = p.omegaR j := by
          rw [hy, omegaGOf_refNonAngleEq]
        have hi0 : iFiltOf (nonAnglePart xStar) j 0 = p.iStar j 0 := by
          rw [hy, iFiltOf_refNonAngleEq, iStar_apply]
        have hi1 : iFiltOf (nonAnglePart xStar) j 1 = p.iStar j 1 := by
          rw [hy, iFiltOf_refNonAngleEq, iStar_apply]
        simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
          Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          coordCLM_apply, fJacobianAtEq_apply_iFilt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hmod, hvdc, homg, hi0, hi1]
        simp only [deltaOf_eq, vDcOf_eq, iFiltOf_eq, omegaGOf_eq, vFiltOf_eq, nonAnglePart_apply]
        ring
      | vFilt j a =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.vFilt j a))) =
            fun x ↦ iFiltOf (nonAnglePart x) j a -
              (p.G j * vFiltOf (nonAnglePart x) j a -
                p.C j * omegaGOf (nonAnglePart x) j *
                  (J2 a 0 * vFiltOf (nonAnglePart x) j 0 +
                    J2 a 1 * vFiltOf (nonAnglePart x) j 1)) -
              iGridOf (nonAnglePart x) j a from
          funext fun x ↦ by
            rw [p.f_apply_vFilt x j a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
        have hC := hasFDerivAt_gyro (fun y b ↦ vFiltOf y j b) (fun b ↦ .vFilt j b)
          (fun y b ↦ vFiltOf_eq y j b) j a (p.C j) xStar
        have hif := hasFDerivAt_nonAngle _ (.iFilt j a) (fun y ↦ iFiltOf_eq y j a) xStar
        have hvf := hasFDerivAt_nonAngle _ (.vFilt j a) (fun y ↦ vFiltOf_eq y j a) xStar
        have hig := hasFDerivAt_nonAngle _ (.iGrid j a) (fun y ↦ iGridOf_eq y j a) xStar
        refine ((hif.sub ((hvf.const_mul (p.G j)).sub hC)).sub hig).congr_fderiv ?_
        ext v
        have homg : omegaGOf (nonAnglePart xStar) j = p.omegaR j := by
          rw [hy, omegaGOf_refNonAngleEq]
        have hv0 : vFiltOf (nonAnglePart xStar) j 0 = p.vStar j 0 := by
          rw [hy, vFiltOf_refNonAngleEq, vStar_apply]
        have hv1 : vFiltOf (nonAnglePart xStar) j 1 = p.vStar j 1 := by
          rw [hy, vFiltOf_refNonAngleEq, vStar_apply]
        simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
          Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          coordCLM_apply, fJacobianAtEq_apply_vFilt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [homg, hv0, hv1]
        simp only [iFiltOf_eq, vFiltOf_eq, omegaGOf_eq, iGridOf_eq, nonAnglePart_apply]
        ring
      | iGrid j a =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.iGrid j a))) =
            fun x ↦ vFiltOf (nonAnglePart x) j a -
              (p.Rg j * iGridOf (nonAnglePart x) j a -
                p.Lg j * omegaGOf (nonAnglePart x) j *
                  (J2 a 0 * iGridOf (nonAnglePart x) j 0 +
                    J2 a 1 * iGridOf (nonAnglePart x) j 1)) -
              psiVec p j a * omegaGOf (nonAnglePart x) j from
          funext fun x ↦ by
            rw [p.f_apply_iGrid x j a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
        have hLg := hasFDerivAt_gyro (fun y b ↦ iGridOf y j b) (fun b ↦ .iGrid j b)
          (fun y b ↦ iGridOf_eq y j b) j a (p.Lg j) xStar
        have hvf := hasFDerivAt_nonAngle _ (.vFilt j a) (fun y ↦ vFiltOf_eq y j a) xStar
        have hig := hasFDerivAt_nonAngle _ (.iGrid j a) (fun y ↦ iGridOf_eq y j a) xStar
        have homg := hasFDerivAt_nonAngle _ (.omegaG j) (fun y ↦ omegaGOf_eq y j) xStar
        refine ((hvf.sub ((hig.const_mul (p.Rg j)).sub hLg)).sub
          (homg.const_mul (psiVec p j a))).congr_fderiv ?_
        ext v
        have homg' : omegaGOf (nonAnglePart xStar) j = p.omegaR j := by
          rw [hy, omegaGOf_refNonAngleEq]
        have hg0 : iGridOf (nonAnglePart xStar) j 0 = p.iGridStar j 0 := by
          rw [hy, iGridOf_refNonAngleEq, iGridStar_apply]
        have hg1 : iGridOf (nonAnglePart xStar) j 1 = p.iGridStar j 1 := by
          rw [hy, iGridOf_refNonAngleEq, iGridStar_apply]
        simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
          Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          coordCLM_apply, fJacobianAtEq_apply_iGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [homg', hg0, hg1]
        simp only [vFiltOf_eq, iGridOf_eq, omegaGOf_eq, nonAnglePart_apply]
        ring
      | omegaG j =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.omegaG j))) =
            fun x ↦ TmOf (nonAnglePart x) j - p.Df j * omegaGOf (nonAnglePart x) j -
              p.Dd j * (omegaGOf (nonAnglePart x) j - p.omegaR j) +
              (psiVec p j 0 * iGridOf (nonAnglePart x) j 0 +
                psiVec p j 1 * iGridOf (nonAnglePart x) j 1) from
          funext fun x ↦ by rw [p.f_apply_omegaG x j, dotProduct, Fin.sum_univ_two]]
        have htm := hasFDerivAt_nonAngle _ (.Tm j) (fun y ↦ TmOf_eq y j) xStar
        have homg := hasFDerivAt_nonAngle _ (.omegaG j) (fun y ↦ omegaGOf_eq y j) xStar
        have hg0 := hasFDerivAt_nonAngle _ (.iGrid j 0) (fun y ↦ iGridOf_eq y j 0) xStar
        have hg1 := hasFDerivAt_nonAngle _ (.iGrid j 1) (fun y ↦ iGridOf_eq y j 1) xStar
        refine (((htm.sub (homg.const_mul (p.Df j))).sub
          ((homg.sub_const _).const_mul (p.Dd j))).add
          ((hg0.const_mul _).add (hg1.const_mul _))).congr_fderiv ?_
        ext v
        simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
          Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          coordCLM_apply, fJacobianAtEq_apply_omegaG, dotProduct, Fin.sum_univ_two, p.D_def j,
          TmOf_eq, omegaGOf_eq, iGridOf_eq, nonAnglePart_apply]
        ring
      | Tm j =>
        rw [show (fun x : FullState n m ↦ p.f x (Sum.inr (.Tm j))) =
            fun x ↦ p.Tr j - p.kappaG j * (omegaGOf (nonAnglePart x) j - p.omegaR j) -
              TmOf (nonAnglePart x) j from funext fun x ↦ p.f_apply_Tm x j]
        have homg := hasFDerivAt_nonAngle _ (.omegaG j) (fun y ↦ omegaGOf_eq y j) xStar
        have htm := hasFDerivAt_nonAngle _ (.Tm j) (fun y ↦ TmOf_eq y j) xStar
        refine (((hasFDerivAt_const (p.Tr j) xStar).sub
          ((homg.sub_const _).const_mul (p.kappaG j))).sub htm).congr_fderiv ?_
        ext v
        simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
          zero_apply, Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, coordCLM_apply, fJacobianAtEq_apply_Tm, omegaGOf_eq, TmOf_eq,
          nonAnglePart_apply]
        ring
  have hf_pi : HasFDerivAt (fun x : FullState n m ↦ fun idx : FullIdx n m ↦ p.f x idx)
      ((e.symm : FullState n m →L[ℝ] (FullIdx n m → ℝ)).comp (p.fJacobianAtEq signVec)) xStar :=
    hasFDerivAt_pi'.mpr fun idx ↦ hf_coord idx
  have hf_full : HasFDerivAt p.f (p.fJacobianAtEq signVec) xStar :=
    (((e : (FullIdx n m → ℝ) →L[ℝ] FullState n m).hasFDerivAt.comp xStar hf_pi).congr_fderiv
      (by ext v idx; rfl)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ext idx; rfl)
  rw [show p.vectorField = fun x ↦ p.KInvCLM (p.f x) from funext p.vectorField_def]
  exact p.KInvCLM.hasFDerivAt.comp xStar hf_full

end EquilibriumJacobian

section LyapunovFormAndInertia

variable {n m : ℕ} (p : HybridGrid n m)

/-- Diagonal symmetric Lyapunov form `S = diag(-signVec_j / η_j, -P)` on `FullState n m` for
an equilibrium with angle signs `signVec_j ∈ {-1, 1}`. -/
noncomputable def lyapunovFormS (signVec : Fin n → ℝ) : FullState n m →L[ℝ] FullState n m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toFullState
        (fun j ↦ -(signVec j / p.eta j) * deltaOf v j)
        (WithLp.toLp 2 fun idx ↦ -p.pWeight idx * nonAnglePart v idx)
      map_add' := fun v₁ v₂ ↦ by
        ext idx
        rcases idx with j | idx
        · simp only [toFullState_apply_inl, PiLp.add_apply, deltaOf_add]; ring
        · simp only [toFullState_apply_inr, PiLp.add_apply, nonAnglePart_add]; ring
      map_smul' := fun r v ↦ by
        ext idx
        rcases idx with j | idx
        · simp only [toFullState_apply_inl, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
            deltaOf_smul]; ring
        · simp only [toFullState_apply_inr, RingHom.id_apply, PiLp.smul_apply,
            nonAnglePart_smul, smul_eq_mul]; ring }

lemma lyapunovFormS_apply_inl (signVec : Fin n → ℝ) (v : FullState n m) (j : Fin n) :
    p.lyapunovFormS signVec v (Sum.inl j) = -(signVec j / p.eta j) * deltaOf v j := rfl

lemma lyapunovFormS_apply_inr (signVec : Fin n → ℝ) (v : FullState n m) (idx : NonAngleIdx n m) :
    p.lyapunovFormS signVec v (Sum.inr idx) = -p.pWeight idx * nonAnglePart v idx := rfl

/-- `p.lyapunovFormS signVec` is symmetric with respect to the Euclidean inner product. -/
theorem isSymmetric_lyapunovFormS (signVec : Fin n → ℝ) :
    ((p.lyapunovFormS signVec : FullState n m →L[ℝ] FullState n m) :
      FullState n m →ₗ[ℝ] FullState n m).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rcases idx with j | idx
  · simp only [ContinuousLinearMap.coe_coe, RCLike.inner_apply, conj_trivial,
      lyapunovFormS_apply_inl, deltaOf_eq]; ring
  · simp only [ContinuousLinearMap.coe_coe, RCLike.inner_apply, conj_trivial,
      lyapunovFormS_apply_inr, nonAnglePart_apply]; ring

/-- Exact quadratic identity `⟪S (A v), v⟫_ℝ = -quadDissipationExpr` at any equilibrium with
`signVec j ^ 2 = 1`. -/
theorem inner_lyapunovFormS_jacobianAtEq (signVec : Fin n → ℝ)
    (hsq : ∀ j, signVec j ^ 2 = 1) (v : FullState n m) :
    ⟪p.lyapunovFormS signVec (p.jacobianAtEq signVec v), v⟫_ℝ =
      -p.quadDissipationExpr
        (fun j ↦ (signVec j / 2) * deltaOf v j)
        (fun j a ↦ deltaOf v j * (J2 *ᵥ modVec p j (p.deltaR j)) a)
        (nonAnglePart v) := by
  let s : Fin n → ℝ := fun j ↦ (signVec j / 2) * deltaOf v j
  let eMod : Fin n → Fin 2 → ℝ := fun j a ↦ deltaOf v j * (J2 *ᵥ modVec p j (p.deltaR j)) a
  let y := nonAnglePart v
  let g : NonAngleIdx n m → ℝ := fun idx ↦
    y idx * (p.lyapunovFormS signVec (p.jacobianAtEq signVec v)) (Sum.inr idx)
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have hsum_inr : (∑ idx : NonAngleIdx n m,
      ⟪(p.lyapunovFormS signVec (p.jacobianAtEq signVec v)) (Sum.inr idx),
        v (Sum.inr idx)⟫_ℝ) = ∑ idx : NonAngleIdx n m, g idx :=
    Finset.sum_congr rfl fun idx _ ↦ by
      simp only [g, RCLike.inner_apply, conj_trivial, nonAnglePart_apply, y]
  rw [hsum_inr, sum_nonAngleIdx_eq g]
  have h_inl : (∑ j : Fin n,
      ⟪(p.lyapunovFormS signVec (p.jacobianAtEq signVec v)) (Sum.inl j), v (Sum.inl j)⟫_ℝ) =
      -(∑ j : Fin n, s j * (2 * vDcOf y j - (2 / p.eta j) * p.gamma j * s j -
        (2 / p.eta j) * omegaGOf y j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, lyapunovFormS_apply_inl, deltaOf_eq,
      jacobianAtEq_apply_inl, fJacobianAtEq_apply_inl, s, y]
    have hη := (p.heta j).ne'; field_simp
  have h_iDcN : (∑ k : Fin m, g (.iDcN k)) =
      (∑ k : Fin m, iDcNOf y k * (p.Bᵀ *ᵥ vDcOf y) k) +
        ∑ k : Fin m, p.Rdc k * (iDcNOf y k) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_iDcN,
      jacobianAtEq_apply_iDcN, fJacobianAtEq_apply_iDcN, Matrix.mulVec, dotProduct,
      vDcOf_eq, iDcNOf_eq, y]
    have hL := (p.hLdc k).ne'; field_simp; ring
  have h_iDcG : (∑ j : Fin n, g (.iDcG j)) =
      (∑ j : Fin n, iDcGOf y j * vDcOf y j) + ∑ j : Fin n, (iDcGOf y j) ^ 2 / p.kappaDc j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_iDcG,
      jacobianAtEq_apply_iDcG, fJacobianAtEq_apply_iDcG, vDcOf_eq, iDcGOf_eq, y]
    have ht := (p.htauDc j).ne'; have hk := (p.hkappaDc j).ne'; field_simp; ring
  have h_vDc : (∑ j : Fin n, g (.vDc j)) =
      -(∑ j : Fin n, vDcOf y j * iDcGOf y j) - (∑ j : Fin n, vDcOf y j * (p.B *ᵥ iDcNOf y) j) +
        (∑ j : Fin n, p.Gdc j * (vDcOf y j) ^ 2) +
        (∑ j : Fin n, vDcOf y j * (eMod j ⬝ᵥ p.iStar j)) +
        ∑ j : Fin n, vDcOf y j * (modVec p j (p.deltaR j) ⬝ᵥ iFiltOf y j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_vDc, jacobianAtEq_apply_vDc,
      fJacobianAtEq_apply_vDc, Matrix.mulVec, dotProduct, Fin.sum_univ_two, iDcGOf_eq, iDcNOf_eq,
      vDcOf_eq, iFiltOf_eq, eMod, y]
    have hC := (p.hCdc j).ne'; field_simp; ring
  have h_iFilt : (∑ j : Fin n, ∑ a : Fin 2, g (.iFilt j a)) =
      -(∑ j : Fin n, (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j) -
        (∑ j : Fin n, vDcOf y j * (modVec p j (p.deltaR j) ⬝ᵥ iFiltOf y j)) +
        (∑ j : Fin n, p.R j * vec2SqNorm (iFiltOf y j)) -
        (∑ j : Fin n, p.L j * omegaGOf y j * (iFiltOf y j ⬝ᵥ (J2 *ᵥ p.iStar j))) +
        ∑ j : Fin n, iFiltOf y j ⬝ᵥ vFiltOf y j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hJ := dotProduct_J2_mulVec (iFiltOf y j)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, iFiltOf_eq, nonAnglePart_apply, y]
      at hJ
    rw [Fin.sum_univ_two]
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_iFilt,
      jacobianAtEq_apply_iFilt, fJacobianAtEq_apply_iFilt, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, vDcOf_eq, iFiltOf_eq, omegaGOf_eq, vFiltOf_eq, vec2SqNorm_apply, eMod, y]
    have hL := (p.hL j).ne'; field_simp
    linear_combination -(p.L j * p.omegaR j) * hJ
  have h_vFilt : (∑ j : Fin n, ∑ a : Fin 2, g (.vFilt j a)) =
      -(∑ j : Fin n, iFiltOf y j ⬝ᵥ vFiltOf y j) +
        (∑ j : Fin n, p.G j * vec2SqNorm (vFiltOf y j)) -
        (∑ j : Fin n, p.C j * omegaGOf y j * (vFiltOf y j ⬝ᵥ (J2 *ᵥ p.vStar j))) +
        ∑ j : Fin n, vFiltOf y j ⬝ᵥ iGridOf y j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hJ := dotProduct_J2_mulVec (vFiltOf y j)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vFiltOf_eq, nonAnglePart_apply, y]
      at hJ
    rw [Fin.sum_univ_two]
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_vFilt,
      jacobianAtEq_apply_vFilt, fJacobianAtEq_apply_vFilt, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, iFiltOf_eq, vFiltOf_eq, omegaGOf_eq, iGridOf_eq, vec2SqNorm_apply, y]
    have hC := (p.hC j).ne'; field_simp
    linear_combination -(p.C j * p.omegaR j) * hJ
  have h_iGrid : (∑ j : Fin n, ∑ a : Fin 2, g (.iGrid j a)) =
      -(∑ j : Fin n, vFiltOf y j ⬝ᵥ iGridOf y j) +
        (∑ j : Fin n, p.Rg j * vec2SqNorm (iGridOf y j)) -
        (∑ j : Fin n, p.Lg j * omegaGOf y j * (iGridOf y j ⬝ᵥ (J2 *ᵥ p.iGridStar j))) +
        ∑ j : Fin n, (psiVec p j ⬝ᵥ iGridOf y j) * omegaGOf y j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hJ := dotProduct_J2_mulVec (iGridOf y j)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, iGridOf_eq, nonAnglePart_apply, y]
      at hJ
    rw [Fin.sum_univ_two]
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_iGrid,
      jacobianAtEq_apply_iGrid, fJacobianAtEq_apply_iGrid, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, vFiltOf_eq, iGridOf_eq, omegaGOf_eq, vec2SqNorm_apply, y]
    have hLg := (p.hLg j).ne'; field_simp
    linear_combination -(p.Lg j * p.omegaR j) * hJ
  have h_omegaG : (∑ j : Fin n, g (.omegaG j)) =
      -(∑ j : Fin n, omegaGOf y j * TmOf y j) + (∑ j : Fin n, p.D j * (omegaGOf y j) ^ 2) -
        ∑ j : Fin n, (psiVec p j ⬝ᵥ iGridOf y j) * omegaGOf y j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_omegaG,
      jacobianAtEq_apply_omegaG, fJacobianAtEq_apply_omegaG, dotProduct, Fin.sum_univ_two, TmOf_eq,
      omegaGOf_eq, iGridOf_eq, y]
    have hJ := (p.hJ j).ne'; field_simp; ring
  have h_Tm : (∑ j : Fin n, g (.Tm j)) =
      (∑ j : Fin n, TmOf y j * omegaGOf y j) + ∑ j : Fin n, (TmOf y j) ^ 2 / p.kappaG j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, lyapunovFormS_apply_inr, nonAnglePart_apply, pWeight_Tm, jacobianAtEq_apply_Tm,
      fJacobianAtEq_apply_Tm, omegaGOf_eq, TmOf_eq, y]
    have ht := (p.htauG j).ne'; have hk := (p.hkappaG j).ne'; field_simp; ring
  have hB_cancel :
      (∑ k : Fin m, iDcNOf y k * (p.Bᵀ *ᵥ vDcOf y) k) -
        ∑ j : Fin n, vDcOf y j * (p.B *ᵥ iDcNOf y) j = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have heq : (∑ j : Fin n, ∑ k : Fin m, iDcNOf y k * (p.B j k * vDcOf y j)) =
        ∑ j : Fin n, ∑ k : Fin m, vDcOf y j * (p.B j k * iDcNOf y k) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hiDc_comm :
      (∑ j : Fin n, iDcGOf y j * vDcOf y j) - ∑ j : Fin n, vDcOf y j * iDcGOf y j = 0 := by
    have : (∑ j : Fin n, iDcGOf y j * vDcOf y j) = ∑ j : Fin n, vDcOf y j * iDcGOf y j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  have hTm_comm :
      -(∑ j : Fin n, omegaGOf y j * TmOf y j) + ∑ j : Fin n, TmOf y j * omegaGOf y j = 0 := by
    have : (∑ j : Fin n, omegaGOf y j * TmOf y j) = ∑ j : Fin n, TmOf y j * omegaGOf y j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  have _ := hsq
  rw [h_inl, h_iDcN, h_iDcG, h_vDc, h_iFilt, h_vFilt, h_iGrid, h_omegaG, h_Tm,
    quadDissipationExpr_def]
  linarith [hB_cancel, hiDc_comm, hTm_comm]

/-- Coercivity `c * ‖v‖^2 ≤ ⟪S (A v), v⟫_ℝ` of the Lyapunov form `(S, A)` under
`p.HasStabilityCond` whenever `∀ j, signVec j ^ 2 = 1`. -/
theorem lyapunovForm_coercive_of_stabilityCond
    (hstab : p.HasStabilityCond) (signVec : Fin n → ℝ) (hsq : ∀ j, signVec j ^ 2 = 1) :
    ∃ c > (0 : ℝ), ∀ v : FullState n m,
      c * ‖v‖ ^ 2 ≤ ⟪p.lyapunovFormS signVec (p.jacobianAtEq signVec v), v⟫_ℝ := by
  obtain ⟨c1, c2, _, hc2, hquad⟩ := p.abstractDissipation_le hstab
  refine ⟨min (c1 / 4) c2, lt_min (by positivity) hc2, fun v ↦ ?_⟩
  let s : Fin n → ℝ := fun j ↦ (signVec j / 2) * deltaOf v j
  let eMod : Fin n → Fin 2 → ℝ := fun j a ↦ deltaOf v j * (J2 *ᵥ modVec p j (p.deltaR j)) a
  have heMod : ∀ j : Fin n, vec2SqNorm (eMod j) = 4 * p.mu j ^ 2 * (s j) ^ 2 := fun j ↦ by
    have hnorm : vec2SqNorm (eMod j) =
        (deltaOf v j) ^ 2 * vec2SqNorm (J2 *ᵥ modVec p j (p.deltaR j)) := by
      simp only [vec2SqNorm_apply, eMod]; ring
    have hmod : vec2SqNorm (modVec p j (p.deltaR j)) = p.mu j ^ 2 := by
      simp only [vec2SqNorm_apply, modVec_apply, rotVec_zero_idx, rotVec_one_idx]
      linear_combination p.mu j ^ 2 * Real.cos_sq_add_sin_sq (p.deltaR j)
    rw [hnorm, vec2SqNorm_J2_mulVec, hmod]
    linear_combination -(p.mu j ^ 2 * (deltaOf v j) ^ 2) * hsq j
  have hq := hquad s eMod (nonAnglePart v) heMod
  have hs_sum : (∑ j : Fin n, (s j) ^ 2) = (1 / 4 : ℝ) * ∑ j : Fin n, (deltaOf v j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination ((deltaOf v j) ^ 2 / 4) * hsq j
  have hnorm_v : ‖v‖ ^ 2 = (∑ j : Fin n, (deltaOf v j) ^ 2) + ‖nonAnglePart v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, deltaOf_eq]
    · rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, nonAnglePart_apply]
  rw [p.inner_lyapunovFormS_jacobianAtEq signVec hsq v, hnorm_v, mul_add]
  have h1 : min (c1 / 4) c2 * ∑ j : Fin n, (deltaOf v j) ^ 2 ≤ c1 * ∑ j : Fin n, (s j) ^ 2 := by
    rw [hs_sum]
    have hsum0 : 0 ≤ ∑ j : Fin n, (deltaOf v j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [min_le_left (c1 / 4) c2]
  have h2 : min (c1 / 4) c2 * ‖nonAnglePart v‖ ^ 2 ≤ c2 * ‖nonAnglePart v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith

/-- Whenever an equilibrium angle offset `k j₀` is odd, the `j₀`-th angle basis vector satisfies
`0 < ⟪S v₀, v₀⟫_ℝ = 1 / η_{j₀}`. -/
theorem exists_inner_lyapunovFormS_pos_of_odd
    {k : Fin n → ℤ} {signVec : Fin n → ℝ} (hs : ∀ j, signVec j = (-1 : ℝ) ^ (k j))
    {j₀ : Fin n} (hj₀ : Odd (k j₀)) :
    ∃ v₀ : FullState n m, 0 < ⟪p.lyapunovFormS signVec v₀, v₀⟫_ℝ := by
  let v₀ : FullState n m := toFullState (fun j ↦ if j = j₀ then (1 : ℝ) else 0) 0
  refine ⟨v₀, ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have hinr : (∑ idx : NonAngleIdx n m,
      ⟪p.lyapunovFormS signVec v₀ (Sum.inr idx), v₀ (Sum.inr idx)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun idx _ ↦ by simp [v₀, toFullState_apply_inr]
  have hinl : (∑ j : Fin n, ⟪p.lyapunovFormS signVec v₀ (Sum.inl j), v₀ (Sum.inl j)⟫_ℝ) =
      1 / p.eta j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp only [RCLike.inner_apply, conj_trivial, lyapunovFormS_apply_inl, v₀,
        deltaOf_toFullState, toFullState_apply_inl, ↓reduceIte, hs j₀, hj₀.neg_one_zpow]
      ring
    · intro j _ hne; simp [v₀, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  rw [hinl, hinr, add_zero]
  exact div_pos one_pos (p.heta j₀)

end LyapunovFormAndInertia

section LiftedInstability

variable {n m : ℕ} (p : HybridGrid n m)

private lemma exists_odd_sign_of_mem_liftedUndesired
    {xStar : FullState n m} (hx : xStar ∈ p.liftedEquilibriumSet)
    (hu : projectState xStar ∈ p.undesiredEquilibriumSet) :
    ∃ (k : Fin n → ℤ) (j₀ : Fin n),
      (∀ j, deltaOf xStar j = p.deltaR j + (k j : ℝ) * (2 * Real.pi)) ∧ Odd (k j₀) := by
  choose k hk using hx.1
  obtain ⟨j₀, k₀, hk₀, hk₀_odd⟩ := (p.mem_undesiredEquilibriumSet_iff_exists_odd hx).mp hu
  have hkj : k j₀ = k₀ := by
    have h2 : ((k j₀ : ℝ) - (k₀ : ℝ)) * (2 * Real.pi) = 0 := by linarith [hk j₀, hk₀]
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (by positivity))
  exact ⟨k, j₀, hk, hkj ▸ hk₀_odd⟩

private lemma exists_lyapunovForm_of_mem_liftedUndesired
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {xStar : FullState n m} (hx : xStar ∈ p.liftedEquilibriumSet)
    (hu : projectState xStar ∈ p.undesiredEquilibriumSet) :
    ∃ (signVec : Fin n → ℝ) (c : ℝ),
      p.vectorField xStar = 0 ∧
      HasFDerivAt p.vectorField (p.jacobianAtEq signVec) xStar ∧
      ((p.lyapunovFormS signVec : FullState n m →L[ℝ] FullState n m) :
        FullState n m →ₗ[ℝ] FullState n m).IsSymmetric ∧
      0 < c ∧
      (∀ v : FullState n m,
        c * ‖v‖ ^ 2 ≤ ⟪p.lyapunovFormS signVec (p.jacobianAtEq signVec v), v⟫_ℝ) ∧
      (∃ v₀ : FullState n m, 0 < ⟪p.lyapunovFormS signVec v₀, v₀⟫_ℝ) := by
  obtain ⟨k, j₀, hk, hk_odd⟩ := p.exists_odd_sign_of_mem_liftedUndesired hx hu
  let signVec : Fin n → ℝ := fun j ↦ (-1 : ℝ) ^ (k j)
  have hsq : ∀ j, signVec j ^ 2 = 1 := fun j ↦ by
    dsimp only [signVec]
    rw [← zpow_natCast _ 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    norm_num
  obtain ⟨c, hc, hcS⟩ := p.lyapunovForm_coercive_of_stabilityCond hstab signVec hsq
  exact ⟨signVec, c, p.isEquilibrium_of_mem_liftedEquilibriumSet hreg hx,
    p.hasFDerivAt_vectorField_at_eq hk hx.2 fun _ ↦ rfl, p.isSymmetric_lyapunovFormS signVec,
    hc, hcS, p.exists_inner_lyapunovFormS_pos_of_odd (fun _ ↦ rfl) hk_odd⟩

/-- **Lyapunov instability of every lifted undesired equilibrium (`FullState n m` form)**:
if `p.IsRegulated` and `p.HasStabilityCond` hold, then every `xStar ∈ p.liftedEquilibriumSet`
projecting to `Ω^\star_u` is Lyapunov unstable. -/
theorem not_lyapunovStable_of_mem_liftedUndesired
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {xStar : FullState n m} (hx : xStar ∈ p.liftedEquilibriumSet)
    (hu : projectState xStar ∈ p.undesiredEquilibriumSet) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x₀ ∈ ball xStar δ,
      ¬ ∃ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
        γ 0 = x₀ ∧ MapsTo γ (Ici 0) (closedBall xStar r) := by
  obtain ⟨signVec, c, hx₀, hA, hS, hc, hcS, hv₀⟩ :=
    p.exists_lyapunovForm_of_mem_liftedUndesired hreg hstab hx hu
  exact Dynamics.not_lyapunovStable_of_lyapunovForm
    (p.contDiff_vectorField 1).contDiffAt hx₀ hA hS hc hcS hv₀

/-- **Zero-Lebesgue-measure basin of every lifted undesired equilibrium (`FullState n m` form)**:
under `p.IsRegulated` and `p.HasStabilityCond`, the global basin of attraction of every
`xStar ∈ p.liftedEquilibriumSet` projecting to `Ω^\star_u` has Lebesgue measure zero on
`FullState n m`. -/
theorem measure_stableSet_eq_zero_of_mem_liftedUndesired
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {xStar : FullState n m} (hx : xStar ∈ p.liftedEquilibriumSet)
    (hu : projectState xStar ∈ p.undesiredEquilibriumSet) :
    (volume : Measure (FullState n m))
      {x₀ : FullState n m | ∃ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
        γ 0 = x₀ ∧ Tendsto γ atTop (𝓝 xStar)} = 0 := by
  obtain ⟨signVec, c, hx₀, hA, hS, hc, hcS, hv₀⟩ :=
    p.exists_lyapunovForm_of_mem_liftedUndesired hreg hstab hx hu
  exact Dynamics.measure_stableSet_eq_zero_of_lyapunovForm
    volume (p.contDiff_vectorField 1) hx₀ hA hS hc hcS hv₀

end LiftedInstability

section ManifoldQuotientAndLifting

variable {n m : ℕ}

/-- Pushing a null set down along `projectState`: if the lifted preimage `projectState ⁻¹' S` has
zero Lebesgue measure in `FullState n m`, then `S` has zero volume in `StateManifold n m`. -/
theorem volume_eq_zero_of_volume_preimage_projectState_eq_zero
    {S : Set (StateManifold n m)}
    (h : (volume : Measure (FullState n m)) (projectState ⁻¹' S) = 0) :
    (volume : Measure (StateManifold n m)) S = 0 := by
  let φ : AddCircle (4 * Real.pi) → ℝ := fun θ ↦ (AddCircle.equivIco (4 * Real.pi) 0 θ : ℝ)
  have hφ_meas : Measurable φ :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (4 * Real.pi) 0).measurable
  have hφ_map : (volume : Measure (AddCircle (4 * Real.pi))).map φ =
      (volume : Measure ℝ).restrict (Ico 0 (0 + 4 * Real.pi)) :=
    AddCircle.map_coe_equivIco_volume 0
  let Φ : AngleManifold n → (Fin n → ℝ) := fun θ j ↦ φ (θ j)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun j ↦ hφ_meas.comp (measurable_pi_apply j)
  have hΦ_map : (volume : Measure (AngleManifold n)).map Φ ≤ (volume : Measure (Fin n → ℝ)) := by
    have : ∀ j : Fin n, SigmaFinite ((volume : Measure (AddCircle (4 * Real.pi))).map φ) :=
      fun _ ↦ by rw [hφ_map]; infer_instance
    change (Measure.pi (fun _ : Fin n ↦ (volume : Measure (AddCircle (4 * Real.pi))))).map Φ ≤
      Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))
    rw [Measure.pi_map_pi (fun _ ↦ hφ_meas.aemeasurable)]
    simp_rw [hφ_map]
    rw [← Measure.restrict_pi_pi]
    exact Measure.restrict_le_self
  let chart : StateManifold n m → (Fin n → ℝ) × NonAngleState n m := Prod.map Φ id
  have hchart_meas : Measurable chart := hΦ_meas.prodMap measurable_id
  have hchart_map : (volume : Measure (StateManifold n m)).map chart ≤
      (volume : Measure (Fin n → ℝ)).prod (volume : Measure (NonAngleState n m)) := by
    change ((volume : Measure (AngleManifold n)).prod
        (volume : Measure (NonAngleState n m))).map (Prod.map Φ id) ≤ _
    rw [← Measure.map_prod_map (volume : Measure (AngleManifold n))
      (volume : Measure (NonAngleState n m)) hΦ_meas measurable_id, Measure.map_id]
    exact Measure.prod_mono hΦ_map le_rfl
  let ψ : (Fin n → ℝ) × NonAngleState n m → FullState n m := fun q ↦ toFullState q.1 q.2
  let e1 : (Fin n → ℝ) × NonAngleState n m → (Fin n → ℝ) × (NonAngleIdx n m → ℝ) :=
    Prod.map id (@WithLp.ofLp 2 (NonAngleIdx n m → ℝ))
  let e2 : (Fin n → ℝ) × (NonAngleIdx n m → ℝ) → (Fin n ⊕ NonAngleIdx n m → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ NonAngleIdx n m ↦ ℝ)).symm
  let e3 : (Fin n ⊕ NonAngleIdx n m → ℝ) → FullState n m := @WithLp.toLp 2 (FullIdx n m → ℝ)
  have hψ_eq : e3 ∘ e2 ∘ e1 = ψ := by
    funext q; ext idx; rcases idx with j | idx <;> rfl
  have hψ_mp : MeasurePreserving ψ
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (NonAngleState n m)))
      (volume : Measure (FullState n m)) := by
    rw [← hψ_eq]
    exact ((PiLp.volume_preserving_toLp (FullIdx n m)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Fin n ⊕ NonAngleIdx n m ↦ ℝ))).comp
      ((MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (NonAngleIdx n m)))
  let M : Set (FullState n m) :=
    toMeasurable (volume : Measure (FullState n m)) (projectState ⁻¹' S)
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_null : (volume : Measure (FullState n m)) M = 0 := by rw [measure_toMeasurable, h]
  have hsec : ∀ z : StateManifold n m, projectState (ψ (chart z)) = z := fun ⟨θ, y⟩ ↦ by
    rw [projectState_def]; ext j <;> simp [ψ, chart, Φ, φ, AddCircle.coe_equivIco]
  have hsub : S ⊆ chart ⁻¹' (ψ ⁻¹' M) := fun z hz ↦
    subset_toMeasurable _ _ (by rw [mem_preimage, hsec z]; exact hz)
  exact le_zero_iff.mp <| calc
    (volume : Measure (StateManifold n m)) S
        ≤ (volume : Measure (StateManifold n m)) (chart ⁻¹' (ψ ⁻¹' M)) := measure_mono hsub
    _ = ((volume : Measure (StateManifold n m)).map chart) (ψ ⁻¹' M) :=
          (Measure.map_apply hchart_meas (hψ_mp.measurable hM_meas)).symm
    _ ≤ ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (NonAngleState n m))) (ψ ⁻¹' M) :=
          hchart_map (ψ ⁻¹' M)
    _ = (volume : Measure (FullState n m)) M := hψ_mp.measure_preimage hM_meas.nullMeasurableSet
    _ = 0 := hM_null

private lemma abs_sub_lt_pi_of_continuousOn_Ici {g : ℝ → ℝ} {T : ℝ}
    (hg_cont : ContinuousOn g (Ici T)) (hgT : |g T| < Real.pi)
    (hmod : ∀ t ≥ T, ∃ m : ℤ, |g t - (m : ℝ) * (4 * Real.pi)| < Real.pi) :
    ∀ t ≥ T, |g t| < Real.pi := by
  have hlt2pi : ∀ t ≥ T, |g t| < 2 * Real.pi := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    have hcont : ContinuousOn (fun s ↦ |g s|) (Icc T t) :=
      continuous_abs.comp_continuousOn (hg_cont.mono fun _ hr ↦ hr.1)
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht hcont ⟨by linarith [Real.pi_pos], hnot⟩
    obtain ⟨m, hm⟩ := hmod s hs.1
    rcases abs_eq (by positivity : 0 ≤ 2 * Real.pi) |>.mp hs_eq with hsign | hsign
    · have hm_lt : |(2 - 4 * (m : ℝ)) * Real.pi| < Real.pi := by
        convert hm using 2; rw [hsign]; ring
      rw [abs_mul, abs_of_pos Real.pi_pos] at hm_lt
      obtain ⟨_, _⟩ := abs_lt.mp (by exact_mod_cast (by nlinarith [Real.pi_pos] :
        |(2 : ℝ) - 4 * (m : ℝ)| < 1) : |2 - 4 * m| < 1)
      omega
    · have hm_lt : |(-2 - 4 * (m : ℝ)) * Real.pi| < Real.pi := by
        convert hm using 2; rw [hsign]; ring
      rw [abs_mul, abs_of_pos Real.pi_pos] at hm_lt
      obtain ⟨_, _⟩ := abs_lt.mp (by exact_mod_cast (by nlinarith [Real.pi_pos] :
        |(-2 : ℝ) - 4 * (m : ℝ)| < 1) : |-2 - 4 * m| < 1)
      omega
  intro t ht
  obtain ⟨m, hm⟩ := hmod t ht
  have hm_bd : |(m : ℝ) * (4 * Real.pi)| < 3 * Real.pi := by
    have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) * (4 * Real.pi)) (g t)
    rw [abs_sub_comm] at h1
    linarith [hlt2pi t ht, Real.pi_pos]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)] at hm_bd
  obtain ⟨_, _⟩ := abs_lt.mp (by exact_mod_cast (by nlinarith [Real.pi_pos] :
    |(m : ℝ)| < 1) : |m| < 1)
  have hm0 : m = 0 := by omega
  simpa [hm0] using hm

/-- **Trajectory lifting for projected convergence**: if `γ : ℝ → FullState n m` is continuous on
`[0, ∞)` and its quotient projection `projectState (γ t)` converges to `zStar : StateManifold n m`,
then `γ t` converges in `FullState n m` to a lift `xStar` with `projectState xStar = zStar`. -/
theorem tendsto_lift_of_tendsto_projectState_equilibrium
    {γ : ℝ → FullState n m} {zStar : StateManifold n m}
    (hγ : ContinuousOn γ (Ici 0))
    (hz : Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)) :
    ∃ xStar : FullState n m, projectState xStar = zStar ∧ Tendsto γ atTop (𝓝 xStar) := by
  let x₀ : FullState n m :=
    toFullState (fun j ↦ (AddCircle.equivIco (4 * Real.pi) 0 (zStar.1 j) : ℝ)) zStar.2
  have hx₀_proj : projectState x₀ = zStar := by
    rw [projectState_def]
    ext j
    · simp only [x₀, deltaOf_toFullState, AddCircle.coe_equivIco]
    · simp only [x₀, nonAnglePart_toFullState]
  have hy_tend : Tendsto (fun t ↦ nonAnglePart (γ t)) atTop (𝓝 (nonAnglePart x₀)) := by
    have hy0 : zStar.2 = nonAnglePart x₀ := by rw [← hx₀_proj, projectState_def]
    simpa only [Function.comp_def, projectState_def, hy0] using
      (continuous_snd.tendsto zStar).comp hz
  have hθ_tend : ∀ j : Fin n,
      Tendsto (fun t ↦ ((deltaOf (γ t) j : ℝ) : AddCircle (4 * Real.pi)))
        atTop (𝓝 ((deltaOf x₀ j : ℝ) : AddCircle (4 * Real.pi))) := fun j ↦ by
    have h1 : Tendsto (fun t ↦ (projectState (γ t)).1 j) atTop (𝓝 (zStar.1 j)) :=
      ((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp hz
    simpa [projectState_def, ← hx₀_proj] using h1
  have hδ_lift : ∀ j : Fin n, ∃ k : ℤ,
      Tendsto (fun t ↦ deltaOf (γ t) j) atTop
        (𝓝 (deltaOf x₀ j + (k : ℝ) * (4 * Real.pi))) := fun j ↦ by
    obtain ⟨T0, hT0⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (hθ_tend j) Real.pi Real.pi_pos)
    set T : ℝ := max T0 0
    have hT0_le : T0 ≤ T := le_max_left _ _
    set kT : ℤ := round ((4 * Real.pi)⁻¹ * (deltaOf (γ T) j - deltaOf x₀ j))
    let g : ℝ → ℝ := fun t ↦ deltaOf (γ t) j - deltaOf x₀ j - (kT : ℝ) * (4 * Real.pi)
    have hdist_eq : ∀ t : ℝ,
        dist ((deltaOf (γ t) j : ℝ) : AddCircle (4 * Real.pi))
          ((deltaOf x₀ j : ℝ) : AddCircle (4 * Real.pi)) =
        |deltaOf (γ t) j - deltaOf x₀ j -
          (round ((4 * Real.pi)⁻¹ * (deltaOf (γ t) j - deltaOf x₀ j)) : ℝ) * (4 * Real.pi)| :=
      fun t ↦ by rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
    have hgT : |g T| < Real.pi := by rw [← hdist_eq T]; exact hT0 T hT0_le
    have hmod : ∀ t ≥ T, ∃ m : ℤ, |g t - (m : ℝ) * (4 * Real.pi)| < Real.pi := fun t ht ↦ by
      refine ⟨round ((4 * Real.pi)⁻¹ * (deltaOf (γ t) j - deltaOf x₀ j)) - kT, ?_⟩
      have hlt := hT0 t (hT0_le.trans ht)
      rw [hdist_eq t] at hlt
      convert hlt using 2
      dsimp only [g]; push_cast; ring
    have hg_cont : ContinuousOn g (Ici T) :=
      ((((continuous_apply j).comp continuous_deltaOf).comp_continuousOn
        (hγ.mono (Ici_subset_Ici.mpr (le_max_right _ _)))).sub
        continuousOn_const).sub continuousOn_const
    have hlt_pi := abs_sub_lt_pi_of_continuousOn_Ici hg_cont hgT hmod
    have hg_tend0 : Tendsto (fun t ↦ |g t|) atTop (𝓝 0) := by
      refine (tendsto_iff_dist_tendsto_zero.mp (hθ_tend j)).congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      have hle2pi : |g t| ≤ |4 * Real.pi| / 2 := by
        rw [abs_of_pos (by positivity : 0 < 4 * Real.pi)]
        linarith [hlt_pi t ht, Real.pi_pos]
      have hnorm : ‖((g t : ℝ) : AddCircle (4 * Real.pi))‖ = |g t| :=
        (AddCircle.norm_coe_eq_abs_iff (4 * Real.pi) (by positivity)).mpr hle2pi
      have hmk0 : (((kT : ℝ) * (4 * Real.pi) : ℝ) : AddCircle (4 * Real.pi)) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr
          (AddSubgroup.mem_zmultiples_iff.mpr ⟨kT, by simp [zsmul_eq_mul]⟩)
      have hmk : ((g t : ℝ) : AddCircle (4 * Real.pi)) =
          ((deltaOf (γ t) j : ℝ) : AddCircle (4 * Real.pi)) -
          ((deltaOf x₀ j : ℝ) : AddCircle (4 * Real.pi)) := by
        dsimp only [g]
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hmk0, sub_zero]
      rw [dist_eq_norm, ← hmk, hnorm]
    refine ⟨kT, ?_⟩
    have hg0 : Tendsto g atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hg_tend0)
    simpa [g] using hg0.add_const (deltaOf x₀ j + (kT : ℝ) * (4 * Real.pi))
  choose k hk_tend using hδ_lift
  let xStar : FullState n m := shiftAngle k x₀
  refine ⟨xStar, ?_, ?_⟩
  · rw [projectState_shiftAngle, hx₀_proj]
  · have hδ_pi : Tendsto (fun t ↦ deltaOf (γ t)) atTop (𝓝 (deltaOf xStar)) :=
      tendsto_pi_nhds.mpr fun j ↦ by simpa [xStar, deltaOf_shiftAngle] using hk_tend j
    have hy_star : Tendsto (fun t ↦ nonAnglePart (γ t)) atTop (𝓝 (nonAnglePart xStar)) := by
      simpa [xStar, nonAnglePart_shiftAngle] using hy_tend
    simpa only [Function.comp_def, toFullState_deltaOf_nonAnglePart] using
      continuous_toFullState_uncurry.continuousAt.tendsto.comp (hδ_pi.prodMk_nhds hy_star)

end ManifoldQuotientAndLifting

section Corollary2

variable {n m : ℕ} (p : HybridGrid n m)

/-- **Corollary 2 (Lyapunov instability on `StateManifold n m`)**:
under `p.IsRegulated` and `p.HasStabilityCond`, every equilibrium `zStar ∈ Ω^\star_u` is
Lyapunov unstable on `𝕄^n × ℝ^{10n + m}`. -/
theorem not_lyapunovStable_of_mem_undesiredEquilibriumSet
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {zStar : StateManifold n m} (hz : zStar ∈ p.undesiredEquilibriumSet) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z₀ ∈ ball zStar δ,
      ¬ ∃ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        MapsTo (fun t ↦ projectState (γ t)) (Ici 0) (closedBall zStar r) := by
  obtain ⟨xStar, hxStar, hxStar_proj⟩ :=
    p.exists_lift_mem_liftedEquilibriumSet_of_mem_equilibriumSet hz.1
  have hu : projectState xStar ∈ p.undesiredEquilibriumSet := hxStar_proj.symm ▸ hz
  obtain ⟨r_full, hr_full, hinst⟩ :=
    p.not_lyapunovStable_of_mem_liftedUndesired hreg hstab hxStar hu
  let scale : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hscale : 0 < scale := Real.sqrt_pos.mpr (by positivity)
  let r : ℝ := min (r_full / scale) (Real.pi / 2)
  have hr : 0 < r := lt_min (div_pos hr_full hscale) (half_pos Real.pi_pos)
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  obtain ⟨x₀, hx₀_ball, hx₀_no⟩ := hinst (min δ (Real.pi / 2)) (lt_min hδ (half_pos Real.pi_pos))
  refine ⟨projectState x₀, ?_, ?_⟩
  · rw [mem_ball, ← hxStar_proj]
    exact ((dist_projectState_le x₀ xStar).trans_lt
      (mem_ball.mp hx₀_ball)).trans_le (min_le_left _ _)
  · rintro ⟨γ, hγ_ic, hγ0_proj, hγ_maps⟩
    obtain ⟨k, hk⟩ := (projectState_eq_iff_exists_shiftAngle x₀ (γ 0)).mp hγ0_proj.symm
    let γ' : ℝ → FullState n m := fun t ↦ shiftAngle k (γ t)
    have hγ'_ic : IsIntegralCurveOn γ' (fun _ w ↦ p.vectorField w) (Ici 0) :=
      p.isIntegralCurveOn_shiftAngle k hγ_ic
    have hγ'0 : γ' 0 = x₀ := hk.symm
    have hγ'_maps : MapsTo γ' (Ici 0) (closedBall xStar r_full) := by
      intro t ht
      have ht_mem : projectState (γ' t) ∈ closedBall (projectState xStar) r := by
        simpa [γ', projectState_shiftAngle, hxStar_proj] using hγ_maps ht
      rw [mem_closedBall, dist_eq_norm]
      have hdist_ang : ∀ j : Fin n, |deltaOf (γ' t) j - deltaOf xStar j| ≤ r := fun j ↦ by
        let g : ℝ → ℝ := fun s ↦ deltaOf (γ' s) j - deltaOf xStar j
        have hg_cont : ContinuousOn g (Ici 0) :=
          (((continuous_apply j).comp continuous_deltaOf).comp_continuousOn
            (fun s hs ↦ (hγ'_ic s hs).continuousWithinAt)).sub continuousOn_const
        have hg0 : |g 0| < Real.pi := by
          have h0 : |deltaOf x₀ j - deltaOf xStar j| ≤ dist x₀ xStar := by
            rw [dist_eq_norm]
            refine le_of_sq_le_sq ?_ (norm_nonneg _)
            rw [PiLp.norm_sq_eq_of_L2]
            have hterm : |deltaOf x₀ j - deltaOf xStar j| ^ 2 =
                ‖(x₀ - xStar) (Sum.inl j)‖ ^ 2 := by
              rw [Real.norm_eq_abs, PiLp.sub_apply, deltaOf_eq, deltaOf_eq]
            rw [hterm]
            exact Finset.single_le_sum (f := fun idx : FullIdx n m ↦ ‖(x₀ - xStar) idx‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl j))
          have h1 : dist x₀ xStar < Real.pi / 2 :=
            (mem_ball.mp hx₀_ball).trans_le (min_le_right _ _)
          dsimp only [g]; rw [hγ'0]; linarith [Real.pi_pos]
        have hmod : ∀ s ≥ (0 : ℝ),
            ∃ m_s : ℤ, |g s - (m_s : ℝ) * (4 * Real.pi)| < Real.pi := fun s hs ↦ by
          have hs_mem : projectState (γ' s) ∈ closedBall (projectState xStar) r := by
            simpa [γ', projectState_shiftAngle, hxStar_proj] using hγ_maps hs
          rw [mem_closedBall, Prod.dist_eq] at hs_mem
          have hd_s : dist ((deltaOf (γ' s) j : ℝ) : AddCircle (4 * Real.pi))
              ((deltaOf xStar j : ℝ) : AddCircle (4 * Real.pi)) ≤ Real.pi / 2 := by
            have h1 := ((dist_le_pi_dist _ _ j).trans (le_max_left _ _)).trans
              (hs_mem.trans (min_le_right _ _))
            simpa only [projectState_def] using h1
          refine ⟨round ((4 * Real.pi)⁻¹ * g s), ?_⟩
          have hdist_eq : dist ((deltaOf (γ' s) j : ℝ) : AddCircle (4 * Real.pi))
              ((deltaOf xStar j : ℝ) : AddCircle (4 * Real.pi)) =
              |g s - (round ((4 * Real.pi)⁻¹ * g s) : ℝ) * (4 * Real.pi)| := by
            rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
          rw [← hdist_eq]
          linarith [Real.pi_pos]
        have hlt_pi := abs_sub_lt_pi_of_continuousOn_Ici hg_cont hg0 hmod t ht
        have hle2pi : |g t| ≤ |4 * Real.pi| / 2 := by
          rw [abs_of_pos (by positivity : 0 < 4 * Real.pi)]
          linarith [Real.pi_pos]
        have hnorm : ‖((g t : ℝ) : AddCircle (4 * Real.pi))‖ = |g t| :=
          (AddCircle.norm_coe_eq_abs_iff (4 * Real.pi) (by positivity)).mpr hle2pi
        have hd_t : dist ((deltaOf (γ' t) j : ℝ) : AddCircle (4 * Real.pi))
            ((deltaOf xStar j : ℝ) : AddCircle (4 * Real.pi)) ≤ r := by
          rw [mem_closedBall, Prod.dist_eq] at ht_mem
          simpa only [projectState_def] using (dist_le_pi_dist _ _ j).trans
            ((le_max_left _ _).trans ht_mem)
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub] at hd_t
        simpa only [g, hnorm] using hd_t
      have hdist_y : ‖nonAnglePart (γ' t) - nonAnglePart xStar‖ ≤ r := by
        rw [mem_closedBall, Prod.dist_eq] at ht_mem
        simpa only [projectState_def, dist_eq_norm] using (le_max_right _ _).trans ht_mem
      refine le_of_sq_le_sq ?_ hr_full.le
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      have h_ang : ∑ j : Fin n, ‖(γ' t - xStar) (Sum.inl j)‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := by
        calc ∑ j : Fin n, ‖(γ' t - xStar) (Sum.inl j)‖ ^ 2
            = ∑ j : Fin n, |deltaOf (γ' t) j - deltaOf xStar j| ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [Real.norm_eq_abs, PiLp.sub_apply, deltaOf_eq, deltaOf_eq]
          _ ≤ ∑ _ : Fin n, r ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hdist_ang j) 2
          _ = (n : ℝ) * r ^ 2 := by simp
      have h_nonang : ∑ idx : NonAngleIdx n m, ‖(γ' t - xStar) (Sum.inr idx)‖ ^ 2 ≤ r ^ 2 := by
        have heq : ∑ idx : NonAngleIdx n m, ‖(γ' t - xStar) (Sum.inr idx)‖ ^ 2 =
            ‖nonAnglePart (γ' t) - nonAnglePart xStar‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun idx _ ↦ by
            rw [Real.norm_eq_abs, PiLp.sub_apply, Real.norm_eq_abs, PiLp.sub_apply,
              nonAnglePart_apply, nonAnglePart_apply]
        rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) hdist_y 2
      calc (∑ j : Fin n, ‖(γ' t - xStar) (Sum.inl j)‖ ^ 2) +
            ∑ idx : NonAngleIdx n m, ‖(γ' t - xStar) (Sum.inr idx)‖ ^ 2
          ≤ ((n : ℝ) + 1) * r ^ 2 := by linarith
        _ ≤ ((n : ℝ) + 1) * (r_full / scale) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_left _ _) 2) (by positivity)
        _ = r_full ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
    exact hx₀_no ⟨γ', hγ'_ic, hγ'0, hγ'_maps⟩

/-- **Corollary 2 (zero-measure basin of a single undesired equilibrium
on `StateManifold n m`)**: under `p.IsRegulated` and `p.HasStabilityCond`, for every
`zStar ∈ Ω^\star_u`, its region of attraction in `𝕄^n × ℝ^{10n + m}` has volume zero. -/
theorem measure_stableSet_eq_zero_of_mem_undesiredEquilibriumSet
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {zStar : StateManifold n m} (hz : zStar ∈ p.undesiredEquilibriumSet) :
    (volume : Measure (StateManifold n m))
      {z₀ : StateManifold n m | ∃ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)} = 0 := by
  obtain ⟨xStar₀, hxStar₀, hxStar₀_proj⟩ :=
    p.exists_lift_mem_liftedEquilibriumSet_of_mem_equilibriumSet hz.1
  refine volume_eq_zero_of_volume_preimage_projectState_eq_zero ?_
  let Bq : (Fin n → ℤ) → Set (FullState n m) := fun q ↦
    {x₀ : FullState n m | ∃ γ : ℝ → FullState n m,
      IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
      γ 0 = x₀ ∧ Tendsto γ atTop (𝓝 (shiftAngle q xStar₀))}
  have hcover : projectState ⁻¹'
      {z₀ : StateManifold n m | ∃ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)} ⊆ ⋃ q : Fin n → ℤ, Bq q := by
    rintro x₀ ⟨γ, hγ_ic, hγ0_proj, hγ_tend⟩
    obtain ⟨k, hk⟩ := (projectState_eq_iff_exists_shiftAngle x₀ (γ 0)).mp hγ0_proj.symm
    let γ' : ℝ → FullState n m := fun t ↦ shiftAngle k (γ t)
    have hγ'_ic : IsIntegralCurveOn γ' (fun _ w ↦ p.vectorField w) (Ici 0) :=
      p.isIntegralCurveOn_shiftAngle k hγ_ic
    have hγ'_cont : ContinuousOn γ' (Ici 0) := fun t ht ↦ (hγ'_ic t ht).continuousWithinAt
    have hγ'_proj_tend : Tendsto (fun t ↦ projectState (γ' t)) atTop (𝓝 zStar) := by
      simpa [γ', projectState_shiftAngle] using hγ_tend
    obtain ⟨xStar, hxStar_proj, hxStar_tend⟩ :=
      tendsto_lift_of_tendsto_projectState_equilibrium hγ'_cont hγ'_proj_tend
    obtain ⟨q, hq⟩ := (projectState_eq_iff_exists_shiftAngle xStar xStar₀).mp
      (hxStar_proj.trans hxStar₀_proj.symm)
    refine mem_iUnion.mpr ⟨q, γ', hγ'_ic, hk.symm, ?_⟩
    simpa [hq] using hxStar_tend
  refine measure_mono_null hcover (measure_iUnion_null fun q ↦ ?_)
  have hmem := (p.shiftAngle_mem_liftedEquilibriumSet_iff q xStar₀).mpr hxStar₀
  have hu : projectState (shiftAngle q xStar₀) ∈ p.undesiredEquilibriumSet := by
    rw [projectState_shiftAngle, hxStar₀_proj]; exact hz
  exact p.measure_stableSet_eq_zero_of_mem_liftedUndesired hreg hstab hmem hu

/-- **Corollary 2 (zero-measure union of undesired basins on
`StateManifold n m`)**: under `p.IsRegulated` and `p.HasStabilityCond`, the union of the regions
of attraction of all undesired equilibria `zStar ∈ Ω^\star_u` has Lebesgue measure zero on
`𝕄^n × ℝ^{10n + m}`. -/
theorem measure_union_undesiredEquilibriumSet_basins_eq_zero
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    (volume : Measure (StateManifold n m))
      {z₀ : StateManifold n m | ∃ zStar ∈ p.undesiredEquilibriumSet,
        ∃ γ : ℝ → FullState n m,
          IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)} = 0 := by
  have heq : {z₀ : StateManifold n m | ∃ zStar ∈ p.undesiredEquilibriumSet,
      ∃ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)} =
      ⋃ zStar ∈ p.undesiredEquilibriumSet,
        {z₀ : StateManifold n m | ∃ γ : ℝ → FullState n m,
          IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)} := by
    ext z₀
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [heq]
  have hcount : p.undesiredEquilibriumSet.Countable :=
    (p.finite_equilibriumSet.subset sdiff_subset).countable
  exact (measure_biUnion_null_iff hcount).mpr fun zStar hz ↦
    p.measure_stableSet_eq_zero_of_mem_undesiredEquilibriumSet hreg hstab hz

end Corollary2

section SampleWitness

/-- Corollary 2 instantiated on `sampleTwoGridBalanced` (`ω_r = (50, 60)`):
all `2^2 - 1 = 3` undesired equilibria in `Ω^\star_u` are Lyapunov unstable, and the union of
their basins of attraction has volume zero on `StateManifold 2 1`. -/
theorem sampleTwoGridBalanced_undesired_instability :
    sampleTwoGridBalanced.undesiredEquilibriumSet.Nonempty ∧
    (∀ zStar ∈ sampleTwoGridBalanced.undesiredEquilibriumSet,
      ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z₀ ∈ ball zStar δ,
        ¬ ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          MapsTo (fun t ↦ projectState (γ t)) (Ici 0) (closedBall zStar r)) ∧
    (volume : Measure (StateManifold 2 1))
      {z₀ : StateManifold 2 1 | ∃ zStar ∈ sampleTwoGridBalanced.undesiredEquilibriumSet,
        ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)} = 0 := by
  refine ⟨?_, fun zStar hz ↦ ?_, ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero ?_
    rw [sampleTwoGridBalanced.ncard_undesiredEquilibriumSet]
    norm_num
  · exact sampleTwoGridBalanced.not_lyapunovStable_of_mem_undesiredEquilibriumSet
      sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond hz
  · exact sampleTwoGridBalanced.measure_union_undesiredEquilibriumSet_basins_eq_zero
      sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond

end SampleWitness

end HybridGrid

end Papers.arxiv_2203_12256
