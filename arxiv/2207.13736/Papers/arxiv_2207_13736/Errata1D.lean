module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A mass
   conservative Eulerian-Lagrangian Runge-Kutta discontinuous Galerkin method for wave equations
   with large time stepping", arXiv:2207.13736 (v1), https://arxiv.org/abs/2207.13736. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13736.MassConservation1D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Counterexamples and Sharp Repairs for Compiled Errata in arXiv:2207.13736v1

Formalizes explicit counterexamples on genuine `Mesh1D` / `dgSpace` / `waveMatrix1D` /
`waveRightEigMatrix` carriers for every discrepancy identified in the compiled source of Hong–Qiu
(`arXiv:2207.13736v1`), together with exact repaired statements.

## Main declarations

* **SSPRK2 update (`algorithm_Q.tex:1233–1234`, `\eqref{eq: sspRK2_system}`)**:
  * `Papers.arxiv_2207_13736.erratum_literalSSPRK2_ode_inconsistent`: literal
    `\eqref{eq: sspRK2_system}` (`literalSSPRK2WaveStep`) omits the $t^n$ stage RHS term and gives
    only $\tfrac12 \Delta t$ instead of $\Delta t$ on $u^1_t = 1, u^2_t = 0$.
  * `Papers.arxiv_2207_13736.repaired_ssprk2_ode_consistent`: the repaired `ssprk2WaveStep`
    gives the exact increment $\Delta t$.
* **Appendix moving-basis moment (`appendix.tex:30–35`, `\eqref{representation of basis}`)**:
  * `Papers.arxiv_2207_13736.moving_basis_moment_scaled`: exact Jacobian-scaled moment identity
    with factor $|\tilde{I}_j^{(1)}(t)| / |I_j|$ for any orthonormal basis pulled back to
    $\tilde{I}_j^{(1)}(t)$.
  * `Papers.arxiv_2207_13736.erratum_appendix_basis_unscaled_false`: explicit counterexample with
    normalized $\Psi_0 \equiv 1$ on $[0, 1]$ and $\nu_L = 0, \nu_R = 1$.
* **Mass conservation theorem (`algorithm_Q.tex:1437–1445`)**:
  * `Papers.arxiv_2207_13736.erratum_thm_mass_conservation_requires_F_zero`: global mass is not
    conserved when $F \neq 0$.
  * `Papers.arxiv_2207_13736.erratum_local_cell_mass_ne`: even for $F = 0$ and periodic data
    (Example 4 speed $a(x) = 2 + \sin x$), individual cell mass on $I_0$ is not invariant.
  * `Papers.arxiv_2207_13736.erratum_nonlocal_stencil_mass`: with large time stepping
    ($a \equiv 4$, $\nu = (4, -4)$, $\alpha_{12} = 0$, $\Delta t = 1/2$, $\mathrm{CFL} = 2$,
    $N = 4$), perturbing initial data strictly inside non-adjacent cell $I_2$ changes the updated
    cell mass on $I_0$ from $0$ to $1$, contradicting local flux conservation on background cells.
* **Example 4 initial-condition caption mismatch (`numerical.tex:496` vs. `527, 580, 639, 655`)**:
  * `Papers.arxiv_2207_13736.erratum_example4_caption_initial_mismatch`: $u(x, t) = \sin(x - 2t)$
    satisfies $u(0, 0) = 0 \neq 1 = \cos(0)$.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13736

open MeasureTheory Set

/-! ### Reusable Helpers for Explicit Mesh Constructions -/

section Helpers

/-- Any constant edge velocity profile `fun _ ↦ c q` is non-crossing on every `Mesh1D N` for all
`tCur ≤ tNext`. -/
theorem constVel_isNonCrossing {N : ℕ} (m : Mesh1D N) (c : Fin 2 → ℝ) (tCur tNext : ℝ) :
    ∀ q : Fin 2, IsNonCrossingMesh m (fun _ ↦ c q) tCur tNext := fun q t _ i j hij ↦ by
  simp only [dynamicEdge_def]
  linarith [m.strictMono hij]

/-- Constant vector fields `fun (_ _ : ℝ) ↦ v` are jointly continuous on `ℝ × ℝ`. -/
theorem uncurry_const_continuous (v : Fin 2 → ℝ) :
    Continuous (Function.uncurry fun (_ _ : ℝ) ↦ v) := by
  change Continuous fun _ : ℝ × ℝ ↦ v
  exact continuous_const

/-- Exact $C^1$ regularity of `waveMatrix1D a_p` when `a_p` is $C^1$. -/
theorem waveMatrix1D_contDiff {a_p : ℝ → ℝ} (ha : ContDiff ℝ 1 a_p) :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveMatrix1D a_p x r c) := fun r c ↦ by
  fin_cases r <;> fin_cases c
  · exact contDiff_const
  · exact ((ha.pow 2).neg)
  · exact contDiff_const
  · exact contDiff_const

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Constant unit speed $a \equiv 1$ gives $C^1$ right eigenvectors `waveRightEigMatrix`. -/
lemma unitWave_hR :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveRightEigMatrix (fun _ ↦ (1 : ℝ)) x r c) :=
  waveRightEigMatrix_contDiff contDiff_const

/-- Constant unit speed $a \equiv 1$ gives $C^1$ left eigenvectors `waveLeftEigMatrix`. -/
lemma unitWave_hL :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveLeftEigMatrix (fun _ ↦ (1 : ℝ)) x r c) :=
  waveLeftEigMatrix_contDiff contDiff_const fun _ ↦ one_ne_zero

/-- Constant unit speed $a \equiv 1$ gives $C^1$ flux Jacobian `waveMatrix1D`. -/
lemma unitWave_hA :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveMatrix1D (fun _ ↦ (1 : ℝ)) x r c) :=
  waveMatrix1D_contDiff contDiff_const

/-- Constant speed $a \equiv 4$ gives $C^1$ right eigenvectors `waveRightEigMatrix`. -/
lemma const4Wave_hR :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveRightEigMatrix (fun _ ↦ (4 : ℝ)) x r c) :=
  waveRightEigMatrix_contDiff contDiff_const

/-- Constant speed $a \equiv 4$ gives $C^1$ left eigenvectors `waveLeftEigMatrix`. -/
lemma const4Wave_hL :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveLeftEigMatrix (fun _ ↦ (4 : ℝ)) x r c) :=
  waveLeftEigMatrix_contDiff contDiff_const fun _ ↦ by norm_num

/-- Constant speed $a \equiv 4$ gives $C^1$ flux Jacobian `waveMatrix1D`. -/
lemma const4Wave_hA :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveMatrix1D (fun _ ↦ (4 : ℝ)) x r c) :=
  waveMatrix1D_contDiff contDiff_const

/-- Constant unit source `(1, 0)^T`. -/
def unitSourceF : ℝ → ℝ → Fin 2 → ℝ := fun _ _ i ↦ if i = 0 then 1 else 0

/-- Constant vector source `(1, 0)^T` is jointly continuous on `ℝ × ℝ`. -/
lemma unitWave_hF : Continuous (Function.uncurry unitSourceF) :=
  uncurry_const_continuous fun i ↦ if i = 0 then 1 else 0

/-- Unit periodic single-cell mesh on `[0, 1]`. -/
noncomputable def unitCellMesh : Mesh1D 1 :=
  uniformMesh1D 0 1 zero_lt_one 1 zero_lt_one

/-- Characteristic mesh velocities `nu = (1, -1)` matching `waveEigval1D` on `unitCellMesh`. -/
def unitNu : Fin 2 → Fin 2 → ℝ := fun q _ ↦ if q = 0 then 1 else -1

private lemma waveRHSCellLM_one {k : ℕ} (xL xR nuL nuR tNext t : ℝ)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → ℝ → Fin 2 → ℝ) (i m : Fin 2)
    (U_dyn U_bg : ℝ → Fin 2 → ℝ) (fHat_L fHat_R : ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hF : Continuous (fun x ↦ F x t))
    (hUd : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U_dyn x c) volume
      (dynamicEdge xL tNext nuL t) (dynamicEdge xR tNext nuR t))
    (hUb : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U_bg x c) volume
      (dynamicEdge xL tNext nuL t) (dynamicEdge xR tNext nuR t)) :
    waveRHSCellLM k xL xR nuL nuR tNext t R L A F i m U_dyn U_bg fHat_L fHat_R
        hR hL hA hF hUd hUb ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩ =
      waveELDGRHS xL xR nuL nuR tNext t R L A F i m U_dyn U_bg fHat_L fHat_R (fun _ ↦ 1) :=
  rfl

end Helpers

/-! ### Erratum 1: Literal `\eqref{eq: sspRK2_system}` (`algorithm_Q.tex:1233–1234`) -/

section SSPRK2Erratum

private lemma singleCell_init_zero_sum {nu : Fin 2 → Fin 2 → ℝ} {t0 tNext : ℝ}
    (ht : t0 ≤ tNext) (hnc : ∀ q : Fin 2, IsNonCrossingMesh unitCellMesh (nu q) t0 tNext) :
    let m := unitCellMesh
    let R := waveRightEigMatrix (fun _ ↦ (1 : ℝ))
    let L := waveLeftEigMatrix (fun _ ↦ (1 : ℝ))
    let U0 : Fin 2 → dgSpace 0 m := fun _ ↦ 0
    let one : Module.polyFunSubmodule ℝ 0 :=
      ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
    (∑ q : Fin 2,
      waveInitCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 1).castSucc)
        (nu q (0 : Fin 1).succ) tNext t0 ((upstreamMesh m (nu q) ht (hnc q)).leftEdge 0)
        ((upstreamMesh m (nu q) ht (hnc q)).rightEdge 0) R L 0 q (periodicWaveVec m 0 U0)
        (fun r c ↦ (unitWave_hR r c).continuous) (fun r c ↦ (unitWave_hL r c).continuous)
        (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) one) = 0 := by
  intro m R L U0 one
  have hinit : ∀ q : Fin 2,
      waveInitCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 1).castSucc)
        (nu q (0 : Fin 1).succ) tNext t0 ((upstreamMesh m (nu q) ht (hnc q)).leftEdge 0)
        ((upstreamMesh m (nu q) ht (hnc q)).rightEdge 0) R L 0 q (periodicWaveVec m 0 U0)
        (fun r c ↦ (unitWave_hR r c).continuous) (fun r c ↦ (unitWave_hL r c).continuous)
        (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) one = 0 := fun q ↦ by
    change ∫ x in _.._, dotProduct (eigPickupVec (R x) (L x) 0 q) (periodicWaveVec m 0 U0 x) *
      adjointPullback _ _ _ _ _ _ _ _ = 0
    have hU0_zero : ∀ x : ℝ, periodicWaveVec m 0 U0 x = 0 := fun x ↦ by
      change (fun c ↦ periodicExtend m.leftEnd m.domainLength (U0 c).1 x) = 0
      ext c; simp [periodicExtend_def, U0]
    simp_rw [hU0_zero, dotProduct_zero, zero_mul, intervalIntegral.integral_zero]
  rw [Fin.sum_univ_two, hinit 0, hinit 1, add_zero]

private lemma singleCell_rhs_const_source {nu : Fin 2 → Fin 2 → ℝ} (tNext tEval : ℝ)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos 1⟩ = nu q ⟨1, Nat.lt_succ_self 1⟩)
    (U_dyn U_bg : Fin 2 → ℝ → Fin 2 → ℝ) (fHat : Fin 2 → ℝ) :
    let m := unitCellMesh
    let R := waveRightEigMatrix (fun _ ↦ (1 : ℝ))
    let L := waveLeftEigMatrix (fun _ ↦ (1 : ℝ))
    let A := waveMatrix1D (fun _ ↦ (1 : ℝ))
    let one : Module.polyFunSubmodule ℝ 0 :=
      ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
    ∀ (hUd : ∀ q c, IntervalIntegrable (fun x ↦ U_dyn q x c) volume
        (dynamicEdge (m.leftEdge 0) tNext (nu q (0 : Fin 1).castSucc) tEval)
        (dynamicEdge (m.rightEdge 0) tNext (nu q (0 : Fin 1).succ) tEval))
      (hUb : ∀ q c, IntervalIntegrable (fun x ↦ U_bg q x c) volume
        (dynamicEdge (m.leftEdge 0) tNext (nu q (0 : Fin 1).castSucc) tEval)
        (dynamicEdge (m.rightEdge 0) tNext (nu q (0 : Fin 1).succ) tEval)),
    (∑ q : Fin 2,
      waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 1).castSucc)
        (nu q (0 : Fin 1).succ) tNext tEval R L A unitSourceF 0 q (U_dyn q) (U_bg q)
        (fHat q) (fHat q) unitWave_hR unitWave_hL unitWave_hA
        (unitWave_hF.comp (continuous_id.prodMk (continuous_const (y := tEval))))
        (hUd q) (hUb q) one) = 1 := by
  intro m R L A one hUd hUb
  have hcell : ∀ q : Fin 2,
      waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 1).castSucc)
        (nu q (0 : Fin 1).succ) tNext tEval R L A unitSourceF 0 q (U_dyn q) (U_bg q)
        (fHat q) (fHat q) unitWave_hR unitWave_hL unitWave_hA
        (unitWave_hF.comp (continuous_id.prodMk (continuous_const (y := tEval))))
        (hUd q) (hUb q) one = 1 / 2 := fun q ↦ by
    change waveELDGRHS (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 1).castSucc)
      (nu q (0 : Fin 1).succ) tNext tEval R L A unitSourceF 0 q (U_dyn q) (U_bg q)
      (fHat q) (fHat q) (fun _ ↦ 1) = 1 / 2
    rw [waveELDGRHS_const_one, sub_self, neg_zero, zero_add]
    have hderiv_zero : ∀ y : ℝ,
        deriv (fun z ↦ eigPickupVec (R z) (L z) 0 q) y = 0 := fun y ↦ by
      have hconst : (fun z ↦ eigPickupVec (R z) (L z) 0 q) =
          fun _ ↦ eigPickupVec (R 0) (L 0) 0 q := rfl
      rw [hconst, deriv_const]
    have hint1 : (∫ x in dynamicEdge (m.leftEdge 0) tNext (nu q (0 : Fin 1).castSucc) tEval..
          dynamicEdge (m.rightEdge 0) tNext (nu q (0 : Fin 1).succ) tEval,
        dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) 0 q) x)
          ((A x).mulVec (U_bg q x))) = 0 := by
      simp_rw [hderiv_zero, zero_dotProduct, intervalIntegral.integral_zero]
    have hval : ∀ x : ℝ,
        dotProduct (eigPickupVec (R x) (L x) 0 q) (unitSourceF x tEval) = 1 / 2 := by
      intro x
      rcases fin2_cases q with rfl | rfl
      · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 1) x)
            (waveLeftEigMatrix (fun _ ↦ 1) x) 0 0) (unitSourceF x tEval) = 1 / 2
        rw [waveEigPickup_00 (a_p := fun _ ↦ (1 : ℝ)) (x := x) (by norm_num)]
        simp [unitSourceF, dotProduct]
      · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 1) x)
            (waveLeftEigMatrix (fun _ ↦ 1) x) 0 1) (unitSourceF x tEval) = 1 / 2
        rw [waveEigPickup_01 (a_p := fun _ ↦ (1 : ℝ)) (x := x) (by norm_num)]
        simp [unitSourceF, dotProduct]
    have hnu_eq : nu q (0 : Fin 1).succ = nu q (0 : Fin 1).castSucc := (hnu_per q).symm
    have hlen : dynamicEdge (m.rightEdge 0) tNext (nu q (0 : Fin 1).succ) tEval -
        dynamicEdge (m.leftEdge 0) tNext (nu q (0 : Fin 1).castSucc) tEval = 1 := by
      simp only [dynamicEdge_def, hnu_eq]
      have hm_len : m.rightEdge 0 - m.leftEdge 0 = 1 := by
        have hw : m.rightEdge 0 - m.leftEdge 0 = (1 - 0) / ((1 : ℕ) : ℝ) :=
          uniformMesh1D_width zero_lt_one (by norm_num : 0 < 1) (0 : Fin 1)
        norm_num at hw
        exact hw
      linarith
    simp_rw [hint1, zero_add, hval, intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  rw [Fin.sum_univ_two, hcell 0, hcell 1]
  norm_num

private lemma singleCell_rhs_tNext_unit {nu alpha12 : Fin 2 → Fin 2 → ℝ}
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos 1⟩ = nu q ⟨1, Nat.lt_succ_self 1⟩)
    (halpha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos 1⟩ = alpha12 q ⟨1, Nat.lt_succ_self 1⟩)
    (dt : ℝ) (U1 : Fin 2 → dgSpace 0 unitCellMesh) :
    let m := unitCellMesh
    let R := waveRightEigMatrix (fun _ ↦ (1 : ℝ))
    let L := waveLeftEigMatrix (fun _ ↦ (1 : ℝ))
    let A := waveMatrix1D (fun _ ↦ (1 : ℝ))
    let one : Module.polyFunSubmodule ℝ 0 :=
      ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
    (∑ q : Fin 2,
      let fHat1 := periodicWaveLFNumFlux m 0 R L A (nu q) (alpha12 q) 0 q U1
      waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 1).castSucc)
        (nu q (0 : Fin 1).succ) dt dt R L A unitSourceF 0 q (periodicWaveVec m 0 U1)
        (periodicWaveVec m 0 U1) (fHat1 (0 : Fin 1).castSucc) (fHat1 (0 : Fin 1).succ)
        unitWave_hR unitWave_hL unitWave_hA
        (unitWave_hF.comp (continuous_id.prodMk (continuous_const (y := dt))))
        (fun c ↦ by
          simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
            (m.leftEdge 0) (m.rightEdge 0))
        (fun c ↦ by
          simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
            (m.leftEdge 0) (m.rightEdge 0)) one) = 1 := by
  intro m R L A one
  let fHatVal : Fin 2 → ℝ := fun q ↦
    periodicWaveLFNumFlux m 0 R L A (nu q) (alpha12 q) 0 q U1 (0 : Fin 1).castSucc
  have hf_per : ∀ q : Fin 2,
      periodicWaveLFNumFlux m 0 R L A (nu q) (alpha12 q) 0 q U1 (0 : Fin 1).succ = fHatVal q :=
    fun q ↦ (periodicWaveLFNumFlux_zero_eq_last m 0 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (hnu_per q) (halpha_per q) 0 q U1).symm
  have h_rhs := singleCell_rhs_const_source (nu := nu) dt dt hnu_per
    (fun _ ↦ periodicWaveVec m 0 U1) (fun _ ↦ periodicWaveVec m 0 U1) fHatVal
    (fun _ c ↦ by
      simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
        (m.leftEdge 0) (m.rightEdge 0))
    (fun _ c ↦ by
      simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
        (m.leftEdge 0) (m.rightEdge 0))
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans h_rhs
  dsimp only
  rw [hf_per q]

/-- **Erratum 1 (`algorithm_Q.tex:1233–1234`, `\eqref{eq: sspRK2_system}`)**: the literal formula
omits the $t^n$ stage RHS term $0.5\Delta t (L_{11}(t^n) + L_{12}(t^n))$, so on the unit periodic
cell $[0, 1]$ with $a \equiv 1$, $U^n = 0$, and constant unit source $F = (1, 0)^T$ (exact solution
$u^1(x, \Delta t) = \Delta t$), `literalSSPRK2WaveStep` produces total mass
$\Delta t / 2 \neq \Delta t$ for every $\Delta t > 0$, failing even first-order ODE consistency.
-/
theorem erratum_literalSSPRK2_ode_inconsistent {dt : ℝ} (hdt : 0 < dt) :
    let hnc := constVel_isNonCrossing unitCellMesh (fun q ↦ if q = 0 then 1 else -1) 0 dt
    let step := literalSSPRK2WaveStep unitCellMesh 0 unitNu hdt.le hnc
      (waveRightEigMatrix (fun _ ↦ 1)) (waveLeftEigMatrix (fun _ ↦ 1))
      (waveMatrix1D (fun _ ↦ 1)) unitWave_hR unitWave_hL unitWave_hA
      unitSourceF unitWave_hF (fun _ _ ↦ 0) (fun _ ↦ 0)
    dgTotalMass unitCellMesh 0 (step 0) = dt / 2 ∧
      dgTotalMass unitCellMesh 0 (step 0) ≠ dt := by
  intro hnc step
  let m := unitCellMesh
  let nu := unitNu
  let alpha12 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let R := waveRightEigMatrix (fun _ ↦ (1 : ℝ))
  let L := waveLeftEigMatrix (fun _ ↦ (1 : ℝ))
  let A := waveMatrix1D (fun _ ↦ (1 : ℝ))
  let U0 : Fin 2 → dgSpace 0 m := fun _ ↦ 0
  let one : Module.polyFunSubmodule ℝ 0 :=
    ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
  let U1 := forwardEulerWaveStep m 0 nu hdt.le hnc R L A
    unitWave_hR unitWave_hL unitWave_hA unitSourceF unitWave_hF alpha12 U0
  have hmass : dgTotalMass m 0 (step 0) = dt / 2 := by
    rw [dgTotalMass_apply, Fin.sum_univ_one]
    have hcell := intervalIntegral_waveStepOfFunctional m 0 (fun ii jj ↦
      ∑ q : Fin 2,
        let up := upstreamMesh m (nu q) hdt.le (hnc q)
        let fHat1 := periodicWaveLFNumFlux m 0 R L A (nu q) (alpha12 q) ii q U1
        waveInitCellLM 0 (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
            dt 0 (up.leftEdge jj) (up.rightEdge jj) R L ii q (periodicWaveVec m 0 U0)
            (fun r c ↦ (unitWave_hR r c).continuous) (fun r c ↦ (unitWave_hL r c).continuous)
            (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) +
          ((dt - 0) / 2) •
            waveRHSCellLM 0 (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
              dt dt R L A unitSourceF ii q (periodicWaveVec m 0 U1) (periodicWaveVec m 0 U1)
              (fHat1 jj.castSucc) (fHat1 jj.succ) unitWave_hR unitWave_hL unitWave_hA
              (unitWave_hF.comp (continuous_id.prodMk (continuous_const (y := dt))))
              (fun c ↦ by
                simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
                  (m.leftEdge jj) (m.rightEdge jj))
              (fun c ↦ by
                simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
                  (m.leftEdge jj) (m.rightEdge jj))) 0 0 one
    change (∫ x in m.leftEdge 0..m.rightEdge 0, (step 0).1 x * 1) = _ at hcell
    simp only [mul_one, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, sub_zero] at hcell
    rw [hcell]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine Eq.trans (congrArg₂ (· + ·)
      (singleCell_init_zero_sum hdt.le hnc)
      (congrArg (dt / 2 * ·)
        (singleCell_rhs_tNext_unit (fun _ ↦ rfl) (fun _ ↦ rfl) dt U1))) ?_
    ring
  exact ⟨hmass, by rw [hmass]; linarith⟩

/-- **Repaired SSPRK2 consistency**: under the same setup as
`erratum_literalSSPRK2_ode_inconsistent`, `ssprk2WaveStep` (which includes the $t^n$ stage RHS term
with weight $0.5\Delta t$) yields the exact increment $\Delta t$. -/
theorem repaired_ssprk2_ode_consistent {dt : ℝ} (hdt : 0 < dt) :
    let m := unitCellMesh
    let nu : Fin 2 → Fin 2 → ℝ := fun q _ ↦ if q = 0 then 1 else -1
    let alpha12 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let R := waveRightEigMatrix (fun _ ↦ (1 : ℝ))
    let L := waveLeftEigMatrix (fun _ ↦ (1 : ℝ))
    let A := waveMatrix1D (fun _ ↦ (1 : ℝ))
    let hnc := constVel_isNonCrossing m (fun q ↦ if q = 0 then 1 else -1) 0 dt
    let U0 : Fin 2 → dgSpace 0 m := fun _ ↦ 0
    let step := ssprk2WaveStep m 0 nu hdt.le hnc R L A
      unitWave_hR unitWave_hL unitWave_hA unitSourceF unitWave_hF alpha12 U0
    dgTotalMass m 0 (step 0) = dt := by
  intro m nu alpha12 R L A hnc U0 step
  let one : Module.polyFunSubmodule ℝ 0 :=
    ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
  let U1 := forwardEulerWaveStep m 0 nu hdt.le hnc R L A
    unitWave_hR unitWave_hL unitWave_hA unitSourceF unitWave_hF alpha12 U0
  rw [dgTotalMass_apply, Fin.sum_univ_one]
  have hcell := intervalIntegral_waveStepOfFunctional m 0 (fun ii jj ↦
    ∑ q : Fin 2,
      let up := upstreamMesh m (nu q) hdt.le (hnc q)
      let U_proj := projectWaveToMesh m up 0 U0
      let fHat0 := periodicWaveLFNumFlux up 0 R L A (nu q) (alpha12 q) ii q U_proj
      let fHat1 := periodicWaveLFNumFlux m 0 R L A (nu q) (alpha12 q) ii q U1
      waveInitCellLM 0 (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
          dt 0 (up.leftEdge jj) (up.rightEdge jj) R L ii q (periodicWaveVec m 0 U0)
          (fun r c ↦ (unitWave_hR r c).continuous) (fun r c ↦ (unitWave_hL r c).continuous)
          (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) +
        ((dt - 0) / 2) •
          waveRHSCellLM 0 (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
            dt 0 R L A unitSourceF ii q (periodicWaveVec up 0 U_proj) (periodicWaveVec m 0 U0)
            (fHat0 jj.castSucc) (fHat0 jj.succ) unitWave_hR unitWave_hL unitWave_hA
            (unitWave_hF.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))
            (fun c ↦ intervalIntegrable_periodicWaveVec up 0 U_proj c _ _)
            (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) +
        ((dt - 0) / 2) •
          waveRHSCellLM 0 (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
            dt dt R L A unitSourceF ii q (periodicWaveVec m 0 U1) (periodicWaveVec m 0 U1)
            (fHat1 jj.castSucc) (fHat1 jj.succ) unitWave_hR unitWave_hL unitWave_hA
            (unitWave_hF.comp (continuous_id.prodMk (continuous_const (y := dt))))
            (fun c ↦ by
              simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
                (m.leftEdge jj) (m.rightEdge jj))
            (fun c ↦ by
              simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m 0 U1 c
                (m.leftEdge jj) (m.rightEdge jj))) 0 0 one
  change (∫ x in m.leftEdge 0..m.rightEdge 0, (step 0).1 x * 1) = _ at hcell
  simp only [mul_one, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, sub_zero] at hcell
  rw [hcell]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  let fHat0Val : Fin 2 → ℝ := fun q ↦
    let up := upstreamMesh m (nu q) hdt.le (hnc q)
    periodicWaveLFNumFlux up 0 R L A (nu q) (alpha12 q) 0 q (projectWaveToMesh m up 0 U0)
      (0 : Fin 1).castSucc
  have hf0_per : ∀ q : Fin 2,
      let up := upstreamMesh m (nu q) hdt.le (hnc q)
      periodicWaveLFNumFlux up 0 R L A (nu q) (alpha12 q) 0 q (projectWaveToMesh m up 0 U0)
        (0 : Fin 1).succ = fHat0Val q := fun q ↦ by
    let up := upstreamMesh m (nu q) hdt.le (hnc q)
    exact (periodicWaveLFNumFlux_zero_eq_last up 0 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rfl rfl 0 q _).symm
  have hrhs0 : (∑ q : Fin 2,
      let up := upstreamMesh m (nu q) hdt.le (hnc q)
      let U_proj := projectWaveToMesh m up 0 U0
      let fHat0 := periodicWaveLFNumFlux up 0 R L A (nu q) (alpha12 q) 0 q U_proj
      waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 1).castSucc)
        (nu q (0 : Fin 1).succ) dt 0 R L A unitSourceF 0 q (periodicWaveVec up 0 U_proj)
        (periodicWaveVec m 0 U0) (fHat0 (0 : Fin 1).castSucc) (fHat0 (0 : Fin 1).succ)
        unitWave_hR unitWave_hL unitWave_hA
        (unitWave_hF.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))
        (fun c ↦ intervalIntegrable_periodicWaveVec up 0 U_proj c _ _)
        (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) one) = 1 := by
    have h_rhs := singleCell_rhs_const_source (nu := nu) dt 0 (fun _ ↦ rfl)
      (fun q ↦ periodicWaveVec (upstreamMesh m (nu q) hdt.le (hnc q)) 0
        (projectWaveToMesh m (upstreamMesh m (nu q) hdt.le (hnc q)) 0 U0))
      (fun _ ↦ periodicWaveVec m 0 U0) fHat0Val
      (fun q c ↦ intervalIntegrable_periodicWaveVec _ 0 _ c _ _)
      (fun _ c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _)
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans h_rhs
    dsimp only
    rw [hf0_per q]
  rw [singleCell_init_zero_sum hdt.le hnc, hrhs0,
    singleCell_rhs_tNext_unit (fun _ ↦ rfl) (fun _ ↦ rfl) dt U1]
  ring

end SSPRK2Erratum

/-! ### Erratum 2: Appendix Moving-Basis Moment (`appendix.tex:30–35`) -/

section AppendixBasisErratum

/-- **Exact Jacobian-scaled moving-basis moment identity** (repairing `appendix.tex:31–35`):
if $\{\Psi_{j, l}\}_{l=0}^k$ is an $L^2(I_j)$-orthonormal basis of $P^k(I_j)$ and
$\psi^{(1)}_{j,l}(x, t) = \Psi_{j,l}(\xi(x, t))$ is pulled back linearly onto the dynamic interval
$\tilde{I}_j^{(1)}(t) = [\tilde{x}_L(t), \tilde{x}_R(t)]$, then any expansion
$u_h(x) = \sum_{l=0}^k c_l\,\psi^{(1)}_{j,l}(x, t)$ satisfies
$$\int_{\tilde{I}_j^{(1)}(t)} u_h(x)\,\psi^{(1)}_{j,m}(x, t)\,dx =
\frac{|\tilde{I}_j^{(1)}(t)|}{|I_j|}\,c_m.$$ -/
theorem moving_basis_moment_scaled {k : ℕ} {xL xR nuL nuR tNext t : ℝ}
    (hx : xL < xR)
    (hdxt : dynamicEdge xL tNext nuL t < dynamicEdge xR tNext nuR t)
    (Ψ : Fin (k + 1) → Module.polyFunSubmodule ℝ k)
    (horth : ∀ l m : Fin (k + 1),
      ∫ ξ in xL..xR, (Ψ l).1 ξ * (Ψ m).1 ξ = if l = m then 1 else 0)
    (c : Fin (k + 1) → ℝ) (m : Fin (k + 1)) :
    let ψ : Fin (k + 1) → ℝ → ℝ := fun l x ↦
      adjointPullback xL xR nuL nuR tNext (Ψ l).1 x t
    let xLt := dynamicEdge xL tNext nuL t
    let xRt := dynamicEdge xR tNext nuR t
    (∫ x in xLt..xRt, (∑ l : Fin (k + 1), c l * ψ l x) * ψ m x) =
      ((xRt - xLt) / (xR - xL)) * c m := by
  intro ψ xLt xRt
  have hdx : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hdxt_ne : xRt - xLt ≠ 0 := sub_ne_zero.mpr hdxt.ne'
  have hψ_cont : ∀ l : Fin (k + 1), Continuous (ψ l) := fun l ↦ by
    have hΨ :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (Ψ l).2).1.continuous
    have hξ : Continuous (fun x ↦ adjointPullbackCoord xL xR nuL nuR tNext x t) :=
      continuous_id.sub ((Continuous.mul
        ((continuous_const.mul ((continuous_id.sub continuous_const).div_const _)).add
          (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)))
        continuous_const))
    exact hΨ.comp hξ
  have h_sum_int : ∀ l ∈ (Finset.univ : Finset (Fin (k + 1))),
      IntervalIntegrable (fun x ↦ c l * (ψ l x * ψ m x)) volume xLt xRt := fun l _ ↦
    (continuous_const.mul ((hψ_cont l).mul (hψ_cont m))).intervalIntegrable xLt xRt
  have h_fun : (fun x ↦ (∑ l : Fin (k + 1), c l * ψ l x) * ψ m x) =
      fun x ↦ ∑ l : Fin (k + 1), c l * (ψ l x * ψ m x) := by
    ext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
  rw [h_fun, intervalIntegral.integral_finsetSum h_sum_int]
  have hgram : ∀ l : Fin (k + 1),
      (∫ x in xLt..xRt, ψ l x * ψ m x) =
        ((xRt - xLt) / (xR - xL)) * (if l = m then 1 else 0) := fun l ↦ by
    let α : ℝ := (xR - xL) / (xRt - xLt)
    let β : ℝ := xL - α * xLt
    have hcoord : ∀ x : ℝ, adjointPullbackCoord xL xR nuL nuR tNext x t = β + α * x := fun x ↦ by
      rw [adjointPullbackCoord_eq_affine hdxt_ne]
      change xL + (xR - xL) * ((x - xLt) / (xRt - xLt)) =
        (xL - (xR - xL) / (xRt - xLt) * xLt) + (xR - xL) / (xRt - xLt) * x
      ring
    have hψ_prod : (fun x ↦ ψ l x * ψ m x) =
        fun x ↦ (fun ξ ↦ (Ψ l).1 ξ * (Ψ m).1 ξ) (β + α * x) := by
      ext x
      simp only [ψ, adjointPullback_def, hcoord x]
    have ha_left : β + α * xLt = xL := by simp only [β]; ring
    have ha_right : β + α * xRt = xR := by
      simp only [β, α]
      field_simp [hdxt_ne]
      ring
    have hcov := intervalIntegral.smul_integral_comp_add_mul
      (fun ξ ↦ (Ψ l).1 ξ * (Ψ m).1 ξ) α β (a := xLt) (b := xRt)
    rw [ha_left, ha_right, horth l m, smul_eq_mul] at hcov
    rw [hψ_prod]
    have hα_ne : α ≠ 0 := div_ne_zero hdx hdxt_ne
    calc ∫ x in xLt..xRt, (Ψ l).1 (β + α * x) * (Ψ m).1 (β + α * x)
        = (α * ∫ x in xLt..xRt, (Ψ l).1 (β + α * x) * (Ψ m).1 (β + α * x)) / α := by
          field_simp [hα_ne]
      _ = (if l = m then (1 : ℝ) else 0) / α := by rw [hcov]
      _ = ((xRt - xLt) / (xR - xL)) * (if l = m then 1 else 0) := by
          simp only [α]
          field_simp [hdx, hdxt_ne]
  have hterm : ∀ l : Fin (k + 1),
      (∫ x in xLt..xRt, c l * (ψ l x * ψ m x)) =
        if l = m then ((xRt - xLt) / (xR - xL)) * c m else 0 := fun l ↦ by
    rw [intervalIntegral.integral_const_mul, hgram l]
    split_ifs with h
    · subst h; ring
    · simp
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_ite_eq']
  simp

/-- **Erratum 2 (`appendix.tex:30–35`, `\eqref{representation of basis}`)**: even for the normalized
orthonormal degree-$0$ basis $\Psi_0 \equiv 1$ on $I_j = [0, 1]$, when $\nu_L = 0, \nu_R = 1$,
$t^{n+1} = 1$, and $t = 1/2$, the dynamic cell $\tilde{I}_j^{(1)}(1/2) = [0, 1/2]$ has length
$1/2 \neq 1$, so the unscaled moment identity of `appendix.tex:35` gives $1/2 \neq 1 = c_0$. -/
theorem erratum_appendix_basis_unscaled_false :
    let Ψ : Fin 1 → Module.polyFunSubmodule ℝ 0 :=
      fun _ ↦ ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
    let ψ : Fin 1 → ℝ → ℝ := fun l x ↦ adjointPullback 0 1 0 1 1 (Ψ l).1 x (1 / 2)
    let xLt := dynamicEdge 0 1 0 (1 / 2)
    let xRt := dynamicEdge 1 1 1 (1 / 2)
    let c : Fin 1 → ℝ := fun _ ↦ 1
    (∀ l m : Fin 1, ∫ ξ in (0 : ℝ)..1, (Ψ l).1 ξ * (Ψ m).1 ξ = if l = m then 1 else 0) ∧
      (∫ x in xLt..xRt, (∑ l : Fin 1, c l * ψ l x) * ψ 0 x) = 1 / 2 ∧
      (∫ x in xLt..xRt, (∑ l : Fin 1, c l * ψ l x) * ψ 0 x) ≠ c 0 := by
  intro Ψ ψ xLt xRt c
  have horth : ∀ l m : Fin 1,
      ∫ ξ in (0 : ℝ)..1, (Ψ l).1 ξ * (Ψ m).1 ξ = if l = m then 1 else 0 := fun l m ↦ by
    fin_cases l; fin_cases m
    simp [Ψ]
  have hdxt : xLt < xRt := by
    simp only [xLt, xRt, dynamicEdge_def]
    norm_num
  have hscaled := moving_basis_moment_scaled (xL := 0) (xR := 1) (nuL := 0) (nuR := 1)
    (tNext := 1) (t := 1 / 2) zero_lt_one hdxt Ψ horth c 0
  dsimp only at hscaled
  have hval : (xRt - xLt) / (1 - 0) * c 0 = 1 / 2 := by
    simp only [xLt, xRt, dynamicEdge_def, c]
    norm_num
  rw [hval] at hscaled
  exact ⟨horth, hscaled, by rw [hscaled]; norm_num [c]⟩

end AppendixBasisErratum

/-! ### Erratum 3: Mass Conservation Theorem (`algorithm_Q.tex:1437–1445`) -/

section MassConservationErratum

/-- **Erratum 3a (`algorithm_Q.tex:1437–1445`, Theorem "Mass conservation")**: the literal theorem
statement omits $F = 0$ (though the proof immediately assumes $F = 0$). For a unit periodic source
$F = (1, 0)^T$ and $\Delta t = 1$, global mass changes from $0$ to $1 \neq 0$. -/
theorem erratum_thm_mass_conservation_requires_F_zero :
    let hnc := constVel_isNonCrossing unitCellMesh (fun q ↦ if q = 0 then 1 else -1) 0 1
    let step := forwardEulerWaveStep unitCellMesh 0 unitNu zero_le_one hnc
      (waveRightEigMatrix (fun _ ↦ 1)) (waveLeftEigMatrix (fun _ ↦ 1))
      (waveMatrix1D (fun _ ↦ 1)) unitWave_hR unitWave_hL unitWave_hA
      unitSourceF unitWave_hF (fun _ _ ↦ 0) (fun _ ↦ 0)
    dgTotalMass unitCellMesh 0 (step 0) = 1 ∧
      dgTotalMass unitCellMesh 0 (step 0) ≠ dgTotalMass unitCellMesh 0 0 := by
  intro hnc step
  let m := unitCellMesh
  have hbal := forwardEulerWaveStep_mass_balance m 0 unitNu (fun _ _ ↦ 0) zero_le_one hnc
    (waveRightEigMatrix (fun _ ↦ 1)) (waveLeftEigMatrix (fun _ ↦ 1))
    (waveMatrix1D (fun _ ↦ 1)) unitWave_hR unitWave_hL unitWave_hA
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x ↦ waveRightEigMatrix_mul_left (x := x) one_ne_zero)
    (fun _ ↦ rfl) (fun _ ↦ rfl) unitSourceF unitWave_hF (fun _ _ ↦ rfl) (fun _ ↦ 0) 0
  have hU0 : dgTotalMass m 0 0 = 0 := by
    change ∑ j : Fin 1, ∫ x in m.leftEdge j..m.rightEdge j, (0 : ℝ → ℝ) x = 0
    simp
  have hm_len : m.rightEnd - m.leftEnd = 1 := by
    change (uniformMesh1D 0 1 zero_lt_one 1 zero_lt_one).rightEnd -
      (uniformMesh1D 0 1 zero_lt_one 1 zero_lt_one).leftEnd = 1
    rw [uniformMesh1D_leftEnd, uniformMesh1D_rightEnd]; norm_num
  have hF_int : (∫ x in m.leftEnd..m.rightEnd, unitSourceF x 0 0) = 1 := by
    have hF0 : (fun x ↦ unitSourceF x 0 0) = fun _ ↦ 1 := rfl
    rw [hF0, intervalIntegral.integral_const, smul_eq_mul, hm_len, mul_one]
  rw [hU0, hF_int, sub_zero, one_mul, zero_add] at hbal
  exact ⟨hbal, by rw [hbal, hU0]; exact one_ne_zero⟩

/-- **Erratum 3b (`algorithm_Q.tex:1439`, local cell invariance fails even for $F = 0$)**:
on the periodic Example 4 system with $a(x) = 2 + \sin x$ on $[0, 2\pi]$ ($N = 4$, $k = 0$),
Eulerian mesh $\nu = 0$, Lax–Friedrichs dissipation $\alpha_{12}(x_{j+1/2}) = a(x_{j+1/2})$
(`algorithm_Q.tex:704`), $\Delta t = \pi/4$, and initial data $U_0 = (0, 1)$, cell
$I_0 = [0, \pi/2]$ gains nonzero first-component mass $5\pi/4 \neq 0$. -/
theorem erratum_local_cell_mass_ne :
    let m := uniformMesh1D 0 (2 * Real.pi) Real.two_pi_pos 4 (by norm_num)
    let a_p : ℝ → ℝ := fun x ↦ 2 + Real.sin x
    let nu : Fin 2 → Fin 5 → ℝ := fun _ _ ↦ 0
    let alpha12 : Fin 2 → Fin 5 → ℝ := fun _ face ↦ a_p (m.nodes face)
    let R := waveRightEigMatrix a_p
    let L := waveLeftEigMatrix a_p
    let A := waveMatrix1D a_p
    let hnc := constVel_isNonCrossing m (fun _ ↦ 0) 0 (Real.pi / 4)
    let ha_cd : ContDiff ℝ 1 a_p := contDiff_const.add Real.contDiff_sin
    let ha_ne : ∀ x : ℝ, a_p x ≠ 0 := fun x ↦ by
      have h1 : -1 ≤ Real.sin x := Real.neg_one_le_sin x
      dsimp only [a_p]; linarith
    let hR := waveRightEigMatrix_contDiff ha_cd
    let hL := waveLeftEigMatrix_contDiff ha_cd ha_ne
    let hA := waveMatrix1D_contDiff ha_cd
    let U0 : Fin 2 → dgSpace 0 m := fun i ↦
      if i = 0 then 0
      else ⟨fun _ ↦ 1, FiniteElement.const_mem_brokenPolySubmodule volume 0 m.cell 1⟩
    (∫ x in m.leftEdge 0..m.rightEdge 0,
      (forwardEulerWaveStep m 0 nu (by positivity) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U0 0).1 x) = 5 * Real.pi / 4 ∧
    (∫ x in m.leftEdge 0..m.rightEdge 0,
      (forwardEulerWaveStep m 0 nu (by positivity) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U0 0).1 x) ≠
      ∫ x in m.leftEdge 0..m.rightEdge 0, (U0 0).1 x := by
  intro m a_p nu alpha12 R L A hnc ha_cd ha_ne hR hL hA U0
  let dt : ℝ := Real.pi / 4
  have hdt : 0 ≤ dt := by positivity
  let one : Module.polyFunSubmodule ℝ 0 :=
    ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
  have hU0_per : ∀ x : ℝ, periodicWaveVec m 0 U0 x = fun c ↦ if c = 0 then 0 else 1 := fun x ↦ by
    change (fun c ↦ periodicExtend m.leftEnd m.domainLength (U0 c).1 x) = _
    ext c
    rcases fin2_cases c with rfl | rfl <;> simp [periodicExtend_def, U0]
  have hstep := intervalIntegral_waveStepOfFunctional m 0
    (singleEvalWaveCellLM m 0 nu hdt hnc ⟨le_rfl, hdt⟩ R L A hR hL hA
      (fun _ _ _ ↦ 0) continuous_const alpha12 U0 U0) 0 0 one
  change (∫ x in m.leftEdge 0..m.rightEdge 0,
    (forwardEulerWaveStep m 0 nu hdt hnc R L A hR hL hA (fun _ _ _ ↦ 0)
      continuous_const alpha12 U0 0).1 x * 1) =
    (∑ q : Fin 2, (_ : Module.polyFunSubmodule ℝ 0 →ₗ[ℝ] ℝ)) one at hstep
  simp only [mul_one, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, sub_zero] at hstep
  have hinit_sum : (∑ q : Fin 2,
      waveInitCellLM 0 (m.leftEdge 0) (m.rightEdge 0) 0 0 dt 0
        ((upstreamMesh m (nu q) hdt (hnc q)).leftEdge 0)
        ((upstreamMesh m (nu q) hdt (hnc q)).rightEdge 0) R L 0 q (periodicWaveVec m 0 U0)
        (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
        (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) one) = 0 := by
    have hterm : ∀ q : Fin 2,
        waveInitCellLM 0 (m.leftEdge 0) (m.rightEdge 0) 0 0 dt 0
          ((upstreamMesh m (nu q) hdt (hnc q)).leftEdge 0)
          ((upstreamMesh m (nu q) hdt (hnc q)).rightEdge 0) R L 0 q (periodicWaveVec m 0 U0)
          (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
          (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) one =
          ∫ x in m.leftEdge 0..m.rightEdge 0,
            dotProduct (eigPickupVec (R x) (L x) 0 q) (fun c ↦ if c = 0 then 0 else 1) :=
      fun q ↦ by
        change ∫ x in dynamicEdge (m.leftEdge 0) dt 0 0..dynamicEdge (m.rightEdge 0) dt 0 0,
          dotProduct (eigPickupVec (R x) (L x) 0 q) (periodicWaveVec m 0 U0 x) *
            adjointPullback _ _ _ _ _ (fun _ ↦ 1) x 0 = _
        simp only [dynamicEdge_def, mul_zero, add_zero, adjointPullback_const, mul_one, hU0_per]
    rw [Fin.sum_univ_two, hterm 0, hterm 1]
    have hint : ∀ q : Fin 2, IntervalIntegrable
        (fun x ↦ dotProduct (eigPickupVec (R x) (L x) 0 q) (fun c ↦ if c = 0 then 0 else 1))
        volume (m.leftEdge 0) (m.rightEdge 0) := fun q ↦ by
      have heq : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) 0 q)
            (fun c ↦ if c = 0 then 0 else 1)) =
          fun x ↦ eigPickupVec (R x) (L x) 0 q 1 := by
        ext x; simp [dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact (((hR 0 q).continuous.mul (hL q 1).continuous)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (hint 0) (hint 1)]
    have hzero : (fun x ↦
          dotProduct (eigPickupVec (R x) (L x) 0 0) (fun c ↦ if c = 0 then 0 else 1) +
            dotProduct (eigPickupVec (R x) (L x) 0 1) (fun c ↦ if c = 0 then 0 else 1)) =
        fun _ ↦ 0 := by
      ext x
      rw [eigPickup_dotProduct_sum (waveRightEigMatrix_mul_left (ha_ne x)) 0
        (fun c ↦ if c = 0 then 0 else 1)]
      rfl
    rw [hzero, intervalIntegral.integral_zero]
  have hup_node : ∀ q : Fin 2, ∀ r : Fin 5,
      (upstreamMesh m (nu q) hdt (hnc q)).nodes r = m.nodes r := fun q r ↦ by
    change dynamicEdge (m.nodes r) dt (nu q r) 0 = m.nodes r
    rw [dynamicEdge_def]
    simp [nu]
  have hproj_const : ∀ q : Fin 2, ∀ j : Fin 4, ∀ c : Fin 2,
      cellPoly (upstreamMesh m (nu q) hdt (hnc q)) 0 j
          (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0 c) =
        ⟨fun _ ↦ if c = 0 then 0 else 1, FiniteElement.const_mem_polyFunSubmodule 0 _⟩ :=
    fun q j c ↦ by
      let up := upstreamMesh m (nu q) hdt (hnc q)
      change cellPoly up 0 j
        (l2Proj up 0 (periodicExtend m.leftEnd m.domainLength (U0 c).1) _) = _
      rw [cellPoly_l2Proj]
      symm
      refine FiniteElement.l2RieszRepLM_unique volume 0 (up.isCompact_cell j)
        (up.interior_cell_nonempty j) fun φ ↦ ?_
      have hfu : periodicExtend m.leftEnd m.domainLength (U0 c).1 =
          fun _ ↦ if c = 0 then (0 : ℝ) else 1 := by
        ext x
        rcases fin2_cases c with rfl | rfl <;> simp [U0, periodicExtend_def]
      simp [hfu]
  have hf_val : ∀ q : Fin 2, ∀ face : Fin 5,
      periodicWaveLFNumFlux (upstreamMesh m (nu q) hdt (hnc q)) 0 R L A (nu q) (alpha12 q) 0 q
          (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0) face =
        dotProduct (eigPickupVec (R (m.nodes face)) (L (m.nodes face)) 0 q)
          ((A (m.nodes face)).mulVec (fun c ↦ if c = 0 then 0 else 1)) := fun q face ↦ by
    let up := upstreamMesh m (nu q) hdt (hnc q)
    let U_p := projectWaveToMesh m up 0 U0
    have htr_m : (fun c ↦ periodicTraceMinus up 0 (U_p c) face) =
        fun c ↦ if c = 0 then 0 else 1 := by
      ext c
      change (if hq : face.val = 0 then
          (cellPoly up 0 ⟨4 - 1, Nat.sub_lt up.pos Nat.one_pos⟩ (U_p c)).1 _
        else
          (cellPoly up 0 ⟨face.val - 1, by omega⟩ (U_p c)).1 _) = _
      by_cases h0 : face.val = 0
      · rw [dite_eq_left h0, hproj_const q ⟨4 - 1, Nat.sub_lt up.pos Nat.one_pos⟩ c]
      · rw [dite_eq_right h0, hproj_const q ⟨face.val - 1, by omega⟩ c]
    have htr_p : (fun c ↦ periodicTracePlus up 0 (U_p c) face) =
        fun c ↦ if c = 0 then 0 else 1 := by
      ext c
      change (if hq : face.val < 4 then
          (cellPoly up 0 ⟨face.val, hq⟩ (U_p c)).1 _
        else
          (cellPoly up 0 ⟨0, up.pos⟩ (U_p c)).1 _) = _
      by_cases hlt : face.val < 4
      · rw [dite_eq_left hlt, hproj_const q ⟨face.val, hlt⟩ c]
      · rw [dite_eq_right hlt, hproj_const q ⟨0, up.pos⟩ c]
    change dotProduct (eigPickupVec (R (up.nodes face)) (L (up.nodes face)) 0 q)
      (fun k ↦ (1 / 2 : ℝ) *
        (((A (up.nodes face)).mulVec (fun c ↦ periodicTracePlus up 0 (U_p c) face) k -
            nu q face * periodicTracePlus up 0 (U_p k) face) +
          ((A (up.nodes face)).mulVec (fun c ↦ periodicTraceMinus up 0 (U_p c) face) k -
            nu q face * periodicTraceMinus up 0 (U_p k) face) -
          alpha12 q face *
            (periodicTracePlus up 0 (U_p k) face - periodicTraceMinus up 0 (U_p k) face))) = _
    rw [hup_node q face, htr_m, htr_p]
    have h0_nu : nu q face = 0 := rfl
    rw [h0_nu]
    congr 1
    ext r
    have htr_mr : periodicTraceMinus up 0 (U_p r) face = if r = 0 then 0 else 1 := congrFun htr_m r
    have htr_pr : periodicTracePlus up 0 (U_p r) face = if r = 0 then 0 else 1 := congrFun htr_p r
    rw [htr_mr, htr_pr]
    ring
  have hrhs_term : ∀ q : Fin 2,
      waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) 0 0 dt 0 R L A (fun _ _ _ ↦ 0) 0 q
          (periodicWaveVec (upstreamMesh m (nu q) hdt (hnc q)) 0
            (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0))
          (periodicWaveVec m 0 U0)
          (periodicWaveLFNumFlux (upstreamMesh m (nu q) hdt (hnc q)) 0 R L A (nu q) (alpha12 q)
            0 q (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0)
            (0 : Fin 4).castSucc)
          (periodicWaveLFNumFlux (upstreamMesh m (nu q) hdt (hnc q)) 0 R L A (nu q) (alpha12 q)
            0 q (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0)
            (0 : Fin 4).succ)
          hR hL hA continuous_const
          (fun c ↦ intervalIntegrable_periodicWaveVec _ 0 _ c _ _)
          (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) one =
        -(dotProduct (eigPickupVec (R (m.nodes 1)) (L (m.nodes 1)) 0 q)
            ((A (m.nodes 1)).mulVec (fun c ↦ if c = 0 then 0 else 1)) -
          dotProduct (eigPickupVec (R (m.nodes 0)) (L (m.nodes 0)) 0 q)
            ((A (m.nodes 0)).mulVec (fun c ↦ if c = 0 then 0 else 1))) +
          ∫ x in m.leftEdge 0..m.rightEdge 0,
            dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) 0 q) x)
              ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1)) := fun q ↦ by
    change waveELDGRHS (m.leftEdge 0) (m.rightEdge 0) 0 0 dt 0 R L A (fun _ _ _ ↦ 0) 0 q
      _ _ _ _ (fun _ ↦ 1) = _
    rw [waveELDGRHS_const_one]
    have hdyn_l : dynamicEdge (m.leftEdge 0) dt 0 0 = m.leftEdge 0 := by
      simp [dynamicEdge_def]
    have hdyn_r : dynamicEdge (m.rightEdge 0) dt 0 0 = m.rightEdge 0 := by
      simp [dynamicEdge_def]
    have hf0 : periodicWaveLFNumFlux (upstreamMesh m (nu q) hdt (hnc q)) 0 R L A (nu q) (alpha12 q)
          0 q (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0)
          (0 : Fin 4).castSucc =
        dotProduct (eigPickupVec (R (m.nodes 0)) (L (m.nodes 0)) 0 q)
          ((A (m.nodes 0)).mulVec (fun c ↦ if c = 0 then 0 else 1)) := hf_val q 0
    have hf1 : periodicWaveLFNumFlux (upstreamMesh m (nu q) hdt (hnc q)) 0 R L A (nu q) (alpha12 q)
          0 q (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0)
          (0 : Fin 4).succ =
        dotProduct (eigPickupVec (R (m.nodes 1)) (L (m.nodes 1)) 0 q)
          ((A (m.nodes 1)).mulVec (fun c ↦ if c = 0 then 0 else 1)) := hf_val q 1
    have hF0 : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) 0 q)
        ((fun (_ _ : ℝ) (_ : Fin 2) ↦ (0 : ℝ)) x 0)) = fun _ ↦ 0 := by
      ext x; simp
    rw [hdyn_l, hdyn_r, hf0, hf1, hF0, intervalIntegral.integral_zero, add_zero]
    simp_rw [hU0_per]
  have hrhs_sum : (∑ q : Fin 2,
      waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 4).castSucc)
        (nu q (0 : Fin 4).succ) dt 0 R L A (fun _ _ _ ↦ 0) 0 q
        (periodicWaveVec (upstreamMesh m (nu q) hdt (hnc q)) 0
          (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0))
        (periodicWaveVec m 0 U0)
        (periodicWaveLFNumFlux (upstreamMesh m (nu q) hdt (hnc q)) 0 R L A (nu q) (alpha12 q)
          0 q (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0)
          (0 : Fin 4).castSucc)
        (periodicWaveLFNumFlux (upstreamMesh m (nu q) hdt (hnc q)) 0 R L A (nu q) (alpha12 q)
          0 q (projectWaveToMesh m (upstreamMesh m (nu q) hdt (hnc q)) 0 U0)
          (0 : Fin 4).succ)
        hR hL hA continuous_const
        (fun c ↦ intervalIntegrable_periodicWaveVec _ 0 _ c _ _)
        (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U0 c _ _) one) = 5 := by
    have h0 := hrhs_term 0
    have h1 := hrhs_term 1
    change _ = _ at h0 h1
    rw [Fin.sum_univ_two]
    refine Eq.trans (congrArg₂ (· + ·) h0 h1) ?_
    have hint_A : ∀ q : Fin 2, IntervalIntegrable
        (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) 0 q) x)
          ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1)))
        volume (m.leftEdge 0) (m.rightEdge 0) := fun q ↦ by
      have hcd : ContDiff ℝ 1 (fun y ↦ eigPickupVec (R y) (L y) 0 q) := by
        rw [contDiff_pi]; intro c; exact (hR 0 q).mul (hL q c)
      have hAU : Continuous (fun x ↦ (A x).mulVec (fun c ↦ if c = 0 then 0 else 1)) := by
        refine continuous_pi fun r ↦ ?_
        have heq : (fun x ↦ (A x).mulVec (fun c ↦ if c = 0 then 0 else 1) r) =
            fun x ↦ A x r 1 := funext fun x ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [heq]
        exact (hA r 1).continuous
      exact ((hcd.continuous_deriv le_rfl).dotProduct hAU).intervalIntegrable _ _
    have hvol : (∫ x in m.leftEdge 0..m.rightEdge 0,
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) 0 0) x)
            ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1))) +
        (∫ x in m.leftEdge 0..m.rightEdge 0,
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) 0 1) x)
            ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1))) = 0 := by
      rw [← intervalIntegral.integral_add (hint_A 0) (hint_A 1)]
      have hzero : (fun x ↦
            dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) 0 0) x)
              ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1)) +
            dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) 0 1) x)
              ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1))) = fun _ ↦ 0 := by
        ext x
        simp only [dotProduct, Fin.sum_univ_two]
        have hd : ∀ (q c : Fin 2),
            deriv (fun y ↦ eigPickupVec (R y) (L y) 0 q) x c =
              deriv (fun y ↦ eigPickupVec (R y) (L y) 0 q c) x := fun q c ↦ by
          have hcd : ContDiff ℝ 1 (fun y ↦ eigPickupVec (R y) (L y) 0 q) := by
            rw [contDiff_pi]; intro d; exact (hR 0 q).mul (hL q d)
          exact (Iff.mp hasDerivAt_pi
            (hcd.contDiffAt.differentiableAt one_ne_zero).hasDerivAt c).deriv.symm
        have h0c : ∀ c : Fin 2,
            deriv (fun y ↦ eigPickupVec (R y) (L y) 0 0) x c +
              deriv (fun y ↦ eigPickupVec (R y) (L y) 0 1) x c = 0 := fun c ↦ by
          have d0c : DifferentiableAt ℝ (fun y ↦ eigPickupVec (R y) (L y) 0 0 c) x :=
            ((hR 0 0).mul (hL 0 c)).contDiffAt.differentiableAt one_ne_zero
          have d1c : DifferentiableAt ℝ (fun y ↦ eigPickupVec (R y) (L y) 0 1 c) x :=
            ((hR 0 1).mul (hL 1 c)).contDiffAt.differentiableAt one_ne_zero
          rw [hd 0 c, hd 1 c, ← deriv_add d0c d1c]
          exact deriv_eigPickup_sum_zero (fun y ↦ waveRightEigMatrix_mul_left (ha_ne y)) x 0 c
        linear_combination ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1) 0) * h0c 0 +
          ((A x).mulVec (fun c ↦ if c = 0 then 0 else 1) 1) * h0c 1
      rw [hzero, intervalIntegral.integral_zero]
    have hflux1 : dotProduct (eigPickupVec (R (m.nodes 1)) (L (m.nodes 1)) 0 0)
          ((A (m.nodes 1)).mulVec (fun c ↦ if c = 0 then 0 else 1)) +
        dotProduct (eigPickupVec (R (m.nodes 1)) (L (m.nodes 1)) 0 1)
          ((A (m.nodes 1)).mulVec (fun c ↦ if c = 0 then 0 else 1)) = -9 := by
      rw [eigPickup_dotProduct_sum (waveRightEigMatrix_mul_left (ha_ne (m.nodes 1))) 0
        ((A (m.nodes 1)).mulVec (fun c ↦ if c = 0 then 0 else 1))]
      have hn1 : m.nodes 1 = Real.pi / 2 := by
        change FiniteElement.uniformMeshNode 0 (2 * Real.pi) 4 (1 : Fin 5).val = Real.pi / 2
        rw [FiniteElement.uniformMeshNode_def]
        norm_num
        ring
      change (!![0, -(a_p (m.nodes 1)) ^ 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        (fun c ↦ if c = 0 then 0 else 1) 0 = -9
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a_p, hn1, Real.sin_pi_div_two]
      norm_num
    have hflux0 : dotProduct (eigPickupVec (R (m.nodes 0)) (L (m.nodes 0)) 0 0)
          ((A (m.nodes 0)).mulVec (fun c ↦ if c = 0 then 0 else 1)) +
        dotProduct (eigPickupVec (R (m.nodes 0)) (L (m.nodes 0)) 0 1)
          ((A (m.nodes 0)).mulVec (fun c ↦ if c = 0 then 0 else 1)) = -4 := by
      rw [eigPickup_dotProduct_sum (waveRightEigMatrix_mul_left (ha_ne (m.nodes 0))) 0
        ((A (m.nodes 0)).mulVec (fun c ↦ if c = 0 then 0 else 1))]
      have hn0 : m.nodes 0 = 0 := uniformMesh1D_leftEnd Real.two_pi_pos (by norm_num)
      change (!![0, -(a_p (m.nodes 0)) ^ 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        (fun c ↦ if c = 0 then 0 else 1) 0 = -4
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a_p, hn0, Real.sin_zero]
      norm_num
    linarith
  have hval : (∫ x in m.leftEdge 0..m.rightEdge 0,
      (forwardEulerWaveStep m 0 nu hdt hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U0 0).1 x) = 5 * Real.pi / 4 := by
    rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine Eq.trans (congrArg₂ (· + ·) hinit_sum (congrArg (dt * ·) hrhs_sum)) ?_
    dsimp only [dt]
    ring
  have hU0_int : (∫ x in m.leftEdge 0..m.rightEdge 0, (U0 0).1 x) = 0 := by
    change ∫ x in m.leftEdge 0..m.rightEdge 0, (0 : ℝ → ℝ) x = 0
    simp
  exact ⟨hval, by rw [hval, hU0_int]; positivity⟩

private lemma mesh4_node_eq (j : Fin 5) :
    (uniformMesh1D 0 4 (by norm_num) 4 (by norm_num)).nodes j = (j.val : ℝ) := by
  change FiniteElement.uniformMeshNode 0 4 4 j.val = (j.val : ℝ)
  rw [FiniteElement.uniformMeshNode_def]
  ring

private lemma periodicWaveVec_bump_cell_integral (shift : ℤ) (a b : ℝ) (j' : Fin 4)
    (ha : a + (shift : ℝ) * 4 = (uniformMesh1D 0 4 (by norm_num) 4 (by norm_num)).leftEdge j')
    (hb : b + (shift : ℝ) * 4 = (uniformMesh1D 0 4 (by norm_num) 4 (by norm_num)).rightEdge j')
    (f : ℝ → ℝ)
    (U_B0 : dgSpace 0 (uniformMesh1D 0 4 (by norm_num) 4 (by norm_num)))
    (hUB_cell : cellPoly (uniformMesh1D 0 4 (by norm_num) 4 (by norm_num)) 0 j' U_B0 =
      ⟨fun _ ↦ if j'.val = 2 then 1 else 0, FiniteElement.const_mem_polyFunSubmodule 0 _⟩) :
    (∫ x in a..b, periodicExtend 0 4 U_B0.1 x * f x) =
      ∫ x in a..b, (if j'.val = 2 then (1 : ℝ) else 0) * f x := by
  let m := uniformMesh1D 0 4 (by norm_num) 4 (by norm_num)
  have hper : Function.Periodic (periodicExtend 0 4 U_B0.1) 4 :=
    periodicExtend_periodic 0 4 U_B0.1
  have hper_shift : ∀ y : ℝ, periodicExtend 0 4 U_B0.1 (y - (shift : ℝ) * 4) =
      periodicExtend 0 4 U_B0.1 y := fun y ↦ by
    have h := hper.sub_zsmul_eq (x := y) shift
    simpa [zsmul_eq_mul] using h
  have hl_cov : (∫ x in a..b, periodicExtend 0 4 U_B0.1 x * f x) =
      ∫ y in m.leftEdge j'..m.rightEdge j',
        periodicExtend 0 4 U_B0.1 y * f (y - (shift : ℝ) * 4) := by
    rw [← ha, ← hb]
    calc ∫ x in a..b, periodicExtend 0 4 U_B0.1 x * f x
        = ∫ x in a..b, periodicExtend 0 4 U_B0.1 (x + (shift : ℝ) * 4 - (shift : ℝ) * 4) *
            f x := by
          simp only [add_sub_cancel_right]
      _ = ∫ x in a..b, periodicExtend 0 4 U_B0.1 (x + (shift : ℝ) * 4) * f x := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [hper_shift]
      _ = ∫ y in a + (shift : ℝ) * 4..b + (shift : ℝ) * 4,
            periodicExtend 0 4 U_B0.1 y * f (y - (shift : ℝ) * 4) := by
          have hc' := intervalIntegral.integral_comp_add_right
            (fun y ↦ periodicExtend 0 4 U_B0.1 y * f (y - (shift : ℝ) * 4)) ((shift : ℝ) * 4)
            (a := a) (b := b)
          simpa [add_sub_cancel_right] using hc'
  have hr_cov : (∫ x in a..b, (if j'.val = 2 then (1 : ℝ) else 0) * f x) =
      ∫ y in m.leftEdge j'..m.rightEdge j',
        (if j'.val = 2 then (1 : ℝ) else 0) * f (y - (shift : ℝ) * 4) := by
    have hc' := intervalIntegral.integral_comp_add_right
      (fun y ↦ (if j'.val = 2 then (1 : ℝ) else 0) * f (y - (shift : ℝ) * 4)) ((shift : ℝ) * 4)
      (a := a) (b := b)
    simpa [ha, hb, add_sub_cancel_right] using hc'
  rw [hl_cov, hr_cov, m.intervalIntegral_eq_setIntegral_cell,
    m.intervalIntegral_eq_setIntegral_cell]
  refine integral_congr_ae ?_
  have hcell_sub : m.cell j' ⊆ Set.Ioc m.leftEnd m.rightEnd ∪ {m.leftEnd} := by
    intro y hy
    rcases eq_or_lt_of_le ((m.strictMono.monotone (Fin.zero_le j'.castSucc)).trans hy.1) with
      h0 | h0
    · exact Or.inr h0.symm
    · exact Or.inl ⟨h0, hy.2.trans (m.strictMono.monotone (Fin.le_last j'.succ))⟩
  have hm0 : m.leftEnd = 0 := uniformMesh1D_leftEnd (by norm_num) (by norm_num)
  have hlen4 : m.domainLength = 4 := by
    change m.rightEnd - m.leftEnd = 4
    rw [uniformMesh1D_leftEnd, uniformMesh1D_rightEnd]; norm_num
  have hdom : periodicExtend 0 4 U_B0.1 =ᵐ[volume.restrict (Set.Ioc m.leftEnd m.rightEnd)]
      U_B0.1 := by
    have heq : periodicExtend 0 4 U_B0.1 = periodicExtend m.leftEnd m.domainLength U_B0.1 := by
      rw [hm0, hlen4]
    rw [heq]
    exact periodicExtend_ae_eq_on_domain m 0 U_B0
  have h_ae1 : periodicExtend 0 4 U_B0.1 =ᵐ[volume.restrict (m.cell j')] U_B0.1 := by
    change ∀ᵐ y ∂volume.restrict (m.cell j'), periodicExtend 0 4 U_B0.1 y = U_B0.1 y
    rw [ae_restrict_iff' (m.measurableSet_cell j')]
    have hdom' : ∀ᵐ y ∂volume, y ∈ Set.Ioc m.leftEnd m.rightEnd →
        periodicExtend 0 4 U_B0.1 y = U_B0.1 y :=
      (ae_restrict_iff' measurableSet_Ioc).mp hdom
    have hne : ∀ᵐ y ∂volume, y ≠ m.leftEnd := by
      rw [ae_iff]
      simp
    filter_upwards [hdom', hne] with y hy_dom hy_ne hy_cell
    rcases hcell_sub hy_cell with hy_ioc | hy_eq
    · exact hy_dom hy_ioc
    · exact absurd hy_eq hy_ne
  have h_ae2 : U_B0.1 =ᵐ[volume.restrict (m.cell j')]
      (fun _ ↦ if j'.val = 2 then (1 : ℝ) else 0) := by
    have h := ae_eq_cellPoly m 0 j' U_B0
    rw [hUB_cell] at h
    exact h
  filter_upwards [h_ae1.trans h_ae2] with y hy
  rw [hy]

/-- **Erratum 3c (`algorithm_Q.tex:1439`, nonlocal large-time-step stencil)**: on $N = 4$ uniform
cells of $[0, 4]$ ($\Delta x = 1$) with $a \equiv 4$, $\nu = (4, -4)$, $\alpha_{12} = 0$, and
$\Delta t = 1/2$ ($\mathrm{CFL} = a \Delta t / \Delta x = 2$), perturbing the initial condition
$U^n$ solely inside the **non-adjacent** cell $I_2 = [2, 3]$ (leaving $I_3, I_0, I_1$ identically
zero) changes $\int_{I_0} u_h^{1,n+1}\,dx$ from $0$ to $1$. Thus no nearest-neighbor local
conservative flux formula on background cells can describe the cellwise mass change at large time
steps. -/
theorem erratum_nonlocal_stencil_mass :
    let m := uniformMesh1D 0 4 (by norm_num) 4 (by norm_num)
    let nu : Fin 2 → Fin 5 → ℝ := fun q _ ↦ if q = 0 then 4 else -4
    let alpha12 : Fin 2 → Fin 5 → ℝ := fun _ _ ↦ 0
    let R := waveRightEigMatrix (fun _ ↦ (4 : ℝ))
    let L := waveLeftEigMatrix (fun _ ↦ (4 : ℝ))
    let A := waveMatrix1D (fun _ ↦ (4 : ℝ))
    let hnc := constVel_isNonCrossing m (fun q ↦ if q = 0 then 4 else -4) 0 (1 / 2)
    let hR := const4Wave_hR
    let hL := const4Wave_hL
    let hA := const4Wave_hA
    let U_A : Fin 2 → dgSpace 0 m := fun _ ↦ 0
    let U_B : Fin 2 → dgSpace 0 m := fun i ↦
      if i = 0 then FiniteElement.assembleBrokenPoly volume 0 m.cell m.measurableSet_cell
        m.pairwise_aeDisjoint_cell
        (fun j ↦ ⟨fun _ ↦ if j.val = 2 then 1 else 0, FiniteElement.const_mem_polyFunSubmodule 0 _⟩)
      else 0
    (∀ j : Fin 4, j ≠ 2 → ∀ c : Fin 2, cellPoly m 0 j (U_B c) = cellPoly m 0 j (U_A c)) ∧
      (∫ x in m.leftEdge 0..m.rightEdge 0,
        (forwardEulerWaveStep m 0 nu (by norm_num) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
          continuous_const alpha12 U_B 0).1 x) = 1 ∧
      (∫ x in m.leftEdge 0..m.rightEdge 0,
        (forwardEulerWaveStep m 0 nu (by norm_num) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
          continuous_const alpha12 U_B 0).1 x) ≠
        ∫ x in m.leftEdge 0..m.rightEdge 0,
          (forwardEulerWaveStep m 0 nu (by norm_num) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
            continuous_const alpha12 U_A 0).1 x := by
  intro m nu alpha12 R L A hnc hR hL hA U_A U_B
  have hUB_cell : ∀ j : Fin 4,
      cellPoly m 0 j (U_B 0) =
        ⟨fun _ ↦ if j.val = 2 then 1 else 0, FiniteElement.const_mem_polyFunSubmodule 0 _⟩ :=
    fun j ↦ by
      simp only [U_B, ↓reduceIte, cellPoly_def]
      exact FiniteElement.cellPolyRep_assembleBrokenPoly volume 0 m.cell m.measurableSet_cell
        m.pairwise_aeDisjoint_cell _ j _
  have hagree : ∀ j : Fin 4, j ≠ 2 → ∀ c : Fin 2,
      cellPoly m 0 j (U_B c) = cellPoly m 0 j (U_A c) := fun j hj c ↦ by
    rcases fin2_cases c with rfl | rfl
    · rw [hUB_cell j]
      have hjv : j.val ≠ 2 := fun h ↦ hj (Fin.ext h)
      exact Subtype.ext (funext fun x ↦ by simp [U_A, hjv])
    · exact Subtype.ext (funext fun x ↦ by simp [U_A, U_B])
  let one : Module.polyFunSubmodule ℝ 0 :=
    ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1⟩
  let ht0 : (0 : ℝ) ∈ Set.Icc 0 (1 / 2 : ℝ) := Set.left_mem_Icc.mpr (by norm_num)
  have hstep_A : (∫ x in m.leftEdge 0..m.rightEdge 0,
      (forwardEulerWaveStep m 0 nu (by norm_num) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U_A 0).1 x) = 0 := by
    have h := intervalIntegral_waveStepOfFunctional m 0
      (singleEvalWaveCellLM m 0 nu (by norm_num) hnc ht0 R L A hR hL hA
        (fun _ _ _ ↦ 0) continuous_const alpha12 U_A U_A) 0 0 one
    change (∫ x in m.leftEdge 0..m.rightEdge 0,
      (forwardEulerWaveStep m 0 nu (by norm_num) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U_A 0).1 x * 1) =
      (∑ q : Fin 2, (_ : Module.polyFunSubmodule ℝ 0 →ₗ[ℝ] ℝ)) one at h
    simp only [mul_one, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, sub_zero] at h
    rw [h]
    have hUA_per : ∀ x : ℝ, periodicWaveVec m 0 U_A x = 0 := fun x ↦ by
      change (fun c ↦ periodicExtend m.leftEnd m.domainLength (U_A c).1 x) = 0
      ext c; simp [periodicExtend_def, U_A]
    have hproj_A : ∀ q : Fin 2, ∀ j : Fin 4, ∀ c : Fin 2,
        cellPoly (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 j
            (projectWaveToMesh m (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 U_A c) = 0 :=
      fun q j c ↦ by
        let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
        change cellPoly up 0 j
          (l2Proj up 0 (periodicExtend m.leftEnd m.domainLength (U_A c).1) _) = 0
        rw [cellPoly_l2Proj]
        have h0 : (0 : Module.polyFunSubmodule ℝ 0) =
            ⟨fun _ ↦ 0, FiniteElement.const_mem_polyFunSubmodule 0 0⟩ := rfl
        rw [h0]
        symm
        refine FiniteElement.l2RieszRepLM_unique volume 0 (up.isCompact_cell j)
          (up.interior_cell_nonempty j) fun φ ↦ ?_
        simp [U_A, periodicExtend_def]
    have hterm_A : ∀ q : Fin 2,
        (waveInitCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 4).castSucc)
            (nu q (0 : Fin 4).succ) (1 / 2) 0
            ((upstreamMesh m (nu q) (by norm_num) (hnc q)).leftEdge 0)
            ((upstreamMesh m (nu q) (by norm_num) (hnc q)).rightEdge 0)
            R L 0 q (periodicWaveVec m 0 U_A)
            (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
            (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U_A c _ _) one +
          (1 / 2) * waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 4).castSucc)
            (nu q (0 : Fin 4).succ) (1 / 2) 0 R L A (fun _ _ _ ↦ 0) 0 q
            (periodicWaveVec (dynamicMesh m (nu q) (hnc q) 0 ht0) 0
              (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_A))
            (periodicWaveVec m 0 U_A)
            (periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A
              (nu q) (alpha12 q) 0 q
              (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_A)
              (0 : Fin 4).castSucc)
            (periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A
              (nu q) (alpha12 q) 0 q
              (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_A)
              (0 : Fin 4).succ)
            hR hL hA continuous_const
            (fun c ↦ intervalIntegrable_periodicWaveVec _ 0 _ c _ _)
            (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U_A c _ _) one) = 0 := fun q ↦ by
      have hi : waveInitCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 4).castSucc)
            (nu q (0 : Fin 4).succ) (1 / 2) 0
            ((upstreamMesh m (nu q) (by norm_num) (hnc q)).leftEdge 0)
            ((upstreamMesh m (nu q) (by norm_num) (hnc q)).rightEdge 0)
            R L 0 q (periodicWaveVec m 0 U_A)
            (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
            (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U_A c _ _) one = 0 := by
        change ∫ x in _.._, dotProduct (eigPickupVec (R x) (L x) 0 q) (periodicWaveVec m 0 U_A x) *
          _ = 0
        simp_rw [hUA_per, dotProduct_zero, zero_mul, intervalIntegral.integral_zero]
      have hfm : ∀ face : Fin 5,
          periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A
            (nu q) (alpha12 q) 0 q
            (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_A) face = 0 :=
        fun face ↦ by
          let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
          change periodicWaveLFNumFlux up 0 R L A (nu q) (alpha12 q) 0 q
            (projectWaveToMesh m up 0 U_A) face = 0
          let U_p := projectWaveToMesh m up 0 U_A
          have hm0 : ∀ c : Fin 2, periodicTraceMinus up 0 (U_p c) face = 0 := fun c ↦ by
            change (if hq : face.val = 0 then
                (cellPoly up 0 ⟨4 - 1, Nat.sub_lt up.pos Nat.one_pos⟩ (U_p c)).1 _
              else
                (cellPoly up 0 ⟨face.val - 1, by omega⟩ (U_p c)).1 _) = 0
            by_cases h0 : face.val = 0
            · rw [dite_eq_left h0, hproj_A q ⟨4 - 1, Nat.sub_lt up.pos Nat.one_pos⟩ c]; rfl
            · rw [dite_eq_right h0, hproj_A q ⟨face.val - 1, by omega⟩ c]; rfl
          have hp0 : ∀ c : Fin 2, periodicTracePlus up 0 (U_p c) face = 0 := fun c ↦ by
            change (if hq : face.val < 4 then
                (cellPoly up 0 ⟨face.val, hq⟩ (U_p c)).1 _
              else
                (cellPoly up 0 ⟨0, up.pos⟩ (U_p c)).1 _) = 0
            by_cases hlt : face.val < 4
            · rw [dite_eq_left hlt, hproj_A q ⟨face.val, hlt⟩ c]; rfl
            · rw [dite_eq_right hlt, hproj_A q ⟨0, up.pos⟩ c]; rfl
          change dotProduct (eigPickupVec (R (up.nodes face)) (L (up.nodes face)) 0 q)
            (fun k ↦ (1 / 2 : ℝ) *
              (((A (up.nodes face)).mulVec (fun c ↦ periodicTracePlus up 0 (U_p c) face) k -
                  nu q face * periodicTracePlus up 0 (U_p k) face) +
                ((A (up.nodes face)).mulVec (fun c ↦ periodicTraceMinus up 0 (U_p c) face) k -
                  nu q face * periodicTraceMinus up 0 (U_p k) face) -
                alpha12 q face *
                  (periodicTracePlus up 0 (U_p k) face -
                    periodicTraceMinus up 0 (U_p k) face))) = 0
          simp_rw [hm0, hp0]
          simp [Matrix.mulVec, dotProduct]
      have hr : waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 4).castSucc)
            (nu q (0 : Fin 4).succ) (1 / 2) 0 R L A (fun _ _ _ ↦ 0) 0 q
            (periodicWaveVec (dynamicMesh m (nu q) (hnc q) 0 ht0) 0
              (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_A))
            (periodicWaveVec m 0 U_A)
            (periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A (nu q) (alpha12 q)
              0 q (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_A)
              (0 : Fin 4).castSucc)
            (periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A (nu q) (alpha12 q)
              0 q (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_A)
              (0 : Fin 4).succ)
            hR hL hA continuous_const
            (fun c ↦ intervalIntegrable_periodicWaveVec _ 0 _ c _ _)
            (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U_A c _ _) one = 0 := by
        rw [waveRHSCellLM_one, waveELDGRHS_const_one, hfm (0 : Fin 4).castSucc,
          hfm (0 : Fin 4).succ]
        have hderiv : ∀ y : ℝ, deriv (fun z ↦ eigPickupVec (R z) (L z) 0 q) y = 0 := fun y ↦ by
          have hconst : (fun z ↦ eigPickupVec (R z) (L z) 0 q) =
              fun _ ↦ eigPickupVec (R 0) (L 0) 0 q := rfl
          rw [hconst, deriv_const]
        have hF0 : ∀ x : ℝ,
            dotProduct (eigPickupVec (R x) (L x) 0 q) ((fun _ _ _ ↦ (0 : ℝ)) x 0) = 0 :=
          fun _ ↦ by simp
        simp_rw [hderiv, zero_dotProduct, hF0, intervalIntegral.integral_zero, sub_self,
          neg_zero, add_zero]
      rw [hi, hr, mul_zero, add_zero]
    rw [Fin.sum_univ_two, hterm_A 0, hterm_A 1, add_zero]
  have hup_edges : ∀ (q : Fin 2) (j : Fin 4),
      (upstreamMesh m (nu q) (by norm_num) (hnc q)).leftEdge j =
        (j.val : ℝ) + (if q = 0 then -2 else 2) ∧
      (upstreamMesh m (nu q) (by norm_num) (hnc q)).rightEdge j =
        (j.val : ℝ) + 1 + (if q = 0 then -2 else 2) := fun q j ↦ by
    have hl : (upstreamMesh m (nu q) (by norm_num) (hnc q)).leftEdge j =
        m.leftEdge j + (0 - 1 / 2) * (if q = 0 then 4 else -4) := rfl
    have hr : (upstreamMesh m (nu q) (by norm_num) (hnc q)).rightEdge j =
        m.rightEdge j + (0 - 1 / 2) * (if q = 0 then 4 else -4) := rfl
    have hml : m.leftEdge j = (j.val : ℝ) := by
      rw [Mesh1D.leftEdge_def]; exact mesh4_node_eq j.castSucc
    have hmr : m.rightEdge j = (j.val : ℝ) + 1 := by
      rw [Mesh1D.rightEdge_def, mesh4_node_eq j.succ]; simp [Fin.val_succ]
    rw [hl, hr, hml, hmr]
    rcases fin2_cases q with rfl | rfl <;> constructor <;> norm_num
  have hproj_B : ∀ (q : Fin 2) (j : Fin 4) (c : Fin 2),
      cellPoly (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 j
          (projectWaveToMesh m (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 U_B c) =
        ⟨fun _ ↦ if c = 0 ∧ j.val = 0 then 1 else 0,
          FiniteElement.const_mem_polyFunSubmodule 0 _⟩ := fun q j c ↦ by
    let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
    change cellPoly up 0 j (l2Proj up 0 (periodicExtend m.leftEnd m.domainLength (U_B c).1) _) = _
    rw [cellPoly_l2Proj]
    symm
    refine FiniteElement.l2RieszRepLM_unique volume 0 (up.isCompact_cell j)
      (up.interior_cell_nonempty j) fun φ ↦ ?_
    rcases fin2_cases c with rfl | rfl
    · change ∫ x in up.cell j, (if (0 : Fin 2) = 0 ∧ j.val = 0 then (1 : ℝ) else 0) * φ.1 x =
        ∫ x in up.cell j, periodicExtend m.leftEnd m.domainLength (U_B 0).1 x * φ.1 x
      rw [← up.intervalIntegral_eq_setIntegral_cell, ← up.intervalIntegral_eq_setIntegral_cell]
      obtain ⟨hl, hr⟩ := hup_edges q j
      let j' : Fin 4 := ⟨(j.val + 2) % 4, Nat.mod_lt _ (by norm_num)⟩
      let shift : ℤ := if q = 0 then (if j.val < 2 then 1 else 0)
        else (if j.val < 2 then 0 else -1)
      have ha_s : up.leftEdge j + (shift : ℝ) * 4 = m.leftEdge j' := by
        have hml : m.leftEdge j' = (j'.val : ℝ) := by
          rw [Mesh1D.leftEdge_def]; exact mesh4_node_eq j'.castSucc
        rw [hl, hml]
        rcases fin2_cases q with rfl | rfl <;>
          fin_cases j <;> simp [j', shift] <;> norm_num
      have hb_s : up.rightEdge j + (shift : ℝ) * 4 = m.rightEdge j' := by
        have hmr : m.rightEdge j' = (j'.val : ℝ) + 1 := by
          rw [Mesh1D.rightEdge_def, mesh4_node_eq j'.succ]; simp [Fin.val_succ]
        rw [hr, hmr]
        rcases fin2_cases q with rfl | rfl <;>
          fin_cases j <;> simp [j', shift] <;> norm_num
      have hj'_iff : (j'.val = 2) ↔ (j.val = 0) := by
        fin_cases j <;> simp [j']
      have hc_eq : (if j'.val = 2 then (1 : ℝ) else 0) =
          if (0 : Fin 2) = 0 ∧ j.val = 0 then 1 else 0 := by
        simp [hj'_iff]
      have hm0 : m.leftEnd = 0 := uniformMesh1D_leftEnd (by norm_num) (by norm_num)
      have hml : m.domainLength = 4 := by
        change m.rightEnd - m.leftEnd = 4
        rw [uniformMesh1D_leftEnd, uniformMesh1D_rightEnd]; norm_num
      have hint_cov := periodicWaveVec_bump_cell_integral shift (up.leftEdge j) (up.rightEdge j)
        j' ha_s hb_s φ.1 (U_B 0) (hUB_cell j')
      rw [hm0, hml, ← hc_eq]
      exact hint_cov.symm
    · simp [U_B, periodicExtend_def]
  have hstep_B : (∫ x in m.leftEdge 0..m.rightEdge 0,
      (forwardEulerWaveStep m 0 nu (by norm_num) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U_B 0).1 x) = 1 := by
    have h := intervalIntegral_waveStepOfFunctional m 0
      (singleEvalWaveCellLM m 0 nu (by norm_num) hnc ht0 R L A hR hL hA
        (fun _ _ _ ↦ 0) continuous_const alpha12 U_B U_B) 0 0 one
    change (∫ x in m.leftEdge 0..m.rightEdge 0,
      (forwardEulerWaveStep m 0 nu (by norm_num) hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U_B 0).1 x * 1) =
      (∑ q : Fin 2, (_ : Module.polyFunSubmodule ℝ 0 →ₗ[ℝ] ℝ)) one at h
    simp only [mul_one, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, sub_zero] at h
    rw [h]
    have hinit_B : ∀ q : Fin 2,
        waveInitCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 4).castSucc)
          (nu q (0 : Fin 4).succ) (1 / 2) 0
          ((upstreamMesh m (nu q) (by norm_num) (hnc q)).leftEdge 0)
          ((upstreamMesh m (nu q) (by norm_num) (hnc q)).rightEdge 0)
          R L 0 q (periodicWaveVec m 0 U_B)
          (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
          (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U_B c _ _) one = 1 / 2 := fun q ↦ by
      let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
      change ∫ x in up.leftEdge 0..up.rightEdge 0,
        dotProduct (eigPickupVec (R x) (L x) 0 q) (periodicWaveVec m 0 U_B x) *
          adjointPullback _ _ _ _ _ (fun _ ↦ 1) x 0 = 1 / 2
      simp only [adjointPullback_const, mul_one]
      have hdot : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) 0 q) (periodicWaveVec m 0 U_B x)) =
          fun x ↦ periodicExtend 0 4 (U_B 0).1 x * (1 / 2 : ℝ) := by
        ext x
        have h1 : periodicWaveVec m 0 U_B x 1 = 0 := by
          change periodicExtend m.leftEnd m.domainLength (U_B 1).1 x = 0
          simp [periodicExtend_def, U_B]
        have h0 : periodicWaveVec m 0 U_B x 0 = periodicExtend 0 4 (U_B 0).1 x := by
          have hm0 : m.leftEnd = 0 := uniformMesh1D_leftEnd (by norm_num) (by norm_num)
          have hml : m.domainLength = 4 := by
            change m.rightEnd - m.leftEnd = 4
            rw [uniformMesh1D_leftEnd, uniformMesh1D_rightEnd]; norm_num
          change periodicExtend m.leftEnd m.domainLength (U_B 0).1 x = _
          rw [hm0, hml]
        rcases fin2_cases q with rfl | rfl
        · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 4) x)
              (waveLeftEigMatrix (fun _ ↦ 4) x) 0 0) (periodicWaveVec m 0 U_B x) = _
          rw [waveEigPickup_00 (a_p := fun _ ↦ (4 : ℝ)) (x := x) (by norm_num)]
          simp [dotProduct, Fin.sum_univ_two, h0, h1]
          ring
        · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 4) x)
              (waveLeftEigMatrix (fun _ ↦ 4) x) 0 1) (periodicWaveVec m 0 U_B x) = _
          rw [waveEigPickup_01 (a_p := fun _ ↦ (4 : ℝ)) (x := x) (by norm_num)]
          simp [dotProduct, Fin.sum_univ_two, h0, h1]
          ring
      rw [hdot]
      obtain ⟨hl, hr⟩ := hup_edges q 0
      let shift : ℤ := if q = 0 then 1 else 0
      have ha_s : up.leftEdge 0 + (shift : ℝ) * 4 = m.leftEdge 2 := by
        have hml : m.leftEdge 2 = (2 : ℝ) := by
          rw [Mesh1D.leftEdge_def]; exact mesh4_node_eq (2 : Fin 4).castSucc
        rw [hl, hml]; rcases fin2_cases q with rfl | rfl <;> simp [shift]; norm_num
      have hb_s : up.rightEdge 0 + (shift : ℝ) * 4 = m.rightEdge 2 := by
        have hmr : m.rightEdge 2 = (3 : ℝ) := by
          rw [Mesh1D.rightEdge_def, mesh4_node_eq (2 : Fin 4).succ]; simp
        rw [hr, hmr]; rcases fin2_cases q with rfl | rfl <;> simp [shift] <;> norm_num
      rw [periodicWaveVec_bump_cell_integral shift (up.leftEdge 0) (up.rightEdge 0) 2
        ha_s hb_s (fun _ ↦ 1 / 2) (U_B 0) (hUB_cell 2)]
      have hlen : up.rightEdge 0 - up.leftEdge 0 = 1 := by rw [hl, hr]; ring
      simp [hlen]
    have htr_0 : ∀ q : Fin 2,
        (fun c ↦ periodicTraceMinus (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0
            (projectWaveToMesh m (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 U_B c) 0) =
          (0 : Fin 2 → ℝ) ∧
        (fun c ↦ periodicTracePlus (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0
            (projectWaveToMesh m (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 U_B c) 0) =
          (fun c ↦ if c = 0 then 1 else 0) := fun q ↦ by
      let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
      let U_p := projectWaveToMesh m up 0 U_B
      constructor
      · ext c
        change (if hq : (0 : Fin 5).val = 0 then
            (cellPoly up 0 ⟨4 - 1, Nat.sub_lt up.pos Nat.one_pos⟩ (U_p c)).1 _
          else _) = (0 : Fin 2 → ℝ) c
        rw [dite_eq_left (by decide : (0 : Fin 5).val = 0),
          hproj_B q ⟨4 - 1, Nat.sub_lt up.pos Nat.one_pos⟩ c]
        rcases fin2_cases c with rfl | rfl <;> simp
      · ext c
        change (if hq : (0 : Fin 5).val < 4 then
            (cellPoly up 0 ⟨0, hq⟩ (U_p c)).1 _
          else _) = if c = 0 then 1 else 0
        rw [dite_eq_left (by decide), hproj_B q ⟨0, by decide⟩ c]
        rcases fin2_cases c with rfl | rfl <;> simp
    have htr_1 : ∀ q : Fin 2,
        (fun c ↦ periodicTraceMinus (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0
            (projectWaveToMesh m (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 U_B c) 1) =
          (fun c ↦ if c = 0 then 1 else 0) ∧
        (fun c ↦ periodicTracePlus (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0
            (projectWaveToMesh m (upstreamMesh m (nu q) (by norm_num) (hnc q)) 0 U_B c) 1) =
          (0 : Fin 2 → ℝ) := fun q ↦ by
      let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
      let U_p := projectWaveToMesh m up 0 U_B
      constructor
      · ext c
        change (if hq : (1 : Fin 5).val = 0 then _
          else (cellPoly up 0 ⟨0, by omega⟩ (U_p c)).1 _) =
            if c = 0 then 1 else 0
        rw [dite_eq_right (by decide), hproj_B q ⟨0, by omega⟩ c]
        rcases fin2_cases c with rfl | rfl <;> simp
      · ext c
        change (if hq : (1 : Fin 5).val < 4 then
            (cellPoly up 0 ⟨1, hq⟩ (U_p c)).1 _
          else _) = (0 : Fin 2 → ℝ) c
        rw [dite_eq_left (by decide), hproj_B q ⟨1, by decide⟩ c]
        rcases fin2_cases c with rfl | rfl <;> simp
    have hA_eq : ∀ y : ℝ, A y = !![0, -16; -1, 0] := fun _ ↦ by
      change !![0, -(4 : ℝ) ^ 2; -1, 0] = !![0, -16; -1, 0]; norm_num
    have hrhs_B : ∀ q : Fin 2,
        waveRHSCellLM 0 (m.leftEdge 0) (m.rightEdge 0) (nu q (0 : Fin 4).castSucc)
          (nu q (0 : Fin 4).succ) (1 / 2) 0 R L A (fun _ _ _ ↦ 0) 0 q
          (periodicWaveVec (dynamicMesh m (nu q) (hnc q) 0 ht0) 0
            (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_B))
          (periodicWaveVec m 0 U_B)
          (periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A (nu q) (alpha12 q)
            0 q (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_B)
            (0 : Fin 4).castSucc)
          (periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A (nu q) (alpha12 q)
            0 q (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_B)
            (0 : Fin 4).succ)
          hR hL hA continuous_const
          (fun c ↦ intervalIntegrable_periodicWaveVec _ 0 _ c _ _)
          (fun c ↦ intervalIntegrable_periodicWaveVec m 0 U_B c _ _) one = 0 := fun q ↦ by
      rw [waveRHSCellLM_one, waveELDGRHS_const_one]
      have hderiv : ∀ y : ℝ, deriv (fun z ↦ eigPickupVec (R z) (L z) 0 q) y = 0 := fun y ↦ by
        have hconst : (fun z ↦ eigPickupVec (R z) (L z) 0 q) =
            fun _ ↦ eigPickupVec (R 0) (L 0) 0 q := rfl
        rw [hconst, deriv_const]
      have hF0 : ∀ x : ℝ,
          dotProduct (eigPickupVec (R x) (L x) 0 q) ((fun _ _ _ ↦ (0 : ℝ)) x 0) = 0 :=
        fun _ ↦ by simp
      simp_rw [hderiv, zero_dotProduct, hF0, intervalIntegral.integral_zero, add_zero]
      have hfl0 : periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A
          (nu q) (alpha12 q) 0 q
          (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_B)
          (0 : Fin 4).castSucc = 0 := by
        obtain ⟨hm0, hp0⟩ := htr_0 q
        let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
        let U_p := projectWaveToMesh m up 0 U_B
        change dotProduct (eigPickupVec (R (up.nodes 0)) (L (up.nodes 0)) 0 q)
          (fun k ↦ (1 / 2 : ℝ) *
            (((A (up.nodes 0)).mulVec (fun c ↦ periodicTracePlus up 0 (U_p c) 0) k -
                nu q 0 * periodicTracePlus up 0 (U_p k) 0) +
              ((A (up.nodes 0)).mulVec (fun c ↦ periodicTraceMinus up 0 (U_p c) 0) k -
                nu q 0 * periodicTraceMinus up 0 (U_p k) 0) -
              alpha12 q 0 *
                (periodicTracePlus up 0 (U_p k) 0 -
                  periodicTraceMinus up 0 (U_p k) 0))) = _
        have hm0c : ∀ c, periodicTraceMinus up 0 (U_p c) 0 = 0 := fun c ↦ congrFun hm0 c
        have hp0c : ∀ c, periodicTracePlus up 0 (U_p c) 0 = if c = 0 then 1 else 0 :=
          fun c ↦ congrFun hp0 c
        rw [hA_eq]
        simp_rw [hm0c, hp0c]
        rcases fin2_cases q with rfl | rfl
        · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 4) _)
              (waveLeftEigMatrix (fun _ ↦ 4) _) 0 0) _ = _
          rw [waveEigPickup_00 (a_p := fun _ ↦ (4 : ℝ)) (by norm_num)]
          simp [nu, alpha12, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          norm_num
        · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 4) _)
              (waveLeftEigMatrix (fun _ ↦ 4) _) 0 1) _ = _
          rw [waveEigPickup_01 (a_p := fun _ ↦ (4 : ℝ)) (by norm_num)]
          simp [nu, alpha12, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          norm_num
      have hfl1 : periodicWaveLFNumFlux (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 R L A
          (nu q) (alpha12 q) 0 q
          (projectWaveToMesh m (dynamicMesh m (nu q) (hnc q) 0 ht0) 0 U_B)
          (0 : Fin 4).succ = 0 := by
        obtain ⟨hm1, hp1⟩ := htr_1 q
        let up := upstreamMesh m (nu q) (by norm_num) (hnc q)
        let U_p := projectWaveToMesh m up 0 U_B
        change dotProduct (eigPickupVec (R (up.nodes 1)) (L (up.nodes 1)) 0 q)
          (fun k ↦ (1 / 2 : ℝ) *
            (((A (up.nodes 1)).mulVec (fun c ↦ periodicTracePlus up 0 (U_p c) 1) k -
                nu q 1 * periodicTracePlus up 0 (U_p k) 1) +
              ((A (up.nodes 1)).mulVec (fun c ↦ periodicTraceMinus up 0 (U_p c) 1) k -
                nu q 1 * periodicTraceMinus up 0 (U_p k) 1) -
              alpha12 q 1 *
                (periodicTracePlus up 0 (U_p k) 1 -
                  periodicTraceMinus up 0 (U_p k) 1))) = _
        have hm1c : ∀ c, periodicTraceMinus up 0 (U_p c) 1 = if c = 0 then 1 else 0 :=
          fun c ↦ congrFun hm1 c
        have hp1c : ∀ c, periodicTracePlus up 0 (U_p c) 1 = 0 := fun c ↦ congrFun hp1 c
        rw [hA_eq]
        simp_rw [hm1c, hp1c]
        rcases fin2_cases q with rfl | rfl
        · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 4) _)
              (waveLeftEigMatrix (fun _ ↦ 4) _) 0 0) _ = _
          rw [waveEigPickup_00 (a_p := fun _ ↦ (4 : ℝ)) (by norm_num)]
          simp [nu, alpha12, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          norm_num
        · change dotProduct (eigPickupVec (waveRightEigMatrix (fun _ ↦ 4) _)
              (waveLeftEigMatrix (fun _ ↦ 4) _) 0 1) _ = _
          rw [waveEigPickup_01 (a_p := fun _ ↦ (4 : ℝ)) (by norm_num)]
          simp [nu, alpha12, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          norm_num
      rw [hfl0, hfl1]
      norm_num
    rw [Fin.sum_univ_two, hinit_B 0, hinit_B 1, hrhs_B 0, hrhs_B 1]
    norm_num
  exact ⟨hagree, hstep_B, by rw [hstep_B, hstep_A]; norm_num⟩

end MassConservationErratum

/-! ### Erratum 4: Example 4 Initial-Condition Caption Mismatch (`numerical.tex:496` vs. `527`) -/

section Example4CaptionErratum

/-- **Erratum 4 (`numerical.tex:496` vs. `527, 580, 639, 655`)**: Example 4 prescribes the exact
solution $u(x, t) = \sin(x - 2t)$, whose initial datum is $u(x, 0) = \sin(x)$, whereas the
captions of the Example 4 tables and figures state
$u(x, 0) = \cos(x)$. -/
theorem erratum_example4_caption_initial_mismatch :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin (x - 2 * t)
    u 0 0 = 0 ∧ u 0 0 ≠ Real.cos 0 := by
  simp [Real.sin_zero, Real.cos_zero]

end Example4CaptionErratum

end Papers.arxiv_2207_13736
