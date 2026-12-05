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

public import Papers.arxiv_2207_13736.ELDGScheme1D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Global Mass Conservation for 1D Wave ELDG Schemes

Formalizes the main mass-conservation theorem of Hong–Qiu (`arXiv:2207.13736v1`,
`algorithm_Q.tex:1437–1476`), together with Remark (`algorithm_Q.tex:1473–1476`) for arbitrary
globally consistent matrix pairs $(R(x), L(x))$ satisfying $R(x) L(x) = I$.

## Main declarations

* `Papers.arxiv_2207_13736.dgTotalMass`: total periodic domain mass functional on `dgSpace k m`.
* `Papers.arxiv_2207_13736.singleEvalWaveCellLM_sum_const_one`: exact single-evaluation global
  mass balance for arbitrary continuous source `F` and consistent periodic `(R, L, A)`.
* `Papers.arxiv_2207_13736.forwardEulerWaveStep_mass_balance`,
  `Papers.arxiv_2207_13736.forwardEulerWaveStep_mass_conserving`,
  `Papers.arxiv_2207_13736.forwardEulerWaveStep_waveEig_mass_conserving`,
  `Papers.arxiv_2207_13736.ssprk2WaveStep_mass_conserving`,
  `Papers.arxiv_2207_13736.rk2MidpointWaveStep_mass_conserving`: exact global mass conservation
  when `F = 0` for Forward Euler, repaired SSPRK2, and RK2 midpoint ELDG schemes.

## Source correspondence

* `algorithm_Q.tex`:
  * Theorem (Mass conservation) and Remark (lines 1437–1476).

## Formalization Notes

See `README.md#formalization-notes` and `Errata1D.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13736

open MeasureTheory Set
open scoped Topology

/-! ### Global Periodic Mass Conservation (`algorithm_Q.tex:1437–1476`) -/

section MassConservation

/-- Total mass of a scalar DG field `u ∈ dgSpace k m` across the mesh domain $[x_a, x_b]$. -/
noncomputable def dgTotalMass {N : ℕ} (m : Mesh1D N) (k : ℕ) : dgSpace k m →ₗ[ℝ] ℝ where
  toFun u := ∑ j : Fin N, ∫ x in m.leftEdge j..m.rightEdge j, u.1 x
  map_add' u v := by
    have hfun : ∀ j : Fin N,
        (∫ x in m.leftEdge j..m.rightEdge j, (u + v).1 x) =
          (∫ x in m.leftEdge j..m.rightEdge j, u.1 x) +
            (∫ x in m.leftEdge j..m.rightEdge j, v.1 x) := fun j ↦ by
      have heq : (fun x ↦ (u + v).1 x) = fun x ↦ u.1 x + v.1 x := rfl
      rw [heq]
      exact intervalIntegral.integral_add
        (intervalIntegrable_cell_of_mem_dgSpace m k u j)
        (intervalIntegrable_cell_of_mem_dgSpace m k v j)
    simp_rw [hfun, Finset.sum_add_distrib]
  map_smul' c u := by
    have hfun : ∀ j : Fin N,
        (∫ x in m.leftEdge j..m.rightEdge j, (c • u).1 x) =
          c * ∫ x in m.leftEdge j..m.rightEdge j, u.1 x := fun j ↦ by
      have heq : (fun x ↦ (c • u).1 x) = fun x ↦ c * u.1 x := rfl
      rw [heq, intervalIntegral.integral_const_mul]
    simp_rw [hfun, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]

theorem dgTotalMass_apply {N : ℕ} (m : Mesh1D N) (k : ℕ) (u : dgSpace k m) :
    dgTotalMass m k u = ∑ j : Fin N, ∫ x in m.leftEdge j..m.rightEdge j, u.1 x :=
  rfl

theorem dgTotalMass_eq_domain {N : ℕ} (m : Mesh1D N) (k : ℕ) (u : dgSpace k m) :
    dgTotalMass m k u = ∫ x in m.leftEnd..m.rightEnd, u.1 x :=
  m.sum_intervalIntegral_eq u.1 fun j ↦ intervalIntegrable_cell_of_mem_dgSpace m k u j

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P) :
    Function.Periodic (deriv f) P := by
  intro x
  have heq : (fun y ↦ f (y + P)) = f := funext hf
  calc deriv f (x + P)
      = deriv (fun y ↦ f (y + P)) x := (deriv_comp_add_const f P x).symm
    _ = deriv f x := by rw [heq]

private lemma periodic_eigPickupVec {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {P : ℝ}
    (hR : Function.Periodic R P) (hL : Function.Periodic L P) (i q : Fin 2) :
    Function.Periodic (fun x ↦ eigPickupVec (R x) (L x) i q) P := by
  intro x
  simp only [hR x, hL x]

private lemma periodic_dotProduct_eigPickup_vec {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U : ℝ → Fin 2 → ℝ} {P : ℝ}
    (hR : Function.Periodic R P) (hL : Function.Periodic L P)
    (hU : ∀ c : Fin 2, Function.Periodic (fun x ↦ U x c) P) (i q : Fin 2) :
    Function.Periodic (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i q) (U x)) P := by
  intro x
  have hUx : U (x + P) = U x := funext fun c ↦ hU c x
  simp only [hR x, hL x, hUx]

private lemma periodic_deriv_eigPickup_mulVec_A {R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U : ℝ → Fin 2 → ℝ} {P : ℝ}
    (hR : Function.Periodic R P) (hL : Function.Periodic L P) (hA : Function.Periodic A P)
    (hU : ∀ c : Fin 2, Function.Periodic (fun x ↦ U x c) P) (i q : Fin 2) :
    Function.Periodic
      (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
        ((A x).mulVec (U x))) P := by
  intro x
  have hd_per := periodic_deriv (periodic_eigPickupVec hR hL i q) x
  have hUx : U (x + P) = U x := funext fun c ↦ hU c x
  simp only [hd_per, hA x, hUx]

private lemma intervalIntegral_mesh_shift_of_periodic {N : ℕ} (m1 m2 : Mesh1D N)
    (hlen : m1.domainLength = m2.domainLength) {g : ℝ → ℝ}
    (hg_per : Function.Periodic g m2.domainLength) :
    (∫ x in m1.leftEnd..m1.rightEnd, g x) = ∫ x in m2.leftEnd..m2.rightEnd, g x := by
  have hr1 : m1.rightEnd = m1.leftEnd + m2.domainLength := by
    rw [← hlen, Mesh1D.domainLength_def]; ring
  have hr2 : m2.rightEnd = m2.leftEnd + m2.domainLength := by
    rw [Mesh1D.domainLength_def]; ring
  rw [hr1, hr2]
  exact hg_per.intervalIntegral_add_eq m1.leftEnd m2.leftEnd

private lemma intervalIntegrable_eigPickup_vec {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ r c : Fin 2, Continuous (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, Continuous (fun x ↦ L x r c))
    (i q : Fin 2) {U : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hU : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b) :
    IntervalIntegrable (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i q) (U x)) volume a b := by
  have heq : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i q) (U x)) =
      fun x ↦ (R x i q * L x q 0) * U x 0 + (R x i q * L x q 1) * U x 1 := by
    ext x; simp [dotProduct, Fin.sum_univ_two, eigPickupVec_def]
  rw [heq]
  exact ((hU 0).continuousOn_mul ((hR i q).mul (hL q 0)).continuousOn).add
    ((hU 1).continuousOn_mul ((hR i q).mul (hL q 1)).continuousOn)

private lemma intervalIntegrable_deriv_eigPickup_mulVec_A {R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (i q : Fin 2) {U : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hU : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b) :
    IntervalIntegrable
      (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x) ((A x).mulVec (U x)))
      volume a b := by
  have hcd : ContDiff ℝ 1 (fun y ↦ eigPickupVec (R y) (L y) i q) := by
    rw [contDiff_pi]; intro c; exact (hR i q).mul (hL q c)
  have hd := hcd.continuous_deriv le_rfl
  have hU_mul : ∀ r : Fin 2, IntervalIntegrable (fun x ↦ (A x).mulVec (U x) r) volume a b :=
    fun r ↦ by
      have heq : (fun x ↦ (A x).mulVec (U x) r) = fun x ↦ A x r 0 * U x 0 + A x r 1 * U x 1 := by
        ext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact ((hU 0).continuousOn_mul (hA r 0).continuous.continuousOn).add
        ((hU 1).continuousOn_mul (hA r 1).continuous.continuousOn)
  have heq : (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
        ((A x).mulVec (U x))) =
      fun x ↦ deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x 0 * (A x).mulVec (U x) 0 +
        deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x 1 * (A x).mulVec (U x) 1 := by
    ext x; simp [dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact ((hU_mul 0).continuousOn_mul ((continuous_apply 0).comp hd).continuousOn).add
    ((hU_mul 1).continuousOn_mul ((continuous_apply 1).comp hd).continuousOn)

private lemma deriv_eigPickup_add_zero {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hinv : ∀ x : ℝ, R x * L x = 1) (i k : Fin 2) (x : ℝ) :
    deriv (fun y ↦ eigPickupVec (R y) (L y) i 0) x k +
      deriv (fun y ↦ eigPickupVec (R y) (L y) i 1) x k = 0 := by
  have hdiff : ∀ q : Fin 2, DifferentiableAt ℝ (fun y ↦ eigPickupVec (R y) (L y) i q) x :=
    fun q ↦ by
      have hcd : ContDiff ℝ 1 (fun y ↦ eigPickupVec (R y) (L y) i q) := by
        rw [contDiff_pi]; intro c; exact (hR i q).mul (hL q c)
      exact hcd.contDiffAt.differentiableAt one_ne_zero
  have hd0 : deriv (fun y ↦ eigPickupVec (R y) (L y) i 0) x k =
      deriv (fun y ↦ eigPickupVec (R y) (L y) i 0 k) x := by
    have h := (hdiff 0).hasDerivAt
    rw [hasDerivAt_pi] at h
    exact (h k).deriv.symm
  have hd1 : deriv (fun y ↦ eigPickupVec (R y) (L y) i 1) x k =
      deriv (fun y ↦ eigPickupVec (R y) (L y) i 1 k) x := by
    have h := (hdiff 1).hasDerivAt
    rw [hasDerivAt_pi] at h
    exact (h k).deriv.symm
  have hd0c : DifferentiableAt ℝ (fun y ↦ eigPickupVec (R y) (L y) i 0 k) x :=
    ((hR i 0).mul (hL 0 k)).contDiffAt.differentiableAt one_ne_zero
  have hd1c : DifferentiableAt ℝ (fun y ↦ eigPickupVec (R y) (L y) i 1 k) x :=
    ((hR i 1).mul (hL 1 k)).contDiffAt.differentiableAt one_ne_zero
  rw [hd0, hd1, ← deriv_add hd0c hd1c]
  exact deriv_eigPickup_sum_zero hinv x i k

private lemma sum_waveRHSCellLM_const_one {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu alpha12 : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (_ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    {tEval : ℝ} (htEval : tEval ∈ Set.Icc tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hR_per : Function.Periodic R m.domainLength)
    (hL_per : Function.Periodic L m.domainLength)
    (hA_per : Function.Periodic A m.domainLength)
    (hinv : ∀ x : ℝ, R x * L x = 1)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (ha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos N⟩ = alpha12 q ⟨N, Nat.lt_succ_self N⟩)
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (U_bg : Fin 2 → dgSpace k m) (i : Fin 2) :
    let one : Module.polyFunSubmodule ℝ k :=
      ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩
    (∑ q : Fin 2, ∑ j : Fin N,
      let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
      let U_proj := projectWaveToMesh m dyn k U_bg
      let fHat := periodicWaveLFNumFlux dyn k R L A (nu q) (alpha12 q) i q U_proj
      waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
        tEval R L A F i q (periodicWaveVec dyn k U_proj) (periodicWaveVec m k U_bg)
        (fHat j.castSucc) (fHat j.succ) hR hL hA
        (hF.comp (continuous_id.prodMk continuous_const))
        (fun c ↦ intervalIntegrable_periodicWaveVec dyn k U_proj c _ _)
        (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg c _ _) one) =
      ∑ q : Fin 2,
        let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
        ∫ x in dyn.leftEnd..dyn.rightEnd,
          dotProduct (eigPickupVec (R x) (L x) i q) (F x tEval) := by
  intro one
  have hcell : ∀ q : Fin 2,
      (∑ j : Fin N,
        let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
        let U_proj := projectWaveToMesh m dyn k U_bg
        let fHat := periodicWaveLFNumFlux dyn k R L A (nu q) (alpha12 q) i q U_proj
        waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
          tEval R L A F i q (periodicWaveVec dyn k U_proj) (periodicWaveVec m k U_bg)
          (fHat j.castSucc) (fHat j.succ) hR hL hA
          (hF.comp (continuous_id.prodMk continuous_const))
          (fun c ↦ intervalIntegrable_periodicWaveVec dyn k U_proj c _ _)
          (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg c _ _) one) =
        (∫ x in m.leftEnd..m.rightEnd,
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
            ((A x).mulVec (periodicWaveVec m k U_bg x))) +
        (∫ x in (dynamicMesh m (nu q) (hnc q) tEval htEval).leftEnd..
            (dynamicMesh m (nu q) (hnc q) tEval htEval).rightEnd,
          dotProduct (eigPickupVec (R x) (L x) i q) (F x tEval)) := by
    intro q
    let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
    let U_proj := projectWaveToMesh m dyn k U_bg
    let fHat := periodicWaveLFNumFlux dyn k R L A (nu q) (alpha12 q) i q U_proj
    have hdlen : dyn.domainLength = m.domainLength :=
      dynamicMesh_domainLength_eq m (nu q) (hnu_per q) (hnc q) tEval htEval
    have hf_per : fHat ⟨0, Nat.succ_pos N⟩ = fHat ⟨N, Nat.lt_succ_self N⟩ := by
      refine periodicWaveLFNumFlux_zero_eq_last dyn k ?_ ?_ ?_ (hnu_per q) (ha_per q) i q U_proj
      · simpa [hdlen] using hR_per
      · simpa [hdlen] using hL_per
      · simpa [hdlen] using hA_per
    have hterm : ∀ j : Fin N,
        waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
          tEval R L A F i q (periodicWaveVec dyn k U_proj) (periodicWaveVec m k U_bg)
          (fHat j.castSucc) (fHat j.succ) hR hL hA
          (hF.comp (continuous_id.prodMk continuous_const))
          (fun c ↦ intervalIntegrable_periodicWaveVec dyn k U_proj c _ _)
          (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg c _ _) one =
          -(fHat j.succ - fHat j.castSucc) +
            (∫ x in dyn.leftEdge j..dyn.rightEdge j,
              dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
                ((A x).mulVec (periodicWaveVec m k U_bg x))) +
            (∫ x in dyn.leftEdge j..dyn.rightEdge j,
              dotProduct (eigPickupVec (R x) (L x) i q) (F x tEval)) := fun j ↦ by
      change waveELDGRHS (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
        tEval R L A F i q (periodicWaveVec dyn k U_proj) (periodicWaveVec m k U_bg)
        (fHat j.castSucc) (fHat j.succ) (fun _ ↦ 1) = _
      exact waveELDGRHS_const_one (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc)
        (nu q j.succ) tNext tEval R L A F i q (periodicWaveVec dyn k U_proj)
        (periodicWaveVec m k U_bg) (fHat j.castSucc) (fHat j.succ)
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_fin_succ_sub_castSucc_periodic fHat hf_per, neg_zero, zero_add]
    have hpx_sum := dyn.sum_intervalIntegral_eq
      (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
        ((A x).mulVec (periodicWaveVec m k U_bg x)))
      fun j ↦ intervalIntegrable_deriv_eigPickup_mulVec_A hR hL hA i q
        (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg c _ _)
    have hF_sum := dyn.sum_intervalIntegral_eq
      (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i q) (F x tEval))
      fun j ↦ intervalIntegrable_eigPickup_vec (fun r c ↦ (hR r c).continuous)
        (fun r c ↦ (hL r c).continuous) i q
        fun c ↦ ((continuous_apply c).comp
          (hF.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have hpx_shift : (∫ x in dyn.leftEnd..dyn.rightEnd,
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
            ((A x).mulVec (periodicWaveVec m k U_bg x))) =
        ∫ x in m.leftEnd..m.rightEnd,
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
            ((A x).mulVec (periodicWaveVec m k U_bg x)) :=
      intervalIntegral_mesh_shift_of_periodic dyn m hdlen
        (periodic_deriv_eigPickup_mulVec_A hR_per hL_per hA_per
          (periodicWaveVec_periodic m k U_bg) i q)
    rw [hpx_sum, hpx_shift, hF_sum]
  simp_rw [hcell, Finset.sum_add_distrib, Fin.sum_univ_two]
  have hpx0_int := intervalIntegrable_deriv_eigPickup_mulVec_A hR hL hA i 0
    (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg c _ _)
    (a := m.leftEnd) (b := m.rightEnd)
  have hpx1_int := intervalIntegrable_deriv_eigPickup_mulVec_A hR hL hA i 1
    (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg c _ _)
    (a := m.leftEnd) (b := m.rightEnd)
  have hzero_px : (∫ x in m.leftEnd..m.rightEnd,
        dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i 0) x)
          ((A x).mulVec (periodicWaveVec m k U_bg x))) +
      (∫ x in m.leftEnd..m.rightEnd,
        dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i 1) x)
          ((A x).mulVec (periodicWaveVec m k U_bg x))) = 0 := by
    rw [← intervalIntegral.integral_add hpx0_int hpx1_int]
    have hfun : (fun x ↦
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i 0) x)
            ((A x).mulVec (periodicWaveVec m k U_bg x)) +
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i 1) x)
            ((A x).mulVec (periodicWaveVec m k U_bg x))) = fun _ ↦ 0 := by
      ext x
      simp only [dotProduct, Fin.sum_univ_two]
      have h0 := deriv_eigPickup_add_zero hR hL hinv i 0 x
      have h1 := deriv_eigPickup_add_zero hR hL hinv i 1 x
      linear_combination (A x).mulVec (periodicWaveVec m k U_bg x) 0 * h0 +
        (A x).mulVec (periodicWaveVec m k U_bg x) 1 * h1
    rw [hfun, intervalIntegral.integral_zero]
  linarith

private lemma sum_waveInitCellLM_const_one {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, Continuous (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, Continuous (fun x ↦ L x r c))
    (hR_per : Function.Periodic R m.domainLength)
    (hL_per : Function.Periodic L m.domainLength)
    (hinv : ∀ x : ℝ, R x * L x = 1)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (U_init : Fin 2 → dgSpace k m) (i : Fin 2) :
    let one : Module.polyFunSubmodule ℝ k :=
      ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩
    (∑ q : Fin 2, ∑ j : Fin N,
      let up := upstreamMesh m (nu q) ht (hnc q)
      waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext tCur
        (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U_init) hR hL
        (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _) one) =
      dgTotalMass m k (U_init i) := by
  intro one
  have hq : ∀ q : Fin 2,
      (∑ j : Fin N,
        let up := upstreamMesh m (nu q) ht (hnc q)
        waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
          tCur (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U_init) hR hL
          (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _) one) =
        ∫ x in m.leftEnd..m.rightEnd,
          dotProduct (eigPickupVec (R x) (L x) i q) (periodicWaveVec m k U_init x) := fun q ↦ by
    let up := upstreamMesh m (nu q) ht (hnc q)
    have hterm : ∀ j : Fin N,
        waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
          tCur (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U_init) hR hL
          (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _) one =
          ∫ x in up.leftEdge j..up.rightEdge j,
            dotProduct (eigPickupVec (R x) (L x) i q) (periodicWaveVec m k U_init x) := fun j ↦ by
      change ∫ x in up.leftEdge j..up.rightEdge j,
          dotProduct (eigPickupVec (R x) (L x) i q) (periodicWaveVec m k U_init x) *
            adjointPullback (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
              tNext (fun _ ↦ 1) x tCur = _
      simp only [adjointPullback_const, mul_one]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    rw [up.sum_intervalIntegral_eq
      (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i q) (periodicWaveVec m k U_init x))
      fun j ↦ intervalIntegrable_eigPickup_vec hR hL i q
        fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _]
    have hdlen : up.domainLength = m.domainLength :=
      dynamicMesh_domainLength_eq m (nu q) (hnu_per q) (hnc q) tCur ⟨le_rfl, ht⟩
    exact intervalIntegral_mesh_shift_of_periodic up m hdlen
      (periodic_dotProduct_eigPickup_vec hR_per hL_per
        (periodicWaveVec_periodic m k U_init) i q)
  simp_rw [hq, Fin.sum_univ_two]
  have h0_int := intervalIntegrable_eigPickup_vec hR hL i 0
    (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _)
    (a := m.leftEnd) (b := m.rightEnd)
  have h1_int := intervalIntegrable_eigPickup_vec hR hL i 1
    (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _)
    (a := m.leftEnd) (b := m.rightEnd)
  rw [← intervalIntegral.integral_add h0_int h1_int]
  have hsum_fun : (fun x ↦
        dotProduct (eigPickupVec (R x) (L x) i 0) (periodicWaveVec m k U_init x) +
          dotProduct (eigPickupVec (R x) (L x) i 1) (periodicWaveVec m k U_init x)) =
      fun x ↦ periodicWaveVec m k U_init x i := by
    ext x; exact eigPickup_dotProduct_sum (hinv x) i (periodicWaveVec m k U_init x)
  rw [hsum_fun, dgTotalMass_eq_domain]
  change ∫ x in m.leftEnd..m.rightEnd,
      periodicExtend m.leftEnd m.domainLength (U_init i).1 x = _
  have hr : m.rightEnd = m.leftEnd + m.domainLength := by
    rw [Mesh1D.domainLength_def]; ring
  have hshift := intervalIntegral_periodicExtend_dgSpace_shift m k (U_init i) m.leftEnd
  rw [← hr] at hshift
  exact hshift

/-- **Single-evaluation global mass balance**: for any periodic consistent matrix pair `(R, L)` with
`R x * L x = 1`, periodic `A`, periodic `nu`, and periodic `alpha12`, summing
`singleEvalWaveCellLM` on $\Psi \equiv 1$ across all cells yields exact initial mass plus the
$\Delta t$-scaled source integral over the dynamic mesh. -/
theorem singleEvalWaveCellLM_sum_const_one {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu alpha12 : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    {tEval : ℝ} (htEval : tEval ∈ Set.Icc tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hR_per : Function.Periodic R m.domainLength)
    (hL_per : Function.Periodic L m.domainLength)
    (hA_per : Function.Periodic A m.domainLength)
    (hinv : ∀ x : ℝ, R x * L x = 1)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (ha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos N⟩ = alpha12 q ⟨N, Nat.lt_succ_self N⟩)
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (U_init U_bg_rhs : Fin 2 → dgSpace k m) (i : Fin 2) :
    let one : Module.polyFunSubmodule ℝ k :=
      ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩
    (∑ j : Fin N, singleEvalWaveCellLM m k nu ht hnc htEval R L A hR hL hA F hF alpha12
      U_init U_bg_rhs i j one) =
      dgTotalMass m k (U_init i) +
        (tNext - tCur) * ∑ q : Fin 2,
          let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
          ∫ x in dyn.leftEnd..dyn.rightEnd,
            dotProduct (eigPickupVec (R x) (L x) i q) (F x tEval) := by
  intro one
  have hsplit : ∀ j : Fin N,
      singleEvalWaveCellLM m k nu ht hnc htEval R L A hR hL hA F hF alpha12
        U_init U_bg_rhs i j one =
        ∑ q : Fin 2,
          (let up := upstreamMesh m (nu q) ht (hnc q)
           let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
           let U_proj := projectWaveToMesh m dyn k U_bg_rhs
           let fHat := periodicWaveLFNumFlux dyn k R L A (nu q) (alpha12 q) i q U_proj
           waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
               tNext tCur (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U_init)
               (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
               (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _) one +
             (tNext - tCur) *
               waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
                 tNext tEval R L A F i q (periodicWaveVec dyn k U_proj)
                 (periodicWaveVec m k U_bg_rhs) (fHat j.castSucc) (fHat j.succ) hR hL hA
                 (hF.comp (continuous_id.prodMk continuous_const))
                 (fun c ↦ intervalIntegrable_periodicWaveVec dyn k U_proj c _ _)
                 (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg_rhs c _ _) one) := fun j ↦ by
    change (∑ q : Fin 2,
      (let up := upstreamMesh m (nu q) ht (hnc q)
       let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
       let U_proj := projectWaveToMesh m dyn k U_bg_rhs
       let fHat := periodicWaveLFNumFlux dyn k R L A (nu q) (alpha12 q) i q U_proj
       waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
           tNext tCur (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U_init)
           (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
           (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _) +
         (tNext - tCur) •
           waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
             tNext tEval R L A F i q (periodicWaveVec dyn k U_proj)
             (periodicWaveVec m k U_bg_rhs) (fHat j.castSucc) (fHat j.succ) hR hL hA
             (hF.comp (continuous_id.prodMk continuous_const))
             (fun c ↦ intervalIntegrable_periodicWaveVec dyn k U_proj c _ _)
             (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg_rhs c _ _))) one = _
    simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_waveInitCellLM_const_one m k nu ht hnc R L (fun r c ↦ (hR r c).continuous)
    (fun r c ↦ (hL r c).continuous) hR_per hL_per hinv hnu_per U_init i]
  rw [sum_waveRHSCellLM_const_one m k nu alpha12 ht hnc htEval R L A hR hL hA hR_per hL_per hA_per
    hinv hnu_per ha_per F hF U_bg_rhs i]

/-- **Exact Forward-Euler global mass balance** with source term `F` (when `F` is periodic in $x$):
$$\sum_{j=0}^{N-1} \int_{I_j} (U_h^{n+1})_i\,dx =
\sum_{j=0}^{N-1} \int_{I_j} (U_h^n)_i\,dx + \Delta t \int_{x_a}^{x_b} F_i(x, t^n)\,dx.$$ -/
theorem forwardEulerWaveStep_mass_balance {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu alpha12 : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hR_per : Function.Periodic R m.domainLength)
    (hL_per : Function.Periodic L m.domainLength)
    (hA_per : Function.Periodic A m.domainLength)
    (hinv : ∀ x : ℝ, R x * L x = 1)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (ha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos N⟩ = alpha12 q ⟨N, Nat.lt_succ_self N⟩)
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (hF_per : ∀ c : Fin 2, Function.Periodic (fun x ↦ F x tCur c) m.domainLength)
    (U : Fin 2 → dgSpace k m) (i : Fin 2) :
    dgTotalMass m k (forwardEulerWaveStep m k nu ht hnc R L A hR hL hA F hF alpha12 U i) =
      dgTotalMass m k (U i) + (tNext - tCur) * ∫ x in m.leftEnd..m.rightEnd, F x tCur i := by
  let one : Module.polyFunSubmodule ℝ k := ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩
  have hcell : ∀ j : Fin N,
      (∫ x in m.leftEdge j..m.rightEdge j,
        (forwardEulerWaveStep m k nu ht hnc R L A hR hL hA F hF alpha12 U i).1 x) =
        singleEvalWaveCellLM m k nu ht hnc ⟨le_rfl, ht⟩ R L A hR hL hA F hF alpha12 U U i j
          one := fun j ↦ by
    have h := intervalIntegral_waveStepOfFunctional m k
      (singleEvalWaveCellLM m k nu ht hnc ⟨le_rfl, ht⟩ R L A hR hL hA F hF alpha12 U U)
      i j one
    change (∫ x in m.leftEdge j..m.rightEdge j,
      (forwardEulerWaveStep m k nu ht hnc R L A hR hL hA F hF alpha12 U i).1 x * 1) = _ at h
    simpa only [mul_one] using h
  rw [dgTotalMass_apply]
  simp_rw [hcell]
  rw [singleEvalWaveCellLM_sum_const_one m k nu alpha12 ht hnc ⟨le_rfl, ht⟩ R L A hR hL hA hR_per
    hL_per hA_per hinv hnu_per ha_per F hF U U i]
  have hshift : ∀ q : Fin 2,
      (∫ x in (dynamicMesh m (nu q) (hnc q) tCur ⟨le_rfl, ht⟩).leftEnd..
          (dynamicMesh m (nu q) (hnc q) tCur ⟨le_rfl, ht⟩).rightEnd,
        dotProduct (eigPickupVec (R x) (L x) i q) (F x tCur)) =
      ∫ x in m.leftEnd..m.rightEnd, dotProduct (eigPickupVec (R x) (L x) i q) (F x tCur) :=
    fun q ↦ intervalIntegral_mesh_shift_of_periodic
      (dynamicMesh m (nu q) (hnc q) tCur ⟨le_rfl, ht⟩) m
      (dynamicMesh_domainLength_eq m (nu q) (hnu_per q) (hnc q) tCur ⟨le_rfl, ht⟩)
      (periodic_dotProduct_eigPickup_vec hR_per hL_per hF_per i q)
  simp_rw [hshift, Fin.sum_univ_two]
  have hF_t : Continuous (fun x ↦ F x tCur) :=
    hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ tCur))
  have h0_int : IntervalIntegrable
      (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i 0) (F x tCur))
      volume m.leftEnd m.rightEnd :=
    intervalIntegrable_eigPickup_vec (fun r c ↦ (hR r c).continuous)
      (fun r c ↦ (hL r c).continuous) i 0
      fun c ↦ ((continuous_apply c).comp hF_t).intervalIntegrable _ _
  have h1_int : IntervalIntegrable
      (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i 1) (F x tCur))
      volume m.leftEnd m.rightEnd :=
    intervalIntegrable_eigPickup_vec (fun r c ↦ (hR r c).continuous)
      (fun r c ↦ (hL r c).continuous) i 1
      fun c ↦ ((continuous_apply c).comp hF_t).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add h0_int h1_int]
  have hsum_fun : (fun x ↦
        dotProduct (eigPickupVec (R x) (L x) i 0) (F x tCur) +
          dotProduct (eigPickupVec (R x) (L x) i 1) (F x tCur)) = fun x ↦ F x tCur i := by
    ext x; exact eigPickup_dotProduct_sum (hinv x) i (F x tCur)
  rw [hsum_fun]

/-- **Theorem (Mass conservation — homogeneous Forward Euler, `algorithm_Q.tex:1437–1476`)**:
for any globally consistent periodic pair `(R(x), L(x))` with `R(x) L(x) = I` (Remark
`algorithm_Q.tex:1473–1476`), periodic `A`, periodic boundary slopes `nu`, periodic `alpha12`, and
zero source `F = 0`, `forwardEulerWaveStep` preserves the total periodic mass of every component
`i : Fin 2`. -/
theorem forwardEulerWaveStep_mass_conserving {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu alpha12 : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hR_per : Function.Periodic R m.domainLength)
    (hL_per : Function.Periodic L m.domainLength)
    (hA_per : Function.Periodic A m.domainLength)
    (hinv : ∀ x : ℝ, R x * L x = 1)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (ha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos N⟩ = alpha12 q ⟨N, Nat.lt_succ_self N⟩)
    (U : Fin 2 → dgSpace k m) (i : Fin 2) :
    dgTotalMass m k (forwardEulerWaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0)
      continuous_const alpha12 U i) = dgTotalMass m k (U i) := by
  have h := forwardEulerWaveStep_mass_balance m k nu alpha12 ht hnc R L A hR hL hA hR_per hL_per
    hA_per hinv hnu_per ha_per (fun _ _ _ ↦ 0) continuous_const (fun _ _ ↦ rfl) U i
  simpa using h

/-- Entrywise $C^1$ regularity of `waveRightEigMatrix a_p` whenever $a_p$ is $C^1$. -/
theorem waveRightEigMatrix_contDiff {a_p : ℝ → ℝ} (ha : ContDiff ℝ 1 a_p) :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveRightEigMatrix a_p x r c) := fun r c ↦ by
  fin_cases r <;> fin_cases c
  · exact ha.neg
  · exact ha
  · exact contDiff_const
  · exact contDiff_const

/-- Entrywise $C^1$ regularity of `waveLeftEigMatrix a_p` whenever $a_p$ is $C^1$ and nonvanishing.
-/
theorem waveLeftEigMatrix_contDiff {a_p : ℝ → ℝ} (ha : ContDiff ℝ 1 a_p)
    (hne : ∀ x : ℝ, a_p x ≠ 0) :
    ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ waveLeftEigMatrix a_p x r c) := fun r c ↦ by
  fin_cases r <;> fin_cases c
  · change ContDiff ℝ 1 (fun x ↦ (-1 : ℝ) / (2 * a_p x))
    exact contDiff_const.div (contDiff_const.mul ha) fun x ↦ mul_ne_zero two_ne_zero (hne x)
  · exact contDiff_const
  · change ContDiff ℝ 1 (fun x ↦ (1 : ℝ) / (2 * a_p x))
    exact contDiff_const.div (contDiff_const.mul ha) fun x ↦ mul_ne_zero two_ne_zero (hne x)
  · exact contDiff_const

/-- Specialization of `forwardEulerWaveStep_mass_conserving` to the exact/approximate wave
eigenvector pair `(waveRightEigMatrix a_p, waveLeftEigMatrix a_p)` for any periodic nonvanishing
$C^1$ speed profile $a_p(x) \neq 0$. -/
theorem forwardEulerWaveStep_waveEig_mass_conserving {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu alpha12 : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (a_p : ℝ → ℝ) (ha_cd : ContDiff ℝ 1 a_p) (ha_ne : ∀ x : ℝ, a_p x ≠ 0)
    (ha_per : Function.Periodic a_p m.domainLength)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hA_per : Function.Periodic A m.domainLength)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (halpha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos N⟩ = alpha12 q ⟨N, Nat.lt_succ_self N⟩)
    (U : Fin 2 → dgSpace k m) (i : Fin 2) :
    dgTotalMass m k (forwardEulerWaveStep m k nu ht hnc (waveRightEigMatrix a_p)
      (waveLeftEigMatrix a_p) A (waveRightEigMatrix_contDiff ha_cd)
      (waveLeftEigMatrix_contDiff ha_cd ha_ne)
      hA (fun _ _ _ ↦ 0) continuous_const alpha12 U i) = dgTotalMass m k (U i) := by
  refine forwardEulerWaveStep_mass_conserving m k nu alpha12 ht hnc (waveRightEigMatrix a_p)
    (waveLeftEigMatrix a_p) A (waveRightEigMatrix_contDiff ha_cd)
    (waveLeftEigMatrix_contDiff ha_cd ha_ne) hA ?_ ?_ hA_per
    (fun x ↦ waveRightEigMatrix_mul_left (ha_ne x)) hnu_per halpha_per U i
  · intro x
    change !![-a_p (x + m.domainLength), a_p (x + m.domainLength); 1, 1] =
      !![-a_p x, a_p x; 1, 1]
    rw [ha_per x]
  · intro x
    change !![(-1 : ℝ) / (2 * a_p (x + m.domainLength)), (1 : ℝ) / 2;
        (1 : ℝ) / (2 * a_p (x + m.domainLength)), (1 : ℝ) / 2] =
      !![(-1 : ℝ) / (2 * a_p x), (1 : ℝ) / 2;
        (1 : ℝ) / (2 * a_p x), (1 : ℝ) / 2]
    rw [ha_per x]

/-- **Theorem (Mass conservation — RK2 midpoint, `algorithm_Q.tex:1245–1252, 1471`)**:
under `F = 0` and periodic consistent `(R, L, A, nu, alpha12)`, `rk2MidpointWaveStep` preserves
total periodic mass for both components `i : Fin 2`. -/
theorem rk2MidpointWaveStep_mass_conserving {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu alpha12 : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hR_per : Function.Periodic R m.domainLength)
    (hL_per : Function.Periodic L m.domainLength)
    (hA_per : Function.Periodic A m.domainLength)
    (hinv : ∀ x : ℝ, R x * L x = 1)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (ha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos N⟩ = alpha12 q ⟨N, Nat.lt_succ_self N⟩)
    (U : Fin 2 → dgSpace k m) (i : Fin 2) :
    dgTotalMass m k (rk2MidpointWaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0)
      continuous_const alpha12 U i) = dgTotalMass m k (U i) := by
  let one : Module.polyFunSubmodule ℝ k := ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩
  let tMid := (tCur + tNext) / 2
  have ht_half : tCur ≤ tMid := by dsimp only [tMid]; linarith
  have htMid_mem : tMid ∈ Set.Icc tCur tNext := ⟨ht_half, by dsimp only [tMid]; linarith⟩
  let U_mid := forwardEulerWaveStep m k nu ht_half (fun q ↦ isNonCrossingMesh_half ht (hnc q))
    R L A hR hL hA (fun _ _ _ ↦ 0) continuous_const alpha12 U
  have hcell : ∀ j : Fin N,
      (∫ x in m.leftEdge j..m.rightEdge j,
        (rk2MidpointWaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0) continuous_const
          alpha12 U i).1 x) =
        singleEvalWaveCellLM m k nu ht hnc htMid_mem R L A hR hL hA (fun _ _ _ ↦ 0)
          continuous_const alpha12 U U_mid i j one := fun j ↦ by
    have h := intervalIntegral_waveStepOfFunctional m k
      (singleEvalWaveCellLM m k nu ht hnc htMid_mem R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U U_mid)
      i j one
    change (∫ x in m.leftEdge j..m.rightEdge j,
      (rk2MidpointWaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0) continuous_const
        alpha12 U i).1 x * 1) = _ at h
    simpa only [mul_one] using h
  rw [dgTotalMass_apply]
  simp_rw [hcell]
  have hbal := singleEvalWaveCellLM_sum_const_one m k nu alpha12 ht hnc htMid_mem R L A hR hL hA
    hR_per hL_per hA_per hinv hnu_per ha_per (fun _ _ _ ↦ 0) continuous_const U U_mid i
  simpa using hbal

/-- **Theorem (Mass conservation — repaired SSPRK2, `algorithm_Q.tex:1228–1240, 1471`)**:
under `F = 0` and periodic consistent `(R, L, A, nu, alpha12)`, `ssprk2WaveStep` preserves total
periodic mass for both components `i : Fin 2`. -/
theorem ssprk2WaveStep_mass_conserving {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu alpha12 : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hR_per : Function.Periodic R m.domainLength)
    (hL_per : Function.Periodic L m.domainLength)
    (hA_per : Function.Periodic A m.domainLength)
    (hinv : ∀ x : ℝ, R x * L x = 1)
    (hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos N⟩ = nu q ⟨N, Nat.lt_succ_self N⟩)
    (ha_per : ∀ q : Fin 2, alpha12 q ⟨0, Nat.succ_pos N⟩ = alpha12 q ⟨N, Nat.lt_succ_self N⟩)
    (U : Fin 2 → dgSpace k m) (i : Fin 2) :
    dgTotalMass m k (ssprk2WaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0)
      continuous_const alpha12 U i) = dgTotalMass m k (U i) := by
  let one : Module.polyFunSubmodule ℝ k := ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩
  let U1 := forwardEulerWaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0)
    continuous_const alpha12 U
  have hcell : ∀ j : Fin N,
      (∫ x in m.leftEdge j..m.rightEdge j,
        (ssprk2WaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0)
          continuous_const alpha12 U i).1 x) =
        ∑ q : Fin 2,
          (let up := upstreamMesh m (nu q) ht (hnc q)
           let U_proj := projectWaveToMesh m up k U
           let fHat0 := periodicWaveLFNumFlux up k R L A (nu q) (alpha12 q) i q U_proj
           let fHat1 := periodicWaveLFNumFlux m k R L A (nu q) (alpha12 q) i q U1
           let dt := tNext - tCur
           waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
               tNext tCur (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U)
               (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
               (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) one +
             (dt / 2) *
               waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
                 tNext tCur R L A (fun _ _ _ ↦ 0) i q (periodicWaveVec up k U_proj)
                 (periodicWaveVec m k U) (fHat0 j.castSucc) (fHat0 j.succ) hR hL hA
                 continuous_const (fun c ↦ intervalIntegrable_periodicWaveVec up k U_proj c _ _)
                 (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) one +
             (dt / 2) *
               waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
                 tNext tNext R L A (fun _ _ _ ↦ 0) i q (periodicWaveVec m k U1)
                 (periodicWaveVec m k U1) (fHat1 j.castSucc) (fHat1 j.succ) hR hL hA
                 continuous_const
                 (fun c ↦ by
                   simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                     (m.leftEdge j) (m.rightEdge j))
                 (fun c ↦ by
                   simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                     (m.leftEdge j) (m.rightEdge j)) one) := fun j ↦ by
    have h := intervalIntegral_waveStepOfFunctional m k (fun ii jj ↦
      ∑ q : Fin 2,
        let up := upstreamMesh m (nu q) ht (hnc q)
        let U_proj := projectWaveToMesh m up k U
        let fHat0 := periodicWaveLFNumFlux up k R L A (nu q) (alpha12 q) ii q U_proj
        let fHat1 := periodicWaveLFNumFlux m k R L A (nu q) (alpha12 q) ii q U1
        let dt := tNext - tCur
        waveInitCellLM k (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
            tNext tCur (up.leftEdge jj) (up.rightEdge jj) R L ii q (periodicWaveVec m k U)
            (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
            (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) +
          (dt / 2) •
            waveRHSCellLM k (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
              tNext tCur R L A (fun _ _ _ ↦ 0) ii q (periodicWaveVec up k U_proj)
              (periodicWaveVec m k U) (fHat0 jj.castSucc) (fHat0 jj.succ) hR hL hA
              continuous_const (fun c ↦ intervalIntegrable_periodicWaveVec up k U_proj c _ _)
              (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) +
          (dt / 2) •
            waveRHSCellLM k (m.leftEdge jj) (m.rightEdge jj) (nu q jj.castSucc) (nu q jj.succ)
              tNext tNext R L A (fun _ _ _ ↦ 0) ii q (periodicWaveVec m k U1)
              (periodicWaveVec m k U1) (fHat1 jj.castSucc) (fHat1 jj.succ) hR hL hA
              continuous_const
              (fun c ↦ by
                simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                  (m.leftEdge jj) (m.rightEdge jj))
              (fun c ↦ by
                simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                  (m.leftEdge jj) (m.rightEdge jj))) i j one
    change (∫ x in m.leftEdge j..m.rightEdge j,
      (ssprk2WaveStep m k nu ht hnc R L A hR hL hA (fun _ _ _ ↦ 0)
        continuous_const alpha12 U i).1 x * 1) = _ at h
    simpa only [mul_one, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] using h
  rw [dgTotalMass_apply, Finset.sum_congr rfl fun j _ ↦ hcell j, Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hinit := sum_waveInitCellLM_const_one m k nu ht hnc R L (fun r c ↦ (hR r c).continuous)
    (fun r c ↦ (hL r c).continuous) hR_per hL_per hinv hnu_per U i
  have hrhs0 := sum_waveRHSCellLM_const_one m k nu alpha12 ht hnc ⟨le_rfl, ht⟩ R L A hR hL hA
    hR_per hL_per hA_per hinv hnu_per ha_per (fun _ _ _ ↦ 0) continuous_const U i
  have hrhs1_cell : ∀ q : Fin 2,
      (∑ j : Fin N,
        let fHat1 := periodicWaveLFNumFlux m k R L A (nu q) (alpha12 q) i q U1
        waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
          tNext tNext R L A (fun _ _ _ ↦ 0) i q (periodicWaveVec m k U1)
          (periodicWaveVec m k U1) (fHat1 j.castSucc) (fHat1 j.succ) hR hL hA continuous_const
          (fun c ↦ by
            simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
              (m.leftEdge j) (m.rightEdge j))
          (fun c ↦ by
            simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
              (m.leftEdge j) (m.rightEdge j)) one) =
        ∫ x in m.leftEnd..m.rightEnd,
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
            ((A x).mulVec (periodicWaveVec m k U1 x)) := fun q ↦ by
    let fHat1 := periodicWaveLFNumFlux m k R L A (nu q) (alpha12 q) i q U1
    have hf1_per := periodicWaveLFNumFlux_zero_eq_last m k hR_per hL_per hA_per (hnu_per q)
      (ha_per q) i q U1
    have hterm : ∀ j : Fin N,
        waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
          tNext tNext R L A (fun _ _ _ ↦ 0) i q (periodicWaveVec m k U1)
          (periodicWaveVec m k U1) (fHat1 j.castSucc) (fHat1 j.succ) hR hL hA continuous_const
          (fun c ↦ by
            simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
              (m.leftEdge j) (m.rightEdge j))
          (fun c ↦ by
            simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
              (m.leftEdge j) (m.rightEdge j)) one =
          -(fHat1 j.succ - fHat1 j.castSucc) +
            ∫ x in m.leftEdge j..m.rightEdge j,
              dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
                ((A x).mulVec (periodicWaveVec m k U1 x)) := fun j ↦ by
      change waveELDGRHS (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
        tNext tNext R L A (fun _ _ _ ↦ 0) i q (periodicWaveVec m k U1) (periodicWaveVec m k U1)
        (fHat1 j.castSucc) (fHat1 j.succ) (fun _ ↦ 1) = _
      rw [waveELDGRHS_const_one]
      simp [dynamicEdge_at_tNext]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_fin_succ_sub_castSucc_periodic fHat1 hf1_per, neg_zero, zero_add]
    exact m.sum_intervalIntegral_eq _
      fun j ↦ intervalIntegrable_deriv_eigPickup_mulVec_A hR hL hA i q
        (fun c ↦ intervalIntegrable_periodicWaveVec m k U1 c _ _)
  have hrhs0_zero : (∑ q : Fin 2, ∫ x in
        (dynamicMesh m (nu q) (hnc q) tCur ⟨le_rfl, ht⟩).leftEnd..
        (dynamicMesh m (nu q) (hnc q) tCur ⟨le_rfl, ht⟩).rightEnd,
      dotProduct (eigPickupVec (R x) (L x) i q) ((fun _ _ _ ↦ 0) x tCur)) = 0 := by
    simp
  have hpx0_int := intervalIntegrable_deriv_eigPickup_mulVec_A hR hL hA i 0
    (fun c ↦ intervalIntegrable_periodicWaveVec m k U1 c _ _)
    (a := m.leftEnd) (b := m.rightEnd)
  have hpx1_int := intervalIntegrable_deriv_eigPickup_mulVec_A hR hL hA i 1
    (fun c ↦ intervalIntegrable_periodicWaveVec m k U1 c _ _)
    (a := m.leftEnd) (b := m.rightEnd)
  have hrhs1_zero : (∑ q : Fin 2, ∫ x in m.leftEnd..m.rightEnd,
        dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i q) x)
          ((A x).mulVec (periodicWaveVec m k U1 x))) = 0 := by
    rw [Fin.sum_univ_two, ← intervalIntegral.integral_add hpx0_int hpx1_int]
    have hfun : (fun x ↦
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i 0) x)
            ((A x).mulVec (periodicWaveVec m k U1 x)) +
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i 1) x)
            ((A x).mulVec (periodicWaveVec m k U1 x))) = fun _ ↦ 0 := by
      ext x
      simp only [dotProduct, Fin.sum_univ_two]
      have h0 := deriv_eigPickup_add_zero hR hL hinv i 0 x
      have h1 := deriv_eigPickup_add_zero hR hL hinv i 1 x
      linear_combination (A x).mulVec (periodicWaveVec m k U1 x) 0 * h0 +
        (A x).mulVec (periodicWaveVec m k U1 x) 1 * h1
    rw [hfun, intervalIntegral.integral_zero]
  have hrhs0_eq : (∑ q : Fin 2, ∑ j : Fin N,
      let up := upstreamMesh m (nu q) ht (hnc q)
      let U_proj := projectWaveToMesh m up k U
      let fHat0 := periodicWaveLFNumFlux up k R L A (nu q) (alpha12 q) i q U_proj
      waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
        tNext tCur R L A (fun _ _ _ ↦ 0) i q (periodicWaveVec up k U_proj)
        (periodicWaveVec m k U) (fHat0 j.castSucc) (fHat0 j.succ) hR hL hA
        continuous_const (fun c ↦ intervalIntegrable_periodicWaveVec up k U_proj c _ _)
        (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) one) = 0 :=
    hrhs0.trans hrhs0_zero
  rw [Finset.sum_congr rfl fun q _ ↦ hrhs1_cell q, hrhs1_zero, hrhs0_eq]
  dsimp only [one] at hinit ⊢
  rw [hinit]
  ring

end MassConservation

end Papers.arxiv_2207_13736
