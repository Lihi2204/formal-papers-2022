module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.MultiscaleBasis

import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Element Bubble Stabilization Estimates

This module formalizes the element bubble multiplication operator `B_i` and the two local
bubble stability estimates (equations (4.2) and (4.3) in Lemma 4.2) of Lina Zhao and Eric Chung,
"Constraint energy minimizing generalized multiscale finite element method for convection
diffusion equation" (`arXiv:2203.16035`).

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.bubbleMul`: multiplication by the compactly
  supported element bubble `B_i`, mapping `H¹(K_i)` into `V_0(K_i) ⊆ H¹₀(Ω)` via zero extension.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.value_bubbleMul_ae`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.gradient_bubbleMul_ae`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.bubbleMul_mem_zeroTraceSubmodule`: almost
  everywhere value, weak gradient product rule, and zero-trace membership for `B_i u`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.maxLocalEigenval`: mesh-independent uniform
  maximum `max_{i, j} λ_j^{(i)} ≥ 0` over all local spectral eigenvalues.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.localSBilin_bubbleMul_ge`: bubble inf-sup lower
  bound `s_i(B_i μ, μ) ≥ (κ₀ / (max(κ₁, 1) C_π)) s_i(μ, μ)` for `μ ∈ V_aux^{(i)}`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.diffBilin_bubbleMul_le`: energy upper bound
  `a(B_i μ, B_i μ) ≤ 2 (Λ_max + C_B² β₀⁻²) s_i(μ, μ)` for `μ ∈ V_aux^{(i)}`.

## Source correspondence

* `paper2.tex`:
  * Section 4, Lemma 4.2, equations (4.2) and (4.3):
    `LocalSpectralSystem.bubbleMul`, `LocalSpectralSystem.localSBilin_bubbleMul_ge`,
    `LocalSpectralSystem.diffBilin_bubbleMul_le`.

## Formalization Notes

* `paper2.tex:381` (proof of Lemma 4.2): omits the `1/2` exponent on `max_{1 ≤ j ≤ l_i} λ_j^{(i)}`
  in `‖v_aux‖_{a(K_i)} ≤ (max_j λ_j^{(i)})^{1/2} ‖v_aux‖_{s(K_i)}`; formalized using the exact
  quadratic bound `a_i(v_aux, v_aux) ≤ (max_j λ_j^{(i)}) s_i(v_aux, v_aux)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

private def bubbleBoundConst : ℝ :=
  max 1 (S.bubbleGradConst * G.meshSize⁻¹)

private theorem bubbleBoundConst_nonneg : 0 ≤ S.bubbleBoundConst :=
  le_trans zero_le_one (le_max_left _ _)

private theorem abs_bubble_le_bubbleBoundConst (i : Fin G.numCoarse) (x : Domain2D) :
    |S.bubble i x| ≤ S.bubbleBoundConst := by
  rw [abs_of_nonneg (S.hbubble_bounds i x).1]
  exact le_trans (S.hbubble_bounds i x).2 (le_max_left _ _)

private theorem norm_grad_bubble_le_bubbleBoundConst (i : Fin G.numCoarse)
    (x : Domain2D) (hx : x ∈ (P.Omega : Set Domain2D)) :
    ‖_root_.gradient (S.bubble i) x‖ ≤ S.bubbleBoundConst :=
  le_trans (S.hbubble_grad i x hx) (le_max_right _ _)

/-- Multiplication of `u ∈ H¹(K_i)` by the element bubble function `B_i`, extended by zero
into `H¹₀(Ω)` because `B_i` has compact support inside `K_i ⊆ Ω`. -/
def bubbleMul (i : Fin G.numCoarse) (u : TauCeti.W1p volume (G.cell i) 2) : H10 P.Omega :=
  let hu : TauCeti.W1p.contDiffSMul (S.bubble i) (S.hbubble_smooth i)
      (M := S.bubbleBoundConst) S.bubbleBoundConst_nonneg
      (fun x _ ↦ S.abs_bubble_le_bubbleBoundConst i x)
      (fun x hx ↦ S.norm_grad_bubble_le_bubbleBoundConst i x (G.hcell_le i hx)) u ∈
      TauCeti.w1p0Submodule volume (G.cell i) 2 :=
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport
      (by norm_num) (S.hbubble_smooth i)
      (M := S.bubbleBoundConst) S.bubbleBoundConst_nonneg
      (fun x _ ↦ S.abs_bubble_le_bubbleBoundConst i x)
      (fun x hx ↦ S.norm_grad_bubble_le_bubbleBoundConst i x (G.hcell_le i hx))
      (S.hbubble_tsupport i).1 (S.hbubble_tsupport i).2 u
  TauCeti.W1p0.extendByZeroL (G.hcell_le i) ⟨_, hu⟩

theorem value_bubbleMul_ae (i : Fin G.numCoarse) (u : TauCeti.W1p volume (G.cell i) 2) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.value ((S.bubbleMul i u : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x =
        (G.cell i : Set Domain2D).indicator
          (fun y ↦ S.bubble i y * TauCeti.W1p.value u y) x :=
  TauCeti.W1p.value_extendByZeroL_contDiffSMul_ae (G.hcell_le i)
    (S.hbubble_smooth i) (M := S.bubbleBoundConst) S.bubbleBoundConst_nonneg
    (fun x _ ↦ S.abs_bubble_le_bubbleBoundConst i x)
    (fun x hx ↦ S.norm_grad_bubble_le_bubbleBoundConst i x (G.hcell_le i hx)) u _

theorem gradient_bubbleMul_ae (i : Fin G.numCoarse) (u : TauCeti.W1p volume (G.cell i) 2) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.gradient ((S.bubbleMul i u : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x =
        (G.cell i : Set Domain2D).indicator
          (fun y ↦ S.bubble i y • TauCeti.W1p.gradient u y +
            TauCeti.W1p.value u y • _root_.gradient (S.bubble i) y) x :=
  TauCeti.W1p.gradient_extendByZeroL_contDiffSMul_ae (G.hcell_le i)
    (S.hbubble_smooth i) (M := S.bubbleBoundConst) S.bubbleBoundConst_nonneg
    (fun x _ ↦ S.abs_bubble_le_bubbleBoundConst i x)
    (fun x hx ↦ S.norm_grad_bubble_le_bubbleBoundConst i x (G.hcell_le i hx)) u _

theorem bubbleMul_mem_zeroTraceSubmodule (i : Fin G.numCoarse)
    (u : TauCeti.W1p volume (G.cell i) 2) :
    S.bubbleMul i u ∈ P.zeroTraceSubmodule (G.cell i) := by
  rw [P.mem_zeroTraceSubmodule_iff]
  filter_upwards [S.value_bubbleMul_ae i u] with x hx hxi
  rw [hx, Set.indicator_of_notMem hxi]

/-- Mesh-independent uniform maximum `max_{i, 1 ≤ j ≤ l_i} λ_j^{(i)} ≥ 0` on local eigenvalues. -/
def maxLocalEigenval : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero G.hnumCoarse.out)))
    fun i : Fin G.numCoarse ↦
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hnumModes_pos i)))
        fun j : Fin (S.numModes i) ↦ S.eigenval i j

theorem maxLocalEigenval_def :
    S.maxLocalEigenval =
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr
          (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero G.hnumCoarse.out)))
        fun i : Fin G.numCoarse ↦
          Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hnumModes_pos i)))
            fun j : Fin (S.numModes i) ↦ S.eigenval i j := by rfl

theorem eigenval_le_maxLocalEigenval (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    S.eigenval i j ≤ S.maxLocalEigenval := by
  have h1 : S.eigenval i j ≤
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hnumModes_pos i)))
        (fun r : Fin (S.numModes i) ↦ S.eigenval i r) :=
    Finset.le_sup' (fun r : Fin (S.numModes i) ↦ S.eigenval i r) (Finset.mem_univ j)
  have h2 :
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hnumModes_pos i)))
        (fun r : Fin (S.numModes i) ↦ S.eigenval i r) ≤
      S.maxLocalEigenval :=
    Finset.le_sup'
      (fun k : Fin G.numCoarse ↦
        Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hnumModes_pos k)))
          (fun r : Fin (S.numModes k) ↦ S.eigenval k r))
      (Finset.mem_univ i)
  exact le_trans h1 h2

theorem maxLocalEigenval_nonneg : 0 ≤ S.maxLocalEigenval := by
  let i0 : Fin G.numCoarse := ⟨0, Nat.pos_of_ne_zero G.hnumCoarse.out⟩
  let j0 : Fin (S.numModes i0) := ⟨0, S.hnumModes_pos i0⟩
  exact le_trans (S.heigenval_nonneg i0 j0) (S.eigenval_le_maxLocalEigenval i0 j0)

private theorem integrable_cellABilin (i : Fin G.numCoarse)
    (a b : TauCeti.W1p volume (G.cell i) 2) :
    Integrable (fun x ↦ P.kappa x * (TauCeti.W1p.gradient a x ⬝ᵥ TauCeti.W1p.gradient b x))
      (volume.restrict (G.cell i)) := by
  have hsub := Measure.restrict_mono_set volume (G.hcell_le i :
    (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D))
  have hnorm_prod : Integrable (fun x ↦
      ‖TauCeti.W1p.gradient a x‖ * ‖TauCeti.W1p.gradient b x‖)
      (volume.restrict (G.cell i)) :=
    (Lp.memLp (TauCeti.W1p.gradient a)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient b)).norm
  have haes : AEStronglyMeasurable
      (fun x ↦ TauCeti.W1p.gradient a x ⬝ᵥ TauCeti.W1p.gradient b x)
      (volume.restrict (G.cell i)) := by
    have h1 := Lp.aestronglyMeasurable (TauCeti.W1p.gradient a)
    have h2 := Lp.aestronglyMeasurable (TauCeti.W1p.gradient b)
    exact (h1.inner h2).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        Fin.sum_univ_two]
      ring)
  have hdot : Integrable (fun x ↦ TauCeti.W1p.gradient a x ⬝ᵥ TauCeti.W1p.gradient b x)
      (volume.restrict (G.cell i)) := by
    refine hnorm_prod.mono' haes (Filter.Eventually.of_forall fun x ↦ ?_)
    have hcs : |TauCeti.W1p.gradient a x ⬝ᵥ TauCeti.W1p.gradient b x| ≤
        ‖TauCeti.W1p.gradient a x‖ * ‖TauCeti.W1p.gradient b x‖ := by
      have h := abs_real_inner_le_norm (TauCeti.W1p.gradient a x) (TauCeti.W1p.gradient b x)
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        Fin.sum_univ_two, mul_comm] using h
    simpa only [Real.norm_eq_abs] using hcs
  refine (hdot.bdd_mul (c := max P.kappa1 0) (P.hkappa_meas.mono_measure hsub) ?_).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet] with x hxi
    have hk := P.hkappa_bounds x (G.hcell_le i hxi)
    rw [Real.norm_of_nonneg (le_trans P.kappa0_pos.le hk.1)]
    exact le_trans hk.2 (le_max_left _ _)
  · dsimp only [Pi.mul_apply]

private theorem cellABilin_add_left (i : Fin G.numCoarse)
    (u v w : TauCeti.W1p volume (G.cell i) 2) :
    S.cellABilin i (u + v) w = S.cellABilin i u w + S.cellABilin i v w := by
  rw [S.cellABilin_def, S.cellABilin_def, S.cellABilin_def]
  have hint :
      (∫ x in G.cell i, P.kappa x *
        (TauCeti.W1p.gradient (u + v) x ⬝ᵥ TauCeti.W1p.gradient w x)) =
      ∫ x in G.cell i,
        (P.kappa x * (TauCeti.W1p.gradient u x ⬝ᵥ TauCeti.W1p.gradient w x) +
         P.kappa x * (TauCeti.W1p.gradient v x ⬝ᵥ TauCeti.W1p.gradient w x)) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)] with x hx
    rw [← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply, hx, Pi.add_apply, WithLp.ofLp_add, add_dotProduct]
    ring
  rw [hint, integral_add (integrable_cellABilin (G := G) i u w)
    (integrable_cellABilin (G := G) i v w)]

private theorem cellABilin_smul_left (i : Fin G.numCoarse) (c : ℝ)
    (u w : TauCeti.W1p volume (G.cell i) 2) :
    S.cellABilin i (c • u) w = c * S.cellABilin i u w := by
  rw [S.cellABilin_def, S.cellABilin_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u)] with x hx
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
    hx, Pi.smul_apply, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem cellABilin_comm (i : Fin G.numCoarse)
    (u v : TauCeti.W1p volume (G.cell i) 2) :
    S.cellABilin i u v = S.cellABilin i v u := by
  rw [S.cellABilin_def, S.cellABilin_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [dotProduct_comm]

theorem localSBilin_sum_eigenfun (i : Fin G.numCoarse)
    (c : Fin (S.numModes i) → ℝ) :
    S.localSBilin i (∑ j, c j • S.eigenfunL2 i j) (∑ j, c j • S.eigenfunL2 i j) =
      ∑ j, c j ^ 2 * S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
  have hzero : ∀ w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)),
      S.localSBilin i 0 w = 0 := by
    intro w
    rw [S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  have hsum_l : ∀ (s : Finset (Fin (S.numModes i)))
      (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))),
      S.localSBilin i (∑ j ∈ s, c j • S.eigenfunL2 i j) w =
      ∑ j ∈ s, c j * S.localSBilin i (S.eigenfunL2 i j) w := by
    intro s w
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, S.localSBilin_add_left, S.localSBilin_smul_left, ih,
        Finset.sum_insert ha]
  rw [hsum_l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [S.localSBilin_comm, hsum_l, Finset.sum_eq_single j]
  · rw [sq, mul_assoc]
  · intro j' _ hj'
    rw [S.localSBilin_eigenfunL2_eigenfunL2, S.heigenfun_orth i hj', mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ j) hm

theorem cellABilin_sum_eigenfun_le (i : Fin G.numCoarse)
    (c : Fin (S.numModes i) → ℝ) :
    S.cellABilin i (∑ j, c j • S.eigenfun i j) (∑ j, c j • S.eigenfun i j) ≤
      S.maxLocalEigenval *
        S.localSBilin i (∑ j, c j • S.eigenfunL2 i j) (∑ j, c j • S.eigenfunL2 i j) := by
  have hzero : ∀ w : TauCeti.W1p volume (G.cell i) 2, S.cellABilin i 0 w = 0 := by
    intro w
    rw [S.cellABilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero Domain2D 2 (volume.restrict (G.cell i : Set Domain2D))] with x hx
    rw [← TauCeti.W1p.gradientL_apply, map_zero, hx]
    simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_dotProduct, mul_zero]
  have hsum_l : ∀ (s : Finset (Fin (S.numModes i))) (w : TauCeti.W1p volume (G.cell i) 2),
      S.cellABilin i (∑ j ∈ s, c j • S.eigenfun i j) w =
      ∑ j ∈ s, c j * S.cellABilin i (S.eigenfun i j) w := by
    intro s w
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, S.cellABilin_add_left, S.cellABilin_smul_left, ih,
        Finset.sum_insert ha]
  rw [hsum_l, S.localSBilin_sum_eigenfun, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [S.cellABilin_comm, hsum_l, Finset.sum_eq_single j]
  · have heig : S.cellABilin i (S.eigenfun i j) (S.eigenfun i j) =
        S.eigenval i j * S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
      rw [S.cellABilin_def, S.localSBilin_eigenfunL2_eigenfunL2]
      exact S.heigen_eq i j (S.eigenfun i j) (S.heigenfun_mem i j)
    rw [heig]
    have hlam : S.eigenval i j ≤ S.maxLocalEigenval := S.eigenval_le_maxLocalEigenval i j
    have hs_nonneg : 0 ≤ S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) :=
      S.localSBilin_self_nonneg i (S.eigenfunL2 i j)
    calc
      c j * (c j * (S.eigenval i j *
          S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))) =
          S.eigenval i j * (c j ^ 2 *
            S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)) := by ring
      _ ≤ S.maxLocalEigenval * (c j ^ 2 *
            S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)) :=
          mul_le_mul_of_nonneg_right hlam (by positivity)
  · intro j' _ hj'
    have heig : S.cellABilin i (S.eigenfun i j') (S.eigenfun i j) =
        S.eigenval i j' * S.localSBilin i (S.eigenfunL2 i j') (S.eigenfunL2 i j) := by
      rw [S.cellABilin_def, S.localSBilin_eigenfunL2_eigenfunL2]
      exact S.heigen_eq i j' (S.eigenfun i j) (S.heigenfun_mem i j)
    rw [heig, S.localSBilin_eigenfunL2_eigenfunL2, S.heigenfun_orth i hj', mul_zero, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ j) hm

private theorem value_sum_eigenfun_cell_ae (i : Fin G.numCoarse)
    (c : Fin (S.numModes i) → ℝ) :
    (fun x ↦ TauCeti.W1p.value (∑ j, c j • S.eigenfun i j) x) =ᵐ[volume.restrict (G.cell i)]
      fun x ↦ ∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x := by
  have hsum : ∀ s : Finset (Fin (S.numModes i)),
      (fun x ↦ TauCeti.W1p.value (∑ j ∈ s, c j • S.eigenfun i j) x) =ᵐ[
        volume.restrict (G.cell i : Set Domain2D)]
        fun x ↦ ∑ j ∈ s, c j * TauCeti.W1p.value (S.eigenfun i j) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (G.cell i : Set Domain2D))] with x hx
      rw [Finset.sum_empty, ← TauCeti.W1p.valueL_apply, map_zero, hx, Pi.zero_apply,
        Finset.sum_empty]
    | @insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (c a • TauCeti.W1p.value (S.eigenfun i a))
        (TauCeti.W1p.value (∑ j ∈ s, c j • S.eigenfun i j)),
        Lp.coeFn_smul (c a) (TauCeti.W1p.value (S.eigenfun i a)), ih] with x hadd hsmul hih
      rw [Finset.sum_insert ha, ← TauCeti.W1p.valueL_apply, map_add, map_smul,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hadd, Pi.add_apply,
        hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]
  exact hsum Finset.univ

private theorem sum_eigenfunL2_cell_ae (i : Fin G.numCoarse)
    (c : Fin (S.numModes i) → ℝ) :
    (fun x ↦ (∑ j, c j • S.eigenfunL2 i j :
        Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x) =ᵐ[volume.restrict (G.cell i)]
      fun x ↦ ∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x := by
  have hsum : ∀ s : Finset (Fin (S.numModes i)),
      (fun x ↦ (∑ j ∈ s, c j • S.eigenfunL2 i j :
          Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x) =ᵐ[
        volume.restrict (G.cell i : Set Domain2D)]
        fun x ↦ ∑ j ∈ s, c j * TauCeti.W1p.value (S.eigenfun i j) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
      rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
    | @insert a s ha ih =>
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
          (Lp.coeFn_add (c a • S.eigenfunL2 i a) (∑ j ∈ s, c j • S.eigenfunL2 i j)),
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
          (Lp.coeFn_smul (c a) (S.eigenfunL2 i a)),
        S.coeFn_eigenfunL2_restrict i a, ih] with x hadd hsmul hrestr hih
      rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
        hrestr, hih, Finset.sum_insert ha]
  exact hsum Finset.univ

/-- Bubble inf-sup lower bound `s_i(B_i μ, μ) ≥ (κ₀ / (max(κ₁, 1) C_π)) s_i(μ, μ)`
for `μ = ∑ j, c_j φ_j^{(i)} ∈ V_aux^{(i)}` (Lemma 4.2, eq. (4.2)). -/
theorem localSBilin_bubbleMul_ge (i : Fin G.numCoarse)
    (c : Fin (S.numModes i) → ℝ) :
    (P.kappa0 / (max P.kappa1 1 * S.bubbleInfSupConst)) *
        S.localSBilin i (∑ j, c j • S.eigenfunL2 i j) (∑ j, c j • S.eigenfunL2 i j) ≤
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i (∑ j, c j • S.eigenfun i j) : H10 P.Omega) :
          TauCeti.W1p volume P.Omega 2))
        (∑ j, c j • S.eigenfunL2 i j) := by
  let μ : TauCeti.W1p volume (G.cell i) 2 := ∑ j, c j • S.eigenfun i j
  let μL2 : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) := ∑ j, c j • S.eigenfunL2 i j
  have hval_ae := S.value_sum_eigenfun_cell_ae i c
  have hvalL2_ae := S.sum_eigenfunL2_cell_ae i c
  have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
  have hk1_pos : 0 < max P.kappa1 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcpi_pos : 0 < S.bubbleInfSupConst := lt_of_lt_of_le zero_lt_one S.hbubbleInfSup_ge_one
  have hint1 : Integrable (fun x ↦ ‖P.beta x‖ ^ 2 *
      (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2)
      (volume.restrict (G.cell i)) := by
    have hcoeff_meas : AEStronglyMeasurable (fun x ↦ ‖P.beta x‖ ^ 2)
        (volume.restrict (G.cell i)) :=
      (P.hbeta_meas.mono_measure (Measure.restrict_mono_set volume (G.hcell_le i :
        (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D)))).norm.pow 2
    have hmu_sq : Integrable (fun x ↦ TauCeti.W1p.value μ x ^ 2) (volume.restrict (G.cell i)) :=
      (Lp.memLp (TauCeti.W1p.value μ)).integrable_sq
    have hmul := hmu_sq.bdd_mul (c := max P.beta1 0 ^ 2) hcoeff_meas (by
      filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet] with x hxi
      have hb := P.hbeta_bounds x (G.hcell_le i hxi)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_trans hb.2 (le_max_left _ _)) 2)
    refine hmul.congr ?_
    filter_upwards [hval_ae] with x hx
    rw [hx]
  have hint2 : Integrable (fun x ↦ ‖P.beta x‖ ^ 2 * S.bubble i x *
      (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2)
      (volume.restrict (G.cell i)) := by
    have hb_meas : AEStronglyMeasurable (S.bubble i) (volume.restrict (G.cell i)) :=
      (S.hbubble_smooth i).continuous.aestronglyMeasurable
    refine (hint1.bdd_mul (c := 1) hb_meas ?_).congr (Filter.Eventually.of_forall fun x ↦ by ring)
    filter_upwards with x
    rw [Real.norm_of_nonneg (S.hbubble_bounds i x).1]
    exact (S.hbubble_bounds i x).2
  have hs_lhs : S.localSBilin i μL2 μL2 ≤
      G.meshSize ^ (-2 : ℝ) * max P.kappa1 1 *
        ∫ x in G.cell i, ‖P.beta x‖ ^ 2 *
          (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2 := by
    rw [S.localSBilin_def, ← integral_const_mul]
    refine integral_mono_ae (integrable_localSBilin i μL2 μL2)
      (hint1.const_mul (G.meshSize ^ (-2 : ℝ) * max P.kappa1 1)) ?_
    filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet, hvalL2_ae] with x hxi hx
    have hk := P.hkappa_bounds x (G.hcell_le i hxi)
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
    rw [hx]
    calc
      G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) *
          (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) =
          (G.meshSize ^ (-2 : ℝ) * P.kappa x) *
            (‖P.beta x‖ ^ 2 * (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) := by ring
      _ ≤ (G.meshSize ^ (-2 : ℝ) * max P.kappa1 1) *
            (‖P.beta x‖ ^ 2 * (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) := by
          gcongr
          exact le_trans hk.2 (le_max_left _ _)
  have hs_rhs :
      G.meshSize ^ (-2 : ℝ) * P.kappa0 *
        (∫ x in G.cell i, ‖P.beta x‖ ^ 2 * S.bubble i x *
          (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) ≤
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i μ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        μL2 := by
    rw [S.localSBilin_def, ← integral_const_mul]
    refine integral_mono_ae (hint2.const_mul (G.meshSize ^ (-2 : ℝ) * P.kappa0))
      (integrable_localSBilin i _ μL2) ?_
    filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) (S.value_bubbleMul_ae i μ),
      hval_ae, hvalL2_ae] with x hxi hbm hx hxL2
    have hk := P.hkappa_bounds x (G.hcell_le i hxi)
    have hb_nonneg : 0 ≤ S.bubble i x := (S.hbubble_bounds i x).1
    rw [hbm, Set.indicator_of_mem hxi, hx, hxL2]
    calc
      G.meshSize ^ (-2 : ℝ) * P.kappa0 *
          (‖P.beta x‖ ^ 2 * S.bubble i x *
            (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) =
          (G.meshSize ^ (-2 : ℝ) * P.kappa0) *
            (‖P.beta x‖ ^ 2 * S.bubble i x *
              (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) := rfl
      _ ≤ (G.meshSize ^ (-2 : ℝ) * P.kappa x) *
            (‖P.beta x‖ ^ 2 * S.bubble i x *
              (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) := by
          gcongr
          exact hk.1
      _ = G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            (S.bubble i x * (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x)) *
            (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) := by ring
  have hcoer := S.hbubble_coercive i c
  have hden : 0 < max P.kappa1 1 * S.bubbleInfSupConst := mul_pos hk1_pos hcpi_pos
  rw [le_iff_lt_or_eq] at hs_lhs
  have hmul_le : S.localSBilin i μL2 μL2 ≤
      ((max P.kappa1 1 * S.bubbleInfSupConst) / P.kappa0) *
        S.localSBilin i
          (TauCeti.W1p.value ((S.bubbleMul i μ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
          μL2 := by
    have h1 : S.localSBilin i μL2 μL2 ≤
        G.meshSize ^ (-2 : ℝ) * max P.kappa1 1 *
          (S.bubbleInfSupConst *
            ∫ x in G.cell i, ‖P.beta x‖ ^ 2 * S.bubble i x *
              (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) := by
      have h0 : S.localSBilin i μL2 μL2 ≤ G.meshSize ^ (-2 : ℝ) * max P.kappa1 1 *
          ∫ x in G.cell i, ‖P.beta x‖ ^ 2 *
            (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2 :=
        hs_lhs.elim le_of_lt le_of_eq
      exact le_trans h0 (mul_le_mul_of_nonneg_left hcoer (by positivity))
    calc
      S.localSBilin i μL2 μL2 ≤
          G.meshSize ^ (-2 : ℝ) * max P.kappa1 1 *
            (S.bubbleInfSupConst *
              ∫ x in G.cell i, ‖P.beta x‖ ^ 2 * S.bubble i x *
                (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) := h1
      _ = ((max P.kappa1 1 * S.bubbleInfSupConst) / P.kappa0) *
            (G.meshSize ^ (-2 : ℝ) * P.kappa0 *
              ∫ x in G.cell i, ‖P.beta x‖ ^ 2 * S.bubble i x *
                (∑ j, c j * TauCeti.W1p.value (S.eigenfun i j) x) ^ 2) := by
          field_simp [P.kappa0_pos.ne']
      _ ≤ ((max P.kappa1 1 * S.bubbleInfSupConst) / P.kappa0) *
            S.localSBilin i
              (TauCeti.W1p.value ((S.bubbleMul i μ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
              μL2 :=
          mul_le_mul_of_nonneg_left hs_rhs (div_nonneg hden.le P.kappa0_pos.le)
  have hfac_pos : 0 < P.kappa0 / (max P.kappa1 1 * S.bubbleInfSupConst) :=
    div_pos P.kappa0_pos hden
  calc
    (P.kappa0 / (max P.kappa1 1 * S.bubbleInfSupConst)) * S.localSBilin i μL2 μL2 ≤
        (P.kappa0 / (max P.kappa1 1 * S.bubbleInfSupConst)) *
          (((max P.kappa1 1 * S.bubbleInfSupConst) / P.kappa0) *
            S.localSBilin i
              (TauCeti.W1p.value ((S.bubbleMul i μ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
              μL2) :=
      mul_le_mul_of_nonneg_left hmul_le hfac_pos.le
    _ = S.localSBilin i
          (TauCeti.W1p.value ((S.bubbleMul i μ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
          μL2 := by
      field_simp [P.kappa0_pos.ne', hden.ne']

theorem ae_eq_zero_of_mem_zeroTraceSubmodule {U : Opens Domain2D} {u : H10 P.Omega}
    (hu : u ∈ P.zeroTraceSubmodule U) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      x ∉ (U : Set Domain2D) → TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) x = 0 := by
  rw [P.mem_zeroTraceSubmodule_iff] at hu
  exact hu

private theorem gradient_ae_eq_zero_on_cell_of_mem_zeroTraceSubmodule
    {U : Opens Domain2D} {u : H10 P.Omega} (hu : u ∈ P.zeroTraceSubmodule U)
    {m : Fin G.numCoarse} (hdisj : Disjoint (G.cell m : Set Domain2D) (U : Set Domain2D)) :
    ∀ᵐ x ∂volume.restrict (G.cell m),
      TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x = 0 := by
  refine TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (ae_eq_zero_of_mem_zeroTraceSubmodule hu),
    ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hx hxm
  exact hx (Set.disjoint_left.mp hdisj hxm)

private theorem integrable_localABilin_omega (u : TauCeti.W1p volume P.Omega 2) :
    Integrable (fun x ↦ P.kappa x *
      (TauCeti.W1p.gradient u x ⬝ᵥ TauCeti.W1p.gradient u x))
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand u u
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    inner_zero_left, zero_mul, add_zero]
  ring

private theorem integrable_localABilin_cell (i : Fin G.numCoarse)
    (u : TauCeti.W1p volume P.Omega 2) :
    Integrable (fun x ↦ P.kappa x *
      (TauCeti.W1p.gradient u x ⬝ᵥ TauCeti.W1p.gradient u x))
      (volume.restrict (G.cell i)) :=
  (integrable_localABilin_omega u).mono_measure
    (Measure.restrict_mono_set volume (G.hcell_le i :
      (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D)))

theorem diffBilin_eq_localABilin_of_mem_zeroTraceSubmodule_cell
    (i : Fin G.numCoarse) {v : H10 P.Omega} (hv : v ∈ P.zeroTraceSubmodule (G.cell i)) :
    P.diffBilin v v =
      S.localABilin i (v : TauCeti.W1p volume P.Omega 2)
        (v : TauCeti.W1p volume P.Omega 2) := by
  rw [P.diffBilin_eq_integral, S.localABilin_def]
  have hint := integrable_localABilin_omega (P := P) (v : TauCeti.W1p volume P.Omega 2)
  rw [integral_eq_sum_cell (G := G) hint, Finset.sum_eq_single i]
  · intro m _ hmi
    refine integral_eq_zero_of_ae ?_
    filter_upwards [gradient_ae_eq_zero_on_cell_of_mem_zeroTraceSubmodule hv
      (G.hcell_disjoint hmi)] with x hx
    simp only [hx, WithLp.ofLp_zero, zero_dotProduct, mul_zero, Pi.zero_apply]
  · intro hm
    exact absurd (Finset.mem_univ i) hm

private theorem pointwise_bubbleMul_grad_le (i : Fin G.numCoarse)
    (μ : TauCeti.W1p volume (G.cell i) 2) (v : H10 P.Omega) (x : Domain2D)
    (hxi : x ∈ (G.cell i : Set Domain2D))
    (hgrad : TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x =
      S.bubble i x • TauCeti.W1p.gradient μ x +
        TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x) :
    P.kappa x *
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x) ≤
      2 * (P.kappa x * (TauCeti.W1p.gradient μ x ⬝ᵥ TauCeti.W1p.gradient μ x)) +
        2 * (S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value μ x * TauCeti.W1p.value μ x) := by
  have hk := P.hkappa_bounds x (G.hcell_le i hxi)
  have hb := P.hbeta_bounds x (G.hcell_le i hxi)
  have hbnd := S.hbubble_bounds i x
  have hbg := S.hbubble_grad i x (G.hcell_le i hxi)
  have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
  have hdot_v : TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
      TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x =
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, Fin.sum_univ_two]
  have hdot_mu : TauCeti.W1p.gradient μ x ⬝ᵥ TauCeti.W1p.gradient μ x =
      ‖TauCeti.W1p.gradient μ x‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, Fin.sum_univ_two]
  rw [hdot_v, hdot_mu, hgrad]
  have htri : ‖S.bubble i x • TauCeti.W1p.gradient μ x +
        TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖ ^ 2 ≤
      2 * ‖S.bubble i x • TauCeti.W1p.gradient μ x‖ ^ 2 +
        2 * ‖TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖ ^ 2 := by
    have h1 := norm_add_le (S.bubble i x • TauCeti.W1p.gradient μ x)
      (TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x)
    have h2 : ‖S.bubble i x • TauCeti.W1p.gradient μ x +
        TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖ ^ 2 ≤
        (‖S.bubble i x • TauCeti.W1p.gradient μ x‖ +
          ‖TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := sq_nonneg (‖S.bubble i x • TauCeti.W1p.gradient μ x‖ -
      ‖TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖)
    linarith
  have hterm1 : ‖S.bubble i x • TauCeti.W1p.gradient μ x‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient μ x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hbnd.1, mul_pow]
    have hb_sq : S.bubble i x ^ 2 ≤ 1 := by nlinarith [hbnd.1, hbnd.2]
    exact mul_le_of_le_one_left (sq_nonneg _) hb_sq
  have hbeta_inv : (1 : ℝ) ≤ P.beta0 ^ (-2 : ℝ) * ‖P.beta x‖ ^ 2 := by
    have hb_sq : P.beta0 ^ (2 : ℝ) ≤ ‖P.beta x‖ ^ 2 := by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ P.beta0_pos.le hb.1 2
    have hpow0 : P.beta0 ^ (-2 : ℝ) * P.beta0 ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add P.beta0_pos]
      norm_num
    nlinarith [Real.rpow_nonneg P.beta0_pos.le (-2 : ℝ)]
  have hH_inv : G.meshSize⁻¹ ^ 2 = G.meshSize ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast G.meshSize⁻¹, ← Real.rpow_neg_one, ← Real.rpow_mul G.hmeshSize.le]
    norm_num
  have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
  have hterm2 : ‖TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖ ^ 2 ≤
      (S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
        (G.meshSize ^ (-2 : ℝ) * ‖P.beta x‖ ^ 2 * TauCeti.W1p.value μ x ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hgrad_sq : ‖_root_.gradient (S.bubble i) x‖ ^ 2 ≤
        S.bubbleGradConst ^ 2 * G.meshSize ^ (-2 : ℝ) := by
      rw [← hH_inv, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hbg 2
    calc
      TauCeti.W1p.value μ x ^ 2 * ‖_root_.gradient (S.bubble i) x‖ ^ 2 ≤
          TauCeti.W1p.value μ x ^ 2 * (S.bubbleGradConst ^ 2 * G.meshSize ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg _)
      _ ≤ TauCeti.W1p.value μ x ^ 2 * (S.bubbleGradConst ^ 2 * G.meshSize ^ (-2 : ℝ)) *
            (P.beta0 ^ (-2 : ℝ) * ‖P.beta x‖ ^ 2) :=
        le_mul_of_one_le_right
          (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hH_nonneg)) hbeta_inv
      _ = (S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            (G.meshSize ^ (-2 : ℝ) * ‖P.beta x‖ ^ 2 * TauCeti.W1p.value μ x ^ 2) := by ring
  calc
    P.kappa x * ‖S.bubble i x • TauCeti.W1p.gradient μ x +
        TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖ ^ 2 ≤
        P.kappa x * (2 * ‖S.bubble i x • TauCeti.W1p.gradient μ x‖ ^ 2 +
          2 * ‖TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left htri hk_nonneg
    _ ≤ P.kappa x * (2 * ‖TauCeti.W1p.gradient μ x‖ ^ 2 +
          2 * ((S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            (G.meshSize ^ (-2 : ℝ) * ‖P.beta x‖ ^ 2 * TauCeti.W1p.value μ x ^ 2))) := by gcongr
    _ = 2 * (P.kappa x * ‖TauCeti.W1p.gradient μ x‖ ^ 2) +
          2 * (S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
              TauCeti.W1p.value μ x * TauCeti.W1p.value μ x) := by ring

private theorem localABilin_bubbleMul_le_aux (i : Fin G.numCoarse)
    (c : Fin (S.numModes i) → ℝ) :
    S.localABilin i
        ((S.bubbleMul i (∑ j, c j • S.eigenfun i j) : H10 P.Omega) :
          TauCeti.W1p volume P.Omega 2)
        ((S.bubbleMul i (∑ j, c j • S.eigenfun i j) : H10 P.Omega) :
          TauCeti.W1p volume P.Omega 2) ≤
      2 * S.cellABilin i (∑ j, c j • S.eigenfun i j) (∑ j, c j • S.eigenfun i j) +
        2 * (S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          S.localSBilin i (∑ j, c j • S.eigenfunL2 i j) (∑ j, c j • S.eigenfunL2 i j) := by
  let μ : TauCeti.W1p volume (G.cell i) 2 := ∑ j, c j • S.eigenfun i j
  let μL2 : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) := ∑ j, c j • S.eigenfunL2 i j
  let v : H10 P.Omega := S.bubbleMul i μ
  change S.localABilin i (v : TauCeti.W1p volume P.Omega 2)
      (v : TauCeti.W1p volume P.Omega 2) ≤ _
  let C_b : ℝ := S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)
  change _ ≤ 2 * S.cellABilin i μ μ + 2 * C_b * S.localSBilin i μL2 μL2
  have hint_lhs := integrable_localABilin_cell (G := G) i
    (v : TauCeti.W1p volume P.Omega 2)
  have hint_a := integrable_cellABilin (G := G) i μ μ
  have hint_s : Integrable (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
      TauCeti.W1p.value μ x * TauCeti.W1p.value μ x) (volume.restrict (G.cell i)) := by
    have hsub := Measure.restrict_mono_set volume (G.hcell_le i :
      (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D))
    have hmul := (Lp.memLp (TauCeti.W1p.value μ)).integrable_mul (Lp.memLp (TauCeti.W1p.value μ))
    have hcoeff : AEStronglyMeasurable
        (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2)
        (volume.restrict (G.cell i)) :=
      (aestronglyMeasurable_const.mul (P.hkappa_meas.mono_measure hsub)).mul
        ((P.hbeta_meas.mono_measure hsub).norm.pow 2)
    let C0 : ℝ := G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 * max P.beta1 0 ^ 2
    have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
    refine (hmul.bdd_mul (c := C0) hcoeff ?_).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet] with x hxi
      have hk := P.hkappa_bounds x (G.hcell_le i hxi)
      have hb := P.hbeta_bounds x (G.hcell_le i hxi)
      have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [C0]
      gcongr
      · exact le_trans hk.2 (le_max_left _ _)
      · exact le_trans hb.2 (le_max_left _ _)
    · dsimp only [Pi.mul_apply]
      ring
  have hint_rhs : Integrable (fun x ↦
      2 * (P.kappa x * (TauCeti.W1p.gradient μ x ⬝ᵥ TauCeti.W1p.gradient μ x)) +
      2 * C_b * (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value μ x * TauCeti.W1p.value μ x))
      (volume.restrict (G.cell i)) :=
    (hint_a.const_mul 2).add (hint_s.const_mul (2 * C_b))
  have hv_grad_ae : ∀ᵐ x ∂volume.restrict (G.cell i),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x =
        S.bubble i x • TauCeti.W1p.gradient μ x +
          TauCeti.W1p.value μ x • _root_.gradient (S.bubble i) x := by
    filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) (S.gradient_bubbleMul_ae i μ)] with
      x hxi hx
    rw [hx, Set.indicator_of_mem hxi]
  have hpoint_int :
      (∫ x in G.cell i, P.kappa x *
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x)) ≤
      ∫ x in G.cell i,
        (2 * (P.kappa x * (TauCeti.W1p.gradient μ x ⬝ᵥ TauCeti.W1p.gradient μ x)) +
         2 * C_b * (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
           TauCeti.W1p.value μ x * TauCeti.W1p.value μ x)) := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet, hv_grad_ae] with x hxi hgrad
    exact S.pointwise_bubbleMul_grad_le i μ v x hxi hgrad
  have hs_eq :
      (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value μ x * TauCeti.W1p.value μ x) = S.localSBilin i μL2 μL2 := by
    rw [S.localSBilin_def]
    refine integral_congr_ae ?_
    filter_upwards [S.value_sum_eigenfun_cell_ae i c, S.sum_eigenfunL2_cell_ae i c] with
      x hx1 hx2
    rw [hx1, hx2]
  have hrhs_eq :
      (∫ x in G.cell i,
        (2 * (P.kappa x * (TauCeti.W1p.gradient μ x ⬝ᵥ TauCeti.W1p.gradient μ x)) +
         2 * C_b * (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
           TauCeti.W1p.value μ x * TauCeti.W1p.value μ x))) =
      2 * S.cellABilin i μ μ + 2 * C_b * S.localSBilin i μL2 μL2 := by
    rw [integral_add (hint_a.const_mul 2) (hint_s.const_mul (2 * C_b)),
      integral_const_mul, integral_const_mul, S.cellABilin_def, hs_eq]
  rw [S.localABilin_def]
  exact hpoint_int.trans_eq hrhs_eq

/-- Energy bound `a(B_i μ, B_i μ) ≤ 2 (Λ_max + C_B² β₀⁻²) s_i(μ, μ)` for
`μ = ∑ j, c_j φ_j^{(i)} ∈ V_aux^{(i)}` (Lemma 4.2, eq. (4.3)). -/
theorem diffBilin_bubbleMul_le (i : Fin G.numCoarse)
    (c : Fin (S.numModes i) → ℝ) :
    P.diffBilin (S.bubbleMul i (∑ j, c j • S.eigenfun i j))
        (S.bubbleMul i (∑ j, c j • S.eigenfun i j)) ≤
      2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
        S.localSBilin i (∑ j, c j • S.eigenfunL2 i j) (∑ j, c j • S.eigenfunL2 i j) := by
  let μ : TauCeti.W1p volume (G.cell i) 2 := ∑ j, c j • S.eigenfun i j
  let μL2 : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) := ∑ j, c j • S.eigenfunL2 i j
  change P.diffBilin (S.bubbleMul i μ) (S.bubbleMul i μ) ≤
    2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
      S.localSBilin i μL2 μL2
  rw [S.diffBilin_eq_localABilin_of_mem_zeroTraceSubmodule_cell i
    (S.bubbleMul_mem_zeroTraceSubmodule i μ)]
  have h1 := S.localABilin_bubbleMul_le_aux i c
  have heig := S.cellABilin_sum_eigenfun_le i c
  change S.cellABilin i μ μ ≤ S.maxLocalEigenval * S.localSBilin i μL2 μL2 at heig
  linarith

end LocalSpectralSystem

end Papers.arxiv_2203_16035
