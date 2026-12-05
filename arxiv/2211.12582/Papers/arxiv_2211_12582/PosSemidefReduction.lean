module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iliyas Noman, Yuan Yao, "Spectral
   conditions for spherical 2-distance sets", arXiv:2211.12582,
   https://arxiv.org/abs/2211.12582, DOI: https://doi.org/10.1016/j.disc.2025.114795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12582.Defs
public import Papers.arxiv_2211_12582.Representability
public import Papers.arxiv_2211_12582.SecondEigenvalue

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2211_12582.InterlacingBridge

/-!
# Reduction of the Positive-Semidefinite Condition

Formalizes Section 5 (`reduction`, L246--320) of Noman and Yao, *Spectral Conditions for Spherical
Two-Distance Sets* (`arXiv:2211.12582`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12582».exists_bound_mul_sub_dotProduct_adjMatrix_ge_sq_dotProduct_onesVec`:
  subspace quadratic-form upper bound characterization (Lemma 5.1, `\label{pom}`).
* `Papers.«arxiv-2211.12582».exists_bound_of_cond5Bar`: specialization of Lemma 5.1 to
  $\mathbf{1}^\perp$ under `Cond1Bar` and `Cond5Bar`.
* `Papers.«arxiv-2211.12582».cond4Bar_spectralMatrixBBar_iff_cond1Bar_cond5Bar`: unconditional
  matrix equivalence `Cond4Bar (λ₂ I - A_G) ↔ Cond1Bar (λ₂ I - A_G) ∧ Cond5Bar G`.
* `Papers.«arxiv-2211.12582».isSphericallyRepresentable_iff_cond1Bar_cond5Bar`: repaired
  Lemma 5.2 (`\label{ref4}`) characterizing spherical representability via `0 < λ₂(G)`,
  `Cond1Bar`, and `Cond5Bar`.
* `Papers.«arxiv-2211.12582».cond5Bar_iff_mulVec_eq_zero_of_cond1Bar`: equivalence between
  `Cond5Bar` and the nullspace condition `w ⬝ᵥ (B̄ *ᵥ w) = 0 → B̄ *ᵥ w = 0` on $\mathbf{1}^\perp$
  under `Cond1Bar`.
* `Papers.«arxiv-2211.12582».isSphericallyRepresentable_iff_cond1Bar_ker`: repaired Lemma 5.3
  (`\label{last}`) characterizing spherical representability via `0 < λ₂(G)`, `Cond1Bar`, and the
  nullspace condition on $\mathbf{1}^\perp$.
* `Papers.«arxiv-2211.12582».exists_cond1Bar_cond5Bar_ker_not_isSphericallyRepresentable`:
  explicit `Fin 4` ($K_4$) counterexample showing Lemmas 5.2 and 5.3 fail when `0 < λ₂(G)` is
  omitted.

## Source correspondence

* `paper.tex`, Section `reduction` (L246--320): Lemma 5.1 (`\label{pom}`), Lemma 5.2
  (`\label{ref4}`), and Lemma 5.3 (`\label{last}`).

## Formalization notes

* In `paper.tex`, Lemmas 5.2 (`\label{ref4}`, L277--283) and 5.3 (`\label{last}`, L314--316) omit
  the positivity requirement $\lambda_2(G) > 0$. For $K_4$ ($d = 2$, $\lambda_2(K_4) = -1$),
  `Cond1Bar`, `Cond5Bar`, and the nullspace condition all hold on $\mathbf{1}^\perp$, yet $K_4$ is
  complete multipartite and hence not spherically representable. We formalize the repaired
  equivalences with `0 < secondEigenvalue G` and verify
  `exists_cond1Bar_cond5Bar_ker_not_isSphericallyRepresentable`. See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2211_12582

open Matrix SimpleGraph
open scoped BigOperators

public section

/-! ### Section 1: Quadratic-Form Helpers and Subspace Bound -/

section SubspaceBound

private lemma dotProduct_mulVec_comm_of_symm {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : Mᵀ = M) (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

private lemma dotProduct_mulVec_eq_zero_of_cond1Bar {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : Mᵀ = M) (h1 : Cond1Bar M) {w x : V → ℝ}
    (hw : w ∈ onesOrthSubmodule V) (hx : x ∈ onesOrthSubmodule V)
    (hw0 : w ⬝ᵥ (M *ᵥ w) = 0) :
    x ⬝ᵥ (M *ᵥ w) = 0 := by
  let a : ℝ := x ⬝ᵥ (M *ᵥ x)
  let b : ℝ := x ⬝ᵥ (M *ᵥ w)
  have ha : 0 ≤ a := (cond1Bar_def M).mp h1 x hx
  let t : ℝ := -b / (a + 1)
  have ht_mem : w + t • x ∈ onesOrthSubmodule V :=
    (onesOrthSubmodule V).add_mem hw ((onesOrthSubmodule V).smul_mem t hx)
  have hquad := (cond1Bar_def M).mp h1 (w + t • x) ht_mem
  have hwx : w ⬝ᵥ (M *ᵥ x) = b := dotProduct_mulVec_comm_of_symm hM w x
  have hexp : (w + t • x) ⬝ᵥ (M *ᵥ (w + t • x)) = 2 * t * b + t ^ 2 * a := by
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw0, hwx]
    change 0 + t * b + (t * b + t * (t * a)) = 2 * t * b + t ^ 2 * a
    ring
  rw [hexp] at hquad
  have hden : 0 < a + 1 := by linarith
  have hcalc : 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    dsimp only [t]
    field_simp
    ring
  rw [hcalc] at hquad
  have hnum : 0 ≤ -(b ^ 2 * (a + 2)) := by
    have hsq : 0 < (a + 1) ^ 2 := sq_pos_of_pos hden
    exact (div_nonneg_iff.mp hquad).resolve_right (fun h ↦ by linarith) |>.1
  have hb2 : b ^ 2 = 0 := by nlinarith
  exact sq_eq_zero_iff.mp hb2

private lemma eucl_norm_sq_eq_dotProduct {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct]

private lemma continuous_quadForm_eucl {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    Continuous (fun x : EuclideanSpace ℝ V ↦ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := by
  have hcoord : ∀ i : V, Continuous (fun x : EuclideanSpace ℝ V ↦ x.ofLp i) := fun i ↦
    PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) i
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

private lemma dotProduct_onesVec_adjMatrix_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    (onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) ^ 2 ≤
      ((G.adjMatrix ℝ *ᵥ onesVec V) ⬝ᵥ (G.adjMatrix ℝ *ᵥ onesVec V)) * (v ⬝ᵥ v) := by
  let a : V → ℝ := G.adjMatrix ℝ *ᵥ onesVec V
  have hsymm : onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = a ⬝ᵥ v := by
    rw [dotProduct_mulVec_comm_of_symm (G.isSymm_adjMatrix (α := ℝ)).eq, dotProduct_comm]
  rw [hsymm]
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a v

private lemma exists_bound_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (h1 : Cond1Bar (spectralMatrixBBar G hV)) :
    ∀ n : ℕ, ∀ U : Submodule ℝ (V → ℝ), Module.finrank ℝ U = n → U ≤ onesOrthSubmodule V →
      (∀ v ∈ U, v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v) = 0 →
        onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 0) →
      ∃ r : ℝ, ∀ v ∈ U,
        (onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) ^ 2 ≤
          r * (Fintype.card V : ℝ) * (v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hdim hU hzero
    by_cases hbot : U = ⊥
    · refine ⟨0, fun v hv ↦ ?_⟩
      rw [hbot, Submodule.mem_bot] at hv
      subst hv
      simp
    · obtain ⟨u₀, hu₀U, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let e : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
      let Ueucl : Submodule ℝ (EuclideanSpace ℝ V) := U.map e.symm.toLinearMap
      let K : Set (EuclideanSpace ℝ V) :=
        Metric.sphere (0 : EuclideanSpace ℝ V) 1 ∩ (Ueucl : Set (EuclideanSpace ℝ V))
      have hK_compact : IsCompact K :=
        (isCompact_sphere (0 : EuclideanSpace ℝ V) 1).inter_right
          Ueucl.isClosed_of_finiteDimensional
      have hK_nonempty : K.Nonempty := by
        let y : EuclideanSpace ℝ V := e.symm u₀
        have hy_ne : y ≠ 0 := fun h0 ↦ hu₀_ne (by simpa [y] using congrArg e h0)
        have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hny_pos.ne']
        · exact Ueucl.smul_mem ‖y‖⁻¹ ⟨u₀, hu₀U, rfl⟩
      let f : EuclideanSpace ℝ V → ℝ :=
        fun x ↦ x.ofLp ⬝ᵥ (spectralMatrixBBar G hV *ᵥ x.ofLp)
      have hf_cont : Continuous f := continuous_quadForm_eucl (spectralMatrixBBar G hV)
      obtain ⟨w, hwK, hw_min⟩ := hK_compact.exists_isMinOn hK_nonempty hf_cont.continuousOn
      have hw_norm : ‖w‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hwK.1
      have hw_mem_U : w.ofLp ∈ U := by
        rcases hwK.2 with ⟨v, hvU, hvw⟩
        have hvw' : v = w.ofLp := (e.apply_symm_apply v).symm.trans (congrArg e hvw)
        exact hvw' ▸ hvU
      have hfw_nonneg : 0 ≤ f w := (cond1Bar_def _).mp h1 w.ofLp (hU hw_mem_U)
      rcases eq_or_lt_of_le hfw_nonneg with hfw_eq | hfw_pos
      · let w₀ : V → ℝ := w.ofLp
        have hw₀_dot : w₀ ⬝ᵥ w₀ = 1 := by
          have hsq := eucl_norm_sq_eq_dotProduct w
          rw [hw_norm, one_pow] at hsq
          exact hsq.symm
        have hw₀_B : w₀ ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w₀) = 0 := hfw_eq.symm
        have hw₀_A : onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ w₀) = 0 := hzero w₀ hw_mem_U hw₀_B
        let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ v ⬝ᵥ w₀
            map_add' := fun x y ↦ add_dotProduct x y w₀
            map_smul' := fun c x ↦ by simp [smul_dotProduct] }
        let U' : Submodule ℝ (V → ℝ) := U ⊓ LinearMap.ker φ
        have hU'_lt : U' < U := by
          refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
          have hmem : w₀ ∈ U' := heq.symm ▸ hw_mem_U
          have hker : w₀ ⬝ᵥ w₀ = 0 := LinearMap.mem_ker.mp hmem.2
          linarith
        have hU'_dim : Module.finrank ℝ U' < n := by
          rw [← hdim]
          exact Submodule.finrank_lt_finrank_of_lt hU'_lt
        obtain ⟨r, hr⟩ := ih (Module.finrank ℝ U') hU'_dim U' rfl (inf_le_left.trans hU)
          (fun v hv ↦ hzero v hv.1)
        refine ⟨r, fun v hv ↦ ?_⟩
        let c : ℝ := v ⬝ᵥ w₀
        let x : V → ℝ := v - c • w₀
        have hxU : x ∈ U := U.sub_mem hv (U.smul_mem c hw_mem_U)
        have hxU' : x ∈ U' := by
          refine ⟨hxU, LinearMap.mem_ker.mpr ?_⟩
          change (v - c • w₀) ⬝ᵥ w₀ = 0
          rw [sub_dotProduct, smul_dotProduct, hw₀_dot, smul_eq_mul, mul_one, sub_self]
        have hv_eq : v = c • w₀ + x := by dsimp only [x]; abel
        have hsymm := spectralMatrixBBar_transpose G hV
        have hxw₀ : x ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w₀) = 0 :=
          dotProduct_mulVec_eq_zero_of_cond1Bar hsymm h1 (hU hw_mem_U) (hU hxU) hw₀_B
        have hw₀x : w₀ ⬝ᵥ (spectralMatrixBBar G hV *ᵥ x) = 0 := by
          rw [dotProduct_mulVec_comm_of_symm hsymm, hxw₀]
        have hquad_eq : v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v) =
            x ⬝ᵥ (spectralMatrixBBar G hV *ᵥ x) := by
          rw [hv_eq, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw₀_B, hw₀x, hxw₀]
          ring
        have hlin_eq : onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
            onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
          rw [hv_eq, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
            hw₀_A, mul_zero, zero_add]
        rw [hquad_eq, hlin_eq]
        exact hr x hxU'
      · let C : ℝ := (G.adjMatrix ℝ *ᵥ onesVec V) ⬝ᵥ (G.adjMatrix ℝ *ᵥ onesVec V)
        have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
        let r : ℝ := C / ((Fintype.card V : ℝ) * f w)
        refine ⟨r, fun v hv ↦ ?_⟩
        by_cases hv0 : v = 0
        · subst hv0; simp
        · let y : EuclideanSpace ℝ V := e.symm v
          have hy_ne : y ≠ 0 := fun h0 ↦ hv0 (by simpa [y] using congrArg e h0)
          have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
          have hzK : ‖y‖⁻¹ • y ∈ K := by
            refine ⟨?_, Ueucl.smul_mem ‖y‖⁻¹ ⟨v, hv, rfl⟩⟩
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hny_pos.ne']
          have hmin : f w ≤ f (‖y‖⁻¹ • y) := hw_min hzK
          have hvv : ‖y‖ ^ 2 = v ⬝ᵥ v := eucl_norm_sq_eq_dotProduct y
          have hfz : f (‖y‖⁻¹ • y) = (v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v)) / (v ⬝ᵥ v) := by
            change (‖y‖⁻¹ • v) ⬝ᵥ (spectralMatrixBBar G hV *ᵥ (‖y‖⁻¹ • v)) =
              (v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v)) / (v ⬝ᵥ v)
            rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hvv]
            have hne : ‖y‖ ≠ 0 := hny_pos.ne'
            field_simp
          rw [hfz] at hmin
          have hvv_pos : 0 < v ⬝ᵥ v := hvv ▸ sq_pos_of_pos hny_pos
          have hlb : f w * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v) :=
            (le_div_iff₀ hvv_pos).mp hmin
          have hr_mul : r * (Fintype.card V : ℝ) = C / f w := by
            dsimp only [r]
            have hne1 : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
            have hne2 : f w ≠ 0 := hfw_pos.ne'
            field_simp
          have hcs := dotProduct_onesVec_adjMatrix_sq_le G v
          have hCfw : 0 ≤ C / f w := div_nonneg hC_nonneg hfw_pos.le
          have hstep : C * (v ⬝ᵥ v) ≤ (C / f w) * (v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v)) := by
            calc C * (v ⬝ᵥ v)
                = (C / f w) * (f w * (v ⬝ᵥ v)) := by
                  have hne : f w ≠ 0 := hfw_pos.ne'
                  field_simp
              _ ≤ (C / f w) * (v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v)) :=
                  mul_le_mul_of_nonneg_left hlb hCfw
          rw [hr_mul]
          exact hcs.trans hstep

/-- Subspace quadratic-form upper bound characterization: under `Cond1Bar` for `λ₂ I - A_G`, on
any subspace `U ≤ 1⊥` there exists `r : ℝ` bounding `(1ᵀ A_G v)² ≤ r |V| (vᵀ (λ₂ I - A_G) v)` if
and only if `1ᵀ A_G v = 0` for every `v ∈ U` satisfying `vᵀ (λ₂ I - A_G) v = 0`. -/
theorem exists_bound_mul_sub_dotProduct_adjMatrix_ge_sq_dotProduct_onesVec
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV))
    (U : Submodule ℝ (V → ℝ)) (hU : U ≤ onesOrthSubmodule V) :
    (∃ r : ℝ, ∀ v ∈ U,
      (onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) ^ 2 ≤
        r * (Fintype.card V : ℝ) * (v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v))) ↔
      ∀ v ∈ U, v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v) = 0 →
        onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 0 := by
  constructor
  · rintro ⟨r, hr⟩ v hv hv0
    have hle := hr v hv
    rw [hv0, mul_zero] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  · exact exists_bound_aux G hV h1 (Module.finrank ℝ U) U rfl hU

/-- Specialization of the subspace quadratic-form bound to `onesOrthSubmodule V` under `Cond1Bar`
and `Cond5Bar`. -/
theorem exists_bound_of_cond5Bar
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV)) (h5 : Cond5Bar G hV) :
    ∃ r : ℝ, ∀ v ∈ onesOrthSubmodule V,
      (onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) ^ 2 ≤
        r * (Fintype.card V : ℝ) * (v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v)) :=
  (exists_bound_mul_sub_dotProduct_adjMatrix_ge_sq_dotProduct_onesVec G hV h1
    (onesOrthSubmodule V) le_rfl).mpr ((cond5Bar_def G hV).mp h5)

end SubspaceBound

/-! ### Section 2: Reduction of `Cond4Bar` and Spherical Representability -/

section Cond4BarReduction

private lemma quadForm_pencil_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (r α : ℝ) {v : V → ℝ} (hv : v ∈ onesOrthSubmodule V) :
    (α • onesVec V + v) ⬝ᵥ ((r • allOnesMatrix V + spectralMatrixBBar G hV) *ᵥ
        (α • onesVec V + v)) =
      (r * (Fintype.card V : ℝ) ^ 2 + secondEigenvalue G hV * (Fintype.card V : ℝ) -
          onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ onesVec V)) * α ^ 2 -
        2 * α * (onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) +
        v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v) := by
  have h11 : onesVec V ⬝ᵥ onesVec V = (Fintype.card V : ℝ) := by
    simp [dotProduct, onesVec_apply]
  have h1v : onesVec V ⬝ᵥ v = 0 := onesVec_dotProduct_of_mem_onesOrthSubmodule hv
  have hv1 : v ⬝ᵥ onesVec V = 0 := dotProduct_onesVec_of_mem_onesOrthSubmodule hv
  have hJ1 : allOnesMatrix V *ᵥ onesVec V = (Fintype.card V : ℝ) • onesVec V := by
    rw [allOnesMatrix_mulVec]
    simp [onesVec_apply]
  have hJv : allOnesMatrix V *ᵥ v = 0 := allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hv
  have hB1_dot : onesVec V ⬝ᵥ (spectralMatrixBBar G hV *ᵥ onesVec V) =
      secondEigenvalue G hV * (Fintype.card V : ℝ) -
        onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ onesVec V) := by
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h11]
  have hBv_dot : onesVec V ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v) =
      -(onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) := by
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h1v, mul_zero, zero_sub]
  have hvB1_dot : v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ onesVec V) =
      -(onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) := by
    rw [dotProduct_mulVec_comm_of_symm (spectralMatrixBBar_transpose G hV), hBv_dot]
  simp only [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, hJ1, hJv, add_zero,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_zero,
    h11, hv1, hB1_dot, hBv_dot, hvB1_dot, smul_eq_mul]
  ring

/-- Unconditional matrix equivalence: `Cond4Bar` for `λ₂ I - A_G` holds if and only if both
`Cond1Bar` and `Cond5Bar` hold. -/
theorem cond4Bar_spectralMatrixBBar_iff_cond1Bar_cond5Bar
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    Cond4Bar (spectralMatrixBBar G hV) ↔
      Cond1Bar (spectralMatrixBBar G hV) ∧ Cond5Bar G hV := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro h4
    rcases (cond4Bar_def _).mp h4 with ⟨r₀, hr₀⟩
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hr₀ r₀ le_rfl)).2
    have h1 : Cond1Bar (spectralMatrixBBar G hV) := by
      rw [cond1Bar_def]
      intro w hw
      have hnonneg : 0 ≤ w ⬝ᵥ ((r₀ • allOnesMatrix V + spectralMatrixBBar G hV) *ᵥ w) := by
        simpa only [star_trivial] using hpsd w
      rw [add_mulVec, smul_mulVec, allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw,
        smul_zero, zero_add] at hnonneg
      exact hnonneg
    refine ⟨h1, (cond5Bar_def G hV).mpr fun w hw hw0 ↦ ?_⟩
    let A : ℝ := r₀ * (Fintype.card V : ℝ) ^ 2 + secondEigenvalue G hV * (Fintype.card V : ℝ) -
      onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ onesVec V)
    let B : ℝ := onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ w)
    have hA_quad : ∀ α : ℝ, 0 ≤ A * α ^ 2 - 2 * α * B := fun α ↦ by
      have hnonneg : 0 ≤ (α • onesVec V + w) ⬝ᵥ
          ((r₀ • allOnesMatrix V + spectralMatrixBBar G hV) *ᵥ (α • onesVec V + w)) := by
        simpa only [star_trivial] using hpsd (α • onesVec V + w)
      rw [quadForm_pencil_decomp G hV r₀ α hw, hw0, add_zero] at hnonneg
      exact hnonneg
    let α : ℝ := B / (|A| + 1)
    have hα := hA_quad α
    have hden : 0 < |A| + 1 := by positivity
    have hleA : A ≤ |A| := le_abs_self A
    have hbound : A * α ^ 2 - 2 * α * B ≤ -(B ^ 2 * (|A| + 2)) / (|A| + 1) ^ 2 := by
      have h1' : A * α ^ 2 ≤ |A| * α ^ 2 := mul_le_mul_of_nonneg_right hleA (sq_nonneg α)
      have h2' : |A| * α ^ 2 - 2 * α * B = -(B ^ 2 * (|A| + 2)) / (|A| + 1) ^ 2 := by
        dsimp only [α]
        field_simp
        ring
      linarith
    have hdiv_nonneg : 0 ≤ -(B ^ 2 * (|A| + 2)) / (|A| + 1) ^ 2 := hα.trans hbound
    have hnum_nonneg : 0 ≤ -(B ^ 2 * (|A| + 2)) := by
      have hsq : 0 < (|A| + 1) ^ 2 := sq_pos_of_pos hden
      exact (div_nonneg_iff.mp hdiv_nonneg).resolve_right (fun h ↦ by linarith) |>.1
    have hB2 : B ^ 2 = 0 := by nlinarith [abs_nonneg A]
    exact sq_eq_zero_iff.mp hB2
  · rintro ⟨h1, h5⟩
    obtain ⟨r₁, hr₁⟩ := exists_bound_of_cond5Bar G hV h1 h5
    let c₀ : ℝ := secondEigenvalue G hV * (Fintype.card V : ℝ) -
      onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ onesVec V)
    let r₀ : ℝ := (max r₁ 1 * (Fintype.card V : ℝ) + |c₀|) / (Fintype.card V : ℝ) ^ 2
    refine (cond4Bar_def _).mpr ⟨r₀, fun r hr ↦ ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, transpose_add, transpose_smul,
        allOnesMatrix_transpose, spectralMatrixBBar_transpose]
    · simp only [star_trivial]
      let α : ℝ := (∑ i : V, u i) / (Fintype.card V : ℝ)
      let v : V → ℝ := onesOrthProjMatrix V *ᵥ u
      have hv_mem : v ∈ onesOrthSubmodule V := onesOrthProjMatrix_mulVec_mem_onesOrthSubmodule u
      have hu_eq : u = α • onesVec V + v := by
        ext i
        simp only [α, v, onesOrthProjMatrix_def, sub_mulVec, one_mulVec, smul_mulVec,
          allOnesMatrix_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, onesVec_apply,
          smul_eq_mul, mul_one]
        ring
      rw [hu_eq, quadForm_pencil_decomp G hV r α hv_mem]
      let A : ℝ := r * (Fintype.card V : ℝ) ^ 2 + c₀
      let B : ℝ := onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)
      let C : ℝ := v ⬝ᵥ (spectralMatrixBBar G hV *ᵥ v)
      have hA_eq : r * (Fintype.card V : ℝ) ^ 2 + secondEigenvalue G hV * (Fintype.card V : ℝ) -
          onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ onesVec V) = A := by
        dsimp only [A, c₀]; ring
      rw [hA_eq]
      change 0 ≤ A * α ^ 2 - 2 * α * B + C
      have hcard_sq_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hcard_pos
      have hr_mul : max r₁ 1 * (Fintype.card V : ℝ) + |c₀| ≤ r * (Fintype.card V : ℝ) ^ 2 :=
        (div_le_iff₀ hcard_sq_pos).mp hr
      have hA_ge : max r₁ 1 * (Fintype.card V : ℝ) ≤ A := by
        dsimp only [A]
        linarith [neg_abs_le c₀]
      have hA_pos : 0 < A := by
        have h1_le : (1 : ℝ) * (Fintype.card V : ℝ) ≤ max r₁ 1 * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right r₁ 1) hcard_pos.le
        linarith
      have hA_ge_r₁ : r₁ * (Fintype.card V : ℝ) ≤ A :=
        (mul_le_mul_of_nonneg_right (le_max_left r₁ 1) hcard_pos.le).trans hA_ge
      have hC_nonneg : 0 ≤ C := (cond1Bar_def _).mp h1 v hv_mem
      have hB2_le : B ^ 2 ≤ A * C :=
        (hr₁ v hv_mem).trans (mul_le_mul_of_nonneg_right hA_ge_r₁ hC_nonneg)
      have hprod : 0 ≤ A * (A * α ^ 2 - 2 * α * B + C) := by
        have hsq : A * (A * α ^ 2 - 2 * α * B + C) = (A * α - B) ^ 2 + (A * C - B ^ 2) := by ring
        rw [hsq]
        nlinarith [sq_nonneg (A * α - B)]
      nlinarith

/-- Characterization of spherical representability via positivity of the second eigenvalue,
`Cond1Bar`, and `Cond5Bar` on `λ₂ I - A_G`. -/
theorem isSphericallyRepresentable_iff_cond1Bar_cond5Bar
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hcard : Fintype.card V = d + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSphericallyRepresentable G d ↔
      0 < secondEigenvalue G (by omega) ∧ Cond1Bar (spectralMatrixBBar G (by omega)) ∧
        Cond5Bar G (by omega) := by
  rw [isSphericallyRepresentable_iff_cond1Bar_cond4Bar hcard G,
    cond4Bar_spectralMatrixBBar_iff_cond1Bar_cond5Bar G (by omega)]
  tauto

end Cond4BarReduction

/-! ### Section 3: Nullspace Equivalence and Counterexample without `0 < λ₂` -/

section NullspaceEquiv

/-- Under `Cond1Bar` for `λ₂ I - A_G`, `Cond5Bar` holds if and only if every vector in `1⊥` on
which the quadratic form of `λ₂ I - A_G` vanishes lies in the nullspace of `λ₂ I - A_G`. -/
theorem cond5Bar_iff_mulVec_eq_zero_of_cond1Bar
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV)) :
    Cond5Bar G hV ↔
      ∀ w ∈ onesOrthSubmodule V, w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0 →
        spectralMatrixBBar G hV *ᵥ w = 0 := by
  rw [cond5Bar_def]
  constructor
  · intro h5 w hw hw0
    let z : V → ℝ := spectralMatrixBBar G hV *ᵥ w
    have hz_sum : onesVec V ⬝ᵥ z = 0 := by
      dsimp only [z]
      rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, onesVec_dotProduct_of_mem_onesOrthSubmodule hw,
        h5 w hw hw0, mul_zero, sub_zero]
    have hz_mem : z ∈ onesOrthSubmodule V := by
      rw [mem_onesOrthSubmodule_iff]
      simpa only [dotProduct, onesVec_apply, one_mul] using hz_sum
    have hzz : z ⬝ᵥ z = 0 :=
      dotProduct_mulVec_eq_zero_of_cond1Bar (spectralMatrixBBar_transpose G hV) h1 hw hz_mem hw0
    have hzero : ∀ i ∈ (Finset.univ : Finset V), z i * z i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (z i)).mp hzz
    ext i
    exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))
  · intro hker w hw hw0
    have hz := hker w hw hw0
    have hdot : onesVec V ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0 := by rw [hz, dotProduct_zero]
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, onesVec_dotProduct_of_mem_onesOrthSubmodule hw,
      mul_zero, zero_sub, neg_eq_zero] at hdot
    exact hdot

/-- Characterization of spherical representability via positivity of the second eigenvalue,
`Cond1Bar`, and the nullspace condition on `1⊥` for `λ₂ I - A_G`. -/
theorem isSphericallyRepresentable_iff_cond1Bar_ker
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hcard : Fintype.card V = d + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSphericallyRepresentable G d ↔
      0 < secondEigenvalue G (by omega) ∧ Cond1Bar (spectralMatrixBBar G (by omega)) ∧
        ∀ w ∈ onesOrthSubmodule V,
          w ⬝ᵥ (spectralMatrixBBar G (by omega) *ᵥ w) = 0 →
            spectralMatrixBBar G (by omega) *ᵥ w = 0 := by
  rw [isSphericallyRepresentable_iff_cond1Bar_cond5Bar hcard G]
  exact and_congr_right fun _ ↦ and_congr_right fun h1 ↦
    cond5Bar_iff_mulVec_eq_zero_of_cond1Bar G (by omega) h1

/-- Counterexample showing that the positivity hypothesis `0 < secondEigenvalue G` cannot be
omitted from the `Cond1Bar`/`Cond5Bar` and nullspace characterizations of spherical
representability: on `K_4` (`V = Fin 4`, `d = 2`), `λ₂(K_4) = -1` and `λ₂ I - A_{K_4}` vanishes on
all of `1⊥`, so `Cond1Bar`, `Cond5Bar`, and the nullspace condition all hold, yet `K_4` is
complete multipartite and not spherically representable. -/
theorem exists_cond1Bar_cond5Bar_ker_not_isSphericallyRepresentable :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (d : ℕ) (hcard : Fintype.card V = d + 2)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Cond1Bar (spectralMatrixBBar G (by omega)) ∧ Cond5Bar G (by omega) ∧
        (∀ w ∈ onesOrthSubmodule V,
          w ⬝ᵥ (spectralMatrixBBar G (by omega) *ᵥ w) = 0 →
            spectralMatrixBBar G (by omega) *ᵥ w = 0) ∧
        ¬ IsSphericallyRepresentable G d := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hcard : Fintype.card (Fin 4) = 2 + 2 := by simp
  have hV : 2 ≤ Fintype.card (Fin 4) := by omega
  have hadj : G.adjMatrix ℝ = allOnesMatrix (Fin 4) - (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [G]
    · simp [G, hij]
  have hreg : G.IsRegularOfDegree 3 := by
    intro v
    simp [G, SimpleGraph.degree, SimpleGraph.neighborFinset_top, Finset.card_compl]
  have hJU : allOnesMatrix (Fin 4) * onesOrthIsoMatrix (Fin 4) = 0 := by
    ext i j
    have hcol : onesOrthIsoMatrix (Fin 4) *ᵥ Pi.single j (1 : ℝ) ∈ onesOrthSubmodule (Fin 4) :=
      onesOrthIsoMatrix_mulVec_mem (Pi.single j (1 : ℝ))
    have hmul := allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hcol
    rw [Matrix.mulVec_mulVec] at hmul
    have hij := congrFun hmul i
    simpa [Matrix.mulVec_single, Matrix.col_apply] using hij
  have hred : projectedAdjReduced G =
      -(1 : Matrix (Fin (Fintype.card (Fin 4) - 1)) (Fin (Fintype.card (Fin 4) - 1)) ℝ) := by
    rw [projectedAdjReduced_def, hadj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, hJU, Matrix.mul_zero, zero_sub, onesOrthIsoMatrix_transpose_mul_self]
  have hlam2 : secondEigenvalue G hV = -1 := by
    have hidx := projectedAdjReduced_eigenvalues₀_eq_of_isRegular hreg ⟨0, by simp⟩
    have hlam2_eq : secondEigenvalue G hV =
        (isHermitian_projectedAdjReduced G).eigenvalues₀
          (Fin.cast (Fintype.card_fin _).symm ⟨0, by simp⟩) := by
      rw [secondEigenvalue_def]
      exact hidx.symm
    rw [hlam2_eq]
    let hB := isHermitian_projectedAdjReduced G
    let idx : Fin (Fintype.card (Fin (Fintype.card (Fin 4) - 1))) :=
      Fin.cast (Fintype.card_fin _).symm ⟨0, by simp⟩
    set μ : ℝ := hB.eigenvalues₀ idx
    have hmem : μ ∈ (projectedAdjReduced G).charpoly.roots := by
      rw [hB.roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr ⟨idx, Multiset.mem_coe.mpr (List.mem_finRange _), rfl⟩
    have hdiag : projectedAdjReduced G =
        Matrix.diagonal (fun _ : Fin (Fintype.card (Fin 4) - 1) ↦ (-1 : ℝ)) := by
      rw [hred]
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hdiag, Matrix.charpoly_diagonal] at hmem
    have hne : (∏ _ : Fin (Fintype.card (Fin 4) - 1),
        (Polynomial.X - Polynomial.C (-1 : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_prod] at hmem
    obtain ⟨_, _, hroot⟩ := Finset.prod_eq_zero_iff.mp hmem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
    exact hroot
  have hBBar_zero : ∀ w ∈ onesOrthSubmodule (Fin 4), spectralMatrixBBar G hV *ᵥ w = 0 := by
    intro w hw
    rw [spectralMatrixBBar_def, hlam2, hadj, sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec,
      one_mulVec, allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw, zero_sub, neg_one_smul,
      sub_neg_eq_add, neg_add_cancel]
  have h1 : Cond1Bar (spectralMatrixBBar G hV) := by
    rw [cond1Bar_def]
    intro w hw
    rw [hBBar_zero w hw, dotProduct_zero]
  have hker : ∀ w ∈ onesOrthSubmodule (Fin 4),
      w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0 → spectralMatrixBBar G hV *ᵥ w = 0 :=
    fun w hw _ ↦ hBBar_zero w hw
  have h5 : Cond5Bar G hV := (cond5Bar_iff_mulVec_eq_zero_of_cond1Bar G hV h1).mpr hker
  have hnot_sph : ¬ IsSphericallyRepresentable G 2 := by
    intro hsph
    obtain ⟨k, hk⟩ := (exists_isSphericallyRepresentableWithRatio_iff G 2).mpr hsph
    exact (einhorn_schoenberg hcard G).1 IsCompleteMultipartite.top k hk.isRepresentableWithRatio
  exact ⟨Fin 4, inferInstance, inferInstance, 2, hcard, G, inferInstance, h1, h5, hker, hnot_sph⟩

end NullspaceEquiv

end

end Papers.arxiv_2211_12582
