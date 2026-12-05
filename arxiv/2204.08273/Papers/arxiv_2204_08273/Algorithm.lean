module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Jian, Zhang Bangzhong, Li Jinlin,
   "Iterative Complexity and Its Applications of Linearized Generalized Alternating Direction
   Method of Multipliers with Multi-block Case", arXiv:2204.08273 (v1),
   https://arxiv.org/abs/2204.08273v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08273.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linearized Generalized ADMM (Multi-Block): Algorithm 1 and Step Well-Posedness

Defines Algorithm 1 (`L-GADMM`) subproblem objectives, trajectory predicate `IsLGADMMTraj` from an
arbitrary starting point `(x₀, y₀)` (`arXiv:2204.08273v1`), auxiliary sequence `yBar` / `wBar`,
and establishes existence and uniqueness of each step and full trajectory.

## Main declarations

* `subprobObjPar`, `subprobObjLast`, `IsLGADMMTraj`, `IsLGADMMTraj.mem_X_succ`.
* `yBar`, `wBar`, `wSeq`, `IsLGADMMTraj.wBar_mem_viConstraintSet`,
  `IsLGADMMTraj.wSeq_mem_viConstraintSet`.
* `existsUnique_lgadmmStep`, `existsUnique_lgadmmTraj`.

## Source correspondence

`LGADMM-template.tex`:
- Section 1, eq. (6) and Section 3, Algorithm 1: `subprobObjPar`, `subprobObjLast`,
  `IsLGADMMTraj`, `existsUnique_lgadmmStep`, `existsUnique_lgadmmTraj`.
- Section 3, eq. (13): `yBar`, `wBar`.

## Formalization Notes

Algorithm 1 in `arXiv:2204.08273v1` imposes `P_m + (ρ / γ) A_mᵀ A_m ≻ 0`, which is strictly
weaker than `P_m + ρ A_mᵀ A_m ≻ 0` when `γ < 1` and allows the `x_m`-subproblem to be unbounded
below (`counterexample_alg1_unbounded_subprob` in `Errata.lean`). Accordingly,
`existsUnique_lgadmmStep` and `existsUnique_lgadmmTraj` assume `(P_m + ρ A_mᵀ A_m).PosDef` (for
arbitrary initial `(x₀, y₀)`, with feasibility holding at every `k ≥ 1`).
-/

noncomputable section

open Matrix Set Topology

namespace Papers.arxiv_2204_08273

public section

section Algorithm

variable {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}

/-- Objective of the parallel `x_j`-subproblem (`j < r`). -/
def subprobObjPar [∀ i, Fintype (J i)] [Fintype L]
    (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ)
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (ρ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    (xk : UVar r J) (yk : L → ℝ) (j : Fin r) (xj : J j.castSucc → ℝ) : ℝ :=
  let _ : DecidableEq (Fin (r + 1)) := Classical.decEq _
  let tail : L → ℝ :=
    A j.castSucc *ᵥ xj +
      (∑ i ∈ Finset.univ.erase j.castSucc, A i *ᵥ xk i) - b - ρ⁻¹ • yk
  ϑ j.castSucc xj + (ρ / 2) * (tail ⬝ᵥ tail) +
    (1 / 2 : ℝ) * quadForm (P j.castSucc) (xj - xk j.castSucc)

theorem subprobObjPar_def [∀ i, Fintype (J i)] [Fintype L] [DecidableEq (Fin (r + 1))]
    (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ)
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (ρ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    (xk : UVar r J) (yk : L → ℝ) (j : Fin r) (xj : J j.castSucc → ℝ) :
    subprobObjPar ϑ A b ρ P xk yk j xj =
      ϑ j.castSucc xj +
        (ρ / 2) *
          ((A j.castSucc *ᵥ xj + (∑ i ∈ Finset.univ.erase j.castSucc, A i *ᵥ xk i) -
              b - ρ⁻¹ • yk) ⬝ᵥ
            (A j.castSucc *ᵥ xj + (∑ i ∈ Finset.univ.erase j.castSucc, A i *ᵥ xk i) -
              b - ρ⁻¹ • yk)) +
        (1 / 2 : ℝ) * quadForm (P j.castSucc) (xj - xk j.castSucc) := by
  rw [subprobObjPar]
  have her :
      (@Finset.univ (Fin (r + 1)) _).erase j.castSucc =
        (@Finset.erase (Fin (r + 1)) (Classical.decEq _) Finset.univ j.castSucc) :=
    congr_arg₂ (fun d s ↦ @Finset.erase (Fin (r + 1)) d s j.castSucc)
      (Subsingleton.elim _ _) rfl
  rw [← her]

/-- Objective of the sequential last-block `x_m`-subproblem (`i = Fin.last r`). -/
def subprobObjLast [∀ i, Fintype (J i)] [Fintype L]
    (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ)
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (ρ γ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    (xk_m : J (Fin.last r) → ℝ) (xnext_par : (j : Fin r) → (J j.castSucc → ℝ))
    (yk : L → ℝ) (xm : J (Fin.last r) → ℝ) : ℝ :=
  let tail : L → ℝ :=
    γ • (∑ j : Fin r, A j.castSucc *ᵥ xnext_par j) +
      (1 - γ) • (b - A (Fin.last r) *ᵥ xk_m) + A (Fin.last r) *ᵥ xm - b - ρ⁻¹ • yk
  ϑ (Fin.last r) xm + (ρ / 2) * (tail ⬝ᵥ tail) +
    (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (xm - xk_m)

theorem subprobObjLast_def [∀ i, Fintype (J i)] [Fintype L]
    (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ)
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (ρ γ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    (xk_m : J (Fin.last r) → ℝ) (xnext_par : (j : Fin r) → (J j.castSucc → ℝ))
    (yk : L → ℝ) (xm : J (Fin.last r) → ℝ) :
    subprobObjLast ϑ A b ρ γ P xk_m xnext_par yk xm =
      ϑ (Fin.last r) xm +
        (ρ / 2) *
          ((γ • (∑ j : Fin r, A j.castSucc *ᵥ xnext_par j) +
              (1 - γ) • (b - A (Fin.last r) *ᵥ xk_m) + A (Fin.last r) *ᵥ xm -
              b - ρ⁻¹ • yk) ⬝ᵥ
            (γ • (∑ j : Fin r, A j.castSucc *ᵥ xnext_par j) +
              (1 - γ) • (b - A (Fin.last r) *ᵥ xk_m) + A (Fin.last r) *ᵥ xm -
              b - ρ⁻¹ • yk)) +
        (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (xm - xk_m) := by
  rw [subprobObjLast]

/-- Trajectory predicate for multi-block L-GADMM from an arbitrary starting point `(x 0, y 0)`:
at every step `k`, each `x (k + 1) j.castSucc` minimizes the `j`-th linearized subproblem on
`X j.castSucc`, `x (k + 1) (Fin.last r)` minimizes the last-block subproblem on `X (Fin.last r)`,
and `y (k + 1)` executes the dual update. -/
def IsLGADMMTraj [∀ i, Fintype (J i)] [Fintype L]
    (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ)
    (X : (i : Fin (r + 1)) → Set (J i → ℝ))
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
    (ρ γ : ℝ) (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) : Prop :=
  ∀ k : ℕ,
    (∀ i, x (k + 1) i ∈ X i) ∧
      (∀ j : Fin r, IsMinOn (subprobObjPar ϑ A b ρ P (x k) (y k) j)
        (X j.castSucc) (x (k + 1) j.castSucc)) ∧
      IsMinOn (subprobObjLast ϑ A b ρ γ P (x k (Fin.last r))
        (fun j ↦ x (k + 1) j.castSucc) (y k)) (X (Fin.last r)) (x (k + 1) (Fin.last r)) ∧
      y (k + 1) = y k - ρ • (γ • (∑ j : Fin r, A j.castSucc *ᵥ x (k + 1) j.castSucc) +
        (1 - γ) • (b - A (Fin.last r) *ᵥ x k (Fin.last r)) +
        A (Fin.last r) *ᵥ x (k + 1) (Fin.last r) - b)

theorem isLGADMMTraj_iff [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)} :
    IsLGADMMTraj ϑ X A b ρ γ P x y ↔
      ∀ k : ℕ,
        (∀ i, x (k + 1) i ∈ X i) ∧
          (∀ j : Fin r, IsMinOn (subprobObjPar ϑ A b ρ P (x k) (y k) j)
            (X j.castSucc) (x (k + 1) j.castSucc)) ∧
          IsMinOn (subprobObjLast ϑ A b ρ γ P (x k (Fin.last r))
            (fun j ↦ x (k + 1) j.castSucc) (y k)) (X (Fin.last r)) (x (k + 1) (Fin.last r)) ∧
          y (k + 1) = y k - ρ • (γ • (∑ j : Fin r, A j.castSucc *ᵥ x (k + 1) j.castSucc) +
            (1 - γ) • (b - A (Fin.last r) *ᵥ x k (Fin.last r)) +
            A (Fin.last r) *ᵥ x (k + 1) (Fin.last r) - b) := by
  rw [IsLGADMMTraj]

/-- Every generated primal iterate `x (k + 1)` along an L-GADMM trajectory lies in `X`. -/
theorem IsLGADMMTraj.mem_X_succ [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) (k : ℕ) (i : Fin (r + 1)) : x (k + 1) i ∈ X i :=
  (isLGADMMTraj_iff.mp ht k).1 i

/-- Auxiliary dual sequence `yBar k = y^k - ρ (∑_{i < r} Aᵢ xᵢ^{k+1} + A_m x_m^k - b)`. -/
def yBar [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (ρ : ℝ)
    (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) : L → ℝ :=
  y k - ρ • ((∑ j : Fin r, A j.castSucc *ᵥ x (k + 1) j.castSucc) +
    A (Fin.last r) *ᵥ x k (Fin.last r) - b)

theorem yBar_def [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
    (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) :
    yBar A b ρ x y k =
      y k - ρ • ((∑ j : Fin r, A j.castSucc *ᵥ x (k + 1) j.castSucc) +
        A (Fin.last r) *ᵥ x k (Fin.last r) - b) := by
  rw [yBar]

/-- Auxiliary primal-dual sequence `wBar k = (x^{k+1}, yBar k)`. -/
def wBar [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (ρ : ℝ)
    (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) : WVar r J L :=
  (x (k + 1), yBar A b ρ x y k)

theorem wBar_def [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
    (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) :
    wBar A b ρ x y k = (x (k + 1), yBar A b ρ x y k) := by
  rw [wBar]

@[simp]
theorem wBar_fst [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
    (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) :
    (wBar A b ρ x y k).1 = x (k + 1) := by
  rw [wBar_def]

@[simp]
theorem wBar_snd [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
    (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) :
    (wBar A b ρ x y k).2 = yBar A b ρ x y k := by
  rw [wBar_def]

/-- Every auxiliary primal-dual iterate `wBar A b ρ x y k` lies in `viConstraintSet X`. -/
theorem IsLGADMMTraj.wBar_mem_viConstraintSet [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) (k : ℕ) :
    wBar A b ρ x y k ∈ viConstraintSet X := by
  rw [mem_viConstraintSet_iff, wBar_fst]
  exact ht.mem_X_succ k

/-- Combined primal-dual iterate sequence `wSeq k = (x k, y k)`. -/
def wSeq (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) : WVar r J L :=
  (x k, y k)

@[simp]
theorem wSeq_fst (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) :
    (wSeq x y k).1 = x k := by
  rw [wSeq]

@[simp]
theorem wSeq_snd (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) :
    (wSeq x y k).2 = y k := by
  rw [wSeq]

/-- For `1 ≤ k`, every trajectory iterate `wSeq x y k` lies in `viConstraintSet X`. -/
theorem IsLGADMMTraj.wSeq_mem_viConstraintSet [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) {k : ℕ} (hk : 1 ≤ k) :
    wSeq x y k ∈ viConstraintSet X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [mem_viConstraintSet_iff, wSeq_fst]
  exact ht.mem_X_succ m

/-! #### Existence and uniqueness of each Algorithm 1 subproblem step -/

private lemma posDef_coercive {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ι → ℝ, c * ‖v‖ ^ 2 ≤ quadForm M v := by
  classical
  by_cases hne : Nonempty ι
  · let S : Set (ι → ℝ) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hne
      refine ⟨Pi.single i₀ 1, ?_⟩
      simp [S, Pi.norm_single]
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hcont : Continuous (quadForm M) := by
      have heq : quadForm M = fun v : ι → ℝ ↦ ∑ i, v i * (M *ᵥ v) i :=
        funext fun v ↦ quadForm_def M v
      rw [heq]
      refine continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul ?_
      exact (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0; simp [S, h0] at hv₀S
    have hc : 0 < quadForm M v₀ := quadForm_pos_of_posDef hM hv₀_ne
    refine ⟨quadForm M v₀, hc, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hs : ‖v‖⁻¹ • v ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hn.ne']
      have hmin : quadForm M v₀ ≤ quadForm M (‖v‖⁻¹ • v) := hv₀_min hs
      rw [quadForm_smul, inv_pow] at hmin
      calc quadForm M v₀ * ‖v‖ ^ 2
        _ ≤ (‖v‖ ^ 2)⁻¹ * quadForm M v * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
        _ = quadForm M v := by
            rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hn.ne'), one_mul]
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ (hne ⟨i⟩).elim
    simp [hv]

private lemma existsUnique_isMinOn_convex_quad {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S : Set (ι → ℝ)} (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (c : ι → ℝ) (z₀ : ι → ℝ) :
    ∃! z, z ∈ S ∧ IsMinOn (fun z ↦ f z + c ⬝ᵥ z + (1 / 2 : ℝ) * quadForm M (z - z₀)) S z := by
  let g : (ι → ℝ) → ℝ := fun z ↦ f z + c ⬝ᵥ z + (1 / 2 : ℝ) * quadForm M (z - z₀)
  obtain ⟨x₀, hx₀S⟩ := hS_ne
  obtain ⟨α, hα, hcoerc⟩ := posDef_coercive hM
  have hf_cont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hf_lin : ∃ a₀ : ℝ, ∃ b₀ : ℝ, ∀ z : ι → ℝ, a₀ - b₀ * ‖z‖ ≤ f z := by
    let B : Set (ι → ℝ) := Metric.closedBall 0 1
    have hB_comp : IsCompact B := isCompact_closedBall 0 1
    have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨u₁, _, hu₁⟩ := hB_comp.exists_isMaxOn hB_ne hf_cont.continuousOn
    let b₀ : ℝ := |f u₁ - f 0| + 1
    refine ⟨f 0 - b₀, b₀, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ ≤ 1
    · have hnegB : -z ∈ B := by simpa [B, dist_zero_right, norm_neg] using hz
      have hconv0 : f 0 ≤ (1 / 2 : ℝ) * f z + (1 / 2 : ℝ) * f (-z) := by
        have h0 : (0 : ι → ℝ) = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) := by
          ext i; simp
        have := hf.2 (Set.mem_univ z) (Set.mem_univ (-z))
          (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        rw [← h0] at this
        simpa [smul_eq_mul] using this
      have hle : f (-z) ≤ f u₁ := hu₁ hnegB
      have h1 : f 0 - f z ≤ f u₁ - f 0 := by linarith
      have h2 : f 0 - f z ≤ b₀ := h1.trans ((le_abs_self _).trans (by dsimp only [b₀]; linarith))
      nlinarith [norm_nonneg z, show (0 : ℝ) ≤ b₀ by dsimp only [b₀]; positivity]
    · push Not at hz
      have hzn : 0 < ‖z‖ := zero_lt_one.trans hz
      let t : ℝ := ‖z‖⁻¹
      have ht0 : 0 ≤ t := inv_nonneg.mpr hzn.le
      have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hz.le
      have htz : t • z ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0]
        dsimp only [t]
        rw [inv_mul_cancel₀ hzn.ne']
      have hconv : f (t • z) ≤ (1 - t) * f 0 + t * f z := by
        have := hf.2 (Set.mem_univ 0) (Set.mem_univ z)
          (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
        simpa [smul_eq_mul] using this
      have hneg_conv : f 0 ≤ (1 / 2 : ℝ) * f (t • z) + (1 / 2 : ℝ) * f (-(t • z)) := by
        have h0 : (0 : ι → ℝ) = (1 / 2 : ℝ) • (t • z) + (1 / 2 : ℝ) • (-(t • z)) := by
          ext i; simp
        have := hf.2 (Set.mem_univ (t • z)) (Set.mem_univ (-(t • z)))
          (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        rw [← h0] at this
        simpa [smul_eq_mul] using this
      have hntB : -(t • z) ∈ B := by simpa [B, dist_zero_right, norm_neg] using htz
      have hle1 : f (-(t • z)) ≤ f u₁ := hu₁ hntB
      have hle2 : f 0 - f (t • z) ≤ f u₁ - f 0 := by linarith
      have hdiff : t * (f 0 - f z) ≤ f 0 - f (t • z) := by linarith
      have hmul := (mul_le_mul_iff_of_pos_left hzn).mpr (hdiff.trans (hle2.trans (le_abs_self _)))
      dsimp only [t] at hmul
      rw [← mul_assoc, mul_inv_cancel₀ hzn.ne', one_mul] at hmul
      have hb0_pos : 0 ≤ b₀ := by dsimp only [b₀]; positivity
      nlinarith [norm_nonneg z]
  obtain ⟨a₀, b₀, hf_lb⟩ := hf_lin
  have hg_cont : Continuous g := by
    refine (hf_cont.add (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_apply i))).add ?_
    refine continuous_const.mul ?_
    have heq : (fun z : ι → ℝ ↦ quadForm M (z - z₀)) =
        fun z ↦ ∑ i, (z - z₀) i * (M *ᵥ (z - z₀)) i :=
      funext fun z ↦ quadForm_def M (z - z₀)
    rw [heq]
    refine continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (continuous_id.sub continuous_const)).mul ?_
    exact (continuous_apply i).comp
      (Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const))
  have hc_bound : ∀ z : ι → ℝ, -((Fintype.card ι : ℝ) * ‖c‖) * ‖z‖ ≤ c ⬝ᵥ z := fun z ↦ by
    have hsum : |c ⬝ᵥ z| ≤ ∑ _i : ι, ‖c‖ * ‖z‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm c i) (norm_le_pi_norm z i) (abs_nonneg _) (norm_nonneg c)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    linarith [neg_abs_le (c ⬝ᵥ z)]
  obtain ⟨R₀, _, hR₀⟩ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ z : ι → ℝ, R₀ ≤ ‖z‖ → g x₀ + 1 ≤ g z := by
    let B₁ : ℝ := b₀ + (Fintype.card ι : ℝ) * ‖c‖ + α * ‖z₀‖
    let C₁ : ℝ := a₀ + (1 / 2 : ℝ) * α * ‖z₀‖ ^ 2
    let R₀ : ℝ := max 1 ((2 * (|B₁| + |C₁| + |g x₀| + 2)) / α)
    refine ⟨R₀, le_trans zero_le_one (le_max_left _ _), fun z hz ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hR2 : 2 * (|B₁| + |C₁| + |g x₀| + 2) / α ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hzn : (1 / 2 : ℝ) * α * ‖z‖ ^ 2 ≥ (|B₁| + |C₁| + |g x₀| + 2) * ‖z‖ := by
      have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp hR2) (le_trans zero_le_one h1)
      nlinarith
    have hnz0 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
    have hq_lb : α * (‖z‖ - ‖z₀‖) ^ 2 ≤ quadForm M (z - z₀) := by
      have hsq : (‖z‖ - ‖z₀‖) ^ 2 ≤ ‖z - z₀‖ ^ 2 := by
        by_cases h : 0 ≤ ‖z‖ - ‖z₀‖
        · exact sq_le_sq' (by linarith [norm_nonneg (z - z₀)]) hnz0
        · push Not at h
          have hrev : ‖z₀‖ - ‖z‖ ≤ ‖z - z₀‖ := by
            simpa [norm_sub_rev] using norm_sub_norm_le z₀ z
          have : (‖z‖ - ‖z₀‖) ^ 2 = (‖z₀‖ - ‖z‖) ^ 2 := by ring
          rw [this]
          exact sq_le_sq' (by linarith [norm_nonneg (z - z₀)]) hrev
      exact (mul_le_mul_of_nonneg_left hsq hα.le).trans (hcoerc (z - z₀))
    have hlb : g z ≥ a₀ - b₀ * ‖z‖ - (Fintype.card ι : ℝ) * ‖c‖ * ‖z‖ +
        (1 / 2 : ℝ) * α * (‖z‖ - ‖z₀‖) ^ 2 := by
      dsimp only [g]
      linarith [hf_lb z, hc_bound z]
    have hexp : a₀ - b₀ * ‖z‖ - (Fintype.card ι : ℝ) * ‖c‖ * ‖z‖ +
        (1 / 2 : ℝ) * α * (‖z‖ - ‖z₀‖) ^ 2 =
        (1 / 2 : ℝ) * α * ‖z‖ ^ 2 - B₁ * ‖z‖ + C₁ := by
      dsimp only [B₁, C₁]; ring
    rw [hexp] at hlb
    have hB1 : B₁ * ‖z‖ ≤ |B₁| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have hC1 : -|C₁| ≤ C₁ := neg_abs_le C₁
    have hC1z : -|C₁| * ‖z‖ ≤ -|C₁| := by nlinarith [abs_nonneg C₁, h1]
    have hg0 : g x₀ ≤ |g x₀| := le_abs_self _
    have hg0z : |g x₀| + 2 ≤ (|g x₀| + 2) * ‖z‖ := by nlinarith [abs_nonneg (g x₀), h1]
    linarith [hlb, hzn, hB1, hC1, hC1z, hg0, hg0z]
  let K : Set (ι → ℝ) := S ∩ Metric.closedBall 0 (max R₀ (‖x₀‖ + 1))
  have hK_ne : K.Nonempty := ⟨x₀, hx₀S, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (by linarith) (le_max_right _ _)⟩
  have hK_comp : IsCompact K := (isCompact_closedBall 0 _).inter_left hS_closed
  obtain ⟨zStar, hzStarK, hzStar_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
  have hzStar_minS : IsMinOn g S zStar := by
    intro z hzS
    by_cases hzK : z ∈ K
    · exact hzStar_min hzK
    · have hz_norm : max R₀ (‖x₀‖ + 1) < ‖z‖ := by
        by_contra hle; push Not at hle
        exact hzK ⟨hzS, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
      have hx0_le := hR₀ z ((le_max_left _ _).trans hz_norm.le)
      have hz0_le : g zStar ≤ g x₀ := hzStar_min ⟨hx₀S, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (by linarith) (le_max_right _ _)⟩
      change g zStar ≤ g z
      linarith
  refine ⟨zStar, ⟨hzStarK.1, hzStar_minS⟩, ?_⟩
  intro w ⟨hwS, hw_min⟩
  by_contra hne
  let mid : (ι → ℝ) := (1 / 2 : ℝ) • zStar + (1 / 2 : ℝ) • w
  have hmidS : mid ∈ S := hS_conv hzStarK.1 hwS (by norm_num) (by norm_num) (by norm_num)
  have hf_mid : f mid ≤ (1 / 2 : ℝ) * f zStar + (1 / 2 : ℝ) * f w := by
    simpa [mid, smul_eq_mul] using
      hf.2 (Set.mem_univ zStar) (Set.mem_univ w) (by norm_num) (by norm_num) (by norm_num)
  have hc_mid : c ⬝ᵥ mid = (1 / 2 : ℝ) * (c ⬝ᵥ zStar) + (1 / 2 : ℝ) * (c ⬝ᵥ w) := by
    simp [mid, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hq_strict : quadForm M (mid - z₀) <
      (1 / 2 : ℝ) * quadForm M (zStar - z₀) + (1 / 2 : ℝ) * quadForm M (w - z₀) := by
    let u := zStar - z₀
    let v := w - z₀
    have huv : u - v ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      apply hne
      have h1 : zStar = w := by simpa [u, v] using congr_arg (· + z₀) h
      exact h1.symm
    have hmid_sub : mid - z₀ = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
      ext i; simp [mid, u, v]; ring
    have hid : (1 / 2 : ℝ) * quadForm M u + (1 / 2 : ℝ) * quadForm M v -
        quadForm M ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = (1 / 4 : ℝ) * quadForm M (u - v) := by
      have hs := hM.isHermitian.isSymm
      have h1 := quadForm_add_identity hs ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • v)
      have hdot : ((1 / 2 : ℝ) • u) ⬝ᵥ (M *ᵥ ((1 / 2 : ℝ) • v)) =
          (1 / 4 : ℝ) * (u ⬝ᵥ (M *ᵥ v)) := by
        simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have hsub := quadForm_sub_identity hs u v
      rw [quadForm_smul, quadForm_smul, hdot] at h1
      linarith
    have hpos : 0 < quadForm M (u - v) := quadForm_pos_of_posDef hM huv
    rw [hmid_sub]
    linarith
  have hg_mid : g mid < (1 / 2 : ℝ) * g zStar + (1 / 2 : ℝ) * g w := by
    dsimp only [g]
    linarith
  have hz_le : g zStar ≤ g mid := hzStar_minS hmidS
  have hw_le : g w ≤ g mid := hw_min hmidS
  linarith

/-- Well-posedness of one multi-block L-GADMM step: under `G₁ ≻ 0` and `P_m + ρ A_mᵀ A_m ≻ 0` (in
particular whenever `P_m ≻ 0`, or `P_m ⪰ 0` with `A_m` injective), every step admits a unique
subproblem solution `(xNext, yNext)` from any `(xk, yk)`. -/
theorem existsUnique_lgadmmStep [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    (hX_ne : ∀ i, (X i).Nonempty) (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef)
    (hPm_sub : (P (Fin.last r) + ρ • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef)
    (xk : UVar r J) (yk : L → ℝ) :
    ∃! step : UVar r J × (L → ℝ),
      (∀ i, step.1 i ∈ X i) ∧
        (∀ j : Fin r, IsMinOn (subprobObjPar ϑ A b ρ P xk yk j)
          (X j.castSucc) (step.1 j.castSucc)) ∧
        IsMinOn (subprobObjLast ϑ A b ρ γ P (xk (Fin.last r))
          (fun j ↦ step.1 j.castSucc) yk) (X (Fin.last r)) (step.1 (Fin.last r)) ∧
        step.2 = yk - ρ • (γ • (∑ j : Fin r, A j.castSucc *ᵥ step.1 j.castSucc) +
          (1 - γ) • (b - A (Fin.last r) *ᵥ xk (Fin.last r)) +
          A (Fin.last r) *ᵥ step.1 (Fin.last r) - b) := by
  classical
  have hPar : ∀ j : Fin r, ∃! xj, xj ∈ X j.castSucc ∧
      IsMinOn (subprobObjPar ϑ A b ρ P xk yk j) (X j.castSucc) xj := by
    intro j
    let Qj := P j.castSucc + ρ • ((A j.castSucc)ᵀ * A j.castSucc)
    have hPj : (P j.castSucc).PosDef := posDef_diag_of_matG₁_posDef hG₁ j
    have hQj : Qj.PosDef :=
      hPj.add_posSemidef ((Matrix.posSemidef_conjTranspose_mul_self (A j.castSucc)).smul hρ.le)
    let rj : L → ℝ := (∑ i ∈ Finset.univ.erase j.castSucc, A i *ᵥ xk i) - b - ρ⁻¹ • yk +
      A j.castSucc *ᵥ xk j.castSucc
    let cj : J j.castSucc → ℝ := ρ • ((A j.castSucc)ᵀ *ᵥ rj)
    have hrew : ∀ xj : J j.castSucc → ℝ,
        subprobObjPar ϑ A b ρ P xk yk j xj =
          (ϑ j.castSucc xj + cj ⬝ᵥ xj + (1 / 2 : ℝ) * quadForm Qj (xj - xk j.castSucc)) +
            ((ρ / 2) * (rj ⬝ᵥ rj) - ρ * ((A j.castSucc *ᵥ xk j.castSucc) ⬝ᵥ rj)) :=
        fun xj ↦ by
      rw [subprobObjPar_def]
      set d := xj - xk j.castSucc
      have htail : A j.castSucc *ᵥ xj + (∑ i ∈ Finset.univ.erase j.castSucc, A i *ᵥ xk i) -
          b - ρ⁻¹ • yk = A j.castSucc *ᵥ d + rj := by
        dsimp only [d, rj]; rw [mulVec_sub]; abel
      rw [htail]
      simp only [add_dotProduct, dotProduct_add]
      rw [dotProduct_comm rj (A j.castSucc *ᵥ d)]
      have hq : quadForm Qj d =
          quadForm (P j.castSucc) d + ρ * ((A j.castSucc *ᵥ d) ⬝ᵥ (A j.castSucc *ᵥ d)) := by
        simp only [Qj, quadForm_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        have hAt : d ⬝ᵥ (((A j.castSucc)ᵀ * A j.castSucc) *ᵥ d) =
            (A j.castSucc *ᵥ d) ⬝ᵥ (A j.castSucc *ᵥ d) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
        rw [hAt]
      have hdot : cj ⬝ᵥ xj =
          ρ * ((A j.castSucc *ᵥ d) ⬝ᵥ rj) + ρ * ((A j.castSucc *ᵥ xk j.castSucc) ⬝ᵥ rj) := by
        have hx : xj = d + xk j.castSucc := (sub_add_cancel xj (xk j.castSucc)).symm
        dsimp only [cj]
        rw [smul_dotProduct, smul_eq_mul, hx, dotProduct_add, dotProduct_comm _ d,
          dotProduct_comm _ (xk j.castSucc), Matrix.dotProduct_transpose_mulVec,
          Matrix.dotProduct_transpose_mulVec, dotProduct_comm rj, dotProduct_comm rj]
        ring
      rw [hq, hdot]
      ring
    obtain ⟨xj, ⟨hxj_mem, hxj_min⟩, hxj_uniq⟩ :=
      existsUnique_isMinOn_convex_quad (hϑ j.castSucc) (hX_ne j.castSucc)
        (hX_closed j.castSucc) (hX_conv j.castSucc) hQj cj (xk j.castSucc)
    refine ⟨xj, ⟨hxj_mem, fun w hw ↦ ?_⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
    · change subprobObjPar ϑ A b ρ P xk yk j xj ≤ subprobObjPar ϑ A b ρ P xk yk j w
      rw [hrew xj, hrew w]
      exact add_le_add_left (hxj_min hw) _
    · refine hxj_uniq y ⟨hy_mem, fun w hw ↦ ?_⟩
      have h1 : subprobObjPar ϑ A b ρ P xk yk j y ≤ subprobObjPar ϑ A b ρ P xk yk j w :=
        hy_min hw
      rw [hrew y, hrew w] at h1
      exact le_of_add_le_add_right h1
  have hPar' : ∀ j : Fin r, ∃ xj : J j.castSucc → ℝ, (xj ∈ X j.castSucc ∧
      IsMinOn (subprobObjPar ϑ A b ρ P xk yk j) (X j.castSucc) xj) ∧
      ∀ y : J j.castSucc → ℝ, (y ∈ X j.castSucc ∧
        IsMinOn (subprobObjPar ϑ A b ρ P xk yk j) (X j.castSucc) y) → y = xj :=
    fun j ↦ hPar j
  choose xpar hxpar_ex using hPar'
  have hxpar_mem : ∀ j, xpar j ∈ X j.castSucc := fun j ↦ (hxpar_ex j).1.1
  have hxpar_min : ∀ j, IsMinOn (subprobObjPar ϑ A b ρ P xk yk j) (X j.castSucc) (xpar j) :=
    fun j ↦ (hxpar_ex j).1.2
  have hxpar_uniq : ∀ (j : Fin r) (y : J j.castSucc → ℝ), y ∈ X j.castSucc ∧
      IsMinOn (subprobObjPar ϑ A b ρ P xk yk j) (X j.castSucc) y → y = xpar j :=
    fun j y hy ↦ (hxpar_ex j).2 y hy
  have hLast : ∃! xm, xm ∈ X (Fin.last r) ∧
      IsMinOn (subprobObjLast ϑ A b ρ γ P (xk (Fin.last r)) xpar yk) (X (Fin.last r)) xm := by
    let Qm := P (Fin.last r) + ρ • ((A (Fin.last r))ᵀ * A (Fin.last r))
    let rm : L → ℝ := γ • (∑ j : Fin r, A j.castSucc *ᵥ xpar j) +
      (1 - γ) • (b - A (Fin.last r) *ᵥ xk (Fin.last r)) - b - ρ⁻¹ • yk +
      A (Fin.last r) *ᵥ xk (Fin.last r)
    let cm : J (Fin.last r) → ℝ := ρ • ((A (Fin.last r))ᵀ *ᵥ rm)
    have hrew : ∀ xm : J (Fin.last r) → ℝ,
        subprobObjLast ϑ A b ρ γ P (xk (Fin.last r)) xpar yk xm =
          (ϑ (Fin.last r) xm + cm ⬝ᵥ xm + (1 / 2 : ℝ) * quadForm Qm (xm - xk (Fin.last r))) +
            ((ρ / 2) * (rm ⬝ᵥ rm) - ρ * ((A (Fin.last r) *ᵥ xk (Fin.last r)) ⬝ᵥ rm)) :=
        fun xm ↦ by
      rw [subprobObjLast_def]
      set d := xm - xk (Fin.last r)
      have htail : γ • (∑ j : Fin r, A j.castSucc *ᵥ xpar j) +
          (1 - γ) • (b - A (Fin.last r) *ᵥ xk (Fin.last r)) +
          A (Fin.last r) *ᵥ xm - b - ρ⁻¹ • yk = A (Fin.last r) *ᵥ d + rm := by
        dsimp only [d, rm]; rw [mulVec_sub]; abel
      rw [htail]
      simp only [add_dotProduct, dotProduct_add]
      rw [dotProduct_comm rm (A (Fin.last r) *ᵥ d)]
      have hq : quadForm Qm d =
          quadForm (P (Fin.last r)) d + ρ * ((A (Fin.last r) *ᵥ d) ⬝ᵥ (A (Fin.last r) *ᵥ d)) := by
        simp only [Qm, quadForm_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        have hAt : d ⬝ᵥ (((A (Fin.last r))ᵀ * A (Fin.last r)) *ᵥ d) =
            (A (Fin.last r) *ᵥ d) ⬝ᵥ (A (Fin.last r) *ᵥ d) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
        rw [hAt]
      have hdot : cm ⬝ᵥ xm =
          ρ * ((A (Fin.last r) *ᵥ d) ⬝ᵥ rm) + ρ * ((A (Fin.last r) *ᵥ xk (Fin.last r)) ⬝ᵥ rm) := by
        have hx : xm = d + xk (Fin.last r) := (sub_add_cancel xm (xk (Fin.last r))).symm
        dsimp only [cm]
        rw [smul_dotProduct, smul_eq_mul, hx, dotProduct_add, dotProduct_comm _ d,
          dotProduct_comm _ (xk (Fin.last r)), Matrix.dotProduct_transpose_mulVec,
          Matrix.dotProduct_transpose_mulVec, dotProduct_comm rm, dotProduct_comm rm]
        ring
      rw [hq, hdot]
      ring
    obtain ⟨xm, ⟨hxm_mem, hxm_min⟩, hxm_uniq⟩ :=
      existsUnique_isMinOn_convex_quad (hϑ (Fin.last r)) (hX_ne (Fin.last r))
        (hX_closed (Fin.last r)) (hX_conv (Fin.last r)) hPm_sub cm (xk (Fin.last r))
    refine ⟨xm, ⟨hxm_mem, fun w hw ↦ ?_⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
    · change subprobObjLast ϑ A b ρ γ P (xk (Fin.last r)) xpar yk xm ≤
        subprobObjLast ϑ A b ρ γ P (xk (Fin.last r)) xpar yk w
      rw [hrew xm, hrew w]
      exact add_le_add_left (hxm_min hw) _
    · refine hxm_uniq y ⟨hy_mem, fun w hw ↦ ?_⟩
      have h1 : subprobObjLast ϑ A b ρ γ P (xk (Fin.last r)) xpar yk y ≤
          subprobObjLast ϑ A b ρ γ P (xk (Fin.last r)) xpar yk w := hy_min hw
      rw [hrew y, hrew w] at h1
      exact le_of_add_le_add_right h1
  obtain ⟨xm, ⟨hxm_mem, hxm_min⟩, hxm_uniq⟩ := hLast
  let xNext : UVar r J := Fin.snoc (α := fun i : Fin (r + 1) ↦ J i → ℝ) xpar xm
  let yNext : L → ℝ := yk - ρ • (γ • (∑ j : Fin r, A j.castSucc *ᵥ xNext j.castSucc) +
    (1 - γ) • (b - A (Fin.last r) *ᵥ xk (Fin.last r)) + A (Fin.last r) *ᵥ xNext (Fin.last r) - b)
  refine ⟨(xNext, yNext), ⟨?_, ?_, ?_, rfl⟩, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Fin.snoc (α := fun k : Fin (r + 1) ↦ J k → ℝ) xpar xm (Fin.last r) ∈ _
      rw [Fin.snoc_last]; exact hxm_mem
    · change Fin.snoc (α := fun k : Fin (r + 1) ↦ J k → ℝ) xpar xm j.castSucc ∈ _
      rw [Fin.snoc_castSucc]; exact hxpar_mem j
  · intro j
    have heq : xNext j.castSucc = xpar j :=
      Fin.snoc_castSucc (α := fun i : Fin (r + 1) ↦ J i → ℝ) xm xpar j
    change IsMinOn (subprobObjPar ϑ A b ρ P xk yk j) (X j.castSucc) (xNext j.castSucc)
    rw [heq]; exact hxpar_min j
  · have hpar_eq : (fun j : Fin r ↦ xNext j.castSucc) = xpar :=
      funext fun j ↦ Fin.snoc_castSucc (α := fun i : Fin (r + 1) ↦ J i → ℝ) xm xpar j
    have hlast_eq : xNext (Fin.last r) = xm :=
      Fin.snoc_last (α := fun i : Fin (r + 1) ↦ J i → ℝ) xm xpar
    change IsMinOn (subprobObjLast ϑ A b ρ γ P (xk (Fin.last r))
        (fun j ↦ xNext j.castSucc) yk) (X (Fin.last r)) (xNext (Fin.last r))
    rw [hpar_eq, hlast_eq]; exact hxm_min
  · rintro ⟨x', y'⟩ ⟨hx'_mem, hx'_par, hx'_last, hy'⟩
    have hx'par : ∀ j : Fin r, x' j.castSucc = xpar j := fun j ↦
      hxpar_uniq j (x' j.castSucc) ⟨hx'_mem j.castSucc, hx'_par j⟩
    have hx'm : x' (Fin.last r) = xm := by
      refine hxm_uniq (x' (Fin.last r)) ⟨hx'_mem (Fin.last r), ?_⟩
      simpa only [funext hx'par] using hx'_last
    have hx'_eq : x' = xNext := by
      refine funext fun i ↦ ?_
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · rw [hx'm]
        exact (Fin.snoc_last (α := fun i : Fin (r + 1) ↦ J i → ℝ) xm xpar).symm
      · rw [hx'par k]
        exact (Fin.snoc_castSucc (α := fun i : Fin (r + 1) ↦ J i → ℝ) xm xpar k).symm
    subst hx'_eq
    exact Prod.ext rfl hy'

/-- Existence and uniqueness of multi-block L-GADMM trajectories: from any starting point
`(x₀, y₀)`, there exists a unique trajectory `(x, y)` with `x 0 = x₀` and `y 0 = y₀`. -/
theorem existsUnique_lgadmmTraj [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    (hX_ne : ∀ i, (X i).Nonempty) (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef)
    (hPm_sub : (P (Fin.last r) + ρ • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef)
    (x₀ : UVar r J) (y₀ : L → ℝ) :
    ∃ x : ℕ → UVar r J, ∃ y : ℕ → (L → ℝ),
      x 0 = x₀ ∧ y 0 = y₀ ∧ IsLGADMMTraj ϑ X A b ρ γ P x y ∧
        ∀ x' y', x' 0 = x₀ → y' 0 = y₀ → IsLGADMMTraj ϑ X A b ρ γ P x' y' →
          x' = x ∧ y' = y := by
  let next : UVar r J × (L → ℝ) → UVar r J × (L → ℝ) := fun p ↦
    Classical.choose (existsUnique_lgadmmStep (γ := γ) hϑ hX_ne hX_closed hX_conv A b hρ hG₁
      hPm_sub p.1 p.2).exists
  let seq : ℕ → UVar r J × (L → ℝ) := Nat.rec (x₀, y₀) fun _ p ↦ next p
  let x : ℕ → UVar r J := fun k ↦ (seq k).1
  let y : ℕ → (L → ℝ) := fun k ↦ (seq k).2
  have hstep : ∀ k : ℕ,
      (∀ i, x (k + 1) i ∈ X i) ∧
        (∀ j : Fin r, IsMinOn (subprobObjPar ϑ A b ρ P (x k) (y k) j)
          (X j.castSucc) (x (k + 1) j.castSucc)) ∧
        IsMinOn (subprobObjLast ϑ A b ρ γ P (x k (Fin.last r))
          (fun j ↦ x (k + 1) j.castSucc) (y k)) (X (Fin.last r)) (x (k + 1) (Fin.last r)) ∧
        y (k + 1) = y k - ρ • (γ • (∑ j : Fin r, A j.castSucc *ᵥ x (k + 1) j.castSucc) +
          (1 - γ) • (b - A (Fin.last r) *ᵥ x k (Fin.last r)) +
          A (Fin.last r) *ᵥ x (k + 1) (Fin.last r) - b) := by
    intro k
    have hsucc : seq (k + 1) = next (seq k) := rfl
    have hspec := Classical.choose_spec
      (existsUnique_lgadmmStep (γ := γ) hϑ hX_ne hX_closed hX_conv A b hρ hG₁ hPm_sub
        (seq k).1 (seq k).2).exists
    change _ ∧ _ ∧ _ ∧ _
    simpa only [x, y, hsucc, next] using hspec
  have htraj : IsLGADMMTraj ϑ X A b ρ γ P x y := (isLGADMMTraj_iff).mpr hstep
  refine ⟨x, y, rfl, rfl, htraj, fun x' y' hx'0 hy'0 htraj' ↦ ?_⟩
  have huniq : ∀ k : ℕ, (x' k, y' k) = (x k, y k) := by
    intro k
    induction k with
    | zero => exact Prod.ext hx'0 hy'0
    | succ k ih =>
      have hk1 : x' k = x k := congr_arg Prod.fst ih
      have hk2 : y' k = y k := congr_arg Prod.snd ih
      have hspec' := isLGADMMTraj_iff.mp htraj' k
      rw [hk1, hk2] at hspec'
      exact (existsUnique_lgadmmStep (γ := γ) hϑ hX_ne hX_closed hX_conv A b hρ hG₁ hPm_sub
        (x k) (y k)).unique hspec' (hstep k)
  exact ⟨funext fun k ↦ congr_arg Prod.fst (huniq k),
    funext fun k ↦ congr_arg Prod.snd (huniq k)⟩

end Algorithm

end

end Papers.arxiv_2204_08273
