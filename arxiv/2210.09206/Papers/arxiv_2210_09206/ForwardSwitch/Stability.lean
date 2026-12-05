module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2210_09206.ForwardTraining.FiniteClass
public import Papers.arxiv_2210_09206.MPC.ExplicitPiecewiseAffine
public import Papers.arxiv_2210_09206.MPC.RobustStability

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Moments.Bernstein

/-!
# Forward-Switch Algorithm and High-Probability Stability Guarantee

Formalization of Section 4.2 (`\ref{forward-switch}`, , ,
, ) and Appendix C.3 of
`arXiv:2210.09206v1`:

1. **Projected Robust MPC expert (`rmpcProjectedExpert`)**: extends the tube-based Robust MPC
   policy $\boldsymbol{\pi}$ from $(\bar{\mathcal{X}}_0 \oplus \Delta) \cap \mathcal{X}$ to all of
   $\mathbb{R}^n$ via Hilbert metric projection (`GameTheory.hilbertProjection`), ensuring global
   action feasibility $\pi^\star(x) \in \mathcal{U}$, continuity/measurability on polyhedral tubes,
   and exact agreement with $\boldsymbol{\pi}$ on $(\bar{\mathcal{X}}_0 \oplus \Delta) \cap
   \mathcal{X}$.
2. **Forward-Switch algorithm (`switchStopTime`, `forwardSwitchPolicy`, `switchTraj`)**: early
   termination at the first stage $\hat\tau_\infty \le T$ where all $\ell$ validation rollouts enter
   $\bar{\mathcal{O}}_\infty$, followed by switching to the stabilizing LQR feedback controller $K$.
3. **Stability and recursive feasibility (`forwardSwitch_stability`, )**:
   with probability at least $1 - 3\delta$ over training and validation draws,
   $\hat\tau_\infty \le \tau^\star$, the terminal rollout state lies in $\bar{\mathcal{O}}_\infty$
   with probability $\ge 1 - \delta$, the imitation error along the rollout is
   bounded by $\varepsilon / \|B\|$ with probability $\ge 1 - \delta$, and
   every trajectory in the intersection of these two events satisfies $x_t \in \mathcal{X}$ and
   $\tilde\pi_t(x_t) \in \mathcal{U}$ for **all** $t \ge 0$.

## Main declarations

- `Papers.arxiv_2210_09206.rmpcProjectedExpert`, `rmpcProjectedExpert_def`,
  `rmpcProjectedExpert_eq_rmpcPolicy`, `rmpcProjectedExpert_mem_U`,
  `continuous_rmpcProjectedExpert`, `measurable_rmpcProjectedExpert`.
- `Papers.arxiv_2210_09206.switchStageCond`, `switchStopTime`, `one_le_switchStopTime`,
  `switchStopTime_le_T`, `switchStopTime_le_of_stage`, `switchStageCond_of_exists`.
- `Papers.arxiv_2210_09206.forwardSwitchPolicy`, `switchTraj`, `switchTraj_zero`,
  `switchTraj_succ`, `switchTraj_zero_eq_policyRollout_of_le`, `switchTraj_zero_mem_of_stop`.
- `Papers.arxiv_2210_09206.trainSwitchMeasure`, `validation_all_in_Obar_bad_prob_le`,
  `forwardSwitch_stability`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 2 (`\proj_\X`, `main.tex:109`) & Section 4.1 (,
  `main.tex:330–337`): `rmpcProjectedExpert`, `continuous_rmpcProjectedExpert`,
  `measurable_rmpcProjectedExpert`.
- Section 4.2, Algorithm `\ref{forward-switch}` (`main.tex:362–380`) &
  (`main.tex:374–377`): `switchStageCond`, `switchStopTime`, `forwardSwitchPolicy`, `switchTraj`.
- Section 4.2, Theorem  (`main.tex:389–400`, ,
  ) & Appendix C.3 (, `main.tex:741–787`):
  `validation_all_in_Obar_bad_prob_le`, `forwardSwitch_stability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### Part 1: Globally Feasible Projected Robust MPC Expert -/

section ProjectedRMPCExpert

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Projected Robust MPC expert** $\pi^\star : \mathbb{R}^n \to \mathcal{U}$ extending
`rmpcPolicy` from its feasible domain $(\bar{\mathcal{X}}_0 \oplus \Delta) \cap \mathcal{X}$ to all
of `EuclideanSpace ℝ n` via Hilbert metric projection (`GameTheory.hilbertProjection`). -/
noncomputable def rmpcProjectedExpert (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ)
    (X Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (hdom_ne : ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X).Nonempty)
    (hdom_comp : IsComplete ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    (hdom_conv : Convex ℝ ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1)
    (GameTheory.hilbertProjection
      ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) hdom_ne hdom_comp hdom_conv x)

/-- Definitional unfolding of `rmpcProjectedExpert`. -/
theorem rmpcProjectedExpert_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ)
    (X Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (hdom_ne : ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X).Nonempty)
    (hdom_comp : IsComplete ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    (hdom_conv : Convex ℝ ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    (x : EuclideanSpace ℝ n) :
    rmpcProjectedExpert A B Q R Plqr K X Xbar Ubar Obar Δ N hdom_ne hdom_comp hdom_conv x =
      rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1)
        (GameTheory.hilbertProjection
          ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) hdom_ne hdom_comp hdom_conv x) :=
  rfl

/-- On $(\bar{\mathcal{X}}_0 \oplus \Delta) \cap \mathcal{X}$, `rmpcProjectedExpert` agrees
identically with `rmpcPolicy`. -/
theorem rmpcProjectedExpert_eq_rmpcPolicy (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ)
    (X Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (hdom_ne : ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X).Nonempty)
    (hdom_comp : IsComplete ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    (hdom_conv : Convex ℝ ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    {x : EuclideanSpace ℝ n}
    (hx : x ∈ (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) :
    rmpcProjectedExpert A B Q R Plqr K X Xbar Ubar Obar Δ N hdom_ne hdom_comp hdom_conv x =
      rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x := by
  rw [rmpcProjectedExpert_def, GameTheory.hilbertProjection_eq_self hdom_ne hdom_comp hdom_conv hx]

/-- Global control feasibility: for **every** `x : EuclideanSpace ℝ n`,
`rmpcProjectedExpert ... x ∈ U`. -/
theorem rmpcProjectedExpert_mem_U {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} {K : Matrix m n ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X)
    (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hO_cl : IsClosed Obar) (hO_cv : Convex ℝ Obar)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef) (N : ℕ)
    (hdom_ne : ((mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM K '' Δ)) Obar (N + 1) + Δ) ∩ X).Nonempty)
    (hdom_comp : IsComplete ((mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM K '' Δ)) Obar (N + 1) + Δ) ∩ X))
    (hdom_conv : Convex ℝ ((mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM K '' Δ)) Obar (N + 1) + Δ) ∩ X))
    (x : EuclideanSpace ℝ n) :
    rmpcProjectedExpert A B Q R Plqr K X (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM K '' Δ)) Obar Δ N hdom_ne hdom_comp hdom_conv x ∈ U := by
  let Xbar := pontryaginDiff X Δ
  let Ubar := pontryaginDiff U (matCLM K '' Δ)
  let p := GameTheory.hilbertProjection
    ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) hdom_ne hdom_comp hdom_conv x
  have hp : p ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ :=
    (GameTheory.hilbertProjection_mem _ hdom_ne hdom_comp hdom_conv x).1
  obtain ⟨hadm, _⟩ := isRMPCAdmissible_and_isMinOn_rmpcOptPair
    (isClosed_pontryaginDiff hX_cl : IsClosed Xbar)
    (convex_pontryaginDiff hX_cv : Convex ℝ Xbar)
    (isClosed_pontryaginDiff hU_cl : IsClosed Ubar)
    (convex_pontryaginDiff hU_cv : Convex ℝ Ubar)
    hO_cl hO_cv hΔ_cl hΔ_cv hQ hR hP N hp
  rw [rmpcProjectedExpert_def, rmpcPolicy_succ]
  exact pontryaginDiff_add_subset U (matCLM K '' Δ)
    ⟨_, (hadm.1.1 0).2, _, ⟨_, hadm.2, rfl⟩, rfl⟩

/-- **Global continuity of `rmpcProjectedExpert` on `EuclideanSpace ℝ n`** under polyhedral
tightened constraints `(Xbar, Ubar, Obar, Δ)`: `rmpcPolicy` is Lipschitz (hence continuous) on
`mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ`, and Hilbert projection onto the closed convex
tube `(mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X` is globally continuous (`1`-Lipschitz)
with range contained in `mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ`. -/
theorem continuous_rmpcProjectedExpert (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ)
    (X Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (hXb_poly : TauCeti.IsConvexPolyhedron Xbar) (hUb_poly : TauCeti.IsConvexPolyhedron Ubar)
    (hO_poly : TauCeti.IsConvexPolyhedron Obar) (hΔ_poly : TauCeti.IsConvexPolyhedron Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef)
    (hdom_ne : ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X).Nonempty)
    (hdom_comp : IsComplete ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    (hdom_conv : Convex ℝ ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X)) :
    Continuous (rmpcProjectedExpert A B Q R Plqr K X Xbar Ubar Obar Δ N
      hdom_ne hdom_comp hdom_conv) := by
  obtain ⟨Lπ, hLπ⟩ := exists_lipschitzOnWith_rmpcPolicy (A := A) (B := B) K
    hXb_poly hUb_poly hO_poly hΔ_poly hQ hR hP N
  have hproj_cont : Continuous (GameTheory.hilbertProjection
      ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) hdom_ne hdom_comp hdom_conv) :=
    GameTheory.continuous_hilbertProjection _ hdom_ne hdom_comp hdom_conv
  exact hLπ.continuousOn.comp_continuous hproj_cont fun x ↦
    (GameTheory.hilbertProjection_mem _ hdom_ne hdom_comp hdom_conv x).1

/-- **Borel measurability of `rmpcProjectedExpert`** on `EuclideanSpace ℝ n` under polyhedral
tightened constraints `(Xbar, Ubar, Obar, Δ)`. -/
theorem measurable_rmpcProjectedExpert (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ)
    (X Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (hXb_poly : TauCeti.IsConvexPolyhedron Xbar) (hUb_poly : TauCeti.IsConvexPolyhedron Ubar)
    (hO_poly : TauCeti.IsConvexPolyhedron Obar) (hΔ_poly : TauCeti.IsConvexPolyhedron Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef)
    (hdom_ne : ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X).Nonempty)
    (hdom_comp : IsComplete ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X))
    (hdom_conv : Convex ℝ ((mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X)) :
    Measurable (rmpcProjectedExpert A B Q R Plqr K X Xbar Ubar Obar Δ N
      hdom_ne hdom_comp hdom_conv) :=
  (continuous_rmpcProjectedExpert A B Q R Plqr K X Xbar Ubar Obar Δ N
    hXb_poly hUb_poly hO_poly hΔ_poly hQ hR hP hdom_ne hdom_comp hdom_conv).measurable

end ProjectedRMPCExpert

/-! ### Part 2: Forward-Switch Algorithm and Deterministic Stability Along Good Rollouts -/

section ForwardSwitchAlgorithm

variable {n m : Type*}

/-- Stage-`s` validation check in Algorithm `\ref{forward-switch}` (`main.tex:367–369`):
all `ℓ` rollouts of `extendPolicy πHat πExpert` from `ξ s i` enter `Obar` at step `s.1 + 1`. -/
def switchStageCond {T ℓ : ℕ}
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (Obar : Set (EuclideanSpace ℝ n))
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (ξ : Fin T → Fin ℓ → EuclideanSpace ℝ n) (s : Fin T) : Prop :=
  ∀ i : Fin ℓ, policyRollout F (extendPolicy πHat πExpert) (ξ s i) (s.1 + 1) ∈ Obar

/-- Early-termination time $\hat\tau_\infty \in \{1, \dots, T\}$ in
Algorithm `\ref{forward-switch}`: the first step $t = s + 1 \in \{1, \dots, T\}$ at which all
$\ell$ validation rollouts enter $\bar{\mathcal{O}}_\infty$, defaulting to $T$ if none occurs. -/
noncomputable def switchStopTime {T ℓ : ℕ}
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (Obar : Set (EuclideanSpace ℝ n))
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (ξ : Fin T → Fin ℓ → EuclideanSpace ℝ n) : ℕ := by
  classical
  exact if h : ∃ s : Fin T, switchStageCond F πExpert Obar πHat ξ s then
    let S : Finset (Fin T) :=
      Finset.univ.filter fun s : Fin T ↦ switchStageCond F πExpert Obar πHat ξ s
    (Finset.min' S
      (let ⟨s, hs⟩ := h; ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩)).1 + 1
  else T

lemma one_le_switchStopTime {T ℓ : ℕ} (hT : 1 ≤ T)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (Obar : Set (EuclideanSpace ℝ n))
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (ξ : Fin T → Fin ℓ → EuclideanSpace ℝ n) :
    1 ≤ switchStopTime F πExpert Obar πHat ξ := by
  classical
  dsimp only [switchStopTime]
  split_ifs with h
  · exact Nat.succ_pos _
  · exact hT

lemma switchStopTime_le_T {T ℓ : ℕ}
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (Obar : Set (EuclideanSpace ℝ n))
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (ξ : Fin T → Fin ℓ → EuclideanSpace ℝ n) :
    switchStopTime F πExpert Obar πHat ξ ≤ T := by
  classical
  dsimp only [switchStopTime]
  split_ifs with h
  · let S : Finset (Fin T) :=
      Finset.univ.filter fun s : Fin T ↦ switchStageCond F πExpert Obar πHat ξ s
    have hS : S.Nonempty :=
      let ⟨s, hs⟩ := h; ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
    exact Nat.succ_le_of_lt (Finset.min' S hS).2
  · exact le_rfl

lemma switchStopTime_le_of_stage {T ℓ : ℕ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n}
    {πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    {Obar : Set (EuclideanSpace ℝ n)}
    {πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    {ξ : Fin T → Fin ℓ → EuclideanSpace ℝ n}
    {s : Fin T} (hs : switchStageCond F πExpert Obar πHat ξ s) :
    switchStopTime F πExpert Obar πHat ξ ≤ s.1 + 1 := by
  classical
  have hex : ∃ u : Fin T, switchStageCond F πExpert Obar πHat ξ u := ⟨s, hs⟩
  dsimp only [switchStopTime]
  split_ifs
  let S : Finset (Fin T) :=
    Finset.univ.filter fun u : Fin T ↦ switchStageCond F πExpert Obar πHat ξ u
  exact Nat.succ_le_succ (Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))

lemma switchStageCond_of_exists {T ℓ : ℕ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n}
    {πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    {Obar : Set (EuclideanSpace ℝ n)}
    {πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    {ξ : Fin T → Fin ℓ → EuclideanSpace ℝ n}
    (hex : ∃ s : Fin T, switchStageCond F πExpert Obar πHat ξ s) :
    ∃ s₀ : Fin T,
      s₀.1 + 1 = switchStopTime F πExpert Obar πHat ξ ∧
      switchStageCond F πExpert Obar πHat ξ s₀ := by
  classical
  dsimp only [switchStopTime]
  split_ifs
  let S : Finset (Fin T) :=
    Finset.univ.filter fun s : Fin T ↦ switchStageCond F πExpert Obar πHat ξ s
  have hS : S.Nonempty :=
    let ⟨s, hs⟩ := hex; ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  refine ⟨Finset.min' S hS, rfl, ?_⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

variable [Fintype n] [Fintype m]

/-- **Forward-Switch feedback controller** $\tilde\pi_t$ (, `main.tex:380`):
executes $\hat\pi_t(x)$ for $t < \min(\hat\tau_\infty, T)$ and switches to the stabilizing LQR
controller $K x$ thereafter. -/
noncomputable def forwardSwitchPolicy {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) (τHat t : ℕ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  if h : t < τHat ∧ t < T then πHat ⟨t, h.2⟩ x else matCLM K x

/-- Definitional unfolding of `forwardSwitchPolicy`. -/
theorem forwardSwitchPolicy_def {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) (τHat t : ℕ) (x : EuclideanSpace ℝ n) :
    forwardSwitchPolicy πHat K τHat t x =
      if h : t < τHat ∧ t < T then πHat ⟨t, h.2⟩ x else matCLM K x := rfl

lemma forwardSwitchPolicy_of_lt {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) {τHat t : ℕ} (ht : t < τHat) (htT : t < T) (x : EuclideanSpace ℝ n) :
    forwardSwitchPolicy πHat K τHat t x = πHat ⟨t, htT⟩ x := by
  simp [forwardSwitchPolicy, ht, htT]

lemma forwardSwitchPolicy_of_not_lt {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) {τHat t : ℕ} (ht : ¬ t < τHat) (x : EuclideanSpace ℝ n) :
    forwardSwitchPolicy πHat K τHat t x = matCLM K x := by
  simp [forwardSwitchPolicy, ht]

/-- Closed-loop trajectory $\tilde x_t$ under `forwardSwitchPolicy` with disturbance sequence `w`.
-/
noncomputable def switchTraj (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) (τHat : ℕ) (x₀ : EuclideanSpace ℝ n) (w : ℕ → EuclideanSpace ℝ n) :
    ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | t + 1 =>
    let xt := switchTraj A B πHat K τHat x₀ w t
    matCLM A xt + matCLM B (forwardSwitchPolicy πHat K τHat t xt) + w t

@[simp, grind =] lemma switchTraj_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) (τHat : ℕ) (x₀ : EuclideanSpace ℝ n) (w : ℕ → EuclideanSpace ℝ n) :
    switchTraj A B πHat K τHat x₀ w 0 = x₀ := rfl

@[simp, grind =] lemma switchTraj_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) (τHat : ℕ) (x₀ : EuclideanSpace ℝ n) (w : ℕ → EuclideanSpace ℝ n)
    (t : ℕ) :
    switchTraj A B πHat K τHat x₀ w (t + 1) =
      matCLM A (switchTraj A B πHat K τHat x₀ w t) +
        matCLM B (forwardSwitchPolicy πHat K τHat t (switchTraj A B πHat K τHat x₀ w t)) +
        w t := rfl

/-- Prior to $\hat\tau_\infty \le T$, the nominal `switchTraj` agrees with `policyRollout` under
`extendPolicy πHat πExpert`. -/
theorem switchTraj_zero_eq_policyRollout_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (K : Matrix m n ℝ) {τHat : ℕ} (hτHatT : τHat ≤ T) (x₀ : EuclideanSpace ℝ n)
    {t : ℕ} (ht : t ≤ τHat) :
    switchTraj A B πHat K τHat x₀ 0 t =
      policyRollout (fun x u ↦ matCLM A x + matCLM B u) (extendPolicy πHat πExpert) x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht_lt : t < τHat := Nat.lt_of_succ_le ht
    have ht_T : t < T := lt_of_lt_of_le ht_lt hτHatT
    rw [switchTraj_succ, policyRollout_succ, ih ht_lt.le, Pi.zero_apply, add_zero]
    simp [forwardSwitchPolicy, ht_lt, ht_T]

/-- **Deterministic closed-loop invariant and safety theorem for `switchTraj`**:
for any initial state $x_0 \in (\bar{\mathcal{X}}_0 \oplus \Delta) \cap \mathcal{X}$ whose
pre-switch policy errors are bounded by $\varepsilon / \|B\|$ and whose state at $\hat\tau_\infty$
enters $\bar{\mathcal{O}}_\infty$, the closed-loop trajectory $\tilde x_t$ and control
$\tilde\pi_t(\tilde x_t)$ satisfy $\tilde x_t \in \mathcal{X}$ and
$\tilde\pi_t(\tilde x_t) \in \mathcal{U}$ for **all** $t \ge 0$, and
$\tilde x_t \in \bar{\mathcal{O}}_\infty$ for all $t \ge \hat\tau_\infty$. -/
theorem switchTraj_zero_mem_of_stop [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {W Δ : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hΔ : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ)
    (hXb0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff X Δ))
    (hUb0 : (0 : EuclideanSpace ℝ m) ∈ interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    (N : ℕ) {T : ℕ}
    {PiSet : Finset (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    {πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πExpert U Bu)
    {πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    (hPiHat_mem : ∀ t : Fin T, πHat t ∈ PiSet)
    {ε : ℝ} (hε : 0 < ε) (hW_ball : Metric.closedBall (0 : EuclideanSpace ℝ n) ε ⊆ W)
    (hB_pos : 0 < ‖matCLM B‖)
    (hExpert_eq : EqOn πExpert (rmpcPolicy A B Q R Plqr (klqr A B R Plqr)
      (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
      (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ (N + 1))
      ((mpcFeasibleDom A B (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
        (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
          (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ) ∩ X))
    {τHat : ℕ} (hτHatT : τHat ≤ T)
    {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ (mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
      (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ) ∩ X)
    (hbound : ∀ t (ht : t < τHat),
      ‖πExpert (switchTraj A B πHat (klqr A B R Plqr) τHat x₀ 0 t) -
        πHat ⟨t, lt_of_lt_of_le ht hτHatT⟩
          (switchTraj A B πHat (klqr A B R Plqr) τHat x₀ 0 t)‖ ≤ ε / ‖matCLM B‖)
    (hO_stop : switchTraj A B πHat (klqr A B R Plqr) τHat x₀ 0 τHat ∈
      maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) :
    let K := klqr A B R Plqr
    let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ)
    let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let xTilde := switchTraj A B πHat K τHat x₀ 0
    (∀ t : ℕ, xTilde t ∈ X ∧ forwardSwitchPolicy πHat K τHat t (xTilde t) ∈ U) ∧
      (∀ t < τHat, xTilde t ∈ (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) ∧
      (∀ t ≥ τHat, xTilde t ∈ Obar ∧
        xTilde t = matCLM ((A + B * K) ^ (t - τHat)) (xTilde τHat)) := by
  intro K Xbar Ubar Obar xTilde
  obtain ⟨_, _, _, _, hstab_feas⟩ := rmpc_robust_exponential_stability
    hX_cl hX_cv hX_bdd hU_cl hU_cv hU_bdd hΔ_cl hΔ_cv hQ hR hDARE hΔ hXb0 hUb0 N
  let wEff : ℕ → EuclideanSpace ℝ n := fun t ↦
    if ht : t < τHat then
      matCLM B (πHat ⟨t, lt_of_lt_of_le ht hτHatT⟩ (xTilde t) - πExpert (xTilde t))
    else 0
  have hwEff_mem : ∀ t : ℕ, wEff t ∈ W := fun t ↦ by
    apply hW_ball
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [wEff]
    split_ifs with ht
    · calc ‖matCLM B (πHat ⟨t, lt_of_lt_of_le ht hτHatT⟩ (xTilde t) - πExpert (xTilde t))‖
          ≤ ‖matCLM B‖ * ‖πHat ⟨t, lt_of_lt_of_le ht hτHatT⟩ (xTilde t) - πExpert (xTilde t)‖ :=
            (matCLM B).le_opNorm _
        _ = ‖matCLM B‖ * ‖πExpert (xTilde t) - πHat ⟨t, lt_of_lt_of_le ht hτHatT⟩ (xTilde t)‖ := by
            rw [norm_sub_rev]
        _ ≤ ‖matCLM B‖ * (ε / ‖matCLM B‖) :=
            mul_le_mul_of_nonneg_left (hbound t ht) hB_pos.le
        _ = ε := mul_div_cancel₀ ε hB_pos.ne'
    · rw [norm_zero]; exact hε.le
  have hpre_eq : ∀ t ≤ τHat,
      xTilde t = rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x₀ wEff t ∧
      xTilde t ∈ (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X := fun t ↦ by
    induction t with
    | zero => intro _; exact ⟨rfl, hx₀⟩
    | succ t ih =>
      intro ht
      have ht_lt : t < τHat := Nat.lt_of_succ_le ht
      have ht_T : t < T := lt_of_lt_of_le ht_lt hτHatT
      obtain ⟨heq_t, hmem_t⟩ := ih ht_lt.le
      have hstep_eq : xTilde (t + 1) =
          rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x₀ wEff (t + 1) := by
        have hpi_t : forwardSwitchPolicy πHat K τHat t (xTilde t) =
            πHat ⟨t, ht_T⟩ (xTilde t) := by
          simp [forwardSwitchPolicy, ht_lt, ht_T]
        have hw_t : wEff t = matCLM B (πHat ⟨t, ht_T⟩ (xTilde t) - πExpert (xTilde t)) := by
          simp [wEff, ht_lt]
        have hexp_t : πExpert (xTilde t) = rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1)
            (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x₀ wEff t) := by
          rw [← heq_t]; exact hExpert_eq hmem_t
        dsimp only [xTilde]
        rw [switchTraj_succ, rmpcDisturbedTraj_succ]
        change matCLM A (xTilde t) + matCLM B (forwardSwitchPolicy πHat K τHat t (xTilde t)) + 0 =
          matCLM A (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x₀ wEff t) +
            matCLM B (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1)
              (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x₀ wEff t)) + wEff t
        rw [add_zero, hpi_t, hw_t, ← hexp_t, ← heq_t, map_sub]
        abel
      have hmem_succ := ((hstab_feas x₀ hx₀ wEff hwEff_mem).1 (t + 1)).1
      rw [← hstep_eq] at hmem_succ
      exact ⟨hstep_eq, hmem_succ⟩
  have hpost : ∀ k : ℕ,
      xTilde (τHat + k) ∈ Obar ∧
        xTilde (τHat + k) = matCLM ((A + B * K) ^ k) (xTilde τHat) := fun k ↦ by
    induction k with
    | zero => exact ⟨hO_stop, by simp⟩
    | succ k ih =>
      have hnot_lt : ¬ (τHat + k < τHat ∧ τHat + k < T) := by omega
      have hstep : xTilde (τHat + (k + 1)) = matCLM (A + B * K) (xTilde (τHat + k)) := by
        dsimp only [xTilde]
        rw [← Nat.add_assoc, switchTraj_succ]
        change matCLM A (switchTraj A B πHat K τHat x₀ 0 (τHat + k)) +
          matCLM B (forwardSwitchPolicy πHat K τHat (τHat + k)
            (switchTraj A B πHat K τHat x₀ 0 (τHat + k))) + 0 = _
        simp [forwardSwitchPolicy, matCLM_add, matCLM_mul_apply]
      have hpow : xTilde (τHat + (k + 1)) = matCLM ((A + B * K) ^ (k + 1)) (xTilde τHat) := by
        rw [hstep, ih.2, pow_succ', matCLM_mul_apply]
      have hmem : xTilde (τHat + (k + 1)) ∈ Obar := by
        rw [hstep]
        exact ((isGreatest_maxLQRPosInvariant A B K Xbar Ubar).1.2 _ ih.1).1
      exact ⟨hmem, hpow⟩
  refine ⟨fun t ↦ ?_, fun t ht ↦ (hpre_eq t ht.le).2, fun t ht ↦ ?_⟩
  · by_cases ht : t < τHat
    · have ht_T : t < T := lt_of_lt_of_le ht hτHatT
      refine ⟨(hpre_eq t ht.le).2.2, ?_⟩
      simp only [forwardSwitchPolicy, ht, ht_T, and_self, ↓reduceDIte]
      exact hPiSet.2.1 _ (hPiHat_mem ⟨t, ht_T⟩) _
    · push Not at ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨hk_O, _⟩ := hpost k
      have hk0 := hk_O 0
      simp only [pow_zero, matCLM_one, ContinuousLinearMap.coe_id', id_eq] at hk0
      dsimp only [Xbar, Ubar] at hk0
      rw [mem_pontryaginDiff, mem_pontryaginDiff] at hk0
      have hnot_lt : ¬ (τHat + k < τHat ∧ τHat + k < T) := by omega
      refine ⟨hk0.1.1, ?_⟩
      simp only [forwardSwitchPolicy, hnot_lt, ↓reduceDIte]
      exact hk0.2.1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    simpa [Nat.add_sub_cancel_left] using hpost k

end ForwardSwitchAlgorithm

/-! ### Part 3: Bernstein Validation Tail and Theorem  -/

section SwitchStabilityTheorem

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Joint product probability measure over Forward training samples and `T × ℓ` validation
initial states in Algorithm `\ref{forward-switch}`. -/
noncomputable def trainSwitchMeasure (D : Measure (EuclideanSpace ℝ n)) (nS T ℓ : ℕ) :
    Measure ((∀ t : Fin T, Fin (forwardSampleSize nS t) → EuclideanSpace ℝ n) ×
      (Fin T → Fin ℓ → EuclideanSpace ℝ n)) :=
  (forwardTrainMeasure D nS T).prod (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin ℓ ↦ D)

/-- **Validation-to-test Bernstein concentration (`main.tex:769–780`)**:
if `D.real S_Oᶜ > δ` and `ℓ ≥ 10 * L / δ`, then the probability that all `ℓ` i.i.d. draws from `D`
land in `S_O` is at most `exp (-L)`. -/
theorem validation_all_in_Obar_bad_prob_le {E : Type*} [MeasurableSpace E]
    {D : Measure E} [IsProbabilityMeasure D] {S_O : Set E} (hS_O : MeasurableSet S_O)
    {L δ : ℝ} (hL0 : 0 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_ge : 10 * L / δ ≤ (ℓ : ℝ))
    (hp_gt : δ < D.real S_Oᶜ) :
    (Measure.pi fun _ : Fin ℓ ↦ D).real {v : Fin ℓ → E | ∀ i : Fin ℓ, v i ∈ S_O} ≤
      Real.exp (-L) := by
  let μℓ : Measure (Fin ℓ → E) := Measure.pi fun _ : Fin ℓ ↦ D
  let p : ℝ := D.real S_Oᶜ
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]; rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hp_pos : 0 < p := hδ0.trans hp_gt
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hℓ)
  let Z : Fin ℓ → (Fin ℓ → E) → ℝ := fun i v ↦ p - S_Oᶜ.indicator (1 : E → ℝ) (v i)
  have hZ_meas : ∀ i : Fin ℓ, Measurable (Z i) := fun i ↦
    measurable_const.sub ((measurable_const.indicator hS_O.compl).comp (measurable_pi_apply i))
  have hZ_abs : ∀ (i : Fin ℓ) (v : Fin ℓ → E), |Z i v| ≤ 1 := fun i v ↦ by
    dsimp only [Z]
    by_cases hv : v i ∈ S_Oᶜ
    · simp only [hv, indicator_of_mem, Pi.one_apply]
      rw [abs_le]; constructor <;> linarith
    · simp only [hv, not_false_eq_true, indicator_of_notMem, sub_zero]
      rw [abs_of_nonneg hp_pos.le]; exact hp_le1
  have hZ_memLp : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), MemLp (Z i) 2 μℓ := fun i _ ↦
    MemLp.of_bound (hZ_meas i).aestronglyMeasurable 1
      (Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hZ_abs i v)
  have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), μℓ[Z i] = 0 := fun i _ ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin ℓ ↦ D) i
    have hint_ind : ∫ v, S_Oᶜ.indicator (1 : E → ℝ) (v i) ∂μℓ = p := by
      have hm : Measurable (fun x : E ↦ S_Oᶜ.indicator (1 : E → ℝ) x) :=
        measurable_const.indicator hS_O.compl
      calc ∫ v, S_Oᶜ.indicator (1 : E → ℝ) (v i) ∂μℓ
          = ∫ x, S_Oᶜ.indicator (1 : E → ℝ) x ∂(μℓ.map (Function.eval i)) :=
            (integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable).symm
        _ = ∫ x, S_Oᶜ.indicator (1 : E → ℝ) x ∂D := by rw [hmp.map_eq]
        _ = p := integral_indicator_one hS_O.compl
    have hint_c : ∫ _ : Fin ℓ → E, p ∂μℓ = p := by simp [μℓ]
    have h1 : Integrable (fun _ : Fin ℓ → E ↦ p) μℓ := integrable_const p
    have h2 : Integrable (fun v : Fin ℓ → E ↦ S_Oᶜ.indicator (1 : E → ℝ) (v i)) μℓ :=
      Integrable.of_bound ((measurable_const.indicator hS_O.compl).comp
        (measurable_pi_apply i)).aestronglyMeasurable 1 (Eventually.of_forall fun v ↦ by
        by_cases hv : v i ∈ S_Oᶜ <;> simp [hv])
    change ∫ v, (p - S_Oᶜ.indicator (1 : E → ℝ) (v i)) ∂μℓ = 0
    rw [integral_sub h1 h2, hint_c, hint_ind, sub_self]
  have hZ_le1 : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), ∀ᵐ v ∂μℓ, Z i v ≤ 1 := fun i _ ↦
    Eventually.of_forall fun v ↦ (le_abs_self _).trans (hZ_abs i v)
  have hZ_sq : ∀ i : Fin ℓ, ∫ v, (Z i v) ^ 2 ∂μℓ ≤ p := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin ℓ ↦ D) i
    have heq_sq : ∀ x : E, (p - S_Oᶜ.indicator (1 : E → ℝ) x) ^ 2 =
        p ^ 2 + (1 - 2 * p) * S_Oᶜ.indicator (1 : E → ℝ) x := fun x ↦ by
      by_cases hx : x ∈ S_Oᶜ
      · simp [hx]; ring
      · simp [hx]
    have hm : Measurable (fun x : E ↦ (p - S_Oᶜ.indicator (1 : E → ℝ) x) ^ 2) :=
      (measurable_const.sub (measurable_const.indicator hS_O.compl)).pow_const 2
    have hint_sq : ∫ v, (Z i v) ^ 2 ∂μℓ = p * (1 - p) := by
      dsimp only [Z, μℓ]
      have hmap_int : ∫ x, (p - S_Oᶜ.indicator (1 : E → ℝ) x) ^ 2 ∂
          ((Measure.pi fun _ : Fin ℓ ↦ D).map (Function.eval i)) =
          ∫ v, (p - S_Oᶜ.indicator (1 : E → ℝ) (v i)) ^ 2 ∂(Measure.pi fun _ : Fin ℓ ↦ D) :=
        integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
      rw [← hmap_int, hmp.map_eq]
      simp_rw [heq_sq]
      have h2 : Integrable (fun x : E ↦ (1 - 2 * p) * S_Oᶜ.indicator (1 : E → ℝ) x) D :=
        ((integrable_const (1 : ℝ)).indicator hS_O.compl).const_mul _
      rw [integral_add (integrable_const _) h2, integral_const, integral_const_mul,
        integral_indicator_one hS_O.compl]
      simp only [probReal_univ, smul_eq_mul]
      change 1 * p ^ 2 + (1 - 2 * p) * p = p * (1 - p)
      ring
    rw [hint_sq]
    nlinarith
  have h_indep : iIndepFun Z μℓ :=
    ProbabilityTheory.iIndepFun_pi fun i ↦
      (measurable_const.sub (measurable_const.indicator hS_O.compl)).aemeasurable
  rcases hL0.eq_or_lt with rfl | hL_pos
  · rw [neg_zero, Real.exp_zero, measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · let εB : ℝ := Real.sqrt (2 * (ℓ : ℝ) * p * L) + 2 * L / 3
    have hεB_nn : 0 ≤ εB := by dsimp [εB]; positivity
    have h10L : 10 * L ≤ (ℓ : ℝ) * p := by
      have hdiv : 10 * L / p ≤ (ℓ : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity) hδ0 hp_gt.le).trans hℓ_ge
      rwa [div_le_iff₀ hp_pos] at hdiv
    have hεB_le : εB ≤ (ℓ : ℝ) * p := by
      have hsqrt_le : Real.sqrt (2 * (ℓ : ℝ) * p * L) ≤ (1 / 2) * ((ℓ : ℝ) * p) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_pos hℓ_pos hp_pos]
      dsimp [εB]; linarith
    have hsub : {v : Fin ℓ → E | ∀ i : Fin ℓ, v i ∈ S_O} ⊆
        {v : Fin ℓ → E | εB ≤ ∑ i : Fin ℓ, Z i v} := fun v hv ↦ by
      have hsum : ∑ i : Fin ℓ, Z i v = (ℓ : ℝ) * p := by
        have hterm : ∀ i : Fin ℓ, Z i v = p := fun i ↦ by
          have hnot : v i ∉ S_Oᶜ := not_not.mpr (hv i)
          simp [Z, hnot]
        simp [hterm]
      rw [Set.mem_ofPred_eq, hsum]; exact hεB_le
    have hbern := h_indep.measureReal_sum_ge_le_of_ae_le hZ_memLp hZ_mean hZ_le1 hεB_nn
    let vVar := ∑ i : Fin ℓ, ∫ v, (Z i v) ^ 2 ∂μℓ
    have hvVar_nn : 0 ≤ vVar :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hvVar_le : vVar ≤ (ℓ : ℝ) * p := by
      calc vVar ≤ ∑ _ : Fin ℓ, p := Finset.sum_le_sum fun i _ ↦ hZ_sq i
        _ = (ℓ : ℝ) * p := by simp
    have hden_pos : 0 < 2 * (vVar + 1 * εB / 3) := by
      have hsqrt_pos : 0 < Real.sqrt (2 * (ℓ : ℝ) * p * L) :=
        Real.sqrt_pos.mpr (by positivity)
      dsimp [εB]; linarith
    have hL_le : L ≤ εB ^ 2 / (2 * (vVar + 1 * εB / 3)) := by
      rw [le_div_iff₀ hden_pos]
      have hsq : Real.sqrt (2 * (ℓ : ℝ) * p * L) ^ 2 = 2 * (ℓ : ℝ) * p * L :=
        Real.sq_sqrt (by positivity)
      calc L * (2 * (vVar + 1 * εB / 3))
          ≤ L * (2 * ((ℓ : ℝ) * p + 1 * εB / 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
        _ = 2 * (ℓ : ℝ) * p * L + (2 / 3) * L * Real.sqrt (2 * (ℓ : ℝ) * p * L) +
              4 * L ^ 2 / 9 := by dsimp [εB]; ring
        _ ≤ Real.sqrt (2 * (ℓ : ℝ) * p * L) ^ 2 +
              2 * (2 / 3) * L * Real.sqrt (2 * (ℓ : ℝ) * p * L) + (2 * L / 3) ^ 2 := by
            have : 0 ≤ L * Real.sqrt (2 * (ℓ : ℝ) * p * L) :=
              mul_nonneg hL_pos.le (Real.sqrt_nonneg _)
            linarith
        _ = εB ^ 2 := by dsimp [εB]; ring
    exact (measureReal_mono hsub).trans (hbern.trans (Real.exp_le_exp.mpr (by
      rw [neg_div]; exact neg_le_neg hL_le)))

private lemma measurable_joint_policyRollout_extendPolicy
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {F : α → β → α} (hF : Measurable (fun q : α × β ↦ F q.1 q.2))
    {T : ℕ} {πHat : Ω → Fin T → α → β}
    (hπHat : ∀ t : Fin T, Measurable (fun q : Ω × α ↦ πHat q.1 t q.2))
    {πExp : α → β} (hπExp : Measurable πExp) (k : ℕ) :
    Measurable (fun q : Ω × α ↦ policyRollout F (extendPolicy (πHat q.1) πExp) q.2 k) := by
  induction k with
  | zero => exact measurable_snd
  | succ k ih =>
    by_cases hk : k < T
    · have heq :
          (fun q : Ω × α ↦ policyRollout F (extendPolicy (πHat q.1) πExp) q.2 (k + 1)) =
          fun q ↦ F (policyRollout F (extendPolicy (πHat q.1) πExp) q.2 k)
            (πHat q.1 ⟨k, hk⟩ (policyRollout F (extendPolicy (πHat q.1) πExp) q.2 k)) :=
        funext fun q ↦ by simp [policyRollout_succ, extendPolicy_of_lt _ _ hk]
      rw [heq]
      exact hF.comp (ih.prodMk ((hπHat ⟨k, hk⟩).comp (measurable_fst.prodMk ih)))
    · have heq :
          (fun q : Ω × α ↦ policyRollout F (extendPolicy (πHat q.1) πExp) q.2 (k + 1)) =
          fun q ↦ F (policyRollout F (extendPolicy (πHat q.1) πExp) q.2 k)
            (πExp (policyRollout F (extendPolicy (πHat q.1) πExp) q.2 k)) :=
        funext fun q ↦ by simp [policyRollout_succ, extendPolicy_def, hk]
      rw [heq]
      exact hF.comp (ih.prodMk (hπExp.comp ih))

private lemma measurableSet_valThresh {α : Type*} [MeasurableSpace α] {T ℓ : ℕ}
    {S : Fin T → Set α} (hS : ∀ s : Fin T, MeasurableSet (S s)) (p : Fin T → ℝ) (c : ℝ) :
    MeasurableSet {ξ : Fin T → Fin ℓ → α | ∀ s : Fin T, (∀ i : Fin ℓ, ξ s i ∈ S s) → c ≤ p s} := by
  have heq :
      {ξ : Fin T → Fin ℓ → α | ∀ s : Fin T, (∀ i : Fin ℓ, ξ s i ∈ S s) → c ≤ p s} =
      ⋂ s : Fin T, ((⋂ i : Fin ℓ, {ξ | ξ s i ∈ S s})ᶜ ∪ {ξ | c ≤ p s}) := by
    ext ξ
    simp only [mem_iInter, mem_union, mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or, not_forall]
  rw [heq]
  refine MeasurableSet.iInter fun s ↦ MeasurableSet.union ?_ (MeasurableSet.const _)
  exact (MeasurableSet.iInter fun i ↦
    (hS s).preimage ((measurable_pi_apply i).comp (measurable_pi_apply s))).compl

private lemma prob_valThresh_ge {α : Type*} [MeasurableSpace α]
    {D : Measure α} [IsProbabilityMeasure D] {T ℓ : ℕ} (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hℓ_ge : 10 * Real.log ((T : ℝ) / δ) / δ ≤ (ℓ : ℝ))
    {S : Fin T → Set α} (hS : ∀ s : Fin T, MeasurableSet (S s)) :
    1 - δ ≤ (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin ℓ ↦ D).real
      {ξ : Fin T → Fin ℓ → α | ∀ s : Fin T, (∀ i : Fin ℓ, ξ s i ∈ S s) → 1 - δ ≤ D.real (S s)} := by
  let μVal : Measure (Fin T → Fin ℓ → α) :=
    Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin ℓ ↦ D
  let μℓ : Measure (Fin ℓ → α) := Measure.pi fun _ : Fin ℓ ↦ D
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  have hE_m := measurableSet_valThresh (ℓ := ℓ) hS (fun s ↦ D.real (S s)) (1 - δ)
  let badS : Fin T → Set (Fin T → Fin ℓ → α) := fun s ↦
    if 1 - δ ≤ D.real (S s) then ∅ else {ξ | ∀ i : Fin ℓ, ξ s i ∈ S s}
  have hsub : {ξ : Fin T → Fin ℓ → α |
      ∀ s : Fin T, (∀ i : Fin ℓ, ξ s i ∈ S s) → 1 - δ ≤ D.real (S s)}ᶜ ⊆
      ⋃ s : Fin T, badS s := fun ξ hξ ↦ by
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hξ
    rcases hξ with ⟨s, hs1, hs2⟩
    refine mem_iUnion.mpr ⟨s, ?_⟩
    simp only [badS, hs2, ↓reduceIte, Set.mem_ofPred_eq]
    exact hs1
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) / δ) := by
    apply Real.log_nonneg; rw [one_le_div hδ0]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith only [hδ1, hT1]
  have hsum_le : μVal.real {ξ : Fin T → Fin ℓ → α |
      ∀ s : Fin T, (∀ i : Fin ℓ, ξ s i ∈ S s) → 1 - δ ≤ D.real (S s)}ᶜ ≤ δ := by
    calc μVal.real _ᶜ
        ≤ μVal.real (⋃ s : Fin T, badS s) := measureReal_mono hsub
      _ ≤ ∑ s : Fin T, μVal.real (badS s) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin T, δ / (T : ℝ) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          dsimp only [badS]
          split_ifs with hgood
          · simp only [measureReal_empty]; positivity
          · push Not at hgood
            have hp_gt : δ < D.real (S s)ᶜ := by
              have hc := probReal_compl_eq_one_sub (μ := D) (hS s)
              linarith only [hgood, hc]
            have hbern := validation_all_in_Obar_bad_prob_le (hS s) hlog_nn hδ0 hδ1 hℓ hℓ_ge hp_gt
            have hmp := MeasureTheory.measurePreserving_eval
              (fun _ : Fin T ↦ Measure.pi fun _ : Fin ℓ ↦ D) s
            have hset_m : MeasurableSet {v : Fin ℓ → α | ∀ i : Fin ℓ, v i ∈ S s} := by
              have heq : {v : Fin ℓ → α | ∀ i : Fin ℓ, v i ∈ S s} =
                  ⋂ i : Fin ℓ, {v | v i ∈ S s} := by
                ext v; simp only [mem_iInter, Set.mem_ofPred_eq]
              rw [heq]; exact MeasurableSet.iInter fun i ↦ (hS s).preimage (measurable_pi_apply i)
            have hpre : (Function.eval s) ⁻¹' {v : Fin ℓ → α | ∀ i : Fin ℓ, v i ∈ S s} =
                {ξ : Fin T → Fin ℓ → α | ∀ i : Fin ℓ, ξ s i ∈ S s} := rfl
            have heq_m : μVal.real {ξ : Fin T → Fin ℓ → α | ∀ i : Fin ℓ, ξ s i ∈ S s} =
                μℓ.real {v : Fin ℓ → α | ∀ i : Fin ℓ, v i ∈ S s} := by
              rw [measureReal_def, measureReal_def, ← hpre,
                hmp.measure_preimage hset_m.nullMeasurableSet]
            rw [heq_m]
            refine hbern.trans_eq ?_
            rw [Real.exp_neg, Real.exp_log (div_pos hT_pos hδ0), inv_div]
      _ = δ := by simp [mul_div_cancel₀ δ hT_pos.ne']
  rw [probReal_compl_eq_one_sub (μ := μVal) hE_m] at hsum_le
  linarith only [hsum_le]

private def switchGoodEventAbs {Ω α β : Type*} [MeasurableSpace α] [NormedAddCommGroup β]
    (D : Measure α) (F_nom : α → β → α)
    (ℰ₁ : Set Ω) (Obar S : Set α) (πExpert : α → β) {T : ℕ} (ℓ : ℕ)
    (πHat : Ω → Fin T → α → β) (δ thr : ℝ) (sStar : Fin T) :
    Set (Ω × (Fin T → Fin ℓ → α)) :=
  {p | p.1 ∈ ℰ₁ ∧
    (∀ i : Fin ℓ,
      p.2 sStar i ∈ S ∧ ∀ t : Fin T,
        ‖πExpert (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) (p.2 sStar i) t.1) -
          πHat p.1 t (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) (p.2 sStar i) t.1)‖ ≤
          thr) ∧
    (∀ s : Fin T,
      (∀ i : Fin ℓ,
        policyRollout F_nom (extendPolicy (πHat p.1) πExpert) (p.2 s i) (s.1 + 1) ∈ Obar) →
      1 - δ ≤ D.real {x₀ |
        policyRollout F_nom (extendPolicy (πHat p.1) πExpert) x₀ (s.1 + 1) ∈ Obar})}

private lemma measurableSet_switchGoodEventAbs_and_prob
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β]
    {μTr : Measure Ω} [IsProbabilityMeasure μTr] {D : Measure α} [IsProbabilityMeasure D]
    {F_nom : α → β → α} (hF_meas : Measurable (fun q : α × β ↦ F_nom q.1 q.2))
    {δ thr : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ℰ₁ : Set Ω} (hℰ₁_meas : MeasurableSet ℰ₁) (hℰ₁_prob : 1 - δ ≤ μTr.real ℰ₁)
    {Obar S : Set α} (hOb_meas : MeasurableSet Obar)
    (hS_meas : MeasurableSet S) (hD_S : ∀ᵐ x₀ ∂D, x₀ ∈ S)
    {πExpert : α → β} (hExp_meas : Measurable πExpert)
    {T ℓ : ℕ} (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ)
    {πHat : Ω → Fin T → α → β}
    (hπHat_meas : ∀ t : Fin T, Measurable (fun q : Ω × α ↦ πHat q.1 t q.2))
    (herr_markov : ∀ ω ∈ ℰ₁, 1 - δ / (ℓ : ℝ) ≤ D.real {x₀ | ∀ t : Fin T,
      ‖πExpert (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1) -
        πHat ω t (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1)‖ ≤ thr})
    (hℓ_ge : 10 * Real.log ((T : ℝ) / δ) / δ ≤ (ℓ : ℝ))
    (sStar : Fin T) :
    let μVal : Measure (Fin T → Fin ℓ → α) :=
      Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin ℓ ↦ D
    MeasurableSet (switchGoodEventAbs D F_nom ℰ₁ Obar S πExpert ℓ πHat δ thr sStar) ∧
      1 - 3 * δ ≤ (μTr.prod μVal).real
        (switchGoodEventAbs D F_nom ℰ₁ Obar S πExpert ℓ πHat δ thr sStar) := by
  intro μVal
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hℓ)
  let roll : Ω → Fin T → α → α := fun ω s x₀ ↦
    policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ (s.1 + 1)
  have hroll_joint_meas : ∀ k : ℕ,
      Measurable (fun q : Ω × α ↦
        policyRollout F_nom (extendPolicy (πHat q.1) πExpert) q.2 k) :=
    measurable_joint_policyRollout_extendPolicy hF_meas hπHat_meas hExp_meas
  let errGood : Ω → Set α := fun ω ↦
    {x₀ | x₀ ∈ S ∧ ∀ t : Fin T,
      ‖πExpert (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1) -
        πHat ω t (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1)‖ ≤ thr}
  have herr_joint_meas : MeasurableSet {q : Ω × α | q.2 ∈ errGood q.1} := by
    have heq : {q : Ω × α | q.2 ∈ errGood q.1} =
        {q | q.2 ∈ S} ∩ ⋂ t : Fin T,
          {q | ‖πExpert (policyRollout F_nom (extendPolicy (πHat q.1) πExpert) q.2 t.1) -
            πHat q.1 t (policyRollout F_nom (extendPolicy (πHat q.1) πExpert) q.2 t.1)‖ ≤ thr} := by
      ext q; simp [errGood]
    rw [heq]
    refine (hS_meas.preimage measurable_snd).inter (MeasurableSet.iInter fun t ↦ ?_)
    have hnorm_m := ((hExp_meas.comp (hroll_joint_meas t.1)).sub
      ((hπHat_meas t).comp (measurable_fst.prodMk (hroll_joint_meas t.1)))).norm
    exact measurableSet_le hnorm_m measurable_const
  have herrGood_prob : ∀ ω ∈ ℰ₁, 1 - δ / (ℓ : ℝ) ≤ D.real (errGood ω) := fun ω hω ↦ by
    let E_pol := {x₀ : α | ∀ t : Fin T,
      ‖πExpert (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1) -
        πHat ω t (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1)‖ ≤ thr}
    have hsub : E_pol ∩ S ⊆ errGood ω := fun _ ⟨hx_p, hx_S⟩ ↦ ⟨hx_S, hx_p⟩
    have hS_ae : D Sᶜ = 0 := ae_iff.mp hD_S
    have hE_prob : 1 - δ / (ℓ : ℝ) ≤ D.real E_pol := herr_markov ω hω
    have heq_m : D.real (E_pol ∩ S) = D.real E_pol := by
      rw [measureReal_def, measureReal_def]
      congr 1
      have hdiff0 : D (E_pol \ S) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl (s := E_pol) (t := S)) hS_ae
      have hadd := MeasureTheory.measure_inter_add_sdiff E_pol hS_meas (μ := D)
      rw [hdiff0, add_zero] at hadd
      exact hadd
    exact (heq_m ▸ hE_prob).trans (measureReal_mono hsub)
  let ℰ₂ : Ω → Set (Fin T → Fin ℓ → α) := fun ω ↦ {ξ | ∀ i : Fin ℓ, ξ sStar i ∈ errGood ω}
  let ObarSet : Ω → Fin T → Set α := fun ω s ↦ {x₀ | roll ω s x₀ ∈ Obar}
  let ℰ₃ : Ω → Set (Fin T → Fin ℓ → α) := fun ω ↦
    {ξ | ∀ s : Fin T, (∀ i : Fin ℓ, ξ s i ∈ ObarSet ω s) → 1 - δ ≤ D.real (ObarSet ω s)}
  let ℰbar : Set (Ω × (Fin T → Fin ℓ → α)) := {p | p.1 ∈ ℰ₁ ∧ p.2 ∈ ℰ₂ p.1 ∩ ℰ₃ p.1}
  have hℰbar_eq :
      switchGoodEventAbs D F_nom ℰ₁ Obar S πExpert ℓ πHat δ thr sStar = ℰbar := by
    dsimp only [switchGoodEventAbs, ℰbar, ℰ₂, ℰ₃, ObarSet, roll, errGood]
    rfl
  rw [hℰbar_eq]
  have hA_Obar_meas : ∀ s : Fin T, MeasurableSet {q : Ω × α | roll q.1 s q.2 ∈ Obar} := fun s ↦
    hOb_meas.preimage (hroll_joint_meas (s.1 + 1))
  have hℰbar_meas : MeasurableSet ℰbar := by
    have heq : ℰbar =
        {p | p.1 ∈ ℰ₁} ∩
        (⋂ i : Fin ℓ, {p | (p.1, p.2 sStar i) ∈ {q : Ω × α | q.2 ∈ errGood q.1}}) ∩
        (⋂ s : Fin T,
          ((⋂ i : Fin ℓ, {p | (p.1, p.2 s i) ∈ {q : Ω × α | roll q.1 s q.2 ∈ Obar}})ᶜ ∪
            {p | 1 - δ ≤ D.real {x₀ | roll p.1 s x₀ ∈ Obar}})) := by
      ext ⟨ω, ξ⟩
      simp only [ℰbar, ℰ₂, ℰ₃, ObarSet, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        Set.mem_ofPred_eq, imp_iff_not_or, not_forall, and_assoc]
    rw [heq]
    refine ((hℰ₁_meas.preimage measurable_fst).inter
      (MeasurableSet.iInter fun i ↦ herr_joint_meas.preimage
        (measurable_fst.prodMk ((measurable_pi_apply i).comp
          ((measurable_pi_apply sStar).comp measurable_snd))))).inter
      (MeasurableSet.iInter fun s ↦ MeasurableSet.union ?_ ?_)
    · refine (MeasurableSet.iInter fun i ↦ (hA_Obar_meas s).preimage
        (measurable_fst.prodMk ((measurable_pi_apply i).comp
          ((measurable_pi_apply s).comp measurable_snd)))).compl
    · have hind_m : Measurable (fun q : Ω × α ↦
          {q : Ω × α | roll q.1 s q.2 ∈ Obar}.indicator (fun _ ↦ (1 : ℝ)) q) :=
        measurable_const.indicator (hA_Obar_meas s)
      have hpO_meas : Measurable (fun ω ↦ D.real {x₀ | roll ω s x₀ ∈ Obar}) := by
        have heq_int : (fun ω ↦ D.real {x₀ | roll ω s x₀ ∈ Obar}) =
            fun ω ↦ ∫ x₀,
              {q : Ω × α | roll q.1 s q.2 ∈ Obar}.indicator (fun _ ↦ (1 : ℝ)) (ω, x₀) ∂D := by
          ext ω
          have hs_eq : {x₀ | roll ω s x₀ ∈ Obar} =
              Prod.mk ω ⁻¹' {q : Ω × α | roll q.1 s q.2 ∈ Obar} := rfl
          rw [hs_eq, ← integral_indicator_one ((hA_Obar_meas s).preimage measurable_prodMk_left)]
          rfl
        rw [heq_int]
        exact hind_m.stronglyMeasurable.integral_prod_right'.measurable
      exact measurableSet_le measurable_const (hpO_meas.comp measurable_fst)
  have hℰ₂_prob : ∀ ω ∈ ℰ₁, 1 - δ ≤ μVal.real (ℰ₂ ω) := fun ω hω ↦ by
    have herr_m : MeasurableSet (errGood ω) := herr_joint_meas.preimage measurable_prodMk_left
    have hℰ₂_m : MeasurableSet (ℰ₂ ω) := by
      have heq : ℰ₂ ω = ⋂ i : Fin ℓ, {ξ | ξ sStar i ∈ errGood ω} := by ext ξ; simp [ℰ₂]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        herr_m.preimage ((measurable_pi_apply i).comp (measurable_pi_apply sStar))
    have hcompl : (ℰ₂ ω)ᶜ = ⋃ i : Fin ℓ, {ξ : Fin T → Fin ℓ → α | ξ sStar i ∈ (errGood ω)ᶜ} := by
      ext ξ; simp [ℰ₂]
    have hgood := herrGood_prob ω hω
    have hsum_le : μVal.real (ℰ₂ ω)ᶜ ≤ δ := by
      rw [hcompl]
      calc μVal.real (⋃ i : Fin ℓ, {ξ : Fin T → Fin ℓ → α | ξ sStar i ∈ (errGood ω)ᶜ})
          ≤ ∑ i : Fin ℓ, μVal.real {ξ : Fin T → Fin ℓ → α | ξ sStar i ∈ (errGood ω)ᶜ} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin ℓ, δ / (ℓ : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin ℓ ↦ D) i).comp
              (MeasureTheory.measurePreserving_eval
                (fun _ : Fin T ↦ Measure.pi fun _ : Fin ℓ ↦ D) sStar)
            have hpre : (Function.eval i ∘ Function.eval sStar) ⁻¹' (errGood ω)ᶜ =
                {ξ : Fin T → Fin ℓ → α | ξ sStar i ∈ (errGood ω)ᶜ} := rfl
            have heq_m : μVal.real {ξ : Fin T → Fin ℓ → α | ξ sStar i ∈ (errGood ω)ᶜ} =
                D.real (errGood ω)ᶜ := by
              rw [measureReal_def, measureReal_def, ← hpre,
                hmp.measure_preimage herr_m.compl.nullMeasurableSet]
            rw [heq_m, probReal_compl_eq_one_sub (μ := D) herr_m]
            generalize D.real (errGood ω) = pErr at hgood ⊢
            linarith only [hgood]
        _ = δ := by simp [mul_div_cancel₀ δ hℓ_pos.ne']
    rw [probReal_compl_eq_one_sub (μ := μVal) hℰ₂_m] at hsum_le
    generalize μVal.real (ℰ₂ ω) = pE₂ at hsum_le ⊢
    linarith only [hsum_le]
  have hℰ₃_prob : ∀ ω : Ω, 1 - δ ≤ μVal.real (ℰ₃ ω) := fun ω ↦
    prob_valThresh_ge (ℓ := ℓ) hT hℓ hδ0 hδ1 hℓ_ge fun s ↦
      (hA_Obar_meas s).preimage measurable_prodMk_left
  refine ⟨hℰbar_meas, ?_⟩
  by_cases h12 : 1 - 2 * δ ≤ 0
  · exact (by linarith only [h12, hδ0] : 1 - 3 * δ ≤ 0).trans measureReal_nonneg
  · push Not at h12
    have hslice : ∀ ω ∈ ℰ₁, ENNReal.ofReal (1 - 2 * δ) ≤ μVal (Prod.mk ω ⁻¹' ℰbar) := by
      intro ω hω
      have hsub : ℰ₂ ω ∩ ℰ₃ ω ⊆ Prod.mk ω ⁻¹' ℰbar := fun ξ hξ ↦ ⟨hω, hξ⟩
      have h1 := hℰ₂_prob ω hω
      have h2 := hℰ₃_prob ω
      have h_inter : 1 - 2 * δ ≤ μVal.real (ℰ₂ ω ∩ ℰ₃ ω) := by
        have hunion : μVal.real ((ℰ₂ ω)ᶜ ∪ (ℰ₃ ω)ᶜ) ≤ μVal.real (ℰ₂ ω)ᶜ + μVal.real (ℰ₃ ω)ᶜ :=
          measureReal_union_le _ _
        have herr_m : MeasurableSet (errGood ω) := herr_joint_meas.preimage measurable_prodMk_left
        have hℰ₂_m : MeasurableSet (ℰ₂ ω) := by
          have heq : ℰ₂ ω = ⋂ i : Fin ℓ, {ξ | ξ sStar i ∈ errGood ω} := by ext ξ; simp [ℰ₂]
          rw [heq]
          exact MeasurableSet.iInter fun i ↦
            herr_m.preimage ((measurable_pi_apply i).comp (measurable_pi_apply sStar))
        have hO_m : ∀ s : Fin T, MeasurableSet (ObarSet ω s) := fun s ↦
          (hA_Obar_meas s).preimage measurable_prodMk_left
        have hℰ₃_m : MeasurableSet (ℰ₃ ω) :=
          measurableSet_valThresh (ℓ := ℓ) hO_m (fun s ↦ D.real (ObarSet ω s)) (1 - δ)
        rw [← compl_inter, probReal_compl_eq_one_sub (μ := μVal) (hℰ₂_m.inter hℰ₃_m),
          probReal_compl_eq_one_sub (μ := μVal) hℰ₂_m,
          probReal_compl_eq_one_sub (μ := μVal) hℰ₃_m] at hunion
        generalize μVal.real (ℰ₂ ω) = p2 at h1 hunion
        generalize μVal.real (ℰ₃ ω) = p3 at h2 hunion
        generalize μVal.real (ℰ₂ ω ∩ ℰ₃ ω) = p23 at hunion ⊢
        linarith only [h1, h2, hunion]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μVal _)]
      exact ENNReal.ofReal_le_ofReal (h_inter.trans (measureReal_mono hsub))
    have hlint : ENNReal.ofReal (1 - 2 * δ) * μTr ℰ₁ ≤ (μTr.prod μVal) ℰbar := by
      rw [Measure.prod_apply hℰbar_meas]
      calc ENNReal.ofReal (1 - 2 * δ) * μTr ℰ₁
          = ∫⁻ _ in ℰ₁, ENNReal.ofReal (1 - 2 * δ) ∂μTr := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in ℰ₁, μVal (Prod.mk ω ⁻¹' ℰbar) ∂μTr :=
            setLIntegral_mono' hℰ₁_meas hslice
        _ ≤ ∫⁻ ω, μVal (Prod.mk ω ⁻¹' ℰbar) ∂μTr :=
            setLIntegral_le_lintegral ℰ₁ _
    have hreal : (1 - 2 * δ) * μTr.real ℰ₁ ≤ (μTr.prod μVal).real ℰbar := by
      have htop : (μTr.prod μVal) ℰbar ≠ ⊤ := measure_ne_top _ _
      have hto := ENNReal.toReal_mono htop hlint
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h12.le] at hto
    have hprod_ge : (1 - 2 * δ) * (1 - δ) ≤ (1 - 2 * δ) * μTr.real ℰ₁ :=
      mul_le_mul_of_nonneg_left hℰ₁_prob h12.le
    nlinarith [sq_nonneg δ]

private lemma switchGoodEventAbs_spec
    [DecidableEq n] [DecidableEq m]
    {Ω : Type*} {D : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure D]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {W Δ : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hΔ : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ)
    (hXb0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff X Δ))
    (hUb0 : (0 : EuclideanSpace ℝ m) ∈ interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    (N : ℕ) {S : Set (EuclideanSpace ℝ n)}
    (hS_sub : S ⊆ (mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)) (maxLQRPosInvariant A B (klqr A B R Plqr)
      (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ) ∩ X)
    {PiSet : Finset (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    {πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πExpert U Bu)
    (hExpert_eq : EqOn πExpert (rmpcPolicy A B Q R Plqr (klqr A B R Plqr)
      (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
      (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ (N + 1))
      ((mpcFeasibleDom A B (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
        (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
          (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ) ∩ X))
    {T ℓ : ℕ} (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ)
    {πHat : Ω → Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    (hπHat_mem : ∀ ω : Ω, ∀ t : Fin T, πHat ω t ∈ PiSet)
    {ℰ₁ : Set Ω} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hW_ball : Metric.closedBall (0 : EuclideanSpace ℝ n) ε ⊆ W)
    (hB_pos : 0 < ‖matCLM B‖)
    {τStar : ℕ} (hτStar_pos : 1 ≤ τStar) (hτStar_T : τStar ≤ T)
    (hτStar_spec : ∀ xInit ∈ S, ∀ w : ℕ → EuclideanSpace ℝ n, (∀ t, w t ∈ W) →
      ∀ t ≥ τStar,
        rmpcDisturbedTraj A B Q R Plqr (klqr A B R Plqr) (pontryaginDiff X Δ)
          (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
          (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
            (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ (N + 1) xInit w t ∈
        maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
          (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    {p : Ω × (Fin T → Fin ℓ → EuclideanSpace ℝ n)}
    (hp : p ∈ switchGoodEventAbs D (fun x u ↦ matCLM A x + matCLM B u) ℰ₁
      (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
      S πExpert ℓ πHat δ (ε / ‖matCLM B‖) ⟨τStar - 1, by omega⟩)
    (herr_raw :
      let F_nom : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n :=
        fun x u ↦ matCLM A x + matCLM B u
      1 - δ / (ℓ : ℝ) ≤ D.real {x₀ | x₀ ∈ S ∧ ∀ t : Fin T,
        ‖πExpert (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) x₀ t.1) -
          πHat p.1 t (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) x₀ t.1)‖ ≤
          ε / ‖matCLM B‖}) :
    let K := klqr A B R Plqr
    let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ)
    let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let F_nom : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n :=
      fun x u ↦ matCLM A x + matCLM B u
    let τHat := switchStopTime F_nom πExpert Obar (πHat p.1) p.2
    let xTilde := switchTraj A B (πHat p.1) K τHat
    1 ≤ τHat ∧ τHat ≤ τStar ∧
    1 - δ ≤ D.real {x₀ | xTilde x₀ 0 τHat ∈ Obar} ∧
    1 - δ ≤ D.real {x₀ | ∀ t (ht : t < τHat),
      ‖πExpert (xTilde x₀ 0 t) -
        πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
          (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖} ∧
    ∀ x₀ ∈ S, xTilde x₀ 0 τHat ∈ Obar →
      (∀ t (ht : t < τHat),
        ‖πExpert (xTilde x₀ 0 t) -
          πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
            (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖) →
      (∀ t : ℕ, xTilde x₀ 0 t ∈ X ∧
        forwardSwitchPolicy (πHat p.1) K τHat t (xTilde x₀ 0 t) ∈ U) ∧
      (∀ t < τHat, xTilde x₀ 0 t ∈ (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) ∧
      (∀ t (ht : t < τHat),
        ‖rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (xTilde x₀ 0 t) -
          πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
            (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖) ∧
      (∀ t ≥ τHat, xTilde x₀ 0 t ∈ Obar) := by
  intro K Xbar Ubar Obar F_nom τHat xTilde
  obtain ⟨_, -, _, -, hstab_feas⟩ := rmpc_robust_exponential_stability
    hX_cl hX_cv hX_bdd hU_cl hU_cv hU_bdd hΔ_cl hΔ_cv hQ hR hDARE hΔ hXb0 hUb0 N
  let ω := p.1
  let ξ := p.2
  have hp' : ω ∈ ℰ₁ ∧
      (∀ i : Fin ℓ,
        ξ ⟨τStar - 1, by omega⟩ i ∈ S ∧ ∀ t : Fin T,
          ‖πExpert (policyRollout F_nom (extendPolicy (πHat ω) πExpert)
              (ξ ⟨τStar - 1, by omega⟩ i) t.1) -
            πHat ω t (policyRollout F_nom (extendPolicy (πHat ω) πExpert)
              (ξ ⟨τStar - 1, by omega⟩ i) t.1)‖ ≤ ε / ‖matCLM B‖) ∧
      (∀ s : Fin T,
        (∀ i : Fin ℓ,
          policyRollout F_nom (extendPolicy (πHat ω) πExpert) (ξ s i) (s.1 + 1) ∈ Obar) →
        1 - δ ≤ D.real {x₀ |
          policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ (s.1 + 1) ∈ Obar}) := hp
  obtain ⟨_, hξ₂, hξ₃⟩ := hp'
  let sStar : Fin T := ⟨τStar - 1, by omega⟩
  have hsStar_val : sStar.1 + 1 = τStar := Nat.sub_add_cancel hτStar_pos
  have hτHat_ge1 : 1 ≤ τHat := one_le_switchStopTime hT F_nom πExpert Obar (πHat ω) ξ
  have hτHat_leT : τHat ≤ T := switchStopTime_le_T F_nom πExpert Obar (πHat ω) ξ
  have hstage_star : switchStageCond F_nom πExpert Obar (πHat ω) ξ sStar := by
    intro i
    obtain ⟨hi_S, hi_err⟩ := hξ₂ i
    let xHat_i := policyRollout F_nom (extendPolicy (πHat ω) πExpert) (ξ sStar i)
    let w_i : ℕ → EuclideanSpace ℝ n := fun t ↦
      if ht : t < T then matCLM B (πHat ω ⟨t, ht⟩ (xHat_i t) - πExpert (xHat_i t)) else 0
    have hw_mem : ∀ t : ℕ, w_i t ∈ W := fun t ↦ by
      apply hW_ball
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [w_i]
      split_ifs with ht
      · calc ‖matCLM B (πHat ω ⟨t, ht⟩ (xHat_i t) - πExpert (xHat_i t))‖
            ≤ ‖matCLM B‖ * ‖πHat ω ⟨t, ht⟩ (xHat_i t) - πExpert (xHat_i t)‖ :=
              (matCLM B).le_opNorm _
          _ = ‖matCLM B‖ * ‖πExpert (xHat_i t) - πHat ω ⟨t, ht⟩ (xHat_i t)‖ := by
              rw [norm_sub_rev]
          _ ≤ ‖matCLM B‖ * (ε / ‖matCLM B‖) :=
              mul_le_mul_of_nonneg_left (hi_err ⟨t, ht⟩) hB_pos.le
          _ = ε := mul_div_cancel₀ ε hB_pos.ne'
      · rw [norm_zero]; exact hε0.le
    have hroll_eq : ∀ t ≤ T,
        xHat_i t = rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (ξ sStar i) w_i t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have ht_lt : t < T := Nat.lt_of_succ_le ht
        have heq_t := ih ht_lt.le
        have hmem_t := ((hstab_feas (ξ sStar i) (hS_sub hi_S) w_i hw_mem).1 t).1
        rw [← heq_t] at hmem_t
        have hexp_t := hExpert_eq hmem_t
        rw [rmpcDisturbedTraj_succ]
        change F_nom (xHat_i t) (extendPolicy (πHat ω) πExpert t (xHat_i t)) =
          matCLM A (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (ξ sStar i) w_i t) +
            matCLM B (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1)
              (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (ξ sStar i) w_i t)) +
            w_i t
        dsimp only [F_nom, w_i]
        simp only [extendPolicy_of_lt _ _ ht_lt, ht_lt, ↓reduceDIte]
        rw [← heq_t, ← hexp_t, map_sub]
        abel
    have hmem_tauStar := hτStar_spec (ξ sStar i) hi_S w_i hw_mem τStar le_rfl
    have heq_tauStar := hroll_eq τStar hτStar_T
    change xHat_i (sStar.1 + 1) ∈ Obar
    rw [hsStar_val, heq_tauStar]
    exact hmem_tauStar
  have hτHat_le_star : τHat ≤ τStar := by
    have h1 := switchStopTime_le_of_stage hstage_star
    rwa [hsStar_val] at h1
  obtain ⟨s₀, hs₀_val, hs₀_cond⟩ := switchStageCond_of_exists ⟨sStar, hstage_star⟩
  have hO_prob : 1 - δ ≤ D.real {x₀ | xTilde x₀ 0 τHat ∈ Obar} := by
    have h1 := hξ₃ s₀ hs₀_cond
    have heq_set :
        {x₀ | policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ (s₀.1 + 1) ∈ Obar} =
        {x₀ | xTilde x₀ 0 τHat ∈ Obar} := by
      ext x₀
      change policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ (s₀.1 + 1) ∈ Obar ↔
        switchTraj A B (πHat ω) K τHat x₀ 0 τHat ∈ Obar
      rw [hs₀_val,
        ← switchTraj_zero_eq_policyRollout_of_le A B (πHat ω) πExpert K hτHat_leT x₀ le_rfl]
    rwa [heq_set] at h1
  have herr_prob :
      1 - δ ≤ D.real {x₀ | ∀ t (ht : t < τHat),
        ‖πExpert (xTilde x₀ 0 t) -
          πHat ω ⟨t, lt_of_lt_of_le ht hτHat_leT⟩ (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖} := by
    have hsub : {x₀ | x₀ ∈ S ∧ ∀ t : Fin T,
        ‖πExpert (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1) -
          πHat ω t (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1)‖ ≤
          ε / ‖matCLM B‖} ⊆
        {x₀ | ∀ t (ht : t < τHat),
          ‖πExpert (xTilde x₀ 0 t) -
            πHat ω ⟨t, lt_of_lt_of_le ht hτHat_leT⟩ (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖} := by
      intro x₀ hx₀ t ht
      have ht_T : t < T := lt_of_lt_of_le ht hτHat_leT
      have heq_tr : xTilde x₀ 0 t =
          policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t :=
        switchTraj_zero_eq_policyRollout_of_le A B (πHat ω) πExpert K hτHat_leT x₀ ht.le
      rw [heq_tr]
      exact hx₀.2 ⟨t, ht_T⟩
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hdiv_le : δ / (ℓ : ℝ) ≤ δ := div_le_self hδ0.le hℓ1
    have h1 : 1 - δ ≤ 1 - δ / (ℓ : ℝ) := by linarith only [hdiv_le]
    exact h1.trans (herr_raw.trans (measureReal_mono hsub))
  refine ⟨hτHat_ge1, hτHat_le_star, hO_prob, herr_prob, fun x₀ hxS hxO hxErr ↦ ?_⟩
  have hdet := switchTraj_zero_mem_of_stop hX_cl hX_cv hX_bdd hU_cl hU_cv hU_bdd hΔ_cl hΔ_cv
    hQ hR hDARE hΔ hXb0 hUb0 N hPiSet (hπHat_mem ω) hε0 hW_ball hB_pos hExpert_eq
    hτHat_leT (hS_sub hxS) hxErr hxO
  exact ⟨hdet.1, hdet.2.1, fun t ht ↦ hExpert_eq (hdet.2.1 t ht) ▸ hxErr t ht,
    fun t ht ↦ (hdet.2.2 t ht).1⟩

/-- **Theorem  (Stability Guarantee of Forward-Switch)**:
under sample complexity
$$n \ge \frac{14 \ell \|B\| B_u \ln(2 T \ell |\Pi| / \delta)}{\varepsilon \delta}, \qquad
\ell \ge \frac{10 \ln(T / \delta)}{\delta}, \qquad T \ge \tau^\star,$$
with probability at least $1 - 3\delta$ over training and validation samples, Forward-Switch
terminates at $\hat\tau_\infty \le \tau^\star$ and yields a controller $\tilde\pi$ satisfying
, , and closed-loop state/control constraint satisfaction
$x_t \in \mathcal{X}$, $\tilde\pi_t(x_t) \in \mathcal{U}$ for **all** $t \ge 0$. -/
theorem forwardSwitch_stability [DecidableEq n] [DecidableEq m]
    {D : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure D]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {W Δ : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hΔ : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ)
    (hXb0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff X Δ))
    (hUb0 : (0 : EuclideanSpace ℝ m) ∈ interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    (N : ℕ) {S : Set (EuclideanSpace ℝ n)}
    (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ (mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)) (maxLQRPosInvariant A B (klqr A B R Plqr)
      (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ) ∩ X)
    (hD_S : ∀ᵐ x₀ ∂D, x₀ ∈ S)
    {PiSet : Finset (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    {πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πExpert U Bu) (hPiSet_meas : ∀ π ∈ PiSet, Measurable π)
    (hExpert_eq : EqOn πExpert (rmpcPolicy A B Q R Plqr (klqr A B R Plqr)
      (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
      (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ (N + 1))
      ((mpcFeasibleDom A B (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
        (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
          (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ) ∩ X))
    {nS T ℓ : ℕ} (hn : 1 ≤ nS) (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ)
    {πHat : (∀ t : Fin T, Fin (forwardSampleSize nS t) → EuclideanSpace ℝ n) →
      Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
    (herm : IsForwardERM (fun x u ↦ matCLM A x + matCLM B u) PiSet πExpert nS T πHat)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hW_ball : Metric.closedBall (0 : EuclideanSpace ℝ n) ε ⊆ W)
    (hB_pos : 0 < ‖matCLM B‖)
    (hn_ge : 14 * (ℓ : ℝ) * ‖matCLM B‖ * Bu *
      Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) / (ε * δ) ≤ (nS : ℝ))
    (hℓ_ge : 10 * Real.log ((T : ℝ) / δ) / δ ≤ (ℓ : ℝ))
    {τStar : ℕ} (hτStar_pos : 1 ≤ τStar) (hτStar_T : τStar ≤ T)
    (hτStar_spec : ∀ xInit ∈ S, ∀ w : ℕ → EuclideanSpace ℝ n, (∀ t, w t ∈ W) →
      ∀ t ≥ τStar,
        rmpcDisturbedTraj A B Q R Plqr (klqr A B R Plqr) (pontryaginDiff X Δ)
          (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))
          (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
            (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ (N + 1) xInit w t ∈
        maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
          (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) :
    let K := klqr A B R Plqr
    let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ)
    let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let F_nom : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n :=
      fun x u ↦ matCLM A x + matCLM B u
    ∃ ℰbar, MeasurableSet ℰbar ∧
      1 - 3 * δ ≤ (trainSwitchMeasure D nS T ℓ).real ℰbar ∧
      ∀ p ∈ ℰbar,
        let τHat := switchStopTime F_nom πExpert Obar (πHat p.1) p.2
        let xTilde := switchTraj A B (πHat p.1) K τHat
        1 ≤ τHat ∧ τHat ≤ τStar ∧
        1 - δ ≤ D.real {x₀ | xTilde x₀ 0 τHat ∈ Obar} ∧
        1 - δ ≤ D.real {x₀ | ∀ t (ht : t < τHat),
          ‖πExpert (xTilde x₀ 0 t) -
            πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
              (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖} ∧
        ∀ x₀ ∈ S, xTilde x₀ 0 τHat ∈ Obar →
          (∀ t (ht : t < τHat),
            ‖πExpert (xTilde x₀ 0 t) -
              πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
                (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖) →
          (∀ t : ℕ, xTilde x₀ 0 t ∈ X ∧
            forwardSwitchPolicy (πHat p.1) K τHat t (xTilde x₀ 0 t) ∈ U) ∧
          (∀ t < τHat, xTilde x₀ 0 t ∈ (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) ∩ X) ∧
          (∀ t (ht : t < τHat),
            ‖rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (xTilde x₀ 0 t) -
              πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
                (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖) ∧
          (∀ t ≥ τHat, xTilde x₀ 0 t ∈ Obar) := by
  intro K Xbar Ubar Obar F_nom
  have hOb_cl : IsClosed Obar :=
    isClosed_maxLQRPosInvariant (isClosed_pontryaginDiff hX_cl : IsClosed Xbar)
      (isClosed_pontryaginDiff hU_cl : IsClosed Ubar)
  have hF_meas : Measurable (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ F_nom q.1 q.2) :=
    ((matCLM A).continuous.comp continuous_fst).add
      ((matCLM B).continuous.comp continuous_snd) |>.measurable
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hℓ)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  have hnS_pos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hcard_pos : 1 ≤ PiSet.card := Finset.card_pos.mpr ⟨πExpert, hPiSet.1⟩
  have hcardR_pos : (0 : ℝ) < (PiSet.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hmarkov := forward_markov_high_prob_bound_of_deltaTest (D := D) hF_meas hPiSet hPiSet_meas
    hn hT herm hδ0 hδ1 (div_pos hδ0 hℓ_pos)
  set ℰ₁ := forwardGoodEvent D F_nom πExpert PiSet.card nS T Bu δ πHat
  have hthr_le :
      14 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / ((nS : ℝ) * (δ / (ℓ : ℝ))) ≤
        ε / ‖matCLM B‖ := by
    have hlog_le : Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) ≤
        Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff_of_pos_right hδ0]
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith [mul_pos hT_pos hcardR_pos]
    have hlog_nn : 0 ≤ Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) := by
      apply Real.log_nonneg; rw [one_le_div hδ0]
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have hC1 : (1 : ℝ) ≤ (PiSet.card : ℝ) := by exact_mod_cast hcard_pos
      have hTℓ : (1 : ℝ) ≤ (T : ℝ) * (ℓ : ℝ) := by nlinarith only [hT1, hℓ1]
      have hprod1 : (1 : ℝ) ≤ 2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) := by
        nlinarith only [hTℓ, hC1]
      linarith only [hδ1, hprod1]
    have hBu_nn := hPiSet.2.2.2
    have hmul1 :
        14 * (ℓ : ℝ) * ‖matCLM B‖ * Bu *
          Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) ≤ (nS : ℝ) * (ε * δ) := by
      rwa [div_le_iff₀ (mul_pos hε0 hδ0)] at hn_ge
    rw [div_le_div_iff₀ (mul_pos hnS_pos (div_pos hδ0 hℓ_pos)) hB_pos]
    calc 14 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) * ‖matCLM B‖
        ≤ 14 * Bu * Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) * ‖matCLM B‖ := by
          gcongr
      _ ≤ ε * ((nS : ℝ) * (δ / (ℓ : ℝ))) := by
          rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ hℓ_pos]
          have hring : 14 * Bu * Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) *
              ‖matCLM B‖ * (ℓ : ℝ) =
              14 * (ℓ : ℝ) * ‖matCLM B‖ * Bu *
                Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) := by ring
          linarith only [hmul1, hring]
  have herr_markov : ∀ ω ∈ ℰ₁, 1 - δ / (ℓ : ℝ) ≤ D.real {x₀ | ∀ t : Fin T,
      ‖πExpert (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1) -
        πHat ω t (policyRollout F_nom (extendPolicy (πHat ω) πExpert) x₀ t.1)‖ ≤
        ε / ‖matCLM B‖} := fun ω hω ↦
    (hmarkov.2.2 ω hω).trans (measureReal_mono fun x₀ hx₀ t ↦ (hx₀ t).trans hthr_le)
  let sStar : Fin T := ⟨τStar - 1, by omega⟩
  obtain ⟨hmeas, hprob⟩ := measurableSet_switchGoodEventAbs_and_prob
    (μTr := forwardTrainMeasure D nS T) (D := D) (thr := ε / ‖matCLM B‖) hF_meas hδ0 hδ1
    hmarkov.1 hmarkov.2.1 hOb_cl.measurableSet hS_meas hD_S (hPiSet_meas πExpert hPiSet.1)
    hT hℓ herm.2.2.2 herr_markov hℓ_ge sStar
  refine ⟨switchGoodEventAbs D F_nom ℰ₁ Obar S πExpert ℓ πHat δ (ε / ‖matCLM B‖) sStar,
    hmeas, hprob, fun p hp ↦ ?_⟩
  have hω : p.1 ∈ ℰ₁ := hp.1
  have herr_raw : 1 - δ / (ℓ : ℝ) ≤ D.real {x₀ | x₀ ∈ S ∧ ∀ t : Fin T,
      ‖πExpert (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) x₀ t.1) -
        πHat p.1 t (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) x₀ t.1)‖ ≤
        ε / ‖matCLM B‖} := by
    let E_pol := {x₀ : EuclideanSpace ℝ n | ∀ t : Fin T,
      ‖πExpert (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) x₀ t.1) -
        πHat p.1 t (policyRollout F_nom (extendPolicy (πHat p.1) πExpert) x₀ t.1)‖ ≤
        ε / ‖matCLM B‖}
    have hS_ae : D Sᶜ = 0 := ae_iff.mp hD_S
    have heq_m : D.real (E_pol ∩ S) = D.real E_pol := by
      rw [measureReal_def, measureReal_def]
      congr 1
      have hdiff0 : D (E_pol \ S) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl (s := E_pol) (t := S)) hS_ae
      have hadd := MeasureTheory.measure_inter_add_sdiff E_pol hS_meas (μ := D)
      rw [hdiff0, add_zero] at hadd
      exact hadd
    exact (heq_m ▸ herr_markov p.1 hω).trans
      (measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
  exact switchGoodEventAbs_spec hX_cl hX_cv hX_bdd hU_cl hU_cv hU_bdd hΔ_cl hΔ_cv
    hQ hR hDARE hΔ hXb0 hUb0 N hS_sub hPiSet hExpert_eq hT hℓ herm.1 hδ0 hε0 hW_ball hB_pos
    hτStar_pos hτStar_T hτStar_spec hp herr_raw

end SwitchStabilityTheorem

end Papers.arxiv_2210_09206
