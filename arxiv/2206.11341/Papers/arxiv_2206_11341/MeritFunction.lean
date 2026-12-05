module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Jordana, Bilal Hammoud, Justin
   Carpentier, Ludovic Righetti, "Stagewise Newton Method for Dynamic Game Control with
   Imperfect State Observation", arXiv:2206.11341 (v1), https://arxiv.org/abs/2206.11341v1, DOI:
   https://doi.org/10.1109/LCSYS.2022.3184657. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11341.HessianBridge
public import Papers.arxiv_2206_11341.StagewiseNewton
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Line-Search Merit Function and Expected Decrease Identity

Formalizes the line-search merit function `f_M(z) = (1 / 2) ‖∇ J(z)‖^2` and expected decrease
identities from Section III-D (`method.tex:174-193`)
of Armand Jordana, Bilal Hammoud, Justin Carpentier, and Ludovic Righetti, *Stagewise Newton
Method for Dynamic Game Control with Imperfect State Observation* (`arXiv:2206.11341v1`):

1. **Merit function (`eq:merit`, `method.tex:189-192`)**:
   Defines `meritFunction` as half the squared Euclidean norm of the block gradient
   `(∂J/∂x_{0:T}, ∂J/∂u_{t:T-1})` and proves `meritFunction_eq_half_norm_sq_gradient`,
   identifying `meritFunction ... z` with `(1 / 2) * ‖gradient (trajObjective ...) z‖ ^ 2`, as
   well as `meritFunction_eq_zero_iff_isStationaryPoint` and `contDiffAt_trajObjective`.
2. **Expected decrease along Algorithm 1 steps (`method.tex:192`)**:
   Proves `stagewiseNewtonStep_fderiv_hessian_eq`, `fderiv_meritFunction_newtonStep`,
   `inner_newtonStep_gradient_meritFunction`, `inner_blockNewtonStep_gradient_meritFunction`,
   `inner_stagewiseNewtonStep_gradient_meritFunction`, and
   `inner_stagewiseNewtonStep_gradient_meritFunction_lt_zero`: under `StagewiseNonsingular`,
   `⟪gradient f_M z, stagewiseNewtonStep ... z⟫_ℝ = -‖gradient J z‖ ^ 2 < 0` whenever
   `fderiv ℝ J z ≠ 0`.

## Main declarations

- `Papers.arxiv_2206_11341.meritFunction`,
  `Papers.arxiv_2206_11341.meritFunction_eq_half_norm_sq_gradient`,
  `Papers.arxiv_2206_11341.meritFunction_eq_zero_iff_isStationaryPoint`,
  `Papers.arxiv_2206_11341.contDiffAt_trajObjective`.
- `Papers.arxiv_2206_11341.stagewiseNewtonStep_fderiv_hessian_eq`,
  `Papers.arxiv_2206_11341.fderiv_meritFunction_newtonStep`,
  `Papers.arxiv_2206_11341.inner_newtonStep_gradient_meritFunction`,
  `Papers.arxiv_2206_11341.inner_blockNewtonStep_gradient_meritFunction`,
  `Papers.arxiv_2206_11341.inner_stagewiseNewtonStep_gradient_meritFunction`,
  `Papers.arxiv_2206_11341.inner_stagewiseNewtonStep_gradient_meritFunction_lt_zero`.

## Source correspondence

- `method.tex:174-193`:
  `meritFunction`, `meritFunction_eq_half_norm_sq_gradient`,
  `inner_stagewiseNewtonStep_gradient_meritFunction`,
  `inner_stagewiseNewtonStep_gradient_meritFunction_lt_zero`.
-/

public section

open Filter Finset Matrix Set
open scoped Gradient InnerProductSpace Matrix RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2206_11341

section MeritFunction

variable {T t nx ny nu : ℕ}

/-- Line-search merit function `f_M(x_{0:T}, u_{t:T-1})` (`eq:merit`, `method.tex:189-191`),
defined as half the sum of squared Euclidean norms of the state and control block gradients of
`J`. -/
@[expose] noncomputable def meritFunction (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu) : ℝ :=
  let x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
  let u : ℕ → (Fin nu → ℝ) := combineControl t uPast
    (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
  (1 / 2 : ℝ) *
    ((∑ k : Fin (T + 1),
        let gx := blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val
        gx ⬝ᵥ gx) +
     (∑ m : Fin (T - t),
        let gu := blockGradU μ f ℓ Q x u (t + m.val)
        gu ⬝ᵥ gu))

/-- Definitional unfolding of `meritFunction`. -/
theorem meritFunction_def (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu) :
    meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z =
      let x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
      let u : ℕ → (Fin nu → ℝ) := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      (1 / 2 : ℝ) *
        ((∑ k : Fin (T + 1),
            let gx := blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val
            gx ⬝ᵥ gx) +
         (∑ m : Fin (T - t),
            let gu := blockGradU μ f ℓ Q x u (t + m.val)
            gu ⬝ᵥ gu)) := rfl

private lemma inner_trajectoryVec_eq_block_dot (v w : TrajectoryVec T t nx nu) :
    ⟪v, w⟫_ℝ =
      (∑ k : Fin (T + 1), unpackState v k ⬝ᵥ unpackState w k) +
      (∑ m : Fin (T - t), unpackControl v m ⬝ᵥ unpackControl w m) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct,
    Fin.sum_univ_add (a := (T + 1) * nx) (b := (T - t) * nu)]
  congr 1
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    refine congr_arg₂ (· * ·)
      (congr_arg v.ofLp (Fin.ext (by simp [finProdFinEquiv]; ring)))
      (congr_arg w.ofLp (Fin.ext (by simp [finProdFinEquiv]; ring)))
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    refine congr_arg₂ (· * ·)
      (congr_arg v.ofLp (Fin.ext (by simp [finProdFinEquiv]; ring)))
      (congr_arg w.ofLp (Fin.ext (by simp [finProdFinEquiv]; ring)))

private lemma eventually_differentiableAt_comp {E F G : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : F → G} {x₀ : F} (hφ : ContDiffAt ℝ 2 φ x₀)
    {s : E → F} {z : E} (hs : ContinuousAt s z) (hsz : s z = x₀) :
    ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ φ (s z') := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hφ.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hev : ∀ᶠ z' in 𝓝 z, s z' ∈ V := hs.eventually (by rw [hsz]; exact hV_open.mem_nhds hxV)
  filter_upwards [hev] with z' hz'
  exact ((hU_cd.mono hVU _ hz').contDiffAt (hV_open.mem_nhds hz')).differentiableAt one_ne_zero

private noncomputable def stateProjCLM (T t nx nu : ℕ) (k : ℕ) :
    TrajectoryVec T t nx nu →L[ℝ] (Fin nx → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ if hk : k < T + 1 then unpackState w ⟨k, hk⟩ else 0
      map_add' := fun a b ↦ by
        split_ifs
        · ext i; rfl
        · simp
      map_smul' := fun c a ↦ by
        split_ifs
        · ext i; rfl
        · simp }

private noncomputable def ctrlFutProjCLM (T t nx nu : ℕ) (j : ℕ) :
    TrajectoryVec T t nx nu →L[ℝ] (Fin nu → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        if hj : j - t < T - t then unpackControl w ⟨j - t, hj⟩ else 0
      map_add' := fun a b ↦ by
        split_ifs
        · ext i; rfl
        · simp
      map_smul' := fun c a ↦ by
        split_ifs
        · ext i; rfl
        · simp }

private lemma contDiffAt_quadForm_comp {m : ℕ∞} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    {v : TrajectoryVec T t nx nu → Fin n → ℝ} {z : TrajectoryVec T t nx nu}
    (hv : ContDiffAt ℝ m v z) :
    ContDiffAt ℝ m (fun w ↦ v w ⬝ᵥ (M *ᵥ v w)) z := by
  have hsum : (fun w ↦ v w ⬝ᵥ (M *ᵥ v w)) =
      fun w ↦ ∑ i : Fin n, v w i * ∑ j : Fin n, M i j * v w j := rfl
  rw [hsum]
  refine ContDiffAt.sum fun i _ ↦ ?_
  refine ((contDiffAt_pi.mp hv i)).mul (ContDiffAt.sum fun j _ ↦ ?_)
  exact contDiffAt_const.mul (contDiffAt_pi.mp hv j)

/-- `C^m` smoothness (`m : ℕ∞`, e.g. `m = 2` or `m = 3`) of `trajObjective` at `z` induced by
`C^m` smoothness of the stage dynamics `f_j`, measurements `h_j`, stage costs `ℓ_j`, and
terminal cost `ℓ_T`. -/
theorem contDiffAt_trajObjective {m : ℕ∞}
    (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ m (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ m (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ m (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ m ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0)) :
    ContDiffAt ℝ m (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z := by
  let sx : ℕ → TrajectoryVec T t nx nu → (Fin nx → ℝ) := fun k w ↦
    if hk : k < T + 1 then unpackState w ⟨k, hk⟩ else 0
  let su : ℕ → TrajectoryVec T t nx nu → (Fin nu → ℝ) := fun j w ↦
    combineControl t uPast
      (fun i ↦ if hi : i - t < T - t then unpackControl w ⟨i - t, hi⟩ else 0) j
  have hsx_cd : ∀ k, ContDiffAt ℝ m (sx k) z := fun k ↦ by
    change ContDiffAt ℝ m (stateProjCLM T t nx nu k) z
    exact ((stateProjCLM T t nx nu k).contDiff.of_le le_top).contDiffAt
  have hsu_cd : ∀ j, ContDiffAt ℝ m (su j) z := fun j ↦ by
    by_cases hjt : j < t
    · have heq : su j = fun _ ↦ uPast j := funext fun _ ↦ combineControl_of_lt hjt uPast _
      rw [heq]; exact contDiffAt_const
    · have heq : su j = ctrlFutProjCLM T t nx nu j :=
        funext fun _ ↦ combineControl_of_le (Nat.le_of_not_lt hjt) uPast _
      rw [heq]; exact ((ctrlFutProjCLM T t nx nu j).contDiff.of_le le_top).contDiffAt
  have hobj : trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R =
      fun w ↦
        (∑ j ∈ Finset.range T, ℓ j (sx j w) (su j w)) + ℓT (sx T w) -
          (1 / (2 * μ)) * ((sx 0 w - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 w - xHat0))) -
          (1 / (2 * μ)) *
            (∑ j ∈ Finset.Icc 1 t,
              (yMeas j - h j (sx j w)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j w)))) -
          (1 / (2 * μ)) *
            (∑ j ∈ Finset.range T,
              (sx (j + 1) w - f j (sx j w) (su j w)) ⬝ᵥ
                ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) w - f j (sx j w) (su j w)))) := by
    ext w; rfl
  rw [hobj]
  have hcost : ContDiffAt ℝ m (fun w ↦ ∑ j ∈ Finset.range T, ℓ j (sx j w) (su j w)) z := by
    refine ContDiffAt.sum fun j hj ↦ ?_
    simpa [Function.comp_def] using
      (hℓ j (Finset.mem_range.mp hj)).comp z ((hsx_cd j).prodMk (hsu_cd j))
  have hterm : ContDiffAt ℝ m (fun w ↦ ℓT (sx T w)) z :=
    hℓT.comp z (hsx_cd T)
  have hprior : ContDiffAt ℝ m
      (fun w ↦ (1 / (2 * μ)) * ((sx 0 w - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 w - xHat0)))) z :=
    contDiffAt_const.mul (contDiffAt_quadForm_comp P⁻¹ ((hsx_cd 0).sub contDiffAt_const))
  have hmeas : ContDiffAt ℝ m
      (fun w ↦ (1 / (2 * μ)) *
        (∑ j ∈ Finset.Icc 1 t,
          (yMeas j - h j (sx j w)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j w))))) z :=
    contDiffAt_const.mul (ContDiffAt.sum fun j hj ↦
      contDiffAt_quadForm_comp (R j)⁻¹
        (contDiffAt_const.sub ((hh j hj).comp z (hsx_cd j))))
  have hproc : ContDiffAt ℝ m
      (fun w ↦ (1 / (2 * μ)) *
        (∑ j ∈ Finset.range T,
          (sx (j + 1) w - f j (sx j w) (su j w)) ⬝ᵥ
            ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) w - f j (sx j w) (su j w))))) z := by
    refine contDiffAt_const.mul (ContDiffAt.sum fun j hj ↦ ?_)
    have hfj : ContDiffAt ℝ m (fun w ↦ f j (sx j w) (su j w)) z := by
      simpa [Function.comp_def] using
        (hf j (Finset.mem_range.mp hj)).comp z ((hsx_cd j).prodMk (hsu_cd j))
    exact contDiffAt_quadForm_comp (Q (j + 1))⁻¹ ((hsx_cd (j + 1)).sub hfj)
  exact (((hcost.add hterm).sub hprior).sub hmeas).sub hproc

/-- Euclidean gradient `∇ J(z)` in `TrajectoryVec T t nx nu` equals `packTraj` of the state and
control block gradients `(blockGradX, blockGradU)`. -/
theorem gradient_trajObjective_eq_packTraj_blockGrad
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, DifferentiableAt ℝ (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : DifferentiableAt ℝ ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0)) :
    let x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
    let u : ℕ → (Fin nu → ℝ) := combineControl t uPast
      (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
    gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z =
      packTraj
        (fun k : Fin (T + 1) ↦ blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val)
        (fun m : Fin (T - t) ↦ blockGradU μ f ℓ Q x u (t + m.val)) := by
  dsimp only
  have hfd := hasFDerivAt_trajObjective_eq_blockGrad ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z
    (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
    (fun k hk ↦ dite_eq_left hk)
    (combineControl t uPast
      (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0))
    (fun j hjt ↦ combineControl_of_lt hjt uPast _)
    (fun j hjt hjT ↦ by
      rw [combineControl_of_le hjt]
      exact dite_eq_left (by omega))
    hf hh hℓ hℓT
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [← InnerProductSpace.toDual_apply_apply,
    ← hfd.differentiableAt.hasGradientAt.hasFDerivAt.fderiv,
    hfd.fderiv, inner_trajectoryVec_eq_block_dot]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    unpackState_packTraj, unpackControl_packTraj]

/-- Exact norm identity (`eq:merit`): `meritFunction ... z = (1 / 2) * ‖gradient J z‖ ^ 2`. -/
theorem meritFunction_eq_half_norm_sq_gradient
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, DifferentiableAt ℝ (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : DifferentiableAt ℝ ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0)) :
    meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z =
      (1 / 2 : ℝ) * ‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z‖ ^ 2 := by
  rw [meritFunction_def,
    gradient_trajObjective_eq_packTraj_blockGrad ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
      P hP Q hQ R hR z hf hh hℓ hℓT,
    ← real_inner_self_eq_norm_sq, inner_trajectoryVec_eq_block_dot]
  simp only [unpackState_packTraj, unpackControl_packTraj]

/-- Nonnegativity of the merit function `f_M(z) ≥ 0`. -/
theorem meritFunction_nonneg (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu) :
    0 ≤ meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z := by
  rw [meritFunction_def]
  refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
  · refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  · refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Vanishing of `meritFunction` characterizes first-order stationarity `IsStationaryPoint`. -/
theorem meritFunction_eq_zero_iff_isStationaryPoint
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, DifferentiableAt ℝ (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : DifferentiableAt ℝ ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0)) :
    meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z = 0 ↔
      IsStationaryPoint T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z := by
  have hfd := hasFDerivAt_trajObjective_eq_blockGrad ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z
    (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
    (fun k hk ↦ dite_eq_left hk)
    (combineControl t uPast
      (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0))
    (fun j hjt ↦ combineControl_of_lt hjt uPast _)
    (fun j hjt hjT ↦ by
      rw [combineControl_of_le hjt]
      exact dite_eq_left (by omega))
    hf hh hℓ hℓT
  rw [meritFunction_eq_half_norm_sq_gradient ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
      P hP Q hQ R hR z hf hh hℓ hℓT,
    isStationaryPoint_iff, hfd.differentiableAt.hasGradientAt.hasFDerivAt.fderiv,
    (InnerProductSpace.toDual ℝ (TrajectoryVec T t nx nu)).map_eq_zero_iff]
  simp only [one_div, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    ne_eq, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero]

/-- On a neighborhood of a `C^2` trajectory `z`, `meritFunction` agrees eventually with
`(1 / 2) * ‖gradient (trajObjective ...) y‖ ^ 2`. -/
theorem meritFunction_eventuallyEq_half_norm_sq_gradient
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0)) :
    meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R =ᶠ[𝓝 z]
      fun y ↦ (1 / 2 : ℝ) *
        ‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) y‖ ^ 2 := by
  let sx : ℕ → TrajectoryVec T t nx nu → (Fin nx → ℝ) := fun k y ↦
    if hk : k < T + 1 then unpackState y ⟨k, hk⟩ else 0
  let su : ℕ → TrajectoryVec T t nx nu → (Fin nu → ℝ) := fun j y ↦
    combineControl t uPast
      (fun i ↦ if hi : i - t < T - t then unpackControl y ⟨i - t, hi⟩ else 0) j
  have hsx_cont : ∀ k, Continuous (sx k) := by
    intro k
    dsimp [sx]
    split_ifs
    · exact continuous_pi fun _ ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) _).comp continuous_id
    · exact continuous_const
  have hsu_cont : ∀ j, Continuous (su j) := by
    intro j
    dsimp [su]
    by_cases hjt : j < t
    · simp only [combineControl_of_lt hjt]; exact continuous_const
    · simp only [combineControl_of_le (Nat.le_of_not_lt hjt)]
      split_ifs
      · exact continuous_pi fun _ ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) _).comp continuous_id
      · exact continuous_const
  filter_upwards [
    Filter.eventually_all_finset (Finset.range T) |>.mpr fun j hj ↦
      eventually_differentiableAt_comp (hf j (Finset.mem_range.mp hj))
        ((hsx_cont j).continuousAt.prodMk (hsu_cont j).continuousAt) rfl,
    Filter.eventually_all_finset (Finset.range T) |>.mpr fun j hj ↦
      eventually_differentiableAt_comp (hℓ j (Finset.mem_range.mp hj))
        ((hsx_cont j).continuousAt.prodMk (hsu_cont j).continuousAt) rfl,
    Filter.eventually_all_finset (Finset.Icc 1 t) |>.mpr fun j hj ↦
      eventually_differentiableAt_comp (hh j hj) (hsx_cont j).continuousAt rfl,
    eventually_differentiableAt_comp hℓT (hsx_cont T).continuousAt rfl] with y hf' hℓ' hh' hℓT'
  exact meritFunction_eq_half_norm_sq_gradient ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR y
    (fun j hjT ↦ hf' j (Finset.mem_range.mpr hjT)) hh'
    (fun j hjT ↦ hℓ' j (Finset.mem_range.mpr hjT)) hℓT'

end MeritFunction

section DescentIdentity

section HilbertDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fréchet derivative of `y ↦ (1 / 2) * ‖gradient J y‖ ^ 2` at a `C^2` point `z`. -/
theorem hasFDerivAt_half_norm_sq_gradient {J : E → ℝ} {z : E} (hJ : ContDiffAt ℝ 2 J z) :
    HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖gradient J y‖ ^ 2)
      ((1 / 2 : ℝ) • (((2 : ℕ) • innerSL ℝ (gradient J z)).comp
        (TauCeti.hessianOperator J z))) z :=
  (((hasStrictFDerivAt_norm_sq (gradient J z)).hasFDerivAt).comp z
    hJ.hasFDerivAt_gradient).const_mul (1 / 2 : ℝ)

/-- Fréchet derivative of `y ↦ (1 / 2) * ‖∇ J(y)‖^2` at a `C^2` point `z` evaluated on `p`
equals `D² J(z)(p, ∇ J(z))`. -/
theorem fderiv_half_norm_sq_gradient_apply {J : E → ℝ} {z : E}
    (hJ : ContDiffAt ℝ 2 J z) (p : E) :
    fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * ‖gradient J y‖ ^ 2) z p =
      fderiv ℝ (fderiv ℝ J) z p (gradient J z) := by
  rw [(hasFDerivAt_half_norm_sq_gradient hJ).fderiv]
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm, TauCeti.inner_hessianOperator_left]
  ring

/-- Along any Newton direction `p` (`D² J(z) p = -DJ(z)`), the directional derivative of
`(1 / 2) * ‖∇ J‖^2` equals `-‖∇ J(z)‖^2`. -/
theorem fderiv_half_norm_sq_gradient_newtonStep {J : E → ℝ} {z p : E}
    (hJ : ContDiffAt ℝ 2 J z)
    (hnewt : fderiv ℝ (fderiv ℝ J) z p = -fderiv ℝ J z) :
    fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * ‖gradient J y‖ ^ 2) z p = -‖gradient J z‖ ^ 2 := by
  have hgrad_fd : fderiv ℝ J z = InnerProductSpace.toDual ℝ E (gradient J z) :=
    (hJ.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.fderiv
  rw [fderiv_half_norm_sq_gradient_apply hJ p, hnewt, neg_apply, hgrad_fd,
    InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]

/-- Inner-product descent identity `⟪∇((1 / 2) * ‖∇ J‖^2)(z), p⟫ = -‖∇ J(z)‖^2` along a
Newton direction `p`. -/
theorem inner_newtonStep_gradient_half_norm_sq {J : E → ℝ} {z p : E}
    (hJ : ContDiffAt ℝ 2 J z)
    (hnewt : fderiv ℝ (fderiv ℝ J) z p = -fderiv ℝ J z) :
    ⟪gradient (fun y : E ↦ (1 / 2 : ℝ) * ‖gradient J y‖ ^ 2) z, p⟫_ℝ = -‖gradient J z‖ ^ 2 := by
  rw [← InnerProductSpace.toDual_apply_apply,
    ← (hasFDerivAt_half_norm_sq_gradient hJ).differentiableAt.hasGradientAt.hasFDerivAt.fderiv,
    fderiv_half_norm_sq_gradient_newtonStep hJ hnewt]

end HilbertDescent

section TrajectoryDescent

variable {T t nx ny nu : ℕ}

/-- Expected decrease of `meritFunction` along any solution `p` of the Newton linear system
(`method.tex:192`): `fderiv ℝ f_M z p = -‖gradient J z‖ ^ 2`. -/
theorem fderiv_meritFunction_newtonStep
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z p : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hJ : ContDiffAt ℝ 2 (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z)
    (hnewt : fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p =
      -fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z) :
    fderiv ℝ (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z p =
      -‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z‖ ^ 2 := by
  have hev := meritFunction_eventuallyEq_half_norm_sq_gradient ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z hf hh hℓ hℓT
  rw [hev.fderiv_eq, fderiv_half_norm_sq_gradient_newtonStep hJ hnewt]

/-- Inner-product descent identity `⟪gradient f_M z, p⟫_ℝ = -‖gradient J z‖ ^ 2` along any
Newton direction `p`. -/
theorem inner_newtonStep_gradient_meritFunction
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z p : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hJ : ContDiffAt ℝ 2 (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z)
    (hnewt : fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p =
      -fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z) :
    ⟪gradient (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z, p⟫_ℝ =
      -‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z‖ ^ 2 := by
  have hev := meritFunction_eventuallyEq_half_norm_sq_gradient ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z hf hh hℓ hℓT
  have h3 := (hasFDerivAt_half_norm_sq_gradient hJ).congr_of_eventuallyEq hev
  rw [← InnerProductSpace.toDual_apply_apply,
    ← h3.differentiableAt.hasGradientAt.hasFDerivAt.fderiv,
    fderiv_meritFunction_newtonStep ht μ hμ f h ℓ ℓT xHat0 uPast yMeas P hP Q hQ R hR
      z p hf hh hℓ hℓT hJ hnewt]

/-- Strict descent `⟪gradient f_M z, p⟫_ℝ < 0` at any non-stationary trajectory `z`
(`fderiv ℝ J z ≠ 0`). -/
theorem inner_newtonStep_gradient_meritFunction_lt_zero
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z p : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hJ : ContDiffAt ℝ 2 (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z)
    (hnewt : fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p =
      -fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z)
    (hnonstat : fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z ≠ 0) :
    ⟪gradient (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z, p⟫_ℝ < 0 := by
  rw [inner_newtonStep_gradient_meritFunction ht μ hμ f h ℓ ℓT xHat0 uPast yMeas P hP Q hQ R hR
    z p hf hh hℓ hℓT hJ hnewt]
  have hgrad_ne : gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z ≠ 0 := by
    intro hg0
    apply hnonstat
    rw [(hJ.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.fderiv, hg0, map_zero]
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne))

/-- Expected decrease of `meritFunction` along any solution `p` of the stagewise block Newton
linear system `IsNewtonLinearSystemSolution` (`method.tex:192`), via
`isNewtonLinearSystemSolution_iff_fderiv_hessian`. -/
theorem inner_blockNewtonStep_gradient_meritFunction
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z p : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hJ : ContDiffAt ℝ 2 (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z)
    (hblock : IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0))
      (fun j ↦ if hj : j < T + 1 then unpackState p ⟨j, hj⟩ else 0)
      (fun j ↦ if hj : t ≤ j ∧ j < T then unpackControl p ⟨j - t, by omega⟩ else 0)) :
    ⟪gradient (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z, p⟫_ℝ =
      -‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z‖ ^ 2 := by
  have hnewt := (isNewtonLinearSystemSolution_iff_fderiv_hessian ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z
    (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
    (fun k hk ↦ dite_eq_left hk)
    (combineControl t uPast
      (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0))
    (fun j hjt ↦ combineControl_of_lt hjt uPast _)
    (fun j hjt hjT ↦ by
      rw [combineControl_of_le hjt]
      exact dite_eq_left (by omega))
    hf hh hℓ hℓT p).mp hblock
  exact inner_newtonStep_gradient_meritFunction ht μ hμ f h ℓ ℓT xHat0 uPast yMeas P hP Q hQ R hR
    z p hf hh hℓ hℓT hJ hnewt

private lemma isNewtonLinearSystemSolution_congr_pu {T t nx ny nu : ℕ} {μ : ℝ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    {ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ}
    {ℓT : (Fin nx → ℝ) → ℝ}
    {xHat0 : Fin nx → ℝ} {yMeas : ℕ → (Fin ny → ℝ)}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {x : ℕ → (Fin nx → ℝ)} {u : ℕ → (Fin nu → ℝ)}
    {px : ℕ → (Fin nx → ℝ)} {pu₁ pu₂ : ℕ → (Fin nu → ℝ)}
    (hpu : ∀ j, t ≤ j → j < T → pu₁ j = pu₂ j)
    (hsol : IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R x u px pu₁) :
    IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R x u px pu₂ := by
  refine ⟨fun k hkT ↦ ?_, fun k htk hkT ↦ ?_⟩
  · have h1 := hsol.1 k hkT
    rw [blockHessActionX_def] at h1 ⊢
    have hprev :
        (if k = 0 then -μ⁻¹ • (P⁻¹ *ᵥ px 0)
          else μ⁻¹ • ((Q k)⁻¹ *ᵥ (dynJacX f x u (k - 1) *ᵥ px (k - 1) +
            (if t ≤ k - 1 then dynJacU f x u (k - 1) *ᵥ pu₁ (k - 1) else 0) - px k))) =
        (if k = 0 then -μ⁻¹ • (P⁻¹ *ᵥ px 0)
          else μ⁻¹ • ((Q k)⁻¹ *ᵥ (dynJacX f x u (k - 1) *ᵥ px (k - 1) +
            (if t ≤ k - 1 then dynJacU f x u (k - 1) *ᵥ pu₂ (k - 1) else 0) - px k))) := by
      by_cases hk0 : k = 0
      · simp only [hk0, ite_true]
      · simp only [hk0, ite_false]
        by_cases h1' : t ≤ k - 1
        · simp only [h1', ite_true, hpu (k - 1) h1' (by omega)]
        · simp only [h1', ite_false]
    by_cases hkT' : k = T
    · simp only [hkT', ite_true] at h1 hprev ⊢
      rwa [← hprev]
    · simp only [hkT', ite_false] at h1 ⊢
      have hkt : k < T := by omega
      by_cases htk : t ≤ k
      · simp only [htk, ite_true, hpu k htk hkt] at h1 ⊢
        rwa [← hprev]
      · simp only [htk, ite_false] at h1 ⊢
        rwa [← hprev]
  · have h2 := hsol.2 k htk hkT
    rw [blockHessActionU_def, hpu k htk hkT] at h2
    exact h2

/-- The Algorithm 1 step `stagewiseNewtonStep ... z` solves the global Fréchet Newton equation
`fderiv ℝ (fderiv ℝ J) z p = -fderiv ℝ J z` under `StagewiseNonsingular` and `C^2` regularity. -/
theorem stagewiseNewtonStep_fderiv_hessian_eq
    (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0))) :
    fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z
        (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) =
      -fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z := by
  have hblock0 := stagewiseNewtonStep_satisfies_newtonLinearSystem ht μ f h ℓ ℓT xHat0 uPast yMeas
    P Q R z hns
  dsimp only at hblock0
  have hblock : IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0))
      (fun j ↦ if hj : j < T + 1 then
        unpackState (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) ⟨j, hj⟩ else 0)
      (fun j ↦ if hj : t ≤ j ∧ j < T then
        unpackControl (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)
          ⟨j - t, by omega⟩
        else 0) := by
    refine isNewtonLinearSystemSolution_congr_pu (fun j htj hjT ↦ ?_) hblock0
    simp [htj, hjT, show j - t < T - t by omega]
  exact (isNewtonLinearSystemSolution_iff_fderiv_hessian ht μ hns.mu_ne_zero f h ℓ ℓT xHat0 uPast
    yMeas P hP Q hQ R hR z
    (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
    (fun k hk ↦ dite_eq_left hk)
    (combineControl t uPast
      (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0))
    (fun j hjt ↦ combineControl_of_lt hjt uPast _)
    (fun j hjt hjT ↦ by
      rw [combineControl_of_le hjt]
      exact dite_eq_left (by omega))
    hf hh hℓ hℓT (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)).mp hblock

/-- Expected decrease of `meritFunction` directly along the Algorithm 1 step
`stagewiseNewtonStep T t μ ... z` (`method.tex:192`). -/
theorem inner_stagewiseNewtonStep_gradient_meritFunction
    (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0))) :
    ⟪gradient (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z,
        stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z⟫_ℝ =
      -‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z‖ ^ 2 :=
  inner_newtonStep_gradient_meritFunction ht μ hns.mu_ne_zero f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)
    hf hh hℓ hℓT
    (contDiffAt_trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z hf hh hℓ hℓT)
    (stagewiseNewtonStep_fderiv_hessian_eq ht μ f h ℓ ℓT xHat0 uPast yMeas P hP Q hQ R hR z
      hf hh hℓ hℓT hns)

/-- Strict merit decrease `⟪gradient f_M z, stagewiseNewtonStep ... z⟫_ℝ < 0` at any
non-stationary trajectory `z` (`fderiv ℝ J z ≠ 0`). -/
theorem inner_stagewiseNewtonStep_gradient_meritFunction_lt_zero
    (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0)))
    (hnonstat : fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z ≠ 0) :
    ⟪gradient (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z,
        stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z⟫_ℝ < 0 := by
  rw [inner_stagewiseNewtonStep_gradient_meritFunction ht μ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z hf hh hℓ hℓT hns]
  have hJ := contDiffAt_trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z hf hh hℓ hℓT
  have hgrad_ne : gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z ≠ 0 := by
    intro hg0
    apply hnonstat
    rw [(hJ.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.fderiv, hg0, map_zero]
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne))

end TrajectoryDescent

end DescentIdentity

end Papers.arxiv_2206_11341
