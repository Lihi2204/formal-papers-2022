module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ponce, Ruipeng Li, Christina Mao,
   Panayot Vassilevski, "Multilevel-in-Layer Training for Deep Neural Network Regression",
   arXiv:2211.06515 (v1), https://arxiv.org/abs/2211.06515. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06515.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
import Papers.arxiv_2211_06515.AggregationAndHEM
import Papers.arxiv_2211_06515.OptimizationFAS
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Tau-Correction, Multilevel FAS V-Cycle, and CNN Extension

Formalization of stochastic $\tau$-correction unbiasedness, multilevel momentum and
stability-tuned FAS V-cycles, hierarchical learning-rate schedules, convolutional channel
coarsening, and V-cycle computational work-unit bounds, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.06515».avg_stochasticTau_partition_eq_tauCorrection`,
  `Papers.«arxiv-2211.06515».gradient_coarseFASObj_eq_zero_of_fine_stationary`: minibatch
  unbiasedness of stochastic $\tau$-correction and first-order FAS stationary-point preservation.
- `Papers.«arxiv-2211.06515».sgdMomentumStep`,
  `Papers.«arxiv-2211.06515».hierLearningRate`,
  `Papers.«arxiv-2211.06515».twoLevelFASCycle`,
  `Papers.«arxiv-2211.06515».multilevelFASVCycle`: SGD with momentum, hierarchical
  learning-rate decay, stability damping, and two-level and recursive multilevel FAS V-cycles.
- `Papers.«arxiv-2211.06515».coarsenConvWeight`,
  `Papers.«arxiv-2211.06515».isToeplitz_and_isBanded_convChannelBlock_coarsenConvWeight`,
  `Papers.«arxiv-2211.06515».isBandedBlockToeplitz2D_coarsenConvWeight`: Kronecker channel
  coarsening for 1D and 2D CNNs preserving banded Toeplitz and banded block-Toeplitz structure.
- `Papers.«arxiv-2211.06515».vCycleWorkUnits`,
  `Papers.«arxiv-2211.06515».vCycleWorkUnits_eq_closed_form`,
  `Papers.«arxiv-2211.06515».vCycleWorkUnits_lt_six_mul`: multilevel V-cycle work-unit series,
  exact closed form $6s - 10s / 4^{k-1}$, and uniform $6s$ upper bound (alongside
  `paperRawVCycleWorkUnits` recording the printed exponent in the third summand).

## Source correspondence

- `arXiv:2211.06515v1`, Section 5.6 (`fas.tex`, Equation `tau`).
- `arXiv:2211.06515v1`, Section 6 (`fas.tex`, Algorithm `TL FAS algorithm`, Equation
  `momentum correction`, Section 6.1.4 stability tuning) and Section 8.2–8.3
  (`darcy_experiments.tex`, hierarchical learning-rate schedule).
- `arXiv:2211.06515v1`, Section 7 (`convolutional.tex`, Figure `banded block Toeplitz`) and
  Section 8 (`experiments.tex`, V-cycle work-unit formula).
-/

public section

namespace Papers.arxiv_2211_06515

open scoped InnerProductSpace Matrix Kronecker

/-! ### 1. Stochastic $\tau$-Correction, Multilevel Momentum, and FAS V-Cycle -/

section StochasticTauAndVCycle

private lemma gradient_finset_sum {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hda : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have hds : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
        DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
        ext y; exact Finset.sum_insert ha
      rw [hfun, TauCeti.gradient_add hda hds, Finset.sum_insert ha,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- At $\gamma = 0$, `dampedCoarseObj` decouples completely to the raw coarse objective $g_c$. -/
@[simp, grind =]
theorem dampedCoarseObj_zero {E_c : Type*} [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    (g_c : E_c → ℝ) (τ : E_c) :
    dampedCoarseObj g_c 0 τ = g_c := by
  ext x_c; simp

/-- At $\gamma = 1$, `dampedCoarseObj` equals the undamped FAS coarse objective `auxCoarseObj`. -/
@[simp, grind =]
theorem dampedCoarseObj_one {E_c : Type*} [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    (g_c : E_c → ℝ) (τ : E_c) :
    dampedCoarseObj g_c 1 τ = auxCoarseObj g_c τ := by
  ext x_c; simp

/-- Stationary-point preservation: if $x$ is a critical point of the fine objective ($\nabla g(x)
= 0$), then $\Pi x$ is a critical point of `coarseFASObj PiOp ROp g g_c x`. -/
theorem gradient_coarseFASObj_eq_zero_of_fine_stationary {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]
    (PiOp ROp : E →L[ℝ] E_c) {g : E → ℝ} {g_c : E_c → ℝ} {x : E}
    (hx : gradient g x = 0) (hg_c : DifferentiableAt ℝ g_c (PiOp x)) :
    gradient (coarseFASObj PiOp ROp g g_c x) (PiOp x) = 0 := by
  rw [gradient_coarseFASObj_at_pi PiOp ROp g x hg_c, hx, map_zero]

/-- Full-batch exactness: when the $\tau$-batch size equals $N \neq 0$, `stochasticTau` coincides
with the exact `tauCorrection`. -/
theorem stochasticTau_self_eq_tauCorrection {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]
    {N : ℕ} (hN : N ≠ 0) (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) (g_c : E_c → ℝ) (x : E) :
    stochasticTau N N PiOp ROp g g_c x = tauCorrection PiOp ROp g g_c x := by
  rw [stochasticTau_apply, tauCorrection_apply, div_self (Nat.cast_ne_zero.mpr hN), one_smul]

/-- Partitioned-minibatch unbiasedness of `stochasticTau`: when $\{0, \dots, N-1\}$ is
partitioned into $K$ disjoint $\tau$-batches of size $m$ ($N = K m$), the uniform average of
`stochasticTau` across all $K$ $\tau$-batches equals the exact full-dataset `tauCorrection`. -/
theorem avg_stochasticTau_partition_eq_tauCorrection {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]
    {N K m : ℕ} (hK : K ≠ 0) (hm : m ≠ 0) (hN : N = K * m)
    (PiOp ROp : E →L[ℝ] E_c)
    (f : Fin N → E → ℝ) (f_c : Fin N → E_c → ℝ)
    (batches : Fin K → Fin m → Fin N)
    (hbij : Function.Bijective (Function.uncurry batches))
    (x : E)
    (hf : ∀ s : Fin N, DifferentiableAt ℝ (f s) x)
    (hf_c : ∀ s : Fin N, DifferentiableAt ℝ (f_c s) (PiOp x)) :
    (K : ℝ)⁻¹ • ∑ b : Fin K,
        stochasticTau N m PiOp ROp
          (fun y ↦ ∑ j : Fin m, f (batches b j) y)
          (fun y_c ↦ ∑ j : Fin m, f_c (batches b j) y_c) x =
      tauCorrection PiOp ROp (fun y ↦ ∑ s : Fin N, f s y)
        (fun y_c ↦ ∑ s : Fin N, f_c s y_c) x := by
  have hscale : (K : ℝ)⁻¹ * ((N : ℝ) / (m : ℝ)) = 1 := by
    rw [hN, Nat.cast_mul, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hm), mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK)]
  have hterm : ∀ b : Fin K,
      stochasticTau N m PiOp ROp
          (fun y ↦ ∑ j : Fin m, f (batches b j) y)
          (fun y_c ↦ ∑ j : Fin m, f_c (batches b j) y_c) x =
        ((N : ℝ) / (m : ℝ)) • ∑ j : Fin m,
          (gradient (f_c (batches b j)) (PiOp x) - ROp (gradient (f (batches b j)) x)) := by
    intro b
    rw [stochasticTau_apply,
      gradient_finset_sum Finset.univ (fun j y_c ↦ f_c (batches b j) y_c) (PiOp x)
        (fun j _ ↦ hf_c (batches b j)),
      gradient_finset_sum Finset.univ (fun j y ↦ f (batches b j) y) x
        (fun j _ ↦ hf (batches b j)),
      map_sum, ← Finset.sum_sub_distrib]
  simp_rw [hterm, ← Finset.smul_sum, smul_smul, hscale, one_smul]
  have hsum_eq :
      (∑ b : Fin K, ∑ j : Fin m,
          (gradient (f_c (batches b j)) (PiOp x) - ROp (gradient (f (batches b j)) x))) =
        ∑ s : Fin N, (gradient (f_c s) (PiOp x) - ROp (gradient (f s) x)) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_bijective (Function.uncurry batches) hbij _ _ fun _ ↦ rfl
  rw [hsum_eq, Finset.sum_sub_distrib, ← map_sum, tauCorrection_apply,
    gradient_finset_sum Finset.univ f_c (PiOp x) (fun s _ ↦ hf_c s),
    gradient_finset_sum Finset.univ f x (fun s _ ↦ hf s)]

/-- SGD-with-momentum step $(x, m) \mapsto (x - \lambda m', m')$ where
$m' = \beta m + \nabla f(x)$ stores velocity independently of the learning rate $\lambda$. -/
noncomputable def sgdMomentumStep {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (lr β : ℝ) (f : E → ℝ) (xm : E × E) : E × E :=
  let m' := β • xm.2 + gradient f xm.1
  (xm.1 - lr • m', m')

@[simp, grind =]
theorem sgdMomentumStep_zero_momentum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (lr : ℝ) (f : E → ℝ) (xm : E × E) :
    (sgdMomentumStep lr 0 f xm).1 = xm.1 - lr • gradient f xm.1 := by
  simp [sgdMomentumStep]

/-- Geometric hierarchical learning-rate schedule $\lambda_l = \lambda_0 / \eta^l$. -/
noncomputable def hierLearningRate (lr₀ η : ℝ) (level : ℕ) : ℝ :=
  lr₀ / η ^ level

/-- Capped hierarchical learning-rate schedule $\lambda_l = \lambda_0 / \eta^{\min(l, L)}$ used on
deep hierarchies (e.g. $L = 2$ decays across the first three levels $0, 1, 2$ and holds constant
thereafter). -/
noncomputable def cappedHierLearningRate (lr₀ η : ℝ) (maxDecayLevels level : ℕ) : ℝ :=
  lr₀ / η ^ min level maxDecayLevels

theorem hierLearningRate_anti {lr₀ η : ℝ} (hlr : 0 ≤ lr₀) (hη : 1 ≤ η) {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) :
    hierLearningRate lr₀ η l₂ ≤ hierLearningRate lr₀ η l₁ := by
  dsimp only [hierLearningRate]
  have hp1 : 0 < η ^ l₁ := pow_pos (by linarith) l₁
  exact div_le_div_of_nonneg_left hlr hp1 (pow_le_pow_right₀ hη hl)

theorem cappedHierLearningRate_eq_of_ge (lr₀ η : ℝ) {L level : ℕ} (h : L ≤ level) :
    cappedHierLearningRate lr₀ η L level = hierLearningRate lr₀ η L := by
  simp [cappedHierLearningRate, hierLearningRate, Nat.min_eq_right h]

/-- Stability damping hyperparameters $(\alpha_p, \alpha_m, \gamma)$ for parameter prolongation,
momentum prolongation, and $\tau$-correction scaling. -/
structure FASStabilityParams where
  /-- Parameter coarse-grid correction scaling $\alpha_p \in (0, 1]$. -/
  α_p : ℝ
  /-- Momentum coarse-grid correction scaling $\alpha_m \in (0, 1]$. -/
  α_m : ℝ
  /-- Coarse $\tau$-correction scaling $\gamma \in [0, 1]$. -/
  γ : ℝ

/-- Undamped FAS parameters $(\alpha_p, \alpha_m, \gamma) = (1, 1, 1)$. -/
def FASStabilityParams.undamped : FASStabilityParams :=
  { α_p := 1, α_m := 1, γ := 1 }

/-- Coupled parameter-and-momentum coarse-grid FAS update
$(x + \alpha_p P(x_c - \Pi x), m + \alpha_m P(m_c - \Pi m))$. -/
def fasStateUpdate {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (sp : FASStabilityParams)
    (xm : E × E) (xm_c : E_c × E_c) : E × E :=
  (dampedFASUpdate PiOp POp sp.α_p xm.1 xm_c.1,
    dampedFASUpdate PiOp POp sp.α_m xm.2 xm_c.2)

@[simp, grind =]
theorem fasStateUpdate_undamped {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (xm : E × E) (xm_c : E_c × E_c) :
    fasStateUpdate PiOp POp .undamped xm xm_c =
      (fasUpdate PiOp POp xm.1 xm_c.1, fasUpdate PiOp POp xm.2 xm_c.2) := by
  simp [fasStateUpdate, FASStabilityParams.undamped]

/-- Zero-coarse-step fixed-point property: if $(x_c, m_c) = (\Pi x, \Pi m)$, `fasStateUpdate`
leaves $(x, m)$ unchanged for every choice of damping parameters. -/
@[simp, grind =]
theorem fasStateUpdate_restrict_self {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (sp : FASStabilityParams) (xm : E × E) :
    fasStateUpdate PiOp POp sp xm (PiOp xm.1, PiOp xm.2) = xm := by
  simp [fasStateUpdate]

/-- Coarse projection law for `dampedFASUpdate`: when $\Pi P = I$, restricting the damped update
interpolates $(1 - \alpha) \Pi x + \alpha x_c$ (and equals $x_c$ when $\alpha = 1$). -/
theorem piOp_dampedFASUpdate_of_comp_eq_id {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    {PiOp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E}
    (hproj : PiOp.comp POp = ContinuousLinearMap.id ℝ E_c)
    (α : ℝ) (x : E) (x_c : E_c) :
    PiOp (dampedFASUpdate PiOp POp α x x_c) = (1 - α) • PiOp x + α • x_c := by
  have hp : PiOp (POp (x_c - PiOp x)) = x_c - PiOp x :=
    DFunLike.congr_fun hproj (x_c - PiOp x)
  rw [dampedFASUpdate_apply, map_add, map_smul, hp, smul_sub, sub_smul, one_smul]
  abel

/-- One complete Two-Level FAS V-cycle iteration with multilevel momentum transfer and stability
damping. -/
noncomputable def twoLevelFASCycle {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]
    (PiOp ROp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (sp : FASStabilityParams)
    (N m_tau : ℕ) (g g_tau : E → ℝ) (g_c g_c_tau : E_c → ℝ)
    (preSmooth : (E → ℝ) → E × E → E × E)
    (coarseSmooth : (E_c → ℝ) → E_c × E_c → E_c × E_c)
    (postSmooth : (E → ℝ) → E × E → E × E)
    (xm : E × E) : E × E :=
  let xm₁ := preSmooth g xm
  let τ := stochasticTau N m_tau PiOp ROp g_tau g_c_tau xm₁.1
  let xm_c := coarseSmooth (dampedCoarseObj g_c sp.γ τ) (PiOp xm₁.1, PiOp xm₁.2)
  let xm₂ := fasStateUpdate PiOp POp sp xm₁ xm_c
  postSmooth g xm₂

/-- Inductive hierarchy of DNN architectures, layer transfer operators, objectives, and smoothers
for a recursive `(depth + 1)`-level FAS V-cycle. -/
inductive DNNFASHierarchy (n_L : ℕ) : ℕ → LayerDims n_L → Type where
  | coarsest {d : LayerDims n_L}
      (solve : (DNNParams d → ℝ) → DNNParams d × DNNParams d → DNNParams d × DNNParams d) :
      DNNFASHierarchy n_L 0 d
  | level {depth : ℕ} {d d_c : LayerDims n_L}
      (T : LayerTransferOps d d_c) (N m_tau : ℕ)
      (g_tau : DNNParams d → ℝ) (g_c g_c_tau : DNNParams d_c → ℝ)
      (preSmooth : (DNNParams d → ℝ) → DNNParams d × DNNParams d → DNNParams d × DNNParams d)
      (postSmooth : (DNNParams d → ℝ) → DNNParams d × DNNParams d → DNNParams d × DNNParams d)
      (next : DNNFASHierarchy n_L depth d_c) :
      DNNFASHierarchy n_L (depth + 1) d

/-- Recursive multilevel FAS V-cycle over a `DNNFASHierarchy` carrying linear $\tau$-forcing
`f_rhs` (`0` at the finest level). -/
noncomputable def multilevelFASVCycleAux {n_L : ℕ} (sp : FASStabilityParams) :
    {depth : ℕ} → {d : LayerDims n_L} → DNNFASHierarchy n_L depth d →
      (DNNParams d → ℝ) → DNNParams d → DNNParams d × DNNParams d → DNNParams d × DNNParams d
  | 0, _, .coarsest solve, g_cur, f_rhs, xm =>
      solve (auxCoarseObj g_cur f_rhs) xm
  | _ + 1, _, .level T N m_tau g_tau g_c g_c_tau preSmooth postSmooth next, g_cur, f_rhs, xm =>
      let PiOp := fineToCoarseMap T
      let POp := prolongationMap T
      let ROp := restrictionMap T
      let obj := auxCoarseObj g_cur f_rhs
      let xm₁ := preSmooth obj xm
      let τ := stochasticTau N m_tau PiOp ROp g_tau g_c_tau xm₁.1
      let f_next := sp.γ • τ + ROp f_rhs
      let xm_c := multilevelFASVCycleAux sp next g_c f_next (PiOp xm₁.1, PiOp xm₁.2)
      let xm₂ := fasStateUpdate PiOp POp sp xm₁ xm_c
      postSmooth obj xm₂

/-- Top-level `(depth + 1)`-level FAS V-cycle starting with zero finest-level $\tau$-forcing. -/
noncomputable def multilevelFASVCycle {n_L depth : ℕ} {d : LayerDims n_L}
    (sp : FASStabilityParams) (H : DNNFASHierarchy n_L depth d) (g : DNNParams d → ℝ)
    (xm : DNNParams d × DNNParams d) : DNNParams d × DNNParams d :=
  multilevelFASVCycleAux sp H g 0 xm

/-- A depth-`1` `multilevelFASVCycle` reduces identically to `twoLevelFASCycle`. -/
theorem multilevelFASVCycle_depth_one_eq_twoLevelFASCycle {n_L : ℕ} {d d_c : LayerDims n_L}
    (sp : FASStabilityParams) (T : LayerTransferOps d d_c) (N m_tau : ℕ)
    (g g_tau : DNNParams d → ℝ) (g_c g_c_tau : DNNParams d_c → ℝ)
    (preSmooth postSmooth :
      (DNNParams d → ℝ) → DNNParams d × DNNParams d → DNNParams d × DNNParams d)
    (coarseSmooth :
      (DNNParams d_c → ℝ) → DNNParams d_c × DNNParams d_c → DNNParams d_c × DNNParams d_c)
    (xm : DNNParams d × DNNParams d) :
    multilevelFASVCycle sp
        (.level T N m_tau g_tau g_c g_c_tau preSmooth postSmooth (.coarsest coarseSmooth)) g xm =
      twoLevelFASCycle (fineToCoarseMap T) (restrictionMap T) (prolongationMap T) sp N m_tau
        g g_tau g_c g_c_tau preSmooth coarseSmooth postSmooth xm := by
  have hobj0 : auxCoarseObj g 0 = g := by ext y; simp
  have hobj_c : ∀ τ : DNNParams d_c,
      auxCoarseObj g_c (sp.γ • τ + restrictionMap T 0) = dampedCoarseObj g_c sp.γ τ := by
    intro τ
    ext y_c
    rw [map_zero, add_zero, auxCoarseObj_apply, dampedCoarseObj_apply, inner_smul_right]
  simp only [multilevelFASVCycle, multilevelFASVCycleAux, twoLevelFASCycle, hobj0, hobj_c]

end StochasticTauAndVCycle

/-! ### 2. Convolutional Channel Coarsening and V-Cycle Work-Unit Bound -/

section ConvolutionalAndWorkUnits

/-- Extract the `(c_out, c_in)` spatial operator block from a multi-channel convolutional weight
matrix. -/
def convChannelBlock {outCh inCh : ℕ} {SpatialOut SpatialIn : Type*}
    (W : Matrix (Fin outCh × SpatialOut) (Fin inCh × SpatialIn) ℝ)
    (c_out : Fin outCh) (c_in : Fin inCh) : Matrix SpatialOut SpatialIn ℝ :=
  Matrix.of fun s_out s_in ↦ W (c_out, s_out) (c_in, s_in)

@[simp, grind =]
theorem convChannelBlock_apply {outCh inCh : ℕ} {SpatialOut SpatialIn : Type*}
    (W : Matrix (Fin outCh × SpatialOut) (Fin inCh × SpatialIn) ℝ)
    (c_out : Fin outCh) (c_in : Fin inCh) (s_out : SpatialOut) (s_in : SpatialIn) :
    convChannelBlock W c_out c_in s_out s_in = W (c_out, s_out) (c_in, s_in) := by
  rfl

/-- Channel-level piecewise-constant prolongation $P(G) \otimes I_{\mathrm{spatial}}$. -/
noncomputable def channelProlongation (Spatial : Type*) [DecidableEq Spatial] {fineCh coarseCh : ℕ}
    (G : Fin coarseCh → Finset (Fin fineCh)) :
    Matrix (Fin fineCh × Spatial) (Fin coarseCh × Spatial) ℝ :=
  (Matrix.aggProlongation G : Matrix (Fin fineCh) (Fin coarseCh) ℝ) ⊗ₖ
    (1 : Matrix Spatial Spatial ℝ)

/-- Channel-level aggregate-averaging restriction $\pi(G) \otimes I_{\mathrm{spatial}}$. -/
noncomputable def channelRestriction (Spatial : Type*) [DecidableEq Spatial] {fineCh coarseCh : ℕ}
    (G : Fin coarseCh → Finset (Fin fineCh)) :
    Matrix (Fin coarseCh × Spatial) (Fin fineCh × Spatial) ℝ :=
  aggRestriction G ⊗ₖ (1 : Matrix Spatial Spatial ℝ)

/-- Channel-level projection identity $(\pi(G) \otimes I) (P(G) \otimes I) = I$. -/
theorem channelRestriction_mul_channelProlongation (Spatial : Type*)
    [Fintype Spatial] [DecidableEq Spatial] {fineCh coarseCh : ℕ}
    {G : Fin coarseCh → Finset (Fin fineCh)}
    (hG : Matrix.IsAggregateFamily G) (hne : ∀ c, (G c).Nonempty) :
    channelRestriction Spatial G * channelProlongation Spatial G = 1 := by
  rw [channelRestriction, channelProlongation, ← Matrix.mul_kronecker_mul,
    aggRestriction_mul_aggProlongation hG hne, Matrix.one_mul, Matrix.one_kronecker_one]

/-- Fine-to-coarse convolutional weight coarsening $(\pi_{\mathrm{out}} \otimes I) W
(P_{\mathrm{in}} \otimes I)$. -/
noncomputable def coarsenConvWeight {outCh inCh outCh_c inCh_c : ℕ}
    {SpatialOut SpatialIn : Type*} [Fintype SpatialOut] [DecidableEq SpatialOut]
    [Fintype SpatialIn] [DecidableEq SpatialIn]
    (G_out : Fin outCh_c → Finset (Fin outCh))
    (G_in : Fin inCh_c → Finset (Fin inCh))
    (W : Matrix (Fin outCh × SpatialOut) (Fin inCh × SpatialIn) ℝ) :
    Matrix (Fin outCh_c × SpatialOut) (Fin inCh_c × SpatialIn) ℝ :=
  channelRestriction SpatialOut G_out * W * channelProlongation SpatialIn G_in

/-- Exact channel-block formula for `coarsenConvWeight`: each coarse channel block `(c_out_c,
c_in_c)` is $|G_{\mathrm{out}}(c_{\mathrm{out}}^c)|^{-1}$ times the sum of fine channel blocks over
$c_{\mathrm{out}} \in G_{\mathrm{out}}(c_{\mathrm{out}}^c)$ and $c_{\mathrm{in}} \in
G_{\mathrm{in}}(c_{\mathrm{in}}^c)$. -/
theorem convChannelBlock_coarsenConvWeight {outCh inCh outCh_c inCh_c : ℕ}
    {SpatialOut SpatialIn : Type*} [Fintype SpatialOut] [DecidableEq SpatialOut]
    [Fintype SpatialIn] [DecidableEq SpatialIn]
    (G_out : Fin outCh_c → Finset (Fin outCh))
    (G_in : Fin inCh_c → Finset (Fin inCh))
    (W : Matrix (Fin outCh × SpatialOut) (Fin inCh × SpatialIn) ℝ)
    (c_out_c : Fin outCh_c) (c_in_c : Fin inCh_c) :
    convChannelBlock (coarsenConvWeight G_out G_in W) c_out_c c_in_c =
      ((G_out c_out_c).card : ℝ)⁻¹ •
        ∑ c_out ∈ G_out c_out_c, ∑ c_in ∈ G_in c_in_c, convChannelBlock W c_out c_in := by
  ext s_out s_in
  have hleft : ∀ p : Fin inCh × SpatialIn,
      (channelRestriction SpatialOut G_out * W) (c_out_c, s_out) p =
        ((G_out c_out_c).card : ℝ)⁻¹ * ∑ c_out ∈ G_out c_out_c, W (c_out, s_out) p := by
    intro p
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ c_out : Fin outCh,
        ∑ s : SpatialOut, channelRestriction SpatialOut G_out (c_out_c, s_out) (c_out, s) *
            W (c_out, s) p =
          aggRestriction G_out c_out_c c_out * W (c_out, s_out) p := by
      intro c_out
      rw [Fintype.sum_eq_single s_out]
      · simp [channelRestriction, Matrix.kroneckerMap_apply]
      · intro s hs
        simp [channelRestriction, Matrix.kroneckerMap_apply, hs.symm]
    simp_rw [hinner, aggRestriction_apply, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  rw [convChannelBlock_apply, coarsenConvWeight, Matrix.mul_apply, Fintype.sum_prod_type]
  have hright : ∀ c_in : Fin inCh,
      ∑ s : SpatialIn, (channelRestriction SpatialOut G_out * W) (c_out_c, s_out) (c_in, s) *
          channelProlongation SpatialIn G_in (c_in, s) (c_in_c, s_in) =
        if c_in ∈ G_in c_in_c then
          ((G_out c_out_c).card : ℝ)⁻¹ * ∑ c_out ∈ G_out c_out_c, W (c_out, s_out) (c_in, s_in)
        else 0 := by
    intro c_in
    rw [Fintype.sum_eq_single s_in]
    · simp only [channelProlongation, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
        Matrix.aggProlongation_apply, hleft]
      split_ifs <;> simp
    · intro s hs
      simp [channelProlongation, Matrix.kroneckerMap_apply, hs]
  simp_rw [hright, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, convChannelBlock_apply, smul_eq_mul]

/-- 1D CNN structure preservation: channel coarsening preserves Toeplitz and `bw`-banded structure
(hence `Matrix.bandedToeplitz` form with identical spatial kernel width) in every coarse channel
pair. -/
theorem isToeplitz_and_isBanded_convChannelBlock_coarsenConvWeight
    {outCh inCh outCh_c inCh_c n bw : ℕ}
    (G_out : Fin outCh_c → Finset (Fin outCh))
    (G_in : Fin inCh_c → Finset (Fin inCh))
    (W : Matrix (Fin outCh × Fin n) (Fin inCh × Fin n) ℝ)
    (hT : ∀ c_out c_in, (convChannelBlock W c_out c_in).IsToeplitz)
    (hB : ∀ c_out c_in, (convChannelBlock W c_out c_in).IsBanded bw)
    (c_out_c : Fin outCh_c) (c_in_c : Fin inCh_c) :
    (convChannelBlock (coarsenConvWeight G_out G_in W) c_out_c c_in_c).IsToeplitz ∧
      (convChannelBlock (coarsenConvWeight G_out G_in W) c_out_c c_in_c).IsBanded bw := by
  rw [convChannelBlock_coarsenConvWeight]
  have hsum : ∀ (S_out : Finset (Fin outCh)),
      (∑ c_out ∈ S_out, ∑ c_in ∈ G_in c_in_c, convChannelBlock W c_out c_in).IsToeplitz ∧
        (∑ c_out ∈ S_out, ∑ c_in ∈ G_in c_in_c, convChannelBlock W c_out c_in).IsBanded bw := by
    intro S_out
    refine Finset.induction_on S_out ⟨Matrix.isToeplitz_zero, Matrix.isBanded_zero bw⟩ ?_
    intro c_out s hnot ih
    rw [Finset.sum_insert hnot]
    have hin : (∑ c_in ∈ G_in c_in_c, convChannelBlock W c_out c_in).IsToeplitz ∧
        (∑ c_in ∈ G_in c_in_c, convChannelBlock W c_out c_in).IsBanded bw := by
      refine Finset.induction_on (G_in c_in_c) ⟨Matrix.isToeplitz_zero, Matrix.isBanded_zero bw⟩ ?_
      intro c_in s' hnot' ih'
      rw [Finset.sum_insert hnot']
      exact ⟨(hT c_out c_in).add ih'.1, (hB c_out c_in).add ih'.2⟩
    exact ⟨hin.1.add ih.1, hin.2.add ih.2⟩
  exact ⟨(hsum (G_out c_out_c)).1.smul _, (hsum (G_out c_out_c)).2.smul _⟩

/-- Single-channel 2D convolutional banded block-Toeplitz predicate on `Fin n_y × Fin n_x`:
outer `Matrix.IsBlockToeplitz` with outer half-bandwidth `bw_y` and inner `bw_x`-banded Toeplitz
row-blocks. -/
def IsBandedBlockToeplitz2D {n_y n_x : ℕ} (bw_y bw_x : ℕ)
    (B : Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ) : Prop :=
  Matrix.IsBlockToeplitz B ∧
    (∀ i_y j_y : Fin n_y, ∀ i_x j_x : Fin n_x,
      i_y.1 + bw_y < j_y.1 ∨ j_y.1 + bw_y < i_y.1 → B (i_y, i_x) (j_y, j_x) = 0) ∧
    ∀ i_y j_y : Fin n_y,
      (Matrix.of fun i_x j_x ↦ B (i_y, i_x) (j_y, j_x)).IsToeplitz ∧
        (Matrix.of fun i_x j_x ↦ B (i_y, i_x) (j_y, j_x)).IsBanded bw_x

/-- 2D CNN structure preservation: channel coarsening preserves 2D banded block-Toeplitz structure
with identical spatial bandwidths `(bw_y, bw_x)` in every coarse channel pair. -/
theorem isBandedBlockToeplitz2D_coarsenConvWeight
    {outCh inCh outCh_c inCh_c n_y n_x bw_y bw_x : ℕ}
    (G_out : Fin outCh_c → Finset (Fin outCh))
    (G_in : Fin inCh_c → Finset (Fin inCh))
    (W : Matrix (Fin outCh × (Fin n_y × Fin n_x)) (Fin inCh × (Fin n_y × Fin n_x)) ℝ)
    (hW : ∀ c_out c_in, IsBandedBlockToeplitz2D bw_y bw_x (convChannelBlock W c_out c_in))
    (c_out_c : Fin outCh_c) (c_in_c : Fin inCh_c) :
    IsBandedBlockToeplitz2D bw_y bw_x
      (convChannelBlock (coarsenConvWeight G_out G_in W) c_out_c c_in_c) := by
  have hzero : IsBandedBlockToeplitz2D bw_y bw_x
      (0 : Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ) :=
    ⟨Matrix.isBlockToeplitz_zero, fun _ _ _ _ _ ↦ rfl,
      fun _ _ ↦ ⟨Matrix.isToeplitz_zero, Matrix.isBanded_zero bw_x⟩⟩
  have hadd : ∀ {A B : Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ},
      IsBandedBlockToeplitz2D bw_y bw_x A → IsBandedBlockToeplitz2D bw_y bw_x B →
        IsBandedBlockToeplitz2D bw_y bw_x (A + B) := by
    rintro A B ⟨hAT, hABy, hABx⟩ ⟨hBT, hBBy, hBBx⟩
    refine ⟨hAT.add hBT, fun i_y j_y i_x j_x hdist ↦ ?_, fun i_y j_y ↦ ?_⟩
    · simp [hABy i_y j_y i_x j_x hdist, hBBy i_y j_y i_x j_x hdist]
    · have hEq : (Matrix.of fun i_x j_x ↦ (A + B) (i_y, i_x) (j_y, j_x)) =
          (Matrix.of fun i_x j_x ↦ A (i_y, i_x) (j_y, j_x)) +
            Matrix.of fun i_x j_x ↦ B (i_y, i_x) (j_y, j_x) := by
        ext i_x j_x; rfl
      rw [hEq]
      exact ⟨(hABx i_y j_y).1.add (hBBx i_y j_y).1, (hABx i_y j_y).2.add (hBBx i_y j_y).2⟩
  have hsmul : ∀ (r : ℝ) {A : Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ},
      IsBandedBlockToeplitz2D bw_y bw_x A → IsBandedBlockToeplitz2D bw_y bw_x (r • A) := by
    rintro r A ⟨hAT, hABy, hABx⟩
    refine ⟨hAT.smul r, fun i_y j_y i_x j_x hdist ↦ ?_, fun i_y j_y ↦ ?_⟩
    · simp [hABy i_y j_y i_x j_x hdist]
    · have hEq : (Matrix.of fun i_x j_x ↦ (r • A) (i_y, i_x) (j_y, j_x)) =
          r • Matrix.of fun i_x j_x ↦ A (i_y, i_x) (j_y, j_x) := by
        ext i_x j_x; rfl
      rw [hEq]
      exact ⟨(hABx i_y j_y).1.smul r, (hABx i_y j_y).2.smul r⟩
  rw [convChannelBlock_coarsenConvWeight]
  refine hsmul _ ?_
  refine Finset.induction_on (G_out c_out_c) hzero fun c_out s hnot ih ↦ ?_
  rw [Finset.sum_insert hnot]
  refine hadd ?_ ih
  refine Finset.induction_on (G_in c_in_c) hzero fun c_in s' hnot' ih' ↦ ?_
  rw [Finset.sum_insert hnot']
  exact hadd (hW c_out c_in) ih'

/-- Smoothing work units $\sum_{i=0}^{k-2} (1/4)^i \cdot 2s + (1/4)^{k-1} \cdot s$ of a $k$-level
FAS V-cycle with pass cost $s$. -/
noncomputable def vCycleSmoothWork (k : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k - 1), (1 / 4 : ℝ) ^ i * (2 * s)) + (1 / 4 : ℝ) ^ (k - 1) * s

/-- Current-level $\tau$-correction work units $\sum_{i=1}^{k-2} (1/4)^i \cdot 2s +
(1/4)^{k-1} \cdot s$. -/
noncomputable def vCycleTauCurrentWork (k : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 (k - 1), (1 / 4 : ℝ) ^ i * (2 * s)) + (1 / 4 : ℝ) ^ (k - 1) * s

/-- Next-level $\tau$-correction work units $\sum_{i=0}^{k-3} (1/4)^i \cdot 2s +
(1/4)^{k-2} \cdot s$ (matching the $(1/4)^{k-2} s$ boundary term required by the closed form
$6s - 10s / 4^{k-1}$ and the two-level prose total of $7$ work units at $s = 2$). -/
noncomputable def vCycleTauNextWork (k : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k - 2), (1 / 4 : ℝ) ^ i * (2 * s)) + (1 / 4 : ℝ) ^ (k - 2) * s

/-- Total $k$-level FAS V-cycle computational work units. -/
noncomputable def vCycleWorkUnits (k : ℕ) (s : ℝ) : ℝ :=
  vCycleSmoothWork k s + vCycleTauCurrentWork k s + vCycleTauNextWork k s

/-- Literal sum printed in the paper with $(1/4)^{k-1} s$ in place of $(1/4)^{k-2} s$ in the third
summand, retained for discrepancy verification. -/
noncomputable def paperRawVCycleWorkUnits (k : ℕ) (s : ℝ) : ℝ :=
  vCycleSmoothWork k s + vCycleTauCurrentWork k s +
    ((∑ i ∈ Finset.range (k - 2), (1 / 4 : ℝ) ^ i * (2 * s)) + (1 / 4 : ℝ) ^ (k - 1) * s)

private lemma vCycleSmoothWork_succ (m : ℕ) (s : ℝ) :
    vCycleSmoothWork (m + 1) s = (8 / 3 : ℝ) * s - (5 / 3 : ℝ) * s / (4 : ℝ) ^ m := by
  induction m with
  | zero =>
      simp [vCycleSmoothWork]
      ring
  | succ m ih =>
      have h1 : vCycleSmoothWork (m + 2) s =
          (∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i * (2 * s)) +
            (1 / 4 : ℝ) ^ m * (2 * s) + (1 / 4 : ℝ) ^ (m + 1) * s := by
        simp [vCycleSmoothWork, Finset.sum_range_succ, add_assoc]
      have h0 : vCycleSmoothWork (m + 1) s =
          (∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i * (2 * s)) + (1 / 4 : ℝ) ^ m * s := by
        simp [vCycleSmoothWork]
      have hp : (1 / 4 : ℝ) ^ m = 1 / (4 : ℝ) ^ m := one_div_pow 4 m
      have hp1 : (1 / 4 : ℝ) ^ (m + 1) = 1 / ((4 : ℝ) ^ m * 4) := by
        rw [one_div_pow, pow_succ]
      rw [h1]
      have hsum : (∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i * (2 * s)) =
          vCycleSmoothWork (m + 1) s - (1 / 4 : ℝ) ^ m * s := by linarith [h0]
      rw [hsum, ih, hp, hp1, pow_succ]
      field_simp
      ring

/-- Closed-form evaluation of $k$-level V-cycle work units for all $k \ge 2$:
$\mathrm{vCycleWorkUnits}(k, s) = 6s - 10s / 4^{k-1}$. -/
theorem vCycleWorkUnits_eq_closed_form {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    vCycleWorkUnits k s = 6 * s - 10 * s / (4 : ℝ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hs1 := vCycleSmoothWork_succ (m + 1) s
  have hs3 : vCycleTauNextWork (m + 2) s =
      (8 / 3 : ℝ) * s - (5 / 3 : ℝ) * s / (4 : ℝ) ^ m := by
    have hEq : vCycleTauNextWork (m + 2) s = vCycleSmoothWork (m + 1) s := by
      simp [vCycleTauNextWork, vCycleSmoothWork]
    exact hEq.trans (vCycleSmoothWork_succ m s)
  have hsplit : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ i * (2 * s) =
      2 * s + ∑ i ∈ Finset.Ico 1 (n + 1), (1 / 4 : ℝ) ^ i * (2 * s) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), add_assoc]
  have hs2 : vCycleTauCurrentWork (m + 2) s = vCycleSmoothWork (m + 2) s - 2 * s := by
    have hm1 : m + 2 - 1 = m + 1 := rfl
    dsimp only [vCycleTauCurrentWork, vCycleSmoothWork]
    rw [hm1, hsplit m]
    ring
  change vCycleSmoothWork (m + 2) s + vCycleTauCurrentWork (m + 2) s +
      vCycleTauNextWork (m + 2) s = 6 * s - 10 * s / (4 : ℝ) ^ (m + 1)
  rw [hs2, hs1, hs3, pow_succ]
  field_simp
  ring

/-- Concrete two-level V-cycle work-unit evaluation ($k = 2, s = 2$): $4.5$ smoothing work units
plus $2.5$ $\tau$-correction work units equals $7$ total work units. -/
theorem vCycleWorkUnits_two_two :
    vCycleSmoothWork 2 2 = 9 / 2 ∧
      vCycleTauCurrentWork 2 2 + vCycleTauNextWork 2 2 = 5 / 2 ∧
      vCycleWorkUnits 2 2 = 7 := by
  refine ⟨by norm_num [vCycleSmoothWork], by norm_num [vCycleTauCurrentWork, vCycleTauNextWork], ?_⟩
  rw [vCycleWorkUnits_eq_closed_form (by decide : 2 ≤ 2) 2]
  norm_num

/-- Uniform hierarchy-depth upper bound: for every depth $k \ge 2$ and $s > 0$,
`vCycleWorkUnits k s < 6 * s`. -/
theorem vCycleWorkUnits_lt_six_mul {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s) :
    vCycleWorkUnits k s < 6 * s := by
  rw [vCycleWorkUnits_eq_closed_form hk s]
  have hpos : 0 < 10 * s / (4 : ℝ) ^ (k - 1) :=
    div_pos (by linarith) (pow_pos (by norm_num) (k - 1))
  linarith

/-- Discrepancy evaluation for `paperRawVCycleWorkUnits`: for $k \ge 3$ it evaluates to
$6s - 13s / 4^{k-1}$ (and at $k = 2, s = 2$ it evaluates to $11/2 \neq 7$), differing from
$6s - 10s / 4^{k-1}$ whenever $s \neq 0$, while still satisfying $< 6s$ for $s > 0$. -/
theorem paperRawVCycleWorkUnits_eq_and_ne {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : s ≠ 0) :
    paperRawVCycleWorkUnits k s = 6 * s - 13 * s / (4 : ℝ) ^ (k - 1) ∧
      paperRawVCycleWorkUnits k s ≠ 6 * s - 10 * s / (4 : ℝ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hm2 : m + 3 - 1 = m + 2 := rfl
  have hm1 : m + 3 - 2 = m + 1 := rfl
  have hdiff : paperRawVCycleWorkUnits (m + 3) s =
      vCycleWorkUnits (m + 3) s + ((1 / 4 : ℝ) ^ (m + 2) - (1 / 4 : ℝ) ^ (m + 1)) * s := by
    dsimp only [paperRawVCycleWorkUnits, vCycleWorkUnits, vCycleTauNextWork]
    rw [hm2, hm1]
    ring
  have hp1 : (1 / 4 : ℝ) ^ (m + 1) = 4 / (4 : ℝ) ^ (m + 2) := by
    rw [one_div_pow, pow_succ (4 : ℝ) (m + 1)]; field_simp
  have hp2 : (1 / 4 : ℝ) ^ (m + 2) = 1 / (4 : ℝ) ^ (m + 2) := one_div_pow 4 (m + 2)
  have hval : paperRawVCycleWorkUnits (m + 3) s = 6 * s - 13 * s / (4 : ℝ) ^ (m + 2) := by
    rw [hdiff, vCycleWorkUnits_eq_closed_form (by omega) s, hm2, hp1, hp2]
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [hm2, hval]
  intro hEq
  have hsub : (3 * s) / (4 : ℝ) ^ (m + 2) = 0 := by linear_combination -hEq
  have hpow : (4 : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3s : 3 * s = 0 := (div_eq_zero_iff.mp hsub).resolve_right hpow
  exact hs (by linarith)

end ConvolutionalAndWorkUnits

end Papers.arxiv_2211_06515
