module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh, Joshua
   A. Taylor, Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
   arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.Bhattacharyya
public import Papers.arxiv_2209_06760.InverterModel
public import Papers.arxiv_2209_06760.KalmanPosterior

/-!
# Discretized Inverter Modes, Affine Output Separation, and Horizon Gaussian Detection

Forward-Euler discretized fault-free and faulty inverter modes, the additive $dq$ perturbation
injection channel, exact affine impulse-response decomposition of the stacked horizon mean output
separation, multivariate Gaussian trajectory laws under `IsGaussianRealization`, MAP posterior
optimality (Eq. (16)), Theorem 1 Bhattacharyya risk upper bounds on sample trajectories, and
horizon monotonicity (Section IV-A) for Mohammad Pirani, Mehdi Hosseinzadeh, Joshua A. Taylor, and
Bruno Sinopoli, *Optimal Active Fault Detection in Inverter-Based Grids* (`arXiv:2209.06760v1`).

## Main declarations

- **Discretized Inverter Modes & Additive Perturbation Channel**:
  - `Papers.arxiv_2209_06760.faultFreeDiscreteMode`,
    `Papers.arxiv_2209_06760.faultyDiscreteMode`,
    `Papers.arxiv_2209_06760.inverterPerturbationMatrix`,
    `Papers.arxiv_2209_06760.twoAxisInput_eq_add_inverterPerturbationMatrix`.
- **Affine Impulse-Response Structure of Stacked Output Means**:
  - `Papers.arxiv_2209_06760.perturbedInput`, `Papers.arxiv_2209_06760.extendPerturbation`,
    `Papers.arxiv_2209_06760.modeMeanState_perturbedInput`,
    `Papers.arxiv_2209_06760.modeMeanState_extendPerturbation_eq`,
    `Papers.arxiv_2209_06760.stackedMarkovMatrix`,
    `Papers.arxiv_2209_06760.stackedOutputMean_perturbedInput`,
    `Papers.arxiv_2209_06760.outputMeanDiff`,
    `Papers.arxiv_2209_06760.outputMeanDiff_eq_affine`.
- **Horizon Gaussian Output Laws, Theorem 1 Risk Bounds & Horizon Monotonicity**:
  - `Papers.arxiv_2209_06760.horizonOutputGaussian`,
    `Papers.arxiv_2209_06760.hasLaw_horizonOutputGaussian`,
    `Papers.arxiv_2209_06760.bayesModePosterior_le_mapModeDetector_horizonOutputGaussian`,
    `Papers.arxiv_2209_06760.modeBhattacharyyaPhi`,
    `Papers.arxiv_2209_06760.modeBhattacharyyaBound`,
    `Papers.arxiv_2209_06760.modeBhattacharyyaPhi_nonneg`,
    `Papers.arxiv_2209_06760.detectionObjective_map_horizonOutputGaussian_le`,
    `Papers.arxiv_2209_06760.detectionObjective_map_horizonOutputGaussian_le_mul`,
    `Papers.arxiv_2209_06760.integral_loss_stackedModeOutputTrajectory_le`,
    `Papers.arxiv_2209_06760.integral_loss_stackedModeOutputTrajectory_le_mul`,
    `Papers.arxiv_2209_06760.modeBhattacharyyaPhi_mono_horizon`,
    `Papers.arxiv_2209_06760.modeBhattacharyyaBound_antitone_horizon`.

## Source correspondence

- Section II-D & Section III:
  `faultFreeDiscreteMode`, `faultyDiscreteMode`, `inverterPerturbationMatrix`,
  `twoAxisInput_eq_add_inverterPerturbationMatrix`.
- Section III (`Body.tex:253`, Eq. (16)):
  `bayesModePosterior_le_mapModeDetector_horizonOutputGaussian`.
- Section III-A:
  `perturbedInput`, `stackedMarkovMatrix`, `stackedOutputMean_perturbedInput`,
  `outputMeanDiff_eq_affine`, `horizonOutputGaussian`, `hasLaw_horizonOutputGaussian`,
  `modeBhattacharyyaPhi`, `modeBhattacharyyaBound`,
  `detectionObjective_map_horizonOutputGaussian_le`,
  `detectionObjective_map_horizonOutputGaussian_le_mul`,
  `integral_loss_stackedModeOutputTrajectory_le`.
- Section IV-A (`Body.tex:413`):
  `modeMeanState_extendPerturbation_eq`, `modeBhattacharyyaPhi_mono_horizon`,
  `modeBhattacharyyaBound_antitone_horizon`.

## Formalization notes

None.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2209_06760

/-! ### 1. Discretized Inverter Modes and Additive Perturbation Channel -/

section DiscretizedInverterModes

/-- Forward-Euler discretized fault-free discrete-time LTI state-space mode (`Fin 6` states,
`Fin 4` inputs, `Fin 2` outputs) obtained from `InverterCircuit` `p` with sampling step `Ts`. -/
noncomputable def faultFreeDiscreteMode (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 6 → ℝ) (cov0 covW : Matrix (Fin 6) (Fin 6) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) : DiscreteStateSpace (Fin 6) (Fin 4) (Fin 2) where
  A := eulerDiscA Ts (faultFreeMatA p)
  B := eulerDiscB Ts (faultFreeMatB p)
  C := faultFreeMatC
  mean0 := mean0
  cov0 := cov0
  covW := covW
  covV := covV

/-- Definitional unfolding of `faultFreeDiscreteMode`. -/
lemma faultFreeDiscreteMode_def (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 6 → ℝ) (cov0 covW : Matrix (Fin 6) (Fin 6) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    faultFreeDiscreteMode p Ts mean0 cov0 covW covV =
      { A := eulerDiscA Ts (faultFreeMatA p), B := eulerDiscB Ts (faultFreeMatB p),
        C := faultFreeMatC, mean0 := mean0, cov0 := cov0, covW := covW, covV := covV } := by rfl

@[simp, grind =] lemma faultFreeDiscreteMode_A (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 6 → ℝ) (cov0 covW : Matrix (Fin 6) (Fin 6) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    (faultFreeDiscreteMode p Ts mean0 cov0 covW covV).A = eulerDiscA Ts (faultFreeMatA p) := by rfl

@[simp, grind =] lemma faultFreeDiscreteMode_B (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 6 → ℝ) (cov0 covW : Matrix (Fin 6) (Fin 6) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    (faultFreeDiscreteMode p Ts mean0 cov0 covW covV).B = eulerDiscB Ts (faultFreeMatB p) := by rfl

@[simp, grind =] lemma faultFreeDiscreteMode_C (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 6 → ℝ) (cov0 covW : Matrix (Fin 6) (Fin 6) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    (faultFreeDiscreteMode p Ts mean0 cov0 covW covV).C = faultFreeMatC := by rfl

/-- Forward-Euler discretized faulty FCL-saturated discrete-time LTI state-space mode (`Fin 4`
states, `Fin 4` inputs, `Fin 2` outputs) obtained from `InverterCircuit` `p` with step `Ts`. -/
noncomputable def faultyDiscreteMode (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 4 → ℝ) (cov0 covW : Matrix (Fin 4) (Fin 4) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) : DiscreteStateSpace (Fin 4) (Fin 4) (Fin 2) where
  A := eulerDiscA Ts (faultyMatA p)
  B := eulerDiscB Ts (faultyMatB p)
  C := faultyMatC
  mean0 := mean0
  cov0 := cov0
  covW := covW
  covV := covV

/-- Definitional unfolding of `faultyDiscreteMode`. -/
lemma faultyDiscreteMode_def (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 4 → ℝ) (cov0 covW : Matrix (Fin 4) (Fin 4) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    faultyDiscreteMode p Ts mean0 cov0 covW covV =
      { A := eulerDiscA Ts (faultyMatA p), B := eulerDiscB Ts (faultyMatB p),
        C := faultyMatC, mean0 := mean0, cov0 := cov0, covW := covW, covV := covV } := by rfl

@[simp, grind =] lemma faultyDiscreteMode_A (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 4 → ℝ) (cov0 covW : Matrix (Fin 4) (Fin 4) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    (faultyDiscreteMode p Ts mean0 cov0 covW covV).A = eulerDiscA Ts (faultyMatA p) := by rfl

@[simp, grind =] lemma faultyDiscreteMode_B (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 4 → ℝ) (cov0 covW : Matrix (Fin 4) (Fin 4) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    (faultyDiscreteMode p Ts mean0 cov0 covW covV).B = eulerDiscB Ts (faultyMatB p) := by rfl

@[simp, grind =] lemma faultyDiscreteMode_C (p : InverterCircuit) (Ts : ℝ)
    (mean0 : Fin 4 → ℝ) (cov0 covW : Matrix (Fin 4) (Fin 4) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    (faultyDiscreteMode p Ts mean0 cov0 covW covV).C = faultyMatC := by rfl

/-- Injection matrix $E_{dq} \in \mathbb{R}^{4 \times 2}$ embedding a two-axis perturbation
$\Delta u = [\Delta u^d, \Delta u^q]^\top$ into the interleaved four-dimensional input vector
$[0, \Delta u^d, 0, \Delta u^q]^\top$. -/
def inverterPerturbationMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if (r = 1 ∧ c = 0) ∨ (r = 3 ∧ c = 1) then 1 else 0

lemma inverterPerturbationMatrix_def :
    inverterPerturbationMatrix =
      Matrix.of fun r c ↦ if (r = 1 ∧ c = 0) ∨ (r = 3 ∧ c = 1) then 1 else 0 := by rfl

@[simp, grind =] lemma inverterPerturbationMatrix_apply (r : Fin 4) (c : Fin 2) :
    inverterPerturbationMatrix r c = if (r = 1 ∧ c = 0) ∨ (r = 3 ∧ c = 1) then 1 else 0 := by rfl

/-- Additive decomposition of the interleaved two-axis input vector:
`twoAxisInput nom du = twoAxisInput nom 0 + inverterPerturbationMatrix *ᵥ du`. -/
theorem twoAxisInput_eq_add_inverterPerturbationMatrix (nom du : Fin 2 → ℝ) :
    twoAxisInput nom du = twoAxisInput nom 0 + inverterPerturbationMatrix *ᵥ du := by
  ext r; fin_cases r <;> simp [Matrix.mulVec_apply_eq_sum]

end DiscretizedInverterModes

/-! ### 2. Affine Impulse-Response Structure of Stacked Horizon Output Means -/

section AffineStackedOutputMean

/-- Perturbed control input sequence $u_k = u_{\mathrm{nom}, k} + E \Delta u_k$ combining a
nominal reference sequence `uNom` with an additive perturbation channel `E *ᵥ du k`. -/
def perturbedInput {nu np : Type*} [Fintype np] (uNom : ℕ → nu → ℝ)
    (E : Matrix nu np ℝ) (du : ℕ → np → ℝ) (k : ℕ) : nu → ℝ :=
  uNom k + E *ᵥ du k

lemma perturbedInput_def {nu np : Type*} [Fintype np] (uNom : ℕ → nu → ℝ)
    (E : Matrix nu np ℝ) (du : ℕ → np → ℝ) :
    perturbedInput uNom E du = fun k ↦ uNom k + E *ᵥ du k := by rfl

@[simp, grind =] lemma perturbedInput_apply {nu np : Type*} [Fintype np] (uNom : ℕ → nu → ℝ)
    (E : Matrix nu np ℝ) (du : ℕ → np → ℝ) (k : ℕ) :
    perturbedInput uNom E du k = uNom k + E *ᵥ du k := by rfl

/-- Zero-padded extension of a finite-horizon perturbation sequence `du : Fin N → np → ℝ` to all
time steps `k : ℕ`. -/
def extendPerturbation {np : Type*} (N : ℕ) (du : Fin N → np → ℝ) (k : ℕ) : np → ℝ :=
  if hk : k < N then du ⟨k, hk⟩ else 0

lemma extendPerturbation_def {np : Type*} (N : ℕ) (du : Fin N → np → ℝ) :
    extendPerturbation N du = fun k ↦ if hk : k < N then du ⟨k, hk⟩ else 0 := by rfl

@[simp, grind =] lemma extendPerturbation_of_lt {np : Type*} {N : ℕ} (du : Fin N → np → ℝ)
    {k : ℕ} (hk : k < N) :
    extendPerturbation N du k = du ⟨k, hk⟩ := by simp [extendPerturbation, hk]

@[simp, grind =] lemma extendPerturbation_of_ge {np : Type*} {N : ℕ} (du : Fin N → np → ℝ)
    {k : ℕ} (hk : N ≤ k) :
    extendPerturbation N du k = 0 := by simp [extendPerturbation, not_lt.mpr hk]

/-- Additive convolution decomposition of `modeMeanState` under `perturbedInput`:
$\bar{x}_{k|i}(u_{\mathrm{nom}} + E \Delta u) = \bar{x}_{k|i}(u_{\mathrm{nom}}) +
\sum_{j=0}^{k-1} A_i^{k-1-j} B_i E \Delta u_j$. -/
theorem modeMeanState_perturbedInput {nx nu nz np : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype np] (M : DiscreteStateSpace nx nu nz) (uNom : ℕ → nu → ℝ)
    (E : Matrix nu np ℝ) (du : ℕ → np → ℝ) (k : ℕ) :
    modeMeanState M (perturbedInput uNom E du) k =
      modeMeanState M uNom k +
        ∑ j ∈ Finset.range k, ((M.A ^ (k - 1 - j)) * M.B * E) *ᵥ du j := by
  rw [modeMeanState_eq_pow_add_sum M, modeMeanState_eq_pow_add_sum M, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [perturbedInput_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Prefix agreement of `modeMeanState` under zero-padded perturbations: if `N₁ ≤ N₂` and `du₂`
extends `du₁` on the first `N₁` steps (`du₂ (Fin.castLE hN k) = du₁ k`), then the mean states at
all steps `t ≤ N₁` coincide. -/
theorem modeMeanState_extendPerturbation_eq {nx nu nz np : Type*} [Fintype nx] [Fintype nu]
    [Fintype np] (M : DiscreteStateSpace nx nu nz) (uNom : ℕ → nu → ℝ) (E : Matrix nu np ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {du₁ : Fin N₁ → np → ℝ} {du₂ : Fin N₂ → np → ℝ}
    (hdu : ∀ k : Fin N₁, du₂ (Fin.castLE hN k) = du₁ k) {t : ℕ} (ht : t ≤ N₁) :
    modeMeanState M (perturbedInput uNom E (extendPerturbation N₂ du₂)) t =
      modeMeanState M (perturbedInput uNom E (extendPerturbation N₁ du₁)) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht1 : t < N₁ := ht
    have ht2 : t < N₂ := lt_of_lt_of_le ht1 hN
    have hpert : extendPerturbation N₂ du₂ t = extendPerturbation N₁ du₁ t := by
      rw [extendPerturbation_of_lt du₂ ht2, extendPerturbation_of_lt du₁ ht1]
      exact hdu ⟨t, ht1⟩
    rw [modeMeanState_succ, modeMeanState_succ, ih (Nat.le_of_lt ht1),
      perturbedInput_apply, perturbedInput_apply, hpert]

/-- Stacked horizon impulse-response (Toeplitz Markov) matrix mapping stacked perturbations
$\Delta u_{0:N-1} \in \mathbb{R}^{N \times n_p}$ to the induced mean output shift in
$\mathbb{R}^{(N+1) \times n_z}$. -/
def stackedMarkovMatrix {nx nu nz np : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (E : Matrix nu np ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × nz) (Fin N × np) ℝ :=
  Matrix.of fun p q ↦
    if q.1.val < p.1.val then (M.C * (M.A ^ (p.1.val - 1 - q.1.val)) * M.B * E) p.2 q.2 else 0

lemma stackedMarkovMatrix_def {nx nu nz np : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (E : Matrix nu np ℝ) (N : ℕ) :
    stackedMarkovMatrix M E N = Matrix.of fun p q ↦
      if q.1.val < p.1.val then
        (M.C * (M.A ^ (p.1.val - 1 - q.1.val)) * M.B * E) p.2 q.2
      else 0 := by
  have _ := M; rfl

@[simp, grind =] lemma stackedMarkovMatrix_apply {nx nu nz np : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] (M : DiscreteStateSpace nx nu nz) (E : Matrix nu np ℝ) (N : ℕ)
    (p : Fin (N + 1) × nz) (q : Fin N × np) :
    stackedMarkovMatrix M E N p q =
      if q.1.val < p.1.val then
        (M.C * (M.A ^ (p.1.val - 1 - q.1.val)) * M.B * E) p.2 q.2
      else 0 := by
  rfl

/-- Exact affine representation of the stacked horizon mean output vector
$\bar{y}_{0:N|i}(\Delta u_{0:N-1}) = \bar{y}_{0:N|i}(0) + G_i \Delta u_{0:N-1}$. -/
theorem stackedOutputMean_perturbedInput {nx nu nz np : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype np] (M : DiscreteStateSpace nx nu nz) (uNom : ℕ → nu → ℝ)
    (E : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) :
    stackedOutputMean M N (perturbedInput uNom E (extendPerturbation N du)) =
      stackedOutputMean M N uNom +
        stackedMarkovMatrix M E N *ᵥ (fun q : Fin N × np ↦ du q.1 q.2) := by
  ext ⟨t, r⟩
  simp only [stackedOutputMean_apply, Pi.add_apply, modeMeanState_perturbedInput, Matrix.mulVec_add]
  congr 1
  have hCsum : (M.C *ᵥ ∑ j ∈ Finset.range t.val,
        ((M.A ^ (t.val - 1 - j)) * M.B * E) *ᵥ extendPerturbation N du j) r =
      ∑ j ∈ Finset.range t.val,
        ((M.C * (M.A ^ (t.val - 1 - j)) * M.B * E) *ᵥ extendPerturbation N du j) r := by
    rw [show M.C *ᵥ ∑ j ∈ Finset.range t.val,
        ((M.A ^ (t.val - 1 - j)) * M.B * E) *ᵥ extendPerturbation N du j =
      ∑ j ∈ Finset.range t.val,
        M.C *ᵥ (((M.A ^ (t.val - 1 - j)) * M.B * E) *ᵥ extendPerturbation N du j) from
      map_sum M.C.mulVecLin _ _, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
  rw [hCsum]
  simp only [Matrix.mulVec, dotProduct, stackedMarkovMatrix_apply, Fintype.sum_prod_type]
  have hinner : ∀ k : Fin N,
      (∑ c : np, (if k.val < t.val then
          (M.C * (M.A ^ (t.val - 1 - k.val)) * M.B * E) r c else 0) * du k c) =
        if k.val < t.val then
          ((M.C * (M.A ^ (t.val - 1 - k.val)) * M.B * E) *ᵥ extendPerturbation N du k.val) r
        else 0 := fun k ↦ by
    by_cases hkt : k.val < t.val
    · simp only [hkt, ↓reduceIte, extendPerturbation_of_lt du k.isLt, Matrix.mulVec, dotProduct]
    · simp only [hkt, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  simp_rw [hinner, ← Finset.sum_filter]
  have him :
      (Finset.univ.filter fun k : Fin N ↦ k.val < t.val).image Fin.val = Finset.range t.val := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨k, hkt, hkj⟩ ↦ hkj ▸ hkt,
      fun hjt ↦ ⟨⟨j, lt_of_lt_of_le hjt (Nat.lt_succ_iff.mp t.isLt)⟩, hjt, rfl⟩⟩
  rw [← him, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h]
  rfl

/-- Expected stacked output separation $\bar{y}_{0:N|h}(\Delta u) - \bar{y}_{0:N|f}(\Delta u)$
between fault-free mode `Mh` and faulty mode `Mf`. -/
def outputMeanDiff {nxh nxf nu nz np : Type*} [Fintype nxh] [Fintype nxf] [Fintype nu] [Fintype np]
    (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) :
    Fin (N + 1) × nz → ℝ :=
  stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du)) -
    stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du))

lemma outputMeanDiff_def {nxh nxf nu nz np : Type*} [Fintype nxh] [Fintype nxf] [Fintype nu]
    [Fintype np] (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) :
    outputMeanDiff Mh Mf uNomH uNomF Eh Ef N du =
      stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du)) -
        stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du)) := by rfl

/-- Exact affine dependence of the expected output separation on $\Delta u_{0:N-1}$:
$\bar{y}_{0:N|h}(\Delta u) - \bar{y}_{0:N|f}(\Delta u) = d_0 + (G_h - G_f) \Delta u_{0:N-1}$. -/
theorem outputMeanDiff_eq_affine {nxh nxf nu nz np : Type*} [Fintype nxh] [DecidableEq nxh]
    [Fintype nxf] [DecidableEq nxf] [Fintype nu] [Fintype np]
    (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) :
    outputMeanDiff Mh Mf uNomH uNomF Eh Ef N du =
      (stackedOutputMean Mh N uNomH - stackedOutputMean Mf N uNomF) +
        (stackedMarkovMatrix Mh Eh N - stackedMarkovMatrix Mf Ef N) *ᵥ
          (fun q : Fin N × np ↦ du q.1 q.2) := by
  rw [outputMeanDiff_def, stackedOutputMean_perturbedInput Mh, stackedOutputMean_perturbedInput Mf,
    Matrix.sub_mulVec]
  abel

end AffineStackedOutputMean

/-! ### 3. Horizon Gaussian Output Laws and Theorem 1 Bhattacharyya Risk Bound -/

section HorizonGaussianDetection

/-- Multivariate Gaussian law of the stacked horizon output vector $y_{0:N|i} \sim
\mathcal{N}(\bar{y}_{0:N|i}(\Delta u_{0:N-1}), \Sigma_{y|i})$ under mode `M` and perturbation
sequence `du : Fin N → np → ℝ`. -/
noncomputable def horizonOutputGaussian {nx nu nz np : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (M : DiscreteStateSpace nx nu nz) (uNom : ℕ → nu → ℝ) (E : Matrix nu np ℝ)
    (N : ℕ) (du : Fin N → np → ℝ) : Measure (EuclideanSpace ℝ (Fin (N + 1) × nz)) :=
  multivariateGaussian
    (WithLp.toLp 2 (stackedOutputMean M N (perturbedInput uNom E (extendPerturbation N du))))
    (stackedOutputCov M N)

lemma horizonOutputGaussian_def {nx nu nz np : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (M : DiscreteStateSpace nx nu nz) (uNom : ℕ → nu → ℝ) (E : Matrix nu np ℝ)
    (N : ℕ) (du : Fin N → np → ℝ) :
    horizonOutputGaussian M uNom E N du =
      multivariateGaussian
        (WithLp.toLp 2 (stackedOutputMean M N (perturbedInput uNom E (extendPerturbation N du))))
        (stackedOutputCov M N) := by rfl

/-- Exact multivariate Gaussian trajectory law under `IsGaussianRealization`: for any well-posed
mode `M` and Gaussian state-space realization `(x₀, w, v)` on `P`, the stacked horizon output
trajectory under `perturbedInput uNom E (extendPerturbation N du)` has law
`horizonOutputGaussian M uNom E N du`. -/
theorem hasLaw_horizonOutputGaussian.{u} {nx nu nz : Type u} {Ω np : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : DiscreteStateSpace nx nu nz) (hM : M.IsWellPosed)
    (uNom : ℕ → nu → ℝ) (E : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (stackedModeOutputTrajectory M N
        (perturbedInput uNom E (extendPerturbation N du)) x₀ w v ω))
      (horizonOutputGaussian M uNom E N du) P :=
  hasLaw_stackedModeOutputTrajectory M hM N
    (perturbedInput uNom E (extendPerturbation N du)) hG

/-- Closed-form Bhattacharyya distance $\phi(\Delta u_{0:N-1})$ between the
stacked horizon output distributions of fault-free mode `Mh` and faulty mode `Mf`. -/
noncomputable def modeBhattacharyyaPhi {nxh nxf nu nz np : Type*} [Fintype nxh] [DecidableEq nxh]
    [Fintype nxf] [DecidableEq nxf] [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) : ℝ :=
  gaussianBhattacharyyaPhi
    (WithLp.toLp 2 (stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du))))
    (WithLp.toLp 2 (stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du))))
    (stackedOutputCov Mh N) (stackedOutputCov Mf N)

lemma modeBhattacharyyaPhi_def {nxh nxf nu nz np : Type*} [Fintype nxh] [DecidableEq nxh]
    [Fintype nxf] [DecidableEq nxf] [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) :
    modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du =
      gaussianBhattacharyyaPhi
        (WithLp.toLp 2 (stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du))))
        (WithLp.toLp 2 (stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du))))
        (stackedOutputCov Mh N) (stackedOutputCov Mf N) := by rfl

/-- Closed-form Bhattacharyya detection risk upper bound
$\hat{J}_d(\Delta u_{0:N-1}) = \sqrt{p_{0|h} p_{0|f}}\, e^{-\phi(\Delta u_{0:N-1})}$. -/
noncomputable def modeBhattacharyyaBound {nxh nxf nu nz np : Type*} [Fintype nxh] [DecidableEq nxh]
    [Fintype nxf] [DecidableEq nxf] [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) : ℝ :=
  gaussianBhattacharyyaBound ph pf
    (WithLp.toLp 2 (stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du))))
    (WithLp.toLp 2 (stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du))))
    (stackedOutputCov Mh N) (stackedOutputCov Mf N)

lemma modeBhattacharyyaBound_def {nxh nxf nu nz np : Type*} [Fintype nxh] [DecidableEq nxh]
    [Fintype nxf] [DecidableEq nxf] [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) :
    modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du =
      Real.sqrt (ph * pf) * Real.exp (-modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du) := by
  rw [modeBhattacharyyaBound, gaussianBhattacharyyaBound_def, modeBhattacharyyaPhi_def]

/-- Nonnegativity $\phi(\Delta u_{0:N-1}) \ge 0$ whenever both modes are
well-posed ($\Sigma_0 \succeq 0$, $\Sigma_w \succeq 0$, $\Sigma_v \succ 0$). -/
theorem modeBhattacharyyaPhi_nonneg {nxh nxf nu nz np : Type*} [Fintype nxh] [DecidableEq nxh]
    [Fintype nxf] [DecidableEq nxf] [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ) :
    0 ≤ modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du :=
  gaussianBhattacharyyaPhi_nonneg _ _
    (posDef_stackedOutputCov hMh N) (posDef_stackedOutputCov hMf N)

/-- **Theorem 1**: for well-posed fault-free and
faulty discrete-time LTI modes `Mh, Mf`, prior probabilities `ph, pf ≥ 0` with `ph + pf = 1`, and
any unit-bounded mode classification loss `loss`, the expected MAP detection objective
$J_d(\Delta u_{0:N-1})$ over the stacked horizon Gaussian output trajectory is bounded above by
$\hat{J}_d(\Delta u_{0:N-1}) = \sqrt{p_{0|h} p_{0|f}}\, e^{-\phi(\Delta u_{0:N-1})}$. -/
theorem detectionObjective_map_horizonOutputGaussian_le {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ)
    {loss : Bool → Bool → ℝ} (hLoss : IsUnitBoundedModeLoss loss) :
    let μh := horizonOutputGaussian Mh uNomH Eh N du
    let μf := horizonOutputGaussian Mf uNomF Ef N du
    let mh := WithLp.toLp 2
      (stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du)))
    let mf := WithLp.toLp 2
      (stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du)))
    detectionObjective ph pf μh μf loss
        (mapModeDetector ph pf
          (multivariateGaussianPDFReal mh (stackedOutputCov Mh N))
          (multivariateGaussianPDFReal mf (stackedOutputCov Mf N))) ≤
      modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du :=
  detectionObjective_map_multivariateGaussian_le hph hpf hsum _ _
    (posDef_stackedOutputCov hMh N) (posDef_stackedOutputCov hMf N) hLoss

/-- **General scaled Theorem 1 Bhattacharyya risk bound**: for well-posed modes `Mh, Mf`, prior
probabilities `ph, pf ≥ 0`, and any nonnegative diagonal-zero mode classification loss `loss`,
the expected MAP detection objective over `horizonOutputGaussian` is bounded above by
`max (loss true false) (loss false true)` times
`modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du`. -/
theorem detectionObjective_map_horizonOutputGaussian_le_mul {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ)
    {loss : Bool → Bool → ℝ} (hDiag : ∀ b, loss b b = 0)
    (hNonneg : ∀ b₁ b₂, 0 ≤ loss b₁ b₂) :
    let μh := horizonOutputGaussian Mh uNomH Eh N du
    let μf := horizonOutputGaussian Mf uNomF Ef N du
    let mh := WithLp.toLp 2
      (stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du)))
    let mf := WithLp.toLp 2
      (stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du)))
    detectionObjective ph pf μh μf loss
        (mapModeDetector ph pf
          (multivariateGaussianPDFReal mh (stackedOutputCov Mh N))
          (multivariateGaussianPDFReal mf (stackedOutputCov Mf N))) ≤
      max (loss true false) (loss false true) *
        modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du :=
  detectionObjective_map_multivariateGaussian_le_mul hph hpf _ _
    (posDef_stackedOutputCov hMh N) (posDef_stackedOutputCov hMf N) hDiag hNonneg

/-- **MAP posterior optimality (Eq. (16), `Body.tex:253`)**: for well-posed modes `Mh, Mf`,
normalized priors `ph, pf ≥ 0` with `ph + pf = 1`, and any stacked horizon observation
`y : EuclideanSpace ℝ (Fin (N + 1) × nz)`, `mapModeDetector` maximizes `bayesModePosterior` over
`i : Bool` with respect to the multivariate Gaussian densities of `horizonOutputGaussian`. -/
theorem bayesModePosterior_le_mapModeDetector_horizonOutputGaussian {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ)
    (i : Bool) (y : EuclideanSpace ℝ (Fin (N + 1) × nz)) :
    let mh := WithLp.toLp 2
      (stackedOutputMean Mh N (perturbedInput uNomH Eh (extendPerturbation N du)))
    let mf := WithLp.toLp 2
      (stackedOutputMean Mf N (perturbedInput uNomF Ef (extendPerturbation N du)))
    let fh := multivariateGaussianPDFReal mh (stackedOutputCov Mh N)
    let ff := multivariateGaussianPDFReal mf (stackedOutputCov Mf N)
    bayesModePosterior ph pf fh ff i y ≤
      bayesModePosterior ph pf fh ff (mapModeDetector ph pf fh ff y) y :=
  bayesModePosterior_le_mapModeDetector_of_density_pos hph hpf hsum i
    (multivariateGaussianPDFReal_pos (posDef_stackedOutputCov hMh N).det_pos _ y)
    (multivariateGaussianPDFReal_pos (posDef_stackedOutputCov hMf N).det_pos _ y)

/-- **Trajectory-level Theorem 1 Bhattacharyya risk bound**: for any
well-posed modes `Mh, Mf`, prior weights `ph, pf ≥ 0` with `ph + pf = 1`, unit-bounded loss `loss`,
and any Gaussian state-space realizations `(x₀h, wh, vh)` on `Ph` of `Mh` and `(x₀f, wf, vf)` on
`Pf` of `Mf`, the prior-weighted expected classification loss along the sample stacked output
trajectories under the Gaussian MAP detector `κHat` is at most
`modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du`. -/
theorem integral_loss_stackedModeOutputTrajectory_le.{u} {nxh nxf nu nz : Type u}
    {Ωh Ωf np : Type*} [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    [MeasurableSpace Ωh] {Ph : Measure Ωh} [MeasurableSpace Ωf] {Pf : Measure Ωf}
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ)
    {loss : Bool → Bool → ℝ} (hLoss : IsUnitBoundedModeLoss loss)
    {x₀h : Ωh → nxh → ℝ} {wh : ℕ → Ωh → nxh → ℝ} {vh : ℕ → Ωh → nz → ℝ}
    (hGh : IsGaussianRealization Mh.mean0 Mh.cov0 (fun _ ↦ Mh.covW) (fun _ ↦ Mh.covV)
      Ph x₀h wh vh)
    {x₀f : Ωf → nxf → ℝ} {wf : ℕ → Ωf → nxf → ℝ} {vf : ℕ → Ωf → nz → ℝ}
    (hGf : IsGaussianRealization Mf.mean0 Mf.cov0 (fun _ ↦ Mf.covW) (fun _ ↦ Mf.covV)
      Pf x₀f wf vf) :
    let uH := perturbedInput uNomH Eh (extendPerturbation N du)
    let uF := perturbedInput uNomF Ef (extendPerturbation N du)
    let mh := WithLp.toLp 2 (stackedOutputMean Mh N uH)
    let mf := WithLp.toLp 2 (stackedOutputMean Mf N uF)
    let fh := multivariateGaussianPDFReal mh (stackedOutputCov Mh N)
    let ff := multivariateGaussianPDFReal mf (stackedOutputCov Mf N)
    let κHat := mapModeDetector ph pf fh ff
    ph * ∫ ω, loss true (κHat (WithLp.toLp 2
        (stackedModeOutputTrajectory Mh N uH x₀h wh vh ω))) ∂Ph +
      pf * ∫ ω, loss false (κHat (WithLp.toLp 2
        (stackedModeOutputTrajectory Mf N uF x₀f wf vf ω))) ∂Pf ≤
      modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du := by
  intro uH uF mh mf fh ff κHat
  have hLawH := hasLaw_horizonOutputGaussian Mh hMh uNomH Eh N du hGh
  have hLawF := hasLaw_horizonOutputGaussian Mf hMf uNomF Ef N du hGf
  have hκ : Measurable κHat := measurable_mapModeDetector ph pf
    (measurable_multivariateGaussianPDFReal mh (stackedOutputCov Mh N))
    (measurable_multivariateGaussianPDFReal mf (stackedOutputCov Mf N))
  have hmeas_t : Measurable fun y : EuclideanSpace ℝ (Fin (N + 1) × nz) ↦ loss true (κHat y) :=
    (measurable_of_finite (loss true)).comp hκ
  have hmeas_f : Measurable fun y : EuclideanSpace ℝ (Fin (N + 1) × nz) ↦ loss false (κHat y) :=
    (measurable_of_finite (loss false)).comp hκ
  have hint_h : ∫ ω, loss true (κHat (WithLp.toLp 2
      (stackedModeOutputTrajectory Mh N uH x₀h wh vh ω))) ∂Ph =
      ∫ y, loss true (κHat y) ∂horizonOutputGaussian Mh uNomH Eh N du := by
    rw [← hLawH.map_eq, integral_map hLawH.aemeasurable hmeas_t.aestronglyMeasurable]
  have hint_f : ∫ ω, loss false (κHat (WithLp.toLp 2
      (stackedModeOutputTrajectory Mf N uF x₀f wf vf ω))) ∂Pf =
      ∫ y, loss false (κHat y) ∂horizonOutputGaussian Mf uNomF Ef N du := by
    rw [← hLawF.map_eq, integral_map hLawF.aemeasurable hmeas_f.aestronglyMeasurable]
  have hfin_h : IsFiniteMeasure (horizonOutputGaussian Mh uNomH Eh N du) := by
    rw [horizonOutputGaussian_def]; infer_instance
  have hfin_f : IsFiniteMeasure (horizonOutputGaussian Mf uNomF Ef N du) := by
    rw [horizonOutputGaussian_def]; infer_instance
  rw [hint_h, hint_f, ← detectionObjective_eq_add_integral hph hpf
    (horizonOutputGaussian Mh uNomH Eh N du) (horizonOutputGaussian Mf uNomF Ef N du) loss hκ]
  exact detectionObjective_map_horizonOutputGaussian_le hph hpf hsum hMh hMf uNomH uNomF Eh Ef N du
    hLoss

/-- **General scaled trajectory-level Theorem 1 Bhattacharyya risk bound**: for any
well-posed modes `Mh, Mf`, prior weights `ph, pf ≥ 0`, nonnegative diagonal-zero mode
classification loss `loss` (`∀ b, loss b b = 0`), and any Gaussian state-space realizations
`(x₀h, wh, vh)` on `Ph` of `Mh` and `(x₀f, wf, vf)` on `Pf` of `Mf`, the prior-weighted expected
classification loss along the sample stacked output trajectories under the Gaussian MAP detector
`κHat` is at most `max (loss true false) (loss false true)` times
`modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du`. -/
theorem integral_loss_stackedModeOutputTrajectory_le_mul.{u} {nxh nxf nu nz : Type u}
    {Ωh Ωf np : Type*} [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    [MeasurableSpace Ωh] {Ph : Measure Ωh} [MeasurableSpace Ωf] {Pf : Measure Ωf}
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (du : Fin N → np → ℝ)
    {loss : Bool → Bool → ℝ} (hDiag : ∀ b, loss b b = 0)
    (hNonneg : ∀ b₁ b₂, 0 ≤ loss b₁ b₂)
    {x₀h : Ωh → nxh → ℝ} {wh : ℕ → Ωh → nxh → ℝ} {vh : ℕ → Ωh → nz → ℝ}
    (hGh : IsGaussianRealization Mh.mean0 Mh.cov0 (fun _ ↦ Mh.covW) (fun _ ↦ Mh.covV)
      Ph x₀h wh vh)
    {x₀f : Ωf → nxf → ℝ} {wf : ℕ → Ωf → nxf → ℝ} {vf : ℕ → Ωf → nz → ℝ}
    (hGf : IsGaussianRealization Mf.mean0 Mf.cov0 (fun _ ↦ Mf.covW) (fun _ ↦ Mf.covV)
      Pf x₀f wf vf) :
    let uH := perturbedInput uNomH Eh (extendPerturbation N du)
    let uF := perturbedInput uNomF Ef (extendPerturbation N du)
    let mh := WithLp.toLp 2 (stackedOutputMean Mh N uH)
    let mf := WithLp.toLp 2 (stackedOutputMean Mf N uF)
    let fh := multivariateGaussianPDFReal mh (stackedOutputCov Mh N)
    let ff := multivariateGaussianPDFReal mf (stackedOutputCov Mf N)
    let κHat := mapModeDetector ph pf fh ff
    ph * ∫ ω, loss true (κHat (WithLp.toLp 2
        (stackedModeOutputTrajectory Mh N uH x₀h wh vh ω))) ∂Ph +
      pf * ∫ ω, loss false (κHat (WithLp.toLp 2
        (stackedModeOutputTrajectory Mf N uF x₀f wf vf ω))) ∂Pf ≤
      max (loss true false) (loss false true) *
        modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du := by
  intro uH uF mh mf fh ff κHat
  have hLawH := hasLaw_horizonOutputGaussian Mh hMh uNomH Eh N du hGh
  have hLawF := hasLaw_horizonOutputGaussian Mf hMf uNomF Ef N du hGf
  have hκ : Measurable κHat := measurable_mapModeDetector ph pf
    (measurable_multivariateGaussianPDFReal mh (stackedOutputCov Mh N))
    (measurable_multivariateGaussianPDFReal mf (stackedOutputCov Mf N))
  have hmeas_t : Measurable fun y : EuclideanSpace ℝ (Fin (N + 1) × nz) ↦ loss true (κHat y) :=
    (measurable_of_finite (loss true)).comp hκ
  have hmeas_f : Measurable fun y : EuclideanSpace ℝ (Fin (N + 1) × nz) ↦ loss false (κHat y) :=
    (measurable_of_finite (loss false)).comp hκ
  have hint_h : ∫ ω, loss true (κHat (WithLp.toLp 2
      (stackedModeOutputTrajectory Mh N uH x₀h wh vh ω))) ∂Ph =
      ∫ y, loss true (κHat y) ∂horizonOutputGaussian Mh uNomH Eh N du := by
    rw [← hLawH.map_eq, integral_map hLawH.aemeasurable hmeas_t.aestronglyMeasurable]
  have hint_f : ∫ ω, loss false (κHat (WithLp.toLp 2
      (stackedModeOutputTrajectory Mf N uF x₀f wf vf ω))) ∂Pf =
      ∫ y, loss false (κHat y) ∂horizonOutputGaussian Mf uNomF Ef N du := by
    rw [← hLawF.map_eq, integral_map hLawF.aemeasurable hmeas_f.aestronglyMeasurable]
  have hfin_h : IsFiniteMeasure (horizonOutputGaussian Mh uNomH Eh N du) := by
    rw [horizonOutputGaussian_def]; infer_instance
  have hfin_f : IsFiniteMeasure (horizonOutputGaussian Mf uNomF Ef N du) := by
    rw [horizonOutputGaussian_def]; infer_instance
  rw [hint_h, hint_f, ← detectionObjective_eq_add_integral hph hpf
    (horizonOutputGaussian Mh uNomH Eh N du) (horizonOutputGaussian Mf uNomF Ef N du) loss hκ]
  exact detectionObjective_map_horizonOutputGaussian_le_mul hph hpf hMh hMf uNomH uNomF Eh Ef N du
    hDiag hNonneg

/-- **Horizon monotonicity of Bhattacharyya distance (`Body.tex:413`)**: extending the detection
horizon from `N₁` to `N₂ ≥ N₁` along any compatible perturbation `du₂` satisfying
`du₂ (Fin.castLE hN k) = du₁ k` can only increase `modeBhattacharyyaPhi`. -/
theorem modeBhattacharyyaPhi_mono_horizon {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {du₁ : Fin N₁ → np → ℝ} {du₂ : Fin N₂ → np → ℝ}
    (hdu : ∀ k : Fin N₁, du₂ (Fin.castLE hN k) = du₁ k) :
    modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N₁ du₁ ≤
      modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N₂ du₂ := by
  let f : Fin (N₁ + 1) × nz → Fin (N₂ + 1) × nz :=
    fun p ↦ (Fin.castLE (Nat.succ_le_succ hN) p.1, p.2)
  have hf : Function.Injective f := fun p q hpq ↦
    Prod.ext (Fin.castLE_injective (Nat.succ_le_succ hN) (Prod.mk.inj hpq).1)
      (Prod.mk.inj hpq).2
  have hsub := gaussianBhattacharyyaPhi_submatrix_le
    (WithLp.toLp 2 (stackedOutputMean Mh N₂ (perturbedInput uNomH Eh (extendPerturbation N₂ du₂))))
    (WithLp.toLp 2 (stackedOutputMean Mf N₂ (perturbedInput uNomF Ef (extendPerturbation N₂ du₂))))
    (posDef_stackedOutputCov hMh N₂) (posDef_stackedOutputCov hMf N₂) hf
  have hmh :
      (WithLp.toLp 2 fun k ↦ (WithLp.toLp 2 (stackedOutputMean Mh N₂
          (perturbedInput uNomH Eh (extendPerturbation N₂ du₂)))) (f k)) =
        WithLp.toLp 2 (stackedOutputMean Mh N₁
          (perturbedInput uNomH Eh (extendPerturbation N₁ du₁))) := by
    ext ⟨t, j⟩
    simp only [f, stackedOutputMean_apply, Fin.val_castLE]
    rw [modeMeanState_extendPerturbation_eq Mh uNomH Eh hN hdu (Nat.lt_succ_iff.mp t.isLt)]
  have hmf :
      (WithLp.toLp 2 fun k ↦ (WithLp.toLp 2 (stackedOutputMean Mf N₂
          (perturbedInput uNomF Ef (extendPerturbation N₂ du₂)))) (f k)) =
        WithLp.toLp 2 (stackedOutputMean Mf N₁
          (perturbedInput uNomF Ef (extendPerturbation N₁ du₁))) := by
    ext ⟨t, j⟩
    simp only [f, stackedOutputMean_apply, Fin.val_castLE]
    rw [modeMeanState_extendPerturbation_eq Mf uNomF Ef hN hdu (Nat.lt_succ_iff.mp t.isLt)]
  have hSh : (stackedOutputCov Mh N₂).submatrix f f = stackedOutputCov Mh N₁ := by
    ext p q; simp [f]
  have hSf : (stackedOutputCov Mf N₂).submatrix f f = stackedOutputCov Mf N₁ := by
    ext p q; simp [f]
  rw [hmh, hmf, hSh, hSf] at hsub
  exact hsub

/-- **Horizon antitonicity of the Bhattacharyya detection risk bound (`Body.tex:413`)**:
extending the detection horizon from `N₁` to `N₂ ≥ N₁` along any compatible perturbation `du₂`
satisfying `du₂ (Fin.castLE hN k) = du₁ k` monotonically decreases `modeBhattacharyyaBound`. -/
theorem modeBhattacharyyaBound_antitone_horizon {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {du₁ : Fin N₁ → np → ℝ} {du₂ : Fin N₂ → np → ℝ}
    (hdu : ∀ k : Fin N₁, du₂ (Fin.castLE hN k) = du₁ k) :
    modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N₂ du₂ ≤
      modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N₁ du₁ := by
  rw [modeBhattacharyyaBound_def, modeBhattacharyyaBound_def]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (modeBhattacharyyaPhi_mono_horizon hMh hMf uNomH uNomF Eh Ef
      hN hdu)))
    (Real.sqrt_nonneg _)

end HorizonGaussianDetection

attribute [nolint defsWithUnderscore]
  faultFreeDiscreteMode faultyDiscreteMode inverterPerturbationMatrix perturbedInput
  extendPerturbation stackedMarkovMatrix outputMeanDiff horizonOutputGaussian
  modeBhattacharyyaPhi modeBhattacharyyaBound

end Papers.arxiv_2209_06760
