module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Patel, Deep Ray, Michael R. A.
   Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai, "Variationally Mimetic Operator Networks",
   arXiv:2209.12871, https://arxiv.org/abs/2209.12871. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12871.Architecture
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

/-!
# Error Decomposition, Training Bounds, and VarMiON Stability

Formalization of Sections 4.0–4.4 of Patel, Ray, Abdelmalik, Hughes, and Oberai,
*Variationally Mimetic Operator Networks* (`arXiv:2209.12871`): generalization error definitions,
four-term decomposition, solution-operator stability, numerical approximation and `L^∞` data
bounds, `ε_t`-trained network quadrature bounds, the vector `L²` Cauchy–Schwarz lemma, and the
VarMiON stability theorem under standard Lean axioms.

## Source correspondence

* Section 4 (Eqs. (4.1)–(4.6)): `genError`,
  `numApproxError`, `numNetError`, `solOpPerturb`, `netOpPerturb`, `genError_le_breakup`.
* Sections 4.1–4.2 (Assumptions 4.1–4.3, Eqs. (4.7)–(4.10)): `IsSolOpStable`, `IsNumApproxBounded`,
  `IsDataLinftyBounded`, `numErrConstTrain`, `numErrConstSpace`,
  `numErrConstTrain_le_numErrConstSpace`.
* Section 4.3 (Definition 4.1, Lemma 4.1, Eqs. (4.11)–(4.12)):
  `IsEpsTrained`, `trainQuadConstMax`, `empiricalLoss_lt_of_isEpsTrained`, `numNetError_train_le`,
  `numNetError_train_le_epsTrained`.
* Section 4.4 (Eqs. (4.13)–(4.20), Assumption 4.4, Lemma 4.2, Theorem 4.1):
  `norm_sampleVec_le_of_eLpNorm_top_open`, `norm_sampleVec_le_of_eLpNorm_top_closure`,
  `norm_sampleVec_le_of_eLpNorm_top_bdry`, `l2VecNorm`, `IsVarMiONBounded`,
  `l2DomainNorm_basisComb_le`, `IsBranchDLipschitz`, `varmionBranchDBound`,
  `branchD_spectralNorm_le`, `varmionBetaConst`, `varmionBetaTildeConst`, `varmionStabConst`,
  `varmion_stability_of_sensed_bounds`, `varmion_stability`.

## Formalization notes

* In Eq. (4.5), `P` is a typographical slip for the sensing operator `P̂` (as used in Eqs. (4.6)
  and (4.17)); `netOpPerturb` uses `M.evalSensed`.
* In Eq. (4.18) inside the proof of Theorem 4.1, the bound on `‖D(Θ̂)‖₂` has linear factor
  `2 L_D √k C_𝒯` (`varmionBranchDBound`, `branchD_spectralNorm_le`) rather than `2 L_D √k C_𝒯²`.
  See `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_12871

open MeasureTheory Matrix
open scoped BigOperators ENNReal

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Error definitions and four-term decomposition -/

section ErrorDefs
variable {d k k' p : ℕ} (Ω : Set (Euc d))
  (S ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ))
  (M : VarMiON d k k' p) (xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d)
  (f θ η f' θ' η' : Euc d → ℝ)

/-- Generalization error `‖𝒮(f, θ, η) - (𝒮̂ ∘ 𝒫̂)(f, θ, η)‖_{L²(Ω)}`. -/
def genError : ℝ := l2DomainNorm Ω (S f θ η - M.evalSensed xNodes xbNodes f θ η)
/-- Definitional expansion of `genError`. -/
theorem genError_def : genError Ω S M xNodes xbNodes f θ η =
    l2DomainNorm Ω (S f θ η - M.evalSensed xNodes xbNodes f θ η) := by rfl
/-- Nonnegativity of `genError`. -/
theorem genError_nonneg : 0 ≤ genError Ω S M xNodes xbNodes f θ η := l2DomainNorm_nonneg Ω _

/-- Numerical approximation error `‖𝒮(f, θ, η) - (𝒮^h ∘ 𝒫)(f, θ, η)‖_{L²(Ω)}`. -/
def numApproxError : ℝ := l2DomainNorm Ω (S f θ η - ShP f θ η)
/-- Definitional expansion of `numApproxError`. -/
theorem numApproxError_def :
    numApproxError Ω S ShP f θ η = l2DomainNorm Ω (S f θ η - ShP f θ η) := by rfl
/-- Nonnegativity of `numApproxError`. -/
theorem numApproxError_nonneg : 0 ≤ numApproxError Ω S ShP f θ η := l2DomainNorm_nonneg Ω _

/-- Network-to-solver error `‖(𝒮^h ∘ 𝒫)(f, θ, η) - (𝒮̂ ∘ 𝒫̂)(f, θ, η)‖_{L²(Ω)}`. -/
def numNetError : ℝ := l2DomainNorm Ω (ShP f θ η - M.evalSensed xNodes xbNodes f θ η)
/-- Definitional expansion of `numNetError`. -/
theorem numNetError_def : numNetError Ω ShP M xNodes xbNodes f θ η =
    l2DomainNorm Ω (ShP f θ η - M.evalSensed xNodes xbNodes f θ η) := by rfl
/-- Nonnegativity of `numNetError`. -/
theorem numNetError_nonneg : 0 ≤ numNetError Ω ShP M xNodes xbNodes f θ η := l2DomainNorm_nonneg Ω _

/-- Solution-operator perturbation `‖𝒮(f, θ, η) - 𝒮(f', θ', η')‖_{L²(Ω)}`. -/
def solOpPerturb : ℝ := l2DomainNorm Ω (S f θ η - S f' θ' η')
/-- Definitional expansion of `solOpPerturb`. -/
theorem solOpPerturb_def :
    solOpPerturb Ω S f θ η f' θ' η' = l2DomainNorm Ω (S f θ η - S f' θ' η') := by rfl
/-- Nonnegativity of `solOpPerturb`. -/
theorem solOpPerturb_nonneg : 0 ≤ solOpPerturb Ω S f θ η f' θ' η' := l2DomainNorm_nonneg Ω _
/-- Zero perturbation of `solOpPerturb` at identical inputs. -/
@[simp, grind =] theorem solOpPerturb_self : solOpPerturb Ω S f θ η f θ η = 0 := by
  simp [solOpPerturb]
/-- Symmetry of `solOpPerturb` in its input triples. -/
theorem solOpPerturb_comm : solOpPerturb Ω S f θ η f' θ' η' =
    solOpPerturb Ω S f' θ' η' f θ η := l2DomainNorm_sub_comm Ω _ _

/-- VarMiON operator perturbation `‖(𝒮̂ ∘ 𝒫̂)(f, θ, η) - (𝒮̂ ∘ 𝒫̂)(f', θ', η')‖_{L²(Ω)}`. -/
def netOpPerturb : ℝ :=
  l2DomainNorm Ω (M.evalSensed xNodes xbNodes f θ η - M.evalSensed xNodes xbNodes f' θ' η')
/-- Definitional expansion of `netOpPerturb`. -/
theorem netOpPerturb_def : netOpPerturb Ω M xNodes xbNodes f θ η f' θ' η' =
    l2DomainNorm Ω (M.evalSensed xNodes xbNodes f θ η - M.evalSensed xNodes xbNodes f' θ' η') := by
  rfl
/-- Nonnegativity of `netOpPerturb`. -/
theorem netOpPerturb_nonneg : 0 ≤ netOpPerturb Ω M xNodes xbNodes f θ η f' θ' η' :=
  l2DomainNorm_nonneg Ω _
/-- Zero perturbation of `netOpPerturb` at identical inputs. -/
@[simp, grind =] theorem netOpPerturb_self : netOpPerturb Ω M xNodes xbNodes f θ η f θ η = 0 := by
  simp [netOpPerturb]
/-- Symmetry of `netOpPerturb` in its input triples. -/
theorem netOpPerturb_comm : netOpPerturb Ω M xNodes xbNodes f θ η f' θ' η' =
    netOpPerturb Ω M xNodes xbNodes f' θ' η' f θ η := l2DomainNorm_sub_comm Ω _ _
end ErrorDefs

/-- Four-term triangle-inequality breakup of the generalization error around `(fj, θj, ηj)`. -/
theorem genError_le_breakup {d k k' p : ℕ} {Ω : Set (Euc d)}
    {S ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ)}
    {M : VarMiON d k k' p} {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d}
    {f θ η fj θj ηj : Euc d → ℝ}
    (hS : MemLp (S f θ η) 2 (volume.restrict Ω)) (hSj : MemLp (S fj θj ηj) 2 (volume.restrict Ω))
    (hShPj : MemLp (ShP fj θj ηj) 2 (volume.restrict Ω))
    (hMj : MemLp (M.evalSensed xNodes xbNodes fj θj ηj) 2 (volume.restrict Ω))
    (hM : MemLp (M.evalSensed xNodes xbNodes f θ η) 2 (volume.restrict Ω)) :
    genError Ω S M xNodes xbNodes f θ η ≤
      solOpPerturb Ω S f θ η fj θj ηj + numApproxError Ω S ShP fj θj ηj +
        numNetError Ω ShP M xNodes xbNodes fj θj ηj +
        netOpPerturb Ω M xNodes xbNodes fj θj ηj f θ η := by
  have h1 := l2DomainNorm_sub_le_of_memLp hS hSj hM
  have h2 := l2DomainNorm_sub_le_of_memLp hSj hShPj hM
  have h3 := l2DomainNorm_sub_le_of_memLp hShPj hMj hM
  rw [genError_def, solOpPerturb_def, numApproxError_def, numNetError_def, netOpPerturb_def]
  linarith

/-! ### Stability, numerical approximation, and `L^∞` data-bound assumptions -/

section AssumptionsAndConstants
variable {d : ℕ} (Ω Γη : Set (Euc d)) (μη : Measure (Euc d)) (ℱ 𝒯 𝒩 : Set (Euc d → ℝ))
  (S ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ))
  (Ch : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ) (Cstab εh CF CT CN : ℝ)

/-- Stability of the exact solution operator `𝒮` with respect to bulk and boundary `L²` norms. -/
def IsSolOpStable : Prop :=
  0 ≤ Cstab ∧ ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, ∀ f' ∈ ℱ, ∀ θ' ∈ 𝒯, ∀ η' ∈ 𝒩,
    solOpPerturb Ω S f θ η f' θ' η' ≤
      Cstab * (l2DomainNorm Ω (f - f') + l2DomainNorm Ω (θ - θ') + l2BdryNorm Γη μη (η - η'))
/-- Definitional expansion of `IsSolOpStable`. -/
theorem isSolOpStable_def : IsSolOpStable Ω Γη μη ℱ 𝒯 𝒩 S Cstab =
    (0 ≤ Cstab ∧ ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, ∀ f' ∈ ℱ, ∀ θ' ∈ 𝒯, ∀ η' ∈ 𝒩,
      solOpPerturb Ω S f θ η f' θ' η' ≤ Cstab * (l2DomainNorm Ω (f - f') +
        l2DomainNorm Ω (θ - θ') + l2BdryNorm Γη μη (η - η'))) := by rfl
/-- Characterization of `IsSolOpStable`. -/
@[simp, grind =] theorem isSolOpStable_iff : IsSolOpStable Ω Γη μη ℱ 𝒯 𝒩 S Cstab ↔
    0 ≤ Cstab ∧ ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, ∀ f' ∈ ℱ, ∀ θ' ∈ 𝒯, ∀ η' ∈ 𝒩,
      solOpPerturb Ω S f θ η f' θ' η' ≤ Cstab * (l2DomainNorm Ω (f - f') +
        l2DomainNorm Ω (θ - θ') + l2BdryNorm Γη μη (η - η')) := by rfl

/-- Numerical solver approximation bound `‖𝒮 - 𝒮^h ∘ 𝒫‖_{L²(Ω)} < C_h(f, θ, η) * ε_h`. -/
def IsNumApproxBounded : Prop :=
  0 < εh ∧ ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, numApproxError Ω S ShP f θ η < Ch f θ η * εh
/-- Definitional expansion of `IsNumApproxBounded`. -/
theorem isNumApproxBounded_def : IsNumApproxBounded Ω ℱ 𝒯 𝒩 S ShP Ch εh =
    (0 < εh ∧ ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, numApproxError Ω S ShP f θ η < Ch f θ η * εh) := by rfl
/-- Characterization of `IsNumApproxBounded`. -/
@[simp, grind =] theorem isNumApproxBounded_iff : IsNumApproxBounded Ω ℱ 𝒯 𝒩 S ShP Ch εh ↔
    0 < εh ∧ ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, numApproxError Ω S ShP f θ η < Ch f θ η * εh := by rfl

/-- Essential-supremum (`L^∞`) boundedness of the bulk, material, and boundary data sets. -/
def IsDataLinftyBounded : Prop :=
  0 ≤ CF ∧ 0 ≤ CT ∧ 0 ≤ CN ∧ (∀ f ∈ ℱ, eLpNorm f ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CF) ∧
    (∀ θ ∈ 𝒯, eLpNorm θ ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CT) ∧
    (∀ η ∈ 𝒩, eLpNorm η ⊤ (μη.restrict Γη) ≤ ENNReal.ofReal CN)
/-- Definitional expansion of `IsDataLinftyBounded`. -/
theorem isDataLinftyBounded_def : IsDataLinftyBounded Ω Γη μη ℱ 𝒯 𝒩 CF CT CN =
    (0 ≤ CF ∧ 0 ≤ CT ∧ 0 ≤ CN ∧ (∀ f ∈ ℱ, eLpNorm f ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CF) ∧
      (∀ θ ∈ 𝒯, eLpNorm θ ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CT) ∧
      (∀ η ∈ 𝒩, eLpNorm η ⊤ (μη.restrict Γη) ≤ ENNReal.ofReal CN)) := by rfl
/-- Characterization of `IsDataLinftyBounded`. -/
@[simp, grind =] theorem isDataLinftyBounded_iff : IsDataLinftyBounded Ω Γη μη ℱ 𝒯 𝒩 CF CT CN ↔
    0 ≤ CF ∧ 0 ≤ CT ∧ 0 ≤ CN ∧ (∀ f ∈ ℱ, eLpNorm f ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CF) ∧
      (∀ θ ∈ 𝒯, eLpNorm θ ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CT) ∧
      (∀ η ∈ 𝒩, eLpNorm η ⊤ (μη.restrict Γη) ≤ ENNReal.ofReal CN) := by rfl

/-- Supremum numerical error constant `C_{h,𝕏} = sup_{(f,θ,η) ∈ 𝕏} C_h(f, θ, η)`. -/
def numErrConstSpace : ℝ := sSup {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩, Ch f θ η = r}
/-- Definitional expansion of `numErrConstSpace`. -/
theorem numErrConstSpace_def :
    numErrConstSpace ℱ 𝒯 𝒩 Ch = sSup {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩, Ch f θ η = r} := by rfl
end AssumptionsAndConstants

section TrainConstDefs
variable {d J : ℕ} [NeZero J] (W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ))
  (Ch : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ)

/-- Maximum numerical error constant `C_{h,𝕊} = max_j C_h(f_j, θ_j, η_j)` over training data. -/
def numErrConstTrain : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ Ch (W j).1 (W j).2.1 (W j).2.2
/-- Definitional expansion of `numErrConstTrain`. -/
theorem numErrConstTrain_def : numErrConstTrain W Ch =
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ Ch (W j).1 (W j).2.1 (W j).2.2 := by rfl
/-- Each training sample's numerical error constant is bounded above by `numErrConstTrain`. -/
theorem le_numErrConstTrain (j : Fin J) : Ch (W j).1 (W j).2.1 (W j).2.2 ≤ numErrConstTrain W Ch :=
  Finset.le_sup' (fun i ↦ Ch (W i).1 (W i).2.1 (W i).2.2) (Finset.mem_univ j)
end TrainConstDefs

section ConstantTheorems
variable {d J : ℕ} {Ω : Set (Euc d)} {ℱ 𝒯 𝒩 : Set (Euc d → ℝ)}
  {S ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ)}
  {W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ)}
  {Ch : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ} {εh : ℝ}

/-- Any data triple's numerical error constant is bounded above by `numErrConstSpace`. -/
theorem le_numErrConstSpace {f θ η : Euc d → ℝ}
    (hbdd : BddAbove {r | ∃ f' ∈ ℱ, ∃ θ' ∈ 𝒯, ∃ η' ∈ 𝒩, Ch f' θ' η' = r})
    (hf : f ∈ ℱ) (hθ : θ ∈ 𝒯) (hη : η ∈ 𝒩) : Ch f θ η ≤ numErrConstSpace ℱ 𝒯 𝒩 Ch :=
  le_csSup hbdd ⟨f, hf, θ, hθ, η, hη, rfl⟩
/-- The training-set constant `numErrConstTrain` never exceeds `numErrConstSpace`. -/
theorem numErrConstTrain_le_numErrConstSpace [NeZero J]
    (hW : ∀ j, (W j).1 ∈ ℱ ∧ (W j).2.1 ∈ 𝒯 ∧ (W j).2.2 ∈ 𝒩)
    (hbdd : BddAbove {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩, Ch f θ η = r}) :
    numErrConstTrain W Ch ≤ numErrConstSpace ℱ 𝒯 𝒩 Ch :=
  Finset.sup'_le _ _ fun j _ ↦ le_numErrConstSpace hbdd (hW j).1 (hW j).2.1 (hW j).2.2
/-- Under `IsNumApproxBounded`, `Ch f θ η` is strictly positive on `ℱ × 𝒯 × 𝒩`. -/
theorem ch_pos_of_isNumApproxBounded {f θ η : Euc d → ℝ}
    (hnum : IsNumApproxBounded Ω ℱ 𝒯 𝒩 S ShP Ch εh) (hf : f ∈ ℱ) (hθ : θ ∈ 𝒯) (hη : η ∈ 𝒩) :
    0 < Ch f θ η :=
  pos_of_mul_pos_left ((numApproxError_nonneg Ω S ShP f θ η).trans_lt (hnum.2 f hf θ hθ η hη))
    hnum.1.le
/-- Under `IsNumApproxBounded`, the error at `W j` is below `numErrConstTrain W Ch * εh`. -/
theorem numApproxError_train_lt [NeZero J] {j : Fin J}
    (hnum : IsNumApproxBounded Ω ℱ 𝒯 𝒩 S ShP Ch εh)
    (hf : (W j).1 ∈ ℱ) (hθ : (W j).2.1 ∈ 𝒯) (hη : (W j).2.2 ∈ 𝒩) :
    numApproxError Ω S ShP (W j).1 (W j).2.1 (W j).2.2 < numErrConstTrain W Ch * εh :=
  (hnum.2 _ hf _ hθ _ hη).trans_le
    (mul_le_mul_of_nonneg_right (le_numErrConstTrain W Ch j) hnum.1.le)
end ConstantTheorems

/-! ### `ε_t`-trained networks and quadrature training error bounds -/

section TrainingDefs
variable {d k k' p L J : ℕ} (outNodes : Fin L → Euc d) (outWeights : Fin L → ℝ)
  (W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ))
  (ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ))
  (M : VarMiON d k k' p) (xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d)
  (εt : ℝ) (CQ : (Euc d → ℝ) → ℝ)

/-- An `ε_t`-trained VarMiON satisfies `Π_j < ε_t` on every training sample `j`, with `ε_t > 0`. -/
def IsEpsTrained : Prop :=
  0 < εt ∧ ∀ j : Fin J, sampleLoss outNodes outWeights (ShP (W j).1 (W j).2.1 (W j).2.2)
    (M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) < εt
/-- Definitional expansion of `IsEpsTrained`. -/
theorem isEpsTrained_def : IsEpsTrained outNodes outWeights W ShP M xNodes xbNodes εt =
    (0 < εt ∧ ∀ j : Fin J, sampleLoss outNodes outWeights (ShP (W j).1 (W j).2.1 (W j).2.2)
      (M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) < εt) := by rfl
/-- Characterization of `IsEpsTrained`. -/
@[simp, grind =] theorem isEpsTrained_iff :
    IsEpsTrained outNodes outWeights W ShP M xNodes xbNodes εt ↔
      0 < εt ∧ ∀ j : Fin J, sampleLoss outNodes outWeights (ShP (W j).1 (W j).2.1 (W j).2.2)
        (M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) < εt := by rfl

/-- Maximum quadrature error constant `C_{Q,𝕊} = max_j C_Q(e_j)` across the training samples. -/
def trainQuadConstMax [NeZero J] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦
    CQ (ShP (W j).1 (W j).2.1 (W j).2.2 - M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)
/-- Definitional expansion of `trainQuadConstMax`. -/
theorem trainQuadConstMax_def [NeZero J] : trainQuadConstMax W ShP M xNodes xbNodes CQ =
    Finset.univ.sup' Finset.univ_nonempty fun j ↦
      CQ (ShP (W j).1 (W j).2.1 (W j).2.2 -
        M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) := by rfl
/-- Each training sample's quadrature constant is bounded above by `trainQuadConstMax`. -/
theorem le_trainQuadConstMax [NeZero J] (j : Fin J) :
    CQ (ShP (W j).1 (W j).2.1 (W j).2.2 -
        M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) ≤
      trainQuadConstMax W ShP M xNodes xbNodes CQ :=
  Finset.le_sup' (fun i ↦ CQ (ShP (W i).1 (W i).2.1 (W i).2.2 -
    M.evalSensed xNodes xbNodes (W i).1 (W i).2.1 (W i).2.2)) (Finset.mem_univ j)
end TrainingDefs

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := Real.sq_sqrt ha; have := Real.sq_sqrt hb
  have : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  nlinarith

section TrainingTheorems
variable {d k k' p L J : ℕ} {Ω : Set (Euc d)}
  {outNodes : Fin L → Euc d} {outWeights : Fin L → ℝ}
  {W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ)}
  {ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ)}
  {M : VarMiON d k k' p} {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d}
  {εt γ : ℝ} {CQ : (Euc d → ℝ) → ℝ}

/-- For an `ε_t`-trained VarMiON with `[NeZero J]`, the empirical loss is strictly below `ε_t`. -/
theorem empiricalLoss_lt_of_isEpsTrained [NeZero J]
    (htrain : IsEpsTrained outNodes outWeights W ShP M xNodes xbNodes εt) :
    empiricalLoss outNodes outWeights (fun j ↦ ShP (W j).1 (W j).2.1 (W j).2.2)
      (fun j ↦ M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) < εt :=
  empiricalLoss_lt_of_forall_sampleLoss_lt htrain.2

/-- Quadrature bound on `numNetError` at a sample via `sampleLoss` and `√(C_Q(e)) / L^(γ / 2)`. -/
theorem numNetError_le_sqrt_sampleLoss [NeZero L] {f θ η : Euc d → ℝ}
    (hw : ∀ l, 0 ≤ outWeights l)
    (he_lp : MemLp (ShP f θ η - M.evalSensed xNodes xbNodes f θ η) 2 (volume.restrict Ω))
    (hquad : IsSqQuadApprox Ω volume outNodes outWeights γ CQ
      (ShP f θ η - M.evalSensed xNodes xbNodes f θ η)) :
    numNetError Ω ShP M xNodes xbNodes f θ η ≤
      Real.sqrt (sampleLoss outNodes outWeights (ShP f θ η) (M.evalSensed xNodes xbNodes f θ η)) +
        Real.sqrt (CQ (ShP f θ η - M.evalSensed xNodes xbNodes f θ η)) / (L : ℝ) ^ (γ / 2) := by
  set u := ShP f θ η; set uhat := M.evalSensed xNodes xbNodes f θ η
  have hcq : 0 ≤ CQ (u - uhat) := cq_nonneg_of_isSqQuadApprox hquad
  have hloss : 0 ≤ sampleLoss outNodes outWeights u uhat := sampleLoss_nonneg hw u uhat
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hint : ∫ x in Ω, ((u - uhat) x) ^ 2 ≤
      sampleLoss outNodes outWeights u uhat + CQ (u - uhat) / (L : ℝ) ^ γ := by
    rw [sampleLoss_eq_sum_sub_sq]; exact isSqQuadApprox_integral_le hquad
  have hsqrt_div : Real.sqrt (CQ (u - uhat) / (L : ℝ) ^ γ) =
      Real.sqrt (CQ (u - uhat)) / (L : ℝ) ^ (γ / 2) := by
    rw [Real.sqrt_div hcq]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_nn, show γ * (1 / 2 : ℝ) = γ / 2 by ring]
  rw [numNetError_def, l2DomainNorm_eq_sqrt_integral he_lp, ← hsqrt_div]
  exact (Real.sqrt_le_sqrt hint).trans
    (sqrt_add_le_sqrt_add_sqrt hloss (div_nonneg hcq (Real.rpow_nonneg hL_nn γ)))

/-- Upper bound on per-sample loss plus quadrature error via `ε_t` and `trainQuadConstMax`. -/
theorem sqrt_sampleLoss_le_epsTrained [NeZero J] (CQ : (Euc d → ℝ) → ℝ)
    (htrain : IsEpsTrained outNodes outWeights W ShP M xNodes xbNodes εt) (j : Fin J) :
    Real.sqrt (sampleLoss outNodes outWeights (ShP (W j).1 (W j).2.1 (W j).2.2)
        (M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) +
        Real.sqrt (CQ (ShP (W j).1 (W j).2.1 (W j).2.2 -
          M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) / (L : ℝ) ^ (γ / 2) ≤
      Real.sqrt εt +
        Real.sqrt (trainQuadConstMax W ShP M xNodes xbNodes CQ) / (L : ℝ) ^ (γ / 2) :=
  add_le_add (Real.sqrt_le_sqrt (htrain.2 j).le) <| div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (le_trainQuadConstMax W ShP M xNodes xbNodes CQ j))
    (Real.rpow_nonneg (Nat.cast_nonneg L) (γ / 2))

/-- Two-step training-error estimate bounding `numNetError` at training sample `j` via per-sample
loss and then via `√ε_t + √C_{Q,𝕊} / L^(γ / 2)`. -/
theorem numNetError_train_le [NeZero J] [NeZero L] {j : Fin J}
    (htrain : IsEpsTrained outNodes outWeights W ShP M xNodes xbNodes εt)
    (hw : ∀ l, 0 ≤ outWeights l)
    (he_lp : MemLp (ShP (W j).1 (W j).2.1 (W j).2.2 -
      M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) 2 (volume.restrict Ω))
    (hquad : IsSqQuadApprox Ω volume outNodes outWeights γ CQ
      (ShP (W j).1 (W j).2.1 (W j).2.2 -
        M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) :
    numNetError Ω ShP M xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2 ≤
        Real.sqrt (sampleLoss outNodes outWeights (ShP (W j).1 (W j).2.1 (W j).2.2)
          (M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) +
          Real.sqrt (CQ (ShP (W j).1 (W j).2.1 (W j).2.2 -
            M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) / (L : ℝ) ^ (γ / 2) ∧
      Real.sqrt (sampleLoss outNodes outWeights (ShP (W j).1 (W j).2.1 (W j).2.2)
        (M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) +
        Real.sqrt (CQ (ShP (W j).1 (W j).2.1 (W j).2.2 -
          M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) / (L : ℝ) ^ (γ / 2) ≤
        Real.sqrt εt +
          Real.sqrt (trainQuadConstMax W ShP M xNodes xbNodes CQ) / (L : ℝ) ^ (γ / 2) :=
  ⟨numNetError_le_sqrt_sampleLoss hw he_lp hquad, sqrt_sampleLoss_le_epsTrained CQ htrain j⟩

/-- Combined training-error estimate `numNetError ≤ √ε_t + √C_{Q,𝕊} / L^(γ / 2)`. -/
theorem numNetError_train_le_epsTrained [NeZero J] [NeZero L] {j : Fin J}
    (htrain : IsEpsTrained outNodes outWeights W ShP M xNodes xbNodes εt)
    (hw : ∀ l, 0 ≤ outWeights l)
    (he_lp : MemLp (ShP (W j).1 (W j).2.1 (W j).2.2 -
      M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2) 2 (volume.restrict Ω))
    (hquad : IsSqQuadApprox Ω volume outNodes outWeights γ CQ
      (ShP (W j).1 (W j).2.1 (W j).2.2 -
        M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2)) :
    numNetError Ω ShP M xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2 ≤
      Real.sqrt εt +
        Real.sqrt (trainQuadConstMax W ShP M xNodes xbNodes CQ) / (L : ℝ) ^ (γ / 2) :=
  (numNetError_train_le htrain hw he_lp hquad).1.trans
    (numNetError_train_le htrain hw he_lp hquad).2
end TrainingTheorems

/-! ### Sensed-vector bounds, vector `L²` norm, and Cauchy–Schwarz inequality -/

section SensedBounds
variable {d k k' : ℕ} {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)} {ℱ 𝒯 𝒩 : Set (Euc d → ℝ)}
  {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d} {f θ η : Euc d → ℝ} {CF CT CN : ℝ}

/-- Sensed Euclidean norm bound `‖sampleVec xNodes f‖ ≤ √k * CF` on an open domain `Ω`. -/
theorem norm_sampleVec_le_of_eLpNorm_top_open (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hCF : 0 ≤ CF) (hbound : eLpNorm f ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CF)
    (hx : ∀ i, xNodes i ∈ Ω) : ‖sampleVec xNodes f‖ ≤ Real.sqrt (k : ℝ) * CF :=
  norm_sampleVec_le_sqrt_mul hCF fun i ↦ abs_le_of_eLpNorm_top_le_open hΩ hf hCF hbound (hx i)
/-- Sensed Euclidean norm bound `‖sampleVec xNodes θ‖ ≤ √k * CT` on `closure Ω`. -/
theorem norm_sampleVec_le_of_eLpNorm_top_closure (hΩ : IsOpen Ω)
    (hθ : ContinuousOn θ (closure Ω)) (hCT : 0 ≤ CT)
    (hbound : eLpNorm θ ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal CT)
    (hx : ∀ i, xNodes i ∈ closure Ω) : ‖sampleVec xNodes θ‖ ≤ Real.sqrt (k : ℝ) * CT :=
  norm_sampleVec_le_sqrt_mul hCT fun i ↦ abs_le_of_eLpNorm_top_le_closure hΩ hθ hCT hbound (hx i)
/-- Sensed Euclidean norm bound `‖sampleVec xbNodes η‖ ≤ √k' * CN` on a boundary set `Γη`. -/
theorem norm_sampleVec_le_of_eLpNorm_top_bdry (hpos : IsRelOpenPosMeasure Γη μη)
    (hΓ : MeasurableSet Γη) (hη : ContinuousOn η Γη) (hCN : 0 ≤ CN)
    (hbound : eLpNorm η ⊤ (μη.restrict Γη) ≤ ENNReal.ofReal CN) (hxb : ∀ i, xbNodes i ∈ Γη) :
    ‖sampleVec xbNodes η‖ ≤ Real.sqrt (k' : ℝ) * CN :=
  norm_sampleVec_le_sqrt_mul hCN fun i ↦
    abs_le_of_eLpNorm_top_le_bdry hpos hΓ hη hCN hbound (hxb i)
/-- Combined sensed-vector Euclidean norm bounds from `IsDataLinftyBounded`. -/
theorem sensed_bounds_of_isDataLinftyBounded (hbnd : IsDataLinftyBounded Ω Γη μη ℱ 𝒯 𝒩 CF CT CN)
    (hΩ : IsOpen Ω) (hpos : IsRelOpenPosMeasure Γη μη) (hΓ : MeasurableSet Γη)
    (hx : ∀ i, xNodes i ∈ Ω) (hxb : ∀ i, xbNodes i ∈ Γη)
    (hf_mem : f ∈ ℱ) (hθ_mem : θ ∈ 𝒯) (hη_mem : η ∈ 𝒩)
    (hf_cont : ContinuousOn f Ω) (hθ_cont : ContinuousOn θ (closure Ω))
    (hη_cont : ContinuousOn η Γη) :
    ‖sampleVec xNodes f‖ ≤ Real.sqrt (k : ℝ) * CF ∧
      ‖sampleVec xNodes θ‖ ≤ Real.sqrt (k : ℝ) * CT ∧
      ‖sampleVec xbNodes η‖ ≤ Real.sqrt (k' : ℝ) * CN :=
  ⟨norm_sampleVec_le_of_eLpNorm_top_open hΩ hf_cont hbnd.1 (hbnd.2.2.2.1 f hf_mem) hx,
    norm_sampleVec_le_of_eLpNorm_top_closure hΩ hθ_cont hbnd.2.1 (hbnd.2.2.2.2.1 θ hθ_mem)
      (fun i ↦ subset_closure (hx i)),
    norm_sampleVec_le_of_eLpNorm_top_bdry hpos hΓ hη_cont hbnd.2.2.1 (hbnd.2.2.2.2.2 η hη_mem) hxb⟩
end SensedBounds

section VectorL2Norm
variable {d n : ℕ} (Ω : Set (Euc d)) (f : Fin n → Euc d → ℝ)

/-- Vector-valued `L²(Ω)` norm `(∑ i, ‖f_i‖_{L²(Ω)}²)^(1/2)`. -/
def l2VecNorm : ℝ := Real.sqrt (∑ i : Fin n, (l2DomainNorm Ω (f i)) ^ 2)
/-- Definitional expansion of `l2VecNorm`. -/
theorem l2VecNorm_def :
    l2VecNorm Ω f = Real.sqrt (∑ i : Fin n, (l2DomainNorm Ω (f i)) ^ 2) := by rfl
/-- Nonnegativity of `l2VecNorm`. -/
theorem l2VecNorm_nonneg : 0 ≤ l2VecNorm Ω f := Real.sqrt_nonneg _
/-- Squared vector-valued `L²(Ω)` norm identity. -/
theorem sq_l2VecNorm : (l2VecNorm Ω f) ^ 2 = ∑ i : Fin n, (l2DomainNorm Ω (f i)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- The vector-valued `L²(Ω)` norm of the zero family vanishes. -/
@[simp, grind =] theorem l2VecNorm_zero : l2VecNorm Ω (0 : Fin n → Euc d → ℝ) = 0 := by
  simp [l2VecNorm]
end VectorL2Norm

private theorem integrable_and_integral_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ ∧ ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hg i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hfun : (fun x ↦ ∑ j ∈ insert i s, g j x) = fun x ↦ g i x + ∑ j ∈ s, g j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    exact ⟨hi_int.add hs_int, by rw [integral_add hi_int hs_int, hs_eq]⟩

/-- Cauchy–Schwarz `L²(Ω)` bound for `vᵀ f`: `vᵀ f ∈ L²(Ω)` and
`‖vᵀ f‖_{L²(Ω)} ≤ ‖v‖₂ ‖f‖_{L²(Ω)}`. -/
theorem l2DomainNorm_basisComb_le {d n : ℕ} {Ω : Set (Euc d)} {f : Fin n → Euc d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω)) (v : Euc n) :
    MemLp (basisComb f v.ofLp) 2 (volume.restrict Ω) ∧
      l2DomainNorm Ω (basisComb f v.ofLp) ≤ ‖v‖ * l2VecNorm Ω f := by
  have hmem : MemLp (basisComb f v.ofLp) 2 (volume.restrict Ω) := memLp_basisComb hf v.ofLp
  refine ⟨hmem, ?_⟩
  have hv_sq : ∑ i : Fin n, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integrable_and_integral_sum Finset.univ fun i _ ↦ (hf i).integrable_sq
  have hpt : ∀ x, (basisComb f v.ofLp x) ^ 2 ≤ ‖v‖ ^ 2 * ∑ i : Fin n, (f i x) ^ 2 := fun x ↦ by
    rw [basisComb_apply, ← hv_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v.ofLp (fun i ↦ f i x)
  have hint : ∫ x in Ω, (basisComb f v.ofLp x) ^ 2 ≤ ‖v‖ ^ 2 * (l2VecNorm Ω f) ^ 2 := by
    calc ∫ x in Ω, (basisComb f v.ofLp x) ^ 2
        ≤ ∫ x in Ω, ‖v‖ ^ 2 * ∑ i : Fin n, (f i x) ^ 2 :=
          integral_mono hmem.integrable_sq (hsum_int.const_mul _) hpt
      _ = ‖v‖ ^ 2 * ∑ i : Fin n, ∫ x in Ω, (f i x) ^ 2 := by rw [integral_const_mul, hsum_eq]
      _ = ‖v‖ ^ 2 * (l2VecNorm Ω f) ^ 2 := by
          rw [sq_l2VecNorm]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (sq_l2DomainNorm_eq_integral (hf i)).symm
  rw [l2DomainNorm_eq_sqrt_integral hmem, ← Real.sqrt_sq (norm_nonneg v),
    ← Real.sqrt_sq (l2VecNorm_nonneg Ω f), ← Real.sqrt_mul (sq_nonneg ‖v‖)]
  exact Real.sqrt_le_sqrt hint

/-! ### Boundedness, branch Lipschitzness, and VarMiON stability -/

section StabilityDefs
variable {d k k' p : ℕ} (Ω : Set (Euc d)) (M : VarMiON d k k' p)
  (ΘhatSet : Set (Euc k)) (Thhat₀ : Euc k) (CA CAtilde Cτ LD CF CT CN : ℝ)

/-- Boundedness of `M.branchA`, `M.branchAtilde` in spectral norm and `M.trunk` in `L²(Ω)`. -/
def IsVarMiONBounded : Prop :=
  0 ≤ CA ∧ 0 ≤ CAtilde ∧ 0 ≤ Cτ ∧ Matrix.spectralNorm M.branchA ≤ CA ∧
    Matrix.spectralNorm M.branchAtilde ≤ CAtilde ∧ l2VecNorm Ω M.trunk ≤ Cτ
/-- Definitional expansion of `IsVarMiONBounded`. -/
theorem isVarMiONBounded_def : IsVarMiONBounded Ω M CA CAtilde Cτ =
    (0 ≤ CA ∧ 0 ≤ CAtilde ∧ 0 ≤ Cτ ∧ Matrix.spectralNorm M.branchA ≤ CA ∧
      Matrix.spectralNorm M.branchAtilde ≤ CAtilde ∧ l2VecNorm Ω M.trunk ≤ Cτ) := by rfl
/-- Characterization of `IsVarMiONBounded`. -/
@[simp, grind =] theorem isVarMiONBounded_iff : IsVarMiONBounded Ω M CA CAtilde Cτ ↔
    0 ≤ CA ∧ 0 ≤ CAtilde ∧ 0 ≤ Cτ ∧ Matrix.spectralNorm M.branchA ≤ CA ∧
      Matrix.spectralNorm M.branchAtilde ≤ CAtilde ∧ l2VecNorm Ω M.trunk ≤ Cτ := by rfl

/-- Spectral-norm Lipschitz continuity of the nonlinear branch `D` on `ΘhatSet`. -/
def IsBranchDLipschitz : Prop :=
  0 ≤ LD ∧ ∀ Th₁ ∈ ΘhatSet, ∀ Th₂ ∈ ΘhatSet,
    Matrix.spectralNorm (M.branchD Th₁ - M.branchD Th₂) ≤ LD * ‖Th₁ - Th₂‖
/-- Definitional expansion of `IsBranchDLipschitz`. -/
theorem isBranchDLipschitz_def : IsBranchDLipschitz M ΘhatSet LD =
    (0 ≤ LD ∧ ∀ Th₁ ∈ ΘhatSet, ∀ Th₂ ∈ ΘhatSet,
      Matrix.spectralNorm (M.branchD Th₁ - M.branchD Th₂) ≤ LD * ‖Th₁ - Th₂‖) := by rfl
/-- Characterization of `IsBranchDLipschitz`. -/
@[simp, grind =] theorem isBranchDLipschitz_iff : IsBranchDLipschitz M ΘhatSet LD ↔
    0 ≤ LD ∧ ∀ Th₁ ∈ ΘhatSet, ∀ Th₂ ∈ ΘhatSet,
      Matrix.spectralNorm (M.branchD Th₁ - M.branchD Th₂) ≤ LD * ‖Th₁ - Th₂‖ := by rfl

/-- Explicit spectral-norm bound `C_D = ‖D(Θ̂₀)‖₂ + 2 L_D √k C_𝒯` on `M.branchD`. -/
def varmionBranchDBound : ℝ :=
  Matrix.spectralNorm (M.branchD Thhat₀) + 2 * LD * Real.sqrt (k : ℝ) * CT
/-- Definitional expansion of `varmionBranchDBound`. -/
theorem varmionBranchDBound_def : varmionBranchDBound M Thhat₀ LD CT =
    Matrix.spectralNorm (M.branchD Thhat₀) + 2 * LD * Real.sqrt (k : ℝ) * CT := by rfl

/-- Interior-branch stability constant `ĉ₁ = C_A C_τ max(L_D √k C_ℱ, C_D)`. -/
def varmionBetaConst : ℝ :=
  CA * Cτ * max (LD * Real.sqrt (k : ℝ) * CF) (varmionBranchDBound M Thhat₀ LD CT)
/-- Definitional expansion of `varmionBetaConst`. -/
theorem varmionBetaConst_def : varmionBetaConst M Thhat₀ CA Cτ LD CF CT =
    CA * Cτ * max (LD * Real.sqrt (k : ℝ) * CF) (varmionBranchDBound M Thhat₀ LD CT) := by rfl

/-- Boundary-branch stability constant `ĉ₂ = C_{Ã} C_τ max(L_D √k' C_𝒩, C_D)`. -/
def varmionBetaTildeConst : ℝ :=
  CAtilde * Cτ * max (LD * Real.sqrt (k' : ℝ) * CN) (varmionBranchDBound M Thhat₀ LD CT)
/-- Definitional expansion of `varmionBetaTildeConst`. -/
theorem varmionBetaTildeConst_def : varmionBetaTildeConst M Thhat₀ CAtilde Cτ LD CT CN =
    CAtilde * Cτ * max (LD * Real.sqrt (k' : ℝ) * CN) (varmionBranchDBound M Thhat₀ LD CT) := by rfl

/-- Total VarMiON stability constant `Ĉ_stab = 2 max(ĉ₁, ĉ₂)`. -/
def varmionStabConst : ℝ :=
  2 * max (varmionBetaConst M Thhat₀ CA Cτ LD CF CT)
    (varmionBetaTildeConst M Thhat₀ CAtilde Cτ LD CT CN)
/-- Definitional expansion of `varmionStabConst`. -/
theorem varmionStabConst_def : varmionStabConst M Thhat₀ CA CAtilde Cτ LD CF CT CN =
    2 * max (varmionBetaConst M Thhat₀ CA Cτ LD CF CT)
      (varmionBetaTildeConst M Thhat₀ CAtilde Cτ LD CT CN) := by rfl
end StabilityDefs

private theorem norm_toLp_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Euc n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ Matrix.spectralNorm A * ‖x‖ := by
  have heq : WithLp.toLp 2 (A *ᵥ x.ofLp) = A.toEuclideanLin x := by ext i; rfl
  rw [heq]; exact Matrix.norm_toEuclideanLin_le_spectralNorm A x

private theorem l2DomainNorm_branch_pert_le {d p m k : ℕ} {Ω : Set (Euc d)}
    {τ : Fin p → Euc d → ℝ} {D₁ D₂ : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {X₁ X₂ : Euc m} {Th₁ Th₂ : Euc k} {CB Cτ LD CX CD : ℝ} {v : Euc p}
    (hτ : ∀ i, MemLp (τ i) 2 (volume.restrict Ω))
    (hv : v.ofLp = ((D₁ - D₂) * B) *ᵥ X₁.ofLp + (D₂ * B) *ᵥ (X₁ - X₂).ofLp)
    (hCB_nn : 0 ≤ CB) (hCB : Matrix.spectralNorm B ≤ CB) (hCτ : l2VecNorm Ω τ ≤ Cτ)
    (hD_lip : Matrix.spectralNorm (D₁ - D₂) ≤ LD * ‖Th₁ - Th₂‖) (hLD : 0 ≤ LD)
    (hX₁ : ‖X₁‖ ≤ Real.sqrt (m : ℝ) * CX) (hD₂ : Matrix.spectralNorm D₂ ≤ CD) :
    l2DomainNorm Ω (basisComb τ v.ofLp) ≤
      CB * Cτ * max (LD * Real.sqrt (m : ℝ) * CX) CD * (‖Th₁ - Th₂‖ + ‖X₁ - X₂‖) := by
  set Mconst := max (LD * Real.sqrt (m : ℝ) * CX) CD
  have hcs := (l2DomainNorm_basisComb_le hτ v).2
  have hv_eq : v = WithLp.toLp 2 (((D₁ - D₂) * B) *ᵥ X₁.ofLp) +
      WithLp.toLp 2 ((D₂ * B) *ᵥ (X₁ - X₂).ofLp) := by ext i; exact congr_fun hv i
  have hterm1 : ‖WithLp.toLp 2 (((D₁ - D₂) * B) *ᵥ X₁.ofLp)‖ ≤
      Matrix.spectralNorm B * (LD * Real.sqrt (m : ℝ) * CX * ‖Th₁ - Th₂‖) := by
    have h1 := (norm_toLp_mulVec_le ((D₁ - D₂) * B) X₁).trans
      (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le (D₁ - D₂) B) (norm_nonneg X₁))
    have h2 : Matrix.spectralNorm (D₁ - D₂) * ‖X₁‖ ≤ LD * Real.sqrt (m : ℝ) * CX * ‖Th₁ - Th₂‖ := by
      have ha := mul_le_mul_of_nonneg_right hD_lip (norm_nonneg X₁)
      have hb := mul_le_mul_of_nonneg_left hX₁ (mul_nonneg hLD (norm_nonneg (Th₁ - Th₂)))
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Matrix.spectralNorm_nonneg B)
    linarith
  have hterm2 : ‖WithLp.toLp 2 ((D₂ * B) *ᵥ (X₁ - X₂).ofLp)‖ ≤
      Matrix.spectralNorm B * (CD * ‖X₁ - X₂‖) := by
    have h1 := (norm_toLp_mulVec_le (D₂ * B) (X₁ - X₂)).trans
      (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le D₂ B) (norm_nonneg (X₁ - X₂)))
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hD₂ (norm_nonneg (X₁ - X₂))) (Matrix.spectralNorm_nonneg B)
    linarith
  have hM_nn : 0 ≤ Mconst := (Matrix.spectralNorm_nonneg D₂).trans (hD₂.trans (le_max_right _ _))
  have hsum_nn : 0 ≤ ‖Th₁ - Th₂‖ + ‖X₁ - X₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hinside : LD * Real.sqrt (m : ℝ) * CX * ‖Th₁ - Th₂‖ + CD * ‖X₁ - X₂‖ ≤
      Mconst * (‖Th₁ - Th₂‖ + ‖X₁ - X₂‖) := by
    have ha := mul_le_mul_of_nonneg_right (le_max_left (LD * Real.sqrt (m : ℝ) * CX) CD)
      (norm_nonneg (Th₁ - Th₂))
    have hb := mul_le_mul_of_nonneg_right (le_max_right (LD * Real.sqrt (m : ℝ) * CX) CD)
      (norm_nonneg (X₁ - X₂))
    linarith
  have hv_bnd : ‖v‖ ≤ CB * (Mconst * (‖Th₁ - Th₂‖ + ‖X₁ - X₂‖)) := by
    have hadd : ‖v‖ ≤ Matrix.spectralNorm B * (Mconst * (‖Th₁ - Th₂‖ + ‖X₁ - X₂‖)) := by
      rw [hv_eq]
      have htri := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      have hmul := mul_le_mul_of_nonneg_left hinside (Matrix.spectralNorm_nonneg B)
      linarith
    exact hadd.trans (mul_le_mul_of_nonneg_right hCB (mul_nonneg hM_nn hsum_nn))
  have hmul1 := mul_le_mul_of_nonneg_right hv_bnd (l2VecNorm_nonneg Ω τ)
  have hmul2 := mul_le_mul_of_nonneg_left hCτ (mul_nonneg hCB_nn (mul_nonneg hM_nn hsum_nn))
  linarith [hcs.trans (hmul1.trans hmul2)]

section StabilityTheorems
variable {d k k' p : ℕ} {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)} {ℱ 𝒯 𝒩 : Set (Euc d → ℝ)}
  {M : VarMiON d k k' p} {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d}
  {ΘhatSet : Set (Euc k)} {CA CAtilde Cτ LD CF CT CN : ℝ}
  {Thhat₀ Fhat Thhat Thhat' : Euc k} {Nhat : Euc k'}

/-- Nonnegativity of `varmionBranchDBound` for nonnegative `LD` and `CT`. -/
theorem varmionBranchDBound_nonneg (hLD : 0 ≤ LD) (hCT : 0 ≤ CT) :
    0 ≤ varmionBranchDBound M Thhat₀ LD CT :=
  add_nonneg (Matrix.spectralNorm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLD) (Real.sqrt_nonneg _)) hCT)
/-- Nonnegativity of `varmionBetaConst` for nonnegative `CA`, `Cτ`, `LD`, and `CT`. -/
theorem varmionBetaConst_nonneg (hCA : 0 ≤ CA) (hCτ : 0 ≤ Cτ) (hLD : 0 ≤ LD) (hCT : 0 ≤ CT) :
    0 ≤ varmionBetaConst M Thhat₀ CA Cτ LD CF CT :=
  mul_nonneg (mul_nonneg hCA hCτ) (le_max_of_le_right (varmionBranchDBound_nonneg hLD hCT))
/-- Nonnegativity of `varmionBetaTildeConst` for nonnegative `CAtilde`, `Cτ`, `LD`, and `CT`. -/
theorem varmionBetaTildeConst_nonneg (hCAtilde : 0 ≤ CAtilde) (hCτ : 0 ≤ Cτ)
    (hLD : 0 ≤ LD) (hCT : 0 ≤ CT) : 0 ≤ varmionBetaTildeConst M Thhat₀ CAtilde Cτ LD CT CN :=
  mul_nonneg (mul_nonneg hCAtilde hCτ) (le_max_of_le_right (varmionBranchDBound_nonneg hLD hCT))
/-- Nonnegativity of `varmionStabConst` for nonnegative `CA`, `Cτ`, `LD`, and `CT`. -/
theorem varmionStabConst_nonneg (hCA : 0 ≤ CA) (hCτ : 0 ≤ Cτ) (hLD : 0 ≤ LD) (hCT : 0 ≤ CT) :
    0 ≤ varmionStabConst M Thhat₀ CA CAtilde Cτ LD CF CT CN :=
  mul_nonneg (by norm_num) (le_max_of_le_left (varmionBetaConst_nonneg hCA hCτ hLD hCT))

/-- Uniform spectral-norm bound on `M.branchD` over norm-bounded vectors in a Lipschitz domain. -/
theorem branchD_spectralNorm_le (hD : IsBranchDLipschitz M ΘhatSet LD)
    (hTh₀_mem : Thhat₀ ∈ ΘhatSet) (hTh_mem : Thhat ∈ ΘhatSet)
    (hTh₀_bnd : ‖Thhat₀‖ ≤ Real.sqrt (k : ℝ) * CT) (hTh_bnd : ‖Thhat‖ ≤ Real.sqrt (k : ℝ) * CT) :
    Matrix.spectralNorm (M.branchD Thhat) ≤ varmionBranchDBound M Thhat₀ LD CT := by
  have htri : Matrix.spectralNorm (M.branchD Thhat) ≤
      Matrix.spectralNorm (M.branchD Thhat - M.branchD Thhat₀) +
        Matrix.spectralNorm (M.branchD Thhat₀) := by
    simpa [sub_add_cancel] using
      Matrix.spectralNorm_add_le (M.branchD Thhat - M.branchD Thhat₀) (M.branchD Thhat₀)
  have hlip := hD.2 Thhat hTh_mem Thhat₀ hTh₀_mem
  have hdiff : ‖Thhat - Thhat₀‖ ≤ 2 * Real.sqrt (k : ℝ) * CT := by
    have := norm_sub_le Thhat Thhat₀; linarith
  have hmul : LD * ‖Thhat - Thhat₀‖ ≤ 2 * LD * Real.sqrt (k : ℝ) * CT := by
    have := mul_le_mul_of_nonneg_left hdiff hD.1; linarith
  rw [varmionBranchDBound_def]; linarith

/-- Interior-branch `L²(Ω)` perturbation bound in terms of `varmionBetaConst`. -/
theorem l2DomainNorm_beta_sub_le (hnet : IsVarMiONBounded Ω M CA CAtilde Cτ)
    (hD : IsBranchDLipschitz M ΘhatSet LD) (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω))
    (hTh₀_mem : Thhat₀ ∈ ΘhatSet) (hTh_mem : Thhat ∈ ΘhatSet) (hTh'_mem : Thhat' ∈ ΘhatSet)
    (hF : ‖Fhat‖ ≤ Real.sqrt (k : ℝ) * CF)
    (hTh₀_bnd : ‖Thhat₀‖ ≤ Real.sqrt (k : ℝ) * CT) (hTh'_bnd : ‖Thhat'‖ ≤ Real.sqrt (k : ℝ) * CT)
    (Fhat' : Euc k) :
    l2DomainNorm Ω (basisComb M.trunk (M.beta Fhat Thhat - M.beta Fhat' Thhat').ofLp) ≤
      varmionBetaConst M Thhat₀ CA Cτ LD CF CT * (‖Thhat - Thhat'‖ + ‖Fhat - Fhat'‖) :=
  l2DomainNorm_branch_pert_le hτ (M.beta_sub_beta_ofLp Fhat Thhat Fhat' Thhat')
    hnet.1 hnet.2.2.2.1 hnet.2.2.2.2.2 (hD.2 Thhat hTh_mem Thhat' hTh'_mem) hD.1 hF
    (branchD_spectralNorm_le hD hTh₀_mem hTh'_mem hTh₀_bnd hTh'_bnd)

/-- Boundary-branch `L²(Ω)` perturbation bound in terms of `varmionBetaTildeConst`. -/
theorem l2DomainNorm_betaTilde_sub_le (hnet : IsVarMiONBounded Ω M CA CAtilde Cτ)
    (hD : IsBranchDLipschitz M ΘhatSet LD) (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω))
    (hTh₀_mem : Thhat₀ ∈ ΘhatSet) (hTh_mem : Thhat ∈ ΘhatSet) (hTh'_mem : Thhat' ∈ ΘhatSet)
    (hTh₀_bnd : ‖Thhat₀‖ ≤ Real.sqrt (k : ℝ) * CT) (hTh'_bnd : ‖Thhat'‖ ≤ Real.sqrt (k : ℝ) * CT)
    (hN : ‖Nhat‖ ≤ Real.sqrt (k' : ℝ) * CN) (Nhat' : Euc k') :
    l2DomainNorm Ω
        (basisComb M.trunk (M.betaTilde Nhat Thhat - M.betaTilde Nhat' Thhat').ofLp) ≤
      varmionBetaTildeConst M Thhat₀ CAtilde Cτ LD CT CN * (‖Thhat - Thhat'‖ + ‖Nhat - Nhat'‖) :=
  l2DomainNorm_branch_pert_le hτ (M.betaTilde_sub_betaTilde_ofLp Thhat Thhat' Nhat Nhat')
    hnet.2.1 hnet.2.2.2.2.1 hnet.2.2.2.2.2 (hD.2 Thhat hTh_mem Thhat' hTh'_mem) hD.1 hN
    (branchD_spectralNorm_le hD hTh₀_mem hTh'_mem hTh₀_bnd hTh'_bnd)

/-- Stability estimate for `VarMiON.eval` from Euclidean bounds on the sensed input vectors. -/
theorem varmion_stability_of_sensed_bounds {Fhat' : Euc k} {Nhat' : Euc k'}
    (hnet : IsVarMiONBounded Ω M CA CAtilde Cτ) (hD : IsBranchDLipschitz M ΘhatSet LD)
    (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω))
    (hTh₀_mem : Thhat₀ ∈ ΘhatSet) (hTh_mem : Thhat ∈ ΘhatSet) (hTh'_mem : Thhat' ∈ ΘhatSet)
    (hF : ‖Fhat‖ ≤ Real.sqrt (k : ℝ) * CF)
    (hTh₀_bnd : ‖Thhat₀‖ ≤ Real.sqrt (k : ℝ) * CT) (hTh'_bnd : ‖Thhat'‖ ≤ Real.sqrt (k : ℝ) * CT)
    (hN : ‖Nhat‖ ≤ Real.sqrt (k' : ℝ) * CN) :
    l2DomainNorm Ω (M.eval Fhat Thhat Nhat - M.eval Fhat' Thhat' Nhat') ≤
      varmionStabConst M Thhat₀ CA CAtilde Cτ LD CF CT CN *
        (‖Fhat - Fhat'‖ + ‖Thhat - Thhat'‖ + ‖Nhat - Nhat'‖) := by
  have hsplit : l2DomainNorm Ω (M.eval Fhat Thhat Nhat - M.eval Fhat' Thhat' Nhat') ≤
      l2DomainNorm Ω (basisComb M.trunk (M.beta Fhat Thhat - M.beta Fhat' Thhat').ofLp) +
        l2DomainNorm Ω
          (basisComb M.trunk (M.betaTilde Nhat Thhat - M.betaTilde Nhat' Thhat').ofLp) := by
    rw [M.eval_sub_eval_eq]; exact l2DomainNorm_add_le (memLp_basisComb hτ _) (memLp_basisComb hτ _)
  have hβ := l2DomainNorm_beta_sub_le hnet hD hτ hTh₀_mem hTh_mem hTh'_mem
    hF hTh₀_bnd hTh'_bnd Fhat'
  have hβt := l2DomainNorm_betaTilde_sub_le hnet hD hτ hTh₀_mem hTh_mem hTh'_mem
    hTh₀_bnd hTh'_bnd hN Nhat'
  set c₁ := varmionBetaConst M Thhat₀ CA Cτ LD CF CT
  set c₂ := varmionBetaTildeConst M Thhat₀ CAtilde Cτ LD CT CN
  set c := max c₁ c₂
  have hD'_bnd := branchD_spectralNorm_le hD hTh₀_mem hTh'_mem hTh₀_bnd hTh'_bnd
  have hc_nn : 0 ≤ c := le_max_of_le_left <| mul_nonneg (mul_nonneg hnet.1 hnet.2.2.1)
    ((Matrix.spectralNorm_nonneg (M.branchD Thhat')).trans (hD'_bnd.trans (le_max_right _ _)))
  have h1 := mul_le_mul_of_nonneg_right (le_max_left c₁ c₂)
    (add_nonneg (norm_nonneg (Thhat - Thhat')) (norm_nonneg (Fhat - Fhat')))
  have h2 := mul_le_mul_of_nonneg_right (le_max_right c₁ c₂)
    (add_nonneg (norm_nonneg (Thhat - Thhat')) (norm_nonneg (Nhat - Nhat')))
  rw [varmionStabConst_def]
  have := norm_nonneg (Fhat - Fhat'); have := norm_nonneg (Thhat - Thhat')
  have := norm_nonneg (Nhat - Nhat'); nlinarith

/-- Stability theorem for a bounded VarMiON with Lipschitz material branch on `L^∞`-bounded
continuous PDE data sets. -/
theorem varmion_stability {θ₀ : Euc d → ℝ} (hbnd : IsDataLinftyBounded Ω Γη μη ℱ 𝒯 𝒩 CF CT CN)
    (hΩ : IsOpen Ω) (hpos : IsRelOpenPosMeasure Γη μη) (hΓ : MeasurableSet Γη)
    (hx : ∀ i, xNodes i ∈ Ω) (hxb : ∀ i, xbNodes i ∈ Γη)
    (hℱ_cont : ∀ f ∈ ℱ, ContinuousOn f Ω) (h𝒯_cont : ∀ θ ∈ 𝒯, ContinuousOn θ (closure Ω))
    (h𝒩_cont : ∀ η ∈ 𝒩, ContinuousOn η Γη) (hθ₀ : θ₀ ∈ 𝒯)
    (hD : IsBranchDLipschitz M (sampleVec xNodes '' 𝒯) LD)
    (hnet : IsVarMiONBounded Ω M CA CAtilde Cτ)
    (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω)) :
    ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, ∀ f' ∈ ℱ, ∀ θ' ∈ 𝒯, ∀ η' ∈ 𝒩,
      netOpPerturb Ω M xNodes xbNodes f θ η f' θ' η' ≤
        varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN *
          (‖sampleVec xNodes f - sampleVec xNodes f'‖ +
            ‖sampleVec xNodes θ - sampleVec xNodes θ'‖ +
            ‖sampleVec xbNodes η - sampleVec xbNodes η'‖) := by
  intro f hf θ hθ η hη _ _ θ' hθ' _ _
  have hsb := sensed_bounds_of_isDataLinftyBounded hbnd hΩ hpos hΓ hx hxb hf hθ hη
    (hℱ_cont f hf) (h𝒯_cont θ hθ) (h𝒩_cont η hη)
  have hTh₀_bnd := norm_sampleVec_le_of_eLpNorm_top_closure hΩ (h𝒯_cont θ₀ hθ₀) hbnd.2.1
    (hbnd.2.2.2.2.1 θ₀ hθ₀) (fun i ↦ subset_closure (hx i))
  have hTh'_bnd := norm_sampleVec_le_of_eLpNorm_top_closure hΩ (h𝒯_cont θ' hθ') hbnd.2.1
    (hbnd.2.2.2.2.1 θ' hθ') (fun i ↦ subset_closure (hx i))
  rw [netOpPerturb_def, M.evalSensed_def, M.evalSensed_def]
  exact varmion_stability_of_sensed_bounds hnet hD hτ
    ⟨θ₀, hθ₀, rfl⟩ ⟨θ, hθ, rfl⟩ ⟨θ', hθ', rfl⟩ hsb.1 hTh₀_bnd hTh'_bnd hsb.2.2
end StabilityTheorems

end Papers.arxiv_2209_12871
end
