module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.WaveInteractions

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Riemann Problem and Four-Component Carbonated-Water Conservation System

Formalization of Section 7 (`Surfacecomplexx1.tex`, lines 814–940)
of A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical
modeling* (`arXiv:2207.05625v2`), proved under standard Lean axioms:

1. **Riemann wave chains and geometrical compatibility (Eq. (66))**: recursive formulation
   `IsRiemannChain` and `IsRiemannSolution` for finite wave sequences
   $\mathcal{U}_L \equiv \mathcal{U}_0 \xrightarrow{w_1} \mathcal{U}_1 \cdots
   \xrightarrow{w_m} \mathcal{U}_m \equiv \mathcal{U}_R$ on `StateSpace m`, concatenation under
   speed matching, monotone wave-speed propagation, speed-drop and initial-wave ordering
   obstructions when faster characteristic families precede slower downstream waves, and invariance
   of composition $y$ and Darcy velocity $u$ across pure saturation/constant chains.
2. **Four-component carbonated-water / low-salinity system (Eqs. (67)–(68))**:
   exact specialization of `accumulationMap` and `fluxBaseMap` on
   `StateSpace 2` (`n = 4`), automatic vanishing of row $0$ of `chemMatA` yielding the linearly
   degenerate eigenvalue $\Lambda = 0$ ($\lambda_0 = (u / \varphi)(f / s)$), invariant $y_1$-plane
   criterion for the $\Lambda_1$-eigenvector $v = (0, 1)$, and transversal $y_1$-displacement
   eigenvector $v = (1, 0)$ at $\Lambda = 0$ when oil densities depend only on $y_2$.
3. **General four-wave and three-wave Riemann solution constructors**: compatibility theorems
   assembling 4-wave cross-plane sequences
   $L \xrightarrow{\mathcal{R}_s} A \xrightarrow{\mathcal{R}_{\Lambda_1}} B
   \xrightarrow{\mathcal{R}_{\Lambda_2} / \mathcal{H}_{\Lambda_2}} C \xrightarrow{\mathcal{H}_s} R$
   and 3-wave same-plane sequences
   $L \xrightarrow{\mathcal{R}_s} A \xrightarrow{\mathcal{R}_{\Lambda_1}} B
   \xrightarrow{\mathcal{H}_s} R$.

## Main declarations

- `Papers.arxiv_2207_05625.IsRiemannChain`, `Papers.arxiv_2207_05625.IsRiemannSolution`,
  `Papers.arxiv_2207_05625.isRiemannChain_append`,
  `Papers.arxiv_2207_05625.isRiemannChain_speed_ge`,
  `Papers.arxiv_2207_05625.not_riemannSolution_speed_drop`,
  `Papers.arxiv_2207_05625.not_riemannSolution_initial_faster_than_tail`,
  `Papers.arxiv_2207_05625.riemannChain_y_u_eq_of_saturation`: recursive Riemann wave chains,
  concatenation, monotone speed bounds, speed-ordering obstructions, and saturation-chain
  composition/velocity invariance.
- `Papers.arxiv_2207_05625.carbWaterDensities`, `Papers.arxiv_2207_05625.carbOilDensities`,
  `Papers.arxiv_2207_05625.carbRockAdsorption`,
  `Papers.arxiv_2207_05625.accumulationMap_carb_eq`,
  `Papers.arxiv_2207_05625.fluxBaseMap_carb_eq`,
  `Papers.arxiv_2207_05625.carb_chemMatA_row_zero_eq_zero`,
  `Papers.arxiv_2207_05625.carb_det_chemMatA_eq_zero`,
  `Papers.arxiv_2207_05625.carb_linearlyDegenerate_zero`,
  `Papers.arxiv_2207_05625.carb_invariant_plane_eigenvector`,
  `Papers.arxiv_2207_05625.carb_transversal_zero_eigenvector`: 4-component carbonated-water
  accumulation/flux maps, automatic $\Lambda = 0$ degeneracy, $y_1$-plane invariance, and
  transversal $\Lambda = 0$ contact eigenvector.
- `Papers.arxiv_2207_05625.riemannSolution_fourWave_of_compatible`,
  `Papers.arxiv_2207_05625.riemannSolution_fourWave_rarefaction_of_compatible`,
  `Papers.arxiv_2207_05625.riemannSolution_fourWave_contact_of_compatible`,
  `Papers.arxiv_2207_05625.riemannSolution_fourWave_shock_of_compatible`,
  `Papers.arxiv_2207_05625.riemannSolution_threeWave_of_compatible`: general 4-wave and 3-wave
  geometrically compatible Riemann solution constructors.

## Source correspondence

- Riemann wave sequences, geometrical compatibility, and initial-wave ordering
  (`Surfacecomplexx1.tex`, Section 7, Eq. (66), lines 817–860, 886–894):
  `IsRiemannChain`, `IsRiemannSolution`, `isRiemannChain_append`, `isRiemannChain_speed_ge`,
  `not_riemannSolution_speed_drop`, `not_riemannSolution_of_isWaveInteraction`,
  `not_riemannSolution_initial_faster_than_tail`, `riemannChain_y_u_eq_of_saturation`.
- Four-component carbonated-water conservation system, $\Lambda = 0$ linear degeneracy, invariant
  $y_1$-planes, and transversal $\Lambda_2$ contact displacement (Eqs. (67)–(68),
  lines 861–885, 922–929): `carbWaterDensities`, `carbOilDensities`,
  `carbRockAdsorption`, `accumulationMap_carb_eq`, `fluxBaseMap_carb_eq`,
  `carb_elimNu_one_eq_zero`, `carb_elimNu_last_eq`, `carb_chemMatA_row_zero_eq_zero`,
  `carb_det_chemMatA_eq_zero`, `carb_linearlyDegenerate_zero`, `carb_invariant_plane_eigenvector`,
  `carb_transversal_zero_eigenvector`.
- Four-wave and three-wave Riemann-Goursat wave sequences (Eq. (69), lines 930–995):
  `riemannSolution_fourWave_of_compatible`, `riemannSolution_fourWave_rarefaction_of_compatible`,
  `riemannSolution_fourWave_contact_of_compatible`, `riemannSolution_fourWave_shock_of_compatible`,
  `riemannSolution_threeWave_of_compatible`.

## Formalization Notes

- None in the general wave-chain and 4-component model definitions; see
  `Papers/arxiv_2207_05625/CharacteristicShock.lean`,
  `Papers/arxiv_2207_05625/CarbonatedWaterRiemann.lean`, and `README.md#formalization-notes`
  for the Section 7.1.1 figure-caption and wave-speed inequality discrepancies.
-/

public noncomputable section

open Matrix Set

namespace Papers.arxiv_2207_05625

/-! ### 1. Riemann Wave Sequences and Geometrical Compatibility -/

section RiemannChains

variable {m : ℕ}

/-- Recursive geometrically compatible wave-chain predicate starting with lower speed bound
`prevSpeed`: each transition `(fam, kind, U_next, σMin, σMax)` in `steps` is a valid elementary
wave from the current state to `U_next` with `σMin ≤ σMax` and `prevSpeed ≤ σMin`. -/
def IsRiemannChain (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ) :
    ℝ → StateSpace m → StateSpace m →
      List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ) → Prop
  | _, U_L, U_R, [] => U_R = U_L
  | prevSpeed, U_L, U_R, (fam, kind, U_M, σMin, σMax) :: rest =>
    IsElementaryWave φ rw ro rr f Λfam fam kind U_L U_M σMin σMax ∧
      σMin ≤ σMax ∧ prevSpeed ≤ σMin ∧
      IsRiemannChain φ rw ro rr f Λfam σMax U_M U_R rest

@[simp, grind =]
theorem isRiemannChain_nil (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (prevSpeed : ℝ) (U_L U_R : StateSpace m) :
    IsRiemannChain φ rw ro rr f Λfam prevSpeed U_L U_R [] ↔ U_R = U_L := by rfl

@[simp, grind =]
theorem isRiemannChain_cons (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (prevSpeed : ℝ) (U_L U_M U_R : StateSpace m) (fam : WaveFamily m) (kind : WaveKind)
    (σMin σMax : ℝ) (rest : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)) :
    IsRiemannChain φ rw ro rr f Λfam prevSpeed U_L U_R
        ((fam, kind, U_M, σMin, σMax) :: rest) ↔
      IsElementaryWave φ rw ro rr f Λfam fam kind U_L U_M σMin σMax ∧
        σMin ≤ σMax ∧ prevSpeed ≤ σMin ∧
        IsRiemannChain φ rw ro rr f Λfam σMax U_M U_R rest := by rfl

/-- Geometrically compatible Riemann solution wave sequence from left state `U_L` to right state
`U_R` with no lower speed bound imposed before the first wave. -/
def IsRiemannSolution (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m)
    (steps : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)) : Prop :=
  match steps with
  | [] => U_R = U_L
  | (fam, kind, U_M, σMin, σMax) :: rest =>
    IsElementaryWave φ rw ro rr f Λfam fam kind U_L U_M σMin σMax ∧
      σMin ≤ σMax ∧ IsRiemannChain φ rw ro rr f Λfam σMax U_M U_R rest

/-- Definitional case split for `IsRiemannSolution`. -/
theorem isRiemannSolution_def (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m)
    (steps : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R steps ↔
      match steps with
      | [] => U_R = U_L
      | (fam, kind, U_M, σMin, σMax) :: rest =>
        IsElementaryWave φ rw ro rr f Λfam fam kind U_L U_M σMin σMax ∧
          σMin ≤ σMax ∧ IsRiemannChain φ rw ro rr f Λfam σMax U_M U_R rest := by rfl

@[simp, grind =]
theorem isRiemannSolution_nil (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R [] ↔ U_R = U_L := by rfl

@[simp, grind =]
theorem isRiemannSolution_cons (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_M U_R : StateSpace m) (fam : WaveFamily m) (kind : WaveKind)
    (σMin σMax : ℝ) (rest : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R
        ((fam, kind, U_M, σMin, σMax) :: rest) ↔
      IsElementaryWave φ rw ro rr f Λfam fam kind U_L U_M σMin σMax ∧
        σMin ≤ σMax ∧ IsRiemannChain φ rw ro rr f Λfam σMax U_M U_R rest := by rfl

/-- Weakening the initial speed lower bound preserves `IsRiemannChain`. -/
theorem IsRiemannChain.mono_prevSpeed {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {p₁ p₂ : ℝ} {U_L U_R : StateSpace m}
    {steps : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)}
    (hp : p₁ ≤ p₂) (h : IsRiemannChain φ rw ro rr f Λfam p₂ U_L U_R steps) :
    IsRiemannChain φ rw ro rr f Λfam p₁ U_L U_R steps := by
  cases steps with
  | nil => exact h
  | cons hd _ => exact ⟨h.1, h.2.1, hp.trans h.2.2.1, h.2.2.2⟩

/-- Any `IsRiemannChain` is also an `IsRiemannSolution`. -/
theorem IsRiemannChain.toRiemannSolution {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : ℝ} {U_L U_R : StateSpace m}
    {steps : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)}
    (h : IsRiemannChain φ rw ro rr f Λfam p U_L U_R steps) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R steps := by
  cases steps with
  | nil => exact h
  | cons hd _ => exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- Concatenation of two geometrically compatible `IsRiemannChain` segments. -/
theorem isRiemannChain_append {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (steps₁ steps₂ : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)) :
    ∀ {p : ℝ} {U_L U_M U_R : StateSpace m},
      IsRiemannChain φ rw ro rr f Λfam p U_L U_M steps₁ →
      IsRiemannChain φ rw ro rr f Λfam
        (steps₁.foldl (fun _ x ↦ x.2.2.2.2) p) U_M U_R steps₂ →
      IsRiemannChain φ rw ro rr f Λfam p U_L U_R (steps₁ ++ steps₂) := by
  induction steps₁ with
  | nil =>
    intro p U_L U_M U_R h₁ h₂
    simp only [isRiemannChain_nil] at h₁
    subst h₁
    simpa using h₂
  | cons hd tl ih =>
    intro p U_L U_M U_R h₁ h₂
    exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, ih h₁.2.2.2 (by simpa [List.foldl_cons] using h₂)⟩

/-- Monotone speed propagation along `IsRiemannChain`: every step in `steps` has speeds at least
`prevSpeed`. -/
theorem isRiemannChain_speed_ge {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (steps : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)) :
    ∀ {p : ℝ} {U_L U_R : StateSpace m},
      IsRiemannChain φ rw ro rr f Λfam p U_L U_R steps →
      ∀ w ∈ steps, p ≤ w.2.2.2.1 ∧ w.2.2.2.1 ≤ w.2.2.2.2 := by
  induction steps with
  | nil => intro p U_L U_R _ w hw; simp at hw
  | cons hd tl ih =>
    intro p U_L U_R h w hw
    rcases h with ⟨_, hle, hp, hrest⟩
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hmem
    · exact ⟨hp, hle⟩
    · have hsub := ih hrest w hmem
      exact ⟨hp.trans (hle.trans hsub.1), hsub.2⟩

/-- Speed-ordering obstruction between consecutive waves: in a geometrically compatible Riemann
solution starting at `U_L`, no wave ending at speed `σ₁Max` can immediately precede a wave
starting at speed `σ₂Min < σ₁Max`. -/
theorem not_riemannSolution_speed_drop {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {U_L U_1 U_2 U_R : StateSpace m} {fam₁ fam₂ : WaveFamily m} {kind₁ kind₂ : WaveKind}
    {σ₁Min σ₁Max σ₂Min σ₂Max : ℝ}
    {rest : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)}
    (hdrop : σ₂Min < σ₁Max) :
    ¬ IsRiemannSolution φ rw ro rr f Λfam U_L U_R
        ((fam₁, kind₁, U_1, σ₁Min, σ₁Max) :: (fam₂, kind₂, U_2, σ₂Min, σ₂Max) :: rest) := by
  rintro ⟨_, _, _, _, hcompat, _⟩
  exact hdrop.not_ge hcompat

/-- An `IsWaveInteraction` pair (`σ₂Min < σ₁Max`) cannot appear as consecutive waves in a
geometrically compatible `IsRiemannSolution`. -/
theorem not_riemannSolution_of_isWaveInteraction {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {U_L U_M U_R : StateSpace m} {fam₁ fam₂ : WaveFamily m} {kind₁ kind₂ : WaveKind}
    {σ₁Min σ₁Max σ₂Min σ₂Max : ℝ}
    {rest : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)}
    (hint : IsWaveInteraction φ rw ro rr f Λfam fam₁ kind₁ fam₂ kind₂
      U_L U_M U_R σ₁Min σ₁Max σ₂Min σ₂Max) :
    ¬ IsRiemannSolution φ rw ro rr f Λfam U_L U_R
        ((fam₁, kind₁, U_M, σ₁Min, σ₁Max) :: (fam₂, kind₂, U_R, σ₂Min, σ₂Max) :: rest) :=
  not_riemannSolution_speed_drop (lt_of_not_ge hint.not_compatible)

/-- Global initial-wave ordering obstruction: if the leading wave of a candidate sequence starts at
speed `σ₁Min`, then no downstream wave `w ∈ rest` in a geometrically compatible Riemann solution
can have initial speed `w.2.2.2.1 < σ₁Min` (in particular, when $\lambda_{\Lambda_1} < \lambda_s <
\lambda_{\Lambda_2}$ at `U_L`, starting with a faster $\mathcal{R}_s$ or $\mathcal{R}_{\Lambda_2}$
rarefaction rules out any subsequent slower wave below its entry speed). -/
theorem not_riemannSolution_initial_faster_than_tail {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {U_L U_1 U_R : StateSpace m} {fam₁ : WaveFamily m} {kind₁ : WaveKind}
    {σ₁Min σ₁Max : ℝ} {rest : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)}
    {w : WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ}
    (hw : w ∈ rest) (hfast : w.2.2.2.1 < σ₁Min) :
    ¬ IsRiemannSolution φ rw ro rr f Λfam U_L U_R
        ((fam₁, kind₁, U_1, σ₁Min, σ₁Max) :: rest) := by
  rintro ⟨_, hle₁, hchain⟩
  have hge := (isRiemannChain_speed_ge rest hchain w hw).1
  exact hfast.not_ge (hle₁.trans hge)

/-- Along any `IsRiemannChain` consisting solely of constant states, saturation rarefactions,
saturation contacts, and saturation shocks or composites, the right Darcy velocity equals the left
Darcy velocity `U_R.2.2 = U_L.2.2` and chemical composition is unchanged `U_R.2.1 = U_L.2.1`. -/
theorem riemannChain_y_u_eq_of_saturation {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (steps : List (WaveFamily m × WaveKind × StateSpace m × ℝ × ℝ)) :
    ∀ {p : ℝ} {U_L U_R : StateSpace m},
      IsRiemannChain φ rw ro rr f Λfam p U_L U_R steps →
      (∀ w ∈ steps, w.1 = WaveFamily.saturation ∨ w.2.1 = WaveKind.constant) →
      U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 := by
  induction steps with
  | nil =>
    intro p U_L U_R h _
    simp only [isRiemannChain_nil] at h
    rw [h]
    exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    intro p U_L U_R h hsat
    rcases hd with ⟨fam, kind, U_M, σMin, σMax⟩
    rcases h with ⟨hw, _, _, hrest⟩
    have hhd := hsat (fam, kind, U_M, σMin, σMax) (List.mem_cons_self ..)
    have htl := ih hrest (fun w hw' ↦ hsat w (List.mem_cons_of_mem _ hw'))
    have hstep : U_M.2.1 = U_L.2.1 ∧ U_M.2.2 = U_L.2.2 := by
      cases kind with
      | constant =>
        rw [(isElementaryWave_constant_iff φ rw ro rr f Λfam fam U_L U_M σMin σMax).1 hw |>.1]
        exact ⟨rfl, rfl⟩
      | rarefaction =>
        rcases hhd with rfl | hc
        · exact isElementaryWave_saturation_rarefaction_y_u_eq hw
        · cases hc
      | contact =>
        rcases hhd with rfl | hc
        · exact isElementaryWave_saturation_contact_y_u_eq hw
        · cases hc
      | shock =>
        rcases hhd with rfl | hc
        · have hS := ((isElementaryWave_saturation_shock_iff ..).1 hw).2
          rw [isSaturationLaxShock_def, isSaturationShock_iff] at hS
          exact ⟨hS.1.2.1, hS.1.2.2.1⟩
        · cases hc
      | composite =>
        rcases hhd with rfl | hc
        · exact isElementaryWave_saturation_composite_y_u_eq hw
        · cases hc
    exact ⟨htl.1.trans hstep.1, htl.2.trans hstep.2⟩

end RiemannChains

/-! ### 2. Four-Component Carbonated-Water / Low-Salinity System (`n = 4`, `m = 2`) -/

section CarbonatedWaterModel

/-- Water-phase species densities `(ρ_{w1}, ρ_{w2}, ρ_{w3}, 0)` for the 4-component
carbonated-water low-salinity model (total hydrogen, total chloride, hydrogen minus twice oxygen,
and zero aqueous decane). -/
def carbWaterDensities (ρw1 ρw2 ρw3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  stateVec (ρw1 y) (fun k ↦ if k = 0 then ρw2 y else ρw3 y) 0

/-- Explicit formula for `carbWaterDensities`. -/
theorem carbWaterDensities_def (ρw1 ρw2 ρw3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    carbWaterDensities ρw1 ρw2 ρw3 y =
      stateVec (ρw1 y) (fun k ↦ if k = 0 then ρw2 y else ρw3 y) 0 := by rfl

@[simp, grind =]
theorem carbWaterDensities_zero (ρw1 ρw2 ρw3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbWaterDensities ρw1 ρw2 ρw3 y 0 = ρw1 y := by
  simp [carbWaterDensities_def]

@[simp, grind =]
theorem carbWaterDensities_one (ρw1 ρw2 ρw3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbWaterDensities ρw1 ρw2 ρw3 y 1 = ρw2 y := by
  rw [carbWaterDensities_def, show (1 : Fin 4) = (0 : Fin 2).castSucc.succ from rfl,
    stateVec_castSucc_succ]
  simp

@[simp, grind =]
theorem carbWaterDensities_two (ρw1 ρw2 ρw3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbWaterDensities ρw1 ρw2 ρw3 y 2 = ρw3 y := by
  rw [carbWaterDensities_def, show (2 : Fin 4) = (1 : Fin 2).castSucc.succ from rfl,
    stateVec_castSucc_succ]
  simp

@[simp, grind =]
theorem carbWaterDensities_three (ρw1 ρw2 ρw3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbWaterDensities ρw1 ρw2 ρw3 y 3 = 0 := by
  rw [carbWaterDensities_def, show (3 : Fin 4) = Fin.last 3 from rfl, stateVec_last]

/-- Oil-phase species densities `(0, 0, 4 ρ_{o3}, ρ_{o4})` for the 4-component carbonated-water
low-salinity model (carbon dioxide with stoichiometric factor `4` and decane). -/
def carbOilDensities (ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  stateVec 0 (fun k ↦ if k = 0 then 0 else 4 * ρo3 y) (ρo4 y)

/-- Explicit formula for `carbOilDensities`. -/
theorem carbOilDensities_def (ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    carbOilDensities ρo3 ρo4 y =
      stateVec 0 (fun k ↦ if k = 0 then 0 else 4 * ρo3 y) (ρo4 y) := by rfl

@[simp, grind =]
theorem carbOilDensities_zero (ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbOilDensities ρo3 ρo4 y 0 = 0 := by
  simp [carbOilDensities_def]

@[simp, grind =]
theorem carbOilDensities_one (ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbOilDensities ρo3 ρo4 y 1 = 0 := by
  rw [carbOilDensities_def, show (1 : Fin 4) = (0 : Fin 2).castSucc.succ from rfl,
    stateVec_castSucc_succ]
  simp

@[simp, grind =]
theorem carbOilDensities_two (ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbOilDensities ρo3 ρo4 y 2 = 4 * ρo3 y := by
  rw [carbOilDensities_def, show (2 : Fin 4) = (1 : Fin 2).castSucc.succ from rfl,
    stateVec_castSucc_succ]
  simp

@[simp, grind =]
theorem carbOilDensities_three (ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbOilDensities ρo3 ρo4 y 3 = ρo4 y := by
  rw [carbOilDensities_def, show (3 : Fin 4) = Fin.last 3 from rfl, stateVec_last]

/-- Rock surface-complexation densities `(0, 0, ρ_{r3}, ρ_{r4})` for the 4-component
carbonated-water model. -/
def carbRockAdsorption (ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  stateVec 0 (fun k ↦ if k = 0 then 0 else ρr3 y) (ρr4 y)

/-- Explicit formula for `carbRockAdsorption`. -/
theorem carbRockAdsorption_def (ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    carbRockAdsorption ρr3 ρr4 y =
      stateVec 0 (fun k ↦ if k = 0 then 0 else ρr3 y) (ρr4 y) := by rfl

@[simp, grind =]
theorem carbRockAdsorption_zero (ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbRockAdsorption ρr3 ρr4 y 0 = 0 := by
  simp [carbRockAdsorption_def]

@[simp, grind =]
theorem carbRockAdsorption_one (ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbRockAdsorption ρr3 ρr4 y 1 = 0 := by
  rw [carbRockAdsorption_def, show (1 : Fin 4) = (0 : Fin 2).castSucc.succ from rfl,
    stateVec_castSucc_succ]
  simp

@[simp, grind =]
theorem carbRockAdsorption_two (ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbRockAdsorption ρr3 ρr4 y 2 = ρr3 y := by
  rw [carbRockAdsorption_def, show (2 : Fin 4) = (1 : Fin 2).castSucc.succ from rfl,
    stateVec_castSucc_succ]
  simp

@[simp, grind =]
theorem carbRockAdsorption_three (ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : carbRockAdsorption ρr3 ρr4 y 3 = ρr4 y := by
  rw [carbRockAdsorption_def, show (3 : Fin 4) = Fin.last 3 from rfl, stateVec_last]

/-- Explicit 4-component carbonated-water accumulation vector matching `accumulationMap` on
`StateSpace 2`. -/
theorem accumulationMap_carb_eq (φ : ℝ)
    (ρw1 ρw2 ρw3 ρo3 ρo4 ρr3 ρr4 : EuclideanSpace ℝ (Fin 2) → ℝ) (p : StateSpace 2) :
    accumulationMap φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4)
        (carbRockAdsorption ρr3 ρr4) p =
      ![φ * p.1 * ρw1 p.2.1, φ * p.1 * ρw2 p.2.1,
        p.1 * φ * ρw3 p.2.1 + 4 * φ * (1 - p.1) * ρo3 p.2.1 + (1 - φ) * ρr3 p.2.1,
        (1 - p.1) * φ * ρo4 p.2.1 + (1 - φ) * ρr4 p.2.1] := by
  ext i
  fin_cases i <;> (simp [accumulationMap_def]; ring)

/-- Explicit 4-component carbonated-water normalized base flux vector matching `fluxBaseMap` on
`StateSpace 2`. -/
theorem fluxBaseMap_carb_eq (ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    fluxBaseMap (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) f s y =
      ![f s y * ρw1 y, f s y * ρw2 y,
        f s y * ρw3 y + 4 * (1 - f s y) * ρo3 y, (1 - f s y) * ρo4 y] := by
  ext i
  fin_cases i <;> (simp [fluxBaseMap_def]; ring)

/-- In the 4-component carbonated-water system, species `1` (chloride) vanishes in oil together
with species `0` (total hydrogen), so `elimNu 1 = 0`. -/
@[simp, grind =]
theorem carb_elimNu_one_eq_zero (ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    elimNu (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y 1 = 0 := by
  rw [elimNu_def, carbWaterDensities_zero, carbOilDensities_one, carbWaterDensities_one,
    carbOilDensities_zero]
  ring

/-- In the 4-component carbonated-water system, the last flux elimination coefficient equals
`ν_3 = ρ_{w1}(y) ρ_{o4}(y)`. -/
@[simp, grind =]
theorem carb_elimNu_last_eq (ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    elimNu (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y (Fin.last 3) =
      ρw1 y * ρo4 y := by
  rw [elimNu_def, show Fin.last 3 = (3 : Fin 4) from rfl, carbWaterDensities_zero,
    carbOilDensities_three, carbWaterDensities_three, carbOilDensities_zero]
  ring

/-- Automatic decoupling of `Λ = 0` in the 4-component carbonated-water system: because both
hydrogen and chloride are absent from the oil phase, row `0` of `chemMatA` vanishes identically. -/
theorem carb_chemMatA_row_zero_eq_zero (φ : ℝ)
    (ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    chemMatA φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y 0 r = 0 := by
  rw [chemMatA_apply, elimVarsigma_def]
  have hv : elimVarrho (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y
      ((0 : Fin 2).succ.castSucc) r = 0 := by
    rw [elimVarrho_def, show (0 : Fin 2).succ.castSucc = (1 : Fin 4) from rfl,
      show (fun z ↦ carbOilDensities ρo3 ρo4 z 1) = 0 from funext fun _ ↦ carbOilDensities_one ..,
      show (fun z ↦ carbOilDensities ρo3 ρo4 z 0) = 0 from funext fun _ ↦ carbOilDensities_zero ..]
    simp
  rw [hv, show (0 : Fin 2).succ.castSucc = (1 : Fin 4) from rfl, carb_elimNu_one_eq_zero]
  ring

/-- Consequently `det (chemMatA) = 0` identically for the 4-component carbonated-water system, so
`Λ = 0` (`λ_0 = (u / φ) (f / s)`) is always a root of the stationary-adsorption reduced chemical
eigenvalue equation. -/
theorem carb_det_chemMatA_eq_zero (φ : ℝ)
    (ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (chemMatA φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y).det = 0 :=
  det_eq_zero_of_row_eq_zero 0 (carb_chemMatA_row_zero_eq_zero φ ρw1 ρw2 ρw3 ρo3 ρo4 y)

/-- Under constant rock adsorption `r3, r4`, the `Λ = 0` characteristic field of the 4-component
carbonated-water system is linearly degenerate along any `0`-eigenvector when `ρw1 y ≠ 0`,
`φ ≠ 0`, `s ≠ 0`, and `f` is differentiable at `(s, y)`. -/
theorem carb_linearlyDegenerate_zero {φ s u : ℝ}
    {ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ} (r3 r4 : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {y : EuclideanSpace ℝ (Fin 2)} {r : StateSpace 2}
    (hrw : ρw1 y ≠ 0) (hφ : φ ≠ 0) (hs : s ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hr : pencilMatrix φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4)
        (carbRockAdsorption (fun _ ↦ r3) (fun _ ↦ r4)) f s y u
        (chemicalSpeed φ f s y u 0) *ᵥ stateVec r.1 r.2.1 r.2.2 = 0) :
    fderiv ℝ (fun p : StateSpace 2 ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 0) (s, y, u) r = 0 :=
  linearlyDegenerate_zero_eigenvalue_of_conserved_water (j := 0) (carbOilDensities_zero ρo3 ρo4 y)
    (by rw [show (fun z ↦ carbOilDensities ρo3 ρo4 z 0) = 0 from funext fun _ ↦
        carbOilDensities_zero ..]; simp)
    (by simpa using hrw)
    (by rw [show (fun z ↦ carbRockAdsorption (fun _ ↦ r3) (fun _ ↦ r4) z 0) = 0 from
        funext fun _ ↦ carbRockAdsorption_zero ..]; simp)
    hφ hs hf hr

/-- Invariant `y₁`-plane criterion for the `Λ₁` eigenvector `v = ![0, 1]` in the 4-component
carbonated-water system under stationary rock adsorption: whenever the chloride-to-hydrogen ratio
condition `elimGamma ... 1 1 = 0` holds and `(1, 1)` annihilates `chemMatA - Λ₁ • chemMatB`,
`v = ![0, 1]` is an exact reduced chemical eigenvector keeping `y₁` constant. -/
theorem carb_invariant_plane_eigenvector {φ Λ₁ : ℝ}
    {ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hγ11 : elimGamma (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y 1 1 = 0)
    (h11 : (chemMatA φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y -
      Λ₁ • chemMatB φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y) 1 1 = 0) :
    (chemMatA φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y -
      Λ₁ • chemMatB φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y) *ᵥ
        ![0, 1] = 0 := by
  ext l
  fin_cases l
  · rw [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add, mul_one]
    have hA0 := carb_chemMatA_row_zero_eq_zero φ ρw1 ρw2 ρw3 ρo3 ρo4 y 1
    change chemMatA φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y 0 1 -
        Λ₁ * chemMatB φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y 0 1 = 0
    rw [hA0, zero_sub, neg_eq_zero, mul_eq_zero]
    right
    rw [chemMatB_apply, show (0 : Fin 2).succ.castSucc = (1 : Fin 4) from rfl,
      elimVarsigma_def, elimVartheta_def, carb_elimNu_one_eq_zero, hγ11]
    have hv : elimVarrho (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y 1 1 = 0 := by
      rw [elimVarrho_def,
        show (fun z ↦ carbOilDensities ρo3 ρo4 z 1) = 0 from
          funext fun _ ↦ carbOilDensities_one ..,
        show (fun z ↦ carbOilDensities ρo3 ρo4 z 0) = 0 from
          funext fun _ ↦ carbOilDensities_zero ..]
      simp
    rw [hv]
    ring
  · rw [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h11

/-- Transversal `y₁`-displacement eigenvector criterion at `Λ = 0` in the 4-component
carbonated-water system under stationary rock adsorption: whenever the oil-phase densities `ρo3`
and `ρo4` have zero partial derivative in the chloride direction `y₁` (`k = 0`), `v = ![1, 0]`
annihilates `chemMatA - 0 • chemMatB` and drives pure `y₁`-transversal displacement across
constant-`y₁` planes. -/
theorem carb_transversal_zero_eigenvector {φ : ℝ}
    {ρw1 ρw2 ρw3 ρo3 ρo4 : EuclideanSpace ℝ (Fin 2) → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (ho3 : fderiv ℝ (fun z ↦ carbOilDensities ρo3 ρo4 z 2) y (EuclideanSpace.single 0 1) = 0)
    (ho4 : fderiv ℝ (fun z ↦ carbOilDensities ρo3 ρo4 z 3) y (EuclideanSpace.single 0 1) = 0) :
    (chemMatA φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y -
      (0 : ℝ) • chemMatB φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y) *ᵥ
        ![1, 0] = 0 := by
  rw [zero_smul, sub_zero]
  ext l
  fin_cases l
  · rw [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    exact carb_chemMatA_row_zero_eq_zero φ ρw1 ρw2 ρw3 ρo3 ρo4 y 0
  · rw [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    change chemMatA φ (carbWaterDensities ρw1 ρw2 ρw3) (carbOilDensities ρo3 ρo4) y 1 0 = 0
    rw [chemMatA_apply, elimVarsigma_def,
      show (1 : Fin 2).succ.castSucc = (2 : Fin 4) from rfl,
      show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]
    have h0 :
        fderiv ℝ (fun z ↦ carbOilDensities ρo3 ρo4 z 0) y (EuclideanSpace.single 0 1) = 0 := by
      rw [show (fun z ↦ carbOilDensities ρo3 ρo4 z 0) = 0 from
        funext fun _ ↦ carbOilDensities_zero ..]
      simp
    rw [elimVarrho_def, elimVarrho_def, ho3, ho4, h0]
    ring

end CarbonatedWaterModel

/-! ### 3. General Four-Wave and Three-Wave Riemann Solution Constructors -/

section RiemannSolutions

variable {m : ℕ}

/-- General 4-wave geometrically compatible Riemann solution constructor (`L →[R_s] A →[R_{Λ₁}] B
→[w₃(Λ₂)] C →[H_s] R`) for an arbitrary third elementary wave kind `kind₃` (covering genuine
chemical rarefactions `R_{Λ₂}`, constant-speed linearly degenerate contact curves, and chemical
contact shocks `H_{Λ₂}`). -/
theorem riemannSolution_fourWave_of_compatible {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {i₁ i₂ : Fin m} {kind₃ : WaveKind} {U_L U_A U_B U_C U_R : StateSpace m}
    {σ₁Min σ₁Max σ₂Min σ₂Max σ₃Min σ₃Max σ₄ : ℝ}
    (hw₁ : IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction U_L U_A σ₁Min σ₁Max)
    (hw₂ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₁) .rarefaction U_A U_B σ₂Min σ₂Max)
    (hw₃ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₂) kind₃ U_B U_C σ₃Min σ₃Max)
    (hw₄ : IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_C U_R σ₄ σ₄)
    (hle₁ : σ₁Min ≤ σ₁Max) (hle₁₂ : σ₁Max ≤ σ₂Min) (hle₂ : σ₂Min ≤ σ₂Max)
    (hle₂₃ : σ₂Max ≤ σ₃Min) (hle₃ : σ₃Min ≤ σ₃Max) (hle₃₄ : σ₃Max ≤ σ₄) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R
      [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
       (.chemical i₁, .rarefaction, U_B, σ₂Min, σ₂Max),
       (.chemical i₂, kind₃, U_C, σ₃Min, σ₃Max),
       (.saturation, .shock, U_R, σ₄, σ₄)] := by
  simp only [isRiemannSolution_cons, isRiemannChain_cons, isRiemannChain_nil]
  exact ⟨hw₁, hle₁, hw₂, hle₂, hle₁₂, hw₃, hle₃, hle₂₃, hw₄, le_rfl, hle₃₄, trivial⟩

/-- Specialization of `riemannSolution_fourWave_of_compatible` to the 4-wave sequence
`L →[R_s] A →[R_{Λ₁}] B →[R_{Λ₂}] C →[H_s] R` with a genuine chemical rarefaction `R_{Λ₂}`
spanning the speed interval `[σ₃Min, σ₃Max]`. -/
theorem riemannSolution_fourWave_rarefaction_of_compatible {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {i₁ i₂ : Fin m} {U_L U_A U_B U_C U_R : StateSpace m}
    {σ₁Min σ₁Max σ₂Min σ₂Max σ₃Min σ₃Max σ₄ : ℝ}
    (hw₁ : IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction U_L U_A σ₁Min σ₁Max)
    (hw₂ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₁) .rarefaction U_A U_B σ₂Min σ₂Max)
    (hw₃ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₂) .rarefaction U_B U_C σ₃Min σ₃Max)
    (hw₄ : IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_C U_R σ₄ σ₄)
    (hle₁ : σ₁Min ≤ σ₁Max) (hle₁₂ : σ₁Max ≤ σ₂Min) (hle₂ : σ₂Min ≤ σ₂Max)
    (hle₂₃ : σ₂Max ≤ σ₃Min) (hle₃ : σ₃Min ≤ σ₃Max) (hle₃₄ : σ₃Max ≤ σ₄) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R
      [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
       (.chemical i₁, .rarefaction, U_B, σ₂Min, σ₂Max),
       (.chemical i₂, .rarefaction, U_C, σ₃Min, σ₃Max),
       (.saturation, .shock, U_R, σ₄, σ₄)] :=
  riemannSolution_fourWave_of_compatible hw₁ hw₂ hw₃ hw₄ hle₁ hle₁₂ hle₂ hle₂₃ hle₃ hle₃₄

/-- Specialization of `riemannSolution_fourWave_of_compatible` to the 4-wave sequence
`L →[R_s] A →[R_{Λ₁}] B →[R_{Λ₂}] C →[H_s] R` with a constant-speed linearly degenerate contact
wave `WaveKind.contact` (`IsChemicalContactCurve`) at speed `σ₃`. -/
theorem riemannSolution_fourWave_contact_of_compatible {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {i₁ i₂ : Fin m} {U_L U_A U_B U_C U_R : StateSpace m}
    {σ₁Min σ₁Max σ₂Min σ₂Max σ₃ σ₄ : ℝ}
    (hw₁ : IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction U_L U_A σ₁Min σ₁Max)
    (hw₂ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₁) .rarefaction U_A U_B σ₂Min σ₂Max)
    (hw₃ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₂) .contact U_B U_C σ₃ σ₃)
    (hw₄ : IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_C U_R σ₄ σ₄)
    (hle₁ : σ₁Min ≤ σ₁Max) (hle₁₂ : σ₁Max ≤ σ₂Min) (hle₂ : σ₂Min ≤ σ₂Max)
    (hle₂₃ : σ₂Max ≤ σ₃) (hle₃₄ : σ₃ ≤ σ₄) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R
      [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
       (.chemical i₁, .rarefaction, U_B, σ₂Min, σ₂Max),
       (.chemical i₂, .contact, U_C, σ₃, σ₃),
       (.saturation, .shock, U_R, σ₄, σ₄)] :=
  riemannSolution_fourWave_of_compatible hw₁ hw₂ hw₃ hw₄ hle₁ hle₁₂ hle₂ hle₂₃ le_rfl hle₃₄

/-- Specialization of `riemannSolution_fourWave_of_compatible` to the 4-wave sequence
`L →[R_s] A →[R_{Λ₁}] B →[H_{Λ₂}] C →[H_s] R` with a chemical contact shock `H_{Λ₂}`. -/
theorem riemannSolution_fourWave_shock_of_compatible {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {i₁ i₂ : Fin m} {U_L U_A U_B U_C U_R : StateSpace m}
    {σ₁Min σ₁Max σ₂Min σ₂Max σ₃ σ₄ : ℝ}
    (hw₁ : IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction U_L U_A σ₁Min σ₁Max)
    (hw₂ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₁) .rarefaction U_A U_B σ₂Min σ₂Max)
    (hw₃ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₂) .shock U_B U_C σ₃ σ₃)
    (hw₄ : IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_C U_R σ₄ σ₄)
    (hle₁ : σ₁Min ≤ σ₁Max) (hle₁₂ : σ₁Max ≤ σ₂Min) (hle₂ : σ₂Min ≤ σ₂Max)
    (hle₂₃ : σ₂Max ≤ σ₃) (hle₃₄ : σ₃ ≤ σ₄) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R
      [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
       (.chemical i₁, .rarefaction, U_B, σ₂Min, σ₂Max),
       (.chemical i₂, .shock, U_C, σ₃, σ₃),
       (.saturation, .shock, U_R, σ₄, σ₄)] :=
  riemannSolution_fourWave_of_compatible hw₁ hw₂ hw₃ hw₄ hle₁ hle₁₂ hle₂ hle₂₃ le_rfl hle₃₄

/-- General 3-wave geometrically compatible Riemann solution constructor (`L →[R_s] A →[R_{Λ₁}] B
→[H_s] R`) combining saturation rarefaction, chemical rarefaction, and saturation shock waves
under non-decreasing speeds. -/
theorem riemannSolution_threeWave_of_compatible {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {i₁ : Fin m} {U_L U_A U_B U_R : StateSpace m}
    {σ₁Min σ₁Max σ₂Min σ₂Max σ₃ : ℝ}
    (hw₁ : IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction U_L U_A σ₁Min σ₁Max)
    (hw₂ : IsElementaryWave φ rw ro rr f Λfam (.chemical i₁) .rarefaction U_A U_B σ₂Min σ₂Max)
    (hw₃ : IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_B U_R σ₃ σ₃)
    (hle₁ : σ₁Min ≤ σ₁Max) (hle₁₂ : σ₁Max ≤ σ₂Min) (hle₂ : σ₂Min ≤ σ₂Max)
    (hle₂₃ : σ₂Max ≤ σ₃) :
    IsRiemannSolution φ rw ro rr f Λfam U_L U_R
      [(.saturation, .rarefaction, U_A, σ₁Min, σ₁Max),
       (.chemical i₁, .rarefaction, U_B, σ₂Min, σ₂Max),
       (.saturation, .shock, U_R, σ₃, σ₃)] := by
  simp only [isRiemannSolution_cons, isRiemannChain_cons, isRiemannChain_nil]
  exact ⟨hw₁, hle₁, hw₂, hle₂, hle₁₂, hw₃, le_rfl, hle₂₃, trivial⟩

end RiemannSolutions

end Papers.arxiv_2207_05625
