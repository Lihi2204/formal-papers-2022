module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_12098.OneDimRecurrence
public import «Papers».arxiv_2211_12098.TwoDimProfiles

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Monoid

/-!
# Two-Dimensional Mode-`k` Recurrences and `k → 0` Continuity

Block-matrix recurrences `M_{2D}(k) v_k^n = N_{2D}(k) v_k^{n-1}` and `v_k^n = T_N^{2D}(k) v_k^{n-1}`
for Dirichlet and Neumann regimes and `k → 0` (`k ≠ 0`) convergence to the 1D iteration matrices
from Section 3 of Stefano Berrone and Tommaso Vanzan, *Weak scalability of domain decomposition
methods for discrete fracture networks* (`arXiv:2211.12098`,
`Vanzan_mini06.tex`, lines 326–354).

## Main declarations

- **2D Dirichlet mode-`k` matrices & recurrence**: `dirichletM2D`, `dirichletM2DInv`,
  `dirichletN2D`, `dirichletIter2D`, `isUnit_dirichletM2D`, `dirichletM2D_inv_eq`,
  `dirichletM2D_mulVec_traceVec_eq`, `traceVec_eq_dirichletIter2D_mulVec`.
- **2D Neumann mode-`k` matrices & recurrence**: `neumannM2D`, `neumannM2DInv`, `neumannN2D`,
  `neumannIter2D`, `isUnit_neumannM2D`, `neumannM2D_inv_eq`, `neumannM2D_mulVec_traceVec_eq`,
  `traceVec_eq_neumannIter2D_mulVec`.
- **Continuity as `k → 0`**: `tendsto_dirichletM2D_zero`, `tendsto_dirichletN2D_zero`,
  `tendsto_dirichletIter2D_zero`, `tendsto_neumannM2D_zero`, `tendsto_neumannN2D_zero`,
  `tendsto_neumannIter2D_zero`.

## Source notes

- `Vanzan_mini06.tex`, lines 329–344 omits the transverse wave-number prefactor `\omega_k = k \pi /
  L` multiplying `\coth` and `1 / \sinh` in `M_{2D}`, `N_{2D}` (present in `f_1(k), f_2(k)` on line
  363 and required for `M_{2D}(k) → M_N` as `k → 0`), and line 331 writes the `(1, 2)` entry of
  `F_2` as `-1 / \coth(\omega_k (\gamma_2 - \gamma_1))` instead of `-1 / \sinh(\omega_k (\gamma_2 -
  \gamma_1))`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Filter Topology
open scoped Matrix

/-! ### Shared Block-Matrix Helpers -/

private lemma mul_coth_pos_of_ne_zero {ω d : ℝ} (hω : ω ≠ 0) (hd : 0 < d) :
    0 < ω * Real.coth (ω * d) := by
  have h : ω * Real.coth (ω * d) = Real.mulCoth (ω * d) / d := by
    rw [Real.mulCoth_of_ne_zero (mul_ne_zero hω hd.ne')]; field_simp [hd.ne']
  rw [h]; exact div_pos (Real.mulCoth_pos _) hd

private lemma mul_tanh_pos_of_ne_zero {ω d : ℝ} (hω : ω ≠ 0) (hd : 0 < d) :
    0 < ω * Real.tanh (ω * d) := by
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · have hpos : 0 < -ω := neg_pos.mpr hlt
    have h : ω * Real.tanh (ω * d) = (-ω) * Real.tanh ((-ω) * d) := by
      rw [show (-ω) * d = -(ω * d) by ring, Real.tanh_neg]; ring
    rw [h, Real.tanh_eq_sinh_div_cosh]
    exact mul_pos hpos (div_pos (Real.sinh_pos_iff.mpr (mul_pos hpos hd)) (Real.cosh_pos _))
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_pos hgt (div_pos (Real.sinh_pos_iff.mpr (mul_pos hgt hd)) (Real.cosh_pos _))

private lemma symmBlock_coth_mul_inv {N : ℕ} {p ω d c₁ c₂ d₁ d₄ : ℝ}
    (hp : 0 < p) (hω : ω ≠ 0) (hd : 0 < d) (hc₁ : 0 < ω * c₁) (hc₂ : 0 < ω * c₂)
    (hd₁ : 0 < d₁) (hd₄ : 0 < d₄) :
    let α := p + ω * (c₁ + Real.coth (ω * d)); let β := ω / Real.sinh (ω * d)
    let δ := p + ω * (c₂ + Real.coth (ω * d)); let det := α * δ - β ^ 2
    staircaseBlockDiag N d₁ α (-β) δ d₄ *
      staircaseBlockDiag N d₁⁻¹ (δ / det) (β / det) (α / det) d₄⁻¹ = 1 := by
  intro α β δ det
  have hpyth := Real.coth_sq_sub_one (mul_ne_zero hω hd.ne')
  have hcoth : 0 < ω * Real.coth (ω * d) := mul_coth_pos_of_ne_zero hω hd
  have hdet_eq : det = (p + ω * c₁) * (p + ω * c₂) +
      ω * Real.coth (ω * d) * (2 * p + ω * c₁ + ω * c₂) +
      ω ^ 2 * (Real.coth (ω * d) ^ 2 - 1 / Real.sinh (ω * d) ^ 2) := by
    simp only [det, α, β, δ]; ring
  have hdet_pos : 0 < det := by
    rw [hdet_eq, show Real.coth (ω * d) ^ 2 - 1 / Real.sinh (ω * d) ^ 2 = 1 by linarith]
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω; positivity
  exact staircaseBlockDiag_mul_eq_one (mul_inv_cancel₀ hd₁.ne') (mul_inv_cancel₀ hd₄.ne')
    (by field_simp [hdet_pos.ne']; ring) (by ring) (by ring) (by field_simp [hdet_pos.ne']; ring)

private def HasModeJumpFormula (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ ω j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄ : ℝ) :
    Prop :=
  j₁₂ = j₂₁ ∧
  (∀ (v : ℝ → ℝ) (j : Fin N) (dL dR : ℝ),
    SolvesModeFracture1D bc N L γ₁ γ₂ 1 ω v j → j.val + 1 < N → HasOneSidedDerivAt v γ₂ dL dR →
    if j.val = 0 then derivJump dL dR = j₁ * v γ₂ else derivJump dL dR = j₂₁ * v γ₁ + j₂₂ * v γ₂) ∧
  (∀ (v : ℝ → ℝ) (j : Fin N) (dL dR : ℝ),
    SolvesModeFracture1D bc N L γ₁ γ₂ 1 ω v j → 0 < j.val → HasOneSidedDerivAt v γ₁ dL dR →
    if j.val + 1 = N then derivJump dL dR = j₄ * v γ₁
    else derivJump dL dR = j₁₁ * v γ₁ + j₁₂ * v γ₂)

private lemma staircase_mode_osm_mulVec_traceVec {bc : BoundaryKind} {N : ℕ}
    {L γ₁ γ₂ ω p j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄ : ℝ} {ePrev eNext : Fin N → ℝ → ℝ}
    (hjump : HasModeJumpFormula bc N L γ₁ γ₂ ω j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄)
    (hePrev : ∀ j : Fin N, SolvesModeFracture1D bc N L γ₁ γ₂ 1 ω (ePrev j) j)
    (heNext : Is2DModeOSMStep bc N L γ₁ γ₂ (fun _ ↦ 1) ω ePrev eNext (fun _ ↦ p) (fun _ ↦ p)) :
    staircaseBlockDiag N (p + j₁) (p + j₁₁) j₁₂ (p + j₂₂) (p + j₄) *ᵥ traceVec N γ₁ γ₂ eNext =
      staircaseBlockOff N (p - j₁₁) (-j₁₂) (p - j₂₂) (p - j₄) (p - j₁) *ᵥ
        traceVec N γ₁ γ₂ ePrev := by
  have tvE : ∀ u k hk (_ : k % 2 = 0) (j : Fin N), k / 2 = j.val →
      traceVec N γ₁ γ₂ u ⟨k, hk⟩ = u j γ₂ := fun u k hk he j hj ↦ by
    rw [traceVec_def]; simp only [he, ↓reduceIte]; congr 1; exact Fin.ext hj
  have tvO : ∀ u k hk (_ : k % 2 ≠ 0) (j : Fin N), k / 2 + 1 = j.val →
      traceVec N γ₁ γ₂ u ⟨k, hk⟩ = u j γ₁ := fun u k hk ho j hj ↦ by
    rw [traceVec_def]; simp only [ho, ↓reduceIte]; congr 1; exact Fin.ext hj
  rw [is2DModeOSMStep_def] at heNext; rcases heNext with ⟨_, hN, hsolNext, hRobinL, hRobinR⟩
  ext i; have hilt := i.isLt; let m : Fin (N - 1) := ⟨i.val / 2, by omega⟩
  have hm := m.isLt; have hmval : m.val = i.val / 2 := rfl
  by_cases hi_ev : i.val % 2 = 0
  · rcases hRobinL m with ⟨dLm, dRm, dLsP, dRsP, hdm, hdsP, hrob⟩
    let jL : Fin N := ⟨m.val, by omega⟩; let jR : Fin N := ⟨m.val + 1, by omega⟩
    have hjLv : jL.val = m.val := rfl; have hjRv : jR.val = m.val + 1 := rfl
    have hjL := hjump.2.1 (eNext jL) jL dLm dRm (hsolNext jL) (by omega) hdm
    have hjR := hjump.2.2 (ePrev jR) jR dLsP dRsP (hePrev jR) (by omega) hdsP
    have hL : (staircaseBlockDiag N (p + j₁) (p + j₁₁) j₁₂ (p + j₂₂) (p + j₄) *ᵥ
        traceVec N γ₁ γ₂ eNext) i = derivJump dLm dRm + p * eNext jL γ₂ := by
      by_cases hm0 : m.val = 0
      · have hjL0 : jL.val = 0 := by omega
        simp only [hjL0, ↓reduceIte] at hjL
        rw [staircaseBlockDiag_mulVec_zero _ _ _ _ _ _ (by omega),
          tvE eNext 0 (by omega) (by decide) jL (by omega), hjL]; ring
      · have hjL0 : jL.val ≠ 0 := by omega
        simp only [hjL0, ↓reduceIte] at hjL
        rw [staircaseBlockDiag_mulVec_even _ _ _ _ _ _ (by omega) (by omega) (by omega),
          tvO eNext (i.val - 1) (by omega) (by omega) jL (by omega),
          tvE eNext i.val hilt hi_ev jL (by omega), hjL, hjump.1]; ring
    have hR : (staircaseBlockOff N (p - j₁₁) (-j₁₂) (p - j₂₂) (p - j₄) (p - j₁) *ᵥ
        traceVec N γ₁ γ₂ ePrev) i = -derivJump dLsP dRsP + p * ePrev jR γ₁ := by
      by_cases hmN : m.val + 1 + 1 = N
      · have hjRN : jR.val + 1 = N := by omega
        simp only [hjRN, ↓reduceIte] at hjR
        rw [staircaseBlockOff_mulVec_even_last _ _ _ _ _ _ hi_ev (by omega),
          tvO ePrev (i.val + 1) (by omega) (by omega) jR (by omega), hjR]; ring
      · have hjRN : jR.val + 1 ≠ N := by omega
        simp only [hjRN, ↓reduceIte] at hjR
        rw [staircaseBlockOff_mulVec_even_mid _ _ _ _ _ _ hi_ev (by omega),
          tvO ePrev (i.val + 1) (by omega) (by omega) jR (by omega),
          tvE ePrev (i.val + 2) (by omega) (by omega) jR (by omega), hjR]; ring
    rw [hL, hR]; simpa [one_mul, jL, jR, m] using hrob
  · rcases hRobinR m with ⟨dLs, dRs, dLmP, dRmP, hds, hdmP, hrob⟩
    let jL : Fin N := ⟨m.val + 1, by omega⟩; let jR : Fin N := ⟨m.val, by omega⟩
    have hjLv : jL.val = m.val + 1 := rfl; have hjRv : jR.val = m.val := rfl
    have hjL := hjump.2.2 (eNext jL) jL dLs dRs (hsolNext jL) (by omega) hds
    have hjR := hjump.2.1 (ePrev jR) jR dLmP dRmP (hePrev jR) (by omega) hdmP
    have hL : (staircaseBlockDiag N (p + j₁) (p + j₁₁) j₁₂ (p + j₂₂) (p + j₄) *ᵥ
        traceVec N γ₁ γ₂ eNext) i = derivJump dLs dRs + p * eNext jL γ₁ := by
      by_cases hmN : m.val + 1 + 1 = N
      · have hjLN : jL.val + 1 = N := by omega
        simp only [hjLN, ↓reduceIte] at hjL
        rw [staircaseBlockDiag_mulVec_last _ _ _ _ _ _ (by omega) (by omega),
          tvO eNext (2 * (N - 1) - 1) (by omega) (by omega) jL (by omega), hjL]; ring
      · have hjLN : jL.val + 1 ≠ N := by omega
        simp only [hjLN, ↓reduceIte] at hjL
        rw [staircaseBlockDiag_mulVec_odd _ _ _ _ _ _ (by omega) (by omega) (by omega),
          tvE eNext (i.val + 1) (by omega) (by omega) jL (by omega),
          tvO eNext i.val hilt hi_ev jL (by omega), hjL]; ring
    have hR : (staircaseBlockOff N (p - j₁₁) (-j₁₂) (p - j₂₂) (p - j₄) (p - j₁) *ᵥ
        traceVec N γ₁ γ₂ ePrev) i = -derivJump dLmP dRmP + p * ePrev jR γ₂ := by
      by_cases hm0 : m.val = 0
      · have hjR0 : jR.val = 0 := by omega
        simp only [hjR0, ↓reduceIte] at hjR
        rw [staircaseBlockOff_mulVec_odd_one _ _ _ _ _ _ hi_ev (by omega),
          tvE ePrev 0 (by omega) (by decide) jR (by omega), hjR]; ring
      · have hjR0 : jR.val ≠ 0 := by omega
        simp only [hjR0, ↓reduceIte] at hjR
        rw [staircaseBlockOff_mulVec_odd_mid _ _ _ _ _ _ hi_ev (by omega),
          tvO ePrev (i.val - 2) (by omega) (by omega) jR (by omega),
          tvE ePrev (i.val - 1) (by omega) (by omega) jR (by omega),
          hjR, hjump.1]; ring
    rw [hL, hR]; simpa [one_mul, jL, jR, m] using hrob

/-! ### 1. 2D Dirichlet Mode-`k` Matrices & Recurrence -/

/-- Block-diagonal left-hand matrix `M_{2D}(k)` for the 2D Dirichlet OSM mode-`k` recurrence. -/
def dirichletM2D (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let ω := modeWaveNumber L k
  staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))))
    (p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁)))) (-(ω / Real.sinh (ω * (γ₂ - γ₁))))
    (p + ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
    (p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))))

theorem dirichletM2D_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : dirichletM2D N L γ₁ γ₂ p k =
    let ω := modeWaveNumber L k
    staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))))
      (p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))))
      (-(ω / Real.sinh (ω * (γ₂ - γ₁))))
      (p + ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
      (p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁)))) := by unfold dirichletM2D; rfl

/-- Explicit block-diagonal inverse of `dirichletM2D`. -/
def dirichletM2DInv (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let ω := modeWaveNumber L k
  let α := p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁)))
  let β := ω / Real.sinh (ω * (γ₂ - γ₁))
  let δ := p + ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁)))
  let detF₂ := α * δ - β ^ 2
  staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))))⁻¹
    (δ / detF₂) (β / detF₂) (α / detF₂)
    (p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))))⁻¹

theorem dirichletM2DInv_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : dirichletM2DInv N L γ₁ γ₂ p k =
    let ω := modeWaveNumber L k
    let α := p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁)))
    let β := ω / Real.sinh (ω * (γ₂ - γ₁))
    let δ := p + ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁)))
    let detF₂ := α * δ - β ^ 2
    staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))))⁻¹
      (δ / detF₂) (β / detF₂) (α / detF₂)
      (p + ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))))⁻¹ := by
  unfold dirichletM2DInv; rfl

/-- Right-hand trace coupling matrix `N_{2D}(k)` for the 2D Dirichlet OSM mode-`k` recurrence. -/
def dirichletN2D (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let ω := modeWaveNumber L k
  staircaseBlockOff N (p - ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))))
    (ω / Real.sinh (ω * (γ₂ - γ₁)))
    (p - ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
    (p - ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))))
    (p - ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))))

theorem dirichletN2D_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : dirichletN2D N L γ₁ γ₂ p k =
    let ω := modeWaveNumber L k
    staircaseBlockOff N (p - ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))))
      (ω / Real.sinh (ω * (γ₂ - γ₁)))
      (p - ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
      (p - ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))))
      (p - ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂)))) := by unfold dirichletN2D; rfl

/-- 2D Dirichlet OSM mode-`k` iteration matrix `T_N^{2D}(k) = M_{2D}(k)⁻¹ * N_{2D}(k)`. -/
def dirichletIter2D (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  (dirichletM2D N L γ₁ γ₂ p k)⁻¹ * dirichletN2D N L γ₁ γ₂ p k

theorem dirichletIter2D_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : dirichletIter2D N L γ₁ γ₂ p k =
    (dirichletM2D N L γ₁ γ₂ p k)⁻¹ * dirichletN2D N L γ₁ γ₂ p k := by unfold dirichletIter2D; rfl

private lemma dirichletM2D_mul_inv {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0) :
    dirichletM2D N L γ₁ γ₂ p k * dirichletM2DInv N L γ₁ γ₂ p k = 1 := by
  rw [dirichletM2D_def, dirichletM2DInv_def]; set ω := modeWaveNumber L k
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' hk
  have hc1 := mul_coth_pos_of_ne_zero hω hgeom.γ₁_pos
  have hc2 := mul_coth_pos_of_ne_zero hω hgeom.γ₂_pos
  have hcL1 := mul_coth_pos_of_ne_zero hω hgeom.L_sub_γ₁_pos
  have hcL2 := mul_coth_pos_of_ne_zero hω hgeom.L_sub_γ₂_pos
  simpa only [mul_add] using symmBlock_coth_mul_inv (N := N) hp hω hgeom.γ₂_sub_γ₁_pos hc1 hcL2
    (by linarith) (by linarith)

/-- `dirichletM2D N L γ₁ γ₂ p k` is invertible for valid staircase geometry, `0 < p`, `k ≠ 0`. -/
theorem isUnit_dirichletM2D {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0) :
    IsUnit (dirichletM2D N L γ₁ γ₂ p k) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (dirichletM2D_mul_inv hgeom hp hk))

/-- Explicit formula `(dirichletM2D N L γ₁ γ₂ p k)⁻¹ = dirichletM2DInv N L γ₁ γ₂ p k`. -/
theorem dirichletM2D_inv_eq {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0) :
    (dirichletM2D N L γ₁ γ₂ p k)⁻¹ = dirichletM2DInv N L γ₁ γ₂ p k :=
  Matrix.inv_eq_right_inv (dirichletM2D_mul_inv hgeom hp hk)

/-- PDE-to-matrix recurrence for the 2D Dirichlet OSM mode-`k` step (`k ≠ 0`):
`M_{2D}(k) v_k^n = N_{2D}(k) v_k^{n-1}`. -/
theorem dirichletM2D_mulVec_traceVec_eq {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    {ePrev eNext : Fin N → ℝ → ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hk : k ≠ 0)
    (hePrev : ∀ j : Fin N,
      SolvesModeFracture1D .dirichlet N L γ₁ γ₂ 1 (modeWaveNumber L k) (ePrev j) j)
    (heNext : Is2DModeOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (modeWaveNumber L k)
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p)) :
    dirichletM2D N L γ₁ γ₂ p k *ᵥ traceVec N γ₁ γ₂ eNext =
      dirichletN2D N L γ₁ γ₂ p k *ᵥ traceVec N γ₁ γ₂ ePrev := by
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' hk
  have hj : HasModeJumpFormula .dirichlet N L γ₁ γ₂ (modeWaveNumber L k)
      (modeWaveNumber L k * (Real.coth (modeWaveNumber L k * γ₂) +
        Real.coth (modeWaveNumber L k * (L - γ₂))))
      (-(modeWaveNumber L k / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))))
      (modeWaveNumber L k * (Real.coth (modeWaveNumber L k * (L - γ₂)) +
        Real.coth (modeWaveNumber L k * (γ₂ - γ₁))))
      (modeWaveNumber L k * (Real.coth (modeWaveNumber L k * γ₁) +
        Real.coth (modeWaveNumber L k * (γ₂ - γ₁))))
      (-(modeWaveNumber L k / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))))
      (modeWaveNumber L k * (Real.coth (modeWaveNumber L k * γ₁) +
        Real.coth (modeWaveNumber L k * (L - γ₁)))) :=
    ⟨rfl, fun v j dL dR hs h hj ↦ by
        have hg := sinh_dirichlet_jump_γ₂ hgeom one_ne_zero hω hs h hj
        split_ifs at hg ⊢ <;> linarith,
      fun v j dL dR hs h hj ↦ by
        have hg := sinh_dirichlet_jump_γ₁ hgeom one_ne_zero hω hs h hj
        split_ifs at hg ⊢ <;> linarith⟩
  rw [dirichletM2D_def, dirichletN2D_def]
  simpa [neg_neg] using staircase_mode_osm_mulVec_traceVec hj hePrev heNext

/-- Explicit mode-`k` iteration recurrence `v_k^n = T_N^{2D}(k) v_k^{n-1}` for `k ≠ 0`, `0 < p`. -/
theorem traceVec_eq_dirichletIter2D_mulVec {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    {ePrev eNext : Fin N → ℝ → ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0)
    (hePrev : ∀ j : Fin N,
      SolvesModeFracture1D .dirichlet N L γ₁ γ₂ 1 (modeWaveNumber L k) (ePrev j) j)
    (heNext : Is2DModeOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (modeWaveNumber L k)
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p)) :
    traceVec N γ₁ γ₂ eNext = dirichletIter2D N L γ₁ γ₂ p k *ᵥ traceVec N γ₁ γ₂ ePrev := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dirichletM2D (N := N) hgeom hp hk)
  rw [dirichletIter2D_def, ← Matrix.mulVec_mulVec,
    ← dirichletM2D_mulVec_traceVec_eq hgeom hk hePrev heNext,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-! ### 2. 2D Neumann Mode-`k` Matrices & Recurrence -/

/-- Block-diagonal left-hand matrix `\widetilde{M}_{2D}(k)` for the 2D Neumann OSM mode-`k`
recurrence. -/
def neumannM2D (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let ω := modeWaveNumber L k
  staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂))))
    (p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁)))) (-(ω / Real.sinh (ω * (γ₂ - γ₁))))
    (p + ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
    (p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁))))

theorem neumannM2D_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : neumannM2D N L γ₁ γ₂ p k =
    let ω := modeWaveNumber L k
    staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂))))
      (p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))))
      (-(ω / Real.sinh (ω * (γ₂ - γ₁))))
      (p + ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
      (p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁)))) := by unfold neumannM2D; rfl

/-- Explicit block-diagonal inverse of `neumannM2D`. -/
def neumannM2DInv (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let ω := modeWaveNumber L k
  let α := p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁)))
  let β := ω / Real.sinh (ω * (γ₂ - γ₁))
  let δ := p + ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁)))
  let detF₂ := α * δ - β ^ 2
  staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂))))⁻¹
    (δ / detF₂) (β / detF₂) (α / detF₂)
    (p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁))))⁻¹

theorem neumannM2DInv_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : neumannM2DInv N L γ₁ γ₂ p k =
    let ω := modeWaveNumber L k
    let α := p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁)))
    let β := ω / Real.sinh (ω * (γ₂ - γ₁))
    let δ := p + ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁)))
    let detF₂ := α * δ - β ^ 2
    staircaseBlockDiag N (p + ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂))))⁻¹
      (δ / detF₂) (β / detF₂) (α / detF₂)
      (p + ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁))))⁻¹ := by unfold neumannM2DInv; rfl

/-- Right-hand trace coupling matrix `\widetilde{N}_{2D}(k)` for the 2D Neumann OSM mode-`k`
recurrence. -/
def neumannN2D (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let ω := modeWaveNumber L k
  staircaseBlockOff N (p - ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))))
    (ω / Real.sinh (ω * (γ₂ - γ₁)))
    (p - ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
    (p - ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁))))
    (p - ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂))))

theorem neumannN2D_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : neumannN2D N L γ₁ γ₂ p k =
    let ω := modeWaveNumber L k
    staircaseBlockOff N (p - ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))))
      (ω / Real.sinh (ω * (γ₂ - γ₁)))
      (p - ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))))
      (p - ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁))))
      (p - ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂)))) := by unfold neumannN2D; rfl

/-- 2D Neumann OSM mode-`k` iteration matrix
`\widetilde{T}_N^{2D}(k) = \widetilde{M}_{2D}(k)⁻¹ * \widetilde{N}_{2D}(k)`. -/
def neumannIter2D (N : ℕ) (L γ₁ γ₂ p k : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  (neumannM2D N L γ₁ γ₂ p k)⁻¹ * neumannN2D N L γ₁ γ₂ p k

theorem neumannIter2D_def (N : ℕ) (L γ₁ γ₂ p k : ℝ) : neumannIter2D N L γ₁ γ₂ p k =
    (neumannM2D N L γ₁ γ₂ p k)⁻¹ * neumannN2D N L γ₁ γ₂ p k := by unfold neumannIter2D; rfl

private lemma neumannM2D_mul_inv {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0) :
    neumannM2D N L γ₁ γ₂ p k * neumannM2DInv N L γ₁ γ₂ p k = 1 := by
  rw [neumannM2D_def, neumannM2DInv_def]; set ω := modeWaveNumber L k
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' hk
  have hc2 := mul_coth_pos_of_ne_zero hω hgeom.γ₂_pos
  have hcL1 := mul_coth_pos_of_ne_zero hω hgeom.L_sub_γ₁_pos
  have ht1 := mul_tanh_pos_of_ne_zero hω hgeom.γ₁_pos
  have htL2 := mul_tanh_pos_of_ne_zero hω hgeom.L_sub_γ₂_pos
  simpa only [mul_add] using symmBlock_coth_mul_inv (N := N) hp hω hgeom.γ₂_sub_γ₁_pos ht1 htL2
    (by linarith) (by linarith)

/-- `neumannM2D N L γ₁ γ₂ p k` is invertible for valid staircase geometry, `0 < p`, `k ≠ 0`. -/
theorem isUnit_neumannM2D {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0) :
    IsUnit (neumannM2D N L γ₁ γ₂ p k) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (neumannM2D_mul_inv hgeom hp hk))

/-- Explicit formula `(neumannM2D N L γ₁ γ₂ p k)⁻¹ = neumannM2DInv N L γ₁ γ₂ p k`. -/
theorem neumannM2D_inv_eq {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0) :
    (neumannM2D N L γ₁ γ₂ p k)⁻¹ = neumannM2DInv N L γ₁ γ₂ p k :=
  Matrix.inv_eq_right_inv (neumannM2D_mul_inv hgeom hp hk)

/-- PDE-to-matrix recurrence for the 2D Neumann OSM mode-`k` step (`k ≠ 0`):
`\widetilde{M}_{2D}(k) v_k^n = \widetilde{N}_{2D}(k) v_k^{n-1}`. -/
theorem neumannM2D_mulVec_traceVec_eq {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    {ePrev eNext : Fin N → ℝ → ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hk : k ≠ 0)
    (hePrev : ∀ j : Fin N,
      SolvesModeFracture1D .neumann N L γ₁ γ₂ 1 (modeWaveNumber L k) (ePrev j) j)
    (heNext : Is2DModeOSMStep .neumann N L γ₁ γ₂ (fun _ ↦ 1) (modeWaveNumber L k)
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p)) :
    neumannM2D N L γ₁ γ₂ p k *ᵥ traceVec N γ₁ γ₂ eNext =
      neumannN2D N L γ₁ γ₂ p k *ᵥ traceVec N γ₁ γ₂ ePrev := by
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' hk
  have hj : HasModeJumpFormula .neumann N L γ₁ γ₂ (modeWaveNumber L k)
      (modeWaveNumber L k * (Real.coth (modeWaveNumber L k * γ₂) +
        Real.tanh (modeWaveNumber L k * (L - γ₂))))
      (-(modeWaveNumber L k / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))))
      (modeWaveNumber L k * (Real.tanh (modeWaveNumber L k * (L - γ₂)) +
        Real.coth (modeWaveNumber L k * (γ₂ - γ₁))))
      (modeWaveNumber L k * (Real.tanh (modeWaveNumber L k * γ₁) +
        Real.coth (modeWaveNumber L k * (γ₂ - γ₁))))
      (-(modeWaveNumber L k / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))))
      (modeWaveNumber L k * (Real.tanh (modeWaveNumber L k * γ₁) +
        Real.coth (modeWaveNumber L k * (L - γ₁)))) :=
    ⟨rfl, fun v j dL dR hs h hd ↦ by
        have hg := coshSinh_neumann_jump_γ₂ hgeom one_ne_zero hω hs h hd
        split_ifs at hg ⊢ <;> linarith,
      fun v j dL dR hs h hd ↦ by
        have hg := coshSinh_neumann_jump_γ₁ hgeom one_ne_zero hω hs h hd
        split_ifs at hg ⊢ <;> linarith⟩
  rw [neumannM2D_def, neumannN2D_def]
  simpa [neg_neg] using staircase_mode_osm_mulVec_traceVec hj hePrev heNext

/-- Explicit mode-`k` iteration recurrence `v_k^n = \widetilde{T}_N^{2D}(k) v_k^{n-1}` for
`k ≠ 0`, `0 < p`. -/
theorem traceVec_eq_neumannIter2D_mulVec {N : ℕ} {L γ₁ γ₂ p k : ℝ}
    {ePrev eNext : Fin N → ℝ → ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) (hk : k ≠ 0)
    (hePrev : ∀ j : Fin N,
      SolvesModeFracture1D .neumann N L γ₁ γ₂ 1 (modeWaveNumber L k) (ePrev j) j)
    (heNext : Is2DModeOSMStep .neumann N L γ₁ γ₂ (fun _ ↦ 1) (modeWaveNumber L k)
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p)) :
    traceVec N γ₁ γ₂ eNext = neumannIter2D N L γ₁ γ₂ p k *ᵥ traceVec N γ₁ γ₂ ePrev := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_neumannM2D (N := N) hgeom hp hk)
  rw [neumannIter2D_def, ← Matrix.mulVec_mulVec,
    ← neumannM2D_mulVec_traceVec_eq hgeom hk hePrev heNext,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-! ### 3. Continuity as `k → 0` (`k ≠ 0`) -/

private lemma continuous_modeWaveNumber (L : ℝ) : Continuous (modeWaveNumber L) := by
  rw [funext (modeWaveNumber_def L)]; fun_prop

private lemma tendsto_modeWaveNumber_mul_coth_zero {L d : ℝ} (hL : L ≠ 0) (hd : d ≠ 0) :
    Tendsto (fun k : ℝ ↦ modeWaveNumber L k * Real.coth (modeWaveNumber L k * d))
      (𝓝[≠] 0) (𝓝 (1 / d)) := by
  have hcont : Tendsto (fun k : ℝ ↦ Real.mulCoth (modeWaveNumber L k * d) / d)
      (𝓝[≠] 0) (𝓝 (1 / d)) := by
    have h0 : Real.mulCoth (modeWaveNumber L 0 * d) / d = 1 / d := by simp
    rw [← h0]
    exact ((Real.continuous_mulCoth.comp ((continuous_modeWaveNumber L).mul_const d)).div_const
      d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [Set.mem_compl_singleton_iff] at hk
  rw [Real.mulCoth_of_ne_zero (mul_ne_zero (modeWaveNumber_ne_zero hL hk) hd)]; field_simp [hd]

private lemma tendsto_modeWaveNumber_mul_tanh_zero (L d : ℝ) :
    Tendsto (fun k : ℝ ↦ modeWaveNumber L k * Real.tanh (modeWaveNumber L k * d))
      (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun k : ℝ ↦ modeWaveNumber L k * Real.tanh (modeWaveNumber L k * d)) :=
    (continuous_modeWaveNumber L).mul
      (Real.continuous_tanh.comp ((continuous_modeWaveNumber L).mul_const d))
  simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_modeWaveNumber_coth_pair_zero {L a b : ℝ}
    (hL : L ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun k : ℝ ↦ modeWaveNumber L k *
        (Real.coth (modeWaveNumber L k * a) + Real.coth (modeWaveNumber L k * b)))
      (𝓝[≠] 0) (𝓝 ((a + b) / (a * b))) := by
  convert (tendsto_modeWaveNumber_mul_coth_zero hL ha).add
    (tendsto_modeWaveNumber_mul_coth_zero hL hb) using 1
  · funext k; ring
  · rw [add_comm]; field_simp [ha, hb]

private lemma tendsto_modeWaveNumber_coth_tanh_zero {L a : ℝ} (b : ℝ) (hL : L ≠ 0) (ha : a ≠ 0) :
    Tendsto (fun k : ℝ ↦ modeWaveNumber L k *
        (Real.coth (modeWaveNumber L k * a) + Real.tanh (modeWaveNumber L k * b)))
      (𝓝[≠] 0) (𝓝 (1 / a)) := by
  convert (tendsto_modeWaveNumber_mul_coth_zero hL ha).add
    (tendsto_modeWaveNumber_mul_tanh_zero L b) using 1 <;> [funext k; simp]
  ring

private lemma tendsto_modeWaveNumber_tanh_coth_zero {L b : ℝ} (a : ℝ) (hL : L ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun k : ℝ ↦ modeWaveNumber L k *
        (Real.tanh (modeWaveNumber L k * a) + Real.coth (modeWaveNumber L k * b)))
      (𝓝[≠] 0) (𝓝 (1 / b)) := by
  convert (tendsto_modeWaveNumber_mul_tanh_zero L a).add
    (tendsto_modeWaveNumber_mul_coth_zero hL hb) using 1 <;> [funext k; simp]
  ring

private lemma tendsto_modeWaveNumber_div_sinh_zero {L d : ℝ} (hL : L ≠ 0) (hd : d ≠ 0) :
    Tendsto (fun k : ℝ ↦ modeWaveNumber L k / Real.sinh (modeWaveNumber L k * d))
      (𝓝[≠] 0) (𝓝 (1 / d)) := by
  have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.sinh u) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_sinh 0)).congr
      fun u ↦ by simp [slope_def_field, div_eq_inv_mul]
  have hmap : Tendsto (fun k : ℝ ↦ modeWaveNumber L k * d) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hc0 : ContinuousAt (fun k ↦ modeWaveNumber L k * d) 0 :=
        ((continuous_modeWaveNumber L).mul_const d).continuousAt
      have h0 : modeWaveNumber L 0 * d = 0 := by simp
      exact (h0 ▸ hc0.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      rw [Set.mem_compl_singleton_iff] at hk; exact mul_ne_zero (modeWaveNumber_ne_zero hL hk) hd
  refine (by simpa using ((hslope.comp hmap).inv₀ one_ne_zero).div_const d :
      Tendsto (fun k : ℝ ↦ ((modeWaveNumber L k * d)⁻¹ *
        Real.sinh (modeWaveNumber L k * d))⁻¹ / d) (𝓝[≠] 0) (𝓝 (1 / d))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [Set.mem_compl_singleton_iff] at hk
  have hω := modeWaveNumber_ne_zero hL hk
  have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hω hd)
  rw [mul_inv_rev, inv_inv]; field_simp [hω, hd, hsh]

private lemma tendsto_staircaseBlockDiag {N : ℕ} {F : Filter ℝ}
    {d₁ a b d d₄ : ℝ → ℝ} {d₁₀ a₀ b₀ d₀ d₄₀ : ℝ}
    (h1 : Tendsto d₁ F (𝓝 d₁₀)) (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (hd : Tendsto d F (𝓝 d₀)) (h4 : Tendsto d₄ F (𝓝 d₄₀)) :
    Tendsto (fun k ↦ staircaseBlockDiag N (d₁ k) (a k) (b k) (d k) (d₄ k)) F
      (𝓝 (staircaseBlockDiag N d₁₀ a₀ b₀ d₀ d₄₀)) := by
  rw [show (instTopologicalSpaceMatrix :
      TopologicalSpace (Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ)) =
    Pi.topologicalSpace from rfl]
  change Tendsto (fun k i j ↦ staircaseBlockDiag N (d₁ k) (a k) (b k) (d k) (d₄ k) i j) F
    (@nhds (Fin (2 * (N - 1)) → Fin (2 * (N - 1)) → ℝ) Pi.topologicalSpace
      fun i j ↦ staircaseBlockDiag N d₁₀ a₀ b₀ d₀ d₄₀ i j)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  simp only [staircaseBlockDiag_def,
    Matrix.of_apply]; split_ifs <;> first | exact tendsto_const_nhds | assumption

private lemma tendsto_staircaseBlockOff {N : ℕ} {F : Filter ℝ}
    {a b c d₁ d₂ : ℝ → ℝ} {a₀ b₀ c₀ d₁₀ d₂₀ : ℝ}
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀)) (hc : Tendsto c F (𝓝 c₀))
    (hd1 : Tendsto d₁ F (𝓝 d₁₀)) (hd2 : Tendsto d₂ F (𝓝 d₂₀)) :
    Tendsto (fun k ↦ staircaseBlockOff N (a k) (b k) (c k) (d₁ k) (d₂ k)) F
      (𝓝 (staircaseBlockOff N a₀ b₀ c₀ d₁₀ d₂₀)) := by
  rw [show (instTopologicalSpaceMatrix :
      TopologicalSpace (Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ)) =
    Pi.topologicalSpace from rfl]
  change Tendsto (fun k i j ↦ staircaseBlockOff N (a k) (b k) (c k) (d₁ k) (d₂ k) i j) F
    (@nhds (Fin (2 * (N - 1)) → Fin (2 * (N - 1)) → ℝ) Pi.topologicalSpace
      fun i j ↦ staircaseBlockOff N a₀ b₀ c₀ d₁₀ d₂₀ i j)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  simp only [staircaseBlockOff_def,
    Matrix.of_apply]; split_ifs <;> first | exact tendsto_const_nhds | assumption

private lemma tendsto_symmBlock_inv {N : ℕ} {d₁ α β δ d₄ : ℝ → ℝ} {d₁₀ α₀ β₀ δ₀ d₄₀ : ℝ}
    (hd1 : Tendsto d₁ (𝓝[≠] 0) (𝓝 d₁₀)) (hα : Tendsto α (𝓝[≠] 0) (𝓝 α₀))
    (hβ : Tendsto β (𝓝[≠] 0) (𝓝 β₀)) (hδ : Tendsto δ (𝓝[≠] 0) (𝓝 δ₀))
    (hd4 : Tendsto d₄ (𝓝[≠] 0) (𝓝 d₄₀))
    (hd10 : d₁₀ ≠ 0) (hdet0 : α₀ * δ₀ - β₀ ^ 2 ≠ 0) (hd40 : d₄₀ ≠ 0) :
    Tendsto (fun k ↦ staircaseBlockDiag N (d₁ k)⁻¹ (δ k / (α k * δ k - β k ^ 2))
        (β k / (α k * δ k - β k ^ 2)) (α k / (α k * δ k - β k ^ 2)) (d₄ k)⁻¹) (𝓝[≠] 0)
      (𝓝 (staircaseBlockDiag N d₁₀⁻¹ (δ₀ / (α₀ * δ₀ - β₀ ^ 2))
        (β₀ / (α₀ * δ₀ - β₀ ^ 2)) (α₀ / (α₀ * δ₀ - β₀ ^ 2)) d₄₀⁻¹)) :=
  have hdet := (hα.mul hδ).sub (hβ.pow 2)
  tendsto_staircaseBlockDiag (hd1.inv₀ hd10) (hδ.div hdet hdet0) (hβ.div hdet hdet0)
    (hα.div hdet hdet0) (hd4.inv₀ hd40)

private lemma tendsto_finset_sum_real {ι : Type*} {F : Filter ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (b i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) F (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_mul {n : ℕ} {F : Filter ℝ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₀ B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA : Tendsto A F (𝓝 A₀)) (hB : Tendsto B F (𝓝 B₀)) :
    Tendsto (fun k ↦ A k * B k) F (𝓝 (A₀ * B₀)) := by
  rw [show (instTopologicalSpaceMatrix : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)) =
    Pi.topologicalSpace from rfl] at hA hB ⊢
  change Tendsto (fun k i j ↦ A k i j) F (@nhds (Fin n → Fin n → ℝ) Pi.topologicalSpace A₀) at hA
  change Tendsto (fun k i j ↦ B k i j) F (@nhds (Fin n → Fin n → ℝ) Pi.topologicalSpace B₀) at hB
  change Tendsto (fun k i j ↦ (A k * B k) i j) F
    (@nhds (Fin n → Fin n → ℝ) Pi.topologicalSpace fun i j ↦ (A₀ * B₀) i j)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum_real _ fun l _ ↦
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i)) l).mul
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB l)) j)

/-- Continuity of `dirichletM2D` as `k → 0` (`k ≠ 0`), recovering `dirichletM`. -/
theorem tendsto_dirichletM2D_zero {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    Tendsto (dirichletM2D N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (dirichletM N L γ₁ γ₂ p)) := by
  have hγ₁ := hgeom.γ₁_pos.ne'; have hγ₂ := hgeom.γ₂_pos.ne'; have hL := hgeom.L_pos.ne'
  have h21 := hgeom.γ₂_sub_γ₁_pos.ne'; have hL1 := hgeom.L_sub_γ₁_pos.ne'
  have hL2 := hgeom.L_sub_γ₂_pos.ne'
  rw [show dirichletM2D N L γ₁ γ₂ p = _ from funext (dirichletM2D_def N L γ₁ γ₂ p), dirichletM_def]
  exact tendsto_staircaseBlockDiag
    (tendsto_const_nhds.add (by simpa [sub_add_cancel] using
      tendsto_modeWaveNumber_coth_pair_zero hL hγ₂ hL2))
    (tendsto_const_nhds.add (by simpa [add_sub_cancel] using
      tendsto_modeWaveNumber_coth_pair_zero hL hγ₁ h21))
    (tendsto_modeWaveNumber_div_sinh_zero hL h21).neg
    (tendsto_const_nhds.add (by simpa [show L - γ₂ + (γ₂ - γ₁) = L - γ₁ by ring] using
      tendsto_modeWaveNumber_coth_pair_zero hL hL2 h21))
    (tendsto_const_nhds.add (by simpa [sub_add_cancel] using
      tendsto_modeWaveNumber_coth_pair_zero hL hγ₁ hL1))

/-- Continuity of `dirichletN2D` as `k → 0` (`k ≠ 0`), recovering `dirichletN`. -/
theorem tendsto_dirichletN2D_zero {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    Tendsto (dirichletN2D N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (dirichletN N L γ₁ γ₂ p)) := by
  have hγ₁ := hgeom.γ₁_pos.ne'; have hγ₂ := hgeom.γ₂_pos.ne'; have hL := hgeom.L_pos.ne'
  have h21 := hgeom.γ₂_sub_γ₁_pos.ne'; have hL1 := hgeom.L_sub_γ₁_pos.ne'
  have hL2 := hgeom.L_sub_γ₂_pos.ne'
  rw [show dirichletN2D N L γ₁ γ₂ p = _ from funext (dirichletN2D_def N L γ₁ γ₂ p), dirichletN_def]
  exact tendsto_staircaseBlockOff
    (tendsto_const_nhds.sub (by simpa [add_sub_cancel] using
      tendsto_modeWaveNumber_coth_pair_zero hL hγ₁ h21))
    (tendsto_modeWaveNumber_div_sinh_zero hL h21)
    (tendsto_const_nhds.sub (by simpa [show L - γ₂ + (γ₂ - γ₁) = L - γ₁ by ring] using
      tendsto_modeWaveNumber_coth_pair_zero hL hL2 h21))
    (tendsto_const_nhds.sub (by simpa [sub_add_cancel] using
      tendsto_modeWaveNumber_coth_pair_zero hL hγ₁ hL1))
    (tendsto_const_nhds.sub (by simpa [sub_add_cancel] using
      tendsto_modeWaveNumber_coth_pair_zero hL hγ₂ hL2))

/-- Continuity of `dirichletIter2D` as `k → 0` (`k ≠ 0`) for `0 < p`, recovering
`dirichletIter`. -/
theorem tendsto_dirichletIter2D_zero {N : ℕ} {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    Tendsto (dirichletIter2D N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (dirichletIter N L γ₁ γ₂ p)) := by
  have hγ₁ := hgeom.γ₁_pos; have hγ₂ := hgeom.γ₂_pos; have hL := hgeom.L_pos
  have h21 := hgeom.γ₂_sub_γ₁_pos; have hL1 := hgeom.L_sub_γ₁_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hdet0 : (p + γ₂ / (γ₁ * (γ₂ - γ₁))) * (p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))) -
      (1 / (γ₂ - γ₁)) ^ 2 ≠ 0 := by
    rw [show (p + γ₂ / (γ₁ * (γ₂ - γ₁))) * (p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))) -
      (1 / (γ₂ - γ₁)) ^ 2 = (p + 1 / γ₁) * (p + 1 / (L - γ₂)) +
      1 / (γ₂ - γ₁) * (2 * p + 1 / γ₁ + 1 / (L - γ₂)) by field_simp; ring]; positivity
  have hMinv : Tendsto (dirichletM2DInv N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (dirichletMInv N L γ₁ γ₂ p)) := by
    rw [show dirichletM2DInv N L γ₁ γ₂ p = _ from funext (dirichletM2DInv_def N L γ₁ γ₂ p),
      dirichletMInv_def]
    exact tendsto_symmBlock_inv
      (tendsto_const_nhds.add (by simpa [sub_add_cancel] using
        tendsto_modeWaveNumber_coth_pair_zero hL.ne' hγ₂.ne' hL2.ne'))
      (tendsto_const_nhds.add (by simpa [add_sub_cancel] using
        tendsto_modeWaveNumber_coth_pair_zero hL.ne' hγ₁.ne' h21.ne'))
      (tendsto_modeWaveNumber_div_sinh_zero hL.ne' h21.ne')
      (tendsto_const_nhds.add (by simpa [show L - γ₂ + (γ₂ - γ₁) = L - γ₁ by ring] using
        tendsto_modeWaveNumber_coth_pair_zero hL.ne' hL2.ne' h21.ne'))
      (tendsto_const_nhds.add (by simpa [sub_add_cancel] using
        tendsto_modeWaveNumber_coth_pair_zero hL.ne' hγ₁.ne' hL1.ne'))
      (by positivity) hdet0 (by positivity)
  rw [dirichletIter_def, dirichletM_inv_eq hgeom hp]
  refine (tendsto_matrix_mul hMinv (tendsto_dirichletN2D_zero (N := N) hgeom)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [Set.mem_compl_singleton_iff] at hk
  rw [dirichletIter2D_def, dirichletM2D_inv_eq hgeom hp hk]

/-- Continuity of `neumannM2D` as `k → 0` (`k ≠ 0`), recovering `neumannM`. -/
theorem tendsto_neumannM2D_zero {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    Tendsto (neumannM2D N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (neumannM N L γ₁ γ₂ p)) := by
  have hL := hgeom.L_pos.ne'; have hγ₂ := hgeom.γ₂_pos.ne'
  have h21 := hgeom.γ₂_sub_γ₁_pos.ne'; have hL1 := hgeom.L_sub_γ₁_pos.ne'
  rw [show neumannM2D N L γ₁ γ₂ p = _ from funext (neumannM2D_def N L γ₁ γ₂ p), neumannM_def]
  exact tendsto_staircaseBlockDiag
    (tendsto_const_nhds.add (tendsto_modeWaveNumber_coth_tanh_zero (L - γ₂) hL hγ₂))
    (tendsto_const_nhds.add (tendsto_modeWaveNumber_tanh_coth_zero γ₁ hL h21))
    (tendsto_modeWaveNumber_div_sinh_zero hL h21).neg
    (tendsto_const_nhds.add (tendsto_modeWaveNumber_tanh_coth_zero (L - γ₂) hL h21))
    (tendsto_const_nhds.add (tendsto_modeWaveNumber_tanh_coth_zero γ₁ hL hL1))

/-- Continuity of `neumannN2D` as `k → 0` (`k ≠ 0`), recovering `neumannN`. -/
theorem tendsto_neumannN2D_zero {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    Tendsto (neumannN2D N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (neumannN N L γ₁ γ₂ p)) := by
  have hL := hgeom.L_pos.ne'; have hγ₂ := hgeom.γ₂_pos.ne'
  have h21 := hgeom.γ₂_sub_γ₁_pos.ne'; have hL1 := hgeom.L_sub_γ₁_pos.ne'
  rw [show neumannN2D N L γ₁ γ₂ p = _ from funext (neumannN2D_def N L γ₁ γ₂ p), neumannN_def]
  exact tendsto_staircaseBlockOff
    (tendsto_const_nhds.sub (tendsto_modeWaveNumber_tanh_coth_zero γ₁ hL h21))
    (tendsto_modeWaveNumber_div_sinh_zero hL h21)
    (tendsto_const_nhds.sub (tendsto_modeWaveNumber_tanh_coth_zero (L - γ₂) hL h21))
    (tendsto_const_nhds.sub (tendsto_modeWaveNumber_tanh_coth_zero γ₁ hL hL1))
    (tendsto_const_nhds.sub (tendsto_modeWaveNumber_coth_tanh_zero (L - γ₂) hL hγ₂))

/-- Continuity of `neumannIter2D` as `k → 0` (`k ≠ 0`) for `0 < p`, recovering
`neumannIter`. -/
theorem tendsto_neumannIter2D_zero {N : ℕ} {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    Tendsto (neumannIter2D N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (neumannIter N L γ₁ γ₂ p)) := by
  have hL := hgeom.L_pos; have hγ₂ := hgeom.γ₂_pos
  have h21 := hgeom.γ₂_sub_γ₁_pos; have hL1 := hgeom.L_sub_γ₁_pos
  have hdet0 : (p + 1 / (γ₂ - γ₁)) * (p + 1 / (γ₂ - γ₁)) - (1 / (γ₂ - γ₁)) ^ 2 ≠ 0 := by
    rw [show (p + 1 / (γ₂ - γ₁)) * (p + 1 / (γ₂ - γ₁)) - (1 / (γ₂ - γ₁)) ^ 2 =
      p * (p + 2 / (γ₂ - γ₁)) by field_simp; ring]; positivity
  have hMinv : Tendsto (neumannM2DInv N L γ₁ γ₂ p) (𝓝[≠] 0) (𝓝 (neumannMInv N L γ₁ γ₂ p)) := by
    rw [show neumannM2DInv N L γ₁ γ₂ p = _ from funext (neumannM2DInv_def N L γ₁ γ₂ p),
      neumannMInv_def]
    exact tendsto_symmBlock_inv
      (tendsto_const_nhds.add (tendsto_modeWaveNumber_coth_tanh_zero (L - γ₂) hL.ne' hγ₂.ne'))
      (tendsto_const_nhds.add (tendsto_modeWaveNumber_tanh_coth_zero γ₁ hL.ne' h21.ne'))
      (tendsto_modeWaveNumber_div_sinh_zero hL.ne' h21.ne')
      (tendsto_const_nhds.add (tendsto_modeWaveNumber_tanh_coth_zero (L - γ₂) hL.ne' h21.ne'))
      (tendsto_const_nhds.add (tendsto_modeWaveNumber_tanh_coth_zero γ₁ hL.ne' hL1.ne'))
      (by positivity) hdet0 (by positivity)
  rw [neumannIter_def, neumannM_inv_eq hgeom hp]
  refine (tendsto_matrix_mul hMinv (tendsto_neumannN2D_zero (N := N) hgeom)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [Set.mem_compl_singleton_iff] at hk
  rw [neumannIter2D_def, neumannM2D_inv_eq hgeom hp hk]

end

end Papers.arxiv_2211_12098
