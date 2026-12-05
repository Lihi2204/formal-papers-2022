module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12256.Equilibria

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lyapunov Function, Stability Thresholds, and Quadratic Dissipation (Theorem 2)

Formalization of the decentralized stability certificates (Eq. (11)),
LaSalle/Lyapunov candidate (Eq. (14)), exact time derivative identity
(Eq. (15)), and parametric quadratic dissipation bound (Eqs. (17)–(23)) of A. Tayyebi and F.
Dörfler, *Hybrid Angle Control and Almost Global Stability
of Non-synchronous Hybrid AC/DC Power Grids* (`arXiv:2203.12256v1`):

1. **Critical thresholds (`HybridGrid.DMin`, `HybridGrid.gammaMin`)**:
   - $D_{\mathrm{min}, j} = \frac{(L_j \lVert i_j^\star \rVert)^2}{R_j} +
     \frac{(C_j \lVert v_j^\star \rVert)^2}{G_j} +
     \frac{(L_{\mathrm{g}, j} \lVert i_{\mathrm{g}, j}^\star \rVert)^2}{R_{\mathrm{g}, j}}$,
   - Repaired critical angle gain:
     $\gamma_{\mathrm{min}, j} =
     \frac{\eta_j (1 + (\mu_j \lVert i_j^\star \rVert)^2)}{G_{\mathrm{dc}, j}} +
     \frac{\eta_j (\mu_j \lvert v_{\mathrm{dc}, j}^\star \rvert)^2}{R_j} +
     \frac{1}{2 \eta_j (D_j - D_{\mathrm{min}, j})}$,
     and the unscaled printed threshold `gammaMinPaper` (see `README.md#formalization-notes` and
     `Counterexample.lean`
     for the counterexample showing that the unscaled formula permits an unstable desired
     equilibrium).
2. **Error coordinates and LaSalle function (`HybridGrid.lasalleV`,
   `HybridGrid.energyH`, `HybridGrid.anglePotentialS`)**:
   - $P$-energy $\mathcal{H}(\hat{y}) = \frac{1}{2} \hat{y}^\top P \hat{y}$ with
     $P = \mathrm{diag}(L_{\mathrm{dc}}, \tau_{\mathrm{dc}}\kappa_{\mathrm{dc}}^{-1},
     C_{\mathrm{dc}}, L, C, L_{\mathrm{g}}, J, \tau_{\mathrm{g}}\kappa_{\mathrm{g}}^{-1})$,
   - Angular potential $\mathcal{S}(\hat{\delta}) = 2 \sum_j \lambda_j (1 - \cos(\hat{\delta}_j
     / 2))$ with $\lambda_j = 2 / \eta_j$, and $\mathcal{V}(x) = \mathcal{S}(\delta -
     \delta_{\mathrm{r}}) + \mathcal{H}(y - y^\star)$.
3. **Exact Lyapunov derivative and unified quadratic dissipation**:
   - `hasDerivWithinAt_lasalleV_of_hasDerivWithinAt`, `hasDerivAt_lasalleV_of_hasDerivAt`:
     skew-symmetric coupling and $J_2$-gyroscopic cancellations (`\eqref{eq:dV/dt 2}`),
   - `abstractDissipation_le`, `lasalleDerivExpr_le_neg_dissipation`: parametric Schur-complement
     and Young bounds yielding strict quadratic dissipation in $(\sin(\hat{\delta}/2), \hat{y})$
     both for the global LaSalle analysis and for linearization at any equilibrium in
     $\Omega^\star$.
4. **Two-grid example (`HybridGrid.sampleTwoGridBalanced_hasStabilityCond`)**:
   - Explicit rational evaluation of the equilibrium AC vectors for the balanced two-grid
     non-synchronous system (`ω_r = (50, 60)`), verifying `HasStabilityCond`.

## Main declarations

* `HybridGrid.DMin`, `HybridGrid.gammaMinPaper`, `HybridGrid.gammaMin`
* `HybridGrid.HasPaperStabilityCond`, `HybridGrid.HasStabilityCond`
* `HybridGrid.pWeight`, `HybridGrid.energyH`, `HybridGrid.anglePotentialS`, `HybridGrid.lasalleV`
* `HybridGrid.lasalleDerivExpr`, `HybridGrid.hasDerivWithinAt_lasalleV_of_hasDerivWithinAt`,
  `HybridGrid.hasDerivAt_lasalleV_of_hasDerivAt`
* `HybridGrid.abstractDissipation_le`, `HybridGrid.lasalleDerivExpr_le_neg_dissipation`
* `HybridGrid.mem_liftedEquilibriumSet_of_vectorField_eq_zero_of_stabilityCond`,
  `HybridGrid.lasalleV_eq_zero_iff_projectState_eq`
* `HybridGrid.sampleTwoGridBalanced_hasStabilityCond`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`), Section III.B:
  - Theorem 2 (Eqs. (11)–(23)):
    thresholds, LaSalle function `lasalleV`, derivative identity, and quadratic dissipation bound
    `lasalleDerivExpr_le_neg_dissipation`.
-/

@[expose] public section

open Real
open scoped Matrix

namespace Papers.arxiv_2203_12256

open scoped Papers.arxiv_2203_12256

namespace HybridGrid

section Thresholds

variable {n m : ℕ} (p : HybridGrid n m)

/-- Equilibrium filter inductor current `i_j^\star ∈ ℝ^2`. -/
noncomputable def iStar (j : Fin n) : Fin 2 → ℝ := fun a ↦ p.refACVec j (0, a)

/-- Equilibrium filter capacitor voltage `v_j^\star ∈ ℝ^2`. -/
noncomputable def vStar (j : Fin n) : Fin 2 → ℝ := fun a ↦ p.refACVec j (1, a)

/-- Equilibrium grid line current `i_{g,j}^\star ∈ ℝ^2`. -/
noncomputable def iGridStar (j : Fin n) : Fin 2 → ℝ := fun a ↦ p.refACVec j (2, a)

@[simp] lemma iStar_apply (j : Fin n) (a : Fin 2) : p.iStar j a = p.refACVec j (0, a) := rfl
@[simp] lemma vStar_apply (j : Fin n) (a : Fin 2) : p.vStar j a = p.refACVec j (1, a) := rfl
@[simp] lemma iGridStar_apply (j : Fin n) (a : Fin 2) :
    p.iGridStar j a = p.refACVec j (2, a) := rfl

/-- Critical COI damping threshold `D_{min, j}` from Eq. (11):
`L_j^2 ‖i_j^\star‖^2 / R_j + C_j^2 ‖v_j^\star‖^2 / G_j +
L_{g,j}^2 ‖i_{g,j}^\star‖^2 / R_{g,j}`. -/
@[irreducible] noncomputable def DMin (j : Fin n) : ℝ :=
  (p.L j ^ 2 * vec2SqNorm (p.iStar j)) / p.R j +
    (p.C j ^ 2 * vec2SqNorm (p.vStar j)) / p.G j +
    (p.Lg j ^ 2 * vec2SqNorm (p.iGridStar j)) / p.Rg j

lemma DMin_def (j : Fin n) :
    p.DMin j = (p.L j ^ 2 * vec2SqNorm (p.iStar j)) / p.R j +
      (p.C j ^ 2 * vec2SqNorm (p.vStar j)) / p.G j +
      (p.Lg j ^ 2 * vec2SqNorm (p.iGridStar j)) / p.Rg j := by
  unfold DMin
  rfl

lemma DMin_nonneg (j : Fin n) : 0 ≤ p.DMin j := by
  rw [DMin_def]
  have h1 : 0 ≤ p.L j ^ 2 * vec2SqNorm (p.iStar j) / p.R j :=
    div_nonneg (mul_nonneg (sq_nonneg _) (vec2SqNorm_nonneg _)) (p.hR j).le
  have h2 : 0 ≤ p.C j ^ 2 * vec2SqNorm (p.vStar j) / p.G j :=
    div_nonneg (mul_nonneg (sq_nonneg _) (vec2SqNorm_nonneg _)) (p.hG j).le
  have h3 : 0 ≤ p.Lg j ^ 2 * vec2SqNorm (p.iGridStar j) / p.Rg j :=
    div_nonneg (mul_nonneg (sq_nonneg _) (vec2SqNorm_nonneg _)) (p.hRg j).le
  linarith

/-- Unscaled critical angle gain printed in Eq. (11) (omitting
`1 / η_j` in the third term). -/
@[irreducible] noncomputable def gammaMinPaper (j : Fin n) : ℝ :=
  p.eta j * (1 + p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
    p.eta j * (p.mu j * p.vDcR j) ^ 2 / p.R j +
    1 / (2 * (p.D j - p.DMin j))

/-- Repaired critical ILC angle damping threshold `γ_{min, j}` matching the Schur complement
of Eq. (23):
`η_j (1 + μ_j^2 ‖i_j^\star‖^2) / G_{dc, j} + η_j (μ_j v_{dc, r, j})^2 / R_j +
1 / (2 η_j (D_j - D_{min, j}))`. -/
@[irreducible] noncomputable def gammaMin (j : Fin n) : ℝ :=
  p.eta j * (1 + p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
    p.eta j * (p.mu j * p.vDcR j) ^ 2 / p.R j +
    1 / (2 * p.eta j * (p.D j - p.DMin j))

lemma gammaMin_def (j : Fin n) :
    p.gammaMin j =
      p.eta j * (1 + p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
        p.eta j * (p.mu j * p.vDcR j) ^ 2 / p.R j +
        1 / (2 * p.eta j * (p.D j - p.DMin j)) := by
  unfold gammaMin
  rfl

lemma gammaMinPaper_def (j : Fin n) :
    p.gammaMinPaper j =
      p.eta j * (1 + p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
        p.eta j * (p.mu j * p.vDcR j) ^ 2 / p.R j +
        1 / (2 * (p.D j - p.DMin j)) := by
  unfold gammaMinPaper
  rfl

/-- Printed decentralized stability condition Eq. (11) using
`gammaMinPaper`. -/
def HasPaperStabilityCond : Prop :=
  ∀ j : Fin n, p.DMin j < p.D j ∧ p.gammaMinPaper j < p.gamma j

lemma hasPaperStabilityCond_def :
    p.HasPaperStabilityCond =
      (∀ j : Fin n, p.DMin j < p.D j ∧ p.gammaMinPaper j < p.gamma j) := rfl

/-- Repaired decentralized stability condition Eq. (11) using the
exact Schur-complement threshold `gammaMin`. -/
def HasStabilityCond : Prop :=
  ∀ j : Fin n, p.DMin j < p.D j ∧ p.gammaMin j < p.gamma j

lemma hasStabilityCond_def :
    p.HasStabilityCond = (∀ j : Fin n, p.DMin j < p.D j ∧ p.gammaMin j < p.gamma j) := rfl

@[simp, grind =] lemma hasStabilityCond_iff :
    p.HasStabilityCond ↔ ∀ j : Fin n, p.DMin j < p.D j ∧ p.gammaMin j < p.gamma j := Iff.rfl

@[simp, grind =] lemma hasPaperStabilityCond_iff :
    p.HasPaperStabilityCond ↔
      ∀ j : Fin n, p.DMin j < p.D j ∧ p.gammaMinPaper j < p.gamma j := Iff.rfl

lemma gammaMin_pos (j : Fin n) (hD : p.DMin j < p.D j) : 0 < p.gammaMin j := by
  rw [gammaMin_def]
  have h1 : 0 ≤ p.eta j * (1 + p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j :=
    div_nonneg (mul_nonneg (p.heta j).le
      (by nlinarith [vec2SqNorm_nonneg (p.iStar j), sq_nonneg (p.mu j)])) (p.hGdc j).le
  have h2 : 0 ≤ p.eta j * (p.mu j * p.vDcR j) ^ 2 / p.R j :=
    div_nonneg (mul_nonneg (p.heta j).le (sq_nonneg _)) (p.hR j).le
  have h3 : 0 < 1 / (2 * p.eta j * (p.D j - p.DMin j)) :=
    div_pos one_pos (mul_pos (mul_pos two_pos (p.heta j)) (sub_pos.mpr hD))
  linarith

@[simp] lemma withBalancedReferences_DMin (j : Fin n) :
    p.withBalancedReferences.DMin j = p.DMin j := by
  simp [DMin_def, iStar_apply, vStar_apply, iGridStar_apply]

@[simp] lemma withBalancedReferences_gammaMin (j : Fin n) :
    p.withBalancedReferences.gammaMin j = p.gammaMin j := by
  simp [gammaMin_def, iStar_apply]

@[simp] lemma withBalancedReferences_gammaMinPaper (j : Fin n) :
    p.withBalancedReferences.gammaMinPaper j = p.gammaMinPaper j := by
  simp [gammaMinPaper_def, iStar_apply]

end Thresholds

section LaSalleFunction

variable {n m : ℕ} (p : HybridGrid n m)

/-- Diagonal weight function for `P = diag(L_{dc}, τ_{dc} κ_{dc}^{-1}, C_{dc}, L, C, L_g, J,
τ_g κ_g^{-1})` over `NonAngleIdx n m`. -/
noncomputable def pWeight (idx : NonAngleIdx n m) : ℝ :=
  match idx with
  | .iDcN k => p.Ldc k
  | .iDcG j => p.tauDc j / p.kappaDc j
  | .vDc j => p.Cdc j
  | .iFilt j _ => p.L j
  | .vFilt j _ => p.C j
  | .iGrid j _ => p.Lg j
  | .omegaG j => p.J j
  | .Tm j => p.tauG j / p.kappaG j

lemma pWeight_def (idx : NonAngleIdx n m) :
    p.pWeight idx = match idx with
      | .iDcN k => p.Ldc k
      | .iDcG j => p.tauDc j / p.kappaDc j
      | .vDc j => p.Cdc j
      | .iFilt j _ => p.L j
      | .vFilt j _ => p.C j
      | .iGrid j _ => p.Lg j
      | .omegaG j => p.J j
      | .Tm j => p.tauG j / p.kappaG j := rfl

@[simp] lemma pWeight_iDcN (k : Fin m) : p.pWeight (.iDcN k) = p.Ldc k := rfl
@[simp] lemma pWeight_iDcG (j : Fin n) : p.pWeight (.iDcG j) = p.tauDc j / p.kappaDc j := rfl
@[simp] lemma pWeight_vDc (j : Fin n) : p.pWeight (.vDc j) = p.Cdc j := rfl
@[simp] lemma pWeight_iFilt (j : Fin n) (a : Fin 2) : p.pWeight (.iFilt j a) = p.L j := rfl
@[simp] lemma pWeight_vFilt (j : Fin n) (a : Fin 2) : p.pWeight (.vFilt j a) = p.C j := rfl
@[simp] lemma pWeight_iGrid (j : Fin n) (a : Fin 2) : p.pWeight (.iGrid j a) = p.Lg j := rfl
@[simp] lemma pWeight_omegaG (j : Fin n) : p.pWeight (.omegaG j) = p.J j := rfl
@[simp] lemma pWeight_Tm (j : Fin n) : p.pWeight (.Tm j) = p.tauG j / p.kappaG j := rfl

lemma pWeight_pos (idx : NonAngleIdx n m) : 0 < p.pWeight idx := by
  cases idx with
  | iDcN k => exact p.hLdc k
  | iDcG j => exact div_pos (p.htauDc j) (p.hkappaDc j)
  | vDc j => exact p.hCdc j
  | iFilt j _ => exact p.hL j
  | vFilt j _ => exact p.hC j
  | iGrid j _ => exact p.hLg j
  | omegaG j => exact p.hJ j
  | Tm j => exact div_pos (p.htauG j) (p.hkappaG j)

/-- Quadratic kinetic/electromagnetic energy `ℋ(ŷ) = (1/2) ŷ^⊤ P ŷ` from
Eq. (14). -/
noncomputable def energyH (y : NonAngleState n m) : ℝ :=
  (1 / 2 : ℝ) * ∑ idx : NonAngleIdx n m, p.pWeight idx * (y idx) ^ 2

lemma energyH_def (y : NonAngleState n m) :
    p.energyH y = (1 / 2 : ℝ) * ∑ idx : NonAngleIdx n m, p.pWeight idx * (y idx) ^ 2 := rfl

lemma energyH_nonneg (y : NonAngleState n m) : 0 ≤ p.energyH y := by
  rw [energyH_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun idx _ ↦ ?_)
  exact mul_nonneg (p.pWeight_pos idx).le (sq_nonneg _)

/-- Lower bound `c * ‖y‖^2 ≤ ℋ(y)` for a positive constant `c > 0`, establishing radial
unboundedness of `ℋ`. -/
theorem exists_pos_mul_norm_sq_le_energyH :
    ∃ c > (0 : ℝ), ∀ y : NonAngleState n m, c * ‖y‖ ^ 2 ≤ p.energyH y := by
  by_cases hne : Nonempty (NonAngleIdx n m)
  · obtain ⟨idx₀, -, hmin⟩ :=
      (Finset.univ : Finset (NonAngleIdx n m)).exists_min_image p.pWeight Finset.univ_nonempty
    refine ⟨p.pWeight idx₀ / 2, half_pos (p.pWeight_pos idx₀), fun y ↦ ?_⟩
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, energyH_def]
    calc (p.pWeight idx₀ / 2) * ∑ idx : NonAngleIdx n m, (y idx) ^ 2
        = (1 / 2 : ℝ) * ∑ idx : NonAngleIdx n m, p.pWeight idx₀ * (y idx) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            ring
      _ ≤ (1 / 2 : ℝ) * ∑ idx : NonAngleIdx n m, p.pWeight idx * (y idx) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ ↦ ?_) (by norm_num)
            have hw := hmin idx (Finset.mem_univ idx)
            nlinarith [sq_nonneg (y idx)]
  · refine ⟨1, one_pos, fun y ↦ ?_⟩
    have hempty : IsEmpty (NonAngleIdx n m) := not_nonempty_iff.mp hne
    rw [PiLp.norm_sq_eq_of_L2]
    simp [energyH_def, Finset.univ_eq_empty]

/-- Upper bound `energyH y ≤ C * ‖y‖^2`. -/
theorem exists_energyH_le_mul_norm_sq :
    ∃ C > (0 : ℝ), ∀ y : NonAngleState n m, p.energyH y ≤ C * ‖y‖ ^ 2 := by
  by_cases hne : Nonempty (NonAngleIdx n m)
  · obtain ⟨idx₀, -, hmax⟩ :=
      (Finset.univ : Finset (NonAngleIdx n m)).exists_max_image p.pWeight Finset.univ_nonempty
    refine ⟨p.pWeight idx₀ / 2, half_pos (p.pWeight_pos idx₀), fun y ↦ ?_⟩
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, energyH_def]
    calc (1 / 2 : ℝ) * ∑ idx : NonAngleIdx n m, p.pWeight idx * (y idx) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ idx : NonAngleIdx n m, p.pWeight idx₀ * (y idx) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ ↦ ?_) (by norm_num)
          have hw := hmax idx (Finset.mem_univ idx)
          nlinarith [sq_nonneg (y idx)]
      _ = (p.pWeight idx₀ / 2) * ∑ idx : NonAngleIdx n m, (y idx) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          ring
  · refine ⟨1, one_pos, fun y ↦ ?_⟩
    have hempty : IsEmpty (NonAngleIdx n m) := not_nonempty_iff.mp hne
    rw [PiLp.norm_sq_eq_of_L2]
    simp [energyH_def, Finset.univ_eq_empty]

/-- Angular potential `𝒮(δ̂) = 2 ∑_{j} (2 / η_j) (1 - cos(δ̂_j / 2))` from
Eq. (14) with `λ_j = 2 / η_j`. -/
noncomputable def anglePotentialS (δHat : Fin n → ℝ) : ℝ :=
  2 * ∑ j : Fin n, (2 / p.eta j) * (1 - Real.cos (δHat j / 2))

lemma anglePotentialS_def (δHat : Fin n → ℝ) :
    p.anglePotentialS δHat = 2 * ∑ j : Fin n, (2 / p.eta j) * (1 - Real.cos (δHat j / 2)) := rfl

lemma anglePotentialS_nonneg (δHat : Fin n → ℝ) : 0 ≤ p.anglePotentialS δHat := by
  rw [anglePotentialS_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (div_nonneg (by norm_num) (p.heta j).le)
    (sub_nonneg.mpr (Real.cos_le_one _))

/-- Full LaSalle / Lyapunov function `𝒱(x) = 𝒮(δ - δ_r) + ℋ(y - y^\star)` from
Eq. (14) evaluated in lifted state coordinates `x ∈ FullState n m`. -/
noncomputable def lasalleV (x : FullState n m) : ℝ :=
  p.anglePotentialS (fun j ↦ deltaOf x j - p.deltaR j) +
    p.energyH (nonAnglePart x - p.refNonAngleEq)

lemma lasalleV_def (x : FullState n m) :
    p.lasalleV x =
      p.anglePotentialS (fun j ↦ deltaOf x j - p.deltaR j) +
        p.energyH (nonAnglePart x - p.refNonAngleEq) := rfl

lemma lasalleV_nonneg (x : FullState n m) : 0 ≤ p.lasalleV x :=
  add_nonneg (p.anglePotentialS_nonneg _) (p.energyH_nonneg _)

@[simp] lemma lasalleV_shiftAngle (k : Fin n → ℤ) (x : FullState n m) :
    p.lasalleV (shiftAngle k x) = p.lasalleV x := by
  simp only [lasalleV_def, anglePotentialS_def, deltaOf_shiftAngle, nonAnglePart_shiftAngle]
  congr 1
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  have harg : (deltaOf x j + (k j : ℝ) * (4 * Real.pi) - p.deltaR j) / 2 =
      (deltaOf x j - p.deltaR j) / 2 + (k j : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x : X ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact h1.add h2

/-- `lasalleV` is continuous on `FullState n m`. -/
theorem continuous_lasalleV : Continuous p.lasalleV := by
  have hx : ∀ i : FullIdx n m, Continuous (fun x : FullState n m ↦ x i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullIdx n m ↦ ℝ) i).comp
      ((WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).toContinuousLinearEquiv :
        FullState n m →L[ℝ] (FullIdx n m → ℝ))).continuous
  have hS : Continuous (fun x : FullState n m ↦
      p.anglePotentialS (fun j ↦ deltaOf x j - p.deltaR j)) := by
    simp_rw [anglePotentialS_def, deltaOf_eq]
    refine continuous_const.mul (continuous_finset_sum_real Finset.univ fun j _ ↦ ?_)
    exact continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (((hx (Sum.inl j)).sub continuous_const).div_const 2)))
  have hH : Continuous (fun x : FullState n m ↦
      p.energyH (nonAnglePart x - p.refNonAngleEq)) := by
    simp_rw [energyH_def, PiLp.sub_apply, nonAnglePart_apply]
    refine continuous_const.mul (continuous_finset_sum_real Finset.univ fun idx _ ↦ ?_)
    exact continuous_const.mul (((hx (Sum.inr idx)).sub continuous_const).pow 2)
  rw [show p.lasalleV = fun x ↦
    p.anglePotentialS (fun j ↦ deltaOf x j - p.deltaR j) +
      p.energyH (nonAnglePart x - p.refNonAngleEq) from funext p.lasalleV_def]
  exact hS.add hH

end LaSalleFunction

section ErrorDissipation

variable {n m : ℕ} (p : HybridGrid n m)

/-- Parametric quadratic dissipation expression unifying the nonlinear LaSalle derivative
Eq. (15) and the Jacobian Lyapunov form at any equilibrium in `Ω^\star`. -/
noncomputable def quadDissipationExpr (s : Fin n → ℝ) (eMod : Fin n → Fin 2 → ℝ)
    (y : NonAngleState n m) : ℝ :=
  (∑ j : Fin n, s j * (2 * vDcOf y j - (2 / p.eta j) * p.gamma j * s j -
    (2 / p.eta j) * omegaGOf y j)) -
    (∑ k : Fin m, p.Rdc k * (iDcNOf y k) ^ 2) -
    (∑ j : Fin n, (iDcGOf y j) ^ 2 / p.kappaDc j) -
    (∑ j : Fin n, p.Gdc j * (vDcOf y j) ^ 2) -
    (∑ j : Fin n, p.R j * vec2SqNorm (iFiltOf y j)) -
    (∑ j : Fin n, p.G j * vec2SqNorm (vFiltOf y j)) -
    (∑ j : Fin n, p.Rg j * vec2SqNorm (iGridOf y j)) -
    (∑ j : Fin n, p.D j * (omegaGOf y j) ^ 2) -
    (∑ j : Fin n, (TmOf y j) ^ 2 / p.kappaG j) -
    (∑ j : Fin n, vDcOf y j * (eMod j ⬝ᵥ p.iStar j)) +
    (∑ j : Fin n, (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j) +
    (∑ j : Fin n, p.L j * omegaGOf y j * (iFiltOf y j ⬝ᵥ (J2 *ᵥ p.iStar j))) +
    (∑ j : Fin n, p.C j * omegaGOf y j * (vFiltOf y j ⬝ᵥ (J2 *ᵥ p.vStar j))) +
    (∑ j : Fin n, p.Lg j * omegaGOf y j * (iGridOf y j ⬝ᵥ (J2 *ᵥ p.iGridStar j)))

lemma quadDissipationExpr_def (s : Fin n → ℝ) (eMod : Fin n → Fin 2 → ℝ)
    (y : NonAngleState n m) :
    p.quadDissipationExpr s eMod y =
      (∑ j : Fin n, s j * (2 * vDcOf y j - (2 / p.eta j) * p.gamma j * s j -
        (2 / p.eta j) * omegaGOf y j)) -
        (∑ k : Fin m, p.Rdc k * (iDcNOf y k) ^ 2) -
        (∑ j : Fin n, (iDcGOf y j) ^ 2 / p.kappaDc j) -
        (∑ j : Fin n, p.Gdc j * (vDcOf y j) ^ 2) -
        (∑ j : Fin n, p.R j * vec2SqNorm (iFiltOf y j)) -
        (∑ j : Fin n, p.G j * vec2SqNorm (vFiltOf y j)) -
        (∑ j : Fin n, p.Rg j * vec2SqNorm (iGridOf y j)) -
        (∑ j : Fin n, p.D j * (omegaGOf y j) ^ 2) -
        (∑ j : Fin n, (TmOf y j) ^ 2 / p.kappaG j) -
        (∑ j : Fin n, vDcOf y j * (eMod j ⬝ᵥ p.iStar j)) +
        (∑ j : Fin n, (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j) +
        (∑ j : Fin n, p.L j * omegaGOf y j * (iFiltOf y j ⬝ᵥ (J2 *ᵥ p.iStar j))) +
        (∑ j : Fin n, p.C j * omegaGOf y j * (vFiltOf y j ⬝ᵥ (J2 *ᵥ p.vStar j))) +
        (∑ j : Fin n, p.Lg j * omegaGOf y j * (iGridOf y j ⬝ᵥ (J2 *ᵥ p.iGridStar j))) := rfl

/-- Exact Lyapunov dissipation expression `𝒱̇_exact(x)` (the directional derivative
`D𝒱(x)(K^{-1} f(x))` from Eq. (15) after skew-symmetric and `J_2` cancellations)
at any `x ∈ FullState n m`. -/
noncomputable def lasalleDerivExpr (x : FullState n m) : ℝ :=
  p.quadDissipationExpr
    (fun j ↦ Real.sin ((deltaOf x j - p.deltaR j) / 2))
    (fun j a ↦ modVec p j (deltaOf x j) a - modVec p j (p.deltaR j) a)
    (nonAnglePart x - p.refNonAngleEq)

lemma lasalleDerivExpr_def (x : FullState n m) :
    p.lasalleDerivExpr x =
      p.quadDissipationExpr
        (fun j ↦ Real.sin ((deltaOf x j - p.deltaR j) / 2))
        (fun j a ↦ modVec p j (deltaOf x j) a - modVec p j (p.deltaR j) a)
        (nonAnglePart x - p.refNonAngleEq) := rfl

/-- Under `p.IsRegulated`, along any curve `γ : ℝ → FullState n m` solving
`HasDerivWithinAt γ (K⁻¹ f(γ t)) s t`, `s ↦ 𝒱(γ s)` has exact derivative
`lasalleDerivExpr p (γ t)` within `s` at `t`. -/
theorem hasDerivWithinAt_lasalleV_of_hasDerivWithinAt (hreg : p.IsRegulated)
    {γ : ℝ → FullState n m} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (p.vectorField (γ t)) s t) :
    HasDerivWithinAt (fun r ↦ p.lasalleV (γ r)) (p.lasalleDerivExpr (γ t)) s t := by
  have hcoord : ∀ idx : FullIdx n m,
      HasDerivWithinAt (fun r ↦ γ r idx) ((p.vectorField (γ t)) idx) s t := fun idx ↦ by
    let projCLM : FullState n m →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullIdx n m ↦ ℝ) idx).comp
        ((WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).toContinuousLinearEquiv :
          FullState n m →L[ℝ] (FullIdx n m → ℝ))
    exact projCLM.hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hS : HasDerivWithinAt
      (fun r ↦ p.anglePotentialS (fun j ↦ deltaOf (γ r) j - p.deltaR j))
      (∑ j : Fin n, (2 / p.eta j) * Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2) *
        (p.vectorField (γ t) (Sum.inl j))) s t := by
    simp_rw [anglePotentialS_def]
    have hsum : HasDerivWithinAt (fun r ↦ ∑ j : Fin n, (2 / p.eta j) *
        (1 - Real.cos ((deltaOf (γ r) j - p.deltaR j) / 2)))
        (∑ j : Fin n, (1 / p.eta j) * Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2) *
          (p.vectorField (γ t) (Sum.inl j))) s t := by
      refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      have harg : HasDerivWithinAt (fun r ↦ (deltaOf (γ r) j - p.deltaR j) / 2)
          ((p.vectorField (γ t) (Sum.inl j)) / 2) s t :=
        ((hcoord (Sum.inl j)).sub_const (p.deltaR j)).div_const 2
      have hcos : HasDerivWithinAt (fun r ↦ Real.cos ((deltaOf (γ r) j - p.deltaR j) / 2))
          (-Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2) *
            ((p.vectorField (γ t) (Sum.inl j)) / 2)) s t :=
        harg.cos
      have hterm : HasDerivWithinAt (fun r ↦ (2 / p.eta j) *
          (1 - Real.cos ((deltaOf (γ r) j - p.deltaR j) / 2)))
          ((2 / p.eta j) * (0 - (-Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2) *
            ((p.vectorField (γ t) (Sum.inl j)) / 2)))) s t :=
        ((hasDerivWithinAt_const t s (1 : ℝ)).fun_sub hcos).const_mul (2 / p.eta j)
      refine hterm.congr_deriv ?_
      ring
    exact (hsum.const_mul 2).congr_deriv (by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
  have hH : HasDerivWithinAt (fun r ↦ p.energyH (nonAnglePart (γ r) - p.refNonAngleEq))
      (∑ idx : NonAngleIdx n m, p.pWeight idx *
        (nonAnglePart (γ t) idx - p.refNonAngleEq idx) *
        (p.vectorField (γ t) (Sum.inr idx))) s t := by
    simp_rw [energyH_def, PiLp.sub_apply]
    have hsum : HasDerivWithinAt (fun r ↦ ∑ idx : NonAngleIdx n m,
        p.pWeight idx * (nonAnglePart (γ r) idx - p.refNonAngleEq idx) ^ 2)
        (∑ idx : NonAngleIdx n m, 2 * p.pWeight idx *
          (nonAnglePart (γ t) idx - p.refNonAngleEq idx) *
          (p.vectorField (γ t) (Sum.inr idx))) s t := by
      refine HasDerivWithinAt.fun_sum fun idx _ ↦ ?_
      have hdiff : HasDerivWithinAt (fun r ↦ nonAnglePart (γ r) idx - p.refNonAngleEq idx)
          (p.vectorField (γ t) (Sum.inr idx)) s t :=
        (hcoord (Sum.inr idx)).sub_const _
      have hsq : HasDerivWithinAt (fun r ↦ (nonAnglePart (γ r) idx - p.refNonAngleEq idx) ^ 2)
          (2 * (nonAnglePart (γ t) idx - p.refNonAngleEq idx) *
            (p.vectorField (γ t) (Sum.inr idx))) s t :=
        ((hdiff.mul hdiff).congr_deriv (by ring)).congr (fun r _ ↦ sq _) (sq _)
      exact (hsq.const_mul (p.pWeight idx)).congr_deriv (by ring)
    exact (hsum.const_mul (1 / 2 : ℝ)).congr_deriv (by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      ring)
  refine (hS.add hH).congr_deriv ?_
  have hfeq0 : p.f p.liftedDesiredEquilibrium = 0 :=
    (p.vectorField_eq_zero_iff _).mp
      (p.isEquilibrium_of_mem_liftedEquilibriumSet hreg
        p.liftedDesiredEquilibrium_mem_liftedEquilibriumSet)
  have hf_star : ∀ idx : FullIdx n m, p.f p.liftedDesiredEquilibrium idx = 0 := fun idx ↦ by
    rw [hfeq0]; rfl
  let g : NonAngleIdx n m → ℝ := fun idx ↦ p.pWeight idx *
    (nonAnglePart (γ t) idx - p.refNonAngleEq idx) * (p.vectorField (γ t) (Sum.inr idx))
  change (∑ j : Fin n, (2 / p.eta j) * Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2) *
      (p.vectorField (γ t) (Sum.inl j))) + (∑ idx : NonAngleIdx n m, g idx) =
    p.lasalleDerivExpr (γ t)
  rw [sum_nonAngleIdx_eq g]
  set x := γ t
  set δHat : Fin n → ℝ := fun j ↦ deltaOf x j - p.deltaR j
  set yHat := nonAnglePart x - p.refNonAngleEq
  have hvdc_eq : ∀ j, vDcOf (nonAnglePart x) j = vDcOf yHat j + p.vDcR j := fun j ↦ by
    have hsub : vDcOf yHat j = vDcOf (nonAnglePart x) j - vDcOf p.refNonAngleEq j := rfl
    rw [hsub, vDcOf_refNonAngleEq]; ring
  have hidcg_eq : ∀ j, iDcGOf (nonAnglePart x) j = iDcGOf yHat j + p.iDcR j := fun j ↦ by
    have hsub : iDcGOf yHat j = iDcGOf (nonAnglePart x) j - iDcGOf p.refNonAngleEq j := rfl
    rw [hsub, iDcGOf_refNonAngleEq]; ring
  have hidcn_eq : ∀ k, iDcNOf (nonAnglePart x) k =
      iDcNOf yHat k - (p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k := fun k ↦ by
    have hsub : iDcNOf yHat k = iDcNOf (nonAnglePart x) k - iDcNOf p.refNonAngleEq k := rfl
    rw [hsub, iDcNOf_refNonAngleEq]; ring
  have hifilt_eq : ∀ j a, iFiltOf (nonAnglePart x) j a = iFiltOf yHat j a + p.iStar j a :=
    fun j a ↦ by
      have hsub : iFiltOf yHat j a = iFiltOf (nonAnglePart x) j a - iFiltOf p.refNonAngleEq j a :=
        rfl
      rw [hsub, iFiltOf_refNonAngleEq, iStar_apply]; ring
  have hvfilt_eq : ∀ j a, vFiltOf (nonAnglePart x) j a = vFiltOf yHat j a + p.vStar j a :=
    fun j a ↦ by
      have hsub : vFiltOf yHat j a = vFiltOf (nonAnglePart x) j a - vFiltOf p.refNonAngleEq j a :=
        rfl
      rw [hsub, vFiltOf_refNonAngleEq, vStar_apply]; ring
  have higrid_eq : ∀ j a, iGridOf (nonAnglePart x) j a = iGridOf yHat j a + p.iGridStar j a :=
    fun j a ↦ by
      have hsub : iGridOf yHat j a = iGridOf (nonAnglePart x) j a - iGridOf p.refNonAngleEq j a :=
        rfl
      rw [hsub, iGridOf_refNonAngleEq, iGridStar_apply]; ring
  have homega_eq : ∀ j, omegaGOf (nonAnglePart x) j = omegaGOf yHat j + p.omegaR j := fun j ↦ by
    have hsub : omegaGOf yHat j = omegaGOf (nonAnglePart x) j - omegaGOf p.refNonAngleEq j := rfl
    rw [hsub, omegaGOf_refNonAngleEq]; ring
  have hTm_eq : ∀ j, TmOf (nonAnglePart x) j = TmOf yHat j + p.Tr j := fun j ↦ by
    have hsub : TmOf yHat j = TmOf (nonAnglePart x) j - TmOf p.refNonAngleEq j := rfl
    rw [hsub, TmOf_refNonAngleEq]; ring
  have hB_cancel :
      (-(∑ k : Fin m, iDcNOf yHat k * (p.Bᵀ *ᵥ vDcOf yHat) k)) +
        ∑ j : Fin n, vDcOf yHat j * (p.B *ᵥ iDcNOf yHat) j = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have heq : (∑ j : Fin n, ∑ k : Fin m, iDcNOf yHat k * (p.B j k * vDcOf yHat j)) =
        ∑ j : Fin n, ∑ k : Fin m, vDcOf yHat j * (p.B j k * iDcNOf yHat k) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    linarith
  have h_delta : (∑ j : Fin n, (2 / p.eta j) * Real.sin (δHat j / 2) *
      (p.vectorField x (Sum.inl j))) =
      ∑ j : Fin n, Real.sin (δHat j / 2) *
        (2 * vDcOf yHat j - (2 / p.eta j) * p.gamma j * Real.sin (δHat j / 2) -
          (2 / p.eta j) * omegaGOf yHat j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [p.vectorField_apply_inl x j, p.f_apply_inl x j, hvdc_eq j, homega_eq j]
    have hη := (p.heta j).ne'
    field_simp
    ring
  have h_iDcN : (∑ k : Fin m, g (.iDcN k)) =
      -(∑ k : Fin m, iDcNOf yHat k * (p.Bᵀ *ᵥ vDcOf yHat) k) -
        ∑ k : Fin m, p.Rdc k * (iDcNOf yHat k) ^ 2 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hB : (p.Bᵀ *ᵥ vDcOf (nonAnglePart x)) k =
        (p.Bᵀ *ᵥ vDcOf yHat) k + (p.Bᵀ *ᵥ p.vDcR) k := by
      simp only [Matrix.mulVec, dotProduct, hvdc_eq, mul_add, Finset.sum_add_distrib]
    have hg : g (.iDcN k) = p.Ldc k * iDcNOf yHat k *
        ((p.Ldc k)⁻¹ * (-((p.Bᵀ *ᵥ vDcOf (nonAnglePart x)) k) -
          p.Rdc k * iDcNOf (nonAnglePart x) k)) := by
      simp only [g, pWeight_iDcN, vectorField_apply_iDcN, f_apply_iDcN]
      rfl
    rw [hg, hB, hidcn_eq k]
    have hL := (p.hLdc k).ne'
    have hR := (p.hRdc k).ne'
    field_simp
    ring
  have h_iDcG : (∑ j : Fin n, g (.iDcG j)) =
      -(∑ j : Fin n, iDcGOf yHat j * vDcOf yHat j) -
        ∑ j : Fin n, (iDcGOf yHat j) ^ 2 / p.kappaDc j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hg : g (.iDcG j) = (p.tauDc j / p.kappaDc j) * iDcGOf yHat j *
        ((p.tauDc j)⁻¹ * (p.iDcR j - p.kappaDc j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
          iDcGOf (nonAnglePart x) j)) := by
      simp only [g, pWeight_iDcG, vectorField_apply_iDcG, f_apply_iDcG]
      rfl
    rw [hg, hvdc_eq j, hidcg_eq j]
    have ht := (p.htauDc j).ne'
    have hk := (p.hkappaDc j).ne'
    field_simp
    ring
  have h_vDc : (∑ j : Fin n, g (.vDc j)) =
      (∑ j : Fin n, vDcOf yHat j * iDcGOf yHat j) +
        (∑ j : Fin n, vDcOf yHat j * (p.B *ᵥ iDcNOf yHat) j) -
        (∑ j : Fin n, p.Gdc j * (vDcOf yHat j) ^ 2) -
        (∑ j : Fin n, vDcOf yHat j *
          ((fun a ↦ modVec p j (deltaOf x j) a - modVec p j (p.deltaR j) a) ⬝ᵥ p.iStar j)) -
        ∑ j : Fin n, vDcOf yHat j * (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf yHat j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstar := hf_star (Sum.inr (.vDc j))
    rw [p.f_apply_vDc, nonAnglePart_liftedDesiredEquilibrium, iDcGOf_refNonAngleEq,
      vDcOf_refNonAngleEq, deltaOf_liftedDesiredEquilibrium] at hstar
    have hstar' : p.iDcR j + (p.B *ᵥ fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k)) j -
        p.Gdc j * p.vDcR j - (modVec p j (p.deltaR j) ⬝ᵥ p.iStar j) = 0 := by
      rw [funext p.iDcNOf_refNonAngleEq,
        show iFiltOf p.refNonAngleEq j = p.iStar j from rfl] at hstar
      exact hstar
    have hB : (p.B *ᵥ iDcNOf (nonAnglePart x)) j =
        (p.B *ᵥ iDcNOf yHat) j + (p.B *ᵥ fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k)) j := by
      simp only [Matrix.mulVec, dotProduct, hidcn_eq, sub_eq_add_neg, mul_add,
        Finset.sum_add_distrib, mul_neg]
    have hdot : modVec p j (deltaOf x j) ⬝ᵥ iFiltOf (nonAnglePart x) j =
        modVec p j (deltaOf x j) ⬝ᵥ iFiltOf yHat j +
        ((fun a ↦ modVec p j (deltaOf x j) a - modVec p j (p.deltaR j) a) ⬝ᵥ p.iStar j) +
        (modVec p j (p.deltaR j) ⬝ᵥ p.iStar j) := by
      simp only [dotProduct, Fin.sum_univ_two, hifilt_eq]
      ring
    have hg : g (.vDc j) = p.Cdc j * vDcOf yHat j *
        ((p.Cdc j)⁻¹ * (iDcGOf (nonAnglePart x) j + (p.B *ᵥ iDcNOf (nonAnglePart x)) j -
          p.Gdc j * vDcOf (nonAnglePart x) j -
          (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf (nonAnglePart x) j))) := by
      simp only [g, pWeight_vDc, vectorField_apply_vDc, f_apply_vDc]
      rfl
    rw [hg, hidcg_eq j, hB, hvdc_eq j, hdot]
    have hC := (p.hCdc j).ne'
    have hbal : iDcGOf yHat j + p.iDcR j +
        ((p.B *ᵥ iDcNOf yHat) j + (p.B *ᵥ fun k ↦ -((p.Rdc k)⁻¹ * (p.Bᵀ *ᵥ p.vDcR) k)) j) -
        p.Gdc j * (vDcOf yHat j + p.vDcR j) -
        (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf yHat j +
          ((fun a ↦ modVec p j (deltaOf x j) a - modVec p j (p.deltaR j) a) ⬝ᵥ p.iStar j) +
          (modVec p j (p.deltaR j) ⬝ᵥ p.iStar j)) =
        iDcGOf yHat j + (p.B *ᵥ iDcNOf yHat) j - p.Gdc j * vDcOf yHat j -
          ((fun a ↦ modVec p j (deltaOf x j) a - modVec p j (p.deltaR j) a) ⬝ᵥ p.iStar j) -
          (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf yHat j) := by linarith [hstar']
    rw [hbal]
    field_simp
  have h_iFilt : (∑ j : Fin n, ∑ a : Fin 2, g (.iFilt j a)) =
      (∑ j : Fin n, vDcOf yHat j * (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf yHat j)) +
        (∑ j : Fin n, (iFiltOf yHat j ⬝ᵥ
          (fun a ↦ modVec p j (deltaOf x j) a - modVec p j (p.deltaR j) a)) * p.vDcR j) -
        (∑ j : Fin n, p.R j * vec2SqNorm (iFiltOf yHat j)) +
        (∑ j : Fin n, p.L j * omegaGOf yHat j * (iFiltOf yHat j ⬝ᵥ (J2 *ᵥ p.iStar j))) -
        ∑ j : Fin n, iFiltOf yHat j ⬝ᵥ vFiltOf yHat j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs0 := hf_star (Sum.inr (.iFilt j 0))
    have hs1 := hf_star (Sum.inr (.iFilt j 1))
    rw [p.f_apply_iFilt, nonAnglePart_liftedDesiredEquilibrium, deltaOf_liftedDesiredEquilibrium,
      vDcOf_refNonAngleEq, omegaGOf_refNonAngleEq] at hs0 hs1
    change modVec p j (p.deltaR j) 0 * p.vDcR j -
        (p.R j * p.iStar j 0 - p.L j * p.omegaR j * (J2 *ᵥ p.iStar j) 0) - p.vStar j 0 = 0 at hs0
    change modVec p j (p.deltaR j) 1 * p.vDcR j -
        (p.R j * p.iStar j 1 - p.L j * p.omegaR j * (J2 *ᵥ p.iStar j) 1) - p.vStar j 1 = 0 at hs1
    rw [Fin.sum_univ_two]
    have hg0 : g (.iFilt j 0) = p.L j * iFiltOf yHat j 0 *
        ((p.L j)⁻¹ * (modVec p j (deltaOf x j) 0 * vDcOf (nonAnglePart x) j -
          (p.R j * iFiltOf (nonAnglePart x) j 0 -
            p.L j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) 0) -
          vFiltOf (nonAnglePart x) j 0)) := by
      simp only [g, pWeight_iFilt, vectorField_apply_iFilt, f_apply_iFilt]
      rfl
    have hg1 : g (.iFilt j 1) = p.L j * iFiltOf yHat j 1 *
        ((p.L j)⁻¹ * (modVec p j (deltaOf x j) 1 * vDcOf (nonAnglePart x) j -
          (p.R j * iFiltOf (nonAnglePart x) j 1 -
            p.L j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) 1) -
          vFiltOf (nonAnglePart x) j 1)) := by
      simp only [g, pWeight_iFilt, vectorField_apply_iFilt, f_apply_iFilt]
      rfl
    have hJ0 : (J2 *ᵥ iFiltOf (nonAnglePart x) j) 0 = -(iFiltOf yHat j 1 + p.iStar j 1) := by
      simp [J2_mulVec_zero, hifilt_eq]
    have hJ1 : (J2 *ᵥ iFiltOf (nonAnglePart x) j) 1 = iFiltOf yHat j 0 + p.iStar j 0 := by
      simp [J2_mulVec_one, hifilt_eq]
    have hJs0 : (J2 *ᵥ p.iStar j) 0 = -p.iStar j 1 := J2_mulVec_zero _
    have hJs1 : (J2 *ᵥ p.iStar j) 1 = p.iStar j 0 := J2_mulVec_one _
    have hL := (p.hL j).ne'
    have hcancel : ∀ a b : ℝ, p.L j * a * ((p.L j)⁻¹ * b) = a * b := fun a b ↦ by
      rw [mul_assoc, mul_left_comm a (p.L j)⁻¹ b, ← mul_assoc (p.L j) (p.L j)⁻¹,
        mul_inv_cancel₀ hL, one_mul]
    rw [hg0, hg1, hcancel, hcancel, hvdc_eq j, hifilt_eq j 0, hifilt_eq j 1, homega_eq j,
      hvfilt_eq j 0, hvfilt_eq j 1, hJ0, hJ1]
    simp only [dotProduct, Fin.sum_univ_two, vec2SqNorm_apply]
    rw [hJs0] at hs0 ⊢
    rw [hJs1] at hs1 ⊢
    linear_combination (iFiltOf yHat j 0) * hs0 + (iFiltOf yHat j 1) * hs1
  have h_vFilt : (∑ j : Fin n, ∑ a : Fin 2, g (.vFilt j a)) =
      (∑ j : Fin n, iFiltOf yHat j ⬝ᵥ vFiltOf yHat j) -
        (∑ j : Fin n, p.G j * vec2SqNorm (vFiltOf yHat j)) +
        (∑ j : Fin n, p.C j * omegaGOf yHat j * (vFiltOf yHat j ⬝ᵥ (J2 *ᵥ p.vStar j))) -
        ∑ j : Fin n, vFiltOf yHat j ⬝ᵥ iGridOf yHat j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs0 := hf_star (Sum.inr (.vFilt j 0))
    have hs1 := hf_star (Sum.inr (.vFilt j 1))
    rw [p.f_apply_vFilt, nonAnglePart_liftedDesiredEquilibrium, omegaGOf_refNonAngleEq] at hs0 hs1
    change p.iStar j 0 -
        (p.G j * p.vStar j 0 - p.C j * p.omegaR j * (J2 *ᵥ p.vStar j) 0) - p.iGridStar j 0 =
      0 at hs0
    change p.iStar j 1 -
        (p.G j * p.vStar j 1 - p.C j * p.omegaR j * (J2 *ᵥ p.vStar j) 1) - p.iGridStar j 1 =
      0 at hs1
    rw [Fin.sum_univ_two]
    have hg0 : g (.vFilt j 0) = p.C j * vFiltOf yHat j 0 *
        ((p.C j)⁻¹ * (iFiltOf (nonAnglePart x) j 0 -
          (p.G j * vFiltOf (nonAnglePart x) j 0 -
            p.C j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ vFiltOf (nonAnglePart x) j) 0) -
          iGridOf (nonAnglePart x) j 0)) := by
      simp only [g, pWeight_vFilt, vectorField_apply_vFilt, f_apply_vFilt]
      rfl
    have hg1 : g (.vFilt j 1) = p.C j * vFiltOf yHat j 1 *
        ((p.C j)⁻¹ * (iFiltOf (nonAnglePart x) j 1 -
          (p.G j * vFiltOf (nonAnglePart x) j 1 -
            p.C j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ vFiltOf (nonAnglePart x) j) 1) -
          iGridOf (nonAnglePart x) j 1)) := by
      simp only [g, pWeight_vFilt, vectorField_apply_vFilt, f_apply_vFilt]
      rfl
    have hJ0 : (J2 *ᵥ vFiltOf (nonAnglePart x) j) 0 = -(vFiltOf yHat j 1 + p.vStar j 1) := by
      simp [J2_mulVec_zero, hvfilt_eq]
    have hJ1 : (J2 *ᵥ vFiltOf (nonAnglePart x) j) 1 = vFiltOf yHat j 0 + p.vStar j 0 := by
      simp [J2_mulVec_one, hvfilt_eq]
    have hJs0 : (J2 *ᵥ p.vStar j) 0 = -p.vStar j 1 := J2_mulVec_zero _
    have hJs1 : (J2 *ᵥ p.vStar j) 1 = p.vStar j 0 := J2_mulVec_one _
    have hC := (p.hC j).ne'
    have hcancel : ∀ a b : ℝ, p.C j * a * ((p.C j)⁻¹ * b) = a * b := fun a b ↦ by
      rw [mul_assoc, mul_left_comm a (p.C j)⁻¹ b, ← mul_assoc (p.C j) (p.C j)⁻¹,
        mul_inv_cancel₀ hC, one_mul]
    rw [hg0, hg1, hcancel, hcancel, hifilt_eq j 0, hifilt_eq j 1, hvfilt_eq j 0, hvfilt_eq j 1,
      homega_eq j, higrid_eq j 0, higrid_eq j 1, hJ0, hJ1]
    simp only [dotProduct, Fin.sum_univ_two, vec2SqNorm_apply]
    rw [hJs0] at hs0 ⊢
    rw [hJs1] at hs1 ⊢
    linear_combination (vFiltOf yHat j 0) * hs0 + (vFiltOf yHat j 1) * hs1
  have h_iGrid : (∑ j : Fin n, ∑ a : Fin 2, g (.iGrid j a)) =
      (∑ j : Fin n, vFiltOf yHat j ⬝ᵥ iGridOf yHat j) -
        (∑ j : Fin n, p.Rg j * vec2SqNorm (iGridOf yHat j)) +
        (∑ j : Fin n, p.Lg j * omegaGOf yHat j * (iGridOf yHat j ⬝ᵥ (J2 *ᵥ p.iGridStar j))) -
        ∑ j : Fin n, (psiVec p j ⬝ᵥ iGridOf yHat j) * omegaGOf yHat j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs0 := hf_star (Sum.inr (.iGrid j 0))
    have hs1 := hf_star (Sum.inr (.iGrid j 1))
    rw [p.f_apply_iGrid, nonAnglePart_liftedDesiredEquilibrium, omegaGOf_refNonAngleEq] at hs0 hs1
    change p.vStar j 0 -
        (p.Rg j * p.iGridStar j 0 - p.Lg j * p.omegaR j * (J2 *ᵥ p.iGridStar j) 0) -
        psiVec p j 0 * p.omegaR j = 0 at hs0
    change p.vStar j 1 -
        (p.Rg j * p.iGridStar j 1 - p.Lg j * p.omegaR j * (J2 *ᵥ p.iGridStar j) 1) -
        psiVec p j 1 * p.omegaR j = 0 at hs1
    rw [Fin.sum_univ_two]
    have hg0 : g (.iGrid j 0) = p.Lg j * iGridOf yHat j 0 *
        ((p.Lg j)⁻¹ * (vFiltOf (nonAnglePart x) j 0 -
          (p.Rg j * iGridOf (nonAnglePart x) j 0 -
            p.Lg j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iGridOf (nonAnglePart x) j) 0) -
          psiVec p j 0 * omegaGOf (nonAnglePart x) j)) := by
      simp only [g, pWeight_iGrid, vectorField_apply_iGrid, f_apply_iGrid]
      rfl
    have hg1 : g (.iGrid j 1) = p.Lg j * iGridOf yHat j 1 *
        ((p.Lg j)⁻¹ * (vFiltOf (nonAnglePart x) j 1 -
          (p.Rg j * iGridOf (nonAnglePart x) j 1 -
            p.Lg j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iGridOf (nonAnglePart x) j) 1) -
          psiVec p j 1 * omegaGOf (nonAnglePart x) j)) := by
      simp only [g, pWeight_iGrid, vectorField_apply_iGrid, f_apply_iGrid]
      rfl
    have hJ0 : (J2 *ᵥ iGridOf (nonAnglePart x) j) 0 = -(iGridOf yHat j 1 + p.iGridStar j 1) := by
      simp [J2_mulVec_zero, higrid_eq]
    have hJ1 : (J2 *ᵥ iGridOf (nonAnglePart x) j) 1 = iGridOf yHat j 0 + p.iGridStar j 0 := by
      simp [J2_mulVec_one, higrid_eq]
    have hJs0 : (J2 *ᵥ p.iGridStar j) 0 = -p.iGridStar j 1 := J2_mulVec_zero _
    have hJs1 : (J2 *ᵥ p.iGridStar j) 1 = p.iGridStar j 0 := J2_mulVec_one _
    have hLg := (p.hLg j).ne'
    have hcancel : ∀ a b : ℝ, p.Lg j * a * ((p.Lg j)⁻¹ * b) = a * b := fun a b ↦ by
      rw [mul_assoc, mul_left_comm a (p.Lg j)⁻¹ b, ← mul_assoc (p.Lg j) (p.Lg j)⁻¹,
        mul_inv_cancel₀ hLg, one_mul]
    rw [hg0, hg1, hcancel, hcancel, hvfilt_eq j 0, hvfilt_eq j 1, higrid_eq j 0, higrid_eq j 1,
      homega_eq j, hJ0, hJ1]
    simp only [dotProduct, Fin.sum_univ_two, vec2SqNorm_apply]
    rw [hJs0] at hs0 ⊢
    rw [hJs1] at hs1 ⊢
    linear_combination (iGridOf yHat j 0) * hs0 + (iGridOf yHat j 1) * hs1
  have h_omegaG : (∑ j : Fin n, g (.omegaG j)) =
      (∑ j : Fin n, omegaGOf yHat j * TmOf yHat j) -
        (∑ j : Fin n, p.D j * (omegaGOf yHat j) ^ 2) +
        ∑ j : Fin n, (psiVec p j ⬝ᵥ iGridOf yHat j) * omegaGOf yHat j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs := hf_star (Sum.inr (.omegaG j))
    rw [p.f_apply_omegaG, nonAnglePart_liftedDesiredEquilibrium, TmOf_refNonAngleEq,
      omegaGOf_refNonAngleEq] at hs
    have hs' : p.Tr j - p.Df j * p.omegaR j + (psiVec p j ⬝ᵥ p.iGridStar j) = 0 := by
      rw [show iGridOf p.refNonAngleEq j = p.iGridStar j from rfl] at hs
      linarith
    have hg : g (.omegaG j) = p.J j * omegaGOf yHat j *
        ((p.J j)⁻¹ * (TmOf (nonAnglePart x) j - p.Df j * omegaGOf (nonAnglePart x) j -
          p.Dd j * (omegaGOf (nonAnglePart x) j - p.omegaR j) +
          (psiVec p j ⬝ᵥ iGridOf (nonAnglePart x) j))) := by
      simp only [g, pWeight_omegaG, vectorField_apply_omegaG, f_apply_omegaG]
      rfl
    have hJ := (p.hJ j).ne'
    have hcancel : ∀ a b : ℝ, p.J j * a * ((p.J j)⁻¹ * b) = a * b := fun a b ↦ by
      rw [mul_assoc, mul_left_comm a (p.J j)⁻¹ b, ← mul_assoc (p.J j) (p.J j)⁻¹,
        mul_inv_cancel₀ hJ, one_mul]
    have hpsi : psiVec p j ⬝ᵥ iGridOf (nonAnglePart x) j =
        psiVec p j ⬝ᵥ iGridOf yHat j + psiVec p j ⬝ᵥ p.iGridStar j := by
      simp only [dotProduct, Fin.sum_univ_two, higrid_eq]
      ring
    rw [hg, hcancel, hTm_eq j, homega_eq j, hpsi, p.D_def j]
    linear_combination (omegaGOf yHat j) * hs'
  have h_Tm : (∑ j : Fin n, g (.Tm j)) =
      -(∑ j : Fin n, TmOf yHat j * omegaGOf yHat j) -
        ∑ j : Fin n, (TmOf yHat j) ^ 2 / p.kappaG j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hg : g (.Tm j) = (p.tauG j / p.kappaG j) * TmOf yHat j *
        ((p.tauG j)⁻¹ * (p.Tr j - p.kappaG j * (omegaGOf (nonAnglePart x) j - p.omegaR j) -
          TmOf (nonAnglePart x) j)) := by
      simp only [g, pWeight_Tm, vectorField_apply_Tm, f_apply_Tm]
      rfl
    rw [hg, homega_eq j, hTm_eq j]
    have ht := (p.htauG j).ne'
    have hk := (p.hkappaG j).ne'
    field_simp
    ring
  rw [h_delta, h_iDcN, h_iDcG, h_vDc, h_iFilt, h_vFilt, h_iGrid, h_omegaG, h_Tm,
    lasalleDerivExpr_def, quadDissipationExpr_def]
  have hiDc_comm :
      -(∑ j : Fin n, iDcGOf yHat j * vDcOf yHat j) + ∑ j : Fin n, vDcOf yHat j * iDcGOf yHat j =
        0 := by
    have : (∑ j : Fin n, iDcGOf yHat j * vDcOf yHat j) =
        ∑ j : Fin n, vDcOf yHat j * iDcGOf yHat j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  have hTm_comm :
      (∑ j : Fin n, omegaGOf yHat j * TmOf yHat j) -
        ∑ j : Fin n, TmOf yHat j * omegaGOf yHat j = 0 := by
    have : (∑ j : Fin n, omegaGOf yHat j * TmOf yHat j) =
        ∑ j : Fin n, TmOf yHat j * omegaGOf yHat j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  linarith [hB_cancel, hiDc_comm, hTm_comm]

/-- Derivative along a full `HasDerivAt` trajectory. -/
theorem hasDerivAt_lasalleV_of_hasDerivAt (hreg : p.IsRegulated)
    {γ : ℝ → FullState n m} {t : ℝ} (hγ : HasDerivAt γ (p.vectorField (γ t)) t) :
    HasDerivAt (fun s ↦ p.lasalleV (γ s)) (p.lasalleDerivExpr (γ t)) t := by
  rw [← hasDerivWithinAt_univ]
  exact p.hasDerivWithinAt_lasalleV_of_hasDerivWithinAt hreg hγ.hasDerivWithinAt

/-- Trigonometric modulation error identity
`‖E(δ)_j‖^2 = 4 μ_j^2 sin^2(δ̂_j / 2)` (fixing the missing square on `sin(δ̂_j / 2)` in
line 570 of `arXiv:2203.12256v1`). -/
lemma vec2SqNorm_modVec_sub (j : Fin n) (δj : ℝ) :
    vec2SqNorm (fun a ↦ modVec p j δj a - modVec p j (p.deltaR j) a) =
      4 * p.mu j ^ 2 * (Real.sin ((δj - p.deltaR j) / 2)) ^ 2 := by
  simp only [vec2SqNorm_apply, modVec_apply, rotVec_zero_idx, rotVec_one_idx]
  have hcos : Real.cos δj - Real.cos (p.deltaR j) =
      -2 * Real.sin ((δj + p.deltaR j) / 2) * Real.sin ((δj - p.deltaR j) / 2) := by
    rw [Real.cos_sub_cos]
  have hsin : Real.sin δj - Real.sin (p.deltaR j) =
      2 * Real.cos ((δj + p.deltaR j) / 2) * Real.sin ((δj - p.deltaR j) / 2) := by
    rw [Real.sin_sub_sin]; ring
  calc (p.mu j * Real.cos δj - p.mu j * Real.cos (p.deltaR j)) ^ 2 +
        (p.mu j * Real.sin δj - p.mu j * Real.sin (p.deltaR j)) ^ 2
      = p.mu j ^ 2 * ((Real.cos δj - Real.cos (p.deltaR j)) ^ 2 +
          (Real.sin δj - Real.sin (p.deltaR j)) ^ 2) := by ring
    _ = p.mu j ^ 2 * ((-2 * Real.sin ((δj + p.deltaR j) / 2) *
          Real.sin ((δj - p.deltaR j) / 2)) ^ 2 +
          (2 * Real.cos ((δj + p.deltaR j) / 2) * Real.sin ((δj - p.deltaR j) / 2)) ^ 2) := by
            rw [hcos, hsin]
    _ = 4 * p.mu j ^ 2 * (Real.sin ((δj - p.deltaR j) / 2)) ^ 2 *
          ((Real.sin ((δj + p.deltaR j) / 2)) ^ 2 +
            (Real.cos ((δj + p.deltaR j) / 2)) ^ 2) := by ring
    _ = 4 * p.mu j ^ 2 * (Real.sin ((δj - p.deltaR j) / 2)) ^ 2 * 1 := by
          rw [Real.sin_sq_add_cos_sq]
    _ = 4 * p.mu j ^ 2 * (Real.sin ((δj - p.deltaR j) / 2)) ^ 2 := by ring

lemma vec2SqNorm_J2_mulVec (v : Fin 2 → ℝ) : vec2SqNorm (J2 *ᵥ v) = vec2SqNorm v := by
  simp only [vec2SqNorm_apply, J2_mulVec_zero, J2_mulVec_one]
  ring

private lemma q11_schur_coercive (hstab : p.HasStabilityCond) (j : Fin n) :
    ∃ cS cV cW : ℝ, 0 < cS ∧ 0 < cV ∧ 0 < cW ∧
      ∀ (s v w : ℝ),
        s * (2 * v - (2 / p.eta j) * p.gamma j * s - (2 / p.eta j) * w) +
          ((p.Gdc j / 2) - p.Gdc j) * v ^ 2 +
          (2 * (p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
            2 * (p.mu j * p.vDcR j) ^ 2 / p.R j) * s ^ 2 +
          (p.DMin j - p.D j) * w ^ 2
        ≤ -(cS * s ^ 2 + cV * v ^ 2 + cW * w ^ 2) := by
  obtain ⟨hDj, hgj⟩ := hstab j
  set d : ℝ := p.D j - p.DMin j
  have hd : 0 < d := sub_pos.mpr hDj
  have hη := p.heta j
  have hGdc := p.hGdc j
  have hR := p.hR j
  set gamDiff : ℝ := p.gamma j - p.gammaMin j
  have hgamDiff : 0 < gamDiff := sub_pos.mpr hgj
  have hcoeff : (2 / p.eta j) * p.gamma j -
      (2 * (p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
        2 * (p.mu j * p.vDcR j) ^ 2 / p.R j) =
      2 / p.Gdc j + 1 / (p.eta j ^ 2 * d) + (2 / p.eta j) * gamDiff := by
    dsimp only [gamDiff, d]
    rw [gammaMin_def]
    have hη0 := hη.ne'; have hG0 := hGdc.ne'; have hR0 := hR.ne'; have hd0 := hd.ne'
    field_simp
    ring
  set a : ℝ := (2 / p.eta j) * gamDiff
  have ha : 0 < a := mul_pos (div_pos two_pos hη) hgamDiff
  set cV : ℝ := (a * p.Gdc j ^ 2) / (2 * (6 + a * p.Gdc j))
  set cW : ℝ := (a * p.eta j ^ 2 * d ^ 2) / (3 + a * p.eta j ^ 2 * d)
  have hcV : 0 < cV := by positivity
  have hcW : 0 < cW := by positivity
  have hV_rem : 0 < p.Gdc j - 2 * cV := by
    dsimp only [cV]
    have hdpos : 0 < 2 * (6 + a * p.Gdc j) := by positivity
    rw [sub_pos, mul_div_assoc', div_lt_iff₀ hdpos]
    nlinarith
  have hW_rem : 0 < d - cW := by
    dsimp only [cW]
    have hdpos : 0 < 3 + a * p.eta j ^ 2 * d := by positivity
    rw [sub_pos, div_lt_iff₀ hdpos]
    nlinarith
  refine ⟨a / 3, cV, cW, by positivity, hcV, hcW, fun s v w ↦ ?_⟩
  have hsq1 : (2 / (p.Gdc j - 2 * cV)) * s ^ 2 - 2 * s * v + ((p.Gdc j / 2) - cV) * v ^ 2 =
      ((p.Gdc j - 2 * cV) / 2) * (v - (2 / (p.Gdc j - 2 * cV)) * s) ^ 2 := by
    have h0 := hV_rem.ne'; field_simp; ring
  have hsq2 : (1 / (p.eta j ^ 2 * (d - cW))) * s ^ 2 + (2 / p.eta j) * s * w +
      (d - cW) * w ^ 2 = (d - cW) * (w + (1 / (p.eta j * (d - cW))) * s) ^ 2 := by
    have h0 := hW_rem.ne'; have hη0 := hη.ne'; field_simp; ring
  have hb1 : 2 / (p.Gdc j - 2 * cV) ≤ 2 / p.Gdc j + a / 3 := by
    dsimp only [cV]
    have h0 := hV_rem.ne'; have hG0 := hGdc.ne'
    have hdpos : 0 < 6 + a * p.Gdc j := by positivity
    have heq : 2 / p.Gdc j + a / 3 -
        2 / (p.Gdc j - 2 * (a * p.Gdc j ^ 2 / (2 * (6 + a * p.Gdc j)))) = 0 := by
      field_simp; ring
    linarith
  have hb2 : 1 / (p.eta j ^ 2 * (d - cW)) ≤ 1 / (p.eta j ^ 2 * d) + a / 3 := by
    dsimp only [cW]
    have h0 := hW_rem.ne'; have hd0 := hd.ne'; have hη0 := hη.ne'
    have heq : 1 / (p.eta j ^ 2 * d) + a / 3 -
        1 / (p.eta j ^ 2 * (d - (a * p.eta j ^ 2 * d ^ 2) / (3 + a * p.eta j ^ 2 * d))) =
        0 := by field_simp; ring
    linarith
  have hnonneg1 : 0 ≤ ((p.Gdc j - 2 * cV) / 2) * (v - (2 / (p.Gdc j - 2 * cV)) * s) ^ 2 :=
    mul_nonneg (half_pos hV_rem).le (sq_nonneg _)
  have hnonneg2 : 0 ≤ (d - cW) * (w + (1 / (p.eta j * (d - cW))) * s) ^ 2 :=
    mul_nonneg hW_rem.le (sq_nonneg _)
  rw [← hsq1] at hnonneg1
  rw [← hsq2] at hnonneg2
  have hid : s * (2 * v - (2 / p.eta j) * p.gamma j * s - (2 / p.eta j) * w) +
      ((p.Gdc j / 2) - p.Gdc j) * v ^ 2 +
      (2 * (p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
        2 * (p.mu j * p.vDcR j) ^ 2 / p.R j) * s ^ 2 +
      (p.DMin j - p.D j) * w ^ 2 =
      -(2 / (p.Gdc j - 2 * cV) * s ^ 2 - 2 * s * v + ((p.Gdc j / 2) - cV) * v ^ 2) -
        (1 / (p.eta j ^ 2 * (d - cW)) * s ^ 2 + (2 / p.eta j) * s * w + (d - cW) * w ^ 2) +
        ((2 / (p.Gdc j - 2 * cV) - 2 / p.Gdc j) +
          (1 / (p.eta j ^ 2 * (d - cW)) - 1 / (p.eta j ^ 2 * d)) - a) * s ^ 2 -
        (cV * v ^ 2 + cW * w ^ 2) := by
    linear_combination -(s ^ 2) * hcoeff
  have hcoeff_s : ((2 / (p.Gdc j - 2 * cV) - 2 / p.Gdc j) +
      (1 / (p.eta j ^ 2 * (d - cW)) - 1 / (p.eta j ^ 2 * d)) - a) * s ^ 2 ≤ -(a / 3) * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  linarith

private lemma hb_ac_bound (c r w : ℝ) (hr : 0 < r) (u z : Fin 2 → ℝ) :
    c * w * (u ⬝ᵥ (J2 *ᵥ z)) ≤
      (r / 4) * vec2SqNorm u + (c ^ 2 * vec2SqNorm z / r) * w ^ 2 := by
  have hJ := vec2SqNorm_J2_mulVec z
  set q := J2 *ᵥ z
  have hcs : 0 ≤ (r * u 0 - 2 * c * w * q 0) ^ 2 + (r * u 1 - 2 * c * w * q 1) ^ 2 := by
    positivity
  have hid : ((r * u 0 - 2 * c * w * q 0) ^ 2 + (r * u 1 - 2 * c * w * q 1) ^ 2) / (4 * r) =
      (r / 4) * vec2SqNorm u + (c ^ 2 * vec2SqNorm q / r) * w ^ 2 - c * w * (u ⬝ᵥ q) := by
    simp only [dotProduct, Fin.sum_univ_two, vec2SqNorm_apply]
    have hr0 := hr.ne'; field_simp; ring
  have hpos : 0 ≤ (r / 4) * vec2SqNorm u + (c ^ 2 * vec2SqNorm q / r) * w ^ 2 -
      c * w * (u ⬝ᵥ q) := by
    rw [← hid]
    exact div_nonneg hcs (by positivity)
  rw [hJ] at hpos
  linarith

/-- **Unified parametric quadratic dissipation bound**: under `p.HasStabilityCond`, for any
scalars `s : Fin n → ℝ`, modulation-deviation vectors `eMod : Fin n → Fin 2 → ℝ` with
`vec2SqNorm (eMod j) = 4 * p.mu j ^ 2 * (s j) ^ 2`, and non-angle state `y : NonAngleState n m`,
the quadratic form `p.quadDissipationExpr s eMod y` is uniformly negative definite:
`p.quadDissipationExpr s eMod y ≤ -(c1 * ∑ j, (s j) ^ 2) - c2 * ‖y‖ ^ 2`. -/
theorem abstractDissipation_le (hstab : p.HasStabilityCond) :
    ∃ (c1 c2 : ℝ), 0 < c1 ∧ 0 < c2 ∧
      ∀ (s : Fin n → ℝ) (eMod : Fin n → Fin 2 → ℝ) (y : NonAngleState n m),
        (∀ j, vec2SqNorm (eMod j) = 4 * p.mu j ^ 2 * (s j) ^ 2) →
        p.quadDissipationExpr s eMod y ≤ -(c1 * ∑ j : Fin n, (s j) ^ 2) - c2 * ‖y‖ ^ 2 := by
  have hQ11 : ∀ j : Fin n, ∃ cS cV cW : ℝ, 0 < cS ∧ 0 < cV ∧ 0 < cW ∧
      ∀ (s v w : ℝ),
        s * (2 * v - (2 / p.eta j) * p.gamma j * s - (2 / p.eta j) * w) +
          ((p.Gdc j / 2) - p.Gdc j) * v ^ 2 +
          (2 * (p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
            2 * (p.mu j * p.vDcR j) ^ 2 / p.R j) * s ^ 2 +
          (p.DMin j - p.D j) * w ^ 2
        ≤ -(cS * s ^ 2 + cV * v ^ 2 + cW * w ^ 2) := p.q11_schur_coercive hstab
  choose cS cV cW hcS hcV hcW hQ11_bound using hQ11
  have hS_pos : ∃ c1 > (0 : ℝ), ∀ j : Fin n, c1 ≤ cS j := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨j₀, -, hmin⟩ :=
        (Finset.univ : Finset (Fin n)).exists_min_image cS Finset.univ_nonempty
      exact ⟨cS j₀, hcS j₀, fun j ↦ hmin j (Finset.mem_univ j)⟩
    · exact ⟨1, one_pos, fun j ↦ False.elim (hn ⟨j⟩)⟩
  obtain ⟨c1, hc1, hc1_le⟩ := hS_pos
  have hY_pos : ∃ c2 > (0 : ℝ),
      (∀ k : Fin m, c2 ≤ p.Rdc k) ∧
      (∀ j : Fin n, c2 ≤ 1 / p.kappaDc j ∧ c2 ≤ cV j ∧ c2 ≤ p.R j / 4 ∧
        c2 ≤ 3 * p.G j / 4 ∧ c2 ≤ 3 * p.Rg j / 4 ∧ c2 ≤ cW j ∧ c2 ≤ 1 / p.kappaG j) := by
    have hm_pos : ∃ cr > (0 : ℝ), ∀ k : Fin m, cr ≤ p.Rdc k := by
      by_cases hm : Nonempty (Fin m)
      · obtain ⟨k₀, -, hmin⟩ :=
          (Finset.univ : Finset (Fin m)).exists_min_image p.Rdc Finset.univ_nonempty
        exact ⟨p.Rdc k₀, p.hRdc k₀, fun k ↦ hmin k (Finset.mem_univ k)⟩
      · exact ⟨1, one_pos, fun k ↦ False.elim (hm ⟨k⟩)⟩
    obtain ⟨cr, hcr, hcr_le⟩ := hm_pos
    let wFun : Fin n → ℝ := fun j ↦
      min (1 / p.kappaDc j) (min (cV j) (min (p.R j / 4) (min (3 * p.G j / 4)
        (min (3 * p.Rg j / 4) (min (cW j) (1 / p.kappaG j))))))
    have hw_pos : ∀ j : Fin n, 0 < wFun j := fun j ↦ by
      have h1 : 0 < 1 / p.kappaDc j := div_pos one_pos (p.hkappaDc j)
      have h2 : 0 < p.R j / 4 := div_pos (p.hR j) (by norm_num)
      have h3 : 0 < 3 * p.G j / 4 := div_pos (mul_pos (by norm_num) (p.hG j)) (by norm_num)
      have h4 : 0 < 3 * p.Rg j / 4 := div_pos (mul_pos (by norm_num) (p.hRg j)) (by norm_num)
      have h5 : 0 < 1 / p.kappaG j := div_pos one_pos (p.hkappaG j)
      exact lt_min h1 (lt_min (hcV j) (lt_min h2 (lt_min h3 (lt_min h4 (lt_min (hcW j) h5)))))
    have hn_pos : ∃ cw > (0 : ℝ), ∀ j : Fin n, cw ≤ wFun j := by
      by_cases hn : Nonempty (Fin n)
      · obtain ⟨j₀, -, hmin⟩ :=
          (Finset.univ : Finset (Fin n)).exists_min_image wFun Finset.univ_nonempty
        exact ⟨wFun j₀, hw_pos j₀, fun j ↦ hmin j (Finset.mem_univ j)⟩
      · exact ⟨1, one_pos, fun j ↦ False.elim (hn ⟨j⟩)⟩
    obtain ⟨cw, hcw, hcw_le⟩ := hn_pos
    refine ⟨min cr cw, lt_min hcr hcw, fun k ↦ (min_le_left _ _).trans (hcr_le k), fun j ↦ ?_⟩
    have hj := (min_le_right cr cw).trans (hcw_le j)
    refine ⟨hj.trans (min_le_left _ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hj.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact hj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    · exact hj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact hj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))
    · exact hj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))))
  obtain ⟨c2, hc2, hc2_m, hc2_n⟩ := hY_pos
  refine ⟨c1, c2, hc1, hc2, fun s eMod y heMod ↦ ?_⟩
  have hb1 : ∀ j : Fin n, -(vDcOf y j * (eMod j ⬝ᵥ p.iStar j)) ≤
      (p.Gdc j / 2) * (vDcOf y j) ^ 2 +
        (2 * p.mu j ^ 2 * vec2SqNorm (p.iStar j) / p.Gdc j) * (s j) ^ 2 := fun j ↦ by
    have hGdc := p.hGdc j
    have hcs : 0 ≤ (p.Gdc j * vDcOf y j + (eMod j ⬝ᵥ p.iStar j)) ^ 2 +
        (eMod j 0 * p.iStar j 1 - eMod j 1 * p.iStar j 0) ^ 2 := by positivity
    have hid : ((p.Gdc j * vDcOf y j + (eMod j ⬝ᵥ p.iStar j)) ^ 2 +
          (eMod j 0 * p.iStar j 1 - eMod j 1 * p.iStar j 0) ^ 2) / (2 * p.Gdc j) =
        (p.Gdc j / 2) * (vDcOf y j) ^ 2 +
          vec2SqNorm (eMod j) * vec2SqNorm (p.iStar j) / (2 * p.Gdc j) +
          vDcOf y j * (eMod j ⬝ᵥ p.iStar j) := by
      simp only [dotProduct, Fin.sum_univ_two, vec2SqNorm_apply]
      have hG0 := hGdc.ne'; field_simp; ring
    have hpos : 0 ≤ (p.Gdc j / 2) * (vDcOf y j) ^ 2 +
        vec2SqNorm (eMod j) * vec2SqNorm (p.iStar j) / (2 * p.Gdc j) +
        vDcOf y j * (eMod j ⬝ᵥ p.iStar j) := by
      rw [← hid]
      exact div_nonneg hcs (by positivity)
    rw [heMod j] at hpos
    linarith [show 4 * p.mu j ^ 2 * s j ^ 2 * vec2SqNorm (p.iStar j) / (2 * p.Gdc j) =
      2 * p.mu j ^ 2 * vec2SqNorm (p.iStar j) / p.Gdc j * s j ^ 2 by ring]
  have hb2 : ∀ j : Fin n, (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j ≤
      (p.R j / 2) * vec2SqNorm (iFiltOf y j) +
        (2 * (p.mu j * p.vDcR j) ^ 2 / p.R j) * (s j) ^ 2 := fun j ↦ by
    have hR := p.hR j
    have hcs : 0 ≤ (p.R j * iFiltOf y j 0 - p.vDcR j * eMod j 0) ^ 2 +
        (p.R j * iFiltOf y j 1 - p.vDcR j * eMod j 1) ^ 2 := by positivity
    have hid : ((p.R j * iFiltOf y j 0 - p.vDcR j * eMod j 0) ^ 2 +
          (p.R j * iFiltOf y j 1 - p.vDcR j * eMod j 1) ^ 2) / (2 * p.R j) =
        (p.R j / 2) * vec2SqNorm (iFiltOf y j) +
          p.vDcR j ^ 2 * vec2SqNorm (eMod j) / (2 * p.R j) -
          (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j := by
      simp only [dotProduct, Fin.sum_univ_two, vec2SqNorm_apply]
      have hR0 := hR.ne'; field_simp; ring
    have hpos : 0 ≤ (p.R j / 2) * vec2SqNorm (iFiltOf y j) +
        p.vDcR j ^ 2 * vec2SqNorm (eMod j) / (2 * p.R j) -
        (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j := by
      rw [← hid]
      exact div_nonneg hcs (by positivity)
    rw [heMod j] at hpos
    linarith [show p.vDcR j ^ 2 * (4 * p.mu j ^ 2 * s j ^ 2) / (2 * p.R j) =
      2 * (p.mu j * p.vDcR j) ^ 2 / p.R j * s j ^ 2 by ring]
  have hQ11_sum : (∑ j : Fin n, (s j * (2 * vDcOf y j - (2 / p.eta j) * p.gamma j * s j -
        (2 / p.eta j) * omegaGOf y j) - p.Gdc j * (vDcOf y j) ^ 2 -
        p.D j * (omegaGOf y j) ^ 2 -
        vDcOf y j * (eMod j ⬝ᵥ p.iStar j) + (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j +
        p.L j * omegaGOf y j * (iFiltOf y j ⬝ᵥ (J2 *ᵥ p.iStar j)) +
        p.C j * omegaGOf y j * (vFiltOf y j ⬝ᵥ (J2 *ᵥ p.vStar j)) +
        p.Lg j * omegaGOf y j * (iGridOf y j ⬝ᵥ (J2 *ᵥ p.iGridStar j)))) ≤
      ∑ j : Fin n, (-(cS j * (s j) ^ 2 + cV j * (vDcOf y j) ^ 2 + cW j * (omegaGOf y j) ^ 2) +
        (p.R j / 2 + p.R j / 4) * vec2SqNorm (iFiltOf y j) +
        (p.G j / 4) * vec2SqNorm (vFiltOf y j) +
        (p.Rg j / 4) * vec2SqNorm (iGridOf y j)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := hb1 j
    have h2 := hb2 j
    have h3 := hb_ac_bound (p.L j) (p.R j) (omegaGOf y j) (p.hR j) (iFiltOf y j) (p.iStar j)
    have h4 := hb_ac_bound (p.C j) (p.G j) (omegaGOf y j) (p.hG j) (vFiltOf y j) (p.vStar j)
    have h5 :=
      hb_ac_bound (p.Lg j) (p.Rg j) (omegaGOf y j) (p.hRg j) (iGridOf y j) (p.iGridStar j)
    have hq := hQ11_bound j (s j) (vDcOf y j) (omegaGOf y j)
    rw [p.DMin_def j] at hq
    have hsplit_i : (p.R j / 2 + p.R j / 4) * vec2SqNorm (iFiltOf y j) =
        (p.R j / 2) * vec2SqNorm (iFiltOf y j) +
          (p.R j / 4) * vec2SqNorm (iFiltOf y j) := by ring
    have hsplit_q :
        (p.Gdc j / 2 - p.Gdc j) * (vDcOf y j) ^ 2 +
          (2 * (p.mu j ^ 2 * vec2SqNorm (p.iStar j)) / p.Gdc j +
            2 * (p.mu j * p.vDcR j) ^ 2 / p.R j) * (s j) ^ 2 +
          (p.L j ^ 2 * vec2SqNorm (p.iStar j) / p.R j +
            p.C j ^ 2 * vec2SqNorm (p.vStar j) / p.G j +
            p.Lg j ^ 2 * vec2SqNorm (p.iGridStar j) / p.Rg j - p.D j) * (omegaGOf y j) ^ 2 =
        (p.Gdc j / 2) * (vDcOf y j) ^ 2 - p.Gdc j * (vDcOf y j) ^ 2 +
          (2 * p.mu j ^ 2 * vec2SqNorm (p.iStar j) / p.Gdc j) * (s j) ^ 2 +
          (2 * (p.mu j * p.vDcR j) ^ 2 / p.R j) * (s j) ^ 2 +
          (p.L j ^ 2 * vec2SqNorm (p.iStar j) / p.R j) * (omegaGOf y j) ^ 2 +
          (p.C j ^ 2 * vec2SqNorm (p.vStar j) / p.G j) * (omegaGOf y j) ^ 2 +
          (p.Lg j ^ 2 * vec2SqNorm (p.iGridStar j) / p.Rg j) * (omegaGOf y j) ^ 2 -
          p.D j * (omegaGOf y j) ^ 2 := by ring
    linarith
  have hexpr_eq : p.quadDissipationExpr s eMod y =
      (∑ j : Fin n, (s j * (2 * vDcOf y j - (2 / p.eta j) * p.gamma j * s j -
        (2 / p.eta j) * omegaGOf y j) - p.Gdc j * (vDcOf y j) ^ 2 -
        p.D j * (omegaGOf y j) ^ 2 -
        vDcOf y j * (eMod j ⬝ᵥ p.iStar j) + (iFiltOf y j ⬝ᵥ eMod j) * p.vDcR j +
        p.L j * omegaGOf y j * (iFiltOf y j ⬝ᵥ (J2 *ᵥ p.iStar j)) +
        p.C j * omegaGOf y j * (vFiltOf y j ⬝ᵥ (J2 *ᵥ p.vStar j)) +
        p.Lg j * omegaGOf y j * (iGridOf y j ⬝ᵥ (J2 *ᵥ p.iGridStar j)))) -
      (∑ k : Fin m, p.Rdc k * (iDcNOf y k) ^ 2) -
      (∑ j : Fin n, (iDcGOf y j) ^ 2 / p.kappaDc j) -
      (∑ j : Fin n, p.R j * vec2SqNorm (iFiltOf y j)) -
      (∑ j : Fin n, p.G j * vec2SqNorm (vFiltOf y j)) -
      (∑ j : Fin n, p.Rg j * vec2SqNorm (iGridOf y j)) -
      (∑ j : Fin n, (TmOf y j) ^ 2 / p.kappaG j) := by
    rw [quadDissipationExpr_def]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hexpr_eq, norm_sq_nonAngleState y]
  have hm_bound : c2 * ∑ k : Fin m, (iDcNOf y k) ^ 2 ≤
      ∑ k : Fin m, p.Rdc k * (iDcNOf y k) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc2_m k) (sq_nonneg _)
  have hn_bound :
      c1 * ∑ j : Fin n, (s j) ^ 2 +
        c2 * ((∑ j : Fin n, (iDcGOf y j) ^ 2) + (∑ j : Fin n, (vDcOf y j) ^ 2) +
          (∑ j : Fin n, vec2SqNorm (iFiltOf y j)) +
          (∑ j : Fin n, vec2SqNorm (vFiltOf y j)) +
          (∑ j : Fin n, vec2SqNorm (iGridOf y j)) +
          (∑ j : Fin n, (omegaGOf y j) ^ 2) +
          (∑ j : Fin n, (TmOf y j) ^ 2)) ≤
      (∑ j : Fin n, (cS j * (s j) ^ 2 + cV j * (vDcOf y j) ^ 2 + cW j * (omegaGOf y j) ^ 2)) +
        (∑ j : Fin n, (iDcGOf y j) ^ 2 / p.kappaDc j) +
        (∑ j : Fin n, (p.R j / 4) * vec2SqNorm (iFiltOf y j)) +
        (∑ j : Fin n, (3 * p.G j / 4) * vec2SqNorm (vFiltOf y j)) +
        (∑ j : Fin n, (3 * p.Rg j / 4) * vec2SqNorm (iGridOf y j)) +
        (∑ j : Fin n, (TmOf y j) ^ 2 / p.kappaG j) := by
    simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hkdc, hcv, hr4, hg34, hrg34, hcw, hkg⟩ := hc2_n j
    have hs_le : c1 * (s j) ^ 2 ≤ cS j * (s j) ^ 2 :=
      mul_le_mul_of_nonneg_right (hc1_le j) (sq_nonneg _)
    have hidcg_le : c2 * (iDcGOf y j) ^ 2 ≤ (iDcGOf y j) ^ 2 / p.kappaDc j := by
      rw [show (iDcGOf y j) ^ 2 / p.kappaDc j = (1 / p.kappaDc j) * (iDcGOf y j) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hkdc (sq_nonneg _)
    have hvdc_le : c2 * (vDcOf y j) ^ 2 ≤ cV j * (vDcOf y j) ^ 2 :=
      mul_le_mul_of_nonneg_right hcv (sq_nonneg _)
    have hifilt_le : c2 * vec2SqNorm (iFiltOf y j) ≤
        (p.R j / 4) * vec2SqNorm (iFiltOf y j) :=
      mul_le_mul_of_nonneg_right hr4 (vec2SqNorm_nonneg _)
    have hvfilt_le : c2 * vec2SqNorm (vFiltOf y j) ≤
        (3 * p.G j / 4) * vec2SqNorm (vFiltOf y j) :=
      mul_le_mul_of_nonneg_right hg34 (vec2SqNorm_nonneg _)
    have higrid_le : c2 * vec2SqNorm (iGridOf y j) ≤
        (3 * p.Rg j / 4) * vec2SqNorm (iGridOf y j) :=
      mul_le_mul_of_nonneg_right hrg34 (vec2SqNorm_nonneg _)
    have homega_le : c2 * (omegaGOf y j) ^ 2 ≤ cW j * (omegaGOf y j) ^ 2 :=
      mul_le_mul_of_nonneg_right hcw (sq_nonneg _)
    have htm_le : c2 * (TmOf y j) ^ 2 ≤ (TmOf y j) ^ 2 / p.kappaG j := by
      rw [show (TmOf y j) ^ 2 / p.kappaG j = (1 / p.kappaG j) * (TmOf y j) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hkg (sq_nonneg _)
    linarith
  have hQ11_split :
      (∑ j : Fin n, (-(cS j * (s j) ^ 2 + cV j * (vDcOf y j) ^ 2 + cW j * (omegaGOf y j) ^ 2) +
        (p.R j / 2 + p.R j / 4) * vec2SqNorm (iFiltOf y j) +
        (p.G j / 4) * vec2SqNorm (vFiltOf y j) +
        (p.Rg j / 4) * vec2SqNorm (iGridOf y j))) -
      (∑ j : Fin n, p.R j * vec2SqNorm (iFiltOf y j)) -
      (∑ j : Fin n, p.G j * vec2SqNorm (vFiltOf y j)) -
      (∑ j : Fin n, p.Rg j * vec2SqNorm (iGridOf y j)) =
      -(∑ j : Fin n, (cS j * (s j) ^ 2 + cV j * (vDcOf y j) ^ 2 + cW j * (omegaGOf y j) ^ 2)) -
        (∑ j : Fin n, (p.R j / 4) * vec2SqNorm (iFiltOf y j)) -
        (∑ j : Fin n, (3 * p.G j / 4) * vec2SqNorm (vFiltOf y j)) -
        (∑ j : Fin n, (3 * p.Rg j / 4) * vec2SqNorm (iGridOf y j)) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Upper bound Eq. (17) for `lasalleDerivExpr p x` in terms of the quadratic
dissipation form in `(sin(δ̂ / 2), ŷ)` under `p.HasStabilityCond`. -/
theorem lasalleDerivExpr_le_neg_dissipation (hstab : p.HasStabilityCond) :
    ∃ (c1 c2 : ℝ), 0 < c1 ∧ 0 < c2 ∧
      ∀ x : FullState n m, p.lasalleDerivExpr x ≤
        -(c1 * ∑ j : Fin n, (Real.sin ((deltaOf x j - p.deltaR j) / 2)) ^ 2) -
          c2 * ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 := by
  obtain ⟨c1, c2, hc1, hc2, hquad⟩ := p.abstractDissipation_le hstab
  refine ⟨c1, c2, hc1, hc2, fun x ↦ ?_⟩
  exact hquad _ _ _ fun j ↦ p.vec2SqNorm_modVec_sub j (deltaOf x j)

/-- Corollary of `lasalleDerivExpr_le_neg_dissipation`: under `HasStabilityCond` and
`IsRegulated`, **every** equilibrium `p.vectorField x = 0` unconditionally lies in
`p.liftedEquilibriumSet`. -/
theorem mem_liftedEquilibriumSet_of_vectorField_eq_zero_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) {x : FullState n m}
    (hx : p.vectorField x = 0) :
    x ∈ p.liftedEquilibriumSet := by
  have hconst : HasDerivAt (fun _ : ℝ ↦ x) (p.vectorField x) 0 := by
    rw [hx]; exact hasDerivAt_const 0 x
  have hderiv := p.hasDerivAt_lasalleV_of_hasDerivAt hreg hconst
  have hzero_deriv : HasDerivAt (fun _ : ℝ ↦ p.lasalleV x) 0 0 := hasDerivAt_const 0 _
  have hle0 : p.lasalleDerivExpr x = 0 := hderiv.unique hzero_deriv
  obtain ⟨c1, c2, hc1, hc2, hdiss⟩ := p.lasalleDerivExpr_le_neg_dissipation hstab
  have hx_bound := hdiss x
  rw [hle0] at hx_bound
  have hsin_nonneg : 0 ≤ ∑ j : Fin n, (Real.sin ((deltaOf x j - p.deltaR j) / 2)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hnorm_zero : ‖nonAnglePart x - p.refNonAngleEq‖ = 0 := by
    have hsq : ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖nonAnglePart x - p.refNonAngleEq‖]
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hy_eq : nonAnglePart x = p.refNonAngleEq := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  have hsin_sum0 : ∑ j : Fin n, (Real.sin ((deltaOf x j - p.deltaR j) / 2)) ^ 2 = 0 := by
    have hle : c1 * ∑ j : Fin n, (Real.sin ((deltaOf x j - p.deltaR j) / 2)) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖nonAnglePart x - p.refNonAngleEq‖]
    exact le_antisymm ((mul_nonpos_iff.mp hle).elim
      (fun h ↦ h.2) (fun h ↦ absurd h.1 hc1.not_ge)) hsin_nonneg
  refine ⟨fun j ↦ ?_, hy_eq⟩
  have hj0 : (Real.sin ((deltaOf x j - p.deltaR j) / 2)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsin_sum0 j (Finset.mem_univ j)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (sq_eq_zero_iff.mp hj0)
  exact ⟨k, by linarith⟩

/-- `lasalleV x = 0` iff `deltaOf x j ≡ δ_{r, j} (mod 4π)` for all `j` and `y = y^\star`, i.e.,
`projectState x = desiredEquilibrium`. -/
theorem lasalleV_eq_zero_iff_projectState_eq {x : FullState n m} :
    p.lasalleV x = 0 ↔ projectState x = p.desiredEquilibrium := by
  rw [lasalleV_def, add_eq_zero_iff_of_nonneg (p.anglePotentialS_nonneg _) (p.energyH_nonneg _),
    ← projectState_liftedDesiredEquilibrium, projectState_eq_iff,
    nonAnglePart_liftedDesiredEquilibrium]
  constructor
  · rintro ⟨hS, hH⟩
    have hy : nonAnglePart x = p.refNonAngleEq := by
      obtain ⟨cH, hcH, hcH_le⟩ := p.exists_pos_mul_norm_sq_le_energyH
      have hsq : cH * ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 ≤ 0 := hH ▸ hcH_le _
      have hn0 : ‖nonAnglePart x - p.refNonAngleEq‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    refine ⟨hy, fun j ↦ ?_⟩
    rw [anglePotentialS_def, mul_eq_zero] at hS
    have hsum0 : ∑ i : Fin n, (2 / p.eta i) * (1 - Real.cos ((deltaOf x i - p.deltaR i) / 2)) =
        0 := hS.resolve_left (by norm_num)
    have hj0 : (2 / p.eta j) * (1 - Real.cos ((deltaOf x j - p.deltaR j) / 2)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (div_nonneg (by norm_num) (p.heta i).le)
          (sub_nonneg.mpr (Real.cos_le_one _))).mp hsum0 j (Finset.mem_univ j)
    have hcos : Real.cos ((deltaOf x j - p.deltaR j) / 2) = 1 := by
      have hsub0 := (mul_eq_zero.mp hj0).resolve_left (div_pos two_pos (p.heta j)).ne'
      linarith
    have hsin0 : Real.sin ((deltaOf x j - p.deltaR j) / 4) = 0 := by
      have harg : (deltaOf x j - p.deltaR j) / 2 = 2 * ((deltaOf x j - p.deltaR j) / 4) := by ring
      rw [harg, Real.cos_two_mul] at hcos
      have hcs := Real.cos_sq_add_sin_sq ((deltaOf x j - p.deltaR j) / 4)
      exact sq_eq_zero_iff.mp (by linarith)
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    refine ⟨k, ?_⟩
    rw [deltaOf_liftedDesiredEquilibrium]
    linarith
  · rintro ⟨hy, hδ⟩
    refine ⟨?_, ?_⟩
    · rw [anglePotentialS_def]
      convert mul_zero (2 : ℝ)
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      obtain ⟨k, hk⟩ := hδ j
      rw [deltaOf_liftedDesiredEquilibrium] at hk
      have harg : (deltaOf x j - p.deltaR j) / 2 = (k : ℝ) * (2 * Real.pi) := by linarith
      rw [harg, Real.cos_int_mul_two_pi]
      ring
    · rw [hy, sub_self]
      simp [energyH_def]

lemma lasalleV_liftedDesiredEquilibrium : p.lasalleV p.liftedDesiredEquilibrium = 0 :=
  p.lasalleV_eq_zero_iff_projectState_eq.mpr p.projectState_liftedDesiredEquilibrium

theorem lasalleV_pos_of_projectState_ne {x : FullState n m}
    (hne : projectState x ≠ p.desiredEquilibrium) : 0 < p.lasalleV x :=
  lt_of_le_of_ne (p.lasalleV_nonneg x)
    (fun h0 ↦ hne (p.lasalleV_eq_zero_iff_projectState_eq.mp h0.symm))

end ErrorDissipation

section SampleWitness

/-- Balanced non-synchronous two-grid example: the configuration `sampleTwoGridBalanced`
(`ω_r = (50, 60)`) satisfies the decentralized stability
certificates `HasStabilityCond` in addition to `IsRegulated`. -/
theorem sampleTwoGridBalanced_hasStabilityCond : sampleTwoGridBalanced.HasStabilityCond := by
  rw [hasStabilityCond_iff]
  intro j
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · have hD : sampleTwoGridBalanced.DMin 0 = 4231 / 3796 := by
      rw [DMin_def]
      simp only [vec2SqNorm_apply, iStar_apply, vStar_apply, iGridStar_apply,
        sampleTwoGridBalanced_refACVec_0, sampleTwoGridBalanced_L, sampleTwoGridBalanced_R,
        sampleTwoGridBalanced_C, sampleTwoGridBalanced_G, sampleTwoGridBalanced_Lg,
        sampleTwoGridBalanced_Rg]
      norm_num
    have hD_val : sampleTwoGridBalanced.D 0 = 30 := sampleTwoGridBalanced_D 0
    have hG : sampleTwoGridBalanced.gammaMin 0 = 176525276717 / 6659641664 := by
      rw [gammaMin_def, hD, hD_val]
      simp only [vec2SqNorm_apply, iStar_apply, sampleTwoGridBalanced_refACVec_0,
        sampleTwoGridBalanced_eta, sampleTwoGridBalanced_mu, sampleTwoGridBalanced_Gdc,
        sampleTwoGridBalanced_vDcR, sampleTwoGridBalanced_R]
      norm_num
    have hgam : sampleTwoGridBalanced.gamma 0 = 50 := by simp
    constructor <;> linarith
  · have hD : sampleTwoGridBalanced.DMin 1 = 32755 / 30414 := by
      rw [DMin_def]
      simp only [vec2SqNorm_apply, iStar_apply, vStar_apply, iGridStar_apply,
        sampleTwoGridBalanced_refACVec_1, sampleTwoGridBalanced_L, sampleTwoGridBalanced_R,
        sampleTwoGridBalanced_C, sampleTwoGridBalanced_G, sampleTwoGridBalanced_Lg,
        sampleTwoGridBalanced_Rg]
      norm_num
    have hD_val : sampleTwoGridBalanced.D 1 = 30 := sampleTwoGridBalanced_D 1
    have hG : sampleTwoGridBalanced.gammaMin 1 = 1056530147762 / 40131196965 := by
      rw [gammaMin_def, hD, hD_val]
      simp only [vec2SqNorm_apply, iStar_apply, sampleTwoGridBalanced_refACVec_1,
        sampleTwoGridBalanced_eta, sampleTwoGridBalanced_mu, sampleTwoGridBalanced_Gdc,
        sampleTwoGridBalanced_vDcR, sampleTwoGridBalanced_R]
      norm_num
    have hgam : sampleTwoGridBalanced.gamma 1 = 50 := by simp
    constructor <;> linarith

end SampleWitness

end HybridGrid

end Papers.arxiv_2203_12256
