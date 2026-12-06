module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.FirstOrderStability

/-!
# Second-Order Stabilized Exponential-SAV Scheme (`sESAV2`)

Formulation, unique solvability, unconditional modified-energy dissipation, and repaired discrete
maximum bound principle for the second-order stabilized exponential scalar auxiliary variable
(`sESAV2`) scheme for the two-dimensional periodic Allen–Cahn equation on $\Omega = (0, L)^2$,
following Ju–Li–Qiao (`arXiv:2203.06829v2`, Section 3.2).

The compiling disproof of the unamended 1D CFL condition on the 2D
periodic grid lives in `Papers/arxiv_2203_06829/SecondOrderErratum.lean`, and the uniform weight
bounds, discrete $H^2$ / time-difference stability (`sESAV2H2Bound`), and joint non-vacuity
witness live in `Papers/arxiv_2203_06829/SecondOrderStability.lean`.

## Main declarations

* **Second-order `sESAV2` scheme and unique solvability**:
  `IsSESAV2Step`, `isSESAV2Step_iff_var`,
  `sESAV2Step`, `sESAV2Step_fst`,
  `sESAV2Step_snd_fst`, `sESAV2Step_snd_snd`,
  `sESAV2Step_spec`, `sESAV2Step_eq`,
  `existsUnique_sESAV2Step`, `IsSESAV2Rollout`,
  `sESAV2Seq`, `sESAV2Seq_zero`,
  `sESAV2Seq_succ`, `sESAV2HatSeq`,
  `sESAV2HatSeq_def`, `isSESAV2Rollout_sESAV2Seq`,
  `isSESAV2Rollout_eq`, `existsUnique_isSESAV2Rollout`.
* **Modified-energy dissipation and auxiliary variable upper bounds**:
  `savModifiedEnergy_sub_of_isSESAV2Step`,
  `savModifiedEnergy_le_of_isSESAV2Step`,
  `savModifiedEnergy_antitone_of_isSESAV2Rollout`,
  `s_le_discreteAllenCahnEnergy_of_isSESAV2Rollout`,
  `sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout`.
* **Repaired discrete maximum bound principle**:
  `sESAV2TimeStepBound`, `sESAV2TimeStepBound_def`,
  `sESAV2TimeStepBound_pos`,
  `norm_uNext_le_of_isSESAV2Step_of_inv_dt_cond`,
  `norm_le_of_isSESAV2Rollout`,
  `norm_uHat_le_of_isSESAV2Rollout`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Section 3.2 (lines 1285–1350):
    `IsSESAV2Step`, `isSESAV2Step_iff_var`, `sESAV2Step`, `existsUnique_sESAV2Step`,
    `IsSESAV2Rollout`, `sESAV2Seq`, `existsUnique_isSESAV2Rollout`.
  * Theorem 3.4 (lines 1356–1389):
    `savModifiedEnergy_sub_of_isSESAV2Step`, `savModifiedEnergy_le_of_isSESAV2Step`,
    `savModifiedEnergy_antitone_of_isSESAV2Rollout`,
    `s_le_discreteAllenCahnEnergy_of_isSESAV2Rollout`,
    `sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout`.
  * Theorem 3.5, Eq. (3.36) (lines 1397–1439):
    `sESAV2TimeStepBound`, `norm_uNext_le_of_isSESAV2Step_of_inv_dt_cond`,
    `norm_le_of_isSESAV2Rollout`, `norm_uHat_le_of_isSESAV2Rollout`.

## Formalization Notes

In `sESAV_MBP_rev1.tex` line 1402, the CFL-type time-step condition for
the discrete maximum bound principle is stated with the 1D coefficient `τ ≤ (κ G^* / 2 + ε² / h²)⁻¹`
and line 1424 asserts `‖(2/τ - κ g) I + ε² Δ_h‖_∞ = 2/τ - κ g` under `2/τ - κ g ≥ 2 ε² / h²`.
On the two-dimensional periodic five-point mesh (`ZMod M × ZMod M`), diagonal entries of `Δ_h` are
`-4 / h²`, so nonnegativity of `c I + ε² Δ_h` requires `c ≥ 4 ε² / h²`, i.e.
`τ ≤ (κ G^* / 2 + 2 ε² / h²)⁻¹` (`sESAV2TimeStepBound`). See
`Papers/arxiv_2203_06829/SecondOrderErratum.lean` for the compiling disproof of the unamended 1D
bound on the 2D periodic grid.
-/
public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2203_06829

/-! ### 1. Second-Order `sESAV2` Scheme and Unique Solvability -/

section SESAV2Scheme

/-- One time step $(u^n, s^n) \mapsto (u^{n+1}, s^{n+1})$ of the second-order stabilized
exponential-SAV (`sESAV2`) scheme with half-step predictor $(\widehat{u}^{n+1/2},
\widehat{s}^{n+1/2})$:
1. Predictor step: `IsSESAV1Step L ε κ (τ / 2) M F f uCurr sCurr uHat sHat`.
2. Corrector state equation (`discreteMidpoint uNext uCurr`):
   $$\delta_t u^{n+1} = \varepsilon^2 \Delta_h u^{n+1/2}
     + \widehat{g} f(\widehat{u}^{n+1/2})
     - \kappa \widehat{g} (u^{n+1/2} - \widehat{u}^{n+1/2}).$$
3. Corrector scalar auxiliary update:
   $$\frac{s^{n+1} - s^n}{\tau}
     = -\widehat{g} \langle f(\widehat{u}^{n+1/2}), \delta_t u^{n+1} \rangle
     + \kappa \widehat{g} \langle u^{n+1/2} - \widehat{u}^{n+1/2}, \delta_t u^{n+1} \rangle,$$
where $\widehat{g} = g(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2})$. -/
structure IsSESAV2Step (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ)
    (uHat : ZMod M × ZMod M → ℝ) (sHat : ℝ)
    (uNext : ZMod M × ZMod M → ℝ) (sNext : ℝ) : Prop where
  /-- Half-step `sESAV1` predictor $(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2})$ from $(u^n, s^n)$
  with step size $\tau / 2$. -/
  predictor : IsSESAV1Step L ε κ (τ / 2) M F f uCurr sCurr uHat sHat
  /-- Crank–Nicolson phase-field update equation for $u^{n+1}$. -/
  eqU : discreteTimeDiff τ uNext uCurr =
    ε ^ 2 • discreteLaplacian L M (discreteMidpoint uNext uCurr) +
      savWeight L M F uHat sHat • (fun p ↦ f (uHat p)) -
      (κ * savWeight L M F uHat sHat) • (discreteMidpoint uNext uCurr - uHat)
  /-- Explicit scalar auxiliary variable update equation for $s^{n+1}$. -/
  eqS : (sNext - sCurr) / τ =
    -savWeight L M F uHat sHat *
        discreteInner L M (fun p ↦ f (uHat p)) (discreteTimeDiff τ uNext uCurr) +
      κ * savWeight L M F uHat sHat *
        discreteInner L M (discreteMidpoint uNext uCurr - uHat) (discreteTimeDiff τ uNext uCurr)

private lemma discreteLaplacian_midpoint_eq {L : ℝ} {M : ℕ} [NeZero M]
    (uNext uCurr : ZMod M × ZMod M → ℝ) :
    discreteLaplacian L M (discreteMidpoint uNext uCurr) =
      (1 / 2 : ℝ) • discreteLaplacian L M uNext + (1 / 2 : ℝ) • discreteLaplacian L M uCurr := by
  rw [discreteMidpoint_def, discreteLaplacian_smul, discreteLaplacian_add, smul_add]

/-- Equivalence between `IsSESAV2Step` and its linearly decoupled operator-vector form for any
$\tau > 0$:
1. Predictor step `IsSESAV1Step L ε κ (τ / 2) M F f uCurr sCurr uHat sHat`.
2. Linear system `[(2 / τ + κ gHat) I - ε² Δ_h] u^{n+1} = [(2 / τ - κ gHat) I + ε² Δ_h] u^n
   + 2 gHat (f(uHat) + κ uHat)`.
3. Explicit auxiliary update `s^{n+1} = s^n - gHat ⟨f(uHat) - κ (u^{n+1/2} - uHat), u^{n+1} - u^n⟩`,
where `gHat = savWeight L M F uHat sHat`. -/
theorem isSESAV2Step_iff_var {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uHat : ZMod M × ZMod M → ℝ} {sHat : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ} (hτ : 0 < τ) :
    IsSESAV2Step L ε κ τ M F f uCurr sCurr uHat sHat uNext sNext ↔
      IsSESAV1Step L ε κ (τ / 2) M F f uCurr sCurr uHat sHat ∧
      ((2 / τ + κ * savWeight L M F uHat sHat) •
          (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uNext =
        ((2 / τ - κ * savWeight L M F uHat sHat) •
            (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
          ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uCurr +
        (2 * savWeight L M F uHat sHat) • (fun p ↦ f (uHat p) + κ * uHat p) ∧
      sNext = sCurr - savWeight L M F uHat sHat *
        discreteInner L M
          ((fun p ↦ f (uHat p)) - κ • (discreteMidpoint uNext uCurr - uHat)) (uNext - uCurr) := by
  have hτ_ne : τ ≠ 0 := hτ.ne'
  let gHat := savWeight L M F uHat sHat
  have heqU : (discreteTimeDiff τ uNext uCurr =
        ε ^ 2 • discreteLaplacian L M (discreteMidpoint uNext uCurr) +
          gHat • (fun p ↦ f (uHat p)) -
          (κ * gHat) • (discreteMidpoint uNext uCurr - uHat)) ↔
      (((2 / τ + κ * gHat) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uNext =
        ((2 / τ - κ * gHat) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
            ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uCurr +
          (2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p)) := by
    rw [discreteTimeDiff_def, discreteLaplacian_midpoint_eq, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec, ← discreteLaplacian_def, ← discreteLaplacian_def]
    constructor <;> intro h <;> ext p <;> have hp := congrFun h p <;>
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, discreteMidpoint_apply,
        smul_eq_mul] at hp ⊢
    · have hmul : 2 * (τ⁻¹ * (uNext p - uCurr p)) =
          2 * (ε ^ 2 * (1 / 2 * discreteLaplacian L M uNext p +
            1 / 2 * discreteLaplacian L M uCurr p) +
          gHat * f (uHat p) - κ * gHat * ((uNext p + uCurr p) / 2 - uHat p)) :=
        congrArg (2 * ·) hp
      have hdiv : (2 / τ) * uNext p - (2 / τ) * uCurr p = 2 * (τ⁻¹ * (uNext p - uCurr p)) := by
        ring
      linarith
    · have hdiv : 2 * (τ⁻¹ * (uNext p - uCurr p)) = (2 / τ) * uNext p - (2 / τ) * uCurr p := by
        ring
      linarith
  have heqS : ((sNext - sCurr) / τ =
        -gHat * discreteInner L M (fun p ↦ f (uHat p)) (discreteTimeDiff τ uNext uCurr) +
          κ * gHat * discreteInner L M (discreteMidpoint uNext uCurr - uHat)
            (discreteTimeDiff τ uNext uCurr)) ↔
      (sNext = sCurr - gHat * discreteInner L M
        ((fun p ↦ f (uHat p)) - κ • (discreteMidpoint uNext uCurr - uHat)) (uNext - uCurr)) := by
    have hrhs_inner : discreteInner L M
          ((fun p ↦ f (uHat p)) - κ • (discreteMidpoint uNext uCurr - uHat)) (uNext - uCurr) =
        discreteInner L M (fun p ↦ f (uHat p)) (uNext - uCurr) -
          κ * discreteInner L M (discreteMidpoint uNext uCurr - uHat) (uNext - uCurr) := by
      rw [discreteInner_sub_left, discreteInner_smul_left]
    rw [discreteTimeDiff_def, discreteInner_smul_right, discreteInner_smul_right, hrhs_inner,
      div_eq_iff hτ_ne]
    constructor <;> intro h
    · have h1 : sNext - sCurr = -gHat * (discreteInner L M (fun p ↦ f (uHat p)) (uNext - uCurr) -
          κ * discreteInner L M (discreteMidpoint uNext uCurr - uHat) (uNext - uCurr)) := by
        calc sNext - sCurr = (-gHat * (τ⁻¹ * discreteInner L M (fun p ↦ f (uHat p))
                (uNext - uCurr)) + κ * gHat * (τ⁻¹ * discreteInner L M
                (discreteMidpoint uNext uCurr - uHat) (uNext - uCurr))) * τ := h
          _ = -gHat * ((τ⁻¹ * τ) * discreteInner L M (fun p ↦ f (uHat p)) (uNext - uCurr) -
                κ * ((τ⁻¹ * τ) * discreteInner L M (discreteMidpoint uNext uCurr - uHat)
                  (uNext - uCurr))) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hτ_ne, one_mul, one_mul]
      linarith
    · have h1 : sNext - sCurr = -gHat * (discreteInner L M (fun p ↦ f (uHat p)) (uNext - uCurr) -
          κ * discreteInner L M (discreteMidpoint uNext uCurr - uHat) (uNext - uCurr)) := by
        linarith
      calc sNext - sCurr = -gHat * (discreteInner L M (fun p ↦ f (uHat p)) (uNext - uCurr) -
            κ * discreteInner L M (discreteMidpoint uNext uCurr - uHat) (uNext - uCurr)) := h1
        _ = -gHat * ((τ⁻¹ * τ) * discreteInner L M (fun p ↦ f (uHat p)) (uNext - uCurr) -
            κ * ((τ⁻¹ * τ) * discreteInner L M (discreteMidpoint uNext uCurr - uHat)
              (uNext - uCurr))) := by rw [inv_mul_cancel₀ hτ_ne, one_mul, one_mul]
        _ = _ := by ring
  exact ⟨fun ⟨hp, hu, hs⟩ ↦ ⟨hp, heqU.mp hu, heqS.mp hs⟩,
    fun ⟨hp, hu, hs⟩ ↦ ⟨hp, heqU.mpr hu, heqS.mpr hs⟩⟩

/-- Canonical closed-form single step `((uHat, sHat), (uNext, sNext))` of the `sESAV2` scheme
computing the half-step predictor via `sESAV1Step` with step size `τ / 2` and inverting
`((2 / τ + κ gHat) I - ε² Δ_h)` for the Crank–Nicolson corrector. -/
@[expose]
noncomputable def sESAV2Step (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) :
    ((ZMod M × ZMod M → ℝ) × ℝ) × ((ZMod M × ZMod M → ℝ) × ℝ) :=
  let pred := sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr
  let uHat := pred.1
  let sHat := pred.2
  let gHat := savWeight L M F uHat sHat
  let A := (2 / τ + κ * gHat) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    ε ^ 2 • discreteLaplacianMatrix L M
  let rhs := ((2 / τ - κ * gHat) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
    ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uCurr +
    (2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p)
  let uNext := A⁻¹ *ᵥ rhs
  let sNext := sCurr - gHat * discreteInner L M
    ((fun p ↦ f (uHat p)) - κ • (discreteMidpoint uNext uCurr - uHat)) (uNext - uCurr)
  (pred, (uNext, sNext))

/-- Definitional unfolding of the predictor pair `(sESAV2Step ...).1`. -/
theorem sESAV2Step_fst (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) :
    (sESAV2Step L ε κ τ M F f uCurr sCurr).1 = sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr := rfl

/-- Definitional unfolding of the corrector state `(sESAV2Step ...).2.1`. -/
theorem sESAV2Step_snd_fst (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) :
    let uHat := (sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr).1
    let sHat := (sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr).2
    let gHat := savWeight L M F uHat sHat
    (sESAV2Step L ε κ τ M F f uCurr sCurr).2.1 =
      ((2 / τ + κ * gHat) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacianMatrix L M)⁻¹ *ᵥ
        (((2 / τ - κ * gHat) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
          ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uCurr +
          (2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p)) := rfl

/-- Definitional unfolding of the corrector auxiliary variable `(sESAV2Step ...).2.2`. -/
theorem sESAV2Step_snd_snd (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) :
    let pred := (sESAV2Step L ε κ τ M F f uCurr sCurr).1
    let uNext := (sESAV2Step L ε κ τ M F f uCurr sCurr).2.1
    (sESAV2Step L ε κ τ M F f uCurr sCurr).2.2 =
      sCurr - savWeight L M F pred.1 pred.2 *
        discreteInner L M ((fun p ↦ f (pred.1 p)) - κ • (discreteMidpoint uNext uCurr - pred.1))
          (uNext - uCurr) := rfl

/-- For $0 < L$, $0 \le \kappa$, and $0 < \tau$, `sESAV2Step` satisfies `IsSESAV2Step`. -/
theorem sESAV2Step_spec {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    let step := sESAV2Step L ε κ τ M F f uCurr sCurr
    IsSESAV2Step L ε κ τ M F f uCurr sCurr step.1.1 step.1.2 step.2.1 step.2.2 := by
  classical
  rw [isSESAV2Step_iff_var hτ]
  refine ⟨sESAV1Step_spec F f uCurr sCurr hL hκ (half_pos hτ), ?_, rfl⟩
  let uHat := (sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr).1
  let sHat := (sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr).2
  let gHat := savWeight L M F uHat sHat
  let a := 2 / τ + κ * gHat
  have ha : 0 < a := add_pos_of_pos_of_nonneg (div_pos zero_lt_two hτ)
    (mul_nonneg hκ (savWeight_pos L M F uHat sHat).le)
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    ε ^ 2 • discreteLaplacianMatrix L M
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha (sq_nonneg ε))
  rw [sESAV2Step_fst, sESAV2Step_snd_fst]
  change A *ᵥ (A⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]

/-- Uniqueness of the `sESAV2` step: for $0 < L$, $0 \le \kappa$, and $0 < \tau$, any tuple
`((uHat, sHat), (uNext, sNext))` satisfying `IsSESAV2Step` coincides with `sESAV2Step`. -/
theorem sESAV2Step_eq {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uHat : ZMod M × ZMod M → ℝ} {sHat : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hstep : IsSESAV2Step L ε κ τ M F f uCurr sCurr uHat sHat uNext sNext) :
    ((uHat, sHat), (uNext, sNext)) = sESAV2Step L ε κ τ M F f uCurr sCurr := by
  classical
  obtain ⟨hpred, hu, hs⟩ := (isSESAV2Step_iff_var hτ).mp hstep
  have hpred_eq : (uHat, sHat) = sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr :=
    sESAV1Step_eq hL hκ (half_pos hτ) hpred
  have huHat_eq : uHat = (sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr).1 :=
    congrArg Prod.fst hpred_eq
  have hsHat_eq : sHat = (sESAV1Step L ε κ (τ / 2) M F f uCurr sCurr).2 :=
    congrArg Prod.snd hpred_eq
  let a := 2 / τ + κ * savWeight L M F uHat sHat
  have ha : 0 < a := add_pos_of_pos_of_nonneg (div_pos zero_lt_two hτ)
    (mul_nonneg hκ (savWeight_pos L M F uHat sHat).le)
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    ε ^ 2 • discreteLaplacianMatrix L M
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha (sq_nonneg ε))
  have hu_eq : uNext = (sESAV2Step L ε κ τ M F f uCurr sCurr).2.1 := by
    rw [sESAV2Step_snd_fst, ← huHat_eq, ← hsHat_eq]
    change uNext = A⁻¹ *ᵥ _
    rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  ext1
  · exact hpred_eq.trans (sESAV2Step_fst L ε κ τ M F f uCurr sCurr).symm
  · ext1
    · exact hu_eq
    · rw [hs, sESAV2Step_snd_snd, sESAV2Step_fst, ← huHat_eq, ← hsHat_eq, ← hu_eq]

/-- **Unique solvability of `sESAV2`**: for any $0 < L$, $0 \le \kappa$, and $0 < \tau$, every
current state $(u^n, s^n)$ admits a unique predictor-corrector quadruple
`((uHat, sHat), (uNext, sNext))` satisfying `IsSESAV2Step`. -/
theorem existsUnique_sESAV2Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    ∃! next : ((ZMod M × ZMod M → ℝ) × ℝ) × ((ZMod M × ZMod M → ℝ) × ℝ),
      IsSESAV2Step L ε κ τ M F f uCurr sCurr next.1.1 next.1.2 next.2.1 next.2.2 :=
  ⟨sESAV2Step L ε κ τ M F f uCurr sCurr, sESAV2Step_spec F f uCurr sCurr hL hκ hτ,
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ sESAV2Step_eq hL hκ hτ h⟩

/-- Multi-step rollout `(u, s, uHat, sHat)` generated by the `sESAV2` scheme starting from
$u^0 = u_0$ and $s^0 = E_{1h}(u_0)$, where `(uHat n, sHat n)` is the half-step predictor from
`(u n, s n)`. -/
structure IsSESAV2Rollout (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ)
    (u : ℕ → ZMod M × ZMod M → ℝ) (s : ℕ → ℝ)
    (uHat : ℕ → ZMod M × ZMod M → ℝ) (sHat : ℕ → ℝ) : Prop where
  /-- Initial grid state $u^0 = u_0$. -/
  initU : u 0 = u0
  /-- Consistent auxiliary-variable initialization $s^0 = E_{1h}(u_0)$. -/
  initS : s 0 = discretePotentialEnergy L M F u0
  /-- Stepwise `sESAV2` recurrence for all $n \in \mathbb{N}$. -/
  step : ∀ n : ℕ, IsSESAV2Step L ε κ τ M F f (u n) (s n) (uHat n) (sHat n) (u (n + 1)) (s (n + 1))

/-- Canonical `sESAV2` state sequence $(u^n, s^n)$ defined recursively from `u0` via
`sESAV2Step`. -/
@[expose]
noncomputable def sESAV2Seq (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) : ℕ → (ZMod M × ZMod M → ℝ) × ℝ
  | 0 => (u0, discretePotentialEnergy L M F u0)
  | n + 1 => (sESAV2Step L ε κ τ M F f
      (sESAV2Seq L ε κ τ M F f u0 n).1 (sESAV2Seq L ε κ τ M F f u0 n).2).2

@[simp, grind =] theorem sESAV2Seq_zero (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) :
    sESAV2Seq L ε κ τ M F f u0 0 = (u0, discretePotentialEnergy L M F u0) := rfl

@[simp, grind =] theorem sESAV2Seq_succ (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (n : ℕ) :
    sESAV2Seq L ε κ τ M F f u0 (n + 1) = (sESAV2Step L ε κ τ M F f
      (sESAV2Seq L ε κ τ M F f u0 n).1 (sESAV2Seq L ε κ τ M F f u0 n).2).2 := rfl

/-- Canonical half-step predictor sequence $(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2})$ associated
with `sESAV2Seq`. -/
@[expose]
noncomputable def sESAV2HatSeq (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (n : ℕ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  sESAV1Step L ε κ (τ / 2) M F f (sESAV2Seq L ε κ τ M F f u0 n).1
    (sESAV2Seq L ε κ τ M F f u0 n).2

/-- Definitional unfolding of `sESAV2HatSeq`. -/
theorem sESAV2HatSeq_def (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (n : ℕ) :
    sESAV2HatSeq L ε κ τ M F f u0 n = sESAV1Step L ε κ (τ / 2) M F f
      (sESAV2Seq L ε κ τ M F f u0 n).1 (sESAV2Seq L ε κ τ M F f u0 n).2 := rfl

/-- For $0 < L$, $0 \le \kappa$, and $0 < \tau$, `(sESAV2Seq, sESAV2HatSeq)` forms an
`IsSESAV2Rollout`. -/
theorem isSESAV2Rollout_sESAV2Seq {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    IsSESAV2Rollout L ε κ τ M F f u0
      (fun n ↦ (sESAV2Seq L ε κ τ M F f u0 n).1) (fun n ↦ (sESAV2Seq L ε κ τ M F f u0 n).2)
      (fun n ↦ (sESAV2HatSeq L ε κ τ M F f u0 n).1)
      (fun n ↦ (sESAV2HatSeq L ε κ τ M F f u0 n).2) := by
  refine ⟨rfl, rfl, fun n ↦ ?_⟩
  have hsp := sESAV2Step_spec (L := L) (ε := ε) (κ := κ) (τ := τ) F f
    (sESAV2Seq L ε κ τ M F f u0 n).1 (sESAV2Seq L ε κ τ M F f u0 n).2 hL hκ hτ
  simpa only [sESAV2Step_fst, sESAV2HatSeq_def, sESAV2Seq_succ] using hsp

/-- Uniqueness of `IsSESAV2Rollout` for $0 < L$, $0 \le \kappa$, and $0 < \tau$. -/
theorem isSESAV2Rollout_eq {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat) (n : ℕ) :
    (u n, s n) = sESAV2Seq L ε κ τ M F f u0 n ∧
      (uHat n, sHat n) = sESAV2HatSeq L ε κ τ M F f u0 n := by
  have hmain : ∀ k : ℕ, (u k, s k) = sESAV2Seq L ε κ τ M F f u0 k := fun k ↦ by
    induction k with
    | zero => simp [hroll.initU, hroll.initS]
    | succ k ih =>
      have hst := hroll.step k
      rw [show u k = (sESAV2Seq L ε κ τ M F f u0 k).1 from congrArg Prod.fst ih,
        show s k = (sESAV2Seq L ε κ τ M F f u0 k).2 from congrArg Prod.snd ih] at hst
      exact congrArg Prod.snd (sESAV2Step_eq hL hκ hτ hst)
  refine ⟨hmain n, ?_⟩
  have hst := hroll.step n
  rw [show u n = (sESAV2Seq L ε κ τ M F f u0 n).1 from congrArg Prod.fst (hmain n),
    show s n = (sESAV2Seq L ε κ τ M F f u0 n).2 from congrArg Prod.snd (hmain n)] at hst
  exact ((congrArg Prod.fst (sESAV2Step_eq hL hκ hτ hst)).trans
    (sESAV2Step_fst L ε κ τ M F f _ _)).trans (sESAV2HatSeq_def L ε κ τ M F f u0 n).symm

/-- **Existence and uniqueness of the `sESAV2` rollout** from any initial grid state `u0` when
$0 < L$, $0 \le \kappa$, and $0 < \tau$. -/
theorem existsUnique_isSESAV2Rollout {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    ∃! seq : ((ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ)) ×
        ((ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ)),
      IsSESAV2Rollout L ε κ τ M F f u0 seq.1.1 seq.1.2 seq.2.1 seq.2.2 := by
  refine ⟨((fun n ↦ (sESAV2Seq L ε κ τ M F f u0 n).1, fun n ↦ (sESAV2Seq L ε κ τ M F f u0 n).2),
      (fun n ↦ (sESAV2HatSeq L ε κ τ M F f u0 n).1,
        fun n ↦ (sESAV2HatSeq L ε κ τ M F f u0 n).2)),
    isSESAV2Rollout_sESAV2Seq F f u0 hL hκ hτ, fun ⟨⟨u, s⟩, ⟨uHat, sHat⟩⟩ hroll ↦ ?_⟩
  have heq := fun n ↦ isSESAV2Rollout_eq hL hκ hτ hroll n
  exact Prod.ext
    (Prod.ext (funext fun n ↦ congrArg Prod.fst (heq n).1)
      (funext fun n ↦ congrArg Prod.snd (heq n).1))
    (Prod.ext (funext fun n ↦ congrArg Prod.fst (heq n).2)
      (funext fun n ↦ congrArg Prod.snd (heq n).2))

end SESAV2Scheme

/-! ### 2. Energy Dissipation Law and Auxiliary Variable Bounds -/

section EnergyDissipation

/-- **Exact single-step modified-energy dissipation identity for `sESAV2`**: for any $\tau > 0$,
$$\widehat{E}_h(u^{n+1}, s^{n+1}) - \widehat{E}_h(u^n, s^n)
  = -\tau^{-1} \|u^{n+1} - u^n\|^2.$$ -/
theorem savModifiedEnergy_sub_of_isSESAV2Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uHat : ZMod M × ZMod M → ℝ} {sHat : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ} (hτ : 0 < τ)
    (hstep : IsSESAV2Step L ε κ τ M F f uCurr sCurr uHat sHat uNext sNext) :
    savModifiedEnergy L M ε uNext sNext - savModifiedEnergy L M ε uCurr sCurr =
      -τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 := by
  obtain ⟨_, _, hs⟩ := (isSESAV2Step_iff_var hτ).mp hstep
  have hinner := congrArg (fun v ↦ discreteInner L M v (uNext - uCurr)) hstep.eqU
  rw [discreteTimeDiff_def, discreteInner_smul_left, discreteInner_self_eq_sq,
    discreteInner_sub_left, discreteInner_add_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left,
    discreteInner_discreteLaplacian_midpoint_sub] at hinner
  rw [discreteInner_sub_left, discreteInner_smul_left] at hs
  rw [savModifiedEnergy_def, savModifiedEnergy_def, hs]
  linarith

/-- **Unconditional modified-energy dissipation of `sESAV2` (single step)**: for any $\tau > 0$,
$\widehat{E}_h(u^{n+1}, s^{n+1}) \le \widehat{E}_h(u^n, s^n)$. -/
theorem savModifiedEnergy_le_of_isSESAV2Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uHat : ZMod M × ZMod M → ℝ} {sHat : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ} (hτ : 0 < τ)
    (hstep : IsSESAV2Step L ε κ τ M F f uCurr sCurr uHat sHat uNext sNext) :
    savModifiedEnergy L M ε uNext sNext ≤ savModifiedEnergy L M ε uCurr sCurr := by
  have hsub := savModifiedEnergy_sub_of_isSESAV2Step hτ hstep
  linarith [mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg (discreteL2Norm L M (uNext - uCurr)))]

/-- **Unconditional modified-energy dissipation along any `sESAV2` rollout**: for any $\tau > 0$,
$n \mapsto \widehat{E}_h(u^n, s^n)$ is antitone on $\mathbb{N}$. -/
theorem savModifiedEnergy_antitone_of_isSESAV2Rollout {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ} (hτ : 0 < τ)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat) :
    Antitone (fun n ↦ savModifiedEnergy L M ε (u n) (s n)) :=
  antitone_nat_of_succ_le fun n ↦ savModifiedEnergy_le_of_isSESAV2Step hτ (hroll.step n)

/-- **Uniform upper bound on the corrector auxiliary variable $s^n$**: for any $\tau > 0$,
every `sESAV2` rollout satisfies $s^n \le E_h(u_0)$ for all $n \in \mathbb{N}$. -/
theorem s_le_discreteAllenCahnEnergy_of_isSESAV2Rollout {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ} (hτ : 0 < τ)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat) (n : ℕ) :
    s n ≤ discreteAllenCahnEnergy L M ε F u0 := by
  have hanti : savModifiedEnergy L M ε (u n) (s n) ≤ savModifiedEnergy L M ε (u 0) (s 0) :=
    savModifiedEnergy_antitone_of_isSESAV2Rollout hτ hroll (Nat.zero_le n)
  rw [hroll.initU, hroll.initS, savModifiedEnergy_discretePotentialEnergy] at hanti
  exact (le_savModifiedEnergy L M ε (u n) (s n)).trans hanti

/-- **Uniform upper bound on the predictor auxiliary variable $\widehat{s}^{n+1/2}$**: for any
$\kappa \ge 0$ and $\tau > 0$, every `sESAV2` rollout satisfies $\widehat{s}^{n+1/2} \le E_h(u_0)$
for all $n \in \mathbb{N}$. -/
theorem sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat) (n : ℕ) :
    sHat n ≤ discreteAllenCahnEnergy L M ε F u0 := by
  have hpred : savModifiedEnergy L M ε (uHat n) (sHat n) ≤
      savModifiedEnergy L M ε (u n) (s n) :=
    savModifiedEnergy_le_of_isSESAV1Step hκ (half_pos hτ) (hroll.step n).predictor
  have hanti : savModifiedEnergy L M ε (u n) (s n) ≤ savModifiedEnergy L M ε (u 0) (s 0) :=
    savModifiedEnergy_antitone_of_isSESAV2Rollout hτ hroll (Nat.zero_le n)
  rw [hroll.initU, hroll.initS, savModifiedEnergy_discretePotentialEnergy] at hanti
  exact (le_savModifiedEnergy L M ε (uHat n) (sHat n)).trans (hpred.trans hanti)

end EnergyDissipation

/-! ### 3. Repaired Discrete Maximum Bound Principle -/

section DiscreteMBP
/-- Repaired sharp CFL-type time-step threshold for the discrete maximum bound principle of
`sESAV2` on the two-dimensional five-point periodic mesh:
$$\tau_{\mathrm{MBP}} = \left(\frac{\kappa G^*}{2} + \frac{2 \varepsilon^2}{h^2}\right)^{-1}.$$ -/
@[expose]
noncomputable def sESAV2TimeStepBound (L ε β κ : ℝ) (M : ℕ) (F : ℝ → ℝ)
    (uInit : ℝ × ℝ → ℝ) : ℝ :=
  (κ * savWeightUpperBound L ε β F uInit / 2 + 2 * ε ^ 2 / (meshStep L M) ^ 2)⁻¹

/-- Definitional unfolding of `sESAV2TimeStepBound`. -/
theorem sESAV2TimeStepBound_def (L ε β κ : ℝ) (M : ℕ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    sESAV2TimeStepBound L ε β κ M F uInit =
      (κ * savWeightUpperBound L ε β F uInit / 2 + 2 * ε ^ 2 / (meshStep L M) ^ 2)⁻¹ := rfl

/-- Strict positivity $0 < \mathrm{sESAV2TimeStepBound}$ whenever $0 < L$, $0 < \varepsilon$,
$0 \le \kappa$, and `[NeZero M]`. -/
theorem sESAV2TimeStepBound_pos {L ε β κ : ℝ} {M : ℕ} [NeZero M] (F : ℝ → ℝ)
    (uInit : ℝ × ℝ → ℝ) (hL : 0 < L) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    0 < sESAV2TimeStepBound L ε β κ M F uInit := by
  rw [sESAV2TimeStepBound_def]
  have hh : 0 < meshStep L M := meshStep_pos hL
  have h1 : 0 ≤ κ * savWeightUpperBound L ε β F uInit / 2 :=
    div_nonneg (mul_nonneg hκ (savWeightUpperBound_pos L ε β F uInit).le) zero_le_two
  have h2 : 0 < 2 * ε ^ 2 / (meshStep L M) ^ 2 := by positivity
  exact inv_pos.mpr (add_pos_of_nonneg_of_pos h1 h2)

/-- **Single-step discrete MBP for `sESAV2`**: if $0 < L$, $0 \le \kappa$, $0 < \tau$, $f$
satisfies $f(\beta) \le 0 \le f(-\beta)$ and is $C^1$ at every point of $[-\beta, \beta]$ with
$\|f'\|_{C[-\beta, \beta]} \le \kappa$, $2 / \tau - \kappa \widehat{g} \ge 4 \varepsilon^2 / h^2$,
$\|u^n\|_\infty \le \beta$, and $\|\widehat{u}^{n+1/2}\|_\infty \le \beta$, then
$\|u^{n+1}\|_\infty \le \beta$. -/
theorem norm_uNext_le_of_isSESAV2Step_of_inv_dt_cond
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uHat : ZMod M × ZMod M → ℝ} {sHat : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ_f : derivSupNorm β f ≤ κ)
    (hstab : 4 * ε ^ 2 / (meshStep L M) ^ 2 ≤ 2 / τ - κ * savWeight L M F uHat sHat)
    (huCurr : ‖uCurr‖ ≤ β) (huHat : ‖uHat‖ ≤ β)
    (hstep : IsSESAV2Step L ε κ τ M F f uCurr sCurr uHat sHat uNext sNext) :
    ‖uNext‖ ≤ β := by
  classical
  obtain ⟨_, hu_var, _⟩ := (isSESAV2Step_iff_var hτ).mp hstep
  let gHat := savWeight L M F uHat sHat
  have hgHat : 0 < gHat := savWeight_pos L M F uHat sHat
  let a := 2 / τ + κ * gHat
  have ha : 0 < a := add_pos_of_pos_of_nonneg (div_pos zero_lt_two hτ) (mul_nonneg hκ hgHat.le)
  let c := 2 / τ - κ * gHat
  have hc_ge : 4 * ε ^ 2 / (meshStep L M) ^ 2 ≤ c := hstab
  have hc0 : 0 ≤ c := (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg ε))
    (sq_nonneg _)).trans hc_ge
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    ε ^ 2 • discreteLaplacianMatrix L M
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha (sq_nonneg ε))
  let Q := c • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
    ε ^ 2 • discreteLaplacianMatrix L M
  let rhs := Q *ᵥ uCurr + (2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p)
  have huNext_eq : uNext = A⁻¹ *ᵥ rhs := by
    change uNext = A⁻¹ *ᵥ (Q *ᵥ uCurr + (2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p))
    rw [← hu_var, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  have hQ_norm : ‖Q‖ = c := norm_smul_one_add_sq_smul_discreteLaplacianMatrix_eq hc_ge
  have hQu_norm : ‖Q *ᵥ uCurr‖ ≤ c * β := by
    have hmul := Matrix.linfty_opNorm_mulVec Q uCurr
    rw [hQ_norm] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left huCurr hc0)
  have hnl_norm : ‖(2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p)‖ ≤ (2 * κ * gHat) * β := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos zero_lt_two hgHat)]
    have hpt : ‖fun p : ZMod M × ZMod M ↦ f (uHat p) + κ * uHat p‖ ≤ κ * β :=
      norm_grid_le_iff.mpr fun p ↦ abs_reaction_add_smul_le hmbp hf_reg hκ_f
        (abs_le.mp ((abs_apply_le_norm uHat p).trans huHat))
    exact (mul_le_mul_of_nonneg_left hpt (by positivity)).trans_eq (by ring)
  have hrhs_norm : ‖rhs‖ ≤ a * β := by
    calc ‖rhs‖ ≤ ‖Q *ᵥ uCurr‖ + ‖(2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p)‖ :=
          norm_add_le _ _
      _ ≤ c * β + (2 * κ * gHat) * β := add_le_add hQu_norm hnl_norm
      _ = a * β := by dsimp only [a, c]; ring
  rw [huNext_eq]
  calc ‖A⁻¹ *ᵥ rhs‖ ≤ a⁻¹ * ‖rhs‖ :=
        norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_mulVec_le hL ha (sq_nonneg ε) rhs
    _ ≤ a⁻¹ * (a * β) := mul_le_mul_of_nonneg_left hrhs_norm (inv_nonneg.mpr ha.le)
    _ = β := inv_mul_cancel_left₀ ha.ne' β

private lemma sESAV2_rollout_mbp_both
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat) :
    ∀ n : ℕ, ‖u n‖ ≤ β ∧ ‖uHat n‖ ≤ β := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have happrox := (satisfiesInitMeshApprox_of_meshStep_le hL huInit hper
    (contDiff_comp_of_contDiffAt_Icc (huInit.of_le (by norm_cast)) hInit_bound hF_reg) hM).1
  have hu0 : ‖gridRestrict L M uInit‖ ≤ β :=
    norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint L M p)
  have hrec : ∀ n : ℕ, ‖u n‖ ≤ β := fun n ↦ by
    induction n with
    | zero => rwa [hroll.initU]
    | succ n ih =>
      have huHat_n : ‖uHat n‖ ≤ β :=
        norm_uNext_le_of_isSESAV1Step hL (half_pos hτ) hmbp hf_reg hκ ih (hroll.step n).predictor
      have hsHat_n := sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hκ0 hτ hroll n
      have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (uHat n) := by
        rw [potentialLowerBound_def]
        exact discretePotentialEnergy_ge_neg hF_cont huHat_n
      have hgHat_le : savWeight L M F (uHat n) (sHat n) ≤ savWeightUpperBound L ε β F uInit := by
        rw [savWeight_eq_exp_sub, savWeightUpperBound_def]
        exact Real.exp_le_exp.mpr (by linarith)
      have h2τ_ge : κ * savWeightUpperBound L ε β F uInit + 4 * ε ^ 2 / (meshStep L M) ^ 2 ≤
          2 / τ := by
        rw [sESAV2TimeStepBound_def] at hdt
        have hinv_le := inv_anti₀ hτ hdt
        rw [inv_inv] at hinv_le
        have h2mul : 2 * (κ * savWeightUpperBound L ε β F uInit / 2 +
            2 * ε ^ 2 / (meshStep L M) ^ 2) ≤ 2 * τ⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le zero_le_two
        have hlhs : 2 * (κ * savWeightUpperBound L ε β F uInit / 2 +
            2 * ε ^ 2 / (meshStep L M) ^ 2) =
            κ * savWeightUpperBound L ε β F uInit + 4 * ε ^ 2 / (meshStep L M) ^ 2 := by ring
        have hrhs : 2 * τ⁻¹ = 2 / τ := by ring
        linarith
      have hstab : 4 * ε ^ 2 / (meshStep L M) ^ 2 ≤
          2 / τ - κ * savWeight L M F (uHat n) (sHat n) := by
        have hkg : κ * savWeight L M F (uHat n) (sHat n) ≤
            κ * savWeightUpperBound L ε β F uInit := mul_le_mul_of_nonneg_left hgHat_le hκ0
        linarith
      exact norm_uNext_le_of_isSESAV2Step_of_inv_dt_cond hL hκ0 hτ hmbp hf_reg hκ hstab ih
        huHat_n (hroll.step n)
  exact fun n ↦ ⟨hrec n, norm_uNext_le_of_isSESAV1Step hL (half_pos hτ) hmbp hf_reg hκ (hrec n)
    (hroll.step n).predictor⟩

/-- **Repaired discrete maximum bound principle for `sESAV2` (state iterates)**: under
$0 < L$, $0 < \tau$, $u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$ $L$-periodic with
$|u_{\mathrm{init}}| \le \beta$, $F$ $C^2$ at every point of $[-\beta, \beta]$, $f$ satisfying
$f(\beta) \le 0 \le f(-\beta)$ and $C^1$ at every point of $[-\beta, \beta]$,
$\|f'\|_{C[-\beta, \beta]} \le \kappa$,
$\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$,
and the repaired 2D CFL bound $\tau \le \mathrm{sESAV2TimeStepBound}(L, \varepsilon, \beta,
\kappa, M, F, u_{\mathrm{init}})$, every iterate satisfies $\|u^n\|_\infty \le \beta$. -/
theorem norm_le_of_isSESAV2Rollout
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat) (n : ℕ) :
    ‖u n‖ ≤ β :=
  (sESAV2_rollout_mbp_both hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n).1

/-- **Repaired discrete maximum bound principle for `sESAV2` (predictor iterates)**: under the
hypotheses of `norm_le_of_isSESAV2Rollout`, every half-step predictor satisfies
$\|\widehat{u}^{n+1/2}\|_\infty \le \beta$. -/
theorem norm_uHat_le_of_isSESAV2Rollout
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hdt : τ ≤ sESAV2TimeStepBound L ε β κ M F uInit)
    (hroll : IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat) (n : ℕ) :
    ‖uHat n‖ ≤ β :=
  (sESAV2_rollout_mbp_both hL hτ huInit hper hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n).2

end DiscreteMBP

end Papers.arxiv_2203_06829
