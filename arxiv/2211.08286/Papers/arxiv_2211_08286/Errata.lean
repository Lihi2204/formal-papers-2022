module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Sun, "U-duality and Courant Algebroid
   in Exceptional Field Theory", arXiv:2211.08286 (v2), https://arxiv.org/abs/2211.08286.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08286.SL5FieldTransformation
public import Papers.arxiv_2211_08286.SO55FieldTransformation
public import Papers.arxiv_2211_08286.HigherExceptionalTheories

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies (`arXiv:2211.08286v2`)

Machine-checked counterexamples on genuine positive-definite metrics, invertible vielbeins,
and valid `SL(5)` transformations satisfying all standing assumptions of Rui Sun, *U-duality and
Courant Algebroid in Exceptional Field Theory* (`arXiv:2211.08286v2`):

1. **Section 4 generalized vielbein `(5, 5)` entry (eq. `(4.8)`)**: `sl5VielbeinPrinted` prints
   `(√(det e))⁻¹` instead of `√(det e)` in `(5, 5)`; on `e = 2 • 1`, `E_prᵀ * E_pr = m` and
   `E_pr * E_invᵀ = 1` both fail at `(5, 5)`.
2. **Section 4.1 general `SL(5)` field transformation (eqs. `(4.15)–(4.25)`)**: printed
   `|g̃|⁻¹/² g̃ = ...` and `W = |g|⁻¹/² γᵀ σ` omit `W̃ W̃ᵀ` and `exp ((φ̃ - φ) / 2)`.
3. **Section 4.2 Frame I `W` formula (eq. `(4.28)`)**: printed `W = aᵀ g V` omits `d` (and
   `exp (-φ / 2)` in `(1, 2)`); on `a = 2⁻¹ • 1`, `d = 16`, `det U = 1`, `2⁻¹ ≠ 8`.
4. **Section 4.2 Frame I (`U = 1`) dilaton and metric (eq. `(4.30)`)**: on `g = 1`,
   `V = ![1, 0, 0, 0]`, neither `φ̃ = φ` nor any isotropic scaling `g̃ = c • g` matches
   `sl5GeomLittleMetric g V φ`.
5. **Section 4.2 Frame I trivector (eq. `(4.31)`)**: printed `Ω^{ijk} = (1 + V)⁻¹ g^{im} g^{jn}`
   `g^{jp} C_{mnp}` repeats index `j`, collapsing identically to `0` on diagonal `g` (`0 ≠ 1 / 3`).
6. **Section 4.2 Frame II (`U_{V-W}` and `NGeometric`, eqs. `(4.36)` and `(4.39)`)**: on
   `g = 4 • 1`, `V = W = ![1, 0, 0, 0]`, `φ = 0`, `M (inr 0, inr 0) = 1 / 4 ≠ 4`,
   `M (inl 0, inl 0) = 289 / 4 ≠ -11 / 4`, and no `(g̃, W̃)` with `g̃.PosDef` fits eq. `(4.39)`.
7. **Section 5 inverse `SO(5,5)` generalized metric (eq. `(5.12)`)**: on `g = 2 • 1`
   (`det g = 32 ≠ 1`), both at `C = 0` and at `C_{ijk} = ε_{ijk34}`, omitting `det g` in `(16, 16)`
   breaks `M * M_printed = 1`.
8. **Table 1 / Section 6.1 `d = 6` bundle dimension and eq. `(6.2)`**: Table 1 (`d = 6`) prints
   `T ⊕ Λ²T* ⊕ Λ⁵T* ⊕ Λ⁶T` (`dim = 28 ≠ 27 = card E6Index`), and eq. `(6.2)` prints `1 / 6` for
   the 6D dual scalar instead of `1 / 6!` (`120 ≠ 1`).
9. **Section 6.2 `E₇` generalized vielbein (eq. `(6.4)`)**: omitting `(det e)⁻¹` from block `(3, 4)`
   breaks `E * Ω * Eᵀ = c • Ω` off-diagonally at `e = 2 • 1`, `C_{ijk} = ε_{ijk3456}`.

## Main declarations

- `Papers.«arxiv-2211.08286».sl5VielbeinPrinted`, `sl5VielbeinPrinted_counterexample`
- `Papers.«arxiv-2211.08286».sl5GeneralBlock11Printed`, `sl5GeneralTransform_printed_counterexample`
- `Papers.«arxiv-2211.08286».sl5FrameI_W_printed_counterexample`
- `Papers.«arxiv-2211.08286».sl5FrameI_constPhi_impossible`, `sl5FrameI_isotropic_impossible`
- `Papers.«arxiv-2211.08286».sl5FrameITrivector`, `sl5FrameITrivectorPrinted`,
  `sl5FrameITrivector_counterexample`
- `Papers.«arxiv-2211.08286».sl5FrameII_counterexample`, `sl5FrameIIPrintedNG`,
  `sl5FrameII_NGeometric_counterexample`
- `Papers.«arxiv-2211.08286».so55GenMetricInvPrinted_zeroFlux_counterexample`,
  `so55GenMetricInvPrinted_nonzeroFlux_counterexample`
- `Papers.«arxiv-2211.08286».tableOneFiberDimPrinted`, `tableOne_d6_fiberDim_discrepancy`,
  `e6DualScalarPaper_counterexample`
- `Papers.«arxiv-2211.08286».e7VielbeinPrinted`, `e7VielbeinPrinted_counterexample`

## Source correspondence

- `main-M.tex`, lines 201, 600–608, 662–711, 740–760, 786–817,
  944–957, 1146, 1163–1168, 1187–1204.

## Formalization notes

- Verified discrepancies summarized above and detailed in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08286

open Matrix BigOperators Finset

private lemma posDef_const_diag {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [show c • (1 : Matrix (Fin d) (Fin d) ℝ) = diagonal fun _ ↦ c by
    ext i j; by_cases h : i = j <;> simp [h]]
  exact posDef_diagonal_of_pos fun _ ↦ hc

/-! ### 1. Section 4 Generalized Vielbein `(5, 5)` Entry -/

/-- Printed `SL(5)` generalized vielbein on `Fin 4 ⊕ Fin 1` with `(√(det e))⁻¹` in the `(5, 5)`
slot. -/
def sl5VielbeinPrinted (e : Matrix (Fin 4) (Fin 4) ℝ) (V W : Fin 4 → ℝ) (phi : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  Real.exp (-phi / 4) • fromBlocks
    ((Real.sqrt e.det)⁻¹ • (e + replicateCol (Fin 1) (e *ᵥ V) * replicateRow (Fin 1) W))
    (Real.sqrt e.det • replicateCol (Fin 1) (e *ᵥ V))
    ((Real.sqrt e.det)⁻¹ • replicateRow (Fin 1) W)
    ((Real.sqrt e.det)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- On the genuine invertible vielbein `e = (2 : ℝ) • 1` (`det e = 16 > 0`), `g = eᵀ * e = 4 • 1`
(`g.PosDef`), `V = 0`, `W = 0`, `phi = 0`, `sl5VielbeinPrinted` fails both `Eᵀ * E = m` and
`E * E_invᵀ = 1` at the `(5, 5)` entry (`1 / 16` vs. `16` and `1`). -/
theorem sl5VielbeinPrinted_counterexample :
    let e : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • 1
    let g := eᵀ * e
    let Epr := sl5VielbeinPrinted e 0 0 0
    let Einv := sl5VielbeinInv e 0 0 0
    0 < e.det ∧ g.PosDef ∧
      (Eprᵀ * Epr) (Sum.inr 0) (Sum.inr 0) = (16⁻¹ : ℝ) ∧
      sl5LittleMetric g 0 0 0 (Sum.inr 0) (Sum.inr 0) = 16 ∧
      Eprᵀ * Epr ≠ sl5LittleMetric g 0 0 0 ∧
      (Epr * Einvᵀ) (Sum.inr 0) (Sum.inr 0) = (16⁻¹ : ℝ) ∧
      Epr * Einvᵀ ≠ 1 := by
  let e : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • 1
  have he_det : e.det = 16 := by simp [e]; norm_num
  have he_pos : 0 < e.det := by rw [he_det]; norm_num
  have hg_eq : eᵀ * e = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; by_cases h : i = j <;> simp [e, h]; norm_num
  have hg_pos : (eᵀ * e).PosDef := by rw [hg_eq]; exact posDef_const_diag (by norm_num)
  have hg_det : (eᵀ * e).det = 256 := by rw [hg_eq]; simp; norm_num
  have hsqrt_e : Real.sqrt e.det = 4 := by
    rw [he_det, show (16 : ℝ) = 4 * 4 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hsqrt_g : Real.sqrt (eᵀ * e).det = 16 := by
    rw [hg_det, show (256 : ℝ) = 16 * 16 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hEE : ((sl5VielbeinPrinted e 0 0 0)ᵀ * sl5VielbeinPrinted e 0 0 0) (Sum.inr 0) (Sum.inr 0) =
      (16⁻¹ : ℝ) := by
    simp [sl5VielbeinPrinted, hsqrt_e, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  have hm : sl5LittleMetric (eᵀ * e) 0 0 0 (Sum.inr 0) (Sum.inr 0) = 16 := by
    rw [sl5LittleMetric_def, hsqrt_g]; simp
  have hEinv : (sl5VielbeinPrinted e 0 0 0 * (sl5VielbeinInv e 0 0 0)ᵀ)
      (Sum.inr 0) (Sum.inr 0) = (16⁻¹ : ℝ) := by
    rw [sl5VielbeinInv_def]
    simp [sl5VielbeinPrinted, hsqrt_e, Matrix.mul_apply, Fintype.sum_sum_type]
    norm_num
  refine ⟨he_pos, hg_pos, hEE, hm, ?_, hEinv, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
    rw [hEE, hm] at h0; norm_num at h0
  · intro h
    have h0 := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
    rw [hEinv] at h0; simp at h0

/-! ### 2. Section 4.2 Frame I (`U = 1`) Counterexamples -/

/-- On `g = 1` (`g.PosDef`) and `V = ![1, 0, 0, 0]` (dual to `C_{123} = 1`), holding `phi` fixed
makes it impossible for any positive-definite `4 × 4` metric `g_tilde` and covector `W_tilde` to
satisfy `sl5NonGeomLittleMetric g_tilde W_tilde phi = sl5GeomLittleMetric g V phi`. -/
theorem sl5FrameI_constPhi_impossible (phi : ℝ) :
    let g : Matrix (Fin 4) (Fin 4) ℝ := 1
    let C : Fin 4 → Fin 4 → Fin 4 → ℝ := fun j k l ↦ leviCivita ![0, j, k, l]
    let V := sl5DualVector g C
    g.PosDef ∧ V = ![1, 0, 0, 0] ∧
      ∀ (g_tilde : Matrix (Fin 4) (Fin 4) ℝ) (W_tilde : Fin 4 → ℝ),
        g_tilde.PosDef →
        sl5NonGeomLittleMetric g_tilde W_tilde phi ≠ sl5GeomLittleMetric g V phi := by
  let g : Matrix (Fin 4) (Fin 4) ℝ := 1
  let C : Fin 4 → Fin 4 → Fin 4 → ℝ := fun j k l ↦ leviCivita ![0, j, k, l]
  have hg : g.PosDef := posDef_one_real (Fin 4)
  have hV_eq : sl5DualVector g C = ![1, 0, 0, 0] := by
    have hz {a b c d : Fin 4} (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
        leviCivita ![a, b, c, d] = 0 := by
      rcases h with h | h | h | h | h | h
      · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 4) ≠ 1) h
      · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 4) ≠ 2) h
      · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 4) ≠ 3) h
      · exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 4) ≠ 2) h
      · exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 4) ≠ 3) h
      · exact leviCivita_eq_zero_of_eq (by decide : (2 : Fin 4) ≠ 3) h
    have h123 : leviCivita (![0, 1, 2, 3] : Fin 4 → Fin 4) = 1 := by
      rw [show (![0, 1, 2, 3] : Fin 4 → Fin 4) = id by ext r; fin_cases r <;> rfl, leviCivita_id]
    have hsw12 {a b c d : Fin 4} : leviCivita ![a, c, b, d] = -leviCivita ![a, b, c, d] := by
      rw [show (![a, c, b, d] : Fin 4 → Fin 4) = ![a, b, c, d] ∘ Equiv.swap 1 2 by
        ext r; fin_cases r <;> rfl, leviCivita_swap _ (by decide)]
    have hsw23 {a b c d : Fin 4} : leviCivita ![a, b, d, c] = -leviCivita ![a, b, c, d] := by
      rw [show (![a, b, d, c] : Fin 4 → Fin 4) = ![a, b, c, d] ∘ Equiv.swap 2 3 by
        ext r; fin_cases r <;> rfl, leviCivita_swap _ (by decide)]
    have h132 : leviCivita (![0, 1, 3, 2] : Fin 4 → Fin 4) = -1 := by rw [hsw23, h123]
    have h213 : leviCivita (![0, 2, 1, 3] : Fin 4 → Fin 4) = -1 := by rw [hsw12, h123]
    have h231 : leviCivita (![0, 2, 3, 1] : Fin 4 → Fin 4) = 1 := by rw [hsw23, h213]; norm_num
    have h312 : leviCivita (![0, 3, 1, 2] : Fin 4 → Fin 4) = 1 := by rw [hsw12, h132]; norm_num
    have h321 : leviCivita (![0, 3, 2, 1] : Fin 4 → Fin 4) = -1 := by rw [hsw12, h231]
    have hsq {j k l : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) (hjk : j ≠ k)
        (hjl : j ≠ l) (hkl : k ≠ l) :
        leviCivita ![0, j, k, l] * leviCivita ![0, j, k, l] = 1 := by
      have hm {x : ℝ} (h : x = 1 ∨ x = -1) : x * x = 1 := by rcases h with rfl | rfl <;> norm_num
      refine hm ?_
      fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first
        | contradiction
        | exact Or.inl h123
        | exact Or.inr h132
        | exact Or.inr h213
        | exact Or.inl h231
        | exact Or.inl h312
        | exact Or.inr h321
    have hdiag0 : (6⁻¹ : ℝ) * ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        leviCivita ![0, j, k, l] * leviCivita ![0, j, k, l] = 1 := by
      have hterm (j k l : Fin 4) : leviCivita ![0, j, k, l] * leviCivita ![0, j, k, l] =
          if j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then 1 else 0 := by
        split_ifs with h
        · exact hsq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
        · have h0 : (0 : Fin 4) = j ∨ 0 = k ∨ 0 = l ∨ j = k ∨ j = l ∨ k = l := by
            simp only [not_and, ne_eq, not_not] at h; omega
          rw [hz h0, mul_zero]
      simp_rw [hterm, Fin.sum_univ_four]; norm_num
    have hoff {m : Fin 4} (hm : m ≠ 0) : (6⁻¹ : ℝ) * ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        leviCivita ![m, j, k, l] * leviCivita ![0, j, k, l] = 0 := by
      have hzoff (j k l : Fin 4) : leviCivita ![m, j, k, l] * leviCivita ![0, j, k, l] = 0 := by
        by_cases h0 : (0 : Fin 4) = j ∨ 0 = k ∨ 0 = l ∨ j = k ∨ j = l ∨ k = l
        · rw [hz h0, mul_zero]
        · have hm' : m = j ∨ m = k ∨ m = l ∨ j = k ∨ j = l ∨ k = l := by omega
          rw [hz hm', zero_mul]
      simp [hzoff]
    ext i
    simp only [sl5DualVector_apply, g, Matrix.det_one, abs_one, Real.sqrt_one, inv_one, mul_one, C]
    fin_cases i
    · exact hdiag0
    · exact hoff (by decide)
    · exact hoff (by decide)
    · exact hoff (by decide)
  refine ⟨hg, hV_eq, fun g_tilde W_tilde hg_tilde hmatch ↦ ?_⟩
  have hdet1 : (sl5NonGeomLittleMetric g_tilde W_tilde phi).det =
      Real.exp (-5 * phi / 2) * (Real.sqrt g_tilde.det)⁻¹ := by
    rw [← sl5LittleMetric_zero_left]
    exact det_sl5LittleMetric hg_tilde 0 W_tilde phi
  have hdet2 : (sl5GeomLittleMetric g (sl5DualVector g C) phi).det = Real.exp (-5 * phi / 2) := by
    rw [← sl5LittleMetric_zero_right, det_sl5LittleMetric hg _ 0 phi]
    simp [g]
  have hsqrt_eq : Real.sqrt g_tilde.det = 1 := by
    have hd := congrArg Matrix.det hmatch
    rw [hdet1, hdet2] at hd
    have hexp : Real.exp (-5 * phi / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hinv : (Real.sqrt g_tilde.det)⁻¹ = 1 := mul_left_cancel₀ hexp (by simpa using hd)
    exact inv_injective (hinv.trans inv_one.symm)
  have h55 := congrFun (congrFun hmatch (Sum.inr 0)) (Sum.inr 0)
  have h55L : sl5NonGeomLittleMetric g_tilde W_tilde phi (Sum.inr 0) (Sum.inr 0) =
      Real.exp (-phi / 2) := by
    rw [sl5NonGeomLittleMetric_def, hsqrt_eq]; simp
  have h55R : sl5GeomLittleMetric g (sl5DualVector g C) phi (Sum.inr 0) (Sum.inr 0) =
      Real.exp (-phi / 2) * 2 := by
    rw [hV_eq, sl5GeomLittleMetric_def]
    simp [g, dotProduct, Fin.sum_univ_four]
    ring
  rw [h55L, h55R] at h55
  simp at h55

/-- For `g = 1` and `V = ![1, 0, 0, 0]`, NO isotropic scaling `g_tilde = c • g` (including
`c = (1 + V^2)^2 = 4` or `c = 1 + V^2 = 2`) can satisfy
`sl5NonGeomLittleMetric (c • g) W_tilde phi_tilde = sl5GeomLittleMetric g V phi` for any `c`,
`W_tilde`, or `phi_tilde`, because matching `(0, 5)` vs. `(1, 5)` forces `W_tilde 0 ≠ 0` and
`W_tilde 1 = 0`, breaking equality of the `(0, 0)` and `(1, 1)` diagonal entries. -/
theorem sl5FrameI_isotropic_impossible (phi : ℝ) :
    let g : Matrix (Fin 4) (Fin 4) ℝ := 1
    let V : Fin 4 → ℝ := ![1, 0, 0, 0]
    ∀ (c : ℝ) (W_tilde : Fin 4 → ℝ) (phi_tilde : ℝ),
      sl5NonGeomLittleMetric (c • g) W_tilde phi_tilde ≠ sl5GeomLittleMetric g V phi := by
  intro g V c W_tilde phi_tilde hmatch
  let e1 := Real.exp (-phi_tilde / 2)
  let e2 := Real.exp (-phi / 2)
  have he1 : e1 ≠ 0 := (Real.exp_pos _).ne'
  have he2 : e2 ≠ 0 := (Real.exp_pos _).ne'
  have h05 := congrFun (congrFun hmatch (Sum.inl 0)) (Sum.inr 0)
  have h15 := congrFun (congrFun hmatch (Sum.inl 1)) (Sum.inr 0)
  have h00 := congrFun (congrFun hmatch (Sum.inl 0)) (Sum.inl 0)
  have h11 := congrFun (congrFun hmatch (Sum.inl 1)) (Sum.inl 1)
  have hW0 : e1 * W_tilde 0 = e2 := by
    rw [sl5NonGeomLittleMetric_def, sl5GeomLittleMetric_def] at h05
    simpa [g, V, e1, e2] using h05
  have hW1 : W_tilde 1 = 0 := by
    have h15' : e1 * W_tilde 1 = 0 := by
      rw [sl5NonGeomLittleMetric_def, sl5GeomLittleMetric_def] at h15
      simpa [g, V, e1, e2] using h15
    exact (mul_eq_zero.mp h15').resolve_left he1
  have hs_ne : Real.sqrt (c • g).det ≠ 0 := by
    intro hs0
    have h55 := congrFun (congrFun hmatch (Sum.inr 0)) (Sum.inr 0)
    rw [sl5NonGeomLittleMetric_def, sl5GeomLittleMetric_def, hs0] at h55
    simp [g, V, dotProduct, Fin.sum_univ_four] at h55
  have hd00 : e1 * ((Real.sqrt (c • g).det)⁻¹ * (c + W_tilde 0 * W_tilde 0)) = e2 := by
    rw [sl5NonGeomLittleMetric_def, sl5GeomLittleMetric_def] at h00
    simp only [Matrix.smul_apply, fromBlocks_apply₁₁, smul_eq_mul, g, V, one_apply_eq,
      Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, replicateCol_apply,
      replicateRow_apply] at h00
    simpa [g, e1, e2] using h00
  have hd11 : e1 * ((Real.sqrt (c • g).det)⁻¹ * c) = e2 := by
    rw [sl5NonGeomLittleMetric_def, sl5GeomLittleMetric_def] at h11
    simp only [Matrix.smul_apply, fromBlocks_apply₁₁, smul_eq_mul, g, V, one_apply_eq,
      Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, replicateCol_apply,
      replicateRow_apply, hW1, mul_zero, add_zero] at h11
    simpa [g, e1, e2] using h11
  have hdiff : e1 * (Real.sqrt (c • g).det)⁻¹ * (W_tilde 0 * W_tilde 0) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h | hW0_sq
  · exact mul_ne_zero he1 (inv_ne_zero hs_ne) h
  · have hW0_zero : W_tilde 0 = 0 := by nlinarith
    rw [hW0_zero, mul_zero] at hW0
    exact he2 hW0.symm

/-! ### 3. Section 4.2 Frame II (`U_{V-W}`) Counterexample -/

/-- On `g = (4 : ℝ) • 1` (`det g = 256`, `√(det g) = 16`), `V = W = ![1, 0, 0, 0]` (`W ⬝ᵥ V = 1`),
and `phi = 0`, `(sl5VWMatrix V W).det = 1`, while the `(5, 5)` entry of
`(sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W` equals `1 / 4 = |g|^{-1/2} V^2`
(rather than `V^2 = 4`) and the `(0, 0)` entry carries `|g|^{1/2} = 16` on `W_0^2 (1 + V^2)`. -/
theorem sl5FrameII_counterexample :
    let g : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • 1
    let V : Fin 4 → ℝ := ![1, 0, 0, 0]
    let W : Fin 4 → ℝ := ![1, 0, 0, 0]
    let M := (sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W
    g.PosDef ∧ (sl5VWMatrix V W).det = 1 ∧ V ⬝ᵥ (g *ᵥ V) = 4 ∧
      M (Sum.inr 0) (Sum.inr 0) = (4⁻¹ : ℝ) ∧ M (Sum.inr 0) (Sum.inr 0) ≠ V ⬝ᵥ (g *ᵥ V) ∧
      M (Sum.inl 0) (Sum.inl 0) = (289 / 4 : ℝ) ∧ M (Sum.inl 0) (Sum.inl 0) ≠ (-11 / 4 : ℝ) := by
  let g : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • 1
  let V : Fin 4 → ℝ := ![1, 0, 0, 0]
  let W : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hg : g.PosDef := posDef_const_diag (by norm_num)
  have hdot : W ⬝ᵥ V = 1 := by simp [W, V, dotProduct, Fin.sum_univ_four]
  have hVsq : V ⬝ᵥ (g *ᵥ V) = 4 := by
    simp [g, V, dotProduct, mulVec, Fin.sum_univ_four]
  have hdet_g : g.det = 256 := by simp [g]; norm_num
  have hsqrt_g : Real.sqrt g.det = 16 := by
    rw [hdet_g, show (256 : ℝ) = 16 * 16 by norm_num, Real.sqrt_mul_self (by norm_num)]
  obtain ⟨h11, _, h22⟩ := sl5VW_transform_blocks hg V W 0
  have h55 : ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inr 0) (Sum.inr 0) = (4⁻¹ : ℝ) := by
    have h0 := congrFun (congrFun h22 0) 0
    change ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inr 0) (Sum.inr 0) = _ at h0
    rw [h0, hsqrt_g, hVsq]; norm_num
  have h00 : ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inl 0) (Sum.inl 0) = (289 / 4 : ℝ) := by
    have h0 := congrFun (congrFun h11 0) 0
    change ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inl 0) (Sum.inl 0) = _ at h0
    rw [h0, hsqrt_g, hVsq]
    simp [g, V, W, Matrix.mul_apply, replicateCol_apply, replicateRow_apply, mulVec, dotProduct,
      Fin.sum_univ_four]
    norm_num
  refine ⟨hg, by rw [det_sl5VWMatrix, hdot], hVsq, h55, ?_, h00, ?_⟩
  · rw [h55, hVsq]; norm_num
  · rw [h00]; norm_num

/-! ### 4. Section 5 Inverse `SO(5,5)` Generalized Metric Counterexamples -/

/-- On `g = (2 : ℝ) • 1` (`det g = 32 ≠ 1`) with vanishing 3-form flux (`C = 0`, `V = 0`), the
printed `SO(5,5)` inverse metric omitting `det g` in `(16, 16)` gives
`(M * M_printed)_{16,16} = 1 / 32`. -/
theorem so55GenMetricInvPrinted_zeroFlux_counterexample :
    let g : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • 1
    let C : Fin 5 → Fin 5 → Fin 5 → ℝ := 0
    let V : Fin 5 → Fin 5 → ℝ := 0
    g.PosDef ∧ g.det = 32 ∧
      ((so55GenMetricTensor g C V * so55PairWeight) *
        (so55GenMetricInvPrinted g C V * so55PairWeight))
        (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) = (32⁻¹ : ℝ) ∧
      (so55GenMetricTensor g C V * so55PairWeight) *
        (so55GenMetricInvPrinted g C V * so55PairWeight) ≠ 1 := by
  let g : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • 1
  have hg : g.PosDef := posDef_const_diag (by norm_num)
  have hdet : g.det = 32 := by simp [g]; norm_num
  have hentry : ((so55GenMetricTensor g 0 0 * so55PairWeight) *
      (so55GenMetricInvPrinted g 0 0 * so55PairWeight))
      (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) = (32⁻¹ : ℝ) := by
    rw [so55GenMetricTensor_zeroFlux_mul_printed_entry33, hdet]
  have hne := so55GenMetricInvPrinted_ne_one_of_det_ne_one hg (by rw [hdet]; norm_num)
    (C := 0) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (V := 0) (fun _ _ ↦ by simp)
  exact ⟨hg, hdet, hentry, hne⟩

/-- Re-exported genuine non-zero flux counterexample (`C_{ijk} = ε_{ijk34}`, `det g = 32`) from
`SO55FieldTransformation`. -/
theorem so55GenMetricInvPrinted_nonzeroFlux_counterexample :
    let g : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • 1
    let C : Fin 5 → Fin 5 → Fin 5 → ℝ := fun i j k ↦ leviCivita ![i, j, k, 3, 4]
    let V := so55DualBivector g C
    g.PosDef ∧ C 0 1 2 = 1 ∧
      (so55GenMetricTensor g C V * so55PairWeight) *
        (so55GenMetricInvTensor g C V * so55PairWeight) = 1 ∧
      (so55GenMetricTensor g C V * so55PairWeight) *
        (so55GenMetricInvPrinted g C V * so55PairWeight) ≠ 1 := by
  obtain ⟨hg, hc, _, _, h1, h2⟩ := so55GenMetricInvPrinted_counterexample
  exact ⟨hg, hc, h1, h2⟩

/-! ### 5. Section 4.1 General `SL(5)` Transformation Equations `(4.15)–(4.25)` -/

/-- Printed RHS of the `(1, 1)` block equation `(4.15)` (`\label{ginter}`, `main-M.tex:663`),
omitting both the `W̃ W̃ᵀ` term inside `sl5NonGeomLittleMetric` and the dilaton factor
`exp ((φ̃ - φ) / 2)`. -/
def sl5GeneralBlock11Printed (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (a : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Real.sqrt g.det)⁻¹ • (aᵀ * g * a) +
    replicateCol (Fin 1) c * replicateRow (Fin 1) (g *ᵥ V) * a +
    aᵀ * replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) c +
    (Real.sqrt g.det * (1 + V ⬝ᵥ (g *ᵥ V))) •
      (replicateCol (Fin 1) c * replicateRow (Fin 1) c)

/-- On the exact `U = I₅` U-dual frame matching `sl5NonGeomLittleMetric g̃ W̃ φ̃ = m(g, V, 0)`
(matching `(1, 1)` and `(1, 2)` blocks of `Uᵀ m(g, V, 0) U` at `g = 1`, `V = ![1, 0, 0, 0]`),
both printed eq. `(4.15)` (`|g̃|⁻¹/² g̃ = ...`) and printed eq. `(4.25)` (`W = |g|⁻¹/² γᵀ σ`)
fail; separating the two omissions, `(φ, φ̃) = (2, 0)` refutes eq. `(4.15)` when `W̃ = 0`, and
`W̃ = ![1, 0, 0, 0]` refutes identifying `(sl5NonGeomLittleMetric g̃ W̃ 0).toBlocks₁₁` with
`|g̃|⁻¹/² g̃` when `φ̃ = φ = 0`. -/
theorem sl5GeneralTransform_printed_counterexample :
    let g : Matrix (Fin 4) (Fin 4) ℝ := 1
    let V : Fin 4 → ℝ := ![1, 0, 0, 0]
    let U := sl5TransformMatrix 1 0 0 1
    let q : ℝ := 2
    let g_tilde := q ^ (-(1 / 3 : ℝ)) • (q • g - replicateCol (Fin 1) V * replicateRow (Fin 1) V)
    let W_tilde := q ^ (-(1 / 6 : ℝ)) • V
    let phi_tilde := -(1 / 3 : ℝ) * Real.log q
    g.PosDef ∧ g_tilde.PosDef ∧ U.det = 1 ∧
      sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde = sl5GeomLittleMetric g V 0 ∧
      (Uᵀ * sl5GeomLittleMetric g V 0 * U).toBlocks₁₁ =
        (sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde).toBlocks₁₁ ∧
      (Uᵀ * sl5GeomLittleMetric g V 0 * U).toBlocks₁₂ =
        (sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde).toBlocks₁₂ ∧
      (Real.sqrt g_tilde.det)⁻¹ • g_tilde ≠ sl5GeneralBlock11Printed g V 1 0 ∧
      W_tilde ≠ (Real.sqrt g.det)⁻¹ •
        ((sl5Anchor g V 1 0)ᵀ *ᵥ sl5TransformedSigma g V 1 0 0 1) ∧
      (Uᵀ * sl5GeomLittleMetric g 0 2 * U).toBlocks₁₁ ≠ sl5GeneralBlock11Printed g 0 1 0 ∧
      (sl5NonGeomLittleMetric g V 0).toBlocks₁₁ ≠ (Real.sqrt g.det)⁻¹ • g := by
  let g : Matrix (Fin 4) (Fin 4) ℝ := 1
  let V : Fin 4 → ℝ := ![1, 0, 0, 0]
  let U := sl5TransformMatrix 1 0 0 1
  let q : ℝ := 2
  let g_tilde := q ^ (-(1 / 3 : ℝ)) • (q • g - replicateCol (Fin 1) V * replicateRow (Fin 1) V)
  let W_tilde := q ^ (-(1 / 6 : ℝ)) • V
  let phi_tilde := -(1 / 3 : ℝ) * Real.log q
  have hg : g.PosDef := posDef_one_real (Fin 4)
  have hq_val : 1 + V ⬝ᵥ V = q := by
    simp only [V, q, dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hgV : g *ᵥ V = V := by simp [g]
  obtain ⟨hg_tilde_pos, hmatch⟩ := sl5FrameI_identity_nonGeom hg V 0
  rw [hgV, hq_val] at hg_tilde_pos hmatch
  rw [zero_sub] at hmatch
  have hgt_pos' : g_tilde.PosDef := hg_tilde_pos
  have hmatch' : sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde =
      sl5GeomLittleMetric g V 0 := by
    rw [show -(1 / 3 * Real.log q) = phi_tilde by dsimp [phi_tilde]; ring] at hmatch
    exact hmatch
  have hU_det : U.det = 1 := by simp [U]
  have h11_blocks : (Uᵀ * sl5GeomLittleMetric g V 0 * U).toBlocks₁₁ =
      (sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde).toBlocks₁₁ := by
    obtain ⟨h11, _⟩ := sl5FrameI_blocks hg V 0 1 1
    rw [hmatch', show (Uᵀ * sl5GeomLittleMetric g V 0 * U).toBlocks₁₁ =
      Real.exp (-0 / 2) • (Real.sqrt g.det)⁻¹ • (1ᵀ * g * 1) from h11, sl5GeomLittleMetric_def]
    simp [g]
  have h12_blocks : (Uᵀ * sl5GeomLittleMetric g V 0 * U).toBlocks₁₂ =
      (sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde).toBlocks₁₂ := by
    obtain ⟨_, h12⟩ := sl5FrameI_blocks hg V 0 1 1
    rw [hmatch', show (Uᵀ * sl5GeomLittleMetric g V 0 * U).toBlocks₁₂ =
      Real.exp (-0 / 2) • replicateCol (Fin 1) (1ᵀ *ᵥ ((1 : ℝ) • (g *ᵥ V))) from h12,
      sl5GeomLittleMetric_def]
    simp [g]
  have hpr11 : sl5GeneralBlock11Printed g V 1 0 = 1 := by
    simp [sl5GeneralBlock11Printed, g]
  have hgt_det : g_tilde.det = q ^ (5 / 3 : ℝ) := by
    have hq_pos : (0 : ℝ) < q := by norm_num [q]
    have hq_step : q ^ (-(3⁻¹ : ℝ)) * q = q ^ (2 / 3 : ℝ) := by
      rw [show -(3⁻¹ : ℝ) = -(1 / 3 : ℝ) by norm_num, ← Real.rpow_add_one hq_pos.ne']
      norm_num
    let D : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal ![q ^ (-(1 / 3 : ℝ)), q ^ (2 / 3 : ℝ), q ^ (2 / 3 : ℝ), q ^ (2 / 3 : ℝ)]
    have hgt_diag : g_tilde = D := by
      ext i j
      simp only [g_tilde, D, g, V, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_unique, replicateCol_apply, replicateRow_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> try (simp; done)
      · have h21 : (2 : ℝ) - 1 = 1 := by norm_num
        simp [q, h21]
      · simp [hq_step]
      · simp [hq_step]
      · simp [hq_step]
    have h4 : ∀ w x y z : ℝ, (∏ i : Fin 4, ![w, x, y, z] i) = w * x * y * z :=
      fun _ _ _ _ ↦ by simp [Fin.prod_univ_four]
    rw [hgt_diag, Matrix.det_diagonal, h4,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    norm_num
  have hsqrt_gt : Real.sqrt g_tilde.det = q ^ (5 / 6 : ℝ) := by
    rw [hgt_det, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ q)]
    norm_num
  have h11_ne : (Real.sqrt g_tilde.det)⁻¹ • g_tilde ≠ sl5GeneralBlock11Printed g V 1 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hpr11, hsqrt_gt] at h00
    have hgt00 : g_tilde 0 0 = q ^ (-(1 / 3 : ℝ)) := by
      simp [g_tilde, g, V, q, Matrix.mul_apply]
      norm_num
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, hgt00] at h00
    have hpow := congrArg (fun x : ℝ ↦ x ^ (6 : ℕ)) h00
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ q), ← Real.rpow_add (by norm_num : (0 : ℝ) < q),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ q)] at hpow
    norm_num [q] at hpow
  have hW_ne : W_tilde ≠ (Real.sqrt g.det)⁻¹ •
      ((sl5Anchor g V 1 0)ᵀ *ᵥ sl5TransformedSigma g V 1 0 0 1) := by
    have hanc1 : IsUnit (sl5Anchor g V 1 0).det := by
      rw [sl5Anchor_frameI, Matrix.det_one]; exact isUnit_one
    have hf := sl5Transform_geom_toBlocks₁₂_factored hg V 0 1 0 0 1 hanc1
    obtain ⟨_, h12⟩ := sl5FrameI_blocks hg V 0 1 1
    rw [hf] at h12
    have hcol : replicateCol (Fin 1) ((sl5Anchor g V 1 0)ᵀ *ᵥ sl5TransformedSigma g V 1 0 0 1) =
        replicateCol (Fin 1) V := by
      simpa [g, hgV] using h12
    have hsig : ((sl5Anchor g V 1 0)ᵀ *ᵥ sl5TransformedSigma g V 1 0 0 1) = V := by
      ext i
      exact congrFun (congrFun hcol i) 0
    intro h
    have h0 := congrFun h 0
    rw [hsig] at h0
    have hRHS0 : ((Real.sqrt g.det)⁻¹ • V) 0 = 1 := by simp [g, V]
    rw [hRHS0] at h0
    have hW0 : W_tilde 0 = q ^ (-(1 / 6 : ℝ)) := by simp [W_tilde, V]
    rw [hW0] at h0
    have hpow := congrArg (fun x : ℝ ↦ x ^ (6 : ℕ)) h0
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ q)] at hpow
    norm_num [q] at hpow
  have hexp_ne : (Uᵀ * sl5GeomLittleMetric g 0 2 * U).toBlocks₁₁ ≠
      sl5GeneralBlock11Printed g 0 1 0 := by
    obtain ⟨h11, _⟩ := sl5FrameI_blocks hg 0 2 1 1
    intro h
    rw [h11] at h
    have h00 := congrFun (congrFun h 0) 0
    simp only [sl5GeneralBlock11Printed, g, Matrix.det_one, Real.sqrt_one, inv_one, one_smul,
      transpose_one, mulVec_zero, replicateCol_zero, Matrix.mul_zero, add_zero,
      dotProduct_zero, Matrix.zero_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one] at h00
    norm_num at h00
  have hWW_ne : (sl5NonGeomLittleMetric g V 0).toBlocks₁₁ ≠ (Real.sqrt g.det)⁻¹ • g := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [sl5NonGeomLittleMetric_def] at h00
    simp [g, V, Matrix.mul_apply] at h00
  exact ⟨hg, hgt_pos', hU_det, hmatch', h11_blocks, h12_blocks, h11_ne, hW_ne, hexp_ne, hWW_ne⟩

/-! ### 6. Section 4.2 Frame I `W` Formula `(4.28)` and Trivector `(4.31)` -/

/-- Counterexample to printed eq. `(4.28)` (`W = aᵀ g V`, `main-M.tex:742`), which omits `d`
(and `exp (-φ / 2)`): for `a = 2⁻¹ • 1`, `d = 16` (`(sl5TransformMatrix a 0 0 d).det = 1`),
`g = 1`, `V = ![1, 0, 0, 0]`, `φ = 0`, the printed formula gives `1 / 2` in slot `0` whereas the
actual `(1, 2)` block of `Uᵀ * m_G * U` equals `8`. -/
theorem sl5FrameI_W_printed_counterexample :
    let a : Matrix (Fin 4) (Fin 4) ℝ := (2⁻¹ : ℝ) • 1
    let d : ℝ := 16
    let g : Matrix (Fin 4) (Fin 4) ℝ := 1
    let V : Fin 4 → ℝ := ![1, 0, 0, 0]
    let M := (sl5TransformMatrix a 0 0 d)ᵀ * sl5GeomLittleMetric g V 0 * sl5TransformMatrix a 0 0 d
    g.PosDef ∧ (sl5TransformMatrix a 0 0 d).det = 1 ∧
      (aᵀ *ᵥ (g *ᵥ V)) 0 = (2⁻¹ : ℝ) ∧
      M.toBlocks₁₂ 0 0 = 8 ∧
      (aᵀ *ᵥ (g *ᵥ V)) 0 ≠ M.toBlocks₁₂ 0 0 := by
  let a : Matrix (Fin 4) (Fin 4) ℝ := (2⁻¹ : ℝ) • 1
  let d : ℝ := 16
  let g : Matrix (Fin 4) (Fin 4) ℝ := 1
  let V : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hg : g.PosDef := posDef_one_real (Fin 4)
  have hdet : (sl5TransformMatrix a 0 0 d).det = 1 := by
    rw [det_sl5FrameI]; simp [a, d]; norm_num
  have hpr : (aᵀ *ᵥ (g *ᵥ V)) 0 = (2⁻¹ : ℝ) := by
    simp [a, g, V, smul_mulVec, one_mulVec]
  obtain ⟨_, h12⟩ := sl5FrameI_blocks hg V 0 a d
  have hM : ((sl5TransformMatrix a 0 0 d)ᵀ * sl5GeomLittleMetric g V 0 *
      sl5TransformMatrix a 0 0 d).toBlocks₁₂ 0 0 = 8 := by
    rw [h12]
    simp [a, d, g, V, smul_mulVec, one_mulVec]
    norm_num
  refine ⟨hg, hdet, hpr, hM, ?_⟩
  rw [hpr, hM]; norm_num

/-- Repaired Frame I non-geometric trivector
`Ω^{jkl} = (1 + V^2)⁻¹ ∑ m n p, g⁻¹ j m * g⁻¹ k n * g⁻¹ l p * C_{mnp}` (`main-M.tex:759`). -/
def sl5FrameITrivector (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (j k l : Fin 4) : ℝ :=
  (1 + V ⬝ᵥ (g *ᵥ V))⁻¹ *
    ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4, g⁻¹ j m * g⁻¹ k n * g⁻¹ l p * C m n p

/-- Printed Frame I trivector from eq. `(4.31)` (`main-M.tex:759`), repeating middle index `k`
(`g^{jn} g^{jp}` in place of `g^{jn} g^{kp}`). -/
def sl5FrameITrivectorPrinted (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (j k _l : Fin 4) : ℝ :=
  (1 + V ⬝ᵥ (g *ᵥ V))⁻¹ *
    ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4, g⁻¹ j m * g⁻¹ k n * g⁻¹ k p * C m n p

/-- On `g = diagonal ![1, 2, 1, 1]` (`g.PosDef`) and `C_{mnp} = ε_{0mnp}` (`C 1 2 3 = 1`),
letting `V = sl5DualVector g C` and taking the exact Frame I non-geometric metric `(g̃, W̃, φ̃)`
from `sl5FrameI_identity_nonGeom`, the repaired trivector gives `sl5FrameITrivector g V C 1 2 3`
`= 1 / 3` and satisfies `sl5DualCovector g̃ (sl5FrameITrivector g V C) = W̃`, whereas the printed
formula `sl5FrameITrivectorPrinted` vanishes identically (`0 ≠ 1 / 3` and
`sl5DualCovector g̃ (sl5FrameITrivectorPrinted g V C) = 0 ≠ W̃`). -/
theorem sl5FrameITrivector_counterexample :
    let g : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 1, 1]
    let C : Fin 4 → Fin 4 → Fin 4 → ℝ := fun m n p ↦ leviCivita ![0, m, n, p]
    let V := sl5DualVector g C
    let q := 1 + V ⬝ᵥ (g *ᵥ V)
    let g_tilde := q ^ (-(1 / 3 : ℝ)) •
      (q • g - replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) (g *ᵥ V))
    let W_tilde := q ^ (-(1 / 6 : ℝ)) • (g *ᵥ V)
    g.PosDef ∧ g_tilde.PosDef ∧
      sl5FrameITrivector g V C 1 2 3 = (3⁻¹ : ℝ) ∧
      sl5FrameITrivectorPrinted g V C 1 2 3 = 0 ∧
      sl5DualCovector g_tilde (sl5FrameITrivector g V C) = W_tilde ∧
      sl5DualCovector g_tilde (sl5FrameITrivectorPrinted g V C) = 0 ∧
      sl5DualCovector g_tilde (sl5FrameITrivectorPrinted g V C) ≠ W_tilde := by
  let g : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 1, 1]
  let C : Fin 4 → Fin 4 → Fin 4 → ℝ := fun m n p ↦ leviCivita ![0, m, n, p]
  have hg : g.PosDef := posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num
  have hg_det : g.det = 2 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num [g]
  have hg_inv : g⁻¹ = Matrix.diagonal ![1, (2⁻¹ : ℝ), 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [g, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hz {a b c d : Fin 4} (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
      leviCivita ![a, b, c, d] = 0 := by
    rcases h with h | h | h | h | h | h
    · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 4) ≠ 1) h
    · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 4) ≠ 2) h
    · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 4) ≠ 3) h
    · exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 4) ≠ 2) h
    · exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 4) ≠ 3) h
    · exact leviCivita_eq_zero_of_eq (by decide : (2 : Fin 4) ≠ 3) h
  have h123 : leviCivita (![0, 1, 2, 3] : Fin 4 → Fin 4) = 1 := by
    rw [show (![0, 1, 2, 3] : Fin 4 → Fin 4) = id by ext r; fin_cases r <;> rfl, leviCivita_id]
  have hsw12 {a b c d : Fin 4} : leviCivita ![a, c, b, d] = -leviCivita ![a, b, c, d] := by
    rw [show (![a, c, b, d] : Fin 4 → Fin 4) = ![a, b, c, d] ∘ Equiv.swap 1 2 by
      ext r; fin_cases r <;> rfl, leviCivita_swap _ (by decide)]
  have hsw23 {a b c d : Fin 4} : leviCivita ![a, b, d, c] = -leviCivita ![a, b, c, d] := by
    rw [show (![a, b, d, c] : Fin 4 → Fin 4) = ![a, b, c, d] ∘ Equiv.swap 2 3 by
      ext r; fin_cases r <;> rfl, leviCivita_swap _ (by decide)]
  have h132 : leviCivita (![0, 1, 3, 2] : Fin 4 → Fin 4) = -1 := by rw [hsw23, h123]
  have h213 : leviCivita (![0, 2, 1, 3] : Fin 4 → Fin 4) = -1 := by rw [hsw12, h123]
  have h231 : leviCivita (![0, 2, 3, 1] : Fin 4 → Fin 4) = 1 := by rw [hsw23, h213]; norm_num
  have h312 : leviCivita (![0, 3, 1, 2] : Fin 4 → Fin 4) = 1 := by rw [hsw12, h132]; norm_num
  have h321 : leviCivita (![0, 3, 2, 1] : Fin 4 → Fin 4) = -1 := by rw [hsw12, h231]
  have hsum0 : ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      leviCivita ![0, j, k, l] * leviCivita ![0, j, k, l] = 6 := by
    have hterm (j k l : Fin 4) : leviCivita ![0, j, k, l] * leviCivita ![0, j, k, l] =
        if j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then 1 else 0 := by
      split_ifs with h
      · have hm {x : ℝ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
          rcases hx with rfl | rfl <;> norm_num
        refine hm ?_
        fin_cases j <;> fin_cases k <;> fin_cases l <;>
          first
          | exact absurd rfl h.1 | exact absurd rfl h.2.1 | exact absurd rfl h.2.2.1
          | exact absurd rfl h.2.2.2.1 | exact absurd rfl h.2.2.2.2.1 | exact absurd rfl h.2.2.2.2.2
          | exact Or.inl h123 | exact Or.inr h132 | exact Or.inr h213
          | exact Or.inl h231 | exact Or.inl h312 | exact Or.inr h321
      · have h0 : (0 : Fin 4) = j ∨ 0 = k ∨ 0 = l ∨ j = k ∨ j = l ∨ k = l := by
          simp only [not_and, ne_eq, not_not] at h; omega
        rw [hz h0, mul_zero]
    simp_rw [hterm, Fin.sum_univ_four]; norm_num
  have hsum_off {m : Fin 4} (hm : m ≠ 0) : ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      leviCivita ![m, j, k, l] * leviCivita ![0, j, k, l] = 0 := by
    have hzoff (j k l : Fin 4) : leviCivita ![m, j, k, l] * leviCivita ![0, j, k, l] = 0 := by
      by_cases h0 : (0 : Fin 4) = j ∨ 0 = k ∨ 0 = l ∨ j = k ∨ j = l ∨ k = l
      · rw [hz h0, mul_zero]
      · have hm' : m = j ∨ m = k ∨ m = l ∨ j = k ∨ j = l ∨ k = l := by omega
        rw [hz hm', zero_mul]
    simp [hzoff]
  have h_dot_sum : ∀ m : Fin 4,
      (∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        leviCivita ![m, j, k, l] * leviCivita ![0, j, k, l]) = if m = 0 then 6 else 0 := by
    intro m
    fin_cases m
    · exact hsum0
    · exact hsum_off (by decide)
    · exact hsum_off (by decide)
    · exact hsum_off (by decide)
  have hV : sl5DualVector g C = ![(Real.sqrt 2)⁻¹, 0, 0, 0] := by
    ext i
    simp only [sl5DualVector_apply, hg_det, show |(2 : ℝ)| = 2 by norm_num, C, h_dot_sum i]
    fin_cases i
    · have h0' : (6⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ * (if (0 : Fin 4) = 0 then 6 else 0) =
          ![(Real.sqrt 2)⁻¹, 0, 0, 0] 0 := by
        have h6 : (6⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ * 6 = (Real.sqrt 2)⁻¹ := by ring
        simp [h6]
      exact h0'
    · simp
    · simp
    · simp
  have hgV : g *ᵥ sl5DualVector g C = ![(Real.sqrt 2)⁻¹, 0, 0, 0] := by
    rw [hV]
    ext i; fin_cases i <;> simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hq : 1 + sl5DualVector g C ⬝ᵥ (g *ᵥ sl5DualVector g C) = (3 / 2 : ℝ) := by
    rw [hgV, hV]
    simp only [dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, mul_zero, add_zero]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  obtain ⟨hgt_pos, _⟩ := sl5FrameI_identity_nonGeom hg (sl5DualVector g C) 0
  have hOm_eq : ∀ j k l : Fin 4, sl5FrameITrivector g (sl5DualVector g C) C j k l =
      (3⁻¹ : ℝ) * leviCivita ![0, j, k, l] := fun j k l ↦ by
    rw [sl5FrameITrivector, hq, hg_inv]
    have hdiag_sum : ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4,
        (Matrix.diagonal ![1, (2⁻¹ : ℝ), 1, 1]) j m *
        (Matrix.diagonal ![1, (2⁻¹ : ℝ), 1, 1]) k n *
        (Matrix.diagonal ![1, (2⁻¹ : ℝ), 1, 1]) l p * C m n p =
        (![1, (2⁻¹ : ℝ), 1, 1] j * ![1, (2⁻¹ : ℝ), 1, 1] k * ![1, (2⁻¹ : ℝ), 1, 1] l) *
          C j k l := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single l]
          · simp
          · intro p _ hp; simp [hp.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro n _ hn; simp [hn.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro m _ hm; simp [hm.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hdiag_sum]
    by_cases h0 : (0 : Fin 4) = j ∨ 0 = k ∨ 0 = l ∨ j = k ∨ j = l ∨ k = l
    · dsimp only [C]; rw [hz h0]; simp
    · have h123_prod :
          ![(1 : ℝ), 2⁻¹, 1, 1] j * ![1, (2⁻¹ : ℝ), 1, 1] k * ![1, (2⁻¹ : ℝ), 1, 1] l = 2⁻¹ := by
        have hjk : j ≠ k := fun he ↦ h0 (Or.inr (Or.inr (Or.inr (Or.inl he))))
        have hjl : j ≠ l := fun he ↦ h0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
        have hkl : k ≠ l := fun he ↦ h0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
        have hj0 : j ≠ 0 := fun he ↦ h0 (Or.inl he.symm)
        have hk0 : k ≠ 0 := fun he ↦ h0 (Or.inr (Or.inl he.symm))
        have hl0 : l ≠ 0 := fun he ↦ h0 (Or.inr (Or.inr (Or.inl he.symm)))
        fin_cases j <;> fin_cases k <;> fin_cases l <;>
          first | contradiction | norm_num
      dsimp only [C]
      rw [← mul_assoc, h123_prod]; norm_num
  have hOm_123 : sl5FrameITrivector g (sl5DualVector g C) C 1 2 3 = (3⁻¹ : ℝ) := by
    rw [hOm_eq, h123, mul_one]
  have hPr_zero : ∀ j k l : Fin 4,
      sl5FrameITrivectorPrinted g (sl5DualVector g C) C j k l = 0 := fun j k l ↦ by
    rw [sl5FrameITrivectorPrinted, hg_inv]
    have hdiag_sum : ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4,
        (Matrix.diagonal ![1, (2⁻¹ : ℝ), 1, 1]) j m *
        (Matrix.diagonal ![1, (2⁻¹ : ℝ), 1, 1]) k n *
        (Matrix.diagonal ![1, (2⁻¹ : ℝ), 1, 1]) k p * C m n p = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦
        Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hkn : k = n <;> by_cases hkp : k = p
      · subst hkn; subst hkp
        dsimp only [C]; rw [hz (by omega), mul_zero]
      · simp [Matrix.diagonal_apply, hkp]
      · simp [Matrix.diagonal_apply, hkn]
      · simp [Matrix.diagonal_apply, hkn]
    rw [hdiag_sum, mul_zero]
  set q := 1 + sl5DualVector g C ⬝ᵥ (g *ᵥ sl5DualVector g C)
  set g_tilde := q ^ (-(1 / 3 : ℝ)) •
    (q • g - replicateCol (Fin 1) (g *ᵥ sl5DualVector g C) *
      replicateRow (Fin 1) (g *ᵥ sl5DualVector g C))
  set W_tilde := q ^ (-(1 / 6 : ℝ)) • (g *ᵥ sl5DualVector g C)
  have hq_pos : (0 : ℝ) < q := by rw [hq]; norm_num
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_step : q ^ (-(3⁻¹ : ℝ)) * q = q ^ (2 / 3 : ℝ) := by
    rw [show -(3⁻¹ : ℝ) = -(1 / 3 : ℝ) by norm_num, ← Real.rpow_add_one hq_ne]; norm_num
  have hq_step2 : q ^ (-(3⁻¹ : ℝ)) * (q * 2) = q ^ (2 / 3 : ℝ) * 2 := by
    rw [← mul_assoc, hq_step]
  have hgt_det : g_tilde.det = 2 * (3 / 2 : ℝ) ^ (5 / 3 : ℝ) := by
    have hgt_diag : g_tilde = Matrix.diagonal
        ![q ^ (-(1 / 3 : ℝ)), q ^ (2 / 3 : ℝ) * 2, q ^ (2 / 3 : ℝ), q ^ (2 / 3 : ℝ)] := by
      ext i j
      simp only [g_tilde, g, hgV, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_unique, replicateCol_apply, replicateRow_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      have hq_diag0 : q ^ (-(3⁻¹ : ℝ)) * (q - (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) =
          q ^ (-(3⁻¹ : ℝ)) := by
        rw [hq, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      fin_cases i <;> fin_cases j <;> try (simp; done)
      · simp [hq_diag0]
      · simp [hq_step2]
      · simp [hq_step]
      · simp [hq_step]
    have h4 : ∀ w x y z : ℝ, (∏ i : Fin 4, ![w, x, y, z] i) = w * x * y * z :=
      fun _ _ _ _ ↦ by simp [Fin.prod_univ_four]
    rw [hgt_diag, Matrix.det_diagonal, h4,
      show q ^ (-(1 / 3 : ℝ)) * (q ^ (2 / 3 : ℝ) * 2) * q ^ (2 / 3 : ℝ) * q ^ (2 / 3 : ℝ) =
        2 * (q ^ (-(1 / 3 : ℝ)) * q ^ (2 / 3 : ℝ) * q ^ (2 / 3 : ℝ) * q ^ (2 / 3 : ℝ)) by ring,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, hq]
    norm_num
  have hsqrt_gt : Real.sqrt |g_tilde.det| = Real.sqrt 2 * (3 / 2 : ℝ) ^ (5 / 6 : ℝ) := by
    have h53 : Real.sqrt ((3 / 2 : ℝ) ^ (5 / 3 : ℝ)) = (3 / 2 : ℝ) ^ (5 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    rw [abs_of_pos hgt_pos.det_pos, hgt_det, Real.sqrt_mul (by norm_num), h53]
  have hcov_rep : sl5DualCovector g_tilde (sl5FrameITrivector g (sl5DualVector g C) C) =
      W_tilde := by
    ext i
    simp only [sl5DualCovector_apply, hOm_eq, hsqrt_gt]
    simp_rw [mul_left_comm _ (3⁻¹ : ℝ), ← Finset.mul_sum]
    rw [h_dot_sum i]
    fin_cases i
    · have h0' : (6⁻¹ : ℝ) * (Real.sqrt 2 * (3 / 2 : ℝ) ^ (5 / 6 : ℝ)) *
          ((3⁻¹ : ℝ) * if (0 : Fin 4) = 0 then 6 else 0) = W_tilde 0 := by
        simp only [↓reduceIte, W_tilde, hgV, hq, Pi.smul_apply, smul_eq_mul, Fin.isValue,
          Matrix.cons_val_zero]
        have h56 : (3 / 2 : ℝ) ^ (5 / 6 : ℝ) = (3 / 2 : ℝ) ^ (-(1 / 6 : ℝ)) * (3 / 2 : ℝ) := by
          rw [← Real.rpow_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]; norm_num
        have hsqrt2 : Real.sqrt 2 = 2 * (Real.sqrt 2)⁻¹ :=
          (eq_mul_inv_iff_mul_eq₀ (Real.sqrt_pos.mpr (by norm_num)).ne').mpr
            (by rw [Real.mul_self_sqrt (by norm_num)])
        rw [show (6⁻¹ : ℝ) * (Real.sqrt 2 * (3 / 2 : ℝ) ^ (5 / 6 : ℝ)) * ((3⁻¹ : ℝ) * 6) =
            ((3 / 2 : ℝ) ^ (5 / 6 : ℝ) * (3⁻¹ : ℝ)) * Real.sqrt 2 by ring]
        conv_lhs => rw [h56, hsqrt2]
        ring
      exact h0'
    · simp [W_tilde, hgV]
    · simp [W_tilde, hgV]
    · simp [W_tilde, hgV]
  have hcov_pr : sl5DualCovector g_tilde (sl5FrameITrivectorPrinted g (sl5DualVector g C) C) =
      0 := by
    ext i; simp [sl5DualCovector_apply, hPr_zero]
  have hW0 : W_tilde 0 = (3 / 2 : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.sqrt 2)⁻¹ := by
    simp [W_tilde, hgV, hq]
  have hneq : sl5DualCovector g_tilde (sl5FrameITrivectorPrinted g (sl5DualVector g C) C) ≠
      W_tilde := by
    intro h
    rw [hcov_pr] at h
    have h0 := congrFun h 0
    rw [Pi.zero_apply, hW0] at h0
    exact absurd h0.symm (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'))
  exact ⟨hg, hgt_pos, hOm_123, hPr_zero 1 2 3, hcov_rep, hcov_pr, hneq⟩

/-! ### 7. Section 4.2 Frame II `NGeometric` Equation `(4.39)` -/

/-- Printed Frame II `NGeometric` metric from eq. `(4.39)` (`\label{NGeometric}`,
`main-M.tex:812–816`), placing `W_i` in the `(1, 2)` block and `|g̃|^{1/2} (1 + W^2)` in
`(2, 2)`. -/
def sl5FrameIIPrintedNG (g_tilde : Matrix (Fin 4) (Fin 4) ℝ) (W : Fin 4 → ℝ) (phi : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  Real.exp (-phi / 2) • fromBlocks ((Real.sqrt g_tilde.det)⁻¹ • g_tilde)
    (replicateCol (Fin 1) W) (replicateRow (Fin 1) W)
    ((Real.sqrt g_tilde.det * (1 + W ⬝ᵥ (g_tilde⁻¹ *ᵥ W))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Counterexample to printed eq. `(4.39)` (`\label{NGeometric}`, `main-M.tex:812–816`):
on `g = 4 • 1` (`g.PosDef`), `V = W = ![1, 0, 0, 0]`, `φ = 0`, the exact Frame II matrix
`M = (sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W` satisfies
`M (inl 0, inr 0) = -15 / 4 ≠ 1`, `M (inr 0, inr 0) = 1 / 4`, and NO positive-definite
`g_tilde.PosDef` and covector `W_any` can satisfy `sl5FrameIIPrintedNG g_tilde W_any 0 = M`
(since matching `(1, 1)` forces `√(det g_tilde) = 16 / 17`, making `(5, 5) ≥ 16 / 17 > 1 / 4`). -/
theorem sl5FrameII_NGeometric_counterexample :
    let g : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • 1
    let V : Fin 4 → ℝ := ![1, 0, 0, 0]
    let W : Fin 4 → ℝ := ![1, 0, 0, 0]
    let M := (sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W
    g.PosDef ∧ (sl5VWMatrix V W).det = 1 ∧
      M (Sum.inl 0) (Sum.inr 0) = (-15 / 4 : ℝ) ∧ M (Sum.inl 0) (Sum.inr 0) ≠ W 0 ∧
      M (Sum.inr 0) (Sum.inr 0) = (4⁻¹ : ℝ) ∧
      ∀ (g_tilde : Matrix (Fin 4) (Fin 4) ℝ) (W_any : Fin 4 → ℝ),
        g_tilde.PosDef → sl5FrameIIPrintedNG g_tilde W_any 0 ≠ M := by
  let g : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • 1
  let V : Fin 4 → ℝ := ![1, 0, 0, 0]
  let W : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hg : g.PosDef := posDef_const_diag (by norm_num)
  have hdot : W ⬝ᵥ V = 1 := by simp [W, V, dotProduct, Fin.sum_univ_four]
  have hVsq : V ⬝ᵥ (g *ᵥ V) = 4 := by simp [g, V, dotProduct, mulVec, Fin.sum_univ_four]
  have hdet_g : g.det = 256 := by simp [g]; norm_num
  have hsqrt_g : Real.sqrt g.det = 16 := by
    rw [hdet_g, show (256 : ℝ) = 16 * 16 by norm_num, Real.sqrt_mul_self (by norm_num)]
  obtain ⟨h11, h12, h22⟩ := sl5VW_transform_blocks hg V W 0
  have hM05 : ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inl 0) (Sum.inr 0) = (-15 / 4 : ℝ) := by
    have h0 := congrFun (congrFun h12 0) 0
    change ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inl 0) (Sum.inr 0) = _ at h0
    rw [h0, hsqrt_g, hVsq]
    simp [g, V, W, smul_mulVec, one_mulVec]
    norm_num
  have hM55 : ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inr 0) (Sum.inr 0) = (4⁻¹ : ℝ) := by
    have h0 := congrFun (congrFun h22 0) 0
    change ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W)
      (Sum.inr 0) (Sum.inr 0) = _ at h0
    rw [h0, hsqrt_g, hVsq]; norm_num
  have hM11_diag : ((sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V 0 * sl5VWMatrix V W).toBlocks₁₁ =
      Matrix.diagonal ![289 / 4, (4⁻¹ : ℝ), (4⁻¹ : ℝ), (4⁻¹ : ℝ)] := by
    rw [h11, hsqrt_g, hVsq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, V, W, Matrix.mul_apply, replicateCol_apply, replicateRow_apply, mulVec, dotProduct,
        Fin.sum_univ_four] <;>
      norm_num
  refine ⟨hg, by rw [det_sl5VWMatrix, hdot], hM05, by rw [hM05]; norm_num [W], hM55, ?_⟩
  intro g_tilde W_any hg_tilde hmatch
  have hb11 := congrArg Matrix.toBlocks₁₁ hmatch
  rw [sl5FrameIIPrintedNG, neg_zero, zero_div, Real.exp_zero, one_smul, toBlocks_fromBlocks₁₁,
    hM11_diag] at hb11
  have hdet_eq := congrArg Matrix.det hb11
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal, Fin.prod_univ_four] at hdet_eq
  have hs_pos : 0 < Real.sqrt g_tilde.det := Real.sqrt_pos.mpr hg_tilde.det_pos
  have hs2 : Real.sqrt g_tilde.det ^ 2 = g_tilde.det := by
    rw [sq, Real.mul_self_sqrt hg_tilde.det_pos.le]
  have hlhs_det : ((Real.sqrt g_tilde.det)⁻¹ ^ 4 * g_tilde.det) = (g_tilde.det)⁻¹ := by
    rw [inv_pow, show Real.sqrt g_tilde.det ^ 4 =
        Real.sqrt g_tilde.det ^ 2 * Real.sqrt g_tilde.det ^ 2 by ring, hs2]
    field_simp [hg_tilde.det_pos.ne']
  rw [hlhs_det] at hdet_eq
  have hgt_det : g_tilde.det = 256 / 289 := by
    have h1 : (g_tilde.det)⁻¹ = 289 / 256 := by
      simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] using hdet_eq.trans (by norm_num)
    exact inv_injective (by rw [h1]; norm_num)
  have hsqrt_gt : Real.sqrt g_tilde.det = 16 / 17 := by
    rw [hgt_det, show (256 / 289 : ℝ) = (16 / 17) * (16 / 17) by norm_num,
      Real.sqrt_mul_self (by norm_num)]
  have h55 := congrFun (congrFun hmatch (Sum.inr 0)) (Sum.inr 0)
  rw [sl5FrameIIPrintedNG, neg_zero, zero_div, Real.exp_zero, one_smul, hM55] at h55
  simp only [fromBlocks_apply₂₂, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
    hsqrt_gt] at h55
  have hnn : 0 ≤ W_any ⬝ᵥ (g_tilde⁻¹ *ᵥ W_any) := by
    simpa using hg_tilde.inv.posSemidef.dotProduct_mulVec_nonneg W_any
  linarith

/-! ### 8. Table 1 / Section 6.1 `d = 6` Bundle Dimension and Equation `(6.2)` -/

/-- Literal printed Table 1 fiber dimension formula (`main-M.tex:201, 1146`), including
`Nat.choose 6 6 = 1` for `Λ⁶ T` at `d = 6` (`28 ≠ 27`). -/
def tableOneFiberDimPrinted : ℕ → ℕ
  | 6 => 6 + Nat.choose 6 2 + Nat.choose 6 5 + Nat.choose 6 6
  | d => tableOneFiberDim d

/-- Discrepancy between the literal printed `d = 6` bundle `T ⊕ Λ²T* ⊕ Λ⁵T* ⊕ Λ⁶T`
(`dim = 28`) and the `27`-dimensional `E₆` carrier `E6Index` (`tableOneFiberDim 6 = 27`). -/
theorem tableOne_d6_fiberDim_discrepancy :
    tableOneFiberDimPrinted 6 = 28 ∧
      6 + Nat.choose 6 2 + Nat.choose 6 5 + Nat.choose 6 6 = 28 ∧
      Fintype.card E6Index = 27 ∧
      tableOneFiberDim 6 = Fintype.card E6Index ∧
      tableOneFiberDimPrinted 6 ≠ Fintype.card E6Index := by
  rw [card_e6Index, tableOneFiberDim_six]
  decide

/-- On `g = 1` (`g.PosDef`) and `C₆ = leviCivita` (`C₆ 0 1 2 3 4 5 = 1`), the `1 / 6!`
normalization gives `e6DualScalar g C₆ = 1`, whereas the printed `(1 / 6)` factor in eq. `(6.2)`
(`main-M.tex:1165`) evaluates to `e6DualScalarPaper g C₆ = 120 ≠ 1`. -/
theorem e6DualScalarPaper_counterexample :
    let g : Matrix (Fin 6) (Fin 6) ℝ := 1
    let C6 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ :=
      fun i₁ i₂ i₃ i₄ i₅ i₆ ↦ leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆]
    g.PosDef ∧ C6 0 1 2 3 4 5 = 1 ∧
      e6DualScalar g C6 = 1 ∧ e6DualScalarPaper g C6 = 120 ∧
      e6DualScalarPaper g C6 ≠ e6DualScalar g C6 := by
  let g : Matrix (Fin 6) (Fin 6) ℝ := 1
  let C6 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ :=
    fun i₁ i₂ i₃ i₄ i₅ i₆ ↦ leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆]
  have hg : g.PosDef := posDef_one_real (Fin 6)
  have hC0 : C6 0 1 2 3 4 5 = 1 := by
    have hid : (![(0 : Fin 6), 1, 2, 3, 4, 5] : Fin 6 → Fin 6) = id := by
      ext r; fin_cases r <;> rfl
    simpa only [C6, hid] using leviCivita_id 6
  have hsum6 : (∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, ∑ i₄ : Fin 6, ∑ i₅ : Fin 6,
      ∑ i₆ : Fin 6, leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆] *
        leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆]) = 720 := by
    let e6 : (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) ≃ (Fin 6 → Fin 6) :=
      { toFun := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]
        invFun := fun f ↦ (f 0, f 1, f 2, f 3, f 4, f 5)
        left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
        right_inv := fun f ↦ by ext r; fin_cases r <;> rfl }
    have hflat : (∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, ∑ i₄ : Fin 6, ∑ i₅ : Fin 6,
        ∑ i₆ : Fin 6, leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆] *
          leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆]) =
        ∑ f : Fin 6 → Fin 6, leviCivita f * leviCivita f := by
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e6 _ (fun f ↦ leviCivita f * leviCivita f) fun _ ↦ rfl
    rw [hflat]
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin 6 → Fin 6 ↦
        Function.Injective f)]
    have hnon : ∑ f ∈ Finset.univ.filter (fun f : Fin 6 → Fin 6 ↦ ¬Function.Injective f),
        leviCivita f * leviCivita f = 0 := by
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hni : ¬Function.Injective f := (Finset.mem_filter.mp hf).2
      simp only [Function.Injective, not_forall, exists_prop] at hni
      obtain ⟨r, s, hrs_eq, hrs⟩ := hni
      rw [leviCivita_eq_zero_of_eq hrs hrs_eq, mul_zero]
    have hinj : ∑ f ∈ Finset.univ.filter (fun f : Fin 6 → Fin 6 ↦ Function.Injective f),
        leviCivita f * leviCivita f = 720 := by
      have hbij : ∑ f ∈ Finset.univ.filter (fun f : Fin 6 → Fin 6 ↦ Function.Injective f),
          leviCivita f * leviCivita f = ∑ _σ : Equiv.Perm (Fin 6), (1 : ℝ) := by
        refine Finset.sum_bij (fun f hf ↦
            Equiv.ofBijective f (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hf).2))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro f₁ hf₁ f₂ hf₂ heq
          funext i
          exact congrFun (congrArg DFunLike.coe heq) i
        · intro σ _
          refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩, ?_⟩
          ext i; rfl
        · intro f hf
          have hσ : f = (Equiv.ofBijective f (Finite.injective_iff_bijective.mp
              (Finset.mem_filter.mp hf).2) : Fin 6 → Fin 6) := rfl
          conv_lhs => rw [hσ]
          rw [leviCivita_perm]
          rcases Int.units_eq_one_or (Equiv.Perm.sign
              (Equiv.ofBijective f (Finite.injective_iff_bijective.mp
                (Finset.mem_filter.mp hf).2))) with h | h <;> simp [h]
      rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num
    rw [hinj, hnon, add_zero]
  have h1 : e6DualScalar g C6 = 1 := by
    rw [e6DualScalar_def]
    simp only [g, Matrix.det_one, abs_one, Real.sqrt_one, inv_one, mul_one, C6]
    rw [hsum6]; norm_num
  have h120 : e6DualScalarPaper g C6 = 120 := by
    rw [e6DualScalarPaper_eq_mul_e6DualScalar, h1]; norm_num
  refine ⟨hg, hC0, h1, h120, ?_⟩
  rw [h1, h120]; norm_num

/-! ### 9. Section 6.2 `E₇` Generalized Vielbein `(3, 4)` Block (Equation `(6.4)`) -/

/-- Literal printed `56 × 56` `E₇` generalized vielbein from eq. `(6.4)` (`\label{bein7}`,
`main-M.tex:1187–1204`), omitting `(e.det)⁻¹` from block `(3, 4)`. -/
def e7VielbeinPrinted (e : Matrix (Fin 7) (Fin 7) ℝ) (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) : Matrix E7Index E7Index ℝ :=
  let s := (Real.sqrt |e.det|)⁻¹
  let eInvT := e⁻¹ᵀ
  let X := e7MixedTensor C3 V
  e7FromBlocks
    (s • e)
    (of fun μ p ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 7, e μ j * C3 j p.1.1 p.1.2)
    (of fun μ p ↦ s * ((2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ * (e μ p.1.1 * U p.1.2 - e μ p.1.2 * U p.1.1) +
      (4 * Real.sqrt 2)⁻¹ * ∑ j : Fin 7, e μ j * X j p.1.1 p.1.2))
    (of fun μ i₅ ↦ s * ((2⁻¹ : ℝ) * ∑ j : Fin 7, ∑ k : Fin 7, e μ j * C3 j i₅ k * U k -
      (24⁻¹ : ℝ) * ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7, e μ j * X j k l * C3 k l i₅))
    0
    (s • wedgeTwoMatrix eInvT)
    (of fun p q ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
      eInvT p.1.1 j₁ * eInvT p.1.2 j₂ * V j₁ j₂ q.1.1 q.1.2)
    (of fun p i₅ ↦ s * ((2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ * ∑ j : Fin 7,
        (eInvT p.1.1 j * eInvT p.1.2 i₅ - eInvT p.1.1 i₅ * eInvT p.1.2 j) * U j +
      (4 * Real.sqrt 2)⁻¹ * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
        eInvT p.1.1 j₁ * eInvT p.1.2 j₂ * X i₅ j₁ j₂))
    0
    0
    ((s * (e.det)⁻¹) • wedgeTwoMatrix e)
    (of fun p i₅ ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
      e p.1.1 j₁ * e p.1.2 j₂ * C3 j₁ j₂ i₅)
    0
    0
    0
    ((s * (e.det)⁻¹) • eInvT)

private lemma e7VielbeinPrinted_entry_eval :
    let e : Matrix (Fin 7) (Fin 7) ℝ := (2 : ℝ) • 1
    let C3 : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k ↦ leviCivita ![i, j, k, 3, 4, 5, 6]
    let p₁₂ : AntisymmPair 7 := AntisymmPair.mk' 1 2 (by decide)
    (e7VielbeinPrinted e C3 0 0 * e7SymplecticForm * (e7VielbeinPrinted e C3 0 0)ᵀ)
      (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) =
      ((16⁻¹ : ℝ) - 8) * (Real.sqrt 2)⁻¹ * (128⁻¹ : ℝ) := by
  let e : Matrix (Fin 7) (Fin 7) ℝ := (2 : ℝ) • 1
  let C3 : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k ↦ leviCivita ![i, j, k, 3, 4, 5, 6]
  let p₁₂ : AntisymmPair 7 := AntisymmPair.mk' 1 2 (by decide)
  have he_det : e.det = 128 := by simp [e]; norm_num
  have hC₁₂ : ∀ i j k, C3 j i k = -C3 i j k := fun i j k ↦ by
    have hsw : (![j, i, k, (3 : Fin 7), 4, 5, 6] : Fin 7 → Fin 7) =
        ![i, j, k, 3, 4, 5, 6] ∘ Equiv.swap (0 : Fin 7) 1 := by ext r; fin_cases r <;> rfl
    simpa only [C3, hsw] using
      leviCivita_swap ![i, j, k, 3, 4, 5, 6] (by decide : (0 : Fin 7) ≠ 1)
  have hC₂₃ : ∀ i j k, C3 i k j = -C3 i j k := fun i j k ↦ by
    have hsw : (![i, k, j, (3 : Fin 7), 4, 5, 6] : Fin 7 → Fin 7) =
        ![i, j, k, 3, 4, 5, 6] ∘ Equiv.swap (1 : Fin 7) 2 := by ext r; fin_cases r <;> rfl
    simpa only [C3, hsw] using
      leviCivita_swap ![i, j, k, 3, 4, 5, 6] (by decide : (1 : Fin 7) ≠ 2)
  have hC012 : C3 0 1 2 = 1 := by
    have hid : (![(0 : Fin 7), 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) = id := by
      ext r; fin_cases r <;> rfl
    simpa only [C3, hid] using leviCivita_id 7
  have hC120 : C3 1 2 0 = 1 := by
    calc C3 1 2 0 = -C3 1 0 2 := hC₂₃ 1 0 2
      _ = C3 0 1 2 := by rw [hC₁₂ 0 1 2]; ring
      _ = 1 := hC012
  let s : ℝ := (Real.sqrt |e.det|)⁻¹
  have hs_sq : s * s = (128⁻¹ : ℝ) := by
    dsimp [s]; rw [he_det, show |(128 : ℝ)| = 128 by norm_num, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
  let B₁₁ : Matrix (Fin 7) (Fin 7) ℝ := s • e
  let B₁₂ : Matrix (Fin 7) (AntisymmPair 7) ℝ :=
    of fun μ p ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 7, e μ j * C3 j p.1.1 p.1.2
  let B₂₂ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ := s • wedgeTwoMatrix e⁻¹ᵀ
  let B₃₃ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ :=
    (s * (e.det)⁻¹) • wedgeTwoMatrix e
  let B₃₄ : Matrix (AntisymmPair 7) (Fin 7) ℝ :=
    of fun p i₅ ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
      e p.1.1 j₁ * e p.1.2 j₂ * C3 j₁ j₂ i₅
  let B₄₄ : Matrix (Fin 7) (Fin 7) ℝ := (s * (e.det)⁻¹) • e⁻¹ᵀ
  have hEpr : e7VielbeinPrinted e C3 0 0 =
      fromBlocks (fromBlocks B₁₁ B₁₂ 0 B₂₂) 0 0 (fromBlocks B₃₃ B₃₄ 0 B₄₄) := by
    rw [e7VielbeinPrinted, e7FromBlocks_def]
    congr 1
    · ext (i | i) (j | j) <;> simp [e7MixedTensor_apply]
    · ext (i | i) (j | j) <;> simp
  have hJ : e7SymplecticForm =
      fromBlocks 0 (fromBlocks 0 (1 : Matrix (Fin 7) (Fin 7) ℝ) (-1) 0)
        (fromBlocks 0 (1 : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) (-1) 0) 0 := by
    rw [e7SymplecticForm_def, e7FromBlocks_def, fromBlocks_zero, fromBlocks_zero]
  have hw2 : wedgeTwoMatrix e =
      (4 : ℝ) • (1 : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) := by
    ext p q
    rw [wedgeTwoMatrix_apply, Matrix.smul_apply, smul_eq_mul, ← wedgeTwoMatrix_one 7,
      wedgeTwoMatrix_apply]
    simp only [e, Matrix.smul_apply, smul_eq_mul]
    ring
  have hprod_eq : (e7VielbeinPrinted e C3 0 0 * e7SymplecticForm *
      (e7VielbeinPrinted e C3 0 0)ᵀ) (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) =
      (-(B₁₂ * B₃₃ᵀ) + B₁₁ * B₃₄ᵀ) 0 p₁₂ := by
    rw [hEpr, hJ]
    simp only [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, transpose_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      fromBlocks_apply₁₂, fromBlocks_apply₁₁]
  have hterm1 : (-(B₁₂ * B₃₃ᵀ)) 0 p₁₂ = (16⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ * (128⁻¹ : ℝ) := by
    rw [Matrix.neg_apply, Matrix.mul_apply]
    have hB33T : ∀ q, B₃₃ᵀ q p₁₂ =
        (s * (128 : ℝ)⁻¹ * 4) * (1 : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) p₁₂ q := by
      intro q
      simp only [B₃₃, he_det, transpose_apply, hw2]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hB33T]
    rw [Finset.sum_eq_single p₁₂]
    · have hB12 : B₁₂ 0 p₁₂ = -(Real.sqrt 2)⁻¹ * s * 2 := by
        simp only [B₁₂, of_apply, p₁₂, AntisymmPair.mk'_fst, AntisymmPair.mk'_snd]
        rw [Finset.sum_eq_single 0]
        · have he00 : e 0 0 * C3 0 1 2 = 2 := by simp [e, hC012]
          rw [he00]
        · intro j _ hj; simp [e, hj.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp only [Matrix.one_apply_eq, mul_one, hB12]
      calc -(-(Real.sqrt 2)⁻¹ * s * 2 * (s * (128 : ℝ)⁻¹ * 4))
          = (16⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ * (s * s) := by ring
        _ = (16⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ * (128⁻¹ : ℝ) := by rw [hs_sq]
    · intro q _ hq; simp [hq.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hterm2 : (B₁₁ * B₃₄ᵀ) 0 p₁₂ = -8 * (Real.sqrt 2)⁻¹ * (128⁻¹ : ℝ) := by
    rw [Matrix.mul_apply]
    have hB11 : ∀ k, B₁₁ 0 k = (s * 2) * (1 : Matrix (Fin 7) (Fin 7) ℝ) 0 k := fun k ↦ by
      simp [B₁₁, e, mul_assoc]
    simp_rw [hB11]
    rw [Finset.sum_eq_single 0]
    · have hB34 : B₃₄ᵀ 0 p₁₂ = -(Real.sqrt 2)⁻¹ * s * 4 := by
        simp only [B₃₄, transpose_apply, of_apply, p₁₂, AntisymmPair.mk'_fst, AntisymmPair.mk'_snd]
        rw [Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single 2]
          · have he12 : e 1 1 * e 2 2 * C3 1 2 0 = 4 := by
              simp only [e, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hC120]
              norm_num
            rw [he12]
          · intro j₂ _ hj₂; simp [e, hj₂.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j₁ _ hj₁; simp [e, hj₁.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp only [Matrix.one_apply_eq, mul_one, hB34]
      calc s * 2 * (-(Real.sqrt 2)⁻¹ * s * 4) = -8 * (Real.sqrt 2)⁻¹ * (s * s) := by ring
        _ = -8 * (Real.sqrt 2)⁻¹ * (128⁻¹ : ℝ) := by rw [hs_sq]
    · intro k _ hk; simp [hk.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hprod_eq.trans (by rw [Matrix.add_apply, hterm1, hterm2]; ring)

/-- On `e = 2 • 1` (`e.det = 128 > 0`) and `C3_{ijk} = ε_{ijk3456}` (`C3 0 1 2 = 1`),
`V = 0`, `U = 0`, the repaired `e7Vielbein` satisfies `E * Ω * Eᵀ = (128⁻¹ * 128⁻¹) • Ω`
(zero at `(0, (1, 2))`), whereas `e7VielbeinPrinted` violates `E_pr * Ω * E_prᵀ = c • Ω` for every
`c : ℝ`, with `(E_pr * Ω * E_prᵀ)_{0, (1, 2)} = ((16⁻¹ - 8) * (√2)⁻¹ * 128⁻¹) ≠ 0`. -/
theorem e7VielbeinPrinted_counterexample :
    let e : Matrix (Fin 7) (Fin 7) ℝ := (2 : ℝ) • 1
    let C3 : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k ↦ leviCivita ![i, j, k, 3, 4, 5, 6]
    let p₁₂ : AntisymmPair 7 := AntisymmPair.mk' 1 2 (by decide)
    let E := e7Vielbein e C3 0 0
    let Epr := e7VielbeinPrinted e C3 0 0
    0 < e.det ∧ IsUnit e.det ∧
      (∀ i j k, C3 j i k = -C3 i j k) ∧ (∀ i j k, C3 i k j = -C3 i j k) ∧ C3 0 1 2 = 1 ∧
      (E * e7SymplecticForm * Eᵀ) (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) = 0 ∧
      (Epr * e7SymplecticForm * Eprᵀ) (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) =
        ((16⁻¹ : ℝ) - 8) * (Real.sqrt 2)⁻¹ * (128⁻¹ : ℝ) ∧
      (Epr * e7SymplecticForm * Eprᵀ) (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) ≠ 0 ∧
      ∀ c : ℝ, Epr * e7SymplecticForm * Eprᵀ ≠ c • e7SymplecticForm := by
  let e : Matrix (Fin 7) (Fin 7) ℝ := (2 : ℝ) • 1
  let C3 : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k ↦ leviCivita ![i, j, k, 3, 4, 5, 6]
  let p₁₂ : AntisymmPair 7 := AntisymmPair.mk' 1 2 (by decide)
  have he_det : e.det = 128 := by simp [e]; norm_num
  have he_pos : 0 < e.det := by rw [he_det]; norm_num
  have he_unit : IsUnit e.det := isUnit_iff_ne_zero.mpr he_pos.ne'
  have hC₁₂ : ∀ i j k, C3 j i k = -C3 i j k := fun i j k ↦ by
    have hsw : (![j, i, k, (3 : Fin 7), 4, 5, 6] : Fin 7 → Fin 7) =
        ![i, j, k, 3, 4, 5, 6] ∘ Equiv.swap (0 : Fin 7) 1 := by ext r; fin_cases r <;> rfl
    simpa only [C3, hsw] using
      leviCivita_swap ![i, j, k, 3, 4, 5, 6] (by decide : (0 : Fin 7) ≠ 1)
  have hC₂₃ : ∀ i j k, C3 i k j = -C3 i j k := fun i j k ↦ by
    have hsw : (![i, k, j, (3 : Fin 7), 4, 5, 6] : Fin 7 → Fin 7) =
        ![i, j, k, 3, 4, 5, 6] ∘ Equiv.swap (1 : Fin 7) 2 := by ext r; fin_cases r <;> rfl
    simpa only [C3, hsw] using
      leviCivita_swap ![i, j, k, 3, 4, 5, 6] (by decide : (1 : Fin 7) ≠ 2)
  have hC012 : C3 0 1 2 = 1 := by
    have hid : (![(0 : Fin 7), 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) = id := by
      ext r; fin_cases r <;> rfl
    simpa only [C3, hid] using leviCivita_id 7
  have hJ_zero : e7SymplecticForm (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) = 0 := by
    rw [e7SymplecticForm_def, e7FromBlocks_def]
    simp
  have hrep_zero : (e7Vielbein e C3 0 0 * e7SymplecticForm * (e7Vielbein e C3 0 0)ᵀ)
      (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) = 0 := by
    rw [e7Vielbein_symplectic_zeroVU he_unit hC₁₂ hC₂₃, Matrix.smul_apply, smul_eq_mul,
      hJ_zero, mul_zero]
  have hval : (e7VielbeinPrinted e C3 0 0 * e7SymplecticForm * (e7VielbeinPrinted e C3 0 0)ᵀ)
      (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) =
      ((16⁻¹ : ℝ) - 8) * (Real.sqrt 2)⁻¹ * (128⁻¹ : ℝ) :=
    e7VielbeinPrinted_entry_eval
  have hne0 : (e7VielbeinPrinted e C3 0 0 * e7SymplecticForm * (e7VielbeinPrinted e C3 0 0)ᵀ)
      (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl p₁₂)) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'))
      (by norm_num)
  refine ⟨he_pos, he_unit, hC₁₂, hC₂₃, hC012, hrep_zero, hval, hne0, fun c hc ↦ ?_⟩
  have h0 := congrFun (congrFun hc (Sum.inl (Sum.inl 0))) (Sum.inr (Sum.inl p₁₂))
  rw [Matrix.smul_apply, smul_eq_mul, hJ_zero, mul_zero] at h0
  exact hne0 h0

end Papers.arxiv_2211_08286

end
