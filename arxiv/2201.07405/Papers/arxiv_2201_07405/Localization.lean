module

public import Papers.arxiv_2201_07405.MainTheorems
public import Papers.arxiv_2201_07405.SpectralOps

/-!
# Power-Law Localization (`Corollaries \label{mthm3}` and `\label{mthm4}`)

Applications of the inverse-spectral and direct Nash–Moser reducibility theorems
(`main_theorem_inverse`, `main_theorem_direct`) to discrete operators with polynomial long-range
hopping `(T_φ u)_i = ∑_j φ(i - j) u_j`, proving inverse and direct power-law localization on
`ℓ²(ℤ^d)` and the quantitative hopping-decay threshold (`s > d + τ`).

## Main declarations

- **Algebra-independence and spectrum helpers**:
  `Papers.«arxiv-2201.07405».toL2CLM_congr_algebra`,
  `Papers.«arxiv-2201.07405».sobolevNorm_hoppingMatrix_eq`,
  `Papers.«arxiv-2201.07405».realSpectrum_eq_closure_range_of_ofReal`,
  `Papers.«arxiv-2201.07405».diagMatrix_eq_of_memDiagInf`.
- **Inverse power-law localization (`Corollary \label{mthm3}`)**:
  `Papers.«arxiv-2201.07405».powerLaw_localization_inverse`.
- **Quantitative hopping-decay threshold (Remark 2.3)**:
  `Papers.«arxiv-2201.07405».exists_hopping_params_of_gt_dim_add_tau`.
- **Direct power-law localization (`Corollary \label{mthm4}`)**:
  `Papers.«arxiv-2201.07405».powerLaw_localization_direct`.

## Source correspondence

- `main.tex`, Section 2.5 (lines 337–470):
  - Corollary `\label{mthm3}` (lines 353–446): `powerLaw_localization_inverse`.
  - Remark 2.3 (lines 373–385): `exists_hopping_params_of_gt_dim_add_tau`.
  - Corollary `\label{mthm4}` (lines 448–470): `powerLaw_localization_direct`.

## Formalization notes

- Because `Corollary \label{mthm3}` (line 361) and `Corollary \label{mthm4}` (line 456) inherit the
  `‖D_+‖_0` exponent `1 / (α - α₀)` from `Theorem \label{mthm1}` and `Theorem \label{mthm2}` at
  `α = s - d/2 - 5δ`, the literal bound `‖D - D'‖_0 ≤ C ‖T_φ‖_{s - d/2 - δ}^{1/(s - d/2 - 5δ - α₀)}`
  fails when `0 < s - d/2 - 5δ - α₀ < 1` (see `not_mthm3_literal_Ddiff_exponent_fin1` in
  `LocalizationErratum.lean`). The repaired bound `‖D' - D‖_0 ≤ C ‖T_φ‖_{s - d/2 - δ}` holds
  unconditionally and implies the literal exponent whenever `1 ≤ s - d/2 - 5δ - α₀`.
-/

@[expose] public section

open scoped BoundedContinuousFunction Topology
open Filter

namespace Papers.arxiv_2201_07405

local notation "ℓ²(" d ")" => lp (fun _ : Fin d → ℤ ↦ ℂ) 2

/-! ### 1. Algebra-independence and real-spectrum helpers -/

section Helpers

/-- The bounded operator `toL2CLM hα₀ hA` on `ℓ²(ℤ^d)` depends only on the matrix entries `A`, not
on the ambient sequence Banach algebra `B`. -/
theorem toL2CLM_congr_algebra {d : ℕ} {B₁ B₂ : Type*}
    [NormedCommRing B₁] [NormedAlgebra ℂ B₁] [CompleteSpace B₁] [NormOneClass B₁]
    [TransInvSeqBanachAlgebra d B₁]
    [NormedCommRing B₂] [NormedAlgebra ℂ B₂] [CompleteSpace B₂] [NormOneClass B₂]
    [TransInvSeqBanachAlgebra d B₂]
    {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA₁ : MemSobolev B₁ α₀ A) (hA₂ : MemSobolev B₂ α₀ A) :
    toL2CLM hα₀ hA₁ = toL2CLM hα₀ hA₂ := by
  ext u i; rfl

/-- The Sobolev norm of `hoppingMatrix φ` is independent of the ambient sequence Banach algebra. -/
theorem sobolevNorm_hoppingMatrix_eq {d : ℕ} {B₁ B₂ : Type*}
    [NormedCommRing B₁] [NormedAlgebra ℂ B₁] [CompleteSpace B₁] [NormOneClass B₁]
    [TransInvSeqBanachAlgebra d B₁]
    [NormedCommRing B₂] [NormedAlgebra ℂ B₂] [CompleteSpace B₂] [NormOneClass B₂]
    [TransInvSeqBanachAlgebra d B₂]
    (φ : (Fin d → ℤ) → ℝ) (s : ℝ) :
    sobolevNorm B₁ s (hoppingMatrix φ) = sobolevNorm B₂ s (hoppingMatrix φ) := by
  rw [sobolevNorm_def, sobolevNorm_def]
  simp only [norm_diagElem_hoppingMatrix]

/-- Pulling back `closure (Set.range (fun i ↦ (r i : ℂ)))` along `Complex.ofReal` recovers
`closure (Set.range r)`. -/
theorem realSpectrum_eq_closure_range_of_ofReal {ι : Type*} {S : Set ℂ} (r : ι → ℝ)
    (hS : S = closure (Set.range fun i ↦ (r i : ℂ))) :
    {t : ℝ | (t : ℂ) ∈ S} = closure (Set.range r) := by
  rw [hS]
  have hrange : Set.range (fun i ↦ (r i : ℂ)) = Complex.ofReal '' Set.range r := by
    ext z; simp [Set.mem_image, Set.mem_range]
  rw [hrange, Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq]
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨u, hu, hut⟩ ↦ (Complex.ofReal_injective hut) ▸ hu, fun ht ↦ ⟨t, ht, rfl⟩⟩

/-- Every matrix in `MemDiagInf B` coincides with the diagonal matrix of its main diagonal. -/
theorem diagMatrix_eq_of_memDiagInf {d : ℕ} {B : Type*}
    [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
    [TransInvSeqBanachAlgebra d B] {D : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hD : MemDiagInf B D) :
    D = diagMatrix fun i ↦ D i i := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · have h0 := congrFun (congrFun hD.2 i) j
    simpa [mainDiag_apply, hij] using h0.symm

end Helpers

/-! ### 2. Inverse power-law localization (`Corollary \label{mthm3}`) and Remark 2.3 -/

section InverseLocalization

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- Inverse power-law localization for polynomial long-range hopping operators: for `α₀ > d / 2`,
`τ > 0`, `δ > 0`, and `s > α₀ + τ + d / 2 + 12δ`, there exists `C = C(s, d, δ, τ, α₀) > 0` such
that for every `γ > 0`, there exists `ε₀ = ε₀(s, d, δ, τ, γ, α₀) > 0` with the following property:
for every `p ∈ DC_B(τ, γ)` and every real hopping profile `φ` with `|φ k| ≤ ‖k‖^{-s}` (`k ≠ 0`) and
`‖T_φ‖_{s - d/2 - δ} ≤ ε₀` (in particular when `φ 0 = 0`), there exists a modified diagonal
potential `p'` with `D' - D ∈ ℳ_0^∞` and `‖D' - D‖_0 ≤ C ‖T_φ‖_{s - d/2 - δ}` (also obeying the
exponent `1 / (s - d/2 - 5δ - α₀)` whenever `1 ≤ s - d/2 - 5δ - α₀`) such that `H' = T_φ + D'` has
a complete set of eigenfunctions `{e_k}` with eigenvalues `{p k}` and polynomial decay
`‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + τ + d/2 + 12δ}`. Moreover, if `p` is real-valued, then `p'` is
real-valued, `H'.spectrum = closure (Set.range p)`, `H'.pointSpectrum = Set.range p`, and if `φ` is
also even then `H'` is self-adjoint. -/
theorem powerLaw_localization_inverse {α₀ τ δ s : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hτ : 0 < τ)
    (hδ : 0 < δ) (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s) :
    ∃ C > 0, ∀ {γ : ℝ}, 0 < γ → ∃ ε₀ > 0,
      ∀ {p : (Fin d → ℤ) → ℂ} {φ : (Fin d → ℤ) → ℝ},
        IsDistalSeq B τ γ p →
        (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
        sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ≤ ε₀ →
        let hTα₀ : MemSobolev B α₀ (hoppingMatrix φ) :=
          memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
            (by linarith)
        ∃ p' : (Fin d → ℤ) → ℂ,
          let Ddiff := diagMatrix fun i ↦ p' i - p i
          let H' := perturbedDiagPMap (toL2CLM hα₀ hTα₀) p'
          MemDiagInf B Ddiff ∧
          sobolevNorm B 0 Ddiff ≤ C * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ∧
          (1 ≤ s - (d : ℝ) / 2 - 5 * δ - α₀ →
            sobolevNorm B 0 Ddiff ≤
              C * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ^
                (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀))) ∧
          (∃ e : (Fin d → ℤ) → ℓ²(d),
            HasCompleteEigenfunctions H' e p ∧
            ∀ k i : Fin d → ℤ,
              ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
          ((∀ i, (p i).im = 0) →
            (∀ i, (p' i).im = 0) ∧
            H'.spectrum = closure (Set.range p) ∧
            H'.pointSpectrum = Set.range p ∧
            ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H')) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  set α : ℝ := s - (d : ℝ) / 2 - 5 * δ
  have hα : α₀ + τ + 7 * δ < α := by dsimp only [α]; linarith
  have hα_sub : 0 < α - α₀ := by linarith
  have hα4 : α + 4 * δ = s - (d : ℝ) / 2 - δ := by dsimp only [α]; ring
  have hs₀_gt : α₀ < α - τ - 7 * δ := by linarith
  obtain ⟨C, hC_pos, hinv⟩ := main_theorem_inverse (d := d) (B := B) hδ hα₀ hτ hα
  refine ⟨C, hC_pos, fun {γ} hγ ↦ ?_⟩
  obtain ⟨ε₁, hε₁_pos, hmain⟩ := hinv hγ
  set ε₀ : ℝ := min ε₁ ((C⁻¹) ^ ((α - α₀) / δ))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (Real.rpow_pos_of_pos (inv_pos.mpr hC_pos) _)
  refine ⟨ε₀, hε₀_pos, fun {p φ} hp hdecay hT_le ↦ ?_⟩
  have hT_mem : MemSobolev B (α + 4 * δ) (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hdecay (by linarith) (by linarith)
  have hT_le₁ : sobolevNorm B (α + 4 * δ) (hoppingMatrix φ) ≤ ε₁ := by
    rw [hα4]; exact hT_le.trans (min_le_left _ _)
  obtain ⟨Qp, Qpinv, Dp, hQp_s₀, hQpi_s₀, hDp, hQpiQp, hQpQpi, _, hinter, _, _,
    hQp_bd, _, hDp_bd, hDp_lit, hreal, hunitary⟩ := hmain hp hT_mem hT_le₁
  let p' : (Fin d → ℤ) → ℂ := fun i ↦ p i + Dp i i
  have hDp_eq : Dp = diagMatrix fun i ↦ p' i - p i := by
    have h1 := diagMatrix_eq_of_memDiagInf hDp
    have h2 : (fun i ↦ Dp i i) = fun i ↦ p' i - p i := funext fun i ↦ by dsimp only [p']; ring
    rwa [h2] at h1
  have hTα₀ : MemSobolev B α₀ (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hdecay hα₀_pos.le (by linarith)
  have hQp_α₀ : MemSobolev B α₀ Qp := hQp_s₀.mono hα₀_pos.le hs₀_gt.le
  have hQpi_α₀ : MemSobolev B α₀ Qpinv := hQpi_s₀.mono hα₀_pos.le hs₀_gt.le
  have hdiff_α₀ : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i) :=
    hDp_eq ▸ hDp.1 α₀ hα₀_pos.le
  have hinter' : mulMatrix (hoppingMatrix φ + diagMatrix fun i ↦ p' i - p i) Qp =
      -commMatrix (diagMatrix p) Qp := by rwa [← hDp_eq]
  have hQp_norm_le2 : sobolevNorm B (α - τ - 7 * δ) Qp ≤ 2 := by
    have hQsub_le1 : sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix d) ≤ 1 := by
      have hT_le2 : sobolevNorm B (α + 4 * δ) (hoppingMatrix φ) ≤ (C⁻¹) ^ ((α - α₀) / δ) := by
        rw [hα4]; exact hT_le.trans (min_le_right _ _)
      have hpow := Real.rpow_le_rpow (sobolevNorm_nonneg _ _) hT_le2 (div_pos hδ hα_sub).le
      rw [← Real.rpow_mul (inv_nonneg.mpr hC_pos.le),
        show ((α - α₀) / δ) * (δ / (α - α₀)) = 1 by field_simp [hδ.ne', hα_sub.ne'],
        Real.rpow_one] at hpow
      calc sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix d)
          ≤ C * sobolevNorm B (α + 4 * δ) (hoppingMatrix φ) ^ (δ / (α - α₀)) := hQp_bd
        _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hpow hC_pos.le
        _ = 1 := mul_inv_cancel₀ hC_pos.ne'
    have hI_s₀ : MemSobolev B (α - τ - 7 * δ) (idMatrix d) :=
      memSobolev_idMatrix (hα₀_pos.trans hs₀_gt).le
    have hdecomp : Qp = (Qp - idMatrix d) + idMatrix d := by abel
    calc sobolevNorm B (α - τ - 7 * δ) Qp
        = sobolevNorm B (α - τ - 7 * δ) ((Qp - idMatrix d) + idMatrix d) := by rw [← hdecomp]
      _ ≤ sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix d) +
            sobolevNorm B (α - τ - 7 * δ) (idMatrix d) :=
          sobolevNorm_add_le (hQp_s₀.sub hI_s₀) hI_s₀
      _ ≤ 1 + 1 := by rw [sobolevNorm_idMatrix]; linarith
      _ = 2 := by norm_num
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · exact hDp_eq ▸ hDp
  · rw [← hDp_eq, ← hα4]; exact hDp_bd
  · intro hge1
    rw [← hDp_eq, ← hα4]; exact hDp_lit hge1
  · refine ⟨fun k ↦ toL2CLM hα₀ hQp_α₀ (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ)),
      hasCompleteEigenfunctions_perturbedDiagPMap hα₀ hTα₀ hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter', fun k i ↦ ?_⟩
    have h1 := norm_eigenfunction_apply_le hα₀ hQp_α₀ hQp_s₀ hQp_norm_le2 k i
    rwa [show -(α - τ - 7 * δ) = -s + τ + (d : ℝ) / 2 + 12 * δ by dsimp only [α]; ring] at h1
  · intro hpr
    have hDp_real : IsRealMatrix Dp := (hreal hpr (isRealMatrix_hoppingMatrix φ)).1
    refine ⟨fun i ↦ by simp [p', hpr i, hDp_real i i],
      spectrum_perturbedDiagPMap_of_real hα₀ hTα₀ hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hpr,
      pointSpectrum_perturbedDiagPMap_of_real hα₀ hTα₀ hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hpr,
      fun heven ↦ ?_⟩
    have hTsym : IsSymmMatrix (hoppingMatrix φ) := (isSymmMatrix_hoppingMatrix_iff φ).mpr heven
    obtain ⟨hU_s₀, hUr, hUtU, hUUt, hinterU, _, _, _⟩ :=
      hunitary hpr (isRealMatrix_hoppingMatrix φ) hTsym
    have hinterU' : mulMatrix (hoppingMatrix φ + diagMatrix fun i ↦ p' i - p i)
        (unitaryMatrixOf B Qp) = -commMatrix (diagMatrix p) (unitaryMatrixOf B Qp) := by
      rwa [← hDp_eq]
    exact isSelfAdjoint_perturbedDiagPMap_of_unitary hα₀ hTα₀
      (hU_s₀.mono hα₀_pos.le hs₀_gt.le) hUr hUtU hUUt hdiff_α₀ hinterU' hpr

/-- Quantitative hopping-decay threshold: for any hopping decay exponent `s > d + τ`, there exist
`δ > 0` and `α₀ > d / 2` satisfying `α₀ + τ + d / 2 + 12δ < s`. -/
theorem exists_hopping_params_of_gt_dim_add_tau {d : ℕ} {τ s : ℝ} (hs : (d : ℝ) + τ < s) :
    ∃ δ α₀ : ℝ, 0 < δ ∧ (d : ℝ) / 2 < α₀ ∧ α₀ + τ + (d : ℝ) / 2 + 12 * δ < s := by
  set ζ : ℝ := s - (d : ℝ) - τ
  have hζ : 0 < ζ := by dsimp only [ζ]; linarith
  refine ⟨ζ / 100, (d : ℝ) / 2 + ζ / 10, by linarith, by linarith, ?_⟩
  dsimp only [ζ]; linarith

end InverseLocalization

/-! ### 3. Direct power-law localization (`Corollary \label{mthm4}`) -/

section DirectLocalization

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- Direct power-law localization under perturbative distality stability: for `α₀ > d / 2`, `τ > 0`,
`δ > 0`, and `s > α₀ + τ + d / 2 + 12δ`, there exists `C = C(s, d, δ, τ, α₀) > 0` such that for
every `γ > 0` and `η > 0`, there exists `ε₀ = ε₀(η, s, d, δ, τ, γ, α₀) > 0` with the following
property: if `D + P ∈ DC_B(τ, γ)` for every diagonal `P ∈ ℳ_0^∞` with `‖P‖_0 ≤ η`, and `φ`
satisfies `|φ k| ≤ ‖k‖^{-s}` (`k ≠ 0`) with `‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, then there exists `p'` with
`D' - D ∈ ℳ_0^∞` and `‖D' - D‖_0 ≤ C ‖T_φ‖_{s - d/2 - δ}` (also obeying the exponent
`1 / (s - d/2 - 5δ - α₀)` whenever `1 ≤ s - d/2 - 5δ - α₀`) such that `H = T_φ + D` has a complete
set of eigenfunctions `{e_k}` with eigenvalues `{p' k}` and polynomial decay
`‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + τ + d/2 + 12δ}`. Moreover, if `p` is real-valued, then `p'` is
real-valued, `H.spectrum = closure (Set.range p')`, `H.pointSpectrum = Set.range p'`, and if `φ` is
even then `H` is self-adjoint. -/
theorem powerLaw_localization_direct {α₀ τ δ s : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hτ : 0 < τ)
    (hδ : 0 < δ) (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s) :
    ∃ C > 0, ∀ {γ η : ℝ}, 0 < γ → 0 < η → ∃ ε₀ > 0,
      ∀ {p : (Fin d → ℤ) → ℂ} {φ : (Fin d → ℤ) → ℝ},
        (∀ P : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemDiagInf B P → sobolevNorm B 0 P ≤ η →
          IsDistalSeq B τ γ (fun i ↦ p i + P i i)) →
        (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
        sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ≤ ε₀ →
        let hTα₀ : MemSobolev B α₀ (hoppingMatrix φ) :=
          memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
            (by linarith)
        let H := perturbedDiagPMap (toL2CLM hα₀ hTα₀) p
        ∃ p' : (Fin d → ℤ) → ℂ,
          let Ddiff := diagMatrix fun i ↦ p' i - p i
          MemDiagInf B Ddiff ∧
          sobolevNorm B 0 Ddiff ≤ C * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ∧
          (1 ≤ s - (d : ℝ) / 2 - 5 * δ - α₀ →
            sobolevNorm B 0 Ddiff ≤
              C * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ^
                (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀))) ∧
          (∃ e : (Fin d → ℤ) → ℓ²(d),
            HasCompleteEigenfunctions H e p' ∧
            ∀ k i : Fin d → ℤ,
              ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
          ((∀ i, (p i).im = 0) →
            (∀ i, (p' i).im = 0) ∧
            H.spectrum = closure (Set.range p') ∧
            H.pointSpectrum = Set.range p' ∧
            ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H)) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  set α : ℝ := s - (d : ℝ) / 2 - 5 * δ
  have hα : α₀ + τ + 7 * δ < α := by dsimp only [α]; linarith
  have hα_sub : 0 < α - α₀ := by linarith
  have hα4 : α + 4 * δ = s - (d : ℝ) / 2 - δ := by dsimp only [α]; ring
  have hs₀_gt : α₀ < α - τ - 7 * δ := by linarith
  obtain ⟨C, hC_pos, hdir⟩ := main_theorem_direct (d := d) (B := B) hδ hα₀ hτ hα
  refine ⟨C, hC_pos, fun {γ η} hγ hη ↦ ?_⟩
  obtain ⟨ε₁, hε₁_pos, hmain⟩ := hdir hγ hη
  set ε₀ : ℝ := min ε₁ ((C⁻¹) ^ ((α - α₀) / δ))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (Real.rpow_pos_of_pos (inv_pos.mpr hC_pos) _)
  refine ⟨ε₀, hε₀_pos, fun {p φ} hp_pert hdecay hT_le ↦ ?_⟩
  have hT_mem : MemSobolev B (α + 4 * δ) (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hdecay (by linarith) (by linarith)
  have hT_le₁ : sobolevNorm B (α + 4 * δ) (hoppingMatrix φ) ≤ ε₁ := by
    rw [hα4]; exact hT_le.trans (min_le_left _ _)
  obtain ⟨Qp, Qpinv, Dp, hQp_s₀, hQpi_s₀, hDp, hQpiQp, hQpQpi, _, hinter, _, _,
    hQp_bd, _, hDp_bd, hDp_lit, hreal, hunitary⟩ := hmain hp_pert hT_mem hT_le₁
  let p' : (Fin d → ℤ) → ℂ := fun i ↦ p i + Dp i i
  have hDp_eq : Dp = diagMatrix fun i ↦ p' i - p i := by
    have h1 := diagMatrix_eq_of_memDiagInf hDp
    have h2 : (fun i ↦ Dp i i) = fun i ↦ p' i - p i := funext fun i ↦ by dsimp only [p']; ring
    rwa [h2] at h1
  have hnegDp_eq : -Dp = diagMatrix fun i ↦ p i - p' i := by
    rw [hDp_eq]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hTα₀ : MemSobolev B α₀ (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hdecay hα₀_pos.le (by linarith)
  have hQp_α₀ : MemSobolev B α₀ Qp := hQp_s₀.mono hα₀_pos.le hs₀_gt.le
  have hQpi_α₀ : MemSobolev B α₀ Qpinv := hQpi_s₀.mono hα₀_pos.le hs₀_gt.le
  have hdiff_α₀ : MemSobolev B α₀ (diagMatrix fun i ↦ p i - p' i) :=
    hnegDp_eq ▸ (hDp.1 α₀ hα₀_pos.le).neg
  have hinter' : mulMatrix (hoppingMatrix φ + diagMatrix fun i ↦ p i - p' i) Qp =
      -commMatrix (diagMatrix p') Qp := by
    rw [← hnegDp_eq, ← sub_eq_add_neg]; exact hinter
  have hQp_norm_le2 : sobolevNorm B (α - τ - 7 * δ) Qp ≤ 2 := by
    have hQsub_le1 : sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix d) ≤ 1 := by
      have hT_le2 : sobolevNorm B (α + 4 * δ) (hoppingMatrix φ) ≤ (C⁻¹) ^ ((α - α₀) / δ) := by
        rw [hα4]; exact hT_le.trans (min_le_right _ _)
      have hpow := Real.rpow_le_rpow (sobolevNorm_nonneg _ _) hT_le2 (div_pos hδ hα_sub).le
      rw [← Real.rpow_mul (inv_nonneg.mpr hC_pos.le),
        show ((α - α₀) / δ) * (δ / (α - α₀)) = 1 by field_simp [hδ.ne', hα_sub.ne'],
        Real.rpow_one] at hpow
      calc sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix d)
          ≤ C * sobolevNorm B (α + 4 * δ) (hoppingMatrix φ) ^ (δ / (α - α₀)) := hQp_bd
        _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hpow hC_pos.le
        _ = 1 := mul_inv_cancel₀ hC_pos.ne'
    have hI_s₀ : MemSobolev B (α - τ - 7 * δ) (idMatrix d) :=
      memSobolev_idMatrix (hα₀_pos.trans hs₀_gt).le
    have hdecomp : Qp = (Qp - idMatrix d) + idMatrix d := by abel
    calc sobolevNorm B (α - τ - 7 * δ) Qp
        = sobolevNorm B (α - τ - 7 * δ) ((Qp - idMatrix d) + idMatrix d) := by rw [← hdecomp]
      _ ≤ sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix d) +
            sobolevNorm B (α - τ - 7 * δ) (idMatrix d) :=
          sobolevNorm_add_le (hQp_s₀.sub hI_s₀) hI_s₀
      _ ≤ 1 + 1 := by rw [sobolevNorm_idMatrix]; linarith
      _ = 2 := by norm_num
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · exact hDp_eq ▸ hDp
  · rw [← hDp_eq, ← hα4]; exact hDp_bd
  · intro hge1
    rw [← hDp_eq, ← hα4]; exact hDp_lit hge1
  · refine ⟨fun k ↦ toL2CLM hα₀ hQp_α₀ (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ)),
      hasCompleteEigenfunctions_perturbedDiagPMap hα₀ hTα₀ hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter', fun k i ↦ ?_⟩
    have h1 := norm_eigenfunction_apply_le hα₀ hQp_α₀ hQp_s₀ hQp_norm_le2 k i
    rwa [show -(α - τ - 7 * δ) = -s + τ + (d : ℝ) / 2 + 12 * δ by dsimp only [α]; ring] at h1
  · intro hpr
    have hDp_real : IsRealMatrix Dp := (hreal hpr (isRealMatrix_hoppingMatrix φ)).1
    have hp'_real : ∀ i, (p' i).im = 0 := fun i ↦ by simp [p', hpr i, hDp_real i i]
    refine ⟨hp'_real,
      spectrum_perturbedDiagPMap_of_real hα₀ hTα₀ hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hp'_real,
      pointSpectrum_perturbedDiagPMap_of_real hα₀ hTα₀ hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hp'_real,
      fun heven ↦ ?_⟩
    have hTsym : IsSymmMatrix (hoppingMatrix φ) := (isSymmMatrix_hoppingMatrix_iff φ).mpr heven
    obtain ⟨hU_s₀, hUr, hUtU, hUUt, hinterU, _, _, _⟩ :=
      hunitary hpr (isRealMatrix_hoppingMatrix φ) hTsym
    have hinterU' : mulMatrix (hoppingMatrix φ + diagMatrix fun i ↦ p i - p' i)
        (unitaryMatrixOf B Qp) = -commMatrix (diagMatrix p') (unitaryMatrixOf B Qp) := by
      rw [← hnegDp_eq, ← sub_eq_add_neg]; exact hinterU
    exact isSelfAdjoint_perturbedDiagPMap_of_unitary hα₀ hTα₀
      (hU_s₀.mono hα₀_pos.le hs₀_gt.le) hUr hUtU hUUt hdiff_α₀ hinterU' hp'_real

end DirectLocalization

end Papers.arxiv_2201_07405
end
