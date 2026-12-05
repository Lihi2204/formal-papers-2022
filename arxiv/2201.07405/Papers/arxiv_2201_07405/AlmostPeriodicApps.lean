module

public import Papers.arxiv_2201_07405.LimitPeriodic
public import Papers.arxiv_2201_07405.Localization
public import Papers.arxiv_2201_07405.QuasiPeriodicAlgebras

/-!
# Almost-Periodic Operator Applications (Example 2.5, Corollary 2.7, Example 2.11)

Concrete applications of Corollaries 2.3 (`\label{mthm3}`) and 2.4 (`\label{mthm4}`) to
limit-periodic and quasi-periodic operators with polynomial long-range hopping:
- **Example 2.5 / Corollary 2.6** (`limitPeriodic_powerLaw_localization`): Pöschel's limit-periodic
  Banach algebra `𝔏` produces polynomially localized operators whose spectrum is `[0, 1]` or the
  zero-measure ternary Cantor set.
- **Corollary 2.7 (`\label{mthm5}`)** (`quasiPeriodic_powerLaw_localization_inverse`,
  `quasiPeriodic_powerLaw_localization_direct`): inverse and direct power-law localization for
  quasi-periodic potentials over an arbitrary translation-invariant function Banach algebra `𝔉`.
- **Example 2.11 / Corollary 2.13** (`fractBV`, `discontinuous_sawtooth_powerLaw_localization`):
  inverse power-law localization for Craig's discontinuous sawtooth potential `x ↦ x mod 1` in the
  `1`-periodic bounded-variation algebra `ℑ = PeriodicBV`.

## Main declarations

- **Example 2.5 / Corollary 2.6**:
  `Papers.arxiv_2201_07405.limitPeriodic_powerLaw_localization`.
- **Corollary 2.7 (`\label{mthm5}`)**:
  `Papers.arxiv_2201_07405.quasiPeriodic_powerLaw_localization_inverse`,
  `Papers.arxiv_2201_07405.quasiPeriodic_powerLaw_localization_direct`.
- **Example 2.11 / Corollary 2.13**:
  `Papers.arxiv_2201_07405.fractBV`,
  `Papers.arxiv_2201_07405.fractBV_toFun`,
  `Papers.arxiv_2201_07405.discontinuous_sawtooth_powerLaw_localization`.

## Source correspondence

- `main.tex`, Section 2.6:
  - Example 2.5 and Corollary 2.6 (lines 473–511): `limitPeriodic_powerLaw_localization`.
  - Corollary 2.7 (`\label{mthm5}`, lines 524–548): `quasiPeriodic_powerLaw_localization_inverse`,
    `quasiPeriodic_powerLaw_localization_direct`.
  - Example 2.11 and Corollary 2.13 (lines 616–671): `fractBV`,
    `discontinuous_sawtooth_powerLaw_localization`.

## Implementation notes

- Because Corollary 2.7 (`\label{mthm5}`, line 533) and Corollary 2.13 (Example 2.11, line 654)
  inherit the `‖D' - D‖_0` bound from Corollaries 2.3 (`\label{mthm3}`) and 2.4 (`\label{mthm4}`),
  the unconditional norm estimate on the potential perturbation is linear in
  `‖T_φ‖_{s - d/2 - δ}`, while the literal exponent `1 / (s - d/2 - 5δ - α₀)` holds whenever
  `1 ≤ s - d/2 - 5δ - α₀`.
- Example 2.11 (Corollary 2.13) uses the repaired Lemma 2.12 (`\label{Pos}`,
  `poschel_fract_distal` with factor `5`, refining the literal constant `1` refuted in
  `not_poschel_fract_unit_const`), absorbed into `ε₀` by evaluating
  `quasiPeriodic_powerLaw_localization_inverse` at `γ / 5`.
-/

@[expose] public section

open scoped BoundedContinuousFunction Topology
open Filter MeasureTheory

namespace Papers.arxiv_2201_07405

local notation "ℓ²(" d ")" => lp (fun _ : Fin d → ℤ ↦ ℂ) 2

/-! ### 1. Example 2.5 / Corollary 2.6: Limit-periodic operators with interval or Cantor spectrum -/

section LimitPeriodicApp

/-- Limit-periodic operators with `[0, 1]` or zero-measure Cantor spectrum:
for `1 ≤ d`, `α₀ > d / 2`, `δ > 0`, and `s > α₀ + (log₂ 3 + 1/2) d + 12δ`, there exists
`ε₀ = ε₀(s, d, δ, α₀) > 0` such that for every real hopping profile `φ` with `|φ k| ≤ ‖k‖^{-s}`
(`k ≠ 0`) and `‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, there exist both:
1. a limit-periodic potential `d' ∈ 𝔏` such that `H' = T_φ + d'_i δ_{ii'}` has pure point spectrum
   equal to `[0, 1]` (viewed in `ℂ` and in `ℝ`) with a complete set of polynomially localized
   eigenfunctions `‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + (log₂ 3 + 1/2) d + 12δ}`; and
2. a limit-periodic potential `d' ∈ 𝔏` such that `H' = T_φ + d'_i δ_{ii'}` has pure point spectrum
   equal to the standard ternary Cantor set of Lebesgue measure zero, with complete eigenfunctions
   obeying the same polynomial decay.
In both cases `d'` is real-valued, and `H'` is self-adjoint whenever `φ` is even. -/
theorem limitPeriodic_powerLaw_localization {d : ℕ} (hd : 1 ≤ d) {α₀ δ s : ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ)
    (hs : α₀ + (Real.log 3 / Real.log 2 + 1 / 2) * (d : ℝ) + 12 * δ < s) :
    ∃ ε₀ > 0, ∀ {φ : (Fin d → ℤ) → ℝ},
      (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
      sobolevNorm (LimitPeriodicSeq d) (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ≤ ε₀ →
      let hTα₀ : MemSobolev (LimitPeriodicSeq d) α₀ (hoppingMatrix φ) :=
        memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
          (by
            have hlog : 0 ≤ Real.log 3 / Real.log 2 :=
              div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
            have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            have hmul : 0 ≤ (Real.log 3 / Real.log 2) * (d : ℝ) := mul_nonneg hlog hdn
            linarith)
      let T : ℓ²(d) →L[ℂ] ℓ²(d) := toL2CLM hα₀ hTα₀
      (∃ d' : LimitPeriodicSeq d,
        let H' := perturbedDiagPMap T (fun i ↦ TransInvSeqBanachAlgebra.toSeq d' i)
        (∀ i, (TransInvSeqBanachAlgebra.toSeq d' i).im = 0) ∧
        (∃ e : (Fin d → ℤ) → ℓ²(d),
          HasCompleteEigenfunctions H' e (fun i ↦ (poschelDenseSeq i : ℂ)) ∧
          ∀ k i : Fin d → ℤ,
            ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^
              (-s + (Real.log 3 / Real.log 2 + 1 / 2) * (d : ℝ) + 12 * δ)) ∧
        H'.spectrum = Complex.ofReal '' Set.Icc (0 : ℝ) 1 ∧
        {t : ℝ | (t : ℂ) ∈ H'.spectrum} = Set.Icc (0 : ℝ) 1 ∧
        H'.pointSpectrum = Set.range (fun i : Fin d → ℤ ↦ (poschelDenseSeq i : ℂ)) ∧
        ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H')) ∧
      (∃ d' : LimitPeriodicSeq d,
        let H' := perturbedDiagPMap T (fun i ↦ TransInvSeqBanachAlgebra.toSeq d' i)
        (∀ i, (TransInvSeqBanachAlgebra.toSeq d' i).im = 0) ∧
        (∃ e : (Fin d → ℤ) → ℓ²(d),
          HasCompleteEigenfunctions H' e (fun i ↦ (poschelCantorSeq i : ℂ)) ∧
          ∀ k i : Fin d → ℤ,
            ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^
              (-s + (Real.log 3 / Real.log 2 + 1 / 2) * (d : ℝ) + 12 * δ)) ∧
        H'.spectrum = Complex.ofReal '' cantorSet ∧
        {t : ℝ | (t : ℂ) ∈ H'.spectrum} = cantorSet ∧
        volume cantorSet = 0 ∧
        H'.pointSpectrum = Set.range (fun i : Fin d → ℤ ↦ (poschelCantorSeq i : ℂ)) ∧
        ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H')) := by
  set τ : ℝ := (d : ℝ) * Real.log 3 / Real.log 2
  set γ : ℝ := (16 : ℝ) ^ (-(d : ℤ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hτ : 0 < τ := div_pos (mul_pos hd_pos hlog3) hlog2
  have hγ : 0 < γ := by positivity
  have hs_eq : α₀ + τ + (d : ℝ) / 2 + 12 * δ =
      α₀ + (Real.log 3 / Real.log 2 + 1 / 2) * (d : ℝ) + 12 * δ := by dsimp only [τ]; ring
  have hs' : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s := hs_eq.symm ▸ hs
  have hexp_eq : -s + τ + (d : ℝ) / 2 + 12 * δ =
      -s + (Real.log 3 / Real.log 2 + 1 / 2) * (d : ℝ) + 12 * δ := by dsimp only [τ]; ring
  obtain ⟨_, _, hloc⟩ := powerLaw_localization_inverse (B := LimitPeriodicSeq d) hα₀ hτ hδ hs'
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := hloc hγ
  refine ⟨ε₀, hε₀_pos, fun {φ} hdecay hT_le ↦ ?_⟩
  constructor
  · obtain ⟨p', hDdiff, _, _, ⟨e, hcomp, hdec⟩, hreal⟩ :=
      hmain (isDistalSeq_poschelDenseSeq_common hd) hdecay hT_le
    obtain ⟨hp'_real, hspec, hpspec, hsa⟩ := hreal (fun i ↦ by simp)
    obtain ⟨d₀, hd₀⟩ := poschelDenseSeq_mem_limitPeriodic d
    let d' : LimitPeriodicSeq d :=
      d₀ + diagElem (LimitPeriodicSeq d) (diagMatrix fun i ↦ p' i - (poschelDenseSeq i : ℂ)) 0
    have hd'_eq : ∀ i, TransInvSeqBanachAlgebra.toSeq d' i = p' i := fun i ↦ by
      have hdiff_i := toSeq_diagElem_apply (hDdiff.1 0 le_rfl).memToeplitz 0 i
      simp only [d', map_add, Pi.add_apply, hd₀ i, hdiff_i, diagSeq_apply, sub_zero,
        diagMatrix_apply, ↓reduceIte, add_sub_cancel]
    have hd'_fun : (fun i ↦ TransInvSeqBanachAlgebra.toSeq d' i) = p' := funext hd'_eq
    have hspec_Icc : closure (Set.range fun i : Fin d → ℤ ↦ (poschelDenseSeq i : ℂ)) =
        Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
      have hrange : Set.range (fun i : Fin d → ℤ ↦ (poschelDenseSeq i : ℂ)) =
          Complex.ofReal '' Set.range (poschelDenseSeq (d := d)) := by
        ext z; simp [Set.mem_image, Set.mem_range]
      rw [hrange, Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq,
        closure_range_poschelDenseSeq hd]
    refine ⟨d', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hd'_eq i]; exact hp'_real i
    · refine ⟨e, ?_, fun k i ↦ hexp_eq ▸ hdec k i⟩
      simpa only [hd'_fun] using hcomp
    · simpa only [hd'_fun, hspec_Icc] using hspec
    · rw [hd'_fun, realSpectrum_eq_closure_range_of_ofReal (poschelDenseSeq (d := d)) hspec,
        closure_range_poschelDenseSeq hd]
    · simpa only [hd'_fun] using hpspec
    · intro heven; simpa only [hd'_fun] using hsa heven
  · obtain ⟨p', hDdiff, _, _, ⟨e, hcomp, hdec⟩, hreal⟩ :=
      hmain (isDistalSeq_poschelCantorSeq_common hd) hdecay hT_le
    obtain ⟨hp'_real, hspec, hpspec, hsa⟩ := hreal (fun i ↦ by simp)
    obtain ⟨d₀, hd₀⟩ := poschelCantorSeq_mem_limitPeriodic d
    let d' : LimitPeriodicSeq d :=
      d₀ + diagElem (LimitPeriodicSeq d) (diagMatrix fun i ↦ p' i - (poschelCantorSeq i : ℂ)) 0
    have hd'_eq : ∀ i, TransInvSeqBanachAlgebra.toSeq d' i = p' i := fun i ↦ by
      have hdiff_i := toSeq_diagElem_apply (hDdiff.1 0 le_rfl).memToeplitz 0 i
      simp only [d', map_add, Pi.add_apply, hd₀ i, hdiff_i, diagSeq_apply, sub_zero,
        diagMatrix_apply, ↓reduceIte, add_sub_cancel]
    have hd'_fun : (fun i ↦ TransInvSeqBanachAlgebra.toSeq d' i) = p' := funext hd'_eq
    have hspec_cantor : closure (Set.range fun i : Fin d → ℤ ↦ (poschelCantorSeq i : ℂ)) =
        Complex.ofReal '' cantorSet := by
      have hrange : Set.range (fun i : Fin d → ℤ ↦ (poschelCantorSeq i : ℂ)) =
          Complex.ofReal '' Set.range (poschelCantorSeq (d := d)) := by
        ext z; simp [Set.mem_image, Set.mem_range]
      rw [hrange, Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq,
        closure_range_poschelCantorSeq hd]
    refine ⟨d', ?_, ?_, ?_, ?_, volume_cantorSet, ?_, ?_⟩
    · intro i; rw [hd'_eq i]; exact hp'_real i
    · refine ⟨e, ?_, fun k i ↦ hexp_eq ▸ hdec k i⟩
      simpa only [hd'_fun] using hcomp
    · simpa only [hd'_fun, hspec_cantor] using hspec
    · rw [hd'_fun, realSpectrum_eq_closure_range_of_ofReal (poschelCantorSeq (d := d)) hspec,
        closure_range_poschelCantorSeq hd]
    · simpa only [hd'_fun] using hpspec
    · intro heven; simpa only [hd'_fun] using hsa heven

end LimitPeriodicApp

/-! ### 2. Corollary `\label{mthm5}`: Quasi-periodic power-law localization -/

section QuasiPeriodicApp

variable {d : ℕ} {F : Type*} [NormedCommRing F] [NormedAlgebra ℂ F] [CompleteSpace F]
  [NormOneClass F] [TransInvFunBanachAlgebra F]

/-- Inverse power-law localization for quasi-periodic operators: for any translation-invariant
function Banach algebra `F`, frequency vector `ω : Fin d → ℝ`, and `α₀ > d/2, τ > 0, δ > 0`,
`s > α₀ + τ + d/2 + 12δ`, if `f : ℝ → ℂ` satisfies the distal resolvent bound in `F` and
`‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, then there exists `g : F` with `‖g‖ ≤ C ‖T_φ‖_{s - d/2 - δ}` (and the
exponent `1 / (s - d/2 - 5δ - α₀)` whenever `1 ≤ s - d/2 - 5δ - α₀`) such that
`H' = T_φ + (f + g)(i · ω) δ_{ii'}` has pure point spectrum with a complete set of polynomially
localized eigenfunctions `{e_k}` obeying `‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + τ + d/2 + 12δ}`. Moreover, if
`f` is real-valued on the orbit `{i · ω}`, then `H'.spectrum = closure (Set.range (f (· · ω)))`,
`H'.pointSpectrum = Set.range (f (· · ω))`, and `H'` is self-adjoint when `φ` is even. -/
theorem quasiPeriodic_powerLaw_localization_inverse (ω : Fin d → ℝ) {α₀ τ δ s : ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hτ : 0 < τ) (hδ : 0 < δ)
    (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s) :
    ∃ C > 0, ∀ {γ : ℝ}, 0 < γ → ∃ ε₀ > 0,
      ∀ {f : ℝ → ℂ} {φ : (Fin d → ℤ) → ℝ},
        (∀ k : Fin d → ℤ, k ≠ 0 →
          (∀ x : ℝ, f x - f (x - latticeDot k ω) ≠ 0) ∧
            ∃ b : F,
              (∀ x : ℝ, TransInvFunBanachAlgebra.toFun b x = (f x - f (x - latticeDot k ω))⁻¹) ∧
              ‖b‖ ≤ γ⁻¹ * ‖k‖ ^ τ) →
        (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
        sobolevNorm (QuasiPeriodicSeqAlgebra d F ω) (s - (d : ℝ) / 2 - δ)
          (hoppingMatrix φ) ≤ ε₀ →
        let hTα₀ : MemSobolev (QuasiPeriodicSeqAlgebra d F ω) α₀ (hoppingMatrix φ) :=
          memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
            (by linarith)
        ∃ g : F,
          let f' : ℝ → ℂ := fun x ↦ f x + TransInvFunBanachAlgebra.toFun g x
          let H' := perturbedDiagPMap (toL2CLM hα₀ hTα₀) (fun i ↦ f' (latticeDot i ω))
          ‖g‖ ≤ C * sobolevNorm (QuasiPeriodicSeqAlgebra d F ω) (s - (d : ℝ) / 2 - δ)
            (hoppingMatrix φ) ∧
          (1 ≤ s - (d : ℝ) / 2 - 5 * δ - α₀ →
            ‖g‖ ≤ C * sobolevNorm (QuasiPeriodicSeqAlgebra d F ω) (s - (d : ℝ) / 2 - δ)
              (hoppingMatrix φ) ^ (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀))) ∧
          (∃ e : (Fin d → ℤ) → ℓ²(d),
            HasCompleteEigenfunctions H' e (fun i ↦ f (latticeDot i ω)) ∧
            ∀ k i : Fin d → ℤ,
              ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
          ((∀ i : Fin d → ℤ, (f (latticeDot i ω)).im = 0) →
            (∀ i : Fin d → ℤ, (f' (latticeDot i ω)).im = 0) ∧
            H'.spectrum = closure (Set.range fun i : Fin d → ℤ ↦ f (latticeDot i ω)) ∧
            H'.pointSpectrum = Set.range (fun i : Fin d → ℤ ↦ f (latticeDot i ω)) ∧
            ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H')) := by
  let B := QuasiPeriodicSeqAlgebra d F ω
  obtain ⟨C₁, hC₁_pos, hloc⟩ := powerLaw_localization_inverse (B := B) hα₀ hτ hδ hs
  refine ⟨2 * C₁, by positivity, fun {γ} hγ ↦ ?_⟩
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := hloc hγ
  refine ⟨ε₀, hε₀_pos, fun {f φ} hf hdecay hT_le ↦ ?_⟩
  have hp_dist : IsDistalSeq B τ γ (fun i ↦ f (latticeDot i ω)) :=
    isDistalSeq_of_funDistal ω hτ hγ hf
  obtain ⟨p', hDdiff, hbd, hbd_lit, heig, hreal⟩ := hmain hp_dist hdecay hT_le
  let Ddiff := diagMatrix fun i ↦ p' i - f (latticeDot i ω)
  let q : B := diagElem B Ddiff 0
  have hq_norm : ‖q‖ ≤ sobolevNorm B 0 Ddiff := by
    simpa [q, japaneseBracket_zero] using norm_diagElem_le_sobolevNorm (hDdiff.1 0 le_rfl) 0
  obtain ⟨g, hgk, hgnorm⟩ := exists_lift_norm_le_two_mul ω q
  have hf'_eq : ∀ i, f (latticeDot i ω) + TransInvFunBanachAlgebra.toFun g (latticeDot i ω) =
      p' i := fun i ↦ by
    have hg_i : TransInvFunBanachAlgebra.toFun g (latticeDot i ω) =
        TransInvSeqBanachAlgebra.toSeq q i := by
      rw [← hgk, toSeq_mk_quasiPeriodic]
    have hq_i := toSeq_diagElem_apply (hDdiff.1 0 le_rfl).memToeplitz 0 i
    simp only [hg_i, q, hq_i, diagSeq_apply, sub_zero, Ddiff, diagMatrix_apply, ↓reduceIte,
      add_sub_cancel]
  have hf'_fun :
      (fun i ↦ f (latticeDot i ω) + TransInvFunBanachAlgebra.toFun g (latticeDot i ω)) = p' :=
    funext hf'_eq
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · calc ‖g‖ ≤ 2 * ‖q‖ := hgnorm
      _ ≤ 2 * sobolevNorm B 0 Ddiff := by linarith
      _ ≤ 2 * (C₁ * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ)) := by linarith
      _ = (2 * C₁) * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) := by ring
  · intro hge1
    have hlit := hbd_lit hge1
    calc ‖g‖ ≤ 2 * ‖q‖ := hgnorm
      _ ≤ 2 * sobolevNorm B 0 Ddiff := by linarith
      _ ≤ 2 * (C₁ * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ^
            (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀))) := by linarith
      _ = (2 * C₁) * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ^
            (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀)) := by ring
  · simpa only [hf'_fun] using heig
  · intro hfr
    obtain ⟨hp'_real, hspec, hpspec, hsa⟩ := hreal hfr
    refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
    · change (f (latticeDot i ω) + TransInvFunBanachAlgebra.toFun g (latticeDot i ω)).im = 0
      rw [hf'_eq i]; exact hp'_real i
    · simpa only [hf'_fun] using hspec
    · simpa only [hf'_fun] using hpspec
    · intro heven; simpa only [hf'_fun] using hsa heven

/-- Direct power-law localization for quasi-periodic operators: if every perturbation `f + g` with
`g ∈ F` and `‖g‖ ≤ η` satisfies the distal resolvent condition in `F`, then for
`‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, the unperturbed quasi-periodic operator `H = T_φ + f(i · ω) δ_{ii'}`
itself has pure point spectrum with a complete set of polynomially localized eigenfunctions
`{e_k}` corresponding to perturbed eigenvalues `(f + g)(k · ω)` for some `g ∈ F` with
`‖g‖ ≤ C ‖T_φ‖_{s - d/2 - δ}` and `‖g‖ ≤ η`. -/
theorem quasiPeriodic_powerLaw_localization_direct (ω : Fin d → ℝ) {α₀ τ δ s : ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hτ : 0 < τ) (hδ : 0 < δ)
    (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s) :
    ∃ C > 0, ∀ {γ η : ℝ}, 0 < γ → 0 < η → ∃ ε₀ > 0,
      ∀ {f : ℝ → ℂ} {φ : (Fin d → ℤ) → ℝ},
        (∀ g : F, ‖g‖ ≤ η → ∀ k : Fin d → ℤ, k ≠ 0 →
          (∀ x : ℝ, (f x + TransInvFunBanachAlgebra.toFun g x) -
            (f (x - latticeDot k ω) +
              TransInvFunBanachAlgebra.toFun g (x - latticeDot k ω)) ≠ 0) ∧
          ∃ b : F,
            (∀ x : ℝ, TransInvFunBanachAlgebra.toFun b x =
              ((f x + TransInvFunBanachAlgebra.toFun g x) -
                (f (x - latticeDot k ω) +
                  TransInvFunBanachAlgebra.toFun g (x - latticeDot k ω)))⁻¹) ∧
            ‖b‖ ≤ γ⁻¹ * ‖k‖ ^ τ) →
        (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
        sobolevNorm (QuasiPeriodicSeqAlgebra d F ω) (s - (d : ℝ) / 2 - δ)
          (hoppingMatrix φ) ≤ ε₀ →
        let hTα₀ : MemSobolev (QuasiPeriodicSeqAlgebra d F ω) α₀ (hoppingMatrix φ) :=
          memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
            (by linarith)
        let H := perturbedDiagPMap (toL2CLM hα₀ hTα₀) (fun i ↦ f (latticeDot i ω))
        ∃ g : F,
          let f' : ℝ → ℂ := fun x ↦ f x + TransInvFunBanachAlgebra.toFun g x
          ‖g‖ ≤ C * sobolevNorm (QuasiPeriodicSeqAlgebra d F ω) (s - (d : ℝ) / 2 - δ)
            (hoppingMatrix φ) ∧
          ‖g‖ ≤ η ∧
          (1 ≤ s - (d : ℝ) / 2 - 5 * δ - α₀ →
            ‖g‖ ≤ C * sobolevNorm (QuasiPeriodicSeqAlgebra d F ω) (s - (d : ℝ) / 2 - δ)
              (hoppingMatrix φ) ^ (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀))) ∧
          (∃ e : (Fin d → ℤ) → ℓ²(d),
            HasCompleteEigenfunctions H e (fun i ↦ f' (latticeDot i ω)) ∧
            ∀ k i : Fin d → ℤ,
              ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
          ((∀ i : Fin d → ℤ, (f (latticeDot i ω)).im = 0) →
            (∀ i : Fin d → ℤ, (f' (latticeDot i ω)).im = 0) ∧
            H.spectrum = closure (Set.range fun i : Fin d → ℤ ↦ f' (latticeDot i ω)) ∧
            H.pointSpectrum = Set.range (fun i : Fin d → ℤ ↦ f' (latticeDot i ω)) ∧
            ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H)) := by
  let B := QuasiPeriodicSeqAlgebra d F ω
  obtain ⟨C₁, hC₁_pos, hloc⟩ := powerLaw_localization_direct (B := B) hα₀ hτ hδ hs
  refine ⟨2 * C₁, by positivity, fun {γ η} hγ hη ↦ ?_⟩
  obtain ⟨ε₁, hε₁_pos, hmain⟩ := hloc hγ (half_pos hη)
  set ε₀ : ℝ := min ε₁ (η / (2 * C₁))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (div_pos hη (by positivity))
  refine ⟨ε₀, hε₀_pos, fun {f φ} hf_pert hdecay hT_le ↦ ?_⟩
  have hp_pert : ∀ P : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      MemDiagInf B P → sobolevNorm B 0 P ≤ η / 2 →
      IsDistalSeq B τ γ (fun i ↦ f (latticeDot i ω) + P i i) := by
    intro P hP hP_le
    let q : B := diagElem B P 0
    have hq_le : ‖q‖ ≤ η / 2 := by
      have h1 : ‖q‖ ≤ sobolevNorm B 0 P := by
        simpa [q, japaneseBracket_zero] using norm_diagElem_le_sobolevNorm (hP.1 0 le_rfl) 0
      exact h1.trans hP_le
    obtain ⟨gP, hgPk, hgPnorm⟩ := exists_lift_norm_le_two_mul ω q
    have hgP_le : ‖gP‖ ≤ η := by linarith
    have heq : (fun i ↦ f (latticeDot i ω) + P i i) =
        fun i ↦ f (latticeDot i ω) + TransInvFunBanachAlgebra.toFun gP (latticeDot i ω) := by
      funext i
      have h1 : TransInvFunBanachAlgebra.toFun gP (latticeDot i ω) =
          TransInvSeqBanachAlgebra.toSeq q i := by
        rw [← hgPk, toSeq_mk_quasiPeriodic]
      have h2 := toSeq_diagElem_apply (hP.1 0 le_rfl).memToeplitz 0 i
      simp only [h1, q, h2, diagSeq_apply, sub_zero]
    rw [heq]
    exact isDistalSeq_of_funDistal ω hτ hγ (hf_pert gP hgP_le)
  have hT_le₁ : sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ≤ ε₁ :=
    hT_le.trans (min_le_left _ _)
  obtain ⟨p', hDdiff, hbd, hbd_lit, heig, hreal⟩ := hmain hp_pert hdecay hT_le₁
  let Ddiff := diagMatrix fun i ↦ p' i - f (latticeDot i ω)
  let q : B := diagElem B Ddiff 0
  have hq_norm : ‖q‖ ≤ sobolevNorm B 0 Ddiff := by
    simpa [q, japaneseBracket_zero] using norm_diagElem_le_sobolevNorm (hDdiff.1 0 le_rfl) 0
  obtain ⟨g, hgk, hgnorm⟩ := exists_lift_norm_le_two_mul ω q
  have hf'_eq : ∀ i, f (latticeDot i ω) + TransInvFunBanachAlgebra.toFun g (latticeDot i ω) =
      p' i := fun i ↦ by
    have hg_i : TransInvFunBanachAlgebra.toFun g (latticeDot i ω) =
        TransInvSeqBanachAlgebra.toSeq q i := by
      rw [← hgk, toSeq_mk_quasiPeriodic]
    have hq_i := toSeq_diagElem_apply (hDdiff.1 0 le_rfl).memToeplitz 0 i
    simp only [hg_i, q, hq_i, diagSeq_apply, sub_zero, Ddiff, diagMatrix_apply, ↓reduceIte,
      add_sub_cancel]
  have hf'_fun :
      (fun i ↦ f (latticeDot i ω) + TransInvFunBanachAlgebra.toFun g (latticeDot i ω)) = p' :=
    funext hf'_eq
  have hg_bd : ‖g‖ ≤ (2 * C₁) * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) := by
    calc ‖g‖ ≤ 2 * ‖q‖ := hgnorm
      _ ≤ 2 * sobolevNorm B 0 Ddiff := by linarith
      _ ≤ 2 * (C₁ * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ)) := by linarith
      _ = (2 * C₁) * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) := by ring
  refine ⟨g, hg_bd, ?_, ?_, ?_, ?_⟩
  · calc ‖g‖ ≤ (2 * C₁) * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) := hg_bd
      _ ≤ (2 * C₁) * (η / (2 * C₁)) :=
          mul_le_mul_of_nonneg_left (hT_le.trans (min_le_right _ _)) (by positivity)
      _ = η := mul_div_cancel₀ η (by positivity)
  · intro hge1
    have hlit := hbd_lit hge1
    calc ‖g‖ ≤ 2 * ‖q‖ := hgnorm
      _ ≤ 2 * sobolevNorm B 0 Ddiff := by linarith
      _ ≤ 2 * (C₁ * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ^
            (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀))) := by linarith
      _ = (2 * C₁) * sobolevNorm B (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ^
            (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀)) := by ring
  · simpa only [hf'_fun] using heig
  · intro hfr
    obtain ⟨hp'_real, hspec, hpspec, hsa⟩ := hreal hfr
    refine ⟨fun i ↦ ?_, ?_, ?_, hsa⟩
    · change (f (latticeDot i ω) + TransInvFunBanachAlgebra.toFun g (latticeDot i ω)).im = 0
      rw [hf'_eq i]; exact hp'_real i
    · simpa only [hf'_fun] using hspec
    · simpa only [hf'_fun] using hpspec

end QuasiPeriodicApp

/-! ### 3. Example 2.11 / Corollary 2.13: Sawtooth potential `x ↦ x mod 1` in `PeriodicBV` -/

section SawtoothApp

/-- The sawtooth function `x ↦ (Int.fract x : ℂ)` has bounded variation on `[0, 1]`. -/
theorem boundedVariationOn_fract_Icc :
    BoundedVariationOn (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 1) := by
  classical
  change eVariationOn (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 1) ≠ ⊤
  refine ne_top_of_le_ne_top (by simp : (2 : ENNReal) ≠ ⊤) (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
  have hed_lt1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y < 1 →
      edist ((Int.fract y : ℝ) : ℂ) ((Int.fract x : ℝ) : ℂ) = ENNReal.ofReal (y - x) := by
    intro x y hx hxy hy
    rw [Int.fract_eq_self.mpr ⟨hx.trans hxy, hy⟩, Int.fract_eq_self.mpr ⟨hx, hxy.trans_lt hy⟩,
      edist_dist, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
  have htele : ∀ m : ℕ, (∀ i ≤ m, u i < 1) →
      (∑ i ∈ Finset.range m,
          edist ((Int.fract (u (i + 1)) : ℝ) : ℂ) ((Int.fract (u i) : ℝ) : ℂ)) ≤ 1 := by
    intro m hm
    have hsum : (∑ i ∈ Finset.range m,
          edist ((Int.fract (u (i + 1)) : ℝ) : ℂ) ((Int.fract (u i) : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range m, ENNReal.ofReal (u (i + 1) - u i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < m := Finset.mem_range.mp hi
      exact hed_lt1 (hus i).1 (hu (Nat.le_succ i)) (hm (i + 1) (Nat.succ_le_of_lt hi_lt))
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hu (Nat.le_succ i))),
      Finset.sum_range_sub u m]
    have hdiff_le : u m - u 0 ≤ 1 := by linarith [(hus m).2, (hus 0).1]
    exact (ENNReal.ofReal_le_ofReal hdiff_le).trans (by simp)
  by_cases hall : u n < 1
  · exact (htele n fun i hi ↦ (hu hi).trans_lt hall).trans (by norm_num)
  · have hun1 : u n = 1 := le_antisymm (hus n).2 (not_lt.mp hall)
    have hex : ∃ m, u m = 1 := ⟨n, hun1⟩
    let k := Nat.find hex
    have hk_eq : u k = 1 := Nat.find_spec hex
    have hk_le : k ≤ n := Nat.find_min' hex hun1
    have hlt_k : ∀ i < k, u i < 1 := fun i hi ↦
      lt_of_le_of_ne (hus i).2 (Nat.find_min hex hi)
    have hge_k : ∀ i ≥ k, u i = 1 := fun i hi ↦
      le_antisymm (hus i).2 (hk_eq ▸ hu hi)
    have hsplit : (∑ i ∈ Finset.range n,
          edist ((Int.fract (u (i + 1)) : ℝ) : ℂ) ((Int.fract (u i) : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range k,
          edist ((Int.fract (u (i + 1)) : ℝ) : ℂ) ((Int.fract (u i) : ℝ) : ℂ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hk_le]
      have hzero : ∑ i ∈ Finset.Ico k n,
          edist ((Int.fract (u (i + 1)) : ℝ) : ℂ) ((Int.fract (u i) : ℝ) : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : k ≤ i := (Finset.mem_Ico.mp hi).1
        rw [hge_k i hik, hge_k (i + 1) (hik.trans (Nat.le_succ i)), edist_self]
      rw [hzero, add_zero]
    rw [hsplit]
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · simp [hk0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [hm, Finset.sum_range_succ]
      have h1 := htele m (fun i hi ↦ hlt_k i (by omega))
      have h2 : edist ((Int.fract (u (m + 1)) : ℝ) : ℂ) ((Int.fract (u m) : ℝ) : ℂ) ≤ 1 := by
        have hum1 : u (m + 1) = 1 := by rw [← Nat.succ_eq_add_one, ← hm]; exact hk_eq
        rw [hum1, Int.fract_one,
          Int.fract_eq_self.mpr ⟨(hus m).1, hlt_k m (by omega)⟩,
          edist_dist, dist_eq_norm, Complex.ofReal_zero, zero_sub, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hus m).1]
        exact (ENNReal.ofReal_le_ofReal (hus m).2).trans (by simp)
      calc (∑ i ∈ Finset.range m,
              edist ((Int.fract (u (i + 1)) : ℝ) : ℂ) ((Int.fract (u i) : ℝ) : ℂ)) +
            edist ((Int.fract (u (m + 1)) : ℝ) : ℂ) ((Int.fract (u m) : ℝ) : ℂ)
          ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num

/-- Craig's `1`-periodic discontinuous sawtooth potential `x ↦ x mod 1` as an element of
`PeriodicBV`. -/
noncomputable def fractBV : PeriodicBV where
  toFun x := ((Int.fract x : ℝ) : ℂ)
  periodic x := by
    change ((Int.fract (x + 1) : ℝ) : ℂ) = ((Int.fract x : ℝ) : ℂ)
    rw [show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, Int.fract_add_intCast]
  boundedVariation := boundedVariationOn_fract_Icc

@[simp, grind =] theorem fractBV_toFun (x : ℝ) :
    fractBV.toFun x = ((Int.fract x : ℝ) : ℂ) := rfl

/-- Inverse power-law localization for Craig's discontinuous sawtooth potential:
for `α₀ > d / 2, τ > 0, γ > 0, δ > 0`, `s > α₀ + τ + d / 2 + 12δ`, and a `(τ, γ)`-Diophantine
frequency vector `ω : Fin d → ℝ`, there exist `C > 0` and `ε₀ > 0` such that for every real
hopping profile `φ` with `|φ k| ≤ ‖k‖^{-s}` (`k ≠ 0`) and `‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, there exists
`d' : PeriodicBV` with `‖fractBV - d'‖ ≤ C ‖T_φ‖_{s - d/2 - δ}` (also obeying the exponent
`1 / (s - d/2 - 5δ - α₀)` whenever `1 ≤ s - d/2 - 5δ - α₀`) such that
`H' = T_φ + d'(i · ω) δ_{ii'}` has pure point spectrum with a complete set of polynomially
localized eigenfunctions `‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + τ + d/2 + 12δ}` and exact point spectrum
`{((i · ω) mod 1 : ℂ) | i ∈ ℤ^d}` (and spectrum equal to its closure; self-adjoint when `φ` is
even). -/
theorem discontinuous_sawtooth_powerLaw_localization {d : ℕ} {α₀ τ γ δ s : ℝ} {ω : Fin d → ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ) (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s)
    (hω : IsDiophantineFreq τ γ ω) :
    ∃ C > 0, ∃ ε₀ > 0,
      ∀ {φ : (Fin d → ℤ) → ℝ},
        (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
        sobolevNorm (QuasiPeriodicSeqAlgebra d PeriodicBV ω) (s - (d : ℝ) / 2 - δ)
          (hoppingMatrix φ) ≤ ε₀ →
        let hTα₀ : MemSobolev (QuasiPeriodicSeqAlgebra d PeriodicBV ω) α₀ (hoppingMatrix φ) :=
          memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
            (by linarith [hω.1])
        ∃ d' : PeriodicBV,
          let H' := perturbedDiagPMap (toL2CLM hα₀ hTα₀) (fun i ↦ d'.toFun (latticeDot i ω))
          ‖fractBV - d'‖ ≤ C * sobolevNorm (QuasiPeriodicSeqAlgebra d PeriodicBV ω)
            (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ∧
          (1 ≤ s - (d : ℝ) / 2 - 5 * δ - α₀ →
            ‖fractBV - d'‖ ≤ C * sobolevNorm (QuasiPeriodicSeqAlgebra d PeriodicBV ω)
              (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ^
                (1 / (s - (d : ℝ) / 2 - 5 * δ - α₀))) ∧
          (∃ e : (Fin d → ℤ) → ℓ²(d),
            HasCompleteEigenfunctions H' e (fun i ↦ ((Int.fract (latticeDot i ω) : ℝ) : ℂ)) ∧
            ∀ k i : Fin d → ℤ,
              ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
          H'.pointSpectrum =
            Set.range (fun i : Fin d → ℤ ↦ ((Int.fract (latticeDot i ω) : ℝ) : ℂ)) ∧
          H'.spectrum =
            closure (Set.range fun i : Fin d → ℤ ↦ ((Int.fract (latticeDot i ω) : ℝ) : ℂ)) ∧
          (∀ i : Fin d → ℤ, (d'.toFun (latticeDot i ω)).im = 0) ∧
          ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H') := by
  have hτ : 0 < τ := hω.1
  have hγ : 0 < γ := hω.2.1
  obtain ⟨C, hC_pos, hqp⟩ :=
    quasiPeriodic_powerLaw_localization_inverse (F := PeriodicBV) ω hα₀ hτ hδ hs
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := hqp (γ := γ / 5) (by positivity)
  have hdist : ∀ k : Fin d → ℤ, k ≠ 0 →
      (∀ x : ℝ, ((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - latticeDot k ω) : ℝ) : ℂ) ≠ 0) ∧
        ∃ b : PeriodicBV,
          (∀ x : ℝ, TransInvFunBanachAlgebra.toFun b x =
            (((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - latticeDot k ω) : ℝ) : ℂ))⁻¹) ∧
          ‖b‖ ≤ (γ / 5)⁻¹ * ‖k‖ ^ τ := by
    intro k hk
    obtain ⟨hne, b, hb_eq, hb_norm⟩ := poschel_fract_distal hω k hk
    refine ⟨hne, b, hb_eq, ?_⟩
    have hγ5 : (γ / 5)⁻¹ = 5 * γ⁻¹ := by field_simp [hγ.ne']
    rwa [hγ5]
  refine ⟨C, hC_pos, ε₀, hε₀_pos, fun {φ} hdecay hT_le ↦ ?_⟩
  obtain ⟨g, hgnorm, hgnorm_lit, heig, hreal⟩ := hmain hdist hdecay hT_le
  obtain ⟨hf'_real, hspec, hpspec, hsa⟩ := hreal (fun i ↦ by simp)
  let d' : PeriodicBV := fractBV + g
  have hsub : fractBV - d' = -g := by dsimp only [d']; abel
  have hd'_fun : (fun i : Fin d → ℤ ↦ d'.toFun (latticeDot i ω)) =
      fun i ↦ ((Int.fract (latticeDot i ω) : ℝ) : ℂ) +
        TransInvFunBanachAlgebra.toFun g (latticeDot i ω) := by
    funext i; rfl
  refine ⟨d', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hsub, norm_neg]
  · intro hge1; rw [hsub, norm_neg]; exact hgnorm_lit hge1
  · simpa only [hd'_fun] using heig
  · simpa only [hd'_fun] using hpspec
  · simpa only [hd'_fun] using hspec
  · intro i; exact hf'_real i
  · intro heven; simpa only [hd'_fun] using hsa heven

end SawtoothApp

end Papers.arxiv_2201_07405
end
