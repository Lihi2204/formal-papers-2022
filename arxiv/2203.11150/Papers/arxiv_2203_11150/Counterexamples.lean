module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu I. Pasa, "On the growth rates for a
   three-layer flow in porous media", arXiv:2203.11150, https://arxiv.org/abs/2203.11150. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11150.Compatibility

/-!
# Intended-Domain Witnesses and Formalization-Notes Counterexamples

Concrete non-degenerate parameter witnesses for the tuned surface-tension regime
Eqs. (24)–(26) and explicit counterexamples documenting the two mathematical
discrepancies in Gelu I. Pașa, *On the growth rates for a three-layer flow in porous media*
(`arXiv:2203.11150`).

## Main declarations

- Intended-domain non-vacuity witnesses:
  `joint_intended_domain_inhabitation_prop2`, `joint_intended_domain_inhabitation_prop1`.
- Formalization-notes counterexamples (`README.md#formalization-notes`):
  `erratum1_prop2_counterexample`, `erratum2_comp_normalization_counterexample`.

## Source correspondence

- `main.tex` Section 3 Proposition 2 (Eqs. (24), (25), (26), lines 520–538):
  `joint_intended_domain_inhabitation_prop2` and `erratum1_prop2_counterexample`.
- `main.tex` Section 3 (Eqs. (7), (8), (10), lines 239–269):
  `erratum2_comp_normalization_counterexample`.

## Formalization notes

See `README.md#formalization-notes` for full mathematical statements and source locations of the
two discrepancies demonstrated by `erratum1_prop2_counterexample` and
`erratum2_comp_normalization_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2203_11150

open Filter Topology

/-- **Intended-domain non-vacuity witness for Proposition 2 (`\ref{T}`, `\ref{R10}`, `\ref{R11}`)**:
the physical parameter tuple `(μ_L, μ, μ_R, T(a), T(b), U, a, b) = (1, 2, 3, 3, 5, 1, -1, 0)`
satisfies `AdmissibleLayerParams`, `T(a) < T(b)`, the surface-tension ratio `\ref{T}`, the
viscosity formula `\ref{R10}`, and the viscosity ordering `\ref{R11}`. -/
theorem joint_intended_domain_inhabitation_prop2 :
    AdmissibleLayerParams 1 2 3 3 5 (-1) 0 ∧
      (3 : ℝ) < 5 ∧
      (5 : ℝ) / 3 = (2 + 3) / (1 + 2) ∧
      (2 : ℝ) = (3 * 3 - 1 * 5) / (5 - 3) ∧
      0 < (1 : ℝ) ∧ (1 : ℝ) < (3 * 3 - 1 * 5) / (5 - 3) ∧
      (3 * 3 - 1 * 5) / (5 - 3) < 3 := by
  rw [admissibleLayerParams_iff]
  norm_num

/-- **Intended-domain non-vacuity witness for Proposition 1 (`\ref{R4}`, `\ref{R5}`)**:
the physical parameter tuple `(μ_L, μ, μ_R, T(a), T(b), U, a, b) = (1, 2, 3, 1, 2, 1, -1, 0)`
satisfies `AdmissibleLayerParams` and the non-degeneracy condition
`(μ_L + μ) T(b) ≠ (μ_R + μ) T(a)`. -/
theorem joint_intended_domain_inhabitation_prop1 :
    AdmissibleLayerParams 1 2 3 1 2 (-1) 0 ∧
      ((1 : ℝ) + 2) * 2 ≠ (3 + 2) * 1 := by
  rw [admissibleLayerParams_iff]
  norm_num

/-- **Counterexample to Proposition 2 without joint limit assumption (Erratum 1)**:
on the genuine physical parameters `(μ_L, μ, μ_R, T(a), T(b), U, a, b) = (1, 2, 3, 1, 2, 1, -1, 0)`,
there exist wavenumber-dependent growth rates `σ(k)` and nontrivial amplitude coefficients
`(A(k), B(k)) ≠ (0, 0)` satisfying `\ref{F3A}`, `\ref{F-3}`, `\ref{R9}`, and `\ref{F-4}` for
all sufficiently large `k`, with `F(k, b) → 1` and `F(k, a) → -3/4 ≠ -1`, even though
`T(b)/T(a) = 2 ≠ 5/3 = (μ + μ_R)/(μ_L + μ)`. -/
theorem erratum1_prop2_counterexample :
    AdmissibleLayerParams 1 2 3 1 2 (-1) 0 ∧
      ∃ A B σ : ℝ → ℝ,
        (∀ᶠ k in atTop,
          (A k ≠ 0 ∨ B k ≠ 0) ∧
          σ k ≠ 0 ∧
          LinearSystemF3A 1 2 3 1 2 1 (-1) 0 k (σ k) (A k) (B k) ∧
          charDet 1 2 3 1 2 1 (-1) 0 k (σ k) = 0 ∧
          Eb 2 3 2 1 k / σ k = 2 * ratioF (A k) (B k) k 0 + 3 ∧
          Ea 1 2 1 1 k / σ k = 1 - 2 * ratioF (A k) (B k) k (-1) ∧
          RatioCompatibility 1 2 3 1 2 1 (-1) 0 (A k) (B k) k) ∧
        Tendsto (fun k ↦ ratioF (A k) (B k) k 0) atTop (nhds 1) ∧
        Tendsto (fun k ↦ ratioF (A k) (B k) k (-1)) atTop (nhds (-3 / 4)) ∧
        (2 : ℝ) / 1 ≠ (2 + 3) / (1 + 2) := by
  have hadm : AdmissibleLayerParams 1 2 3 1 2 (-1) 0 := by
    rw [admissibleLayerParams_iff]; norm_num
  have htune : ((1 : ℝ) + 2) * 2 ≠ (3 + 2) * 1 := by norm_num
  rcases proposition1_exists_both_branches hadm htune with ⟨σ₁, _, hroot₁, _, hlimR4, _⟩
  let A : ℝ → ℝ := fun k ↦ -(Real.exp (-k * 0) * coeffH 2 3 2 1 k (σ₁ k))
  let B : ℝ → ℝ := fun k ↦ Real.exp (k * 0) * coeffG 2 3 2 1 k (σ₁ k)
  have hlimH : Tendsto (fun k ↦ coeffH 2 3 2 1 k (σ₁ k)) atTop (nhds (-4)) := by
    have heq : (fun k ↦ coeffH 2 3 2 1 k (σ₁ k)) =
        fun k ↦ (3 - 2) - Eb 2 3 2 1 k / σ₁ k := by
      ext k; rw [coeffH_def]
    rw [heq]
    convert tendsto_const_nhds.sub hlimR4 using 1
    norm_num
  have hH_ne : ∀ᶠ k in atTop, coeffH 2 3 2 1 k (σ₁ k) ≠ 0 :=
    hlimH.eventually_ne (by norm_num)
  have hEa_lim := tendsto_Ea_div_k4 1 2 1 1 (by norm_num)
  have hEb_lim := tendsto_Eb_div_k4 2 3 2 1 (by norm_num)
  have hEa_ne : ∀ᶠ k in atTop, Ea 1 2 1 1 k ≠ 0 := by
    have hneg : ∀ᶠ k in atTop, Ea 1 2 1 1 k / k ^ 4 < 0 :=
      hEa_lim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hneg] with k hkp hk4
    have hlt : Ea 1 2 1 1 k < 0 := by
      simpa using (div_lt_iff₀ (pow_pos hkp 4)).mp hk4
    exact ne_of_lt hlt
  have hEb_ne : ∀ᶠ k in atTop, Eb 2 3 2 1 k ≠ 0 := by
    have hneg : ∀ᶠ k in atTop, Eb 2 3 2 1 k / k ^ 4 < 0 :=
      hEb_lim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hneg] with k hkp hk4
    have hlt : Eb 2 3 2 1 k < 0 := by
      simpa using (div_lt_iff₀ (pow_pos hkp 4)).mp hk4
    exact ne_of_lt hlt
  have hev_all : ∀ᶠ k in atTop,
      (A k ≠ 0 ∨ B k ≠ 0) ∧
      σ₁ k ≠ 0 ∧
      LinearSystemF3A 1 2 3 1 2 1 (-1) 0 k (σ₁ k) (A k) (B k) ∧
      charDet 1 2 3 1 2 1 (-1) 0 k (σ₁ k) = 0 ∧
      Eb 2 3 2 1 k / σ₁ k = 2 * ratioF (A k) (B k) k 0 + 3 ∧
      Ea 1 2 1 1 k / σ₁ k = 1 - 2 * ratioF (A k) (B k) k (-1) ∧
      RatioCompatibility 1 2 3 1 2 1 (-1) 0 (A k) (B k) k := by
    filter_upwards [hroot₁, hH_ne, hEa_ne, hEb_ne] with k ⟨hσ1, hdet⟩ hHk hEak hEbk
    have hA_ne : A k ≠ 0 := by
      dsimp [A]
      simp [hHk]
    have hsys : LinearSystemF3A 1 2 3 1 2 1 (-1) 0 k (σ₁ k) (A k) (B k) := by
      rw [linearSystemF3A_iff]
      refine ⟨?_, ?_⟩
      · dsimp [A, B]
        rw [charDet_def] at hdet
        have hexp : Real.exp (k * (-1)) * Real.exp (-k * 0) =
            Real.exp (2 * k * (-1 - 0)) * (Real.exp (-k * (-1)) * Real.exp (k * 0)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        calc
          -(Real.exp (-k * 0) * coeffH 2 3 2 1 k (σ₁ k)) *
              Real.exp (k * (-1)) * coeffC 1 2 1 1 k (σ₁ k) +
            Real.exp (k * 0) * coeffG 2 3 2 1 k (σ₁ k) *
              Real.exp (-k * (-1)) * coeffD 1 2 1 1 k (σ₁ k)
            = -(Real.exp (-k * (-1)) * Real.exp (k * 0) *
                (Real.exp (2 * k * (-1 - 0)) * coeffC 1 2 1 1 k (σ₁ k) *
                  coeffH 2 3 2 1 k (σ₁ k) -
                  coeffG 2 3 2 1 k (σ₁ k) * coeffD 1 2 1 1 k (σ₁ k))) -
              coeffC 1 2 1 1 k (σ₁ k) * coeffH 2 3 2 1 k (σ₁ k) *
                (Real.exp (k * (-1)) * Real.exp (-k * 0) -
                  Real.exp (2 * k * (-1 - 0)) * (Real.exp (-k * (-1)) * Real.exp (k * 0))) := by
              ring
          _ = 0 := by rw [hdet, hexp]; ring
      · dsimp [A, B]; ring
    have hleft := (linearSystemF3A_ratioF_left (by norm_num : (2 : ℝ) ≠ 0)
      (Or.inl hA_ne) hsys.1).2
    have hright := (linearSystemF3A_ratioF_right (by norm_num : (2 : ℝ) ≠ 0)
      (Or.inl hA_ne) hsys.2).2
    have hrat := linearSystemF3A_implies_ratioCompatibility (by norm_num : (2 : ℝ) ≠ 0)
      hσ1 (Or.inl hA_ne) hsys
    exact ⟨Or.inl hA_ne, hσ1, hsys, hdet, hright.symm, hleft.symm, hrat⟩
  refine ⟨hadm, A, B, σ₁, hev_all, ?_, ?_, by norm_num⟩
  · have hFb_eq : (fun k ↦ ratioF (A k) (B k) k 0) =ᶠ[atTop]
        fun k ↦ (Eb 2 3 2 1 k / σ₁ k - 3) / 2 := by
      filter_upwards [hev_all] with k ⟨_, _, _, _, hrb, _, _⟩
      linarith
    refine Tendsto.congr' hFb_eq.symm ?_
    have hlim := (hlimR4.sub (tendsto_const_nhds (x := (3 : ℝ)))).div_const (2 : ℝ)
    convert hlim using 1
    norm_num
  · have hrat_lim := tendsto_Eb_div_Ea 1 2 3 1 2 1 (by norm_num) (by norm_num)
    have hEa_div_σ : Tendsto (fun k ↦ Ea 1 2 1 1 k / σ₁ k) atTop (nhds (5 / 2)) := by
      have hev : (fun k ↦ Ea 1 2 1 1 k / σ₁ k) =ᶠ[atTop]
          fun k ↦ (Eb 2 3 2 1 k / σ₁ k) / (Eb 2 3 2 1 k / Ea 1 2 1 1 k) := by
        filter_upwards [hEb_ne] with k hEbk
        field_simp [hEbk]
      refine Tendsto.congr' hev.symm ?_
      have hlim := hlimR4.div hrat_lim (by norm_num)
      convert hlim using 1
      norm_num
    have hFa_eq : (fun k ↦ ratioF (A k) (B k) k (-1)) =ᶠ[atTop]
        fun k ↦ (1 - Ea 1 2 1 1 k / σ₁ k) / 2 := by
      filter_upwards [hev_all] with k ⟨_, _, _, _, _, hra, _⟩
      linarith
    refine Tendsto.congr' hFa_eq.symm ?_
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hEa_div_σ).div_const (2 : ℝ)
    convert hlim using 1
    norm_num

/-- **Counterexample to the numerator factor in `\ref{COMP}` (Erratum 2)**:
on the physical parameters `(μ_L, μ, μ_R, T(a), T(b), U, a, b) = (1, 2, 3, 2, 3, 1, -1, 0)`
at `k = 1` and `σ = 1`, any boundary data `(f, f'_a, f'_b)` with `f(-1) = 1`, `f(0) = 1`
satisfying the interfacial boundary conditions `\ref{A6}` and `\ref{A7}` yields
`σ = 1 ≠ 1 / 2 = k E_b(1) f(0) / (μ f'_b(0) + μ_R k f(0))` in `\ref{COMP}`
since `μ = 2 ≠ 1 = k`. -/
theorem erratum2_comp_normalization_counterexample :
    AdmissibleLayerParams 1 2 3 2 3 (-1) 0 ∧
      ∃ f fa' fb' : ℝ → ℝ,
        f (-1) = 1 ∧ f 0 = 1 ∧
        fa' (-1) = (-Ea 1 2 2 1 1 / 1 + sCoeff 1 2 1) * f (-1) ∧
        fb' 0 = (Eb 2 3 3 1 1 / 1 + qCoeff 2 3 1) * f 0 ∧
        DirectBoundaryCompatibility 1 2 3 2 3 1 (-1) 0 1 1 f fa' fb' ∧
        ¬ CompatibilityCond 1 2 3 2 3 1 (-1) 0 1 1 f fa' fb' := by
  have hadm : AdmissibleLayerParams 1 2 3 2 3 (-1) 0 := by
    rw [admissibleLayerParams_iff]; norm_num
  refine ⟨hadm, fun _ ↦ 1, fun _ ↦ -Ea 1 2 2 1 1 / 1 + sCoeff 1 2 1,
    fun _ ↦ Eb 2 3 3 1 1 / 1 + qCoeff 2 3 1, rfl, rfl, by simp, by simp, ?_, ?_⟩
  · rw [directBoundaryCompatibility_iff, Ea_def, Eb_def, sCoeff_def, qCoeff_def]
    constructor <;> norm_num
  · rintro ⟨h1, _⟩
    rw [Eb_def, qCoeff_def] at h1
    norm_num at h1

end Papers.arxiv_2203_11150
