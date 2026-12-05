module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.GDA
public import Papers.arxiv_2206_02953.PPM
public import Papers.arxiv_2206_02953.AGDA

/-!
# Main-Text Convergence Theorems and Joint Non-Vacuity Witnesses

Unified main-text convergence theorems (`neurips_2022.tex`, Sections 3–4), finite-sum strongly
convex–strongly concave minimax specializations, and concrete non-degenerate joint witnesses
inhabiting all main-theorem hypotheses simultaneously.

## Main declarations

- **Main-text unified theorems**:
  `gda_ppm_wor_convergence`,
  `gda_ppm_as_convergence`,
  `agda_rr_as_convergence`.
- **Finite-sum SC–SC minimax specializations**:
  `scsc_gda_ppm_wor_convergence`, `scsc_gda_ppm_as_convergence`.
- **Joint intended-domain non-vacuity witnesses**:
  `witnessObj`, `witnessGradX`, `witnessGradY`, `witness_gda_ppm_wor_nonvacuous`,
  `witness_gda_ppm_as_nonvacuous`, `witness_agda_rr_as_nonvacuous`.

## Source correspondence

From `arXiv:2206.02953` (`neurips_2022.tex`):

- : `gda_ppm_wor_convergence`.
- : `gda_ppm_as_convergence`.
- : `agda_rr_as_convergence`.
-  + :
  `scsc_gda_ppm_wor_convergence`, `scsc_gda_ppm_as_convergence`.

## Formalization Notes

- `gda_ppm_wor_convergence` and `gda_ppm_as_convergence` include the explicit log-positivity
  thresholds `1 < ‖avgOperator ω z₀‖ * √n * K / μ` and `1 < ‖avgOperator ω z₀‖ * K / μ`
  (Erratum 1; see `Counterexamples.lean` and `README.md#formalization-notes`).
- `agda_rr_as_convergence` includes the explicit smoothness-ratio bounds `μ₁ ≤ l`, `μ₂ ≤ l`
  (Erratum 2) and initial Lyapunov thresholds `1 ≤ V₀`, `1 < V₀ * √n * K`, `1 < V₀ * K`
  (Erratum 3; see `Counterexamples.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_02953

/-! ### Main-Text Theorem 1: Unified Convergence of GDA-RR/SO and PPM-RR/SO -/

section MainWorTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unified Convergence of GDA-RR/SO and PPM-RR/SO** on
finite-sum `μ`-strongly monotone root-finding problems with `l`-Lipschitz (not necessarily
monotone) components `ω_i`. Under the repaired log-positivity threshold
`1 < ‖avgOperator ω z₀‖ * √n * K / μ`, there exists an explicit step size
`0 < α ≤ μ / (5 n l²)` simultaneously achieving the `O˜(exp(-K / (5 κ²)) + 1 / (n K²))`
expected last-iterate rate for GDA-RR, GDA-SO, PPM-RR, and PPM-SO. -/
theorem gda_ppm_wor_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) ∧
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖gdaSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) ∧
      unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) ∧
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖ppmSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) := by
  have hgda_rr := gda_rr_convergence hn hK hω hμ hroot z₀ hlog
  have hgda_so := gda_so_convergence hn hK hω hμ hroot z₀ hlog
  have hppm_rr := ppm_rr_convergence hn hK hω hμ hroot z₀ hlog
  have hppm_so := ppm_so_convergence hn hK hω hμ hroot z₀ hlog
  exact ⟨_, hgda_rr.1, hgda_rr.2.1, hgda_rr.2.2, hgda_so.2.2, hppm_rr.2.2, hppm_so.2.2⟩

/-! ### Main-Text Theorem 2: Unified Convergence of GDA-AS and PPM-AS -/

/-- **Unified Convergence of GDA-AS and PPM-AS** under
arbitrary adversarial shuffling schedules `τ₁, …, τ_K ∈ S_n`. Under the repaired log-positivity
threshold `1 < ‖avgOperator ω z₀‖ * K / μ`, there exists an explicit step size
`0 < α ≤ μ / (5 n l²)` achieving the uniform `O˜(exp(-K / (5 κ²)) + 1 / K²)` worst-case
last-iterate bound for both GDA-AS and PPM-AS. -/
theorem gda_ppm_as_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * (K : ℝ) / μ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) := by
  have hgda := gda_as_sup_convergence hn hK hω hμ hroot z₀ hlog
  have hppm := ppm_as_sup_convergence hn hK hω hμ hroot z₀ hlog
  exact ⟨_, hgda.1, hgda.2.1, hgda.2.2, hppm.2.2⟩

end MainWorTheorem

/-! ### Finite-Sum SC–SC Minimax Specializations -/

section SCSCMinimax

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Finite-sum strongly convex–strongly concave minimax specialization of
`gda_ppm_wor_convergence` ( + ):
under `l`-component smoothness and `μ`-SC–SC of `avgObj f`, `avgObj f` admits a unique global
minimax point `z*` and GDA-RR/SO and PPM-RR/SO converge to `z*` at rate
`O˜(exp(-K / (5 κ²)) + 1 / (n K²))`. -/
theorem scsc_gda_ppm_wor_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy) (hscsc : IsSCSC μ (avgObj f))
    (z₀ : WithLp 2 (E₁ × E₂))
    (hlog : 1 < ‖avgOperator (fun i ↦ gradOperator (gx i) (gy i)) z₀‖ *
      Real.sqrt (n : ℝ) * (K : ℝ) / μ) :
    let ω := fun i ↦ gradOperator (gx i) (gy i)
    ∃ zStar : WithLp 2 (E₁ × E₂),
      IsMinimaxPoint (avgObj f) zStar ∧
      (∀ z, IsMinimaxPoint (avgObj f) z → z = zStar) ∧
      ∃ α : ℝ, 0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
        unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
          2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
            (2 * μ ^ 2 +
              8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
                (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
              (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) ∧
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖gdaSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
          2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
            (2 * μ ^ 2 +
              8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
                (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
              (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) ∧
        unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
          2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
            (2 * μ ^ 2 +
              8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
                (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
              (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) ∧
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖ppmSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
          2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
            (2 * μ ^ 2 +
              8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
                (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
              (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) := by
  intro ω
  have heq_avg : avgOperator ω = gradOperator (avgGradX gx) (avgGradY gy) :=
    funext (avgOperator_gradOperator_eq gx gy)
  have hsc := scsc_minimax_root_equivalence (l := l) (hcomp.hasLipschitzGrad_avgObj hn) hscsc
  obtain ⟨zStar, hzStar_min, hzStar_uniq⟩ := hsc.2.2.2.2
  have hroot : avgOperator ω zStar = 0 := by
    rw [heq_avg]
    exact (hsc.2.2.2.1 zStar).2 hzStar_min
  have hmono : IsStronglyMonotone μ (avgOperator ω) := by
    rw [heq_avg]
    exact hsc.2.1
  have hlip : ∀ i, LipschitzWith l (ω i) := fun i ↦ hcomp.lipschitzWith_gradOperator i
  exact ⟨zStar, hzStar_min, hzStar_uniq,
    gda_ppm_wor_convergence hn hK hlip hmono hroot z₀ hlog⟩

/-- Finite-sum strongly convex–strongly concave minimax specialization of
`gda_ppm_as_convergence` ( + ). -/
theorem scsc_gda_ppm_as_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy) (hscsc : IsSCSC μ (avgObj f))
    (z₀ : WithLp 2 (E₁ × E₂))
    (hlog : 1 < ‖avgOperator (fun i ↦ gradOperator (gx i) (gy i)) z₀‖ * (K : ℝ) / μ) :
    let ω := fun i ↦ gradOperator (gx i) (gy i)
    ∃ zStar : WithLp 2 (E₁ × E₂),
      IsMinimaxPoint (avgObj f) zStar ∧
      (∀ z, IsMinimaxPoint (avgObj f) z → z = zStar) ∧
      ∃ α : ℝ, 0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
        Finset.univ.sup' Finset.univ_nonempty
            (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
          2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
            (2 * μ ^ 2 +
              24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
                (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
              (μ ^ 2 * (K : ℝ) ^ 2) ∧
        Finset.univ.sup' Finset.univ_nonempty
            (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
          2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
            (2 * μ ^ 2 +
              24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
                (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
              (μ ^ 2 * (K : ℝ) ^ 2) := by
  intro ω
  have heq_avg : avgOperator ω = gradOperator (avgGradX gx) (avgGradY gy) :=
    funext (avgOperator_gradOperator_eq gx gy)
  have hsc := scsc_minimax_root_equivalence (l := l) (hcomp.hasLipschitzGrad_avgObj hn) hscsc
  obtain ⟨zStar, hzStar_min, hzStar_uniq⟩ := hsc.2.2.2.2
  have hroot : avgOperator ω zStar = 0 := by
    rw [heq_avg]
    exact (hsc.2.2.2.1 zStar).2 hzStar_min
  have hmono : IsStronglyMonotone μ (avgOperator ω) := by
    rw [heq_avg]
    exact hsc.2.1
  have hlip : ∀ i, LipschitzWith l (ω i) := fun i ↦ hcomp.lipschitzWith_gradOperator i
  exact ⟨zStar, hzStar_min, hzStar_uniq,
    gda_ppm_as_convergence hn hK hlip hmono hroot z₀ hlog⟩

end SCSCMinimax

/-! ### Main-Text Theorem 3: Unified Convergence of AGDA-RR and AGDA-AS -/

section MainAgdaTheorem

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- **Unified Convergence of AGDA-RR and AGDA-AS** for smooth finite-sum
two-sided PŁ objectives with bounded gradient variance. Under the repaired smoothness-ratio
bounds `μ₁ ≤ l`, `μ₂ ≤ l` and initial Lyapunov thresholds `1 ≤ V₀` and `1 < V₀ * K` (which
implies `1 < V₀ * √n * K` since `n ≥ 1`), there exist explicit step sizes
`0 < α_rr, α_as ≤ 1 / (5 η n l)` with `η = 73 l² / (2 μ₂²)` and `λ = 1 / 10` achieving the
`O˜(exp(-K / (365 κ³)) + 1 / (n K²))` expected rate for AGDA-RR and the
`O˜(exp(-K / (365 κ³)) + 1 / K²)` worst-case rate for AGDA-AS, with explicit universal
constants `agdaRRConst = 330000` and `agdaASConst = 4700000`. -/
theorem agda_rr_as_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ₁ μ₂ σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (z₀ : WithLp 2 (E₁ × E₂))
    (hV₁ : 1 ≤ lyapunov (avgObj f) (1 / 10) z₀)
    (hlog : 1 < lyapunov (avgObj f) (1 / 10) z₀ * (K : ℝ)) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let V₀ : ℝ := lyapunov (avgObj f) (1 / 10) z₀
    (∃ α_rr : ℝ, 0 < α_rr ∧ α_rr ≤ 1 / (5 * η * (n : ℝ) * (l : ℝ)) ∧
      unifExpect (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α_rr (η * α_rr) ps z₀)) ≤
        Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
          (μ₁ + agdaRRConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * Real.sqrt (n : ℝ) * (K : ℝ))) ^ 2) /
            (μ₁ * (n : ℝ) * (K : ℝ) ^ 2)) ∧
    (∃ α_as : ℝ, 0 < α_as ∧ α_as ≤ 1 / (5 * η * (n : ℝ) * (l : ℝ)) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
            lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α_as (η * α_as) ps z₀)) ≤
        Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
          (μ₁ + agdaASConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * (K : ℝ))) ^ 2) /
            (μ₁ * (K : ℝ) ^ 2)) := by
  have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt hn_ge
  have hVK_pos : 0 < lyapunov (avgObj f) (1 / 10) z₀ * (K : ℝ) := by linarith
  have hlog_rr : 1 < lyapunov (avgObj f) (1 / 10) z₀ * Real.sqrt (n : ℝ) * (K : ℝ) := by
    have hmul : lyapunov (avgObj f) (1 / 10) z₀ * (K : ℝ) ≤
        lyapunov (avgObj f) (1 / 10) z₀ * Real.sqrt (n : ℝ) * (K : ℝ) := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hV0 : 0 ≤ lyapunov (avgObj f) (1 / 10) z₀ := by linarith
      nlinarith
    exact hlog.trans_le hmul
  have hrr := agda_rr_convergence hn hK hcomp h2pl hbgv hμ₁l hμ₂l z₀ hV₁ hlog_rr
  have has := agda_as_sup_convergence hn hK hcomp h2pl hbgv hμ₁l hμ₂l z₀ hV₁ hlog
  exact ⟨⟨_, hrr.1, hrr.2.1, hrr.2.2⟩, ⟨_, has.1, has.2.1, has.2.2⟩⟩

end MainAgdaTheorem

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete two-component bilinearly-coupled saddle objective on `WithLp 2 (ℝ × ℝ)` (`n = 2`),
with non-identical stochastic components (`σ = 1 > 0`), bilinear coupling `x y`, smoothness
modulus `l = √2`, strong convexity–strong concavity / two-sided PŁ moduli `μ₁ = μ₂ = 1`, and
unique saddle point `z* = (0, 0)`:
- `f₀(x, y) = (x² - y²) / 2 + x y + x`
- `f₁(x, y) = (x² - y²) / 2 + x y - x`
- `F(x, y) = (x² - y²) / 2 + x y`. -/
noncomputable def witnessObj : Fin 2 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun i z ↦
    ((WithLp.ofLp z).1 ^ 2 - (WithLp.ofLp z).2 ^ 2) / 2 +
      (WithLp.ofLp z).1 * (WithLp.ofLp z).2 +
      (if i = 0 then (1 : ℝ) else -1) * (WithLp.ofLp z).1

/-- Partial `x`-gradient of `witnessObj`. -/
noncomputable def witnessGradX : Fin 2 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun i z ↦ (WithLp.ofLp z).1 + (WithLp.ofLp z).2 + (if i = 0 then (1 : ℝ) else -1)

/-- Partial `y`-gradient of `witnessObj`. -/
noncomputable def witnessGradY : Fin 2 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun _ z ↦ (WithLp.ofLp z).1 - (WithLp.ofLp z).2

private theorem withLp_fst_fderiv (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp w).1) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
  (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt

private theorem withLp_snd_fderiv (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp w).2) (WithLp.sndL 2 ℝ ℝ ℝ) z :=
  (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt

/-- `witnessObj` is `√2`-component smooth on `WithLp 2 (ℝ × ℝ)`. -/
theorem witness_isComponentSmooth :
    IsComponentSmooth (Real.sqrt 2) witnessObj witnessGradX witnessGradY := by
  rw [isComponentSmooth_iff]
  intro i
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨Real.sqrt_nonneg _, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hx := withLp_fst_fderiv z
    have hy := withLp_snd_fderiv z
    have hq := ((hx.mul hx).sub (hy.mul hy)).const_mul (2⁻¹ : ℝ)
    have hxy := hx.mul hy
    have hl := hx.const_mul (if i = 0 then (1 : ℝ) else -1)
    have hsum := (hq.add hxy).add hl
    convert hsum using 1
    · funext w
      simp only [witnessObj, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, sq]
      ring
    · ext v
      simp only [innerSL_apply_apply, WithLp.prod_inner_apply, add_apply, sub_apply, smul_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
        witnessGradX, witnessGradY, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
  · have hsq : ‖WithLp.toLp 2 (witnessGradX i z₁, witnessGradY i z₁) -
        WithLp.toLp 2 (witnessGradX i z₂, witnessGradY i z₂)‖ ^ 2 ≤
        (Real.sqrt 2 * ‖z₁ - z₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        WithLp.ofLp_fst, WithLp.ofLp_snd, witnessGradX, witnessGradY, Real.norm_eq_abs, sq_abs]
      linarith [show
        ((WithLp.ofLp z₁).1 + (WithLp.ofLp z₁).2 + (if i = 0 then (1 : ℝ) else -1) -
          ((WithLp.ofLp z₂).1 + (WithLp.ofLp z₂).2 + (if i = 0 then (1 : ℝ) else -1))) ^ 2 +
        ((WithLp.ofLp z₁).1 - (WithLp.ofLp z₁).2 -
          ((WithLp.ofLp z₂).1 - (WithLp.ofLp z₂).2)) ^ 2 =
        2 * (((WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1) ^ 2 +
          ((WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2) ^ 2) by ring]
    nlinarith [norm_nonneg (WithLp.toLp 2 (witnessGradX i z₁, witnessGradY i z₁) -
      WithLp.toLp 2 (witnessGradX i z₂, witnessGradY i z₂)),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (z₁ - z₂))]

private theorem witness_avgObj_eq (z : WithLp 2 (ℝ × ℝ)) :
    avgObj witnessObj z =
      ((WithLp.ofLp z).1 ^ 2 - (WithLp.ofLp z).2 ^ 2) / 2 +
        (WithLp.ofLp z).1 * (WithLp.ofLp z).2 := by
  simp [avgObj_apply, Fin.sum_univ_two, witnessObj]
  ring

/-- `avgObj witnessObj` is `1`-strongly convex–strongly concave. -/
theorem witness_isSCSC : IsSCSC 1 (avgObj witnessObj) := by
  have heq : avgObj witnessObj = batchGdaLowerObj 2 1 := by
    funext z
    rw [witness_avgObj_eq, batchGdaLowerObj_apply]
    ring
  rw [heq]
  exact batchGdaLowerObj_isSCSC zero_lt_one

/-- `avgObj witnessObj` satisfies `IsTwoSidedPL 1 1`. -/
theorem witness_isTwoSidedPL :
    IsTwoSidedPL 1 1 (avgObj witnessObj) (avgGradX witnessGradX) (avgGradY witnessGradY) := by
  rw [isTwoSidedPL_def]
  have hmax : ∀ x : ℝ, x ∈ argmaxSet (avgObj witnessObj) x := by
    intro x
    rw [mem_argmaxSet_iff]
    intro y'
    simp only [witness_avgObj_eq]
    linarith [sq_nonneg (y' - x)]
  have hmin : ∀ y : ℝ, (-y) ∈
      {x : ℝ | IsMinOn (fun x' : ℝ ↦ avgObj witnessObj (WithLp.toLp 2 (x', y))) Set.univ x} := by
    intro y
    change IsMinOn (fun x' : ℝ ↦ avgObj witnessObj (WithLp.toLp 2 (x', y))) Set.univ (-y)
    rw [isMinOn_univ_iff]
    intro x'
    simp only [witness_avgObj_eq]
    linarith [sq_nonneg (x' + y)]
  refine ⟨zero_lt_one, zero_lt_one, fun x ↦ ⟨x, hmax x⟩, fun y ↦ ⟨-y, hmin y⟩, ?_, ?_⟩
  · intro x y
    have hsInf :
        sInf ((fun x' : ℝ ↦ avgObj witnessObj (WithLp.toLp 2 (x', y))) '' Set.univ) =
          -y ^ 2 := by
      refine IsLeast.csInf_eq ⟨⟨-y, Set.mem_univ _, by dsimp only; rw [witness_avgObj_eq]; ring⟩,
        ?_⟩
      rintro _ ⟨x', -, rfl⟩
      simp only [witness_avgObj_eq]
      linarith [sq_nonneg (x' + y)]
    rw [hsInf, witness_avgObj_eq]
    simp only [avgGradX_apply, Fin.sum_univ_two, Fin.isValue, witnessGradX, ↓reduceIte,
      one_ne_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    linarith [show ((2 : ℝ)⁻¹ * (x + y + 1 + (x + y + -1))) ^ 2 = (x + y) ^ 2 by ring]
  · intro x y
    rw [bestResponse_eq_of_mem_argmaxSet (hmax x), witness_avgObj_eq, witness_avgObj_eq]
    simp only [avgGradY_apply, Fin.sum_univ_two, witnessGradY, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    linarith [show ((2 : ℝ)⁻¹ * (x - y + (x - y))) ^ 2 = (x - y) ^ 2 by ring]

/-- `witnessObj` has bounded gradient variance with `σ = 1` (exact variance `1` everywhere). -/
theorem witness_hasBoundedGradVariance :
    HasBoundedGradVariance 1 (fun i ↦ gradOperator (witnessGradX i) (witnessGradY i)) := by
  rw [hasBoundedGradVariance_iff]
  refine ⟨zero_lt_one, fun z ↦ ?_⟩
  have havg : avgOperator (fun i ↦ gradOperator (witnessGradX i) (witnessGradY i)) z =
      WithLp.toLp 2 ((WithLp.ofLp z).1 + (WithLp.ofLp z).2,
        (WithLp.ofLp z).2 - (WithLp.ofLp z).1) := by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp [avgOperator_apply, gradOperator_apply, Fin.sum_univ_two,
      witnessGradX, witnessGradY] <;> ring
  rw [havg, Fin.sum_univ_two]
  have hn0 : ‖gradOperator (witnessGradX 0) (witnessGradY 0) z -
      WithLp.toLp 2 ((WithLp.ofLp z).1 + (WithLp.ofLp z).2,
        (WithLp.ofLp z).2 - (WithLp.ofLp z).1)‖ ^ 2 = 1 := by
    rw [gradOperator_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp [witnessGradX, witnessGradY]
  have hn1 : ‖gradOperator (witnessGradX 1) (witnessGradY 1) z -
      WithLp.toLp 2 ((WithLp.ofLp z).1 + (WithLp.ofLp z).2,
        (WithLp.ofLp z).2 - (WithLp.ofLp z).1)‖ ^ 2 = 1 := by
    rw [gradOperator_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp [witnessGradX, witnessGradY]
  rw [hn0, hn1]
  norm_num

/-- Non-vacuous instantiation of `scsc_gda_ppm_wor_convergence` (hence `gda_ppm_wor_convergence`)
on `witnessObj` (`n = 2`, `K = 2`, `l = √2`, `μ = 1`, `σ_*² = 1 > 0`, `z₀ = (2, 0)`). -/
theorem witness_gda_ppm_wor_nonvacuous :
    let l : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2, 0)
    let ω := fun i ↦ gradOperator (witnessGradX i) (witnessGradY i)
    0 < gradVarianceAt ω 0 ∧
      ∃ zStar : WithLp 2 (ℝ × ℝ),
        IsMinimaxPoint (avgObj witnessObj) zStar ∧
        ∃ α : ℝ, 0 < α ∧ α ≤ 1 / (5 * (2 : ℝ) * (l : ℝ) ^ 2) ∧
          unifExpect (fun τs : Fin 2 → Equiv.Perm (Fin 2) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
            2 * Real.exp (-(2 : ℝ) / (5 * ((l : ℝ) / 1) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
              (2 * 1 ^ 2 +
                8 * ((l : ℝ) / 1) ^ 2 * gradVarianceAt ω zStar *
                  (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (2 : ℝ) * (2 : ℝ) / 1)) ^ 3) /
                (1 ^ 2 * (2 : ℝ) * (2 : ℝ) ^ 2) := by
  intro l z₀ ω
  have hvar : 0 < gradVarianceAt ω 0 := by
    rw [gradVarianceAt_def, Fin.sum_univ_two]
    simp only [ω, gradOperator_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
      WithLp.toLp_snd, witnessGradX, witnessGradY, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have hnorm_z₀ : ‖avgOperator ω z₀‖ = 2 * Real.sqrt 2 := by
    have havg : avgOperator ω z₀ = WithLp.toLp 2 (2, -2) := by
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      ext <;> simp [ω, z₀, avgOperator_apply, gradOperator_apply, Fin.sum_univ_two,
        witnessGradX, witnessGradY] <;> ring
    rw [havg]
    have hsq : ‖(WithLp.toLp 2 (2, -2) : WithLp 2 (ℝ × ℝ))‖ ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hlog : 1 < ‖avgOperator ω z₀‖ * Real.sqrt (2 : ℝ) * (2 : ℝ) / 1 := by
    rw [hnorm_z₀, show 2 * Real.sqrt 2 * Real.sqrt 2 * 2 / 1 =
      4 * (Real.sqrt 2 ^ 2) by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨zStar, hzStar, -, α, hα, hα_le, hgda_rr, -⟩ :=
    scsc_gda_ppm_wor_convergence (n := 2) (K := 2) (l := l) (μ := 1)
      (by decide) (by decide) witness_isComponentSmooth witness_isSCSC z₀ hlog
  exact ⟨hvar, zStar, hzStar, α, hα, hα_le, hgda_rr⟩

/-- Non-vacuous instantiation of `scsc_gda_ppm_as_convergence` (hence `gda_ppm_as_convergence`)
on `witnessObj` (`n = 2`, `K = 2`, `l = √2`, `μ = 1`, `z₀ = (2, 0)`). -/
theorem witness_gda_ppm_as_nonvacuous :
    let l : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2, 0)
    let ω := fun i ↦ gradOperator (witnessGradX i) (witnessGradY i)
    ∃ zStar : WithLp 2 (ℝ × ℝ),
      IsMinimaxPoint (avgObj witnessObj) zStar ∧
      ∃ α : ℝ, 0 < α ∧ α ≤ 1 / (5 * (2 : ℝ) * (l : ℝ) ^ 2) ∧
        Finset.univ.sup' Finset.univ_nonempty
            (fun τs : Fin 2 → Equiv.Perm (Fin 2) ↦ ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
          2 * Real.exp (-(2 : ℝ) / (5 * ((l : ℝ) / 1) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
            (2 * 1 ^ 2 +
              24 * ((l : ℝ) / 1) ^ 2 * gradVarianceAt ω zStar *
                (Real.log (‖avgOperator ω z₀‖ * (2 : ℝ) / 1)) ^ 3) /
              (1 ^ 2 * (2 : ℝ) ^ 2) := by
  intro l z₀ ω
  have hnorm_z₀ : ‖avgOperator ω z₀‖ = 2 * Real.sqrt 2 := by
    have havg : avgOperator ω z₀ = WithLp.toLp 2 (2, -2) := by
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      ext <;> simp [ω, z₀, avgOperator_apply, gradOperator_apply, Fin.sum_univ_two,
        witnessGradX, witnessGradY] <;> ring
    rw [havg]
    have hsq : ‖(WithLp.toLp 2 (2, -2) : WithLp 2 (ℝ × ℝ))‖ ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hlog : 1 < ‖avgOperator ω z₀‖ * (2 : ℝ) / 1 := by
    rw [hnorm_z₀]
    have hgt : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  obtain ⟨zStar, hzStar, -, α, hα, hα_le, -, hppm_as⟩ :=
    scsc_gda_ppm_as_convergence (n := 2) (K := 2) (l := l) (μ := 1)
      (by decide) (by decide) witness_isComponentSmooth witness_isSCSC z₀ hlog
  exact ⟨zStar, hzStar, α, hα, hα_le, hppm_as⟩

/-- Non-vacuous instantiation of `agda_rr_as_convergence` on `witnessObj` (`n = 2`, `K = 2`,
`l = √2`, `μ₁ = μ₂ = 1`, `σ = 1`, `z₀ = (2, 0)`), jointly verifying `IsComponentSmooth`,
`IsTwoSidedPL`, `HasBoundedGradVariance`, `μ₁ ≤ l`, `μ₂ ≤ l`, `1 ≤ V₀`, and `1 < V₀ * K`. -/
theorem witness_agda_rr_as_nonvacuous :
    let l : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2, 0)
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * 1 ^ 2)
    let κ : ℝ := max ((l : ℝ) / 1) ((l : ℝ) / 1)
    let V₀ : ℝ := lyapunov (avgObj witnessObj) (1 / 10) z₀
    1 ≤ V₀ ∧ 1 < V₀ * (2 : ℝ) ∧
      (∃ α_rr : ℝ, 0 < α_rr ∧ α_rr ≤ 1 / (5 * η * (2 : ℝ) * (l : ℝ)) ∧
        unifExpect (fun ps : Fin 2 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
            lyapunov (avgObj witnessObj) (1 / 10)
              (agdaWorRun witnessGradX witnessGradY α_rr (η * α_rr) ps z₀)) ≤
          Real.exp (-(2 : ℝ) / (365 * κ ^ 3)) * V₀ +
            (1 + agdaRRConst * κ ^ 8 * 1 ^ 2 *
              (Real.log (V₀ * Real.sqrt (2 : ℝ) * (2 : ℝ))) ^ 2) /
              (1 * (2 : ℝ) * (2 : ℝ) ^ 2)) ∧
      (∃ α_as : ℝ, 0 < α_as ∧ α_as ≤ 1 / (5 * η * (2 : ℝ) * (l : ℝ)) ∧
        Finset.univ.sup' Finset.univ_nonempty
            (fun ps : Fin 2 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
              lyapunov (avgObj witnessObj) (1 / 10)
                (agdaWorRun witnessGradX witnessGradY α_as (η * α_as) ps z₀)) ≤
          Real.exp (-(2 : ℝ) / (365 * κ ^ 3)) * V₀ +
            (1 + agdaASConst * κ ^ 8 * 1 ^ 2 * (Real.log (V₀ * (2 : ℝ))) ^ 2) /
              (1 * (2 : ℝ) ^ 2)) := by
  intro l z₀ η κ V₀
  have hphi : ∀ x : ℝ, bestResponse (avgObj witnessObj) x = x ^ 2 := by
    intro x
    have hmax : x ∈ argmaxSet (avgObj witnessObj) x := by
      rw [mem_argmaxSet_iff]
      intro y'
      simp only [witness_avgObj_eq]
      linarith [sq_nonneg (y' - x)]
    rw [bestResponse_eq_of_mem_argmaxSet hmax, witness_avgObj_eq]
    ring
  have hphi_min : bestResponseMin (avgObj witnessObj) = 0 := by
    have hmin : (0 : ℝ) ∈ argminBestResponse (avgObj witnessObj) := by
      rw [mem_argminBestResponse_iff]
      intro x'
      rw [hphi, hphi]
      linarith [sq_nonneg x']
    rw [bestResponseMin_eq_of_mem_argminBestResponse hmin, hphi]
    norm_num
  have hV₀_val : V₀ = 21 / 5 := by
    change lyapunov (avgObj witnessObj) (1 / 10) z₀ = 21 / 5
    rw [lyapunov_apply, hphi, hphi_min, witness_avgObj_eq]
    simp [z₀]
    norm_num
  have hV₁ : 1 ≤ V₀ := by rw [hV₀_val]; norm_num
  have hlog : 1 < V₀ * (2 : ℝ) := by rw [hV₀_val]; norm_num
  have h1le : (1 : ℝ) ≤ (l : ℝ) := by
    change (1 : ℝ) ≤ Real.sqrt 2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact ⟨hV₁, hlog, agda_rr_as_convergence (n := 2) (K := 2) (l := l) (μ₁ := 1) (μ₂ := 1)
    (σ := 1) (by decide) (by decide) witness_isComponentSmooth witness_isTwoSidedPL
    witness_hasBoundedGradVariance h1le h1le z₀ hV₁ hlog⟩

end NonVacuityWitnesses

end Papers.arxiv_2206_02953
