module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09573.Framework
public import Papers.arxiv_2207_09573.JointExperiment

/-!
# Source Discrepancy 1: Finite-Prefix Projections of Infinite Bayesian Experiments

Formalization of the genuine-carrier counterexample and repaired finite-horizon projection
identities for Section 2, Proposition 1 (`main.tex`, line 174) of
Agustin G. Nogales, *Consistency of the Bayes Estimator of a Regression Curve* (`arXiv:2207.09573`).

## Main results

* `Papers.arxiv_2207_09573.piInf_map_projFin`: pushing forward $\Pi_{\mathbb{N}}$ along the full
  prefix projection $(\pi'_{(n),\mathbb{N}}, \pi_{\mathbb{N}}, q_{\mathbb{N}})$ recovers $\Pi_n$.
* `Papers.arxiv_2207_09573.piInf_map_projFinFst`: pushing forward $\Pi_{\mathbb{N}}$ along the
  omitted-$x_2$ projection $(\pi'_{(n),\mathbb{N}}, \pi_{1,\mathbb{N}}, q_{\mathbb{N}})$ equals the
  corresponding marginal of $\Pi_n$.
* `Papers.arxiv_2207_09573.discrepancy1_counterexample`: on $\Omega_1 = \mathrm{Unit}$,
  $\Omega_2 = \mathrm{Bool}$, $\Theta = \mathrm{Unit}$, the omitted-$x_2$ pushforward of
  $\Pi_{\mathbb{N}}$ does not match $\Pi_n$ even after embedding
  $x_1 \mapsto (x_1, \mathrm{false})$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2207_09573

section Discrepancy1

variable {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Projecting the infinite-horizon experiment measure `piInf Q R` onto the first `n` sample
coordinates together with `(x, θ)` recovers the finite-horizon experiment measure `piFin Q R n`. -/
theorem piInf_map_projFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piInf Q R).map
        (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (fun i : Fin n ↦ z.1 i, z.2.1, z.2.2)) =
      piFin Q R n :=
  map_piInf_prefix_obs_param Q R n

/-- Projecting `piInf Q R` onto `(x'_{(n)}, x₁, θ)` (omitting `x₂`) equals the corresponding
marginal of `piFin Q R n`. -/
theorem piInf_map_projFinFst (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piInf Q R).map
        (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (fun i : Fin n ↦ z.1 i, z.2.1.1, z.2.2)) =
      (piFin Q R n).map
        (fun z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (z.1, z.2.1.1, z.2.2)) :=
  map_piInf_prefix_obs1_param Q R n

/-- Counterexample showing that the omitted-`x₂` pushforward of `piInf` does not equal `piFin`
even after embedding `x₁ ↦ (x₁, false)` on `Ω₁ = Unit`, `Ω₂ = Bool`, `Θ = Unit`. -/
theorem discrepancy1_counterexample (n : ℕ) :
    (piInf (Measure.dirac ()) (Kernel.const Unit (Measure.dirac ((), true)))).map
      ((fun z : (Fin n → Unit × Bool) × Unit × Unit ↦ (z.1, (z.2.1, false), z.2.2)) ∘
        (fun z : (ℕ → Unit × Bool) × (Unit × Bool) × Unit ↦
          (fun i : Fin n ↦ z.1 i, z.2.1.1, z.2.2))) ≠
      piFin (Measure.dirac ()) (Kernel.const Unit (Measure.dirac ((), true))) n := by
  intro h_eq
  let Q : Measure Unit := Measure.dirac ()
  let R : Kernel Unit (Unit × Bool) := Kernel.const Unit (Measure.dirac ((), true))
  let embed : (Fin n → Unit × Bool) × Unit × Unit →
      (Fin n → Unit × Bool) × (Unit × Bool) × Unit :=
    fun z ↦ (z.1, (z.2.1, false), z.2.2)
  let proj : (ℕ → Unit × Bool) × (Unit × Bool) × Unit →
      (Fin n → Unit × Bool) × Unit × Unit :=
    fun z ↦ (fun i : Fin n ↦ z.1 i, z.2.1.1, z.2.2)
  change (piInf Q R).map (embed ∘ proj) = piFin Q R n at h_eq
  let S : Set ((Fin n → Unit × Bool) × (Unit × Bool) × Unit) := {z | z.2.1.2 = true}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have h_eval := congrArg
    (fun μ : Measure ((Fin n → Unit × Bool) × (Unit × Bool) × Unit) ↦ μ S) h_eq
  have h_lhs : ((piInf Q R).map (embed ∘ proj)) S = 0 := by
    rw [Measure.map_apply (by fun_prop) hS]
    have hpre : (embed ∘ proj) ⁻¹' S = ∅ := by ext z; simp [S, embed, proj]
    rw [hpre, measure_empty]
  have h_rhs : piFin Q R n S = 1 := by
    have hsub : Set.univ ×ˢ ({(((), true) : Unit × Bool)} ×ˢ Set.univ) ⊆ S := by
      rintro ⟨x', ⟨u, b⟩, θ⟩ ⟨_, hb, _⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hb
      simp [S, hb.2]
    refine le_antisymm prob_le_one (le_trans ?_ (measure_mono hsub))
    rw [piFin_apply_prod Q R n MeasurableSet.univ (measurableSet_singleton _) MeasurableSet.univ]
    simp [Q, R]
  rw [h_lhs, h_rhs] at h_eval
  exact zero_ne_one h_eval

end Discrepancy1

end Papers.arxiv_2207_09573
