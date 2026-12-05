module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan, James A. Yorke,
   "Extinction of multiple populations and a team of Die-out Lyapunov functions",
   arXiv:2203.01432, https://arxiv.org/abs/2203.01432, DOI: https://doi.org/10.1137/22m1500253.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2203_01432.Defs
public import Papers.arxiv_2203_01432.DieOutTeam

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three-Predator One-Prey and Five-Predator Two-Prey Resource Examples

This module formalizes Examples 1 and 3 of Naghmeh Akhavan and James A. Yorke, *"Extinction of
multiple populations and a team of Die-out Lyapunov functions"* (`arXiv:2203.01432`,
*SIAM J. Appl. Dyn. Syst.* 2023), using standard Lean axioms:

- **Example 1 (`ex:4D`)**: the `3 × 1` three-predator one-prey subsystem, its three team vectors
  `ν^{(34)}, ν^{(24)}, ν^{(23)}`, logarithmic Lyapunov formulas, pairwise sign dichotomy, and
  exact identification of the two dying predators when one strictly maximizes `cᵢ / sᵢ`.
- **Example 3 (`ex: 2 7D`)**: the `5 × 2` five-predator two-prey subsystem with nullity `≥ 3`,
  general Plücker `2 × 2` determinant null vectors, logarithmic, Lie-derivative, and exponential
  Lyapunov formulas for `ν^{(367)}, ν^{(467)}, ν^{(567)}`, and a concrete generic `5 × 2` matrix
  realizing all `Nat.choose 5 3 = 10` team supports.

## Main declarations

- `Papers.arxiv_2203_01432.ex3x1S`, `Papers.arxiv_2203_01432.ex3x1Nu34`,
  `Papers.arxiv_2203_01432.ex3x1Nu24`, `Papers.arxiv_2203_01432.ex3x1Nu23`,
  `Papers.arxiv_2203_01432.ex3x1_nullVectors_mem`,
  `Papers.arxiv_2203_01432.ex3x1_logLyapunov_formulas`,
  `Papers.arxiv_2203_01432.ex3x1_pair_sign_dichotomy`,
  `Papers.arxiv_2203_01432.ex3x1_two_fixed_predators_dieOut`.
- `Papers.arxiv_2203_01432.pluckerNullVec`, `Papers.arxiv_2203_01432.ex5x2_finrank_ge_three`,
  `Papers.arxiv_2203_01432.ex5x2_pluckerNullVec_mem_nullSpace`,
  `Papers.arxiv_2203_01432.ex5x2GenericS`,
  `Papers.arxiv_2203_01432.ex5x2_generic_ten_team_supports_witness`.

## Source correspondence

`main.tex` (`arXiv:2203.01432`):
- Example 1 (`ex:4D`, `eq:34`–`eq:32`): `ex3x1_nullVectors_mem`, `ex3x1_logLyapunov_formulas`,
  `ex3x1_pair_sign_dichotomy`, `ex3x1_two_fixed_predators_dieOut`.
- Example 3 (`ex: 2 7D`): `ex5x2_finrank_ge_three`, `ex5x2_pluckerNullVec_mem_nullSpace`,
  `ex5x2_sample_nullVectors_formulas`, `ex5x2_generic_ten_team_supports_witness`.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2203_01432

/-! ### Shared Analytical Helpers -/

section Helpers

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2

private lemma tendsto_exp_sub_mul_atTop {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ Real.exp (a - b * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -b * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ a + -b * t) atTop atBot :=
    tendsto_atBot_add_const_left atTop a h1
  convert Real.tendsto_exp_atBot.comp h2 using 1
  ext t
  simp only [Function.comp_apply]
  ring_nf

private lemma tendsto_zero_of_nonneg_le_exp {f : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (h0 : ∀ t ≥ 0, 0 ≤ f t) (hle : ∀ t ≥ 0, f t ≤ Real.exp (a - b * t)) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero'
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ h0 t ht)
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hle t ht)
    (tendsto_exp_sub_mul_atTop hb)

end Helpers

/-! ### Part 2: Example 1 (`ex:4D`) -/

section Ex3x1

/-- The `3 × 1` three-predator one-prey response matrix `S = [s₂₁, s₃₁, s₄₁]ᵀ`. -/
def ex3x1S (s₂₁ s₃₁ s₄₁ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) i

/-- Definitional unfolding of `ex3x1S`. -/
theorem ex3x1S_def (s₂₁ s₃₁ s₄₁ : ℝ) :
    ex3x1S s₂₁ s₃₁ s₄₁ = Matrix.of fun i _ ↦ (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) i := by rfl

@[simp, grind =]
theorem ex3x1S_apply (s₂₁ s₃₁ s₄₁ : ℝ) (i : Fin 3) (j : Fin 1) :
    ex3x1S s₂₁ s₃₁ s₄₁ i j = (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) i := by rfl

/-- Null vector `ν^{(34)} = [0, s₄₁, -s₃₁]` supported on predators 3 and 4. -/
def ex3x1Nu34 (s₃₁ s₄₁ : ℝ) : Fin 3 → ℝ := ![0, s₄₁, -s₃₁]

/-- Definitional unfolding of `ex3x1Nu34`. -/
theorem ex3x1Nu34_def (s₃₁ s₄₁ : ℝ) : ex3x1Nu34 s₃₁ s₄₁ = ![0, s₄₁, -s₃₁] := by rfl

@[simp, grind =]
theorem ex3x1Nu34_apply (s₃₁ s₄₁ : ℝ) (i : Fin 3) :
    ex3x1Nu34 s₃₁ s₄₁ i = (![0, s₄₁, -s₃₁] : Fin 3 → ℝ) i := by rfl

/-- Null vector `ν^{(24)} = [-s₄₁, 0, s₂₁]` supported on predators 2 and 4. -/
def ex3x1Nu24 (s₂₁ s₄₁ : ℝ) : Fin 3 → ℝ := ![-s₄₁, 0, s₂₁]

/-- Definitional unfolding of `ex3x1Nu24`. -/
theorem ex3x1Nu24_def (s₂₁ s₄₁ : ℝ) : ex3x1Nu24 s₂₁ s₄₁ = ![-s₄₁, 0, s₂₁] := by rfl

@[simp, grind =]
theorem ex3x1Nu24_apply (s₂₁ s₄₁ : ℝ) (i : Fin 3) :
    ex3x1Nu24 s₂₁ s₄₁ i = (![-s₄₁, 0, s₂₁] : Fin 3 → ℝ) i := by rfl

/-- Null vector `ν^{(23)} = [-s₃₁, s₂₁, 0]` supported on predators 2 and 3. -/
def ex3x1Nu23 (s₂₁ s₃₁ : ℝ) : Fin 3 → ℝ := ![-s₃₁, s₂₁, 0]

/-- Definitional unfolding of `ex3x1Nu23`. -/
theorem ex3x1Nu23_def (s₂₁ s₃₁ : ℝ) : ex3x1Nu23 s₂₁ s₃₁ = ![-s₃₁, s₂₁, 0] := by rfl

@[simp, grind =]
theorem ex3x1Nu23_apply (s₂₁ s₃₁ : ℝ) (i : Fin 3) :
    ex3x1Nu23 s₂₁ s₃₁ i = (![-s₃₁, s₂₁, 0] : Fin 3 → ℝ) i := by rfl

private lemma ex3x1_mem_nullSpace_iff {s₂₁ s₃₁ s₄₁ : ℝ} {η : Fin 3 → ℝ} :
    η ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁) ↔ s₂₁ * η 0 + s₃₁ * η 1 + s₄₁ * η 2 = 0 := by
  rw [mem_nullSpace_iff]
  constructor
  · intro h
    have h0 := congrFun h 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex3x1S_apply] using h0
  · intro h
    ext j
    fin_cases j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex3x1S_apply] using h

private lemma ex3x1_two_support_mem_team {s₂₁ s₃₁ s₄₁ : ℝ} (hs₂ : s₂₁ ≠ 0) (hs₃ : s₃₁ ≠ 0)
    (hs₄ : s₄₁ ≠ 0) {ν : Fin 3 → ℝ} (hν : ν ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁)) {k₀ : Fin 3}
    (hk₀ : ν k₀ = 0) (hne : ∀ i : Fin 3, i ≠ k₀ → ν i ≠ 0) :
    ν ∈ team (ex3x1S s₂₁ s₃₁ s₄₁) := by
  have hs : ∀ i : Fin 3, (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) i ≠ 0 :=
    forall_fin3 hs₂ hs₃ hs₄
  have hν_ne : ν ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ k₀ := by
      fin_cases k₀
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    exact fun h0 ↦ hne j hj (congrFun h0 j)
  rw [mem_team_iff_minimal_support]
  refine ⟨hν, hν_ne, fun η hη hη_ne hsub ↦ ?_⟩
  have hη_k₀ : η k₀ = 0 := by
    by_contra h
    have hmem := hsub (Function.mem_support.mpr h)
    exact hmem hk₀
  have hη_eq : ∑ i : Fin 3, (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) i * η i = 0 := by
    simpa [Fin.sum_univ_three] using ex3x1_mem_nullSpace_iff.mp hη
  ext i
  simp only [Function.mem_support]
  by_cases hi : i = k₀
  · subst hi; simp [hη_k₀, hk₀]
  · refine ⟨fun _ ↦ hne i hi, fun _ hηi ↦ ?_⟩
    have hrest : ∀ j : Fin 3, η j = 0 := fun j ↦ by
      by_cases hjk : j = k₀
      · exact hjk ▸ hη_k₀
      · by_cases hji : j = i
        · exact hji ▸ hηi
        · have hsum0 : (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) j * η j = 0 := by
            have hall : ∀ m : Fin 3, m ≠ j → (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) m * η m = 0 := by
              intro m hmj
              have : m = k₀ ∨ m = i := by omega
              rcases this with rfl | rfl <;> simp [hη_k₀, hηi]
            rwa [Finset.sum_eq_single j (fun m _ hmj ↦ hall m hmj) (by simp)] at hη_eq
          exact (mul_eq_zero.mp hsum0).resolve_left (hs j)
    exact hη_ne (funext hrest)

/-- All three explicit vectors `ν^{(34)}, ν^{(24)}, ν^{(23)}` belong to
`nullSpace (ex3x1S s₂₁ s₃₁ s₄₁)`; when `s₂₁, s₃₁, s₄₁` are all nonzero, all three belong to
`team (ex3x1S s₂₁ s₃₁ s₄₁)` and `finrank ℝ (nullSpace (ex3x1S s₂₁ s₃₁ s₄₁)) = 2`. -/
theorem ex3x1_nullVectors_mem (s₂₁ s₃₁ s₄₁ : ℝ) :
    (ex3x1Nu34 s₃₁ s₄₁ ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁) ∧
      ex3x1Nu24 s₂₁ s₄₁ ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁) ∧
      ex3x1Nu23 s₂₁ s₃₁ ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁)) ∧
      (s₂₁ ≠ 0 → s₃₁ ≠ 0 → s₄₁ ≠ 0 →
        ex3x1Nu34 s₃₁ s₄₁ ∈ team (ex3x1S s₂₁ s₃₁ s₄₁) ∧
        ex3x1Nu24 s₂₁ s₄₁ ∈ team (ex3x1S s₂₁ s₃₁ s₄₁) ∧
        ex3x1Nu23 s₂₁ s₃₁ ∈ team (ex3x1S s₂₁ s₃₁ s₄₁) ∧
        Module.finrank ℝ (nullSpace (ex3x1S s₂₁ s₃₁ s₄₁)) = 2) := by
  have h34 : ex3x1Nu34 s₃₁ s₄₁ ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁) := by
    rw [ex3x1_mem_nullSpace_iff]; simp [ex3x1Nu34_apply]; ring
  have h24 : ex3x1Nu24 s₂₁ s₄₁ ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁) := by
    rw [ex3x1_mem_nullSpace_iff]; simp [ex3x1Nu24_apply]; ring
  have h23 : ex3x1Nu23 s₂₁ s₃₁ ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁) := by
    rw [ex3x1_mem_nullSpace_iff]; simp [ex3x1Nu23_apply]; ring
  refine ⟨⟨h34, h24, h23⟩, fun hs₂ hs₃ hs₄ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ex3x1_two_support_mem_team hs₂ hs₃ hs₄ h34 (k₀ := 0) (by simp [ex3x1Nu34_apply])
      (forall_fin3 (by simp) (fun _ ↦ by simpa [ex3x1Nu34_apply] using hs₄)
        (fun _ ↦ by simpa [ex3x1Nu34_apply] using hs₃))
  · exact ex3x1_two_support_mem_team hs₂ hs₃ hs₄ h24 (k₀ := 1) (by simp [ex3x1Nu24_apply])
      (forall_fin3 (fun _ ↦ by simpa [ex3x1Nu24_apply] using hs₄) (by simp)
        (fun _ ↦ by simpa [ex3x1Nu24_apply] using hs₂))
  · exact ex3x1_two_support_mem_team hs₂ hs₃ hs₄ h23 (k₀ := 2) (by simp [ex3x1Nu23_apply])
      (forall_fin3 (fun _ ↦ by simpa [ex3x1Nu23_apply] using hs₃)
        (fun _ ↦ by simpa [ex3x1Nu23_apply] using hs₂) (by simp))
  · have hsurj : LinearMap.range (ex3x1S s₂₁ s₃₁ s₄₁)ᵀ.mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨![y 0 / s₂₁, 0, 0], funext fun c ↦ ?_⟩
      fin_cases c
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ex3x1S_apply,
        div_mul_cancel₀ _ hs₂]
    have hrank := LinearMap.finrank_range_add_finrank_ker (ex3x1S s₂₁ s₃₁ s₄₁)ᵀ.mulVecLin
    have hdom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    have hrg : Module.finrank ℝ (LinearMap.range (ex3x1S s₂₁ s₃₁ s₄₁)ᵀ.mulVecLin) = 1 := by
      rw [hsurj, finrank_top]; simp
    rw [nullSpace_def]
    omega

/-- Exact logarithmic Lyapunov formulas for `ν^{(34)}, ν^{(24)}, ν^{(23)}`. -/
theorem ex3x1_logLyapunov_formulas (s₂₁ s₃₁ s₄₁ : ℝ) (X : Fin 3 → ℝ) :
    logLyapunov (ex3x1Nu34 s₃₁ s₄₁) X = s₄₁ * Real.log (X 1) - s₃₁ * Real.log (X 2) ∧
      logLyapunov (ex3x1Nu24 s₂₁ s₄₁) X = -s₄₁ * Real.log (X 0) + s₂₁ * Real.log (X 2) ∧
      logLyapunov (ex3x1Nu23 s₂₁ s₃₁) X = -s₃₁ * Real.log (X 0) + s₂₁ * Real.log (X 1) :=
  ⟨by simp [logLyapunov_apply, Fin.sum_univ_three, ex3x1Nu34_apply]; ring,
   by simp [logLyapunov_apply, Fin.sum_univ_three, ex3x1Nu24_apply],
   by simp [logLyapunov_apply, Fin.sum_univ_three, ex3x1Nu23_apply]⟩

private lemma ex3x1_dominated_predator_diesOut {s₂₁ s₃₁ s₄₁ : ℝ} {C : Fin 3 → ℝ}
    {Z : ℝ → Fin 1 → ℝ} {X : ℝ → Fin 3 → ℝ} {β : ℝ}
    (hX : IsBoundedPosResourceSolution (ex3x1S s₂₁ s₃₁ s₄₁) C Z X β)
    {i j : Fin 3} (hij : j ≠ i)
    (hsi : 0 < (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) i)
    (hsj : 0 < (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) j)
    (hratio : C j / (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) j <
      C i / (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) i) :
    (∃ a b : ℝ, 0 < b ∧ ∀ t ≥ 0, X t j ≤ Real.exp (a - b * t)) ∧
      Tendsto (fun t ↦ X t j) atTop (𝓝 0) := by
  let s : Fin 3 → ℝ := ![s₂₁, s₃₁, s₄₁]
  let ν : Fin 3 → ℝ := fun k ↦ if k = j then s i else if k = i then -s j else 0
  have hν_mem : ν ∈ nullSpace (ex3x1S s₂₁ s₃₁ s₄₁) := by
    rw [mem_nullSpace_iff]
    ext c
    fin_cases c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ex3x1S_apply, Pi.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ ({j, i} : Finset (Fin 3))) fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [ν, hk.1, hk.2]]
    rw [Finset.sum_pair hij]
    simp only [ν, ite_true, hij.symm, ite_false]
    change s j * s i + s i * -s j = 0
    ring
  have hdot : dotProduct ν C < 0 := by
    have hsum : dotProduct ν C = s i * C j - s j * C i := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ ({j, i} : Finset (Fin 3))) fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [ν, hk.1, hk.2]]
      rw [Finset.sum_pair hij]
      simp only [ν, ite_true, hij.symm, ite_false]
      ring
    rw [hsum]
    linarith [(div_lt_div_iff₀ hsj hsi).mp hratio]
  have hposSupp : posSupport ν = {j} := by
    ext k
    rw [mem_posSupport_iff, Finset.mem_singleton]
    by_cases hkj : k = j
    · subst hkj; simpa [ν] using hsi
    · by_cases hki : k = i
      · subst hki; simpa [ν, hkj] using (show ¬ (0 < -s j) by linarith)
      · simp [ν, hkj, hki]
  obtain ⟨hP, hb_pos, hdecay⟩ := lemma_dieOut_lyapunov hX hν_mem hdot
  have hbound : ∀ t ≥ 0, X t j ≤ Real.exp (dieOutA ν (X 0) β - dieOutB ν C * t) :=
    fun t ht ↦ by simpa [hposSupp] using hdecay t ht
  have hnonneg : ∀ t ≥ 0, 0 ≤ X t j := fun t ht ↦
    (mem_posOrthant_iff.mp
      ((isResourceSolutionOn_iff.mp
        (isPosResourceSolution_iff.mp (isBoundedPosResourceSolution_iff.mp hX).1)).2.1 t ht) j).le
  exact ⟨⟨dieOutA ν (X 0) β, dieOutB ν C, hb_pos, hbound⟩,
    tendsto_zero_of_nonneg_le_exp hb_pos hnonneg hbound⟩

/-- Pairwise sign dichotomy for the `3 × 1` predator system: when `s₃₁ > 0` and `s₄₁ > 0`,
`ν^{(34)} · C > 0` (i.e. `C 2 / s₄₁ < C 1 / s₃₁`) forces exponential die-out of `x₄` (`X t 2`),
whereas `ν^{(34)} · C < 0` (i.e. `C 1 / s₃₁ < C 2 / s₄₁`) forces exponential die-out of `x₃`
(`X t 1`). -/
theorem ex3x1_pair_sign_dichotomy {s₂₁ s₃₁ s₄₁ : ℝ} (hs₃ : 0 < s₃₁) (hs₄ : 0 < s₄₁)
    {C : Fin 3 → ℝ} {Z : ℝ → Fin 1 → ℝ} {X : ℝ → Fin 3 → ℝ} {β : ℝ}
    (hX : IsBoundedPosResourceSolution (ex3x1S s₂₁ s₃₁ s₄₁) C Z X β) :
    ((0 < dotProduct (ex3x1Nu34 s₃₁ s₄₁) C ↔ C 2 / s₄₁ < C 1 / s₃₁) ∧
      (dotProduct (ex3x1Nu34 s₃₁ s₄₁) C < 0 ↔ C 1 / s₃₁ < C 2 / s₄₁)) ∧
      (0 < dotProduct (ex3x1Nu34 s₃₁ s₄₁) C →
        (∃ a b : ℝ, 0 < b ∧ ∀ t ≥ 0, X t 2 ≤ Real.exp (a - b * t)) ∧
          Tendsto (fun t ↦ X t 2) atTop (𝓝 0)) ∧
      (dotProduct (ex3x1Nu34 s₃₁ s₄₁) C < 0 →
        (∃ a b : ℝ, 0 < b ∧ ∀ t ≥ 0, X t 1 ≤ Real.exp (a - b * t)) ∧
          Tendsto (fun t ↦ X t 1) atTop (𝓝 0)) := by
  have hdot_eq : dotProduct (ex3x1Nu34 s₃₁ s₄₁) C = s₄₁ * C 1 - s₃₁ * C 2 := by
    simp [dotProduct, Fin.sum_univ_three, ex3x1Nu34_apply]; ring
  have hiff_pos : 0 < dotProduct (ex3x1Nu34 s₃₁ s₄₁) C ↔ C 2 / s₄₁ < C 1 / s₃₁ := by
    rw [hdot_eq, div_lt_div_iff₀ hs₄ hs₃]; constructor <;> intro h <;> linarith
  have hiff_neg : dotProduct (ex3x1Nu34 s₃₁ s₄₁) C < 0 ↔ C 1 / s₃₁ < C 2 / s₄₁ := by
    rw [hdot_eq, div_lt_div_iff₀ hs₃ hs₄]; constructor <;> intro h <;> linarith
  exact ⟨⟨hiff_pos, hiff_neg⟩,
    fun hpos ↦ ex3x1_dominated_predator_diesOut hX (i := 1) (j := 2) (by decide) hs₃ hs₄
      (hiff_pos.mp hpos),
    fun hneg ↦ ex3x1_dominated_predator_diesOut hX (i := 2) (j := 1) (by decide) hs₄ hs₃
      (hiff_neg.mp hneg)⟩

/-- Exact identification of the two dying predators in the `3 × 1` system: when
`s₂₁, s₃₁, s₄₁ > 0` and a unique predator `iStar : Fin 3` strictly maximizes `C i / sᵢ`, both
remaining predators `j ≠ iStar` die out exponentially fast with a common decay rate. -/
theorem ex3x1_two_fixed_predators_dieOut {s₂₁ s₃₁ s₄₁ : ℝ} (hs₂ : 0 < s₂₁) (hs₃ : 0 < s₃₁)
    (hs₄ : 0 < s₄₁) {C : Fin 3 → ℝ} {Z : ℝ → Fin 1 → ℝ} {X : ℝ → Fin 3 → ℝ} {β : ℝ}
    (hX : IsBoundedPosResourceSolution (ex3x1S s₂₁ s₃₁ s₄₁) C Z X β) (iStar : Fin 3)
    (hmax : ∀ j : Fin 3, j ≠ iStar →
      C j / (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) j <
        C iStar / (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) iStar) :
    ∃ aStar bStar : ℝ, 0 < bStar ∧
      ∀ j : Fin 3, j ≠ iStar →
        (∀ t ≥ 0, X t j ≤ Real.exp (aStar - bStar * t)) ∧
          Tendsto (fun t ↦ X t j) atTop (𝓝 0) := by
  classical
  have hs_pos : ∀ k : Fin 3, 0 < (![s₂₁, s₃₁, s₄₁] : Fin 3 → ℝ) k :=
    forall_fin3 hs₂ hs₃ hs₄
  have hindiv : ∀ j : Fin 3, j ≠ iStar →
      (∃ a b : ℝ, 0 < b ∧ ∀ t ≥ 0, X t j ≤ Real.exp (a - b * t)) ∧
        Tendsto (fun t ↦ X t j) atTop (𝓝 0) := fun j hj ↦
    ex3x1_dominated_predator_diesOut hX hj (hs_pos iStar) (hs_pos j) (hmax j hj)
  let others : Finset (Fin 3) := Finset.univ.erase iStar
  have hne : others.Nonempty := by
    fin_cases iStar
    · exact ⟨1, by simp [others]⟩
    · exact ⟨0, by simp [others]⟩
    · exact ⟨0, by simp [others]⟩
  let aOf : Fin 3 → ℝ := fun j ↦ if h : j ≠ iStar then (hindiv j h).1.choose else 0
  let bOf : Fin 3 → ℝ := fun j ↦ if h : j ≠ iStar then (hindiv j h).1.choose_spec.choose else 1
  let aStar : ℝ := others.sup' hne aOf
  let bStar : ℝ := others.inf' hne bOf
  have hbStar_pos : 0 < bStar := (Finset.lt_inf'_iff hne).mpr fun j hj ↦ by
    have hji : j ≠ iStar := (Finset.mem_erase.mp hj).1
    simp only [bOf, dite_eq_left hji]
    exact (hindiv j hji).1.choose_spec.choose_spec.1
  refine ⟨aStar, bStar, hbStar_pos, fun j hj ↦ ⟨fun t ht ↦ ?_, (hindiv j hj).2⟩⟩
  have hj_mem : j ∈ others := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hbd : X t j ≤ Real.exp (aOf j - bOf j * t) := by
    simp only [aOf, bOf, dite_eq_left hj]
    exact (hindiv j hj).1.choose_spec.choose_spec.2 t ht
  exact hbd.trans (Real.exp_le_exp.mpr (by
    linarith [Finset.le_sup' aOf hj_mem,
      mul_le_mul_of_nonneg_right (Finset.inf'_le bOf hj_mem) ht]))

end Ex3x1

/-! ### Part 3: Example 3 (`ex: 2 7D`) -/

section Ex5x2

/-- Plücker `2 × 2` determinant null vector of a `5 × 2` matrix `S` supported on `{i, j, u}`. -/
def pluckerNullVec (S : Matrix (Fin 5) (Fin 2) ℝ) (i j u : Fin 5) : Fin 5 → ℝ :=
  fun k ↦
    if k = i then S j 0 * S u 1 - S j 1 * S u 0
    else if k = j then S i 1 * S u 0 - S i 0 * S u 1
    else if k = u then S i 0 * S j 1 - S i 1 * S j 0
    else 0

/-- Definitional unfolding of `pluckerNullVec`. -/
theorem pluckerNullVec_def (S : Matrix (Fin 5) (Fin 2) ℝ) (i j u : Fin 5) :
    pluckerNullVec S i j u = fun k ↦
      if k = i then S j 0 * S u 1 - S j 1 * S u 0
      else if k = j then S i 1 * S u 0 - S i 0 * S u 1
      else if k = u then S i 0 * S j 1 - S i 1 * S j 0
      else 0 := by rfl

@[simp, grind =]
theorem pluckerNullVec_apply (S : Matrix (Fin 5) (Fin 2) ℝ) (i j u k : Fin 5) :
    pluckerNullVec S i j u k =
      if k = i then S j 0 * S u 1 - S j 1 * S u 0
      else if k = j then S i 1 * S u 0 - S i 0 * S u 1
      else if k = u then S i 0 * S j 1 - S i 1 * S j 0
      else 0 := by rfl

/-- Sample Plücker null vector `ν^{(367)}` supported on 0-indexed coordinates `(0, 3, 4)`. -/
def ex5x2Nu367 (S : Matrix (Fin 5) (Fin 2) ℝ) : Fin 5 → ℝ := pluckerNullVec S 0 3 4

/-- Definitional unfolding of `ex5x2Nu367`. -/
theorem ex5x2Nu367_def (S : Matrix (Fin 5) (Fin 2) ℝ) :
    ex5x2Nu367 S = pluckerNullVec S 0 3 4 := by rfl

@[simp, grind =]
theorem ex5x2Nu367_apply (S : Matrix (Fin 5) (Fin 2) ℝ) (k : Fin 5) :
    ex5x2Nu367 S k = pluckerNullVec S 0 3 4 k := by rfl

/-- Sample Plücker null vector `ν^{(467)}` supported on 0-indexed coordinates `(1, 3, 4)`. -/
def ex5x2Nu467 (S : Matrix (Fin 5) (Fin 2) ℝ) : Fin 5 → ℝ := pluckerNullVec S 1 3 4

/-- Definitional unfolding of `ex5x2Nu467`. -/
theorem ex5x2Nu467_def (S : Matrix (Fin 5) (Fin 2) ℝ) :
    ex5x2Nu467 S = pluckerNullVec S 1 3 4 := by rfl

@[simp, grind =]
theorem ex5x2Nu467_apply (S : Matrix (Fin 5) (Fin 2) ℝ) (k : Fin 5) :
    ex5x2Nu467 S k = pluckerNullVec S 1 3 4 k := by rfl

/-- Sample Plücker null vector `ν^{(567)}` supported on 0-indexed coordinates `(2, 3, 4)`. -/
def ex5x2Nu567 (S : Matrix (Fin 5) (Fin 2) ℝ) : Fin 5 → ℝ := pluckerNullVec S 2 3 4

/-- Definitional unfolding of `ex5x2Nu567`. -/
theorem ex5x2Nu567_def (S : Matrix (Fin 5) (Fin 2) ℝ) :
    ex5x2Nu567 S = pluckerNullVec S 2 3 4 := by rfl

@[simp, grind =]
theorem ex5x2Nu567_apply (S : Matrix (Fin 5) (Fin 2) ℝ) (k : Fin 5) :
    ex5x2Nu567 S k = pluckerNullVec S 2 3 4 k := by rfl

/-- Every `5 × 2` matrix `S` has left null space of dimension at least `3`. -/
theorem ex5x2_finrank_ge_three (S : Matrix (Fin 5) (Fin 2) ℝ) :
    3 ≤ Module.finrank ℝ (nullSpace S) := by
  have hrank := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
  have hdom : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by simp
  have hrange : Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin) ≤ 2 :=
    (Submodule.finrank_le _).trans (by simp)
  rw [nullSpace_def]
  omega

private lemma sum_plucker_mul {S : Matrix (Fin 5) (Fin 2) ℝ} {i j u : Fin 5}
    (hij : i ≠ j) (hiu : i ≠ u) (hju : j ≠ u) (f : Fin 5 → ℝ) :
    ∑ k : Fin 5, pluckerNullVec S i j u k * f k =
      pluckerNullVec S i j u i * f i +
      pluckerNullVec S i j u j * f j +
      pluckerNullVec S i j u u * f u := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j, u} : Finset (Fin 5))) fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [pluckerNullVec_apply, hk.1, hk.2.1, hk.2.2]]
  rw [Finset.sum_insert (by simp [hij, hiu]), Finset.sum_pair hju]
  ring

/-- For pairwise distinct `i, j, u : Fin 5`, `pluckerNullVec S i j u` lies in `nullSpace S`,
with exact logarithmic Lyapunov formula, constant Lie derivative along `resourceVectorField`, and
exponential monomial form `exp (Λ_ν(X)) = (X i)^p_i * (X j)^p_j * (X u)^p_u` on `posOrthant 5`. -/
theorem ex5x2_pluckerNullVec_mem_nullSpace (S : Matrix (Fin 5) (Fin 2) ℝ) {i j u : Fin 5}
    (hij : i ≠ j) (hiu : i ≠ u) (hju : j ≠ u) :
    pluckerNullVec S i j u ∈ nullSpace S ∧
      (∀ X : Fin 5 → ℝ,
        logLyapunov (pluckerNullVec S i j u) X =
          pluckerNullVec S i j u i * Real.log (X i) +
          pluckerNullVec S i j u j * Real.log (X j) +
          pluckerNullVec S i j u u * Real.log (X u)) ∧
      (∀ (C : Fin 5 → ℝ) (Z : Fin 2 → ℝ) (X : Fin 5 → ℝ), X ∈ posOrthant 5 →
        ODE.orbitalDeriv (logLyapunov (pluckerNullVec S i j u)) (resourceVectorField S C Z) X =
          pluckerNullVec S i j u i * C i +
          pluckerNullVec S i j u j * C j +
          pluckerNullVec S i j u u * C u) ∧
      (∀ X : Fin 5 → ℝ, X ∈ posOrthant 5 →
        Real.exp (logLyapunov (pluckerNullVec S i j u) X) =
          (X i) ^ (pluckerNullVec S i j u i) *
          (X j) ^ (pluckerNullVec S i j u j) *
          (X u) ^ (pluckerNullVec S i j u u)) := by
  have hpi : pluckerNullVec S i j u i = S j 0 * S u 1 - S j 1 * S u 0 := by
    simp [pluckerNullVec_apply]
  have hpj : pluckerNullVec S i j u j = S i 1 * S u 0 - S i 0 * S u 1 := by
    simp [pluckerNullVec_apply, hij.symm]
  have hpu : pluckerNullVec S i j u u = S i 0 * S j 1 - S i 1 * S j 0 := by
    simp [pluckerNullVec_apply, hiu.symm, hju.symm]
  have hmem : pluckerNullVec S i j u ∈ nullSpace S := by
    rw [mem_nullSpace_iff_vecMul]
    refine funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [sum_plucker_mul hij hiu hju (fun k ↦ S k 0), hpi, hpj, hpu]; ring
    · simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [sum_plucker_mul hij hiu hju (fun k ↦ S k 1), hpi, hpj, hpu]; ring
  have hlyap : ∀ X : Fin 5 → ℝ,
      logLyapunov (pluckerNullVec S i j u) X =
        pluckerNullVec S i j u i * Real.log (X i) +
        pluckerNullVec S i j u j * Real.log (X j) +
        pluckerNullVec S i j u u * Real.log (X u) := fun X ↦ by
    rw [logLyapunov_apply]
    exact sum_plucker_mul hij hiu hju (fun k ↦ Real.log (X k))
  refine ⟨hmem, hlyap, fun C Z X hX ↦ ?_, fun X hX ↦ ?_⟩
  · rw [lieDeriv_logLyapunov_resource hmem Z hX]
    exact sum_plucker_mul hij hiu hju C
  · rw [hlyap X, Real.exp_add, Real.exp_add,
      Real.rpow_def_of_pos (mem_posOrthant_iff.mp hX i),
      Real.rpow_def_of_pos (mem_posOrthant_iff.mp hX j),
      Real.rpow_def_of_pos (mem_posOrthant_iff.mp hX u)]
    simp [mul_comm]

/-- Explicit coordinate vectors, Lie derivatives, and exponential monomial formula for the sample
Plücker null vectors `ν^{(367)}, ν^{(467)}, ν^{(567)}`. -/
theorem ex5x2_sample_nullVectors_formulas (S : Matrix (Fin 5) (Fin 2) ℝ) (C : Fin 5 → ℝ)
    (Z : Fin 2 → ℝ) {X : Fin 5 → ℝ} (hX : X ∈ posOrthant 5) :
    (ex5x2Nu367 S =
        ![S 3 0 * S 4 1 - S 3 1 * S 4 0, 0, 0,
          S 0 1 * S 4 0 - S 0 0 * S 4 1, S 0 0 * S 3 1 - S 0 1 * S 3 0] ∧
      ex5x2Nu467 S =
        ![0, S 3 0 * S 4 1 - S 3 1 * S 4 0, 0,
          S 1 1 * S 4 0 - S 1 0 * S 4 1, S 1 0 * S 3 1 - S 1 1 * S 3 0] ∧
      ex5x2Nu567 S =
        ![0, 0, S 3 0 * S 4 1 - S 3 1 * S 4 0,
          S 2 1 * S 4 0 - S 2 0 * S 4 1, S 2 0 * S 3 1 - S 2 1 * S 3 0]) ∧
    (ODE.orbitalDeriv (logLyapunov (ex5x2Nu367 S)) (resourceVectorField S C Z) X =
        ex5x2Nu367 S 0 * C 0 + ex5x2Nu367 S 3 * C 3 + ex5x2Nu367 S 4 * C 4 ∧
      ODE.orbitalDeriv (logLyapunov (ex5x2Nu467 S)) (resourceVectorField S C Z) X =
        ex5x2Nu467 S 1 * C 1 + ex5x2Nu467 S 3 * C 3 + ex5x2Nu467 S 4 * C 4 ∧
      ODE.orbitalDeriv (logLyapunov (ex5x2Nu567 S)) (resourceVectorField S C Z) X =
        ex5x2Nu567 S 2 * C 2 + ex5x2Nu567 S 3 * C 3 + ex5x2Nu567 S 4 * C 4) ∧
    Real.exp (logLyapunov (ex5x2Nu367 S) X) =
      (X 0) ^ (ex5x2Nu367 S 0) * (X 3) ^ (ex5x2Nu367 S 3) * (X 4) ^ (ex5x2Nu367 S 4) := by
  have h367 := ex5x2_pluckerNullVec_mem_nullSpace S (i := 0) (j := 3) (u := 4)
    (by decide) (by decide) (by decide)
  have h467 := ex5x2_pluckerNullVec_mem_nullSpace S (i := 1) (j := 3) (u := 4)
    (by decide) (by decide) (by decide)
  have h567 := ex5x2_pluckerNullVec_mem_nullSpace S (i := 2) (j := 3) (u := 4)
    (by decide) (by decide) (by decide)
  refine ⟨⟨?_, ?_, ?_⟩,
    ⟨by simpa [ex5x2Nu367_def] using h367.2.2.1 C Z X hX,
     by simpa [ex5x2Nu467_def] using h467.2.2.1 C Z X hX,
     by simpa [ex5x2Nu567_def] using h567.2.2.1 C Z X hX⟩,
    by simpa [ex5x2Nu367_def] using h367.2.2.2 X hX⟩
  · ext k; fin_cases k <;> simp [ex5x2Nu367_apply, pluckerNullVec_apply]
  · ext k; fin_cases k <;> simp [ex5x2Nu467_apply, pluckerNullVec_apply]
  · ext k; fin_cases k <;> simp [ex5x2Nu567_apply, pluckerNullVec_apply]

/-- Concrete generic `5 × 2` Vandermonde/moment matrix with rows `(1, k + 1)` (`k = 0, …, 4`),
every `2 × 2` minor of which is nonzero. -/
def ex5x2GenericS : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match j with | 0 => 1 | 1 => (i : ℝ) + 1

/-- Definitional unfolding of `ex5x2GenericS`. -/
theorem ex5x2GenericS_def :
    ex5x2GenericS = Matrix.of fun i j ↦ match j with | 0 => (1 : ℝ) | 1 => (i : ℝ) + 1 := by rfl

@[simp, grind =]
theorem ex5x2GenericS_apply (i : Fin 5) (j : Fin 2) :
    ex5x2GenericS i j = match j with | 0 => (1 : ℝ) | 1 => (i : ℝ) + 1 := by rfl

private lemma ex5x2GenericS_not_subset_pair {ν : Fin 5 → ℝ}
    (hν : ν ∈ nullSpace ex5x2GenericS) (hν_ne : ν ≠ 0) {a b : Fin 5}
    (hsub : Function.support ν ⊆ ({a, b} : Set (Fin 5))) : False := by
  rw [mem_nullSpace_iff] at hν
  have h0 : ∑ k : Fin 5, ν k = 0 := by
    simpa [Matrix.mulVec, dotProduct, ex5x2GenericS_apply] using congrFun hν 0
  have h1 : ∑ k : Fin 5, ((k : ℝ) + 1) * ν k = 0 := by
    simpa [Matrix.mulVec, dotProduct, ex5x2GenericS_apply] using congrFun hν 1
  have hout : ∀ k : Fin 5, k ∉ ({a, b} : Finset (Fin 5)) → ν k = 0 := fun k hk ↦ by
    by_contra hne
    exact hk (by simpa [Finset.mem_insert, Finset.mem_singleton] using hsub hne)
  by_cases hab : a = b
  · subst hab
    have ha0 : ν a = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a} : Finset (Fin 5)))
        (fun k _ hk ↦ hout k (by simpa using hk)), Finset.sum_singleton] at h0
      exact h0
    exact hν_ne (funext fun k ↦ if hka : k = a then hka ▸ ha0 else hout k (by simp [hka]))
  · have h0' : ν a + ν b = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 5)))
        (fun k _ hk ↦ hout k hk), Finset.sum_pair hab] at h0
      exact h0
    have h1' : ((a : ℝ) + 1) * ν a + ((b : ℝ) + 1) * ν b = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 5)))
        (fun k _ hk ↦ by rw [hout k hk, mul_zero]), Finset.sum_pair hab] at h1
      exact h1
    have hdiff : ((a : ℝ) - (b : ℝ)) * ν a = 0 := by
      have hid : ((a : ℝ) - (b : ℝ)) * ν a =
          (((a : ℝ) + 1) * ν a + ((b : ℝ) + 1) * ν b) - ((b : ℝ) + 1) * (ν a + ν b) := by ring
      rw [hid, h1', h0', mul_zero, sub_zero]
    have hab_r : (a : ℝ) - (b : ℝ) ≠ 0 := fun heq ↦
      hab (Fin.ext (Nat.cast_injective (sub_eq_zero.mp heq)))
    have ha0 : ν a = 0 := (mul_eq_zero.mp hdiff).resolve_left hab_r
    have hb0 : ν b = 0 := by linarith
    exact hν_ne (funext fun k ↦ by
      by_cases hka : k = a
      · exact hka ▸ ha0
      · by_cases hkb : k = b
        · exact hkb ▸ hb0
        · exact hout k (by simp [hka, hkb]))

private lemma ex5x2GenericS_card_ge_three {ν : Fin 5 → ℝ}
    (hν : ν ∈ nullSpace ex5x2GenericS) (hν_ne : ν ≠ 0) {s : Finset (Fin 5)}
    (hs : Function.support ν = (s : Set (Fin 5))) : 3 ≤ s.card := by
  by_contra hlt
  have hle : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hle with h0 | h1 | h2
  · have hse : s = ∅ := Finset.card_eq_zero.mp h0
    exact hν_ne (Function.support_eq_empty_iff.mp (by rw [hs, hse, Finset.coe_empty]))
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact ex5x2GenericS_not_subset_pair hν hν_ne (a := a) (b := a) (by simp [hs])
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
    exact ex5x2GenericS_not_subset_pair hν hν_ne (a := a) (b := b) (by simp [hs])

/-- Concrete generic witness for `5 × 2` predator-prey systems: `ex5x2GenericS` has a
3-dimensional left null space and its minimal-support team realizes all `Nat.choose 5 3 = 10`
three-element supports. -/
theorem ex5x2_generic_ten_team_supports_witness :
    Module.finrank ℝ (nullSpace ex5x2GenericS) = 3 ∧
      (Function.support '' team ex5x2GenericS).ncard = 10 := by
  classical
  have hsurj : LinearMap.range ex5x2GenericSᵀ.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨![2 * y 0 - y 1, y 1 - y 0, 0, 0, 0], funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, ex5x2GenericS_apply]; ring
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, ex5x2GenericS_apply]; ring
  have hfin : Module.finrank ℝ (nullSpace ex5x2GenericS) = 3 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker ex5x2GenericSᵀ.mulVecLin
    have hdom : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by simp
    have hrg : Module.finrank ℝ (LinearMap.range ex5x2GenericSᵀ.mulVecLin) = 2 := by
      rw [hsurj, finrank_top]; simp
    rw [nullSpace_def]
    omega
  have hex_of_card3 : ∀ s : Finset (Fin 5), s.card = 3 →
      ∃ ν ∈ team ex5x2GenericS, Function.support ν = (s : Set (Fin 5)) := by
    intro s hs
    obtain ⟨i, j, u, hij, hiu, hju, rfl⟩ := Finset.card_eq_three.mp hs
    let ν := pluckerNullVec ex5x2GenericS i j u
    have hmem := (ex5x2_pluckerNullVec_mem_nullSpace ex5x2GenericS hij hiu hju).1
    have hne_r : ∀ {a b : Fin 5}, a ≠ b → (b : ℝ) - (a : ℝ) ≠ 0 := fun {a b} hab heq ↦
      hab (Fin.ext (Nat.cast_injective (sub_eq_zero.mp heq))).symm
    have hpi : ν i ≠ 0 := by
      rw [show ν i = (u : ℝ) - (j : ℝ) by
        simp only [ν, pluckerNullVec_apply, ite_true, ex5x2GenericS_apply]; ring]
      exact hne_r hju
    have hpj : ν j ≠ 0 := by
      rw [show ν j = (i : ℝ) - (u : ℝ) by
        simp only [ν, pluckerNullVec_apply, hij.symm, ite_false, ite_true,
          ex5x2GenericS_apply]; ring]
      exact hne_r hiu.symm
    have hpu : ν u ≠ 0 := by
      rw [show ν u = (j : ℝ) - (i : ℝ) by
        simp only [ν, pluckerNullVec_apply, hiu.symm, hju.symm, ite_false, ite_true,
          ex5x2GenericS_apply]; ring]
      exact hne_r hij
    have hsupp : Function.support ν = (({i, j, u} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext k
      simp only [Function.mem_support, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hki : k = i
      · subst hki; simp [hpi]
      · by_cases hkj : k = j
        · subst hkj; simp [hpj]
        · by_cases hku : k = u
          · subst hku; simp [hpu]
          · simp [ν, pluckerNullVec_apply, hki, hkj, hku]
    have hteam : ν ∈ team ex5x2GenericS := by
      rw [mem_team_iff_minimal_support]
      refine ⟨hmem, fun h0 ↦ hpi (congrFun h0 i), fun η hη hη_ne hsub ↦ ?_⟩
      have hcard_η : 3 ≤ (Function.support η).toFinset.card :=
        ex5x2GenericS_card_ge_three hη hη_ne (Set.coe_toFinset _).symm
      have hsub_fin : (Function.support η).toFinset ⊆ ({i, j, u} : Finset (Fin 5)) := fun k hk ↦
        Finset.mem_coe.mp (hsupp ▸ hsub (Set.mem_toFinset.mp hk))
      have hcard_s : ({i, j, u} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hiu]), Finset.card_pair hju]
      have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin (by omega)
      rw [hsupp, ← heq_fin, Set.coe_toFinset]
    exact ⟨ν, hteam, hsupp⟩
  have himg : Function.support '' team ex5x2GenericS =
      (fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) ''
        (((Finset.univ : Finset (Fin 5)).powersetCard 3 : Finset (Finset (Fin 5))) :
          Set (Finset (Fin 5))) := by
    ext S
    constructor
    · rintro ⟨ν, hν, rfl⟩
      have hν_min := mem_team_iff_minimal_support.mp hν
      have hcard_ge : 3 ≤ (Function.support ν).toFinset.card :=
        ex5x2GenericS_card_ge_three hν_min.1 hν_min.2.1 (Set.coe_toFinset _).symm
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard_ge
      obtain ⟨η, hη_team, hη_supp⟩ := hex_of_card3 s hs_card
      have hη_min := mem_team_iff_minimal_support.mp hη_team
      have hsub_set : Function.support η ⊆ Function.support ν := fun k hk ↦
        Set.mem_toFinset.mp (hs_sub (Finset.mem_coe.mp (hη_supp ▸ hk)))
      have heq_set := hν_min.2.2 η hη_min.1 hη_min.2.1 hsub_set
      exact ⟨s, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩),
        by dsimp only; rw [← hη_supp, heq_set]⟩
    · rintro ⟨s, hs, rfl⟩
      exact hex_of_card3 s (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)).2
  have hncard : (Function.support '' team ex5x2GenericS).ncard = 10 := by
    rw [himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  exact ⟨hfin, hncard⟩

end Ex5x2

end Papers.arxiv_2203_01432
