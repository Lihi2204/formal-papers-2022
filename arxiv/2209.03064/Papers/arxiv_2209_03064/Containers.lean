module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Oliver Roche-Newton,
   "Counting arcs in $\mathbb F_q^2$", arXiv:2209.03064, https://arxiv.org/abs/2209.03064.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03064.Supersaturation
public import PaperLib.Combinatorics.HypergraphRegularity.ThreeUniformContainers

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Container Lemmas for Planar Arcs

This module formalizes Theorem 2.1, Section 3.2 (Lemma 3.1,
), and Section 3.3 (Lemma 3.2, ) of
*Counting arcs in $\mathbb F_q^2$* (`arXiv:2209.03064`):

1. **Three-uniform hypergraph container theorem (`three_uniform_container_theorem`,
   )**:
   Recall of the Saxton–Thomason `3`-uniform hypergraph container theorem
   (`TauCeti.UniformHypergraph.exists_three_uniform_container_family_rpow_two`).
2. **First container family (`exists_first_arc_containers`, )**:
   For every `δ > 0` and all sufficiently large finite fields `F` of order `q`, there exists a
   family `𝒞¹` of at most `2 ^ (q ^ (2 / 3 + δ))` subsets of `F × F` covering every arc in
   `F × F`, such that every container `C ∈ 𝒞¹` determines at most `q ^ 3` collinear triples.
3. **Second container family (`exists_second_arc_containers`, )**:
   There exists an absolute constant `c > 0` such that for every `δ > 0`, all sufficiently large
   finite fields `F` of order `q`, and every `γ ∈ [c * q ^ (-1 / 2 + 3 * δ / 2), 1]`, there
   exists a family `𝒞²` of at most `2 ^ (γ ^ (-2 / 3) * q ^ (2 / 3 + 2 * δ))` subsets of `F × F`
   covering every arc in `F × F`, such that every `C ∈ 𝒞²` satisfies `#C ≤ (1 + γ) * q`.

## Main declarations

- `Papers.arxiv_2209_03064.three_uniform_container_theorem`
- `Papers.arxiv_2209_03064.exists_first_arc_containers`
- `Papers.arxiv_2209_03064.exists_second_arc_containers`
-/

public section

open Finset

namespace Papers.arxiv_2209_03064

section Asymptotics

private lemma exists_nat_const_mul_log_sq_le_rpow {C α : ℝ} (hα : 0 < α) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      C * (Real.log (q : ℝ)) ^ (2 : ℕ) ≤ (q : ℝ) ^ α := by
  let β : ℝ := α / 4
  have hβ : 0 < β := by positivity
  let M : ℝ := max 1 (C / β ^ (2 : ℕ))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨⌈M ^ (1 / (2 * β))⌉₊ + 2, by omega, fun q hq ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hlog_rpow : β * Real.log (q : ℝ) ≤ (q : ℝ) ^ β := by
    have hr_pos : 0 < (q : ℝ) ^ β := Real.rpow_pos_of_pos hq_pos β
    have h1 := Real.log_le_sub_one_of_pos hr_pos
    rw [Real.log_rpow hq_pos] at h1
    linarith
  have hsq : β ^ (2 : ℕ) * (Real.log (q : ℝ)) ^ (2 : ℕ) ≤ (q : ℝ) ^ (2 * β) := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hβ.le hlog_nn) hlog_rpow 2
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ β) 2, ← Real.rpow_mul hq_pos.le,
      show β * ((2 : ℕ) : ℝ) = 2 * β by ring] at hpow
    exact hpow
  have hceil : M ^ (1 / (2 * β)) ≤ (q : ℝ) := by
    have hc : (⌈M ^ (1 / (2 * β))⌉₊ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : ⌈M ^ (1 / (2 * β))⌉₊ ≤ q)
    exact (Nat.le_ceil _).trans hc
  have hM_le : M ≤ (q : ℝ) ^ (2 * β) := by
    have hr := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ 2 * β)
    rw [← Real.rpow_mul (by positivity),
      show 1 / (2 * β) * (2 * β) = 1 by field_simp [hβ.ne'], Real.rpow_one] at hr
    exact hr
  have hC_le : C ≤ (q : ℝ) ^ (2 * β) * β ^ (2 : ℕ) := by
    have hCM : C / β ^ (2 : ℕ) ≤ M := le_max_right _ _
    have h1 : C ≤ M * β ^ (2 : ℕ) := (div_le_iff₀ (by positivity)).mp hCM
    exact h1.trans (mul_le_mul_of_nonneg_right hM_le (by positivity))
  calc C * (Real.log (q : ℝ)) ^ (2 : ℕ)
      ≤ ((q : ℝ) ^ (2 * β) * β ^ (2 : ℕ)) * (Real.log (q : ℝ)) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
    _ = (q : ℝ) ^ (2 * β) * (β ^ (2 : ℕ) * (Real.log (q : ℝ)) ^ (2 : ℕ)) := by ring
    _ ≤ (q : ℝ) ^ (2 * β) * (q : ℝ) ^ (2 * β) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hq_pos.le _)
    _ = (q : ℝ) ^ α := by
        rw [← Real.rpow_add hq_pos, show 2 * β + 2 * β = α by dsimp [β]; ring]

private lemma exists_nat_const_le_rpow {C α : ℝ} (hα : 0 < α) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → C ≤ (q : ℝ) ^ α := by
  let M : ℝ := max 1 C
  refine ⟨⌈M ^ (1 / α)⌉₊ + 2, by omega, fun q hq ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hceil : M ^ (1 / α) ≤ (q : ℝ) := by
    have hc : (⌈M ^ (1 / α)⌉₊ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : ⌈M ^ (1 / α)⌉₊ ≤ q)
    exact (Nat.le_ceil _).trans hc
  have hr := Real.rpow_le_rpow (by positivity) hceil hα.le
  rw [← Real.rpow_mul (by positivity),
    show 1 / α * α = 1 by field_simp [hα.ne'], Real.rpow_one] at hr
  exact (le_max_right 1 C).trans hr

end Asymptotics

section IterativeTree

private noncomputable def iterArcContainers {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (thresh : ℝ) (init : Finset (Finset (F × F)))
    (step : ∀ A : Finset (F × F), thresh < (collinearTripleCount A : ℝ) → Finset (Finset (F × F))) :
    ℕ → Finset (Finset (F × F))
  | 0 => init
  | m + 1 =>
    (iterArcContainers thresh init step m).biUnion fun A ↦
      if hA : thresh < (collinearTripleCount A : ℝ) then step A hA else {A}

private lemma iterArcContainers_covers {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (thresh : ℝ) (init : Finset (Finset (F × F)))
    (step : ∀ A : Finset (F × F), thresh < (collinearTripleCount A : ℝ) → Finset (Finset (F × F)))
    (hinit : ∀ P : Finset (F × F), IsArc P → ∃ A ∈ init, P ⊆ A)
    (hstep : ∀ A hA (P : Finset (F × F)), IsArc P → P ⊆ A → ∃ C ∈ step A hA, P ⊆ C) :
    ∀ (m : ℕ) (P : Finset (F × F)), IsArc P → ∃ C ∈ iterArcContainers thresh init step m, P ⊆ C
  | 0, P, hP => hinit P hP
  | m + 1, P, hP => by
    obtain ⟨A, hA_mem, hPA⟩ := iterArcContainers_covers thresh init step hinit hstep m P hP
    dsimp only [iterArcContainers]
    by_cases hA : thresh < (collinearTripleCount A : ℝ)
    · obtain ⟨C, hC_mem, hPC⟩ := hstep A hA P hP hPA
      refine ⟨C, mem_biUnion.mpr ⟨A, hA_mem, ?_⟩, hPC⟩
      split_ifs
      exact hC_mem
    · refine ⟨A, mem_biUnion.mpr ⟨A, hA_mem, ?_⟩, hPA⟩
      split_ifs
      exact mem_singleton_self A

private lemma iterArcContainers_tripleCount_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {thresh T₀ r : ℝ} (hr : 0 < r) (init : Finset (Finset (F × F)))
    (step : ∀ A : Finset (F × F), thresh < (collinearTripleCount A : ℝ) → Finset (Finset (F × F)))
    (hinit : ∀ A ∈ init, (collinearTripleCount A : ℝ) ≤ T₀)
    (hstep : ∀ A hA C, C ∈ step A hA →
      (collinearTripleCount C : ℝ) ≤ (collinearTripleCount A : ℝ) / r) :
    ∀ (m : ℕ) (C : Finset (F × F)), C ∈ iterArcContainers thresh init step m →
      (collinearTripleCount C : ℝ) ≤ max thresh (T₀ / r ^ m)
  | 0, C, hC => by
    dsimp only [iterArcContainers] at hC
    rw [pow_zero, div_one]
    exact le_max_of_le_right (hinit C hC)
  | m + 1, C, hC => by
    dsimp only [iterArcContainers] at hC
    rcases mem_biUnion.mp hC with ⟨A, hA_mem, hCA⟩
    have hIH := iterArcContainers_tripleCount_le hr init step hinit hstep m A hA_mem
    by_cases hA : thresh < (collinearTripleCount A : ℝ)
    · split_ifs at hCA
      have hdrop := hstep A hA C hCA
      rcases le_max_iff.mp hIH with h1 | h2
      · exact False.elim (not_lt.mpr h1 hA)
      · apply le_max_of_le_right
        calc (collinearTripleCount C : ℝ)
            ≤ (collinearTripleCount A : ℝ) / r := hdrop
          _ ≤ (T₀ / r ^ m) / r := div_le_div_of_nonneg_right h2 hr.le
          _ = T₀ / r ^ (m + 1) := by rw [div_div, pow_succ]
    · split_ifs at hCA
      rw [mem_singleton] at hCA
      subst hCA
      exact le_max_of_le_left (not_lt.mp hA)

private lemma iterArcContainers_mono_tripleCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (thresh T₀ : ℝ) (init : Finset (Finset (F × F)))
    (step : ∀ A : Finset (F × F), thresh < (collinearTripleCount A : ℝ) → Finset (Finset (F × F)))
    (hinit : ∀ A ∈ init, (collinearTripleCount A : ℝ) ≤ T₀)
    (hstep_sub : ∀ A hA C, C ∈ step A hA → C ⊆ A) :
    ∀ (m : ℕ) (C : Finset (F × F)), C ∈ iterArcContainers thresh init step m →
      (collinearTripleCount C : ℝ) ≤ T₀
  | 0, C, hC => hinit C hC
  | m + 1, C, hC => by
    dsimp only [iterArcContainers] at hC
    rcases mem_biUnion.mp hC with ⟨A, hA_mem, hCA⟩
    have hIH := iterArcContainers_mono_tripleCount thresh T₀ init step hinit hstep_sub m A hA_mem
    by_cases hA : thresh < (collinearTripleCount A : ℝ)
    · split_ifs at hCA
      have hmono : (collinearTripleCount C : ℝ) ≤ (collinearTripleCount A : ℝ) :=
        Nat.cast_le.mpr (collinearTripleCount_mono (hstep_sub A hA C hCA))
      exact hmono.trans hIH
    · split_ifs at hCA
      rw [mem_singleton] at hCA
      subst hCA
      exact hIH

private lemma iterArcContainers_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (thresh : ℝ) (init : Finset (Finset (F × F)))
    (step : ∀ A : Finset (F × F), thresh < (collinearTripleCount A : ℝ) → Finset (Finset (F × F)))
    {B : ℝ} (hB : 1 ≤ B) (hstep : ∀ A hA, (#(step A hA) : ℝ) ≤ B) :
    ∀ m : ℕ, (#(iterArcContainers thresh init step m) : ℝ) ≤ (#init : ℝ) * B ^ m
  | 0 => by simp [iterArcContainers]
  | m + 1 => by
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have hIH := iterArcContainers_card_le thresh init step hB hstep m
    dsimp only [iterArcContainers]
    have hbi :
        (#((iterArcContainers thresh init step m).biUnion fun A ↦
            if hA : thresh < (collinearTripleCount A : ℝ) then step A hA else {A}) : ℝ) ≤
          ∑ A ∈ iterArcContainers thresh init step m,
            (#(if hA : thresh < (collinearTripleCount A : ℝ) then step A hA else {A}) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hsum :
        ∑ A ∈ iterArcContainers thresh init step m,
          (#(if hA : thresh < (collinearTripleCount A : ℝ) then step A hA else {A}) : ℝ) ≤
        ∑ _A ∈ iterArcContainers thresh init step m, B := by
      refine sum_le_sum fun A _ ↦ ?_
      by_cases hA : thresh < (collinearTripleCount A : ℝ)
      · split_ifs
        exact hstep A hA
      · split_ifs
        rw [card_singleton, Nat.cast_one]
        exact hB
    calc (#((iterArcContainers thresh init step m).biUnion _) : ℝ)
        ≤ ∑ _A ∈ iterArcContainers thresh init step m, B := hbi.trans hsum
      _ = (#(iterArcContainers thresh init step m) : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((#init : ℝ) * B ^ m) * B := mul_le_mul_of_nonneg_right hIH hB0
      _ = (#init : ℝ) * B ^ (m + 1) := by rw [pow_succ, mul_assoc]

end IterativeTree

section ContainerLemmas

private lemma exists_induced_container_step.{u} {c₀ : ℝ}
    (hcont : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (H : TauCeti.UniformHypergraph 3 V) {ε τ : ℝ},
      0 < ε → ε < 1 / 2 → 0 < τ → τ < 1 / 3600 →
      (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) +
        1 / (2 * H.avgDegree * τ ^ 2) ≤ ε / 288 →
      ∃ 𝒞 : Finset (Finset V),
        (∀ A : Finset V, H.IsStrongIndep A → ∃ C ∈ 𝒞, A ⊆ C) ∧
        (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
        (#𝒞 : ℝ) ≤
          (2 : ℝ) ^ (c₀ * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)))
    {F : Type u} [Field F] [DecidableEq F]
    (A : Finset (F × F)) {ε τ : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (hτ0 : 0 < τ) (hτ3600 : τ < 1 / 3600)
    (hcond :
      ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) /
          ((inducedCollinearHypergraph A).avgDegree * τ) +
        1 / (2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2) ≤ ε / 288) :
    ∃ 𝒞_A : Finset (Finset (F × F)),
      (∀ C ∈ 𝒞_A, C ⊆ A) ∧
      (∀ P : Finset (F × F), IsArc P → P ⊆ A → ∃ C ∈ 𝒞_A, P ⊆ C) ∧
      (∀ C ∈ 𝒞_A, (collinearTripleCount C : ℝ) ≤ ε * (collinearTripleCount A : ℝ)) ∧
      (#𝒞_A : ℝ) ≤
        (2 : ℝ) ^ (c₀ * (#A : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)) := by
  obtain ⟨𝒞', hcov', hdrop', hcard'⟩ :=
    hcont (inducedCollinearHypergraph A) hε0 hεhalf hτ0 hτ3600 hcond
  refine ⟨𝒞'.image (fun C' ↦ C'.map (subtypeEmb A)), ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases mem_image.mp hC with ⟨C', _, rfl⟩
    intro x hx
    rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  · intro P hP hPA
    obtain ⟨C', hC'𝒞, hPC'⟩ := hcov' (P.subtype (· ∈ A)) (isStrongIndep_subtype_of_isArc hP hPA)
    refine ⟨C'.map (subtypeEmb A), mem_image_of_mem _ hC'𝒞, ?_⟩
    have hsub : (P.subtype (· ∈ A)).map (subtypeEmb A) ⊆ C'.map (subtypeEmb A) :=
      map_subset_map.mpr hPC'
    have heq : (P.subtype (· ∈ A)).map (subtypeEmb A) = P := by
      ext x
      constructor
      · intro hx
        rcases mem_map.mp hx with ⟨⟨y, _⟩, hyP, rfl⟩
        exact mem_subtype.mp hyP
      · intro hx
        exact mem_map.mpr ⟨⟨x, hPA hx⟩, mem_subtype.mpr hx, rfl⟩
    rwa [heq] at hsub
  · intro C hC
    rcases mem_image.mp hC with ⟨C', hC'𝒞, rfl⟩
    have hd := hdrop' C' hC'𝒞
    rw [card_edges_induce_inducedCollinearHypergraph, card_edges_inducedCollinearHypergraph] at hd
    exact hd
  · have himg : (#(𝒞'.image (fun C' ↦ C'.map (subtypeEmb A))) : ℝ) ≤ (#𝒞' : ℝ) :=
      Nat.cast_le.mpr card_image_le
    rw [Fintype.card_coe] at hcard'
    exact himg.trans hcard'

/-- **Three-uniform hypergraph container theorem** (Theorem 2.1, ):
direct instantiation of the Saxton–Thomason `3`-uniform hypergraph container theorem
(`TauCeti.UniformHypergraph.exists_three_uniform_container_family_rpow_two`). -/
theorem three_uniform_container_theorem.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : TauCeti.UniformHypergraph 3 V) {ε τ : ℝ},
        0 < ε → ε < 1 / 2 → 0 < τ → τ < 1 / 3600 →
        (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) +
          1 / (2 * H.avgDegree * τ ^ 2) ≤ ε / 288 →
        ∃ 𝒞 : Finset (Finset V),
          (∀ A : Finset V, H.IsStrongIndep A → ∃ C ∈ 𝒞, A ⊆ C) ∧
          (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          (#𝒞 : ℝ) ≤
            (2 : ℝ) ^ (c * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)) := by
  obtain ⟨c, hc, hcont⟩ :=
    PaperLib.UniformHypergraph.exists_three_uniform_container_family_rpow_two.{u}
  refine ⟨c, hc, ?_⟩
  intro V _ _ H ε τ hε0 hεhalf hτ0 hτ3600 hcond
  exact hcont H hε0 hεhalf hτ0 (by linarith) (by linarith)

/-- **First container lemma for planar arcs**: for every `δ > 0` and all
sufficiently large finite fields `F` of order `q`, there exists a family `𝒞¹` of subsets of
`F × F` with `#𝒞¹ ≤ 2 ^ (q ^ (2 / 3 + δ))`, `T(C) ≤ q ^ 3` for all `C ∈ 𝒞¹`, and every arc
`P ⊆ F × F` contained in some `C ∈ 𝒞¹`. -/
theorem exists_first_arc_containers.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      q₀ ≤ Fintype.card F →
      ∃ 𝒞 : Finset (Finset (F × F)),
        (#𝒞 : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) ∧
        (∀ C ∈ 𝒞, (collinearTripleCount C : ℝ) ≤ (Fintype.card F : ℝ) ^ (3 : ℕ)) ∧
        (∀ P : Finset (F × F), IsArc P → ∃ C ∈ 𝒞, P ⊆ C) := by
  obtain ⟨c₀, hc₀, hcont⟩ := three_uniform_container_theorem.{u}
  let δ' : ℝ := min δ (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_quarter : δ' ≤ 1 / 4 := min_le_right _ _
  let δ₁ : ℝ := δ' / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_eighth : δ₁ ≤ 1 / 8 := by dsimp [δ₁]; linarith
  let m : ℕ := ⌈2 / δ₁⌉₊
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : 2 / δ₁ ≤ (m : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle
    have : 0 < 2 / δ₁ := by positivity
    linarith)
  obtain ⟨q₁, hq₁_ge2, hq₁⟩ := exists_nat_const_le_rpow (C := 3) hδ₁_pos
  obtain ⟨q₂, hq₂_ge2, hq₂⟩ :=
    exists_nat_const_le_rpow (C := 3600 * 1000 + 1) (α := 13 / 24) (by positivity)
  obtain ⟨q₃, hq₃_ge2, hq₃⟩ :=
    exists_nat_const_le_rpow (C := 3600 * 100 + 1) (α := 37 / 48) (by positivity)
  obtain ⟨q₄, hq₄_ge2, hq₄⟩ :=
    exists_nat_const_mul_log_sq_le_rpow (C := (m : ℝ) * (8000 * c₀ * δ₁)) (α := δ₁) hδ₁_pos
  refine ⟨max (max (max q₁ q₂) (max q₃ q₄)) 8, fun F _ _ _ hq ↦ ?_⟩
  have hq8 : 8 ≤ Fintype.card F := le_trans (le_max_right _ _) hq
  have hq_ge8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq8
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hq_pow_δ₁ : 3 ≤ (Fintype.card F : ℝ) ^ δ₁ :=
    hq₁ (Fintype.card F)
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hq)))
  have hex_step :
      ∀ A : Finset (F × F),
        (Fintype.card F : ℝ) ^ (3 : ℕ) < (collinearTripleCount A : ℝ) →
        ∃ 𝒞_A : Finset (Finset (F × F)),
          (∀ C ∈ 𝒞_A, C ⊆ A) ∧
          (∀ P : Finset (F × F), IsArc P → P ⊆ A → ∃ C ∈ 𝒞_A, P ⊆ C) ∧
          (∀ C ∈ 𝒞_A,
            (collinearTripleCount C : ℝ) ≤
              (collinearTripleCount A : ℝ) / (Fintype.card F : ℝ) ^ δ₁) ∧
          (#𝒞_A : ℝ) ≤
            (2 : ℝ) ^ (8000 * c₀ * δ₁ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) *
              (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) := by
    intro A hA
    have hT_pos : (0 : ℝ) < (collinearTripleCount A : ℝ) := lt_trans (by positivity) hA
    have hT_le_univ : (collinearTripleCount A : ℝ) ≤ (Fintype.card F : ℝ) ^ (5 : ℕ) := by
      have h1 : collinearTripleCount A ≤ collinearTripleCount Finset.univ :=
        collinearTripleCount_mono (subset_univ A)
      have h2 : collinearTripleCount (Finset.univ : Finset (F × F)) < Fintype.card F ^ 5 :=
        collinearTripleCount_univ_lt_pow_five (by omega)
      exact_mod_cast (h1.trans h2.le)
    let s : ℝ := 5 - Real.log (collinearTripleCount A : ℝ) / Real.log (Fintype.card F : ℝ)
    have hlogT_gt : 3 * Real.log (Fintype.card F : ℝ) < Real.log (collinearTripleCount A : ℝ) := by
      have hl := Real.log_lt_log (by positivity) hA
      rwa [Real.log_pow] at hl
    have hlogT_le : Real.log (collinearTripleCount A : ℝ) ≤ 5 * Real.log (Fintype.card F : ℝ) := by
      have hl := Real.log_le_log hT_pos hT_le_univ
      rwa [Real.log_pow] at hl
    have hs_nonneg : 0 ≤ s := by
      dsimp only [s]
      have hdiv : Real.log (collinearTripleCount A : ℝ) / Real.log (Fintype.card F : ℝ) ≤ 5 :=
        (div_le_iff₀ hlogq_pos).mpr (by linarith)
      linarith
    have hs_lt2 : s < 2 := by
      dsimp only [s]
      have hdiv : 3 < Real.log (collinearTripleCount A : ℝ) / Real.log (Fintype.card F : ℝ) :=
        (lt_div_iff₀ hlogq_pos).mpr (by linarith)
      linarith
    have hT_eq : (collinearTripleCount A : ℝ) = (Fintype.card F : ℝ) ^ (5 - s) := by
      have h5s : 5 - s = Real.log (collinearTripleCount A : ℝ) / Real.log (Fintype.card F : ℝ) := by
        dsimp only [s]; ring
      rw [h5s, Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq_pos.ne', Real.exp_log hT_pos]
    let ε : ℝ := (Fintype.card F : ℝ) ^ (-δ₁)
    let τ₁ : ℝ := 1000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2)
    let τ₂ : ℝ := 100 * (Fintype.card F : ℝ) ^ (s / 3 + δ₁ / 2 - 3 / 2)
    let τ : ℝ := max τ₁ τ₂
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hq_pos _
    have hε_inv : 1 / ε = (Fintype.card F : ℝ) ^ δ₁ := by
      dsimp only [ε]
      rw [one_div, ← Real.rpow_neg hq_pos.le, neg_neg]
    have hε_half : ε < 1 / 2 := by
      have h1 : 2 < 1 / ε := by linarith [hε_inv, hq_pow_δ₁]
      calc ε = 1 / (1 / ε) := (one_div_one_div ε).symm
        _ < 1 / 2 := one_div_lt_one_div_of_lt (by positivity) h1
    have hτ₁_pos : 0 < τ₁ := by positivity
    have hτ₂_pos : 0 < τ₂ := by positivity
    have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₁_pos (le_max_left _ _)
    have hτ₁_lt : τ₁ < 1 / 3600 := by
      have hexp : 2 * s / 3 + δ₁ - 2 ≤ -(13 : ℝ) / 24 := by linarith
      have hr : (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2) ≤
          (Fintype.card F : ℝ) ^ (-(13 : ℝ) / 24) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
      have hq_big : 3600 * 1000 + 1 ≤ (Fintype.card F : ℝ) ^ ((13 : ℝ) / 24) :=
        hq₂ (Fintype.card F)
          ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hq)))
      have hneg : (Fintype.card F : ℝ) ^ (-(13 : ℝ) / 24) =
          ((Fintype.card F : ℝ) ^ ((13 : ℝ) / 24))⁻¹ := by
        rw [show -(13 : ℝ) / 24 = -((13 : ℝ) / 24) by ring, Real.rpow_neg hq_pos.le]
      dsimp only [τ₁]
      have hbound : 1000 * (Fintype.card F : ℝ) ^ (-(13 : ℝ) / 24) < 1 / 3600 := by
        rw [hneg, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1000)]
    have hτ₂_lt : τ₂ < 1 / 3600 := by
      have hexp : s / 3 + δ₁ / 2 - 3 / 2 ≤ -(37 : ℝ) / 48 := by linarith
      have hr : (Fintype.card F : ℝ) ^ (s / 3 + δ₁ / 2 - 3 / 2) ≤
          (Fintype.card F : ℝ) ^ (-(37 : ℝ) / 48) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
      have hq_big : 3600 * 100 + 1 ≤ (Fintype.card F : ℝ) ^ ((37 : ℝ) / 48) :=
        hq₃ (Fintype.card F)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq)))
      have hneg : (Fintype.card F : ℝ) ^ (-(37 : ℝ) / 48) =
          ((Fintype.card F : ℝ) ^ ((37 : ℝ) / 48))⁻¹ := by
        rw [show -(37 : ℝ) / 48 = -((37 : ℝ) / 48) by ring, Real.rpow_neg hq_pos.le]
      dsimp only [τ₂]
      have hbound : 100 * (Fintype.card F : ℝ) ^ (-(37 : ℝ) / 48) < 1 / 3600 := by
        rw [hneg, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 100)]
    have hτ_3600 : τ < 1 / 3600 := max_lt hτ₁_lt hτ₂_lt
    have hT_ge_sq : (Fintype.card F : ℝ) ^ (2 : ℕ) ≤ (collinearTripleCount A : ℝ) := by
      have hq23 : (Fintype.card F : ℝ) ^ (2 : ℕ) ≤ (Fintype.card F : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_right₀ hq_gt1.le (by omega)
      linarith
    have hd_ge : (3 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) ≤
        (inducedCollinearHypergraph A).avgDegree := by
      have hd0 := avgDegree_inducedCollinearHypergraph_ge hq8 hT_ge_sq
      have hT23 : (collinearTripleCount A : ℝ) ^ ((2 : ℝ) / 3) =
          (Fintype.card F : ℝ) ^ (10 / 3 - 2 * s / 3) := by
        rw [hT_eq, ← Real.rpow_mul hq_pos.le,
          show (5 - s) * (2 / 3) = 10 / 3 - 2 * s / 3 by ring]
      rw [hT23] at hd0
      have hdiv :
          (3 * (Fintype.card F : ℝ) ^ (10 / 3 - 2 * s / 3)) /
              (4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3)) =
            (3 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) := by
        rw [show (3 * (Fintype.card F : ℝ) ^ (10 / 3 - 2 * s / 3)) /
              (4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3)) =
            (3 / 4 : ℝ) * ((Fintype.card F : ℝ) ^ (10 / 3 - 2 * s / 3) /
              (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3)) by ring,
          ← Real.rpow_sub hq_pos, show 10 / 3 - 2 * s / 3 - 1 / 3 = 3 - 2 * s / 3 by ring]
      rwa [hdiv] at hd0
    have hd_pos : 0 < (inducedCollinearHypergraph A).avgDegree :=
      lt_of_lt_of_le (by positivity) hd_ge
    have hΔ₂_le : ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) ≤ (Fintype.card F : ℝ) := by
      have h1 := maxCodegree_two_inducedCollinearHypergraph_le_sub_two A
      have h2 : Fintype.card F - 2 ≤ Fintype.card F := Nat.sub_le _ _
      exact_mod_cast (h1.trans h2)
    have hterm1 :
        ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) /
            ((inducedCollinearHypergraph A).avgDegree * τ) ≤
          (1 / 750 : ℝ) * ε := by
      have hden : 750 * (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ δ₁ ≤
          (inducedCollinearHypergraph A).avgDegree * τ := by
        calc 750 * (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ δ₁
            = ((3 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) *
                (1000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2)) := by
              have hr : (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
                  (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2) =
                  (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ δ₁ := by
                rw [← Real.rpow_add hq_pos,
                  show 3 - 2 * s / 3 + (2 * s / 3 + δ₁ - 2) = 1 + δ₁ by ring,
                  Real.rpow_add hq_pos, Real.rpow_one]
              linarith [show ((3 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) *
                  (1000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2)) =
                750 * ((Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
                  (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2)) by ring]
          _ ≤ (inducedCollinearHypergraph A).avgDegree * τ :=
              mul_le_mul hd_ge (le_max_left τ₁ τ₂) hτ₁_pos.le (by positivity)
      calc ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) /
              ((inducedCollinearHypergraph A).avgDegree * τ)
          ≤ (Fintype.card F : ℝ) / (750 * (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ δ₁) :=
            div_le_div₀ hq_pos.le hΔ₂_le (by positivity) hden
        _ = (1 / 750 : ℝ) * ε := by
            dsimp only [ε]
            rw [Real.rpow_neg hq_pos.le, ← inv_eq_one_div]
            field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos δ₁).ne']
    have hterm2 :
        1 / (2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2) ≤ (1 / 15000 : ℝ) * ε := by
      have hτ_sq : 10000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 3) ≤ τ ^ 2 := by
        calc 10000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 3)
            = τ₂ ^ 2 := by
              dsimp only [τ₂]
              rw [mul_pow, ← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _) 2,
                ← Real.rpow_mul hq_pos.le,
                show (s / 3 + δ₁ / 2 - 3 / 2) * ((2 : ℕ) : ℝ) = 2 * s / 3 + δ₁ - 3 by ring]
              norm_num
          _ ≤ τ ^ 2 := pow_le_pow_left₀ hτ₂_pos.le (le_max_right τ₁ τ₂) 2
      have hden : 15000 * (Fintype.card F : ℝ) ^ δ₁ ≤
          2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2 := by
        calc 15000 * (Fintype.card F : ℝ) ^ δ₁
            = 2 * ((3 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) *
                (10000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 3)) := by
              have hr : (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
                  (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 3) =
                  (Fintype.card F : ℝ) ^ δ₁ := by
                rw [← Real.rpow_add hq_pos,
                  show 3 - 2 * s / 3 + (2 * s / 3 + δ₁ - 3) = δ₁ by ring]
              linarith [show 2 * ((3 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) *
                  (10000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 3)) =
                15000 * ((Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
                  (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 3)) by ring]
          _ ≤ 2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hd_ge (by positivity)) hτ_sq
                (by positivity) (by positivity)
      calc 1 / (2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2)
          ≤ 1 / (15000 * (Fintype.card F : ℝ) ^ δ₁) :=
            one_div_le_one_div_of_le (by positivity) hden
        _ = (1 / 15000 : ℝ) * ε := by
            dsimp only [ε]
            rw [Real.rpow_neg hq_pos.le]
            field_simp [(Real.rpow_pos_of_pos hq_pos δ₁).ne']
    have hcond :
        ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) /
            ((inducedCollinearHypergraph A).avgDegree * τ) +
          1 / (2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2) ≤ ε / 288 := by
      linarith
    obtain ⟨𝒞_A, hsub_A, hcov_A, hdrop_A, hcard_A⟩ :=
      exists_induced_container_step hcont A hε_pos hε_half hτ_pos hτ_3600 hcond
    have hA_card : (#A : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ (2 - s / 3) := by
      have hAc := card_le_max_two_mul_or_four_rpow hq8 A
      have h4 : 4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) =
          4 * (Fintype.card F : ℝ) ^ (2 - s / 3) := by
        rw [hT_eq, ← Real.rpow_mul hq_pos.le,
          show (5 - s) * (1 / 3) = 5 / 3 - s / 3 by ring,
          mul_assoc, ← Real.rpow_add hq_pos,
          show (1 : ℝ) / 3 + (5 / 3 - s / 3) = 2 - s / 3 by ring]
      have h2q : 2 * (Fintype.card F : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ (2 - s / 3) := by
        have hr : (Fintype.card F : ℝ) ^ (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 - s / 3) :=
          Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
        rw [Real.rpow_one] at hr
        linarith
      rw [h4] at hAc
      exact hAc.trans (max_le h2q le_rfl)
    have hAτ₁ : (#A : ℝ) * τ₁ ≤ 4000 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) := by
      dsimp only [τ₁]
      calc (#A : ℝ) * (1000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2))
          ≤ (4 * (Fintype.card F : ℝ) ^ (2 - s / 3)) *
              (1000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2)) :=
            mul_le_mul_of_nonneg_right hA_card hτ₁_pos.le
        _ = 4000 * (Fintype.card F : ℝ) ^ (s / 3 + δ₁) := by
            have hr : (Fintype.card F : ℝ) ^ (2 - s / 3) *
                (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2) =
                (Fintype.card F : ℝ) ^ (s / 3 + δ₁) := by
              rw [← Real.rpow_add hq_pos,
                show 2 - s / 3 + (2 * s / 3 + δ₁ - 2) = s / 3 + δ₁ by ring]
            linarith [show (4 * (Fintype.card F : ℝ) ^ (2 - s / 3)) *
                (1000 * (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2)) =
              4000 * ((Fintype.card F : ℝ) ^ (2 - s / 3) *
                (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2)) by ring]
        _ ≤ 4000 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) := by
            have hr := Real.rpow_le_rpow_of_exponent_le hq_gt1.le
              (show s / 3 + δ₁ ≤ 2 / 3 + δ₁ by linarith)
            linarith
    have hAτ₂ : (#A : ℝ) * τ₂ ≤ 4000 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) := by
      dsimp only [τ₂]
      calc (#A : ℝ) * (100 * (Fintype.card F : ℝ) ^ (s / 3 + δ₁ / 2 - 3 / 2))
          ≤ (4 * (Fintype.card F : ℝ) ^ (2 - s / 3)) *
              (100 * (Fintype.card F : ℝ) ^ (s / 3 + δ₁ / 2 - 3 / 2)) :=
            mul_le_mul_of_nonneg_right hA_card hτ₂_pos.le
        _ = 400 * (Fintype.card F : ℝ) ^ (1 / 2 + δ₁ / 2) := by
            have hr : (Fintype.card F : ℝ) ^ (2 - s / 3) *
                (Fintype.card F : ℝ) ^ (s / 3 + δ₁ / 2 - 3 / 2) =
                (Fintype.card F : ℝ) ^ (1 / 2 + δ₁ / 2) := by
              rw [← Real.rpow_add hq_pos,
                show 2 - s / 3 + (s / 3 + δ₁ / 2 - 3 / 2) = 1 / 2 + δ₁ / 2 by ring]
            linarith [show (4 * (Fintype.card F : ℝ) ^ (2 - s / 3)) *
                (100 * (Fintype.card F : ℝ) ^ (s / 3 + δ₁ / 2 - 3 / 2)) =
              400 * ((Fintype.card F : ℝ) ^ (2 - s / 3) *
                (Fintype.card F : ℝ) ^ (s / 3 + δ₁ / 2 - 3 / 2)) by ring]
        _ ≤ 4000 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) := by
            have hr := Real.rpow_le_rpow_of_exponent_le hq_gt1.le
              (show 1 / 2 + δ₁ / 2 ≤ 2 / 3 + δ₁ by linarith)
            nlinarith [Real.rpow_pos_of_pos hq_pos (1 / 2 + δ₁ / 2)]
    have hAτ : (#A : ℝ) * τ ≤ 4000 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) := by
      dsimp only [τ]
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
      exact max_le hAτ₁ hAτ₂
    have hlog_eps : Real.log (1 / ε) = δ₁ * Real.log (Fintype.card F : ℝ) := by
      rw [hε_inv, Real.log_rpow hq_pos]
    have hlog_tau : Real.log (1 / τ) ≤ 2 * Real.log (Fintype.card F : ℝ) := by
      have hτ_ge : (Fintype.card F : ℝ) ^ (-(2 : ℝ)) ≤ τ := by
        have hr : (Fintype.card F : ℝ) ^ (-(2 : ℝ)) ≤
            (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2) :=
          Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
        have h1 : (Fintype.card F : ℝ) ^ (2 * s / 3 + δ₁ - 2) ≤ τ₁ := by
          dsimp only [τ₁]
          linarith [Real.rpow_pos_of_pos hq_pos (2 * s / 3 + δ₁ - 2)]
        exact hr.trans (h1.trans (le_max_left τ₁ τ₂))
      have hinv : 1 / τ ≤ (Fintype.card F : ℝ) ^ (2 : ℕ) := by
        calc 1 / τ ≤ 1 / (Fintype.card F : ℝ) ^ (-(2 : ℝ)) :=
              one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq_pos _) hτ_ge
          _ = (Fintype.card F : ℝ) ^ (2 : ℕ) := by
              rw [one_div, ← Real.rpow_neg hq_pos.le, neg_neg,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hl := Real.log_le_log (by positivity) hinv
      rwa [Real.log_pow] at hl
    have hexp_le :
        c₀ * (#A : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ) ≤
          8000 * c₀ * δ₁ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) *
            (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ) := by
      have h1 :
          c₀ * (#A : ℝ) * τ * Real.log (1 / ε) ≤
            c₀ * (4000 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁)) *
              (δ₁ * Real.log (Fintype.card F : ℝ)) := by
        rw [hlog_eps]
        have hmul :
            c₀ * (#A : ℝ) * τ ≤ c₀ * (4000 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hAτ hc₀.le
        exact mul_le_mul_of_nonneg_right hmul (mul_nonneg hδ₁_pos.le hlogq_pos.le)
      have h2 := mul_le_mul h1 hlog_tau (Real.log_nonneg (by
        have : 1 ≤ 1 / τ := (one_le_div hτ_pos).mpr (by linarith)
        exact this)) (by positivity)
      exact h2.trans_eq (by ring)
    refine ⟨𝒞_A, hsub_A, hcov_A, fun C hC ↦ ?_, ?_⟩
    · calc (collinearTripleCount C : ℝ)
          ≤ ε * (collinearTripleCount A : ℝ) := hdrop_A C hC
        _ = (collinearTripleCount A : ℝ) / (Fintype.card F : ℝ) ^ δ₁ := by
            dsimp only [ε]
            rw [Real.rpow_neg hq_pos.le, div_eq_mul_inv, mul_comm]
    · exact hcard_A.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  let step : ∀ A : Finset (F × F),
      (Fintype.card F : ℝ) ^ (3 : ℕ) < (collinearTripleCount A : ℝ) →
      Finset (Finset (F × F)) := fun A hA ↦ (hex_step A hA).choose
  let 𝒞 : Finset (Finset (F × F)) :=
    iterArcContainers ((Fintype.card F : ℝ) ^ (3 : ℕ)) {Finset.univ} step m
  refine ⟨𝒞, ?_, fun C hC ↦ ?_, iterArcContainers_covers _ _ _
    (fun P _ ↦ ⟨Finset.univ, mem_singleton_self _, subset_univ P⟩)
    (fun A hA ↦ (hex_step A hA).choose_spec.2.1) m⟩
  · have hB_ge :
        1 ≤ (2 : ℝ) ^ (8000 * c₀ * δ₁ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) *
          (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hcard_m := iterArcContainers_card_le
      ((Fintype.card F : ℝ) ^ (3 : ℕ)) {Finset.univ} step hB_ge
      (fun A hA ↦ (hex_step A hA).choose_spec.2.2.2) m
    rw [card_singleton, Nat.cast_one, one_mul, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul (by norm_num)] at hcard_m
    have hlog_bound :=
      hq₄ (Fintype.card F)
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq)))
    have hexp_total :
        8000 * c₀ * δ₁ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) *
            (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ) * (m : ℝ) ≤
          (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) := by
      calc 8000 * c₀ * δ₁ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) *
              (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ) * (m : ℝ)
          = (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) *
              ((m : ℝ) * (8000 * c₀ * δ₁) * (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) := by ring
        _ ≤ (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ₁) * (Fintype.card F : ℝ) ^ δ₁ :=
            mul_le_mul_of_nonneg_left hlog_bound (Real.rpow_nonneg hq_pos.le _)
        _ = (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ₁) := by
            rw [← Real.rpow_add hq_pos, show (2 : ℝ) / 3 + δ₁ + δ₁ = 2 / 3 + 2 * δ₁ by ring]
        _ ≤ (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) :=
            Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by dsimp [δ₁]; linarith)
    exact hcard_m.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_total)
  · have hT_univ : (collinearTripleCount (Finset.univ : Finset (F × F)) : ℝ) ≤
        (Fintype.card F : ℝ) ^ (5 : ℕ) := by
      have h2 := collinearTripleCount_univ_lt_pow_five (by omega : 2 ≤ Fintype.card F)
      exact_mod_cast h2.le
    have htr := iterArcContainers_tripleCount_le
      (Real.rpow_pos_of_pos hq_pos δ₁) {Finset.univ} step
      (fun A hA ↦ mem_singleton.mp hA ▸ hT_univ)
      (fun A hA ↦ (hex_step A hA).choose_spec.2.2.1) m C hC
    have hpow_ge : (Fintype.card F : ℝ) ^ (2 : ℕ) ≤
        ((Fintype.card F : ℝ) ^ δ₁) ^ m := by
      rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ δ₁) m, ← Real.rpow_mul hq_pos.le,
        show (Fintype.card F : ℝ) ^ (2 : ℕ) = (Fintype.card F : ℝ) ^ ((2 : ℕ) : ℝ) by
          rw [Real.rpow_natCast]]
      refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
      have hm_ge : 2 ≤ (m : ℝ) * δ₁ := (div_le_iff₀ hδ₁_pos).mp (Nat.le_ceil _)
      push_cast
      linarith
    have hdiv_le :
        (Fintype.card F : ℝ) ^ (5 : ℕ) / ((Fintype.card F : ℝ) ^ δ₁) ^ m ≤
          (Fintype.card F : ℝ) ^ (3 : ℕ) := by
      calc (Fintype.card F : ℝ) ^ (5 : ℕ) / ((Fintype.card F : ℝ) ^ δ₁) ^ m
          ≤ (Fintype.card F : ℝ) ^ (5 : ℕ) / (Fintype.card F : ℝ) ^ (2 : ℕ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        _ = (Fintype.card F : ℝ) ^ (3 : ℕ) := by
            rw [show (Fintype.card F : ℝ) ^ (5 : ℕ) =
              (Fintype.card F : ℝ) ^ (3 : ℕ) * (Fintype.card F : ℝ) ^ (2 : ℕ) by ring]
            exact mul_div_cancel_right₀ _ (by positivity)
    exact htr.trans (max_le le_rfl hdiv_le)

private lemma exists_second_arc_container_step.{u} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcont : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (H : TauCeti.UniformHypergraph 3 V) {ε τ : ℝ},
      0 < ε → ε < 1 / 2 → 0 < τ → τ < 1 / 3600 →
      (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) +
        1 / (2 * H.avgDegree * τ ^ 2) ≤ ε / 288 →
      ∃ 𝒞 : Finset (Finset V),
        (∀ A : Finset V, H.IsStrongIndep A → ∃ C ∈ 𝒞, A ⊆ C) ∧
        (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
        (#𝒞 : ℝ) ≤
          (2 : ℝ) ^ (c₀ * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)))
    {F : Type u} [Field F] [Fintype F]
    (hq8 : 8 ≤ Fintype.card F)
    {δ γ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hq_pow_δ : 3 ≤ (Fintype.card F : ℝ) ^ δ)
    (hγ_lo : ((8000 * 3600 : ℝ) ^ (2 : ℕ) + 8) *
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) ≤ γ)
    (hγ_hi : γ ≤ 1) (hγ_pos : 0 < γ)
    (hγ_gt_6q : 6 / (Fintype.card F : ℝ) < γ)
    (A : Finset (F × F))
    (hA : γ * (Fintype.card F : ℝ) ^ (2 : ℕ) / 6 < (collinearTripleCount A : ℝ)) :
    ∃ 𝒞_A : Finset (Finset (F × F)),
      (∀ C ∈ 𝒞_A, C ⊆ A) ∧
      (∀ P : Finset (F × F), IsArc P → P ⊆ A → ∃ C ∈ 𝒞_A, P ⊆ C) ∧
      (∀ C ∈ 𝒞_A,
        (collinearTripleCount C : ℝ) ≤
          (collinearTripleCount A : ℝ) / (Fintype.card F : ℝ) ^ δ) ∧
      (#𝒞_A : ℝ) ≤
        (2 : ℝ) ^ (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
          (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
          (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) := by
  classical
  let c : ℝ := (8000 * 3600) ^ (2 : ℕ) + 8
  have hq_ge8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq8
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hthresh_pos : 0 < γ * (Fintype.card F : ℝ) ^ (2 : ℕ) / 6 := by positivity
  have hT_pos : (0 : ℝ) < (collinearTripleCount A : ℝ) := lt_trans hthresh_pos hA
  have hT_le_univ : (collinearTripleCount A : ℝ) ≤ (Fintype.card F : ℝ) ^ (5 : ℕ) := by
    have h1 : collinearTripleCount A ≤ collinearTripleCount Finset.univ :=
      collinearTripleCount_mono (subset_univ A)
    have h2 : collinearTripleCount (Finset.univ : Finset (F × F)) < Fintype.card F ^ 5 :=
      collinearTripleCount_univ_lt_pow_five (by omega)
    exact_mod_cast (h1.trans h2.le)
  let ratio : ℝ := 6 * (collinearTripleCount A : ℝ) / γ
  have hratio_gt : (Fintype.card F : ℝ) ^ (2 : ℕ) < ratio := by
    dsimp only [ratio]
    rw [lt_div_iff₀ hγ_pos]
    linarith
  have hratio_lt5 : ratio < (Fintype.card F : ℝ) ^ (6 : ℕ) := by
    dsimp only [ratio]
    rw [div_lt_iff₀ hγ_pos]
    have h6 : 6 * (collinearTripleCount A : ℝ) ≤ 6 * (Fintype.card F : ℝ) ^ (5 : ℕ) := by
      linarith
    have h1 : 6 < (Fintype.card F : ℝ) * γ := by
      linarith [(div_lt_iff₀ hq_pos).mp hγ_gt_6q]
    calc 6 * (collinearTripleCount A : ℝ)
        ≤ 6 * (Fintype.card F : ℝ) ^ (5 : ℕ) := h6
      _ < ((Fintype.card F : ℝ) * γ) * (Fintype.card F : ℝ) ^ (5 : ℕ) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (Fintype.card F : ℝ) ^ (6 : ℕ) * γ := by ring
  let s : ℝ := 5 - Real.log ratio / Real.log (Fintype.card F : ℝ)
  have hs_lt3 : s < 3 := by
    dsimp only [s]
    have hl := Real.log_lt_log (by positivity) hratio_gt
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hdiv : 2 < Real.log ratio / Real.log (Fintype.card F : ℝ) :=
      (lt_div_iff₀ hlogq_pos).mpr (by linarith)
    linarith
  have hs_gt_neg1 : -1 < s := by
    dsimp only [s]
    have hl := Real.log_lt_log (by positivity) hratio_lt5
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hdiv : Real.log ratio / Real.log (Fintype.card F : ℝ) < 6 :=
      (div_lt_iff₀ hlogq_pos).mpr (by linarith)
    linarith
  have hT_eq : (collinearTripleCount A : ℝ) =
      (γ / 6) * (Fintype.card F : ℝ) ^ (5 - s) := by
    have h5s : 5 - s = Real.log ratio / Real.log (Fintype.card F : ℝ) := by
      dsimp only [s]; ring
    rw [h5s, Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq_pos.ne',
      Real.exp_log (by positivity)]
    dsimp only [ratio]
    field_simp [hγ_pos.ne']
  let ε : ℝ := (Fintype.card F : ℝ) ^ (-δ)
  let τ : ℝ := 8000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hq_pos _
  have hε_inv : 1 / ε = (Fintype.card F : ℝ) ^ δ := by
    dsimp only [ε]
    rw [one_div, ← Real.rpow_neg hq_pos.le, neg_neg]
  have hε_half : ε < 1 / 2 := by
    have h1 : 2 < 1 / ε := by linarith [hε_inv, hq_pow_δ]
    calc ε = 1 / (1 / ε) := (one_div_one_div ε).symm
      _ < 1 / 2 := one_div_lt_one_div_of_lt (by positivity) h1
  have hτ_pos : 0 < τ := by positivity
  have hγ_neg23 :
      γ ^ (-(2 : ℝ) / 3) ≤
        c ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (1 / 3 - δ) := by
    have hr :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hγ_lo (by norm_num : -(2 : ℝ) / 3 ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hq_pos.le,
      show (-(1 : ℝ) / 2 + 3 * δ / 2) * (-(2 : ℝ) / 3) = 1 / 3 - δ by ring] at hr
    exact hr
  have hτ_3600 : τ < 1 / 3600 := by
    have hq_exp : (Fintype.card F : ℝ) ^ (1 / 3 - δ) *
        (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3) ≤ 1 := by
      rw [← Real.rpow_add hq_pos,
        show 1 / 3 - δ + (s / 3 + δ - 4 / 3) = s / 3 - 1 by ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos hq_gt1.le (by linarith)
    have hτ_le1 : τ ≤ 8000 * c ^ (-(2 : ℝ) / 3) := by
      dsimp only [τ]
      calc 8000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3)
          ≤ 8000 * (c ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (1 / 3 - δ)) *
              (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hγ_neg23 (by positivity)) (by positivity)
        _ = 8000 * c ^ (-(2 : ℝ) / 3) *
              ((Fintype.card F : ℝ) ^ (1 / 3 - δ) *
                (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3)) := by ring
        _ ≤ 8000 * c ^ (-(2 : ℝ) / 3) * 1 :=
            mul_le_mul_of_nonneg_left hq_exp (by positivity)
        _ = 8000 * c ^ (-(2 : ℝ) / 3) := mul_one _
    have hc_big : (8000 * 3600 : ℝ) ^ (3 : ℕ) < c ^ (2 : ℕ) := by
      dsimp only [c]
      norm_num
    have hc_rpow : (8000 * 3600 : ℝ) < c ^ ((2 : ℝ) / 3) := by
      have hr := Real.rpow_lt_rpow (by positivity) hc_big (by positivity : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast c 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num] at hr
      exact hr
    have hc_inv : 8000 * c ^ (-(2 : ℝ) / 3) < 1 / 3600 := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
        ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hτ_le1.trans_lt hc_inv
  have hA_card : (#A : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ (2 - s / 3) := by
    have hAc := card_le_max_two_mul_or_four_rpow hq8 A
    have hT13 : (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) ≤
        (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) := by
      have hT_le_s : (collinearTripleCount A : ℝ) ≤ (Fintype.card F : ℝ) ^ (5 - s) := by
        rw [hT_eq]
        have hγ6 : γ / 6 ≤ 1 := by linarith
        nlinarith [Real.rpow_pos_of_pos hq_pos (5 - s)]
      have hr := Real.rpow_le_rpow (by
        have : (0 : ℝ) ≤ (collinearTripleCount A : ℝ) := by simp
        exact this) hT_le_s (by positivity : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul hq_pos.le, show (5 - s) * (1 / 3) = 5 / 3 - s / 3 by ring] at hr
      exact hr
    have h4 :
        4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
            (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) ≤
          4 * (Fintype.card F : ℝ) ^ (2 - s / 3) := by
      calc 4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
              (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3)
          ≤ 4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
              (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) :=
            mul_le_mul_of_nonneg_left hT13 (by positivity)
        _ = 4 * (Fintype.card F : ℝ) ^ (2 - s / 3) := by
            rw [mul_assoc, ← Real.rpow_add hq_pos,
              show (1 : ℝ) / 3 + (5 / 3 - s / 3) = 2 - s / 3 by ring]
    have h2q : 2 * (Fintype.card F : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ (2 - s / 3) := by
      have hr : (Fintype.card F : ℝ) ^ (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 - s / 3) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
      rw [Real.rpow_one] at hr
      linarith
    exact hAc.trans (max_le h2q h4)
  have hA_pos : 0 < (#A : ℝ) := by
    by_contra hA0
    push Not at hA0
    have hA_emp : A = ∅ :=
      card_eq_zero.mp (Nat.cast_eq_zero.mp (le_antisymm hA0 (Nat.cast_nonneg _)))
    subst hA_emp
    have hT0 : collinearTripleCount (∅ : Finset (F × F)) = 0 := by
      rw [collinearTripleCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
      intro S hS
      have hsub := (mem_collinearTriples_iff.mp hS).1
      have h3 := (mem_collinearTriples_iff.mp hS).2.1
      have hle := card_le_card hsub
      rw [card_empty, h3] at hle
      omega
    rw [hT0, Nat.cast_zero] at hT_pos
    linarith
  have hd_ge : (γ / 8 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) ≤
      (inducedCollinearHypergraph A).avgDegree := by
    rw [avgDegree_inducedCollinearHypergraph]
    calc (γ / 8 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)
        = (3 * ((γ / 6) * (Fintype.card F : ℝ) ^ (5 - s))) /
            (4 * (Fintype.card F : ℝ) ^ (2 - s / 3)) := by
          have hr : (Fintype.card F : ℝ) ^ (5 - s) =
              (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
                (Fintype.card F : ℝ) ^ (2 - s / 3) := by
            rw [← Real.rpow_add hq_pos,
              show 3 - 2 * s / 3 + (2 - s / 3) = 5 - s by ring]
          rw [hr]
          field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos (2 - s / 3)).ne']
          ring
      _ ≤ (3 * (collinearTripleCount A : ℝ)) / (#A : ℝ) := by
          rw [← hT_eq]
          exact div_le_div_of_nonneg_left (by positivity) hA_pos hA_card
  have hd_pos : 0 < (inducedCollinearHypergraph A).avgDegree :=
    lt_of_lt_of_le (by positivity) hd_ge
  have hΔ₂_le : ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) ≤
      2 * γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) := by
    have h1 := maxCodegree_two_inducedCollinearHypergraph_le_two_rpow A
    rw [hT_eq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hq_pos.le, show (5 - s) * (1 / 3) = 5 / 3 - s / 3 by ring] at h1
    have h6 : (γ / 6) ^ ((1 : ℝ) / 3) ≤ γ ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ)
        ≤ 2 * ((γ / 6) ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3)) := h1
      _ ≤ 2 * (γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3)) := by
          gcongr
      _ = 2 * γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) := by ring
  have hterm1 :
      ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) /
          ((inducedCollinearHypergraph A).avgDegree * τ) ≤
        (1 / 500 : ℝ) * ε := by
    have hdτ_eq :
        ((γ / 8 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) * τ =
          1000 * γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) *
            (Fintype.card F : ℝ) ^ δ := by
      dsimp only [τ]
      have hγ_p : γ * γ ^ (-(2 : ℝ) / 3) = γ ^ ((1 : ℝ) / 3) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one γ]
        rw [← Real.rpow_add hγ_pos, show (1 : ℝ) + -(2 : ℝ) / 3 = 1 / 3 by norm_num]
      have hq_p : (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
          (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3) =
          (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) * (Fintype.card F : ℝ) ^ δ := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos,
          show 3 - 2 * s / 3 + (s / 3 + δ - 4 / 3) = 5 / 3 - s / 3 + δ by ring]
      calc ((γ / 8 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) *
              (8000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3))
          = 1000 * (γ * γ ^ (-(2 : ℝ) / 3)) *
              ((Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
                (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3)) := by ring
        _ = 1000 * γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) *
              (Fintype.card F : ℝ) ^ δ := by rw [hγ_p, hq_p]; ring
    have hden :
        1000 * γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) *
            (Fintype.card F : ℝ) ^ δ ≤
          (inducedCollinearHypergraph A).avgDegree * τ := by
      rw [← hdτ_eq]
      exact mul_le_mul_of_nonneg_right hd_ge hτ_pos.le
    calc ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) /
            ((inducedCollinearHypergraph A).avgDegree * τ)
        ≤ (2 * γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3)) /
            (1000 * γ ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (5 / 3 - s / 3) *
              (Fintype.card F : ℝ) ^ δ) :=
          div_le_div₀ (by positivity) hΔ₂_le (by positivity) hden
      _ = (1 / 500 : ℝ) * ε := by
          dsimp only [ε]
          rw [Real.rpow_neg hq_pos.le]
          field_simp [(Real.rpow_pos_of_pos hγ_pos _).ne',
            (Real.rpow_pos_of_pos hq_pos (5 / 3 - s / 3)).ne',
            (Real.rpow_pos_of_pos hq_pos δ).ne']
          norm_num
  have hterm2 :
      1 / (2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2) ≤ (1 / 16000000 : ℝ) * ε := by
    have hden_eq :
        2 * ((γ / 8 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) * τ ^ 2 =
          16000000 * γ ^ (-(1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (1 / 3 + 2 * δ) := by
      dsimp only [τ]
      have hτ2 :
          (8000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3)) ^ 2 =
            64000000 * γ ^ (-(4 : ℝ) / 3) *
              (Fintype.card F : ℝ) ^ (2 * s / 3 + 2 * δ - 8 / 3) := by
        rw [mul_pow, mul_pow,
          ← Real.rpow_natCast (γ ^ (-(2 : ℝ) / 3)) 2, ← Real.rpow_mul hγ_pos.le,
          ← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le,
          show (-(2 : ℝ) / 3) * ((2 : ℕ) : ℝ) = -(4 : ℝ) / 3 by ring,
          show (s / 3 + δ - 4 / 3) * ((2 : ℕ) : ℝ) = 2 * s / 3 + 2 * δ - 8 / 3 by ring]
        norm_num
      have hγ_p : γ * γ ^ (-(4 : ℝ) / 3) = γ ^ (-(1 : ℝ) / 3) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one γ]
        rw [← Real.rpow_add hγ_pos, show (1 : ℝ) + -(4 : ℝ) / 3 = -(1 : ℝ) / 3 by norm_num]
      have hq_p : (Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
          (Fintype.card F : ℝ) ^ (2 * s / 3 + 2 * δ - 8 / 3) =
          (Fintype.card F : ℝ) ^ (1 / 3 + 2 * δ) := by
        rw [← Real.rpow_add hq_pos,
          show 3 - 2 * s / 3 + (2 * s / 3 + 2 * δ - 8 / 3) = 1 / 3 + 2 * δ by ring]
      rw [hτ2]
      calc 2 * ((γ / 8 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) *
              (64000000 * γ ^ (-(4 : ℝ) / 3) *
                (Fintype.card F : ℝ) ^ (2 * s / 3 + 2 * δ - 8 / 3))
          = 16000000 * (γ * γ ^ (-(4 : ℝ) / 3)) *
              ((Fintype.card F : ℝ) ^ (3 - 2 * s / 3) *
                (Fintype.card F : ℝ) ^ (2 * s / 3 + 2 * δ - 8 / 3)) := by ring
        _ = 16000000 * γ ^ (-(1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (1 / 3 + 2 * δ) := by
            rw [hγ_p, hq_p]
    have hγ_ge1 : 1 ≤ γ ^ (-(1 : ℝ) / 3) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ_pos hγ_hi (by norm_num)
    have hq_ge_δ : (Fintype.card F : ℝ) ^ δ ≤ (Fintype.card F : ℝ) ^ (1 / 3 + 2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
    have hden :
        16000000 * (Fintype.card F : ℝ) ^ δ ≤
          2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2 := by
      calc 16000000 * (Fintype.card F : ℝ) ^ δ
          = (16000000 * 1) * (Fintype.card F : ℝ) ^ δ := by ring
        _ ≤ (16000000 * γ ^ (-(1 : ℝ) / 3)) * (Fintype.card F : ℝ) ^ (1 / 3 + 2 * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hγ_ge1 (by positivity)) hq_ge_δ
              (by positivity) (by positivity)
        _ = 2 * ((γ / 8 : ℝ) * (Fintype.card F : ℝ) ^ (3 - 2 * s / 3)) * τ ^ 2 :=
            hden_eq.symm
        _ ≤ 2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd_ge (by positivity)) (sq_nonneg τ)
    calc 1 / (2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2)
        ≤ 1 / (16000000 * (Fintype.card F : ℝ) ^ δ) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = (1 / 16000000 : ℝ) * ε := by
          dsimp only [ε]
          rw [Real.rpow_neg hq_pos.le, one_div, one_div, mul_inv, mul_comm]
  have hcond :
      ((inducedCollinearHypergraph A).maxCodegree 2 : ℝ) /
          ((inducedCollinearHypergraph A).avgDegree * τ) +
        1 / (2 * (inducedCollinearHypergraph A).avgDegree * τ ^ 2) ≤ ε / 288 := by
    have hε0 : 0 ≤ ε := hε_pos.le
    linarith only [hε0, hterm1, hterm2]
  obtain ⟨𝒞_A, hsub_A, hcov_A, hdrop_A, hcard_A⟩ :=
    exists_induced_container_step hcont A hε_pos hε_half hτ_pos hτ_3600 hcond
  have hAτ :
      (#A : ℝ) * τ ≤
        32000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) := by
    dsimp only [τ]
    calc (#A : ℝ) *
            (8000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3))
        ≤ (4 * (Fintype.card F : ℝ) ^ (2 - s / 3)) *
            (8000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3)) :=
          mul_le_mul_of_nonneg_right hA_card (by positivity)
      _ = 32000 * γ ^ (-(2 : ℝ) / 3) *
            ((Fintype.card F : ℝ) ^ (2 - s / 3) *
              (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3)) := by ring
      _ = 32000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) := by
          rw [← Real.rpow_add hq_pos,
            show 2 - s / 3 + (s / 3 + δ - 4 / 3) = 2 / 3 + δ by ring]
  have hlog_eps : Real.log (1 / ε) = δ * Real.log (Fintype.card F : ℝ) := by
    rw [hε_inv, Real.log_rpow hq_pos]
  have hlog_tau : Real.log (1 / τ) ≤ 2 * Real.log (Fintype.card F : ℝ) := by
    have hτ_ge : (Fintype.card F : ℝ) ^ (-(2 : ℝ)) ≤ τ := by
      have hγ1 : 1 ≤ γ ^ (-(2 : ℝ) / 3) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ_pos hγ_hi (by norm_num)
      have hq1 : (Fintype.card F : ℝ) ^ (-(2 : ℝ)) ≤
          (Fintype.card F : ℝ) ^ (s / 3 + δ - 4 / 3) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
      dsimp only [τ]
      nlinarith [Real.rpow_pos_of_pos hq_pos (-(2 : ℝ))]
    have hinv : 1 / τ ≤ (Fintype.card F : ℝ) ^ (2 : ℕ) := by
      calc 1 / τ ≤ 1 / (Fintype.card F : ℝ) ^ (-(2 : ℝ)) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq_pos _) hτ_ge
        _ = (Fintype.card F : ℝ) ^ (2 : ℕ) := by
            rw [one_div, ← Real.rpow_neg hq_pos.le, neg_neg,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hl := Real.log_le_log (by positivity) hinv
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hexp_le :
      c₀ * (#A : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ) ≤
        64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
          (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ) := by
    have h1 :
        c₀ * (#A : ℝ) * τ * Real.log (1 / ε) ≤
          c₀ * (32000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) *
            (δ * Real.log (Fintype.card F : ℝ)) := by
      rw [hlog_eps]
      have hmul :
          c₀ * (#A : ℝ) * τ ≤
            c₀ * (32000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hAτ hc₀.le
      exact mul_le_mul_of_nonneg_right hmul (mul_nonneg hδ.le hlogq_pos.le)
    have hnonneg :
        0 ≤ c₀ * (32000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) *
          (δ * Real.log (Fintype.card F : ℝ)) :=
      mul_nonneg
        (mul_nonneg hc₀.le (mul_nonneg (by positivity) (Real.rpow_nonneg hq_pos.le _)))
        (mul_nonneg hδ.le hlogq_pos.le)
    have hlog_tau_nn : 0 ≤ Real.log (1 / τ) :=
      Real.log_nonneg ((one_le_div hτ_pos).mpr (by linarith only [hτ_3600]))
    calc c₀ * (#A : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)
        ≤ c₀ * (32000 * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) *
            (δ * Real.log (Fintype.card F : ℝ)) * (2 * Real.log (Fintype.card F : ℝ)) :=
          mul_le_mul h1 hlog_tau hlog_tau_nn hnonneg
      _ = 64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
            (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ) := by ring
  refine ⟨𝒞_A, hsub_A, hcov_A, fun C hC ↦ ?_, ?_⟩
  · calc (collinearTripleCount C : ℝ)
        ≤ ε * (collinearTripleCount A : ℝ) := hdrop_A C hC
      _ = (collinearTripleCount A : ℝ) / (Fintype.card F : ℝ) ^ δ := by
          dsimp only [ε]
          rw [Real.rpow_neg hq_pos.le, div_eq_mul_inv, mul_comm]
  · exact hcard_A.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)

/-- **Second container lemma for planar arcs**: there exists an absolute
constant `c > 0` such that for every `δ > 0`, all sufficiently large finite fields `F` of
order `q`, and every `γ` with `c * q ^ (-1 / 2 + 3 * δ / 2) ≤ γ ≤ 1`, there exists a family
`𝒞²` of at most `2 ^ (γ ^ (-2 / 3) * q ^ (2 / 3 + 2 * δ))` subsets of `F × F` covering every
arc in `F × F`, with `#C ≤ (1 + γ) * q` for every `C ∈ 𝒞²`. -/
theorem exists_second_arc_containers.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {δ : ℝ}, 0 < δ →
        ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
          q₀ ≤ Fintype.card F →
          ∀ {γ : ℝ},
            c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) ≤ γ →
            γ ≤ 1 →
            ∃ 𝒞 : Finset (Finset (F × F)),
              (#𝒞 : ℝ) ≤
                (2 : ℝ) ^ (γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ)) ∧
              (∀ C ∈ 𝒞, (#C : ℝ) ≤ (1 + γ) * (Fintype.card F : ℝ)) ∧
              (∀ P : Finset (F × F), IsArc P → ∃ C ∈ 𝒞, P ⊆ C) := by
  obtain ⟨c₀, hc₀, hcont⟩ := three_uniform_container_theorem.{u}
  let c : ℝ := (8000 * 3600) ^ (2 : ℕ) + 8
  refine ⟨c, by positivity, fun {δ} hδ ↦ ?_⟩
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨2, fun F _ _ _ hq {γ} hγ_lo hγ_hi ↦ False.elim ?_⟩
    have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast (by omega : 1 < Fintype.card F)
    have hr : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) :=
      Real.one_le_rpow hq_gt1.le (by linarith)
    dsimp only [c] at hγ_lo
    nlinarith
  · push Not at hδ1
    obtain ⟨q_c1, hq_c1⟩ := exists_first_arc_containers.{u} hδ
    let m : ℕ := ⌈2 / δ⌉₊
    obtain ⟨q₁, _, hq₁⟩ := exists_nat_const_le_rpow (C := 3) hδ
    obtain ⟨q₂, _, hq₂⟩ :=
      exists_nat_const_mul_log_sq_le_rpow
        (C := 1 + (m : ℝ) * (64000 * c₀ * δ)) (α := δ) hδ
    refine ⟨max (max q_c1 (max q₁ q₂)) 8, fun F _ _ _ hq {γ} hγ_lo hγ_hi ↦ ?_⟩
    have hq8 : 8 ≤ Fintype.card F := le_trans (le_max_right _ _) hq
    have hq_ge8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq8
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
    have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
    have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
    have hq_pow_δ : 3 ≤ (Fintype.card F : ℝ) ^ δ :=
      hq₁ (Fintype.card F)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq)))
    have hγ_ge_half : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) ≤ γ := by
      have hr : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) ≤
          (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
      have hc1 : 1 ≤ c := by dsimp only [c]; norm_num
      nlinarith [Real.rpow_pos_of_pos hq_pos (-(1 : ℝ) / 2)]
    have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hγ_ge_half
    have hγ_gt_6q : 6 / (Fintype.card F : ℝ) < γ := by
      have hr : (Fintype.card F : ℝ) ^ (-(1 : ℝ)) ≤
          (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
      rw [Real.rpow_neg_one, ← one_div] at hr
      have hc6 : 6 < c := by dsimp only [c]; norm_num
      have h6_lt : 6 / (Fintype.card F : ℝ) < c * (1 / (Fintype.card F : ℝ)) := by
        rw [div_eq_mul_inv, one_div]
        exact mul_lt_mul_of_pos_right hc6 (inv_pos.mpr hq_pos)
      calc 6 / (Fintype.card F : ℝ)
          < c * (1 / (Fintype.card F : ℝ)) := h6_lt
        _ ≤ c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ ≤ γ := hγ_lo
    have hγ_gt_4q : 4 / (Fintype.card F : ℝ) < γ := by
      have h46 : 4 / (Fintype.card F : ℝ) < 6 / (Fintype.card F : ℝ) :=
        div_lt_div_of_pos_right (by norm_num) hq_pos
      exact h46.trans hγ_gt_6q
    obtain ⟨𝒞₁, h𝒞₁_card, h𝒞₁_T, h𝒞₁_cov⟩ :=
      hq_c1 F ((le_max_left _ _).trans ((le_max_left _ _).trans hq))
    let thresh : ℝ := γ * (Fintype.card F : ℝ) ^ (2 : ℕ) / 6
    let step : ∀ A : Finset (F × F),
        thresh < (collinearTripleCount A : ℝ) → Finset (Finset (F × F)) :=
      fun A hA ↦
        (exists_second_arc_container_step hc₀ hcont hq8 hδ hδ1 hq_pow_δ
          hγ_lo hγ_hi hγ_pos hγ_gt_6q A hA).choose
    have hstep_spec :
        ∀ (A : Finset (F × F)) (hA : thresh < (collinearTripleCount A : ℝ)),
          (∀ C ∈ step A hA, C ⊆ A) ∧
          (∀ P : Finset (F × F), IsArc P → P ⊆ A → ∃ C ∈ step A hA, P ⊆ C) ∧
          (∀ C ∈ step A hA,
            (collinearTripleCount C : ℝ) ≤
              (collinearTripleCount A : ℝ) / (Fintype.card F : ℝ) ^ δ) ∧
          (#(step A hA) : ℝ) ≤
            (2 : ℝ) ^ (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
              (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
              (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) :=
      fun A hA ↦
        (exists_second_arc_container_step hc₀ hcont hq8 hδ hδ1 hq_pow_δ
          hγ_lo hγ_hi hγ_pos hγ_gt_6q A hA).choose_spec
    let 𝒞 : Finset (Finset (F × F)) := iterArcContainers thresh 𝒞₁ step m
    refine ⟨𝒞, ?_, fun C hC ↦ ?_, iterArcContainers_covers _ _ _ h𝒞₁_cov
      (fun A hA ↦ (hstep_spec A hA).2.1) m⟩
    · have hB_ge :
          1 ≤ (2 : ℝ) ^ (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
            (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
            (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hcard_m := iterArcContainers_card_le thresh 𝒞₁ step hB_ge
        (fun A hA ↦ (hstep_spec A hA).2.2.2) m
      have hγ1 : 1 ≤ γ ^ (-(2 : ℝ) / 3) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ_pos hγ_hi (by norm_num)
      have h𝒞₁_le :
          (#𝒞₁ : ℝ) ≤
            (2 : ℝ) ^ (γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
        refine h𝒞₁_card.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        nlinarith [Real.rpow_pos_of_pos hq_pos ((2 : ℝ) / 3 + δ)]
      have hprod :
          (#𝒞 : ℝ) ≤
            (2 : ℝ) ^ (γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) +
              (m : ℝ) * (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
                (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
                (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ))) := by
        calc (#𝒞 : ℝ)
            ≤ (#𝒞₁ : ℝ) *
                ((2 : ℝ) ^ (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
                  (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
                  (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ))) ^ m := hcard_m
          _ ≤ (2 : ℝ) ^ (γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) *
                (2 : ℝ) ^ ((m : ℝ) * (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
                  (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
                  (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ))) := by
              rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num), mul_comm _ (m : ℝ)]
              exact mul_le_mul_of_nonneg_right h𝒞₁_le (by positivity)
          _ = (2 : ℝ) ^ (γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) +
                (m : ℝ) * (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
                  (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
                  (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ))) :=
              (Real.rpow_add (by norm_num) _ _).symm
      have hlog_ge1 : 1 ≤ Real.log (Fintype.card F : ℝ) := by
        have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hexp_neg1 : (1 / 4 : ℝ) ≤ Real.exp (-(1 : ℝ)) := by
          rw [show -(1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.exp_add]
          nlinarith
        have hexp1_le : Real.exp 1 ≤ 4 := by
          rw [Real.exp_neg] at hexp_neg1
          have hpos : 0 < Real.exp 1 := Real.exp_pos 1
          rw [le_inv_comm₀ (by positivity) hpos] at hexp_neg1
          linarith
        have hle_q : Real.exp 1 ≤ (Fintype.card F : ℝ) := hexp1_le.trans (by linarith)
        have hl := Real.log_le_log (Real.exp_pos 1) hle_q
        rwa [Real.log_exp] at hl
      have hlog_sq_ge1 : 1 ≤ (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ) :=
        one_le_pow₀ hlog_ge1
      have hlog_bound :
          1 + (m : ℝ) * (64000 * c₀ * δ) * (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ) ≤
            (Fintype.card F : ℝ) ^ δ := by
        have hraw :=
          hq₂ (Fintype.card F)
            ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq)))
        have hcoeff_nn : 0 ≤ (m : ℝ) * (64000 * c₀ * δ) := by positivity
        nlinarith
      have hexp_total :
          γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) +
              (m : ℝ) * (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
                (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
                (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) ≤
            γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ) := by
        calc γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) +
                (m : ℝ) * (64000 * c₀ * δ * γ ^ (-(2 : ℝ) / 3) *
                  (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ) *
                  (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ))
            = (γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) *
                (1 + (m : ℝ) * (64000 * c₀ * δ) * (Real.log (Fintype.card F : ℝ)) ^ (2 : ℕ)) := by
              ring
          _ ≤ (γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + δ)) *
                (Fintype.card F : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left hlog_bound (by positivity)
          _ = γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ) := by
              rw [mul_assoc, ← Real.rpow_add hq_pos,
                show (2 : ℝ) / 3 + δ + δ = 2 / 3 + 2 * δ by ring]
      exact hprod.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_total)
    · have htr := iterArcContainers_tripleCount_le
        (Real.rpow_pos_of_pos hq_pos δ) 𝒞₁ step h𝒞₁_T
        (fun A hA ↦ (hstep_spec A hA).2.2.1) m C hC
      have hpow_ge : (Fintype.card F : ℝ) ^ (2 : ℕ) ≤
          ((Fintype.card F : ℝ) ^ δ) ^ m := by
        rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ δ) m, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_natCast (Fintype.card F : ℝ) 2]
        refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
        have hm_ge : 2 ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
        push_cast
        linarith
      have hdiv_le :
          (Fintype.card F : ℝ) ^ (3 : ℕ) / ((Fintype.card F : ℝ) ^ δ) ^ m ≤ thresh := by
        dsimp only [thresh]
        have h1 : 6 < (Fintype.card F : ℝ) * γ := by
          linarith [(div_lt_iff₀ hq_pos).mp hγ_gt_6q]
        calc (Fintype.card F : ℝ) ^ (3 : ℕ) / ((Fintype.card F : ℝ) ^ δ) ^ m
            ≤ (Fintype.card F : ℝ) ^ (3 : ℕ) / (Fintype.card F : ℝ) ^ (2 : ℕ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
          _ = (Fintype.card F : ℝ) * 1 := by
              rw [show (Fintype.card F : ℝ) ^ (3 : ℕ) =
                ((Fintype.card F : ℝ) * 1) * (Fintype.card F : ℝ) ^ (2 : ℕ) by ring]
              exact mul_div_cancel_right₀ _ (by positivity)
          _ ≤ (Fintype.card F : ℝ) * (((Fintype.card F : ℝ) * γ) / 6) :=
              mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
          _ = γ * (Fintype.card F : ℝ) ^ (2 : ℕ) / 6 := by ring
      have hT_C : (collinearTripleCount C : ℝ) ≤ thresh := htr.trans (max_le le_rfl hdiv_le)
      exact card_le_of_collinearTripleCount_le hγ_gt_4q hγ_hi hT_C

end ContainerLemmas

end Papers.arxiv_2209_03064
