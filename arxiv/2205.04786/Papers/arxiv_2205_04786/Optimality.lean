module

/- Source paper attribution (adapted work):
   Adapted from: Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   "Large subsets of Euclidean space avoiding infinite arithmetic progressions",
   arXiv:2205.04786 (2023-04-19), https://arxiv.org/abs/2205.04786,
   Proc. Amer. Math. Soc. (2023), https://doi.org/10.1090/proc/16404.
   Copyright (c) 2023 Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2205_04786.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Optimality of the Density Threshold and Chlebík's Theorem

This file formalizes Section 4 ("The range of $\lambda$ is optimal") of Bradford, Kohut, and
Mooroogen, *Large subsets of Euclidean space avoiding infinite arithmetic progressions*
(`arXiv:2205.04786`).

We establish:
- Uniform local finiteness API (`isUniformlyLocallyFiniteReal_iff`, monotonicity, countability,
  and integer/natural range instances);
- Chlebík's theorem on uniformly locally finite subsets of $\mathbb{R}$ (`chlebik_theorem`) via
  a direct Tonelli/counting argument on `[0, n)` under standard Lean axioms;
- The finite-complement progression theorem (`exists_twoSidedArithProg_of_volume_compl_lt_top`,
  `exists_twoSidedArithProg_subset_of_volume_compl_lt_top`, and the Chlebík-scaling derivation
  `exists_twoSidedArithProg_of_volume_compl_lt_top_of_chlebik`);
- Optimality at $\lambda = 1$ for Lebesgue measurable (`NullMeasurableSet`) subsets of $\mathbb{R}$
  (`volume_compl_eq_zero_of_full_measure_unit_intervals`,
  `exists_twoSidedArithProg_of_full_measure_unit_intervals`, and
  `not_exists_unitInterval_avoid_at_one`), together with non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2205_04786

open MeasureTheory

section UniformLocalFiniteness

/-- A subset `X : Set ℝ` is uniformly locally finite if and only if there exists a natural
number `M` such that every closed unit interval `[u, u + 1]` contains at most `M` points of
`X`. -/
@[simp, grind =]
theorem isUniformlyLocallyFiniteReal_iff (X : Set ℝ) :
    IsUniformlyLocallyFiniteReal X ↔
      ∃ M : ℕ, ∀ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard ≤ M := by
  rw [isUniformlyLocallyFiniteReal_def]
  constructor
  · intro hlt
    have hne : (⨆ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard) ≠ ⊤ := hlt.ne
    obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hne
    refine ⟨M, fun u ↦ ?_⟩
    rw [hM]
    exact le_iSup (fun v : ℝ ↦ (X ∩ Set.Icc v (v + 1)).encard) u
  · rintro ⟨M, hM⟩
    exact lt_of_le_of_lt (iSup_le hM) (ENat.natCast_lt_top M)

/-- Uniform local finiteness is downward closed under set inclusion. -/
theorem IsUniformlyLocallyFiniteReal.mono {X Y : Set ℝ} (hXY : X ⊆ Y)
    (hY : IsUniformlyLocallyFiniteReal Y) : IsUniformlyLocallyFiniteReal X := by
  rw [isUniformlyLocallyFiniteReal_iff] at hY ⊢
  obtain ⟨M, hM⟩ := hY
  exact ⟨M, fun u ↦ (Set.encard_le_encard (Set.inter_subset_inter_left _ hXY)).trans (hM u)⟩

/-- Every uniformly locally finite subset of `ℝ` is countable. -/
theorem IsUniformlyLocallyFiniteReal.countable {X : Set ℝ}
    (hX : IsUniformlyLocallyFiniteReal X) : X.Countable := by
  rw [isUniformlyLocallyFiniteReal_iff] at hX
  obtain ⟨M, hM⟩ := hX
  have hcov : X = ⋃ k : ℤ, (X ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩, ?_⟩
    rintro ⟨_, hx, _⟩
    exact hx
  rw [hcov]
  refine Set.countable_iUnion fun k ↦ ?_
  have hfin : (X ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)).Finite := by
    rw [← Set.encard_lt_top_iff]
    exact lt_of_le_of_lt (hM k) (ENat.natCast_lt_top M)
  exact hfin.countable

/-- The image of `ℤ` in `ℝ` is uniformly locally finite (every closed unit interval contains
at most two integers). -/
theorem isUniformlyLocallyFiniteReal_intRange :
    IsUniformlyLocallyFiniteReal (Set.range ((↑) : ℤ → ℝ)) := by
  rw [isUniformlyLocallyFiniteReal_iff]
  refine ⟨2, fun u ↦ ?_⟩
  have hsub : Set.range ((↑) : ℤ → ℝ) ∩ Set.Icc u (u + 1) ⊆
      {((⌈u⌉ : ℤ) : ℝ), (((⌈u⌉ + 1 : ℤ) : ℝ))} := by
    rintro x ⟨⟨k, rfl⟩, hlo, hhi⟩
    have h1 : ⌈u⌉ ≤ k := Int.ceil_le.mpr hlo
    have h2 : k ≤ ⌈u⌉ + 1 := by
      have hreal : (k : ℝ) ≤ (⌈u⌉ : ℝ) + 1 := by linarith [Int.le_ceil u]
      exact_mod_cast hreal
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · have hk : k = ⌈u⌉ + 1 := le_antisymm h2 (Int.add_one_le_of_lt hlt)
      simp [hk]
    · simp
  calc
    (Set.range ((↑) : ℤ → ℝ) ∩ Set.Icc u (u + 1)).encard
      ≤ ({((⌈u⌉ : ℤ) : ℝ), (((⌈u⌉ + 1 : ℤ) : ℝ))} : Set ℝ).encard :=
        Set.encard_le_encard hsub
    _ ≤ ({(((⌈u⌉ + 1 : ℤ) : ℝ))} : Set ℝ).encard + 1 :=
        Set.encard_insert_le _ _
    _ = 2 := by simp [one_add_one_eq_two]

/-- The image of `ℕ` in `ℝ` is uniformly locally finite. -/
theorem isUniformlyLocallyFiniteReal_natRange :
    IsUniformlyLocallyFiniteReal (Set.range ((↑) : ℕ → ℝ)) := by
  refine isUniformlyLocallyFiniteReal_intRange.mono ?_
  rintro x ⟨n, rfl⟩
  exact ⟨(n : ℤ), by simp⟩

end UniformLocalFiniteness

section ChlebikTheorem

/-- Pointwise counting bound used in the proof of Chlebík's theorem: for any `n : ℕ` and
`y : ℝ`, at most `n * M` points `x ∈ X` satisfy `y ∈ [x, x + n)`. -/
private lemma tsum_indicator_Ico_le {X : Set ℝ} {M : ℕ}
    (hM : ∀ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard ≤ M) (n : ℕ) (y : ℝ) :
    (∑' x : X, (Set.Ico x.1 (x.1 + (n : ℝ))).indicator (1 : ℝ → ENNReal) y) ≤
      ((n * M : ℕ) : ENNReal) := by
  classical
  let S : Set X := {x : X | x.1 ∈ Set.Ioc (y - (n : ℝ)) y}
  have hcov : Set.Ioc (y - (n : ℝ)) y ⊆
      ⋃ j ∈ Finset.range n,
        Set.Icc (y - (n : ℝ) + (j : ℝ)) (y - (n : ℝ) + (j : ℝ) + 1) := by
    intro z hz
    simp only [Set.mem_Ioc] at hz
    have hpos : 0 < z - (y - (n : ℝ)) := sub_pos.mpr hz.1
    have hle : z - (y - (n : ℝ)) ≤ (n : ℝ) := by linarith [hz.2]
    have hceil_pos : 1 ≤ Nat.ceil (z - (y - (n : ℝ))) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hceil_le : Nat.ceil (z - (y - (n : ℝ))) ≤ n := Nat.ceil_le.mpr hle
    let j : ℕ := Nat.ceil (z - (y - (n : ℝ))) - 1
    have hj_lt : j < n := by omega
    have hj_add : j + 1 = Nat.ceil (z - (y - (n : ℝ))) := Nat.sub_add_cancel hceil_pos
    have hlo : (j : ℝ) < z - (y - (n : ℝ)) :=
      (Nat.lt_ceil).mp (by omega : j < Nat.ceil (z - (y - (n : ℝ))))
    have hhi : z - (y - (n : ℝ)) ≤ (j : ℝ) + 1 := by
      have hcast : ((j + 1 : ℕ) : ℝ) = (Nat.ceil (z - (y - (n : ℝ))) : ℝ) := by
        exact_mod_cast hj_add
      rw [Nat.cast_add, Nat.cast_one] at hcast
      rw [hcast]
      exact Nat.le_ceil _
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    exact ⟨by linarith, by linarith⟩
  have hsub : Subtype.val '' S ⊆
      ⋃ j ∈ Finset.range n,
        (X ∩ Set.Icc (y - (n : ℝ) + (j : ℝ)) (y - (n : ℝ) + (j : ℝ) + 1)) := by
    rintro z ⟨⟨z, hzX⟩, hzS, rfl⟩
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp (hcov hzS)
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hzX, hzj⟩
  have hbiUnion_le : ∀ (s : Finset ℕ) (f : ℕ → Set ℝ),
      (⋃ j ∈ s, f j).encard ≤ ∑ j ∈ s, (f j).encard := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)
  have henc : S.encard ≤ ((n * M : ℕ) : ENat) := by
    calc
      S.encard = (Subtype.val '' S).encard :=
        (Subtype.val_injective.encard_image S).symm
      _ ≤ (⋃ j ∈ Finset.range n,
            (X ∩ Set.Icc (y - (n : ℝ) + (j : ℝ)) (y - (n : ℝ) + (j : ℝ) + 1))).encard :=
        Set.encard_le_encard hsub
      _ ≤ ∑ j ∈ Finset.range n,
            (X ∩ Set.Icc (y - (n : ℝ) + (j : ℝ)) (y - (n : ℝ) + (j : ℝ) + 1)).encard :=
        hbiUnion_le (Finset.range n) _
      _ ≤ ∑ _j ∈ Finset.range n, (M : ENat) := Finset.sum_le_sum fun j _ ↦ hM _
      _ = ((n * M : ℕ) : ENat) := by simp
  have hSfin : S.Finite := by
    rw [← Set.encard_lt_top_iff]
    exact lt_of_le_of_lt henc (ENat.natCast_lt_top _)
  have hind : ∀ x : X,
      (Set.Ico x.1 (x.1 + (n : ℝ))).indicator (1 : ℝ → ENNReal) y =
        S.indicator (1 : X → ENNReal) x := by
    intro x
    have hiff : y ∈ Set.Ico x.1 (x.1 + (n : ℝ)) ↔ x ∈ S := by
      simp only [Set.mem_Ico, Set.mem_ofPred_eq, Set.mem_Ioc, S]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  have htsum : (∑' x : X, (Set.Ico x.1 (x.1 + (n : ℝ))).indicator (1 : ℝ → ENNReal) y) =
      (hSfin.toFinset.card : ENNReal) := by
    simp_rw [hind]
    rw [tsum_eq_sum (s := hSfin.toFinset)]
    · have hsum1 : ∑ x ∈ hSfin.toFinset, S.indicator (1 : X → ENNReal) x =
          ∑ _x ∈ hSfin.toFinset, (1 : ENNReal) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Set.indicator_of_mem (hSfin.mem_toFinset.mp hx)]; rfl
      rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro x hx
      rw [Set.indicator_of_notMem (mt hSfin.mem_toFinset.mpr hx)]
  rw [htsum]
  have hcard_le : hSfin.toFinset.card ≤ n * M := by
    have h1 : (hSfin.toFinset.card : ENat) ≤ ((n * M : ℕ) : ENat) := by
      simpa [hSfin.encard_eq_coe_toFinset_card] using henc
    exact_mod_cast h1
  exact_mod_cast hcard_le

/-- **Chlebík's theorem**: if `X : Set ℝ` is uniformly locally finite, then there exists `ε > 0`
such that for every subset `G : Set ℝ` with outer measure `volume G < ENNReal.ofReal ε` (in
particular every Lebesgue measurable set of measure `< ε`), the set of translates
`{a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ}` has infinite Lebesgue measure. -/
theorem chlebik_theorem {X : Set ℝ} (hX : IsUniformlyLocallyFiniteReal X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : Set ℝ, volume G < ENNReal.ofReal ε →
      volume {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ} = ⊤ := by
  have hXcount : Countable X := hX.countable.to_subtype
  obtain ⟨M, hM⟩ := (isUniformlyLocallyFiniteReal_iff X).mp hX
  refine ⟨1 / ((M : ℝ) + 1), by positivity, fun G hG ↦ ?_⟩
  let A : Set ℝ := {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ}
  have hbound : ∀ n : ℕ, (n : ENNReal) ≤ ((M : ENNReal) + 1) * volume A := by
    intro n
    let B : Set ℝ := ⋃ x : X, (Set.Ico (0 : ℝ) (n : ℝ) ∩ (fun a ↦ a + x.1) ⁻¹' G)
    have hcov : Set.Ico (0 : ℝ) (n : ℝ) ⊆ A ∪ B := by
      intro a ha
      by_cases haA : a ∈ A
      · exact Or.inl haA
      · right
        simp only [A, Set.mem_ofPred_eq, Set.subset_def, Set.mem_image,
          Set.mem_compl_iff] at haA
        push Not at haA
        obtain ⟨_, ⟨x, hxX, rfl⟩, haxG⟩ := haA
        exact Set.mem_iUnion.mpr ⟨⟨x, hxX⟩, ha, haxG⟩
    have hB_le : volume B ≤ ((n * M : ℕ) : ENNReal) * volume G := by
      calc
        volume B
          ≤ ∑' x : X, volume (Set.Ico (0 : ℝ) (n : ℝ) ∩ (fun a ↦ a + x.1) ⁻¹' G) :=
          measure_iUnion_le _
        _ = ∑' x : X, volume (Set.Ico x.1 (x.1 + (n : ℝ)) ∩ G) := by
          refine tsum_congr fun x ↦ ?_
          have hpre : Set.Ico (0 : ℝ) (n : ℝ) ∩ (fun a ↦ a + x.1) ⁻¹' G =
              (fun a ↦ a + x.1) ⁻¹' (Set.Ico x.1 (x.1 + (n : ℝ)) ∩ G) := by
            ext a
            simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage]
            constructor <;> intro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
          rw [hpre, measure_preimage_add_right]
        _ = ∑' x : X,
              ∫⁻ y in G,
                (Set.Ico x.1 (x.1 + (n : ℝ))).indicator (1 : ℝ → ENNReal) y ∂volume := by
          refine tsum_congr fun x ↦ ?_
          rw [lintegral_indicator_one measurableSet_Ico, Measure.restrict_apply measurableSet_Ico]
        _ = ∫⁻ y in G,
              (∑' x : X,
                (Set.Ico x.1 (x.1 + (n : ℝ))).indicator (1 : ℝ → ENNReal) y) ∂volume :=
          (lintegral_tsum
            (f := fun (x : X) (y : ℝ) ↦
              (Set.Ico x.1 (x.1 + (n : ℝ))).indicator (1 : ℝ → ENNReal) y)
            fun x ↦ (measurable_const.indicator measurableSet_Ico).aemeasurable).symm
        _ ≤ ∫⁻ _y in G, ((n * M : ℕ) : ENNReal) ∂volume :=
          lintegral_mono fun y ↦ tsum_indicator_Ico_le hM n y
        _ = ((n * M : ℕ) : ENNReal) * volume G := by
          rw [setLIntegral_const]
    have hIco : (n : ENNReal) ≤
        volume A + (n : ENNReal) * (M : ENNReal) * ENNReal.ofReal (1 / ((M : ℝ) + 1)) := by
      calc
        (n : ENNReal) = volume (Set.Ico (0 : ℝ) (n : ℝ)) := by
          rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_natCast]
        _ ≤ volume (A ∪ B) := measure_mono hcov
        _ ≤ volume A + volume B := measure_union_le A B
        _ ≤ volume A + ((n * M : ℕ) : ENNReal) * volume G := add_le_add_right hB_le _
        _ ≤ volume A + (n : ENNReal) * (M : ENNReal) * ENNReal.ofReal (1 / ((M : ℝ) + 1)) := by
          rw [Nat.cast_mul]
          exact add_le_add_right (mul_le_mul_right hG.le _) _
    have hinv : ((M : ENNReal) + 1) * ENNReal.ofReal (1 / ((M : ℝ) + 1)) = 1 := by
      have hM1 : ((M : ENNReal) + 1) = ENNReal.ofReal ((M : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg M) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [hM1, ← ENNReal.ofReal_mul (by positivity)]
      have hpos : (M : ℝ) + 1 ≠ 0 := by positivity
      rw [mul_one_div_cancel hpos, ENNReal.ofReal_one]
    have hmul : ((M : ENNReal) + 1) * (n : ENNReal) ≤
        ((M : ENNReal) + 1) * volume A + (M : ENNReal) * (n : ENNReal) := by
      calc
        ((M : ENNReal) + 1) * (n : ENNReal)
          ≤ ((M : ENNReal) + 1) *
              (volume A + (n : ENNReal) * (M : ENNReal) * ENNReal.ofReal (1 / ((M : ℝ) + 1))) :=
          mul_le_mul_right hIco _
        _ = ((M : ENNReal) + 1) * volume A +
              (M : ENNReal) * (n : ENNReal) *
                (((M : ENNReal) + 1) * ENNReal.ofReal (1 / ((M : ℝ) + 1))) := by
          ring
        _ = ((M : ENNReal) + 1) * volume A + (M : ENNReal) * (n : ENNReal) := by
          rw [hinv, mul_one]
    have hmul' : (M : ENNReal) * (n : ENNReal) + (n : ENNReal) ≤
        (M : ENNReal) * (n : ENNReal) + ((M : ENNReal) + 1) * volume A := by
      simpa [add_mul, one_mul, add_comm] using hmul
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M)
      (ENNReal.natCast_ne_top n))).mp hmul'
  by_contra hne
  have hC : ((M : ENNReal) + 1) * volume A ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M, ENNReal.one_ne_top⟩) hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hC
  exact not_lt_of_ge (hbound n) hn

end ChlebikTheorem

section FiniteComplement

/-- If the complement of a subset `S : Set ℝ` has finite Lebesgue measure, then `S` contains
a two-sided infinite arithmetic progression `x + k * Δ` (`k : ℤ`) with `x ∈ S` and `0 < Δ`.
No measurability assumption on `S` is required. -/
theorem exists_twoSidedArithProg_of_volume_compl_lt_top {S : Set ℝ}
    (hS : volume Sᶜ < ⊤) :
    ∃ x ∈ S, ∃ Δ : ℝ, 0 < Δ ∧ ∀ k : ℤ, x + (k : ℝ) * Δ ∈ S := by
  let ξ : ℝ := (volume Sᶜ).toReal + 1
  have hξ_pos : 0 < ξ := by
    have : 0 ≤ (volume Sᶜ).toReal := ENNReal.toReal_nonneg
    linarith
  have hS_lt : volume Sᶜ < ENNReal.ofReal ξ := by
    rw [← ENNReal.ofReal_toReal hS.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hξ_pos).mpr (by linarith)
  let Ik : ℤ → Set ℝ := fun k ↦ Set.Ioo (2 * (k : ℝ) * ξ) (2 * ((k : ℝ) + 1) * ξ)
  let I : Set ℝ := ⋂ k : ℤ, (fun x ↦ x + 2 * (k : ℝ) * ξ) ⁻¹' (S ∩ Ik k)
  let U : Set ℝ := toMeasurable volume Sᶜ
  have hUm : MeasurableSet U := measurableSet_toMeasurable volume Sᶜ
  have hSU : Sᶜ ⊆ U := subset_toMeasurable volume Sᶜ
  have hvolU : volume U = volume Sᶜ := measure_toMeasurable Sᶜ
  have hcov : Ik 0 ⊆ I ∪ ⋃ k : ℤ, (fun x ↦ x + 2 * (k : ℝ) * ξ) ⁻¹' (Ik k ∩ U) := by
    intro x hx0
    by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · right
      simp only [I, Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff] at hxI
      push Not at hxI
      obtain ⟨k, hk⟩ := hxI
      have hxIk : x + 2 * (k : ℝ) * ξ ∈ Ik k := by
        simp only [Ik, Int.cast_zero, mul_zero, zero_mul, zero_add, mul_one,
          Set.mem_Ioo] at hx0 ⊢
        exact ⟨by linarith, by linarith⟩
      have hxnotS : x + 2 * (k : ℝ) * ξ ∉ S := fun hmem ↦ hk hmem hxIk
      exact Set.mem_iUnion.mpr ⟨k, hxIk, hSU hxnotS⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Ik k ∩ U) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun y hyj hyk ↦ ?_
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have : 2 * ((j : ℝ) + 1) * ξ ≤ 2 * (k : ℝ) * ξ := by nlinarith
      linarith [hyj.1.2, hyk.1.1]
    · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have : 2 * ((k : ℝ) + 1) * ξ ≤ 2 * (j : ℝ) * ξ := by nlinarith
      linarith [hyk.1.2, hyj.1.1]
  have hsum_le :
      (∑' k : ℤ, volume ((fun x ↦ x + 2 * (k : ℝ) * ξ) ⁻¹' (Ik k ∩ U))) ≤ volume Sᶜ := by
    calc
      (∑' k : ℤ, volume ((fun x ↦ x + 2 * (k : ℝ) * ξ) ⁻¹' (Ik k ∩ U)))
        = ∑' k : ℤ, volume (Ik k ∩ U) :=
        tsum_congr fun k ↦ measure_preimage_add_right volume (2 * (k : ℝ) * ξ) (Ik k ∩ U)
      _ = volume (⋃ k : ℤ, (Ik k ∩ U)) :=
        (measure_iUnion hdisj fun k ↦ measurableSet_Ioo.inter hUm).symm
      _ ≤ volume U := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      _ = volume Sᶜ := hvolU
  have hI0_le : ENNReal.ofReal ξ + ENNReal.ofReal ξ ≤ volume I + volume Sᶜ := by
    have hI0 : volume (Ik 0) = ENNReal.ofReal ξ + ENNReal.ofReal ξ := by
      simp only [Ik, Int.cast_zero, mul_zero, zero_mul, zero_add, mul_one, Real.volume_Ioo,
        sub_zero]
      rw [two_mul, ENNReal.ofReal_add hξ_pos.le hξ_pos.le]
    calc
      ENNReal.ofReal ξ + ENNReal.ofReal ξ = volume (Ik 0) := hI0.symm
      _ ≤ volume (I ∪ ⋃ k : ℤ, (fun x ↦ x + 2 * (k : ℝ) * ξ) ⁻¹' (Ik k ∩ U)) :=
        measure_mono hcov
      _ ≤ volume I + volume (⋃ k : ℤ, (fun x ↦ x + 2 * (k : ℝ) * ξ) ⁻¹' (Ik k ∩ U)) :=
        measure_union_le _ _
      _ ≤ volume I + ∑' k : ℤ, volume ((fun x ↦ x + 2 * (k : ℝ) * ξ) ⁻¹' (Ik k ∩ U)) :=
        add_le_add_right (measure_iUnion_le _) _
      _ ≤ volume I + volume Sᶜ := add_le_add_right hsum_le _
  have hI_pos : 0 < volume I := by
    by_cases hItop : volume I = ⊤
    · rw [hItop]; exact ENNReal.zero_lt_top
    · have hlt : ENNReal.ofReal ξ + ENNReal.ofReal ξ < volume I + ENNReal.ofReal ξ :=
        lt_of_le_of_lt hI0_le (ENNReal.add_lt_add_left hItop hS_lt)
      have hξ_lt : ENNReal.ofReal ξ < volume I :=
        (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hlt
      exact lt_trans (ENNReal.ofReal_pos.mpr hξ_pos) hξ_lt
  have hIne : I.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty] at hI_pos
    exact lt_irrefl 0 hI_pos
  obtain ⟨x, hxI⟩ := hIne
  have hxprog : ∀ k : ℤ, x + (k : ℝ) * (2 * ξ) ∈ S := by
    intro k
    have hk := (Set.mem_iInter.mp hxI k).1
    have heq : x + (k : ℝ) * (2 * ξ) = x + 2 * (k : ℝ) * ξ := by ring
    rwa [heq]
  have hxS : x ∈ S := by
    simpa using hxprog 0
  exact ⟨x, hxS, 2 * ξ, by linarith, hxprog⟩

/-- Bundled `twoSidedArithProg` form of the finite-complement progression theorem: if the
complement of `S : Set ℝ` has finite outer measure, then `S` contains `twoSidedArithProg x Δ`
for some `x ∈ S` and `0 < Δ` (hence `Δ ≠ 0`). -/
theorem exists_twoSidedArithProg_subset_of_volume_compl_lt_top {S : Set ℝ}
    (hS : volume Sᶜ < ⊤) :
    ∃ x ∈ S, ∃ Δ : ℝ, Δ ≠ 0 ∧ twoSidedArithProg x Δ ⊆ S := by
  obtain ⟨x, hxS, Δ, hΔ, hprog⟩ := exists_twoSidedArithProg_of_volume_compl_lt_top hS
  refine ⟨x, hxS, Δ, hΔ.ne', twoSidedArithProg_subset_iff.mpr fun k ↦ ?_⟩
  simpa [smul_eq_mul] using hprog k

/-- Alternative proof of the finite-complement progression theorem
(`exists_twoSidedArithProg_of_volume_compl_lt_top`) derived directly from `chlebik_theorem` applied
to `Set.range ((↑) : ℤ → ℝ)` and the rescaled complement `G = (fun x ↦ c * x) '' Sᶜ`. -/
theorem exists_twoSidedArithProg_of_volume_compl_lt_top_of_chlebik {S : Set ℝ}
    (hS : volume Sᶜ < ⊤) :
    ∃ x ∈ S, ∃ Δ : ℝ, 0 < Δ ∧ ∀ k : ℤ, x + (k : ℝ) * Δ ∈ S := by
  obtain ⟨ε, hε, hchlebik⟩ := chlebik_theorem isUniformlyLocallyFiniteReal_intRange
  let M : ℝ := (volume Sᶜ).toReal + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ (volume Sᶜ).toReal := ENNReal.toReal_nonneg
    linarith
  let c : ℝ := ε / (2 * M)
  have hc_pos : 0 < c := by positivity
  let G : Set ℝ := (fun x ↦ c * x) '' Sᶜ
  have hG_pre : G = (fun y ↦ c⁻¹ * y) ⁻¹' Sᶜ := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨c⁻¹ * y, hy, by field_simp⟩⟩
    rintro ⟨x, hx, rfl⟩
    simpa [hc_pos.ne'] using hx
  have hG_vol : volume G = ENNReal.ofReal c * volume Sᶜ := by
    rw [hG_pre, Real.volume_preimage_mul_left (inv_ne_zero hc_pos.ne'), inv_inv,
      abs_of_pos hc_pos]
  have hS_le : volume Sᶜ ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hS.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hG_lt : volume G < ENNReal.ofReal ε := by
    calc
      volume G = ENNReal.ofReal c * volume Sᶜ := hG_vol
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal M := mul_le_mul_right hS_le _
      _ = ENNReal.ofReal (c * M) := (ENNReal.ofReal_mul hc_pos.le).symm
      _ = ENNReal.ofReal (ε / 2) := by congr 1; dsimp [c]; field_simp
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  have hA_top : volume {a : ℝ | (fun x ↦ a + x) '' Set.range ((↑) : ℤ → ℝ) ⊆ Gᶜ} = ⊤ :=
    hchlebik G hG_lt
  have hA_ne : {a : ℝ | (fun x ↦ a + x) '' Set.range ((↑) : ℤ → ℝ) ⊆ Gᶜ}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty] at hA_top
    exact ENNReal.zero_ne_top hA_top
  obtain ⟨a, ha⟩ := hA_ne
  let x : ℝ := c⁻¹ * a
  let Δ : ℝ := c⁻¹
  have hprog : ∀ k : ℤ, x + (k : ℝ) * Δ ∈ S := by
    intro k
    have hnotG : a + (k : ℝ) ∉ G := ha ⟨(k : ℝ), ⟨k, rfl⟩, rfl⟩
    by_contra hnotS
    apply hnotG
    refine ⟨x + (k : ℝ) * Δ, hnotS, ?_⟩
    dsimp [x, Δ]
    field_simp
  exact ⟨x, by simpa using hprog 0, Δ, inv_pos.mpr hc_pos, hprog⟩

end FiniteComplement

section OptimalityAtOne

/-- If a Lebesgue measurable (`NullMeasurableSet`) subset `S : Set ℝ` intersects every unit
interval `[m, m + 1]` (`m : ℤ`) in a set of full measure `1`, then its complement `Sᶜ` has
Lebesgue measure `0`. -/
theorem volume_compl_eq_zero_of_full_measure_unit_intervals {S : Set ℝ}
    (hSm : NullMeasurableSet S volume)
    (hfull : ∀ m : ℤ, volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) = 1) :
    volume Sᶜ = 0 := by
  have hcov : Sᶜ = ⋃ m : ℤ, (Sᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩, ?_⟩
    rintro ⟨_, hx, _⟩
    exact hx
  rw [hcov]
  refine measure_iUnion_null fun m ↦ ?_
  have hunion :
      (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) ∪ (Sᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) =
        Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hdisj :
      Disjoint (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) (Sᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1 hx1.1
  have hmeas : NullMeasurableSet (Sᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) volume :=
    hSm.compl.inter measurableSet_Icc.nullMeasurableSet
  have hsum :
      volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) +
          volume (Sᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) = 1 := by
    rw [← measure_union₀ hmeas hdisj.aedisjoint, hunion, Real.volume_Icc]; simp
  rw [hfull m] at hsum
  have hsum' : (1 : ENNReal) + volume (Sᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) = 1 + 0 := by
    simpa using hsum
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hsum'

/-- Every Lebesgue measurable (`NullMeasurableSet`) subset `S : Set ℝ` intersecting every unit
interval `[m, m + 1]` (`m : ℤ`) in a set of full measure `1` contains a two-sided infinite
arithmetic progression `twoSidedArithProg x Δ` with `0 < Δ`. -/
theorem exists_twoSidedArithProg_of_full_measure_unit_intervals {S : Set ℝ}
    (hSm : NullMeasurableSet S volume)
    (hfull : ∀ m : ℤ, volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) = 1) :
    ∃ x ∈ S, ∃ Δ : ℝ, 0 < Δ ∧ twoSidedArithProg x Δ ⊆ S := by
  have h0 : volume Sᶜ = 0 := volume_compl_eq_zero_of_full_measure_unit_intervals hSm hfull
  obtain ⟨x, hxS, Δ, hΔ, hprog⟩ :=
    exists_twoSidedArithProg_of_volume_compl_lt_top (by rw [h0]; exact ENNReal.zero_lt_top)
  exact ⟨x, hxS, Δ, hΔ,
    twoSidedArithProg_subset_iff.mpr fun k ↦ by simpa [smul_eq_mul] using hprog k⟩

/-- Optimality of the density threshold at `λ = 1`: no Lebesgue measurable (`NullMeasurableSet`)
subset `S : Set ℝ` satisfies `1 ≤ volume (S ∩ I)` for every unit interval `I` while avoiding
infinite arithmetic progressions. -/
theorem not_exists_unitInterval_avoid_at_one :
    ¬ ∃ S : Set ℝ, NullMeasurableSet S volume ∧
      (∀ I : Set ℝ, IsUnitInterval I → 1 ≤ volume (S ∩ I)) ∧
      ¬ ContainsInfArithProg S := by
  rintro ⟨S, hSm, hge, havoid⟩
  have hfull : ∀ m : ℤ, volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) = 1 := by
    intro m
    have hlo : 1 ≤ volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :=
      hge _ ⟨(m : ℝ), Set.Ioo_subset_Icc_self, Set.Subset.rfl⟩
    have hhi : volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) ≤ 1 := by
      have hsub : S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1) ⊆ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
        Set.inter_subset_right
      simpa using measure_mono (μ := volume) hsub
    exact le_antisymm hhi hlo
  obtain ⟨x, hxS, Δ, hΔ, hprog⟩ :=
    exists_twoSidedArithProg_of_full_measure_unit_intervals hSm hfull
  have hinf : infArithProg x Δ ⊆ S := by
    refine infArithProg_subset_iff.mpr fun n ↦ ?_
    have hmem : x + ((n : ℤ) : ℝ) • Δ ∈ twoSidedArithProg x Δ := ⟨(n : ℤ), rfl⟩
    simpa using hprog hmem
  exact havoid ⟨x, hxS, Δ, hΔ.ne', hinf⟩

end OptimalityAtOne

section Witnesses

/-- Non-degenerate witness for `chlebik_theorem`: `Set.range ((↑) : ℕ → ℝ)` is infinite and
uniformly locally finite. -/
theorem chlebik_theorem_natRange_witness :
    (Set.range ((↑) : ℕ → ℝ)).Infinite ∧
      IsUniformlyLocallyFiniteReal (Set.range ((↑) : ℕ → ℝ)) :=
  ⟨Set.infinite_range_of_injective Nat.cast_injective, isUniformlyLocallyFiniteReal_natRange⟩

/-- Non-degenerate witness for `exists_twoSidedArithProg_of_volume_compl_lt_top`: for
`S = (Set.Icc (0 : ℝ) 1)ᶜ`, the complement `Sᶜ = (Set.Icc (0 : ℝ) 1)ᶜᶜ` has strictly positive
finite Lebesgue measure `1`. -/
theorem exists_twoSidedArithProg_compl_Icc_witness :
    (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1)ᶜᶜ ∧
      volume (Set.Icc (0 : ℝ) 1)ᶜᶜ < ⊤ := by
  rw [compl_compl, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

/-- Non-degenerate witness for `exists_twoSidedArithProg_of_full_measure_unit_intervals`: the
complement of `ℤ` in `ℝ` has nonempty complement, is Lebesgue measurable, and intersects every
integer unit interval `[m, m + 1]` in measure `1`. -/
theorem exists_twoSidedArithProg_compl_intRange_witness :
    (Set.range ((↑) : ℤ → ℝ))ᶜᶜ.Nonempty ∧
      NullMeasurableSet (Set.range ((↑) : ℤ → ℝ))ᶜ volume ∧
      ∀ m : ℤ,
        volume ((Set.range ((↑) : ℤ → ℝ))ᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) = 1 := by
  refine ⟨by rw [compl_compl]; exact ⟨0, 0, Int.cast_zero⟩,
    (Set.countable_range ((↑) : ℤ → ℝ)).measurableSet.compl.nullMeasurableSet, fun m ↦ ?_⟩
  have heq :
      (Set.range ((↑) : ℤ → ℝ))ᶜ ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1) =
        Set.Icc (m : ℝ) ((m : ℝ) + 1) \ Set.range ((↑) : ℤ → ℝ) := by
    ext x; simp [and_comm]
  rw [heq, measure_sdiff_null ((Set.countable_range ((↑) : ℤ → ℝ)).measure_zero volume),
    Real.volume_Icc]
  simp

end Witnesses

end Papers.arxiv_2205_04786
