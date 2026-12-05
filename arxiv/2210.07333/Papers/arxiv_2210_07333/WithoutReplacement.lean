module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2210_07333.SmoothMin
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling Without Replacement: Hoeffding's Comparison, Lemma 2.5, and Devanur–Hayes

This module proves the sampling-without-replacement concentration tools required for both the
random-order algorithm (§2.1) and the random-order lower bound (§3) of Hajiaghayi, Khani,
Panigrahi, and Springer (`arXiv:2210.07333`):

- **Hoeffding's Theorem 4 (1963)**: for any convex function `f : ℝ → ℝ`, the expectation of
  `f (∑ j ∈ S, y j)` over a uniform `r`-subset `S ⊆ Fin m` (sampling without replacement) is at
  most the expectation of `f (∑ t : Fin r, y (s t))` over uniform `s : Fin r → Fin m` (sampling
  with replacement).
- **Permutation-to-subset bridges**: exact correspondence between prefix/suffix subsets of a
  uniform random permutation `π : Equiv.Perm (Fin m)` and uniform `r`-subsets
  `Finset.powersetCard r Finset.univ`, together with conditional expectation given a prefix.
- **Lemma 2.5 (`lem:hoeff`, `main.tex:393-396`)**: expected inner product lower bound for
  sampling without replacement against any simplex vector `Z` depending only on the prefix.
- **Lemma 3.2 (`lem:dh`, Devanur–Hayes 2009 Lemma 3, `main.tex:461-467`)**: Bernstein-type
  two-sided concentration inequality for sums over a uniform random subset of size `ε m`, proved
  unconditionally under standard Lean axioms via Hoeffding's Theorem 4 and an elementary
  exponential moment bound.

## Main results

- `Papers.arxiv_2210_07333.avg_powersetCard_le_avg_pi_of_convexOn`: Hoeffding (1963) Theorem 4.
- `Papers.arxiv_2210_07333.withoutReplacement_inner_ge`: Lemma 2.5 (`lem:hoeff`).
- `Papers.arxiv_2210_07333.devanur_hayes_concentration` and
  `Papers.arxiv_2210_07333.devanur_hayes_concentration_perm`: Lemma 3.2 (`lem:dh`).
-/

public section

namespace Papers.arxiv_2210_07333

open Finset

/-! ### Hoeffding (1963) Theorem 4: Convex Comparison of Sampling Without vs. With Replacement -/

/-- For any two equal-sized subsets `A, A'` of `Fin m`, there is a permutation mapping `A`
to `A'`. -/
private theorem exists_perm_map_eq {m : ℕ} {A A' : Finset (Fin m)} (hcard : A.card = A'.card) :
    ∃ e : Equiv.Perm (Fin m), A.map e.toEmbedding = A' := by
  have hcardC : Aᶜ.card = A'ᶜ.card := by
    simp [Finset.card_compl, hcard]
  have e1 : { x : Fin m // x ∈ A } ≃ { x : Fin m // x ∈ A' } :=
    Fintype.equivOfCardEq (by simp [hcard])
  have e2 : { x : Fin m // x ∉ A } ≃ { x : Fin m // x ∉ A' } :=
    Fintype.equivOfCardEq (by
      have hc1 : Fintype.card { x : Fin m // x ∉ A } = Aᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe Aᶜ
      have hc2 : Fintype.card { x : Fin m // x ∉ A' } = A'ᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe A'ᶜ
      rw [hc1, hc2, hcardC])
  let e : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ A')))
  refine ⟨e, ?_⟩
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have : e a = (e1 ⟨a, ha⟩).val := by
      simp [e, Equiv.sumCompl_symm_apply_of_pos ha]
    rw [this]
    exact (e1 ⟨a, ha⟩).property
  · intro hx
    refine ⟨(e1.symm ⟨x, hx⟩).val, (e1.symm ⟨x, hx⟩).property, ?_⟩
    have ha : (e1.symm ⟨x, hx⟩).val ∈ A := (e1.symm ⟨x, hx⟩).property
    have : e (e1.symm ⟨x, hx⟩).val = (e1 (e1.symm ⟨x, hx⟩)).val := by
      simp [e, Equiv.sumCompl_symm_apply_of_pos ha]
    rw [this]
    simp

/-- Counting the number of `r`-subsets of `Fin m` that contain a given subset `U`. -/
private theorem card_powersetCard_superset {m r : ℕ} (U : Finset (Fin m)) (hU : U.card ≤ r) :
    ((Finset.powersetCard r (Finset.univ : Finset (Fin m))).filter (fun A ↦ U ⊆ A)).card =
      (m - U.card).choose (r - U.card) := by
  have hbij : ((Finset.powersetCard r (Finset.univ : Finset (Fin m))).filter (fun A ↦ U ⊆ A)).card =
      (Finset.powersetCard (r - U.card) (Finset.univ \ U)).card := by
    refine Finset.card_bij (fun A _ ↦ A \ U) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hA.2, hA.1]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
    · intro B hB
      simp only [Finset.mem_powersetCard] at hB
      have hdisj : Disjoint B U :=
        Disjoint.mono_left hB.1 disjoint_sdiff_self_left
      refine ⟨B ∪ U, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hB.2]
        omega
      · exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
  simp

/-- **Hoeffding (1963) Theorem 4**: for any convex function `f : ℝ → ℝ`, `r ≤ m`, and values
`y : Fin m → ℝ`, the average of `f (∑ j ∈ A, y j)` over uniform `r`-subsets `A ⊆ Fin m` is at
most the average of `f (∑ t : Fin r, y (s t))` over uniform tuples `s : Fin r → Fin m`. -/
theorem avg_powersetCard_le_avg_pi_of_convexOn {m r : ℕ} (hr : r ≤ m) (y : Fin m → ℝ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ((m.choose r : ℝ))⁻¹ *
        ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), f (∑ j ∈ A, y j) ≤
      ((m : ℝ) ^ r)⁻¹ * ∑ s : Fin r → Fin m, f (∑ t : Fin r, y (s t)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  have hmpos : 0 < m := lt_of_lt_of_le hrpos hr
  let U : (Fin r → Fin m) → Finset (Fin m) := fun s ↦ Finset.univ.image s
  have hUcard : ∀ s : Fin r → Fin m, (U s).card ≤ r := fun s ↦ by
    calc (U s).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  let w : Finset (Fin m) → (Fin r → Fin m) → ℝ := fun A s ↦
    if U s ⊆ A then
      ((m : ℝ) ^ r * ((m - (U s).card).choose (r - (U s).card) : ℝ))⁻¹
    else 0
  have hw_nonneg : ∀ A s, 0 ≤ w A s := by
    intro A s
    dsimp [w]
    split_ifs <;> positivity
  -- Row sum over `A` equals `m^(-r)` for every sequence `s`.
  have hrow : ∀ s : Fin r → Fin m,
      ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), w A s = ((m : ℝ) ^ r)⁻¹ := by
    intro s
    dsimp [w]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_superset (U s) (hUcard s)]
    have hch_pos : 0 < (m - (U s).card).choose (r - (U s).card) :=
      Nat.choose_pos (by have := hUcard s; omega)
    have hch_ne : ((m - (U s).card).choose (r - (U s).card) : ℝ) ≠ 0 := by positivity
    have hmr_ne : (m : ℝ) ^ r ≠ 0 := by positivity
    field_simp
  -- Symmetry: `∑ s, w A s` is constant across all `r`-subsets `A`.
  have hcol_eq : ∀ {A A' : Finset (Fin m)},
      A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)) →
      A' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)) →
      ∑ s : Fin r → Fin m, w A s = ∑ s : Fin r → Fin m, w A' s := by
    intro A A' hA hA'
    have hcard : A.card = A'.card := by
      rw [(Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hA').2]
    obtain ⟨e, he⟩ := exists_perm_map_eq hcard
    let φ : Equiv.Perm (Fin r → Fin m) := Equiv.arrowCongr (Equiv.refl (Fin r)) e
    rw [← Equiv.sum_comp φ (fun s ↦ w A' s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hUφ : U (φ s) = (U s).map e.toEmbedding := by
      ext x
      simp only [U, φ, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.arrowCongr_apply, Equiv.refl_symm]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨s t, ⟨t, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, rfl⟩
    have hsub : U (φ s) ⊆ A' ↔ U s ⊆ A := by
      rw [hUφ, ← he]
      exact Finset.map_subset_map
    have hcardU : (U (φ s)).card = (U s).card := by
      rw [hUφ, Finset.card_map]
    dsimp [w]
    simp [hsub, hcardU]
  -- Evaluate the common column sum `W = (m.choose r)⁻¹`.
  have hcol : ∀ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
      ∑ s : Fin r → Fin m, w A s = ((m.choose r : ℝ))⁻¹ := by
    intro A hA
    have htot : ∑ B ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        ∑ s : Fin r → Fin m, w B s = 1 := by
      rw [Finset.sum_comm]
      simp_rw [hrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      have hmr_ne : (m : ℝ) ^ r ≠ 0 := by positivity
      push_cast
      exact mul_inv_cancel₀ hmr_ne
    have hsame : ∑ B ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        ∑ s : Fin r → Fin m, w B s =
        (m.choose r : ℝ) * ∑ s : Fin r → Fin m, w A s := by
      calc ∑ B ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
            ∑ s : Fin r → Fin m, w B s
          = ∑ _B ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
            ∑ s : Fin r → Fin m, w A s :=
            Finset.sum_congr rfl fun B hB ↦ hcol_eq hB hA
        _ = (m.choose r : ℝ) * ∑ s : Fin r → Fin m, w A s := by
            simp [Finset.card_powersetCard]
    have hch_ne : (m.choose r : ℝ) ≠ 0 := by
      have : 0 < m.choose r := Nat.choose_pos hr
      positivity
    rw [hsame] at htot
    exact eq_inv_of_mul_eq_one_right htot
  -- Symmetry within a fixed `A`: expected multiplicity of each `a ∈ A` equals `1`.
  have hmult : ∀ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
      ∀ a ∈ A, ∑ s : Fin r → Fin m,
        w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = a)).card : ℝ) =
        ((m.choose r : ℝ))⁻¹ := by
    intro A hA a ha
    have hcardA : A.card = r := (Finset.mem_powersetCard.mp hA).2
    have hpair : ∀ b ∈ A,
        ∑ s : Fin r → Fin m, w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = b)).card : ℝ) =
        ∑ s : Fin r → Fin m, w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = a)).card : ℝ) := by
      intro b hb
      let τ : Equiv.Perm (Fin m) := Equiv.swap a b
      let φ : Equiv.Perm (Fin r → Fin m) := Equiv.arrowCongr (Equiv.refl (Fin r)) τ
      rw [← Equiv.sum_comp φ]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hUφ : U (φ s) = (U s).map τ.toEmbedding := by
        ext x
        simp only [U, φ, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding, Equiv.arrowCongr_apply, Equiv.refl_symm]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨s t, ⟨t, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
      have hAmap : A.map τ.toEmbedding = A := by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases hya : y = a
          · subst hya; simpa [τ] using hb
          · by_cases hyb : y = b
            · subst hyb; simpa [τ] using ha
            · simpa [τ, Equiv.swap_apply_of_ne_of_ne hya hyb] using hy
        · intro hx
          refine ⟨τ x, ?_, Equiv.swap_apply_self a b x⟩
          by_cases hxa : x = a
          · subst hxa; simpa [τ] using hb
          · by_cases hxb : x = b
            · subst hxb; simpa [τ] using ha
            · simpa [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb] using hx
      have hsub : U (φ s) ⊆ A ↔ U s ⊆ A := by
        conv_lhs => rw [hUφ, ← hAmap]
        exact Finset.map_subset_map
      have hcardU : (U (φ s)).card = (U s).card := by rw [hUφ, Finset.card_map]
      have hw_eq : w A (φ s) = w A s := by
        dsimp [w]
        simp [hsub, hcardU]
      have hfilt : Finset.univ.filter (fun t : Fin r ↦ φ s t = b) =
          Finset.univ.filter (fun t : Fin r ↦ s t = a) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, Equiv.arrowCongr_apply,
          Equiv.refl_symm, τ]
        constructor
        · intro h
          have := congrArg (Equiv.swap a b) h
          simpa using this
        · intro h
          simp [h]
      rw [hw_eq, hfilt]
    have hsumA : ∑ b ∈ A, ∑ s : Fin r → Fin m,
        w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = b)).card : ℝ) =
        (r : ℝ) * ((m.choose r : ℝ))⁻¹ := by
      rw [Finset.sum_comm]
      have hinner : ∀ s : Fin r → Fin m,
          ∑ b ∈ A, w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = b)).card : ℝ) =
          w A s * (r : ℝ) := by
        intro s
        rw [← Finset.mul_sum]
        by_cases hs : U s ⊆ A
        · congr 1
          have hpart : ∑ b ∈ A, (Finset.univ.filter (fun t : Fin r ↦ s t = b)).card = r := by
            have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin r)))
              (t := A) (g := s)
            have hfilt_univ : Finset.univ.filter (fun t : Fin r ↦ s t ∈ A) = Finset.univ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact hs (Finset.mem_image_of_mem s (Finset.mem_univ t))
            rw [hfilt_univ] at this
            simpa using this
          exact_mod_cast hpart
        · have hw0 : w A s = 0 := by simp [w, hs]
          simp [hw0]
      simp_rw [hinner]
      rw [← Finset.sum_mul, hcol A hA, mul_comm]
    have hconst : ∑ b ∈ A, ∑ s : Fin r → Fin m,
        w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = b)).card : ℝ) =
        (r : ℝ) * ∑ s : Fin r → Fin m,
          w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = a)).card : ℝ) := by
      calc ∑ b ∈ A, ∑ s : Fin r → Fin m,
            w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = b)).card : ℝ)
          = ∑ _b ∈ A, ∑ s : Fin r → Fin m,
            w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = a)).card : ℝ) :=
            Finset.sum_congr rfl fun b hb ↦ hpair b hb
        _ = (r : ℝ) * ∑ s : Fin r → Fin m,
            w A s * ((Finset.univ.filter (fun t : Fin r ↦ s t = a)).card : ℝ) := by
            simp [hcardA]
    have hrne : (r : ℝ) ≠ 0 := by positivity
    rw [hconst] at hsumA
    exact mul_left_cancel₀ hrne hsumA
  -- Apply finite Jensen's inequality for each `A ∈ powersetCard r univ`.
  have hjensen : ∀ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
      ((m.choose r : ℝ))⁻¹ * f (∑ j ∈ A, y j) ≤
        ∑ s : Fin r → Fin m, w A s * f (∑ t : Fin r, y (s t)) := by
    intro A hA
    have hch_pos : (0 : ℝ) < (m.choose r : ℝ) := by
      have : 0 < m.choose r := Nat.choose_pos hr
      positivity
    let p : (Fin r → Fin m) → ℝ := fun s ↦ (m.choose r : ℝ) * w A s
    have hp_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin r → Fin m)), 0 ≤ p s :=
      fun s _ ↦ mul_nonneg hch_pos.le (hw_nonneg A s)
    have hp_sum : ∑ s : Fin r → Fin m, p s = 1 := by
      dsimp [p]
      rw [← Finset.mul_sum, hcol A hA, mul_inv_cancel₀ hch_pos.ne']
    have hmean : ∑ s : Fin r → Fin m, p s • (∑ t : Fin r, y (s t)) = ∑ j ∈ A, y j := by
      have hdecomp : ∀ s : Fin r → Fin m,
          p s * (∑ t : Fin r, y (s t)) =
            ∑ j ∈ A, (p s * ((Finset.univ.filter (fun t : Fin r ↦ s t = j)).card : ℝ)) * y j := by
        intro s
        by_cases hs : U s ⊆ A
        · rw [Finset.mul_sum]
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Fin r))) (t := A) (g := s)
            (fun t _ ↦ hs (Finset.mem_image_of_mem s (Finset.mem_univ t)))
            (fun t ↦ p s * y (s t))
          rw [← hfib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ s t = j), p s * y (s t) =
              ∑ _t ∈ Finset.univ.filter (fun t : Fin r ↦ s t = j), p s * y j :=
            Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          ring
        · have hp0 : p s = 0 := by simp [p, w, hs]
          simp [hp0]
      simp only [smul_eq_mul]
      simp_rw [hdecomp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_mul]
      have hcoef : ∑ s : Fin r → Fin m,
          p s * ((Finset.univ.filter (fun t : Fin r ↦ s t = j)).card : ℝ) = 1 := by
        dsimp [p]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, hmult A hA j hj, mul_inv_cancel₀ hch_pos.ne']
      rw [hcoef, one_mul]
    have hconv := hf.map_sum_le (t := Finset.univ) (p := fun s ↦ ∑ t : Fin r, y (s t))
      hp_nonneg hp_sum (fun _ _ ↦ Set.mem_univ _)
    rw [hmean] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (inv_nonneg.mpr hch_pos.le)
    refine hmul.trans_eq ?_
    simp only [smul_eq_mul, p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    field_simp [hch_pos.ne']
  -- Sum over all `A ∈ powersetCard r univ` and exchange sums.
  calc ((m.choose r : ℝ))⁻¹ *
        ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), f (∑ j ∈ A, y j)
      = ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        ((m.choose r : ℝ))⁻¹ * f (∑ j ∈ A, y j) := Finset.mul_sum _ _ _
    _ ≤ ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        ∑ s : Fin r → Fin m, w A s * f (∑ t : Fin r, y (s t)) :=
        Finset.sum_le_sum fun A hA ↦ hjensen A hA
    _ = ∑ s : Fin r → Fin m,
        (∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), w A s) *
          f (∑ t : Fin r, y (s t)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = ((m : ℝ) ^ r)⁻¹ * ∑ s : Fin r → Fin m, f (∑ t : Fin r, y (s t)) := by
        simp_rw [hrow]
        rw [← Finset.mul_sum]

/-! ### Permutation-to-Subset Bridges -/

/-- The subset of the first `r` items selected by permutation `π`. -/
def permPrefixSet {m : ℕ} (π : Equiv.Perm (Fin m)) (r : ℕ) (hr : r ≤ m) : Finset (Fin m) :=
  Finset.univ.image (fun t : Fin r ↦ π ⟨t.val, Nat.lt_of_lt_of_le t.isLt hr⟩)

/-- The subset of the remaining `m - r` items after the first `r` items of permutation `π`. -/
def permSuffixSet {m : ℕ} (π : Equiv.Perm (Fin m)) (r : ℕ) (hr : r ≤ m) : Finset (Fin m) :=
  Finset.univ \ permPrefixSet π r hr

theorem card_permPrefixSet {m : ℕ} (π : Equiv.Perm (Fin m)) (r : ℕ) (hr : r ≤ m) :
    (permPrefixSet π r hr).card = r := by
  unfold permPrefixSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have := π.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)

theorem card_permSuffixSet {m : ℕ} (π : Equiv.Perm (Fin m)) (r : ℕ) (hr : r ≤ m) :
    (permSuffixSet π r hr).card = m - r := by
  unfold permSuffixSet
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_permPrefixSet]
  simp

theorem mem_permPrefixSet_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (r : ℕ) (hr : r ≤ m)
    (j : Fin m) :
    j ∈ permPrefixSet π r hr ↔ (π.symm j).val < r := by
  unfold permPrefixSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro hlt
    refine ⟨⟨(π.symm j).val, hlt⟩, ?_⟩
    simp

/-- Averaging any function of `permPrefixSet π r hr` over all permutations equals averaging over
all `r`-subsets `Finset.powersetCard r Finset.univ`. -/
theorem avg_perm_permPrefixSet {m r : ℕ} (hr : r ≤ m) (g : Finset (Fin m) → ℝ) :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), g (permPrefixSet π r hr) =
      ((m.choose r : ℝ))⁻¹ *
        ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), g A := by
  have hfib_eq : ∀ {A A' : Finset (Fin m)},
      A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)) →
      A' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)) →
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ permPrefixSet π r hr = A)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ permPrefixSet π r hr = A')).card := by
    intro A A' hA hA'
    have hcard : A.card = A'.card := by
      rw [(Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hA').2]
    obtain ⟨e, he⟩ := exists_perm_map_eq hcard
    refine Finset.card_bij (fun π _ ↦ e * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [← he, ← hπ]
      ext x
      simp only [permPrefixSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨π ⟨t.val, _⟩, ⟨t, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π' hπ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      refine ⟨e⁻¹ * π', ?_, mul_inv_cancel_left e π'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : (permPrefixSet (e⁻¹ * π') r hr).map e.toEmbedding = A' := by
        rw [← hπ']
        ext x
        simp only [permPrefixSet, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
          exact ⟨t, by simp⟩
        · rintro ⟨t, rfl⟩
          exact ⟨(e⁻¹ * π') ⟨t.val, _⟩, ⟨t, rfl⟩, by simp⟩
      ext x
      have hx : e x ∈ (permPrefixSet (e⁻¹ * π') r hr).map e.toEmbedding ↔
          e x ∈ A.map e.toEmbedding := by
        rw [hmap, he]
      simpa using hx
  have hmem : ∀ π : Equiv.Perm (Fin m),
      permPrefixSet π r hr ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)) := fun π ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_permPrefixSet π r hr⟩
  have hne : (Finset.powersetCard r (Finset.univ : Finset (Fin m))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 := congrArg Finset.card hemp
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Finset.card_empty] at h0
    exact (Nat.choose_pos hr).ne' h0
  obtain ⟨A₀, hA₀⟩ := hne
  let c := (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ permPrefixSet π r hr = A₀)).card
  have hfib_all : ∀ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ permPrefixSet π r hr = A)).card = c :=
    fun A hA ↦ hfib_eq hA hA₀
  have hsum_card : (Fintype.card (Equiv.Perm (Fin m))) = m.choose r * c := by
    have hpart := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := Finset.powersetCard r (Finset.univ : Finset (Fin m)))
      (g := fun π ↦ permPrefixSet π r hr)
    have hfilt_univ : Finset.univ.filter
        (fun π : Equiv.Perm (Fin m) ↦
          permPrefixSet π r hr ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m))) =
        Finset.univ := by
      ext π
      simp [card_permPrefixSet π r hr]
    rw [hfilt_univ, Finset.card_univ] at hpart
    rw [← hpart]
    calc ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
          (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ permPrefixSet π r hr = A)).card
        = ∑ _A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), c :=
          Finset.sum_congr rfl fun A hA ↦ hfib_all A hA
      _ = m.choose r * c := by simp [Finset.card_powersetCard]
  have hsum_g : ∑ π : Equiv.Perm (Fin m), g (permPrefixSet π r hr) =
      (c : ℝ) * ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), g A := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := Finset.powersetCard r (Finset.univ : Finset (Fin m)))
      (g := fun π ↦ permPrefixSet π r hr) (fun π _ ↦ hmem π)
      (fun π ↦ g (permPrefixSet π r hr)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hcongr : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ permPrefixSet π r hr = A),
        g (permPrefixSet π r hr) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ permPrefixSet π r hr = A), g A :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_all A hA]
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
  have hch_pos : 0 < m.choose r := Nat.choose_pos hr
  have hc_pos : 0 < c := by
    by_contra hc0
    have : c = 0 := by omega
    rw [this, mul_zero] at hsum_card
    omega
  rw [hsum_g, hsum_card]
  push_cast
  have hc_ne : (c : ℝ) ≠ 0 := by positivity
  have hch_ne : (m.choose r : ℝ) ≠ 0 := by positivity
  field_simp

/-- Averaging any function of `permSuffixSet π r hr` over all permutations equals averaging over
all `(m - r)`-subsets `Finset.powersetCard (m - r) Finset.univ`. -/
theorem avg_perm_permSuffixSet {m r : ℕ} (hr : r ≤ m) (g : Finset (Fin m) → ℝ) :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), g (permSuffixSet π r hr) =
      ((m.choose (m - r) : ℝ))⁻¹ *
        ∑ A ∈ Finset.powersetCard (m - r) (Finset.univ : Finset (Fin m)), g A := by
  have h1 := avg_perm_permPrefixSet hr (fun B ↦ g (Finset.univ \ B))
  have hch : m.choose (m - r) = m.choose r := Nat.choose_symm hr
  rw [hch]
  refine h1.trans ?_
  congr 1
  refine Finset.sum_bij (fun B _ ↦ Finset.univ \ B) ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_powersetCard] at hB ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B)]
    simp [hB.2]
  · intro B₁ _ B₂ _ heq
    have h1' : Finset.univ \ (Finset.univ \ B₁) = B₁ := by simp
    have h2' : Finset.univ \ (Finset.univ \ B₂) = B₂ := by simp
    rw [← h1', ← h2', heq]
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    refine ⟨Finset.univ \ A, ?_, by simp⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp only [Finset.card_univ, Fintype.card_fin, hA.2]
    omega
  · intro _ _; rfl

/-- Conditional expectation identity for sampling without replacement: if `Z π` depends only on
the first `k` coordinates `(π 0, …, π (k - 1))`, then averaging `⟨y (π k), Z π⟩` over all
permutations equals averaging `⟨(m - k)⁻¹ • ∑ j ∈ permSuffixSet π k, y j, Z π⟩`. -/
theorem avg_perm_inner_eq_suffix_mean {m n : ℕ} (y : Fin m → Fin n → ℝ) (k : Fin m)
    (Z : Equiv.Perm (Fin m) → Fin n → ℝ)
    (hZ_dep : ∀ π σ : Equiv.Perm (Fin m),
      (∀ t : Fin m, t.val < k.val → π t = σ t) → Z π = Z σ) :
    ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i =
      ∑ π : Equiv.Perm (Fin m),
        ∑ i : Fin n,
          (((m - k.val : ℕ) : ℝ)⁻¹ * ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i) * Z π i := by
  have hmk : 0 < m - k.val := by omega
  have hmk_ne : ((m - k.val : ℕ) : ℝ) ≠ 0 := by positivity
  -- Average over all swaps between position `k` and positions `t ≥ k`.
  let T : Finset (Fin m) := Finset.univ.filter (fun t : Fin m ↦ k.val ≤ t.val)
  have hTcard : T.card = m - k.val := by
    have hbij : T.card = (Finset.Ico k.val m).card := by
      refine Finset.card_bij (fun t _ ↦ t.val) ?_ ?_ ?_
      · intro t ht
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ico.mpr ⟨ht, t.isLt⟩
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro a ha
        obtain ⟨hka, ham⟩ := Finset.mem_Ico.mp ha
        exact ⟨⟨a, ham⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hswap : ∀ t ∈ T,
      ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i =
      ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π t) i * Z π i := by
    intro t ht
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    let σ : Equiv.Perm (Fin m) := Equiv.swap k t
    rw [← Equiv.sum_comp (Equiv.mulRight σ)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hZeq : Z (π * σ) = Z π := by
      apply hZ_dep
      intro s hs
      have hsk : s ≠ k := fun h ↦ by subst h; omega
      have hst : s ≠ t := fun h ↦ by subst h; omega
      simp [σ, Equiv.swap_apply_of_ne_of_ne hsk hst]
    have hpk : (π * σ) k = π t := by
      simp [σ]
    change ∑ i : Fin n, y ((π * σ) k) i * Z (π * σ) i = ∑ i : Fin n, y (π t) i * Z π i
    rw [hZeq, hpk]
  have hsumT : ((m - k.val : ℕ) : ℝ) *
      ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i =
      ∑ π : Equiv.Perm (Fin m),
        ∑ i : Fin n, (∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i) * Z π i := by
    calc ((m - k.val : ℕ) : ℝ) *
          ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i
        = ∑ _t ∈ T, ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i := by
          rw [Finset.sum_const, nsmul_eq_mul, hTcard]
      _ = ∑ t ∈ T, ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π t) i * Z π i :=
          Finset.sum_congr rfl fun t ht ↦ hswap t ht
      _ = ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, (∑ t ∈ T, y (π t) i) * Z π i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ π : Equiv.Perm (Fin m),
            ∑ i : Fin n, (∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i) * Z π i := by
          refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          refine Finset.sum_bij (fun t _ ↦ π t) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [permSuffixSet, Finset.mem_sdiff, mem_permPrefixSet_iff]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [Equiv.symm_apply_apply, not_lt]
            exact ht
          · intro t₁ _ t₂ _ h; exact π.injective h
          · intro j hj
            rw [permSuffixSet, Finset.mem_sdiff, mem_permPrefixSet_iff] at hj
            refine ⟨π.symm j, ?_, Equiv.apply_symm_apply π j⟩
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            exact not_lt.mp hj.2
          · intro _ _; rfl
  have hres := congrArg (fun x ↦ (((m - k.val : ℕ) : ℝ)⁻¹) * x) hsumT
  rw [inv_mul_cancel_left₀ hmk_ne] at hres
  rw [hres, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Lemma 2.5 (`lem:hoeff`, `main.tex:393-396`) -/

/-- Convexity of `x ↦ exp (a * x + b)` on `ℝ` for any constants `a, b : ℝ`. -/
private theorem convexOn_exp_affine (a b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (a * x + b)) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  have hlin : a * (p • x + q • y) + b = p • (a * x + b) + q • (a * y + b) := by
    simp only [smul_eq_mul]
    calc a * (p * x + q * y) + b
        = a * (p * x + q * y) + (p + q) * b := by rw [hpq, one_mul]
      _ = p * (a * x + b) + q * (a * y + b) := by ring
  dsimp only
  rw [hlin]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq

/-- Elementary inequality `1 - e^{-ε} ≥ ε e^{-ε}` for all `ε : ℝ`. -/
private theorem mul_exp_neg_le_one_sub_exp_neg (ε : ℝ) :
    ε * Real.exp (-ε) ≤ 1 - Real.exp (-ε) := by
  have h := Real.add_one_le_exp ε
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-ε)).le
  have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hexp, add_mul, one_mul] at hmul
  linarith

/-- Convexity chord bound for `y ∈ [0, 1]`: `exp (-ε * y) ≤ 1 - (1 - exp (-ε)) * y`. -/
private theorem exp_neg_mul_le_chord {ε y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-ε * y) ≤ 1 - (1 - Real.exp (-ε)) * y := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-ε))
    (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have heq : y * (-ε) = -ε * y := by ring
  rw [heq] at h
  linarith

/-- **Lemma 2.5** (`lem:hoeff`, `main.tex:393-396`): for `y : Fin m → Fin n → ℝ` with values in
`[0, 1]`, any 0-indexed step `k : Fin m` (representing the `(k + 1)`-th sample without
replacement), any simplex vector `Z π ∈ Δⁿ` depending only on the first `k` samples, and any
`ε > 0`,
`𝔼 ⟨Y^k, Z⟩ ≥ e^{-ε} min_i 𝔼[Y^k_i] - (ln n) / (ε (m - k))`. -/
theorem withoutReplacement_inner_ge {m n : ℕ} [NeZero n]
    (y : Fin m → Fin n → ℝ) (hy : ∀ j i, y j i ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin m) (Z : Equiv.Perm (Fin m) → Fin n → ℝ)
    (hZ_nonneg : ∀ π i, 0 ≤ Z π i) (hZ_sum : ∀ π, ∑ i : Fin n, Z π i = 1)
    (hZ_dep : ∀ π σ : Equiv.Perm (Fin m),
      (∀ t : Fin m, t.val < k.val → π t = σ t) → Z π = Z σ)
    {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-ε) * Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, y j i) -
        Real.log n / (ε * ((m - k.val : ℕ) : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i := by
  set r : ℕ := m - k.val
  have hr_pos : 0 < r := by omega
  have hr_le : r ≤ m := Nat.sub_le m k.val
  have hm_pos : 0 < m := lt_of_lt_of_le hr_pos hr_le
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  let μ : Fin n → ℝ := fun i ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, y j i
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun j _ ↦ (hy j i).1)
  -- Step 1: Reduce `𝔼 ⟨Y^k, Z⟩` via conditional expectation to `r⁻¹ * 𝔼[min_i ∑_{j ∈ S} y_j i]`.
  have hstep1 : (r : ℝ)⁻¹ * (((m.choose r : ℝ))⁻¹ *
      ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j ∈ A, y j i)) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i := by
    rw [avg_perm_inner_eq_suffix_mean y k Z hZ_dep]
    have hpt : ∀ π : Equiv.Perm (Fin m),
        (r : ℝ)⁻¹ * Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin n ↦ ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i) ≤
        ∑ i : Fin n, ((r : ℝ)⁻¹ * ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i) * Z π i := by
      intro π
      set mπ := Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i)
      calc (r : ℝ)⁻¹ * mπ
          = ((r : ℝ)⁻¹ * mπ) * ∑ i : Fin n, Z π i := by rw [hZ_sum π, mul_one]
        _ = ∑ i : Fin n, ((r : ℝ)⁻¹ * mπ) * Z π i := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin n,
              ((r : ℝ)⁻¹ * ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i) * Z π i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Finset.inf'_le (fun i ↦ ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i)
                  (Finset.mem_univ i))
                (inv_nonneg.mpr (Nat.cast_nonneg r)))
              (hZ_nonneg π i)
    have havg : (r : ℝ)⁻¹ * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m),
            Finset.univ.inf' Finset.univ_nonempty
              (fun i : Fin n ↦ ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i)) ≤
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m),
            ∑ i : Fin n, ((r : ℝ)⁻¹ * ∑ j ∈ permSuffixSet π k.val k.isLt.le, y j i) * Z π i := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun π _ ↦ hpt π
    rw [avg_perm_permSuffixSet k.isLt.le
      (fun A ↦ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j ∈ A, y j i))] at havg
    exact havg
  -- Step 2: Bound `𝔼[min_i ∑_{j ∈ A} y_j i]` from below using `smoothMin` + Jensen + Hoeffding.
  have hch_pos : (0 : ℝ) < (m.choose r : ℝ) := by
    have : 0 < m.choose r := Nat.choose_pos hr_le
    positivity
  let Sset := Finset.powersetCard r (Finset.univ : Finset (Fin m))
  have hS_card : (Sset.card : ℝ) = (m.choose r : ℝ) := by
    simp [Sset, Finset.card_powersetCard]
  -- Convexity of `t ↦ -(1 / ε) * Real.log t` on `(0, ∞)`.
  have hconv_neglog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -(1 / ε) * Real.log t) := by
    have hneg : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
      strictConcaveOn_log_Ioi.concaveOn.neg
    have hsmul := hneg.smul (show 0 ≤ 1 / ε by positivity)
    convert hsmul using 1
    ext t
    simp only [smul_eq_mul]
    ring
  -- For each coordinate `i`, Hoeffding Theorem 4 bounds `𝔼_A [exp (-ε * ∑_{j ∈ A} y_j i)]`.
  have hhoeff_i : ∀ i : Fin n,
      ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, Real.exp (-ε * ∑ j ∈ A, y j i) ≤
        Real.exp (-ε * (Real.exp (-ε) * (r : ℝ) * μ i)) := by
    intro i
    have hconv_exp : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (-ε * x)) := by
      simpa using convexOn_exp_affine (-ε) 0
    have hH := avg_powersetCard_le_avg_pi_of_convexOn hr_le (fun j ↦ y j i) hconv_exp
    have hpi : ((m : ℝ) ^ r)⁻¹ * ∑ s : Fin r → Fin m, Real.exp (-ε * ∑ t : Fin r, y (s t) i) =
        ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-ε * y j i)) ^ r := by
      have hprod : ∑ s : Fin r → Fin m, Real.exp (-ε * ∑ t : Fin r, y (s t) i) =
          (∑ j : Fin m, Real.exp (-ε * y j i)) ^ r := by
        calc ∑ s : Fin r → Fin m, Real.exp (-ε * ∑ t : Fin r, y (s t) i)
            = ∑ s : Fin r → Fin m, ∏ t : Fin r, Real.exp (-ε * y (s t) i) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum, Real.exp_sum]
          _ = ∏ _t : Fin r, ∑ j : Fin m, Real.exp (-ε * y j i) :=
              (Fintype.prod_sum (fun (_ : Fin r) (j : Fin m) ↦ Real.exp (-ε * y j i))).symm
          _ = (∑ j : Fin m, Real.exp (-ε * y j i)) ^ r := by simp
      rw [hprod, mul_pow, inv_pow]
    have hbase : (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-ε * y j i) ≤
        Real.exp (-ε * (Real.exp (-ε) * μ i)) := by
      have h1 : (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-ε * y j i) ≤
          1 - (1 - Real.exp (-ε)) * μ i := by
        calc (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-ε * y j i)
            ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, (1 - (1 - Real.exp (-ε)) * y j i) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ exp_neg_mul_le_chord (hy j i))
                (inv_nonneg.mpr (Nat.cast_nonneg m))
          _ = (m : ℝ)⁻¹ * ((m : ℝ) - (1 - Real.exp (-ε)) * ∑ j : Fin m, y j i) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          _ = 1 - (1 - Real.exp (-ε)) * μ i := by
              dsimp [μ]
              field_simp [hm_ne]
      have h2 : 1 - (1 - Real.exp (-ε)) * μ i ≤ Real.exp (-(1 - Real.exp (-ε)) * μ i) := by
        have := Real.add_one_le_exp (-(1 - Real.exp (-ε)) * μ i)
        linarith
      have h3 : Real.exp (-(1 - Real.exp (-ε)) * μ i) ≤
          Real.exp (-ε * (Real.exp (-ε) * μ i)) := by
        apply Real.exp_le_exp.mpr
        have hcmp := mul_exp_neg_le_one_sub_exp_neg ε
        nlinarith [hμ_nonneg i]
      exact (h1.trans h2).trans h3
    have hbase_nonneg : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-ε * y j i) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
    calc ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, Real.exp (-ε * ∑ j ∈ A, y j i)
        ≤ ((m : ℝ) ^ r)⁻¹ * ∑ s : Fin r → Fin m, Real.exp (-ε * ∑ t : Fin r, y (s t) i) := hH
      _ = ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-ε * y j i)) ^ r := hpi
      _ ≤ (Real.exp (-ε * (Real.exp (-ε) * μ i))) ^ r :=
          pow_le_pow_left₀ hbase_nonneg hbase r
      _ = Real.exp (-ε * (Real.exp (-ε) * (r : ℝ) * μ i)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  -- Combine Jensen for `-(1/ε) log` with `hhoeff_i` and Lemma 2.3(a).
  have hstep2 : Real.exp (-ε) * (r : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty μ - Real.log n / ε ≤
      ((m.choose r : ℝ))⁻¹ *
        ∑ A ∈ Sset, Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j ∈ A, y j i) := by
    have hphi_le : ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, smoothMin ε (fun i ↦ ∑ j ∈ A, y j i) ≤
        ((m.choose r : ℝ))⁻¹ *
          ∑ A ∈ Sset, Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j ∈ A, y j i) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun A _ ↦ (smoothMin_bounds hε (fun i ↦ ∑ j ∈ A, y j i)).2)
        (inv_nonneg.mpr hch_pos.le)
    have hjens := hconv_neglog.map_sum_le
      (t := Sset) (w := fun _ ↦ ((m.choose r : ℝ))⁻¹)
      (p := fun A ↦ ∑ i : Fin n, Real.exp (-ε * ∑ j ∈ A, y j i))
      (fun _ _ ↦ inv_nonneg.mpr hch_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, hS_card, mul_inv_cancel₀ hch_pos.ne'])
      (fun A _ ↦ Set.mem_Ioi.mpr (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))
    simp only [smul_eq_mul] at hjens
    have hjens_lhs : ∑ A ∈ Sset, ((m.choose r : ℝ))⁻¹ *
          ∑ i : Fin n, Real.exp (-ε * ∑ j ∈ A, y j i) =
        ∑ i : Fin n, ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, Real.exp (-ε * ∑ j ∈ A, y j i) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
    have hsum_le : ∑ i : Fin n, ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, Real.exp (-ε * ∑ j ∈ A, y j i) ≤
        ∑ i : Fin n, Real.exp (-ε * (Real.exp (-ε) * (r : ℝ) * μ i)) :=
      Finset.sum_le_sum fun i _ ↦ hhoeff_i i
    have hsum_pos : 0 < ∑ i : Fin n,
        ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, Real.exp (-ε * ∑ j ∈ A, y j i) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
      refine mul_pos (inv_pos.mpr hch_pos) (Finset.sum_pos (fun A _ ↦ Real.exp_pos _) ?_)
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 := congrArg Finset.card hemp
      simp only [Sset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Finset.card_empty] at h0
      exact (Nat.choose_pos hr_le).ne' h0
    have hlog_mono :
        -(1 / ε) * Real.log (∑ i : Fin n, Real.exp (-ε * (Real.exp (-ε) * (r : ℝ) * μ i))) ≤
        -(1 / ε) * Real.log (∑ i : Fin n,
          ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, Real.exp (-ε * ∑ j ∈ A, y j i)) := by
      have hlog := Real.log_le_log hsum_pos hsum_le
      have hneg : -(1 / ε) ≤ 0 := by
        have : 0 ≤ 1 / ε := by positivity
        linarith
      exact mul_le_mul_of_nonpos_left hlog hneg
    have hlb := (smoothMin_bounds hε (fun i : Fin n ↦ Real.exp (-ε) * (r : ℝ) * μ i)).1
    have hinf_scale : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ Real.exp (-ε) * (r : ℝ) * μ i) =
        Real.exp (-ε) * (r : ℝ) * Finset.univ.inf' Finset.univ_nonempty μ := by
      have hscale_pos : 0 ≤ Real.exp (-ε) * (r : ℝ) := by positivity
      apply le_antisymm
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ
        rw [hi₀]
        exact Finset.inf'_le (fun i ↦ Real.exp (-ε) * (r : ℝ) * μ i) (Finset.mem_univ i₀)
      · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le μ (Finset.mem_univ i)) hscale_pos
    rw [hinf_scale, smoothMin_eq] at hlb
    have hjens_rhs : ∑ A ∈ Sset,
        ((m.choose r : ℝ))⁻¹ * (-(1 / ε) * Real.log (∑ i : Fin n, Real.exp (-ε * ∑ j ∈ A, y j i))) =
        ((m.choose r : ℝ))⁻¹ * ∑ A ∈ Sset, smoothMin ε (fun i ↦ ∑ j ∈ A, y j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ by rw [smoothMin_eq]
    rw [hjens_lhs, hjens_rhs] at hjens
    exact ((hlb.trans hlog_mono).trans hjens).trans hphi_le
  -- Step 3: Divide `hstep2` by `r = m - k.val` and combine with `hstep1`.
  have hdiv := mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr (Nat.cast_nonneg r))
  have hlhs : (r : ℝ)⁻¹ * (Real.exp (-ε) * (r : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty μ - Real.log n / ε) =
      Real.exp (-ε) * Finset.univ.inf' Finset.univ_nonempty μ -
        Real.log n / (ε * (r : ℝ)) := by
    field_simp [hr_ne, hε.ne']
  rw [hlhs] at hdiv
  exact hdiv.trans hstep1

/-! ### Lemma 3.2 (`lem:dh`, Devanur–Hayes 2009 Lemma 3, `main.tex:461-467`) -/

/-- Elementary Bernstein exponential bound on `[0, 3)`:
`exp x ≤ 1 + x + x^2 / (2 * (1 - x / 3))`. -/
private theorem exp_le_bernstein_bound {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x < 3) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
  -- Define `h(t) = (6 + 4 t + t^2) / (6 - 2 t) * exp (-t)` on `[0, 3)`; then `h(0) = 1` and
  -- `h'(t) = t^3 / (2 * (3 - t)^2) * exp (-t) ≥ 0`.
  let h : ℝ → ℝ := fun t ↦ ((6 + 4 * t + t ^ 2) / (6 - 2 * t)) * Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt h (t ^ 3 / (2 * (3 - t) ^ 2) * Real.exp (-t)) t := by
    intro t ht
    have ht3 : t < 3 := lt_of_le_of_lt ht.2 hx3
    have hden : 6 - 2 * t ≠ 0 := by linarith
    have hnum : HasDerivAt (fun s : ℝ ↦ 6 + 4 * s + s ^ 2) (4 + 2 * t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (6 : ℝ) + 4 * s) (0 + 4 * 1) t :=
        (hasDerivAt_const t (6 : ℝ)).fun_add ((hasDerivAt_id t).const_mul 4)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      simpa using h1.fun_add h2
    have hdenD : HasDerivAt (fun s : ℝ ↦ (6 : ℝ) - 2 * s) (-2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s) (2 * 1) t :=
        (hasDerivAt_id t).const_mul 2
      simpa using (hasDerivAt_const t (6 : ℝ)).fun_sub h1
    have hquot := hnum.fun_div hdenD hden
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have hprod := hquot.fun_mul hexp
    convert hprod using 1
    have h3t : 3 - t ≠ 0 := by linarith
    have h6 : 6 - 2 * t = 2 * (3 - t) := by ring
    rw [h6]
    field_simp [h3t]
    ring
  have hh0 : h 0 = 1 := by
    norm_num [h]
  have hge : 1 ≤ h x := by
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · rw [hh0]
    · have hcont : ContinuousOn h (Set.Icc 0 x) :=
        fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
        (fun t ↦ t ^ 3 / (2 * (3 - t) ^ 2) * Real.exp (-t)) hxpos hcont
        (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
      have hc0 : 0 ≤ c := hc.1.le
      have hderiv_nonneg : 0 ≤ c ^ 3 / (2 * (3 - c) ^ 2) * Real.exp (-c) := by positivity
      rw [hslope, hh0, sub_zero, div_nonneg_iff] at hderiv_nonneg
      rcases hderiv_nonneg with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hmul := mul_le_mul_of_nonneg_right hge (Real.exp_pos x).le
  rw [one_mul] at hmul
  refine hmul.trans_eq ?_
  dsimp [h]
  rw [mul_assoc, ← Real.exp_add]
  simp only [neg_add_cancel, Real.exp_zero, mul_one]
  have h2x : 2 * (1 - x / 3) ≠ 0 := by linarith
  have h6x : 6 - 2 * x ≠ 0 := by linarith
  have hrat : (6 + 4 * x + x ^ 2) / (6 - 2 * x) = 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
    rw [eq_comm, add_div' _ _ _ h2x, div_eq_div_iff h2x h6x]
    ring
  exact hrat

/-- Universal Bernstein exponential bound for `|y| ≤ M` and `0 ≤ λ < 3 / M` (covering both signs of
`y` cleanly): `exp (λ * y) ≤ 1 + λ * y + λ^2 * y^2 / (2 * (1 - λ * M / 3))`. -/
private theorem exp_mul_le_bernstein {M lam y : ℝ} (hM : 0 < M) (hlam0 : 0 ≤ lam)
    (hlam3 : lam * M < 3) (hy : |y| ≤ M) :
    Real.exp (lam * y) ≤ 1 + lam * y + lam ^ 2 * y ^ 2 / (2 * (1 - lam * M / 3)) := by
  have hden_pos : 0 < 1 - lam * M / 3 := by linarith
  have hden_le : 1 - lam * M / 3 ≤ 1 := by
    have : 0 ≤ lam * M / 3 := by positivity
    linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · have hly0 : 0 ≤ lam * y := mul_nonneg hlam0 hy0
    have hly_le : lam * y ≤ lam * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self y).trans hy) hlam0
    have hly3 : lam * y < 3 := lt_of_le_of_lt hly_le hlam3
    have hb := exp_le_bernstein_bound hly0 hly3
    have hden_cmp : 1 - lam * M / 3 ≤ 1 - lam * y / 3 := by linarith
    have hfrac : (lam * y) ^ 2 / (2 * (1 - lam * y / 3)) ≤
        lam ^ 2 * y ^ 2 / (2 * (1 - lam * M / 3)) := by
      rw [mul_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  · have hneg : 0 ≤ -(lam * y) := by nlinarith
    have hb := Real.exp_neg_le_one_sub_add_sq_div_two hneg
    have hfrac : (-(lam * y)) ^ 2 / 2 ≤ lam ^ 2 * y ^ 2 / (2 * (1 - lam * M / 3)) := by
      have hsq : (-(lam * y)) ^ 2 = lam ^ 2 * y ^ 2 := by ring
      rw [hsq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have heq : -(-(lam * y)) = lam * y := by ring
    rw [heq] at hb
    linarith

/-- One-sided Bernstein tail bound for sampling without replacement via Hoeffding Theorem 4. -/
private theorem powersetCard_upper_tail_bernstein {m s : ℕ} (hs : s ≤ m) (hm : 0 < m)
    (Y : Fin m → ℝ) {M L : ℝ} (hM : ∀ j, |Y j| ≤ M) (hMpos : 0 < M) (hL : 0 < L) :
    ((m.choose s : ℝ))⁻¹ *
        ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
          (2 / 3 : ℝ) * M * L +
            Real.sqrt (2 * ((s : ℝ) / (m : ℝ)) * (∑ j : Fin m, (Y j) ^ 2) * L) ≤
          (∑ j ∈ S, Y j) - ((s : ℝ) / (m : ℝ)) * ∑ j : Fin m, Y j)).card ≤
      Real.exp (-L) := by
  set eps : ℝ := (s : ℝ) / (m : ℝ)
  set V : ℝ := eps * ∑ j : Fin m, (Y j) ^ 2
  set t : ℝ := (2 / 3 : ℝ) * M * L + Real.sqrt (2 * V * L)
  have hfilt_eq :
      (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        (2 / 3 : ℝ) * M * L +
          Real.sqrt (2 * ((s : ℝ) / (m : ℝ)) * (∑ j : Fin m, (Y j) ^ 2) * L) ≤
        (∑ j ∈ S, Y j) - ((s : ℝ) / (m : ℝ)) * ∑ j : Fin m, Y j) =
      (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        t ≤ (∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j) := by
    congr 1
    ext S
    have hVmul : 2 * ((s : ℝ) / (m : ℝ)) * (∑ j : Fin m, (Y j) ^ 2) * L = 2 * V * L := by
      dsimp [V, eps]
      ring
    simp only [t, eps, hVmul]
  rw [hfilt_eq]
  have hV0 : 0 ≤ V := by
    dsimp [V, eps]
    positivity
  have htpos : 0 < t := by
    dsimp [t]
    have h1 : 0 < (2 / 3 : ℝ) * M * L := by positivity
    linarith [Real.sqrt_nonneg (2 * V * L)]
  -- Handle the degenerate case `V = 0` (`s = 0` or `Y = 0` identically).
  by_cases hVzero : V = 0
  · have hzero : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
        (∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j = 0 := by
      intro S hS
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · have hSe : S = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2
        simp [hSe, eps]
      · have heps_pos : 0 < eps := by dsimp [eps]; positivity
        have hsum_sq : ∑ j : Fin m, (Y j) ^ 2 = 0 :=
          (mul_eq_zero.mp hVzero).resolve_left heps_pos.ne'
        have hY0 : ∀ j : Fin m, Y j = 0 := fun j ↦ by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (Y k))).mp hsum_sq j
            (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp this
        simp [hY0]
    have hemp : (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        t ≤ (∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hS hle
      rw [hzero S hS] at hle
      linarith
    rw [hemp]
    simp [Real.exp_nonneg]
  -- Non-degenerate case `0 < V`.
  have hVpos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hVzero)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  set lam : ℝ := t / (V + M * t / 3)
  have hden_pos : 0 < V + M * t / 3 := by positivity
  have hlam_pos : 0 < lam := div_pos htpos hden_pos
  have hlamM_lt : lam * M < 3 := by
    have h1 : lam * M = M * t / (V + M * t / 3) := by dsimp [lam]; ring
    rw [h1, div_lt_iff₀ hden_pos]
    linarith
  have h1m_pos : 0 < 1 - lam * M / 3 := by linarith
  -- Step 1: Single-draw MGF bound via `exp_mul_le_bernstein`.
  set μ : ℝ := (m : ℝ)⁻¹ * ∑ j : Fin m, Y j
  have hsingle : (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * (Y j - μ)) ≤
      Real.exp (lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) / (2 * (1 - lam * M / 3))) := by
    have havg_exp : (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * Y j) ≤
        1 + lam * μ +
          lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) / (2 * (1 - lam * M / 3)) := by
      calc (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * Y j)
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
              (1 + lam * Y j + lam ^ 2 * (Y j) ^ 2 / (2 * (1 - lam * M / 3))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ exp_mul_le_bernstein hMpos hlam_pos.le hlamM_lt (hM j))
              (inv_nonneg.mpr (Nat.cast_nonneg m))
        _ = 1 + lam * μ +
              lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) / (2 * (1 - lam * M / 3)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_div]
            dsimp [μ]
            field_simp [hm_ne, h1m_pos.ne']
    have hle_exp : (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * Y j) ≤
        Real.exp (lam * μ +
          lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) / (2 * (1 - lam * M / 3))) := by
      have h1 := Real.add_one_le_exp
        (lam * μ + lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) / (2 * (1 - lam * M / 3)))
      linarith
    have hshift : (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * (Y j - μ)) =
        Real.exp (-(lam * μ)) * ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * Y j)) := by
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hshift]
    calc Real.exp (-(lam * μ)) * ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * Y j))
        ≤ Real.exp (-(lam * μ)) *
            Real.exp (lam * μ +
              lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) / (2 * (1 - lam * M / 3))) :=
          mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) / (2 * (1 - lam * M / 3))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  -- Step 2: Apply Hoeffding Theorem 4 to the convex function `x ↦ exp (lam * (x - s * μ))`.
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (lam * (x - eps * ∑ j : Fin m, Y j))) := by
    have h := convexOn_exp_affine lam (-(lam * (eps * ∑ j : Fin m, Y j)))
    convert h using 1
    ext x
    congr 1
    ring
  have hH := avg_powersetCard_le_avg_pi_of_convexOn hs Y hconv
  have hsmu : eps * ∑ j : Fin m, Y j = (s : ℝ) * μ := by
    dsimp [eps, μ]
    ring
  have hpi : ((m : ℝ) ^ s)⁻¹ *
        ∑ seq : Fin s → Fin m,
          Real.exp (lam * ((∑ i : Fin s, Y (seq i)) - eps * ∑ j : Fin m, Y j)) =
      ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * (Y j - μ))) ^ s := by
    have hprod : ∑ seq : Fin s → Fin m,
          Real.exp (lam * ((∑ i : Fin s, Y (seq i)) - eps * ∑ j : Fin m, Y j)) =
        (∑ j : Fin m, Real.exp (lam * (Y j - μ))) ^ s := by
      calc ∑ seq : Fin s → Fin m,
            Real.exp (lam * ((∑ i : Fin s, Y (seq i)) - eps * ∑ j : Fin m, Y j))
          = ∑ seq : Fin s → Fin m, ∏ i : Fin s, Real.exp (lam * (Y (seq i) - μ)) := by
            refine Finset.sum_congr rfl fun seq _ ↦ ?_
            rw [← Real.exp_sum, hsmu]
            congr 1
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
            simp
        _ = ∏ _i : Fin s, ∑ j : Fin m, Real.exp (lam * (Y j - μ)) :=
            (Fintype.prod_sum (fun (_ : Fin s) (j : Fin m) ↦ Real.exp (lam * (Y j - μ)))).symm
        _ = (∑ j : Fin m, Real.exp (lam * (Y j - μ))) ^ s := by simp
    rw [hprod, mul_pow, inv_pow]
  have hmgf : ((m.choose s : ℝ))⁻¹ *
        ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
          Real.exp (lam * ((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)) ≤
      Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
    have hnonneg : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * (Y j - μ)) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
    calc ((m.choose s : ℝ))⁻¹ *
          ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
            Real.exp (lam * ((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j))
        ≤ ((m : ℝ) ^ s)⁻¹ *
            ∑ seq : Fin s → Fin m,
              Real.exp (lam * ((∑ i : Fin s, Y (seq i)) - eps * ∑ j : Fin m, Y j)) := hH
      _ = ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (lam * (Y j - μ))) ^ s := hpi
      _ ≤ (Real.exp (lam ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (Y j) ^ 2) /
            (2 * (1 - lam * M / 3)))) ^ s :=
          pow_le_pow_left₀ hnonneg hsingle s
      _ = Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [V, eps]
          ring
  -- Step 3: Markov inequality and exponent algebraic simplification.
  set filt := (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
    t ≤ (∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)
  have hmarkov : (filt.card : ℝ) * Real.exp (lam * t) ≤
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
        Real.exp (lam * ((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)) := by
    calc (filt.card : ℝ) * Real.exp (lam * t)
        = ∑ _S ∈ filt, Real.exp (lam * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ filt, Real.exp (lam * ((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)) :=
          Finset.sum_le_sum fun S hS ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 hlam_pos.le)
      _ ≤ ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
            Real.exp (lam * ((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ (Real.exp_pos _).le
  have hch_nonneg : 0 ≤ ((m.choose s : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hprob : ((m.choose s : ℝ))⁻¹ * (filt.card : ℝ) ≤
      Real.exp (-lam * t + lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
    have h1 : ((m.choose s : ℝ))⁻¹ * (filt.card : ℝ) * Real.exp (lam * t) ≤
        Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
      calc ((m.choose s : ℝ))⁻¹ * (filt.card : ℝ) * Real.exp (lam * t)
          = ((m.choose s : ℝ))⁻¹ * ((filt.card : ℝ) * Real.exp (lam * t)) := by ring
        _ ≤ ((m.choose s : ℝ))⁻¹ *
              ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
                Real.exp (lam * ((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)) :=
            mul_le_mul_of_nonneg_left hmarkov hch_nonneg
        _ ≤ Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := hmgf
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(lam * t))).le
    have hLcancel : ((m.choose s : ℝ))⁻¹ * (filt.card : ℝ) * Real.exp (lam * t) *
        Real.exp (-(lam * t)) = ((m.choose s : ℝ))⁻¹ * (filt.card : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    have hRcomb : Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) * Real.exp (-(lam * t)) =
        Real.exp (-lam * t + lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  -- Step 4: Verify `-lam * t + lam^2 * V / (2 * (1 - lam * M / 3)) ≤ -L`.
  have hexp_eq : -lam * t + lam ^ 2 * V / (2 * (1 - lam * M / 3)) =
      -(t ^ 2 / (2 * (V + M * t / 3))) := by
    dsimp [lam]
    have h1m : 1 - t / (V + M * t / 3) * M / 3 = V / (V + M * t / 3) := by
      field_simp [hden_pos.ne']
      ring
    rw [h1m]
    field_simp [hden_pos.ne', hVpos.ne']
    ring
  have hquad : 2 * L * (V + M * t / 3) ≤ t ^ 2 := by
    set a : ℝ := (1 / 3 : ℝ) * M * L
    set b : ℝ := Real.sqrt (2 * V * L)
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hbsq : b ^ 2 = 2 * V * L := Real.sq_sqrt (by positivity)
    have ht_eq : t = 2 * a + b := by dsimp [t, a, b]; ring
    have hdiff : t ^ 2 - 2 * L * (V + M * t / 3) = 2 * a * b := by
      have hMt : 2 * L * (M * t / 3) = 2 * a * t := by dsimp [a]; ring
      nlinarith [ht_eq, hbsq, hMt]
    nlinarith [mul_nonneg ha0 hb0]
  have hexp_le : -(t ^ 2 / (2 * (V + M * t / 3))) ≤ -L := by
    have hdiv : L ≤ t ^ 2 / (2 * (V + M * t / 3)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  calc ((m.choose s : ℝ))⁻¹ * (filt.card : ℝ)
      ≤ Real.exp (-lam * t + lam ^ 2 * V / (2 * (1 - lam * M / 3))) := hprob
    _ = Real.exp (-(t ^ 2 / (2 * (V + M * t / 3)))) := by rw [hexp_eq]
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp_le

/-- The `ℓ_∞` norm `‖Y‖_∞ = max_j |Y_j|` of a finite real vector. -/
noncomputable def vecLinfNorm {m : ℕ} (hm : 0 < m) (Y : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j ↦ |Y j|)

/-- The `ℓ_2` norm `‖Y‖_2 = √(∑_j Y_j^2)` of a finite real vector. -/
noncomputable def vecL2Norm {m : ℕ} (Y : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin m, (Y j) ^ 2)

theorem abs_le_vecLinfNorm {m : ℕ} (hm : 0 < m) (Y : Fin m → ℝ) (j : Fin m) :
    |Y j| ≤ vecLinfNorm hm Y :=
  Finset.le_sup' (fun k ↦ |Y k|) (Finset.mem_univ j)

theorem vecLinfNorm_le_iff {m : ℕ} (hm : 0 < m) (Y : Fin m → ℝ) {b : ℝ} :
    vecLinfNorm hm Y ≤ b ↔ ∀ j : Fin m, |Y j| ≤ b := by
  unfold vecLinfNorm
  simp [Finset.sup'_le_iff]

theorem vecLinfNorm_pos_of_ne_zero {m : ℕ} (hm : 0 < m) {Y : Fin m → ℝ}
    (hY : ∃ j, Y j ≠ 0) : 0 < vecLinfNorm hm Y := by
  obtain ⟨j, hj⟩ := hY
  exact lt_of_lt_of_le (abs_pos.mpr hj) (abs_le_vecLinfNorm hm Y j)

theorem vecLinfNorm_neg {m : ℕ} (hm : 0 < m) (Y : Fin m → ℝ) :
    vecLinfNorm hm (-Y) = vecLinfNorm hm Y := by
  unfold vecLinfNorm
  congr 1
  ext j
  simp

theorem vecL2Norm_nonneg {m : ℕ} (Y : Fin m → ℝ) : 0 ≤ vecL2Norm Y :=
  Real.sqrt_nonneg _

theorem vecL2Norm_sq {m : ℕ} (Y : Fin m → ℝ) :
    (vecL2Norm Y) ^ 2 = ∑ j : Fin m, (Y j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (Y j))

theorem vecL2Norm_neg {m : ℕ} (Y : Fin m → ℝ) :
    vecL2Norm (-Y) = vecL2Norm Y := by
  unfold vecL2Norm
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- **Lemma 3.2** (`lem:dh`, Devanur–Hayes 2009 Lemma 3, `main.tex:461-467`): for any nonzero
vector `Y : Fin m → ℝ`, subset size `s ≤ m` (with fraction `ε = s / m`), and `δ ∈ (0, 1)`, a
uniform random `s`-subset `S ⊆ Fin m` satisfies
`Pr[|Y_S - 𝔼[Y_S]| ≥ (2/3) ‖Y‖_∞ ln(2/δ) + ‖Y‖_2 √(2 ε ln(2/δ))] ≤ δ`. -/
theorem devanur_hayes_concentration {m s : ℕ} (hs : s ≤ m) (hm : 0 < m)
    (Y : Fin m → ℝ) (hY : ∃ j, Y j ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((m.choose s : ℝ))⁻¹ *
        ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
          (2 / 3 : ℝ) * vecLinfNorm hm Y * Real.log (2 / δ) +
            vecL2Norm Y * Real.sqrt (2 * ((s : ℝ) / (m : ℝ)) * Real.log (2 / δ)) ≤
          |(∑ j ∈ S, Y j) - ((s : ℝ) / (m : ℝ)) * ∑ j : Fin m, Y j|)).card ≤ δ := by
  set eps : ℝ := (s : ℝ) / (m : ℝ)
  set L : ℝ := Real.log (2 / δ)
  have h2d : 1 < 2 / δ := by
    rw [one_lt_div hδ0]
    linarith
  have hLpos : 0 < L := Real.log_pos h2d
  have hMpos : 0 < vecLinfNorm hm Y := vecLinfNorm_pos_of_ne_zero hm hY
  have hsqrt_eq : vecL2Norm Y * Real.sqrt (2 * eps * L) =
      Real.sqrt (2 * eps * (∑ j : Fin m, (Y j) ^ 2) * L) := by
    unfold vecL2Norm
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ sq_nonneg (Y j))]
    congr 1
    ring
  set thresh : ℝ := (2 / 3 : ℝ) * vecLinfNorm hm Y * L +
    Real.sqrt (2 * eps * (∑ j : Fin m, (Y j) ^ 2) * L)
  have hupper := powersetCard_upper_tail_bernstein hs hm Y (abs_le_vecLinfNorm hm Y) hMpos hLpos
  have hlower := powersetCard_upper_tail_bernstein hs hm (-Y)
    (fun j ↦ by simp only [Pi.neg_apply, abs_neg]; exact abs_le_vecLinfNorm hm Y j) hMpos hLpos
  have hlower_simp :
      ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ -((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j))).card =
      ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        (2 / 3 : ℝ) * vecLinfNorm hm Y * L +
          Real.sqrt (2 * eps * (∑ j : Fin m, ((-Y) j) ^ 2) * L) ≤
        (∑ j ∈ S, (-Y) j) - eps * ∑ j : Fin m, (-Y) j)).card := by
    congr 1
    ext S
    simp only [Finset.mem_filter, Pi.neg_apply, neg_sq, Finset.sum_neg_distrib, thresh]
    constructor <;> rintro ⟨hS, hle⟩ <;> exact ⟨hS, by linarith⟩
  have hunion :
      ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ |(∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j|)).card ≤
      ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ (∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)).card +
      ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ -((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j))).card := by
    calc _ ≤ (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
              thresh ≤ (∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)) ∪
            ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
              thresh ≤ -((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)))).card := by
          refine Finset.card_le_card fun S hS ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_union] at hS ⊢
          rcases le_abs.mp hS.2 with h1 | h2
          · exact Or.inl ⟨hS.1, h1⟩
          · exact Or.inr ⟨hS.1, h2⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hexp_L : Real.exp (-L) = δ / 2 := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hunionR : ((m.choose s : ℝ))⁻¹ *
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ |(∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j|)).card : ℝ) ≤
      ((m.choose s : ℝ))⁻¹ *
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ (∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j)).card : ℝ) +
      ((m.choose s : ℝ))⁻¹ *
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ -((∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j))).card : ℝ) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact_mod_cast hunion
  rw [hsqrt_eq]
  change ((m.choose s : ℝ))⁻¹ *
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦
        thresh ≤ |(∑ j ∈ S, Y j) - eps * ∑ j : Fin m, Y j|)).card : ℝ) ≤ δ
  rw [hlower_simp] at hunionR
  linarith [hunionR, hupper, hlower, hexp_L]

/-- Permutation form of Lemma 3.2 (`lem:dh`): concentration for the sum over the first `s`
elements of a uniform random permutation `π : Equiv.Perm (Fin m)`. -/
theorem devanur_hayes_concentration_perm {m s : ℕ} (hs : s ≤ m) (hm : 0 < m)
    (Y : Fin m → ℝ) (hY : ∃ j, Y j ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          (2 / 3 : ℝ) * vecLinfNorm hm Y * Real.log (2 / δ) +
            vecL2Norm Y * Real.sqrt (2 * ((s : ℝ) / (m : ℝ)) * Real.log (2 / δ)) ≤
          |(∑ j ∈ permPrefixSet π s hs, Y j) - ((s : ℝ) / (m : ℝ)) * ∑ j : Fin m, Y j|)).card : ℝ) ≤
      δ := by
  let P : Finset (Fin m) → Prop := fun S ↦
    (2 / 3 : ℝ) * vecLinfNorm hm Y * Real.log (2 / δ) +
      vecL2Norm Y * Real.sqrt (2 * ((s : ℝ) / (m : ℝ)) * Real.log (2 / δ)) ≤
    |(∑ j ∈ S, Y j) - ((s : ℝ) / (m : ℝ)) * ∑ j : Fin m, Y j|
  classical
  have hbridge := avg_perm_permPrefixSet hs (fun S ↦ if P S then (1 : ℝ) else 0)
  have hlhs : (∑ π : Equiv.Perm (Fin m), if P (permPrefixSet π s hs) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ P (permPrefixSet π s hs))).card : ℝ) := by
    rw [Finset.sum_boole]
  have hrhs : (∑ A ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
        if P A then (1 : ℝ) else 0) =
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter P).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hlhs, hrhs] at hbridge
  convert hbridge.le.trans (devanur_hayes_concentration hs hm Y hY hδ0 hδ1) using 1

/-- Sharpness witness for Lemma 3.2 (`lem:dh`, `main.tex:461-467`): when `Y = 0` identically,
the non-strict `≥` event `|Y_S - 𝔼[Y_S]| ≥ 0` has probability `1 > δ`, so the hypothesis
`∃ j, Y j ≠ 0` is necessary for the non-strict inequality. -/
theorem devanur_hayes_zero_sharpness :
    ((Nat.choose 2 1 : ℝ))⁻¹ *
        ((Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))).filter (fun S ↦
          (2 / 3 : ℝ) * vecLinfNorm (by decide : 0 < 2) (0 : Fin 2 → ℝ) * Real.log (2 / (1 / 2)) +
            vecL2Norm (0 : Fin 2 → ℝ) *
              Real.sqrt (2 * ((1 : ℝ) / (2 : ℝ)) * Real.log (2 / (1 / 2))) ≤
          |(∑ j ∈ S, (0 : Fin 2 → ℝ) j) -
            ((1 : ℝ) / (2 : ℝ)) * ∑ j : Fin 2, (0 : Fin 2 → ℝ) j|)).card > (1 / 2 : ℝ) := by
  have hinf : vecLinfNorm (by decide : 0 < 2) (0 : Fin 2 → ℝ) = 0 := by
    unfold vecLinfNorm
    simp
  have hl2 : vecL2Norm (0 : Fin 2 → ℝ) = 0 := by
    unfold vecL2Norm
    simp
  rw [hinf, hl2]
  simp only [mul_zero, zero_mul, add_zero, Pi.zero_apply, Finset.sum_const_zero, sub_self,
    abs_zero, le_refl, Finset.filter_true, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  norm_num

end Papers.arxiv_2210_07333

