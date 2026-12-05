module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   and Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations",
   lipics-itcs-2022-48, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_48.Corner

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Probabilistic and Explicit Lower Bounds for Corner-Free Sets and Eval

This module formalizes:
- Section 2.2 (Probabilistic method): Proposition 19 / Theorem 6 (`Θ(H_{cor, G}) ≥ |G|^{3/2}`,
  `r_∠(G^n) ≥ |G|^{3n/2} / poly(n)`, `D_3(Eval_{G^n}) ≤ (log₂ |G| / 2) n + O(log n)`), and
  Remark 20 / Theorem 7 (`Θ(H_{k, cor, G}) ≥ |G|^{k - 1/k}`,
  `D_{k+1}(Eval_{G^n}) ≤ (n / k) log₂ |G| + O(log n) + k`).
- Section 2.4 (Acyclic set method example): `S = {0, 1, 2}` is an acyclic set of `H_{cor, 𝔽_2}`,
  giving `Θ(H_{cor, 𝔽_2}) ≥ 3`.
- Sections 1.2 & 2.3 (Explicit combinatorial degenerations):
  - Theorem 25 and Theorem 4 (`β(H_{cor, 𝔽_3}) ≥ 7`, `Θ(H_{cor, 𝔽_3}) ≥ 7`,
    `r_∠(𝔽_3^n) ≥ 7^n / (n + 1)^7`, `D_3(Eval_{𝔽_3^n}) ≤ 0.37 n + O(log n)`).
  - Theorem 26 and Theorem 3 (`β(H_{cor, 𝔽_2}^{⊠ 2}) ≥ 11`, `β(H_{cor, 𝔽_2}^{⊠ 3}) ≥ 39`,
    `Θ(H_{cor, 𝔽_2}) ≥ 39^{1/3}`, `r_∠(𝔽_2^n) ≥ 39^{n/3} / poly(n)`,
    `D_3(Eval_{𝔽_2^n}) ≤ 0.24 n + O(log n)`).
- Formalization Notes witnesses: compiling `0-sorry` witnesses for Proposition 16, Remark 20, and
  Lemma 18 subtleties documented in `README.md` `## Formalization Notes`.
-/

namespace Papers.lipics_itcs_2022_48

open Finset Filter Topology Cslib.Communication.NOF

section ProbabilisticMethod

/-- Every corner-free subset `S` of `(Fin n → G) × (Fin n → G)` gives the lower bound
`S.card^{1/n} ≤ Θ(cornerHypergraph G)` when `n ≥ 1`. -/
public lemma card_le_shannonCapacity_cornerHypergraph (G : Type*) [AddCommGroup G] [Finite G]
    {n : ℕ} (hn : 1 ≤ n) {S : Finset ((Fin n → G) × (Fin n → G))}
    (hS : IsCornerFree (S : Set ((Fin n → G) × (Fin n → G)))) :
    (S.card : ℝ) ^ ((n : ℝ)⁻¹) ≤ (cornerHypergraph G).shannonCapacity := by
  have hpow : (S.card : ℝ) ^ ((n : ℝ)⁻¹) ≤
      ((cornerFreeNum (Fin n → G) : ℝ) ^ ((n : ℝ)⁻¹)) := by
    gcongr
    rw [cornerFreeNum_eq_indepNum]
    exact_mod_cast
      DirectedUniformHypergraph.card_le_indepNum ((isCornerFree_iff_isIndepSet _).mp hS)
  rw [cornerFreeNum_pow_eq_indepNum_strongPow G n] at hpow
  exact hpow.trans ((cornerHypergraph G).rpow_indepNum_strongPow_le_shannonCapacity hn)

/-- Product Bernoulli measure on `Finset U`: `p^{#S} (1 - p)^{#U - #S}`. -/
private noncomputable def bernoulliWeight {U : Type*} [Fintype U] (p : ℝ) (S : Finset U) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card U - S.card)

private lemma bernoulliWeight_nonneg {U : Type*} [Fintype U] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (S : Finset U) : 0 ≤ bernoulliWeight p S := by
  unfold bernoulliWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma sum_bernoulliWeight {U : Type*} [Fintype U] (p : ℝ) :
    ∑ S : Finset U, bernoulliWeight p S = 1 := by
  classical
  have h : ∑ S : Finset U, bernoulliWeight p S = ∏ _u : U, (p + (1 - p)) := by
    have hprod := Finset.prod_add (s := (Finset.univ : Finset U)) (fun _ : U => p)
      (fun _ : U => (1 - p))
    rw [hprod]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [bernoulliWeight, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ]
  rw [h]
  simp

private lemma sum_bernoulliWeight_mem {U : Type*} [Fintype U] [DecidableEq U] (p : ℝ) (u : U) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset U => u ∈ S), bernoulliWeight p S = p := by
  classical
  let V := {v : U // v ≠ u}
  let ι : Finset V → Finset U := fun T => insert u (T.image Subtype.val)
  have h1 : ∀ S : Finset V, (ι S).card = S.card + 1 := fun S => by
    have hnot : u ∉ S.image Subtype.val := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro v _ hv; exact v.2 hv
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcardV : Fintype.card V = Fintype.card U - 1 := by
    have hEq : Fintype.card {v : U // v = u} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, hEq]
  have hbij :
      ∑ S ∈ Finset.univ.filter (fun S : Finset U => u ∈ S), bernoulliWeight p S =
      ∑ T : Finset V, p * bernoulliWeight p T := by
    refine Finset.sum_bij (fun S _ => Finset.univ.filter fun v : V => v.1 ∈ S) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ h₁ S₂ h₂ heq
      have hu1 : u ∈ S₁ := (Finset.mem_filter.mp h₁).2
      have hu2 : u ∈ S₂ := (Finset.mem_filter.mp h₂).2
      ext x
      by_cases hx : x = u
      · subst hx; simp [hu1, hu2]
      · have := Finset.ext_iff.mp heq ⟨x, hx⟩
        simpa using this
    · intro T _
      refine ⟨ι T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self u _⟩, ?_⟩
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι, Finset.mem_insert,
        Finset.mem_image, hx, false_or]
      constructor
      · rintro ⟨⟨y, hy⟩, hmem, hyx⟩
        have heq : (⟨y, hy⟩ : V) = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← heq]
      · intro hmem
        exact ⟨⟨x, hx⟩, hmem, rfl⟩
    · intro S hS
      have hu : u ∈ S := (Finset.mem_filter.mp hS).2
      let T : Finset V := Finset.univ.filter fun v : V => v.1 ∈ S
      have hιT : ι T = S := by
        ext x
        by_cases hx : x = u
        · subst hx; simp [ι, hu]
        · simp only [ι, Finset.mem_insert, Finset.mem_image, T, Finset.mem_filter,
            Finset.mem_univ, true_and, hx, false_or]
          exact ⟨fun ⟨⟨y, hy⟩, hyS, hyx⟩ => hyx ▸ hyS, fun hxS => ⟨⟨x, hx⟩, hxS, rfl⟩⟩
      have hcardS : S.card = T.card + 1 := by rw [← hιT, h1 T]
      have hsub : Fintype.card U - S.card = Fintype.card V - T.card := by
        rw [hcardS, hcardV]; omega
      rw [bernoulliWeight, bernoulliWeight, hsub, hcardS, pow_succ']
      ring
  rw [hbij, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]

private lemma sum_bernoulliWeight_sub {U : Type*} [Fintype U] [DecidableEq U] (p : ℝ)
    (E : Finset U) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset U => E ⊆ S), bernoulliWeight p S = p ^ E.card := by
  classical
  let V := {v : U // v ∉ E}
  let ι : Finset V → Finset U := fun T => E ∪ T.image Subtype.val
  have hdisj : ∀ T : Finset V, Disjoint E (T.image Subtype.val) := by
    intro T
    rw [Finset.disjoint_left]
    intro x hxE hxImg
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hxImg
    exact hy hxE
  have h1 : ∀ T : Finset V, (ι T).card = E.card + T.card := fun T => by
    rw [Finset.card_union_of_disjoint (hdisj T),
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hcardV : Fintype.card V = Fintype.card U - E.card := by
    have hcomp : Fintype.card {v : U // v ∈ E} = E.card := Fintype.card_coe E
    rw [Fintype.card_subtype_compl, hcomp]
  have hbij :
      ∑ S ∈ Finset.univ.filter (fun S : Finset U => E ⊆ S), bernoulliWeight p S =
      ∑ T : Finset V, p ^ E.card * bernoulliWeight p T := by
    refine Finset.sum_bij (fun S _ => Finset.univ.filter fun v : V => v.1 ∈ S) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ h₁ S₂ h₂ heq
      have hE1 : E ⊆ S₁ := (Finset.mem_filter.mp h₁).2
      have hE2 : E ⊆ S₂ := (Finset.mem_filter.mp h₂).2
      ext x
      by_cases hx : x ∈ E
      · simp [hE1 hx, hE2 hx]
      · have := Finset.ext_iff.mp heq ⟨x, hx⟩
        simpa using this
    · intro T _
      refine ⟨ι T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι, Finset.mem_union,
        Finset.mem_image, hx, false_or]
      constructor
      · rintro ⟨⟨y, hy⟩, hyT, hyx⟩
        have heq : (⟨y, hy⟩ : V) = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← heq]
      · intro hxT
        exact ⟨⟨x, hx⟩, hxT, rfl⟩
    · intro S hS
      have hE : E ⊆ S := (Finset.mem_filter.mp hS).2
      let T : Finset V := Finset.univ.filter fun v : V => v.1 ∈ S
      have hιT : ι T = S := by
        ext x
        by_cases hx : x ∈ E
        · simp [ι, hx, hE hx]
        · simp only [ι, Finset.mem_union, Finset.mem_image, T, Finset.mem_filter,
            Finset.mem_univ, true_and, hx, false_or]
          exact ⟨fun ⟨⟨y, hy⟩, hyS, hyx⟩ => hyx ▸ hyS, fun hxS => ⟨⟨x, hx⟩, hxS, rfl⟩⟩
      have hcardS : S.card = E.card + T.card := by rw [← hιT, h1 T]
      have hsub : Fintype.card U - S.card = Fintype.card V - T.card := by
        rw [hcardS, hcardV]; omega
      rw [bernoulliWeight, bernoulliWeight, hsub, hcardS, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]

/-- Expectation / alteration bound for `k`-corner-free sets in `Fin k → H` for any finite abelian
group `H` with `|H| ≥ 2` and `k ≥ 1`:
`k * |H|^{k - 1/k} / (k + 1)^{(k+1)/k} ≤ r_{k, ∠}(H)`. -/
public theorem probabilistic_kCornerFreeNum_ge {k : ℕ} (hk : 1 ≤ k) (H : Type*) [AddCommGroup H]
    [Fintype H] [Nontrivial H] :
    (k : ℝ) * (Fintype.card H : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) /
        ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) ≤
      (kCornerFreeNum k H : ℝ) := by
  classical
  let U := Fin k → H
  let M : ℕ := Fintype.card H
  have hM2 : 2 ≤ M := Fintype.one_lt_card
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_pos : (0 : ℝ) < ((k : ℝ) + 1) * ((M : ℝ) - 1) := by
    have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
      linarith
    positivity
  let p : ℝ := (((k : ℝ) + 1) * ((M : ℝ) - 1)) ^ (-(k : ℝ)⁻¹)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hden_pos _
  have hp_lt_one : p < 1 := by
    have hge2 : (2 : ℝ) ≤ ((k : ℝ) + 1) * ((M : ℝ) - 1) := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
        linarith
      nlinarith
    have hinv_neg : -(k : ℝ)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hkpos)
    simpa [p] using Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < _) hinv_neg
  have hp_k : p ^ k = (((k : ℝ) + 1) * ((M : ℝ) - 1))⁻¹ := by
    rw [← Real.rpow_natCast]
    dsimp [p]
    rw [← Real.rpow_mul hden_pos.le, neg_mul, inv_mul_cancel₀ hkpos.ne', Real.rpow_neg_one]
  let cornerFinset : (U × {lam : H // lam ≠ 0}) → Finset U := fun q =>
    {q.1} ∪ (Finset.univ.image fun j : Fin k => Function.update q.1 j (q.1 j + q.2.1))
  have hcorner_card : ∀ q : U × {lam : H // lam ≠ 0}, (cornerFinset q).card = k + 1 := by
    rintro ⟨x, lam, hlam⟩
    have hnot : x ∉ Finset.univ.image (fun j : Fin k => Function.update x j (x j + lam)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j hj
      have hjj := congrFun hj j
      simp only [Function.update_self] at hjj
      exact hlam ((add_left_cancel (a := x j) (b := lam) (c := 0) (by simpa using hjj)))
    have hinj : Function.Injective (fun j : Fin k => Function.update x j (x j + lam)) := by
      intro j₁ j₂ heq
      by_contra hne
      have hval := congrFun heq j₁
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      exact hlam ((add_left_cancel (a := x j₁) (b := lam) (c := 0) (by simpa using hval)))
    dsimp only [cornerFinset]
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hprune_free : ∀ S : Finset U, IsKCornerFree
      ((S \ (Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).image
        (fun q => q.1) : Finset U) : Set U) := by
    intro S x lam hx hsucc
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and] at hx hsucc
    by_contra hlam
    let q : U × {lam : H // lam ≠ 0} := (x, ⟨lam, hlam⟩)
    have hsub : cornerFinset q ⊆ S := by
      intro u hu
      simp only [cornerFinset, Finset.singleton_union, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hu
      rcases hu with rfl | ⟨j, rfl⟩
      · exact hx.1
      · exact (hsucc j).1
    exact hx.2 q hsub rfl
  let good : Finset U → Finset U := fun S =>
    S \ (Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).image
      (fun q => q.1)
  have hgood_bound : ∀ S : Finset U,
      ((S.card : ℝ) -
        ((Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).card : ℝ)) ≤
      ((good S).card : ℝ) := by
    intro S
    have hcard_diff := Finset.card_le_card_sdiff_add_card
      (s := S)
      (t := (Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).image
        (fun q => q.1))
    have himg : ((Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} =>
          cornerFinset q ⊆ S).image (fun q => q.1)).card ≤
        (Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).card :=
      Finset.card_image_le
    have hle : S.card ≤ (good S).card +
        (Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).card :=
      hcard_diff.trans (Nat.add_le_add_left himg _)
    have hleR : (S.card : ℝ) ≤ ((good S).card : ℝ) +
        ((Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).card : ℝ) :=
      by exact_mod_cast hle
    linarith
  have hcardU : Fintype.card U = M ^ k := by simp [U, M]
  have hcardLam : Fintype.card {lam : H // lam ≠ 0} = M - 1 := by
    have h0 : Fintype.card {lam : H // lam = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h0]
  have hcardQ : Fintype.card (U × {lam : H // lam ≠ 0}) = M ^ k * (M - 1) := by
    rw [Fintype.card_prod, hcardU, hcardLam]
  have hE_S : ∑ S : Finset U, bernoulliWeight p S * (S.card : ℝ) = (M : ℝ) ^ k * p := by
    calc ∑ S : Finset U, bernoulliWeight p S * (S.card : ℝ)
        = ∑ S : Finset U, ∑ u ∈ S, bernoulliWeight p S := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ S : Finset U, ∑ u : U, if u ∈ S then bernoulliWeight p S else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ u : U, ∑ S : Finset U, if u ∈ S then bernoulliWeight p S else 0 := Finset.sum_comm
      _ = ∑ u : U, ∑ S ∈ Finset.univ.filter (fun S : Finset U => u ∈ S),
            bernoulliWeight p S := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ _u : U, p := Finset.sum_congr rfl fun u _ => sum_bernoulliWeight_mem p u
      _ = (M : ℝ) ^ k * p := by
          rw [Finset.sum_const, Finset.card_univ, hcardU, nsmul_eq_mul, Nat.cast_pow]
  have hE_C :
      ∑ S : Finset U, bernoulliWeight p S *
        ((Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} => cornerFinset q ⊆ S).card : ℝ) =
      (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1) := by
    calc ∑ S : Finset U, bernoulliWeight p S *
          ((Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} =>
            cornerFinset q ⊆ S).card : ℝ)
        = ∑ S : Finset U, ∑ q : U × {lam : H // lam ≠ 0},
            if cornerFinset q ⊆ S then bernoulliWeight p S else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ = ∑ q : U × {lam : H // lam ≠ 0}, ∑ S : Finset U,
            if cornerFinset q ⊆ S then bernoulliWeight p S else 0 := Finset.sum_comm
      _ = ∑ q : U × {lam : H // lam ≠ 0}, ∑ S ∈ Finset.univ.filter
            (fun S : Finset U => cornerFinset q ⊆ S), bernoulliWeight p S := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ _q : U × {lam : H // lam ≠ 0}, p ^ (k + 1) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [sum_bernoulliWeight_sub p (cornerFinset q), hcorner_card q]
      _ = (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, hcardQ, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hE_diff :
      ∑ S : Finset U, bernoulliWeight p S * ((good S).card : ℝ) ≥
      (M : ℝ) ^ k * p - (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1) := by
    calc (M : ℝ) ^ k * p - (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1)
        = ∑ S : Finset U, bernoulliWeight p S *
            ((S.card : ℝ) - ((Finset.univ.filter fun q : U × {lam : H // lam ≠ 0} =>
              cornerFinset q ⊆ S).card : ℝ)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hE_S, hE_C]
          ring
      _ ≤ ∑ S : Finset U, bernoulliWeight p S * ((good S).card : ℝ) := by
          refine Finset.sum_le_sum fun S _ => ?_
          exact mul_le_mul_of_nonneg_left (hgood_bound S)
            (bernoulliWeight_nonneg hp_pos.le hp_lt_one.le S)
  have hex_S : ∃ S : Finset U,
      (M : ℝ) ^ k * p - (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1) ≤ ((good S).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlt_sum : ∑ S : Finset U, bernoulliWeight p S * ((good S).card : ℝ) <
        ∑ S : Finset U, bernoulliWeight p S *
          ((M : ℝ) ^ k * p - (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1)) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.mem_univ _⟩ (fun S _ => ?_)
      have hltS := hlt S
      have hwpos : 0 < bernoulliWeight p S := by
        unfold bernoulliWeight
        exact mul_pos (pow_pos hp_pos _) (pow_pos (sub_pos.mpr hp_lt_one) _)
      exact mul_lt_mul_of_pos_left hltS hwpos
    rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul] at hlt_sum
    linarith
  obtain ⟨S, hS⟩ := hex_S
  have hgood_le : ((good S).card : ℝ) ≤ (kCornerFreeNum k H : ℝ) := by
    rw [kCornerFreeNum_eq_indepNum hk]
    exact_mod_cast DirectedUniformHypergraph.card_le_indepNum
      ((isKCornerFree_iff_isIndepSet hk _).mp (hprune_free S))
  have hM1_le : (M : ℝ) - 1 ≤ M := by linarith
  have hterm :
      (k : ℝ) * (M : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) ≤
      (M : ℝ) ^ k * p - (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1) := by
    have h1 : (M : ℝ) ^ k * p - (M : ℝ) ^ k * ((M : ℝ) - 1) * p ^ (k + 1) =
        (M : ℝ) ^ k * p * (1 - ((M : ℝ) - 1) * p ^ k) := by
      rw [pow_succ']
      ring
    rw [h1, hp_k]
    have h2 : 1 - ((M : ℝ) - 1) * (((k : ℝ) + 1) * ((M : ℝ) - 1))⁻¹ =
        (k : ℝ) / ((k : ℝ) + 1) := by
      have hM1ne : (M : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
        linarith
      have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hM1ne, hk1ne]
      ring
    rw [h2]
    have hp_ge : (((k : ℝ) + 1) * (M : ℝ)) ^ (-(k : ℝ)⁻¹) ≤ p := by
      dsimp [p]
      refine Real.rpow_le_rpow_of_nonpos hden_pos ?_ (by linarith [inv_pos.mpr hkpos])
      exact mul_le_mul_of_nonneg_left hM1_le (by positivity)
    have hpow_ge : (M : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) / ((k : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤
        (M : ℝ) ^ k * p := by
      have hpow_eq : (M : ℝ) ^ k * (((k : ℝ) + 1) * (M : ℝ)) ^ (-(k : ℝ)⁻¹) =
          (M : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) / ((k : ℝ) + 1) ^ ((k : ℝ)⁻¹) := by
        rw [Real.mul_rpow (by positivity) hMpos.le, ← Real.rpow_natCast, sub_eq_add_neg,
          Real.rpow_add hMpos, Real.rpow_neg (by positivity : 0 ≤ (k : ℝ) + 1), div_eq_mul_inv]
        ring
      rw [← hpow_eq]
      exact mul_le_mul_of_nonneg_left hp_ge (by positivity)
    calc (k : ℝ) * (M : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))
        = ((M : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) / ((k : ℝ) + 1) ^ ((k : ℝ)⁻¹)) *
            ((k : ℝ) / ((k : ℝ) + 1)) := by
          have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hexp : (((k : ℝ) + 1) / (k : ℝ)) = (k : ℝ)⁻¹ + 1 := by
            field_simp [hkpos.ne']
            ring
          rw [hexp, Real.rpow_add hk1pos, Real.rpow_one]
          field_simp
      _ ≤ ((M : ℝ) ^ k * p) * ((k : ℝ) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hpow_ge (by positivity)
  exact hterm.trans (hS.trans hgood_le)

/-- **Remark 20 (explicit `k`-corner-free lower bound)**:
`k * |G|^{k n - n / k} / (k + 1)^{(k + 1) / k} ≤ r_{k, ∠}(G^n)`. -/
public theorem remark20_kCornerFreeNum_ge {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Fintype G] [Nontrivial G] {n : ℕ} (hn : 1 ≤ n) :
    (k : ℝ) * (Fintype.card G : ℝ) ^ ((k : ℝ) * (n : ℝ) - (n : ℝ) / (k : ℝ)) /
        ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) ≤
      (kCornerFreeNum k (Fin n → G) : ℝ) := by
  have : Nontrivial (Fin n → G) := by
    let ⟨x, y, hxy⟩ := ‹Nontrivial G›
    exact ⟨⟨fun _ => x, fun _ => y, fun h => hxy (congrFun h ⟨0, hn⟩)⟩⟩
  have h := probabilistic_kCornerFreeNum_ge hk (Fin n → G)
  have hcard : (Fintype.card (Fin n → G) : ℝ) = (Fintype.card G : ℝ) ^ n := by
    simp [Fintype.card_fin]
  have hpow : (Fintype.card (Fin n → G) : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) =
      (Fintype.card G : ℝ) ^ ((k : ℝ) * (n : ℝ) - (n : ℝ) / (k : ℝ)) := by
    rw [hcard, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rwa [hpow] at h

/-- **Theorem 7 (capacity lower bound, Remark 20)**: For every finite abelian group `G` and `k ≥ 1`,
`Θ(H_{k, cor, G}) ≥ |G|^{k - 1/k}`. -/
public theorem shannonCapacity_kCornerHypergraph_ge {k : ℕ} (hk : 1 ≤ k) (G : Type*)
    [AddCommGroup G] [Fintype G] :
    (Fintype.card G : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) ≤
      (kCornerHypergraph k hk G).shannonCapacity := by
  by_cases hnt : Nontrivial G
  · have hlim : Tendsto (fun n : ℕ =>
        (((kCornerHypergraph k hk G).strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹))
        atTop (𝓝 (kCornerHypergraph k hk G).shannonCapacity) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (kCornerHypergraph k hk G).tendsto_shannonCapacity
    have hlow : ∀ n : ℕ,
        (((k : ℝ) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) *
          (Fintype.card G : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹) ≤
        (((kCornerHypergraph k hk G).strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹) := by
      intro n
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hrem := remark20_kCornerFreeNum_ge hk G hn1
      rw [kCornerFreeNum_pow_eq_indepNum_strongPow hk G (n + 1)] at hrem
      let c : ℝ := (k : ℝ) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))
      have hcpos : 0 < c := by positivity
      have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hn1pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hn1
      have hrw : c * (Fintype.card G : ℝ) ^ (((n + 1 : ℕ) : ℝ) * ((k : ℝ) - (k : ℝ)⁻¹)) =
          (k : ℝ) * (Fintype.card G : ℝ) ^
            ((k : ℝ) * ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) / (k : ℝ)) /
            ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) := by
        dsimp [c]
        rw [div_mul_eq_mul_div]
        congr 2
        congr 1
        push_cast
        ring
      rw [← hrw] at hrem
      have hpow := Real.rpow_le_rpow (by positivity) hrem (inv_nonneg.mpr hn1pos.le)
      rw [Real.mul_rpow hcpos.le (Real.rpow_nonneg hGpos.le _), ← Real.rpow_mul hGpos.le,
        mul_right_comm, mul_inv_cancel₀ hn1pos.ne', one_mul] at hpow
      simpa [Nat.cast_add, Nat.cast_one] using hpow
    have hcpos : 0 < (k : ℝ) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) := by positivity
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ =>
        ((k : ℝ) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) ^ ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 1) := by
      have hc1 : Tendsto (fun x : ℝ =>
          ((k : ℝ) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) ^ x) (𝓝 0) (𝓝 _) :=
        (Real.continuousAt_const_rpow hcpos.ne').tendsto
      simpa [Function.comp_def, Real.rpow_zero] using hc1.comp hinv
    have hleft : Tendsto (fun n : ℕ =>
        (((k : ℝ) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) *
          (Fintype.card G : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹))
        atTop (𝓝 ((Fintype.card G : ℝ) ^ ((k : ℝ) - (k : ℝ)⁻¹))) := by
      simpa [Nat.cast_add, Nat.cast_one, one_mul] using h1.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hleft hlim hlow
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hcard : Fintype.card G = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun x => Subsingleton.elim x 0⟩
    rw [hcard, Nat.cast_one, Real.one_rpow]
    have h1 : (1 : ℝ) ≤ ((kCornerHypergraph k hk G).indepNum : ℝ) := by
      exact_mod_cast DirectedUniformHypergraph.one_le_indepNum (kCornerHypergraph k hk G)
    exact h1.trans (DirectedUniformHypergraph.indepNum_le_shannonCapacity _)

/-- **Proposition 19 / Theorem 6 (capacity lower bound)**:
For every finite abelian group `G`, `Θ(H_{cor, G}) ≥ |G|^{3/2}`. -/
public theorem shannonCapacity_cornerHypergraph_ge (G : Type*) [AddCommGroup G] [Fintype G] :
    (Fintype.card G : ℝ) ^ ((3 : ℝ) / 2) ≤ (cornerHypergraph G).shannonCapacity := by
  have h := shannonCapacity_kCornerHypergraph_ge (k := 2) (by omega) G
  rw [(cornerHypergraphIsoTwo G).shannonCapacity_eq]
  have hexp : ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)⁻¹ = (3 : ℝ) / 2 := by norm_num
  rwa [hexp] at h

/-- **Theorem 7 (NOF `Eval` upper bound, Remark 20)**: For any nontrivial finite abelian group `G`
and `k ≥ 1`, `n ≥ 1`,
`D_{k+1}(Eval_{G^n}) ≤ (n/k) log₂ |G| + log₂ n + log₂(log₂ |G|) + (1 + 1/k) log₂(1+k) + k + 2`
(matching `paper.md:304` up to `+ 2` for `-log₂ k` and `⌈·⌉`). -/
public theorem theorem7_nof_kEval_upper {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Fintype G] [Nontrivial G] {n : ℕ} (hn : 1 ≤ n) :
    ((Protocol.ecomplexityFun (kEvalFun k (Fin n → G))).toNat : ℝ) ≤
      (n : ℝ) / (k : ℝ) * Real.logb 2 (Fintype.card G) + Real.logb 2 n +
        Real.logb 2 (Real.logb 2 (Fintype.card G)) +
        (1 + (k : ℝ)⁻¹) * Real.logb 2 (1 + (k : ℝ)) + (k : ℝ) + 2 := by
  have h1 := nof_kEval_toNat_le_add_logb hk (Fin n → G)
  have hcol := (kCornerColorNum_bounds hk G hn).2
  have hr := remark20_kCornerFreeNum_ge hk G hn
  have hG2 : 2 ≤ Fintype.card G := Fintype.one_lt_card
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlogbG_pos : 0 < Real.logb 2 (Fintype.card G) := by
    have : (1 : ℝ) ≤ Real.logb 2 (Fintype.card G) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hGpos, Real.rpow_one]
      exact_mod_cast hG2
    linarith
  have hc_pos : (0 : ℝ) < kCornerColorNum k (Fin n → G) :=
    Nat.cast_pos.mpr (one_le_kCornerColorNum hk (Fin n → G))
  let L : ℝ := (k : ℝ) * (Fintype.card G : ℝ) ^ ((k : ℝ) * (n : ℝ) - (n : ℝ) / (k : ℝ)) /
    ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))
  have hLpos : 0 < L := by positivity
  have hc_le : (kCornerColorNum k (Fin n → G) : ℝ) ≤
      2 * (n : ℝ) * Real.logb 2 (Fintype.card G) *
        ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) *
        (Fintype.card G : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_left
      (show 0 ≤ 2 * ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) *
        Real.logb 2 (Fintype.card G)) by positivity) hLpos hr
    refine hcol.trans (hdiv.trans_eq ?_)
    have hk_ne : (k : ℝ) ≠ 0 := hkpos.ne'
    have hpow_eq : (Fintype.card G : ℝ) ^ (k * n) /
        (Fintype.card G : ℝ) ^ ((k : ℝ) * (n : ℝ) - (n : ℝ) / (k : ℝ)) =
        (Fintype.card G : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hGpos]
      congr 1
      push_cast
      ring
    calc 2 * ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) *
            Real.logb 2 (Fintype.card G)) / L
        = ((k : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * Real.logb 2 (Fintype.card G) *
            ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) *
            ((Fintype.card G : ℝ) ^ (k * n) /
              (Fintype.card G : ℝ) ^ ((k : ℝ) * (n : ℝ) - (n : ℝ) / (k : ℝ)))) := by
          dsimp [L]
          field_simp [hk_ne]
      _ = 2 * (n : ℝ) * Real.logb 2 (Fintype.card G) *
            ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) *
            (Fintype.card G : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
          rw [div_self hk_ne, one_mul, hpow_eq]
  have hlogc : Real.logb 2 (kCornerColorNum k (Fin n → G)) ≤
      1 + Real.logb 2 n + Real.logb 2 (Real.logb 2 (Fintype.card G)) +
        (1 + (k : ℝ)⁻¹) * Real.logb 2 (1 + (k : ℝ)) +
        (n : ℝ) / (k : ℝ) * Real.logb 2 (Fintype.card G) := by
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hc_pos hc_le
    have hpow1 : Real.logb 2 (((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) =
        (1 + (k : ℝ)⁻¹) * Real.logb 2 (1 + (k : ℝ)) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      congr 1
      · field_simp [hkpos.ne']
      · rw [add_comm]
    have hpow2 : Real.logb 2 ((Fintype.card G : ℝ) ^ ((n : ℝ) / (k : ℝ))) =
        (n : ℝ) / (k : ℝ) * Real.logb 2 (Fintype.card G) :=
      Real.logb_rpow_eq_mul_logb_of_pos hGpos
    have hprod_eq :
        Real.logb 2 (2 * (n : ℝ) * Real.logb 2 (Fintype.card G) *
          ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)) *
          (Fintype.card G : ℝ) ^ ((n : ℝ) / (k : ℝ))) =
        1 + Real.logb 2 n + Real.logb 2 (Real.logb 2 (Fintype.card G)) +
          (1 + (k : ℝ)⁻¹) * Real.logb 2 (1 + (k : ℝ)) +
          (n : ℝ) / (k : ℝ) * Real.logb 2 (Fintype.card G) := by
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by norm_num) hnpos.ne',
        Real.logb_self_eq_one (by norm_num), hpow1, hpow2]
    linarith
  linarith

/-- **Theorem 6 (3-player headline probabilistic bounds)**: For every finite abelian group `G`:
1. `Θ(H_{cor, G}) ≥ |G|^{3/2}`,
2. `2 * |G|^{3 n / 2} / 3^{3/2} ≤ r_∠(G^n)` for `[Nontrivial G]` and `n ≥ 1`,
3. `D_3(Eval_{G^n}) ≤ (log₂ |G| / 2) * n + log₂ n + log₂(log₂ |G|) + 3/2 * log₂ 3 + 4`
   for `[Nontrivial G]` and `n ≥ 1`. -/
public theorem theorem6_probabilistic_corner_and_eval (G : Type*) [AddCommGroup G] [Fintype G] :
    (Fintype.card G : ℝ) ^ ((3 : ℝ) / 2) ≤ (cornerHypergraph G).shannonCapacity ∧
    (∀ [Nontrivial G] {n : ℕ}, 1 ≤ n →
      2 * (Fintype.card G : ℝ) ^ ((3 : ℝ) * (n : ℝ) / 2) / (3 : ℝ) ^ ((3 : ℝ) / 2) ≤
        (cornerFreeNum (Fin n → G) : ℝ)) ∧
    (∀ [Nontrivial G] {n : ℕ}, 1 ≤ n →
      ((Protocol.ecomplexityFun (evalFun (Fin n → G))).toNat : ℝ) ≤
        (Real.logb 2 (Fintype.card G) / 2) * (n : ℝ) + Real.logb 2 n +
          Real.logb 2 (Real.logb 2 (Fintype.card G)) + (3 : ℝ) / 2 * Real.logb 2 3 + 4) := by
  refine ⟨shannonCapacity_cornerHypergraph_ge G, ?_, ?_⟩
  · intro _ n hn
    have h := remark20_kCornerFreeNum_ge (k := 2) (by omega) G hn
    rw [cornerFreeNum_eq_kCornerFreeNum_two]
    have h1 : (2 : ℝ) * (n : ℝ) - (n : ℝ) / 2 = (3 : ℝ) * (n : ℝ) / 2 := by ring
    have h2 : ((2 : ℝ) + 1) = 3 := by norm_num
    have h3 : ((2 : ℝ) + 1) / 2 = (3 : ℝ) / 2 := by norm_num
    simpa only [Nat.cast_ofNat, h1, h2, h3] using h
  · intro _ n hn
    have h := theorem7_nof_kEval_upper (k := 2) (by omega) G hn
    have h1 : (1 : ℝ) + (2 : ℝ)⁻¹ = (3 : ℝ) / 2 := by norm_num
    have h2 : (1 : ℝ) + (2 : ℝ) = 3 := by norm_num
    change ((Protocol.ecomplexityFun (kEvalFun 2 (Fin n → G))).toNat : ℝ) ≤ _
    simp only [Nat.cast_ofNat, h1, h2] at h
    linarith

end ProbabilisticMethod

section AcyclicExample

/-- **Section 2.4 (`example15Hypergraph` acyclic set)**: The subset `S = {0, 1, 2} ⊆ Fin 4` is an
acyclic set of `example15Hypergraph`, hence `Θ(H_{cor, 𝔽_2}) ≥ 3`. -/
public lemma example15_acyclicSet :
    example15Hypergraph.IsAcyclicSet (by omega : 2 ≤ 3) ({0, 1, 2} : Set (Fin 4)) := by
  let S : Set (Fin 4) := {0, 1, 2}
  have hedge_eq : ∀ u v : {x : Fin 4 // x ∈ S},
      ((example15Hypergraph.induce S).assocDigraph (by omega : 2 ≤ 3)).Adj u v →
      u.1 = 0 ∧ v.1 = 2 := by
    rintro u v ⟨e, he, hu, hv⟩
    have he' : (Subtype.val ∘ e) ∈ example15Hypergraph.edges := he
    rw [mem_example15Hypergraph_edges_iff] at he'
    have hu_eq : u.1 = e 0 := congrArg Subtype.val hu.symm
    have hv_eq : v.1 = e 1 := congrArg Subtype.val hv.symm
    have he2 := (e 2).2
    rcases he' with h | h | h | h
    · refine ⟨?_, ?_⟩
      · rw [hu_eq]; exact congrFun h 0
      · rw [hv_eq]; exact congrFun h 1
    · exfalso
      have hval : (e 1).1 = 3 := congrFun h 1
      have hm := (e 1).2
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hm | hm | hm <;> simp [hval] at hm
    · exfalso
      have hval : (e 2).1 = 3 := congrFun h 2
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at he2
      rcases he2 with hm | hm | hm <;> simp [hval] at hm
    · exfalso
      have hval : (e 0).1 = 3 := congrFun h 0
      have hm := (e 0).2
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hm | hm | hm <;> simp [hval] at hm
  intro x hcycle
  have h02 : ∀ {a b : {x : Fin 4 // x ∈ S}},
      Relation.TransGen ((example15Hypergraph.induce S).assocDigraph (by omega : 2 ≤ 3)).Adj a b →
      a.1 = 0 ∧ b.1 = 2 := by
    intro a b h
    induction h with
    | single hab => exact hedge_eq _ _ hab
    | @tail b c _ hbc ih => exact ⟨ih.1, (hedge_eq _ _ hbc).2⟩
  have hx := h02 hcycle
  exact absurd (hx.1.symm.trans hx.2) (by decide)

/-- **Section 2.4 corollary**: `3 ≤ Θ(H_{cor, 𝔽_2})` via the acyclic set `{0, 1, 2}`. -/
public theorem shannonCapacity_cornerHypergraph_zmod2_ge_three :
    (3 : ℝ) ≤ (cornerHypergraph (ZMod 2)).shannonCapacity := by
  rw [example15_iso.shannonCapacity_eq]
  have h := DirectedUniformHypergraph.card_le_shannonCapacity_of_isAcyclicSet (by omega : 2 ≤ 3)
    example15Hypergraph ({0, 1, 2} : Finset (Fin 4)) (by
      simpa [Finset.coe_insert, Finset.coe_singleton] using example15_acyclicSet)
  simpa using h

end AcyclicExample

section ExplicitDegenerations

private def encodeZMod3Pair (p : ZMod 3 × ZMod 3) : Fin 9 :=
  ⟨3 * p.1.val + p.2.val, by have := p.1.val_lt; have := p.2.val_lt; omega⟩

private def decodeZMod3Pair (i : Fin 9) : ZMod 3 × ZMod 3 :=
  (((i.1 / 3 : ℕ) : ZMod 3), ((i.1 % 3 : ℕ) : ZMod 3))

private def encodeZMod2Pow2 (p : Fin 2 → ZMod 2) : Fin 4 :=
  ⟨2 * (p 0).val + (p 1).val, by have := (p 0).val_lt; have := (p 1).val_lt; omega⟩

private def decodeZMod2Pow2 (i : Fin 4) : Fin 2 → ZMod 2 :=
  ![((i.1 / 2 : ℕ) : ZMod 2), ((i.1 % 2 : ℕ) : ZMod 2)]

private def encodeZMod2Pow2Pair (p : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) : Fin 16 :=
  ⟨4 * (encodeZMod2Pow2 p.1).1 + (encodeZMod2Pow2 p.2).1, by
    have := (encodeZMod2Pow2 p.1).isLt
    have := (encodeZMod2Pow2 p.2).isLt
    omega⟩

private def decodeZMod2Pow2Pair (i : Fin 16) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) :=
  (decodeZMod2Pow2 ⟨i.1 / 4, by omega⟩, decodeZMod2Pow2 ⟨i.1 % 4, by omega⟩)

private def encodeZMod2Pow3 (p : Fin 3 → ZMod 2) : Fin 8 :=
  ⟨4 * (p 0).val + 2 * (p 1).val + (p 2).val, by
    have := (p 0).val_lt; have := (p 1).val_lt; have := (p 2).val_lt; omega⟩

private def decodeZMod2Pow3 (i : Fin 8) : Fin 3 → ZMod 2 :=
  ![((i.1 / 4 : ℕ) : ZMod 2), (((i.1 / 2) % 2 : ℕ) : ZMod 2), ((i.1 % 2 : ℕ) : ZMod 2)]

private def encodeZMod2Pow3Pair (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Fin 64 :=
  ⟨8 * (encodeZMod2Pow3 p.1).1 + (encodeZMod2Pow3 p.2).1, by
    have := (encodeZMod2Pow3 p.1).isLt
    have := (encodeZMod2Pow3 p.2).isLt
    omega⟩

private def decodeZMod2Pow3Pair (i : Fin 64) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (decodeZMod2Pow3 ⟨i.1 / 8, by omega⟩, decodeZMod2Pow3 ⟨i.1 % 8, by omega⟩)

private lemma decode_encodeZMod2Pow2 :
    ∀ p : Fin 2 → ZMod 2, decodeZMod2Pow2 (encodeZMod2Pow2 p) = p := by
  decide

private lemma decode_encodeZMod2Pow3 :
    ∀ p : Fin 3 → ZMod 2, decodeZMod2Pow3 (encodeZMod2Pow3 p) = p := by
  decide

private def s3Finset : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7}

private def u1_3 : Fin 9 → ℤ := ![-1, 1, 0, 1, 0, -1, 2, -2, 0]
private def u2_3 : Fin 9 → ℤ := ![-1, -2, -1, 2, 0, 0, 1, 1, 0]
private def u3_3 : Fin 9 → ℤ := fun v => -(u1_3 v + u2_3 v)

private def s4Finset : Finset (Fin 16) := {1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 15}

private def u1_4 : Fin 16 → ℤ := ![0, -1, 1, 0, 0, 3, -3, 0, 2, 0, 0, -2, -1, -1, 0, 2]
private def u2_4 : Fin 16 → ℤ := ![0, -1, -3, 0, -1, 2, 1, 0, 3, 0, 0, 2, -1, 0, 0, -2]
private def u3_4 : Fin 16 → ℤ := fun v => -(u1_4 v + u2_4 v)

private def s8Finset : Finset (Fin 64) :=
  {0, 1, 2, 5, 7, 12, 13, 14, 15, 17, 19, 22, 23, 24, 25, 27, 29, 30, 32, 34, 35, 36, 37, 39,
    40, 41, 43, 44, 47, 49, 50, 52, 53, 54, 56, 57, 58, 60, 62}

private def u1_8 : Fin 64 → ℤ :=
  ![12, -2, -8, 0, 0, -3, 0, 1, 0, 0, 0, 0, -13, 3, 5, 5, 0, 6, 0, -20, 0, 0, 7, 7, -3, 14, 0,
    -2, 0, 3, -12, 0, -7, 0, -2, 19, 2, -4, 0, -8, 6, 3, 0, -15, 4, 0, 0, 2, 0, -2, -1, 0, 2,
    -3, 4, 0, 6, -5, 1, 0, -1, 0, -1, 0]

private def u2_8 : Fin 64 → ℤ :=
  ![14, -2, 3, 0, 0, -8, 0, 9, 0, 0, 0, 0, 4, 1, 8, 0, 0, 1, 0, 15, 0, 0, 0, 2, 3, 5, 0, -14, 0,
    4, 5, 0, 0, 0, -10, -30, 2, 0, 0, 1, -3, 2, 0, 11, -5, 0, 0, -5, 0, 13, -3, 0, -3, -1, -2,
    0, 0, -5, 0, 0, -4, 0, -8, 0]

private def u3_8 : Fin 64 → ℤ := fun v => -(u1_8 v + u2_8 v)

/-- Shared helper: construct a combinatorial degeneration subset of `cornerHypergraph G` from an
encoded vertex subset `sFin` and weights `(u1, u2, -(u1 + u2))`. -/
private lemma corner_combDegen_of_weights {G : Type*} [AddCommGroup G] [Finite G]
    {N : ℕ} (enc : G × G → Fin N) (dec : Fin N → G × G)
    (hdec_enc : ∀ x : Fin N, enc (dec x) = x) (sFin : Finset (Fin N)) (u1 u2 : Fin N → ℤ)
    (hchk : ∀ x y lam : G, lam ≠ 0 →
      enc (x, y) ∈ sFin → enc (x + lam, y) ∈ sFin → enc (x, y + lam) ∈ sFin →
      0 < u1 (enc (x, y)) + u2 (enc (x + lam, y)) +
        -(u1 (enc (x, y + lam)) + u2 (enc (x, y + lam)))) :
    ∃ S : Finset (G × G),
      (cornerHypergraph G).IsCombDegenSubset (S : Set (G × G)) ∧ S.card = sFin.card := by
  classical
  let S : Finset (G × G) := sFin.image dec
  have hScard : S.card = sFin.card := by
    rw [Finset.card_image_of_injOn]
    intro a _ b _ heq
    have h := congrArg enc heq
    simpa [hdec_enc] using h
  let u : Fin 3 → (G × G) → ℤ :=
    ![fun p => u1 (enc p), fun p => u2 (enc p), fun p => -(u1 (enc p) + u2 (enc p))]
  have hdiag : ∀ p : G × G, p ∈ S → ∑ i : Fin 3, u i p = 0 := by
    intro p _
    rw [Fin.sum_univ_three]
    simp [u]
  have hSmem : ∀ p : G × G, p ∈ S → enc p ∈ sFin := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rwa [hdec_enc]
  have hedge : ∀ e ∈ (cornerHypergraph G).edges, (∀ i : Fin 3, e i ∈ S) →
      0 < ∑ i : Fin 3, u i (e i) := by
    rintro e ⟨x, y, lam, hlam, h0, h1, h2⟩ hall
    rw [Fin.sum_univ_three]
    have hx0 := hSmem _ (h0 ▸ hall 0)
    have hx1 := hSmem _ (h1 ▸ hall 1)
    have hx2 := hSmem _ (h2 ▸ hall 2)
    simpa [u, h0, h1, h2] using hchk x y lam hlam hx0 hx1 hx2
  exact ⟨S, DirectedUniformHypergraph.isCombDegenSubset_of_induced (by omega) _ _ u hdiag hedge,
    hScard⟩

/-- Explicit size-`7` combinatorial degeneration subset for `cornerHypergraph (ZMod 3)`. -/
private lemma exists_combDegen_zmod3 :
    ∃ S : Finset (ZMod 3 × ZMod 3),
      (cornerHypergraph (ZMod 3)).IsCombDegenSubset (S : Set (ZMod 3 × ZMod 3)) ∧ S.card = 7 := by
  have hdec_enc : ∀ x : Fin 9, encodeZMod3Pair (decodeZMod3Pair x) = x := by decide
  have hedge_dec : ∀ (x y lam : ZMod 3), lam ≠ 0 →
      encodeZMod3Pair (x, y) ∈ s3Finset →
      encodeZMod3Pair (x + lam, y) ∈ s3Finset →
      encodeZMod3Pair (x, y + lam) ∈ s3Finset →
      0 < u1_3 (encodeZMod3Pair (x, y)) + u2_3 (encodeZMod3Pair (x + lam, y)) +
        -(u1_3 (encodeZMod3Pair (x, y + lam)) + u2_3 (encodeZMod3Pair (x, y + lam))) := by
    decide
  obtain ⟨S, hS, hSc⟩ := corner_combDegen_of_weights encodeZMod3Pair decodeZMod3Pair
    hdec_enc s3Finset u1_3 u2_3 hedge_dec
  exact ⟨S, hS, hSc.trans (by decide)⟩

/-- **Theorem 25**: `7 ≤ β(H_{cor, 𝔽_3})`. -/
public theorem theorem25_beta_zmod3 : 7 ≤ (cornerHypergraph (ZMod 3)).betaParam := by
  obtain ⟨S, hS, hScard⟩ := exists_combDegen_zmod3
  rw [← hScard]
  exact DirectedUniformHypergraph.card_le_betaParam hS

private theorem zmod2_pow2_witness_check :
    ∀ x y lam : Fin 4, lam ≠ 0 →
      (⟨4 * x.1 + y.1, by omega⟩ : Fin 16) ∈ s4Finset →
      (⟨4 * (x.1 ^^^ lam.1) + y.1, by
        have hx : x.1 < 2 ^ 2 := x.isLt; have hl : lam.1 < 2 ^ 2 := lam.isLt
        have hlt := Nat.xor_lt_two_pow hx hl
        omega⟩ : Fin 16) ∈ s4Finset →
      (⟨4 * x.1 + (y.1 ^^^ lam.1), by
        have hy : y.1 < 2 ^ 2 := y.isLt; have hl : lam.1 < 2 ^ 2 := lam.isLt
        have hlt := Nat.xor_lt_two_pow hy hl
        omega⟩ : Fin 16) ∈ s4Finset →
      0 < u1_4 ⟨4 * x.1 + y.1, by omega⟩ +
        u2_4 ⟨4 * (x.1 ^^^ lam.1) + y.1, by
          have hx : x.1 < 2 ^ 2 := x.isLt; have hl : lam.1 < 2 ^ 2 := lam.isLt
          have hlt := Nat.xor_lt_two_pow hx hl
          omega⟩ +
        u3_4 ⟨4 * x.1 + (y.1 ^^^ lam.1), by
          have hy : y.1 < 2 ^ 2 := y.isLt; have hl : lam.1 < 2 ^ 2 := lam.isLt
          have hlt := Nat.xor_lt_two_pow hy hl
          omega⟩ := by
  decide

private theorem zmod2_pow3_witness_check :
    ∀ x y lam : Fin 8, lam ≠ 0 →
      (⟨8 * x.1 + y.1, by omega⟩ : Fin 64) ∈ s8Finset →
      (⟨8 * (x.1 ^^^ lam.1) + y.1, by
        have hx : x.1 < 2 ^ 3 := x.isLt; have hl : lam.1 < 2 ^ 3 := lam.isLt
        have hlt := Nat.xor_lt_two_pow hx hl
        omega⟩ : Fin 64) ∈ s8Finset →
      (⟨8 * x.1 + (y.1 ^^^ lam.1), by
        have hy : y.1 < 2 ^ 3 := y.isLt; have hl : lam.1 < 2 ^ 3 := lam.isLt
        have hlt := Nat.xor_lt_two_pow hy hl
        omega⟩ : Fin 64) ∈ s8Finset →
      0 < u1_8 ⟨8 * x.1 + y.1, by omega⟩ +
        u2_8 ⟨8 * (x.1 ^^^ lam.1) + y.1, by
          have hx : x.1 < 2 ^ 3 := x.isLt; have hl : lam.1 < 2 ^ 3 := lam.isLt
          have hlt := Nat.xor_lt_two_pow hx hl
          omega⟩ +
        u3_8 ⟨8 * x.1 + (y.1 ^^^ lam.1), by
          have hy : y.1 < 2 ^ 3 := y.isLt; have hl : lam.1 < 2 ^ 3 := lam.isLt
          have hlt := Nat.xor_lt_two_pow hy hl
          omega⟩ := by
  decide

private lemma encodeZMod2Pow2_add :
    ∀ a b : Fin 2 → ZMod 2,
      (encodeZMod2Pow2 (a + b)).1 = (encodeZMod2Pow2 a).1 ^^^ (encodeZMod2Pow2 b).1 := by
  decide

private lemma encodeZMod2Pow3_add :
    ∀ a b : Fin 3 → ZMod 2,
      (encodeZMod2Pow3 (a + b)).1 = (encodeZMod2Pow3 a).1 ^^^ (encodeZMod2Pow3 b).1 := by
  decide

/-- **Theorem 26 (part 1)**: `11 ≤ β(H_{cor, 𝔽_2}^{⊠ 2})`. -/
public theorem theorem26_beta_zmod2_sq :
    11 ≤ ((cornerHypergraph (ZMod 2)).strongPow 2).betaParam := by
  rw [← (cornerHypergraphPowIso (ZMod 2) 2).betaParam_eq (by omega)]
  have hdec_enc : ∀ x : Fin 16, encodeZMod2Pow2Pair (decodeZMod2Pow2Pair x) = x := by decide
  obtain ⟨S, hcomb, hSc⟩ := corner_combDegen_of_weights encodeZMod2Pow2Pair decodeZMod2Pow2Pair
    hdec_enc s4Finset u1_4 u2_4 fun x y lam hlam hx0 hx1 hx2 => by
      have hlam' : encodeZMod2Pow2 lam ≠ 0 := by
        intro h0'
        apply hlam
        have h' := congrArg decodeZMod2Pow2 h0'
        have hzero : decodeZMod2Pow2 0 = 0 := by decide
        rw [decode_encodeZMod2Pow2, hzero] at h'
        exact h'
      have he0 : encodeZMod2Pow2Pair (x, y) =
          ⟨4 * (encodeZMod2Pow2 x).1 + (encodeZMod2Pow2 y).1, by
            have := (encodeZMod2Pow2 x).isLt; have := (encodeZMod2Pow2 y).isLt; omega⟩ := rfl
      have he1 : encodeZMod2Pow2Pair (x + lam, y) =
          ⟨4 * ((encodeZMod2Pow2 x).1 ^^^ (encodeZMod2Pow2 lam).1) + (encodeZMod2Pow2 y).1, by
            have hx : (encodeZMod2Pow2 x).1 < 2 ^ 2 := (encodeZMod2Pow2 x).isLt
            have hl : (encodeZMod2Pow2 lam).1 < 2 ^ 2 := (encodeZMod2Pow2 lam).isLt
            have hlt := Nat.xor_lt_two_pow hx hl
            have hy := (encodeZMod2Pow2 y).isLt
            omega⟩ := by
        ext; simp [encodeZMod2Pow2Pair, encodeZMod2Pow2_add]
      have he2 : encodeZMod2Pow2Pair (x, y + lam) =
          ⟨4 * (encodeZMod2Pow2 x).1 + ((encodeZMod2Pow2 y).1 ^^^ (encodeZMod2Pow2 lam).1), by
            have hy : (encodeZMod2Pow2 y).1 < 2 ^ 2 := (encodeZMod2Pow2 y).isLt
            have hl : (encodeZMod2Pow2 lam).1 < 2 ^ 2 := (encodeZMod2Pow2 lam).isLt
            have hlt := Nat.xor_lt_two_pow hy hl
            have hx := (encodeZMod2Pow2 x).isLt
            omega⟩ := by
        ext; simp [encodeZMod2Pow2Pair, encodeZMod2Pow2_add]
      rw [he0] at hx0; rw [he1] at hx1; rw [he2] at hx2
      have hres := zmod2_pow2_witness_check (encodeZMod2Pow2 x) (encodeZMod2Pow2 y)
        (encodeZMod2Pow2 lam) hlam' hx0 hx1 hx2
      simpa [u3_4, he0, he1, he2] using hres
  have hScard : S.card = 11 := hSc.trans (by decide)
  rw [← hScard]
  exact DirectedUniformHypergraph.card_le_betaParam hcomb

private lemma exists_combDegen_zmod2_cube :
    ∃ S : Finset ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)),
      (cornerHypergraph (Fin 3 → ZMod 2)).IsCombDegenSubset
        (S : Set ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) ∧ S.card = 39 := by
  have hdec_enc : ∀ x : Fin 64, encodeZMod2Pow3Pair (decodeZMod2Pow3Pair x) = x := by decide
  obtain ⟨S, hcomb, hSc⟩ := corner_combDegen_of_weights encodeZMod2Pow3Pair decodeZMod2Pow3Pair
    hdec_enc s8Finset u1_8 u2_8 fun x y lam hlam hx0 hx1 hx2 => by
      have hlam' : encodeZMod2Pow3 lam ≠ 0 := by
        intro h0'
        apply hlam
        have h' := congrArg decodeZMod2Pow3 h0'
        have hzero : decodeZMod2Pow3 0 = 0 := by decide
        rw [decode_encodeZMod2Pow3, hzero] at h'
        exact h'
      have he0 : encodeZMod2Pow3Pair (x, y) =
          ⟨8 * (encodeZMod2Pow3 x).1 + (encodeZMod2Pow3 y).1, by
            have := (encodeZMod2Pow3 x).isLt; have := (encodeZMod2Pow3 y).isLt; omega⟩ := rfl
      have he1 : encodeZMod2Pow3Pair (x + lam, y) =
          ⟨8 * ((encodeZMod2Pow3 x).1 ^^^ (encodeZMod2Pow3 lam).1) + (encodeZMod2Pow3 y).1, by
            have hx : (encodeZMod2Pow3 x).1 < 2 ^ 3 := (encodeZMod2Pow3 x).isLt
            have hl : (encodeZMod2Pow3 lam).1 < 2 ^ 3 := (encodeZMod2Pow3 lam).isLt
            have hlt := Nat.xor_lt_two_pow hx hl
            have hy := (encodeZMod2Pow3 y).isLt
            omega⟩ := by
        ext; simp [encodeZMod2Pow3Pair, encodeZMod2Pow3_add]
      have he2 : encodeZMod2Pow3Pair (x, y + lam) =
          ⟨8 * (encodeZMod2Pow3 x).1 + ((encodeZMod2Pow3 y).1 ^^^ (encodeZMod2Pow3 lam).1), by
            have hy : (encodeZMod2Pow3 y).1 < 2 ^ 3 := (encodeZMod2Pow3 y).isLt
            have hl : (encodeZMod2Pow3 lam).1 < 2 ^ 3 := (encodeZMod2Pow3 lam).isLt
            have hlt := Nat.xor_lt_two_pow hy hl
            have hx := (encodeZMod2Pow3 x).isLt
            omega⟩ := by
        ext; simp [encodeZMod2Pow3Pair, encodeZMod2Pow3_add]
      rw [he0] at hx0; rw [he1] at hx1; rw [he2] at hx2
      have hres := zmod2_pow3_witness_check (encodeZMod2Pow3 x) (encodeZMod2Pow3 y)
        (encodeZMod2Pow3 lam) hlam' hx0 hx1 hx2
      simpa [u3_8, he0, he1, he2] using hres
  exact ⟨S, hcomb, hSc.trans (by decide)⟩

/-- **Theorem 26 (part 2)**: `39 ≤ β(H_{cor, 𝔽_2}^{⊠ 3})`. -/
public theorem theorem26_beta_zmod2_cube :
    39 ≤ ((cornerHypergraph (ZMod 2)).strongPow 3).betaParam := by
  rw [← (cornerHypergraphPowIso (ZMod 2) 3).betaParam_eq (by omega)]
  obtain ⟨S, hS, hScard⟩ := exists_combDegen_zmod2_cube
  rw [← hScard]
  exact DirectedUniformHypergraph.card_le_betaParam hS

/-- **Theorem 4 & Theorem 25**: For `G = 𝔽_3`:
1. `Θ(H_{cor, 𝔽_3}) ≥ 7`,
2. `7^n / (n + 1)^7 ≤ r_∠(𝔽_3^n)` for every `n : ℕ`,
3. `D_3(Eval_{𝔽_3^n}) ≤ 0.37 n + 7 log₂(n + 1) + log₂ n + 7` for `n ≥ 1`. -/
public theorem theorem4_zmod3_bounds :
    (7 : ℝ) ≤ (cornerHypergraph (ZMod 3)).shannonCapacity ∧
    (∀ n : ℕ, (7 : ℝ) ^ n / ((n : ℝ) + 1) ^ 7 ≤ (cornerFreeNum (Fin n → ZMod 3) : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      ((Protocol.ecomplexityFun (evalFun (Fin n → ZMod 3))).toNat : ℝ) ≤
        (37 / 100 : ℝ) * (n : ℝ) + 7 * Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 n + 7) := by
  obtain ⟨S, hS, hScard⟩ := exists_combDegen_zmod3
  have hcap : (7 : ℝ) ≤ (cornerHypergraph (ZMod 3)).shannonCapacity := by
    have h := DirectedUniformHypergraph.card_le_shannonCapacity_of_combDegen
      (cornerHypergraph (ZMod 3)) S hS
    simpa [hScard] using h
  have hr : ∀ n : ℕ, (7 : ℝ) ^ n / ((n : ℝ) + 1) ^ 7 ≤ (cornerFreeNum (Fin n → ZMod 3) : ℝ) := by
    intro n
    rw [cornerFreeNum_pow_eq_indepNum_strongPow (ZMod 3) n]
    have hrem := DirectedUniformHypergraph.card_pow_div_le_indepNum_strongPow
      (cornerHypergraph (ZMod 3)) S hS n
    simpa [hScard] using hrem
  refine ⟨hcap, hr, ?_⟩
  intro n hn
  have hev := (lemma17_eval_bounds (Fin n → ZMod 3)).2.2
  have hcol := (cornerColorNum_bounds (ZMod 3) hn).2
  have hc_pos : (0 : ℝ) < cornerColorNum (Fin n → ZMod 3) :=
    Nat.cast_pos.mpr (one_le_cornerColorNum (Fin n → ZMod 3))
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_3_lt : Real.logb 2 3 ≤ 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3),
      Real.rpow_two]
    norm_num
  have hlog2_3_nn : 0 ≤ Real.logb 2 3 :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 3)
  have hc_le : (cornerColorNum (Fin n → ZMod 3) : ℝ) ≤
      8 * (n : ℝ) * ((n : ℝ) + 1) ^ 7 * ((9 : ℝ) / 7) ^ n := by
    let L : ℝ := (7 : ℝ) ^ n / ((n : ℝ) + 1) ^ 7
    have hLpos : 0 < L := by positivity
    have hnum_nn : 0 ≤ 4 * ((n : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ (2 * n) *
        Real.logb 2 (Fintype.card (ZMod 3))) := by
      simp only [ZMod.card, Nat.cast_ofNat]
      positivity
    have hdiv := div_le_div_of_nonneg_left hnum_nn hLpos (hr n)
    refine hcol.trans (hdiv.trans ?_)
    have hnum_le : 4 * ((n : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ (2 * n) *
          Real.logb 2 (Fintype.card (ZMod 3))) ≤
        8 * (n : ℝ) * (9 : ℝ) ^ n := by
      simp only [ZMod.card, Nat.cast_ofNat]
      have hpow9 : (3 : ℝ) ^ (2 * n) = (9 : ℝ) ^ n := by
        rw [pow_mul]
        norm_num
      rw [hpow9]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (9 : ℝ) ^ n by positivity]
    calc 4 * ((n : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ (2 * n) *
            Real.logb 2 (Fintype.card (ZMod 3))) / L
        ≤ (8 * (n : ℝ) * (9 : ℝ) ^ n) / L := div_le_div_of_nonneg_right hnum_le hLpos.le
      _ = 8 * (n : ℝ) * ((n : ℝ) + 1) ^ 7 * ((9 : ℝ) / 7) ^ n := by
          dsimp [L]
          rw [div_pow]
          field_simp
  have hlog97 : Real.logb 2 ((9 : ℝ) / 7) ≤ 37 / 100 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (9 : ℝ) / 7)]
    have hpow_lt : ((9 : ℝ) / 7) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (37 : ℕ) := by norm_num
    have hrpow : (((9 : ℝ) / 7) ^ (100 : ℕ)) ^ ((100 : ℝ)⁻¹) ≤
        ((2 : ℝ) ^ (37 : ℕ)) ^ ((100 : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hpow_lt (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      mul_inv_cancel₀ (by norm_num : (100 : ℝ) ≠ 0), Real.rpow_one,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat] at hrpow
    simpa [show (37 : ℝ) * (100 : ℝ)⁻¹ = (37 : ℝ) / 100 by ring] using hrpow
  have hlogc : Real.logb 2 (cornerColorNum (Fin n → ZMod 3)) ≤
      3 + Real.logb 2 n + 7 * Real.logb 2 ((n : ℝ) + 1) + (37 / 100 : ℝ) * (n : ℝ) := by
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hc_pos hc_le
    have h8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) hnpos.ne', h8, Real.logb_pow, Real.logb_pow] at hlog_le
    have hmul : (n : ℝ) * Real.logb 2 ((9 : ℝ) / 7) ≤ (n : ℝ) * (37 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog97 hnpos.le
    linarith
  linarith

/-- **Theorem 26 & Theorem 3**: For `G = 𝔽_2`:
1. `39^{1/3} ≤ Θ(H_{cor, 𝔽_2})`,
2. `39^{n/3} / (39 * (n + 1)^{39}) ≤ r_∠(𝔽_2^n)` for every `n : ℕ`,
3. `D_3(Eval_{𝔽_2^n}) ≤ 0.24 n + 39 log₂(n + 1) + log₂ n + 12` for `n ≥ 1`. -/
public theorem theorem3_zmod2_bounds :
    (39 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ (cornerHypergraph (ZMod 2)).shannonCapacity ∧
    (∀ n : ℕ, (39 : ℝ) ^ ((n : ℝ) / 3) / (39 * ((n : ℝ) + 1) ^ 39) ≤
      (cornerFreeNum (Fin n → ZMod 2) : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      ((Protocol.ecomplexityFun (evalFun (Fin n → ZMod 2))).toNat : ℝ) ≤
        (24 / 100 : ℝ) * (n : ℝ) + 39 * Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 n + 12) := by
  obtain ⟨S, hS, hScard⟩ := exists_combDegen_zmod2_cube
  have hcap_cube : (39 : ℝ) ≤ ((cornerHypergraph (ZMod 2)).strongPow 3).shannonCapacity := by
    rw [← (cornerHypergraphPowIso (ZMod 2) 3).shannonCapacity_eq]
    have h := DirectedUniformHypergraph.card_le_shannonCapacity_of_combDegen
      (cornerHypergraph (Fin 3 → ZMod 2)) S hS
    simpa [hScard] using h
  have hcap : (39 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ (cornerHypergraph (ZMod 2)).shannonCapacity := by
    rw [DirectedUniformHypergraph.shannonCapacity_strongPow _ (by omega)] at hcap_cube
    have hpow := Real.rpow_le_rpow (by norm_num) hcap_cube (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ((cornerHypergraph (ZMod 2)).shannonCapacity_nonneg),
      Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_one] at hpow
    exact hpow
  have hr : ∀ n : ℕ, (39 : ℝ) ^ ((n : ℝ) / 3) / (39 * ((n : ℝ) + 1) ^ 39) ≤
      (cornerFreeNum (Fin n → ZMod 2) : ℝ) := by
    intro n
    rw [cornerFreeNum_pow_eq_indepNum_strongPow (ZMod 2) n]
    let q : ℕ := n / 3
    let rem : ℕ := n % 3
    have hrem_lt : rem < 3 := Nat.mod_lt n (by omega)
    have hdecomp : 3 * q + rem = n := Nat.div_add_mod n 3
    have hmul := DirectedUniformHypergraph.indepNum_strongPow_add (cornerHypergraph (ZMod 2))
      (3 * q) rem
    rw [hdecomp] at hmul
    have hrem1 : 1 ≤ ((cornerHypergraph (ZMod 2)).strongPow rem).indepNum :=
      DirectedUniformHypergraph.one_le_indepNum _
    have hq_le : ((cornerHypergraph (ZMod 2)).strongPow (3 * q)).indepNum ≤
        ((cornerHypergraph (ZMod 2)).strongPow n).indepNum :=
      le_trans (Nat.le_mul_of_pos_right _ hrem1) hmul
    rw [← DirectedUniformHypergraph.indepNum_strongPow_mul (cornerHypergraph (ZMod 2)) 3 q]
      at hq_le
    have hiso_pow := ((cornerHypergraphPowIso (ZMod 2) 3).strongPow q).indepNum_eq
    have hrem_comb := DirectedUniformHypergraph.card_pow_div_le_indepNum_strongPow
      (cornerHypergraph (Fin 3 → ZMod 2)) S hS q
    rw [hScard, hiso_pow] at hrem_comb
    have hq_leR : ((((cornerHypergraph (ZMod 2)).strongPow 3).strongPow q).indepNum : ℝ) ≤
        (((cornerHypergraph (ZMod 2)).strongPow n).indepNum : ℝ) := by
      exact_mod_cast hq_le
    have hden_le : ((q : ℝ) + 1) ^ 39 ≤ ((n : ℝ) + 1) ^ 39 := by
      have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 3
      gcongr
    have h39_ge : (39 : ℝ) ^ ((n : ℝ) / 3) ≤ 39 * (39 : ℝ) ^ q := by
      have hdiv_eq : (n : ℝ) / 3 = (q : ℝ) + (rem : ℝ) / 3 := by
        have hcast : (n : ℝ) = 3 * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdecomp.symm
        rw [hcast]
        ring
      rw [hdiv_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 39), Real.rpow_natCast]
      have hrem_le1 : (rem : ℝ) / 3 ≤ 1 := by
        have : (rem : ℝ) ≤ 3 := by exact_mod_cast hrem_lt.le
        linarith
      have h39_rpow : (39 : ℝ) ^ ((rem : ℝ) / 3) ≤ 39 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 39) hrem_le1
      rw [mul_comm (39 : ℝ) ((39 : ℝ) ^ q)]
      exact mul_le_mul_of_nonneg_left h39_rpow (by positivity)
    calc (39 : ℝ) ^ ((n : ℝ) / 3) / (39 * ((n : ℝ) + 1) ^ 39)
        ≤ (39 * (39 : ℝ) ^ q) / (39 * ((q : ℝ) + 1) ^ 39) := by
          gcongr
      _ = (39 : ℝ) ^ q / ((q : ℝ) + 1) ^ 39 := by
          have h39ne : (39 : ℝ) ≠ 0 := by norm_num
          field_simp [h39ne]
      _ ≤ (((cornerHypergraph (ZMod 2)).strongPow 3).strongPow q).indepNum := hrem_comb
      _ ≤ (((cornerHypergraph (ZMod 2)).strongPow n).indepNum : ℝ) := hq_leR
  refine ⟨hcap, hr, ?_⟩
  intro n hn
  have hev := (lemma17_eval_bounds (Fin n → ZMod 2)).2.2
  have hcol := (cornerColorNum_bounds (ZMod 2) hn).2
  have hc_pos : (0 : ℝ) < cornerColorNum (Fin n → ZMod 2) :=
    Nat.cast_pos.mpr (one_le_cornerColorNum (Fin n → ZMod 2))
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_le : (cornerColorNum (Fin n → ZMod 2) : ℝ) ≤
      156 * (n : ℝ) * ((n : ℝ) + 1) ^ 39 * (4 / (39 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ n := by
    let L : ℝ := (39 : ℝ) ^ ((n : ℝ) / 3) / (39 * ((n : ℝ) + 1) ^ 39)
    have hLpos : 0 < L := by positivity
    have hnum_nn : 0 ≤ 4 * ((n : ℝ) * (Fintype.card (ZMod 2) : ℝ) ^ (2 * n) *
        Real.logb 2 (Fintype.card (ZMod 2))) := by
      simp only [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      positivity
    have hdiv := div_le_div_of_nonneg_left hnum_nn hLpos (hr n)
    refine hcol.trans (hdiv.trans_eq ?_)
    simp only [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one]
    have hpow4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    have hpow39 : (39 : ℝ) ^ ((n : ℝ) / 3) = ((39 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 39)]
      congr 1
      ring
    dsimp [L]
    rw [hpow4, hpow39, div_pow]
    have hne1 : (39 : ℝ) ^ ((3 : ℝ)⁻¹) ≠ 0 := by positivity
    field_simp [hne1]
    ring
  have hlog439 : Real.logb 2 (4 / (39 : ℝ) ^ ((3 : ℝ)⁻¹)) ≤ 24 / 100 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    have hpow75 : (4 / (39 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ (75 : ℝ) ≤ (2 : ℝ) ^ (18 : ℝ) := by
      rw [Real.div_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 39)]
      have hexp : (3 : ℝ)⁻¹ * 75 = (25 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast, show (75 : ℝ) = ((75 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_le_iff₀ (by positivity)]
      norm_num
    have hinv75 := Real.rpow_le_rpow (by positivity) hpow75 (by norm_num : (0 : ℝ) ≤ (75 : ℝ)⁻¹)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ (by norm_num : (75 : ℝ) ≠ 0), Real.rpow_one] at hinv75
    simpa [show (18 : ℝ) * (75 : ℝ)⁻¹ = (24 : ℝ) / 100 by norm_num] using hinv75
  have hlogc : Real.logb 2 (cornerColorNum (Fin n → ZMod 2)) ≤
      8 + Real.logb 2 n + 39 * Real.logb 2 ((n : ℝ) + 1) + (24 / 100 : ℝ) * (n : ℝ) := by
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hc_pos hc_le
    have h156 : Real.logb 2 156 ≤ 8 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 156),
        show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) hnpos.ne', Real.logb_pow, Real.logb_pow] at hlog_le
    have hmul : (n : ℝ) * Real.logb 2 (4 / (39 : ℝ) ^ ((3 : ℝ)⁻¹)) ≤
        (n : ℝ) * (24 / 100 : ℝ) := mul_le_mul_of_nonneg_left hlog439 hnpos.le
    linarith
  linarith

end ExplicitDegenerations

section FormalizationNoteWitnesses

/-- **Formalization Note witness (Proposition 16, `paper.md:243-247`)**:
Proposition 16's literal `c_∠(G^n) ≤ c * n * |G|^{2n} * log₂ |G| / r_∠(G^n)` requires both
`Nontrivial G` and `1 ≤ n`: for the trivial group `G = PUnit` (`|G| = 1`, `log₂ |G| = 0`), the
RHS vanishes for every constant `c`, whereas `c_∠(G^n) = 1`. -/
public theorem prop16_trivial_group_counterexample (c : ℝ) :
    c * ((1 : ℕ) : ℝ) * (Fintype.card (Fin 1 → PUnit) : ℝ) ^ (2 * 1) *
        Real.logb 2 (Fintype.card PUnit) / (cornerFreeNum (Fin 1 → PUnit) : ℝ) <
      (cornerColorNum (Fin 1 → PUnit) : ℝ) := by
  have h1 : 1 ≤ cornerColorNum (Fin 1 → PUnit) := one_le_cornerColorNum (Fin 1 → PUnit)
  have hc1 : (1 : ℝ) ≤ (cornerColorNum (Fin 1 → PUnit) : ℝ) := by exact_mod_cast h1
  simp only [Fintype.card_punit, Nat.cast_one, Real.logb_one, mul_zero, zero_div]
  linarith

/-- **Formalization Note witness (Remark 20, `paper.md:292`)**:
The formula printed in `paper.md:292` reads `|G|^{k n} / r_{k,∠}(G^n) ≤ c_{k,∠}(G^n) ≤
n k |G|^n log₂ |G| / r_{k,∠}(G^n)` with `|G|^n` instead of `|G|^{k n}` in the upper bound.
Already for `k = 2`, `n = 2`, `G = ZMod 3`, the left-hand numerator `3^{2·2} = 81` strictly exceeds
the printed right-hand numerator `2 · 2 · 3^2 · log₂ 3 = 36 log₂ 3 ≈ 57.06`. -/
public theorem remark20_missing_k_exponent_counterexample :
    ((2 : ℝ) * 2 * (Fintype.card (ZMod 3) : ℝ) ^ 2 * Real.logb 2 (Fintype.card (ZMod 3))) /
        (kCornerFreeNum 2 (Fin 2 → ZMod 3) : ℝ) <
      ((Fintype.card (ZMod 3) : ℝ) ^ (2 * 2)) / (kCornerFreeNum 2 (Fin 2 → ZMod 3) : ℝ) := by
  have hrpos : 0 < (kCornerFreeNum 2 (Fin 2 → ZMod 3) : ℝ) := by
    rw [kCornerFreeNum_eq_indepNum (by omega)]
    exact Nat.cast_pos.mpr (DirectedUniformHypergraph.one_le_indepNum _)
  refine div_lt_div_of_pos_right ?_ hrpos
  simp only [ZMod.card, Nat.cast_ofNat]
  have hlog : Real.logb 2 3 < 9 / 4 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)]
    have h4 : (3 : ℝ) ^ (4 : ℕ) < (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hrpow : ((3 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℝ)⁻¹) < ((2 : ℝ) ^ (9 : ℕ)) ^ ((4 : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (by positivity) h4 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat] at hrpow
    simpa [show (9 : ℝ) * (4 : ℝ)⁻¹ = (9 : ℝ) / 4 by ring] using hrpow
  norm_num at *
  nlinarith

/-- **Formalization Note witness (Lemma 18, `paper.md:263, 267`)**:
If 3-AP-free were literally defined as avoiding three-*element* sets `{x, x + λ, x + 2λ}`
(`λ ≠ 0`), then in `𝔽_2` (`2λ = 0`) the sets `{x, x + λ, x + 2λ} = {x, x + λ}` always have size
`≤ 2`, so every subset of `𝔽_2` would avoid 3-element progressions and have size `2`, giving
`2 · 2 = 4 > 2 = r_∠(𝔽_2)`. By contrast, Mathlib's `ThreeAPFree` excludes `a + c = 2b` with `a ≠ c`,
under which `r_3(𝔽_2) = 1` and Lemma 18 (`2 · 1 = 2 ≤ 2`) holds universally. -/
public theorem lemma18_distinct_three_elem_counterexample_zmod2 :
    (∀ x lam : ZMod 2, ({x, x + lam, x + (lam + lam)} : Finset (ZMod 2)).card < 3) ∧
    (2 * 2 : ℕ) > cornerFreeNum (ZMod 2) := by
  refine ⟨?_, ?_⟩
  · intro x lam
    exact ({x, x + lam, x + (lam + lam)} : Finset (ZMod 2)).card_le_univ.trans_lt (by simp)
  · have hupper : cornerFreeNum (ZMod 2) ≤ 2 := by
      have hle : (cornerHypergraph (ZMod 2)).indepNum ≤ 2 := by
        rw [example15_iso.indepNum_eq]
        obtain ⟨S, hS, hScard⟩ :=
          DirectedUniformHypergraph.exists_isIndepSet_card_eq_indepNum example15Hypergraph
        rw [← hScard]
        by_contra h3
        push Not at h3
        have hdec : ∀ T : Finset (Fin 4), 3 ≤ T.card →
            ∃ e : Fin 3 → Fin 4,
              (e = ![0, 2, 1] ∨ e = ![1, 3, 0] ∨ e = ![2, 0, 3] ∨ e = ![3, 1, 2]) ∧
              ∀ i : Fin 3, e i ∈ T := by
          decide
        obtain ⟨e, he, hall⟩ := hdec S h3
        have hedge : e ∈ example15Hypergraph.edges :=
          (mem_example15Hypergraph_edges_iff e).mpr he
        obtain ⟨i, hi⟩ := hS e hedge
        exact hi (hall i)
      rw [cornerFreeNum_eq_indepNum]
      exact hle
    omega

end FormalizationNoteWitnesses

end Papers.lipics_itcs_2022_48
