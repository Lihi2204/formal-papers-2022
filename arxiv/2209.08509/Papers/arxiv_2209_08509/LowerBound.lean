module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess
public import Papers.arxiv_2209_08509.ExcessDecomposition

/-!
# Sharp Excess Lower Bound for Super-Lacunary Exact Additive Complements

This module formalizes Theorem 1 of Jin-Hui Fang and Csaba Sándor,
*"Additive completition of thin sets"* (`arXiv:2209.08509v1`), inside
`Papers.arxiv_2209_08509` under standard Lean axioms, showing that for any exact additive
complements `A, B ⊆ Set.Ici 1` of positive integers whose increasing enumeration `a_1 < a_2 < ⋯`
satisfies the super-lacunary growth condition `a_{n+1} / (n * a_n) → +∞`, the counting excess
obeys `A(x) * B(x) - x ≥ a^*(x) / A(x) + o(a^*(x) / A(x)^2)` as `x → +∞`.

1. **Discrete and real-threshold eventual lower bounds**: `fang_sandor_thm1_nat_eventually` and
   `fang_sandor_thm1_eventually` establish `a^*(x) / A(x) - ε * (a^*(x) / A(x)^2) ≤ A(x) * B(x) - x`
   for every `ε > 0`.
2. **Little-o and one-indexed `posEnum` formulations**: `fang_sandor_thm1_isLittleO` and
   `fang_sandor_thm1_posEnum` express the remainder in `Asymptotics.IsLittleO` form.
3. **Normalized second-order excess ratio `liminf` nonnegativity**:
   `isBoundedUnder_ge_fangSandorRatio`, `zero_le_liminf_fangSandorRatio_ereal`, and
   `zero_le_liminf_fangSandorRatio_real` prove `liminf_{x → +∞} fangSandorRatio A B x ≥ 0` in both
   `EReal` and `ℝ`.

## Main declarations

- `fang_sandor_thm1_nat_eventually`: discrete eventual lower bound for `X : ℕ`.
- `fang_sandor_thm1_eventually`: real-threshold eventual lower bound for `x : ℝ`.
- `fang_sandor_thm1_isLittleO`: `Asymptotics.IsLittleO` excess lower bound.
- `fang_sandor_thm1_posEnum`: one-indexed `posEnum` formulation of Theorem 1.
- `isBoundedUnder_ge_fangSandorRatio`: lower-boundedness guard for real `Filter.liminf`.
- `zero_le_liminf_fangSandorRatio_ereal`: `EReal` `liminf` nonnegativity of `fangSandorRatio`.
- `zero_le_liminf_fangSandorRatio_real`: `ℝ` `liminf` nonnegativity of `fangSandorRatio`.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2209_08509

section MainTheorem

private lemma tendsto_const_mul_natMaxLe_div_natCount {A : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hlac : IsSuperLacunary A) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun X : ℕ ↦ c * (A.natMaxLe X : ℝ) / (A.natCount X : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((hlac.tendsto_natMaxLe_div_sq_natCount hA) (Filter.Ici_mem_atTop (max (M / c) 1)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((Set.tendsto_natCount_atTop_iff_infinite.mpr hlac.infinite) (Filter.Ici_mem_atTop 1))
  refine ⟨max N₁ N₂, fun X hX ↦ ?_⟩
  have hsq := hN₁ X ((le_max_left N₁ N₂).trans hX)
  have hk1 : (1 : ℝ) ≤ (A.natCount X : ℝ) := by
    exact_mod_cast hN₂ X ((le_max_right N₁ N₂).trans hX)
  have hMc : M / c ≤ (A.natMaxLe X : ℝ) / (A.natCount X : ℝ) ^ 2 :=
    (le_max_left (M / c) 1).trans hsq
  have hdiv_le : (A.natMaxLe X : ℝ) / (A.natCount X : ℝ) ^ 2 ≤
      (A.natMaxLe X : ℝ) / (A.natCount X : ℝ) := by
    rw [sq, div_mul_eq_div_div]
    exact div_le_self (by positivity) hk1
  have hmul := mul_le_mul_of_nonneg_left (hMc.trans hdiv_le) hc.le
  rwa [mul_div_cancel₀ M hc.ne', ← mul_div_assoc] at hmul

private lemma core_excess_step_mul_sub_one {A B : Set ℕ} {N₀ X : ℕ} {v : ℝ}
    (hA : A ⊆ Set.Ici 1) (hB : B ⊆ Set.Ici 1) (hcov : ∀ n ≥ N₀, n ∈ A + B)
    (hk2 : 2 ≤ A.natCount X) (hv0 : 0 ≤ v) (hv_lt : v < (A.natMaxLe X : ℝ))
    (hAv : A.realCount v = A.natCount X - 1) :
    (A.natMaxLe X : ℝ) - (B.natCount (A.natMaxLe X) : ℝ) -
        (A.realCount v * B.realCount v : ℝ) - (1 + (A.natCount X : ℝ) * (N₀ : ℝ)) ≤
      ((A.natCount X : ℝ) - 1) * ((A.natCount X * B.natCount X : ℝ) - (X : ℝ)) := by
  set k := A.natCount X
  set a := A.natMaxLe X
  set w := X - a
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have ha_le : a ≤ X := A.natMaxLe_le X
  have hw_cast : (w : ℝ) = (X : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
  have heq2 := natCount_mul_sub_ge_div_diffExcess_add_tail hA hB hcov (by omega : 1 ≤ k)
  have heq100 := card_diffTriangleSet_sub_le_diffExcess A B X
  have hD := ncard_diffTriangleSet_ge (B := B) hv0 hv_lt hAv
  have hcomb_div :
      ((k : ℝ) * (B.natCount w : ℝ) - (B.natCount a : ℝ) -
        (A.realCount v * B.realCount v : ℝ) - ((w : ℝ) + 1)) / (k : ℝ) ≤
      (Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hchain :
      ((k : ℝ) * (B.natCount w : ℝ) - (B.natCount a : ℝ) -
        (A.realCount v * B.realCount v : ℝ) - ((X : ℝ) - (a : ℝ) + 1)) / (k : ℝ) +
        (B.natCount X : ℝ) - (B.natCount w : ℝ) - (N₀ : ℝ) ≤
      (k * B.natCount X : ℝ) - (X : ℝ) := by
    rw [← hw_cast]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hchain hk_pos.le
  have hsimp : (k : ℝ) * (((k : ℝ) * (B.natCount w : ℝ) - (B.natCount a : ℝ) -
      (A.realCount v * B.realCount v : ℝ) - ((X : ℝ) - (a : ℝ) + 1)) / (k : ℝ) +
      (B.natCount X : ℝ) - (B.natCount w : ℝ) - (N₀ : ℝ)) =
      ((k : ℝ) * (B.natCount X : ℝ) - (X : ℝ)) + ((a : ℝ) - (B.natCount a : ℝ) -
        (A.realCount v * B.realCount v : ℝ) - (1 + (k : ℝ) * (N₀ : ℝ))) := by
    field_simp
    ring
  rw [hsimp] at hmul
  linarith

/-- Discrete eventual lower bound: for exact additive complements `A, B ⊆ Set.Ici 1` with
`IsSuperLacunary A` and every `ε > 0`, eventually for `X : ℕ`,
`a^*(X) / A(X) - ε * (a^*(X) / A(X)^2) ≤ A(X) * B(X) - X`. -/
theorem fang_sandor_thm1_nat_eventually {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (hAB : A.IsExactAdditiveComplement B) (hlac : IsSuperLacunary A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      (A.natMaxLe X : ℝ) / (A.natCount X : ℝ) -
        ε * ((A.natMaxLe X : ℝ) / (A.natCount X : ℝ) ^ 2) ≤
      (A.natCount X * B.natCount X : ℝ) - (X : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Set.isAdditiveComplement_iff.mp (Set.isExactAdditiveComplement_iff.mp hAB).1
  have hcov : ∀ n ≥ N₀, n ∈ A + B := fun n hn ↦ Set.mem_add.mpr (hN₀ n hn)
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  set c : ℝ := δ / 4
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp only [c]; linarith⟩
  have hexact_real :=
    (tendsto_order.mp (Set.isExactAdditiveComplement_iff.mp hAB).2).2 2 (by norm_num)
  have hv_exact : ∀ᶠ X : ℕ in Filter.atTop,
      (A.realCount (c * (A.natMaxLe X : ℝ) / (A.natCount X : ℝ)) *
        B.realCount (c * (A.natMaxLe X : ℝ) / (A.natCount X : ℝ)) : ℝ) /
        (c * (A.natMaxLe X : ℝ) / (A.natCount X : ℝ)) < 2 :=
    (tendsto_const_mul_natMaxLe_div_natCount hA hlac hc_mem.1).eventually hexact_real
  have hexact_nat :=
    (tendsto_order.mp (Set.isExactAdditiveComplement_iff_nat.mp hAB).2).2 (1 + δ / 4) (by linarith)
  have ha_exact : ∀ᶠ X : ℕ in Filter.atTop,
      (A.natCount (A.natMaxLe X) * B.natCount (A.natMaxLe X) : ℝ) /
        (A.natMaxLe X : ℝ) < 1 + δ / 4 :=
    (Set.tendsto_natMaxLe_atTop_of_infinite hlac.infinite).eventually hexact_nat
  filter_upwards
    [(Set.tendsto_natCount_atTop_iff_infinite.mpr hlac.infinite) (Filter.Ici_mem_atTop 2),
      hlac.eventually_realCount_const_mul_natMaxLe_div_natCount hA hc_mem,
      (hlac.tendsto_natMaxLe_div_sq_natCount hA) (Filter.Ici_mem_atTop (4 * ((N₀ : ℝ) + 1) / δ)),
      hv_exact, ha_exact] with X hk2 hAv hsq_big hv_lt2 ha_lt
  set k := A.natCount X
  set a := A.natMaxLe X
  set v : ℝ := c * (a : ℝ) / (k : ℝ)
  have hk2_nat : 2 ≤ k := hk2
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    exact_mod_cast one_le_natMaxLe_of_natCount_pos hA (by omega : 0 < k)
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hv_lt_a : v < (a : ℝ) := by
    dsimp only [v]
    rw [div_lt_iff₀ hk_pos]
    nlinarith [hc_mem.2]
  have hcore := core_excess_step_mul_sub_one hA hB hcov hk2_nat hv_pos.le hv_lt_a hAv
  have hv_prod : (A.realCount v * B.realCount v : ℝ) ≤ (δ / 2) * ((a : ℝ) / (k : ℝ)) := by
    have h1 := ((div_lt_iff₀ hv_pos).mp hv_lt2).le
    have h2 : 2 * v = (δ / 2) * ((a : ℝ) / (k : ℝ)) := by
      dsimp only [v, c]
      ring
    linarith
  have hBa_le : (B.natCount a : ℝ) ≤ (1 + δ / 4) * ((a : ℝ) / (k : ℝ)) := by
    rw [A.natCount_natMaxLe X] at ha_lt
    have h1 := ((div_lt_iff₀ ha_pos).mp ha_lt).le
    rw [← mul_div_assoc]
    exact (le_div_iff₀' hk_pos).mpr h1
  have hN0_le : 1 + (k : ℝ) * (N₀ : ℝ) ≤ (δ / 4) * ((a : ℝ) / (k : ℝ)) := by
    have h1 : 4 * ((N₀ : ℝ) + 1) / δ ≤ (a : ℝ) / (k : ℝ) ^ 2 := hsq_big
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (δ / 4) * (k : ℝ) by positivity)
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hL : (δ / 4) * (k : ℝ) * (4 * ((N₀ : ℝ) + 1) / δ) =
        (k : ℝ) * (N₀ : ℝ) + (k : ℝ) := by
      field_simp
    have hR : (δ / 4) * (k : ℝ) * ((a : ℝ) / (k : ℝ) ^ 2) =
        (δ / 4) * ((a : ℝ) / (k : ℝ)) := by
      field_simp
    rw [hL, hR] at h2
    linarith
  have hlow1 : ((k : ℝ) - 1 - δ) * ((a : ℝ) / (k : ℝ)) ≤
      ((k : ℝ) - 1) * ((k * B.natCount X : ℝ) - (X : ℝ)) := by
    have hid_a : (a : ℝ) = (k : ℝ) * ((a : ℝ) / (k : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp
    linarith [hid_a]
  have htarget_mul :
      ((k : ℝ) - 1) * ((a : ℝ) / (k : ℝ) - ε * ((a : ℝ) / (k : ℝ) ^ 2)) ≤
      ((k : ℝ) - 1 - δ) * ((a : ℝ) / (k : ℝ)) := by
    have h_ak_pos : 0 ≤ (a : ℝ) / (k : ℝ) := by positivity
    have hcoeff : (k : ℝ) - 1 - ε * (((k : ℝ) - 1) / (k : ℝ)) ≤ (k : ℝ) - 1 - δ := by
      have hfrac : (1 / 2 : ℝ) ≤ ((k : ℝ) - 1) / (k : ℝ) :=
        (le_div_iff₀ hk_pos).mpr (by linarith)
      nlinarith
    have hrew : ((k : ℝ) - 1) * ((a : ℝ) / (k : ℝ) - ε * ((a : ℝ) / (k : ℝ) ^ 2)) =
        ((k : ℝ) - 1 - ε * (((k : ℝ) - 1) / (k : ℝ))) * ((a : ℝ) / (k : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hcoeff h_ak_pos
  exact le_of_mul_le_mul_left (htarget_mul.trans hlow1) (by linarith : 0 < (k : ℝ) - 1)

/-- Real-threshold eventual lower bound: for exact additive complements `A, B ⊆ Set.Ici 1` with
`IsSuperLacunary A` and every `ε > 0`, eventually for `x : ℝ`,
`a^*(x) / A(x) - ε * (a^*(x) / A(x)^2) ≤ A(x) * B(x) - x`. -/
theorem fang_sandor_thm1_eventually {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (hAB : A.IsExactAdditiveComplement B) (hlac : IsSuperLacunary A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
      (A.maxLe x : ℝ) / (A.realCount x : ℝ) -
        ε * ((A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2) ≤
      (A.realCount x * B.realCount x : ℝ) - x := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (fang_sandor_thm1_nat_eventually hA hB hAB hlac (ε / 2) (by positivity))
  filter_upwards [Filter.eventually_ge_atTop (N₀ : ℝ),
    (hlac.tendsto_maxLe_div_sq_realCount hA) (Filter.Ici_mem_atTop (2 / ε))] with x hxN hsq
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N₀).trans hxN
  have hnat := hN₀ ⌊x⌋₊ (Nat.le_floor hxN)
  have hsq' : 2 / ε ≤ (A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2 := hsq
  rw [A.maxLe_eq_natMaxLe_floor hx0, A.realCount_eq_natCount_floor hx0] at hsq' ⊢
  rw [B.realCount_eq_natCount_floor hx0]
  have h1_le : 1 ≤ (ε / 2) * ((A.natMaxLe ⌊x⌋₊ : ℝ) / (A.natCount ⌊x⌋₊ : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsq' (by positivity : 0 ≤ ε / 2)
    have hε_ne : ε ≠ 0 := hε.ne'
    have hL : (ε / 2) * (2 / ε) = 1 := by field_simp
    rwa [hL] at hmul
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

/-- Fang–Sándor excess lower bound for super-lacunary exact additive complements: if
`A, B ⊆ Set.Ici 1` satisfy `A.IsExactAdditiveComplement B` and `IsSuperLacunary A`, then there
exists `E : ℝ → ℝ` with `E(x) = o(a^*(x) / A(x)^2)` as `x → +∞` such that eventually
`a^*(x) / A(x) + E(x) ≤ A(x) * B(x) - x`. -/
theorem fang_sandor_thm1_isLittleO {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (hAB : A.IsExactAdditiveComplement B) (hlac : IsSuperLacunary A) :
    ∃ E : ℝ → ℝ,
      Asymptotics.IsLittleO Filter.atTop E
        (fun x : ℝ ↦ (A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2) ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        (A.maxLe x : ℝ) / (A.realCount x : ℝ) + E x ≤
          (A.realCount x * B.realCount x : ℝ) - x := by
  let g : ℝ → ℝ := fun x ↦ (A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2
  let E : ℝ → ℝ := fun x ↦
    min 0 (((A.realCount x * B.realCount x : ℝ) - x) - (A.maxLe x : ℝ) / (A.realCount x : ℝ))
  refine ⟨E, Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_,
    Filter.Eventually.of_forall fun x ↦ ?_⟩
  · filter_upwards [fang_sandor_thm1_eventually hA hB hAB hlac c hc] with x hx
    have hg_nonneg : 0 ≤ g x := by dsimp only [g]; positivity
    have hE_nonpos : E x ≤ 0 := min_le_left _ _
    have hE_ge : -c * g x ≤ E x :=
      le_min (by nlinarith) (by dsimp only [g]; linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hg_nonneg, abs_of_nonpos hE_nonpos]
    linarith
  · have hle : E x ≤ ((A.realCount x * B.realCount x : ℝ) - x) -
        (A.maxLe x : ℝ) / (A.realCount x : ℝ) := min_le_right _ _
    linarith

/-- One-indexed `posEnum` formulation of `fang_sandor_thm1_isLittleO` for an infinite
positive-integer set `A ⊆ Set.Ici 1` satisfying `a_{n+1} / (n * a_n) → +∞`. -/
theorem fang_sandor_thm1_posEnum {A B : Set ℕ} (hA : A ⊆ Set.Ici 1) (hB : B ⊆ Set.Ici 1)
    (hAB : A.IsExactAdditiveComplement B) (hA_inf : A.Infinite)
    (hlac : Filter.Tendsto (fun n : ℕ ↦ (posEnum A (n + 1) : ℝ) / ((n : ℝ) * posEnum A n))
      Filter.atTop Filter.atTop) :
    ∃ E : ℝ → ℝ,
      Asymptotics.IsLittleO Filter.atTop E
        (fun x : ℝ ↦ (A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2) ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        (A.maxLe x : ℝ) / (A.realCount x : ℝ) + E x ≤
          (A.realCount x * B.realCount x : ℝ) - x :=
  fang_sandor_thm1_isLittleO hA hB hAB (isSuperLacunary_iff_posEnum.mpr ⟨hA_inf, hlac⟩)

private lemma eventually_neg_le_fangSandorRatio {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (hAB : A.IsExactAdditiveComplement B) (hlac : IsSuperLacunary A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, -ε ≤ fangSandorRatio A B x := by
  filter_upwards [fang_sandor_thm1_eventually hA hB hAB hlac ε hε,
    (hlac.tendsto_maxLe_div_sq_realCount hA) (Filter.Ici_mem_atTop 1)] with x hx hsq1
  have hpos : 0 < (A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2 :=
    lt_of_lt_of_le zero_lt_one hsq1
  rw [fangSandorRatio_def, le_div_iff₀ hpos]
  linarith

/-- Lower-boundedness guard `Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fangSandorRatio A B)` for
`ℝ`-valued `Filter.liminf` evaluations of `fangSandorRatio`. -/
theorem isBoundedUnder_ge_fangSandorRatio {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (hAB : A.IsExactAdditiveComplement B) (hlac : IsSuperLacunary A) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fangSandorRatio A B) :=
  ⟨-1, by
    simpa only [Filter.eventually_map] using
      eventually_neg_le_fangSandorRatio hA hB hAB hlac zero_lt_one⟩

/-- Extended-real lower limit bound `(0 : EReal) ≤ liminf_{x → +∞} fangSandorRatio A B x` for
super-lacunary exact additive complements `A, B ⊆ Set.Ici 1`. -/
theorem zero_le_liminf_fangSandorRatio_ereal {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (hAB : A.IsExactAdditiveComplement B) (hlac : IsSuperLacunary A) :
    (0 : EReal) ≤ Filter.liminf (fun x : ℝ ↦ (fangSandorRatio A B x : EReal)) Filter.atTop := by
  have hle : ∀ ε : ℝ, 0 < ε →
      ((-ε : ℝ) : EReal) ≤
        Filter.liminf (fun x : ℝ ↦ (fangSandorRatio A B x : EReal)) Filter.atTop := by
    intro ε hε
    rw [Filter.liminf_eq]
    exact le_sSup (by
      simpa only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] using
        eventually_neg_le_fangSandorRatio hA hB hAB hlac hε)
  cases hlim : Filter.liminf (fun x : ℝ ↦ (fangSandorRatio A B x : EReal)) Filter.atTop
      using EReal.rec with
  | bot =>
    have h1 := hle 1 zero_lt_one
    rw [hlim] at h1
    exact (EReal.coe_ne_bot _ (le_bot_iff.mp h1)).elim
  | top => exact le_top
  | coe y =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra hlt
    have hy := hle ((-y) / 2) (by linarith)
    rw [hlim, EReal.coe_le_coe_iff] at hy
    linarith

/-- Real-valued lower limit bound `(0 : ℝ) ≤ liminf_{x → +∞} fangSandorRatio A B x` for
super-lacunary exact additive complements `A, B ⊆ Set.Ici 1`. -/
theorem zero_le_liminf_fangSandorRatio_real {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (hAB : A.IsExactAdditiveComplement B) (hlac : IsSuperLacunary A) :
    (0 : ℝ) ≤ Filter.liminf (fangSandorRatio A B) Filter.atTop := by
  by_cases hcb : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fangSandorRatio A B)
  · by_contra hlt
    push Not at hlt
    have hε : 0 < -Filter.liminf (fangSandorRatio A B) Filter.atTop / 2 := by linarith
    have hle := Filter.le_liminf_of_le hcb (eventually_neg_le_fangSandorRatio hA hB hAB hlac hε)
    linarith
  · rw [Filter.liminf_eq]
    have hnb : ¬BddAbove {a : ℝ | ∀ᶠ x : ℝ in Filter.atTop, a ≤ fangSandorRatio A B x} := by
      rintro ⟨b, hb⟩
      exact hcb ⟨b, fun a ha ↦ hb (Set.mem_ofPred_eq.mpr ha)⟩
    exact (Real.sSup_of_not_bddAbove hnb).ge

end MainTheorem

end Papers.arxiv_2209_08509
