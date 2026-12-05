module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00639.LowOrderMoments

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third-Order Orthogonal Monomial Coefficients

This module evaluates the eleven distinct sixth-order orthogonal monomial integrals on
$\mathbb{O}_{n-1}$ by solving the fifteen linear equations induced by row/column pair contractions
and Givens-rotation invariance, proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2210_00639.kappa3`,
  `Papers.arxiv_2210_00639.kappa3_def`,
  `Papers.arxiv_2210_00639.kappa3_eq_kappa2`: third-order denominator constant $\hat{\kappa}$.
- `Papers.arxiv_2210_00639.orthHaarIntegral_six_T`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_W`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_V`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_S`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_U`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_R`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_P`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_N`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_M`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_L`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_Q`: exact closed forms for all eleven
  sixth-order orthogonal monomial integrals.

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.5 (, Eq. (36) /  and Lemma 3 Eq. (38) /
    , lines 534--556) & Appendix (, Proof of Lemma 3 /
    , display , lines 851--869): `kappa3` and
    `orthHaarIntegral_six_L` through `orthHaarIntegral_six_W`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix

namespace Papers.arxiv_2210_00639

/-! ### 1. Third-Order Denominator Constant and Helper Permutations -/

section ThirdOrderOrthCoeffs

/-- Third-order denominator constant
$\hat{\kappa} = ((n - 3)(n - 2)(n - 1)(n + 1)(n + 3))^{-1}$. -/
noncomputable def kappa3 (n : ℕ) : ℝ :=
  1 / (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * ((n : ℝ) + 3))

/-- Definitional unfolding for `kappa3`. -/
theorem kappa3_def (n : ℕ) :
    kappa3 n =
      1 / (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) :=
  rfl

/-- Relation $\hat{\kappa} = \kappa / ((n - 3)(n + 3))$ between second- and third-order
denominator constants. -/
theorem kappa3_eq_kappa2 (n : ℕ) :
    kappa3 n = kappa2 n / (((n : ℝ) - 3) * ((n : ℝ) + 3)) := by
  rw [kappa3_def, kappa2_def, one_div, one_div, div_eq_mul_inv, ← mul_inv]
  congr 1
  ring

private lemma cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma sum_fin_split_one {d : ℕ} (a c : Fin d)
    (f : Fin d → ℝ) (hf : ∀ x : Fin d, x ≠ a → f x = f c) :
    (∑ x : Fin d, f x) = f a + ((d : ℝ) - 1) * f c := by
  have hd : 1 ≤ d := Fin.pos a
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hcongr : (∑ x ∈ Finset.univ.erase a, f x) = ∑ _x ∈ Finset.univ.erase a, f c :=
    Finset.sum_congr rfl fun x hx ↦ hf x (Finset.ne_of_mem_erase hx)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, cast_sub_one hd]

private lemma sum_fin_split_two {d : ℕ} (a c e : Fin d) (hac : a ≠ c)
    (f : Fin d → ℝ) (hf : ∀ x : Fin d, x ≠ a → x ≠ c → f x = f e) :
    (∑ x : Fin d, f x) = f a + f c + ((d : ℝ) - 2) * f e := by
  have hd : 2 ≤ d := by
    have hlt : 1 < Fintype.card (Fin d) := Fintype.one_lt_card_iff.mpr ⟨a, c, hac⟩
    rw [Fintype.card_fin] at hlt
    exact hlt
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hmem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a) f hmem]
  have hcongr : (∑ x ∈ (Finset.univ.erase a).erase c, f x) =
      ∑ _x ∈ (Finset.univ.erase a).erase c, f e :=
    Finset.sum_congr rfl fun x hx ↦
      hf x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub hd]
  norm_num
  ring

private lemma secondDistinct_exists {n : ℕ} (hn : 4 ≤ n) (x : Fin (n - 1)) :
    ∃ y : Fin (n - 1), x ≠ y := by
  refine ⟨if x = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  by_cases h : x = ⟨0, by omega⟩
  · subst h; simp [Fin.ext_iff]
  · simp [h]

private lemma thirdDistinct_exists {n : ℕ} (hn : 4 ≤ n) (x y : Fin (n - 1)) :
    ∃ z : Fin (n - 1), x ≠ z ∧ y ≠ z := by
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  let z1 : Fin (n - 1) := ⟨1, by omega⟩
  let z2 : Fin (n - 1) := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  have h02 : z0 ≠ z2 := by simp [z0, z2, Fin.ext_iff]
  have h12 : z1 ≠ z2 := by simp [z1, z2, Fin.ext_iff]
  by_cases hx0 : x = z0
  · subst hx0
    by_cases hy1 : y = z1
    · exact ⟨z2, h02, hy1 ▸ h12⟩
    · exact ⟨z1, h01, hy1⟩
  · by_cases hy0 : y = z0
    · subst hy0
      by_cases hx1 : x = z1
      · exact ⟨z2, hx1 ▸ h12, h02⟩
      · exact ⟨z1, hx1, h01⟩
    · exact ⟨z0, hx0, hy0⟩

private def permPair {d : ℕ} (x₁ x₂ y₁ y₂ : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap (Equiv.swap x₁ y₁ x₂) y₂ * Equiv.swap x₁ y₁

private lemma permPair_left {d : ℕ} {x₁ x₂ y₁ y₂ : Fin d} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    permPair x₁ x₂ y₁ y₂ x₁ = y₁ := by
  simp only [permPair, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hx ((Equiv.swap x₁ y₁).injective (by simpa using h))) hy

private lemma permPair_right {d : ℕ} {x₁ x₂ y₁ y₂ : Fin d} :
    permPair x₁ x₂ y₁ y₂ x₂ = y₂ := by
  simp [permPair]

private lemma permPair_swap_right {d : ℕ} (x y z : Fin d) :
    permPair x y x z z = y := by
  simp [permPair]

private lemma permPair_of_ne {d : ℕ} {x₁ x₂ y₁ y₂ z : Fin d}
    (hx1 : z ≠ x₁) (hx2 : z ≠ x₂) (hy1 : z ≠ y₁) (hy2 : z ≠ y₂) :
    permPair x₁ x₂ y₁ y₂ z = z := by
  have hz1 : Equiv.swap x₁ y₁ z = z := Equiv.swap_apply_of_ne_of_ne hx1 hy1
  simp only [permPair, Equiv.Perm.coe_mul, Function.comp_apply, hz1]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hx2 ((Equiv.swap x₁ y₁).injective (hz1.trans h))) hy2

private def permTriple {d : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap (permPair x₁ x₂ y₁ y₂ x₃) y₃ * permPair x₁ x₂ y₁ y₂

private lemma permTriple_one {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₁ = y₁ := by
  have h1 : permPair x₁ x₂ y₁ y₂ x₁ = y₁ := permPair_left hx12 hy12
  rw [permTriple, Equiv.Perm.coe_mul, Function.comp_apply, h1]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h : y₁ = permPair x₁ x₂ y₁ y₂ x₃ ↦
      hx13 ((permPair x₁ x₂ y₁ y₂).injective (h.symm.trans h1.symm)).symm) hy13

private lemma permTriple_two {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d}
    (hx23 : x₂ ≠ x₃) (hy23 : y₂ ≠ y₃) :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₂ = y₂ := by
  have h2 : permPair x₁ x₂ y₁ y₂ x₂ = y₂ := permPair_right
  rw [permTriple, Equiv.Perm.coe_mul, Function.comp_apply, h2]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h : y₂ = permPair x₁ x₂ y₁ y₂ x₃ ↦
      hx23 ((permPair x₁ x₂ y₁ y₂).injective (h.symm.trans h2.symm)).symm) hy23

private lemma permTriple_three {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d} :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₃ = y₃ := by
  simp [permTriple]

private lemma comp_vec6 {α β : Type*} (f : α → β) (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    f ∘ ![x₀, x₁, x₂, x₃, x₄, x₅] = ![f x₀, f x₁, f x₂, f x₃, f x₄, f x₅] := by
  funext i; fin_cases i <;> rfl

private lemma cases24_eq_vec {α : Type*} (u₀ u₁ u₂ u₃ u₄ u₅ : α) :
    (Fin.cases u₀ (Fin.cases u₁ (Fin.cases u₂ (Fin.cases u₃ ![u₄, u₅]))) : Fin (2 + 4) → α) =
      ![u₀, u₁, u₂, u₃, u₄, u₅] := by
  funext i; fin_cases i <;> rfl

private lemma orth6_comp {d : ℕ} (π : Equiv.Perm (Fin 6))
    (u₁ u₂ v₁ v₂ : Fin 6 → Fin d)
    (hu : u₁ ∘ π = u₂) (hv : v₁ ∘ π = v₂) :
    orthHaarIntegral d 6 u₁ v₁ = orthHaarIntegral d 6 u₂ v₂ := by
  rw [← orthHaarIntegral_comp_perm π u₁ v₁, hu, hv]

private lemma orth6_map_left {d : ℕ} (σ : Equiv.Perm (Fin d))
    {u₁ u₂ : Fin 6 → Fin d} (v : Fin 6 → Fin d) (hu : σ ∘ u₁ = u₂) :
    orthHaarIntegral d 6 u₁ v = orthHaarIntegral d 6 u₂ v := by
  rw [← hu]
  exact (orthHaarIntegral_perm_left σ u₁ v).symm

private lemma orth6_map_right {d : ℕ} (τ : Equiv.Perm (Fin d))
    (u : Fin 6 → Fin d) {v₁ v₂ : Fin 6 → Fin d} (hv : τ ∘ v₁ = v₂) :
    orthHaarIntegral d 6 u v₁ = orthHaarIntegral d 6 u v₂ := by
  rw [← hv]
  exact (orthHaarIntegral_perm_right τ u v₁).symm

private lemma orth6_eeaa_cc_eq_T {d : ℕ} {a c e α γ : Fin d}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e) :
    orthHaarIntegral d 6 ![e, e, a, a, c, c] ![α, α, α, γ, α, γ] =
      orthHaarIntegral d 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] := by
  let σ₁ := permTriple e a c a e c
  have hσ₁ : σ₁ ∘ ![e, e, a, a, c, c] = ![a, a, e, e, c, c] := by
    rw [comp_vec6, permTriple_one hae.symm hce.symm hae hac,
      permTriple_two hac hce.symm, permTriple_three]
  rw [orth6_map_left σ₁ _ hσ₁]
  rw [orth6_comp (Equiv.swap 3 4) ![a, a, e, e, c, c] ![a, a, e, c, e, c]
    ![α, α, α, γ, α, γ] ![α, α, α, α, γ, γ]
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
  rw [orth6_comp (Equiv.swap 1 3 * Equiv.swap 0 2) ![a, a, e, c, e, c] ![e, c, a, a, e, c]
    ![α, α, α, α, γ, γ] ![α, α, α, α, γ, γ]
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
  let σ₂ := permTriple e c a a c e
  have hσ₂ : σ₂ ∘ ![e, c, a, a, e, c] = ![a, c, e, e, a, c] := by
    rw [comp_vec6, permTriple_one hce.symm hae.symm hac hae,
      permTriple_two hac.symm hce, permTriple_three]
  exact orth6_map_left σ₂ _ hσ₂

private lemma orth6_rel {n : ℕ} (hn : 4 ≤ n) {a c e α γ ε : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e)
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) :
    let E := orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, α, α]
    let F := orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, α, α]
    let G := orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, γ, γ]
    let H := orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, γ, α, γ]
    let L := orthHaarIntegral (n - 1) 6 ![a, a, a, a, a, a] ![α, α, α, α, α, α]
    let M := orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α]
    let N := orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α]
    let P := orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, γ, γ]
    let Q := orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, γ, γ]
    let R := orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, γ, γ]
    let S := orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ]
    let T := orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ]
    let U := orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, γ, γ, ε, ε]
    let V := orthHaarIntegral (n - 1) 6 ![a, c, a, c, e, e] ![α, α, γ, γ, ε, ε]
    let W := orthHaarIntegral (n - 1) 6 ![a, e, c, e, a, c] ![α, α, γ, γ, ε, ε]
    (S = U + 2 * V ∧ H = ((n : ℝ) - 3) * T + 2 * R ∧ M = 3 * N ∧ P = 3 * S) ∧
    (E = ((n : ℝ) - 2) * M + L ∧
     E = ((n : ℝ) - 2) * P + M ∧
     F = ((n : ℝ) - 3) * N + 2 * M ∧
     F = ((n : ℝ) - 3) * S + 2 * Q ∧
     F = ((n : ℝ) - 2) * Q + M) ∧
    (G = ((n : ℝ) - 3) * U + 2 * S ∧
     H = ((n : ℝ) - 3) * V + 2 * T ∧
     0 = ((n : ℝ) - 2) * R + M ∧
     0 = ((n : ℝ) - 2) * T + N ∧
     0 = ((n : ℝ) - 3) * W + 2 * T) := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one (by omega)
  have hε_ne : ∀ r : Fin 2, ![ε, ε] r ≠ α ∧ ![ε, ε] r ≠ γ := fun r ↦ by
    fin_cases r <;> exact ⟨hαε.symm, hγε.symm⟩
  have he_ne : ∀ r : Fin 2, ![e, e] r ≠ a ∧ ![e, e] r ≠ c := fun r ↦ by
    fin_cases r <;> exact ⟨hae.symm, hce.symm⟩
  have hSU : orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ] =
      orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, γ, γ, ε, ε] +
      2 * orthHaarIntegral (n - 1) 6 ![a, c, a, c, e, e] ![α, α, γ, γ, ε, ε] := by
    have hp := orthHaarIntegral_four_same_pair hαγ ![ε, ε] hε_ne a c ![e, e]
    rw [cases24_eq_vec a a c c e e, cases24_eq_vec α α α α ε ε,
      cases24_eq_vec α α γ γ ε ε, cases24_eq_vec α γ α γ ε ε] at hp
    have hL : permPair α γ α ε ∘ ![α, α, α, α, ε, ε] = ![α, α, α, α, γ, γ] := by
      rw [comp_vec6, permPair_left hαγ hαε, permPair_swap_right]
    rw [orth6_map_right (permPair α γ α ε) _ hL] at hp
    have hR : orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, γ, α, γ, ε, ε] =
        orthHaarIntegral (n - 1) 6 ![a, c, a, c, e, e] ![α, α, γ, γ, ε, ε] :=
      orth6_comp (Equiv.swap 1 2) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    rwa [hR] at hp
  have hHTR : orthHaarIntegral (n - 1) 4 ![a, c, a, c] ![α, α, γ, γ] =
      ((n : ℝ) - 3) * orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] +
      2 * orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, γ, γ] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 α α ![a, c, a, c] ![α, α, γ, γ]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, c, a, c]))
          (Fin.cases α (Fin.cases α ![α, α, γ, γ])) =
        orthHaarIntegral (n - 1) 6 ![x, x, a, c, a, c] ![α, α, α, α, γ, γ] := fun x ↦ by congr 1
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_two a c e hac
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![x, x, a, c, a, c] ![α, α, α, α, γ, γ])
      (fun x hxa hxc ↦ by
        have hcomp : Equiv.swap e x ∘ ![e, e, a, c, a, c] = ![x, x, a, c, a, c] := by
          funext i; fin_cases i <;> dsimp
          · simp
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
        exact (orth6_map_left (Equiv.swap e x) _ hcomp).symm)
    have hcR : orthHaarIntegral (n - 1) 6 ![c, c, a, c, a, c] ![α, α, α, α, γ, γ] =
        orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, γ, γ] := by
      have hσ : permPair c a a c ∘ ![c, c, a, c, a, c] = ![a, a, c, a, c, a] := by
        rw [comp_vec6, permPair_left hac.symm hac, permPair_right]
      rw [orth6_map_left (permPair c a a c) _ hσ]
      exact orth6_comp (Equiv.swap 2 3 * Equiv.swap 4 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have heT : orthHaarIntegral (n - 1) 6 ![e, e, a, c, a, c] ![α, α, α, α, γ, γ] =
        orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] :=
      orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    rw [hsplit, hm_cast, hcR, heT] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hMN : orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] =
      3 * orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α] := by
    have hall := orthHaarIntegral_four_same_all hac ![e, e] he_ne α ![α, α]
    rw [cases24_eq_vec α α α α α α, cases24_eq_vec a a a a e e,
      cases24_eq_vec a a c c e e] at hall
    rw [orthHaarIntegral_symm ![α, α, α, α, α, α], orthHaarIntegral_symm ![α, α, α, α, α, α]]
      at hall
    have hL : permPair a e a c ∘ ![a, a, a, a, e, e] = ![a, a, a, a, c, c] := by
      rw [comp_vec6, permPair_left hae hac, permPair_right]
    rwa [orth6_map_left (permPair a e a c) _ hL] at hall
  have hPS : orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, γ, γ] =
      3 * orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ] := by
    have hall := orthHaarIntegral_four_same_all hac ![e, e] he_ne α ![γ, γ]
    rw [cases24_eq_vec α α α α γ γ, cases24_eq_vec a a a a e e,
      cases24_eq_vec a a c c e e] at hall
    rw [orthHaarIntegral_symm ![α, α, α, α, γ, γ], orthHaarIntegral_symm ![α, α, α, α, γ, γ]]
      at hall
    have hL : permPair a e a c ∘ ![a, a, a, a, e, e] = ![a, a, a, a, c, c] := by
      rw [comp_vec6, permPair_left hae hac, permPair_right]
    rwa [orth6_map_left (permPair a e a c) _ hL] at hall
  have hEL : orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, α, α] =
      ((n : ℝ) - 2) * orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] +
      orthHaarIntegral (n - 1) 6 ![a, a, a, a, a, a] ![α, α, α, α, α, α] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 α α ![a, a, a, a] ![α, α, α, α]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, a, a]))
          (Fin.cases α (Fin.cases α ![α, α, α, α])) =
        orthHaarIntegral (n - 1) 6 ![x, x, a, a, a, a] ![α, α, α, α, α, α] := fun x ↦ by congr 1
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_one a c
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![x, x, a, a, a, a] ![α, α, α, α, α, α])
      (fun x hxa ↦ by
        have hcomp : Equiv.swap c x ∘ ![c, c, a, a, a, a] = ![x, x, a, a, a, a] := by
          funext i; fin_cases i <;> dsimp
          · simp
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
        exact (orth6_map_left (Equiv.swap c x) _ hcomp).symm)
    have hM : orthHaarIntegral (n - 1) 6 ![c, c, a, a, a, a] ![α, α, α, α, α, α] =
        orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] :=
      orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    rw [hsplit, hm_cast, hM] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hEP : orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, α, α] =
      ((n : ℝ) - 2) * orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, γ, γ] +
      orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 γ γ ![a, a, a, a] ![α, α, α, α]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, a, a]))
          (Fin.cases γ (Fin.cases γ ![α, α, α, α])) =
        orthHaarIntegral (n - 1) 6 ![a, a, a, a, x, x] ![α, α, α, α, γ, γ] := by
      intro x
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, a, a]))
          (Fin.cases γ (Fin.cases γ ![α, α, α, α])) =
          orthHaarIntegral (n - 1) 6 ![x, x, a, a, a, a] ![γ, γ, α, α, α, α] := by
        congr 1
      rw [hvec]
      exact orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_one a c
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![a, a, a, a, x, x] ![α, α, α, α, γ, γ])
      (fun x hxa ↦ by
        have hcomp : Equiv.swap c x ∘ ![a, a, a, a, c, c] = ![a, a, a, a, x, x] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · simp
          · simp
        exact (orth6_map_left (Equiv.swap c x) _ hcomp).symm)
    have hM : orthHaarIntegral (n - 1) 6 ![a, a, a, a, a, a] ![α, α, α, α, γ, γ] =
        orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] := by
      rw [orthHaarIntegral_symm]
      have hσ : permPair α γ a c ∘ ![α, α, α, α, γ, γ] = ![a, a, a, a, c, c] := by
        rw [comp_vec6, permPair_left hαγ hac, permPair_right]
      have hτ : Equiv.swap a α ∘ ![a, a, a, a, a, a] = ![α, α, α, α, α, α] := by
        rw [comp_vec6, Equiv.swap_apply_left]
      rw [orth6_map_left (permPair α γ a c) _ hσ, orth6_map_right (Equiv.swap a α) _ hτ]
    rw [hsplit, hm_cast, hM] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hFN : orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, α, α] =
      ((n : ℝ) - 3) * orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α] +
      2 * orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 α α ![a, a, c, c] ![α, α, α, α]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, c, c]))
          (Fin.cases α (Fin.cases α ![α, α, α, α])) =
        orthHaarIntegral (n - 1) 6 ![x, x, a, a, c, c] ![α, α, α, α, α, α] := fun x ↦ by congr 1
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_two a c e hac
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![x, x, a, a, c, c] ![α, α, α, α, α, α])
      (fun x hxa hxc ↦ by
        have hcomp : Equiv.swap e x ∘ ![e, e, a, a, c, c] = ![x, x, a, a, c, c] := by
          funext i; fin_cases i <;> dsimp
          · simp
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
        exact (orth6_map_left (Equiv.swap e x) _ hcomp).symm)
    have hcM : orthHaarIntegral (n - 1) 6 ![c, c, a, a, c, c] ![α, α, α, α, α, α] =
        orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] := by
      have hσ : permPair c a a c ∘ ![c, c, a, a, c, c] = ![a, a, c, c, a, a] := by
        rw [comp_vec6, permPair_left hac.symm hac, permPair_right]
      rw [orth6_map_left (permPair c a a c) _ hσ]
      exact orth6_comp (Equiv.swap 2 4 * Equiv.swap 3 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have heN : orthHaarIntegral (n - 1) 6 ![e, e, a, a, c, c] ![α, α, α, α, α, α] =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α] :=
      orth6_comp
        (Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    rw [hsplit, hm_cast, hcM, heN] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hFS : orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, α, α] =
      ((n : ℝ) - 3) * orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ] +
      2 * orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, γ, γ] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 γ γ ![a, a, c, c] ![α, α, α, α]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, c, c]))
          (Fin.cases γ (Fin.cases γ ![α, α, α, α])) =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, x, x] ![α, α, α, α, γ, γ] := by
      intro x
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, c, c]))
          (Fin.cases γ (Fin.cases γ ![α, α, α, α])) =
          orthHaarIntegral (n - 1) 6 ![x, x, a, a, c, c] ![γ, γ, α, α, α, α] := by
        congr 1
      rw [hvec]
      exact orth6_comp
        (Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_two a c e hac
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![a, a, c, c, x, x] ![α, α, α, α, γ, γ])
      (fun x hxa hxc ↦ by
        have hcomp : Equiv.swap e x ∘ ![a, a, c, c, e, e] = ![a, a, c, c, x, x] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · simp
          · simp
        exact (orth6_map_left (Equiv.swap e x) _ hcomp).symm)
    have hcQ : orthHaarIntegral (n - 1) 6 ![a, a, c, c, c, c] ![α, α, α, α, γ, γ] =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, γ, γ] := by
      have hσ : permPair a c c a ∘ ![a, a, c, c, c, c] = ![c, c, a, a, a, a] := by
        rw [comp_vec6, permPair_left hac hac.symm, permPair_right]
      rw [orth6_map_left (permPair a c c a) _ hσ]
      exact orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    rw [hsplit, hm_cast, hcQ] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hFQ : orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, α, α] =
      ((n : ℝ) - 2) * orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, γ, γ] +
      orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] := by
    have hsum := sum_orthHaarIntegral_pair_right (n - 1) 4 a a ![a, a, c, c] ![α, α, α, α]
    have hterm : ∀ ξ : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases a (Fin.cases a ![a, a, c, c]))
          (Fin.cases ξ (Fin.cases ξ ![α, α, α, α])) =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, ξ, ξ] := by
      intro ξ
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases a (Fin.cases a ![a, a, c, c]))
          (Fin.cases ξ (Fin.cases ξ ![α, α, α, α])) =
          orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![ξ, ξ, α, α, α, α] := by
        congr 1
      rw [hvec]
      exact orth6_comp
        (Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_one α γ
      (fun ξ ↦ orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, ξ, ξ])
      (fun ξ hξα ↦ by
        have hcomp : Equiv.swap γ ξ ∘ ![α, α, α, α, γ, γ] = ![α, α, α, α, ξ, ξ] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · simp
          · simp
        exact (orth6_map_right (Equiv.swap γ ξ) _ hcomp).symm)
    have hM : orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, α, α] =
        orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] :=
      orth6_comp (Equiv.swap 2 4 * Equiv.swap 3 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    rw [hsplit, hm_cast, hM] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hGU : orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, γ, γ] =
      ((n : ℝ) - 3) * orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, γ, γ, ε, ε] +
      2 * orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 ε ε ![a, a, c, c] ![α, α, γ, γ]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, c, c]))
          (Fin.cases ε (Fin.cases ε ![α, α, γ, γ])) =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, x, x] ![α, α, γ, γ, ε, ε] := by
      intro x
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, a, c, c]))
          (Fin.cases ε (Fin.cases ε ![α, α, γ, γ])) =
          orthHaarIntegral (n - 1) 6 ![x, x, a, a, c, c] ![ε, ε, α, α, γ, γ] := by
        congr 1
      rw [hvec]
      rw [orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) ![x, x, a, a, c, c] ![c, c, a, a, x, x]
        ![ε, ε, α, α, γ, γ] ![γ, γ, α, α, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_two a c e hac
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![a, a, c, c, x, x] ![α, α, γ, γ, ε, ε])
      (fun x hxa hxc ↦ by
        have hcomp : Equiv.swap e x ∘ ![a, a, c, c, e, e] = ![a, a, c, c, x, x] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · simp
          · simp
        exact (orth6_map_left (Equiv.swap e x) _ hcomp).symm)
    have haS : orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, γ, γ, ε, ε] =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ] := by
      rw [orthHaarIntegral_symm]
      have hσ : permTriple α γ ε a e c ∘ ![α, α, γ, γ, ε, ε] = ![a, a, e, e, c, c] := by
        rw [comp_vec6, permTriple_one hαγ hαε hae hac, permTriple_two hγε hce.symm,
          permTriple_three]
      have hτ : permPair a c α γ ∘ ![a, a, c, c, a, a] = ![α, α, γ, γ, α, α] := by
        rw [comp_vec6, permPair_left hac hαγ, permPair_right]
      rw [orth6_map_left (permTriple α γ ε a e c) _ hσ,
        orth6_map_right (permPair a c α γ) _ hτ]
      exact orth6_comp (Equiv.swap 2 4 * Equiv.swap 3 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have hcS : orthHaarIntegral (n - 1) 6 ![a, a, c, c, c, c] ![α, α, γ, γ, ε, ε] =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ] := by
      have hσ : permPair a c c a ∘ ![a, a, c, c, c, c] = ![c, c, a, a, a, a] := by
        rw [comp_vec6, permPair_left hac hac.symm, permPair_right]
      have hτ : permPair α γ γ α ∘ ![α, α, γ, γ, ε, ε] = ![γ, γ, α, α, ε, ε] := by
        rw [comp_vec6, permPair_left hαγ hαγ.symm, permPair_right,
          permPair_of_ne hαε.symm hγε.symm hγε.symm hαε.symm]
      rw [orth6_map_left (permPair a c c a) _ hσ,
        orth6_map_right (permPair α γ γ α) _ hτ]
      rw [orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) ![c, c, a, a, a, a] ![a, a, c, c, a, a]
        ![γ, γ, α, α, ε, ε] ![α, α, γ, γ, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact haS
    rw [hsplit, hm_cast, haS, hcS] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hHV : orthHaarIntegral (n - 1) 4 ![a, c, a, c] ![α, α, γ, γ] =
      ((n : ℝ) - 3) * orthHaarIntegral (n - 1) 6 ![a, c, a, c, e, e] ![α, α, γ, γ, ε, ε] +
      2 * orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 ε ε ![a, c, a, c] ![α, α, γ, γ]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, c, a, c]))
          (Fin.cases ε (Fin.cases ε ![α, α, γ, γ])) =
        orthHaarIntegral (n - 1) 6 ![a, c, a, c, x, x] ![α, α, γ, γ, ε, ε] := by
      intro x
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![a, c, a, c]))
          (Fin.cases ε (Fin.cases ε ![α, α, γ, γ])) =
          orthHaarIntegral (n - 1) 6 ![x, x, a, c, a, c] ![ε, ε, α, α, γ, γ] := by
        congr 1
      rw [hvec]
      rw [orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) ![x, x, a, c, a, c] ![a, c, a, c, x, x]
        ![ε, ε, α, α, γ, γ] ![γ, γ, α, α, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_two a c e hac
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![a, c, a, c, x, x] ![α, α, γ, γ, ε, ε])
      (fun x hxa hxc ↦ by
        have hcomp : Equiv.swap e x ∘ ![a, c, a, c, e, e] = ![a, c, a, c, x, x] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · simp
          · simp
        exact (orth6_map_left (Equiv.swap e x) _ hcomp).symm)
    have haT : orthHaarIntegral (n - 1) 6 ![a, c, a, c, a, a] ![α, α, γ, γ, ε, ε] =
        orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] := by
      rw [orthHaarIntegral_symm]
      have hσ : permTriple α γ ε a e c ∘ ![α, α, γ, γ, ε, ε] = ![a, a, e, e, c, c] := by
        rw [comp_vec6, permTriple_one hαγ hαε hae hac, permTriple_two hγε hce.symm,
          permTriple_three]
      have hτ : permPair a c α γ ∘ ![a, c, a, c, a, a] = ![α, γ, α, γ, α, α] := by
        rw [comp_vec6, permPair_left hac hαγ, permPair_right]
      rw [orth6_map_left (permTriple α γ ε a e c) _ hσ,
        orth6_map_right (permPair a c α γ) _ hτ]
      rw [orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) ![a, a, e, e, c, c] ![c, c, e, e, a, a]
        ![α, γ, α, γ, α, α] ![α, α, α, γ, α, γ]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      have hσ' : permTriple c e a e a c ∘ ![c, c, e, e, a, a] = ![e, e, a, a, c, c] := by
        rw [comp_vec6, permTriple_one hce hac.symm hae.symm hce.symm,
          permTriple_two hae.symm hac, permTriple_three]
      rw [orth6_map_left (permTriple c e a e a c) _ hσ']
      exact orth6_eeaa_cc_eq_T hac hae hce
    have hcT : orthHaarIntegral (n - 1) 6 ![a, c, a, c, c, c] ![α, α, γ, γ, ε, ε] =
        orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] := by
      have hσ : permPair a c c a ∘ ![a, c, a, c, c, c] = ![c, a, c, a, a, a] := by
        rw [comp_vec6, permPair_left hac hac.symm, permPair_right]
      rw [orth6_map_left (permPair a c c a) _ hσ]
      rw [orth6_comp (Equiv.swap 0 1 * Equiv.swap 2 3) ![c, a, c, a, a, a] ![a, c, a, c, a, a]
        ![α, α, γ, γ, ε, ε] ![α, α, γ, γ, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact haT
    rw [hsplit, hm_cast, haT, hcT] at hsum
    simp only [ite_true, one_mul] at hsum
    linarith
  have hRM : 0 = ((n : ℝ) - 2) *
      orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, γ, γ] +
      orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] := by
    have hsum := sum_orthHaarIntegral_pair_right (n - 1) 4 a c ![a, a, a, c] ![α, α, α, α]
    have hterm : ∀ ξ : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases a (Fin.cases c ![a, a, a, c]))
          (Fin.cases ξ (Fin.cases ξ ![α, α, α, α])) =
        orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, ξ, ξ] := by
      intro ξ
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases a (Fin.cases c ![a, a, a, c]))
          (Fin.cases ξ (Fin.cases ξ ![α, α, α, α])) =
          orthHaarIntegral (n - 1) 6 ![a, c, a, a, a, c] ![ξ, ξ, α, α, α, α] := by
        congr 1
      rw [hvec]
      rw [orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) ![a, c, a, a, a, c] ![a, c, a, a, a, c]
        ![ξ, ξ, α, α, α, α] ![α, α, α, α, ξ, ξ]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_comp (Equiv.swap 1 3) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_one α γ
      (fun ξ ↦ orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, ξ, ξ])
      (fun ξ hξα ↦ by
        have hcomp : Equiv.swap γ ξ ∘ ![α, α, α, α, γ, γ] = ![α, α, α, α, ξ, ξ] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · simp
          · simp
        exact (orth6_map_right (Equiv.swap γ ξ) _ hcomp).symm)
    have hM : orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, α, α] =
        orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] :=
      orth6_comp (Equiv.swap 3 4) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have hodd : Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, a, a, c] r = c).card := by
      have hcard : (Finset.univ.filter fun r : Fin 4 ↦ ![a, a, a, c] r = c).card = 1 :=
        Finset.card_eq_one.mpr ⟨3, Finset.ext fun r ↦ by fin_cases r <;> simp [hac]⟩
      rw [hcard]
      exact odd_one
    have h0 : orthHaarIntegral (n - 1) 4 ![a, a, a, c] ![α, α, α, α] = 0 :=
      orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inl ⟨c, hodd⟩)
    rw [hsplit, hm_cast, hM, h0] at hsum
    linarith
  have hTN : 0 = ((n : ℝ) - 2) *
      orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] +
      orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α] := by
    have hsum := sum_orthHaarIntegral_pair_right (n - 1) 4 a c ![a, c, e, e] ![α, α, α, α]
    have hterm : ∀ ξ : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases a (Fin.cases c ![a, c, e, e]))
          (Fin.cases ξ (Fin.cases ξ ![α, α, α, α])) =
        orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, ξ, ξ] := by
      intro ξ
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases a (Fin.cases c ![a, c, e, e]))
          (Fin.cases ξ (Fin.cases ξ ![α, α, α, α])) =
          orthHaarIntegral (n - 1) 6 ![a, c, a, c, e, e] ![ξ, ξ, α, α, α, α] := by
        congr 1
      rw [hvec]
      rw [orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) ![a, c, a, c, e, e] ![e, e, a, c, a, c]
        ![ξ, ξ, α, α, α, α] ![α, α, α, α, ξ, ξ]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_one α γ
      (fun ξ ↦ orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, ξ, ξ])
      (fun ξ hξα ↦ by
        have hcomp : Equiv.swap γ ξ ∘ ![α, α, α, α, γ, γ] = ![α, α, α, α, ξ, ξ] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · exact Equiv.swap_apply_of_ne_of_ne hαγ hξα.symm
          · simp
          · simp
        exact (orth6_map_right (Equiv.swap γ ξ) _ hcomp).symm)
    have hN : orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, α, α] =
        orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α] := by
      rw [orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) ![a, c, e, e, a, c] ![e, e, a, c, a, c]
        ![α, α, α, α, α, α] ![α, α, α, α, α, α]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orth6_comp (Equiv.swap 3 4) ![e, e, a, c, a, c] ![e, e, a, a, c, c]
        ![α, α, α, α, α, α] ![α, α, α, α, α, α]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) ![e, e, a, a, c, c] ![a, a, e, e, c, c]
        ![α, α, α, α, α, α] ![α, α, α, α, α, α]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_comp (Equiv.swap 2 4 * Equiv.swap 3 5) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have hodd : Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, c, e, e] r = a).card := by
      have hcard : (Finset.univ.filter fun r : Fin 4 ↦ ![a, c, e, e] r = a).card = 1 :=
        Finset.card_eq_one.mpr ⟨0, Finset.ext fun r ↦ by
          fin_cases r <;> simp [Ne.symm hac, Ne.symm hae]⟩
      rw [hcard]
      exact odd_one
    have h0 : orthHaarIntegral (n - 1) 4 ![a, c, e, e] ![α, α, α, α] = 0 :=
      orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inl ⟨a, hodd⟩)
    rw [hsplit, hm_cast, hN, h0] at hsum
    linarith
  have hWT : 0 = ((n : ℝ) - 3) *
      orthHaarIntegral (n - 1) 6 ![a, e, c, e, a, c] ![α, α, γ, γ, ε, ε] +
      2 * orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] := by
    have hsum := sum_orthHaarIntegral_pair_left (n - 1) 4 α γ ![c, a, a, c] ![γ, α, ε, ε]
    have hterm : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![c, a, a, c]))
          (Fin.cases α (Fin.cases γ ![γ, α, ε, ε])) =
        orthHaarIntegral (n - 1) 6 ![a, x, c, x, a, c] ![α, α, γ, γ, ε, ε] := by
      intro x
      have hvec : orthHaarIntegral (n - 1) 6
          (Fin.cases x (Fin.cases x ![c, a, a, c]))
          (Fin.cases α (Fin.cases γ ![γ, α, ε, ε])) =
          orthHaarIntegral (n - 1) 6 ![x, x, c, a, a, c] ![α, γ, γ, α, ε, ε] := by
        congr 1
      rw [hvec]
      rw [orth6_comp (Equiv.swap 1 3) ![x, x, c, a, a, c] ![x, a, c, x, a, c]
        ![α, γ, γ, α, ε, ε] ![α, α, γ, γ, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_comp (Equiv.swap 0 1) _ _ _ _
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    simp_rw [hterm] at hsum
    have hsplit := sum_fin_split_two a c e hac
      (fun x ↦ orthHaarIntegral (n - 1) 6 ![a, x, c, x, a, c] ![α, α, γ, γ, ε, ε])
      (fun x hxa hxc ↦ by
        have hcomp : Equiv.swap e x ∘ ![a, e, c, e, a, c] = ![a, x, c, x, a, c] := by
          funext i; fin_cases i <;> dsimp
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hae hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hce hxc.symm
        exact (orth6_map_left (Equiv.swap e x) _ hcomp).symm)
    have haT : orthHaarIntegral (n - 1) 6 ![a, a, c, a, a, c] ![α, α, γ, γ, ε, ε] =
        orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] := by
      rw [orthHaarIntegral_symm]
      have hσ : permTriple α γ ε e a c ∘ ![α, α, γ, γ, ε, ε] = ![e, e, a, a, c, c] := by
        rw [comp_vec6, permTriple_one hαγ hαε hae.symm hce.symm,
          permTriple_two hγε hac, permTriple_three]
      have hτ : permPair a c α γ ∘ ![a, a, c, a, a, c] = ![α, α, γ, α, α, γ] := by
        rw [comp_vec6, permPair_left hac hαγ, permPair_right]
      rw [orth6_map_left (permTriple α γ ε e a c) _ hσ,
        orth6_map_right (permPair a c α γ) _ hτ]
      rw [orth6_comp (Equiv.swap 2 3) ![e, e, a, a, c, c] ![e, e, a, a, c, c]
        ![α, α, γ, α, α, γ] ![α, α, α, γ, α, γ]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_eeaa_cc_eq_T hac hae hce
    have hcT : orthHaarIntegral (n - 1) 6 ![a, c, c, c, a, c] ![α, α, γ, γ, ε, ε] =
        orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] := by
      rw [orthHaarIntegral_symm]
      have hσ : permTriple α γ ε a e c ∘ ![α, α, γ, γ, ε, ε] = ![a, a, e, e, c, c] := by
        rw [comp_vec6, permTriple_one hαγ hαε hae hac, permTriple_two hγε hce.symm,
          permTriple_three]
      have hτ : permPair a c γ α ∘ ![a, c, c, c, a, c] = ![γ, α, α, α, γ, α] := by
        rw [comp_vec6, permPair_left hac hαγ.symm, permPair_right]
      rw [orth6_map_left (permTriple α γ ε a e c) _ hσ,
        orth6_map_right (permPair a c γ α) _ hτ]
      rw [orth6_comp (Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5)
        ![a, a, e, e, c, c] ![e, e, a, a, c, c]
        ![γ, α, α, α, γ, α] ![α, α, α, γ, α, γ]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      exact orth6_eeaa_cc_eq_T hac hae hce
    simp only [hαγ, ite_false, zero_mul] at hsum
    rw [hsplit, hm_cast, haT, hcT] at hsum
    linarith
  have hH_swap : orthHaarIntegral (n - 1) 4 ![a, c, a, c] ![α, α, γ, γ] =
      orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, γ, α, γ] := by
    let π : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have h1 : ![a, c, a, c] ∘ π = ![a, a, c, c] := by funext i; fin_cases i <;> rfl
    have h2 : ![α, α, γ, γ] ∘ π = ![α, γ, α, γ] := by funext i; fin_cases i <;> rfl
    rw [← orthHaarIntegral_comp_perm π ![a, c, a, c] ![α, α, γ, γ], h1, h2]
  rw [hH_swap] at hHV hHTR
  exact ⟨⟨hSU, hHTR, hMN, hPS⟩, ⟨hEL, hEP, hFN, hFS, hFQ⟩,
    ⟨hGU, hHV, hRM, hTN, hWT⟩⟩

/-- Third-order orthogonal coefficient
$T = \mathcal{I}_{aceeac}^{\alpha\alpha\alpha\alpha\gamma\gamma} = -\frac{1}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_T {n : ℕ} (hn : 4 ≤ n) {a c e α γ : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e) (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ] =
      (-1 / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨⟨_, hHTR, hMN, _⟩, _, ⟨_, _, hRM, hTN, _⟩⟩ :=
    orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_four_H (by omega) hac hαγ] at hHTR
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  set R := orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, γ, γ]
  set T := orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ]
  have hRT : R = 3 * T := by
    apply mul_left_cancel₀ hn2
    linear_combination -hRM + 3 * hTN - hMN
  rw [hRT] at hHTR
  have hprod : T * ((n : ℝ) + 3) = -kappa2 n := by linarith
  calc T = (T * ((n : ℝ) + 3)) / ((n : ℝ) + 3) := (mul_div_cancel_right₀ T hn3).symm
    _ = (-kappa2 n) / ((n : ℝ) + 3) := by rw [hprod]
    _ = (-1 / ((n : ℝ) + 3)) * kappa2 n := by ring

/-- Third-order orthogonal coefficient
$W = \mathcal{I}_{aeceac}^{\alpha\alpha\gamma\gamma\varepsilon\varepsilon} =
\frac{2}{(n - 3)(n + 3)}\kappa$. -/
theorem orthHaarIntegral_six_W {n : ℕ} (hn : 4 ≤ n) {a c e α γ ε : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e)
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) :
    orthHaarIntegral (n - 1) 6 ![a, e, c, e, a, c] ![α, α, γ, γ, ε, ε] =
      (2 / (((n : ℝ) - 3) * ((n : ℝ) + 3))) * kappa2 n := by
  obtain ⟨_, _, ⟨_, _, _, _, hWT⟩⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_six_T hn hac hae hce hαγ] at hWT
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp at hWT ⊢
  linear_combination -hWT

/-- Third-order orthogonal coefficient
$V = \mathcal{I}_{acacee}^{\alpha\alpha\gamma\gamma\varepsilon\varepsilon} =
-\frac{n + 1}{(n - 3)(n + 3)}\kappa$. -/
theorem orthHaarIntegral_six_V {n : ℕ} (hn : 4 ≤ n) {a c e α γ ε : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e)
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) :
    orthHaarIntegral (n - 1) 6 ![a, c, a, c, e, e] ![α, α, γ, γ, ε, ε] =
      (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3))) * kappa2 n := by
  obtain ⟨_, _, ⟨_, hHV, _, _, _⟩⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_four_H (by omega) hac hαγ,
    orthHaarIntegral_six_T hn hac hae hce hαγ] at hHV
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp at hHV ⊢
  linear_combination -hHV

/-- Third-order orthogonal coefficient
$S = \mathcal{I}_{aaccee}^{\alpha\alpha\alpha\alpha\gamma\gamma} =
\frac{n + 2}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_S {n : ℕ} (hn : 4 ≤ n) {a c e α γ : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e) (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ] =
      (((n : ℝ) + 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨⟨hSU, _, _, _⟩, _, ⟨hGU, _, _, _, _⟩⟩ :=
    orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_four_G (by omega) hac hαγ] at hGU
  rw [orthHaarIntegral_six_V hn hac hae hce hαγ hαε hγε] at hSU
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  set S := orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, γ, γ]
  set U := orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, γ, γ, ε, ε]
  have hU_eq : U = S - 2 * (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) := by
    linear_combination -hSU
  rw [hU_eq] at hGU
  field_simp at hGU
  have hS1 : ((n : ℝ) - 1) * (S * ((n : ℝ) + 3)) =
      ((n : ℝ) - 1) * (((n : ℝ) + 2) * kappa2 n) := by linarith
  have hS2 : S * ((n : ℝ) + 3) = ((n : ℝ) + 2) * kappa2 n := mul_left_cancel₀ hn1 hS1
  calc S = (S * ((n : ℝ) + 3)) / ((n : ℝ) + 3) := (mul_div_cancel_right₀ S hnp3).symm
    _ = (((n : ℝ) + 2) * kappa2 n) / ((n : ℝ) + 3) := by rw [hS2]
    _ = (((n : ℝ) + 2) / ((n : ℝ) + 3)) * kappa2 n := by ring

/-- Third-order orthogonal coefficient
$U = \mathcal{I}_{aaccee}^{\alpha\alpha\gamma\gamma\varepsilon\varepsilon} =
\frac{n^2 + n - 4}{(n - 3)(n + 3)}\kappa$. -/
theorem orthHaarIntegral_six_U {n : ℕ} (hn : 4 ≤ n) {a c e α γ ε : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e)
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) :
    orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, γ, γ, ε, ε] =
      (((n : ℝ) ^ 2 + (n : ℝ) - 4) / (((n : ℝ) - 3) * ((n : ℝ) + 3))) * kappa2 n := by
  obtain ⟨⟨hSU, _, _, _⟩, _, _⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_six_S hn hac hae hce hαγ,
    orthHaarIntegral_six_V hn hac hae hce hαγ hαε hγε] at hSU
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp at hSU ⊢
  linear_combination -hSU

/-- Third-order orthogonal coefficient
$R = \mathcal{I}_{aaacac}^{\alpha\alpha\alpha\alpha\gamma\gamma} =
-\frac{3}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_R {n : ℕ} (hn : 4 ≤ n) {a c e α γ : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e) (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, γ, γ] =
      (-3 / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨⟨_, _, hMN, _⟩, _, ⟨_, _, hRM, hTN, _⟩⟩ :=
    orth6_rel hn hac hae hce hαγ hαε hγε
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  set R := orthHaarIntegral (n - 1) 6 ![a, a, a, c, a, c] ![α, α, α, α, γ, γ]
  set T := orthHaarIntegral (n - 1) 6 ![a, c, e, e, a, c] ![α, α, α, α, γ, γ]
  have hRT : R = 3 * T := by
    apply mul_left_cancel₀ hn2
    linear_combination -hRM + 3 * hTN - hMN
  rw [hRT]
  dsimp only [T]
  rw [orthHaarIntegral_six_T hn hac hae hce hαγ]
  ring

/-- Third-order orthogonal coefficient
$P = \mathcal{I}_{aaaacc}^{\alpha\alpha\alpha\alpha\gamma\gamma} =
\frac{3(n + 2)}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_P {n : ℕ} (hn : 4 ≤ n) {a c e α γ : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e) (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, γ, γ] =
      (3 * ((n : ℝ) + 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨⟨_, _, _, hPS⟩, _, _⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [hPS, orthHaarIntegral_six_S hn hac hae hce hαγ]
  ring

/-- Third-order orthogonal coefficient
$N = \mathcal{I}_{aaccee}^{\alpha\alpha\alpha\alpha\alpha\alpha} =
\frac{n - 2}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_N {n : ℕ} (hn : 4 ≤ n) {a c e α : Fin (n - 1)}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e) :
    orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α] =
      (((n : ℝ) - 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨γ, hαγ⟩ := secondDistinct_exists hn α
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨_, _, ⟨_, _, _, hTN, _⟩⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_six_T hn hac hae hce hαγ] at hTN
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  set N := orthHaarIntegral (n - 1) 6 ![a, a, c, c, e, e] ![α, α, α, α, α, α]
  have h0 := congrArg (· * ((n : ℝ) + 3)) hTN
  have hdiv : (-1 / ((n : ℝ) + 3)) * kappa2 n * ((n : ℝ) + 3) = -kappa2 n := by
    calc (-1 / ((n : ℝ) + 3)) * kappa2 n * ((n : ℝ) + 3)
        = (-1 * kappa2 n) * (((n : ℝ) + 3) / ((n : ℝ) + 3)) := by ring
      _ = -kappa2 n := by rw [div_self hnp3, mul_one]; ring
  have hN1 : N * ((n : ℝ) + 3) = ((n : ℝ) - 2) * kappa2 n := by
    have h1 : 0 = ((n : ℝ) - 2) * ((-1 / ((n : ℝ) + 3)) * kappa2 n * ((n : ℝ) + 3)) +
        N * ((n : ℝ) + 3) := by linarith
    rw [hdiv] at h1
    linarith
  calc N = (N * ((n : ℝ) + 3)) / ((n : ℝ) + 3) := (mul_div_cancel_right₀ N hnp3).symm
    _ = (((n : ℝ) - 2) * kappa2 n) / ((n : ℝ) + 3) := by rw [hN1]
    _ = (((n : ℝ) - 2) / ((n : ℝ) + 3)) * kappa2 n := by ring

/-- Third-order orthogonal coefficient
$M = \mathcal{I}_{aaaacc}^{\alpha\alpha\alpha\alpha\alpha\alpha} =
\frac{3(n - 2)}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_M {n : ℕ} (hn : 4 ≤ n) {a c α : Fin (n - 1)}
    (hac : a ≠ c) :
    orthHaarIntegral (n - 1) 6 ![a, a, a, a, c, c] ![α, α, α, α, α, α] =
      (3 * ((n : ℝ) - 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨e, hae, hce⟩ := thirdDistinct_exists hn a c
  obtain ⟨γ, hαγ⟩ := secondDistinct_exists hn α
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨⟨_, _, hMN, _⟩, _, _⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [hMN, orthHaarIntegral_six_N hn hac hae hce]
  ring

/-- Third-order orthogonal coefficient
$L = \mathcal{I}_{aaaaaa}^{\alpha\alpha\alpha\alpha\alpha\alpha} =
\frac{15(n - 2)}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_L {n : ℕ} (hn : 4 ≤ n) (a α : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![a, a, a, a, a, a] ![α, α, α, α, α, α] =
      (15 * ((n : ℝ) - 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨c, hac⟩ := secondDistinct_exists hn a
  obtain ⟨e, hae, hce⟩ := thirdDistinct_exists hn a c
  obtain ⟨γ, hαγ⟩ := secondDistinct_exists hn α
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨_, ⟨hEL, _, _, _, _⟩, _⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_four_E (by omega) a α, orthHaarIntegral_six_M hn hac] at hEL
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp at hEL ⊢
  linear_combination -hEL

/-- Third-order orthogonal coefficient
$Q = \mathcal{I}_{aaccaa}^{\alpha\alpha\alpha\alpha\gamma\gamma} =
\frac{n}{n + 3}\kappa$. -/
theorem orthHaarIntegral_six_Q {n : ℕ} (hn : 4 ≤ n) {a c α γ : Fin (n - 1)}
    (hac : a ≠ c) (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, γ, γ] =
      ((n : ℝ) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨e, hae, hce⟩ := thirdDistinct_exists hn a c
  obtain ⟨ε, hαε, hγε⟩ := thirdDistinct_exists hn α γ
  obtain ⟨_, ⟨_, _, _, hFS, _⟩, _⟩ := orth6_rel hn hac hae hce hαγ hαε hγε
  rw [orthHaarIntegral_four_F_lower (by omega) hac α,
    orthHaarIntegral_six_S hn hac hae hce hαγ] at hFS
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  set Q := orthHaarIntegral (n - 1) 6 ![a, a, c, c, a, a] ![α, α, α, α, γ, γ]
  have h0 := congrArg (· * ((n : ℝ) + 3)) hFS
  have hdiv : (((n : ℝ) + 2) / ((n : ℝ) + 3)) * kappa2 n * ((n : ℝ) + 3) =
      ((n : ℝ) + 2) * kappa2 n := by
    calc (((n : ℝ) + 2) / ((n : ℝ) + 3)) * kappa2 n * ((n : ℝ) + 3)
        = (((n : ℝ) + 2) * kappa2 n) * (((n : ℝ) + 3) / ((n : ℝ) + 3)) := by ring
      _ = ((n : ℝ) + 2) * kappa2 n := by rw [div_self hnp3, mul_one]
  have hQ1 : Q * ((n : ℝ) + 3) = (n : ℝ) * kappa2 n := by
    have h1 : ((n : ℝ) - 2) * kappa2 n * ((n : ℝ) + 3) =
        ((n : ℝ) - 3) * ((((n : ℝ) + 2) / ((n : ℝ) + 3)) * kappa2 n * ((n : ℝ) + 3)) +
        2 * (Q * ((n : ℝ) + 3)) := by linarith
    rw [hdiv] at h1
    linarith
  calc Q = (Q * ((n : ℝ) + 3)) / ((n : ℝ) + 3) := (mul_div_cancel_right₀ Q hnp3).symm
    _ = ((n : ℝ) * kappa2 n) / ((n : ℝ) + 3) := by rw [hQ1]
    _ = ((n : ℝ) / ((n : ℝ) + 3)) * kappa2 n := by ring

end ThirdOrderOrthCoeffs

end Papers.arxiv_2210_00639
