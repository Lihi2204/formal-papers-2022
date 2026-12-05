/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Murakami, Yohei Tachiya, "Linear
   independence of certain numbers in the base-$b$ number system", arXiv:2205.15601,
   https://arxiv.org/abs/2205.15601. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2205_15601.Defs

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_15601.SchurCongruence
import Papers.arxiv_2205_15601.Vanishing
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Linear Independence of Prime-Progression Base-$b$ Lacunary Series

This module establishes the main linear independence theorem for base-$b$ lacunary series whose
index sets contain all primes in an arithmetic progression, together with its applications to
binary-exponent series $\alpha_{i,j}$, alternating series $\beta_{i,j}$, Kumar's power series
without irrationality assumptions, Jacobi theta values $\vartheta_3(1/b^i)$ and
$\vartheta_4(1/b^i)$, and prime/squarefree index series.

## Main declarations

* `Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_primesInAP`,
  `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_primesInAP`: $\mathbb{Q}$-linear
  independence of `1` and `lacunaryBaseSeries b (S i j) (a i j) i j` (`i ≥ 1`, `j ≥ 2`) when each
  `S i j` contains all primes `q ≡ h i j [MOD d i j]` with `Nat.Coprime (h i j) (d i j)` and each
  `a i j` is nonzero and bounded on `S i j`.
* `Papers.arxiv_2205_15601.alphaLacunarySeries`,
  `Papers.arxiv_2205_15601.alphaLacunarySeries_def`,
  `Papers.arxiv_2205_15601.betaLacunarySeries`,
  `Papers.arxiv_2205_15601.betaLacunarySeries_def`,
  `Papers.arxiv_2205_15601.linearIndependent_one_alphaLacunarySeries`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_alphaLacunarySeries`,
  `Papers.arxiv_2205_15601.linearIndependent_one_betaLacunarySeries`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_betaLacunarySeries`: unconditional linear
  independence for $\alpha_{i,j} = \sum_{n=1}^\infty b^{-in^j}$ and
  $\beta_{i,j} = \sum_{n=1}^\infty (-1)^n b^{-in^j}$.
* `Papers.arxiv_2205_15601.linearIndependent_one_alphaLacunarySeries_const_pow`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_alphaLacunarySeries_const_pow`: generalization of
  Kumar's theorem without the $k$-th root irrationality hypothesis.
* `Papers.arxiv_2205_15601.alphaLacunarySeries_two_eq_riemannPsi`,
  `Papers.arxiv_2205_15601.alphaLacunarySeries_two_eq_jacobiTheta₃`,
  `Papers.arxiv_2205_15601.betaLacunarySeries_two_eq_jacobiTheta₄`,
  `Papers.arxiv_2205_15601.linearIndependent_one_jacobiTheta₃_inv_pow`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_jacobiTheta₃_inv_pow`,
  `Papers.arxiv_2205_15601.linearIndependent_jacobiTheta₃_inv_pow`,
  `Papers.arxiv_2205_15601.linearIndepOn_jacobiTheta₃_inv_pow`,
  `Papers.arxiv_2205_15601.linearIndependent_one_jacobiTheta₄_inv_pow`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_jacobiTheta₄_inv_pow`,
  `Papers.arxiv_2205_15601.linearIndependent_jacobiTheta₄_inv_pow`,
  `Papers.arxiv_2205_15601.linearIndepOn_jacobiTheta₄_inv_pow`: Jacobi theta series identities and
  $\mathbb{Q}$-linear independence of $\{\vartheta_\ell(1/b^i)\}_{i \ge 1}$ ($\ell \in \{3, 4\}$).
* `Papers.arxiv_2205_15601.gammaLacunarySeries`,
  `Papers.arxiv_2205_15601.gammaLacunarySeries_def`,
  `Papers.arxiv_2205_15601.squarefreeLacunarySeries`,
  `Papers.arxiv_2205_15601.squarefreeLacunarySeries_def`,
  `Papers.arxiv_2205_15601.squarefreeLacunarySeries_eq_tsum_squarefree`,
  `Papers.arxiv_2205_15601.linearIndependent_one_gammaLacunarySeries`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_gammaLacunarySeries`,
  `Papers.arxiv_2205_15601.linearIndependent_one_squarefreeLacunarySeries`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_squarefreeLacunarySeries`: prime-indexed and
  squarefree-indexed corollaries.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_15601

/-- **Main linear independence theorem for prime-progression base-$b$ lacunary series**: for any
integer base `b ≥ 2`, index sets `S i j` (`1 ≤ i`, `2 ≤ j`) containing all primes
`q ≡ h i j [MOD d i j]` (`1 ≤ d i j`, `Nat.Coprime (h i j) (d i j)`), and nonzero bounded integer
sequences `a i j` on `S i j`, the family consisting of `1` together with
`lacunaryBaseSeries b (S i j) (a i j) i j` is linearly independent over `ℚ` (even if `0 ∈ S i j`,
since `n = 0` shifts the series by `a i j 0 ∈ ℤ`). -/
theorem linearIndependent_lacunaryBaseSeries_primesInAP {b : ℕ} (hb : 2 ≤ b)
    (S : ℕ → ℕ → Set ℕ) (a : ℕ → ℕ → ℕ → ℤ) (d h : ℕ → ℕ → ℕ)
    (hd_pos : ∀ i j, 1 ≤ i → 2 ≤ j → 1 ≤ d i j)
    (hcop : ∀ i j, 1 ≤ i → 2 ≤ j → Nat.Coprime (h i j) (d i j))
    (hS_prime : ∀ i j, 1 ≤ i → 2 ≤ j →
      ∀ q : ℕ, q.Prime → q ≡ h i j [MOD d i j] → q ∈ S i j)
    (ha_ne : ∀ i j, 1 ≤ i → 2 ≤ j → ∀ n ∈ S i j, a i j n ≠ 0)
    (ha_bdd : ∀ i j, 1 ≤ i → 2 ≤ j → ∃ C : ℕ, ∀ n ∈ S i j, |a i j n| ≤ (C : ℤ)) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
        lacunaryBaseSeries b (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2) := by
  classical
  let ι := ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ))
  refine linearIndependent_option_one_of_int
    (fun p : ι ↦ lacunaryBaseSeries b (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2) ?_
  intro t c₀ c hrel
  have hC_ex : ∀ p : ι, ∃ C : ℕ, ∀ n ∈ S p.1.1 p.1.2, |a p.1.1 p.1.2 n| ≤ (C : ℤ) := fun p ↦
    ha_bdd p.1.1 p.1.2 p.2.1 p.2.2
  choose C hC using hC_ex
  let B : ℕ := ∑ p ∈ t, (c p).natAbs * C p
  let N : ℕ := 2 * B + 2
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_large : 2 * B < b ^ N := by
    have h1 : 2 * B < N := by omega
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    have h3 : 2 ^ N ≤ b ^ N := Nat.pow_le_pow_left hb N
    exact h1.trans (h2.trans_le h3)
  have hstrong : ∀ M : ℕ, ∀ p ∈ t, p.1.1 + p.1.2 ≤ M → c p = 0 := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro p₀ hp₀ hp₀_le
      let i₀ : ℕ := p₀.1.1
      let j₀ : ℕ := p₀.1.2
      have hi₀ : 1 ≤ i₀ := p₀.2.1
      have hj₀ : 2 ≤ j₀ := p₀.2.2
      let A : Finset (ℕ × ℕ) := t.image Subtype.val
      have hA₂ : ∀ r ∈ A, 2 ≤ r.2 := by
        intro r hr
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr
        exact p.2.2
      obtain ⟨q, hq_prime, -, hq_mod, hwin, hdiv⟩ :=
        exists_prime_in_ap_isolated_power (hd_pos i₀ j₀ hi₀ hj₀) (hcop i₀ j₀ hi₀ hj₀)
          hi₀ hj₀ hN2 A hA₂ 0
      let M₀ : ℕ := i₀ * q ^ j₀
      have hNm1 : N - 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hNM : N ≤ M₀ := by
        have hlt := (hwin (N - 1) hNm1).1
        omega
      have hisol : ∀ p ∈ t, ∀ u ∈ Finset.Ico 1 N,
          lacunaryDigit (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2 (M₀ - u) = 0 ∧
            lacunaryDigit (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2 (M₀ + u) = 0 := by
        intro p hp u hu
        have hpA : p.1 ∈ A := Finset.mem_image_of_mem Subtype.val hp
        have havoid := (hwin u hu).2 p.1 hpA
        exact ⟨lacunaryDigit_eq_zero_of_forall_ne fun k _ ↦ (havoid k).1,
          lacunaryDigit_eq_zero_of_forall_ne fun k _ ↦ (havoid k).2⟩
      have hvanish := vanishing_coeff_sum_at_isolated_exp t b hb
        (fun p ↦ S p.1.1 p.1.2) (fun p ↦ a p.1.1 p.1.2) C (fun p ↦ p.1)
        (fun p _ ↦ p.2.1) (fun p _ ↦ Nat.le_of_lt p.2.2) (fun p _ ↦ hC p) c₀ c hrel
        hN1 hNM hN_large hisol
      have hother : ∀ p ∈ t, p ≠ p₀ →
          c p * lacunaryDigit (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2 M₀ = 0 := by
        intro p hp hp_ne
        by_cases hcp0 : c p = 0
        · simp [hcp0]
        · have hne : ∀ k ∈ S p.1.1 p.1.2, p.1.1 * k ^ p.1.2 ≠ M₀ := by
            intro k _ hk_eq
            have hpA : p.1 ∈ A := Finset.mem_image_of_mem Subtype.val hp
            have hdvds := hdiv p.1 hpA p.2.1 k hk_eq.symm
            have hle1 : p.1.1 ≤ i₀ := Nat.le_of_dvd hi₀ hdvds.1
            have hle2 : p.1.2 ≤ j₀ := Nat.le_of_dvd (by omega : 0 < j₀) hdvds.2
            have hne_pair : p.1 ≠ p₀.1 := fun hEq ↦ hp_ne (Subtype.ext hEq)
            have hne_coord : p.1.1 ≠ i₀ ∨ p.1.2 ≠ j₀ := by
              by_cases h1 : p.1.1 = i₀
              · exact Or.inr fun h2 ↦ hne_pair (Prod.ext h1 h2)
              · exact Or.inl h1
            have hlt_sum : p.1.1 + p.1.2 < M := by rcases hne_coord with h1 | h2 <;> omega
            exact hcp0 (ih (p.1.1 + p.1.2) hlt_sum p hp le_rfl)
          rw [lacunaryDigit_eq_zero_of_forall_ne hne, mul_zero]
      have hsingle :
          c p₀ * lacunaryDigit (S i₀ j₀) (a i₀ j₀) i₀ j₀ M₀ = 0 := by
        rw [← Finset.sum_eq_single p₀ (fun p hp hne ↦ hother p hp hne)
          (fun hp ↦ False.elim (hp hp₀))]
        exact hvanish
      have hq_mem : q ∈ S i₀ j₀ := hS_prime i₀ j₀ hi₀ hj₀ q hq_prime hq_mod
      rw [lacunaryDigit_mul_pow hi₀ (by omega : 1 ≤ j₀) hq_mem] at hsingle
      have haq_ne : a i₀ j₀ q ≠ 0 := ha_ne i₀ j₀ hi₀ hj₀ q hq_mem
      exact (mul_eq_zero.mp hsingle).resolve_right haq_ne
  intro p hp
  exact hstrong (p.1.1 + p.1.2) p hp le_rfl

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_primesInAP`. -/
theorem linearIndepOn_lacunaryBaseSeries_primesInAP {b : ℕ} (hb : 2 ≤ b)
    (S : ℕ → ℕ → Set ℕ) (a : ℕ → ℕ → ℕ → ℤ) (d h : ℕ → ℕ → ℕ)
    (hd_pos : ∀ i j, 1 ≤ i → 2 ≤ j → 1 ≤ d i j)
    (hcop : ∀ i j, 1 ≤ i → 2 ≤ j → Nat.Coprime (h i j) (d i j))
    (hS_prime : ∀ i j, 1 ≤ i → 2 ≤ j →
      ∀ q : ℕ, q.Prime → q ≡ h i j [MOD d i j] → q ∈ S i j)
    (ha_ne : ∀ i j, 1 ≤ i → 2 ≤ j → ∀ n ∈ S i j, a i j n ≠ 0)
    (ha_bdd : ∀ i j, 1 ≤ i → 2 ≤ j → ∃ C : ℕ, ∀ n ∈ S i j, |a i j n| ≤ (C : ℤ)) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
          lacunaryBaseSeries b (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2)) :=
  linearIndepOn_insert_one_of_linearIndependent _
    (linearIndependent_lacunaryBaseSeries_primesInAP hb S a d h hd_pos hcop hS_prime
      ha_ne ha_bdd)

/-- The unit-coefficient base-$b$ lacunary series $\alpha_{i,j} = \sum_{n=1}^{\infty} b^{-in^j}$. -/
@[expose] def alphaLacunarySeries (b i j : ℕ) : ℝ :=
  lacunaryBaseSeries b (Set.Ici 1) (fun _ ↦ 1) i j

/-- Definitional unfolding of `Papers.arxiv_2205_15601.alphaLacunarySeries`. -/
lemma alphaLacunarySeries_def (b i j : ℕ) :
    alphaLacunarySeries b i j = lacunaryBaseSeries b (Set.Ici 1) (fun _ ↦ 1) i j := rfl

/-- The alternating base-$b$ lacunary series $\beta_{i,j} = \sum_{n=1}^{\infty} (-1)^n b^{-in^j}$.
-/
@[expose] def betaLacunarySeries (b i j : ℕ) : ℝ :=
  lacunaryBaseSeries b (Set.Ici 1) (fun n ↦ (-1 : ℤ) ^ n) i j

/-- Definitional unfolding of `Papers.arxiv_2205_15601.betaLacunarySeries`. -/
lemma betaLacunarySeries_def (b i j : ℕ) :
    betaLacunarySeries b i j = lacunaryBaseSeries b (Set.Ici 1) (fun n ↦ (-1 : ℤ) ^ n) i j := rfl

/-- For any integer `b ≥ 2`, `{1, α_{i,j} | 1 ≤ i, 2 ≤ j}` is linearly independent over `ℚ`. -/
theorem linearIndependent_one_alphaLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
        alphaLacunarySeries b p.1.1 p.1.2) := by
  simp_rw [alphaLacunarySeries_def]
  exact linearIndependent_lacunaryBaseSeries_primesInAP hb
    (fun _ _ ↦ Set.Ici 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ Nat.coprime_one_left 1)
    (fun _ _ _ _ q hq _ ↦ hq.one_le) (fun _ _ _ _ _ _ ↦ one_ne_zero)
    (fun _ _ _ _ ↦ ⟨1, fun _ _ ↦ by norm_num⟩)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_alphaLacunarySeries`. -/
theorem linearIndepOn_one_alphaLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
          alphaLacunarySeries b p.1.1 p.1.2)) :=
  linearIndepOn_insert_one_of_linearIndependent _ (linearIndependent_one_alphaLacunarySeries hb)

/-- For any integer `b ≥ 2`, `{1, β_{i,j} | 1 ≤ i, 2 ≤ j}` is linearly independent over `ℚ`. -/
theorem linearIndependent_one_betaLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
        betaLacunarySeries b p.1.1 p.1.2) := by
  simp_rw [betaLacunarySeries_def]
  exact linearIndependent_lacunaryBaseSeries_primesInAP hb
    (fun _ _ ↦ Set.Ici 1) (fun _ _ n ↦ (-1 : ℤ) ^ n) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ Nat.coprime_one_left 1)
    (fun _ _ _ _ q hq _ ↦ hq.one_le) (fun _ _ _ _ n _ ↦ pow_ne_zero n (by norm_num))
    (fun _ _ _ _ ↦ ⟨1, fun n _ ↦ by simp⟩)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_betaLacunarySeries`. -/
theorem linearIndepOn_one_betaLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
          betaLacunarySeries b p.1.1 p.1.2)) :=
  linearIndepOn_insert_one_of_linearIndependent _ (linearIndependent_one_betaLacunarySeries hb)

/-- **Unconditional generalization of Kumar's theorem**: for integers `k ≥ 2`, `b ≥ 2`, and
strictly increasing positive integers `a 0 < a 1 < ... < a (m - 1)`, the numbers
`1, ∑_{n=1}^∞ b^{-a r * n^k}` are linearly independent over `ℚ` (with no irrationality assumption
on `(a r / a r')^{1/k}`). -/
theorem linearIndependent_one_alphaLacunarySeries_const_pow {k b m : ℕ} (hk : 2 ≤ k)
    (hb : 2 ≤ b) {a : Fin m → ℕ} (ha_mono : StrictMono a) (ha_pos : ∀ r, 1 ≤ a r) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun r : Fin m ↦ alphaLacunarySeries b (a r) k) := by
  let ι := ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ))
  let f : Fin m → ι := fun r ↦ ⟨(a r, k), ha_pos r, hk⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ hEq ↦
    ha_mono.injective (congrArg (fun p : ι ↦ p.1.1) hEq)
  have hcomp :
      (Option.elim · (1 : ℝ) fun p : ι ↦ alphaLacunarySeries b p.1.1 p.1.2) ∘ Option.map f =
        (Option.elim · (1 : ℝ) fun r : Fin m ↦ alphaLacunarySeries b (a r) k) := by
    ext x
    cases x <;> rfl
  rw [← hcomp]
  exact (linearIndependent_one_alphaLacunarySeries hb).comp _ (Option.map_injective hf_inj)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_alphaLacunarySeries_const_pow`. -/
theorem linearIndepOn_one_alphaLacunarySeries_const_pow {k b m : ℕ} (hk : 2 ≤ k)
    (hb : 2 ≤ b) {a : Fin m → ℕ} (ha_mono : StrictMono a) (ha_pos : ∀ r, 1 ≤ a r) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ) (Set.range fun r : Fin m ↦ alphaLacunarySeries b (a r) k)) :=
  linearIndepOn_insert_one_of_linearIndependent _
    (linearIndependent_one_alphaLacunarySeries_const_pow hk hb ha_mono ha_pos)

private lemma alphaLacunarySeries_two_arg_exp (b i n : ℕ) (hb : 2 ≤ b) :
    Real.exp (-Real.pi * (n : ℝ) ^ 2 * ((i : ℝ) * Real.log b / Real.pi)) =
      1 / (b : ℝ) ^ (i * n ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hexp_arg :
      -Real.pi * (n : ℝ) ^ 2 * ((i : ℝ) * Real.log b / Real.pi) =
        -(((i * n ^ 2 : ℕ) : ℝ) * Real.log b) := by
    push_cast
    field_simp [hpi]
  rw [hexp_arg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hb_pos, one_div]

/-- Identity connecting $\alpha_{i,2}$ to Riemann's $\psi$ at $i \log b / \pi$ (`b ≥ 2`). -/
theorem alphaLacunarySeries_two_eq_riemannPsi {b : ℕ} (i : ℕ) (hb : 2 ≤ b) :
    alphaLacunarySeries b i 2 = Real.riemannPsi ((i : ℝ) * Real.log b / Real.pi) := by
  rw [alphaLacunarySeries_def, lacunaryBaseSeries_def, Real.riemannPsi_def]
  let e : ℕ ≃ Set.Ici (1 : ℕ) :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun k ↦ k.1 - 1
      left_inv := fun n ↦ Nat.add_sub_cancel n 1
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2) }
  rw [← e.tsum_eq fun k : Set.Ici (1 : ℕ) ↦ (1 : ℤ) / (b : ℝ) ^ (i * k.1 ^ 2)]
  refine tsum_congr fun n ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Int.cast_one]
  exact (alphaLacunarySeries_two_arg_exp b i (n + 1) hb).symm

/-- Identity $\alpha_{i,2} = (\vartheta_3(i \log b / \pi) - 1) / 2$ corresponding to
$\alpha_{i,2} = (\vartheta_3(1 / b^i) - 1) / 2$ for `b ≥ 2` and `1 ≤ i`. -/
theorem alphaLacunarySeries_two_eq_jacobiTheta₃ {b i : ℕ} (hb : 2 ≤ b) (hi : 1 ≤ i) :
    alphaLacunarySeries b i 2 =
      (Real.jacobiTheta₃ ((i : ℝ) * Real.log b / Real.pi) - 1) / 2 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hx_pos : 0 < (i : ℝ) * Real.log b / Real.pi := by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    exact div_pos (mul_pos hi_pos (Real.log_pos hb1)) Real.pi_pos
  rw [alphaLacunarySeries_two_eq_riemannPsi i hb,
    Real.riemannPsi_eq_jacobiTheta₃_sub_one_div_two hx_pos]

/-- Identity $\beta_{i,2} = (\vartheta_4(i \log b / \pi) - 1) / 2$ corresponding to
$\beta_{i,2} = (\vartheta_4(1 / b^i) - 1) / 2$ for `b ≥ 2` and `1 ≤ i`. -/
theorem betaLacunarySeries_two_eq_jacobiTheta₄ {b i : ℕ} (hb : 2 ≤ b) (hi : 1 ≤ i) :
    betaLacunarySeries b i 2 =
      (Real.jacobiTheta₄ ((i : ℝ) * Real.log b / Real.pi) - 1) / 2 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hx_pos : 0 < (i : ℝ) * Real.log b / Real.pi := by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    exact div_pos (mul_pos hi_pos (Real.log_pos hb1)) Real.pi_pos
  let f : ℤ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * ((i : ℝ) * Real.log b / Real.pi))
  have hf_even : f.Even := fun n ↦ by
    have hneg : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    simp only [f, Int.cast_neg, neg_sq, hneg]
  have hf_sum : Summable f := Real.summable_neg_one_zpow_mul_exp_neg_pi_mul_sq_int hx_pos
  have htheta4 :
      Real.jacobiTheta₄ ((i : ℝ) * Real.log b / Real.pi) = 1 + 2 * ∑' n : ℕ+, f (n : ℤ) := by
    have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_sum
    have hf0 : f 0 = 1 := by simp [f]
    simpa only [Real.jacobiTheta₄_def, nsmul_eq_mul, Nat.cast_ofNat, hf0] using hsplit
  let e : ℕ+ ≃ Set.Ici (1 : ℕ) :=
    { toFun := fun n ↦ ⟨n.1, n.2⟩
      invFun := fun k ↦ ⟨k.1, k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_eq : (∑' n : ℕ+, f (n : ℤ)) = betaLacunarySeries b i 2 := by
    rw [betaLacunarySeries_def, lacunaryBaseSeries_def, ← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have he : (e n).1 = (n : ℕ) := rfl
    have hterm := alphaLacunarySeries_two_arg_exp b i (n : ℕ) hb
    have hpow : (((-1 : ℤ) ^ (n : ℕ) : ℤ) : ℝ) = (-1 : ℝ) ^ ((n : ℕ) : ℤ) := by
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one, zpow_natCast]
    dsimp only [f]
    rw [he, Int.cast_natCast, hterm, hpow, mul_one_div]
  linarith [htheta4, hsum_eq]

private lemma linearIndependent_one_add_two_mul {ι : Type*} (v : ι → ℝ)
    (hv : LinearIndependent ℚ (Option.elim · (1 : ℝ) v)) :
    LinearIndependent ℚ (Option.elim · (1 : ℝ) fun i ↦ 1 + 2 * v i) := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg x hx
  let t : Finset ι := s.preimage some (Option.some_injective ι).injOn
  have ht_image : t.image some = s.erase none := by
    ext y
    cases y with
    | none => simp [t]
    | some p => simp [t, Finset.mem_preimage]
  let g' : Option ι → ℚ
    | none => (if none ∈ s then g none else 0) + ∑ p ∈ t, g (some p)
    | some p => 2 * (if some p ∈ s then g (some p) else 0)
  have hsum_t : ∑ p ∈ t, g' (some p) • v p = ∑ p ∈ t, (2 * g (some p)) • v p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hps : some p ∈ s := Finset.mem_preimage.mp hp
    simp [g', hps]
  have hsum_orig :
      ∑ y ∈ s, g y • Option.elim y (1 : ℝ) (fun i ↦ 1 + 2 * v i) =
        (if none ∈ s then g none else 0) • (1 : ℝ) +
          ∑ p ∈ t, g (some p) • (1 + 2 * v p) := by
    have ht_sum : ∑ p ∈ t, g (some p) • (1 + 2 * v p) =
        ∑ y ∈ s.erase none, g y • Option.elim y (1 : ℝ) (fun i ↦ 1 + 2 * v i) := by
      rw [← ht_image, Finset.sum_image (fun p _ q _ hpq ↦ Option.some_injective ι hpq)]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [ht_sum]
    by_cases hnone : none ∈ s
    · simp only [hnone, ↓reduceIte]
      have hadd := Finset.add_sum_erase s
        (fun y ↦ g y • Option.elim y (1 : ℝ) (fun i ↦ 1 + 2 * v i)) hnone
      rw [← hadd, Option.elim_none]
    · simp [hnone]
  have hrel' : ∑ y ∈ insert none (t.image some), g' y • Option.elim y (1 : ℝ) v = 0 := by
    have hnot : none ∉ t.image some := by simp
    rw [Finset.sum_insert hnot,
      Finset.sum_image (fun p _ q _ hpq ↦ Option.some_injective ι hpq)]
    simp only [Option.elim_none, Option.elim_some]
    rw [hsum_t]
    have hexpand :
        ((if none ∈ s then g none else 0) + ∑ p ∈ t, g (some p)) • (1 : ℝ) +
            ∑ p ∈ t, (2 * g (some p)) • v p =
          (if none ∈ s then g none else 0) • (1 : ℝ) +
            ∑ p ∈ t, g (some p) • (1 + 2 * v p) := by
      rw [add_smul, Finset.sum_smul]
      have hterm : ∑ p ∈ t, (2 * g (some p)) • v p =
          ∑ p ∈ t, (g (some p) • (1 + 2 * v p) - g (some p) • (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [smul_add, Rat.smul_def, Rat.smul_def, Rat.smul_def]
        push_cast
        ring
      rw [hterm, Finset.sum_sub_distrib]
      ring
    rw [hexpand, ← hsum_orig, hg]
  have hg'_zero := hv (insert none (t.image some)) g' hrel'
  cases x with
  | none =>
    have hnone_eq : g' none = 0 := hg'_zero none (Finset.mem_insert_self _ _)
    have hsum_tp : ∑ p ∈ t, g (some p) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hps : some p ∈ insert none (t.image some) :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)
      have hsp := hg'_zero (some p) hps
      have hps_s : some p ∈ s := Finset.mem_preimage.mp hp
      simp only [g', hps_s, ↓reduceIte] at hsp
      linarith
    simp only [g', hx, ↓reduceIte, hsum_tp, add_zero] at hnone_eq
    exact hnone_eq
  | some p =>
    have hp_t : p ∈ t := Finset.mem_preimage.mpr hx
    have hps : some p ∈ insert none (t.image some) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp_t)
    have hsp := hg'_zero (some p) hps
    simp only [g', hx, ↓reduceIte] at hsp
    linarith

/-- $\mathbb{Q}$-linear independence of `1` together with $\vartheta_3(i \log b / \pi)$
($i \ge 1$, `b ≥ 2`), corresponding to $\{1, \vartheta_3(1 / b^i)\}_{i \ge 1}$. -/
theorem linearIndependent_one_jacobiTheta₃_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦
        Real.jacobiTheta₃ ((i.1 : ℝ) * Real.log b / Real.pi)) := by
  let ι := ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ))
  let emb : Set.Ici (1 : ℕ) → ι :=
    fun i ↦ ⟨(i.1, 2), ⟨i.2, show (2 : ℕ) ≤ 2 from le_rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun i₁ i₂ hEq ↦
    Subtype.ext (congrArg (fun p : ι ↦ p.1.1) hEq)
  have hα :
      LinearIndependent ℚ
        (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦ alphaLacunarySeries b i.1 2) := by
    have hcomp :
        (Option.elim · (1 : ℝ) fun p : ι ↦ alphaLacunarySeries b p.1.1 p.1.2) ∘ Option.map emb =
          (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦ alphaLacunarySeries b i.1 2) := by
      ext x
      cases x <;> rfl
    rw [← hcomp]
    exact (linearIndependent_one_alphaLacunarySeries hb).comp _ (Option.map_injective hemb_inj)
  have hθ := linearIndependent_one_add_two_mul _ hα
  have hfun :
      (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦ 1 + 2 * alphaLacunarySeries b i.1 2) =
        (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦
          Real.jacobiTheta₃ ((i.1 : ℝ) * Real.log b / Real.pi)) := by
    ext x
    cases x with
    | none => rfl
    | some i =>
      simp only [Option.elim_some]
      rw [alphaLacunarySeries_two_eq_jacobiTheta₃ hb i.2]
      ring
  rwa [← hfun]

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_jacobiTheta₃_inv_pow`. -/
theorem linearIndepOn_one_jacobiTheta₃_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun i : Set.Ici (1 : ℕ) ↦
          Real.jacobiTheta₃ ((i.1 : ℝ) * Real.log b / Real.pi))) :=
  linearIndepOn_insert_one_of_linearIndependent _ (linearIndependent_one_jacobiTheta₃_inv_pow hb)

/-- $\mathbb{Q}$-linear independence of the Jacobi theta values $\vartheta_3(i \log b / \pi)$
($i \ge 1$, `b ≥ 2`), corresponding to $\{\vartheta_3(1 / b^i)\}_{i \ge 1}$. -/
theorem linearIndependent_jacobiTheta₃_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ fun i : Set.Ici (1 : ℕ) ↦
      Real.jacobiTheta₃ ((i.1 : ℝ) * Real.log b / Real.pi) :=
  (linearIndependent_one_jacobiTheta₃_inv_pow hb).comp some (Option.some_injective _)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_jacobiTheta₃_inv_pow`. -/
theorem linearIndepOn_jacobiTheta₃_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (Set.range fun i : Set.Ici (1 : ℕ) ↦
        Real.jacobiTheta₃ ((i.1 : ℝ) * Real.log b / Real.pi)) :=
  (linearIndependent_jacobiTheta₃_inv_pow hb).linearIndepOn_id

/-- $\mathbb{Q}$-linear independence of `1` together with $\vartheta_4(i \log b / \pi)$
($i \ge 1$, `b ≥ 2`), corresponding to $\{1, \vartheta_4(1 / b^i)\}_{i \ge 1}$. -/
theorem linearIndependent_one_jacobiTheta₄_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦
        Real.jacobiTheta₄ ((i.1 : ℝ) * Real.log b / Real.pi)) := by
  let ι := ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ))
  let emb : Set.Ici (1 : ℕ) → ι :=
    fun i ↦ ⟨(i.1, 2), ⟨i.2, show (2 : ℕ) ≤ 2 from le_rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun i₁ i₂ hEq ↦
    Subtype.ext (congrArg (fun p : ι ↦ p.1.1) hEq)
  have hβ :
      LinearIndependent ℚ
        (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦ betaLacunarySeries b i.1 2) := by
    have hcomp :
        (Option.elim · (1 : ℝ) fun p : ι ↦ betaLacunarySeries b p.1.1 p.1.2) ∘ Option.map emb =
          (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦ betaLacunarySeries b i.1 2) := by
      ext x
      cases x <;> rfl
    rw [← hcomp]
    exact (linearIndependent_one_betaLacunarySeries hb).comp _ (Option.map_injective hemb_inj)
  have hθ := linearIndependent_one_add_two_mul _ hβ
  have hfun :
      (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦ 1 + 2 * betaLacunarySeries b i.1 2) =
        (Option.elim · (1 : ℝ) fun i : Set.Ici (1 : ℕ) ↦
          Real.jacobiTheta₄ ((i.1 : ℝ) * Real.log b / Real.pi)) := by
    ext x
    cases x with
    | none => rfl
    | some i =>
      simp only [Option.elim_some]
      rw [betaLacunarySeries_two_eq_jacobiTheta₄ hb i.2]
      ring
  rwa [← hfun]

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_jacobiTheta₄_inv_pow`. -/
theorem linearIndepOn_one_jacobiTheta₄_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun i : Set.Ici (1 : ℕ) ↦
          Real.jacobiTheta₄ ((i.1 : ℝ) * Real.log b / Real.pi))) :=
  linearIndepOn_insert_one_of_linearIndependent _ (linearIndependent_one_jacobiTheta₄_inv_pow hb)

/-- $\mathbb{Q}$-linear independence of the Jacobi theta values $\vartheta_4(i \log b / \pi)$
($i \ge 1$, `b ≥ 2`), corresponding to $\{\vartheta_4(1 / b^i)\}_{i \ge 1}$. -/
theorem linearIndependent_jacobiTheta₄_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ fun i : Set.Ici (1 : ℕ) ↦
      Real.jacobiTheta₄ ((i.1 : ℝ) * Real.log b / Real.pi) :=
  (linearIndependent_one_jacobiTheta₄_inv_pow hb).comp some (Option.some_injective _)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_jacobiTheta₄_inv_pow`. -/
theorem linearIndepOn_jacobiTheta₄_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (Set.range fun i : Set.Ici (1 : ℕ) ↦
        Real.jacobiTheta₄ ((i.1 : ℝ) * Real.log b / Real.pi)) :=
  (linearIndependent_jacobiTheta₄_inv_pow hb).linearIndepOn_id

/-- Prime-indexed base-$b$ lacunary series $\gamma_{i,j} = \sum_{p \text{ prime}} b^{-ip^j}$. -/
@[expose] def gammaLacunarySeries (b i j : ℕ) : ℝ :=
  lacunaryBaseSeries b {p : ℕ | p.Prime} (fun _ ↦ 1) i j

/-- Definitional unfolding of `Papers.arxiv_2205_15601.gammaLacunarySeries`. -/
lemma gammaLacunarySeries_def (b i j : ℕ) :
    gammaLacunarySeries b i j = lacunaryBaseSeries b {p : ℕ | p.Prime} (fun _ ↦ 1) i j := rfl

/-- Squarefree-indexed base-$b$ lacunary series $\sum_{n \text{ squarefree}} b^{-in^j}$. -/
@[expose] def squarefreeLacunarySeries (b i j : ℕ) : ℝ :=
  lacunaryBaseSeries b {n : ℕ | 1 ≤ n ∧ Squarefree n} (fun _ ↦ 1) i j

/-- Definitional unfolding of `Papers.arxiv_2205_15601.squarefreeLacunarySeries`. -/
lemma squarefreeLacunarySeries_def (b i j : ℕ) :
    squarefreeLacunarySeries b i j =
      lacunaryBaseSeries b {n : ℕ | 1 ≤ n ∧ Squarefree n} (fun _ ↦ 1) i j := rfl

/-- Equivalence of `squarefreeLacunarySeries` with summing directly over `{n : ℕ | Squarefree n}`
(since `0` is not squarefree). -/
theorem squarefreeLacunarySeries_eq_tsum_squarefree (b i j : ℕ) :
    squarefreeLacunarySeries b i j =
      lacunaryBaseSeries b {n : ℕ | Squarefree n} (fun _ ↦ 1) i j := by
  have hset : ({n : ℕ | 1 ≤ n ∧ Squarefree n} : Set ℕ) = {n : ℕ | Squarefree n} := by
    ext n
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hn
    exact Nat.pos_of_ne_zero hn.ne_zero
  rw [squarefreeLacunarySeries_def, hset]

/-- For any integer `b ≥ 2`, `{1, γ_{i,j} | 1 ≤ i, 2 ≤ j}` is linearly independent over `ℚ`. -/
theorem linearIndependent_one_gammaLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
        gammaLacunarySeries b p.1.1 p.1.2) := by
  simp_rw [gammaLacunarySeries_def]
  exact linearIndependent_lacunaryBaseSeries_primesInAP hb
    (fun _ _ ↦ {p : ℕ | p.Prime}) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ Nat.coprime_one_left 1) (fun _ _ _ _ q hq _ ↦ hq)
    (fun _ _ _ _ _ _ ↦ one_ne_zero) (fun _ _ _ _ ↦ ⟨1, fun _ _ ↦ by norm_num⟩)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_gammaLacunarySeries`. -/
theorem linearIndepOn_one_gammaLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
          gammaLacunarySeries b p.1.1 p.1.2)) :=
  linearIndepOn_insert_one_of_linearIndependent _ (linearIndependent_one_gammaLacunarySeries hb)

/-- For any integer `b ≥ 2`, `1` together with the squarefree-indexed series
`squarefreeLacunarySeries b i j` (`1 ≤ i`, `2 ≤ j`) is linearly independent over `ℚ`. -/
theorem linearIndependent_one_squarefreeLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
        squarefreeLacunarySeries b p.1.1 p.1.2) := by
  simp_rw [squarefreeLacunarySeries_def]
  exact linearIndependent_lacunaryBaseSeries_primesInAP hb
    (fun _ _ ↦ {n : ℕ | 1 ≤ n ∧ Squarefree n}) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ Nat.coprime_one_left 1)
    (fun _ _ _ _ q hq _ ↦ ⟨hq.one_le, hq.squarefree⟩)
    (fun _ _ _ _ _ _ ↦ one_ne_zero) (fun _ _ _ _ ↦ ⟨1, fun _ _ ↦ by norm_num⟩)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_squarefreeLacunarySeries`. -/
theorem linearIndepOn_one_squarefreeLacunarySeries {b : ℕ} (hb : 2 ≤ b) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
          squarefreeLacunarySeries b p.1.1 p.1.2)) :=
  linearIndepOn_insert_one_of_linearIndependent _
    (linearIndependent_one_squarefreeLacunarySeries hb)

/-- Intended-domain non-vacuity sanity check: the prime-progression hypotheses of
`Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_primesInAP` are jointly inhabited
by `b = 2`, non-constant prime progressions `q ≡ 1 [MOD 4]`, and non-constant bounded alternating
coefficients `a i j n = (-1)^n * (i + 1)`. -/
theorem linearIndependent_lacunaryBaseSeries_primesInAP_witness :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
        lacunaryBaseSeries 2 {n : ℕ | 1 ≤ n ∧ ((n.Prime ∧ n ≡ 1 [MOD 4]) ∨ n = p.1.1 + p.1.2)}
          (fun n ↦ (-1 : ℤ) ^ n * ((p.1.1 : ℤ) + 1)) p.1.1 p.1.2) :=
  linearIndependent_lacunaryBaseSeries_primesInAP (by norm_num)
    (fun i j ↦ {n : ℕ | 1 ≤ n ∧ ((n.Prime ∧ n ≡ 1 [MOD 4]) ∨ n = i + j)})
    (fun i _ n ↦ (-1 : ℤ) ^ n * ((i : ℤ) + 1))
    (fun _ _ ↦ 4) (fun _ _ ↦ 1)
    (fun _ _ _ _ ↦ by norm_num)
    (fun _ _ _ _ ↦ Nat.coprime_one_left 4)
    (fun _ _ _ _ q hq hmod ↦ ⟨hq.one_le, Or.inl ⟨hq, hmod⟩⟩)
    (fun i _ hi _ n _ ↦ mul_ne_zero (pow_ne_zero n (by norm_num)) (by omega))
    (fun i _ _ _ ↦ ⟨i + 1, fun n _ ↦ by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by omega)]
      norm_cast⟩)

end Papers.arxiv_2205_15601

end
