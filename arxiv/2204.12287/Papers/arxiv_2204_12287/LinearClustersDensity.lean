module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v4),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.MaxPrimeFac
public import PaperLib.NumberTheory.PrimeClusters.MaynardClusters

import Papers.arxiv_2204_12287.WellDistributedUniv

/-!
# Linear-Form Prime Clusters and Theorem 1.5

This module formalizes Section 2 (Lemma 2.7, Theorem 2.8, Theorem 2.9) and the Section 3 proof of
Theorem 1.5 (with its smooth-modulus Remark 1.3) from Yong-Gao Chen and Yuchen Ding, *Quantitative
results of the Romanov type representation functions* (`arXiv:2204.12287v4`), inside
`Papers.arxiv_2204_12287.LinearClusters`.

All admissible-subfamily extraction and well-distribution results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), while `maynard_dense_clusters_theorem`,
`maynard_coprime`, `theorem_M_smooth`, and `theorem_M` additionally use the allowlisted Maynard
dense-clusters megatheorem (`Int.maynard_dense_clusters`, via `Int.maynard_dense_clusters_int`
and `Int.maynard_dense_clusters_of_coprime`).

## Main declarations

- `Papers.arxiv_2204_12287.LinearClusters.cd_admissible_subfamily`: Lemma 2.7 extracting
  an admissible subfamily of size $\gg s / \log s$ from $s \ge 5$ distinct coprime linear forms.
- `Papers.arxiv_2204_12287.LinearClusters.maynard_dense_clusters_theorem`: paper-facing statement
  of Maynard's dense prime clusters theorem (Theorem 2.8).
- `Papers.arxiv_2204_12287.LinearClusters.maynard_coprime`: Theorem 2.9 removing
  admissibility for coprime distinct linear forms with both denominator bounds.
- `Papers.arxiv_2204_12287.LinearClusters.theorem_M_smooth`: Remark 1.3 after Theorem 1.5
  for $1 \le u_i \le (\log x)^\beta$ and $P(u_i) < 0.9 \log\log x$.
- `Papers.arxiv_2204_12287.LinearClusters.theorem_M`: Theorem 1.5 for $0 < u_i <
  0.9 \log\log x$, with constants depending only on $\alpha$.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 1.5 (lines 284–296) and Remark 1.3 (lines 297–298):
    `theorem_M`, `theorem_M_smooth`.
  - Section 2, Lemma 2.7 (lines 350–417): `cd_admissible_subfamily`.
  - Section 2, Theorem 2.8 (lines 450–465): `maynard_dense_clusters_theorem`.
  - Section 2, Theorem 2.9 (lines 472–523): `maynard_coprime`.
  - Section 3, proof of Theorem 1.5 (lines 797–835).

## Formalization Notes

- In Theorem 2.9 (`maynard_coprime`), the standing positivity and distinctness conventions
  `1 ≤ u i` (required for $\varphi(u_i) / u_i$ and Lemma 2.7, clarifying the `0 ≤ u_i` slip in
  `main.tex` line 476) and `Function.Injective (fun i ↦ (u i, v i))` (formalizing a set of $k$
  distinct linear forms) are stated explicitly.
-/

public section

namespace Papers.arxiv_2204_12287.LinearClusters

open Finset Real

/-! ### 1. Section 2: Admissible Subfamily Extraction and Maynard's Theorem -/

/-- **Lemma 2.7** (`main.tex` lines 350–355): there is an absolute constant $c > 0$ such
that any family of $s \ge 5$ pairwise distinct integer linear forms $L_i(n) = u_i n + v_i$ with
$u_i \ge 1$ and $\gcd(u_i, v_i) = 1$ contains an admissible subfamily of cardinality
$\ell \ge 1$ satisfying $\ell \ge c s / \log s$. -/
theorem cd_admissible_subfamily :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : ℕ}, 5 ≤ s → ∀ (u v : Fin s → ℤ),
      (∀ i : Fin s, 1 ≤ u i) →
      (∀ i : Fin s, IsCoprime (u i) (v i)) →
      Function.Injective (fun i : Fin s ↦ (u i, v i)) →
      ∃ (ℓ : ℕ) (emb : Fin ℓ ↪ Fin s),
        1 ≤ ℓ ∧ c * ((s : ℝ) / Real.log (s : ℝ)) ≤ (ℓ : ℝ) ∧
        Int.IsAdmissibleLinearForms ℓ (u ∘ emb) (v ∘ emb) :=
  Int.exists_admissible_subfamily_of_coprime

/-- **Theorem 2.8** (`main.tex` lines 450–465, Maynard Theorem 3.1): paper-facing
integer-endpoint statement under `Int.IsMaynardWellDistributed` (Hypothesis 1). -/
theorem maynard_dense_clusters_theorem
    {α θ C_H : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCH : 0 ≤ C_H) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {x : ℤ} {B k : ℕ} {A : Set ℤ} {P : Set ℕ}
        {u : Fin k → ℕ} {v : Fin k → ℤ},
        2 ≤ x → 1 ≤ B → (B : ℝ) ≤ (x : ℝ) ^ α →
        C ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log (x : ℝ)) ^ α →
        (∀ p ∈ P, p.Prime) →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ (x : ℝ) ^ α ∧ 0 ≤ v i ∧ (v i : ℝ) ≤ (x : ℝ) ^ α) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        Int.IsAdmissibleLinearForms k (fun i ↦ (u i : ℤ)) v →
        Int.IsMaynardWellDistributed C_H A P k u v B (x : ℝ) θ →
        ∀ {δ : ℝ}, (Real.log (k : ℝ))⁻¹ < δ →
          δ * ((Int.dyadicCount A (x : ℝ) : ℝ) / Real.log (x : ℝ)) ≤
            (1 / (k : ℝ)) * ((B.totient : ℝ) / (B : ℝ)) *
              ∑ i : Fin k, (((u i).totient : ℝ) / (u i : ℝ)) *
                (Int.linearFormPrimeCount P (u i) (v i) A (x : ℝ) : ℝ) →
          c * ((Int.dyadicCount A (x : ℝ) : ℝ) /
              ((Real.log (x : ℝ)) ^ k * Real.exp (C * (k : ℝ)))) ≤
            (Int.primeClusterCount A P k u v (x : ℝ) (C⁻¹ * δ * Real.log (k : ℝ)) : ℝ) :=
  Int.maynard_dense_clusters_int hα hθ0 hθ1 hCH

/-- **Theorem 2.9** (`main.tex` lines 472–491): removal of admissibility for
pairwise distinct coprime linear forms under `Int.IsMaynardWellDistributed`, providing both the
$(\log x)^k e^{C_1 k}$ and $e^{C_1 (\log x)^\alpha}$ denominator bounds. -/
theorem maynard_coprime
    {α θ C_H : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCH : 0 ≤ C_H) :
    ∃ (C₁ c₁ : ℝ), 0 < C₁ ∧ 0 < c₁ ∧
      ∀ {x : ℝ} {B k : ℕ} {A : Set ℤ} {P : Set ℕ}
        {u : Fin k → ℕ} {v : Fin k → ℤ},
        2 ≤ x → 1 ≤ B → (B : ℝ) ≤ x ^ α →
        C₁ ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log x) ^ α →
        (∀ p ∈ P, p.Prime) →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ x ^ α ∧ 0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α) →
        (∀ i : Fin k, IsCoprime (u i : ℤ) (v i)) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        Int.IsMaynardWellDistributed C_H A P k u v B x θ →
        ∀ {δ : ℝ}, 2 * (Real.log (k : ℝ))⁻¹ < δ →
          (∀ i : Fin k,
            δ * ((Int.dyadicCount A x : ℝ) / Real.log x) ≤
              ((B.totient : ℝ) / (B : ℝ)) * (((u i).totient : ℝ) / (u i : ℝ)) *
                (Int.linearFormPrimeCount P (u i) (v i) A x : ℝ)) →
          c₁ * ((Int.dyadicCount A x : ℝ) /
              ((Real.log x) ^ k * Real.exp (C₁ * (k : ℝ)))) ≤
            (Int.primeClusterCount A P k u v x (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) ∧
          c₁ * ((Int.dyadicCount A x : ℝ) /
              Real.exp (C₁ * (Real.log x) ^ α)) ≤
            (Int.primeClusterCount A P k u v x (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) :=
  Int.maynard_dense_clusters_of_coprime hα hθ0 hθ1 hCH

/-! ### 2. Proof of Theorem 1.5 -/

private lemma log_le_rpow_div_density {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    Real.log u ≤ u ^ δ / δ := by
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma exists_log_rpow_le_rpow_density {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → (Real.log x) ^ β ≤ x ^ α := by
  let δ : ℝ := α / (2 * β)
  have hδ : 0 < δ := by positivity
  let X : ℝ := max 2 ((1 / δ) ^ (1 / δ))
  refine ⟨X, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hX_le : (1 / δ) ^ (1 / δ) ≤ x := (le_max_right _ _).trans hx
  have hxδ : 1 / δ ≤ x ^ δ := by
    have h0 : 0 ≤ 1 / δ := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hX_le hδ.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hlog : Real.log x ≤ x ^ (2 * δ) := by
    have h1 := log_le_rpow_div_density hδ hx_pos
    calc Real.log x ≤ x ^ δ / δ := h1
      _ = (1 / δ) * x ^ δ := by ring
      _ ≤ x ^ δ * x ^ δ := mul_le_mul_of_nonneg_right hxδ (Real.rpow_nonneg hx_pos.le δ)
      _ = x ^ (2 * δ) := by rw [← Real.rpow_add hx_pos]; ring_nf
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpow := Real.rpow_le_rpow hlog_nn hlog hβ.le
  refine hpow.trans_eq ?_
  rw [← Real.rpow_mul hx_pos.le]
  congr 1
  dsimp [δ]
  field_simp [hβ.ne']

/-- **Theorem 1.5 (smooth-modulus extension, Remark 1.3, lines 297–298)**: for $0 < \alpha < 1/4$
and $\beta > 0$, there exist constants $C_0, c_0 > 0$ and $x_0 \ge e^{e^2}$ such that for all
$x \ge x_0$, $C_0 \le k \le (\log x)^\alpha$, and every pairwise distinct family of $k$ coprime
linear forms $u_i n + v_i$ with $1 \le u_i \le (\log x)^\beta$, $P(u_i) < 0.9 \log\log x$, and
$0 \le v_i \le x^\alpha$, at least $c_0 x \exp(-C_0 (\log x)^\alpha)$ integers $n \in [x, 2x)$
yield at least $C_0^{-1} \log k$ primes among $u_1 n + v_1, \dots, u_k n + v_k$. -/
theorem theorem_M_smooth {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4) (hβ0 : 0 < β) :
    ∃ C₀ c₀ x₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ {x : ℝ} {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ},
        x₀ ≤ x → C₀ ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log x) ^ α →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ (Real.log x) ^ β ∧
          (Nat.maxPrimeFac (u i) : ℝ) < 0.9 * Real.log (Real.log x) ∧
          0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α ∧ IsCoprime (u i : ℤ) (v i)) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        c₀ * x * Real.exp (-C₀ * (Real.log x) ^ α) ≤
          (Int.primeClusterCount Set.univ {p : ℕ | p.Prime} k u v x
            (C₀⁻¹ * Real.log (k : ℝ)) : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hmaynard⟩ :=
    maynard_coprime hα0 (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨c_LP, C_B, x_pro, hc_LP, hC_B, hx_pro, hpro⟩ := proposition_pro hα0 hα4 hβ0
  obtain ⟨x_lb, hx_lb, hlb⟩ := linearFormPrimeCount_lower_bound hα0 hα4 hβ0
  obtain ⟨X_u, _, hX_u⟩ := exists_log_rpow_le_rpow_density hα0 hβ0
  let C₀ : ℝ := max (Real.exp 4 + 1) (2 * C₁)
  let c₀ : ℝ := c₁ / 2
  have hC₀_pos : 0 < C₀ := by positivity
  have hc₀_pos : 0 < c₀ := by positivity
  let U_B : ℝ := max ((c_LP / α) ^ 2) (Real.exp (8 * C_B))
  let x₀ : ℝ := max (max (max x_pro x_lb) (max X_u 14)) (Real.exp U_B)
  have hx₀_e2 : Real.exp (Real.exp 2) ≤ x₀ :=
    hx_pro.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨C₀, c₀, x₀, hC₀_pos, hc₀_pos, hx₀_e2,
    fun {x} {k} {u} {v} hx hk_ge hk_le huv hinj ↦ ?_⟩
  have hx_pro_le : x_pro ≤ x :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_lb_le : x_lb ≤ x :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_Xu_le : X_u ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx14 : 14 ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_UB : Real.exp U_B ≤ x := (le_max_right _ _).trans hx
  have hlogx_ge_UB : U_B ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos U_B) hx_UB
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_ge_sq : (c_LP / α) ^ 2 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge_UB
  have hloglogx_ge : 8 * C_B ≤ Real.log (Real.log x) := by
    have h := Real.log_le_log (Real.exp_pos (8 * C_B)) ((le_max_right _ _).trans hlogx_ge_UB)
    rwa [Real.log_exp] at h
  obtain ⟨B, hB1, hB_le, hB_tot, hB_wd⟩ := hpro x hx_pro_le
  have hB_rpow : (B : ℝ) ≤ x ^ α := by
    have hsq : c_LP / α ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c_LP / α)]
      exact Real.sqrt_le_sqrt hlogx_ge_sq
    have hmul : c_LP * Real.sqrt (Real.log x) ≤ α * Real.log x := by
      have h1 : (c_LP / α) * Real.sqrt (Real.log x) ≤ (Real.sqrt (Real.log x)) ^ 2 := by
        nlinarith only [hsq, Real.sqrt_nonneg (Real.log x)]
      rw [Real.sq_sqrt hlogx_pos.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hα0.le
      calc c_LP * Real.sqrt (Real.log x) = α * ((c_LP / α) * Real.sqrt (Real.log x)) := by
            field_simp [hα0.ne']
        _ ≤ α * Real.log x := h2
    calc (B : ℝ) ≤ Real.exp (c_LP * Real.sqrt (Real.log x)) := hB_le
      _ ≤ Real.exp (α * Real.log x) := Real.exp_le_exp.mpr hmul
      _ = x ^ α := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  have hk_ge_C₁ : C₁ ≤ (k : ℝ) :=
    (by linarith only [hC₁] : C₁ ≤ 2 * C₁).trans ((le_max_right _ _).trans hk_ge)
  have hk_ge_e4 : Real.exp 4 + 1 ≤ (k : ℝ) := (le_max_left _ _).trans hk_ge
  have hlogk_gt4 : 4 < Real.log (k : ℝ) := by
    have hk_gt : Real.exp 4 < (k : ℝ) := by linarith only [hk_ge_e4]
    have := Real.log_lt_log (Real.exp_pos 4) hk_gt
    rwa [Real.log_exp] at this
  have hδ_gt : 2 * (Real.log (k : ℝ))⁻¹ < (1 / 2 : ℝ) := by
    have hinv : (Real.log (k : ℝ))⁻¹ < 1 / 4 := by
      rw [← one_div, div_lt_iff₀ (by linarith only [hlogk_gt4])]
      linarith only [hlogk_gt4]
    linarith only [hinv]
  have huv_may : ∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ x ^ α ∧ 0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α :=
    fun i ↦ by
      rcases huv i with ⟨hu1, hu_le, _, hv0, hv_le, _⟩
      exact ⟨hu1, hu_le.trans (hX_u x hx_Xu_le), hv0, hv_le⟩
  have huv_cop : ∀ i : Fin k, IsCoprime (u i : ℤ) (v i) :=
    fun i ↦ (huv i).2.2.2.2.2
  have hwd := hB_wd hk_le huv
  have hB_tot_lb : (7 / 8 : ℝ) ≤ (B.totient : ℝ) / (B : ℝ) := by
    have habs := (abs_le.mp hB_tot).1
    have hloglogx_pos : 0 < Real.log (Real.log x) := by linarith only [hloglogx_ge, hC_B]
    have hdiv_le : C_B / Real.log (Real.log x) ≤ 1 / 8 := by
      rw [div_le_iff₀ hloglogx_pos]; linarith only [hloglogx_ge]
    linarith only [habs, hdiv_le]
  have hdens : ∀ i : Fin k,
      (1 / 2 : ℝ) * ((Int.dyadicCount Set.univ x : ℝ) / Real.log x) ≤
        ((B.totient : ℝ) / (B : ℝ)) * (((u i).totient : ℝ) / (u i : ℝ)) *
          (Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) Set.univ x : ℝ) :=
    fun i ↦ by
      obtain ⟨hu1, hu_le, _, hv0, hv_le, hcop⟩ := huv i
      have hpi_lb := hlb hx_lb_le hu1 hu_le hv0 hv_le hcop
      have hu_pos : (0 : ℝ) < (u i : ℝ) := by exact_mod_cast hu1
      have htot_pos : (0 : ℝ) < ((u i).totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hu1)
      have hprod_ge : (2 / 3 : ℝ) * (x / Real.log x) ≤
          (((u i).totient : ℝ) / (u i : ℝ)) *
            (Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) Set.univ x : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hpi_lb
          (by positivity : 0 ≤ ((u i).totient : ℝ) / (u i : ℝ))
        refine le_trans (le_of_eq ?_) hmul
        field_simp [hu_pos.ne', htot_pos.ne']
      have hdyad_le := Int.dyadicCount_univ_le_add_one (by linarith only [hx14] : 0 ≤ x)
      calc (1 / 2 : ℝ) * ((Int.dyadicCount Set.univ x : ℝ) / Real.log x)
          ≤ (1 / 2 : ℝ) * ((x + 1) / Real.log x) := by gcongr
        _ ≤ (7 / 12 : ℝ) * (x / Real.log x) := by
            rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hlogx_pos]
            linarith only [hx14]
        _ = (7 / 8 : ℝ) * ((2 / 3 : ℝ) * (x / Real.log x)) := by ring
        _ ≤ ((B.totient : ℝ) / (B : ℝ)) *
              ((((u i).totient : ℝ) / (u i : ℝ)) *
                (Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) Set.univ x : ℝ)) :=
            mul_le_mul hB_tot_lb hprod_ge (by positivity) (by positivity)
        _ = _ := by ring
  have hres := (hmaynard (by linarith only [hx14]) hB1 hB_rpow hk_ge_C₁ hk_le
    (fun _ hp ↦ hp) huv_may huv_cop hinj hwd hδ_gt hdens).2
  have hthresh : C₀⁻¹ * Real.log (k : ℝ) ≤ C₁⁻¹ * (1 / 2 : ℝ) * Real.log (k : ℝ) := by
    have hC₀_ge : 2 * C₁ ≤ C₀ := le_max_right _ _
    have hinv : C₀⁻¹ ≤ (2 * C₁)⁻¹ := inv_anti₀ (by positivity) hC₀_ge
    have hmul := mul_le_mul_of_nonneg_right hinv
      (by linarith only [hlogk_gt4] : 0 ≤ Real.log (k : ℝ))
    refine hmul.trans_eq ?_
    ring
  have hanti : (Int.primeClusterCount Set.univ {p : ℕ | p.Prime} k u v x
      (C₁⁻¹ * (1 / 2 : ℝ) * Real.log (k : ℝ)) : ℝ) ≤
      (Int.primeClusterCount Set.univ {p : ℕ | p.Prime} k u v x
        (C₀⁻¹ * Real.log (k : ℝ)) : ℝ) := by
    exact_mod_cast Int.primeClusterCount_anti_threshold hthresh
  have hdyad_lb : x / 2 ≤ (Int.dyadicCount Set.univ x : ℝ) :=
    Int.div_two_le_dyadicCount_univ (by linarith only [hx14])
  have hexp_lb : Real.exp (-C₀ * (Real.log x) ^ α) ≤
      (Real.exp (C₁ * (Real.log x) ^ α))⁻¹ := by
    rw [show -C₀ * (Real.log x) ^ α = -(C₀ * (Real.log x) ^ α) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right
        (by linarith only [le_max_right (Real.exp 4 + 1) (2 * C₁), hC₁] : C₁ ≤ C₀)
        (Real.rpow_nonneg hlogx_pos.le α)))
  calc c₀ * x * Real.exp (-C₀ * (Real.log x) ^ α)
      = c₁ * ((x / 2) * Real.exp (-C₀ * (Real.log x) ^ α)) := by dsimp [c₀]; ring
    _ ≤ c₁ * ((Int.dyadicCount Set.univ x : ℝ) / Real.exp (C₁ * (Real.log x) ^ α)) := by
        rw [div_eq_mul_inv]
        have hmul := mul_le_mul hdyad_lb hexp_lb (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_left hmul hc₁.le
    _ ≤ _ := hres.trans hanti

/-- **Theorem 1.5** (`main.tex` lines 284–296): for $0 < \alpha < 1/4$, there exist
constants $C_0, c_0 > 0$ depending only on $\alpha$ and $x_0 \ge e^{e^2}$ such that for all
$x \ge x_0$, $C_0 \le k \le (\log x)^\alpha$, and every pairwise distinct family of $k$ coprime
linear forms $u_i n + v_i$ with $1 \le u_i < 0.9 \log\log x$ and $0 \le v_i \le x^\alpha$, at
least $c_0 x \exp(-C_0 (\log x)^\alpha)$ integers $n \in [x, 2x)$ make at least
$C_0^{-1} \log k$ of the values $u_i n + v_i$ prime. -/
theorem theorem_M {α : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4) :
    ∃ C₀ c₀ x₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ {x : ℝ} {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ},
        x₀ ≤ x → C₀ ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log x) ^ α →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) < 0.9 * Real.log (Real.log x) ∧
          0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α ∧ IsCoprime (u i : ℤ) (v i)) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        c₀ * x * Real.exp (-C₀ * (Real.log x) ^ α) ≤
          (Int.primeClusterCount Set.univ {p : ℕ | p.Prime} k u v x
            (C₀⁻¹ * Real.log (k : ℝ)) : ℝ) := by
  obtain ⟨C₀, c₀, x₀, hC₀, hc₀, hx₀, hm⟩ := theorem_M_smooth hα0 hα4 zero_lt_one
  refine ⟨C₀, c₀, x₀, hC₀, hc₀, hx₀, fun {x} {k} {u} {v} hx hk_ge hk_le huv hinj ↦ ?_⟩
  have hx_e2 : Real.exp (Real.exp 2) ≤ x := hx₀.trans hx
  have hlogx_pos : 0 < Real.log x := by
    have h1 : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos (Real.exp 2)) hx_e2
      rwa [Real.log_exp] at this
    linarith only [h1, Real.exp_pos 2]
  have hloglogx_le : Real.log (Real.log x) ≤ Real.log x :=
    (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
  refine hm hx hk_ge hk_le (fun i ↦ ?_) hinj
  obtain ⟨hu1, hu_lt, hv0, hv_le, hcop⟩ := huv i
  have hu_log : (u i : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hloglog_nn : 0 ≤ Real.log (Real.log x) := by
      have : (0 : ℝ) < (u i : ℝ) := by exact_mod_cast hu1
      linarith only [this, hu_lt]
    linarith only [hu_lt, hloglog_nn, hloglogx_le]
  have hmpf : (Nat.maxPrimeFac (u i) : ℝ) < 0.9 * Real.log (Real.log x) :=
    (Nat.cast_le.mpr Nat.maxPrimeFac_le).trans_lt hu_lt
  exact ⟨hu1, hu_log, hmpf, hv0, hv_le, hcop⟩

end Papers.arxiv_2204_12287.LinearClusters
