module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubham, "The 2-adic valuation of the general degree 2 polynomial in 2 variables",
arXiv:2203.02197 (2022-03-04), https://arxiv.org/abs/2203.02197,
DOI: 10.7546/nntdm.2023.29.4.737-751. Original paper copyright (c) 2022 Shubham, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumberTheory.Padics.BivariateValuationTree
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The $2$-adic Valuation Tree of Diagonal Quadratic Forms $ax^2 + by^2$

This module formalizes Section 4 of Shubham, *"The 2-adic valuation of the general degree 2
polynomial in 2 variables"* (`arXiv:2203.02197v1`), studying the $2$-adic valuation tree of
diagonal binary quadratic forms $f(x, y) = a x^2 + b y^2$ with $a = 2^n \alpha$, $b = 2^m \beta$,
$\alpha, \beta$ odd, and $\gamma = \min(m, n)$.

For a level-$k$ vertex $(b_0, c_0) \in \mathrm{bivariateTreeVertices}(f, 2, k)$ ($k \ge 1$) with
$2^{k-1} \mid b_0$ and $2^{k-1} \mid c_0$, writing $b_0 = 2^{k-1} i'$ and $c_0 = 2^{k-1} j'$
with $i', j' \in \{0, 1\}$, we establish:
1. The complete general classification (`diagQuad_general_classification`) covering all four digit
   pairs $(i', j') \in \{0, 1\}^2$ and all arithmetic regimes of $(m, n, \alpha, \beta)$, including
   descendant existence, tree labels, and exact $2$-adic valuations.
2. The sharp repaired Theorem 4.1 (`theorem4_1_diagQuad_repaired`) under the explicit hypotheses
   $m = n$ and $4 \nmid (\alpha + \beta)$ (i.e. $v_2(\alpha + \beta) = 1$), together with
   $2 \le k + \gamma$ for part (3) (noting that $(k, \gamma) = (1, 0)$ already terminates at level
   $1$ with `.terminal 0`).
3. Concrete intended-domain non-vacuity and sharpness witnesses
   (`diagQuad_intended_domain_witnesses`) on $2x^2 + 2y^2$, $2x^2 + 10y^2$, $x^2 + 2y^2$,
   $x^2 + 3y^2$, $x^2 + 4y^2$, and $x^2 + 7y^2$.

## Main declarations

- `Papers.arxiv_2203_02197.bivariatePolyDiagQuad`,
  `Papers.arxiv_2203_02197.bivariatePolyDiagQuad_def`,
  `Papers.arxiv_2203_02197.bivariatePolyDiagQuad_eval`: the diagonal quadratic polynomial
  $a X_0^2 + b X_1^2 \in \mathbb{Z}[X_0, X_1]$ and its evaluation API.
- `Papers.arxiv_2203_02197.diagQuad_general_classification`: complete classification of level-$k$
  vertices
  divisible by $2^{k-1}$ across all $(i', j') \in \{0, 1\}^2$ and $(m, n, \alpha, \beta)$ regimes,
  with exact valuations, descendant existence, and tree labels.
- `Papers.arxiv_2203_02197.theorem4_1_diagQuad_repaired`: sharp repaired version of Theorem 4.1 of
  `arXiv:2203.02197v1` under $m = n$ and $\neg (4 \mid \alpha + \beta)$ (plus $2 \le k + \gamma$ in
  part (3)), with descendant existence.
- `Papers.arxiv_2203_02197.diagQuad_intended_domain_witnesses`: concrete witnesses on $2x^2 +
  2y^2$,
  $2x^2 + 10y^2$, $x^2 + 2y^2$, $x^2 + 3y^2$, $x^2 + 4y^2$, and $x^2 + 7y^2$ confirming joint
  inhabitation of all hypothesis bundles.

## Source correspondence

- `main.tex` (`arXiv:2203.02197v1`, Section 4, Theorem 4.1):
  - `Papers.arxiv_2203_02197.bivariatePolyDiagQuad`,
    `Papers.arxiv_2203_02197.bivariatePolyDiagQuad_def`,
    `Papers.arxiv_2203_02197.bivariatePolyDiagQuad_eval`: polynomial $ax^2 + by^2$.
  - `Papers.arxiv_2203_02197.diagQuad_general_classification`: full classification across all $(m,
    n, \alpha, \beta)$
    and $(i', j') \in \{0, 1\}^2$.
  - `Papers.arxiv_2203_02197.theorem4_1_diagQuad_repaired`: repaired Theorem 4.1(1)–(3).
  - `Papers.arxiv_2203_02197.diagQuad_intended_domain_witnesses`: concrete non-vacuity and
    sharpness examples.

## Formalization Notes

In `arXiv:2203.02197v1`, Theorem 4.1 omits side conditions needed for parts (2) and (3):
1. Part (2) requires $m = n$ and $\neg (4 \mid \alpha + \beta)$ ($v_2(\alpha + \beta) = 1$): when
   $m \ne n$, the valuation is $2k + \gamma - 2$ and congruent vertices terminate at level
   $2k + \gamma - 1$; when $m = n$ and $4 \mid \alpha + \beta$ with $\neg (8 \mid \alpha + \beta)$,
   the valuation is $2k + \gamma$ and level $2k + \gamma$ is nonterminal; when $m = n$ and
   $8 \mid \alpha + \beta$, level $2k + \gamma$ remains nonterminal.
2. Part (3) requires $n \le m$ for $(1, 0)$ (resp. $m \le n$ for $(0, 1)$) as well as
   $2 \le k + \gamma$ for a proper descending level: when $n = m + 1$ (resp. $m = n + 1$), the
   valuation is $2k + \gamma - 1$; when $m + 2 \le n$ (resp. $n + 2 \le m$), level $2k + \gamma$
   (and $2k + \gamma - 1$ for $2 \le k + \gamma$) admits nonterminal descendants; when $k = 1$
   and $\gamma = 0$, the vertex $(b_0, c_0)$ at level $1$ already carries `.terminal 0`.
-/

public section

namespace Papers.arxiv_2203_02197

open Padic

/-- The diagonal quadratic polynomial `C a * X 0 ^ 2 + C b * X 1 ^ 2` in
`MvPolynomial (Fin 2) ℤ`. -/
noncomputable def bivariatePolyDiagQuad (a b : ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 1 ^ 2

/-- Definitional unfolding lemma for `bivariatePolyDiagQuad`. -/
theorem bivariatePolyDiagQuad_def (a b : ℤ) :
    bivariatePolyDiagQuad a b =
      MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 1 ^ 2 := by
  rfl

@[simp, grind =] theorem bivariatePolyDiagQuad_eval (a b x y : ℤ) :
    (bivariatePolyDiagQuad a b).eval ![x, y] = a * x ^ 2 + b * y ^ 2 := by
  simp [bivariatePolyDiagQuad_def]

private lemma odd_sq_modEq_eight {x : ℤ} (hx : Odd x) : x ^ 2 ≡ 1 [ZMOD 8] := by
  rcases hx with ⟨t, rfl⟩
  rw [Int.modEq_iff_dvd]
  have h1 : (2 : ℤ) ∣ t * (t + 1) := by
    rcases Int.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s * (s + s + 1), by ring⟩
    · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
  rcases h1 with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  linear_combination -4 * hq

private lemma not_two_dvd_of_odd {T : ℤ} (hT : Odd T) : ¬ ((2 : ℤ) ∣ T) := by
  rintro ⟨q, rfl⟩
  rcases hT with ⟨s, hs⟩
  omega

private lemma padicValInt_two_pow_mul_of_not_dvd {e : ℕ} {T : ℤ} (hT : ¬ ((2 : ℤ) ∣ T)) :
    (2 : ℤ) ^ e * T ≠ 0 ∧ padicValInt 2 ((2 : ℤ) ^ e * T) = e := by
  have hT_ne : T ≠ 0 := fun h0 ↦ hT (h0 ▸ dvd_zero _)
  have hpow_ne : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero e (by decide)
  have hne : (2 : ℤ) ^ e * T ≠ 0 := mul_ne_zero hpow_ne hT_ne
  have hdvd : (2 : ℤ) ^ e ∣ (2 : ℤ) ^ e * T := ⟨T, rfl⟩
  have hndvd : ¬ ((2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ e * T) := by
    intro h
    rw [pow_succ] at h
    exact hT ((mul_dvd_mul_iff_left hpow_ne).mp h)
  have hle : e ≤ padicValInt 2 ((2 : ℤ) ^ e * T) :=
    ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) e _).mp hdvd).resolve_left hne
  have hlt : padicValInt 2 ((2 : ℤ) ^ e * T) < e + 1 := lt_of_not_ge fun hge ↦
    hndvd ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) (e + 1) _).mpr (Or.inr hge))
  exact ⟨hne, by omega⟩

private lemma digit_decomp_of_mem_bivariateTreeVertices {f : MvPolynomial (Fin 2) ℤ} {k b₀ c₀ : ℕ}
    (hk : 1 ≤ k) (hmem : (b₀, c₀) ∈ bivariateTreeVertices f 2 k)
    (hb₀ : 2 ^ (k - 1) ∣ b₀) (hc₀ : 2 ^ (k - 1) ∣ c₀) :
    b₀ = 2 ^ (k - 1) * (b₀ / 2 ^ (k - 1)) ∧ c₀ = 2 ^ (k - 1) * (c₀ / 2 ^ (k - 1)) ∧
      b₀ / 2 ^ (k - 1) < 2 ∧ c₀ / 2 ^ (k - 1) < 2 := by
  rcases lt_of_mem_bivariateTreeVertices hmem with ⟨hb_lt, hc_lt⟩
  have hb_eq : b₀ = 2 ^ (k - 1) * (b₀ / 2 ^ (k - 1)) := (Nat.mul_div_cancel' hb₀).symm
  have hc_eq : c₀ = 2 ^ (k - 1) * (c₀ / 2 ^ (k - 1)) := (Nat.mul_div_cancel' hc₀).symm
  have hpow_eq : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hi_lt : b₀ / 2 ^ (k - 1) < 2 := by
    by_contra hge
    push Not at hge
    have hbad : 2 ^ k ≤ b₀ := calc
      2 ^ k = 2 ^ (k - 1) * 2 := hpow_eq
      _ ≤ 2 ^ (k - 1) * (b₀ / 2 ^ (k - 1)) := Nat.mul_le_mul_left _ hge
      _ = b₀ := hb_eq.symm
    exact absurd hbad (not_le_of_gt hb_lt)
  have hj_lt : c₀ / 2 ^ (k - 1) < 2 := by
    by_contra hge
    push Not at hge
    have hbad : 2 ^ k ≤ c₀ := calc
      2 ^ k = 2 ^ (k - 1) * 2 := hpow_eq
      _ ≤ 2 ^ (k - 1) * (c₀ / 2 ^ (k - 1)) := Nat.mul_le_mul_left _ hge
      _ = c₀ := hc_eq.symm
    exact absurd hbad (not_le_of_gt hc_lt)
  exact ⟨hb_eq, hc_eq, hi_lt, hj_lt⟩

private lemma diagQuad_eval_congr_factor {n m k b₀ c₀ : ℕ} {α β x y : ℤ}
    (hk : 1 ≤ k) (hb_eq : b₀ = 2 ^ (k - 1) * (b₀ / 2 ^ (k - 1)))
    (hc_eq : c₀ = 2 ^ (k - 1) * (c₀ / 2 ^ (k - 1)))
    (hx : x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k]) (hy : y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k]) :
    ∃ u v : ℤ,
      (bivariatePolyDiagQuad ((2 : ℤ) ^ n * α) ((2 : ℤ) ^ m * β)).eval ![x, y] =
        (2 : ℤ) ^ (2 * k - 2) *
          ((2 : ℤ) ^ n * α * (((b₀ / 2 ^ (k - 1) : ℕ) : ℤ) + 2 * u) ^ 2 +
           (2 : ℤ) ^ m * β * (((c₀ / 2 ^ (k - 1) : ℕ) : ℤ) + 2 * v) ^ 2) := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hx.symm
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hy.symm
  have hx_eq : x = (b₀ : ℤ) + (2 : ℤ) ^ k * u := by linarith
  have hy_eq : y = (c₀ : ℤ) + (2 : ℤ) ^ k * v := by linarith
  have hk_pow : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hb_cast : (b₀ : ℤ) = (2 : ℤ) ^ (k - 1) * ((b₀ / 2 ^ (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast hb_eq
  have hc_cast : (c₀ : ℤ) = (2 : ℤ) ^ (k - 1) * ((c₀ / 2 ^ (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast hc_eq
  have hx_fac : x = (2 : ℤ) ^ (k - 1) * (((b₀ / 2 ^ (k - 1) : ℕ) : ℤ) + 2 * u) := by
    rw [hx_eq, hb_cast, hk_pow]; ring
  have hy_fac : y = (2 : ℤ) ^ (k - 1) * (((c₀ / 2 ^ (k - 1) : ℕ) : ℤ) + 2 * v) := by
    rw [hy_eq, hc_cast, hk_pow]; ring
  have h2k : ((2 : ℤ) ^ (k - 1)) ^ 2 = (2 : ℤ) ^ (2 * k - 2) := by
    rw [← pow_mul, show (k - 1) * 2 = 2 * k - 2 by omega]
  refine ⟨u, v, ?_⟩
  rw [bivariatePolyDiagQuad_eval, hx_fac, hy_fac, mul_pow, mul_pow, h2k]
  ring

private lemma bivariateTree_exact_val_descendants {f : MvPolynomial (Fin 2) ℤ} {k b₀ c₀ M : ℕ}
    (hk : 1 ≤ k) (hmem : (b₀, c₀) ∈ bivariateTreeVertices f 2 k) (hkM : k ≤ M + 1)
    (hval : ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
      f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = M) :
    (∀ l ∈ Set.Icc (k + 1) M,
      (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l ∧ u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
      ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l → u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
        bivariateLabel f 2 l u v = .nonterminal) ∧
    (∃ u v : ℕ,
      (u, v) ∈ bivariateTreeVertices f 2 (M + 1) ∧ u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
    ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (M + 1) →
      u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
      bivariateLabel f 2 (M + 1) u v = .terminal M := by
  rcases lt_of_mem_bivariateTreeVertices hmem with ⟨hb_lt, hc_lt⟩
  have hpowM_b₀ : (2 : ℤ) ^ M ∣ f.eval ![(b₀ : ℤ), (c₀ : ℤ)] := by
    rcases hval b₀ c₀ (Int.ModEq.refl _) (Int.ModEq.refl _) with ⟨_, hv⟩
    exact ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) M _).mpr (Or.inr hv.ge))
  have hmem_le : ∀ l : ℕ, k ≤ l → l ≤ M + 1 → (b₀, c₀) ∈ bivariateTreeVertices f 2 l := by
    intro l hkl hlM
    by_cases hlk : l = k
    · simpa [hlk] using hmem
    · refine (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by omega : 1 ≤ l)).mpr ?_
      refine ⟨lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) hkl),
        lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by decide) hkl), fun r _ hrl ↦ ?_⟩
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r ≤ M)) hpowM_b₀
  refine ⟨fun l hl ↦ ⟨⟨b₀, c₀, hmem_le l (by cases hl; omega) (by cases hl; omega),
      Nat.ModEq.refl _, Nat.ModEq.refl _⟩, fun u v _ hu hv ↦ ?_⟩,
    ⟨b₀, c₀, hmem_le (M + 1) hkM (le_refl _), Nat.ModEq.refl _, Nat.ModEq.refl _⟩,
    fun u v _ hu hv ↦ ?_⟩
  · rw [bivariateLabel_eq_nonterminal_iff]
    rcases hval (u : ℤ) (v : ℤ) (Int.natCast_modEq_iff.mpr hu) (Int.natCast_modEq_iff.mpr hv) with
      ⟨_, hv_eq⟩
    have hdvdM : (2 : ℤ) ^ M ∣ f.eval ![(u : ℤ), (v : ℤ)] :=
      (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) M _).mpr (Or.inr hv_eq.ge)
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hl.2) hdvdM
  · rw [bivariateLabel_eq_terminal_iff]
    rcases hval (u : ℤ) (v : ℤ) (Int.natCast_modEq_iff.mpr hu) (Int.natCast_modEq_iff.mpr hv) with
      ⟨_, hv_eq⟩
    refine ⟨fun hdvd ↦ ?_, by omega⟩
    have hle : M + 1 ≤ padicValInt 2 (f.eval ![(u : ℤ), (v : ℤ)]) := by
      have hres := (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) (M + 1) _).mp hdvd
      rcases hres with h0 | hge
      · exact absurd h0 (hval (u : ℤ) (v : ℤ) (Int.natCast_modEq_iff.mpr hu)
          (Int.natCast_modEq_iff.mpr hv)).1
      · exact hge
    omega

private lemma bivariateTree_dvd_descendants {f : MvPolynomial (Fin 2) ℤ} {k b₀ c₀ M : ℕ}
    (hk : 1 ≤ k) (hmem : (b₀, c₀) ∈ bivariateTreeVertices f 2 k) (_hkM : k ≤ M)
    (hdvd_all : ∀ u v : ℕ, u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
      (2 : ℤ) ^ M ∣ f.eval ![(u : ℤ), (v : ℤ)])
    (l : ℕ) (hkl : k ≤ l) (hlM : l ≤ M) :
    (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l ∧ u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
    ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l → u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
      bivariateLabel f 2 l u v = .nonterminal := by
  rcases lt_of_mem_bivariateTreeVertices hmem with ⟨hb_lt, hc_lt⟩
  have hpowM_b₀ : (2 : ℤ) ^ M ∣ f.eval ![(b₀ : ℤ), (c₀ : ℤ)] :=
    hdvd_all b₀ c₀ (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have hmem_l : (b₀, c₀) ∈ bivariateTreeVertices f 2 l := by
    by_cases hlk : l = k
    · simpa [hlk] using hmem
    · refine (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by omega : 1 ≤ l)).mpr ?_
      refine ⟨lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) hkl),
        lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by decide) hkl), fun r _ hrl ↦ ?_⟩
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r ≤ M)) hpowM_b₀
  refine ⟨⟨b₀, c₀, hmem_l, Nat.ModEq.refl _, Nat.ModEq.refl _⟩, fun u v _ hu hv ↦ ?_⟩
  rw [bivariateLabel_eq_nonterminal_iff]
  exact dvd_trans (pow_dvd_pow (2 : ℤ) hlM) (hdvd_all u v hu hv)

private lemma diagQuad_case11_exact_val {n m k b₀ c₀ : ℕ} {α β : ℤ}
    (hα : Odd α) (hβ : Odd β) (hk : 1 ≤ k)
    (hb_eq : b₀ = 2 ^ (k - 1) * (b₀ / 2 ^ (k - 1)))
    (hc_eq : c₀ = 2 ^ (k - 1) * (c₀ / 2 ^ (k - 1)))
    (hi' : b₀ / 2 ^ (k - 1) = 1) (hj' : c₀ / 2 ^ (k - 1) = 1) :
    let f := bivariatePolyDiagQuad ((2 : ℤ) ^ n * α) ((2 : ℤ) ^ m * β)
    let γ := min m n
    ((m = n ∧ ¬ ((4 : ℤ) ∣ α + β)) →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + γ - 1) ∧
    (m ≠ n →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + γ - 2) ∧
    ((m = n ∧ (4 : ℤ) ∣ α + β ∧ ¬ ((8 : ℤ) ∣ α + β)) →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + γ) ∧
    ((m = n ∧ (8 : ℤ) ∣ α + β) →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        (2 : ℤ) ^ (2 * k + γ + 1) ∣ f.eval ![x, y]) := by
  intro f γ
  have hfactor : ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
      ∃ X' Y' : ℤ, Odd X' ∧ Odd Y' ∧
        f.eval ![x, y] = (2 : ℤ) ^ (2 * k + γ - 2) *
          ((2 : ℤ) ^ (n - γ) * α * X' ^ 2 + (2 : ℤ) ^ (m - γ) * β * Y' ^ 2) := by
    intro x y hx hy
    rcases diagQuad_eval_congr_factor (n := n) (m := m) hk hb_eq hc_eq hx hy with ⟨u, v, hev⟩
    rw [hi', hj'] at hev
    refine ⟨1 + 2 * u, 1 + 2 * v, ⟨u, by ring⟩, ⟨v, by ring⟩, ?_⟩
    have hn_eq : n = γ + (n - γ) := by omega
    have hm_eq : m = γ + (m - γ) := by omega
    have hexp : (2 : ℤ) ^ (2 * k - 2) * (2 : ℤ) ^ γ = (2 : ℤ) ^ (2 * k + γ - 2) := by
      rw [← pow_add, show (2 * k - 2) + γ = 2 * k + γ - 2 by omega]
    calc
      f.eval ![x, y] = (2 : ℤ) ^ (2 * k - 2) *
          ((2 : ℤ) ^ n * α * (((1 : ℕ) : ℤ) + 2 * u) ^ 2 +
           (2 : ℤ) ^ m * β * (((1 : ℕ) : ℤ) + 2 * v) ^ 2) := hev
      _ = (2 : ℤ) ^ (2 * k - 2) * (2 : ℤ) ^ γ *
          ((2 : ℤ) ^ (n - γ) * α * (1 + 2 * u) ^ 2 +
           (2 : ℤ) ^ (m - γ) * β * (1 + 2 * v) ^ 2) := by
        conv_lhs => rw [hn_eq, hm_eq, pow_add, pow_add]
        simp only [Nat.cast_one]; ring
      _ = (2 : ℤ) ^ (2 * k + γ - 2) *
          ((2 : ℤ) ^ (n - γ) * α * (1 + 2 * u) ^ 2 +
           (2 : ℤ) ^ (m - γ) * β * (1 + 2 * v) ^ 2) := by rw [hexp]
  have hS_mod8 : ∀ {X' Y' : ℤ}, Odd X' → Odd Y' →
      α * X' ^ 2 + β * Y' ^ 2 ≡ α + β [ZMOD 8] := fun hX hY ↦ by
    simpa using (Int.ModEq.add (Int.ModEq.mul_left α (odd_sq_modEq_eight hX))
      (Int.ModEq.mul_left β (odd_sq_modEq_eight hY)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, h4⟩ x y hx hy
    rcases hfactor x y hx hy with ⟨X', Y', hX, hY, hev⟩
    have hS_mod : α * X' ^ 2 + β * Y' ^ 2 ≡ α + β [ZMOD 8] := hS_mod8 hX hY
    have h2_sum : (2 : ℤ) ∣ α + β := even_iff_two_dvd.mp (hα.add_odd hβ)
    have h2_S : (2 : ℤ) ∣ α * X' ^ 2 + β * Y' ^ 2 :=
      (Int.ModEq.dvd_iff (hS_mod.of_dvd (by decide : (2 : ℤ) ∣ 8))).mpr h2_sum
    have h4_S : ¬ ((4 : ℤ) ∣ α * X' ^ 2 + β * Y' ^ 2) := fun h ↦
      h4 ((Int.ModEq.dvd_iff (hS_mod.of_dvd (by decide : (4 : ℤ) ∣ 8))).mp h)
    rcases h2_S with ⟨T, hT⟩
    have hT_ndvd : ¬ ((2 : ℤ) ∣ T) := fun ⟨q, hq⟩ ↦ h4_S ⟨q, by linarith⟩
    have hγm : γ = m := min_self m
    have hev' : f.eval ![x, y] = (2 : ℤ) ^ (2 * k + γ - 1) * T := by
      have hexp : (2 : ℤ) ^ (2 * k + m - 2) * 2 = (2 : ℤ) ^ (2 * k + m - 1) := by
        rw [← pow_succ, show (2 * k + m - 2) + 1 = 2 * k + m - 1 by omega]
      rw [hev]
      simp only [γ, min_self, Nat.sub_self, pow_zero, one_mul]
      rw [hT, ← mul_assoc, hexp]
    rw [hev']
    exact padicValInt_two_pow_mul_of_not_dvd hT_ndvd
  · intro hmn x y hx hy
    rcases hfactor x y hx hy with ⟨X', Y', hX, hY, hev⟩
    have hS_odd : Odd ((2 : ℤ) ^ (n - γ) * α * X' ^ 2 + (2 : ℤ) ^ (m - γ) * β * Y' ^ 2) := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hm_eq : γ = m := min_eq_left hlt.le
        have h1 : Even ((2 : ℤ) ^ (n - γ) * α * X' ^ 2) := by
          rw [show n - γ = (n - γ - 1) + 1 by omega, pow_succ]
          exact ⟨(2 : ℤ) ^ (n - γ - 1) * α * X' ^ 2, by ring⟩
        have h2 : Odd ((2 : ℤ) ^ (m - γ) * β * Y' ^ 2) := by
          rw [hm_eq, Nat.sub_self, pow_zero, one_mul]
          exact hβ.mul (hY.pow)
        exact h1.add_odd h2
      · have hn_eq : γ = n := min_eq_right hgt.le
        have h1 : Odd ((2 : ℤ) ^ (n - γ) * α * X' ^ 2) := by
          rw [hn_eq, Nat.sub_self, pow_zero, one_mul]
          exact hα.mul (hX.pow)
        have h2 : Even ((2 : ℤ) ^ (m - γ) * β * Y' ^ 2) := by
          rw [show m - γ = (m - γ - 1) + 1 by omega, pow_succ]
          exact ⟨(2 : ℤ) ^ (m - γ - 1) * β * Y' ^ 2, by ring⟩
        exact h1.add_even h2
    rw [hev]
    exact padicValInt_two_pow_mul_of_not_dvd (not_two_dvd_of_odd hS_odd)
  · rintro ⟨rfl, h4, h8⟩ x y hx hy
    rcases hfactor x y hx hy with ⟨X', Y', hX, hY, hev⟩
    have hS_mod : α * X' ^ 2 + β * Y' ^ 2 ≡ α + β [ZMOD 8] := hS_mod8 hX hY
    have h4_S : (4 : ℤ) ∣ α * X' ^ 2 + β * Y' ^ 2 :=
      (Int.ModEq.dvd_iff (hS_mod.of_dvd (by decide : (4 : ℤ) ∣ 8))).mpr h4
    have h8_S : ¬ ((8 : ℤ) ∣ α * X' ^ 2 + β * Y' ^ 2) := fun h ↦
      h8 ((Int.ModEq.dvd_iff hS_mod).mp h)
    rcases h4_S with ⟨T, hT⟩
    have hT_ndvd : ¬ ((2 : ℤ) ∣ T) := fun ⟨q, hq⟩ ↦ h8_S ⟨q, by linarith⟩
    have hγm : γ = m := min_self m
    have hev' : f.eval ![x, y] = (2 : ℤ) ^ (2 * k + γ) * T := by
      have hexp : (2 : ℤ) ^ (2 * k + m - 2) * 4 = (2 : ℤ) ^ (2 * k + m) := by
        rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
          show (2 * k + m - 2) + 2 = 2 * k + m by omega]
      rw [hev]
      simp only [γ, min_self, Nat.sub_self, pow_zero, one_mul]
      rw [hT, ← mul_assoc, hexp]
    rw [hev']
    exact padicValInt_two_pow_mul_of_not_dvd hT_ndvd
  · rintro ⟨rfl, h8⟩ x y hx hy
    rcases hfactor x y hx hy with ⟨X', Y', hX, hY, hev⟩
    have hS_mod : α * X' ^ 2 + β * Y' ^ 2 ≡ α + β [ZMOD 8] := hS_mod8 hX hY
    have h8_S : (8 : ℤ) ∣ α * X' ^ 2 + β * Y' ^ 2 :=
      (Int.ModEq.dvd_iff hS_mod).mpr h8
    rcases h8_S with ⟨T, hT⟩
    have hγm : γ = m := min_self m
    have hexp : (2 : ℤ) ^ (2 * k + m - 2) * 8 = (2 : ℤ) ^ (2 * k + m + 1) := by
      rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_add,
        show (2 * k + m - 2) + 3 = 2 * k + m + 1 by omega]
    refine ⟨T, ?_⟩
    rw [hev]
    simp only [γ, min_self, Nat.sub_self, pow_zero, one_mul]
    rw [hT, ← mul_assoc, hexp]

private lemma diagQuad_case10_exact_val {n m k b₀ c₀ : ℕ} {α β : ℤ}
    (hα : Odd α) (hk : 1 ≤ k)
    (hb_eq : b₀ = 2 ^ (k - 1) * (b₀ / 2 ^ (k - 1)))
    (hc_eq : c₀ = 2 ^ (k - 1) * (c₀ / 2 ^ (k - 1)))
    (hi' : b₀ / 2 ^ (k - 1) = 1) (hj' : c₀ / 2 ^ (k - 1) = 0) :
    let f := bivariatePolyDiagQuad ((2 : ℤ) ^ n * α) ((2 : ℤ) ^ m * β)
    let γ := min m n
    (n ≤ m + 1 →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + n - 2) ∧
    (m + 2 ≤ n →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        (2 : ℤ) ^ (2 * k + γ) ∣ f.eval ![x, y]) := by
  intro f γ
  have hfactor : ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
      ∃ X' v : ℤ, Odd X' ∧
        f.eval ![x, y] = (2 : ℤ) ^ (2 * k - 2) *
          ((2 : ℤ) ^ n * α * X' ^ 2 + (2 : ℤ) ^ (m + 2) * β * v ^ 2) := by
    intro x y hx hy
    rcases diagQuad_eval_congr_factor (n := n) (m := m) hk hb_eq hc_eq hx hy with ⟨u, v, hev⟩
    rw [hi', hj'] at hev
    refine ⟨1 + 2 * u, v, ⟨u, by ring⟩, ?_⟩
    rw [hev]
    simp only [Nat.cast_one, Nat.cast_zero, zero_add]
    have h4 : (2 : ℤ) ^ m * β * (2 * v) ^ 2 = (2 : ℤ) ^ (m + 2) * β * v ^ 2 := by
      rw [pow_add]; ring
    rw [h4]
  refine ⟨fun hnm x y hx hy ↦ ?_, fun hmn x y hx hy ↦ ?_⟩
  · rcases hfactor x y hx hy with ⟨X', v, hX, hev⟩
    have hm_eq : m + 2 = n + (m + 2 - n) := by omega
    have hexp : (2 : ℤ) ^ (2 * k - 2) * (2 : ℤ) ^ n = (2 : ℤ) ^ (2 * k + n - 2) := by
      rw [← pow_add, show (2 * k - 2) + n = 2 * k + n - 2 by omega]
    have hev' : f.eval ![x, y] = (2 : ℤ) ^ (2 * k + n - 2) *
        (α * X' ^ 2 + (2 : ℤ) ^ (m + 2 - n) * β * v ^ 2) := by
      rw [hev]
      conv_lhs => rw [hm_eq, pow_add]
      calc
        (2 : ℤ) ^ (2 * k - 2) *
            ((2 : ℤ) ^ n * α * X' ^ 2 + (2 : ℤ) ^ n * (2 : ℤ) ^ (m + 2 - n) * β * v ^ 2)
          = (2 : ℤ) ^ (2 * k - 2) * (2 : ℤ) ^ n *
              (α * X' ^ 2 + (2 : ℤ) ^ (m + 2 - n) * β * v ^ 2) := by ring
        _ = (2 : ℤ) ^ (2 * k + n - 2) *
              (α * X' ^ 2 + (2 : ℤ) ^ (m + 2 - n) * β * v ^ 2) := by rw [hexp]
    have hodd : Odd (α * X' ^ 2 + (2 : ℤ) ^ (m + 2 - n) * β * v ^ 2) := by
      have h1 : Odd (α * X' ^ 2) := hα.mul (hX.pow)
      have h2 : Even ((2 : ℤ) ^ (m + 2 - n) * β * v ^ 2) := by
        rw [show m + 2 - n = (m + 1 - n) + 1 by omega, pow_succ]
        exact ⟨(2 : ℤ) ^ (m + 1 - n) * β * v ^ 2, by ring⟩
      exact h1.add_even h2
    rw [hev']
    exact padicValInt_two_pow_mul_of_not_dvd (not_two_dvd_of_odd hodd)
  · rcases hfactor x y hx hy with ⟨X', v, _, hev⟩
    have hγ : γ = m := min_eq_left (by omega)
    have hn_eq : n = γ + 2 + (n - (γ + 2)) := by omega
    have hm_eq : m + 2 = γ + 2 := by omega
    have hexp : (2 : ℤ) ^ (2 * k - 2) * (2 : ℤ) ^ (γ + 2) = (2 : ℤ) ^ (2 * k + γ) := by
      rw [← pow_add, show (2 * k - 2) + (γ + 2) = 2 * k + γ by omega]
    refine ⟨(2 : ℤ) ^ (n - (γ + 2)) * α * X' ^ 2 + β * v ^ 2, ?_⟩
    rw [hev]
    conv_lhs => rw [hn_eq, hm_eq, pow_add]
    calc
      (2 : ℤ) ^ (2 * k - 2) *
          ((2 : ℤ) ^ (γ + 2) * (2 : ℤ) ^ (n - (γ + 2)) * α * X' ^ 2 +
           (2 : ℤ) ^ (γ + 2) * β * v ^ 2)
        = (2 : ℤ) ^ (2 * k - 2) * (2 : ℤ) ^ (γ + 2) *
            ((2 : ℤ) ^ (n - (γ + 2)) * α * X' ^ 2 + β * v ^ 2) := by ring
      _ = (2 : ℤ) ^ (2 * k + γ) * ((2 : ℤ) ^ (n - (γ + 2)) * α * X' ^ 2 + β * v ^ 2) := by
        rw [hexp]

private lemma diagQuad_swap_eval (a b x y : ℤ) :
    (bivariatePolyDiagQuad a b).eval ![x, y] = (bivariatePolyDiagQuad b a).eval ![y, x] := by
  simp only [bivariatePolyDiagQuad_eval]; ring

private lemma diagQuad_case01_exact_val {n m k b₀ c₀ : ℕ} {α β : ℤ}
    (hβ : Odd β) (hk : 1 ≤ k)
    (hb_eq : b₀ = 2 ^ (k - 1) * (b₀ / 2 ^ (k - 1)))
    (hc_eq : c₀ = 2 ^ (k - 1) * (c₀ / 2 ^ (k - 1)))
    (hi' : b₀ / 2 ^ (k - 1) = 0) (hj' : c₀ / 2 ^ (k - 1) = 1) :
    let f := bivariatePolyDiagQuad ((2 : ℤ) ^ n * α) ((2 : ℤ) ^ m * β)
    let γ := min m n
    (m ≤ n + 1 →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + m - 2) ∧
    (n + 2 ≤ m →
      ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
        (2 : ℤ) ^ (2 * k + γ) ∣ f.eval ![x, y]) := by
  have h10 := diagQuad_case10_exact_val (n := m) (m := n) (k := k) (b₀ := c₀) (c₀ := b₀)
    (α := β) (β := α) hβ hk hc_eq hb_eq hj' hi'
  intro f γ
  refine ⟨fun hmn x y hx hy ↦ ?_, fun hnm x y hx hy ↦ ?_⟩
  · rw [show f.eval ![x, y] =
        (bivariatePolyDiagQuad ((2 : ℤ) ^ m * β) ((2 : ℤ) ^ n * α)).eval ![y, x] from
      diagQuad_swap_eval _ _ _ _]
    exact h10.1 hmn y x hy hx
  · rw [show f.eval ![x, y] =
        (bivariatePolyDiagQuad ((2 : ℤ) ^ m * β) ((2 : ℤ) ^ n * α)).eval ![y, x] from
      diagQuad_swap_eval _ _ _ _, show γ = min n m from min_comm m n]
    exact h10.2 hnm y x hy hx

/-- Complete general classification for Section 4 of `arXiv:2203.02197v1`: for arbitrary
`n m : ℕ`, odd `α β : ℤ`, `a := 2^n * α`, `b := 2^m * β`, `γ := min m n`, `k ≥ 1`, and any
level-`k` vertex `(b₀, c₀)` divisible by `2 ^ (k - 1)` (with binary digits `i' := b₀ / 2 ^ (k - 1)`
and `j' := c₀ / 2 ^ (k - 1)`), classifies all four pairs `(i', j') ∈ {0, 1}²` and all
`(m, n, α, β)` regimes, giving exact `2`-adic valuations, descendant existence, and tree labels. -/
theorem diagQuad_general_classification {n m k b₀ c₀ : ℕ} {α β : ℤ}
    (hα : Odd α) (hβ : Odd β) (hk : 1 ≤ k)
    (hmem : (b₀, c₀) ∈
      bivariateTreeVertices (bivariatePolyDiagQuad ((2 : ℤ) ^ n * α) ((2 : ℤ) ^ m * β)) 2 k)
    (hb₀ : 2 ^ (k - 1) ∣ b₀) (hc₀ : 2 ^ (k - 1) ∣ c₀) :
    let a : ℤ := (2 : ℤ) ^ n * α
    let b : ℤ := (2 : ℤ) ^ m * β
    let f := bivariatePolyDiagQuad a b
    let γ := min m n
    let i' := b₀ / 2 ^ (k - 1)
    let j' := c₀ / 2 ^ (k - 1)
    (b₀ = 2 ^ (k - 1) * i' ∧ c₀ = 2 ^ (k - 1) * j' ∧ i' < 2 ∧ j' < 2) ∧
    ((i' = 0 ∧ j' = 0) →
      ∀ i < 2, ∀ j < 2,
        bivariateChild 2 k b₀ c₀ i j ∈ bivariateTreeVertices f 2 (k + 1) ∧
        bivariateLabel f 2 (k + 1) (bivariateChild 2 k b₀ c₀ i j).1
          (bivariateChild 2 k b₀ c₀ i j).2 = .nonterminal) ∧
    ((i' = 1 ∧ j' = 1) →
      ((m = n ∧ ¬ ((4 : ℤ) ∣ α + β)) →
        (∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
          f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + γ - 1) ∧
        (∀ l ∈ Set.Icc (k + 1) (2 * k + γ - 1),
          (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l ∧
            u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
          ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l →
            u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
            bivariateLabel f 2 l u v = .nonterminal) ∧
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
        (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) →
          u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          bivariateLabel f 2 (2 * k + γ) u v = .terminal (2 * k + γ - 1))) ∧
      (m ≠ n →
        (∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
          f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + γ - 2) ∧
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ - 1) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
        (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ - 1) →
          u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          bivariateLabel f 2 (2 * k + γ - 1) u v = .terminal (2 * k + γ - 2))) ∧
      ((m = n ∧ (4 : ℤ) ∣ α + β ∧ ¬ ((8 : ℤ) ∣ α + β)) →
        (∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
          f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + γ) ∧
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
        (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) →
          u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          bivariateLabel f 2 (2 * k + γ) u v = .nonterminal) ∧
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ + 1) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
        (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ + 1) →
          u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          bivariateLabel f 2 (2 * k + γ + 1) u v = .terminal (2 * k + γ))) ∧
      ((m = n ∧ (8 : ℤ) ∣ α + β) →
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
        (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) →
          u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          bivariateLabel f 2 (2 * k + γ) u v = .nonterminal))) ∧
    ((i' = 1 ∧ j' = 0) →
      (n ≤ m + 1 →
        ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
          f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + n - 2) ∧
      (m + 2 ≤ n →
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k] ∧
          bivariateLabel f 2 (2 * k + γ) u v = .nonterminal) ∧
        (2 ≤ k + γ →
          ∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ - 1) ∧
            u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k] ∧
            bivariateLabel f 2 (2 * k + γ - 1) u v = .nonterminal))) ∧
    ((i' = 0 ∧ j' = 1) →
      (m ≤ n + 1 →
        ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
          f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + m - 2) ∧
      (n + 2 ≤ m →
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k] ∧
          bivariateLabel f 2 (2 * k + γ) u v = .nonterminal) ∧
        (2 ≤ k + γ →
          ∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ - 1) ∧
            u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k] ∧
            bivariateLabel f 2 (2 * k + γ - 1) u v = .nonterminal))) := by
  intro a b f γ i' j'
  have hdec := digit_decomp_of_mem_bivariateTreeVertices hk hmem hb₀ hc₀
  rcases hdec with ⟨hb_eq, hc_eq, hi_lt, hj_lt⟩
  refine ⟨⟨hb_eq, hc_eq, hi_lt, hj_lt⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hi0, hj0⟩ i hi j hj
    have hb0 : b₀ = 0 := by change b₀ = 2 ^ (k - 1) * i' at hb_eq; rw [hb_eq, hi0, mul_zero]
    have hc0 : c₀ = 0 := by change c₀ = 2 ^ (k - 1) * j' at hc_eq; rw [hc_eq, hj0, mul_zero]
    have hdvd_k : (2 : ℤ) ^ k ∣ f.eval ![(b₀ : ℤ), (c₀ : ℤ)] := by
      simp [f, hb0, hc0]
    refine ⟨mem_bivariateTreeVertices_succ_of_bivariateChild hmem hdvd_k hi hj, ?_⟩
    rw [bivariateLabel_eq_nonterminal_iff, bivariateChild_def]
    simp only [f, hb0, hc0, zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      bivariatePolyDiagQuad_eval]
    have hpow_le : k + 1 ≤ 2 * k := by omega
    have hrew : a * ((2 : ℤ) ^ k * (i : ℤ)) ^ 2 + b * ((2 : ℤ) ^ k * (j : ℤ)) ^ 2 =
        (2 : ℤ) ^ (2 * k) * (a * (i : ℤ) ^ 2 + b * (j : ℤ) ^ 2) := by
      rw [mul_pow, mul_pow, ← pow_mul, show k * 2 = 2 * k by omega]; ring
    rw [hrew]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hpow_le) _
  · rintro ⟨hi1, hj1⟩
    have h11 := diagQuad_case11_exact_val (n := n) (m := m) hα hβ hk hb_eq hc_eq hi1 hj1
    refine ⟨fun hcond ↦ ?_, fun hmn ↦ ?_, fun hcond ↦ ?_, fun hcond ↦ ?_⟩
    · have hval := h11.1 hcond
      have hdesc := bivariateTree_exact_val_descendants hk hmem (by omega : k ≤ (2 * k + γ - 1) + 1)
        hval
      have hexp_eq : (2 * k + γ - 1) + 1 = 2 * k + γ := by omega
      rw [hexp_eq] at hdesc
      exact ⟨hval, hdesc.1, hdesc.2.1, hdesc.2.2⟩
    · have hval := h11.2.1 hmn
      have hdesc := bivariateTree_exact_val_descendants hk hmem (by omega : k ≤ (2 * k + γ - 2) + 1)
        hval
      have hexp_eq : (2 * k + γ - 2) + 1 = 2 * k + γ - 1 := by omega
      rw [hexp_eq] at hdesc
      exact ⟨hval, hdesc.2.1, hdesc.2.2⟩
    · have hval := h11.2.2.1 hcond
      have hdesc :=
        bivariateTree_exact_val_descendants hk hmem (by omega : k ≤ (2 * k + γ) + 1) hval
      have hnonterm := bivariateTree_dvd_descendants hk hmem (by omega : k ≤ 2 * k + γ)
        (fun u v hu hv ↦ by
          rcases hval (u : ℤ) (v : ℤ) (Int.natCast_modEq_iff.mpr hu)
            (Int.natCast_modEq_iff.mpr hv) with ⟨_, hv_eq⟩
          exact (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1)
            (2 * k + γ) _).mpr (Or.inr hv_eq.ge))
        (2 * k + γ) (by omega) (le_refl _)
      exact ⟨hval, hnonterm.1, hnonterm.2, hdesc.2.1, hdesc.2.2⟩
    · have hdvd_all : ∀ u v : ℕ, u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          (2 : ℤ) ^ (2 * k + γ) ∣ f.eval ![(u : ℤ), (v : ℤ)] := fun u v hu hv ↦
        dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ (2 * k + γ)))
          (h11.2.2.2 hcond (u : ℤ) (v : ℤ) (Int.natCast_modEq_iff.mpr hu)
            (Int.natCast_modEq_iff.mpr hv))
      exact bivariateTree_dvd_descendants hk hmem (by omega : k ≤ 2 * k + γ) hdvd_all
        (2 * k + γ) (by omega) (le_refl _)
  · rintro ⟨hi1, hj0⟩
    have h10 := diagQuad_case10_exact_val (n := n) (m := m) (β := β) hα hk hb_eq hc_eq hi1 hj0
    refine ⟨h10.1, fun hmn ↦ ?_⟩
    have hdvd_all : ∀ u v : ℕ, u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
        (2 : ℤ) ^ (2 * k + γ) ∣ f.eval ![(u : ℤ), (v : ℤ)] := fun u v hu hv ↦
      h10.2 hmn (u : ℤ) (v : ℤ) (Int.natCast_modEq_iff.mpr hu) (Int.natCast_modEq_iff.mpr hv)
    have h2kg := bivariateTree_dvd_descendants hk hmem (by omega : k ≤ 2 * k + γ) hdvd_all
      (2 * k + γ) (by omega) (le_refl _)
    refine ⟨?_, fun hkγ ↦ ?_⟩
    · rcases h2kg.1 with ⟨u, v, hmem', hu, hv⟩
      exact ⟨u, v, hmem', hu, hv, h2kg.2 u v hmem' hu hv⟩
    · have h2kg1 := bivariateTree_dvd_descendants hk hmem (by omega : k ≤ 2 * k + γ) hdvd_all
        (2 * k + γ - 1) (by omega) (by omega)
      rcases h2kg1.1 with ⟨u, v, hmem', hu, hv⟩
      exact ⟨u, v, hmem', hu, hv, h2kg1.2 u v hmem' hu hv⟩
  · rintro ⟨hi0, hj1⟩
    have h01 := diagQuad_case01_exact_val (n := n) (m := m) (α := α) hβ hk hb_eq hc_eq hi0 hj1
    refine ⟨h01.1, fun hnm ↦ ?_⟩
    have hdvd_all : ∀ u v : ℕ, u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
        (2 : ℤ) ^ (2 * k + γ) ∣ f.eval ![(u : ℤ), (v : ℤ)] := fun u v hu hv ↦
      h01.2 hnm (u : ℤ) (v : ℤ) (Int.natCast_modEq_iff.mpr hu) (Int.natCast_modEq_iff.mpr hv)
    have h2kg := bivariateTree_dvd_descendants hk hmem (by omega : k ≤ 2 * k + γ) hdvd_all
      (2 * k + γ) (by omega) (le_refl _)
    refine ⟨?_, fun hkγ ↦ ?_⟩
    · rcases h2kg.1 with ⟨u, v, hmem', hu, hv⟩
      exact ⟨u, v, hmem', hu, hv, h2kg.2 u v hmem' hu hv⟩
    · have h2kg1 := bivariateTree_dvd_descendants hk hmem (by omega : k ≤ 2 * k + γ) hdvd_all
        (2 * k + γ - 1) (by omega) (by omega)
      rcases h2kg1.1 with ⟨u, v, hmem', hu, hv⟩
      exact ⟨u, v, hmem', hu, hv, h2kg1.2 u v hmem' hu hv⟩

/-- Sharp repaired Theorem 4.1 of `arXiv:2203.02197v1`: under the sharp hypotheses `m = n` and
`¬ ((4 : ℤ) ∣ α + β)` (`v_2(α + β) = 1`), establishes parts (1) and (2) for all `k ≥ 1`, and
part (3) for all `2 ≤ k + γ` (noting that when `k = 1` and `γ = 0`, level `1` already carries
`.terminal 0`), with explicit descendant existence at every asserted level. -/
theorem theorem4_1_diagQuad_repaired {n m k b₀ c₀ : ℕ} {α β : ℤ}
    (hα : Odd α) (hβ : Odd β) (hmn : m = n) (h4 : ¬ ((4 : ℤ) ∣ α + β)) (hk : 1 ≤ k)
    (hmem : (b₀, c₀) ∈
      bivariateTreeVertices (bivariatePolyDiagQuad ((2 : ℤ) ^ n * α) ((2 : ℤ) ^ m * β)) 2 k)
    (hb₀ : 2 ^ (k - 1) ∣ b₀) (hc₀ : 2 ^ (k - 1) ∣ c₀) :
    let a : ℤ := (2 : ℤ) ^ n * α
    let b : ℤ := (2 : ℤ) ^ m * β
    let f := bivariatePolyDiagQuad a b
    let γ := min m n
    let i' := b₀ / 2 ^ (k - 1)
    let j' := c₀ / 2 ^ (k - 1)
    ((i' = 0 ∧ j' = 0) →
      ∀ i < 2, ∀ j < 2,
        bivariateChild 2 k b₀ c₀ i j ∈ bivariateTreeVertices f 2 (k + 1) ∧
        bivariateLabel f 2 (k + 1) (bivariateChild 2 k b₀ c₀ i j).1
          (bivariateChild 2 k b₀ c₀ i j).2 = .nonterminal) ∧
    ((i' = 1 ∧ j' = 1) →
      (∀ l ∈ Set.Icc (k + 1) (2 * k + γ - 1),
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
        ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l →
          u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          bivariateLabel f 2 l u v = .nonterminal) ∧
      (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) ∧
        u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
      (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ) →
        u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
        bivariateLabel f 2 (2 * k + γ) u v = .terminal (2 * k + γ - 1))) ∧
    (((i' = 1 ∧ j' = 0) ∨ (i' = 0 ∧ j' = 1)) →
      (2 ≤ k + γ →
        (∀ l ∈ Set.Icc (k + 1) (2 * k + γ - 2),
          (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l ∧
            u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
          ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 l →
            u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
            bivariateLabel f 2 l u v = .nonterminal) ∧
        (∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ - 1) ∧
          u ≡ b₀ [MOD 2 ^ k] ∧ v ≡ c₀ [MOD 2 ^ k]) ∧
        (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices f 2 (2 * k + γ - 1) →
          u ≡ b₀ [MOD 2 ^ k] → v ≡ c₀ [MOD 2 ^ k] →
          bivariateLabel f 2 (2 * k + γ - 1) u v = .terminal (2 * k + γ - 2))) ∧
      ((k = 1 ∧ γ = 0) → bivariateLabel f 2 1 b₀ c₀ = .terminal 0)) := by
  intro a b f γ i' j'
  have hgen := diagQuad_general_classification hα hβ hk hmem hb₀ hc₀
  rcases hgen with ⟨_, hp1, hp2, hp3a, hp3b⟩
  refine ⟨hp1, fun h11 ↦ ((hp2 h11).1 ⟨hmn, h4⟩).2, fun h3 ↦ ?_⟩
  have hval3 : ∀ x y : ℤ, x ≡ (b₀ : ℤ) [ZMOD (2 : ℤ) ^ k] → y ≡ (c₀ : ℤ) [ZMOD (2 : ℤ) ^ k] →
      f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 2 * k + γ - 2 := by
    intro x y hx hy
    rcases h3 with h10 | h01
    · have hγn : 2 * k + γ - 2 = 2 * k + n - 2 := by simp [γ, hmn]
      rw [hγn]
      exact (hp3a h10).1 (by omega) x y hx hy
    · have hγm : 2 * k + γ - 2 = 2 * k + m - 2 := by simp [γ, hmn]
      rw [hγm]
      exact (hp3b h01).1 (by omega) x y hx hy
  have hdesc := bivariateTree_exact_val_descendants hk hmem (by omega : k ≤ (2 * k + γ - 2) + 1)
    hval3
  have hexp_eq : (2 * k + γ - 2) + 1 = 2 * k + γ - 1 := by omega
  rw [hexp_eq] at hdesc
  refine ⟨fun _hkγ ↦ ⟨hdesc.1, hdesc.2.1, hdesc.2.2⟩, fun hk1 ↦ ?_⟩
  rcases hk1 with ⟨rfl, hγ0⟩
  have h2_eq : 2 * 1 + γ - 1 = 1 := by omega
  have h2_sub : 2 * 1 + γ - 2 = 0 := by omega
  have hres := hdesc.2.2 b₀ c₀ (by rw [h2_eq]; exact hmem) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  rw [h2_eq, h2_sub] at hres
  exact hres

/-- Concrete intended-domain non-vacuity and sharpness witnesses on `2x^2 + 2y^2`, `2x^2 + 10y^2`,
`x^2 + 2y^2`, `x^2 + 3y^2`, `x^2 + 4y^2`, and `x^2 + 7y^2`, confirming that every hypothesis bundle
in `theorem4_1_diagQuad_repaired` and `diagQuad_general_classification` is jointly inhabited. -/
theorem diagQuad_intended_domain_witnesses :
    (let f := bivariatePolyDiagQuad 2 2;
      (1, 1) ∈ bivariateTreeVertices f 2 1 ∧
      bivariateLabel f 2 2 1 1 = .nonterminal ∧
      (1, 1) ∈ bivariateTreeVertices f 2 3 ∧
      bivariateLabel f 2 3 1 1 = .terminal 2 ∧
      (1, 0) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 1 0 = .terminal 1) ∧
    (let f := bivariatePolyDiagQuad 2 10;
      (1, 1) ∈ bivariateTreeVertices f 2 1 ∧
      bivariateLabel f 2 2 1 1 = .nonterminal ∧
      (1, 1) ∈ bivariateTreeVertices f 2 3 ∧
      bivariateLabel f 2 3 1 1 = .terminal 2) ∧
    (let f := bivariatePolyDiagQuad 1 2;
      (1, 1) ∈ bivariateTreeVertices f 2 1 ∧
      bivariateLabel f 2 1 1 1 = .terminal 0 ∧
      (0, 1) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 0 1 = .terminal 1 ∧
      (1, 0) ∈ bivariateTreeVertices f 2 1 ∧
      bivariateLabel f 2 1 1 0 = .terminal 0) ∧
    (let f := bivariatePolyDiagQuad 1 3;
      (1, 1) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 1 1 = .nonterminal ∧
      (1, 1) ∈ bivariateTreeVertices f 2 3 ∧
      bivariateLabel f 2 3 1 1 = .terminal 2) ∧
    (let f := bivariatePolyDiagQuad 1 4;
      (0, 1) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 0 1 = .nonterminal ∧
      (0, 2) ∈ bivariateTreeVertices f 2 4 ∧
      bivariateLabel f 2 4 0 2 = .nonterminal) ∧
    (let f := bivariatePolyDiagQuad 1 7;
      (1, 1) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 1 1 = .nonterminal) := by
  have h2_2 : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 2) 2 1 ∧
      bivariateLabel (bivariatePolyDiagQuad 2 2) 2 2 1 1 = .nonterminal ∧
      (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 2) 2 3 ∧
      bivariateLabel (bivariatePolyDiagQuad 2 2) 2 3 1 1 = .terminal 2 ∧
      (1, 0) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 2) 2 2 ∧
      bivariateLabel (bivariatePolyDiagQuad 2 2) 2 2 1 0 = .terminal 1 := by
    have hmem11 : (1, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 1 * 1) ((2 : ℤ) ^ 1 * 1)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hmem10 : (1, 0) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 1 * 1) ((2 : ℤ) ^ 1 * 1)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hthm11 := theorem4_1_diagQuad_repaired (n := 1) (m := 1) (k := 1) (b₀ := 1) (c₀ := 1)
      (α := 1) (β := 1) (by decide) (by decide) rfl (by decide) (le_refl 1) hmem11
      (by decide) (by decide)
    have h11_parts := hthm11.2.1 ⟨by decide, by decide⟩
    have h2_mem : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 2) 2 2 := by
      refine (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, ?_⟩
      simp
    have h2_lab : bivariateLabel (bivariatePolyDiagQuad 2 2) 2 2 1 1 = .nonterminal :=
      (h11_parts.1 2 (by simp)).2 1 1 (by simpa using h2_mem) (Nat.ModEq.refl _)
        (Nat.ModEq.refl _)
    have h3_mem : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 2) 2 3 := by
      refine (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ ?_⟩
      have hev11 : (bivariatePolyDiagQuad 2 2).eval ![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] = 4 := by
        simp
      rw [hev11]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r ≤ 2)) (by decide : (2 : ℤ) ^ 2 ∣ 4)
    have h3_lab : bivariateLabel (bivariatePolyDiagQuad 2 2) 2 3 1 1 = .terminal 2 :=
      h11_parts.2.2 1 1 (by simpa using h3_mem) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    have hthm10 := theorem4_1_diagQuad_repaired (n := 1) (m := 1) (k := 1) (b₀ := 1) (c₀ := 0)
      (α := 1) (β := 1) (by decide) (by decide) rfl (by decide) (le_refl 1) hmem10
      (by decide) (by decide)
    have h10_parts := (hthm10.2.2 (Or.inl ⟨by decide, by decide⟩)).1 (by decide)
    have h10_mem2 : (1, 0) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 2) 2 2 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have h10_lab2 : bivariateLabel (bivariatePolyDiagQuad 2 2) 2 2 1 0 = .terminal 1 :=
      h10_parts.2.2 1 0 (by simpa using h10_mem2) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    exact ⟨by simp, h2_lab, h3_mem, h3_lab, h10_mem2, h10_lab2⟩
  refine ⟨h2_2, ?_, ?_, ?_, ?_, ?_⟩
  · have hmem11 : (1, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 1 * 1) ((2 : ℤ) ^ 1 * 5)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hthm11 := theorem4_1_diagQuad_repaired (n := 1) (m := 1) (k := 1) (b₀ := 1) (c₀ := 1)
      (α := 1) (β := 5) (by decide) (by decide) rfl (by decide) (le_refl 1) hmem11
      (by decide) (by decide)
    have h11_parts := hthm11.2.1 ⟨by decide, by decide⟩
    have h2_mem : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 10) 2 2 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have h2_lab : bivariateLabel (bivariatePolyDiagQuad 2 10) 2 2 1 1 = .nonterminal :=
      (h11_parts.1 2 (by simp)).2 1 1 (by simpa using h2_mem) (Nat.ModEq.refl _)
        (Nat.ModEq.refl _)
    have h3_mem : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 2 10) 2 3 := by
      refine (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ ?_⟩
      have hev : (bivariatePolyDiagQuad 2 10).eval ![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] = 12 := by simp
      rw [hev]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r ≤ 2)) (by decide : (2 : ℤ) ^ 2 ∣ 12)
    have h3_lab : bivariateLabel (bivariatePolyDiagQuad 2 10) 2 3 1 1 = .terminal 2 :=
      h11_parts.2.2 1 1 (by simpa using h3_mem) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    exact ⟨by simp, h2_lab, h3_mem, h3_lab⟩
  · have hmem11 : (1, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 1 * 1)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hgen11 := diagQuad_general_classification (n := 0) (m := 1) (k := 1) (b₀ := 1) (c₀ := 1)
      (α := 1) (β := 1) (by decide) (by decide) (le_refl 1) hmem11 (by decide) (by decide)
    have h11_lab : bivariateLabel (bivariatePolyDiagQuad 1 2) 2 1 1 1 = .terminal 0 :=
      ((hgen11.2.2.1 ⟨by decide, by decide⟩).2.1 (by decide)).2.2 1 1 (by simp)
        (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    have hmem01 : (0, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 1 * 1)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hgen01 := diagQuad_general_classification (n := 0) (m := 1) (k := 1) (b₀ := 0) (c₀ := 1)
      (α := 1) (β := 1) (by decide) (by decide) (le_refl 1) hmem01 (by decide) (by decide)
    have h01_val := (hgen01.2.2.2.2 ⟨by decide, by decide⟩).1 (by decide)
    have h01_mem2 : (0, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 1 2) 2 2 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have h01_lab2 : bivariateLabel (bivariatePolyDiagQuad 1 2) 2 2 0 1 = .terminal 1 := by
      rw [bivariateLabel_eq_terminal_iff]
      refine ⟨?_, rfl⟩
      intro hdvd
      have hpad := h01_val 0 1 (Int.ModEq.refl _) (Int.ModEq.refl _)
      have hpad' : (bivariatePolyDiagQuad 1 2).eval ![((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] ≠ 0 ∧
          padicValInt 2 ((bivariatePolyDiagQuad 1 2).eval ![((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)]) = 1 := by
        simpa using hpad
      have hle : 2 ≤ padicValInt 2
          ((bivariatePolyDiagQuad 1 2).eval ![((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)]) :=
        ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) 2 _).mp hdvd).resolve_left
          hpad'.1
      omega
    have hmem10 : (1, 0) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 1 2) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have h10_lab1 : bivariateLabel (bivariatePolyDiagQuad 1 2) 2 1 1 0 = .terminal 0 := by
      rw [bivariateLabel_eq_terminal_iff]
      exact ⟨by simp, rfl⟩
    exact ⟨by simp, h11_lab, h01_mem2, h01_lab2, hmem10, h10_lab1⟩
  · have hmem11 : (1, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 3)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hgen11 := diagQuad_general_classification (n := 0) (m := 0) (k := 1) (b₀ := 1) (c₀ := 1)
      (α := 1) (β := 3) (by decide) (by decide) (le_refl 1) hmem11 (by decide) (by decide)
    have hparts := (hgen11.2.2.1 ⟨by decide, by decide⟩).2.2.1 ⟨rfl, by decide, by decide⟩
    have h2_mem : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 1 3) 2 2 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have h2_lab : bivariateLabel (bivariatePolyDiagQuad 1 3) 2 2 1 1 = .nonterminal :=
      hparts.2.2.1 1 1 (by simpa using h2_mem) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    have h3_mem : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 1 3) 2 3 := by
      refine (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ ?_⟩
      have hev : (bivariatePolyDiagQuad 1 3).eval ![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] = 4 := by simp
      rw [hev]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r ≤ 2)) (by decide : (2 : ℤ) ^ 2 ∣ 4)
    have h3_lab : bivariateLabel (bivariatePolyDiagQuad 1 3) 2 3 1 1 = .terminal 2 :=
      hparts.2.2.2.2 1 1 (by simpa using h3_mem) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    exact ⟨h2_mem, h2_lab, h3_mem, h3_lab⟩
  · have hmem01_k1 : (0, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hgen01_k1 := diagQuad_general_classification (n := 0) (m := 2) (k := 1) (b₀ := 0)
      (c₀ := 1) (α := 1) (β := 1) (by decide) (by decide) (le_refl 1) hmem01_k1 (by decide)
      (by decide)
    have h2_mem : (0, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 1 4) 2 2 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have h2_lab : bivariateLabel (bivariatePolyDiagQuad 1 4) 2 2 0 1 = .nonterminal := by
      have h_k1 := (hgen01_k1.2.2.2.2 ⟨by decide, by decide⟩).2 (by decide)
      rcases h_k1.1 with ⟨u, v, _, hu, _, hlab⟩
      have hu2 : (2 : ℤ) ∣ (u : ℤ) := by
        exact_mod_cast (Nat.dvd_of_mod_eq_zero (show u % 2 = 0 from hu))
      rcases hu2 with ⟨t, ht⟩
      have hdvd_uv : ((2 : ℕ) : ℤ) ^ 2 ∣ (u : ℤ) ^ 2 + 4 * (v : ℤ) ^ 2 := by
        rw [bivariateLabel_eq_nonterminal_iff] at hlab
        simpa using hlab
      rw [bivariateLabel_eq_nonterminal_iff, bivariatePolyDiagQuad_eval]
      have h_mod : (u : ℤ) ^ 2 + 4 * (v : ℤ) ^ 2 ≡
          1 * ((0 : ℕ) : ℤ) ^ 2 + 4 * ((1 : ℕ) : ℤ) ^ 2 [ZMOD ((2 : ℕ) : ℤ) ^ 2] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨1 - t ^ 2 - (v : ℤ) ^ 2, ?_⟩
        rw [ht]; ring
      exact (Int.ModEq.dvd_iff h_mod).mp hdvd_uv
    have hmem02_k2 : (0, 2) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1)) 2 2 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have hgen02_k2 := diagQuad_general_classification (n := 0) (m := 2) (k := 2) (b₀ := 0)
      (c₀ := 2) (α := 1) (β := 1) (by decide) (by decide) (by decide) hmem02_k2 (by decide)
      (by decide)
    have h_k2 := (hgen02_k2.2.2.2.2 ⟨by decide, by decide⟩).2 (by decide)
    have h4_mem : (0, 2) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 1 4) 2 4 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have h4_lab : bivariateLabel (bivariatePolyDiagQuad 1 4) 2 4 0 2 = .nonterminal := by
      rcases h_k2.1 with ⟨u, v, _, hu, hv, hlab⟩
      have hu4 : (4 : ℤ) ∣ (u : ℤ) := by
        exact_mod_cast (Nat.dvd_of_mod_eq_zero (show u % 4 = 0 from hu))
      have hv4 : (4 : ℤ) ∣ (v : ℤ) - 2 := by
        exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hv).symm
      rcases hu4 with ⟨s, hs⟩
      rcases hv4 with ⟨t, ht⟩
      have hv_eq : (v : ℤ) = 2 + 4 * t := by linarith
      have h_mod : (u : ℤ) ^ 2 + 4 * (v : ℤ) ^ 2 ≡
          1 * ((0 : ℕ) : ℤ) ^ 2 + 4 * ((2 : ℕ) : ℤ) ^ 2 [ZMOD ((2 : ℕ) : ℤ) ^ 4] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-(s ^ 2 + 4 * t ^ 2 + 4 * t), ?_⟩
        rw [hs, hv_eq]; ring
      rw [bivariateLabel_eq_nonterminal_iff] at hlab ⊢
      have hdvd_uv : ((2 : ℕ) : ℤ) ^ 4 ∣ (u : ℤ) ^ 2 + 4 * (v : ℤ) ^ 2 := by simpa using hlab
      rw [bivariatePolyDiagQuad_eval]
      exact (Int.ModEq.dvd_iff h_mod).mp hdvd_uv
    exact ⟨h2_mem, h2_lab, h4_mem, h4_lab⟩
  · have hmem11 : (1, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 7)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hgen11 := diagQuad_general_classification (n := 0) (m := 0) (k := 1) (b₀ := 1) (c₀ := 1)
      (α := 1) (β := 7) (by decide) (by decide) (le_refl 1) hmem11 (by decide) (by decide)
    have h8_parts := (hgen11.2.2.1 ⟨by decide, by decide⟩).2.2.2 ⟨rfl, by decide⟩
    have h2_mem : (1, 1) ∈ bivariateTreeVertices (bivariatePolyDiagQuad 1 7) 2 2 :=
      (mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
        ⟨by decide, by decide, by simp⟩
    have h2_lab : bivariateLabel (bivariatePolyDiagQuad 1 7) 2 2 1 1 = .nonterminal :=
      h8_parts.2 1 1 (by simpa using h2_mem) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    exact ⟨h2_mem, h2_lab⟩

end Papers.arxiv_2203_02197
