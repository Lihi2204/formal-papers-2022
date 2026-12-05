module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01095.Basic
public import Papers.arxiv_2212_01095.BauerMuir

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.ComputeDegree

/-!
# Bauer–Muir Accelerated Continued Fractions and Convergence Proof for Catalan's Constant

Bauer–Muir accelerated continued fractions for Catalan's constant $G = L(\chi_{-4}, 2)$
(`catalanConstant`), covering both the initial `polyCF2` accelerations of the trivial series
continued fraction and the symmetric `polyCF` family
$$G = \left[\left[\sum_{1 \le j \le k} \frac{(-1)^{j - 1}}{(2j - 1)^2},\;
  8n^2 - 8n + 4k^2 + 3\right],\; \left[\frac{(-1)^k}{2},\; -16n^4\right]\right]$$
together with Cohen's self-contained convergence proof via $k \to \infty$ and the reverse
Bauer–Muir $k = 0$ case, for Henri Cohen, *Elementary Continued Fractions for Linear Combinations
of Zeta and $L$ Values* (`arXiv:2212.01095v1`, Section 5, Example 4), formalized in Lean under
standard Lean axioms.

## Main declarations

- `bauerMuirCF_eq_polyCF2_of_const_d`: criterion identifying `bauerMuirCF a b r` with
  `polyCF2 a₀' a₁' A' b₀' B'` when $d(n) = c \neq 0$ is constant for $n \ge 1$.
- `catalanUnprettyCF0`, `catalanUnprettyCF1`, `catalanUnprettyCF2`,
  `bauerMuirCF_catalanUnprettyCF0`, `bauerMuirCF_catalanUnprettyCF1`,
  `convergesTo_catalanUnprettyCF0`, `convergesTo_catalanUnprettyCF1`,
  `convergesTo_catalanUnprettyCF2`: the three `polyCF2` continued fractions from iterative
  Bauer–Muir acceleration of the trivial series CF for $G$.
- `catalanPrettyCF`, `hasBidegreeAtMost_catalanPrettyCF`, `catalanPrettyCF_dens_pos`,
  `bauerMuirCF_catalanPrettyCF_forward`, `bauerMuirCF_catalanPrettyCF_reverse`,
  `convergesTo_catalanPrettyCF`: the `polyCF` family for $G$ for all $k \in \mathbb{N}$
  (including the reverse Bauer–Muir $k = 0$ continued fraction with logarithmic convergence),
  together with explicit specializations at $k = 0, 1, 2, 3, 4$.

## Source correspondence

- `main.tex` lines 554–565 (Section 5, Example 4, first family): `catalanUnprettyCF0`,
  `catalanUnprettyCF1`, `catalanUnprettyCF2`, `bauerMuirCF_catalanUnprettyCF0`,
  `bauerMuirCF_catalanUnprettyCF1`, `convergesTo_catalanUnprettyCF0`,
  `convergesTo_catalanUnprettyCF1`, `convergesTo_catalanUnprettyCF2`.
- `main.tex` lines 569–585 (Section 5, Example 4, second family and convergence proof):
  `catalanPrettyCF`, `hasBidegreeAtMost_catalanPrettyCF`, `bauerMuirCF_catalanPrettyCF_forward`,
  `bauerMuirCF_catalanPrettyCF_reverse`, `convergesTo_catalanPrettyCF`,
  `convergesTo_catalanPrettyCF_zero` through `convergesTo_catalanPrettyCF_four`.

## Formalization Notes

None.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Constant-$d(n)$ Identification for `polyCF2` and Shared Helpers -/

/-- Criterion identifying `bauerMuirCF a b r` with `polyCF2 a₀' a₁' A' b₀' B'` when
$d(n) = c \neq 0$ is constant for $n \ge 1$. -/
theorem bauerMuirCF_eq_polyCF2_of_const_d {K : Type*} [Field K] {a b r : ℕ → K} {c : K}
    (hc : c ≠ 0) (hd : ∀ n ≥ 1, bauerMuirD a b r n = c) {a₀' a₁' : K} {A' : Polynomial K}
    {b₀' : K} {B' : Polynomial K}
    (ha₀ : a 0 + b 0 / bauerMuirR a r 1 = a₀')
    (ha₁ : (a 1 * bauerMuirR a r 2 + b 1) / bauerMuirR a r 1 = a₁')
    (ha₂ : ∀ m : ℕ, bauerMuirR a r (m + 3) - r (m + 1) = A'.eval ((m + 2 : ℕ) : K))
    (hb₀ : b 0 * c / (bauerMuirR a r 1) ^ 2 = b₀')
    (hb₁ : ∀ m : ℕ, b (m + 1) = B'.eval ((m + 1 : ℕ) : K)) :
    bauerMuirCF a b r = polyCF2 a₀' a₁' A' b₀' B' := by
  rw [bauerMuirCF_of_const_d hc hd, polyCF2_def, seqCF_def]
  refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases n with _ | _ | m
    · exact ha₀
    · simpa using ha₁
    · change (if m + 2 = 0 then _ else if m + 2 = 1 then _ else _) =
        (if m + 2 = 0 then _ else if m + 2 = 1 then _ else A'.eval ((m + 2 : ℕ) : K))
      split_ifs <;> first | omega | exact ha₂ m
  · rcases n with _ | m
    · exact hb₀
    · change (if m + 1 = 0 then _ else b (m + 1)) =
        (if m + 1 = 0 then _ else B'.eval ((m + 1 : ℕ) : K))
      split_ifs <;> first | omega | exact hb₁ m

private lemma sum_Icc_one_zero (f : ℕ → ℝ) : (∑ j ∈ Finset.Icc 1 0, f j) = 0 := by simp

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (k + 1), f j) = (∑ j ∈ Finset.Icc 1 k, f j) + f (k + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

private lemma dens_ratio_lower_bound {q α β c : ℕ → ℝ}
    (hq0 : q 0 = 1) (hc_pos : ∀ j, 0 < c j) (hc0 : c 0 ≤ q 1)
    (hrec : ∀ j, q (j + 2) = α j * q (j + 1) - β j * q j)
    (hstep : ∀ j, c (j + 1) ≤ α j ∧ β j ≤ (α j - c (j + 1)) * c j) :
    ∀ j, 0 < q j ∧ c j * q j ≤ q (j + 1) := by
  intro j
  induction j with
  | zero =>
    rw [hq0, mul_one]
    exact ⟨zero_lt_one, hc0⟩
  | succ j ih =>
    obtain ⟨hqj, hcj⟩ := ih
    have hqj1 : 0 < q (j + 1) := lt_of_lt_of_le (mul_pos (hc_pos j) hqj) hcj
    refine ⟨hqj1, ?_⟩
    obtain ⟨hα, hβ⟩ := hstep j
    have hmul1 : ((α j - c (j + 1)) * c j) * q j ≤ (α j - c (j + 1)) * q (j + 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcj (sub_nonneg.mpr hα)
    have hmul2 : β j * q j ≤ ((α j - c (j + 1)) * c j) * q j :=
      mul_le_mul_of_nonneg_right hβ hqj.le
    rw [hrec j]
    linarith

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (hsq : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < (x - y) * (x + y) := mul_pos (by linarith) (by linarith)
  linarith [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring]

/-! ### 2. First ("Unpretty") `polyCF2` Family for Catalan's Constant -/

/-- The trivial continued fraction `[[0, 1, 8(n - 1)], [1, (2n - 1)^4]]` directly coming from
$G = \sum_{n \ge 1} (-1)^{n - 1} / (2n - 1)^2$. -/
noncomputable def catalanUnprettyCF0 : GenContFract ℝ :=
  polyCF2 0 1 (8 * (X - 1)) 1 ((2 * X - 1) ^ 4)

/-- Definitional unfolding of `catalanUnprettyCF0`. -/
theorem catalanUnprettyCF0_def :
    catalanUnprettyCF0 = polyCF2 0 1 (8 * (X - 1)) 1 ((2 * X - 1) ^ 4) := by rfl

/-- First Bauer–Muir iterate `[[1/6, 7/3, 24(n - 1)], [16/9, (2n - 1)^4]]` of
`catalanUnprettyCF0`. -/
noncomputable def catalanUnprettyCF1 : GenContFract ℝ :=
  polyCF2 (1 / 6) (7 / 3) (24 * (X - 1)) (16 / 9) ((2 * X - 1) ^ 4)

/-- Definitional unfolding of `catalanUnprettyCF1`. -/
theorem catalanUnprettyCF1_def :
    catalanUnprettyCF1 = polyCF2 (1 / 6) (7 / 3) (24 * (X - 1)) (16 / 9) ((2 * X - 1) ^ 4) := by
  rfl

/-- Second Bauer–Muir iterate `[[19/82, 145/41, 40(n - 1)], [4096/1681, (2n - 1)^4]]` of
`catalanUnprettyCF0`. -/
noncomputable def catalanUnprettyCF2 : GenContFract ℝ :=
  polyCF2 (19 / 82) (145 / 41) (40 * (X - 1)) (4096 / 1681) ((2 * X - 1) ^ 4)

/-- Definitional unfolding of `catalanUnprettyCF2`. -/
theorem catalanUnprettyCF2_def :
    catalanUnprettyCF2 =
      polyCF2 (19 / 82) (145 / 41) (40 * (X - 1)) (4096 / 1681) ((2 * X - 1) ^ 4) := by rfl

private lemma natDegree_two_X_sub_one_pow_four :
    ((2 * X - 1 : Polynomial ℝ) ^ 4).natDegree ≤ 4 := by
  have h1 : (2 * X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
  exact natDegree_pow_le.trans (by omega)

/-- `catalanUnprettyCF0` has polynomial bidegree at most `(1, 4)`. -/
theorem hasBidegreeAtMost_catalanUnprettyCF0 :
    HasBidegreeAtMost catalanUnprettyCF0 1 4 := by
  rw [catalanUnprettyCF0_def]
  exact hasBidegreeAtMost_polyCF2 0 1 1 (by compute_degree!) natDegree_two_X_sub_one_pow_four

/-- `catalanUnprettyCF1` has polynomial bidegree at most `(1, 4)`. -/
theorem hasBidegreeAtMost_catalanUnprettyCF1 :
    HasBidegreeAtMost catalanUnprettyCF1 1 4 := by
  rw [catalanUnprettyCF1_def]
  exact hasBidegreeAtMost_polyCF2 _ _ _ (by compute_degree!) natDegree_two_X_sub_one_pow_four

/-- `catalanUnprettyCF2` has polynomial bidegree at most `(1, 4)`. -/
theorem hasBidegreeAtMost_catalanUnprettyCF2 :
    HasBidegreeAtMost catalanUnprettyCF2 1 4 := by
  rw [catalanUnprettyCF2_def]
  exact hasBidegreeAtMost_polyCF2 _ _ _ (by compute_degree!) natDegree_two_X_sub_one_pow_four

private lemma polyCF2_pos_dens {a₀ a₁ c b₀ : ℝ} (ha₁ : 0 < a₁) (hc : 0 < c)
    (n : ℕ) : 0 < (polyCF2 a₀ a₁ (C c * (X - 1)) b₀ ((2 * X - 1) ^ 4)).dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [polyCF2_def, cohenCF_dens_zero]; exact zero_lt_one
    · rw [polyCF2_dens_one]; exact ha₁
    · rw [polyCF2_dens_add_two]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hm1 : 0 < ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hm2 : 0 < 2 * ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, eval_pow, eval_ofNat]
      positivity

/-- Bauer–Muir acceleration with $r(n) = 4n^2 - 12n + 13$ transforms `catalanUnprettyCF0` into
`catalanUnprettyCF1` with constant $d(n) = 64$. -/
theorem bauerMuirCF_catalanUnprettyCF0 :
    bauerMuirCF
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else if n = 1 then 1 else 8 * ((n : ℝ) - 1))
      (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else (2 * (n : ℝ) - 1) ^ 4)
      (fun n : ℕ ↦ 4 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 13) =
    catalanUnprettyCF1 := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 8 * ((n : ℝ) - 1)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (2 * (n : ℝ) - 1) ^ 4
  let r : ℕ → ℝ := fun n ↦ 4 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 13
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = 64 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : m + 1 + 1 ≠ 0 := by omega
    have h3 : m + 1 + 1 ≠ 1 := by omega
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, h1, h2, h3, ↓reduceIte]
    push_cast; ring
  rw [catalanUnprettyCF1_def]
  refine bauerMuirCF_eq_polyCF2_of_const_d (by norm_num) hd
    (by norm_num [bauerMuirR_def, a, b, r])
    (by norm_num [bauerMuirR_def, a, b, r]) (fun m ↦ ?_)
    (by norm_num [bauerMuirR_def, a, b, r]) (fun m ↦ by simp [b])
  have h1 : m + 3 ≠ 0 := by omega
  have h2 : m + 3 ≠ 1 := by omega
  simp only [bauerMuirR_def, a, r, h1, h2, ↓reduceIte, eval_mul, eval_ofNat, eval_sub, eval_X,
    eval_one]
  push_cast; ring

/-- Bauer–Muir acceleration with $r(n) = 4n^2 - 20n + 41$ transforms `catalanUnprettyCF1` into
`catalanUnprettyCF2` with constant $d(n) = 1024$. -/
theorem bauerMuirCF_catalanUnprettyCF1 :
    bauerMuirCF
      (fun n : ℕ ↦ if n = 0 then (1 / 6 : ℝ) else if n = 1 then 7 / 3 else 24 * ((n : ℝ) - 1))
      (fun n : ℕ ↦ if n = 0 then (16 / 9 : ℝ) else (2 * (n : ℝ) - 1) ^ 4)
      (fun n : ℕ ↦ 4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 41) =
    catalanUnprettyCF2 := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 6 else if n = 1 then 7 / 3 else 24 * ((n : ℝ) - 1)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 16 / 9 else (2 * (n : ℝ) - 1) ^ 4
  let r : ℕ → ℝ := fun n ↦ 4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 41
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = 1024 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : m + 1 + 1 ≠ 0 := by omega
    have h3 : m + 1 + 1 ≠ 1 := by omega
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, h1, h2, h3, ↓reduceIte]
    push_cast; ring
  rw [catalanUnprettyCF2_def]
  refine bauerMuirCF_eq_polyCF2_of_const_d (by norm_num) hd
    (by norm_num [bauerMuirR_def, a, b, r])
    (by norm_num [bauerMuirR_def, a, b, r]) (fun m ↦ ?_)
    (by norm_num [bauerMuirR_def, a, b, r]) (fun m ↦ by simp [b])
  have h1 : m + 3 ≠ 0 := by omega
  have h2 : m + 3 ≠ 1 := by omega
  simp only [bauerMuirR_def, a, r, h1, h2, ↓reduceIte, eval_mul, eval_ofNat, eval_sub, eval_X,
    eval_one]
  push_cast; ring

/-- The trivial continued fraction `catalanUnprettyCF0 = [[0, 1, 8(n - 1)], [1, (2n - 1)^4]]`
converges to Catalan's constant $G$. -/
theorem convergesTo_catalanUnprettyCF0 :
    ConvergesTo catalanUnprettyCF0 catalanConstant := by
  let P : Polynomial ℝ := (2 * X - 1) ^ 2
  have hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0 := fun n hn ↦ by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    dsimp [P]; simp only [eval_pow, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
    exact pow_ne_zero 2 (by linarith)
  have hproto := convergesTo_prototypical_polyCF2_alt hP
    (tendsto_sum_Icc_catalanConstant.congr fun N ↦ Finset.sum_congr rfl fun j _ ↦ by simp [P])
  have hP1 : P.eval 1 = 1 := by norm_num [P]
  have hA : P - P.comp (X - 1) = 8 * (X - 1) := by
    dsimp [P]; simp only [pow_comp, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp]; ring
  have hB : P ^ 2 = (2 * X - 1) ^ 4 := by dsimp [P]; ring
  rw [hP1, hA, hB, ← catalanUnprettyCF0_def] at hproto
  exact hproto

/-- The first Bauer–Muir iterate
`catalanUnprettyCF1 = [[1/6, 7/3, 24(n - 1)], [16/9, (2n - 1)^4]]` converges to Catalan's
constant $G$. -/
theorem convergesTo_catalanUnprettyCF1 :
    ConvergesTo catalanUnprettyCF1 catalanConstant := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 8 * ((n : ℝ) - 1)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (2 * (n : ℝ) - 1) ^ 4
  let r : ℕ → ℝ := fun n ↦ 4 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 13
  have hcf : cohenCF a b = catalanUnprettyCF0 := by
    rw [catalanUnprettyCF0_def, polyCF2_def]
    exact cohenCF_congr (fun n ↦ by rcases n with _ | _ | _ <;> simp [a])
      (fun n ↦ by rcases n with _ | _ <;> simp [b])
  have hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : m + 1 + 1 ≠ 0 := by omega
    have h3 : m + 1 + 1 ≠ 1 := by omega
    have hval : bauerMuirD a b r (m + 1) = 64 := by
      simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, h1, h2, h3, ↓reduceIte]
      push_cast; ring
    rw [hval]; norm_num
  rw [← bauerMuirCF_catalanUnprettyCF0]
  refine (hcf.symm ▸ convergesTo_catalanUnprettyCF0).bauerMuirCF_of_nonneg
    (by norm_num [bauerMuirR_def, a, r]) hd (Eventually.of_forall fun n ↦ ⟨?_, ?_⟩)
  · rw [hcf, catalanUnprettyCF0_def, ← map_ofNat C 8]
    exact polyCF2_pos_dens zero_lt_one (by norm_num) n
  · nlinarith [sq_nonneg (2 * ((n + 1 : ℕ) : ℝ) - 3)]

/-- The second Bauer–Muir iterate
`catalanUnprettyCF2 = [[19/82, 145/41, 40(n - 1)], [4096/1681, (2n - 1)^4]]` converges to
Catalan's constant $G$. -/
theorem convergesTo_catalanUnprettyCF2 :
    ConvergesTo catalanUnprettyCF2 catalanConstant := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 6 else if n = 1 then 7 / 3 else 24 * ((n : ℝ) - 1)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 16 / 9 else (2 * (n : ℝ) - 1) ^ 4
  let r : ℕ → ℝ := fun n ↦ 4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 41
  have hcf : cohenCF a b = catalanUnprettyCF1 := by
    rw [catalanUnprettyCF1_def, polyCF2_def]
    exact cohenCF_congr (fun n ↦ by rcases n with _ | _ | _ <;> simp [a])
      (fun n ↦ by rcases n with _ | _ <;> simp [b])
  have hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : m + 1 + 1 ≠ 0 := by omega
    have h3 : m + 1 + 1 ≠ 1 := by omega
    have hval : bauerMuirD a b r (m + 1) = 1024 := by
      simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, h1, h2, h3, ↓reduceIte]
      push_cast; ring
    rw [hval]; norm_num
  rw [← bauerMuirCF_catalanUnprettyCF1]
  refine (hcf.symm ▸ convergesTo_catalanUnprettyCF1).bauerMuirCF_of_nonneg
    (by norm_num [bauerMuirR_def, a, r]) hd (Eventually.of_forall fun n ↦ ⟨?_, ?_⟩)
  · rw [hcf, catalanUnprettyCF1_def, ← map_ofNat C 24]
    exact polyCF2_pos_dens (by norm_num) (by norm_num) n
  · nlinarith [sq_nonneg (2 * ((n + 1 : ℕ) : ℝ) - 5)]

/-! ### 3. Symmetric `polyCF` Family and Self-Contained Convergence Proof for $G$ -/

/-- The $k$-th polynomial continued fraction
$[[\sum_{1 \le j \le k} (-1)^{j - 1} / (2j - 1)^2,\, 8n^2 - 8n + 4k^2 + 3],\,
[(-1)^k / 2,\, -16n^4]]$ for Catalan's constant $G$. -/
noncomputable def catalanPrettyCF (k : ℕ) : GenContFract ℝ :=
  polyCF (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2)
    (8 * X ^ 2 - 8 * X + C (4 * (k : ℝ) ^ 2 + 3))
    ((-1 : ℝ) ^ k / 2) (-16 * X ^ 4)

/-- Definitional unfolding of `catalanPrettyCF`. -/
theorem catalanPrettyCF_def (k : ℕ) :
    catalanPrettyCF k =
      polyCF (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2)
        (8 * X ^ 2 - 8 * X + C (4 * (k : ℝ) ^ 2 + 3))
        ((-1 : ℝ) ^ k / 2) (-16 * X ^ 4) := by rfl

/-- `catalanPrettyCF k` has polynomial bidegree at most `(2, 4)`. -/
theorem hasBidegreeAtMost_catalanPrettyCF (k : ℕ) :
    HasBidegreeAtMost (catalanPrettyCF k) 2 4 := by
  rw [catalanPrettyCF_def]
  refine hasBidegreeAtMost_polyCF _ _ ?_ (by compute_degree!)
  exact (natDegree_add_le _ _).trans (max_le (by compute_degree!) (by rw [natDegree_C]; omega))

/-- Forward Bauer–Muir acceleration with
$r_+(n) = -4n^2 + (4k + 2)n - (2k + 1)^2 / 2$ transforms `catalanPrettyCF k` into
`catalanPrettyCF (k + 1)` with constant $d(n) = -(2k + 1)^4 / 4$. -/
theorem bauerMuirCF_catalanPrettyCF_forward (k : ℕ) :
    bauerMuirCF
      (fun n : ℕ ↦ if n = 0 then ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
        else 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + (4 * (k : ℝ) ^ 2 + 3))
      (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) ^ k / 2 else -16 * (n : ℝ) ^ 4)
      (fun n : ℕ ↦ -4 * (n : ℝ) ^ 2 + (4 * (k : ℝ) + 2) * (n : ℝ) - (2 * (k : ℝ) + 1) ^ 2 / 2) =
    catalanPrettyCF (k + 1) := by
  let w : ℝ := 2 * (k : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
    else 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + (4 * (k : ℝ) ^ 2 + 3)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ k / 2 else -16 * (n : ℝ) ^ 4
  let r : ℕ → ℝ := fun n ↦ -4 * (n : ℝ) ^ 2 + 2 * w * (n : ℝ) - w ^ 2 / 2
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hc_ne : -(w ^ 4) / 4 ≠ 0 := by
    have : 0 < w ^ 4 / 4 := by dsimp [w]; positivity
    linarith
  have hR1 : bauerMuirR a r 1 = w ^ 2 / 2 := by
    simp only [bauerMuirR_def, a, r, w, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = -(w ^ 4) / 4 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, w, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast; ring
  have hr_eq : (fun n : ℕ ↦
      -4 * (n : ℝ) ^ 2 + (4 * (k : ℝ) + 2) * (n : ℝ) - (2 * (k : ℝ) + 1) ^ 2 / 2) = r := by
    funext n; dsimp [r, w]; ring
  rw [hr_eq, catalanPrettyCF_def]
  refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [hR1, sum_Icc_one_succ, Nat.add_sub_cancel]
    simp only [a, b, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hw' : 2 * ((k : ℝ) + 1) - 1 = w := by dsimp [w]; ring
    rw [hw']
    field_simp [hw]
  · rw [hR1]
    simp only [bauerMuirR_def, a, b, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat, eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
      eval_C, Nat.cast_add]
    field_simp [hw]; dsimp [w]; ring
  · simp only [bauerMuirR_def, a, r, w, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]
    push_cast; ring
  · rw [hR1]
    simp only [b, ↓reduceIte, pow_succ]
    field_simp [hw]; ring
  · simp [b]

/-- Reverse Bauer–Muir transformation with
$r_-(n) = -4n^2 - (4k + 2)n - (2k + 1)^2 / 2$ transforms `catalanPrettyCF (k + 1)` back into
`catalanPrettyCF k` with constant $d(n) = -(2k + 1)^4 / 4$. -/
theorem bauerMuirCF_catalanPrettyCF_reverse (k : ℕ) :
    bauerMuirCF
      (fun n : ℕ ↦
        if n = 0 then ∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
        else 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + (4 * ((k + 1 : ℕ) : ℝ) ^ 2 + 3))
      (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) ^ (k + 1) / 2 else -16 * (n : ℝ) ^ 4)
      (fun n : ℕ ↦ -4 * (n : ℝ) ^ 2 - (4 * (k : ℝ) + 2) * (n : ℝ) - (2 * (k : ℝ) + 1) ^ 2 / 2) =
    catalanPrettyCF k := by
  let w : ℝ := 2 * (k : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
    else 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + (4 * ((k + 1 : ℕ) : ℝ) ^ 2 + 3)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ (k + 1) / 2 else -16 * (n : ℝ) ^ 4
  let r : ℕ → ℝ := fun n ↦ -4 * (n : ℝ) ^ 2 - 2 * w * (n : ℝ) - w ^ 2 / 2
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hc_ne : -(w ^ 4) / 4 ≠ 0 := by
    have : 0 < w ^ 4 / 4 := by dsimp [w]; positivity
    linarith
  have hR1 : bauerMuirR a r 1 = w ^ 2 / 2 := by
    simp only [bauerMuirR_def, a, r, w, one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.cast_add]; ring
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = -(w ^ 4) / 4 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, w, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast; ring
  have hr_eq : (fun n : ℕ ↦
      -4 * (n : ℝ) ^ 2 - (4 * (k : ℝ) + 2) * (n : ℝ) - (2 * (k : ℝ) + 1) ^ 2 / 2) = r := by
    funext n; dsimp [r, w]; ring
  rw [hr_eq, catalanPrettyCF_def]
  refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [hR1]
    simp only [a, b, ↓reduceIte, sum_Icc_one_succ, Nat.add_sub_cancel, pow_succ,
      Nat.cast_add, Nat.cast_one]
    have hw' : 2 * ((k : ℝ) + 1) - 1 = w := by dsimp [w]; ring
    rw [hw']
    field_simp [hw]; ring
  · rw [hR1]
    simp only [bauerMuirR_def, a, b, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat, eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
      eval_C, Nat.cast_add]
    field_simp [hw]; dsimp [w]; ring
  · simp only [bauerMuirR_def, a, r, w, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]
    push_cast; ring
  · rw [hR1]
    simp only [b, ↓reduceIte, pow_succ]
    field_simp [hw]; ring
  · simp [b]

private noncomputable def catalanC1 (j : ℕ) : ℝ := 4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2

private lemma catalanPrettyCF_dens_step_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ j : ℕ, 0 < (catalanPrettyCF k).dens j ∧
      catalanC1 j * (catalanPrettyCF k).dens j ≤ (catalanPrettyCF k).dens (j + 1) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  refine dens_ratio_lower_bound
    (α := fun j ↦ 8 * ((j + 2 : ℕ) : ℝ) ^ 2 - 8 * ((j + 2 : ℕ) : ℝ) + (4 * (k : ℝ) ^ 2 + 3))
    (β := fun j ↦ 16 * ((j + 1 : ℕ) : ℝ) ^ 4)
    (by rw [catalanPrettyCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun j ↦ by dsimp [catalanC1]; positivity)
    (by rw [catalanPrettyCF_def, polyCF_dens_one]; dsimp [catalanC1]; simp; nlinarith)
    (fun j ↦ by
      rw [catalanPrettyCF_def, polyCF_dens_add_two]
      simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C, eval_neg]
      ring)
    (fun j ↦ ?_)
  have hk4 : 7 ≤ 4 * (k : ℝ) ^ 2 + 3 := by nlinarith
  have hgap : 4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2 ≤
      8 * ((j + 2 : ℕ) : ℝ) ^ 2 - 8 * ((j + 2 : ℕ) : ℝ) + (4 * (k : ℝ) ^ 2 + 3) -
        catalanC1 (j + 1) := by
    dsimp [catalanC1]; push_cast; linarith
  refine ⟨by linarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j], ?_⟩
  have hc_nn : 0 ≤ catalanC1 j := by dsimp [catalanC1]; positivity
  have hmul := mul_le_mul_of_nonneg_right hgap hc_nn
  have hid : (4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) * catalanC1 j -
      16 * ((j + 1 : ℕ) : ℝ) ^ 4 = 1 / 4 := by dsimp [catalanC1]; push_cast; ring
  linarith

private lemma catalanPrettyCF_zero_dens_pos : ∀ j : ℕ, 0 < (catalanPrettyCF 0).dens j := by
  intro j
  refine (dens_ratio_lower_bound
    (c := fun m ↦ 4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 11 / 4)
    (α := fun m ↦ 8 * ((m + 2 : ℕ) : ℝ) ^ 2 - 8 * ((m + 2 : ℕ) : ℝ) +
      (4 * ((0 : ℕ) : ℝ) ^ 2 + 3))
    (β := fun m ↦ 16 * ((m + 1 : ℕ) : ℝ) ^ 4)
    (by rw [catalanPrettyCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun m ↦ by positivity)
    (by rw [catalanPrettyCF_def, polyCF_dens_one]; simp; norm_num)
    (fun m ↦ by
      rw [catalanPrettyCF_def, polyCF_dens_add_two]
      simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C, eval_neg]
      ring)
    (fun m ↦ ⟨by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m], ?_⟩) j).1
  push_cast
  have hid : (8 * ((m : ℝ) + 2) ^ 2 - 8 * ((m : ℝ) + 2) + (4 * (0 : ℝ) ^ 2 + 3) -
        (4 * ((m : ℝ) + 1) ^ 2 + 6 * ((m : ℝ) + 1) + 11 / 4)) *
      (4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 11 / 4) - 16 * ((m : ℝ) + 1) ^ 4 =
      (m : ℝ) + 19 / 16 := by ring
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Every denominator continuant of `catalanPrettyCF k` is strictly positive for all
$k, n \in \mathbb{N}$. -/
theorem catalanPrettyCF_dens_pos (k n : ℕ) : 0 < (catalanPrettyCF k).dens n := by
  rcases k with _ | k
  · exact catalanPrettyCF_zero_dens_pos n
  · exact (catalanPrettyCF_dens_step_of_pos (by omega) n).1

private lemma catalanC1_sq_step (j : ℕ) :
    16 * ((j : ℝ) + 1) ^ 4 * ((j : ℝ) + 2) ≤ (catalanC1 j) ^ 2 * ((j : ℝ) + 1) := by
  have hid : (catalanC1 j) ^ 2 * ((j : ℝ) + 1) - 16 * ((j : ℝ) + 1) ^ 4 * ((j : ℝ) + 2) =
      8 * (j : ℝ) ^ 3 + 26 * (j : ℝ) ^ 2 + (113 / 4) * (j : ℝ) + 41 / 4 := by
    dsimp [catalanC1]; ring
  have hpos : 0 ≤ 8 * (j : ℝ) ^ 3 + 26 * (j : ℝ) ^ 2 + (113 / 4) * (j : ℝ) + 41 / 4 := by
    positivity
  linarith

private lemma catalanPrettyCF_dens_sq_ge {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1) ≤
      ((catalanPrettyCF k).dens n) ^ 2 := by
  induction n with
  | zero =>
    rw [catalanPrettyCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero]
    norm_num
  | succ n ih =>
    have hstep := (catalanPrettyCF_dens_step_of_pos hk n).2
    have hq_pos := (catalanPrettyCF_dens_step_of_pos hk n).1
    have hc_pos : 0 < catalanC1 n := by dsimp [catalanC1]; positivity
    have hsq1 : (catalanC1 n) ^ 2 * ((catalanPrettyCF k).dens n) ^ 2 ≤
        ((catalanPrettyCF k).dens (n + 1)) ^ 2 := by
      have hmul := mul_le_mul hstep hstep (by positivity)
        (catalanPrettyCF_dens_pos k (n + 1)).le
      linarith [show (catalanC1 n * (catalanPrettyCF k).dens n) *
          (catalanC1 n * (catalanPrettyCF k).dens n) =
          (catalanC1 n) ^ 2 * ((catalanPrettyCF k).dens n) ^ 2 by ring,
        show (catalanPrettyCF k).dens (n + 1) * (catalanPrettyCF k).dens (n + 1) =
          ((catalanPrettyCF k).dens (n + 1)) ^ 2 by ring]
    have hsq2 : (catalanC1 n) ^ 2 * ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1)) ≤
        (catalanC1 n) ^ 2 * ((catalanPrettyCF k).dens n) ^ 2 :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    have hsq3 : (16 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 4 * (((n + 1 : ℕ) : ℝ) + 1) ≤
        (catalanC1 n) ^ 2 * ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1)) := by
      rw [Nat.factorial_succ, pow_succ]
      have hmul := mul_le_mul_of_nonneg_left (catalanC1_sq_step n)
        (by positivity : 0 ≤ (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4)
      push_cast at hmul ⊢
      linarith [show (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 *
          (16 * ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 2)) =
          (16 : ℝ) ^ n * 16 * (((n : ℝ) + 1) * (n.factorial : ℝ)) ^ 4 * ((n : ℝ) + 1 + 1) by ring,
        show (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((catalanC1 n) ^ 2 * ((n : ℝ) + 1)) =
          (catalanC1 n) ^ 2 * ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1)) by ring]
    exact hsq3.trans (hsq2.trans hsq1)

private lemma catalanPrettyCF_dens_sq_ge_scaled {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
        ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4 * ((m : ℝ) + 2)) ≤
      ((catalanPrettyCF k).dens (m + 1)) ^ 2 := by
  induction m with
  | zero =>
    rw [catalanPrettyCF_def, polyCF_dens_one]
    simp; ring_nf; exact le_rfl
  | succ m ih =>
    have hstep := (catalanPrettyCF_dens_step_of_pos hk (m + 1)).2
    have hsq1 : (catalanC1 (m + 1)) ^ 2 * ((catalanPrettyCF k).dens (m + 1)) ^ 2 ≤
        ((catalanPrettyCF k).dens (m + 2)) ^ 2 := by
      have hmul := mul_le_mul hstep hstep
        (mul_nonneg (by dsimp [catalanC1]; positivity) (catalanPrettyCF_dens_pos k (m + 1)).le)
        (catalanPrettyCF_dens_pos k (m + 2)).le
      linarith [show (catalanC1 (m + 1) * (catalanPrettyCF k).dens (m + 1)) *
          (catalanC1 (m + 1) * (catalanPrettyCF k).dens (m + 1)) =
          (catalanC1 (m + 1)) ^ 2 * ((catalanPrettyCF k).dens (m + 1)) ^ 2 by ring,
        show (catalanPrettyCF k).dens (m + 2) * (catalanPrettyCF k).dens (m + 2) =
          ((catalanPrettyCF k).dens (m + 2)) ^ 2 by ring]
    have hsq2 := mul_le_mul_of_nonneg_left ih (sq_nonneg (catalanC1 (m + 1)))
    have hsq3 : ((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
          ((16 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) ^ 4 * (((m + 1 : ℕ) : ℝ) + 2)) ≤
        (catalanC1 (m + 1)) ^ 2 * (((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
          ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4 * ((m : ℝ) + 2))) := by
      rw [Nat.factorial_succ (m + 1), pow_succ (16 : ℝ) (m + 1)]
      have hc := catalanC1_sq_step (m + 1)
      have hscale : 0 ≤ ((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
          ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hc hscale
      push_cast at hc hmul ⊢
      linarith [show ((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
          ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4) *
          (16 * ((m : ℝ) + 1 + 1) ^ 4 * ((m : ℝ) + 1 + 2)) =
          ((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
          ((16 : ℝ) ^ (m + 1) * 16 * (((m : ℝ) + 1 + 1) * ((m + 1).factorial : ℝ)) ^ 4 *
            ((m : ℝ) + 1 + 2)) by ring,
        show ((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
          ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4) *
          ((catalanC1 (m + 1)) ^ 2 * ((m : ℝ) + 1 + 1)) =
          (catalanC1 (m + 1)) ^ 2 * (((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 32) *
            ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4 * ((m : ℝ) + 2))) by ring]
    exact hsq3.trans (hsq2.trans hsq1)

private lemma catalanPrettyCF_adj_dens_prod_ge {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ((4 * (k : ℝ) ^ 2 + 3) ^ 2 / 8) * (((m : ℝ) + 2) * ((m : ℝ) + 3)) *
        ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4) ≤
      (catalanPrettyCF k).dens (m + 1) * (catalanPrettyCF k).dens (m + 2) := by
  set W : ℝ := 4 * (k : ℝ) ^ 2 + 3
  set F : ℝ := (16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4
  have h1 := catalanPrettyCF_dens_sq_ge_scaled hk m
  have h2 := catalanPrettyCF_dens_sq_ge_scaled hk (m + 1)
  have h2' : (W ^ 2 / 32) * ((16 * ((m : ℝ) + 2) ^ 4 * F) * ((m : ℝ) + 3)) ≤
      ((catalanPrettyCF k).dens (m + 2)) ^ 2 := by
    have heq : (16 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) ^ 4 * (((m + 1 : ℕ) : ℝ) + 2) =
        (16 * ((m : ℝ) + 2) ^ 4 * F) * ((m : ℝ) + 3) := by
      dsimp [F]; rw [Nat.factorial_succ (m + 1), pow_succ (16 : ℝ) (m + 1)]; push_cast; ring
    rwa [heq] at h2
  refine le_of_sq_le_sq_nonneg
    (mul_pos (catalanPrettyCF_dens_pos k (m + 1)) (catalanPrettyCF_dens_pos k (m + 2))).le ?_
  have hmul := mul_le_mul h1 h2' (by positivity) (sq_nonneg _)
  have hpoly : ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) ^ 2 ≤
      ((m : ℝ) + 2) ^ 5 * ((m : ℝ) + 3) := by
    have hdiff : ((m : ℝ) + 2) ^ 5 * ((m : ℝ) + 3) -
        ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) ^ 2 =
        ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) *
          ((m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 11 * (m : ℝ) + 5) := by ring
    have hpos : 0 ≤ ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) *
        ((m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 11 * (m : ℝ) + 5) := by positivity
    linarith
  have hscale := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ (W ^ 4 / 64) * F ^ 2)
  linarith [show ((W ^ 2 / 8) * (((m : ℝ) + 2) * ((m : ℝ) + 3)) * F) ^ 2 =
      (W ^ 4 / 64) * F ^ 2 * (((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) ^ 2) by ring,
    show ((W ^ 2 / 32) * (F * ((m : ℝ) + 2))) *
        ((W ^ 2 / 32) * ((16 * ((m : ℝ) + 2) ^ 4 * F) * ((m : ℝ) + 3))) =
      (W ^ 4 / 64) * F ^ 2 * (((m : ℝ) + 2) ^ 5 * ((m : ℝ) + 3)) by ring,
    show ((catalanPrettyCF k).dens (m + 1)) ^ 2 * ((catalanPrettyCF k).dens (m + 2)) ^ 2 =
      ((catalanPrettyCF k).dens (m + 1) * (catalanPrettyCF k).dens (m + 2)) ^ 2 by ring]

private lemma catalanPrettyCF_convs_succ_sub_abs (k n : ℕ) :
    |(catalanPrettyCF k).convs (n + 1) - (catalanPrettyCF k).convs n| =
      ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) /
        (2 * ((catalanPrettyCF k).dens n * (catalanPrettyCF k).dens (n + 1))) := by
  let a : ℕ → ℝ := fun m ↦
    if m = 0 then ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
    else 8 * (m : ℝ) ^ 2 - 8 * (m : ℝ) + (4 * (k : ℝ) ^ 2 + 3)
  let b : ℕ → ℝ := fun m ↦ if m = 0 then (-1 : ℝ) ^ k / 2 else -16 * (m : ℝ) ^ 4
  have hcf : catalanPrettyCF k = cohenCF a b := by
    rw [catalanPrettyCF_def, polyCF_def, seqCF_def]
    exact cohenCF_congr (fun m ↦ by rcases m with _ | _ <;> simp [a])
      (fun m ↦ by rcases m with _ | _ <;> simp [b])
  have hb_prod : (∏ i ∈ Finset.range (n + 1), b i) =
      ((-1 : ℝ) ^ k / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 := by
    induction n with
    | zero => simp [b]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ]
      push_cast; ring
  have hd0 := catalanPrettyCF_dens_pos k n
  have hd1 := catalanPrettyCF_dens_pos k (n + 1)
  rw [hcf, cohenCF_convs_succ_sub_convs a b (by rw [← hcf]; exact hd0.ne')
    (by rw [← hcf]; exact hd1.ne'), ← hcf, hb_prod, abs_div,
    abs_of_pos (mul_pos hd0 hd1)]
  have hnum : |(-1 : ℝ) ^ n *
      (((-1 : ℝ) ^ k / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4)| =
      ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) / 2 := by
    have hrew : (-1 : ℝ) ^ n *
        (((-1 : ℝ) ^ k / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) =
        (-1 : ℝ) ^ k * (-1 : ℝ) ^ n * (-1 : ℝ) ^ n *
          (((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) / 2) := by ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
      abs_of_pos (by positivity)]
    ring
  rw [hnum, div_div, mul_comm 2 _]

private lemma exists_convergesTo_catalanPrettyCF_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ L : ℝ, ConvergesTo (catalanPrettyCF k) L ∧
      |L - ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2| ≤
        1 / (4 * (k : ℝ) ^ 2 + 3) := by
  let S_k : ℝ := ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
  let W : ℝ := 4 * (k : ℝ) ^ 2 + 3
  let d : ℕ → ℝ := fun n ↦ (catalanPrettyCF k).convs (n + 1) - (catalanPrettyCF k).convs n
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hW_ge : 7 ≤ W := by dsimp [W]; nlinarith
  have hW_pos : 0 < W := by linarith
  have hd0_le : |d 0| ≤ 1 / (2 * W) := by
    dsimp [d]
    rw [catalanPrettyCF_convs_succ_sub_abs k 0, catalanPrettyCF_def, polyCF_dens_one]
    have hq0 : (catalanPrettyCF k).dens 0 = 1 := by
      rw [catalanPrettyCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero]
    rw [← catalanPrettyCF_def, hq0]
    simp [W]
  have hd_succ_le : ∀ m : ℕ,
      |d (m + 1)| ≤ (4 / W ^ 2) * (1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3)) := fun m ↦ by
    dsimp [d]
    rw [catalanPrettyCF_convs_succ_sub_abs k (m + 1)]
    have hadj := catalanPrettyCF_adj_dens_prod_ge hk m
    have hF_pos : 0 < (16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4 := by positivity
    have hden_lb : 2 * ((W ^ 2 / 8) * (((m : ℝ) + 2) * ((m : ℝ) + 3)) *
        ((16 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 4)) ≤
        2 * ((catalanPrettyCF k).dens (m + 1) * (catalanPrettyCF k).dens (m + 2)) :=
      mul_le_mul_of_nonneg_left hadj zero_le_two
    refine (div_le_div_of_nonneg_left hF_pos.le (by positivity) hden_lb).trans_eq ?_
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hW_pos.ne', hF_pos.ne', hm2, hm3]; ring
  have hsum_d : Summable d := by
    have hmaj : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    rw [Real.norm_eq_abs]
    rcases n with _ | m
    · refine hd0_le.trans ?_
      simp only [zero_add, Nat.cast_one, one_pow, div_one]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · refine (hd_succ_le m).trans ?_
      have hm2 : 0 < (m : ℝ) + 2 := by positivity
      have hm3 : 0 < (m : ℝ) + 3 := by positivity
      have hdiff_eq : 1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3) =
          1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by field_simp [hm2.ne', hm3.ne']; ring
      rw [hdiff_eq]
      have h4W : 4 / W ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      have hden_le : ((m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hfrac_le : 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) ≤
          1 / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hden_le
      have hfrac_nn : 0 ≤ 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by positivity
      nlinarith
  have hconvs_eq : ∀ N : ℕ,
      (catalanPrettyCF k).convs N = S_k + ∑ n ∈ Finset.range N, d n := fun N ↦ by
    let a : ℕ → ℝ := fun m ↦
      if m = 0 then S_k else 8 * (m : ℝ) ^ 2 - 8 * (m : ℝ) + (4 * (k : ℝ) ^ 2 + 3)
    let b : ℕ → ℝ := fun m ↦ if m = 0 then (-1 : ℝ) ^ k / 2 else -16 * (m : ℝ) ^ 4
    have hcf : catalanPrettyCF k = cohenCF a b := by
      rw [catalanPrettyCF_def, polyCF_def, seqCF_def]
      exact cohenCF_congr (fun m ↦ by rcases m with _ | _ <;> simp [a, S_k])
        (fun m ↦ by rcases m with _ | _ <;> simp [b])
    have h := cohenCF_convs_eq_add_sum_range a b N
    simp only [← hcf, a, ↓reduceIte] at h
    exact h
  let L : ℝ := S_k + ∑' n : ℕ, d n
  have hconv : ConvergesTo (catalanPrettyCF k) L := by
    rw [convergesTo_iff]
    exact (tendsto_const_nhds.add hsum_d.hasSum.tendsto_sum_nat).congr fun N ↦ (hconvs_eq N).symm
  refine ⟨L, hconv, ?_⟩
  have htele : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3))) =
        1 / 2 - 1 / ((M : ℝ) + 2) := fun M ↦ by
    induction M with
    | zero => norm_num
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hpartial_le : ∀ N : ℕ, |(catalanPrettyCF k).convs N - S_k| ≤ 1 / W := fun N ↦ by
    rw [hconvs_eq N, add_sub_cancel_left]
    rcases N with _ | M
    · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]; positivity
    · rw [Finset.sum_range_succ' d M]
      calc
        |(∑ m ∈ Finset.range M, d (m + 1)) + d 0|
          ≤ |d 0| + |∑ m ∈ Finset.range M, d (m + 1)| := by
            rw [add_comm]; exact abs_add_le _ _
        _ ≤ |d 0| + ∑ m ∈ Finset.range M, |d (m + 1)| :=
            add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
        _ ≤ 1 / (2 * W) + ∑ m ∈ Finset.range M,
              (4 / W ^ 2) * (1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3)) :=
            add_le_add hd0_le (Finset.sum_le_sum fun m _ ↦ hd_succ_le m)
        _ = 1 / (2 * W) + (4 / W ^ 2) * (1 / 2 - 1 / ((M : ℝ) + 2)) := by
            rw [← Finset.mul_sum, htele M]
        _ ≤ 1 / (2 * W) + (4 / W ^ 2) * (1 / 2) := by
            have : 0 ≤ (4 / W ^ 2) * (1 / ((M : ℝ) + 2)) := by positivity
            linarith
        _ ≤ 1 / W := by
            have h1 : (4 / W ^ 2) * (1 / 2) = 2 / W ^ 2 := by ring
            have h2 : 1 / (2 * W) + 1 / (2 * W) = 1 / W := by field_simp [hW_pos.ne']; ring
            have hW_inv : 2 / W ^ 2 ≤ 1 / (2 * W) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            linarith
  exact le_of_tendsto
    ((continuous_abs.tendsto _).comp ((convergesTo_iff.mp hconv).sub tendsto_const_nhds))
    (Eventually.of_forall hpartial_le)

private lemma catalanPrettyCF_limit_eq_succ {k : ℕ} (hk : 1 ≤ k) {L : ℝ}
    (hL : ConvergesTo (catalanPrettyCF k) L) :
    ConvergesTo (catalanPrettyCF (k + 1)) L := by
  let w : ℝ := 2 * (k : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
    else 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + (4 * (k : ℝ) ^ 2 + 3)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ k / 2 else -16 * (n : ℝ) ^ 4
  let r : ℕ → ℝ := fun n ↦ -4 * (n : ℝ) ^ 2 + (4 * (k : ℝ) + 2) * (n : ℝ) - w ^ 2 / 2
  have hcf : cohenCF a b = catalanPrettyCF k := by
    rw [catalanPrettyCF_def, polyCF_def, seqCF_def]
    exact cohenCF_congr (fun n ↦ by rcases n with _ | _ <;> simp [a])
      (fun n ↦ by rcases n with _ | _ <;> simp [b])
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hR1_eq : bauerMuirR a r 1 = w ^ 2 / 2 := by
    simp only [bauerMuirR_def, a, r, w, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
  have hR1_pos : 0 < bauerMuirR a r 1 := by rw [hR1_eq]; positivity
  have hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hval : bauerMuirD a b r (j + 1) = -(w ^ 4) / 4 := by
      simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, w, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      push_cast; ring
    rw [hval]
    have : 0 < w ^ 4 / 4 := by positivity
    linarith
  have hb_prod : ∀ n : ℕ, (∏ i ∈ Finset.range (n + 1), b i) =
      ((-1 : ℝ) ^ k / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 := fun n ↦ by
    induction n with
    | zero => simp [b]
    | succ n ihn =>
      rw [Finset.prod_range_succ, ihn, Nat.factorial_succ]
      simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ]
      push_cast; ring
  have hBM := bauerMuirCF_catalanPrettyCF_forward k
  change bauerMuirCF a b r = catalanPrettyCF (k + 1) at hBM
  rw [← hBM]
  refine (convergesTo_bauerMuirCF_iff_of_det_tendsto_zero hR1_pos.ne' hd ?_ ?_).mpr
    (hcf.symm ▸ hL)
  · exact Eventually.of_forall fun n ↦
      ⟨by rw [hcf]; exact (catalanPrettyCF_dens_pos k n).ne',
       by rw [hBM]; exact (catalanPrettyCF_dens_pos (k + 1) n).ne'⟩
  · have htend0 : Tendsto (fun n : ℕ ↦ (1 / (2 * bauerMuirR a r 1)) / ((n : ℝ) + 1))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend0)
    rw [sub_zero, Real.norm_eq_abs, hcf, hBM, hb_prod n, abs_div]
    have hF_pos : 0 < (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 := by positivity
    have hnum : |(-1 : ℝ) ^ n *
        (((-1 : ℝ) ^ k / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4)| =
        ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) / 2 := by
      have hrew : (-1 : ℝ) ^ n *
          (((-1 : ℝ) ^ k / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) =
          (-1 : ℝ) ^ k * (-1 : ℝ) ^ n * (-1 : ℝ) ^ n *
            (((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) / 2) := by ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
        abs_of_pos (by positivity)]
      ring
    have hq0 := catalanPrettyCF_dens_pos k n
    have hq1 := catalanPrettyCF_dens_pos (k + 1) n
    rw [hnum, abs_of_pos (mul_pos (mul_pos hR1_pos hq0) hq1)]
    have hprod_ge : (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1) ≤
        (catalanPrettyCF k).dens n * (catalanPrettyCF (k + 1)).dens n := by
      refine le_of_sq_le_sq_nonneg (mul_pos hq0 hq1).le ?_
      have hmul := mul_le_mul (catalanPrettyCF_dens_sq_ge hk n)
        (catalanPrettyCF_dens_sq_ge (by omega : 1 ≤ k + 1) n) (by positivity) (sq_nonneg _)
      linarith [show ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1)) *
          ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1)) =
          ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1)) ^ 2 by ring,
        show ((catalanPrettyCF k).dens n) ^ 2 * ((catalanPrettyCF (k + 1)).dens n) ^ 2 =
          ((catalanPrettyCF k).dens n * (catalanPrettyCF (k + 1)).dens n) ^ 2 by ring]
    have hden_lb : bauerMuirR a r 1 *
          ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * ((n : ℝ) + 1)) ≤
        bauerMuirR a r 1 * (catalanPrettyCF k).dens n * (catalanPrettyCF (k + 1)).dens n := by
      have := mul_le_mul_of_nonneg_left hprod_ge hR1_pos.le
      linarith [show bauerMuirR a r 1 *
          ((catalanPrettyCF k).dens n * (catalanPrettyCF (k + 1)).dens n) =
          bauerMuirR a r 1 * (catalanPrettyCF k).dens n *
            (catalanPrettyCF (k + 1)).dens n by ring]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb).trans_eq ?_
    field_simp [hR1_pos.ne', hF_pos.ne']

private lemma convergesTo_catalanPrettyCF_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ConvergesTo (catalanPrettyCF k) catalanConstant := by
  have hex : ∀ m : ℕ, ∃ L : ℝ, ConvergesTo (catalanPrettyCF (m + 1)) L ∧
      |L - ∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2| ≤
        1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 + 3) :=
    fun m ↦ exists_convergesTo_catalanPrettyCF_of_pos (by omega)
  choose L hconv hdiff using hex
  have hconst : ∀ m : ℕ, L m = L 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (hconv (m + 1)).unique (ih ▸ catalanPrettyCF_limit_eq_succ (by omega) (hconv m))
  have hsub0 : Tendsto
      (fun m : ℕ ↦ L 0 - ∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2)
      atTop (nhds 0) := by
    have hrhs0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hrhs0)
    rw [sub_zero, Real.norm_eq_abs, ← hconst m]
    refine (hdiff m).trans (one_div_le_one_div_of_le (by positivity) ?_)
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hS : Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2)
      atTop (nhds catalanConstant) :=
    tendsto_sum_Icc_catalanConstant.comp (tendsto_add_atTop_nat 1)
  have hL0_lim : Tendsto (fun _ : ℕ ↦ L 0) atTop (nhds catalanConstant) := by
    simpa only [zero_add] using (hsub0.add hS).congr fun m ↦ by abel
  have hL0_eq : L 0 = catalanConstant := tendsto_nhds_unique tendsto_const_nhds hL0_lim
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← hL0_eq, ← hconst m]
  exact hconv m

private lemma convergesTo_catalanPrettyCF_zero_aux :
    ConvergesTo (catalanPrettyCF 0) catalanConstant := by
  let a₀ : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc (1 : ℕ) 0, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
    else 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + (4 * ((0 : ℕ) : ℝ) ^ 2 + 3)
  let b₀ : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ 0 / 2 else -16 * (n : ℝ) ^ 4
  let r_fwd : ℕ → ℝ := fun n ↦
    -4 * (n : ℝ) ^ 2 + (4 * ((0 : ℕ) : ℝ) + 2) * (n : ℝ) - (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 / 2
  let a₁ : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc (1 : ℕ) 1, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2
    else 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + (4 * ((1 : ℕ) : ℝ) ^ 2 + 3)
  let b₁ : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ 1 / 2 else -16 * (n : ℝ) ^ 4
  let r_rev : ℕ → ℝ := fun n ↦
    -4 * (n : ℝ) ^ 2 - (4 * ((0 : ℕ) : ℝ) + 2) * (n : ℝ) - (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 / 2
  have hcf0 : cohenCF a₀ b₀ = catalanPrettyCF 0 := by
    rw [catalanPrettyCF_def, polyCF_def, seqCF_def]
    exact cohenCF_congr (fun n ↦ by rcases n with _ | _ <;> simp [a₀])
      (fun n ↦ by rcases n with _ | _ <;> simp [b₀])
  have hcf1 : cohenCF a₁ b₁ = catalanPrettyCF 1 := by
    rw [catalanPrettyCF_def, polyCF_def, seqCF_def]
    exact cohenCF_congr (fun n ↦ by rcases n with _ | _ <;> simp [a₁])
      (fun n ↦ by rcases n with _ | _ <;> simp [b₁])
  have hBM_fwd : bauerMuirCF a₀ b₀ r_fwd = catalanPrettyCF 1 :=
    bauerMuirCF_catalanPrettyCF_forward 0
  have hBM_rev : bauerMuirCF a₁ b₁ r_rev = catalanPrettyCF 0 :=
    bauerMuirCF_catalanPrettyCF_reverse 0
  have hR_fwd : bauerMuirR a₀ r_fwd 1 = 1 / 2 := by norm_num [bauerMuirR_def, a₀, r_fwd]
  have hR_rev : bauerMuirR a₁ r_rev 1 = 1 / 2 := by norm_num [bauerMuirR_def, a₁, r_rev]
  have hd_fwd : ∀ n ≥ 1, bauerMuirD a₀ b₀ r_fwd n ≠ 0 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hval : bauerMuirD a₀ b₀ r_fwd (j + 1) = -1 / 4 := by
      simp only [bauerMuirD_def, bauerMuirR_def, a₀, b₀, r_fwd, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      push_cast; ring
    rw [hval]; norm_num
  have hd_rev : ∀ n ≥ 1, bauerMuirD a₁ b₁ r_rev n ≠ 0 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hval : bauerMuirD a₁ b₁ r_rev (j + 1) = -1 / 4 := by
      simp only [bauerMuirD_def, bauerMuirR_def, a₁, b₁, r_rev, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      push_cast; ring
    rw [hval]; norm_num
  have hq0_succ : ∀ j : ℕ, (catalanPrettyCF 0).dens (j + 1) =
      (4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) * (catalanPrettyCF 0).dens j +
        (1 / 2) * (catalanPrettyCF 1).dens j := fun j ↦ by
    have h := bauerMuirCF_dens (by rw [hR_fwd]; norm_num) hd_fwd j
    rw [hBM_fwd, hcf0, hR_fwd] at h
    have hrj : r_fwd (j + 1) = -(4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) := by
      dsimp [r_fwd]; push_cast; ring
    rw [hrj] at h
    linarith
  have hq1_succ : ∀ j : ℕ, (catalanPrettyCF 1).dens (j + 1) =
      (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) * (catalanPrettyCF 1).dens j +
        (1 / 2) * (catalanPrettyCF 0).dens j := fun j ↦ by
    have h := bauerMuirCF_dens (by rw [hR_rev]; norm_num) hd_rev j
    rw [hBM_rev, hcf1, hR_rev] at h
    have hrj : r_rev (j + 1) = -(4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) := by
      dsimp [r_rev]; push_cast; ring
    rw [hrj] at h
    linarith
  let X_seq : ℕ → ℝ := fun n ↦
    ((catalanPrettyCF 0).dens n * (catalanPrettyCF 1).dens n) /
      ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4)
  have hX_step : ∀ j : ℕ, X_seq j + 1 / (8 * ((j : ℝ) + 1)) ≤ X_seq (j + 1) := fun j ↦ by
    have hmul : 16 * ((j : ℝ) + 1) ^ 4 *
          ((catalanPrettyCF 0).dens j * (catalanPrettyCF 1).dens j) +
        2 * ((j : ℝ) + 1) ^ 3 * ((16 : ℝ) ^ j * (j.factorial : ℝ) ^ 4) ≤
        (catalanPrettyCF 0).dens (j + 1) * (catalanPrettyCF 1).dens (j + 1) := by
      rw [hq0_succ j, hq1_succ j]
      have hq1_sq := catalanPrettyCF_dens_sq_ge (le_rfl : 1 ≤ 1) j
      have hq0_pos := catalanPrettyCF_dens_pos 0 j
      have hq1_pos := catalanPrettyCF_dens_pos 1 j
      have hA_nonneg : 0 ≤ (1 / 2) * (4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) *
          ((catalanPrettyCF 0).dens j) ^ 2 := by positivity
      have hB_ge' : 2 * ((j : ℝ) + 1) ^ 2 ≤
          (1 / 2) * (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hB_term : 2 * ((j : ℝ) + 1) ^ 3 * ((16 : ℝ) ^ j * (j.factorial : ℝ) ^ 4) ≤
          (1 / 2) * (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) *
            ((catalanPrettyCF 1).dens j) ^ 2 := by
        have hm1 := mul_le_mul hB_ge' hq1_sq (by positivity)
          (by positivity : 0 ≤ (1 / 2) * (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2))
        linarith [show (2 * ((j : ℝ) + 1) ^ 2) *
            ((16 : ℝ) ^ j * (j.factorial : ℝ) ^ 4 * ((j : ℝ) + 1)) =
            2 * ((j : ℝ) + 1) ^ 3 * ((16 : ℝ) ^ j * (j.factorial : ℝ) ^ 4) by ring]
      have hcross : 16 * ((j : ℝ) + 1) ^ 4 *
          ((catalanPrettyCF 0).dens j * (catalanPrettyCF 1).dens j) ≤
          ((4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) *
              (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) + 1 / 4) *
            ((catalanPrettyCF 0).dens j * (catalanPrettyCF 1).dens j) := by
        have hid : (4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) *
            (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) + 1 / 4 =
            16 * ((j : ℝ) + 1) ^ 4 + 1 / 2 := by ring
        rw [hid]
        nlinarith [mul_pos hq0_pos hq1_pos]
      have hexp : ((4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) * (catalanPrettyCF 0).dens j +
            (1 / 2) * (catalanPrettyCF 1).dens j) *
          ((4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) * (catalanPrettyCF 1).dens j +
            (1 / 2) * (catalanPrettyCF 0).dens j) =
          ((4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) *
              (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) + 1 / 4) *
            ((catalanPrettyCF 0).dens j * (catalanPrettyCF 1).dens j) +
          (1 / 2) * (4 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 5 / 2) *
            ((catalanPrettyCF 0).dens j) ^ 2 +
          (1 / 2) * (4 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 13 / 2) *
            ((catalanPrettyCF 1).dens j) ^ 2 := by ring
      linarith
    have hF1_pos : 0 < (16 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ) ^ 4 := by positivity
    have hF_pos : 0 < (16 : ℝ) ^ j * (j.factorial : ℝ) ^ 4 := by positivity
    have hj1_pos : 0 < (j : ℝ) + 1 := by positivity
    dsimp [X_seq]
    refine (le_div_iff₀ hF1_pos).mpr (le_trans ?_ hmul)
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hF_pos.ne', hj1_pos.ne']; ring_nf; exact le_rfl
  have hX_lb : ∀ N : ℕ, (1 / 8) * (∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1))) ≤ X_seq N :=
    fun N ↦ by
      induction N with
      | zero =>
        simp only [X_seq, catalanPrettyCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero]
        norm_num
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hX_step N, one_div_mul_one_div (8 : ℝ) ((N : ℝ) + 1)]
  have hX_atTop : Tendsto X_seq atTop atTop :=
    tendsto_atTop_mono hX_lb
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num))
  have hb1_prod : ∀ n : ℕ, (∏ i ∈ Finset.range (n + 1), b₁ i) =
      -(1 / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 := fun n ↦ by
    induction n with
    | zero => norm_num [b₁]
    | succ n ihn =>
      rw [Finset.prod_range_succ, ihn, Nat.factorial_succ]
      simp only [b₁, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ]
      push_cast; ring
  rw [← hBM_rev]
  refine (convergesTo_bauerMuirCF_iff_of_det_tendsto_zero (by rw [hR_rev]; norm_num) hd_rev
    ?_ ?_).mpr (hcf1.symm ▸ convergesTo_catalanPrettyCF_of_pos le_rfl)
  · exact Eventually.of_forall fun n ↦
      ⟨by rw [hcf1]; exact (catalanPrettyCF_dens_pos 1 n).ne',
       by rw [hBM_rev]; exact (catalanPrettyCF_dens_pos 0 n).ne'⟩
  · refine (tendsto_const_nhds (x := (-1 : ℝ)).div_atTop hX_atTop).congr fun n ↦ ?_
    rw [hcf1, hBM_rev, hR_rev, hb1_prod n]
    have hq0 := (catalanPrettyCF_dens_pos 0 n).ne'
    have hq1 := (catalanPrettyCF_dens_pos 1 n).ne'
    have hF : (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 ≠ 0 := by positivity
    have hnum : (-1 : ℝ) ^ n *
        (-(1 / 2) * (-1 : ℝ) ^ n * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4) =
        -(1 / 2) * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 := by
      have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination -(1 / 2) * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 * hsign
    rw [hnum]
    dsimp [X_seq]
    field_simp [hq0, hq1, hF]

/-- For every $k \in \mathbb{N}$ (including the reverse Bauer–Muir $k = 0$ case),
`catalanPrettyCF k` converges to Catalan's constant $G = L(\chi_{-4}, 2)$. -/
theorem convergesTo_catalanPrettyCF (k : ℕ) :
    ConvergesTo (catalanPrettyCF k) catalanConstant := by
  rcases k with _ | k
  · exact convergesTo_catalanPrettyCF_zero_aux
  · exact convergesTo_catalanPrettyCF_of_pos (by omega)

/-- Reverse Bauer–Muir continued fraction `[[0, 8n^2 - 8n + 3], [1/2, -16n^4]]` converging to
Catalan's constant $G$ ($k = 0$). -/
theorem convergesTo_catalanPrettyCF_zero :
    ConvergesTo (polyCF (0 : ℝ) (8 * X ^ 2 - 8 * X + 3) (1 / 2) (-16 * X ^ 4))
      catalanConstant := by
  have h := convergesTo_catalanPrettyCF 0
  rw [catalanPrettyCF_def, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num
  simp only [map_ofNat]

/-- Initial continued fraction `[[1, 8n^2 - 8n + 7], [-1/2, -16n^4]]` converging to Catalan's
constant $G$ ($k = 1$). -/
theorem convergesTo_catalanPrettyCF_one :
    ConvergesTo (polyCF (1 : ℝ) (8 * X ^ 2 - 8 * X + 7) (-1 / 2) (-16 * X ^ 4))
      catalanConstant := by
  have h := convergesTo_catalanPrettyCF 1
  rw [catalanPrettyCF_def] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num
  simp only [map_ofNat]

/-- Accelerated continued fraction `[[8/9, 8n^2 - 8n + 19], [1/2, -16n^4]]` for Catalan's
constant $G$ ($k = 2$). -/
theorem convergesTo_catalanPrettyCF_two :
    ConvergesTo (polyCF (8 / 9 : ℝ) (8 * X ^ 2 - 8 * X + 19) (1 / 2) (-16 * X ^ 4))
      catalanConstant := by
  have h := convergesTo_catalanPrettyCF 2
  rw [catalanPrettyCF_def] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num
  simp only [map_ofNat]

/-- Accelerated continued fraction `[[209/225, 8n^2 - 8n + 39], [-1/2, -16n^4]]` for Catalan's
constant $G$ ($k = 3$). -/
theorem convergesTo_catalanPrettyCF_three :
    ConvergesTo (polyCF (209 / 225 : ℝ) (8 * X ^ 2 - 8 * X + 39) (-1 / 2) (-16 * X ^ 4))
      catalanConstant := by
  have h := convergesTo_catalanPrettyCF 3
  rw [catalanPrettyCF_def] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num
  simp only [map_ofNat]

/-- Accelerated continued fraction `[[10016/11025, 8n^2 - 8n + 67], [1/2, -16n^4]]` for Catalan's
constant $G$ ($k = 4$). -/
theorem convergesTo_catalanPrettyCF_four :
    ConvergesTo (polyCF (10016 / 11025 : ℝ) (8 * X ^ 2 - 8 * X + 67) (1 / 2) (-16 * X ^ 4))
      catalanConstant := by
  have h := convergesTo_catalanPrettyCF 4
  rw [catalanPrettyCF_def] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num
  simp only [map_ofNat]

end Papers.arxiv_2212_01095
