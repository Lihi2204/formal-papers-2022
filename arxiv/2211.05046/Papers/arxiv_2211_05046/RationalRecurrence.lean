module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v2), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import «Papers».arxiv_2211_05046.RationalMap
public import «Papers».arxiv_2211_05046.PoleDiskDecomp

/-!
# Rational Recurrence and Generic Perturbations

This module formalizes Section 2.3 (lines 185–266) of Giovanni D. Di Salvo's exposition
`arXiv:2211.05046v2` of S. Yu. Orevkov's construction of a proper holomorphic embedding of the
complement of a Cantor set in the Riemann sphere into $\mathbb{C}^2$, building on
`Papers.arxiv_2211_05046.RationalMap` and re-exporting
`Papers.arxiv_2211_05046.PoleDiskDecomp`.

We establish:
1. The recursive polynomial numerator-denominator family `Papers.arxiv_2211_05046.ratPolyPair`
   ($r_0(z) = z$, $r_1(z) = \varepsilon_1 / (z - a_1)$,
   $r_{n+2}(z) = r_n(z) + \varepsilon_{n+2} / (r_{n+1}(z) - a_{n+2})$), generic parameter
   prefixes `Papers.arxiv_2211_05046.IsGenericPrefix`, and the reduced rational maps
   `Papers.arxiv_2211_05046.ratMapOfGeneric`.
2. Degree parity, simple poles of cardinality $k_n$, parity of $\infty \in r_n^{-1}(\infty)$,
   unshared consecutive poles, strict inclusion $r_n^{-1}(\infty) \subsetneq r_{n+2}^{-1}(\infty)$,
   and simple solutions of $r_n(z) = a_{n+1}$ (Lemma 2.1).
3. Single-step parameter extension independent of the next shear numerator
   `Papers.arxiv_2211_05046.finite_bad_next_param`, and full-sequence generic perturbation
   `Papers.arxiv_2211_05046.exists_perturbed_seq_lemma_tech` (`\label{tech}`).

## Main declarations

* `Papers.arxiv_2211_05046.ratPolyPair`, `Papers.arxiv_2211_05046.IsGenericPrefix`, and
  `Papers.arxiv_2211_05046.ratMapOfGeneric`: the recursive polynomial pairs $(P_n, Q_n)$ and
  associated
  reduced rational maps $r_n$.
* `Papers.arxiv_2211_05046.ratMapOfGeneric_add_two_eval_of_finite`,
  `Papers.arxiv_2211_05046.disjoint_poleFinset_ratMapOfGeneric_succ`,
  `Papers.arxiv_2211_05046.poleFinset_ratMapOfGeneric_ssubset_add_two`,
  `Papers.arxiv_2211_05046.infty_mem_poleFinset_ratMapOfGeneric_iff_even`,
  `Papers.arxiv_2211_05046.hasSimplePoles_ratMapOfGeneric`,
  `Papers.arxiv_2211_05046.card_poleFinset_ratMapOfGeneric`,
  `Papers.arxiv_2211_05046.finite_bad_next_param`, and
  `Papers.arxiv_2211_05046.exists_perturbed_seq_lemma_tech`.
* Re-exported from `Papers.arxiv_2211_05046.RationalMap` and
  `Papers.arxiv_2211_05046.PoleDiskDecomp`: `Papers.arxiv_2211_05046.fibK`,
  `Papers.arxiv_2211_05046.shearTerm`,
  `Papers.arxiv_2211_05046.ComplexRatMap`, and
  `Papers.arxiv_2211_05046.ComplexRatMap.exists_puncturedDisk_decomp_of_hasSimplePoles`.

## Source correspondence

* Shifted Fibonacci sequence $k_n$ and shear term $g_n$ (`main.tex`, lines 185–202):
  `Papers.arxiv_2211_05046.fibK`, `Papers.arxiv_2211_05046.shearTerm` (in `RationalMap.lean`).
* `\label{rational}`, `\label{zerisemplici}`, `\label{polisemplici}`, `\label{disjointsolutions}`
  (`main.tex`, lines 204–214): `Papers.arxiv_2211_05046.ComplexRatMap.sum_fiberMult_eq_deg`,
  `Papers.arxiv_2211_05046.ComplexRatMap.exists_perturbed_simple_fiber`,
  `Papers.arxiv_2211_05046.ComplexRatMap.hasSimplePoles_iff_card_poleFinset_eq_deg`,
  `Papers.arxiv_2211_05046.ComplexRatMap.exists_perturbed_disjoint_fiber` (in `RationalMap.lean`).
* `\label{tech}`, `\label{recursive}`, `\label{unsharedpoles}`, `\label{numberofsimplesolutions}`
  (`main.tex`, lines 215–244): `Papers.arxiv_2211_05046.ratMapOfGeneric`,
  `Papers.arxiv_2211_05046.ratMapOfGeneric_add_two_eval_of_finite`,
  `Papers.arxiv_2211_05046.disjoint_poleFinset_ratMapOfGeneric_succ`,
  `Papers.arxiv_2211_05046.poleFinset_ratMapOfGeneric_ssubset_add_two`,
  `Papers.arxiv_2211_05046.infty_mem_poleFinset_ratMapOfGeneric_iff_even`,
  `Papers.arxiv_2211_05046.hasSimplePoles_ratMapOfGeneric`,
  `Papers.arxiv_2211_05046.card_poleFinset_ratMapOfGeneric`,
  `Papers.arxiv_2211_05046.exists_perturbed_seq_lemma_tech`.
* `\label{analysis}` (`main.tex`, lines 247–265):
  `Papers.arxiv_2211_05046.ComplexRatMap.exists_puncturedDisk_decomp_of_hasSimplePoles`
  (in `PoleDiskDecomp.lean`).
-/

public section

open Filter Function Metric Polynomial Set Topology
open scoped Manifold OnePoint

namespace Papers.arxiv_2211_05046

/-! ### 1. Recursive rational sequence `r_n` and Lemma 2.1 -/

/-- Recursive polynomial numerator-denominator pair $(P_n, Q_n)$ generating the rational maps
$r_n = P_n / Q_n$ defined by $r_0(z) = z$, $r_1(z) = \varepsilon_1 / (z - a_1)$, and
$r_{n+2}(z) = r_n(z) + \varepsilon_{n+2} / (r_{n+1}(z) - a_{n+2})$. -/
noncomputable def ratPolyPair (ε : ℕ → ℝ) (a : ℕ → ℂ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (Polynomial.X, 1)
  | 1 => (Polynomial.C (ε 1 : ℂ), Polynomial.X - Polynomial.C (a 1))
  | n + 2 =>
      let p0 := ratPolyPair ε a n
      let p1 := ratPolyPair ε a (n + 1)
      (p0.1 * (p1.1 - Polynomial.C (a (n + 2)) * p1.2) +
        Polynomial.C (ε (n + 2) : ℂ) * p0.2 * p1.2,
        p0.2 * (p1.1 - Polynomial.C (a (n + 2)) * p1.2))

@[simp, grind =] theorem ratPolyPair_zero (ε : ℕ → ℝ) (a : ℕ → ℂ) :
    ratPolyPair ε a 0 = (Polynomial.X, 1) := by rfl

@[simp, grind =] theorem ratPolyPair_one (ε : ℕ → ℝ) (a : ℕ → ℂ) :
    ratPolyPair ε a 1 = (Polynomial.C (ε 1 : ℂ), Polynomial.X - Polynomial.C (a 1)) := by rfl

@[simp, grind =] theorem ratPolyPair_add_two (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    ratPolyPair ε a (n + 2) =
      let p0 := ratPolyPair ε a n
      let p1 := ratPolyPair ε a (n + 1)
      (p0.1 * (p1.1 - Polynomial.C (a (n + 2)) * p1.2) +
        Polynomial.C (ε (n + 2) : ℂ) * p0.2 * p1.2,
        p0.2 * (p1.1 - Polynomial.C (a (n + 2)) * p1.2)) := by rfl

/-- `ratPolyPair ε a k` depends only on `(ε 1..ε k)` and `(a 1..a k)`. -/
theorem ratPolyPair_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {k : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ k → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ k → a j = a' j) :
    ratPolyPair ε a k = ratPolyPair ε' a' k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => simp [ratPolyPair_one, hε 1 le_rfl le_rfl, ha 1 le_rfl le_rfl]
    | m + 2 =>
      have hp0 := ih m (by omega) (fun j hj1 hjm ↦ hε j hj1 (by omega))
        (fun j hj1 hjm ↦ ha j hj1 (by omega))
      have hp1 := ih (m + 1) (by omega) (fun j hj1 hjm ↦ hε j hj1 (by omega))
        (fun j hj1 hjm ↦ ha j hj1 (by omega))
      simp [ratPolyPair_add_two, hp0, hp1, hε (m + 2) (by omega) le_rfl,
        ha (m + 2) (by omega) le_rfl]

/-- Predicate asserting that the parameter prefix `(ε 1..ε N, a 1..a N)` is nondegenerate and
generic: every `ε k > 0` (`1 ≤ k ≤ N`), consecutive pairs `(P_n, Q_n)` are coprime with simple
poles, degree parity matches `fibK`, and for `n + 2 ≤ N`, `a (n + 2)` avoids the exceptional values
of `r_{n+1}` relative to `r_n.poleFinset`. -/
def IsGenericPrefix (N : ℕ) (ε : ℕ → ℝ) (a : ℕ → ℂ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ N → 0 < ε k) ∧
  (∀ n ≤ N, (ratPolyPair ε a n).2 ≠ 0 ∧
    IsCoprime (ratPolyPair ε a n).1 (ratPolyPair ε a n).2 ∧
    (ratPolyPair ε a n).2.Separable ∧
    (Even n → (ratPolyPair ε a n).1.natDegree = fibK n ∧
      (ratPolyPair ε a n).2.natDegree = fibK n - 1) ∧
    (Odd n → (ratPolyPair ε a n).2.natDegree = fibK n ∧
      (ratPolyPair ε a n).1.natDegree < fibK n)) ∧
  (∀ n, n + 2 ≤ N →
    let p0 := ratPolyPair ε a n
    let p1 := ratPolyPair ε a (n + 1)
    IsCoprime p0.2 (p1.1 - Polynomial.C (a (n + 2)) * p1.2) ∧
      (p1.1 - Polynomial.C (a (n + 2)) * p1.2).Separable ∧
      (p1.1 - Polynomial.C (a (n + 2)) * p1.2).natDegree = fibK (n + 1))

/-- Downward prefix monotonicity of `IsGenericPrefix`. -/
theorem isGenericPrefix_of_le {M N : ℕ} (hMN : M ≤ N) {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) : IsGenericPrefix M ε a :=
  ⟨fun k hk1 hkM ↦ hgen.1 k hk1 (hkM.trans hMN),
    fun n hn ↦ hgen.2.1 n (hn.trans hMN),
    fun n hn ↦ hgen.2.2 n (hn.trans hMN)⟩

/-- Base case `N = 0` of `IsGenericPrefix`. -/
theorem isGenericPrefix_zero (ε : ℕ → ℝ) (a : ℕ → ℂ) : IsGenericPrefix 0 ε a := by
  refine ⟨fun k hk1 hk0 ↦ by omega, fun n hn ↦ ?_, fun n hn ↦ by omega⟩
  obtain rfl : n = 0 := Nat.le_zero.mp hn
  refine ⟨one_ne_zero, isCoprime_one_right, separable_one,
    fun _ ↦ by simp [natDegree_X, fibK_zero], fun hodd ↦ by simp at hodd⟩

/-- Base case `N = 1` of `IsGenericPrefix`, holding for any `ε 1 > 0` and any `a 1 : ℂ`. -/
theorem isGenericPrefix_one {ε : ℕ → ℝ} {a : ℕ → ℂ} (hε1 : 0 < ε 1) :
    IsGenericPrefix 1 ε a := by
  refine ⟨fun k hk1 hk ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ by omega⟩
  · obtain rfl : k = 1 := by omega
    exact hε1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact (isGenericPrefix_zero ε a).2.1 0 le_rfl
    · have hcop : IsCoprime (Polynomial.C (ε 1 : ℂ)) (Polynomial.X - Polynomial.C (a 1)) :=
        ⟨Polynomial.C ((ε 1 : ℂ)⁻¹), 0, by
          rw [zero_mul, add_zero, ← Polynomial.C_mul,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hε1.ne'), Polynomial.C_1]⟩
      refine ⟨Polynomial.X_sub_C_ne_zero (a 1), hcop, separable_X_sub_C,
        fun heven ↦ by simp at heven, fun _ ↦ by simp [natDegree_C, fibK_one]⟩

/-- Prefix-congruence invariance of `IsGenericPrefix`. -/
theorem isGenericPrefix_congr {N : ℕ} {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ}
    (hε : ∀ j, 1 ≤ j → j ≤ N → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ N → a j = a' j)
    (hgen : IsGenericPrefix N ε a) : IsGenericPrefix N ε' a' := by
  refine ⟨fun k hk1 hkN ↦ by rw [← hε k hk1 hkN]; exact hgen.1 k hk1 hkN,
    fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hpair := ratPolyPair_congr_prefix (k := n) (fun j hj1 hj ↦ hε j hj1 (hj.trans hn))
      (fun j hj1 hj ↦ ha j hj1 (hj.trans hn))
    rw [← hpair]; exact hgen.2.1 n hn
  · have hp0 := ratPolyPair_congr_prefix (k := n) (fun j hj1 hj ↦ hε j hj1 (by omega))
      (fun j hj1 hj ↦ ha j hj1 (by omega))
    have hp1 := ratPolyPair_congr_prefix (k := n + 1) (fun j hj1 hj ↦ hε j hj1 (by omega))
      (fun j hj1 hj ↦ ha j hj1 (by omega))
    have ha2 : a (n + 2) = a' (n + 2) := ha (n + 2) (by omega) hn
    dsimp only; rw [← hp0, ← hp1, ← ha2]; exact hgen.2.2 n hn

/-- Reduced complex rational map $r_n$ extracted from `ratPolyPair ε a n` under
`IsGenericPrefix N ε a` for `n ≤ N`. -/
noncomputable def ratMapOfGeneric {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) : ComplexRatMap where
  num := (ratPolyPair ε a n).1
  den := (ratPolyPair ε a n).2
  den_ne_zero := (hgen.2.1 n hn).1
  isCoprime := (hgen.2.1 n hn).2.1

@[simp, grind =] theorem ratMapOfGeneric_num {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (ratMapOfGeneric hgen hn).num = (ratPolyPair ε a n).1 := by rfl

@[simp, grind =] theorem ratMapOfGeneric_den {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (ratMapOfGeneric hgen hn).den = (ratPolyPair ε a n).2 := by rfl

/-- Degree parity formula for $r_n$ (`Even n`): numerator has degree `fibK n` and denominator has
degree `fibK n - 1`. -/
theorem natDegree_ratMapOfGeneric_of_even {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) (heven : Even n) :
    (ratMapOfGeneric hgen hn).num.natDegree = fibK n ∧
      (ratMapOfGeneric hgen hn).den.natDegree = fibK n - 1 :=
  (hgen.2.1 n hn).2.2.2.1 heven

/-- Degree parity formula for $r_n$ (`Odd n`): denominator has degree `fibK n` and numerator has
strictly smaller degree. -/
theorem natDegree_ratMapOfGeneric_of_odd {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) (hodd : Odd n) :
    (ratMapOfGeneric hgen hn).den.natDegree = fibK n ∧
      (ratMapOfGeneric hgen hn).num.natDegree < fibK n :=
  (hgen.2.1 n hn).2.2.2.2 hodd

/-- The algebraic degree of $r_n$ equals `fibK n` for every `n ≤ N`. -/
theorem deg_ratMapOfGeneric {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (ratMapOfGeneric hgen hn).deg = fibK n := by
  rw [ComplexRatMap.deg_def]
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨h1, h2⟩ := natDegree_ratMapOfGeneric_of_even hgen hn heven
    rw [h1, h2]; exact max_eq_left (Nat.sub_le _ _)
  · obtain ⟨h1, h2⟩ := natDegree_ratMapOfGeneric_of_odd hgen hn hodd
    rw [h1]; exact max_eq_right h2.le

/-- Every $r_n$ (`n ≤ N`) has positive degree `1 ≤ (ratMapOfGeneric hgen hn).deg`. -/
theorem one_le_deg_ratMapOfGeneric {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    1 ≤ (ratMapOfGeneric hgen hn).deg := by
  rw [deg_ratMapOfGeneric hgen hn]; exact one_le_fibK n

/-- For `n = 0`, `r_0` is the identity map on `OnePoint ℂ`. -/
theorem ratMapOfGeneric_zero_eval {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) (x : OnePoint ℂ) :
    (ratMapOfGeneric hgen (Nat.zero_le N)).eval x = x := by
  induction x using OnePoint.rec with
  | infty => rw [ComplexRatMap.eval_infty_of_den_lt_num]; simp [ratMapOfGeneric]
  | coe z => rw [ComplexRatMap.eval_coe_of_den_ne_zero] <;> simp [ratMapOfGeneric]

/-- For `n = 1` (assuming `1 ≤ N`), `r_1(z) = ε_1 / (z - a_1)` at every finite `z ≠ a_1`,
`r_1(a_1) = ∞`, and `r_1(∞) = 0`. -/
theorem ratMapOfGeneric_one_eval {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) (hN : 1 ≤ N) :
    (ratMapOfGeneric hgen hN).eval ((a 1 : ℂ) : OnePoint ℂ) = ∞ ∧
      (ratMapOfGeneric hgen hN).eval ∞ = ((0 : ℂ) : OnePoint ℂ) ∧
      ∀ z : ℂ, z ≠ a 1 →
        (ratMapOfGeneric hgen hN).eval (z : OnePoint ℂ) =
          ((shearTerm (ε 1) (a 1) z : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, ?_, fun z hz ↦ ?_⟩
  · apply ComplexRatMap.eval_coe_of_den_eq_zero; simp [ratMapOfGeneric]
  · apply ComplexRatMap.eval_infty_of_num_lt_den; simp [ratMapOfGeneric]
  · rw [ComplexRatMap.eval_coe_of_den_ne_zero]
    · simp [ratMapOfGeneric, shearTerm_def]
    · simp [ratMapOfGeneric, sub_ne_zero.mpr hz]

/-- Every pole of $r_n$ (`n ≤ N`) is simple (`HasSimplePoles`). -/
theorem hasSimplePoles_ratMapOfGeneric {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (ratMapOfGeneric hgen hn).HasSimplePoles := by
  rw [ComplexRatMap.hasSimplePoles_iff_separable_and_natDegree_le]
  refine ⟨(hgen.2.1 n hn).2.2.1, ?_⟩
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨h1, h2⟩ := natDegree_ratMapOfGeneric_of_even hgen hn heven; omega
  · obtain ⟨h1, h2⟩ := natDegree_ratMapOfGeneric_of_odd hgen hn hodd; omega

/-- The number of distinct poles of $r_n$ is `fibK n`. -/
theorem card_poleFinset_ratMapOfGeneric {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (ratMapOfGeneric hgen hn).poleFinset.card = fibK n := by
  rw [(ComplexRatMap.hasSimplePoles_iff_card_poleFinset_eq_deg _).mp
    (hasSimplePoles_ratMapOfGeneric hgen hn), deg_ratMapOfGeneric hgen hn]

/-- $\infty \in r_n^{-1}(\infty)$ if and only if $n$ is even. -/
theorem infty_mem_poleFinset_ratMapOfGeneric_iff_even {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (∞ : OnePoint ℂ) ∈ (ratMapOfGeneric hgen hn).poleFinset ↔ Even n := by
  rw [ComplexRatMap.infty_mem_poleFinset]
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨h1, h2⟩ := natDegree_ratMapOfGeneric_of_even hgen hn heven
    have hpos := fibK_pos n; exact iff_of_true (by omega) heven
  · obtain ⟨h1, h2⟩ := natDegree_ratMapOfGeneric_of_odd hgen hn hodd
    exact iff_of_false (by omega) (Nat.not_even_iff_odd.mpr hodd)

/-- Pointwise recurrence formula for $r_{n+2}$ at any finite point $z \in \mathbb{C}$ where neither
$r_n$ nor $r_{n+1}$ has a pole and $r_{n+1}(z) \ne a_{n+2}$ (Equation 2.1). -/
theorem ratMapOfGeneric_add_two_eval_of_finite {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 2 ≤ N) {z : ℂ}
    (hz0 : (ratPolyPair ε a n).2.eval z ≠ 0)
    (hz1 : (ratPolyPair ε a (n + 1)).2.eval z ≠ 0)
    (hz_ne : (ratPolyPair ε a (n + 1)).1.eval z / (ratPolyPair ε a (n + 1)).2.eval z ≠ a (n + 2)) :
    (ratMapOfGeneric hgen hn).eval (z : OnePoint ℂ) =
      (((ratPolyPair ε a n).1.eval z / (ratPolyPair ε a n).2.eval z +
        shearTerm (ε (n + 2)) (a (n + 2))
          ((ratPolyPair ε a (n + 1)).1.eval z / (ratPolyPair ε a (n + 1)).2.eval z) : ℂ) :
        OnePoint ℂ) := by
  have hfac : ((ratPolyPair ε a (n + 1)).1 -
      Polynomial.C (a (n + 2)) * (ratPolyPair ε a (n + 1)).2).eval z ≠ 0 := by
    rw [eval_sub, eval_mul, eval_C, sub_ne_zero]; exact fun h ↦ hz_ne ((div_eq_iff hz1).mpr h)
  have hden2 : (ratMapOfGeneric hgen hn).den.eval z ≠ 0 := by
    simp only [ratMapOfGeneric_den, ratPolyPair_add_two, eval_mul]; exact mul_ne_zero hz0 hfac
  rw [ComplexRatMap.eval_coe_of_den_ne_zero _ hden2]; congr 1
  simp only [ratMapOfGeneric_num, ratMapOfGeneric_den, ratPolyPair_add_two, eval_add, eval_mul,
    eval_sub, eval_C, shearTerm_def]
  have hsub1 : (ratPolyPair ε a (n + 1)).1.eval z -
      a (n + 2) * (ratPolyPair ε a (n + 1)).2.eval z ≠ 0 := by
    simpa [eval_sub, eval_mul, eval_C] using hfac
  field_simp [hz0, hz1, hsub1]

/-- Disjointness of poles of $r_n$ and $r_{n+1}$ (Lemma 2.1(i), first statement). -/
theorem disjoint_poleFinset_ratMapOfGeneric_succ {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 1 ≤ N) :
    Disjoint (ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).poleFinset
      (ratMapOfGeneric hgen hn).poleFinset := by
  induction n with
  | zero =>
    rw [Finset.disjoint_left]; intro z hz0 hz1
    have h0 : z = ∞ := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe x =>
        rw [ComplexRatMap.coe_mem_poleFinset, ratMapOfGeneric_den, ratPolyPair_zero] at hz0
        simp at hz0
    subst h0; rw [infty_mem_poleFinset_ratMapOfGeneric_iff_even] at hz1; simp at hz1
  | succ m ih =>
    rw [Finset.disjoint_left]; intro z hz1 hz2
    induction z using OnePoint.rec with
    | infty =>
      rw [infty_mem_poleFinset_ratMapOfGeneric_iff_even] at hz1 hz2
      exact Nat.not_even_iff_odd.mpr hz1.add_one hz2
    | coe x =>
      rw [ComplexRatMap.coe_mem_poleFinset, ratMapOfGeneric_den] at hz1 hz2
      rw [ratPolyPair_add_two, eval_mul, mul_eq_zero] at hz2
      rcases hz2 with hm0 | hfac
      · exact Finset.disjoint_left.mp (ih (Nat.le_of_succ_le hn))
          ((ComplexRatMap.coe_mem_poleFinset _ x).mpr hm0)
          ((ComplexRatMap.coe_mem_poleFinset _ x).mpr hz1)
      · rw [eval_sub, eval_mul, eval_C, sub_eq_zero, hz1, mul_zero] at hfac
        exact (ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).not_both_eval_eq_zero x
          ⟨by simpa using hfac, by simpa using hz1⟩

/-- Union formula for the poles of $r_{n+2}$ (Lemma 2.1(i), pole decomposition), expressed via
`Finset.disjUnion` with explicit disjointness of the old poles and new fiber. -/
theorem poleFinset_ratMapOfGeneric_add_two {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 2 ≤ N) :
    ∃ hdisj : Disjoint (ratMapOfGeneric hgen (by omega : n ≤ N)).poleFinset
        ((ratMapOfGeneric hgen (by omega : n + 1 ≤ N)).fiberFinset
          ((a (n + 2) : ℂ) : OnePoint ℂ)),
      (ratMapOfGeneric hgen hn).poleFinset =
        (ratMapOfGeneric hgen (by omega : n ≤ N)).poleFinset.disjUnion
          ((ratMapOfGeneric hgen (by omega : n + 1 ≤ N)).fiberFinset
            ((a (n + 2) : ℂ) : OnePoint ℂ)) hdisj := by
  have hnot_inf : (∞ : OnePoint ℂ) ∉ (ratMapOfGeneric hgen (by omega : n + 1 ≤ N)).fiberFinset
      ((a (n + 2) : ℂ) : OnePoint ℂ) := by
    rw [ComplexRatMap.mem_fiberFinset_iff_pos]
    have h1 := one_le_deg_ratMapOfGeneric hgen (by omega : n + 1 ≤ N)
    have hm := (ratMapOfGeneric hgen (by omega : n + 1 ≤ N)).fiberMult_infty h1
      ((a (n + 2) : ℂ) : OnePoint ℂ)
    rw [deg_ratMapOfGeneric, ComplexRatMap.fiberPoly_coe, ratMapOfGeneric_num,
      ratMapOfGeneric_den, (hgen.2.2 n hn).2.2, Nat.sub_self] at hm
    omega
  have hdisj : Disjoint (ratMapOfGeneric hgen (by omega : n ≤ N)).poleFinset
      ((ratMapOfGeneric hgen (by omega : n + 1 ≤ N)).fiberFinset
        ((a (n + 2) : ℂ) : OnePoint ℂ)) := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    induction z using OnePoint.rec with
    | infty => exact hnot_inf hz1
    | coe x =>
      rw [ComplexRatMap.coe_mem_poleFinset, ratMapOfGeneric_den] at hz0
      have hdeg1 := one_le_deg_ratMapOfGeneric hgen (by omega : n + 1 ≤ N)
      rw [ComplexRatMap.mem_fiberFinset_iff hdeg1,
        ComplexRatMap.eval_coe_eq_iff_fiberPoly_eval_eq_zero, ComplexRatMap.fiberPoly_coe,
        ratMapOfGeneric_num, ratMapOfGeneric_den] at hz1
      obtain ⟨u, v, huv⟩ := (hgen.2.2 n hn).1
      have hev := congrArg (Polynomial.eval x) huv; simp [hz0, hz1] at hev
  refine ⟨hdisj, ?_⟩
  ext z; have hdeg1 := one_le_deg_ratMapOfGeneric hgen (by omega : n + 1 ≤ N)
  rw [Finset.mem_disjUnion]
  induction z using OnePoint.rec with
  | infty =>
    rw [infty_mem_poleFinset_ratMapOfGeneric_iff_even,
      infty_mem_poleFinset_ratMapOfGeneric_iff_even]
    simp only [hnot_inf, or_false, Nat.even_add_one]; exact not_not
  | coe x =>
    rw [ComplexRatMap.coe_mem_poleFinset, ComplexRatMap.coe_mem_poleFinset,
      ComplexRatMap.mem_fiberFinset_iff hdeg1,
      ComplexRatMap.eval_coe_eq_iff_fiberPoly_eval_eq_zero, ComplexRatMap.fiberPoly_coe,
      ratMapOfGeneric_den, ratMapOfGeneric_den, ratMapOfGeneric_num, ratMapOfGeneric_den,
      ratPolyPair_add_two, eval_mul, mul_eq_zero, eval_sub, eval_mul, eval_C]

private lemma fiberFinset_next_card_and_notMem_infty {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {m : ℕ} (hn : m + 2 ≤ N) :
    ((ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).fiberFinset
        ((a (m + 2) : ℂ) : OnePoint ℂ)).card = fibK (m + 1) ∧
      (∞ : OnePoint ℂ) ∉ (ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).fiberFinset
        ((a (m + 2) : ℂ) : OnePoint ℂ) := by
  have hdeg_f := (hgen.2.2 m hn).2.2; have hsep := (hgen.2.2 m hn).2.1
  have h1 := one_le_deg_ratMapOfGeneric hgen (Nat.le_of_succ_le hn)
  set rm := ratMapOfGeneric hgen (Nat.le_of_succ_le hn)
  have hnot : (∞ : OnePoint ℂ) ∉ rm.fiberFinset ((a (m + 2) : ℂ) : OnePoint ℂ) := by
    rw [ComplexRatMap.mem_fiberFinset_iff_pos]
    have hm := rm.fiberMult_infty h1 ((a (m + 2) : ℂ) : OnePoint ℂ)
    rw [deg_ratMapOfGeneric, ComplexRatMap.fiberPoly_coe, ratMapOfGeneric_num,
      ratMapOfGeneric_den, hdeg_f, Nat.sub_self] at hm
    omega
  have hsum := rm.sum_fiberMult_eq_deg h1 ((a (m + 2) : ℂ) : OnePoint ℂ)
  rw [deg_ratMapOfGeneric] at hsum
  have hcard : (rm.fiberFinset ((a (m + 2) : ℂ) : OnePoint ℂ)).card = fibK (m + 1) := by
    rw [← hsum, Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hpos : 0 < rm.fiberMult ((a (m + 2) : ℂ) : OnePoint ℂ) z :=
      (rm.mem_fiberFinset_iff_pos _ _).mp hz
    induction z using OnePoint.rec with
    | infty => exact (hnot hz).elim
    | coe x =>
      have hle : rm.fiberMult ((a (m + 2) : ℂ) : OnePoint ℂ) (x : OnePoint ℂ) ≤ 1 := by
        rw [ComplexRatMap.fiberMult_coe, ComplexRatMap.fiberPoly_coe]
        exact rootMultiplicity_le_one_of_separable hsep x
      omega
  exact ⟨hcard, hnot⟩

/-- Strict pole inclusion $r_n^{-1}(\infty) \subsetneq r_{n+2}^{-1}(\infty)$ (Lemma 2.1(i)). -/
theorem poleFinset_ratMapOfGeneric_ssubset_add_two {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 2 ≤ N) :
    (ratMapOfGeneric hgen (by omega : n ≤ N)).poleFinset ⊂
      (ratMapOfGeneric hgen hn).poleFinset := by
  obtain ⟨hdisj, hEq⟩ := poleFinset_ratMapOfGeneric_add_two hgen hn
  rw [hEq, Finset.ssubset_iff_of_subset (fun _ hz ↦ Finset.mem_disjUnion.mpr (Or.inl hz))]
  obtain ⟨hcard, _⟩ := fiberFinset_next_card_and_notMem_infty hgen hn
  obtain ⟨z, hz⟩ : ((ratMapOfGeneric hgen (by omega : n + 1 ≤ N)).fiberFinset
      ((a (n + 2) : ℂ) : OnePoint ℂ)).Nonempty := by
    rw [← Finset.card_pos, hcard]; exact fibK_pos (n + 1)
  exact ⟨z, Finset.mem_disjUnion.mpr (Or.inr hz), Finset.disjoint_right.mp hdisj hz⟩

/-- For `n + 1 ≤ N`, the equation $r_n(z) = a_{n+1}$ has `fibK n` distinct solutions, all finite
(Lemma 2.1(ii), second statement). -/
theorem card_fiberFinset_ratMapOfGeneric_next {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 1 ≤ N) :
    ((ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).fiberFinset
        ((a (n + 1) : ℂ) : OnePoint ℂ)).card = fibK n ∧
      (∞ : OnePoint ℂ) ∉ (ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).fiberFinset
        ((a (n + 1) : ℂ) : OnePoint ℂ) := by
  cases n with
  | zero =>
    have h0 : (ratMapOfGeneric hgen (Nat.zero_le N)).fiberFinset ((a 1 : ℂ) : OnePoint ℂ) =
        {((a 1 : ℂ) : OnePoint ℂ)} := by
      ext z
      rw [ComplexRatMap.mem_fiberFinset_iff (one_le_deg_ratMapOfGeneric hgen (Nat.zero_le N)),
        ratMapOfGeneric_zero_eval, Finset.mem_singleton]
    rw [h0]; simp [fibK_zero]
  | succ m => exact fiberFinset_next_card_and_notMem_infty hgen hn

private lemma isCoprime_of_ratPoly_step {P0 Q0 P1 Q1 : ℂ[X]} {a_next ε_next : ℂ}
    (hQ0 : IsCoprime P0 Q0) (hQ1 : IsCoprime P1 Q1)
    (hcross : IsCoprime Q0 (P1 - Polynomial.C a_next * Q1)) (hε : ε_next ≠ 0) :
    IsCoprime (P0 * (P1 - Polynomial.C a_next * Q1) + Polynomial.C ε_next * Q0 * Q1)
      (Q0 * (P1 - Polynomial.C a_next * Q1)) := by
  rw [isCoprime_iff_no_common_root]; rintro z ⟨hnum, hden⟩
  rw [eval_add, eval_mul, eval_mul, eval_mul, eval_C] at hnum
  rw [eval_mul, mul_eq_zero] at hden
  rcases hden with hq0 | hf
  · have hf0 : (P1 - Polynomial.C a_next * Q1).eval z ≠ 0 := fun hf1 ↦ by
      obtain ⟨u, v, huv⟩ := hcross
      have hev := congrArg (Polynomial.eval z) huv; simp [hq0, hf1] at hev
    rw [hq0, mul_zero, zero_mul, add_zero, mul_eq_zero] at hnum
    rcases hnum with hp0 | hf1
    · exact isCoprime_iff_no_common_root.mp hQ0 z ⟨hp0, hq0⟩
    · exact hf0 hf1
  · rw [hf, mul_zero, zero_add, mul_eq_zero, mul_eq_zero] at hnum
    rcases hnum with (hε0 | hq0') | hq1'
    · exact hε (by simpa using hε0)
    · obtain ⟨u, v, huv⟩ := hcross
      have hev := congrArg (Polynomial.eval z) huv; simp [hq0', hf] at hev
    · rw [eval_sub, eval_mul, eval_C, hq1', mul_zero, sub_zero] at hf
      exact isCoprime_iff_no_common_root.mp hQ1 z ⟨hf, hq1'⟩

/-- Single-step extension of `IsGenericPrefix` (from `N ≥ 1` to `N + 1`): there exists a finite
exceptional set `B : Finset ℂ` depending only on the existing prefix `(ε 1..ε N, a 1..a N)` (and
independent of `ε (N + 1)`) such that for any `a_next ∉ B` and any `ε_next > 0`, updating
`a (N + 1) := a_next` and `ε (N + 1) := ε_next` yields `IsGenericPrefix (N + 1)`. -/
theorem finite_bad_next_param {N : ℕ} (hN : 1 ≤ N) {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) :
    ∃ B : Finset ℂ, ∀ (a_next : ℂ), a_next ∉ B → ∀ (ε_next : ℝ), 0 < ε_next →
      IsGenericPrefix (N + 1) (Function.update ε (N + 1) ε_next)
        (Function.update a (N + 1) a_next) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_add_of_le' hN
  set rm := ratMapOfGeneric hgen (by omega : m ≤ m + 1)
  set rm1 := ratMapOfGeneric hgen (le_rfl : m + 1 ≤ m + 1)
  refine ⟨rm1.badValues rm.poleFinset, fun a_next ha ε_next hε_next ↦ ?_⟩
  set ε' := Function.update ε (m + 2) ε_next
  set a' := Function.update a (m + 2) a_next
  have hcongr_pre : IsGenericPrefix (m + 1) ε' a' :=
    isGenericPrefix_congr (fun j _ hj ↦ by simp [ε', show j ≠ m + 2 by omega])
      (fun j _ hj ↦ by simp [a', show j ≠ m + 2 by omega]) hgen
  have hp0_eq : ratPolyPair ε' a' m = ratPolyPair ε a m :=
    ratPolyPair_congr_prefix (fun j _ hj ↦ by simp [ε', show j ≠ m + 2 by omega])
      (fun j _ hj ↦ by simp [a', show j ≠ m + 2 by omega])
  have hp1_eq : ratPolyPair ε' a' (m + 1) = ratPolyPair ε a (m + 1) :=
    ratPolyPair_congr_prefix (fun j _ hj ↦ by simp [ε', show j ≠ m + 2 by omega])
      (fun j _ hj ↦ by simp [a', show j ≠ m + 2 by omega])
  have h1_deg : 1 ≤ rm1.deg := one_le_deg_ratMapOfGeneric hgen le_rfl
  have hsep : (rm1.num - Polynomial.C a_next * rm1.den).Separable :=
    rm1.separable_sub_C_mul_of_notMem_badValues h1_deg ha
  have hdeg_f : (rm1.num - Polynomial.C a_next * rm1.den).natDegree = fibK (m + 1) := by
    rw [rm1.natDegree_sub_C_mul_eq_deg_of_notMem_badValues h1_deg ha, deg_ratMapOfGeneric]
  have hdisj := rm1.disjoint_fiberFinset_of_notMem_badValues h1_deg ha
  have hcop_cross : IsCoprime rm.den (rm1.num - Polynomial.C a_next * rm1.den) := by
    rw [isCoprime_iff_no_common_root]; rintro z ⟨hz0, hz1⟩
    exact Finset.disjoint_left.mp hdisj ((rm.coe_mem_poleFinset z).mpr hz0)
      ((rm1.mem_fiberFinset_iff h1_deg).mpr
        ((rm1.eval_coe_eq_iff_fiberPoly_eval_eq_zero _ z).mpr
          (by rw [ComplexRatMap.fiberPoly_coe]; exact hz1)))
  have hfac_ne : rm1.num - Polynomial.C a_next * rm1.den ≠ 0 := hsep.ne_zero
  have ha'_eq : a' (m + 2) = a_next := by simp [a']
  have hε'_eq : ε' (m + 2) = ε_next := by simp [ε']
  refine ⟨fun k hk1 hk ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rcases Nat.le_succ_iff.mp hk with hk1' | rfl
    · exact hcongr_pre.1 k hk1 hk1'
    · simpa [ε'] using hε_next
  · rcases Nat.le_succ_iff.mp hn with hn' | rfl
    · exact hcongr_pre.2.1 n hn'
    · have hpair_m2 : ratPolyPair ε' a' (m + 2) =
          (rm.num * (rm1.num - Polynomial.C a_next * rm1.den) +
            Polynomial.C (ε_next : ℂ) * rm.den * rm1.den,
            rm.den * (rm1.num - Polynomial.C a_next * rm1.den)) := by
        simp only [ratPolyPair_add_two, hp0_eq, hp1_eq, ha'_eq, hε'_eq]; rfl
      rw [hpair_m2]
      refine ⟨mul_ne_zero rm.den_ne_zero hfac_ne,
        isCoprime_of_ratPoly_step rm.isCoprime rm1.isCoprime hcop_cross
          (Complex.ofReal_ne_zero.mpr hε_next.ne'),
        (hgen.2.1 m (by omega)).2.2.1.mul hsep hcop_cross, fun heven ↦ ?_, fun hodd ↦ ?_⟩
      · have heven_m : Even m := by
          rcases Nat.even_or_odd m with hm | hm
          · exact hm
          · exact False.elim (Nat.not_even_iff_odd.mpr (hm.add_even even_two) heven)
        obtain ⟨hpm, hqm⟩ := natDegree_ratMapOfGeneric_of_even hgen (by omega : m ≤ m + 1) heven_m
        obtain ⟨hq1, _⟩ := natDegree_ratMapOfGeneric_of_odd hgen le_rfl heven_m.add_one
        rw [ratMapOfGeneric_num] at hpm; rw [ratMapOfGeneric_den] at hqm hq1
        have hdeg_den : (rm.den * (rm1.num - Polynomial.C a_next * rm1.den)).natDegree =
            fibK (m + 2) - 1 := by
          rw [natDegree_mul rm.den_ne_zero hfac_ne, show rm.den.natDegree = fibK m - 1 from hqm,
            hdeg_f, fibK_add_two]; have := fibK_pos m; omega
        have hdeg_t1 : (rm.num * (rm1.num - Polynomial.C a_next * rm1.den)).natDegree =
            fibK (m + 2) := by
          rw [natDegree_mul (rm.num_ne_zero_of_one_le_deg (one_le_deg_ratMapOfGeneric hgen _))
            hfac_ne, show rm.num.natDegree = fibK m from hpm, hdeg_f, fibK_add_two, add_comm]
        have hdeg_t2 : (Polynomial.C (ε_next : ℂ) * rm.den * rm1.den).natDegree ≤
            fibK (m + 2) - 1 := by
          calc
            (Polynomial.C (ε_next : ℂ) * rm.den * rm1.den).natDegree
                ≤ (Polynomial.C (ε_next : ℂ) * rm.den).natDegree + rm1.den.natDegree :=
              natDegree_mul_le
            _ ≤ rm.den.natDegree + rm1.den.natDegree :=
              Nat.add_le_add_right (natDegree_C_mul_le _ _) _
            _ = fibK (m + 2) - 1 := by
              rw [show rm.den.natDegree = fibK m - 1 from hqm,
                show rm1.den.natDegree = fibK (m + 1) from hq1, fibK_add_two]
              have := fibK_pos m; omega
        have hlt_terms :
            (Polynomial.C (ε_next : ℂ) * rm.den * rm1.den).natDegree <
              (rm.num * (rm1.num - Polynomial.C a_next * rm1.den)).natDegree := by
          have hk2 := fibK_pos (m + 2); omega
        exact ⟨(natDegree_add_eq_left_of_natDegree_lt hlt_terms).trans hdeg_t1, hdeg_den⟩
      · have hodd_m : Odd m := by
          rcases Nat.even_or_odd m with hm | hm
          · exact False.elim (Nat.not_even_iff_odd.mpr hodd (hm.add even_two))
          · exact hm
        obtain ⟨hqm, hpm⟩ := natDegree_ratMapOfGeneric_of_odd hgen (by omega : m ≤ m + 1) hodd_m
        obtain ⟨_, hq1⟩ := natDegree_ratMapOfGeneric_of_even hgen le_rfl hodd_m.add_one
        rw [ratMapOfGeneric_num] at hpm; rw [ratMapOfGeneric_den] at hqm hq1
        have hdeg_den : (rm.den * (rm1.num - Polynomial.C a_next * rm1.den)).natDegree =
            fibK (m + 2) := by
          rw [natDegree_mul rm.den_ne_zero hfac_ne, show rm.den.natDegree = fibK m from hqm,
            hdeg_f, fibK_add_two, add_comm]
        have hdeg_t1 : (rm.num * (rm1.num - Polynomial.C a_next * rm1.den)).natDegree <
            fibK (m + 2) := by
          calc
            (rm.num * (rm1.num - Polynomial.C a_next * rm1.den)).natDegree
                ≤ rm.num.natDegree + (rm1.num - Polynomial.C a_next * rm1.den).natDegree :=
              natDegree_mul_le
            _ < fibK m + fibK (m + 1) := by rw [hdeg_f]; exact Nat.add_lt_add_right hpm _
            _ = fibK (m + 2) := by rw [fibK_add_two, add_comm]
        have hdeg_t2 : (Polynomial.C (ε_next : ℂ) * rm.den * rm1.den).natDegree <
            fibK (m + 2) := by
          have hk1 := fibK_pos (m + 1)
          calc
            (Polynomial.C (ε_next : ℂ) * rm.den * rm1.den).natDegree
                ≤ (Polynomial.C (ε_next : ℂ) * rm.den).natDegree + rm1.den.natDegree :=
              natDegree_mul_le
            _ ≤ rm.den.natDegree + rm1.den.natDegree :=
              Nat.add_le_add_right (natDegree_C_mul_le _ _) _
            _ = fibK m + (fibK (m + 1) - 1) := by
              rw [show rm.den.natDegree = fibK m from hqm,
                show rm1.den.natDegree = fibK (m + 1) - 1 from hq1]
            _ < fibK (m + 2) := by rw [fibK_add_two]; omega
        exact ⟨hdeg_den, lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hdeg_t1 hdeg_t2)⟩
  · rcases Nat.le_succ_iff.mp hn with hn' | hneq
    · exact hcongr_pre.2.2 n hn'
    · have hn_eq : n = m := by omega
      subst hn_eq; dsimp only; rw [hp0_eq, hp1_eq, ha'_eq]; exact ⟨hcop_cross, hsep, hdeg_f⟩

/-- **Full-sequence Lemma 2.1 (`\label{tech}`):** For any positive sequence `ε : ℕ → ℝ`, any base
sequence `a₀ : ℕ → ℂ`, and any error sequence `η : ℕ → ℝ` (`0 < η n` for `n ≥ 1`), there exists
a perturbed sequence `a : ℕ → ℂ` satisfying `‖a n - a₀ n‖ < η n` for all `n ≥ 1` and
`IsGenericPrefix N ε a` for every `N : ℕ`. -/
theorem exists_perturbed_seq_lemma_tech {ε : ℕ → ℝ} (hε : ∀ n ≥ 1, 0 < ε n) (a₀ : ℕ → ℂ)
    {η : ℕ → ℝ} (hη : ∀ n ≥ 1, 0 < η n) :
    ∃ a : ℕ → ℂ, (∀ n ≥ 1, ‖a n - a₀ n‖ < η n) ∧ ∀ N, IsGenericPrefix N ε a := by
  classical
  let P (k : ℕ) (a : ℕ → ℂ) : Prop :=
    (∀ j, 1 ≤ j → j ≤ k → ‖a j - a₀ j‖ < η j) ∧ IsGenericPrefix k ε a
  have h1 : P 1 a₀ := ⟨fun j hj1 _ ↦ by simp [hη j hj1], isGenericPrefix_one (hε 1 le_rfl)⟩
  have hstep : ∀ k ≥ 1, ∀ a_cur : ℕ → ℂ, P k a_cur →
      ∃ a_next : ℂ, P (k + 1) (Function.update a_cur (k + 1) a_next) := by
    intro k hk a_cur ⟨hnorm, hgen⟩
    obtain ⟨B, hB⟩ := finite_bad_next_param hk hgen
    obtain ⟨x_next, hx_norm, hx_not⟩ :=
      ComplexRatMap.exists_norm_sub_lt_and_notMem (a₀ (k + 1)) (hη (k + 1) (by omega)) B
    refine ⟨x_next, fun j hj1 hjle ↦ ?_, ?_⟩
    · rcases Nat.le_succ_iff.mp hjle with hjle' | rfl
      · rw [Function.update_of_ne (by omega)]; exact hnorm j hj1 hjle'
      · simpa using hx_norm
    · have hgen' := hB x_next hx_not (ε (k + 1)) (hε (k + 1) (by omega))
      simpa only [Function.update_eq_self] using hgen'
  let nextSeq : ∀ k : ℕ, { a_cur : ℕ → ℂ // P (max 1 k) a_cur } →
      { a_next : ℕ → ℂ // P (max 1 (k + 1)) a_next } :=
    fun k ⟨a_cur, ha⟩ ↦
      if hk : k = 0 then ⟨a_cur, by simpa [hk] using ha⟩
      else
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have hmax : max 1 k = k := max_eq_right hk1
        have hmax1 : max 1 (k + 1) = k + 1 := max_eq_right (by omega)
        let w := Classical.choose (hstep k hk1 a_cur (hmax ▸ ha))
        ⟨Function.update a_cur (k + 1) w,
          hmax1.symm ▸ Classical.choose_spec (hstep k hk1 a_cur (hmax ▸ ha))⟩
  let seq : ∀ k : ℕ, { a_cur : ℕ → ℂ // P (max 1 k) a_cur } := fun k ↦
    Nat.recOn k ⟨a₀, by simpa using h1⟩ nextSeq
  have hseq_step : ∀ m : ℕ, ∀ j ≤ max 1 m, (seq (m + 1)).1 j = (seq m).1 j := by
    intro m j hj; change (nextSeq m (seq m)).1 j = (seq m).1 j; dsimp only [nextSeq]
    split_ifs with hm0
    · rfl
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hjm : j ≤ m := hj.trans (by simp [max_eq_right hm1])
      exact Function.update_of_ne (by omega) _ _
  have hseq_agree : ∀ k m : ℕ, k ≤ m → ∀ j ≤ max 1 k, (seq m).1 j = (seq k).1 j := by
    intro k m hkm; induction hkm with
    | refl => intro _ _; rfl
    | @step m hkm ih =>
      intro j hj; exact (hseq_step m j (hj.trans (max_le_max le_rfl hkm))).trans (ih j hj)
  let a : ℕ → ℂ := fun n ↦ (seq n).1 n
  refine ⟨a, fun n hn ↦ ?_, fun N ↦ ?_⟩
  · simpa [a] using (seq n).2.1 n hn (le_max_right 1 n)
  · have hP : P (max 1 N) (seq (max 1 N)).1 :=
      (congrArg (fun k ↦ P k (seq (max 1 N)).1) (max_eq_right (le_max_left 1 N))).mp
        (seq (max 1 N)).2
    have hagree : ∀ j, 1 ≤ j → j ≤ max 1 N → (seq (max 1 N)).1 j = a j := fun j _ hj ↦
      hseq_agree j (max 1 N) hj j (le_max_right 1 j)
    exact isGenericPrefix_of_le (le_max_right 1 N)
      (isGenericPrefix_congr (fun _ _ _ ↦ rfl) hagree hP.2)

end Papers.arxiv_2211_05046
