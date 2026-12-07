module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Gauss's proof of
   Descartes's rule of signs", arXiv:2205.04249 (v2), https://arxiv.org/abs/2205.04249. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BudanFourier
public import Papers.arxiv_2205_04249.GaussProof
public import Papers.arxiv_2205_04249.SignVariation
public import Papers.arxiv_2205_04249.ZeroCounting

import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corollary of Descartes's Rule, Budan–Fourier Theorem, and Sharpness Counterexample

This module formalizes the remaining results of Section 2 (*Counting zeros*) of Melvyn B.
Nathanson, *Gauss's proof of Descartes's rule of signs* (`arXiv:2205.04249v2`,
`main.tex`, lines 465–516):

* The Corollary on `V_f^{(n)}(0) = 1` yielding a unique simple positive root
  (`corollary_unique_simple_positive_root`).
* The Descartes shift-difference identity on `(a, b]` expressing `Z_f(a, b]` as
  `V_f^{(n)}(a) - V_f^{(n)}(b) - (ν_g - ν_h)` (`descartes_difference_identity`).
* The Budan–Fourier theorem in both its sharp
  half-open `(a, b]` form (`theorem_budan_fourier_Ioc`, valid for all `f : ℝ[X]` and `a < b`) and
  its open `(a, b)` form under `f(b) ≠ 0` (`theorem_budan_fourier_Ioo`), together with the
  compiling counterexample `theorem_budan_fourier_open_interval_counterexample` showing that the
  open-interval statement in `arXiv:2205.04249v2` fails at `f(x) = x - 1` on `(0, 1)` when
  `f(b) = 0`.
* The implication from the Budan–Fourier theorem to Descartes's rule of signs
  (`descartes_of_budan_fourier`).
* Non-degenerate intended-domain sanity checks (`descartes_quartic_witness`,
  `corollary_unique_positive_root_witness`).

## Main declarations

* `Papers.arxiv_2205_04249.corollary_zeroCountPos_eq_one`,
  `Papers.arxiv_2205_04249.corollary_unique_simple_positive_root`: unique simple positive root
  when `V_f^{(n)}(0) = 1`.
* `Papers.arxiv_2205_04249.descartes_difference_identity`: shifted Descartes identity for
  `Z_f(a, b]`.
* `Papers.arxiv_2205_04249.theorem_budan_fourier_Ioc`,
  `Papers.arxiv_2205_04249.theorem_budan_fourier_Ioc_nat`,
  `Papers.arxiv_2205_04249.theorem_budan_fourier_Ioo`: sharp repaired forms of Theorem 2.
* `Papers.arxiv_2205_04249.theorem_budan_fourier_open_interval_counterexample`,
  `Papers.arxiv_2205_04249.not_budan_fourier_open_interval_unguarded`: counterexample and
  quantified disproof for the unguarded open-interval statement of Theorem 2 in
  `arXiv:2205.04249v2`.
* `Papers.arxiv_2205_04249.descartes_of_budan_fourier`: derivation of Descartes's rule of signs
  from the Budan–Fourier theorem.
* `Papers.arxiv_2205_04249.descartes_quartic_witness`,
  `Papers.arxiv_2205_04249.corollary_unique_positive_root_witness`: concrete non-degenerate
  witnesses.

## Source correspondence

* `main.tex` (`arXiv:2205.04249v2`, Section 2, lines 465–516):
  - Corollary (lines 465–476): `corollary_zeroCountPos_eq_one`,
    `corollary_unique_simple_positive_root`.
  - Lines 478–496: `descartes_difference_identity`.
  - Theorem 2 (, lines 502–508):
    `theorem_budan_fourier_Ioc`, `theorem_budan_fourier_Ioc_nat`, `theorem_budan_fourier_Ioo`,
    `theorem_budan_fourier_open_interval_counterexample`, and
    `not_budan_fourier_open_interval_unguarded`.
  - Line 510: `descartes_of_budan_fourier`.

## Formalization Notes

Theorem 2 (, lines 502–508 of `arXiv:2205.04249v2`)
states `Z_f(a, b) = V_f^{(n)}(a) - V_f^{(n)}(b) - ν` for a nonnegative even integer `ν` without
assuming `f(b) ≠ 0` (using the open interval `(a, b)` rather than `(a, b]`). See
`theorem_budan_fourier_open_interval_counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_04249

open Polynomial

/-! ### 1. Corollary on `V_f^{(n)}(0) = 1` -/

/-- **Corollary (zero-count form)**: if `V_f^{(n)}(0) = 1` for a real polynomial `f` with
`f.natDegree ≤ n`, then `Z_f(0, ∞) = 1`. -/
theorem corollary_zeroCountPos_eq_one {f : ℝ[X]} {n : ℕ} (hn : f.natDegree ≤ n)
    (hV : f.derivSignVariations n 0 = 1) :
    zeroCountPos f = 1 := by
  obtain ⟨ν, ⟨k, hk⟩, hEq⟩ := theorem_descartes_all f hn
  rw [hV] at hEq
  omega

/-- **Unique simple positive root when `V_f^{(n)}(0) = 1`**: if `V_f^{(n)}(0) = 1` for a real
polynomial `f` with `f.natDegree ≤ n`, then `f` has a unique positive root `λ`, and `λ` is a
simple root (`f.rootMultiplicity λ = 1`). -/
theorem corollary_unique_simple_positive_root {f : ℝ[X]} {n : ℕ} (hn : f.natDegree ≤ n)
    (hV : f.derivSignVariations n 0 = 1) :
    ∃ lam : ℝ, 0 < lam ∧ f.IsRoot lam ∧ f.rootMultiplicity lam = 1 ∧
      ∀ μ : ℝ, 0 < μ → f.IsRoot μ → μ = lam := by
  classical
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivSignVariations_zero] at hV
    omega
  have hcount : zeroCountPos f = 1 := corollary_zeroCountPos_eq_one hn hV
  have hcard : (f.roots.filter (0 < ·)).card = 1 := by
    rwa [zeroCountPos_def, Multiset.countP_eq_card_filter] at hcount
  obtain ⟨lam, hfilt⟩ := Multiset.card_eq_one.mp hcard
  have hmem_filt : lam ∈ f.roots.filter (0 < ·) := by
    rw [hfilt]
    exact Multiset.mem_singleton_self lam
  obtain ⟨hmem_roots, hlam_pos⟩ := Multiset.mem_filter.mp hmem_filt
  have hlam_root : f.IsRoot lam := isRoot_of_mem_roots hmem_roots
  have hmult : f.rootMultiplicity lam = 1 := by
    rw [← count_roots]
    have hcnt : Multiset.count lam (f.roots.filter (0 < ·)) = 1 := by
      rw [hfilt, Multiset.count_singleton_self]
    rw [Multiset.count_filter, ite_eq_left hlam_pos] at hcnt
    exact hcnt
  refine ⟨lam, hlam_pos, hlam_root, hmult, fun μ hμ_pos hμ_root ↦ ?_⟩
  have hμ_mem : μ ∈ f.roots.filter (0 < ·) :=
    Multiset.mem_filter.mpr ⟨(mem_roots hf_ne).mpr hμ_root, hμ_pos⟩
  rw [hfilt, Multiset.mem_singleton] at hμ_mem
  exact hμ_mem

/-! ### 2. Descartes Shift-Difference Identity on `(a, b]` -/

/-- **Shift-difference identity from Descartes's rule**: for any real polynomial `f`,
`n ≥ f.natDegree`, and `a < b`, applying Descartes's rule to `g(x) = f(x + a)` and
`h(x) = f(x + b)` yields nonnegative even integers `ν_g, ν_h` such that
`Z_f(a, ∞) = V_f^{(n)}(a) - ν_g`, `Z_f(b, ∞) = V_f^{(n)}(b) - ν_h`, and
`Z_f(a, b] = V_f^{(n)}(a) - V_f^{(n)}(b) - (ν_g - ν_h)`. -/
theorem descartes_difference_identity (f : ℝ[X]) {n : ℕ} (hn : f.natDegree ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∃ νg νh : ℕ, Even νg ∧ Even νh ∧
      (zeroCountGt f a : ℤ) = (f.derivSignVariations n a : ℤ) - (νg : ℤ) ∧
      (zeroCountGt f b : ℤ) = (f.derivSignVariations n b : ℤ) - (νh : ℤ) ∧
      (zeroCountIoc f a b : ℤ) =
        (f.derivSignVariations n a : ℤ) - (f.derivSignVariations n b : ℤ) -
          ((νg : ℤ) - (νh : ℤ)) := by
  have hdeg_a : (f.comp (X + C a)).natDegree ≤ n := by
    rwa [← taylor_apply, natDegree_taylor]
  have hdeg_b : (f.comp (X + C b)).natDegree ≤ n := by
    rwa [← taylor_apply, natDegree_taylor]
  obtain ⟨νg, hνg, hEq_a⟩ := theorem_descartes_all (f.comp (X + C a)) hdeg_a
  obtain ⟨νh, hνh, hEq_b⟩ := theorem_descartes_all (f.comp (X + C b)) hdeg_b
  rw [poly_derivSignVariations_shift, ← zeroCountGt_eq_zeroCountPos_comp_add_C] at hEq_a hEq_b
  have hsub := zeroCountIoc_eq_sub_zeroCountGt_int f hab
  refine ⟨νg, νh, hνg, hνh, by omega, by omega, by omega⟩

/-! ### 3. Budan–Fourier Theorem and Counterexample to the Unguarded Open-Interval Form -/

/-- **Counterexample to the unguarded open-interval Budan–Fourier statement**: for `f(x) = x - 1`
(degree `1`) and `a = 0 < b = 1`, we have `Z_f(0, 1) = 0`, `V_f^{(1)}(0) = 1`, and
`V_f^{(1)}(1) = 0`, so `V_f^{(1)}(0) - V_f^{(1)}(1) - Z_f(0, 1) = 1` is odd, and no nonnegative
even integer `ν` satisfies `Z_f(0, 1) = V_f^{(1)}(0) - V_f^{(1)}(1) - ν`. -/
theorem theorem_budan_fourier_open_interval_counterexample :
    let f : ℝ[X] := X - C 1
    f.natDegree = 1 ∧
      zeroCountIoo f 0 1 = 0 ∧
      f.derivSignVariations 1 0 = 1 ∧
      f.derivSignVariations 1 1 = 0 ∧
      ¬ ∃ ν : ℕ, Even ν ∧
        (zeroCountIoo f 0 1 : ℤ) =
          (f.derivSignVariations 1 0 : ℤ) - (f.derivSignVariations 1 1 : ℤ) - (ν : ℤ) := by
  intro f
  have hdeg : f.natDegree = 1 := natDegree_X_sub_C 1
  have hcount : zeroCountIoo f 0 1 = 0 := by
    rw [zeroCountIoo_def]
    have hroots : f.roots = {1} := roots_X_sub_C (1 : ℝ)
    rw [hroots]
    change Multiset.countP (fun r ↦ (0 : ℝ) < r ∧ r < 1) (1 ::ₘ 0) = 0
    rw [Multiset.countP_cons_of_neg _ (by norm_num), Multiset.countP_zero]
  have hV0 : f.derivSignVariations 1 0 = 1 := by
    rw [Polynomial.derivSignVariations_def]
    have hlist :
        ((List.range 2).map fun k ↦ (derivative^[k] f).eval 0) = [(-1 : ℝ), 1] := by
      simp [f, List.range_succ]
    rw [hlist, ← List.signVariations_map_sign]
    have hmap : ([(-1 : ℝ), 1]).map SignType.sign = [-1, 1] := by
      simp [sign_neg, sign_pos]
    rw [hmap]
    decide
  have hV1 : f.derivSignVariations 1 1 = 0 := by
    rw [Polynomial.derivSignVariations_def]
    have hlist :
        ((List.range 2).map fun k ↦ (derivative^[k] f).eval 1) = [(0 : ℝ), 1] := by
      simp [f, List.range_succ]
    rw [hlist, ← List.signVariations_map_sign]
    have hmap : ([(0 : ℝ), 1]).map SignType.sign = [0, 1] := by
      simp [sign_pos]
    rw [hmap]
    decide
  refine ⟨hdeg, hcount, hV0, hV1, ?_⟩
  rintro ⟨ν, ⟨k, hk⟩, hEq⟩
  rw [hcount, hV0, hV1] at hEq
  omega

/-- **Disproof of the unguarded open-interval Budan–Fourier statement**: the literal open-interval
form of Theorem 2 in `arXiv:2205.04249v2` fails even
under all standing hypotheses (`f ≠ 0`, `f(0) ≠ 0`, `deg f = n`, `a < b`). -/
theorem not_budan_fourier_open_interval_unguarded :
    ¬ ∀ (f : ℝ[X]) (n : ℕ), f ≠ 0 → f.eval 0 ≠ 0 → f.natDegree = n →
      ∀ a b : ℝ, a < b →
        ∃ ν : ℕ, Even ν ∧
          (zeroCountIoo f a b : ℤ) =
            (f.derivSignVariations n a : ℤ) - (f.derivSignVariations n b : ℤ) - (ν : ℤ) := by
  intro h
  obtain ⟨hdeg, _, _, _, hnot⟩ := theorem_budan_fourier_open_interval_counterexample
  have hf_ne : (X - C (1 : ℝ) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hf0 : (X - C (1 : ℝ) : ℝ[X]).eval 0 ≠ 0 := by norm_num
  exact hnot (h (X - C 1) 1 hf_ne hf0 hdeg 0 1 zero_lt_one)

/-- **Budan–Fourier theorem on half-open `(a, b]` (`ℕ` additive form)**: for every real
polynomial `f`, every `n ≥ f.natDegree`, and all `a < b`, there exists a nonnegative even
integer `ν` such that `Z_f(a, b] + ν + V_f^{(n)}(b) = V_f^{(n)}(a)`. -/
theorem theorem_budan_fourier_Ioc_nat (f : ℝ[X]) {n : ℕ} (hn : f.natDegree ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∃ ν : ℕ, Even ν ∧
      zeroCountIoc f a b + ν + f.derivSignVariations n b = f.derivSignVariations n a := by
  simpa only [zeroCountIoc_def] using Polynomial.budanFourier_Ioc f hn hab

/-- **Budan–Fourier theorem on half-open `(a, b]` (`ℤ` subtraction form)**: for every real
polynomial `f`, every `n ≥ f.natDegree`, and all `a < b`, there exists a nonnegative even
integer `ν` such that `Z_f(a, b] = V_f^{(n)}(a) - V_f^{(n)}(b) - ν`. -/
theorem theorem_budan_fourier_Ioc (f : ℝ[X]) {n : ℕ} (hn : f.natDegree ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∃ ν : ℕ, Even ν ∧
      (zeroCountIoc f a b : ℤ) =
        (f.derivSignVariations n a : ℤ) - (f.derivSignVariations n b : ℤ) - (ν : ℤ) := by
  simpa only [zeroCountIoc_def] using Polynomial.budanFourier_Ioc_int f hn hab

/-- **Budan–Fourier theorem on open `(a, b)` under `f(b) ≠ 0`**: for every real polynomial `f`,
every `n ≥ f.natDegree`, and all `a < b` with `f(b) ≠ 0`, there exists a nonnegative even
integer `ν` such that `Z_f(a, b) = V_f^{(n)}(a) - V_f^{(n)}(b) - ν`. -/
theorem theorem_budan_fourier_Ioo (f : ℝ[X]) {n : ℕ} (hn : f.natDegree ≤ n)
    {a b : ℝ} (hab : a < b) (hb : f.eval b ≠ 0) :
    ∃ ν : ℕ, Even ν ∧
      (zeroCountIoo f a b : ℤ) =
        (f.derivSignVariations n a : ℤ) - (f.derivSignVariations n b : ℤ) - (ν : ℤ) := by
  simpa only [zeroCountIoo_def] using
    Polynomial.budanFourier_Ioo_int_of_eval_ne_zero f hn hab hb

/-- **Budan–Fourier implies Descartes's rule of signs**: evaluating `theorem_budan_fourier_Ioc`
on `(0, M]` for sufficiently large `M` deduces Descartes's rule of signs directly. -/
theorem descartes_of_budan_fourier (f : ℝ[X]) {n : ℕ} (hn : f.natDegree ≤ n) :
    ∃ ν : ℕ, Even ν ∧
      (zeroCountPos f : ℤ) = (f.derivSignVariations n 0 : ℤ) - (ν : ℤ) := by
  classical
  obtain ⟨M₁, hM₁⟩ := Polynomial.derivSignVariations_eq_zero_eventually f n
  obtain ⟨M₂, hM₂⟩ := f.roots.toFinset.bddAbove
  let M : ℝ := max 1 (max (M₁ + 1) M₂)
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hVM : f.derivSignVariations n M = 0 :=
    hM₁ M (lt_of_lt_of_le (lt_add_one M₁) ((le_max_left (M₁ + 1) M₂).trans (le_max_right 1 _)))
  have hZ : zeroCountIoc f 0 M = zeroCountPos f := by
    rw [zeroCountIoc_def, zeroCountPos_def]
    refine Multiset.countP_congr rfl fun r hr ↦ ?_
    have hrM : r ≤ M :=
      (hM₂ (Multiset.mem_toFinset.mpr hr)).trans
        ((le_max_right (M₁ + 1) M₂).trans (le_max_right 1 _))
    simp [hrM]
  obtain ⟨ν, hν, hEq⟩ := theorem_budan_fourier_Ioc f hn hM_pos
  rw [hZ, hVM] at hEq
  exact ⟨ν, hν, by omega⟩

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate quartic witness exercising positive, negative, and nonreal complex roots
simultaneously: `f(x) = (x - 1)(x + 2)(x^2 + 1) = x^4 + x^3 - x^2 + x - 2` satisfies
`f(0) = -2 ≠ 0`, `deg(f) = 4`, `Z_f(0, ∞) = 1`, `Z_f(-∞, 0) = 1`, and `V_f^{(4)}(0) = 3`
(deficit `ν = 2`). -/
theorem descartes_quartic_witness :
    let f : ℝ[X] := (X - C 1) * (X + C 2) * (X ^ 2 + C 1)
    f.eval 0 ≠ 0 ∧ f.natDegree = 4 ∧ zeroCountPos f = 1 ∧ zeroCountNeg f = 1 ∧
      f.derivSignVariations 4 0 = 3 := by
  intro f
  have hf_expand : f = X ^ 4 + X ^ 3 - X ^ 2 + X - C 2 := by
    have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    simp only [f, map_one, h2]
    ring
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hf_expand]
    norm_num
  have hdeg : f.natDegree = 4 := by
    rw [hf_expand]
    compute_degree!
  have hq_ne : (X ^ 2 + C (1 : ℝ) : ℝ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun q : ℝ[X] ↦ q.eval 0) h
    norm_num at this
  have hq_roots : (X ^ 2 + C (1 : ℝ) : ℝ[X]).roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have h0 := isRoot_of_mem_roots hr
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at h0
    nlinarith [sq_nonneg r]
  have hroots : f.roots = {1, -2} := by
    have hlin : (X + C (2 : ℝ) : ℝ[X]) = X - C (-2) := by
      simp [sub_neg_eq_add]
    have h12 : (X - C (1 : ℝ)) * (X + C 2) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero 1) (hlin ▸ X_sub_C_ne_zero (-2))
    rw [show f = (X - C 1) * (X + C 2) * (X ^ 2 + C 1) from rfl,
      roots_mul (mul_ne_zero h12 hq_ne), roots_mul h12, hq_roots, add_zero,
      roots_X_sub_C, hlin, roots_X_sub_C]
    rfl
  have hpos : zeroCountPos f = 1 := by
    rw [zeroCountPos_def, hroots]
    change Multiset.countP (0 < ·) ((1 : ℝ) ::ₘ (-2 : ℝ) ::ₘ 0) = 1
    rw [Multiset.countP_cons_of_pos _ (by norm_num),
      Multiset.countP_cons_of_neg _ (by norm_num), Multiset.countP_zero]
  have hneg : zeroCountNeg f = 1 := by
    rw [zeroCountNeg_def, hroots]
    change Multiset.countP (· < 0) ((1 : ℝ) ::ₘ (-2 : ℝ) ::ₘ 0) = 1
    rw [Multiset.countP_cons_of_neg (p := (· < 0)) _ (by norm_num),
      Multiset.countP_cons_of_pos (p := (· < 0)) _ (by norm_num), Multiset.countP_zero]
  have hV : f.derivSignVariations 4 0 = 3 := by
    rw [derivSignVariations_eq_taylor_coeff_list, Polynomial.taylor_zero]
    have hlist : (List.range 5).map f.coeff = [(-2 : ℝ), 1, -1, 1, 1] := by
      simp [List.range_succ, hf_expand, coeff_X_pow, coeff_X]
    rw [hlist, ← List.signVariations_map_sign]
    have hmap : ([(-2 : ℝ), 1, -1, 1, 1]).map SignType.sign = [-1, 1, -1, 1, 1] := by
      simp [sign_neg, sign_pos]
    rw [hmap]
    decide
  exact ⟨hf0, hdeg, hpos, hneg, hV⟩

/-- Concrete witness for the `V_f^{(n)}(0) = 1` corollary: `g(x) = x^2 - 1` has
`V_g^{(2)}(0) = 1` and unique simple positive root `1`. -/
theorem corollary_unique_positive_root_witness :
    let g : ℝ[X] := X ^ 2 - C 1
    g.natDegree = 2 ∧ g.derivSignVariations 2 0 = 1 ∧
      g.IsRoot 1 ∧ g.rootMultiplicity 1 = 1 := by
  intro g
  have hdeg : g.natDegree = 2 := by
    simp only [g]
    compute_degree!
  have hV : g.derivSignVariations 2 0 = 1 := by
    rw [derivSignVariations_eq_taylor_coeff_list, Polynomial.taylor_zero]
    have hlist : (List.range 3).map g.coeff = [(-1 : ℝ), 0, 1] := by
      simp [List.range_succ, g, coeff_X_pow, coeff_one]
    rw [hlist, ← List.signVariations_map_sign]
    have hmap : ([(-1 : ℝ), 0, 1]).map SignType.sign = [-1, 0, 1] := by
      simp [sign_neg, sign_pos]
    rw [hmap]
    decide
  obtain ⟨lam, hpos, hroot, hmult, huniq⟩ :=
    corollary_unique_simple_positive_root (n := 2) hdeg.le hV
  have h1_root : g.IsRoot 1 := by
    simp [g, IsRoot]
  have hlam : lam = 1 := (huniq 1 zero_lt_one h1_root).symm
  subst hlam
  exact ⟨hdeg, hV, hroot, hmult⟩

end Papers.arxiv_2205_04249
