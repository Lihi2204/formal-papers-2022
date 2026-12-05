module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Pébay, J. Maurice Rojas, David C.
   Thompson, "Sturm's Theorem with Endpoints", arXiv:2208.07904 (v1),
   https://arxiv.org/abs/2208.07904. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_07904.Basic
public import Papers.arxiv_2208_07904.KeyLemma

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Sturm.OneSided
import TauCeti.Algebra.Polynomial.Sturm.Sequence
import TauCeti.Algebra.Polynomial.Sturm.Signs
import TauCeti.Algebra.Polynomial.Sturm.Variation

/-!
# Refined Sturm's Theorem with Endpoints and Worked Examples

This module formalizes Theorem 1.2 (`\label{thm:sturm}`, Refined Sturm's Theorem) and
Examples 1.1 and 1.3 from Section 1 of Philippe Pébay, J. Maurice Rojas,
and David C. Thompson, *"Sturm's Theorem with Endpoints"* (`arXiv:2208.07904v1`).

## Main results

* `Papers.arxiv_2208_07904.sturmVariations_eq_zero_of_multiple_root` (Theorem 1.2(2)):
  if $f(c) = f'(c) = 0$, then $V_f(c) = 0$.
* `Papers.arxiv_2208_07904.refined_sturm_theorem_halfOpen` and
  `Papers.arxiv_2208_07904.refined_sturm_theorem_halfOpen_nat` (Theorem 1.2(1)):
  for any $f \in \mathbb{R}[X] \setminus \{0\}$ and $a \le b$ such that neither $a$ nor $b$ is a
  multiple root of $f$, $N_f(a, b] = V_f(a) - V_f(b)$.
* `Papers.arxiv_2208_07904.refined_sturm_theorem`: combined statement of Theorem 1.2(1)–(2),
  including monotonicity $V_f(b) \le V_f(a)$ and signed-integer equality.
* `Papers.arxiv_2208_07904.refined_sturm_theorem_nonvacuous`: unconditional non-vacuity witness
  instantiating both parts of Theorem 1.2 (including simple roots at both endpoints).
* `Papers.arxiv_2208_07904.example_bad_sturmSequence`, `example_bad_signs_and_variations`,
  `example_bad_root_count`, `example_bad_intended_interval_root_count`,
  `disproof_example_bad_literal`: formalization and errata disproof for Example 1.1
  ($f(x) = x^4 - 2x^2 + 1$).
* `Papers.arxiv_2208_07904.example_cubic_roots`, `example_cubic_sturmSequence`,
  `example_cubic_variations_and_endpoints`, `disproof_example_cubic_roots_literal`:
  formalization and errata disproof for Example 1.3 ($f(x) = x^3 - 5x^2 + 7x - 3$).
* `Papers.arxiv_2208_07904.counterexample_lemma_common_multiple_literal`: counterexample on
  $f(x) = (x - 1)^2(x - 3)$, $g(x) = x - 1$ refuting Lemma 1.4(2)'s literal formula
  $P_f = \frac{1}{g} P_{f/g}$, the scaling-corrected $g \cdot P_{f/g}$, and sign-vector
  factorization at $c = 21 / 10$.

## Source correspondence

* Example 1.1 (`main.tex:175-184`): `example_bad_sturmSequence`, `example_bad_signs_and_variations`,
  `example_bad_root_count`, `example_bad_intended_interval_root_count`,
  `disproof_example_bad_literal`.
* Theorem 1.2 (`main.tex:188-205`): `refined_sturm_theorem_halfOpen`,
  `refined_sturm_theorem_halfOpen_nat`, `sturmVariations_eq_zero_of_multiple_root`,
  `refined_sturm_theorem`, `refined_sturm_theorem_nonvacuous`.
* Example 1.3 (`main.tex:214-226`): `example_cubic_roots`, `example_cubic_sturmSequence`,
  `example_cubic_variations_and_endpoints`, `disproof_example_cubic_roots_literal`.

## Formalization Notes

* In Example 1.1 (`main.tex:175-184`), the text evaluates $P_f$ at $-2$ and $0$ with sign vectors
  truncated to three entries $(1, -1, 1)$ and $(1, 0, -1)$ (omitting the two trailing zeros of
  the 5-element sequence $P_f$) and states that $-1$ is the only root in $(-2, 1]$ (an interval
  endpoint typo for $(-2, 0]$, since $1 \in (-2, 1]$ is also a root of $f(x) = (x - 1)^2(x + 1)^2$).
* In Example 1.3 (`main.tex:215-216`), the text states that the roots of
  $f(x_1) := x_1^3 - 5x_1^2 + 7x_1 - 3$ are $\{2, 3\}$ with $2$ a multiple root and $1$ a simple
  root, whereas $f(x_1) = (x_1 - 1)^2(x_1 - 3)$ has roots $\{1, 3\}$ with $1$ a multiple root
  and $3$ a simple root (as confirmed by lines 221–225 of the paper itself).
* In Lemma 1.4(2) (`main.tex:251-253` and `main.tex:346-352`), the paper claims
  $P_f = \frac{1}{g} P_{f/g}$ and $\sigma(P_f(c)) = \sigma(g(c)) \sigma(P_{f/g}(c))$; on
  $f(x) = (x - 1)^2(x - 3)$ and $g(x) = x - 1$, $p_1(x) = (x - 1)(3x - 7) \neq (x - 1)(2x - 4) =
  g(x)(f/g)'(x)$, and at $c = 21 / 10$, $\sigma(p_1(c)) = -1 \neq 1 = \sigma(g(c))
  \sigma((f/g)'(c))$.
-/

public section

namespace Papers.arxiv_2208_07904

open Polynomial

/-- Vanishing of Sturm sign alternations at a multiple root: if $f(c) = f'(c) = 0$, then
$V_f(c) = 0$. -/
theorem sturmVariations_eq_zero_of_multiple_root (f : ℝ[X]) {c : ℝ}
    (hfc : f.eval c = 0) (hdfc : (derivative f).eval c = 0) :
    sturmVariations f c = 0 := by
  have hall : ∀ j, (sturmPoly f j).eval c = 0 := by
    intro j
    rcases j with _ | _ | j
    · exact hfc
    · exact hdfc
    · exact propagation_of_zeroes (i := 0) hfc hdfc (by omega)
  rw [sturmVariations_eq_signVariationsAt, ← TauCeti.Sturm.signVariationsAt_filter_eval_ne_zero,
    List.filter_eq_nil_iff.mpr, TauCeti.Sturm.signVariationsAt_nil]
  intro q hq
  rw [sturmSequence_def, List.mem_map] at hq
  obtain ⟨j, _, rfl⟩ := hq
  simp [hall j]

/-- Helper: the last element of `Polynomial.sturmSeq p q` divides both `p` and `q`. -/
private theorem getLast?_sturmSeq_dvd_aux :
    ∀ (n : ℕ) {p q s : ℝ[X]}, p ≠ 0 → (if q = 0 then 0 else q.natDegree + 1) ≤ n →
      (Polynomial.sturmSeq p q).getLast? = some s → s ∣ p ∧ s ∣ q
  | 0, p, q, s, hp, hn, hs => by
    have hq : q = 0 := by
      by_contra hne
      simp [hne] at hn
    subst hq
    have hps : p = s := by simpa [Polynomial.sturmSeq_zero_right, hp] using hs
    subst hps
    exact ⟨dvd_rfl, dvd_zero _⟩
  | n + 1, p, q, s, hp, hn, hs => by
    rcases eq_or_ne q 0 with rfl | hq
    · have hps : p = s := by simpa [Polynomial.sturmSeq_zero_right, hp] using hs
      subst hps
      exact ⟨dvd_rfl, dvd_zero _⟩
    · have hdeg : (if -p % q = 0 then 0 else (-p % q).natDegree + 1) ≤ n := by
        split_ifs with hr
        · exact Nat.zero_le n
        · have hlt := Polynomial.natDegree_lt_natDegree hr (Polynomial.degree_mod_lt (-p) hq)
          simp only [hq, ↓reduceIte] at hn
          omega
      rw [Polynomial.sturmSeq_cons hp] at hs
      rcases hseq : Polynomial.sturmSeq q (-p % q) with _ | ⟨x, xs⟩
      · have hh : (Polynomial.sturmSeq q (-p % q)).head? = some q :=
          Polynomial.head?_sturmSeq hq
        rw [hseq] at hh
        simp at hh
      · rw [hseq] at hs
        have hs' : (Polynomial.sturmSeq q (-p % q)).getLast? = some s := by
          rw [hseq]
          exact hs
        obtain ⟨hsq, hsr⟩ := getLast?_sturmSeq_dvd_aux n hq hdeg hs'
        refine ⟨?_, hsq⟩
        have hdiv := EuclideanDomain.div_add_mod (-p) q
        have hdvdp : s ∣ -p := by
          rw [← hdiv]
          exact dvd_add (dvd_mul_of_dvd_left hsq _) hsr
        exact dvd_neg.mp hdvdp

/-- Helper: for any nonzero polynomial `p` and arbitrary `q` with `p.eval r ≠ 0`,
`signVariationsAt` of `Polynomial.sturmSeq p q` is locally constant in a punctured
neighborhood of `r`. -/
private theorem exists_punctured_signVariationsAt_sturmSeq_eq {p q : ℝ[X]} (hp : p ≠ 0)
    {r : ℝ} (hpr : p.eval r ≠ 0) :
    ∃ δ > 0, ∀ a, 0 < |a - r| → |a - r| < δ →
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p q) a =
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p q) r := by
  classical
  set cs := Polynomial.sturmSeq p q
  have hne_poly : ∀ s ∈ cs, s ≠ 0 := fun s hs => Polynomial.ne_zero_of_mem_sturmSeq hs
  let Rset : Finset ℝ := (cs.toFinset.biUnion (fun s => s.roots.toFinset)).erase r
  have hroot_avoid : ∃ δ₁ > 0, ∀ a, 0 < |a - r| → |a - r| < δ₁ → ∀ s ∈ cs, s.eval a ≠ 0 := by
    by_cases hR : Rset.Nonempty
    · let dists := Rset.image (fun x => |x - r|)
      have hdists : dists.Nonempty := hR.image _
      refine ⟨dists.min' hdists, ?_, ?_⟩
      · exact (Finset.lt_min'_iff dists hdists).mpr fun d hd => by
          rw [Finset.mem_image] at hd
          obtain ⟨x, hx, rfl⟩ := hd
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx))
      · intro a ha0 had s hs hza
        have har : a ≠ r := sub_ne_zero.mp (abs_pos.mp ha0)
        have haR : a ∈ Rset := by
          rw [Finset.mem_erase, Finset.mem_biUnion]
          exact ⟨har, s, List.mem_toFinset.mpr hs,
            Multiset.mem_toFinset.mpr ((mem_roots (hne_poly s hs)).mpr hza)⟩
        have hle := Finset.min'_le dists |a - r| (Finset.mem_image_of_mem _ haR)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      refine ⟨1, zero_lt_one, fun a ha0 _ s hs hza => ?_⟩
      have har : a ≠ r := sub_ne_zero.mp (abs_pos.mp ha0)
      have haR : a ∈ Rset := by
        rw [Finset.mem_erase, Finset.mem_biUnion]
        exact ⟨har, s, List.mem_toFinset.mpr hs,
          Multiset.mem_toFinset.mpr ((mem_roots (hne_poly s hs)).mpr hza)⟩
      rw [hR] at haR
      exact Finset.notMem_empty a haR
  let nzList := cs.filter (fun s => decide (s.eval r ≠ 0))
  have hcont : ∃ δ₂ > 0, ∀ a, |a - r| < δ₂ →
      ∀ s ∈ cs, s.eval r ≠ 0 → SignType.sign (s.eval a) = SignType.sign (s.eval r) := by
    have hforall : ∀ s ∈ nzList,
        ∃ δ > 0, ∀ a, |a - r| < δ → SignType.sign (s.eval a) = SignType.sign (s.eval r) := by
      intro s hs
      have hsr : s.eval r ≠ 0 := by
        simp only [nzList, List.mem_filter, decide_eq_true_eq] at hs
        exact hs.2
      obtain ⟨δ, hδ, hsign⟩ := exists_realSign_eval_eq_of_eval_ne_zero s hsr
      refine ⟨δ, hδ, fun a ha => ?_⟩
      have h1 := hsign a ha
      rw [realSign_eq_signType, realSign_eq_signType] at h1
      have h2 := Int.cast_inj.mp h1
      cases ha_s : SignType.sign (s.eval a) <;> cases hr_s : SignType.sign (s.eval r) <;>
        simp [ha_s, hr_s] at h2 ⊢
    choose δfun hδpos hδsign using hforall
    by_cases hnz : nzList = []
    · refine ⟨1, zero_lt_one, fun a _ s hs hsr => ?_⟩
      have hmem : s ∈ nzList := List.mem_filter.mpr ⟨hs, decide_eq_true hsr⟩
      rw [hnz] at hmem
      cases hmem
    · let deltas : Finset ℝ := nzList.attach.toFinset.image (fun x => δfun x.1 x.2)
      have hdeltas : deltas.Nonempty := by
        rcases h : nzList with _ | ⟨x, xs⟩
        · exact absurd h hnz
        · have hxmem : x ∈ nzList := by simp [h]
          exact ⟨δfun x hxmem, Finset.mem_image_of_mem _
            (List.mem_toFinset.mpr (List.mem_attach _ ⟨x, hxmem⟩))⟩
      refine ⟨deltas.min' hdeltas, ?_, ?_⟩
      · exact (Finset.lt_min'_iff deltas hdeltas).mpr fun d hd => by
          rw [Finset.mem_image] at hd
          obtain ⟨x, _, rfl⟩ := hd
          exact hδpos x.1 x.2
      · intro a ha s hs hsr
        have hmem : s ∈ nzList := List.mem_filter.mpr ⟨hs, decide_eq_true hsr⟩
        have hle := Finset.min'_le deltas (δfun s hmem)
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_attach _ ⟨s, hmem⟩)))
        exact hδsign s hmem a (lt_of_lt_of_le ha hle)
  obtain ⟨δ₁, hδ₁, havoid⟩ := hroot_avoid
  obtain ⟨δ₂, hδ₂, hsame⟩ := hcont
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha0 had => ?_⟩
  apply TauCeti.Sturm.signVariationsAt_eq_of_alternate cs a r
  · exact havoid a ha0 (lt_of_lt_of_le had (min_le_left _ _))
  · intro s hs
    rw [Polynomial.head?_sturmSeq hp] at hs
    cases hs
    exact hpr
  · intro s hs
    have hdvd :=
      (getLast?_sturmSeq_dvd_aux (if q = 0 then 0 else q.natDegree + 1) hp le_rfl hs).1
    intro hsr
    obtain ⟨u, hu⟩ := hdvd
    apply hpr
    rw [hu, eval_mul, hsr, zero_mul]
  · intro i q0 q1 q2 h0 h1 h2 hq1r
    have heq := Polynomial.eq_neg_mod_of_getElem?_sturmSeq h0 h1 h2
    have hq2r : q2.eval r ≠ 0 := by
      intro hq2z
      have hback : ∀ d,
          (∀ s, cs[i - d]? = some s → s.eval r = 0) ∧
          (∀ s, cs[i - d + 1]? = some s → s.eval r = 0) := by
        intro d
        induction d with
        | zero =>
          refine ⟨?_, ?_⟩
          · intro s hs
            simp only [Nat.sub_zero] at hs
            have hq0eq : s = q0 := Option.some.inj (hs.symm.trans h0)
            subst hq0eq
            have hdiv := EuclideanDomain.div_add_mod s q1
            have hev := congrArg (eval r) hdiv
            have hmodr : (s % q1).eval r = 0 := by
              rw [heq, neg_mod, eval_neg, neg_eq_zero] at hq2z
              exact hq2z
            simp only [eval_add, eval_mul, hq1r, hmodr, add_zero] at hev
            linarith
          · intro s hs
            simp only [Nat.sub_zero] at hs
            have hq1eq : s = q1 := Option.some.inj (hs.symm.trans h1)
            rwa [hq1eq]
        | succ d ih =>
          by_cases hdi : i ≤ d
          · have heq1 : i - (d + 1) = i - d := by omega
            rw [heq1]
            exact ih
          · have heq1 : i - (d + 1) + 1 = i - d := by omega
            have heq2 : i - (d + 1) + 2 = i - d + 1 := by omega
            have hlt_i : i + 1 < cs.length := (List.getElem?_eq_some_iff.mp h1).1
            refine ⟨?_, ?_⟩
            · intro s0 hs0
              have hs1 : cs[i - d]? = some cs[i - d] :=
                List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
              have hs2 : cs[i - d + 1]? = some cs[i - d + 1] :=
                List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
              have hs1r : cs[i - d].eval r = 0 := ih.1 _ hs1
              have hs2r : cs[i - d + 1].eval r = 0 := ih.2 _ hs2
              have hrel := Polynomial.eq_neg_mod_of_getElem?_sturmSeq hs0
                (by rw [heq1]; exact hs1) (by rw [heq2]; exact hs2)
              have hdiv := EuclideanDomain.div_add_mod s0 cs[i - d]
              have hev := congrArg (eval r) hdiv
              have hmodr : (s0 % cs[i - d]).eval r = 0 := by
                rw [hrel, neg_mod, eval_neg, neg_eq_zero] at hs2r
                exact hs2r
              simp only [eval_add, eval_mul, hs1r, hmodr, add_zero] at hev
              linarith
            · rw [heq1]
              exact ih.1
      have h0p : cs[0]? = some p := by
        simpa [cs, List.head?_eq_getElem?] using Polynomial.head?_sturmSeq hp
      exact hpr ((hback i).1 p (by simpa using h0p))
    have hdiv := EuclideanDomain.div_add_mod q0 q1
    have hev := congrArg (eval r) hdiv
    have hq0r : q0.eval r = -q2.eval r := by
      have hmodr : (q0 % q1).eval r = -q2.eval r := by
        rw [heq, neg_mod, eval_neg, neg_neg]
      simp only [eval_add, eval_mul, hq1r, hmodr] at hev
      linarith
    rw [hq0r]
    nlinarith [sq_pos_of_ne_zero hq2r]
  · exact fun s hs hsr => hsame a (lt_of_lt_of_le had (min_le_right _ _)) s hs hsr

/-- Helper: when `p.eval r ≠ 0`, both one-sided variation counts of `Polynomial.sturmSeq p q`
equal `TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p q) r`. -/
private theorem signVariationsOneSided_sturmSeq_of_eval_ne_zero {p q : ℝ[X]} (hp : p ≠ 0)
    {r : ℝ} (hpr : p.eval r ≠ 0) :
    TauCeti.Sturm.signVariationsLeft (Polynomial.sturmSeq p q) r =
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p q) r ∧
    TauCeti.Sturm.signVariationsRight (Polynomial.sturmSeq p q) r =
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p q) r := by
  obtain ⟨δ, hδ, hpunct⟩ := exists_punctured_signVariationsAt_sturmSeq_eq (q := q) hp hpr
  obtain ⟨l, hlr, hl⟩ := TauCeti.Sturm.exists_signVariationsLeft (Polynomial.sturmSeq p q) r
  obtain ⟨u, hru, hu⟩ := TauCeti.Sturm.exists_signVariationsRight (Polynomial.sturmSeq p q) r
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxl, hxr⟩ := exists_between (max_lt hlr (sub_lt_self r hδ))
    have hx1 : l < x := lt_of_le_of_lt (le_max_left _ _) hxl
    have hx2 : r - δ < x := lt_of_le_of_lt (le_max_right _ _) hxl
    have hdist : 0 < |x - r| := abs_pos.mpr (sub_ne_zero.mpr hxr.ne)
    have hltδ : |x - r| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    rw [← hl x ⟨hx1, hxr⟩, hpunct x hdist hltδ]
  · obtain ⟨x, hrx, hxu⟩ := exists_between (lt_min hru (lt_add_of_pos_right r hδ))
    have hx1 : x < u := lt_of_lt_of_le hxu (min_le_left _ _)
    have hx2 : x < r + δ := lt_of_lt_of_le hxu (min_le_right _ _)
    have hdist : 0 < |x - r| := abs_pos.mpr (sub_ne_zero.mpr hrx.ne')
    have hltδ : |x - r| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    rw [← hu x ⟨hrx, hx1⟩, hpunct x hdist hltδ]

/-- Helper: at a simple root `r` of `f` (`f.eval r = 0` and `(derivative f).eval r ≠ 0`),
`signVariationsLeft (sturmSeq f f') r = sturmVariations f r + 1` and
`signVariationsRight (sturmSeq f f') r = sturmVariations f r`. -/
private theorem signVariationsOneSided_sturmSeq_of_isSimpleRoot {f : ℝ[X]} (hf : f ≠ 0)
    {r : ℝ} (hr : IsSimpleRoot f r) :
    TauCeti.Sturm.signVariationsLeft (Polynomial.sturmSeq f (derivative f)) r =
      sturmVariations f r + 1 ∧
    TauCeti.Sturm.signVariationsRight (Polynomial.sturmSeq f (derivative f)) r =
      sturmVariations f r := by
  obtain ⟨hfr, hdfr⟩ := hr
  have hdf_ne : derivative f ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at hdfr
    exact hdfr rfl
  obtain ⟨δ₁, hδ₁, hloc⟩ := sign_alternation_simple_root hfr hdfr
  obtain ⟨δ₂, hδ₂, hpunct⟩ := exists_punctured_signVariationsAt_sturmSeq_eq
    (q := -f % derivative f) hdf_ne hdfr
  obtain ⟨δ₃, hδ₃, hderiv_sign⟩ := exists_realSign_eval_eq_of_eval_ne_zero (derivative f) hdfr
  obtain ⟨l, hlr, hl⟩ := TauCeti.Sturm.exists_signVariationsLeft
    (Polynomial.sturmSeq f (derivative f)) r
  obtain ⟨u, hru, hu⟩ := TauCeti.Sturm.exists_signVariationsRight
    (Polynomial.sturmSeq f (derivative f)) r
  have hvar_r : sturmVariations f r =
      TauCeti.Sturm.signVariationsAt
        (Polynomial.sturmSeq (derivative f) (-f % derivative f)) r := by
    rw [sturmVariations_eq_sturmSeq hf r,
      TauCeti.Sturm.signVariationsAt_sturmSeq_eq_of_eval_eq_zero hfr]
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxl, hxr⟩ := exists_between (max_lt hlr (sub_lt_self r hδ))
    have hx1 : l < x := lt_of_le_of_lt (le_max_left _ _) hxl
    have hx2 : r - δ < x := lt_of_le_of_lt (le_max_right _ _) hxl
    set ε := r - x
    have hε0 : 0 < ε := sub_pos.mpr hxr
    have hεδ : ε < δ := by linarith
    have hx_eq : x = r - ε := by ring
    have hdist : 0 < |x - r| := abs_pos.mpr (sub_ne_zero.mpr hxr.ne)
    have hltδ : |x - r| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    have hdfx_ne : (derivative f).eval x ≠ 0 := by
      intro hdfz
      have hs := hderiv_sign x (lt_of_lt_of_le hltδ
        (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [hdfz, realSign_zero] at hs
      rcases lt_trichotomy ((derivative f).eval r) 0 with hn | hz | hp
      · rw [realSign_neg hn] at hs; norm_num at hs
      · exact hdfr hz
      · rw [realSign_pos hp] at hs; norm_num at hs
    have hsign_opp := (hloc ε hε0 (lt_of_lt_of_le hεδ (min_le_left _ _))).1
    simp only [sturmPoly_zero, sturmPoly_one, ← hx_eq] at hsign_opp
    have hfx_ne : f.eval x ≠ 0 := by
      intro hfz
      rw [hfz, realSign_zero] at hsign_opp
      rcases lt_trichotomy ((derivative f).eval x) 0 with hn | hz | hp
      · rw [realSign_neg hn] at hsign_opp; norm_num at hsign_opp
      · exact hdfx_ne hz
      · rw [realSign_pos hp] at hsign_opp; norm_num at hsign_opp
    have hsign_neq : SignType.sign (f.eval x) ≠ SignType.sign ((derivative f).eval x) := by
      intro hseq
      have hcast : realSign (f.eval x) = realSign ((derivative f).eval x) := by
        rw [realSign_eq_signType, realSign_eq_signType, hseq]
      rw [hsign_opp] at hcast
      have hzero : realSign ((derivative f).eval x) = 0 := by linarith
      rcases lt_trichotomy ((derivative f).eval x) 0 with hn | hz | hp
      · rw [realSign_neg hn] at hzero; norm_num at hzero
      · exact hdfx_ne hz
      · rw [realSign_pos hp] at hzero; norm_num at hzero
    rw [← hl x ⟨hx1, hxr⟩,
      TauCeti.Sturm.signVariationsAt_sturmSeq_eq_add_of_eval_ne_zero hfx_ne hdfx_ne,
      hpunct x hdist (lt_of_lt_of_le hltδ (le_trans (min_le_right _ _) (min_le_left _ _))),
      ← hvar_r]
    simp only [hsign_neq, ↓reduceIte]
  · obtain ⟨x, hrx, hxu⟩ := exists_between (lt_min hru (lt_add_of_pos_right r hδ))
    have hx1 : x < u := lt_of_lt_of_le hxu (min_le_left _ _)
    have hx2 : x < r + δ := lt_of_lt_of_le hxu (min_le_right _ _)
    set ε := x - r
    have hε0 : 0 < ε := sub_pos.mpr hrx
    have hεδ : ε < δ := by linarith
    have hx_eq : x = r + ε := by ring
    have hdist : 0 < |x - r| := abs_pos.mpr (sub_ne_zero.mpr hrx.ne')
    have hltδ : |x - r| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    have hdfx_ne : (derivative f).eval x ≠ 0 := by
      intro hdfz
      have hs := hderiv_sign x (lt_of_lt_of_le hltδ
        (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [hdfz, realSign_zero] at hs
      rcases lt_trichotomy ((derivative f).eval r) 0 with hn | hz | hp
      · rw [realSign_neg hn] at hs; norm_num at hs
      · exact hdfr hz
      · rw [realSign_pos hp] at hs; norm_num at hs
    have hsign_eq := (hloc ε hε0 (lt_of_lt_of_le hεδ (min_le_left _ _))).2
    simp only [sturmPoly_zero, sturmPoly_one, ← hx_eq] at hsign_eq
    have hfx_ne : f.eval x ≠ 0 := by
      intro hfz
      rw [hfz, realSign_zero] at hsign_eq
      rcases lt_trichotomy ((derivative f).eval x) 0 with hn | hz | hp
      · rw [realSign_neg hn] at hsign_eq; norm_num at hsign_eq
      · exact hdfx_ne hz
      · rw [realSign_pos hp] at hsign_eq; norm_num at hsign_eq
    have hsign_same : SignType.sign (f.eval x) = SignType.sign ((derivative f).eval x) := by
      rw [realSign_eq_signType, realSign_eq_signType] at hsign_eq
      have hsign_int := Int.cast_inj.mp hsign_eq
      cases h1 : SignType.sign (f.eval x) <;> cases h2 : SignType.sign ((derivative f).eval x) <;>
        simp [h1, h2] at hsign_int ⊢
    rw [← hu x ⟨hrx, hx1⟩,
      TauCeti.Sturm.signVariationsAt_sturmSeq_eq_add_of_eval_ne_zero hfx_ne hdfx_ne,
      hpunct x hdist (lt_of_lt_of_le hltδ (le_trans (min_le_right _ _) (min_le_left _ _))),
      ← hvar_r]
    simp only [hsign_same, ↓reduceIte, add_zero]

/-- Refined Sturm's Theorem (signed-integer form): for any $f \in \mathbb{R}[X] \setminus \{0\}$
and any $a \le b$ such that neither $a$ nor $b$ is a multiple root of $f$, the number of
distinct real roots $N_f(a, b]$ in $(a, b]$ equals $V_f(a) - V_f(b)$. -/
theorem refined_sturm_theorem_halfOpen {f : ℝ[X]} (hf : f ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (ha : ¬IsMultipleRoot f a) (hb : ¬IsMultipleRoot f b) :
    (halfOpenRootCount f a b : ℤ) = (sturmVariations f a : ℤ) - (sturmVariations f b : ℤ) := by
  classical
  have htau := TauCeti.Sturm.card_roots_toFinset_Ioc hf hab
  rw [← halfOpenRootCount_def] at htau
  have hleft : (TauCeti.Sturm.signVariationsRight (Polynomial.sturmSeq f (derivative f)) a : ℤ) =
      (sturmVariations f a : ℤ) := by
    by_cases hfa : f.eval a = 0
    · have hsimp : IsSimpleRoot f a := ⟨hfa, fun hda => ha ⟨hfa, hda⟩⟩
      rw [(signVariationsOneSided_sturmSeq_of_isSimpleRoot hf hsimp).2]
    · rw [(signVariationsOneSided_sturmSeq_of_eval_ne_zero hf hfa).2,
        sturmVariations_eq_sturmSeq hf a]
  have hright : (TauCeti.Sturm.signVariationsLeft (Polynomial.sturmSeq f (derivative f)) b : ℤ) -
      (if f.eval b = 0 then 1 else 0) = (sturmVariations f b : ℤ) := by
    by_cases hfb : f.eval b = 0
    · have hsimp : IsSimpleRoot f b := ⟨hfb, fun hdb => hb ⟨hfb, hdb⟩⟩
      rw [(signVariationsOneSided_sturmSeq_of_isSimpleRoot hf hsimp).1]
      simp only [hfb, ↓reduceIte]
      push_cast
      ring
    · rw [(signVariationsOneSided_sturmSeq_of_eval_ne_zero hf hfb).1,
        sturmVariations_eq_sturmSeq hf b]
      simp only [hfb, ↓reduceIte]
      ring
  linarith

/-- Refined Sturm's Theorem (natural-number subtraction form): for any
$f \in \mathbb{R}[X] \setminus \{0\}$ and any $a \le b$ such that neither $a$ nor $b$ is a
multiple root of $f$, $N_f(a, b] = V_f(a) - V_f(b)$. -/
theorem refined_sturm_theorem_halfOpen_nat {f : ℝ[X]} (hf : f ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (ha : ¬IsMultipleRoot f a) (hb : ¬IsMultipleRoot f b) :
    halfOpenRootCount f a b = sturmVariations f a - sturmVariations f b := by
  have hz := refined_sturm_theorem_halfOpen hf hab ha hb
  omega

/-- Refined Sturm's Theorem (combined statement, Theorem 1.2): for any
$f \in \mathbb{R}[X] \setminus \{0\}$ and any $a, b \in \mathbb{R}$ with $a \le b$:
1. If neither $a$ nor $b$ is a multiple root of $f$, then $V_f(b) \le V_f(a)$ and
   $N_f(a, b] = V_f(a) - V_f(b)$ (both in $\mathbb{N}$ and in $\mathbb{Z}$).
2. If $f(c) = f'(c) = 0$, then $V_f(c) = 0$. -/
theorem refined_sturm_theorem {f : ℝ[X]} (hf : f ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (¬IsMultipleRoot f a → ¬IsMultipleRoot f b →
      sturmVariations f b ≤ sturmVariations f a ∧
      halfOpenRootCount f a b = sturmVariations f a - sturmVariations f b ∧
      (halfOpenRootCount f a b : ℤ) = (sturmVariations f a : ℤ) - (sturmVariations f b : ℤ)) ∧
    (∀ c : ℝ, f.eval c = 0 → (derivative f).eval c = 0 → sturmVariations f c = 0) := by
  refine ⟨fun ha hb => ?_, fun _ hfc hdfc => sturmVariations_eq_zero_of_multiple_root f hfc hdfc⟩
  have hz := refined_sturm_theorem_halfOpen hf hab ha hb
  exact ⟨by omega, by omega, hz⟩

/-! ### Worked Examples and Counterexample -/

/-- Helper: if `p = q * d + r` with `d ≠ 0` and `r.degree < d.degree`, then `p % d = r`. -/
private lemma mod_eq_of_div_add_rem {p d q r : ℝ[X]} (hd : d ≠ 0) (heq : p = q * d + r)
    (hdeg : r.degree < d.degree) : p % d = r := by
  have hdiv := EuclideanDomain.div_add_mod p d
  have hsub : d * (q - p / d) = p % d - r := by
    linear_combination -hdiv - heq
  by_contra hne
  have hdiff_ne : p % d - r ≠ 0 := sub_ne_zero.mpr hne
  have hq_ne : q - p / d ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hsub
    exact hdiff_ne hsub.symm
  have hlt1 : (p % d).degree < d.degree := Polynomial.degree_mod_lt p hd
  have hlt2 : (p % d - r).degree < d.degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt1 hdeg)
  have hge : d.degree ≤ (d * (q - p / d)).degree := by
    rw [Polynomial.degree_mul]
    exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hq_ne)
  rw [hsub] at hge
  exact not_lt_of_ge hge hlt2

/-- The quartic polynomial $f_{\mathrm{bad}}(x) = x^4 - 2x^2 + 1 = (x - 1)^2(x + 1)^2$. -/
noncomputable def exampleBadPoly : ℝ[X] :=
  X ^ 4 - 2 * X ^ 2 + 1

/-- Sturm sequence of $f_{\mathrm{bad}}(x) = x^4 - 2x^2 + 1$:
$P_f(x) = (x^4 - 2x^2 + 1, 4x^3 - 4x, x^2 - 1, 0, 0)$, illustrating multiple trailing zeros. -/
theorem example_bad_sturmSequence :
    sturmSequence exampleBadPoly =
      [X ^ 4 - 2 * X ^ 2 + 1, 4 * X ^ 3 - 4 * X, X ^ 2 - 1, 0, 0] := by
  have hp0 : sturmPoly exampleBadPoly 0 = X ^ 4 - 2 * X ^ 2 + 1 := rfl
  have hp1 : sturmPoly exampleBadPoly 1 = 4 * X ^ 3 - 4 * X := by
    rw [sturmPoly_one, exampleBadPoly]
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, derivative_one]
    norm_num
    simp only [C_ofNat]
    ring
  have hp1_ne : (4 * X ^ 3 - 4 * X : ℝ[X]) ≠ 0 := by
    intro hz
    have hev := congrArg (eval 2) hz
    simp at hev
    norm_num at hev
  have hp2 : sturmPoly exampleBadPoly 2 = X ^ 2 - 1 := by
    rw [sturmPoly_succ_succ_of_ne_zero (by rwa [hp1]), hp0, hp1]
    have hrem : (X ^ 4 - 2 * X ^ 2 + 1 : ℝ[X]) % (4 * X ^ 3 - 4 * X) = -X ^ 2 + 1 := by
      refine mod_eq_of_div_add_rem hp1_ne (q := C (1 / 4) * X) ?_ ?_
      · have hc : C (1 / 4 : ℝ) * 4 = 1 := by
          rw [← C_ofNat, ← map_mul]
          norm_num
        calc (X ^ 4 - 2 * X ^ 2 + 1 : ℝ[X])
            = (C (1 / 4) * 4) * X ^ 4 - (C (1 / 4) * 4) * X ^ 2 - X ^ 2 + 1 := by
              rw [hc]; ring
          _ = (C (1 / 4) * X) * (4 * X ^ 3 - 4 * X) + (-X ^ 2 + 1) := by ring
      · refine Polynomial.degree_lt_degree ?_
        have hd1 : (-X ^ 2 + 1 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        have hd2 : (4 * X ^ 3 - 4 * X : ℝ[X]).natDegree = 3 := by compute_degree!
        omega
    rw [hrem]
    ring
  have hp2_ne : (X ^ 2 - 1 : ℝ[X]) ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    simp at hev
  have hp3 : sturmPoly exampleBadPoly 3 = 0 := by
    rw [sturmPoly_succ_succ_of_ne_zero (by rwa [hp2]), hp1, hp2]
    have hdvd : (X ^ 2 - 1 : ℝ[X]) ∣ 4 * X ^ 3 - 4 * X := ⟨4 * X, by ring⟩
    rw [EuclideanDomain.mod_eq_zero.mpr hdvd, neg_zero]
  have hdeg : exampleBadPoly.natDegree = 4 := by
    rw [exampleBadPoly]
    compute_degree!
  rw [sturmSequence_def, hdeg]
  simp [List.range_succ, hp0, hp1, hp2, hp3]

/-- Sign vectors and variation counts of $f_{\mathrm{bad}}(x) = x^4 - 2x^2 + 1$ at `-2` and `0`:
$\sigma(P_f(-2)) = (1, -1, 1, 0, 0)$, $\sigma(P_f(0)) = (1, 0, -1, 0, 0)$, $V_f(-2) = 2$, and
$V_f(0) = 1$. -/
theorem example_bad_signs_and_variations :
    signSeq (sturmEvalSequence exampleBadPoly (-2)) = [1, -1, 1, 0, 0] ∧
    signSeq (sturmEvalSequence exampleBadPoly 0) = [1, 0, -1, 0, 0] ∧
    sturmVariations exampleBadPoly (-2) = 2 ∧
    sturmVariations exampleBadPoly 0 = 1 := by
  have hev_m2 : sturmEvalSequence exampleBadPoly (-2) = [9, -24, 3, 0, 0] := by
    rw [sturmEvalSequence_def, example_bad_sturmSequence]
    simp only [List.map_cons, List.map_nil, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one, eval_zero]
    norm_num
  have hev_0 : sturmEvalSequence exampleBadPoly 0 = [1, 0, -1, 0, 0] := by
    rw [sturmEvalSequence_def, example_bad_sturmSequence]
    simp only [List.map_cons, List.map_nil, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one, eval_zero]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev_m2]
    simp [signSeq_def]
  · rw [hev_0]
    simp [signSeq_def]
  · rw [sturmVariations_def, hev_m2, signAlternations_eq_list_signVariations]
    rw [List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_zero_cons, List.signVariations_cons_zero_cons,
      List.signVariations_singleton]
    norm_num
  · rw [sturmVariations_def, hev_0, signAlternations_eq_list_signVariations]
    rw [List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_zero_cons, List.signVariations_cons_zero_cons,
      List.signVariations_singleton]
    norm_num

/-- Distinct real roots of $f_{\mathrm{bad}}(x) = x^4 - 2x^2 + 1 = (x - 1)^2(x + 1)^2$ in
`(-2, 1]`: both `-1` and `1` lie in `(-2, 1]`, so $N_f(-2, 1] = 2$. -/
theorem example_bad_root_count :
    halfOpenRootCount exampleBadPoly (-2) 1 = 2 ∧
    ∀ x : ℝ, -2 < x → x ≤ 1 → (exampleBadPoly.eval x = 0 ↔ x = -1 ∨ x = 1) := by
  have hfac : exampleBadPoly = (X - 1) ^ 2 * (X + 1) ^ 2 := by
    rw [exampleBadPoly]
    ring
  have hf_ne : exampleBadPoly ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    rw [exampleBadPoly] at hev
    simp at hev
  have hiff : ∀ x : ℝ, -2 < x → x ≤ 1 → (exampleBadPoly.eval x = 0 ↔ x = -1 ∨ x = 1) := by
    intro x _ _
    rw [hfac]
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, mul_eq_zero,
      sq_eq_zero_iff]
    constructor
    · rintro (h1 | h2)
      · exact Or.inr (sub_eq_zero.mp h1)
      · exact Or.inl (add_eq_zero_iff_eq_neg.mp h2)
    · rintro (rfl | rfl)
      · right; ring
      · left; ring
  refine ⟨?_, hiff⟩
  classical
  rw [halfOpenRootCount_def]
  have hset : exampleBadPoly.roots.toFinset.filter (fun r => -2 < r ∧ r ≤ 1) = {-1, 1} := by
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf_ne, IsRoot,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hfx, hx1, hx2⟩
      exact (hiff x hx1 hx2).mp hfx
    · rintro (rfl | rfl)
      · exact ⟨(hiff (-1) (by norm_num) (by norm_num)).mpr (Or.inl rfl),
          by norm_num, by norm_num⟩
      · exact ⟨(hiff 1 (by norm_num) (by norm_num)).mpr (Or.inr rfl),
          by norm_num, by norm_num⟩
  rw [hset, Finset.card_pair (by norm_num)]

/-- The cubic polynomial $f(x) = x^3 - 5x^2 + 7x - 3 = (x - 1)^2(x - 3)$. -/
noncomputable def exampleCubicPoly : ℝ[X] :=
  X ^ 3 - 5 * X ^ 2 + 7 * X - 3

/-- Factorization and real roots of $f(x) = x^3 - 5x^2 + 7x - 3 = (x - 1)^2(x - 3)$: its real
roots are $\{1, 3\}$, with $1$ a multiple root and $3$ a simple root. -/
theorem example_cubic_roots :
    exampleCubicPoly = (X - 1) ^ 2 * (X - 3) ∧
    (∀ x : ℝ, exampleCubicPoly.eval x = 0 ↔ x = 1 ∨ x = 3) ∧
    IsMultipleRoot exampleCubicPoly 1 ∧
    IsSimpleRoot exampleCubicPoly 3 := by
  have hfac : exampleCubicPoly = (X - 1) ^ 2 * (X - 3) := by
    rw [exampleCubicPoly]
    ring
  have hderiv : derivative exampleCubicPoly = 3 * X ^ 2 - 10 * X + 7 := by
    rw [exampleCubicPoly]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, derivative_X]
    norm_num
    simp only [C_ofNat]
    ring
  refine ⟨hfac, ?_, ?_, ?_⟩
  · intro x
    rw [hfac]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat, mul_eq_zero,
      sq_eq_zero_iff, sub_eq_zero]
  · rw [isMultipleRoot_iff]
    constructor
    · rw [hfac]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat]
      norm_num
    · rw [hderiv]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      norm_num
  · rw [isSimpleRoot_iff]
    constructor
    · rw [hfac]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat]
      norm_num
    · rw [hderiv]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      norm_num

/-- Sturm sequence of $f(x) = x^3 - 5x^2 + 7x - 3$:
$P_f(x) = (x^3 - 5x^2 + 7x - 3, 3x^2 - 10x + 7, \frac{8}{9}x - \frac{8}{9}, 0)$. -/
theorem example_cubic_sturmSequence :
    sturmSequence exampleCubicPoly =
      [X ^ 3 - 5 * X ^ 2 + 7 * X - 3, 3 * X ^ 2 - 10 * X + 7,
       C (8 / 9) * X - C (8 / 9), 0] := by
  have hp0 : sturmPoly exampleCubicPoly 0 = X ^ 3 - 5 * X ^ 2 + 7 * X - 3 := rfl
  have hp1 : sturmPoly exampleCubicPoly 1 = 3 * X ^ 2 - 10 * X + 7 := by
    rw [sturmPoly_one, exampleCubicPoly]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, derivative_X]
    norm_num
    simp only [C_ofNat]
    ring
  have hp1_ne : (3 * X ^ 2 - 10 * X + 7 : ℝ[X]) ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    simp at hev
  have hp2 : sturmPoly exampleCubicPoly 2 = C (8 / 9) * X - C (8 / 9) := by
    rw [sturmPoly_succ_succ_of_ne_zero (by rwa [hp1]), hp0, hp1]
    have hrem : (X ^ 3 - 5 * X ^ 2 + 7 * X - 3 : ℝ[X]) % (3 * X ^ 2 - 10 * X + 7) =
        -(C (8 / 9) * X - C (8 / 9)) := by
      refine mod_eq_of_div_add_rem hp1_ne (q := C (1 / 3) * X - C (5 / 9)) ?_ ?_
      · have hc1 : C (1 / 3 : ℝ) * 3 = 1 := by rw [← C_ofNat, ← map_mul]; norm_num
        have hc2 : C (1 / 3 : ℝ) * 10 + C (5 / 9 : ℝ) * 3 = 5 := by
          rw [← C_ofNat, ← C_ofNat, ← map_mul, ← map_mul, ← map_add]; norm_num; exact C_ofNat 5
        have hc3 : C (1 / 3 : ℝ) * 7 + C (5 / 9 : ℝ) * 10 - C (8 / 9 : ℝ) = 7 := by
          rw [← C_ofNat, ← C_ofNat, ← map_mul, ← map_mul, ← map_add, ← map_sub]
          norm_num
        have hc4 : C (5 / 9 : ℝ) * 7 - C (8 / 9 : ℝ) = 3 := by
          rw [← C_ofNat, ← map_mul, ← map_sub]; norm_num; exact C_ofNat 3
        calc (X ^ 3 - 5 * X ^ 2 + 7 * X - 3 : ℝ[X])
            = (C (1 / 3) * 3) * X ^ 3 -
                (C (1 / 3) * 10 + C (5 / 9) * 3) * X ^ 2 +
                (C (1 / 3) * 7 + C (5 / 9) * 10 - C (8 / 9)) * X -
                (C (5 / 9) * 7 - C (8 / 9)) := by
              simp only [hc1, hc2, hc3, hc4]; ring
          _ = (C (1 / 3) * X - C (5 / 9)) * (3 * X ^ 2 - 10 * X + 7) +
                -(C (8 / 9) * X - C (8 / 9)) := by ring
      · refine Polynomial.degree_lt_degree ?_
        have hd1 : (-(C (8 / 9) * X - C (8 / 9)) : ℝ[X]).natDegree ≤ 1 := by compute_degree!
        have hd2 : (3 * X ^ 2 - 10 * X + 7 : ℝ[X]).natDegree = 2 := by compute_degree!
        omega
    rw [hrem, neg_neg]
  have hp2_ne : (C (8 / 9) * X - C (8 / 9) : ℝ[X]) ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    simp at hev
  have hp3 : sturmPoly exampleCubicPoly 3 = 0 := by
    rw [sturmPoly_succ_succ_of_ne_zero (by rwa [hp2]), hp1, hp2]
    have hdvd : (C (8 / 9) * X - C (8 / 9) : ℝ[X]) ∣ 3 * X ^ 2 - 10 * X + 7 := by
      refine ⟨C (27 / 8) * X - C (63 / 8), ?_⟩
      have hc1 : C (8 / 9 : ℝ) * C (27 / 8 : ℝ) = 3 := by
        rw [← map_mul]; norm_num; exact C_ofNat 3
      have hc3 : C (8 / 9 : ℝ) * C (63 / 8 : ℝ) = 7 := by
        rw [← map_mul]; norm_num; exact C_ofNat 7
      calc (3 * X ^ 2 - 10 * X + 7 : ℝ[X])
          = (C (8 / 9) * C (27 / 8)) * X ^ 2 -
              (C (8 / 9) * C (63 / 8) + C (8 / 9) * C (27 / 8)) * X +
              (C (8 / 9) * C (63 / 8)) := by
            simp only [hc1, hc3]; ring
        _ = (C (8 / 9) * X - C (8 / 9)) * (C (27 / 8) * X - C (63 / 8)) := by ring
    rw [EuclideanDomain.mod_eq_zero.mpr hdvd, neg_zero]
  have hdeg : exampleCubicPoly.natDegree = 3 := by
    rw [exampleCubicPoly]
    compute_degree!
  rw [sturmSequence_def, hdeg]
  simp [List.range_succ, hp0, hp1, hp2, hp3]

/-- Variation counts and endpoint root counts for $f(x) = x^3 - 5x^2 + 7x - 3$:
$V_f(1) = 0$, $V_f(2) = 1$, $V_f(3) = 0$; on $(2, 3]$, $N_f(2, 3] = 1 = V_f(2) - V_f(3)$, whereas
on $(1, 3]$ (where $1$ is a multiple root), $V_f(1) - V_f(3) = 0 \neq 1 = N_f(1, 3]$. -/
theorem example_cubic_variations_and_endpoints :
    sturmVariations exampleCubicPoly 1 = 0 ∧
    sturmVariations exampleCubicPoly 2 = 1 ∧
    sturmVariations exampleCubicPoly 3 = 0 ∧
    halfOpenRootCount exampleCubicPoly 2 3 = 1 ∧
    halfOpenRootCount exampleCubicPoly 1 3 = 1 := by
  have hev_1 : sturmEvalSequence exampleCubicPoly 1 = [0, 0, 0, 0] := by
    rw [sturmEvalSequence_def, example_cubic_sturmSequence]
    simp only [List.map_cons, List.map_nil, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_C, eval_ofNat, eval_zero]
    norm_num
  have hev_2 : sturmEvalSequence exampleCubicPoly 2 = [-1, -1, 8 / 9, 0] := by
    rw [sturmEvalSequence_def, example_cubic_sturmSequence]
    simp only [List.map_cons, List.map_nil, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_C, eval_ofNat, eval_zero]
    norm_num
  have hev_3 : sturmEvalSequence exampleCubicPoly 3 = [0, 4, 16 / 9, 0] := by
    rw [sturmEvalSequence_def, example_cubic_sturmSequence]
    simp only [List.map_cons, List.map_nil, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_C, eval_ofNat, eval_zero]
    norm_num
  have hf_ne : exampleCubicPoly ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    rw [exampleCubicPoly] at hev
    simp at hev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sturmVariations_def, hev_1, signAlternations_eq_list_signVariations]
    simp
  · rw [sturmVariations_def, hev_2, signAlternations_eq_list_signVariations]
    rw [List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_zero_cons, List.signVariations_singleton]
    norm_num
  · rw [sturmVariations_def, hev_3, signAlternations_eq_list_signVariations]
    rw [List.signVariations_zero_cons,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_zero_cons, List.signVariations_singleton]
    norm_num
  · classical
    rw [halfOpenRootCount_def, Finset.card_eq_one]
    refine ⟨3, ?_⟩
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf_ne, IsRoot,
      example_cubic_roots.2.1, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx1, hx2⟩ <;> linarith
    · rintro rfl
      exact ⟨Or.inr rfl, by norm_num, by norm_num⟩
  · classical
    rw [halfOpenRootCount_def, Finset.card_eq_one]
    refine ⟨3, ?_⟩
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf_ne, IsRoot,
      example_cubic_roots.2.1, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx1, hx2⟩ <;> linarith
    · rintro rfl
      exact ⟨Or.inr rfl, by norm_num, by norm_num⟩

/-- Unconditional non-vacuity witness demonstrating both parts of Theorem 1.2:
1. For $f(x) = (x - 1)(x - 2)(x - 3)$ on $(1, 3]$, both endpoints $1$ and $3$ are simple roots,
   $N_f(1, 3] = 2$, $V_f(3) \le V_f(1)$, and $N_f(1, 3] = V_f(1) - V_f(3)$.
2. For $f_{\mathrm{cubic}}(x) = (x - 1)^2(x - 3)$, $1$ is a multiple root and $V_f(1) = 0$. -/
theorem refined_sturm_theorem_nonvacuous :
    let f : ℝ[X] := (X - 1) * (X - 2) * (X - 3)
    f ≠ 0 ∧ (1 : ℝ) ≤ 3 ∧
      ¬IsMultipleRoot f 1 ∧ ¬IsMultipleRoot f 3 ∧
      IsSimpleRoot f 1 ∧ IsSimpleRoot f 3 ∧
      halfOpenRootCount f 1 3 = 2 ∧
      sturmVariations f 3 ≤ sturmVariations f 1 ∧
      (halfOpenRootCount f 1 3 : ℤ) = (sturmVariations f 1 : ℤ) - (sturmVariations f 3 : ℤ) ∧
      exampleCubicPoly ≠ 0 ∧
      IsMultipleRoot exampleCubicPoly 1 ∧
      sturmVariations exampleCubicPoly 1 = 0 := by
  dsimp only
  set f : ℝ[X] := (X - 1) * (X - 2) * (X - 3)
  have hf_ne : f ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    simp only [f, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat, eval_zero] at hev
    norm_num at hev
  have hab : (1 : ℝ) ≤ 3 := by norm_num
  have hdf : derivative f = (X - 2) * (X - 3) + (X - 1) * (X - 3) + (X - 1) * (X - 2) := by
    simp only [f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_ofNat,
      sub_zero]
    ring
  have hs1 : IsSimpleRoot f 1 := by
    rw [isSimpleRoot_iff]
    refine ⟨?_, ?_⟩
    · simp only [f, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul]
    · rw [hdf]
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
      norm_num
  have hs3 : IsSimpleRoot f 3 := by
    rw [isSimpleRoot_iff]
    refine ⟨?_, ?_⟩
    · simp only [f, eval_mul, eval_sub, eval_X, eval_ofNat, sub_self, mul_zero]
    · rw [hdf]
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
      norm_num
  have hna : ¬IsMultipleRoot f 1 := fun h => hs1.2 h.2
  have hnb : ¬IsMultipleRoot f 3 := fun h => hs3.2 h.2
  have hroots : ∀ x : ℝ, f.eval x = 0 ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x
    simp only [f, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat, mul_eq_zero, sub_eq_zero,
      or_assoc]
  have hcount : halfOpenRootCount f 1 3 = 2 := by
    classical
    rw [halfOpenRootCount_def]
    have hset : f.roots.toFinset.filter (fun r => 1 < r ∧ r ≤ 3) = {2, 3} := by
      ext x
      simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf_ne, IsRoot, hroots,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx1,
        hx2⟩ <;> first | linarith | exact Or.inl rfl | exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by norm_num, by norm_num⟩
        · exact ⟨Or.inr (Or.inr rfl), by norm_num, by norm_num⟩
    rw [hset, Finset.card_pair (by norm_num)]
  have hz := refined_sturm_theorem_halfOpen hf_ne hab hna hnb
  have hcubic_ne : exampleCubicPoly ≠ 0 := by
    intro h0
    have hev := congrArg (eval 0) h0
    rw [exampleCubicPoly] at hev
    simp at hev
  exact ⟨hf_ne, hab, hna, hnb, hs1, hs3, hcount, by omega, hz,
    hcubic_ne, example_cubic_roots.2.2.1, example_cubic_variations_and_endpoints.1⟩

/-- Intended interval `(-2, 0]` for Example 1.1: $-1$ is the unique root of
$f_{\mathrm{bad}}(x) = x^4 - 2x^2 + 1$ in $(-2, 0]$, and $N_f(-2, 0] = 1 = V_f(-2) - V_f(0)$. -/
theorem example_bad_intended_interval_root_count :
    halfOpenRootCount exampleBadPoly (-2) 0 = 1 ∧
    (∀ x : ℝ, -2 < x → x ≤ 0 → (exampleBadPoly.eval x = 0 ↔ x = -1)) ∧
    halfOpenRootCount exampleBadPoly (-2) 0 =
      sturmVariations exampleBadPoly (-2) - sturmVariations exampleBadPoly 0 := by
  have hfac : exampleBadPoly = (X - 1) ^ 2 * (X + 1) ^ 2 := by
    rw [exampleBadPoly]
    ring
  have hf_ne : exampleBadPoly ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    rw [exampleBadPoly] at hev
    simp at hev
  have hiff : ∀ x : ℝ, -2 < x → x ≤ 0 → (exampleBadPoly.eval x = 0 ↔ x = -1) := by
    intro x _ hx0
    rw [hfac]
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, mul_eq_zero,
      sq_eq_zero_iff]
    constructor
    · rintro (h1 | h2)
      · have hx1 : x = 1 := sub_eq_zero.mp h1
        linarith
      · exact add_eq_zero_iff_eq_neg.mp h2
    · rintro rfl
      right
      ring
  have hcount : halfOpenRootCount exampleBadPoly (-2) 0 = 1 := by
    classical
    rw [halfOpenRootCount_def, Finset.card_eq_one]
    refine ⟨-1, ?_⟩
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf_ne, IsRoot,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hfx, hx1, hx2⟩
      exact (hiff x hx1 hx2).mp hfx
    · rintro rfl
      exact ⟨(hiff (-1) (by norm_num) (by norm_num)).mpr rfl, by norm_num, by norm_num⟩
  refine ⟨hcount, hiff, ?_⟩
  rw [hcount, example_bad_signs_and_variations.2.2.1, example_bad_signs_and_variations.2.2.2]

/-- Disproof of the literal root-set and truncated 3-entry sign-vector claims in Example 1.1
(`main.tex:175-184`): $1 \in (-2, 1]$ is also a root of $f_{\mathrm{bad}}$, and $\sigma(P_f(-2))$,
$\sigma(P_f(0))$ have length 5 rather than 3. -/
theorem disproof_example_bad_literal :
    ¬ (∀ x : ℝ, -2 < x → x ≤ 1 → (exampleBadPoly.eval x = 0 ↔ x = -1)) ∧
    signSeq (sturmEvalSequence exampleBadPoly (-2)) ≠ [1, -1, 1] ∧
    signSeq (sturmEvalSequence exampleBadPoly 0) ≠ [1, 0, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := (h 1 (by norm_num) (by norm_num)).mp
      ((example_bad_root_count.2 1 (by norm_num) (by norm_num)).mpr (Or.inr rfl))
    norm_num at h1
  · rw [example_bad_signs_and_variations.1]
    simp
  · rw [example_bad_signs_and_variations.2.1]
    simp

/-- Disproof of the literal root-multiplicity sentence in Example 1.3 (`main.tex:215-216`):
the roots of $f(x) = x^3 - 5x^2 + 7x - 3$ are $\{1, 3\}$ rather than $\{2, 3\}$, $2$ is not a
multiple root, and $1$ is not a simple root. -/
theorem disproof_example_cubic_roots_literal :
    ¬ (∀ x : ℝ, exampleCubicPoly.eval x = 0 ↔ x = 2 ∨ x = 3) ∧
    ¬ IsMultipleRoot exampleCubicPoly 2 ∧
    ¬ IsSimpleRoot exampleCubicPoly 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := (h 1).mp ((example_cubic_roots.2.1 1).mpr (Or.inl rfl))
    norm_num at h1
  · intro h
    have h2 := h.1
    rw [example_cubic_roots.2.1] at h2
    norm_num at h2
  · intro h
    exact h.2 example_cubic_roots.2.2.1.2

/-- Counterexample refuting Lemma 1.4(2) (`main.tex:251-253` and `main.tex:346-352`) under all
standing and local hypotheses: for $f(x) = x^3 - 5x^2 + 7x - 3 = (x - 1)^2(x - 3)$ and
$g(x) = x - 1$, $g$ divides $p_0 = f$ and $p_1 = f'$, yet $g \cdot P_f \neq P_{f/g}$,
$p_1 \neq g \cdot (f / g)'$, and at $c = 21 / 10$ (where $g(c) \neq 0$),
$\sigma(p_1(c)) \neq \sigma(g(c)) \sigma((f/g)'(c))$. -/
theorem counterexample_lemma_common_multiple_literal :
    let g : ℝ[X] := X - 1
    0 < exampleCubicPoly.natDegree ∧
    g ≠ 0 ∧
    g ∣ sturmPoly exampleCubicPoly 0 ∧
    g ∣ sturmPoly exampleCubicPoly 1 ∧
    g * sturmPoly exampleCubicPoly 0 ≠ sturmPoly (exampleCubicPoly / g) 0 ∧
    g * sturmPoly exampleCubicPoly 1 ≠ sturmPoly (exampleCubicPoly / g) 1 ∧
    sturmPoly exampleCubicPoly 1 ≠ g * sturmPoly (exampleCubicPoly / g) 1 ∧
    g.eval (21 / 10 : ℝ) ≠ 0 ∧
    realSign ((sturmPoly exampleCubicPoly 1).eval (21 / 10)) ≠
      realSign (g.eval (21 / 10)) *
        realSign ((sturmPoly (exampleCubicPoly / g) 1).eval (21 / 10)) := by
  dsimp only
  have hg_ne : (X - 1 : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hdeg : exampleCubicPoly.natDegree = 3 := by
    rw [exampleCubicPoly]
    compute_degree!
  have hp0 : sturmPoly exampleCubicPoly 0 = (X - 1) * ((X - 1) * (X - 3)) := by
    rw [sturmPoly_zero, example_cubic_roots.1]
    ring
  have hp1 : sturmPoly exampleCubicPoly 1 = (X - 1) * (3 * X - 7) := by
    have h1 : sturmPoly exampleCubicPoly 1 = 3 * X ^ 2 - 10 * X + 7 := by
      have hseq := congrArg (fun l => l[1]?) example_cubic_sturmSequence
      simp only [sturmSequence_def, List.getElem?_map, hdeg] at hseq
      exact Option.some.inj hseq
    rw [h1]
    ring
  have hdiv : exampleCubicPoly / (X - 1) = (X - 1) * (X - 3) := by
    apply mul_left_cancel₀ hg_ne
    rw [EuclideanDomain.mul_div_cancel' hg_ne ⟨(X - 1) * (X - 3), by
      rw [sturmPoly_zero] at hp0; exact hp0⟩]
    rw [sturmPoly_zero] at hp0
    exact hp0
  have hderiv_div : derivative ((X - 1) * (X - 3) : ℝ[X]) = 2 * X - 4 := by
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_ofNat,
      sub_zero]
    ring
  refine ⟨by omega, hg_ne, ⟨(X - 1) * (X - 3), hp0⟩, ⟨3 * X - 7, hp1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hev := congrArg (eval 4) heq
    rw [hp0, sturmPoly_zero, hdiv] at hev
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat] at hev
    norm_num at hev
  · intro heq
    have hev := congrArg (eval 0) heq
    rw [hp1, sturmPoly_one, hdiv, hderiv_div] at hev
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat] at hev
    norm_num at hev
  · intro heq
    have hev := congrArg (eval 0) heq
    rw [hp1, sturmPoly_one, hdiv, hderiv_div] at hev
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat] at hev
    norm_num at hev
  · simp only [eval_sub, eval_X, eval_one]
    norm_num
  · rw [hp1, sturmPoly_one, hdiv, hderiv_div]
    have h1 : ((X - 1) * (3 * X - 7) : ℝ[X]).eval (21 / 10 : ℝ) < 0 := by
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
      norm_num
    have h2 : 0 < (X - 1 : ℝ[X]).eval (21 / 10 : ℝ) := by
      simp only [eval_sub, eval_X, eval_one]
      norm_num
    have h3 : 0 < (2 * X - 4 : ℝ[X]).eval (21 / 10 : ℝ) := by
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
      norm_num
    rw [realSign_neg h1, realSign_pos h2, realSign_pos h3]
    norm_num

end Papers.arxiv_2208_07904
