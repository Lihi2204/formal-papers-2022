module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Somlai, "A new proof of R\'edei's
   theorem on the number of directions", arXiv:2212.12823 (v1),
   https://arxiv.org/abs/2212.12823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12823.PolyValueSum

import PaperLib.FieldTheory.Finite.PermutationPolynomial
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Sharp Half-Degree Bound for Polynomial Value Sums

This module formalizes Section 3 and the sharpness constructions from
Section 1 of Gábor Somlai, *A new proof of Rédei's theorem on the number of directions*
(`main.tex`, `arXiv:2212.12823v1`), improving the one-third degree
bound of `Papers.arxiv_2212_12823.PolyValueSum` to the sharp bound $(p - 1) / 2$.

## Main declarations

- **Main half-degree bound (`section MainTheorem`)**:
  - `Papers.arxiv_2212_12823.polyValueSum_comp_X_sq_eq_two_mul_squares`: for an odd prime $p$ and
    $g \in (\mathrm{ZMod}\, p)[X]$ with $g(0) = 0$, expresses `polyValueSum p (g.comp (X ^ 2))` as
    twice the sum of $(g(s)).\mathrm{val}$ over nonzero squares $s \in \mathrm{ZMod}\, p$.
  - `Papers.arxiv_2212_12823.main_polyValueSum_natDegree_modByMonic_ge`: stronger remainder form
    showing $p - 1 \le 2 \cdot \mathrm{natDegree}(g \bmod (X^p - X))$ or `IsConstPolyFun g`.
  - `Papers.arxiv_2212_12823.main_polyValueSum_two_mul_natDegree_ge`: two-times degree bound
    $p - 1 \le 2 \cdot \mathrm{natDegree}(g)$ or `IsConstPolyFun g`.
  - `Papers.arxiv_2212_12823.main_polyValueSum_natDegree_ge`: full-field half-degree bound
    $(p - 1) / 2 \le \mathrm{natDegree}(g)$ or `IsConstPolyFun g`.
  - `Papers.arxiv_2212_12823.main_polyPuncturedValueSum_natDegree_ge`,
    `Papers.arxiv_2212_12823.main_polyPuncturedValueSum_natDegree_modByMonic_ge`,
    `Papers.arxiv_2212_12823.main_polyPuncturedValueSum_two_mul_natDegree_ge`: punctured-sum
    versions corresponding to Theorem `\ref{thm:main}`.
- **Sharpness constructions (`section Sharpness`)**:
  - `Papers.arxiv_2212_12823.sharpValueSumPoly`,
    `Papers.arxiv_2212_12823.sharpValueSumPoly_def`,
    `Papers.arxiv_2212_12823.eval_sharpValueSumPoly_zero`,
    `Papers.arxiv_2212_12823.eval_sharpValueSumPoly_of_isSquare`,
    `Papers.arxiv_2212_12823.eval_sharpValueSumPoly_of_not_isSquare`,
    `Papers.arxiv_2212_12823.natDegree_sharpValueSumPoly`,
    `Papers.arxiv_2212_12823.not_isConstPolyFun_sharpValueSumPoly`,
    `Papers.arxiv_2212_12823.polyValueSum_sharpValueSumPoly`,
    `Papers.arxiv_2212_12823.polyPuncturedValueSum_sharpValueSumPoly`: general odd-prime
    sharpness polynomial $q(X) = X^{(p-1)/2} + 1$.
  - `Papers.arxiv_2212_12823.polyPuncturedValueSum_two_mul_X_sq_add_X_five`,
    `Papers.arxiv_2212_12823.natDegree_two_mul_X_sq_add_X_five`,
    `Papers.arxiv_2212_12823.not_isConstPolyFun_two_mul_X_sq_add_X_five`,
    `Papers.arxiv_2212_12823.exists_sharp_polyPuncturedValueSum_five`,
    `Papers.arxiv_2212_12823.exists_sharp_polyPuncturedValueSum_of_prime`,
    `Papers.arxiv_2212_12823.witness_main_polyValueSum_five`: explicit $\mathrm{ZMod}\, 5$
    and general odd-prime sharpness witnesses.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 264–276`):
  `Papers.arxiv_2212_12823.sharpValueSumPoly`,
  `Papers.arxiv_2212_12823.polyValueSum_sharpValueSumPoly`,
  `Papers.arxiv_2212_12823.polyPuncturedValueSum_sharpValueSumPoly`,
  `Papers.arxiv_2212_12823.exists_sharp_polyPuncturedValueSum_five`,
  `Papers.arxiv_2212_12823.exists_sharp_polyPuncturedValueSum_of_prime`,
  `Papers.arxiv_2212_12823.main_polyPuncturedValueSum_natDegree_ge`.
- Section 3 (`lines 320–352`):
  `Papers.arxiv_2212_12823.polyValueSum_comp_X_sq_eq_two_mul_squares`,
  `Papers.arxiv_2212_12823.main_polyValueSum_natDegree_modByMonic_ge`,
  `Papers.arxiv_2212_12823.main_polyValueSum_two_mul_natDegree_ge`,
  `Papers.arxiv_2212_12823.main_polyValueSum_natDegree_ge`.

## Formalization notes

In `main.tex` (`lines 264–276`, `323–352`, `arXiv:2212.12823v1`),
Theorem `\ref{thm:main}` is stated using the punctured sum $\sum_{i=1}^{p-1} g(i) = p$, whereas
the proof evaluates the full sum $\sum_{x \in \mathbb{F}_p} g(x)$ and the general sharpness
family $q(X) = X^{(p-1)/2} + 1$ has $q(0) = 1$, attaining
`polyValueSum p (sharpValueSumPoly p) = p` and
`polyPuncturedValueSum p (sharpValueSumPoly p) = p - 1`. Shifting $q$ by a nonsquare $a$ yields
$g(X) = q(X + a)$ with $g(0) = 0$ and `polyPuncturedValueSum p g = p` for every odd prime $p$
(`exists_sharp_polyPuncturedValueSum_of_prime`), while on $\mathrm{ZMod}\, 5$ the polynomial
$2X^2 + X$ gives an explicit witness (`exists_sharp_polyPuncturedValueSum_five`). Both the
full-field and punctured-sum versions of Theorem `\ref{thm:main}` (including the remainder bound
`main_polyPuncturedValueSum_natDegree_modByMonic_ge` and the two-times degree bound
`main_polyPuncturedValueSum_two_mul_natDegree_ge`) are established here.
-/

@[expose] public section

namespace Papers.arxiv_2212_12823

open Finset Polynomial
open FiniteField

section MainTheorem

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_ofNat_of_lt hp2, ZMod.val_zero] at hv
  exact absurd hv (by decide)

private lemma sum_erase_zero_comp_sq {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (φ : ZMod p → ℕ) :
    ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, φ (x ^ 2) =
      2 * ∑ s ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x), φ s := by
  let S : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x
  have hmap : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x ^ 2 ∈ S := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 hx0, ⟨x, sq x⟩⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod p)).erase 0)
    (t := S) (g := fun x : ZMod p ↦ x ^ 2) hmap (fun x ↦ φ (x ^ 2))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rcases Finset.mem_filter.mp hs with ⟨_, hs0, ⟨r, hr⟩⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hs0
    simpa using hr
  have hr_ne : r ≠ -r := by
    intro heq
    have h2r : (2 : ZMod p) * r = 0 := by
      calc (2 : ZMod p) * r = r + r := two_mul r
        _ = r + -r := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel r
    rcases mul_eq_zero.mp h2r with h2 | h0
    · exact two_ne_zero_zmod hp2 h2
    · exact hr0 h0
  have hfilt : ((Finset.univ : Finset (ZMod p)).erase 0).filter (fun x ↦ x ^ 2 = s) =
      ({r, -r} : Finset (ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hxsq⟩
      have hsq : x ^ 2 = r ^ 2 := by rw [hxsq, hr, sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · rintro (rfl | rfl)
      · exact ⟨hr0, by rw [sq, hr]⟩
      · exact ⟨neg_ne_zero.mpr hr0, by rw [neg_sq, sq, hr]⟩
  rw [hfilt, Finset.sum_pair hr_ne, sq, ← hr, neg_sq, sq, ← hr, two_mul]

private lemma two_mul_card_nonzero_squares {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    2 * #(Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x)) = p - 1 := by
  have h := sum_erase_zero_comp_sq hp2 (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card] at h
  exact h.symm

/-- For an odd prime $p$ and $g \in (\mathrm{ZMod}\, p)[X]$ vanishing at $0$, the value sum of
$g(X^2)$ equals twice the value sum of $g$ over the nonzero squares of $\mathrm{ZMod}\, p$. -/
theorem polyValueSum_comp_X_sq_eq_two_mul_squares {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hg0 : g.eval 0 = 0) :
    polyValueSum p (g.comp (Polynomial.X ^ 2)) =
      2 * ∑ s ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x), (g.eval s).val := by
  rw [polyValueSum_def]
  have heq : ∑ x : ZMod p, ((g.comp (Polynomial.X ^ 2)).eval x).val =
      ∑ x : ZMod p, (g.eval (x ^ 2)).val := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Polynomial.eval_comp]
  rw [heq, ← Finset.add_sum_erase Finset.univ (fun x : ZMod p ↦ (g.eval (x ^ 2)).val)
    (Finset.mem_univ 0)]
  rw [zero_pow two_ne_zero, hg0, ZMod.val_zero, zero_add]
  exact sum_erase_zero_comp_sq hp2 (fun x ↦ (g.eval x).val)

private lemma exists_root_of_polyValueSum_eq_of_not_const {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hsum : polyValueSum p g = p) (hnc : ¬ IsConstPolyFun g) :
    ∃ i : ZMod p, g.eval i = 0 := by
  by_contra hno
  push Not at hno
  have hge1 : ∀ x : ZMod p, 1 ≤ (g.eval x).val := by
    intro x
    by_contra hlt
    have hv0 : (g.eval x).val = 0 := by omega
    apply hno x
    rw [← ZMod.natCast_zmod_val (g.eval x), hv0, Nat.cast_zero]
  have hsum_eq : ∑ x : ZMod p, (g.eval x).val = ∑ _x : ZMod p, 1 := by
    rw [← polyValueSum_def, hsum]
    simp [ZMod.card]
  have hall1 : ∀ x ∈ (Finset.univ : Finset (ZMod p)), (g.eval x).val = 1 := by
    intro x hx
    by_contra hne1
    have hgt1 : 1 < (g.eval x).val := lt_of_le_of_ne (hge1 x) (Ne.symm hne1)
    have hlt_sum : ∑ _y : ZMod p, 1 < ∑ y : ZMod p, (g.eval y).val :=
      Finset.sum_lt_sum (fun y _ ↦ hge1 y) ⟨x, hx, hgt1⟩
    omega
  apply hnc
  refine ⟨1, fun x ↦ ?_⟩
  rw [← ZMod.natCast_zmod_val (g.eval x), hall1 x (Finset.mem_univ x), Nat.cast_one]

private lemma absurd_of_card_roots_ge_half {p : ℕ} [Fact p.Prime]
    {r : Polynomial (ZMod p)} (hnc : ¬ IsConstPolyFun r)
    (hdeg : 2 * r.natDegree < p - 1) {T : Finset (ZMod p)}
    (h0T : 0 ∉ T) (hr0 : r.eval 0 = 0) (hT : ∀ t ∈ T, r.eval t = 0)
    (hcard : p - 1 ≤ 2 * #T) : False := by
  have hrne : r ≠ 0 := by
    intro h0
    apply hnc
    refine ⟨0, fun x ↦ by simp [h0]⟩
  have hsub : #(insert 0 T) ≤ r.natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots (p := r) ?_
    intro x hx
    rw [Finset.mem_val, Finset.mem_insert] at hx
    rw [Polynomial.mem_roots hrne, Polynomial.IsRoot]
    rcases hx with rfl | hxT
    · exact hr0
    · exact hT x hxT
  rw [Finset.card_insert_of_notMem h0T] at hsub
  omega

/-- Stronger remainder form of the main theorem: if `polyValueSum p g = p` for an odd prime $p$,
then either $p - 1 \le 2 \cdot \mathrm{natDegree}(g \bmod (X^p - X))$ or $g$ induces a constant
function. -/
theorem main_polyValueSum_natDegree_modByMonic_ge {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyValueSum p g = p) :
    p - 1 ≤ 2 * (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree ∨ IsConstPolyFun g := by
  classical
  let r := g %ₘ (Polynomial.X ^ p - Polynomial.X)
  have heval_r : ∀ x : ZMod p, r.eval x = g.eval x := fun x ↦ by
    have hdiv := congrArg (Polynomial.eval x)
      (Polynomial.modByMonic_add_div g (Polynomial.X ^ p - Polynomial.X))
    have hx : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval x = 0 := by
      simp [ZMod.pow_card]
    simpa [r, hx] using hdiv
  have hconst_iff : IsConstPolyFun r ↔ IsConstPolyFun g := by
    simp only [isConstPolyFun_iff, heval_r]
  by_cases hconst : IsConstPolyFun g
  · exact Or.inr hconst
  refine Or.inl ?_
  by_contra! hlt
  have hnc_r : ¬ IsConstPolyFun r := fun hc ↦ hconst (hconst_iff.mp hc)
  have hsum_r : polyValueSum p r = p := by
    rw [polyValueSum_def]
    calc ∑ x : ZMod p, (r.eval x).val = ∑ x : ZMod p, (g.eval x).val :=
          Finset.sum_congr rfl fun x _ ↦ by rw [heval_r x]
      _ = polyValueSum p g := (polyValueSum_def p g).symm
      _ = p := hsum
  obtain ⟨i, hi⟩ := exists_root_of_polyValueSum_eq_of_not_const hsum_r hnc_r
  let r₁ := r.comp (Polynomial.X + Polynomial.C i)
  have hr₁0 : r₁.eval 0 = 0 := by simp [r₁, Polynomial.eval_comp, hi]
  have hsum_r₁ : polyValueSum p r₁ = p := by
    rw [polyValueSum_comp_add_C r i, hsum_r]
  have hnc_r₁ : ¬ IsConstPolyFun r₁ := by
    rwa [isConstPolyFun_comp_add_C_iff]
  have hdeg_r₁ : r₁.natDegree ≤ (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree := by
    have hle := Polynomial.natDegree_comp_le (p := r) (q := Polynomial.X + Polynomial.C i)
    simpa [r, Polynomial.natDegree_X_add_C] using hle
  have h2deg_r₁ : 2 * r₁.natDegree < p - 1 := by omega
  let f := r₁.comp (Polynomial.X ^ 2)
  have hf_deg : f.natDegree < p - 1 := by
    have hle := Polynomial.natDegree_comp_le (p := r₁) (q := Polynomial.X ^ 2)
    have hsq : (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree = 2 := by simp
    dsimp only [f]
    rw [hsq] at hle
    omega
  have hf_sum_zmod : (polyValueSum p f : ZMod p) = 0 := by
    rw [cast_polyValueSum_eq_sum_eval]
    exact sum_eval_eq_zero_of_natDegree_lt_sub_one hf_deg
  have hp_dvd_f : p ∣ polyValueSum p f :=
    (ZMod.natCast_eq_zero_iff (polyValueSum p f) p).mp hf_sum_zmod
  let S : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x
  have hf_eq : polyValueSum p f = 2 * ∑ s ∈ S, (r₁.eval s).val :=
    polyValueSum_comp_X_sq_eq_two_mul_squares hp2 hr₁0
  have hS_le : ∑ s ∈ S, (r₁.eval s).val ≤ p := by
    calc ∑ s ∈ S, (r₁.eval s).val ≤ ∑ x : ZMod p, (r₁.eval x).val :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = polyValueSum p r₁ := (polyValueSum_def p r₁).symm
      _ = p := hsum_r₁
  have hf_le : polyValueSum p f ≤ 2 * p := by omega
  have hodd_p : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hf_cases : polyValueSum p f = 0 ∨ polyValueSum p f = 2 * p := by
    rcases hp_dvd_f with ⟨k, hk⟩
    have hk_le : k ≤ 2 := by nlinarith
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact Or.inl (by omega)
    · exfalso
      rw [mul_one] at hk
      omega
    · exact Or.inr (by omega)
  have hS_card : 2 * #S = p - 1 := two_mul_card_nonzero_squares hp2
  have h0S : 0 ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
  rcases hf_cases with hf0 | hf2p
  · have hsumS0 : ∑ s ∈ S, (r₁.eval s).val = 0 := by omega
    have hrootsS : ∀ s ∈ S, r₁.eval s = 0 := by
      intro s hs
      have hv0 : (r₁.eval s).val = 0 := Finset.sum_eq_zero_iff.mp hsumS0 s hs
      rw [← ZMod.natCast_zmod_val (r₁.eval s), hv0, Nat.cast_zero]
    exact absurd_of_card_roots_ge_half hnc_r₁ h2deg_r₁ h0S hr₁0 hrootsS (by omega)
  · have hsumSp : ∑ s ∈ S, (r₁.eval s).val = p := by omega
    let N : Finset (ZMod p) := Finset.univ \ insert 0 S
    have h0N : 0 ∉ N := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self 0 S)
    have hdisj : Disjoint (insert 0 S) N := disjoint_sdiff_self_right
    have hunion : insert 0 S ∪ N = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsplit_sum : polyValueSum p r₁ =
        (r₁.eval 0).val + ∑ s ∈ S, (r₁.eval s).val + ∑ x ∈ N, (r₁.eval x).val := by
      rw [polyValueSum_def, ← hunion, Finset.sum_union hdisj, Finset.sum_insert h0S, add_assoc]
    rw [hsum_r₁, hr₁0, ZMod.val_zero, zero_add, hsumSp] at hsplit_sum
    have hsumN0 : ∑ x ∈ N, (r₁.eval x).val = 0 := by omega
    have hrootsN : ∀ x ∈ N, r₁.eval x = 0 := by
      intro x hx
      have hv0 : (r₁.eval x).val = 0 := Finset.sum_eq_zero_iff.mp hsumN0 x hx
      rw [← ZMod.natCast_zmod_val (r₁.eval x), hv0, Nat.cast_zero]
    have hN_card : 2 * #N = p - 1 := by
      have hcard_u : #(insert 0 S) + #N = p := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
      rw [Finset.card_insert_of_notMem h0S] at hcard_u
      omega
    exact absurd_of_card_roots_ge_half hnc_r₁ h2deg_r₁ h0N hr₁0 hrootsN (by omega)

/-- Two-times degree bound of the main theorem: if `polyValueSum p g = p` for an odd prime $p$,
then either $p - 1 \le 2 \cdot \mathrm{natDegree}(g)$ or $g$ induces a constant function. -/
theorem main_polyValueSum_two_mul_natDegree_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyValueSum p g = p) :
    p - 1 ≤ 2 * g.natDegree ∨ IsConstPolyFun g := by
  rcases main_polyValueSum_natDegree_modByMonic_ge hp2 hsum with hdeg | hconst
  · refine Or.inl (hdeg.trans (Nat.mul_le_mul_left 2 ?_))
    by_cases hlt : g.natDegree < p
    · rw [modByMonic_X_pow_sub_X_eq_self hlt]
    · have hmod_lt : (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree < p := by
        have hlt_deg := Polynomial.degree_modByMonic_lt g (monic_X_pow_sub_X_zmod p)
        rw [deg_X_pow_sub_X_zmod p] at hlt_deg
        by_cases h0 : g %ₘ (Polynomial.X ^ p - Polynomial.X) = 0
        · rw [h0, Polynomial.natDegree_zero]
          omega
        · rw [Polynomial.degree_eq_natDegree h0] at hlt_deg
          exact_mod_cast hlt_deg
      omega
  · exact Or.inr hconst

/-- Main value-sum degree bound: if `polyValueSum p g = p` for an odd prime $p$, then either
$(p - 1) / 2 \le \mathrm{natDegree}(g)$ or $g$ induces a constant function. -/
theorem main_polyValueSum_natDegree_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyValueSum p g = p) :
    (p - 1) / 2 ≤ g.natDegree ∨ IsConstPolyFun g := by
  rcases main_polyValueSum_two_mul_natDegree_ge hp2 hsum with hdeg | hconst
  · exact Or.inl (Nat.div_le_of_le_mul hdeg)
  · exact Or.inr hconst

/-- Punctured-sum version of the main theorem: if `polyPuncturedValueSum p g = p` for an odd
prime $p$, then either $(p - 1) / 2 \le \mathrm{natDegree}(g)$ or $g$ induces a constant function.
-/
theorem main_polyPuncturedValueSum_natDegree_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyPuncturedValueSum p g = p) :
    (p - 1) / 2 ≤ g.natDegree ∨ IsConstPolyFun g := by
  by_cases hdeg : (p - 1) / 2 ≤ g.natDegree
  · exact Or.inl hdeg
  · have hlt : g.natDegree < p - 1 := by omega
    exact main_polyValueSum_natDegree_ge hp2 (polyValueSum_eq_of_punctured_eq hsum hlt)

/-- Punctured-sum remainder version of the main theorem: if `polyPuncturedValueSum p g = p` for an
odd prime $p$, then either $(p - 1) / 2 \le \mathrm{natDegree}(g \bmod (X^p - X))$ or $g$ induces a
constant function. -/
theorem main_polyPuncturedValueSum_natDegree_modByMonic_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyPuncturedValueSum p g = p) :
    (p - 1) / 2 ≤ (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree ∨ IsConstPolyFun g := by
  by_cases hdeg : (p - 1) / 2 ≤ (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree
  · exact Or.inl hdeg
  · have hmod_lt : (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree < p - 1 := by omega
    let r := g %ₘ (Polynomial.X ^ p - Polynomial.X)
    have heval_r : ∀ x : ZMod p, r.eval x = g.eval x := fun x ↦ by
      have hdiv := congrArg (Polynomial.eval x)
        (Polynomial.modByMonic_add_div g (Polynomial.X ^ p - Polynomial.X))
      have hx : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval x = 0 := by
        simp [ZMod.pow_card]
      simpa [r, hx] using hdiv
    have hsum_r : polyPuncturedValueSum p r = p := by
      rw [polyPuncturedValueSum_def]
      calc ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (r.eval x).val =
            ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (g.eval x).val :=
          Finset.sum_congr rfl fun x _ ↦ by rw [heval_r x]
        _ = polyPuncturedValueSum p g := (polyPuncturedValueSum_def p g).symm
        _ = p := hsum
    have hfull_r : polyValueSum p r = p := polyValueSum_eq_of_punctured_eq hsum_r hmod_lt
    have heval0 : g.eval 0 = 0 := by
      have hfull_eq : polyValueSum p r = (r.eval 0).val + polyPuncturedValueSum p r :=
        polyValueSum_eq_val_add_punctured r
      rw [hfull_r, hsum_r] at hfull_eq
      have hr0 : (r.eval 0).val = 0 := by omega
      rw [← heval_r 0, ← ZMod.natCast_zmod_val (r.eval 0), hr0, Nat.cast_zero]
    have hfull_g : polyValueSum p g = p := by
      rw [polyValueSum_eq_val_add_punctured, heval0, ZMod.val_zero, zero_add, hsum]
    rcases main_polyValueSum_natDegree_modByMonic_ge hp2 hfull_g with hmod_ge | hconst
    · exact Or.inl (Nat.div_le_of_le_mul hmod_ge)
    · exact Or.inr hconst

/-- Punctured-sum two-times degree bound: if `polyPuncturedValueSum p g = p` for an odd prime
$p$, then either $p - 1 \le 2 \cdot \mathrm{natDegree}(g)$ or $g$ induces a constant function. -/
theorem main_polyPuncturedValueSum_two_mul_natDegree_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyPuncturedValueSum p g = p) :
    p - 1 ≤ 2 * g.natDegree ∨ IsConstPolyFun g := by
  by_cases hdeg : p - 1 ≤ 2 * g.natDegree
  · exact Or.inl hdeg
  · have hlt : g.natDegree < p - 1 := by omega
    exact main_polyValueSum_two_mul_natDegree_ge hp2 (polyValueSum_eq_of_punctured_eq hsum hlt)

end MainTheorem

section Sharpness

/-- The sharpness polynomial $q(X) = X^{(p - 1) / 2} + 1 \in (\mathrm{ZMod}\, p)[X]$. -/
noncomputable def sharpValueSumPoly (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ ((p - 1) / 2) + 1

/-- Definitional unfolding of `Papers.arxiv_2212_12823.sharpValueSumPoly`. -/
theorem sharpValueSumPoly_def (p : ℕ) :
    sharpValueSumPoly p = Polynomial.X ^ ((p - 1) / 2) + 1 :=
  rfl

/-- Evaluation of `sharpValueSumPoly p` at $0$ for $2 < p$. -/
@[simp]
theorem eval_sharpValueSumPoly_zero {p : ℕ} (hp2 : 2 < p) :
    (sharpValueSumPoly p).eval 0 = 1 := by
  have hexp : (p - 1) / 2 ≠ 0 := by omega
  simp [sharpValueSumPoly_def, zero_pow hexp]

/-- Evaluation of `sharpValueSumPoly p` at a nonzero square in $\mathrm{ZMod}\, p$. -/
theorem eval_sharpValueSumPoly_of_isSquare {p : ℕ} [hp : Fact p.Prime] {x : ZMod p}
    (hx : x ≠ 0) (hs : IsSquare x) :
    (sharpValueSumPoly p).eval x = 2 := by
  rw [sharpValueSumPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  by_cases hp2 : p = 2
  · subst hp2
    have hx1 : x = 1 := by
      fin_cases x
      · exact absurd rfl hx
      · rfl
    simp [hx1, one_add_one_eq_two]
  · have hodd : p % 2 = 1 := by
      rcases hp.out.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    have hcard_div : Fintype.card (ZMod p) / 2 = (p - 1) / 2 := by
      rw [ZMod.card p]
      omega
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rwa [ZMod.ringChar_zmod_n]
    have hxpow : x ^ ((p - 1) / 2) = 1 := by
      rw [← hcard_div]
      exact (FiniteField.isSquare_iff hchar hx).mp hs
    rw [hxpow, one_add_one_eq_two]

/-- Evaluation of `sharpValueSumPoly p` at a nonsquare in $\mathrm{ZMod}\, p$. -/
theorem eval_sharpValueSumPoly_of_not_isSquare {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hns : ¬ IsSquare x) :
    (sharpValueSumPoly p).eval x = 0 := by
  rw [sharpValueSumPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  have hodd : Odd (Nat.card (ZMod p)) := TauCeti.FiniteField.odd_card_of_not_isSquare hns
  have hp_odd : p % 2 = 1 := by
    rw [Nat.card_zmod] at hodd
    exact Nat.odd_iff.mp hodd
  have hdiv : Nat.card (ZMod p) / 2 = (p - 1) / 2 := by
    rw [Nat.card_zmod]
    omega
  have hpow := TauCeti.FiniteField.pow_card_div_two_eq_neg_one hns
  rw [hdiv] at hpow
  rw [hpow, neg_add_cancel]

/-- The natural degree of `sharpValueSumPoly p` is $(p - 1) / 2$ for prime $p > 2$. -/
theorem natDegree_sharpValueSumPoly {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (sharpValueSumPoly p).natDegree = (p - 1) / 2 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial p
  rw [sharpValueSumPoly_def]
  have hlt : (1 : Polynomial (ZMod p)).natDegree <
      (Polynomial.X ^ ((p - 1) / 2) : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- For prime $p > 2$, `sharpValueSumPoly p` does not induce a constant function. -/
theorem not_isConstPolyFun_sharpValueSumPoly {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ¬ IsConstPolyFun (sharpValueSumPoly p) := by
  rintro ⟨c, hc⟩
  have h0 : (sharpValueSumPoly p).eval 0 = 1 := eval_sharpValueSumPoly_zero hp2
  have h1 : (sharpValueSumPoly p).eval 1 = 2 :=
    eval_sharpValueSumPoly_of_isSquare one_ne_zero IsSquare.one
  have h12 : (1 : ZMod p) = 2 := by
    rw [← h0, ← h1, hc 0, hc 1]
  have h10 : (1 : ZMod p) = 0 := by
    calc (1 : ZMod p) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [← h12]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

/-- The full-field value sum of `sharpValueSumPoly p` equals $p$ for every odd prime $p$. -/
theorem polyValueSum_sharpValueSumPoly {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    polyValueSum p (sharpValueSumPoly p) = p := by
  classical
  rw [polyValueSum_eq_val_add_punctured, eval_sharpValueSumPoly_zero hp2, ZMod.val_one]
  rw [polyPuncturedValueSum_def]
  let S : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x
  have hS_sub : S ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
  have hsplit := Finset.sum_sdiff hS_sub (f := fun x : ZMod p ↦ ((sharpValueSumPoly p).eval x).val)
  have hsum_S : ∑ x ∈ S, ((sharpValueSumPoly p).eval x).val = 2 * #S := by
    have hconst : ∀ x ∈ S, ((sharpValueSumPoly p).eval x).val = 2 := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hx0, hxs⟩
      rw [eval_sharpValueSumPoly_of_isSquare hx0 hxs, ZMod.val_ofNat_of_lt hp2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_rest : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0 \ S,
      ((sharpValueSumPoly p).eval x).val = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_sdiff] at hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx.1).1
    have hns : ¬ IsSquare x := fun hs ↦ hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hs⟩)
    rw [eval_sharpValueSumPoly_of_not_isSquare hns, ZMod.val_zero]
  rw [hsum_rest, hsum_S, zero_add] at hsplit
  rw [← hsplit, two_mul_card_nonzero_squares hp2]
  omega

/-- The punctured value sum of `sharpValueSumPoly p` equals $p - 1$ for every odd prime $p$. -/
theorem polyPuncturedValueSum_sharpValueSumPoly {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    polyPuncturedValueSum p (sharpValueSumPoly p) = p - 1 := by
  have hfull := polyValueSum_sharpValueSumPoly hp2
  rw [polyValueSum_eq_val_add_punctured, eval_sharpValueSumPoly_zero hp2, ZMod.val_one] at hfull
  omega

/-- Primality fact for `5` for the $\mathrm{ZMod}\, 5$ witness, kept as a file-local instance. -/
@[local instance] private lemma fact_prime_five_polysum : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- On $\mathrm{ZMod}\, 5$, the polynomial $2X^2 + X$ has punctured value sum $5$. -/
theorem polyPuncturedValueSum_two_mul_X_sq_add_X_five :
    polyPuncturedValueSum 5 (2 * Polynomial.X ^ 2 + Polynomial.X) = 5 := by
  rw [polyPuncturedValueSum_eq_sum_Ico]
  have hico : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hico]
  simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, mem_insert, OfNat.one_ne_ofNat,
    mem_singleton, or_self, not_false_eq_true, sum_insert, Nat.cast_one, one_pow, mul_one,
    Nat.reduceEqDiff, Nat.cast_ofNat, sum_singleton]
  decide

/-- On $\mathrm{ZMod}\, 5$, the polynomial $2X^2 + X$ has `natDegree` equal to $(5 - 1) / 2 = 2$. -/
theorem natDegree_two_mul_X_sq_add_X_five :
    (2 * Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 5)).natDegree = (5 - 1) / 2 := by
  have h2 : (2 : Polynomial (ZMod 5)) = Polynomial.C 2 := rfl
  have hlt : (Polynomial.X : Polynomial (ZMod 5)).natDegree <
      (2 * Polynomial.X ^ 2 : Polynomial (ZMod 5)).natDegree := by
    rw [Polynomial.natDegree_X, h2, Polynomial.natDegree_C_mul_X_pow 2 2 (by decide)]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h2,
    Polynomial.natDegree_C_mul_X_pow 2 2 (by decide)]

/-- On $\mathrm{ZMod}\, 5$, the polynomial $2X^2 + X$ does not induce a constant function. -/
theorem not_isConstPolyFun_two_mul_X_sq_add_X_five :
    ¬ @IsConstPolyFun (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (2 * Polynomial.X ^ 2 + Polynomial.X) := by
  rintro ⟨c, hc⟩
  have h0 : (2 * Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 5)).eval 0 = 0 := by simp
  have h1 : (2 * Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 5)).eval 1 = 3 := by
    simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, one_pow, mul_one]
    decide
  have h03 : (0 : ZMod 5) = 3 := by rw [← h0, ← h1, hc 0, hc 1]
  exact absurd h03 (by decide)

/-- Existence of a non-constant degree-$(5 - 1)/2$ witness on $\mathrm{ZMod}\, 5$ attaining
`polyPuncturedValueSum 5 g = 5`. -/
theorem exists_sharp_polyPuncturedValueSum_five :
    ∃ g : Polynomial (ZMod 5),
      polyPuncturedValueSum 5 g = 5 ∧ g.natDegree = (5 - 1) / 2 ∧
        ¬ @IsConstPolyFun (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) g :=
  ⟨2 * Polynomial.X ^ 2 + Polynomial.X,
    polyPuncturedValueSum_two_mul_X_sq_add_X_five,
    natDegree_two_mul_X_sq_add_X_five,
    not_isConstPolyFun_two_mul_X_sq_add_X_five⟩

/-- For every odd prime $p$, there exists a non-constant polynomial $g \in (\mathrm{ZMod}\, p)[X]$
of degree $(p - 1) / 2$ attaining `polyPuncturedValueSum p g = p`. -/
theorem exists_sharp_polyPuncturedValueSum_of_prime {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ g : Polynomial (ZMod p),
      polyPuncturedValueSum p g = p ∧ g.natDegree = (p - 1) / 2 ∧ ¬ IsConstPolyFun g := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  let g := (sharpValueSumPoly p).comp (Polynomial.X + Polynomial.C a)
  refine ⟨g, ?_, ?_, ?_⟩
  · have hg0 : g.eval 0 = 0 := by
      simp only [g, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add]
      exact eval_sharpValueSumPoly_of_not_isSquare ha
    have hfull : polyValueSum p g = p := by
      dsimp only [g]
      rw [polyValueSum_comp_add_C, polyValueSum_sharpValueSumPoly hp2]
    rw [polyValueSum_eq_val_add_punctured, hg0, ZMod.val_zero, zero_add] at hfull
    exact hfull
  · dsimp only [g]
    rw [Polynomial.natDegree_comp, natDegree_sharpValueSumPoly hp2,
      Polynomial.natDegree_X_add_C, mul_one]
  · dsimp only [g]
    rw [isConstPolyFun_comp_add_C_iff]
    exact not_isConstPolyFun_sharpValueSumPoly hp2

/-- Sharpness witness for `main_polyValueSum_natDegree_ge` on $\mathrm{ZMod}\, 5$ via
`sharpValueSumPoly 5`. -/
theorem witness_main_polyValueSum_five :
    polyValueSum 5 (sharpValueSumPoly 5) = 5 ∧
      (sharpValueSumPoly 5).natDegree = (5 - 1) / 2 ∧
      ¬ @IsConstPolyFun (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
          (sharpValueSumPoly 5) :=
  ⟨polyValueSum_sharpValueSumPoly (by decide),
    natDegree_sharpValueSumPoly (by decide),
    not_isConstPolyFun_sharpValueSumPoly (by decide)⟩

end Sharpness

end Papers.arxiv_2212_12823
