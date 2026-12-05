module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ameer Jaber, "On $\phi$-$\delta$-S-primary
   ideals of commutative rings", arXiv:2207.02065, https://arxiv.org/abs/2207.02065. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2207_02065.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Properties and Colon Characterizations of $\phi$-$\delta$-$S$-Primary Ideals

This module formalizes the core structural properties, radical results, colon-ideal
characterizations, and product/intersection theorems in Section 2 of Ameer Jaber, *On
$\phi$-$\delta$-$S$-primary ideals of Commutative rings* (`arXiv:2207.02065`).

## Main declarations

* `isPhiDeltaSPrimary_iSup_of_directed`: directed unions of $\phi$-$\delta$-$S$-primary ideals
  associated to $s \in S$ remain $\phi$-$\delta$-$S$-primary associated to $s$ (Proposition 2.7).
* `isPhiDeltaSPrimary_iInf`: intersections of constant-$\phi$/$\delta$ families of
  $\phi$-$\delta$-$S$-primary ideals under the intersection property (Proposition 2.8).
* `example_2_10`: $\langle 4X \rangle$ in $\mathbb{Z}[X]$ is almost-$\delta_1$-$S$-primary for
  $S = \{2^k : k \ge 0\}$ and $s = 4 = 2^2$, but not almost-$\delta_1$-primary (Example 2.10).
* `IsPhiDeltaSPrimary.radical`, `IsPhiSPrimary.radical_isPhiSPrime`: radical preservation
  (Proposition 2.11 and Corollary 2.12).
* `IsPhiSPrimary.disjoint_colon_radical`, `IsPhiDeltaSPrimary.disjoint_colon_delta`: colon
  disjointness from $S$ (Proposition 2.13 and Corollary 2.14).
* `IsPhiDeltaSPrimary.colon_eq_of_not_mem_colon_delta_sq`,
  `IsPhiSPrimary.colon_eq_of_not_mem_colon_radical`: colon dichotomy for
  $a \notin (\delta(I) : s^2)$ (Theorem 2.15 and Corollary 2.16).
* `IsPhiDeltaSPrimary.pow_two_le_of_not_isDeltaSPrimary`,
  `IsPhiDeltaSPrimary.le_radical_phi_or_span_mul_radical_phi_le`: square containment
  $I^2 \le \phi(I)$ when $I$ is not $\delta$-$S$-primary (Proposition 2.17, Remark 2.18, and
  Corollary 2.19).
* `isPhiDeltaSPrimary_iff_colon_subset_colon_s`,
  `isPhiDeltaSPrimary_iff_colon_subset_colon_delta_s`: three-way colon and ideal-product
  characterizations (Theorems 2.20 and 2.21).
* `IsPhiDeltaSPrimary.colon_singleton`, `IsPhiDeltaSPrimary.colon_ideal`: colon preservation
  $(P : a)$ and $(P : J)$ when disjoint from $S$ (Theorem 2.22 and Corollary 2.23).
* `IsPhiDeltaSPrimary.span_mul_mul_radical_le`, `IsPhiDeltaSPrimary.span_mul_mul_le`: annihilator
  bounds $s I \sqrt{\phi(I)} \le \phi(I)$ and $s I J \le \phi(I)$ (Proposition 2.24 and
  Corollary 2.25).
* `IsPhiDeltaSPrimary.inf_of_not_disjoint`, `IsPhiDeltaSPrimary.mul_of_not_disjoint`: intersection
  and product with an ideal meeting $S$ (Proposition 2.26).

## Source correspondence

* `main.tex` (lines 81–190): Proposition 2.7, Proposition 2.8,
  Example 2.10 (`\label{2amr-23}`), Proposition 2.11, Corollary 2.12, Proposition 2.13,
  Corollary 2.14, Theorem 2.15 (`\label{2amr-1}`), Corollary 2.16, Proposition 2.17
  (`\label{2amr-2}`), Remark 2.18, Corollary 2.19, Theorem 2.20 (`\label{2amr-5}`),
  Theorem 2.21 (`\label{2amr-20}`), Theorem 2.22, Corollary 2.23, Proposition 2.24
  (`\label{2amr-6}`), Corollary 2.25, and Proposition 2.26.

## Formalization notes

* Example 2.10 requires $s = 4 = 2^2 \in S$ rather than $s = 2$ (for $s = 2$,
  $(a, b) = (X, 4)$ gives $4X \in I \setminus I^2$ with $2X \notin I$ and $8 \notin \sqrt{I}$).
* Theorem 2.22 and Corollary 2.23 require $(P : a) \cap S = \emptyset$ and
  $(P : J) \cap S = \emptyset$ respectively (see `Papers/arxiv_2207_02065/Errata.lean`).
* Proposition 2.26 requires $\delta(I) \cap \delta(P) \le \delta(I \cap P)$ (respectively
  $\delta(I) P \le \delta(I P)$).
-/

namespace Papers.arxiv_2207_02065

@[expose] public section

section Helpers

variable {R : Type*} [CommRing R]

private lemma union_ideal_eq_left_or_right {I J K : Ideal R}
    (h : (K : Set R) = (I : Set R) ∪ (J : Set R)) :
    K = I ∨ K = J := by
  by_cases hKI : K = I
  · exact Or.inl hKI
  · right
    have hIK : I ≤ K := fun x hx ↦ by
      rw [← SetLike.mem_coe, h]
      exact Or.inl hx
    have hJK : J ≤ K := fun x hx ↦ by
      rw [← SetLike.mem_coe, h]
      exact Or.inr hx
    obtain ⟨x, hxK, hxI⟩ : ∃ x ∈ K, x ∉ I := by
      by_contra hall
      push Not at hall
      exact hKI (le_antisymm hall hIK)
    have hxJ : x ∈ J := by
      have : x ∈ (I : Set R) ∪ (J : Set R) := h ▸ hxK
      exact this.resolve_left hxI
    refine le_antisymm (fun y hyK ↦ ?_) hJK
    have hy : y ∈ (I : Set R) ∪ (J : Set R) := h ▸ hyK
    rcases hy with hyI | hyJ
    · have hxyK : x + y ∈ K := K.add_mem hxK hyK
      have hxy : x + y ∈ (I : Set R) ∪ (J : Set R) := h ▸ hxyK
      rcases hxy with hxyI | hxyJ
      · exact False.elim (hxI (by simpa using I.sub_mem hxyI hyI))
      · exact by simpa using J.sub_mem hxyJ hxJ
    · exact hyJ

private lemma pow_two_le_iff_forall_mul_mem {I J : Ideal R} :
    I ^ 2 ≤ J ↔ ∀ a ∈ I, ∀ b ∈ I, a * b ∈ J := by
  rw [sq, Ideal.mul_le]

private lemma span_singleton_mul_le_iff {s : R} {A B : Ideal R} :
    Ideal.span {s} * A ≤ B ↔ ∀ a ∈ A, s * a ∈ B := by
  rw [Ideal.mul_le]
  refine ⟨fun h a ha ↦ h s (Ideal.subset_span (Set.mem_singleton _)) a ha, fun h x hx a ha ↦ ?_⟩
  rcases Ideal.mem_span_singleton.mp hx with ⟨r, rfl⟩
  have : s * r * a = r * (s * a) := by ring
  rw [this]
  exact B.mul_mem_left r (h a ha)

end Helpers

/-! ### Unions, Intersections, and Polynomial Example (Propositions 2.7–2.8, Example 2.10) -/

section UnionsAndIntersections

variable {R : Type*} [CommRing R]

/-- Proposition 2.7: Let `{Jᵢ : i ∈ ι}` be a nonempty directed family of `φ`-`δ`-`S`-primary
ideals of `R` associated to `s ∈ S`. Then `⨆ i, Jᵢ` is a `φ`-`δ`-`S`-primary ideal of `R`
associated to `s ∈ S`. -/
theorem isPhiDeltaSPrimary_iSup_of_directed {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {ι : Type*} [Nonempty ι] {J : ι → Ideal R}
    (hdir : Directed (· ≤ ·) J) (hprim : ∀ i, IsPhiDeltaSPrimary φ δ S s (J i)) :
    IsPhiDeltaSPrimary φ δ S s (⨆ i, J i) := by
  have i₀ : ι := Classical.arbitrary ι
  have hcoe : ((⨆ i, J i : Ideal R) : Set R) = ⋃ i, (J i : Set R) :=
    Submodule.coe_iSup_of_directed J hdir
  refine ⟨(hprim i₀).1, ?_, ?_, ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ ((⨆ i, J i : Ideal R) : Set R) := htop ▸ Submodule.mem_top
    rw [hcoe, Set.mem_iUnion] at h1
    obtain ⟨i, hi⟩ := h1
    exact (hprim i).2.1 (Ideal.eq_top_of_isUnit_mem (J i) hi isUnit_one)
  · rw [Set.disjoint_left]
    intro x hx hxS
    rw [hcoe, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.disjoint_left.mp (hprim i).2.2.1 hi hxS
  · intro a b hab hnot
    rw [← SetLike.mem_coe, hcoe, Set.mem_iUnion] at hab
    obtain ⟨t, ht⟩ := hab
    have hnot_t : a * b ∉ φ (J t) := fun hmem ↦
      hnot (φ.monotone (le_iSup J t) hmem)
    rcases (hprim t).2.2.2 ht hnot_t with ha | hb
    · exact Or.inl (le_iSup J t ha)
    · exact Or.inr (δ.monotone (le_iSup J t) hb)

/-- Proposition 2.8: Let `{Qᵢ : i ∈ ι}` be a nonempty family of `φ`-`δ`-`S`-primary ideals of `R`
associated to `s ∈ S` such that `φ(Qᵢ) = φ(Qⱼ)` and `δ(Qᵢ) = δ(Qⱼ)` for all `i, j`, and `φ, δ`
commute with `⨅ i, Qᵢ`. Then `⨅ i, Qᵢ` is a `φ`-`δ`-`S`-primary ideal of `R` associated to
`s ∈ S`. -/
theorem isPhiDeltaSPrimary_iInf {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {ι : Type*} [Nonempty ι] {Q : ι → Ideal R}
    (hprim : ∀ i, IsPhiDeltaSPrimary φ δ S s (Q i))
    (hφ_eq : ∀ i j, φ (Q i) = φ (Q j)) (hδ_eq : ∀ i j, δ (Q i) = δ (Q j))
    (hφ_inf : φ (⨅ i, Q i) = ⨅ i, φ (Q i)) (hδ_inf : δ (⨅ i, Q i) = ⨅ i, δ (Q i)) :
    IsPhiDeltaSPrimary φ δ S s (⨅ i, Q i) := by
  have i₀ : ι := Classical.arbitrary ι
  have hφ_i₀ : φ (⨅ i, Q i) = φ (Q i₀) := by
    rw [hφ_inf]
    exact le_antisymm (iInf_le _ i₀) (le_iInf fun i ↦ (hφ_eq i₀ i).le)
  have hδ_i₀ : δ (⨅ i, Q i) = δ (Q i₀) := by
    rw [hδ_inf]
    exact le_antisymm (iInf_le _ i₀) (le_iInf fun i ↦ (hδ_eq i₀ i).le)
  refine ⟨(hprim i₀).1, ?_, ?_, ?_⟩
  · intro htop
    exact (hprim i₀).2.1 (top_le_iff.mp (htop ▸ iInf_le Q i₀))
  · exact (hprim i₀).2.2.1.mono_left (iInf_le Q i₀)
  · intro a b hab hnot
    by_cases hsb : s * b ∈ δ (⨅ i, Q i)
    · exact Or.inr hsb
    · left
      rw [Ideal.mem_iInf] at hab ⊢
      intro i
      have hnot_i : a * b ∉ φ (Q i) := by
        rw [hφ_eq i i₀, ← hφ_i₀]
        exact hnot
      have hsb_i : s * b ∉ δ (Q i) := by
        rw [hδ_eq i i₀, ← hδ_i₀]
        exact hsb
      exact ((hprim i).2.2.2 (hab i) hnot_i).resolve_right hsb_i

/-- Example 2.10: In `R = ℤ[X]` with `S = {2^k : k ≥ 0}` (`Submonoid.powers 2`), `I = ⟨4X⟩` is
almost-`δ₁`-`S`-primary associated to `4 = 2^2 ∈ S`, and not almost-`δ₁`-primary. -/
theorem example_2_10 :
    let S : Submonoid (Polynomial ℤ) := Submonoid.powers (2 : Polynomial ℤ)
    let I : Ideal (Polynomial ℤ) := Ideal.span {(4 * Polynomial.X : Polynomial ℤ)}
    IsAlmostSPrimary S 4 I ∧
      ¬ IsPhiDeltaPrimary twoReduction radicalExpansion I := by
  intro S I
  have hmemI : ∀ f : Polynomial ℤ, f ∈ I → f.coeff 0 = 0 := by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨q, rfl⟩ := hf
    simp
  have h2X_le_rad : Ideal.span {(2 * Polynomial.X : Polynomial ℤ)} ≤ I.radical := by
    rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨2, ?_⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨Polynomial.X, ?_⟩
    ring
  have hs4 : (4 : Polynomial ℤ) ∈ S := ⟨2, by norm_num⟩
  refine ⟨⟨hs4, ?_, ?_, ?_⟩, ?_⟩
  · intro htop
    have : (1 : Polynomial ℤ) ∈ I := htop ▸ Submodule.mem_top
    have h0 := hmemI 1 this
    simp at h0
  · rw [Set.disjoint_left]
    intro f hfI hfS
    rcases hfS with ⟨k, rfl⟩
    have h0 := hmemI ((2 : Polynomial ℤ) ^ k) hfI
    have hpow : ((2 : Polynomial ℤ) ^ k).coeff 0 = (2 : ℤ) ^ k := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_ofNat]
    rw [hpow] at h0
    exact pow_ne_zero k (by norm_num) h0
  · intro f g hfg _
    have h0 : f.coeff 0 * g.coeff 0 = 0 := by
      have := hmemI (f * g) hfg
      simpa [Polynomial.mul_coeff_zero] using this
    rcases mul_eq_zero.mp h0 with hf0 | hg0
    · left
      rw [Ideal.mem_span_singleton]
      obtain ⟨f₁, hf₁⟩ := Polynomial.X_dvd_iff.mpr hf0
      refine ⟨f₁, ?_⟩
      calc (4 : Polynomial ℤ) * f = 4 * (Polynomial.X * f₁) := by rw [hf₁]
        _ = 4 * Polynomial.X * f₁ := by ring
    · right
      rw [radicalExpansion_apply]
      apply h2X_le_rad
      rw [Ideal.mem_span_singleton]
      obtain ⟨g₁, hg₁⟩ := Polynomial.X_dvd_iff.mpr hg0
      refine ⟨2 * g₁, ?_⟩
      calc (4 : Polynomial ℤ) * g = 4 * (Polynomial.X * g₁) := by rw [hg₁]
        _ = 2 * Polynomial.X * (2 * g₁) := by ring
  · rintro ⟨_, _, _, hprim⟩
    have h4X_mem : (4 : Polynomial ℤ) * Polynomial.X ∈ I :=
      Ideal.subset_span (Set.mem_singleton _)
    have h4X_not : (4 : Polynomial ℤ) * Polynomial.X ∉
        (twoReduction : IdealReduction (Polynomial ℤ)) I := by
      rw [twoReduction_apply, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨q, hq⟩
      have hc1 : ((4 * Polynomial.X : Polynomial ℤ)).coeff 1 =
          ((4 * Polynomial.X) ^ 2 * q).coeff 1 := congrArg (fun p ↦ p.coeff 1) hq
      have hsq : ((4 * Polynomial.X : Polynomial ℤ) ^ 2 * q).coeff 1 = 0 := by
        have : (4 * Polynomial.X : Polynomial ℤ) ^ 2 * q =
            Polynomial.X ^ 2 * (16 * q) := by ring
        rw [this, Polynomial.coeff_X_pow_mul']
        simp
      rw [hsq] at hc1
      simp at hc1
    rcases hprim h4X_mem h4X_not with h4 | hX
    · rw [one_mul] at h4
      have h0 := hmemI 4 h4
      have : ((4 : Polynomial ℤ)).coeff 0 = 4 := Polynomial.coeff_ofNat_zero 4
      linarith
    · rw [one_mul, radicalExpansion_apply] at hX
      obtain ⟨n, hn⟩ := hX
      have h0 := hmemI (Polynomial.X ^ n) hn
      have hpow : (Polynomial.X ^ n : Polynomial ℤ).coeff 0 = (0 : ℤ) ^ n := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hpow] at h0
      cases n with
      | zero => simp at h0
      | succ m =>
        have h1 : ((4 * Polynomial.X : Polynomial ℤ)).coeff (m + 1) = 0 ∨ m + 1 = 1 := by
          by_cases hm : m = 0
          · right; omega
          · left
            have : (4 * Polynomial.X : Polynomial ℤ) = Polynomial.C 4 * Polynomial.X := by
              simp
            rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X]
            simp [hm]
        rcases h1 with hzero | hm1
        · rw [Ideal.mem_span_singleton] at hn
          obtain ⟨q, hq⟩ := hn
          have hcm : (Polynomial.X ^ (m + 1) : Polynomial ℤ).coeff (m + 1) =
              ((4 * Polynomial.X) * q).coeff (m + 1) := congrArg (fun p ↦ p.coeff (m + 1)) hq
          rw [Polynomial.coeff_X_pow_self] at hcm
          have h4m : ((4 * Polynomial.X : Polynomial ℤ) * q).coeff (m + 1) =
              4 * (Polynomial.X * q).coeff (m + 1) := by
            have : (4 * Polynomial.X : Polynomial ℤ) * q = Polynomial.C 4 * (Polynomial.X * q) := by
              simp [mul_assoc]
            rw [this, Polynomial.coeff_C_mul]
          omega
        · have : m = 0 := by omega
          subst this
          rw [pow_one, Ideal.mem_span_singleton] at hn
          obtain ⟨q, hq⟩ := hn
          have hc1 : (Polynomial.X : Polynomial ℤ).coeff 1 =
              ((4 * Polynomial.X) * q).coeff 1 := congrArg (fun p ↦ p.coeff 1) hq
          have h4c1 : ((4 * Polynomial.X : Polynomial ℤ) * q).coeff 1 =
              4 * (Polynomial.X * q).coeff 1 := by
            have : (4 * Polynomial.X : Polynomial ℤ) * q = Polynomial.C 4 * (Polynomial.X * q) := by
              simp [mul_assoc]
            rw [this, Polynomial.coeff_C_mul]
          simp only [Polynomial.coeff_X_one] at hc1
          omega

end UnionsAndIntersections

/-! ### Radical, Colon Dichotomy, and Square Containment (Propositions 2.11–2.21) -/

section RadicalAndColon

variable {R : Type*} [CommRing R]

/-- Proposition 2.11: If `I` is a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S` such that
`√(δ(I)) ≤ δ(√I)` and `√(φ(I)) ≤ φ(√I)`, then `√I` is `φ`-`δ`-`S`-primary associated to `s`. -/
theorem IsPhiDeltaSPrimary.radical {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I : Ideal R} (hI : IsPhiDeltaSPrimary φ δ S s I)
    (hδ : (δ I).radical ≤ δ I.radical) (hφ : (φ I).radical ≤ φ I.radical) :
    IsPhiDeltaSPrimary φ δ S s I.radical := by
  rcases hI with ⟨hs, htop, hdisj, hprim⟩
  refine ⟨hs, fun htop_rad ↦ htop ((Ideal.eq_top_iff_one I).mpr (by
    obtain ⟨n, hn⟩ := (Ideal.eq_top_iff_one I.radical).mp htop_rad
    simpa using hn)), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨n, hxn⟩ hxS
    exact Set.disjoint_left.mp hdisj hxn (S.pow_mem hxS n)
  · intro a b hab hnot
    obtain ⟨n, hpow⟩ := hab
    rw [mul_pow] at hpow
    have hnot_pow : a ^ n * b ^ n ∉ φ I := fun hmem ↦
      hnot (hφ ⟨n, by rwa [mul_pow]⟩)
    cases n with
    | zero =>
      simp only [pow_zero, mul_one] at hpow
      exact False.elim (htop (Ideal.eq_top_of_isUnit_mem I hpow isUnit_one))
    | succ m =>
      rcases hprim hpow hnot_pow with ha | hb
      · left
        refine ⟨m + 1, ?_⟩
        have hmul : (s * a) ^ (m + 1) = s ^ m * (s * a ^ (m + 1)) := by ring
        rw [hmul]
        exact I.mul_mem_left (s ^ m) ha
      · right
        apply hδ
        refine ⟨m + 1, ?_⟩
        have hmul : (s * b) ^ (m + 1) = s ^ m * (s * b ^ (m + 1)) := by ring
        rw [hmul]
        exact (δ I).mul_mem_left (s ^ m) hb

/-- Corollary 2.12: If `I` is a `φ`-`S`-primary ideal of `R` associated to `s ∈ S` with
`√(φ(I)) ≤ φ(√I)`, then `√I` is a `φ`-`S`-prime ideal of `R` associated to `s`. -/
theorem IsPhiSPrimary.radical_isPhiSPrime {φ : IdealReduction R} {S : Submonoid R} {s : R}
    {I : Ideal R} (hI : IsPhiSPrimary φ S s I) (hφ : (φ I).radical ≤ φ I.radical) :
    IsPhiSPrime φ S s I.radical := by
  have hrad := hI.radical (by simp [Ideal.radical_idem]) hφ
  refine ⟨hrad.1, hrad.2.1, hrad.2.2.1, fun hab hnot ↦ ?_⟩
  simpa using hrad.2.2.2 hab hnot

/-- Proposition 2.13: Let `I` be a `φ`-`S`-primary ideal of `R` associated to `s ∈ S` with
`√(φ(I)) ≤ φ(√I)` and `(φ(√I) : x) ≤ (φ(√I) : s)` for all `x ∈ S`. If `a ∉ (√I : s)`, then
`Disjoint (√I : a) S`. -/
theorem IsPhiSPrimary.disjoint_colon_radical {φ : IdealReduction R} {S : Submonoid R} {s : R}
    {I : Ideal R} (hI : IsPhiSPrimary φ S s I) (hφ : (φ I).radical ≤ φ I.radical)
    (hcolon : ∀ x ∈ S, (φ I.radical).colon {x} ≤ (φ I.radical).colon {s})
    {a : R} (ha : a ∉ I.radical.colon {s}) :
    Disjoint ((I.radical.colon {a} : Ideal R) : Set R) (S : Set R) := by
  have hprime := hI.radical_isPhiSPrime hφ
  rw [Set.disjoint_left]
  intro t hta htS
  rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul] at hta
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha
  by_cases hta_φ : t * a ∈ φ I.radical
  · have ha_φs : a ∈ (φ I.radical).colon {s} :=
      hcolon t htS (Submodule.mem_colon_singleton.mpr (by simpa [mul_comm] using hta_φ))
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha_φs
    exact ha (φ.apply_le I.radical ha_φs)
  · rcases hprime.2.2.2 hta hta_φ with hst | hsa
    · exact Set.disjoint_left.mp hprime.2.2.1 hst (S.mul_mem hprime.1 htS)
    · rw [idExpansion_apply] at hsa
      exact ha (mul_comm s a ▸ hsa)

/-- Corollary 2.14: Let `I` be a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S` with
`δ(I) ≤ √I`, `(φ(√I) : x) ≤ (φ(√I) : s)` for all `x ∈ S`, and `(δ(I) : s) = (√I : s)`. Then
`(δ(I) : s) = (δ(I) : s^2)` and for every `a ∉ (δ(I) : s)`, `Disjoint (δ(I) : a) S`. -/
theorem IsPhiDeltaSPrimary.disjoint_colon_delta {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I : Ideal R} (hI : IsPhiDeltaSPrimary φ δ S s I)
    (hδ_le : δ I ≤ I.radical)
    (hcolon : ∀ x ∈ S, (φ I.radical).colon {x} ≤ (φ I.radical).colon {s})
    (heq : (δ I).colon {s} = I.radical.colon {s}) :
    (δ I).colon {s} = (δ I).colon {s ^ 2} ∧
      ∀ a : R, a ∉ (δ I).colon {s} →
        Disjoint (((δ I).colon {a} : Ideal R) : Set R) (S : Set R) := by
  have hrad_sq : I.radical.colon {s} = I.radical.colon {s ^ 2} := by
    ext x
    simp only [Submodule.mem_colon_singleton, smul_eq_mul]
    constructor
    · intro h
      have : x * s ^ 2 = s * (x * s) := by ring
      rw [this]
      exact I.radical.mul_mem_left s h
    · intro h
      obtain ⟨n, hn⟩ := h
      refine ⟨2 * n, ?_⟩
      have hpow : (x * s) ^ (2 * n) = (x * s ^ 2) ^ n * x ^ n := by ring
      rw [hpow]
      exact I.mul_mem_right (x ^ n) hn
  have hδ_sq : (δ I).colon {s} = (δ I).colon {s ^ 2} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx ⊢
      have : x * s ^ 2 = s * (x * s) := by ring
      rw [this]
      exact (δ I).mul_mem_left s hx
    · calc (δ I).colon {s ^ 2} ≤ I.radical.colon {s ^ 2} :=
          Submodule.colon_mono hδ_le (Set.Subset.refl _)
        _ = I.radical.colon {s} := hrad_sq.symm
        _ = (δ I).colon {s} := heq.symm
  refine ⟨hδ_sq, fun a ha ↦ ?_⟩
  have hsa_not_rad : s * a ∉ I.radical := by
    intro hsa
    apply ha
    rw [heq, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hsa
  rw [Set.disjoint_left]
  intro t ht htS
  rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul] at ht
  have hta_rad : t * a ∈ I.radical := hδ_le ht
  obtain ⟨k, hk⟩ := hta_rad
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    rw [pow_zero] at hk
    exact hI.2.1 ((Ideal.eq_top_iff_one I).mpr hk)
  have hnot_pow : ∀ n : ℕ, 1 ≤ n → ∀ u ∈ S, u * a ^ n ∉ I := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1 u huS hmem
      have hnot_φ : u * a ^ n ∉ φ I := by
        intro hφ_mem
        have hφ_rad : u * a ^ n ∈ φ I.radical := φ.monotone Ideal.le_radical hφ_mem
        have hcol_u : a ^ n ∈ (φ I.radical).colon {u} := by
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
          exact hφ_rad
        have hcol_s : a ^ n ∈ (φ I.radical).colon {s} := hcolon u huS hcol_u
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hcol_s
        have hsan : (s * a) ^ n ∈ I.radical := by
          have hpow : (s * a) ^ n = (s * a ^ n) * s ^ (n - 1) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
            simp only [Nat.succ_sub_one]
            rw [pow_succ', pow_succ']
            ring
          rw [hpow]
          exact I.radical.mul_mem_right _ (φ.apply_le I.radical hcol_s)
        rcases hsan with ⟨r, hr⟩
        exact hsa_not_rad ⟨n * r, by rwa [pow_mul]⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      rcases m with _ | m
      · simp only [pow_one] at hmem hnot_φ
        rcases hI.2.2.2 hmem hnot_φ with hsu | hsa
        · exact Set.disjoint_left.mp hI.2.2.1 hsu (mul_mem hI.1 huS)
        · exact hsa_not_rad (hδ_le hsa)
      · have hsplit : (u * a ^ (m + 1)) * a ∈ I := by
          have heq_pow : (u * a ^ (m + 1)) * a = u * a ^ (m + 2) := by ring
          rw [heq_pow]
          exact hmem
        have hsplit_not_φ : (u * a ^ (m + 1)) * a ∉ φ I := by
          have heq_pow : (u * a ^ (m + 1)) * a = u * a ^ (m + 2) := by ring
          rw [heq_pow]
          exact hnot_φ
        rcases hI.2.2.2 hsplit hsplit_not_φ with hsu | hsa
        · have hstep : (s * u) * a ^ (m + 1) ∈ I := by
            rw [mul_assoc]
            exact hsu
          exact ih (m + 1) (by omega) (by omega) (s * u) (mul_mem hI.1 huS) hstep
        · exact hsa_not_rad (hδ_le hsa)
  exact hnot_pow k hk_pos (t ^ k) (pow_mem htS k) (by rwa [mul_pow] at hk)

/-- Theorem 2.15: Let `I` be a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S`. If
`a ∉ (δ(I) : s^2)`, then `(I : s * a) = (I : s)` or `(I : s * a) = (φ(I) : s * a)`. -/
theorem IsPhiDeltaSPrimary.colon_eq_of_not_mem_colon_delta_sq {φ : IdealReduction R}
    {δ : IdealExpansion R} {S : Submonoid R} {s : R} {I : Ideal R}
    (hI : IsPhiDeltaSPrimary φ δ S s I) {a : R} (ha : a ∉ (δ I).colon {s ^ 2}) :
    I.colon {s * a} = I.colon {s} ∨ I.colon {s * a} = (φ I).colon {s * a} := by
  apply union_ideal_eq_left_or_right
  ext r
  simp only [SetLike.mem_coe, Set.mem_union, Submodule.mem_colon_singleton, smul_eq_mul]
  constructor
  · intro hrsa
    by_cases hrφ : r * (s * a) ∈ φ I
    · exact Or.inr hrφ
    · left
      rcases hI.2.2.2 hrsa hrφ with hsr | hssa
      · simpa [mul_comm] using hsr
      · exfalso
        apply ha
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        simpa [sq, mul_comm, mul_left_comm, mul_assoc] using hssa
  · rintro (hrs | hrφ)
    · have : s * a * r = a * (r * s) := by ring
      rw [mul_comm r, this]
      exact I.mul_mem_left a hrs
    · exact φ.apply_le I hrφ

/-- Corollary 2.16: Let `I` be a `φ`-`S`-primary ideal of `R` associated to `s ∈ S`. If
`a ∉ (√I : s)`, then `(I : s * a) = (I : s)` or `(I : s * a) = (φ(I) : s * a)`. -/
theorem IsPhiSPrimary.colon_eq_of_not_mem_colon_radical {φ : IdealReduction R}
    {S : Submonoid R} {s : R} {I : Ideal R} (hI : IsPhiSPrimary φ S s I)
    {a : R} (ha : a ∉ I.radical.colon {s}) :
    I.colon {s * a} = I.colon {s} ∨ I.colon {s * a} = (φ I).colon {s * a} := by
  apply hI.colon_eq_of_not_mem_colon_delta_sq
  rw [radicalExpansion_apply, Submodule.mem_colon_singleton, smul_eq_mul] at *
  intro h
  apply ha
  obtain ⟨n, hn⟩ := h
  refine ⟨2 * n, ?_⟩
  have hpow : (a * s) ^ (2 * n) = (a * s ^ 2) ^ n * a ^ n := by ring
  rw [hpow]
  exact I.mul_mem_right (a ^ n) hn

/-- Proposition 2.17: Let `I` be a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S`. If
`I` is not `δ`-`S`-primary associated to `s`, then `I ^ 2 ≤ φ I`. -/
theorem IsPhiDeltaSPrimary.pow_two_le_of_not_isDeltaSPrimary {φ : IdealReduction R}
    {δ : IdealExpansion R} {S : Submonoid R} {s : R} {I : Ideal R}
    (hI : IsPhiDeltaSPrimary φ δ S s I) (hnot : ¬ IsDeltaSPrimary δ S s I) :
    I ^ 2 ≤ φ I := by
  by_contra hsq
  apply hnot
  refine ⟨hI.1, hI.2.1, hI.2.2.1, fun {a b} hab ↦ ?_⟩
  by_cases hab_φ : a * b ∈ φ I
  · by_cases haI : ∀ p ∈ I, a * p ∈ φ I
    · by_cases hbI : ∀ q ∈ I, b * q ∈ φ I
      · rw [pow_two_le_iff_forall_mul_mem] at hsq
        push Not at hsq
        obtain ⟨p, hp, q, hq, hpq⟩ := hsq
        have hmem : (a + p) * (b + q) ∈ I := by
          have : (a + p) * (b + q) = a * b + a * q + p * b + p * q := by ring
          rw [this]
          exact I.add_mem (I.add_mem (I.add_mem hab (I.mul_mem_left a hq))
            (I.mul_mem_right b hp)) (I.mul_mem_left p hq)
        have hnot_mem : (a + p) * (b + q) ∉ φ I := by
          intro h1
          have h2 : (a + p) * (b + q) - (a * b + a * q + b * p) = p * q := by ring
          apply hpq
          rw [← h2]
          exact (φ I).sub_mem h1 ((φ I).add_mem ((φ I).add_mem hab_φ (haI q hq)) (hbI p hp))
        rcases hI.2.2.2 hmem hnot_mem with h1 | h2
        · left
          have : s * a = s * (a + p) - s * p := by ring
          rw [this]
          exact I.sub_mem h1 (I.mul_mem_left s hp)
        · right
          have : s * b = s * (b + q) - s * q := by ring
          rw [this]
          exact (δ I).sub_mem h2 (δ.le_apply I (I.mul_mem_left s hq))
      · push Not at hbI
        obtain ⟨q, hq, hbq⟩ := hbI
        have hmem : (a + q) * b ∈ I := by
          rw [add_mul]
          exact I.add_mem hab (I.mul_mem_right b hq)
        have hnot_mem : (a + q) * b ∉ φ I := by
          intro h1
          apply hbq
          have : b * q = (a + q) * b - a * b := by ring
          rw [this]
          exact (φ I).sub_mem h1 hab_φ
        rcases hI.2.2.2 hmem hnot_mem with h1 | h2
        · left
          have : s * a = s * (a + q) - s * q := by ring
          rw [this]
          exact I.sub_mem h1 (I.mul_mem_left s hq)
        · exact Or.inr h2
    · push Not at haI
      obtain ⟨p, hp, hap⟩ := haI
      have hmem : a * (p + b) ∈ I := by
        rw [mul_add]
        exact I.add_mem (I.mul_mem_left a hp) hab
      have hnot_mem : a * (p + b) ∉ φ I := by
        intro h1
        apply hap
        have : a * p = a * (p + b) - a * b := by ring
        rw [this]
        exact (φ I).sub_mem h1 hab_φ
      rcases hI.2.2.2 hmem hnot_mem with h1 | h2
      · exact Or.inl h1
      · right
        have : s * b = s * (p + b) - s * p := by ring
        rw [this]
        exact (δ I).sub_mem h2 (δ.le_apply I (I.mul_mem_left s hp))
  · exact hI.2.2.2 hab hab_φ

/-- Remark 2.18(1): If `I` is a weakly prime ideal of `R` that is not prime, then `I ^ 2 = ⊥`. -/
lemma IsWeaklyPrime.pow_two_eq_bot_of_not_isPrime {I : Ideal R} (hI : IsWeaklyPrime I)
    (hnot : ¬ I.IsPrime) :
    I ^ 2 = ⊥ := by
  rw [← le_bot_iff]
  apply hI.pow_two_le_of_not_isDeltaSPrimary
  rintro ⟨_, htop, _, hprim⟩
  apply hnot
  refine ⟨htop, fun {a b} hab ↦ ?_⟩
  simpa using hprim hab

/-- Remark 2.18(2): If `I` is a weakly primary ideal of `R` that is not primary, then
`I ^ 2 = ⊥`. -/
lemma IsWeaklyPrimary.pow_two_eq_bot_of_not_isPrimary {I : Ideal R} (hI : IsWeaklyPrimary I)
    (hnot : ¬ I.IsPrimary) :
    I ^ 2 = ⊥ := by
  rw [← le_bot_iff]
  apply hI.pow_two_le_of_not_isDeltaSPrimary
  rintro ⟨_, htop, _, hprim⟩
  apply hnot
  rw [Ideal.isPrimary_iff]
  refine ⟨htop, fun {a b} hab ↦ ?_⟩
  simpa using hprim hab

/-- Remark 2.18(3): If `I` is an `n`-almost primary ideal of `R` (`2 ≤ n`) that is not primary,
then `I ^ 2 = I ^ n`. -/
lemma IsNAlmostPrimary.pow_two_eq_pow_of_not_isPrimary {n : ℕ} (hn : 2 ≤ n) {I : Ideal R}
    (hI : IsNAlmostPrimary n (by omega) I) (hnot : ¬ I.IsPrimary) :
    I ^ 2 = I ^ n := by
  refine le_antisymm ?_ (Ideal.pow_le_pow_right hn)
  apply hI.pow_two_le_of_not_isDeltaSPrimary
  rintro ⟨_, htop, _, hprim⟩
  apply hnot
  rw [Ideal.isPrimary_iff]
  refine ⟨htop, fun {a b} hab ↦ ?_⟩
  simpa using hprim hab

/-- Corollary 2.19: Let `I` be a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S`. Then
`I ≤ √(φ(I))` or `Ideal.span {s} * √(φ(I)) ≤ δ(I)`. -/
theorem IsPhiDeltaSPrimary.le_radical_phi_or_span_mul_radical_phi_le {φ : IdealReduction R}
    {δ : IdealExpansion R} {S : Submonoid R} {s : R} {I : Ideal R}
    (hI : IsPhiDeltaSPrimary φ δ S s I) :
    I ≤ (φ I).radical ∨ Ideal.span {s} * (φ I).radical ≤ δ I := by
  by_cases hsub : I ≤ (φ I).radical
  · exact Or.inl hsub
  · right
    have hnot_sq : ¬ I ^ 2 ≤ φ I := fun hsq ↦
      hsub fun z hz ↦ ⟨2, hsq (by rw [sq, sq]; exact Ideal.mul_mem_mul hz hz)⟩
    have hdelta : IsDeltaSPrimary δ S s I := by
      by_contra hnot_d
      exact hnot_sq (hI.pow_two_le_of_not_isDeltaSPrimary hnot_d)
    rw [span_singleton_mul_le_iff]
    intro y ⟨k, hk⟩
    by_contra hsy
    have hdown : ∀ m : ℕ, s ^ m * y ^ (k - m) ∈ I := by
      intro m
      induction m with
      | zero =>
        simpa using φ.apply_le I hk
      | succ m ih =>
        by_cases hmk : m + 1 ≤ k
        · have hsub_eq : k - m = (k - (m + 1)) + 1 := by omega
          have hprod : (s ^ m * y ^ (k - (m + 1))) * y ∈ I := by
            convert ih using 1
            rw [hsub_eq, pow_succ]
            ring
          rcases hdelta.2.2.2 hprod with ha | hb
          · convert ha using 1
            rw [pow_succ']
            ring
          · exact False.elim (hsy hb)
        · have h0 : k - (m + 1) = 0 := by omega
          have h0' : k - m = 0 := by omega
          rw [h0', pow_zero, mul_one] at ih
          rw [h0, pow_zero, mul_one, pow_succ]
          exact I.mul_mem_right s ih
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero] at hk
      exact hI.2.1 (Ideal.eq_top_of_isUnit_mem I (φ.apply_le I hk) isUnit_one)
    · have hsk : s ^ k ∈ I := by
        simpa [Nat.sub_self] using hdown k
      exact Set.disjoint_left.mp hI.2.2.1 hsk (S.pow_mem hI.1 k)

/-- Theorem 2.20: For a proper ideal `I` of `R` disjoint from `S` and `s ∈ S`, the following are
equivalent:
(1) `I` is `φ`-`δ`-`S`-primary associated to `s ∈ S`;
(2) for each `a ∉ (δ(I) : s)`, `(I : a) ≤ (I : s)` or `(I : a) = (φ(I) : a)`;
(3) for all ideals `A, B` of `R`, `A * B ≤ I` and `¬ A * B ≤ φ(I)` imply
    `Ideal.span {s} * A ≤ I` or `Ideal.span {s} * B ≤ δ(I)`. -/
theorem isPhiDeltaSPrimary_iff_colon_subset_colon_s {φ : IdealReduction R}
    {δ : IdealExpansion R} {S : Submonoid R} {s : R} {I : Ideal R}
    (hs : s ∈ S) (htop : I ≠ ⊤) (hdisj : Disjoint (I : Set R) (S : Set R)) :
    List.TFAE [
      IsPhiDeltaSPrimary φ δ S s I,
      ∀ a : R, a ∉ (δ I).colon {s} → I.colon {a} ≤ I.colon {s} ∨ I.colon {a} = (φ I).colon {a},
      ∀ A B : Ideal R, A * B ≤ I → ¬ A * B ≤ φ I →
        Ideal.span {s} * A ≤ I ∨ Ideal.span {s} * B ≤ δ I
    ] := by
  tfae_have 1 → 2 := by
    intro hI a ha
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at ha
    by_cases heq : I.colon {a} = (φ I).colon {a}
    · exact Or.inr heq
    · left
      have hsub : (φ I).colon {a} ≤ I.colon {a} :=
        Submodule.colon_mono (φ.apply_le I) (Set.Subset.refl _)
      obtain ⟨r', hr'I, hr'φ⟩ : ∃ r' ∈ I.colon {a}, r' ∉ (φ I).colon {a} := by
        by_contra hall
        push Not at hall
        exact heq (le_antisymm hall hsub)
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr'I hr'φ
      have hsr' : s * r' ∈ I := (hI.2.2.2 hr'I hr'φ).resolve_right ha
      intro r hr
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
      by_cases hrφ : r * a ∈ φ I
      · have hprod : (r + r') * a ∈ I := by
          rw [add_mul]
          exact I.add_mem hr hr'I
        have hnot_prod : (r + r') * a ∉ φ I := by
          intro h1
          apply hr'φ
          have : r' * a = (r + r') * a - r * a := by ring
          rw [this]
          exact (φ I).sub_mem h1 hrφ
        have hsum : s * (r + r') ∈ I := (hI.2.2.2 hprod hnot_prod).resolve_right ha
        have : r * s = s * (r + r') - s * r' := by ring
        rw [this]
        exact I.sub_mem hsum hsr'
      · have hsr : s * r ∈ I := (hI.2.2.2 hr hrφ).resolve_right ha
        rwa [mul_comm]
  tfae_have 2 → 1 := by
    intro h2
    refine ⟨hs, htop, hdisj, fun {a b} hab hnot ↦ ?_⟩
    by_cases hsb : s * b ∈ δ I
    · exact Or.inr hsb
    · left
      have hb_not : b ∉ (δ I).colon {s} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact hsb
      have ha_mem : a ∈ I.colon {b} := Submodule.mem_colon_singleton.mpr hab
      have ha_not_φ : a ∉ (φ I).colon {b} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        exact hnot
      rcases h2 b hb_not with hsub | heq
      · have has : a ∈ I.colon {s} := hsub ha_mem
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at has
        exact has
      · exfalso
        exact ha_not_φ (heq ▸ ha_mem)
  tfae_have 2 → 3 := by
    intro h2 A B hAB hAB_not
    by_contra hneither
    push Not at hneither
    obtain ⟨hsA, hsB⟩ := hneither
    rw [span_singleton_mul_le_iff] at hsA hsB
    obtain ⟨b, hbB, hsb⟩ : ∃ b ∈ B, s * b ∉ δ I := by
      by_contra hall
      push Not at hall
      exact hsB hall
    have hb_not : b ∉ (δ I).colon {s} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact hsb
    have hA_le_Ib : A ≤ I.colon {b} := fun a haA ↦
      Submodule.mem_colon_singleton.mpr (hAB (Ideal.mul_mem_mul haA hbB))
    have hA_not_Is : ¬ A ≤ I.colon {s} := fun hle ↦
      hsA fun a haA ↦ by
        have := hle haA
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
        exact this
    have hIb_eq : I.colon {b} = (φ I).colon {b} :=
      (h2 b hb_not).resolve_left fun hle ↦ hA_not_Is (hA_le_Ib.trans hle)
    apply hAB_not
    rw [Ideal.mul_le]
    intro a haA c hcB
    by_cases hsc : s * c ∈ δ I
    · have hbc_not : b + c ∉ (δ I).colon {s} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        intro hmem
        apply hsb
        have : s * b = (b + c) * s - s * c := by ring
        rw [this]
        exact (δ I).sub_mem hmem hsc
      have hA_le_Ibc : A ≤ I.colon {b + c} := fun x hxA ↦
        Submodule.mem_colon_singleton.mpr (hAB (Ideal.mul_mem_mul hxA (B.add_mem hbB hcB)))
      have hIbc_eq : I.colon {b + c} = (φ I).colon {b + c} :=
        (h2 (b + c) hbc_not).resolve_left fun hle ↦ hA_not_Is (hA_le_Ibc.trans hle)
      have hab_φ : a * b ∈ φ I := by
        have := hIb_eq ▸ hA_le_Ib haA
        rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
      have habc_φ : a * (b + c) ∈ φ I := by
        have := hIbc_eq ▸ hA_le_Ibc haA
        rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
      have : a * c = a * (b + c) - a * b := by ring
      rw [this]
      exact (φ I).sub_mem habc_φ hab_φ
    · have hc_not : c ∉ (δ I).colon {s} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact hsc
      have hA_le_Ic : A ≤ I.colon {c} := fun x hxA ↦
        Submodule.mem_colon_singleton.mpr (hAB (Ideal.mul_mem_mul hxA hcB))
      have hIc_eq : I.colon {c} = (φ I).colon {c} :=
        (h2 c hc_not).resolve_left fun hle ↦ hA_not_Is (hA_le_Ic.trans hle)
      have := hIc_eq ▸ hA_le_Ic haA
      rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
  tfae_have 3 → 1 := by
    intro h3
    refine ⟨hs, htop, hdisj, fun {a b} hab hnot ↦ ?_⟩
    have hAB : Ideal.span {a} * Ideal.span {b} ≤ I := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hab
    have hAB_not : ¬ Ideal.span {a} * Ideal.span {b} ≤ φ I := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hnot
    rcases h3 _ _ hAB hAB_not with ha | hb
    · left
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem] at ha
      exact ha
    · right
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem] at hb
      exact hb
  tfae_finish

/-- Theorem 2.21: For a proper ideal `I` of `R` disjoint from `S` and `s ∈ S`, the following are
equivalent:
(1) `I` is `φ`-`δ`-`S`-primary associated to `s ∈ S`;
(2) for each `a ∉ (I : s)`, `(I : a) ≤ (δ(I) : s)` or `(I : a) = (φ(I) : a)`;
(3) for all ideals `A, B` of `R`, `A * B ≤ I` and `¬ A * B ≤ φ(I)` imply
    `Ideal.span {s} * A ≤ I` or `Ideal.span {s} * B ≤ δ(I)`. -/
theorem isPhiDeltaSPrimary_iff_colon_subset_colon_delta_s {φ : IdealReduction R}
    {δ : IdealExpansion R} {S : Submonoid R} {s : R} {I : Ideal R}
    (hs : s ∈ S) (htop : I ≠ ⊤) (hdisj : Disjoint (I : Set R) (S : Set R)) :
    List.TFAE [
      IsPhiDeltaSPrimary φ δ S s I,
      ∀ a : R, a ∉ I.colon {s} → I.colon {a} ≤ (δ I).colon {s} ∨ I.colon {a} = (φ I).colon {a},
      ∀ A B : Ideal R, A * B ≤ I → ¬ A * B ≤ φ I →
        Ideal.span {s} * A ≤ I ∨ Ideal.span {s} * B ≤ δ I
    ] := by
  tfae_have 1 → 2 := by
    intro hI a ha
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at ha
    by_cases heq : I.colon {a} = (φ I).colon {a}
    · exact Or.inr heq
    · left
      have hsub : (φ I).colon {a} ≤ I.colon {a} :=
        Submodule.colon_mono (φ.apply_le I) (Set.Subset.refl _)
      obtain ⟨r', hr'I, hr'φ⟩ : ∃ r' ∈ I.colon {a}, r' ∉ (φ I).colon {a} := by
        by_contra hall
        push Not at hall
        exact heq (le_antisymm hall hsub)
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr'I hr'φ
      have hsr' : s * r' ∈ δ I :=
        (hI.2.2.2 (mul_comm a r' ▸ hr'I) (mul_comm a r' ▸ hr'φ)).resolve_left ha
      intro r hr
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
      by_cases hrφ : r * a ∈ φ I
      · have hprod : a * (r + r') ∈ I := by
          rw [mul_add]
          exact I.add_mem (mul_comm a r ▸ hr) (mul_comm a r' ▸ hr'I)
        have hnot_prod : a * (r + r') ∉ φ I := by
          intro h1
          apply hr'φ
          have : r' * a = a * (r + r') - r * a := by ring
          rw [this]
          exact (φ I).sub_mem h1 hrφ
        have hsum : s * (r + r') ∈ δ I := (hI.2.2.2 hprod hnot_prod).resolve_left ha
        have : r * s = s * (r + r') - s * r' := by ring
        rw [this]
        exact (δ I).sub_mem hsum hsr'
      · have hsr : s * r ∈ δ I :=
          (hI.2.2.2 (mul_comm r a ▸ hr) (mul_comm r a ▸ hrφ)).resolve_left ha
        rwa [mul_comm]
  tfae_have 2 → 1 := by
    intro h2
    refine ⟨hs, htop, hdisj, fun {a b} hab hnot ↦ ?_⟩
    by_cases hsa : s * a ∈ I
    · exact Or.inl hsa
    · right
      have ha_not : a ∉ I.colon {s} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact hsa
      have hb_mem : b ∈ I.colon {a} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact hab
      have hb_not_φ : b ∉ (φ I).colon {a} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact hnot
      rcases h2 a ha_not with hsub | heq
      · have hbs : b ∈ (δ I).colon {s} := hsub hb_mem
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hbs
        exact hbs
      · exfalso
        exact hb_not_φ (heq ▸ hb_mem)
  tfae_have 1 ↔ 3 :=
    (isPhiDeltaSPrimary_iff_colon_subset_colon_s hs htop hdisj).out 1 3
  tfae_finish

end RadicalAndColon

/-! ### Colon Ideals, Annihilator Bounds, and Products (Theorems 2.22–2.26) -/

section ColonAndProducts

variable {R : Type*} [CommRing R]

/-- Theorem 2.22 (with explicit disjointness `(P : a) ∩ S = ∅`): Let `P` be a `φ`-`δ`-`S`-primary
ideal of `R` associated to `s ∈ S` and `a ∉ P` with `Disjoint (P : a) S`. If
`(φ(P) : a) ≤ φ(P : a)`, then `(P : a)` is a `φ`-`δ`-`S`-primary ideal of `R` associated to
`s ∈ S`. -/
theorem IsPhiDeltaSPrimary.colon_singleton {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {P : Ideal R} (hP : IsPhiDeltaSPrimary φ δ S s P)
    {a : R} (ha : a ∉ P) (hdisj : Disjoint ((P.colon {a} : Ideal R) : Set R) (S : Set R))
    (hφ : (φ P).colon {a} ≤ φ (P.colon {a})) :
    IsPhiDeltaSPrimary φ δ S s (P.colon {a}) := by
  refine ⟨hP.1, ?_, hdisj, ?_⟩
  · intro htop
    have : (1 : R) ∈ P.colon {a} := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at this
    exact ha this
  · intro x y hxy hnot
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hxy ⊢
    have hnot_φ : (x * y) * a ∉ φ P := fun hmem ↦
      hnot (hφ (Submodule.mem_colon_singleton.mpr hmem))
    have hprod : (x * a) * y ∈ P := by
      have : (x * a) * y = (x * y) * a := by ring
      rwa [this]
    have hnot_prod : (x * a) * y ∉ φ P := by
      have : (x * a) * y = (x * y) * a := by ring
      rwa [this]
    rcases hP.2.2.2 hprod hnot_prod with hx | hy
    · left
      have : (s * x) * a = s * (x * a) := by ring
      rw [this]
      exact hx
    · right
      exact δ.monotone Ideal.le_colon hy

/-- Corollary 2.23 (with explicit disjointness `(P : J) ∩ S = ∅`): Let `P` be a `φ`-`δ`-`S`-primary
ideal of `R` associated to `s ∈ S` and `J` an ideal of `R` with `¬ J ≤ P` and
`Disjoint (P : J) S`. If `(φ(P) : J) ≤ φ(P : J)` and `(δ(P) : J) ≤ δ(P : J)`, then `(P : J)` is a
`φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S`. -/
theorem IsPhiDeltaSPrimary.colon_ideal {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {P J : Ideal R} (hP : IsPhiDeltaSPrimary φ δ S s P)
    (hJ : ¬ J ≤ P) (hdisj : Disjoint ((P.colon (J : Set R) : Ideal R) : Set R) (S : Set R))
    (hφ : (φ P).colon (J : Set R) ≤ φ (P.colon (J : Set R)))
    (hδ : (δ P).colon (J : Set R) ≤ δ (P.colon (J : Set R))) :
    IsPhiDeltaSPrimary φ δ S s (P.colon (J : Set R)) := by
  refine ⟨hP.1, ?_, hdisj, ?_⟩
  · intro htop
    rw [Submodule.colon_eq_top_iff_le] at htop
    exact hJ htop
  · intro a b hab hnot
    have h3 := ((isPhiDeltaSPrimary_iff_colon_subset_colon_s hP.1 hP.2.1 hP.2.2.1).out 1 3).mp hP
    have hAB_le : Ideal.span {a} * (Ideal.span {b} * J) ≤ P := by
      rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, Ideal.mul_le]
      intro x hx j hj
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [Submodule.mem_colon] at hab
      have : a * b * r * j = r * ((a * b) • j) := by
        rw [smul_eq_mul]
        ring
      rw [this]
      exact P.mul_mem_left r (hab j hj)
    have hAB_not : ¬ Ideal.span {a} * (Ideal.span {b} * J) ≤ φ P := by
      intro hle
      apply hnot
      apply hφ
      rw [Submodule.mem_colon]
      intro j hj
      apply hle
      rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hj
    rcases h3 _ _ hAB_le hAB_not with ha | hb
    · left
      apply Ideal.le_colon
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem] at ha
      exact ha
    · right
      apply hδ
      rw [Submodule.mem_colon]
      intro j hj
      have : (s * b) • j ∈ Ideal.span {s} * (Ideal.span {b} * J) := by
        rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, smul_eq_mul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hj
      exact hb this

/-- Proposition 2.24: Let `I` be a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S` such
that `(I : s) = (δ(I) : s)`. If `I` is not `δ`-`S`-primary associated to `s`, then
`Ideal.span {s} * I * √(φ(I)) ≤ φ(I)`. -/
theorem IsPhiDeltaSPrimary.span_mul_mul_radical_le {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I : Ideal R} (hI : IsPhiDeltaSPrimary φ δ S s I)
    (heq : I.colon {s} = (δ I).colon {s}) (hnot : ¬ IsDeltaSPrimary δ S s I) :
    Ideal.span {s} * I * (φ I).radical ≤ φ I := by
  have hI2 : I ^ 2 ≤ φ I := hI.pow_two_le_of_not_isDeltaSPrimary hnot
  have h2 := ((isPhiDeltaSPrimary_iff_colon_subset_colon_s hI.1 hI.2.1 hI.2.2.1).out 1 2).mp hI
  rw [mul_assoc, span_singleton_mul_le_iff]
  suffices hle : I * (φ I).radical ≤ (φ I).colon {s} by
    intro z hz
    have := hle hz
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
  rw [Ideal.mul_le]
  intro x hxI a ha_rad
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  by_cases ha_Is : a ∈ I.colon {s}
  · rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha_Is
    have hprod : (a * s) * x ∈ I ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul ha_Is hxI
    have : s * (x * a) = (a * s) * x := by ring
    rw [this]
    exact hI2 hprod
  · have ha_not_δs : a ∉ (δ I).colon {s} := heq ▸ ha_Is
    rcases h2 a ha_not_δs with hsub | hcolon_eq
    · obtain ⟨n, hn⟩ := ha_rad
      have hn_ge2 : 2 ≤ n := by
        by_contra hlt
        interval_cases n
        · simp only [pow_zero] at hn
          exact hI.2.1 (Ideal.eq_top_of_isUnit_mem I (φ.apply_le I hn) isUnit_one)
        · simp only [pow_one] at hn
          exact ha_Is (Ideal.le_colon (φ.apply_le I hn))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn_ge2
      have hbad : ∀ k : ℕ, ¬ (s * a ^ (k + 1) ∈ I ∧ s * a ^ (k + 1) ∉ φ I) := by
        intro k
        induction k with
        | zero =>
          rintro ⟨hsa, _⟩
          apply ha_Is
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
          simpa using hsa
        | succ r ih =>
          rintro ⟨hmem, hnot_φ⟩
          have hprod : (s * a) * a ^ (r + 1) ∈ I := by
            have : s * a ^ (r + 1 + 1) = (s * a) * a ^ (r + 1) := by
              rw [pow_succ]
              ring
            rwa [← this]
          have hnot_prod : (s * a) * a ^ (r + 1) ∉ φ I := by
            have : s * a ^ (r + 1 + 1) = (s * a) * a ^ (r + 1) := by
              rw [pow_succ]
              ring
            rwa [← this]
          rcases hI.2.2.2 hprod hnot_prod with h1 | h2'
          · have hs2 : s ^ 2 ∈ I.colon {a} := by
              rw [Submodule.mem_colon_singleton, smul_eq_mul]
              convert h1 using 1
              rw [sq]
              ring
            have hs3 : s ^ 3 ∈ I := by
              have := hsub hs2
              rw [Submodule.mem_colon_singleton, smul_eq_mul] at this
              convert this using 1
              ring
            exact Set.disjoint_left.mp hI.2.2.1 hs3 (S.pow_mem hI.1 3)
          · have hr1_δ : a ^ (r + 1) ∈ (δ I).colon {s} := by
              rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
              exact h2'
            have hr1_I : s * a ^ (r + 1) ∈ I := by
              have := heq ▸ hr1_δ
              rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
              exact this
            have hr1_not_φ : s * a ^ (r + 1) ∉ φ I := by
              intro hφ_r1
              apply hnot_φ
              have : s * a ^ (r + 2) = (s * a ^ (r + 1)) * a := by
                rw [pow_succ]
                ring
              rw [this]
              exact (φ I).mul_mem_right a hφ_r1
            exact ih ⟨hr1_I, hr1_not_φ⟩
      have hm1_colon : a ^ (m + 1) ∈ I.colon {a} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        have : a ^ (m + 1) * a = a ^ (2 + m) := by
          rw [add_comm 2 m, pow_succ]
          ring
        rw [this]
        exact φ.apply_le I hn
      have hsm1_I : s * a ^ (m + 1) ∈ I := by
        have := hsub hm1_colon
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
        exact this
      have hsm1_φ : s * a ^ (m + 1) ∈ φ I := by
        by_contra hnot_m1
        exact hbad m ⟨hsm1_I, hnot_m1⟩
      classical
      have hex : ∃ j : ℕ, s * a ^ (j + 1) ∈ φ I := ⟨m, hsm1_φ⟩
      let j := Nat.find hex
      have hj_spec : s * a ^ (j + 1) ∈ φ I := Nat.find_spec hex
      have hj_ne0 : j ≠ 0 := by
        intro hj0
        rw [hj0, zero_add, pow_one] at hj_spec
        apply ha_Is
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact φ.apply_le I hj_spec
      obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne0
      rw [hr_eq] at hj_spec
      by_contra hsxa
      have hsum_I : (s * a) * (a ^ (r + 1) + x) ∈ I := by
        have : (s * a) * (a ^ (r + 1) + x) = s * a ^ (r + 2) + s * (x * a) := by
          rw [pow_succ]
          ring
        rw [this]
        exact I.add_mem (φ.apply_le I hj_spec) (I.mul_mem_left s (I.mul_mem_right a hxI))
      have hsum_not_φ : (s * a) * (a ^ (r + 1) + x) ∉ φ I := by
        intro hmem
        apply hsxa
        have : s * (x * a) = (s * a) * (a ^ (r + 1) + x) - s * a ^ (r + 2) := by
          rw [pow_succ]
          ring
        rw [this]
        exact (φ I).sub_mem hmem hj_spec
      rcases hI.2.2.2 hsum_I hsum_not_φ with h1 | h2'
      · have hs2 : s ^ 2 ∈ I.colon {a} := by
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          convert h1 using 1
          rw [sq]
          ring
        have hs3 : s ^ 3 ∈ I := by
          have := hsub hs2
          rw [Submodule.mem_colon_singleton, smul_eq_mul] at this
          convert this using 1
          ring
        exact Set.disjoint_left.mp hI.2.2.1 hs3 (S.pow_mem hI.1 3)
      · have hax_δ : a ^ (r + 1) + x ∈ (δ I).colon {s} := by
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
          exact h2'
        have hax_I : s * (a ^ (r + 1) + x) ∈ I := by
          have := heq ▸ hax_δ
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
          exact this
        have hr1_I : s * a ^ (r + 1) ∈ I := by
          have : s * a ^ (r + 1) = s * (a ^ (r + 1) + x) - s * x := by ring
          rw [this]
          exact I.sub_mem hax_I (I.mul_mem_left s hxI)
        have hr1_not_φ : s * a ^ (r + 1) ∉ φ I :=
          Nat.find_min hex (by change r < j; omega)
        exact hbad r ⟨hr1_I, hr1_not_φ⟩
    · have hx_colon : x ∈ I.colon {a} := Ideal.le_colon hxI
      rw [hcolon_eq, Submodule.mem_colon_singleton, smul_eq_mul] at hx_colon
      exact (φ I).mul_mem_left s hx_colon

/-- Corollary 2.25: Let `I, J` be `φ`-`δ`-`S`-primary ideals of `R` associated to `s ∈ S` such
that `(I : s) = (δ(I) : s)`. If neither `I` nor `J` is `δ`-`S`-primary associated to `s` and
`φ(J) ≤ φ(I)`, then `Ideal.span {s} * I * J ≤ φ(I)`. -/
theorem IsPhiDeltaSPrimary.span_mul_mul_le {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I J : Ideal R}
    (hI : IsPhiDeltaSPrimary φ δ S s I) (hJ : IsPhiDeltaSPrimary φ δ S s J)
    (heq : I.colon {s} = (δ I).colon {s})
    (hnotI : ¬ IsDeltaSPrimary δ S s I) (hnotJ : ¬ IsDeltaSPrimary δ S s J)
    (hφ : φ J ≤ φ I) :
    Ideal.span {s} * I * J ≤ φ I := by
  have hJ_le : J ≤ (φ I).radical := by
    intro y hyJ
    refine ⟨2, ?_⟩
    have hy2 : y ^ 2 ∈ J ^ 2 := by
      rw [sq, sq]
      exact Ideal.mul_mem_mul hyJ hyJ
    exact hφ (hJ.pow_two_le_of_not_isDeltaSPrimary hnotJ hy2)
  calc Ideal.span {s} * I * J ≤ Ideal.span {s} * I * (φ I).radical :=
        Ideal.mul_mono_right hJ_le
    _ ≤ φ I := hI.span_mul_mul_radical_le heq hnotI

/-- Proposition 2.26(1) (with `δ(I) ⊓ δ(P) ≤ δ(I ⊓ P)`): Let `I` be a `φ`-`δ`-`S`-primary ideal
of `R` associated to `s ∈ S` such that `φ(J) = φ(I)` for all `J ≤ I`. If `P` is an ideal of `R`
with `t ∈ P ∩ S` and `δ(I) ⊓ δ(P) ≤ δ(I ⊓ P)`, then `I ⊓ P` is `φ`-`δ`-`S`-primary associated
to `t * s`. -/
theorem IsPhiDeltaSPrimary.inf_of_not_disjoint {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I P : Ideal R} (hI : IsPhiDeltaSPrimary φ δ S s I)
    (hφ_const : ∀ J ≤ I, φ J = φ I) {t : R} (htP : t ∈ P) (htS : t ∈ S)
    (hδ_inf : δ I ⊓ δ P ≤ δ (I ⊓ P)) :
    IsPhiDeltaSPrimary φ δ S (t * s) (I ⊓ P) := by
  refine ⟨S.mul_mem htS hI.1, ?_, hI.2.2.1.mono_left inf_le_left, ?_⟩
  · intro htop
    exact hI.2.1 (top_le_iff.mp (htop ▸ inf_le_left))
  · intro a b hab hnot
    rw [hφ_const (I ⊓ P) inf_le_left] at hnot
    rcases hI.2.2.2 hab.1 hnot with ha | hb
    · left
      refine ⟨?_, ?_⟩
      · have : t * s * a = t * (s * a) := by ring
        rw [this]
        exact I.mul_mem_left t ha
      · have : t * s * a = (s * a) * t := by ring
        rw [this]
        exact P.mul_mem_left (s * a) htP
    · right
      apply hδ_inf
      refine ⟨?_, ?_⟩
      · have : t * s * b = t * (s * b) := by ring
        rw [this]
        exact (δ I).mul_mem_left t hb
      · apply δ.le_apply P
        have : t * s * b = (s * b) * t := by ring
        rw [this]
        exact P.mul_mem_left (s * b) htP

/-- Proposition 2.26(2) (with `δ(I) * P ≤ δ(I * P)`): Let `I` be a `φ`-`δ`-`S`-primary ideal
of `R` associated to `s ∈ S` such that `φ(J) = φ(I)` for all `J ≤ I`. If `P` is an ideal of `R`
with `t ∈ P ∩ S` and `δ(I) * P ≤ δ(I * P)`, then `I * P` is `φ`-`δ`-`S`-primary associated
to `t * s`. -/
theorem IsPhiDeltaSPrimary.mul_of_not_disjoint {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I P : Ideal R} (hI : IsPhiDeltaSPrimary φ δ S s I)
    (hφ_const : ∀ J ≤ I, φ J = φ I) {t : R} (htP : t ∈ P) (htS : t ∈ S)
    (hδ_mul : δ I * P ≤ δ (I * P)) :
    IsPhiDeltaSPrimary φ δ S (t * s) (I * P) := by
  refine ⟨S.mul_mem htS hI.1, ?_, hI.2.2.1.mono_left Ideal.mul_le_left, ?_⟩
  · intro htop
    exact hI.2.1 (top_le_iff.mp (htop ▸ Ideal.mul_le_left))
  · intro a b hab hnot
    rw [hφ_const (I * P) Ideal.mul_le_left] at hnot
    rcases hI.2.2.2 (Ideal.mul_le_left hab) hnot with ha | hb
    · left
      have : t * s * a = (s * a) * t := by ring
      rw [this]
      exact Ideal.mul_mem_mul ha htP
    · right
      apply hδ_mul
      have : t * s * b = (s * b) * t := by ring
      rw [this]
      exact Ideal.mul_mem_mul hb htP

end ColonAndProducts

end

end Papers.arxiv_2207_02065
