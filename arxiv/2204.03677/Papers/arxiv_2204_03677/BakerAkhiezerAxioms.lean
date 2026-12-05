module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2204_03677.Defs
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Baker–Akhiezer Axiomatics, Uniqueness, and Holomorphic Dependence

This module develops, under standard Lean axioms, the one-dimensional and multi-dimensional
differential-difference characterizations of the quasi-invariance axioms for modified
Baker–Akhiezer functions, proves highest-order term divisibility and uniqueness on the regular
Calogero–Moser–Sutherland locus, and establishes holomorphic dependence in the spectral parameter
`x` as well as dense-subset extension across the regular locus.

## Main declarations

* `symmDiff1D`, `even_at_iff_shift_even_of_symmDiff1D_eq_mul`, `IsAltQuasiInvariant1D`,
  `isAltQuasiInvariant1D_iff_forall_even`: one-dimensional symmetric difference operator
  $\delta_r$ and equivalence between iterated $(\delta \circ k^{-1})$ and
  $(\delta_2 \circ k^{-1})$ vanishing conditions at $k = 0$ and the even-shift axioms
  $F(s) = F(-s)$.
* `IsAltQuasiInvariant`, `isQuasiInvariant_singleton_iff_isAltQuasiInvariant`,
  `isQuasiInvariant_iff_forall_isAltQuasiInvariant`: multi-dimensional differential-difference
  axiomatics via `symmDiffVec` and `hypDiv` and equivalence with `IsQuasiInvariant`.
* `dotLinearForm_pow_dvd_homogeneousComponent`, `topHomogeneous_dvd_homogeneousComponent`,
  `eq_zero_of_isQuasiInvariant_of_totalDegree_lt`, `IsBakerAkhiezerAt.poly_eq`,
  `IsBakerAkhiezerAt.eq`, `IsBakerAkhiezer.eq_on_regularLocus`: highest-order term divisibility
  and uniqueness of modified Baker–Akhiezer functions on `cfg.regularLocus`.
* `bakerAkhiezerPoly`, `bakerAkhiezerPoly_spec`, `analyticOnNhd_coeff_bakerAkhiezerPoly`,
  `analyticOnNhd_bakerAkhiezer_right`, `exists_isBakerAkhiezer_of_dense`,
  `regularLocus_subset_closure_inter_ne_zero`: canonical Baker–Akhiezer polynomial extraction,
  analyticity in `x` on `cfg.regularLocus`, and extension from a dense subset of
  `cfg.regularLocus`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

*  (lines 207–220): `IsAltQuasiInvariant`,
  `isQuasiInvariant_singleton_iff_isAltQuasiInvariant`,
  `isQuasiInvariant_iff_forall_isAltQuasiInvariant`.
*  (lines 228–233):
  `even_at_iff_shift_even_of_symmDiff1D_eq_mul`.
*  (lines 236–290): `IsAltQuasiInvariant1D`,
  `isAltQuasiInvariant1D_iff_forall_even`.
*  (lines 299–341):
  `dotLinearForm_pow_dvd_homogeneousComponent`, `not_dotLinearForm_dvd_at_zero`.
*  (lines 344–350):
  `topHomogeneous_dvd_homogeneousComponent`, `not_topHomogeneous_dvd_at_zero`.
*  (lines 353–356):
  `IsBakerAkhiezerAt.poly_eq`, `IsBakerAkhiezerAt.eq`, `IsBakerAkhiezer.eq_on_regularLocus`.

## Formalization notes

*  (lines 299–301) and
   (lines 344–346) state $(z, x \in \mathbb{C}^n)$, whereas
  divisibility of $P_0(z, x)$ requires $x$ to lie off the root hyperplanes
  $\sinh\langle \gamma, x \rangle = 0$ (`x ∈ cfg.regularLocus`), as shown at $x = 0$ by
  `not_dotLinearForm_dvd_at_zero` and `not_topHomogeneous_dvd_at_zero`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. One-Dimensional Symmetric Difference and Differential-Difference Axiomatics -/

section OneDimAxiomatics

/-- The one-dimensional symmetric difference operator $\delta_r F(k) = F(k + r) - F(k - r)$. -/
def symmDiff1D (r : ℂ) (F : ℂ → ℂ) : ℂ → ℂ := fun k ↦ F (k + r) - F (k - r)

/-- Definitional expansion of `symmDiff1D`. -/
theorem symmDiff1D_def (r : ℂ) (F : ℂ → ℂ) :
    symmDiff1D r F = fun k ↦ F (k + r) - F (k - r) := rfl

/-- Pointwise evaluation of `symmDiff1D`. -/
@[simp, grind =]
theorem symmDiff1D_apply (r : ℂ) (F : ℂ → ℂ) (k : ℂ) :
    symmDiff1D r F k = F (k + r) - F (k - r) := rfl

private lemma analyticOnNhd_symmDiff1D (r : ℂ) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ) :
    AnalyticOnNhd ℂ (symmDiff1D r F) univ := fun k _ ↦
  ((hF (k + r) (mem_univ _)).comp_of_eq ((analyticAt_id (𝕜 := ℂ)).add analyticAt_const) rfl).sub
    ((hF (k - r) (mem_univ _)).comp_of_eq ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const) rfl)

private lemma analyticOnNhd_iterate_dslope_symmDiff1D (r : ℂ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (k : ℕ) :
    AnalyticOnNhd ℂ ((symmDiff1D r ∘ fun G ↦ dslope G 0)^[k] (symmDiff1D r F)) univ := by
  induction k with
  | zero => exact analyticOnNhd_symmDiff1D r hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact analyticOnNhd_symmDiff1D r (ih.dslope 0)

private lemma symmDiff1D_dslope_iterate_succ (r : ℂ) (F : ℂ → ℂ) (k : ℕ) :
    ((symmDiff1D r ∘ fun G ↦ dslope G 0)^[k + 1] (symmDiff1D r F)) =
      ((symmDiff1D r ∘ fun G ↦ dslope G 0)^[k] (symmDiff1D r (dslope (symmDiff1D r F) 0))) := by
  rw [Function.iterate_succ_apply]; rfl

private lemma symmDiff1D_eq_mul_dslope {r : ℂ} {F : ℂ → ℂ} (h0 : F r = F (-r)) (k : ℂ) :
    symmDiff1D r F k = k * dslope (symmDiff1D r F) 0 k := by
  simpa using (sub_smul_dslope_of_zero (f := symmDiff1D r F) (a := 0)
    (by simp [symmDiff1D_apply, h0]) k).symm

private lemma forall_Icc_succ_iff {m : ℕ} {r : ℂ} {H : ℂ → ℂ} :
    (∀ t ∈ Finset.Icc 1 (m + 1),
      ((symmDiff1D r ∘ fun G ↦ dslope G 0)^[t - 1] (symmDiff1D r H)) 0 = 0) ↔
      H r = H (-r) ∧ ∀ t ∈ Finset.Icc 1 m,
        ((symmDiff1D r ∘ fun G ↦ dslope G 0)^[t - 1]
          (symmDiff1D r (dslope (symmDiff1D r H) 0))) 0 = 0 := by
  constructor
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩)
    refine ⟨sub_eq_zero.mp (by simpa [symmDiff1D_apply] using h1), fun t ht ↦ ?_⟩
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    have hval := h (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel, show t = (t - 1) + 1 by omega, symmDiff1D_dslope_iterate_succ] at hval
    simpa [show t - 1 + 1 = t by omega] using hval
  · rintro ⟨hr, ht⟩ t htmem; rw [Finset.mem_Icc] at htmem
    rcases eq_or_lt_of_le htmem.1 with rfl | hgt
    · simpa [symmDiff1D_apply, sub_eq_zero] using hr
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hval := ht t' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Nat.add_sub_cancel, show t' = (t' - 1) + 1 by omega, symmDiff1D_dslope_iterate_succ]
      simpa [show t' - 1 + 1 = t' by omega] using hval

/-- If $\delta_r F(k) = k \widehat{F}(k)$ everywhere and $F(s - r) = F(r - s)$, then
$\widehat{F}(s) = \widehat{F}(-s)$ if and only if $F(s + r) = F(-s - r)$. -/
theorem even_at_iff_shift_even_of_symmDiff1D_eq_mul {F Fhat : ℂ → ℂ} {r s : ℂ}
    (hdiff : ∀ k : ℂ, symmDiff1D r F k = k * Fhat k) (heven : F (s - r) = F (r - s)) :
    Fhat s = Fhat (-s) ↔ F (s + r) = F (-s - r) := by
  by_cases hs : s = 0
  · subst hs; simpa using sub_eq_zero.mp (by simpa [symmDiff1D_apply] using hdiff 0)
  · have h1 : F (s + r) - F (s - r) = s * Fhat s := by simpa [symmDiff1D_apply] using hdiff s
    have h2 : F (-s + r) - F (-s - r) = (-s) * Fhat (-s) := by
      simpa [symmDiff1D_apply] using hdiff (-s)
    rw [show -s + r = r - s by ring, ← heven] at h2
    have hsum : F (s + r) - F (-s - r) = s * (Fhat s - Fhat (-s)) := by linear_combination h1 + h2
    exact ⟨fun hFhat ↦ sub_eq_zero.mp (by rw [hsum, hFhat, sub_self, mul_zero]),
      fun hF ↦ sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← hsum, hF, sub_self])).resolve_left hs)⟩

/-- One-dimensional iterated differential-difference vanishing condition for `n ≥ 1` unit shifts
followed by `m` doubled shifts. -/
def IsAltQuasiInvariant1D (n m : ℕ) (F : ℂ → ℂ) : Prop :=
  (∀ s ∈ Finset.Icc 1 n,
    ((symmDiff1D 1 ∘ fun G ↦ dslope G 0)^[s - 1] (symmDiff1D 1 F)) 0 = 0) ∧
  (∀ t ∈ Finset.Icc 1 m,
    ((symmDiff1D 2 ∘ fun G ↦ dslope G 0)^[t]
      ((symmDiff1D 1 ∘ fun G ↦ dslope G 0)^[n - 1] (symmDiff1D 1 F))) 0 = 0)

/-- Characterization of `IsAltQuasiInvariant1D`. -/
theorem isAltQuasiInvariant1D_iff (n m : ℕ) (F : ℂ → ℂ) :
    IsAltQuasiInvariant1D n m F ↔
      (∀ s ∈ Finset.Icc 1 n,
        ((symmDiff1D 1 ∘ fun G ↦ dslope G 0)^[s - 1] (symmDiff1D 1 F)) 0 = 0) ∧
      (∀ t ∈ Finset.Icc 1 m,
        ((symmDiff1D 2 ∘ fun G ↦ dslope G 0)^[t]
          ((symmDiff1D 1 ∘ fun G ↦ dslope G 0)^[n - 1] (symmDiff1D 1 F))) 0 = 0) :=
  Iff.rfl

private lemma step2_iff_forall_even {m : ℕ} :
    ∀ {H : ℂ → ℂ}, AnalyticOnNhd ℂ H univ →
      ((∀ t ∈ Finset.Icc 1 m,
        ((symmDiff1D 2 ∘ fun G ↦ dslope G 0)^[t - 1] (symmDiff1D 2 H)) 0 = 0) ↔
        ∀ t ∈ Finset.Icc 1 m, H ((2 * t : ℕ) : ℂ) = H (-((2 * t : ℕ) : ℂ))) := by
  induction m with
  | zero => intro H _; simp
  | succ m ih =>
    intro H hH; rw [forall_Icc_succ_iff, ih ((analyticOnNhd_symmDiff1D 2 hH).dslope 0)]
    constructor
    · rintro ⟨h2, hH₁⟩ t ht
      have hind : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 →
          H ((2 * j : ℕ) : ℂ) = H (-((2 * j : ℕ) : ℂ)) := by
        intro j; induction j using Nat.strong_induction_on with
        | ind j ihj =>
          intro hj1 hjle; rcases eq_or_ne j 1 with rfl | _
          · simpa using h2
          · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
            have hev : H ((2 * k : ℂ) - 2) = H (2 - (2 * k : ℂ)) := by
              rcases eq_or_ne k 1 with rfl | _
              · simp
              · convert ihj (k - 1) (by omega) (by omega) (by omega) using 2 <;>
                  (push_cast; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring)
            have hstep := (even_at_iff_shift_even_of_symmDiff1D_eq_mul
              (symmDiff1D_eq_mul_dslope h2) hev).mp
              (by simpa [Nat.cast_mul] using hH₁ k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            convert hstep using 2 <;> push_cast <;> ring
      exact hind t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
    · intro hH_even
      have h2 : H 2 = H (-2) := by
        simpa using hH_even 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩)
      refine ⟨h2, fun t htmem ↦ ?_⟩; rw [Finset.mem_Icc] at htmem
      have hev : H ((2 * t : ℂ) - 2) = H (2 - (2 * t : ℂ)) := by
        rcases eq_or_ne t 1 with rfl | _
        · simp
        · convert hH_even (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) using 2 <;>
            (push_cast; rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; ring)
      have hshift : H ((2 * t : ℂ) + 2) = H (-(2 * t : ℂ) - 2) := by
        convert hH_even (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) using 2 <;>
          push_cast <;> ring
      simpa [Nat.cast_mul] using
        (even_at_iff_shift_even_of_symmDiff1D_eq_mul (symmDiff1D_eq_mul_dslope h2) hev).mpr hshift

private lemma isAltQuasiInvariant1D_one_iff {m : ℕ} {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ) :
    IsAltQuasiInvariant1D 1 m F ↔
      ∀ s ∈ (Finset.Icc 1 1 ∪ (Finset.Icc 1 m).image (fun t ↦ 1 + 2 * t) : Finset ℕ),
        F (s : ℂ) = F (-(s : ℂ)) := by
  set G₁ := dslope (symmDiff1D 1 F) 0
  have hstep_eq : ∀ t : ℕ, 1 ≤ t → ((symmDiff1D 2 ∘ fun G ↦ dslope G 0)^[t] (symmDiff1D 1 F)) =
      ((symmDiff1D 2 ∘ fun G ↦ dslope G 0)^[t - 1] (symmDiff1D 2 G₁)) := fun t ht ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [Nat.add_sub_cancel, Function.iterate_succ_apply]; rfl
  have hL : IsAltQuasiInvariant1D 1 m F ↔ F 1 = F (-1) ∧ ∀ t ∈ Finset.Icc 1 m,
      ((symmDiff1D 2 ∘ fun G ↦ dslope G 0)^[t - 1] (symmDiff1D 2 G₁)) 0 = 0 := by
    rw [isAltQuasiInvariant1D_iff]; constructor
    · rintro ⟨hs, ht⟩
      have h1 := hs 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      exact ⟨sub_eq_zero.mp (by simpa [symmDiff1D_apply] using h1),
        fun t htm ↦ by rw [← hstep_eq t (Finset.mem_Icc.mp htm).1]; exact ht t htm⟩
    · rintro ⟨h1, ht⟩; refine ⟨fun s hs ↦ ?_, fun t htm ↦ ?_⟩
      · have : s = 1 := by rw [Finset.mem_Icc] at hs; omega
        subst this; simpa [symmDiff1D_apply, sub_eq_zero] using h1
      · simpa [Nat.sub_self, hstep_eq t (Finset.mem_Icc.mp htm).1] using ht t htm
  rw [hL, step2_iff_forall_even ((analyticOnNhd_symmDiff1D 1 hF).dslope 0)]
  have hR : (∀ s ∈ (Finset.Icc 1 1 ∪ (Finset.Icc 1 m).image (fun t ↦ 1 + 2 * t) : Finset ℕ),
      F (s : ℂ) = F (-(s : ℂ))) ↔ F 1 = F (-1) ∧ ∀ t ∈ Finset.Icc 1 m,
        F ((1 + 2 * t : ℕ) : ℂ) = F (-((1 + 2 * t : ℕ) : ℂ)) := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun h ↦ ⟨by simpa using h 1 (Or.inl ⟨le_rfl, le_rfl⟩),
        fun t ht ↦ h _ (Or.inr ⟨t, ht, rfl⟩)⟩, ?_⟩
    rintro ⟨h1, ht⟩ s (hs | ⟨t, htm, rfl⟩)
    · have : s = 1 := by omega
      subst this; simpa using h1
    · exact ht t htm
  rw [hR]; constructor
  · rintro ⟨h1, hG₁⟩; refine ⟨h1, fun t htm ↦ ?_⟩
    have hind : ∀ j : ℕ, j ≤ m → F ((1 + 2 * j : ℕ) : ℂ) = F (-((1 + 2 * j : ℕ) : ℂ)) := by
      intro j; induction j with
      | zero => intro _; simpa using h1
      | succ j ihj =>
        intro hj
        have hev : F (((2 * (j + 1) : ℕ) : ℂ) - 1) = F (1 - ((2 * (j + 1) : ℕ) : ℂ)) := by
          convert ihj (by omega) using 2 <;> push_cast <;> ring
        have hstep := (even_at_iff_shift_even_of_symmDiff1D_eq_mul
          (symmDiff1D_eq_mul_dslope h1) hev).mp
          (hG₁ (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj⟩))
        convert hstep using 2 <;> push_cast <;> ring
    exact hind t (Finset.mem_Icc.mp htm).2
  · rintro ⟨h1, hF_even⟩; refine ⟨h1, fun t htm ↦ ?_⟩
    rw [Finset.mem_Icc] at htm; obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hev : F (((2 * (k + 1) : ℕ) : ℂ) - 1) = F (1 - ((2 * (k + 1) : ℕ) : ℂ)) := by
      rcases eq_or_ne k 0 with rfl | _
      · convert h1 using 2 <;> norm_num
      · convert hF_even k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) using 2 <;>
          push_cast <;> ring
    have hshift : F (((2 * (k + 1) : ℕ) : ℂ) + 1) = F (-((2 * (k + 1) : ℕ) : ℂ) - 1) := by
      convert hF_even (k + 1) (Finset.mem_Icc.mpr htm) using 2 <;> push_cast <;> ring
    exact (even_at_iff_shift_even_of_symmDiff1D_eq_mul (symmDiff1D_eq_mul_dslope h1) hev).mpr hshift

/-- An entire function `F : ℂ → ℂ` satisfies `IsAltQuasiInvariant1D n m F` (`1 ≤ n`) if and
only if `F s = F (-s)` for all `s ∈ {1, ..., n, n + 2, ..., n + 2m}`. -/
theorem isAltQuasiInvariant1D_iff_forall_even {n m : ℕ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hn : 1 ≤ n) :
    IsAltQuasiInvariant1D n m F ↔
      ∀ s ∈ Finset.Icc 1 n ∪ (Finset.Icc 1 m).image (fun t ↦ n + 2 * t),
        F (s : ℂ) = F (-(s : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn; induction k generalizing F with
  | zero => exact isAltQuasiInvariant1D_one_iff hF
  | succ k ih =>
    set G₁ := dslope (symmDiff1D 1 F) 0
    have hL : IsAltQuasiInvariant1D (k + 1 + 1) m F ↔
        F 1 = F (-1) ∧ IsAltQuasiInvariant1D (k + 1) m G₁ := by
      rw [isAltQuasiInvariant1D_iff, isAltQuasiInvariant1D_iff, forall_Icc_succ_iff]
      simp only [Nat.add_sub_cancel, symmDiff1D_dslope_iterate_succ]; tauto
    rw [hL, ih ((analyticOnNhd_symmDiff1D 1 hF).dslope 0)]
    set S₁ : Finset ℕ := Finset.Icc 1 (k + 1) ∪ (Finset.Icc 1 m).image (fun t ↦ k + 1 + 2 * t)
    set S₂ : Finset ℕ :=
      Finset.Icc 1 (k + 1 + 1) ∪ (Finset.Icc 1 m).image (fun t ↦ k + 1 + 1 + 2 * t)
    have hpred_mem : ∀ u ∈ S₁, u = 1 ∨ u - 1 ∈ S₂ := fun u hu ↦ by
      rcases eq_or_ne u 1 with rfl | _
      · exact Or.inl rfl
      · simp only [S₁, S₂, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hu ⊢
        rcases hu with ⟨_, _⟩ | ⟨t, ⟨_, _⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · rcases eq_or_ne t 1 with rfl | _
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩)
    have hsucc_mem : ∀ u ∈ S₁, u + 1 ∈ S₂ := fun u hu ↦ by
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hu ⊢
      rcases hu with ⟨_, _⟩ | ⟨t, ⟨_, _⟩, rfl⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨t, ⟨by omega, by omega⟩, by omega⟩
    have hmem_iff : ∀ v ∈ S₂, v = 1 ∨ ∃ u ∈ S₁, v = u + 1 := fun v hv ↦ by
      rcases eq_or_ne v 1 with rfl | _
      · exact Or.inl rfl
      · simp only [S₁, S₂, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hv ⊢
        rcases hv with ⟨_, _⟩ | ⟨t, ⟨_, _⟩, rfl⟩
        · exact Or.inr ⟨v - 1, Or.inl ⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨k + 1 + 2 * t, Or.inr ⟨t, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
    have h1_lt : ∀ u ∈ S₁, 1 ≤ u := fun u hu ↦ by
      simp only [S₁, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hu
      rcases hu with ⟨_, _⟩ | ⟨_, ⟨_, _⟩, rfl⟩ <;> omega
    constructor
    · rintro ⟨h1, hG₁⟩ v; induction v using Nat.strong_induction_on with
      | ind v ihv =>
        intro hv; rcases hmem_iff v hv with rfl | ⟨u, huS₁, rfl⟩
        · simpa using h1
        · have hev : F ((u : ℂ) - 1) = F (1 - (u : ℂ)) := by
            rcases hpred_mem u huS₁ with rfl | hupred
            · simp
            · convert ihv (u - 1) (by omega) hupred using 2
              · rw [Nat.cast_sub (h1_lt u huS₁), Nat.cast_one]
              · rw [Nat.cast_sub (h1_lt u huS₁), Nat.cast_one]; ring
          have hstep := (even_at_iff_shift_even_of_symmDiff1D_eq_mul
            (symmDiff1D_eq_mul_dslope h1) hev).mp (hG₁ u huS₁)
          convert hstep using 2 <;> push_cast <;> ring
    · intro hF_even
      have h1 : F 1 = F (-1) := by
        simpa using hF_even 1 (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      refine ⟨h1, fun u huS₁ ↦ ?_⟩
      have hev : F ((u : ℂ) - 1) = F (1 - (u : ℂ)) := by
        rcases hpred_mem u huS₁ with rfl | hupred
        · simp
        · convert hF_even (u - 1) hupred using 2
          · rw [Nat.cast_sub (h1_lt u huS₁), Nat.cast_one]
          · rw [Nat.cast_sub (h1_lt u huS₁), Nat.cast_one]; ring
      have hshift : F ((u : ℂ) + 1) = F (-(u : ℂ) - 1) := by
        convert hF_even (u + 1) (hsucc_mem u huS₁) using 2 <;> push_cast <;> ring
      exact (even_at_iff_shift_even_of_symmDiff1D_eq_mul
        (symmDiff1D_eq_mul_dslope h1) hev).mpr hshift

end OneDimAxiomatics

/-! ### 2. Multi-Dimensional Differential-Difference Axiomatics -/

section MultiDimAxiomatics

/-- Multi-dimensional iterated differential-difference vanishing condition along a non-isotropic
vector `α` for `m₁ ≥ 1` unit shifts followed by `m₂` doubled shifts. -/
def IsAltQuasiInvariant {n : ℕ} (α : Fin n → ℂ) (m₁ m₂ : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  (∀ s ∈ Finset.Icc 1 m₁, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
    ((symmDiffVec α ∘ hypDiv α 0)^[s - 1] (symmDiffVec α f)) z = 0) ∧
  (∀ t ∈ Finset.Icc 1 m₂, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
    ((symmDiffVec ((2 : ℂ) • α) ∘ hypDiv α 0)^[t]
      ((symmDiffVec α ∘ hypDiv α 0)^[m₁ - 1] (symmDiffVec α f))) z = 0)

/-- Characterization of `IsAltQuasiInvariant`. -/
theorem isAltQuasiInvariant_iff {n : ℕ} (α : Fin n → ℂ) (m₁ m₂ : ℕ) (f : (Fin n → ℂ) → ℂ) :
    IsAltQuasiInvariant α m₁ m₂ f ↔
      (∀ s ∈ Finset.Icc 1 m₁, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        ((symmDiffVec α ∘ hypDiv α 0)^[s - 1] (symmDiffVec α f)) z = 0) ∧
      (∀ t ∈ Finset.Icc 1 m₂, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        ((symmDiffVec ((2 : ℂ) • α) ∘ hypDiv α 0)^[t]
          ((symmDiffVec α ∘ hypDiv α 0)^[m₁ - 1] (symmDiffVec α f))) z = 0) :=
  Iff.rfl

private lemma analyticOnNhd_symmDiffVec {n : ℕ} (γ : Fin n → ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) : AnalyticOnNhd ℂ (symmDiffVec γ f) univ := fun z _ ↦ by
  have h1 : AnalyticAt ℂ (fun w : Fin n → ℂ ↦ f (w + γ)) z :=
    (hf (z + γ) (mem_univ _)).comp_of_eq ((analyticAt_id (𝕜 := ℂ)).add analyticAt_const) rfl
  have h2 : AnalyticAt ℂ (fun w : Fin n → ℂ ↦ f (w - γ)) z :=
    (hf (z - γ) (mem_univ _)).comp_of_eq ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const) rfl
  rw [symmDiffVec_def]; exact h1.sub h2

private lemma analyticOnNhd_slice {n : ℕ} (z₀ α : Fin n → ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) :
    AnalyticOnNhd ℂ (fun k : ℂ ↦ f (z₀ + k • α)) univ := fun k _ ↦
  (hf (z₀ + k • α) (mem_univ _)).comp_of_eq
    (analyticAt_const.add ((analyticAt_id (𝕜 := ℂ)).smul analyticAt_const)) rfl

private lemma hypDiv_slice_eq {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    {G : (Fin n → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G univ)
    (hvan : ∀ z : Fin n → ℂ, bilinPair α z = 0 → G z = 0)
    {z₀ : Fin n → ℂ} (hz₀ : bilinPair α z₀ = 0) (k : ℂ) :
    hypDiv α 0 G (z₀ + k • α) = (bilinPair α α)⁻¹ * dslope (fun u ↦ G (z₀ + u • α)) 0 k := by
  have hα0 := ne_zero_of_bilinPair_self_ne_zero hα
  have hmul : ∀ u : ℂ, u ≠ 0 → hypDiv α 0 G (z₀ + u • α) =
      (bilinPair α α)⁻¹ * dslope (fun w ↦ G (z₀ + w • α)) 0 u := fun u hu ↦ by
    have hmul1 : bilinPair α (z₀ + u • α) * hypDiv α 0 G (z₀ + u • α) = G (z₀ + u • α) := by
      simpa using mul_hypDiv_eq_of_vanish hα0 0 hG hvan (z₀ + u • α)
    have hG0 : G (z₀ + (0 : ℂ) • α) = 0 := by simpa using hvan z₀ hz₀
    have hmul2 : u * dslope (fun w ↦ G (z₀ + w • α)) 0 u = G (z₀ + u • α) := by
      simpa [sub_zero, smul_eq_mul, hG0] using
        sub_smul_dslope_of_zero (f := fun w ↦ G (z₀ + w • α)) hG0 u
    rw [bilinPair_add_right, bilinPair_smul_right, hz₀, zero_add] at hmul1
    have hc : bilinPair α α * hypDiv α 0 G (z₀ + u • α) =
        dslope (fun w ↦ G (z₀ + w • α)) 0 u :=
      mul_left_cancel₀ hu (by rw [← mul_assoc, hmul1, hmul2])
    rw [← hc, inv_mul_cancel_left₀ hα]
  have hL : Continuous fun u : ℂ ↦ hypDiv α 0 G (z₀ + u • α) := continuous_iff_continuousAt.mpr
    fun u ↦ ((analyticOnNhd_slice z₀ α (analyticOnNhd_hypDiv α 0 hG)) u (mem_univ u)).continuousAt
  have hR : Continuous fun u : ℂ ↦ (bilinPair α α)⁻¹ * dslope (fun w ↦ G (z₀ + w • α)) 0 u :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun u ↦
      (((analyticOnNhd_slice z₀ α hG).dslope 0) u (mem_univ u)).continuousAt)
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hL hR fun u hu ↦ hmul u hu) k

private lemma dslope_const_mul {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g 0) (c k : ℂ) :
    dslope (fun u ↦ c * g u) 0 k = c * dslope g 0 k := by
  by_cases hk : k = 0
  · subst hk; rw [dslope_same, dslope_same]
    exact (_root_.HasDerivAt.const_mul c hg.hasDerivAt).deriv
  · rw [dslope_of_ne _ hk, dslope_of_ne _ hk, slope_def_field, slope_def_field]; ring

private lemma symmDiffVec_slice {n : ℕ} (r : ℂ) (α z₀ : Fin n → ℂ)
    (G : (Fin n → ℂ) → ℂ) (k : ℂ) :
    symmDiffVec (r • α) G (z₀ + k • α) = symmDiff1D r (fun u ↦ G (z₀ + u • α)) k := by
  simp only [symmDiffVec_apply, symmDiff1D_apply]
  rw [show z₀ + k • α + r • α = z₀ + (k + r) • α by rw [add_assoc, ← add_smul],
    show z₀ + k • α - r • α = z₀ + (k - r) • α by
      rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, sub_eq_add_neg]]

private lemma iterate_symmDiffVec_hypDiv {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (r : ℂ) {H₀ : (Fin n → ℂ) → ℂ} (hH₀_anal : AnalyticOnNhd ℂ H₀ univ)
    {c₀ : ℂ} {h₀ : (Fin n → ℂ) → ℂ → ℂ}
    (hh₀_anal : ∀ z₀ : Fin n → ℂ, AnalyticOnNhd ℂ (h₀ z₀) univ)
    (hH₀_slice : ∀ z₀ : Fin n → ℂ, bilinPair α z₀ = 0 → ∀ k : ℂ,
      H₀ (z₀ + k • α) = c₀ * h₀ z₀ k) :
    ∀ t : ℕ, (∀ j < t, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        ((symmDiffVec (r • α) ∘ hypDiv α 0)^[j] H₀) z = 0) →
      AnalyticOnNhd ℂ ((symmDiffVec (r • α) ∘ hypDiv α 0)^[t] H₀) univ ∧
        ∀ z₀ : Fin n → ℂ, bilinPair α z₀ = 0 → ∀ k : ℂ,
          ((symmDiffVec (r • α) ∘ hypDiv α 0)^[t] H₀) (z₀ + k • α) =
            c₀ * (bilinPair α α)⁻¹ ^ t * ((symmDiff1D r ∘ fun G ↦ dslope G 0)^[t] (h₀ z₀)) k := by
  intro t; induction t with
  | zero => intro _; exact ⟨hH₀_anal, fun z₀ hz₀ k ↦ by simpa using hH₀_slice z₀ hz₀ k⟩
  | succ t ih =>
    intro hvan
    obtain ⟨hHt_anal, hHt_slice⟩ := ih fun j hj ↦ hvan j (Nat.lt_succ_of_lt hj)
    set Ht := (symmDiffVec (r • α) ∘ hypDiv α 0)^[t] H₀
    have hHt_van : ∀ z : Fin n → ℂ, bilinPair α z = 0 → Ht z = 0 := hvan t (Nat.lt_succ_self t)
    refine ⟨by rw [Function.iterate_succ_apply']; exact
      analyticOnNhd_symmDiffVec (r • α) (analyticOnNhd_hypDiv α 0 hHt_anal), fun z₀ hz₀ k ↦ ?_⟩
    rw [Function.iterate_succ_apply', Function.comp_apply, Function.iterate_succ_apply',
      Function.comp_apply]
    set ht := (symmDiff1D r ∘ fun G ↦ dslope G 0)^[t] (h₀ z₀)
    have hht_diff : DifferentiableAt ℂ ht 0 := by
      have hht_anal : AnalyticOnNhd ℂ ht univ := by
        clear hHt_slice hHt_van hHt_anal hvan ih; dsimp only [ht]
        induction t with
        | zero => exact hh₀_anal z₀
        | succ m ihm =>
          rw [Function.iterate_succ_apply']; exact analyticOnNhd_symmDiff1D r (ihm.dslope 0)
      exact (hht_anal 0 (mem_univ 0)).differentiableAt
    have hdiv_slice : ∀ u : ℂ,
        hypDiv α 0 Ht (z₀ + u • α) = c₀ * (bilinPair α α)⁻¹ ^ (t + 1) * dslope ht 0 u :=
      fun u ↦ by
        rw [hypDiv_slice_eq hα hHt_anal hHt_van hz₀ u, show (fun w ↦ Ht (z₀ + w • α)) =
            fun w ↦ (c₀ * (bilinPair α α)⁻¹ ^ t) * ht w from funext (hHt_slice z₀ hz₀),
          dslope_const_mul hht_diff _ u, pow_succ]; ring
    rw [symmDiffVec_slice r α z₀ (hypDiv α 0 Ht) k, symmDiff1D_apply, hdiv_slice (k + r),
      hdiv_slice (k - r), symmDiff1D_apply]; ring

/-- Equivalence between hyperplane quasi-invariance along a single non-isotropic vector `α` and
the iterated differential-difference condition `IsAltQuasiInvariant α m₁ m₂ f`. -/
theorem isQuasiInvariant_singleton_iff_isAltQuasiInvariant {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (m₂ : ℕ)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f univ) :
    IsQuasiInvariant {α}
      (fun _ ↦ Finset.Icc 1 m₁ ∪ (Finset.Icc 1 m₂).image (fun t ↦ m₁ + 2 * t)) f ↔
      IsAltQuasiInvariant α m₁ m₂ f := by
  have h1D : IsQuasiInvariant {α}
      (fun _ ↦ Finset.Icc 1 m₁ ∪ (Finset.Icc 1 m₂).image (fun t ↦ m₁ + 2 * t)) f ↔
      ∀ z₀ : Fin n → ℂ, bilinPair α z₀ = 0 →
        IsAltQuasiInvariant1D m₁ m₂ (fun u ↦ f (z₀ + u • α)) := by
    rw [isQuasiInvariant_iff]
    refine ⟨fun h z₀ hz₀ ↦ (isAltQuasiInvariant1D_iff_forall_even
        (analyticOnNhd_slice z₀ α hf) hm₁).mpr fun s hs ↦ by
        simpa [neg_smul, sub_eq_add_neg] using h α (Finset.mem_singleton_self α) s hs z₀ hz₀,
      fun h γ hγ s hs z₀ hz₀ ↦ by
        rw [Finset.mem_singleton] at hγ; subst hγ
        simpa [neg_smul, sub_eq_add_neg] using
          (isAltQuasiInvariant1D_iff_forall_even (analyticOnNhd_slice z₀ γ hf) hm₁).mp
            (h z₀ hz₀) s hs⟩
  rw [h1D]
  have hc_ne : (bilinPair α α)⁻¹ ≠ 0 := inv_ne_zero hα
  let g₀ : (Fin n → ℂ) → ℂ → ℂ := fun z₀ ↦ symmDiff1D 1 (fun u ↦ f (z₀ + u • α))
  let h₀ : (Fin n → ℂ) → ℂ → ℂ := fun z₀ ↦ (symmDiff1D 1 ∘ fun G ↦ dslope G 0)^[m₁ - 1] (g₀ z₀)
  have hstep1 := iterate_symmDiffVec_hypDiv hα 1 (analyticOnNhd_symmDiffVec α hf) (c₀ := 1)
    (fun z₀ ↦ analyticOnNhd_symmDiff1D 1 (analyticOnNhd_slice z₀ α hf))
    (fun z₀ _ k ↦ by simpa [g₀] using symmDiffVec_slice 1 α z₀ f k)
  simp only [one_smul, one_mul] at hstep1
  constructor
  · intro h
    have hpart1 : ∀ s ∈ Finset.Icc 1 m₁, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        ((symmDiffVec α ∘ hypDiv α 0)^[s - 1] (symmDiffVec α f)) z = 0 := fun s hs ↦ by
      have hstrong : ∀ r : ℕ, r < s → ∀ z : Fin n → ℂ, bilinPair α z = 0 →
          ((symmDiffVec α ∘ hypDiv α 0)^[r] (symmDiffVec α f)) z = 0 := by
        intro r; induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro hrs z hz
          have hslice := (hstep1 r (fun j hj ↦ ihr j hj (lt_trans hj hrs))).2 z hz 0
          have h1d := ((isAltQuasiInvariant1D_iff m₁ m₂ _).mp (h z hz)).1 (r + 1)
            (Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hs).2; omega⟩)
          simp only [Nat.add_sub_cancel, zero_smul, add_zero] at hslice h1d
          rw [hslice, h1d, mul_zero]
      exact hstrong (s - 1) (by have := (Finset.mem_Icc.mp hs).1; omega)
    refine ⟨hpart1, ?_⟩
    obtain ⟨hH₀_anal, hH₀_slice⟩ := hstep1 (m₁ - 1) fun j hj ↦
      hpart1 (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep2 := iterate_symmDiffVec_hypDiv hα 2 hH₀_anal (fun z₀ ↦
      analyticOnNhd_iterate_dslope_symmDiff1D 1 (analyticOnNhd_slice z₀ α hf) (m₁ - 1)) hH₀_slice
    intro t; induction t using Nat.strong_induction_on with
    | ind t iht =>
      intro ht z hz
      have hvan : ∀ j < t, ∀ w : Fin n → ℂ, bilinPair α w = 0 →
          ((symmDiffVec ((2 : ℂ) • α) ∘ hypDiv α 0)^[j]
            ((symmDiffVec α ∘ hypDiv α 0)^[m₁ - 1] (symmDiffVec α f))) w = 0 := fun j hj ↦ by
        rcases eq_or_ne j 0 with rfl | _
        · exact hpart1 m₁ (Finset.mem_Icc.mpr ⟨hm₁, le_rfl⟩)
        · exact iht j hj (Finset.mem_Icc.mpr ⟨by omega,
            by have := (Finset.mem_Icc.mp ht).2; omega⟩)
      have hslice := (hstep2 t hvan).2 z hz 0
      have h1d := ((isAltQuasiInvariant1D_iff m₁ m₂ _).mp (h z hz)).2 t ht
      simp only [zero_smul, add_zero] at hslice
      rw [hslice]; simpa [h₀, g₀] using congrArg
        ((bilinPair α α)⁻¹ ^ (m₁ - 1) * (bilinPair α α)⁻¹ ^ t * ·) h1d
  · rintro ⟨hpart1, hpart2⟩ z₀ hz₀; rw [isAltQuasiInvariant1D_iff]
    refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · have hvan : ∀ j < s - 1, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
          ((symmDiffVec α ∘ hypDiv α 0)^[j] (symmDiffVec α f)) z = 0 := fun j hj ↦ by
        have hsm := (Finset.mem_Icc.mp hs).2
        simpa [Nat.add_sub_cancel] using hpart1 (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hslice := (hstep1 (s - 1) hvan).2 z₀ hz₀ 0; have h0 := hpart1 s hs z₀ hz₀
      simp only [zero_smul, add_zero] at hslice; rw [hslice] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hc_ne)
    · obtain ⟨hH₀_anal, hH₀_slice⟩ := hstep1 (m₁ - 1) fun j hj ↦
        hpart1 (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hstep2 := iterate_symmDiffVec_hypDiv hα 2 hH₀_anal (fun z₀ ↦
        analyticOnNhd_iterate_dslope_symmDiff1D 1 (analyticOnNhd_slice z₀ α hf) (m₁ - 1))
        hH₀_slice
      have hvan : ∀ j < t, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
          ((symmDiffVec ((2 : ℂ) • α) ∘ hypDiv α 0)^[j]
            ((symmDiffVec α ∘ hypDiv α 0)^[m₁ - 1] (symmDiffVec α f))) z = 0 := fun j hj ↦ by
        rcases eq_or_ne j 0 with rfl | _
        · exact hpart1 m₁ (Finset.mem_Icc.mpr ⟨hm₁, le_rfl⟩)
        · exact hpart2 j (Finset.mem_Icc.mpr ⟨by omega,
            by have := (Finset.mem_Icc.mp ht).2; omega⟩)
      have hslice := (hstep2 t hvan).2 z₀ hz₀ 0; have h0 := hpart2 t ht z₀ hz₀
      simp only [zero_smul, add_zero] at hslice; rw [hslice] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (pow_ne_zero _ hc_ne) (pow_ne_zero _ hc_ne))

/-- Equivalence between `IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts f` and the
per-root `IsAltQuasiInvariant` conditions for an entire function `f`. -/
theorem isQuasiInvariant_iff_forall_isAltQuasiInvariant {n : ℕ} (cfg : RootConfig n)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f univ) :
    IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts f ↔
      ∀ α ∈ cfg.reducedPosRoots,
        IsAltQuasiInvariant α (cfg.mult α) (cfg.mult ((2 : ℂ) • α)) f := by
  have hsing : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts f ↔
      ∀ α ∈ cfg.reducedPosRoots, IsQuasiInvariant {α} (fun _ ↦ cfg.axiomShifts α) f := by
    simp only [isQuasiInvariant_iff, Finset.mem_singleton, forall_eq]
  rw [hsing]; refine forall₂_congr fun α hα ↦ ?_
  have hset : cfg.axiomShifts α = Finset.Icc 1 (cfg.mult α) ∪
      (Finset.Icc 1 (cfg.mult ((2 : ℂ) • α))).image (fun t ↦ cfg.mult α + 2 * t) := by
    ext s; rw [cfg.mem_axiomShifts]; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    tauto
  rw [hset]
  exact isQuasiInvariant_singleton_iff_isAltQuasiInvariant
    (cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα)))
    (cfg.one_le_mult_of_mem_reducedPosRoots hα) (cfg.mult ((2 : ℂ) • α)) hf

end MultiDimAxiomatics

/-! ### 3. Highest-Order Term Divisibility and Uniqueness -/

section HighestOrderAndUniqueness

private lemma analyticOnNhd_exp_bilinPair {n : ℕ} (v : Fin n → ℂ) (c : ℂ) :
    AnalyticOnNhd ℂ (fun x : Fin n → ℂ ↦ Complex.exp (c * bilinPair v x)) univ :=
  (analyticOnNhd_const.mul (analyticOnNhd_bilinPair_right v)).cexp

private lemma analyticOnNhd_eval_mul_exp {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x))
      univ :=
  (AnalyticOnNhd.eval_mvPolynomial P).mul
    (by simpa [bilinPair_comm] using analyticOnNhd_exp_bilinPair x 1)

private lemma homogeneousComponent_taylor_eq_of_totalDegree_le {σ R : Type*} [CommRing R]
    {Q : MvPolynomial σ R} {d : ℕ} (hQ : Q.totalDegree ≤ d) (a : σ → R) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.taylor a Q) =
      MvPolynomial.homogeneousComponent d Q := by
  classical
  have hlt_add : ∀ {A B : MvPolynomial σ R} {k : ℕ},
      (∀ ν ∈ A.support, ν.degree < k) → (∀ ν ∈ B.support, ν.degree < k) →
      ∀ ν ∈ (A + B).support, ν.degree < k := fun hA hB ν hν ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h | h <;>
      [exact hA ν h; exact hB ν h]
  have hmon_lt : ∀ d₀ : ℕ, ∀ m : σ →₀ ℕ, m.degree = d₀ →
      ∀ ν ∈ (MvPolynomial.taylor a (MvPolynomial.monomial m 1) - MvPolynomial.monomial m 1).support,
        ν.degree < d₀ := by
    intro d₀; induction d₀ with
    | zero =>
      intro m hm ν hν
      have hm0 : m = 0 := by
        ext i; by_contra hi
        have h1 := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
        rw [← Finsupp.degree_apply, hm] at h1
        simp only [Finsupp.coe_zero, Pi.zero_apply] at *; omega
      simp [hm0] at hν
    | succ d₀ ih =>
      intro m hm ν hν
      have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
      have him : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      let m' := m - Finsupp.single i 1
      have hm_eq : m = Finsupp.single i 1 + m' := by
        ext j; by_cases hj : j = i <;> simp [m', hj]; omega
      have hm'_deg : m'.degree = d₀ := by
        have := congrArg Finsupp.degree hm_eq; simp [map_add, hm] at this; omega
      have hprod : MvPolynomial.monomial m (1 : R) =
          MvPolynomial.X i * MvPolynomial.monomial m' 1 := by
        rw [hm_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hdiff : MvPolynomial.taylor a (MvPolynomial.monomial m 1) - MvPolynomial.monomial m 1 =
          MvPolynomial.X i * (MvPolynomial.taylor a (MvPolynomial.monomial m' 1) -
            MvPolynomial.monomial m' 1) +
          MvPolynomial.C (a i) * MvPolynomial.taylor a (MvPolynomial.monomial m' 1) := by
        rw [hprod, map_mul, MvPolynomial.taylor_X]; ring
      rw [hdiff] at hν; refine hlt_add (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_) ν hν
      · rw [MvPolynomial.X] at hμ
        obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
        have hα1 : α = Finsupp.single i 1 := by simpa using MvPolynomial.support_monomial_subset hα
        subst hα1; rw [map_add, Finsupp.degree_single]; have := ih m' hm'_deg β hβ; omega
      · rw [Finsupp.degree_apply]; refine (MvPolynomial.le_totalDegree hμ).trans_lt ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        refine (MvPolynomial.totalDegree_smul_le _ _).trans_lt
          ((MvPolynomial.totalDegree_taylor_le a _).trans_lt
            ((MvPolynomial.totalDegree_monomial_le m' (1 : R)).trans_lt ?_))
        simp only [Finsupp.sum, id_eq, ← Finsupp.degree_apply, hm'_deg]; exact Nat.lt_succ_self d₀
  have hdiff_sub : ∀ ν ∈ (MvPolynomial.taylor a Q - Q).support, ν.degree < d := by
    have hQsum : Q = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * MvPolynomial.monomial m 1 := by
      conv_lhs => rw [Q.as_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
    have hQeq : MvPolynomial.taylor a Q - Q = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
        (MvPolynomial.taylor a (MvPolynomial.monomial m 1) - MvPolynomial.monomial m 1) := by
      conv_lhs => rw [hQsum]
      simp only [map_sum, map_mul, MvPolynomial.taylor_C, ← Finset.sum_sub_distrib, ← mul_sub]
    intro ν hν; rw [hQeq] at hν
    obtain ⟨m, hm, hμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
    obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
    have hα0 : α = 0 := by
      rw [MvPolynomial.C_apply] at hα; simpa using MvPolynomial.support_monomial_subset hα
    subst hα0; rw [zero_add]
    have hm_le : m.degree ≤ d := by
      rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hm).trans hQ
    exact (hmon_lt m.degree m rfl β hβ).trans_le hm_le
  rw [← sub_eq_zero, ← map_sub]
  exact MvPolynomial.homogeneousComponent_eq_zero' d _ fun μ hμ ↦ (hdiff_sub μ hμ).ne

private noncomputable def polySymmDiff {n : ℕ} (γ x : Fin n → ℂ)
    (Q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.C (Complex.exp (bilinPair γ x)) * MvPolynomial.taylor γ Q -
    MvPolynomial.C (Complex.exp (-bilinPair γ x)) * MvPolynomial.taylor (-γ) Q

private lemma eval_polySymmDiff_mul_exp {n : ℕ} (γ x z : Fin n → ℂ)
    (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (polySymmDiff γ x Q) * Complex.exp (bilinPair z x) =
      symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q * Complex.exp (bilinPair w x)) z := by
  simp only [polySymmDiff, symmDiffVec_apply, map_sub, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_taylor, bilinPair_add_left, bilinPair_sub_left, Complex.exp_add,
    Complex.exp_sub, Complex.exp_neg]
  rw [show z - γ = z + (-γ) from sub_eq_add_neg z γ]; ring

private lemma homogeneousComponent_polySymmDiff {n : ℕ} (γ x : Fin n → ℂ)
    (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.homogeneousComponent Q.totalDegree (polySymmDiff γ x Q) =
      MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) *
        Q.homogeneousComponent Q.totalDegree := by
  rw [polySymmDiff, map_sub, MvPolynomial.homogeneousComponent_C_mul,
    MvPolynomial.homogeneousComponent_C_mul,
    homogeneousComponent_taylor_eq_of_totalDegree_le le_rfl γ,
    homogeneousComponent_taylor_eq_of_totalDegree_le le_rfl (-γ), ← sub_mul, ← map_sub]
  congr 2; exact (Complex.two_sinh (bilinPair γ x)).symm

private lemma polySymmDiff_step {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) {γ x : Fin n → ℂ}
    (hsinh : Complex.sinh (bilinPair γ x) ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    (hvan : ∀ z : Fin n → ℂ, bilinPair α z = 0 →
      symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q * Complex.exp (bilinPair w x)) z = 0) :
    ∃ Q' : MvPolynomial (Fin n) ℂ, Q' ≠ 0 ∧
      hypDiv α 0 (symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q * Complex.exp (bilinPair w x))) =
        (fun w ↦ MvPolynomial.eval w Q' * Complex.exp (bilinPair w x)) ∧
      MvPolynomial.dotLinearForm α * Q'.homogeneousComponent Q'.totalDegree =
        MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) *
          Q.homogeneousComponent Q.totalDegree := by
  set R := polySymmDiff γ x Q
  have hhot_R : R.homogeneousComponent Q.totalDegree ≠ 0 := by
    rw [homogeneousComponent_polySymmDiff]
    exact mul_ne_zero (mt MvPolynomial.C_eq_zero.mp (mul_ne_zero two_ne_zero hsinh))
      (MvPolynomial.homogeneousComponent_totalDegree_ne_zero Q hQ)
  have hR_ne : R ≠ 0 := fun h ↦ by simp [h] at hhot_R
  have hR_le : R.totalDegree ≤ Q.totalDegree := (MvPolynomial.totalDegree_sub _ _).trans (max_le
    (((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans
      (MvPolynomial.totalDegree_taylor_le γ Q))
    (((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans
      (MvPolynomial.totalDegree_taylor_le (-γ) Q)))
  have hR_deg : R.totalDegree = Q.totalDegree := le_antisymm hR_le (by
    by_contra hlt; push Not at hlt
    exact hhot_R (MvPolynomial.homogeneousComponent_eq_zero Q.totalDegree R hlt))
  obtain ⟨Q', hQ'eq⟩ := (dotLinearForm_dvd_iff_forall_eval_eq_zero hα).mpr fun z hz ↦ by
    have he := hvan z hz; rw [← eval_polySymmDiff_mul_exp] at he
    exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)
  have hQ'_ne : Q' ≠ 0 := by rintro rfl; rw [mul_zero] at hQ'eq; exact hR_ne hQ'eq
  have hdeg_sum : Q.totalDegree = 1 + Q'.totalDegree := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain
      (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp hα) hQ'_ne
    rwa [MvPolynomial.totalDegree_dotLinearForm hα, ← hQ'eq, hR_deg] at hmul
  have hhot_eq : MvPolynomial.dotLinearForm α * Q'.homogeneousComponent Q'.totalDegree =
      MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) *
        Q.homogeneousComponent Q.totalDegree := by
    have h1 := congrArg (MvPolynomial.homogeneousComponent Q.totalDegree) hQ'eq
    rw [mul_comm (MvPolynomial.dotLinearForm α) Q',
      (MvPolynomial.isHomogeneous_dotLinearForm α).homogeneousComponent_mul_right Q'
        Q.totalDegree] at h1
    split_ifs at h1 with hle
    · rw [show Q.totalDegree - 1 = Q'.totalDegree by omega, mul_comm] at h1
      rw [← h1, homogeneousComponent_polySymmDiff]
    · omega
  refine ⟨Q', hQ'_ne, hypDiv_eq_of_mul_eq hα 0 (analyticOnNhd_eval_mul_exp Q' x) fun z ↦ ?_,
    hhot_eq⟩
  rw [← eval_polySymmDiff_mul_exp, hQ'eq, sub_zero, map_mul, eval_dotLinearForm_eq_bilinPair]; ring

private lemma iterate_comp_symmDiffVec {n : ℕ} (γ α : Fin n → ℂ) (j : ℕ)
    (g : (Fin n → ℂ) → ℂ) :
    (symmDiffVec γ ∘ hypDiv α 0)^[j] (symmDiffVec γ g) =
      symmDiffVec γ ((hypDiv α 0 ∘ symmDiffVec γ)^[j] g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply, ih,
      Function.iterate_succ_apply' (hypDiv α 0 ∘ symmDiffVec γ) j g]; rfl

private lemma iterate_polySymmDiff {n : ℕ} {α γ x : Fin n → ℂ} (hα : α ≠ 0)
    (hsinh : Complex.sinh (bilinPair γ x) ≠ 0) {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (k : ℕ)
    (hvan : ∀ s ∈ Finset.Icc 1 k, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
      ((symmDiffVec γ ∘ hypDiv α 0)^[s - 1]
        (symmDiffVec γ (fun w ↦ MvPolynomial.eval w P * Complex.exp (bilinPair w x)))) z = 0) :
    ∃ Qk : MvPolynomial (Fin n) ℂ, Qk ≠ 0 ∧
      (hypDiv α 0 ∘ symmDiffVec γ)^[k]
          (fun w ↦ MvPolynomial.eval w P * Complex.exp (bilinPair w x)) =
        (fun w ↦ MvPolynomial.eval w Qk * Complex.exp (bilinPair w x)) ∧
      (MvPolynomial.dotLinearForm α) ^ k * Qk.homogeneousComponent Qk.totalDegree =
        MvPolynomial.C ((2 * Complex.sinh (bilinPair γ x)) ^ k) *
          P.homogeneousComponent P.totalDegree := by
  induction k with
  | zero => exact ⟨P, hP, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨Qk, hQk_ne, hQk_fn, hQk_hot⟩ := ih fun s hs ↦ hvan s
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
        by have := (Finset.mem_Icc.mp hs).2; omega⟩)
    have hvan_next : ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        symmDiffVec γ (fun w ↦ MvPolynomial.eval w Qk * Complex.exp (bilinPair w x)) z = 0 :=
      fun z hz ↦ by
        have h0 := hvan (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) z hz
        rwa [Nat.add_sub_cancel, iterate_comp_symmDiffVec, hQk_fn] at h0
    obtain ⟨Qk', hQk'_ne, hQk'_fn, hQk'_hot⟩ := polySymmDiff_step hα hsinh hQk_ne hvan_next
    refine ⟨Qk', hQk'_ne,
      by rw [Function.iterate_succ_apply', Function.comp_apply, hQk_fn, hQk'_fn], ?_⟩
    rw [pow_succ, mul_assoc, hQk'_hot, mul_left_comm _ (MvPolynomial.C _), hQk_hot, ← mul_assoc,
      ← map_mul, pow_succ']

/-- If $z \mapsto P(z) \exp\langle z, x \rangle$ satisfies the iterated differential-difference
conditions along $\alpha \neq 0$ with $m_1 \ge 1$, $\sinh\langle\alpha, x\rangle \neq 0$, and
$\sinh\langle 2\alpha, x\rangle \neq 0$ when $m_2 \ge 1$, then
$\langle \alpha, z \rangle^{m_1 + m_2}$ divides the top homogeneous component of $P$. -/
theorem dotLinearForm_pow_dvd_homogeneousComponent {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) {P : MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ}
    (hsinh1 : Complex.sinh (bilinPair α x) ≠ 0)
    (hsinh2 : 1 ≤ m₂ → Complex.sinh (bilinPair ((2 : ℂ) • α) x) ≠ 0)
    (hinv : IsAltQuasiInvariant α m₁ m₂
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x))) :
    (MvPolynomial.dotLinearForm α) ^ (m₁ + m₂) ∣ P.homogeneousComponent P.totalDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  rw [isAltQuasiInvariant_iff] at hinv; obtain ⟨hpart1, hpart2⟩ := hinv
  obtain ⟨Q₁, hQ₁_ne, hQ₁_fn, hQ₁_hot⟩ := iterate_polySymmDiff hα hsinh1 hP m₁ hpart1
  have hc1_ne : (2 * Complex.sinh (bilinPair α x)) ^ m₁ ≠ 0 :=
    pow_ne_zero m₁ (mul_ne_zero two_ne_zero hsinh1)
  rcases eq_or_ne m₂ 0 with rfl | hm₂
  · refine ⟨MvPolynomial.C (((2 * Complex.sinh (bilinPair α x)) ^ m₁)⁻¹) *
        Q₁.homogeneousComponent Q₁.totalDegree, ?_⟩
    rw [add_zero, mul_left_comm, hQ₁_hot, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1_ne,
      map_one, one_mul]
  · have hsinh2' := hsinh2 (Nat.pos_of_ne_zero hm₂)
    have hvan2 : ∀ t ∈ Finset.Icc 1 m₂, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        ((symmDiffVec ((2 : ℂ) • α) ∘ hypDiv α 0)^[t - 1] (symmDiffVec ((2 : ℂ) • α)
            (fun w ↦ MvPolynomial.eval w Q₁ * Complex.exp (bilinPair w x)))) z = 0 := by
      intro t ht z hz; have ht1 := (Finset.mem_Icc.mp ht).1
      have hQ₁_eq : hypDiv α 0 ((symmDiffVec α ∘ hypDiv α 0)^[m₁ - 1]
          (symmDiffVec α (fun w ↦ MvPolynomial.eval w P * Complex.exp (bilinPair w x)))) =
          fun w ↦ MvPolynomial.eval w Q₁ * Complex.exp (bilinPair w x) := by
        rw [← hQ₁_fn, iterate_comp_symmDiffVec]
        nth_rw 2 [show m₁ = (m₁ - 1) + 1 by omega]; rw [Function.iterate_succ_apply']; rfl
      have h0 := hpart2 t ht z hz
      rw [← hQ₁_eq]; nth_rw 1 [show t = (t - 1) + 1 by omega] at h0
      rw [Function.iterate_succ_apply, Function.comp_apply] at h0; exact h0
    obtain ⟨Q₂, _, _, hQ₂_hot⟩ := iterate_polySymmDiff hα hsinh2' hQ₁_ne m₂ hvan2
    have hc_ne : ((2 * Complex.sinh (bilinPair α x)) ^ m₁ *
        (2 * Complex.sinh (bilinPair ((2 : ℂ) • α) x)) ^ m₂) ≠ 0 :=
      mul_ne_zero hc1_ne (pow_ne_zero m₂ (mul_ne_zero two_ne_zero hsinh2'))
    refine ⟨MvPolynomial.C (((2 * Complex.sinh (bilinPair α x)) ^ m₁ *
        (2 * Complex.sinh (bilinPair ((2 : ℂ) • α) x)) ^ m₂)⁻¹) *
        Q₂.homogeneousComponent Q₂.totalDegree, ?_⟩
    have hcomb : (MvPolynomial.dotLinearForm α) ^ (m₁ + m₂) *
        Q₂.homogeneousComponent Q₂.totalDegree =
        MvPolynomial.C ((2 * Complex.sinh (bilinPair α x)) ^ m₁ *
          (2 * Complex.sinh (bilinPair ((2 : ℂ) • α) x)) ^ m₂) *
          P.homogeneousComponent P.totalDegree := by
      rw [pow_add, mul_assoc, hQ₂_hot, mul_left_comm _ (MvPolynomial.C _), hQ₁_hot, ← mul_assoc,
        ← map_mul, mul_comm ((2 * Complex.sinh _) ^ m₂)]
    rw [mul_left_comm, hcomb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]

/-- At any regular parameter `x ∈ cfg.regularLocus`, if `P(z) exp⟨z, x⟩` satisfies the
quasi-invariance axioms of `cfg`, then `cfg.topHomogeneous` divides the top homogeneous component
of `P`. -/
theorem topHomogeneous_dvd_homogeneousComponent {n : ℕ} (cfg : RootConfig n)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) {P : MvPolynomial (Fin n) ℂ}
    (hinv : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x))) :
    cfg.topHomogeneous ∣ P.homogeneousComponent P.totalDegree := by
  have halt := (isQuasiInvariant_iff_forall_isAltQuasiInvariant cfg
    (analyticOnNhd_eval_mul_exp P x)).mp hinv
  refine cfg.topHomogeneous_dvd_of_forall_reducedPosRoots_dvd fun α hα ↦ ?_
  have hαp := cfg.reducedPosRoots_subset_posRoots hα
  exact dotLinearForm_pow_dvd_homogeneousComponent (cfg.ne_zero_of_mem_posRoots hαp)
    (cfg.one_le_mult_of_mem_reducedPosRoots hα) (cfg.mem_regularLocus.mp hx α hαp)
    (fun hm₂ ↦ cfg.mem_regularLocus.mp hx ((2 : ℂ) • α)
      (cfg.two_smul_mem_posRoots_of_mult_ne_zero hαp (by omega)))
    (halt α hα)

/-- Vanishing criterion: at any regular parameter `x ∈ cfg.regularLocus`, a quasi-invariant
function `P(z) exp⟨z, x⟩` with `P.totalDegree < cfg.degSum` must vanish identically (`P = 0`). -/
theorem eq_zero_of_isQuasiInvariant_of_totalDegree_lt {n : ℕ} (cfg : RootConfig n)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) {P : MvPolynomial (Fin n) ℂ}
    (hdeg : P.totalDegree < cfg.degSum)
    (hinv : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x))) :
    P = 0 := by
  by_contra hP
  obtain ⟨Q, hQeq⟩ := topHomogeneous_dvd_homogeneousComponent cfg hx hinv
  have hhot_ne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero P hP
  have hQ_ne : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQeq; exact hhot_ne hQeq
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain cfg.topHomogeneous_ne_zero hQ_ne
  rw [← hQeq, cfg.totalDegree_topHomogeneous] at hmul
  have hhot_deg := (MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P).totalDegree_le
  omega

/-- Uniqueness of the Baker–Akhiezer polynomial at any regular parameter `x ∈ cfg.regularLocus`. -/
theorem IsBakerAkhiezerAt.poly_eq {n : ℕ} {cfg : RootConfig n} {x : Fin n → ℂ}
    {ψ₁ ψ₂ : (Fin n → ℂ) → ℂ} (h₁ : IsBakerAkhiezerAt cfg x ψ₁)
    (h₂ : IsBakerAkhiezerAt cfg x ψ₂) (hx : x ∈ cfg.regularLocus)
    {P₁ P₂ : MvPolynomial (Fin n) ℂ}
    (hP₁ : ∀ z, ψ₁ z = MvPolynomial.eval z P₁ * Complex.exp (bilinPair z x))
    (hP₂ : ∀ z, ψ₂ z = MvPolynomial.eval z P₂ * Complex.exp (bilinPair z x)) :
    P₁ = P₂ := by
  rw [isBakerAkhiezerAt_iff] at h₁ h₂
  obtain ⟨⟨P₁', hdeg₁, hhot₁, hψ₁⟩, hinv₁⟩ := h₁
  obtain ⟨⟨P₂', hdeg₂, hhot₂, hψ₂⟩, hinv₂⟩ := h₂
  have hP₁_eq : P₁ = P₁' := MvPolynomial.funext fun z ↦
    mul_right_cancel₀ (Complex.exp_ne_zero _) ((hP₁ z).symm.trans (hψ₁ z))
  have hP₂_eq : P₂ = P₂' := MvPolynomial.funext fun z ↦
    mul_right_cancel₀ (Complex.exp_ne_zero _) ((hP₂ z).symm.trans (hψ₂ z))
  subst hP₁_eq hP₂_eq
  have hdiff_deg : (P₁ - P₂).totalDegree ≤ cfg.degSum :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hdeg₁ hdeg₂)
  have hdiff_hot : (P₁ - P₂).homogeneousComponent cfg.degSum = 0 := by
    rw [map_sub, hhot₁, hhot₂, sub_self]
  by_cases hdeg0 : cfg.degSum = 0
  · have hP₁0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : P₁.totalDegree = 0)
    have hP₂0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : P₂.totalDegree = 0)
    have hsub0 : P₁ - P₂ = (P₁ - P₂).homogeneousComponent 0 := by
      rw [MvPolynomial.homogeneousComponent_zero, hP₁0, hP₂0, ← map_sub]; simp
    rw [← hdeg0, hdiff_hot] at hsub0; exact sub_eq_zero.mp hsub0
  · have hlt : (P₁ - P₂).totalDegree < cfg.degSum := by
      by_contra hge
      have heq : (P₁ - P₂).totalDegree = cfg.degSum := by omega
      have hne : P₁ - P₂ ≠ 0 := fun h0 ↦ by
        rw [h0, MvPolynomial.totalDegree_zero] at heq; exact hdeg0 heq.symm
      have hhot_ne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero (P₁ - P₂) hne
      rw [heq, hdiff_hot] at hhot_ne; exact hhot_ne rfl
    have hinv_diff : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
        (fun z ↦ MvPolynomial.eval z (P₁ - P₂) * Complex.exp (bilinPair z x)) := by
      intro α hα s hs z hz; simp only [map_sub, sub_mul]
      rw [← hψ₁, ← hψ₁, ← hψ₂, ← hψ₂, hinv₁ α hα s hs z hz, hinv₂ α hα s hs z hz]
    exact sub_eq_zero.mp (eq_zero_of_isQuasiInvariant_of_totalDegree_lt cfg hx hlt hinv_diff)

/-- Pointwise uniqueness of a modified Baker–Akhiezer function at `x ∈ cfg.regularLocus`. -/
theorem IsBakerAkhiezerAt.eq {n : ℕ} {cfg : RootConfig n} {x : Fin n → ℂ}
    {ψ₁ ψ₂ : (Fin n → ℂ) → ℂ} (h₁ : IsBakerAkhiezerAt cfg x ψ₁)
    (h₂ : IsBakerAkhiezerAt cfg x ψ₂) (hx : x ∈ cfg.regularLocus) : ψ₁ = ψ₂ := by
  obtain ⟨⟨P₁, _, _, hP₁⟩, _⟩ := (isBakerAkhiezerAt_iff cfg x ψ₁).mp h₁
  obtain ⟨⟨P₂, _, _, hP₂⟩, _⟩ := (isBakerAkhiezerAt_iff cfg x ψ₂).mp h₂
  have hPeq := h₁.poly_eq h₂ hx hP₁ hP₂; ext z; rw [hP₁ z, hP₂ z, hPeq]

/-- Two modified Baker–Akhiezer functions for the same configuration agree identically on
`cfg.regularLocus`. -/
theorem IsBakerAkhiezer.eq_on_regularLocus {n : ℕ} {cfg : RootConfig n}
    {ψ₁ ψ₂ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (h₁ : IsBakerAkhiezer cfg ψ₁) (h₂ : IsBakerAkhiezer cfg ψ₂)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) : ∀ z : Fin n → ℂ, ψ₁ z x = ψ₂ z x :=
  fun z ↦ congrFun (((isBakerAkhiezer_iff cfg ψ₁).mp h₁ x hx).eq
    ((isBakerAkhiezer_iff cfg ψ₂).mp h₂ x hx) hx) z

end HighestOrderAndUniqueness

/-! ### 4. Holomorphic Dependence and Dense-Locus Extension -/

section HolomorphicDependence

/-- Canonical polynomial factor `P(z, x)` of a modified Baker–Akhiezer function `ψ(z, x)` at a
regular parameter `x ∈ cfg.regularLocus` (and `0` outside `cfg.regularLocus` or when no such
polynomial exists). -/
noncomputable def bakerAkhiezerPoly {n : ℕ} (cfg : RootConfig n)
    (ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := by
  classical
  exact if h : x ∈ cfg.regularLocus ∧ ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ cfg.degSum ∧
      P.homogeneousComponent cfg.degSum = cfg.topHomogeneous ∧
      ∀ z : Fin n → ℂ, ψ z x = MvPolynomial.eval z P * Complex.exp (bilinPair z x)
    then Classical.choose h.2 else 0

/-- Specification of `bakerAkhiezerPoly cfg ψ x` on `x ∈ cfg.regularLocus` for a Baker–Akhiezer
function `ψ`. -/
theorem bakerAkhiezerPoly_spec {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) :
    (bakerAkhiezerPoly cfg ψ x).totalDegree ≤ cfg.degSum ∧
      (bakerAkhiezerPoly cfg ψ x).homogeneousComponent cfg.degSum = cfg.topHomogeneous ∧
      ∀ z : Fin n → ℂ,
        ψ z x = MvPolynomial.eval z (bakerAkhiezerPoly cfg ψ x) * Complex.exp (bilinPair z x) := by
  classical
  have hex := ((isBakerAkhiezerAt_iff cfg x _).mp ((isBakerAkhiezer_iff cfg ψ).mp hψ x hx)).1
  have hcond : x ∈ cfg.regularLocus ∧ ∃ P : MvPolynomial (Fin n) ℂ,
      P.totalDegree ≤ cfg.degSum ∧ P.homogeneousComponent cfg.degSum = cfg.topHomogeneous ∧
      ∀ z : Fin n → ℂ, ψ z x = MvPolynomial.eval z P * Complex.exp (bilinPair z x) := ⟨hx, hex⟩
  simpa [bakerAkhiezerPoly, hcond] using Classical.choose_spec hex

/-- Degree bound for `bakerAkhiezerPoly cfg ψ x` on `cfg.regularLocus`. -/
theorem bakerAkhiezerPoly_totalDegree_le {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) :
    (bakerAkhiezerPoly cfg ψ x).totalDegree ≤ cfg.degSum :=
  (bakerAkhiezerPoly_spec hψ hx).1

/-- Leading homogeneous component of `bakerAkhiezerPoly cfg ψ x` on `cfg.regularLocus`. -/
theorem bakerAkhiezerPoly_homogeneousComponent {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) :
    (bakerAkhiezerPoly cfg ψ x).homogeneousComponent cfg.degSum = cfg.topHomogeneous :=
  (bakerAkhiezerPoly_spec hψ hx).2.1

/-- Factorization identity `ψ z x = eval z (bakerAkhiezerPoly cfg ψ x) * exp ⟨z, x⟩` on
`cfg.regularLocus`. -/
theorem eval_bakerAkhiezerPoly_mul_exp {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) (z : Fin n → ℂ) :
    ψ z x = MvPolynomial.eval z (bakerAkhiezerPoly cfg ψ x) * Complex.exp (bilinPair z x) :=
  (bakerAkhiezerPoly_spec hψ hx).2.2 z

/-- Characterization of `bakerAkhiezerPoly cfg ψ x` by `ψ z x = P(z) exp⟨z, x⟩`. -/
theorem bakerAkhiezerPoly_eq_of_eq {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ z : Fin n → ℂ, ψ z x = MvPolynomial.eval z P * Complex.exp (bilinPair z x)) :
    bakerAkhiezerPoly cfg ψ x = P :=
  ((isBakerAkhiezer_iff cfg ψ).mp hψ x hx).poly_eq
    ((isBakerAkhiezer_iff cfg ψ).mp hψ x hx) hx (eval_bakerAkhiezerPoly_mul_exp hψ hx) hP

private def expLt (n N : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range N).biUnion fun d ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag d

private def expLe (n N : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (N + 1)).biUnion fun d ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag d

private lemma mem_expLt_iff {n N : ℕ} {ν : Fin n →₀ ℕ} : ν ∈ expLt n N ↔ ν.degree < N := by
  simp [expLt, Finset.mem_biUnion, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private lemma mem_expLe_iff {n N : ℕ} {ν : Fin n →₀ ℕ} : ν ∈ expLe n N ↔ ν.degree ≤ N := by
  simp only [expLe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, ← Finsupp.degree_eq_sum]
  exact ⟨fun ⟨_, hd, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hd, fun h ↦ ⟨_, Nat.lt_succ_of_le h, rfl⟩⟩

private noncomputable def polyOfVec {n N : ℕ} (q : ↥(expLt n N) → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ ν : ↥(expLt n N), q ν • MvPolynomial.monomial ν.1 1

private lemma coeff_polyOfVec {n N : ℕ} (q : ↥(expLt n N) → ℂ) (ν : Fin n →₀ ℕ) :
    (polyOfVec q).coeff ν = if h : ν ∈ expLt n N then q ⟨ν, h⟩ else 0 := by
  classical
  simp only [polyOfVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ν ∈ expLt n N
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨ν, h⟩ : ↥(expLt n N))]
    · simp
    · intro μ _ hne; exact ite_eq_right_iff.mpr fun heq ↦ (hne (Subtype.ext heq)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun μ _ ↦ ite_eq_right_iff.mpr fun heq ↦ (h (heq ▸ μ.2)).elim

private lemma exists_vec_of_poly {n : ℕ} (cfg : RootConfig n) {P : MvPolynomial (Fin n) ℂ}
    (hdeg : P.totalDegree ≤ cfg.degSum)
    (hhot : P.homogeneousComponent cfg.degSum = cfg.topHomogeneous) :
    ∃ q : ↥(expLt n cfg.degSum) → ℂ, P = cfg.topHomogeneous + polyOfVec q := by
  refine ⟨fun ν ↦ (P - cfg.topHomogeneous).coeff ν.1, ?_⟩
  ext ν; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_polyOfVec]
  by_cases hmem : ν ∈ expLt n cfg.degSum
  · simp [hmem]
  · simp only [hmem, ↓reduceDIte, add_zero]
    have hge : cfg.degSum ≤ ν.degree := by
      by_contra hlt; exact hmem (mem_expLt_iff.mpr (not_le.mp hlt))
    rcases eq_or_lt_of_le hge with heq | hgt
    · simpa [MvPolynomial.coeff_homogeneousComponent, heq] using
        congrArg (fun f : MvPolynomial (Fin n) ℂ ↦ f.coeff ν) hhot
    · have hP0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply]; exact hdeg.trans_lt hgt)
      have htop0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply, cfg.totalDegree_topHomogeneous]; exact hgt)
      rw [hP0, htop0]

private noncomputable def projVec {n : ℕ} (α z : Fin n → ℂ) : Fin n → ℂ :=
  z - (bilinPair α z / bilinPair α α) • α

private noncomputable def projPoly {n : ℕ} (α : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval fun i ↦
    MvPolynomial.X i - MvPolynomial.C (α i / bilinPair α α) * MvPolynomial.dotLinearForm α

private lemma eval_projPoly {n : ℕ} (α z : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (projPoly α p) = MvPolynomial.eval (projVec α z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [projPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    simp only [projPoly, MvPolynomial.aeval_X, map_sub, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, eval_dotLinearForm_eq_bilinPair, projVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

private noncomputable def shiftProj {n : ℕ} (α : Fin n → ℂ) (c : ℂ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  (projPoly α).toLinearMap.comp (MvPolynomial.taylor (c • α)).toLinearMap

private noncomputable def quasiDiffPoly {n : ℕ} (α : Fin n → ℂ) (s : ℕ) (x : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  Complex.exp ((s : ℂ) * bilinPair α x) • shiftProj α (s : ℂ) -
    Complex.exp (-(s : ℂ) * bilinPair α x) • shiftProj α (-(s : ℂ))

private lemma quasiDiffPoly_coeff_eq_zero_iff {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (s : ℕ) (x : Fin n → ℂ) {P : MvPolynomial (Fin n) ℂ} {N : ℕ} (hP : P.totalDegree ≤ N) :
    (∀ μ ∈ expLe n N, (quasiDiffPoly α s x P).coeff μ = 0) ↔
      ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        MvPolynomial.eval (z + (s : ℂ) • α) P * Complex.exp (bilinPair (z + (s : ℂ) • α) x) =
          MvPolynomial.eval (z - (s : ℂ) • α) P * Complex.exp (bilinPair (z - (s : ℂ) • α) x) := by
  have hev : ∀ z : Fin n → ℂ, MvPolynomial.eval z (quasiDiffPoly α s x P) =
      Complex.exp ((s : ℂ) * bilinPair α x) * MvPolynomial.eval (projVec α z + (s : ℂ) • α) P -
        Complex.exp (-(s : ℂ) * bilinPair α x) *
          MvPolynomial.eval (projVec α z - (s : ℂ) • α) P :=
    fun z ↦ by simp [quasiDiffPoly, shiftProj, eval_projPoly, neg_smul, sub_eq_add_neg]
  have htd : (quasiDiffPoly α s x P).totalDegree ≤ P.totalDegree := by
    have hproj : ∀ p : MvPolynomial (Fin n) ℂ, (projPoly α p).totalDegree ≤ p.totalDegree :=
      fun p ↦ by
        have hf : ∀ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (α i / bilinPair α α) *
            MvPolynomial.dotLinearForm α).totalDegree ≤ 1 := fun i ↦
          (MvPolynomial.totalDegree_sub _ _).trans (max_le
            (MvPolynomial.isHomogeneous_X ℂ i).totalDegree_le
            (((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans
              (MvPolynomial.isHomogeneous_dotLinearForm α).totalDegree_le))
        exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
          (MvPolynomial.aeval_mem_restrictTotalDegree hf
            ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (MvPolynomial.totalDegree_smul_le _ _).trans
        ((hproj _).trans (MvPolynomial.totalDegree_taylor_le _ P))
  have hzero_iff : (∀ μ ∈ expLe n N, (quasiDiffPoly α s x P).coeff μ = 0) ↔
      quasiDiffPoly α s x P = 0 := by
    refine ⟨fun h ↦ ?_, fun h μ _ ↦ by simp [h]⟩
    ext μ; by_cases hμ : μ ∈ expLe n N
    · simp [h μ hμ]
    · have hdeg := not_le.mp (mt mem_expLe_iff.mpr hμ)
      rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply]; exact (htd.trans hP).trans_lt hdeg)]
      simp
  rw [hzero_iff]; constructor
  · intro h z hz
    have he := congrArg (MvPolynomial.eval z) h
    rw [map_zero, hev, show projVec α z = z by simp [projVec, hz]] at he
    have hmul := congrArg (· * Complex.exp (bilinPair z x)) he
    simp only [zero_mul, sub_mul, sub_eq_zero] at hmul
    simp only [sub_eq_add_neg, bilinPair_add_left, bilinPair_neg_left, bilinPair_smul_left,
      Complex.exp_add, Complex.exp_neg]
    rw [neg_mul, Complex.exp_neg] at hmul; linear_combination hmul
  · intro h; refine MvPolynomial.funext fun z ↦ ?_; rw [map_zero, hev]
    have hproj : bilinPair α (projVec α z) = 0 := by
      simp [projVec, bilinPair_sub_right, bilinPair_smul_right, div_mul_cancel₀ _ hα]
    have hz := h (projVec α z) hproj
    simp only [sub_eq_add_neg, bilinPair_add_left, bilinPair_neg_left, bilinPair_smul_left,
      Complex.exp_add, Complex.exp_neg] at hz
    have hz' : Complex.exp (bilinPair (projVec α z) x) *
        (Complex.exp ((s : ℂ) * bilinPair α x) * MvPolynomial.eval (projVec α z + (s : ℂ) • α) P -
          Complex.exp (-(s : ℂ) * bilinPair α x) *
            MvPolynomial.eval (projVec α z - (s : ℂ) • α) P) = 0 := by
      rw [neg_mul, Complex.exp_neg]; linear_combination hz
    exact (mul_eq_zero.mp hz').resolve_left (Complex.exp_ne_zero _)

private noncomputable def constraintCLM {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) :
    (↥(expLt n cfg.degSum) → ℂ) →L[ℂ]
      ((Σ α : ↥cfg.reducedPosRoots, ↥(cfg.axiomShifts α.1) × ↥(expLe n cfg.degSum)) → ℂ) := by
  classical
  let ι₁ := ↥(expLt n cfg.degSum)
  let ι₂ := Σ α : ↥cfg.reducedPosRoots, ↥(cfg.axiomShifts α.1) × ↥(expLe n cfg.degSum)
  let eBasis (ν : ι₁) (j : ι₂) : (ι₁ → ℂ) →L[ℂ] (ι₂ → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun q j' ↦ if j' = j then q ν else 0
      map_add' := fun q₁ q₂ ↦ by ext j'; by_cases h : j' = j <;> simp [h]
      map_smul' := fun c q ↦ by ext j'; by_cases h : j' = j <;> simp [h] }
  exact ∑ j : ι₂, ∑ ν : ι₁,
    (Complex.exp ((j.2.1.1 : ℂ) * bilinPair j.1.1 x) *
        (shiftProj j.1.1 (j.2.1.1 : ℂ) (MvPolynomial.monomial ν.1 1)).coeff j.2.2.1 -
      Complex.exp (-(j.2.1.1 : ℂ) * bilinPair j.1.1 x) *
        (shiftProj j.1.1 (-(j.2.1.1 : ℂ)) (MvPolynomial.monomial ν.1 1)).coeff j.2.2.1) •
      eBasis ν j

private noncomputable def constraintRHS {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) :
    (Σ α : ↥cfg.reducedPosRoots, ↥(cfg.axiomShifts α.1) × ↥(expLe n cfg.degSum)) → ℂ :=
  fun j ↦ -(quasiDiffPoly j.1.1 j.2.1.1 x cfg.topHomogeneous).coeff j.2.2.1

private lemma constraintCLM_apply {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ)
    (q : ↥(expLt n cfg.degSum) → ℂ)
    (j : Σ α : ↥cfg.reducedPosRoots, ↥(cfg.axiomShifts α.1) × ↥(expLe n cfg.degSum)) :
    constraintCLM cfg x q j = (quasiDiffPoly j.1.1 j.2.1.1 x (polyOfVec q)).coeff j.2.2.1 := by
  classical
  simp only [constraintCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, polyOfVec, map_sum, map_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, quasiDiffPoly, LinearMap.sub_apply, LinearMap.smul_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, smul_eq_mul, sub_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_; ring
  · intro j' _ hj'; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hj'.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma analyticAt_diff_exp_mul_const {n : ℕ} (α : Fin n → ℂ) (s : ℕ) (c₁ c₂ : ℂ)
    (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun y ↦ Complex.exp ((s : ℂ) * bilinPair α y) * c₁ -
      Complex.exp (-(s : ℂ) * bilinPair α y) * c₂) x :=
  ((analyticOnNhd_exp_bilinPair α (s : ℂ) x (mem_univ x)).mul analyticAt_const).sub
    ((analyticOnNhd_exp_bilinPair α (-(s : ℂ)) x (mem_univ x)).mul analyticAt_const)

private lemma analyticOnNhd_constraintCLM {n : ℕ} (cfg : RootConfig n) :
    AnalyticOnNhd ℂ (constraintCLM cfg) univ := by
  classical
  intro x _
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
    Finset.analyticAt_fun_sum Finset.univ fun ν _ ↦
      (analyticAt_diff_exp_mul_const j.1.1 j.2.1.1 _ _ x).smul analyticAt_const

private lemma analyticOnNhd_constraintRHS {n : ℕ} (cfg : RootConfig n) :
    AnalyticOnNhd ℂ (constraintRHS cfg) univ := by
  intro x _; refine AnalyticAt.pi fun j ↦ ?_
  exact (analyticAt_diff_exp_mul_const j.1.1 j.2.1.1
    ((shiftProj j.1.1 (j.2.1.1 : ℂ) cfg.topHomogeneous).coeff j.2.2.1)
    ((shiftProj j.1.1 (-(j.2.1.1 : ℂ)) cfg.topHomogeneous).coeff j.2.2.1) x).neg.congr
    (Eventually.of_forall fun y ↦ by simp [constraintRHS, quasiDiffPoly, smul_eq_mul])

private lemma constraint_eq_iff_isQuasiInvariant {n : ℕ} (cfg : RootConfig n)
    (x : Fin n → ℂ) (q : ↥(expLt n cfg.degSum) → ℂ) :
    constraintCLM cfg x q = constraintRHS cfg x ↔
      IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
        (fun z ↦ MvPolynomial.eval z (cfg.topHomogeneous + polyOfVec q) *
          Complex.exp (bilinPair z x)) := by
  have hpoly_le : (polyOfVec q).totalDegree ≤ cfg.degSum :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ν _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_monomial_le _ _).trans
        (by have hlt := mem_expLt_iff.mp ν.2; rw [Finsupp.degree_apply] at hlt; exact hlt.le)))
  have hdeg : (cfg.topHomogeneous + polyOfVec q).totalDegree ≤ cfg.degSum :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le cfg.totalDegree_topHomogeneous.le hpoly_le)
  constructor
  · intro heq α hα s hs z hz
    have hcoeff : ∀ μ ∈ expLe n cfg.degSum,
        (quasiDiffPoly α s x (cfg.topHomogeneous + polyOfVec q)).coeff μ = 0 := fun μ hμ ↦ by
      have hq := congrFun heq ⟨⟨α, hα⟩, ⟨s, hs⟩, ⟨μ, hμ⟩⟩
      rw [constraintCLM_apply, constraintRHS] at hq
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; linear_combination hq
    exact (quasiDiffPoly_coeff_eq_zero_iff
      (cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα)))
      s x hdeg).mp hcoeff z hz
  · intro hinv
    ext ⟨⟨α, hα⟩, ⟨s, hs⟩, ⟨μ, hμ⟩⟩
    have hcoeff := (quasiDiffPoly_coeff_eq_zero_iff
      (cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα)))
      s x hdeg).mpr (fun z hz ↦ hinv α hα s hs z hz) μ hμ
    rw [constraintCLM_apply, constraintRHS]
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff
    linear_combination hcoeff

private lemma exists_local_analytic_solution {n : ℕ} (cfg : RootConfig n) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ∈ cfg.regularLocus) :
    ∃ (U : Set (Fin n → ℂ)) (qLoc : (Fin n → ℂ) → (↥(expLt n cfg.degSum) → ℂ)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ cfg.regularLocus ∧ AnalyticOnNhd ℂ qLoc U ∧
      (∀ x ∈ U, ∀ q : ↥(expLt n cfg.degSum) → ℂ,
        constraintCLM cfg x q = constraintRHS cfg x → q = qLoc x) := by
  let E := ↥(expLt n cfg.degSum) → ℂ
  let W := (Σ α : ↥cfg.reducedPosRoots, ↥(cfg.axiomShifts α.1) × ↥(expLe n cfg.degSum)) → ℂ
  have hinj : Function.Injective (constraintCLM cfg x₀) := by
    rw [injective_iff_map_eq_zero]; intro q hq
    by_cases hdeg0 : cfg.degSum = 0
    · ext ⟨ν, hν⟩; exfalso; have hlt := mem_expLt_iff.mp hν; omega
    · have hlt : (polyOfVec q).totalDegree < cfg.degSum :=
        (MvPolynomial.totalDegree_finsetSum _ _).trans_lt
          ((Finset.sup_lt_iff (Nat.pos_of_ne_zero hdeg0)).mpr fun ν _ ↦
            (MvPolynomial.totalDegree_smul_le _ _).trans_lt
              ((MvPolynomial.totalDegree_monomial_le _ _).trans_lt
                (by have hlt := mem_expLt_iff.mp ν.2; rwa [Finsupp.degree_apply] at hlt)))
      have hinv : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
          (fun z ↦ MvPolynomial.eval z (polyOfVec q) * Complex.exp (bilinPair z x₀)) := by
        intro α hα s hs z hz
        have hcoeff : ∀ μ ∈ expLe n cfg.degSum, (quasiDiffPoly α s x₀ (polyOfVec q)).coeff μ = 0 :=
          fun μ hμ ↦ by
            simpa [constraintCLM_apply] using congrFun hq ⟨⟨α, hα⟩, ⟨s, hs⟩, ⟨μ, hμ⟩⟩
        exact (quasiDiffPoly_coeff_eq_zero_iff
          (cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα)))
          s x₀ hlt.le).mp hcoeff z hz
      have hpoly0 := eq_zero_of_isQuasiInvariant_of_totalDegree_lt cfg hx₀ hlt hinv
      ext ⟨ν, hν⟩
      simpa [coeff_polyOfVec, hν] using congrArg (fun f : MvPolynomial (Fin n) ℂ ↦ f.coeff ν) hpoly0
  obtain ⟨L₀, hL₀⟩ := (constraintCLM cfg x₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective hinj)
  let L₀c : W →L[ℂ] E := L₀.toContinuousLinearMap
  let A : (Fin n → ℂ) → (E →L[ℂ] E) := fun x ↦ L₀c.comp (constraintCLM cfg x)
  have hAx₀ : A x₀ = 1 := by ext q ν; exact congrFun (congrArg (fun f : E →ₗ[ℂ] E ↦ f q) hL₀) ν
  have hA_anal : AnalyticOnNhd ℂ A univ :=
    (ContinuousLinearMap.compL ℂ E W E L₀c).analyticOnNhd univ |>.comp
      (analyticOnNhd_constraintCLM cfg) (mapsTo_univ _ _)
  have hunit0 : IsUnit (A x₀) := by rw [hAx₀]; exact isUnit_one
  have hinv_anal : AnalyticAt ℂ (fun x ↦ Ring.inverse (A x)) x₀ := by
    have h := analyticAt_inverse (𝕜 := ℂ) hunit0.unit
    rw [hunit0.unit_spec] at h; exact h.comp (hA_anal x₀ (mem_univ x₀))
  let qLoc : (Fin n → ℂ) → E := fun x ↦ Ring.inverse (A x) (L₀c (constraintRHS cfg x))
  have hqLoc_anal : AnalyticAt ℂ qLoc x₀ :=
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear
      (Ring.inverse (A x₀), L₀c (constraintRHS cfg x₀))).comp_of_eq
      (hinv_anal.prod ((L₀c.analyticAt (constraintRHS cfg x₀)).comp
        (analyticOnNhd_constraintRHS cfg x₀ (mem_univ x₀)))) rfl
  obtain ⟨r, hr, hball⟩ := hqLoc_anal.exists_ball_analyticOnNhd
  have hopen_unit : IsOpen {x : Fin n → ℂ | IsUnit (A x)} := Units.isOpen.preimage
    (continuous_iff_continuousAt.mpr fun x ↦ (hA_anal x (mem_univ x)).continuousAt)
  refine ⟨ball x₀ r ∩ cfg.regularLocus ∩ {x : Fin n → ℂ | IsUnit (A x)}, qLoc,
    (isOpen_ball.inter cfg.isOpen_regularLocus).inter hopen_unit,
    ⟨⟨mem_ball_self hr, hx₀⟩, hunit0⟩, fun _ hx ↦ hx.1.2, hball.mono fun _ hx ↦ hx.1.1,
    fun x hx q hq ↦ ?_⟩
  have hAq : A x q = L₀c (constraintRHS cfg x) := by
    simp only [A, ContinuousLinearMap.comp_apply, hq]
  calc q = (1 : E →L[ℂ] E) q := rfl
    _ = (Ring.inverse (A x) * A x) q := by rw [Ring.inverse_mul_cancel _ hx.2]
    _ = qLoc x := by simp [qLoc, hAq]

private lemma vec_sol_of_isBakerAkhiezerAt {n : ℕ} {cfg : RootConfig n} {x : Fin n → ℂ}
    {ψx : (Fin n → ℂ) → ℂ} (hψx : IsBakerAkhiezerAt cfg x ψx) :
    ∃ (P : MvPolynomial (Fin n) ℂ) (q : ↥(expLt n cfg.degSum) → ℂ),
      P = cfg.topHomogeneous + polyOfVec q ∧ constraintCLM cfg x q = constraintRHS cfg x ∧
      ∀ z : Fin n → ℂ, ψx z = MvPolynomial.eval z P * Complex.exp (bilinPair z x) := by
  obtain ⟨⟨P, hdeg, hhot, hfac⟩, hinv⟩ := (isBakerAkhiezerAt_iff cfg x ψx).mp hψx
  obtain ⟨q, hPq⟩ := exists_vec_of_poly cfg hdeg hhot
  have hqinv : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ MvPolynomial.eval z (cfg.topHomogeneous + polyOfVec q) *
        Complex.exp (bilinPair z x)) := fun α hα s hs z hz ↦ by
    have hz0 := hinv α hα s hs z hz
    dsimp only; rw [hfac (z + _), hfac (z - _), hPq] at hz0; exact hz0
  exact ⟨P, q, hPq, (constraint_eq_iff_isQuasiInvariant cfg x q).mpr hqinv, hfac⟩

/-- Each monomial coefficient `x ↦ (bakerAkhiezerPoly cfg ψ x).coeff ν` of a modified
Baker–Akhiezer function is complex-analytic on `cfg.regularLocus`. -/
theorem analyticOnNhd_coeff_bakerAkhiezerPoly {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ) (ν : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ (bakerAkhiezerPoly cfg ψ x).coeff ν) cfg.regularLocus := by
  intro x₀ hx₀
  obtain ⟨U, qLoc, hU_open, hx₀U, hU_sub, hqLoc_anal, huniq⟩ :=
    exists_local_analytic_solution cfg hx₀
  by_cases hmem : ν ∈ expLt n cfg.degSum
  · have hg_anal : AnalyticAt ℂ (fun x ↦ cfg.topHomogeneous.coeff ν + qLoc x ⟨ν, hmem⟩) x₀ :=
      analyticAt_const.add (((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : ↥(expLt n cfg.degSum) ↦ ℂ) ⟨ν, hmem⟩).analyticAt
        (qLoc x₀)).comp_of_eq (hqLoc_anal x₀ hx₀U) rfl)
    refine hg_anal.congr ?_
    filter_upwards [hU_open.mem_nhds hx₀U] with x hx
    obtain ⟨P, q, hPq, hsol, hfac⟩ := vec_sol_of_isBakerAkhiezerAt
      ((isBakerAkhiezer_iff cfg ψ).mp hψ x (hU_sub hx))
    have hPeq := bakerAkhiezerPoly_eq_of_eq hψ (hU_sub hx) hfac
    have hqq := huniq x hx q hsol
    rw [hPeq, hPq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_polyOfVec]; simp [hmem, hqq]
  · refine (analyticAt_const (v := cfg.topHomogeneous.coeff ν)).congr ?_
    filter_upwards [cfg.isOpen_regularLocus.mem_nhds hx₀] with x hx
    obtain ⟨hdeg, hhot, _⟩ := bakerAkhiezerPoly_spec hψ hx
    obtain ⟨q, hPq⟩ := exists_vec_of_poly cfg hdeg hhot
    rw [hPq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_polyOfVec]; simp [hmem]

/-- For every fixed `z : Fin n → ℂ`, the Baker–Akhiezer function `x ↦ ψ z x` is complex-analytic
on `cfg.regularLocus`. -/
theorem analyticOnNhd_bakerAkhiezer_right {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ) (z : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun x ↦ ψ z x) cfg.regularLocus := by
  intro x₀ hx₀
  have hsum1 : AnalyticAt ℂ (fun x ↦ ∑ ν ∈ expLe n cfg.degSum,
      (bakerAkhiezerPoly cfg ψ x).coeff ν * ∏ i : Fin n, z i ^ ν i) x₀ :=
    Finset.analyticAt_fun_sum (expLe n cfg.degSum) (f := fun ν x ↦
      (bakerAkhiezerPoly cfg ψ x).coeff ν * ∏ i : Fin n, z i ^ ν i) fun ν _ ↦
      (analyticOnNhd_coeff_bakerAkhiezerPoly hψ ν x₀ hx₀).mul analyticAt_const
  refine (hsum1.mul (by simpa using analyticOnNhd_exp_bilinPair z 1 x₀ (mem_univ x₀))).congr ?_
  filter_upwards [cfg.isOpen_regularLocus.mem_nhds hx₀] with x hx
  have heval : MvPolynomial.eval z (bakerAkhiezerPoly cfg ψ x) = ∑ ν ∈ expLe n cfg.degSum,
      (bakerAkhiezerPoly cfg ψ x).coeff ν * ∏ i : Fin n, z i ^ ν i := by
    rw [MvPolynomial.eval_eq']
    exact Finset.sum_subset (fun ν hν ↦ mem_expLe_iff.mpr (by
      rw [Finsupp.degree_apply]
      exact (MvPolynomial.le_totalDegree hν).trans (bakerAkhiezerPoly_totalDegree_le hψ hx)))
      fun ν _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns]
  rw [Pi.mul_apply, eval_bakerAkhiezerPoly_mul_exp hψ hx z, heval]

/-- **Dense-subset extension on `cfg.regularLocus`**: if a modified Baker–Akhiezer function exists
pointwise on a subset `D ⊆ cfg.regularLocus` dense in `cfg.regularLocus`, then a global modified
Baker–Akhiezer function `ψ` exists on `cfg.regularLocus` and agrees with every pointwise solution
on `D`. -/
theorem exists_isBakerAkhiezer_of_dense {n : ℕ} (cfg : RootConfig n)
    {D : Set (Fin n → ℂ)} (hD_sub : D ⊆ cfg.regularLocus)
    (hD_dense : cfg.regularLocus ⊆ closure D) (hex : ∀ x ∈ D, ∃ ψx, IsBakerAkhiezerAt cfg x ψx) :
    ∃ ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ, IsBakerAkhiezer cfg ψ ∧
      ∀ x ∈ D, ∀ ψx, IsBakerAkhiezerAt cfg x ψx → ∀ z : Fin n → ℂ, ψ z x = ψx z := by
  classical
  have hall : ∀ x₀ ∈ cfg.regularLocus, ∃ ψ₀, IsBakerAkhiezerAt cfg x₀ ψ₀ := by
    intro x₀ hx₀
    obtain ⟨U, qLoc, hU_open, hx₀U, _, hqLoc_anal, huniq⟩ :=
      exists_local_analytic_solution cfg hx₀
    let E := ↥(expLt n cfg.degSum) → ℂ
    let W := (Σ α : ↥cfg.reducedPosRoots, ↥(cfg.axiomShifts α.1) × ↥(expLe n cfg.degSum)) → ℂ
    let f : (Fin n → ℂ) → W := fun x ↦ constraintCLM cfg x (qLoc x) - constraintRHS cfg x
    have hf_cont : ContinuousAt f x₀ :=
      ((((ContinuousLinearMap.id ℂ (E →L[ℂ] W)).analyticAt_bilinear
        (constraintCLM cfg x₀, qLoc x₀)).comp_of_eq
        ((analyticOnNhd_constraintCLM cfg x₀ (mem_univ x₀)).prod (hqLoc_anal x₀ hx₀U)) rfl).sub
        (analyticOnNhd_constraintRHS cfg x₀ (mem_univ x₀))).continuousAt
    have hf_van : ∀ x ∈ U ∩ D, f x = 0 := by
      rintro x ⟨hxU, hxD⟩
      obtain ⟨ψx, hψx⟩ := hex x hxD
      obtain ⟨_, q, _, hsol, _⟩ := vec_sol_of_isBakerAkhiezerAt hψx
      simp [f, ← huniq x hxU q hsol, hsol]
    have hx₀_cl : x₀ ∈ closure (U ∩ D) := by
      rw [_root_.mem_closure_iff]; intro V hV hx₀V
      obtain ⟨y, ⟨hyU, hyV⟩, hyD⟩ :=
        _root_.mem_closure_iff.mp (hD_dense hx₀) (U ∩ V) (hU_open.inter hV) ⟨hx₀U, hx₀V⟩
      exact ⟨y, hyV, hyU, hyD⟩
    have hf0 : f x₀ = 0 := by
      by_contra hne
      obtain ⟨y, hy_ne, hyUD⟩ := mem_closure_iff_nhds.mp hx₀_cl {y | f y ≠ 0}
        (hf_cont.eventually_ne hne)
      exact hy_ne (hf_van y hyUD)
    let P₀ : MvPolynomial (Fin n) ℂ := cfg.topHomogeneous + polyOfVec (qLoc x₀)
    have hP₀_le : P₀.totalDegree ≤ cfg.degSum := (MvPolynomial.totalDegree_add _ _).trans (max_le
      cfg.totalDegree_topHomogeneous.le ((MvPolynomial.totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun ν _ ↦ (MvPolynomial.totalDegree_smul_le _ _).trans
          ((MvPolynomial.totalDegree_monomial_le _ _).trans (by
            have hlt := mem_expLt_iff.mp ν.2; rw [Finsupp.degree_apply] at hlt; exact hlt.le)))))
    have hP₀_hot : P₀.homogeneousComponent cfg.degSum = cfg.topHomogeneous := by
      have h0 : (polyOfVec (qLoc x₀)).homogeneousComponent cfg.degSum = 0 := by
        ext ν; rw [MvPolynomial.coeff_homogeneousComponent, coeff_polyOfVec]
        split_ifs with hdeg hmem
        · have hlt := mem_expLt_iff.mp hmem; omega
        · rfl
        · simp
      rw [map_add, MvPolynomial.homogeneousComponent_eq_self cfg.isHomogeneous_topHomogeneous, h0,
        add_zero]
    exact ⟨fun z ↦ MvPolynomial.eval z P₀ * Complex.exp (bilinPair z x₀),
      (isBakerAkhiezerAt_iff cfg x₀ _).mpr ⟨⟨P₀, hP₀_le, hP₀_hot, fun _ ↦ rfl⟩,
        (constraint_eq_iff_isQuasiInvariant cfg x₀ (qLoc x₀)).mp (sub_eq_zero.mp hf0)⟩⟩
  refine ⟨fun z x ↦ if hx : x ∈ cfg.regularLocus then Classical.choose (hall x hx) z else 0,
    (isBakerAkhiezer_iff cfg _).mpr fun x hx ↦
      by simpa [hx] using Classical.choose_spec (hall x hx),
    fun x hxD ψx hψx z ↦ by
      have hx := hD_sub hxD
      simpa [hx] using congrFun ((Classical.choose_spec (hall x hx)).eq hψx hx) z⟩

/-- Complement density inside `cfg.regularLocus`: if `c : (Fin n → ℂ) → ℂ` is entire and not
identically zero, then `cfg.regularLocus ∩ {x | c x ≠ 0}` is dense in `cfg.regularLocus`. -/
theorem regularLocus_subset_closure_inter_ne_zero {n : ℕ} (cfg : RootConfig n)
    {c : (Fin n → ℂ) → ℂ} (hc : AnalyticOnNhd ℂ c univ) (hc_ne : ∃ x₀ : Fin n → ℂ, c x₀ ≠ 0) :
    cfg.regularLocus ⊆ closure (cfg.regularLocus ∩ {x : Fin n → ℂ | c x ≠ 0}) := by
  intro x hx; rw [_root_.mem_closure_iff]; intro U hU hxU; by_contra hempty
  have hvan : ∀ y ∈ U ∩ cfg.regularLocus, c y = 0 := fun y hy ↦ by
    by_contra hcy; exact hempty ⟨y, hy.1, hy.2, hcy⟩
  obtain ⟨x₀, hx₀⟩ := hc_ne
  exact hx₀ (hc.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x)
    (Filter.eventually_of_mem ((hU.inter cfg.isOpen_regularLocus).mem_nhds ⟨hxU, hx⟩) hvan)
    (mem_univ x₀))

/-- Sharpness of `Complex.sinh (bilinPair α x) ≠ 0` in `dotLinearForm_pow_dvd_homogeneousComponent`:
at the singular parameter `x = 0`, the constant polynomial `P = 1` satisfies `IsAltQuasiInvariant`
for every non-isotropic `α` and `m₁ ≥ 1`, yet `dotLinearForm α ^ (m₁ + m₂)` does not divide the
top homogeneous component of `P`. -/
theorem not_dotLinearForm_dvd_at_zero {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) :
    IsAltQuasiInvariant α m₁ m₂
      (fun z ↦ MvPolynomial.eval z (1 : MvPolynomial (Fin n) ℂ) *
        Complex.exp (bilinPair z (0 : Fin n → ℂ))) ∧
    ¬ ((MvPolynomial.dotLinearForm α) ^ (m₁ + m₂) ∣
      (1 : MvPolynomial (Fin n) ℂ).homogeneousComponent
        (1 : MvPolynomial (Fin n) ℂ).totalDegree) := by
  refine ⟨(isQuasiInvariant_singleton_iff_isAltQuasiInvariant hα hm₁ m₂
      (analyticOnNhd_eval_mul_exp 1 0)).mp fun _ _ _ _ _ _ ↦ by simp, ?_⟩
  rw [MvPolynomial.totalDegree_one, MvPolynomial.homogeneousComponent_zero,
    MvPolynomial.coeff_one]
  simp only [↓reduceIte, map_one]
  intro hdvd
  exact (prime_dotLinearForm_complex (ne_zero_of_bilinPair_self_ne_zero hα)).not_isUnit
    (isUnit_of_dvd_one ((dvd_pow_self _ (by omega : m₁ + m₂ ≠ 0)).trans hdvd))

/-- Sharpness of `x ∈ cfg.regularLocus` in `topHomogeneous_dvd_homogeneousComponent`: for any
non-empty configuration `cfg`, at `x = 0 ∉ cfg.regularLocus`, `P = 1` satisfies `IsQuasiInvariant`
while `cfg.topHomogeneous` does not divide the top homogeneous component of `P`. -/
theorem not_topHomogeneous_dvd_at_zero {n : ℕ} (cfg : RootConfig n)
    (hne : cfg.posRoots.Nonempty) :
    IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ MvPolynomial.eval z (1 : MvPolynomial (Fin n) ℂ) *
        Complex.exp (bilinPair z (0 : Fin n → ℂ))) ∧
    ¬ (cfg.topHomogeneous ∣
      (1 : MvPolynomial (Fin n) ℂ).homogeneousComponent
        (1 : MvPolynomial (Fin n) ℂ).totalDegree) := by
  refine ⟨fun _ _ _ _ _ _ ↦ by simp, ?_⟩
  rw [MvPolynomial.totalDegree_one, MvPolynomial.homogeneousComponent_zero,
    MvPolynomial.coeff_one]
  simp only [↓reduceIte, map_one]
  intro hdvd
  obtain ⟨γ₀, hγ₀⟩ := hne
  rcases cfg.mem_posRoots_iff_reduced.mp hγ₀ with hred | ⟨α, hα, _, _⟩
  · have hdeg_pos : 0 < cfg.degSum :=
      lt_of_lt_of_le (cfg.one_le_mult_of_mem_reducedPosRoots hred)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (cfg.reducedPosRoots_subset_posRoots hred))
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain cfg.topHomogeneous_ne_zero hq0
    rw [← hq, MvPolynomial.totalDegree_one, cfg.totalDegree_topHomogeneous] at hmul; omega
  · have hdeg_pos : 0 < cfg.degSum :=
      lt_of_lt_of_le (cfg.one_le_mult_of_mem_reducedPosRoots hα)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (cfg.reducedPosRoots_subset_posRoots hα))
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain cfg.topHomogeneous_ne_zero hq0
    rw [← hq, MvPolynomial.totalDegree_one, cfg.totalDegree_topHomogeneous] at hmul; omega

end HolomorphicDependence

end Papers.arxiv_2204_03677
