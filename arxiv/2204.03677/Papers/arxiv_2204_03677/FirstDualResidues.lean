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

public import Papers.arxiv_2204_03677.FirstDualDefs
public import Papers.arxiv_2204_03677.FirstDualSingularity
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import all Papers.arxiv_2204_03677.MacdonaldRuijsenaars

/-!
# First Dual Difference Operator $\mathcal{D}_1$: Hyperplane Residue Cancellation

This module proves, under standard Lean axioms, hyperplane residue cancellation
`SatisfiesResidueCondAt` for `ag2FirstCoeff ω m` along every $G_2$ hyperplane
$\langle \alpha, z \rangle = c \alpha^2$, as needed in the proof of Theorem 4.2 of Feigin and
Vrabec.

## Main declarations

* `satisfiesResidueCondAt_ag2FirstCoeff_ag2Beta_zero`: residue cancellation along the
  hyperplanes $\langle \beta_1, z \rangle = r \beta_1^2$ for real $r > 0$.
* `satisfiesResidueCondAt_ag2FirstCoeff_ag2Alpha_zero`: vacuous residue cancellation along
  $\langle \alpha_1, z \rangle = r \alpha_1^2$ for real $r > 0$.
* `satisfiesResidueCondAt_ag2FirstCoeff`: global residue cancellation on all hyperplanes
  $\langle \alpha, z \rangle = c \alpha^2$ for $\alpha \in R^r_+$ and $c \in \mathbb{C}$.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 4 (, lines 792–824):

* Theorem 4.2 (, lines 801–824):
  `satisfiesResidueCondAt_ag2FirstCoeff_ag2Beta_zero`,
  `satisfiesResidueCondAt_ag2FirstCoeff_ag2Alpha_zero`,
  `satisfiesResidueCondAt_ag2FirstCoeff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

/-! ### 1. Residue Cancellation Along $G_2$ Hyperplanes -/

section ResidueCancellation

private lemma half_smul_two_smul (u : Fin 2 → ℂ) : (1 / 2 : ℂ) • ((2 : ℂ) • u) = u := by
  rw [smul_smul]; norm_num

private lemma ratLinFactor_neg_root {n : ℕ} (γ : Fin n → ℂ) (num pole : ℂ) :
    ratLinFactor (-γ) num pole = ratLinFactor γ (-num) (-pole) := by
  have h := ratLinFactor_smul (c := -1) (by norm_num) γ (-num) (-pole)
  simpa using h

private lemma ag2Beta_zero_ne_two {ω : ℂ} (hω : ω ≠ 0) : ag2Beta ω 0 ≠ ag2Beta ω 2 :=
  ag2Beta_ne hω (by decide)

private lemma neg_ag2Beta_zero_ne_neg_one {ω : ℂ} (hω : ω ≠ 0) :
    -ag2Beta ω 0 ≠ -ag2Beta ω 1 :=
  fun h ↦ ag2Beta_ne hω (by decide) (neg_injective h)

private lemma neg_ag2Beta_zero_ne_neg_two {ω : ℂ} (hω : ω ≠ 0) :
    -ag2Beta ω 0 ≠ -ag2Beta ω 2 :=
  fun h ↦ ag2Beta_zero_ne_two hω (neg_injective h)

private lemma neg_ag2Beta_zero_ne_two {ω : ℂ} (hω : ω ≠ 0) :
    -ag2Beta ω 0 ≠ ag2Beta ω 2 := by
  intro h; have h1 := congrFun h 1
  simp only [Pi.neg_apply, ag2Beta_zero_one, neg_zero, ag2Beta_two_one] at h1
  exact mul_ne_zero sqrt3C_ne_zero hω (by linear_combination -2 * h1)

private lemma ag2Alpha_zero_ne_two {ω : ℂ} (hω : ω ≠ 0) : ag2Alpha ω 0 ≠ ag2Alpha ω 2 :=
  ag2Alpha_ne hω (by decide)

private lemma neg_ag2Alpha_zero_ne_neg_two {ω : ℂ} (hω : ω ≠ 0) :
    -ag2Alpha ω 0 ≠ -ag2Alpha ω 2 :=
  fun h ↦ ag2Alpha_zero_ne_two hω (neg_injective h)

private lemma neg_ag2Alpha_zero_ne_one {ω : ℂ} (hω : ω ≠ 0) :
    -ag2Alpha ω 0 ≠ ag2Alpha ω 1 := by
  intro h; have h0 := congrFun h 0
  simp only [Pi.neg_apply, ag2Alpha_zero_zero, neg_zero, ag2Alpha_one_zero] at h0
  exact hω (by linear_combination (2 / 3 : ℂ) * h0)

private lemma ag2Alpha_zero_ne_neg_two {ω : ℂ} (hω : ω ≠ 0) :
    ag2Alpha ω 0 ≠ -ag2Alpha ω 2 := by
  intro h; have h0 := congrFun h 0
  simp only [ag2Alpha_zero_zero, Pi.neg_apply, ag2Alpha_two_zero] at h0
  exact hω (by linear_combination (2 / 3 : ℂ) * h0)

private lemma int_quad_of_inSingularitySet_pos {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ α : Fin 2 → ℂ} {r : ℝ} (hr : 0 < r)
    (hmem : (α, (r : ℂ)) ∈ singularitySet (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ)
    (hlam_ne : partnerShift α τ (r : ℂ) ≠ 0)
    {b : ℤ} {Q : ℤ → ℤ}
    (hb : bilinPair τ (coroot ((2 : ℂ) • α)) = (b : ℂ))
    (hQ : ∀ z : ℤ,
      bilinPair ((1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α)
        ((1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α) = ((Q z : ℤ) : ℂ) * ω ^ 2) :
    ∃ z : ℤ, 1 ≤ z ∧ (r : ℂ) = (z : ℂ) ∧ z + b ≠ 0 ∧ (Q z = 1 ∨ Q z = 3) := by
  obtain ⟨hα_red, hlam, ⟨s, hs, hs_eq⟩⟩ := mem_singularitySet.mp hmem
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    exact (isWeylInvariantAxiomatics_ag2Config hω m hm).1 α hα_red (hs0 ▸ hs)
  obtain ⟨z, hr_eq, hz_pos, hzb_ne⟩ :
      ∃ z : ℤ, (r : ℂ) = (z : ℂ) ∧ 1 ≤ z ∧ z + b ≠ 0 := by
    rcases hs_eq with hpos | hneg
    · have hreal : r + (b : ℝ) = (s : ℝ) := Complex.ofReal_injective (by
        push_cast; rw [hb] at hpos; exact hpos)
      have hrz : r = ((s : ℤ) - b : ℤ) := by push_cast; linarith
      have hz_gt : (0 : ℤ) < (s : ℤ) - b := by
        exact_mod_cast (by linarith : (0 : ℝ) < (((s : ℤ) - b : ℤ) : ℝ))
      refine ⟨(s : ℤ) - b, ?_, by omega, by omega⟩
      rw [hrz]; push_cast; rfl
    · have hreal : r + (b : ℝ) = -(s : ℝ) := Complex.ofReal_injective (by
        push_cast; rw [hb] at hneg; exact hneg)
      have hrz : r = (-(s : ℤ) - b : ℤ) := by push_cast; linarith
      have hz_gt : (0 : ℤ) < -(s : ℤ) - b := by
        exact_mod_cast (by linarith : (0 : ℝ) < ((-(s : ℤ) - b : ℤ) : ℝ))
      refine ⟨-(s : ℤ) - b, ?_, by omega, by omega⟩
      rw [hrz]; push_cast; rfl
  refine ⟨z, hz_pos, hr_eq, hzb_ne, ?_⟩
  have hS := hlam.resolve_left hlam_ne
  obtain ⟨u, hu, hu_eq⟩ := mem_twoG2Shifts.mp hS
  have hvec : (1 / 2 : ℂ) • partnerShift α τ (r : ℂ) =
      (1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α := by
    rw [partnerShift_def, smul_sub, smul_smul, hr_eq]; congr 2; ring
  have hu_v : u = (1 / 2 : ℂ) • orthoReflect α τ - (z : ℂ) • α := by
    rw [← hvec, ← hu_eq, half_smul_two_smul]
  have hq := hQ z
  rw [← hu_v] at hq
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rcases mem_g2Roots.mp hu with huL | huS
  · right
    rw [bilinPair_self_of_mem_g2LongRoots huL] at hq
    exact Int.cast_injective (α := ℂ) (by push_cast; exact mul_right_cancel₀ hsq hq.symm)
  · left
    rw [bilinPair_self_of_mem_g2ShortRoots huS] at hq
    exact Int.cast_injective (α := ℂ) (by
      push_cast; exact mul_right_cancel₀ hsq (by linear_combination -hq))

private lemma filter_g2ShortRoots_neg_two_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1) =
      {-ag2Beta ω 0, -ag2Beta ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2ShortRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one,
          bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 2)
      · rw [bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 3)
      · rw [bilinPair_ag2Beta_one_two, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 2)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination hc)
      · simp
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg]
      rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]
    · refine ⟨⟨2, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg]
      rw [bilinPair_ag2Beta_one_two, bilinPair_ag2Beta_self]
      field_simp [hsq]

private lemma filter_g2LongRoots_neg_two_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2LongRoots ω).filter
        (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1) =
      {-ag2Alpha ω 0, -ag2Alpha ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2LongRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_zero_ag2Beta_one,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
      · rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
      · rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_two_ag2Beta_one,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · rw [bilinPair_neg_right, bilinPair_comm (ag2Beta ω 1),
          bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
      · simp
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg]
      rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_zero_ag2Beta_one,
        bilinPair_ag2Alpha_self]
      field_simp [hsq]
    · refine ⟨⟨2, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg]
      rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_two_ag2Beta_one,
        bilinPair_ag2Alpha_self]
      field_simp [hsq]

private lemma filter_g2ShortRoots_neg_two_smul_ag2Alpha_two {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω 2)) (coroot ((2 : ℂ) • γ)) = 3)] :
    (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω 2)) (coroot ((2 : ℂ) • γ)) = 3) =
      {-ag2Beta ω 0, -ag2Beta ω 1} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2ShortRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · rw [bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 6)
      · rw [bilinPair_ag2Alpha_two_ag2Beta_one, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 6)
      · rw [bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · simp
      · rw [bilinPair_neg_right, bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg]
      rw [bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Beta_self]
      field_simp [hsq]
    · refine ⟨⟨1, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg]
      rw [bilinPair_ag2Alpha_two_ag2Beta_one, bilinPair_ag2Beta_self]
      field_simp [hsq]

private lemma filter_g2LongRoots_neg_two_smul_ag2Alpha_two {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω 2)) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2LongRoots ω).filter
        (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω 2)) (coroot ((2 : ℂ) • γ)) = 1) =
      {-ag2Alpha ω 0, ag2Alpha ω 1} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2LongRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · rw [bilinPair_comm (ag2Alpha ω 2), bilinPair_ag2Alpha_zero_two,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
      · simp
      · rw [bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 9)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg] at hc
        rw [bilinPair_comm (ag2Alpha ω 2), bilinPair_ag2Alpha_one_two,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination hc / 3)
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, mul_neg]
      rw [bilinPair_comm (ag2Alpha ω 2), bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_comm (ag2Alpha ω 2), bilinPair_ag2Alpha_one_two, bilinPair_ag2Alpha_self]
      field_simp [hsq]

private lemma filter_g2ShortRoots_two_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Beta ω 0, ag2Beta ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2ShortRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · rw [bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination hc)
      · simp
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] at hc
        rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one,
          bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 2)
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 3)
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] at hc
        rw [bilinPair_ag2Beta_one_two, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 2)
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_comm, bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]; field_simp [hsq]
    · refine ⟨⟨2, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_ag2Beta_one_two, bilinPair_ag2Beta_self]; field_simp [hsq]

private lemma filter_g2LongRoots_two_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2LongRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Alpha ω 0, ag2Alpha ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2LongRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
      · simp
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] at hc
        rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_zero_ag2Beta_one,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
      · rw [bilinPair_neg_right, bilinPair_comm (ag2Beta ω 1),
          bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] at hc
        rw [bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_two_ag2Beta_one,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    · refine ⟨⟨2, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_comm, bilinPair_ag2Alpha_two_ag2Beta_one, bilinPair_ag2Alpha_self]
      field_simp [hsq]

private lemma filter_g2ShortRoots_two_smul_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 1) (coroot ((2 : ℂ) • γ)) = 3)] :
    (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 1) (coroot ((2 : ℂ) • γ)) = 3) =
      {-ag2Beta ω 0, ag2Beta ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2ShortRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · rw [bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 6)
      · rw [bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
      · simp
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · rw [bilinPair_neg_right, bilinPair_ag2Alpha_ag2Beta_same] at hc
        exfalso; norm_num at hc
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] at hc
        rw [bilinPair_ag2Alpha_one_ag2Beta_two, bilinPair_ag2Beta_self] at hc
        exfalso; rw [div_eq_iff hsq] at hc; exact hsq (by linear_combination -hc / 6)
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg]
      rw [bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self]
      field_simp [hsq]
    · refine ⟨⟨2, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_ag2Alpha_one_ag2Beta_two, bilinPair_ag2Beta_self]; field_simp [hsq]

private lemma filter_g2LongRoots_two_smul_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 1) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2LongRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 1) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Alpha ω 0, -ag2Alpha ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2LongRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp
      · rw [bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination hc / 3)
      · rw [bilinPair_ag2Alpha_one_two, bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc ⊢
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] at hc
        rw [bilinPair_comm (ag2Alpha ω 1), bilinPair_ag2Alpha_zero_one,
          bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 6)
      · simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Alpha_self] at hc
        exfalso; rw [div_eq_iff (mul_ne_zero (by norm_num) hsq)] at hc
        exact hsq (by linear_combination -hc / 9)
      · simp
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_comm, bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]; field_simp [hsq]
    · refine ⟨⟨2, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg]
      rw [bilinPair_ag2Alpha_one_two, bilinPair_ag2Alpha_self]
      field_simp [hsq]

private lemma clear_ratLinFactor_list {n : ℕ} (L : List ((Fin n → ℂ) × ℂ × ℂ))
    (hL0 : ∀ x ∈ L, x.1 ≠ 0) :
    (L.map fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod *
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
          (L.map fun x ↦ affineLinearForm x.1 x.2.2).prod =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (L.map fun x ↦ affineLinearForm x.1 (x.2.2 + x.2.1)).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hhd0 : hd.1 ≠ 0 := hL0 hd List.mem_cons_self
    have hden_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (affineLinearForm hd.1 hd.2.2) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero hhd0 _)
    have htl := ih fun x hx ↦ hL0 x (List.mem_cons_of_mem hd hx)
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [ratLinFactor_eq_div hhd0]
    calc (algebraMap _ _ (affineLinearForm hd.1 (hd.2.2 + hd.2.1)) /
            algebraMap _ _ (affineLinearForm hd.1 hd.2.2) *
          (tl.map fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod) *
          (algebraMap _ _ (affineLinearForm hd.1 hd.2.2) *
            algebraMap _ _ (tl.map fun x ↦ affineLinearForm x.1 x.2.2).prod)
        = (algebraMap _ _ (affineLinearForm hd.1 (hd.2.2 + hd.2.1)) /
            algebraMap _ _ (affineLinearForm hd.1 hd.2.2) *
            algebraMap _ _ (affineLinearForm hd.1 hd.2.2)) *
          ((tl.map fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod *
            algebraMap _ _ (tl.map fun x ↦ affineLinearForm x.1 x.2.2).prod) := by ring
      _ = algebraMap _ _ (affineLinearForm hd.1 (hd.2.2 + hd.2.1)) *
            algebraMap _ _ (tl.map fun x ↦ affineLinearForm x.1 (x.2.2 + x.2.1)).prod := by
          rw [div_mul_cancel₀ _ hden_ne, htl]

private lemma not_dvd_list_prod_affineLinearForm {n : ℕ} {cfg : RootConfig n}
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (a₀ : ℂ)
    (L : List ((Fin n → ℂ) × ℂ × ℂ))
    (hred : ∀ x ∈ L, x.1 ∈ cfg.reducedPosRoots)
    (hne : ∀ x ∈ L, (x.1, x.2.2) ≠ (α, a₀)) :
    ¬ (affineLinearForm α a₀ ∣ (L.map fun x ↦ affineLinearForm x.1 x.2.2).prod) := by
  have hα0 : α ≠ 0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)
  have hprime := prime_affineLinearForm hα0 a₀
  induction L with
  | nil => exact hprime.not_dvd_one
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons]
    refine hprime.not_dvd_mul (fun hdvd ↦ ?_)
      (ih (fun x hx ↦ hred x (List.mem_cons_of_mem hd hx))
        (fun x hx ↦ hne x (List.mem_cons_of_mem hd hx)))
    have hhd_red := hred hd List.mem_cons_self
    have hhd0 : hd.1 ≠ 0 :=
      cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hhd_red)
    have hassoc := hprime.irreducible.associated_of_dvd
      (prime_affineLinearForm hhd0 _).irreducible hdvd
    refine not_associated_affineLinearForm_of_mem_reducedPosRoots
      (q₁ := (α, a₀)) (q₂ := (hd.1, hd.2.2)) hα hhd_red ?_ hassoc
    exact (hne hd List.mem_cons_self).symm

private lemma hyperplaneResidue_add_of_factorLists {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {α : Fin 2 → ℂ} (hα : α ∈ (ag2Config ω hω m hm).reducedPosRoots) {a₀ κ₁ κ₂ num₁ num₂ : ℂ}
    {f g : RatFuncn 2} (T₁ T₂ : List ((Fin 2 → ℂ) × ℂ × ℂ))
    (hf : f = algebraMap ℂ (RatFuncn 2) κ₁ *
      (((α, num₁, a₀) :: T₁).map fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod)
    (hg : g = algebraMap ℂ (RatFuncn 2) κ₂ *
      (((α, num₂, a₀) :: T₂).map fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod)
    (hred₁ : ∀ x ∈ T₁, x.1 ∈ (ag2Config ω hω m hm).reducedPosRoots)
    (hred₂ : ∀ x ∈ T₂, x.1 ∈ (ag2Config ω hω m hm).reducedPosRoots)
    (hne₁ : ∀ x ∈ T₁, (x.1, x.2.2) ≠ (α, a₀))
    (hne₂ : ∀ x ∈ T₂, (x.1, x.2.2) ≠ (α, a₀))
    (hvan : ∀ z : Fin 2 → ℂ, bilinPair α z = a₀ →
      κ₁ * (bilinPair α z - (a₀ + num₁)) *
          ((T₁.map fun x ↦ bilinPair x.1 z - (x.2.2 + x.2.1)).prod *
            (T₂.map fun x ↦ bilinPair x.1 z - x.2.2).prod) +
        κ₂ * (bilinPair α z - (a₀ + num₂)) *
          ((T₂.map fun x ↦ bilinPair x.1 z - (x.2.2 + x.2.1)).prod *
            (T₁.map fun x ↦ bilinPair x.1 z - x.2.2).prod) = 0) :
    hyperplaneResidue α a₀ (f + g) = 0 := by
  have hα_ni : bilinPair α α ≠ 0 :=
    (ag2Config ω hω m hm).nonisotropic α
      ((ag2Config ω hω m hm).posRoots_subset_roots
        ((ag2Config ω hω m hm).reducedPosRoots_subset_posRoots hα))
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  let Q₁ := (T₁.map fun x ↦ affineLinearForm x.1 x.2.2).prod
  let Q₂ := (T₂.map fun x ↦ affineLinearForm x.1 x.2.2).prod
  let N₁ := MvPolynomial.C κ₁ * affineLinearForm α (a₀ + num₁) *
    (T₁.map fun x ↦ affineLinearForm x.1 (x.2.2 + x.2.1)).prod
  let N₂ := MvPolynomial.C κ₂ * affineLinearForm α (a₀ + num₂) *
    (T₂.map fun x ↦ affineLinearForm x.1 (x.2.2 + x.2.1)).prod
  have hndvd₁ := not_dvd_list_prod_affineLinearForm hα a₀ T₁ hred₁ hne₁
  have hndvd₂ := not_dvd_list_prod_affineLinearForm hα a₀ T₂ hred₂ hne₂
  have hndvd : ¬ (affineLinearForm α a₀ ∣ Q₁ * Q₂) :=
    (prime_affineLinearForm hα0 a₀).not_dvd_mul hndvd₁ hndvd₂
  have hT₁0 : ∀ x ∈ ((α, num₁, a₀) :: T₁), x.1 ≠ 0 := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact hα0
    · exact (ag2Config ω hω m hm).ne_zero_of_mem_posRoots
        ((ag2Config ω hω m hm).reducedPosRoots_subset_posRoots (hred₁ x hx1))
  have hT₂0 : ∀ x ∈ ((α, num₂, a₀) :: T₂), x.1 ≠ 0 := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx2
    · exact hα0
    · exact (ag2Config ω hω m hm).ne_zero_of_mem_posRoots
        ((ag2Config ω hω m hm).reducedPosRoots_subset_posRoots (hred₂ x hx2))
  have hclear₁ : f * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (affineLinearForm α a₀ * Q₁) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) N₁ := by
    rw [hf, mul_assoc]
    have hcl := clear_ratLinFactor_list ((α, num₁, a₀) :: T₁) hT₁0
    simp only [List.map_cons, List.prod_cons] at hcl ⊢
    rw [hcl, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq, ← map_mul]
    congr 1
    dsimp only [N₁]
    ring
  have hclear₂ : g * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (affineLinearForm α a₀ * Q₂) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) N₂ := by
    rw [hg, mul_assoc]
    have hcl := clear_ratLinFactor_list ((α, num₂, a₀) :: T₂) hT₂0
    simp only [List.map_cons, List.prod_cons] at hcl ⊢
    rw [hcl, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq, ← map_mul]
    congr 1
    dsimp only [N₂]
    ring
  have hclear : (f + g) * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (affineLinearForm α a₀ * (Q₁ * Q₂)) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (N₁ * Q₂ + N₂ * Q₁) := by
    calc (f + g) * algebraMap _ _ (affineLinearForm α a₀ * (Q₁ * Q₂))
        = (f * algebraMap _ _ (affineLinearForm α a₀ * Q₁)) * algebraMap _ _ Q₂ +
            (g * algebraMap _ _ (affineLinearForm α a₀ * Q₂)) * algebraMap _ _ Q₁ := by
          simp only [map_mul]; ring
      _ = algebraMap _ _ (N₁ * Q₂ + N₂ * Q₁) := by
          rw [hclear₁, hclear₂, ← map_mul, ← map_mul, ← map_add]
  rw [hyperplaneResidue_eq_zero_iff_forall_eval_eq_zero hα_ni a₀ hndvd hclear]
  intro z hz
  have hev := hvan z hz
  have hmap : ∀ (L : List ((Fin 2 → ℂ) × ℂ × ℂ))
      (F : (Fin 2 → ℂ) × ℂ × ℂ → MvPolynomial (Fin 2) ℂ),
      MvPolynomial.eval z (L.map F).prod = (L.map fun x ↦ MvPolynomial.eval z (F x)).prod := by
    intro L F; induction L with
    | nil => simp
    | cons a l ihl => simp [ihl]
  simp only [N₁, N₂, Q₁, Q₂, map_add, map_mul, MvPolynomial.eval_C, eval_affineLinearForm,
    hmap] at hev ⊢
  linear_combination hev

private lemma z_zero_of_bilinPair_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) {r : ℂ} {z : Fin 2 → ℂ}
    (hz : bilinPair (ag2Beta ω 0) z = r * ω ^ 2) : z 0 = r * ω := by
  rw [bilinPair_def, Fin.sum_univ_two] at hz
  simp only [ag2Beta_zero_zero, ag2Beta_zero_one, zero_mul, add_zero] at hz
  apply mul_left_cancel₀ hω
  linear_combination hz

private lemma hyperplaneResidue_neg_two_smul_ag2Beta_one_add_ag2Alpha_two {ω : ℂ} (hω : ω ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Beta ω 0) (2 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2FirstCoeff ω m (-((2 : ℂ) • ag2Beta ω 1)) +
        ag2FirstCoeff ω m (-((2 : ℂ) • ag2Alpha ω 2))) = 0 := by
  have hβ_red : ∀ i : Fin 3, ag2Beta ω i ∈ (ag2Config ω hω m hm).reducedPosRoots := fun i ↦ by
    rw [ag2Config_reducedPosRoots]
    exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))
  have hα_red : ∀ i : Fin 3, ag2Alpha ω i ∈ (ag2Config ω hω m hm).reducedPosRoots := fun i ↦ by
    rw [ag2Config_reducedPosRoots]
    exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩))
  let w2 : ℂ := ω ^ 2
  let M : ℂ := (m : ℂ)
  let T₁ : List ((Fin 2 → ℂ) × ℂ × ℂ) :=
    [ (ag2Beta ω 0, -(3 * M + 2) * w2, 0),
      (ag2Beta ω 0, -(3 * M - 1) * w2, -w2),
      (ag2Beta ω 2, -(3 * M + 2) * w2, 0),
      (ag2Beta ω 2, 3 * M * w2, 2 * w2),
      (ag2Beta ω 2, -(3 * M - 1) * w2, -w2),
      (ag2Alpha ω 0, -(3 * M) * w2, 0),
      (ag2Alpha ω 2, -(3 * M) * w2, 0),
      (ag2Beta ω 1, -(3 * M + 2) * w2, 0),
      (ag2Beta ω 1, -(3 * M) * w2, w2) ]
  let T₂ : List ((Fin 2 → ℂ) × ℂ × ℂ) :=
    [ (ag2Beta ω 0, -(3 * M + 2) * w2, 0),
      (ag2Beta ω 0, -(3 * M + 1) * w2, w2),
      (ag2Beta ω 1, -(3 * M + 2) * w2, 0),
      (ag2Beta ω 1, -(3 * M + 1) * w2, w2),
      (ag2Beta ω 1, -(3 * M) * w2, 2 * w2),
      (ag2Alpha ω 0, -(3 * M) * w2, 0),
      (ag2Alpha ω 1, 3 * M * w2, 0),
      (ag2Alpha ω 2, -(3 * M) * w2, 0),
      (ag2Alpha ω 2, -(3 * M) * w2, 3 * w2) ]
  have hf : ag2FirstCoeff ω m (-((2 : ℂ) • ag2Beta ω 1)) =
      algebraMap ℂ (RatFuncn 2) 3 *
        (((ag2Beta ω 0, 3 * M * w2, 2 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) :: T₁).map
          fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod := by
    rw [ag2FirstCoeff_neg_two_smul_ag2Beta, filter_g2ShortRoots_neg_two_smul_ag2Beta_one hω,
      filter_g2LongRoots_neg_two_smul_ag2Beta_one hω,
      Finset.prod_pair (neg_ag2Beta_zero_ne_neg_two hω),
      Finset.prod_pair (neg_ag2Alpha_zero_ne_neg_two hω)]
    simp only [T₁, w2, M, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ratLinFactor_neg_root, bilinPair_neg_left, bilinPair_neg_right, neg_neg,
      bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self]
    have hA : ratLinFactor (ag2Beta ω 0) (-((3 * (m : ℂ) + 2) * ω ^ 2)) (-0) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) + 2) * ω ^ 2) 0 := by congr 1 <;> ring
    have hB : ratLinFactor (ag2Beta ω 0) (-(-(3 * (m : ℂ)) * ω ^ 2)) (-(-(2 : ℂ) * ω ^ 2)) =
        ratLinFactor (ag2Beta ω 0) (3 * (m : ℂ) * ω ^ 2) (2 * ω ^ 2) := by congr 1 <;> ring
    have hC : ratLinFactor (ag2Beta ω 0) (-((3 * (m : ℂ) - 1) * ω ^ 2)) (-ω ^ 2) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) - 1) * ω ^ 2) (-ω ^ 2) := by congr 1; ring
    have hD : ratLinFactor (ag2Beta ω 2) (-((3 * (m : ℂ) + 2) * ω ^ 2)) (-0) =
        ratLinFactor (ag2Beta ω 2) (-(3 * (m : ℂ) + 2) * ω ^ 2) 0 := by congr 1 <;> ring
    have hE : ratLinFactor (ag2Beta ω 2) (-(-(3 * (m : ℂ)) * ω ^ 2)) (-(-(2 : ℂ) * ω ^ 2)) =
        ratLinFactor (ag2Beta ω 2) (3 * (m : ℂ) * ω ^ 2) (2 * ω ^ 2) := by congr 1 <;> ring
    have hF : ratLinFactor (ag2Beta ω 2) (-((3 * (m : ℂ) - 1) * ω ^ 2)) (-ω ^ 2) =
        ratLinFactor (ag2Beta ω 2) (-(3 * (m : ℂ) - 1) * ω ^ 2) (-ω ^ 2) := by congr 1; ring
    have hG : ratLinFactor (ag2Alpha ω 0) (-((m : ℂ) * (3 * ω ^ 2))) (-0) =
        ratLinFactor (ag2Alpha ω 0) (-(3 * (m : ℂ)) * ω ^ 2) 0 := by congr 1 <;> ring
    have hH : ratLinFactor (ag2Alpha ω 2) (-((m : ℂ) * (3 * ω ^ 2))) (-0) =
        ratLinFactor (ag2Alpha ω 2) (-(3 * (m : ℂ)) * ω ^ 2) 0 := by congr 1 <;> ring
    have hI : ratLinFactor (ag2Beta ω 1) (-((3 * (m : ℂ) + 2) * ω ^ 2)) (-0) =
        ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ) + 2) * ω ^ 2) 0 := by congr 1 <;> ring
    have hJ : ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ) * ω ^ 2)) (ω ^ 2) =
        ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ)) * ω ^ 2) (ω ^ 2) := by congr 1; ring
    rw [hA, hB, hC, hD, hE, hF, hG, hH, hI, hJ]
    ring
  have hg : ag2FirstCoeff ω m (-((2 : ℂ) • ag2Alpha ω 2)) =
      algebraMap ℂ (RatFuncn 2) 1 *
        (((ag2Beta ω 0, -(3 * M) * w2,
            2 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) :: T₂).map
          fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod := by
    rw [ag2FirstCoeff_neg_two_smul_ag2Alpha hω, filter_g2ShortRoots_neg_two_smul_ag2Alpha_two hω,
      filter_g2LongRoots_neg_two_smul_ag2Alpha_two hω,
      Finset.prod_pair (neg_ag2Beta_zero_ne_neg_one hω),
      Finset.prod_pair (neg_ag2Alpha_zero_ne_one hω)]
    simp only [T₂, w2, M, map_one, one_mul, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ratLinFactor_neg_root, bilinPair_neg_left, bilinPair_neg_right,
      neg_neg, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self]
    have hA : ratLinFactor (ag2Beta ω 0) (-((3 * (m : ℂ) + 2) * ω ^ 2)) (-0) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) + 2) * ω ^ 2) 0 := by congr 1 <;> ring
    have hB : ratLinFactor (ag2Beta ω 0) (-((3 * (m : ℂ) + 1) * ω ^ 2)) (ω ^ 2) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) + 1) * ω ^ 2) (ω ^ 2) := by congr 1; ring
    have hC : ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) * ω ^ 2)) (-(-(2 : ℂ) * ω ^ 2)) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ)) * ω ^ 2) (2 * ω ^ 2) := by congr 1 <;> ring
    have hD : ratLinFactor (ag2Beta ω 1) (-((3 * (m : ℂ) + 2) * ω ^ 2)) (-0) =
        ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ) + 2) * ω ^ 2) 0 := by congr 1 <;> ring
    have hE : ratLinFactor (ag2Beta ω 1) (-((3 * (m : ℂ) + 1) * ω ^ 2)) (ω ^ 2) =
        ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ) + 1) * ω ^ 2) (ω ^ 2) := by congr 1; ring
    have hF : ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ) * ω ^ 2)) (-(-(2 : ℂ) * ω ^ 2)) =
        ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ)) * ω ^ 2) (2 * ω ^ 2) := by congr 1 <;> ring
    have hG : ratLinFactor (ag2Alpha ω 0) (-((m : ℂ) * (3 * ω ^ 2))) (-0) =
        ratLinFactor (ag2Alpha ω 0) (-(3 * (m : ℂ)) * ω ^ 2) 0 := by congr 1 <;> ring
    have hH : ratLinFactor (ag2Alpha ω 1) ((m : ℂ) * (3 * ω ^ 2)) 0 =
        ratLinFactor (ag2Alpha ω 1) (3 * (m : ℂ) * ω ^ 2) 0 := by congr 1; ring
    have hI : ratLinFactor (ag2Alpha ω 2) (-((m : ℂ) * (3 * ω ^ 2))) (-0) =
        ratLinFactor (ag2Alpha ω 2) (-(3 * (m : ℂ)) * ω ^ 2) 0 := by congr 1 <;> ring
    have hJ : ratLinFactor (ag2Alpha ω 2) (-((m : ℂ) * (3 * ω ^ 2))) (3 * ω ^ 2) =
        ratLinFactor (ag2Alpha ω 2) (-(3 * (m : ℂ)) * ω ^ 2) (3 * ω ^ 2) := by congr 1; ring
    rw [hA, hB, hC, hD, hE, hF, hG, hH, hI, hJ]
    ring
  refine hyperplaneResidue_add_of_factorLists hω hm (hβ_red 0) T₁ T₂ hf hg
    (fun x hx ↦ by
      simp only [T₁, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only; first | exact hβ_red _ | exact hα_red _)
    (fun x hx ↦ by
      simp only [T₂, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only; first | exact hβ_red _ | exact hα_red _)
    (fun x hx hpair ↦ by
      have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
      simp only [T₁, w2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Prod.mk.injEq, bilinPair_ag2Beta_self] at hpair
        first
        | exact (ag2Beta_ne hω (by decide)) hpair.1
        | exact (ag2Alpha_ne_ag2Beta hω _ _) hpair.1
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination -he / 2))
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination -he / 3)))
    (fun x hx hpair ↦ by
      have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
      simp only [T₂, w2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Prod.mk.injEq, bilinPair_ag2Beta_self] at hpair
        first
        | exact (ag2Beta_ne hω (by decide)) hpair.1
        | exact (ag2Alpha_ne_ag2Beta hω _ _) hpair.1
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination -he / 2))
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination -he)))
    (fun z hz ↦ ?_)
  have hz0 : z 0 = 2 * ω := z_zero_of_bilinPair_ag2Beta_zero hω (by simpa using hz)
  let A : ℂ := ω * sqrt3C * z 1
  have hb0 : bilinPair (ag2Beta ω 0) z = 2 * w2 := by simpa [w2] using hz
  have hb1 : bilinPair (ag2Beta ω 1) z = w2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Beta_one_zero, ag2Beta_one_one, hz0]
    dsimp [w2, A]; ring
  have hb2 : bilinPair (ag2Beta ω 2) z = -w2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Beta_two_zero, ag2Beta_two_one, hz0]
    dsimp [w2, A]; ring
  have ha0 : bilinPair (ag2Alpha ω 0) z = A := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Alpha_zero_zero, ag2Alpha_zero_one]
    dsimp [A]; ring
  have ha1 : bilinPair (ag2Alpha ω 1) z = -3 * w2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Alpha_one_zero, ag2Alpha_one_one, hz0]
    dsimp [w2, A]; ring
  have ha2 : bilinPair (ag2Alpha ω 2) z = 3 * w2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Alpha_two_zero, ag2Alpha_two_one, hz0]
    dsimp [w2, A]; ring
  simp only [T₁, T₂, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bilinPair_ag2Beta_self, hb0, hb1, hb2, ha0, ha1, ha2]
  change _ = (0 : ℂ)
  ring

private lemma hyperplaneResidue_two_smul_ag2Beta_one_add_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Beta ω 0) (1 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω 1) +
        ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω 1)) = 0 := by
  have hβ_red : ∀ i : Fin 3, ag2Beta ω i ∈ (ag2Config ω hω m hm).reducedPosRoots := fun i ↦ by
    rw [ag2Config_reducedPosRoots]
    exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))
  have hα_red : ∀ i : Fin 3, ag2Alpha ω i ∈ (ag2Config ω hω m hm).reducedPosRoots := fun i ↦ by
    rw [ag2Config_reducedPosRoots]
    exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩))
  let w2 : ℂ := ω ^ 2
  let M : ℂ := (m : ℂ)
  let T₁ : List ((Fin 2 → ℂ) × ℂ × ℂ) :=
    [ (ag2Beta ω 0, (3 * M + 2) * w2, 0),
      (ag2Beta ω 0, -(3 * M) * w2, -(2 * w2)),
      (ag2Beta ω 2, (3 * M + 2) * w2, 0),
      (ag2Beta ω 2, -(3 * M) * w2, -(2 * w2)),
      (ag2Beta ω 2, (3 * M - 1) * w2, w2),
      (ag2Alpha ω 0, 3 * M * w2, 0),
      (ag2Alpha ω 2, 3 * M * w2, 0),
      (ag2Beta ω 1, (3 * M + 2) * w2, 0),
      (ag2Beta ω 1, 3 * M * w2, -w2) ]
  let T₂ : List ((Fin 2 → ℂ) × ℂ × ℂ) :=
    [ (ag2Beta ω 0, -(3 * M + 2) * w2, 0),
      (ag2Beta ω 0, -(3 * M) * w2, 2 * w2),
      (ag2Beta ω 2, (3 * M + 2) * w2, 0),
      (ag2Beta ω 2, (3 * M + 1) * w2, -w2),
      (ag2Beta ω 2, 3 * M * w2, -(2 * w2)),
      (ag2Alpha ω 0, 3 * M * w2, 0),
      (ag2Alpha ω 2, -(3 * M) * w2, 0),
      (ag2Alpha ω 1, 3 * M * w2, 0),
      (ag2Alpha ω 1, 3 * M * w2, -(3 * w2)) ]
  have hf : ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω 1) =
      algebraMap ℂ (RatFuncn 2) 3 *
        (((ag2Beta ω 0, (3 * M - 1) * w2,
            1 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) :: T₁).map
          fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod := by
    rw [ag2FirstCoeff_two_smul_ag2Beta, filter_g2ShortRoots_two_smul_ag2Beta_one hω,
      filter_g2LongRoots_two_smul_ag2Beta_one hω,
      Finset.prod_pair (ag2Beta_zero_ne_two hω),
      Finset.prod_pair (ag2Alpha_zero_ne_two hω)]
    simp only [T₁, w2, M, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self]
    have hA : ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ)) * ω ^ 2) (-(2 : ℂ) * ω ^ 2) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ)) * ω ^ 2) (-(2 * ω ^ 2)) := by congr 1; ring
    have hB : ratLinFactor (ag2Beta ω 0) ((3 * (m : ℂ) - 1) * ω ^ 2) (ω ^ 2) =
        ratLinFactor (ag2Beta ω 0) ((3 * (m : ℂ) - 1) * ω ^ 2) (1 * ω ^ 2) := by congr 1; ring
    have hC : ratLinFactor (ag2Beta ω 2) (-(3 * (m : ℂ)) * ω ^ 2) (-(2 : ℂ) * ω ^ 2) =
        ratLinFactor (ag2Beta ω 2) (-(3 * (m : ℂ)) * ω ^ 2) (-(2 * ω ^ 2)) := by congr 1; ring
    have hD : ratLinFactor (ag2Alpha ω 0) ((m : ℂ) * (3 * ω ^ 2)) 0 =
        ratLinFactor (ag2Alpha ω 0) (3 * (m : ℂ) * ω ^ 2) 0 := by congr 1; ring
    have hE : ratLinFactor (ag2Alpha ω 2) ((m : ℂ) * (3 * ω ^ 2)) 0 =
        ratLinFactor (ag2Alpha ω 2) (3 * (m : ℂ) * ω ^ 2) 0 := by congr 1; ring
    rw [hA, hB, hC, hD, hE]
    ring
  have hg : ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω 1) =
      algebraMap ℂ (RatFuncn 2) 1 *
        (((ag2Beta ω 0, -(3 * M + 1) * w2,
            1 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) :: T₂).map
          fun x ↦ ratLinFactor x.1 x.2.1 x.2.2).prod := by
    rw [ag2FirstCoeff_two_smul_ag2Alpha hω, filter_g2ShortRoots_two_smul_ag2Alpha_one hω,
      filter_g2LongRoots_two_smul_ag2Alpha_one hω,
      Finset.prod_pair (neg_ag2Beta_zero_ne_two hω),
      Finset.prod_pair (ag2Alpha_zero_ne_neg_two hω)]
    simp only [T₂, w2, M, map_one, one_mul, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ratLinFactor_neg_root, bilinPair_neg_left, bilinPair_neg_right,
      neg_neg, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self]
    have hA : ratLinFactor (ag2Beta ω 0) (-((3 * (m : ℂ) + 2) * ω ^ 2)) (-0) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) + 2) * ω ^ 2) 0 := by congr 1 <;> ring
    have hB : ratLinFactor (ag2Beta ω 0) (-((3 * (m : ℂ) + 1) * ω ^ 2)) (ω ^ 2) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) + 1) * ω ^ 2) (ω ^ 2) := by congr 1; ring
    have hC : ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ) * ω ^ 2)) (-(-(2 : ℂ) * ω ^ 2)) =
        ratLinFactor (ag2Beta ω 0) (-(3 * (m : ℂ)) * ω ^ 2) (2 * ω ^ 2) := by congr 1 <;> ring
    have hD : ratLinFactor (ag2Beta ω 2) (3 * (m : ℂ) * ω ^ 2) (-(2 : ℂ) * ω ^ 2) =
        ratLinFactor (ag2Beta ω 2) (3 * (m : ℂ) * ω ^ 2) (-(2 * ω ^ 2)) := by congr 1; ring
    have hE : ratLinFactor (ag2Alpha ω 0) ((m : ℂ) * (3 * ω ^ 2)) 0 =
        ratLinFactor (ag2Alpha ω 0) (3 * (m : ℂ) * ω ^ 2) 0 := by congr 1; ring
    have hF : ratLinFactor (ag2Alpha ω 2) (-((m : ℂ) * (3 * ω ^ 2))) (-0) =
        ratLinFactor (ag2Alpha ω 2) (-(3 * (m : ℂ)) * ω ^ 2) 0 := by congr 1 <;> ring
    have hG : ratLinFactor (ag2Alpha ω 1) ((m : ℂ) * (3 * ω ^ 2)) 0 =
        ratLinFactor (ag2Alpha ω 1) (3 * (m : ℂ) * ω ^ 2) 0 := by congr 1; ring
    have hH : ratLinFactor (ag2Alpha ω 1) ((m : ℂ) * (3 * ω ^ 2)) (-(3 * ω ^ 2)) =
        ratLinFactor (ag2Alpha ω 1) (3 * (m : ℂ) * ω ^ 2) (-(3 * ω ^ 2)) := by congr 1; ring
    rw [hA, hB, hC, hD, hE, hF, hG, hH]
    ring
  refine hyperplaneResidue_add_of_factorLists hω hm (hβ_red 0) T₁ T₂ hf hg
    (fun x hx ↦ by
      simp only [T₁, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only; first | exact hβ_red _ | exact hα_red _)
    (fun x hx ↦ by
      simp only [T₂, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only; first | exact hβ_red _ | exact hα_red _)
    (fun x hx hpair ↦ by
      have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
      simp only [T₁, w2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Prod.mk.injEq, bilinPair_ag2Beta_self] at hpair
        first
        | exact (ag2Beta_ne hω (by decide)) hpair.1
        | exact (ag2Alpha_ne_ag2Beta hω _ _) hpair.1
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination -he))
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination -he / 3)))
    (fun x hx hpair ↦ by
      have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
      simp only [T₂, w2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Prod.mk.injEq, bilinPair_ag2Beta_self] at hpair
        first
        | exact (ag2Beta_ne hω (by decide)) hpair.1
        | exact (ag2Alpha_ne_ag2Beta hω _ _) hpair.1
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination -he))
        | exact absurd hpair.2 (fun he ↦ hsq (by linear_combination he)))
    (fun z hz ↦ ?_)
  have hz0 : z 0 = 1 * ω := z_zero_of_bilinPair_ag2Beta_zero hω (by simpa using hz)
  let A : ℂ := ω * sqrt3C * z 1
  have hb0 : bilinPair (ag2Beta ω 0) z = 1 * w2 := by simpa [w2] using hz
  have hb1 : bilinPair (ag2Beta ω 1) z = w2 / 2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Beta_one_zero, ag2Beta_one_one, hz0]
    dsimp [w2, A]; ring
  have hb2 : bilinPair (ag2Beta ω 2) z = -w2 / 2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Beta_two_zero, ag2Beta_two_one, hz0]
    dsimp [w2, A]; ring
  have ha0 : bilinPair (ag2Alpha ω 0) z = A := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Alpha_zero_zero, ag2Alpha_zero_one]
    dsimp [A]; ring
  have ha1 : bilinPair (ag2Alpha ω 1) z = -3 * w2 / 2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Alpha_one_zero, ag2Alpha_one_one, hz0]
    dsimp [w2, A]; ring
  have ha2 : bilinPair (ag2Alpha ω 2) z = 3 * w2 / 2 + A / 2 := by
    rw [bilinPair_def, Fin.sum_univ_two, ag2Alpha_two_zero, ag2Alpha_two_one, hz0]
    dsimp [w2, A]; ring
  simp only [T₁, T₂, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bilinPair_ag2Beta_self, hb0, hb1, hb2, ha0, ha1, ha2]
  change _ = (0 : ℂ)
  ring

private lemma bilinPair_two_smul_coroot_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ twoG2Shifts ω) :
    ∃ b : ℤ, bilinPair τ (coroot ((2 : ℂ) • ag2Beta ω 0)) = (b : ℂ) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
  rcases mem_g2Roots.mp hu with huL | huS
  · rcases mem_g2LongRoots.mp huL with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨0, by simp⟩
    · exact ⟨-3, by
        rw [bilinPair_ag2Alpha_one_ag2Beta_zero]; field_simp [hsq]; push_cast; ring⟩
    · exact ⟨3, by
        rw [bilinPair_ag2Alpha_two_ag2Beta_zero]; field_simp [hsq]; push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · exact ⟨3, by
        rw [bilinPair_neg_left, bilinPair_ag2Alpha_one_ag2Beta_zero]
        field_simp [hsq]; push_cast; ring⟩
    · exact ⟨-3, by
        rw [bilinPair_neg_left, bilinPair_ag2Alpha_two_ag2Beta_zero]
        field_simp [hsq]; push_cast; ring⟩
  · rcases mem_g2ShortRoots.mp huS with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨2, by rw [bilinPair_ag2Beta_self]; field_simp [hsq]; norm_num⟩
    · exact ⟨1, by
        rw [bilinPair_comm, bilinPair_ag2Beta_zero_one]; field_simp [hsq]; norm_num⟩
    · exact ⟨-1, by
        rw [bilinPair_comm, bilinPair_ag2Beta_zero_two]; field_simp [hsq]; push_cast; ring⟩
    · exact ⟨-2, by
        rw [bilinPair_neg_left, bilinPair_ag2Beta_self]; field_simp [hsq]; push_cast; ring⟩
    · exact ⟨-1, by
        rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one]
        field_simp [hsq]; push_cast; ring⟩
    · exact ⟨1, by
        rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 2), bilinPair_ag2Beta_zero_two]
        field_simp [hsq]; norm_num⟩

private lemma bilinPair_two_smul_coroot_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ twoG2Shifts ω) :
    ∃ b : ℤ, bilinPair τ (coroot ((2 : ℂ) • ag2Alpha ω 0)) = (b : ℂ) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]
  rcases mem_g2Roots.mp hu with huL | huS
  · rcases mem_g2LongRoots.mp huL with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨2, by rw [bilinPair_ag2Alpha_self]; field_simp [hsq]; norm_num⟩
    · exact ⟨1, by
        rw [bilinPair_comm, bilinPair_ag2Alpha_zero_one]; field_simp [hsq]; norm_num⟩
    · exact ⟨1, by
        rw [bilinPair_comm, bilinPair_ag2Alpha_zero_two]; field_simp [hsq]; norm_num⟩
    · exact ⟨-2, by
        rw [bilinPair_neg_left, bilinPair_ag2Alpha_self]; field_simp [hsq]; push_cast; ring⟩
    · exact ⟨-1, by
        rw [bilinPair_neg_left, bilinPair_comm (ag2Alpha ω 1), bilinPair_ag2Alpha_zero_one]
        field_simp [hsq]; push_cast; ring⟩
    · exact ⟨-1, by
        rw [bilinPair_neg_left, bilinPair_comm (ag2Alpha ω 2), bilinPair_ag2Alpha_zero_two]
        field_simp [hsq]; push_cast; ring⟩
  · rcases mem_g2ShortRoots.mp huS with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by
        rw [bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one]; field_simp [hsq]; norm_num⟩
    · exact ⟨1, by
        rw [bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_two]; field_simp [hsq]; norm_num⟩
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by
        rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 1),
          bilinPair_ag2Alpha_zero_ag2Beta_one]
        field_simp [hsq]; push_cast; ring⟩
    · exact ⟨-1, by
        rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 2),
          bilinPair_ag2Alpha_zero_ag2Beta_two]
        field_simp [hsq]; push_cast; ring⟩

private lemma bilinPair_orthoReflect_sub_smul_sq {n : ℕ} {α u : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) (z : ℂ) :
    bilinPair (orthoReflect α u - z • α) (orthoReflect α u - z • α) =
      bilinPair u u + 2 * z * bilinPair u α + z ^ 2 * bilinPair α α := by
  rw [bilinPair_sub_left, bilinPair_sub_right, bilinPair_sub_right,
    bilinPair_orthoReflect hα, bilinPair_smul_left, bilinPair_smul_right,
    bilinPair_smul_left, bilinPair_smul_right, bilinPair_comm (orthoReflect α u) α,
    bilinPair_orthoReflect_self_left hα, bilinPair_comm α u]
  ring

/-- Residue cancellation along the hyperplanes $\langle \beta_1, z \rangle = r \beta_1^2$ for all
real `r > 0`. -/
theorem satisfiesResidueCondAt_ag2FirstCoeff_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    SatisfiesResidueCondAt (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2FirstCoeff ω m) (ag2Beta ω 0) (r : ℂ) := by
  intro τ hτ hmem hlam_ne
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hβ_ni := bilinPair_ag2Beta_self_ne_zero hω 0
  have hα_ni := bilinPair_ag2Alpha_self_ne_zero hω 0
  let sα := orthoReflectEquiv (ag2Alpha ω 0) hα_ni
  have hsα_mem : sα ∈ weylGroup (ag2Config ω hω m hm) :=
    orthoReflectEquiv_mem_weylGroup_of_mem_posRoots (by
      rw [ag2Config_posRoots]
      exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
        (Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩)))))
  have hsα_β0 : sα (ag2Beta ω 0) = ag2Beta ω 0 := orthoReflect_ag2Alpha_zero_ag2Beta_zero ω
  have hsα_abs : absRoot (ag2Config ω hω m hm) (sα (ag2Beta ω 0)) = ag2Beta ω 0 := by
    rw [hsα_β0]
    exact absRoot_of_mem_posRoots (by
      rw [ag2Config_posRoots]
      exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
        (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩)))))
  have hsα_sgn : rootSign (ag2Config ω hω m hm) (sα (ag2Beta ω 0)) = 1 := by
    rw [hsα_β0]
    exact rootSign_of_mem_posRoots (by
      rw [ag2Config_posRoots]
      exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
        (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩)))))
  have htwo_mem : ∀ u ∈ g2Roots ω, (2 : ℂ) • u ∈ twoG2Shifts ω := fun u hu ↦
    mem_twoG2Shifts.mpr ⟨u, hu, rfl⟩
  have hβ1_mem : (2 : ℂ) • ag2Beta ω 1 ∈ twoG2Shifts ω :=
    htwo_mem _ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)))
  have hnegβ1_mem : -((2 : ℂ) • ag2Beta ω 1) ∈ twoG2Shifts ω := by
    simpa [smul_neg] using htwo_mem _
      (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩)))
  have hα1_mem : (2 : ℂ) • ag2Alpha ω 1 ∈ twoG2Shifts ω :=
    htwo_mem _ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩)))
  have hnegα2_mem : -((2 : ℂ) • ag2Alpha ω 2) ∈ twoG2Shifts ω := by
    simpa [smul_neg] using htwo_mem _
      (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨2, Or.inr rfl⟩)))
  have hp_negβ1 : partnerShift (ag2Beta ω 0) (-((2 : ℂ) • ag2Beta ω 1)) 2 =
      -((2 : ℂ) • ag2Alpha ω 2) := by
    rw [partnerShift_def, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Beta_zero_ag2Beta_one hω]
    ext k; fin_cases k <;> simp; ring
  have hp_β1 : partnerShift (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 1) 1 = (2 : ℂ) • ag2Alpha ω 1 := by
    rw [partnerShift_def, orthoReflect_smul, orthoReflect_ag2Beta_zero_ag2Beta_one hω]
    ext k; fin_cases k <;> simp; ring
  have hsα_negβ1 : sα (-((2 : ℂ) • ag2Beta ω 1)) = (2 : ℂ) • ag2Beta ω 2 := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Alpha_zero_ag2Beta_one hω, smul_neg, neg_neg]
  have hsα_negα2 : sα (-((2 : ℂ) • ag2Alpha ω 2)) = (2 : ℂ) • ag2Alpha ω 1 := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Alpha_zero_ag2Alpha_two hω, smul_neg, neg_neg]
  have hsα_β1 : sα ((2 : ℂ) • ag2Beta ω 1) = -((2 : ℂ) • ag2Beta ω 2) := by
    rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Alpha_zero_ag2Beta_one hω,
      smul_neg]
  have hsα_α1 : sα ((2 : ℂ) • ag2Alpha ω 1) = -((2 : ℂ) • ag2Alpha ω 2) := by
    rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Alpha_zero_ag2Alpha_one hω,
      smul_neg]
  have hQ_eq : ∀ (u : Fin 2 → ℂ) (k : ℕ) (b : ℤ),
      bilinPair u u = (k : ℂ) * ω ^ 2 →
      2 * bilinPair u (ag2Beta ω 0) = (b : ℂ) * ω ^ 2 →
      ∀ z : ℤ,
        bilinPair ((1 / 2 : ℂ) • orthoReflect (ag2Beta ω 0) ((2 : ℂ) • u) - (z : ℂ) • ag2Beta ω 0)
          ((1 / 2 : ℂ) • orthoReflect (ag2Beta ω 0) ((2 : ℂ) • u) - (z : ℂ) • ag2Beta ω 0) =
          (((k : ℤ) + b * z + z ^ 2 : ℤ) : ℂ) * ω ^ 2 := fun u k b huu hub z ↦ by
    rw [orthoReflect_smul, half_smul_two_smul, bilinPair_orthoReflect_sub_smul_sq hβ_ni,
      huu, bilinPair_ag2Beta_self]
    have hmul : 2 * (z : ℂ) * bilinPair u (ag2Beta ω 0) = (z : ℂ) * ((b : ℂ) * ω ^ 2) := by
      calc 2 * (z : ℂ) * bilinPair u (ag2Beta ω 0)
          = (z : ℂ) * (2 * bilinPair u (ag2Beta ω 0)) := by ring
        _ = (z : ℂ) * ((b : ℂ) * ω ^ 2) := by rw [hub]
    rw [hmul]; push_cast; ring
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rcases mem_g2Roots.mp hu with huL | huS
  · rcases mem_g2LongRoots.mp huL with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hmem hlam_ne ⊢
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 0) (Q := fun z ↦ 3 + z ^ 2)
        (by simp [bilinPair_coroot_two_smul])
        (fun z ↦ by simpa using hQ_eq _ 3 0 (bilinPair_ag2Alpha_self ω 0) (by simp) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, hr_eq, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -3) (Q := fun z ↦ 3 - 3 * z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left,
              bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (ag2Alpha ω 1) 3 (-3) (bilinPair_ag2Alpha_self ω 1)
            (by rw [bilinPair_ag2Alpha_one_ag2Beta_zero]; push_cast; ring) z)
      have hz12 : z = 1 ∨ z = 2 := by
        have hlt : z < 4 := by rcases hQ with h | h <;> nlinarith
        have hne3 : z ≠ 3 := by omega
        rcases hQ with h | h <;> omega
      rcases hz12 with rfl | rfl
      · rw [hr_eq]; simp only [Int.cast_one]
        have hp_α1 : partnerShift (ag2Beta ω 0) ((2 : ℂ) • ag2Alpha ω 1) 1 =
            (2 : ℂ) • ag2Beta ω 1 := by
          simpa [hp_β1] using partnerShift_partnerShift hβ_ni ((2 : ℂ) • ag2Beta ω 1) 1
        rw [hp_α1, add_comm]
        exact hyperplaneResidue_two_smul_ag2Beta_one_add_ag2Alpha_one hω m hm
      · rw [hr_eq]; simp only [Int.cast_ofNat]
        have hp_α1 : partnerShift (ag2Beta ω 0) ((2 : ℂ) • ag2Alpha ω 1) 2 =
            (2 : ℂ) • ag2Beta ω 2 := by
          have hp := partnerShift_weylGroup hsα_mem (ag2Beta ω 0)
            (-((2 : ℂ) • ag2Beta ω 1)) 2
          rw [hsα_abs, hsα_sgn, one_mul, hsα_negβ1, hp_negβ1, hsα_negα2] at hp
          simpa [hp] using partnerShift_partnerShift hβ_ni ((2 : ℂ) • ag2Beta ω 2) 2
        rw [hp_α1, add_comm]
        have hres := hyperplaneResidue_add_weylGroup_eq_zero
          (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hsα_mem (ag2Beta ω 0) 2
          hnegβ1_mem hnegα2_mem
          (hyperplaneResidue_neg_two_smul_ag2Beta_one_add_ag2Alpha_two hω m hm)
        simpa [hsα_abs, hsα_sgn, hsα_negβ1, hsα_negα2] using hres
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 3) (Q := fun z ↦ 3 + 3 * z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left,
              bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Alpha ω 2) 3 3 (bilinPair_ag2Alpha_self ω 2)
            (by rw [bilinPair_ag2Alpha_two_ag2Beta_zero]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 0) (Q := fun z ↦ 3 + z ^ 2)
        (by simp [bilinPair_coroot_two_smul])
        (fun z ↦ by simpa using hQ_eq (-ag2Alpha ω 0) 3 0 (by simp) (by simp) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 3) (Q := fun z ↦ 3 + 3 * z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (-ag2Alpha ω 1) 3 3 (by simp)
            (by rw [bilinPair_neg_left, bilinPair_ag2Alpha_one_ag2Beta_zero]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, hr_eq, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -3) (Q := fun z ↦ 3 - 3 * z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Alpha ω 2) 3 (-3) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_ag2Alpha_two_ag2Beta_zero]; push_cast; ring) z)
      have hz12 : z = 1 ∨ z = 2 := by
        have hlt : z < 4 := by rcases hQ with h | h <;> nlinarith
        rcases hQ with h | h <;> omega
      rcases hz12 with rfl | rfl
      · rw [hr_eq]; simp only [Int.cast_one]
        have hp_negα2 : partnerShift (ag2Beta ω 0) (-((2 : ℂ) • ag2Alpha ω 2)) 1 =
            -((2 : ℂ) • ag2Beta ω 2) := by
          have hp := partnerShift_weylGroup hsα_mem (ag2Beta ω 0)
            ((2 : ℂ) • ag2Beta ω 1) 1
          rw [hsα_abs, hsα_sgn, one_mul, hsα_β1, hp_β1, hsα_α1] at hp
          simpa [hp] using partnerShift_partnerShift hβ_ni (-((2 : ℂ) • ag2Beta ω 2)) 1
        rw [smul_neg, hp_negα2, add_comm]
        have hres := hyperplaneResidue_add_weylGroup_eq_zero
          (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hsα_mem (ag2Beta ω 0) 1
          hβ1_mem hα1_mem (hyperplaneResidue_two_smul_ag2Beta_one_add_ag2Alpha_one hω m hm)
        simpa [hsα_abs, hsα_sgn, hsα_β1, hsα_α1] using hres
      · rw [hr_eq]; simp only [Int.cast_ofNat]
        have hp_negα2 : partnerShift (ag2Beta ω 0) (-((2 : ℂ) • ag2Alpha ω 2)) 2 =
            -((2 : ℂ) • ag2Beta ω 1) := by
          simpa [hp_negβ1] using partnerShift_partnerShift hβ_ni (-((2 : ℂ) • ag2Beta ω 1)) 2
        rw [smul_neg, hp_negα2, add_comm]
        exact hyperplaneResidue_neg_two_smul_ag2Beta_one_add_ag2Alpha_two hω m hm
  · rcases mem_g2ShortRoots.mp huS with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hmem hlam_ne ⊢
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 2) (Q := fun z ↦ 1 + 2 * z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Beta ω 0) 1 2 (by simp)
            (by rw [bilinPair_ag2Beta_self]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, hr_eq, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 1) (Q := fun z ↦ 1 + z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
              bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Beta ω 1) 1 1 (by simp)
            (by rw [bilinPair_comm, bilinPair_ag2Beta_zero_one]; push_cast; ring) z)
      have hz1_eq : z = 1 := by rcases hQ with h | h <;> nlinarith
      subst hz1_eq
      rw [hr_eq]; simp only [Int.cast_one, hp_β1]
      exact hyperplaneResidue_two_smul_ag2Beta_one_add_ag2Alpha_one hω m hm
    · obtain ⟨z, hz1, hr_eq, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -1) (Q := fun z ↦ 1 - z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
              bilinPair_ag2Beta_zero_two, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (ag2Beta ω 2) 1 (-1) (by simp)
            (by rw [bilinPair_comm, bilinPair_ag2Beta_zero_two]; push_cast; ring) z)
      have hz2_eq : z = 2 := by
        have hlt : z < 3 := by rcases hQ with h | h <;> nlinarith
        rcases hQ with h | h <;> omega
      subst hz2_eq
      rw [hr_eq]; simp only [Int.cast_ofNat]
      have hp_β2 : partnerShift (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 2) 2 =
          (2 : ℂ) • ag2Alpha ω 1 := by
        have hp := partnerShift_weylGroup hsα_mem (ag2Beta ω 0) (-((2 : ℂ) • ag2Beta ω 1)) 2
        simpa [hsα_abs, hsα_sgn, hsα_negβ1, hp_negβ1, hsα_negα2] using hp
      rw [hp_β2]
      have hres := hyperplaneResidue_add_weylGroup_eq_zero
        (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hsα_mem (ag2Beta ω 0) 2
        hnegβ1_mem hnegα2_mem (hyperplaneResidue_neg_two_smul_ag2Beta_one_add_ag2Alpha_two hω m hm)
      simpa [hsα_abs, hsα_sgn, hsα_negβ1, hsα_negα2] using hres
    · obtain ⟨z, hz1, _, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -2) (Q := fun z ↦ 1 - 2 * z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Beta ω 0) 1 (-2) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_ag2Beta_self]; push_cast; ring) z)
      have hlt : z < 3 := by rcases hQ with h | h <;> nlinarith
      interval_cases z
      · norm_num at hQ
      · norm_num at hzb
    · obtain ⟨z, hz1, hr_eq, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -1) (Q := fun z ↦ 1 - z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Beta ω 1) 1 (-1) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 1),
              bilinPair_ag2Beta_zero_one]; push_cast; ring) z)
      have hz2_eq : z = 2 := by
        have hlt : z < 3 := by rcases hQ with h | h <;> nlinarith
        rcases hQ with h | h <;> omega
      subst hz2_eq
      rw [hr_eq]; simp only [Int.cast_ofNat, smul_neg, hp_negβ1]
      exact hyperplaneResidue_neg_two_smul_ag2Beta_one_add_ag2Alpha_two hω m hm
    · obtain ⟨z, hz1, hr_eq, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 1) (Q := fun z ↦ 1 + z + z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_comm (ag2Beta ω 2), bilinPair_ag2Beta_zero_two, bilinPair_ag2Beta_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (-ag2Beta ω 2) 1 1 (by simp)
            (by rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 2),
              bilinPair_ag2Beta_zero_two]; push_cast; ring) z)
      have hz1_eq : z = 1 := by rcases hQ with h | h <;> nlinarith
      subst hz1_eq
      rw [hr_eq]; simp only [Int.cast_one]
      have hp_negβ2 : partnerShift (ag2Beta ω 0) ((2 : ℂ) • (-ag2Beta ω 2)) 1 =
          -((2 : ℂ) • ag2Alpha ω 2) := by
        have hp := partnerShift_weylGroup hsα_mem (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 1) 1
        simpa [hsα_abs, hsα_sgn, hsα_β1, hp_β1, hsα_α1, smul_neg] using hp
      rw [hp_negβ2]
      have hres := hyperplaneResidue_add_weylGroup_eq_zero
        (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hsα_mem (ag2Beta ω 0) 1
        hβ1_mem hα1_mem (hyperplaneResidue_two_smul_ag2Beta_one_add_ag2Alpha_one hω m hm)
      simpa [hsα_abs, hsα_sgn, hsα_β1, hsα_α1] using hres

/-- Residue cancellation along the hyperplanes $\langle \alpha_1, z \rangle = r \alpha_1^2$ for
all real `r > 0` (vacuously holds since no positive-real pole has $\lambda \neq 0$). -/
theorem satisfiesResidueCondAt_ag2FirstCoeff_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    SatisfiesResidueCondAt (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2FirstCoeff ω m) (ag2Alpha ω 0) (r : ℂ) := by
  intro τ hτ hmem hlam_ne
  exfalso
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hα_ni := bilinPair_ag2Alpha_self_ne_zero hω 0
  have hQ_eq : ∀ (u : Fin 2 → ℂ) (k : ℕ) (b : ℤ),
      bilinPair u u = (k : ℂ) * ω ^ 2 →
      2 * bilinPair u (ag2Alpha ω 0) = (3 : ℂ) * (b : ℂ) * ω ^ 2 →
      ∀ z : ℤ,
        bilinPair ((1 / 2 : ℂ) • orthoReflect (ag2Alpha ω 0) ((2 : ℂ) • u) -
            (z : ℂ) • ag2Alpha ω 0)
          ((1 / 2 : ℂ) • orthoReflect (ag2Alpha ω 0) ((2 : ℂ) • u) -
            (z : ℂ) • ag2Alpha ω 0) =
          (((k : ℤ) + 3 * b * z + 3 * z ^ 2 : ℤ) : ℂ) * ω ^ 2 := fun u k b huu hub z ↦ by
    rw [orthoReflect_smul, half_smul_two_smul, bilinPair_orthoReflect_sub_smul_sq hα_ni,
      huu, bilinPair_ag2Alpha_self]
    have hmul :
        2 * (z : ℂ) * bilinPair u (ag2Alpha ω 0) = (z : ℂ) * ((3 : ℂ) * (b : ℂ) * ω ^ 2) := by
      calc 2 * (z : ℂ) * bilinPair u (ag2Alpha ω 0)
          = (z : ℂ) * (2 * bilinPair u (ag2Alpha ω 0)) := by ring
        _ = (z : ℂ) * ((3 : ℂ) * (b : ℂ) * ω ^ 2) := by rw [hub]
    rw [hmul]; push_cast; ring
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rcases mem_g2Roots.mp hu with huL | huS
  · rcases mem_g2LongRoots.mp huL with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hmem hlam_ne ⊢
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 2) (Q := fun z ↦ 3 + 6 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Alpha ω 0) 3 2 (bilinPair_ag2Alpha_self ω 0)
            (by rw [bilinPair_ag2Alpha_self]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 1) (Q := fun z ↦ 3 + 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
              bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Alpha ω 1) 3 1 (bilinPair_ag2Alpha_self ω 1)
            (by rw [bilinPair_comm, bilinPair_ag2Alpha_zero_one]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 1) (Q := fun z ↦ 3 + 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
              bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Alpha ω 2) 3 1 (bilinPair_ag2Alpha_self ω 2)
            (by rw [bilinPair_comm, bilinPair_ag2Alpha_zero_two]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -2) (Q := fun z ↦ 3 - 6 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Alpha ω 0) 3 (-2) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_ag2Alpha_self]; push_cast; ring) z)
      have hlt : z < 3 := by rcases hQ with h | h <;> nlinarith
      interval_cases z
      · norm_num at hQ
      · norm_num at hzb
    · obtain ⟨z, hz1, _, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -1) (Q := fun z ↦ 3 - 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_comm (ag2Alpha ω 1), bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Alpha ω 1) 3 (-1) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_comm (ag2Alpha ω 1),
              bilinPair_ag2Alpha_zero_one]; push_cast; ring) z)
      have hlt : z < 2 := by rcases hQ with h | h <;> nlinarith
      obtain rfl : z = 1 := by omega
      norm_num at hzb
    · obtain ⟨z, hz1, _, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -1) (Q := fun z ↦ 3 - 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_comm (ag2Alpha ω 2), bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Alpha ω 2) 3 (-1) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_comm (ag2Alpha ω 2),
              bilinPair_ag2Alpha_zero_two]; push_cast; ring) z)
      have hlt : z < 2 := by rcases hQ with h | h <;> nlinarith
      obtain rfl : z = 1 := by omega
      norm_num at hzb
  · rcases mem_g2ShortRoots.mp huS with ⟨i, rfl | rfl⟩ <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hmem hlam_ne ⊢
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 0) (Q := fun z ↦ 1 + 3 * z ^ 2)
        (by simp [bilinPair_coroot_two_smul])
        (fun z ↦ by simpa using hQ_eq (ag2Beta ω 0) 1 0 (by simp) (by simp) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 1) (Q := fun z ↦ 1 + 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
              bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Beta ω 1) 1 1 (by simp)
            (by rw [bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 1) (Q := fun z ↦ 1 + 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
              bilinPair_ag2Alpha_zero_ag2Beta_two, bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa using hQ_eq (ag2Beta ω 2) 1 1 (by simp)
            (by rw [bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_two]; push_cast; ring) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, _, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := 0) (Q := fun z ↦ 1 + 3 * z ^ 2)
        (by simp [bilinPair_coroot_two_smul])
        (fun z ↦ by simpa using hQ_eq (-ag2Beta ω 0) 1 0 (by simp) (by simp) z)
      rcases hQ with h | h <;> nlinarith
    · obtain ⟨z, hz1, _, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -1) (Q := fun z ↦ 1 - 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_zero_ag2Beta_one,
              bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Beta ω 1) 1 (-1) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 1),
              bilinPair_ag2Alpha_zero_ag2Beta_one]; push_cast; ring) z)
      have hlt : z < 2 := by rcases hQ with h | h <;> nlinarith
      obtain rfl : z = 1 := by omega
      norm_num at hzb
    · obtain ⟨z, hz1, _, hzb, hQ⟩ := int_quad_of_inSingularitySet_pos hω hm hr hmem hlam_ne
        (b := -1) (Q := fun z ↦ 1 - 3 * z + 3 * z ^ 2)
        (by rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
              bilinPair_comm (ag2Beta ω 2), bilinPair_ag2Alpha_zero_ag2Beta_two,
              bilinPair_ag2Alpha_self]
            field_simp [hsq]; push_cast; ring)
        (fun z ↦ by
          simpa [sub_eq_add_neg] using hQ_eq (-ag2Beta ω 2) 1 (-1) (by simp)
            (by rw [bilinPair_neg_left, bilinPair_comm (ag2Beta ω 2),
              bilinPair_ag2Alpha_zero_ag2Beta_two]; push_cast; ring) z)
      have hlt : z < 2 := by rcases hQ with h | h <;> nlinarith
      obtain rfl : z = 1 := by omega
      norm_num at hzb

/-- Global residue cancellation for `ag2FirstCoeff ω m` on all hyperplanes
$\langle \alpha, z \rangle = c \alpha^2$ (`α ∈ (ag2Config ω hω m hm).reducedPosRoots`,
`c : ℂ`). -/
theorem satisfiesResidueCondAt_ag2FirstCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {α : Fin 2 → ℂ} (hα : α ∈ (ag2Config ω hω m hm).reducedPosRoots) (c : ℂ) :
    SatisfiesResidueCondAt (ag2Config ω hω m hm) (twoG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2FirstCoeff ω m) α c := by
  have hα_pos : α ∈ (ag2Config ω hω m hm).posRoots :=
    (ag2Config ω hω m hm).reducedPosRoots_subset_posRoots hα
  rw [ag2Config_reducedPosRoots, mem_g2PosRoots] at hα
  rcases hα with hL | hS
  · have hα_red0 : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots := by
      rw [ag2Config_reducedPosRoots]
      exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩))
    obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hL
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Alpha_zero hω m hm
      (mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩)
    have hres := satisfiesResidueCondAt_orbit_of_pos_real
      (isWeylInvariantConfig_ag2Config hω m hm) (isWeylInvariantShifts_twoG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSingularityCond_ag2FirstCoeff hω m hm)
      (satisfiesSymmetryCond_ag2FirstCoeff hω m hm)
      hα_red0
      (fun τ hτ ↦ by
        obtain ⟨b, hb⟩ := bilinPair_two_smul_coroot_ag2Alpha_zero hω hτ
        rw [hb, Complex.intCast_im])
      (fun r hr ↦ satisfiesResidueCondAt_ag2FirstCoeff_ag2Alpha_zero hω m hm hr) hw c
    rwa [hw_eq, absRoot_of_mem_posRoots hα_pos] at hres
  · have hβ_red0 : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots := by
      rw [ag2Config_reducedPosRoots]
      exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩))
    obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hS
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Beta_zero hω m hm
      (mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩)
    have hres := satisfiesResidueCondAt_orbit_of_pos_real
      (isWeylInvariantConfig_ag2Config hω m hm) (isWeylInvariantShifts_twoG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSingularityCond_ag2FirstCoeff hω m hm)
      (satisfiesSymmetryCond_ag2FirstCoeff hω m hm)
      hβ_red0
      (fun τ hτ ↦ by
        obtain ⟨b, hb⟩ := bilinPair_two_smul_coroot_ag2Beta_zero hω hτ
        rw [hb, Complex.intCast_im])
      (fun r hr ↦ satisfiesResidueCondAt_ag2FirstCoeff_ag2Beta_zero hω m hm hr) hw c
    rwa [hw_eq, absRoot_of_mem_posRoots hα_pos] at hres

end ResidueCancellation

end Papers.arxiv_2204_03677
