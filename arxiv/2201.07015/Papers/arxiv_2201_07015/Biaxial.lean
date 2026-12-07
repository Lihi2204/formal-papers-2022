/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Geometry.Riemannian.EllipsoidPerturbation
public import Papers.arxiv_2201_07015.Curvature

/-!
# Spectral Perturbation and Eigenvalue Comparison for Biaxial Ellipsoids

Formalization of Section 3.1 of Anandateertha Mangasuli and Aditya Tiwari,
*On the eigenvalues of the Laplacian on ellipsoids obtained as perturbation of unit sphere*:

1. **Biaxial perturbation spectrum (Theorem 3.1, Remark 1, Eq. (9))**:
   `perturb_biaxial_spectrum`, together with `counterexample_perturb_cutoff`,
   `counterexample_perturb_cutoff_strict`, and `counterexample_perturb_multiplicity_eq` disproving
   the naive `[0, L(L + 1)]` cutoff and `α = β` multiplicity claim.
2. **Biaxial first-order shifts and comparisons (Lemmas 3.1.1 and 3.1.2)**:
   `biaxialShift_symm_eq`, `eaab_firstOrder_nonneg`, `eaab_laplaceEigenvalue_ge_sphere`,
   `eabb_firstOrder_nonneg`, and `eabb_laplaceEigenvalue_ge_sphere`.

## Main declarations

* `Papers.arxiv_2201_07015.perturb_biaxial_spectrum`,
  `Papers.arxiv_2201_07015.counterexample_perturb_cutoff`,
  `Papers.arxiv_2201_07015.counterexample_perturb_cutoff_strict`,
  `Papers.arxiv_2201_07015.counterexample_perturb_multiplicity_eq`.
* `Papers.arxiv_2201_07015.biaxialShift_symm_eq`,
  `Papers.arxiv_2201_07015.eaab_firstOrder_nonneg`,
  `Papers.arxiv_2201_07015.eaab_laplaceEigenvalue_ge_sphere`,
  `Papers.arxiv_2201_07015.eabb_firstOrder_nonneg`,
  `Papers.arxiv_2201_07015.eabb_laplaceEigenvalue_ge_sphere`.

## Source correspondence

Corresponds to Section 3.1 of `main.tex` (`main.tex:136-177`):
* Theorem 3.1 (`main.tex:138-148`): `perturb_biaxial_spectrum`.
* Remark 1 and Eq. (9) (`main.tex:150-155`, `173`): `biaxialShift_symm_eq`.
* Lemma 3.1.1 (`main.tex:157-165`): `eaab_firstOrder_nonneg`,
  `eaab_laplaceEigenvalue_ge_sphere`.
* Lemma 3.1.2 (`main.tex:167-177`): `eabb_firstOrder_nonneg`,
  `eabb_laplaceEigenvalue_ge_sphere`.

## Formalization Notes

* Theorem 3.1 (`main.tex:138-148`) intersects `spec(-Δ_{g_ε})` with
  `[0, L(L + 1)]`, dropping upward-perturbed `l = L` eigenvalues both at `α = β = -1`
  (`λ₁(E_{1-ε,1-ε,1-ε}) = 2 (1 - ε)⁻¹ ^ 2 > 2`, `counterexample_perturb_cutoff`) and for
  strictly biaxial `(α, β) = (-2, -3)` (`counterexample_perturb_cutoff_strict`), and asserts the
  `(2, 1)` multiplicity split without `α ≠ β`, which fails at `α = β = -1` where the `l = 1`
  eigenspace has multiplicity `3` (`counterexample_perturb_multiplicity_eq`).
* The proofs of Lemma 3.1.1 (`main.tex:161`) and Lemma 3.1.2 (`main.tex:171`) swap
  references to Eq. (6) and Eq. (7), and `main.tex:171` writes `0 > α > β`, omitting
  `α = 0 > β`; the lemma statements themselves remain valid in full generality
  (`eaab_firstOrder_nonneg`, `eabb_firstOrder_nonneg`, `eabb_laplaceEigenvalue_ge_sphere`).
-/

public section

noncomputable section

open Manifold Metric Set TauCeti TauCeti.Manifold
open scoped Manifold

namespace Papers.arxiv_2201_07015

/-! ### 1. Biaxial Analytic Perturbation Spectrum and Errata Witnesses -/

section BiaxialPerturbation

/-- **Biaxial eigenvalue perturbation (sharp band form)**:
for `L : ℕ` and `α, β : ℝ`, there exist `ε₀ > 0` and `C > 0` such that for all `0 < ε < ε₀`,
`1 + α ε, 1 + β ε > 0`, the variational eigenvalues `λ_{l² + j}(E_{1+αε, 1+αε, 1+βε})` for
`l ≤ L` agree with `l(l + 1) + biaxialShift α β l m * ε` up to `C ε²`, and when `α ≠ β` the
band `{i | i < (L + 1)²}` equals `{i | λ_i ≤ L(L + 1) + C ε + C ε²}` with each `(l, |m|)` level
having exact multiplicity `1` (`m = 0`) or `2` (`m ≠ 0`). -/
theorem perturb_biaxial_spectrum (L : ℕ) (α β : ℝ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε),
        ∃ σ : (l : ℕ) → Equiv.Perm (Fin (2 * l + 1)),
          (∀ l ≤ L, ∀ j : Fin (2 * l + 1),
            let m : ℤ := ((σ l j : ℕ) : ℤ) - (l : ℤ)
            |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.1) -
              ((l : ℝ) * ((l : ℝ) + 1) + biaxialShift α β l m * ε)| ≤ C * ε ^ 2) ∧
          (α ≠ β →
            (∀ i : ℕ,
              i < (L + 1) ^ 2 ↔
                laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i ≤
                  (L : ℝ) * ((L : ℝ) + 1) + C * ε + C * ε ^ 2) ∧
            ∀ l ≤ L, ∀ j : Fin (2 * l + 1),
              let m : ℤ := ((σ l j : ℕ) : ℤ) - (l : ℤ)
              ((Finset.range ((L + 1) ^ 2)).filter fun i ↦
                laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i =
                  laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.1)).card =
                if m = 0 then 1 else 2) := by
  obtain ⟨ε₀, hε₀, C, hC, hek⟩ := ek_biaxial_ellipsoid_perturbation L α β
  refine ⟨ε₀, hε₀, C, hC, fun ε hε hlt ↦ ?_⟩
  obtain ⟨haxes, hev⟩ := hek ε hε hlt
  refine ⟨haxes, fun hA hB ↦ ?_⟩
  obtain ⟨σ, happrox, hsplit⟩ := hev hA hB
  refine ⟨σ, happrox, fun hne ↦ ?_⟩
  obtain ⟨hlo, hhi, hmult⟩ := hsplit hne
  refine ⟨fun i ↦ ?_, fun l hlL j ↦ ?_⟩
  · constructor
    · intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have h0 := hhi 0 (Nat.zero_le L) ⟨0, by omega⟩
        simpa using h0
      · set l : ℕ := Nat.sqrt i
        have hl_sq : l ^ 2 ≤ i := by simpa [sq] using Nat.sqrt_le i
        have hi_lt_succ : i < (l + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt i
        have hsq : (l + 1) ^ 2 = l ^ 2 + (2 * l + 1) := by ring
        have hlL : l ≤ L := by
          by_contra hnot
          have h1 : L + 1 ≤ l := Nat.lt_of_not_ge hnot
          have h2 : (L + 1) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left h1 2
          exact absurd (h2.trans_lt (hl_sq.trans_lt hi)) (lt_irrefl _)
        have hj_lt : i - l ^ 2 < 2 * l + 1 := by omega
        have hij : l ^ 2 + (i - l ^ 2) = i := Nat.add_sub_cancel' hl_sq
        simpa [hij] using hhi l hlL ⟨i - l ^ 2, hj_lt⟩
    · intro hle
      by_contra hnot
      exact absurd (hlo i (Nat.le_of_not_gt hnot)) (not_lt_of_ge hle)
  · dsimp only []
    set m : ℤ := ((σ l j : ℕ) : ℤ) - (l : ℤ)
    have hneg_lt : 2 * l - (σ l j : ℕ) < 2 * l + 1 := by omega
    let j_neg : Fin (2 * l + 1) := (σ l).symm ⟨2 * l - (σ l j : ℕ), hneg_lt⟩
    have hm_neg : (((σ l j_neg : ℕ) : ℤ) - (l : ℤ)) = -m := by
      have hval : (σ l j_neg : ℕ) = 2 * l - (σ l j : ℕ) := by simp [j_neg]
      have hle2l : (σ l j : ℕ) ≤ 2 * l := Nat.lt_succ_iff.mp (σ l j).2
      omega
    have hfilt :
        ((Finset.range ((L + 1) ^ 2)).filter fun i ↦
          laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i =
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.1)) =
          {l ^ 2 + j.1, l ^ 2 + j_neg.1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, heq⟩
        set l' : ℕ := Nat.sqrt i
        have hl'_sq : l' ^ 2 ≤ i := by simpa [sq] using Nat.sqrt_le i
        have hi_lt_succ : i < (l' + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt i
        have hsq' : (l' + 1) ^ 2 = l' ^ 2 + (2 * l' + 1) := by ring
        have hl'L : l' ≤ L := by
          by_contra hnot
          have h1 : L + 1 ≤ l' := Nat.lt_of_not_ge hnot
          have h2 : (L + 1) ^ 2 ≤ l' ^ 2 := Nat.pow_le_pow_left h1 2
          exact absurd (h2.trans_lt (hl'_sq.trans_lt hi)) (lt_irrefl _)
        have hj'_lt : i - l' ^ 2 < 2 * l' + 1 := by omega
        have hij' : l' ^ 2 + (i - l' ^ 2) = i := Nat.add_sub_cancel' hl'_sq
        let j' : Fin (2 * l' + 1) := ⟨i - l' ^ 2, hj'_lt⟩
        have heq' : laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l' ^ 2 + j'.1) =
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.1) := by
          simpa [j', hij'] using heq
        obtain ⟨rfl, habs⟩ := (hmult l' hl'L l hlL j' j).mp heq'
        rcases abs_eq_abs.mp habs with hm_eq | hm_eq
        · left
          have hs_eq : (σ l' j' : ℕ) = (σ l' j : ℕ) := by omega
          have hj_eq : j' = j := (σ l').injective (Fin.ext hs_eq)
          have hval := congrArg Fin.val hj_eq
          dsimp only [j'] at hval
          omega
        · right
          have hval_neg : (σ l' j_neg : ℕ) = 2 * l' - (σ l' j : ℕ) := by simp [j_neg]
          have hs_eq : (σ l' j' : ℕ) = (σ l' j_neg : ℕ) := by omega
          have hj_eq : j' = j_neg := (σ l').injective (Fin.ext hs_eq)
          have hval := congrArg Fin.val hj_eq
          dsimp only [j'] at hval
          omega
      · rintro (rfl | rfl)
        · have hj_sq : l ^ 2 + j.1 < (l + 1) ^ 2 := by
            have := j.2; nlinarith
          have hl_sq : (l + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          exact ⟨hj_sq.trans_le hl_sq, rfl⟩
        · have hj_sq : l ^ 2 + j_neg.1 < (l + 1) ^ 2 := by
            have := j_neg.2; nlinarith
          have hl_sq : (l + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          refine ⟨hj_sq.trans_le hl_sq, ?_⟩
          exact (hmult l hlL l hlL j_neg j).mpr ⟨rfl, by rw [hm_neg, abs_neg]⟩
    rw [hfilt]
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte]
      have hs_eq : σ l j_neg = σ l j := by
        apply Fin.ext
        have hval : (σ l j_neg : ℕ) = 2 * l - (σ l j : ℕ) := by simp [j_neg]
        omega
      have hj_eq : l ^ 2 + j_neg.1 = l ^ 2 + j.1 := by
        have := (σ l).injective hs_eq
        simp [this]
      rw [hj_eq, Finset.pair_eq_singleton, Finset.card_singleton]
    · simp only [hm0, ↓reduceIte]
      have hj_ne : l ^ 2 + j.1 ≠ l ^ 2 + j_neg.1 := by
        intro h
        have hv : j.1 = j_neg.1 := Nat.add_left_cancel h
        have hs := congrArg (σ l) (Fin.ext hv)
        have hval := congrArg Fin.val hs
        have hval_neg : (σ l j_neg : ℕ) = 2 * l - (σ l j : ℕ) := by simp [j_neg]
        omega
      exact Finset.card_pair hj_ne

/-- **Counterexample to the `[0, L(L + 1)]` biaxial spectral cutoff**:
at `L = 1` and `(α, β) = (-1, -1)`, for every `0 < ε < 1`, the upward-perturbed `l = 1`
eigenvalue `λ₁(E_{1-ε, 1-ε, 1-ε}) = 2 (1 - ε)⁻¹ ^ 2` lies strictly outside `[0, 2]`. -/
theorem counterexample_perturb_cutoff {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let hc : 0 < 1 + (-1 : ℝ) * ε := by linarith
    laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 1 ∉
      Set.Icc (0 : ℝ) ((1 : ℝ) * ((1 : ℝ) + 1)) := by
  intro hc hmem
  have hgt := (laplaceEigenvalue_ellipsoid_self_sub_multiplicity_witness hε₀ hε₁).2.2.2
  linarith [hmem.2]

/-- **Strict-biaxial counterexample to the `[0, L(L + 1)]` spectral cutoff**:
at `L = 1` and strictly biaxial `(α, β) = (-2, -3)` (`α ≠ β`), for every `0 < ε < 1 / 4`,
`K_{min} = (1 - 3 ε)² / (1 - 2 ε)⁴ > 1`, so the first positive eigenvalue
`λ₁(E_{1-2ε, 1-2ε, 1-3ε})` satisfies `λ₁ > 2` and lies outside `[0, 2]`. -/
theorem counterexample_perturb_cutoff_strict {ε : ℝ} (hε₀ : 0 < ε) (hε₄ : ε < 1 / 4) :
    let hA : 0 < 1 + (-2 : ℝ) * ε := by linarith
    let hB : 0 < 1 + (-3 : ℝ) * ε := by linarith
    laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) 1 ∉
      Set.Icc (0 : ℝ) ((1 : ℝ) * ((1 : ℝ) + 1)) := by
  intro hA hB hmem
  have hBA : 1 + (-3 : ℝ) * ε ≤ 1 + (-2 : ℝ) * ε := by linarith
  have hnum : (1 + (-2 : ℝ) * ε) ^ 2 < 1 + (-3 : ℝ) * ε := by
    have h4 : 0 < ε * (1 - 4 * ε) := mul_pos hε₀ (by linarith)
    linarith
  let k : ℝ := (1 + (-3 : ℝ) * ε) ^ 2 / (1 + (-2 : ℝ) * ε) ^ 4
  have hk_gt : 1 < k := by
    dsimp only [k]
    rw [one_lt_div (by positivity)]
    have hsq1 : ((1 + (-2 : ℝ) * ε) ^ 2) ^ 2 < (1 + (-3 : ℝ) * ε) ^ 2 := by nlinarith
    linarith
  have hK : ∀ p : Ellipsoid hA hA hB, k ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hA hB) p := by
    intro p
    have hbd := (gaussianCurvature_ellipsoid_bounds hA hA hB hBA le_rfl p).1
    have hkeq : (1 + (-3 : ℝ) * ε) ^ 2 / ((1 + (-2 : ℝ) * ε) ^ 2 * (1 + (-2 : ℝ) * ε) ^ 2) =
        k := by
      dsimp only [k]; ring
    linarith
  have hlam1 : 2 * k ≤ laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) 1 :=
    ellipsoid_laplaceEigenvalue_one_ge_of_curvature_ge hA hA hB k hK
  linarith [hmem.2]

/-- **Counterexample to the unguarded `(2, 1)` biaxial multiplicity split**:
when `α = β = -1` and `0 < ε < 1`, the first `l = 1` eigenvalue of `E_{1-ε, 1-ε, 1-ε}` has
multiplicity `3` (`λ₁ = λ₂ = λ₃`), rather than `1` or `2`. -/
theorem counterexample_perturb_multiplicity_eq {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let hc : 0 < 1 + (-1 : ℝ) * ε := by linarith
    ((Finset.range 4).filter fun i ↦
      laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) i =
        laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 1).card = 3 := by
  intro hc
  obtain ⟨h1, h2, h3, hgt⟩ := laplaceEigenvalue_ellipsoid_self_sub_multiplicity_witness hε₀ hε₁
  have h0_ne : laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 0 ≠
      laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 1 := by
    rw [laplaceEigenvalue_zero]
    linarith
  have hfilt : ((Finset.range 4).filter fun i ↦
      laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) i =
        laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 1) = {1, 2, 3} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, heq⟩
      interval_cases i
      · exact absurd heq h0_ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, h2.trans h1.symm⟩
      · exact ⟨by decide, h3.trans h1.symm⟩
  rw [hfilt]
  decide

end BiaxialPerturbation

/-! ### 2. Positivity of First-Order Biaxial Shifts -/

section BiaxialShiftPositivity

/-- Symmetric identity rewriting `biaxialShift β α l m` in terms of `δ = α - β`:
for every `l ≥ 1`, `biaxialShift β α l m` equals
`-2 α l(l + 1) + 2 (α - β) l(l + 1) * (2l² + 2l - 2 + 2m²) / ((2l + 3)(2l - 1))`. -/
theorem biaxialShift_symm_eq (α β : ℝ) {l : ℕ} (hl : 1 ≤ l) (m : ℤ) :
    biaxialShift β α l m =
      -2 * α * (l : ℝ) * ((l : ℝ) + 1) +
        2 * (α - β) * (l : ℝ) * ((l : ℝ) + 1) *
          ((2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 2 + 2 * (m : ℝ) ^ 2) /
            ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) := by
  rw [biaxialShift_def]
  have hden1 : (2 * (l : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hden2 : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

/-- Algebraic positivity of `biaxialShift α β l m` for `E_{1+αε, 1+αε, 1+βε}` (`α ≤ 0`, `β ≤ α`):
nonnegative for all `l`, and strictly positive whenever `l ≥ 1` and `α < 0 ∨ β < α`. -/
theorem eaab_firstOrder_nonneg {α β : ℝ} (hα : α ≤ 0) (hβα : β ≤ α) (l : ℕ) {m : ℤ}
    (hm : |m| ≤ (l : ℤ)) :
    0 ≤ biaxialShift α β l m ∧
      (1 ≤ l → α < 0 ∨ β < α → 0 < biaxialShift α β l m) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simp
  · have hl : 1 ≤ l := hl_pos
    have hl_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hm_sq : (m : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by
      have hm' : |(m : ℝ)| ≤ (l : ℝ) := by exact_mod_cast hm
      nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
    have hpoly : 1 ≤ 2 * (l : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 + 2 * (l : ℝ) - 1 := by
      linarith
    have hden_pos : 0 < (2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1) := by
      have h1 : (0 : ℝ) < 2 * (l : ℝ) + 3 := by positivity
      have h2 : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
      exact mul_pos h1 h2
    have hfac_pos : 0 < 2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1)) :=
      div_pos (by positivity) hden_pos
    have hterm1 : 0 ≤ -2 * α * (l : ℝ) * ((l : ℝ) + 1) := by nlinarith
    have hterm2 : 0 ≤ (α - β) *
        (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
        (2 * (l : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 + 2 * (l : ℝ) - 1) := by
      have : 0 ≤ α - β := by linarith
      exact mul_nonneg (mul_nonneg this hfac_pos.le) (by linarith)
    rw [biaxialShift_def]
    refine ⟨add_nonneg hterm1 hterm2, fun _ hne ↦ ?_⟩
    rcases hne with hα_lt | hβα_lt
    · have ht1 : 0 < -2 * α * (l : ℝ) * ((l : ℝ) + 1) := by nlinarith
      linarith
    · have ht2 : 0 < (α - β) *
          (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
          (2 * (l : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 + 2 * (l : ℝ) - 1) :=
        mul_pos (mul_pos (by linarith) hfac_pos) (by linarith)
      linarith

/-- Algebraic positivity of `biaxialShift β α l m` for `E_{1+αε, 1+βε, 1+βε}` (`α ≤ 0`, `β ≤ α`):
nonnegative for all `l`, and strictly positive whenever `l ≥ 1` and `α < 0 ∨ β < α`. -/
theorem eabb_firstOrder_nonneg {α β : ℝ} (hα : α ≤ 0) (hβα : β ≤ α) (l : ℕ) {m : ℤ} :
    0 ≤ biaxialShift β α l m ∧
      (1 ≤ l → α < 0 ∨ β < α → 0 < biaxialShift β α l m) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simp
  · have hl : 1 ≤ l := hl_pos
    rw [biaxialShift_symm_eq α β hl m]
    have hl_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hpoly : 2 ≤ 2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 2 + 2 * (m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (m : ℝ)]
    have hden_pos : 0 < (2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1) := by
      have h1 : (0 : ℝ) < 2 * (l : ℝ) + 3 := by positivity
      have h2 : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
      exact mul_pos h1 h2
    have hfrac_pos : 0 <
        (2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 2 + 2 * (m : ℝ) ^ 2) /
          ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1)) :=
      div_pos (by linarith) hden_pos
    have hcoef_pos : 0 < 2 * (l : ℝ) * ((l : ℝ) + 1) := by positivity
    have hterm1 : 0 ≤ -2 * α * (l : ℝ) * ((l : ℝ) + 1) := by nlinarith
    have hterm2 : 0 ≤ 2 * (α - β) * (l : ℝ) * ((l : ℝ) + 1) *
        ((2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 2 + 2 * (m : ℝ) ^ 2) /
          ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) := by
      have h1 : 0 ≤ 2 * (α - β) * (l : ℝ) * ((l : ℝ) + 1) := by
        have : 0 ≤ α - β := by linarith
        nlinarith
      exact mul_nonneg h1 hfrac_pos.le
    refine ⟨add_nonneg hterm1 hterm2, fun _ hne ↦ ?_⟩
    rcases hne with hα_lt | hβα_lt
    · have ht1 : 0 < -2 * α * (l : ℝ) * ((l : ℝ) + 1) := by nlinarith
      linarith
    · have h1 : 0 < 2 * (α - β) * (l : ℝ) * ((l : ℝ) + 1) := by
        have : 0 < α - β := by linarith
        nlinarith
      have ht2 : 0 < 2 * (α - β) * (l : ℝ) * ((l : ℝ) + 1) *
          ((2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 2 + 2 * (m : ℝ) ^ 2) /
            ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) :=
        mul_pos h1 hfrac_pos
      linarith

/-- **Perturbed biaxial `E_{A,A,B}` shift nonnegativity and spectral comparison**:
for a biaxial family `E_{1+αε, 1+αε, 1+βε}` satisfying `A > B > 0` and `K_{min} ≥ 1` on some
nonempty interval `(0, ε₁)`, every first-order shift `biaxialShift α β l m` (`|m| ≤ l`) is
nonnegative (and positive for `l ≥ 1`), and for every `L : ℕ`, there exists `ε₀ > 0` such that
`λ_i(S²) ≤ λ_i(E_{1+αε, 1+αε, 1+βε})` for all `0 < ε < ε₀` and `i < (L + 1)²`. -/
theorem eaab_laplaceEigenvalue_ge_sphere (L : ℕ) {α β ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hcurv : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε),
        1 + β * ε < 1 + α * ε ∧ 1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hB)) :
    (∀ l : ℕ, ∀ m : ℤ, |m| ≤ (l : ℤ) → 0 ≤ biaxialShift α β l m) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
        ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (i : ℕ), i < (L + 1) ^ 2 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i := by
  have hhalf : 0 < ε₁ / 2 := half_pos hε₁
  obtain ⟨hα0, -, hβα, -⟩ :=
    (curvature_perturbed_aab_iff hhalf).mp (hcurv (ε₁ / 2) hhalf (half_lt_self hε₁))
  refine ⟨fun l m hm ↦ (eaab_firstOrder_nonneg hα0.le hβα.le l hm).1, ?_⟩
  exact laplaceEigenvalue_ge_sphere_of_biaxialShift_pos L α β fun l hl _ m hm ↦
    (eaab_firstOrder_nonneg hα0.le hβα.le l hm).2 hl (Or.inl hα0)

/-- **Perturbed biaxial `E_{A,B,B}` shift nonnegativity and spectral comparison**:
for a biaxial family `E_{1+αε, 1+βε, 1+βε}` satisfying `A > B > 0` and `K_{min} ≥ 1` on some
nonempty interval `(0, ε₁)`, every first-order shift `biaxialShift β α l m` (`|m| ≤ l`) is
nonnegative (and positive for `l ≥ 1`, including `α = 0 > β`), and for every `L : ℕ`, there exists
`ε₀ > 0` such that `λ_i(S²) ≤ λ_i(E_{1+αε, 1+βε, 1+βε})` for all `0 < ε < ε₀` and
`i < (L + 1)²`. -/
theorem eabb_laplaceEigenvalue_ge_sphere (L : ℕ) {α β ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hcurv : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε),
        1 + β * ε < 1 + α * ε ∧ 1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB)) :
    (∀ l : ℕ, ∀ m : ℤ, |m| ≤ (l : ℤ) → 0 ≤ biaxialShift β α l m) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
        ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (i : ℕ), i < (L + 1) ^ 2 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hB) i := by
  have hhalf : 0 < ε₁ / 2 := half_pos hε₁
  obtain ⟨hα0, hβα, -⟩ :=
    (curvature_perturbed_abb_iff_sharp hhalf).mp (hcurv (ε₁ / 2) hhalf (half_lt_self hε₁))
  refine ⟨fun l m _ ↦ (eabb_firstOrder_nonneg hα0 hβα.le l).1, ?_⟩
  exact laplaceEigenvalue_ge_sphere_of_biaxialShift_symm_pos L α β fun l hl _ m _ ↦
    (eabb_firstOrder_nonneg hα0 hβα.le l).2 hl (Or.inr hβα)

end BiaxialShiftPositivity

end Papers.arxiv_2201_07015
