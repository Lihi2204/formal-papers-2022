module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.VolovikBandIntegrals
public import Papers.arxiv_2202_08643.VolovikChernSimons

/-!
# Resolvent Cubic Connection Algebra and Berry Curvature Conservation

Formalization of the 3-index Levi-Civita sum reductions, the cubic Chern-Simons trace identity,
the non-degenerate imaginary-axis resolvent trace integral, and total Berry curvature conservation
from Section VI of S. A. R. Horsley, *Tutorial: Topology, waves,
and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `sum_leviCivita4_last3`, `sum_leviCivita4_first3`, `sum_leviCivita4_first1`.
* `firstOrderGreen_trace_im_eq_cubic_connection`, `integral_resolvent_product_trace`,
  `sum_bandOperatorCurvature_eq_zero`,
  `integral_resolvent_product_trace_eq_negativeBandChernSum`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI (, lines 542–603):
* , , :
  `firstOrderGreen_trace_im_eq_cubic_connection`.
* , ,
  :
  `integral_resolvent_product_trace`, `sum_bandOperatorCurvature_eq_zero`,
  `integral_resolvent_product_trace_eq_negativeBandChernSum`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter
open scoped Matrix Topology

/-! ### Levi-Civita 3-Index Reduction and Cubic Connection Trace Identity -/

private lemma leviCivita4_last3_zero_of_three {a b c : Fin 4} (h : a = 3 ∨ b = 3 ∨ c = 3) :
    leviCivita4 a b c 3 = 0 := by
  rw [leviCivita4_def]; split_ifs with hinj
  · exfalso; rcases h with rfl | rfl | rfl
    · exact absurd (hinj (show ![3, b, c, 3] 0 = ![3, b, c, 3] 3 by rfl)) (by decide)
    · exact absurd (hinj (show ![a, 3, c, 3] 1 = ![a, 3, c, 3] 3 by rfl)) (by decide)
    · exact absurd (hinj (show ![a, b, 3, 3] 2 = ![a, b, 3, 3] 3 by rfl)) (by decide)
  · rfl

private lemma leviCivita4_last3_zero_of_dup {a b c : Fin 4} (h : a = b ∨ a = c ∨ b = c) :
    leviCivita4 a b c 3 = 0 := by
  rw [leviCivita4_def]; split_ifs with hinj
  · exfalso; rcases h with rfl | rfl | rfl
    · exact absurd (hinj (show ![a, a, c, 3] 0 = ![a, a, c, 3] 1 by rfl)) (by decide)
    · exact absurd (hinj (show ![a, b, a, 3] 0 = ![a, b, a, 3] 2 by rfl)) (by decide)
    · exact absurd (hinj (show ![a, b, b, 3] 1 = ![a, b, b, 3] 2 by rfl)) (by decide)
  · rfl

private lemma leviCivita4_first3_zero_of_three {a b c : Fin 4} (h : a = 3 ∨ b = 3 ∨ c = 3) :
    leviCivita4 3 a b c = 0 := by
  rw [leviCivita4_def]; split_ifs with hinj
  · exfalso; rcases h with rfl | rfl | rfl
    · exact absurd (hinj (show ![3, 3, b, c] 0 = ![3, 3, b, c] 1 by rfl)) (by decide)
    · exact absurd (hinj (show ![3, a, 3, c] 0 = ![3, a, 3, c] 2 by rfl)) (by decide)
    · exact absurd (hinj (show ![3, a, b, 3] 0 = ![3, a, b, 3] 3 by rfl)) (by decide)
  · rfl

private lemma leviCivita4_first3_zero_of_dup {a b c : Fin 4} (h : a = b ∨ a = c ∨ b = c) :
    leviCivita4 3 a b c = 0 := by
  rw [leviCivita4_def]; split_ifs with hinj
  · exfalso; rcases h with rfl | rfl | rfl
    · exact absurd (hinj (show ![3, a, a, c] 1 = ![3, a, a, c] 2 by rfl)) (by decide)
    · exact absurd (hinj (show ![3, a, b, a] 1 = ![3, a, b, a] 3 by rfl)) (by decide)
    · exact absurd (hinj (show ![3, a, b, b] 2 = ![3, a, b, b] 3 by rfl)) (by decide)
  · rfl

/-- Three-index contraction of `leviCivita4` with last index fixed to `3`. -/
lemma sum_leviCivita4_last3 (g : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (leviCivita4 i j k 3 : ℂ) * g i j k) =
      g 0 1 2 + g 1 2 0 + g 2 0 1 - (g 0 2 1 + g 2 1 0 + g 1 0 2) := by
  have hz3 : ∀ a b c : Fin 4, a = 3 ∨ b = 3 ∨ c = 3 → (leviCivita4 a b c 3 : ℂ) = 0 :=
    fun a b c h ↦ by exact_mod_cast leviCivita4_last3_zero_of_three h
  have hzd : ∀ a b c : Fin 4, a = b ∨ a = c ∨ b = c → (leviCivita4 a b c 3 : ℂ) = 0 :=
    fun a b c h ↦ by exact_mod_cast leviCivita4_last3_zero_of_dup h
  have h012 : (leviCivita4 0 1 2 3 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h120 : (leviCivita4 1 2 0 3 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h201 : (leviCivita4 2 0 1 3 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h021 : (leviCivita4 0 2 1 3 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h210 : (leviCivita4 2 1 0 3 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h102 : (leviCivita4 1 0 2 3 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have hi0 : (∑ j : Fin 4, ∑ k : Fin 4, (leviCivita4 0 j k 3 : ℂ) * g 0 j k) =
      g 0 1 2 - g 0 2 1 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hzd 0 0 _ (Or.inl rfl), hz3 0 3 _ (Or.inr (Or.inl rfl)),
      hzd 0 1 0 (Or.inr (Or.inl rfl)), hzd 0 1 1 (Or.inr (Or.inr rfl)),
      hz3 0 1 3 (Or.inr (Or.inr rfl)), hzd 0 2 0 (Or.inr (Or.inl rfl)),
      hzd 0 2 2 (Or.inr (Or.inr rfl)), hz3 0 2 3 (Or.inr (Or.inr rfl)), h012, h021]
    ring
  have hi1 : (∑ j : Fin 4, ∑ k : Fin 4, (leviCivita4 1 j k 3 : ℂ) * g 1 j k) =
      g 1 2 0 - g 1 0 2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hzd 1 1 _ (Or.inl rfl), hz3 1 3 _ (Or.inr (Or.inl rfl)),
      hzd 1 0 0 (Or.inr (Or.inr rfl)), hzd 1 0 1 (Or.inr (Or.inl rfl)),
      hz3 1 0 3 (Or.inr (Or.inr rfl)), hzd 1 2 1 (Or.inr (Or.inl rfl)),
      hzd 1 2 2 (Or.inr (Or.inr rfl)), hz3 1 2 3 (Or.inr (Or.inr rfl)), h120, h102]
    ring
  have hi2 : (∑ j : Fin 4, ∑ k : Fin 4, (leviCivita4 2 j k 3 : ℂ) * g 2 j k) =
      g 2 0 1 - g 2 1 0 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hzd 2 2 _ (Or.inl rfl), hz3 2 3 _ (Or.inr (Or.inl rfl)),
      hzd 2 0 0 (Or.inr (Or.inr rfl)), hzd 2 0 2 (Or.inr (Or.inl rfl)),
      hz3 2 0 3 (Or.inr (Or.inr rfl)), hzd 2 1 1 (Or.inr (Or.inr rfl)),
      hzd 2 1 2 (Or.inr (Or.inl rfl)), hz3 2 1 3 (Or.inr (Or.inr rfl)), h201, h210]
    ring
  have hi3 : (∑ j : Fin 4, ∑ k : Fin 4, (leviCivita4 3 j k 3 : ℂ) * g 3 j k) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [hz3 3 j k (Or.inl rfl), zero_mul]
  rw [Fin.sum_univ_four, hi0, hi1, hi2, hi3]; ring

/-- Three-index contraction of `leviCivita4` with first index fixed to `3`. -/
lemma sum_leviCivita4_first3 (g : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 3 j k l : ℂ) * g j k l) =
      -(g 0 1 2 + g 1 2 0 + g 2 0 1 - (g 0 2 1 + g 2 1 0 + g 1 0 2)) := by
  have hz3 : ∀ a b c : Fin 4, a = 3 ∨ b = 3 ∨ c = 3 → (leviCivita4 3 a b c : ℂ) = 0 :=
    fun a b c h ↦ by exact_mod_cast leviCivita4_first3_zero_of_three h
  have hzd : ∀ a b c : Fin 4, a = b ∨ a = c ∨ b = c → (leviCivita4 3 a b c : ℂ) = 0 :=
    fun a b c h ↦ by exact_mod_cast leviCivita4_first3_zero_of_dup h
  have h012 : (leviCivita4 3 0 1 2 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h120 : (leviCivita4 3 1 2 0 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h201 : (leviCivita4 3 2 0 1 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h021 : (leviCivita4 3 0 2 1 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h210 : (leviCivita4 3 2 1 0 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h102 : (leviCivita4 3 1 0 2 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have hj0 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 3 0 k l : ℂ) * g 0 k l) =
      g 0 2 1 - g 0 1 2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hzd 0 0 _ (Or.inl rfl), hz3 0 3 _ (Or.inr (Or.inl rfl)),
      hzd 0 1 0 (Or.inr (Or.inl rfl)), hzd 0 1 1 (Or.inr (Or.inr rfl)),
      hz3 0 1 3 (Or.inr (Or.inr rfl)), hzd 0 2 0 (Or.inr (Or.inl rfl)),
      hzd 0 2 2 (Or.inr (Or.inr rfl)), hz3 0 2 3 (Or.inr (Or.inr rfl)), h012, h021]
    ring
  have hj1 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 3 1 k l : ℂ) * g 1 k l) =
      g 1 0 2 - g 1 2 0 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hzd 1 1 _ (Or.inl rfl), hz3 1 3 _ (Or.inr (Or.inl rfl)),
      hzd 1 0 0 (Or.inr (Or.inr rfl)), hzd 1 0 1 (Or.inr (Or.inl rfl)),
      hz3 1 0 3 (Or.inr (Or.inr rfl)), hzd 1 2 1 (Or.inr (Or.inl rfl)),
      hzd 1 2 2 (Or.inr (Or.inr rfl)), hz3 1 2 3 (Or.inr (Or.inr rfl)), h120, h102]
    ring
  have hj2 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 3 2 k l : ℂ) * g 2 k l) =
      g 2 1 0 - g 2 0 1 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hzd 2 2 _ (Or.inl rfl), hz3 2 3 _ (Or.inr (Or.inl rfl)),
      hzd 2 0 0 (Or.inr (Or.inr rfl)), hzd 2 0 2 (Or.inr (Or.inl rfl)),
      hz3 2 0 3 (Or.inr (Or.inr rfl)), hzd 2 1 1 (Or.inr (Or.inr rfl)),
      hzd 2 1 2 (Or.inr (Or.inl rfl)), hz3 2 1 3 (Or.inr (Or.inr rfl)), h201, h210]
    ring
  have hj3 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 3 3 k l : ℂ) * g 3 k l) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [hz3 3 k l (Or.inl rfl), zero_mul]
  rw [Fin.sum_univ_four, hj0, hj1, hj2, hj3]; ring

/-- Three-index contraction of `leviCivita4` with first index fixed to `1`. -/
lemma sum_leviCivita4_first1 (g : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 1 j k l : ℂ) * g j k l) =
      g 0 3 2 + g 3 2 0 + g 2 0 3 - (g 0 2 3 + g 2 3 0 + g 3 0 2) := by
  have hz1 : ∀ a b c : Fin 4, a = 1 ∨ b = 1 ∨ c = 1 → (leviCivita4 1 a b c : ℂ) = 0 := by
    intro a b c h; exact_mod_cast show leviCivita4 1 a b c = 0 by
      rw [leviCivita4_def]; split_ifs with hinj
      · exfalso; rcases h with rfl | rfl | rfl
        · exact absurd (hinj (show ![1, 1, b, c] 0 = ![1, 1, b, c] 1 by rfl)) (by decide)
        · exact absurd (hinj (show ![1, a, 1, c] 0 = ![1, a, 1, c] 2 by rfl)) (by decide)
        · exact absurd (hinj (show ![1, a, b, 1] 0 = ![1, a, b, 1] 3 by rfl)) (by decide)
      · rfl
  have hzd : ∀ a b c : Fin 4, a = b ∨ a = c ∨ b = c → (leviCivita4 1 a b c : ℂ) = 0 := by
    intro a b c h; exact_mod_cast show leviCivita4 1 a b c = 0 by
      rw [leviCivita4_def]; split_ifs with hinj
      · exfalso; rcases h with rfl | rfl | rfl
        · exact absurd (hinj (show ![1, a, a, c] 1 = ![1, a, a, c] 2 by rfl)) (by decide)
        · exact absurd (hinj (show ![1, a, b, a] 1 = ![1, a, b, a] 3 by rfl)) (by decide)
        · exact absurd (hinj (show ![1, a, b, b] 2 = ![1, a, b, b] 3 by rfl)) (by decide)
      · rfl
  have h032 : (leviCivita4 1 0 3 2 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h320 : (leviCivita4 1 3 2 0 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h203 : (leviCivita4 1 2 0 3 : ℂ) = 1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h023 : (leviCivita4 1 0 2 3 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h230 : (leviCivita4 1 2 3 0 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have h302 : (leviCivita4 1 3 0 2 : ℂ) = -1 := by exact_mod_cast (by rw [leviCivita4_def]; decide)
  have hj0 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 1 0 k l : ℂ) * g 0 k l) =
      g 0 3 2 - g 0 2 3 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hzd 0 0 _ (Or.inl rfl), hz1 0 1 _ (Or.inr (Or.inl rfl)),
      hzd 0 2 0 (Or.inr (Or.inl rfl)), hz1 0 2 1 (Or.inr (Or.inr rfl)),
      hzd 0 2 2 (Or.inr (Or.inr rfl)), hzd 0 3 0 (Or.inr (Or.inl rfl)),
      hz1 0 3 1 (Or.inr (Or.inr rfl)), hzd 0 3 3 (Or.inr (Or.inr rfl)), h032, h023]
    ring
  have hj1 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 1 1 k l : ℂ) * g 1 k l) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [hz1 1 k l (Or.inl rfl), zero_mul]
  have hj2 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 1 2 k l : ℂ) * g 2 k l) =
      g 2 0 3 - g 2 3 0 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hz1 2 1 _ (Or.inr (Or.inl rfl)), hzd 2 2 _ (Or.inl rfl),
      hzd 2 0 0 (Or.inr (Or.inr rfl)), hz1 2 0 1 (Or.inr (Or.inr rfl)),
      hzd 2 0 2 (Or.inr (Or.inl rfl)), hz1 2 3 1 (Or.inr (Or.inr rfl)),
      hzd 2 3 2 (Or.inr (Or.inl rfl)), hzd 2 3 3 (Or.inr (Or.inr rfl)), h203, h230]
    ring
  have hj3 : (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 1 3 k l : ℂ) * g 3 k l) =
      g 3 2 0 - g 3 0 2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [hz1 3 1 _ (Or.inr (Or.inl rfl)), hzd 3 3 _ (Or.inl rfl),
      hzd 3 0 0 (Or.inr (Or.inr rfl)), hz1 3 0 1 (Or.inr (Or.inr rfl)),
      hzd 3 0 3 (Or.inr (Or.inl rfl)), hz1 3 2 1 (Or.inr (Or.inr rfl)),
      hzd 3 2 2 (Or.inr (Or.inr rfl)), hzd 3 2 3 (Or.inr (Or.inl rfl)), h320, h302]
    ring
  rw [Fin.sum_univ_four, hj0, hj1, hj2, hj3]; ring

/-- Cubic Chern-Simons trace identity relating the first-order Green trace to
$\frac{1}{3} \mathrm{Im} \sum_{i,j,k} \varepsilon_{ijk3} \mathrm{tr}[A_i A_j A_k]$ without any
imaginary prefactor. -/
theorem firstOrderGreen_trace_im_eq_cubic_connection {N : ℕ}
    (G0 dX_L dkx_L dk_L : Matrix (Fin N) (Fin N) ℂ) :
    let dX_G0 := -(G0 * dX_L * G0)
    let dkx_G0 := -(G0 * dkx_L * G0)
    let A : Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
      ![resolventConnection G0 (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
        resolventConnection G0 dX_L, resolventConnection G0 dkx_L, resolventConnection G0 dk_L]
    (G0 * dX_L * dkx_G0 - G0 * dkx_L * dX_G0).trace.im =
      (1 / 3 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        (leviCivita4 i j k 3 : ℂ) * (A i * A j * A k).trace).im := by
  dsimp only
  set A : Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
    ![resolventConnection G0 (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
      resolventConnection G0 dX_L, resolventConnection G0 dkx_L, resolventConnection G0 dk_L]
  have hsum :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        (leviCivita4 i j k 3 : ℂ) * (A i * A j * A k).trace) =
        3 * ((A 1 * A 2 * A 0).trace - (A 2 * A 1 * A 0).trace) := by
    rw [sum_leviCivita4_last3 (fun i j k ↦ (A i * A j * A k).trace)]
    have hc1 : (A 0 * A 1 * A 2).trace = (A 1 * A 2 * A 0).trace := by
      rw [Matrix.mul_assoc (A 0), Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc2 : (A 2 * A 0 * A 1).trace = (A 1 * A 2 * A 0).trace := by rw [Matrix.trace_mul_cycle]
    have hc3 : (A 0 * A 2 * A 1).trace = (A 2 * A 1 * A 0).trace := by
      rw [Matrix.mul_assoc (A 0), Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc4 : (A 1 * A 0 * A 2).trace = (A 2 * A 1 * A 0).trace := by rw [Matrix.trace_mul_cycle]
    rw [hc1, hc2, hc3, hc4]; ring
  have hA0 : A 0 = G0 := by
    dsimp only [A]
    simp [resolventConnection_apply, smul_smul]
  have hprod1 : A 1 * A 2 * A 0 = G0 * dX_L * -(G0 * dkx_L * G0) := by
    rw [hA0]
    dsimp only [A]
    simp [resolventConnection_apply, Matrix.mul_assoc, smul_smul]
  have hprod2 : A 2 * A 1 * A 0 = G0 * dkx_L * -(G0 * dX_L * G0) := by
    rw [hA0]
    dsimp only [A]
    simp [resolventConnection_apply, Matrix.mul_assoc, smul_smul]
  rw [hsum, hprod1, hprod2, ← Matrix.trace_sub]; simp [Complex.mul_im]

/-! ### Non-Degenerate Resolvent Integral and Berry Curvature Conservation -/

/-- Full imaginary-axis resolvent integral identity extending the inner sum to all $m \neq n$ via
antisymmetry of the occupied-occupied ($\lambda_n < 0, \lambda_m < 0$) sub-sum. -/
theorem integral_resolvent_product_trace {N : ℕ} {L D₁ D₂ : Matrix (Fin N) (Fin N) ℂ}
    {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, L *ᵥ v n = (eig n : ℂ) • v n)
    (hnz : ∀ n : Fin N, eig n ≠ 0)
    (hdist : ∀ m n : Fin N, m ≠ n → eig m ≠ eig n) :
    (∫ lam : ℝ,
      (((L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 * D₁ *
        (L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * D₂).trace) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ n : Fin N, ∑ m : Fin N,
          if eig n < 0 ∧ m ≠ n then
            (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n) -
              hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) /
              (((eig n - eig m) ^ 2 : ℝ) : ℂ)
          else 0 := by
  rw [integral_resolvent_product_trace_gap hortho heig hnz]; congr 1
  set F : Fin N → Fin N → ℂ := fun n m ↦
    (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n) -
      hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) /
      (((eig n - eig m) ^ 2 : ℝ) : ℂ)
  have hnegneg :
      (∑ n : Fin N, ∑ m : Fin N, if eig n < 0 ∧ eig m < 0 ∧ m ≠ n then F n m else 0) = 0 :=
    sum_antisymm_eq_zero fun n m ↦ by
      split_ifs with hm hn hn
      · have hne : (((eig n - eig m) ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast pow_ne_zero 2 (sub_ne_zero.mpr (hdist n m hm.2.2))
        have hsq : (eig m - eig n) ^ 2 = (eig n - eig m) ^ 2 := by ring
        dsimp only [F]; rw [hsq, ← neg_div, eq_div_iff hne, div_mul_cancel₀ _ hne]; ring
      · exact False.elim (hn ⟨hm.2.1, hm.1, hm.2.2.symm⟩)
      · exact False.elim (hm ⟨hn.2.1, hn.1, hn.2.2.symm⟩)
      · exact neg_zero.symm
  have hdecomp :
      (∑ n : Fin N, ∑ m : Fin N, if eig n < 0 ∧ m ≠ n then F n m else 0) =
        (∑ n : Fin N, ∑ m : Fin N, if eig n < 0 ∧ 0 < eig m then F n m else 0) +
        (∑ n : Fin N, ∑ m : Fin N, if eig n < 0 ∧ eig m < 0 ∧ m ≠ n then F n m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hn : eig n < 0
    · rcases lt_or_gt_of_ne (hnz m) with hm_neg | hm_pos
      · by_cases hmn : m ≠ n <;> simp [hn, hm_neg, hmn, not_lt.mpr hm_neg.le]
      · have hmn : m ≠ n := fun h ↦ by subst h; exact absurd (hn.trans hm_pos) (lt_irrefl _)
        simp [hn, hm_pos, hmn, not_lt.mpr hm_pos.le]
    · simp [hn]
  rw [hdecomp, hnegneg, add_zero]

private example :
    let L : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    let D₁ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
    let D₂ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
    let eig : Fin 2 → ℝ := ![1, -1]
    let v : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
    (∫ lam : ℝ,
      (((L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹) ^ 2 * D₁ *
        (L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ * D₂).trace) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ n : Fin 2, ∑ m : Fin 2,
          if eig n < 0 ∧ m ≠ n then
            (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n) -
              hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) /
              (((eig n - eig m) ^ 2 : ℝ) : ℂ)
          else 0 := by
  intro L D₁ D₂ eig v
  refine integral_resolvent_product_trace (fun m n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun m n h ↦ ?_)
  · fin_cases m <;> fin_cases n <;> simp [v, hermitianInner_apply]
  · fin_cases n <;> ext i <;> fin_cases i <;>
      simp [L, v, eig, TauCeti.pauli_apply, Matrix.mulVec, dotProduct]
  · fin_cases n <;> norm_num [eig]
  · fin_cases m <;> fin_cases n <;> simp_all [eig] <;> norm_num

/-- Conservation of total Berry curvature: summing `bandOperatorCurvature` over all bands is $0$
when the eigenvalues are pairwise distinct. -/
theorem sum_bandOperatorCurvature_eq_zero {N : ℕ} (eig : Fin N → ℝ) (v : Fin N → Fin N → ℂ)
    (D₁ D₂ : Matrix (Fin N) (Fin N) ℂ)
    (hdist : ∀ m n : Fin N, m ≠ n → eig m ≠ eig n) :
    (∑ n : Fin N, bandOperatorCurvature eig v D₁ D₂ n) = 0 := by
  simp_rw [bandOperatorCurvature_def, ← Finset.mul_sum]
  rw [sum_antisymm_eq_zero (F := fun n m ↦ if m ≠ n then
      (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n) -
        hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) /
        (((eig n - eig m) ^ 2 : ℝ) : ℂ) else 0) fun n m ↦ ?_, mul_zero]
  split_ifs with hnm hmn hmn
  · have hne : (((eig n - eig m) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (sub_ne_zero.mpr (hdist n m hnm))
    have hsq : (eig m - eig n) ^ 2 = (eig n - eig m) ^ 2 := by ring
    rw [hsq, ← neg_div, eq_div_iff hne, div_mul_cancel₀ _ hne]; ring
  · exact False.elim (hmn hnm.symm)
  · exact False.elim (hnm hmn.symm)
  · exact neg_zero.symm

private example :
    (∑ n : Fin 2, bandOperatorCurvature ![1, -1] ![ ![1, 0], ![0, 1] ]
      (TauCeti.pauli ![1, 0, 0]) (TauCeti.pauli ![0, 1, 0]) n) = 0 := by
  refine sum_bandOperatorCurvature_eq_zero _ _ _ _ fun m n h ↦ ?_
  fin_cases m <;> fin_cases n <;> simp_all <;> norm_num

/-- Algebraic bridge equating the imaginary-axis resolvent product trace integral to the
occupied-band operator Berry curvature sum. -/
theorem integral_resolvent_product_trace_eq_negativeBandChernSum {N : ℕ}
    {L D₁ D₂ : Matrix (Fin N) (Fin N) ℂ} {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, L *ᵥ v n = (eig n : ℂ) • v n)
    (hnz : ∀ n : Fin N, eig n ≠ 0)
    (hdist : ∀ m n : Fin N, m ≠ n → eig m ≠ eig n) :
    ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (-Complex.I) *
      (∫ lam : ℝ,
        (((L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 * D₁ *
          (L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * D₂).trace) =
      negativeBandChernSum eig (fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        bandOperatorCurvature eig v D₁ D₂ n) := by
  rw [integral_resolvent_product_trace hortho heig hnz hdist, negativeBandChernSum_def]
  simp_rw [bandOperatorCurvature_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff : ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (-Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I) := by push_cast; field_simp [hpi]; ring
  rw [← mul_assoc, hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : eig n < 0
  · simp only [hn, true_and, ↓reduceIte]; rw [mul_assoc]
  · simp [hn]

end Papers.arxiv_2202_08643
