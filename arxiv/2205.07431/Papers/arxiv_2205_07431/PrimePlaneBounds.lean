module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Lund, Thang Pham, Vu Thu, "Radial
   projection theorems in finite spaces", arXiv:2205.07431, https://arxiv.org/abs/2205.07431,
   DOI: https://doi.org/10.1090/proc/17195. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.PointLine.StevensDeZeeuw
public import Papers.arxiv_2205_07431.RealPlaneBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Field Planar Radial Projection Bounds via Stevens–de Zeeuw

Formalizes the prime-field planar point–line incidence bounds, truncated $L^2$ rich-line moment
estimates, planar radial projection theorems over $\mathbb{F}_p^2$, visibility corollaries,
hypothesis-sharpness counterexamples, and square-grid instantiations under standard Lean axioms for
Ben Lund, Thang Pham, and Vu Thi Huong Thu, *Radial projection theorems in finite spaces*
(`arXiv:2205.07431v2`).

## Main declarations

- `stevensDeZeeuw_incidences_le`, `stevensDeZeeuw_incidences_le_of_finrank_two`,
  `stevensDeZeeuw_richLines_le`, `stevensDeZeeuw_richLines_le_of_finrank_two`.
- `exists_const_sum_sq_exactRichLines_lt_tenth_prime_of_finrank_two`,
  `exists_const_sum_sq_exactRichLines_lt_tenth_prime`,
  `exists_const_sum_sq_exactRichLines_lt_tenth_real_literal`,
  `counterexample_szTrSquareBound_ff_unbounded`.
- `card_radialExceptionalLt_prime_le_of_finrank_two`, `card_radialExceptionalLt_prime_le`,
  `card_radialExceptionalLt_prime_lt_of_card_le_rpow_of_finrank_two`,
  `card_radialExceptionalLt_prime_lt_of_card_le_rpow`.
- `exists_mem_card_radialProj_ge_rpow_four_sevenths`,
  `counterexample_primefields2D_without_additive_one`,
  `not_exists_consts_card_radialExceptionalLt_prime_le_pure`,
  `primeFieldLinearRadialConjecture_implies_pure_of_card_le_sq`,
  `not_primeFieldLinearRadialConjecture_pure`,
  `primeGrid`, `card_primeGrid`, `pointCount_primeGrid_le`,
  `card_radialExceptionalLt_primeGrid_lt`, `exists_witness_primefields2D`.

## Source correspondence

- `main.tex` (`arXiv:2205.07431v2`):
  - Theorem 1.10 (`\label{primefields2D}`, lines 236–240 & 674–733):
    `card_radialExceptionalLt_prime_le_of_finrank_two`, `card_radialExceptionalLt_prime_le`,
    `card_radialExceptionalLt_prime_lt_of_card_le_rpow_of_finrank_two`,
    `card_radialExceptionalLt_prime_lt_of_card_le_rpow`,
    `exists_mem_card_radialProj_ge_rpow_four_sevenths`
  - Section 1, line 243 (`|E| ≪ p` conjecture):
    `primeFieldLinearRadialConjecture_implies_pure_of_card_le_sq`,
    `not_primeFieldLinearRadialConjecture_pure`
  - Theorem 5.4 (`\label{frank}`, lines 648–653): `stevensDeZeeuw_incidences_le`,
    `stevensDeZeeuw_incidences_le_of_finrank_two`, `stevensDeZeeuw_richLines_le`,
    `stevensDeZeeuw_richLines_le_of_finrank_two`
  - Lemma 5.5 (`\label{th:SzTrSquareBound-ff}`, lines 656–673):
    `exists_const_sum_sq_exactRichLines_lt_tenth_prime_of_finrank_two`,
    `exists_const_sum_sq_exactRichLines_lt_tenth_prime`,
    `exists_const_sum_sq_exactRichLines_lt_tenth_real_literal`

## Formalization Notes

1. In Section 5.2, Lemma 5.5 (`\label{th:SzTrSquareBound-ff}`, line 657) writes $\mathbb{R}^2$
   instead of $\mathbb{F}_p^2$ and omits $|E| \ll p^{8/5}$ needed to invoke Theorem 5.4 at line
   667. Both the literal $\mathbb{R}^2$ statement and the $\mathbb{F}_p^2$
   statement under $|E| \le C_0 p^{8/5}$ are proved, while
   `counterexample_szTrSquareBound_ff_unbounded` refutes the unguarded $\mathbb{F}_p^2$ claim.
2. In Theorem 1.10 (`\label{primefields2D}`, lines 714–722), passing to
   $|E|\,|T| = O((M|E|\,|T|)^{11/15})$ drops the additive $+ O(|E|)$ term from Theorem 5.4.
   Retaining $+ O(|E|)$ yields $|T| \le C(M^{11/4}|E|^{-1} + 1)$ for $0 \le M \le c^{11/7}|E|^{4/7}$
   and $|T| < C' M^{11/4}|E|^{-1}$ when $|E| \le M^{11/4}$, whereas the unguarded pure bound fails
   (`counterexample_primefields2D_without_additive_one`). See `README.md#formalization-notes`.
-/

public section

open scoped Affine

namespace Papers.arxiv_2205_07431

/-! ### 1. Stevens–de Zeeuw Incidence and Rich-Line Bounds over Prime Fields -/

/-- Prime-field planar point–line incidence bound in `Fin 2 → ZMod p` under `|P| ≤ p ^ (8/5)`. -/
theorem stevensDeZeeuw_incidences_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (Fin 2 → ZMod p))
      (L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p))),
      (∀ ℓ ∈ L, ℓ.IsLine) → (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
      (AffineSubspace.incidences P L : ℝ) ≤
        C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
          (P.card : ℝ) + (L.card : ℝ)) :=
  AffineSubspace.stevens_de_zeeuw_lund_petridis

/-- Arbitrary-scale Stevens–de Zeeuw incidence bound in any `2`-dimensional `ZMod p`-plane. -/
theorem stevensDeZeeuw_incidences_le_of_finrank_two {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V],
      Module.finrank (ZMod p) V = 2 → ∀ (P : Finset V) (L : Finset (AffineSubspace (ZMod p) V)),
        (∀ ℓ ∈ L, ℓ.IsLine) → (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
        (AffineSubspace.incidences P L : ℝ) ≤
          C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
            (P.card : ℝ) + (L.card : ℝ)) :=
  AffineSubspace.incidences_le_stevens_de_zeeuw_of_finrank_two hC₀

/-- Prime-field planar `k`-rich line bound in `Fin 2 → ZMod p` for `k ≥ 2` and `|P| ≤ p ^ (8/5)`. -/
theorem stevensDeZeeuw_richLines_le :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (Fin 2 → ZMod p)) {k : ℕ},
      2 ≤ k → (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
      ((AffineSubspace.richLines (ZMod p) P k).ncard : ℝ) ≤
        C' * ((P.card : ℝ) ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) +
          (P.card : ℝ) * (k : ℝ)⁻¹) := by
  obtain ⟨C', hC', hB⟩ := AffineSubspace.ncard_richLines_le_stevens_de_zeeuw (C₀ := 1) one_pos
  exact ⟨C', hC', fun p _ P _ hk hP ↦ hB p (by simp) P hk (by simpa using hP)⟩

/-- Arbitrary-scale Stevens–de Zeeuw `k`-rich line bound in any `2`-dimensional `ZMod p`-plane. -/
theorem stevensDeZeeuw_richLines_le_of_finrank_two {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V],
      Module.finrank (ZMod p) V = 2 → ∀ (P : Finset V) {k : ℕ}, 2 ≤ k →
        (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
        ((AffineSubspace.richLines (ZMod p) P k).ncard : ℝ) ≤
          C' * ((P.card : ℝ) ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) +
            (P.card : ℝ) * (k : ℝ)⁻¹) :=
  AffineSubspace.ncard_richLines_le_stevens_de_zeeuw hC₀

/-! ### 2. Truncated $L^2$ Rich-Line Moment Bounds and Unbounded-Size Counterexample -/

/-- Arbitrary-scale truncated $L^2$ rich-line moment bound in any `2`-dimensional `ZMod p`-plane
under `|E| ≤ C₀ * p ^ (8/5)`. -/
theorem exists_const_sum_sq_exactRichLines_lt_tenth_prime_of_finrank_two {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V],
        Module.finrank (ZMod p) V = 2 → ∀ E : Finset V, E.Nonempty →
          (E.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
          ∑ k ∈ Finset.Icc ⌈c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊
              ⌊c * (E.card : ℝ)⌋₊,
              (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset (ZMod p) E k).card : ℝ) <
            (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2 :=
  AffineSubspace.sum_sq_card_exactRichLinesFinset_lt_stevens_de_zeeuw hC₀ (by positivity)

/-- Truncated $L^2$ rich-line moment bound in `Fin 2 → ZMod p` under `|E| ≤ p ^ (8/5)`. -/
theorem exists_const_sum_sq_exactRichLines_lt_tenth_prime :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (p : ℕ) [Fact p.Prime] (E : Finset (Fin 2 → ZMod p)),
      E.Nonempty → (E.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
        ∑ k ∈ Finset.Icc ⌈c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊
            ⌊c * (E.card : ℝ)⌋₊,
            (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset (ZMod p) E k).card : ℝ) <
          (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2 := by
  obtain ⟨c, hc_pos, hc_lt, hSq⟩ :=
    exists_const_sum_sq_exactRichLines_lt_tenth_prime_of_finrank_two (C₀ := 1) one_pos
  exact ⟨c, hc_pos, hc_lt, fun p _ E hE hCard ↦ hSq p (by simp) E hE (by simpa using hCard)⟩

/-- Truncated $L^2$ rich-line moment bound in `EuclideanSpace ℝ (Fin 2)` over the window
`Icc ⌈c ^ (-4/7) * |E| ^ (3/7)⌉₊ ⌊c * |E|⌋₊`. -/
theorem exists_const_sum_sq_exactRichLines_lt_tenth_real_literal :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ E : Finset (EuclideanSpace ℝ (Fin 2)), E.Nonempty →
      ∑ k ∈ Finset.Icc ⌈c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊
          ⌊c * (E.card : ℝ)⌋₊,
          (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) <
        (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₂_pos, hc₂_lt, hSq⟩ := exists_consts_sum_sq_exactRichLines_lt_tenth
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := min c₂ ((c₁ : ℝ) ^ (-((7 : ℝ) / 4)))
  have hc_pos : 0 < c := lt_min hc₂_pos (by positivity)
  refine ⟨c, hc_pos, (min_le_left _ _).trans_lt hc₂_lt, fun E hE ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hInv : (c₁ : ℝ) ^ ((7 : ℝ) / 4) ≤ c⁻¹ := by
    have h1 := inv_anti₀ hc_pos (min_le_right c₂ ((c₁ : ℝ) ^ (-((7 : ℝ) / 4))))
    rwa [Real.rpow_neg hc₁_pos.le, inv_inv] at h1
  have hPow : (c₁ : ℝ) ≤ c ^ (-((4 : ℝ) / 7)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hInv (show (0 : ℝ) ≤ 4 / 7 by norm_num)
    rwa [← Real.rpow_mul hc₁_pos.le, show (7 : ℝ) / 4 * (4 / 7) = 1 by norm_num, Real.rpow_one,
      Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le] at h1
  have hLo : c₁ ≤ ⌈c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊ := by
    have hge1 : (1 : ℝ) ≤ (E.card : ℝ) ^ ((3 : ℝ) / 7) := Real.one_le_rpow hN1 (by norm_num)
    exact_mod_cast (by nlinarith :
      (c₁ : ℝ) ≤ c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)).trans (Nat.le_ceil _)
  have hHi : ⌊c * (E.card : ℝ)⌋₊ ≤ ⌊c₂ * (E.card : ℝ)⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Icc.mpr
    ⟨hLo.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hHi⟩)
    fun _ _ _ ↦ by positivity).trans_lt (hSq E hE)

/-- Unbounded-size counterexample in `Fin 2 → ZMod p`: without `|E| ≪ p ^ (8/5)`, for every `c > 0`
the full plane `E = Finset.univ` violates the `10⁻¹ * |E| ^ 2` truncated second-moment bound. -/
theorem counterexample_szTrSquareBound_ff_unbounded {c : ℝ} (hc : 0 < c) :
    ∃ (p : ℕ) (hp : Fact p.Prime), let _ := hp
      ∃ E : Finset (Fin 2 → ZMod p), E.Nonempty ∧
        (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2 <
          ∑ k ∈ Finset.Icc ⌈c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊
              ⌊c * (E.card : ℝ)⌋₊,
            (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset (ZMod p) E k).card : ℝ) := by
  obtain ⟨p, hp_ge, hp_prime⟩ :=
    Nat.exists_infinite_primes (max (Nat.ceil (c ^ (-4 : ℝ)) + 1) (Nat.ceil c⁻¹ + 2))
  let hp : Fact p.Prime := ⟨hp_prime⟩
  let E : Finset (Fin 2 → ZMod p) := Finset.univ
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_cast : (E.card : ℝ) = (p : ℝ) ^ (2 : ℕ) := by simp [E, ZMod.card]
  have hc4_le : c ^ (-4 : ℝ) ≤ (p : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_left _ _).trans hp_ge)))
  have hcinv_le : c⁻¹ ≤ (p : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans ((le_max_right _ _).trans hp_ge)))
  have hLo : ⌈c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊ ≤ p := by
    refine Nat.ceil_le.mpr ?_
    have hr1 := Real.rpow_le_rpow (by positivity) hc4_le (show (0 : ℝ) ≤ 1 / 7 by norm_num)
    rw [← Real.rpow_mul hc.le, show (-4 : ℝ) * (1 / 7) = -(4 / 7) by norm_num] at hr1
    have hr2 : (E.card : ℝ) ^ ((3 : ℝ) / 7) = (p : ℝ) ^ ((6 : ℝ) / 7) := by
      rw [hE_cast, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
    rw [hr2]
    exact (mul_le_mul_of_nonneg_right hr1 (by positivity)).trans_eq
      (by rw [← Real.rpow_add hp_pos]; norm_num)
  have hHi : p ≤ ⌊c * (E.card : ℝ)⌋₊ := by
    refine Nat.le_floor ?_; rw [hE_cast]
    have hcp : 1 ≤ c * (p : ℝ) := by
      simpa [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hcinv_le hc.le
    nlinarith
  have hAll_sub : AffineSubspace.lines (ZMod p) (Fin 2 → ZMod p) ⊆
      AffineSubspace.exactRichLinesFinset (ZMod p) E p := fun ℓ hℓ ↦ by
    have hLine : ℓ.IsLine := AffineSubspace.mem_lines_iff.mp hℓ
    have hpc : ℓ.pointCount E = p := (AffineSubspace.pointCount_univ_of_isLine hLine).trans
      (ZMod.card p)
    exact (AffineSubspace.mem_exactRichLinesFinset_iff (ZMod p) E p ℓ).mpr ⟨hLine, by omega, hpc⟩
  have hRich_ge : ((p * (p + 1) : ℕ) : ℝ) ≤
      ((AffineSubspace.exactRichLinesFinset (ZMod p) E p).card : ℝ) := by
    exact_mod_cast (AffineSubspace.card_lines_zmod_fin_two p).symm.le.trans
      (Finset.card_le_card hAll_sub)
  have hTerm := Finset.single_le_sum
    (f := fun k : ℕ ↦ (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset (ZMod p) E k).card : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hLo, hHi⟩)
  have hLower : (p : ℝ) ^ 4 + (p : ℝ) ^ 3 ≤
      (p : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset (ZMod p) E p).card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hRich_ge (sq_nonneg (p : ℝ))
    push_cast at hm; linarith [show (p : ℝ) ^ 2 * ((p : ℝ) * ((p : ℝ) + 1)) =
      (p : ℝ) ^ 4 + (p : ℝ) ^ 3 by ring]
  have hLHS : (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2 = (10 : ℝ)⁻¹ * (p : ℝ) ^ 4 := by rw [hE_cast]; ring
  exact ⟨p, hp, E, ⟨0, Finset.mem_univ 0⟩, by
    linarith [hLHS, hTerm, hLower, pow_pos hp_pos 3, pow_pos hp_pos 4]⟩

/-! ### 3. Prime-Field Planar Radial Projection Theorem -/

private lemma two_le_card_of_forall_isLine_pointCount_lt_prime {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (hdim : Module.finrank (ZMod p) V = 2)
    {c : ℝ} (hc : c < 1) {E : Finset V}
    (hLineCap : ∀ ℓ : AffineSubspace (ZMod p) V,
      ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) : 2 ≤ E.card := by
  by_contra hlt
  have : Module.Finite (ZMod p) V := Module.finite_of_finrank_pos (by omega)
  let φ : V ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
    LinearEquiv.ofFinrankEq V (Fin 2 → ZMod p) (hdim.trans (by simp))
  let v₀ : Fin 2 → ZMod p := fun i ↦ if i = 0 then 1 else 0
  let u : V := φ.symm v₀
  have hu_ne : u ≠ 0 := fun h ↦
    zero_ne_one (α := ZMod p) (congrFun (by simpa [u] using congrArg φ h : v₀ = 0) 0).symm
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · have hcap := hLineCap line[ZMod p, (0 : V), u]
      (AffineSubspace.isLine_affineSpan_pair hu_ne.symm)
    rw [h0, Nat.cast_zero, mul_zero] at hcap; exact not_lt_of_ge (Nat.cast_nonneg _) hcap
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (by omega : E.card = 1)
    have hne : x₀ ≠ x₀ + u := fun h ↦ hu_ne (add_left_cancel (h.symm.trans (add_zero x₀).symm))
    let ℓ := line[ZMod p, x₀, x₀ + u]
    have hcap := hLineCap ℓ (AffineSubspace.isLine_affineSpan_pair hne)
    have hge1 : 1 ≤ ℓ.pointCount E := by
      classical
      rw [AffineSubspace.pointCount_def, Finset.one_le_card]
      exact ⟨x₀, Finset.mem_filter.mpr
        ⟨hx₀ ▸ Finset.mem_singleton_self x₀, left_mem_affineSpan_pair (ZMod p) x₀ _⟩⟩
    rw [hx₀, Finset.card_singleton, Nat.cast_one, mul_one] at hcap
    linarith [show (1 : ℝ) ≤ (ℓ.pointCount {x₀} : ℝ) by exact_mod_cast hx₀ ▸ hge1]

/-- General prime-field planar radial projection theorem in any `2`-dimensional vector space over
`ZMod p`: for every `C₀ > 0`, there exist `0 < c < 1` and `C > 0` such that whenever
`|E| ≤ C₀ * p ^ (8/5)`, `ℓ.pointCount E < c * |E|` for all lines `ℓ`, and
`0 ≤ M ≤ c ^ (11/7) * |E| ^ (4/7)`, `radialExceptionalLt (ZMod p) E M` has cardinality at most
`C * (M ^ (11/4) * |E|⁻¹ + 1)`. -/
theorem card_radialExceptionalLt_prime_le_of_finrank_two {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (c C : ℝ), 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V],
        Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V) (M : ℝ),
          (E.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
          (∀ ℓ : AffineSubspace (ZMod p) V, ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) →
          0 ≤ M → M ≤ c ^ ((11 : ℝ) / 7) * (E.card : ℝ) ^ ((4 : ℝ) / 7) →
          ((radialExceptionalLt (ZMod p) E M).card : ℝ) ≤
            C * (M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ + 1) := by
  obtain ⟨C_sdz, hC_sdz, hInc⟩ := stevensDeZeeuw_incidences_le_of_finrank_two hC₀
  obtain ⟨c_sq, hc_sq_pos, hc_sq_lt, hSq⟩ :=
    exists_const_sum_sq_exactRichLines_lt_tenth_prime_of_finrank_two hC₀
  let c : ℝ := min c_sq (1 / (8 * (C_sdz + 1)))
  let C : ℝ := max (8 * C_sdz) ((8 * C_sdz) ^ ((15 : ℝ) / 4))
  have hc_pos : 0 < c := lt_min hc_sq_pos (by positivity)
  have hc_le_sq : c ≤ c_sq := min_le_left _ _
  have hc_le_inv : c ≤ 1 / (8 * (C_sdz + 1)) := min_le_right _ _
  have hc_lt : c < 1 := hc_le_sq.trans_lt hc_sq_lt
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c, C, hc_pos, hc_lt, hC_pos, fun p _ V _ _ _ hdim E M hSize hLineCap hM0 hM ↦ ?_⟩
  have hE2 : 2 ≤ E.card := two_le_card_of_forall_isLine_pointCount_lt_prime hdim hc_lt hLineCap
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hSqE := (hSq p hdim E hE_ne hSize).le
  set I_sq := Finset.Icc ⌈c_sq ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊
    ⌊c_sq * (E.card : ℝ)⌋₊
  classical
  let T : Finset V := radialExceptionalLt (ZMod p) E M
  let N : ℝ := (E.card : ℝ)
  let t : ℝ := (T.card : ℝ)
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ E.card)
  have hN_pos : 0 < N := by linarith
  have ht_nonneg : 0 ≤ t := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · have hT_empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have hyM := (mem_radialExceptionalLt_iff (ZMod p) E 0 y).mp hy
      linarith [show (0 : ℝ) ≤ ((AffineSubspace.radialProjFinset (ZMod p) y E).card : ℝ) from
        Nat.cast_nonneg _]
    change (T.card : ℝ) ≤ _; rw [hT_empty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hT_le : ∀ y ∈ T, ((AffineSubspace.radialProjFinset (ZMod p) y E).card : ℝ) ≤ M :=
      fun y hy ↦ ((mem_radialExceptionalLt_iff (ZMod p) E M y).mp hy).le
    let c₁ : ℝ := c ^ (-((4 : ℝ) / 7)) * N ^ ((3 : ℝ) / 7)
    let A : ℕ := ⌈c₁⌉₊
    have hA2 : 2 ≤ A := by
      have hc_q : c ≤ 1 / 4 :=
        hc_le_inv.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have hinv4 : 4 ≤ c⁻¹ := by have := inv_anti₀ hc_pos hc_q; norm_num at this; exact this
      have hc_gt2 : 2 < c ^ (-((4 : ℝ) / 7)) := by
        have h7 : (c ^ (-((4 : ℝ) / 7))) ^ (7 : ℕ) = c⁻¹ ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le,
            show -((4 : ℝ) / 7) * (7 : ℕ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_pos.le,
            ← Real.inv_rpow hc_pos.le, Real.rpow_natCast]
        by_contra! hle
        linarith [pow_le_pow_left₀ (by positivity) hle 7, pow_le_pow_left₀ (by norm_num) hinv4 4,
          show (2 : ℝ) ^ (7 : ℕ) = 128 by norm_num, show (4 : ℝ) ^ (4 : ℕ) = 256 by norm_num]
      have hc₁_gt2 : 2 < (A : ℝ) :=
        (by dsimp [c₁]; nlinarith [Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 3 / 7 by norm_num)] :
          2 < c₁).trans_le (Nat.le_ceil c₁)
      by_contra! hlt; linarith [show (A : ℝ) ≤ 1 by exact_mod_cast (by omega : A ≤ 1)]
    let L := radialLineSet (ZMod p) E T
    let L₁ := L.filter fun ℓ ↦ ℓ.pointCount E < A
    let L₂ := L.filter fun ℓ ↦ A ≤ ℓ.pointCount E ∧ 2 ≤ radialMult (ZMod p) E T ℓ
    let L₃ := L.filter fun ℓ ↦ A ≤ ℓ.pointCount E ∧ radialMult (ZMod p) E T ℓ = 1
    let w : AffineSubspace (ZMod p) V → ℝ :=
      fun ℓ ↦ (ℓ.pointCount E : ℝ) * (radialMult (ZMod p) E T ℓ : ℝ)
    have hLower : N * t ≤ ∑ ℓ ∈ L, w ℓ := by
      dsimp only [N, t, L, w]
      exact_mod_cast card_mul_le_sum_pointCount_mul_radialMult (ZMod p) hE2 T
    have hPart : ∑ ℓ ∈ L, w ℓ = (∑ ℓ ∈ L₁, w ℓ) + (∑ ℓ ∈ L₂, w ℓ) + ∑ ℓ ∈ L₃, w ℓ := by
      have hd1 : Disjoint L₁ (L₂ ∪ L₃) := Finset.disjoint_left.mpr fun ℓ h₁ h₂₃ ↦ by
        have hlt := (Finset.mem_filter.mp h₁).2
        rcases Finset.mem_union.mp h₂₃ with h₂ | h₃
        · exact absurd (Finset.mem_filter.mp h₂).2.1 (by omega)
        · exact absurd (Finset.mem_filter.mp h₃).2.1 (by omega)
      have hd2 : Disjoint L₂ L₃ := Finset.disjoint_left.mpr fun ℓ h₂ h₃ ↦ by
        have := (Finset.mem_filter.mp h₂).2.2; have := (Finset.mem_filter.mp h₃).2.2; omega
      have hEq : L = L₁ ∪ (L₂ ∪ L₃) := by
        ext ℓ; simp only [L₁, L₂, L₃, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hℓ ↦ ?_, fun h ↦ by rcases h with ⟨hℓ, _⟩ | ⟨hℓ, _⟩ | ⟨hℓ, _⟩ <;> exact hℓ⟩
        have hm := (one_le_radialMult_iff (ZMod p) E T ℓ).mpr hℓ
        by_cases hlt : ℓ.pointCount E < A
        · exact Or.inl ⟨hℓ, hlt⟩
        · by_cases h2 : 2 ≤ radialMult (ZMod p) E T ℓ
          · exact Or.inr (Or.inl ⟨hℓ, by omega, h2⟩)
          · exact Or.inr (Or.inr ⟨hℓ, by omega, by omega⟩)
      rw [hEq, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
    have hBound1 : ∑ ℓ ∈ L₁, w ℓ ≤ c * N * t := by
      have hpt : ∀ ℓ ∈ L₁, w ℓ ≤ c₁ * (radialMult (ZMod p) E T ℓ : ℝ) := fun ℓ hℓ ↦ by
        have hltA := (Finset.mem_filter.mp hℓ).2
        have hle_c₁ : (ℓ.pointCount E : ℝ) ≤ c₁ := by
          by_contra! hgt; exact absurd (Nat.ceil_le.mpr hgt.le) (by omega)
        exact mul_le_mul_of_nonneg_right hle_c₁ (Nat.cast_nonneg _)
      have hsubL₁ : ∑ ℓ ∈ L₁, (radialMult (ZMod p) E T ℓ : ℝ) ≤ M * t :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.cast_nonneg _).trans (sum_radialMult_le_mul (ZMod p) E T hT_le)
      have hc₁M : c₁ * M ≤ c * N :=
        (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ c₁)).trans_eq (by
          dsimp only [c₁]
          calc (c ^ (-((4 : ℝ) / 7)) * N ^ ((3 : ℝ) / 7)) * (c ^ ((11 : ℝ) / 7) * N ^ ((4 : ℝ) / 7))
              = (c ^ (-((4 : ℝ) / 7)) * c ^ ((11 : ℝ) / 7)) *
                  (N ^ ((3 : ℝ) / 7) * N ^ ((4 : ℝ) / 7)) := by ring
            _ = c * N := by rw [← Real.rpow_add hc_pos, ← Real.rpow_add hN_pos]; norm_num)
      calc ∑ ℓ ∈ L₁, w ℓ ≤ c₁ * ∑ ℓ ∈ L₁, (radialMult (ZMod p) E T ℓ : ℝ) :=
            (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ c₁ * (M * t) := mul_le_mul_of_nonneg_left hsubL₁ (by positivity)
        _ ≤ c * N * t := by linarith [mul_le_mul_of_nonneg_right hc₁M ht_nonneg,
            show c₁ * (M * t) = (c₁ * M) * t by ring, show (c * N) * t = c * N * t by ring]
    have hBound2 : ∑ ℓ ∈ L₂, w ℓ ≤ Real.sqrt ((5 : ℝ)⁻¹) * N * t := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq L₂
        (fun ℓ ↦ (ℓ.pointCount E : ℝ)) (fun ℓ ↦ (radialMult (ZMod p) E T ℓ : ℝ))
      have hA_sq_le : ⌈c_sq ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊ ≤ A := by
        refine Nat.ceil_mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hr := Real.rpow_le_rpow (by positivity) (inv_anti₀ hc_pos hc_le_sq)
          (show (0 : ℝ) ≤ 4 / 7 by norm_num)
        rwa [Real.inv_rpow hc_sq_pos.le, Real.inv_rpow hc_pos.le,
          ← Real.rpow_neg hc_sq_pos.le, ← Real.rpow_neg hc_pos.le] at hr
      have hL₂_sub : L₂ ⊆ I_sq.biUnion (AffineSubspace.exactRichLinesFinset (ZMod p) E) :=
        fun ℓ hℓ ↦ by
          obtain ⟨hℓL, hge, _⟩ := Finset.mem_filter.mp hℓ
          have hLine : ℓ.IsLine := isLine_of_mem_radialLineSet hℓL
          have hlt_sq : (ℓ.pointCount E : ℝ) ≤ c_sq * (E.card : ℝ) :=
            (hLineCap ℓ hLine).le.trans (mul_le_mul_of_nonneg_right hc_le_sq hN_pos.le)
          exact Finset.mem_biUnion.mpr
            ⟨ℓ.pointCount E, Finset.mem_Icc.mpr ⟨hA_sq_le.trans hge, Nat.le_floor hlt_sq⟩,
              (AffineSubspace.mem_exactRichLinesFinset_iff (ZMod p) E (ℓ.pointCount E) ℓ).mpr
                ⟨hLine, hA2.trans hge, rfl⟩⟩
      have hDisj : (I_sq : Set ℕ).PairwiseDisjoint
          (AffineSubspace.exactRichLinesFinset (ZMod p) E) := fun k₁ _ k₂ _ hne ↦
        Finset.disjoint_left.mpr fun ℓ h₁ h₂ ↦ hne
          (((AffineSubspace.mem_exactRichLinesFinset_iff (ZMod p) E k₁ ℓ).mp h₁).2.2.symm.trans
            ((AffineSubspace.mem_exactRichLinesFinset_iff (ZMod p) E k₂ ℓ).mp h₂).2.2)
      have hE_sq : ∑ ℓ ∈ L₂, (ℓ.pointCount E : ℝ) ^ 2 ≤ (10 : ℝ)⁻¹ * N ^ 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hL₂_sub
          fun ℓ _ _ ↦ sq_nonneg (ℓ.pointCount E : ℝ)
        rw [Finset.sum_biUnion hDisj] at h1
        have h2 : ∀ k ∈ I_sq,
            ∑ ℓ ∈ AffineSubspace.exactRichLinesFinset (ZMod p) E k, (ℓ.pointCount E : ℝ) ^ 2 =
              (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset (ZMod p) E k).card : ℝ) :=
          fun k _ ↦ by
            have hc : ∀ ℓ ∈ AffineSubspace.exactRichLinesFinset (ZMod p) E k,
                (ℓ.pointCount E : ℝ) ^ 2 = (k : ℝ) ^ 2 := fun ℓ hℓ ↦ by
              rw [((AffineSubspace.mem_exactRichLinesFinset_iff (ZMod p) E k ℓ).mp hℓ).2.2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl h2] at h1; exact h1.trans hSqE
      have hT_sq : ∑ ℓ ∈ L₂, (radialMult (ZMod p) E T ℓ : ℝ) ^ 2 ≤ 2 * t ^ 2 := by
        have hsub2 : L₂ ⊆ L.filter (fun ℓ ↦ 2 ≤ radialMult (ZMod p) E T ℓ) := fun ℓ hℓ ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1, (Finset.mem_filter.mp hℓ).2.2⟩
        have hnat : ∑ ℓ ∈ L.filter (fun ℓ ↦ 2 ≤ radialMult (ZMod p) E T ℓ),
            radialMult (ZMod p) E T ℓ ^ 2 ≤ 2 * T.card ^ 2 :=
          (sum_radialMult_sq_filter_two_le (ZMod p) E T).trans
            (Nat.mul_le_mul_left 2 (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ sq_nonneg _).trans
          (by dsimp only [t]; exact_mod_cast hnat)
      have hProd : (∑ ℓ ∈ L₂, w ℓ) ^ 2 ≤ (Real.sqrt ((5 : ℝ)⁻¹) * N * t) ^ 2 := by
        have hm := mul_le_mul hE_sq hT_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        have hrw : ((10 : ℝ)⁻¹ * N ^ 2) * (2 * t ^ 2) = (Real.sqrt ((5 : ℝ)⁻¹) * N * t) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        exact hCS.trans (hrw ▸ hm)
      have hrhs_nn : 0 ≤ Real.sqrt ((5 : ℝ)⁻¹) * N * t := by positivity
      by_contra! hgt; nlinarith only [hgt, hProd, hrhs_nn]
    have hBound3 : ∑ ℓ ∈ L₃, w ℓ ≤
        C_sdz * N ^ ((11 : ℝ) / 15) * (M * t) ^ ((11 : ℝ) / 15) + C_sdz * N +
          C_sdz * c * N * t := by
      have hL₃_card : (L₃.card : ℝ) ≤ M * t := by
        have h1 : ∀ ℓ ∈ L₃, (1 : ℝ) = (radialMult (ZMod p) E T ℓ : ℝ) := fun ℓ hℓ ↦ by
          simp [(Finset.mem_filter.mp hℓ).2.2]
        have hle : ∑ ℓ ∈ L₃, (radialMult (ZMod p) E T ℓ : ℝ) ≤
            ∑ ℓ ∈ L, (radialMult (ZMod p) E T ℓ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ L)
            fun ℓ _ _ ↦ Nat.cast_nonneg (α := ℝ) (radialMult (ZMod p) E T ℓ)
        have hcard : (L₃.card : ℝ) = ∑ ℓ ∈ L₃, (radialMult (ZMod p) E T ℓ : ℝ) := by
          rw [← Finset.sum_congr rfl h1]; simp
        exact (hcard ▸ hle).trans (sum_radialMult_le_mul (ZMod p) E T hT_le)
      have hEqInc : ∑ ℓ ∈ L₃, w ℓ = (AffineSubspace.incidences E L₃ : ℝ) := by
        rw [AffineSubspace.incidences_def, Nat.cast_sum]
        exact Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [w, (Finset.mem_filter.mp hℓ).2.2]
      have hSDZ := hInc p hdim E L₃
        (fun ℓ hℓ ↦ isLine_of_mem_radialLineSet (Finset.mem_of_mem_filter ℓ hℓ)) hSize
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hL₃_card (by norm_num : (0 : ℝ) ≤ 11 / 15)
      have hM_le_cN : M ≤ c * N := by
        have hc_r : c ^ ((11 : ℝ) / 7) ≤ c ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hc_pos hc_lt.le (by norm_num)
        have hN_r : N ^ ((4 : ℝ) / 7) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        rw [Real.rpow_one] at hc_r hN_r
        exact hM.trans (mul_le_mul hc_r hN_r (Real.rpow_nonneg hN_pos.le _) hc_pos.le)
      have hL₃_le_cNt : (L₃.card : ℝ) ≤ c * N * t :=
        hL₃_card.trans ((mul_le_mul_of_nonneg_right hM_le_cN ht_nonneg).trans_eq (by ring))
      rw [hEqInc]
      have hmul := mul_le_mul_of_nonneg_left hrpow
        (mul_nonneg hC_sdz.le (Real.rpow_nonneg hN_pos.le ((11 : ℝ) / 15)))
      have hSDZ' : (AffineSubspace.incidences E L₃ : ℝ) ≤
          C_sdz * N ^ ((11 : ℝ) / 15) * (L₃.card : ℝ) ^ ((11 : ℝ) / 15) +
            C_sdz * N + C_sdz * (L₃.card : ℝ) := by
        linarith only [hSDZ, show C_sdz * (N ^ ((11 : ℝ) / 15) * (L₃.card : ℝ) ^ ((11 : ℝ) / 15) +
          N + (L₃.card : ℝ)) = C_sdz * N ^ ((11 : ℝ) / 15) * (L₃.card : ℝ) ^ ((11 : ℝ) / 15) +
          C_sdz * N + C_sdz * (L₃.card : ℝ) by ring]
      have hC_l3 := mul_le_mul_of_nonneg_left hL₃_le_cNt hC_sdz.le
      linarith only [hSDZ', hmul, hC_l3, show C_sdz * (c * N * t) = C_sdz * c * N * t by ring]
    have hCoeff : (C_sdz + 1) * c + Real.sqrt ((5 : ℝ)⁻¹) ≤ 3 / 4 := by
      have hden : 0 < C_sdz + 1 := by linarith only [hC_sdz]
      have hc1 : (C_sdz + 1) * c ≤ 1 / 8 :=
        (mul_le_mul_of_nonneg_left hc_le_inv hden.le).trans_eq (by field_simp [hden.ne'])
      linarith only [hc1, Real.sqrt_le_iff.mpr ⟨by norm_num, show (5 : ℝ)⁻¹ ≤ (1 / 2) ^ 2 by
        norm_num⟩]
    have hMain : N * t ≤ 4 * C_sdz * N ^ ((11 : ℝ) / 15) * (M * t) ^ ((11 : ℝ) / 15) +
        4 * C_sdz * N := by
      have hnt := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hN_pos.le ht_nonneg)
      have hLin : c * N * t + Real.sqrt ((5 : ℝ)⁻¹) * N * t + C_sdz * c * N * t ≤
          3 / 4 * (N * t) :=
        (eq_of_sub_eq_zero (by ring :
          c * N * t + Real.sqrt ((5 : ℝ)⁻¹) * N * t + C_sdz * c * N * t -
            ((C_sdz + 1) * c + Real.sqrt ((5 : ℝ)⁻¹)) * (N * t) = 0)).trans_le hnt
      linarith only [hLower, hPart, hBound1, hBound2, hBound3, hLin]
    by_cases ht_small : t ≤ 8 * C_sdz
    · have hMax := le_max_left (8 * C_sdz) ((8 * C_sdz) ^ ((15 : ℝ) / 4))
      have hPowNN : 0 ≤ M ^ ((11 : ℝ) / 4) * N⁻¹ :=
        mul_nonneg (Real.rpow_nonneg hM0 _) (inv_nonneg.mpr hN_pos.le)
      exact (ht_small.trans hMax).trans
        (le_mul_of_one_le_right hC_pos.le (le_add_of_nonneg_of_le hPowNN le_rfl))
    · push Not at ht_small
      have ht_pos : 0 < t := by linarith only [hC_sdz, ht_small]
      have h4C : 4 * C_sdz * N ≤ (1 / 2 : ℝ) * (N * t) := by
        have hmul := mul_le_mul_of_nonneg_left ht_small.le hN_pos.le
        linarith only [hmul, show N * (8 * C_sdz) = 2 * (4 * C_sdz * N) by ring]
      have hHalf : N * t ≤ 8 * C_sdz * N ^ ((11 : ℝ) / 15) * (M * t) ^ ((11 : ℝ) / 15) := by
        linarith only [hMain, h4C]
      have hN4 : 0 < N ^ ((4 : ℝ) / 15) := Real.rpow_pos_of_pos hN_pos _
      have hN11t11 : 0 < N ^ ((11 : ℝ) / 15) * t ^ ((11 : ℝ) / 15) :=
        mul_pos (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos ht_pos _)
      have hCancel : t ^ ((4 : ℝ) / 15) * N ^ ((4 : ℝ) / 15) ≤ 8 * C_sdz * M ^ ((11 : ℝ) / 15) := by
        refine le_of_mul_le_mul_right ?_ hN11t11
        have hlhs : (t ^ ((4 : ℝ) / 15) * N ^ ((4 : ℝ) / 15)) *
            (N ^ ((11 : ℝ) / 15) * t ^ ((11 : ℝ) / 15)) = N * t := by
          calc (t ^ ((4 : ℝ) / 15) * N ^ ((4 : ℝ) / 15)) *
                (N ^ ((11 : ℝ) / 15) * t ^ ((11 : ℝ) / 15))
              = (N ^ ((4 : ℝ) / 15) * N ^ ((11 : ℝ) / 15)) *
                  (t ^ ((4 : ℝ) / 15) * t ^ ((11 : ℝ) / 15)) := by ring
            _ = N * t := by rw [← Real.rpow_add hN_pos, ← Real.rpow_add ht_pos]; norm_num
        have hrhs : (8 * C_sdz * M ^ ((11 : ℝ) / 15)) *
            (N ^ ((11 : ℝ) / 15) * t ^ ((11 : ℝ) / 15)) =
            8 * C_sdz * N ^ ((11 : ℝ) / 15) * (M * t) ^ ((11 : ℝ) / 15) := by
          rw [Real.mul_rpow hM_pos.le ht_pos.le]; ring
        rw [hlhs, hrhs]; exact hHalf
      have ht_div : t ^ ((4 : ℝ) / 15) ≤
          (8 * C_sdz * M ^ ((11 : ℝ) / 15)) * (N ^ ((4 : ℝ) / 15))⁻¹ :=
        (by field_simp [hN4.ne'] : t ^ ((4 : ℝ) / 15) =
          (t ^ ((4 : ℝ) / 15) * N ^ ((4 : ℝ) / 15)) * (N ^ ((4 : ℝ) / 15))⁻¹).trans_le
          (mul_le_mul_of_nonneg_right hCancel (inv_nonneg.mpr hN4.le))
      have hrpow15 := Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) ht_div
        (show (0 : ℝ) ≤ 15 / 4 by norm_num)
      have hlhs15 : (t ^ ((4 : ℝ) / 15)) ^ ((15 : ℝ) / 4) = t := by
        rw [← Real.rpow_mul ht_pos.le]; norm_num
      have hM11_nn : 0 ≤ M ^ ((11 : ℝ) / 15) := Real.rpow_nonneg hM_pos.le _
      have hrhs15 : ((8 * C_sdz * M ^ ((11 : ℝ) / 15)) * (N ^ ((4 : ℝ) / 15))⁻¹) ^
            ((15 : ℝ) / 4) = (8 * C_sdz) ^ ((15 : ℝ) / 4) * (M ^ ((11 : ℝ) / 4) * N⁻¹) := by
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by norm_num) hC_sdz.le) hM11_nn)
            (inv_nonneg.mpr hN4.le),
          Real.mul_rpow (mul_nonneg (by norm_num) hC_sdz.le) hM11_nn, ← Real.rpow_mul hM_pos.le,
          Real.inv_rpow hN4.le, ← Real.rpow_mul hN_pos.le]; norm_num; ring
      rw [hlhs15, hrhs15] at hrpow15
      have hMax := le_max_right (8 * C_sdz) ((8 * C_sdz) ^ ((15 : ℝ) / 4))
      have hPowNN : 0 ≤ M ^ ((11 : ℝ) / 4) * N⁻¹ :=
        mul_nonneg (Real.rpow_nonneg hM_pos.le _) (inv_nonneg.mpr hN_pos.le)
      exact hrpow15.trans ((mul_le_mul_of_nonneg_right hMax hPowNN).trans
        (by rw [mul_add, mul_one]; exact le_add_of_le_of_nonneg le_rfl hC_pos.le))

/-- Prime-field planar radial projection theorem in `Fin 2 → ZMod p` under `|E| ≤ p ^ (8/5)` and
`0 ≤ M ≤ c ^ (11/7) * |E| ^ (4/7)`. -/
theorem card_radialExceptionalLt_prime_le :
    ∃ (c C : ℝ), 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (Fin 2 → ZMod p)) (M : ℝ),
        (E.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
        (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) →
        0 ≤ M → M ≤ c ^ ((11 : ℝ) / 7) * (E.card : ℝ) ^ ((4 : ℝ) / 7) →
        ((radialExceptionalLt (ZMod p) E M).card : ℝ) ≤
          C * (M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ + 1) := by
  obtain ⟨c, C, hc_pos, hc_lt, hC_pos, hB⟩ :=
    card_radialExceptionalLt_prime_le_of_finrank_two (C₀ := 1) one_pos
  exact ⟨c, C, hc_pos, hc_lt, hC_pos, fun p _ E M hS hL hM0 hM ↦
    hB p (by simp) E M (by simpa using hS) hL hM0 hM⟩

/-- Pure-term prime-field planar radial projection bound in the large-threshold regime
`|E| ≤ M ^ (11/4)` over any `2`-dimensional vector space over `ZMod p`. -/
theorem card_radialExceptionalLt_prime_lt_of_card_le_rpow_of_finrank_two {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (c C' : ℝ), 0 < c ∧ c < 1 ∧ 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V],
        Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V) (M : ℝ),
          (E.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
          (∀ ℓ : AffineSubspace (ZMod p) V, ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) →
          0 ≤ M → M ≤ c ^ ((11 : ℝ) / 7) * (E.card : ℝ) ^ ((4 : ℝ) / 7) →
          (E.card : ℝ) ≤ M ^ ((11 : ℝ) / 4) →
          ((radialExceptionalLt (ZMod p) E M).card : ℝ) <
            C' * M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ := by
  obtain ⟨c, C, hc_pos, hc_lt, hC_pos, hB⟩ := card_radialExceptionalLt_prime_le_of_finrank_two hC₀
  refine ⟨c, 2 * C + 1, hc_pos, hc_lt, by positivity,
    fun p _ V _ _ _ hdim E M hSize hLineCap hM0 hM hEM ↦ ?_⟩
  have hLe := hB p hdim E M hSize hLineCap hM0 hM
  have hE2 := two_le_card_of_forall_isLine_pointCount_lt_prime hdim hc_lt hLineCap
  have hN_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hOne : 1 ≤ M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ := by
    simpa [mul_inv_cancel₀ hN_pos.ne'] using
      mul_le_mul_of_nonneg_right hEM (inv_nonneg.mpr hN_pos.le)
  linarith [mul_le_mul_of_nonneg_left hOne hC_pos.le,
    show (2 * C + 1) * M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ =
      2 * C * (M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹) + M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ by ring]

/-- Pure-term prime-field planar radial projection bound in `Fin 2 → ZMod p` under
`0 ≤ M ≤ c ^ (11/7) * |E| ^ (4/7)` and `|E| ≤ M ^ (11/4)`. -/
theorem card_radialExceptionalLt_prime_lt_of_card_le_rpow :
    ∃ (c C' : ℝ), 0 < c ∧ c < 1 ∧ 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (Fin 2 → ZMod p)) (M : ℝ),
        (E.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
        (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) →
        0 ≤ M → M ≤ c ^ ((11 : ℝ) / 7) * (E.card : ℝ) ^ ((4 : ℝ) / 7) →
        (E.card : ℝ) ≤ M ^ ((11 : ℝ) / 4) →
        ((radialExceptionalLt (ZMod p) E M).card : ℝ) <
          C' * M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ := by
  obtain ⟨c, C', hc_pos, hc_lt, hC'_pos, hB⟩ :=
    card_radialExceptionalLt_prime_lt_of_card_le_rpow_of_finrank_two (C₀ := 1) one_pos
  exact ⟨c, C', hc_pos, hc_lt, hC'_pos, fun p _ E M hS hL hM0 hM hEM ↦
    hB p (by simp) E M (by simpa using hS) hL hM0 hM hEM⟩

/-! ### 4. Prime-Field Visibility Corollary, Star-of-Rays Counterexample, and Grid Witness -/

/-- Prime-field planar visibility corollary: for every `C₀ > 0`, there exist `0 < c < 1` and
`0 < c_vis` such that every `E ⊆ Fin 2 → ZMod p` with `|E| ≤ C₀ * p ^ (8/5)` and fewer than
`c * |E|` points per line contains `y ∈ E` with `|π^y(E)| ≥ c_vis * |E| ^ (4/7)`. -/
theorem exists_mem_card_radialProj_ge_rpow_four_sevenths {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (c c_vis : ℝ), 0 < c ∧ c < 1 ∧ 0 < c_vis ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (Fin 2 → ZMod p)),
        (E.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
        (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) →
        ∃ y ∈ E, c_vis * (E.card : ℝ) ^ ((4 : ℝ) / 7) ≤
          ((AffineSubspace.radialProjFinset (ZMod p) y E).card : ℝ) := by
  obtain ⟨c, C, hc_pos, hc_lt, hC_pos, hBound⟩ :=
    card_radialExceptionalLt_prime_le_of_finrank_two hC₀
  let c_vis : ℝ := min (c ^ ((11 : ℝ) / 7)) (1 / (2 * C + 2))
  have hc_vis_pos : 0 < c_vis := lt_min (by positivity) (by positivity)
  have hc_vis_le_c : c_vis ≤ c ^ ((11 : ℝ) / 7) := min_le_left _ _
  have hc_vis_le_inv : c_vis ≤ 1 / (2 * C + 2) := min_le_right _ _
  have hc_vis_le_one : c_vis ≤ 1 :=
    hc_vis_le_inv.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  refine ⟨c, c_vis, hc_pos, hc_lt, hc_vis_pos, fun p _ E hSize hLineCap ↦ ?_⟩
  have hE2 : 2 ≤ E.card :=
    two_le_card_of_forall_isLine_pointCount_lt_prime (by simp) hc_lt hLineCap
  let N : ℝ := (E.card : ℝ)
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ E.card)
  have hN_pos : 0 < N := by linarith
  have hN_rpow_le : N ^ ((4 : ℝ) / 7) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 (show (4 : ℝ) / 7 ≤ 1 by norm_num)
  by_cases hSmall : N ≤ 2 * C + 2
  · obtain ⟨y, hyE, x, hxE, hyx⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
    have hmem : line[ZMod p, y, x] ∈ AffineSubspace.radialProjFinset (ZMod p) y E :=
      (AffineSubspace.mem_radialProjFinset_iff (ZMod p) y E line[ZMod p, y, x]).mpr
        ⟨AffineSubspace.isLine_affineSpan_pair hyx, left_mem_affineSpan_pair (ZMod p) y x,
          x, hxE, hyx.symm, right_mem_affineSpan_pair (ZMod p) y x⟩
    have hle1 : c_vis * N ^ ((4 : ℝ) / 7) ≤ 1 :=
      (mul_le_mul hc_vis_le_inv (hN_rpow_le.trans hSmall) (by positivity)
        (by positivity)).trans_eq (one_div_mul_cancel (by positivity))
    exact ⟨y, hyE, hle1.trans (by exact_mod_cast Finset.one_le_card.mpr ⟨line[ZMod p, y, x], hmem⟩)⟩
  · push Not at hSmall; by_contra! hAllLt
    let M : ℝ := c_vis * N ^ ((4 : ℝ) / 7)
    have hLe := hBound p (by simp) E M hSize hLineCap (by positivity)
      (mul_le_mul_of_nonneg_right hc_vis_le_c (by positivity))
    have hCard_le : N ≤ ((radialExceptionalLt (ZMod p) E M).card : ℝ) := by
      dsimp only [N]
      exact_mod_cast Finset.card_le_card fun y hy ↦
        (mem_radialExceptionalLt_iff (ZMod p) E M y).mpr (hAllLt y hy)
    have hM_term : M ^ ((11 : ℝ) / 4) * N⁻¹ ≤ (1 / (2 * C + 2)) * N := by
      have hEq : M ^ ((11 : ℝ) / 4) * N⁻¹ = c_vis ^ ((11 : ℝ) / 4) * N ^ ((4 : ℝ) / 7) := by
        dsimp only [M]
        rw [Real.mul_rpow hc_vis_pos.le (by positivity), ← Real.rpow_mul hN_pos.le,
          show (4 : ℝ) / 7 * (11 / 4) = 11 / 7 by norm_num, mul_assoc, ← Real.rpow_neg_one N,
          ← Real.rpow_add hN_pos]; norm_num
      have h1 : c_vis ^ ((11 : ℝ) / 4) ≤ c_vis ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hc_vis_pos hc_vis_le_one (by norm_num)
      rw [Real.rpow_one] at h1
      rw [hEq]; exact mul_le_mul (h1.trans hc_vis_le_inv) hN_rpow_le (by positivity) (by positivity)
    have hpos_den : 0 < 2 * C + 2 := by positivity
    have hmul_eq : (2 * C + 2) * (C * ((1 / (2 * C + 2)) * N + 1)) =
        C * N + 2 * C ^ 2 + 2 * C := by field_simp [hpos_den.ne']; ring
    nlinarith

private lemma lt_cast_of_ceil_add_one_le_prime {x : ℝ} {n : ℕ} (h : Nat.ceil x + 1 ≤ n) :
    x < (n : ℝ) :=
  (Nat.le_ceil x).trans_lt (by exact_mod_cast (by omega : Nat.ceil x < n))

private lemma le_rpow_eleven_four_sevenths {M c X : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hX : 0 ≤ X)
    (h : M ^ (7 : ℕ) ≤ c ^ (11 : ℕ) * X ^ (4 : ℕ)) :
    M ≤ c ^ ((11 : ℝ) / 7) * X ^ ((4 : ℝ) / 7) := by
  have hr := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 7 by norm_num)
  have hl : (M ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
  have hr' : (c ^ (11 : ℕ) * X ^ (4 : ℕ)) ^ ((1 : ℝ) / 7) =
      c ^ ((11 : ℝ) / 7) * X ^ ((4 : ℝ) / 7) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_mul hX]; norm_num
  rwa [hl, hr'] at hr

private def zmodPt (p : ℕ) (x y : ZMod p) : Fin 2 → ZMod p := fun i ↦ if i = 0 then x else y

private noncomputable def zmodSlopeLine (p : ℕ) (a b : ZMod p) :
    AffineSubspace (ZMod p) (Fin 2 → ZMod p) :=
  line[ZMod p, zmodPt p 0 b, zmodPt p 1 (a + b)]

private lemma zmodSlopeLine_isLine {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (zmodSlopeLine p a b).IsLine :=
  AffineSubspace.isLine_affineSpan_pair fun h ↦ zero_ne_one (α := ZMod p) (congrFun h 0)

private lemma mem_zmodSlopeLine_iff {p : ℕ} [Fact p.Prime] (a b : ZMod p) (q : Fin 2 → ZMod p) :
    q ∈ zmodSlopeLine p a b ↔ q 1 = a * q 0 + b := by
  constructor
  · intro hq
    have hdir := AffineSubspace.vsub_mem_direction hq
      (left_mem_affineSpan_pair (ZMod p) (zmodPt p 0 b) _)
    rw [zmodSlopeLine, direction_affineSpan, vectorSpan_pair] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    have h0 := congrFun ht 0; have h1 := congrFun ht 1
    simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zmodPt, ↓reduceIte,
      one_ne_zero] at h0 h1
    have hq0 : q 0 = -t := by simpa using h0.symm
    have hq1 : q 1 = t * (b - (a + b)) + b := eq_add_of_sub_eq h1.symm
    rw [hq0, hq1]; ring
  · intro hq1
    have hsub : q -ᵥ zmodPt p 0 b = (-q 0) • (zmodPt p 0 b -ᵥ zmodPt p 1 (a + b)) := by
      ext i; fin_cases i <;> simp [zmodPt, hq1]; ring
    rw [zmodSlopeLine, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair (ZMod p) (zmodPt p 0 b) _) q,
      direction_affineSpan, vectorSpan_pair, hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma natCast_eq_iff_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p) :
    (a : ZMod p) = (b : ZMod p) ↔ a = b :=
  ⟨fun h ↦ by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv, fun h ↦ h ▸ rfl⟩

private lemma natCast_ne_zero_of_pos_lt {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkp, ZMod.val_zero] at hv; omega

private def primeStarPt (p : ℕ) (jk : ℕ × ℕ) : Fin 2 → ZMod p :=
  zmodPt p (jk.2 : ZMod p) ((jk.2 : ZMod p) * (jk.1 : ZMod p))

private lemma primeStarPt_mem_ray_iff {p j₁ j₂ k : ℕ} [Fact p.Prime]
    (hj₁ : j₁ < p) (hj₂ : j₂ < p) (hk1 : 1 ≤ k) (hkp : k < p) :
    primeStarPt p (j₁, k) ∈ zmodSlopeLine p (j₂ : ZMod p) 0 ↔ j₁ = j₂ := by
  rw [mem_zmodSlopeLine_iff]; simp only [primeStarPt, zmodPt, one_ne_zero, ↓reduceIte, add_zero]
  refine ⟨fun h ↦ (natCast_eq_iff_of_lt hj₁ hj₂).mp ?_, fun h ↦ by subst h; ring⟩
  exact mul_left_cancel₀ (natCast_ne_zero_of_pos_lt hk1 hkp) (h.trans (mul_comm _ _))

private lemma eq_zmodSlopeLine_of_mem {p : ℕ} [Fact p.Prime]
    {ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p)} (hℓ : ℓ.IsLine) {a b : ZMod p}
    {q₁ q₂ : Fin 2 → ZMod p} (hne : q₁ ≠ q₂) (hq₁ℓ : q₁ ∈ ℓ) (hq₂ℓ : q₂ ∈ ℓ)
    (hq₁R : q₁ ∈ zmodSlopeLine p a b) (hq₂R : q₂ ∈ zmodSlopeLine p a b) :
    ℓ = zmodSlopeLine p a b :=
  (hℓ.eq_affineSpan_pair hq₁ℓ hq₂ℓ hne).symm.trans
    ((zmodSlopeLine_isLine a b).eq_affineSpan_pair hq₁R hq₂R hne)

private lemma primeStarPt_injOn {p m R : ℕ} [Fact p.Prime] (hm : m < p) (hR : R < p) :
    Set.InjOn (primeStarPt p)
      (((Finset.Icc 1 m ×ˢ Finset.Icc 1 R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
  rintro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ heq
  obtain ⟨hj₁, hk₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
  obtain ⟨hj₂, hk₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
  have h0 := congrFun heq 0; have h1 := congrFun heq 1
  simp only [primeStarPt, zmodPt, ↓reduceIte, one_ne_zero] at h0 h1
  have hk_eq : k₁ = k₂ := (natCast_eq_iff_of_lt ((Finset.mem_Icc.mp hk₁).2.trans_lt hR)
    ((Finset.mem_Icc.mp hk₂).2.trans_lt hR)).mp h0
  subst hk_eq
  exact Prod.ext ((natCast_eq_iff_of_lt ((Finset.mem_Icc.mp hj₁).2.trans_lt hm)
    ((Finset.mem_Icc.mp hj₂).2.trans_lt hm)).mp (mul_left_cancel₀
      (natCast_ne_zero_of_pos_lt (Finset.mem_Icc.mp hk₁).1 ((Finset.mem_Icc.mp hk₁).2.trans_lt hR))
      h1)) rfl

/-- Star-of-rays counterexample in `Fin 2 → ZMod p`: for every `c > 0` and `C : ℝ`, there exist a
prime `p`, `E ⊆ Fin 2 → ZMod p`, and `M ≥ 3` satisfying `|E| ≤ p ^ (8/5)`, `ℓ.pointCount E < c |E|`
for all lines `ℓ`, and `M ≤ c ^ (11/7) * |E| ^ (4/7)`, while `radialExceptionalLt = {0}` has
cardinality `1 > C * (M ^ (11/4) * |E|⁻¹)`. -/
theorem counterexample_primefields2D_without_additive_one {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ (p : ℕ) (hp : Fact p.Prime), let _ := hp
      ∃ (E : Finset (Fin 2 → ZMod p)) (M : ℕ), 3 ≤ M ∧
        (E.card : ℝ) ≤ (p : ℝ) ∧ (E.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) ∧
        (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) ∧
        (M : ℝ) ≤ c ^ ((11 : ℝ) / 7) * (E.card : ℝ) ^ ((4 : ℝ) / 7) ∧
        radialExceptionalLt (ZMod p) E (M : ℝ) = {0} ∧
        C * ((M : ℝ) ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹) <
          ((radialExceptionalLt (ZMod p) E (M : ℝ)).card : ℝ) := by
  classical
  let m : ℕ := Nat.ceil (2 / c) + 2
  let M : ℕ := m + 1
  let R : ℕ := max M (max (Nat.ceil (2 / c) + 1)
    (max (Nat.ceil ((M : ℝ) ^ 7 / c ^ 11) + 1) (Nat.ceil (C * (M : ℝ) ^ ((11 : ℝ) / 4)) + 1)))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (m * R + 3)
  let hp : Fact p.Prime := ⟨hp_prime⟩
  let E : Finset (Fin 2 → ZMod p) := (Finset.Icc 1 m ×ˢ Finset.Icc 1 R).image (primeStarPt p)
  let ray : ℕ → AffineSubspace (ZMod p) (Fin 2 → ZMod p) := fun j ↦ zmodSlopeLine p (j : ZMod p) 0
  have hm2 : 2 ≤ m := by omega
  have hM3 : 3 ≤ M := by omega
  have hMR : M ≤ R := le_max_left _ _
  have hm_lt_p : m < p := by nlinarith
  have hR_lt_p : R < p := by nlinarith
  have hE_card : E.card = m * R := by
    rw [Finset.card_image_of_injOn (primeStarPt_injOn hm_lt_p hR_lt_p), Finset.card_product]; simp
  have h0_ray : ∀ j, (0 : Fin 2 → ZMod p) ∈ ray j := fun j ↦
    (mem_zmodSlopeLine_iff (j : ZMod p) 0 0).mpr (by simp)
  have hSelf_ray : ∀ {j k : ℕ}, j ≤ m → 1 ≤ k → k ≤ R → primeStarPt p (j, k) ∈ ray j :=
    fun {j k} hj hk1 hkR ↦ (primeStarPt_mem_ray_iff (hj.trans_lt hm_lt_p) (hj.trans_lt hm_lt_p)
      hk1 (hkR.trans_lt hR_lt_p)).mpr rfl
  have hLine_max : ∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
      ℓ.IsLine → ℓ.pointCount E ≤ max m R := fun ℓ hℓ ↦ by
    by_cases h0 : (0 : Fin 2 → ZMod p) ∈ ℓ
    · by_cases hne : (E.filter (· ∈ ℓ)).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        obtain ⟨hq₀E, hq₀ℓ⟩ := Finset.mem_filter.mp hq₀
        obtain ⟨⟨j₀, k₀⟩, hjk₀, rfl⟩ := Finset.mem_image.mp hq₀E
        obtain ⟨hj₀, hk₀⟩ := Finset.mem_product.mp hjk₀
        have hq₀_ne : (0 : Fin 2 → ZMod p) ≠ primeStarPt p (j₀, k₀) := fun h ↦
          natCast_ne_zero_of_pos_lt (Finset.mem_Icc.mp hk₀).1
            ((Finset.mem_Icc.mp hk₀).2.trans_lt hR_lt_p) (congrFun h 0).symm
        have hℓ_eq := eq_zmodSlopeLine_of_mem hℓ hq₀_ne h0 hq₀ℓ (h0_ray j₀)
          (hSelf_ray (Finset.mem_Icc.mp hj₀).2 (Finset.mem_Icc.mp hk₀).1 (Finset.mem_Icc.mp hk₀).2)
        have hSub : E.filter (· ∈ ℓ) ⊆ (Finset.Icc 1 R).image (fun k ↦ primeStarPt p (j₀, k)) :=
          fun q hq ↦ by
            obtain ⟨hqE, hqℓ⟩ := Finset.mem_filter.mp hq
            obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hqE
            obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
            have hj_eq : j = j₀ := (primeStarPt_mem_ray_iff
              ((Finset.mem_Icc.mp hj).2.trans_lt hm_lt_p)
              ((Finset.mem_Icc.mp hj₀).2.trans_lt hm_lt_p)
              (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans_lt hR_lt_p)).mp
              (hℓ_eq ▸ hqℓ)
            subst hj_eq; exact Finset.mem_image_of_mem _ hk
        rw [AffineSubspace.pointCount_def]
        exact ((Finset.card_le_card hSub).trans (Finset.card_image_le.trans (by simp))).trans
          (le_max_right m R)
      · rw [AffineSubspace.pointCount_def, Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    · let S : ℕ → Finset (Fin 2 → ZMod p) :=
        fun j ↦ ((Finset.Icc 1 R).image (fun k ↦ primeStarPt p (j, k))).filter (· ∈ ℓ)
      have hSub : E.filter (· ∈ ℓ) ⊆ (Finset.Icc 1 m).biUnion S := fun q hq ↦ by
        obtain ⟨hqE, hqℓ⟩ := Finset.mem_filter.mp hq
        obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hqE
        exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_product.mp hjk).1,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hjk).2, hqℓ⟩⟩
      have hCard1 : ∀ j ∈ Finset.Icc 1 m, (S j).card ≤ 1 := fun j hj ↦
        Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
          by_contra hne
          obtain ⟨hq₁R, hq₁ℓ⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨hq₂R, hq₂ℓ⟩ := Finset.mem_filter.mp hq₂
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hq₁R
          obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hq₂R
          exact h0 (eq_zmodSlopeLine_of_mem hℓ hne hq₁ℓ hq₂ℓ
            (hSelf_ray (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk₁).1 (Finset.mem_Icc.mp hk₁).2)
            (hSelf_ray (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk₂).1 (Finset.mem_Icc.mp hk₂).2)
            ▸ h0_ray j)
      rw [AffineSubspace.pointCount_def]
      exact ((Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum hCard1).trans (by simp)))).trans (le_max_left m R)
  have hExc_eq : radialExceptionalLt (ZMod p) E (M : ℝ) = {0} := by
    ext y; rw [mem_radialExceptionalLt_iff, Finset.mem_singleton]; constructor
    · intro hyM; by_contra hy0
      have hj_ex : ∃ j ∈ Finset.Icc 1 m, y ∉ ray j := by
        by_cases hy1 : y ∈ ray 1
        · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hm2⟩, fun hy2 ↦ hy0 ?_⟩
          rw [mem_zmodSlopeLine_iff] at hy1 hy2; simp only [add_zero] at hy1 hy2
          have hy0_eq : y 0 = 0 := by
            calc y 0 = ((2 : ℕ) : ZMod p) * y 0 - ((1 : ℕ) : ZMod p) * y 0 := by push_cast; ring
              _ = y 1 - y 1 := by rw [← hy2, ← hy1]
              _ = 0 := sub_self _
          have hy1_eq : y 1 = 0 := by rw [hy1, hy0_eq, mul_zero]
          ext i; fin_cases i <;> assumption
        · exact ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hy1⟩
      obtain ⟨j, hj, hy_not_ray⟩ := hj_ex
      let g : ℕ → AffineSubspace (ZMod p) (Fin 2 → ZMod p) :=
        fun k ↦ line[ZMod p, y, primeStarPt p (j, k)]
      have hg_mem : ∀ k ∈ Finset.Icc 1 R, g k ∈ AffineSubspace.radialProjFinset (ZMod p) y E :=
        fun k hk ↦ by
          have hp_ray := hSelf_ray (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk).1
            (Finset.mem_Icc.mp hk).2
          have hne : y ≠ primeStarPt p (j, k) := fun heq ↦ hy_not_ray (heq ▸ hp_ray)
          exact (AffineSubspace.mem_radialProjFinset_iff (ZMod p) y E (g k)).mpr
            ⟨AffineSubspace.isLine_affineSpan_pair hne, left_mem_affineSpan_pair (ZMod p) y _,
              primeStarPt p (j, k), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hj, hk⟩),
              hne.symm, right_mem_affineSpan_pair (ZMod p) y _⟩
      have hg_inj : Set.InjOn g (Finset.Icc 1 R : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
        by_contra hkne
        have hp_ne : primeStarPt p (j, k₁) ≠ primeStarPt p (j, k₂) := fun hp_eq ↦
          hkne (congrArg Prod.snd (primeStarPt_injOn hm_lt_p hR_lt_p
            (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hj, hk₁⟩))
            (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hj, hk₂⟩)) hp_eq))
        have hp₁_ray := hSelf_ray (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk₁).1
          (Finset.mem_Icc.mp hk₁).2
        have hp₂_ray := hSelf_ray (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk₂).1
          (Finset.mem_Icc.mp hk₂).2
        have hp₂_mem : primeStarPt p (j, k₂) ∈ g k₁ := by
          rw [heq]; exact right_mem_affineSpan_pair (ZMod p) y _
        have hne₁ : y ≠ primeStarPt p (j, k₁) := fun hy_eq ↦ hy_not_ray (hy_eq ▸ hp₁_ray)
        exact hy_not_ray (by
          have hEq := eq_zmodSlopeLine_of_mem (AffineSubspace.isLine_affineSpan_pair hne₁)
            hp_ne (right_mem_affineSpan_pair (ZMod p) y _) hp₂_mem hp₁_ray hp₂_ray
          dsimp only [ray]
          rw [← hEq]
          exact left_mem_affineSpan_pair (ZMod p) y _)
      have hcard_ge : R ≤ (AffineSubspace.radialProjFinset (ZMod p) y E).card := by
        simpa using Finset.card_le_card_of_injOn g hg_mem hg_inj
      linarith [show (M : ℝ) ≤ ((AffineSubspace.radialProjFinset (ZMod p) y E).card : ℝ) from
        by exact_mod_cast hMR.trans hcard_ge]
    · rintro rfl
      have hSub : AffineSubspace.radialProjFinset (ZMod p) 0 E ⊆ (Finset.Icc 1 m).image ray :=
        fun ℓ hℓ ↦ by
          obtain ⟨hLine, h0ℓ, q, hqE, hq0, hqℓ⟩ :=
            (AffineSubspace.mem_radialProjFinset_iff (ZMod p) (0 : Fin 2 → ZMod p) E ℓ).mp hℓ
          obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hqE
          obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
          exact eq_zmodSlopeLine_of_mem hLine hq0.symm h0ℓ hqℓ (h0_ray j)
            (hSelf_ray (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2) ▸
            Finset.mem_image_of_mem _ hj
      have hcard_le : (AffineSubspace.radialProjFinset (ZMod p) 0 E).card ≤ m :=
        (Finset.card_le_card hSub).trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast (show (AffineSubspace.radialProjFinset (ZMod p) 0 E).card < m + 1 by omega)
  have hc_m : 1 < c * (m : ℝ) := by
    linarith [(div_lt_iff₀ hc).mp
      (lt_cast_of_ceil_add_one_le_prime (x := 2 / c) (n := m) (by omega))]
  have hc_R : 1 < c * (R : ℝ) := by
    linarith [(div_lt_iff₀ hc).mp
      (lt_cast_of_ceil_add_one_le_prime (x := 2 / c) (n := R) (by omega))]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hE_cast : (E.card : ℝ) = (m : ℝ) * (R : ℝ) := by rw [hE_card, Nat.cast_mul]
  refine ⟨p, hp, E, M, hM3, ?_, ?_, fun ℓ hℓ ↦ ?_, ?_, hExc_eq, ?_⟩
  · have hEp : (E.card : ℝ) ≤ (p : ℝ) := by rw [hE_card]; exact_mod_cast (by omega : m * R ≤ p)
    exact hEp
  · have hEp : (E.card : ℝ) ≤ (p : ℝ) := by rw [hE_card]; exact_mod_cast (by omega : m * R ≤ p)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    exact hEp.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (show (1 : ℝ) ≤ 8 / 5 by norm_num))
  · have hle : (ℓ.pointCount E : ℝ) ≤ max (m : ℝ) (R : ℝ) := by
      rw [← Nat.cast_max]; exact_mod_cast hLine_max ℓ hℓ
    rw [hE_cast]; exact hle.trans_lt (max_lt (by nlinarith) (by nlinarith))
  · rw [hE_cast]
    have hM7_div : (M : ℝ) ^ 7 / c ^ 11 < (R : ℝ) := lt_cast_of_ceil_add_one_le_prime
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hM7_le : (M : ℝ) ^ (7 : ℕ) ≤ c ^ (11 : ℕ) * (R : ℝ) := by
      linarith [(div_lt_iff₀ (pow_pos hc 11)).mp hM7_div,
        show (R : ℝ) * c ^ 11 = c ^ 11 * (R : ℝ) by ring]
    have hR_pow : (R : ℝ) ≤ ((m : ℝ) * (R : ℝ)) ^ (4 : ℕ) :=
      (by nlinarith : (R : ℝ) ≤ (m : ℝ) * (R : ℝ)).trans
        (le_self_pow₀ (by nlinarith : 1 ≤ (m : ℝ) * (R : ℝ)) (by omega))
    exact le_rpow_eleven_four_sevenths (Nat.cast_nonneg M) hc (by positivity)
      (hM7_le.trans (mul_le_mul_of_nonneg_left hR_pow (by positivity)))
  · rw [hExc_eq, Finset.card_singleton, Nat.cast_one, hE_cast]
    have hCM_lt : C * (M : ℝ) ^ ((11 : ℝ) / 4) < (R : ℝ) := lt_cast_of_ceil_add_one_le_prime
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hE_pos : 0 < (m : ℝ) * (R : ℝ) := mul_pos hm_pos hR_pos
    have hlt := mul_lt_mul_of_pos_right
      (show C * (M : ℝ) ^ ((11 : ℝ) / 4) < (m : ℝ) * (R : ℝ) by nlinarith) (inv_pos.mpr hE_pos)
    linarith [mul_inv_cancel₀ hE_pos.ne',
      show C * ((M : ℝ) ^ ((11 : ℝ) / 4) * ((m : ℝ) * (R : ℝ))⁻¹) =
        (C * (M : ℝ) ^ ((11 : ℝ) / 4)) * ((m : ℝ) * (R : ℝ))⁻¹ by ring]

/-- Refutation of the unguarded pure-term bound `|radialExceptionalLt| ≤ C * (M ^ (11/4) * |E|⁻¹)`
over `Fin 2 → ZMod p` without `+ 1` or `|E| ≤ M ^ (11/4)`. -/
theorem not_exists_consts_card_radialExceptionalLt_prime_le_pure :
    ¬ ∃ (c C : ℝ), 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (Fin 2 → ZMod p)) (M : ℝ),
        (E.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
        (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) →
        0 ≤ M → M ≤ c ^ ((11 : ℝ) / 7) * (E.card : ℝ) ^ ((4 : ℝ) / 7) →
        ((radialExceptionalLt (ZMod p) E M).card : ℝ) ≤
          C * (M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹) := by
  rintro ⟨c, C, hc, _, _, hAll⟩
  obtain ⟨p, hp, E, M, _, _, hSize, hLine, hM_le, _, hGt⟩ :=
    counterexample_primefields2D_without_additive_one hc C
  linarith [@hAll p hp E (M : ℝ) hSize hLine (Nat.cast_nonneg M) hM_le]

universe u in
/-- Conditional large-threshold (`|E| ≤ M ^ 2`) pure bound from `primeFieldLinearRadialConjecture`
at scale `C₀ > 0`. -/
theorem primeFieldLinearRadialConjecture_implies_pure_of_card_le_sq {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hConj : primeFieldLinearRadialConjecture.{u}) :
    ∃ (c₁ c₂ C' : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V],
        Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V) (M : ℝ), (E.card : ℝ) ≤ C₀ * (p : ℝ) →
          (∀ ℓ : AffineSubspace (ZMod p) V,
            ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) →
          M ≤ c₂ * (E.card : ℝ) → (E.card : ℝ) ≤ M ^ 2 →
          ((radialExceptionalLt (ZMod p) E M).card : ℝ) < C' * M ^ 2 * (E.card : ℝ)⁻¹ := by
  obtain ⟨c₁, c₂, C', hc₁0, hc₁1, hc₂0, hc₂1, hC'0, hAll⟩ :=
    AffineSubspace.primeFieldLinearRadialProjConjectureAt_lt_of_card_le_sq
      (AffineSubspace.primeFieldLinearRadialProjConjecture_iff.mp hConj C₀ hC₀)
  refine ⟨c₁, c₂, C', hc₁0, hc₁1, hc₂0, hc₂1, hC'0,
    fun p _ V _ _ _ hdim E M hSize hLineCap hM hEM ↦ ?_⟩
  classical
  simpa only [radialExceptionalLt_def] using hAll p hdim E M hSize hLineCap hM hEM

/-- Refutation of the unguarded pure-term linear-size (`|E| ≤ p`) conjecture in `Fin 2 → ZMod p`
without `+ 1` or `|E| ≤ M ^ 2`. -/
theorem not_primeFieldLinearRadialConjecture_pure :
    ¬ ∃ (c₁ c₂ C : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (Fin 2 → ZMod p)) (M : ℝ),
        (E.card : ℝ) ≤ (p : ℝ) →
        (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) →
        0 ≤ M → M ≤ c₂ * (E.card : ℝ) →
        ((radialExceptionalLt (ZMod p) E M).card : ℝ) ≤ C * (M ^ 2 * (E.card : ℝ)⁻¹) := by
  rintro ⟨c₁, c₂, C, hc₁0, hc₁1, hc₂0, hc₂1, hC0, hAll⟩
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min hc₁0 hc₂0
  have hc_lt1 : c < 1 := (min_le_left _ _).trans_lt hc₁1
  obtain ⟨p, hp, E, M, hM3, hEp, _, hLine, hM_le, _, hGt⟩ :=
    counterexample_primefields2D_without_additive_one hc_pos C
  have hLine₁ : ∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
      ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ) := fun ℓ hℓ ↦
    (hLine ℓ hℓ).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hE2 := two_le_card_of_forall_isLine_pointCount_lt_prime (by simp) hc_lt1 hLine
  have hE1 : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.card)
  have hE_rpow : (E.card : ℝ) ^ ((4 : ℝ) / 7) ≤ (E.card : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num : (4 : ℝ) / 7 ≤ 1)
  have hc_rpow : c ^ ((11 : ℝ) / 7) ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hc_pos hc_lt1.le (by norm_num : (1 : ℝ) ≤ 11 / 7)
  have hM_le₂ : (M : ℝ) ≤ c₂ * (E.card : ℝ) :=
    hM_le.trans ((mul_le_mul hc_rpow hE_rpow (Real.rpow_nonneg (by linarith) _) hc_pos.le).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)))
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_pow : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ ((11 : ℝ) / 4) := by
    simpa [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (2 : ℝ) ≤ 11 / 4)
  have hC_le : C * ((M : ℝ) ^ 2 * (E.card : ℝ)⁻¹) ≤
      C * ((M : ℝ) ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_pow (inv_nonneg.mpr (by linarith)))
      hC0.le
  linarith [@hAll p hp E (M : ℝ) hEp hLine₁ (Nat.cast_nonneg M) hM_le₂]

/-- Square grid `{0, …, m - 1}²` embedded into `Fin 2 → ZMod p` via natural-number casts. -/
def primeGrid (p m : ℕ) : Finset (Fin 2 → ZMod p) :=
  (Finset.Ico 0 m ×ˢ Finset.Ico 0 m).image fun ij i ↦
    if i = 0 then (ij.1 : ZMod p) else (ij.2 : ZMod p)

/-- Unfolding lemma for `primeGrid`. -/
theorem primeGrid_def (p m : ℕ) :
    primeGrid p m = (Finset.Ico 0 m ×ˢ Finset.Ico 0 m).image fun ij i ↦
      if i = 0 then (ij.1 : ZMod p) else (ij.2 : ZMod p) := by rfl

/-- When `m ≤ p`, `primeGrid p m` has exact cardinality `m ^ 2`. -/
@[simp]
theorem card_primeGrid {p m : ℕ} (hmp : m ≤ p) : (primeGrid p m).card = m ^ 2 := by
  rw [primeGrid_def, Finset.card_image_of_injOn, Finset.card_product]
  · simp [sq]
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [↓reduceIte, one_ne_zero] at h0 h1
    exact Prod.ext
      ((natCast_eq_iff_of_lt ((Finset.mem_Ico.mp hi₁).2.trans_le hmp)
        ((Finset.mem_Ico.mp hi₂).2.trans_le hmp)).mp h0)
      ((natCast_eq_iff_of_lt ((Finset.mem_Ico.mp hj₁).2.trans_le hmp)
        ((Finset.mem_Ico.mp hj₂).2.trans_le hmp)).mp h1)

/-- Every affine line in `Fin 2 → ZMod p` meets `primeGrid p m` (`m ≤ p`) in at most `m` points. -/
theorem pointCount_primeGrid_le {p m : ℕ} [Fact p.Prime] (hmp : m ≤ p)
    {ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p)} (hℓ : ℓ.IsLine) :
    ℓ.pointCount (primeGrid p m) ≤ m := by
  classical
  by_cases hEqH : ∃ j ∈ Finset.Ico 0 m, ℓ = zmodSlopeLine p 0 (j : ZMod p)
  · obtain ⟨j₀, hj₀, rfl⟩ := hEqH
    have hSub : (primeGrid p m).filter (· ∈ zmodSlopeLine p 0 (j₀ : ZMod p)) ⊆
        (Finset.Ico 0 m).image (fun i : ℕ ↦ zmodPt p (i : ZMod p) (j₀ : ZMod p)) := fun q hq ↦ by
      obtain ⟨hqG, hqH⟩ := Finset.mem_filter.mp hq; rw [primeGrid_def] at hqG
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hqG
      rw [mem_zmodSlopeLine_iff] at hqH
      simp only [one_ne_zero, ↓reduceIte, zero_mul, zero_add] at hqH
      have hj_eq : j = j₀ := (natCast_eq_iff_of_lt
        ((Finset.mem_Ico.mp (Finset.mem_product.mp hij).2).2.trans_le hmp)
        ((Finset.mem_Ico.mp hj₀).2.trans_le hmp)).mp hqH
      subst hj_eq; exact Finset.mem_image_of_mem _ (Finset.mem_product.mp hij).1
    rw [AffineSubspace.pointCount_def]
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans (by simp))
  · push Not at hEqH
    let row : ℕ → Finset (Fin 2 → ZMod p) := fun j ↦
      ((Finset.Ico 0 m).image (fun i : ℕ ↦ zmodPt p (i : ZMod p) (j : ZMod p))).filter (· ∈ ℓ)
    have hSub : (primeGrid p m).filter (· ∈ ℓ) ⊆ (Finset.Ico 0 m).biUnion row := fun q hq ↦ by
      obtain ⟨hqG, hqℓ⟩ := Finset.mem_filter.mp hq; rw [primeGrid_def] at hqG
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hqG
      exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_product.mp hij).2,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hij).1, hqℓ⟩⟩
    have hRow_le : ∀ j ∈ Finset.Ico 0 m, (row j).card ≤ 1 := fun j hj ↦
      Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
        obtain ⟨hq₁R, hq₁ℓ⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂R, hq₂ℓ⟩ := Finset.mem_filter.mp hq₂
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hq₁R
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hq₂R
        exact AffineSubspace.subsingleton_inter_of_isLine_ne hℓ
          (zmodSlopeLine_isLine 0 (j : ZMod p)) (hEqH j hj)
          ⟨hq₁ℓ, (mem_zmodSlopeLine_iff 0 (j : ZMod p) _).mpr (by simp [zmodPt])⟩
          ⟨hq₂ℓ, (mem_zmodSlopeLine_iff 0 (j : ZMod p) _).mpr (by simp [zmodPt])⟩
    rw [AffineSubspace.pointCount_def]
    exact (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hRow_le).trans (by simp)))

private lemma primeGrid_hypotheses {c : ℝ} (hc_pos : 0 < c) {m p : ℕ} [Fact p.Prime]
    (hm2 : 2 ≤ m) (hc_m : 1 < c * (m : ℝ)) (hcinv_m : c⁻¹ ^ (11 : ℕ) ≤ (m : ℝ))
    (hmp_pow : ((m ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5)) :
    m ≤ p ∧
      ((primeGrid p m).card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) ∧
      (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
        ℓ.IsLine → (ℓ.pointCount (primeGrid p m) : ℝ) < c * ((primeGrid p m).card : ℝ)) ∧
      (m : ℝ) ≤ c ^ ((11 : ℝ) / 7) * ((primeGrid p m).card : ℝ) ^ ((4 : ℝ) / 7) ∧
      ((primeGrid p m).card : ℝ) ≤ (m : ℝ) ^ ((11 : ℝ) / 4) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hmp : m ≤ p := by
    by_contra! hlt
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have h1 : (p : ℝ) ^ ((8 : ℝ) / 5) < (p : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    have h2 : (p : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlt.le) 2
    push_cast at hmp_pow; linarith
  have hCard : ((primeGrid p m).card : ℝ) = (m : ℝ) ^ (2 : ℕ) := by
    rw [card_primeGrid hmp, Nat.cast_pow]
  refine ⟨hmp, by rwa [card_primeGrid hmp], fun ℓ hℓ ↦ ?_, ?_, ?_⟩
  · have hle : (ℓ.pointCount (primeGrid p m) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast pointCount_primeGrid_le hmp hℓ
    rw [hCard]; exact hle.trans_lt (by nlinarith)
  · rw [hCard]
    have hcm1 : 1 ≤ c ^ (11 : ℕ) * (m : ℝ) := by
      have hm_mul := mul_le_mul_of_nonneg_left hcinv_m (pow_pos hc_pos 11).le
      rwa [← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow] at hm_mul
    exact le_rpow_eleven_four_sevenths hm_pos.le hc_pos (by positivity)
      ((le_mul_of_one_le_left (by positivity) hcm1).trans_eq (by ring))
  · rw [hCard, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)

/-- Square-grid specialization in `Fin 2 → ZMod p` at threshold `M = m = |E| ^ (1/2)`: there exist
`m₀ ≥ 2` and `C' > 0` such that for every `m ≥ m₀` and every prime `p` with `m ^ 2 ≤ p ^ (8/5)`,
`primeGrid p m` satisfies `|radialExceptionalLt (ZMod p) (primeGrid p m) m| < C' * m ^ (3/4)`. -/
theorem card_radialExceptionalLt_primeGrid_lt :
    ∃ (m₀ : ℕ) (C' : ℝ), 2 ≤ m₀ ∧ 0 < C' ∧
      ∀ (m p : ℕ) [Fact p.Prime], m₀ ≤ m → ((m ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
        ((radialExceptionalLt (ZMod p) (primeGrid p m) (m : ℝ)).card : ℝ) <
          C' * (m : ℝ) ^ ((3 : ℝ) / 4) := by
  obtain ⟨c, C', hc_pos, _, hC'_pos, hBound⟩ := card_radialExceptionalLt_prime_lt_of_card_le_rpow
  let m₀ : ℕ := max 2 (max (Nat.ceil ((1 : ℝ) / c) + 1) (Nat.ceil (c⁻¹ ^ (11 : ℕ)) + 1))
  refine ⟨m₀, C', le_max_left _ _, hC'_pos, fun m p _ hm hmp_pow ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_m : 1 < c * (m : ℝ) := by
    linarith [(div_lt_iff₀ hc_pos).mp (lt_cast_of_ceil_add_one_le_prime (x := (1 : ℝ) / c)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hm))]
  have hcinv_m : c⁻¹ ^ (11 : ℕ) ≤ (m : ℝ) := (lt_cast_of_ceil_add_one_le_prime
    (x := c⁻¹ ^ (11 : ℕ)) (((le_max_right _ _).trans (le_max_right _ _)).trans hm)).le
  obtain ⟨hmp, hSize, hLine, hM_le, hEM⟩ := primeGrid_hypotheses hc_pos hm2 hc_m hcinv_m hmp_pow
  have hLt := hBound p (primeGrid p m) (m : ℝ) hSize hLine hm_pos.le hM_le hEM
  have hSimp : C' * (m : ℝ) ^ ((11 : ℝ) / 4) * ((primeGrid p m).card : ℝ)⁻¹ =
      C' * (m : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [card_primeGrid hmp, Nat.cast_pow, mul_assoc, ← Real.rpow_natCast (m : ℝ) 2,
      ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]; norm_num
  rwa [hSimp] at hLt

/-- Unconditional intended-domain witness instantiating the prime-field planar radial projection
theorem on a nondegenerate square grid in `Fin 2 → ZMod p`. -/
theorem exists_witness_primefields2D :
    ∃ (c C' : ℝ), 0 < c ∧ c < 1 ∧ 0 < C' ∧
      ∃ (p : ℕ) (hp : Fact p.Prime), let _ := hp
        ∃ (E : Finset (Fin 2 → ZMod p)) (M : ℝ), 4 ≤ E.card ∧ 2 ≤ M ∧
          (E.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) ∧
          (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
            ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) ∧
          0 ≤ M ∧ M ≤ c ^ ((11 : ℝ) / 7) * (E.card : ℝ) ^ ((4 : ℝ) / 7) ∧
          (E.card : ℝ) ≤ M ^ ((11 : ℝ) / 4) ∧
          ((radialExceptionalLt (ZMod p) E M).card : ℝ) <
            C' * M ^ ((11 : ℝ) / 4) * (E.card : ℝ)⁻¹ := by
  obtain ⟨c, C', hc_pos, hc_lt, hC'_pos, hBound⟩ :=
    card_radialExceptionalLt_prime_lt_of_card_le_rpow
  let m : ℕ := max 2 (max (Nat.ceil ((1 : ℝ) / c) + 1) (Nat.ceil (c⁻¹ ^ (11 : ℕ)) + 1))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (m ^ 2 + 2)
  let hp : Fact p.Prime := ⟨hp_prime⟩
  have hm2 : 2 ≤ m := le_max_left _ _
  have hc_m : 1 < c * (m : ℝ) := by
    linarith [(div_lt_iff₀ hc_pos).mp (lt_cast_of_ceil_add_one_le_prime (x := (1 : ℝ) / c)
      (n := m) ((le_max_left _ _).trans (le_max_right _ _)))]
  have hcinv_m : c⁻¹ ^ (11 : ℕ) ≤ (m : ℝ) := (lt_cast_of_ceil_add_one_le_prime
    (x := c⁻¹ ^ (11 : ℕ)) (n := m) ((le_max_right _ _).trans (le_max_right _ _))).le
  have hmp_pow : ((m ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) :=
    (by exact_mod_cast (by omega : m ^ 2 ≤ p) : ((m ^ 2 : ℕ) : ℝ) ≤ (p : ℝ)).trans
      (by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ (p : ℝ))
          (by norm_num : (1 : ℝ) ≤ 8 / 5))
  obtain ⟨hmp, hSize, hLine, hM_le, hEM⟩ := primeGrid_hypotheses hc_pos hm2 hc_m hcinv_m hmp_pow
  exact ⟨c, C', hc_pos, hc_lt, hC'_pos, p, hp, primeGrid p m, (m : ℝ),
    by rw [card_primeGrid hmp]; nlinarith, by exact_mod_cast hm2, hSize, hLine,
    Nat.cast_nonneg m, hM_le, hEM,
    hBound p (primeGrid p m) (m : ℝ) hSize hLine (Nat.cast_nonneg m) hM_le hEM⟩

end Papers.arxiv_2205_07431
