module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01010.PrimitiveDecomp
public import Papers.arxiv_2208_01010.ExpSubsampling
public import Papers.arxiv_2208_01010.Domination

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Linear Hypergraph Ramsey Upper Bounds (Theorems 3 and 5)

This module formalizes Section 3.4, Theorem 3 (`thm:linear`), Theorem 5 (`thm:multicolor`), and
the `k(1) = 3` tower-depth consequence at `D = 1` of Jin and Tomon, *Ramsey numbers of
semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`), under standard Lean axioms
inside `namespace Papers.arxiv_2208_01010`.

## Main declarations

- `dominationLogMatrix`, `dominationShiftThreshold`, `isRowMonotone_dominationLogMatrix`,
  `isClique_or_isStrongIndep_of_isDominationMonoClique`: the core domination-to-homogeneity
  bridge converting a monochromatic clique in the base-`Δ` log-magnitude domination hypergraph
  into a clique or strong independent set of a primitive semi-linear hypergraph.
- `isClique_or_isStrongIndep_boolComb`, `IsBoolComb.isClique_or_isStrongIndep`,
  `exists_simultaneous_homogeneous_primitive`: simultaneous homogenization of `k` primitive
  semi-linear hypergraphs on `Fin N` with size `c(r, k) * (log N)^(1 / (r * k * (r * k - k + 1)))`.
- `thm_linear_sharp`, `thm_linear`: Theorem 3 (`R_r^{d, 1, m}(n) ≤ 2^(c * n^(4 * r^2 * m^2))`,
  with `c = c(r, m) > 0` independent of the ambient dimension `d`), plus the sharpened exponent
  `r * (2 * m) * (r * (2 * m) - 2 * m + 1)`.
- `semiAlgRamsey_semiLinear_lt_towerTwo_three`: the `k(1) = 3` tower-depth consequence of
  Theorem 3 at `D = 1`.
- `exists_cliqueNum_ge_div_of_coveringColoring_one`, `thm_multicolor_large`, `thm_multicolor`,
  `multicolorSemiAlgRamsey_le_two_rpow`, `thm_multicolor_one_small_counterexample`: Theorem 5
  (multicolor semi-linear Ramsey upper bound with `c > 0` independent of `d`, unconditional for
  all `N` when `r ≥ 2` and for all `N ≥ p + 1` when `r ≥ 1`, together with the sharp `r = 1`
  pigeonhole bound and the `r = 1, p = 3, N = 3` small-`N` counterexample).

## Source correspondence

Source file: `main.tex` (`arXiv:2208.01010v2`).

- Section 3.4 (lines 726–754): `dominationLogMatrix`, `dominationShiftThreshold`,
  `isClique_or_isStrongIndep_of_isDominationMonoClique`,
  `exists_simultaneous_homogeneous_primitive`, `thm_linear_sharp`, `thm_linear`.
- Theorem 3 (`\label{thm:linear}`, lines 139–142): `thm_linear`.
- Theorem 5 (`\label{thm:multicolor}`, lines 152–154, proof lines 758–760): `thm_multicolor`,
  `thm_multicolor_large`, `thm_multicolor_one_small_counterexample`.
- Section 4 (`k(1) = 3` consequence of Theorem 3, line 931):
  `semiAlgRamsey_semiLinear_lt_towerTwo_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

/-! ### 1. Domination-to-Homogeneity Bridge -/

section DominationBridge

/-- The integer base-`Δ` log-magnitude matrix `L i j = ⌊log |P i j + s i| / log Δ⌋` associated
with a real matrix `P`, row shifts `s`, and base `Δ`. -/
noncomputable def dominationLogMatrix {r N : ℕ} (Δ : ℝ) (P : Matrix (Fin r) (Fin N) ℝ)
    (s : Fin r → ℝ) : Matrix (Fin r) (Fin N) ℤ :=
  Matrix.of fun i j ↦ ⌊Real.log |P i j + s i| / Real.log Δ⌋

/-- Definitional unfolding of `dominationLogMatrix`. -/
lemma dominationLogMatrix_def {r N : ℕ} (Δ : ℝ) (P : Matrix (Fin r) (Fin N) ℝ) (s : Fin r → ℝ) :
    dominationLogMatrix Δ P s = Matrix.of fun i j ↦ ⌊Real.log |P i j + s i| / Real.log Δ⌋ := by
  rfl

/-- Entry lookup in `dominationLogMatrix`. -/
@[simp, grind =]
lemma dominationLogMatrix_apply {r N : ℕ} (Δ : ℝ) (P : Matrix (Fin r) (Fin N) ℝ) (s : Fin r → ℝ)
    (i : Fin r) (j : Fin N) :
    dominationLogMatrix Δ P s i j = ⌊Real.log |P i j + s i| / Real.log Δ⌋ := by
  rfl

/-- The integer domination threshold `h` associated with `(P, s, Δ)`: when `S = ∑ i, s i ≠ 0` it
equals `⌊log |S| / log Δ⌋ - 2`, and when `S = 0` it is chosen `4` below the minimum entry of
`dominationLogMatrix Δ P s` (making color `0` unattainable on any `r`-tuple). -/
noncomputable def dominationShiftThreshold {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (Δ : ℝ)
    (P : Matrix (Fin r) (Fin N) ℝ) (s : Fin r → ℝ) : ℤ :=
  let S : ℝ := ∑ i : Fin r, s i
  if S = 0 then
    have hne : (univ : Finset (Fin r × Fin N)).Nonempty := ⟨(⟨0, hr⟩, ⟨0, hN⟩), mem_univ _⟩
    (univ : Finset (Fin r × Fin N)).inf' hne (fun p ↦ dominationLogMatrix Δ P s p.1 p.2) - 4
  else
    ⌊Real.log |S| / Real.log Δ⌋ - 2

/-- Definitional unfolding of `dominationShiftThreshold`. -/
lemma dominationShiftThreshold_def {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (Δ : ℝ)
    (P : Matrix (Fin r) (Fin N) ℝ) (s : Fin r → ℝ) :
    dominationShiftThreshold hr hN Δ P s =
      let S : ℝ := ∑ i : Fin r, s i
      if S = 0 then
        have hne : (univ : Finset (Fin r × Fin N)).Nonempty := ⟨(⟨0, hr⟩, ⟨0, hN⟩), mem_univ _⟩
        (univ : Finset (Fin r × Fin N)).inf' hne (fun p ↦ dominationLogMatrix Δ P s p.1 p.2) - 4
      else
        ⌊Real.log |S| / Real.log Δ⌋ - 2 := by
  rfl

/-- If every shifted row `j ↦ P i j + s i` is `Δ`-exponential with `1 < Δ`, then
`dominationLogMatrix Δ P s` is row-monotone. -/
theorem isRowMonotone_dominationLogMatrix {r N : ℕ} {Δ : ℝ} (hΔ : 1 < Δ)
    {P : Matrix (Fin r) (Fin N) ℝ} {s : Fin r → ℝ}
    (hQ : ∀ i : Fin r, IsDeltaExp Δ (fun j ↦ P i j + s i)) :
    (dominationLogMatrix Δ P s).IsRowMonotone := by
  rw [Matrix.isRowMonotone_iff]
  intro i
  exact (hQ i).strictMono_or_strictAnti_floor_log_abs hΔ

private lemma dominationShiftThreshold_add_four_le_of_sum_eq_zero {r N : ℕ} (hr : 1 ≤ r)
    (hN : 1 ≤ N) {Δ : ℝ} {P : Matrix (Fin r) (Fin N) ℝ} {s : Fin r → ℝ}
    (hS : ∑ i : Fin r, s i = 0) (i : Fin r) (j : Fin N) :
    dominationShiftThreshold hr hN Δ P s + 4 ≤ dominationLogMatrix Δ P s i j := by
  rw [dominationShiftThreshold_def]
  simp only [hS, ↓reduceIte]
  have hne : (univ : Finset (Fin r × Fin N)).Nonempty := ⟨(⟨0, hr⟩, ⟨0, hN⟩), mem_univ _⟩
  have hinf := Finset.inf'_le (s := (univ : Finset (Fin r × Fin N)))
    (f := fun p ↦ dominationLogMatrix Δ P s p.1 p.2) (mem_univ (i, j))
  dsimp only at hinf
  omega

private lemma dominationShiftThreshold_of_sum_ne_zero {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {Δ : ℝ} {P : Matrix (Fin r) (Fin N) ℝ} {s : Fin r → ℝ} (hS : ∑ i : Fin r, s i ≠ 0) :
    dominationShiftThreshold hr hN Δ P s =
      ⌊Real.log |∑ i : Fin r, s i| / Real.log Δ⌋ - 2 := by
  rw [dominationShiftThreshold_def]
  simp only [hS, ↓reduceIte]

private lemma abs_pos_of_isDeltaExp {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ)
    {x : Fin N → ℝ} (hx : IsDeltaExp Δ x) (j : Fin N) : 0 < |x j| := by
  rcases hx.const_sign hN hΔ with hpos | hneg
  · exact abs_pos.mpr (hpos j).ne'
  · exact abs_pos.mpr (hneg j).ne

private lemma sum_P_eq_neg_sum_add_sum_Q {r N : ℕ} (P : Matrix (Fin r) (Fin N) ℝ)
    (s : Fin r → ℝ) (q : Fin r → Fin N) :
    ∑ i : Fin r, P i (q i) = -(∑ i : Fin r, s i) + ∑ i : Fin r, (P i (q i) + s i) := by
  rw [Finset.sum_add_distrib]
  ring

/-- **Domination-to-homogeneity bridge**: for `r ≥ 1`, `N ≥ 2`, `2 * r < Δ`, and row shifts `s`
making every shifted row `j ↦ P i j + s i` `Δ`-exponential, any monochromatic clique `C` in the
domination hypergraph of `(dominationLogMatrix Δ P s, dominationShiftThreshold ...)` is either a
clique or a strong independent set in `primitiveSemiLinearHypergraph P`. -/
theorem isClique_or_isStrongIndep_of_isDominationMonoClique {r N : ℕ} (hr : 1 ≤ r) (hN : 2 ≤ N)
    {Δ : ℝ} (hΔ : (2 * r : ℝ) < Δ) {P : Matrix (Fin r) (Fin N) ℝ} {s : Fin r → ℝ}
    (hQ : ∀ i : Fin r, IsDeltaExp Δ (fun j ↦ P i j + s i))
    {C : Finset (Fin N)} {c : Fin (r + 1)}
    (hC : IsDominationMonoClique (dominationLogMatrix Δ P s)
      (dominationShiftThreshold hr (by omega) Δ P s) C c) :
    (primitiveSemiLinearHypergraph P).IsClique C ∨
      (primitiveSemiLinearHypergraph P).IsStrongIndep C := by
  set L := dominationLogMatrix Δ P s
  set h := dominationShiftThreshold hr (by omega) Δ P s
  set S : ℝ := ∑ i : Fin r, s i
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hΔ1 : 1 < Δ := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hrltΔ : (r : ℝ) < Δ := by linarith
  have hQ_abs_pos : ∀ (i : Fin r) (u : Fin N), 0 < |P i u + s i| :=
    fun i u ↦ abs_pos_of_isDeltaExp hN hΔ0 (hQ i) u
  have hQ_lt : ∀ (i : Fin r) (u : Fin N), |P i u + s i| < Δ ^ (L i u + 1) :=
    fun i u ↦ lt_zpow_floor_log_add_one hΔ1 (hQ_abs_pos i u)
  have hQ_le : ∀ (i : Fin r) (u : Fin N), Δ ^ (L i u) ≤ |P i u + s i| :=
    fun i u ↦ zpow_floor_log_le hΔ1 (hQ_abs_pos i u)
  refine Fin.cases ?_ ?_ c hC
  · -- Case `c = 0`: all log-magnitudes are at most `h`.
    intro hC0
    by_cases hS0 : S = 0
    · left
      rw [isClique_iff]
      intro e he heC
      exfalso
      let q : Fin r → Fin N := e.orderEmbOfFin he
      have hcol : dominationColor L h q = some 0 :=
        (isDominationMonoClique_iff_strictMono.mp hC0) q (e.orderEmbOfFin he).strictMono
          (fun i ↦ heC (orderEmbOfFin_mem e he i))
      have hle := (dominationColor_eq_some_zero_iff.mp hcol) ⟨0, hr⟩
      have hge := dominationShiftThreshold_add_four_le_of_sum_eq_zero hr (by omega)
        (Δ := Δ) (P := P) hS0 ⟨0, hr⟩ (q ⟨0, hr⟩)
      change h + 4 ≤ L ⟨0, hr⟩ (q ⟨0, hr⟩) at hge
      omega
    · have hh_eq : h = ⌊Real.log |S| / Real.log Δ⌋ - 2 :=
        dominationShiftThreshold_of_sum_ne_zero hr (by omega) hS0
      have hS_pos : 0 < |S| := abs_pos.mpr hS0
      have hS_ge : Δ ^ (h + 2) ≤ |S| := by
        have hidx : h + 2 = ⌊Real.log |S| / Real.log Δ⌋ := by omega
        rw [hidx]
        exact zpow_floor_log_le hΔ1 hS_pos
      have hsum_lt : ∀ (e : Finset (Fin N)) (he : #e = r), e ⊆ C →
          |∑ i : Fin r, (P i (e.orderEmbOfFin he i) + s i)| < |S| := by
        intro e he heC
        let q : Fin r → Fin N := e.orderEmbOfFin he
        have hcol : dominationColor L h q = some 0 :=
          (isDominationMonoClique_iff_strictMono.mp hC0) q (e.orderEmbOfFin he).strictMono
            (fun i ↦ heC (orderEmbOfFin_mem e he i))
        have hle_h := dominationColor_eq_some_zero_iff.mp hcol
        have hne_r : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
        have hterm_lt : ∀ i : Fin r, |P i (q i) + s i| < Δ ^ (h + 1) := by
          intro i
          refine (hQ_lt i (q i)).trans_le ?_
          exact zpow_le_zpow_right₀ hΔ1.le (by have := hle_h i; omega)
        have hsum_abs : ∑ i : Fin r, |P i (q i) + s i| < (r : ℝ) * Δ ^ (h + 1) := by
          calc ∑ i : Fin r, |P i (q i) + s i|
              < ∑ _i : Fin r, Δ ^ (h + 1) :=
                Finset.sum_lt_sum_of_nonempty hne_r fun i _ ↦ hterm_lt i
            _ = (r : ℝ) * Δ ^ (h + 1) := by rw [Finset.sum_const, card_fin, nsmul_eq_mul]
        have hpow_step : (r : ℝ) * Δ ^ (h + 1) < Δ ^ (h + 2) := by
          calc (r : ℝ) * Δ ^ (h + 1)
              < Δ * Δ ^ (h + 1) := mul_lt_mul_of_pos_right hrltΔ (zpow_pos hΔ0 _)
            _ = Δ ^ (1 : ℤ) * Δ ^ (h + 1) := by rw [zpow_one]
            _ = Δ ^ (h + 2) := by
                rw [← zpow_add₀ hΔ0.ne']
                congr 1
                omega
        exact ((Finset.abs_sum_le_sum_abs _ _).trans_lt hsum_abs).trans
          (hpow_step.trans_le hS_ge)
      rcases lt_or_gt_of_ne hS0 with hSneg | hSpos
      · right
        rw [isStrongIndep_iff]
        intro e he_mem heC
        have he : #e = r := (primitiveSemiLinearHypergraph P).edge_card e he_mem
        rw [mem_primitiveSemiLinearHypergraph_edges_of_card he] at he_mem
        have hlt := hsum_lt e he heC
        rw [abs_of_neg hSneg, abs_lt] at hlt
        rw [sum_P_eq_neg_sum_add_sum_Q P s] at he_mem
        linarith
      · left
        rw [isClique_iff]
        intro e he heC
        rw [mem_primitiveSemiLinearHypergraph_edges_of_card he, sum_P_eq_neg_sum_add_sum_Q P s]
        have hlt := hsum_lt e he heC
        rw [abs_of_pos hSpos, abs_lt] at hlt
        linarith
  · -- Case `c = j.succ`: row `j` dominates `-S` and all other rows.
    intro j hCj
    have hdom_bound : ∀ (e : Finset (Fin N)) (he : #e = r), e ⊆ C →
        |-S + ∑ i ∈ univ.erase j, (P i (e.orderEmbOfFin he i) + s i)| <
          |P j (e.orderEmbOfFin he j) + s j| := by
      intro e he heC
      let q : Fin r → Fin N := e.orderEmbOfFin he
      have hcol : dominationColor L h q = some j.succ :=
        (isDominationMonoClique_iff_strictMono.mp hCj) q (e.orderEmbOfFin he).strictMono
          (fun i ↦ heC (orderEmbOfFin_mem e he i))
      rcases dominationColor_eq_some_succ_iff.mp hcol with ⟨hh_le, hdom⟩
      have hS_lt : |S| < Δ ^ (L j (q j) - 1) := by
        by_cases hS0 : S = 0
        · rw [hS0, abs_zero]
          exact zpow_pos hΔ0 _
        · have hh_eq : h = ⌊Real.log |S| / Real.log Δ⌋ - 2 :=
            dominationShiftThreshold_of_sum_ne_zero hr (by omega) hS0
          have hS1 : |S| < Δ ^ (⌊Real.log |S| / Real.log Δ⌋ + 1) :=
            lt_zpow_floor_log_add_one hΔ1 (abs_pos.mpr hS0)
          exact hS1.trans_le (zpow_le_zpow_right₀ hΔ1.le (by omega))
      have hrest_le : ∑ i ∈ univ.erase j, |P i (q i) + s i| ≤
          ((r - 1 : ℕ) : ℝ) * Δ ^ (L j (q j) - 1) := by
        calc ∑ i ∈ univ.erase j, |P i (q i) + s i|
            ≤ ∑ _i ∈ univ.erase j, Δ ^ (L j (q j) - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hne : i ≠ j := (mem_erase.mp hi).1
              have hle_i := hdom i hne
              exact (hQ_lt i (q i)).le.trans (zpow_le_zpow_right₀ hΔ1.le (by omega))
          _ = ((r - 1 : ℕ) : ℝ) * Δ ^ (L j (q j) - 1) := by
              rw [Finset.sum_const, card_erase_of_mem (mem_univ j), card_fin, nsmul_eq_mul]
      have hcoeff : 1 + ((r - 1 : ℕ) : ℝ) = (r : ℝ) := by
        rw [Nat.cast_sub hr, Nat.cast_one]
        ring
      have htri : |-S + ∑ i ∈ univ.erase j, (P i (q i) + s i)| ≤
          |S| + ∑ i ∈ univ.erase j, |P i (q i) + s i| := by
        calc |-S + ∑ i ∈ univ.erase j, (P i (q i) + s i)|
            ≤ |-S| + |∑ i ∈ univ.erase j, (P i (q i) + s i)| := abs_add_le _ _
          _ ≤ |S| + ∑ i ∈ univ.erase j, |P i (q i) + s i| := by
              rw [abs_neg]
              exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      have hpow_step : (r : ℝ) * Δ ^ (L j (q j) - 1) < Δ ^ (L j (q j)) := by
        calc (r : ℝ) * Δ ^ (L j (q j) - 1)
            < Δ * Δ ^ (L j (q j) - 1) := mul_lt_mul_of_pos_right hrltΔ (zpow_pos hΔ0 _)
          _ = Δ ^ (1 : ℤ) * Δ ^ (L j (q j) - 1) := by rw [zpow_one]
          _ = Δ ^ (L j (q j)) := by
              rw [← zpow_add₀ hΔ0.ne']
              congr 1
              omega
      calc |-S + ∑ i ∈ univ.erase j, (P i (q i) + s i)|
          ≤ |S| + ∑ i ∈ univ.erase j, |P i (q i) + s i| := htri
        _ < Δ ^ (L j (q j) - 1) + ((r - 1 : ℕ) : ℝ) * Δ ^ (L j (q j) - 1) :=
            add_lt_add_of_lt_of_le hS_lt hrest_le
        _ = (r : ℝ) * Δ ^ (L j (q j) - 1) := by
            rw [← hcoeff]
            ring
        _ < Δ ^ (L j (q j)) := hpow_step
        _ ≤ |P j (q j) + s j| := hQ_le j (q j)
    have hsplit : ∀ (q : Fin r → Fin N),
        ∑ i : Fin r, P i (q i) =
          (P j (q j) + s j) + (-S + ∑ i ∈ univ.erase j, (P i (q i) + s i)) := by
      intro q
      rw [sum_P_eq_neg_sum_add_sum_Q P s,
        ← Finset.add_sum_erase (s := univ) (f := fun i ↦ P i (q i) + s i) (mem_univ j)]
      dsimp only [S]
      ring
    rcases (hQ j).const_sign hN hΔ0 with hpos | hneg
    · right
      rw [isStrongIndep_iff]
      intro e he_mem heC
      have he : #e = r := (primitiveSemiLinearHypergraph P).edge_card e he_mem
      rw [mem_primitiveSemiLinearHypergraph_edges_of_card he, hsplit] at he_mem
      have hlt := hdom_bound e he heC
      rw [abs_of_pos (hpos (e.orderEmbOfFin he j)), abs_lt] at hlt
      linarith
    · left
      rw [isClique_iff]
      intro e he heC
      rw [mem_primitiveSemiLinearHypergraph_edges_of_card he, hsplit]
      have hlt := hdom_bound e he heC
      rw [abs_of_neg (hneg (e.orderEmbOfFin he j)), abs_lt] at hlt
      linarith

end DominationBridge

/-! ### 2. Boolean Combinations and Simultaneous Primitive Homogenization -/

section SimultaneousHomogenization

/-- If a vertex set `C` is homogeneous (either a clique or a strong independent set) in every
component hypergraph `F ℓ`, then `C` is homogeneous in every Boolean combination
`boolCombHypergraph F φ`. -/
theorem isClique_or_isStrongIndep_boolComb {r k : ℕ} {V : Type*} [Fintype V]
    {F : Fin k → UniformHypergraph r V} {φ : (Fin k → Bool) → Bool} {C : Finset V}
    (hC : ∀ ℓ : Fin k, (F ℓ).IsClique C ∨ (F ℓ).IsStrongIndep C) :
    (boolCombHypergraph F φ).IsClique C ∨ (boolCombHypergraph F φ).IsStrongIndep C := by
  classical
  let b : Fin k → Bool := fun ℓ ↦ @decide ((F ℓ).IsClique C) (Classical.propDecidable _)
  have hpat : ∀ (e : Finset V), #e = r → e ⊆ C →
      (fun ℓ ↦ @decide (e ∈ (F ℓ).edges) (Classical.propDecidable _)) = b := by
    intro e he heC
    funext ℓ
    dsimp only [b]
    by_cases hcl : (F ℓ).IsClique C
    · have hmem : e ∈ (F ℓ).edges := isClique_iff.mp hcl he heC
      simp only [hcl, hmem, decide_true]
    · have hind : (F ℓ).IsStrongIndep C := (hC ℓ).resolve_left hcl
      have hnmem : e ∉ (F ℓ).edges := fun hm ↦ isStrongIndep_iff.mp hind e hm heC
      simp only [hcl, hnmem, decide_false]
  cases hφ : φ b with
  | false =>
    right
    rw [isStrongIndep_iff]
    intro e he_mem heC
    rw [mem_boolCombHypergraph_edges_iff] at he_mem
    rw [hpat e he_mem.1 heC, hφ] at he_mem
    exact Bool.false_ne_true he_mem.2
  | true =>
    left
    rw [isClique_iff]
    intro e he heC
    rw [mem_boolCombHypergraph_edges_iff, hpat e he heC, hφ]
    exact ⟨he, rfl⟩

/-- Homogeneity transfers to any hypergraph `H` satisfying `H.IsBoolComb F`. -/
theorem IsBoolComb.isClique_or_isStrongIndep {r k : ℕ} {V : Type*} [Fintype V]
    {H : UniformHypergraph r V} {F : Fin k → UniformHypergraph r V}
    (hcomb : H.IsBoolComb F) {C : Finset V}
    (hC : ∀ ℓ : Fin k, (F ℓ).IsClique C ∨ (F ℓ).IsStrongIndep C) :
    H.IsClique C ∨ H.IsStrongIndep C := by
  rcases isBoolComb_def H F |>.mp hcomb with ⟨φ, rfl⟩
  exact isClique_or_isStrongIndep_boolComb hC

/-- **Simultaneous homogenization of `k` primitive semi-linear hypergraphs**: for every `r, k ≥ 1`,
there exist `c = c(r, k) > 0` and `N₀ = N₀(r, k)` (independent of any ambient dimension) such that
for all `N ≥ N₀` and any `k` matrices `B : Fin k → Matrix (Fin r) (Fin N) ℝ`, there is a subset
`C ⊆ Fin N` of size at least `c * (log N)^(1 / (r * k * (r * k - k + 1)))` that is either a
clique or a strong independent set in `primitiveSemiLinearHypergraph (B ℓ)` for every `ℓ : Fin k`.
-/
theorem exists_simultaneous_homogeneous_primitive (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (B : Fin k → Matrix (Fin r) (Fin N) ℝ),
        ∃ C : Finset (Fin N),
          c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r * k * (r * k - k + 1) : ℕ) : ℝ)) ≤
            (C.card : ℝ) ∧
          ∀ ℓ : Fin k,
            (primitiveSemiLinearHypergraph (B ℓ)).IsClique C ∨
              (primitiveSemiLinearHypergraph (B ℓ)).IsStrongIndep C := by
  let q : ℕ := k * r
  have hq : 1 ≤ q := Nat.mul_le_mul hk hr
  have hqrk : q = r * k := Nat.mul_comm k r
  let Δ : ℝ := 2 * (r : ℝ) + 1
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hΔ2 : 2 < Δ := by dsimp only [Δ]; linarith
  have hΔ2r : (2 * r : ℝ) < Δ := by dsimp only [Δ]; linarith
  obtain ⟨c₁, hc₁, N₁₀, hexp⟩ := exists_deltaExp_submatrix_large q hq hΔ2
  obtain ⟨c₂, N₂₀, hc₂, hdom⟩ := exists_dominationMonoClique hr hk
  let D : ℕ := r * k - k + 1
  have hD_pos : 0 < D := by dsimp only [D]; omega
  let β : ℝ := (1 : ℝ) / (D : ℝ)
  have hβ_pos : 0 < β := by positivity
  let c : ℝ := c₂ * c₁ ^ β
  have hc_pos : 0 < c := by positivity
  let N₀ : ℕ := max (max N₁₀ 2) (⌈Real.exp (((N₂₀ : ℝ) / c₁) ^ q)⌉₊ + 2)
  refine ⟨c, hc_pos, N₀, fun N hN B ↦ ?_⟩
  have hN₁₀ : N₁₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_exp : ⌈Real.exp (((N₂₀ : ℝ) / c₁) ^ q)⌉₊ + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  -- Stack the `k` witness matrices and perturb to make all `k * r` rows injective.
  obtain ⟨M, hM_inj, -, hM_eq⟩ := exists_rowInjective_stackedWitnessMatrix (stackedBlockMatrix B)
  have hM_block_eq : ∀ ℓ : Fin k,
      primitiveSemiLinearHypergraph (blockOfStackedMatrix M ℓ) =
        primitiveSemiLinearHypergraph (B ℓ) := by
    intro ℓ
    rw [hM_eq ℓ, blockOfStackedMatrix_stackedBlockMatrix]
  -- Extract a shifted `Δ`-exponential submatrix of width `N₁ ≥ c₁ * (log N)^(1 / q)`.
  obtain ⟨N₁, ι, s, hN₁_ge, hN₁_two, hM_exp⟩ := hexp N hN₁₀ M hM_inj
  have hN₂₀_le_N₁ : N₂₀ ≤ N₁ := by
    have hexp_le : Real.exp (((N₂₀ : ℝ) / c₁) ^ q) ≤ (N : ℝ) := by
      have h1 : Real.exp (((N₂₀ : ℝ) / c₁) ^ q) ≤
          (⌈Real.exp (((N₂₀ : ℝ) / c₁) ^ q)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp (((N₂₀ : ℝ) / c₁) ^ q)⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp (((N₂₀ : ℝ) / c₁) ^ q)⌉₊ ≤ N)
      exact h1.trans h2
    have hlog_ge : ((N₂₀ : ℝ) / c₁) ^ q ≤ Real.log (N : ℝ) := by
      calc ((N₂₀ : ℝ) / c₁) ^ q = Real.log (Real.exp (((N₂₀ : ℝ) / c₁) ^ q)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
    have hrpow_ge : (N₂₀ : ℝ) / c₁ ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
      have hpos : (0 : ℝ) ≤ (N₂₀ : ℝ) / c₁ := by positivity
      calc (N₂₀ : ℝ) / c₁ = (((N₂₀ : ℝ) / c₁) ^ q) ^ ((1 : ℝ) / (q : ℝ)) := by
            rw [one_div]
            exact (Real.pow_rpow_inv_natCast hpos (by omega)).symm
        _ ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hlog_ge (by positivity)
    have hmul : (N₂₀ : ℝ) ≤ c₁ * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hrpow_ge hc₁.le
      have heq : c₁ * ((N₂₀ : ℝ) / c₁) = (N₂₀ : ℝ) := by field_simp [hc₁.ne']
      linarith
    have hR : (N₂₀ : ℝ) ≤ (N₁ : ℝ) := hmul.trans hN₁_ge
    exact_mod_cast hR
  -- Form the `k` integer log-magnitude matrices `L ℓ` and thresholds `h ℓ`.
  let P' : Fin k → Matrix (Fin r) (Fin N₁) ℝ :=
    fun ℓ ↦ (blockOfStackedMatrix M ℓ).submatrix id ι
  let s' : Fin k → Fin r → ℝ :=
    fun ℓ i ↦ s ⟨ℓ.1 * r + i.1, by nlinarith [ℓ.2, i.2]⟩
  have hQ' : ∀ (ℓ : Fin k) (i : Fin r), IsDeltaExp Δ (fun j ↦ P' ℓ i j + s' ℓ i) := by
    intro ℓ i
    simpa [P', s', Matrix.submatrix_apply, blockOfStackedMatrix_apply] using
      hM_exp ⟨ℓ.1 * r + i.1, by nlinarith [ℓ.2, i.2]⟩
  let L : Fin k → Matrix (Fin r) (Fin N₁) ℤ := fun ℓ ↦ dominationLogMatrix Δ (P' ℓ) (s' ℓ)
  let h : Fin k → ℤ := fun ℓ ↦ dominationShiftThreshold hr (by omega) Δ (P' ℓ) (s' ℓ)
  have hL_mono : ∀ ℓ : Fin k, (L ℓ).IsRowMonotone :=
    fun ℓ ↦ isRowMonotone_dominationLogMatrix (by linarith) (hQ' ℓ)
  -- Apply Lemma 14 (`exists_dominationMonoClique`) to `(L, h)`.
  obtain ⟨C', col, hC'_dom, hC'_card⟩ := hdom N₁ hN₂₀_le_N₁ L h hL_mono
  refine ⟨C'.image ι, ?_, ?_⟩
  · rw [card_image_of_injective _ ι.injective]
    have hexp_eq : ((1 : ℝ) / (q : ℝ)) * β = (1 : ℝ) / ((r * k * (r * k - k + 1) : ℕ) : ℝ) := by
      dsimp only [β, D]
      rw [hqrk, Nat.cast_mul (r * k) (r * k - k + 1)]
      ring
    calc c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r * k * (r * k - k + 1) : ℕ) : ℝ))
        = c₂ * (c₁ ^ β * ((Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ))) ^ β) := by
          dsimp only [c]
          rw [← Real.rpow_mul hlogN_nonneg, hexp_eq]
          ring
      _ = c₂ * (c₁ * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ))) ^ β := by
          rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hlogN_nonneg _)]
      _ ≤ c₂ * (N₁ : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hN₁_ge hβ_pos.le) hc₂.le
      _ ≤ (C'.card : ℝ) := hC'_card
  · intro ℓ
    have hhom' := isClique_or_isStrongIndep_of_isDominationMonoClique hr hN₁_two hΔ2r (hQ' ℓ)
      (hC'_dom ℓ)
    have hemb := isInducedEmbed_primitiveSemiLinearHypergraph_submatrix
      (blockOfStackedMatrix M ℓ) ι.strictMono
    rw [← hM_block_eq ℓ]
    rcases hhom' with hcl' | hind'
    · exact Or.inl (hemb.isClique_iff.mpr hcl')
    · exact Or.inr (hemb.isStrongIndep_iff.mpr hind')

end SimultaneousHomogenization

/-! ### 3. Theorem 3 (`thm:linear`) and the `k(1) = 3` Tower-Depth Consequence -/

section Theorem3

/-- **Theorem 3 (sharpened exponent form)**: for all `r, m ≥ 1`, there exists `c = c(r, m) > 0`
(independent of the dimension `d`) such that for all `d, n : ℕ`,
`R_r^{d, 1, m}(n, n) ≤ 2 ^ (c * n ^ (r * (2 * m) * (r * (2 * m) - 2 * m + 1)))`. -/
theorem thm_linear_sharp (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n : ℕ),
      (semiAlgRamsey r d 1 m n n : ℝ) ≤
        (2 : ℝ) ^ (c * (n : ℝ) ^ (r * (2 * m) * (r * (2 * m) - 2 * m + 1))) := by
  let k : ℕ := 2 * m
  have hk : 1 ≤ k := by omega
  let E : ℕ := r * k * (r * k - k + 1)
  have hE_pos : 0 < E := by
    have h1 : 0 < r * k := Nat.mul_pos hr hk
    have h2 : 0 < r * k - k + 1 := by omega
    exact Nat.mul_pos h1 h2
  obtain ⟨c₂, hc₂, N₀, hhom⟩ := exists_simultaneous_homogeneous_primitive r k hr hk
  let A : ℝ := (1 / c₂) ^ E
  have hA_pos : 0 < A := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN₀_pos : 0 < Real.log ((N₀ : ℝ) + 2) :=
    Real.log_pos (by have : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀; linarith)
  let K : ℝ := Real.log 2 + Real.log ((N₀ : ℝ) + 2) + A
  have hK_pos : 0 < K := by positivity
  let c : ℝ := K / Real.log 2
  refine ⟨c, div_pos hK_pos hlog2_pos, fun d n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [semiAlgRamsey_zero_left, Nat.cast_zero]
    positivity
  · let X : ℝ := max (N₀ : ℝ) (Real.exp (((n : ℝ) / c₂) ^ E))
    have hX_nonneg : 0 ≤ X := le_trans (Nat.cast_nonneg N₀) (le_max_left _ _)
    let N : ℕ := ⌈X⌉₊
    have hN₀_le : N₀ ≤ N := by
      have h1 : (N₀ : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil X)
      exact_mod_cast h1
    have hN_ge_exp : Real.exp (((n : ℝ) / c₂) ^ E) ≤ (N : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil X)
    have hram : IsSemiAlgRamsey r d 1 m n n N := by
      rw [isSemiAlgRamsey_iff]
      intro H hH
      rcases (isSemiAlg_def d 1 m H).mp hH with ⟨σ, hσ⟩
      have hlin : (H.mapEquiv σ).IsSemiLinearOrder d m := isSemiLinearOrder_iff.mpr hσ
      obtain ⟨M, hM⟩ := IsSemiLinearOrder.exists_primitiveWitnessMatrix hr hlin
      let B : Fin k → Matrix (Fin r) (Fin (Fintype.card (Fin N))) ℝ :=
        fun ℓ ↦ blockOfStackedMatrix M ℓ
      obtain ⟨C, hC_card, hC_hom⟩ := hhom (Fintype.card (Fin N)) (by rwa [Fintype.card_fin]) B
      have hC_card' : c₂ * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (E : ℝ)) ≤ (C.card : ℝ) := by
        simpa only [Fintype.card_fin, E] using hC_card
      have hHσ_hom : (H.mapEquiv σ).IsClique C ∨ (H.mapEquiv σ).IsStrongIndep C := by
        rcases isPrimitiveWitnessMatrix_iff.mp hM with ⟨φ, hφ⟩
        rw [hφ]
        exact isClique_or_isStrongIndep_boolComb hC_hom
      have hn_le_C : n ≤ C.card := by
        have hlog_ge : ((n : ℝ) / c₂) ^ E ≤ Real.log (N : ℝ) := by
          calc ((n : ℝ) / c₂) ^ E = Real.log (Real.exp (((n : ℝ) / c₂) ^ E)) :=
                (Real.log_exp _).symm
            _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hN_ge_exp
        have hrpow_ge : (n : ℝ) / c₂ ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / (E : ℝ)) := by
          have hpos : (0 : ℝ) ≤ (n : ℝ) / c₂ := by positivity
          calc (n : ℝ) / c₂ = (((n : ℝ) / c₂) ^ E) ^ ((1 : ℝ) / (E : ℝ)) := by
                rw [one_div]
                exact (Real.pow_rpow_inv_natCast hpos hE_pos.ne').symm
            _ ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / (E : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hlog_ge (by positivity)
        have hmul : (n : ℝ) ≤ c₂ * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (E : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hrpow_ge hc₂.le
          have heq : c₂ * ((n : ℝ) / c₂) = (n : ℝ) := by field_simp [hc₂.ne']
          linarith
        exact_mod_cast (hmul.trans hC_card')
      rcases hHσ_hom with hcl | hind
      · left
        rw [← cliqueNum_mapEquiv σ H]
        exact hn_le_C.trans hcl.card_le_cliqueNum
      · right
        rw [← indepNum_mapEquiv σ H]
        exact hn_le_C.trans hind.card_le_indepNum
    have hram_le : (semiAlgRamsey r d 1 m n n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (semiAlgRamsey_le_iff.mpr hram)
    have hnE_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ E :=
      one_le_pow₀ (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
    have harg_eq : ((n : ℝ) / c₂) ^ E = A * (n : ℝ) ^ E := by
      dsimp only [A]
      rw [div_eq_mul_inv, mul_pow, one_div, mul_comm]
    have hN_le_sum : (N : ℝ) ≤ (N₀ : ℝ) + 1 + Real.exp (A * (n : ℝ) ^ E) := by
      have hceil : (N : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nonneg
      have hX_le : X ≤ (N₀ : ℝ) + Real.exp (A * (n : ℝ) ^ E) := by
        dsimp only [X]
        rw [harg_eq]
        exact max_le (by linarith [Real.exp_pos (A * (n : ℝ) ^ E)])
          (by linarith [Nat.cast_nonneg (α := ℝ) N₀])
      linarith
    have hterm1 : (N₀ : ℝ) + 1 ≤ Real.exp ((Real.log ((N₀ : ℝ) + 2) + A) * (n : ℝ) ^ E) := by
      have hle_exp : Real.log ((N₀ : ℝ) + 2) ≤ (Real.log ((N₀ : ℝ) + 2) + A) * (n : ℝ) ^ E := by
        nlinarith [hlogN₀_pos, hA_pos, hnE_ge1]
      calc (N₀ : ℝ) + 1 ≤ (N₀ : ℝ) + 2 := by linarith
        _ = Real.exp (Real.log ((N₀ : ℝ) + 2)) :=
            (Real.exp_log (by have : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀; linarith)).symm
        _ ≤ Real.exp ((Real.log ((N₀ : ℝ) + 2) + A) * (n : ℝ) ^ E) := Real.exp_le_exp.mpr hle_exp
    have hterm2 : Real.exp (A * (n : ℝ) ^ E) ≤
        Real.exp ((Real.log ((N₀ : ℝ) + 2) + A) * (n : ℝ) ^ E) :=
      Real.exp_le_exp.mpr (by nlinarith [hlogN₀_pos, hnE_ge1])
    have hsum_le : (N₀ : ℝ) + 1 + Real.exp (A * (n : ℝ) ^ E) ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ E) := by
      calc (N₀ : ℝ) + 1 + Real.exp (A * (n : ℝ) ^ E)
          ≤ 2 * Real.exp ((Real.log ((N₀ : ℝ) + 2) + A) * (n : ℝ) ^ E) := by linarith
        _ = Real.exp (Real.log 2 + (Real.log ((N₀ : ℝ) + 2) + A) * (n : ℝ) ^ E) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (K * (n : ℝ) ^ E) :=
            Real.exp_le_exp.mpr (by dsimp only [K]; nlinarith [hlog2_pos, hnE_ge1])
        _ = (2 : ℝ) ^ (c * (n : ℝ) ^ E) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1
            dsimp only [c]
            field_simp [hlog2_pos.ne']
    exact hram_le.trans (hN_le_sum.trans hsum_le)

/-- **Theorem 3 (`thm:linear`)**: for every pair of positive integers `r, m`, there exists
`c = c(r, m) > 0` (independent of `d`) such that for all `d, n : ℕ`,
`R_r^{d, 1, m}(n, n) ≤ 2 ^ (c * n ^ (4 * r ^ 2 * m ^ 2))`. -/
theorem thm_linear (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n : ℕ),
      (semiAlgRamsey r d 1 m n n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ (4 * r ^ 2 * m ^ 2)) := by
  obtain ⟨c, hc, hsharp⟩ := thm_linear_sharp r m hr hm
  refine ⟨c, hc, fun d n ↦ (hsharp d n).trans ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE_ne : r * (2 * m) * (r * (2 * m) - 2 * m + 1) ≠ 0 := by
      have h1 : 0 < r * (2 * m) := Nat.mul_pos hr (by omega)
      have h2 : 0 < r * (2 * m) - 2 * m + 1 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    have h4_ne : 4 * r ^ 2 * m ^ 2 ≠ 0 := by positivity
    simp [zero_pow hE_ne, zero_pow h4_ne]
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) ?_
    have hsub : r * (2 * m) - 2 * m + 1 ≤ r * (2 * m) := by
      have hle : 2 * m ≤ r * (2 * m) := Nat.le_mul_of_pos_left (2 * m) hr
      omega
    calc r * (2 * m) * (r * (2 * m) - 2 * m + 1)
        ≤ r * (2 * m) * (r * (2 * m)) := Nat.mul_le_mul_left _ hsub
      _ = 4 * r ^ 2 * m ^ 2 := by ring

private lemma semiAlgRamsey_zero_r_le (d D m n : ℕ) :
    semiAlgRamsey 0 d D m n n ≤ n := by
  rw [semiAlgRamsey_le_iff, isSemiAlgRamsey_iff]
  intro H _
  by_cases hempty : (∅ : Finset (Fin n)) ∈ H.edges
  · left
    have hcl : H.IsClique (univ : Finset (Fin n)) := by
      rw [isClique_iff]
      intro e he _
      rwa [Finset.card_eq_zero.mp he]
    simpa using hcl.card_le_cliqueNum
  · right
    have hind : H.IsStrongIndep (univ : Finset (Fin n)) := by
      rw [isStrongIndep_iff]
      intro e he_mem _
      have he0 := H.edge_card e he_mem
      rw [Finset.card_eq_zero.mp he0] at he_mem
      exact hempty he_mem
    simpa using hind.card_le_indepNum

private lemma semiAlgRamsey_zero_m_le (r d D n : ℕ) :
    semiAlgRamsey r d D 0 n n ≤ n := by
  rw [semiAlgRamsey_le_iff, isSemiAlgRamsey_iff]
  intro H hH
  rcases (isSemiAlg_def d D 0 H).mp hH with ⟨σ, hσ⟩
  rcases empty_or_complete_of_isSemiAlgOrder_zero hσ with hemp | hcomp
  · right
    have hind : (H.mapEquiv σ).IsStrongIndep (univ : Finset (Fin (Fintype.card (Fin n)))) := by
      rw [isStrongIndep_iff]
      intro e he_mem _
      exact hemp e ((H.mapEquiv σ).edge_card e he_mem) he_mem
    rw [← indepNum_mapEquiv σ H]
    simpa [Fintype.card_fin] using hind.card_le_indepNum
  · left
    have hcl : (H.mapEquiv σ).IsClique (univ : Finset (Fin (Fintype.card (Fin n)))) := by
      rw [isClique_iff]
      intro e he _
      exact hcomp e he
    rw [← cliqueNum_mapEquiv σ H]
    simpa [Fintype.card_fin] using hcl.card_le_cliqueNum

private lemma semiAlgRamsey_one_le_one (r d D m : ℕ) :
    semiAlgRamsey r d D m 1 1 ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact semiAlgRamsey_zero_r_le d D m 1
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · rw [semiAlgRamsey_self_left le_rfl le_rfl]
    · rw [semiAlgRamsey_eq_min_of_lt (Or.inl hr2)]
      simp

private lemma nat_lt_towerTwo_three (n : ℕ) :
    (n : ℝ) < Real.towerTwo 3 ((n : ℝ) ^ (1 : ℝ)) := by
  rw [Real.rpow_one]
  have h1 : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self (n := n)
  have h2 : (2 : ℝ) ^ n = Real.towerTwo 2 (n : ℝ) := by
    rw [Real.towerTwo_two, Real.rpow_natCast]
  exact h1.trans_le (h2.le.trans (Real.towerTwo_mono_left (by decide : 2 ≤ 3) (n : ℝ)))

/-- **Tower-depth `k(1) = 3` consequence of Theorem 3 at `D = 1`**: for all `r, m : ℕ`, there
exists `c > 0` (independent of `d`) such that for all `d, n : ℕ`,
`R_r^{d, 1, m}(n, n) < towerTwo 3 (n ^ c)`. -/
theorem semiAlgRamsey_semiLinear_lt_towerTwo_three (r m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n : ℕ),
      (semiAlgRamsey r d 1 m n n : ℝ) < Real.towerTwo 3 ((n : ℝ) ^ c) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, by norm_num, fun d n ↦
      (by exact_mod_cast semiAlgRamsey_zero_r_le d 1 m n :
        (semiAlgRamsey 0 d 1 m n n : ℝ) ≤ (n : ℝ)).trans_lt (nat_lt_towerTwo_three n)⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, by norm_num, fun d n ↦
        (by exact_mod_cast semiAlgRamsey_zero_m_le r d 1 n :
          (semiAlgRamsey r d 1 0 n n : ℝ) ≤ (n : ℝ)).trans_lt (nat_lt_towerTwo_three n)⟩
    · obtain ⟨c₀, hc₀, hlin⟩ := thm_linear r m hr hm
      let M : ℕ := 4 * r ^ 2 * m ^ 2
      let a : ℕ := ⌈c₀⌉₊ + 1
      let C : ℕ := a + M
      have hC_pos : (0 : ℝ) < (C : ℝ) := by
        have : 0 < C := by dsimp only [C, a]; omega
        exact_mod_cast this
      refine ⟨(C : ℝ), hC_pos, fun d n ↦ ?_⟩
      rcases lt_or_ge n 2 with hn2 | hn2
      · rcases Nat.eq_zero_or_pos n with rfl | hn1
        · rw [semiAlgRamsey_zero_left, Nat.cast_zero, Real.zero_rpow hC_pos.ne']
          exact Real.towerTwo_pos (by decide) 0
        · have hn_eq : n = 1 := by omega
          subst hn_eq
          have hle : (semiAlgRamsey r d 1 m 1 1 : ℝ) ≤ 1 := by
            exact_mod_cast semiAlgRamsey_one_le_one r d 1 m
          have htw : Real.towerTwo 3 ((1 : ℝ) ^ (C : ℝ)) = 4 := by
            rw [Real.one_rpow, show Real.towerTwo 3 1 = (2 : ℝ) ^ ((2 : ℝ) ^ (1 : ℝ)) from rfl]
            norm_num
          rw [Nat.cast_one, htw]
          linarith
      · refine (hlin d n).trans_lt ?_
        have hc₀_lt : c₀ < (2 : ℝ) ^ a := by
          have h1 : c₀ ≤ (⌈c₀⌉₊ : ℝ) := Nat.le_ceil c₀
          have h2 : (⌈c₀⌉₊ : ℝ) < (a : ℝ) := by
            dsimp only [a]
            push_cast
            linarith
          have h3 : (a : ℝ) < (2 : ℝ) ^ a := by
            exact_mod_cast Nat.lt_two_pow_self (n := a)
          exact (h1.trans_lt h2).trans h3
        have h2a_le : (2 : ℝ) ^ a ≤ (n : ℝ) ^ a :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2) a
        have hnM_pos : (0 : ℝ) < (n : ℝ) ^ M :=
          pow_pos (by exact_mod_cast (by omega : 0 < n)) M
        have hexp_lt : c₀ * (n : ℝ) ^ M < (2 : ℝ) ^ ((n : ℝ) ^ (C : ℝ)) := by
          calc c₀ * (n : ℝ) ^ M
              < (2 : ℝ) ^ a * (n : ℝ) ^ M := mul_lt_mul_of_pos_right hc₀_lt hnM_pos
            _ ≤ (n : ℝ) ^ a * (n : ℝ) ^ M := mul_le_mul_of_nonneg_right h2a_le hnM_pos.le
            _ = (n : ℝ) ^ C := by dsimp only [C]; rw [← pow_add]
            _ = (n : ℝ) ^ (C : ℝ) := (Real.rpow_natCast (n : ℝ) C).symm
            _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ (C : ℝ)) := Real.le_towerTwo 2 _
        rw [show Real.towerTwo 3 ((n : ℝ) ^ (C : ℝ)) =
            (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) ^ (C : ℝ))) from rfl]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt

end Theorem3

/-! ### 4. Theorem 5 (`thm:multicolor`) and the `r = 1` Boundary Analysis -/

section Theorem5

/-- **Sharp `r = 1` pigeonhole bound**: for any `p ≥ 1` and any `p`-covering coloring `F` of the
complete `1`-uniform hypergraph on `Fin N`, some color class has clique number at least `N / p`.
-/
theorem exists_cliqueNum_ge_div_of_coveringColoring_one {p N : ℕ} (hp : 1 ≤ p)
    {F : Fin p → UniformHypergraph 1 (Fin N)} (hF : IsCoveringColoring F) :
    ∃ col : Fin p, N ≤ p * (F col).cliqueNum ∧ (N : ℝ) / (p : ℝ) ≤ ((F col).cliqueNum : ℝ) := by
  classical
  let C : Fin p → Finset (Fin N) := fun col ↦ univ.filter fun v : Fin N ↦ ({v} : Finset (Fin N)) ∈
    (F col).edges
  have hC_clique : ∀ col : Fin p, (F col).IsClique (C col) := by
    intro col
    rw [isClique_iff]
    intro e he heC
    rcases Finset.card_eq_one.mp he with ⟨v, rfl⟩
    exact (mem_filter.mp (heC (mem_singleton_self v))).2
  have hcov : (univ : Finset (Fin N)) ⊆ univ.biUnion C := by
    intro v _
    rcases (isCoveringColoring_iff.mp hF) {v} (card_singleton v) with ⟨col, hcol⟩
    exact mem_biUnion.mpr ⟨col, mem_univ col, mem_filter.mpr ⟨mem_univ v, hcol⟩⟩
  have hsum : N ≤ ∑ col : Fin p, #(C col) := by
    calc N = #(univ : Finset (Fin N)) := by simp
      _ ≤ #(univ.biUnion C) := card_le_card hcov
      _ ≤ ∑ col : Fin p, #(C col) := card_biUnion_le
  have hp_ne : (univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, mem_univ _⟩
  obtain ⟨col, -, hmax⟩ := Finset.exists_max_image univ (fun c : Fin p ↦ #(C c)) hp_ne
  have hN_le : N ≤ p * #(C col) := by
    calc N ≤ ∑ c : Fin p, #(C c) := hsum
      _ ≤ ∑ _c : Fin p, #(C col) := Finset.sum_le_sum fun c _ ↦ hmax c (mem_univ c)
      _ = p * #(C col) := by rw [Finset.sum_const, card_fin, smul_eq_mul]
  have hcl_le : #(C col) ≤ (F col).cliqueNum := (hC_clique col).card_le_cliqueNum
  have hN_le' : N ≤ p * (F col).cliqueNum := hN_le.trans (Nat.mul_le_mul_left p hcl_le)
  refine ⟨col, hN_le', ?_⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ hpR]
  have hR : (N : ℝ) ≤ (p : ℝ) * ((F col).cliqueNum : ℝ) := by exact_mod_cast hN_le'
  linarith

private lemma exists_cliqueNum_ge_two_of_coveringColoring_ge_two {r p N : ℕ} (hr : 2 ≤ r)
    (hp : 1 ≤ p) (hN : 2 ≤ N) {F : Fin p → UniformHypergraph r (Fin N)}
    (hF : IsCoveringColoring F) :
    ∃ col : Fin p, 2 ≤ (F col).cliqueNum := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · let e : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
      intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    have he : #e = 2 := card_pair hne
    rcases (isCoveringColoring_iff.mp hF) e he with ⟨col, hcol⟩
    have hcl : (F col).IsClique e := by
      rw [isClique_iff]
      intro e' he' he'sub
      rwa [eq_of_subset_of_card_le he'sub (by rw [he', he])]
    exact ⟨col, by simpa [he] using hcl.card_le_cliqueNum⟩
  · refine ⟨⟨0, hp⟩, ?_⟩
    have hmin := min_card_sub_one_le_cliqueNum (F ⟨0, hp⟩) (by omega)
    rw [Fintype.card_fin] at hmin
    omega

private lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log (N : ℝ) := by
  have hexp1 : Real.exp 1 < (N : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (N : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1

private lemma exists_multicolor_semilinear_asymptotic (r m p : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hp : 1 ≤ p) :
    ∃ (c : ℝ) (N_big : ℕ), 0 < c ∧ 3 ≤ N_big ∧
      ∀ (d N : ℕ), N_big ≤ N → ∀ (F : Fin p → UniformHypergraph r (Fin N)),
        IsSemiAlgCoveringColoring d 1 m F →
        ∃ col : Fin p, (Real.log (N : ℝ)) ^ c ≤ ((F col).cliqueNum : ℝ) := by
  let m' : ℕ := Nat.factorial r * m + r * r
  have hm' : 1 ≤ m' := by
    have : 1 ≤ r * r := Nat.mul_le_mul hr hr
    omega
  let k : ℕ := p * (2 * m')
  have hk : 1 ≤ k := by dsimp only [k]; nlinarith
  obtain ⟨c₀, hc₀, N₀, hhom⟩ := exists_simultaneous_homogeneous_primitive r k hr hk
  let E : ℕ := r * k * (r * k - k + 1)
  have hE_pos : 0 < E := by
    have h1 : 0 < r * k := Nat.mul_pos hr hk
    have h2 : 0 < r * k - k + 1 := by omega
    exact Nat.mul_pos h1 h2
  let α : ℝ := (1 : ℝ) / (E : ℝ)
  have hα_pos : 0 < α := by positivity
  let c : ℝ := α / 2
  have hc_pos : 0 < c := by positivity
  let L_thr : ℝ := max ((1 / c₀) ^ (1 / c)) (((r : ℝ) / c₀) ^ (1 / α))
  let N_big : ℕ := max (max N₀ 3) (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨c, N_big, hc_pos, le_trans (le_max_right _ _) (le_max_left _ _), fun d N hN F hF ↦ ?_⟩
  have hN₀ : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_exp : ⌈Real.exp L_thr⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  -- Convert each color class `F col` to the common standard vertex order on `Fin N`.
  have hord : ∀ col : Fin p, (F col).IsSemiLinearOrder (d + 1) m' := by
    intro col
    have h := (hF.2 col).isSemiAlgOrder
    simpa [isSemiLinearOrder_iff, m'] using h
  have hmat : ∀ col : Fin p, ∃ M : Matrix (Fin (2 * m' * r)) (Fin N) ℝ,
      IsPrimitiveWitnessMatrix M (F col) :=
    fun col ↦ IsSemiLinearOrder.exists_primitiveWitnessMatrix hr (hord col)
  choose M hM using hmat
  let B : Fin k → Matrix (Fin r) (Fin N) ℝ := fun idx ↦
    blockOfStackedMatrix (M (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
  obtain ⟨C, hC_card, hC_hom⟩ := hhom N hN₀ B
  have hF_hom : ∀ col : Fin p, (F col).IsClique C ∨ (F col).IsStrongIndep C := by
    intro col
    rcases isPrimitiveWitnessMatrix_iff.mp (hM col) with ⟨φ, hφ⟩
    rw [hφ]
    refine isClique_or_isStrongIndep_boolComb fun ℓ ↦ ?_
    have h := hC_hom (finProdFinEquiv (col, ℓ))
    have hB : B (finProdFinEquiv (col, ℓ)) = blockOfStackedMatrix (M col) ℓ := by
      dsimp only [B]
      rw [Equiv.symm_apply_apply]
    rwa [hB] at h
  have hlogN_ge : L_thr ≤ Real.log (N : ℝ) := by
    have hexp_le : Real.exp L_thr ≤ (N : ℝ) := by
      have h1 : Real.exp L_thr ≤ (⌈Real.exp L_thr⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp L_thr⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp L_thr⌉₊ ≤ N)
      exact h1.trans h2
    calc L_thr = Real.log (Real.exp L_thr) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hC_ge_r : r ≤ C.card := by
    have hlog_r : ((r : ℝ) / c₀) ^ (1 / α) ≤ Real.log (N : ℝ) :=
      (le_max_right _ _).trans hlogN_ge
    have hrpow_r : (r : ℝ) / c₀ ≤ (Real.log (N : ℝ)) ^ α := by
      have hpos : (0 : ℝ) ≤ (r : ℝ) / c₀ := by positivity
      calc (r : ℝ) / c₀ = (((r : ℝ) / c₀) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul hpos, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        _ ≤ (Real.log (N : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hlog_r hα_pos.le
    have hmul : (r : ℝ) ≤ c₀ * (Real.log (N : ℝ)) ^ α := by
      have h := mul_le_mul_of_nonneg_left hrpow_r hc₀.le
      have heq : c₀ * ((r : ℝ) / c₀) = (r : ℝ) := by field_simp [hc₀.ne']
      linarith
    exact_mod_cast (hmul.trans hC_card)
  have hC_ge_pow : (Real.log (N : ℝ)) ^ c ≤ (C.card : ℝ) := by
    have hlog_c : (1 / c₀) ^ (1 / c) ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN_ge
    have hrpow_c : 1 / c₀ ≤ (Real.log (N : ℝ)) ^ c := by
      have hpos : (0 : ℝ) ≤ 1 / c₀ := by positivity
      calc 1 / c₀ = ((1 / c₀) ^ (1 / c)) ^ c := by
            rw [← Real.rpow_mul hpos, one_div_mul_cancel hc_pos.ne', Real.rpow_one]
        _ ≤ (Real.log (N : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) hlog_c hc_pos.le
    have h1_le : 1 ≤ c₀ * (Real.log (N : ℝ)) ^ c := by
      have h := mul_le_mul_of_nonneg_left hrpow_c hc₀.le
      have heq : c₀ * (1 / c₀) = 1 := by field_simp [hc₀.ne']
      linarith
    have hsplit : (Real.log (N : ℝ)) ^ α = (Real.log (N : ℝ)) ^ c * (Real.log (N : ℝ)) ^ c := by
      rw [← Real.rpow_add hlogN_pos]
      congr 1
      dsimp only [c]
      ring
    calc (Real.log (N : ℝ)) ^ c = 1 * (Real.log (N : ℝ)) ^ c := (one_mul _).symm
      _ ≤ (c₀ * (Real.log (N : ℝ)) ^ c) * (Real.log (N : ℝ)) ^ c :=
          mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg hlogN_pos.le _)
      _ = c₀ * (Real.log (N : ℝ)) ^ α := by rw [hsplit]; ring
      _ ≤ (C.card : ℝ) := hC_card
  obtain ⟨e, heC, he_card⟩ := Finset.exists_subset_card_eq hC_ge_r
  obtain ⟨col, hcol_edge⟩ := (isCoveringColoring_iff.mp hF.1) e he_card
  have hcol_cl : (F col).IsClique C :=
    (hF_hom col).resolve_right fun hind ↦ isStrongIndep_iff.mp hind e hcol_edge heC
  exact ⟨col, hC_ge_pow.trans (by exact_mod_cast hcol_cl.card_le_cliqueNum)⟩

private lemma rpow_log_le_two_of_le {N N_big : ℕ} {c : ℝ} (hN_big : 3 ≤ N_big) (hN : N ≤ N_big)
    (hc_pos : 0 < c)
    (hc_le : c ≤ Real.log 2 / (Real.log (Real.log (N_big : ℝ)) + 1)) :
    (Real.log (N : ℝ)) ^ c ≤ 2 := by
  have hlogNbig_gt1 : 1 < Real.log (N_big : ℝ) := one_lt_log_of_three_le hN_big
  have hll_pos : 0 < Real.log (Real.log (N_big : ℝ)) := Real.log_pos hlogNbig_gt1
  rcases le_or_gt (Real.log (N : ℝ)) 1 with hle1 | hgt1
  · rcases le_or_gt (Real.log (N : ℝ)) 0 with hle0 | hgt0
    · have h0 : Real.log (N : ℝ) = 0 := by
        rcases Nat.eq_zero_or_pos N with rfl | hNpos
        · simp
        · exact le_antisymm hle0 (Real.log_nonneg (by exact_mod_cast hNpos))
      rw [h0, Real.zero_rpow hc_pos.ne']
      norm_num
    · calc (Real.log (N : ℝ)) ^ c ≤ (1 : ℝ) ^ c := Real.rpow_le_rpow hgt0.le hle1 hc_pos.le
        _ = 1 := Real.one_rpow c
        _ ≤ 2 := by norm_num
  · have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      simp at hgt1
      linarith
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (N_big : ℝ) :=
      Real.log_le_log (by exact_mod_cast hNpos) (by exact_mod_cast hN)
    have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (N_big : ℝ)) + 1 := by
      have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (N_big : ℝ)) :=
        Real.log_le_log (by linarith) hlog_le
      linarith
    have hprod_le : c * Real.log (Real.log (N : ℝ)) ≤ Real.log 2 := by
      have hden_pos : 0 < Real.log (Real.log (N_big : ℝ)) + 1 := by linarith
      calc c * Real.log (Real.log (N : ℝ))
          ≤ c * (Real.log (Real.log (N_big : ℝ)) + 1) := mul_le_mul_of_nonneg_left hll_le hc_pos.le
        _ ≤ Real.log 2 := (le_div_iff₀ hden_pos).mp hc_le
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log (N : ℝ))]
    calc Real.exp (Real.log (Real.log (N : ℝ)) * c)
        = Real.exp (c * Real.log (Real.log (N : ℝ))) := by ring_nf
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hprod_le
      _ = 2 := Real.exp_log (by norm_num)

/-- **Theorem 5 (`thm:multicolor`, all `r ≥ 1`, `N ≥ p + 1`)**: for all positive integers
`r, m, p`, there exists `c = c(r, m, p) > 0` (independent of `d`) such that for every `d`, every
`N ≥ p + 1`, and every `p`-covering coloring `F` of the complete `r`-uniform hypergraph on `Fin N`
whose color classes are semi-linear of complexity `(d, 1, m)`, some color class has clique number
at least `(log N) ^ c`. -/
theorem thm_multicolor_large (r m p : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d N : ℕ), p + 1 ≤ N →
      ∀ (F : Fin p → UniformHypergraph r (Fin N)),
        IsSemiAlgCoveringColoring d 1 m F →
        ∃ col : Fin p, (Real.log (N : ℝ)) ^ c ≤ ((F col).cliqueNum : ℝ) := by
  obtain ⟨c₁, N_big, hc₁, hN_big3, hasymp⟩ :=
    exists_multicolor_semilinear_asymptotic r m p hr hm hp
  have hlogNbig_gt1 : 1 < Real.log (N_big : ℝ) := one_lt_log_of_three_le hN_big3
  have hll_pos : 0 < Real.log (Real.log (N_big : ℝ)) := Real.log_pos hlogNbig_gt1
  let c : ℝ := min c₁ (Real.log 2 / (Real.log (Real.log (N_big : ℝ)) + 1))
  have hc_pos : 0 < c :=
    lt_min hc₁ (div_pos (Real.log_pos (by norm_num)) (by linarith))
  refine ⟨c, hc_pos, fun d N hN F hF ↦ ?_⟩
  rcases le_or_gt N_big N with hge | hlt
  · obtain ⟨col, hcol⟩ := hasymp d N hge F hF
    have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) :=
      hlogNbig_gt1.le.trans (Real.log_le_log (by positivity) (by exact_mod_cast hge))
    exact ⟨col, (Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (min_le_left _ _)).trans hcol⟩
  · have h2 : ∃ col : Fin p, 2 ≤ (F col).cliqueNum := by
      rcases eq_or_lt_of_le hr with rfl | hr2
      · obtain ⟨col, hmul, -⟩ := exists_cliqueNum_ge_div_of_coveringColoring_one hp hF.1
        refine ⟨col, ?_⟩
        by_contra hlt2
        have hle1 : (F col).cliqueNum ≤ 1 := by omega
        have : p * (F col).cliqueNum ≤ p := by nlinarith
        omega
      · exact exists_cliqueNum_ge_two_of_coveringColoring_ge_two hr2 hp (by omega) hF.1
    obtain ⟨col, hcol⟩ := h2
    exact ⟨col, (rpow_log_le_two_of_le hN_big3 hlt.le hc_pos (min_le_right _ _)).trans
      (by exact_mod_cast hcol)⟩

/-- **Theorem 5 (`thm:multicolor`, unconditional for all `N : ℕ` when `r ≥ 2`)**: for every
`r ≥ 2`, `m ≥ 1`, and `p ≥ 1`, there exists `c = c(r, m, p) > 0` (independent of `d`) such that
for every `d, N : ℕ` and every `p`-covering coloring `F` of the complete `r`-uniform hypergraph on
`Fin N` whose color classes are semi-linear of complexity `(d, 1, m)`, some color class has clique
number at least `(log N) ^ c`. -/
theorem thm_multicolor (r m p : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d N : ℕ),
      ∀ (F : Fin p → UniformHypergraph r (Fin N)),
        IsSemiAlgCoveringColoring d 1 m F →
        ∃ col : Fin p, (Real.log (N : ℝ)) ^ c ≤ ((F col).cliqueNum : ℝ) := by
  obtain ⟨c₁, N_big, hc₁, hN_big3, hasymp⟩ :=
    exists_multicolor_semilinear_asymptotic r m p (by omega) hm hp
  have hlogNbig_gt1 : 1 < Real.log (N_big : ℝ) := one_lt_log_of_three_le hN_big3
  have hll_pos : 0 < Real.log (Real.log (N_big : ℝ)) := Real.log_pos hlogNbig_gt1
  let c : ℝ := min c₁ (Real.log 2 / (Real.log (Real.log (N_big : ℝ)) + 1))
  have hc_pos : 0 < c :=
    lt_min hc₁ (div_pos (Real.log_pos (by norm_num)) (by linarith))
  refine ⟨c, hc_pos, fun d N F hF ↦ ?_⟩
  rcases lt_or_ge N 2 with hN2 | hN2
  · refine ⟨⟨0, hp⟩, ?_⟩
    have hlog0 : Real.log (N : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp
      · have hN1 : N = 1 := by omega
        subst hN1
        simp
    rw [hlog0, Real.zero_rpow hc_pos.ne']
    exact Nat.cast_nonneg _
  · rcases le_or_gt N_big N with hge | hlt
    · obtain ⟨col, hcol⟩ := hasymp d N hge F hF
      have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) :=
        hlogNbig_gt1.le.trans (Real.log_le_log (by positivity) (by exact_mod_cast hge))
      exact ⟨col, (Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (min_le_left _ _)).trans hcol⟩
    · obtain ⟨col, hcol⟩ :=
        exists_cliqueNum_ge_two_of_coveringColoring_ge_two hr hp hN2 hF.1
      exact ⟨col, (rpow_log_le_two_of_le hN_big3 hlt.le hc_pos (min_le_right _ _)).trans
        (by exact_mod_cast hcol)⟩

/-- Multicolor semi-linear Ramsey number upper bound derived from `thm_multicolor_large`:
for all `r, m, p ≥ 1`, there exists `C = C(r, m, p) > 0` (independent of `d`) such that
`multicolorSemiAlgRamsey r d 1 m p n ≤ 2 ^ (C * n ^ C)` for all `d, n : ℕ` with `n ≥ 1`. -/
theorem multicolorSemiAlgRamsey_le_two_rpow (r m p : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 1 ≤ n →
      (multicolorSemiAlgRamsey r d 1 m p n : ℝ) ≤ (2 : ℝ) ^ (C * (n : ℝ) ^ C) := by
  obtain ⟨c, hc, hmulti⟩ := thm_multicolor_large r m p hr hm hp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_pos : 0 < Real.log ((p : ℝ) + 3) := by
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact Real.log_pos (by linarith)
  let C : ℝ := max (1 / c) ((Real.log 2 + Real.log ((p : ℝ) + 3) + 1) / Real.log 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun d n hn ↦ ?_⟩
  let X : ℝ := max ((p + 1 : ℕ) : ℝ) (Real.exp ((n : ℝ) ^ (1 / c)))
  have hX_nn : 0 ≤ X := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  let N : ℕ := ⌈X⌉₊
  have hN_ge_p1 : p + 1 ≤ N := by
    have h : ((p + 1 : ℕ) : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil X)
    exact_mod_cast h
  have hN_ge_exp : Real.exp ((n : ℝ) ^ (1 / c)) ≤ (N : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil X)
  have hram : IsMulticolorSemiAlgRamsey r d 1 m p n N := by
    rw [isMulticolorSemiAlgRamsey_iff]
    intro F hF
    obtain ⟨col, hcol⟩ := hmulti d N hN_ge_p1 F hF
    rw [hasMonoClique_iff]
    refine ⟨col, ?_⟩
    have hlog_ge : (n : ℝ) ^ (1 / c) ≤ Real.log (N : ℝ) := by
      calc (n : ℝ) ^ (1 / c) = Real.log (Real.exp ((n : ℝ) ^ (1 / c))) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    have hn_le : (n : ℝ) ≤ (Real.log (N : ℝ)) ^ c := by
      calc (n : ℝ) = ((n : ℝ) ^ (1 / c)) ^ c := by
            rw [← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hc.ne', Real.rpow_one]
        _ ≤ (Real.log (N : ℝ)) ^ c :=
            Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_ge hc.le
    exact_mod_cast (hn_le.trans hcol)
  have hram_le : (multicolorSemiAlgRamsey r d 1 m p n : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (multicolorSemiAlgRamsey_le_iff.mpr hram)
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnC_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ C := Real.one_le_rpow hnR1 hC_pos.le
  have hpow_le : (n : ℝ) ^ (1 / c) ≤ (n : ℝ) ^ C :=
    Real.rpow_le_rpow_of_exponent_le hnR1 (le_max_left _ _)
  have hN_le : (N : ℝ) ≤ ((p : ℝ) + 2) + Real.exp ((n : ℝ) ^ C) := by
    have hceil : (N : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
    have hX_le : X ≤ ((p + 1 : ℕ) : ℝ) + Real.exp ((n : ℝ) ^ (1 / c)) :=
      max_le (by linarith [Real.exp_pos ((n : ℝ) ^ (1 / c))])
        (by linarith [Nat.cast_nonneg (α := ℝ) (p + 1)])
    have hexp_le : Real.exp ((n : ℝ) ^ (1 / c)) ≤ Real.exp ((n : ℝ) ^ C) :=
      Real.exp_le_exp.mpr hpow_le
    push_cast at hX_le
    linarith
  have hterm1 : (p : ℝ) + 2 ≤ Real.exp ((Real.log ((p : ℝ) + 3) + 1) * (n : ℝ) ^ C) := by
    calc (p : ℝ) + 2 ≤ (p : ℝ) + 3 := by linarith
      _ = Real.exp (Real.log ((p : ℝ) + 3)) :=
          (Real.exp_log (by have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; linarith)).symm
      _ ≤ Real.exp ((Real.log ((p : ℝ) + 3) + 1) * (n : ℝ) ^ C) :=
          Real.exp_le_exp.mpr (by nlinarith [hlogp_pos, hnC_ge1])
  have hterm2 : Real.exp ((n : ℝ) ^ C) ≤
      Real.exp ((Real.log ((p : ℝ) + 3) + 1) * (n : ℝ) ^ C) :=
    Real.exp_le_exp.mpr (by nlinarith [hlogp_pos, hnC_ge1])
  have hC_ge : Real.log 2 + Real.log ((p : ℝ) + 3) + 1 ≤ C * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp (le_max_right _ _)
  have hsum_le : ((p : ℝ) + 2) + Real.exp ((n : ℝ) ^ C) ≤ (2 : ℝ) ^ (C * (n : ℝ) ^ C) := by
    calc ((p : ℝ) + 2) + Real.exp ((n : ℝ) ^ C)
        ≤ 2 * Real.exp ((Real.log ((p : ℝ) + 3) + 1) * (n : ℝ) ^ C) := by linarith
      _ = Real.exp (Real.log 2 + (Real.log ((p : ℝ) + 3) + 1) * (n : ℝ) ^ C) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp ((C * Real.log 2) * (n : ℝ) ^ C) :=
          Real.exp_le_exp.mpr (by nlinarith [hlog2_pos, hnC_ge1, hC_ge])
      _ = (2 : ℝ) ^ (C * (n : ℝ) ^ C) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
  exact hram_le.trans (hN_le.trans hsum_le)

/-- **Small-`N` boundary witness at `r = 1, p = 3, N = 3`**: assigning each of the `3` vertices to
its own singleton color class produces a `(1, 1, 1)` semi-linear `3`-covering coloring in which
every color class has `cliqueNum = 1 < (log 3) ^ c` for every `c > 0`. Thus the `N ≥ p + 1`
(or `r ≥ 2`) hypothesis in Theorem 5 cannot be dropped for `r = 1`. -/
theorem thm_multicolor_one_small_counterexample :
    ∃ F : Fin 3 → UniformHypergraph 1 (Fin 3),
      IsSemiAlgCoveringColoring 1 1 1 F ∧
      (∀ col : Fin 3, (F col).cliqueNum = 1) ∧
      ∀ c : ℝ, 0 < c → ∀ col : Fin 3, ((F col).cliqueNum : ℝ) < (Real.log (3 : ℝ)) ^ c := by
  let F : Fin 3 → UniformHypergraph 1 (Fin 3) := fun col ↦
    ⟨{({col} : Finset (Fin 3))}, fun e he ↦ by
      rw [mem_singleton.mp he]
      exact card_singleton col⟩
  have hcov : IsCoveringColoring F := by
    rw [isCoveringColoring_iff]
    intro e he
    rcases Finset.card_eq_one.mp he with ⟨v, rfl⟩
    exact ⟨v, mem_singleton_self {v}⟩
  have hsa : ∀ col : Fin 3, (F col).IsSemiAlg 1 1 1 := by
    intro col
    refine IsSemiAlgOrder.isSemiAlg ?_
    rw [isSemiAlgOrder_def]
    let P : Fin 3 → Fin 1 → ℝ := fun v _ ↦ (v.1 : ℝ)
    let f : Fin 1 → MvPolynomial (Fin 1 × Fin 1) ℝ :=
      fun _ ↦ MvPolynomial.X (0, 0) - MvPolynomial.C (col.1 : ℝ)
    let Φ : (Fin 1 → SignType) → Bool := fun s ↦ decide (s 0 = 0)
    refine ⟨P, f, Φ, fun _ ↦ ?_, ?_⟩
    · have hX : (MvPolynomial.X (0, 0) : MvPolynomial (Fin 1 × Fin 1) ℝ).totalDegree ≤ 1 :=
        (totalDegree_X _).le
      have hC : (MvPolynomial.C (col.1 : ℝ) : MvPolynomial (Fin 1 × Fin 1) ℝ).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_C]
        omega
      exact totalDegree_sub_le _ _ |>.trans (max_le hX hC)
    · ext e
      by_cases he : #e = 1
      · rcases Finset.card_eq_one.mp he with ⟨v, rfl⟩
        rw [mem_semiAlgHypergraph_edges_of_card (card_singleton v)]
        have hemb : ({v} : Finset (Fin 3)).orderEmbOfFin (card_singleton v) 0 = v :=
          mem_singleton.mp (orderEmbOfFin_mem {v} (card_singleton v) 0)
        have heval : semiAlgEval P (f 0)
            (({v} : Finset (Fin 3)).orderEmbOfFin (card_singleton v)) =
            (v.1 : ℝ) - (col.1 : ℝ) := by
          rw [semiAlgEval_def]
          dsimp only [f, P]
          simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, hemb]
        change ({v} : Finset (Fin 3)) ∈ ({({col} : Finset (Fin 3))} : Finset (Finset (Fin 3))) ↔
          Φ (semiAlgSignVec P f (({v} : Finset (Fin 3)).orderEmbOfFin (card_singleton v))) = true
        dsimp only [Φ]
        rw [mem_singleton, singleton_inj, decide_eq_true_eq, semiAlgSignVec_apply, heval,
          _root_.sign_eq_zero_iff, sub_eq_zero]
        constructor
        · rintro rfl; rfl
        · intro hcast
          exact Fin.ext (by exact_mod_cast hcast)
      · constructor
        · intro hm
          exact absurd ((F col).edge_card e hm) he
        · intro hm
          exact absurd ((semiAlgHypergraph P f Φ).edge_card e hm) he
  have hcl : ∀ col : Fin 3, (F col).cliqueNum = 1 := by
    intro col
    refine le_antisymm ?_ ?_
    · rw [cliqueNum_le_iff]
      intro C hC
      have hsub : C ⊆ {col} := by
        intro v hv
        have hmem : ({v} : Finset (Fin 3)) ∈ (F col).edges :=
          isClique_iff.mp hC (card_singleton v) (singleton_subset_iff.mpr hv)
        have hveq : v = col := singleton_inj.mp (mem_singleton.mp hmem)
        exact mem_singleton.mpr hveq
      simpa using card_le_card hsub
    · have hsing : (F col).IsClique ({col} : Finset (Fin 3)) := by
        rw [isClique_iff]
        intro e he hesub
        rcases Finset.card_eq_one.mp he with ⟨v, rfl⟩
        have hveq : v = col := mem_singleton.mp (hesub (mem_singleton_self v))
        subst hveq
        exact mem_singleton_self _
      simpa using hsing.card_le_cliqueNum
  refine ⟨F, ⟨hcov, hsa⟩, hcl, fun c hc col ↦ ?_⟩
  rw [hcl col, Nat.cast_one]
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    have hexp1 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (3 : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
  exact Real.one_lt_rpow hlog3 hc

end Theorem5

end Papers.arxiv_2208_01010
