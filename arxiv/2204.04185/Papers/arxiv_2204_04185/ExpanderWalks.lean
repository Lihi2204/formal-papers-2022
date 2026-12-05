module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
public import Papers.arxiv_2204_04185.GeneralBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lazy Random Walk Spectral Contraction and Mixing (Section 6.3)

Establishes the degree ratio `degRatio G`, the lazy random walk transition matrix `lazyWalkMat G`,
its reversibility and column-sum bound (`≤ degRatio G`), `ℓ²` spectral contraction directly from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger`, and the `L^∞` mixing bound
`lazyWalkMat_pow_mixing` needed for Theorem 6.5 (`ExpanderRouting.lean`).

## Main definitions

* `Papers.arxiv_2204_04185.degRatio`: degree ratio `d_* = max_v d_v / min_v d_v`
  (`main.tex` L782).
* `Papers.arxiv_2204_04185.lazyWalkMat`: lazy random walk transition matrix `P = (I + D⁻¹ A)/2`.

## Main results

* `Papers.arxiv_2204_04185.lazyWalkMat_pow_col_sum_le`: column sums of `P^t` are `≤ degRatio G`.
* `Papers.arxiv_2204_04185.lazyWalkMat_pow_mixing`: `(d_v / totalVol) / 2 ≤ (P^t) u v` once
  `(2 / G.normSpectralGap) * log (2 N^2) ≤ t`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph Matrix

section DegreeRatio

universe u

variable {V : Type u} [Fintype V]

/-- Degree ratio `d_* = (max_v d_v) / (min_v d_v)` (`main.tex` L782–783). -/
noncomputable def degRatio (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.maxDegree : ℝ) / (G.minDegree : ℝ)

theorem degRatio_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    degRatio G = (G.maxDegree : ℝ) / (G.minDegree : ℝ) := by
  rfl

theorem degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hvw rfl).elim
  | @cons _ u _ hadj _ => exact (G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj⟩

theorem minDegree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.minDegree := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact degree_pos_of_connected hconn hcard v

theorem one_le_degRatio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ degRatio G := by
  have : Nonempty V := hconn.nonempty
  have hmin_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
    exact_mod_cast minDegree_pos_of_connected hconn hcard
  rw [degRatio, one_le_div hmin_pos]
  exact_mod_cast G.minDegree_le_maxDegree

end DegreeRatio

section LazyRandomWalk

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Lazy random walk transition matrix `P(u, v) = 1/2 · δ_{u,v} + 1/(2 d_u) · 1_{G.Adj u v}`. -/
noncomputable def lazyWalkMat (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (if u = v then (1 : ℝ) / 2 else 0) +
      (if G.Adj u v then (1 : ℝ) / (2 * (G.degree u : ℝ)) else 0)

theorem lazyWalkMat_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    lazyWalkMat G u v =
      (if u = v then (1 : ℝ) / 2 else 0) +
        (if G.Adj u v then (1 : ℝ) / (2 * (G.degree u : ℝ)) else 0) := by
  rfl

/-- Symmetric conjugated lazy walk operator `M = I - (1 / 2) • 𝓛_G`. -/
private noncomputable def symLazyMat (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) - ((1 : ℝ) / 2) • G.normLapMatrix

theorem lazyWalkMat_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    0 ≤ lazyWalkMat G u v := by
  rw [lazyWalkMat_apply]
  split_ifs <;> positivity

theorem lazyWalkMat_row_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    ∑ v : V, lazyWalkMat G u v = 1 := by
  have hd : (0 : ℝ) < (G.degree u : ℝ) := by
    exact_mod_cast degree_pos_of_connected hconn hcard u
  simp_rw [lazyWalkMat_apply, Finset.sum_add_distrib]
  have h1 : (∑ v : V, if u = v then (1 : ℝ) / 2 else 0) = 1 / 2 := by
    simp [Finset.sum_ite_eq]
  have h2 : (∑ v : V, if G.Adj u v then (1 : ℝ) / (2 * (G.degree u : ℝ)) else 0) = 1 / 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_nb : (Finset.univ.filter fun v : V ↦ G.Adj u v).card = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard_nb]
    field_simp
  linarith

theorem lazyWalkMat_pow_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (t : ℕ) (u v : V), 0 ≤ (lazyWalkMat G ^ t) u v
  | 0, u, v => by simp [Matrix.one_apply]; split_ifs <;> norm_num
  | t + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (lazyWalkMat_pow_nonneg G t u w) (lazyWalkMat_nonneg G w v)

theorem lazyWalkMat_pow_row_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∀ (t : ℕ) (u : V), ∑ v : V, (lazyWalkMat G ^ t) u v = 1
  | 0, u => by simp [Matrix.one_apply]
  | t + 1, u => by
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ w : V, ∑ v : V, (lazyWalkMat G ^ t) u w * lazyWalkMat G w v
        = ∑ w : V, (lazyWalkMat G ^ t) u w * ∑ v : V, lazyWalkMat G w v := by
          refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ w : V, (lazyWalkMat G ^ t) u w := by
          simp_rw [lazyWalkMat_row_sum hconn hcard, mul_one]
      _ = 1 := lazyWalkMat_pow_row_sum hconn hcard t u

private theorem symLazyMat_apply_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (u v : V) :
    symLazyMat G u v =
      Real.sqrt (G.degree u) * lazyWalkMat G u v / Real.sqrt (G.degree v) := by
  have hdu : (0 : ℝ) < (G.degree u : ℝ) := by
    exact_mod_cast degree_pos_of_connected hconn hcard u
  have hdv : (0 : ℝ) < (G.degree v : ℝ) := by
    exact_mod_cast degree_pos_of_connected hconn hcard v
  have hdu_ne : G.degree u ≠ 0 := (degree_pos_of_connected hconn hcard u).ne'
  have hsu : 0 < Real.sqrt (G.degree u) := Real.sqrt_pos.mpr hdu
  have hsv : 0 < Real.sqrt (G.degree v) := Real.sqrt_pos.mpr hdv
  simp only [symLazyMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    G.normLapMatrix_apply, lazyWalkMat_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, hdu_ne, G.loopless.irrefl u, add_zero]
    field_simp
    ring
  · simp only [huv, ↓reduceIte, zero_add]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, Real.sqrt_mul hdu.le]
      have hsq : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = (G.degree u : ℝ) :=
        Real.mul_self_sqrt hdu.le
      field_simp
      nlinarith [hsq]
    · simp [hadj]

private theorem symLazyMat_pow_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∀ (t : ℕ) (u v : V),
      (symLazyMat G ^ t) u v =
        Real.sqrt (G.degree u) * (lazyWalkMat G ^ t) u v / Real.sqrt (G.degree v)
  | 0, u, v => by
    have hdu : (0 : ℝ) < (G.degree u : ℝ) := by
      exact_mod_cast degree_pos_of_connected hconn hcard u
    have hsu : 0 < Real.sqrt (G.degree u) := Real.sqrt_pos.mpr hdu
    simp only [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp [hsu.ne']
    · simp [huv]
  | t + 1, u, v => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hmul : ∀ w : V, (symLazyMat G ^ t) u w * symLazyMat G w v =
        Real.sqrt (G.degree u) * ((lazyWalkMat G ^ t) u w * lazyWalkMat G w v) /
          Real.sqrt (G.degree v) := by
      intro w
      rw [symLazyMat_pow_apply hconn hcard t u w, symLazyMat_apply_eq hconn hcard w v]
      have hdw : (0 : ℝ) < (G.degree w : ℝ) := by
        exact_mod_cast degree_pos_of_connected hconn hcard w
      have hsw : 0 < Real.sqrt (G.degree w) := Real.sqrt_pos.mpr hdw
      field_simp
    simp_rw [hmul, ← Finset.sum_div, ← Finset.mul_sum]

private theorem symLazyMat_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (symLazyMat G).IsSymm := by
  unfold symLazyMat
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    G.isSymm_normLapMatrix.eq]

/-- Reversibility of the `t`-step lazy random walk: `d_u * P^t(u, v) = d_v * P^t(v, u)`. -/
theorem lazyWalkMat_pow_reversible {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (t : ℕ) (u v : V) :
    (G.degree u : ℝ) * (lazyWalkMat G ^ t) u v =
      (G.degree v : ℝ) * (lazyWalkMat G ^ t) v u := by
  have hsym_pow : (symLazyMat G ^ t).IsSymm := by
    induction t with
    | zero => exact Matrix.isSymm_one
    | succ t ih =>
      rw [pow_succ, Matrix.IsSymm, Matrix.transpose_mul, ih.eq, (symLazyMat_isSymm G).eq,
        ← pow_succ', pow_succ]
  have h1 := symLazyMat_pow_apply hconn hcard t u v
  have h2 := symLazyMat_pow_apply hconn hcard t v u
  have heq : (symLazyMat G ^ t) u v = (symLazyMat G ^ t) v u := by
    have := congrArg (fun M : Matrix V V ℝ ↦ M v u) hsym_pow.eq
    simpa [Matrix.transpose_apply] using this
  rw [h1, h2] at heq
  have hdu : (0 : ℝ) < (G.degree u : ℝ) := by
    exact_mod_cast degree_pos_of_connected hconn hcard u
  have hdv : (0 : ℝ) < (G.degree v : ℝ) := by
    exact_mod_cast degree_pos_of_connected hconn hcard v
  have hsu : 0 < Real.sqrt (G.degree u) := Real.sqrt_pos.mpr hdu
  have hsv : 0 < Real.sqrt (G.degree v) := Real.sqrt_pos.mpr hdv
  have hcross : Real.sqrt (G.degree u) * (lazyWalkMat G ^ t) u v * Real.sqrt (G.degree u) =
      Real.sqrt (G.degree v) * (lazyWalkMat G ^ t) v u * Real.sqrt (G.degree v) := by
    have h' := (div_eq_div_iff hsv.ne' hsu.ne').mp heq
    linarith
  have hsqu : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = (G.degree u : ℝ) :=
    Real.mul_self_sqrt hdu.le
  have hsqv : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
    Real.mul_self_sqrt hdv.le
  calc (G.degree u : ℝ) * (lazyWalkMat G ^ t) u v
      = (Real.sqrt (G.degree u) * Real.sqrt (G.degree u)) * (lazyWalkMat G ^ t) u v := by
          rw [hsqu]
    _ = Real.sqrt (G.degree u) * (lazyWalkMat G ^ t) u v * Real.sqrt (G.degree u) := by ring
    _ = Real.sqrt (G.degree v) * (lazyWalkMat G ^ t) v u * Real.sqrt (G.degree v) := hcross
    _ = (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) * (lazyWalkMat G ^ t) v u := by ring
    _ = (G.degree v : ℝ) * (lazyWalkMat G ^ t) v u := by rw [hsqv]

/-- Column sum bound: `∑ u, P^t(u, w) ≤ degRatio G`. -/
theorem lazyWalkMat_pow_col_sum_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (t : ℕ) (w : V) :
    ∑ u : V, (lazyWalkMat G ^ t) u w ≤ degRatio G := by
  have hmin_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
    exact_mod_cast minDegree_pos_of_connected hconn hcard
  have hterm : ∀ u : V, (lazyWalkMat G ^ t) u w ≤ degRatio G * (lazyWalkMat G ^ t) w u := by
    intro u
    have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := by
      exact_mod_cast degree_pos_of_connected hconn hcard u
    have hrev := lazyWalkMat_pow_reversible hconn hcard t u w
    have hratio : (G.degree w : ℝ) / (G.degree u : ℝ) ≤ degRatio G := by
      rw [degRatio]
      have hdw_le : (G.degree w : ℝ) ≤ (G.maxDegree : ℝ) := by
        exact_mod_cast G.degree_le_maxDegree w
      have hmin_le : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by
        exact_mod_cast G.minDegree_le_degree u
      calc (G.degree w : ℝ) / (G.degree u : ℝ)
          ≤ (G.maxDegree : ℝ) / (G.degree u : ℝ) := by gcongr
        _ ≤ (G.maxDegree : ℝ) / (G.minDegree : ℝ) := by gcongr
    have hp_nn : 0 ≤ (lazyWalkMat G ^ t) w u := lazyWalkMat_pow_nonneg G t w u
    have heq : (lazyWalkMat G ^ t) u w =
        ((G.degree w : ℝ) / (G.degree u : ℝ)) * (lazyWalkMat G ^ t) w u := by
      field_simp; linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_right hratio hp_nn
  calc ∑ u : V, (lazyWalkMat G ^ t) u w
      ≤ ∑ u : V, degRatio G * (lazyWalkMat G ^ t) w u := Finset.sum_le_sum fun u _ ↦ hterm u
    _ = degRatio G * ∑ u : V, (lazyWalkMat G ^ t) w u := (Finset.mul_sum _ _ _).symm
    _ = degRatio G := by rw [lazyWalkMat_pow_row_sum hconn hcard t w, mul_one]

omit [DecidableEq V] in
private theorem psd_cauchy_schwarz {M : Matrix V V ℝ} (hsym : M.IsSymm)
    (hpsd : ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) (x y : V → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  have hsym_bilin : ∀ a b : V → ℝ, a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    intro a b
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ (x ⬝ᵥ (M *ᵥ x)) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) +
      t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
    intro t
    have h0 := hpsd (x + t • y)
    have hexp : (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
        (x ⬝ᵥ (M *ᵥ x)) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsym_bilin y x]
      simp only [smul_eq_mul]
      ring
    linarith
  by_cases hy : y ⬝ᵥ (M *ᵥ y) = 0
  · have hlin : ∀ t : ℝ, 0 ≤ (x ⬝ᵥ (M *ᵥ x)) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) := by
      intro t; have := hquad t; rw [hy, mul_zero, add_zero] at this; exact this
    have hxy0 : x ⬝ᵥ (M *ᵥ y) = 0 := by
      by_contra hne
      have h1 := hlin (-(x ⬝ᵥ (M *ᵥ x) + 1) / (2 * (x ⬝ᵥ (M *ᵥ y))))
      have hcalc : 2 * (-(x ⬝ᵥ (M *ᵥ x) + 1) / (2 * (x ⬝ᵥ (M *ᵥ y)))) * (x ⬝ᵥ (M *ᵥ y)) =
          -(x ⬝ᵥ (M *ᵥ x) + 1) := by field_simp
      linarith
    rw [hxy0, hy]; norm_num
  · have hy_pos : 0 < y ⬝ᵥ (M *ᵥ y) := lt_of_le_of_ne (hpsd y) (Ne.symm hy)
    have hmin := hquad (-(x ⬝ᵥ (M *ᵥ y)) / (y ⬝ᵥ (M *ᵥ y)))
    have hclear : (y ⬝ᵥ (M *ᵥ y)) *
        ((x ⬝ᵥ (M *ᵥ x)) + 2 * (-(x ⬝ᵥ (M *ᵥ y)) / (y ⬝ᵥ (M *ᵥ y))) * (x ⬝ᵥ (M *ᵥ y)) +
          (-(x ⬝ᵥ (M *ᵥ y)) / (y ⬝ᵥ (M *ᵥ y))) ^ 2 * (y ⬝ᵥ (M *ᵥ y))) =
        (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y)) ^ 2 := by
      field_simp; ring
    have hnn : 0 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y)) ^ 2 := by
      rw [← hclear]; exact mul_nonneg hy_pos.le hmin
    linarith

private theorem symLazyMat_contraction {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (g : V → ℝ)
    (horth : g ⬝ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0) :
    (symLazyMat G *ᵥ g) ⬝ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0 ∧
      (symLazyMat G *ᵥ g) ⬝ᵥ (symLazyMat G *ᵥ g) ≤
        (1 - G.normSpectralGap / 2) ^ 2 * (g ⬝ᵥ g) := by
  have hM_psd : ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (symLazyMat G *ᵥ x) := by
    intro x
    let f : V → ℝ := fun v ↦ x v / Real.sqrt (G.degree v)
    have hx_eq : x = fun v ↦ Real.sqrt (G.degree v) * f v := by
      ext v
      have hdv : (0 : ℝ) < (G.degree v : ℝ) := by
        exact_mod_cast degree_pos_of_connected hconn hcard v
      have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
      simp [f, mul_div_cancel₀ _ hsv]
    have hL_le : x ⬝ᵥ (G.normLapMatrix *ᵥ x) ≤ 2 * (x ⬝ᵥ x) := by
      rw [hx_eq, G.dotProduct_mulVec_normLapMatrix_mul_sqrt f]
      have hnorm : (fun v ↦ Real.sqrt (G.degree v) * f v) ⬝ᵥ
          (fun v ↦ Real.sqrt (G.degree v) * f v) = ∑ v : V, f v ^ 2 * (G.degree v : ℝ) := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        nlinarith
      rw [hnorm]
      have hden_nn : 0 ≤ ∑ v : V, f v ^ 2 * (G.degree v : ℝ) :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      rcases hden_nn.eq_or_lt with h0 | hpos
      · have hf0 : ∀ v : V, f v = 0 := by
          intro v
          have hterm := Finset.single_le_sum
            (f := fun u ↦ f u ^ 2 * (G.degree u : ℝ))
            (fun u _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ v)
          have hdv : (0 : ℝ) < (G.degree v : ℝ) := by
            exact_mod_cast degree_pos_of_connected hconn hcard v
          have hsq0 : f v ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp hsq0
        have hfeq : f = 0 := funext hf0
        rw [hfeq, Matrix.mulVec_zero, dotProduct_zero]
        simp
      · have hray := G.normRayleigh_le_two f
        rw [G.normRayleigh_def, div_le_iff₀ hpos] at hray
        exact hray
    have hquad : x ⬝ᵥ (symLazyMat G *ᵥ x) =
        (x ⬝ᵥ x) - (1 / 2) * (x ⬝ᵥ (G.normLapMatrix *ᵥ x)) := by
      simp only [symLazyMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have hM_ray : ∀ h : V → ℝ, h ⬝ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0 →
      h ⬝ᵥ (symLazyMat G *ᵥ h) ≤ (1 - G.normSpectralGap / 2) * (h ⬝ᵥ h) := by
    intro h hh
    let f : V → ℝ := fun v ↦ h v / Real.sqrt (G.degree v)
    have hh_eq : h = fun v ↦ Real.sqrt (G.degree v) * f v := by
      ext v
      have hdv : (0 : ℝ) < (G.degree v : ℝ) := by
        exact_mod_cast degree_pos_of_connected hconn hcard v
      have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
      simp [f, mul_div_cancel₀ _ hsv]
    have horth_f : ∑ v : V, f v * (G.degree v : ℝ) = 0 := by
      rw [← hh]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hdv : (0 : ℝ) < (G.degree v : ℝ) := by
        exact_mod_cast degree_pos_of_connected hconn hcard v
      have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
        Real.mul_self_sqrt hdv.le
      have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
      dsimp only [f]
      calc h v / Real.sqrt (G.degree v) * (G.degree v : ℝ)
          = h v / Real.sqrt (G.degree v) *
              (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) := by rw [hsq]
        _ = h v * Real.sqrt (G.degree v) := by field_simp
    have hnorm : h ⬝ᵥ h = ∑ v : V, f v ^ 2 * (G.degree v : ℝ) := by
      rw [hh_eq]; simp only [dotProduct]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      nlinarith
    have hquad : h ⬝ᵥ (symLazyMat G *ᵥ h) =
        (h ⬝ᵥ h) - (1 / 2) * (h ⬝ᵥ (G.normLapMatrix *ᵥ h)) := by
      simp only [symLazyMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hnn : 0 ≤ h ⬝ᵥ h := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (h v)
    rcases hnn.eq_or_lt with h0 | hpos
    · have hh0 : h = 0 := funext fun v ↦ by
        have hle := Finset.single_le_sum (f := fun u ↦ h u * h u)
          (fun u _ ↦ mul_self_nonneg (h u)) (Finset.mem_univ v)
        have hsq0 : h v * h v = 0 := le_antisymm (hle.trans h0.symm.le) (mul_self_nonneg (h v))
        exact mul_self_eq_zero.mp hsq0
      rw [hh0, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
    · have hgap := G.normSpectralGap_le_normRayleigh horth_f (hnorm ▸ hpos)
      rw [G.normRayleigh_def, le_div_iff₀ (hnorm ▸ hpos), ← hnorm] at hgap
      have hL_ge : G.normSpectralGap * (h ⬝ᵥ h) ≤ h ⬝ᵥ (G.normLapMatrix *ᵥ h) := by
        rw [hh_eq, G.dotProduct_mulVec_normLapMatrix_mul_sqrt f]
        simpa [hh_eq] using hgap
      linarith
  have hM_sqrt : symLazyMat G *ᵥ (fun v ↦ Real.sqrt (G.degree v)) =
      fun v ↦ Real.sqrt (G.degree v) := by
    simp only [symLazyMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      G.normLapMatrix_mulVec_sqrt_degree, smul_zero, sub_zero]
  have hMg_orth : (symLazyMat G *ᵥ g) ⬝ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, (symLazyMat_isSymm G).eq,
      hM_sqrt, dotProduct_comm, horth]
  refine ⟨hMg_orth, ?_⟩
  have hcs := psd_cauchy_schwarz (symLazyMat_isSymm G) hM_psd g (symLazyMat G *ᵥ g)
  have hlhs : g ⬝ᵥ (symLazyMat G *ᵥ (symLazyMat G *ᵥ g)) =
      (symLazyMat G *ᵥ g) ⬝ᵥ (symLazyMat G *ᵥ g) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (symLazyMat_isSymm G).eq]
  rw [hlhs] at hcs
  have h1 := hM_ray g horth
  have h2 := hM_ray (symLazyMat G *ᵥ g) hMg_orth
  have hMg_nn : 0 ≤ (symLazyMat G *ᵥ g) ⬝ᵥ (symLazyMat G *ᵥ g) :=
    Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _
  have hc_nn : 0 ≤ 1 - G.normSpectralGap / 2 := by
    have := G.normSpectralGap_le_two; linarith
  have hprod : (g ⬝ᵥ (symLazyMat G *ᵥ g)) *
      ((symLazyMat G *ᵥ g) ⬝ᵥ (symLazyMat G *ᵥ (symLazyMat G *ᵥ g))) ≤
      ((1 - G.normSpectralGap / 2) * (g ⬝ᵥ g)) *
        ((1 - G.normSpectralGap / 2) * ((symLazyMat G *ᵥ g) ⬝ᵥ (symLazyMat G *ᵥ g))) :=
    mul_le_mul h1 h2 (hM_psd _) (mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  have hcomb := hcs.trans hprod
  rcases hMg_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · nlinarith

private theorem symLazyMat_pow_contraction {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∀ (t : ℕ) (g : V → ℝ), g ⬝ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0 →
      (symLazyMat G ^ t *ᵥ g) ⬝ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0 ∧
      (symLazyMat G ^ t *ᵥ g) ⬝ᵥ (symLazyMat G ^ t *ᵥ g) ≤
        (1 - G.normSpectralGap / 2) ^ (2 * t) * (g ⬝ᵥ g)
  | 0, g, horth => by simp [horth]
  | t + 1, g, horth => by
    obtain ⟨ho, hle⟩ := symLazyMat_pow_contraction hconn hcard t g horth
    obtain ⟨ho', hle'⟩ := symLazyMat_contraction hconn hcard (symLazyMat G ^ t *ᵥ g) ho
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine ⟨ho', ?_⟩
    calc (symLazyMat G *ᵥ (symLazyMat G ^ t *ᵥ g)) ⬝ᵥ (symLazyMat G *ᵥ (symLazyMat G ^ t *ᵥ g))
        ≤ (1 - G.normSpectralGap / 2) ^ 2 *
            ((symLazyMat G ^ t *ᵥ g) ⬝ᵥ (symLazyMat G ^ t *ᵥ g)) := hle'
      _ ≤ (1 - G.normSpectralGap / 2) ^ 2 *
            ((1 - G.normSpectralGap / 2) ^ (2 * t) * (g ⬝ᵥ g)) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = (1 - G.normSpectralGap / 2) ^ (2 * (t + 1)) * (g ⬝ᵥ g) := by
          rw [← mul_assoc, ← pow_add]; ring_nf

/-- Mixing time bound: once `(2 / G.normSpectralGap) * log (2 N²) ≤ t`, the `t`-step lazy walk
transition probability satisfies `(1 / 2) * μ(v) ≤ (P^t) u v` for all `u, v`, where
`μ(v) = d_v / vol(G)`. -/
theorem lazyWalkMat_pow_mixing {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (t : ℕ)
    (ht : (2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2) ≤ (t : ℝ))
    (u v : V) :
    ((G.degree v : ℝ) / (G.totalVol : ℝ)) / 2 ≤ (lazyWalkMat G ^ t) u v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hvol_pos : (0 : ℝ) < (G.totalVol : ℝ) := by
    have h1 : 0 < G.degree u := degree_pos_of_connected hconn hcard u
    have h2 : G.degree u ≤ G.totalVol := by
      simpa [SimpleGraph.totalVol, SimpleGraph.vol] using
        Finset.single_le_sum (f := fun x : V ↦ G.degree x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ u)
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hlam_pos : 0 < G.normSpectralGap := by
    have hc := G.two_div_totalVol_le_conductance hconn
    have hcond_pos : 0 < G.conductance := lt_of_lt_of_le (by positivity) hc
    exact lt_of_lt_of_le (by positivity) G.conductance_sq_div_two_le_normSpectralGap
  have hvol_le : (G.totalVol : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : G.totalVol ≤ Fintype.card V * Fintype.card V := by
      calc G.totalVol = ∑ x : V, G.degree x := rfl
        _ ≤ ∑ _x : V, Fintype.card V := Finset.sum_le_sum fun x _ ↦ (G.degree_lt_card_verts x).le
        _ = Fintype.card V * Fintype.card V := by simp
    exact_mod_cast (by simpa [sq] using h1 : G.totalVol ≤ Fintype.card V ^ 2)
  let ψ : V → ℝ := fun x ↦ Real.sqrt (G.degree x) / Real.sqrt (G.totalVol : ℝ)
  have hψ_norm : ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, ψ]
    have hterm : ∀ x : V, Real.sqrt (G.degree x) / Real.sqrt (G.totalVol : ℝ) *
        (Real.sqrt (G.degree x) / Real.sqrt (G.totalVol : ℝ)) =
        (G.degree x : ℝ) / (G.totalVol : ℝ) := by
      intro x
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_self_sqrt hvol_pos.le]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : (∑ x : V, (G.degree x : ℝ)) = (G.totalVol : ℝ) := by
      simp [SimpleGraph.totalVol, SimpleGraph.vol]
    rw [hsum, div_self hvol_pos.ne']
  have hM_ψ : ∀ k : ℕ, symLazyMat G ^ k *ᵥ ψ = ψ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      have hψ_smul : ψ = (Real.sqrt (G.totalVol : ℝ))⁻¹ • (fun x ↦ Real.sqrt (G.degree x)) := by
        ext x; simp [ψ, div_eq_inv_mul]
      rw [hψ_smul, Matrix.mulVec_smul]
      congr 1
      simp only [symLazyMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        G.normLapMatrix_mulVec_sqrt_degree, smul_zero, sub_zero]
  let e_v : V → ℝ := fun x ↦ if x = v then 1 else 0
  let g : V → ℝ := e_v - (ψ v) • ψ
  have hg_orth : g ⬝ᵥ (fun x ↦ Real.sqrt (G.degree x)) = 0 := by
    have hsqrt_smul : (fun x ↦ Real.sqrt (G.degree x)) = Real.sqrt (G.totalVol : ℝ) • ψ := by
      ext x; simp [ψ, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hvol_pos).ne']
    rw [hsqrt_smul, dotProduct_smul, smul_eq_mul]
    have hgψ : g ⬝ᵥ ψ = 0 := by
      simp only [g, sub_dotProduct, smul_dotProduct, smul_eq_mul, hψ_norm, mul_one]
      have hev : e_v ⬝ᵥ ψ = ψ v := by simp [dotProduct, e_v]
      linarith
    rw [hgψ, mul_zero]
  have hg_norm_le : g ⬝ᵥ g ≤ 1 := by
    have h1 : g ⬝ᵥ g = 1 - (ψ v) ^ 2 := by
      have hev_norm : e_v ⬝ᵥ e_v = 1 := by simp [dotProduct, e_v]
      have hev_ψ : e_v ⬝ᵥ ψ = ψ v := by simp [dotProduct, e_v]
      simp only [g, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hev_norm, hev_ψ, hψ_norm]
      rw [dotProduct_comm ψ e_v, hev_ψ]
      ring
    nlinarith [sq_nonneg (ψ v)]
  have hcontr := (symLazyMat_pow_contraction hconn hcard t g hg_orth).2
  have hM_ev : (symLazyMat G ^ t *ᵥ e_v) u = (symLazyMat G ^ t) u v := by
    simp [Matrix.mulVec, dotProduct, e_v]
  have hM_decomp : (symLazyMat G ^ t *ᵥ g) u = (symLazyMat G ^ t) u v - ψ v * ψ u := by
    simp only [g, Matrix.mulVec_sub, Matrix.mulVec_smul, hM_ψ t, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hM_ev]
  have hcoord_sq : ((symLazyMat G ^ t) u v - ψ v * ψ u) ^ 2 ≤
      (1 - G.normSpectralGap / 2) ^ (2 * t) := by
    have hsingle : ((symLazyMat G ^ t *ᵥ g) u) ^ 2 ≤
        (symLazyMat G ^ t *ᵥ g) ⬝ᵥ (symLazyMat G ^ t *ᵥ g) := by
      rw [sq]
      exact Finset.single_le_sum
        (f := fun x ↦ (symLazyMat G ^ t *ᵥ g) x * (symLazyMat G ^ t *ᵥ g) x)
        (fun x _ ↦ mul_self_nonneg _) (Finset.mem_univ u)
    rw [hM_decomp] at hsingle
    have hnn : 0 ≤ (1 - G.normSpectralGap / 2) ^ (2 * t) := by
      have : 0 ≤ 1 - G.normSpectralGap / 2 := by have := G.normSpectralGap_le_two; linarith
      positivity
    exact hsingle.trans (hcontr.trans (by nlinarith))
  have hpow_le : (1 - G.normSpectralGap / 2) ^ t ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
    have h1 : 1 - G.normSpectralGap / 2 ≤ Real.exp (-(G.normSpectralGap / 2)) := by
      linarith [Real.add_one_le_exp (-(G.normSpectralGap / 2))]
    have hnn : 0 ≤ 1 - G.normSpectralGap / 2 := by have := G.normSpectralGap_le_two; linarith
    have h2 : (1 - G.normSpectralGap / 2) ^ t ≤
        Real.exp (-(G.normSpectralGap / 2) * (t : ℝ)) := by
      calc (1 - G.normSpectralGap / 2) ^ t
          ≤ (Real.exp (-(G.normSpectralGap / 2))) ^ t := pow_le_pow_left₀ hnn h1 t
        _ = Real.exp ((t : ℝ) * (-(G.normSpectralGap / 2))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-(G.normSpectralGap / 2) * (t : ℝ)) := by ring_nf
    have hN_pos : (0 : ℝ) < 2 * (Fintype.card V : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
      positivity
    have hexp_le : -(G.normSpectralGap / 2) * (t : ℝ) ≤
        -Real.log (2 * (Fintype.card V : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ G.normSpectralGap / 2)
      have hsimp : (G.normSpectralGap / 2) *
          ((2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2)) =
          Real.log (2 * (Fintype.card V : ℝ) ^ 2) := by field_simp
      linarith
    calc (1 - G.normSpectralGap / 2) ^ t
        ≤ Real.exp (-(G.normSpectralGap / 2) * (t : ℝ)) := h2
      _ ≤ Real.exp (-Real.log (2 * (Fintype.card V : ℝ) ^ 2)) := Real.exp_le_exp.mpr hexp_le
      _ = 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
          rw [Real.exp_neg, Real.exp_log hN_pos, one_div]
  have habs_le : |(symLazyMat G ^ t) u v - ψ v * ψ u| ≤
      1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
    have hnn : 0 ≤ (1 - G.normSpectralGap / 2) ^ t := by
      have : 0 ≤ 1 - G.normSpectralGap / 2 := by have := G.normSpectralGap_le_two; linarith
      positivity
    have hsq_eq : (1 - G.normSpectralGap / 2) ^ (2 * t) =
        ((1 - G.normSpectralGap / 2) ^ t) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [hsq_eq] at hcoord_sq
    have hle1 : |(symLazyMat G ^ t) u v - ψ v * ψ u| ≤ (1 - G.normSpectralGap / 2) ^ t := by
      have h := Real.sqrt_le_sqrt hcoord_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn] at h
    exact hle1.trans hpow_le
  have hdu : (1 : ℝ) ≤ (G.degree u : ℝ) := by
    exact_mod_cast degree_pos_of_connected hconn hcard u
  have hdv : (1 : ℝ) ≤ (G.degree v : ℝ) := by
    exact_mod_cast degree_pos_of_connected hconn hcard v
  have hsu : 1 ≤ Real.sqrt (G.degree u) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsv : 1 ≤ Real.sqrt (G.degree v) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hM_low : ψ v * ψ u - 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ (symLazyMat G ^ t) u v := by
    linarith [(abs_le.mp habs_le).1]
  have hψ_prod : ψ v * ψ u =
      Real.sqrt (G.degree v) * Real.sqrt (G.degree u) / (G.totalVol : ℝ) := by
    dsimp only [ψ]
    rw [div_mul_div_comm, Real.mul_self_sqrt hvol_pos.le]
  have hhalf_le : 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ (ψ v * ψ u) / 2 := by
    rw [hψ_prod]
    have hprod_ge1 : 1 ≤ Real.sqrt (G.degree v) * Real.sqrt (G.degree u) := by nlinarith
    have h1 : 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ 1 / (2 * (G.totalVol : ℝ)) := by
      gcongr
    have h2 : 1 / (2 * (G.totalVol : ℝ)) ≤
        (Real.sqrt (G.degree v) * Real.sqrt (G.degree u) / (G.totalVol : ℝ)) / 2 := by
      rw [div_div, mul_comm (G.totalVol : ℝ) 2]
      gcongr
    exact h1.trans h2
  have hM_ge : (ψ v * ψ u) / 2 ≤ (symLazyMat G ^ t) u v := by linarith
  rw [symLazyMat_pow_apply hconn hcard t u v, hψ_prod] at hM_ge
  have hsu_pos : 0 < Real.sqrt (G.degree u) := by linarith
  have hsv_pos : 0 < Real.sqrt (G.degree v) := by linarith
  have hsqv : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hM_ge
    (by positivity : 0 ≤ Real.sqrt (G.degree v) / Real.sqrt (G.degree u))
  have hlhs_eq : Real.sqrt (G.degree v) / Real.sqrt (G.degree u) *
      (Real.sqrt (G.degree v) * Real.sqrt (G.degree u) / (G.totalVol : ℝ) / 2) =
      ((G.degree v : ℝ) / (G.totalVol : ℝ)) / 2 := by
    field_simp; nlinarith
  have hrhs_eq : Real.sqrt (G.degree v) / Real.sqrt (G.degree u) *
      (Real.sqrt (G.degree u) * (lazyWalkMat G ^ t) u v / Real.sqrt (G.degree v)) =
      (lazyWalkMat G ^ t) u v := by
    field_simp
  linarith

end LazyRandomWalk

end Papers.arxiv_2204_04185
