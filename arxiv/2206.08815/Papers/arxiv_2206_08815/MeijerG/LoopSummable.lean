module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.MeijerG.Core

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import all Papers.arxiv_2206_08815.MeijerG.Core

/-!
# Meijer $G$-Function Convergence Domain and Loop-Contour Residue Summability

This module defines the full convergence domain `IsMeijerGDomain` for the Meijer $G$-function
$G^{m,n}_{p,q}(\mathbf{a}; \mathbf{b} \mid z)$ (covering both the sectorial Mellin--Barnes regime
$p + q < 2(m + n)$ and the right- and left-loop residue regimes $2(m + n) \le p + q$), exports
membership characterizations for `meijerGRightPoleSet` and `meijerGLeftPoleSet`, and proves
absolute summability of the residue series over `meijerGRightPoleSet` and `meijerGLeftPoleSet`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08815.IsMeijerGDomain`, `Papers.arxiv_2206_08815.isMeijerGDomain_iff`:
  full domain predicate combining the sectorial and loop-contour convergence conditions.
* `Papers.arxiv_2206_08815.isMeijerGDomain_succ_left_iff`,
  `Papers.arxiv_2206_08815.isMeijerGDomain_succ_right_iff`,
  `Papers.arxiv_2206_08815.isMeijerGDomain_swap_iff`: index-shift symmetries of
  `IsMeijerGDomain`.
* `Papers.arxiv_2206_08815.mem_meijerGRightPoleSet_iff`,
  `Papers.arxiv_2206_08815.mem_meijerGLeftPoleSet_iff`: membership characterizations of
  `meijerGRightPoleSet` and `meijerGLeftPoleSet`.
* `Papers.arxiv_2206_08815.summable_residue_meijerGRightPoleSet`: summability of residues of
  `meijerGIntegrand` over `meijerGRightPoleSet` when $p < q$ or $p = q \land \|z\| < 1$.
* `Papers.arxiv_2206_08815.summable_residue_meijerGLeftPoleSet`: summability of residues of
  `meijerGIntegrand` over `meijerGLeftPoleSet` when $q < p$ or $p = q \land 1 < \|z\|$.

## Source correspondence

In `ABEv2.tex` (`arXiv:2206.08815v2`):
* Appendix A (`\label{Appendix_Meijer G}`, `\eqref{Meijer G}` and DLMF §16.17.1--§16.17.2):
  `IsMeijerGDomain`, `summable_residue_meijerGRightPoleSet`,
  `summable_residue_meijerGLeftPoleSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Real ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### Full convergence domain `IsMeijerGDomain`, symmetry, and pole-set membership -/

/-- Full convergence domain of $G^{m,n}_{p,q}(\mathbf{a}; \mathbf{b} \mid z)$: $z \ne 0$ and
either the sectorial Mellin--Barnes condition $p + q < 2(m + n)$ with
$|\arg z| < ((m + n) - (p + q)/2)\pi$, or the loop-contour condition $2(m + n) \le p + q$ with
$p \ne q$ or $\|z\| \ne 1$. -/
def IsMeijerGDomain (m n p q : ℕ) (z : ℂ) : Prop :=
  z ≠ 0 ∧
    ((p + q < 2 * (m + n) ∧ |z.arg| < ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi) ∨
      (2 * (m + n) ≤ p + q ∧ (p < q ∨ q < p ∨ (p = q ∧ ‖z‖ ≠ 1))))

/-- Unfolding characterization of `IsMeijerGDomain`. -/
theorem isMeijerGDomain_iff {m n p q : ℕ} {z : ℂ} :
    IsMeijerGDomain m n p q z ↔
      z ≠ 0 ∧
        ((p + q < 2 * (m + n) ∧ |z.arg| < ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi) ∨
          (2 * (m + n) ≤ p + q ∧ (p < q ∨ q < p ∨ (p = q ∧ ‖z‖ ≠ 1)))) :=
  Iff.rfl

/-- Shifting $(n, p, q) \mapsto (n + 1, p + 1, q + 1)$ preserves `IsMeijerGDomain`. -/
theorem isMeijerGDomain_succ_left_iff {m n p q : ℕ} {z : ℂ} :
    IsMeijerGDomain m (n + 1) (p + 1) (q + 1) z ↔ IsMeijerGDomain m n p q z := by
  have h1 : (p + 1) + (q + 1) < 2 * (m + (n + 1)) ↔ p + q < 2 * (m + n) := by omega
  have h2 : ((m : ℝ) + ((n + 1 : ℕ) : ℝ) - (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ)) / 2) *
      Real.pi = ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi := by
    push_cast; ring
  have h3 : 2 * (m + (n + 1)) ≤ (p + 1) + (q + 1) ↔ 2 * (m + n) ≤ p + q := by omega
  simp only [IsMeijerGDomain, h1, h2, h3, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- Shifting $(m, p, q) \mapsto (m + 1, p + 1, q + 1)$ preserves `IsMeijerGDomain`. -/
theorem isMeijerGDomain_succ_right_iff {m n p q : ℕ} {z : ℂ} :
    IsMeijerGDomain (m + 1) n (p + 1) (q + 1) z ↔ IsMeijerGDomain m n p q z := by
  have h1 : (p + 1) + (q + 1) < 2 * ((m + 1) + n) ↔ p + q < 2 * (m + n) := by omega
  have h2 : (((m + 1 : ℕ) : ℝ) + (n : ℝ) - (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ)) / 2) *
      Real.pi = ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi := by
    push_cast; ring
  have h3 : 2 * ((m + 1) + n) ≤ (p + 1) + (q + 1) ↔ 2 * (m + n) ≤ p + q := by omega
  simp only [IsMeijerGDomain, h1, h2, h3, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- Symmetry of `IsMeijerGDomain` between $G^{m, n+1}_{p+1, q+1}$ and $G^{m+1, n}_{p+1, q+1}$. -/
theorem isMeijerGDomain_swap_iff {m n p q : ℕ} {z : ℂ} :
    IsMeijerGDomain m (n + 1) (p + 1) (q + 1) z ↔
      IsMeijerGDomain (m + 1) n (p + 1) (q + 1) z :=
  isMeijerGDomain_succ_left_iff.trans isMeijerGDomain_succ_right_iff.symm

/-- Membership characterization for `meijerGRightPoleSet` when $m \le q$. -/
theorem mem_meijerGRightPoleSet_iff {m q : ℕ} (hmq : m ≤ q) (b : Fin q → ℂ) (w : ℂ) :
    w ∈ meijerGRightPoleSet m q b ↔
      ∃ (j : Fin m) (r : ℕ), w = b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ) := by
  have h : meijerGRightPoleSet m q b =
      {w : ℂ | ∃ (j : Fin m) (r : ℕ), w = b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)} :=
    dite_eq_left hmq
  rw [h]; rfl

/-- Membership characterization for `meijerGLeftPoleSet` when $n \le p$. -/
theorem mem_meijerGLeftPoleSet_iff {n p : ℕ} (hnp : n ≤ p) (a : Fin p → ℂ) (w : ℂ) :
    w ∈ meijerGLeftPoleSet n p a ↔
      ∃ (k : Fin n) (r : ℕ), w = a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1 - (r : ℂ) := by
  have h : meijerGLeftPoleSet n p a =
      {w : ℂ | ∃ (k : Fin n) (r : ℕ), w = a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1 - (r : ℂ)} :=
    dite_eq_left hnp
  rw [h]; rfl

/-- On the loop-regime unit-circle boundary $2(m + n) \le p + q$, $p = q$, $\|z\| = 1$,
`meijerG` evaluates to $0$. -/
theorem meijerG_of_loop_boundary {m n p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ}
    (hloop : 2 * (m + n) ≤ p + q) (hpq : p = q) (hz : ‖z‖ = 1) :
    meijerG m n p q a b z = 0 := by
  by_cases hidx : n ≤ p ∧ m ≤ q
  · have hnot_sec : ¬ (p + q < 2 * (m + n)) := not_lt.mpr hloop
    have hnot_r : ¬ (p < q ∨ (p = q ∧ ‖z‖ < 1)) := by
      rintro (h | ⟨_, h⟩) <;> [omega; linarith]
    have hnot_l : ¬ (q < p ∨ (p = q ∧ 1 < ‖z‖)) := by
      rintro (h | ⟨_, h⟩) <;> [omega; linarith]
    exact (ite_eq_left hidx).trans
      ((ite_eq_right hnot_sec).trans ((ite_eq_right hnot_r).trans (ite_eq_right hnot_l)))
  · exact ite_eq_right hidx

/-! ### Uniform circle isolation, sine bounds, and Gamma ratio estimates -/

private lemma sin_add_int_mul_pi (w : ℂ) (k : ℤ) :
    Complex.sin (w + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.sin w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hadd : w + (((n : ℤ) + 1 : ℤ) : ℂ) * Real.pi =
        (w + ((n : ℤ) : ℂ) * Real.pi) + Real.pi := by
      push_cast; ring
    have hpow : (-1 : ℂ) ^ ((n : ℤ) + 1) = (-1 : ℂ) ^ (n : ℤ) * (-1 : ℂ) := by
      rw [zpow_add₀ (by norm_num), zpow_one]
    rw [hadd, Complex.sin_add_pi, ih, hpow]
    ring
  | pred n ih =>
    have hsub : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Real.pi =
        (w + ((-(n : ℤ) : ℤ) : ℂ) * Real.pi) - Real.pi := by
      push_cast; ring
    have hpow : (-1 : ℂ) ^ (-(n : ℤ) - 1) = (-1 : ℂ) ^ (-(n : ℤ)) * (-1 : ℂ) := by
      rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1 : ℤ) by ring, zpow_add₀ (by norm_num)]
      norm_num
    rw [hsub, Complex.sin_sub_pi, ih, hpow]
    ring

private lemma norm_sin_add_int_mul_pi (w : ℂ) (k : ℤ) :
    ‖Complex.sin (w + (k : ℂ) * Real.pi)‖ = ‖Complex.sin w‖ := by
  rw [sin_add_int_mul_pi, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private lemma exists_pole_circle_radius {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 4),
      ∀ u ∈ (Finset.univ.image a ∪ Finset.univ.image b), ∀ (n₀ : ℤ),
        let w : ℂ := u + (n₀ : ℂ)
        (∀ s ∈ Metric.closedBall w δ, s ≠ w →
          ∀ v ∈ (Finset.univ.image a ∪ Finset.univ.image b), ∀ (m' : ℤ), s ≠ v + (m' : ℂ)) ∧
        (∀ s ∈ Metric.sphere w δ,
          ∀ v ∈ (Finset.univ.image a ∪ Finset.univ.image b), ∀ (m' : ℤ),
            δ ≤ ‖s - (v + (m' : ℂ))‖) := by
  classical
  let P : Finset ℂ := Finset.univ.image a ∪ Finset.univ.image b
  let M : ℤ := (Nat.ceil (2 * ∑ x ∈ P, ‖x‖) + 2 : ℕ)
  let triples := (P ×ˢ P) ×ˢ Finset.Icc (-M) M
  let D : Finset ℝ :=
    (triples.filter fun t ↦ t.1.1 - t.1.2 - (t.2 : ℂ) ≠ 0).image
      fun t ↦ ‖t.1.1 - t.1.2 - (t.2 : ℂ)‖
  let d₀ : ℝ := if hD : D.Nonempty then D.min' hD else 1
  have hd₀_pos : 0 < d₀ := by
    dsimp [d₀]
    split_ifs with hD
    · obtain ⟨t, ht, hnorm⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
      rw [Finset.mem_filter] at ht
      rw [← hnorm]
      exact norm_pos_iff.mpr ht.2
    · exact zero_lt_one
  let δ : ℝ := min (1 / 8) (d₀ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hdiff_ge : ∀ u ∈ P, ∀ v ∈ P, ∀ (k : ℤ),
      u - v - (k : ℂ) ≠ 0 → 4 * δ ≤ ‖u - v - (k : ℂ)‖ := by
    intro u hu v hv k hne
    by_cases hk : |k| ≤ M
    · have hmem_tri : ((u, v), k) ∈ triples := by
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
        rw [Finset.mem_Icc]
        exact abs_le.mp hk
      have hmem_D : ‖u - v - (k : ℂ)‖ ∈ D :=
        Finset.mem_image.mpr ⟨((u, v), k), Finset.mem_filter.mpr ⟨hmem_tri, hne⟩, rfl⟩
      have hd₀_le : d₀ ≤ ‖u - v - (k : ℂ)‖ := by
        dsimp [d₀]
        rw [dite_eq_left ⟨‖u - v - (k : ℂ)‖, hmem_D⟩]
        exact Finset.min'_le D _ hmem_D
      have h4δ : 4 * δ ≤ d₀ := by
        have := min_le_right (1 / 8 : ℝ) (d₀ / 4)
        linarith
      exact h4δ.trans hd₀_le
    · have hk_gt : M + 1 ≤ |k| := by omega
      have hu_le : ‖u‖ ≤ ∑ x ∈ P, ‖x‖ :=
        Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hu
      have hv_le : ‖v‖ ≤ ∑ x ∈ P, ‖x‖ :=
        Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hv
      have huv_le : ‖u - v‖ ≤ (M : ℝ) - 2 := by
        have hceil := Nat.le_ceil (2 * ∑ x ∈ P, ‖x‖)
        have hM : (M : ℝ) = (Nat.ceil (2 * ∑ x ∈ P, ‖x‖) : ℝ) + 2 := by
          dsimp [M]; push_cast; ring
        have htri := norm_sub_le u v
        linarith
      have htri : |(k : ℝ)| - ‖u - v‖ ≤ ‖u - v - (k : ℂ)‖ := by
        have h1 := norm_sub_norm_le (k : ℂ) (u - v)
        rw [Complex.norm_intCast, norm_sub_rev (k : ℂ)] at h1
        exact h1
      have h3 : (3 : ℝ) ≤ ‖u - v - (k : ℂ)‖ := by
        have hk_real : (M : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast hk_gt
        linarith
      have h4δ : 4 * δ ≤ 3 := by
        have := min_le_left (1 / 8 : ℝ) (d₀ / 4)
        linarith
      exact h4δ.trans h3
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun u hu n₀ ↦ ?_⟩
  dsimp only
  set w : ℂ := u + (n₀ : ℂ)
  have hge_sphere : ∀ s ∈ Metric.closedBall w δ, ∀ (_ : s ∈ Metric.sphere w δ ∨ s ≠ w),
      ∀ v ∈ P, ∀ (m' : ℤ),
        (s ∈ Metric.sphere w δ → δ ≤ ‖s - (v + (m' : ℂ))‖) ∧
        (s ≠ w → s ≠ v + (m' : ℂ)) := by
    intro s hs _ v hv m'
    let k : ℤ := m' - n₀
    have hwk : w - (v + (m' : ℂ)) = u - v - (k : ℂ) := by
      dsimp [w, k]; push_cast; ring
    by_cases hzero : u - v - (k : ℂ) = 0
    · have hweq : w = v + (m' : ℂ) := by linear_combination hwk + hzero
      have hsdiff : s - (v + (m' : ℂ)) = s - w := by rw [← hweq]
      refine ⟨fun hsph ↦ ?_, fun hne heq ↦ hne (heq.trans hweq.symm)⟩
      have hnorm : ‖s - w‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using hsph
      rw [hsdiff, hnorm]
    · have h4 : 4 * δ ≤ ‖w - (v + (m' : ℂ))‖ := by rw [hwk]; exact hdiff_ge u hu v hv k hzero
      have hball : ‖s - w‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
      have h3 : 3 * δ ≤ ‖s - (v + (m' : ℂ))‖ := by
        have htri := norm_sub_norm_le (w - (v + (m' : ℂ))) (w - s)
        have heq1 : (w - (v + (m' : ℂ))) - (w - s) = s - (v + (m' : ℂ)) := by ring
        rw [heq1, norm_sub_rev w s] at htri
        linarith
      have hpos : 0 < ‖s - (v + (m' : ℂ))‖ := by linarith
      exact ⟨fun _ ↦ by linarith, fun _ heq ↦ by
        rw [heq, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos⟩
  refine ⟨fun s hs hne v hv m' ↦ (hge_sphere s hs (Or.inr hne) v hv m').2 hne,
    fun s hsph v hv m' ↦ (hge_sphere s (Metric.sphere_subset_closedBall hsph)
      (Or.inl hsph) v hv m').1 hsph⟩

private lemma sin_pi_sub_uniform_bounds {u₀ v : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (havoid : ∀ s' ∈ Metric.sphere u₀ δ, ∀ m' : ℤ, s' ≠ v + (m' : ℂ)) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ (n₀ : ℤ) (s : ℂ), s ∈ Metric.sphere (u₀ + (n₀ : ℂ)) δ →
      c_lo ≤ ‖Complex.sin ((Real.pi : ℂ) * (v - s))‖ ∧
        ‖Complex.sin ((Real.pi : ℂ) * (v - s))‖ ≤ c_hi := by
  let f : ℂ → ℝ := fun s' ↦ ‖Complex.sin ((Real.pi : ℂ) * (v - s'))‖
  have hf_cont : Continuous f := by fun_prop
  have hcomp : IsCompact (Metric.sphere u₀ δ) := isCompact_sphere u₀ δ
  have hne : (Metric.sphere u₀ δ).Nonempty := by
    refine ⟨u₀ + (δ : ℂ), ?_⟩
    simp [abs_of_pos hδ]
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
  obtain ⟨s_max, _, hs_max⟩ := hcomp.exists_isMaxOn hne hf_cont.continuousOn
  have hlo_pos : 0 < f s_min := by
    refine norm_pos_iff.mpr fun hzero ↦ ?_
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hzero
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq : s_min = v + ((-k : ℤ) : ℂ) := by
      apply mul_left_cancel₀ hpi
      push_cast
      linear_combination -hk
    exact havoid s_min hs_min_mem (-k) heq
  have hhi_pos : 0 < f s_max := lt_of_lt_of_le hlo_pos (hs_max hs_min_mem)
  refine ⟨f s_min, hlo_pos, f s_max, hhi_pos, fun n₀ s hs ↦ ?_⟩
  let s' : ℂ := s - (n₀ : ℂ)
  have hs'_mem : s' ∈ Metric.sphere u₀ δ := by
    rw [Metric.mem_sphere, dist_eq_norm] at hs ⊢
    convert hs using 2
    dsimp [s']; ring
  have harg : (Real.pi : ℂ) * (v - s) = (Real.pi : ℂ) * (v - s') + ((-n₀ : ℤ) : ℂ) * Real.pi := by
    dsimp [s']; push_cast; ring
  have hnorm_eq : ‖Complex.sin ((Real.pi : ℂ) * (v - s))‖ = f s' := by
    rw [harg, norm_sin_add_int_mul_pi]
  rw [hnorm_eq]
  exact ⟨hs_min hs'_mem, hs_max hs'_mem⟩

private lemma prod_add_nat_id (M k : ℕ) :
    (∏ t ∈ Finset.range k, (t + 1 + M)) * (∏ t ∈ Finset.range M, (t + 1)) =
      (∏ t ∈ Finset.range k, (t + 1)) * (∏ t ∈ Finset.range M, (k + 1 + t)) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, zero_add]
    exact Finset.prod_congr rfl fun t _ ↦ Nat.add_comm t 1
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih]
    have hshift : (∏ t ∈ Finset.range M, (k + 1 + t)) * (k + 1 + M) =
        (k + 1) * (∏ t ∈ Finset.range M, (k + 1 + 1 + t)) := by
      have h1 : (∏ t ∈ Finset.range (M + 1), (k + 1 + t)) =
          (∏ t ∈ Finset.range M, (k + 1 + t)) * (k + 1 + M) := by
        rw [Finset.prod_range_succ]
      have h2 : (∏ t ∈ Finset.range (M + 1), (k + 1 + t)) =
          (k + 1) * (∏ t ∈ Finset.range M, (k + 1 + 1 + t)) := by
        rw [Finset.prod_range_succ', add_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ ↦ by ring
      linarith
    rw [Finset.prod_range_succ (fun t ↦ t + 1) k]
    calc ((∏ t ∈ Finset.range k, (t + 1)) * ∏ t ∈ Finset.range M, (k + 1 + t)) * (k + 1 + M)
        = (∏ t ∈ Finset.range k, (t + 1)) *
            ((∏ t ∈ Finset.range M, (k + 1 + t)) * (k + 1 + M)) := by ring
      _ = (∏ t ∈ Finset.range k, (t + 1)) *
            ((k + 1) * ∏ t ∈ Finset.range M, (k + 1 + 1 + t)) := by rw [hshift]
      _ = (∏ t ∈ Finset.range k, (t + 1)) * (k + 1) *
            ∏ t ∈ Finset.range M, (k + 1 + 1 + t) := by ring

private lemma prod_add_nat_div_le (M k : ℕ) :
    (∏ t ∈ Finset.range k, (((t : ℝ) + 1 + (M : ℝ)) / ((t : ℝ) + 1))) ≤ ((k + 1 : ℝ) ^ M) := by
  have hden_pos : 0 < ∏ t ∈ Finset.range k, ((t : ℝ) + 1) :=
    Finset.prod_pos fun t _ ↦ by positivity
  have hdenM_pos : 0 < ∏ t ∈ Finset.range M, ((t : ℝ) + 1) :=
    Finset.prod_pos fun t _ ↦ by positivity
  have hid : (∏ t ∈ Finset.range k, ((t : ℝ) + 1 + (M : ℝ))) *
        (∏ t ∈ Finset.range M, ((t : ℝ) + 1)) =
      (∏ t ∈ Finset.range M, ((k : ℝ) + 1 + (t : ℝ))) *
        (∏ t ∈ Finset.range k, ((t : ℝ) + 1)) := by
    have hnat : (∏ t ∈ Finset.range k, ((t : ℝ) + 1 + (M : ℝ))) *
          (∏ t ∈ Finset.range M, ((t : ℝ) + 1)) =
        (∏ t ∈ Finset.range k, ((t : ℝ) + 1)) *
          (∏ t ∈ Finset.range M, ((k : ℝ) + 1 + (t : ℝ))) := by
      exact_mod_cast prod_add_nat_id M k
    exact hnat.trans (mul_comm _ _)
  rw [Finset.prod_div_distrib]
  have hfrac : (∏ t ∈ Finset.range k, ((t : ℝ) + 1 + (M : ℝ))) /
        (∏ t ∈ Finset.range k, ((t : ℝ) + 1)) =
      (∏ t ∈ Finset.range M, ((k : ℝ) + 1 + (t : ℝ))) /
        (∏ t ∈ Finset.range M, ((t : ℝ) + 1)) := by
    rw [div_eq_div_iff hden_pos.ne' hdenM_pos.ne']
    exact hid
  rw [hfrac, ← Finset.prod_div_distrib]
  calc (∏ t ∈ Finset.range M, (((k : ℝ) + 1 + (t : ℝ)) / ((t : ℝ) + 1)))
      ≤ ∏ _ ∈ Finset.range M, ((k : ℝ) + 1) := by
        gcongr with t
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) t]
    _ = ((k + 1 : ℝ) ^ M) := by rw [Finset.prod_const, Finset.card_range]

private lemma norm_Gamma_add_nat_eq {w : ℂ} (hw : 1 ≤ w.re) (k : ℕ) :
    ‖Complex.Gamma (w + (k : ℂ))‖ =
      (∏ t ∈ Finset.range k, ‖w + (t : ℂ)‖) * ‖Complex.Gamma w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk_ne : w + (k : ℂ) ≠ 0 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hadd : w + ((k + 1 : ℕ) : ℂ) = (w + (k : ℂ)) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one _ hwk_ne, norm_mul, ih, Finset.prod_range_succ]
    ring

private lemma continuousOn_Gamma_of_one_le_re {K : Set ℂ} (hre : ∀ w ∈ K, 1 ≤ w.re) :
    ContinuousOn Complex.Gamma K := fun w hw ↦ by
  refine (analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ ?_).continuousAt.continuousWithinAt
  have h := congrArg Complex.re hr
  simp only [Complex.neg_re, Complex.natCast_re] at h
  linarith [hre w hw, Nat.cast_nonneg (α := ℝ) r]

private lemma gamma_ratio_add_nat_le {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty) (hre₁ : ∀ α ∈ K₁, 1 ≤ α.re)
    (hre₂ : ∀ β ∈ K₂, 1 ≤ β.re) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ α ∈ K₁, ∀ β ∈ K₂, ∀ k : ℕ,
      ‖Complex.Gamma (α + (k : ℂ))‖ * ‖Complex.Gamma (β + (k : ℂ))‖⁻¹ ≤ C * (k + 1 : ℝ) ^ M := by
  obtain ⟨p_max, _, hp_max⟩ := (hK₁.prod hK₂).exists_isMaxOn (hne₁.prod hne₂)
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖).continuousOn
  let M : ℕ := Nat.ceil ‖p_max.1 - p_max.2‖
  have hdiff_le : ∀ α ∈ K₁, ∀ β ∈ K₂, ‖α - β‖ ≤ (M : ℝ) := fun α hα β hβ ↦
    (hp_max (Set.mk_mem_prod hα hβ)).trans (Nat.le_ceil _)
  obtain ⟨α_max, _, hα_max⟩ := hK₁.exists_isMaxOn hne₁
    ((continuousOn_Gamma_of_one_le_re hre₁).norm)
  obtain ⟨β_min, hβ_min_mem, hβ_min⟩ := hK₂.exists_isMinOn hne₂
    ((continuousOn_Gamma_of_one_le_re hre₂).norm)
  have hc₂_pos : 0 < ‖Complex.Gamma β_min‖ := by
    refine norm_pos_iff.mpr (Complex.Gamma_ne_zero fun r hr ↦ ?_)
    have h := congrArg Complex.re hr
    simp only [Complex.neg_re, Complex.natCast_re] at h
    linarith [hre₂ β_min hβ_min_mem, Nat.cast_nonneg (α := ℝ) r]
  refine ⟨‖Complex.Gamma α_max‖ * ‖Complex.Gamma β_min‖⁻¹, by positivity, M,
    fun α hα β hβ k ↦ ?_⟩
  rw [norm_Gamma_add_nat_eq (hre₁ α hα) k, norm_Gamma_add_nat_eq (hre₂ β hβ) k,
    mul_inv, ← mul_assoc, mul_right_comm _ ‖Complex.Gamma α‖, mul_assoc]
  have hbase : ‖Complex.Gamma α‖ * ‖Complex.Gamma β‖⁻¹ ≤
      ‖Complex.Gamma α_max‖ * ‖Complex.Gamma β_min‖⁻¹ :=
    mul_le_mul (hα_max hα) (inv_anti₀ hc₂_pos (hβ_min hβ)) (by positivity) (norm_nonneg _)
  have hprod_le : (∏ t ∈ Finset.range k, ‖α + (t : ℂ)‖) *
        (∏ t ∈ Finset.range k, ‖β + (t : ℂ)‖)⁻¹ ≤ ((k + 1 : ℝ) ^ M) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    calc ∏ t ∈ Finset.range k, (‖α + (t : ℂ)‖ * ‖β + (t : ℂ)‖⁻¹)
        ≤ ∏ t ∈ Finset.range k, (((t : ℝ) + 1 + (M : ℝ)) / ((t : ℝ) + 1)) := by
          gcongr with t
          have hre_bt : (t : ℝ) + 1 ≤ (β + (t : ℂ)).re := by
            simp only [Complex.add_re, Complex.natCast_re]; linarith [hre₂ β hβ]
          have hnorm_bt : (t : ℝ) + 1 ≤ ‖β + (t : ℂ)‖ := hre_bt.trans (Complex.re_le_norm _)
          have hbt_pos : 0 < ‖β + (t : ℂ)‖ := by linarith [Nat.cast_nonneg (α := ℝ) t]
          have htri : ‖α + (t : ℂ)‖ ≤ ‖β + (t : ℂ)‖ + (M : ℝ) := by
            have heq : α + (t : ℂ) = (β + (t : ℂ)) + (α - β) := by ring
            rw [heq]
            exact (norm_add_le _ _).trans (add_le_add_right (hdiff_le α hα β hβ) _)
          rw [← div_eq_mul_inv, div_le_div_iff₀ hbt_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
          nlinarith [Nat.cast_nonneg (α := ℝ) M]
      _ ≤ (k + 1 : ℝ) ^ M := prod_add_nat_div_le M k
  rw [mul_comm ((∏ t ∈ Finset.range k, ‖α + (t : ℂ)‖) * _)]
  exact mul_le_mul hbase hprod_le (by positivity) (by positivity)

private lemma inv_gamma_add_nat_le {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hre : ∀ β ∈ K, 1 ≤ β.re) :
    ∃ C ≥ 0, ∀ β ∈ K, ∀ k : ℕ, ‖Complex.Gamma (β + (k : ℂ))‖⁻¹ ≤ C / (k.factorial : ℝ) := by
  obtain ⟨β_min, hβ_min_mem, hβ_min⟩ := hK.exists_isMinOn hne
    ((continuousOn_Gamma_of_one_le_re hre).norm)
  have hc_pos : 0 < ‖Complex.Gamma β_min‖ := by
    refine norm_pos_iff.mpr (Complex.Gamma_ne_zero fun r hr ↦ ?_)
    have h := congrArg Complex.re hr
    simp only [Complex.neg_re, Complex.natCast_re] at h
    linarith [hre β_min hβ_min_mem, Nat.cast_nonneg (α := ℝ) r]
  refine ⟨‖Complex.Gamma β_min‖⁻¹, by positivity, fun β hβ k ↦ ?_⟩
  rw [norm_Gamma_add_nat_eq (hre β hβ) k, mul_inv, div_eq_mul_inv, mul_comm _ ‖Complex.Gamma β‖⁻¹]
  refine mul_le_mul (inv_anti₀ hc_pos (hβ_min hβ)) ?_ (by positivity) (by positivity)
  have hfac : (k.factorial : ℝ) = ∏ t ∈ Finset.range k, ((t : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih]
      push_cast; ring
  rw [hfac]
  refine inv_anti₀ (Finset.prod_pos fun t _ ↦ by positivity) ?_
  gcongr with t
  have hre_bt : (t : ℝ) + 1 ≤ (β + (t : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [hre β hβ]
  exact hre_bt.trans (Complex.re_le_norm _)

private lemma summable_add_one_pow_mul_pow_div_factorial (M p_diff : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hcond : 1 ≤ p_diff ∨ R < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ M) * R ^ k / ((k.factorial : ℝ) ^ p_diff) := by
  by_cases hp : 1 ≤ p_diff
  · have h2pow : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := fun k ↦ by
      have hk : k + 1 ≤ 2 ^ (k + 1) := by
        induction k with
        | zero => norm_num
        | succ k ih =>
          have : k + 1 + 1 ≤ 2 * (k + 1) := by omega
          calc k + 1 + 1 ≤ 2 * (k + 1) := this
            _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1 + 1) := by rw [pow_succ', pow_succ']; ring
      exact_mod_cast hk
    have hdom : Summable fun k : ℕ ↦
        (2 : ℝ) ^ M * (((2 : ℝ) ^ M * R) ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial ((2 : ℝ) ^ M * R)).mul_left ((2 : ℝ) ^ M)
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
    have hfac_le : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ p_diff :=
      le_self_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos k)) (by omega)
    have hnum_le : ((k + 1 : ℝ) ^ M) * R ^ k ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ M * R) ^ k := by
      have h1 : (k + 1 : ℝ) ^ M ≤ ((2 : ℝ) ^ (k + 1)) ^ M :=
        pow_le_pow_left₀ (by positivity) (h2pow k) M
      have h2 : ((2 : ℝ) ^ (k + 1)) ^ M = (2 : ℝ) ^ M * ((2 : ℝ) ^ M) ^ k := by
        rw [pow_succ', mul_pow, ← pow_mul, mul_comm k M, pow_mul]
      rw [h2] at h1
      calc ((k + 1 : ℝ) ^ M) * R ^ k ≤ ((2 : ℝ) ^ M * ((2 : ℝ) ^ M) ^ k) * R ^ k :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hR k)
        _ = (2 : ℝ) ^ M * ((2 : ℝ) ^ M * R) ^ k := by rw [mul_pow]; ring
    have hdiv1 : ((k + 1 : ℝ) ^ M) * R ^ k / ((k.factorial : ℝ) ^ p_diff) ≤
        ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * R) ^ k) / ((k.factorial : ℝ) ^ p_diff) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have hdiv2 : ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * R) ^ k) / ((k.factorial : ℝ) ^ p_diff) ≤
        ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * R) ^ k) / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
    exact (hdiv1.trans hdiv2).trans_eq (by ring)
  · have hp0 : p_diff = 0 := by omega
    subst hp0
    have hR1 : R < 1 := hcond.resolve_left hp
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · have htail : Summable fun k : ℕ ↦
          (((k + 1 : ℕ) : ℝ) + 1) ^ M * (0 : ℝ) ^ (k + 1) /
            (((k + 1).factorial : ℝ) ^ 0) := by
        simp [zero_pow (Nat.succ_ne_zero _)]
      exact (summable_nat_add_iff 1).mp htail
    · have hnorm_lt : ‖R‖ < 1 := by rwa [Real.norm_of_nonneg hR]
      have hs0 : Summable fun k : ℕ ↦ (k : ℝ) ^ M * R ^ k :=
        summable_pow_mul_geometric_of_norm_lt_one M hnorm_lt
      have hs1 := ((summable_nat_add_iff 1).mpr hs0).mul_left R⁻¹
      refine hs1.congr fun k ↦ ?_
      simp only [pow_zero, div_one, Nat.cast_add, Nat.cast_one, pow_succ']
      field_simp [hR_pos.ne']

/-! ### Circle residue norm bound and reflection decompositions -/

private lemma residue_meijerGIntegrand_norm_le_circle_sup {m n p q : ℕ} (hnp : n ≤ p)
    (hmq : m ≤ q) (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0) {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) {B : ℝ}
    (havoid : ∀ s ∈ Metric.closedBall w δ, s ≠ w →
      ∀ v ∈ (Finset.univ.image a ∪ Finset.univ.image b), ∀ (m' : ℤ), s ≠ v + (m' : ℂ))
    (hsph : ∀ s ∈ Metric.sphere w δ, ‖meijerGIntegrand m n p q a b z s‖ ≤ B) :
    ‖TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w‖ ≤ δ * B := by
  let F := meijerGIntegrand m n p q a b z
  have hmero : MeromorphicOn F (Metric.closedBall w δ) := fun s _ ↦
    meromorphicAt_meijerGIntegrand hnp hmq a b hz s
  have hsupp : ∀ s ∈ Metric.closedBall w δ, meromorphicOrderAt F s < 0 → s ∈ ({w} : Finset ℂ) := by
    intro s hs hlt
    rw [Finset.mem_singleton]
    by_contra hne
    have han : AnalyticAt ℂ F s := by
      refine analyticAt_meijerGIntegrand hnp hmq a b hz ?_ ?_
      · intro j r heq
        exact havoid s hs hne (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) r heq
      · intro k r heq
        refine havoid s hs hne (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          (-1 - (r : ℤ)) ?_
        push_cast; linear_combination heq
    exact absurd hlt (not_lt.mpr han.meromorphicOrderAt_nonneg)
  have hcrt := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hδ {w} hmero (by simpa [Metric.mem_ball, dist_self] using hδ) hsupp
  rw [Finset.sum_singleton] at hcrt
  have hnorm_int := circleIntegral.norm_integral_le_of_norm_le_const hδ.le hsph
  rw [hcrt, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_int
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  nlinarith

private lemma kernel_right_reflection_eq {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {s : ℂ}
    (havoid : ∀ v ∈ (Finset.univ.image a ∪ Finset.univ.image b), ∀ (m' : ℤ), s ≠ v + (m' : ℂ)) :
    meijerGKernel m n p q a b s =
      ((∏ j : Fin m, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
            (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s))) *
          (∏ k : Fin (p - n), Complex.sin ((Real.pi : ℂ) *
            (a ⟨n + k.1, by omega⟩ - s)) / (Real.pi : ℂ))) *
        ((∏ i : Fin p, Complex.Gamma (1 - a i + s)) *
          (∏ j : Fin q, (Complex.Gamma (1 - b j + s))⁻¹)) := by
  have hrefl : ∀ u ∈ (Finset.univ.image a ∪ Finset.univ.image b),
      Complex.Gamma (u - s) * Complex.Gamma (1 - u + s) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (u - s)) ∧
      Complex.sin ((Real.pi : ℂ) * (u - s)) ≠ 0 ∧
      Complex.Gamma (u - s) ≠ 0 ∧
      Complex.Gamma (1 - u + s) ≠ 0 := by
    intro u hu
    have hmul := Complex.Gamma_mul_Gamma_one_sub (u - s)
    rw [show 1 - (u - s) = 1 - u + s by ring] at hmul
    have hsin : Complex.sin ((Real.pi : ℂ) * (u - s)) ≠ 0 := by
      intro hzero
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hzero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      apply havoid u hu (-k)
      apply mul_left_cancel₀ hpi
      push_cast; linear_combination -hk
    have hG1 : Complex.Gamma (u - s) ≠ 0 := Complex.Gamma_ne_zero fun r hr ↦
      havoid u hu (r : ℤ) (by push_cast; linear_combination -hr)
    have hG2 : Complex.Gamma (1 - u + s) ≠ 0 := Complex.Gamma_ne_zero fun r hr ↦
      havoid u hu (-1 - (r : ℤ)) (by push_cast; linear_combination hr)
    exact ⟨hmul, hsin, hG1, hG2⟩
  have h1 : (∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s)) =
      (∏ j : Fin m, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
        (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s))) *
      (∏ j : Fin m, (Complex.Gamma (1 - b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + s))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain ⟨hmul, _, _, hG2⟩ := hrefl (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [← hmul, mul_assoc, mul_inv_cancel₀ hG2, mul_one]
  have h4 : (∏ k : Fin (p - n), (Complex.Gamma (a ⟨n + k.1, by omega⟩ - s))⁻¹) =
      (∏ k : Fin (p - n), Complex.sin ((Real.pi : ℂ) *
        (a ⟨n + k.1, by omega⟩ - s)) / (Real.pi : ℂ)) *
      (∏ k : Fin (p - n), Complex.Gamma (1 - a ⟨n + k.1, by omega⟩ + s)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    obtain ⟨hmul, _, _, hG2⟩ := hrefl (a ⟨n + k.1, by omega⟩)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hinv := congrArg Inv.inv hmul
    rw [mul_inv, inv_div] at hinv
    calc (Complex.Gamma (a ⟨n + k.1, by omega⟩ - s))⁻¹
        = ((Complex.Gamma (a ⟨n + k.1, by omega⟩ - s))⁻¹ *
            (Complex.Gamma (1 - a ⟨n + k.1, by omega⟩ + s))⁻¹) *
            Complex.Gamma (1 - a ⟨n + k.1, by omega⟩ + s) := by
          rw [mul_assoc, inv_mul_cancel₀ hG2, mul_one]
      _ = (Complex.sin ((Real.pi : ℂ) * (a ⟨n + k.1, by omega⟩ - s)) / (Real.pi : ℂ)) *
            Complex.Gamma (1 - a ⟨n + k.1, by omega⟩ + s) := by rw [hinv]
  have hp_merge : (∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + s)) *
        (∏ k : Fin (p - n), Complex.Gamma (1 - a ⟨n + k.1, by omega⟩ + s)) =
      ∏ i : Fin p, Complex.Gamma (1 - a i + s) := by
    let e : Fin p ≃ Fin n ⊕ Fin (p - n) :=
      (finCongr (by omega : p = n + (p - n))).trans finSumFinEquiv.symm
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ ↦ by congr 2)
      (Finset.prod_congr rfl fun k _ ↦ by congr 2)
  have hq_merge : (∏ j : Fin m, (Complex.Gamma (1 - b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + s))⁻¹) *
        (∏ j : Fin (q - m), (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) =
      ∏ j : Fin q, (Complex.Gamma (1 - b j + s))⁻¹ := by
    let e : Fin q ≃ Fin m ⊕ Fin (q - m) :=
      (finCongr (by omega : q = m + (q - m))).trans finSumFinEquiv.symm
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ by congr 3)
      (Finset.prod_congr rfl fun j _ ↦ by congr 3)
  rw [meijerGKernel_of_le hnp hmq, h1, h4]
  calc (((∏ j : Fin m, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
          (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s))) *
          (∏ j : Fin m, (Complex.Gamma (1 - b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + s))⁻¹)) *
          (∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + s))) *
        ((∏ j : Fin (q - m), (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) *
          ((∏ k : Fin (p - n), Complex.sin ((Real.pi : ℂ) * (a ⟨n + k.1, by omega⟩ - s)) /
            (Real.pi : ℂ)) *
            (∏ k : Fin (p - n), Complex.Gamma (1 - a ⟨n + k.1, by omega⟩ + s))))
      = ((∏ j : Fin m, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
            (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s))) *
          (∏ k : Fin (p - n), Complex.sin ((Real.pi : ℂ) * (a ⟨n + k.1, by omega⟩ - s)) /
            (Real.pi : ℂ))) *
        (((∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + s)) *
            (∏ k : Fin (p - n), Complex.Gamma (1 - a ⟨n + k.1, by omega⟩ + s))) *
          ((∏ j : Fin m, (Complex.Gamma (1 - b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + s))⁻¹) *
            (∏ j : Fin (q - m), (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹))) := by ring
    _ = _ := by rw [hp_merge, hq_merge]

private lemma kernel_left_reflection_eq {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {s : ℂ}
    (havoid : ∀ v ∈ (Finset.univ.image a ∪ Finset.univ.image b), ∀ (m' : ℤ), s ≠ v + (m' : ℂ)) :
    meijerGKernel m n p q a b s =
      ((∏ k : Fin n, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
            (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))) *
          (∏ j : Fin (q - m), Complex.sin ((Real.pi : ℂ) *
            (b ⟨m + j.1, by omega⟩ - s)) / (Real.pi : ℂ))) *
        ((∏ j : Fin q, Complex.Gamma (b j - s)) *
          (∏ i : Fin p, (Complex.Gamma (a i - s))⁻¹)) := by
  have hrefl : ∀ u ∈ (Finset.univ.image a ∪ Finset.univ.image b),
      Complex.Gamma (u - s) * Complex.Gamma (1 - u + s) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (u - s)) ∧
      Complex.sin ((Real.pi : ℂ) * (u - s)) ≠ 0 ∧
      Complex.Gamma (u - s) ≠ 0 ∧
      Complex.Gamma (1 - u + s) ≠ 0 := by
    intro u hu
    have hmul := Complex.Gamma_mul_Gamma_one_sub (u - s)
    rw [show 1 - (u - s) = 1 - u + s by ring] at hmul
    have hsin : Complex.sin ((Real.pi : ℂ) * (u - s)) ≠ 0 := by
      intro hzero
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hzero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      apply havoid u hu (-k)
      apply mul_left_cancel₀ hpi
      push_cast; linear_combination -hk
    have hG1 : Complex.Gamma (u - s) ≠ 0 := Complex.Gamma_ne_zero fun r hr ↦
      havoid u hu (r : ℤ) (by push_cast; linear_combination -hr)
    have hG2 : Complex.Gamma (1 - u + s) ≠ 0 := Complex.Gamma_ne_zero fun r hr ↦
      havoid u hu (-1 - (r : ℤ)) (by push_cast; linear_combination hr)
    exact ⟨hmul, hsin, hG1, hG2⟩
  have h2 : (∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + s)) =
      (∏ k : Fin n, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
        (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))) *
      (∏ k : Fin n, (Complex.Gamma (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    obtain ⟨hmul, _, hG1, _⟩ := hrefl (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [← hmul, mul_comm (Complex.Gamma (a _ - s)), mul_assoc, mul_inv_cancel₀ hG1, mul_one]
  have h3 : (∏ j : Fin (q - m), (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) =
      (∏ j : Fin (q - m), Complex.sin ((Real.pi : ℂ) *
        (b ⟨m + j.1, by omega⟩ - s)) / (Real.pi : ℂ)) *
      (∏ j : Fin (q - m), Complex.Gamma (b ⟨m + j.1, by omega⟩ - s)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain ⟨hmul, _, hG1, _⟩ := hrefl (b ⟨m + j.1, by omega⟩)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hinv := congrArg Inv.inv hmul
    rw [mul_inv, inv_div] at hinv
    calc (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹
        = ((Complex.Gamma (b ⟨m + j.1, by omega⟩ - s))⁻¹ *
            (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) *
            Complex.Gamma (b ⟨m + j.1, by omega⟩ - s) := by
          rw [mul_comm (Complex.Gamma (b ⟨m + j.1, by omega⟩ - s))⁻¹, mul_assoc,
            inv_mul_cancel₀ hG1, mul_one]
      _ = (Complex.sin ((Real.pi : ℂ) * (b ⟨m + j.1, by omega⟩ - s)) / (Real.pi : ℂ)) *
            Complex.Gamma (b ⟨m + j.1, by omega⟩ - s) := by rw [hinv]
  have hq_merge : (∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s)) *
        (∏ j : Fin (q - m), Complex.Gamma (b ⟨m + j.1, by omega⟩ - s)) =
      ∏ j : Fin q, Complex.Gamma (b j - s) := by
    let e : Fin q ≃ Fin m ⊕ Fin (q - m) :=
      (finCongr (by omega : q = m + (q - m))).trans finSumFinEquiv.symm
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ by congr 2)
      (Finset.prod_congr rfl fun j _ ↦ by congr 2)
  have hp_merge : (∏ k : Fin n, (Complex.Gamma (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))⁻¹) *
        (∏ k : Fin (p - n), (Complex.Gamma (a ⟨n + k.1, by omega⟩ - s))⁻¹) =
      ∏ i : Fin p, (Complex.Gamma (a i - s))⁻¹ := by
    let e : Fin p ≃ Fin n ⊕ Fin (p - n) :=
      (finCongr (by omega : p = n + (p - n))).trans finSumFinEquiv.symm
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ ↦ by congr 3)
      (Finset.prod_congr rfl fun k _ ↦ by congr 3)
  rw [meijerGKernel_of_le hnp hmq, h2, h3]
  calc ((∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s)) *
          ((∏ k : Fin n, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
            (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))) *
            (∏ k : Fin n, (Complex.Gamma (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))⁻¹))) *
        (((∏ j : Fin (q - m), Complex.sin ((Real.pi : ℂ) * (b ⟨m + j.1, by omega⟩ - s)) /
            (Real.pi : ℂ)) *
            (∏ j : Fin (q - m), Complex.Gamma (b ⟨m + j.1, by omega⟩ - s))) *
          (∏ k : Fin (p - n), (Complex.Gamma (a ⟨n + k.1, by omega⟩ - s))⁻¹))
      = ((∏ k : Fin n, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
            (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))) *
          (∏ j : Fin (q - m), Complex.sin ((Real.pi : ℂ) * (b ⟨m + j.1, by omega⟩ - s)) /
            (Real.pi : ℂ))) *
        (((∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s)) *
            (∏ j : Fin (q - m), Complex.Gamma (b ⟨m + j.1, by omega⟩ - s))) *
          ((∏ k : Fin n, (Complex.Gamma (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))⁻¹) *
            (∏ k : Fin (p - n), (Complex.Gamma (a ⟨n + k.1, by omega⟩ - s))⁻¹))) := by ring
    _ = _ := by rw [hq_merge, hp_merge]

/-! ### Main summability theorems on `meijerGRightPoleSet` and `meijerGLeftPoleSet` -/

private lemma summable_fin_prod_nat {m : ℕ} {g : Fin m → ℕ → ℝ}
    (hg : ∀ j : Fin m, Summable (g j)) : Summable (fun p : Fin m × ℕ ↦ g p.1 p.2) := by
  let h : Fin m → Fin m × ℕ → ℝ := fun j p ↦ if p.1 = j then g j p.2 else 0
  have hh_sum : ∀ j : Fin m, Summable (h j) := fun j ↦ by
    have hinj : Function.Injective (fun r : ℕ ↦ (j, r)) :=
      fun _ _ heq ↦ (Prod.ext_iff.mp heq).2
    have hsupp : ∀ x ∉ Set.range (fun r : ℕ ↦ (j, r)), h j x = 0 := by
      rintro ⟨j', r⟩ hx
      by_cases heq : j' = j
      · subst heq; exact absurd ⟨r, rfl⟩ hx
      · simp [h, heq]
    refine (Function.Injective.summable_iff hinj hsupp).mp ?_
    exact (hg j).congr fun r ↦ by simp [h]
  have hsum_eq : (fun p : Fin m × ℕ ↦ g p.1 p.2) = fun p ↦ ∑ j : Fin m, h j p := by
    ext ⟨j₀, r⟩
    simp [h]
  rw [hsum_eq]
  exact summable_sum fun j _ ↦ hh_sum j

/-- Absolute residue summability over `meijerGRightPoleSet m q b` in the right-loop regime
$p < q \lor (p = q \land \|z\| < 1)$. -/
theorem summable_residue_meijerGRightPoleSet {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hloop : p < q ∨ (p = q ∧ ‖z‖ < 1)) :
    Summable fun w : meijerGRightPoleSet m q b ↦
      TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1 := by
  classical
  have hpq : p ≤ q := by rcases hloop with h | ⟨rfl, _⟩ <;> omega
  have hcond : 1 ≤ q - p ∨ ‖z‖ < 1 := by
    rcases hloop with h | ⟨rfl, hz1⟩
    · exact Or.inl (by omega)
    · exact Or.inr hz1
  let P : Finset ℂ := Finset.univ.image a ∪ Finset.univ.image b
  obtain ⟨δ, ⟨hδ_pos, _⟩, hδ_spec⟩ := exists_pole_circle_radius a b
  have hbranch : ∀ j₀ : Fin m, Summable fun r : ℕ ↦
      ‖TauCeti.Contour.residue (meijerGIntegrand m n p q a b z)
        (b ⟨j₀.1, lt_of_lt_of_le j₀.2 hmq⟩ + (r : ℂ))‖ := fun j₀ ↦ by
    set u₀ : ℂ := b ⟨j₀.1, lt_of_lt_of_le j₀.2 hmq⟩
    have hu₀ : u₀ ∈ P :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have havoid_u₀ : ∀ s' ∈ Metric.sphere u₀ δ, ∀ m' : ℤ,
        ∀ v ∈ P, s' ≠ v + (m' : ℂ) := fun s' hs' m' v hv ↦ by
      have hs'_int : s' ∈ Metric.sphere (u₀ + ((0 : ℤ) : ℂ)) δ := by simpa using hs'
      refine (hδ_spec u₀ hu₀ 0).1 s' (Metric.sphere_subset_closedBall hs'_int) ?_ v hv m'
      intro heq
      rw [Metric.mem_sphere, dist_eq_norm] at hs'
      have hsub0 : s' - u₀ = 0 := by simpa using sub_eq_zero.mpr heq
      rw [hsub0, norm_zero] at hs'
      linarith
    have hsin_b : ∀ j : Fin m, ∃ c > 0, ∀ (r : ℕ) (s : ℂ),
        s ∈ Metric.sphere (u₀ + (r : ℂ)) δ →
          ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
            (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s))‖ ≤ c := fun j ↦ by
      obtain ⟨c_lo, hc_lo, _, _, hbd⟩ := sin_pi_sub_uniform_bounds hδ_pos
        (v := b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩)
        (fun s' hs' m' ↦ havoid_u₀ s' hs' m' _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      refine ⟨Real.pi / c_lo, div_pos Real.pi_pos hc_lo, fun r s hs ↦ ?_⟩
      have hs' : s ∈ Metric.sphere (u₀ + ((r : ℤ) : ℂ)) δ := by simpa using hs
      have hlo := (hbd (r : ℤ) s hs').1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_left Real.pi_pos.le hc_lo hlo
    have hsin_a : ∀ k : Fin (p - n), ∃ c > 0, ∀ (r : ℕ) (s : ℂ),
        s ∈ Metric.sphere (u₀ + (r : ℂ)) δ →
          ‖Complex.sin ((Real.pi : ℂ) * (a ⟨n + k.1, by omega⟩ - s)) / (Real.pi : ℂ)‖ ≤ c :=
      fun k ↦ by
      obtain ⟨_, _, c_hi, hc_hi, hbd⟩ := sin_pi_sub_uniform_bounds hδ_pos
        (v := a ⟨n + k.1, by omega⟩)
        (fun s' hs' m' ↦ havoid_u₀ s' hs' m' _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      refine ⟨c_hi / Real.pi, div_pos hc_hi Real.pi_pos, fun r s hs ↦ ?_⟩
      have hs' : s ∈ Metric.sphere (u₀ + ((r : ℤ) : ℂ)) δ := by simpa using hs
      have hhi := (hbd (r : ℤ) s hs').2
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_right hhi Real.pi_pos.le
    choose c_b hc_b_pos hcb using hsin_b
    choose c_a hc_a_pos hca using hsin_a
    let C_trig : ℝ := (∏ j : Fin m, c_b j) * ∏ k : Fin (p - n), c_a k
    have hC_trig : 0 ≤ C_trig :=
      mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hc_b_pos j).le)
        (Finset.prod_nonneg fun k _ ↦ (hc_a_pos k).le)
    let r₀ : ℕ := Nat.ceil (1 + (∑ x ∈ P, ‖x‖) + ‖u₀‖ + δ) + 1
    let K : Set ℂ := ⋃ v ∈ P, (fun s' : ℂ ↦ 1 - v + s' + (r₀ : ℂ)) '' Metric.sphere u₀ δ
    have hK_ne : K.Nonempty := by
      refine ⟨1 - u₀ + (u₀ + (δ : ℂ)) + (r₀ : ℂ), ?_⟩
      rw [Set.mem_iUnion₂]
      refine ⟨u₀, hu₀, u₀ + (δ : ℂ), ?_, rfl⟩
      simp [abs_of_pos hδ_pos]
    have hK_comp : IsCompact K :=
      P.isCompact_biUnion fun v _ ↦ (isCompact_sphere u₀ δ).image (by fun_prop)
    have hK_re : ∀ w ∈ K, 1 ≤ w.re := by
      rintro w hw
      rw [Set.mem_iUnion₂] at hw
      obtain ⟨v, hv, s', hs', rfl⟩ := hw
      rw [Metric.mem_sphere, dist_eq_norm] at hs'
      have hv_le : ‖v‖ ≤ ∑ x ∈ P, ‖x‖ :=
        Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hv
      have hs'_le : ‖s'‖ ≤ ‖u₀‖ + δ := by
        have := norm_add_le (s' - u₀) u₀
        rw [sub_add_cancel, hs'] at this; linarith
      have hr₀ : 1 + (∑ x ∈ P, ‖x‖) + ‖u₀‖ + δ ≤ (r₀ : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [r₀]; push_cast; linarith)
      have hv_re' : v.re ≤ ‖v‖ := Complex.re_le_norm v
      have hs'_re : -‖s'‖ ≤ s'.re :=
        neg_le.mp ((Complex.neg_re _ ▸ Complex.re_le_norm (-s')).trans_eq (norm_neg s'))
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      linarith
    obtain ⟨C_rat, hC_rat, M_rat, hgam_rat⟩ :=
      gamma_ratio_add_nat_le hK_comp hK_comp hK_ne hK_ne hK_re hK_re
    obtain ⟨C_inv, hC_inv, hgam_inv⟩ := inv_gamma_add_nat_le hK_comp hK_ne hK_re
    have hcont_zpow : Continuous fun w : ℂ ↦ z ^ w := by
      have heq : (fun w : ℂ ↦ z ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log z * w) := by
        ext w; rw [Complex.cpow_def_of_ne_zero hz]
      rw [heq]; fun_prop
    obtain ⟨s_zmax, _, hs_zmax⟩ := (isCompact_sphere u₀ δ).exists_isMaxOn
      ⟨u₀ + (δ : ℂ), by simp [abs_of_pos hδ_pos]⟩ hcont_zpow.norm.continuousOn
    let C_z : ℝ := ‖z ^ s_zmax‖ * ‖z‖ ^ r₀
    have hC_z : 0 ≤ C_z := by positivity
    let C_all : ℝ := δ * (C_z * C_trig * (C_rat ^ p) * (C_inv ^ (q - p)))
    rw [← summable_nat_add_iff r₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_add_one_pow_mul_pow_div_factorial (p * M_rat) (q - p) (norm_nonneg z)
        hcond).mul_left C_all)
    set r : ℕ := k + r₀
    have hbound : ∀ s ∈ Metric.sphere (u₀ + (r : ℂ)) δ,
        ‖meijerGIntegrand m n p q a b z s‖ ≤
          (C_z * C_trig * (C_rat ^ p) * (C_inv ^ (q - p))) *
            (((k + 1 : ℝ) ^ (p * M_rat)) * ‖z‖ ^ k / ((k.factorial : ℝ) ^ (q - p))) := by
      intro s hs
      have hs_int : s ∈ Metric.sphere (u₀ + ((r : ℤ) : ℂ)) δ := by simpa using hs
      have havoid_s : ∀ v ∈ P, ∀ (m' : ℤ), s ≠ v + (m' : ℂ) := fun v hv m' ↦
        (hδ_spec u₀ hu₀ (r : ℤ)).1 s (Metric.sphere_subset_closedBall hs_int) (by
          intro heq
          rw [Metric.mem_sphere, dist_eq_norm, heq, sub_self, norm_zero] at hs_int
          linarith) v hv m'
      let s' : ℂ := s - (r : ℂ)
      have hs'_sph : s' ∈ Metric.sphere u₀ δ := by
        rw [Metric.mem_sphere, dist_eq_norm] at hs ⊢
        convert hs using 2; dsimp [s']; ring
      have hz_bd : ‖z ^ s‖ ≤ C_z * ‖z‖ ^ k := by
        have hs_eq : s = s' + ((r₀ + k : ℕ) : ℂ) := by dsimp [s', r]; push_cast; ring
        rw [hs_eq, Complex.cpow_add _ _ hz, Complex.cpow_natCast, norm_mul, norm_pow, pow_add,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hs_zmax hs'_sph) (by positivity)) (by positivity)
      have htrig_bd : ‖(∏ j : Fin m, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
              (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s))) *
            (∏ k' : Fin (p - n), Complex.sin ((Real.pi : ℂ) *
              (a ⟨n + k'.1, by omega⟩ - s)) / (Real.pi : ℂ))‖ ≤ C_trig := by
        rw [norm_mul, norm_prod, norm_prod]
        refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun j _ ↦ (hc_b_pos j).le)
        · gcongr with j; exact hcb j r s hs
        · gcongr with k'; exact hca k' r s hs
      let e_q : Fin q ≃ Fin p ⊕ Fin (q - p) :=
        (finCongr (by omega : q = p + (q - p))).trans finSumFinEquiv.symm
      have hsplit_q : (∏ j : Fin q, (Complex.Gamma (1 - b j + s))⁻¹) =
          (∏ i : Fin p, (Complex.Gamma (1 - b ⟨i.1, lt_of_lt_of_le i.2 hpq⟩ + s))⁻¹) *
            ∏ l : Fin (q - p), (Complex.Gamma (1 - b ⟨p + l.1, by omega⟩ + s))⁻¹ := by
        rw [← Equiv.prod_comp e_q.symm, Fintype.prod_sum_type]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
          (Finset.prod_congr rfl fun l _ ↦ ?_)
        · congr 3
        · congr 3
      have hmem_a : ∀ i : Fin p, 1 - a i + s' + (r₀ : ℂ) ∈ K := fun i ↦ by
        rw [Set.mem_iUnion₂]
        exact ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          s', hs'_sph, rfl⟩
      have hmem_b : ∀ j : Fin q, 1 - b j + s' + (r₀ : ℂ) ∈ K := fun j ↦ by
        rw [Set.mem_iUnion₂]
        exact ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
          s', hs'_sph, rfl⟩
      have harg_a : ∀ i : Fin p, 1 - a i + s = (1 - a i + s' + (r₀ : ℂ)) + (k : ℂ) := fun i ↦ by
        dsimp [s', r]; push_cast; ring
      have harg_b : ∀ j : Fin q, 1 - b j + s = (1 - b j + s' + (r₀ : ℂ)) + (k : ℂ) := fun j ↦ by
        dsimp [s', r]; push_cast; ring
      have hpair_bd : ‖(∏ i : Fin p, Complex.Gamma (1 - a i + s)) *
            ∏ i : Fin p, (Complex.Gamma (1 - b ⟨i.1, lt_of_lt_of_le i.2 hpq⟩ + s))⁻¹‖ ≤
          (C_rat * (k + 1 : ℝ) ^ M_rat) ^ p := by
        rw [← Finset.prod_mul_distrib, norm_prod]
        calc ∏ i : Fin p, ‖Complex.Gamma (1 - a i + s) *
                (Complex.Gamma (1 - b ⟨i.1, lt_of_lt_of_le i.2 hpq⟩ + s))⁻¹‖
            ≤ ∏ _ : Fin p, (C_rat * (k + 1 : ℝ) ^ M_rat) := by
              gcongr with i
              rw [norm_mul, norm_inv, harg_a i, harg_b ⟨i.1, lt_of_lt_of_le i.2 hpq⟩]
              exact hgam_rat _ (hmem_a i) _ (hmem_b ⟨i.1, lt_of_lt_of_le i.2 hpq⟩) k
          _ = (C_rat * (k + 1 : ℝ) ^ M_rat) ^ p := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have htail_bd : ‖∏ l : Fin (q - p), (Complex.Gamma (1 - b ⟨p + l.1, by omega⟩ + s))⁻¹‖ ≤
          (C_inv / (k.factorial : ℝ)) ^ (q - p) := by
        rw [norm_prod]
        calc ∏ l : Fin (q - p), ‖(Complex.Gamma (1 - b ⟨p + l.1, by omega⟩ + s))⁻¹‖
            ≤ ∏ _ : Fin (q - p), (C_inv / (k.factorial : ℝ)) := by
              gcongr with l
              rw [norm_inv, harg_b ⟨p + l.1, by omega⟩]
              exact hgam_inv _ (hmem_b ⟨p + l.1, by omega⟩) k
          _ = (C_inv / (k.factorial : ℝ)) ^ (q - p) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hker_norm : ‖meijerGKernel m n p q a b s‖ =
          ‖(∏ j : Fin m, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
              (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s))) *
            (∏ k' : Fin (p - n), Complex.sin ((Real.pi : ℂ) *
              (a ⟨n + k'.1, by omega⟩ - s)) / (Real.pi : ℂ))‖ *
          (‖(∏ i : Fin p, Complex.Gamma (1 - a i + s)) *
              ∏ i : Fin p, (Complex.Gamma (1 - b ⟨i.1, lt_of_lt_of_le i.2 hpq⟩ + s))⁻¹‖ *
            ‖∏ l : Fin (q - p), (Complex.Gamma (1 - b ⟨p + l.1, by omega⟩ + s))⁻¹‖) := by
        rw [kernel_right_reflection_eq hnp hmq a b havoid_s, hsplit_q, norm_mul, norm_mul,
          ← mul_assoc (∏ i : Fin p, Complex.Gamma (1 - a i + s)), norm_mul]
      rw [meijerGIntegrand_apply, norm_mul, hker_norm]
      calc ‖z ^ s‖ * (‖_‖ * (‖(∏ i : Fin p, Complex.Gamma (1 - a i + s)) *
              ∏ i : Fin p, (Complex.Gamma (1 - b ⟨i.1, lt_of_lt_of_le i.2 hpq⟩ + s))⁻¹‖ *
              ‖∏ l : Fin (q - p), (Complex.Gamma (1 - b ⟨p + l.1, by omega⟩ + s))⁻¹‖))
          ≤ (C_z * ‖z‖ ^ k) * (C_trig * (((C_rat * (k + 1 : ℝ) ^ M_rat) ^ p) *
              ((C_inv / (k.factorial : ℝ)) ^ (q - p)))) := by
            gcongr
        _ = (C_z * C_trig * (C_rat ^ p) * (C_inv ^ (q - p))) *
              (((k + 1 : ℝ) ^ (p * M_rat)) * ‖z‖ ^ k / ((k.factorial : ℝ) ^ (q - p))) := by
            rw [mul_pow, div_pow, ← pow_mul, mul_comm M_rat p]
            ring
    have hnorm_res := residue_meijerGIntegrand_norm_le_circle_sup hnp hmq a b hz hδ_pos
      (fun s hs hne v hv m' ↦ (hδ_spec u₀ hu₀ (r : ℤ)).1 s hs hne v hv m') hbound
    exact hnorm_res.trans_eq (by dsimp [C_all]; ring)
  have hprod_sum : Summable fun pr : Fin m × ℕ ↦
      ‖TauCeti.Contour.residue (meijerGIntegrand m n p q a b z)
        (b ⟨pr.1.1, lt_of_lt_of_le pr.1.2 hmq⟩ + (pr.2 : ℂ))‖ :=
    summable_fin_prod_nat hbranch
  have hnorm_sub : Summable fun w : meijerGRightPoleSet m q b ↦
      ‖TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1‖ := by
    let pick : meijerGRightPoleSet m q b → Fin m × ℕ := fun w ↦ by
      have hw : ∃ (j : Fin m) (r : ℕ), w.1 = b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ) :=
        (mem_meijerGRightPoleSet_iff hmq b w.1).mp w.2
      exact (hw.choose, hw.choose_spec.choose)
    have hpick_eq : ∀ w : meijerGRightPoleSet m q b,
        b ⟨(pick w).1.1, lt_of_lt_of_le (pick w).1.2 hmq⟩ + ((pick w).2 : ℂ) = w.1 := fun w ↦ by
      have hw : ∃ (j : Fin m) (r : ℕ), w.1 = b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ) :=
        (mem_meijerGRightPoleSet_iff hmq b w.1).mp w.2
      exact hw.choose_spec.choose_spec.symm
    have hinj : Function.Injective pick := fun w₁ w₂ heq ↦ by
      apply Subtype.ext
      rw [← hpick_eq w₁, ← hpick_eq w₂, heq]
    exact (hprod_sum.comp_injective hinj).congr fun w ↦ by simp [hpick_eq w]
  exact hnorm_sub.of_norm

/-- Absolute residue summability over `meijerGLeftPoleSet n p a` in the left-loop regime
$q < p \lor (p = q \land 1 < \|z\|)$. -/
theorem summable_residue_meijerGLeftPoleSet {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hloop : q < p ∨ (p = q ∧ 1 < ‖z‖)) :
    Summable fun w : meijerGLeftPoleSet n p a ↦
      TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1 := by
  classical
  have hqp : q ≤ p := by rcases hloop with h | ⟨rfl, _⟩ <;> omega
  have hcond : 1 ≤ p - q ∨ ‖z‖⁻¹ < 1 := by
    rcases hloop with h | ⟨rfl, hz1⟩
    · exact Or.inl (by omega)
    · exact Or.inr (inv_lt_one_of_one_lt₀ hz1)
  let P : Finset ℂ := Finset.univ.image a ∪ Finset.univ.image b
  obtain ⟨δ, ⟨hδ_pos, _⟩, hδ_spec⟩ := exists_pole_circle_radius a b
  have hbranch : ∀ k₀ : Fin n, Summable fun r : ℕ ↦
      ‖TauCeti.Contour.residue (meijerGIntegrand m n p q a b z)
        (a ⟨k₀.1, lt_of_lt_of_le k₀.2 hnp⟩ - 1 - (r : ℂ))‖ := fun k₀ ↦ by
    set u₀ : ℂ := a ⟨k₀.1, lt_of_lt_of_le k₀.2 hnp⟩
    have hu₀ : u₀ ∈ P :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have havoid_u₀ : ∀ s' ∈ Metric.sphere u₀ δ, ∀ m' : ℤ,
        ∀ v ∈ P, s' ≠ v + (m' : ℂ) := fun s' hs' m' v hv ↦ by
      have hs'_int : s' ∈ Metric.sphere (u₀ + ((0 : ℤ) : ℂ)) δ := by simpa using hs'
      refine (hδ_spec u₀ hu₀ 0).1 s' (Metric.sphere_subset_closedBall hs'_int) ?_ v hv m'
      intro heq
      rw [Metric.mem_sphere, dist_eq_norm] at hs'
      have hsub0 : s' - u₀ = 0 := by simpa using sub_eq_zero.mpr heq
      rw [hsub0, norm_zero] at hs'
      linarith
    have hsin_a : ∀ k : Fin n, ∃ c > 0, ∀ (r : ℕ) (s : ℂ),
        s ∈ Metric.sphere (u₀ - 1 - (r : ℂ)) δ →
          ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
            (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - s))‖ ≤ c := fun k ↦ by
      obtain ⟨c_lo, hc_lo, _, _, hbd⟩ := sin_pi_sub_uniform_bounds hδ_pos
        (v := a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩)
        (fun s' hs' m' ↦ havoid_u₀ s' hs' m' _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      refine ⟨Real.pi / c_lo, div_pos Real.pi_pos hc_lo, fun r s hs ↦ ?_⟩
      have hs' : s ∈ Metric.sphere (u₀ + ((-1 - (r : ℤ) : ℤ) : ℂ)) δ := by
        convert hs using 2; push_cast; ring
      have hlo := (hbd (-1 - (r : ℤ)) s hs').1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_left Real.pi_pos.le hc_lo hlo
    have hsin_b : ∀ j : Fin (q - m), ∃ c > 0, ∀ (r : ℕ) (s : ℂ),
        s ∈ Metric.sphere (u₀ - 1 - (r : ℂ)) δ →
          ‖Complex.sin ((Real.pi : ℂ) * (b ⟨m + j.1, by omega⟩ - s)) / (Real.pi : ℂ)‖ ≤ c :=
      fun j ↦ by
      obtain ⟨_, _, c_hi, hc_hi, hbd⟩ := sin_pi_sub_uniform_bounds hδ_pos
        (v := b ⟨m + j.1, by omega⟩)
        (fun s' hs' m' ↦ havoid_u₀ s' hs' m' _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      refine ⟨c_hi / Real.pi, div_pos hc_hi Real.pi_pos, fun r s hs ↦ ?_⟩
      have hs' : s ∈ Metric.sphere (u₀ + ((-1 - (r : ℤ) : ℤ) : ℂ)) δ := by
        convert hs using 2; push_cast; ring
      have hhi := (hbd (-1 - (r : ℤ)) s hs').2
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_right hhi Real.pi_pos.le
    choose c_a hc_a_pos hca using hsin_a
    choose c_b hc_b_pos hcb using hsin_b
    let C_trig : ℝ := (∏ k : Fin n, c_a k) * ∏ j : Fin (q - m), c_b j
    have hC_trig : 0 ≤ C_trig :=
      mul_nonneg (Finset.prod_nonneg fun k _ ↦ (hc_a_pos k).le)
        (Finset.prod_nonneg fun j _ ↦ (hc_b_pos j).le)
    let r₀ : ℕ := Nat.ceil (1 + (∑ x ∈ P, ‖x‖) + ‖u₀‖ + δ) + 1
    let K : Set ℂ := ⋃ v ∈ P, (fun s' : ℂ ↦ v - s' + 1 + (r₀ : ℂ)) '' Metric.sphere u₀ δ
    have hK_ne : K.Nonempty := by
      refine ⟨u₀ - (u₀ + (δ : ℂ)) + 1 + (r₀ : ℂ), ?_⟩
      rw [Set.mem_iUnion₂]
      refine ⟨u₀, hu₀, u₀ + (δ : ℂ), ?_, rfl⟩
      simp [abs_of_pos hδ_pos]
    have hK_comp : IsCompact K :=
      P.isCompact_biUnion fun v _ ↦ (isCompact_sphere u₀ δ).image (by fun_prop)
    have hK_re : ∀ w ∈ K, 1 ≤ w.re := by
      rintro w hw
      rw [Set.mem_iUnion₂] at hw
      obtain ⟨v, hv, s', hs', rfl⟩ := hw
      rw [Metric.mem_sphere, dist_eq_norm] at hs'
      have hv_le : ‖v‖ ≤ ∑ x ∈ P, ‖x‖ :=
        Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hv
      have hs'_le : ‖s'‖ ≤ ‖u₀‖ + δ := by
        have := norm_add_le (s' - u₀) u₀
        rw [sub_add_cancel, hs'] at this; linarith
      have hr₀ : 1 + (∑ x ∈ P, ‖x‖) + ‖u₀‖ + δ ≤ (r₀ : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [r₀]; push_cast; linarith)
      have hv_re : -‖v‖ ≤ v.re :=
        neg_le.mp ((Complex.neg_re _ ▸ Complex.re_le_norm (-v)).trans_eq (norm_neg v))
      have hs'_re' : s'.re ≤ ‖s'‖ := Complex.re_le_norm s'
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      linarith
    obtain ⟨C_rat, hC_rat, M_rat, hgam_rat⟩ :=
      gamma_ratio_add_nat_le hK_comp hK_comp hK_ne hK_ne hK_re hK_re
    obtain ⟨C_inv, hC_inv, hgam_inv⟩ := inv_gamma_add_nat_le hK_comp hK_ne hK_re
    have hcont_zpow : Continuous fun w : ℂ ↦ z ^ (w - 1 - (r₀ : ℂ)) := by
      have heq : (fun w : ℂ ↦ z ^ (w - 1 - (r₀ : ℂ))) =
          fun w : ℂ ↦ Complex.exp (Complex.log z * (w - 1 - (r₀ : ℂ))) := by
        ext w; rw [Complex.cpow_def_of_ne_zero hz]
      rw [heq]; fun_prop
    obtain ⟨s_zmax, _, hs_zmax⟩ := (isCompact_sphere u₀ δ).exists_isMaxOn
      ⟨u₀ + (δ : ℂ), by simp [abs_of_pos hδ_pos]⟩ hcont_zpow.norm.continuousOn
    let C_z : ℝ := ‖z ^ (s_zmax - 1 - (r₀ : ℂ))‖
    have hC_z : 0 ≤ C_z := norm_nonneg _
    let C_all : ℝ := δ * (C_z * C_trig * (C_rat ^ q) * (C_inv ^ (p - q)))
    rw [← summable_nat_add_iff r₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_add_one_pow_mul_pow_div_factorial (q * M_rat) (p - q)
        (inv_nonneg.mpr (norm_nonneg z)) hcond).mul_left C_all)
    set r : ℕ := k + r₀
    have hbound : ∀ s ∈ Metric.sphere (u₀ - 1 - (r : ℂ)) δ,
        ‖meijerGIntegrand m n p q a b z s‖ ≤
          (C_z * C_trig * (C_rat ^ q) * (C_inv ^ (p - q))) *
            (((k + 1 : ℝ) ^ (q * M_rat)) * (‖z‖⁻¹) ^ k / ((k.factorial : ℝ) ^ (p - q))) := by
      intro s hs
      have hs_int : s ∈ Metric.sphere (u₀ + ((-1 - (r : ℤ) : ℤ) : ℂ)) δ := by
        convert hs using 2; push_cast; ring
      have havoid_s : ∀ v ∈ P, ∀ (m' : ℤ), s ≠ v + (m' : ℂ) := fun v hv m' ↦
        (hδ_spec u₀ hu₀ (-1 - (r : ℤ))).1 s (Metric.sphere_subset_closedBall hs_int) (by
          intro heq
          rw [Metric.mem_sphere, dist_eq_norm, heq, sub_self, norm_zero] at hs_int
          linarith) v hv m'
      let s' : ℂ := s + 1 + (r : ℂ)
      have hs'_sph : s' ∈ Metric.sphere u₀ δ := by
        rw [Metric.mem_sphere, dist_eq_norm] at hs ⊢
        convert hs using 2; dsimp [s']; ring
      have hz_bd : ‖z ^ s‖ ≤ C_z * (‖z‖⁻¹) ^ k := by
        have hs_eq : s = (s' - 1 - (r₀ : ℂ)) + (-((k : ℕ) : ℂ)) := by
          dsimp [s', r]; push_cast; ring
        have hnegk : z ^ (-((k : ℕ) : ℂ)) = (z ^ k)⁻¹ := by
          rw [Complex.cpow_neg, Complex.cpow_natCast]
        rw [hs_eq, Complex.cpow_add _ _ hz, hnegk, norm_mul, norm_inv, norm_pow, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (hs_zmax hs'_sph) (by positivity)
      have htrig_bd : ‖(∏ k' : Fin n, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
              (a ⟨k'.1, lt_of_lt_of_le k'.2 hnp⟩ - s))) *
            (∏ j : Fin (q - m), Complex.sin ((Real.pi : ℂ) *
              (b ⟨m + j.1, by omega⟩ - s)) / (Real.pi : ℂ))‖ ≤ C_trig := by
        rw [norm_mul, norm_prod, norm_prod]
        refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun k' _ ↦ (hc_a_pos k').le)
        · gcongr with k'; exact hca k' r s hs
        · gcongr with j; exact hcb j r s hs
      let e_p : Fin p ≃ Fin q ⊕ Fin (p - q) :=
        (finCongr (by omega : p = q + (p - q))).trans finSumFinEquiv.symm
      have hsplit_p : (∏ i : Fin p, (Complex.Gamma (a i - s))⁻¹) =
          (∏ j : Fin q, (Complex.Gamma (a ⟨j.1, lt_of_lt_of_le j.2 hqp⟩ - s))⁻¹) *
            ∏ l : Fin (p - q), (Complex.Gamma (a ⟨q + l.1, by omega⟩ - s))⁻¹ := by
        rw [← Equiv.prod_comp e_p.symm, Fintype.prod_sum_type]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
          (Finset.prod_congr rfl fun l _ ↦ ?_)
        · congr 3
        · congr 3
      have hmem_a : ∀ i : Fin p, a i - s' + 1 + (r₀ : ℂ) ∈ K := fun i ↦ by
        rw [Set.mem_iUnion₂]
        exact ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          s', hs'_sph, rfl⟩
      have hmem_b : ∀ j : Fin q, b j - s' + 1 + (r₀ : ℂ) ∈ K := fun j ↦ by
        rw [Set.mem_iUnion₂]
        exact ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
          s', hs'_sph, rfl⟩
      have harg_a : ∀ i : Fin p, a i - s = (a i - s' + 1 + (r₀ : ℂ)) + (k : ℂ) := fun i ↦ by
        dsimp [s', r]; push_cast; ring
      have harg_b : ∀ j : Fin q, b j - s = (b j - s' + 1 + (r₀ : ℂ)) + (k : ℂ) := fun j ↦ by
        dsimp [s', r]; push_cast; ring
      have hpair_bd : ‖(∏ j : Fin q, Complex.Gamma (b j - s)) *
            ∏ j : Fin q, (Complex.Gamma (a ⟨j.1, lt_of_lt_of_le j.2 hqp⟩ - s))⁻¹‖ ≤
          (C_rat * (k + 1 : ℝ) ^ M_rat) ^ q := by
        rw [← Finset.prod_mul_distrib, norm_prod]
        calc ∏ j : Fin q, ‖Complex.Gamma (b j - s) *
                (Complex.Gamma (a ⟨j.1, lt_of_lt_of_le j.2 hqp⟩ - s))⁻¹‖
            ≤ ∏ _ : Fin q, (C_rat * (k + 1 : ℝ) ^ M_rat) := by
              gcongr with j
              rw [norm_mul, norm_inv, harg_b j, harg_a ⟨j.1, lt_of_lt_of_le j.2 hqp⟩]
              exact hgam_rat _ (hmem_b j) _ (hmem_a ⟨j.1, lt_of_lt_of_le j.2 hqp⟩) k
          _ = (C_rat * (k + 1 : ℝ) ^ M_rat) ^ q := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have htail_bd : ‖∏ l : Fin (p - q), (Complex.Gamma (a ⟨q + l.1, by omega⟩ - s))⁻¹‖ ≤
          (C_inv / (k.factorial : ℝ)) ^ (p - q) := by
        rw [norm_prod]
        calc ∏ l : Fin (p - q), ‖(Complex.Gamma (a ⟨q + l.1, by omega⟩ - s))⁻¹‖
            ≤ ∏ _ : Fin (p - q), (C_inv / (k.factorial : ℝ)) := by
              gcongr with l
              rw [norm_inv, harg_a ⟨q + l.1, by omega⟩]
              exact hgam_inv _ (hmem_a ⟨q + l.1, by omega⟩) k
          _ = (C_inv / (k.factorial : ℝ)) ^ (p - q) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hker_norm : ‖meijerGKernel m n p q a b s‖ =
          ‖(∏ k' : Fin n, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) *
              (a ⟨k'.1, lt_of_lt_of_le k'.2 hnp⟩ - s))) *
            (∏ j : Fin (q - m), Complex.sin ((Real.pi : ℂ) *
              (b ⟨m + j.1, by omega⟩ - s)) / (Real.pi : ℂ))‖ *
          (‖(∏ j : Fin q, Complex.Gamma (b j - s)) *
              ∏ j : Fin q, (Complex.Gamma (a ⟨j.1, lt_of_lt_of_le j.2 hqp⟩ - s))⁻¹‖ *
            ‖∏ l : Fin (p - q), (Complex.Gamma (a ⟨q + l.1, by omega⟩ - s))⁻¹‖) := by
        rw [kernel_left_reflection_eq hnp hmq a b havoid_s, hsplit_p, norm_mul, norm_mul,
          ← mul_assoc (∏ j : Fin q, Complex.Gamma (b j - s)), norm_mul]
      rw [meijerGIntegrand_apply, norm_mul, hker_norm]
      calc ‖z ^ s‖ * (‖_‖ * (‖(∏ j : Fin q, Complex.Gamma (b j - s)) *
              ∏ j : Fin q, (Complex.Gamma (a ⟨j.1, lt_of_lt_of_le j.2 hqp⟩ - s))⁻¹‖ *
              ‖∏ l : Fin (p - q), (Complex.Gamma (a ⟨q + l.1, by omega⟩ - s))⁻¹‖))
          ≤ (C_z * (‖z‖⁻¹) ^ k) * (C_trig * (((C_rat * (k + 1 : ℝ) ^ M_rat) ^ q) *
              ((C_inv / (k.factorial : ℝ)) ^ (p - q)))) := by
            gcongr
        _ = (C_z * C_trig * (C_rat ^ q) * (C_inv ^ (p - q))) *
              (((k + 1 : ℝ) ^ (q * M_rat)) * (‖z‖⁻¹) ^ k / ((k.factorial : ℝ) ^ (p - q))) := by
            rw [mul_pow, div_pow, ← pow_mul, mul_comm M_rat q]
            ring
    have hnorm_res := residue_meijerGIntegrand_norm_le_circle_sup hnp hmq a b hz hδ_pos
      (fun s hs hne v hv m' ↦
        (hδ_spec u₀ hu₀ (-1 - (r : ℤ))).1 s hs hne v hv m')
      (fun s hs ↦ hbound s (by convert hs using 2; push_cast; ring))
    have hpt_eq : u₀ + ((-1 - (r : ℤ) : ℤ) : ℂ) = u₀ - 1 - (r : ℂ) := by push_cast; ring
    rw [hpt_eq] at hnorm_res
    exact hnorm_res.trans_eq (by dsimp [C_all]; ring)
  have hprod_sum : Summable fun pr : Fin n × ℕ ↦
      ‖TauCeti.Contour.residue (meijerGIntegrand m n p q a b z)
        (a ⟨pr.1.1, lt_of_lt_of_le pr.1.2 hnp⟩ - 1 - (pr.2 : ℂ))‖ :=
    summable_fin_prod_nat hbranch
  have hnorm_sub : Summable fun w : meijerGLeftPoleSet n p a ↦
      ‖TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1‖ := by
    let pick : meijerGLeftPoleSet n p a → Fin n × ℕ := fun w ↦ by
      have hw : ∃ (k : Fin n) (r : ℕ),
          w.1 = a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1 - (r : ℂ) :=
        (mem_meijerGLeftPoleSet_iff hnp a w.1).mp w.2
      exact (hw.choose, hw.choose_spec.choose)
    have hpick_eq : ∀ w : meijerGLeftPoleSet n p a,
        a ⟨(pick w).1.1, lt_of_lt_of_le (pick w).1.2 hnp⟩ - 1 - ((pick w).2 : ℂ) = w.1 :=
      fun w ↦ by
      have hw : ∃ (k : Fin n) (r : ℕ),
          w.1 = a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1 - (r : ℂ) :=
        (mem_meijerGLeftPoleSet_iff hnp a w.1).mp w.2
      exact hw.choose_spec.choose_spec.symm
    have hinj : Function.Injective pick := fun w₁ w₂ heq ↦ by
      apply Subtype.ext
      rw [← hpick_eq w₁, ← hpick_eq w₂, heq]
    exact (hprod_sum.comp_injective hinj).congr fun w ↦ by simp [hpick_eq w]
  exact hnorm_sub.of_norm

end Papers.arxiv_2206_08815
