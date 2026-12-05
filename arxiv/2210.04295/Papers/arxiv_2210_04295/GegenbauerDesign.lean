module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.DesignCriterion

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# General Potential Minimization Theorem (Theorem 3.1, Remark 3.2)

Formalizes Borodachov Theorem 3.1 (`generalth`, `abs_min_potential_of_indexSet` and its `Finset`
form `abs_min_potential_of_indexSetFinset`), Remark 3.2 (`gegenbauerGamma_div_alpha_even` and
`antipodal_sumsq_iff`), and a joint non-vacuity witness on $S^1$.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Quadrature Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2210_04295

/-- **Theorem 3.1 (`generalth`)**: for a configuration $\omega_N \subset S^d$ with
$\{1,\dots,2m-3, 2m-1, 2m\} \subseteq \mathcal{I}_d(\omega_N)$, nodes $-1 < t_1 < \dots < t_m < 1$
satisfying `\eqref{sumsq}`, non-empty candidate set $\mathcal{D}$, and
$f : [-1, 1] \to (-\infty, \infty]$ continuous on $[-1, 1)$ with $f(1) = \lim_{t\to 1^-} f(t)$
and $f^{(2m-2)}, f^{(2m-1)}, f^{(2m)} \ge 0$ on $(-1, 1)$, the potential $p_f(\cdot, \omega_N)$
attains its absolute minimum at every $x^\ast \in \mathcal{D}$, and strictly only on $\mathcal{D}$
when $f^{(2m)} > 0$ on $(-1, 1)$. -/
theorem abs_min_potential_of_indexSet {d m N : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (ω : Fin N → UnitSphere d)
    (hidx : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * m → n ≠ 2 * m - 2 → n ∈ indexSet d ω)
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1)
    (hsum1 : (∑ i : Fin m, t i) < t ⟨m - 1, by omega⟩ / 2)
    (hsum2 : (∑ i : Fin m, t i ^ 2) - 2 * (∑ i : Fin m, t i) ^ 2 <
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3))
    (hDne : (minPotentialSet t ω).Nonempty)
    {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d2 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 2) (fun v ↦ (f v).toReal) u)
    (hf_d1 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 1) (fun v ↦ (f v).toReal) u)
    (hf_d0 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m) (fun v ↦ (f v).toReal) u) :
    (∀ xstar ∈ minPotentialSet t ω,
      (∀ x : UnitSphere d, potential f xstar ω ≤ potential f x ω) ∧
        (⨅ x : UnitSphere d, potential f x ω) = potential f xstar ω) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv (2 * m) (fun v ↦ (f v).toReal) u) →
      ∀ x : UnitSphere d,
        (∀ y : UnitSphere d, potential f x ω ≤ potential f y ω) → x ∈ minPotentialSet t ω) := by
  obtain ⟨lam, hdeg, horth, heq_node, hle, hstrict⟩ := exists_orthogonal_poly_le hd hm ht ht_mem
    hsum1 hsum2 hf_bot hf_top hf_cont hf_tend hf_diff hf_d2 hf_d1 hf_d0
  obtain ⟨β, hβ_eq⟩ := poly_eq_sum_gegenbauerPoly hd (2 * m) lam hdeg
  have hβ_orth : β (2 * m - 2) = 0 := by
    have h0 : gegenbauerInner d lam (gegenbauerPoly d (2 * m - 2)) =
        β (2 * m - 2) *
          gegenbauerInner d (gegenbauerPoly d (2 * m - 2)) (gegenbauerPoly d (2 * m - 2)) := by
      rw [hβ_eq, gegenbauerInner_sum_left hd]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 2 * m - 2 < 2 * m + 1))]
      rw [gegenbauerInner_smul_left]
      have hrest : ∑ k ∈ (range (2 * m + 1)).erase (2 * m - 2),
          gegenbauerInner d (C (β k) * gegenbauerPoly d k) (gegenbauerPoly d (2 * m - 2)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [gegenbauerInner_smul_left,
            gegenbauerInner_eq_zero_of_ne hd (Finset.ne_of_mem_erase hk), mul_zero]
      rw [hrest, add_zero]
    rw [horth] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right (gegenbauerInner_self_pos hd (2 * m - 2)).ne'
  have hlam_sum : ∀ x : UnitSphere d,
      ∑ i : Fin N, lam.eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      (N : ℝ) * β 0 := fun x ↦ by
    have hterm_eq : ∀ i : Fin N,
        lam.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ∑ n ∈ range (2 * m + 1), β n * (gegenbauerPoly d n).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
      intro i
      rw [hβ_eq, eval_finsetSum]
      refine Finset.sum_congr rfl fun n _ ↦ by simp
    simp_rw [hterm_eq]
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < 2 * m + 1))]
    have h0 : ∑ i : Fin N, β 0 * (gegenbauerPoly d 0).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        (N : ℝ) * β 0 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hrest : ∑ n ∈ (range (2 * m + 1)).erase 0, ∑ i : Fin N, β n * (gegenbauerPoly d n).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [← Finset.mul_sum]
      have hn_pos : 1 ≤ n := by have := Finset.ne_of_mem_erase hn; omega
      have hn_le : n ≤ 2 * m := by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hn); omega
      by_cases hnm : n = 2 * m - 2
      · subst hnm; rw [hβ_orth, zero_mul]
      · have hzero := (mem_indexSet_iff_forall_sum_eq_zero hd hn_pos ω).mp
          (hidx n hn_pos hn_le hnm) x
        rw [hzero, mul_zero]
    rw [h0, hrest, add_zero]
  have hinner_Icc (x y : UnitSphere d) :
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈
        Set.Icc (-1 : ℝ) 1 := by
    have habs : |⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫| ≤
        1 := by
      simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] using
        abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (d + 1)))
          (y : EuclideanSpace ℝ (Fin (d + 1)))
    exact abs_le.mp habs
  have hpot_ge (x : UnitSphere d) : (((N : ℝ) * β 0 : ℝ) : EReal) ≤ potential f x ω := by
    calc (((N : ℝ) * β 0 : ℝ) : EReal)
        = (((∑ i : Fin N, lam.eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ :
              ℝ) : ℝ) : EReal) := by rw [hlam_sum x]
      _ = ∑ i : Fin N, ((lam.eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ :
              ℝ) : EReal) := by rw [EReal.coe_finsetSum]
      _ ≤ potential f x ω := by
          rw [potential_def]
          exact Finset.sum_le_sum fun i _ ↦ hle _ (hinner_Icc x (ω i))
  have hpot_star {xstar : UnitSphere d} (hx : xstar ∈ minPotentialSet t ω) :
      potential f xstar ω = (((N : ℝ) * β 0 : ℝ) : EReal) := by
    rw [mem_minPotentialSet_iff] at hx
    have hterm : ∀ i : Fin N,
        f ⟪(xstar : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ((lam.eval
          ⟪(xstar : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ :
            ℝ) : EReal) := fun i ↦ by
      obtain ⟨j, hj⟩ := hx ((mem_dotProductSet_iff xstar ω _).mpr ⟨i, rfl⟩)
      rw [← hj, heq_node j]
    rw [potential_def]
    simp_rw [hterm]
    rw [← EReal.coe_finsetSum, hlam_sum xstar]
  refine ⟨fun xstar hx ↦ ?_, fun hf_strict x hx_min ↦ ?_⟩
  · have hmin (y : UnitSphere d) : potential f xstar ω ≤ potential f y ω := by
      rw [hpot_star hx]; exact hpot_ge y
    exact ⟨hmin, le_antisymm (iInf_le _ xstar) (le_iInf hmin)⟩
  · by_contra hx_not
    obtain ⟨xstar, hxstar⟩ := hDne
    rw [mem_minPotentialSet_iff, Set.not_subset] at hx_not
    obtain ⟨u, hu_dot, hu_not⟩ := hx_not
    obtain ⟨j, rfl⟩ := (mem_dotProductSet_iff x ω u).mp hu_dot
    have hlt_j := hstrict hf_strict _ (hinner_Icc x (ω j)) hu_not
    have hpot_lt : potential f xstar ω < potential f x ω := by
      rw [hpot_star hxstar]
      by_cases htop : ∃ k : Fin N,
          f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω k : EuclideanSpace ℝ (Fin (d + 1)))⟫ = ⊤
      · obtain ⟨k, hk⟩ := htop
        rw [potential_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hk]
        have htail_ge :
            (((∑ i ∈ Finset.univ.erase k, lam.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) : ℝ) : EReal) ≤
            ∑ i ∈ Finset.univ.erase k, f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
          rw [EReal.coe_finsetSum]
          exact Finset.sum_le_sum fun i _ ↦ hle _ (hinner_Icc x (ω i))
        have htail_ne_bot : (∑ i ∈ Finset.univ.erase k, f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) ≠ ⊥ := fun hbot ↦ by
          rw [hbot] at htail_ge
          exact absurd htail_ge (not_le_of_gt (EReal.bot_lt_coe _))
        rw [EReal.top_add_of_ne_bot htail_ne_bot]
        exact EReal.coe_lt_top _
      · push Not at htop
        have hfin : ∀ i : Fin N,
            f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
            ((f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫).toReal : EReal) := fun i ↦
          (EReal.coe_toReal (htop i) (hf_bot _ (hinner_Icc x (ω i)))).symm
        rw [← hlam_sum x, potential_def,
          show (∑ i : Fin N, f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) =
            ((∑ i : Fin N, (f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫).toReal : ℝ) : EReal) by
            rw [EReal.coe_finsetSum]
            exact Finset.sum_congr rfl fun i _ ↦ hfin i,
          EReal.coe_lt_coe_iff]
        exact Finset.sum_lt_sum (fun i _ ↦ EReal.coe_le_coe_iff.mp
          ((hle _ (hinner_Icc x (ω i))).trans_eq (hfin i))) ⟨j, Finset.mem_univ j,
            EReal.coe_lt_coe_iff.mp (hlt_j.trans_eq (hfin j))⟩
    exact absurd (hx_min xstar) (not_le_of_gt hpot_lt)

/-- `Finset`-indexed form of Theorem 3.1 (`generalth`) for explicit spherical configurations
`S : Finset (UnitSphere d)`. -/
theorem abs_min_potential_of_indexSetFinset {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (S : Finset (UnitSphere d))
    (hidx : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * m → n ≠ 2 * m - 2 → n ∈ indexSetFinset d S)
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1)
    (hsum1 : (∑ i : Fin m, t i) < t ⟨m - 1, by omega⟩ / 2)
    (hsum2 : (∑ i : Fin m, t i ^ 2) - 2 * (∑ i : Fin m, t i) ^ 2 <
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3))
    {D : Set (UnitSphere d)}
    (hD_eq : ∀ x : UnitSphere d, x ∈ D ↔ dotProductSetFinset x S ⊆ Set.range t)
    (hDne : D.Nonempty)
    {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d2 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 2) (fun v ↦ (f v).toReal) u)
    (hf_d1 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 1) (fun v ↦ (f v).toReal) u)
    (hf_d0 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m) (fun v ↦ (f v).toReal) u) :
    (∀ xstar ∈ D,
      (∀ x : UnitSphere d, potentialFinset f xstar S ≤ potentialFinset f x S) ∧
        (⨅ x : UnitSphere d, potentialFinset f x S) = potentialFinset f xstar S) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv (2 * m) (fun v ↦ (f v).toReal) u) →
      ∀ x : UnitSphere d,
        (∀ y : UnitSphere d, potentialFinset f x S ≤ potentialFinset f y S) → x ∈ D) := by
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let ω : Fin S.card → UnitSphere d := fun i ↦ (e i).1
  have hpot : ∀ x : UnitSphere d, potentialFinset f x S = potential f x ω := fun x ↦
    potentialFinset_eq_potential f x S e
  have hidx' : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * m → n ≠ 2 * m - 2 → n ∈ indexSet d ω := fun n h1 h2 h3 ↦
    (indexSetFinset_eq_indexSet S e) ▸ hidx n h1 h2 h3
  have hdot : ∀ x : UnitSphere d, dotProductSet x ω = dotProductSetFinset x S := fun x ↦ by
    ext r
    simp only [mem_dotProductSet_iff, mem_dotProductSetFinset_iff, ω]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨(e i).1, (e i).2, hi⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  have hmin_eq : minPotentialSet t ω = D := by
    ext x
    simp only [mem_minPotentialSet_iff, hdot x, hD_eq x]
  have hmain := abs_min_potential_of_indexSet hd hm ω hidx' ht ht_mem hsum1 hsum2
    (hmin_eq ▸ hDne) hf_bot hf_top hf_cont hf_tend hf_diff hf_d2 hf_d1 hf_d0
  simp_rw [hmin_eq] at hmain
  refine ⟨fun xstar hx ↦ ?_, fun hf_strict x hx_min ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hmain.1 xstar hx
    simp_rw [hpot]
    exact ⟨h1, h2⟩
  · apply hmain.2 hf_strict x
    intro y
    rw [← hpot, ← hpot]
    exact hx_min y

/-- **Remark 3.2 (ratio identification)**: $\gamma_{2m} / \alpha_{2m} = \frac{m(2m-1)}{4m+d-3}$. -/
theorem gegenbauerGamma_div_alpha_even {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    gegenbauerGamma d (2 * m) / gegenbauerAlpha d (2 * m) =
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3) := by
  have hr := (gegenbauer_coeff_pos_and_ratio hd (n := 2 * m) (by omega)).2.2
  rw [hr]
  push_cast
  have hden : 4 * (m : ℝ) + (d : ℝ) - 3 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm,
      show (1 : ℝ) ≤ d from by exact_mod_cast hd]
  field_simp [hden]
  ring

/-- **Remark 3.2 (antipodal simplification of `\eqref{sumsq}`)**: when $\omega_N$ is antipodal
and some $x^\ast$ realizes all values $\{t_1,\dots,t_m\}$ as dot products with $\omega_N$,
`\eqref{sumsq}` holds iff $\sum_{i=1}^m t_i^2 < \frac{m(2m-1)}{4m+d-3}$. -/
theorem antipodal_sumsq_iff {d m N : ℕ} (hm : 2 ≤ m) {ω : Fin N → UnitSphere d}
    (hant : IsAntipodal ω) {t : Fin m → ℝ} (ht : StrictMono t)
    (hreal : ∃ xstar : UnitSphere d, dotProductSet xstar ω = Set.range t) :
    ((∑ i : Fin m, t i) < t ⟨m - 1, by omega⟩ / 2 ∧
      (∑ i : Fin m, t i ^ 2) - 2 * (∑ i : Fin m, t i) ^ 2 <
        ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3)) ↔
    (∑ i : Fin m, t i ^ 2) <
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3) := by
  obtain ⟨xstar, hxstar⟩ := hreal
  rw [isAntipodal_iff] at hant
  have hsymm_range : ∀ i : Fin m, -t i ∈ Set.range t := fun i ↦ by
    have hmem : t i ∈ dotProductSet xstar ω := hxstar ▸ Set.mem_range_self i
    obtain ⟨k, hk⟩ := (mem_dotProductSet_iff xstar ω (t i)).mp hmem
    obtain ⟨l, hl⟩ := hant k
    rw [← hxstar]
    refine (mem_dotProductSet_iff xstar ω (-t i)).mpr ⟨l, ?_⟩
    rw [hl, inner_neg_right, hk]
  have hsum_zero : ∑ i : Fin m, t i = 0 := by
    let img : Finset ℝ := Finset.univ.image t
    have hsum_img : ∑ i : Fin m, t i = ∑ r ∈ img, r := by
      dsimp only [img]
      exact (Finset.sum_image (f := id) fun a _ b _ h ↦ ht.injective h).symm
    have hneg_bij : img.image Neg.neg = img := by
      ext r
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact hsymm_range i
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hsymm_range i
        exact ⟨t j, ⟨j, rfl⟩, by linarith⟩
    have heq : ∑ r ∈ img, r = -∑ r ∈ img, r := by
      calc ∑ r ∈ img, r = ∑ r ∈ img.image Neg.neg, r := by rw [hneg_bij]
        _ = ∑ r ∈ img, (-r) := Finset.sum_image fun a _ b _ h ↦ neg_inj.mp h
        _ = -∑ r ∈ img, r := Finset.sum_neg_distrib (f := fun r : ℝ ↦ r)
    rw [hsum_img]
    linarith
  have hmax_pos : 0 < t ⟨m - 1, by omega⟩ := by
    by_contra! hle
    have hmin_neg := hsymm_range ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := hmin_neg
    have h0_lt : t ⟨0, by omega⟩ < t ⟨m - 1, by omega⟩ :=
      ht (by simp only [Fin.lt_def]; omega)
    have hj_le : t j ≤ t ⟨m - 1, by omega⟩ := ht.monotone (by simp [Fin.le_def]; omega)
    linarith
  have hfirst' : 0 < t ⟨m - 1, by omega⟩ / 2 := by positivity
  simp only [hsum_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, hfirst', true_and]

private lemma gegenbauerPoly_one_four :
    gegenbauerPoly 1 4 = C 8 * X ^ 4 - C 8 * X ^ 2 + 1 := by
  rw [gegenbauerPoly_def, Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT]
  have h2 : Polynomial.Chebyshev.T ℝ 2 = C 2 * X ^ 2 - 1 := by
    rw [Polynomial.Chebyshev.T_two]
    simp only [map_ofNat]
  have h3 : Polynomial.Chebyshev.T ℝ 3 = C 4 * X ^ 3 - C 3 * X := by
    rw [Polynomial.Chebyshev.T_eq ℝ 3]
    norm_num
    rw [h2]
    simp only [map_ofNat]
    ring
  rw [show ((4 : ℕ) : ℤ) = 4 by rfl, Polynomial.Chebyshev.T_eq ℝ 4]
  norm_num
  rw [h3, h2]
  simp only [map_ofNat]
  ring

/-- **Joint Non-Vacuity Witness for Theorem 3.1 (`generalth`)**: on $S^1$ ($d = 1, m = 2, N = 4$),
the antipodal configuration $\{(\pm c, \pm s)\}$ with $c = \sqrt{(2 + \sqrt{2})/4}$,
$s = \sqrt{(2 - \sqrt{2})/4}$ satisfies $\{1, 3, 4\} \subseteq \mathcal{I}_1(\omega)$,
$x^\ast = (0, 1) \in \mathcal{D}$ for $t = (-s, s)$, `\eqref{sumsq}`, and all derivative hypotheses
for $f(u) = (u + 2)^4$, attaining the absolute minimum via Theorem 3.1. -/
theorem generalth_nonvacuity_witness :
    ∃ (ω : Fin 4 → UnitSphere 1) (t : Fin 2 → ℝ) (f : ℝ → EReal),
      (∀ n : ℕ, 1 ≤ n → n ≤ 4 → n ≠ 2 → n ∈ indexSet 1 ω) ∧
      StrictMono t ∧ (∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ((∑ i : Fin 2, t i) < t ⟨1, by omega⟩ / 2) ∧
      ((∑ i : Fin 2, t i ^ 2) - 2 * (∑ i : Fin 2, t i) ^ 2 < (2 * 3 : ℝ) / (4 * 2 + 1 - 3)) ∧
      (minPotentialSet t ω).Nonempty ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥) ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤) ∧
      ContinuousOn f (Set.Ico (-1 : ℝ) 1) ∧
      Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) ∧
      (∀ j < 4, DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1)) ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 2 (fun v ↦ (f v).toReal) u) ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 3 (fun v ↦ (f v).toReal) u) ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 4 (fun v ↦ (f v).toReal) u) ∧
      (∀ xstar ∈ minPotentialSet t ω,
        ∀ x : UnitSphere 1, potential f xstar ω ≤ potential f x ω) := by
  let a : ℝ := Real.sqrt ((2 + Real.sqrt 2) / 4)
  let b : ℝ := Real.sqrt ((2 - Real.sqrt 2) / 4)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ha_sq : a ^ 2 = (2 + Real.sqrt 2) / 4 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = (2 - Real.sqrt 2) / 4 := Real.sq_sqrt (by linarith)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_lt : b < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by linarith
  have hmk : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → ‖WithLp.toLp 2 ![x, y]‖ = 1 := fun x y h ↦ by
    have hnorm : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, h]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y])]
  let mkPt (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : UnitSphere 1 :=
    ⟨WithLp.toLp 2 ![x, y], mem_sphere_zero_iff_norm.mpr (hmk x y h)⟩
  let ω : Fin 4 → UnitSphere 1 :=
    ![mkPt a b hab_sq, mkPt a (-b) (by simpa using hab_sq),
      mkPt (-a) b (by simpa using hab_sq), mkPt (-a) (-b) (by simpa using hab_sq)]
  let t : Fin 2 → ℝ := ![-b, b]
  let f : ℝ → EReal := fun u ↦ (((u + 2) ^ 4 : ℝ) : EReal)
  have hω_inj : Function.Injective ω := fun i j h ↦ by
    have h0 := congrArg (fun u : UnitSphere 1 ↦ (u : EuclideanSpace ℝ (Fin 2)) 0) h
    have h1 := congrArg (fun u : UnitSphere 1 ↦ (u : EuclideanSpace ℝ (Fin 2)) 1) h
    fin_cases i <;> fin_cases j <;> simp [ω, mkPt] at h0 h1 ⊢ <;> linarith
  have hω_ant : IsAntipodal ω := by
    rw [isAntipodal_iff]
    intro i
    fin_cases i
    · refine ⟨3, ?_⟩; ext k; fin_cases k <;> simp [ω, mkPt]
    · refine ⟨2, ?_⟩; ext k; fin_cases k <;> simp [ω, mkPt]
    · refine ⟨1, ?_⟩; ext k; fin_cases k <;> simp [ω, mkPt]
    · refine ⟨0, ?_⟩; ext k; fin_cases k <;> simp [ω, mkPt]
  have hc0 : (ω 0 : EuclideanSpace ℝ (Fin 2)) 0 = a ∧
      (ω 0 : EuclideanSpace ℝ (Fin 2)) 1 = b := by simp [ω, mkPt]
  have hc1 : (ω 1 : EuclideanSpace ℝ (Fin 2)) 0 = a ∧
      (ω 1 : EuclideanSpace ℝ (Fin 2)) 1 = -b := by simp [ω, mkPt]
  have hc2 : (ω 2 : EuclideanSpace ℝ (Fin 2)) 0 = -a ∧
      (ω 2 : EuclideanSpace ℝ (Fin 2)) 1 = b := by simp [ω, mkPt]
  have hc3 : (ω 3 : EuclideanSpace ℝ (Fin 2)) 0 = -a ∧
      (ω 3 : EuclideanSpace ℝ (Fin 2)) 1 = -b := by simp [ω, mkPt]
  have hinner_val (u v : UnitSphere 1) (x₁ y₁ x₂ y₂ : ℝ)
      (hu : (u : EuclideanSpace ℝ (Fin 2)) 0 = x₁ ∧ (u : EuclideanSpace ℝ (Fin 2)) 1 = y₁)
      (hv : (v : EuclideanSpace ℝ (Fin 2)) 0 = x₂ ∧ (v : EuclideanSpace ℝ (Fin 2)) 1 = y₂) :
      ⟪(u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))⟫ = x₁ * x₂ + y₁ * y₂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hu.1, hu.2, hv.1, hv.2]
    simp [mul_comm]
  have hidx4 : 4 ∈ indexSet 1 ω := by
    rw [mem_indexSet_iff]
    refine ⟨by omega, ?_⟩
    set Q : ℝ[X] := C 8 * X ^ 4 - C 8 * X ^ 2 + 1
    set r : ℝ := a ^ 2 - b ^ 2
    have hr_sq : r ^ 2 = 1 / 2 := by
      have hr_eq : r = Real.sqrt 2 / 2 := by dsimp only [r]; linarith
      rw [hr_eq, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hQ1 : Q.eval 1 = 1 := by simp [Q]
    have hQn1 : Q.eval (-1) = 1 := by simp [Q]; norm_num
    have hQr : Q.eval r = -1 := by
      simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      have h4 : r ^ 4 = (1 / 2) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
      rw [h4, hr_sq]
      norm_num
    have hQnr : Q.eval (-r) = -1 := by
      simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      rw [show (-r) ^ 4 = (r ^ 2) ^ 2 by ring, show (-r) ^ 2 = r ^ 2 by ring, hr_sq]
      norm_num
    have h4 (u : UnitSphere 1) (x₁ y₁ : ℝ)
        (hu : (u : EuclideanSpace ℝ (Fin 2)) 0 = x₁ ∧ (u : EuclideanSpace ℝ (Fin 2)) 1 = y₁) :
        ∑ j : Fin 4, Q.eval ⟪(u : EuclideanSpace ℝ (Fin 2)), (ω j : EuclideanSpace ℝ (Fin 2))⟫ =
          Q.eval (x₁ * a + y₁ * b) + Q.eval (x₁ * a + y₁ * (-b)) +
            Q.eval (x₁ * (-a) + y₁ * b) + Q.eval (x₁ * (-a) + y₁ * (-b)) := by
      rw [Fin.sum_univ_four,
        hinner_val u (ω 0) x₁ y₁ a b hu hc0,
        hinner_val u (ω 1) x₁ y₁ a (-b) hu hc1,
        hinner_val u (ω 2) x₁ y₁ (-a) b hu hc2,
        hinner_val u (ω 3) x₁ y₁ (-a) (-b) hu hc3]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [gegenbauerPoly_one_four]
    change ∑ j : Fin 4, Q.eval
      ⟪(ω i : EuclideanSpace ℝ (Fin 2)), (ω j : EuclideanSpace ℝ (Fin 2))⟫ = 0
    fin_cases i
    · change ∑ j : Fin 4, Q.eval
        ⟪(ω 0 : EuclideanSpace ℝ (Fin 2)), (ω j : EuclideanSpace ℝ (Fin 2))⟫ = 0
      rw [h4 (ω 0) a b hc0,
        show a * a + b * b = 1 by rw [← sq, ← sq, hab_sq],
        show a * a + b * (-b) = r by dsimp only [r]; ring,
        show a * (-a) + b * b = -r by dsimp only [r]; ring,
        show a * (-a) + b * (-b) = -1 by
          rw [show a * (-a) + b * (-b) = -(a ^ 2 + b ^ 2) by ring, hab_sq],
        hQ1, hQr, hQnr, hQn1]
      norm_num
    · change ∑ j : Fin 4, Q.eval
        ⟪(ω 1 : EuclideanSpace ℝ (Fin 2)), (ω j : EuclideanSpace ℝ (Fin 2))⟫ = 0
      rw [h4 (ω 1) a (-b) hc1,
        show a * a + (-b) * b = r by dsimp only [r]; ring,
        show a * a + (-b) * (-b) = 1 by
          rw [show a * a + (-b) * (-b) = a ^ 2 + b ^ 2 by ring, hab_sq],
        show a * (-a) + (-b) * b = -1 by
          rw [show a * (-a) + (-b) * b = -(a ^ 2 + b ^ 2) by ring, hab_sq],
        show a * (-a) + (-b) * (-b) = -r by dsimp only [r]; ring,
        hQr, hQ1, hQn1, hQnr]
      norm_num
    · change ∑ j : Fin 4, Q.eval
        ⟪(ω 2 : EuclideanSpace ℝ (Fin 2)), (ω j : EuclideanSpace ℝ (Fin 2))⟫ = 0
      rw [h4 (ω 2) (-a) b hc2,
        show (-a) * a + b * b = -r by dsimp only [r]; ring,
        show (-a) * a + b * (-b) = -1 by
          rw [show (-a) * a + b * (-b) = -(a ^ 2 + b ^ 2) by ring, hab_sq],
        show (-a) * (-a) + b * b = 1 by
          rw [show (-a) * (-a) + b * b = a ^ 2 + b ^ 2 by ring, hab_sq],
        show (-a) * (-a) + b * (-b) = r by dsimp only [r]; ring,
        hQnr, hQn1, hQ1, hQr]
      norm_num
    · change ∑ j : Fin 4, Q.eval
        ⟪(ω 3 : EuclideanSpace ℝ (Fin 2)), (ω j : EuclideanSpace ℝ (Fin 2))⟫ = 0
      rw [h4 (ω 3) (-a) (-b) hc3,
        show (-a) * a + (-b) * b = -1 by
          rw [show (-a) * a + (-b) * b = -(a ^ 2 + b ^ 2) by ring, hab_sq],
        show (-a) * a + (-b) * (-b) = -r by dsimp only [r]; ring,
        show (-a) * (-a) + (-b) * b = r by dsimp only [r]; ring,
        show (-a) * (-a) + (-b) * (-b) = 1 by
          rw [show (-a) * (-a) + (-b) * (-b) = a ^ 2 + b ^ 2 by ring, hab_sq],
        hQn1, hQnr, hQr, hQ1]
      norm_num
  have hidx_all : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → n ≠ 2 → n ∈ indexSet 1 ω := fun n h1 h2 h3 ↦ by
    have hn : n = 1 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn with rfl | rfl | rfl
    · exact odd_mem_indexSet_of_isAntipodal hω_inj hω_ant (by decide)
    · exact odd_mem_indexSet_of_isAntipodal hω_inj hω_ant (by decide)
    · exact hidx4
  have ht0 : t 0 = -b := rfl
  have ht1 : t 1 = b := rfl
  have ht_mono : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    rw [show t ⟨0, by omega⟩ = -b from rfl, show t ⟨1, by omega⟩ = b from rfl]
    linarith
  have ht_mem : ∀ j : Fin 2, t j ∈ Set.Ioo (-1 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> constructor
    · rw [show t ⟨0, by omega⟩ = -b from rfl]; linarith
    · rw [show t ⟨0, by omega⟩ = -b from rfl]; linarith
    · rw [show t ⟨1, by omega⟩ = b from rfl]; linarith
    · rw [show t ⟨1, by omega⟩ = b from rfl]; linarith
  have hsum1 : (∑ i : Fin 2, t i) < t ⟨1, by omega⟩ / 2 := by
    rw [Fin.sum_univ_two, ht0, ht1, show t ⟨1, by omega⟩ = b from rfl]
    linarith
  have hsum2 : (∑ i : Fin 2, t i ^ 2) - 2 * (∑ i : Fin 2, t i) ^ 2 <
      (2 * 3 : ℝ) / (4 * 2 + 1 - 3) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, ht0, ht1]
    have hval : (-b) ^ 2 + b ^ 2 - 2 * (-b + b) ^ 2 = (2 - Real.sqrt 2) / 2 := by
      have hsq : (-b) ^ 2 = b ^ 2 := by ring
      rw [hsq, neg_add_cancel, zero_pow two_ne_zero, mul_zero, sub_zero, ← two_mul, hb_sq]
      ring
    rw [hval]
    linarith
  let xstar : UnitSphere 1 := mkPt 0 1 (by norm_num)
  have hcx : (xstar : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∧
      (xstar : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp [xstar, mkPt]
  have hxstar : xstar ∈ minPotentialSet t ω := by
    rw [mem_minPotentialSet_iff]
    intro u hu
    obtain ⟨i, rfl⟩ := (mem_dotProductSet_iff xstar ω u).mp hu
    have hx0 : ⟪(xstar : EuclideanSpace ℝ (Fin 2)), (ω 0 : EuclideanSpace ℝ (Fin 2))⟫ = b := by
      rw [hinner_val _ _ _ _ _ _ hcx hc0]; ring
    have hx1 : ⟪(xstar : EuclideanSpace ℝ (Fin 2)), (ω 1 : EuclideanSpace ℝ (Fin 2))⟫ = -b := by
      rw [hinner_val _ _ _ _ _ _ hcx hc1]; ring
    have hx2 : ⟪(xstar : EuclideanSpace ℝ (Fin 2)), (ω 2 : EuclideanSpace ℝ (Fin 2))⟫ = b := by
      rw [hinner_val _ _ _ _ _ _ hcx hc2]; ring
    have hx3 : ⟪(xstar : EuclideanSpace ℝ (Fin 2)), (ω 3 : EuclideanSpace ℝ (Fin 2))⟫ = -b := by
      rw [hinner_val _ _ _ _ _ _ hcx hc3]; ring
    fin_cases i
    · exact ⟨1, hx0.symm⟩
    · exact ⟨0, hx1.symm⟩
    · exact ⟨1, hx2.symm⟩
    · exact ⟨0, hx3.symm⟩
  have hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥ := fun _ _ ↦ EReal.coe_ne_bot _
  have hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤ := fun _ _ ↦ EReal.coe_ne_top _
  have hf_cont_all : Continuous f := EReal.continuous_coe_iff.mpr (by fun_prop)
  have hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1) := hf_cont_all.continuousOn
  have hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) :=
    hf_cont_all.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let P : ℝ[X] := (X + C 2) ^ 4
  have hfg : (fun u : ℝ ↦ (f u).toReal) = fun u ↦ P.eval u := by
    funext u; dsimp only [f, P]; rw [EReal.toReal_coe]; simp
  have hd1 : derivative P = C 4 * (X + C 2) ^ 3 := by
    simp only [P, derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one]
    push_cast; ring
  have hd2 : derivative^[2] P = C 12 * (X + C 2) ^ 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, derivative_C_mul,
      derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one]
    push_cast
    rw [← mul_assoc, ← map_mul]
    norm_num
  have hd3 : derivative^[3] P = C 24 * (X + C 2) := by
    rw [Function.iterate_succ_apply', hd2, derivative_C_mul, derivative_pow, derivative_add,
      derivative_X, derivative_C, add_zero, mul_one]
    push_cast
    rw [← mul_assoc, ← map_mul]
    norm_num
  have hd4 : derivative^[4] P = C 24 := by
    rw [Function.iterate_succ_apply', hd3, derivative_C_mul, derivative_add, derivative_X,
      derivative_C, add_zero, mul_one]
  have hf_diff : ∀ j < 4,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1) := by
    intro j _
    rw [hfg, Polynomial.iteratedDeriv]
    exact (Polynomial.differentiable _).differentiableOn
  have hf_d2 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 2 (fun v ↦ (f v).toReal) u := by
    intro u _
    rw [hfg, Polynomial.iteratedDeriv, hd2]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
    positivity
  have hf_d1 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 3 (fun v ↦ (f v).toReal) u := by
    intro u hu
    rw [hfg, Polynomial.iteratedDeriv, hd3]
    simp only [eval_mul, eval_C, eval_add, eval_X]
    linarith [hu.1]
  have hf_d0 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 4 (fun v ↦ (f v).toReal) u := by
    intro u _
    rw [hfg, Polynomial.iteratedDeriv, hd4]
    norm_num
  have hmain := abs_min_potential_of_indexSet (d := 1) (m := 2) (N := 4) le_rfl le_rfl ω hidx_all
    ht_mono ht_mem hsum1 (by norm_num at hsum2 ⊢; exact hsum2) ⟨xstar, hxstar⟩ hf_bot hf_top
    hf_cont hf_tend hf_diff hf_d2 hf_d1 (fun u hu ↦ (hf_d0 u hu).le)
  exact ⟨ω, t, f, hidx_all, ht_mono, ht_mem, hsum1, hsum2, ⟨xstar, hxstar⟩, hf_bot, hf_top,
    hf_cont, hf_tend, hf_diff, hf_d2, hf_d1, hf_d0, fun xs hxs x ↦ (hmain.1 xs hxs).1 x⟩

end Papers.arxiv_2210_04295
