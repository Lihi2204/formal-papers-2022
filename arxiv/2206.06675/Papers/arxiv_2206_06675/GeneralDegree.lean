module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.Basic
public import Papers.arxiv_2206_06675.ShiftedAdditionWord
public import Papers.arxiv_2206_06675.SalemTrace
public import Papers.arxiv_2206_06675.TorusEquidistribution
public import Papers.arxiv_2206_06675.Interlacing

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.ComputeDegree

/-!
# General-Degree Parry Density Theorem for Salem Numbers

Formalizes Section 4 (`\ref{Proof1}`) and Theorem `\ref{main}` of Akiyama and Hichri,
*Periodic expansion of one by Salem numbers* (`arXiv:2206.06675`):
1. `quartic_main_explicit`: Boyd's quartic case ($d = 4$, $n = 1$) with explicit positive lower
   natural density bound $(60000 \cdot 2^3 \pi)^{-1}$.
2. `main_explicit`: for every Salem number $\beta$ of degree $d \ge 4$, the set of $m \ge 1$ for
   which $d_{\beta^m}(1)$ is $(1, p)$-periodic for some $p \ge 1$ has lower natural density at
   least $(60000 (d/2)^3 \pi)^{-(d/2 - 1)}$.
3. `main`: Theorem `\ref{main}` — for every Salem number $\beta$, infinitely many powers $\beta^m$
   ($m \ge 1$) are Parry numbers, and the set of $m \ge 1$ with $(1, p)$-periodic $d_{\beta^m}(1)$
   has positive lower natural density bounded by a positive constant depending only on $\deg \beta$.

## Main declarations

* `Papers.«arxiv-2206.06675».quartic_main_explicit`: explicit lower density bound in degree $4$.
* `Papers.«arxiv-2206.06675».main_explicit`: explicit degree-dependent lower density bound for
  Theorem `\ref{main}`.
* `Papers.«arxiv-2206.06675».main`: Theorem `\ref{main}`.
-/

public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Real Topology

noncomputable section

section MainTheorem

private lemma coeff_sum_Icc_C_mul_X_pow (a b : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Icc a b, C (g i) * X ^ i).coeff k = if a ≤ k ∧ k ≤ b then g k else 0 := by
  classical
  induction b with
  | zero =>
    rcases a with _ | a
    · simp only [Finset.Icc_self, Finset.sum_singleton, coeff_C_mul_X_pow, zero_le, true_and]
      by_cases hk : k = 0 <;> simp [hk]
    · rw [Finset.Icc_eq_empty (by omega : ¬ a + 1 ≤ 0), Finset.sum_empty, coeff_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  | succ b ih =>
    by_cases hab : a ≤ b + 1
    · rw [Finset.sum_Icc_succ_top hab, coeff_add, ih, coeff_C_mul_X_pow]
      by_cases h1 : a ≤ k ∧ k ≤ b <;> by_cases h2 : k = b + 1
      · omega
      · have hle : a ≤ k ∧ k ≤ b + 1 := by omega
        simp [h1, h2, hle]
      · subst h2; simp [show a ≤ b + 1 ∧ b + 1 ≤ b + 1 by omega]
      · have hnot : ¬ (a ≤ k ∧ k ≤ b + 1) := by omega
        simp [h1, h2, hnot]
    · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, coeff_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ (hab (h.1.trans h.2)).elim).symm

private lemma isNonresonantShift_salem_div_two_pi {β : ℝ} (hβ : β.IsSalem) :
    IsNonresonantShift (fun i : Fin ((minpoly ℤ β).natDegree / 2 - 1) ↦
      salemTheta β i / (2 * Real.pi)) := by
  intro k hk ⟨m, hm⟩
  have hlin : ((-2 * m : ℤ) : ℚ) + ∑ i, ((k i : ℤ) : ℚ) * (salemTheta β i / Real.pi) = 0 := by
    push_cast
    have hm' : ∑ i, (k i : ℝ) * (salemTheta β i / Real.pi) = 2 * (m : ℝ) := by
      have hmul := congrArg (· * 2) hm; simp only [Finset.sum_mul] at hmul
      have hcongr : (∑ i, (k i : ℝ) * (salemTheta β i / (2 * Real.pi)) * 2) =
          ∑ i, (k i : ℝ) * (salemTheta β i / Real.pi) :=
        Finset.sum_congr rfl fun i _ ↦ by field_simp [Real.pi_ne_zero]
      rw [hcongr] at hmul; linarith
    linarith
  obtain ⟨_, hq0⟩ := salem_angles_linearIndependent_rat hβ hlin
  apply hk; ext i; have hi := congrFun hq0 i; simp only [Pi.zero_apply, Int.cast_eq_zero] at hi
  exact hi

private lemma exists_pow_gt (β B : ℝ) (hβ : 1 < β) : ∃ m₀ : ℕ, ∀ m ≥ m₀, B < β ^ m := by
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt B hβ
  exact ⟨m₀, fun m hm ↦ hm₀.trans_le (pow_le_pow_right₀ hβ.le hm)⟩

private lemma minpoly_int_salem_coeff_zero {β : ℝ} (hβ : β.IsSalem) :
    (minpoly ℤ β).coeff 0 = 1 := by
  rw [← minpoly_int_reverse_eq hβ, coeff_reverse, revAt_zero,
    (minpoly.monic hβ.isIntegral).coeff_natDegree]

private lemma unitAddCircle_mem_Icc_cos (m : ℕ) (θ a b : ℝ)
    (hm : (((m : ℝ) * (θ / (2 * Real.pi)) : ℝ) : UnitAddCircle) ∈
      (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc a b) :
    ∃ ψ : ℝ, 2 * Real.pi * a ≤ ψ ∧ ψ ≤ 2 * Real.pi * b ∧
      Real.cos ((m : ℝ) * θ) = Real.cos ψ := by
  obtain ⟨t, ht_Icc, ht_eq⟩ := hm
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at ht_eq
  obtain ⟨q, hq⟩ := ht_eq; rw [zsmul_eq_mul, mul_one] at hq
  have hmul := congrArg (· * (2 * Real.pi)) hq; field_simp [Real.pi_ne_zero] at hmul
  have hangle : (m : ℝ) * θ = 2 * Real.pi * t + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linear_combination hmul
  have hpi := Real.pi_pos
  exact ⟨2 * Real.pi * t, by nlinarith [ht_Icc.1], by nlinarith [ht_Icc.2],
    by rw [hangle, Real.cos_add_int_mul_two_pi]⟩

private lemma salemUnitRoot_eq_exp_of_rootSet {β : ℝ} (hβ : β.IsSalem)
    (r : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    ∃ j : Fin ((minpoly ℤ β).natDegree / 2 - 1),
      salemUnitRoot β r = Complex.exp ((salemTheta β j : ℂ) * Complex.I) := by
  set ζ : ℂ := salemUnitRoot β r
  have hnorm : ‖ζ‖ = 1 := norm_salemUnitRoot β r
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hmem := salemUnitRoot_mem_rootSet hβ r
  rw [hβ.isIntegral.rootSet_minpoly_rat_eq, (minpoly.monic hβ.isIntegral).mem_rootSet] at hmem
  have hev : aeval ζ ((minpoly ℤ β).map (algebraMap ℤ ℝ)) = 0 := by
    rw [aeval_map_algebraMap]; exact hmem
  simp only [salem_minpoly_factorization hβ, map_mul, map_sub, aeval_X, aeval_C,
    Complex.coe_algebraMap, map_prod, mul_eq_zero] at hev
  have hne_β : ζ - (β : ℂ) ≠ 0 := by
    intro h; have h1 := congrArg norm (sub_eq_zero.mp h)
    rw [hnorm, Complex.norm_real, Real.norm_of_nonneg hβ.pos.le] at h1; linarith [hβ.one_lt]
  have hne_βinv : ζ - ((β⁻¹ : ℝ) : ℂ) ≠ 0 := by
    intro h; have h1 := congrArg norm (sub_eq_zero.mp h)
    rw [hnorm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hβ.pos.le)] at h1
    have hinv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ.one_lt
    linarith
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp
    (hev.resolve_left (by rintro (h | h) <;> [exact hne_β h; exact hne_βinv h]))
  simp only [map_add, map_pow, map_mul, map_one, aeval_X, aeval_C, Complex.coe_algebraMap] at hj
  have hinv_eq : ζ⁻¹ = starRingEnd ℂ ζ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hquad : ζ + ζ⁻¹ = -(salemAlpha β j : ℂ) := by
    have hdiv := congrArg (· / ζ) hj
    simp only [zero_div] at hdiv
    have hcalc : (ζ ^ 2 + (salemAlpha β j : ℂ) * ζ + 1) / ζ =
        ζ + (salemAlpha β j : ℂ) + ζ⁻¹ := by
      field_simp [hζ0]
    rw [hcalc] at hdiv
    linear_combination hdiv
  have hre : ζ.re = Real.cos (salemTheta β j) := by
    have hre0 := congrArg Complex.re hquad
    rw [Complex.add_re, hinv_eq, Complex.conj_re, Complex.neg_re, Complex.ofReal_re,
      salemAlpha_eq_neg_two_mul_cos hβ j] at hre0
    linarith
  have him_sq : ζ.im ^ 2 = Real.sin (salemTheta β j) ^ 2 := by
    have hnsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have htrig := Real.sin_sq_add_cos_sq (salemTheta β j)
    rw [hre] at hnsq; linarith
  have him : ζ.im = Real.sin (salemTheta β j) := by
    have h1 := salemUnitRoot_im_pos hβ r
    have h2 := Real.sin_pos_of_mem_Ioo (salemTheta_mem_Ioo hβ j)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with hpos | hneg
    · exact hpos
    · exfalso; linarith
  refine ⟨j, ?_⟩
  rw [Complex.exp_ofReal_mul_I]
  exact Complex.ext (by simp [hre, Complex.cos_ofReal_re]) (by simp [him, Complex.sin_ofReal_re])

private lemma salemAlpha_pow_equiv {β : ℝ} (hβ : β.IsSalem) {m : ℕ} (hm : 1 ≤ m) :
    ∃ σ : Fin ((minpoly ℤ β).natDegree / 2 - 1) ≃
      Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1),
      ∀ i, salemAlpha (β ^ m) (σ i) = -2 * Real.cos ((m : ℝ) * salemTheta β i) := by
  have hβm : (β ^ m).IsSalem := isSalem_pow hβ hm; have hm0 : m ≠ 0 := by omega
  have hne0 : ∀ r, salemUnitRoot β r ≠ 0 := fun r ↦
    norm_ne_zero_iff.mp (by rw [norm_salemUnitRoot]; exact one_ne_zero)
  choose g hg using salemUnitRoot_eq_exp_of_rootSet hβ
  have hginj : Function.Injective g := by
    intro r₁ r₂ hgeq; apply salemUnitRoot_injective hβ; rw [hg r₁, hg r₂, hgeq]
  let e : Fin ((minpoly ℤ β).natDegree / 2 - 1) ≃
      Fin ((minpoly ℤ β).natDegree / 2 - 1) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
  let perm := e.symm
  have hperm : ∀ i, salemUnitRoot β (perm i) = Complex.exp ((salemTheta β i : ℂ) * Complex.I) := by
    intro i; rw [hg (perm i)]; have heq : g (perm i) = i := e.apply_symm_apply i; rw [heq]
  have hroot_ex : ∀ i : Fin ((minpoly ℤ β).natDegree / 2 - 1),
      ∃ j : Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1),
        salemAlpha (β ^ m) j = -2 * Real.cos ((m : ℝ) * salemTheta β i) := by
    intro i; obtain ⟨φ, ⟨_, _, _, _, htrace⟩, _⟩ := salem_pow_unit_conjugates hβ hm i
    have hev : ((salemTracePoly (β ^ m)).map (algebraMap ℤ ℝ)).eval (2 * Real.cos φ) = 0 := by
      rw [eval_map, ← aeval_def]; exact htrace
    rw [salemTracePoly_map_real_eq hβm, eval_mul, eval_sub, eval_X, eval_C, eval_prod,
      mul_eq_zero] at hev
    have hgt2 : 2 < β ^ m + (β ^ m)⁻¹ := by
      have hpos : 0 < β ^ m := hβm.pos
      have hdiv := (div_lt_div_iff_of_pos_right hpos).mpr (by nlinarith [hβm.one_lt] :
        2 * β ^ m < β ^ m * β ^ m + 1)
      rwa [mul_div_cancel_right₀ 2 hpos.ne', add_div, mul_div_cancel_right₀ (β ^ m) hpos.ne',
        one_div] at hdiv
    obtain ⟨j, _, hj⟩ :=
      Finset.prod_eq_zero_iff.mp (hev.resolve_left (by linarith [Real.cos_le_one φ]))
    simp only [eval_add, eval_X, eval_C] at hj; exact ⟨j, by linarith⟩
  choose f hf using hroot_ex
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq; by_contra hne
    have hperm_ne : perm i₁ ≠ perm i₂ := perm.injective.ne hne
    have hcos_eq : Real.cos ((m : ℝ) * salemTheta β i₁) =
        Real.cos ((m : ℝ) * salemTheta β i₂) := by
      have h1 := hf i₁; rw [heq, hf i₂] at h1; linarith
    have hsin_sq : Real.sin ((m : ℝ) * salemTheta β i₁) ^ 2 =
        Real.sin ((m : ℝ) * salemTheta β i₂) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq ((m : ℝ) * salemTheta β i₁)
      have h2 := Real.sin_sq_add_cos_sq ((m : ℝ) * salemTheta β i₂); rw [hcos_eq] at h1; linarith
    have hexp : ∀ i, salemUnitRoot β (perm i) ^ m =
        Complex.exp ((((m : ℝ) * salemTheta β i : ℝ) : ℂ) * Complex.I) := fun i ↦ by
      rw [hperm i, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hcontr : ∀ s : ℤ,
        salemUnitRoot β (perm i₁) ^ m = (salemUnitRoot β (perm i₂) ^ m) ^ s → False := by
      intro s hs; let k : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℤ :=
        fun r ↦ if r = perm i₁ then (m : ℤ) else if r = perm i₂ then -(s * (m : ℤ)) else 0
      have hprod1 : ∏ r, salemUnitRoot β r ^ k r = 1 := by
        rw [Finset.prod_eq_mul (perm i₁) (perm i₂) hperm_ne (fun r _ hr ↦ by simp [k, hr.1, hr.2])
          (fun h ↦ (h (Finset.mem_univ (perm i₁))).elim)
          (fun h ↦ (h (Finset.mem_univ (perm i₂))).elim)]
        simp only [k, ↓reduceIte, Ne.symm hperm_ne, zpow_natCast, zpow_neg, zpow_mul]
        rw [hs, ← zpow_natCast (salemUnitRoot β (perm i₂) ^ s) m, ← zpow_mul,
          mul_comm s (m : ℤ), zpow_mul, zpow_natCast,
          mul_inv_cancel₀ (zpow_ne_zero s (pow_ne_zero m (hne0 (perm i₂))))]
      have h0 := congrFun (salem_unit_roots_multiplicatively_independent hβ hprod1) (perm i₁)
      simp only [k, ↓reduceIte, Pi.zero_apply, Int.natCast_eq_zero] at h0; exact hm0 h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin | hsin
    · refine hcontr 1 ?_
      rw [zpow_one, hexp i₁, hexp i₂, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        hcos_eq, hsin]
    · refine hcontr (-1) ?_
      rw [zpow_neg_one, hexp i₁, hexp i₂, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        hcos_eq, hsin]
  have hcard : Fintype.card (Fin ((minpoly ℤ β).natDegree / 2 - 1)) =
      Fintype.card (Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1)) := by
    simp [natDegree_minpoly_int_pow hβ hm]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), hf⟩

/-- **Quartic explicit lower density bound** (Boyd's degree-$4$ case): for a Salem number $\beta$
of degree $4$, the set of $m \ge 1$ for which $d_{\beta^m}(1)$ is $(1, p)$-periodic for some
$p \ge 1$ has lower natural density at least $(60000 \cdot 2^3 \pi)^{-1}$. -/
theorem quartic_main_explicit {β : ℝ} (hβ : β.IsSalem)
    (hdeg : (minpoly ℤ β).natDegree = 4) :
    ((60000 * (((4 / 2 : ℕ) : ℝ) ^ 3) * Real.pi)⁻¹) ^ (4 / 2 - 1) ≤
      ProbabilityTheory.lowerAsymptoticDensity
        {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p} := by
  have hd_sub : (minpoly ℤ β).natDegree / 2 - 1 = 1 := by omega
  let ν : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℝ := fun i ↦ salemTheta β i / (2 * Real.pi)
  let a : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℝ := fun _ ↦ 7 / 24
  let b : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℝ := fun _ ↦ 29 / 96
  have hb : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1 := fun _ ↦ by
    dsimp only [a, b]; constructor <;> norm_num
  let BoxSet : Set ℕ := {m : ℕ | ∀ i : Fin ((minpoly ℤ β).natDegree / 2 - 1),
    (((m : ℝ) * ν i : ℝ) : UnitAddCircle) ∈
      (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)}
  let Target : Set ℕ :=
    {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p}
  obtain ⟨m₀, hm₀⟩ := exists_pow_gt β 16 hβ.one_lt
  have hev_mem : ∀ m ≥ max m₀ 1, m ∈ BoxSet → m ∈ Target := by
    intro m hm hmBox; have hm1 : 1 ≤ m := le_of_max_le_right hm
    have hβm_gt : 16 < β ^ m := hm₀ m (le_of_max_le_left hm)
    have hβm : (β ^ m).IsSalem := isSalem_pow hβ hm1
    have hdegm : (minpoly ℤ (β ^ m)).natDegree = 4 :=
      (natDegree_minpoly_int_pow hβ hm1).trans hdeg
    let i₀ : Fin ((minpoly ℤ β).natDegree / 2 - 1) := ⟨0, by omega⟩
    let j₀ : Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1) := ⟨0, by omega⟩
    obtain ⟨ψ₀, hψ₀_lo, hψ₀_hi, hcos_eq⟩ := unitAddCircle_mem_Icc_cos m _ _ _ (hmBox i₀)
    dsimp only [a, b] at hψ₀_lo hψ₀_hi; obtain ⟨σ, hσ⟩ := salemAlpha_pow_equiv hβ hm1
    have hα_eq : salemAlpha (β ^ m) j₀ = -2 * Real.cos ψ₀ := by
      rw [← show σ i₀ = j₀ from Fin.ext (by omega), hσ i₀, hcos_eq]
    have hpi_pos := Real.pi_pos
    have hcos_sub : Real.cos ψ₀ = -Real.sin (ψ₀ - Real.pi / 2) := by
      conv_lhs => rw [show ψ₀ = (ψ₀ - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    have hs_lo : Real.pi / 12 ≤ ψ₀ - Real.pi / 2 := by linarith
    have hs_hi : ψ₀ - Real.pi / 2 ≤ 5 * Real.pi / 48 := by linarith
    have hsin_gt : 1 / 8 < Real.sin (ψ₀ - Real.pi / 2) := by
      have h1 := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi / 12) (by linarith)
      have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hs_lo
      have h3 : 2 / Real.pi * (Real.pi / 12) = 1 / 6 := by field_simp [Real.pi_ne_zero]; norm_num
      linarith
    have hsin_lt : Real.sin (ψ₀ - Real.pi / 2) < 7 / 16 := by
      have h1 := Real.sin_le (by linarith : (0 : ℝ) ≤ ψ₀ - Real.pi / 2)
      have h2 : 5 * Real.pi / 48 < 7 / 16 := by linarith [Real.pi_lt_four]
      linarith
    have hg1_bounds :
        (1 / 4 : ℝ) < salemAlpha (β ^ m) j₀ ∧ salemAlpha (β ^ m) j₀ < (7 / 8 : ℝ) := by
      rw [hα_eq, hcos_sub]; exact ⟨by linarith, by linarith⟩
    let g : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = 2 then 1 else salemAlpha (β ^ m) j₀
    have hfac := salem_minpoly_factorization hβm
    have hprod_1 :
        (∏ r : Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1),
          (X ^ 2 + C (salemAlpha (β ^ m) r) * X + 1)) =
        X ^ (2 * 1) + 1 + ∑ i ∈ Finset.Icc 1 (2 * 1 - 1), C (g i) * X ^ i := by
      have huniv1 :
          (Finset.univ : Finset (Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1))) = {j₀} := by
        ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      rw [huniv1, Finset.prod_singleton, Finset.Icc_self, Finset.sum_singleton]; dsimp only [g]
      simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte, pow_one, mul_one]; ring
    rw [hprod_1] at hfac
    obtain ⟨_, _, hmin_p, _⟩ := lemma_str1 (n := 1) le_rfl
      (minpoly.monic hβm.isIntegral) (by omega : (minpoly ℤ (β ^ m)).natDegree = 2 * 1 + 2)
      (minpoly_int_salem_coeff_zero hβm) (u := 1 / 4) (v := 7 / 8)
      (by norm_num) (by norm_num) (by norm_num)
      (by linarith : 2 / (1 / 4 : ℝ) < β ^ m) (by linarith : 1 / (1 - (7 / 8 : ℝ)) < β ^ m)
      (by simp [g]) (by simp [g])
      (fun i hi1 hi2 ↦ by
        obtain rfl : i = 1 := by omega
        dsimp only [g]; simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte]
        exact hg1_bounds) hfac
    exact ⟨hm1, 2 * 1 + 1, hmin_p⟩
  have hdens_eq := (hasAsymptoticDensity_box_visit
    (isNonresonantShift_salem_div_two_pi hβ) hb).lowerAsymptoticDensity_eq
  have hprod_val : (∏ i : Fin ((minpoly ℤ β).natDegree / 2 - 1), (b i - a i)) = 1 / 96 := by
    dsimp only [a, b]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hd_sub, pow_one]; norm_num
  have hle_dens := lowerAsymptoticDensity_le_of_eventually_mem hev_mem
  rw [hdens_eq, hprod_val] at hle_dens
  have hconst_le : ((60000 * (((4 / 2 : ℕ) : ℝ) ^ 3) * Real.pi)⁻¹) ^ (4 / 2 - 1) ≤ 1 / 96 := by
    have hpi3 := Real.pi_gt_three; norm_num at *
    exact (one_div_le_one_div_of_le (by positivity)
      (by linarith : (96 : ℝ) ≤ 480000 * Real.pi)).trans_eq' (by ring)
  exact hconst_le.trans hle_dens

/-- **Explicit lower density bound**: for every Salem number $\beta$ of degree $d \ge 4$,
the set of positive integers $m$ for which $d_{\beta^m}(1)$ is $(1, p)$-periodic for some
$p \ge 1$ has lower natural density at least $(60000 (d/2)^3 \pi)^{-(d/2 - 1)}$. -/
theorem main_explicit {β : ℝ} (hβ : β.IsSalem) :
    let d := (minpoly ℤ β).natDegree
    ((60000 * (((d / 2 : ℕ) : ℝ) ^ 3) * Real.pi)⁻¹) ^ (d / 2 - 1) ≤
      ProbabilityTheory.lowerAsymptoticDensity
        {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p} := by
  intro d; have hd_even := even_natDegree_minpoly_int hβ
  have hd_four := four_le_natDegree_minpoly_int hβ; let n : ℕ := d / 2 - 1
  have hd_eq : d = 2 * n + 2 := by obtain ⟨k, hk⟩ := hd_even; dsimp only [n]; omega
  by_cases hn1 : n = 1
  · have hd4 : (minpoly ℤ β).natDegree = 4 := by omega
    have h4 : d = 4 := hd4; rw [h4]; exact quartic_main_explicit hβ hd4
  · have hn2 : 2 ≤ n := by omega
    let η : Fin n → ℝ := interlacingAngle n hn2; let ε : ℝ := 1 / (60000 * ((n : ℝ) + 1) ^ 3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε_pos : 0 < ε := by positivity
    let iso : Fin ((minpoly ℤ β).natDegree / 2 - 1) ≃ Fin n := finCongr rfl
    let ν : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℝ := fun i ↦ salemTheta β i / (2 * Real.pi)
    let a : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℝ := fun i ↦ (η (iso i) - ε) / (2 * Real.pi)
    let b : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℝ := fun i ↦ (η (iso i) + ε) / (2 * Real.pi)
    have hb : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1 := by
      intro i; have hη_Ioo := interlacingAngle_mem_Ioo hn2 (iso i)
      have hd_lo := inv_three_mul_lt_abs_interlacingAngle_sub_grid hn2 (iso i) 0
      have hd_hi := inv_three_mul_lt_abs_interlacingAngle_sub_grid hn2 (iso i) n
      simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero,
        mul_div_cancel_left₀ _ hn_pos.ne'] at hd_lo hd_hi
      have hη_lt_pi : η (iso i) < Real.pi := by
        refine hη_Ioo.2.trans_le ?_; rw [div_le_iff₀ hn_pos]
        have : (((iso i).1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (iso i).2
        nlinarith [Real.pi_pos]
      rw [abs_of_pos (lt_of_le_of_lt (by positivity) hη_Ioo.1)] at hd_lo
      rw [abs_of_neg (sub_neg.mpr hη_lt_pi), neg_sub] at hd_hi
      have hε_lt : ε < 1 / (3 * (n : ℝ)) := by
        dsimp only [ε]; refine one_div_lt_one_div_of_lt (by positivity) ?_
        have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hcube : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
        linarith
      refine ⟨div_nonneg (by linarith) (by positivity),
        div_lt_div_of_pos_right (by linarith) (by positivity), ?_⟩
      rw [div_le_one (by positivity)]; linarith [Real.pi_pos]
    let BoxSet : Set ℕ := {m : ℕ | ∀ i : Fin ((minpoly ℤ β).natDegree / 2 - 1),
      (((m : ℝ) * ν i : ℝ) : UnitAddCircle) ∈
        (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)}
    let Target : Set ℕ :=
      {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p}
    let u : ℝ := 1 / (6 * ((n : ℝ) - 1)); let v : ℝ := 1 / (3 * ((n : ℝ) - 1))
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hu_pos : 0 < u := by dsimp only [u]; exact one_div_pos.mpr (by linarith)
    have huv : u < v := by
      dsimp only [u, v]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hv_lt1 : v < 1 := by dsimp only [v]; rw [div_lt_one (by linarith)]; linarith
    obtain ⟨m₀, hm₀⟩ := exists_pow_gt β (max (2 / u) (1 / (1 - v))) hβ.one_lt
    have hev_mem : ∀ m ≥ max m₀ 1, m ∈ BoxSet → m ∈ Target := by
      intro m hm hmBox; have hm1 : 1 ≤ m := le_of_max_le_right hm
      have hβm_gt := hm₀ m (le_of_max_le_left hm)
      have hβm : (β ^ m).IsSalem := isSalem_pow hβ hm1
      have hdegm : (minpoly ℤ (β ^ m)).natDegree = 2 * n + 2 :=
        (natDegree_minpoly_int_pow hβ hm1).trans hd_eq
      have hchoice : ∀ k : Fin n, ∃ ψk : ℝ,
          |ψk - η k| ≤ ε ∧ Real.cos ((m : ℝ) * salemTheta β (iso.symm k)) = Real.cos ψk := by
        intro k
        obtain ⟨ψk, hlo, hhi, hcos⟩ := unitAddCircle_mem_Icc_cos m _ _ _ (hmBox (iso.symm k))
        dsimp only [a, b] at hlo hhi
        have hlo' : η k - ε ≤ ψk := by
          have : 2 * Real.pi * ((η (iso (iso.symm k)) - ε) / (2 * Real.pi)) = η k - ε := by
            simp only [Equiv.apply_symm_apply]; field_simp [Real.pi_ne_zero]
          linarith
        have hhi' : ψk ≤ η k + ε := by
          have : 2 * Real.pi * ((η (iso (iso.symm k)) + ε) / (2 * Real.pi)) = η k + ε := by
            simp only [Equiv.apply_symm_apply]; field_simp [Real.pi_ne_zero]
          linarith
        exact ⟨ψk, abs_le.mpr ⟨by linarith, by linarith⟩, hcos⟩
      choose ψ hψ_eps hψ_cos using hchoice
      obtain ⟨hPψ_mon, _, _, hPψ_coeff⟩ := perturbation_coeff_bounds hn2 hψ_eps
      let Pψ : ℝ[X] := ∏ k : Fin n, (X ^ 2 - C (2 * Real.cos (ψ k)) * X + 1)
      let g : ℕ → ℝ := fun r ↦ Pψ.coeff r
      have hg0 : g 0 = 1 := by
        dsimp only [g, Pψ]; rw [coeff_zero_eq_eval_zero, eval_prod]
        exact Finset.prod_eq_one fun k _ ↦ by simp
      have hdeg_Pψ : Pψ.natDegree = 2 * n := by
        dsimp only [Pψ]; rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ by monicity!)]
        simp_rw [show ∀ k : Fin n,
          (X ^ 2 - C (2 * Real.cos (ψ k)) * X + 1 : ℝ[X]).natDegree = 2 by
            intro _; compute_degree!]
        simp [Nat.mul_comm]
      have hg2n : g (2 * n) = 1 := by
        dsimp only [g]; rw [← hdeg_Pψ]; exact hPψ_mon.coeff_natDegree
      have hPψ_eq : Pψ = X ^ (2 * n) + 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), C (g i) * X ^ i := by
        ext r; rw [coeff_add, coeff_add, coeff_X_pow, coeff_one, coeff_sum_Icc_C_mul_X_pow]
        rcases eq_or_ne r 0 with rfl | hr0
        · simpa [show 0 ≠ 2 * n by omega] using hg0
        · rcases eq_or_ne r (2 * n) with rfl | hr2n
          · simpa [hr0, show ¬ (1 ≤ 2 * n ∧ 2 * n ≤ 2 * n - 1) by omega] using hg2n
          · simp only [hr0, hr2n, ↓reduceIte, zero_add, add_zero]
            by_cases hmid : 1 ≤ r ∧ r ≤ 2 * n - 1
            · simp [hmid, g]
            · simp only [hmid, ↓reduceIte]
              exact coeff_eq_zero_of_natDegree_lt (hdeg_Pψ ▸ (by omega : 2 * n < r))
      have hfac := salem_minpoly_factorization hβm; obtain ⟨σ, hσ⟩ := salemAlpha_pow_equiv hβ hm1
      let isom : Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1) ≃ Fin n := σ.symm.trans iso
      have hprod_eq :
          (∏ r : Fin ((minpoly ℤ (β ^ m)).natDegree / 2 - 1),
            (X ^ 2 + C (salemAlpha (β ^ m) r) * X + 1)) = Pψ := by
        dsimp only [Pψ]; refine Fintype.prod_equiv isom _ _ fun r ↦ ?_
        have hσ_r : σ (iso.symm (isom r)) = r := by dsimp only [isom]; simp
        have hα_r : salemAlpha (β ^ m) r = -(2 * Real.cos (ψ (isom r))) := by
          conv_lhs => rw [← hσ_r, hσ (iso.symm (isom r)), hψ_cos (isom r)]
          ring
        rw [hα_r, map_neg, neg_mul, ← sub_eq_add_neg]
      rw [hprod_eq, hPψ_eq] at hfac
      obtain ⟨_, _, hmin_p, _⟩ := lemma_str1 (by omega : 1 ≤ n)
        (minpoly.monic hβm.isIntegral) hdegm (minpoly_int_salem_coeff_zero hβm)
        hu_pos huv hv_lt1 ((le_max_left _ _).trans_lt hβm_gt) ((le_max_right _ _).trans_lt hβm_gt)
        hg0 hg2n (fun i hi1 hi2 ↦ hPψ_coeff i hi1 hi2) hfac
      exact ⟨hm1, 2 * n + 1, hmin_p⟩
    have hdens_eq := (hasAsymptoticDensity_box_visit
      (isNonresonantShift_salem_div_two_pi hβ) hb).lowerAsymptoticDensity_eq
    have hprod_val : (∏ i : Fin ((minpoly ℤ β).natDegree / 2 - 1), (b i - a i)) =
        (ε / Real.pi) ^ n := by
      have hterm : ∀ i : Fin ((minpoly ℤ β).natDegree / 2 - 1), b i - a i = ε / Real.pi :=
        fun i ↦ by dsimp only [a, b]; field_simp [Real.pi_ne_zero]; ring
      simp_rw [hterm]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle_dens := lowerAsymptoticDensity_le_of_eventually_mem hev_mem
    rw [hdens_eq, hprod_val] at hle_dens
    have hd_half : d / 2 = n + 1 := by dsimp only [n]; omega
    have hd_sub1 : d / 2 - 1 = n := rfl
    have heq_const :
        ((60000 * (((d / 2 : ℕ) : ℝ) ^ 3) * Real.pi)⁻¹) ^ (d / 2 - 1) = (ε / Real.pi) ^ n := by
      rw [hd_sub1, hd_half]; dsimp only [ε]; push_cast; congr 1; field_simp [Real.pi_ne_zero]
    rwa [heq_const]

/-- **Main Theorem**: for every degree $d \in \mathbb{N}$, there exists a positive constant
$c > 0$ depending only on $d$ such that for every Salem number $\beta$ of degree $d$, infinitely
many powers $\beta^m$ ($m \ge 1$) are Parry numbers and the set of $m \ge 1$ for which
$d_{\beta^m}(1)$ is $(1, p)$-periodic for some $p \ge 1$ has lower natural density at least $c$. -/
theorem main (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {β : ℝ}, β.IsSalem → (minpoly ℤ β).natDegree = d →
        {m : ℕ | 1 ≤ m ∧ IsParryNumber (β ^ m)}.Infinite ∧
          c ≤ ProbabilityTheory.lowerAsymptoticDensity
            {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p} := by
  by_cases hd : 4 ≤ d
  · let c : ℝ := ((60000 * (((d / 2 : ℕ) : ℝ) ^ 3) * Real.pi)⁻¹) ^ (d / 2 - 1)
    have hc_pos : 0 < c := by
      dsimp only [c]
      have : 0 < ((d / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have : 0 < Real.pi := Real.pi_pos
      positivity
    refine ⟨c, hc_pos, fun {β} hβ hdeg ↦ ?_⟩
    have hdens : c ≤ ProbabilityTheory.lowerAsymptoticDensity
        {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p} := by
      dsimp only [c]
      rw [← hdeg]
      exact main_explicit hβ
    have hsub :
        {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p} ⊆
          {m : ℕ | 1 ≤ m ∧ IsParryNumber (β ^ m)} := by
      rintro m ⟨hm1, p, hmp⟩; exact ⟨hm1, one_lt_pow₀ hβ.one_lt (by omega), 1, p, hmp⟩
    exact ⟨(infinite_of_lowerAsymptoticDensity_pos (hc_pos.trans_le hdens)).mono hsub, hdens⟩
  · refine ⟨1, zero_lt_one, fun {β} hβ hdeg ↦ ?_⟩
    exfalso
    have := four_le_natDegree_minpoly_int hβ
    omega

end MainTheorem

end

end Papers.arxiv_2206_06675
