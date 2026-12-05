module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08592.LowerSpectralInclusion

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 3 ($m > 2$): Separating Nested Structure and Hausdorff Dimension Bound

This module formalizes Section 3 of Qinghui Liu and Zhiyi Tang, *"The Hausdorff dimension of
spectrum of a class of gerneralized Thue-Morse Hamiltonians"* (`arXiv:2202.08592`), under standard
Lean axioms:

- **Shared monotone-band SNS infrastructure** (`gtm_monotoneBandSet_properties`,
  `monotoneBand_sns_properties`, `exists_diam_lower_bound_of_lyapunov`): exact count $(2m)^n$
  and union $\sigma_n$ of Floquet bands, verification of `IsSeparatingNestedStructure` for
  recursive child-band constructions, and uniform diameter lower bounds from Lyapunov derivative
  recurrences.
- **Section 3 band splitting and SNS construction ($m > 2$)** (`exists_gtTwo_band_splitting`,
  `gtmGtTwoChildren`, `gtmGtTwoSNS`): interior Chebyshev roots $x_n(t_j) = 2\cos(j\pi/m)$ for
  $m_0 \le j \le m_1$, exact branching count $\Lambda_m$, and interior bounds
  $x_n(t) \in [-\sqrt{2}, \sqrt{2}]$ and $|y_{n+1}(t) - 2| \le 16$.
- **Section 3 derivative growth and Hausdorff dimension lower bound**
  (`gtm_dimH_lower_bound_of_gt_two`): matrix recurrence $|x_{k+1}'| \le 64m|x_k'| + 2|y_k'|$,
  $|y_{k+1}'| \le 128m|x_k'| + 2|y_k'|$ with spectral radius $\gamma_m$, interval length bound
  $|J| \ge C \gamma_m^{-n}$, and $\dim_H \sigma(H_{m,\lambda}) \ge \log \Lambda_m / \log \gamma_m$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_08592

/-! ### 1. Shared Monotone-Band SNS and Lyapunov Infrastructure -/

/-- Finiteness, nonemptiness, exact count $(2m)^n$, and union identity for
`monotoneBandSet (tracePolyX m lam n)` ($m \ge 1$). -/
theorem gtm_monotoneBandSet_properties {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (n : ℕ) :
    (monotoneBandSet (tracePolyX m lam n)).Finite ∧
    (monotoneBandSet (tracePolyX m lam n)).Nonempty ∧
    (monotoneBandSet (tracePolyX m lam n)).ncard = (2 * m) ^ n ∧
    ⋃₀ monotoneBandSet (tracePolyX m lam n) = sigmaSet m lam n := by
  have hlen : 1 ≤ (gtmWordPotential m lam n).length := by
    rw [length_gtmWordPotential]; exact Nat.one_le_pow n (2 * m) (by omega)
  refine ⟨?_, ?_, ncard_monotoneBandSet_tracePolyX hm lam n,
    sUnion_monotoneBandSet_tracePolyX hm lam n⟩
  · rw [tracePolyX_eq_wordTracePoly]; exact finite_monotoneBandSet hlen
  · rw [tracePolyX_eq_wordTracePoly]; exact nonempty_monotoneBandSet hlen

/-- Verification that a recursive child-band family inside `monotoneBandSet` forms a separating
nested structure with uniform branching factor `b`. -/
theorem monotoneBand_sns_properties {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (shift b : ℕ)
    (ℱ : ℕ → Set (Set ℝ)) (children : ℕ → Set ℝ → Set (Set ℝ))
    (h1 : ∃ I₀, ℱ 1 = {I₀} ∧ I₀ ∈ monotoneBandSet (tracePolyX m lam (1 + shift)))
    (hstep : ∀ k : ℕ, ℱ (k + 2) = ⋃ I ∈ ℱ (k + 1), children (k + 1) I)
    (hch : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ monotoneBandSet (tracePolyX m lam (n + shift)),
      (children n I).Finite ∧ (children n I).Nonempty ∧ (children n I).ncard = b ∧
      ∀ J ∈ children n I, J ∈ monotoneBandSet (tracePolyX m lam (n + 1 + shift)) ∧ J ⊆ I) :
    IsSeparatingNestedStructure ℱ ∧ (ℱ 1).ncard = 1 ∧
    (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℱ n, {J ∈ ℱ (n + 1) | J ⊆ I}.ncard = b) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℱ n, I ∈ monotoneBandSet (tracePolyX m lam (n + shift))) := by
  obtain ⟨I₀, hℱ1, hI₀_band⟩ := h1
  have hlevel_sub : ∀ k : ℕ, ∀ I ∈ ℱ (k + 1),
      I ∈ monotoneBandSet (tracePolyX m lam (k + 1 + shift)) := by
    intro k; induction k with
    | zero => intro I hI; rw [hℱ1, Set.mem_singleton_iff] at hI; rwa [hI]
    | succ k ih =>
      intro J hJ; rw [hstep] at hJ; obtain ⟨I, hI, hJI⟩ := Set.mem_iUnion₂.mp hJ
      exact ((hch (k + 1) (by omega) I (ih I hI)).2.2.2 J hJI).1
  have hsub_band : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℱ n,
      I ∈ monotoneBandSet (tracePolyX m lam (n + shift)) := by
    intro n hn I hI; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hI' : I ∈ ℱ (k + 1) := by rwa [Nat.add_comm] at hI
    have h1 := hlevel_sub k I hI'
    rwa [show k + 1 + shift = 1 + k + shift by omega] at h1
  have hfin : ∀ n : ℕ, 1 ≤ n → (ℱ n).Finite := fun n hn ↦
    (gtm_monotoneBandSet_properties hm lam (n + shift)).1.subset (hsub_band n hn)
  have hnonempty : ∀ n : ℕ, 1 ≤ n → (ℱ n).Nonempty := by
    intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => rw [Nat.add_zero, hℱ1]; exact Set.singleton_nonempty _
    | succ k ih =>
      obtain ⟨I, hI⟩ := ih (by omega)
      obtain ⟨J, hJ⟩ := (hch (1 + k) (by omega) I (hsub_band _ (by omega) I hI)).2.1
      rw [show 1 + (k + 1) = k + 2 by omega, hstep]
      exact ⟨J, Set.mem_iUnion₂.mpr ⟨I, by rwa [Nat.add_comm], by rwa [Nat.add_comm] at hJ⟩⟩
  have hsep : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℱ n, ∀ J ∈ ℱ n, I ≠ J → (I ∩ J).Subsingleton :=
    fun n hn I hI J hJ hne ↦
      monotoneBandSet_inter_subsingleton (hsub_band n hn I hI) (hsub_band n hn J hJ) hne
  have hchild_parent : ∀ (n : ℕ) (hn : 1 ≤ n) {J : Set ℝ}, J ∈ ℱ (n + 1) →
      ∃ I ∈ ℱ n, J ∈ children n I := fun n hn J hJ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + k + 1 = k + 2 by omega, hstep] at hJ
    obtain ⟨I, hI, hJI⟩ := Set.mem_iUnion₂.mp hJ
    exact ⟨I, by rwa [Nat.add_comm], by rwa [Nat.add_comm]⟩
  have huniq_parent : ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℱ (n + 1), ∃! I, I ∈ ℱ n ∧ J ⊆ I := by
    intro n hn J hJ; obtain ⟨I₀', hI₀', hJI₀⟩ := hchild_parent n hn hJ
    have hsub0 := ((hch n hn I₀' (hsub_band n hn I₀' hI₀')).2.2.2 J hJI₀).2
    refine ⟨I₀', ⟨hI₀', hsub0⟩, fun I₁ ⟨hI₁, hsub1⟩ ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨u, v, huv, hJ_eq, _, _⟩ :=
      mem_monotoneBandSet_iff_strict.mp (hsub_band (n + 1) (by omega) J hJ)
    exact huv.ne (hsep n hn I₁ hI₁ I₀' hI₀' hne
      ⟨hsub1 (hJ_eq ▸ Set.left_mem_Icc.mpr huv.le), hsub0 (hJ_eq ▸ Set.left_mem_Icc.mpr huv.le)⟩
      ⟨hsub1 (hJ_eq ▸ Set.right_mem_Icc.mpr huv.le), hsub0 (hJ_eq ▸ Set.right_mem_Icc.mpr huv.le)⟩)
  refine ⟨IsSeparatingNestedStructure.mk hfin hnonempty
      (fun n hn I hI ↦ (hsub_band n hn I hI).1) hsep huniq_parent,
    by rw [hℱ1, Set.ncard_singleton], fun n hn I hI ↦ ?_, hsub_band⟩
  have heq : {J ∈ ℱ (n + 1) | J ⊆ I} = children n I := by
    ext J; simp only [Set.mem_sep_iff]
    refine ⟨fun ⟨hJ, hJI⟩ ↦ ?_, fun hJ ↦ ?_⟩
    · obtain ⟨I', hI', hJI'⟩ := hchild_parent n hn hJ
      have hsub' := ((hch n hn I' (hsub_band n hn I' hI')).2.2.2 J hJI').2
      obtain ⟨_, -, huniq⟩ := huniq_parent n hn J hJ
      have hI'I : I' = I := (huniq I' ⟨hI', hsub'⟩).trans (huniq I ⟨hI, hJI⟩).symm
      rwa [← hI'I]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine ⟨?_, ((hch (1 + k) (by omega) I (hsub_band _ (by omega) I hI)).2.2.2 J hJ).2⟩
      rw [show 1 + k + 1 = k + 2 by omega, hstep]
      exact Set.mem_iUnion₂.mpr ⟨I, by rwa [Nat.add_comm], by rwa [Nat.add_comm]⟩
  rw [heq]; exact (hch n hn I (hsub_band n hn I hI)).2.2.1

private lemma diam_lower_of_four_le {M γ u v : ℝ} {n : ℕ} (hM : 0 < M) (hγ : 0 < γ)
    (huv : u ≤ v) (h4 : 4 ≤ M * γ ^ n * (v - u)) :
    4 * M⁻¹ * γ⁻¹ ^ n ≤ Metric.diam (Set.Icc u v) := by
  rw [diam_Icc_of_le huv, inv_pow]
  have hMγ_pos : 0 < M * γ ^ n := mul_pos hM (pow_pos hγ n)
  calc 4 * M⁻¹ * (γ ^ n)⁻¹
      = 4 * (M * γ ^ n)⁻¹ := by rw [mul_inv, mul_assoc]
    _ ≤ ((M * γ ^ n) * (v - u)) * (M * γ ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr hMγ_pos.le)
    _ = v - u := by rw [mul_comm (M * γ ^ n), mul_assoc, mul_inv_cancel₀ hMγ_pos.ne', mul_one]

/-- Uniform diameter lower bound $C \gamma^{-k} \le \mathrm{diam}(J)$ for an SNS inside
`monotoneBandSet` whose trace-polynomial derivatives obey a submultiplicative Lyapunov majorant. -/
theorem exists_diam_lower_bound_of_lyapunov {m : ℕ} (lam : ℝ) (shift : ℕ)
    {ℱ : ℕ → Set (Set ℝ)} (hSNS : IsSeparatingNestedStructure ℱ)
    {I₀ : Set ℝ} (hℱ1 : ℱ 1 = {I₀})
    (hsub_band : ∀ k : ℕ, 1 ≤ k → ∀ J ∈ ℱ k, J ∈ monotoneBandSet (tracePolyX m lam (k + shift)))
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (g : ℕ → ℝ → ℝ) (hg_nonneg : ∀ k t, 0 ≤ g k t) (hg2_cont : Continuous (g 2))
    (hlyap : ∀ n : ℕ, 3 ≤ n → ∀ r : ℕ, 2 + (r + 1) ≤ n → ∀ J ∈ ℱ n, ∀ t ∈ J,
      |(Polynomial.derivative (tracePolyX m lam (2 + (r + 1) + shift))).eval t| +
        β * g (2 + (r + 1)) t ≤
      γ * (|(Polynomial.derivative (tracePolyX m lam (2 + r + shift))).eval t| +
        β * g (2 + r) t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ J ∈ ℱ k, C * γ⁻¹ ^ k ≤ Metric.diam J := by
  have hI₀_mem : I₀ ∈ ℱ 1 := by rw [hℱ1]; exact Set.mem_singleton _
  obtain ⟨u₀, v₀, _, hI₀_eq, _, _⟩ :=
    mem_monotoneBandSet_iff_strict.mp (hsub_band 1 le_rfl I₀ hI₀_mem)
  have hI₀_comp : IsCompact I₀ := hI₀_eq ▸ isCompact_Icc
  let f1 : ℝ → ℝ := fun t ↦ |(Polynomial.derivative (tracePolyX m lam (1 + shift))).eval t|
  let f2 : ℝ → ℝ := fun t ↦
    |(Polynomial.derivative (tracePolyX m lam (2 + shift))).eval t| + β * g 2 t
  obtain ⟨B1, hB1⟩ := hI₀_comp.exists_bound_of_continuousOn
    (continuous_abs.comp
      (Polynomial.derivative (tracePolyX m lam (1 + shift))).continuous).continuousOn
  obtain ⟨B2, hB2⟩ := hI₀_comp.exists_bound_of_continuousOn
    ((continuous_abs.comp (Polynomial.derivative (tracePolyX m lam (2 + shift))).continuous).add
      ((continuous_const (y := β)).mul hg2_cont)).continuousOn
  let M : ℝ := max 1 (max (|B1| / γ) (|B2| / γ ^ 2))
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hderiv_bound : ∀ k : ℕ, 1 ≤ k → ∀ J ∈ ℱ k, ∀ t ∈ J,
      |(Polynomial.derivative (tracePolyX m lam (k + shift))).eval t| ≤ M * γ ^ k := by
    intro k hk J hJ t htJ
    have hanc1 : J ⊆ I₀ := by
      have heq : 1 + (k - 1) = k := by omega
      have hJ' : J ∈ ℱ (1 + (k - 1)) := by rwa [heq]
      obtain ⟨I', hI', hJI'⟩ := nested_ancestor_exists hSNS le_rfl (k - 1) hJ'
      rw [hℱ1, Set.mem_singleton_iff] at hI'; rwa [hI'] at hJI'
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hf1_le : f1 t ≤ |B1| := by
        have hb : |f1 t| ≤ B1 := hB1 t (hanc1 htJ)
        rw [abs_of_nonneg (abs_nonneg _)] at hb; exact hb.trans (le_abs_self B1)
      calc f1 t ≤ |B1| := hf1_le
        _ = (|B1| / γ) * γ ^ 1 := by rw [pow_one, div_mul_cancel₀ _ hγ.ne']
        _ ≤ M * γ ^ 1 := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg hγ.le 1)
    · have hf2_le : f2 t ≤ |B2| := by
        have hb : |f2 t| ≤ B2 := hB2 t (hanc1 htJ)
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hβ.le (hg_nonneg 2 t)))] at hb
        exact hb.trans (le_abs_self B2)
      have hw_ind : ∀ r : ℕ, 2 + r ≤ k →
          |(Polynomial.derivative (tracePolyX m lam (2 + r + shift))).eval t| +
            β * g (2 + r) t ≤ f2 t * γ ^ r := by
        intro r; induction r with
        | zero => intro _; simp [f2]
        | succ r ih =>
          intro hr
          exact (hlyap k (by omega) r hr J hJ t htJ).trans
            ((mul_le_mul_of_nonneg_left (ih (by omega)) hγ.le).trans
              (by rw [pow_succ]; ring_nf; exact le_rfl))
      have hk_eq : 2 + (k - 2) = k := by omega
      have hstep := hw_ind (k - 2) (by omega); rw [hk_eq] at hstep
      calc |(Polynomial.derivative (tracePolyX m lam (k + shift))).eval t|
          ≤ |(Polynomial.derivative (tracePolyX m lam (k + shift))).eval t| + β * g k t :=
            le_add_of_nonneg_right (mul_nonneg hβ.le (hg_nonneg k t))
        _ ≤ f2 t * γ ^ (k - 2) := hstep
        _ ≤ |B2| * γ ^ (k - 2) := mul_le_mul_of_nonneg_right hf2_le (pow_nonneg hγ.le _)
        _ = (|B2| / γ ^ 2) * (γ ^ 2 * γ ^ (k - 2)) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hγ.ne')]
        _ = (|B2| / γ ^ 2) * γ ^ k := by rw [← pow_add, hk_eq]
        _ ≤ M * γ ^ k := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (pow_nonneg hγ.le k)
  refine ⟨4 * M⁻¹, by positivity, fun k hk J hJ ↦ ?_⟩
  obtain ⟨u, v, huv, rfl, _, _⟩ := mem_monotoneBandSet_iff_strict.mp (hsub_band k hk J hJ)
  have hJ_band :
      Set.Icc u v ∈ monotoneBandSet (wordTracePoly (gtmWordPotential m lam (k + shift))) := by
    rw [← tracePolyX_eq_wordTracePoly]; exact hsub_band k hk (Set.Icc u v) hJ
  exact diam_lower_of_four_le hM_pos hγ huv.le
    (four_le_mul_sub_of_mem_monotoneBandSet hJ_band fun t ht ↦ by
      rw [← tracePolyX_eq_wordTracePoly]; exact hderiv_bound k hk (Set.Icc u v) hJ t ht)

/-! ### 2. Section 3 ($m > 2$) Separating Nested Structure and Dimension Bound -/

private lemma deriv_tracePolyX_succ_eq_zero_of_chebD_eq_zero {m : ℕ} (lam : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (hd0 : (chebD m).eval (traceX m lam t n) = 0) :
    (Polynomial.derivative (tracePolyX m lam (n + 1))).eval t = 0 := by
  rw [tracePolyX_succ m lam hn]
  simp only [Polynomial.derivative_add, Polynomial.derivative_ofNat, add_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    Polynomial.derivative_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_comp, ← traceX_def, hd0]; ring

private lemma gtTwo_index_bounds {m : ℕ} (hm : 2 < m) :
    1 ≤ (m + 3) / 4 ∧ (m + 3) / 4 < (3 * m) / 4 ∧ (3 * m) / 4 ≤ m - 1 ∧
    2 * ((3 * m) / 4 - (m + 3) / 4) = gtmLambda m ∧
    (m : ℝ) ≤ 4 * (((m + 3) / 4 : ℕ) : ℝ) ∧ 4 * (((3 * m) / 4 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
  have hlt : (m + 3) / 4 < (3 * m) / 4 := by
    by_cases hm5 : 5 ≤ m; · omega
    · interval_cases m <;> omega
  refine ⟨by omega, hlt, by omega, ?_, ?_, ?_⟩
  · rw [gtmLambda_of_gt_two hm]; split_ifs <;> omega
  · exact_mod_cast (by omega : m ≤ 4 * ((m + 3) / 4))
  · exact_mod_cast (by omega : 4 * ((3 * m) / 4) ≤ 3 * m)

private lemma gtTwo_cos_bounds {m j : ℕ} (hm : 2 < m)
    (hj0 : (m + 3) / 4 ≤ j) (hj1 : j ≤ (3 * m) / 4) :
    2 * Real.cos ((j : ℝ) * Real.pi / (m : ℝ)) ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) := by
  obtain ⟨_, _, _, _, hm_le, hm1_le⟩ := gtTwo_index_bounds hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi4 : Real.pi / 4 ≤ (j : ℝ) * Real.pi / (m : ℝ) := by
    rw [div_le_div_iff₀ four_pos hm_pos]
    have hj_cast : (((m + 3) / 4 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj0
    nlinarith [Real.pi_pos]
  have h3pi4 : (j : ℝ) * Real.pi / (m : ℝ) ≤ 3 * Real.pi / 4 := by
    rw [div_le_div_iff₀ hm_pos four_pos]
    have hj_cast : (j : ℝ) ≤ (((3 * m) / 4 : ℕ) : ℝ) := Nat.cast_le.mpr hj1
    nlinarith [Real.pi_pos]
  have hanti := Real.strictAntiOn_cos.antitoneOn
  have hcos_hi := hanti ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpi4
  have hcos_lo := hanti ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h3pi4
  have h3pi4_eq : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  rw [Real.cos_pi_div_four] at hcos_hi h3pi4_eq; rw [h3pi4_eq] at hcos_lo
  exact ⟨by linarith, by linarith⟩

/-- Interior Chebyshev root and adjacent child-band splitting of $I \in \mathscr{F}_n$ for $m > 2$.
-/
theorem exists_gtTwo_band_splitting {m : ℕ} (hm : 2 < m) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {I : Set ℝ} (hI : I ∈ monotoneBandSet (tracePolyX m lam n)) :
    ∃ (t : ℕ → ℝ) (u_b v_b : ℕ → ℝ),
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
        t j ∈ I ∧ traceX m lam (t j) n = 2 * Real.cos ((j : ℝ) * Real.pi / (m : ℝ)) ∧
        u_b j < t j ∧ t j < v_b j ∧
        Set.Icc (u_b j) (t j) ∈ monotoneBandSet (tracePolyX m lam (n + 1)) ∧
        Set.Icc (t j) (v_b j) ∈ monotoneBandSet (tracePolyX m lam (n + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m - 1 →
        (t j < t (j + 1) → v_b j < t (j + 1) ∧ t j < u_b (j + 1)) ∧
        (t (j + 1) < t j → v_b (j + 1) < t j ∧ t (j + 1) < u_b j)) ∧
      (StrictMonoOn t {j : ℕ | 1 ≤ j ∧ j ≤ m - 1} ∨
       StrictAntiOn t {j : ℕ | 1 ≤ j ∧ j ≤ m - 1}) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hex_t : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
      ∃ s ∈ I, traceX m lam s n = 2 * Real.cos ((j : ℝ) * Real.pi / (m : ℝ)) := fun j hj1 hjm ↦ by
    obtain ⟨s, ⟨hsI, hps⟩, _⟩ := existsUnique_mem_of_mem_monotoneBandSet hI
      (show 2 * Real.cos ((j : ℝ) * Real.pi / (m : ℝ)) ∈ Set.Icc (-2 : ℝ) 2 from
        ⟨by linarith [Real.neg_one_le_cos ((j : ℝ) * Real.pi / (m : ℝ))],
         by linarith [Real.cos_le_one ((j : ℝ) * Real.pi / (m : ℝ))]⟩)
    exact ⟨s, hsI, hps⟩
  let t : ℕ → ℝ := fun j ↦
    if h : 1 ≤ j ∧ j ≤ m - 1 then Classical.choose (hex_t j h.1 h.2) else 0
  have ht_spec : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
      t j ∈ I ∧ traceX m lam (t j) n = 2 * Real.cos ((j : ℝ) * Real.pi / (m : ℝ)) :=
    fun j hj1 hjm ↦ by
      simp only [t, hj1, hjm, and_self, ↓reduceDIte]; exact Classical.choose_spec (hex_t j hj1 hjm)
  have hex_uv : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
      ∃ u_s v_s : ℝ, u_s < t j ∧ t j < v_s ∧
        Set.Icc u_s (t j) ∈ monotoneBandSet (tracePolyX m lam (n + 1)) ∧
        Set.Icc (t j) v_s ∈ monotoneBandSet (tracePolyX m lam (n + 1)) ∧
        (∀ a : ℝ, a < t j → traceX m lam a (n + 1) = 2 → a < u_s) ∧
        (∀ b : ℝ, t j < b → traceX m lam b (n + 1) = 2 → v_s < b) := fun j hj1 hjm ↦ by
    have hd0 : (chebD m).eval (traceX m lam (t j) n) = 0 := by
      rw [(ht_spec j hj1 hjm).2]; exact chebD_eval_two_mul_cos_pi_div hj1 (by omega)
    have hp2 : (wordTracePoly (gtmWordPotential m lam (n + 1))).eval (t j) = 2 := by
      rw [← tracePolyX_eq_wordTracePoly, ← traceX_def, traceX_succ m lam (t j) hn, hd0]; ring
    have hd2 : (Polynomial.derivative (wordTracePoly (gtmWordPotential m lam (n + 1)))).eval (t j) =
        0 := by
      rw [← tracePolyX_eq_wordTracePoly]
      exact deriv_tracePolyX_succ_eq_zero_of_chebD_eq_zero lam hn hd0
    obtain ⟨u_s, v_s, hu_lt, hv_gt, hu_b, _, _, _, hv_b, _, _, _, _, henc_u, _, henc_v, _, _⟩ :=
      exists_adjacent_bands_of_eval_eq_two_deriv_eq_zero
        (by rw [length_gtmWordPotential]; exact Nat.one_le_pow _ _ (by omega)) hp2 hd2
    rw [← tracePolyX_eq_wordTracePoly] at hu_b hv_b henc_u henc_v
    exact ⟨u_s, v_s, hu_lt, hv_gt, hu_b, hv_b,
      fun a ha hpa ↦ henc_u a ha (Or.inl hpa), fun b hb hpb ↦ henc_v b hb (Or.inl hpb)⟩
  let u_b : ℕ → ℝ := fun j ↦
    if h : 1 ≤ j ∧ j ≤ m - 1 then Classical.choose (hex_uv j h.1 h.2) else 0
  let v_b : ℕ → ℝ := fun j ↦
    if h : 1 ≤ j ∧ j ≤ m - 1 then Classical.choose (Classical.choose_spec (hex_uv j h.1 h.2)) else 0
  have huv_spec : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
      u_b j < t j ∧ t j < v_b j ∧
      Set.Icc (u_b j) (t j) ∈ monotoneBandSet (tracePolyX m lam (n + 1)) ∧
      Set.Icc (t j) (v_b j) ∈ monotoneBandSet (tracePolyX m lam (n + 1)) ∧
      (∀ a : ℝ, a < t j → traceX m lam a (n + 1) = 2 → a < u_b j) ∧
      (∀ b : ℝ, t j < b → traceX m lam b (n + 1) = 2 → v_b j < b) := fun j hj1 hjm ↦ by
    simp only [u_b, v_b, hj1, hjm, and_self, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hex_uv j hj1 hjm))
  have ht_eval_succ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → traceX m lam (t j) (n + 1) = 2 :=
    fun j hj1 hjm ↦ by
      have hd0 : (chebD m).eval (traceX m lam (t j) n) = 0 := by
        rw [(ht_spec j hj1 hjm).2]; exact chebD_eval_two_mul_cos_pi_div hj1 (by omega)
      rw [traceX_succ m lam (t j) hn, hd0]; ring
  have hcos_anti : ∀ {j₁ j₂ : ℕ}, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ m - 1 →
      traceX m lam (t j₂) n < traceX m lam (t j₁) n := fun {j₁ j₂} hj1 hlt hjm ↦ by
    rw [(ht_spec j₁ hj1 (by omega)).2, (ht_spec j₂ (by omega) hjm).2]
    have h1 : 0 ≤ (j₁ : ℝ) * Real.pi / (m : ℝ) := by positivity
    have h2 : (j₂ : ℝ) * Real.pi / (m : ℝ) ≤ Real.pi :=
      (div_le_iff₀ hm_pos).mpr (by
        have : (j₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); nlinarith [Real.pi_pos])
    have hlt_θ : (j₁ : ℝ) * Real.pi / (m : ℝ) < (j₂ : ℝ) * Real.pi / (m : ℝ) := by
      rw [div_lt_div_iff₀ hm_pos hm_pos]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos)
        hm_pos
    linarith [Real.strictAntiOn_cos ⟨h1, hlt_θ.le.trans h2⟩ ⟨h1.trans hlt_θ.le, h2⟩ hlt_θ]
  obtain ⟨u, v, _, hI_eq, _, hcases⟩ := mem_monotoneBandSet_iff_strict.mp hI
  refine ⟨t, u_b, v_b,
    fun j hj1 hjm ↦ ⟨(ht_spec j hj1 hjm).1, (ht_spec j hj1 hjm).2,
      (huv_spec j hj1 hjm).1, (huv_spec j hj1 hjm).2.1,
      (huv_spec j hj1 hjm).2.2.1, (huv_spec j hj1 hjm).2.2.2.1⟩,
    fun j hj1 hj1m ↦ ⟨fun hlt ↦ ⟨(huv_spec j hj1 (by omega)).2.2.2.2.2 (t (j + 1)) hlt
        (ht_eval_succ (j + 1) (by omega) hj1m),
      (huv_spec (j + 1) (by omega) hj1m).2.2.2.2.1 (t j) hlt (ht_eval_succ j hj1 (by omega))⟩,
      fun hgt ↦ ⟨(huv_spec (j + 1) (by omega) hj1m).2.2.2.2.2 (t j) hgt
        (ht_eval_succ j hj1 (by omega)),
      (huv_spec j hj1 (by omega)).2.2.2.2.1 (t (j + 1)) hgt
        (ht_eval_succ (j + 1) (by omega) hj1m)⟩⟩, ?_⟩
  rw [hI_eq] at ht_spec
  rcases hcases with ⟨_, _, hmono⟩ | ⟨_, _, hanti⟩
  · right; intro j₁ hj₁ j₂ hj₂ hlt
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have := hcos_anti hj₁.1 hlt hj₂.2; rw [heq] at this; exact lt_irrefl _ this
    · have hlt_eval := hmono (ht_spec j₁ hj₁.1 hj₁.2).1 (ht_spec j₂ hj₂.1 hj₂.2).1 hgt
      dsimp only at hlt_eval; rw [← traceX_def, ← traceX_def] at hlt_eval
      linarith [hcos_anti hj₁.1 hlt hj₂.2]
  · left; intro j₁ hj₁ j₂ hj₂ hlt
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have := hcos_anti hj₁.1 hlt hj₂.2; rw [heq] at this; exact lt_irrefl _ this
    · have hlt_eval := hanti (ht_spec j₂ hj₂.1 hj₂.2).1 (ht_spec j₁ hj₁.1 hj₁.2).1 hgt
      dsimp only at hlt_eval; rw [← traceX_def, ← traceX_def] at hlt_eval
      linarith [hcos_anti hj₁.1 hlt hj₂.2]

/-- Child band family $P_I \subset \mathscr{F}_{n+1}$ inside $I \in \mathscr{F}_n$ for $m > 2$. -/
def gtmGtTwoChildren (m : ℕ) (lam : ℝ) (n : ℕ) (I : Set ℝ) : Set (Set ℝ) := by
  classical
  exact if hm : 2 < m then
    if hn : 1 ≤ n then
      if hI : I ∈ monotoneBandSet (tracePolyX m lam n) then
        let sp := exists_gtTwo_band_splitting hm lam hn hI
        let t := Classical.choose sp
        let u_b := Classical.choose (Classical.choose_spec sp)
        let v_b := Classical.choose (Classical.choose_spec (Classical.choose_spec sp))
        let m0 := (m + 3) / 4
        let m1 := (3 * m) / 4
        let ends : Set (Set ℝ) :=
          if t m0 < t m1 then {Set.Icc (t m0) (v_b m0), Set.Icc (u_b m1) (t m1)}
          else {Set.Icc (t m1) (v_b m1), Set.Icc (u_b m0) (t m0)}
        ends ∪ ⋃ j ∈ Finset.Ioo m0 m1, {Set.Icc (u_b j) (t j), Set.Icc (t j) (v_b j)}
      else ∅
    else ∅
  else ∅

private lemma gtmGtTwoChildren_spec {m : ℕ} (hm : 2 < m) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {I : Set ℝ} (hI : I ∈ monotoneBandSet (tracePolyX m lam n)) :
    (gtmGtTwoChildren m lam n I).Finite ∧
    (gtmGtTwoChildren m lam n I).Nonempty ∧
    (gtmGtTwoChildren m lam n I).ncard = gtmLambda m ∧
    (∀ J ∈ gtmGtTwoChildren m lam n I,
      J ∈ monotoneBandSet (tracePolyX m lam (n + 1)) ∧ J ⊆ I ∧
      ∀ s ∈ J, traceX m lam s n ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) := by
  classical
  have hdef : gtmGtTwoChildren m lam n I =
      let sp := exists_gtTwo_band_splitting hm lam hn hI
      let t := Classical.choose sp
      let u_b := Classical.choose (Classical.choose_spec sp)
      let v_b := Classical.choose (Classical.choose_spec (Classical.choose_spec sp))
      let m0 := (m + 3) / 4
      let m1 := (3 * m) / 4
      let ends : Set (Set ℝ) :=
        if t m0 < t m1 then {Set.Icc (t m0) (v_b m0), Set.Icc (u_b m1) (t m1)}
        else {Set.Icc (t m1) (v_b m1), Set.Icc (u_b m0) (t m0)}
      ends ∪ ⋃ j ∈ Finset.Ioo m0 m1, {Set.Icc (u_b j) (t j), Set.Icc (t j) (v_b j)} := by
    unfold gtmGtTwoChildren; rw [dite_eq_left hm, dite_eq_left hn, dite_eq_left hI]
  set sp := exists_gtTwo_band_splitting hm lam hn hI
  set t := Classical.choose sp
  set u_b := Classical.choose (Classical.choose_spec sp)
  set v_b := Classical.choose (Classical.choose_spec (Classical.choose_spec sp))
  obtain ⟨ht_band, hadj, ht_mono_or_anti⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec sp))
  obtain ⟨hm0_1, hm0_lt, hm1_m, hcount_eq, _, _⟩ := gtTwo_index_bounds hm
  let m0 := (m + 3) / 4
  let m1 := (3 * m) / 4
  have ht_inj : ∀ {j₁ j₂ : ℕ}, 1 ≤ j₁ → j₁ ≤ m - 1 → 1 ≤ j₂ → j₂ ≤ m - 1 →
      t j₁ = t j₂ → j₁ = j₂ := fun hj1 hjm1 hj2 hjm2 heq ↦ by
    rcases ht_mono_or_anti with hmono | hanti
    · exact hmono.injOn ⟨hj1, hjm1⟩ ⟨hj2, hjm2⟩ heq
    · exact hanti.injOn ⟨hj1, hjm1⟩ ⟨hj2, hjm2⟩ heq
  have hfinite : (gtmGtTwoChildren m lam n I).Finite := by
    rw [hdef]
    refine Set.Finite.union ?_ ((Finset.finite_toSet _).biUnion fun _ _ ↦
      (Set.finite_singleton _).insert _)
    split_ifs <;> exact (Set.finite_singleton _).insert _
  have hchild_mem : ∀ J ∈ gtmGtTwoChildren m lam n I,
      J ∈ monotoneBandSet (tracePolyX m lam (n + 1)) ∧
      J ⊆ Set.Icc (min (t m0) (t m1)) (max (t m0) (t m1)) := by
    rw [hdef]; rintro J (hJ_ends | hJ_mid)
    · rcases ht_mono_or_anti with hmono | hanti
      · have hlt01 : t m0 < t m1 := hmono ⟨hm0_1, by omega⟩ ⟨by omega, hm1_m⟩ hm0_lt
        split_ifs at hJ_ends with h01
        · rw [min_eq_left hlt01.le, max_eq_right hlt01.le]
          rcases hJ_ends with rfl | hJ_r
          · refine ⟨(ht_band m0 hm0_1 (by omega)).2.2.2.2.2, Set.Icc_subset_Icc le_rfl ?_⟩
            exact ((hadj m0 hm0_1 (by omega)).1 (hmono ⟨hm0_1, by omega⟩ ⟨by omega, by omega⟩
              (by omega))).1.le.trans
              (hmono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hm1_m⟩ (by omega))
          · rw [Set.mem_singleton_iff.mp hJ_r]
            refine ⟨(ht_band m1 (by omega) hm1_m).2.2.2.2.1, Set.Icc_subset_Icc ?_ le_rfl⟩
            have heq : (m1 - 1) + 1 = m1 := by omega
            have hlt := hmono ⟨by omega, by omega⟩ ⟨by omega, hm1_m⟩ (by omega : m1 - 1 < m1)
            have hu_gt : t (m1 - 1) < u_b m1 := by
              simpa [heq] using
                ((hadj (m1 - 1) (by omega) (by omega)).1 (by simpa [heq] using hlt)).2
            exact (hmono.monotoneOn ⟨hm0_1, by omega⟩ ⟨by omega, by omega⟩ (by omega)).trans
              hu_gt.le
        · exact absurd hlt01 h01
      · have hlt10 : t m1 < t m0 := hanti ⟨hm0_1, by omega⟩ ⟨by omega, hm1_m⟩ hm0_lt
        split_ifs at hJ_ends with h01
        · exact absurd (hlt10.trans h01) (lt_irrefl _)
        · rw [min_eq_right hlt10.le, max_eq_left hlt10.le]
          rcases hJ_ends with rfl | hJ_r
          · refine ⟨(ht_band m1 (by omega) hm1_m).2.2.2.2.2, Set.Icc_subset_Icc le_rfl ?_⟩
            have heq : (m1 - 1) + 1 = m1 := by omega
            have hlt := hanti ⟨by omega, by omega⟩ ⟨by omega, hm1_m⟩ (by omega : m1 - 1 < m1)
            have hv_lt : v_b m1 < t (m1 - 1) := by
              simpa [heq] using
                ((hadj (m1 - 1) (by omega) (by omega)).2 (by simpa [heq] using hlt)).1
            exact hv_lt.le.trans
              (hanti.antitoneOn ⟨hm0_1, by omega⟩ ⟨by omega, by omega⟩ (by omega))
          · rw [Set.mem_singleton_iff.mp hJ_r]
            refine ⟨(ht_band m0 hm0_1 (by omega)).2.2.2.2.1, Set.Icc_subset_Icc ?_ le_rfl⟩
            exact (hanti.antitoneOn ⟨by omega, by omega⟩ ⟨by omega, hm1_m⟩ (by omega)).trans
              ((hadj m0 hm0_1 (by omega)).2
                (hanti ⟨hm0_1, by omega⟩ ⟨by omega, by omega⟩ (by omega))).2.le
    · obtain ⟨j, hj_mem, hJ_pair⟩ := Set.mem_iUnion₂.mp hJ_mid
      rw [Finset.mem_Ioo] at hj_mem
      have hj1 : 1 ≤ j := by omega
      have hjm : j ≤ m - 1 := by omega
      have heq_prev : (j - 1) + 1 = j := by omega
      rcases ht_mono_or_anti with hmono | hanti
      · have hlt01 : t m0 < t m1 := hmono ⟨hm0_1, by omega⟩ ⟨by omega, hm1_m⟩ hm0_lt
        rw [min_eq_left hlt01.le, max_eq_right hlt01.le]
        have hlt_prev := hmono ⟨by omega, by omega⟩ ⟨hj1, hjm⟩ (by omega : j - 1 < j)
        have hlt_next := hmono ⟨hj1, hjm⟩ ⟨by omega, by omega⟩ (by omega : j < j + 1)
        rcases hJ_pair with rfl | hJ_r
        · refine ⟨(ht_band j hj1 hjm).2.2.2.2.1,
            Set.Icc_subset_Icc ?_ (hmono.monotoneOn ⟨hj1, hjm⟩ ⟨by omega, hm1_m⟩ (by omega))⟩
          have hu_gt : t (j - 1) < u_b j := by
            simpa [heq_prev] using
              ((hadj (j - 1) (by omega) (by omega)).1 (by simpa [heq_prev] using hlt_prev)).2
          exact (hmono.monotoneOn ⟨hm0_1, by omega⟩ ⟨by omega, by omega⟩ (by omega)).trans hu_gt.le
        · rw [Set.mem_singleton_iff.mp hJ_r]
          refine ⟨(ht_band j hj1 hjm).2.2.2.2.2,
            Set.Icc_subset_Icc (hmono.monotoneOn ⟨hm0_1, by omega⟩ ⟨hj1, hjm⟩ (by omega)) ?_⟩
          exact ((hadj j hj1 (by omega)).1 hlt_next).1.le.trans
            (hmono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hm1_m⟩ (by omega))
      · have hlt10 : t m1 < t m0 := hanti ⟨hm0_1, by omega⟩ ⟨by omega, hm1_m⟩ hm0_lt
        rw [min_eq_right hlt10.le, max_eq_left hlt10.le]
        have hlt_prev := hanti ⟨by omega, by omega⟩ ⟨hj1, hjm⟩ (by omega : j - 1 < j)
        have hlt_next := hanti ⟨hj1, hjm⟩ ⟨by omega, by omega⟩ (by omega : j < j + 1)
        rcases hJ_pair with rfl | hJ_r
        · refine ⟨(ht_band j hj1 hjm).2.2.2.2.1,
            Set.Icc_subset_Icc ?_ (hanti.antitoneOn ⟨hm0_1, by omega⟩ ⟨hj1, hjm⟩ (by omega))⟩
          exact (hanti.antitoneOn ⟨by omega, by omega⟩ ⟨by omega, hm1_m⟩ (by omega)).trans
            ((hadj j hj1 (by omega)).2 hlt_next).2.le
        · rw [Set.mem_singleton_iff.mp hJ_r]
          refine ⟨(ht_band j hj1 hjm).2.2.2.2.2,
            Set.Icc_subset_Icc (hanti.antitoneOn ⟨hj1, hjm⟩ ⟨by omega, hm1_m⟩ (by omega)) ?_⟩
          have hv_lt : v_b j < t (j - 1) := by
            simpa [heq_prev] using
              ((hadj (j - 1) (by omega) (by omega)).2 (by simpa [heq_prev] using hlt_prev)).1
          exact hv_lt.le.trans (hanti.antitoneOn ⟨hm0_1, by omega⟩ ⟨by omega, by omega⟩ (by omega))
  let mkBand : ℕ × Bool → Set ℝ := fun p ↦
    if p.2 then Set.Icc (t p.1) (v_b p.1) else Set.Icc (u_b p.1) (t p.1)
  have ht_val2 : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → (tracePolyX m lam (n + 1)).eval (t j) = 2 := by
    intro j hj1 hjm
    have hd0 : (chebD m).eval (traceX m lam (t j) n) = 0 := by
      rw [(ht_band j hj1 hjm).2.1]; exact chebD_eval_two_mul_cos_pi_div hj1 (by omega)
    rw [← traceX_def, traceX_succ m lam (t j) hn, hd0]; ring
  have hmk_inj_of : ∀ S : Finset (ℕ × Bool),
      (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ m - 1) → Set.InjOn mkBand (S : Set (ℕ × Bool)) := by
    intro S hS p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hp1_1, hp1_m⟩ := hS p₁ hp₁; obtain ⟨hp2_1, hp2_m⟩ := hS p₂ hp₂
    set i₁ := p₁.1; set i₂ := p₂.1
    have ht_eq : t i₁ = t i₂ ∧ p₁.2 = p₂.2 := by
      cases hb1 : p₁.2 <;> cases hb2 : p₂.2
      · have heq' : Set.Icc (u_b i₁) (t i₁) = Set.Icc (u_b i₂) (t i₂) := by
          simpa [mkBand, hb1, hb2] using heq
        exact ⟨((Set.Icc_eq_Icc_iff (ht_band i₁ hp1_1 hp1_m).2.2.1.le).mp heq').2, rfl⟩
      · exfalso
        have heq' : Set.Icc (u_b i₁) (t i₁) = Set.Icc (t i₂) (v_b i₂) := by
          simpa [mkBand, hb1, hb2] using heq
        have hv_eq : t i₁ = v_b i₂ :=
          ((Set.Icc_eq_Icc_iff (ht_band i₁ hp1_1 hp1_m).2.2.1.le).mp heq').2
        obtain ⟨w1, w2, _, hIcc_eq, _, hcases⟩ :=
          mem_monotoneBandSet_iff_strict.mp (ht_band i₂ hp2_1 hp2_m).2.2.2.2.2
        obtain ⟨rfl, rfl⟩ := (Set.Icc_eq_Icc_iff (ht_band i₂ hp2_1 hp2_m).2.2.2.1.le).mp hIcc_eq
        have hp_t2 := ht_val2 i₂ hp2_1 hp2_m
        have hp_v2 : (tracePolyX m lam (n + 1)).eval (v_b i₂) = -2 := by
          rcases hcases with ⟨ht2, hv2, _⟩ | ⟨_, hv2, _⟩ <;> linarith
        have := ht_val2 i₁ hp1_1 hp1_m; rw [hv_eq] at this; linarith
      · exfalso
        have heq' : Set.Icc (t i₁) (v_b i₁) = Set.Icc (u_b i₂) (t i₂) := by
          simpa [mkBand, hb1, hb2] using heq
        have hu_eq : t i₁ = u_b i₂ :=
          ((Set.Icc_eq_Icc_iff (ht_band i₁ hp1_1 hp1_m).2.2.2.1.le).mp heq').1
        obtain ⟨w1, w2, _, hIcc_eq, _, hcases⟩ :=
          mem_monotoneBandSet_iff_strict.mp (ht_band i₂ hp2_1 hp2_m).2.2.2.2.1
        obtain ⟨rfl, rfl⟩ := (Set.Icc_eq_Icc_iff (ht_band i₂ hp2_1 hp2_m).2.2.1.le).mp hIcc_eq
        have hp_t2 := ht_val2 i₂ hp2_1 hp2_m
        have hp_u2 : (tracePolyX m lam (n + 1)).eval (u_b i₂) = -2 := by
          rcases hcases with ⟨hu2, _, _⟩ | ⟨hu2, ht2, _⟩ <;> linarith
        have := ht_val2 i₁ hp1_1 hp1_m; rw [hu_eq] at this; linarith
      · have heq' : Set.Icc (t i₁) (v_b i₁) = Set.Icc (t i₂) (v_b i₂) := by
          simpa [mkBand, hb1, hb2] using heq
        exact ⟨((Set.Icc_eq_Icc_iff (ht_band i₁ hp1_1 hp1_m).2.2.2.1.le).mp heq').1, rfl⟩
    exact Prod.ext (ht_inj hp1_1 hp1_m hp2_1 hp2_m ht_eq.1) ht_eq.2
  have hcard : (gtmGtTwoChildren m lam n I).ncard = gtmLambda m := by
    let midIdx : Finset (ℕ × Bool) := (Finset.Ioo m0 m1).biUnion fun j ↦ {(j, false), (j, true)}
    have hmid_card : midIdx.card = 2 * (m1 - m0 - 1) := by
      have hbi_disj : ((Finset.Ioo m0 m1 : Finset ℕ) : Set ℕ).PairwiseDisjoint
          fun j ↦ ({(j, false), (j, true)} : Finset (ℕ × Bool)) := by
        intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> simp at h <;> omega
      rw [Finset.card_biUnion hbi_disj, Finset.sum_congr rfl fun _ _ ↦ Finset.card_pair (by simp),
        Finset.sum_const, Nat.card_Ioo, smul_eq_mul]; omega
    let endIdx : Finset (ℕ × Bool) :=
      if t m0 < t m1 then {(m0, true), (m1, false)} else {(m1, true), (m0, false)}
    let idxSet : Finset (ℕ × Bool) := endIdx ∪ midIdx
    have hend_card : endIdx.card = 2 := by
      dsimp only [endIdx]; split_ifs <;> exact Finset.card_pair (by simp)
    have hdisj : Disjoint endIdx midIdx := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [midIdx, Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_insert,
        Finset.mem_singleton] at hp2
      obtain ⟨j, ⟨hj0, hj1⟩, hjp⟩ := hp2
      dsimp only [endIdx] at hp1; split_ifs at hp1 <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 <;>
        rcases hp1 with rfl | rfl <;> rcases hjp with h | h <;> simp at h <;> omega
    have hidx_card : idxSet.card = gtmLambda m := by
      rw [Finset.card_union_of_disjoint hdisj, hend_card, hmid_card, ← hcount_eq]; omega
    have hmk_inj : Set.InjOn mkBand (idxSet : Set (ℕ × Bool)) :=
      hmk_inj_of idxSet fun p hp ↦ by
        simp only [idxSet, midIdx, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ioo,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hp1 | ⟨j, ⟨hj0, hj1⟩, hjp⟩
        · dsimp only [endIdx] at hp1; split_ifs at hp1 <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 <;>
            rcases hp1 with rfl | rfl <;> dsimp only <;> omega
        · rcases hjp with rfl | rfl <;> exact ⟨by omega, by omega⟩
    have himg : gtmGtTwoChildren m lam n I = (idxSet.image mkBand : Set (Set ℝ)) := by
      rw [hdef]; dsimp only
      have hend_img :
          (if t m0 < t m1 then ({Set.Icc (t m0) (v_b m0), Set.Icc (u_b m1) (t m1)} : Set (Set ℝ))
           else {Set.Icc (t m1) (v_b m1), Set.Icc (u_b m0) (t m0)}) =
            (endIdx.image mkBand : Set (Set ℝ)) := by
        dsimp only [endIdx]
        split_ifs <;>
          (simp only [Finset.coe_insert, Finset.coe_singleton, Finset.image_insert,
            Finset.image_singleton, mkBand, ite_true]; rfl)
      rw [hend_img, Finset.image_union, Finset.coe_union]
      congr 1; ext J
      simp only [midIdx, Finset.coe_image, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_Ioo,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_iUnion, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_prop, mkBand]
      constructor
      · rintro ⟨j, hj, rfl | rfl⟩
        · exact ⟨(j, false), ⟨j, hj, Or.inl rfl⟩, rfl⟩
        · exact ⟨(j, true), ⟨j, hj, Or.inr rfl⟩, rfl⟩
      · rintro ⟨p, ⟨j, hj, rfl | rfl⟩, rfl⟩
        · exact ⟨j, hj, Or.inl rfl⟩
        · exact ⟨j, hj, Or.inr rfl⟩
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hmk_inj, hidx_card]
  have hnonempty : (gtmGtTwoChildren m lam n I).Nonempty :=
    (Set.ncard_pos hfinite).mp
      (by rw [hcard]; exact zero_lt_two.trans_le (two_le_gtmLambda (by omega)))
  have hmem_I0 : t m0 ∈ I := (ht_band m0 hm0_1 (by omega)).1
  have hmem_I1 : t m1 ∈ I := (ht_band m1 (by omega) hm1_m).1
  have hcos_m0 := gtTwo_cos_bounds hm le_rfl hm0_lt.le
  have hcos_m1 := gtTwo_cos_bounds hm hm0_lt.le le_rfl
  rw [← (ht_band m0 hm0_1 (by omega)).2.1] at hcos_m0
  rw [← (ht_band m1 (by omega) hm1_m).2.1] at hcos_m1
  obtain ⟨u, v, huv, hI_eq, _, hcases⟩ := mem_monotoneBandSet_iff_strict.mp hI
  refine ⟨hfinite, hnonempty, hcard, fun J hJ ↦ ?_⟩
  obtain ⟨hJ_band, hJ_sub⟩ := hchild_mem J hJ
  have hJ_sub_I : J ⊆ I := fun s hsJ ↦ by
    have hs_mid := hJ_sub hsJ
    have hmin_mem : min (t m0) (t m1) ∈ I := by
      rcases min_choice (t m0) (t m1) with h | h <;> rw [h] <;> assumption
    have hmax_mem : max (t m0) (t m1) ∈ I := by
      rcases max_choice (t m0) (t m1) with h | h <;> rw [h] <;> assumption
    rw [hI_eq] at hmin_mem hmax_mem ⊢
    exact ⟨hmin_mem.1.trans hs_mid.1, hs_mid.2.trans hmax_mem.2⟩
  refine ⟨hJ_band, hJ_sub_I, fun s hsJ ↦ ?_⟩
  have hs_mid := hJ_sub hsJ; have hsI := hJ_sub_I hsJ
  rw [hI_eq] at hmem_I0 hmem_I1 hsI
  rcases le_total (t m0) (t m1) with h01 | h10
  · rw [min_eq_left h01, max_eq_right h01] at hs_mid
    rcases hcases with ⟨_, _, hmono⟩ | ⟨_, _, hanti⟩
    · exact ⟨hcos_m0.1.trans (hmono.monotoneOn hmem_I0 hsI hs_mid.1),
        (hmono.monotoneOn hsI hmem_I1 hs_mid.2).trans hcos_m1.2⟩
    · exact ⟨hcos_m1.1.trans (hanti.antitoneOn hsI hmem_I1 hs_mid.2),
        (hanti.antitoneOn hmem_I0 hsI hs_mid.1).trans hcos_m0.2⟩
  · rw [min_eq_right h10, max_eq_left h10] at hs_mid
    rcases hcases with ⟨_, _, hmono⟩ | ⟨_, _, hanti⟩
    · exact ⟨hcos_m1.1.trans (hmono.monotoneOn hmem_I1 hsI hs_mid.1),
        (hmono.monotoneOn hsI hmem_I0 hs_mid.2).trans hcos_m0.2⟩
    · exact ⟨hcos_m0.1.trans (hanti.antitoneOn hsI hmem_I0 hs_mid.2),
        (hanti.antitoneOn hmem_I1 hsI hs_mid.1).trans hcos_m1.2⟩

/-- Separating nested structure $(\mathscr{G}_n)_{n \ge 1}$ constructed in Section 3 for $m > 2$. -/
def gtmGtTwoSNS (m : ℕ) (lam : ℝ) : ℕ → Set (Set ℝ)
  | 0 => ∅
  | 1 =>
    if hm : 1 ≤ m then {Classical.choose (gtm_monotoneBandSet_properties hm lam 1).2.1}
    else ∅
  | n + 2 => ⋃ I ∈ gtmGtTwoSNS m lam (n + 1), gtmGtTwoChildren m lam (n + 1) I

private lemma gtmGtTwoSNS_properties {m : ℕ} (hm : 2 < m) (lam : ℝ) :
    IsSeparatingNestedStructure (gtmGtTwoSNS m lam) ∧
    (gtmGtTwoSNS m lam 1).ncard = 1 ∧
    (∀ n : ℕ, 1 ≤ n → ∀ I ∈ gtmGtTwoSNS m lam n,
      {J ∈ gtmGtTwoSNS m lam (n + 1) | J ⊆ I}.ncard = gtmLambda m) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ I ∈ gtmGtTwoSNS m lam n,
      I ∈ monotoneBandSet (tracePolyX m lam n)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ J ∈ gtmGtTwoSNS m lam n, ∀ t ∈ J,
      traceX m lam t (n - 1) ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) ∧
      |traceY m lam t n - 2| ≤ 16) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hSNS, hcard1, hbranch, hsub_band⟩ := monotoneBand_sns_properties hm1 lam 0 (gtmLambda m)
    (gtmGtTwoSNS m lam) (gtmGtTwoChildren m lam)
    ⟨_, by rw [gtmGtTwoSNS, dite_eq_left hm1],
      Classical.choose_spec (gtm_monotoneBandSet_properties hm1 lam 1).2.1⟩
    (fun k ↦ by rw [gtmGtTwoSNS])
    (fun n hn I hI ↦ by
      obtain ⟨hf, hne, hc, hch⟩ := gtmGtTwoChildren_spec hm lam hn hI
      exact ⟨hf, hne, hc, fun J hJ ↦ ⟨(hch J hJ).1, (hch J hJ).2.1⟩⟩)
  refine ⟨hSNS, hcard1, hbranch, hsub_band, fun n hn J hJ t htJ ↦ ?_⟩
  have heq : (n - 1) + 1 = n := by omega
  have heq2 : (n - 2) + 2 = n := by omega
  have hJ' : J ∈ gtmGtTwoSNS m lam ((n - 2) + 2) := by rwa [heq2]
  rw [gtmGtTwoSNS] at hJ'; obtain ⟨I, hI, hJI⟩ := Set.mem_iUnion₂.mp hJ'
  have heq1 : (n - 2) + 1 = n - 1 := by omega
  rw [heq1] at hI hJI
  obtain ⟨hJ_band, _, hxn_in⟩ :=
    (gtmGtTwoChildren_spec hm lam (by omega) (hsub_band (n - 1) (by omega) I hI)).2.2.2 J hJI
  have hxn := hxn_in t htJ
  simp only [Nat.add_zero] at hxn
  refine ⟨hxn, ?_⟩
  have hs2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hxn_2 : traceX m lam t (n - 1) ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith [hxn.1], by linarith [hxn.2]⟩
  have hxnp1_abs : |traceX m lam t n| ≤ 2 := by
    have hmem : (tracePolyX m lam n).eval t ∈ (fun s ↦ (tracePolyX m lam n).eval s) '' J :=
      ⟨t, htJ, rfl⟩
    have hJ_band_n : J ∈ monotoneBandSet (tracePolyX m lam n) := by rwa [← heq]
    rw [hJ_band_n.2.2] at hmem; exact abs_le.mpr hmem
  have hdm_prod : |(chebD m).eval (traceX m lam t (n - 1)) ^ 2 *
      (traceY m lam t (n - 1) - 2)| ≤ 4 := by
    have hrec := traceX_succ m lam t (by omega : 1 ≤ n - 1); rw [heq] at hrec
    have hsub2 : (chebD m).eval (traceX m lam t (n - 1)) ^ 2 *
        (traceY m lam t (n - 1) - 2) = traceX m lam t n - 2 := by linarith
    rw [hsub2, abs_le]
    exact ⟨by linarith [(abs_le.mp hxnp1_abs).1], by linarith [(abs_le.mp hxnp1_abs).2]⟩
  have hsq_le : (chebD (2 * m)).eval (traceX m lam t (n - 1)) ^ 2 ≤
      4 * (chebD m).eval (traceX m lam t (n - 1)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_chebD_two_mul_eval_le m hxn_2) 2
    rw [sq_abs, mul_pow, sq_abs] at h1; linarith
  have hy_rec := traceY_succ m lam t (by omega : 1 ≤ n - 1); rw [heq] at hy_rec
  have hy_sub : traceY m lam t n - 2 =
      (chebD (2 * m)).eval (traceX m lam t (n - 1)) ^ 2 * (traceY m lam t (n - 1) - 2) := by
    linarith
  rw [hy_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hdm_prod
  linarith [mul_le_mul_of_nonneg_right hsq_le (abs_nonneg (traceY m lam t (n - 1) - 2))]

private lemma deriv_traceX_traceY_succ (m : ℕ) (lam t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.derivative (tracePolyX m lam (k + 1))).eval t =
      2 * (chebD m).eval (traceX m lam t k) *
        (Polynomial.derivative (chebD m)).eval (traceX m lam t k) *
        (traceY m lam t k - 2) * (Polynomial.derivative (tracePolyX m lam k)).eval t +
      (chebD m).eval (traceX m lam t k) ^ 2 *
        (Polynomial.derivative (tracePolyY m lam k)).eval t ∧
    (Polynomial.derivative (tracePolyY m lam (k + 1))).eval t =
      2 * (chebD (2 * m)).eval (traceX m lam t k) *
        (Polynomial.derivative (chebD (2 * m))).eval (traceX m lam t k) *
        (traceY m lam t k - 2) * (Polynomial.derivative (tracePolyX m lam k)).eval t +
      (chebD (2 * m)).eval (traceX m lam t k) ^ 2 *
        (Polynomial.derivative (tracePolyY m lam k)).eval t := by
  refine ⟨?_, ?_⟩
  · rw [tracePolyX_succ m lam hk]
    simp only [Polynomial.derivative_add, Polynomial.derivative_ofNat, add_zero,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      Polynomial.derivative_sub, sub_zero, Polynomial.derivative_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_comp, ← traceX_def, ← traceY_def]; ring
  · rw [tracePolyY_succ m lam hk]
    simp only [Polynomial.derivative_add, Polynomial.derivative_ofNat, add_zero,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      Polynomial.derivative_sub, sub_zero, Polynomial.derivative_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_comp, ← traceX_def, ← traceY_def]; ring

private lemma gtTwo_deriv_step_bounds (m : ℕ) (lam t : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hx : traceX m lam t k ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2))
    (hy : |traceY m lam t k - 2| ≤ 16) :
    |(Polynomial.derivative (tracePolyX m lam (k + 1))).eval t| ≤
      64 * (m : ℝ) * |(Polynomial.derivative (tracePolyX m lam k)).eval t| +
        2 * |(Polynomial.derivative (tracePolyY m lam k)).eval t| ∧
    |(Polynomial.derivative (tracePolyY m lam (k + 1))).eval t| ≤
      128 * (m : ℝ) * |(Polynomial.derivative (tracePolyX m lam k)).eval t| +
        2 * |(Polynomial.derivative (tracePolyY m lam k)).eval t| := by
  obtain ⟨hdx, hdy⟩ := deriv_traceX_traceY_succ m lam t hk
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h_one : ∀ q : ℕ,
      |2 * (chebD q).eval (traceX m lam t k) *
        (Polynomial.derivative (chebD q)).eval (traceX m lam t k) *
        (traceY m lam t k - 2) * (Polynomial.derivative (tracePolyX m lam k)).eval t +
      (chebD q).eval (traceX m lam t k) ^ 2 *
        (Polynomial.derivative (tracePolyY m lam k)).eval t| ≤
      64 * (q : ℝ) * |(Polynomial.derivative (tracePolyX m lam k)).eval t| +
        2 * |(Polynomial.derivative (tracePolyY m lam k)).eval t| := fun q ↦ by
    have hdq := abs_chebD_eval_le_sqrt_two q hx
    have hddq := abs_chebD_derivative_eval_le q hx
    have hsq : |(chebD q).eval (traceX m lam t k) ^ 2| ≤ 2 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hdq 2).trans (by nlinarith)
    have hprod : |(chebD q).eval (traceX m lam t k)| *
        |(Polynomial.derivative (chebD q)).eval (traceX m lam t k)| ≤ 2 * (q : ℝ) :=
      (mul_le_mul hdq hddq (abs_nonneg _) (Real.sqrt_nonneg 2)).trans (by nlinarith)
    have hc : 2 * |(chebD q).eval (traceX m lam t k)| *
        |(Polynomial.derivative (chebD q)).eval (traceX m lam t k)| *
        |traceY m lam t k - 2| ≤ 64 * (q : ℝ) := by
      nlinarith [abs_nonneg (traceY m lam t k - 2), Nat.cast_nonneg (α := ℝ) q]
    calc _ ≤ |2 * (chebD q).eval (traceX m lam t k) *
              (Polynomial.derivative (chebD q)).eval (traceX m lam t k) *
              (traceY m lam t k - 2) * (Polynomial.derivative (tracePolyX m lam k)).eval t| +
            |(chebD q).eval (traceX m lam t k) ^ 2 *
              (Polynomial.derivative (tracePolyY m lam k)).eval t| := abs_add_le _ _
      _ = 2 * |(chebD q).eval (traceX m lam t k)| *
            |(Polynomial.derivative (chebD q)).eval (traceX m lam t k)| *
            |traceY m lam t k - 2| * |(Polynomial.derivative (tracePolyX m lam k)).eval t| +
          |(chebD q).eval (traceX m lam t k) ^ 2| *
            |(Polynomial.derivative (tracePolyY m lam k)).eval t| := by
          simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 64 * (q : ℝ) * |(Polynomial.derivative (tracePolyX m lam k)).eval t| +
            2 * |(Polynomial.derivative (tracePolyY m lam k)).eval t| := by gcongr
  refine ⟨hdx ▸ h_one m, ?_⟩
  rw [hdy]; have h2m := h_one (2 * m); rw [Nat.cast_mul, Nat.cast_ofNat] at h2m; linarith

private lemma exists_gtTwo_diam_lower_bound {m : ℕ} (hm : 2 < m) (lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ J ∈ gtmGtTwoSNS m lam n,
      C * (gtmGamma m)⁻¹ ^ n ≤ Metric.diam J := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hSNS, _, _, hsub_band, hinterior⟩ := gtmGtTwoSNS_properties hm lam
  let γ := gtmGamma m
  have hγ_pos : 0 < γ := zero_lt_one.trans (one_lt_gtmGamma (by omega))
  have hγ_gt_64m : 64 * (m : ℝ) < γ := by
    change 64 * (m : ℝ) < gtmGamma m; rw [gtmGamma_of_gt_two hm]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hs : 32 * (m : ℝ) < Real.sqrt (1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2) :=
      (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let β : ℝ := (γ - 64 * (m : ℝ)) / (128 * (m : ℝ))
  have hβ_pos : 0 < β := div_pos (by linarith) (by positivity)
  have hβ_eq1 : 64 * (m : ℝ) + 128 * (m : ℝ) * β = γ := by
    dsimp only [β]; field_simp [hm_pos.ne']; ring
  have hβ_eq2 : 2 + 2 * β = β * γ := by
    have hquad : γ ^ 2 - (64 * (m : ℝ) + 2) * γ - 128 * (m : ℝ) = 0 := gtmGamma_gt_two_quad hm
    dsimp only [β]; field_simp [hm_pos.ne']; linear_combination -hquad
  refine exists_diam_lower_bound_of_lyapunov lam 0 hSNS
    (by rw [gtmGtTwoSNS, dite_eq_left hm1]) hsub_band hγ_pos hβ_pos
    (fun k t ↦ |(Polynomial.derivative (tracePolyY m lam k)).eval t|)
    (fun _ _ ↦ abs_nonneg _)
    (continuous_abs.comp (Polynomial.derivative (tracePolyY m lam 2)).continuous)
    fun n hn3 r hr J hJ t htJ ↦ ?_
  have heq_r : (2 + r) + (n - (2 + r)) = n := by omega
  have heq_r1 : (2 + (r + 1)) + (n - (2 + (r + 1))) = n := by omega
  have hJ_r : J ∈ gtmGtTwoSNS m lam ((2 + r) + (n - (2 + r))) := by rwa [heq_r]
  have hJ_r1 : J ∈ gtmGtTwoSNS m lam ((2 + (r + 1)) + (n - (2 + (r + 1)))) := by rwa [heq_r1]
  obtain ⟨Ik, hIk, hJIk⟩ := nested_ancestor_exists hSNS (by omega : 1 ≤ 2 + r) (n - (2 + r)) hJ_r
  obtain ⟨Ik1, hIk1, hJIk1⟩ :=
    nested_ancestor_exists hSNS (by omega : 1 ≤ 2 + (r + 1)) (n - (2 + (r + 1))) hJ_r1
  have hy_in := (hinterior (2 + r) (by omega) Ik hIk t (hJIk htJ)).2
  have hx_in := (hinterior (2 + (r + 1)) (by omega) Ik1 hIk1 t (hJIk1 htJ)).1
  have heq_sub : 2 + (r + 1) - 1 = 2 + r := by omega
  rw [heq_sub] at hx_in
  obtain ⟨hdx_step, hdy_step⟩ := gtTwo_deriv_step_bounds m lam t (by omega : 1 ≤ 2 + r) hx_in hy_in
  have heq2 : (2 + r) + 1 = 2 + (r + 1) := by omega
  rw [heq2] at hdx_step hdy_step
  simp only [Nat.add_zero]
  calc |(Polynomial.derivative (tracePolyX m lam (2 + (r + 1)))).eval t| +
          β * |(Polynomial.derivative (tracePolyY m lam (2 + (r + 1)))).eval t|
      ≤ (64 * (m : ℝ) * |(Polynomial.derivative (tracePolyX m lam (2 + r))).eval t| +
          2 * |(Polynomial.derivative (tracePolyY m lam (2 + r))).eval t|) +
        β * (128 * (m : ℝ) * |(Polynomial.derivative (tracePolyX m lam (2 + r))).eval t| +
          2 * |(Polynomial.derivative (tracePolyY m lam (2 + r))).eval t|) :=
        add_le_add hdx_step (mul_le_mul_of_nonneg_left hdy_step hβ_pos.le)
    _ = γ * (|(Polynomial.derivative (tracePolyX m lam (2 + r))).eval t| +
          β * |(Polynomial.derivative (tracePolyY m lam (2 + r))).eval t|) := by
        calc _ = (64 * (m : ℝ) + 128 * (m : ℝ) * β) *
                  |(Polynomial.derivative (tracePolyX m lam (2 + r))).eval t| +
                (2 + 2 * β) * |(Polynomial.derivative (tracePolyY m lam (2 + r))).eval t| := by ring
          _ = _ := by rw [hβ_eq1, hβ_eq2]; ring

/-- **Section 3 Hausdorff dimension lower bound ($m > 2$)**: for any integer $m > 2$ and
$\lambda \in \mathbb{R}$, the limit set of `gtmGtTwoSNS m lam` lies in $\sigma(H_{m,\lambda})$
and has Hausdorff dimension at least $\log \Lambda_m / \log \gamma_m$. -/
theorem gtm_dimH_lower_bound_of_gt_two {m : ℕ} (hm : 2 < m) (lam : ℝ) :
    snsLimitSet (gtmGtTwoSNS m lam) ⊆ spectrum ℝ (gtmHamiltonian m lam) ∧
    ENNReal.ofReal (Real.log (gtmLambda m) / Real.log (gtmGamma m)) ≤
      dimH (snsLimitSet (gtmGtTwoSNS m lam)) := by
  obtain ⟨hSNS, hcard1, hbranch, hsub_band, _⟩ := gtmGtTwoSNS_properties hm lam
  obtain ⟨C, hC_pos, hlen⟩ := exists_gtTwo_diam_lower_bound hm lam
  refine ⟨snsLimitSet_subset_spectrum_of_subset_sigmaSet (by omega) lam fun n hn I hI ↦ ?_, ?_⟩
  · refine ⟨n, le_rfl, ?_⟩
    rw [← (gtm_monotoneBandSet_properties (by omega) lam n).2.2.2]
    exact Set.subset_sUnion_of_mem (hsub_band n hn I hI)
  · exact sns_dimH_lower_bound_of_uniform_branching hSNS hcard1
      (one_le_two.trans (two_le_gtmLambda (by omega))) hbranch
      (one_lt_gtmGamma (by omega)) hC_pos hlen

end Papers.arxiv_2202_08592
