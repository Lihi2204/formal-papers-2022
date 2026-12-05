module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Conte, Liangwen Liao, Chengfa Wu,
   "Equivalence of two canonical lists of elliptic functions", arXiv:2208.04470,
   https://arxiv.org/abs/2208.04470. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04470.CanonicalSchwarzianLists
import PaperLib.Analysis.Complex.SchwarzianZero
import PaperLib.Analysis.Nevanlinna.Schwarzian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Homographic Equivalence of the Two Canonical Lists of Autonomous Schwarzian Equations

This module formalizes the paper's main equivalence theorem (`main.tex:205-230, 273-295`):
the six autonomous Schwarzian differential equations in the second canonical list
 (Equation (8), `main.tex:295-326`) and the six balanced rational autonomous
Schwarzian differential equations in Ishizaki's first canonical list
(Equation (3), `main.tex:205-230`) are in explicit one-to-one correspondence under non-degenerate
homographic transformations $u \mapsto \frac{a u + b}{c u + d}$, including the Liao–Wu Theorem 5
and Theorem 6 elliptic solutions (`thm5Solution` and `thm6Solution`), together with a general
non-vacuity witness for Type 1 and the converse classification for Type 6 (`main.tex:267-270`).

## Main declarations

* `Papers.arxiv_2208_04470.eqList6_of_weierstrassP_homography`,
  `Papers.arxiv_2208_04470.exists_eqList6_of_weierstrassP_homography`: Type 1 ($\wp$, $k = 1$)
  homographic equivalence mapping Equation (8)$_1$ to Ishizaki's first canonical equation (3)$_1$
  (`ishizakiCanonicalRHS1`) with four pairwise distinct finite poles, and a general existence /
  non-vacuity theorem showing such parameters and regular points exist for every period pair $L$
  and shift $z_0$.
* `Papers.arxiv_2208_04470.eqList6_of_thm5Solution`,
  `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_thm5Solution`: Type 2 ($\wp'$, $k = 3$)
  homographic equivalence mapping Equation (8)$_2$ via the Liao–Wu Theorem 5 solution
  $U(z) = -\frac{2 c^3}{27 \wp'(z - z_0)}$ (`main.tex:282`, Eq. (6)) to Ishizaki's second
  canonical equation (3)$_2$ (`ishizakiCanonicalRHS2`) with poles $(0, 1, -1)$.
* `Papers.arxiv_2208_04470.eqList6_of_thm6Solution`,
  `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_thm6Solution`: Type 3 ($\wp^2$, $k = 2$)
  homographic equivalence mapping repaired Equation (8)$_3$ via the Liao–Wu Theorem 6 solution
  $U(z) = 1 + \frac{c^4}{32(\wp^2(z - z_0) - c^4 / 64)}$ (`main.tex:284`, Eq. (7)) to Ishizaki's
  third canonical equation (3)$_3$ (`ishizakiCanonicalRHS3`) with poles $(0, 1, -1)$.
* `Papers.arxiv_2208_04470.eqList6_of_weierstrassP_cube_homography`: Type 4 ($\wp^3$, $k = 3$)
  homographic equivalence mapping Equation (8)$_4$ via $U(z) = \frac{g_3}{8 \wp^3(z - z_0) - g_3}$
  to Ishizaki's fourth canonical equation (3)$_4$ (`ishizakiCanonicalRHS4`) with poles
  $(1, -1, 0)$ of multiplicities $(3, 2, 1)$.
* `Papers.arxiv_2208_04470.eqList6_of_divSinh`: Type 5 ($a / \sinh(a z)$, $k = 1$) equivalence
  between repaired Equation (8)$_5$ and Ishizaki's fifth canonical equation (3)$_5$
  (`ishizakiCanonicalRHS5`) with poles $(i a, -i a)$.
* `Papers.arxiv_2208_04470.eqList6_of_homography_exp`,
  `Papers.arxiv_2208_04470.exists_homography_exp_of_schwarzian_eq_const`: Type 6 ($e^{a z}$,
  $k = 1$) equivalence between Equation (8)$_6$ and Ishizaki's sixth canonical equation (3)$_6$
  (`ishizakiCanonicalRHS6`), together with the converse classification showing that every
  holomorphic solution of $\{u; z\} = -a^2 / 2$ with nonvanishing derivative on an open connected
  domain is a non-degenerate homographic transform of $e^{a z}$.
-/

public section

namespace Papers.arxiv_2208_04470

open Filter Topology
open scoped PeriodPair

/-- **Type 1 ($\wp$) homographic equivalence (`main.tex:210-211, 289, 299`)**: under the inversion
homography $U(w) = \frac{1}{\wp(w - z_0) - u_0}$ (where $u_0$ avoids the three half-period values
$e_1, e_2, e_3$), Equation (8)$_1$ transforms into Ishizaki's first canonical equation (3)$_1$
(`ishizakiCanonicalRHS1`) with four pairwise distinct finite poles
$\tau_1 = 0, \tau_2 = (e_1 - u_0)^{-1}, \tau_3 = (e_2 - u_0)^{-1}, \tau_4 = (e_3 - u_0)^{-1}$. -/
theorem eqList6_of_weierstrassP_homography (L : PeriodPair) (z₀ u₀ s₁ s₂ s₃ s₄ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdz : ℘'[L] (z - z₀) ≠ 0)
    (hu : ℘[L] (z - z₀) - u₀ ≠ 0)
    (he₁ : ℘[L] (L.ω₁ / 2) - u₀ ≠ 0)
    (he₂ : ℘[L] (L.ω₂ / 2) - u₀ ≠ 0)
    (he₃ : ℘[L] ((L.ω₁ + L.ω₂) / 2) - u₀ ≠ 0)
    (hs₁ : s₁ - u₀ ≠ 0) (hs₂ : s₂ - u₀ ≠ 0) (hs₃ : s₃ - u₀ ≠ 0) (hs₄ : s₄ - u₀ ≠ 0)
    (hnum : ∀ u : ℂ, (4 * u ^ 2 + L.g₂) ^ 2 + 32 * L.g₃ * u =
      16 * (u - s₁) * (u - s₂) * (u - s₃) * (u - s₄)) :
    let e₁ := ℘[L] (L.ω₁ / 2)
    let e₂ := ℘[L] (L.ω₂ / 2)
    let e₃ := ℘[L] ((L.ω₁ + L.ω₂) / 2)
    let τ₂ := (e₁ - u₀)⁻¹
    let τ₃ := (e₂ - u₀)⁻¹
    let τ₄ := (e₃ - u₀)⁻¹
    let σ₁ := (s₁ - u₀)⁻¹
    let σ₂ := (s₂ - u₀)⁻¹
    let σ₃ := (s₃ - u₀)⁻¹
    let σ₄ := (s₄ - u₀)⁻¹
    let c := (3 / 2 : ℂ) * ((s₁ - u₀) * (s₂ - u₀) * (s₃ - u₀) * (s₄ - u₀)) /
      ((e₁ - u₀) * (e₂ - u₀) * (e₃ - u₀))
    (0 : ℂ) ≠ τ₂ ∧ (0 : ℂ) ≠ τ₃ ∧ (0 : ℂ) ≠ τ₄ ∧
    τ₂ ≠ τ₃ ∧ τ₃ ≠ τ₄ ∧ τ₂ ≠ τ₄ ∧
    SatisfiesSchwarzianODEAt 1 (ishizakiCanonicalRHS1 c σ₁ σ₂ σ₃ σ₄ 0 τ₂ τ₃ τ₄)
      (fun w ↦ homography 0 1 1 (-u₀) (℘[L] (w - z₀))) z := by
  intro e₁ e₂ e₃ τ₂ τ₃ τ₄ σ₁ σ₂ σ₃ σ₄ c
  obtain ⟨-, -, -, h12, h23, h13, hfac⟩ := L.weierstrassP_half_period_vieta
  have h02 : (0 : ℂ) ≠ τ₂ := (inv_ne_zero he₁).symm
  have h03 : (0 : ℂ) ≠ τ₃ := (inv_ne_zero he₂).symm
  have h04 : (0 : ℂ) ≠ τ₄ := (inv_ne_zero he₃).symm
  have hτ23 : τ₂ ≠ τ₃ :=
    inv_injective.ne (sub_left_injective.ne h12)
  have hτ34 : τ₃ ≠ τ₄ :=
    inv_injective.ne (sub_left_injective.ne h23)
  have hτ24 : τ₂ ≠ τ₄ :=
    inv_injective.ne (sub_left_injective.ne h13)
  refine ⟨h02, h03, h04, hτ23, hτ34, hτ24, ?_⟩
  rw [satisfiesSchwarzianODEAt_iff, pow_one]
  have han : AnalyticAt ℂ (fun w ↦ ℘[L] (w - z₀)) z :=
    analyticAt_weierstrassP_sub L z₀ hz
  have hden : (1 : ℂ) * ℘[L] (z - z₀) + -u₀ ≠ 0 := by
    simpa [sub_eq_add_neg] using hu
  rw [schwarzian_homography_comp (by norm_num) han hden,
    schwarzian_weierstrassP_sub_eq L z₀ hz hdz, hnum, hfac, ishizakiCanonicalRHS1_apply,
    homography_apply]
  set u := ℘[L] (z - z₀)
  have he1_ne : u - e₁ ≠ 0 := by
    intro h0
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    rw [hfac] at hsq
    have : ℘'[L] (z - z₀) ^ 2 = 0 := by
      rw [hsq]
      linear_combination 4 * (u - e₂) * (u - e₃) * h0
    exact pow_ne_zero 2 hdz this
  have he2_ne : u - e₂ ≠ 0 := by
    intro h0
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    rw [hfac] at hsq
    have : ℘'[L] (z - z₀) ^ 2 = 0 := by
      rw [hsq]
      linear_combination 4 * (u - e₁) * (u - e₃) * h0
    exact pow_ne_zero 2 hdz this
  have he3_ne : u - e₃ ≠ 0 := by
    intro h0
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    rw [hfac] at hsq
    have : ℘'[L] (z - z₀) ^ 2 = 0 := by
      rw [hsq]
      linear_combination 4 * (u - e₁) * (u - e₂) * h0
    exact pow_ne_zero 2 hdz this
  have hinv_sub : ∀ r : ℂ, r - u₀ ≠ 0 →
      (0 * u + 1) / (1 * u + -u₀) - (r - u₀)⁻¹ = -(u - r) / ((r - u₀) * (u - u₀)) := by
    intro r hr
    have hu' : 1 * u + -u₀ = u - u₀ := by ring
    rw [hu', inv_eq_one_div, div_sub_div _ _ hu hr]
    congr 1
    · ring
    · ring
  have hinv0 : (0 * u + 1) / (1 * u + -u₀) - 0 = 1 / (u - u₀) := by
    have hu' : 1 * u + -u₀ = u - u₀ := by ring
    rw [hu']
    ring
  dsimp only [e₁, e₂, e₃, τ₂, τ₃, τ₄, σ₁, σ₂, σ₃, σ₄, c] at he1_ne he2_ne he3_ne ⊢
  rw [hinv0, hinv_sub _ hs₁, hinv_sub _ hs₂, hinv_sub _ hs₃, hinv_sub _ hs₄,
    hinv_sub _ he₁, hinv_sub _ he₂, hinv_sub _ he₃]
  field_simp [hu, he₁, he₂, he₃, hs₁, hs₂, hs₃, hs₄, he1_ne, he2_ne, he3_ne]
  ring

/-- **Non-vacuity / existence for Type 1 ($\wp$) homographic equivalence**: for every period pair
$L$ and every shift $z_0 \in \mathbb{C}$, the quartic numerator $(4 u^2 + g_2)^2 + 32 g_3 u$ splits
over $\mathbb{C}$ into four linear factors, and there exist an admissible shift $u_0$, Ishizaki
parameters $(c, \sigma_1, \dots, \sigma_4, 0, \tau_2, \tau_3, \tau_4)$ with $c \ne 0$ and pairwise
distinct poles, and a regular point $z$ satisfying Ishizaki's first canonical equation (3)$_1$
(`ishizakiCanonicalRHS1`). -/
theorem exists_eqList6_of_weierstrassP_homography (L : PeriodPair) (z₀ : ℂ) :
    ∃ u₀ s₁ s₂ s₃ s₄ c σ₁ σ₂ σ₃ σ₄ τ₂ τ₃ τ₄ z : ℂ,
      (∀ u : ℂ, (4 * u ^ 2 + L.g₂) ^ 2 + 32 * L.g₃ * u =
        16 * (u - s₁) * (u - s₂) * (u - s₃) * (u - s₄)) ∧
      z - z₀ ∉ L.lattice ∧
      ℘'[L] (z - z₀) ≠ 0 ∧
      ℘[L] (z - z₀) - u₀ ≠ 0 ∧
      c ≠ 0 ∧
      (0 : ℂ) ≠ τ₂ ∧ (0 : ℂ) ≠ τ₃ ∧ (0 : ℂ) ≠ τ₄ ∧
      τ₂ ≠ τ₃ ∧ τ₃ ≠ τ₄ ∧ τ₂ ≠ τ₄ ∧
      SatisfiesSchwarzianODEAt 1 (ishizakiCanonicalRHS1 c σ₁ σ₂ σ₃ σ₄ 0 τ₂ τ₃ τ₄)
        (fun w ↦ homography 0 1 1 (-u₀) (℘[L] (w - z₀))) z := by
  let P : Polynomial ℂ :=
    (4 * Polynomial.X ^ 2 + Polynomial.C L.g₂) ^ 2 + Polynomial.C (32 * L.g₃) * Polynomial.X
  let Q : Polynomial ℂ :=
    Polynomial.C (8 * L.g₂) * Polynomial.X ^ 2 +
      Polynomial.C (32 * L.g₃) * Polynomial.X + Polynomial.C (L.g₂ ^ 2)
  have hP_eq : P = Q + Polynomial.C (16 : ℂ) * Polynomial.X ^ 4 := by
    simp only [P, Q, map_pow, map_mul, map_ofNat]
    ring
  have hlead_deg : (Polynomial.C (16 : ℂ) * Polynomial.X ^ 4).degree = (4 : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow 4 (by norm_num)
  have hQ_deg : Q.degree < (Polynomial.C (16 : ℂ) * Polynomial.X ^ 4).degree := by
    rw [hlead_deg]
    have h1 : (Polynomial.C (8 * L.g₂) * Polynomial.X ^ 2).degree ≤ (2 : WithBot ℕ) :=
      Polynomial.degree_C_mul_X_pow_le 2 (8 * L.g₂)
    have h2 : (Polynomial.C (32 * L.g₃) * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
      Polynomial.degree_C_mul_X_le (32 * L.g₃)
    have h3 : (Polynomial.C (L.g₂ ^ 2)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
    calc Q.degree
        ≤ max (Polynomial.C (8 * L.g₂) * Polynomial.X ^ 2 +
            Polynomial.C (32 * L.g₃) * Polynomial.X).degree
            (Polynomial.C (L.g₂ ^ 2)).degree := Polynomial.degree_add_le _ _
      _ ≤ max (max (Polynomial.C (8 * L.g₂) * Polynomial.X ^ 2).degree
            (Polynomial.C (32 * L.g₃) * Polynomial.X).degree)
            (Polynomial.C (L.g₂ ^ 2)).degree :=
          max_le_max_right _ (Polynomial.degree_add_le _ _)
      _ ≤ max (max (2 : WithBot ℕ) 1) 0 := max_le_max (max_le_max h1 h2) h3
      _ < (4 : WithBot ℕ) := by decide
  have hP_deg : P.degree = (4 : WithBot ℕ) := by
    rw [hP_eq, Polynomial.degree_add_eq_right_of_degree_lt hQ_deg, hlead_deg]
  have hP_natDeg : P.natDegree = 4 := Polynomial.natDegree_eq_of_degree_eq_some hP_deg
  have hP_lead : P.leadingCoeff = 16 := by
    rw [hP_eq, Polynomial.leadingCoeff_add_of_degree_lt hQ_deg,
      Polynomial.leadingCoeff_C_mul_X_pow]
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits P)
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hlist_deg : ∀ t : List ℂ,
      (t.map (fun x ↦ Polynomial.X - Polynomial.C x)).prod.Monic ∧
        (t.map (fun x ↦ Polynomial.X - Polynomial.C x)).prod.natDegree = t.length := by
    intro t
    induction t with
    | nil => exact ⟨Polynomial.monic_one, by simp⟩
    | cons a t ih =>
      have ha : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
      refine ⟨?_, ?_⟩
      · simpa only [List.map_cons, List.prod_cons] using ha.mul ih.1
      · rw [List.map_cons, List.prod_cons, ha.natDegree_mul ih.1, Polynomial.natDegree_X_sub_C,
          ih.2, List.length_cons, add_comm]
  have hlen : l.length = 4 := by
    have hdeg := congrArg Polynomial.natDegree hm
    rw [hP_natDeg, hP_lead, Polynomial.natDegree_C_mul (by norm_num : (16 : ℂ) ≠ 0)] at hdeg
    simpa only [Multiset.quot_mk_to_coe'', Multiset.map_coe, Multiset.prod_coe,
      (hlist_deg l).2] using hdeg.symm
  rcases l with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, _ | _⟩⟩⟩⟩ <;> simp only [List.length_cons,
    List.length_nil, Nat.reduceEqDiff, Nat.succ.injEq] at hlen
  have hnum : ∀ u : ℂ, (4 * u ^ 2 + L.g₂) ^ 2 + 32 * L.g₃ * u =
      16 * (u - s₁) * (u - s₂) * (u - s₃) * (u - s₄) := by
    intro u
    have hev := congrArg (Polynomial.eval u) hm
    rw [hP_lead] at hev
    simp only [P, Multiset.quot_mk_to_coe'', Multiset.map_coe, Multiset.prod_coe,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hev
    linear_combination hev
  let e₁ := ℘[L] (L.ω₁ / 2)
  let e₂ := ℘[L] (L.ω₂ / 2)
  let e₃ := ℘[L] ((L.ω₁ + L.ω₂) / 2)
  obtain ⟨u₀, -, hu₀_notMem⟩ :=
    (Set.infinite_univ (α := ℂ)).exists_notMem_finset ({e₁, e₂, e₃, s₁, s₂, s₃, s₄} : Finset ℂ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₀_notMem
  obtain ⟨hnu_e₁, hnu_e₂, hnu_e₃, hnu_s₁, hnu_s₂, hnu_s₃, hnu_s₄⟩ := hu₀_notMem
  have he₁ : e₁ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu_e₁)
  have he₂ : e₂ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu_e₂)
  have he₃ : e₃ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu_e₃)
  have hs₁ : s₁ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu_s₁)
  have hs₂ : s₂ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu_s₂)
  have hs₃ : s₃ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu_s₃)
  have hs₄ : s₄ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu_s₄)
  obtain ⟨x, -, hx_notMem⟩ :=
    (Set.infinite_univ (α := ℂ)).exists_notMem_finset ({e₁, e₂, e₃, u₀} : Finset ℂ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_notMem
  obtain ⟨hx_e₁, hx_e₂, hx_e₃, hx_u₀⟩ := hx_notMem
  obtain ⟨w, hw_notMem, hpw⟩ := L.exists_weierstrassP_eq x
  set z : ℂ := w + z₀
  have hsub : z - z₀ = w := add_sub_cancel_right w z₀
  have hz : z - z₀ ∉ L.lattice := hsub.symm ▸ hw_notMem
  have hpz : ℘[L] (z - z₀) = x := by rw [hsub, hpw]
  have hu : ℘[L] (z - z₀) - u₀ ≠ 0 := by
    rw [hpz]
    exact sub_ne_zero.mpr hx_u₀
  have hdz : ℘'[L] (z - z₀) ≠ 0 := by
    obtain ⟨-, -, -, -, -, -, hfac⟩ := L.weierstrassP_half_period_vieta
    intro h0
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    rw [h0, zero_pow two_ne_zero, hfac, hpz] at hsq
    have hne : 4 * (x - e₁) * (x - e₂) * (x - e₃) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx_e₁))
        (sub_ne_zero.mpr hx_e₂)) (sub_ne_zero.mpr hx_e₃)
    exact hne hsq.symm
  have hmain := eqList6_of_weierstrassP_homography L z₀ u₀ s₁ s₂ s₃ s₄ hz hdz hu
    he₁ he₂ he₃ hs₁ hs₂ hs₃ hs₄ hnum
  have hc_ne : (3 / 2 : ℂ) * ((s₁ - u₀) * (s₂ - u₀) * (s₃ - u₀) * (s₄ - u₀)) /
      ((e₁ - u₀) * (e₂ - u₀) * (e₃ - u₀)) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₁ hs₂) hs₃) hs₄))
      (mul_ne_zero (mul_ne_zero he₁ he₂) he₃)
  exact ⟨u₀, s₁, s₂, s₃, s₄,
    (3 / 2 : ℂ) * ((s₁ - u₀) * (s₂ - u₀) * (s₃ - u₀) * (s₄ - u₀)) /
      ((e₁ - u₀) * (e₂ - u₀) * (e₃ - u₀)),
    (s₁ - u₀)⁻¹, (s₂ - u₀)⁻¹, (s₃ - u₀)⁻¹, (s₄ - u₀)⁻¹,
    (e₁ - u₀)⁻¹, (e₂ - u₀)⁻¹, (e₃ - u₀)⁻¹, z,
    hnum, hz, hdz, hu, hc_ne, hmain⟩

/-- **Type 2 ($\wp'$) homographic equivalence (`main.tex:213-214, 276, 282, 303`)**: the Theorem 5
homographic transform $U(w) = -\frac{2 c^3}{27 \wp'(w - z_0)}$ ($g_2 = 0$,
$g_3 = -\frac{4 c^6}{729}$) satisfies Ishizaki's second canonical equation (3)$_2$
(`ishizakiCanonicalRHS2`) with pairwise distinct poles $(\tau_1, \tau_2, \tau_3) = (0, 1, -1)$
and roots $\sigma_{1,2} = \pm i / \sqrt{3}$. -/
theorem eqList6_of_thm5Solution (L : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = -(4 * c ^ 6 / 729))
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice)
    (hp : ℘[L] (z - z₀) ≠ 0) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    (0 : ℂ) ≠ 1 ∧ (1 : ℂ) ≠ -1 ∧ (0 : ℂ) ≠ -1 ∧
    SatisfiesSchwarzianODEAt 3
      (ishizakiCanonicalRHS2 (-64 * c ^ 6 / 27)
        (Complex.I / (Real.sqrt 3 : ℂ)) (-Complex.I / (Real.sqrt 3 : ℂ)) 0 1 (-1))
      (fun w ↦ homography 0 (-2 * c ^ 3) 27 0 (℘'[L] (w - z₀))) z := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h2 := satisfiesSchwarzianODEAt_derivWeierstrassP_sub L hg₂ z₀ hz hp
  rw [satisfiesSchwarzianODEAt_iff] at h2 ⊢
  have han : AnalyticAt ℂ (fun w ↦ ℘'[L] (w - z₀)) z :=
    analyticAt_derivWeierstrassP_sub L z₀ hz
  have hdet : (0 : ℂ) * 0 - (-2 * c ^ 3) * 27 ≠ 0 := by
    have : (0 : ℂ) * 0 - (-2 * c ^ 3) * 27 = 54 * c ^ 3 := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hc)
  have hden : (27 : ℂ) * ℘'[L] (z - z₀) + 0 ≠ 0 := by
    rw [add_zero]
    exact mul_ne_zero (by norm_num) hdp
  rw [schwarzian_homography_comp hdet han hden, h2, secondCanonicalRHS2_apply,
    ishizakiCanonicalRHS2_apply, homography_apply]
  set u := ℘'[L] (z - z₀)
  set v := (0 * u + -2 * c ^ 3) / (27 * u + 0)
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hnum_fac : (v - Complex.I / (Real.sqrt 3 : ℂ)) ^ 3 *
      (v - -Complex.I / (Real.sqrt 3 : ℂ)) ^ 3 =
      ((243 * u ^ 2 + 4 * c ^ 6) / (729 * u ^ 2)) ^ 3 := by
    rw [← mul_pow]
    congr 1
    have h1 : (v - Complex.I / (Real.sqrt 3 : ℂ)) * (v - -Complex.I / (Real.sqrt 3 : ℂ)) =
        (3 * v ^ 2 + 1) / 3 := by
      calc (v - Complex.I / (Real.sqrt 3 : ℂ)) * (v - -Complex.I / (Real.sqrt 3 : ℂ))
          = v ^ 2 - Complex.I ^ 2 / (Real.sqrt 3 : ℂ) ^ 2 := by ring
        _ = v ^ 2 - (-1 : ℂ) / 3 := by rw [hI, hsq3]
        _ = (3 * v ^ 2 + 1) / 3 := by ring
    rw [h1]
    dsimp only [v]
    field_simp [hdp]
    ring
  have hden_fac : (v - 0) ^ 2 * (v - 1) ^ 2 * (v - -1) ^ 2 =
      (2 * c ^ 3 * (729 * u ^ 2 - 4 * c ^ 6) / (19683 * u ^ 3)) ^ 2 := by
    have h1 : (v - 0) ^ 2 * (v - 1) ^ 2 * (v - -1) ^ 2 = (v * (v ^ 2 - 1)) ^ 2 := by ring
    rw [h1]
    congr 1
    dsimp only [v]
    field_simp [hdp]
    ring
  have hsum_ne : 729 * u ^ 2 - 4 * c ^ 6 ≠ 0 := by
    intro h0
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    rw [hg₂, hg₃] at hsq
    have : 4 * ℘[L] (z - z₀) ^ 3 = 0 := by
      linear_combination -hsq + h0 / 729
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hp) this
  rw [hnum_fac, hden_fac, hg₃]
  field_simp [hc, hdp, hsum_ne]
  ring

/-- Direct statement that `thm5Solution L c z₀` satisfies Ishizaki's second canonical Schwarzian
equation (3)$_2$ (`main.tex:213-214, 282`). -/
theorem satisfiesSchwarzianODEAt_thm5Solution (L : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = -(4 * c ^ 6 / 729))
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice)
    (hp : ℘[L] (z - z₀) ≠ 0) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    SatisfiesSchwarzianODEAt 3
      (ishizakiCanonicalRHS2 (-64 * c ^ 6 / 27)
        (Complex.I / (Real.sqrt 3 : ℂ)) (-Complex.I / (Real.sqrt 3 : ℂ)) 0 1 (-1))
      (thm5Solution L c z₀) z := by
  have hfun : thm5Solution L c z₀ =
      fun w ↦ homography 0 (-2 * c ^ 3) 27 0 (℘'[L] (w - z₀)) := by
    ext w
    rw [thm5Solution_eq_homography, neg_mul]
  rw [hfun]
  exact (eqList6_of_thm5Solution L hc hg₂ hg₃ z₀ hz hp hdp).2.2.2

/-- **Type 3 ($\wp^2$) homographic equivalence (`main.tex:216-217, 278, 284, 307`)**: the
Theorem 6 homographic transform $U(w) = \frac{\wp(w - z_0)^2 + c^4 / 64}{\wp(w - z_0)^2 - c^4 / 64}$
($g_2 = -c^4 / 16$, $g_3 = 0$) satisfies Ishizaki's third canonical equation (3)$_3$
(`ishizakiCanonicalRHS3`) with pairwise distinct poles $(\tau_1, \tau_2, \tau_3) = (0, 1, -1)$
and roots $\sigma_{1,2} = \pm i / 2$. -/
theorem eqList6_of_thm6Solution (L : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (hg₂ : L.g₂ = -(c ^ 4 / 16)) (hg₃ : L.g₃ = 0)
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice)
    (hp : ℘[L] (z - z₀) ≠ 0) (hdp : ℘'[L] (z - z₀) ≠ 0)
    (hden_u : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    (0 : ℂ) ≠ 1 ∧ (1 : ℂ) ≠ -1 ∧ (0 : ℂ) ≠ -1 ∧
    SatisfiesSchwarzianODEAt 2
      (ishizakiCanonicalRHS3 (9 * c ^ 4 / 4) (Complex.I / 2) (-Complex.I / 2) 0 1 (-1))
      (fun w ↦ homography 1 (c ^ 4 / 64) 1 (-(c ^ 4 / 64)) (℘[L] (w - z₀) ^ 2)) z := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h3 := satisfiesSchwarzianODEAt_weierstrassP_sq_sub L hg₃ z₀ hz hp hdp
  rw [satisfiesSchwarzianODEAt_iff] at h3 ⊢
  have han : AnalyticAt ℂ (fun w ↦ ℘[L] (w - z₀) ^ 2) z :=
    analyticAt_weierstrassP_sq_sub L z₀ hz
  have hdet : (1 : ℂ) * -(c ^ 4 / 64) - c ^ 4 / 64 * 1 ≠ 0 := by
    have : (1 : ℂ) * -(c ^ 4 / 64) - c ^ 4 / 64 * 1 = -(c ^ 4 / 32) := by ring
    rw [this]
    exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 4 hc) (by norm_num))
  have hden : (1 : ℂ) * ℘[L] (z - z₀) ^ 2 + -(c ^ 4 / 64) ≠ 0 := by
    simpa [sub_eq_add_neg] using hden_u
  rw [schwarzian_homography_comp hdet han hden, h3, secondCanonicalRHS3_apply,
    ishizakiCanonicalRHS3_apply, homography_apply]
  set u := ℘[L] (z - z₀) ^ 2
  set a := c ^ 4 / 64
  have hc4 : c ^ 4 = 64 * a := by
    dsimp only [a]
    ring
  have hg₂_a : L.g₂ = -4 * a := by
    rw [hg₂]
    dsimp only [a]
    ring
  have ha_ne : a ≠ 0 := div_ne_zero (pow_ne_zero 4 hc) (by norm_num)
  have hu_ne : u ≠ 0 := pow_ne_zero 2 hp
  have hden_a : u - a ≠ 0 := hden_u
  have hsum_a : u + a ≠ 0 := by
    intro h0
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    rw [hg₂_a, hg₃] at hsq
    have hzero : ℘'[L] (z - z₀) ^ 2 = 0 := by
      rw [hsq]
      linear_combination 4 * ℘[L] (z - z₀) * h0
    exact pow_ne_zero 2 hdp hzero
  have h4u_ne : 4 * u - -4 * a ≠ 0 := by
    have : 4 * u - -4 * a = 4 * (u + a) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) hsum_a
  have hv_eq : (1 * u + a) / (1 * u + -a) = (u + a) / (u - a) := by
    congr 1 <;> ring
  rw [hv_eq]
  set v := (u + a) / (u - a)
  have hnum_fac : (v - Complex.I / 2) ^ 2 * (v - -Complex.I / 2) ^ 2 =
      ((5 * u ^ 2 + 6 * a * u + 5 * a ^ 2) / (4 * (u - a) ^ 2)) ^ 2 := by
    rw [← mul_pow]
    congr 1
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have h1 : (v - Complex.I / 2) * (v - -Complex.I / 2) = v ^ 2 + 1 / 4 := by
      linear_combination -hI / 4
    rw [h1]
    dsimp only [v]
    field_simp [hden_a]
    ring
  have hden_fac : (v - 0) ^ 2 * (v - 1) * (v - -1) =
      4 * a * u * (u + a) ^ 2 / (u - a) ^ 4 := by
    dsimp only [v]
    field_simp [hden_a]
    ring
  rw [hnum_fac, hden_fac, hg₂_a, hc4]
  field_simp [ha_ne, hu_ne, hden_a, hsum_a, h4u_ne]
  ring

/-- Direct statement that `thm6Solution L c z₀` satisfies Ishizaki's third canonical Schwarzian
equation (3)$_3$ (`main.tex:216-217, 284`). -/
theorem satisfiesSchwarzianODEAt_thm6Solution (L : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (hg₂ : L.g₂ = -(c ^ 4 / 16)) (hg₃ : L.g₃ = 0)
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice)
    (hp : ℘[L] (z - z₀) ≠ 0) (hdp : ℘'[L] (z - z₀) ≠ 0)
    (hden_u : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    SatisfiesSchwarzianODEAt 2
      (ishizakiCanonicalRHS3 (9 * c ^ 4 / 4) (Complex.I / 2) (-Complex.I / 2) 0 1 (-1))
      (thm6Solution L c z₀) z := by
  rw [satisfiesSchwarzianODEAt_iff]
  have h_eq : thm6Solution L c z₀ =ᶠ[𝓝 z]
      fun w ↦ homography 1 (c ^ 4 / 64) 1 (-(c ^ 4 / 64)) (℘[L] (w - z₀) ^ 2) := by
    have hden_ev : ∀ᶠ w in 𝓝 z, ℘[L] (w - z₀) ^ 2 - c ^ 4 / 64 ≠ 0 :=
      ((analyticAt_weierstrassP_sq_sub L z₀ hz).sub analyticAt_const).continuousAt.eventually_ne
        hden_u
    filter_upwards [hden_ev] with w hw
    exact thm6Solution_eq_homography L c z₀ w hw
  have h1 : deriv (thm6Solution L c z₀) z =
      deriv (fun w ↦ homography 1 (c ^ 4 / 64) 1 (-(c ^ 4 / 64)) (℘[L] (w - z₀) ^ 2)) z :=
    h_eq.deriv_eq
  have h2 : iteratedDeriv 2 (thm6Solution L c z₀) z =
      iteratedDeriv 2
        (fun w ↦ homography 1 (c ^ 4 / 64) 1 (-(c ^ 4 / 64)) (℘[L] (w - z₀) ^ 2)) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact h_eq.deriv.deriv_eq
  have h3 : iteratedDeriv 3 (thm6Solution L c z₀) z =
      iteratedDeriv 3
        (fun w ↦ homography 1 (c ^ 4 / 64) 1 (-(c ^ 4 / 64)) (℘[L] (w - z₀) ^ 2)) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact h_eq.deriv.deriv.deriv_eq
  have hS : TauCeti.schwarzian (thm6Solution L c z₀) z =
      TauCeti.schwarzian
        (fun w ↦ homography 1 (c ^ 4 / 64) 1 (-(c ^ 4 / 64)) (℘[L] (w - z₀) ^ 2)) z := by
    rw [TauCeti.schwarzian_eq_div_sub_sq, TauCeti.schwarzian_eq_div_sub_sq, h1, h2, h3]
  rw [hS, thm6Solution_eq_homography L c z₀ z hden_u]
  exact (satisfiesSchwarzianODEAt_iff ..).mp
    (eqList6_of_thm6Solution L hc hg₂ hg₃ z₀ hz hp hdp hden_u).2.2.2

/-- **Type 4 ($\wp^3$) homographic equivalence (`main.tex:219-220, 290, 311`)**: under the
homographic transformation $U(w) = \frac{g_3}{8 \wp(w - z_0)^3 - g_3}$ ($g_2 = 0$), Equation (8)$_4$
transforms into Ishizaki's fourth canonical equation (3)$_4$ (`ishizakiCanonicalRHS4`) with pairwise
distinct poles $(\tau_1, \tau_2, \tau_3) = (1, -1, 0)$ of multiplicities $(3, 2, 1)$. -/
theorem eqList6_of_weierstrassP_cube_homography (L : PeriodPair) (hg₂ : L.g₂ = 0)
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice)
    (hp : ℘[L] (z - z₀) ≠ 0) (hdp : ℘'[L] (z - z₀) ≠ 0)
    (hden_u : 8 * ℘[L] (z - z₀) ^ 3 - L.g₃ ≠ 0) :
    (1 : ℂ) ≠ -1 ∧ (-1 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧
    SatisfiesSchwarzianODEAt 3
      (ishizakiCanonicalRHS4 (571787 * L.g₃ / 64)
        ((5 + 24 * Complex.I * (Real.sqrt 5 : ℂ)) / 83)
        ((5 - 24 * Complex.I * (Real.sqrt 5 : ℂ)) / 83) 1 (-1) 0)
      (fun w ↦ homography 0 L.g₃ 8 (-L.g₃) (℘[L] (w - z₀) ^ 3)) z := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hΔ := L.weierstrassCurve_Δ_ne_zero
  rw [L.weierstrassCurve_Δ, hg₂] at hΔ
  have hg₃ : L.g₃ ≠ 0 := by
    intro h0
    apply hΔ
    rw [h0]
    ring
  have h4 := satisfiesSchwarzianODEAt_weierstrassP_cube_sub L hg₂ z₀ hz hp hdp
  rw [satisfiesSchwarzianODEAt_iff] at h4 ⊢
  have han : AnalyticAt ℂ (fun w ↦ ℘[L] (w - z₀) ^ 3) z :=
    analyticAt_weierstrassP_cube_sub L z₀ hz
  have hdet : (0 : ℂ) * -L.g₃ - L.g₃ * 8 ≠ 0 := by
    have : (0 : ℂ) * -L.g₃ - L.g₃ * 8 = -8 * L.g₃ := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) hg₃
  have hden : (8 : ℂ) * ℘[L] (z - z₀) ^ 3 + -L.g₃ ≠ 0 := by
    simpa [sub_eq_add_neg] using hden_u
  rw [schwarzian_homography_comp hdet han hden, h4, secondCanonicalRHS4_apply,
    ishizakiCanonicalRHS4_apply, homography_apply]
  set u := ℘[L] (z - z₀) ^ 3
  have hv_eq : (0 * u + L.g₃) / (8 * u + -L.g₃) = L.g₃ / (8 * u - L.g₃) := by
    rw [zero_mul, zero_add, ← sub_eq_add_neg]
  rw [hv_eq]
  set v := L.g₃ / (8 * u - L.g₃)
  have hsq5 : ((Real.sqrt 5 : ℂ) ^ 2) = 5 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hnum_fac :
      (v - (5 + 24 * Complex.I * (Real.sqrt 5 : ℂ)) / 83) ^ 3 *
        (v - (5 - 24 * Complex.I * (Real.sqrt 5 : ℂ)) / 83) ^ 3 =
      (64 * (35 * u ^ 2 - 10 * L.g₃ * u + 2 * L.g₃ ^ 2) /
        (83 * (8 * u - L.g₃) ^ 2)) ^ 3 := by
    rw [← mul_pow]
    congr 1
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have h1 : (v - (5 + 24 * Complex.I * (Real.sqrt 5 : ℂ)) / 83) *
        (v - (5 - 24 * Complex.I * (Real.sqrt 5 : ℂ)) / 83) =
        (83 * v ^ 2 - 10 * v + 35) / 83 := by
      linear_combination -(576 / 6889 : ℂ) * (Complex.I ^ 2 * hsq5 + 5 * hI)
    rw [h1]
    dsimp only [v]
    field_simp [hden_u]
    ring
  have hden_fac : (v - 1) ^ 3 * (v - -1) ^ 2 * (v - 0) =
      -512 * L.g₃ * u ^ 2 * (4 * u - L.g₃) ^ 3 / (8 * u - L.g₃) ^ 6 := by
    dsimp only [v]
    field_simp [hden_u]
    ring
  have hu_ne : u ≠ 0 := pow_ne_zero 3 hp
  have h4u_ne : 4 * u - L.g₃ ≠ 0 := by
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    have : 4 * u - L.g₃ = ℘'[L] (z - z₀) ^ 2 := by
      dsimp only [u]
      rw [hsq, hg₂]
      ring
    rw [this]
    exact pow_ne_zero 2 hdp
  rw [hnum_fac, hden_fac]
  field_simp [hg₃, hu_ne, h4u_ne, hden_u]
  ring

/-- **Type 5 ($a / \sinh(a z)$) equivalence (`main.tex:222-223, 315`)**: Equation (8)$_5$ is
directly in Ishizaki's fifth canonical form (3)$_5$ (`ishizakiCanonicalRHS5`) with pairwise distinct
poles $(\tau_1, \tau_2) = (i a, -i a)$ and roots $\sigma_{1,2} = \pm a / \sqrt{2}$. -/
theorem eqList6_of_divSinh {a z : ℂ} (ha : a ≠ 0)
    (hsinh : Complex.sinh (a * z) ≠ 0) (hcosh : Complex.cosh (a * z) ≠ 0) :
    Complex.I * a ≠ -(Complex.I * a) ∧
    SatisfiesSchwarzianODEAt 1
      (ishizakiCanonicalRHS5 (a ^ 2)
        (a / (Real.sqrt 2 : ℂ)) (-(a / (Real.sqrt 2 : ℂ)))
        (Complex.I * a) (-(Complex.I * a)))
      (divSinh a) z := by
  have hpoles : Complex.I * a ≠ -(Complex.I * a) := by
    intro h0
    have : (2 : ℂ) * Complex.I * a = 0 := by linear_combination h0
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ha this
  refine ⟨hpoles, ?_⟩
  have h5 := satisfiesSchwarzianODEAt_divSinh ha hsinh hcosh
  rw [satisfiesSchwarzianODEAt_iff, pow_one] at h5 ⊢
  rw [h5, secondCanonicalRHS5_apply, ishizakiCanonicalRHS5_apply]
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hnum : (divSinh a z - a / (Real.sqrt 2 : ℂ)) *
      (divSinh a z - -(a / (Real.sqrt 2 : ℂ))) =
      (2 * divSinh a z ^ 2 - a ^ 2) / 2 := by
    calc (divSinh a z - a / (Real.sqrt 2 : ℂ)) *
          (divSinh a z - -(a / (Real.sqrt 2 : ℂ)))
        = divSinh a z ^ 2 - a ^ 2 / (Real.sqrt 2 : ℂ) ^ 2 := by ring
      _ = divSinh a z ^ 2 - a ^ 2 / 2 := by rw [hsq2]
      _ = (2 * divSinh a z ^ 2 - a ^ 2) / 2 := by ring
  have hden : (divSinh a z - Complex.I * a) * (divSinh a z - -(Complex.I * a)) =
      divSinh a z ^ 2 + a ^ 2 := by
    linear_combination -a ^ 2 * hI
  rw [hnum, hden, ← mul_div_assoc, div_div]

/-- **Type 6 ($e^{a z}$) equivalence (`main.tex:225, 267-270, 323`)**: Equation (8)$_6$ is directly
Ishizaki's sixth canonical equation (3)$_6$ (`ishizakiCanonicalRHS6`) with $c = -a^2 / 2$. -/
theorem eqList6_of_homography_exp {a c₁ c₂ c₃ c₄ z : ℂ}
    (ha : a ≠ 0) (hdet : c₁ * c₄ - c₂ * c₃ ≠ 0)
    (hden : c₃ * Complex.exp (a * z) + c₄ ≠ 0) :
    SatisfiesSchwarzianODEAt 1 (ishizakiCanonicalRHS6 (-(a ^ 2 / 2)))
      (fun w ↦ homography c₁ c₂ c₃ c₄ (Complex.exp (a * w))) z := by
  have hrhs : ishizakiCanonicalRHS6 (-(a ^ 2 / 2)) = secondCanonicalRHS6 a := by
    ext u
    simp
  rw [hrhs]
  exact satisfiesSchwarzianODEAt_homography_exp ha hdet hden

/-- **Converse classification for Type 6 (`main.tex:267-270`)**: every holomorphic solution $u$
with nonvanishing derivative on an open connected domain $U \subseteq \mathbb{C}$ to the constant
Schwarzian equation $\{u; z\} = -a^2 / 2$ ($a \ne 0$, Equation (8)$_6$ / (3)$_6$) agrees on all of
$U$ with a non-degenerate homographic transform of $e^{a z}$ whose denominator never vanishes on
$U$. -/
theorem exists_homography_exp_of_schwarzian_eq_const {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsConnected U) {a : ℂ} (ha : a ≠ 0) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hdu : ∀ z ∈ U, deriv u z ≠ 0)
    (hS : ∀ z ∈ U, SatisfiesSchwarzianODEAt 1 (secondCanonicalRHS6 a) u z) :
    ∃ c₁ c₂ c₃ c₄ : ℂ, c₁ * c₄ - c₂ * c₃ ≠ 0 ∧
      ∀ z ∈ U, c₃ * Complex.exp (a * z) + c₄ ≠ 0 ∧
        u z = homography c₁ c₂ c₃ c₄ (Complex.exp (a * z)) := by
  have hu_an : AnalyticOnNhd ℂ u U := hu.analyticOnNhd hU
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  set w₀ : ℂ := Complex.exp (a * z₀)
  have hw₀ : w₀ ≠ 0 := Complex.exp_ne_zero _
  set g : ℂ → ℂ := fun w ↦ z₀ + Complex.log (w / w₀) / a
  have hg_w₀ : g w₀ = z₀ := by simp [g, div_self hw₀]
  have h1_slit : w₀ / w₀ ∈ Complex.slitPlane := by
    rw [div_self hw₀]
    exact Or.inl zero_lt_one
  have hg_cont : ContinuousAt g w₀ := by
    have hlog : ContinuousAt (fun w ↦ Complex.log (w / w₀)) w₀ :=
      (Complex.hasDerivAt_log h1_slit).continuousAt.comp
        (f := fun w ↦ w / w₀) (continuousAt_id.div_const w₀)
    exact continuousAt_const.add (hlog.div_const a)
  have hev_V : ∀ᶠ w in 𝓝 w₀, g w ∈ U ∧ w ∈ Metric.ball w₀ ‖w₀‖ :=
    (hg_cont.eventually (hg_w₀.symm ▸ hU.mem_nhds hz₀)).and
      (Metric.ball_mem_nhds w₀ (norm_pos_iff.mpr hw₀))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_V
  let V : Set ℂ := Metric.ball w₀ r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_conn : IsConnected V :=
    ⟨⟨w₀, Metric.mem_ball_self hr⟩, (convex_ball w₀ r).isPreconnected⟩
  have hgU : ∀ w ∈ V, g w ∈ U := fun w hw ↦ (hball w hw).1
  have hw_slit : ∀ w ∈ V, w / w₀ ∈ Complex.slitPlane := by
    intro w hw
    refine Or.inl ?_
    have hlt : ‖w - w₀‖ < ‖w₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using (hball w hw).2
    have hnorm : ‖w / w₀ - 1‖ < 1 := by
      have hsub : w / w₀ - 1 = (w - w₀) / w₀ := by field_simp [hw₀]
      rw [hsub, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hw₀)).mpr hlt
    have hre : 1 - (w / w₀).re ≤ ‖w / w₀ - 1‖ := by
      calc 1 - (w / w₀).re = (1 - w / w₀).re := by simp
        _ ≤ |(1 - w / w₀).re| := le_abs_self _
        _ ≤ ‖1 - w / w₀‖ := Complex.abs_re_le_norm _
        _ = ‖w / w₀ - 1‖ := norm_sub_rev _ _
    linarith
  have hw_ne : ∀ w ∈ V, w ≠ 0 := by
    intro w hw h0
    have hne := Complex.slitPlane_ne_zero (hw_slit w hw)
    rw [h0, zero_div] at hne
    exact hne rfl
  have hexp_g : ∀ w ∈ V, Complex.exp (a * g w) = w := by
    intro w hw
    have hdiv_ne : w / w₀ ≠ 0 := Complex.slitPlane_ne_zero (hw_slit w hw)
    have hmul : a * g w = a * z₀ + Complex.log (w / w₀) := by
      simp only [g, mul_add, mul_div_cancel₀ _ ha]
    rw [hmul, Complex.exp_add, Complex.exp_log hdiv_ne]
    exact mul_div_cancel₀ w hw₀
  have hg_hasDeriv : ∀ w ∈ V, HasDerivAt g (a * w)⁻¹ w := by
    intro w hw
    have hcomp := (Complex.hasDerivAt_log (hw_slit w hw)).comp w
      ((hasDerivAt_id w).div_const w₀)
    have hadd : HasDerivAt g ((w / w₀)⁻¹ * (1 / w₀) / a) w :=
      (hcomp.div_const a).const_add z₀
    have hval : (w / w₀)⁻¹ * (1 / w₀) / a = (a * w)⁻¹ := by
      field_simp [ha, hw₀, hw_ne w hw]
    rwa [hval] at hadd
  have hg_diff : DifferentiableOn ℂ g V :=
    fun w hw ↦ (hg_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g V := hg_diff.analyticOnNhd hV_open
  have hf_diff : DifferentiableOn ℂ (u ∘ g) V := hu.comp hg_diff hgU
  have hf_deriv : ∀ w ∈ V, deriv (u ∘ g) w ≠ 0 := by
    intro w hw
    have hu_d : DifferentiableAt ℂ u (g w) := (hu_an (g w) (hgU w hw)).differentiableAt
    have hg_d : DifferentiableAt ℂ g w := (hg_hasDeriv w hw).differentiableAt
    rw [deriv_comp w hu_d hg_d, (hg_hasDeriv w hw).deriv]
    exact mul_ne_zero (hdu (g w) (hgU w hw)) (inv_ne_zero (mul_ne_zero ha (hw_ne w hw)))
  have hf_schwarz : ∀ w ∈ V, TauCeti.schwarzian (u ∘ g) w = 0 := by
    intro w hw
    have hE_an : AnalyticAt ℂ (fun t ↦ Complex.exp (a * t)) (g w) := by fun_prop
    have hE_hd : HasDerivAt (fun t ↦ Complex.exp (a * t)) (Complex.exp (a * g w) * a) (g w) := by
      simpa using ((hasDerivAt_id (g w)).const_mul a).cexp
    have hE_dne : deriv (fun t ↦ Complex.exp (a * t)) (g w) ≠ 0 := by
      rw [hE_hd.deriv]
      exact mul_ne_zero (Complex.exp_ne_zero _) ha
    have hcomp_id : ((fun t ↦ Complex.exp (a * t)) ∘ g) =ᶠ[𝓝 w] (fun t ↦ (1 : ℂ) * t + 0) := by
      filter_upwards [hV_open.mem_nhds hw] with t ht
      simpa [Function.comp_def] using hexp_g t ht
    have hSg : (-a ^ 2 / 2) * deriv g w ^ 2 + TauCeti.schwarzian g w = 0 := by
      have h0 := hcomp_id.schwarzian_eq
      rw [TauCeti.schwarzian_comp hE_an (hg_an w hw) hE_dne,
        ValueDistribution.schwarzian_exp_mul ha (g w), TauCeti.schwarzian_affine] at h0
      exact h0
    have hSu : TauCeti.schwarzian u (g w) = -a ^ 2 / 2 := by
      have hSw := hS (g w) (hgU w hw)
      rw [satisfiesSchwarzianODEAt_iff, pow_one, secondCanonicalRHS6_apply] at hSw
      rw [hSw]
      ring
    rw [TauCeti.schwarzian_comp (hu_an (g w) (hgU w hw)) (hg_an w hw) (hdu (g w) (hgU w hw)),
      hSu, hSg]
  obtain ⟨c₁, c₂, c₃, c₄, hdet, hmoeb⟩ :=
    Complex.eqOn_moebius_of_schwarzian_eq_zero hV_open hV_conn hf_diff hf_deriv hf_schwarz
  have hev_eq : (fun z ↦ (c₃ * Complex.exp (a * z) + c₄) * u z) =ᶠ[𝓝 z₀]
      fun z ↦ c₁ * Complex.exp (a * z) + c₂ := by
    have hexp_cont : ContinuousAt (fun z ↦ Complex.exp (a * z)) z₀ := by fun_prop
    have him_cont : ContinuousAt (fun z ↦ (a * (z - z₀)).im) z₀ := by fun_prop
    have hev_ball : ∀ᶠ z in 𝓝 z₀, Complex.exp (a * z) ∈ V :=
      hexp_cont.eventually (hV_open.mem_nhds (Metric.mem_ball_self hr))
    have hev_lo : ∀ᶠ z in 𝓝 z₀, -Real.pi < (a * (z - z₀)).im :=
      him_cont.eventually (Ioi_mem_nhds (by simpa using neg_lt_zero.mpr Real.pi_pos))
    have hev_hi : ∀ᶠ z in 𝓝 z₀, (a * (z - z₀)).im < Real.pi :=
      him_cont.eventually (Iio_mem_nhds (by simpa using Real.pi_pos))
    filter_upwards [hev_ball, hev_lo, hev_hi] with z hzV hlo hhi
    have hgz : g (Complex.exp (a * z)) = z := by
      have hdiv : Complex.exp (a * z) / w₀ = Complex.exp (a * (z - z₀)) := by
        simp only [w₀, ← Complex.exp_sub]
        congr 1
        ring
      simp only [g, hdiv, Complex.log_exp hlo hhi.le, mul_div_cancel_left₀ _ ha]
      ring
    obtain ⟨hden, hval⟩ := hmoeb (Complex.exp (a * z)) hzV
    change u (g (Complex.exp (a * z))) = _ at hval
    rw [hgz] at hval
    rw [hval, mul_div_cancel₀ _ hden]
  have hAn_lhs : AnalyticOnNhd ℂ (fun z ↦ (c₃ * Complex.exp (a * z) + c₄) * u z) U :=
    ((analyticOnNhd_const.mul ((analyticOnNhd_const.mul analyticOnNhd_id).cexp)).add
      analyticOnNhd_const).mul hu_an
  have hAn_rhs : AnalyticOnNhd ℂ (fun z ↦ c₁ * Complex.exp (a * z) + c₂) U :=
    (analyticOnNhd_const.mul ((analyticOnNhd_const.mul analyticOnNhd_id).cexp)).add
      analyticOnNhd_const
  have hEqOn := hAn_lhs.eqOn_of_preconnected_of_eventuallyEq hAn_rhs hUc.isPreconnected hz₀ hev_eq
  refine ⟨c₁, c₂, c₃, c₄, hdet, fun z hz ↦ ?_⟩
  have heq : (c₃ * Complex.exp (a * z) + c₄) * u z = c₁ * Complex.exp (a * z) + c₂ := hEqOn hz
  have hden : c₃ * Complex.exp (a * z) + c₄ ≠ 0 := by
    intro h0
    have h1 : c₁ * Complex.exp (a * z) + c₂ = 0 := by
      rw [h0, zero_mul] at heq
      exact heq.symm
    exact hdet (by linear_combination c₁ * h0 - c₃ * h1)
  refine ⟨hden, ?_⟩
  rw [homography_apply, eq_div_iff hden, mul_comm]
  exact heq

end Papers.arxiv_2208_04470

end
