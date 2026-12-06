module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04932.QuadraticDecoupling
public import Papers.arxiv_2209_04932.QuadraticForm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# Equidistribution of Quadratic Polynomials on Restricted Alphabets (§2.3)

Quantitative bias decay for quadratic polynomials over $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 3$ prime)
with variables restricted to subsets $S \subseteq \mathbb{Z}/p\mathbb{Z}$ of size $|S| \ge 2$,
formalizing Section 2.3 of Gowers and Karam (`arXiv:2209.04932`) under standard Lean axioms.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Section 2.3):
- Quadratic equidistribution proposition (line 382): `norm_biasSet_quad_le_of_three_le_card`,
  `norm_biasSet_quad_le_of_card_eq_two`, `norm_biasSet_quad_le`,
  `polyRankDeg_two_le_of_biasSet_ge`, `polyRankOn_quad_le_of_biasSet_ge`.

## Formalization notes

In the $|S| = 2$ case (`main.tex`, line 430), $\mathrm{rk}_S P \le \mathrm{rk}_S(P + d) + 1$ and
$\mathrm{rk}_S(Q + d) \le \mathrm{rk}_S(q + d) + 1$ fail when $q + d = 0$ because $\mathrm{rk}_S$
minimizes $\mathrm{rk}_{\deg P'}(P')$ without fixing degree $2$ (e.g. $p = 3$, $S = \{0, 1\}$,
$P = Q = X_0^2 + X_1^2$, $d = -X_0^2 - X_1^2$ gives $2 > 1$). The bound
$\mathrm{rk}_S P \le \mathrm{erk}(q) + 2$ still holds by replacing $d$ on $S^n$ with its affine
interpolant and adding $(X_0 - s_1)(X_0 - s_2)$ if the degree drops below $2$.
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2209_04932

/-! ### Equidistribution of quadratic polynomials on restricted alphabets -/

section QuadEquidistribution

private lemma norm_biasSet_const_add {p n : ℕ} [NeZero p] (t : ZMod p) (S : Finset (ZMod p))
    (c₀ : ZMod p) (g : (Fin n → ZMod p) → ZMod p) :
    ‖biasSet t S (fun x ↦ c₀ + g x)‖ = ‖biasSet t S g‖ := by
  rw [biasSet_def, biasSet_def]
  have hsum : (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), charOf p t (c₀ + g x)) =
      charOf p t c₀ * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), charOf p t (g x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ AddChar.map_add_eq_mul _ _ _
  rw [hsum, norm_mul, norm_mul, norm_charOf, one_mul, ← norm_mul]

private lemma log_four_mul_exp_mul_lt {p : ℕ} (hp : 3 ≤ p) :
    0 < Real.log (4 * Real.exp 1 * p) ∧ Real.log (4 * Real.exp 1 * p) < 4 * Real.log p := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  refine ⟨Real.log_pos (by
    have : (24 : ℝ) ≤ 4 * Real.exp 1 * p := by nlinarith [Real.exp_one_gt_d9]
    linarith), ?_⟩
  have hlt : 4 * Real.exp 1 * (p : ℝ) < (p : ℝ) ^ 4 := by
    have hp3_pow : (27 : ℝ) ≤ (p : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (by norm_num) hp3 3).trans_eq' (by norm_num)
    have h4e : 4 * Real.exp 1 < 12 := by linarith [Real.exp_one_lt_d9]
    calc 4 * Real.exp 1 * (p : ℝ) < 27 * (p : ℝ) := by nlinarith
      _ ≤ (p : ℝ) ^ 3 * (p : ℝ) := mul_le_mul_of_nonneg_right hp3_pow hp_pos.le
      _ = (p : ℝ) ^ 4 := by ring
  exact (Real.log_lt_log (by positivity) hlt).trans_eq (by rw [Real.log_pow]; norm_num)

private lemma card_filter_quad_le_two {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {a : F} (ha : a ≠ 0) (b c y : F) :
    (S.filter (fun u : F ↦ a * u ^ 2 + b * u + c = y)).card ≤ 2 := by
  by_contra hlt; push Not at hlt
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
  have hq₁ : a * u₁ ^ 2 + b * u₁ + c = y := (Finset.mem_filter.mp hu₁).2
  have hq₂ : a * u₂ ^ 2 + b * u₂ + c = y := (Finset.mem_filter.mp hu₂).2
  have hq₃ : a * u₃ ^ 2 + b * u₃ + c = y := (Finset.mem_filter.mp hu₃).2
  have hs12 : a * (u₁ + u₂) + b = 0 :=
    (mul_eq_zero.mp (by linear_combination hq₁ - hq₂)).resolve_left (sub_ne_zero.mpr h12)
  have hs13 : a * (u₁ + u₃) + b = 0 :=
    (mul_eq_zero.mp (by linear_combination hq₁ - hq₃)).resolve_left (sub_ne_zero.mpr h13)
  exact mul_ne_zero ha (sub_ne_zero.mpr h23) (by linear_combination hs12 - hs13)

private lemma norm_biasSet_diag_add_sum_mul_le {p n r : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 3 ≤ S.card) {t : ZMod p} (ht : t ≠ 0)
    (c : Fin n → ZMod p) (Q R : Fin r → MvPolynomial (Fin n) (ZMod p))
    (hQ : ∀ j, (Q j).totalDegree ≤ 1) (hR : ∀ j, (R j).totalDegree ≤ 1)
    (L₀ : MvPolynomial (Fin n) (ZMod p)) (hL₀ : L₀.totalDegree ≤ 1) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x (-diagQuad c + (∑ j : Fin r, Q j * R j) + L₀))‖ ≤
      Real.exp ((2 * (r : ℝ) + 1) * Real.log p -
        Real.pi ^ 2 * ((Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)).card : ℝ) /
          (3 * (p : ℝ) ^ 2)) := by
  classical
  let k : ℕ := 2 * r + 1
  let f₀ : (Fin n → ZMod p) → ZMod p := fun x ↦ MvPolynomial.eval x (-diagQuad c)
  let polyList : Fin k → MvPolynomial (Fin n) (ZMod p) := fun idx ↦
    if h : idx.1 < 2 * r then
      if Even idx.1 then Q ⟨idx.1 / 2, by omega⟩ else R ⟨idx.1 / 2, by omega⟩
    else L₀
  have hpoly_deg : ∀ idx : Fin k, (polyList idx).totalDegree ≤ 1 := fun idx ↦ by
    dsimp only [polyList]
    split_ifs
    · exact hQ _
    · exact hR _
    · exact hL₀
  let f : Fin k → (Fin n → ZMod p) → ZMod p := fun idx x ↦ MvPolynomial.eval x (polyList idx)
  let F : (Fin k → ZMod p) → ZMod p := fun u ↦
    (∑ j : Fin r, u ⟨2 * j.1, by omega⟩ * u ⟨2 * j.1 + 1, by omega⟩) + u ⟨2 * r, by omega⟩
  have hdecomp : (fun x : Fin n → ZMod p ↦
        MvPolynomial.eval x (-diagQuad c + (∑ j : Fin r, Q j * R j) + L₀)) =
      fun x ↦ f₀ x + F (fun idx ↦ f idx x) := by
    ext x
    have hev_sum : MvPolynomial.eval x (∑ j : Fin r, Q j * R j) =
        ∑ j : Fin r, f ⟨2 * j.1, by omega⟩ x * f ⟨2 * j.1 + 1, by omega⟩ x := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : polyList ⟨2 * j.1, by omega⟩ = Q j := by simp [polyList, even_two_mul j.1]
      have h2 : polyList ⟨2 * j.1 + 1, by omega⟩ = R j := by
        have hlt : 2 * j.1 + 1 < 2 * r := by omega
        have hodd : ¬ Even (2 * j.1 + 1) := by simp
        have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
        simp [polyList, hlt, hodd, hdiv]
      simp [f, h1, h2]
    have hL : polyList ⟨2 * r, by omega⟩ = L₀ := by simp [polyList]
    simp only [map_add, hev_sum, f₀, F, f, hL]; ring
  let suppC : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)
  have hbound_a : ∀ a : Fin k → ZMod p,
      ‖biasSet t S (fun x ↦ f₀ x + ∑ idx : Fin k, a idx * f idx x)‖ ≤
        Real.exp (-Real.pi ^ 2 * (suppC.card : ℝ) / (3 * (p : ℝ) ^ 2)) := by
    intro a
    let La : MvPolynomial (Fin n) (ZMod p) := ∑ idx : Fin k, MvPolynomial.C (a idx) * polyList idx
    have hLa_deg : La.totalDegree ≤ 1 := MvPolynomial.totalDegree_finsetSum_le fun idx _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have hc0 : (MvPolynomial.C (a idx) : MvPolynomial (Fin n) (ZMod p)).totalDegree = 0 :=
          MvPolynomial.totalDegree_C _
        have hpi := hpoly_deg idx; omega)
    let g_i : Fin n → ZMod p → ZMod p := fun i u ↦
      (-c i) * u ^ 2 + La.coeff (Finsupp.single i 1) * u
    have hfun_eq : (fun x : Fin n → ZMod p ↦ f₀ x + ∑ idx : Fin k, a idx * f idx x) =
        fun x ↦ La.coeff 0 + ∑ i : Fin n, g_i i (x i) := by
      ext x
      have h1 : (∑ idx : Fin k, a idx * f idx x) = MvPolynomial.eval x La := by
        simp [La, f, map_sum]
      rw [h1, eval_eq_affine_of_totalDegree_le_one hLa_deg x]
      simp only [f₀, map_neg, eval_diagQuad, ← Finset.sum_neg_distrib, g_i]
      rw [← add_assoc, add_comm (∑ i, -(c i * x i ^ 2)), add_assoc, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfun_eq, norm_biasSet_const_add, biasSet_sum, norm_prod]
    let hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let μ := pmfUniformFinset S hS_ne
    have hcoord : ∀ i : Fin n,
        ‖(S.card : ℂ)⁻¹ * ∑ u ∈ S, charOf p t (g_i i u)‖ ≤
          if c i ≠ 0 then Real.exp (-(1 / 3) * Real.pi ^ 2 / (p : ℝ) ^ 2) else 1 := by
      intro i; split_ifs with hci
      · let Di : PMF (ZMod p) := μ.map (g_i i)
        have hDi : ∀ y : ZMod p, (Di y).toReal ≤ 1 - 1 / 3 := fun y ↦ by
          have hmap : (Di y).toReal =
              ((S.filter (fun u ↦ g_i i u = y)).card : ℝ) * (S.card : ℝ)⁻¹ := by
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ ↦ by
              split_ifs
              · exact PMF.apply_ne_top μ u
              · exact ENNReal.zero_ne_top)]
            simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
            trans ∑ u ∈ S, if g_i i u = y then (S.card : ℝ)⁻¹ else 0
            · rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu ↦ by
                split_ifs
                · exact pmfUniformFinset_toReal_of_notMem hS_ne hu
                · rfl)]
              exact Finset.sum_congr rfl fun u hu ↦ by
                rw [eq_comm (a := y)]
                split_ifs
                · exact pmfUniformFinset_toReal_of_mem hS_ne hu
                · rfl
            · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard2 : ((S.filter (fun u ↦ g_i i u = y)).card : ℝ) ≤ 2 := by
            have hc := card_filter_quad_le_two S (neg_ne_zero.mpr hci)
              (La.coeff (Finsupp.single i 1)) 0 y
            have heq : S.filter (fun u ↦ g_i i u = y) =
                S.filter (fun u ↦ -c i * u ^ 2 + La.coeff (Finsupp.single i 1) * u + 0 = y) := by
              ext u; simp [g_i]
            rw [← heq] at hc; exact_mod_cast hc
          have hS_real : (3 : ℝ) ≤ S.card := by exact_mod_cast hS
          rw [hmap, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
        have hexp_eq : ((S.card : ℂ)⁻¹ * ∑ u ∈ S, charOf p t (g_i i u)) =
            ∑ y : ZMod p, ((Di y).toReal : ℂ) * charOf p t y := by
          have h1 : (∑ y : ZMod p, ((Di y).toReal : ℂ) * charOf p t y) =
              ∑ u : ZMod p, ((μ u).toReal : ℂ) * charOf p t (g_i i u) := by
            have hDi_y : ∀ y : ZMod p, ((Di y).toReal : ℂ) =
                ∑ u : ZMod p, if y = g_i i u then ((μ u).toReal : ℂ) else 0 := fun y ↦ by
              rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ ↦ by
                split_ifs
                · exact PMF.apply_ne_top μ u
                · exact ENNReal.zero_ne_top),
                Complex.ofReal_sum]
              exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
            simp_rw [hDi_y, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp_rw [ite_mul, zero_mul]; simp
          rw [h1, Finset.mul_sum]; symm
          refine (Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by
            rw [pmfUniformFinset_toReal_of_notMem hS_ne hu,
              Complex.ofReal_zero, zero_mul]).symm.trans
            (Finset.sum_congr rfl fun u hu ↦ by
              rw [pmfUniformFinset_toReal_of_mem hS_ne hu, Complex.ofReal_inv,
                Complex.ofReal_natCast])
        rw [hexp_eq]
        exact norm_expect_charOf_le_exp hp (c := 1 / 3) (by norm_num) Di hDi ht
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (S.card : ℝ)⁻¹ * ‖∑ u ∈ S, charOf p t (g_i i u)‖
            ≤ (S.card : ℝ)⁻¹ * ∑ u ∈ S, ‖charOf p t (g_i i u)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = (S.card : ℝ)⁻¹ * (S.card : ℝ) := by simp_rw [norm_charOf]; simp
          _ = 1 := inv_mul_cancel₀ (by positivity)
    calc ∏ i : Fin n, ‖(S.card : ℂ)⁻¹ * ∑ u ∈ S, charOf p t (g_i i u)‖
        ≤ ∏ i : Fin n, (if c i ≠ 0 then Real.exp (-(1 / 3) * Real.pi ^ 2 / (p : ℝ) ^ 2) else 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hcoord i)
      _ = ∏ _ ∈ suppC, Real.exp (-(1 / 3) * Real.pi ^ 2 / (p : ℝ) ^ 2) := by
          rw [← Finset.prod_filter]
      _ = Real.exp (-Real.pi ^ 2 * (suppC.card : ℝ) / (3 * (p : ℝ) ^ 2)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
  rw [hdecomp]
  refine (norm_biasSet_add_comp_le S f₀ f F ht
    (ε := (p : ℝ) ^ k * Real.exp (-Real.pi ^ 2 * (suppC.card : ℝ) / (3 * (p : ℝ) ^ 2)))
    (fun a ↦ (hbound_a a).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (by positivity)), one_mul]))).trans_eq ?_
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, ← Real.exp_add]
  congr 1; simp only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring

private lemma norm_biasSet_quad_le_exp_of_three_le_card {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 3 ≤ S.card)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {t : ZMod p} (ht : t ≠ 0) (c : Fin n → ZMod p) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      Real.exp ((2 * (polyRankDeg 2 (quadPart P + diagQuad c) : ℝ) + 1) * Real.log p -
        Real.pi ^ 2 * ((Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)).card : ℝ) /
          (3 * (p : ℝ) ^ 2)) := by
  have hqd_deg : (quadPart P + diagQuad c).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_quadPart_le P)
      (totalDegree_diagQuad_le c))
  obtain ⟨Q, R, hQ, hR, _, hsum⟩ :=
    (hasPolyRankDegLe_iff_of_two_le (by decide) _ (quadPart P + diagQuad c)).mp
      (hasPolyRankDegLe_polyRankDeg hqd_deg)
  have hL₀ : (linPart P + constPart P).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_linPart_le P)
      ((totalDegree_constPart_le P).trans (by decide)))
  have hP_eq : P = -diagQuad c + (∑ j, Q j * R j) + (linPart P + constPart P) := by
    rw [← hsum]; nth_rw 1 [eq_quadPart_add_linPart_add_constPart hP]; ring
  nth_rw 1 [hP_eq]
  exact norm_biasSet_diag_add_sum_mul_le hp hS ht c Q R
    (fun j ↦ Nat.le_of_lt_succ (hQ j)) (fun j ↦ Nat.le_of_lt_succ (hR j)) _ hL₀

private lemma polyRankDeg_two_le_add_diagSupport {p n : ℕ} [Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2) (c : Fin n → ZMod p) :
    polyRankDeg 2 P ≤ polyRankDeg 2 (quadPart P + diagQuad c) +
      (Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)).card + 1 := by
  classical
  have hP_eq : P = (quadPart P + diagQuad c) + (-diagQuad c + (linPart P + constPart P)) := by
    nth_rw 1 [eq_quadPart_add_linPart_add_constPart hP]; ring
  have h1 : (quadPart P + diagQuad c).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_quadPart_le P)
      (totalDegree_diagQuad_le c))
  have hlin : (linPart P + constPart P).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_linPart_le P)
      ((totalDegree_constPart_le P).trans (by decide)))
  have hneg : (-diagQuad c).totalDegree ≤ 2 := by
    simpa [MvPolynomial.totalDegree_neg] using totalDegree_diagQuad_le c
  have h2 : (-diagQuad c + (linPart P + constPart P)).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hneg (hlin.trans (by decide)))
  calc polyRankDeg 2 P
      ≤ polyRankDeg 2 (quadPart P + diagQuad c) +
          polyRankDeg 2 (-diagQuad c + (linPart P + constPart P)) := by
        nth_rw 1 [hP_eq]; exact polyRankDeg_add_le (by decide) h1 h2
    _ ≤ polyRankDeg 2 (quadPart P + diagQuad c) +
          (polyRankDeg 2 (-diagQuad c) + polyRankDeg 2 (linPart P + constPart P)) :=
        Nat.add_le_add_left (polyRankDeg_add_le (by decide) hneg (hlin.trans (by decide))) _
    _ ≤ polyRankDeg 2 (quadPart P + diagQuad c) +
          (Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)).card + 1 := by
        rw [polyRankDeg_neg]
        have hd := polyRankDeg_two_diagQuad_le c
        have hl := polyRankDeg_of_totalDegree_lt (d := 2) (by decide) (hlin.trans_lt (by decide))
        omega

/-- Quadratic equidistribution for $|S| \ge 3$ (`main.tex`, Proposition line 382). -/
theorem norm_biasSet_quad_le_of_three_le_card {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 3 ≤ S.card)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      3 * Real.exp (-(polyRankDeg 2 P : ℝ) / (2 ^ 8 * (p : ℝ) ^ 4 * (Real.log p) ^ 2)) := by
  let hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  have hlog_gt_one : 1 < Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.trans (by norm_num)).trans_le hp3)
  set K : ℝ := (polyRankDeg 2 P : ℝ)
  set D : ℝ := 2 ^ 8 * (p : ℝ) ^ 4 * (Real.log p) ^ 2
  have hD_pos : 0 < D := by positivity
  by_cases hK_small : K ≤ D
  · have hexp_ge : 1 ≤ 3 * Real.exp (-K / D) := by
      have h1 : -1 ≤ -K / D := by rw [neg_div, neg_le_neg_iff, div_le_one hD_pos]; exact hK_small
      have h2 : (3 : ℝ)⁻¹ ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      calc (1 : ℝ) = 3 * 3⁻¹ := by norm_num
        _ ≤ 3 * Real.exp (-1) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ 3 * Real.exp (-K / D) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
    exact (norm_biasSet_le_one t hS_ne _).trans hexp_ge
  push Not at hK_small
  obtain ⟨hlog4ep_pos, hlog4ep⟩ := log_four_mul_exp_mul_lt hp
  set r : ℝ := (quadEssentialRank (quadPart P) : ℝ)
  by_cases hr_big : Real.pi ^ 2 * K / (32 * (p : ℝ) ^ 2 * Real.log p) ≤ r
  · refine (norm_biasSet_le_of_quadEssentialRank hp (by omega) hP ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hpi4 : (48 : ℝ) ≤ Real.pi ^ 4 := by
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
    have hden_pos : 0 < 96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p) := by positivity
    have hneg_eq : -Real.pi ^ 2 * r / (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) =
        -(Real.pi ^ 2 * r / (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p))) := by ring
    rw [hneg_eq, neg_div, neg_le_neg_iff]
    calc K / D = 48 * K / (12288 * (p : ℝ) ^ 4 * (Real.log p) ^ 2) := by
          simp only [D]; field_simp; ring
      _ ≤ Real.pi ^ 4 * K / (3072 * (p : ℝ) ^ 4 * Real.log p * Real.log (4 * Real.exp 1 * p)) := by
          have hden : 3072 * (p : ℝ) ^ 4 * Real.log p * Real.log (4 * Real.exp 1 * p) ≤
              12288 * (p : ℝ) ^ 4 * (Real.log p) ^ 2 := by
            have := hlog4ep.le; nlinarith [sq_nonneg (p : ℝ), sq_nonneg (Real.log p)]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hpi4 (Nat.cast_nonneg _)) (by positivity) hden
      _ = Real.pi ^ 2 * (Real.pi ^ 2 * K / (32 * (p : ℝ) ^ 2 * Real.log p)) /
            (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) := by field_simp; ring
      _ ≤ Real.pi ^ 2 * r / (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_big (sq_nonneg Real.pi))
            hden_pos.le
  · push Not at hr_big
    obtain ⟨c, hc⟩ := exists_diagQuad_polyRankDeg_eq (quadPart P)
    let s : ℕ := (Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)).card
    have hK_le : K ≤ r + (s : ℝ) + 1 := by
      have hnat : polyRankDeg 2 P ≤ quadEssentialRank (quadPart P) + s + 1 := by
        simpa [hc, s] using polyRankDeg_two_le_add_diagSupport hP c
      exact (Nat.cast_le.mpr hnat).trans_eq (by push_cast; rfl)
    have hp2 : (9 : ℝ) ≤ (p : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (by norm_num) hp3 2).trans_eq' (by norm_num)
    have hp4 : (81 : ℝ) ≤ (p : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by norm_num) hp3 4).trans_eq' (by norm_num)
    have hlog2 : (1 : ℝ) ≤ (Real.log p) ^ 2 := by nlinarith
    have hK256 : 256 * (p : ℝ) ^ 4 * (Real.log p) ^ 2 < K := by
      norm_num [D] at hK_small; exact hK_small
    have hK_gt_20736 : 20736 < K := by
      calc (20736 : ℝ) = 256 * 81 * 1 := by norm_num
        _ ≤ 256 * (p : ℝ) ^ 4 * (Real.log p) ^ 2 := by nlinarith
        _ < K := hK256
    have hr_lt_K4 : r < K / 4 := by
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hden : 288 < 32 * (p : ℝ) ^ 2 * Real.log p := by nlinarith
      have h1 : Real.pi ^ 2 * K < 16 * K := mul_lt_mul_of_pos_right hpi2 (by linarith)
      have h2 := div_lt_div_of_pos_left (a := 16 * K) (by linarith) (by norm_num) hden
      have h3 := div_lt_div_of_pos_right h1 (by positivity : 0 < 32 * (p : ℝ) ^ 2 * Real.log p)
      linarith
    have hs_ge : K / 2 ≤ (s : ℝ) := by linarith
    have hlog_lt : Real.log p < Real.pi ^ 2 * K / (48 * (p : ℝ) ^ 2) := by
      have h1 : 2304 * (p : ℝ) ^ 2 * Real.log p < K := by
        have hsub : 9 * Real.log p ≤ (p : ℝ) ^ 2 * (Real.log p) ^ 2 := by nlinarith
        have hmul : 2304 * (p : ℝ) ^ 2 * Real.log p ≤ 256 * (p : ℝ) ^ 4 * (Real.log p) ^ 2 := by
          calc 2304 * (p : ℝ) ^ 2 * Real.log p = 256 * (p : ℝ) ^ 2 * (9 * Real.log p) := by ring
            _ ≤ 256 * (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * (Real.log p) ^ 2) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = 256 * (p : ℝ) ^ 4 * (Real.log p) ^ 2 := by ring
        linarith
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    have hexp_bound : (2 * r + 1) * Real.log p - Real.pi ^ 2 * (s : ℝ) / (3 * (p : ℝ) ^ 2) ≤
        -K / D := by
      have h2r : 2 * r * Real.log p < Real.pi ^ 2 * K / (16 * (p : ℝ) ^ 2) := by
        rw [show 2 * r * Real.log p = r * (2 * Real.log p) by ring]
        exact (mul_lt_mul_of_pos_right hr_big (by positivity)).trans_eq (by field_simp; ring)
      have hs_term : Real.pi ^ 2 * (K / 2) / (3 * (p : ℝ) ^ 2) ≤
          Real.pi ^ 2 * (s : ℝ) / (3 * (p : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_ge (sq_nonneg Real.pi))
          (by positivity)
      have hsum : (2 * r + 1) * Real.log p - Real.pi ^ 2 * (s : ℝ) / (3 * (p : ℝ) ^ 2) <
          -(Real.pi ^ 2 * K / (12 * (p : ℝ) ^ 2)) :=
        (by linarith : (2 * r + 1) * Real.log p - Real.pi ^ 2 * (s : ℝ) / (3 * (p : ℝ) ^ 2) <
          Real.pi ^ 2 * K / (16 * (p : ℝ) ^ 2) + Real.pi ^ 2 * K / (48 * (p : ℝ) ^ 2) -
            Real.pi ^ 2 * (K / 2) / (3 * (p : ℝ) ^ 2)).trans_eq (by ring)
      have htail : -(Real.pi ^ 2 * K / (12 * (p : ℝ) ^ 2)) ≤ -K / D := by
        rw [neg_div, neg_le_neg_iff]
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hden : 12 * (p : ℝ) ^ 2 ≤ D := by
          have hsub : 12 ≤ 256 * (p : ℝ) ^ 2 * (Real.log p) ^ 2 := by nlinarith
          exact (mul_le_mul_of_nonneg_right hsub (sq_nonneg _)).trans_eq (by simp only [D]; ring)
        exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden
      linarith
    have hb := norm_biasSet_quad_le_exp_of_three_le_card hp hS hP ht c
    rw [hc] at hb
    calc ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖
        ≤ Real.exp ((2 * r + 1) * Real.log p - Real.pi ^ 2 * (s : ℝ) / (3 * (p : ℝ) ^ 2)) := hb
      _ ≤ Real.exp (-K / D) := Real.exp_le_exp.mpr hexp_bound
      _ ≤ 3 * Real.exp (-K / D) := by linarith [Real.exp_pos (-K / D)]

private lemma polyRankOn_le_quadEssentialRank_add_two {p n : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : S.card = 2)
    {P Q : MvPolynomial (Fin n) (ZMod p)} (hPQ : AgreesOn S P Q)
    (hQdeg : Q.totalDegree ≤ P.totalDegree) (hQ2 : Q.totalDegree = 2) :
    polyRankOn S P ≤ quadEssentialRank (quadPart Q) + 2 := by
  classical
  obtain ⟨s₁, s₂, hsne, rfl⟩ := Finset.card_eq_two.mp hS
  have hn : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hQC : Q = MvPolynomial.C (Q.coeff 0) := by
      ext m; have hm0 : m = 0 := Subsingleton.elim _ _; subst hm0; simp
    rw [hQC, MvPolynomial.totalDegree_C] at hQ2; omega
  let i₀ : Fin n := ⟨0, hn⟩
  let q := quadPart Q; let l := linPart Q; let c₀ := constPart Q
  obtain ⟨c_opt, hc_opt⟩ := exists_diagQuad_polyRankDeg_eq q
  let L_d : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, MvPolynomial.C (c_opt i) *
      (MvPolynomial.C (s₁ + s₂) * MvPolynomial.X i - MvPolynomial.C (s₁ * s₂))
  have hX_le : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 :=
    fun i ↦ by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
  have hLd_deg : L_d.totalDegree ≤ 1 := MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have hc1 : (MvPolynomial.C (c_opt i) : MvPolynomial (Fin n) (ZMod p)).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have hsub : (MvPolynomial.C (s₁ + s₂) * MvPolynomial.X i - MvPolynomial.C (s₁ * s₂) :
          MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX_le i))
          (by rw [MvPolynomial.totalDegree_C]; exact zero_le_one))
      omega)
  have hd_agrees : AgreesOn {s₁, s₂} (diagQuad c_opt) L_d := by
    rw [agreesOn_iff]; intro x hx
    simp only [eval_diagQuad, L_d, map_sum, map_mul, map_sub,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rcases Finset.mem_insert.mp (hx i) with h1 | h2
    · rw [h1]; ring
    · rw [Finset.mem_singleton.mp h2]; ring
  let Q₁ : MvPolynomial (Fin n) (ZMod p) := (q + diagQuad c_opt) + (l + c₀ - L_d)
  have hQ₁_agrees : AgreesOn {s₁, s₂} P Q₁ := by
    refine agreesOn_trans hPQ (agreesOn_iff.mpr fun x hx ↦ ?_)
    have hQ_eq : Q = q + l + c₀ := eq_quadPart_add_linPart_add_constPart hQ2.le
    conv_lhs => rw [hQ_eq]
    have hd := agreesOn_iff.mp hd_agrees x hx
    simp only [Q₁, map_add, map_sub]; rw [hd]; ring
  have haff_deg : (l + c₀ - L_d).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (totalDegree_linPart_le Q) ((totalDegree_constPart_le Q).trans zero_le_one))) hLd_deg)
  have hqd_deg : (q + diagQuad c_opt).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_quadPart_le Q)
      (totalDegree_diagQuad_le c_opt))
  have hQ₁_deg : Q₁.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hqd_deg (haff_deg.trans (by decide)))
  have hQ₁_rank : polyRankDeg 2 Q₁ ≤ quadEssentialRank q + 1 := by
    calc polyRankDeg 2 Q₁ ≤ polyRankDeg 2 (q + diagQuad c_opt) + polyRankDeg 2 (l + c₀ - L_d) :=
          polyRankDeg_add_le (by decide) hqd_deg (haff_deg.trans (by decide))
      _ ≤ quadEssentialRank q + 1 := by
          rw [hc_opt]; exact Nat.add_le_add_left
            (polyRankDeg_of_totalDegree_lt (d := 2) (by decide) (haff_deg.trans_lt (by decide))) _
  rcases eq_or_lt_of_le hQ₁_deg with hQ₁_eq2 | hQ₁_lt2
  · calc polyRankOn {s₁, s₂} P ≤ polyRank Q₁ := polyRankOn_le_of_agreesOn (by omega) hQ₁_agrees
      _ = polyRankDeg 2 Q₁ := by rw [polyRank_def, hQ₁_eq2]
      _ ≤ quadEssentialRank q + 2 := by omega
  · let lin₁ : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.X i₀ - MvPolynomial.C s₁
    let lin₂ : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.X i₀ - MvPolynomial.C s₂
    let Q₂ : MvPolynomial (Fin n) (ZMod p) := lin₁ * lin₂ + Q₁
    have hlin₁ : lin₁.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hX_le i₀) (by rw [MvPolynomial.totalDegree_C]; exact zero_le_one))
    have hlin₂ : lin₂.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hX_le i₀) (by rw [MvPolynomial.totalDegree_C]; exact zero_le_one))
    have hQ₂_le : Q₂.totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by omega)) hQ₁_lt2.le)
    have hQ₂_ge : 2 ≤ Q₂.totalDegree := by
      let m₂ : Fin n →₀ ℕ := Finsupp.single i₀ 2
      have hm₂_sum : (∑ i ∈ m₂.support, m₂ i) = 2 := by rw [← Finsupp.degree_apply]; simp [m₂]
      have hQ₁_coeff : Q₁.coeff m₂ = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by omega)
      have h2eq : (Finsupp.single i₀ 1 : Fin n →₀ ℕ) + Finsupp.single i₀ 1 = m₂ := by
        ext w; by_cases hw : w = i₀ <;> simp [m₂, hw]
      have hexp : lin₁ * lin₂ =
          MvPolynomial.monomial m₂ 1 - MvPolynomial.C (s₁ + s₂) * MvPolynomial.X i₀ +
            MvPolynomial.C (s₁ * s₂) := by
        have hX2 : (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod p)) ^ 2 =
            MvPolynomial.monomial m₂ 1 := by
          rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, h2eq]
        calc (MvPolynomial.X i₀ - MvPolynomial.C s₁) * (MvPolynomial.X i₀ - MvPolynomial.C s₂)
            = MvPolynomial.X i₀ ^ 2 - (MvPolynomial.C s₁ + MvPolynomial.C s₂) * MvPolynomial.X i₀ +
                MvPolynomial.C s₁ * MvPolynomial.C s₂ := by ring
          _ = MvPolynomial.monomial m₂ 1 - MvPolynomial.C (s₁ + s₂) * MvPolynomial.X i₀ +
                MvPolynomial.C (s₁ * s₂) := by rw [hX2, ← map_add, ← map_mul]
      have hne1 : m₂ ≠ Finsupp.single i₀ 1 := fun h ↦ by
        have := DFunLike.congr_fun h i₀; simp [m₂] at this
      have hne0 : m₂ ≠ 0 := fun h ↦ by
        have := DFunLike.congr_fun h i₀; simp [m₂] at this
      have hcoeff_prod : (lin₁ * lin₂).coeff m₂ = 1 := by
        rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        change
          (MvPolynomial.monomial m₂ 1 - MvPolynomial.C (s₁ + s₂) * MvPolynomial.X i₀).coeff m₂ +
            (MvPolynomial.C (s₁ * s₂)).coeff m₂ = 1
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne1),
          MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne0)]
        ring
      have hcoeff_Q₂ : Q₂.coeff m₂ = 1 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        change (lin₁ * lin₂).coeff m₂ + Q₁.coeff m₂ = 1
        rw [hcoeff_prod, hQ₁_coeff, add_zero]
      exact hm₂_sum ▸ MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_Q₂]; exact one_ne_zero))
    have hQ₂_agrees : AgreesOn {s₁, s₂} P Q₂ := by
      refine agreesOn_trans hQ₁_agrees (agreesOn_iff.mpr fun x hx ↦ ?_)
      have hzero : MvPolynomial.eval x (lin₁ * lin₂) = 0 := by
        simp only [lin₁, lin₂, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        rcases Finset.mem_insert.mp (hx i₀) with h1 | h2
        · rw [h1]; ring
        · rw [Finset.mem_singleton.mp h2]; ring
      simp [Q₂, hzero]
    have hQ₂_rank : polyRankDeg 2 Q₂ ≤ 2 := by
      rw [polyRankDeg_le_iff hQ₂_le, hasPolyRankDegLe_iff_of_two_le (by decide)]
      refine ⟨![lin₁, Q₁], ![lin₂, 1], ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact hlin₁.trans_lt (by decide)
        · exact hQ₁_lt2
      · intro i; fin_cases i
        · exact hlin₂.trans_lt (by decide)
        · simp
      · intro i; fin_cases i <;> simp <;> omega
      · simp [Fin.sum_univ_two, Q₂]
    calc polyRankOn {s₁, s₂} P ≤ polyRank Q₂ := polyRankOn_le_of_agreesOn (by omega) hQ₂_agrees
      _ = polyRankDeg 2 Q₂ := by rw [polyRank_def, le_antisymm hQ₂_le hQ₂_ge]
      _ ≤ 2 := hQ₂_rank
      _ ≤ quadEssentialRank q + 2 := Nat.le_add_left 2 _

/-- Quadratic equidistribution for $|S| = 2$ (`main.tex`, Proposition line 382). -/
theorem norm_biasSet_quad_le_of_card_eq_two {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : S.card = 2)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      3 * Real.exp (-((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p)) := by
  let hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  have hlog_gt_one : 1 < Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.trans (by norm_num)).trans_le hp3)
  by_cases hrk_le : polyRankOn S P ≤ 2
  · have hexp_nonneg : 0 ≤ -((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p) := by
      have : (polyRankOn S P : ℝ) ≤ 2 := by exact_mod_cast hrk_le
      exact div_nonneg (by linarith) (by positivity)
    calc ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖
        ≤ 1 := norm_biasSet_le_one t hS_ne _
      _ ≤ 3 * 1 := by norm_num
      _ ≤ 3 * Real.exp (-((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp hexp_nonneg) (by norm_num)
  push Not at hrk_le
  obtain ⟨Q, hQdegP, hPQ, hQrank⟩ := exists_polyRankOn S P
  have hQdeg2 : Q.totalDegree ≤ 2 := hQdegP.trans hP
  rw [biasSet_congr t S fun x hx ↦ agreesOn_iff.mp hPQ x hx]
  rcases Nat.lt_trichotomy Q.totalDegree 1 with hdeg0 | hdeg1 | hdeg1_gt
  · have hQ0 : Q.totalDegree = 0 := by omega
    rw [← hQrank, polyRank_def, hQ0, polyRankDeg_zero_deg] at hrk_le; omega
  · let l : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      ∑ i : Fin n, Q.coeff (Finsupp.single i 1) • LinearMap.proj i
    have hl_poly : linearFormToMvPolynomial l = linPart Q := by
      rw [linearFormToMvPolynomial_def, linPart_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by congr 1; simp [l, Pi.single_apply]
    have hevQ : ∀ x : Fin n → ZMod p, MvPolynomial.eval x Q = Q.coeff 0 + l x := fun x ↦ by
      rw [eval_eq_affine_of_totalDegree_le_one hdeg1.le x]
      congr 1; rw [← eval_linearFormToMvPolynomial l x, hl_poly, linPart_eq_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hpull : ‖biasSet t S (fun x ↦ MvPolynomial.eval x Q)‖ = ‖biasSet t S l‖ := by
      simp_rw [hevQ]; exact norm_biasSet_const_add t S (Q.coeff 0) l
    have hlin_rank : linearFormRank l = polyRankOn S P := by
      rw [linearFormRank_eq_polyRankDeg_one, hl_poly]
      have hsame : polyRankDeg 1 (linPart Q) = polyRankDeg 1 Q := by
        rw [polyRankDeg_one_eq_card_support (totalDegree_linPart_le Q),
          polyRankDeg_one_eq_card_support hdeg1.le]
        congr 1; ext i; simp [linPart_def, MvPolynomial.coeff_homogeneousComponent]
      rw [hsame, ← hQrank, polyRank_def, hdeg1]
    let μ := pmfUniformFinset S hS_ne
    have hμ : ∀ u : ZMod p, (μ u).toReal ≤ 1 - 1 / 2 := fun u ↦ by
      by_cases hu : u ∈ S
      · rw [pmfUniformFinset_toReal_of_mem hS_ne hu, hS]; norm_num
      · rw [pmfUniformFinset_toReal_of_notMem hS_ne hu]; norm_num
    have hlin_bound := norm_biasPMF_linearForm_le_exp hp (c := 1 / 2) (by norm_num) μ hμ l ht
    rw [← biasSet_eq_biasPMF_uniform t hS_ne l, hlin_rank] at hlin_bound
    rw [hpull]
    refine hlin_bound.trans ?_
    calc Real.exp (-(1 / 2) * Real.pi ^ 2 * (polyRankOn S P : ℝ) / (p : ℝ) ^ 2)
        ≤ Real.exp (-((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p)) := by
          refine Real.exp_le_exp.mpr ?_
          have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          have hrk_pos : (0 : ℝ) ≤ (polyRankOn S P : ℝ) := Nat.cast_nonneg _
          have h1 : ((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p) ≤
              (polyRankOn S P : ℝ) / (64 * (p : ℝ) ^ 2) := by
            calc ((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p)
                ≤ (polyRankOn S P : ℝ) / (64 * (p : ℝ) ^ 2 * Real.log p) :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ ≤ (polyRankOn S P : ℝ) / (64 * (p : ℝ) ^ 2 * 1) :=
                  div_le_div_of_nonneg_left hrk_pos (by positivity) (by nlinarith)
              _ = (polyRankOn S P : ℝ) / (64 * (p : ℝ) ^ 2) := by ring
          have h2 : (polyRankOn S P : ℝ) / (64 * (p : ℝ) ^ 2) ≤
              (1 / 2) * Real.pi ^ 2 * (polyRankOn S P : ℝ) / (p : ℝ) ^ 2 :=
            div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
          have hneg1 : -(1 / 2) * Real.pi ^ 2 * (polyRankOn S P : ℝ) / (p : ℝ) ^ 2 =
              -((1 / 2) * Real.pi ^ 2 * (polyRankOn S P : ℝ) / (p : ℝ) ^ 2) := by ring
          rw [hneg1, neg_div, neg_le_neg_iff]; exact h1.trans h2
      _ ≤ 3 * Real.exp (-((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p)) := by
          linarith [Real.exp_pos (-((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p))]
  · have hQ2 : Q.totalDegree = 2 := by omega
    have hrk_le_erk := polyRankOn_le_quadEssentialRank_add_two hS hPQ hQdegP hQ2
    obtain ⟨hlog4ep_pos, hlog4ep⟩ := log_four_mul_exp_mul_lt hp
    refine (norm_biasSet_le_of_quadEssentialRank hp (by omega) hQdeg2 ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hsub_le : (polyRankOn S P : ℝ) - 2 ≤ (quadEssentialRank (quadPart Q) : ℝ) := by
      have : (polyRankOn S P : ℝ) ≤ (quadEssentialRank (quadPart Q) : ℝ) + 2 := by
        exact_mod_cast hrk_le_erk
      linarith
    have hsub_nonneg : (0 : ℝ) ≤ (polyRankOn S P : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (polyRankOn S P : ℝ) := by exact_mod_cast hrk_le.le
      linarith
    have hneg_eq : -Real.pi ^ 2 * (quadEssentialRank (quadPart Q) : ℝ) /
        (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) =
        -(Real.pi ^ 2 * (quadEssentialRank (quadPart Q) : ℝ) /
          (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p))) := by ring
    rw [hneg_eq, neg_div, neg_le_neg_iff]
    calc ((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p)
        = 6 * ((polyRankOn S P : ℝ) - 2) / (384 * (p : ℝ) ^ 2 * Real.log p) := by ring
      _ ≤ Real.pi ^ 2 * (quadEssentialRank (quadPart Q) : ℝ) /
            (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity)
            (by nlinarith [sq_nonneg (p : ℝ)])

/-- Equidistribution of high-rank quadratic polynomials on subsets
$S \subseteq \mathbb{Z}/p\mathbb{Z}$ of size $|S| \ge 2$ (`main.tex`, Proposition line 382). -/
theorem norm_biasSet_quad_le {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (_hS : 2 ≤ S.card)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {t : ZMod p} (ht : t ≠ 0) :
    (3 ≤ S.card → ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      3 * Real.exp (-(polyRankDeg 2 P : ℝ) / (2 ^ 8 * (p : ℝ) ^ 4 * (Real.log p) ^ 2))) ∧
    (S.card = 2 → ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      3 * Real.exp (-((polyRankOn S P : ℝ) - 2) / (64 * (p : ℝ) ^ 2 * Real.log p))) :=
  ⟨fun h3 ↦ norm_biasSet_quad_le_of_three_le_card hp h3 hP ht,
   fun h2 ↦ norm_biasSet_quad_le_of_card_eq_two hp h2 hP ht⟩

/-- Inverse degree-$2$ rank bound for $|S| \ge 3$ when `biasSet` has modulus at least
$\varepsilon > 0$. -/
theorem polyRankDeg_two_le_of_biasSet_ge {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 3 ≤ S.card)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {t : ZMod p} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖) :
    (polyRankDeg 2 P : ℝ) ≤ 2 ^ 8 * (p : ℝ) ^ 4 * (Real.log p) ^ 2 * Real.log (3 / ε) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog_pos : 0 < Real.log p := Real.log_pos (by linarith)
  set D : ℝ := 2 ^ 8 * (p : ℝ) ^ 4 * (Real.log p) ^ 2
  have hD_pos : 0 < D := by positivity
  have h1 : ε / 3 ≤ Real.exp (-(polyRankDeg 2 P : ℝ) / D) := by
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact hbias.trans (norm_biasSet_quad_le_of_three_le_card hp hS hP ht)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp, show ε / 3 = (3 / ε)⁻¹ by field_simp, Real.log_inv,
    neg_div, neg_le_neg_iff, div_le_iff₀ hD_pos] at h2
  linarith

/-- Inverse restricted-rank bound for $|S| = 2$ when `biasSet` has modulus at least
$\varepsilon > 0$. -/
theorem polyRankOn_quad_le_of_biasSet_ge {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : S.card = 2)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {t : ZMod p} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖) :
    (polyRankOn S P : ℝ) ≤ 2 + 64 * (p : ℝ) ^ 2 * Real.log p * Real.log (3 / ε) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog_pos : 0 < Real.log p := Real.log_pos (by linarith)
  set D : ℝ := 64 * (p : ℝ) ^ 2 * Real.log p
  have hD_pos : 0 < D := by positivity
  have h1 : ε / 3 ≤ Real.exp (-((polyRankOn S P : ℝ) - 2) / D) := by
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact hbias.trans (norm_biasSet_quad_le_of_card_eq_two hp hS hP ht)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp, show ε / 3 = (3 / ε)⁻¹ by field_simp, Real.log_inv,
    neg_div, neg_le_neg_iff, div_le_iff₀ hD_pos] at h2
  linarith

end QuadEquidistribution

end Papers.arxiv_2209_04932
