module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2211_16291.TransferAlgebra

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.FieldTheory.RatFunc.Map

/-!
# Connecting Near Pole–Zero Cancellation to Small Jordan Blocks (`arxiv.tex` Section 6)

This module formalizes Section 6 of `arxiv.tex` (lines 1244–1312) connecting near pole–zero
cancellations of a SISO transfer function to small partial-fraction Jordan-block coefficients:

1. **Simple-pole Bezout residue (`arxiv.tex` Section 6 first lemma, compiled Lemma 5)**:
   `lemma_simple_pole_bezout_residue`, `lemma_simple_pole_bezout_residue_norm_lt`,
   `ratFuncRealToComplex`, `ratFuncRealToComplex_transferMatrix`, and
   `siso_simple_pole_bezout_residue`.
2. **Rouché's theorem on a disc (`arxiv.tex` Section 6, Rouché's theorem)**:
   `theorem_rouche_disc` and `theorem_rouche_disc_symm`.
3. **Small Jordan block implies near pole–zero cancellation (`arxiv.tex` Section 6 second lemma,
   compiled Lemma 6)**: `exists_pole_separation_of_ne_zero` and the repaired
   `lemma_near_pole_zero_cancellation`.
4. **Source erratum counterexample (Erratum 3)**:
   `lemma_near_pole_zero_cancellation_erratum_u_zero`.
-/

@[expose] public section

noncomputable section

open Complex Metric Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Simple-Pole Bezout Residue Decomposition -/

section BezoutResidue

private lemma eval_ne_zero_of_isCoprime_X_sub_C {q : ℂ[X]} {a : ℂ}
    (hq : IsCoprime q (Polynomial.X - Polynomial.C a)) : q.eval a ≠ 0 := by
  intro h0
  obtain ⟨u, v, huv⟩ := hq
  have hev := congrArg (Polynomial.eval a) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, mul_zero, add_zero, h0, Polynomial.eval_one] at hev
  exact zero_ne_one hev

private lemma isCoprime_X_sub_C_of_eval_ne_zero {q : ℂ[X]} {a : ℂ} (hq : q.eval a ≠ 0) :
    IsCoprime q (Polynomial.X - Polynomial.C a) := by
  obtain ⟨s, hs⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := q) (a := a)
  have hsub : q - (Polynomial.X - Polynomial.C a) * s = Polynomial.C (q.eval a) := by
    linear_combination hs
  refine ⟨Polynomial.C (q.eval a)⁻¹, -(Polynomial.C (q.eval a)⁻¹ * s), ?_⟩
  calc Polynomial.C (q.eval a)⁻¹ * q +
        -(Polynomial.C (q.eval a)⁻¹ * s) * (Polynomial.X - Polynomial.C a)
      = Polynomial.C (q.eval a)⁻¹ * (q - (Polynomial.X - Polynomial.C a) * s) := by ring
    _ = Polynomial.C (q.eval a)⁻¹ * Polynomial.C (q.eval a) := by rw [hsub]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hq, Polynomial.C_1]

/-- **`arxiv.tex` Section 6 first lemma (compiled Lemma 5, simple-pole Bezout residue)**:
for `G(s) = ((s - q_i) * n(s)) / ((s - p_i) * d(s))` with `n` coprime to `d` and `s - p_i`, and
`d` coprime to `s - p_i`, Bezout's identity yields `a * d + b * (s - p_i) = 1` with `deg a ≤ 0` and
`deg b < deg d`, polynomial division `n * a = f * (s - p_i) + C r` with `r ≠ 0`, and the partial
fraction identity `G(s) = ((p_i - q_i) * r) / (s - p_i) + e(s) / d(s)` where
`e = n * (s - q_i) * b + n * a * d + C (p_i - q_i) * f * d` satisfies
`IsCoprime e d ↔ IsCoprime (X - C q_i) d`. -/
theorem lemma_simple_pole_bezout_residue (p_i q_i : ℂ) (n d : ℂ[X])
    (hnd : IsCoprime n d)
    (hnp : IsCoprime n (Polynomial.X - Polynomial.C p_i))
    (hdp : IsCoprime d (Polynomial.X - Polynomial.C p_i)) :
    ∃ (a b f : ℂ[X]) (r : ℂ),
      a * d + b * (Polynomial.X - Polynomial.C p_i) = 1 ∧
      a.degree ≤ 0 ∧ b.degree < d.degree ∧
      n * a = f * (Polynomial.X - Polynomial.C p_i) + Polynomial.C r ∧ r ≠ 0 ∧
      let e := n * (Polynomial.X - Polynomial.C q_i) * b + n * a * d +
        Polynomial.C (p_i - q_i) * f * d
      (algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C q_i) * n) /
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C p_i) * d) =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C ((p_i - q_i) * r)) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C p_i) +
        algebraMap ℂ[X] (RatFunc ℂ) e / algebraMap ℂ[X] (RatFunc ℂ) d) ∧
      (IsCoprime e d ↔ IsCoprime (Polynomial.X - Polynomial.C q_i) d) := by
  have hd_ev : d.eval p_i ≠ 0 := eval_ne_zero_of_isCoprime_X_sub_C hdp
  have hn_ev : n.eval p_i ≠ 0 := eval_ne_zero_of_isCoprime_X_sub_C hnp
  have hd_ne : d ≠ 0 := fun h ↦ hd_ev (by simp [h])
  let a : ℂ[X] := Polynomial.C (d.eval p_i)⁻¹
  have hroot : (1 - a * d).IsRoot p_i := by
    simp [a, Polynomial.IsRoot, inv_mul_cancel₀ hd_ev]
  obtain ⟨b, hb_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hbez : a * d + b * (Polynomial.X - Polynomial.C p_i) = 1 := by
    linear_combination -hb_eq
  have hbdeg : b.degree < d.degree := by
    by_cases hb0 : b = 0
    · rw [hb0, Polynomial.degree_zero]
      exact WithBot.bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hd_ne)
    · have hbeq : b * (Polynomial.X - Polynomial.C p_i) = 1 - a * d := by linear_combination hbez
      have had_deg : (a * d).degree = d.degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero hd_ev), zero_add]
      have hsub_le : (b * (Polynomial.X - Polynomial.C p_i)).degree ≤ d.degree := by
        rw [hbeq]
        exact (Polynomial.degree_sub_le 1 (a * d)).trans
          (max_le (by rw [Polynomial.degree_one]; exact Polynomial.zero_le_degree_iff.mpr hd_ne)
            had_deg.le)
      have hnat := Polynomial.natDegree_le_natDegree hsub_le
      rw [Polynomial.natDegree_mul hb0 (Polynomial.X_sub_C_ne_zero p_i),
        Polynomial.natDegree_X_sub_C] at hnat
      exact Polynomial.degree_lt_degree (by omega)
  let f : ℂ[X] := (n * a) /ₘ (Polynomial.X - Polynomial.C p_i)
  let r : ℂ := (n * a).eval p_i
  have hna_eq : n * a = f * (Polynomial.X - Polynomial.C p_i) + Polynomial.C r := by
    have hdiv := Polynomial.modByMonic_add_div (n * a) (Polynomial.X - Polynomial.C p_i)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv; linear_combination -hdiv
  have hr_ne : r ≠ 0 := by
    simp only [r, a, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hn_ev (inv_ne_zero hd_ev)
  refine ⟨a, b, f, r, hbez, Polynomial.degree_C_le, hbdeg, hna_eq, hr_ne, ?_⟩
  dsimp only
  set e : ℂ[X] := n * (Polynomial.X - Polynomial.C q_i) * b + n * a * d +
    Polynomial.C (p_i - q_i) * f * d
  have hpoly_id : (Polynomial.X - Polynomial.C q_i) * n =
      Polynomial.C ((p_i - q_i) * r) * d + (Polynomial.X - Polynomial.C p_i) * e := by
    simp only [e, map_sub, map_mul]
    linear_combination -((Polynomial.X - Polynomial.C q_i) * n) * hbez +
      (Polynomial.C p_i - Polynomial.C q_i) * d * hna_eq
  refine ⟨?_, ?_⟩
  · have hxp_ne : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C p_i) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero p_i)
    rw [div_add_div _ _ hxp_ne (RatFunc.algebraMap_ne_zero hd_ne), map_mul]
    simp only [← map_mul, ← map_add, hpoly_id]
  · have hbd : IsCoprime b d := ⟨Polynomial.X - Polynomial.C p_i, a, by linear_combination hbez⟩
    have hnbd : IsCoprime (n * b) d := hnd.mul_left hbd
    set c : ℂ[X] := n * a + Polynomial.C (p_i - q_i) * f
    have he_eq : e = (n * b) * (Polynomial.X - Polynomial.C q_i) + c * d := by
      simp only [e, c]; ring
    rw [he_eq]
    constructor
    · rintro ⟨u, v, huv⟩; exact ⟨u * (n * b), u * c + v, by linear_combination huv⟩
    · intro hqd; obtain ⟨u, v, huv⟩ := hnbd.mul_left hqd
      exact ⟨u, v - u * c, by linear_combination huv⟩

/-- Norm factorization of the simple-pole residue `(p_i - q_i) * r`: its modulus equals
`‖p_i - q_i‖ * ‖r‖`, and when `r ≠ 0` and `‖p_i - q_i‖ < δ` it is bounded by `δ * ‖r‖`. -/
theorem lemma_simple_pole_bezout_residue_norm_lt (p_i q_i r : ℂ) (δ : ℝ)
    (hr : r ≠ 0) (hdist : ‖p_i - q_i‖ < δ) :
    ‖(p_i - q_i) * r‖ = ‖p_i - q_i‖ * ‖r‖ ∧ ‖(p_i - q_i) * r‖ < δ * ‖r‖ :=
  ⟨norm_mul (p_i - q_i) r,
    by rw [norm_mul]; exact mul_lt_mul_of_pos_right hdist (norm_pos_iff.mpr hr)⟩

/-- Canonical field embedding `RatFunc ℝ →+* RatFunc ℂ` induced by `ℝ ↪ ℂ`. -/
def ratFuncRealToComplex : RatFunc ℝ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)
    fun _ hq ↦ mem_nonZeroDivisors_of_ne_zero
      (Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hq))

theorem ratFuncRealToComplex_def :
    ratFuncRealToComplex = RatFunc.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)
      fun _ hq ↦ mem_nonZeroDivisors_of_ne_zero
        (Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hq)) :=
  rfl

@[simp]
theorem ratFuncRealToComplex_algebraMap (q : ℝ[X]) :
    ratFuncRealToComplex (algebraMap ℝ[X] (RatFunc ℝ) q) =
      algebraMap ℂ[X] (RatFunc ℂ) (q.map Complex.ofRealHom) := by
  have hφ : nonZeroDivisors ℝ[X] ≤
      (nonZeroDivisors ℂ[X]).comap (Polynomial.mapRingHom Complex.ofRealHom) :=
    fun _ hq ↦ mem_nonZeroDivisors_of_ne_zero (by
      simpa only [Polynomial.coe_mapRingHom] using
        Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hq))
  change RatFunc.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom) hφ
      (algebraMap ℝ[X] (RatFunc ℝ) q) = _
  rw [RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom]

@[simp]
theorem ratFuncRealToComplex_C (c : ℝ) :
    ratFuncRealToComplex (RatFunc.C c) = RatFunc.C (c : ℂ) := by
  rw [← RatFunc.algebraMap_C, ratFuncRealToComplex_algebraMap, Polynomial.map_C]
  rfl

@[simp]
theorem ratFuncRealToComplex_X :
    ratFuncRealToComplex (RatFunc.X : RatFunc ℝ) = (RatFunc.X : RatFunc ℂ) := by
  rw [← RatFunc.algebraMap_X, ratFuncRealToComplex_algebraMap, Polynomial.map_X,
    RatFunc.algebraMap_X]

/-- Complexified rational formula for an entry of a real state-space `transferMatrix`. -/
theorem ratFuncRealToComplex_transferMatrix {s m p : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℝ) (B : Matrix s m ℝ) (C : Matrix p s ℝ) (i : p) (j : m) :
    ratFuncRealToComplex (transferMatrix A B C i j) =
      algebraMap ℂ[X] (RatFunc ℂ) ((charPolyNumMatrix A B C i j).map Complex.ofRealHom) /
        algebraMap ℂ[X] (RatFunc ℂ) (A.charpoly.map Complex.ofRealHom) := by
  rw [transferMatrix_eq_charPolyNum_div_charpoly, map_div₀, ratFuncRealToComplex_algebraMap,
    ratFuncRealToComplex_algebraMap]

/-- Real SISO `transferMatrix` bridge for `lemma_simple_pole_bezout_residue`: when the
complexified numerator and characteristic polynomial factor with a simple pole `p_i` and zero
`q_i`, the complexified SISO transfer function admits the Bezout partial fraction decomposition. -/
theorem siso_simple_pole_bezout_residue {s m p : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℝ) (B : Matrix s m ℝ) (C : Matrix p s ℝ) (i : p) (j : m)
    (p_i q_i : ℂ) (n d : ℂ[X])
    (hnum : (charPolyNumMatrix A B C i j).map Complex.ofRealHom =
      (Polynomial.X - Polynomial.C q_i) * n)
    (hden : A.charpoly.map Complex.ofRealHom = (Polynomial.X - Polynomial.C p_i) * d)
    (hnd : IsCoprime n d)
    (hnp : IsCoprime n (Polynomial.X - Polynomial.C p_i))
    (hdp : IsCoprime d (Polynomial.X - Polynomial.C p_i)) :
    ∃ (a b f : ℂ[X]) (r : ℂ),
      a * d + b * (Polynomial.X - Polynomial.C p_i) = 1 ∧
      a.degree ≤ 0 ∧ b.degree < d.degree ∧
      n * a = f * (Polynomial.X - Polynomial.C p_i) + Polynomial.C r ∧ r ≠ 0 ∧
      let e := n * (Polynomial.X - Polynomial.C q_i) * b + n * a * d +
        Polynomial.C (p_i - q_i) * f * d
      (ratFuncRealToComplex (transferMatrix A B C i j) =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C ((p_i - q_i) * r)) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C p_i) +
        algebraMap ℂ[X] (RatFunc ℂ) e / algebraMap ℂ[X] (RatFunc ℂ) d) ∧
      (IsCoprime e d ↔ IsCoprime (Polynomial.X - Polynomial.C q_i) d) := by
  rw [ratFuncRealToComplex_transferMatrix, hnum, hden]
  exact lemma_simple_pole_bezout_residue p_i q_i n d hnd hnp hdp

end BezoutResidue

/-! ### 2. Rouché's Theorem on a Disc -/

section RoucheWrapper

/-- **`arxiv.tex` Section 6, Rouché's theorem (additive form)**:
if `f` and `g` are analytic on `U ⊇ closedBall c R` and `‖g z‖ < ‖f z‖` on `sphere c R`, then
`f` and `f + g` have the same number of zeros (counted with multiplicity) in `ball c R`. -/
theorem theorem_rouche_disc {U : Set ℂ} {c : ℂ} {R : ℝ} {f g : ℂ → ℂ}
    (hsub : closedBall c R ⊆ U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hdom : ∀ z ∈ sphere c R, ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w ↦ f w + g w) z :=
  TauCeti.rouche_add (hf.mono hsub) (hg.mono hsub) hdom

/-- **Rouché's theorem on a disc (symmetric Estermann form)**:
if `f` and `g` are analytic on `U ⊇ closedBall c R` and `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on
`sphere c R`, then `f` and `g` have the same number of zeros (counted with multiplicity) in
`ball c R`. -/
theorem theorem_rouche_disc_symm {U : Set ℂ} {c : ℂ} {R : ℝ} {f g : ℂ → ℂ}
    (hsub : closedBall c R ⊆ U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z :=
  TauCeti.rouche_symm (hf.mono hsub) (hg.mono hsub) hs

end RoucheWrapper

/-! ### 3. Near Pole–Zero Cancellation from Small Jordan Block -/

section NearPoleZeroCancellation

private lemma analyticOnNhd_poly_eval (Q : ℂ[X]) (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ Q.eval w) U := by
  classical
  intro z _
  have hfun : (fun w : ℂ ↦ Q.eval w) =
      fun w ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * w ^ i :=
    funext fun w ↦ Polynomial.eval_eq_sum_range w
  rw [hfun]
  exact Finset.analyticAt_fun_sum (Finset.range (Q.natDegree + 1)) fun i _ ↦
    analyticAt_const.mul (analyticAt_id.pow i)

private lemma analyticOrderNatAt_poly_eval {Q : ℂ[X]} (hQ : Q ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun w : ℂ ↦ Q.eval w) a = Q.rootMultiplicity a := by
  obtain ⟨q, hq_eq, hndvd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ a
  have hqa : q.eval a ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hf_an := analyticOnNhd_poly_eval Q Set.univ a trivial
  have hg_an := analyticOnNhd_poly_eval q Set.univ a trivial
  have hord : analyticOrderAt (fun w : ℂ ↦ Q.eval w) a = (Q.rootMultiplicity a : ℕ∞) := by
    rw [hf_an.analyticOrderAt_eq_natCast]
    refine ⟨fun w ↦ q.eval w, hg_an, hqa, Filter.Eventually.of_forall fun z ↦ ?_⟩
    conv_lhs => rw [hq_eq]
    simp [smul_eq_mul]
  simp [analyticOrderNatAt, hord]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, g i).eval z = ∑ i ∈ s, (g i).eval z := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom z) g s

/-- For any nonzero complex polynomial `u` and point `p : ℂ`, there exists `ε₀ > 0` separating
`p` from all distinct roots `p' ≠ p` of `u`. -/
theorem exists_pole_separation_of_ne_zero (p : ℂ) {u : ℂ[X]} (hu : u ≠ 0) :
    ∃ ε₀ > 0, ∀ p' : ℂ, p' ≠ p → u.eval p' = 0 → ε₀ ≤ ‖p - p'‖ := by
  classical
  let S : Finset ℂ := u.roots.toFinset.erase p
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS (fun p' ↦ ‖p - p'‖), ?_, fun p' hp' hroot ↦ ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      intro p' hp'
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hp').1.symm)
    · exact Finset.inf'_le (fun q ↦ ‖p - q‖)
        (Finset.mem_erase.mpr
          ⟨hp', Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu).mpr hroot)⟩)
  · refine ⟨1, zero_lt_one, fun p' hp' hroot ↦ ?_⟩
    exfalso
    exact hS ⟨p', Finset.mem_erase.mpr
      ⟨hp', Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu).mpr hroot)⟩⟩

private lemma isCoprime_mul_add_right {R : Type*} [CommRing R] {x c d : R}
    (hx : IsCoprime x d) : IsCoprime (c * d + x) d := by
  obtain ⟨a, b, hab⟩ := hx
  exact ⟨a, b - a * c, by linear_combination hab⟩

/-- **Repaired `arxiv.tex` Section 6 second lemma (compiled Lemma 6, small Jordan block gives
near pole–zero cancellation)**:
for `p : ℂ`, `1 ≤ n_p`, nonzero `u` coprime to `d` with `IsCoprime d (X - C p)`, and any `ε > 0`
strictly smaller than the separation from `p` to all distinct roots `p' ≠ p` of `u`, there exists
`δ > 0` (depending only on `p, n_p, u, d, ε`) such that for every `α : Fin n_p → ℂ` with
`‖α j‖ < δ` for all `j` and `α_{n_p} ≠ 0` (`α ⟨n_p - 1, _⟩ ≠ 0`), the transfer function
`G(s) = ∑_{j=1}^{n_p} α_j / (s - p)^j + u(s) / d(s)` factors as
`((∏ j, (X - C p + C (ε_vec j))) * n) / ((X - C p)^n_p * d)` with `‖ε_vec j‖ < ε` and `n`
coprime to both `X - C p` and `d`. -/
theorem lemma_near_pole_zero_cancellation (p : ℂ) (n_p : ℕ) (hn_p : 1 ≤ n_p) (u d : ℂ[X])
    (hu_ne : u ≠ 0) (hud : IsCoprime u d)
    (hdp : IsCoprime d (Polynomial.X - Polynomial.C p))
    (ε : ℝ) (hε : 0 < ε) (hsep : ∀ p' : ℂ, p' ≠ p → u.eval p' = 0 → ε < ‖p - p'‖) :
    ∃ δ > 0, ∀ α : Fin n_p → ℂ,
      (∀ j, ‖α j‖ < δ) → α ⟨n_p - 1, Nat.sub_lt hn_p zero_lt_one⟩ ≠ 0 →
      ∃ (ε_vec : Fin n_p → ℂ) (n : ℂ[X]),
        (∀ j, ‖ε_vec j‖ < ε) ∧
        IsCoprime n (Polynomial.X - Polynomial.C p) ∧
        IsCoprime n d ∧
        (∑ j : Fin n_p, RatFunc.C (α j) / (RatFunc.X - RatFunc.C p) ^ (j.1 + 1)) +
            algebraMap ℂ[X] (RatFunc ℂ) u / algebraMap ℂ[X] (RatFunc ℂ) d =
          algebraMap ℂ[X] (RatFunc ℂ)
              ((∏ j : Fin n_p, (Polynomial.X - Polynomial.C p + Polynomial.C (ε_vec j))) * n) /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C p) ^ n_p * d) := by
  classical
  let fPoly : ℂ[X] := u * (Polynomial.X - Polynomial.C p) ^ n_p
  let f : ℂ → ℂ := fun z ↦ fPoly.eval z
  have hS_ne : (sphere p ε).Nonempty := ⟨p + (ε : ℂ), by
    simp [mem_sphere_iff_norm, Complex.norm_real, abs_of_pos hε]⟩
  have hf_sphere_ne : ∀ z ∈ sphere p ε, f z ≠ 0 := by
    intro z hz
    rw [mem_sphere_iff_norm, norm_sub_rev] at hz
    have hzp : z ≠ p := fun h0 ↦ by rw [h0, sub_self, norm_zero] at hz; linarith
    have huz : u.eval z ≠ 0 := fun hu0 ↦ by linarith [hsep z hzp hu0]
    simp only [f, fPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact mul_ne_zero huz (pow_ne_zero _ (sub_ne_zero.mpr hzp))
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_sphere p ε).exists_isMinOn hS_ne
    (analyticOnNhd_poly_eval fPoly (sphere p ε)).continuousOn.norm
  let m : ℝ := ‖f z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hf_sphere_ne z_min hz_min_mem)
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_sphere p ε).exists_isMaxOn hS_ne
    (analyticOnNhd_poly_eval d (sphere p ε)).continuousOn.norm
  let D : ℝ := max 1 ‖d.eval z_max‖
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let C_sum : ℝ := ∑ j : Fin n_p, ε ^ (n_p - 1 - j.1)
  have hC_pos : 0 < C_sum := Finset.sum_pos (fun j _ ↦ pow_pos hε _) ⟨⟨0, hn_p⟩, Finset.mem_univ _⟩
  let δ : ℝ := m / (2 * C_sum * D)
  refine ⟨δ, by positivity, fun α hα_small hα_last ↦ ?_⟩
  let ePoly : ℂ[X] :=
    (∑ j : Fin n_p, Polynomial.C (α j) * (Polynomial.X - Polynomial.C p) ^ (n_p - 1 - j.1)) * d
  let e : ℂ → ℂ := fun z ↦ ePoly.eval z
  have he_dom : ∀ z ∈ sphere p ε, ‖e z‖ < ‖f z‖ := by
    intro z hz
    have hzp_norm : ‖z - p‖ = ε := by rwa [mem_sphere_iff_norm] at hz
    have he_bound : ‖e z‖ ≤ (∑ j : Fin n_p, ‖α j‖ * ε ^ (n_p - 1 - j.1)) * D := by
      have he_ev : e z = (∑ j : Fin n_p, α j * (z - p) ^ (n_p - 1 - j.1)) * d.eval z := by
        simp [e, ePoly, Polynomial.eval_mul, eval_finset_sum_poly]
      calc ‖e z‖
          = ‖∑ j : Fin n_p, α j * (z - p) ^ (n_p - 1 - j.1)‖ * ‖d.eval z‖ := by
              rw [he_ev, norm_mul]
        _ ≤ (∑ j : Fin n_p, ‖α j * (z - p) ^ (n_p - 1 - j.1)‖) * D :=
              mul_le_mul (norm_sum_le _ _) ((hz_max hz).trans (le_max_right 1 _))
                (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        _ = (∑ j : Fin n_p, ‖α j‖ * ε ^ (n_p - 1 - j.1)) * D := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_mul, norm_pow, hzp_norm]
    have hsum_lt : (∑ j : Fin n_p, ‖α j‖ * ε ^ (n_p - 1 - j.1)) < δ * C_sum := by
      calc ∑ j : Fin n_p, ‖α j‖ * ε ^ (n_p - 1 - j.1)
          < ∑ j : Fin n_p, δ * ε ^ (n_p - 1 - j.1) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn_p⟩, Finset.mem_univ _⟩ fun j _ ↦
              mul_lt_mul_of_pos_right (hα_small j) (pow_pos hε _)
        _ = δ * C_sum := by rw [← Finset.mul_sum]
    have hprod_lt : (δ * C_sum) * D < m := by
      have hcancel : (δ * C_sum) * D = m / 2 := by
        dsimp only [δ]; field_simp [hC_pos.ne', hD_pos.ne']
      rw [hcancel]; linarith
    exact (he_bound.trans_lt (mul_lt_mul_of_pos_right hsum_lt hD_pos)).trans
      (hprod_lt.trans_le (hz_min hz))
  have hrouche := theorem_rouche_disc (Set.subset_univ (closedBall p ε))
    (analyticOnNhd_poly_eval fPoly Set.univ) (analyticOnNhd_poly_eval ePoly Set.univ) he_dom
  let P : ℂ[X] := fPoly + ePoly
  have hd_ev : d.eval p ≠ 0 := eval_ne_zero_of_isCoprime_X_sub_C hdp
  have hd_ne : d ≠ 0 := fun h ↦ hd_ev (by simp [h])
  have hP_ev_p : P.eval p = α ⟨n_p - 1, Nat.sub_lt hn_p zero_lt_one⟩ * d.eval p := by
    have hf_p : fPoly.eval p = 0 := by
      simp [fPoly, Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (by omega : n_p ≠ 0)]
    let jLast : Fin n_p := ⟨n_p - 1, Nat.sub_lt hn_p zero_lt_one⟩
    have hsum_p : (∑ j : Fin n_p,
        Polynomial.C (α j) * (Polynomial.X - Polynomial.C p) ^ (n_p - 1 - j.1)).eval p =
        α jLast := by
      rw [eval_finset_sum_poly, Finset.sum_eq_single jLast]
      · simp [jLast]
      · intro j _ hne
        have : j.1 ≠ n_p - 1 := fun h ↦ hne (Fin.ext h)
        have := j.2
        simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (by omega : n_p - 1 - j.1 ≠ 0)]
      · intro hmem; exact absurd (Finset.mem_univ jLast) hmem
    simp only [P, ePoly, Polynomial.eval_add, Polynomial.eval_mul, hf_p, zero_add, hsum_p, jLast]
  have hP_ne_zero : P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_zero] at hP_ev_p; exact mul_ne_zero hα_last hd_ev hP_ev_p.symm
  have hf_ne_zero : fPoly ≠ 0 := mul_ne_zero hu_ne (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero p))
  have hf_ball_count : (∑ᶠ z ∈ ball p ε, analyticOrderNatAt f z) = fPoly.rootMultiplicity p := by
    have hsupp : ball p ε ∩ Function.support (fun z ↦ analyticOrderNatAt f z) ⊆
        ({p} : Finset ℂ) := by
      rintro z ⟨hz_ball, hz_supp⟩
      have hfz0 : f z = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz_supp)
      by_contra hzp
      have hne : z ≠ p := by simpa using hzp
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz_ball
      have huz : u.eval z ≠ 0 := fun hu0 ↦ by linarith [hsep z hne hu0]
      simp only [f, fPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hfz0
      exact mul_ne_zero huz (pow_ne_zero _ (sub_ne_zero.mpr hne)) hfz0
    rw [finsum_mem_eq_sum_of_subset _ hsupp (by simp [mem_ball_self hε]), Finset.sum_singleton]
    exact analyticOrderNatAt_poly_eval hf_ne_zero p
  have hn_le_f : n_p ≤ fPoly.rootMultiplicity p :=
    (Polynomial.le_rootMultiplicity_iff hf_ne_zero).mpr (dvd_mul_left _ u)
  let M : Multiset ℂ := P.roots.filter (· ∈ ball p ε)
  have hP_ball_count : (∑ᶠ z ∈ ball p ε, analyticOrderNatAt (fun w ↦ f w + e w) z) = M.card := by
    let Pfun : ℂ → ℂ := fun w ↦ P.eval w
    rw [show (fun w : ℂ ↦ f w + e w) = Pfun from funext fun w ↦ by simp [f, e, P, Pfun]]
    have hsub : (M.toFinset : Set ℂ) ⊆ ball p ε := fun z hz ↦
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hz))).2
    have hsupp : ball p ε ∩ Function.support (fun z ↦ analyticOrderNatAt Pfun z) ⊆
        M.toFinset := by
      rintro z ⟨hz_ball, hz_supp⟩
      have hPz0 : Pfun z = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz_supp)
      rw [Finset.mem_coe, Multiset.mem_toFinset]
      exact Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hP_ne_zero).mpr hPz0, hz_ball⟩
    rw [finsum_mem_eq_sum_of_subset _ hsupp hsub]
    calc ∑ z ∈ M.toFinset, analyticOrderNatAt Pfun z
        = ∑ z ∈ M.toFinset, M.count z := Finset.sum_congr rfl fun z hz ↦ by
            have hcnt : M.count z = P.roots.count z :=
              Multiset.count_filter_of_pos (hsub (Finset.mem_coe.mpr hz))
            rw [analyticOrderNatAt_poly_eval hP_ne_zero z, ← Polynomial.count_roots, hcnt]
      _ = M.card := Multiset.toFinset_sum_count_eq M
  have hn_le_M : n_p ≤ M.card := by rw [hf_ball_count, hP_ball_count] at hrouche; omega
  let L : List ℂ := M.toList.take n_p
  have hL_len : L.length = n_p :=
    List.length_take_of_le (by simpa [Multiset.length_toList] using hn_le_M)
  have hL_le : (L : Multiset ℂ) ≤ P.roots := by
    refine (Multiset.le_iff_exists_add.mpr ⟨↑(M.toList.drop n_p), ?_⟩).trans
      (Multiset.filter_le (· ∈ ball p ε) P.roots)
    calc M = ↑M.toList := (Multiset.coe_toList M).symm
      _ = ↑(L ++ M.toList.drop n_p) := by rw [List.take_append_drop]
      _ = (L : Multiset ℂ) + ↑(M.toList.drop n_p) := Multiset.coe_add L _
  let z_vec : Fin n_p → ℂ := fun j ↦ L[j.1]'(by rw [hL_len]; exact j.2)
  let ε_vec : Fin n_p → ℂ := fun j ↦ p - z_vec j
  have hε_bound : ∀ j : Fin n_p, ‖ε_vec j‖ < ε := fun j ↦ by
    have hz_ball : z_vec j ∈ ball p ε := (Multiset.mem_filter.mp (Multiset.mem_toList.mp
      (List.mem_of_mem_take (List.getElem_mem (by rw [hL_len]; exact j.2))))).2
    rwa [mem_ball, dist_eq_norm, norm_sub_rev] at hz_ball
  have hprod_eq : (∏ j : Fin n_p, (Polynomial.X - Polynomial.C p + Polynomial.C (ε_vec j))) =
      ((L : Multiset ℂ).map fun w ↦ Polynomial.X - Polynomial.C w).prod := by
    have hL_ofFn : List.ofFn z_vec = L :=
      List.ext_getElem (by simp [hL_len]) fun i hi1 _ ↦ by simp [z_vec]
    simp_rw [show ∀ j : Fin n_p, Polynomial.X - Polynomial.C p + Polynomial.C (ε_vec j) =
      Polynomial.X - Polynomial.C (z_vec j) from fun j ↦ by simp only [ε_vec, map_sub]; ring]
    conv_rhs => rw [← hL_ofFn, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
    exact List.prod_ofFn.symm
  have hdvd_P : (∏ j : Fin n_p, (Polynomial.X - Polynomial.C p + Polynomial.C (ε_vec j))) ∣ P := by
    rw [hprod_eq]
    refine (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hL_le)).trans
      ⟨Polynomial.C P.leadingCoeff, ?_⟩
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots, mul_comm]
  obtain ⟨n, hn_eq⟩ := hdvd_P
  have hn_eval_p : n.eval p ≠ 0 := fun h0 ↦ by
    have hP0 : P.eval p = 0 := by rw [hn_eq, Polynomial.eval_mul, h0, mul_zero]
    rw [hP_ev_p] at hP0; exact mul_ne_zero hα_last hd_ev hP0
  have hP_cop_d : IsCoprime P d := by
    rw [show P = (∑ j : Fin n_p, Polynomial.C (α j) *
        (Polynomial.X - Polynomial.C p) ^ (n_p - 1 - j.1)) * d + fPoly by
      simp only [P, ePoly, add_comm]]
    exact isCoprime_mul_add_right (hud.mul_left hdp.symm.pow_left)
  refine ⟨ε_vec, n, hε_bound, isCoprime_X_sub_C_of_eval_ne_zero hn_eval_p,
    by rw [hn_eq] at hP_cop_d; exact hP_cop_d.of_mul_left_right, ?_⟩
  have hxp_rf : (RatFunc.X - RatFunc.C p) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero p)
  have hd_rf : algebraMap ℂ[X] (RatFunc ℂ) d ≠ 0 := RatFunc.algebraMap_ne_zero hd_ne
  have hxp_pow_rf : algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C p) ^ n_p) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero p))
  have hsum_rf : (∑ j : Fin n_p, RatFunc.C (α j) / (RatFunc.X - RatFunc.C p) ^ (j.1 + 1)) =
      algebraMap ℂ[X] (RatFunc ℂ)
          (∑ j : Fin n_p, Polynomial.C (α j) * (Polynomial.X - Polynomial.C p) ^ (n_p - 1 - j.1)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C p) ^ n_p) := by
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.1 < n_p := j.2
    have hexp : (j.1 + 1) + (n_p - 1 - j.1) = n_p := by omega
    rw [show algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C p) ^ n_p) =
        (RatFunc.X - RatFunc.C p) ^ n_p by
      simp only [map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C],
      div_eq_div_iff (pow_ne_zero _ hxp_rf) (pow_ne_zero _ hxp_rf)]
    simp only [map_mul, map_pow, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [mul_assoc, ← pow_add, add_comm (n_p - 1 - j.1) (j.1 + 1), hexp]
  rw [hsum_rf, div_add_div _ _ hxp_pow_rf hd_rf]
  simp only [← map_mul, ← map_add]
  congr 2; rw [← hn_eq]; simp only [P, fPoly, ePoly]; ring

end NearPoleZeroCancellation

/-! ### 4. Counterexample for Erratum 3 (`arxiv.tex` Section 6 second lemma, compiled Lemma 6) -/

section ErratumCounterexamples

/-- **Erratum 3 (`u = 0` omitted in `arxiv.tex` Section 6 second lemma, compiled Lemma 6)**:
with `u = 0`, `d = 1`, `n_p = 1`, `p = 0`, and `α_0 = 1` (or arbitrarily small `α_0 = c ≠ 0`),
`G(s) = c / s` is a minimal strictly proper SISO transfer function with simple pole `0`, and all
stated coprimality assumptions hold, yet:
1. the set `{p' ≠ 0 | u(p') = 0} = {p' | p' ≠ 0}` has infimal distance `0` to `p = 0`, and
2. `G(s)` admits no near-pole–zero factorization `((X - C 0 + C ε_0) * n) / ((X - C 0) * d)`. -/
theorem lemma_near_pole_zero_cancellation_erratum_u_zero :
    let p : ℂ := 0
    let u : ℂ[X] := 0
    let d : ℂ[X] := 1
    let α : Fin 1 → ℂ := fun _ ↦ 1
    IsCoprime u d ∧ IsCoprime d (Polynomial.X - Polynomial.C p) ∧
      sInf ((fun p' : ℂ ↦ ‖p - p'‖) '' {p' : ℂ | p' ≠ p ∧ u.eval p' = 0}) = 0 ∧
      ¬ (∃ ε > 0, ∀ p' : ℂ, p' ≠ p → u.eval p' = 0 → ε < ‖p - p'‖) ∧
      (∀ δ > 0, ∃ α' : Fin 1 → ℂ, (∀ j, ‖α' j‖ < δ) ∧
        α' ⟨0, Nat.zero_lt_one⟩ ≠ 0 ∧
        ¬ ∃ (ε_vec : Fin 1 → ℂ) (n : ℂ[X]),
          (∑ j : Fin 1, RatFunc.C (α' j) / (RatFunc.X - RatFunc.C p) ^ (j.1 + 1)) +
              algebraMap ℂ[X] (RatFunc ℂ) u / algebraMap ℂ[X] (RatFunc ℂ) d =
            algebraMap ℂ[X] (RatFunc ℂ)
                ((∏ j : Fin 1, (Polynomial.X - Polynomial.C p + Polynomial.C (ε_vec j))) * n) /
              algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C p) ^ 1 * d)) ∧
      (¬ ∃ (ε_vec : Fin 1 → ℂ) (n : ℂ[X]),
        (∑ j : Fin 1, RatFunc.C (α j) / (RatFunc.X - RatFunc.C p) ^ (j.1 + 1)) +
            algebraMap ℂ[X] (RatFunc ℂ) u / algebraMap ℂ[X] (RatFunc ℂ) d =
          algebraMap ℂ[X] (RatFunc ℂ)
              ((∏ j : Fin 1, (Polynomial.X - Polynomial.C p + Polynomial.C (ε_vec j))) * n) /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C p) ^ 1 * d)) := by
  dsimp only
  have no_fac : ∀ c : ℂ, c ≠ 0 →
      ¬ ∃ (ε_vec : Fin 1 → ℂ) (n : ℂ[X]),
        (∑ j : Fin 1, RatFunc.C ((fun _ : Fin 1 ↦ c) j) /
            (RatFunc.X - RatFunc.C (0 : ℂ)) ^ (j.1 + 1)) +
            algebraMap ℂ[X] (RatFunc ℂ) (0 : ℂ[X]) / algebraMap ℂ[X] (RatFunc ℂ) (1 : ℂ[X]) =
          algebraMap ℂ[X] (RatFunc ℂ)
              ((∏ j : Fin 1, (Polynomial.X - Polynomial.C 0 + Polynomial.C (ε_vec j))) * n) /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C (0 : ℂ)) ^ 1 * 1) := by
    intro c hc ⟨ε_vec, n, hEq⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, zero_add,
      Finset.prod_singleton, Finset.sum_singleton, pow_one, map_zero, zero_div, add_zero, map_one,
      mul_one, sub_zero, RatFunc.algebraMap_X] at hEq
    rw [div_eq_div_iff RatFunc.X_ne_zero RatFunc.X_ne_zero] at hEq
    have hpoly : Polynomial.C c = (Polynomial.X + Polynomial.C (ε_vec 0)) * n :=
      mul_right_cancel₀ Polynomial.X_ne_zero (RatFunc.algebraMap_injective ℂ
        (by simpa only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hEq))
    have hdeg := congrArg Polynomial.degree hpoly
    rw [Polynomial.degree_C hc] at hdeg
    by_cases hn0 : n = 0
    · simp [hn0] at hdeg
    · rw [Polynomial.degree_mul, Polynomial.degree_X_add_C (ε_vec 0)] at hdeg
      have hle : (1 : WithBot ℕ) ≤ 1 + n.degree :=
        le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hn0)
      rw [← hdeg] at hle; exact absurd hle (by decide)
  refine ⟨isCoprime_one_right, isCoprime_one_left, ?_, ?_, ?_, no_fac 1 one_ne_zero⟩
  · have hnonneg : ∀ x ∈ (fun p' : ℂ ↦ ‖(0 : ℂ) - p'‖) ''
        {p' : ℂ | p' ≠ 0 ∧ (0 : ℂ[X]).eval p' = 0}, (0 : ℝ) ≤ x := by
      rintro _ ⟨p', _, rfl⟩; exact norm_nonneg _
    refine le_antisymm (le_of_forall_pos_le_add fun t ht ↦ ?_)
      (le_csInf ⟨1, ⟨1, ⟨one_ne_zero, by simp⟩, by simp⟩⟩ hnonneg)
    rw [zero_add]
    refine csInf_le ⟨0, hnonneg⟩ ⟨(t : ℂ), ⟨Complex.ofReal_ne_zero.mpr ht.ne', by simp⟩, ?_⟩
    simp [Complex.norm_real, abs_of_pos ht]
  · rintro ⟨ε, hε, hsep⟩
    have hmem := hsep ((ε / 2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (by positivity)) (by simp)
    simp only [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < ε / 2)] at hmem; linarith
  · intro δ hδ
    refine ⟨fun _ ↦ ((δ / 2 : ℝ) : ℂ), fun _ ↦ ?_, Complex.ofReal_ne_zero.mpr (by positivity),
      no_fac ((δ / 2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (by positivity))⟩
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < δ / 2)]
    linarith

end ErratumCounterexamples

end Papers.arxiv_2211_16291
