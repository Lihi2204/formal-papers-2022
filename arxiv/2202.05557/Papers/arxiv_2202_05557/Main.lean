/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v1, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.PolynomialChiBounded
public import Papers.arxiv_2202_05557.Defs
public import Papers.arxiv_2202_05557.BicliqueFree
public import Papers.arxiv_2202_05557.TemplatesBasic
public import Papers.arxiv_2202_05557.TemplatesNice
public import Papers.arxiv_2202_05557.TemplateBounds

/-!
# Main Theorems, Kierstead–Penrice Corollary, Non-Vacuity Witnesses, and Counterexamples

This module assembles the full template reduction chain (`eightNiceBound` → `eightNice` →
`sevenNice` → `sixNice` → `fiveNice` → `fourNice` → `threeNice` → `twoNice` → `oneNice`) to
establish the inductive step (`summary`, `summary0`), the main polynomial chromatic-number bound
(`mainthm`, `mainthm_radiusTwoTree`), and the Kierstead–Penrice theorem (`kierstead`) for Alex
Scott and Paul Seymour, *Polynomial bounds for chromatic number. V. Excluding a tree of radius two
and a complete multipartite graph* (`arXiv:2202.05557v1`,
`main.tex`). All results are proved unconditionally under standard
Lean axioms.

## Main declarations

- **Inductive step**: `summaryPoly`, `summary`, `summary0`,
  `hypothesisA_succ`.
- **Main theorem and consequences**: `hypothesisA_two`,
  `exists_hypothesisA`, `mainthm_radiusTwoTree`, `mainthm`, `kierstead`,
  `gyarfasSumnerConjecture`, `gyarfasSumnerConjecture_iff_forest`, `esperetForestConjecture`,
  `esperetForestConjecture_implies_poly_completeEquipartiteNum`,
  `isChiBoundedFor_of_poly_completeEquipartiteNum`.
- **Joint non-vacuity witnesses**: `hypothesisA_two_two_witness`,
  `templateSeq_is8Nice_nontrivial_witness`.
- **Compiling discrepancy counterexamples**: `poly1_counterexample_K1`,
  `poly1_counterexample_K3`, `fourNice_cliqueNum_counterexample_K5`,
  `summary_w_counterexample`, `colourdense_levels2_counterexample`,
  `colourdense_w1_core_not_subset`.

## Source correspondence

Corresponds to `main.tex`:
-  (Section 1): `gyarfasSumnerConjecture`, `gyarfasSumnerConjecture_iff_forest`.
-  (Section 1): `kierstead`.
-  (Section 1): `esperetForestConjecture`,
  `esperetForestConjecture_implies_poly_completeEquipartiteNum`.
-  (Section 1): `mainthm`, `mainthm_radiusTwoTree`.
- Section 1 remarks: `isChiBoundedFor_of_poly_completeEquipartiteNum`.
-  (Section 3) and  (Section 4): `summary0`, `summary`.

## Formalization notes

Using the tightened colour-dense bound `colourdense_tight`,  (`eightNiceBound`)
is proved verbatim with the exponent $w^{2s-1}$. In  (`main.tex` lines 858–866),
the only adjustment needed is replacing the source choice $w(t) = s^4 t^s + s$—which at $t = 1$
gives $w(1) = s^4 + s$, strictly smaller than the threshold $(s - 1)s^2 t^{s-1} + s^4 t^{s-1} + s$
required by  (witnessed by `summary_w_counterexample`, $18 < 22$ at $s = 2$)—by
$w(t) = 2 s^4 t^s + s$, which yields , , and
verbatim. Compiling counterexamples for all documented discrepancies in `README.md` are verified in
Section 4.
-/

public section

namespace Papers.arxiv_2202_05557

open scoped SimpleGraph

/-! ### 1. Inductive Step -/

section Summary

/-- The explicit polynomial `f₁(t)` constructed in the proof of , using
`w(t) = 2 * s ^ 4 * t ^ s + s` and the verbatim `eightNiceBound` factor so that both `twoNice`
and `fourNice` apply for every `s ≥ 2` and `t ≥ 1`. -/
noncomputable def summaryPoly (s d : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  let wPoly : Polynomial ℤ :=
    Polynomial.C (2 * (s : ℤ) ^ 4) * Polynomial.X ^ s + Polynomial.C (s : ℤ)
  let f8Poly : Polynomial ℤ :=
    Polynomial.C (3 * (s : ℤ) * (d : ℤ) ^ (3 * s + 2)) *
      wPoly ^ (2 * s - 1) * Polynomial.X ^ (3 * s) *
      (f + Polynomial.C ((2 ^ (s ^ (2 * d + 2)) : ℕ) : ℤ) *
        Polynomial.X ^ (d * s + s ^ 2 + s))
  let f5Poly : Polynomial ℤ :=
    Polynomial.C (120 * (d : ℤ) * (s : ℤ) * (d : ℤ) ^ (5 * s)) *
      wPoly * Polynomial.X ^ (5 * s) * f8Poly
  let f3Poly : Polynomial ℤ :=
    Polynomial.C (2 * (d : ℤ) * (d : ℤ) ^ s) * wPoly * Polynomial.X ^ s * f5Poly
  let f2Poly : Polynomial ℤ :=
    Polynomial.C (2 * (s : ℤ) * (d : ℤ)) * wPoly * f3Poly
  let innerPoly : Polynomial ℤ :=
    Polynomial.C (((s * (s ^ 2 + s + 1) : ℕ) : ℤ) ^ (120 * (s ^ 2 + s + 1))) *
      Polynomial.X ^ (120 * (s ^ 2 + s + 1)) * wPoly
  f.comp innerPoly + Polynomial.C 2 * Polynomial.X * f2Poly

/-- Definitional expansion of `summaryPoly`. -/
lemma summaryPoly_def (s d : ℕ) (f : Polynomial ℤ) :
    summaryPoly s d f =
      let wPoly : Polynomial ℤ :=
        Polynomial.C (2 * (s : ℤ) ^ 4) * Polynomial.X ^ s + Polynomial.C (s : ℤ)
      let f8Poly : Polynomial ℤ :=
        Polynomial.C (3 * (s : ℤ) * (d : ℤ) ^ (3 * s + 2)) *
          wPoly ^ (2 * s - 1) * Polynomial.X ^ (3 * s) *
          (f + Polynomial.C ((2 ^ (s ^ (2 * d + 2)) : ℕ) : ℤ) *
            Polynomial.X ^ (d * s + s ^ 2 + s))
      let f5Poly : Polynomial ℤ :=
        Polynomial.C (120 * (d : ℤ) * (s : ℤ) * (d : ℤ) ^ (5 * s)) *
          wPoly * Polynomial.X ^ (5 * s) * f8Poly
      let f3Poly : Polynomial ℤ :=
        Polynomial.C (2 * (d : ℤ) * (d : ℤ) ^ s) * wPoly * Polynomial.X ^ s * f5Poly
      let f2Poly : Polynomial ℤ :=
        Polynomial.C (2 * (s : ℤ) * (d : ℤ)) * wPoly * f3Poly
      let innerPoly : Polynomial ℤ :=
        Polynomial.C (((s * (s ^ 2 + s + 1) : ℕ) : ℤ) ^ (120 * (s ^ 2 + s + 1))) *
          Polynomial.X ^ (120 * (s ^ 2 + s + 1)) * wPoly
      f.comp innerPoly + Polynomial.C 2 * Polynomial.X * f2Poly := by rfl

/-- Evaluation of `summaryPoly s d f` at a natural number `t` under `HypothesisA s d f`. -/
private lemma summaryPoly_eval {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) (t : ℕ) :
    let w : ℕ := 2 * s ^ 4 * t ^ s + s
    let f8 : ℕ :=
      3 * s * d ^ (3 * s + 2) * w ^ (2 * s - 1) * t ^ (3 * s) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))
    let f5 : ℕ := 120 * d * w * s * (d * t) ^ (5 * s) * f8
    let f3 : ℕ := 2 * d * w * (d * t) ^ s * f5
    let f2 : ℕ := 2 * s * d * w * f3
    let f1 : ℕ := hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w) + 2 * f2 * t
    (summaryPoly s d f).eval (t : ℤ) = (f1 : ℤ) := by
  rw [summaryPoly_def]
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]
  have hinner :
      (((s * (s ^ 2 + s + 1) : ℕ) : ℤ) ^ (120 * (s ^ 2 + s + 1)) *
        (t : ℤ) ^ (120 * (s ^ 2 + s + 1)) * (2 * (s : ℤ) ^ 4 * (t : ℤ) ^ s + (s : ℤ))) =
      (((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * (2 * s ^ 4 * t ^ s + s) : ℕ) :
        ℤ) := by
    push_cast
    rw [mul_pow, mul_pow, mul_pow]
  rw [hinner, ← hA.coe_bound, ← hA.coe_bound]
  push_cast
  ring

private lemma summaryPoly_mono {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) :
    Monotone (fun t : ℕ ↦ (summaryPoly s d f).eval (t : ℤ)) := by
  intro x y hxy
  dsimp only
  rw [summaryPoly_eval hA x, summaryPoly_eval hA y]
  refine Int.ofNat_le.mpr ?_
  let wx := 2 * s ^ 4 * x ^ s + s
  let wy := 2 * s ^ 4 * y ^ s + s
  have hw : wx ≤ wy :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy s)) s
  have hpow1 : x ^ (3 * s) ≤ y ^ (3 * s) := Nat.pow_le_pow_left hxy _
  have hpow_extra : x ^ (d * s + s ^ 2 + s) ≤ y ^ (d * s + s ^ 2 + s) :=
    Nat.pow_le_pow_left hxy _
  have hpow2 : (d * x) ^ (5 * s) ≤ (d * y) ^ (5 * s) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left d hxy) _
  have hpow3 : (d * x) ^ s ≤ (d * y) ^ s := Nat.pow_le_pow_left (Nat.mul_le_mul_left d hxy) _
  have hb : hA.bound x + 2 ^ (s ^ (2 * d + 2)) * x ^ (d * s + s ^ 2 + s) ≤
      hA.bound y + 2 ^ (s ^ (2 * d + 2)) * y ^ (d * s + s ^ 2 + s) :=
    Nat.add_le_add (hA.bound_mono hxy) (Nat.mul_le_mul_left _ hpow_extra)
  have hf8 :
      3 * s * d ^ (3 * s + 2) * wx ^ (2 * s - 1) * x ^ (3 * s) *
          (hA.bound x + 2 ^ (s ^ (2 * d + 2)) * x ^ (d * s + s ^ 2 + s)) ≤
      3 * s * d ^ (3 * s + 2) * wy ^ (2 * s - 1) * y ^ (3 * s) *
          (hA.bound y + 2 ^ (s ^ (2 * d + 2)) * y ^ (d * s + s ^ 2 + s)) :=
    Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw (2 * s - 1))) hpow1) hb
  have hf5 := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_right s (Nat.mul_le_mul_left (120 * d) hw)) hpow2) hf8
  have hf3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2 * d) hw) hpow3) hf5
  have hf2 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 * s * d) hw) hf3
  have harg :
      (s * (s ^ 2 + s + 1) * x) ^ (120 * (s ^ 2 + s + 1)) * wx ≤
      (s * (s ^ 2 + s + 1) * y) ^ (120 * (s ^ 2 + s + 1)) * wy :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hxy) _) hw
  exact Nat.add_le_add (hA.bound_mono harg) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hf2) hxy)

private lemma le_summaryPoly_eval {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f)
    {t : ℕ} (ht : 1 ≤ t) :
    (t : ℤ) ≤ (summaryPoly s d f).eval (t : ℤ) := by
  have hs := hA.hs
  rw [summaryPoly_eval hA t]
  refine Int.ofNat_le.mpr ?_
  let w : ℕ := 2 * s ^ 4 * t ^ s + s
  let arg : ℕ := (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w
  have ht_le_arg : t ≤ arg := by
    have h1 : t ≤ s * (s ^ 2 + s + 1) * t := Nat.le_mul_of_pos_left t (by nlinarith)
    have h2 : s * (s ^ 2 + s + 1) * t ≤
        (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) := by
      calc s * (s ^ 2 + s + 1) * t
          = (s * (s ^ 2 + s + 1) * t) ^ 1 := (pow_one _).symm
        _ ≤ (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hw1 : 1 ≤ w := by omega
    calc t ≤ (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) := h1.trans h2
      _ = (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * 1 := (mul_one _).symm
      _ ≤ arg := Nat.mul_le_mul_left _ hw1
  exact (ht_le_arg.trans (hA.le_bound (ht.trans ht_le_arg))).trans (Nat.le_add_right _ _)

private lemma colorable_summaryPoly {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) :
    G.Colorable ((summaryPoly s d f).eval (t : ℤ)).toNat := by
  classical
  have hs := hA.hs
  have hd := hA.hd
  have ht1 : 1 ≤ t := by omega
  let w : ℕ := 2 * s ^ 4 * t ^ s + s
  let f8 : ℕ :=
    3 * s * d ^ (3 * s + 2) * w ^ (2 * s - 1) * t ^ (3 * s) *
      (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))
  let f5 : ℕ := 120 * d * w * s * (d * t) ^ (5 * s) * f8
  let f3 : ℕ := 2 * d * w * (d * t) ^ s * f5
  let f2 : ℕ := 2 * s * d * w * f3
  let f1 : ℕ := hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w) + 2 * f2 * t
  have heval : ((summaryPoly s d f).eval (t : ℤ)).toNat = f1 := by
    rw [summaryPoly_eval hA t, Int.toNat_natCast]
  rw [heval]
  have hw1 : 1 ≤ w := by omega
  have ht_le_pow : t ≤ t ^ s := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ s := Nat.pow_le_pow_right ht1 (by omega)
  have ht_pred_le : t ^ (s - 1) ≤ t ^ s := Nat.pow_le_pow_right ht1 (by omega)
  have hs34 : s ^ 3 ≤ s ^ 4 := by
    calc s ^ 3 = s ^ 3 * 1 := (mul_one _).symm
      _ ≤ s ^ 3 * s := Nat.mul_le_mul_left _ (by omega)
      _ = s ^ 4 := by ring
  have hw_two : (s + 1) * t + s ^ 3 * t ^ s ≤ w := by
    have h1 : s + 1 ≤ s ^ 4 := by
      have hs2 : s + 1 ≤ s ^ 2 := by nlinarith
      have hs23 : s ^ 2 ≤ s ^ 3 := by
        calc s ^ 2 = s ^ 2 * 1 := (mul_one _).symm
          _ ≤ s ^ 2 * s := Nat.mul_le_mul_left _ (by omega)
          _ = s ^ 3 := by ring
      exact hs2.trans (hs23.trans hs34)
    have h2 : (s + 1) * t ≤ s ^ 4 * t ^ s := Nat.mul_le_mul h1 ht_le_pow
    have h3 : s ^ 3 * t ^ s ≤ s ^ 4 * t ^ s := Nat.mul_le_mul_right _ hs34
    have hw_eq : 2 * s ^ 4 * t ^ s = s ^ 4 * t ^ s + s ^ 4 * t ^ s := by ring
    dsimp [w]
    omega
  have hw_four : (s - 1) * s ^ 2 * t ^ (s - 1) + s ^ 4 * t ^ (s - 1) + s ≤ w := by
    have h1 : (s - 1) * s ^ 2 ≤ s ^ 4 := by
      have ha : (s - 1) * s ^ 2 ≤ s * s ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le s 1)
      have hb : s * s ^ 2 = s ^ 3 := by ring
      exact ha.trans (hb ▸ hs34)
    have h2 : (s - 1) * s ^ 2 * t ^ (s - 1) ≤ s ^ 4 * t ^ s := Nat.mul_le_mul h1 ht_pred_le
    have h3 : s ^ 4 * t ^ (s - 1) ≤ s ^ 4 * t ^ s := Nat.mul_le_mul_left _ ht_pred_le
    have hw_eq : 2 * s ^ 4 * t ^ s = s ^ 4 * t ^ s + s ^ 4 * t ^ s := by ring
    dsimp [w]
    omega
  have h8 : ∀ S : TemplateSeq G s d w t, S.Is8Nice → S.support.Colorable f8 :=
    fun _ hS8 ↦ eightNiceBound hA hG ht hw1 hS8
  have h7 : ∀ S : TemplateSeq G s d w t, S.Is7Nice → S.support.Colorable f5 :=
    fun _ hS7 ↦ eightNice (by omega) (by omega) ht1 hw1 h8 hS7
  have h6 : ∀ S : TemplateSeq G s d w t, S.Is6Nice → S.support.Colorable f5 :=
    fun _ hS6 ↦ h7 _ (sevenNice hs hd ht1 hw1 hG ht hS6)
  have h5 : ∀ S : TemplateSeq G s d w t, S.Is5Nice → S.support.Colorable f5 :=
    fun _ hS5 ↦ h6 _ (sixNice hs hd ht1 hG ht hS5)
  have h4 : ∀ S : TemplateSeq G s d w t, S.Is4Nice → S.support.Colorable f3 :=
    fun S hS4 ↦ fiveNice (by omega) hw1 ht1 h5 S hS4
  have h3 : ∀ S : TemplateSeq G s d w t, S.Is3Nice → S.support.Colorable f3 :=
    fun S hS3 ↦ h4 S (fourNice hs hd ht1 ht hw_four hG S hS3)
  have h2 : ∀ S : TemplateSeq G s d w t, S.Is2Nice → S.support.Colorable f2 :=
    fun S hS2 ↦ threeNice (by omega) (by omega) hw1 h3 S hS2
  have h1 : ∀ S : TemplateSeq G s d w t, S.Is1Nice → S.support.Colorable f2 :=
    fun S hS1 ↦ h2 S (twoNice hs hd ht1 hw_two hG S hS1)
  exact oneNice hA hG ht hw1 h1

/-- **Inductive step.** Assuming `HypothesisA s d f`, there exists an
increasing integral polynomial `f₁` (with `t ≤ f₁(t)` for all `1 ≤ t`) such that every finite
induced-$H_s$-free graph `G` with `completeEquipartiteNum G (d + 1) < t` satisfies
`G.chromaticNumber ≤ (f₁.eval t).toNat` (and `(G.chromaticNumber.toNat : ℤ) ≤ f₁.eval t`). -/
theorem summary.{u} {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) :
    ∃ f₁ : Polynomial ℤ,
      Monotone (fun t : ℕ ↦ f₁.eval (t : ℤ)) ∧
      (∀ t : ℕ, 1 ≤ t → (t : ℤ) ≤ f₁.eval (t : ℤ)) ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s) →
        ∀ t : ℕ, completeEquipartiteNum G (d + 1) < t →
          G.chromaticNumber ≤ ((f₁.eval (t : ℤ)).toNat : ℕ∞) := by
  refine ⟨summaryPoly s d f, summaryPoly_mono hA, fun t ht ↦ le_summaryPoly_eval hA ht,
    fun V _ G hG t ht ↦ SimpleGraph.chromaticNumber_le_iff_colorable.mpr
      (colorable_summaryPoly hA hG ht)⟩

/-- **Restatement of the inductive step.** Assuming `HypothesisA s d f`,
there exists an integral polynomial `f₁` bounding `G.chromaticNumber` for all finite
induced-$H_s$-free graphs `G` and integers `t > completeEquipartiteNum G (d + 1)`. -/
theorem summary0.{u} {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) :
    ∃ f₁ : Polynomial ℤ,
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s) →
        ∀ t : ℕ, completeEquipartiteNum G (d + 1) < t →
          G.chromaticNumber ≤ ((f₁.eval (t : ℤ)).toNat : ℕ∞) := by
  obtain ⟨f₁, _, _, hbound⟩ := summary.{u} hA
  exact ⟨f₁, hbound⟩

/-- Inductive advancement of `HypothesisA`: from `HypothesisA s d f`, there exists an increasing
integral polynomial `f'` satisfying `HypothesisA s (d + 1) f'`. -/
theorem hypothesisA_succ {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) :
    ∃ f' : Polynomial ℤ, HypothesisA s (d + 1) f' := by
  obtain ⟨f₁, hmono, hle, hbound⟩ := summary.{0} hA
  let f' : Polynomial ℤ := f₁.comp (Polynomial.X + 1)
  have heval : ∀ n : ℕ, f'.eval (n : ℤ) = f₁.eval ((n + 1 : ℕ) : ℤ) := fun n ↦ by
    simp [f', Polynomial.eval_comp]
  have hnonneg : ∀ n : ℕ, 0 ≤ f₁.eval ((n + 1 : ℕ) : ℤ) := fun n ↦
    le_trans (Int.natCast_nonneg _) (hle (n + 1) (Nat.succ_pos n))
  refine ⟨f', ⟨hA.hs, by have := hA.hd; omega, ?_, ?_, ?_⟩⟩
  · intro V _ G hG
    have hchi := hbound V G hG (completeEquipartiteNum G (d + 1) + 1) (Nat.lt_succ_self _)
    have : Fintype V := Fintype.ofFinite V
    have hne : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V))
        (SimpleGraph.chromaticNumber_le_iff_colorable.mpr G.colorable_of_fintype)
    rw [← ENat.natCast_toNat hne, Nat.cast_le] at hchi
    rw [heval]
    calc (G.chromaticNumber.toNat : ℤ)
        ≤ ((f₁.eval ((completeEquipartiteNum G (d + 1) + 1 : ℕ) : ℤ)).toNat : ℤ) :=
          Int.ofNat_le.mpr hchi
      _ = f₁.eval ((completeEquipartiteNum G (d + 1) + 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (hnonneg _)
  · intro t ht
    rw [heval]
    exact le_trans (Int.ofNat_le.mpr (Nat.le_succ t)) (hle (t + 1) (by omega))
  · intro x y hxy
    dsimp only
    rw [heval, heval]
    exact hmono (Nat.add_le_add_right hxy 1)

end Summary

/-! ### 2. Base Cases, Main Theorem, and Kierstead–Penrice -/

section MainTheorems

/-- Base case `d = 2` of `HypothesisA`, proved unconditionally from `poly1better`. -/
theorem hypothesisA_two {s : ℕ} (hs : 2 ≤ s) :
    ∃ f : Polynomial ℤ, HypothesisA s 2 f := by
  let fNat : Polynomial ℕ :=
    (Polynomial.C (s * (s ^ 2 + s + 1)) * (Polynomial.X + 1)) ^ (120 * (s ^ 2 + s + 1))
  have heval : ∀ n : ℕ,
      fNat.eval n = (s * (s ^ 2 + s + 1) * (n + 1)) ^ (120 * (s ^ 2 + s + 1)) := fun n ↦ by
    simp [fNat]
  refine ⟨fNat.map (Nat.castRingHom ℤ), HypothesisA.of_nat_poly hs le_rfl ?_ ?_⟩
  · intro V _ G hG
    rw [heval]
    exact poly1better hs hG (Nat.lt_succ_self _)
  · intro t ht
    rw [heval]
    have h1 : t ≤ s * (s ^ 2 + s + 1) * (t + 1) := by
      have hpos : 1 ≤ s * (s ^ 2 + s + 1) := by nlinarith
      calc t ≤ t + 1 := Nat.le_succ t
        _ ≤ s * (s ^ 2 + s + 1) * (t + 1) := Nat.le_mul_of_pos_left _ hpos
    calc t ≤ s * (s ^ 2 + s + 1) * (t + 1) := h1
      _ = (s * (s ^ 2 + s + 1) * (t + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (s * (s ^ 2 + s + 1) * (t + 1)) ^ (120 * (s ^ 2 + s + 1)) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- Induction on `d ≥ 2`: for every `s ≥ 2` and `d ≥ 2`, `HypothesisA s d f` holds for some
increasing integral polynomial `f`. -/
theorem exists_hypothesisA {s d : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ f : Polynomial ℤ, HypothesisA s d f := by
  induction d, hd using Nat.le_induction with
  | base => exact hypothesisA_two hs
  | succ k _ ih =>
    obtain ⟨f, hA⟩ := ih
    exact hypothesisA_succ hA

/-- Upper-envelope nonnegative polynomial `absPoly p : Polynomial ℕ` obtained by replacing each
coefficient of `p : Polynomial ℤ` with its absolute value. -/
private noncomputable def absPoly (p : Polynomial ℤ) : Polynomial ℕ :=
  ∑ i ∈ p.support, Polynomial.monomial i (p.coeff i).natAbs

private lemma eval_le_absPoly_eval (p : Polynomial ℤ) (n : ℕ) :
    p.eval (n : ℤ) ≤ (((absPoly p).eval n : ℕ) : ℤ) := by
  have habs : (absPoly p).eval n = ∑ i ∈ p.support, (p.coeff i).natAbs * n ^ i := by
    change (Polynomial.evalRingHom n) (absPoly p) = _
    dsimp only [absPoly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Polynomial.eval n (Polynomial.monomial i (p.coeff i).natAbs) = _
    exact Polynomial.eval_monomial
  rw [habs, Polynomial.eval_eq_sum, Polynomial.sum_def]
  push_cast
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self (p.coeff i)) (pow_nonneg (Int.natCast_nonneg n) i)

/-- Monotonicity of `SimpleGraph.radiusTwoTree` in its parameter: for `s₁ ≤ s₂`,
`radiusTwoTree s₁ s₁` is an induced subgraph of `radiusTwoTree s₂ s₂`. -/
private lemma radiusTwoTree_isIndContained_of_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    SimpleGraph.radiusTwoTree s₁ s₁ ⊴ SimpleGraph.radiusTwoTree s₂ s₂ := by
  let φ : Option (Fin s₁ × Option (Fin s₁)) → Option (Fin s₂ × Option (Fin s₂))
    | none => none
    | some (i, none) => some (Fin.castLE h i, none)
    | some (i, some j) => some (Fin.castLE h i, some (Fin.castLE h j))
  have hinj : Function.Injective φ := by
    rintro (_ | ⟨i₁, _ | j₁⟩) (_ | ⟨i₂, _ | j₂⟩) heq
    · rfl
    · simp [φ] at heq
    · simp [φ] at heq
    · simp [φ] at heq
    · simp only [φ, Option.some.injEq, Prod.mk.injEq, and_true] at heq
      rw [Fin.castLE_injective h heq]
    · simp [φ] at heq
    · simp [φ] at heq
    · simp [φ] at heq
    · simp only [φ, Option.some.injEq, Prod.mk.injEq] at heq
      rw [Fin.castLE_injective h heq.1, Fin.castLE_injective h heq.2]
  refine ⟨⟨⟨φ, hinj⟩, ?_⟩⟩
  rintro (_ | ⟨i₁, _ | j₁⟩) (_ | ⟨i₂, _ | j₂⟩) <;>
    simp [φ, (Fin.castLE_injective h).eq_iff]

/-- **Main theorem for universal radius-two trees $H_s$**: for every `2 ≤ s` and `1 ≤ d`, there
exists a polynomial `f : Polynomial ℕ` such that every finite induced-$H_s$-free graph `G`
satisfies `G.chromaticNumber ≤ f.eval (completeEquipartiteNum G d)`. -/
theorem mainthm_radiusTwoTree.{u} {s d : ℕ} (hs : 2 ≤ s) (hd : 1 ≤ d) :
    ∃ f : Polynomial ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s) →
        G.chromaticNumber ≤ ((f.eval (completeEquipartiteNum G d) : ℕ) : ℕ∞) := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨fℤ, hA⟩ := exists_hypothesisA hs hd2
    refine ⟨absPoly fℤ, fun V _ G hG ↦ ?_⟩
    have h1 := hA.chromaticNumber_le hG
    have h2 : hA.bound (completeEquipartiteNum G d) ≤
        (absPoly fℤ).eval (completeEquipartiteNum G d) := by
      have hint := eval_le_absPoly_eval fℤ (completeEquipartiteNum G d)
      rw [← hA.coe_bound] at hint
      exact Int.ofNat_le.mp hint
    exact h1.trans (Nat.cast_le.mpr h2)
  · have hd1 : d = 1 := by omega
    subst hd1
    refine ⟨Polynomial.X, fun V _ G _ ↦ ?_⟩
    have : Fintype V := Fintype.ofFinite V
    rw [Polynomial.eval_X, completeEquipartiteNum_one, Nat.card_eq_fintype_card]
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr G.colorable_of_fintype

/-- **Main theorem.** For every finite tree `H` of radius at most `2` and
every integer `d ≥ 1`, there exists a polynomial `f : Polynomial ℕ` such that every finite
induced-`H`-free graph `G` satisfies
`G.chromaticNumber ≤ f.eval (completeEquipartiteNum G d)`. -/
theorem mainthm.{u, v} {W : Type u} [Finite W] {H : SimpleGraph W}
    (hH : H.IsTree) (hr : H.radius ≤ 2) {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : Polynomial ℕ, ∀ (V : Type v) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree H →
        G.chromaticNumber ≤ ((f.eval (completeEquipartiteNum G d) : ℕ) : ℕ∞) := by
  let s : ℕ := max 2 (Nat.card W)
  have hHsub : H ⊴ SimpleGraph.radiusTwoTree s s :=
    (SimpleGraph.isIndContained_radiusTwoTree_of_isTree_of_radius_le_two hH hr).trans
      (radiusTwoTree_isIndContained_of_le (le_max_right 2 (Nat.card W)))
  obtain ⟨f, hf⟩ := mainthm_radiusTwoTree.{v} (le_max_left 2 (Nat.card W)) hd
  exact ⟨f, fun V _ G hG ↦ hf V G (hG.mono_right hHsub)⟩

/-- For every finite graph `G`, `completeEquipartiteNum G (G.cliqueNum + 1) = 0`. -/
theorem completeEquipartiteNum_cliqueNum_succ {V : Type*} [Finite V] (G : SimpleGraph V) :
    completeEquipartiteNum G (G.cliqueNum + 1) = 0 := by
  by_contra hne
  have hpos : 1 ≤ completeEquipartiteNum G (G.cliqueNum + 1) := by omega
  have hsub := completeEquipartiteGraph_isContained_of_le_completeEquipartiteNum
    (Nat.succ_pos G.cliqueNum) hpos
  obtain ⟨K⟩ := SimpleGraph.completeEquipartiteGraph_isContained_iff.mp hsub
  classical
  have hparts : K.parts.card = G.cliqueNum + 1 := K.card_parts.resolve_right (by omega)
  let pick : Finset V → V := fun p ↦
    if h : p.Nonempty then h.choose else
      (Classical.choice (Finset.card_pos.mp (by omega : 0 < K.parts.card)).to_subtype).1 |>
        fun q ↦ (Finset.card_pos.mp (by rw [K.card_mem_parts (Finset.card_pos.mp
          (by omega : 0 < K.parts.card)).choose_spec]; omega : 0 < _)).choose
  have hpick_mem : ∀ p ∈ K.parts, pick p ∈ p := by
    intro p hp
    have hne_p : p.Nonempty := Finset.card_pos.mp (by rw [K.card_mem_parts hp]; omega)
    simp only [pick, hne_p, ↓reduceDIte]
    exact hne_p.choose_spec
  have hdisj := K.disjoint
  have hpick_inj : Set.InjOn pick (K.parts : Set (Finset V)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne_p
    exact Finset.disjoint_left.mp (hdisj hp₁ hp₂ hne_p)
      (hpick_mem p₁ hp₁) (heq ▸ hpick_mem p₂ hp₂)
  have hclique : G.IsClique (K.parts.image pick : Set V) := by
    intro u hu v hv huv
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hv
    have hpne : p₁ ≠ p₂ := fun h ↦ huv (h ▸ rfl)
    exact K.isCompleteBetween hp₁ hp₂ hpne (hpick_mem p₁ hp₁) (hpick_mem p₂ hp₂)
  have hle := hclique.card_le_cliqueNum
  rw [Finset.card_image_of_injOn hpick_inj, hparts] at hle
  omega

/-- If for every `d ≥ 1` the class of `H`-free graphs satisfies a polynomial chromatic bound in
`τ_d(G)`, then `H` is $\chi$-bounded (Section 1 remark, `main.tex` lines 125–126 and 150). -/
theorem isChiBoundedFor_of_poly_completeEquipartiteNum {W : Type*} {H : SimpleGraph W}
    (hpoly : ∀ d : ℕ, 1 ≤ d → ∃ f : Polynomial ℕ,
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree H →
          G.chromaticNumber ≤ ((f.eval (completeEquipartiteNum G d) : ℕ) : ℕ∞)) :
    H.IsChiBoundedFor := by
  let g : ℕ → ℕ := fun ω ↦ (hpoly (ω + 1) (Nat.succ_pos ω)).choose.eval 0
  refine ⟨g, fun V _ G hG ↦ ?_⟩
  have hbound := (hpoly (G.cliqueNum + 1) (Nat.succ_pos G.cliqueNum)).choose_spec V G hG
  rwa [completeEquipartiteNum_cliqueNum_succ G] at hbound

/-- **Kierstead–Penrice theorem.** Every finite tree `H` of radius at most
`2` defines a $\chi$-bounded class, derived unconditionally from `mainthm`. -/
theorem kierstead {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsTree) (hr : H.radius ≤ 2) :
    H.IsChiBoundedFor :=
  isChiBoundedFor_of_poly_completeEquipartiteNum fun _ hd ↦ mainthm hH hr hd

/-- **Gyárfás–Sumner conjecture (, `main.tex` lines 75–77)**, recalled from
`SimpleGraph.GyarfasSumnerConjecture`. -/
abbrev gyarfasSumnerConjecture : Prop :=
  SimpleGraph.GyarfasSumnerConjecture

/-- **Forest equivalence for the Gyárfás–Sumner conjecture**, recalled from
`SimpleGraph.gyarfasSumnerConjecture_iff_forest`. -/
theorem gyarfasSumnerConjecture_iff_forest :
    gyarfasSumnerConjecture ↔
      ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic → H.IsChiBoundedFor :=
  SimpleGraph.gyarfasSumnerConjecture_iff_forest

/-- **Polynomial Gyárfás–Sumner / Esperet conjecture for forests (, `main.tex`
lines 99–101)**, recalled from `SimpleGraph.EsperetForestConjecture`. -/
abbrev esperetForestConjecture : Prop :=
  SimpleGraph.EsperetForestConjecture

/-- **Section 1 remark on Esperet's conjecture (`main.tex` lines 122–124)**: assuming
`SimpleGraph.EsperetForestConjecture`, for every finite forest `H` and integer `d ≥ 1`, there is
a polynomial `f : Polynomial ℕ` such that every finite induced-`H`-free graph `G` satisfies
`G.chromaticNumber ≤ f.eval (completeEquipartiteNum G d)`. -/
theorem esperetForestConjecture_implies_poly_completeEquipartiteNum.{u, v}
    (hE : SimpleGraph.EsperetForestConjecture) {W : Type u} [Finite W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : Polynomial ℕ, ∀ (V : Type v) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree H →
        G.chromaticNumber ≤ ((f.eval (completeEquipartiteNum G d) : ℕ) : ℕ∞) := by
  obtain ⟨p, hp⟩ := (SimpleGraph.isPolyChiBoundedFor_def H).mp (hE.isPolyChiBoundedFor hH)
  refine ⟨p.comp (Polynomial.C d * Polynomial.X + Polynomial.C d), fun V _ G hG ↦ ?_⟩
  have h1 := hp.chromaticNumber_le hG
  have hdiv : G.cliqueNum / d ≤ completeEquipartiteNum G d :=
    cliqueNum_div_le_completeEquipartiteNum G hd
  have hω : G.cliqueNum ≤ d * completeEquipartiteNum G d + d := by
    have hmod := Nat.div_add_mod G.cliqueNum d
    have hrem : G.cliqueNum % d < d := Nat.mod_lt G.cliqueNum (by omega)
    have hmul : d * (G.cliqueNum / d) ≤ d * completeEquipartiteNum G d :=
      Nat.mul_le_mul_left d hdiv
    omega
  have hmono : p.eval G.cliqueNum ≤ p.eval (d * completeEquipartiteNum G d + d) :=
    polynomial_eval_mono p hω
  have heval : (p.comp (Polynomial.C d * Polynomial.X + Polynomial.C d)).eval
      (completeEquipartiteNum G d) = p.eval (d * completeEquipartiteNum G d + d) := by
    simp [Polynomial.eval_comp]
  rw [heval]
  exact h1.trans (Nat.cast_le.mpr hmono)

end MainTheorems

/-! ### 3. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity of `HypothesisA` and `mainthm`: `HypothesisA 2 2` is inhabited, and
`K_{2, 2}` is a concrete finite graph with edges that is induced-$H_2$-free and satisfies
`completeEquipartiteNum K_{2, 2} 2 = 2` and `completeEquipartiteNum K_{2, 2} 3 = 0`. -/
theorem hypothesisA_two_two_witness :
    (∃ f : Polynomial ℤ, HypothesisA 2 2 f) ∧
    (SimpleGraph.completeEquipartiteGraph 2 2).IsInducedSubgraphFree
      (SimpleGraph.radiusTwoTree 2 2) ∧
    completeEquipartiteNum (SimpleGraph.completeEquipartiteGraph 2 2) 2 = 2 ∧
    completeEquipartiteNum (SimpleGraph.completeEquipartiteGraph 2 2) 3 = 0 := by
  have hfree : (SimpleGraph.completeEquipartiteGraph 2 2).IsInducedSubgraphFree
      (SimpleGraph.radiusTwoTree 2 2) := by
    rintro ⟨emb⟩
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_prod, Fintype.card_option] at hcard
  have htau2 : completeEquipartiteNum (SimpleGraph.completeEquipartiteGraph 2 2) 2 = 2 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      have h3 : 3 ≤ completeEquipartiteNum (SimpleGraph.completeEquipartiteGraph 2 2) 2 := by
        omega
      have hsub := (le_completeEquipartiteNum_iff (by omega : 1 ≤ 2)).mp h3
      obtain ⟨emb⟩ := hsub
      have hcard := Fintype.card_le_of_injective emb emb.injective
      simp [Fintype.card_prod] at hcard
    · exact (le_completeEquipartiteNum_iff (by omega : 1 ≤ 2)).mpr (SimpleGraph.IsContained.refl _)
  have htau3 : completeEquipartiteNum (SimpleGraph.completeEquipartiteGraph 2 2) 3 = 0 := by
    by_contra hne
    have h1 : 1 ≤ completeEquipartiteNum (SimpleGraph.completeEquipartiteGraph 2 2) 3 := by omega
    have hsub := (le_completeEquipartiteNum_iff (by omega : 1 ≤ 3)).mp h1
    obtain ⟨emb⟩ := hsub
    have h01 := emb.toHom.map_rel
      (show (SimpleGraph.completeEquipartiteGraph 3 1).Adj (0, 0) (1, 0) by
        simp [SimpleGraph.completeEquipartiteGraph])
    have h02 := emb.toHom.map_rel
      (show (SimpleGraph.completeEquipartiteGraph 3 1).Adj (0, 0) (2, 0) by
        simp [SimpleGraph.completeEquipartiteGraph])
    have h12 := emb.toHom.map_rel
      (show (SimpleGraph.completeEquipartiteGraph 3 1).Adj (1, 0) (2, 0) by
        simp [SimpleGraph.completeEquipartiteGraph])
    simp only [SimpleGraph.completeEquipartiteGraph_adj] at h01 h02 h12
    omega
  exact ⟨hypothesisA_two (by omega), hfree, htau2, htau3⟩

/-- Joint non-vacuity of `Template`, `TemplateSeq`, and `Is8Nice`: on `K_{2, 2}` (which is
induced-$H_2$-free with `completeEquipartiteNum K_{2, 2} 3 = 0 < 2`), there exists a nonempty
8-nice `(2, 2)`-template sequence with 1 template and 4 vertices. -/
theorem templateSeq_is8Nice_nontrivial_witness :
    ∃ S : TemplateSeq (SimpleGraph.completeEquipartiteGraph 2 2) 2 2 2 2,
      S.indices.card = 1 ∧ S.vertexSet.card = 4 ∧ S.Is8Nice := by
  let G := SimpleGraph.completeEquipartiteGraph 2 2
  let p0 : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
  let p1 : Finset (Fin 2 × Fin 2) := {(1, 0), (1, 1)}
  have hp01 : p0 ≠ p1 := by decide
  let C : G.CompleteEquipartiteSubgraph 2 2 :=
    { parts := {p0, p1}
      card_parts := Or.inl (by simp [hp01])
      card_mem_parts := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · decide
        · rw [Finset.mem_singleton.mp hp']; decide
      isCompleteBetween := by
        intro q₁ hq₁ q₂ hq₂ hne u hu v hv
        rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
          rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
        · exact (hne rfl).elim
        · rw [Finset.mem_singleton.mp hq₂'] at hv
          change u ∈ ({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) at hu
          change v ∈ ({(1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) at hv
          rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hv with rfl | hv'
          · decide
          · rw [Finset.mem_singleton.mp hv']; decide
          · rw [Finset.mem_singleton.mp hu']; decide
          · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']; decide
        · rw [Finset.mem_singleton.mp hq₁'] at hu
          change u ∈ ({(1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) at hu
          change v ∈ ({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) at hv
          rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hv with rfl | hv'
          · decide
          · rw [Finset.mem_singleton.mp hv']; decide
          · rw [Finset.mem_singleton.mp hu']; decide
          · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']; decide
        · rw [Finset.mem_singleton.mp hq₁', Finset.mem_singleton.mp hq₂'] at hne
          exact (hne rfl).elim }
  have hCstable : IsStableCore G 2 2 C := by
    rw [isStableCore_iff]
    intro p hp u hu v hv _ hadj
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · change u ∈ ({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) at hu
      change v ∈ ({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) at hv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
      · rw [Finset.mem_singleton.mp hv'] at hadj
        simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
      · rw [Finset.mem_singleton.mp hu'] at hadj
        simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
      · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hadj
        simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
    · rw [Finset.mem_singleton.mp hp'] at hu hv
      change u ∈ ({(1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) at hu
      change v ∈ ({(1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) at hv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
      · rw [Finset.mem_singleton.mp hv'] at hadj
        simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
      · rw [Finset.mem_singleton.mp hu'] at hadj
        simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
      · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hadj
        simp [G, SimpleGraph.completeEquipartiteGraph] at hadj
  let T : Template G 2 2 2 2 :=
    { core := C
      isStable := hCstable
      verts := C.verts
      core_subset := Finset.Subset.refl _
      many_neighbors := fun _ hv hnot ↦ (hnot hv).elim
      many_nonneighbors := fun _ hv hnot ↦ (hnot hv).elim }
  let S : TemplateSeq G 2 2 2 2 :=
    { indices := {0}
      tpl := fun _ ↦ T
      pairwiseDisjoint := by simp
      ordered := by simp }
  have hverts : S.vertexSet = C.verts := by
    ext v
    simp [S, T]
  have h1 : S.Is1Nice := by
    rw [TemplateSeq.is1Nice_iff]
    intro i hi v hv hnot
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    rw [hverts] at hv
    exact (hnot hv).elim
  have h2 : S.Is2Nice := by
    rw [TemplateSeq.is2Nice_iff]
    refine ⟨h1, fun v hv ↦ ?_⟩
    have hemp : {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).core.verts ∧
        ∃ A ∈ (S.tpl i).core.parts,
          2 ^ 3 * 2 ^ (2 - 1) ≤ ({u : Fin 2 × Fin 2 | u ∈ A ∧ G.Adj v u} : Set _).ncard} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hi, hnot, -⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      exact hnot (by simpa [S, T, hverts] using hv)
    rw [hemp, Set.ncard_empty]
    decide
  have h3 : S.Is3Nice := by
    rw [TemplateSeq.is3Nice_iff]
    refine ⟨h2, fun i hi j hj hne ↦ ?_⟩
    exact (hne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
  have h4 : S.Is4Nice := by
    rw [TemplateSeq.is4Nice_iff]
    refine ⟨h3, fun v hv ↦ ?_⟩
    have hemp : {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
        ∃ u ∈ (S.tpl i).core.verts, G.Adj v u} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hi, hnot, -⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      exact hnot (by simpa [S, T, hverts] using hv)
    rw [hemp, Set.ncard_empty]
    decide
  have h5 : S.Is5Nice := by
    rw [TemplateSeq.is5Nice_iff]
    refine ⟨h4, fun i hi j hj hne ↦ ?_⟩
    exact (hne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
  have h6 : S.Is6Nice := by
    rw [TemplateSeq.is6Nice_iff]
    refine ⟨h5, fun v hv ↦ ?_⟩
    have hemp : {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
        ∃ u ∈ (S.tpl i).verts, G.Adj v u} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hi, hnot, -⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      exact hnot (by simpa [S, T, hverts] using hv)
    rw [hemp, Set.ncard_empty]
    decide
  have h7 : S.Is7Nice := by
    rw [TemplateSeq.is7Nice_iff]
    refine ⟨h6, fun i hi ↦ ?_⟩
    have hemp : {j ∈ (S.indices : Set ℤ) | j ≠ i ∧
        ∃ v ∈ (S.tpl i).verts, (2 * 2) ^ 2 ≤
          ({u : Fin 2 × Fin 2 | u ∈ (S.tpl j).verts ∧ G.Adj v u} : Set _).ncard} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hj, hne, -⟩
      exact hne ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hi).symm)
    rw [hemp, Set.ncard_empty]
    decide
  have h8 : S.Is8Nice := by
    rw [TemplateSeq.is8Nice_iff]
    refine ⟨h7, fun i hi v _ ↦ ?_⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    have hemp :
        {u : Fin 2 × Fin 2 | u ∈ S.vertexSet ∧ u ∉ (S.tpl 0).verts ∧ G.Adj v u} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu, hnot, -⟩
      exact hnot (by simpa [S, T, hverts] using hu)
    rw [hemp, Set.ncard_empty]
    decide
  refine ⟨S, Finset.card_singleton 0, ?_, h8⟩
  rw [hverts, C.card_verts]

end NonVacuity

/-! ### 4. Compiling Counterexamples for Minor Source Discrepancies -/

section DiscrepancyCounterexamples

/-- **Counterexample to  at $\tau_2(G) = 0$ (`main.tex` lines 119–121)**:
the 1-vertex graph `K_1` (`⊥ : SimpleGraph (Fin 1)`) is induced-$H_2$-free with
`completeEquipartiteNum K_1 2 = 0` and `chromaticNumber K_1 = 1`, yet `¬ (1 ≤ 0 ^ c)` for all
`c ≥ 1`. -/
theorem poly1_counterexample_K1 :
    let G : SimpleGraph (Fin 1) := ⊥
    G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) ∧
    completeEquipartiteNum G 2 = 0 ∧
    G.chromaticNumber = 1 ∧
    ∀ c : ℕ, 1 ≤ c → ¬ (G.chromaticNumber ≤ ((completeEquipartiteNum G 2 ^ c : ℕ) : ℕ∞)) := by
  let G : SimpleGraph (Fin 1) := ⊥
  have hfree : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) := by
    rintro ⟨emb⟩
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_option] at hcard
  have htau : completeEquipartiteNum G 2 = 0 := by
    by_contra hne
    have h1 : 1 ≤ completeEquipartiteNum G 2 := by omega
    obtain ⟨emb⟩ := (le_completeEquipartiteNum_iff (by omega : 1 ≤ 2)).mp h1
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_prod] at hcard
  have hchi : G.chromaticNumber = 1 := by
    refine le_antisymm ?_ ?_
    · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
        ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 1)) fun hadj _ ↦ hadj⟩
    · have h1 : (1 : ℕ) ≤ G.cliqueNum := by
        rw [SimpleGraph.cliqueNum_bot]
      exact (Nat.cast_le.mpr h1).trans SimpleGraph.cliqueNum_le_chromaticNumber
  refine ⟨hfree, htau, hchi, fun c hc hle ↦ ?_⟩
  rw [htau, hchi, Nat.zero_pow (by omega)] at hle
  norm_cast at hle

/-- **Counterexample to  at $\tau_2(G) = 1$ (`main.tex` lines 119–121)**:
the triangle `K_3` (`⊤ : SimpleGraph (Fin 3)`) is induced-$H_2$-free with
`completeEquipartiteNum K_3 2 = 1` and `chromaticNumber K_3 = 3`, yet `¬ (3 ≤ 1 ^ c)` for all
`c : ℕ`. -/
theorem poly1_counterexample_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) ∧
    completeEquipartiteNum G 2 = 1 ∧
    G.chromaticNumber = 3 ∧
    ∀ c : ℕ, ¬ (G.chromaticNumber ≤ ((completeEquipartiteNum G 2 ^ c : ℕ) : ℕ∞)) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hfree : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) := by
    rintro ⟨emb⟩
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_option] at hcard
  have htau : completeEquipartiteNum G 2 = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      have h2 : 2 ≤ completeEquipartiteNum G 2 := by omega
      obtain ⟨emb⟩ := (le_completeEquipartiteNum_iff (by omega : 1 ≤ 2)).mp h2
      have hcard := Fintype.card_le_of_injective emb emb.injective
      simp [Fintype.card_prod] at hcard
    · refine (le_completeEquipartiteNum_iff (by omega : 1 ≤ 2)).mpr ?_
      refine ⟨⟨⟨fun p ↦ Fin.castLE (by omega) p.1, fun {p q} hadj ↦ ?_⟩, fun p q heq ↦ ?_⟩⟩
      · have hne : p.1 ≠ q.1 := hadj
        exact fun h ↦ hne (Fin.castLE_injective (by omega) h)
      · exact Prod.ext (Fin.castLE_injective (by omega) heq) (Subsingleton.elim _ _)
  have hchi : G.chromaticNumber = 3 := by
    refine le_antisymm ?_ ?_
    · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr G.colorable_of_fintype
    · have h3 : (3 : ℕ) ≤ G.cliqueNum := by
        rw [SimpleGraph.cliqueNum_top]
        simp
      exact (Nat.cast_le.mpr h3).trans SimpleGraph.cliqueNum_le_chromaticNumber
  refine ⟨hfree, htau, hchi, fun c hle ↦ ?_⟩
  rw [htau, hchi, one_pow] at hle
  norm_cast at hle

/-- **Counterexample to `ω(G) ≤ d * t` in the proof of  (`main.tex` line 724)**:
for `d = 2` and `t = 2`, the complete graph `K_5` (`⊤ : SimpleGraph (Fin 5)`) is induced-$H_2$-free
and satisfies `completeEquipartiteNum K_5 3 = 1 < 2 = t`, yet `K_5.cliqueNum = 5 > 4 = d * t`. -/
theorem fourNice_cliqueNum_counterexample_K5 :
    let G : SimpleGraph (Fin 5) := ⊤
    G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) ∧
    completeEquipartiteNum G 3 < 2 ∧
    2 * 2 < G.cliqueNum := by
  let G : SimpleGraph (Fin 5) := ⊤
  have hfree : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) := by
    rintro ⟨emb⟩
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_option] at hcard
  have htau : completeEquipartiteNum G 3 < 2 := by
    rw [completeEquipartiteNum_lt_iff (by omega : 1 ≤ 3)]
    rintro ⟨emb⟩
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_prod] at hcard
  have hω : 2 * 2 < G.cliqueNum := by
    rw [SimpleGraph.cliqueNum_top]
    simp
  exact ⟨hfree, htau, hω⟩

/-- **Counterexample to $w(t) = s^4 t^s + s$ in  (`main.tex` line 860)**:
at $s = 2, t = 1$, $w(1) = 2^4 \cdot 1^2 + 2 = 18 < 22 = (2 - 1) \cdot 2^2 \cdot 1^{2-1} +
2^4 \cdot 1^{2-1} + 2$, violating the hypothesis of  (`main.tex` line 717). -/
theorem summary_w_counterexample :
    let s := 2
    let t := 1
    s ^ 4 * t ^ s + s < (s - 1) * s ^ 2 * t ^ (s - 1) + s ^ 4 * t ^ (s - 1) + s := by
  decide

/-- **Counterexample to applying  to $s$ sets in the proof of
(`main.tex` lines 504–510)**: for `s = 2, d = 2, t = 2` and any part size `M`, the complete
bipartite graph `G = K_{M, M}` is induced-$H_2$-free and satisfies
`completeEquipartiteNum G 3 = 0 < 2`, its two parts `L 0, L 1` are pairwise disjoint of size `M`,
yet no `2`-element index subset `I ⊆ Fin 2` admits nonempty subsets `X i ⊆ L i` whose union is an
independent set in `G`. -/
theorem colourdense_levels2_counterexample (M : ℕ) :
    let G := SimpleGraph.completeEquipartiteGraph 2 M
    let L : Fin 2 → Finset (Fin 2 × Fin M) := fun i ↦
      Finset.univ.filter (fun v ↦ v.1 = i)
    G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) ∧
    completeEquipartiteNum G 3 < 2 ∧
    (∀ i, (L i).card = M) ∧
    Disjoint (L 0) (L 1) ∧
    ¬ ∃ (X : Fin 2 → Finset (Fin 2 × Fin M)),
        (∀ i, X i ⊆ L i ∧ 1 ≤ (X i).card) ∧
        G.IsIndepSet (⋃ i : Fin 2, (X i : Set (Fin 2 × Fin M))) := by
  let G := SimpleGraph.completeEquipartiteGraph 2 M
  let L : Fin 2 → Finset (Fin 2 × Fin M) := fun i ↦ Finset.univ.filter (fun v ↦ v.1 = i)
  have hfree : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree 2 2) := by
    rintro ⟨emb⟩
    have h0 : G.Adj (emb none) (emb (some (0, none))) :=
      emb.map_rel_iff.mpr (by simp)
    have h1 : G.Adj (emb none) (emb (some (1, none))) :=
      emb.map_rel_iff.mpr (by simp)
    have h10 : G.Adj (emb (some (1, none))) (emb (some (1, some 0))) :=
      emb.map_rel_iff.mpr (by simp)
    have hnot : ¬ G.Adj (emb (some (0, none))) (emb (some (1, some 0))) := by
      rw [emb.map_rel_iff]
      simp
    simp only [G, SimpleGraph.completeEquipartiteGraph_adj] at h0 h1 h10 hnot
    omega
  have htau : completeEquipartiteNum G 3 < 2 := by
    rw [completeEquipartiteNum_lt_iff (by omega : 1 ≤ 3)]
    rintro ⟨emb⟩
    have h01 := emb.toHom.map_rel
      (show (SimpleGraph.completeEquipartiteGraph 3 2).Adj (0, 0) (1, 0) by
        simp [SimpleGraph.completeEquipartiteGraph])
    have h02 := emb.toHom.map_rel
      (show (SimpleGraph.completeEquipartiteGraph 3 2).Adj (0, 0) (2, 0) by
        simp [SimpleGraph.completeEquipartiteGraph])
    have h12 := emb.toHom.map_rel
      (show (SimpleGraph.completeEquipartiteGraph 3 2).Adj (1, 0) (2, 0) by
        simp [SimpleGraph.completeEquipartiteGraph])
    simp only [G, SimpleGraph.completeEquipartiteGraph_adj] at h01 h02 h12
    omega
  have hcard : ∀ i, (L i).card = M := fun i ↦ by
    have hbij : (L i).card = (Finset.univ : Finset (Fin M)).card := by
      refine Finset.card_bij (fun v _ ↦ v.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) heq
      · intro j _
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    simpa using hbij
  have hdisj : Disjoint (L 0) (L 1) := by
    refine Finset.disjoint_left.mpr fun v hv0 hv1 ↦ ?_
    have h0 := (Finset.mem_filter.mp hv0).2
    have h1 := (Finset.mem_filter.mp hv1).2
    omega
  have hno : ¬ ∃ (X : Fin 2 → Finset (Fin 2 × Fin M)),
      (∀ i, X i ⊆ L i ∧ 1 ≤ (X i).card) ∧
      G.IsIndepSet (⋃ i : Fin 2, (X i : Set (Fin 2 × Fin M))) := by
    rintro ⟨X, hX, hind⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := (hX 0).2; omega : 0 < (X 0).card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := (hX 1).2; omega : 0 < (X 1).card)
    have hu0 : u.1 = 0 := (Finset.mem_filter.mp ((hX 0).1 hu)).2
    have hv1 : v.1 = 1 := (Finset.mem_filter.mp ((hX 1).1 hv)).2
    have huv : G.Adj u v := by
      simp only [G, SimpleGraph.completeEquipartiteGraph_adj]
      omega
    exact hind (Set.mem_iUnion.mpr ⟨0, hu⟩) (Set.mem_iUnion.mpr ⟨1, hv⟩) huv.ne huv
  exact ⟨hfree, htau, hcard, hdisj, hno⟩

/-- **Counterexample to `(Thus V(C) ⊆ P.)` in  at `w = 1` (`main.tex` line
487)**: on `K_2` (`⊤ : SimpleGraph (Fin 2)`), the stable `(1, 2)`-core `C` with parts `{0}` and
`{1}` has no vertex in `C.verts` with a non-neighbor in `C.verts`. -/
theorem colourdense_w1_core_not_subset :
    let G : SimpleGraph (Fin 2) := ⊤
    ∃ C : G.CompleteEquipartiteSubgraph 2 1,
      IsStableCore G 1 2 C ∧
      ∀ v ∈ C.verts, ¬ ∃ u ∈ C.verts, u ≠ v ∧ ¬ G.Adj v u := by
  let G : SimpleGraph (Fin 2) := ⊤
  let p0 : Finset (Fin 2) := {0}
  let p1 : Finset (Fin 2) := {1}
  have hp01 : p0 ≠ p1 := by decide
  let C : G.CompleteEquipartiteSubgraph 2 1 :=
    { parts := {p0, p1}
      card_parts := Or.inl (by simp [hp01])
      card_mem_parts := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · decide
        · rw [Finset.mem_singleton.mp hp']; decide
      isCompleteBetween := by
        intro q₁ hq₁ q₂ hq₂ hne u hu v hv
        rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
          rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
        · exact (hne rfl).elim
        · rw [Finset.mem_singleton.mp hq₂'] at hv
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
          decide
        · rw [Finset.mem_singleton.mp hq₁'] at hu
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
          decide
        · rw [Finset.mem_singleton.mp hq₁', Finset.mem_singleton.mp hq₂'] at hne
          exact (hne rfl).elim }
  refine ⟨C, isStableCore_iff.mpr fun p hp u hu v hv huv _ ↦ ?_, fun v _ ⟨u, _, huv, hna⟩ ↦ ?_⟩
  · rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
    · rw [Finset.mem_singleton.mp hp'] at hu hv
      exact huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
  · exact hna huv.symm

end DiscrepancyCounterexamples

end Papers.arxiv_2202_05557
