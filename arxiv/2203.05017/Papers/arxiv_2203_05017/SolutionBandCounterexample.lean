module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.BernsteinCertificates
public import Papers.arxiv_2203_05017.JumpProjection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Full `(0.301, 0.429)` Five-Solution Band Claim (`F₀ = 0.301005`)

This module formalizes the refutation of the concluding claim of Subsection 4.3
of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*
(`arXiv:2203.05017v1`, `Duffing1-2-3-v6b.tex`, line 616), which
states that Eq. `(A0)` has five solutions for `F₀ ∈ (0.301, 0.429)`.

Because the lower equal-frequency crossing occurs near `F₀ ≈ 0.30100722` (see
`exists_equal_freq_jumps_near_0_301`), at `F₀ = 301005 / 1000000 ∈ (0.301, 0.429)` and benchmark
parameters `(γ, ζ, F) = (0.0783, 0.025, 0.1)`, Eq. `(A0)` admits **at most three** real roots
for every real frequency `Ω : ℝ` (`steadyFn_301005_at_most_three_roots`), yielding a compiling
counterexample (`erratum_five_steadyStates_band_counterexample`).

## Main declarations

* `Papers.arxiv_2203_05017.steadyFn_301005_at_most_three_roots`:
  impossibility of four strictly ordered real roots of `steadyFn` at `F₀ = 301005 / 1000000` for any
  frequency `Ω : ℝ`.
* `Papers.arxiv_2203_05017.erratum_five_steadyStates_band_counterexample`:
  refutation of five strictly ordered real roots of `steadyFn` at `F₀ = 301005 / 1000000`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.3,
  , line 616): `Papers.arxiv_2203_05017.steadyFn_301005_at_most_three_roots`,
  `Papers.arxiv_2203_05017.erratum_five_steadyStates_band_counterexample`.

## Formalization Notes

* Subsection 4.3, line 616: states that Eq. `(A0)` has five solutions for `F₀ ∈ (0.301, 0.429)`
  at `(γ, ζ, F) = (0.0783, 0.025, 0.1)`. Because `0.301005` lies below the lower double-tangency
  crossing near `0.30100722`, Eq. `(A0)` has at most three real roots for every `Ω : ℝ` at
  `F₀ = 301005 / 1000000`.
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Root Confinement to `[63 / 200, 157 / 100]` at `F₀ = 301005 / 1000000` -/

private def ndiscwTail : List ℤ :=
  [2693556546921, -11185680250, -27933264000000, 2102013032580, 5819430000, 7266240000000,
   -1640380928400, -756900000, 0, 237061080000]

private lemma ndiscwTail_pos :
    ∀ a ∈ Set.Icc (0 : ℝ) (63 / 200), 0 < lEval ndiscwTail a := fun a ha ↦
  lEval_pos_Icc (xs := ndiscwTail) (q := 200) (p := 0) (r := 63) (by decide) (by decide)
    (by decide) (by decide) a ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma root_mem_ce_Icc {Ω a : ℝ}
    (ha : steadyFn Ω a benchmarkGamma benchmarkZeta benchmarkF (301005 / 1000000) = 0) :
    a ∈ Set.Icc (63 / 200 : ℝ) (157 / 100) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  obtain ⟨ha_pos, hcub⟩ := pos_and_cube_lt_of_steadyFn_eq_zero hγ hF (by norm_num) ha
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hpos_disc : 0 < lEval ndiscwTail a := ndiscwTail_pos a ⟨ha_pos.le, hlt.le⟩
    set w : ℝ := Ω ^ 2
    set A₂ : ℝ := 4 * a ^ 2 * (benchmarkGamma * a ^ 3 - 301005 / 1000000)
    set A₁ : ℝ := (benchmarkGamma * a ^ 3 - 301005 / 1000000) *
      (16 * benchmarkZeta ^ 2 * a ^ 2 - 4 * a * (5 * benchmarkGamma * a ^ 3 + 301005 / 1000000))
    set A₀c : ℝ := steadyFnX 0 a benchmarkGamma benchmarkZeta benchmarkF (301005 / 1000000)
    have hquad : A₂ * w ^ 2 + A₁ * w + A₀c = 0 := by
      rw [← ha, steadyFn_eq_steadyFnX]
      simp only [w, A₂, A₁, A₀c, steadyFnX_def]
      ring
    have hsq : (2 * A₂ * w + A₁) ^ 2 = A₁ ^ 2 - 4 * A₂ * A₀c := by
      have hid : 4 * A₂ * (A₂ * w ^ 2 + A₁ * w + A₀c) =
          (2 * A₂ * w + A₁) ^ 2 - (A₁ ^ 2 - 4 * A₂ * A₀c) := by ring
      rw [hquad, mul_zero] at hid
      linarith
    have hdisc : A₁ ^ 2 - 4 * A₂ * A₀c = -(81 / 10 ^ 17 : ℝ) * a ^ 3 * lEval ndiscwTail a := by
      simp only [A₂, A₁, A₀c, steadyFnX_def, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def,
        ndiscwTail, lEval_cons, lEval_nil]
      ring
    have hneg : A₁ ^ 2 - 4 * A₂ * A₀c < 0 := by
      rw [hdisc]
      have ha3 : 0 < a ^ 3 := pow_pos ha_pos 3
      nlinarith
    linarith [sq_nonneg (2 * A₂ * w + A₁)]
  · by_contra! hlt
    have hp3 : (157 / 100 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) hlt.le 3
    rw [benchmarkGamma_def] at hcub
    linarith

/-! ### 2. Core Polynomial Matrices and Derivative Identities -/

private def fceRows : List (List ℤ) :=
  [
    [-24242008922289, 0, 0, -52578351879660, 0, 0, -24605713926000, 0, 0, 10667748600000],
    [0, 322147591200000, -2675600000000, 0, 335199168000000, 696000000000, 0, -108993600000000, 0,
     0],
    [0, 0, -1070240000000000, 0, 0, 278400000000000, 0, 0, 0, 0]
  ]

private def dfceRows : List (List ℤ) := fceRows.map lDeriv1
private def nfceRows : List (List ℤ) := fceRows.map (lScale (-1))
private def ndfceRows : List (List ℤ) := dfceRows.map (lScale (-1))
private def ddfceRows : List (List ℤ) := dfceRows.map lDeriv1
private def nddfceRows : List (List ℤ) := ddfceRows.map (lScale (-1))

private def nlinposTail : List (List ℤ) :=
  [
    [18017199742354569, 0, 0, -31255670741497780, 0, 0, -46740174796959600, 0, 0, 30128329718280000,
     0, 0, -4124862792000000],
    [0, -119713624307600000, 0, 0, 373691205792000000, 0, 0, -170113577760000000, 0, 0,
     21072096000000000, 0, 0]
  ]

private lemma lEval2D_fceRows (a w : ℝ) :
    lEval2D fceRows a w =
      (8 * 10 ^ 15 / 9 : ℝ) *
        steadyFnX w a benchmarkGamma benchmarkZeta benchmarkF (301005 / 1000000) := by
  rw [steadyFnX_def, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  simp only [fceRows, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  ring

private lemma deriv_fceRows (a w : ℝ) :
    deriv (fun x ↦ lEval2D fceRows x w) a = lEval2D dfceRows a w :=
  (lEval2D_hasDerivAt_lDeriv1 fceRows a w).deriv

private lemma deriv2_fceRows (a w : ℝ) :
    deriv (deriv fun x ↦ lEval2D fceRows x w) a = lEval2D ddfceRows a w := by
  have hfn : deriv (fun x ↦ lEval2D fceRows x w) = fun x ↦ lEval2D dfceRows x w :=
    funext fun x ↦ deriv_fceRows x w
  rw [hfn]
  exact (lEval2D_hasDerivAt_lDeriv1 dfceRows a w).deriv

private lemma differentiable_fceRows (w : ℝ) :
    Differentiable ℝ (fun x ↦ lEval2D fceRows x w) := fun x ↦
  (lEval2D_hasDerivAt_lDeriv1 fceRows x w).differentiableAt

private lemma continuous_deriv_fceRows (w : ℝ) :
    Continuous (deriv fun x ↦ lEval2D fceRows x w) := by
  have hfn : deriv (fun x ↦ lEval2D fceRows x w) = fun x ↦ lEval2D dfceRows x w :=
    funext fun x ↦ deriv_fceRows x w
  rw [hfn]
  exact continuous_lEval2D_fst dfceRows w

private lemma ce_deriv_pos_at_roots_of_nlinpos {x w : ℝ}
    (hx : lEval2D fceRows x w = 0) (hnlin : 0 < lEval2D nlinposTail x w)
    (hpos_x : 0 < x) (hcub_x : benchmarkGamma * x ^ 3 < 301005 / 1000000) :
    0 < deriv (fun t ↦ lEval2D fceRows t w) x := by
  have hid : 4 * x ^ 2 * (benchmarkGamma * x ^ 3 - 301005 / 1000000) * lEval2D dfceRows x w -
      (20 * benchmarkGamma * x ^ 4 - 8 * x * (301005 / 1000000)) * lEval2D fceRows x w =
      -(81 / 25000 : ℝ) * x * lEval2D nlinposTail x w := by
    rw [benchmarkGamma_def]
    simp only [fceRows, dfceRows, nlinposTail, List.map_cons, List.map_nil, lDeriv1_cons,
      lDerivStep_cons, lDerivStep_nil, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
    push_cast
    ring
  rw [hx, mul_zero, sub_zero] at hid
  set A₂ : ℝ := 4 * x ^ 2 * (benchmarkGamma * x ^ 3 - 301005 / 1000000)
  have hA2 : A₂ < 0 := mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hcub_x)
  have hrhs : -(81 / 25000 : ℝ) * x * lEval2D nlinposTail x w < 0 := by nlinarith
  rw [deriv_fceRows]
  nlinarith

/-! ### 3. Disjoint Interval Root-Counting Helpers and Certification Steps -/

private def RootBound (A₀ : Fin 4 → ℝ) (S : Set ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset (Fin 4), (∀ i ∈ s, A₀ i ∈ S) → s.card ≤ k

private lemma rootBound_join {A₀ : Fin 4 → ℝ} {p c q : ℝ} {k₁ k₂ : ℕ}
    (h₁ : RootBound A₀ (Set.Icc p c) k₁) (h₂ : RootBound A₀ (Set.Icc c q) k₂) :
    RootBound A₀ (Set.Icc p q) (k₁ + k₂) := by
  intro s hs
  classical
  have hs1 : ∀ i ∈ s.filter (fun i ↦ A₀ i < c), A₀ i ∈ Set.Icc p c := fun i hi ↦ by
    simp only [Finset.mem_filter] at hi
    exact ⟨(hs i hi.1).1, hi.2.le⟩
  have hs2 : ∀ i ∈ s.filter (fun i ↦ ¬ A₀ i < c), A₀ i ∈ Set.Icc c q := fun i hi ↦ by
    simp only [Finset.mem_filter, not_lt] at hi
    exact ⟨hi.2, (hs i hi.1).2⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := s) (fun i ↦ A₀ i < c)
  linarith [h₁ _ hs1, h₂ _ hs2]

private lemma rootBound_le {A₀ : Fin 4 → ℝ} {S : Set ℝ} {k m : ℕ}
    (h : RootBound A₀ S k) (hkm : k ≤ m) : RootBound A₀ S m := fun s hs ↦
  (h s hs).trans hkm

private lemma rootBound_contra {A₀ : Fin 4 → ℝ} {p q : ℝ} {k : ℕ}
    (h : RootBound A₀ (Set.Icc p q) k) (hk : k ≤ 3) (hmem : ∀ i, A₀ i ∈ Set.Icc p q) : False := by
  have h4 := h Finset.univ fun i _ ↦ hmem i
  simp only [Finset.card_univ, Fintype.card_fin] at h4
  omega

private lemma ordered_triple {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : α, (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) ∧
      (z = a ∨ z = b ∨ z = c) ∧ x < y ∧ y < z := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h1, h3⟩
  · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), h2, h3⟩
  · exact absurd (h1.trans h3) h2.asymm
  · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), h2, h1⟩
  · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), h1, h2⟩
  · exact absurd (h2.trans h3) h1.asymm
  · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, h3, h2⟩
  · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, h3, h1⟩

private lemma ce_pos_2d {nx : ℕ} {xss : List (List ℤ)} {qx px rx qy py ry : ℤ}
    (hne : xss ≠ []) (hrows : xss.all (·.length == nx + 1) = true)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry xss
      (res.length == xss.length &&
        res.all (fun xs ↦ xs.length == nx + 1 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D xss x w := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨hqx, hpx⟩, hqy⟩, hpy⟩, hc⟩
  exact fun x hx ↦
    lEval2D_pos_Icc hqx hpx hqy hpy hne hrows ((Bool.and_eq_true _ _).mpr hc) x
      ⟨hpq.1.trans hx.1, hx.2.trans hpq.2⟩ w hw

private lemma ce_fce_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry fceRows
      (res.length == fceRows.length &&
        res.all (fun xs ↦ xs.length == 10 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D fceRows x w :=
  ce_pos_2d (by decide) (by decide) hcert hpq hw

private lemma ce_nfce_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry nfceRows
      (res.length == nfceRows.length &&
        res.all (fun xs ↦ xs.length == 10 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D nfceRows x w :=
  ce_pos_2d (by decide) (by decide) hcert hpq hw

private lemma ce_dfce_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry dfceRows
      (res.length == dfceRows.length &&
        res.all (fun xs ↦ xs.length == 9 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D dfceRows x w :=
  ce_pos_2d (by decide) (by decide) hcert hpq hw

private lemma ce_ndfce_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry ndfceRows
      (res.length == ndfceRows.length &&
        res.all (fun xs ↦ xs.length == 9 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D ndfceRows x w :=
  ce_pos_2d (by decide) (by decide) hcert hpq hw

private lemma ce_ddfce_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry ddfceRows
      (res.length == ddfceRows.length &&
        res.all (fun xs ↦ xs.length == 8 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D ddfceRows x w :=
  ce_pos_2d (by decide) (by decide) hcert hpq hw

private lemma ce_nddfce_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry nddfceRows
      (res.length == nddfceRows.length &&
        res.all (fun xs ↦ xs.length == 8 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D nddfceRows x w :=
  ce_pos_2d (by decide) (by decide) hcert hpq hw

private lemma ce_nlinpos_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry nlinposTail
      (res.length == nlinposTail.length &&
        res.all (fun xs ↦ xs.length == 13 && xs.all (· > 0)))) = true)
    {p q w : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hw : w ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D nlinposTail x w :=
  ce_pos_2d (by decide) (by decide) hcert hpq hw

private lemma ce_cap0_fce {w p q : ℝ} {A₀ : Fin 4 → ℝ} (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hpos : ∀ x ∈ Set.Icc p q, 0 < lEval2D fceRows x w) : RootBound A₀ (Set.Icc p q) 0 := by
  intro s hs
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  linarith [hpos (A₀ i) (hs i hi), hroots i]

private lemma ce_cap0_nfce {w p q : ℝ} {A₀ : Fin 4 → ℝ} (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hpos : ∀ x ∈ Set.Icc p q, 0 < lEval2D nfceRows x w) : RootBound A₀ (Set.Icc p q) 0 := by
  intro s hs
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have h1 := hpos (A₀ i) (hs i hi)
  rw [nfceRows, lEval2D_map_lScale, hroots i] at h1
  push_cast at h1
  linarith

private lemma ce_cap1_dfce {w p q : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hpos : ∀ x ∈ Set.Icc p q, 0 < lEval2D dfceRows x w) : RootBound A₀ (Set.Icc p q) 1 := by
  intro s hs
  refine Finset.card_le_one.mpr fun i hi j hj ↦ hmono.injective ?_
  refine at_most_one_root_of_deriv_pos (continuous_lEval2D_fst fceRows w).continuousOn ?_
    (hs i hi) (hs j hj) (hroots i) (hroots j)
  intro x hx
  rw [deriv_fceRows]
  exact hpos x ⟨hx.1.le, hx.2.le⟩

private lemma ce_cap1_nlinpos {w p q : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hcub : ∀ x, lEval2D fceRows x w = 0 → 0 < x ∧ benchmarkGamma * x ^ 3 < 301005 / 1000000)
    (hpos : ∀ x ∈ Set.Icc p q, 0 < lEval2D nlinposTail x w) : RootBound A₀ (Set.Icc p q) 1 := by
  intro s hs
  refine Finset.card_le_one.mpr fun i hi j hj ↦ hmono.injective ?_
  refine at_most_one_root_of_deriv_pos_at_roots (differentiable_fceRows w) ?_
    (hs i hi) (hs j hj) (hroots i) (hroots j)
  intro x hx hzx
  obtain ⟨hx_pos, hx_cub⟩ := hcub x hzx
  exact ce_deriv_pos_at_roots_of_nlinpos hzx (hpos x hx) hx_pos hx_cub

private lemma rootBound_two_of_no_three_fce {w p q : ℝ} {A₀ : Fin 4 → ℝ}
    (hmono : StrictMono A₀) (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hno : ∀ x y z : ℝ, x ∈ Set.Icc p q → z ∈ Set.Icc p q → x < y ∧ y < z →
      lEval2D fceRows x w = 0 → lEval2D fceRows y w = 0 → lEval2D fceRows z w = 0 → False) :
    RootBound A₀ (Set.Icc p q) 2 := by
  intro s hs
  by_contra! hgt
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hgt
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := ordered_triple hij hik hjk
  have hmem : ∀ u, u = i ∨ u = j ∨ u = k → A₀ u ∈ Set.Icc p q := fun u hu ↦ by
    rcases hu with rfl | rfl | rfl <;> exact hs _ (by assumption)
  exact hno (A₀ x) (A₀ y) (A₀ z) (hmem x hx) (hmem z hz) ⟨hmono hxy, hmono hyz⟩
    (hroots x) (hroots y) (hroots z)

private lemma ce_cap2_ddfce {w p q : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hpos : ∀ x ∈ Set.Icc p q, 0 < lEval2D ddfceRows x w) : RootBound A₀ (Set.Icc p q) 2 :=
  rootBound_two_of_no_three_fce hmono hroots fun _ _ _ hr₁ hr₃ hord hz₁ hz₂ hz₃ ↦
    at_most_two_roots_of_deriv_strictMono (differentiable_fceRows w) (continuous_deriv_fceRows w)
      (fun t ht ↦ by rw [deriv2_fceRows]; exact hpos t ⟨ht.1.le, ht.2.le⟩)
      hr₁ hr₃ hord hz₁ hz₂ hz₃

private lemma ce_cap2_nddfce {w p q : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hpos : ∀ x ∈ Set.Icc p q, 0 < lEval2D nddfceRows x w) : RootBound A₀ (Set.Icc p q) 2 :=
  rootBound_two_of_no_three_fce hmono hroots fun _ _ _ hr₁ hr₃ hord hz₁ hz₂ hz₃ ↦
    at_most_two_roots_of_deriv_strictAnti (differentiable_fceRows w) (continuous_deriv_fceRows w)
      (fun t ht ↦ by
        have h1 := hpos t ⟨ht.1.le, ht.2.le⟩
        rw [nddfceRows, lEval2D_map_lScale] at h1
        push_cast at h1; rw [deriv2_fceRows]; linarith)
      hr₁ hr₃ hord hz₁ hz₂ hz₃

private lemma ce_cap2_dip {w p : ℝ} (a b : ℝ) {q : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (h1 : ∀ x ∈ Set.Icc p a, 0 < lEval2D ndfceRows x w)
    (h2 : ∀ x ∈ Set.Icc a b, 0 < lEval2D ddfceRows x w)
    (h3 : ∀ x ∈ Set.Icc b q, 0 < lEval2D dfceRows x w) : RootBound A₀ (Set.Icc p q) 2 :=
  rootBound_two_of_no_three_fce hmono hroots fun _ _ _ hr₁ hr₃ hord hz₁ hz₂ hz₃ ↦
    at_most_two_roots_of_convex_dip (a := a) (b := b)
      (differentiable_fceRows w) (continuous_deriv_fceRows w)
      (fun t ht ↦ by
        have hlt := h1 t ⟨ht.1.le, ht.2.le⟩
        rw [ndfceRows, lEval2D_map_lScale] at hlt
        push_cast at hlt; rw [deriv_fceRows]; linarith)
      (fun t ht ↦ by rw [deriv2_fceRows]; exact h2 t ⟨ht.1.le, ht.2.le⟩)
      (fun t ht ↦ by rw [deriv_fceRows]; exact h3 t ⟨ht.1.le, ht.2.le⟩)
      hr₁ hr₃ hord hz₁ hz₂ hz₃

/-! ### 4. Regime A (`2 ≤ Ω^2`) -/

private def nf2_0 : List ℤ :=
  [2693556546921, -71588353600000, 476256800000000, 5842039097740, -74488704000000,
   -123888000000000, 2733968214000, 24220800000000, 0, -1185305400000]
private def nf2_1 : List ℤ :=
  [0, -402684489, 5354544500, 0, -418998960, -1392870000, 0, 136242000]
private def nf2_2 : List ℤ :=
  [0, 0, 6689, 0, 0, -1740]
private def df2_0 : List ℤ :=
  [3579417680000, -47625680000000, -876305864661, 14897740800000, 30972000000000, -820190464200,
   -8477280000000, 0, 533387430000]
private def df2_1 : List ℤ :=
  [402684489, -10709089000, 0, 1675995840, 6964350000, 0, -953694000]
private def df2_2 : List ℤ :=
  [0, -6689, 0, 0, 4350]

private lemma lEval2D_fceRows_eq_nf2 (a w : ℝ) :
    lEval2D fceRows a w = -(9 * lEval nf2_0 a + 800000 * (w - 2) * lEval nf2_1 a +
      160000000000 * (w - 2) ^ 2 * lEval nf2_2 a) := by
  simp only [fceRows, nf2_0, nf2_1, nf2_2, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  ring

private lemma lEval2D_dfceRows_eq_df2 (a w : ℝ) :
    lEval2D dfceRows a w = 20 * (9 * lEval df2_0 a + 40000 * (w - 2) * lEval df2_1 a +
      16000000000 * (w - 2) ^ 2 * lEval df2_2 a) := by
  simp only [dfceRows, fceRows, List.map_cons, List.map_nil, lDeriv1_cons, lDerivStep_cons,
    lDerivStep_nil, df2_0, df2_1, df2_2, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  push_cast
  ring

private lemma regimeA_at_most_three {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0) (hw : 2 ≤ w) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have hw0 : 0 ≤ w - 2 := sub_nonneg.mpr hw
  have hnf0 : ∀ a ∈ Set.Icc (63 / 200 : ℝ) (240 / 200), 0 < lEval nf2_0 a :=
    lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
  have hnf1 : ∀ a ∈ Set.Icc (63 / 200 : ℝ) (240 / 200), 0 < lEval nf2_1 a :=
    lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
  have hnf2 : ∀ a ∈ Set.Icc (63 / 200 : ℝ) (240 / 200), 0 < lEval nf2_2 a :=
    lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
  have hdf0 : ∀ a ∈ Set.Icc (120 / 100 : ℝ) (157 / 100), 0 < lEval df2_0 a :=
    lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
  have hdf1 : ∀ a ∈ Set.Icc (120 / 100 : ℝ) (157 / 100), 0 < lEval df2_1 a :=
    lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
  have hdf2 : ∀ a ∈ Set.Icc (120 / 100 : ℝ) (157 / 100), 0 < lEval df2_2 a :=
    lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
  have hcap0 : RootBound A₀ (Set.Icc (63 / 200) (6 / 5)) 0 := by
    refine ce_cap0_nfce hroots fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc (63 / 200 : ℝ) (240 / 200) := ⟨hx.1, by linarith [hx.2]⟩
    have hp0 := hnf0 x hx'; have hp1 := hnf1 x hx'; have hp2 := hnf2 x hx'
    rw [nfceRows, lEval2D_map_lScale, lEval2D_fceRows_eq_nf2]
    push_cast
    nlinarith [sq_nonneg (w - 2)]
  have hcap1 : RootBound A₀ (Set.Icc (6 / 5) (157 / 100)) 1 := by
    refine ce_cap1_dfce hmono hroots fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc (120 / 100 : ℝ) (157 / 100) := ⟨by linarith [hx.1], hx.2⟩
    have hp0 := hdf0 x hx'; have hp1 := hdf1 x hx'; have hp2 := hdf2 x hx'
    rw [lEval2D_dfceRows_eq_df2]
    nlinarith [sq_nonneg (w - 2)]
  exact rootBound_le (rootBound_join hcap0 hcap1) (by norm_num)

/-! ### 5. Regime B (`411 / 1000 ≤ Ω^2 ≤ 2`) -/

private def nddf412Rows : List (List ℤ) :=
  [
    [9138458288000, 7886752781949, -41430617164800, -23771740800000, 18454285444500, 47150631360000,
     0, -19201947480000],
    [44227668000000, 0, -100559750400000, -115048800000000, 0, 114443280000000, 0, 0],
    [53512000000000, 0, 0, -139200000000000, 0, 0, 0, 0]
  ]

private def nf412Rows : List (List ℤ) :=
  [
    [24242008922289, -132724807574400, 182769165760000, 52578351879660, -138102057216000,
     -47543481600000, 24605713926000, 44905363200000, 0, -10667748600000],
    [0, -322147591200000, 884553360000000, 0, -335199168000000, -230097600000000, 0,
     108993600000000, 0, 0],
    [0, 0, 1070240000000000, 0, 0, -278400000000000, 0, 0, 0, 0]
  ]

private def lin411Tail : List ℤ :=
  [18017199742354569, -49202299590423600, 0, -31255670741497780, 153587085580512000, 0,
   -46740174796959600, -69916680459360000, 0, 30128329718280000, 8660631456000000, 0,
   -4124862792000000]

private def Q1Tail : List ℤ :=
  [-299284060769, 0, 0, 934228014480, 0, 0, -425283944400, 0, 0, 52680240000]

private lemma lEval2D_ddfceRows_eq_nddf412 (a w : ℝ) :
    lEval2D ddfceRows a w = -40 * lEval2D nddf412Rows a (w - 412 / 1000) := by
  simp only [ddfceRows, dfceRows, fceRows, List.map_cons, List.map_nil, lDeriv1_cons,
    lDerivStep_cons, lDerivStep_nil, nddf412Rows, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  push_cast
  ring

private lemma lEval2D_fceRows_eq_nf412 (a w : ℝ) :
    lEval2D fceRows a w = -lEval2D nf412Rows a (w - 412 / 1000) := by
  simp only [fceRows, nf412Rows, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  ring

private lemma lEval2D_nlinposTail_eq (a w : ℝ) :
    lEval2D nlinposTail a w - lEval lin411Tail a =
      (w - 411 / 1000) * 400000 * a * lEval Q1Tail a := by
  simp only [nlinposTail, lin411Tail, Q1Tail, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  ring

private lemma lEval_Q1Tail_eq (a : ℝ) :
    lEval Q1Tail a = (1740 * a ^ 3 - 6689) ^ 2 * (17400 * a ^ 3 - 6689) := by
  simp only [Q1Tail, lEval_cons, lEval_nil]
  ring

private lemma regimeB_at_most_three {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hcub : ∀ x, lEval2D fceRows x w = 0 → 0 < x ∧ benchmarkGamma * x ^ 3 < 301005 / 1000000)
    (hw : w ∈ Set.Icc (411 / 1000 : ℝ) 2) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have hdw : w - 412 / 1000 ∈ Set.Icc (-1 / 1000 : ℝ) (1588 / 1000) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (27 / 50)) 2 := by
    refine ce_cap2_nddfce hmono hroots fun x hx ↦ ?_
    have hp := ce_pos_2d (nx := 7) (xss := nddf412Rows) (qx := 200) (px := 63) (rx := 108)
      (qy := 1000) (py := -1) (ry := 1588) (by decide) (by decide) (by decide)
      (w := w - 412 / 1000) ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hdw.1], by linarith [hdw.2]⟩ x hx
    rw [nddfceRows, lEval2D_map_lScale, lEval2D_ddfceRows_eq_nddf412]
    push_cast
    linarith
  have h1 : RootBound A₀ (Set.Icc (27 / 50) (99 / 100)) 0 := by
    refine ce_cap0_nfce hroots fun x hx ↦ ?_
    have hp := ce_pos_2d (nx := 9) (xss := nf412Rows) (qx := 100) (px := 54) (rx := 99)
      (qy := 1000) (py := -1) (ry := 1588) (by decide) (by decide) (by decide)
      (w := w - 412 / 1000) ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hdw.1], by linarith [hdw.2]⟩ x hx
    rw [nfceRows, lEval2D_map_lScale, lEval2D_fceRows_eq_nf412]
    push_cast
    linarith
  have h2 : RootBound A₀ (Set.Icc (99 / 100) (157 / 100)) 1 := by
    have hl1 : ∀ x ∈ Set.Icc (3 / 4 : ℝ) (4 / 4), 0 < lEval lin411Tail x :=
      lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
    have hl2 : ∀ x ∈ Set.Icc (10 / 10 : ℝ) (13 / 10), 0 < lEval lin411Tail x :=
      lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
    have hl3 : ∀ x ∈ Set.Icc (130 / 100 : ℝ) (157 / 100), 0 < lEval lin411Tail x :=
      lEval_pos_Icc (by decide) (by decide) (by decide) (by decide)
    refine ce_cap1_nlinpos hmono hroots hcub fun x hx ↦ ?_
    have hx_ge : (3 / 4 : ℝ) ≤ x := by linarith [hx.1]
    have hlin_pos : 0 < lEval lin411Tail x := by
      rcases le_or_gt x 1 with hle | hgt
      · exact hl1 x ⟨hx_ge, by linarith⟩
      · rcases le_or_gt x (13 / 10) with hle2 | hgt2
        · exact hl2 x ⟨by linarith, hle2⟩
        · exact hl3 x ⟨by linarith, hx.2⟩
    have hQ1_nn : 0 ≤ lEval Q1Tail x := by
      rw [lEval_Q1Tail_eq]
      have hp3 : (3 / 4 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge 3
      have hfac : 0 ≤ 17400 * x ^ 3 - 6689 := by linarith
      positivity
    have hdiff_nn : 0 ≤ (w - 411 / 1000) * 400000 * x * lEval Q1Tail x := by
      have hw0 : 0 ≤ w - 411 / 1000 := sub_nonneg.mpr hw.1
      have hx0 : 0 ≤ x := by linarith
      positivity
    linarith [lEval2D_nlinposTail_eq x w]
  exact rootBound_join h0 (rootBound_join h1 h2)

/-! ### 6. Regime C (`0 ≤ Ω^2 ≤ 411 / 1000`) -/

private lemma ce_band_0 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have hw' : w ∈ Set.Icc ((0 : ℤ) / (4 : ℤ) : ℝ) ((1 : ℤ) / (4 : ℤ)) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (11 / 25)) 0 :=
    ce_cap0_nfce hroots (ce_nfce_pos 200 63 88 4 0 1 (by decide) ⟨by norm_num, by norm_num⟩ hw')
  have h1 : RootBound A₀ (Set.Icc (11 / 25) (7 / 5)) 0 :=
    ce_cap0_nfce hroots (ce_nfce_pos 25 11 35 4 0 1 (by decide) ⟨by norm_num, by norm_num⟩ hw')
  have h2 : RootBound A₀ (Set.Icc (7 / 5) (157 / 100)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 100 140 157 4 0 1 (by decide) ⟨by norm_num, by norm_num⟩ hw')
  exact rootBound_le (rootBound_join h0 (rootBound_join h1 h2)) (by norm_num)

private lemma ce_band_1 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (25 / 100 : ℝ) (27 / 100)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (41 / 100)) 0 :=
    ce_cap0_nfce hroots (ce_nfce_pos 200 63 82 100 25 27 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (41 / 100) (1 / 1)) 2 :=
    ce_cap2_nddfce hmono hroots
      (ce_nddfce_pos 100 41 100 100 25 27 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (1 / 1) (7 / 5)) 0 :=
    ce_cap0_nfce hroots (ce_nfce_pos 5 5 7 100 25 27 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (7 / 5) (157 / 100)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 100 140 157 100 25 27 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 h3))

private lemma ce_band_2 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (27 / 100 : ℝ) (28 / 100)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (33 / 50)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 132 100 27 28 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (33 / 50) (9 / 10)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 50 33 45 100 27 28 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (9 / 10) (157 / 100)) 2 :=
    ce_cap2_dip (5 / 4) (7 / 5) hmono hroots
      (ce_ndfce_pos 20 18 25 100 27 28 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_ddfce_pos 20 25 28 100 27 28 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_dfce_pos 100 140 157 100 27 28 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 h2)

private lemma ce_band_3 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (14 / 50 : ℝ) (15 / 50)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (3 / 5)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 120 50 14 15 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (3 / 5) (1 / 1)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 5 3 5 50 14 15 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (1 / 1) (157 / 100)) 2 :=
    ce_cap2_dip (13 / 10) (7 / 5) hmono hroots
      (ce_ndfce_pos 10 10 13 50 14 15 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_ddfce_pos 10 13 14 50 14 15 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_dfce_pos 100 140 157 50 14 15 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 h2)

private lemma ce_band_4 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (15 / 50 : ℝ) (17 / 50)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (14 / 25)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 112 50 15 17 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (14 / 25) (11 / 10)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 50 28 55 50 15 17 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (11 / 10) (157 / 100)) 2 :=
    ce_cap2_dip (13 / 10) (1411 / 1000) hmono hroots
      (ce_ndfce_pos 10 11 13 50 15 17 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_ddfce_pos 1000 1300 1411 50 15 17 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_dfce_pos 1000 1411 1570 50 15 17 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 h2)

private lemma ce_band_5 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (34 / 100 : ℝ) (35 / 100)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (47 / 100)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 94 100 34 35 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (47 / 100) (14 / 25)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 100 47 56 100 34 35 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (14 / 25) (23 / 20)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 100 56 115 100 34 35 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (23 / 20) (157 / 100)) 2 :=
    ce_cap2_dip (134 / 100) (1411 / 1000) hmono hroots
      (ce_ndfce_pos 100 115 134 100 34 35 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_ddfce_pos 1000 1340 1411 100 34 35 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_dfce_pos 1000 1411 1570 100 34 35 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 h3))

private lemma ce_band_6 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (875 / 2500 : ℝ) (881 / 2500)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (47 / 100)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 94 2500 875 881 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (47 / 100) (16 / 25)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 100 47 64 2500 875 881 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (16 / 25) (67 / 50)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 50 32 67 2500 875 881 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (67 / 50) (157 / 100)) 2 :=
    ce_cap2_ddfce hmono hroots
      (ce_ddfce_pos 100 134 157 2500 875 881 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 h3))

private lemma ce_band_7 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (352400 / 1000000 : ℝ) (356543 / 1000000)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (11 / 25)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 88 1000000 352400 356543 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (11 / 25) (67 / 100)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 100 44 67 1000000 352400 356543 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (67 / 100) (17 / 25)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 100 67 68 1000000 352400 356543 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (17 / 25) (67 / 50)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 50 34 67 1000000 352400 356543 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h4 : RootBound A₀ (Set.Icc (67 / 50) (157 / 100)) 2 :=
    ce_cap2_ddfce hmono hroots
      (ce_ddfce_pos 100 134 157 1000000 352400 356543 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 (rootBound_join h3 h4)))

private lemma ce_band_8 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (356543 / 1000000 : ℝ) (356550 / 1000000)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (11 / 25)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 88 1000000 356543 356550 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (11 / 25) (3 / 5)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 25 11 15 1000000 356543 356550 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (3 / 5) (69 / 100)) 2 :=
    ce_cap2_ddfce hmono hroots
      (ce_ddfce_pos 100 60 69 1000000 356543 356550 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (69 / 100) (1411 / 1000)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 1000 690 1411 1000000 356543 356550 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h4 : RootBound A₀ (Set.Icc (1411 / 1000) (353 / 250)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 1000 1411 1412 1000000 356543 356550 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h5 : RootBound A₀ (Set.Icc (353 / 250) (157 / 100)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 500 706 785 1000000 356543 356550 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0
    (rootBound_join h1 (rootBound_join h2 (rootBound_join h3 (rootBound_join h4 h5))))

private lemma ce_band_9 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (7131 / 20000 : ℝ) (7132 / 20000)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (11 / 25)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 88 20000 7131 7132 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (11 / 25) (3 / 5)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 25 11 15 20000 7131 7132 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (3 / 5) (69 / 100)) 2 :=
    ce_cap2_ddfce hmono hroots
      (ce_ddfce_pos 100 60 69 20000 7131 7132 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (69 / 100) (67 / 50)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 100 69 134 20000 7131 7132 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h4 : RootBound A₀ (Set.Icc (67 / 50) (353 / 250)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 250 335 353 20000 7131 7132 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h5 : RootBound A₀ (Set.Icc (353 / 250) (157 / 100)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 500 706 785 20000 7131 7132 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0
    (rootBound_join h1 (rootBound_join h2 (rootBound_join h3 (rootBound_join h4 h5))))

private lemma ce_band_10 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (1783 / 5000 : ℝ) (1790 / 5000)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (11 / 25)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 88 5000 1783 1790 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (11 / 25) (3 / 5)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 25 11 15 5000 1783 1790 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (3 / 5) (37 / 50)) 2 :=
    ce_cap2_ddfce hmono hroots
      (ce_ddfce_pos 50 30 37 5000 1783 1790 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (37 / 50) (1411 / 1000)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 1000 740 1411 5000 1783 1790 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h4 : RootBound A₀ (Set.Icc (1411 / 1000) (157 / 100)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 1000 1411 1570 5000 1783 1790 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 (rootBound_join h3 h4)))

private lemma ce_band_11 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hw : w ∈ Set.Icc (179 / 500 : ℝ) (185 / 500)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (11 / 25)) 1 :=
    ce_cap1_dfce hmono hroots
      (ce_dfce_pos 200 63 88 500 179 185 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (11 / 25) (13 / 25)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 25 11 13 500 179 185 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (13 / 25) (9 / 10)) 2 :=
    ce_cap2_dip (3 / 5) (37 / 50) hmono hroots
      (ce_ndfce_pos 25 13 15 500 179 185 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_ddfce_pos 50 30 37 500 179 185 (by decide) ⟨by norm_num, by norm_num⟩ hw)
      (ce_dfce_pos 50 37 45 500 179 185 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (9 / 10) (69 / 50)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 50 45 69 500 179 185 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h4 : RootBound A₀ (Set.Icc (69 / 50) (157 / 100)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 100 138 157 500 179 185 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 (rootBound_join h3 h4)))

private lemma ce_band_12 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hcub : ∀ x, lEval2D fceRows x w = 0 →
      0 < x ∧ benchmarkGamma * x ^ 3 < 301005 / 1000000)
    (hw : w ∈ Set.Icc (37 / 100 : ℝ) (39 / 100)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (14 / 25)) 2 :=
    ce_cap2_nddfce hmono hroots
      (ce_nddfce_pos 200 63 112 100 37 39 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (14 / 25) (7 / 10)) 0 :=
    ce_cap0_nfce hroots (ce_nfce_pos 50 28 35 100 37 39 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (7 / 10) (23 / 20)) 1 :=
    ce_cap1_nlinpos hmono hroots hcub
      (ce_nlinpos_pos 20 14 23 100 37 39 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (23 / 20) (157 / 100)) 0 :=
    ce_cap0_fce hroots (ce_fce_pos 100 115 157 100 37 39 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 h3))

private lemma ce_band_13 {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hcub : ∀ x, lEval2D fceRows x w = 0 →
      0 < x ∧ benchmarkGamma * x ^ 3 < 301005 / 1000000)
    (hw : w ∈ Set.Icc (390 / 1000 : ℝ) (411 / 1000)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  have h0 : RootBound A₀ (Set.Icc (63 / 200) (12 / 25)) 2 :=
    ce_cap2_nddfce hmono hroots
      (ce_nddfce_pos 200 63 96 1000 390 411 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h1 : RootBound A₀ (Set.Icc (12 / 25) (37 / 50)) 0 :=
    ce_cap0_nfce hroots
      (ce_nfce_pos 50 24 37 1000 390 411 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h2 : RootBound A₀ (Set.Icc (37 / 50) (1 / 1)) 1 :=
    ce_cap1_nlinpos hmono hroots hcub
      (ce_nlinpos_pos 50 37 50 1000 390 411 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  have h3 : RootBound A₀ (Set.Icc (1 / 1) (157 / 100)) 0 :=
    ce_cap0_fce hroots
      (ce_fce_pos 100 100 157 1000 390 411 (by decide) ⟨by norm_num, by norm_num⟩ hw)
  exact rootBound_join h0 (rootBound_join h1 (rootBound_join h2 h3))

private lemma regimeC_at_most_three {w : ℝ} {A₀ : Fin 4 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, lEval2D fceRows (A₀ i) w = 0)
    (hcub : ∀ x, lEval2D fceRows x w = 0 →
      0 < x ∧ benchmarkGamma * x ^ 3 < 301005 / 1000000)
    (hw : w ∈ Set.Icc (0 : ℝ) (411 / 1000)) :
    RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
  by_cases hb0 : w ≤ 1 / 4
  · exact ce_band_0 hmono hroots ⟨hw.1, hb0⟩
  by_cases hb1 : w ≤ 27 / 100
  · exact ce_band_1 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb2 : w ≤ 7 / 25
  · exact ce_band_2 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb3 : w ≤ 3 / 10
  · exact ce_band_3 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb4 : w ≤ 17 / 50
  · exact ce_band_4 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb5 : w ≤ 7 / 20
  · exact ce_band_5 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb6 : w ≤ 881 / 2500
  · exact ce_band_6 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb7 : w ≤ 356543 / 1000000
  · exact ce_band_7 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb8 : w ≤ 7131 / 20000
  · exact ce_band_8 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb9 : w ≤ 1783 / 5000
  · exact ce_band_9 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb10 : w ≤ 179 / 500
  · exact ce_band_10 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb11 : w ≤ 37 / 100
  · exact ce_band_11 hmono hroots ⟨by linarith, by linarith⟩
  by_cases hb12 : w ≤ 39 / 100
  · exact ce_band_12 hmono hroots hcub ⟨by linarith, by linarith⟩
  exact ce_band_13 hmono hroots hcub ⟨by linarith, hw.2⟩

/-! ### 7. Main Counterexample Theorems (`F₀ = 301005 / 1000000`) -/

/-- At `F₀ = 301005 / 1000000` (which lies inside `(0.301, 0.429)`) and benchmark parameters
`(γ, ζ, F) = (0.0783, 0.025, 0.1)`, Eq. `(A0)` cannot have four (or more) distinct real roots
for any real frequency `Ω : ℝ`. -/
theorem steadyFn_301005_at_most_three_roots {Ω : ℝ} {A₀ : Fin 4 → ℝ}
    (hmono : StrictMono A₀)
    (hroots : ∀ i, steadyFn Ω (A₀ i) benchmarkGamma benchmarkZeta benchmarkF
      (301005 / 1000000) = 0) : False := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hmem : ∀ i, A₀ i ∈ Set.Icc (63 / 200 : ℝ) (157 / 100) := fun i ↦
    root_mem_ce_Icc (hroots i)
  set w : ℝ := Ω ^ 2
  have hw0 : 0 ≤ w := sq_nonneg Ω
  have hroots2 : ∀ i, lEval2D fceRows (A₀ i) w = 0 := fun i ↦ by
    rw [lEval2D_fceRows, ← steadyFn_eq_steadyFnX, hroots i, mul_zero]
  have hcub : ∀ x, lEval2D fceRows x w = 0 →
      0 < x ∧ benchmarkGamma * x ^ 3 < 301005 / 1000000 := fun x hx ↦ by
    rw [lEval2D_fceRows, ← steadyFn_eq_steadyFnX] at hx
    exact pos_and_cube_lt_of_steadyFn_eq_zero hγ hF (by norm_num)
      ((mul_eq_zero.mp hx).resolve_left (by norm_num))
  have hbd : RootBound A₀ (Set.Icc (63 / 200) (157 / 100)) 3 := by
    by_cases hA : 2 ≤ w
    · exact regimeA_at_most_three hmono hroots2 hA
    · by_cases hB : 411 / 1000 ≤ w
      · exact regimeB_at_most_three hmono hroots2 hcub ⟨hB, le_of_not_ge hA⟩
      · exact regimeC_at_most_three hmono hroots2 hcub ⟨hw0, le_of_not_ge hB⟩
  exact rootBound_contra hbd le_rfl hmem

/-- Compiling counterexample refuting the unqualified `(0.301, 0.429)` five-solution claim in
Subsection 4.3: at `F₀ = 301005 / 1000000 ∈ (0.301, 0.429)`, no real frequency `Ω : ℝ` admits five
strictly ordered real roots of `steadyFn`. -/
theorem erratum_five_steadyStates_band_counterexample (Ω : ℝ) (A₀ : Fin 5 → ℝ)
    (hmono : StrictMono A₀)
    (hroots : ∀ i, steadyFn Ω (A₀ i) benchmarkGamma benchmarkZeta benchmarkF
      (301005 / 1000000) = 0) : False :=
  steadyFn_301005_at_most_three_roots (hmono.comp Fin.strictMono_castSucc)
    fun i ↦ hroots i.castSucc

end Papers.arxiv_2203_05017
