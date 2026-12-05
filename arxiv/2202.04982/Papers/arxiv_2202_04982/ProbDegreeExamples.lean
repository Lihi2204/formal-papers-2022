module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04982.SpecialCase

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import PaperLib.Computability.Circuit.SmolenskyLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Probabilistic Degree Lower Bounds (`arXiv:2202.04982`, Section 4.2)

Formalizes all definitions, observations, lemmas, corollaries, and the main classification theorem
of Section 4.2 (`sec:pdeg`) of Srikanth Srinivasan, *"A Robust Version of Hegedűs's Lemma, with
Applications"* (`arXiv:2202.04982`, TheoretiCS 2 (2023)), solely under standard Lean axioms:

* `symRestrict`, `IsSymRestriction` (`main.tex:927–933`), and `observation_pdeg_restriction`
  (`obs:pdeg-restriction`, `main.tex:936–939`).
* `lemma_thr_lbd` (`lem:thr-lbd`, `main.tex:943–949`), `lemma_maj_lbd` (`lem:majlbd`,
  `main.tex:955–959`), and `lemma_mod_lbd` (`lem:modlbd`, `main.tex:961–965`).
* `corollary_special_case_pdeg` (`cor:Dij`, `main.tex:975–978`) and `corollary_lbd_modq`
  (`cor:lbd-modq`, `main.tex:1005–1008`).
* `lemma_aperiodic` (`lem:aperiodic`, `main.tex:1034–1040`).
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
open scoped BigOperators

/-! ### Section 4.2.1: Symmetric restrictions and classical lower bounds -/

/-- The padding map `{0, 1}^m → {0, 1}^n` sending `x` to `x 1^a 0^{n - m - a}`
(`main.tex:928–931`). -/
def symPad {m n : ℕ} (_hmn : m ≤ n) (a : ℕ) (x : BitString m) : BitString n :=
  fun i ↦ if hi : (i : ℕ) < m then x ⟨i, hi⟩ else decide ((i : ℕ) < m + a)

/-- The symmetric restriction `g(x) = f(x 1^a 0^{n - m - a})` (`main.tex:928–931`). -/
def symRestrict {m n : ℕ} (hmn : m ≤ n) (a : ℕ) (f : BooleanFunction n) : BooleanFunction m :=
  fun x ↦ f (symPad hmn a x)

/-- **Definition 4.4 (`main.tex:927–933`, Restrictions)**: `g ∈ sB_m` is a restriction of
`f ∈ sB_n` if `m ≤ n` and `g(x) = f(x 1^a 0^{n - m - a})` for some `a ∈ [0, n - m]`. -/
def IsSymRestriction {m n : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) : Prop :=
  ∃ (hmn : m ≤ n) (a : ℕ), a ≤ n - m ∧ g = symRestrict hmn a f

theorem isSymRestriction_symRestrict {m n : ℕ} (hmn : m ≤ n) {a : ℕ} (ha : a ≤ n - m)
    (f : BooleanFunction n) : IsSymRestriction f (symRestrict hmn a f) :=
  ⟨hmn, a, ha, rfl⟩

theorem weight_symPad {m n : ℕ} (hmn : m ≤ n) {a : ℕ} (ha : a ≤ n - m) (x : BitString m) :
    weight (symPad hmn a x) = weight x + a := by
  classical
  set A₁ := (univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < m ∧ symPad hmn a x i = true)
  set A₂ := (univ : Finset (Fin n)).filter
    (fun i : Fin n ↦ ¬((i : ℕ) < m) ∧ symPad hmn a x i = true)
  have hun : univ.filter (fun i : Fin n ↦ symPad hmn a x i = true) = A₁ ∪ A₂ := by
    ext i; simp only [A₁, A₂, mem_filter, mem_univ, true_and, mem_union]; tauto
  have hdj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i h₁ h₂ ↦
    (mem_filter.mp h₂).2.1 (mem_filter.mp h₁).2.1
  change #(univ.filter (fun i : Fin n ↦ symPad hmn a x i = true)) = weight x + a
  rw [hun, card_union_of_disjoint hdj]
  have h₁ : #A₁ = weight x := by
    by_cases hm0 : m = 0
    · subst hm0
      have hA : A₁ = ∅ := by ext i; simp [A₁]
      rw [hA, card_empty]; symm; rw [weight, card_eq_zero, filter_eq_empty_iff]
      intro j; exact Fin.elim0 j
    · refine card_nbij (fun i : Fin n ↦ ⟨if i.1 < m then i.1 else 0, by split_ifs <;> omega⟩)
        ?_ ?_ ?_
      · intro i hi
        obtain ⟨hlt, hb⟩ := (mem_filter.mp (mem_coe.mp hi)).2
        simp only [symPad, hlt, ↓reduceDIte] at hb
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by simpa only [hlt, ↓reduceIte] using hb⟩)
      · intro i₁ h₁' i₂ h₂' heq
        have hl₁ := (mem_filter.mp (mem_coe.mp h₁')).2.1
        have hl₂ := (mem_filter.mp (mem_coe.mp h₂')).2.1
        have hv := congrArg Fin.val heq
        simp only [hl₁, hl₂, ↓reduceIte] at hv
        exact Fin.ext hv
      · intro j hj
        have hxj := (mem_filter.mp (mem_coe.mp hj)).2
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩,
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, j.2, by simp [symPad, j.2, hxj]⟩),
          Fin.ext (ite_eq_left_iff.mpr (absurd j.2))⟩
  have h₂ : #A₂ = a := by
    refine (card_nbij (s := A₂) (t := Ico m (m + a)) (fun i : Fin n ↦ i.1)
      ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans
      (by rw [Nat.card_Ico, add_tsub_cancel_left])
    · intro i hi
      obtain ⟨hnot, hb⟩ := (mem_filter.mp (mem_coe.mp hi)).2
      simp only [symPad, hnot, ↓reduceDIte, decide_eq_true_eq] at hb
      exact mem_coe.mpr (mem_Ico.mpr ⟨not_lt.mp hnot, hb⟩)
    · intro k hk
      obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp (mem_coe.mp hk)
      have hnot : ¬ (k < m) := by omega
      refine ⟨⟨k, by omega⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hnot, ?_⟩), rfl⟩
      simp only [symPad, hnot, ↓reduceDIte, decide_eq_true_eq]; exact hk₂
  rw [h₁, h₂]

theorem isSymmetric_symRestrict {m n : ℕ} (hmn : m ≤ n) {a : ℕ} (ha : a ≤ n - m)
    {f : BooleanFunction n} (hf : f.IsSymmetric) :
    (symRestrict hmn a f).IsSymmetric := by
  intro x y hxy
  exact hf _ _ (by rw [weight_symPad hmn ha, weight_symPad hmn ha, hxy])

theorem spec_symRestrict {m n : ℕ} (hmn : m ≤ n) {a w : ℕ} (ha : a ≤ n - m) (hw : w ≤ m)
    {f : BooleanFunction n} (hf : f.IsSymmetric) :
    spec (symRestrict hmn a f) w = spec f (w + a) := by
  rw [spec_of_le _ hw, spec_of_le _ (by omega)]
  exact hf _ _ (by
    rw [weight_symPad hmn ha, weight_canonicalWeightVec hw, weight_canonicalWeightVec (by omega)])

/-- **Observation 4.5 (`obs:pdeg-restriction`, `main.tex:936–939`)**: if `g` is a restriction of
`f`, then for any `δ ≥ 0`, `pdeg_δ^F(g) ≤ pdeg_δ^F(f)`. -/
theorem observation_pdeg_restriction (F : Type*) [Field F] {m n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f : BooleanFunction n} {g : BooleanFunction m} (hfg : IsSymRestriction f g) :
    probDegree F δ g ≤ probDegree F δ f := by
  obtain ⟨hmn, a, _, rfl⟩ := hfg
  exact PaperLib.BooleanCube.probDegree_subcube_le hδ
    (fun i : Fin n ↦ if hi : (i : ℕ) < m then Sum.inl ⟨i, hi⟩
      else Sum.inr (decide ((i : ℕ) < m + a)))
    fun x ↦ by
      dsimp only [symRestrict, symPad]
      congr 1; funext i
      by_cases hi : (i : ℕ) < m <;>
        simp only [symPad, hi, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr, id_eq]

/-- **Lemma 4.6 (`lem:thr-lbd`, `main.tex:943–949`, STV threshold lower bound)**: over any field
`F`, for every `1 ≤ t ≤ n` and `ε ∈ [2^{-n}, 1 / 3]`,
`pdeg_ε^F(Thr_n^t) = Ω(√(min {t, n + 1 - t} · log(1 / ε)) + log(1 / ε))`. -/
theorem lemma_thr_lbd (F : Type*) [Field F] {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    {ε : ℝ} (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    (1 / 1000000 : ℝ) *
        (Real.sqrt ((min t (n + 1 - t) : ℕ) * Real.log (1 / ε)) + Real.log (1 / ε)) ≤
      (probDegree F ε (thr n t) : ℝ) :=
  PaperLib.BooleanCube.probDegree_threshold_lower F ht1 htn
    (by simpa [one_div, Real.rpow_neg] using hε_lo) hε_hi

/-- **Lemma 4.7 (`lem:majlbd`, `main.tex:955–959`, Smolensky's Majority lower bound)**: over any
field `F`, for every `n ≥ 1` and `ε ∈ (2^{-n}, 1 / 5)`, `pdeg_ε^F(Maj_n) = Ω(√(n log(1 / ε)))`. -/
theorem lemma_maj_lbd (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n < ε) (hε_hi : ε < 1 / 5) :
    (1 / 100000 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
      (probDegree F ε (maj n) : ℝ) :=
  PaperLib.BooleanCube.smolensky_probDegree_majority F hn hε_lo.le (by linarith)

/-- **Lemma 4.8 (`lem:modlbd`, `main.tex:961–965`, Smolensky's MOD lower bound)**: for
`2 ≤ b ≤ n / 2`, any field `F` whose characteristic is `0` or coprime to `b`, and any
`ε ∈ (2^{-n}, 1 / (3 b))`, there exists `i ∈ [0, b - 1]` with
`pdeg_ε^F(MOD_n^{b, i}) = Ω(√(n log(1 / (b ε))))`. -/
theorem lemma_mod_lbd (F : Type*) [Field F] {n b : ℕ} (hb2 : 2 ≤ b) (hbn : 2 * b ≤ n)
    (hchar : ringChar F = 0 ∨ Nat.Coprime (ringChar F) b)
    {ε : ℝ} (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n < ε) (hε_hi : ε < 1 / (3 * (b : ℝ))) :
    ∃ i < b, (1 / 400000 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ((b : ℝ) * ε))) ≤
      (probDegree F ε (modFun n b i) : ℝ) :=
  PaperLib.BooleanCube.smolensky_probDegree_mod F hb2 hbn hchar hε_lo hε_hi

/-! ### Section 4.2.2: Strategy and two simple examples (`cor:Dij`, `cor:lbd-modq`) -/

/-- Halving error `ε ↦ ε / 2` for `ε ∈ (0, 1 / 3]` multiplies `pdeg` by at most `73`. -/
theorem probDegree_half_le (F : Type*) [Field F] {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 3) (f : BooleanFunction n) :
    probDegree F (ε / 2) f ≤ 73 * probDegree F ε f := by
  obtain ⟨P, hPdeg, hPapp⟩ := exists_probPoly_probDegree (R := F) hε0.le f
  set Q := P.majorityAmplify 36
  refine probDegree_le_of_approximates ((P.degree_majorityAmplify_le 36).trans (by omega)) ?_
  intro x
  have h4 := P.errorProb_majorityAmplify_le_four_mul 36 hPapp (by linarith) x
  have h89 : (8 / 9 : ℝ) ^ 35 ≤ 1 / 8 := by
    have h1 : (8 / 9 : ℝ) ≤ Real.exp (-1 / 9) := by linarith [Real.add_one_le_exp (-1 / 9 : ℝ)]
    have h2 : (8 / 9 : ℝ) ^ 35 ≤ Real.exp (-35 / 9) :=
      (pow_le_pow_left₀ (by norm_num) h1 35).trans (by rw [← Real.exp_nat_mul]; norm_num)
    have h3 : (8 : ℝ) ≤ Real.exp (35 / 9) := by
      have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 9) 3
      have s0 : (8 : ℝ) ≤ ∑ i ∈ range 3, (35 / 9 : ℝ) ^ i / (i.factorial : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      linarith
    refine h2.trans ?_
    rw [show (-35 / 9 : ℝ) = -(35 / 9) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  refine h4.trans ?_
  have hq : 4 * ε * (1 - ε) ≤ 8 / 9 := by
    have : 8 / 9 - 4 * ε * (1 - ε) = 4 * (1 / 3 - ε) * (2 / 3 - ε) := by ring
    nlinarith
  calc (4 * ε * (1 - ε)) ^ 36 = 4 * (4 * ε * (1 - ε)) ^ 35 * (1 - ε) * ε := by
        rw [pow_succ]; ring
    _ ≤ 4 * (8 / 9 : ℝ) ^ 35 * 1 * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by nlinarith) hq 35) (by norm_num)) (by linarith) (by linarith)
        (by positivity)) hε0.le
    _ ≤ ε / 2 := by nlinarith

/-- Amplifying error from `ε ≤ 1 / 3` to `exp (-M)` (`M ≥ 10`) costs at most `63 M`. -/
theorem probDegree_exp_neg_le (F : Type*) [Field F] {n : ℕ} {ε M : ℝ}
    (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 3) (hM : 10 ≤ M) (f : BooleanFunction n) :
    (probDegree F (Real.exp (-M)) f : ℝ) ≤ 63 * M * (probDegree F ε f : ℝ) := by
  have hlt : Real.exp (-M) < 1 / 3 := by
    have : (3 : ℝ) < Real.exp M := by linarith [Real.add_one_le_exp M]
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) this
  have h1 := probDegree_error_reduction F (δ := Real.exp (-M)) (ε := 1 / 3)
    (Real.exp_pos _) hlt le_rfl f
  have hmono : (probDegree F (1 / 3) f : ℝ) ≤ (probDegree F ε f : ℝ) := by
    exact_mod_cast probDegree_antitone hε0 hε_hi f
  have hlog3 : (1 : ℝ) ≤ Real.log (1 / (1 / 3 : ℝ)) := by
    rw [one_div_one_div]
    simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hlogM : Real.log (1 / Real.exp (-M)) = M := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlogM] at h1
  calc (probDegree F (Real.exp (-M)) f : ℝ)
      ≤ 63 * (M / Real.log (1 / (1 / 3 : ℝ))) * (probDegree F (1 / 3) f : ℝ) := h1
    _ ≤ 63 * M * (probDegree F ε f : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (div_le_self (by linarith) hlog3) (by norm_num))
        hmono (Nat.cast_nonneg _) (by positivity)

/-- **Corollary 4.9 (`cor:Dij`, `main.tex:975–978`)**: over a field `F` of prime characteristic
`p`, for any `n : ℕ`, `ε ∈ [2^{-n / 100}, e^{-200}]`, integer `t = p^a = √(n ℓ)` with
`100 ≤ ℓ ≤ (1 / 2) ln (1 / ε)`, and symmetric `h ∈ sB_n` with
`Spec h (⌊n / 2⌋) ≠ Spec h (⌊n / 2⌋ - t)`, we have `pdeg_ε^F(h) ≥ t / 75` (`= Ω(t)`). -/
theorem corollary_special_case_pdeg {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n t a : ℕ} {ε ℓ : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ) / 100) ≤ ε) (hε_hi : ε ≤ Real.exp (-200))
    (ht_pow : t = p ^ a) (ht_eq : (t : ℝ) = Real.sqrt ((n : ℝ) * ℓ))
    (hℓ_lo : 100 ≤ ℓ) (hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε))
    {h : BooleanFunction n} (hh : h.IsSymmetric)
    (hdiff : spec h (n / 2) ≠ spec h (n / 2 - t)) :
    (t : ℝ) / 75 ≤ (probDegree F ε h : ℝ) := by
  classical
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have h12ε : 12 * ε ≤ 1 := by
    have : (12 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    have he : Real.exp (-200) ≤ 1 / 12 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
    linarith
  -- W.l.o.g. `spec h (n / 2) = true` and `spec h (n / 2 - t) = false`
  set h₁ : BooleanFunction n := if spec h (n / 2) then h else fun x ↦ !h x
  have hh₁_sym : h₁.IsSymmetric := by
    dsimp [h₁]; split_ifs
    · exact hh
    · intro x y hxy; simp [hh x y hxy]
  have hm_le : n / 2 ≤ n := Nat.div_le_self n 2
  have hmt_le : n / 2 - t ≤ n := by omega
  have hh₁_m : spec h₁ (n / 2) = true := by
    rw [spec_of_le _ hm_le]; dsimp [h₁]; rw [spec_of_le _ hm_le]
    cases hs : h (canonicalWeightVec n (n / 2)) <;> simp [hs]
  have hh₁_mt : spec h₁ (n / 2 - t) = false := by
    rw [spec_of_le _ hm_le, spec_of_le _ hmt_le] at hdiff
    rw [spec_of_le _ hmt_le]; dsimp [h₁]; rw [spec_of_le _ hm_le]
    cases hs : h (canonicalWeightVec n (n / 2)) <;>
      cases hst : h (canonicalWeightVec n (n / 2 - t)) <;> simp_all
  have hh₁_deg : probDegree F ε h₁ = probDegree F ε h := by
    dsimp [h₁]; split_ifs
    · rfl
    · exact probDegree_not hε_pos.le h
  rw [← hh₁_deg]
  -- One step of `Maj_3` amplification pushes error from `ε` to `3 ε² ≤ ε / 4` at degree `≤ 3 d`
  obtain ⟨P, hPdeg, hPapp⟩ := exists_probPoly_probDegree (R := F) hε_pos.le h₁
  set Q := P.majorityAmplify 1
  have hQ_err : Q.Approximates (ε / 4) h₁ := by
    intro x
    set q := P.errorProb h₁ x
    have hq0 : 0 ≤ q := P.prob_nonneg _
    have hqε : q ≤ ε := hPapp x
    have hbin := P.errorProb_majorityAmplify_le_binomial 1 h₁ x
    have hsum : ∑ j ∈ Icc 2 3, ((3 : ℕ).choose j : ℝ) * q ^ j * (1 - q) ^ (3 - j) =
        3 * q ^ 2 - 2 * q ^ 3 := by
      have : Icc 2 3 = {2, 3} := by decide
      rw [this]; norm_num [Nat.choose]; ring
    rw [hsum] at hbin
    calc
      Q.errorProb h₁ x ≤ 3 * q ^ 2 - 2 * q ^ 3 := hbin
      _ ≤ 3 * q ^ 2 := by linarith [pow_nonneg hq0 3]
      _ ≤ 3 * ε ^ 2 := by nlinarith
      _ ≤ ε / 4 := by nlinarith
  have hval_mt : ∀ x ∈ weightLayer n (n / 2 - t), h₁ x = false := fun x hx ↦ by
    rw [← hh₁_mt, spec_of_le _ hmt_le]
    exact hh₁_sym _ _ ((mem_weightLayer.mp hx).trans (weight_canonicalWeightVec hmt_le).symm)
  have hval_m : ∀ x ∈ weightLayer n (n / 2), h₁ x = true := fun x hx ↦ by
    rw [← hh₁_m, spec_of_le _ hm_le]
    exact hh₁_sym _ _ ((mem_weightLayer.mp hx).trans (weight_canonicalWeightVec hm_le).symm)
  have havg0 : Q.expect (layerNonzeroProb (n / 2 - t)) ≤ ε / 4 := by
    have hch : (0 : ℝ) < (n.choose (n / 2 - t) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmt_le)
    have hlin : ∀ R : MvPolynomial (Fin n) F, layerNonzeroProb (n / 2 - t) R =
        ∑ x ∈ weightLayer n (n / 2 - t),
          (1 / (n.choose (n / 2 - t) : ℝ)) * (if evalBitString R x ≠ 0 then (1 : ℝ) else 0) := by
      intro R; rw [layerNonzeroProb_eq_sum, ← mul_sum, one_div_mul_eq_div]
    rw [show layerNonzeroProb (n / 2 - t) = _ from funext hlin, ProbPoly.expect_sum]
    calc
      ∑ x ∈ weightLayer n (n / 2 - t), Q.expect (fun R ↦
          (1 / (n.choose (n / 2 - t) : ℝ)) * (if evalBitString R x ≠ 0 then (1 : ℝ) else 0))
        = (∑ x ∈ weightLayer n (n / 2 - t), Q.errorProb h₁ x) / (n.choose (n / 2 - t) : ℝ) := by
          rw [Finset.sum_div]; refine sum_congr rfl fun x hx ↦ ?_
          change _ = Q.prob (fun R ↦ evalBitString R x ≠ bitVal F (h₁ x)) / _
          rw [hval_mt x hx, show bitVal F false = 0 from rfl, ProbPoly.prob_eq_expect]
          change (∑ R ∈ Q.dist.support, Q.dist R * _) =
            (∑ R ∈ Q.dist.support, Q.dist R * (if evalBitString R x ≠ 0 then 1 else 0)) / _
          rw [Finset.sum_div]
          exact sum_congr rfl fun R _ ↦ by ring
      _ ≤ (∑ _x ∈ weightLayer n (n / 2 - t), ε / 4) / (n.choose (n / 2 - t) : ℝ) :=
          div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ hQ_err x) hch.le
      _ = ε / 4 := by
          rw [sum_const, card_weightLayer, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hch)]
  have havg1 : Q.expect (fun R ↦ 1 - layerNonzeroProb (n / 2) R) ≤ ε / 4 := by
    have hch : (0 : ℝ) < (n.choose (n / 2) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
    have hlin : ∀ R : MvPolynomial (Fin n) F, 1 - layerNonzeroProb (n / 2) R =
        ∑ x ∈ weightLayer n (n / 2),
          (1 / (n.choose (n / 2) : ℝ)) * (if evalBitString R x = 0 then (1 : ℝ) else 0) := by
      intro R; rw [one_sub_layerNonzeroProb_eq_sum hm_le, ← mul_sum, one_div_mul_eq_div]
    simp_rw [hlin]; rw [ProbPoly.expect_sum]
    calc
      ∑ x ∈ weightLayer n (n / 2), Q.expect (fun R ↦
          (1 / (n.choose (n / 2) : ℝ)) * (if evalBitString R x = 0 then (1 : ℝ) else 0))
        = (∑ x ∈ weightLayer n (n / 2), Q.prob (fun R ↦ evalBitString R x = 0)) /
            (n.choose (n / 2) : ℝ) := by
          rw [Finset.sum_div]; refine sum_congr rfl fun x _ ↦ ?_
          rw [ProbPoly.prob_eq_expect]
          change (∑ R ∈ Q.dist.support, Q.dist R * _) =
            (∑ R ∈ Q.dist.support, Q.dist R * (if evalBitString R x = 0 then 1 else 0)) / _
          rw [Finset.sum_div]
          exact sum_congr rfl fun R _ ↦ by ring
      _ ≤ (∑ _x ∈ weightLayer n (n / 2), ε / 4) / (n.choose (n / 2) : ℝ) :=
          div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦
            (Q.prob_mono fun R _ hR ↦ by
              rw [hval_m x hx, show bitVal F true = 1 from rfl, hR]; exact zero_ne_one).trans
              (hQ_err x)) hch.le
      _ = ε / 4 := by
          rw [sum_const, card_weightLayer, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hch)]
  obtain ⟨R₀, hR₀_deg, hi₀_0, hi₀_1⟩ := exists_probPoly_le_two Q
    (fun R ↦ layerNonzeroProb_nonneg (n / 2 - t) R)
    (fun R ↦ sub_nonneg.mpr (layerNonzeroProb_le_one hm_le R))
    havg0 havg1
  have hhi : Real.exp (-ℓ / 2) ≤ layerNonzeroProb (n / 2) R₀ := by
    have he50 : Real.exp (-ℓ / 2) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : ℝ)]
      have h1 : Real.exp (-ℓ / 2) ≤ Real.exp (-(50 : ℝ)) :=
        Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      exact h1.trans (by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) this)
    linarith
  have hlbd := lemma_special_case hp hε_lo hε_hi ht_pow ht_eq hℓ_lo hℓ_hi
    (hi₀_0.trans (by linarith only [hε_pos])) hhi
  have hdeg : (R₀.totalDegree : ℝ) ≤ 3 * (probDegree F ε h₁ : ℝ) := by
    exact_mod_cast hR₀_deg.trans ((P.degree_majorityAmplify_le 1).trans (by omega))
  linarith

/-- Helper: smallest power of `p` at least `10 √m` gives `pdeg_ε(h) ≥ √m / (600000 p²)` whenever
`m ≥ 40000 p²` and `h ∈ sB_m` distinguishes `⌊m/2⌋` from `⌊m/2⌋ - p^a`. -/
private lemma pdeg_ge_sqrt_of_sep {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {m : ℕ} (hm : 40000 * p ^ 2 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 3)
    {h : BooleanFunction m} (hh : h.IsSymmetric)
    (hsep : ∀ a : ℕ, p ^ a ≤ m / 2 → spec h (m / 2) ≠ spec h (m / 2 - p ^ a)) :
    (1 / (100000 * (p : ℝ) ^ 2)) * Real.sqrt (m : ℝ) ≤ (probDegree F ε h : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := hp.two_le; nlinarith)
  have hex : ∃ a : ℕ, 10 * Real.sqrt (m : ℝ) ≤ (p : ℝ) ^ a := by
    obtain ⟨B, hB⟩ := exists_nat_gt (10 * Real.sqrt (m : ℝ))
    refine ⟨B, hB.le.trans ?_⟩
    have hBp : B < p ^ B := Nat.lt_pow_self hp.one_lt
    exact_mod_cast hBp.le
  let a := Nat.find hex
  have ha_lo : 10 * Real.sqrt (m : ℝ) ≤ (p : ℝ) ^ a := Nat.find_spec hex
  have ha_hi : (p : ℝ) ^ a ≤ 10 * (p : ℝ) * Real.sqrt (m : ℝ) := by
    by_cases ha0 : a = 0
    · rw [ha0, pow_zero]
      have : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ m by have := hp.two_le; nlinarith))
      nlinarith
    · have hlt := not_le.mp (Nat.find_min hex (show a - 1 < a by omega))
      have : (p : ℝ) ^ a = (p : ℝ) * (p : ℝ) ^ (a - 1) := by
        conv_lhs => rw [show a = a - 1 + 1 by omega, pow_succ, mul_comm]
      rw [this]; nlinarith
  set t := p ^ a
  have ht_r : (t : ℝ) = (p : ℝ) ^ a := by dsimp only [t]; push_cast; rfl
  have ht_half : t ≤ m / 2 := by
    have hm_r : 40000 * (p : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
    have hsq : (t : ℝ) ^ 2 ≤ ((m : ℝ) / 20) ^ 2 := by
      rw [ht_r]
      have h1 : ((p : ℝ) ^ a) ^ 2 ≤ (10 * (p : ℝ) * Real.sqrt (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ha_hi 2
      have h2 : (10 * (p : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = 100 * (p : ℝ) ^ 2 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
      nlinarith
    have htr : (t : ℝ) ≤ (m : ℝ) / 20 := le_of_sq_le_sq hsq (by positivity)
    have hnat : 20 * t ≤ m := by exact_mod_cast (show 20 * (t : ℝ) ≤ (m : ℝ) by linarith)
    omega
  set ℓ : ℝ := (t : ℝ) ^ 2 / (m : ℝ)
  have hℓ_lo : 100 ≤ ℓ := by
    rw [le_div_iff₀ hm_pos, ht_r]
    have hsq : 100 * (m : ℝ) = (10 * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]; norm_num
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hℓ_hi : ℓ ≤ 100 * (p : ℝ) ^ 2 := by
    rw [div_le_iff₀ hm_pos, ht_r]
    have hsq : (10 * (p : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = 100 * (p : ℝ) ^ 2 * (m : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
    nlinarith [pow_nonneg hp_pos.le a]
  set ε₀ := Real.exp (-2 * ℓ)
  have hε₀_lo : (2 : ℝ) ^ (-(m : ℝ) / 100) ≤ ε₀ := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm_r : 40000 * (p : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hcor := corollary_special_case_pdeg (F := F) hp hε₀_lo
    (Real.exp_le_exp.mpr (by linarith))
    (rfl : t = p ^ a) (by
      have : (m : ℝ) * ℓ = (t : ℝ) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hm_pos)
      rw [this, Real.sqrt_sq (Nat.cast_nonneg t)])
    hℓ_lo (by
      change ℓ ≤ (1 / 2) * Real.log (1 / Real.exp (-2 * ℓ))
      rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; linarith) hh
    (hsep a ht_half)
  have her := probDegree_exp_neg_le F hε0 hε_hi (M := 2 * ℓ) (by linarith) h
  rw [show -(2 * ℓ) = -2 * ℓ by ring] at her
  have ht_ge : (2 / 15 : ℝ) * Real.sqrt (m : ℝ) ≤ (probDegree F ε₀ h : ℝ) := by
    rw [ht_r] at hcor; linarith
  have h13k : (probDegree F ε₀ h : ℝ) ≤ 12600 * (p : ℝ) ^ 2 * (probDegree F ε h : ℝ) :=
    her.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hdiv : (1 / (100000 * (p : ℝ) ^ 2)) * Real.sqrt (m : ℝ) ≤
      ((2 / 15) * Real.sqrt (m : ℝ)) / (12600 * (p : ℝ) ^ 2) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  refine hdiv.trans ?_
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Corollary 4.10 (`cor:lbd-modq`, `main.tex:1005–1008`)**: over a field `F` of prime
characteristic `p`, for any `n ≥ 1`, any `ε ∈ (0, 1 / 3]`, and any integer `q ≥ 2` coprime to `p`
with `q ≤ 0.99 n`, both `pdeg_ε^F(EThr_n^{⌊n / 2⌋}) = Ω_p(√n)` and `pdeg_ε^F(MOD_n^q) = Ω_p(√n)`. -/
theorem corollary_lbd_modq {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 3) :
    (1 / (600000 * (p : ℝ) ^ 2)) * Real.sqrt (n : ℝ) ≤
      (probDegree F ε (ethr n (n / 2)) : ℝ) ∧
    ∀ q : ℕ, 2 ≤ q → Nat.Coprime q p → (q : ℝ) ≤ (99 / 100 : ℝ) * (n : ℝ) →
      (1 / (6000000 * (p : ℝ) ^ 2)) * Real.sqrt (n : ℝ) ≤
        (probDegree F ε (modZero n q) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  refine ⟨?_, ?_⟩
  · by_cases hbig : 40000 * p ^ 2 ≤ n
    · refine (mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by nlinarith))
        (Real.sqrt_nonneg _)).trans
        (pdeg_ge_sqrt_of_sep hp hbig hε0.le hε_hi (isSymmetric_ethr n (n / 2)) fun a ha ↦ ?_)
      have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
      rw [spec_ethr (Nat.div_le_self n 2), spec_ethr (by omega)]
      simp [show n / 2 - p ^ a ≠ n / 2 by omega]
    · have h1 : 1 ≤ probDegree F ε (ethr n (n / 2)) := by
        refine one_le_probDegree_of_ne hε0.le (by linarith)
          (x := canonicalWeightVec n (n / 2))
          (y := canonicalWeightVec n (if n = 1 then 1 else 0)) ?_
        have hx : ethr n (n / 2) (canonicalWeightVec n (n / 2)) = true := by
          rw [ethr_canonicalWeightVec (Nat.div_le_self n 2)]; simp
        have hy : ethr n (n / 2) (canonicalWeightVec n (if n = 1 then 1 else 0)) = false := by
          by_cases hn1 : n = 1
          · subst hn1; simp [ethr_canonicalWeightVec le_rfl]
          · simp [hn1, ethr_canonicalWeightVec (Nat.zero_le n), show 0 ≠ n / 2 by omega]
        rw [hx, hy]; decide
      have hsn : Real.sqrt (n : ℝ) ≤ 200 * (p : ℝ) := by
        have hnr : (n : ℝ) ≤ (200 * (p : ℝ)) ^ 2 := by
          have : (n : ℝ) ≤ 40000 * (p : ℝ) ^ 2 := by exact_mod_cast (not_le.mp hbig).le
          linarith
        simpa [Real.sqrt_sq (by positivity : 0 ≤ 200 * (p : ℝ))] using Real.sqrt_le_sqrt hnr
      calc
        (1 / (600000 * (p : ℝ) ^ 2)) * Real.sqrt (n : ℝ)
          ≤ (1 / (600000 * (p : ℝ) ^ 2)) * (200 * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hsn (by positivity)
        _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
        _ ≤ (probDegree F ε (ethr n (n / 2)) : ℝ) := by exact_mod_cast h1
  · intro q hq2 hcop hqn
    have hq_lt_n : q < n := by
      have : (q : ℝ) < (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; linarith
      exact_mod_cast this
    set m := n - q
    have hm_ge_r : (n : ℝ) / 100 ≤ (m : ℝ) := by rw [Nat.cast_sub hq_lt_n.le]; linarith
    have hsn_sm : Real.sqrt (n : ℝ) ≤ 10 * Real.sqrt (m : ℝ) := by
      rw [show 10 * Real.sqrt (m : ℝ) = Real.sqrt (100 * (m : ℝ)) by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 100 = 10 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
      exact Real.sqrt_le_sqrt (by linarith)
    by_cases hbig : 40000 * p ^ 2 ≤ m
    · set r := (q - (m / 2) % q) % q
      have hr_le : r ≤ n - m := by
        have : r < q := Nat.mod_lt _ (by omega); omega
      have hrm_mod : (m / 2 + r) % q = 0 := by
        by_cases h0 : (m / 2) % q = 0
        · simp [r, h0]
        · have hmod : (m / 2) % q < q := Nat.mod_lt (m / 2) (by omega)
          have hlt : q - (m / 2) % q < q := by omega
          have hr_eq : r = q - (m / 2) % q := Nat.mod_eq_of_lt hlt
          rw [hr_eq, Nat.add_mod, Nat.mod_eq_of_lt hlt,
            show (m / 2) % q + (q - (m / 2) % q) = q by omega, Nat.mod_self]
      have hmn : m ≤ n := by omega
      set h' := symRestrict hmn r (modZero n q)
      have hlbd := pdeg_ge_sqrt_of_sep (F := F) (h := h') hp hbig hε0.le hε_hi
        (isSymmetric_symRestrict hmn hr_le (isSymmetric_modFun n q 0)) fun a ha ↦ ?_
      · have hrest : probDegree F ε h' ≤ probDegree F ε (modZero n q) :=
          observation_pdeg_restriction F hε0.le ⟨by omega, r, hr_le, rfl⟩
        calc
          (1 / (6000000 * (p : ℝ) ^ 2)) * Real.sqrt (n : ℝ)
            ≤ (1 / (6000000 * (p : ℝ) ^ 2)) * (10 * Real.sqrt (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hsn_sm (by positivity)
          _ = (1 / (600000 * (p : ℝ) ^ 2)) * Real.sqrt (m : ℝ) := by ring
          _ ≤ (1 / (100000 * (p : ℝ) ^ 2)) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right
                (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (Real.sqrt_nonneg _)
          _ ≤ (probDegree F ε (modZero n q) : ℝ) := hlbd.trans (by exact_mod_cast hrest)
      · rw [spec_symRestrict _ hr_le (Nat.div_le_self m 2) (isSymmetric_modFun n q 0),
          spec_symRestrict _ hr_le (by omega) (isSymmetric_modFun n q 0)]
        have h1 : spec (modZero n q) (m / 2 + r) = true := by
          rw [spec_modZero (by omega), decide_eq_true_iff]; exact hrm_mod
        have h2 : spec (modZero n q) (m / 2 - p ^ a + r) = false := by
          rw [spec_modZero (by omega), decide_eq_false_iff_not]
          intro htr
          have hd1 : q ∣ m / 2 + r := Nat.dvd_of_mod_eq_zero hrm_mod
          have hd2 : q ∣ m / 2 - p ^ a + r := Nat.dvd_of_mod_eq_zero htr
          have hsub : m / 2 + r - (m / 2 - p ^ a + r) = p ^ a := by omega
          have hdpa : q ∣ p ^ a := hsub ▸ Nat.dvd_sub hd1 hd2
          have hq1 : q = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right a) (dvd_refl q) hdpa
          omega
        rw [h1, h2]; decide
    · have h1 : 1 ≤ probDegree F ε (modZero n q) := by
        refine one_le_probDegree_of_ne hε0.le (by linarith)
          (x := canonicalWeightVec n 0) (y := canonicalWeightVec n 1) ?_
        have hx : modZero n q (canonicalWeightVec n 0) = true := by
          rw [modZero_eq_true_iff, weight_canonicalWeightVec (Nat.zero_le n), Nat.zero_mod]
        have hy : modZero n q (canonicalWeightVec n 1) = false :=
          Bool.eq_false_iff.mpr fun htr ↦ by
            rw [modZero_eq_true_iff, weight_canonicalWeightVec (show 1 ≤ n by omega),
              Nat.mod_eq_of_lt hq2] at htr
            omega
        rw [hx, hy]; decide
      have hsm : Real.sqrt (m : ℝ) ≤ 200 * (p : ℝ) := by
        have : (m : ℝ) ≤ (200 * (p : ℝ)) ^ 2 := by
          have : (m : ℝ) ≤ 40000 * (p : ℝ) ^ 2 := by exact_mod_cast (not_le.mp hbig).le
          linarith
        simpa [Real.sqrt_sq (by positivity : 0 ≤ 200 * (p : ℝ))] using Real.sqrt_le_sqrt this
      calc
        (1 / (6000000 * (p : ℝ) ^ 2)) * Real.sqrt (n : ℝ)
          ≤ (1 / (6000000 * (p : ℝ) ^ 2)) * (2000 * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsn_sm.trans (by linarith)) (by positivity)
        _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
        _ ≤ (probDegree F ε (modZero n q) : ℝ) := by exact_mod_cast h1

/-! ### Section 4.2.3: Proof of Theorem 4.3 (`lem:aperiodic`, `lem:preg-f-weak-char+`,
`lem:preg-h-char+`, `thm:pdeglbd`) -/

/-- If `1 ≤ m < per(g)` for a standard decomposition `(g, h)` of `f`, then `Spec f` fails to be
`m`-periodic inside `middleInterval n = [⌈n / 3⌉ + 1, ⌊2 n / 3⌋]`. -/
private lemma exists_middleInterval_sep_of_lt_symPeriod {n m : ℕ} {f g h : BooleanFunction n}
    (hd : IsStandardDecomp f g h) (hm1 : 1 ≤ m) (hm_lt : m < symPeriod g) :
    ∃ r ∈ middleInterval n, r + m ∈ middleInterval n ∧ spec f r ≠ spec f (r + m) := by
  by_contra hall
  push Not at hall
  set I₀ := ceilDiv3 n + 1
  let g' : BooleanFunction n := fun x ↦ spec f (I₀ + (weight x + m * (n + 1) - I₀) % m)
  have hg'_sym : g'.IsSymmetric := fun x y hxy ↦ by simp [g', hxy]
  have hg'_spec : ∀ w ≤ n, spec g' w = spec f (I₀ + (w + m * (n + 1) - I₀) % m) := fun w hw ↦ by
    rw [spec_of_le _ hw]; simp [g', weight_canonicalWeightVec hw]
  have hg'_per : symPeriod g' ≤ m := by
    refine symPeriod_le ⟨hm1, fun i hi ↦ ?_⟩
    rw [hg'_spec i (by omega), hg'_spec (i + m) hi]
    congr 2
    have hsub : i + m + m * (n + 1) - I₀ = (i + m * (n + 1) - I₀) + m := by
      have : I₀ ≤ m * (n + 1) :=
        (show I₀ ≤ n + 1 by simp only [I₀, ceilDiv3_eq]; omega).trans
          (Nat.le_mul_of_pos_left _ hm1)
      omega
    rw [hsub, Nat.add_mod_right]
  have hg'_mid : ∀ w ∈ middleInterval n, spec g' w = spec f w := by
    intro w hw
    rw [mem_middleInterval_iff] at hw
    have hw_lo : I₀ ≤ w := by simp only [I₀, ceilDiv3_eq]; omega
    have hw_mod : (w + m * (n + 1) - I₀) % m = (w - I₀) % m := by
      rw [show w + m * (n + 1) - I₀ = (w - I₀) + m * (n + 1) by omega, mul_comm,
        Nat.add_mul_mod_self_right]
    rw [hg'_spec w (by omega), hw_mod]
    set d := w - I₀
    have hw_eq : w = I₀ + d := by omega
    rw [hw_eq]
    have hstep : ∀ q, I₀ + (q * m + d % m) ≤ 2 * n / 3 →
        spec f (I₀ + d % m) = spec f (I₀ + (q * m + d % m)) := by
      intro q hq
      induction q with
      | zero => simp
      | succ q ih =>
        have heq_idx : I₀ + (q * m + d % m) + m = I₀ + ((q + 1) * m + d % m) := by ring
        rw [ih (by omega), ← heq_idx]
        exact hall (I₀ + (q * m + d % m))
          (mem_middleInterval_iff.mpr ⟨by simp only [I₀, ceilDiv3_eq]; omega, by omega⟩)
          (heq_idx ▸ mem_middleInterval_iff.mpr ⟨by simp only [I₀, ceilDiv3_eq]; omega, hq⟩)
    have hd_div : (d / m) * m + d % m = d := by rw [mul_comm]; exact Nat.div_add_mod d m
    simpa [hd_div] using hstep (d / m) (by rw [hd_div]; omega)
  exact not_lt_of_ge (hd.min_period g' hg'_sym hg'_mid) (lt_of_le_of_lt hg'_per hm_lt)

private lemma one_le_pdeg_of_two_le_symPeriod (F : Type*) [Field F] {n : ℕ}
    {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h) (hper : 2 ≤ symPeriod g)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    1 ≤ probDegree F ε f := by
  obtain ⟨r, hr, hr1, hne⟩ := exists_middleInterval_sep_of_lt_symPeriod hd le_rfl hper
  rw [mem_middleInterval_iff] at hr hr1
  exact one_le_probDegree_of_ne hε0 (by linarith)
    (x := canonicalWeightVec n r) (y := canonicalWeightVec n (r + 1))
    (by
      rw [spec_of_le _ (by omega), spec_of_le _ (by omega)] at hne
      exact hne)

/-- Central-regime helper `ε' ∈ [2^{-n / (10000 p²)}, e^{-10000 p²}]` for Lemma 4.9
(`lem:aperiodic`). -/
private lemma lemma_aperiodic_central {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} (hn_big : 200000000 * (p : ℝ) ^ 4 ≤ (n : ℝ))
    {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    {ε' : ℝ} (hlo : (2 : ℝ) ^ (-(n : ℝ) / (10000 * (p : ℝ) ^ 2)) ≤ ε')
    (hhi : ε' ≤ Real.exp (-10000 * (p : ℝ) ^ 2))
    (hp' : Real.sqrt ((n : ℝ) * Real.log (1 / ε')) < (symPeriod g : ℝ)) :
    (1 / (300 * (p : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε')) ≤
      (probDegree F ε' f : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by simpa using pow_le_pow_left₀ zero_le_one hp1 4
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    simpa using Real.log_lt_log (by norm_num) h2e
  have hε'_pos : 0 < ε' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlo
  set S' := Real.sqrt ((n : ℝ) * Real.log (1 / ε'))
  have hL'_lo : 10000 * (p : ℝ) ^ 2 ≤ Real.log (1 / ε') := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hε'_pos hhi; rw [Real.log_exp] at this; linarith
  have hL'_pos : 0 < Real.log (1 / ε') := lt_of_lt_of_le (by positivity) hL'_lo
  have hL'_hi : Real.log (1 / ε') ≤ (n : ℝ) / (10000 * (p : ℝ) ^ 2) := by
    rw [one_div, Real.log_inv]
    have hll := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, neg_div] at hll
    have hmul : (n : ℝ) / (10000 * (p : ℝ) ^ 2) * Real.log 2 ≤
        (n : ℝ) / (10000 * (p : ℝ) ^ 2) :=
      mul_le_of_le_one_right (by positivity) hlog2_lt.le
    linarith
  have hS'_lo : 100 * (p : ℝ) * Real.sqrt (n : ℝ) ≤ S' := by
    rw [show 100 * (p : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) * (10000 * (p : ℝ) ^ 2)) by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), show 10000 * (p : ℝ) ^ 2 = (100 * (p : ℝ)) ^ 2 by
        ring, Real.sqrt_sq (by positivity), mul_comm]]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL'_lo (Nat.cast_nonneg n))
  have hS'_hi : S' ≤ (n : ℝ) / (100 * (p : ℝ)) := by
    have hsq : S' ^ 2 ≤ ((n : ℝ) / (100 * (p : ℝ))) ^ 2 := by
      dsimp only [S']; rw [Real.sq_sqrt (by positivity), div_pow,
        show (100 * (p : ℝ)) ^ 2 = 10000 * (p : ℝ) ^ 2 by ring,
        show (n : ℝ) ^ 2 / (10000 * (p : ℝ) ^ 2) =
          (n : ℝ) * ((n : ℝ) / (10000 * (p : ℝ) ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left hL'_hi (Nat.cast_nonneg n)
    exact le_of_sq_le_sq hsq (by positivity)
  have hex : ∃ a : ℕ, S' / 4 < (p : ℝ) ^ (a + 1) := by
    obtain ⟨B, hB⟩ := exists_nat_gt (S' / 4)
    have hBp : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp.one_lt
    exact ⟨B, hB.trans_le (by exact_mod_cast (show B ≤ p ^ (B + 1) by omega))⟩
  let a := Nat.find hex
  have ha_hi : S' / 4 < (p : ℝ) ^ (a + 1) := Nat.find_spec hex
  have ha_lo : (p : ℝ) ^ a ≤ S' / 4 := by
    by_cases ha0 : a = 0
    · rw [ha0, pow_zero]
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    · exact not_lt.mp fun hlt ↦
        Nat.find_min hex (show a - 1 < a by omega) (by rwa [show a - 1 + 1 = a by omega])
  set m := p ^ a
  have hm_r : (m : ℝ) = (p : ℝ) ^ a := by dsimp only [m]; push_cast; rfl
  have hm_gt : S' / (4 * (p : ℝ)) < (m : ℝ) := by
    rw [hm_r, div_lt_iff₀ (by positivity)]
    have h4 : S' < 4 * (p : ℝ) ^ (a + 1) := by linarith only [ha_hi]
    rw [pow_succ] at h4; linarith only [h4]
  have hm_lo : 25 * Real.sqrt (n : ℝ) ≤ (m : ℝ) := by
    have : 25 * Real.sqrt (n : ℝ) ≤ S' / (4 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hm_lt_per : m < symPeriod g := by
    have hS'_nn : 0 ≤ S' := Real.sqrt_nonneg _
    exact_mod_cast (show (m : ℝ) < (symPeriod g : ℝ) by linarith)
  obtain ⟨r, hr, hrm, hsep⟩ := exists_middleInterval_sep_of_lt_symPeriod hd
    (Nat.one_le_pow a p hp.pos) hm_lt_per
  rw [mem_middleInterval_iff] at hr hrm
  have hm_800 : 800 * m ≤ n := by
    have h1 : (n : ℝ) / (100 * (p : ℝ)) ≤ (n : ℝ) / 200 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    exact_mod_cast (show 800 * (m : ℝ) ≤ (n : ℝ) by linarith)
  have hn100 : 1000 ≤ n := by exact_mod_cast (show (1000 : ℝ) ≤ (n : ℝ) by linarith)
  set k := (n + 1) / 2
  set a₀ := r + m - k / 2
  have ha₀_le : a₀ ≤ n - k := by dsimp [a₀, k]; omega
  have hf_symm : f.IsSymmetric := hd.f_eq_xor ▸ isSymmetric_boolXor hd.g_symm hd.h_symm
  have hkn : k ≤ n := by omega
  set Ffn := symRestrict hkn a₀ f
  have hF_sep : spec Ffn (k / 2) ≠ spec Ffn (k / 2 - m) := by
    rw [spec_symRestrict hkn ha₀_le (Nat.div_le_self k 2) hf_symm,
      spec_symRestrict hkn ha₀_le (by omega) hf_symm,
      show k / 2 + a₀ = r + m by dsimp [a₀, k]; omega,
      show k / 2 - m + a₀ = r by dsimp [a₀, k]; omega]
    exact hsep.symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set ℓ : ℝ := (m : ℝ) ^ 2 / (k : ℝ)
  have hℓ_lo : 100 ≤ ℓ := by
    rw [le_div_iff₀ hk_pos]
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hm2 : 625 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h0 := mul_le_mul hm_lo hm_lo (by positivity) (Nat.cast_nonneg m)
      rwa [show 25 * Real.sqrt (n : ℝ) * (25 * Real.sqrt (n : ℝ)) =
        625 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
        Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at h0
    linarith
  have hk_ge : (n : ℝ) / 2 ≤ (k : ℝ) := by
    have hnk : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show n ≤ 2 * k by omega)
    linarith
  have hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε') := by
    rw [div_le_iff₀ hk_pos]
    have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) * Real.log (1 / ε') / 16 := by
      have h0 : (m : ℝ) ^ 2 ≤ (S' / 4) ^ 2 := hm_r ▸ pow_le_pow_left₀ (by positivity) ha_lo 2
      dsimp only [S'] at h0
      rwa [div_pow, Real.sq_sqrt (by positivity), show (4 : ℝ) ^ 2 = 16 by norm_num] at h0
    nlinarith
  have hε'_lo_k : (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ ε' :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h1 : (n : ℝ) / (10000 * (p : ℝ) ^ 2) ≤ (k : ℝ) / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      rw [neg_div, neg_div]; linarith)) hlo
  have hε'_hi200 : ε' ≤ Real.exp (-200) := hhi.trans (Real.exp_le_exp.mpr (by
    have hp2_4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    linarith))
  have hcor := corollary_special_case_pdeg (F := F) hp hε'_lo_k hε'_hi200 (rfl : m = p ^ a)
    (by rw [mul_div_cancel₀ _ hk_pos.ne', Real.sqrt_sq (Nat.cast_nonneg m)])
    hℓ_lo hℓ_hi (isSymmetric_symRestrict hkn ha₀_le hf_symm) hF_sep
  have hrest : (probDegree F ε' Ffn : ℝ) ≤ (probDegree F ε' f : ℝ) := by
    exact_mod_cast observation_pdeg_restriction F hε'_pos.le ⟨hkn, a₀, ha₀_le, rfl⟩
  calc (1 / (300 * (p : ℝ))) * S' = (S' / (4 * (p : ℝ))) / 75 := by ring
    _ ≤ (m : ℝ) / 75 := by linarith
    _ ≤ (probDegree F ε' f : ℝ) := hcor.trans hrest

/-- Large-error regime `ε ∈ (exp (-10000 p²), 1 / 3]` of Lemma 4.9 (`lem:aperiodic`). -/
private lemma lemma_aperiodic_large_eps {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} (hn_big : 200000000 * (p : ℝ) ^ 4 ≤ (n : ℝ))
    {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    {ε : ℝ} (hε_gt : Real.exp (-10000 * (p : ℝ) ^ 2) < ε) (hε_hi : ε ≤ 1 / 3)
    (hper : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) < (symPeriod g : ℝ))
    (hpdeg1 : (1 : ℝ) ≤ (probDegree F ε f : ℝ)) :
    (1 / (200000000 * (p : ℝ) ^ 4)) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
      (probDegree F ε f : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp3 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ zero_le_one (show (1 : ℝ) ≤ (p : ℝ) by linarith) 3
  have hp2_p4 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by linarith only [hp2]) (by omega)
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by nlinarith only [hp2, hp2_p4]
  have hp4_split : (p : ℝ) ^ 4 = (p : ℝ) * (p : ℝ) ^ 3 := by ring
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε_gt
  set S := Real.sqrt ((n : ℝ) * Real.log (1 / ε))
  have hL_lt : Real.log (1 / ε) < 10000 * (p : ℝ) ^ 2 := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log (Real.exp_pos _) hε_gt; rw [Real.log_exp] at this; linarith
  by_cases hS_small : S < 10000 * (p : ℝ)
  · calc
      (1 / (200000000 * (p : ℝ) ^ 4)) * S
        ≤ (1 / (200000000 * (p : ℝ) ^ 4)) * (10000 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_small.le (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
      _ ≤ (probDegree F ε f : ℝ) := hpdeg1
  have hS_ge : 10000 * (p : ℝ) ≤ S := not_lt.mp hS_small
  have hS_lt_sn : S ≤ 100 * (p : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show 100 * (p : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) * (10000 * (p : ℝ) ^ 2)) by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), show 10000 * (p : ℝ) ^ 2 = (100 * (p : ℝ)) ^ 2 by
        ring, Real.sqrt_sq (by positivity), mul_comm]]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL_lt.le (Nat.cast_nonneg n))
  have hex : ∃ a : ℕ, S / 4 < (p : ℝ) ^ (a + 1) := by
    obtain ⟨B, hB⟩ := exists_nat_gt (S / 4)
    have hBp : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp.one_lt
    exact ⟨B, hB.trans_le (by exact_mod_cast (show B ≤ p ^ (B + 1) by omega))⟩
  let a := Nat.find hex
  have ha_hi : S / 4 < (p : ℝ) ^ (a + 1) := Nat.find_spec hex
  have ha_lo : (p : ℝ) ^ a ≤ S / 4 := by
    by_cases ha0 : a = 0
    · rw [ha0, pow_zero]; linarith
    · exact not_lt.mp fun hlt ↦
        Nat.find_min hex (show a - 1 < a by omega) (by rwa [show a - 1 + 1 = a by omega])
  set m := p ^ a
  have hm_r : (m : ℝ) = (p : ℝ) ^ a := by dsimp only [m]; push_cast; rfl
  have hm_gt : S / (4 * (p : ℝ)) < (m : ℝ) := by
    rw [hm_r, div_lt_iff₀ (by positivity)]
    have h4 : S < 4 * (p : ℝ) ^ (a + 1) := by linarith only [ha_hi]
    rw [pow_succ] at h4; linarith only [h4]
  have hm_2500 : 2500 ≤ m := by
    have : (2500 : ℝ) ≤ S / (4 * (p : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast (this.trans hm_gt.le)
  have hm_hi_sn : (m : ℝ) ≤ 25 * (p : ℝ) * Real.sqrt (n : ℝ) := by linarith
  have hm2_bound : (m : ℝ) ^ 2 ≤ 625 * (p : ℝ) ^ 2 * (n : ℝ) := by
    have h0 := mul_le_mul hm_hi_sn hm_hi_sn (Nat.cast_nonneg m) (by positivity)
    rwa [show 25 * (p : ℝ) * Real.sqrt (n : ℝ) * (25 * (p : ℝ) * Real.sqrt (n : ℝ)) =
      625 * (p : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at h0
  have hm_500 : 500 * m ≤ n := by
    have hn_p2 : 156250000 * (p : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hn_big, hp2_p4]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (500 * (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hm2_bound, hn_p2, hn_nn]
    exact_mod_cast le_of_sq_le_sq hsq hn_nn
  obtain ⟨r, hr, hrm, hsep⟩ := exists_middleInterval_sep_of_lt_symPeriod hd
    (Nat.one_le_pow a p hp.pos)
    (by exact_mod_cast (show (m : ℝ) < (symPeriod g : ℝ) by
      linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (1 / ε))]))
  have hr' := mem_middleInterval_iff.mp hr
  have hrm' := mem_middleInterval_iff.mp hrm
  set k := (n + 1) / 2
  set a₀ := r + m - k / 2
  have ha₀_le : a₀ ≤ n - k := by dsimp [a₀, k]; omega
  have hf_symm : f.IsSymmetric := hd.f_eq_xor ▸ isSymmetric_boolXor hd.g_symm hd.h_symm
  set Ffn := symRestrict (show k ≤ n by omega) a₀ f
  have hF_sym : Ffn.IsSymmetric := isSymmetric_symRestrict _ ha₀_le hf_symm
  have hF_sep : spec Ffn (k / 2) ≠ spec Ffn (k / 2 - m) := by
    rw [spec_symRestrict _ ha₀_le (Nat.div_le_self k 2) hf_symm,
      spec_symRestrict _ ha₀_le (by omega) hf_symm,
      show k / 2 + a₀ = r + m by dsimp [a₀, k]; omega,
      show k / 2 - m + a₀ = r by dsimp [a₀, k]; omega]
    exact hsep.symm
  have hex_k' : ∃ (k' : ℕ) (F' : BooleanFunction k'),
      62499 ≤ k' ∧ F'.IsSymmetric ∧ IsSymRestriction Ffn F' ∧
      100 ≤ (m : ℝ) ^ 2 / (k' : ℝ) ∧ (m : ℝ) ^ 2 / (k' : ℝ) ≤ 1250 * (p : ℝ) ^ 2 ∧
      (k' = k ∨ (m : ℝ) ^ 2 / (k' : ℝ) ≤ 101) ∧
      spec F' (k' / 2) ≠ spec F' (k' / 2 - m) := by
    by_cases hmk : 100 * k ≤ m ^ 2
    · have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_62 : 62499 ≤ k := by
        have : 200000 ≤ n := by
          exact_mod_cast (show (200000 : ℝ) ≤ (n : ℝ) by linarith only [hn_big, hp4])
        omega
      have hℓk_hi : (m : ℝ) ^ 2 / (k : ℝ) ≤ 1250 * (p : ℝ) ^ 2 := by
        rw [div_le_iff₀ hk_r_pos]
        have hnk : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show n ≤ 2 * k by omega)
        nlinarith
      have hself : IsSymRestriction Ffn Ffn := ⟨le_rfl, 0, Nat.zero_le _,
        funext fun x ↦ congrArg Ffn (funext fun i ↦ (dite_eq_left_iff.mpr (absurd i.2)).symm)⟩
      exact ⟨k, Ffn, hk_62, hF_sym, hself,
        (le_div_iff₀ hk_r_pos).mpr (by exact_mod_cast hmk), hℓk_hi, Or.inl rfl, hF_sep⟩
    · set q₀ := m ^ 2 / 100
      have hq₀_div : 100 * q₀ + m ^ 2 % 100 = m ^ 2 := Nat.div_add_mod (m ^ 2) 100
      have hq₀_rem : m ^ 2 % 100 < 100 := Nat.mod_lt (m ^ 2) (by omega)
      have hm2_ge : 6250000 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_2500 2
      set t₀ := (k - q₀ + 1) / 2
      set k' := k - 2 * t₀
      have hk'_r_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_lt_k' : 2 * m < k' := by
        have : 300 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right m (by omega)
        omega
      have hk'k : k' ≤ k := Nat.sub_le _ _
      have ht₀_le : t₀ ≤ k - k' := by omega
      set F' := symRestrict hk'k t₀ Ffn
      have hℓ'_lo : 100 ≤ (m : ℝ) ^ 2 / (k' : ℝ) :=
        (le_div_iff₀ hk'_r_pos).mpr (by exact_mod_cast (show 100 * k' ≤ m ^ 2 by omega))
      have hℓ'_hi : (m : ℝ) ^ 2 / (k' : ℝ) ≤ 101 :=
        (div_le_iff₀ hk'_r_pos).mpr (by exact_mod_cast (show m ^ 2 ≤ 101 * k' by omega))
      have hℓ'_p : (m : ℝ) ^ 2 / (k' : ℝ) ≤ 1250 * (p : ℝ) ^ 2 := hℓ'_hi.trans (by
        have hp2_4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp2]
        linarith only [hp2_4])
      refine ⟨k', F', by omega, isSymmetric_symRestrict hk'k ht₀_le hF_sym,
        ⟨hk'k, t₀, ht₀_le, rfl⟩, hℓ'_lo, hℓ'_p, Or.inr hℓ'_hi, ?_⟩
      rw [spec_symRestrict hk'k ht₀_le (Nat.div_le_self k' 2) hF_sym,
        spec_symRestrict hk'k ht₀_le (by omega) hF_sym,
        show k' / 2 + t₀ = k / 2 by omega, show k' / 2 - m + t₀ = k / 2 - m by omega]
      exact hF_sep
  obtain ⟨k', F', hk'_ge, hF'_sym, hF'_rest, hℓ'_lo, hℓ'_hi, hk'_case, hF'_sep⟩ := hex_k'
  set ℓ' : ℝ := (m : ℝ) ^ 2 / (k' : ℝ)
  set ε₁ := Real.exp (-2 * ℓ')
  have hε₁_lo' : (2 : ℝ) ^ (-(k' : ℝ) / 100) ≤ ε₁ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have hlog2_hi : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk'_r : (62499 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_ge
    have hmul : (k' : ℝ) / 200 ≤ Real.log 2 * ((k' : ℝ) / 100) := by
      have h0 := mul_le_mul_of_nonneg_right hlog2_hi
        (show 0 ≤ (k' : ℝ) / 100 by linarith only [hk'_r])
      linarith only [h0]
    have h2l : 2 * ℓ' ≤ (k' : ℝ) / 200 := by
      rcases hk'_case with hkeq | h101
      · have hnk : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show n ≤ 2 * k by omega)
        have hk'_big : 100000000 * (p : ℝ) ^ 4 ≤ (k' : ℝ) := by
          rw [hkeq]; linarith only [hn_big, hnk]
        linarith only [hℓ'_hi, hp2_p4, hk'_big, hp4]
      · linarith only [h101, hk'_r]
    rw [show Real.log 2 * (-(k' : ℝ) / 100) = -(Real.log 2 * ((k' : ℝ) / 100)) by ring]
    linarith only [h2l, hmul]
  have hcor := corollary_special_case_pdeg (F := F) hp hε₁_lo'
    (Real.exp_le_exp.mpr (by linarith)) (rfl : m = p ^ a)
    (by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Real.sqrt_sq (Nat.cast_nonneg m)])
    hℓ'_lo (by
      change ℓ' ≤ (1 / 2) * Real.log (1 / Real.exp (-2 * ℓ'))
      rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; linarith) hF'_sym hF'_sep
  have hrest : probDegree F ε₁ F' ≤ probDegree F ε₁ f :=
    (observation_pdeg_restriction F (Real.exp_nonneg _) hF'_rest).trans
      (observation_pdeg_restriction F (Real.exp_nonneg _) ⟨by omega, a₀, ha₀_le, rfl⟩)
  have her := probDegree_exp_neg_le F hε_pos.le hε_hi (M := 2 * ℓ') (by linarith) f
  rw [show -(2 * ℓ') = -2 * ℓ' by ring] at her
  have h160k : (probDegree F ε₁ f : ℝ) ≤ 160000 * (p : ℝ) ^ 2 * (probDegree F ε f : ℝ) :=
    her.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h1 : S / (300 * (p : ℝ)) ≤ (probDegree F ε₁ f : ℝ) := by
    have : S / (300 * (p : ℝ)) ≤ (m : ℝ) / 75 := by
      rw [show S / (300 * (p : ℝ)) = (S / (4 * (p : ℝ))) / 75 by ring]; linarith
    exact this.trans (hcor.trans (by exact_mod_cast hrest))
  have h2 : (1 / (48000000 * (p : ℝ) ^ 3)) * S ≤ (probDegree F ε f : ℝ) := by
    rw [show (1 / (48000000 * (p : ℝ) ^ 3)) * S =
      (S / (300 * (p : ℝ))) / (160000 * (p : ℝ) ^ 2) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    linarith
  exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    (Real.sqrt_nonneg _)).trans h2

/-- **Lemma 4.9 (`lem:aperiodic`, `main.tex:1034–1040`)**: over a field `F` of prime
characteristic `p`, for any `n : ℕ`, any `f ∈ sB_n` with standard decomposition `(g, h)`, and any
`ε ∈ [2^{-n}, 1 / 3]`, if `per(g) > √(n ln (1 / ε))`, then
`pdeg_ε^F(f) ≥ (1 / (2 · 10^8 · p^4)) √(n ln (1 / ε))` (`= Ω_p(√(n log(1 / ε)))`). -/
theorem lemma_aperiodic {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    {ε : ℝ} (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 3)
    (hper : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) < (symPeriod g : ℝ)) :
    (1 / (200000000 * (p : ℝ) ^ 4)) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
      (probDegree F ε f : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    simpa using Real.log_lt_log (by norm_num) h2e
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le_n : Real.log (1 / ε) ≤ (n : ℝ) * Real.log 2 := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at this; linarith
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero, zero_mul] at hlog_le_n; linarith
  have hper2 : 2 ≤ symPeriod g := by
    have hlog3 : 1 < Real.log (1 / ε) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h13 : 3 ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
      simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 h13)
    have h1 : (1 : ℝ) < Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hgt1 : (1 : ℝ) < (n : ℝ) * Real.log (1 / ε) := by nlinarith
      simpa using Real.sqrt_lt_sqrt zero_le_one hgt1
    have : (1 : ℝ) < (symPeriod g : ℝ) := h1.trans hper
    have : 1 < symPeriod g := by exact_mod_cast this
    omega
  have hpdeg1 : (1 : ℝ) ≤ (probDegree F ε f : ℝ) := by
    exact_mod_cast one_le_pdeg_of_two_le_symPeriod F hd hper2 hε_pos.le hε_hi
  -- Small-`n` guard: `n < 2 · 10^8 · p^4`
  by_cases hn_small : (n : ℝ) < 200000000 * (p : ℝ) ^ 4
  · have hS_le : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (n : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hle2 : (n : ℝ) * Real.log (1 / ε) ≤ (n : ℝ) ^ 2 := by nlinarith
      simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hle2
    calc
      (1 / (200000000 * (p : ℝ) ^ 4)) * Real.sqrt ((n : ℝ) * Real.log (1 / ε))
        ≤ (1 / (200000000 * (p : ℝ) ^ 4)) * (200000000 * (p : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (hS_le.trans hn_small.le) (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
      _ ≤ (probDegree F ε f : ℝ) := hpdeg1
  have hn_big : 200000000 * (p : ℝ) ^ 4 ≤ (n : ℝ) := not_lt.mp hn_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp3 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    simpa using pow_le_pow_left₀ zero_le_one hp1 3
  have hp4_split : (p : ℝ) ^ 4 = (p : ℝ) * (p : ℝ) ^ 3 := by ring
  set ε_bot := (2 : ℝ) ^ (-(n : ℝ) / (10000 * (p : ℝ) ^ 2))
  set ε_top := Real.exp (-10000 * (p : ℝ) ^ 2)
  have hcentral : ∀ ε' : ℝ,
      ε_bot ≤ ε' → ε' ≤ ε_top →
      Real.sqrt ((n : ℝ) * Real.log (1 / ε')) < (symPeriod g : ℝ) →
      (1 / (300 * (p : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε')) ≤
        (probDegree F ε' f : ℝ) :=
    fun _ hlo hhi hp' ↦ lemma_aperiodic_central hp hn_big hd hlo hhi hp'
  by_cases hlow : ε < ε_bot
  · have hbot_hi : ε_bot ≤ ε_top := by
      dsimp only [ε_bot, ε_top]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hbt : 10000 * (p : ℝ) ^ 2 ≤ (n : ℝ) / (10000 * (p : ℝ) ^ 2) * Real.log 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 100000000 * (p : ℝ) ^ 4 ≤ (n : ℝ) * (1 / 2) := by linarith
        nlinarith
      rw [neg_div, mul_neg, mul_comm (Real.log 2)]; linarith
    have hε_bot_pos : 0 < ε_bot := Real.rpow_pos_of_pos (by norm_num) _
    have hLb_nn : 0 ≤ Real.log (1 / ε_bot) := Real.log_nonneg
      ((one_le_div hε_bot_pos).mpr (hbot_hi.trans (Real.exp_le_one_iff.mpr (by nlinarith))))
    have hS_bot_lt : Real.sqrt ((n : ℝ) * Real.log (1 / ε_bot)) < (symPeriod g : ℝ) :=
      lt_of_lt_of_le (Real.sqrt_lt_sqrt (mul_nonneg hn_pos.le hLb_nn) (mul_lt_mul_of_pos_left
        (Real.log_lt_log (one_div_pos.mpr hε_bot_pos) (one_div_lt_one_div_of_lt hε_pos hlow))
        hn_pos)) hper.le
    have hc := hcentral ε_bot le_rfl hbot_hi hS_bot_lt
    have hmono : (probDegree F ε_bot f : ℝ) ≤ (probDegree F ε f : ℝ) := by
      exact_mod_cast probDegree_antitone hε_pos.le hlow.le f
    have hL_bot : Real.log (1 / ε_bot) = (n : ℝ) * Real.log 2 / (10000 * (p : ℝ) ^ 2) := by
      dsimp [ε_bot]; rw [one_div, Real.log_inv, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.log_exp]; ring
    have hratio : (1 / (100 * (p : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
        Real.sqrt ((n : ℝ) * Real.log (1 / ε_bot)) := by
      rw [show (1 / (100 * (p : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) =
        Real.sqrt ((n : ℝ) * (Real.log (1 / ε) / (10000 * (p : ℝ) ^ 2))) by
        rw [show (n : ℝ) * (Real.log (1 / ε) / (10000 * (p : ℝ) ^ 2)) =
          ((n : ℝ) * Real.log (1 / ε)) / ((100 * (p : ℝ)) ^ 2) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), one_div_mul_eq_div]]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (by rw [hL_bot]; exact div_le_div_of_nonneg_right hlog_le_n (by positivity))
        (Nat.cast_nonneg n))
    calc
      (1 / (200000000 * (p : ℝ) ^ 4)) * Real.sqrt ((n : ℝ) * Real.log (1 / ε))
        ≤ (1 / (30000 * (p : ℝ) ^ 2)) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
            (Real.sqrt_nonneg _)
      _ = (1 / (300 * (p : ℝ))) *
            ((1 / (100 * (p : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε))) := by ring
      _ ≤ (probDegree F ε f : ℝ) :=
          (mul_le_mul_of_nonneg_left hratio (by positivity)).trans (hc.trans hmono)
  by_cases hmid : ε ≤ ε_top
  · refine le_trans ?_ (hcentral ε (not_lt.mp hlow) hmid hper)
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (Real.sqrt_nonneg _)
  · exact lemma_aperiodic_large_eps hp hn_big hd (not_le.mp hmid) hε_hi hper hpdeg1

end Papers.arxiv_2202_04982
