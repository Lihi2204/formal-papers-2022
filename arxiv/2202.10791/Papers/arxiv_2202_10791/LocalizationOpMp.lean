module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.LocalizationOp

import TauCeti.Analysis.Fourier.Monomial

/-!
# Localization Operators for $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ Symbols

This module defines the localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma$ on
$\ell^2(\mathbb{Z}^n)$ for symbols $\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$
($1 \le p \le \infty$) and windows $g_1, g_2 \in M^1(\mathbb{Z}^n)$ (`main.tex:316-413`), proves
Propositions 4.2 and 4.3 (`pro1`, `pro2`), connects `locOp` with `locOpL1` and `locOpLInf`,
establishes trace-class bounds for $M^1$ symbols, and proves the adjoint formula
(`main.tex:399-412`).

## Main declarations

* `Papers.arxiv_2202_10791.locOp`: localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma$
  on $\ell^2(\mathbb{Z}^n)$ for $\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$.
* `Papers.arxiv_2202_10791.prop4_2_locOp_M1`: Proposition 4.2 (`pro1`).
* `Papers.arxiv_2202_10791.prop4_3_locOp_MInf`: Proposition 4.3 (`pro2`).
* `Papers.arxiv_2202_10791.locOp_eq_locOpL1`, `Papers.arxiv_2202_10791.locOp_eq_locOpLInf`:
  compatibility with $L^1$ and $L^\infty$ phase-space localization operators.
* `Papers.arxiv_2202_10791.locOp_gauge_traceClass_le`,
  `Papers.arxiv_2202_10791.locOp_mem_traceClass`: Schatten-$1$ bound for $M^1$ symbols.
* `Papers.arxiv_2202_10791.ModPhase.conj`, `Papers.arxiv_2202_10791.locOp_adjoint`,
  `Papers.arxiv_2202_10791.locOp_isSelfAdjoint`: exact adjoint and self-adjointness formulas.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Proposition 4.2 (`main.tex:316-340`, label `pro1`).
  * Proposition 4.3 (`main.tex:342-360`, label `pro2`).
  * Trace-class estimate (`main.tex:385-393`).
  * Adjoint formula (`main.tex:399-412`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Linearity Helpers for STFT Product and Phase-Space Pairing -/

theorem fact_one_le_conjExponent {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Fact (1 ≤ ENNReal.conjExponent p) :=
  ⟨(ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm.one_le⟩

private lemma holderConjugate_two_two : (2 : ℝ≥0∞).HolderConjugate 2 :=
  ENNReal.HolderConjugate.of_toReal (by simp [Real.holderConjugate_iff]; norm_num)

private lemma modPhase_eq_of_toPhaseFun_eq {n : ℕ} {η₁ η₂ : ModPhase n 1}
    (h : ∀ m w, ModPhase.toPhaseFun η₁ (m, w) = ModPhase.toPhaseFun η₂ (m, w)) :
    η₁ = η₂ := by
  apply (ModPhase.toEllP n 1).injective
  ext ⟨m, r⟩
  rw [← η₁.integral_toPhaseFun_mul_mFourier (m, r),
    ← η₂.integral_toPhaseFun_mul_mFourier (m, r)]
  simp_rw [h]

private lemma summable_stftFun_terms {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : ModSpace n 1) (f : ModSpace n q) (m : Lat n) (w : Torus n) :
    Summable fun k : Lat n ↦
      ModSpace.toEllP n q f k * conj (ModSpace.toEllP n 1 g (k - m)) *
        UnitAddTorus.mFourier (-k) w := by
  have hg1 : Summable fun k : Lat n ↦ ‖ModSpace.toEllP n 1 g (k - m)‖ :=
    ((Equiv.subRight m).summable_iff (f := fun r ↦ ‖ModSpace.toEllP n 1 g r‖)).mpr
      (by simpa using (lp.memℓp (ModSpace.toEllP n 1 g)).summable one_pos)
  refine Summable.of_norm ((hg1.mul_left ‖ModSpace.toEllP n q f‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, UnitAddTorus.norm_mFourier_apply, mul_one]
  exact mul_le_mul_of_nonneg_right
    (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' _ k)
    (norm_nonneg _)

private lemma stftFun_mod_add_left {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : ModSpace n 1) (f₁ f₂ : ModSpace n q) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q (f₁ + f₂))) (m, w) =
      stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q f₁)) (m, w) +
        stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q f₂)) (m, w) := by
  rw [stftFun_apply, stftFun_apply, stftFun_apply,
    ← (summable_stftFun_terms g f₁ m w).tsum_add (summable_stftFun_terms g f₂ m w)]
  refine tsum_congr fun k ↦ ?_
  rw [map_add, lp.coeFn_add, Pi.add_apply]
  ring

private lemma stftFun_mod_smul_left {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : ℂ) (g : ModSpace n 1) (f : ModSpace n q) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q (c • f))) (m, w) =
      c * stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q f)) (m, w) := by
  rw [stftFun_apply, stftFun_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma stftFun_mod_add_window {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u₁ u₂ : ModSpace n 1) (f : ModSpace n q) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n 1 (u₁ + u₂))) (⇑(ModSpace.toEllP n q f)) (m, w) =
      stftFun (⇑(ModSpace.toEllP n 1 u₁)) (⇑(ModSpace.toEllP n q f)) (m, w) +
        stftFun (⇑(ModSpace.toEllP n 1 u₂)) (⇑(ModSpace.toEllP n q f)) (m, w) := by
  rw [stftFun_apply, stftFun_apply, stftFun_apply,
    ← (summable_stftFun_terms u₁ f m w).tsum_add (summable_stftFun_terms u₂ f m w)]
  refine tsum_congr fun k ↦ ?_
  rw [map_add, lp.coeFn_add, Pi.add_apply, map_add]
  ring

private lemma stftFun_mod_smul_window {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : ℂ) (g : ModSpace n 1) (f : ModSpace n q) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n 1 (c • g))) (⇑(ModSpace.toEllP n q f)) (m, w) =
      conj c * stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q f)) (m, w) := by
  rw [stftFun_apply, stftFun_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma stftProdModPhase_add_left {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f₁ f₂ : ModSpace n q₁) (h : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ (f₁ + f₂) h =
      stftProdModPhase g₁ g₂ f₁ h + stftProdModPhase g₁ g₂ f₂ h := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_add, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftProdModPhase_toPhaseFun, stftFun_mod_add_left]
  ring

private lemma stftProdModPhase_smul_left {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (c : ℂ) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁)
    (h : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ (c • f) h = c • stftProdModPhase g₁ g₂ f h := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_smul, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftFun_mod_smul_left]
  ring

private lemma stftProdModPhase_add_right {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h₁ h₂ : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ f (h₁ + h₂) =
      stftProdModPhase g₁ g₂ f h₁ + stftProdModPhase g₁ g₂ f h₂ := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_add, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftProdModPhase_toPhaseFun, stftFun_mod_add_left, map_add]
  ring

private lemma stftProdModPhase_smul_right {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (c : ℂ) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁)
    (h : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ f (c • h) = conj c • stftProdModPhase g₁ g₂ f h := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_smul, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftFun_mod_smul_left, map_mul]
  ring

private lemma stftProdModPhase_add_g1 {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (u₁ u₂ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂) :
    stftProdModPhase (u₁ + u₂) g₂ f h =
      stftProdModPhase u₁ g₂ f h + stftProdModPhase u₂ g₂ f h := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_add, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftProdModPhase_toPhaseFun, stftFun_mod_add_window]
  ring

private lemma stftProdModPhase_smul_g1 {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (c : ℂ) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁)
    (h : ModSpace n q₂) :
    stftProdModPhase (c • g₁) g₂ f h = conj c • stftProdModPhase g₁ g₂ f h := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_smul, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftFun_mod_smul_window]
  ring

private lemma stftProdModPhase_add_g2 {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ v₁ v₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂) :
    stftProdModPhase g₁ (v₁ + v₂) f h =
      stftProdModPhase g₁ v₁ f h + stftProdModPhase g₁ v₂ f h := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_add, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftProdModPhase_toPhaseFun, stftFun_mod_add_window, map_add]
  ring

private lemma stftProdModPhase_smul_g2 {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (c : ℂ) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁)
    (h : ModSpace n q₂) :
    stftProdModPhase g₁ (c • g₂) f h = c • stftProdModPhase g₁ g₂ f h := by
  refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
  rw [ModPhase.toPhaseFun_smul, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
    stftFun_mod_smul_window, map_mul, starRingEnd_self_apply]
  ring

private lemma summable_modPhase_pairing {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (ς : ModPhase n p) (η : ModPhase n q) :
    Summable fun k : Lat n × Lat n ↦
      ModPhase.toEllP n p ς k * conj (ModPhase.toEllP n q η k) := by
  have hq_m := lp.memℓp (ModPhase.toEllP n q η)
  have hconj : Memℓp (fun k : Lat n × Lat n ↦ conj (ModPhase.toEllP n q η k)) q := by
    obtain rfl | rfl | hq := q.trichotomy
    · exact False.elim (not_lt.mpr (Fact.out : 1 ≤ (0 : ℝ≥0∞)) zero_lt_one)
    · obtain ⟨C, hC⟩ := hq_m.bddAbove
      exact memℓp_infty ⟨C, by rintro _ ⟨k, rfl⟩; simpa using hC ⟨k, rfl⟩⟩
    · exact memℓp_gen (by simpa using hq_m.summable hq)
  let ηbar : PhaseEllP n q := ⟨fun k ↦ conj (ModPhase.toEllP n q η k), hconj⟩
  have hint : Integrable (fun k : Lat n × Lat n ↦
      (phaseEllPEquivLpCount n p (ModPhase.toEllP n p ς) : Lat n × Lat n → ℂ) k *
        (phaseEllPEquivLpCount n q ηbar : Lat n × Lat n → ℂ) k)
      (Measure.count : Measure (Lat n × Lat n)) :=
    MeasureTheory.MemLp.integrable_mul
      (Lp.memLp (phaseEllPEquivLpCount n p (ModPhase.toEllP n p ς)))
      (Lp.memLp (phaseEllPEquivLpCount n q ηbar))
  refine Summable.of_norm ((integrable_count_iff.mp hint).congr fun k ↦ ?_)
  dsimp only [ηbar]
  rw [phaseEllPEquivLpCount_apply, phaseEllPEquivLpCount_apply]

private lemma modPhase_pairing_add_right {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (ς : ModPhase n p) (η₁ η₂ : ModPhase n q) :
    ModPhase.pairing ς (η₁ + η₂) = ModPhase.pairing ς η₁ + ModPhase.pairing ς η₂ := by
  rw [ModPhase.pairing_def, ModPhase.pairing_def, ModPhase.pairing_def,
    ← (summable_modPhase_pairing ς η₁).tsum_add (summable_modPhase_pairing ς η₂)]
  refine tsum_congr fun k ↦ ?_
  rw [map_add, lp.coeFn_add, Pi.add_apply, map_add, mul_add]

private lemma modPhase_pairing_smul_right {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ς : ModPhase n p) (c : ℂ) (η : ModPhase n q) :
    ModPhase.pairing ς (c • η) = conj c * ModPhase.pairing ς η := by
  rw [ModPhase.pairing_def, ModPhase.pairing_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma modPhase_pairing_add_left {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (ς₁ ς₂ : ModPhase n p) (η : ModPhase n q) :
    ModPhase.pairing (ς₁ + ς₂) η = ModPhase.pairing ς₁ η + ModPhase.pairing ς₂ η := by
  rw [ModPhase.pairing_def, ModPhase.pairing_def, ModPhase.pairing_def,
    ← (summable_modPhase_pairing ς₁ η).tsum_add (summable_modPhase_pairing ς₂ η)]
  refine tsum_congr fun k ↦ ?_
  rw [map_add, lp.coeFn_add, Pi.add_apply, add_mul]

private lemma modPhase_pairing_smul_left {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (c : ℂ) (ς : ModPhase n p) (η : ModPhase n q) :
    ModPhase.pairing (c • ς) η = c * ModPhase.pairing ς η := by
  rw [ModPhase.pairing_def, ModPhase.pairing_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 2. Localization Operators on $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ (`pro1`, `pro2`) -/

/-- Localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma$ on $\ell^2(\mathbb{Z}^n)$ for any
phase-space modulation symbol $\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$
($1 \le p \le \infty$) and windows $g_1, g_2 \in M^1(\mathbb{Z}^n)$ (`main.tex:316-397`). -/
def locOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) :
    ell2 n →L[ℂ] ell2 n :=
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := fact_one_le_conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two_two
  let hq : (1 : ℝ≥0∞) ≤ q := Fact.out
  ell2OpOfSesquilinear
    (fun f h ↦ ModPhase.pairing ς (ModPhase.mono hq
      (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f))))
    (fun f₁ f₂ h ↦ by
      rw [map_add, stftProdModPhase_add_right, map_add, modPhase_pairing_add_right])
    (fun c f h ↦ by
      rw [map_smul, stftProdModPhase_smul_right, map_smul, modPhase_pairing_smul_right,
        starRingEnd_self_apply])
    (fun f h₁ h₂ ↦ by
      rw [map_add, stftProdModPhase_add_left, map_add, modPhase_pairing_add_right])
    (fun f c h ↦ by
      rw [map_smul, stftProdModPhase_smul_left, map_smul, modPhase_pairing_smul_right])
    (mul_nonneg (mul_nonneg (norm_nonneg ς) (norm_nonneg g₁)) (norm_nonneg g₂))
    (fun f h ↦ by
      calc ‖ModPhase.pairing ς (ModPhase.mono hq
              (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h)
                ((ModSpace.toEllP n 2).symm f)))‖
          ≤ ‖ς‖ * ‖ModPhase.mono hq (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h)
              ((ModSpace.toEllP n 2).symm f))‖ := ModPhase.norm_pairing_le _ _
        _ ≤ ‖ς‖ * ‖stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h)
              ((ModSpace.toEllP n 2).symm f)‖ :=
            mul_le_mul_of_nonneg_left (ModPhase.norm_mono_le _ _) (norm_nonneg ς)
        _ ≤ ‖ς‖ * (‖g₂‖ * ‖g₁‖ * ‖(ModSpace.toEllP n 2).symm h‖ *
              ‖(ModSpace.toEllP n 2).symm f‖) :=
            mul_le_mul_of_nonneg_left (stftProdModPhase_norm_le _ _ _ _) (norm_nonneg ς)
        _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by
            rw [(ModSpace.toEllP n 2).symm.norm_map, (ModSpace.toEllP n 2).symm.norm_map]
            ring)

theorem locOp_inner_pairing {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) (f h : ell2 n) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    have : (2 : ℝ≥0∞).HolderConjugate 2 :=
      ENNReal.HolderConjugate.of_toReal (by simp [Real.holderConjugate_iff]; norm_num)
    ⟪h, locOp ς g₁ g₂ f⟫_ℂ = ModPhase.pairing ς
      (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
        (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h)
          ((ModSpace.toEllP n 2).symm f))) := by
  rw [locOp, inner_ell2OpOfSesquilinear]

theorem locOp_norm_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) :
    ‖locOp ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ :=
  norm_ell2OpOfSesquilinear_le

/-- **Proposition 4.2** (`pro1`, `main.tex:316-340`): for $\varsigma \in M^1(\mathbb{Z}^n \times
\mathbb{T}^n)$ and $g_1, g_2 \in M^1(\mathbb{Z}^n)$,
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(\ell^2)} \le
\Vert \varsigma \Vert_{M^1} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem prop4_2_locOp_M1 {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) :
    ‖locOp ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ :=
  locOp_norm_le ς g₁ g₂

/-- **Proposition 4.3** (`pro2`, `main.tex:342-360`): for $\varsigma \in M^\infty(\mathbb{Z}^n
\times \mathbb{T}^n)$ and $g_1, g_2 \in M^1(\mathbb{Z}^n)$,
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(\ell^2)} \le
\Vert \varsigma \Vert_{M^\infty} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem prop4_3_locOp_MInf {n : ℕ} (ς : ModPhase n ∞) (g₁ g₂ : ModSpace n 1) :
    ‖locOp ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ :=
  locOp_norm_le ς g₁ g₂

theorem locOp_mono {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) :
    locOp (ModPhase.mono hpq ς) g₁ g₂ = locOp ς g₁ g₂ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two_two
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [locOp_inner_pairing, locOp_inner_pairing, ModPhase.pairing_def, ModPhase.pairing_def]
  refine tsum_congr fun k ↦ ?_
  rw [ModPhase.mono_toEllP, ModPhase.mono_toEllP, ModPhase.mono_toEllP]

private lemma locOp_ext_pairing {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) (T : ell2 n →L[ℂ] ell2 n)
    (hT : ∀ [Fact (1 ≤ ENNReal.conjExponent p)] [p.HolderConjugate (ENNReal.conjExponent p)]
      [(2 : ℝ≥0∞).HolderConjugate 2] (f h : ell2 n),
      ⟪h, locOp ς g₁ g₂ f⟫_ℂ = ⟪h, T f⟫_ℂ) :
    locOp ς g₁ g₂ = T := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent Fact.out
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two_two
  exact ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ hT f h

theorem locOp_add_symbol {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς₁ ς₂ : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) :
    locOp (ς₁ + ς₂) g₁ g₂ = locOp ς₁ g₁ g₂ + locOp ς₂ g₁ g₂ := by
  refine locOp_ext_pairing _ _ _ _ fun f h ↦ ?_
  rw [add_apply, inner_add_right, locOp_inner_pairing, locOp_inner_pairing,
    locOp_inner_pairing, modPhase_pairing_add_left]

theorem locOp_smul_symbol {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) :
    locOp (c • ς) g₁ g₂ = c • locOp ς g₁ g₂ := by
  refine locOp_ext_pairing _ _ _ _ fun f h ↦ ?_
  rw [smul_apply, inner_smul_right, locOp_inner_pairing, locOp_inner_pairing,
    modPhase_pairing_smul_left]

@[simp]
theorem locOp_zero_symbol {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g₁ g₂ : ModSpace n 1) :
    locOp (0 : ModPhase n p) g₁ g₂ = 0 := by
  have h := locOp_smul_symbol (0 : ℂ) (0 : ModPhase n p) g₁ g₂
  simpa using h

theorem locOp_neg_symbol {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) :
    locOp (-ς) g₁ g₂ = -locOp ς g₁ g₂ := by
  simpa using locOp_smul_symbol (-1 : ℂ) ς g₁ g₂

theorem locOp_sub_symbol {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς₁ ς₂ : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) :
    locOp (ς₁ - ς₂) g₁ g₂ = locOp ς₁ g₁ g₂ - locOp ς₂ g₁ g₂ := by
  rw [sub_eq_add_neg, locOp_add_symbol, locOp_neg_symbol, sub_eq_add_neg]

theorem locOp_add_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (u₁ u₂ g₂ : ModSpace n 1) :
    locOp ς (u₁ + u₂) g₂ = locOp ς u₁ g₂ + locOp ς u₂ g₂ := by
  refine locOp_ext_pairing _ _ _ _ fun f h ↦ ?_
  rw [add_apply, inner_add_right, locOp_inner_pairing, locOp_inner_pairing,
    locOp_inner_pairing, stftProdModPhase_add_g2, map_add, modPhase_pairing_add_right]

theorem locOp_smul_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p) (c : ℂ)
    (g₁ g₂ : ModSpace n 1) :
    locOp ς (c • g₁) g₂ = conj c • locOp ς g₁ g₂ := by
  refine locOp_ext_pairing _ _ _ _ fun f h ↦ ?_
  rw [smul_apply, inner_smul_right, locOp_inner_pairing, locOp_inner_pairing,
    stftProdModPhase_smul_g2, map_smul, modPhase_pairing_smul_right]

theorem locOp_add_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (g₁ v₁ v₂ : ModSpace n 1) :
    locOp ς g₁ (v₁ + v₂) = locOp ς g₁ v₁ + locOp ς g₁ v₂ := by
  refine locOp_ext_pairing _ _ _ _ fun f h ↦ ?_
  rw [add_apply, inner_add_right, locOp_inner_pairing, locOp_inner_pairing,
    locOp_inner_pairing, stftProdModPhase_add_g1, map_add, modPhase_pairing_add_right]

theorem locOp_smul_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p) (c : ℂ)
    (g₁ g₂ : ModSpace n 1) :
    locOp ς g₁ (c • g₂) = c • locOp ς g₁ g₂ := by
  refine locOp_ext_pairing _ _ _ _ fun f h ↦ ?_
  rw [smul_apply, inner_smul_right, locOp_inner_pairing, locOp_inner_pairing,
    stftProdModPhase_smul_g1, map_smul, modPhase_pairing_smul_right, starRingEnd_self_apply]

/-! ### 3. Compatibility with $L^1$ / $L^\infty$ Operators and Trace-Class Bound -/

private lemma stftFun_m1ToEll2_symm_ell2 {n : ℕ} (g : ModSpace n 1) (f : ell2 n)
    (z : Lat n × Torus n) :
    stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n 2 ((ModSpace.toEllP n 2).symm f))) z =
      stftFun (⇑(m1ToEll2 n g)) (⇑f) z := by
  simp only [LinearIsometryEquiv.apply_symm_apply, stftFun_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  simp [modFun_apply, transFun_apply]

private lemma ae_slice_phaseMeas {n : ℕ} {P : Lat n × Torus n → Prop}
    (h : ∀ᵐ z ∂phaseMeas n, P z) (m : Lat n) : ∀ᵐ w : Torus n, P (m, w) := by
  let S : Set (Lat n × Torus n) := toMeasurable (phaseMeas n) {z | ¬ P z}
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : phaseMeas n S = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  have hlin0 : ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂phaseMeas n = 0 := by
    rw [lintegral_indicator hS_meas, setLIntegral_one, hS0]
  rw [lintegral_phaseMeas (measurable_const.indicator hS_meas)] at hlin0
  have hm0 : ∫⁻ w : Torus n, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (m, w) = 0 :=
    (tsum_eq_zero_iff.mp hlin0) m
  have hslice_meas : MeasurableSet {w : Torus n | (m, w) ∈ S} :=
    hS_meas.preimage (measurable_const.prodMk measurable_id)
  have hvol0 : (volume : Measure (Torus n)) {w : Torus n | (m, w) ∈ S} = 0 := by
    rw [← setLIntegral_one, ← lintegral_indicator hslice_meas]
    convert hm0 using 1
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : (m, w) ∈ S <;> simp [Set.indicator, hw]
  have hsub : {w : Torus n | ¬ P (m, w)} ⊆ {w : Torus n | (m, w) ∈ S} := fun w hw ↦
    subset_toMeasurable (phaseMeas n) {z | ¬ P z} hw
  exact ae_iff.mpr (measure_mono_null hsub hvol0)

theorem locOp_eq_locOpL1 {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) :
    locOp ς g₁ g₂ = locOpL1 ς.toPhaseLpOne (m1ToEll2 n g₁) (m1ToEll2 n g₂) := by
  have : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) := fact_one_le_conjExponent
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two_two
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [locOp_inner_pairing, locOpL1_inner]
  have hpair : ModPhase.pairing ς
      (ModPhase.mono (q := ENNReal.conjExponent (1 : ℝ≥0∞)) Fact.out
        (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f))) =
      ∑' m : Lat n, ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
        conj (ModPhase.toPhaseFun (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h)
          ((ModSpace.toEllP n 2).symm f)) (m, w)) := by
    have he := ModPhase.pairing_eq_tsum_integral ς
      (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f))
    rw [← he, ModPhase.pairing_def, ModPhase.pairing_def]
    refine tsum_congr fun q ↦ ?_
    rw [ModPhase.mono_toEllP, ModPhase.mono_toEllP]
  rw [hpair]
  refine tsum_congr fun m ↦ integral_congr_ae ?_
  filter_upwards [ae_slice_phaseMeas ς.toPhaseLpOne_ae m] with w hw
  rw [hw, stftProdModPhase_swap_conj, stftFun_m1ToEll2_symm_ell2, stftFun_m1ToEll2_symm_ell2,
    mul_assoc]

theorem locOp_eq_locOpLInf {n : ℕ} (F : PhaseLp n ∞) (g₁ g₂ : ModSpace n 1) :
    locOp (PhaseLp.toModPhaseInf F) g₁ g₂ = locOpLInf F (m1ToEll2 n g₁) (m1ToEll2 n g₂) := by
  have : Fact (1 ≤ ENNReal.conjExponent (∞ : ℝ≥0∞)) := fact_one_le_conjExponent
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two_two
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [locOp_inner_pairing, locOpLInf_inner]
  have hp_eq : ModPhase.pairing (PhaseLp.toModPhaseInf F)
      (ModPhase.mono (q := ENNReal.conjExponent ∞) Fact.out
        (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f))) =
      ∑' m : Lat n, ∫ w : Torus n, (F : Lat n × Torus n → ℂ) (m, w) *
        conj (ModPhase.toPhaseFun (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h)
          ((ModSpace.toEllP n 2).symm f)) (m, w)) := by
    have he := ModPhase.pairing_toModPhaseInf_mono F
      (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f))
    rw [← he, ModPhase.pairing_def, ModPhase.pairing_def]
    refine tsum_congr fun q ↦ ?_
    rw [ModPhase.mono_toEllP, ModPhase.mono_toEllP]
  rw [hp_eq]
  refine tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [stftProdModPhase_swap_conj, stftFun_m1ToEll2_symm_ell2, stftFun_m1ToEll2_symm_ell2,
    mul_assoc]

theorem locOp_inner_M1 {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) (f h : ell2 n) :
    ⟪h, locOp ς g₁ g₂ f⟫_ℂ = ∑' m : Lat n, ∫ w : Torus n,
      ModPhase.toPhaseFun ς (m, w) * stftFun (⇑(m1ToEll2 n g₁)) (⇑f) (m, w) *
        conj (stftFun (⇑(m1ToEll2 n g₂)) (⇑h) (m, w)) := by
  have : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) := fact_one_le_conjExponent
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two_two
  rw [locOp_inner_pairing]
  have he := ModPhase.pairing_eq_tsum_integral ς
    (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f))
  have h1 : ModPhase.pairing ς
      (ModPhase.mono (q := ENNReal.conjExponent (1 : ℝ≥0∞)) Fact.out
        (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f))) =
      ModPhase.pairing ς (ModPhase.mono (p := 1) (q := ∞) le_top
        (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm h)
          ((ModSpace.toEllP n 2).symm f))) := by
    rw [ModPhase.pairing_def, ModPhase.pairing_def]
    refine tsum_congr fun q ↦ ?_
    rw [ModPhase.mono_toEllP, ModPhase.mono_toEllP]
  rw [h1, he]
  refine tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [stftProdModPhase_swap_conj, stftFun_m1ToEll2_symm_ell2, stftFun_m1ToEll2_symm_ell2,
    mul_assoc]

theorem locOp_apply_M1 {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) (f : ell2 n)
    (k : Lat n) :
    locOp ς g₁ g₂ f k = ∑' m : Lat n, ∫ w : Torus n,
      ModPhase.toPhaseFun ς (m, w) * stftFun (⇑(m1ToEll2 n g₁)) (⇑f) (m, w) *
        modFun w (transFun m (⇑(m1ToEll2 n g₂))) k := by
  rw [locOp_eq_locOpL1, locOpL1_apply]
  refine tsum_congr fun m ↦ integral_congr_ae ?_
  have hs := ae_slice_phaseMeas ς.toPhaseLpOne_ae m
  filter_upwards [hs] with w hw
  rw [hw]

theorem locOp_gauge_traceClass_le {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) :
    (TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g₁ g₂) ≤
      ENNReal.ofReal (‖ς‖ * ‖g₁‖ * ‖g₂‖) := by
  rw [locOp_eq_locOpL1]
  refine (locOpL1_gauge_traceClass_le ς.toPhaseLpOne (m1ToEll2 n g₁) (m1ToEll2 n g₂)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  · exact ς.norm_toPhaseLpOne_le
  · exact norm_m1ToEll2_le g₁
  · exact norm_m1ToEll2_le g₂

theorem locOp_mem_traceClass {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) :
    TauCeti.IsSchatten 1 le_rfl (locOp ς g₁ g₂) := by
  rw [locOp_eq_locOpL1]
  exact locOpL1_mem_traceClass ς.toPhaseLpOne (m1ToEll2 n g₁) (m1ToEll2 n g₂)

/-! ### 4. Adjoint Formula (`main.tex:399-412`) -/

/-- Complex conjugation on $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ sending Fourier mode $(m, r)$
to $\overline{\varsigma_{m, -r}}$, corresponding to pointwise conjugation
$\overline{\varsigma(m, w)}$ in physical phase space. -/
def ModPhase.conj {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p) : ModPhase n p :=
  (ModPhase.toEllP n p).symm
    ⟨fun q ↦ conj (ModPhase.toEllP n p ς (q.1, -q.2)), by
      have hmem := lp.memℓp (ModPhase.toEllP n p ς)
      let e : Lat n × Lat n ≃ Lat n × Lat n :=
        { toFun := fun q ↦ (q.1, -q.2)
          invFun := fun q ↦ (q.1, -q.2)
          left_inv := fun ⟨_, _⟩ ↦ by simp
          right_inv := fun ⟨_, _⟩ ↦ by simp }
      obtain rfl | rfl | hp := p.trichotomy
      · exact False.elim (not_lt.mpr (Fact.out : 1 ≤ (0 : ℝ≥0∞)) zero_lt_one)
      · obtain ⟨C, hC⟩ := hmem.bddAbove
        refine memℓp_infty ⟨C, ?_⟩
        rintro _ ⟨q, rfl⟩
        change ‖conj (ModPhase.toEllP n ∞ ς (e q))‖ ≤ C
        rw [Complex.norm_conj]
        exact hC ⟨e q, rfl⟩
      · refine memℓp_gen ?_
        exact ((e.summable_iff (f := fun q ↦ ‖ModPhase.toEllP n p ς q‖ ^ p.toReal)).mpr
          (hmem.summable hp)).congr fun q ↦ by simp [e]⟩

theorem ModPhase.conj_toEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (q : Lat n × Lat n) :
    ModPhase.toEllP n p (ModPhase.conj ς) q = conj (ModPhase.toEllP n p ς (q.1, -q.2)) := by
  rw [ModPhase.conj, ModPhase.toEllP_symm_apply]

@[simp]
theorem ModPhase.conj_toPhaseFun {n : ℕ} (ς : ModPhase n 1) (z : Lat n × Torus n) :
    ModPhase.toPhaseFun (ModPhase.conj ς) z = conj (ModPhase.toPhaseFun ς z) := by
  rw [ModPhase.toPhaseFun_def, ModPhase.toPhaseFun_def, Complex.conj_tsum]
  refine (Equiv.neg (Lat n)).tsum_eq
    (fun r ↦ ModPhase.toEllP n 1 (ModPhase.conj ς) (z.1, r) * UnitAddTorus.mFourier (-r) z.2)
      |>.symm.trans ?_
  refine tsum_congr fun r ↦ ?_
  change ModPhase.toEllP n 1 (ModPhase.conj ς) (z.1, -r) * UnitAddTorus.mFourier (-(-r)) z.2 = _
  rw [ModPhase.conj_toEllP, neg_neg, map_mul, conj_mFourier, neg_neg]

private lemma stftProdModPhase_toEllP_conj_neg {n : ℕ} {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1)
    (f : ModSpace n q₁) (h : ModSpace n q₂) (m r : Lat n) :
    conj (ModPhase.toEllP n 1 (stftProdModPhase g₂ g₁ h f) (m, -r)) =
      ModPhase.toEllP n 1 (stftProdModPhase g₁ g₂ f h) (m, r) := by
  have : q₂.HolderConjugate q₁ := ENNReal.HolderConjugate.symm
  rw [← ModPhase.integral_toPhaseFun_mul_mFourier (stftProdModPhase g₂ g₁ h f) (m, -r),
    ← ModPhase.integral_toPhaseFun_mul_mFourier (stftProdModPhase g₁ g₂ f h) (m, r),
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [map_mul, conj_mFourier, neg_neg, stftProdModPhase_swap_conj, stftProdModPhase_toPhaseFun]

/-- **Adjoint formula for localization operators** (`main.tex:399-412`):
$(\mathfrak{L}^{g_1, g_2}_\varsigma)^* = \mathfrak{L}^{g_2, g_1}_{\overline{\varsigma}}$
for every symbol $\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ ($1 \le p \le \infty$). -/
theorem locOp_adjoint {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) :
    ContinuousLinearMap.adjoint (locOp ς g₁ g₂) = locOp (ModPhase.conj ς) g₂ g₁ := by
  refine (locOp_ext_pairing (ModPhase.conj ς) g₂ g₁ _ fun f h ↦ ?_).symm
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (locOp ς g₁ g₂ h) f,
    locOp_inner_pairing, locOp_inner_pairing, ModPhase.pairing_def, ModPhase.pairing_def,
    Complex.conj_tsum]
  let e : Lat n × Lat n ≃ Lat n × Lat n :=
    { toFun := fun q ↦ (q.1, -q.2)
      invFun := fun q ↦ (q.1, -q.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  refine ((e.tsum_eq fun q ↦ (starRingEnd ℂ) (ModPhase.toEllP n p ς q *
      conj (ModPhase.toEllP n (ENNReal.conjExponent p)
        (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
          (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm f) ((ModSpace.toEllP n 2).symm h)))
        q))).symm.trans ?_).symm
  refine tsum_congr fun ⟨m, r⟩ ↦ ?_
  change (starRingEnd ℂ) (ModPhase.toEllP n p ς (m, -r) *
      conj (ModPhase.toEllP n (ENNReal.conjExponent p)
        (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
          (stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm f) ((ModSpace.toEllP n 2).symm h)))
        (m, -r))) = _
  rw [map_mul, starRingEnd_self_apply, ModPhase.mono_toEllP, ModPhase.mono_toEllP,
    ModPhase.conj_toEllP, ← stftProdModPhase_toEllP_conj_neg g₁ g₂
      ((ModSpace.toEllP n 2).symm h) ((ModSpace.toEllP n 2).symm f) m r]
  dsimp only
  rw [starRingEnd_self_apply]

theorem locOp_isSelfAdjoint {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ς : ModPhase n p}
    (hς : ModPhase.conj ς = ς) (g : ModSpace n 1) :
    IsSelfAdjoint (locOp ς g g) := by
  change ContinuousLinearMap.adjoint (locOp ς g g) = locOp ς g g
  rw [locOp_adjoint, hς]

end Papers.arxiv_2202_10791

end
