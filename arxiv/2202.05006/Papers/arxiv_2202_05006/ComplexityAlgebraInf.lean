module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v2), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import Papers.arxiv_2202_05006.ComplexityAlgebra
public import Papers.arxiv_2202_05006.KrylovDefs
public import Papers.arxiv_2202_05006.KrylovInfDefs
public import Papers.arxiv_2202_05006.ModelsInf

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries

/-!
# Infinite-Dimensional Complexity Algebra, Unbounded Commutator, and Krylov Core

Infinite-dimensional (`D = \infty`) counterpart of `ComplexityAlgebra.lean` on `KrylovSpaceInf`:
1. Unbounded closure `IsComplexityAlgebraClosedInf b α γ`, equivalence with
   `IsQuadraticLanczos ⊤ b α γ`, and `tildeKInf b = (γ : ℂ) • LinearPMap.id ℂ KrylovSpaceInf` at
   `α = 0`.
2. Unbounded `LinearPMap` commutator `[L_+, L_-] = -(γ / 2) I` at `α = 0` on its maximal domain
   (`complexityOpInf.domain` when `γ ≠ 0`, `⊤` when `γ = 0`) and `hwLanczos ν` witness.
3. Dense invariant core `krylovCoreInf`, core endomorphisms, Lie brackets, two-bracket Lie-span
   closure, `sl(2, ℝ)`/`heisenberg ℝ` homs, and `hwLanczos 1` / `sykLanczos 1 1` witnesses. -/

noncomputable section

namespace Papers.arxiv_2202_05006

open Filter PaperLib QuantumInformation
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

attribute [local instance 100] LieRing.ofAssociativeRing

public section

/-! ### 1. Infinite-Dimensional Complexity Algebra Closure -/

/-- Infinite-dimensional complexity-algebra closure on `complexityOpInf.domain`. -/
def IsComplexityAlgebraClosedInf (b : ℕ → ℝ) (α γ : ℝ) : Prop :=
  ∀ (ψ : KrylovSpaceInf) (hK : ψ ∈ complexityOpInf.domain),
    ∃ hT : ψ ∈ (tildeKInf b).domain, (tildeKInf b ⟨ψ, hT⟩ : KrylovSpaceInf) =
      (α : ℂ) • (complexityOpInf ⟨ψ, hK⟩ : KrylovSpaceInf) + (γ : ℂ) • ψ

lemma isComplexityAlgebraClosedInf_iff (b : ℕ → ℝ) (α γ : ℝ) :
    IsComplexityAlgebraClosedInf b α γ ↔
      ∀ (ψ : KrylovSpaceInf) (hK : ψ ∈ complexityOpInf.domain),
        ∃ hT : ψ ∈ (tildeKInf b).domain, (tildeKInf b ⟨ψ, hT⟩ : KrylovSpaceInf) =
          (α : ℂ) • (complexityOpInf ⟨ψ, hK⟩ : KrylovSpaceInf) + (γ : ℂ) • ψ := by rfl

/-- Equivalence between `IsComplexityAlgebraClosedInf` and `IsQuadraticLanczos ⊤`. -/
theorem isComplexityAlgebraClosedInf_iff_isQuadraticLanczos (b : ℕ → ℝ) (α γ : ℝ) :
    IsComplexityAlgebraClosedInf b α γ ↔ IsQuadraticLanczos ⊤ b α γ := by
  constructor
  · intro hclosed; rw [isQuadraticLanczos_top_iff_tildeKInf_ketInf]; intro n
    obtain ⟨hT, heq⟩ := hclosed (ketInf n) (ketInf_mem_complexityOpInf_domain n)
    simpa only [show hT = ketInf_mem_tildeKInf_domain b n from rfl] using heq
  · intro hq ψ hK; rw [isQuadraticLanczos_iff] at hq
    let φ : KrylovSpaceInf := (α : ℂ) • (complexityOpInf ⟨ψ, hK⟩ : KrylovSpaceInf) + (γ : ℂ) • ψ
    have hcoord :
        (fun n : ℕ ↦ ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) * ψ n) = (φ : ℕ → ℂ) := by
      ext n; simp only [φ, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        complexityOpInf_apply]
      rw [show ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) = ((α * (n : ℝ) + γ : ℝ) : ℂ) from by
        exact_mod_cast hq n (WithTop.coe_lt_top n)]; push_cast; ring
    exact ⟨by rw [mem_tildeKInf_domain_iff, hcoord]; exact lp.memℓp φ,
      by ext n; rw [tildeKInf_apply]; exact congrFun hcoord n⟩

/-- At `α = 0`, `IsComplexityAlgebraClosedInf b 0 γ` forces `(tildeKInf b).domain = ⊤`. -/
theorem tildeKInf_domain_eq_top_of_alpha_zero {b : ℕ → ℝ} {γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedInf b 0 γ) : (tildeKInf b).domain = ⊤ := by
  have hq := (isQuadraticLanczos_iff ⊤ b 0 γ).mp
    ((isComplexityAlgebraClosedInf_iff_isQuadraticLanczos b 0 γ).mp hclosed)
  ext ψ; simp only [Submodule.mem_top, iff_true, mem_tildeKInf_domain_iff]
  have hcoord : (fun n : ℕ ↦ ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) * ψ n) =
      (((γ : ℂ) • ψ : KrylovSpaceInf) : ℕ → ℂ) := by
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [show ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) = (γ : ℂ) from by
      exact_mod_cast (by simpa using hq n (WithTop.coe_lt_top n) : 2 * (b (n + 1) ^ 2 - b n ^ 2) =
        γ)]
  rw [hcoord]; exact lp.memℓp ((γ : ℂ) • ψ)

/-- At `α = 0`, `tildeKInf b` equals `(γ : ℂ) • LinearPMap.id ℂ KrylovSpaceInf` on `⊤`. -/
theorem tildeKInf_eq_smul_id_of_alpha_zero {b : ℕ → ℝ} {γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedInf b 0 γ) :
    tildeKInf b = (γ : ℂ) • LinearPMap.id ℂ KrylovSpaceInf := by
  have hq := (isQuadraticLanczos_iff ⊤ b 0 γ).mp
    ((isComplexityAlgebraClosedInf_iff_isQuadraticLanczos b 0 γ).mp hclosed)
  refine LinearPMap.ext (by rw [tildeKInf_domain_eq_top_of_alpha_zero hclosed,
    LinearPMap.smul_domain, LinearPMap.id_domain]) fun ψ _ _ ↦ ?_
  ext n; rw [tildeKInf_apply, LinearPMap.smul_apply, LinearPMap.id_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, show ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) = (γ : ℂ) from by
      exact_mod_cast (by simpa using hq n (WithTop.coe_lt_top n) : 2 * (b (n + 1) ^ 2 - b n ^ 2) =
        γ)]

/-! ### 2. Full Unbounded `LinearPMap` Commutator at `α = 0` -/

private lemma b_sq_eq_of_alpha_zero {b : ℕ → ℝ} {γ : ℝ} (hb0 : b 0 = 0)
    (hq : IsQuadraticLanczos ⊤ b 0 γ) (n : ℕ) : b n ^ 2 = (γ / 2) * (n : ℝ) := by
  induction n with
  | zero => simp [hb0]
  | succ m _ =>
    have hm := (isQuadraticLanczos_iff ⊤ b 0 γ).mp hq m (WithTop.coe_lt_top m); push_cast; linarith

private lemma raising_pcomp_lowering_apply {b : ℕ → ℝ} (hb0 : b 0 = 0) {ψ : KrylovSpaceInf}
    (hψ : ψ ∈ ((raisingOpInf b).pcomp (loweringOpInf b)).domain) (n : ℕ) :
    ((raisingOpInf b).pcomp (loweringOpInf b) ⟨ψ, hψ⟩ : KrylovSpaceInf) n =
      ((b n ^ 2 : ℝ) : ℂ) * ψ n := by
  rcases LinearPMap.mem_pcomp_domain.mp hψ with ⟨hL, hRL⟩
  rw [LinearPMap.pcomp_apply_mk hL hRL, raisingOpInf_apply]
  rcases n with _ | m; · simp [hb0]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      loweringOpInf_apply]; push_cast; ring

private lemma lowering_pcomp_raising_apply {b : ℕ → ℝ} {ψ : KrylovSpaceInf}
    (hψ : ψ ∈ ((loweringOpInf b).pcomp (raisingOpInf b)).domain) (n : ℕ) :
    ((loweringOpInf b).pcomp (raisingOpInf b) ⟨ψ, hψ⟩ : KrylovSpaceInf) n =
      ((b (n + 1) ^ 2 : ℝ) : ℂ) * ψ n := by
  rcases LinearPMap.mem_pcomp_domain.mp hψ with ⟨hR, hLR⟩
  rw [LinearPMap.pcomp_apply_mk hR hLR, loweringOpInf_apply, raisingOpInf_apply]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  push_cast; ring

/-- The maximal domain of `complexityOpInf` is strictly smaller than `⊤`. -/
theorem complexityOpInf_domain_ne_top : complexityOpInf.domain ≠ ⊤ := fun htop ↦ by
  have hmem : Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
      fun n ↦ by rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_inv, Complex.norm_natCast, inv_pow]
  let ψ : KrylovSpaceInf := ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹, hmem⟩
  have hK := (mem_complexityOpInf_domain_iff ψ).mp (htop ▸ (Submodule.mem_top : ψ ∈ ⊤))
  have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hinv' : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) atTop (nhds 1) := by
      simpa using hinv.inv₀ one_ne_zero
    refine hinv'.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0, hn1]
  have hnorm (n : ℕ) : ‖ψ n‖ = ((n : ℝ) + 1)⁻¹ := by
    change ‖((n + 1 : ℕ) : ℂ)⁻¹‖ = ((n : ℝ) + 1)⁻¹
    rw [norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (nhds 1) := by
      simpa using hrat.pow 2
    refine h1.congr fun n ↦ ?_
    rw [hnorm n]; ring
  exact one_ne_zero (tendsto_nhds_unique hlim hK.tendsto_atTop_zero)

private lemma mem_comm_domain_of_complexityOpInf {b : ℕ → ℝ} {γ : ℝ}
    (hbsq : ∀ n : ℕ, b n ^ 2 = (γ / 2) * (n : ℝ)) {ψ : KrylovSpaceInf}
    (hK : ψ ∈ complexityOpInf.domain) :
    ψ ∈ ((raisingOpInf b).pcomp (loweringOpInf b) -
      (loweringOpInf b).pcomp (raisingOpInf b)).domain := by
  rw [mem_complexityOpInf_domain_iff] at hK; have h0 : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ)
  have hK1 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖ψ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ n ^ 2 by nlinarith))
        (sq_nonneg _)) hK
  have hK_succ : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖ψ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 := by
        push_cast; nlinarith [sq_nonneg ((n : ℝ) - 1)]
      nlinarith [sq_nonneg ‖ψ n‖]) ((hK.mul_left 2).add (h0.mul_left 2))
  have hK_succ1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖ψ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show n + 1 ≤ (n + 1) ^ 2 by nlinarith))
        (sq_nonneg _)) hK_succ
  have hL : ψ ∈ (loweringOpInf b).domain := (mem_loweringOpInf_domain_iff b ψ).mpr
    ((hK1.mul_left (γ / 2)).congr fun n ↦ by rw [hbsq n]; ring)
  have hR : ψ ∈ (raisingOpInf b).domain := (mem_raisingOpInf_domain_iff b ψ).mpr
    ((hK_succ1.mul_left (γ / 2)).congr fun n ↦ by rw [hbsq (n + 1)]; ring)
  have hRL : (loweringOpInf b ⟨ψ, hL⟩ : KrylovSpaceInf) ∈ (raisingOpInf b).domain :=
    (mem_raisingOpInf_domain_iff b _).mpr <|
      (((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) 1).mpr hK).mul_left
        ((γ / 2) ^ 2)).congr fun n ↦ by
      rw [loweringOpInf_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only; rw [hbsq (n + 1)]; ring
  have hLR : (raisingOpInf b ⟨ψ, hR⟩ : KrylovSpaceInf) ∈ (loweringOpInf b).domain :=
    (mem_loweringOpInf_domain_iff b _).mpr <| (summable_nat_add_iff 1).mp <|
      (hK_succ.mul_left ((γ / 2) ^ 2)).congr fun m ↦ by
      rw [raisingOpInf_apply, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only; rw [hbsq (m + 1)]; ring
  rw [LinearPMap.sub_domain, Submodule.mem_inf]
  exact ⟨LinearPMap.mem_pcomp_domain.mpr ⟨hL, hRL⟩, LinearPMap.mem_pcomp_domain.mpr ⟨hR, hLR⟩⟩

/-- Full unbounded `LinearPMap` commutator relation `[L_+, L_-] = -(γ / 2) I` at `α = 0`
(`KCbound.tex:531`) on its exact maximal domain (`complexityOpInf.domain` for `γ ≠ 0`, `⊤` for
`γ = 0`). -/
theorem commutatorOp_raising_lowering_inf_of_alpha_zero {b : ℕ → ℝ} {γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b 0 γ) :
    (∀ (ψ : KrylovSpaceInf)
      (hψ : ψ ∈ ((raisingOpInf b).pcomp (loweringOpInf b) -
        (loweringOpInf b).pcomp (raisingOpInf b)).domain),
      ((raisingOpInf b).pcomp (loweringOpInf b) -
        (loweringOpInf b).pcomp (raisingOpInf b)) ⟨ψ, hψ⟩ = ((-(γ / 2) : ℝ) : ℂ) • ψ) ∧
    (γ ≠ 0 → ((raisingOpInf b).pcomp (loweringOpInf b) -
      (loweringOpInf b).pcomp (raisingOpInf b)).domain = complexityOpInf.domain) ∧
    (γ = 0 → ((raisingOpInf b).pcomp (loweringOpInf b) -
      (loweringOpInf b).pcomp (raisingOpInf b)).domain = ⊤) := by
  have hq := (isComplexityAlgebraClosedInf_iff_isQuadraticLanczos b 0 γ).mp hclosed
  have hbsq : ∀ n : ℕ, b n ^ 2 = (γ / 2) * (n : ℝ) := b_sq_eq_of_alpha_zero hb0 hq
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hψ; have hψ' : ψ ∈ ((raisingOpInf b).pcomp (loweringOpInf b)).domain ⊓
        ((loweringOpInf b).pcomp (raisingOpInf b)).domain := by
      simpa [LinearPMap.sub_domain] using hψ
    ext n; have hsub : ((raisingOpInf b).pcomp (loweringOpInf b) -
        (loweringOpInf b).pcomp (raisingOpInf b)) ⟨ψ, hψ⟩ =
        (raisingOpInf b).pcomp (loweringOpInf b) ⟨ψ, hψ'.1⟩ -
        (loweringOpInf b).pcomp (raisingOpInf b) ⟨ψ, hψ'.2⟩ := LinearPMap.sub_apply _ _ ⟨ψ, hψ'⟩
    rw [hsub, lp.coeFn_sub, Pi.sub_apply, raising_pcomp_lowering_apply hb0 hψ'.1 n,
      lowering_pcomp_raising_apply hψ'.2 n, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← sub_mul,
      show ((b n ^ 2 : ℝ) : ℂ) - ((b (n + 1) ^ 2 : ℝ) : ℂ) = ((-(γ / 2) : ℝ) : ℂ) from by
        exact_mod_cast (by
          have := (isQuadraticLanczos_iff ⊤ b 0 γ).mp hq n (WithTop.coe_lt_top n); linarith)]
  · intro hγ; have hγ2 : (γ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hγ two_ne_zero)
    refine le_antisymm (fun ψ hψ ↦ ?_) (fun ψ hK ↦ mem_comm_domain_of_complexityOpInf hbsq hK)
    rw [LinearPMap.sub_domain, Submodule.mem_inf] at hψ
    rcases LinearPMap.mem_pcomp_domain.mp hψ.1 with ⟨hL, hRL⟩
    have hfun : (fun n : ℕ ↦ b (n + 1) ^ 2 * ‖loweringOpInf b ⟨ψ, hL⟩ n‖ ^ 2) =
        fun n : ℕ ↦ (γ / 2) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖ψ (n + 1)‖ ^ 2) :=
      funext fun n ↦ by
        rw [loweringOpInf_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          ← mul_assoc, ← sq, hbsq (n + 1)]
        dsimp only; ring
    rw [mem_raisingOpInf_domain_iff, hfun, summable_mul_left_iff hγ2] at hRL
    rw [mem_complexityOpInf_domain_iff]
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) 1).mp hRL
  · intro hγ; subst hγ
    have hbzero : ∀ n : ℕ, b n = 0 := fun n ↦ sq_eq_zero_iff.mp (by rw [hbsq n]; norm_num)
    ext ψ; simp only [Submodule.mem_top, iff_true, LinearPMap.sub_domain, Submodule.mem_inf,
      LinearPMap.mem_pcomp_domain, mem_loweringOpInf_domain_iff, mem_raisingOpInf_domain_iff,
      hbzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, summable_zero]
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- Nontrivial `γ > 0` witness (`hwLanczos ν`, `0 < ν`, `γ = 2 * ν ^ 2`). -/
theorem hwLanczos_isComplexityAlgebraClosedInf_and_commutator {ν : ℝ} (hν : 0 < ν) :
    IsComplexityAlgebraClosedInf (hwLanczos ν) 0 (2 * ν ^ 2) ∧ 0 < 2 * ν ^ 2 ∧
    (∀ (ψ : KrylovSpaceInf)
      (hψ : ψ ∈ ((raisingOpInf (hwLanczos ν)).pcomp (loweringOpInf (hwLanczos ν)) -
        (loweringOpInf (hwLanczos ν)).pcomp (raisingOpInf (hwLanczos ν))).domain),
      ((raisingOpInf (hwLanczos ν)).pcomp (loweringOpInf (hwLanczos ν)) -
        (loweringOpInf (hwLanczos ν)).pcomp (raisingOpInf (hwLanczos ν))) ⟨ψ, hψ⟩ =
        ((-(ν ^ 2) : ℝ) : ℂ) • ψ) ∧
    ((raisingOpInf (hwLanczos ν)).pcomp (loweringOpInf (hwLanczos ν)) -
      (loweringOpInf (hwLanczos ν)).pcomp (raisingOpInf (hwLanczos ν))).domain =
      complexityOpInf.domain ∧ complexityOpInf.domain ≠ ⊤ := by
  have hclosed : IsComplexityAlgebraClosedInf (hwLanczos ν) 0 (2 * ν ^ 2) :=
    (isComplexityAlgebraClosedInf_iff_isQuadraticLanczos (hwLanczos ν) 0 (2 * ν ^ 2)).mpr
      (isQuadraticLanczos_hwLanczos ν)
  have hγpos : 0 < 2 * ν ^ 2 := by positivity
  obtain ⟨hact, hdom, _⟩ :=
    commutatorOp_raising_lowering_inf_of_alpha_zero (hwLanczos_zero ν) hclosed
  exact ⟨hclosed, hγpos, fun ψ hψ ↦ by
      simpa [show (2 * ν ^ 2) / 2 = ν ^ 2 by ring] using hact ψ hψ,
    hdom hγpos.ne', complexityOpInf_domain_ne_top⟩

/-! ### 3. Dense Invariant Krylov Core and Core Lie Algebra -/

/-- The dense invariant Krylov core $\mathrm{span}_{\mathbb{C}}\{|\mathcal{O}_n\rangle\}$. -/
def krylovCoreInf : Submodule ℂ KrylovSpaceInf := Submodule.span ℂ (Set.range ketInf)
lemma krylovCoreInf_def : krylovCoreInf = Submodule.span ℂ (Set.range ketInf) := by
  unfold krylovCoreInf; rfl

/-- Every Krylov basis ket `ketInf n` lies in `krylovCoreInf`. -/
theorem ketInf_mem_krylovCoreInf (n : ℕ) : ketInf n ∈ krylovCoreInf :=
    Submodule.subset_span ⟨n, rfl⟩

/-- A vector `ψ : KrylovSpaceInf` belongs to `krylovCoreInf` iff it is finitely supported. -/
theorem mem_krylovCoreInf_iff (ψ : KrylovSpaceInf) :
    ψ ∈ krylovCoreInf ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ψ n = 0 := by
  constructor
  · intro hψ; let S : Submodule ℂ KrylovSpaceInf :=
      { carrier := {φ : KrylovSpaceInf | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → φ n = 0}
        zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
        add_mem' := by rintro φ₁ φ₂ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
          rw [lp.coeFn_add, Pi.add_apply, h₁ n (le_trans (le_max_left _ _) hn),
            h₂ n (le_trans (le_max_right _ _) hn), add_zero]⟩
        smul_mem' := by rintro c φ ⟨N, h⟩; exact ⟨N, fun n hn ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h n hn, mul_zero]⟩ }
    change ψ ∈ S
    refine (krylovCoreInf_def ▸ Submodule.span_le).mpr ?_ hψ
    rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, fun n hn ↦ by rw [ketInf_apply, ite_eq_right (by omega)]⟩
  · rintro ⟨N, hN⟩; have hsum : ψ = ∑ k ∈ Finset.range N, (ψ k) • ketInf k := by
      ext n; rw [lp.coeFn_sum, Finset.sum_apply]; by_cases hn : n < N
      · rw [Finset.sum_eq_single n]
        · simp [ketInf_apply]
        · intro k _ hkn; simp [ketInf_apply, hkn.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
      · rw [hN n (Nat.le_of_not_lt hn), Finset.sum_eq_zero]
        intro k hk; have := Finset.mem_range.mp hk; simp [ketInf_apply, show n ≠ k by omega]
    exact hsum ▸ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (ketInf_mem_krylovCoreInf k)

/-- The Krylov core `krylovCoreInf` is dense in `KrylovSpaceInf` via finite `lp` truncations. -/
theorem dense_krylovCoreInf : Dense (krylovCoreInf : Set KrylovSpaceInf) := fun ψ ↦ by
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) ψ)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
  rw [show lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (ψ n) = ψ n • ketInf n by
    rw [ketInf_def, ← lp.single_smul, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (ketInf_mem_krylovCoreInf n)

private lemma krylovCoreInf_le_of_ketInf {S : Submodule ℂ KrylovSpaceInf}
    (h : ∀ n : ℕ, ketInf n ∈ S) : krylovCoreInf ≤ S :=
  (krylovCoreInf_def ▸ Submodule.span_le).mpr fun _ ⟨n, hn⟩ ↦ hn ▸ h n

lemma krylovCoreInf_le_raisingOpInf_domain (b : ℕ → ℝ) : krylovCoreInf ≤ (raisingOpInf b).domain :=
  krylovCoreInf_le_of_ketInf (ketInf_mem_raisingOpInf_domain b)
lemma krylovCoreInf_le_loweringOpInf_domain (b : ℕ → ℝ) :
    krylovCoreInf ≤ (loweringOpInf b).domain :=
  krylovCoreInf_le_of_ketInf (ketInf_mem_loweringOpInf_domain b)
lemma krylovCoreInf_le_liouvillianInf_domain (b : ℕ → ℝ) :
    krylovCoreInf ≤ (liouvillianInf b).domain :=
  liouvillianInf_domain b ▸
    le_inf (krylovCoreInf_le_raisingOpInf_domain b) (krylovCoreInf_le_loweringOpInf_domain b)
lemma krylovCoreInf_le_conjugateOpInf_domain (b : ℕ → ℝ) :
    krylovCoreInf ≤ (conjugateOpInf b).domain :=
  conjugateOpInf_domain b ▸
    le_inf (krylovCoreInf_le_raisingOpInf_domain b) (krylovCoreInf_le_loweringOpInf_domain b)
lemma krylovCoreInf_le_complexityOpInf_domain : krylovCoreInf ≤ complexityOpInf.domain :=
  krylovCoreInf_le_of_ketInf ketInf_mem_complexityOpInf_domain
lemma krylovCoreInf_le_tildeKInf_domain (b : ℕ → ℝ) : krylovCoreInf ≤ (tildeKInf b).domain :=
  krylovCoreInf_le_of_ketInf (ketInf_mem_tildeKInf_domain b)

private lemma raisingOpInf_mem_krylovCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    raisingOpInf b ⟨ψ.1, krylovCoreInf_le_raisingOpInf_domain b ψ.2⟩ ∈ krylovCoreInf :=
  (mem_krylovCoreInf_iff _).mpr <| let ⟨N, hN⟩ := (mem_krylovCoreInf_iff ψ.1).mp ψ.2
    ⟨N + 1, fun n hn ↦ by simp [raisingOpInf_apply, show n ≠ 0 by omega, hN (n - 1) (by omega)]⟩
private lemma loweringOpInf_mem_krylovCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    loweringOpInf b ⟨ψ.1, krylovCoreInf_le_loweringOpInf_domain b ψ.2⟩ ∈ krylovCoreInf :=
  (mem_krylovCoreInf_iff _).mpr <| let ⟨N, hN⟩ := (mem_krylovCoreInf_iff ψ.1).mp ψ.2
    ⟨N, fun n hn ↦ by simp [loweringOpInf_apply, hN (n + 1) (by omega)]⟩
private lemma liouvillianInf_mem_krylovCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    liouvillianInf b ⟨ψ.1, krylovCoreInf_le_liouvillianInf_domain b ψ.2⟩ ∈ krylovCoreInf :=
  (mem_krylovCoreInf_iff _).mpr <| let ⟨N, hN⟩ := (mem_krylovCoreInf_iff ψ.1).mp ψ.2
    ⟨N + 1, fun n hn ↦ by simp [liouvillianInf_apply, show n ≠ 0 by omega,
      hN (n - 1) (by omega), hN (n + 1) (by omega)]⟩
private lemma conjugateOpInf_mem_krylovCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    conjugateOpInf b ⟨ψ.1, krylovCoreInf_le_conjugateOpInf_domain b ψ.2⟩ ∈ krylovCoreInf :=
  (mem_krylovCoreInf_iff _).mpr <| let ⟨N, hN⟩ := (mem_krylovCoreInf_iff ψ.1).mp ψ.2
    ⟨N + 1, fun n hn ↦ by simp [conjugateOpInf_apply, show n ≠ 0 by omega,
      hN (n - 1) (by omega), hN (n + 1) (by omega)]⟩
private lemma complexityOpInf_mem_krylovCoreInf (ψ : krylovCoreInf) :
    complexityOpInf ⟨ψ.1, krylovCoreInf_le_complexityOpInf_domain ψ.2⟩ ∈ krylovCoreInf :=
  (mem_krylovCoreInf_iff _).mpr <| let ⟨N, hN⟩ := (mem_krylovCoreInf_iff ψ.1).mp ψ.2
    ⟨N, fun n hn ↦ by simp [complexityOpInf_apply, hN n hn]⟩
private lemma tildeKInf_mem_krylovCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    tildeKInf b ⟨ψ.1, krylovCoreInf_le_tildeKInf_domain b ψ.2⟩ ∈ krylovCoreInf :=
  (mem_krylovCoreInf_iff _).mpr <| let ⟨N, hN⟩ := (mem_krylovCoreInf_iff ψ.1).mp ψ.2
    ⟨N, fun n hn ↦ by simp [tildeKInf_apply, hN n hn]⟩

private def coreRestrict (T : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf)
    (hdom : krylovCoreInf ≤ T.domain) (hinv : ∀ ψ : krylovCoreInf,
      (T ⟨(ψ : KrylovSpaceInf), hdom ψ.2⟩ : KrylovSpaceInf) ∈ krylovCoreInf) :
    krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  (T.toFun.comp (Submodule.inclusion hdom)).codRestrict krylovCoreInf hinv

/-- Core raising endomorphism $\mathcal{L}_+|_{\mathcal{D}_0}$ on `krylovCoreInf`. -/
def raisingCoreInf (b : ℕ → ℝ) : krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  coreRestrict (raisingOpInf b) (krylovCoreInf_le_raisingOpInf_domain b)
    (raisingOpInf_mem_krylovCoreInf b)
@[simp] theorem coe_raisingCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    (raisingCoreInf b ψ : KrylovSpaceInf) =
      raisingOpInf b ⟨(ψ : KrylovSpaceInf), krylovCoreInf_le_raisingOpInf_domain b ψ.2⟩ := by
  unfold raisingCoreInf coreRestrict; rfl
theorem raisingCoreInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    raisingCoreInf b ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ =
      (b (n + 1) : ℂ) • ⟨ketInf (n + 1), ketInf_mem_krylovCoreInf (n + 1)⟩ :=
  Subtype.ext <| by rw [coe_raisingCoreInf, Submodule.coe_smul]; exact raisingOpInf_ketInf b n

/-- Core lowering endomorphism $\mathcal{L}_-|_{\mathcal{D}_0}$ on `krylovCoreInf`. -/
def loweringCoreInf (b : ℕ → ℝ) : krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  coreRestrict (loweringOpInf b) (krylovCoreInf_le_loweringOpInf_domain b)
    (loweringOpInf_mem_krylovCoreInf b)
@[simp] theorem coe_loweringCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    (loweringCoreInf b ψ : KrylovSpaceInf) =
      loweringOpInf b ⟨(ψ : KrylovSpaceInf), krylovCoreInf_le_loweringOpInf_domain b ψ.2⟩ := by
  unfold loweringCoreInf coreRestrict; rfl
theorem loweringCoreInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    loweringCoreInf b ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ =
      if 0 < n then (b n : ℂ) • ⟨ketInf (n - 1), ketInf_mem_krylovCoreInf (n - 1)⟩ else 0 :=
  Subtype.ext <| by by_cases h : 0 < n <;> simp [loweringOpInf_ketInf, h]

/-- Core Liouvillian endomorphism $\mathcal{L}|_{\mathcal{D}_0}$ on `krylovCoreInf`. -/
def liouvillianCoreInf (b : ℕ → ℝ) : krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  coreRestrict (liouvillianInf b) (krylovCoreInf_le_liouvillianInf_domain b)
    (liouvillianInf_mem_krylovCoreInf b)
@[simp] theorem coe_liouvillianCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    (liouvillianCoreInf b ψ : KrylovSpaceInf) =
      liouvillianInf b ⟨(ψ : KrylovSpaceInf), krylovCoreInf_le_liouvillianInf_domain b ψ.2⟩ := by
  unfold liouvillianCoreInf coreRestrict; rfl
lemma liouvillianCoreInf_def (b : ℕ → ℝ) :
    liouvillianCoreInf b = raisingCoreInf b + loweringCoreInf b := by
  refine LinearMap.ext fun ψ ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_
  simp only [coe_liouvillianCoreInf, LinearMap.add_apply, Submodule.coe_add, coe_raisingCoreInf,
    coe_loweringCoreInf, lp.coeFn_add, Pi.add_apply, liouvillianInf_apply, raisingOpInf_apply,
    loweringOpInf_apply]
theorem liouvillianCoreInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    liouvillianCoreInf b ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ =
      (b (n + 1) : ℂ) • ⟨ketInf (n + 1), ketInf_mem_krylovCoreInf (n + 1)⟩ +
      (if 0 < n then (b n : ℂ) • ⟨ketInf (n - 1), ketInf_mem_krylovCoreInf (n - 1)⟩ else 0) := by
  rw [liouvillianCoreInf_def, LinearMap.add_apply, raisingCoreInf_ketInf, loweringCoreInf_ketInf]

/-- Core anti-Hermitian conjugate $\mathcal{B}|_{\mathcal{D}_0}$ on `krylovCoreInf`. -/
def conjugateCoreInf (b : ℕ → ℝ) : krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  coreRestrict (conjugateOpInf b) (krylovCoreInf_le_conjugateOpInf_domain b)
    (conjugateOpInf_mem_krylovCoreInf b)
@[simp] theorem coe_conjugateCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    (conjugateCoreInf b ψ : KrylovSpaceInf) =
      conjugateOpInf b ⟨(ψ : KrylovSpaceInf), krylovCoreInf_le_conjugateOpInf_domain b ψ.2⟩ := by
  unfold conjugateCoreInf coreRestrict; rfl
lemma conjugateCoreInf_def (b : ℕ → ℝ) :
    conjugateCoreInf b = raisingCoreInf b - loweringCoreInf b := by
  refine LinearMap.ext fun ψ ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_
  simp only [coe_conjugateCoreInf, LinearMap.sub_apply, Submodule.coe_sub, coe_raisingCoreInf,
    coe_loweringCoreInf, lp.coeFn_sub, Pi.sub_apply, conjugateOpInf_apply, raisingOpInf_apply,
    loweringOpInf_apply]
theorem conjugateCoreInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    conjugateCoreInf b ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ =
      (b (n + 1) : ℂ) • ⟨ketInf (n + 1), ketInf_mem_krylovCoreInf (n + 1)⟩ -
      (if 0 < n then (b n : ℂ) • ⟨ketInf (n - 1), ketInf_mem_krylovCoreInf (n - 1)⟩ else 0) := by
  rw [conjugateCoreInf_def, LinearMap.sub_apply, raisingCoreInf_ketInf, loweringCoreInf_ketInf]

/-- Core complexity operator $\mathcal{K}|_{\mathcal{D}_0}$ on `krylovCoreInf`. -/
def complexityCoreInf : krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  coreRestrict complexityOpInf krylovCoreInf_le_complexityOpInf_domain
    complexityOpInf_mem_krylovCoreInf
@[simp] theorem coe_complexityCoreInf (ψ : krylovCoreInf) : (complexityCoreInf ψ : KrylovSpaceInf) =
    complexityOpInf ⟨(ψ : KrylovSpaceInf), krylovCoreInf_le_complexityOpInf_domain ψ.2⟩ := by
  unfold complexityCoreInf coreRestrict; rfl
theorem complexityCoreInf_ketInf (n : ℕ) :
    complexityCoreInf ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ =
      (n : ℂ) • ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ :=
  Subtype.ext <| by rw [coe_complexityCoreInf, Submodule.coe_smul]; exact complexityOpInf_ketInf n

/-- Core commutator operator $\tilde{\mathcal{K}}|_{\mathcal{D}_0}$ on `krylovCoreInf`. -/
def tildeKCoreInf (b : ℕ → ℝ) : krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  coreRestrict (tildeKInf b) (krylovCoreInf_le_tildeKInf_domain b) (tildeKInf_mem_krylovCoreInf b)
@[simp] theorem coe_tildeKCoreInf (b : ℕ → ℝ) (ψ : krylovCoreInf) :
    (tildeKCoreInf b ψ : KrylovSpaceInf) =
      tildeKInf b ⟨(ψ : KrylovSpaceInf), krylovCoreInf_le_tildeKInf_domain b ψ.2⟩ := by
  unfold tildeKCoreInf coreRestrict; rfl
theorem tildeKCoreInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    tildeKCoreInf b ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ =
      ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) • ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ :=
  Subtype.ext <| by rw [coe_tildeKCoreInf, Submodule.coe_smul]; exact tildeKInf_ketInf b n

/-! ### 4. Core Lie Brackets, Closure Equivalence, and Lie Algebra Homomorphisms -/

/-- On `krylovCoreInf` when `b 0 = 0`, $\tilde{\mathcal{K}} = 2[\mathcal{L}_-, \mathcal{L}_+]$. -/
theorem tildeKCoreInf_eq_two_comm_lowering_raising {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    tildeKCoreInf b = (2 : ℂ) • commutatorOp (loweringCoreInf b) (raisingCoreInf b) := by
  refine LinearMap.ext fun ψ ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_
  simp only [coe_tildeKCoreInf, tildeKInf_apply, LinearMap.smul_apply, Submodule.coe_smul,
    commutatorOp_apply, Submodule.coe_sub, coe_loweringCoreInf, loweringOpInf_apply,
    coe_raisingCoreInf, raisingOpInf_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  rcases n with _ | m; · simp [hb0]; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring

/-- On `krylovCoreInf` when `b 0 = 0`, $\tilde{\mathcal{K}} = -2[\mathcal{L}_+, \mathcal{L}_-]$. -/
theorem tildeKCoreInf_eq_neg_two_comm_raising_lowering {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    tildeKCoreInf b = -(2 : ℂ) • commutatorOp (raisingCoreInf b) (loweringCoreInf b) := by
  rw [tildeKCoreInf_eq_two_comm_lowering_raising hb0,
    commutatorOp_skew (loweringCoreInf b) (raisingCoreInf b), smul_neg, neg_smul]

private lemma comm_liouvillianCoreInf_conjugateCoreInf {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    commutatorOp (liouvillianCoreInf b) (conjugateCoreInf b) = tildeKCoreInf b := by
  rw [liouvillianCoreInf_def, conjugateCoreInf_def, commutatorOp_add_left,
    commutatorOp_sub_right, commutatorOp_sub_right, commutatorOp_self, commutatorOp_self,
    commutatorOp_skew (raisingCoreInf b) (loweringCoreInf b),
    tildeKCoreInf_eq_two_comm_lowering_raising hb0, two_smul]
  abel

private lemma comm_complexityCoreInf_raisingCoreInf (b : ℕ → ℝ) :
    commutatorOp complexityCoreInf (raisingCoreInf b) = raisingCoreInf b := by
  refine LinearMap.ext fun ψ ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_
  simp only [commutatorOp_apply, Submodule.coe_sub, coe_complexityCoreInf, complexityOpInf_apply,
    coe_raisingCoreInf, raisingOpInf_apply, lp.coeFn_sub, Pi.sub_apply]
  rcases n with _ | m; · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring

private lemma comm_complexityCoreInf_loweringCoreInf (b : ℕ → ℝ) :
    commutatorOp complexityCoreInf (loweringCoreInf b) = -loweringCoreInf b := by
  refine LinearMap.ext fun ψ ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_
  simp only [commutatorOp_apply, LinearMap.neg_apply, Submodule.coe_sub, Submodule.coe_neg,
    coe_complexityCoreInf, complexityOpInf_apply, coe_loweringCoreInf, loweringOpInf_apply,
    lp.coeFn_sub, lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply]; push_cast; ring

/-- Canonical commutator $[\mathcal{K}, \mathcal{L}] = \mathcal{B}$ on `krylovCoreInf`. -/
theorem commutatorOp_complexityCoreInf_liouvillianCoreInf (b : ℕ → ℝ) :
    commutatorOp complexityCoreInf (liouvillianCoreInf b) = conjugateCoreInf b := by
  rw [liouvillianCoreInf_def, conjugateCoreInf_def, commutatorOp_add_right,
    comm_complexityCoreInf_raisingCoreInf, comm_complexityCoreInf_loweringCoreInf, sub_eq_add_neg]

/-- Canonical commutator $[\mathcal{K}, \mathcal{B}] = \mathcal{L}$ on `krylovCoreInf`. -/
theorem commutatorOp_complexityCoreInf_conjugateCoreInf (b : ℕ → ℝ) :
    commutatorOp complexityCoreInf (conjugateCoreInf b) = liouvillianCoreInf b := by
  rw [conjugateCoreInf_def, liouvillianCoreInf_def, commutatorOp_sub_right,
    comm_complexityCoreInf_raisingCoreInf, comm_complexityCoreInf_loweringCoreInf, sub_neg_eq_add]

/-- Core operator characterization of infinite-dimensional complexity algebra closure. -/
theorem isComplexityAlgebraClosedInf_iff_core (b : ℕ → ℝ) (α γ : ℝ) :
    IsComplexityAlgebraClosedInf b α γ ↔
      tildeKCoreInf b = (α : ℂ) • complexityCoreInf + (γ : ℂ) • LinearMap.id := by
  rw [isComplexityAlgebraClosedInf_iff_isQuadraticLanczos, isQuadraticLanczos_iff]; constructor
  · intro hq
    refine LinearMap.ext fun ψ ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_
    simp only [coe_tildeKCoreInf, tildeKInf_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Submodule.coe_add, Submodule.coe_smul, coe_complexityCoreInf,
      complexityOpInf_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) = ((α * (n : ℝ) + γ : ℝ) : ℂ) from by
      exact_mod_cast hq n (WithTop.coe_lt_top n)]; push_cast; ring
  · intro hcore n _; have hket := congrArg (fun T : krylovCoreInf →ₗ[ℂ] krylovCoreInf ↦
      ((T ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ : krylovCoreInf) : KrylovSpaceInf) n) hcore
    simp only [tildeKCoreInf_ketInf, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      complexityCoreInf_ketInf, Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, ketInf_apply, ↓reduceIte, smul_eq_mul,
      mul_one] at hket; exact_mod_cast congrArg Complex.re hket

private lemma comm_tildeKCoreInf_liouvillianCoreInf {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedInf b α γ) :
    commutatorOp (tildeKCoreInf b) (liouvillianCoreInf b) = (α : ℂ) • conjugateCoreInf b := by
  rw [(isComplexityAlgebraClosedInf_iff_core b α γ).mp hclosed, commutatorOp_add_left,
    commutatorOp_smul_left, commutatorOp_smul_left, commutatorOp_id_left,
    commutatorOp_complexityCoreInf_liouvillianCoreInf, smul_zero, add_zero]

private lemma comm_tildeKCoreInf_conjugateCoreInf {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedInf b α γ) :
    commutatorOp (tildeKCoreInf b) (conjugateCoreInf b) = (α : ℂ) • liouvillianCoreInf b := by
  rw [(isComplexityAlgebraClosedInf_iff_core b α γ).mp hclosed, commutatorOp_add_left,
    commutatorOp_smul_left, commutatorOp_smul_left, commutatorOp_id_left,
    commutatorOp_complexityCoreInf_conjugateCoreInf, smul_zero, add_zero]

private lemma comm_tildeKCoreInf_raisingCoreInf {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedInf b α γ) :
    commutatorOp (tildeKCoreInf b) (raisingCoreInf b) = (α : ℂ) • raisingCoreInf b := by
  have hsum : liouvillianCoreInf b + conjugateCoreInf b = (2 : ℂ) • raisingCoreInf b := by
    rw [liouvillianCoreInf_def, conjugateCoreInf_def, two_smul ℂ]; abel
  have h2 : (2 : ℂ) • commutatorOp (tildeKCoreInf b) (raisingCoreInf b) =
      (2 : ℂ) • ((α : ℂ) • raisingCoreInf b) := by
    rw [← commutatorOp_smul_right, ← hsum, commutatorOp_add_right,
      comm_tildeKCoreInf_liouvillianCoreInf hclosed, comm_tildeKCoreInf_conjugateCoreInf hclosed,
      ← smul_add, add_comm, hsum, smul_comm]
  exact smul_right_injective (krylovCoreInf →ₗ[ℂ] krylovCoreInf) (by norm_num : (2 : ℂ) ≠ 0) h2

private lemma comm_tildeKCoreInf_loweringCoreInf {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedInf b α γ) :
    commutatorOp (tildeKCoreInf b) (loweringCoreInf b) = ((-α : ℝ) : ℂ) • loweringCoreInf b := by
  have hdiff : liouvillianCoreInf b - conjugateCoreInf b = (2 : ℂ) • loweringCoreInf b := by
    rw [liouvillianCoreInf_def, conjugateCoreInf_def, two_smul ℂ]; abel
  have h2 : (2 : ℂ) • commutatorOp (tildeKCoreInf b) (loweringCoreInf b) =
      (2 : ℂ) • (((-α : ℝ) : ℂ) • loweringCoreInf b) := by
    rw [← commutatorOp_smul_right, ← hdiff, commutatorOp_sub_right,
      comm_tildeKCoreInf_liouvillianCoreInf hclosed, comm_tildeKCoreInf_conjugateCoreInf hclosed,
      ← smul_sub, show conjugateCoreInf b - liouvillianCoreInf b = -((2 : ℂ) • loweringCoreInf b)
        by rw [← hdiff]; abel, smul_neg, smul_comm, Complex.ofReal_neg, neg_smul, smul_neg]
  exact smul_right_injective (krylovCoreInf →ₗ[ℂ] krylovCoreInf) (by norm_num : (2 : ℂ) ≠ 0) h2

/-- Closed infinite-dimensional complexity algebra relations on `krylovCoreInf`. -/
theorem algebra_closure_inf {b : ℕ → ℝ} {α γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b α γ) :
    commutatorOp (liouvillianCoreInf b) (conjugateCoreInf b) = tildeKCoreInf b ∧
    commutatorOp (tildeKCoreInf b) (liouvillianCoreInf b) = (α : ℂ) • conjugateCoreInf b ∧
    commutatorOp (tildeKCoreInf b) (conjugateCoreInf b) = (α : ℂ) • liouvillianCoreInf b :=
  ⟨comm_liouvillianCoreInf_conjugateCoreInf hb0, comm_tildeKCoreInf_liouvillianCoreInf hclosed,
    comm_tildeKCoreInf_conjugateCoreInf hclosed⟩

/-- On `krylovCoreInf` when `b 0 = 0` and `α = 0`, `[L_+, L_-] = -(γ / 2) id`. -/
theorem commutatorOp_raising_lowering_core_of_alpha_zero {b : ℕ → ℝ} {γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b 0 γ) :
    commutatorOp (raisingCoreInf b) (loweringCoreInf b) = ((-(γ / 2) : ℝ) : ℂ) • LinearMap.id := by
  have htk : tildeKCoreInf b = (γ : ℂ) • LinearMap.id := by
    simpa [isComplexityAlgebraClosedInf_iff_core b 0 γ] using hclosed
  refine smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) ?_
  have hneg := tildeKCoreInf_eq_neg_two_comm_raising_lowering hb0; rw [htk] at hneg
  calc (2 : ℂ) • commutatorOp (raisingCoreInf b) (loweringCoreInf b)
      = -(-(2 : ℂ) • commutatorOp (raisingCoreInf b) (loweringCoreInf b)) := by
        rw [neg_smul, neg_neg]
    _ = -((γ : ℂ) • LinearMap.id) := by rw [← hneg]
    _ = (2 : ℂ) • (((-(γ / 2) : ℝ) : ℂ) • LinearMap.id) := by
        rw [← neg_smul, smul_smul]; congr 1; push_cast; ring

private lemma commutator_liouvillian_tildeK_ketInf (b : ℕ → ℝ) (n : ℕ) :
    commutatorOp (liouvillianCoreInf b) (tildeKCoreInf b) ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ =
      ((-2 * lanczosSecondDiff b n * b (n + 1) : ℝ) : ℂ) •
        ⟨ketInf (n + 1), ketInf_mem_krylovCoreInf (n + 1)⟩ +
      (if 0 < n then ((2 * lanczosSecondDiff b (n - 1) * b n : ℝ) : ℂ) •
        ⟨ketInf (n - 1), ketInf_mem_krylovCoreInf (n - 1)⟩ else 0) := by
  rw [commutatorOp_apply, tildeKCoreInf_ketInf, map_smul, liouvillianCoreInf_ketInf, smul_add,
    map_add, add_sub_add_comm]; congr 1
  · rw [map_smul, tildeKCoreInf_ketInf, smul_smul, smul_smul, ← sub_smul]; congr 1
    simp only [lanczosSecondDiff_apply]; push_cast; ring
  · split_ifs with h0
    · rw [map_smul, tildeKCoreInf_ketInf, smul_smul, smul_smul, ← sub_smul]; congr 1
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel h0; have h2 : n - 1 + 2 = n + 1 := by omega
      simp only [lanczosSecondDiff_apply, h1, h2]; push_cast; ring
    · simp

private lemma complexity_algebra_closed_inf_of_commutator_eq {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq ⊤ b) {c₁ c₂ c₃ : ℂ}
    (hspan : commutatorOp (tildeKCoreInf b) (liouvillianCoreInf b) =
      c₁ • liouvillianCoreInf b + c₂ • conjugateCoreInf b + c₃ • tildeKCoreInf b) :
    ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ := by
  have hdiag0 := congrArg (fun T : krylovCoreInf →ₗ[ℂ] krylovCoreInf ↦
    ((T ⟨ketInf 0, ketInf_mem_krylovCoreInf 0⟩ : krylovCoreInf) : KrylovSpaceInf) 0) hspan
  rw [commutatorOp_skew, LinearMap.neg_apply, Submodule.coe_neg, lp.coeFn_neg, Pi.neg_apply,
    commutator_liouvillian_tildeK_ketInf] at hdiag0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    liouvillianCoreInf_ketInf, conjugateCoreInf_ketInf, tildeKCoreInf_ketInf, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketInf_apply, ↓reduceIte,
    lt_self_iff_false, show (0 : ℕ) ≠ 0 + 1 by omega, mul_one, mul_zero, add_zero, sub_zero,
    neg_zero] at hdiag0
  have hnz : ((2 * (b 1 ^ 2 - b 0 ^ 2) : ℝ) : ℂ) ≠ 0 := by
    rw [hb.toIsLanczosSeq.b_zero, zero_pow two_ne_zero, sub_zero]
    exact_mod_cast (mul_pos two_pos (sq_pos_of_ne_zero
      (hb.b_ne_zero le_rfl (WithTop.coe_lt_top 1)))).ne'
  have hc3 : c₃ = 0 := (mul_eq_zero.mp (by simpa using hdiag0.symm)).resolve_right hnz
  have hstep : ∀ n : ℕ, c₁ + c₂ = ((2 * lanczosSecondDiff b n : ℝ) : ℂ) ∧
      c₁ - c₂ = ((-2 * lanczosSecondDiff b n : ℝ) : ℂ) := fun n ↦ by
    have hbn1 : (b (n + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hb.b_ne_zero (by omega) (WithTop.coe_lt_top (n + 1)))
    have hup := congrArg (fun T : krylovCoreInf →ₗ[ℂ] krylovCoreInf ↦
      ((T ⟨ketInf n, ketInf_mem_krylovCoreInf n⟩ : krylovCoreInf) : KrylovSpaceInf) (n + 1)) hspan
    have hdn := congrArg (fun T : krylovCoreInf →ₗ[ℂ] krylovCoreInf ↦
      ((T ⟨ketInf (n + 1), ketInf_mem_krylovCoreInf (n + 1)⟩ : krylovCoreInf) : KrylovSpaceInf) n)
      hspan
    have hket_ite (m k : ℕ) (hmk : m ≠ k) {c : ℂ} :
        ((if 0 < n then c • ⟨ketInf k, ketInf_mem_krylovCoreInf k⟩ else 0 :
          krylovCoreInf) : KrylovSpaceInf) m = 0 := by
      split_ifs <;> simp [ketInf_apply, hmk]
    rw [commutatorOp_skew, LinearMap.neg_apply, Submodule.coe_neg, lp.coeFn_neg, Pi.neg_apply,
      commutator_liouvillian_tildeK_ketInf] at hup
    simp only [hc3, zero_smul, add_zero, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, liouvillianCoreInf_ketInf,
      conjugateCoreInf_ketInf, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hket_ite (n + 1) (n - 1) (by omega),
      ketInf_apply, ↓reduceIte, mul_one, sub_zero] at hup
    rw [commutatorOp_skew, LinearMap.neg_apply, Submodule.coe_neg, lp.coeFn_neg, Pi.neg_apply,
      commutator_liouvillian_tildeK_ketInf] at hdn
    simp only [hc3, zero_smul, add_zero, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, liouvillianCoreInf_ketInf,
      conjugateCoreInf_ketInf, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_sub_cancel, ketInf_apply, show n ≠ n + 1 + 1 by omega, mul_zero, zero_add,
      zero_sub, mul_one] at hdn
    exact ⟨mul_right_cancel₀ hbn1 (by push_cast at hup ⊢; linear_combination -hup),
      mul_right_cancel₀ hbn1 (by push_cast at hdn ⊢; linear_combination -hdn)⟩
  obtain ⟨hp0, hm0⟩ := hstep 0; have hc1 : c₁ = 0 := (mul_eq_zero.mp (show (2 : ℂ) * c₁ = 0 by
    push_cast at hp0 hm0; linear_combination hp0 + hm0)).resolve_left (by norm_num)
  have hc2 : c₂ = ((2 * lanczosSecondDiff b 0 : ℝ) : ℂ) := by linear_combination hp0 - hc1
  let α : ℝ := 2 * lanczosSecondDiff b 0
  exact ⟨α, 2 * b 1 ^ 2, (isComplexityAlgebraClosedInf_iff_isQuadraticLanczos b α _).mpr <|
    (isQuadraticLanczos_iff_lanczosSecondDiff_eq (by norm_num : (0 : ℕ∞) < ⊤)
      hb.toIsLanczosSeq.b_zero α).mpr fun n _ ↦ by
        obtain ⟨hpn, _⟩ := hstep n; rw [hc1, zero_add, hc2] at hpn
        have hre := congrArg Complex.re hpn; simp only [Complex.ofReal_re] at hre
        dsimp [α]; linarith⟩

/-- Two-bracket Lie-span characterization of complexity algebra closure on `krylovCoreInf`. -/
theorem commutator_tildeKCoreInf_mem_span_iff {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) :
    (commutatorOp (tildeKCoreInf b) (liouvillianCoreInf b) ∈
        Submodule.span ℂ {liouvillianCoreInf b, conjugateCoreInf b, tildeKCoreInf b} ∧
      commutatorOp (tildeKCoreInf b) (conjugateCoreInf b) ∈
        Submodule.span ℂ {liouvillianCoreInf b, conjugateCoreInf b, tildeKCoreInf b}) ↔
      ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ := by
  constructor
  · rintro ⟨hmem, _⟩; rw [Submodule.mem_span_insert] at hmem; obtain ⟨c₁, y, hy, h1⟩ := hmem
    rw [Submodule.mem_span_insert] at hy; obtain ⟨c₂, z, hz, h2⟩ := hy
    rw [Submodule.mem_span_singleton] at hz; obtain ⟨c₃, h3⟩ := hz
    exact complexity_algebra_closed_inf_of_commutator_eq hb
      (show commutatorOp (tildeKCoreInf b) (liouvillianCoreInf b) =
        c₁ • liouvillianCoreInf b + c₂ • conjugateCoreInf b + c₃ • tildeKCoreInf b by
          rw [h1, h2, h3]; abel)
  · rintro ⟨α, γ, hcl⟩
    exact ⟨by
        rw [comm_tildeKCoreInf_liouvillianCoreInf hcl]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
      by
        rw [comm_tildeKCoreInf_conjugateCoreInf hcl]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩

/-- On `krylovCoreInf`, any strict infinite-dim Lanczos sequence has `tildeKCoreInf b ≠ 0`. -/
theorem tildeKCoreInf_ne_zero_of_isStrictLanczosSeq {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq ⊤ b) : tildeKCoreInf b ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun T : krylovCoreInf →ₗ[ℂ] krylovCoreInf ↦
    ((T ⟨ketInf 0, ketInf_mem_krylovCoreInf 0⟩ : krylovCoreInf) : KrylovSpaceInf) 0) h0
  simp only [tildeKCoreInf_ketInf, hb.toIsLanczosSeq.b_zero, zero_pow two_ne_zero, sub_zero,
    Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, ketInf_apply, ↓reduceIte, smul_eq_mul,
    mul_one, LinearMap.zero_apply, Submodule.coe_zero, lp.coeFn_zero, Pi.zero_apply] at hval
  have hre := congrArg Complex.re hval; simp only [Complex.ofReal_re, Complex.zero_re] at hre
  exact hb.b_ne_zero le_rfl (WithTop.coe_lt_top 1) (sq_eq_zero_iff.mp (by linarith))

private lemma real_smul_core (r : ℝ) (T : krylovCoreInf →ₗ[ℂ] krylovCoreInf) :
    r • T = (r : ℂ) • T := by
  refine LinearMap.ext fun ψ ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_
  simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul]

/-- Case `α > 0`: explicit `sl(2, ℝ) →ₗ⁅ℝ⁆ (krylovCoreInf →ₗ[ℂ] krylovCoreInf)` homomorphism. -/
def slTwoRealHomOfClosedInf {b : ℕ → ℝ} {α γ : ℝ} (hb0 : b 0 = 0) (hα : 0 < α)
    (hclosed : IsComplexityAlgebraClosedInf b α γ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (krylovCoreInf →ₗ[ℂ] krylovCoreInf) :=
  slTwoRealHomOfClosed (raisingCoreInf b) (loweringCoreInf b) (tildeKCoreInf b) hα
    (by rw [← commutatorOp_eq_lie, tildeKCoreInf_eq_neg_two_comm_raising_lowering hb0,
      real_smul_core, smul_smul]; norm_num)
    (by rw [← commutatorOp_eq_lie, comm_tildeKCoreInf_raisingCoreInf hclosed, real_smul_core])
    (by rw [← commutatorOp_eq_lie, comm_tildeKCoreInf_loweringCoreInf hclosed, real_smul_core])

theorem slTwoRealHomOfClosedInf_apply {b : ℕ → ℝ} {α γ : ℝ} (hb0 : b 0 = 0) (hα : 0 < α)
    (hclosed : IsComplexityAlgebraClosedInf b α γ) (k : Fin 3) :
    let ν := Real.sqrt (α / 2)
    slTwoRealHomOfClosedInf hb0 hα hclosed (TauCeti.slFinTwoBasis ℝ k) =
      ![Real.sqrt 2 • (ν⁻¹ • raisingCoreInf b), -Real.sqrt 2 • (ν⁻¹ • loweringCoreInf b),
        -(2 : ℝ) • (-(2 * ν ^ 2)⁻¹ • tildeKCoreInf b)] k :=
  slTwoRealHomOfClosed_apply (raisingCoreInf b) (loweringCoreInf b) (tildeKCoreInf b) hα _ _ _ k

/-- Case `α = 0`: explicit `TauCeti.heisenberg ℝ →ₗ⁅ℝ⁆ (krylovCoreInf →ₗ[ℂ] krylovCoreInf)`. -/
def heisenbergHomOfClosedZeroInf {b : ℕ → ℝ} {γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b 0 γ) :
    TauCeti.heisenberg ℝ →ₗ⁅ℝ⁆ (krylovCoreInf →ₗ[ℂ] krylovCoreInf) :=
  heisenbergHomOfClosedZero (krylovCoreInf →ₗ[ℂ] krylovCoreInf)
    (raisingCoreInf b) (loweringCoreInf b) γ <| by
      rw [← liouvillianCoreInf_def, ← conjugateCoreInf_def, ← commutatorOp_eq_lie,
        comm_liouvillianCoreInf_conjugateCoreInf hb0,
        (isComplexityAlgebraClosedInf_iff_core b 0 γ).mp hclosed, real_smul_core]
      simp [Module.End.one_eq_id]

/-- Nontrivial Heisenberg–Weyl (`hwLanczos 1`, `γ = 2`) core witness. -/
theorem hwLanczos_one_core_witness :
    IsStrictLanczosSeq ⊤ (hwLanczos 1) ∧ IsComplexityAlgebraClosedInf (hwLanczos 1) 0 2 ∧
    tildeKCoreInf (hwLanczos 1) = (2 : ℂ) • LinearMap.id ∧
    commutatorOp (raisingCoreInf (hwLanczos 1)) (loweringCoreInf (hwLanczos 1)) =
      (-1 : ℂ) • LinearMap.id ∧ tildeKCoreInf (hwLanczos 1) ≠ 0 ∧
    commutatorOp (raisingCoreInf (hwLanczos 1)) (loweringCoreInf (hwLanczos 1)) ≠ 0 ∧
    ∃ φ : TauCeti.heisenberg ℝ →ₗ⁅ℝ⁆ (krylovCoreInf →ₗ[ℂ] krylovCoreInf),
      φ (TauCeti.heisenbergX ℝ) = raisingCoreInf (hwLanczos 1) ∧
      φ (TauCeti.heisenbergY ℝ) = loweringCoreInf (hwLanczos 1) ∧
      φ (TauCeti.heisenbergZ ℝ) = (-1 : ℝ) • (1 : krylovCoreInf →ₗ[ℂ] krylovCoreInf) ∧
      φ (TauCeti.heisenbergZ ℝ) ≠ 0 := by
  have hstrict := isStrictLanczosSeq_hwLanczos 1 one_pos
  have hclosed : IsComplexityAlgebraClosedInf (hwLanczos 1) 0 2 :=
    (isComplexityAlgebraClosedInf_iff_isQuadraticLanczos (hwLanczos 1) 0 2).mpr
      (by simpa using isQuadraticLanczos_hwLanczos 1)
  have htk : tildeKCoreInf (hwLanczos 1) = (2 : ℂ) • LinearMap.id := by
    simpa [isComplexityAlgebraClosedInf_iff_core] using hclosed
  have hcomm : commutatorOp (raisingCoreInf (hwLanczos 1)) (loweringCoreInf (hwLanczos 1)) =
      (-1 : ℂ) • LinearMap.id := by
    simpa using commutatorOp_raising_lowering_core_of_alpha_zero (hwLanczos_zero 1) hclosed
  have hne : ∀ {T : krylovCoreInf →ₗ[ℂ] krylovCoreInf},
      T ⟨ketInf 0, ketInf_mem_krylovCoreInf 0⟩ = (-1 : ℂ) • ⟨ketInf 0, ketInf_mem_krylovCoreInf 0⟩ →
      T ≠ 0 := fun hT h0 ↦ by
    have hk := congrArg (fun S : krylovCoreInf →ₗ[ℂ] krylovCoreInf ↦
      ((S ⟨ketInf 0, ketInf_mem_krylovCoreInf 0⟩ : krylovCoreInf) : KrylovSpaceInf) 0) h0
    rw [hT] at hk; simp [ketInf_apply] at hk
  have hbr : ⁅raisingCoreInf (hwLanczos 1), loweringCoreInf (hwLanczos 1)⁆ =
      (-1 : ℝ) • (1 : krylovCoreInf →ₗ[ℂ] krylovCoreInf) := by
    rw [← commutatorOp_eq_lie, hcomm, real_smul_core]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Module.End.one_eq_id]
  let φ := heisenbergHomOfBracket (krylovCoreInf →ₗ[ℂ] krylovCoreInf)
    (raisingCoreInf (hwLanczos 1)) (loweringCoreInf (hwLanczos 1)) (-1) hbr
  have hZ : φ (TauCeti.heisenbergZ ℝ) = (-1 : ℝ) • (1 : krylovCoreInf →ₗ[ℂ] krylovCoreInf) :=
    heisenbergHomOfBracket_apply_Z _ _ _ _ _
  refine ⟨hstrict, hclosed, htk, hcomm, tildeKCoreInf_ne_zero_of_isStrictLanczosSeq hstrict,
    hne (by simp [hcomm]), φ, heisenbergHomOfBracket_apply_X _ _ _ _ _,
    heisenbergHomOfBracket_apply_Y _ _ _ _ _, hZ,
    hne (by rw [hZ, real_smul_core]; simp [Module.End.one_eq_id])⟩

/-- Nontrivial SYK (`sykLanczos 1 1`, `α = 4`, `γ = 2`) core witness. -/
theorem sykLanczos_one_one_core_witness :
    IsStrictLanczosSeq ⊤ (sykLanczos 1 1) ∧ IsComplexityAlgebraClosedInf (sykLanczos 1 1) 4 2 ∧
    tildeKCoreInf (sykLanczos 1 1) ≠ 0 ∧
    ∀ (hclosed : IsComplexityAlgebraClosedInf (sykLanczos 1 1) 4 2),
      slTwoRealHomOfClosedInf (sykLanczos_zero 1 1) (by norm_num : (0 : ℝ) < 4) hclosed
        (TauCeti.slFinTwoBasis ℝ 2) = (1 / 2 : ℝ) • tildeKCoreInf (sykLanczos 1 1) ∧
      slTwoRealHomOfClosedInf (sykLanczos_zero 1 1) (by norm_num : (0 : ℝ) < 4) hclosed
        (TauCeti.slFinTwoBasis ℝ 2) ≠ 0 := by
  have hstrict := isStrictLanczosSeq_sykLanczos 1 1 one_pos one_pos
  have hclosed : IsComplexityAlgebraClosedInf (sykLanczos 1 1) 4 2 :=
    (isComplexityAlgebraClosedInf_iff_isQuadraticLanczos (sykLanczos 1 1) 4 2).mpr
      (by simpa using isQuadraticLanczos_sykLanczos 1 1 one_pos)
  have htk_ne := tildeKCoreInf_ne_zero_of_isStrictLanczosSeq hstrict
  refine ⟨hstrict, hclosed, htk_ne, fun hcl ↦ ?_⟩
  have happ : slTwoRealHomOfClosedInf (sykLanczos_zero 1 1) (by norm_num : (0 : ℝ) < 4) hcl
      (TauCeti.slFinTwoBasis ℝ 2) = (1 / 2 : ℝ) • tildeKCoreInf (sykLanczos 1 1) := by
    rw [slTwoRealHomOfClosedInf_apply (sykLanczos_zero 1 1) (by norm_num : (0 : ℝ) < 4) hcl 2]
    have hν2 : (Real.sqrt (4 / 2)) ^ 2 = 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 2)]; norm_num
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_smul, hν2]
    congr 1; norm_num
  exact ⟨happ, fun h0 ↦ htk_ne <| by
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • tildeKCoreInf (sykLanczos 1 1)) = (2 : ℝ) • 0 := by
      rw [← happ, h0]
    rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, smul_zero] at h2
    exact h2⟩

end

end Papers.arxiv_2202_05006
