module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.Hypotheses
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Homogeneous Sobolev Space $D^{1,2}(\mathbb{R}^N)$ and Admissible Potentials $(V_1)$

This module formalizes the homogeneous Sobolev space $D^{1,2}(\mathbb{R}^N)$ ($N \ge 3$), its
sharp Euclidean Sobolev embedding into $L^{2^*}(\mathbb{R}^N)$, the admissible potential class
`IsAdmissiblePot` unified across sign-changing and nonnegative potentials satisfying `(V_1)`, and
the local bounded-set $L^2$ Sobolev estimate `(2.1)`.

## Main declarations

* `Papers.arxiv_2212_13300.D12`, `Papers.arxiv_2212_13300.d12Exp`,
  `Papers.arxiv_2212_13300.d12ValL`, `Papers.arxiv_2212_13300.d12Val`,
  `Papers.arxiv_2212_13300.d12Grad`, `Papers.arxiv_2212_13300.d12_sobolev_sq`,
  `Papers.arxiv_2212_13300.d12_norm_sq_eq_integral`,
  `Papers.arxiv_2212_13300.d12_inner_eq_integral`,
  `Papers.arxiv_2212_13300.d12_l2star_norm_rpow`.
* `Papers.arxiv_2212_13300.IsAdmissiblePot`,
  `Papers.arxiv_2212_13300.SatisfiesV1.isAdmissiblePot`,
  `Papers.arxiv_2212_13300.SatisfiesV1With.isAdmissiblePot`,
  `Papers.arxiv_2212_13300.integrableOn_sq_d12_of_isBounded`,
  `Papers.arxiv_2212_13300.setIntegral_sq_le_d12_of_isBounded`,
  `Papers.arxiv_2212_13300.integrable_negPart_pot_mul_sq`,
  `Papers.arxiv_2212_13300.integral_negPart_pot_mul_sq_le`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`), Section 1 `(V_1)` and
  Section 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Homogeneous Sobolev space `D^{1,2}(ℝ^N)` -/

section D12Space

/-- Restriction of Lebesgue measure on `ℝ^N` to the top open set `⊤` equals `volume`. -/
theorem restrict_top_eq (N : ℕ) :
    (volume : Measure (RN N)).restrict ((⊤ : Opens (RN N)) : Set (RN N)) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Almost-everywhere transfer from `volume.restrict ⊤` to `volume` on `ℝ^N`. -/
theorem ae_volume_of_restrict_top {N : ℕ} {P : RN N → Prop}
    (h : ∀ᵐ x ∂((volume : Measure (RN N)).restrict ((⊤ : Opens (RN N)) : Set (RN N))), P x) :
    ∀ᵐ x : RN N, P x := by rwa [restrict_top_eq] at h

private lemma setIntegral_top_eq {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : RN N → F) :
    ∫ x in ((⊤ : Opens (RN N)) : Set (RN N)), f x = ∫ x, f x := by
  rw [Opens.coe_top, setIntegral_univ]

/-- Cast inequality `(2 : ℝ) < N` when `3 ≤ N`. -/
theorem two_lt_cast_of_three_le {N : ℕ} (hN : 3 ≤ N) : (2 : ℝ) < (N : ℝ) := by
  exact_mod_cast (by omega : 2 < N)

/-- The homogeneous Sobolev space `D^{1,2}(ℝ^N)` of weak gradients in `L²(ℝ^N, ℝ^N)`
approximated by compactly supported smooth test functions. -/
abbrev D12 (N : ℕ) :=
  TauCeti.D1p0 (volume : Measure (RN N)) (⊤ : Opens _) 2

/-- The critical Sobolev exponent `2^* = 2N / (N - 2)` in `ℝ≥0∞`. -/
@[expose] def d12Exp (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal (TauCeti.sobolevConjugate N 2)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.d12Exp`. -/
theorem d12Exp_def (N : ℕ) : d12Exp N = ENNReal.ofReal (TauCeti.sobolevConjugate N 2) := by rfl

/-- Reciprocal relation `(2^*)⁻¹ + N⁻¹ = 2⁻¹` in `ℝ≥0∞` for `3 ≤ N`. -/
theorem d12Exp_eq {N : ℕ} (hN : 3 ≤ N) :
    (d12Exp N)⁻¹ + (Module.finrank ℝ (RN N) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  simpa only [d12Exp, show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using
    TauCeti.inv_sobolevConjugate_add_inv_finrank N one_lt_two (two_lt_cast_of_three_le hN)

/-- `1 ≤ 2^*` in `ℝ≥0∞` when `3 ≤ N`. -/
theorem one_le_d12Exp {N : ℕ} (hN : 3 ≤ N) : 1 ≤ d12Exp N :=
  TauCeti.one_le_of_inv_add_eq_inv (d12Exp_eq hN)

/-- Continuous Sobolev embedding `D^{1,2}(ℝ^N) →L[ℝ] L^{2^*}(ℝ^N)`. -/
@[expose] def d12ValL {N : ℕ} (hN : 3 ≤ N) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
    D12 N →L[ℝ] Lp ℝ (d12Exp N) (volume.restrict ((⊤ : Opens (RN N)) : Set (RN N))) :=
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  TauCeti.D1p0.sobolevEmbeddingL (d12Exp_eq hN)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.d12ValL`. -/
theorem d12ValL_def {N : ℕ} (hN : 3 ≤ N) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
    d12ValL hN = TauCeti.D1p0.sobolevEmbeddingL (d12Exp_eq hN) := by rfl

/-- The `L^{2^*}(ℝ^N)` function representative of `u : D12 N`. -/
@[expose] def d12Val {N : ℕ} (hN : 3 ≤ N) (u : D12 N) : RN N → ℝ :=
  (d12ValL hN u : RN N → ℝ)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.d12Val`. -/
theorem d12Val_def {N : ℕ} (hN : 3 ≤ N) (u : D12 N) :
    d12Val hN u = (d12ValL hN u : RN N → ℝ) := by rfl

/-- The weak gradient representative `∇u : ℝ^N → ℝ^N` of `u : D12 N`. -/
@[expose] def d12Grad {N : ℕ} (u : D12 N) : RN N → RN N :=
  (u.1 : RN N → RN N)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.d12Grad`. -/
theorem d12Grad_def {N : ℕ} (u : D12 N) :
    d12Grad u = (u.1 : RN N → RN N) := by rfl

/-- Finiteness `d12Exp N ≠ ⊤`. -/
theorem d12Exp_ne_top {N : ℕ} : d12Exp N ≠ ⊤ := by
  rw [d12Exp_def]; exact ENNReal.ofReal_ne_top

/-- Strict inequality `2 < 2^*` when `3 ≤ N`. -/
theorem two_lt_sobolevConjugate_two {N : ℕ} (hN : 3 ≤ N) :
    2 < TauCeti.sobolevConjugate N 2 :=
  TauCeti.lt_sobolevConjugate zero_lt_two (two_lt_cast_of_three_le hN)

/-- Real conversion `(d12Exp N).toReal = sobolevConjugate N 2` for `3 ≤ N`. -/
theorem d12Exp_toReal {N : ℕ} (hN : 3 ≤ N) :
    (d12Exp N).toReal = TauCeti.sobolevConjugate N 2 := by
  rw [d12Exp_def, ENNReal.toReal_ofReal (zero_lt_two.trans (two_lt_sobolevConjugate_two hN)).le]

/-- Inequality `2 ≤ d12Exp N` in `ℝ≥0∞` when `3 ≤ N`. -/
theorem two_le_d12Exp {N : ℕ} (hN : 3 ≤ N) : (2 : ℝ≥0∞) ≤ d12Exp N := by
  rw [d12Exp_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (two_lt_sobolevConjugate_two hN).le

private theorem d12_sobolev_aux {N : ℕ} (hN : 3 ≤ N) {p : ℝ≥0∞} (hp : p = ENNReal.ofReal 2)
    [hf : Fact (1 ≤ p)]
    (hexp : (d12Exp N)⁻¹ + (Module.finrank ℝ (RN N) : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : TauCeti.D1p0 (volume : Measure (RN N)) (⊤ : Opens _) p) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
    ‖TauCeti.D1p0.sobolevEmbeddingL hexp u‖ ≤ TauCeti.sharpSobolevConst N 2 * ‖u‖ := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩; subst hp
  let inst2 : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr one_le_two⟩
  have hfact : hf = inst2 := Subsingleton.elim _ _
  subst hfact; exact TauCeti.sharp_sobolev_d1p0 one_lt_two (two_lt_cast_of_three_le hN) u

/-- Sharp Euclidean Sobolev inequality on `D^{1,2}(ℝ^N)` in squared form:
`‖u‖_{L^{2^*}}² ≤ S_{N,2}² ‖u‖_{D^{1,2}}² = S⁻¹ ‖u‖_{D^{1,2}}²`. -/
theorem d12_sobolev_sq {N : ℕ} (hN : 3 ≤ N) (u : D12 N) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
    ‖d12ValL hN u‖ ^ 2 ≤ TauCeti.sharpSobolevConst N 2 ^ 2 * ‖u‖ ^ 2 := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  simpa only [d12ValL, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (d12_sobolev_aux hN (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) (d12Exp_eq hN) u) 2

/-- Squared norm identity `‖u‖² = ∫ ‖∇u‖²` on `D^{1,2}(ℝ^N)`. -/
theorem d12_norm_sq_eq_integral {N : ℕ} (u : D12 N) : ‖u‖ ^ 2 = ∫ x, ‖d12Grad u x‖ ^ 2 := by
  rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq u.1, d12Grad_def]
  exact setIntegral_top_eq (fun x ↦ ‖(u.1 : _ → RN N) x‖ ^ 2)

/-- Inner product identity `⟪u, v⟫ = ∫ ⟪∇u, ∇v⟫` on `D^{1,2}(ℝ^N)`. -/
theorem d12_inner_eq_integral {N : ℕ} (u v : D12 N) :
    ⟪u, v⟫_ℝ = ∫ x, ⟪d12Grad u x, d12Grad v x⟫_ℝ := by
  rw [TauCeti.D1p0.inner_def, d12Grad_def, d12Grad_def]
  exact setIntegral_top_eq (fun x ↦ ⟪(u.1 : _ → _) x, (v.1 : _ → _) x⟫_ℝ)

/-- `L^{2^*}` norm power identity `‖u‖_{L^{2^*}}^{2^*} = ∫ |u|^{2^*}` on `D^{1,2}(ℝ^N)`. -/
theorem d12_l2star_norm_rpow {N : ℕ} (hN : 3 ≤ N) (u : D12 N) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
    ‖d12ValL hN u‖ ^ (TauCeti.sobolevConjugate N 2) =
      ∫ x, |d12Val hN u x| ^ (TauCeti.sobolevConjugate N 2) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  have hp0 : d12Exp N ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_two.trans (two_lt_sobolevConjugate_two hN))).ne'
  have h := (Lp.integral_norm_rpow_eq_norm_rpow hp0 d12Exp_ne_top (d12ValL hN u)).symm
  rw [d12Exp_toReal hN, setIntegral_top_eq] at h
  simpa only [d12Val_def, Real.norm_eq_abs] using h

@[simp] theorem d12Val_zero_ae {N : ℕ} (hN : 3 ≤ N) : d12Val hN (0 : D12 N) =ᵐ[volume] 0 := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  rw [d12Val_def, map_zero]; exact ae_volume_of_restrict_top (Lp.coeFn_zero _ _ _)

@[simp] theorem d12Grad_zero_ae {N : ℕ} : d12Grad (0 : D12 N) =ᵐ[volume] 0 := by
  rw [d12Grad_def, Submodule.coe_zero]; exact ae_volume_of_restrict_top (Lp.coeFn_zero _ _ _)

/-- Almost-everywhere additivity of `d12Val`. -/
theorem d12Val_add_ae {N : ℕ} (hN : 3 ≤ N) (u v : D12 N) :
    d12Val hN (u + v) =ᵐ[volume] fun x ↦ d12Val hN u x + d12Val hN v x := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  rw [d12Val_def, map_add]; exact ae_volume_of_restrict_top (Lp.coeFn_add (d12ValL hN u) _)

/-- Almost-everywhere additivity of `d12Grad`. -/
theorem d12Grad_add_ae {N : ℕ} (u v : D12 N) :
    d12Grad (u + v) =ᵐ[volume] fun x ↦ d12Grad u x + d12Grad v x := by
  rw [d12Grad_def, Submodule.coe_add]; exact ae_volume_of_restrict_top (Lp.coeFn_add u.1 v.1)

/-- Almost-everywhere negation of `d12Val`. -/
theorem d12Val_neg_ae {N : ℕ} (hN : 3 ≤ N) (u : D12 N) :
    d12Val hN (-u) =ᵐ[volume] fun x ↦ -d12Val hN u x := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  rw [d12Val_def, map_neg]; exact ae_volume_of_restrict_top (Lp.coeFn_neg (d12ValL hN u))

/-- Almost-everywhere negation of `d12Grad`. -/
theorem d12Grad_neg_ae {N : ℕ} (u : D12 N) : d12Grad (-u) =ᵐ[volume] fun x ↦ -d12Grad u x := by
  rw [d12Grad_def, Submodule.coe_neg]; exact ae_volume_of_restrict_top (Lp.coeFn_neg u.1)

/-- Almost-everywhere subtraction of `d12Val`. -/
theorem d12Val_sub_ae {N : ℕ} (hN : 3 ≤ N) (u v : D12 N) :
    d12Val hN (u - v) =ᵐ[volume] fun x ↦ d12Val hN u x - d12Val hN v x := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  rw [d12Val_def, map_sub]; exact ae_volume_of_restrict_top (Lp.coeFn_sub (d12ValL hN u) _)

/-- Almost-everywhere subtraction of `d12Grad`. -/
theorem d12Grad_sub_ae {N : ℕ} (u v : D12 N) :
    d12Grad (u - v) =ᵐ[volume] fun x ↦ d12Grad u x - d12Grad v x := by
  rw [d12Grad_def, Submodule.coe_sub]; exact ae_volume_of_restrict_top (Lp.coeFn_sub u.1 v.1)

/-- Almost-everywhere scalar multiplication of `d12Val`. -/
theorem d12Val_smul_ae {N : ℕ} (hN : 3 ≤ N) (c : ℝ) (u : D12 N) :
    d12Val hN (c • u) =ᵐ[volume] fun x ↦ c * d12Val hN u x := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  rw [d12Val_def, map_smul]; exact ae_volume_of_restrict_top (Lp.coeFn_smul c (d12ValL hN u))

/-- Almost-everywhere scalar multiplication of `d12Grad`. -/
theorem d12Grad_smul_ae {N : ℕ} (c : ℝ) (u : D12 N) :
    d12Grad (c • u) =ᵐ[volume] fun x ↦ c • d12Grad u x := by
  rw [d12Grad_def, Submodule.coe_smul]; exact ae_volume_of_restrict_top (Lp.coeFn_smul c u.1)

/-- Representative of `ofTestFunctionₗ φ` equals `φ` a.e. -/
theorem d12Val_ofTestFunctionₗ_ae {N : ℕ} (hN : 3 ≤ N)
    (φ : 𝓓((⊤ : Opens (RN N)), ℝ)) :
    d12Val hN (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ) =ᵐ[volume] (φ : _ → ℝ) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  rw [d12Val_def, d12ValL, TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ d12Exp_ne_top]
  exact ae_volume_of_restrict_top (TauCeti.testFunctionLp_apply_ae (d12Exp N) φ)

/-- Weak gradient representative of `ofTestFunctionₗ φ` equals `∇φ` a.e. -/
theorem d12Grad_ofTestFunctionₗ_ae {N : ℕ}
    (φ : 𝓓((⊤ : Opens (RN N)), ℝ)) :
    d12Grad (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ) =ᵐ[volume] ∇ (φ : _ → ℝ) := by
  rw [d12Grad_def, TauCeti.D1p0.coe_ofTestFunctionₗ]
  exact ae_volume_of_restrict_top (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)

/-- Injectivity of the Sobolev embedding `d12ValL : D^{1,2}(ℝ^N) →L[ℝ] L^{2^*}(ℝ^N)`. -/
theorem d12ValL_injective {N : ℕ} (hN : 3 ≤ N) : Function.Injective (d12ValL hN) :=
  TauCeti.D1p0.sobolevEmbeddingL_injective d12Exp_ne_top (d12Exp_eq hN)

/-- Extensionality in `D^{1,2}(ℝ^N)` via almost-everywhere equality of `d12Val`. -/
theorem D12.ext_val {N : ℕ} (hN : 3 ≤ N) {u v : D12 N}
    (h : d12Val hN u =ᵐ[volume] d12Val hN v) : u = v := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  exact d12ValL_injective hN (Lp.ext (ae_mono (by rw [restrict_top_eq]) h))

/-- `d12Val hN u` belongs to `L^{2^*}(ℝ^N)`. -/
theorem memLp_d12Val {N : ℕ} (hN : 3 ≤ N) (u : D12 N) :
    MemLp (d12Val hN u) (d12Exp N) volume := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  exact (Lp.memLp (d12ValL hN u)).mono_measure (le_of_eq (restrict_top_eq N).symm)

/-- `d12Grad u` belongs to `L²(ℝ^N, ℝ^N)`. -/
theorem memLp_d12Grad {N : ℕ} (u : D12 N) : MemLp (d12Grad u) 2 volume :=
  (Lp.memLp u.1).mono_measure (le_of_eq (restrict_top_eq N).symm)

end D12Space

/-! ### 2. Admissible potentials `(V_1)`, estimate `(2.1)`, and negative-part control -/

section AdmissiblePotential

/-- Unified admissible potential condition `(V_1)` on `ℝ^N` (`N ≥ 3`): `V` is continuous, the
negative set `{x | V x < 0}` is bounded, and there exists `α ≥ 0` bounding `-V` on `{V < 0}`
with `α |{V < 0}|^{2/N} < S`. -/
structure IsAdmissiblePot (N : ℕ) (V : RN N → ℝ) : Prop where
  /-- Ambient dimension satisfies `3 ≤ N`. -/
  dim_ge : 3 ≤ N
  /-- Continuity of the potential `V`. -/
  continuous : Continuous V
  /-- Boundedness of the negative set `{x | V x < 0}`. -/
  isBounded_neg : Bornology.IsBounded {x | V x < 0}
  /-- Existence of `α ≥ 0` with `-α ≤ V` on `{V < 0}` and `α |{V < 0}|^{2/N} < S`. -/
  exists_alpha : ∃ α : ℝ, 0 ≤ α ∧ (∀ x, V x < 0 → -α ≤ V x) ∧
    α * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) <
      (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2

/-- Every continuous nonnegative potential on `ℝ^N` (`3 ≤ N`) is admissible. -/
theorem IsAdmissiblePot.of_nonneg {N : ℕ} (hN : 3 ≤ N)
    {V : RN N → ℝ} (hVc : Continuous V) (hVnn : ∀ x, 0 ≤ V x) :
    IsAdmissiblePot N V where
  dim_ge := hN; continuous := hVc
  isBounded_neg := by
    rw [show {x : RN N | V x < 0} = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (hVnn x) hx]
    exact Bornology.isBounded_empty
  exists_alpha := ⟨0, le_rfl, fun x hx ↦ absurd hx (not_lt.mpr (hVnn x)), by
    have hS := TauCeti.sharpSobolevConst_pos (n := N) one_lt_two (two_lt_cast_of_three_le hN)
    rw [zero_mul]; positivity⟩

/-- Hypothesis `(V_1)` (`SatisfiesV1`) implies `IsAdmissiblePot` in dimension `3 ≤ N`. -/
theorem SatisfiesV1.isAdmissiblePot {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ} (hV : SatisfiesV1 N V) :
    IsAdmissiblePot N V where
  dim_ge := hN
  continuous := hV.continuous
  isBounded_neg := by
    rcases hV.2 with ⟨hnn, _⟩ | ⟨_, hbdd, _⟩
    · rw [show {x : RN N | V x < 0} = ∅ from
        Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (hnn x) hx]
      exact Bornology.isBounded_empty
    · exact hbdd
  exists_alpha := by
    obtain ⟨α, hα0, hlb, hlt, _, _⟩ := hV.exists_alpha hN
    exact ⟨α, hα0, hlb, by simpa only [negPotSet_def, bestSobolevConst_def] using hlt⟩

/-- Parameter-pinned `(V_1)` (`SatisfiesV1With`) implies `IsAdmissiblePot` for `3 ≤ N`. -/
theorem SatisfiesV1With.isAdmissiblePot {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    {x₀ : RN N} {r₀ V_inf α volBd : ℝ} (hV : SatisfiesV1With N V x₀ r₀ V_inf α volBd) :
    IsAdmissiblePot N V :=
  (hV.satisfiesV1 (by omega)).isAdmissiblePot hN

/-- Chosen negative-part lower-bound constant `α ≥ 0` for an admissible potential `V`. -/
def IsAdmissiblePot.alpha {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V) : ℝ :=
  hV.exists_alpha.choose

/-- Nonnegativity `0 ≤ hV.alpha`. -/
theorem IsAdmissiblePot.alpha_nonneg {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) : 0 ≤ hV.alpha := hV.exists_alpha.choose_spec.1

/-- Lower bound `-hV.alpha ≤ V x` on `{V < 0}`. -/
theorem IsAdmissiblePot.neg_alpha_le {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) {x : RN N} (hx : V x < 0) :
    -hV.alpha ≤ V x := hV.exists_alpha.choose_spec.2.1 x hx

/-- Subcriticality `α |{V < 0}|^{2/N} < S` for `IsAdmissiblePot.alpha`. -/
theorem IsAdmissiblePot.alpha_mul_volume_lt {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) :
    hV.alpha * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) <
      (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2 := hV.exists_alpha.choose_spec.2.2

/-- Coercivity constant `1 - α |Ω|^{2/N} / S > 0` for `E ↪ D^{1,2}(ℝ^N)` (`(2.3)`). -/
def IsAdmissiblePot.coercivityConst {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) : ℝ :=
  1 - hV.alpha * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) *
    TauCeti.sharpSobolevConst N 2 ^ 2

/-- Strict positivity of `hV.coercivityConst`. -/
theorem IsAdmissiblePot.coercivityConst_pos {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) : 0 < hV.coercivityConst := by
  have hS := TauCeti.sharpSobolevConst_pos (n := N) one_lt_two (two_lt_cast_of_three_le hV.dim_ge)
  have hlt := mul_lt_mul_of_pos_right hV.alpha_mul_volume_lt (sq_pos_of_pos hS)
  rw [inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hS).ne'] at hlt
  rw [IsAdmissiblePot.coercivityConst]; linarith

/-- Upper bound `hV.coercivityConst ≤ 1`. -/
theorem IsAdmissiblePot.coercivityConst_le_one {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) : hV.coercivityConst ≤ 1 := by
  rw [IsAdmissiblePot.coercivityConst]
  have h0 : 0 ≤ hV.alpha * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) *
      TauCeti.sharpSobolevConst N 2 ^ 2 :=
    mul_nonneg (mul_nonneg hV.alpha_nonneg (Real.rpow_nonneg measureReal_nonneg _)) (sq_nonneg _)
  linarith

/-- Hölder `L²`--`L^{2^*}` comparison on a finite-measure subset of `ℝ^N`. -/
theorem eLpNorm_two_restrict_le_l2star {N : ℕ} (hN : 3 ≤ N)
    {s : Set (RN N)} (hs_fin : volume s ≠ ⊤)
    {f : RN N → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict s)) :
    eLpNorm f 2 (volume.restrict s) ≤
      eLpNorm f (d12Exp N) volume *
        (volume s) ^ (1 / (2 : ℝ) - 1 / TauCeti.sobolevConjugate N 2) := by
  have hfin : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs_fin⟩
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (two_le_d12Exp hN) hf_meas
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, d12Exp_toReal hN] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_right
    (eLpNorm_mono_measure _ Measure.restrict_le_self) bot_le)

/-- **Equation (2.1)**: `u²` is integrable on any bounded set `Ω ⊆ ℝ^N`. -/
theorem integrableOn_sq_d12_of_isBounded {N : ℕ} (hN : 3 ≤ N)
    {Ω : Set (RN N)} (hΩ_bdd : Bornology.IsBounded Ω) (u : D12 N) :
    IntegrableOn (fun x ↦ (d12Val hN u x) ^ 2) Ω volume := by
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
    (((memLp_d12Val hN u).mono_measure Measure.restrict_le_self).mono_exponent
      (two_le_d12Exp hN)).integrable_sq

/-- **Equation (2.1)**: `∫_Ω u² ≤ |Ω|^{2/N} S_{N,2}² ∫_{ℝ^N} |∇u|²`. -/
theorem setIntegral_sq_le_d12_of_isBounded {N : ℕ} (hN : 3 ≤ N)
    {Ω : Set (RN N)} (_ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (u : D12 N) :
    ∫ x in Ω, (d12Val hN u x) ^ 2 ≤
      (volume.real Ω) ^ ((2 : ℝ) / (N : ℝ)) * TauCeti.sharpSobolevConst N 2 ^ 2 *
        ∫ x, ‖d12Grad u x‖ ^ 2 := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hmem2 : MemLp (d12Val hN u) 2 (volume.restrict Ω) :=
    ((memLp_d12Val hN u).mono_measure Measure.restrict_le_self).mono_exponent (two_le_d12Exp hN)
  have hexp_sub : 1 / (2 : ℝ) - 1 / TauCeti.sobolevConjugate N 2 = 1 / (N : ℝ) := by
    linarith [TauCeti.one_div_sobolevConjugate_add_one_div (n := N) zero_lt_two
      (two_lt_cast_of_three_le hN)]
  have hholder :=
    eLpNorm_two_restrict_le_l2star hN hΩ_bdd.measure_lt_top.ne hmem2.aestronglyMeasurable
  rw [hexp_sub, show eLpNorm (d12Val hN u) (d12Exp N) volume = ‖d12ValL hN u‖ₑ from by
    rw [Lp.eNorm_def]; exact congrArg (fun ν ↦ eLpNorm _ _ ν) (restrict_top_eq N).symm] at hholder
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩ_bdd.measure_lt_top.ne)) hholder
  rw [ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow, ← measureReal_def] at hreal
  have hlhs : ∫ x in Ω, (d12Val hN u x) ^ 2 =
      (eLpNorm (d12Val hN u) 2 (volume.restrict Ω)).toReal ^ 2 := by
    have h_toLp := hmem2.norm_toLp_sq; rw [Lp.norm_toLp] at h_toLp
    rw [h_toLp]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  rw [hlhs, ← d12_norm_sq_eq_integral]
  have hrpow_sq : ((volume.real Ω) ^ (1 / (N : ℝ))) ^ 2 =
      (volume.real Ω) ^ ((2 : ℝ) / (N : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (measureReal_nonneg (μ := volume) (s := Ω))]
    congr 1; ring
  have hsq : (eLpNorm (d12Val hN u) 2 (volume.restrict Ω)).toReal ^ 2 ≤
      ‖d12ValL hN u‖ ^ 2 * (volume.real Ω) ^ ((2 : ℝ) / (N : ℝ)) := by
    rw [← hrpow_sq, ← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  have hsob := mul_le_mul_of_nonneg_left (d12_sobolev_sq hN u)
    (Real.rpow_nonneg (measureReal_nonneg (μ := volume) (s := Ω)) ((2 : ℝ) / (N : ℝ)))
  linarith [hsq, hsob]

private theorem negSet_measurable {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) : MeasurableSet {x | V x < 0} :=
  (isOpen_lt hV.continuous continuous_const).measurableSet

/-- Integrability of `V⁻ u²` on `ℝ^N` for `u ∈ D^{1,2}(ℝ^N)` under `IsAdmissiblePot`. -/
theorem integrable_negPart_pot_mul_sq {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) (u : D12 N) :
    Integrable (fun x ↦ max (-V x) 0 * (d12Val hV.dim_ge u x) ^ 2) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ max (-V x) 0 * (d12Val hV.dim_ge u x) ^ 2) volume :=
    ((hV.continuous.neg.max continuous_const).aestronglyMeasurable).mul
      ((memLp_d12Val hV.dim_ge u).aestronglyMeasurable.pow 2)
  have hint_dom : Integrable ({x | V x < 0}.indicator fun y ↦
      hV.alpha * (d12Val hV.dim_ge u y) ^ 2) volume := by
    rw [integrable_indicator_iff (negSet_measurable hV)]
    exact (integrableOn_sq_d12_of_isBounded hV.dim_ge hV.isBounded_neg u).const_mul _
  refine hint_dom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
  by_cases hx : V x < 0
  · rw [indicator_of_mem hx, max_eq_left (neg_pos.mpr hx).le]
    exact mul_le_mul_of_nonneg_right
      (by linarith [hV.neg_alpha_le hx]) (sq_nonneg _)
  · rw [indicator_of_notMem hx, max_eq_right (neg_nonpos.mpr (not_lt.mp hx)), zero_mul]

/-- Estimate `∫ V⁻ u² ≤ α |{V < 0}|^{2/N} S_{N,2}² ‖u‖²` for `u ∈ D^{1,2}(ℝ^N)`. -/
theorem integral_negPart_pot_mul_sq_le {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) {α : ℝ} (hα0 : 0 ≤ α) (hαV : ∀ x, V x < 0 → -α ≤ V x)
    (u : D12 N) :
    ∫ x, max (-V x) 0 * (d12Val hV.dim_ge u x) ^ 2 ≤
      α * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) *
        TauCeti.sharpSobolevConst N 2 ^ 2 * ‖u‖ ^ 2 := by
  have hint_dom : Integrable
      ({x | V x < 0}.indicator fun y ↦ α * (d12Val hV.dim_ge u y) ^ 2) volume := by
    rw [integrable_indicator_iff (negSet_measurable hV)]
    exact (integrableOn_sq_d12_of_isBounded hV.dim_ge hV.isBounded_neg u).const_mul _
  have hle1 : ∫ x, max (-V x) 0 * (d12Val hV.dim_ge u x) ^ 2 ≤
      ∫ x, ({x | V x < 0}.indicator fun y ↦ α * (d12Val hV.dim_ge u y) ^ 2) x := by
    refine integral_mono (integrable_negPart_pot_mul_sq hV u) hint_dom fun x ↦ ?_
    by_cases hx : V x < 0
    · rw [indicator_of_mem hx, max_eq_left (neg_pos.mpr hx).le]
      exact mul_le_mul_of_nonneg_right (by linarith [hαV x hx]) (sq_nonneg _)
    · rw [indicator_of_notMem hx, max_eq_right (neg_nonpos.mpr (not_lt.mp hx)), zero_mul]
  rw [integral_indicator (negSet_measurable hV), integral_const_mul] at hle1
  have hle2 := mul_le_mul_of_nonneg_left
    (setIntegral_sq_le_d12_of_isBounded hV.dim_ge (negSet_measurable hV) hV.isBounded_neg u) hα0
  rw [← d12_norm_sq_eq_integral u] at hle2; linarith

/-- Estimate `∫ V⁻ u² ≤ (1 - hV.coercivityConst) ‖u‖²` for `u ∈ D^{1,2}(ℝ^N)`. -/
theorem integral_negPart_pot_mul_sq_le_default {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) (u : D12 N) :
    ∫ x, max (-V x) 0 * (d12Val hV.dim_ge u x) ^ 2 ≤
      (1 - hV.coercivityConst) * ‖u‖ ^ 2 := by
  simpa only [IsAdmissiblePot.coercivityConst, sub_sub_cancel] using
    integral_negPart_pot_mul_sq_le hV hV.alpha_nonneg (fun _ hx ↦ hV.neg_alpha_le hx) u

end AdmissiblePotential

end Papers.arxiv_2212_13300

end
