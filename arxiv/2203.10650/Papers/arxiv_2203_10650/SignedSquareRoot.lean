module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2203_10650.SpectralProduct
public import TauCeti.Analysis.InnerProductSpace.Modulus

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal

/-!
# Operator Cauchy Transforms, Aronszajn–Krein Formula, and Signed Self-Adjoint Square Roots
Perturbation theory of operator Cauchy transforms for rank-one perturbations and reconstruction of
compact self-adjoint square roots with prescribed eigenvalue signs, following Sections 4.1 and
4.2.1 of Zhehui Liang and Sergei Treil (`arXiv:2203.10650v1`),
proved under standard Lean axioms. Source discrepancies: None.
-/
public section
noncomputable section
namespace Papers.arxiv_2203_10650
open ContinuousLinearMap Filter
open scoped InnerProduct InnerProductSpace Ring Topology
section AlgebraAndSubspaces
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private lemma isUnit_neg_iff_ring {R : Type*} [Ring R] {a : R} : IsUnit (-a) ↔ IsUnit a :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by simp [hu]⟩, fun ⟨u, hu⟩ ↦ ⟨-u, by simp [← hu]⟩⟩
private lemma mul_ring_inverse_of_isUnit {R : Type*} [Ring R] {a : R} (ha : IsUnit a) :
    a * a⁻¹ʳ = 1 ∧ a⁻¹ʳ * a = 1 := by rcases ha with ⟨u, rfl⟩; simp
private lemma isUnit_mul_right_iff_of_isUnit {R : Type*} [Ring R] {a b : R} (ha : IsUnit a) :
    IsUnit (a * b) ↔ IsUnit b := by
  refine ⟨fun hab ↦ ?_, ha.mul⟩; rcases ha with ⟨u, rfl⟩; rcases hab with ⟨v, hv⟩
  exact ⟨u⁻¹ * v, by simp [Units.val_mul, ← mul_assoc, hv]⟩
private lemma ring_inverse_neg {R : Type*} [Ring R] (a : R) : (-a)⁻¹ʳ = -a⁻¹ʳ := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩; rw [← Units.val_neg u, Ring.inverse_unit, Ring.inverse_unit]
    change ↑((-u)⁻¹) = -(↑u⁻¹ : R); rw [inv_neg, Units.val_neg]
  · rw [Ring.inverse_non_unit _ ha, Ring.inverse_non_unit _ (mt isUnit_neg_iff_ring.mp ha),
      neg_zero]
/-- The rank-one perturbation $W^{\{\alpha\}} = W + \alpha p p^*$ of `W` along `p` (`α : ℝ`). -/
def rankOnePerturb (W : H →L[ℂ] H) (p : H) (α : ℝ) : H →L[ℂ] H :=
  W + (α : ℂ) • InnerProductSpace.rankOne ℂ p p
theorem rankOnePerturb_def (W : H →L[ℂ] H) (p : H) (α : ℝ) :
    rankOnePerturb W p α = W + (α : ℂ) • InnerProductSpace.rankOne ℂ p p := by rfl
@[simp, grind =] theorem rankOnePerturb_apply (W : H →L[ℂ] H) (p : H) (α : ℝ) (x : H) :
    rankOnePerturb W p α x = W x + (α : ℂ) • ⟪p, x⟫_ℂ • p := by simp [rankOnePerturb_def]
@[simp] theorem rankOnePerturb_zero (W : H →L[ℂ] H) (p : H) : rankOnePerturb W p 0 = W := by
  simp [rankOnePerturb_def]
/-- At `α = -1`, `rankOnePerturb W p (-1)` is $W_1 = W - p p^*$. -/
theorem rankOnePerturb_neg_one (W : H →L[ℂ] H) (p : H) :
    rankOnePerturb W p (-1) = W - InnerProductSpace.rankOne ℂ p p := by
  simp [rankOnePerturb_def, sub_eq_add_neg]
/-- Operator Cauchy transform $F(z) = \langle p, (W - z I)^{-1} p \rangle_{\mathbb{C}}$ of `W`. -/
def operatorCauchyTransform (W : H →L[ℂ] H) (p : H) (z : ℂ) : ℂ :=
  ⟪p, Ring.inverse (W - z • (1 : H →L[ℂ] H)) p⟫_ℂ
theorem operatorCauchyTransform_def (W : H →L[ℂ] H) (p : H) :
    operatorCauchyTransform W p = fun z ↦ ⟪p, Ring.inverse (W - z • (1 : H →L[ℂ] H)) p⟫_ℂ := by rfl
@[simp, grind =] theorem operatorCauchyTransform_apply (W : H →L[ℂ] H) (p : H) (z : ℂ) :
    operatorCauchyTransform W p z = ⟪p, Ring.inverse (W - z • (1 : H →L[ℂ] H)) p⟫_ℂ := by rfl
private lemma isUnit_sub_smul_iff_notMem_spectrum {W : H →L[ℂ] H} {z : ℂ} :
    IsUnit (W - z • (1 : H →L[ℂ] H)) ↔ z ∉ spectrum ℂ W := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, ← isUnit_neg_iff_ring, neg_sub]
private lemma inverse_sub_smul_eq_neg_resolvent (W : H →L[ℂ] H) (z : ℂ) :
    Ring.inverse (W - z • (1 : H →L[ℂ] H)) = -_root_.resolvent W z := by
  rw [_root_.resolvent, Algebra.algebraMap_eq_smul_one, ← neg_sub _ W, ring_inverse_neg]
private lemma mul_one_add_smul_eq_one {K : H →L[ℂ] H} {F a b : ℂ} (hKK : K * K = F • K)
    (hab : a + b + a * b * F = 0) : (1 + a • K) * (1 + b • K) = 1 := by
  calc (1 + a • K) * (1 + b • K) = 1 + a • K + b • K + (a * b) • (K * K) := by
        rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
          ← add_assoc]
    _ = 1 + (a + b + a * b * F) • K := by rw [hKK, smul_smul, add_smul, add_smul]; abel
    _ = 1 := by rw [hab, zero_smul, add_zero]
/-- **Sherman–Morrison invertibility criterion** for `rankOnePerturb W p α - z • 1`. -/
theorem isUnit_rankOnePerturb_sub_smul_iff {W : H →L[ℂ] H} (p : H) (α : ℝ) {z : ℂ}
    (hz : z ∉ spectrum ℂ W) : IsUnit (rankOnePerturb W p α - z • (1 : H →L[ℂ] H)) ↔
      1 + (α : ℂ) * operatorCauchyTransform W p z ≠ 0 := by
  let A := W - z • (1 : H →L[ℂ] H); let q := A⁻¹ʳ p; let c : ℂ := (α : ℂ)
  let K := InnerProductSpace.rankOne ℂ q p; let F : ℂ := operatorCauchyTransform W p z
  have hu : IsUnit A := isUnit_sub_smul_iff_notMem_spectrum.mpr hz
  have hAq : A q = p := DFunLike.congr_fun (mul_ring_inverse_of_isUnit hu).1 p
  have hKK : K * K = F • K := InnerProductSpace.rankOne_comp_rankOne q p q p
  have hrew : rankOnePerturb W p α - z • (1 : H →L[ℂ] H) = A * (1 + c • K) := by
    rw [show rankOnePerturb W p α - z • (1 : H →L[ℂ] H) = A + c • InnerProductSpace.rankOne ℂ p p
      by simp [rankOnePerturb_def, A, c, sub_eq_add_neg, add_right_comm]]
    rw [mul_add, mul_one, mul_smul_comm, mul_def, InnerProductSpace.comp_rankOne, hAq]
  rw [hrew, isUnit_mul_right_iff_of_isUnit hu]; constructor
  · intro huK hδ; have hq_ne : q ≠ 0 := fun hq0 ↦ one_ne_zero <| by
      have hF0 : operatorCauchyTransform W p z = 0 := by simp [q, A, hq0]
      rwa [hF0, mul_zero, add_zero] at hδ
    have hKq : (1 + c • K) q = 0 := by
      calc (1 + c • K) q = q + (c * ⟪p, q⟫_ℂ) • q := by simp [K, smul_smul]
        _ = (1 + (α : ℂ) * operatorCauchyTransform W p z) • q := by rw [add_smul, one_smul]; rfl
        _ = 0 := by rw [hδ, zero_smul]
    have hinv := (mul_ring_inverse_of_isUnit huK).2; exact hq_ne <| by
      calc q = (((1 + c • K)⁻¹ʳ) * (1 + c • K)) q := by rw [hinv]; rfl
        _ = 0 := by change ((1 + c • K)⁻¹ʳ) ((1 + c • K) q) = 0; rw [hKq, map_zero]
  · intro hδ; let δ : ℂ := 1 + c * F; have hδ' : δ ≠ 0 := hδ
    exact ⟨⟨1 + c • K, 1 + (-(c / δ)) • K,
      mul_one_add_smul_eq_one hKK (by dsimp [δ] at hδ' ⊢; field_simp [hδ']; ring),
      mul_one_add_smul_eq_one hKK (by dsimp [δ] at hδ' ⊢; field_simp [hδ']; ring)⟩, rfl⟩
/-- **Aronszajn–Krein formula**: $F^{\{\alpha\}}(z) = F(z) / (1 + \alpha F(z))$ off the spectra. -/
theorem operatorCauchyTransform_rankOnePerturb {W : H →L[ℂ] H} (p : H) (α : ℝ) {z : ℂ}
    (hz : z ∉ spectrum ℂ W) (hzα : z ∉ spectrum ℂ (rankOnePerturb W p α)) :
    1 + (α : ℂ) * operatorCauchyTransform W p z ≠ 0 ∧
      operatorCauchyTransform (rankOnePerturb W p α) p z =
        operatorCauchyTransform W p z / (1 + (α : ℂ) * operatorCauchyTransform W p z) := by
  have huα := isUnit_sub_smul_iff_notMem_spectrum.mpr hzα
  have hδ := (isUnit_rankOnePerturb_sub_smul_iff p α hz).mp huα; refine ⟨hδ, ?_⟩
  let A := W - z • (1 : H →L[ℂ] H); let Aα := rankOnePerturb W p α - z • (1 : H →L[ℂ] H)
  let q := A⁻¹ʳ p; let qα := Aα⁻¹ʳ p
  have hAq : A q = p := DFunLike.congr_fun
    (mul_ring_inverse_of_isUnit (isUnit_sub_smul_iff_notMem_spectrum.mpr hz)).1 p
  have hAα_qα : Aα qα = p := DFunLike.congr_fun (mul_ring_inverse_of_isUnit huα).1 p
  let F := operatorCauchyTransform W p z; let δ : ℂ := 1 + (α : ℂ) * F
  have hAα_smul : Aα (δ⁻¹ • q) = p := by
    have hcalc : Aα q = δ • p := by
      calc Aα q = A q + (α : ℂ) • ⟪p, q⟫_ℂ • p := by
            simp [Aα, A, rankOnePerturb_def, sub_apply, add_apply, smul_apply, sub_add_eq_add_sub]
        _ = δ • p := by rw [hAq, smul_smul, add_smul, one_smul]; rfl
    rw [map_smul, hcalc, inv_smul_smul₀ hδ]
  have hinv := (mul_ring_inverse_of_isUnit huα).2; have hqα_eq : qα = δ⁻¹ • q := by
    calc qα = (Aα⁻¹ʳ * Aα) qα := by rw [hinv]; rfl
      _ = Aα⁻¹ʳ (Aα (δ⁻¹ • q)) := by change Aα⁻¹ʳ (Aα qα) = _; rw [hAα_qα, hAα_smul]
      _ = δ⁻¹ • q := by change (Aα⁻¹ʳ * Aα) (δ⁻¹ • q) = _; rw [hinv]; rfl
  change ⟪p, qα⟫_ℂ = F / δ; rw [hqα_eq, inner_smul_right, div_eq_inv_mul]; rfl
/-- Specialization of Sherman–Morrison to $W_1 = W - p p^*$. -/
theorem isUnit_sub_rankOne_sub_smul_iff {W : H →L[ℂ] H} (p : H) {z : ℂ} (hz : z ∉ spectrum ℂ W) :
    IsUnit (W - InnerProductSpace.rankOne ℂ p p - z • (1 : H →L[ℂ] H)) ↔
      operatorCauchyTransform W p z ≠ 1 := by
  rw [← rankOnePerturb_neg_one, isUnit_rankOnePerturb_sub_smul_iff p (-1) hz]
  push_cast; rw [neg_one_mul, ← sub_eq_add_neg, sub_ne_zero, ne_comm]
/-- Specialization of Aronszajn–Krein to $W_1 = W - p p^*$: $F_1 = F / (1 - F)$. -/
theorem operatorCauchyTransform_sub_rankOne {W : H →L[ℂ] H} (p : H) {z : ℂ}
    (hz : z ∉ spectrum ℂ W) (hz₁ : z ∉ spectrum ℂ (W - InnerProductSpace.rankOne ℂ p p)) :
    1 - operatorCauchyTransform W p z ≠ 0 ∧
      operatorCauchyTransform (W - InnerProductSpace.rankOne ℂ p p) p z =
        operatorCauchyTransform W p z / (1 - operatorCauchyTransform W p z) := by
  rw [← rankOnePerturb_neg_one] at hz₁ ⊢
  simpa [sub_eq_add_neg] using operatorCauchyTransform_rankOnePerturb p (-1) hz hz₁
/-- Quotient form $F(z) / F_1(z) = 1 - F(z)$ of Aronszajn–Krein for $W_1 = W - p p^*$. -/
theorem div_operatorCauchyTransform_sub_rankOne {W : H →L[ℂ] H} (p : H) {z : ℂ}
    (hz : z ∉ spectrum ℂ W) (hz₁ : z ∉ spectrum ℂ (W - InnerProductSpace.rankOne ℂ p p))
    (hF : operatorCauchyTransform W p z ≠ 0) : operatorCauchyTransform W p z /
      operatorCauchyTransform (W - InnerProductSpace.rankOne ℂ p p) p z =
      1 - operatorCauchyTransform W p z := by
  rw [(operatorCauchyTransform_sub_rankOne p hz hz₁).2, div_div_cancel₀ hF]
private lemma mem_eigenspace_sub_rankOne_iff_of_notMem_spectrum {W : H →L[ℂ] H} {p : H} {z : ℂ}
    (hz : z ∉ spectrum ℂ W) (x : H) :
    x ∈ Module.End.eigenspace ((W - InnerProductSpace.rankOne ℂ p p) : Module.End ℂ H) z ↔
      x = ⟪p, x⟫_ℂ • Ring.inverse (W - z • (1 : H →L[ℂ] H)) p := by
  let A := W - z • (1 : H →L[ℂ] H)
  obtain ⟨hAB, hBA⟩ := mul_ring_inverse_of_isUnit (isUnit_sub_smul_iff_notMem_spectrum.mpr hz)
  rw [Module.End.mem_eigenspace_iff]; change W x - ⟪p, x⟫_ℂ • p = z • x ↔ x = ⟪p, x⟫_ℂ • A⁻¹ʳ p
  have hsub : (W x - ⟪p, x⟫_ℂ • p = z • x) ↔ A x = ⟪p, x⟫_ℂ • p := by
    change _ ↔ W x - z • x = _; rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm]
  rw [hsub]; refine ⟨fun hAx ↦ ?_, fun hx ↦ ?_⟩
  · calc x = (A⁻¹ʳ * A) x := by rw [hBA]; rfl
      _ = ⟪p, x⟫_ℂ • A⁻¹ʳ p := by change A⁻¹ʳ (A x) = _; rw [hAx, map_smul]
  · nth_rw 1 [hx]; rw [map_smul]; exact congrArg _ (DFunLike.congr_fun hAB p)
/-- For `z ∉ spectrum ℂ W`, `z` is an eigenvalue of $W_1 = W - p p^*$ iff `F(z) = 1`. -/
theorem hasEigenvalue_sub_rankOne_iff_of_notMem_spectrum {W : H →L[ℂ] H} {p : H} {z : ℂ}
    (hz : z ∉ spectrum ℂ W) :
    Module.End.HasEigenvalue ((W - InnerProductSpace.rankOne ℂ p p) : Module.End ℂ H) z ↔
      operatorCauchyTransform W p z = 1 := by
  let q := (W - z • (1 : H →L[ℂ] H))⁻¹ʳ p
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]; refine ⟨?_, fun hF1 ↦ ?_⟩
  · rintro ⟨x, hx, hx0⟩; have hxeq := (mem_eigenspace_sub_rankOne_iff_of_notMem_spectrum hz x).mp hx
    have hpx : ⟪p, x⟫_ℂ ≠ 0 := fun h0 ↦ hx0 (by rw [hxeq, h0, zero_smul])
    have hinner : ⟪p, x⟫_ℂ = ⟪p, x⟫_ℂ * operatorCauchyTransform W p z := by
      nth_rw 1 [hxeq]; rw [inner_smul_right]; rfl
    exact mul_left_cancel₀ hpx (by rw [← hinner, mul_one])
  · refine ⟨q, (mem_eigenspace_sub_rankOne_iff_of_notMem_spectrum hz q).mpr ?_,
      fun h0 ↦ one_ne_zero (hF1.symm.trans (by simp [q, h0]))⟩
    change q = operatorCauchyTransform W p z • q; rw [hF1, one_smul]
/-- Every eigenvalue `z ∉ spectrum ℂ W` of $W_1 = W - p p^*$ is geometrically simple. -/
theorem finrank_eigenspace_sub_rankOne_eq_one_of_notMem_spectrum {W : H →L[ℂ] H} {p : H} {z : ℂ}
    (hz : z ∉ spectrum ℂ W)
    (heig : Module.End.HasEigenvalue ((W - InnerProductSpace.rankOne ℂ p p) : Module.End ℂ H) z) :
    Module.finrank ℂ
      (Module.End.eigenspace ((W - InnerProductSpace.rankOne ℂ p p) : Module.End ℂ H) z) = 1 := by
  have hF1 := (hasEigenvalue_sub_rankOne_iff_of_notMem_spectrum hz).mp heig
  let q := (W - z • (1 : H →L[ℂ] H))⁻¹ʳ p
  have hq0 : q ≠ 0 := fun h0 ↦ one_ne_zero (hF1.symm.trans (by simp [q, h0]))
  have hspan : Module.End.eigenspace ((W - InnerProductSpace.rankOne ℂ p p) : Module.End ℂ H) z =
      Submodule.span ℂ {q} := by
    ext x; rw [mem_eigenspace_sub_rankOne_iff_of_notMem_spectrum hz, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨⟪p, x⟫_ℂ, hx.symm⟩, fun ⟨c, hx⟩ ↦ ?_⟩; subst hx
    change c • q = ⟪p, c • q⟫_ℂ • q; rw [inner_smul_right]
    change c • q = (c * operatorCauchyTransform W p z) • q; rw [hF1, mul_one]
  rw [hspan, finrank_span_singleton hq0]
/-- If `ker W = ⊥`, then `finrank ℂ (ker (W - rankOne ℂ p p)) ≤ 1`. -/
theorem finrank_ker_sub_rankOne_le_one {W : H →L[ℂ] H} (p : H)
    (hker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥) :
    Module.finrank ℂ (LinearMap.ker ((W - InnerProductSpace.rankOne ℂ p p) : H →ₗ[ℂ] H)) ≤ 1 := by
  let K := LinearMap.ker ((W - InnerProductSpace.rankOne ℂ p p) : H →ₗ[ℂ] H)
  let φ : K →ₗ[ℂ] ℂ := (innerSL ℂ p).toLinearMap.comp K.subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; have hpv : ⟪p, v.1⟫_ℂ = 0 := hv
    have hvK : W v.1 - ⟪p, v.1⟫_ℂ • p = 0 := LinearMap.mem_ker.mp v.2
    rw [hpv, zero_smul, sub_zero] at hvK; exact Subtype.ext ((Submodule.eq_bot_iff _).mp hker _ hvK)
  have : FiniteDimensional ℂ K := FiniteDimensional.of_injective φ hinj
  simpa using LinearMap.finrank_le_finrank_of_injective hinj
/-- Range bridge $R^{-1} p \in \mathrm{ran}\, R \iff p \in \mathrm{ran}\, R^2$ when `ker R = ⊥`. -/
theorem mem_range_iff_mem_range_sq_of_apply_eq {R : H →L[ℂ] H}
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥) {p q : H} (hq : R q = p) :
    q ∈ LinearMap.range (R : H →ₗ[ℂ] H) ↔ p ∈ LinearMap.range ((R ^ 2) : H →ₗ[ℂ] H) := by
  have hinj : Function.Injective R := LinearMap.ker_eq_bot.mp hker
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩⟩
  · change R f = q at hf; change (R ^ 2) f = p; rw [sq, mul_apply_eq_comp, hf, hq]
  · change (R ^ 2) f = p at hf; rw [sq, mul_apply_eq_comp, ← hq] at hf; exact hinj hf
/-- Closed spectral subspace spanned by the eigenspaces of `W` at `(ν k ^ 2 : ℂ)` for `ν k < 0`. -/
def negSpectralSubspace (W : H →L[ℂ] H) (ν : ℕ → ℝ) : Submodule ℂ H := (⨆ k ∈ {k : ℕ | ν k < 0},
  Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ)).topologicalClosure
theorem negSpectralSubspace_def (W : H →L[ℂ] H) (ν : ℕ → ℝ) :
    negSpectralSubspace W ν = (⨆ k ∈ {k : ℕ | ν k < 0},
      Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ)).topologicalClosure := by rfl
@[simp, grind =] theorem mem_negSpectralSubspace_iff (W : H →L[ℂ] H) (ν : ℕ → ℝ) (x : H) :
    x ∈ negSpectralSubspace W ν ↔ x ∈ (⨆ k ∈ {k : ℕ | ν k < 0},
      Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ)).topologicalClosure := by rfl
/-- `negSpectralSubspace W ν` is closed in `H`. -/
theorem isClosed_negSpectralSubspace (W : H →L[ℂ] H) (ν : ℕ → ℝ) :
    IsClosed (negSpectralSubspace W ν : Set H) := Submodule.isClosed_topologicalClosure _
private lemma reflection_comp_self (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    (1 - (2 : ℂ) • M.starProjection) ∘L (1 - (2 : ℂ) • M.starProjection) = 1 := by
  have hidem : M.starProjection ∘L M.starProjection = _ := M.isIdempotentElem_starProjection.eq
  ext x; have hx : M.starProjection (M.starProjection x) = _ := DFunLike.congr_fun hidem x
  simp only [comp_apply, sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul, hx]; module
private lemma starProjection_congr {M₁ M₂ : Submodule ℂ H}
    [M₁.HasOrthogonalProjection] [M₂.HasOrthogonalProjection]
    (h : M₁ = M₂) (y : H) : M₁.starProjection y = M₂.starProjection y := by subst h; congr
end AlgebraAndSubspaces
section CompleteHilbertSpace
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
/-- If `W` is self-adjoint, every rank-one perturbation `rankOnePerturb W p α` is self-adjoint. -/
theorem isSelfAdjoint_rankOnePerturb {W : H →L[ℂ] H} (hW : IsSelfAdjoint W) (p : H) (α : ℝ) :
    IsSelfAdjoint (rankOnePerturb W p α) := by
  rw [rankOnePerturb_def]; refine hW.add ?_
  rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal, star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne]
/-- No point with nonzero imaginary part belongs to the spectrum of a self-adjoint operator `W`. -/
theorem notMem_spectrum_of_isSelfAdjoint_of_im_ne_zero {W : H →L[ℂ] H} (hW : IsSelfAdjoint W)
    {z : ℂ} (hz : z.im ≠ 0) : z ∉ spectrum ℂ W := fun h ↦ hz (hW.im_eq_zero_of_mem_spectrum h)
/-- For self-adjoint `W` and `z.im ≠ 0`, `W - z • 1` is a unit in `H →L[ℂ] H`. -/
theorem isUnit_sub_smul_of_isSelfAdjoint_of_im_ne_zero {W : H →L[ℂ] H} (hW : IsSelfAdjoint W)
    {z : ℂ} (hz : z.im ≠ 0) : IsUnit (W - z • (1 : H →L[ℂ] H)) :=
  isUnit_sub_smul_iff_notMem_spectrum.mpr (notMem_spectrum_of_isSelfAdjoint_of_im_ne_zero hW hz)
/-- `operatorCauchyTransform W p` is holomorphic outside `spectrum ℂ W`. -/
theorem differentiableOn_operatorCauchyTransform (W : H →L[ℂ] H) (p : H) :
    DifferentiableOn ℂ (operatorCauchyTransform W p) (spectrum ℂ W)ᶜ := by
  intro z hz; refine DifferentiableAt.differentiableWithinAt ?_
  have hres :=
    (spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.mp hz)).differentiableAt
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ p).comp (ContinuousLinearMap.apply ℂ H p)
  have hfun : operatorCauchyTransform W p = fun w : ℂ ↦ -L (_root_.resolvent W w) := by
    ext w; simp [L, operatorCauchyTransform_apply, inverse_sub_smul_eq_neg_resolvent]
  rw [hfun]; exact (L.differentiableAt.comp z hres).neg
/-- Conjugate symmetry $F(\overline{z}) = \overline{F(z)}$ for self-adjoint `W` off `spectrum`. -/
theorem operatorCauchyTransform_conj {W : H →L[ℂ] H} (hW : IsSelfAdjoint W) (p : H) {z : ℂ}
    (hz : z ∉ spectrum ℂ W) : starRingEnd ℂ z ∉ spectrum ℂ W ∧
      operatorCauchyTransform W p (starRingEnd ℂ z) =
        starRingEnd ℂ (operatorCauchyTransform W p z) := by
  let A := W - z • (1 : H →L[ℂ] H); have hu : IsUnit A := isUnit_sub_smul_iff_notMem_spectrum.mpr hz
  have hstarA : star A = W - (starRingEnd ℂ z) • (1 : H →L[ℂ] H) := by
    simp [A, star_sub, hW.star_eq, star_smul]
  refine ⟨isUnit_sub_smul_iff_notMem_spectrum.mp (hstarA ▸ hu.star), ?_⟩; rcases hu with ⟨u, hu_eq⟩
  have hinv_star : Ring.inverse (star A) = (Ring.inverse A)† := by
    rw [← hu_eq, Ring.inverse_unit]
    let v : (H →L[ℂ] H)ˣ := ⟨star (u : H →L[ℂ] H), star (↑u⁻¹ : H →L[ℂ] H),
      by rw [← star_mul, Units.inv_mul, star_one], by rw [← star_mul, Units.mul_inv, star_one]⟩
    change Ring.inverse v.val = (↑u⁻¹ : H →L[ℂ] H)†; rw [Ring.inverse_unit]; exact star_eq_adjoint _
  rw [operatorCauchyTransform_apply, ← hstarA, hinv_star, adjoint_inner_right,
    ← inner_conj_symm, operatorCauchyTransform_apply]
/-- Identity $\mathrm{Im}\, F(z) = (\mathrm{Im}\, z) \|(W - z I)^{-1} p\|^2$ off `spectrum ℂ W`. -/
theorem im_operatorCauchyTransform_eq {W : H →L[ℂ] H} (hW : IsSelfAdjoint W) (p : H) {z : ℂ}
    (hz : z ∉ spectrum ℂ W) : (operatorCauchyTransform W p z).im =
      z.im * ‖Ring.inverse (W - z • (1 : H →L[ℂ] H)) p‖ ^ 2 := by
  let A := W - z • (1 : H →L[ℂ] H); let q := A⁻¹ʳ p
  have hp_eq : p = W q - z • q := (DFunLike.congr_fun
    (mul_ring_inverse_of_isUnit (isUnit_sub_smul_iff_notMem_spectrum.mpr hz)).1 p).symm
  have hWq_im : (⟪W q, q⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp <| by
    rw [inner_conj_symm]; nth_rw 1 [← hW.adjoint_eq]; exact adjoint_inner_right W q q
  have hqq : ⟪q, q⟫_ℂ = ((‖q‖ * ‖q‖ : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, sq, ← Complex.ofReal_mul]
  change (⟪p, q⟫_ℂ).im = z.im * ‖q‖ ^ 2
  rw [hp_eq, inner_sub_left, inner_smul_left, hqq]; simp [hWq_im, sq]
/-- For self-adjoint `W`, nonzero `p`, and `0 < z.im`, `0 < (operatorCauchyTransform W p z).im`. -/
theorem im_operatorCauchyTransform_pos {W : H →L[ℂ] H} (hW : IsSelfAdjoint W) {p : H}
    (hp : p ≠ 0) {z : ℂ} (hz : 0 < z.im) : 0 < (operatorCauchyTransform W p z).im := by
  have hz_not := notMem_spectrum_of_isSelfAdjoint_of_im_ne_zero hW hz.ne'
  rw [im_operatorCauchyTransform_eq hW p hz_not]
  have hu := isUnit_sub_smul_iff_notMem_spectrum.mpr hz_not
  have hq_ne : (W - z • (1 : H →L[ℂ] H))⁻¹ʳ p ≠ 0 := fun hq0 ↦ hp <| by
    have hAq := DFunLike.congr_fun (mul_ring_inverse_of_isUnit hu).1 p
    change (W - z • (1 : H →L[ℂ] H)) ((W - z • (1 : H →L[ℂ] H))⁻¹ʳ p) = p at hAq
    rw [hq0, map_zero] at hAq; exact hAq.symm
  exact mul_pos hz (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq_ne))
/-- For self-adjoint `W`, `operatorCauchyTransform W p` is Herglotz on the upper half-plane. -/
theorem isHerglotzUpperHalfPlane_operatorCauchyTransform {W : H →L[ℂ] H} (hW : IsSelfAdjoint W)
    (p : H) : IsHerglotzUpperHalfPlane (operatorCauchyTransform W p) := by
  rw [isHerglotzUpperHalfPlane_iff]; refine ⟨(differentiableOn_operatorCauchyTransform W p).mono
    fun z hz ↦ notMem_spectrum_of_isSelfAdjoint_of_im_ne_zero hW hz.ne', fun z hz ↦ ?_⟩
  rw [im_operatorCauchyTransform_eq hW p (notMem_spectrum_of_isSelfAdjoint_of_im_ne_zero hW hz.ne')]
  exact mul_nonneg hz.le (sq_nonneg _)
/-- `operatorCauchyTransform W p` vanishes at infinity along `Bornology.cobounded ℂ`. -/
theorem tendsto_operatorCauchyTransform_cobounded (W : H →L[ℂ] H) (p : H) :
    Tendsto (operatorCauchyTransform W p) (Bornology.cobounded ℂ) (𝓝 0) := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ p).comp (ContinuousLinearMap.apply ℂ H p)
  have hfun : operatorCauchyTransform W p = fun z : ℂ ↦ -L (_root_.resolvent W z) := by
    ext z; simp [L, operatorCauchyTransform_apply, inverse_sub_smul_eq_neg_resolvent]
  rw [hfun, show (0 : ℂ) = -L 0 by rw [map_zero, neg_zero]]
  exact ((L.continuous.tendsto 0).comp (spectrum.resolvent_tendsto_cobounded W)).neg
/-- The positive square root `W.posSqrt` of a positive compact operator `W` is compact. -/
theorem isCompactOperator_posSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W)
    (hW_comp : IsCompactOperator W) : IsCompactOperator W.posSqrt := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall W.posSqrt.toLinearMap
    one_pos).mpr (isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_closure.mpr
      (Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_), isClosed_closure.isComplete⟩)
  have htb :=
    totallyBounded_closure.mp (hW_comp.isCompact_closure_image_closedBall 1).totallyBounded
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (ε ^ 2 / 3) (by positivity)
  choose f hf_ball hf_eq using fun y (hy : y ∈ t) ↦ ht_sub hy; have : Finite t := ht_fin
  refine ⟨(fun y : t ↦ W.posSqrt (f y.1 y.2)) '' Set.univ,
    (Set.finite_univ (α := t)).image _, fun _ ⟨x, hx, hxeq⟩ ↦ ?_⟩
  subst hxeq; rcases Set.mem_iUnion₂.mp (ht_cov ⟨x, hx, rfl⟩) with ⟨y, hy, hdist⟩
  refine Set.mem_iUnion₂.mpr ⟨W.posSqrt (f y hy), ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩, ?_⟩
  let u := x - f y hy
  rw [Metric.mem_ball, dist_eq_norm]; change ‖W.posSqrt x - W.posSqrt (f y hy)‖ < ε; rw [← map_sub]
  rw [Metric.mem_ball, ← hf_eq y hy, dist_eq_norm] at hdist
  change ‖W x - W (f y hy)‖ < ε ^ 2 / 3 at hdist; rw [← map_sub] at hdist
  have hu2 : ‖u‖ ≤ 2 := by
    linarith [norm_sub_le x (f y hy), show ‖x‖ ≤ 1 by simpa using hx,
      show ‖f y hy‖ ≤ 1 by simpa using hf_ball y hy]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  calc ‖W.posSqrt u‖ ^ 2 = RCLike.re ⟪W u, u⟫_ℂ := norm_posSqrt_apply_sq hW_pos u
    _ ≤ ‖W u‖ * ‖u‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ < ε ^ 2 := by nlinarith [norm_nonneg (W u), norm_nonneg u, sq_pos_of_pos hε]
instance instHasOrthogonalProjectionNegSpectralSubspace (W : H →L[ℂ] H) (ν : ℕ → ℝ) :
    (negSpectralSubspace W ν).HasOrthogonalProjection :=
  have : CompleteSpace (negSpectralSubspace W ν) :=
    (isClosed_negSpectralSubspace W ν).completeSpace_coe; inferInstance
/-- The signed self-adjoint square root $R = (I - 2 P_-) W^{1/2}$ of `W` with signs from `ν`. -/
def signedPosSqrt (W : H →L[ℂ] H) (ν : ℕ → ℝ) : H →L[ℂ] H :=
  (1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection) ∘L W.posSqrt
theorem signedPosSqrt_def (W : H →L[ℂ] H) (ν : ℕ → ℝ) : signedPosSqrt W ν =
    (1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection) ∘L W.posSqrt := by rfl
@[simp, grind =] theorem signedPosSqrt_apply (W : H →L[ℂ] H) (ν : ℕ → ℝ) (x : H) :
    signedPosSqrt W ν x =
      W.posSqrt x - (2 : ℂ) • (negSpectralSubspace W ν).starProjection (W.posSqrt x) := by
  simp [signedPosSqrt_def]
private lemma isSelfAdjoint_starProjection_sub (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    IsSelfAdjoint M.starProjection := by
  rw [isSelfAdjoint_iff']; ext x; refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right]; exact M.inner_starProjection_left_eq_right y x
private lemma isSelfAdjoint_reflection (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    IsSelfAdjoint (1 - (2 : ℂ) • M.starProjection) := by
  refine IsSelfAdjoint.sub (IsSelfAdjoint.one _) ?_; rw [isSelfAdjoint_iff, star_smul]
  rw [Complex.star_def, map_ofNat]; exact congrArg _ (isSelfAdjoint_starProjection_sub M).star_eq
private lemma posSqrt_apply_of_sq_eigenspace {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) {s : ℝ}
    (hs : 0 ≤ s) {x : H} (hx : W x = (s ^ 2 : ℂ) • x) : W.posSqrt x = (s : ℂ) • x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hx0 : x ∈ W.ker := by simpa [LinearMap.mem_ker] using hx
    rw [← ker_posSqrt hW_pos] at hx0; simpa using hx0
  · let y : H := W.posSqrt x - (s : ℂ) • x
    have hy_eig : W.posSqrt y = -((s : ℂ) • y) := eq_neg_of_add_eq_zero_left <| by
      rw [show y = W.posSqrt x - (s : ℂ) • x from rfl, map_sub, map_smul,
        posSqrt_posSqrt_apply hW_pos, smul_sub, smul_smul, ← sq, hx]; abel
    have hin : RCLike.re ⟪W.posSqrt y, y⟫_ℂ = -(s * ‖y‖ ^ 2) := by
      rw [hy_eig, inner_neg_left, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, sq, ← Complex.ofReal_mul]; simp [sq]
    have hy0 : ‖y‖ ^ 2 = 0 := le_antisymm
      (by nlinarith [(isPositive_posSqrt W).re_inner_nonneg_left y, sq_nonneg ‖y‖]) (sq_nonneg ‖y‖)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy0))
private lemma posSqrt_mem_negSpectralSubspace {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ)
    {x : H} (hx : x ∈ negSpectralSubspace W ν) : W.posSqrt x ∈ negSpectralSubspace W ν := by
  let S₀ := ⨆ k ∈ {k : ℕ | ν k < 0}, Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ)
  have hmap₀ : S₀ ≤ (negSpectralSubspace W ν).comap W.posSqrt.toLinearMap := by
    refine iSup₂_le fun k hk u hu ↦ ?_
    have hWu : W u = (((|ν k| : ℝ) : ℂ) ^ 2) • u := by
      rw [← Complex.ofReal_pow, sq_abs (ν k), Complex.ofReal_pow]
      exact Module.End.mem_eigenspace_iff.mp hu
    change W.posSqrt u ∈ negSpectralSubspace W ν
    rw [posSqrt_apply_of_sq_eigenspace hW_pos (abs_nonneg (ν k)) hWu]
    exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
      (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | ν j < 0}) ↦
        Module.End.eigenspace (W : Module.End ℂ H) (ν j ^ 2 : ℂ)) k hk hu))
  exact (S₀.topologicalClosure_minimal hmap₀
    ((isClosed_negSpectralSubspace W ν).preimage W.posSqrt.continuous)) hx
private lemma starProjection_negSpectralSubspace_comm_posSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W)
    (ν : ℕ → ℝ) : (negSpectralSubspace W ν).starProjection ∘L W.posSqrt =
      W.posSqrt ∘L (negSpectralSubspace W ν).starProjection := by
  let M := negSpectralSubspace W ν; let P := M.starProjection
  have hM_orth : ∀ y ∈ Mᗮ, W.posSqrt y ∈ Mᗮ := fun y hy ↦ by
    rw [Submodule.mem_orthogonal] at hy ⊢; intro u hu
    rw [← (isSelfAdjoint_posSqrt W).adjoint_eq, adjoint_inner_right]
    exact hy (W.posSqrt u) (posSqrt_mem_negSpectralSubspace hW_pos ν hu)
  ext x; have h1 : P (W.posSqrt (P x)) = W.posSqrt (P x) := M.starProjection_eq_self_iff.mpr
    (posSqrt_mem_negSpectralSubspace hW_pos ν (Submodule.starProjection_apply_mem M x))
  have h2 : P (W.posSqrt (x - P x)) = 0 := M.starProjection_apply_eq_zero_iff.mpr
    (hM_orth _ (Submodule.sub_starProjection_mem_orthogonal x))
  calc P (W.posSqrt x) = P (W.posSqrt (P x + (x - P x))) := by rw [add_sub_cancel]
    _ = W.posSqrt (P x) := by rw [map_add, map_add, h1, h2, add_zero]
private lemma reflection_comm_posSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ) :
    (1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection) ∘L W.posSqrt =
      W.posSqrt ∘L (1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection) := by
  have hcomm := starProjection_negSpectralSubspace_comm_posSqrt hW_pos ν
  ext x; have hx := DFunLike.congr_fun hcomm x
  simp only [comp_apply, sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul] at hx ⊢
  rw [hx]
/-- For `0 ≤ W`, `signedPosSqrt W ν` is self-adjoint. -/
theorem isSelfAdjoint_signedPosSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ) :
    IsSelfAdjoint (signedPosSqrt W ν) := by
  rw [isSelfAdjoint_iff', signedPosSqrt_def, adjoint_comp, adjoint_posSqrt, ← star_eq_adjoint,
    (isSelfAdjoint_reflection (negSpectralSubspace W ν)).star_eq,
    ← reflection_comm_posSqrt hW_pos ν]
/-- For `0 ≤ W`, `(signedPosSqrt W ν) ∘L (signedPosSqrt W ν) = W`. -/
@[simp] theorem signedPosSqrt_comp_self {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ) :
    signedPosSqrt W ν ∘L signedPosSqrt W ν = W := by
  let J := 1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection
  calc signedPosSqrt W ν ∘L signedPosSqrt W ν
      = J ∘L (W.posSqrt ∘L J) ∘L W.posSqrt := by simp [signedPosSqrt_def, J, comp_assoc]
    _ = (J ∘L J) ∘L (W.posSqrt ∘L W.posSqrt) := by
        rw [← reflection_comm_posSqrt hW_pos ν]; simp [J, comp_assoc]
    _ = W := by rw [reflection_comp_self _, one_def, id_comp, posSqrt_comp_posSqrt hW_pos]
/-- For `0 ≤ W`, `(signedPosSqrt W ν) ^ 2 = W`. -/
@[simp] theorem signedPosSqrt_sq {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ) :
    signedPosSqrt W ν ^ 2 = W := by rw [sq, mul_def, signedPosSqrt_comp_self hW_pos]
/-- For positive compact `W`, `signedPosSqrt W ν` is a compact operator. -/
theorem isCompactOperator_signedPosSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W)
    (hW_comp : IsCompactOperator W) (ν : ℕ → ℝ) : IsCompactOperator (signedPosSqrt W ν) := by
  have hcomp : ((signedPosSqrt W ν : H →L[ℂ] H) : H → H) =
      ((1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection) : H →L[ℂ] H) ∘ W.posSqrt := by
    ext x; rw [signedPosSqrt_def]; rfl
  exact hcomp ▸ (isCompactOperator_posSqrt hW_pos hW_comp).clm_comp _
/-- The operator modulus of `signedPosSqrt W ν` is `W.posSqrt`. -/
@[simp] theorem modulus_signedPosSqrt (W : H →L[ℂ] H) (ν : ℕ → ℝ) :
    (signedPosSqrt W ν).modulus = W.posSqrt := by
  symm; rw [eq_modulus_iff]; refine ⟨isPositive_posSqrt W, ?_⟩
  let J := 1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection
  have hJ_adj : J† = J := star_eq_adjoint J ▸ (isSelfAdjoint_reflection _).star_eq
  rw [signedPosSqrt_def, adjoint_comp, ← comp_assoc, comp_assoc (W.posSqrt†) (J†) J,
    adjoint_posSqrt, hJ_adj, reflection_comp_self (negSpectralSubspace W ν), one_def, comp_id]
/-- For `0 ≤ W`, `ker (signedPosSqrt W ν) = ker W`. -/
@[simp] theorem ker_signedPosSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ) :
    LinearMap.ker (signedPosSqrt W ν : H →ₗ[ℂ] H) = LinearMap.ker (W : H →ₗ[ℂ] H) := by
  rw [← ker_modulus (signedPosSqrt W ν), modulus_signedPosSqrt, ker_posSqrt hW_pos]
/-- Action of `signedPosSqrt W ν` on each eigenspace of `W` at `(ν k ^ 2 : ℂ)`. -/
theorem signedPosSqrt_apply_of_mem_eigenspace {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (k : ℕ) {x : H}
    (hx : x ∈ Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ)) :
    signedPosSqrt W ν x = (ν k : ℂ) • x := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  have hWx : W x = (((|ν k| : ℝ) : ℂ) ^ 2) • x := by
    rw [← Complex.ofReal_pow, sq_abs (ν k), Complex.ofReal_pow]
    exact Module.End.mem_eigenspace_iff.mp hx
  have hsqrt := posSqrt_apply_of_sq_eigenspace hW_pos (abs_nonneg (ν k)) hWx
  rcases lt_trichotomy (ν k) 0 with hk_neg | hk_zero | hk_pos
  · have hx_mem : x ∈ negSpectralSubspace W ν := Submodule.le_topologicalClosure _
      (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | ν j < 0}) ↦
        Module.End.eigenspace (W : Module.End ℂ H) (ν j ^ 2 : ℂ)) k hk_neg hx)
    have hP := (negSpectralSubspace W ν).starProjection_eq_self_iff.mpr hx_mem
    rw [signedPosSqrt_apply, hsqrt, map_smul, hP, abs_of_neg hk_neg]; push_cast; module
  · rw [hk_zero] at hsqrt ⊢; simp [signedPosSqrt_apply, hsqrt]
  · have hle : negSpectralSubspace W ν ≤ (Submodule.span ℂ {x})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun j hj v hv ↦ ?_)
        (Submodule.isClosed_orthogonal _); rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hjk : j ≠ k := fun h ↦ by subst h; exact lt_asymm hj hk_pos
      have hneq : (ν j ^ 2 : ℂ) ≠ (ν k ^ 2 : ℂ) := fun h ↦ hjk <| hν_inj <|
        Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using h)
      have hWv : W v = (ν j ^ 2 : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
      have hWx' : W x = (ν k ^ 2 : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
      have heq : ((ν j ^ 2 : ℂ) - (ν k ^ 2 : ℂ)) * ⟪v, x⟫_ℂ = 0 := by
        rw [sub_mul]; refine sub_eq_zero.mpr ?_
        calc (ν j ^ 2 : ℂ) * ⟪v, x⟫_ℂ = ⟪W v, x⟫_ℂ := by
              rw [hWv, inner_smul_left, ← Complex.ofReal_pow, Complex.conj_ofReal]
          _ = (ν k ^ 2 : ℂ) * ⟪v, x⟫_ℂ := by
              rw [← hW_sa.adjoint_eq, adjoint_inner_left, hWx', inner_smul_right]
      exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hneq)
    have hx_orth : x ∈ (negSpectralSubspace W ν)ᗮ := (Submodule.mem_orthogonal _ _).mpr fun u hu ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu)
    have hP := (negSpectralSubspace W ν).starProjection_apply_eq_zero_iff.mpr hx_orth
    rw [signedPosSqrt_apply, hsqrt, map_smul, hP, abs_of_pos hk_pos]; simp
/-- `(ν k : ℂ)`-eigenspace of `signedPosSqrt W ν` equals `(ν k ^ 2 : ℂ)`-eigenspace of `W`. -/
theorem eigenspace_signedPosSqrt_eq {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (k : ℕ) :
    Module.End.eigenspace (signedPosSqrt W ν : Module.End ℂ H) (ν k : ℂ) =
      Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ) := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ Module.End.mem_eigenspace_iff.mpr
    (signedPosSqrt_apply_of_mem_eigenspace hW_pos hν_inj k hx)⟩
  have hRx : signedPosSqrt W ν x = (ν k : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
  rw [Module.End.mem_eigenspace_iff]; change W x = (ν k ^ 2 : ℂ) • x
  rw [← signedPosSqrt_comp_self hW_pos ν, comp_apply, hRx, map_smul, hRx, smul_smul, sq]
/-- `signedPosSqrt W ν` has nonzero eigenvalues `ν` when `W` has nonzero eigenvalues `ν^2`. -/
theorem hasNonzeroEigenvalues_signedPosSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hW_eig : HasNonzeroEigenvalues W (fun k : ℕ ↦ ν k ^ 2)) :
    HasNonzeroEigenvalues (signedPosSqrt W ν) ν := by
  rw [hasNonzeroEigenvalues_iff] at hW_eig ⊢; intro z hz; refine ⟨fun heig ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heig)
    have hRx : signedPosSqrt W ν x = z • x := Module.End.mem_eigenspace_iff.mp hx
    have hWx : W x = (z ^ 2) • x := by
      rw [← signedPosSqrt_comp_self hW_pos ν, comp_apply, hRx, map_smul, hRx, smul_smul, sq]
    obtain ⟨k, hk⟩ := (hW_eig (z ^ 2) (pow_ne_zero 2 hz)).mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hWx, hx0⟩)
    have hxW : x ∈ Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ) := by
      rw [← Complex.ofReal_pow, ← hk]; exact Module.End.mem_eigenspace_iff.mpr hWx
    have hRx' := signedPosSqrt_apply_of_mem_eigenspace hW_pos hν_inj k hxW
    have hsub : (z - (ν k : ℂ)) • x = 0 := by rw [sub_smul, ← hRx, ← hRx', sub_self]
    exact ⟨k, sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx0)⟩
  · rintro ⟨k, rfl⟩; rw [Module.End.hasEigenvalue_iff, eigenspace_signedPosSqrt_eq hW_pos hν_inj k]
    have hz2 : ((ν k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hν_ne k))
    rw [← Module.End.hasEigenvalue_iff, ← Complex.ofReal_pow]; exact (hW_eig _ hz2).mpr ⟨k, rfl⟩
/-- `signedPosSqrt W ν` has simple nonzero eigenvalues `ν` when `W` has simple `ν^2`. -/
theorem hasSimpleNonzeroEigenvalues_signedPosSqrt {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ ν k ^ 2)) :
    HasSimpleNonzeroEigenvalues (signedPosSqrt W ν) ν := by
  have hneig := hasNonzeroEigenvalues_signedPosSqrt hW_pos hν_inj hν_ne hW_eig.hasNonzeroEigenvalues
  rw [hasSimpleNonzeroEigenvalues_iff]; refine ⟨hneig, fun z hz heig ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (hasNonzeroEigenvalues_iff.mp hneig z hz).mp heig
  rw [eigenspace_signedPosSqrt_eq hW_pos hν_inj k, ← Complex.ofReal_pow]
  have hz2 : ((ν k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hν_ne k))
  exact hW_eig.finrank_eigenspace_eq_one hz2
    ((hasNonzeroEigenvalues_iff.mp hW_eig.hasNonzeroEigenvalues _ hz2).mpr ⟨k, rfl⟩)
omit [CompleteSpace H] in
private lemma apply_eq_smul_of_sq_apply_eq {R : H →L[ℂ] H} {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hR_eig : HasNonzeroEigenvalues R ν) (k : ℕ) {x : H}
    (hR2x : (R ^ 2) x = (ν k ^ 2 : ℂ) • x) : R x = (ν k : ℂ) • x := by
  let y : H := R x - (ν k : ℂ) • x
  have hRy : R y = -(ν k : ℂ) • y := by
    rw [show y = R x - (ν k : ℂ) • x from rfl, map_sub, map_smul, ← mul_apply_eq_comp, ← sq,
      hR2x, neg_smul, smul_sub, smul_smul, ← sq]; abel
  by_contra hy_ne; have hy0 : y ≠ 0 := fun h0 ↦ hy_ne (sub_eq_zero.mp h0)
  have hnz : -(ν k : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hν_ne k))
  obtain ⟨j, hj⟩ := (hasNonzeroEigenvalues_iff.mp hR_eig _ hnz).mp
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hRy, hy0⟩)
  have hreal : -ν k = ν j := Complex.ofReal_injective (by simpa using hj)
  have hsq : ν k ^ 2 = ν j ^ 2 := by rw [← hreal]; ring
  have hkj : k = j := hν_inj hsq; subst hkj; exact hν_ne k (by linarith)
/-- **Uniqueness of the signed self-adjoint square root** with `R ^ 2 = W` and signs `ν`. -/
theorem eq_signedPosSqrt_of_sq_eq {W R : H →L[ℂ] H} (hW_pos : 0 ≤ W)
    (hW_comp : IsCompactOperator W) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hW_eig : HasNonzeroEigenvalues W (fun k : ℕ ↦ ν k ^ 2))
    (hR_sa : IsSelfAdjoint R) (hR_sq : R ^ 2 = W) (hR_eig : HasNonzeroEigenvalues R ν) :
    R = signedPosSqrt W ν := by
  have hW_norm : IsStarNormal W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint.isStarNormal
  let D : H →L[ℂ] H := R - signedPosSqrt W ν
  have hker_le : (⨆ μ : ℂ, Module.End.eigenspace (W : Module.End ℂ H) μ) ≤ D.ker := by
    refine iSup_le fun μ x hx ↦ ?_; change R x - signedPosSqrt W ν x = 0
    by_cases hx0 : x = 0; · simp [hx0]
    by_cases hμ0 : μ = 0
    · subst hμ0; have hWx : W x = 0 := by simpa using Module.End.mem_eigenspace_iff.mp hx
      have hRx_sq : ‖R x‖ ^ 2 = 0 := by
        rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H]; nth_rw 1 [← hR_sa.adjoint_eq]
        rw [adjoint_inner_left, ← mul_apply_eq_comp, ← sq, hR_sq, hWx, inner_zero_right, map_zero]
      have hSx : signedPosSqrt W ν x = 0 :=
        LinearMap.mem_ker.mp ((ker_signedPosSqrt hW_pos ν).symm ▸ hWx)
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hRx_sq), hSx, sub_self]
    · obtain ⟨k, rfl⟩ := (hasNonzeroEigenvalues_iff.mp hW_eig μ hμ0).mp
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩)
      have hx' : x ∈ Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ) := by
        simpa only [Complex.ofReal_pow] using hx
      have hR2x : (R ^ 2) x = (ν k ^ 2 : ℂ) • x := hR_sq ▸ Module.End.mem_eigenspace_iff.mp hx'
      rw [apply_eq_smul_of_sq_apply_eq hν_inj hν_ne hR_eig k hR2x,
        signedPosSqrt_apply_of_mem_eigenspace hW_pos hν_inj k hx', sub_self]
  have htop : (⨆ μ : ℂ, Module.End.eigenspace (W : Module.End ℂ H) μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr
      (hW_norm.orthogonalComplement_iSup_eigenspaces_eq_bot hW_comp)
  have hD_top : D.ker = ⊤ := top_unique <| htop ▸
    Submodule.topologicalClosure_minimal _ hker_le D.isClosed_ker
  ext x; exact sub_eq_zero.mp (Submodule.eq_top_iff'.mp hD_top x)
/-- **Existence and uniqueness of the signed self-adjoint square root.** -/
theorem existsUnique_selfAdjoint_sq_eq_of_eigenvalues {W : H →L[ℂ] H} (hW_pos : 0 ≤ W)
    (hW_comp : IsCompactOperator W) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ ν k ^ 2)) :
    ∃! R : H →L[ℂ] H, IsSelfAdjoint R ∧ R ^ 2 = W ∧ HasNonzeroEigenvalues R ν :=
  ⟨signedPosSqrt W ν, ⟨isSelfAdjoint_signedPosSqrt hW_pos ν, signedPosSqrt_sq hW_pos ν,
    hasNonzeroEigenvalues_signedPosSqrt hW_pos hν_inj hν_ne hW_eig.hasNonzeroEigenvalues⟩,
    fun _ ⟨hsa, hsq, heig⟩ ↦ eq_signedPosSqrt_of_sq_eq hW_pos hW_comp hν_inj hν_ne
      hW_eig.hasNonzeroEigenvalues hsa hsq heig⟩
/-- **Existence and uniqueness with compactness and simplicity.** -/
theorem existsUnique_selfAdjoint_compact_sq_eq_of_simpleEigenvalues {W : H →L[ℂ] H}
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ ν k ^ 2)) : ∃! R : H →L[ℂ] H,
      IsSelfAdjoint R ∧ IsCompactOperator R ∧ R ^ 2 = W ∧ HasSimpleNonzeroEigenvalues R ν :=
  ⟨signedPosSqrt W ν, ⟨isSelfAdjoint_signedPosSqrt hW_pos ν,
    isCompactOperator_signedPosSqrt hW_pos hW_comp ν, signedPosSqrt_sq hW_pos ν,
    hasSimpleNonzeroEigenvalues_signedPosSqrt hW_pos hν_inj hν_ne hW_eig⟩,
    fun _ ⟨hsa, _, hsq, heig⟩ ↦ eq_signedPosSqrt_of_sq_eq hW_pos hW_comp hν_inj hν_ne
      hW_eig.hasNonzeroEigenvalues hsa hsq heig.hasNonzeroEigenvalues⟩
/-- Self-adjoint `R` with nonzero eigenvalues `ν` has `R ^ 2` with nonzero eigenvalues `ν^2`. -/
theorem HasNonzeroEigenvalues.sq {R : H →L[ℂ] H} {ν : ℕ → ℝ} (hR_sa : IsSelfAdjoint R)
    (hν_ne : ∀ k : ℕ, ν k ≠ 0) (hR_eig : HasNonzeroEigenvalues R ν) :
    HasNonzeroEigenvalues (R ^ 2) (fun k : ℕ ↦ ν k ^ 2) := by
  rw [hasNonzeroEigenvalues_iff]; intro z hz; refine ⟨fun heig2 ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heig2)
    have hR2x : (R ^ 2) x = z • x := Module.End.mem_eigenspace_iff.mp hx
    have hinner : starRingEnd ℂ z * (‖x‖ : ℂ) ^ 2 = (‖R x‖ : ℂ) ^ 2 := by
      have h := congrArg (fun u ↦ ⟪u, x⟫_ℂ) hR2x
      rw [_root_.sq, mul_apply_eq_comp, ← hR_sa.adjoint_eq, adjoint_inner_left, hR_sa.adjoint_eq,
        inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal] at h; exact h.symm
    have hRx0 : R x ≠ 0 := fun h0 ↦ by simp [h0, hz, hx0] at hinner
    have hx_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0)
    let w : ℂ := ((‖R x‖ / ‖x‖ : ℝ) : ℂ); have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr
      (div_ne_zero (norm_ne_zero_iff.mpr hRx0) (norm_ne_zero_iff.mpr hx0))
    have hw_sq : w ^ 2 = z := by
      have hcz : starRingEnd ℂ z = w ^ 2 := by
        dsimp [w]; rw [Complex.ofReal_div, div_pow]
        exact eq_div_of_mul_eq (pow_ne_zero 2 hx_ne) hinner
      have hw_conj : starRingEnd ℂ (w ^ 2) = w ^ 2 := by dsimp [w]; simp
      exact (show z = w ^ 2 by simpa [hw_conj] using congrArg (starRingEnd ℂ) hcz).symm
    by_cases hwx : R x = w • x
    · obtain ⟨k, hk⟩ := (hasNonzeroEigenvalues_iff.mp hR_eig w hw_ne).mp
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hwx, hx0⟩)
      exact ⟨k, by rw [← hw_sq, hk, Complex.ofReal_pow]⟩
    · let y : H := R x - w • x
      have hRy : R y = (-w) • y := by
        rw [show y = R x - w • x from rfl, map_sub, map_smul, ← mul_apply_eq_comp, ← _root_.sq,
          hR2x, ← hw_sq, neg_smul, smul_sub, smul_smul, ← _root_.sq]; abel
      obtain ⟨k, hk⟩ := (hasNonzeroEigenvalues_iff.mp hR_eig (-w) (neg_ne_zero.mpr hw_ne)).mp
        (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr hRy, sub_ne_zero.mpr hwx⟩)
      exact ⟨k, by rw [← hw_sq, ← neg_sq, hk, Complex.ofReal_pow]⟩
  · rintro ⟨k, rfl⟩
    have heigR := (hasNonzeroEigenvalues_iff.mp hR_eig (ν k : ℂ)
      (Complex.ofReal_ne_zero.mpr (hν_ne k))).mpr ⟨k, rfl⟩
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heigR)
    have hRu : R u = (ν k : ℂ) • u := Module.End.mem_eigenspace_iff.mp hu
    have hR2u : (R ^ 2) u = ((ν k ^ 2 : ℝ) : ℂ) • u := by
      rw [_root_.sq, mul_apply_eq_comp, hRu, map_smul, hRu, smul_smul, Complex.ofReal_pow,
        _root_.sq]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hR2u, hu0⟩
/-- Self-adjoint `R` with simple nonzero eigenvalues `ν` has `R ^ 2` with simple `ν^2`. -/
theorem HasSimpleNonzeroEigenvalues.sq {R : H →L[ℂ] H} {ν : ℕ → ℝ} (hR_sa : IsSelfAdjoint R)
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hR_eig : HasSimpleNonzeroEigenvalues R ν) :
    HasSimpleNonzeroEigenvalues (R ^ 2) (fun k : ℕ ↦ ν k ^ 2) := by
  have hneig := hR_eig.hasNonzeroEigenvalues.sq hR_sa hν_ne
  rw [hasSimpleNonzeroEigenvalues_iff]; refine ⟨hneig, fun z hz heig ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (hasNonzeroEigenvalues_iff.mp hneig z hz).mp heig
  have heq_eig : Module.End.eigenspace ((R ^ 2 : H →L[ℂ] H) : Module.End ℂ H) ((ν k ^ 2 : ℝ) : ℂ) =
      Module.End.eigenspace (R : Module.End ℂ H) (ν k : ℂ) := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hR2x : (R ^ 2) x = (ν k ^ 2 : ℂ) • x := by
        rw [← Complex.ofReal_pow]; exact Module.End.mem_eigenspace_iff.mp hx
      exact Module.End.mem_eigenspace_iff.mpr
        (apply_eq_smul_of_sq_apply_eq hν_inj hν_ne hR_eig.hasNonzeroEigenvalues k hR2x)
    · have hRx : R x = (ν k : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
      rw [Module.End.mem_eigenspace_iff]; change (R ^ 2) x = ((ν k ^ 2 : ℝ) : ℂ) • x
      rw [_root_.sq, mul_apply_eq_comp, hRx, map_smul, hRx, smul_smul, Complex.ofReal_pow,
        _root_.sq]
  rw [show Module.End.eigenspace (↑(R ^ 2) : Module.End ℂ H) ((ν k ^ 2 : ℝ) : ℂ) =
      Module.End.eigenspace (R : Module.End ℂ H) (ν k : ℂ) from heq_eig]
  have hnk : (ν k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hν_ne k)
  exact hR_eig.finrank_eigenspace_eq_one hnk
    ((hasNonzeroEigenvalues_iff.mp hR_eig.hasNonzeroEigenvalues (ν k : ℂ) hnk).mpr ⟨k, rfl⟩)
private lemma sq_nonneg_of_isSelfAdjoint {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) : 0 ≤ R ^ 2 := by
  have hpos : (R† ∘L R).IsPositive := isPositive_adjoint_comp_self R
  rwa [hR.adjoint_eq, ← mul_def, ← sq, ← nonneg_iff_isPositive] at hpos
/-- Recovering a compact self-adjoint operator `R` from `R ^ 2` and `ν`. -/
theorem signedPosSqrt_sq_self {R : H →L[ℂ] H} (hR_sa : IsSelfAdjoint R)
    (hR_comp : IsCompactOperator R) {ν : ℕ → ℝ}
    (hν_inj : Function.Injective (fun k : ℕ ↦ ν k ^ 2)) (hν_ne : ∀ k : ℕ, ν k ≠ 0)
    (hR_eig : HasNonzeroEigenvalues R ν) : signedPosSqrt (R ^ 2) ν = R := by
  have hW_comp : IsCompactOperator ((R ^ 2 : H →L[ℂ] H) : H → H) := by
    have hfun : ((R ^ 2 : H →L[ℂ] H) : H → H) = R ∘ R := by ext x; simp [sq, mul_apply_eq_comp]
    rw [hfun]; exact hR_comp.clm_comp R
  exact (eq_signedPosSqrt_of_sq_eq (sq_nonneg_of_isSelfAdjoint hR_sa) hW_comp hν_inj hν_ne
    (hR_eig.sq hR_sa hν_ne) hR_sa rfl hR_eig).symm
/-- `signedPosSqrt` commutes with conjugation by any unitary equivalence `U : H ≃ₗᵢ[ℂ] H'`. -/
theorem signedPosSqrt_conj (U : H ≃ₗᵢ[ℂ] H') {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ) :
    signedPosSqrt ((U : H →L[ℂ] H') ∘L W ∘L (U.symm : H' →L[ℂ] H)) ν =
      (U : H →L[ℂ] H') ∘L signedPosSqrt W ν ∘L (U.symm : H' →L[ℂ] H) := by
  let W' : H' →L[ℂ] H' := (U : H →L[ℂ] H') ∘L W ∘L (U.symm : H' →L[ℂ] H)
  have heig_map : ∀ z : ℂ, Module.End.eigenspace (W' : Module.End ℂ H') z =
      (Module.End.eigenspace (W : Module.End ℂ H) z).map (U.toLinearEquiv : H →ₗ[ℂ] H') := by
    intro z; ext y; simp only [Module.End.mem_eigenspace_iff, Submodule.mem_map]
    refine ⟨fun hy ↦ ⟨U.symm y, by simpa [W', map_smul] using congrArg U.symm hy,
      U.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩; subst hxy
    change U (W (U.symm (U x))) = z • U x
    rw [U.symm_apply_apply, ← map_smul U]; exact congrArg U hx
  have hneg_map : negSpectralSubspace W' ν =
      (negSpectralSubspace W ν).map (U.toLinearEquiv : H →ₗ[ℂ] H') := by
    let S₀ := ⨆ k ∈ {k : ℕ | ν k < 0}, Module.End.eigenspace (W : Module.End ℂ H) (ν k ^ 2 : ℂ)
    have hS₀_map : (⨆ k ∈ {k : ℕ | ν k < 0},
        Module.End.eigenspace (W' : Module.End ℂ H') (ν k ^ 2 : ℂ)) =
          S₀.map (U.toLinearEquiv : H →ₗ[ℂ] H') := by simp_rw [heig_map, S₀, Submodule.map_iSup]
    rw [negSpectralSubspace_def, negSpectralSubspace_def, hS₀_map]
    exact SetLike.coe_injective (U.toHomeomorph.image_closure (S₀ : Set H)).symm
  have hproj_conj : (negSpectralSubspace W' ν).starProjection =
      (U : H →L[ℂ] H') ∘L (negSpectralSubspace W ν).starProjection ∘L (U.symm : H' →L[ℂ] H) := by
    ext y; rw [starProjection_congr hneg_map y, Submodule.starProjection_map_apply]; rfl
  rw [signedPosSqrt_def, show ((U : H →L[ℂ] H') ∘L W ∘L (U.symm : H' →L[ℂ] H)) = W' from rfl,
    hproj_conj, posSqrt_conj U hW_pos, signedPosSqrt_def]; ext y; simp [sub_apply, smul_apply]
/-- Unitary equivalence of positive triples `(W, W₁, p)` lifts to `signedPosSqrt`. -/
theorem areTriplesUnitarilyEquivalent_signedPosSqrt {W W₁ : H →L[ℂ] H} {p : H}
    {W' W₁' : H' →L[ℂ] H'} {p' : H'} (hW : 0 ≤ W) (hW₁ : 0 ≤ W₁) (lam μ : ℕ → ℝ)
    (h : AreTriplesUnitarilyEquivalent W W₁ p W' W₁' p') :
    AreTriplesUnitarilyEquivalent (signedPosSqrt W lam) (signedPosSqrt W₁ μ) p
      (signedPosSqrt W' lam) (signedPosSqrt W₁' μ) p' := by
  rw [areTriplesUnitarilyEquivalent_iff] at h ⊢; rcases h with ⟨U, rfl, rfl, rfl⟩
  exact ⟨U, signedPosSqrt_conj U hW lam, signedPosSqrt_conj U hW₁ μ, rfl⟩
/-- Unitary equivalence of `(R, R₁, p)` implies unitary equivalence of `(R ^ 2, R₁ ^ 2, p)`. -/
theorem AreTriplesUnitarilyEquivalent.sq {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    {R R₁ : E →L[ℂ] E} {p : E} {R' R₁' : E' →L[ℂ] E'} {p' : E'}
    (h : AreTriplesUnitarilyEquivalent R R₁ p R' R₁' p') :
    AreTriplesUnitarilyEquivalent (R ^ 2) (R₁ ^ 2) p (R' ^ 2) (R₁' ^ 2) p' := by
  rw [areTriplesUnitarilyEquivalent_iff] at h ⊢; rcases h with ⟨U, rfl, rfl, rfl⟩
  exact ⟨U, by ext; simp [_root_.sq], by ext; simp [_root_.sq], rfl⟩
/-- Compact self-adjoint triples with eigenvalues `lam`, `μ` are equivalent iff their squares are.
-/
theorem areTriplesUnitarilyEquivalent_iff_sq {R R₁ : H →L[ℂ] H} {p : H}
    {R' R₁' : H' →L[ℂ] H'} {p' : H'} {lam μ : ℕ → ℝ}
    (hlam_inj : Function.Injective (fun k : ℕ ↦ lam k ^ 2)) (hlam_ne : ∀ k : ℕ, lam k ≠ 0)
    (hμ_inj : Function.Injective (fun k : ℕ ↦ μ k ^ 2)) (hμ_ne : ∀ k : ℕ, μ k ≠ 0)
    (hR : IsSelfAdjoint R) (hR_comp : IsCompactOperator R) (hR_eig : HasNonzeroEigenvalues R lam)
    (hR₁ : IsSelfAdjoint R₁) (hR₁_comp : IsCompactOperator R₁)
    (hR₁_eig : HasNonzeroEigenvalues R₁ μ) (hR' : IsSelfAdjoint R')
    (hR'_comp : IsCompactOperator R') (hR'_eig : HasNonzeroEigenvalues R' lam)
    (hR₁' : IsSelfAdjoint R₁') (hR₁'_comp : IsCompactOperator R₁')
    (hR₁'_eig : HasNonzeroEigenvalues R₁' μ) :
    AreTriplesUnitarilyEquivalent R R₁ p R' R₁' p' ↔
      AreTriplesUnitarilyEquivalent (R ^ 2) (R₁ ^ 2) p (R' ^ 2) (R₁' ^ 2) p' := by
  refine ⟨AreTriplesUnitarilyEquivalent.sq, fun hsq ↦ ?_⟩
  have h := areTriplesUnitarilyEquivalent_signedPosSqrt (sq_nonneg_of_isSelfAdjoint hR)
    (sq_nonneg_of_isSelfAdjoint hR₁) lam μ hsq
  rwa [signedPosSqrt_sq_self hR hR_comp hlam_inj hlam_ne hR_eig,
    signedPosSqrt_sq_self hR₁ hR₁_comp hμ_inj hμ_ne hR₁_eig,
    signedPosSqrt_sq_self hR' hR'_comp hlam_inj hlam_ne hR'_eig,
    signedPosSqrt_sq_self hR₁' hR₁'_comp hμ_inj hμ_ne hR₁'_eig] at h
/-- Range equivalence `range (signedPosSqrt W ν) = range W.posSqrt` for `0 ≤ W`. -/
theorem mem_range_signedPosSqrt_iff {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) (ν : ℕ → ℝ) (p : H) :
    p ∈ LinearMap.range (signedPosSqrt W ν : H →ₗ[ℂ] H) ↔
      p ∈ LinearMap.range (W.posSqrt : H →ₗ[ℂ] H) := by
  let J := 1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection
  have hcomm : signedPosSqrt W ν = W.posSqrt ∘L J := reflection_comm_posSqrt hW_pos ν
  have hJJ : J ∘L J = 1 := reflection_comp_self (negSpectralSubspace W ν)
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨J q, ?_⟩, fun ⟨q₀, hq₀⟩ ↦ ⟨J q₀, ?_⟩⟩
  · change W.posSqrt (J q) = p; rwa [← comp_apply, ← hcomm]
  · change signedPosSqrt W ν (J q₀) = p; rw [hcomm, comp_apply]
    exact (congrArg W.posSqrt (DFunLike.congr_fun hJJ q₀)).trans hq₀
/-- Norm equality $\|R^{-1} p\| = \|W^{-1/2} p\|$ when `ker W = ⊥`. -/
theorem norm_eq_of_signedPosSqrt_apply_eq {W : H →L[ℂ] H} (hW_pos : 0 ≤ W)
    (hker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥) (ν : ℕ → ℝ) {p q q₀ : H}
    (hq : signedPosSqrt W ν q = p) (hq₀ : W.posSqrt q₀ = p) : ‖q‖ = ‖q₀‖ := by
  let J := 1 - (2 : ℂ) • (negSpectralSubspace W ν).starProjection
  have hcomm : signedPosSqrt W ν = W.posSqrt ∘L J := reflection_comm_posSqrt hW_pos ν
  have hker_sqrt : LinearMap.ker (W.posSqrt : H →ₗ[ℂ] H) = ⊥ := by rwa [ker_posSqrt hW_pos]
  have hinj : Function.Injective W.posSqrt := LinearMap.ker_eq_bot.mp hker_sqrt
  have hJq : J q = q₀ := hinj (by rw [← comp_apply, ← hcomm, hq, hq₀])
  rw [← hJq]; have hJ_adj : J† = J := by
    rw [← star_eq_adjoint]; exact (isSelfAdjoint_reflection (negSpectralSubspace W ν)).star_eq
  have hnorm_sq : ‖J q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H, ← adjoint_inner_right, hJ_adj,
      ← comp_apply, reflection_comp_self, one_apply_eq_self,
      ← @InnerProductSpace.norm_sq_eq_re_inner ℂ H]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hnorm_sq.symm
end CompleteHilbertSpace
end Papers.arxiv_2203_10650
end
