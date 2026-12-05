module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sibaprasad Barik, Bappa Bisai, "A
   generalization of Ando's dilation, and isometric dilations for a class of tuples of
   $q$-commuting contractions", arXiv:2210.10617, https://arxiv.org/abs/2210.10617. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10617.Defs
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Explicit $\widetilde{Q}$-Commuting Isometric Dilation for Pairs of $Q$-Commuting Contractions

This module formalizes Theorem 2.1 of `arXiv:2210.10617v1` under standard
Lean axioms: every pair $(T_1, T_2)$ of $Q$-commuting contractions on a complex Hilbert space $H$
(for a unitary $Q \in \mathcal{B}(H)$) admits an explicit $\widetilde{Q}$-commuting isometric
co-extension dilation $(V_1, V_2)$ on $K = H \oplus \ell^2(\mathbb{N}, H \oplus H)$ with
$\widetilde{Q}|_H = Q$ and $H$ reducing for $\widetilde{Q}$.

## Main declarations

- `Papers.arxiv_2210_10617.exists_opQCommuting_isometric_dilation_left`: Case I
  ($T_1 T_2 = Q T_2 T_1$).
- `Papers.arxiv_2210_10617.exists_opQCommuting_isometric_dilation_mid`: Case II
  ($T_1 T_2 = T_2 Q T_1$).
- `Papers.arxiv_2210_10617.exists_opQCommuting_isometric_dilation_right`: Case III
  ($T_1 T_2 = T_2 T_1 Q$).
- `Papers.arxiv_2210_10617.exists_opQCommuting_isometric_dilation`: unified Theorem 2.1 for
  `IsOpQCommuting Q T₁ T₂`.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Theorem 2.1 (`\label{Qcommdil}`, lines 243–436): Cases I, II, III and unified statement.
  - Line 232: co-extension property $V_i^*|_H = T_i^*$ for $i = 1, 2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal

universe u

section HilbertHelpers

private lemma mem_unitary_clm_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : E →L[ℂ] E} :
    U ∈ unitary (E →L[ℂ] E) ↔ U† ∘L U = 1 ∧ U ∘L U† = 1 := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def]

private lemma adjoint_linearIsometryEquiv {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E) :
    (U : E →L[ℂ] E)† = (U.symm : E →L[ℂ] E) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ
  rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]

private lemma linearIsometryEquiv_mem_unitary {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E) :
    (U : E →L[ℂ] E) ∈ unitary (E →L[ℂ] E) := by
  rw [mem_unitary_clm_iff, adjoint_linearIsometryEquiv]
  constructor
  · ext x; exact U.symm_apply_apply x
  · ext x; exact U.apply_symm_apply x

private noncomputable def unitaryToLIE {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Q : E →L[ℂ] E} (hQ : Q ∈ unitary (E →L[ℂ] E)) : E ≃ₗᵢ[ℂ] E :=
  Unitary.linearIsometryEquiv ⟨Q, hQ⟩

private lemma unitaryToLIE_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Q : E →L[ℂ] E} (hQ : Q ∈ unitary (E →L[ℂ] E)) (x : E) :
    unitaryToLIE hQ x = Q x :=
  rfl

private lemma lie_mul_apply {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (e₁ e₂ : E ≃ₗᵢ[ℂ] E) (x : E) : (e₁ * e₂) x = e₁ (e₂ x) :=
  rfl

private lemma lie_inv_apply {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) (x : E) : e⁻¹ x = e.symm x :=
  rfl

private lemma lie_inv_apply_self {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) (x : E) : e⁻¹ (e x) = x :=
  e.symm_apply_apply x

private lemma lie_apply_inv_self {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) (x : E) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x

private noncomputable def withLpInl (H B : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] : H →ₗᵢ[ℂ] WithLp 2 (H × B) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (H × B)).symm.toLinearMap.comp (LinearMap.inl ℂ H B)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖WithLp.toLp 2 (x, (0 : B))‖ ^ 2 = ‖x‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp

private noncomputable def shiftStep {E : Type*} [NormedAddCommGroup E]
    (e : E) (f : lp (fun _ : ℕ ↦ E) 2) : lp (fun _ : ℕ ↦ E) 2 :=
  ⟨fun | 0 => e | k + 1 => f k, memℓp_gen <| (summable_nat_add_iff 1).mp <| by
    simpa using (lp.memℓp f).summable (by norm_num)⟩

private lemma norm_shiftStep_sq {E : Type*} [NormedAddCommGroup E]
    (e : E) (f : lp (fun _ : ℕ ↦ E) 2) : ‖shiftStep e f‖ ^ 2 = ‖e‖ ^ 2 + ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (lp.memℓp (shiftStep e f)).summable hp
  have hn := lp.norm_rpow_eq_tsum hp (shiftStep e f)
  have hf := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs hn hf
  rw [hn, hs.tsum_eq_zero_add]
  change ‖e‖ ^ 2 + ∑' b, ‖f b‖ ^ 2 = ‖e‖ ^ 2 + ‖f‖ ^ 2
  rw [← hf]

private lemma lp_norm_sq_summable {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : Summable (fun n ↦ ‖f n‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable (by norm_num)

private noncomputable def pairLpFwd {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) (k : ℕ) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (f (2 * k), f (2 * k + 1))

private lemma pairLpFwd_mem {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : Memℓp (pairLpFwd f) 2 := memℓp_gen <| by
  have hsum := lp_norm_sq_summable f
  simpa [ENNReal.toReal_ofNat, Real.rpow_two, pairLpFwd, WithLp.prod_norm_sq_eq_of_L2] using
    (hsum.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ by omega)).add
      (hsum.comp_injective (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega))

private noncomputable def pairLpBwd {E : Type*} [NormedAddCommGroup E]
    (g : lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2) (n : ℕ) : E :=
  if n % 2 = 0 then (g (n / 2)).fst else (g (n / 2)).snd

private lemma pairLpBwd_mem {E : Type*} [NormedAddCommGroup E]
    (g : lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2) : Memℓp (pairLpBwd g) 2 := memℓp_gen <| by
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum : Summable (fun k ↦ ‖(g k).fst‖ ^ 2 + ‖(g k).snd‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2] using
      (lp.memℓp g).summable (by norm_num)
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ le_add_of_nonneg_right (by positivity)) hsum).congr fun k ↦ by
      simp [pairLpBwd]).even_add_odd
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ le_add_of_nonneg_left (by positivity)) hsum).congr fun k ↦ by
        simp [pairLpBwd, Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div])

private noncomputable def pairLpFun {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2 :=
  ⟨pairLpFwd f, pairLpFwd_mem f⟩

private lemma pairLpFwd_norm_sq {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : ‖pairLpFun f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (pairLpFun f)
  have h2 := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hsum := lp_norm_sq_summable f
  have heven := hsum.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ by omega)
  have hodd := hsum.comp_injective (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)
  have hcoe : ∀ i, ‖pairLpFun f i‖ ^ 2 = ‖f (2 * i)‖ ^ 2 + ‖f (2 * i + 1)‖ ^ 2 := fun i ↦ by
    change ‖WithLp.toLp 2 (f (2 * i), f (2 * i + 1))‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hadd := heven.tsum_add hodd
  dsimp only [Function.comp_def] at hadd
  calc ‖pairLpFun f‖ ^ 2 = ∑' i, ‖pairLpFun f i‖ ^ 2 := h1
    _ = ∑' i, (‖f (2 * i)‖ ^ 2 + ‖f (2 * i + 1)‖ ^ 2) := tsum_congr hcoe
    _ = (∑' i, ‖f (2 * i)‖ ^ 2) + ∑' i, ‖f (2 * i + 1)‖ ^ 2 := hadd
    _ = ∑' n, ‖f n‖ ^ 2 := (heven.hasSum.even_add_odd hodd.hasSum).tsum_eq.symm
    _ = ‖f‖ ^ 2 := h2.symm

private noncomputable def pairLpEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    lp (fun _ : ℕ ↦ E) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2 where
  toFun := pairLpFun
  invFun g := ⟨pairLpBwd g, pairLpBwd_mem g⟩
  left_inv f := by
    ext n; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [pairLpFun, pairLpFwd, pairLpBwd]
    · simp [pairLpFun, pairLpFwd, pairLpBwd, Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div]
  right_inv g := by
    ext k; exact WithLp.ofLp_injective 2 (Prod.ext (by simp [pairLpFun, pairLpFwd, pairLpBwd])
      (by simp [pairLpFun, pairLpFwd, pairLpBwd, Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div]))
  map_add' _ _ := by ext; exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  map_smul' _ _ := by ext; exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (pairLpFwd_norm_sq f)

private noncomputable def lpSeqEquiv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Φ : ℕ → W ≃ₗᵢ[ℂ] W) : lp (fun _ : ℕ ↦ W) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ W) 2 where
  toFun g := ⟨fun k ↦ Φ k (g k), memℓp_gen <| by
    simpa [(Φ _).norm_map] using (lp.memℓp g).summable (by norm_num)⟩
  invFun g := ⟨fun k ↦ (Φ k).symm (g k), memℓp_gen <| by
    simpa [(Φ _).symm.norm_map] using (lp.memℓp g).summable (by norm_num)⟩
  left_inv g := by ext k; exact (Φ k).symm_apply_apply (g k)
  right_inv g := by ext k; exact (Φ k).apply_symm_apply (g k)
  map_add' g₁ g₂ := by ext k; exact map_add (Φ k) (g₁ k) (g₂ k)
  map_smul' c g := by ext k; exact map_smul (Φ k) c (g k)
  norm_map' g := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    let g' : lp (fun _ : ℕ ↦ W) 2 := ⟨fun k ↦ Φ k (g k), memℓp_gen
      (by simpa [(Φ _).norm_map] using (lp.memℓp g).summable (by norm_num))⟩
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g'
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    exact h1.trans ((tsum_congr fun k ↦ by change ‖Φ k (g k)‖ ^ 2 = ‖g k‖ ^ 2; simp).trans
      h2.symm)

private lemma lpSeqEquiv_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Φ : ℕ → W ≃ₗᵢ[ℂ] W) (g : lp (fun _ : ℕ ↦ W) 2) (k : ℕ) :
    lpSeqEquiv Φ g k = Φ k (g k) :=
  rfl

private lemma lpSeqEquiv_symm_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Φ : ℕ → W ≃ₗᵢ[ℂ] W) (g : lp (fun _ : ℕ ↦ W) 2) (k : ℕ) :
    (lpSeqEquiv Φ).symm g k = (Φ k)⁻¹ (g k) :=
  rfl

end HilbertHelpers

section UnitaryExtensionOnG

private noncomputable def isomEquivBetweenRangeClosures {H W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (F₁ F₂ : H →L[ℂ] W) (hF_norm : ∀ h : H, ‖F₁ h‖ = ‖F₂ h‖) :
    { G₀ : F₁.range.topologicalClosure ≃ₗᵢ[ℂ] F₂.range.topologicalClosure //
      ∀ h : H, (G₀ ⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩ : W) = F₂ h } := by
  classical
  let M₁ := F₁.range.topologicalClosure
  let M₂ := F₂.range.topologicalClosure
  let _ : CompleteSpace M₁ := F₁.range.isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace M₂ := F₂.range.isClosed_topologicalClosure.completeSpace_coe
  let pick : F₁.range → H := fun y ↦ (LinearMap.mem_range.mp y.2).choose
  have hpick : ∀ y : F₁.range, F₁ (pick y) = y := fun y ↦ (LinearMap.mem_range.mp y.2).choose_spec
  have hF₂_eq : ∀ h₁ h₂, F₁ h₁ = F₁ h₂ → F₂ h₁ = F₂ h₂ := fun h₁ h₂ eq ↦ sub_eq_zero.mp <|
    norm_eq_zero.mp <| by rw [← map_sub, ← hF_norm, map_sub, eq, sub_self, norm_zero]
  let gPre : F₁.range →ₗ[ℂ] M₂ :=
    { toFun := fun y ↦ ⟨F₂ (pick y), Submodule.le_topologicalClosure _
        (LinearMap.mem_range.mpr ⟨pick y, rfl⟩)⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change F₂ (pick (y₁ + y₂)) = F₂ (pick y₁) + F₂ (pick y₂)
        rw [← map_add]
        exact hF₂_eq _ _ (by rw [map_add, hpick, hpick, hpick, Submodule.coe_add])
      map_smul' := fun c y ↦ Subtype.ext <| by
        change F₂ (pick (c • y)) = c • F₂ (pick y)
        rw [← map_smul]
        exact hF₂_eq _ _ (by rw [map_smul, hpick, hpick, Submodule.coe_smul]) }
  let incl₁ : F₁.range →ₗ[ℂ] M₁ := Submodule.inclusion (Submodule.le_topologicalClosure _)
  have hd₁ : DenseRange incl₁ := fun ⟨x, hx⟩ ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hx : x ∈ closure (F₁.range : Set W)) ε hε
    exact ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, ⟨⟨y, hy⟩, rfl⟩, hxy⟩
  have hnorm_gPre : ∀ y : F₁.range, ‖gPre y‖ = ‖incl₁ y‖ := fun y ↦ by
    change ‖F₂ (pick y)‖ = ‖(y : W)‖; rw [← hF_norm, hpick y]
  let G₀_isom : M₁ →ₗᵢ[ℂ] M₂ := gPre.extendOfIsometry hd₁ hnorm_gPre
  have hG₀_apply : ∀ h : H,
      (G₀_isom ⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩ : W) = F₂ h := fun h ↦
    (congr_arg Subtype.val (LinearMap.extendOfIsometry_eq gPre hd₁ hnorm_gPre
      ⟨F₁ h, ⟨h, rfl⟩⟩)).trans (hF₂_eq _ _ (hpick _))
  have hG₀_surj : Function.Surjective G₀_isom := fun ⟨x, hx⟩ ↦ by
    change (⟨x, hx⟩ : M₂) ∈ Set.range G₀_isom
    rw [← G₀_isom.isometry.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨h, rfl⟩, hxy⟩ :=
      Metric.mem_closure_iff.mp (hx : x ∈ closure (F₂.range : Set W)) ε hε
    exact ⟨⟨F₂ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩,
      ⟨⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩, Subtype.ext (hG₀_apply h)⟩, hxy⟩
  refine ⟨LinearIsometryEquiv.ofSurjective G₀_isom hG₀_surj, fun h ↦ ?_⟩
  exact (congr_arg Subtype.val (congr_fun (LinearIsometryEquiv.coe_ofSurjective G₀_isom hG₀_surj)
    ⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩)).trans (hG₀_apply h)

private lemma orthonormal_card_le_hilbertBasis {M : Type u} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] {ι ι' : Type u}
    (b : HilbertBasis ι ℂ M) {v : ι' → M} (hv : Orthonormal ℂ v) :
    Cardinal.mk ι' ≤ Cardinal.mk ι := by
  classical
  by_cases hfin : Finite ι
  · let _ : Fintype ι := Fintype.ofFinite ι
    have _ : Module.Finite ℂ M := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    have hdim : Module.finrank ℂ M = Fintype.card ι :=
      Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis
    by_cases hfin' : Finite ι'
    · let _ : Fintype ι' := Fintype.ofFinite ι'
      simpa [hdim] using
        (Nat.cast_le (α := Cardinal.{u})).mpr hv.linearIndependent.fintype_card_le_finrank
    · have _ : Infinite ι' := not_finite_iff_infinite.mp hfin'
      let f : Fin (Fintype.card ι + 1) ↪ ι' := ⟨fun k ↦ Infinite.natEmbedding ι' k,
        (Infinite.natEmbedding ι').injective.comp Fin.val_injective⟩
      have hcard := (Orthonormal.linearIndependent ⟨fun k ↦ hv.1 (f k),
        fun _ _ hab ↦ hv.2 (f.injective.ne hab)⟩).fintype_card_le_finrank
      simp only [Fintype.card_fin, hdim] at hcard; omega
  · have _ : Infinite ι := not_finite_iff_infinite.mp hfin
    have haleph : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
    let S : ι → Set ι' := fun i ↦ {k | ⟪b i, v k⟫_ℂ ≠ 0}
    have hS_cnt : ∀ i, (S i).Countable := fun i ↦ by
      rw [show S i = Function.support (fun k ↦ ‖⟪v k, b i⟫_ℂ‖ ^ 2) by
        ext k; simp [S, norm_eq_zero, inner_eq_zero_symm]]
      exact (hv.inner_products_summable (b i)).countable_support
    have huniv : (Set.univ : Set ι') ⊆ ⋃ i : ι, S i := fun k _ ↦ by
      by_contra hnone
      simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_not] at hnone
      have h0 : v k = 0 :=
        b.repr.injective (lp.ext (funext fun i ↦ by simp [b.repr_apply_apply, hnone i]))
      have h1 := hv.norm_eq_one k; rw [h0, norm_zero] at h1; norm_num at h1
    calc Cardinal.mk ι' = Cardinal.mk (Set.univ : Set ι') := (Cardinal.mk_univ (α := ι')).symm
      _ ≤ Cardinal.mk (⋃ i : ι, S i) := Cardinal.mk_le_mk_of_subset huniv
      _ ≤ Cardinal.sum (fun i : ι ↦ Cardinal.mk (S i)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ι ↦ Cardinal.aleph0) :=
          Cardinal.sum_le_sum _ _ fun i ↦ (hS_cnt i).le_aleph0
      _ = Cardinal.mk ι * Cardinal.aleph0 := Cardinal.sum_const' ι Cardinal.aleph0
      _ = Cardinal.mk ι :=
          (Cardinal.mul_eq_max_of_aleph0_le_left haleph Cardinal.aleph0_ne_zero).trans
            (max_eq_left haleph)

private noncomputable def prodHilbertBasis {A B ιA ιB : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace B] (bA : HilbertBasis ιA ℂ A) (bB : HilbertBasis ιB ℂ B) :
    HilbertBasis (ιA ⊕ ιB) ℂ (WithLp 2 (A × B)) := by
  classical
  let v : ιA ⊕ ιB → WithLp 2 (A × B) :=
    Sum.elim (fun i ↦ WithLp.toLp 2 (bA i, 0)) (fun j ↦ WithLp.toLp 2 (0, bB j))
  refine HilbertBasis.mkOfOrthogonalEqBot (v := v) (by
    rw [orthonormal_iff_ite]; rintro (i₁ | j₁) (i₂ | j₂) <;>
      simp [v, WithLp.prod_inner_apply, orthonormal_iff_ite.mp bA.orthonormal,
        orthonormal_iff_ite.mp bB.orthonormal]) (eq_bot_iff.mpr fun x hx ↦ ?_)
  rw [Submodule.mem_orthogonal] at hx
  exact WithLp.ofLp_injective 2 (Prod.ext
    (bA.repr.injective (lp.ext (funext fun i ↦ by
      simpa [v, WithLp.prod_inner_apply, bA.repr_apply_apply] using
        hx (v (Sum.inl i)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩))))
    (bB.repr.injective (lp.ext (funext fun j ↦ by
      simpa [v, WithLp.prod_inner_apply, bB.repr_apply_apply] using
        hx (v (Sum.inr j)) (Submodule.subset_span ⟨Sum.inr j, rfl⟩)))))

private lemma exists_orth_equiv_of_embedding {W L ιW ιL : Type u} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (M₁ M₂ : Submodule ℂ W)
    (bW : HilbertBasis ιW ℂ W) (bL : HilbertBasis ιL ℂ L) (j : L →ₗᵢ[ℂ] W)
    (hcard : Cardinal.mk ιW = Cardinal.mk ιL)
    (hj₁ : ∀ f : L, j f ∈ M₁ᗮ) (hj₂ : ∀ f : L, j f ∈ M₂ᗮ) :
    Nonempty (M₁ᗮ ≃ₗᵢ[ℂ] M₂ᗮ) := by
  let _ : CompleteSpace M₁ᗮ := M₁.isClosed_orthogonal.completeSpace_coe
  let _ : CompleteSpace M₂ᗮ := M₂.isClosed_orthogonal.completeSpace_coe
  obtain ⟨w₁, b₁, _⟩ := exists_hilbertBasis ℂ M₁ᗮ
  obtain ⟨w₂, b₂, _⟩ := exists_hilbertBasis ℂ M₂ᗮ
  have card_eq : ∀ (M : Submodule ℂ W) (w : Type u) (b : HilbertBasis w ℂ Mᗮ)
      (hj : ∀ f : L, j f ∈ Mᗮ), Cardinal.mk w = Cardinal.mk ιL := fun M w b hj ↦
    le_antisymm (hcard ▸ orthonormal_card_le_hilbertBasis bW
        ⟨fun i ↦ b.orthonormal.1 i, fun _ _ hij ↦ b.orthonormal.2 hij⟩)
      (orthonormal_card_le_hilbertBasis b (v := fun p ↦ ⟨j (bL p), hj (bL p)⟩)
        ⟨fun p ↦ by simpa [Subtype.coe_mk] using (j.norm_map _).trans (bL.orthonormal.1 p),
         fun p q hpq ↦ by
           change ⟪j (bL p), j (bL q)⟫_ℂ = 0; rw [j.inner_map_map]; exact bL.orthonormal.2 hpq⟩)
  obtain ⟨e₁₂⟩ := Cardinal.eq.mp ((card_eq M₁ w₁ b₁ hj₁).trans (card_eq M₂ w₂ b₂ hj₂).symm)
  let b₂' : HilbertBasis w₁ ℂ M₂ᗮ := HilbertBasis.mk
    ⟨fun i ↦ b₂.orthonormal.1 (e₁₂ i), fun _ _ hij ↦ b₂.orthonormal.2 (e₁₂.injective.ne hij)⟩
    (by
      rw [show Set.range (fun i ↦ b₂ (e₁₂ i)) = Set.range b₂ from e₁₂.surjective.range_comp b₂]
      exact b₂.dense_span.ge)
  exact ⟨b₁.repr.trans b₂'.repr.symm⟩

private lemma exists_unitary_G_of_norm_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (F₁ F₂ : H →L[ℂ] WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (hF_norm : ∀ h : H, ‖F₁ h‖ = ‖F₂ h‖)
    (hF₁_snd : ∀ h : H, (F₁ h).fst.snd = 0 ∧ (F₁ h).snd.snd = 0)
    (hF₂_snd : ∀ h : H, (F₂ h).fst.snd = 0 ∧ (F₂ h).snd.snd = 0) :
    ∃ G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
        WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)),
      ∀ h : H, G_op (F₁ h) = F₂ h := by
  let E := WithLp 2 (H × H)
  let G := WithLp 2 (E × E)
  let M₁ := F₁.range.topologicalClosure
  let M₂ := F₂.range.topologicalClosure
  let _ : CompleteSpace M₁ := F₁.range.isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace M₂ := F₂.range.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨G₀, hG₀⟩ := isomEquivBetweenRangeClosures F₁ F₂ hF_norm
  have heOrth : Nonempty (M₁ᗮ ≃ₗᵢ[ℂ] M₂ᗮ) := by
    by_cases hfin : FiniteDimensional ℂ H
    · have _ : FiniteDimensional ℂ E :=
        (WithLp.linearEquiv 2 ℂ (H × H)).symm.finiteDimensional
      have _ : FiniteDimensional ℂ G :=
        (WithLp.linearEquiv 2 ℂ (E × E)).symm.finiteDimensional
      have hdim_M : Module.finrank ℂ M₁ = Module.finrank ℂ M₂ := G₀.toLinearEquiv.finrank_eq
      have h1 := M₁.finrank_add_finrank_orthogonal
      have h2 := M₂.finrank_add_finrank_orthogonal
      have hdim : Module.finrank ℂ M₁ᗮ = Module.finrank ℂ M₂ᗮ := by omega
      let b₁ := stdOrthonormalBasis ℂ M₁ᗮ
      let b₂ := (stdOrthonormalBasis ℂ M₂ᗮ).reindex (finCongr hdim.symm)
      exact ⟨b₁.repr.trans b₂.repr.symm⟩
    · obtain ⟨wH, bH, _⟩ := exists_hilbertBasis ℂ H
      have _ : Infinite wH := not_finite_iff_infinite.mp fun hfw ↦ by
        let _ : Fintype wH := Fintype.ofFinite wH
        exact hfin (Module.Finite.of_basis bH.toOrthonormalBasis.toBasis)
      have haleph : Cardinal.aleph0 ≤ Cardinal.mk wH := Cardinal.aleph0_le_mk wH
      have hsum_wH : Cardinal.mk (wH ⊕ wH) = Cardinal.mk wH := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self haleph]
      have hcardG : Cardinal.mk ((wH ⊕ wH) ⊕ (wH ⊕ wH)) = Cardinal.mk (wH ⊕ wH) := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, hsum_wH, Cardinal.add_eq_self haleph]
      let bE := prodHilbertBasis bH bH
      let bG := prodHilbertBasis bE bE
      let j : E →ₗᵢ[ℂ] G :=
        { toLinearMap :=
            { toFun := fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 (0, x.fst), WithLp.toLp 2 (0, x.snd))
              map_add' := fun x y ↦ WithLp.ofLp_injective 2 (Prod.ext
                (WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm rfl))
                (WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm rfl)))
              map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (Prod.ext
                (WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl))
                (WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl))) }
          norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
            change ‖WithLp.toLp 2 (WithLp.toLp 2 ((0 : H), x.fst),
              WithLp.toLp 2 ((0 : H), x.snd))‖ ^ 2 = ‖x‖ ^ 2
            rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
              WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
            simp }
      have hj_orth : ∀ (F : H →L[ℂ] G),
          (∀ h, (F h).fst.snd = 0 ∧ (F h).snd.snd = 0) →
          ∀ x : E, j x ∈ F.range.topologicalClosureᗮ := fun F hFsnd x ↦ by
        rw [Submodule.orthogonal_closure]; rintro _ ⟨h, rfl⟩
        change ⟪F h, j x⟫_ℂ = 0
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        change ⟪(F h).fst.fst, (0 : H)⟫_ℂ + ⟪(F h).fst.snd, x.fst⟫_ℂ +
          (⟪(F h).snd.fst, (0 : H)⟫_ℂ + ⟪(F h).snd.snd, x.snd⟫_ℂ) = 0
        simp [(hFsnd h).1, (hFsnd h).2]
      exact exists_orth_equiv_of_embedding M₁ M₂ bG bE j hcardG
        (hj_orth F₁ hF₁_snd) (hj_orth F₂ hF₂_snd)
  obtain ⟨eOrth⟩ := heOrth
  refine ⟨M₁.orthogonalDecomposition.trans
    ((G₀.withLpProdCongr 2 eOrth).trans M₂.orthogonalDecomposition.symm), fun h ↦ ?_⟩
  have hm₁ : F₁ h ∈ M₁ := Submodule.le_topologicalClosure _ ⟨h, rfl⟩
  have hm₂ : F₂ h ∈ M₂ := Submodule.le_topologicalClosure _ ⟨h, rfl⟩
  have hdec₁ : M₁.orthogonalDecomposition.symm (WithLp.toLp 2 (⟨F₁ h, hm₁⟩, 0)) = F₁ h := add_zero _
  change M₂.orthogonalDecomposition.symm
    ((G₀.withLpProdCongr 2 eOrth) (M₁.orthogonalDecomposition (F₁ h))) = F₂ h
  rw [← hdec₁, LinearIsometryEquiv.apply_symm_apply,
    show (G₀.withLpProdCongr 2 eOrth) (WithLp.toLp 2 (⟨F₁ h, hm₁⟩, 0)) =
      WithLp.toLp 2 (⟨F₂ h, hm₂⟩, 0) from
      WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext (hG₀ h)) (map_zero eOrth))]
  exact add_zero _

end UnitaryExtensionOnG

section PairDilationSetup

private noncomputable def mkFMap {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C D : H →L[ℂ] H) :
    H →L[ℂ] WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) where
  toLinearMap :=
    { toFun := fun h ↦ WithLp.toLp 2 (WithLp.toLp 2 (A h, B h), WithLp.toLp 2 (C h, D h))
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 (Prod.ext
        (WithLp.ofLp_injective 2 (Prod.ext (map_add A x y) (map_add B x y)))
        (WithLp.ofLp_injective 2 (Prod.ext (map_add C x y) (map_add D x y))))
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (Prod.ext
        (WithLp.ofLp_injective 2 (Prod.ext (map_smul A c x) (map_smul B c x)))
        (WithLp.ofLp_injective 2 (Prod.ext (map_smul C c x) (map_smul D c x)))) }
  cont :=
    let eE := (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm
    let eG := (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × H)) (WithLp 2 (H × H))).symm
    eG.continuous.comp ((eE.continuous.comp (A.continuous.prodMk B.continuous)).prodMk
      (eE.continuous.comp (C.continuous.prodMk D.continuous)))

private lemma mkFMap_norm_sq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A C : H →L[ℂ] H) (h : H) :
    ‖mkFMap A 0 C 0 h‖ ^ 2 = ‖A h‖ ^ 2 + ‖C h‖ ^ 2 := by
  change ‖WithLp.toLp 2 (WithLp.toLp 2 (A h, (0 : H)), WithLp.toLp 2 (C h, (0 : H)))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp

private noncomputable def rE {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) :=
  Qu.withLpProdCongr 2 Qu

private noncomputable def rG {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) :
    WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) :=
  (rE Qu).withLpProdCongr 2 (rE Qu)

private noncomputable def pG {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) :
    WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) :=
  ((LinearIsometryEquiv.refl ℂ H).withLpProdCongr 2 Qu).withLpProdCongr 2
    ((Qu ^ 2).withLpProdCongr 2 (Qu ^ 3))

private lemma rG_pow_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) (k : ℕ) (a b c d : H) :
    (rG Qu ^ k) (WithLp.toLp 2 (WithLp.toLp 2 (a, b), WithLp.toLp 2 (c, d))) =
      WithLp.toLp 2 (WithLp.toLp 2 ((Qu ^ k) a, (Qu ^ k) b),
        WithLp.toLp 2 ((Qu ^ k) c, (Qu ^ k) d)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', lie_mul_apply, ih, pow_succ', lie_mul_apply]
    rfl

private lemma rG_comm_pG {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) : rG Qu * pG Qu = pG Qu * rG Qu := by
  ext x
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl))
    (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · simp only [rG, pG, rE, lie_mul_apply]
    change Qu ((Qu ^ 2) x.snd.fst) = (Qu ^ 2) (Qu x.snd.fst)
    rw [← lie_mul_apply, ← pow_succ', pow_succ, lie_mul_apply]
  · simp only [rG, pG, rE, lie_mul_apply]
    change Qu ((Qu ^ 3) x.snd.snd) = (Qu ^ 3) (Qu x.snd.snd)
    rw [← lie_mul_apply, ← pow_succ', pow_succ, lie_mul_apply]

private lemma rG_inv_comm_pG {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) : (rG Qu)⁻¹ * pG Qu = pG Qu * (rG Qu)⁻¹ := by
  calc (rG Qu)⁻¹ * pG Qu = (rG Qu)⁻¹ * (pG Qu * rG Qu) * (rG Qu)⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = (rG Qu)⁻¹ * (rG Qu * pG Qu) * (rG Qu)⁻¹ := by rw [rG_comm_pG]
    _ = pG Qu * (rG Qu)⁻¹ := by simp only [← mul_assoc, inv_mul_cancel, one_mul]

private noncomputable def mkW₁ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →ₗᵢ[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) :=
  let E := WithLp 2 (H × H)
  let L := lp (fun _ : ℕ ↦ E) 2
  let D₁ := contractionDefect T₁
  let qTail : L ≃ₗᵢ[ℂ] L :=
    lpSeqEquiv fun k ↦ (Qu ^ (2 * k + 1)).withLpProdCongr 2 (Qu ^ (2 * k + 2))
  { toLinearMap :=
      { toFun := fun x ↦ WithLp.toLp 2 (T₁ x.fst, shiftStep (WithLp.toLp 2 (D₁ x.fst, 0))
          (qTail x.snd))
        map_add' := fun x y ↦ WithLp.ofLp_injective 2 (Prod.ext (map_add T₁ _ _)
          (lp.ext (funext fun
            | 0 => WithLp.ofLp_injective 2 (Prod.ext (map_add D₁ _ _) (add_zero _).symm)
            | k + 1 => by
              change qTail (x.snd + y.snd) k = qTail x.snd k + qTail y.snd k
              rw [map_add]; rfl)))
        map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (Prod.ext (map_smul T₁ c x.fst)
          (lp.ext (funext fun
            | 0 => WithLp.ofLp_injective 2 (Prod.ext (map_smul D₁ c x.fst) (smul_zero _).symm)
            | k + 1 => by
              change qTail (c • x.snd) k = c • qTail x.snd k
              rw [map_smul]; rfl))) }
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have hD : ‖WithLp.toLp 2 (D₁ x.fst, (0 : H))‖ ^ 2 = ‖D₁ x.fst‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖T₁ x.fst‖ ^ 2 + ‖shiftStep (WithLp.toLp 2 (D₁ x.fst, (0 : H)))
        (qTail x.snd)‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
      rw [norm_shiftStep_sq, hD, qTail.norm_map, norm_contractionDefect_sq hT₁ x.fst]
      ring }

private noncomputable def mkW₂ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₂ : H →L[ℂ] H) (hT₂ : ‖T₂‖ ≤ 1) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →ₗᵢ[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) :=
  let D₂ := contractionDefect T₂
  { toLinearMap :=
      { toFun := fun x ↦ WithLp.toLp 2 (T₂ x.fst, shiftStep (WithLp.toLp 2 (D₂ x.fst, 0)) x.snd)
        map_add' := fun x y ↦ WithLp.ofLp_injective 2 (Prod.ext (map_add T₂ _ _)
          (lp.ext (funext fun
            | 0 => WithLp.ofLp_injective 2 (Prod.ext (map_add D₂ _ _) (add_zero _).symm)
            | _ + 1 => rfl)))
        map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (Prod.ext (map_smul T₂ c x.fst)
          (lp.ext (funext fun
            | 0 => WithLp.ofLp_injective 2 (Prod.ext (map_smul D₂ c x.fst) (smul_zero _).symm)
            | _ + 1 => rfl))) }
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have hD : ‖WithLp.toLp 2 (D₂ x.fst, (0 : H))‖ ^ 2 = ‖D₂ x.fst‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖T₂ x.fst‖ ^ 2 + ‖shiftStep (WithLp.toLp 2 (D₂ x.fst, (0 : H))) x.snd‖ ^ 2 =
        ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
      rw [norm_shiftStep_sq, hD, norm_contractionDefect_sq hT₂ x.fst]
      ring }

private noncomputable def gtilde₁ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :
    lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2 :=
  let E := WithLp 2 (H × H)
  (pairLpEquiv E).trans
    ((lpSeqEquiv fun k ↦ G_op * (rG Qu)⁻¹ ^ (3 * k)).trans (pairLpEquiv E).symm)

private noncomputable def gtilde₂ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :
    lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2 :=
  let E := WithLp 2 (H × H)
  (pairLpEquiv E).trans
    ((lpSeqEquiv fun k ↦ G_op * rG Qu ^ k * pG Qu).trans (pairLpEquiv E).symm)

private lemma gtilde₁_pair {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (u : lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) (k : ℕ) :
    pairLpEquiv (WithLp 2 (H × H)) (gtilde₁ Qu G_op u) k =
      (G_op * (rG Qu)⁻¹ ^ (3 * k)) (pairLpEquiv (WithLp 2 (H × H)) u k) := by
  simp [gtilde₁, lpSeqEquiv_apply]

private lemma gtilde₂_symm_pair {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (u : lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) (k : ℕ) :
    pairLpEquiv (WithLp 2 (H × H)) ((gtilde₂ Qu G_op).symm u) k =
      (G_op * rG Qu ^ k * pG Qu)⁻¹ (pairLpEquiv (WithLp 2 (H × H)) u k) := by
  simp [gtilde₂, lpSeqEquiv_symm_apply]

private noncomputable def mkV₁ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) :=
  (((LinearIsometryEquiv.refl ℂ H).withLpProdCongr 2 (gtilde₁ Qu G_op) :
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) ≃ₗᵢ[ℂ]
        WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) ∘L
    (mkW₁ T₁ hT₁ Qu).toContinuousLinearMap

private noncomputable def mkV₂ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₂ : H →L[ℂ] H) (hT₂ : ‖T₂‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) :=
  (mkW₂ T₂ hT₂).toContinuousLinearMap ∘L
    (((LinearIsometryEquiv.refl ℂ H).withLpProdCongr 2 (gtilde₂ Qu G_op).symm :
        WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) ≃ₗᵢ[ℂ]
          WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
        WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))

private lemma isometry_mkV₁ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :
    Isometry (mkV₁ T₁ hT₁ Qu G_op) :=
  ((LinearIsometryEquiv.refl ℂ H).withLpProdCongr 2 (gtilde₁ Qu G_op)).isometry.comp
    (mkW₁ T₁ hT₁ Qu).isometry

private lemma isometry_mkV₂ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₂ : H →L[ℂ] H) (hT₂ : ‖T₂‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :
    Isometry (mkV₂ T₂ hT₂ Qu G_op) :=
  (mkW₂ T₂ hT₂).isometry.comp
    ((LinearIsometryEquiv.refl ℂ H).withLpProdCongr 2 (gtilde₂ Qu G_op).symm).isometry

private lemma mkV₁_fst {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    (mkV₁ T₁ hT₁ Qu G_op x).fst = T₁ x.fst :=
  rfl

private lemma mkV₁_snd {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    (mkV₁ T₁ hT₁ Qu G_op x).snd = gtilde₁ Qu G_op (mkW₁ T₁ hT₁ Qu x).snd :=
  rfl

private lemma mkV₂_fst {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₂ : H →L[ℂ] H) (hT₂ : ‖T₂‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    (mkV₂ T₂ hT₂ Qu G_op x).fst = T₂ x.fst :=
  rfl

private lemma mkV₂_snd {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₂ : H →L[ℂ] H) (hT₂ : ‖T₂‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    (mkV₂ T₂ hT₂ Qu G_op x).snd =
      shiftStep (WithLp.toLp 2 (contractionDefect T₂ x.fst, 0)) ((gtilde₂ Qu G_op).symm x.snd) :=
  rfl

private lemma mkW₁_snd_pair_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    pairLpEquiv (WithLp 2 (H × H)) (mkW₁ T₁ hT₁ Qu x).snd 0 =
      WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ x.fst, 0),
        WithLp.toLp 2 (Qu (x.snd 0).fst, (Qu ^ 2) (x.snd 0).snd)) :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)))

private lemma mkW₁_snd_pair_succ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (k : ℕ) :
    pairLpEquiv (WithLp 2 (H × H)) (mkW₁ T₁ hT₁ Qu x).snd (k + 1) =
      (rG Qu ^ (4 * k + 3) * pG Qu)
        (WithLp.toLp 2 (x.snd (2 * k + 1), x.snd (2 * k + 2))) := by
  rw [lie_mul_apply, rG_pow_apply]
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · change (Qu ^ (2 * (2 * k + 1) + 1)) (x.snd (2 * k + 1)).fst =
      (Qu ^ (4 * k + 3)) (x.snd (2 * k + 1)).fst
    rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]
  · change (Qu ^ (2 * (2 * k + 1) + 2)) (x.snd (2 * k + 1)).snd =
      (Qu ^ (4 * k + 3)) (Qu (x.snd (2 * k + 1)).snd)
    rw [show 2 * (2 * k + 1) + 2 = (4 * k + 3) + 1 by omega, pow_succ, lie_mul_apply]
  · change (Qu ^ (2 * (2 * k + 2) + 1)) (x.snd (2 * k + 2)).fst =
      (Qu ^ (4 * k + 3)) ((Qu ^ 2) (x.snd (2 * k + 2)).fst)
    rw [show 2 * (2 * k + 2) + 1 = (4 * k + 3) + 2 by omega, pow_add, lie_mul_apply]
  · change (Qu ^ (2 * (2 * k + 2) + 2)) (x.snd (2 * k + 2)).snd =
      (Qu ^ (4 * k + 3)) ((Qu ^ 3) (x.snd (2 * k + 2)).snd)
    rw [show 2 * (2 * k + 2) + 2 = (4 * k + 3) + 3 by omega, pow_add, lie_mul_apply]

private lemma v₁_snd_pair_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    pairLpEquiv (WithLp 2 (H × H)) ((mkV₁ T₁ hT₁ Qu G_op x).snd) 0 =
      G_op (WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ x.fst, 0),
        WithLp.toLp 2 (Qu (x.snd 0).fst, (Qu ^ 2) (x.snd 0).snd))) := by
  rw [mkV₁_snd, gtilde₁_pair, mkW₁_snd_pair_zero]
  simp

private lemma v₁_snd_pair_succ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (m : ℕ) :
    pairLpEquiv (WithLp 2 (H × H)) ((mkV₁ T₁ hT₁ Qu G_op x).snd) (m + 1) =
      (G_op * rG Qu ^ m * pG Qu) (WithLp.toLp 2 (x.snd (2 * m + 1), x.snd (2 * m + 2))) := by
  rw [mkV₁_snd, gtilde₁_pair, mkW₁_snd_pair_succ, ← lie_mul_apply]
  congr 1
  have hexp : 4 * m + 3 = 3 * (m + 1) + m := by omega
  rw [hexp, pow_add]
  simp only [mul_assoc]
  rw [inv_pow, inv_mul_cancel_left]

private lemma v₁_v₂_snd_pair_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    pairLpEquiv (WithLp 2 (H × H)) ((mkV₁ T₁ hT₁ Qu G_op (mkV₂ T₂ hT₂ Qu G_op x)).snd) 0 =
      G_op (WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ (T₂ x.fst), 0),
        WithLp.toLp 2 (Qu (contractionDefect T₂ x.fst), 0))) := by
  rw [v₁_snd_pair_zero, mkV₂_fst, mkV₂_snd]
  change G_op (WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ (T₂ x.fst), 0),
    WithLp.toLp 2 (Qu (contractionDefect T₂ x.fst), (Qu ^ 2) 0))) = _
  simp

private lemma v₁_v₂_snd_pair_succ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (m : ℕ) :
    pairLpEquiv (WithLp 2 (H × H))
        ((mkV₁ T₁ hT₁ Qu G_op (mkV₂ T₂ hT₂ Qu G_op x)).snd) (m + 1) =
      pairLpEquiv (WithLp 2 (H × H)) x.snd m := by
  rw [v₁_snd_pair_succ, mkV₂_snd]
  have hshift : WithLp.toLp 2
      (shiftStep (WithLp.toLp 2 (contractionDefect T₂ x.fst, 0)) ((gtilde₂ Qu G_op).symm x.snd)
        (2 * m + 1),
       shiftStep (WithLp.toLp 2 (contractionDefect T₂ x.fst, 0)) ((gtilde₂ Qu G_op).symm x.snd)
        (2 * m + 2)) =
      pairLpEquiv (WithLp 2 (H × H)) ((gtilde₂ Qu G_op).symm x.snd) m := rfl
  rw [hshift, gtilde₂_symm_pair, lie_apply_inv_self]

private lemma pG_inv_v₁_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (Qu : H ≃ₗᵢ[ℂ] H) (x : WithLp 2 (H × H)) (h : H) :
    (pG Qu)⁻¹ (WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ h, 0),
        WithLp.toLp 2 (Qu x.fst, (Qu ^ 2) x.snd))) =
      WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ h, 0), (rE Qu)⁻¹ x) := by
  rw [lie_inv_apply]
  apply (pG Qu).symm_apply_eq.mpr
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_))
    (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · change 0 = Qu 0; simp
  · change Qu x.fst = (Qu ^ 2) (Qu⁻¹ x.fst)
    rw [pow_succ, pow_one, lie_mul_apply, lie_inv_apply, Qu.apply_symm_apply]
  · change (Qu ^ 2) x.snd = (Qu ^ 3) (Qu⁻¹ x.snd)
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, lie_mul_apply, lie_inv_apply,
      Qu.apply_symm_apply]

private lemma v₂_v₁_snd_pair_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    pairLpEquiv (WithLp 2 (H × H)) ((mkV₂ T₂ hT₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x)).snd) 0 =
      WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₂ (T₁ x.fst), 0),
        WithLp.toLp 2 (contractionDefect T₁ x.fst, 0)) := by
  rw [mkV₂_snd, mkV₁_fst]
  let y := (gtilde₂ Qu G_op).symm (mkV₁ T₁ hT₁ Qu G_op x).snd
  have hy_pair0 : pairLpEquiv (WithLp 2 (H × H)) y 0 =
      WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ x.fst, 0), (rE Qu)⁻¹ (x.snd 0)) := by
    rw [gtilde₂_symm_pair, v₁_snd_pair_zero, pow_zero, mul_one, mul_inv_rev, lie_mul_apply,
      lie_inv_apply_self]
    exact pG_inv_v₁_zero T₁ Qu (x.snd 0) x.fst
  have hy0 : y 0 = WithLp.toLp 2 (contractionDefect T₁ x.fst, 0) :=
    congr_arg Prod.fst (congr_arg WithLp.ofLp hy_pair0)
  change WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₂ (T₁ x.fst), 0), y 0) = _
  rw [hy0]

private lemma v₂_v₁_snd_pair_succ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (m : ℕ) :
    pairLpEquiv (WithLp 2 (H × H)) ((mkV₂ T₂ hT₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x)).snd) (m + 1) =
      (rG Qu)⁻¹ (pairLpEquiv (WithLp 2 (H × H)) x.snd m) := by
  let y := (gtilde₂ Qu G_op).symm (mkV₁ T₁ hT₁ Qu G_op x).snd
  have hy01 : pairLpEquiv (WithLp 2 (H × H)) y 0 =
      WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ x.fst, 0), (rE Qu)⁻¹ (x.snd 0)) := by
    rw [gtilde₂_symm_pair, v₁_snd_pair_zero, pow_zero, mul_one, mul_inv_rev, lie_mul_apply,
      lie_inv_apply_self]
    exact pG_inv_v₁_zero T₁ Qu (x.snd 0) x.fst
  have hy1 : y 1 = (rE Qu)⁻¹ (x.snd 0) :=
    congr_arg Prod.snd (congr_arg WithLp.ofLp hy01)
  have hy_succ_pair : ∀ k, pairLpEquiv (WithLp 2 (H × H)) y (k + 1) =
      (rG Qu)⁻¹ (WithLp.toLp 2 (x.snd (2 * k + 1), x.snd (2 * k + 2))) := fun k ↦ by
    rw [gtilde₂_symm_pair, v₁_snd_pair_succ, ← lie_mul_apply]
    congr 1
    calc (G_op * rG Qu ^ (k + 1) * pG Qu)⁻¹ * (G_op * rG Qu ^ k * pG Qu)
        = (pG Qu)⁻¹ * (rG Qu ^ (k + 1))⁻¹ * (G_op⁻¹ * G_op) * (rG Qu ^ k * pG Qu) := by
          simp only [mul_inv_rev, mul_assoc]
      _ = (pG Qu)⁻¹ * (rG Qu ^ (k + 1))⁻¹ * rG Qu ^ k * pG Qu := by
          simp only [inv_mul_cancel, mul_one, mul_assoc]
      _ = (pG Qu)⁻¹ * ((rG Qu)⁻¹ * (rG Qu ^ k)⁻¹ * rG Qu ^ k) * pG Qu := by
          rw [pow_succ', mul_inv_rev, show (rG Qu ^ k)⁻¹ * (rG Qu)⁻¹ = (rG Qu)⁻¹ * (rG Qu ^ k)⁻¹
            from by rw [← inv_pow, ← pow_succ, pow_succ']]
          simp only [mul_assoc]
      _ = (pG Qu)⁻¹ * (rG Qu)⁻¹ * pG Qu := by
          rw [mul_assoc ((rG Qu)⁻¹) ((rG Qu ^ k)⁻¹) (rG Qu ^ k), inv_mul_cancel, mul_one]
      _ = (pG Qu)⁻¹ * (pG Qu * (rG Qu)⁻¹) := by rw [mul_assoc, rG_inv_comm_pG]
      _ = (rG Qu)⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hy_succ : ∀ j, y (j + 1) = (rE Qu)⁻¹ (x.snd j) := fun j ↦ by
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => exact hy1
      | succ k' =>
        rw [show 2 * (k' + 1) + 1 = 2 * (k' + 1) + 1 from rfl]
        exact congr_arg Prod.snd (congr_arg WithLp.ofLp (hy_succ_pair k'))
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact congr_arg Prod.fst (congr_arg WithLp.ofLp (hy_succ_pair k))
  rw [mkV₂_snd]
  change WithLp.toLp 2
      (shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkV₁ T₁ hT₁ Qu G_op x).fst, 0)) y
        (2 * (m + 1)),
       shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkV₁ T₁ hT₁ Qu G_op x).fst, 0)) y
        (2 * (m + 1) + 1)) = _
  have h1 : shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkV₁ T₁ hT₁ Qu G_op x).fst, 0)) y
      (2 * (m + 1)) = y (2 * m + 1) := rfl
  have h2 : shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkV₁ T₁ hT₁ Qu G_op x).fst, 0)) y
      (2 * (m + 1) + 1) = y (2 * m + 2) := rfl
  rw [h1, h2, hy_succ (2 * m), hy_succ (2 * m + 1)]
  rfl

private noncomputable def mkQtilde₁ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) :=
  ((Qu.withLpProdCongr 2 (lpSeqEquiv fun _ ↦ rE Qu) :
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) ≃ₗᵢ[ℂ]
        WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))

private lemma mkQtilde₁_fst {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    (mkQtilde₁ Qu x).fst = Qu x.fst :=
  rfl

private lemma mkQtilde₁_snd_pair {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H) (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (m : ℕ) :
    pairLpEquiv (WithLp 2 (H × H)) (mkQtilde₁ Qu x).snd m =
      rG Qu (pairLpEquiv (WithLp 2 (H × H)) x.snd m) :=
  rfl

private noncomputable def mkQtilde₂ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) :=
  let E := WithLp 2 (H × H)
  let uL := (pairLpEquiv E).trans
    ((lpSeqEquiv fun _ ↦ G_op * rG Qu * G_op⁻¹).trans (pairLpEquiv E).symm)
  ((Qu.withLpProdCongr 2 uL :
      WithLp 2 (H × lp (fun _ : ℕ ↦ E) 2) ≃ₗᵢ[ℂ] WithLp 2 (H × lp (fun _ : ℕ ↦ E) 2)) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ E) 2) →L[ℂ] WithLp 2 (H × lp (fun _ : ℕ ↦ E) 2))

private lemma mkQtilde₂_fst {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    (mkQtilde₂ Qu G_op x).fst = Qu x.fst :=
  rfl

private lemma mkQtilde₂_snd_pair {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (m : ℕ) :
    pairLpEquiv (WithLp 2 (H × H)) (mkQtilde₂ Qu G_op x).snd m =
      (G_op * rG Qu * G_op⁻¹) (pairLpEquiv (WithLp 2 (H × H)) x.snd m) := by
  simp [mkQtilde₂, lpSeqEquiv_apply]

private lemma pG_inv_rG_v₁_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ : H →L[ℂ] H) (Qu : H ≃ₗᵢ[ℂ] H) (x : WithLp 2 (H × H)) (h : H) :
    (pG Qu)⁻¹ (rG Qu (WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ h, 0),
        WithLp.toLp 2 (Qu x.fst, (Qu ^ 2) x.snd)))) =
      WithLp.toLp 2 (WithLp.toLp 2 (Qu (contractionDefect T₁ h), 0), x) := by
  rw [lie_inv_apply]
  apply (pG Qu).symm_apply_eq.mpr
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl))
    (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · change Qu (Qu x.fst) = (Qu ^ 2) x.fst
    rw [pow_succ, pow_one, lie_mul_apply]
  · change Qu ((Qu ^ 2) x.snd) = (Qu ^ 3) x.snd
    rw [← lie_mul_apply, ← pow_succ']

private lemma v₂_qtilde₂_v₁_snd_pair_zero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1)
    (hT₂ : ‖T₂‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
    pairLpEquiv (WithLp 2 (H × H))
        ((mkV₂ T₂ hT₂ Qu G_op (mkQtilde₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x))).snd) 0 =
      WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₂ (Qu (T₁ x.fst)), 0),
        WithLp.toLp 2 (Qu (contractionDefect T₁ x.fst), 0)) := by
  rw [mkV₂_snd, mkQtilde₂_fst, mkV₁_fst]
  let y := (gtilde₂ Qu G_op).symm (mkQtilde₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x)).snd
  have hy_pair0 : pairLpEquiv (WithLp 2 (H × H)) y 0 =
      WithLp.toLp 2 (WithLp.toLp 2 (Qu (contractionDefect T₁ x.fst), 0), x.snd 0) := by
    rw [gtilde₂_symm_pair, mkQtilde₂_snd_pair, v₁_snd_pair_zero, pow_zero, mul_one, mul_inv_rev,
      lie_mul_apply, lie_mul_apply, lie_inv_apply_self, lie_mul_apply, lie_inv_apply_self]
    exact pG_inv_rG_v₁_zero T₁ Qu (x.snd 0) x.fst
  have hy0 : y 0 = WithLp.toLp 2 (Qu (contractionDefect T₁ x.fst), 0) :=
    congr_arg Prod.fst (congr_arg WithLp.ofLp hy_pair0)
  change WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₂ (Qu (T₁ x.fst)), 0), y 0) = _
  rw [hy0]

private lemma v₂_qtilde₂_v₁_snd_pair_succ {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1)
    (hT₂ : ‖T₂‖ ≤ 1) (Qu : H ≃ₗᵢ[ℂ] H)
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (x : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (m : ℕ) :
    pairLpEquiv (WithLp 2 (H × H))
        ((mkV₂ T₂ hT₂ Qu G_op (mkQtilde₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x))).snd) (m + 1) =
      pairLpEquiv (WithLp 2 (H × H)) x.snd m := by
  let y := (gtilde₂ Qu G_op).symm (mkQtilde₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x)).snd
  have hy01 : pairLpEquiv (WithLp 2 (H × H)) y 0 =
      WithLp.toLp 2 (WithLp.toLp 2 (Qu (contractionDefect T₁ x.fst), 0), x.snd 0) := by
    rw [gtilde₂_symm_pair, mkQtilde₂_snd_pair, v₁_snd_pair_zero, pow_zero, mul_one, mul_inv_rev,
      lie_mul_apply, lie_mul_apply, lie_inv_apply_self, lie_mul_apply, lie_inv_apply_self]
    exact pG_inv_rG_v₁_zero T₁ Qu (x.snd 0) x.fst
  have hy1 : y 1 = x.snd 0 := congr_arg Prod.snd (congr_arg WithLp.ofLp hy01)
  have hy_succ_pair : ∀ k, pairLpEquiv (WithLp 2 (H × H)) y (k + 1) =
      WithLp.toLp 2 (x.snd (2 * k + 1), x.snd (2 * k + 2)) := fun k ↦ by
    rw [gtilde₂_symm_pair, mkQtilde₂_snd_pair, v₁_snd_pair_succ, ← lie_mul_apply, ← lie_mul_apply]
    have hid : (G_op * rG Qu ^ (k + 1) * pG Qu)⁻¹ *
        ((G_op * rG Qu * G_op⁻¹) * (G_op * rG Qu ^ k * pG Qu)) = 1 := by
      calc (G_op * rG Qu ^ (k + 1) * pG Qu)⁻¹ *
            ((G_op * rG Qu * G_op⁻¹) * (G_op * rG Qu ^ k * pG Qu))
          = (pG Qu)⁻¹ * (rG Qu ^ (k + 1))⁻¹ * (G_op⁻¹ * G_op) * rG Qu * (G_op⁻¹ * G_op) *
              rG Qu ^ k * pG Qu := by
            simp only [mul_inv_rev, mul_assoc]
        _ = (pG Qu)⁻¹ * ((rG Qu ^ (k + 1))⁻¹ * (rG Qu * rG Qu ^ k)) * pG Qu := by
            simp only [inv_mul_cancel, mul_one, mul_assoc]
        _ = (pG Qu)⁻¹ * pG Qu := by
            rw [← pow_succ', inv_mul_cancel, mul_one]
        _ = 1 := inv_mul_cancel _
    rw [mul_assoc, hid]
    rfl
  have hy_succ : ∀ j, y (j + 1) = x.snd j := fun j ↦ by
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => exact hy1
      | succ k' => exact congr_arg Prod.snd (congr_arg WithLp.ofLp (hy_succ_pair k'))
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact congr_arg Prod.fst (congr_arg WithLp.ofLp (hy_succ_pair k))
  rw [mkV₂_snd]
  change WithLp.toLp 2
      (shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkQtilde₂ Qu G_op
          (mkV₁ T₁ hT₁ Qu G_op x)).fst, 0)) y (2 * (m + 1)),
       shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkQtilde₂ Qu G_op
          (mkV₁ T₁ hT₁ Qu G_op x)).fst, 0)) y (2 * (m + 1) + 1)) = _
  have h1 : shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkQtilde₂ Qu G_op
      (mkV₁ T₁ hT₁ Qu G_op x)).fst, 0)) y (2 * (m + 1)) = y (2 * m + 1) := rfl
  have h2 : shiftStep (WithLp.toLp 2 (contractionDefect T₂ (mkQtilde₂ Qu G_op
      (mkV₁ T₁ hT₁ Qu G_op x)).fst, 0)) y (2 * (m + 1) + 1) = y (2 * m + 2) := rfl
  rw [h1, h2, hy_succ (2 * m), hy_succ (2 * m + 1)]
  rfl

private lemma dilation_coext_of_fst {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H)
    (V₁ V₂ : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))
    (hV₁ : ∀ y, (V₁ y).fst = T₁ y.fst) (hV₂ : ∀ y, (V₂ y).fst = T₂ y.fst) :
    let ι := withLpInl H (lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)
    (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) := by
  intro ι
  have hι_adj : ∀ y, (ι.toContinuousLinearMap†) y = y.fst := fun y ↦
    ext_inner_left ℂ fun h ↦ by
      rw [adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
      change ⟪WithLp.toLp 2 (h, (0 : lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)), y⟫_ℂ = ⟪h, y.fst⟫_ℂ
      simp [WithLp.prod_inner_apply]
  have hpow_fst : ∀ (V₀ : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) (T₀ : H →L[ℂ] H),
      (∀ y, (V₀ y).fst = T₀ y.fst) → ∀ k y, ((V₀ ^ k) y).fst = (T₀ ^ k) y.fst :=
    fun V₀ T₀ hV₀ k ↦ Nat.rec (fun _ ↦ by simp) (fun _ ih y ↦ by
      rw [pow_succ', mul_apply_eq_comp, hV₀, ih, pow_succ', mul_apply_eq_comp]) k
  refine ⟨fun k₁ k₂ ↦ ?_, ?_, ?_⟩
  · ext h
    rw [comp_apply, comp_apply, hι_adj, comp_apply,
      hpow_fst V₁ T₁ hV₁ k₁, hpow_fst V₂ T₂ hV₂ k₂, comp_apply]
    rfl
  · ext h; refine ext_inner_left ℂ fun y ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
    change ⟪V₁ y, WithLp.toLp 2 (h, (0 : lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))⟫_ℂ =
      ⟪y, WithLp.toLp 2 ((T₁†) h, 0)⟫_ℂ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(V₁ y).fst, h⟫_ℂ + ⟪(V₁ y).snd, 0⟫_ℂ = ⟪y.fst, (T₁†) h⟫_ℂ + ⟪y.snd, 0⟫_ℂ
    rw [hV₁ y, inner_zero_right, inner_zero_right, add_zero, add_zero, adjoint_inner_right]
  · ext h; refine ext_inner_left ℂ fun y ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
    change ⟪V₂ y, WithLp.toLp 2 (h, (0 : lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))⟫_ℂ =
      ⟪y, WithLp.toLp 2 ((T₂†) h, 0)⟫_ℂ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(V₂ y).fst, h⟫_ℂ + ⟪(V₂ y).snd, 0⟫_ℂ = ⟪y.fst, (T₂†) h⟫_ℂ + ⟪y.snd, 0⟫_ℂ
    rw [hV₂ y, inner_zero_right, inner_zero_right, add_zero, add_zero, adjoint_inner_right]

private lemma qtilde_properties_of_prod {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Q : H →L[ℂ] H} (hQ : Q ∈ unitary (H →L[ℂ] H))
    (U_L : lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) :
    let L := lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2
    let K := WithLp 2 (H × L)
    let ι := withLpInl H L
    let Qu := unitaryToLIE hQ
    let Qtilde : K →L[ℂ] K := ((Qu.withLpProdCongr 2 U_L : K ≃ₗᵢ[ℂ] K) : K →L[ℂ] K)
    Qtilde ∈ unitary (K →L[ℂ] K) ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
  intro L K ι Qu Qtilde
  have hQt_emb : Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
    ext h
    change WithLp.toLp 2 (Qu h, U_L 0) = WithLp.toLp 2 (Q h, 0)
    rw [unitaryToLIE_apply, map_zero]
  refine ⟨linearIsometryEquiv_mem_unitary _, ?_, hQt_emb⟩
  rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
  constructor
  · rintro _ ⟨h, rfl⟩
    exact ⟨Q h, (DFunLike.congr_fun hQt_emb h).symm⟩
  · intro z hz
    change Qtilde z ∈ (LinearMap.range ι.toLinearMap)ᗮ
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨h, rfl⟩
    have hQQ : Q ∘L Q† = 1 := (mem_unitary_clm_iff.mp hQ).2
    have hQh : Q ((Q†) h) = h := DFunLike.congr_fun hQQ h
    have hQz : ι.toLinearMap h = Qtilde (ι ((Q†) h)) := by
      change ι h = (Qtilde ∘L ι.toContinuousLinearMap) ((Q†) h)
      rw [DFunLike.congr_fun hQt_emb ((Q†) h), comp_apply]
      change ι h = ι (Q ((Q†) h))
      rw [hQh]
    rw [hQz]
    have hinner : ⟪Qtilde (ι ((Q†) h)), Qtilde z⟫_ℂ = ⟪ι ((Q†) h), z⟫_ℂ :=
      (Qu.withLpProdCongr 2 U_L).inner_map_map _ _
    rw [hinner]
    exact (Submodule.mem_orthogonal _ _).mp hz _ ⟨(Q†) h, rfl⟩

end PairDilationSetup

section Theorem21

private lemma norm_unitary_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q : H →L[ℂ] H} (hQ : Q ∈ unitary (H →L[ℂ] H)) (x : H) : ‖Q x‖ = ‖x‖ :=
  (unitaryToLIE hQ).norm_map x

private lemma exists_unitary_G_for_pair {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ Q A C : H →L[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hnorm : ∀ h : H, ‖T₁ (T₂ h)‖ ^ 2 + ‖A h‖ ^ 2 + ‖C h‖ ^ 2 = ‖h‖ ^ 2) :
    ∃ G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
        WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)),
      ∀ h : H, G_op (WithLp.toLp 2 (WithLp.toLp 2 (contractionDefect T₁ (T₂ h), 0),
          WithLp.toLp 2 (unitaryToLIE hQ (contractionDefect T₂ h), 0))) =
        WithLp.toLp 2 (WithLp.toLp 2 (A h, 0), WithLp.toLp 2 (C h, 0)) := by
  let F₁ := mkFMap (contractionDefect T₁ ∘L T₂) 0
    ((unitaryToLIE hQ : H →L[ℂ] H) ∘L contractionDefect T₂) 0
  let F₂ := mkFMap A 0 C 0
  have hF_norm : ∀ h : H, ‖F₁ h‖ = ‖F₂ h‖ := fun h ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [mkFMap_norm_sq, mkFMap_norm_sq]
      change ‖contractionDefect T₁ (T₂ h)‖ ^ 2 +
        ‖unitaryToLIE hQ (contractionDefect T₂ h)‖ ^ 2 = ‖A h‖ ^ 2 + ‖C h‖ ^ 2
      rw [(unitaryToLIE hQ).norm_map, norm_contractionDefect_sq hT₁, norm_contractionDefect_sq hT₂]
      linarith [hnorm h]
  obtain ⟨G_op, hG_op⟩ := exists_unitary_G_of_norm_eq F₁ F₂ hF_norm
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
  exact ⟨G_op, fun h ↦ hG_op h⟩

private lemma pair_dilation_package {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ Q : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (hQ : Q ∈ unitary (H →L[ℂ] H))
    (G_op : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
    (U_L : lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)
    (Qtilde : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))
    (hQt : Qtilde =
      (((unitaryToLIE hQ).withLpProdCongr 2 U_L :
          WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) ≃ₗᵢ[ℂ]
            WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) :
        WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
          WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))) :
    let ι := withLpInl H (lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)
    let V₁ := mkV₁ T₁ hT₁ (unitaryToLIE hQ) G_op
    let V₂ := mkV₂ T₂ hT₂ (unitaryToLIE hQ) G_op
    Isometry V₁ ∧ Isometry V₂ ∧
      Qtilde ∈ unitary (WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
        WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) ∧
      (LinearMap.range ι.toLinearMap).IsReducing
        (Qtilde : Module.End ℂ (WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2))) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
  subst hQt
  intro ι V₁ V₂
  obtain ⟨hdil, hcoext⟩ := dilation_coext_of_fst T₁ T₂ V₁ V₂ (mkV₁_fst T₁ hT₁ _ G_op)
    (mkV₂_fst T₂ hT₂ _ G_op)
  obtain ⟨hQt_u, hQt_red, hQt_emb⟩ := qtilde_properties_of_prod hQ U_L
  exact ⟨isometry_mkV₁ T₁ hT₁ _ G_op, isometry_mkV₂ T₂ hT₂ _ G_op, hQt_u, hdil, hcoext,
    hQt_red, hQt_emb⟩

/-- **Theorem 2.1 (Case I) of Barik–Bisai (`arXiv:2210.10617v1`).** Every pair $(T_1, T_2)$ of
contractions with $T_1 T_2 = Q T_2 T_1$ ($Q$ unitary) admits an explicit isometric co-extension
dilation $(V_1, V_2)$ satisfying $V_1 V_2 = \widetilde{Q} V_2 V_1$ with $\widetilde{Q} = Q \oplus
\bigoplus_{0}^{\infty} Q$, $H$ reducing for $\widetilde{Q}$, and $\widetilde{Q}|_H = Q$. -/
theorem exists_opQCommuting_isometric_dilation_left {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ Q : H →L[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : T₁ ∘L T₂ = Q ∘L T₂ ∘L T₁) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (V₁ V₂ Qtilde : K →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧ Qtilde ∈ unitary (K →L[ℂ] K) ∧
      V₁ ∘L V₂ = Qtilde ∘L V₂ ∘L V₁ ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q ∧
      (∀ c : ℂ, Q = c • (1 : H →L[ℂ] H) → Qtilde = c • (1 : K →L[ℂ] K)) := by
  let Qu := unitaryToLIE hQ
  obtain ⟨G_op, hG_op⟩ := exists_unitary_G_for_pair T₁ T₂ Q
      (Q ∘L contractionDefect T₂ ∘L T₁) (Q ∘L contractionDefect T₁) hT₁ hT₂ hQ fun h ↦ by
    change ‖T₁ (T₂ h)‖ ^ 2 + ‖Q (contractionDefect T₂ (T₁ h))‖ ^ 2 +
      ‖Q (contractionDefect T₁ h)‖ ^ 2 = ‖h‖ ^ 2
    rw [norm_unitary_apply hQ, norm_unitary_apply hQ,
      norm_contractionDefect_sq hT₂, norm_contractionDefect_sq hT₁,
      show T₁ (T₂ h) = Q (T₂ (T₁ h)) from DFunLike.congr_fun hcomm h, norm_unitary_apply hQ]
    ring
  obtain ⟨hV₁, hV₂, hQt_u, hdil, hcoext, hQt_red, hQt_emb⟩ :=
    pair_dilation_package T₁ T₂ Q hT₁ hT₂ hQ G_op (lpSeqEquiv fun _ ↦ rE Qu) (mkQtilde₁ Qu) rfl
  have hV_comm : mkV₁ T₁ hT₁ Qu G_op ∘L mkV₂ T₂ hT₂ Qu G_op =
      mkQtilde₁ Qu ∘L mkV₂ T₂ hT₂ Qu G_op ∘L mkV₁ T₁ hT₁ Qu G_op := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change T₁ (T₂ x.fst) = Q (T₂ (T₁ x.fst))
      exact DFunLike.congr_fun hcomm x.fst
    · apply (pairLpEquiv (WithLp 2 (H × H))).injective; ext k
      change pairLpEquiv (WithLp 2 (H × H)) (mkV₁ T₁ hT₁ Qu G_op (mkV₂ T₂ hT₂ Qu G_op x)).snd k =
        pairLpEquiv (WithLp 2 (H × H))
          (mkQtilde₁ Qu (mkV₂ T₂ hT₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x))).snd k
      rcases k with _ | m
      · rw [v₁_v₂_snd_pair_zero, hG_op, mkQtilde₁_snd_pair, v₂_v₁_snd_pair_zero]
        exact WithLp.ofLp_injective 2 (Prod.ext
          (WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero Qu).symm))
          (WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero Qu).symm)))
      · rw [v₁_v₂_snd_pair_succ, mkQtilde₁_snd_pair, v₂_v₁_snd_pair_succ, lie_apply_inv_self]
  have hQt_smul : ∀ c : ℂ, Q = c • (1 : H →L[ℂ] H) →
      mkQtilde₁ Qu = c • (1 : WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2) →L[ℂ]
        WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2)) := by
    intro c hc
    have hQc : ∀ h : H, Qu h = c • h := fun h ↦ by
      rw [unitaryToLIE_apply, hc, smul_apply, one_apply_eq_self]
    ext1 x
    refine WithLp.ofLp_injective 2 (Prod.ext (hQc x.fst) (lp.ext (funext fun k ↦ ?_)))
    change WithLp.toLp 2 (Qu (x.snd k).fst, Qu (x.snd k).snd) = c • x.snd k
    rw [hQc, hQc]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  exact ⟨WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2), inferInstance, inferInstance,
    inferInstance, withLpInl H (lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2),
    mkV₁ T₁ hT₁ Qu G_op, mkV₂ T₂ hT₂ Qu G_op, mkQtilde₁ Qu,
    hV₁, hV₂, hQt_u, hV_comm, hdil, hcoext, hQt_red, hQt_emb, hQt_smul⟩

/-- **Theorem 2.1 (Case II) of Barik–Bisai (`arXiv:2210.10617v1`).** Every pair $(T_1, T_2)$ of
contractions with $T_1 T_2 = T_2 Q T_1$ ($Q$ unitary) admits an explicit isometric co-extension
dilation $(V_1, V_2)$ satisfying $V_1 V_2 = V_2 \widetilde{Q} V_1$ with $H$ reducing for
$\widetilde{Q}$ and $\widetilde{Q}|_H = Q$. -/
theorem exists_opQCommuting_isometric_dilation_mid {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ Q : H →L[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : T₁ ∘L T₂ = T₂ ∘L Q ∘L T₁) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (V₁ V₂ Qtilde : K →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧ Qtilde ∈ unitary (K →L[ℂ] K) ∧
      V₁ ∘L V₂ = V₂ ∘L Qtilde ∘L V₁ ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
  let Qu := unitaryToLIE hQ
  obtain ⟨G_op, hG_op⟩ := exists_unitary_G_for_pair T₁ T₂ Q
      (contractionDefect T₂ ∘L Q ∘L T₁) (Q ∘L contractionDefect T₁) hT₁ hT₂ hQ fun h ↦ by
    change ‖T₁ (T₂ h)‖ ^ 2 + ‖contractionDefect T₂ (Q (T₁ h))‖ ^ 2 +
      ‖Q (contractionDefect T₁ h)‖ ^ 2 = ‖h‖ ^ 2
    rw [norm_unitary_apply hQ, norm_contractionDefect_sq hT₂, norm_contractionDefect_sq hT₁,
      norm_unitary_apply hQ, show T₁ (T₂ h) = T₂ (Q (T₁ h)) from DFunLike.congr_fun hcomm h]
    ring
  let uL := (pairLpEquiv (WithLp 2 (H × H))).trans
    ((lpSeqEquiv fun _ ↦ G_op * rG Qu * G_op⁻¹).trans (pairLpEquiv (WithLp 2 (H × H))).symm)
  obtain ⟨hV₁, hV₂, hQt_u, hdil, hcoext, hQt_red, hQt_emb⟩ :=
    pair_dilation_package T₁ T₂ Q hT₁ hT₂ hQ G_op uL (mkQtilde₂ Qu G_op) rfl
  have hV_comm : mkV₁ T₁ hT₁ Qu G_op ∘L mkV₂ T₂ hT₂ Qu G_op =
      mkV₂ T₂ hT₂ Qu G_op ∘L mkQtilde₂ Qu G_op ∘L mkV₁ T₁ hT₁ Qu G_op := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change T₁ (T₂ x.fst) = T₂ (Q (T₁ x.fst))
      exact DFunLike.congr_fun hcomm x.fst
    · apply (pairLpEquiv (WithLp 2 (H × H))).injective; ext k
      change pairLpEquiv (WithLp 2 (H × H)) (mkV₁ T₁ hT₁ Qu G_op (mkV₂ T₂ hT₂ Qu G_op x)).snd k =
        pairLpEquiv (WithLp 2 (H × H))
          (mkV₂ T₂ hT₂ Qu G_op (mkQtilde₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op x))).snd k
      rcases k with _ | m
      · rw [v₁_v₂_snd_pair_zero, hG_op, v₂_qtilde₂_v₁_snd_pair_zero]
        rfl
      · rw [v₁_v₂_snd_pair_succ, v₂_qtilde₂_v₁_snd_pair_succ]
  exact ⟨WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2), inferInstance, inferInstance,
    inferInstance, withLpInl H (lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2),
    mkV₁ T₁ hT₁ Qu G_op, mkV₂ T₂ hT₂ Qu G_op, mkQtilde₂ Qu G_op,
    hV₁, hV₂, hQt_u, hV_comm, hdil, hcoext, hQt_red, hQt_emb⟩

/-- **Theorem 2.1 (Case III) of Barik–Bisai (`arXiv:2210.10617v1`).** Every pair $(T_1, T_2)$ of
contractions with $T_1 T_2 = T_2 T_1 Q$ ($Q$ unitary) admits an explicit isometric co-extension
dilation $(V_1, V_2)$ satisfying $V_1 V_2 = V_2 V_1 \widetilde{Q}$ with $\widetilde{Q} = Q \oplus
\bigoplus_{0}^{\infty} Q$, $H$ reducing for $\widetilde{Q}$, and $\widetilde{Q}|_H = Q$. -/
theorem exists_opQCommuting_isometric_dilation_right {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ Q : H →L[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁ ∘L Q) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (V₁ V₂ Qtilde : K →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧ Qtilde ∈ unitary (K →L[ℂ] K) ∧
      V₁ ∘L V₂ = V₂ ∘L V₁ ∘L Qtilde ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
  let Qu := unitaryToLIE hQ
  obtain ⟨G_op, hG_op⟩ := exists_unitary_G_for_pair T₁ T₂ Q
      (contractionDefect T₂ ∘L T₁ ∘L Q) (contractionDefect T₁ ∘L Q) hT₁ hT₂ hQ fun h ↦ by
    change ‖T₁ (T₂ h)‖ ^ 2 + ‖contractionDefect T₂ (T₁ (Q h))‖ ^ 2 +
      ‖contractionDefect T₁ (Q h)‖ ^ 2 = ‖h‖ ^ 2
    rw [norm_contractionDefect_sq hT₂, norm_contractionDefect_sq hT₁, norm_unitary_apply hQ,
      show T₁ (T₂ h) = T₂ (T₁ (Q h)) from DFunLike.congr_fun hcomm h]
    ring
  obtain ⟨hV₁, hV₂, hQt_u, hdil, hcoext, hQt_red, hQt_emb⟩ :=
    pair_dilation_package T₁ T₂ Q hT₁ hT₂ hQ G_op (lpSeqEquiv fun _ ↦ rE Qu) (mkQtilde₁ Qu) rfl
  have hV_comm : mkV₁ T₁ hT₁ Qu G_op ∘L mkV₂ T₂ hT₂ Qu G_op =
      mkV₂ T₂ hT₂ Qu G_op ∘L mkV₁ T₁ hT₁ Qu G_op ∘L mkQtilde₁ Qu := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change T₁ (T₂ x.fst) = T₂ (T₁ (Q x.fst))
      exact DFunLike.congr_fun hcomm x.fst
    · apply (pairLpEquiv (WithLp 2 (H × H))).injective; ext k
      change pairLpEquiv (WithLp 2 (H × H)) (mkV₁ T₁ hT₁ Qu G_op (mkV₂ T₂ hT₂ Qu G_op x)).snd k =
        pairLpEquiv (WithLp 2 (H × H))
          (mkV₂ T₂ hT₂ Qu G_op (mkV₁ T₁ hT₁ Qu G_op (mkQtilde₁ Qu x))).snd k
      rcases k with _ | m
      · rw [v₁_v₂_snd_pair_zero, hG_op, v₂_v₁_snd_pair_zero]
        rfl
      · rw [v₁_v₂_snd_pair_succ, v₂_v₁_snd_pair_succ, mkQtilde₁_snd_pair, lie_inv_apply_self]
  exact ⟨WithLp 2 (H × lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2), inferInstance, inferInstance,
    inferInstance, withLpInl H (lp (fun _ : ℕ ↦ WithLp 2 (H × H)) 2),
    mkV₁ T₁ hT₁ Qu G_op, mkV₂ T₂ hT₂ Qu G_op, mkQtilde₁ Qu,
    hV₁, hV₂, hQt_u, hV_comm, hdil, hcoext, hQt_red, hQt_emb⟩

/-- **Theorem 2.1 of Barik–Bisai (`arXiv:2210.10617v1`).** Every pair $(T_1, T_2)$ of
$Q$-commuting contractions on a complex Hilbert space $H$ (where $Q$ is unitary) dilates
simultaneously to a pair of $\widetilde{Q}$-commuting isometries $(V_1, V_2)$ on a larger
Hilbert space $K \supseteq H$ that co-extend $(T_1, T_2)$, with $H$ reducing for the unitary
$\widetilde{Q}$ and $\widetilde{Q}|_H = Q$. -/
theorem exists_opQCommuting_isometric_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ Q : H →L[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : IsOpQCommuting Q T₁ T₂) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (V₁ V₂ Qtilde : K →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧ Qtilde ∈ unitary (K →L[ℂ] K) ∧
      IsOpQCommuting Qtilde V₁ V₂ ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
  rcases isOpQCommuting_iff.mp hcomm with hL | hM | hR
  · obtain ⟨K, i₁, i₂, i₃, ι, V₁, V₂, Qt, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
      exists_opQCommuting_isometric_dilation_left T₁ T₂ Q hT₁ hT₂ hQ hL
    exact ⟨K, i₁, i₂, i₃, ι, V₁, V₂, Qt, h1, h2, h3, isOpQCommuting_iff.mpr (Or.inl h4),
      h5, h6, h7, h8⟩
  · obtain ⟨K, i₁, i₂, i₃, ι, V₁, V₂, Qt, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      exists_opQCommuting_isometric_dilation_mid T₁ T₂ Q hT₁ hT₂ hQ hM
    exact ⟨K, i₁, i₂, i₃, ι, V₁, V₂, Qt, h1, h2, h3,
      isOpQCommuting_iff.mpr (Or.inr (Or.inl h4)), h5, h6, h7, h8⟩
  · obtain ⟨K, i₁, i₂, i₃, ι, V₁, V₂, Qt, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      exists_opQCommuting_isometric_dilation_right T₁ T₂ Q hT₁ hT₂ hQ hR
    exact ⟨K, i₁, i₂, i₃, ι, V₁, V₂, Qt, h1, h2, h3,
      isOpQCommuting_iff.mpr (Or.inr (Or.inr h4)), h5, h6, h7, h8⟩

end Theorem21

end Papers.arxiv_2210_10617
