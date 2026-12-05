module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.HodgeConstructions

import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth Hodge Raising and Lowering Lifts

This module lifts the pointwise Hodge raising and lowering operators of `HodgeConstructions` to
smooth differential forms on manifolds:

1. Dimension helpers (`tangentSpace_finrank_eq`, `model_finrank_eq_of_orientation`).
2. Smooth raising (`RoughForm.hodgeRaise`, `IsSmoothForm.hodgeRaise`, `SmoothForm.hodgeRaise`,
   `SmoothForm.hodgeRaiseLinear`) from a smooth top-degree form `Ω` and smooth type-`(2, 0)`
   tensor field `Hfield` (`\eqref{defHodge2}`).
3. Smooth lowering (`RoughForm.hodgeLower`, `IsSmoothForm.hodgeLower`, `SmoothForm.hodgeLower`,
   `SmoothForm.hodgeLowerLinear`) from a smooth top-degree polyvector `ΩTilde` and smooth
   type-`(0, 2)` tensor field `hTildeField` (`\eqref{omegaabcdviatildehab}`).
4. Smoothness criterion `isSmoothForm_topPolyvector_of_volumeForm` for a dual top-degree
   polyvector inverse to a nowhere-vanishing smooth top-degree form.
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2206_09788

section SmoothHodgeLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem tangentSpace_finrank_eq {n : ℕ} (hE : finrank ℝ E = n + 1) (x : M) :
    finrank ℝ (TangentSpace I x) = n + 1 :=
  ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq.trans hE

omit [IsManifold I ∞ M] in
theorem model_finrank_eq_of_orientation {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) : finrank ℝ E = m :=
  o.card_eq.symm.trans (Fintype.card_fin m)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) (x₀ : M)
    (hf : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f i) x₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∏ i ∈ s, f i y) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffAt_const
  | @insert a s ha ih =>
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ f a y * ∏ i ∈ s, f i y) x₀ :=
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha] using h1

private lemma multilinear_expand_vec {W : Type*} [AddCommGroup W] [Module ℝ W] {k m : ℕ}
    (f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ W) ℝ) (v : Fin k → W) (b : Fin m → W)
    (C : Fin k → Fin m → ℝ) (hv : ∀ r, v r = ∑ d, C r d • b d) :
    f v = ∑ d : Fin k → Fin m, (∏ r : Fin k, C r (d r)) * f (b ∘ d) := by
  conv_lhs => rw [show v = fun r ↦ ∑ d ∈ Finset.univ, C r d • b d from funext hv]
  rw [f.map_sum_finset, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [f.map_smul_univ, smul_eq_mul]; rfl

private lemma fin_append_update_left {W : Type*} {p q : ℕ} {_ : DecidableEq (Fin p)}
    (u : Fin p → W) (w : Fin q → W) (i : Fin p) (z : W) :
    Fin.append (Function.update u i z) w =
      Function.update (Fin.append u w) (finSumFinEquiv (m := p) (n := q) (Sum.inl i)) z := by
  ext idx; obtain ⟨r | s, rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective idx
  · by_cases hri : r = i <;>
      simp [hri, Function.update_apply, finSumFinEquiv_apply_left, Fin.append_left]
  · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
    simp [finSumFinEquiv_apply_right, Fin.append_right]

private lemma fin_append_update_right {W : Type*} {p q : ℕ} {_ : DecidableEq (Fin q)}
    (u : Fin p → W) (v : Fin q → W) (i : Fin q) (z : W) :
    Fin.append u (Function.update v i z) =
      Function.update (Fin.append u v) (finSumFinEquiv (m := p) (n := q) (Sum.inr i)) z := by
  ext idx; obtain ⟨r | s, rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective idx
  · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
    simp [finSumFinEquiv_apply_left, Fin.append_left]
  · by_cases hsi : s = i <;>
      simp [hsi, Function.update_apply, finSumFinEquiv_apply_right, Fin.append_right]

private lemma cam_expand_prefix {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {p q : ℕ} (Ω : W [⋀^Fin (p + q)]→L[ℝ] ℝ) (u : Fin p → W) (w : Fin q → W)
    (b : Fin (p + q) → W) (C : Fin p → Fin (p + q) → ℝ) (hu : ∀ r, u r = ∑ d, C r d • b d) :
    Ω (Fin.append u w) =
      ∑ d : Fin p → Fin (p + q), (∏ r : Fin p, C r (d r)) * Ω (Fin.append (b ∘ d) w) :=
  multilinear_expand_vec
    { toFun := fun u' ↦ Ω (Fin.append u' w)
      map_update_add' := fun u' i x y ↦ by rw [fin_append_update_left, fin_append_update_left,
        fin_append_update_left, Ω.map_update_add]
      map_update_smul' := fun u' i c x ↦ by
        rw [fin_append_update_left, fin_append_update_left, Ω.map_update_smul, RingHom.id_apply] }
    u b C hu

private lemma cam_expand_suffix {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {p q : ℕ} (Ω : W [⋀^Fin (p + q)]→L[ℝ] ℝ) (u : Fin p → W) (v : Fin q → W)
    (b : Fin (p + q) → W) (C : Fin q → Fin (p + q) → ℝ) (hv : ∀ t, v t = ∑ d, C t d • b d) :
    Ω (Fin.append u v) =
      ∑ d : Fin q → Fin (p + q), (∏ t : Fin q, C t (d t)) * Ω (Fin.append u (b ∘ d)) :=
  multilinear_expand_vec
    { toFun := fun v' ↦ Ω (Fin.append u v')
      map_update_add' := fun v' i x y ↦ by rw [fin_append_update_right, fin_append_update_right,
        fin_append_update_right, Ω.map_update_add]
      map_update_smul' := fun v' i c x ↦ by
        rw [fin_append_update_right, fin_append_update_right, Ω.map_update_smul, RingHom.id_apply] }
    v b C hv

/-- Rough `q`-form obtained by raising indices of a top-degree form `Ω` with a type-`(2, 0)`
tensor field `Hfield` (`\eqref{defHodge2}`). -/
def RoughForm.hodgeRaise {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (Hfield : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (Ω : RoughForm I M ℝ (n + 1)) (hpq : p + q = n + 1)
    (α : RoughForm I M ℝ p) : RoughForm I M ℝ q :=
  fun x ↦ hodgeRaiseAt (tangentSpace_finrank_eq hE x) (Hfield x) (Ω x) hpq (α x)

/-- Smoothness of `RoughForm.hodgeRaise` when `Hfield`, `Ω`, and `α` are smooth. -/
theorem IsSmoothForm.hodgeRaise {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    {Hfield : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hH : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)), ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _) (fun hy ↦ Hfield y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀)
    {Ω : RoughForm I M ℝ (n + 1)} (hΩ : IsSmoothForm I ∞ Ω) (hpq : p + q = n + 1)
    {α : RoughForm I M ℝ p} (hα : IsSmoothForm I ∞ α) :
    IsSmoothForm I ∞ (RoughForm.hodgeRaise hE Hfield Ω hpq α) := by
  classical
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at hΩ hα ⊢
  intro x₀ v
  let e₀ := trivializationAt E (TangentSpace I) x₀
  let b : Basis (Fin (n + 1)) ℝ E := finBasisOfFinrankEq ℝ E hE
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let term : (Fin p → Fin (n + 1)) → (Fin p → Fin (n + 1)) → M → ℝ := fun a aHat y ↦
    α y (e₀.symmL ℝ y ∘ (b ∘ a)) *
      ((∏ r : Fin p, if hy : y ∈ e₀.baseSet then
          Hfield y (continuousDualBasis (e₀.basisAt b hy) (a r))
            (continuousDualBasis (e₀.basisAt b hy) (aHat r))
        else 0) *
      Ω y (e₀.symmL ℝ y ∘ (Fin.append (b ∘ aHat) v ∘ finCongr hpq.symm)))
  have hsum_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ((Nat.factorial p : ℝ)⁻¹) *
      ∑ a : Fin p → Fin (n + 1), ∑ aHat : Fin p → Fin (n + 1), term a aHat y) x₀ :=
    contMDiffAt_const.mul (ContMDiffAt.sum fun a _ ↦ ContMDiffAt.sum fun aHat _ ↦
      (hα x₀ (b ∘ a)).mul ((contMDiffAt_finset_prod Finset.univ _ x₀ fun r _ ↦
        hH x₀ b (a r) (aHat r)).mul (hΩ x₀ (Fin.append (b ∘ aHat) v ∘ finCongr hpq.symm))))
  refine hsum_smooth.congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
  let fy := e₀.basisAt b hy
  have hfy_eq (i : Fin (n + 1)) : fy i = e₀.symmL ℝ y (b i) :=
    TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) i
  rw [RoughForm.hodgeRaise, hodgeRaiseAt_eq_of_basis _ (Hfield y) (Ω y) hpq fy]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  let Ωpq : TangentSpace I y [⋀^Fin (p + q)]→L[ℝ] ℝ :=
    ((Ω y).toAlternatingMap.domDomCongr (finCongr hpq.symm)).toContinuousAlternatingMap
  have hrew (z : Fin (p + q) → TangentSpace I y) : Ω y (z ∘ finCongr hpq.symm) = Ωpq z := by
    dsimp only [Ωpq]
    rw [AlternatingMap.coe_toContinuousAlternatingMap, AlternatingMap.domDomCongr_apply]; rfl
  have hexp_a := cam_expand_prefix Ωpq
    (sharpCovector (Hfield y) ∘ continuousDualBasis fy ∘ a) (e₀.symmL ℝ y ∘ v)
    (fy ∘ finCongr hpq) (fun r d ↦ Hfield y (continuousDualBasis fy (a r))
      (continuousDualBasis fy (finCongr hpq d))) (fun r ↦ by
      rw [Function.comp_apply, sharpCovector_eq_of_basis (Hfield y) fy]
      exact (Fintype.sum_equiv (finCongr hpq) _ _ fun _ ↦ rfl).symm)
  rw [hrew, hexp_a, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin p ↦ finCongr hpq) _ _ fun aHat ↦ ?_
  have ha_comp : fy ∘ a = e₀.symmL ℝ y ∘ (b ∘ a) := funext fun r ↦ hfy_eq (a r)
  have happ_comp :
      Fin.append (fy ∘ ((Equiv.piCongrRight fun _ : Fin p ↦ finCongr hpq) aHat))
        (e₀.symmL ℝ y ∘ v) ∘ finCongr hpq.symm =
      e₀.symmL ℝ y ∘ (Fin.append (b ∘ ((Equiv.piCongrRight fun _ : Fin p ↦ finCongr hpq) aHat))
        v ∘ finCongr hpq.symm) := by
    ext idx; obtain ⟨r | s, hs⟩ := finSumFinEquiv.surjective (finCongr hpq.symm idx)
    · simp [Fin.append, ← hs, hfy_eq]
    · simp [Fin.append, ← hs]
  dsimp only [term]
  rw [ha_comp, ← hrew]
  congr 1; congr 1
  · symm; exact Finset.prod_congr rfl fun r _ ↦ dite_eq_left_of_eq_true (eq_true hy)
  · exact congrArg (Ω y) happ_comp

/-- Smooth `q`-form obtained by raising indices of `Ω` via `Hfield` (`\eqref{defHodge2}`). -/
def SmoothForm.hodgeRaise {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (Hfield : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)), ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _) (fun hy ↦ Hfield y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀)
    (Ω : SmoothForm I M ℝ (n + 1)) (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) : SmoothForm I M ℝ q :=
  ⟨RoughForm.hodgeRaise hE Hfield Ω.1 hpq α.1,
    (IsSmoothForm.hodgeRaise hE hH Ω.isSmoothForm hpq α.isSmoothForm).mem_smoothBundleForms⟩

theorem SmoothForm.hodgeRaise_apply_at {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (Hfield : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)), ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _) (fun hy ↦ Hfield y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀)
    (Ω : SmoothForm I M ℝ (n + 1)) (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (SmoothForm.hodgeRaise hE Hfield hH Ω hpq α).1 x =
      hodgeRaiseAt (tangentSpace_finrank_eq hE x) (Hfield x) (Ω.1 x) hpq (α.1 x) := by
  rw [SmoothForm.hodgeRaise.eq_def]
  exact RoughForm.hodgeRaise.eq_def hE Hfield Ω.1 hpq α.1 x

/-- Linear map bundle for `SmoothForm.hodgeRaise`. -/
def SmoothForm.hodgeRaiseLinear {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (Hfield : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)), ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _) (fun hy ↦ Hfield y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀)
    (Ω : SmoothForm I M ℝ (n + 1)) (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q where
  toFun α := SmoothForm.hodgeRaise hE Hfield hH Ω hpq α
  map_add' α β := by
    ext x v; simp only [SmoothForm.hodgeRaise_apply_at]
    exact DFunLike.congr_fun (hodgeRaiseAt_add _ (Hfield x) (Ω.1 x) hpq (α.1 x) (β.1 x)) v
  map_smul' c α := by
    ext x v; simp only [SmoothForm.hodgeRaise_apply_at]
    exact DFunLike.congr_fun (hodgeRaiseAt_smul _ (Hfield x) (Ω.1 x) hpq c (α.1 x)) v

@[simp]
theorem SmoothForm.hodgeRaiseLinear_apply {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (Hfield : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)), ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _) (fun hy ↦ Hfield y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀)
    (Ω : SmoothForm I M ℝ (n + 1)) (hpq : p + q = n + 1) (α : SmoothForm I M ℝ p) :
    SmoothForm.hodgeRaiseLinear hE Hfield hH Ω hpq α =
      SmoothForm.hodgeRaise hE Hfield hH Ω hpq α := by
  rw [SmoothForm.hodgeRaiseLinear.eq_def]; rfl

/-- Rough `q`-form obtained by lowering indices of a top-degree polyvector `ΩTilde` with a
type-`(0, 2)` tensor field `hTildeField`
(`\eqref{omegaabcdviatildehab}`, `\eqref{omegaabcdviakab1}`). -/
def RoughForm.hodgeLower {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (hTildeField : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α : RoughForm I M ℝ p) : RoughForm I M ℝ q :=
  fun x ↦ hodgeLowerAt (tangentSpace_finrank_eq hE x) (hTildeField x) (ΩTilde x) hpq (α x)

/-- Smoothness of `RoughForm.hodgeLower` when `hTildeField`, `ΩTilde`, and `α` are smooth. -/
theorem IsSmoothForm.hodgeLower {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    {hTildeField : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hhTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ hTildeField y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀)
    {ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hΩTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (c : Fin (n + 1) → Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ ΩTilde y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) ∘ c))
        (fun _ ↦ 0)) x₀)
    (hpq : p + q = n + 1) {α : RoughForm I M ℝ p} (hα : IsSmoothForm I ∞ α) :
    IsSmoothForm I ∞ (RoughForm.hodgeLower hE hTildeField ΩTilde hpq α) := by
  classical
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at hα ⊢
  intro x₀ v
  let e₀ := trivializationAt E (TangentSpace I) x₀
  let b : Basis (Fin (n + 1)) ℝ E := finBasisOfFinrankEq ℝ E hE
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let term : (Fin p → Fin (n + 1)) → (Fin q → Fin (n + 1)) → M → ℝ := fun a bHat y ↦
    α y (e₀.symmL ℝ y ∘ (b ∘ a)) *
      ((if hy : y ∈ e₀.baseSet then
          ΩTilde y (Fin.append (continuousDualBasis (e₀.basisAt b hy) ∘ a)
            (continuousDualBasis (e₀.basisAt b hy) ∘ bHat) ∘ finCongr hpq.symm)
        else 0) *
      ∏ s : Fin q, ∑ j : Fin (n + 1), b.repr (v s) j *
        if hy : y ∈ e₀.baseSet then
          hTildeField y (e₀.basisAt b hy j) (e₀.basisAt b hy (bHat s))
        else 0)
  have hsum_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ((Nat.factorial p : ℝ)⁻¹) *
      ∑ a : Fin p → Fin (n + 1), ∑ bHat : Fin q → Fin (n + 1), term a bHat y) x₀ := by
    refine contMDiffAt_const.mul (ContMDiffAt.sum fun a _ ↦ ContMDiffAt.sum fun bHat _ ↦ ?_)
    refine (hα x₀ (b ∘ a)).mul (ContMDiffAt.mul ?_ (contMDiffAt_finset_prod Finset.univ _ x₀
      fun s _ ↦ ContMDiffAt.sum fun j _ ↦ contMDiffAt_const.mul (hhTilde x₀ b j (bHat s))))
    refine (hΩTilde x₀ b (Fin.append a bHat ∘ finCongr hpq.symm)).congr_of_eventuallyEq ?_
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
    dsimp only [e₀]
    rw [dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hy)]
    congr 1; ext idx; obtain ⟨r | s, hs⟩ := finSumFinEquiv.surjective (finCongr hpq.symm idx)
    · simp [Fin.append, ← hs]
    · simp [Fin.append, ← hs]
  refine hsum_smooth.congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
  let fy := e₀.basisAt b hy
  have hfy_eq (i : Fin (n + 1)) : fy i = e₀.symmL ℝ y (b i) :=
    TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) i
  rw [RoughForm.hodgeLower, hodgeLowerAt_eq_of_basis _ (hTildeField y) (ΩTilde y) hpq fy]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  let ΩTpq : (TangentSpace I y →L[ℝ] ℝ) [⋀^Fin (p + q)]→L[ℝ] ℝ :=
    ((ΩTilde y).toAlternatingMap.domDomCongr (finCongr hpq.symm)).toContinuousAlternatingMap
  have hrew (z : Fin (p + q) → (TangentSpace I y →L[ℝ] ℝ)) :
      ΩTilde y (z ∘ finCongr hpq.symm) = ΩTpq z := by
    dsimp only [ΩTpq]
    rw [AlternatingMap.coe_toContinuousAlternatingMap, AlternatingMap.domDomCongr_apply]; rfl
  have hexp_b := cam_expand_suffix ΩTpq (continuousDualBasis fy ∘ a)
    (hTildeField y ∘ (e₀.symmL ℝ y ∘ v)) (continuousDualBasis fy ∘ finCongr hpq)
    (fun s (d : Fin (p + q)) ↦ hTildeField y (e₀.symmL ℝ y (v s)) (fy (finCongr hpq d)))
    (fun s ↦ by
      ext w; rw [Function.comp_apply, sum_apply, ← fy.sum_repr w]
      conv_lhs => rw [map_sum]
      refine (Fintype.sum_equiv (finCongr hpq) _ _ fun d ↦ ?_).symm
      simp only [Function.comp_apply, map_smul, smul_apply, smul_eq_mul, continuousDualBasis_apply,
        Basis.repr_sum_self, mul_comm])
  rw [hrew, hexp_b, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin q ↦ finCongr hpq) _ _ fun bHat ↦ ?_
  have ha_comp : fy ∘ a = e₀.symmL ℝ y ∘ (b ∘ a) := funext fun r ↦ hfy_eq (a r)
  have hprod_eq :
      (∏ s : Fin q, ∑ j : Fin (n + 1), b.repr (v s) j *
          if hy' : y ∈ e₀.baseSet then hTildeField y (e₀.basisAt b hy' j)
            (e₀.basisAt b hy' ((Equiv.piCongrRight fun _ : Fin q ↦ finCongr hpq) bHat s))
          else 0) =
      ∏ s : Fin q, hTildeField y (e₀.symmL ℝ y (v s)) (fy (finCongr hpq (bHat s))) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hv_s : e₀.symmL ℝ y (v s) = ∑ j : Fin (n + 1), b.repr (v s) j • fy j := by
      conv_lhs => rw [← b.sum_repr (v s), map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hfy_eq]
    rw [hv_s, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, dite_eq_left_of_eq_true (eq_true hy)]; rfl
  dsimp only [term]
  rw [ha_comp, hprod_eq, ← hrew, dite_eq_left_of_eq_true (eq_true hy)]
  exact congrArg (α y (e₀.symmL ℝ y ∘ (b ∘ a)) * ·) (mul_comm _ _)

/-- Smooth `q`-form obtained by lowering indices of `ΩTilde` via `hTildeField`
(`\eqref{omegaabcdviatildehab}`, `\eqref{omegaabcdviakab1}`). -/
def SmoothForm.hodgeLower {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (hTildeField : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hhTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ hTildeField y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀)
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hΩTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (c : Fin (n + 1) → Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ ΩTilde y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) ∘ c))
        (fun _ ↦ 0)) x₀)
    (hpq : p + q = n + 1) (α : SmoothForm I M ℝ p) : SmoothForm I M ℝ q :=
  ⟨RoughForm.hodgeLower hE hTildeField ΩTilde hpq α.1,
    (IsSmoothForm.hodgeLower hE hhTilde hΩTilde hpq α.isSmoothForm).mem_smoothBundleForms⟩

theorem SmoothForm.hodgeLower_apply_at {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (hTildeField : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hhTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ hTildeField y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀)
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hΩTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (c : Fin (n + 1) → Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ ΩTilde y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) ∘ c))
        (fun _ ↦ 0)) x₀)
    (hpq : p + q = n + 1) (α : SmoothForm I M ℝ p) (x : M) :
    (SmoothForm.hodgeLower hE hTildeField hhTilde ΩTilde hΩTilde hpq α).1 x =
      hodgeLowerAt (tangentSpace_finrank_eq hE x) (hTildeField x) (ΩTilde x) hpq (α.1 x) := by
  rw [SmoothForm.hodgeLower.eq_def]
  exact RoughForm.hodgeLower.eq_def hE hTildeField ΩTilde hpq α.1 x

/-- Linear map bundle for `SmoothForm.hodgeLower`. -/
def SmoothForm.hodgeLowerLinear {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (hTildeField : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hhTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ hTildeField y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀)
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hΩTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (c : Fin (n + 1) → Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ ΩTilde y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) ∘ c))
        (fun _ ↦ 0)) x₀)
    (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q where
  toFun α := SmoothForm.hodgeLower hE hTildeField hhTilde ΩTilde hΩTilde hpq α
  map_add' α β := by
    ext x v; simp only [SmoothForm.hodgeLower_apply_at]
    exact DFunLike.congr_fun (hodgeLowerAt_add _ (hTildeField x) (ΩTilde x) hpq (α.1 x) (β.1 x)) v
  map_smul' c α := by
    ext x v; simp only [SmoothForm.hodgeLower_apply_at]
    exact DFunLike.congr_fun (hodgeLowerAt_smul _ (hTildeField x) (ΩTilde x) hpq c (α.1 x)) v

@[simp]
theorem SmoothForm.hodgeLowerLinear_apply {n p q : ℕ} (hE : finrank ℝ E = n + 1)
    (hTildeField : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hhTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ hTildeField y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀)
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hΩTilde : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (c : Fin (n + 1) → Fin (n + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
        (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
        (fun hy ↦ ΩTilde y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) ∘ c))
        (fun _ ↦ 0)) x₀)
    (hpq : p + q = n + 1) (α : SmoothForm I M ℝ p) :
    SmoothForm.hodgeLowerLinear hE hTildeField hhTilde ΩTilde hΩTilde hpq α =
      SmoothForm.hodgeLower hE hTildeField hhTilde ΩTilde hΩTilde hpq α := by
  rw [SmoothForm.hodgeLowerLinear.eq_def]; rfl

/-- Smoothness of a top-degree polyvector field `ΩTilde` paired inversely with a smooth top-degree
form `Ω`. -/
theorem isSmoothForm_topPolyvector_of_volumeForm {n : ℕ}
    (Ω : SmoothForm I M ℝ (n + 1))
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hinv : ∀ (x : M) (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)),
      Ω.1 x e * ΩTilde x (continuousDualBasis e) = 1)
    (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (c : Fin (n + 1) → Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
      (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
      (fun hy ↦ ΩTilde y
        (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) ∘ c))
      (fun _ ↦ 0)) x₀ := by
  classical
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let Cmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j : Fin (n + 1) ↦ if c j = i then (1 : ℝ) else 0
  let φ : M → ℝ := fun y ↦ if hy : y ∈ e₀.baseSet then Ω.1 y (e₀.basisAt b hy) else 0
  have hφ_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x₀ := by
    refine ((isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
      Ω.isSmoothForm) x₀ b).congr_of_eventuallyEq ?_
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
    dsimp only [φ, e₀]; rw [dite_eq_left_of_eq_true (eq_true hy)]
    congr 1; ext i; exact TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) i
  have hφ₀_ne : φ x₀ ≠ 0 := by
    dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hx₀)]
    intro h0; have h1 := hinv x₀ (e₀.basisAt b hx₀); rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hquot : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ Cmat.det / φ y) x₀ := by
    have hmul : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ Cmat.det * (φ y)⁻¹) x₀ :=
      (contMDiffAt_const (c := Cmat.det)).mul (hφ_smooth.inv₀ hφ₀_ne)
    simpa only [div_eq_mul_inv] using hmul
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
  rw [dite_eq_left_of_eq_true (eq_true hy)]
  have hev := AlternatingMap.congr_fun
    (AlternatingMap.eq_smul_basis_det (continuousDualBasis (e₀.basisAt b hy))
      (ΩTilde y).toAlternatingMap) (continuousDualBasis (e₀.basisAt b hy) ∘ c)
  change ΩTilde y (continuousDualBasis (e₀.basisAt b hy) ∘ c) =
    ΩTilde y (continuousDualBasis (e₀.basisAt b hy)) *
      (continuousDualBasis (e₀.basisAt b hy)).det
        (continuousDualBasis (e₀.basisAt b hy) ∘ c) at hev
  rw [hev, Basis.det_apply, show (continuousDualBasis (e₀.basisAt b hy)).toMatrix
    (continuousDualBasis (e₀.basisAt b hy) ∘ c) = Cmat from by
      ext i j; simp only [Basis.toMatrix_apply, Function.comp_apply, Basis.repr_self,
        Finsupp.single_apply, Cmat, Matrix.of_apply, eq_comm]]
  have hφy : φ y = Ω.1 y (e₀.basisAt b hy) := dite_eq_left_of_eq_true (eq_true hy)
  have hprod1 := hinv y (e₀.basisAt b hy)
  rw [← hφy] at hprod1
  rw [eq_div_iff (left_ne_zero_of_mul_eq_one hprod1), mul_right_comm, mul_comm _ (φ y),
    hprod1, one_mul]

end SmoothHodgeLift

end Papers.arxiv_2206_09788
