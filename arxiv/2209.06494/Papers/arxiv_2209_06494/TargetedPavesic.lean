module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Abolfazl Aghili, Hanieh Mirebrahimi,
   Ameneh Babaee, "On the Targeted Complexity of a Map", arXiv:2209.06494 (v1),
   https://arxiv.org/abs/2209.06494. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_06494.MapComplexities

/-!
# Pavešić-Type Targeted Topological Complexity of a Map

This module formalizes Sections 3 and 4 of Aghili, Mirebrahimi, and Babaee (`arXiv:2209.06494v1`),
introducing Pavešić-type targeted complexity `TC^P(f, B)` (`pavesicTargetedTC`) for a continuous
map `f : C(X, Y)` and target subset `B : Set X`, together with its functorial properties,
comparisons with `TC^P(f)`, `TC(X, B)`, `TC(Y, f(B))`, `TC^S(f)`, and `TC(Y)`, all four Section 4
examples, and formal repairs for the boundary cases where `π_{f(B)}` fails to be a fibration or
`B` is empty or proper.

## Main declarations

- `Papers.arxiv_2209_06494.pavesicTargetedEndpoints`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC`,
  `Papers.arxiv_2209_06494.strictPavesicTargetedTC`,
  `isHurewiczFibration_pavesicTargetedEndpoints`: Definition 3.1, fiber-saturation fibration
  criterion, and special cases (`B = univ`, `f = id_X`).
- `Papers.arxiv_2209_06494.pavesicTargetedTC_eq_of_homotopic`: repaired Proposition 3.2.
- `Papers.arxiv_2209_06494.strictPavesicTargetedTC_le_comp_left`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_le_comp_left_of_isEmbedding`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_le_comp_left`: Proposition 3.3 (, left
  composition with a map injective or topologically embedding on `f '' B`).
- `Papers.arxiv_2209_06494.pavesicTargetedTC_prodMap_le`: Proposition 3.4 (product inequality
  `TC^P(f × g, B × D) ≤ TC^P(f, B) + TC^P(g, D)` under normality).
- `Papers.arxiv_2209_06494.pavesicTargetedTC_le_pavesicFibrationTC`: repaired Proposition 4.1.
- `Papers.arxiv_2209_06494.pavesicTargetedTC_empty`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_singleton_eq_normalizedLSCategory`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_const_eq_sectionalCategory_evalZero`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_const_le_shortRelativeTC`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_const_univ`: Section 4 Examples (items 1–3).
- `Papers.arxiv_2209_06494.shortRelativeTC_le_strictPavesicTargetedTC`,
  `Papers.arxiv_2209_06494.shortRelativeTC_le_pavesicTargetedTC_of_isEmbedding`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_le_shortRelativeTC_codomain`,
  `Papers.arxiv_2209_06494.scottMapTC_le_pavesicTargetedTC_of_preimage_eq`,
  `Papers.arxiv_2209_06494.scottMapTC_le_strictPavesicTargetedTC_of_preimage_eq`,
  `Papers.arxiv_2209_06494.nullhomotopic_of_pavesicTargetedTC_eq_zero`,
  `Papers.arxiv_2209_06494.nullhomotopic_of_strictPavesicTargetedTC_eq_zero`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_eq_zero_of_contractible`,
  `Papers.arxiv_2209_06494.pavesicTargetedTC_univ_eq_chain_of_hasHomotopySection`: Propositions
  4.3–4.5 and Corollaries 4.6–4.7.
-/

public section

open Set ContinuousMap TopologicalSpace Topology
open scoped unitInterval

namespace Papers.arxiv_2209_06494

/-! ### 1. Targeted Endpoint Map `\pi_{f(B)}` and `TC^P(f, B)` -/

section TargetedEndpoints

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pavešić's targeted endpoint evaluation map `\pi_{f(B)} : P_{X × B} → X × f(B)` sending
`\gamma` (with `\gamma(1) \in B`) to `(\gamma(0), f(\gamma(1)))`
(Aghili--Mirebrahimi--Babaee, Section 3, Definition ). -/
@[expose] def pavesicTargetedEndpoints (f : C(X, Y)) (B : Set X) :
    C(TauCeti.RelativePathSpace X B, X × (f '' B)) where
  toFun γ := (γ.1 0, ⟨f (γ.1 1), ⟨γ.1 1, γ.2, rfl⟩⟩)
  continuous_toFun :=
    ((continuous_eval_const 0).comp continuous_subtype_val).prodMk
      ((f.continuous.comp ((continuous_eval_const 1).comp continuous_subtype_val)).subtype_mk _)

theorem pavesicTargetedEndpoints_apply (f : C(X, Y)) (B : Set X)
    (γ : TauCeti.RelativePathSpace X B) :
    pavesicTargetedEndpoints f B γ = (γ.1 0, ⟨f (γ.1 1), ⟨γ.1 1, γ.2, rfl⟩⟩) := rfl

/-- **Targeted complexity of a map** `TC^P(f, B) := Secat(\pi_{f(B)})`
(Aghili--Mirebrahimi--Babaee, Section 3, Definition ). -/
@[expose] noncomputable def pavesicTargetedTC (f : C(X, Y)) (B : Set X) : ℕ∞ :=
  TauCeti.sectionalCategory (pavesicTargetedEndpoints f B)

/-- Strict open-cover version `strictSectionalCategory (\pi_{f(B)})` (matching the explicit
strict partial-section formulation in Definition ). -/
@[expose] noncomputable def strictPavesicTargetedTC (f : C(X, Y)) (B : Set X) : ℕ∞ :=
  TauCeti.strictSectionalCategory (pavesicTargetedEndpoints f B)

theorem pavesicTargetedTC_def (f : C(X, Y)) (B : Set X) :
    pavesicTargetedTC f B = TauCeti.sectionalCategory (pavesicTargetedEndpoints f B) := rfl

theorem strictPavesicTargetedTC_def (f : C(X, Y)) (B : Set X) :
    strictPavesicTargetedTC f B =
      TauCeti.strictSectionalCategory (pavesicTargetedEndpoints f B) := rfl

/-- Homotopy-section `TC^P(f, B)` is always bounded above by strict-section `TC^P(f, B)`. -/
theorem pavesicTargetedTC_le_strictPavesicTargetedTC (f : C(X, Y)) (B : Set X) :
    pavesicTargetedTC f B ≤ strictPavesicTargetedTC f B :=
  TauCeti.sectionalCategory_le_strictSectionalCategory (pavesicTargetedEndpoints f B)

/-- When `B` is empty, `X × f(∅) = ∅` is covered by the empty cover, so `TC^P(f, ∅) = 0`. -/
@[simp] theorem pavesicTargetedTC_empty (f : C(X, Y)) :
    pavesicTargetedTC f ∅ = 0 := by
  have : IsEmpty (X × (f '' (∅ : Set X))) := by simp
  exact TauCeti.sectionalCategory_of_isEmpty (pavesicTargetedEndpoints f ∅)

@[simp] theorem strictPavesicTargetedTC_empty (f : C(X, Y)) :
    strictPavesicTargetedTC f ∅ = 0 := by
  have : IsEmpty (X × (f '' (∅ : Set X))) := by simp
  exact TauCeti.strictSectionalCategory_of_isEmpty (pavesicTargetedEndpoints f ∅)

private def targetedProdIncl (f : C(X, Y)) (B : Set X) : C(X × (f '' B), X × Y) where
  toFun p := (p.1, p.2.1)
  continuous_toFun := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

private def targetedPathPullbackHomeomorph (f : C(X, Y)) (B : Set X)
    (hfib : f ⁻¹' (f '' B) = B) :
    TauCeti.RelativePathSpace X B ≃ₜ
      {q : (X × (f '' B)) × C(I, X) //
        targetedProdIncl f B q.1 = pavesicEndpoints f q.2} where
  toFun γ := ⟨((γ.1 0, ⟨f (γ.1 1), ⟨γ.1 1, γ.2, rfl⟩⟩), γ.1), rfl⟩
  invFun q := ⟨q.1.2, by
    have h1 : q.1.1.2.1 = f (q.1.2 1) := congrArg Prod.snd q.2
    have hmem : f (q.1.2 1) ∈ f '' B := h1 ▸ q.1.1.2.2
    exact (Set.ext_iff.mp hfib (q.1.2 1)).mp hmem⟩
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨⟨⟨_, ⟨_, _⟩⟩, _⟩, hq⟩
    exact Subtype.ext (Prod.ext
      (Prod.ext (congrArg Prod.fst hq).symm (Subtype.ext (congrArg Prod.snd hq).symm)) rfl)
  continuous_toFun :=
    ((pavesicTargetedEndpoints f B).continuous.prodMk continuous_subtype_val).subtype_mk fun _ ↦
      rfl
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ by
    have h1 : q.1.1.2.1 = f (q.1.2 1) := congrArg Prod.snd q.2
    have hmem : f (q.1.2 1) ∈ f '' B := h1 ▸ q.1.1.2.2
    exact (Set.ext_iff.mp hfib (q.1.2 1)).mp hmem

/-- Special case `B = univ` for a surjective map `f : C(X, Y)` (Section 3, Remark after
Definition ): `TC^P(f, univ) = Secat(\pi_f)`. -/
theorem pavesicTargetedTC_univ_eq (f : C(X, Y)) (hsurj : Function.Surjective f) :
    pavesicTargetedTC f univ = pavesicFibrationTC f := by
  let eE : TauCeti.RelativePathSpace X univ ≃ₜ C(I, X) := Homeomorph.Set.univ C(I, X)
  have himg : f '' univ = univ := by rw [Set.image_univ, hsurj.range_eq]
  let eB : X × (f '' (univ : Set X)) ≃ₜ X × Y :=
    (Homeomorph.refl X).prodCongr ((Homeomorph.setCongr himg).trans (Homeomorph.Set.univ Y))
  rw [pavesicTargetedTC, pavesicFibrationTC_def, TauCeti.sectionalCategory_def,
    TauCeti.sectionalCategory_def]
  congr 1
  refine TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv
    eE.toHomotopyEquiv eB.toHomotopyEquiv ?_
  have hsq : eB.toHomotopyEquiv.toFun.comp (pavesicTargetedEndpoints f univ) =
      (pavesicEndpoints f).comp eE.toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun _ ↦ rfl
  exact hsq ▸ Homotopic.refl _

end TargetedEndpoints

/-- **Fiber-saturated Hurewicz fibration criterion for `\pi_{f(B)}`**: when `f : C(X, Y)` is a
Hurewicz fibration and `f ⁻¹' (f '' B) = B`, `\pi_{f(B)} : P_{X × B} → X × f(B)` is a Hurewicz
fibration as the base change of `\pi_f` along `id_X × incl_{f(B)}`. -/
theorem isHurewiczFibration_pavesicTargetedEndpoints.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{w} f) (B : Set X)
    (hfib : f ⁻¹' (f '' B) = B) :
    TauCeti.IsHurewiczFibration.{w} (pavesicTargetedEndpoints f B) := by
  have hp := (isHurewiczFibration_pavesicEndpoints.{u, v, w} hf).pullback (targetedProdIncl f B)
  exact hp.comp_homeomorph (targetedPathPullbackHomeomorph f B hfib)

/-- Under the fiber-saturation hypothesis `f ⁻¹' (f '' B) = B` on a Hurewicz fibration `f`,
homotopy-section `TC^P(f, B)` and strict-section `strictPavesicTargetedTC f B` agree. -/
theorem pavesicTargetedTC_eq_strictPavesicTargetedTC.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f) (B : Set X)
    (hfib : f ⁻¹' (f '' B) = B) :
    pavesicTargetedTC f B = strictPavesicTargetedTC f B := by
  have hfp : TauCeti.IsHurewiczFibration.{max u v} (pavesicTargetedEndpoints f B) :=
    (isHurewiczFibration_pavesicTargetedEndpoints hf B hfib).down
  exact hfp.strictSectionalCategory_eq.symm

/-- Special case `f = id_X` (Section 3, Remark after Definition ):
`TC^P(id_X, B) = TC(X, B)`. -/
@[simp] theorem pavesicTargetedTC_id_eq (X : Type*) [TopologicalSpace X] (B : Set X) :
    pavesicTargetedTC (ContinuousMap.id X) B = shortRelativeTC X B := by
  let eB : X × ((ContinuousMap.id X) '' B) ≃ₜ X × B :=
    (Homeomorph.refl X).prodCongr (Homeomorph.setCongr (Set.image_id B))
  rw [pavesicTargetedTC, shortRelativeTC_def, TauCeti.relativeTopologicalComplexity_def,
    TauCeti.sectionalCategory_def, TauCeti.sectionalCategory_def]
  congr 1
  refine TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv
    (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv eB.toHomotopyEquiv ?_
  have hsq : eB.toHomotopyEquiv.toFun.comp (pavesicTargetedEndpoints (ContinuousMap.id X) B) =
      (TauCeti.relativePathEndpoints X B).comp
        (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun _ ↦ rfl
  exact hsq ▸ Homotopic.refl _

/-! ### 2. Homotopy Invariance, Composition, and Products -/

section HomotopyCompositionProduct

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- Clamp a real number `r : ℝ` into the unit interval `I = [0, 1]`. -/
@[expose] def clampUnit (r : ℝ) : I :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  ((continuous_const (y := (0 : ℝ))).max
    ((continuous_const (y := (1 : ℝ))).min continuous_id)).subtype_mk
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampUnit_zero : clampUnit 0 = 0 :=
  Subtype.ext (by simp [clampUnit])

private lemma clampUnit_one : clampUnit 1 = 1 :=
  Subtype.ext (by simp [clampUnit])

/-- Re-parameterized concatenation of two unit paths `\alpha, \beta : C(I, X)` with
`\alpha(1) = \beta(0)`. -/
@[expose] noncomputable def concatUnitPath (α β : C(I, X)) (hjoin : α 1 = β 0) : C(I, X) where
  toFun t :=
    if (t : ℝ) ≤ (1 / 2 : ℝ) then
      α (clampUnit (2 * (t : ℝ)))
    else
      β (clampUnit (2 * (t : ℝ) - 1))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const fun t ht ↦ ?_
    · exact α.continuous.comp (continuous_clampUnit.comp
        (continuous_const.mul continuous_subtype_val))
    · exact β.continuous.comp (continuous_clampUnit.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    · have hhalf : (t : ℝ) = 1 / 2 := ht
      have h1 : clampUnit (2 * (t : ℝ)) = 1 := by
        rw [hhalf, show 2 * (1 / 2 : ℝ) = 1 by norm_num, clampUnit_one]
      have h0 : clampUnit (2 * (t : ℝ) - 1) = 0 := by
        rw [hhalf, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, clampUnit_zero]
      rw [h1, h0, hjoin]

/-- Left endpoint of `concatUnitPath α β hjoin` is `α 0`. -/
@[simp] theorem concatUnitPath_zero (α β : C(I, X)) (hjoin : α 1 = β 0) :
    concatUnitPath α β hjoin 0 = α 0 := by
  dsimp [concatUnitPath]
  rw [ite_eq_left (by norm_num),
    show (2 : ℝ) * 0 = 0 by norm_num, clampUnit_zero]

/-- Right endpoint of `concatUnitPath α β hjoin` is `β 1`. -/
@[simp] theorem concatUnitPath_one (α β : C(I, X)) (hjoin : α 1 = β 0) :
    concatUnitPath α β hjoin 1 = β 1 := by
  dsimp [concatUnitPath]
  rw [ite_eq_right (by norm_num),
    show (2 : ℝ) * 1 - 1 = 1 by norm_num, clampUnit_one]

/-- Continuity of `concatUnitPath` in families of paths. -/
theorem continuous_concatUnitPath {T : Type*} [TopologicalSpace T]
    (α β : C(T, C(I, X))) (hjoin : ∀ t : T, α t 1 = β t 0) :
    Continuous (fun t : T ↦ concatUnitPath (α t) (β t) (hjoin t)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
    fun p hp ↦ ?_
  · exact continuous_eval.comp ((α.continuous.comp continuous_fst).prodMk
      (continuous_clampUnit.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))))
  · exact continuous_eval.comp ((β.continuous.comp continuous_fst).prodMk
      (continuous_clampUnit.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
  · have hhalf : (p.2 : ℝ) = 1 / 2 := hp
    have h1 : clampUnit (2 * (p.2 : ℝ)) = 1 := by
      rw [hhalf, show 2 * (1 / 2 : ℝ) = 1 by norm_num, clampUnit_one]
    have h0 : clampUnit (2 * (p.2 : ℝ) - 1) = 0 := by
      rw [hhalf, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, clampUnit_zero]
    rw [h1, h0, hjoin p.1]

end HomotopyCompositionProduct

/-- **Repaired Proposition 3.2**: if `f, g : C(X, Y)` are homotopic Hurewicz
fibrations with `f '' B = g '' B` and fiber-saturated targets `f ⁻¹' (f '' B) = B` and
`g ⁻¹' (g '' B) = B`, then `TC^P(f, B) = TC^P(g, B)`. -/
theorem pavesicTargetedTC_eq_of_homotopic.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f)
    (hg : TauCeti.IsHurewiczFibration.{max (max u v) w} g) (hfg : f.Homotopic g)
    (B : Set X) (himg : f '' B = g '' B)
    (hfib_f : f ⁻¹' (f '' B) = B) (hfib_g : g ⁻¹' (g '' B) = B) :
    pavesicTargetedTC f B = pavesicTargetedTC g B := by
  have hfw : TauCeti.IsHurewiczFibration.{max u v} f := hf.down
  have hgw : TauCeti.IsHurewiczFibration.{max u v} g := hg.down
  have hdir : ∀ {f₁ f₂ : C(X, Y)},
      TauCeti.IsHurewiczFibration.{max (max u v) w} f₁ →
      TauCeti.IsHurewiczFibration.{max (max u v) w} f₂ →
      TauCeti.IsHurewiczFibration.{max u v} f₁ →
      f₁.Homotopic f₂ → f₁ '' B = f₂ '' B →
      f₁ ⁻¹' (f₁ '' B) = B → f₂ ⁻¹' (f₂ '' B) = B →
      pavesicTargetedTC f₁ B ≤ pavesicTargetedTC f₂ B := by
    intro f₁ f₂ hf₁ hf₂ hf₁w ⟨H⟩ himg₁₂ hfib₁ hfib₂
    rw [pavesicTargetedTC_eq_strictPavesicTargetedTC hf₁ B hfib₁,
      pavesicTargetedTC_eq_strictPavesicTargetedTC hf₂ B hfib₂,
      strictPavesicTargetedTC, strictPavesicTargetedTC,
      TauCeti.strictSectionalCategory_def, TauCeti.strictSectionalCategory_def]
    refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
    let eSet : (f₁ '' B : Set Y) ≃ₜ (f₂ '' B : Set Y) := Homeomorph.setCongr himg₁₂
    let eB : X × (f₁ '' B) ≃ₜ X × (f₂ '' B) := (Homeomorph.refl X).prodCongr eSet
    refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
      { opens := fun i ↦ Opens.comap eB.toHomotopyEquiv.toFun (c.opens i)
        subset_iUnion := fun q _ ↦ by simpa using c.subset_iUnion (mem_univ (eB q))
        hasStrictSection := fun i ↦ ?_ }
    obtain ⟨s₂, hs₂⟩ := c.hasStrictSection i
    let U₁ := Opens.comap eB.toHomotopyEquiv.toFun (c.opens i)
    let mapU : C(U₁, c.opens i) := ⟨fun u ↦ ⟨eB u.1, u.2⟩, by fun_prop⟩
    let endpt : C(U₁, X) :=
      ⟨fun u ↦ (s₂ (mapU u)).1 1,
        (continuous_eval_const 1).comp (continuous_subtype_val.comp (s₂.comp mapU).continuous)⟩
    let Hlift : C(I × U₁, Y) :=
      ⟨fun p ↦ H (p.1, endpt p.2),
        H.continuous.comp (continuous_fst.prodMk (endpt.continuous.comp continuous_snd))⟩
    have hH₀ : ∀ u : U₁, Hlift ((0 : I), u) = f₁ (endpt u) := fun u ↦ H.apply_zero (endpt u)
    obtain ⟨G, hG_lift, hG₀⟩ := (hf₁w.hasHomotopyLiftingProperty U₁) endpt Hlift hH₀
    let β : C(U₁, C(I, X)) :=
      (G.comp ⟨fun p : U₁ × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩).curry
    have hjoin : ∀ u : U₁, (s₂ (mapU u)).1 1 = β u 0 := fun u ↦ (hG₀ u).symm
    have hmem₁ : ∀ u : U₁, concatUnitPath (s₂ (mapU u)).1 (β u) (hjoin u) 1 ∈ B := fun u ↦ by
      rw [concatUnitPath_one]
      have hg1 : f₁ (β u 1) = Hlift (1, u) := congrFun hG_lift (1, u)
      have hH1 : Hlift (1, u) = f₂ (endpt u) := H.apply_one (endpt u)
      have hs₂_snd : f₂ (endpt u) = u.1.2.1 :=
        congrArg (fun p : X × (f₂ '' B) ↦ p.2.1) (ContinuousMap.congr_fun hs₂ (mapU u))
      have hf₁_end : f₁ (β u 1) ∈ f₁ '' B := by
        rw [hg1, hH1, hs₂_snd]
        exact u.1.2.2
      exact (Set.ext_iff.mp hfib₁ (β u 1)).mp hf₁_end
    have hs₁Raw_cont : Continuous (fun u : U₁ ↦ concatUnitPath (s₂ (mapU u)).1 (β u) (hjoin u)) :=
      continuous_concatUnitPath
        ⟨fun u ↦ (s₂ (mapU u)).1, continuous_subtype_val.comp (s₂.comp mapU).continuous⟩
        β hjoin
    let s₁Raw : C(U₁, C(I, X)) := ⟨_, hs₁Raw_cont⟩
    let s₁ : C(U₁, TauCeti.RelativePathSpace X B) :=
      ⟨fun u ↦ ⟨s₁Raw u, hmem₁ u⟩, s₁Raw.continuous.subtype_mk hmem₁⟩
    refine ⟨s₁, ContinuousMap.ext fun u ↦ Prod.ext ?_ ?_⟩
    · simp only [s₁, s₁Raw, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
        pavesicTargetedEndpoints]
      rw [concatUnitPath_zero]
      have hs₂_fst : (s₂ (mapU u)).1 0 = u.1.1 :=
        congrArg Prod.fst (ContinuousMap.congr_fun hs₂ (mapU u))
      exact hs₂_fst
    · apply Subtype.ext
      simp only [s₁, s₁Raw, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
        pavesicTargetedEndpoints]
      rw [concatUnitPath_one]
      have hg1 : f₁ (β u 1) = Hlift (1, u) := congrFun hG_lift (1, u)
      have hH1 : Hlift (1, u) = f₂ (endpt u) := H.apply_one (endpt u)
      have hs₂_snd : f₂ (endpt u) = u.1.2.1 :=
        congrArg (fun p : X × (f₂ '' B) ↦ p.2.1) (ContinuousMap.congr_fun hs₂ (mapU u))
      rw [hg1, hH1, hs₂_snd]
      rfl
  exact le_antisymm (hdir hf hg hfw hfg himg hfib_f hfib_g)
    (hdir hg hf hgw hfg.symm himg.symm hfib_g hfib_f)

section CompositionAndProduct

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- **Proposition 3.3**: if `g : C(Y, Z)` is injective on `f '' B`, then
`strictPavesicTargetedTC f B ≤ strictPavesicTargetedTC (g.comp f) B`. -/
theorem strictPavesicTargetedTC_le_comp_left (f : C(X, Y)) (g : C(Y, Z)) (B : Set X)
    (hinj : Set.InjOn g (f '' B)) :
    strictPavesicTargetedTC f B ≤ strictPavesicTargetedTC (g.comp f) B := by
  rw [strictPavesicTargetedTC, strictPavesicTargetedTC,
    TauCeti.strictSectionalCategory_def, TauCeti.strictSectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  have hmem_gf : ∀ y : (f '' B : Set Y), g y.1 ∈ (g.comp f) '' B := fun y ↦ by
    obtain ⟨b, hb, hby⟩ := y.2
    exact ⟨b, hb, congrArg g hby⟩
  let gImg : C((f '' B : Set Y), ((g.comp f) '' B : Set Z)) :=
    { toFun := fun y ↦ ⟨g y.1, hmem_gf y⟩
      continuous_toFun := Continuous.subtype_mk (g.continuous.comp continuous_subtype_val) _ }
  let pull : C(X × (f '' B), X × ((g.comp f) '' B)) :=
    (ContinuousMap.id X).prodMap gImg
  refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
    (c := {
      opens := fun i ↦ Opens.comap pull (c.opens i)
      subset_iUnion := fun q _ ↦ by simpa [pull] using c.subset_iUnion (mem_univ (pull q))
      hasStrictSection := fun i ↦ ?_ })
  obtain ⟨s, hs⟩ := c.hasStrictSection i
  let V := Opens.comap pull (c.opens i)
  let pullV : C(V, c.opens i) := ⟨fun v ↦ ⟨pull v.1, v.2⟩, by fun_prop⟩
  refine ⟨s.comp pullV, ContinuousMap.ext fun v ↦ Prod.ext ?_ ?_⟩
  · have hs₁ : (s (pullV v)).1 0 = v.1.1 :=
      congrArg Prod.fst (ContinuousMap.congr_fun hs (pullV v))
    exact hs₁
  · apply Subtype.ext
    have hs₂ : g (f ((s (pullV v)).1 1)) = g v.1.2.1 :=
      congrArg (fun p : X × ((g.comp f) '' B) ↦ p.2.1)
        (ContinuousMap.congr_fun hs (pullV v))
    have hmem₁ : f ((s (pullV v)).1 1) ∈ f '' B := ⟨(s (pullV v)).1 1, (s (pullV v)).2, rfl⟩
    exact hinj hmem₁ v.1.2.2 hs₂

/-- **Proposition 3.3 (, topological embedding version)**: if `g` restricts to a
topological embedding on `f '' B`, then `TC^P(f, B) ≤ TC^P(g \circ f, B)` without requiring
Hurewicz fibrations or fiber saturation. -/
theorem pavesicTargetedTC_le_comp_left_of_isEmbedding (f : C(X, Y)) (g : C(Y, Z)) (B : Set X)
    (hemb : Topology.IsEmbedding (fun y : (f '' B : Set Y) ↦ g y.1)) :
    pavesicTargetedTC f B ≤ pavesicTargetedTC (g.comp f) B := by
  have hrange : Set.range (fun y : (f '' B : Set Y) ↦ g y.1) = (g.comp f) '' B := by
    ext z
    simp [Set.mem_image, Set.mem_range]
  let eImg : (f '' B : Set Y) ≃ₜ ((g.comp f) '' B : Set Z) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let pull : X × (f '' B) ≃ₜ X × ((g.comp f) '' B) := (Homeomorph.refl X).prodCongr eImg
  have heq : pavesicTargetedTC f B = pavesicTargetedTC (g.comp f) B := by
    rw [pavesicTargetedTC, pavesicTargetedTC, TauCeti.sectionalCategory_def,
      TauCeti.sectionalCategory_def]
    congr 1
    refine TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv
      (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv pull.toHomotopyEquiv ?_
    have hsq : pull.toHomotopyEquiv.toFun.comp (pavesicTargetedEndpoints f B) =
        (pavesicTargetedEndpoints (g.comp f) B).comp
          (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv.toFun :=
      ContinuousMap.ext fun _ ↦ rfl
    exact hsq ▸ Homotopic.refl _
  exact heq.le

end CompositionAndProduct

/-- Fibration version of Proposition 3.3: when `f` and `g.comp f` are Hurewicz
fibrations with fiber-saturated targets and `Set.InjOn g (f '' B)`,
`TC^P(f, B) ≤ TC^P(g \circ f, B)`. -/
theorem pavesicTargetedTC_le_comp_left.{u, v, r, w}
    {X : Type u} {Y : Type v} {Z : Type r}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)}
    (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f)
    (hgf : TauCeti.IsHurewiczFibration.{max (max u r) w} (g.comp f)) (B : Set X)
    (hinj : Set.InjOn g (f '' B))
    (hfib_f : f ⁻¹' (f '' B) = B) (hfib_gf : (g.comp f) ⁻¹' ((g.comp f) '' B) = B) :
    pavesicTargetedTC f B ≤ pavesicTargetedTC (g.comp f) B := by
  rw [pavesicTargetedTC_eq_strictPavesicTargetedTC hf B hfib_f,
    pavesicTargetedTC_eq_strictPavesicTargetedTC hgf B hfib_gf]
  exact strictPavesicTargetedTC_le_comp_left f g B hinj

section ProductInequality

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

private def prodRelativePathHomeomorph (B : Set X) (D : Set Z) :
    TauCeti.RelativePathSpace (X × Z) (B ×ˢ D) ≃ₜ
      TauCeti.RelativePathSpace X B × TauCeti.RelativePathSpace Z D where
  toFun γ :=
    (⟨ContinuousMap.fst.comp γ.1, γ.2.1⟩, ⟨ContinuousMap.snd.comp γ.1, γ.2.2⟩)
  invFun p :=
    ⟨p.1.1.prodMk p.2.1, ⟨p.1.2, p.2.2⟩⟩
  left_inv γ := by
    ext t <;> rfl
  right_inv p := by
    ext t <;> rfl
  continuous_toFun :=
    (((continuous_postcomp ContinuousMap.fst).comp continuous_subtype_val).subtype_mk _).prodMk
      (((continuous_postcomp ContinuousMap.snd).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    have hprod : Continuous (fun p : TauCeti.RelativePathSpace X B × TauCeti.RelativePathSpace Z D ↦
        p.1.1.prodMk p.2.1) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_fst)).prodMk continuous_snd)).prodMk
        (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp
          continuous_fst)).prodMk continuous_snd))
    exact hprod.subtype_mk fun p ↦ ⟨p.1.2, p.2.2⟩

private lemma prodTargetedBase_mem_fst {f : C(X, Y)} {g : C(Z, W)} {B : Set X} {D : Set Z}
    {y : Y × W} (hy : y ∈ (f.prodMap g) '' (B ×ˢ D)) : y.1 ∈ f '' B := by
  obtain ⟨⟨b, d⟩, ⟨hb, _⟩, heq⟩ := hy
  exact ⟨b, hb, congrArg Prod.fst heq⟩

private lemma prodTargetedBase_mem_snd {f : C(X, Y)} {g : C(Z, W)} {B : Set X} {D : Set Z}
    {y : Y × W} (hy : y ∈ (f.prodMap g) '' (B ×ˢ D)) : y.2 ∈ g '' D := by
  obtain ⟨⟨b, d⟩, ⟨_, hd⟩, heq⟩ := hy
  exact ⟨d, hd, congrArg Prod.snd heq⟩

private lemma prodTargetedBase_mem_prod {f : C(X, Y)} {g : C(Z, W)} {B : Set X} {D : Set Z}
    {y₁ : Y} {y₂ : W} (hy₁ : y₁ ∈ f '' B) (hy₂ : y₂ ∈ g '' D) :
    (y₁, y₂) ∈ (f.prodMap g) '' (B ×ˢ D) := by
  obtain ⟨b, hb, hfb⟩ := hy₁
  obtain ⟨d, hd, hgd⟩ := hy₂
  exact ⟨(b, d), ⟨hb, hd⟩, Prod.ext hfb hgd⟩

private def prodTargetedBaseHomeomorph (f : C(X, Y)) (g : C(Z, W)) (B : Set X) (D : Set Z) :
    (X × Z) × ((f.prodMap g) '' (B ×ˢ D)) ≃ₜ (X × (f '' B)) × (Z × (g '' D)) where
  toFun q :=
    ((q.1.1, ⟨q.2.1.1, prodTargetedBase_mem_fst q.2.2⟩),
      (q.1.2, ⟨q.2.1.2, prodTargetedBase_mem_snd q.2.2⟩))
  invFun p :=
    ((p.1.1, p.2.1), ⟨(p.1.2.1, p.2.2.1), prodTargetedBase_mem_prod p.1.2.2 p.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  continuous_invFun :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)

/-- **Proposition 3.4 (Product inequality)**: when `X × f(B)` and `Z × g(D)` are normal,
`TC^P(f × g, B × D) ≤ TC^P(f, B) + TC^P(g, D)`. -/
theorem pavesicTargetedTC_prodMap_le (f : C(X, Y)) (g : C(Z, W)) (B : Set X) (D : Set Z)
    [NormalSpace (X × (f '' B))] [NormalSpace (Z × (g '' D))] :
    pavesicTargetedTC (f.prodMap g) (B ×ˢ D) ≤
      pavesicTargetedTC f B + pavesicTargetedTC g D := by
  let eE := prodRelativePathHomeomorph B D
  let eB := prodTargetedBaseHomeomorph f g B D
  have hcomm : eB.toHomotopyEquiv.toFun.comp
      (pavesicTargetedEndpoints (f.prodMap g) (B ×ˢ D)) =
      ((pavesicTargetedEndpoints f B).prodMap (pavesicTargetedEndpoints g D)).comp
        eE.toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun _ ↦ rfl
  have heq : pavesicTargetedTC (f.prodMap g) (B ×ˢ D) =
      TauCeti.sectionalCategory
        ((pavesicTargetedEndpoints f B).prodMap (pavesicTargetedEndpoints g D)) := by
    rw [pavesicTargetedTC, TauCeti.sectionalCategory_def, TauCeti.sectionalCategory_def]
    congr 1
    exact TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv
      eE.toHomotopyEquiv eB.toHomotopyEquiv (hcomm ▸ Homotopic.refl _)
  rw [heq]
  exact sectionalCategory_prodMap_le (pavesicTargetedEndpoints f B) (pavesicTargetedEndpoints g D)

end ProductInequality

/-! ### 3. Section 4 Comparisons -/

/-- **Repaired Proposition 4.1**: if `f : C(X, Y)` is a Hurewicz fibration
with fiber-saturated target `f ⁻¹' (f '' B) = B`, then `TC^P(f, B) ≤ TC^P(f)`. -/
theorem pavesicTargetedTC_le_pavesicFibrationTC.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f) (B : Set X)
    (hfib : f ⁻¹' (f '' B) = B) :
    pavesicTargetedTC f B ≤ pavesicFibrationTC f := by
  rw [pavesicTargetedTC_eq_strictPavesicTargetedTC hf B hfib,
    pavesicFibrationTC_eq_strictSectionalCategory hf,
    strictPavesicTargetedTC, TauCeti.strictSectionalCategory_def,
    TauCeti.strictSectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let incl : C(X × (f '' B), X × Y) := targetedProdIncl f B
  refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap incl (c.opens i)
      subset_iUnion := fun q _ ↦ by simpa [incl] using c.subset_iUnion (mem_univ (incl q))
      hasStrictSection := fun i ↦ ?_ }
  obtain ⟨s, hs⟩ := c.hasStrictSection i
  let V := Opens.comap incl (c.opens i)
  let inclV : C(V, c.opens i) := ⟨fun v ↦ ⟨incl v.1, v.2⟩, by fun_prop⟩
  have hmem : ∀ v : V, s (inclV v) 1 ∈ B := fun v ↦ by
    have hs₂ : f (s (inclV v) 1) = v.1.2.1 :=
      congrArg Prod.snd (ContinuousMap.congr_fun hs (inclV v))
    have hpre : f (s (inclV v) 1) ∈ f '' B := hs₂ ▸ v.1.2.2
    exact (Set.ext_iff.mp hfib (s (inclV v) 1)).mp hpre
  let s' : C(V, TauCeti.RelativePathSpace X B) :=
    ⟨fun v ↦ ⟨s (inclV v), hmem v⟩, (s.comp inclV).continuous.subtype_mk hmem⟩
  refine ⟨s', ContinuousMap.ext fun v ↦ Prod.ext ?_ ?_⟩
  · have hs₁ : s (inclV v) 0 = v.1.1 :=
      congrArg Prod.fst (ContinuousMap.congr_fun hs (inclV v))
    exact hs₁
  · apply Subtype.ext
    have hs₂ : f (s (inclV v) 1) = v.1.2.1 :=
      congrArg Prod.snd (ContinuousMap.congr_fun hs (inclV v))
    exact hs₂

section Section4ExamplesAndBounds

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def singletonHomeomorph {α : Type*} [TopologicalSpace α] (a : α) :
    ({a} : Set α) ≃ₜ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨a, rfl⟩
  left_inv x := Subtype.ext x.2.symm
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- **Section 4 Example (item 2)**: for any singleton target `{b₀}` in a path-connected space `X`
and any continuous map `f : C(X, Y)`, `TC^P(f, {b₀}) = cat(X)`. -/
theorem pavesicTargetedTC_singleton_eq_normalizedLSCategory [PathConnectedSpace X]
    (f : C(X, Y)) (b₀ : X) :
    pavesicTargetedTC f ({b₀} : Set X) = TauCeti.normalizedLSCategory X := by
  have himg : f '' ({b₀} : Set X) = {f b₀} := Set.image_singleton
  let eB : X × (f '' ({b₀} : Set X)) ≃ₜ X × ({b₀} : Set X) :=
    (Homeomorph.refl X).prodCongr ((Homeomorph.setCongr himg).trans
      ((singletonHomeomorph.{_, 0} (f b₀)).trans (singletonHomeomorph.{_, 0} b₀).symm))
  have heq : pavesicTargetedTC f ({b₀} : Set X) = shortRelativeTC X ({b₀} : Set X) := by
    rw [pavesicTargetedTC, shortRelativeTC_def, TauCeti.relativeTopologicalComplexity_def,
      TauCeti.sectionalCategory_def, TauCeti.sectionalCategory_def]
    congr 1
    refine TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv
      (Homeomorph.refl (TauCeti.RelativePathSpace X {b₀})).toHomotopyEquiv eB.toHomotopyEquiv ?_
    have hsq : eB.toHomotopyEquiv.toFun.comp (pavesicTargetedEndpoints f {b₀}) =
        (TauCeti.relativePathEndpoints X {b₀}).comp
          (Homeomorph.refl (TauCeti.RelativePathSpace X {b₀})).toHomotopyEquiv.toFun := by
      refine ContinuousMap.ext fun γ ↦ ?_
      have h2 : (eB (pavesicTargetedEndpoints f {b₀} γ)).2 =
          (TauCeti.relativePathEndpoints X {b₀} γ).2 :=
        Subtype.ext γ.2.symm
      exact Prod.ext rfl h2
    exact hsq ▸ Homotopic.refl _
  rw [heq, shortRelativeTC_def]
  exact TauCeti.relativeTopologicalComplexity_singleton_eq_normalizedLSCategory b₀

/-- **Section 4 Example (item 3, repaired)**: for a constant map `const X y₀` and any nonempty
target `B : Set X`, `TC^P(const X y₀, B)` equals the sectional category of the initial-endpoint map
`γ ↦ γ 0 : P(X; B) → X`, and hence `TC^P(const X y₀, B) ≤ TC(X, B)` (which equals `cat(X)` when
`B = {b₀}` and `X` is path-connected, and `0` when `B = univ`, refuting the paper's claim
`TC^P(f, B) = 0` for arbitrary `B`). -/
theorem pavesicTargetedTC_const_eq_sectionalCategory_evalZero
    {y₀ : Y} {B : Set X} (hB : B.Nonempty) :
    pavesicTargetedTC (ContinuousMap.const X y₀) B =
      TauCeti.sectionalCategory
        ⟨fun γ : TauCeti.RelativePathSpace X B ↦ γ.1 0,
          (continuous_eval_const 0).comp continuous_subtype_val⟩ := by
  obtain ⟨b₀, hb₀⟩ := hB
  let z₀ : ((ContinuousMap.const X y₀) '' B : Set Y) := ⟨y₀, ⟨b₀, hb₀, rfl⟩⟩
  let eZ : ((ContinuousMap.const X y₀) '' B : Set Y) ≃ₜ PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ z₀
      left_inv := fun z ↦ by
        rcases z with ⟨_, b, _, rfl⟩
        rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let eB : X × ((ContinuousMap.const X y₀) '' B : Set Y) ≃ₜ X :=
    ((Homeomorph.refl X).prodCongr eZ).trans (Homeomorph.prodPUnit X)
  let p₀ : C(TauCeti.RelativePathSpace X B, X) :=
    ⟨fun γ ↦ γ.1 0, (continuous_eval_const 0).comp continuous_subtype_val⟩
  rw [pavesicTargetedTC, TauCeti.sectionalCategory_def, TauCeti.sectionalCategory_def]
  congr 1
  refine TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv
    (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv eB.toHomotopyEquiv ?_
  have hsq : eB.toHomotopyEquiv.toFun.comp (pavesicTargetedEndpoints (ContinuousMap.const X y₀) B) =
      p₀.comp (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun _ ↦ rfl
  exact hsq ▸ Homotopic.refl _

/-- Corollary of `pavesicTargetedTC_const_eq_sectionalCategory_evalZero`:
`TC^P(const X y₀, B) ≤ TC(X, B)` for every nonempty `B : Set X`. -/
theorem pavesicTargetedTC_const_le_shortRelativeTC {y₀ : Y} {B : Set X} (hB : B.Nonempty) :
    pavesicTargetedTC (ContinuousMap.const X y₀) B ≤ shortRelativeTC X B := by
  obtain ⟨b₀, hb₀⟩ := hB
  rw [pavesicTargetedTC_const_eq_sectionalCategory_evalZero ⟨b₀, hb₀⟩, shortRelativeTC_def,
    TauCeti.relativeTopologicalComplexity_def, TauCeti.sectionalCategory_def,
    TauCeti.sectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let ins : C(X, X × B) := ⟨fun x ↦ (x, ⟨b₀, hb₀⟩), continuous_id.prodMk continuous_const⟩
  refine TauCeti.SectionalCover.sectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap ins (c.opens i)
      subset_iUnion := fun x _ ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ (ins x)))
        exact mem_iUnion.mpr ⟨i, hi⟩
      hasHomotopySection := fun i ↦ ?_ }
  obtain ⟨s, ⟨H⟩⟩ := c.hasHomotopySection i
  let V : Opens X := Opens.comap ins (c.opens i)
  let inclV : C(V, c.opens i) := ⟨fun v ↦ ⟨ins v.1, v.2⟩, by fun_prop⟩
  refine ⟨s.comp inclV, ⟨{
    toFun := fun p ↦ (H (p.1, inclV p.2)).1
    continuous_toFun := continuous_fst.comp (H.continuous.comp
      (continuous_fst.prodMk (inclV.continuous.comp continuous_snd)))
    map_zero_left := fun v ↦ congrArg Prod.fst (H.apply_zero (inclV v))
    map_one_left := fun v ↦ congrArg Prod.fst (H.apply_one (inclV v)) }⟩⟩

/-- **Section 4 Example (item 3, `B = univ`)**: for a constant map `const X y₀` on a space `X`,
`TC^P(const X y₀, univ) = 0`. -/
theorem pavesicTargetedTC_const_univ {y₀ : Y} :
    pavesicTargetedTC (ContinuousMap.const X y₀) univ = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Set.univ_eq_empty_iff.mpr hX, pavesicTargetedTC_empty]
  · rw [pavesicTargetedTC_const_eq_sectionalCategory_evalZero univ_nonempty,
      TauCeti.sectionalCategory_eq_zero_iff]
    let s : C(X, TauCeti.RelativePathSpace X (univ : Set X)) :=
      ⟨fun x ↦ ⟨ContinuousMap.const I x, trivial⟩,
        (ContinuousMap.continuous_of_continuous_uncurry (fun x : X ↦ ContinuousMap.const I x)
          continuous_fst).subtype_mk _⟩
    let p₀ : C(TauCeti.RelativePathSpace X (univ : Set X), X) :=
      ⟨fun γ ↦ γ.1 0, (continuous_eval_const 0).comp continuous_subtype_val⟩
    have hs : p₀.comp s = ContinuousMap.id X := ContinuousMap.ext fun _ ↦ rfl
    exact ⟨s, hs ▸ Homotopic.refl _⟩

/-- **Proposition 4.3**: if `f : C(X, Y)` is injective, then
`TC(X, B) ≤ strictPavesicTargetedTC f B`. -/
theorem shortRelativeTC_le_strictPavesicTargetedTC (f : C(X, Y)) (hf : Function.Injective f)
    (B : Set X) :
    shortRelativeTC X B ≤ strictPavesicTargetedTC f B := by
  rw [shortRelativeTC_def, TauCeti.relativeTopologicalComplexity_eq_strictSectionalCategory,
    strictPavesicTargetedTC, TauCeti.strictSectionalCategory_def,
    TauCeti.strictSectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let fB : C(B, (f '' B : Set Y)) :=
    ⟨fun b ↦ ⟨f b.1, ⟨b.1, b.2, rfl⟩⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let pull : C(X × B, X × (f '' B)) := (ContinuousMap.id X).prodMap fB
  refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap pull (c.opens i)
      subset_iUnion := fun q _ ↦ by simpa [pull] using c.subset_iUnion (mem_univ (pull q))
      hasStrictSection := fun i ↦ ?_ }
  obtain ⟨s, hs⟩ := c.hasStrictSection i
  let V := Opens.comap pull (c.opens i)
  let pullV : C(V, c.opens i) := ⟨fun v ↦ ⟨pull v.1, v.2⟩, by fun_prop⟩
  refine ⟨s.comp pullV, ContinuousMap.ext fun v ↦ Prod.ext ?_ ?_⟩
  · have hs₁ : (s (pullV v)).1 0 = v.1.1 :=
      congrArg Prod.fst (ContinuousMap.congr_fun hs (pullV v))
    exact hs₁
  · apply Subtype.ext
    have hs₂ : f ((s (pullV v)).1 1) = f v.1.2.1 :=
      congrArg (fun p : X × (f '' B) ↦ p.2.1) (ContinuousMap.congr_fun hs (pullV v))
    exact hf hs₂

/-- **Proposition 4.3 (, topological embedding version)**: if `f` restricts to a
topological embedding on `B`, then `TC(X, B) ≤ TC^P(f, B)` unconditionally. -/
theorem shortRelativeTC_le_pavesicTargetedTC_of_isEmbedding (f : C(X, Y)) (B : Set X)
    (hemb : Topology.IsEmbedding (fun b : B ↦ f b.1)) :
    shortRelativeTC X B ≤ pavesicTargetedTC f B := by
  have hrange : Set.range (fun b : B ↦ f b.1) = f '' B := by
    ext y
    simp
  let eImg : B ≃ₜ (f '' B : Set Y) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let pull : X × B ≃ₜ X × (f '' B) := (Homeomorph.refl X).prodCongr eImg
  have heq : shortRelativeTC X B = pavesicTargetedTC f B := by
    rw [shortRelativeTC_def, TauCeti.relativeTopologicalComplexity_def, pavesicTargetedTC,
      TauCeti.sectionalCategory_def, TauCeti.sectionalCategory_def]
    congr 1
    refine TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv
      (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv pull.toHomotopyEquiv ?_
    have hsq : pull.toHomotopyEquiv.toFun.comp (TauCeti.relativePathEndpoints X B) =
        (pavesicTargetedEndpoints f B).comp
          (Homeomorph.refl (TauCeti.RelativePathSpace X B)).toHomotopyEquiv.toFun :=
      ContinuousMap.ext fun _ ↦ rfl
    exact hsq ▸ Homotopic.refl _
  exact heq.le

end Section4ExamplesAndBounds

/-- **Repaired codomain bound (Section 4, Proposition on line 443)**: if `f : C(X, Y)` is a
Hurewicz fibration with fiber-saturated target `f ⁻¹' (f '' B) = B`, then
`TC^P(f, B) ≤ TC(Y, f(B))`. -/
theorem pavesicTargetedTC_le_shortRelativeTC_codomain.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f) (B : Set X)
    (hfib : f ⁻¹' (f '' B) = B) :
    pavesicTargetedTC f B ≤ shortRelativeTC Y (f '' B) := by
  have hfw : TauCeti.IsHurewiczFibration.{max u v} f := hf.down
  rw [pavesicTargetedTC_eq_strictPavesicTargetedTC hf B hfib, shortRelativeTC_def,
    TauCeti.relativeTopologicalComplexity_eq_strictSectionalCategory,
    strictPavesicTargetedTC, TauCeti.strictSectionalCategory_def,
    TauCeti.strictSectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let pull : C(X × (f '' B), Y × (f '' B)) := f.prodMap (ContinuousMap.id (f '' B))
  refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap pull (c.opens i)
      subset_iUnion := fun q _ ↦ by simpa [pull] using c.subset_iUnion (mem_univ (pull q))
      hasStrictSection := fun i ↦ ?_ }
  obtain ⟨δ, hδ⟩ := c.hasStrictSection i
  let V := Opens.comap pull (c.opens i)
  let pullV : C(V, c.opens i) := ⟨fun v ↦ ⟨pull v.1, v.2⟩, by fun_prop⟩
  let g₀ : C(V, X) := ⟨fun v ↦ v.1.1, continuous_fst.comp continuous_subtype_val⟩
  let δPath : C(V, C(I, Y)) :=
    ⟨fun v ↦ (δ (pullV v)).1, continuous_subtype_val.comp (δ.comp pullV).continuous⟩
  let H : C(I × V, Y) :=
    ⟨fun p ↦ δPath p.2 p.1,
      continuous_eval.comp ((δPath.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  have hH₀ : ∀ v : V, H ((0 : I), v) = f (g₀ v) := fun v ↦
    congrArg Prod.fst (ContinuousMap.congr_fun hδ (pullV v))
  obtain ⟨G, hG_lift, hG₀⟩ := (hfw.hasHomotopyLiftingProperty V) g₀ H hH₀
  let Gswap : C(V × I, X) :=
    G.comp ⟨fun p : V × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
  have hmem : ∀ v : V, Gswap.curry v 1 ∈ B := fun v ↦ by
    have h1 : f (Gswap.curry v 1) = v.1.2.1 :=
      (congrFun hG_lift (1, v)).trans
        (congrArg (fun p : Y × (f '' B) ↦ p.2.1) (ContinuousMap.congr_fun hδ (pullV v)))
    have hpre : f (Gswap.curry v 1) ∈ f '' B := h1 ▸ v.1.2.2
    exact (Set.ext_iff.mp hfib (Gswap.curry v 1)).mp hpre
  let s : C(V, TauCeti.RelativePathSpace X B) :=
    ⟨fun v ↦ ⟨Gswap.curry v, hmem v⟩, Gswap.curry.continuous.subtype_mk hmem⟩
  refine ⟨s, ContinuousMap.ext fun v ↦ Prod.ext ?_ ?_⟩
  · exact hG₀ v
  · apply Subtype.ext
    exact (congrFun hG_lift (1, v)).trans
      (congrArg (fun p : Y × (f '' B) ↦ p.2.1) (ContinuousMap.congr_fun hδ (pullV v)))

section Section4Corollaries

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Repaired Proposition 4.5**: when `f ⁻¹' (f '' B) = univ` (in particular,
when `B = univ`), `TC^S(f) ≤ TC^P(f, B)`. -/
theorem scottMapTC_le_pavesicTargetedTC_of_preimage_eq (f : C(X, Y)) (B : Set X)
    (hpre : f ⁻¹' (f '' B) = univ) :
    scottMapTC f ≤ pavesicTargetedTC f B := by
  rw [scottMapTC_def, pavesicTargetedTC, TauCeti.sectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let mapXB : C(X × X, X × (f '' B)) :=
    ⟨fun q ↦ (q.1, ⟨f q.2, (Set.ext_iff.mp hpre q.2).mpr (mem_univ q.2)⟩),
      continuous_fst.prodMk ((f.continuous.comp continuous_snd).subtype_mk _)⟩
  refine iInf₂_le n ⟨{
    opens := fun i ↦ Opens.comap mapXB (c.opens i)
    iUnion_eq := by
      refine eq_univ_of_forall fun q ↦ ?_
      obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ (mapXB q)))
      exact mem_iUnion.mpr ⟨i, hi⟩
    hasPlanner := fun i ↦ ?_ }⟩
  obtain ⟨s, ⟨H⟩⟩ := c.hasHomotopySection i
  let V := Opens.comap mapXB (c.opens i)
  let mapV : C(V, c.opens i) := ⟨fun v ↦ ⟨mapXB v.1, v.2⟩, by fun_prop⟩
  let H₁ : C(V × I, Y) :=
    ⟨fun p ↦ f (H (unitInterval.symm p.2, mapV p.1)).1,
      f.continuous.comp (continuous_fst.comp (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_snd).prodMk
          (mapV.continuous.comp continuous_fst))))⟩
  let γ₁ : C(V, C(I, Y)) := H₁.curry
  let γ₂ : C(V, C(I, Y)) :=
    ⟨fun v ↦ f.comp (s (mapV v)).1,
      (continuous_postcomp f).comp (continuous_subtype_val.comp (s.comp mapV).continuous)⟩
  let H₃ : C(V × I, Y) :=
    ⟨fun p ↦ (H (p.2, mapV p.1)).2.1,
      continuous_subtype_val.comp (continuous_snd.comp (H.continuous.comp
        (continuous_snd.prodMk (mapV.continuous.comp continuous_fst))))⟩
  let γ₃ : C(V, C(I, Y)) := H₃.curry
  have hjoin₁₂ : ∀ v : V, γ₁ v 1 = γ₂ v 0 := fun v ↦ by
    change f (H (unitInterval.symm 1, mapV v)).1 = f ((s (mapV v)).1 0)
    rw [unitInterval.symm_one]
    exact congrArg (fun r : X × (f '' B) ↦ f r.1) (H.apply_zero (mapV v))
  have hjoin₂₃ : ∀ v : V, γ₂ v 1 = γ₃ v 0 := fun v ↦ by
    change f ((s (mapV v)).1 1) = (H (0, mapV v)).2.1
    exact (congrArg (fun r : X × (f '' B) ↦ r.2.1) (H.apply_zero (mapV v))).symm
  let γ₁₂ : C(V, C(I, Y)) :=
    ⟨fun v ↦ concatUnitPath (γ₁ v) (γ₂ v) (hjoin₁₂ v),
      continuous_concatUnitPath γ₁ γ₂ hjoin₁₂⟩
  have hjoin₁₂₃ : ∀ v : V, γ₁₂ v 1 = γ₃ v 0 := fun v ↦
    (concatUnitPath_one (γ₁ v) (γ₂ v) (hjoin₁₂ v)).trans (hjoin₂₃ v)
  let planner : C(V, C(I, Y)) :=
    ⟨fun v ↦ concatUnitPath (γ₁₂ v) (γ₃ v) (hjoin₁₂₃ v),
      continuous_concatUnitPath γ₁₂ γ₃ hjoin₁₂₃⟩
  refine ⟨planner, fun v ↦ ⟨?_, ?_⟩⟩
  · have h0 : planner v 0 = γ₁ v 0 :=
      (concatUnitPath_zero (γ₁₂ v) (γ₃ v) (hjoin₁₂₃ v)).trans
        (concatUnitPath_zero (γ₁ v) (γ₂ v) (hjoin₁₂ v))
    rw [h0]
    change f (H (unitInterval.symm 0, mapV v)).1 = f v.1.1
    rw [unitInterval.symm_zero]
    exact congrArg (fun r : X × (f '' B) ↦ f r.1) (H.apply_one (mapV v))
  · have h1 : planner v 1 = γ₃ v 1 :=
      concatUnitPath_one (γ₁₂ v) (γ₃ v) (hjoin₁₂₃ v)
    rw [h1]
    change (H (1, mapV v)).2.1 = f v.1.2
    exact congrArg (fun r : X × (f '' B) ↦ r.2.1) (H.apply_one (mapV v))

/-- **Repaired Proposition 4.5 (, strict form)**: when `f ⁻¹' (f '' B) = univ`
(in particular, when `B = univ`), `TC^S(f) ≤ strictPavesicTargetedTC f B`. -/
theorem scottMapTC_le_strictPavesicTargetedTC_of_preimage_eq (f : C(X, Y)) (B : Set X)
    (hpre : f ⁻¹' (f '' B) = univ) :
    scottMapTC f ≤ strictPavesicTargetedTC f B :=
  (scottMapTC_le_pavesicTargetedTC_of_preimage_eq f B hpre).trans
    (pavesicTargetedTC_le_strictPavesicTargetedTC f B)

/-- **Repaired Corollary 4.6 (, forward direction)**: whenever `B` is nonempty
and `TC^P(f, B) = 0` (`pavesicTargetedTC f B = 0`), `f` is nullhomotopic. -/
theorem nullhomotopic_of_pavesicTargetedTC_eq_zero (f : C(X, Y)) (B : Set X) (hB : B.Nonempty)
    (h0 : pavesicTargetedTC f B = 0) :
    f.Nullhomotopic := by
  obtain ⟨b₀, hb₀⟩ := hB
  rw [pavesicTargetedTC, TauCeti.sectionalCategory_eq_zero_iff] at h0
  obtain ⟨s, ⟨H⟩⟩ := h0
  let q : C(X, X × (f '' B)) :=
    ⟨fun x ↦ (x, ⟨f b₀, ⟨b₀, hb₀, rfl⟩⟩), continuous_id.prodMk continuous_const⟩
  let g₁ : C(X, Y) :=
    ⟨fun x ↦ f ((s (q x)).1 0),
      f.continuous.comp ((continuous_eval_const 0).comp
        (continuous_subtype_val.comp (s.comp q).continuous))⟩
  let g₂ : C(X, Y) :=
    ⟨fun x ↦ f ((s (q x)).1 1),
      f.continuous.comp ((continuous_eval_const 1).comp
        (continuous_subtype_val.comp (s.comp q).continuous))⟩
  let H₁ : f.Homotopy g₁ :=
    { toFun := fun p ↦ f ((H (unitInterval.symm p.1, q p.2)).1)
      continuous_toFun :=
        f.continuous.comp (continuous_fst.comp (H.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            (q.continuous.comp continuous_snd))))
      map_zero_left := fun x ↦ by
        rw [unitInterval.symm_zero]
        exact congrArg (fun r : X × (f '' B) ↦ f r.1) (H.apply_one (q x))
      map_one_left := fun x ↦ by
        rw [unitInterval.symm_one]
        exact congrArg (fun r : X × (f '' B) ↦ f r.1) (H.apply_zero (q x)) }
  let H₂ : g₁.Homotopy g₂ :=
    { toFun := fun p ↦ f ((s (q p.2)).1 p.1)
      continuous_toFun :=
        f.continuous.comp (continuous_eval.comp
          (((continuous_subtype_val.comp (s.comp q).continuous).comp continuous_snd).prodMk
            continuous_fst))
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  let H₃ : g₂.Homotopy (ContinuousMap.const X (f b₀)) :=
    { toFun := fun p ↦ (H (p.1, q p.2)).2.1
      continuous_toFun :=
        continuous_subtype_val.comp (continuous_snd.comp (H.continuous.comp
          (continuous_fst.prodMk (q.continuous.comp continuous_snd))))
      map_zero_left := fun x ↦
        congrArg (fun r : X × (f '' B) ↦ r.2.1) (H.apply_zero (q x))
      map_one_left := fun x ↦
        congrArg (fun r : X × (f '' B) ↦ r.2.1) (H.apply_one (q x)) }
  exact ⟨f b₀, ⟨(H₁.trans H₂).trans H₃⟩⟩

/-- **Repaired Corollary 4.6 (, forward direction, strict form)**: whenever `B` is
nonempty and `strictPavesicTargetedTC f B = 0`, `f` is nullhomotopic. -/
theorem nullhomotopic_of_strictPavesicTargetedTC_eq_zero (f : C(X, Y)) (B : Set X) (hB : B.Nonempty)
    (h0 : strictPavesicTargetedTC f B = 0) :
    f.Nullhomotopic :=
  nullhomotopic_of_pavesicTargetedTC_eq_zero f B hB
    (le_antisymm (h0 ▸ pavesicTargetedTC_le_strictPavesicTargetedTC f B) bot_le)

/-- **Repaired Corollary 4.6 (, reverse direction)**: when `X` is contractible
and `f '' B` is contractible (in particular, when `X` is contractible and `B` is nonempty with
`f` constant on `B`), `TC^P(f, B) = 0`. -/
theorem pavesicTargetedTC_eq_zero_of_contractible [ContractibleSpace X] (f : C(X, Y)) (B : Set X)
    [ContractibleSpace (f '' B)] :
    pavesicTargetedTC f B = 0 := by
  obtain ⟨⟨y₀, b₀, hb₀, rfl⟩⟩ := (inferInstance : Nonempty (f '' B))
  obtain ⟨x₀, ⟨Hx⟩⟩ := id_nullhomotopic X
  obtain ⟨z₀, ⟨Hz⟩⟩ := id_nullhomotopic (f '' B)
  let H1 : (ContinuousMap.fst : C(X × (f '' B), X)).Homotopy
      (ContinuousMap.const (X × (f '' B)) b₀) :=
    (Hx.compContinuousMap ContinuousMap.fst).trans
      (Hx.compContinuousMap (ContinuousMap.const (X × (f '' B)) b₀)).symm
  let raw : C((X × (f '' B)) × I, X) :=
    H1.toContinuousMap.comp
      ⟨fun p : (X × (f '' B)) × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
  have hmem : ∀ q : X × (f '' B), raw.curry q 1 ∈ B := fun q ↦ by
    have h1 : raw.curry q 1 = b₀ := H1.apply_one q
    rwa [h1]
  let s : C(X × (f '' B), TauCeti.RelativePathSpace X B) :=
    ⟨fun q ↦ ⟨raw.curry q, hmem q⟩, raw.curry.continuous.subtype_mk hmem⟩
  let αZ : C(X × (f '' B), C(I, (f '' B : Set Y))) :=
    ContinuousMap.const (X × (f '' B))
      ⟨fun t : I ↦ Hz (t, ⟨f b₀, ⟨b₀, hb₀, rfl⟩⟩),
        Hz.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let βZ : C(X × (f '' B), C(I, (f '' B : Set Y))) :=
    (Hz.toContinuousMap.comp ⟨fun p : (X × (f '' B)) × I ↦ (unitInterval.symm p.2, p.1.2),
      (unitInterval.continuous_symm.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)⟩).curry
  have hjoinZ : ∀ q : X × (f '' B), αZ q 1 = βZ q 0 := fun q ↦ by
    dsimp [αZ, βZ]
    rw [unitInterval.symm_zero]
    exact (Hz.apply_one ⟨f b₀, ⟨b₀, hb₀, rfl⟩⟩).trans (Hz.apply_one q.2).symm
  rw [pavesicTargetedTC, TauCeti.sectionalCategory_eq_zero_iff]
  refine ⟨s, ⟨{
    toFun := fun p ↦ ((s p.2).1 0, concatUnitPath (αZ p.2) (βZ p.2) (hjoinZ p.2) p.1)
    continuous_toFun :=
      ((continuous_eval_const 0).comp (continuous_subtype_val.comp (s.continuous.comp
        continuous_snd))).prodMk (continuous_eval.comp
        ((continuous_concatUnitPath αZ βZ hjoinZ).comp continuous_snd |>.prodMk continuous_fst))
    map_zero_left := fun q ↦ by
      rw [concatUnitPath_zero]
      dsimp [s, αZ, raw]
      refine Prod.ext rfl ?_
      have h1 : raw.curry q 1 = b₀ := H1.apply_one q
      have hz0 : Hz (0, ⟨f b₀, ⟨b₀, hb₀, rfl⟩⟩) = ⟨f b₀, ⟨b₀, hb₀, rfl⟩⟩ :=
        Hz.apply_zero ⟨f b₀, ⟨b₀, hb₀, rfl⟩⟩
      exact hz0.trans (Subtype.ext (congrArg f h1.symm))
    map_one_left := fun q ↦ by
      rw [concatUnitPath_one]
      dsimp [s, βZ, raw]
      simp only [unitInterval.symm_one]
      exact Prod.ext (H1.apply_zero q) (Hz.apply_zero q.2) }⟩⟩

end Section4Corollaries

/-- **Section 4 Final Corollary (line 479)**: if `f : C(X, Y)` is a Hurewicz fibration admitting
a homotopy section on `univ` (so in particular `f` is surjective), then
`TC^P(f, univ) = TC^S(f) = TC^{MW}(f) = TC^{1/2}(f) = Secat(\pi_f) = TC(Y)`. -/
theorem pavesicTargetedTC_univ_eq_chain_of_hasHomotopySection.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f)
    (hsec : f.HasHomotopySectionOn univ) :
    pavesicTargetedTC f univ = scottMapTC f ∧
      scottMapTC f = murilloWuMapTC f ∧
      murilloWuMapTC f = mixedMapTC f ∧
      mixedMapTC f = pavesicFibrationTC f ∧
      pavesicFibrationTC f = TauCeti.topologicalComplexity Y := by
  have hfw : TauCeti.IsHurewiczFibration.{max u v} f := hf.down
  have hf_univ : TauCeti.IsHurewiczFibration.{v} f := hfw.down
  obtain ⟨s_univ, hs_univ⟩ := (hf_univ.hasHomotopySectionOn_iff univ).mp hsec
  let sec₀ : C(Y, X) := s_univ.comp ⟨fun y ↦ ⟨y, trivial⟩, continuous_id.subtype_mk _⟩
  have hsec₀ : ∀ y : Y, f (sec₀ y) = y := fun y ↦
    ContinuousMap.congr_fun hs_univ ⟨y, trivial⟩
  have hsurj : Function.Surjective f := fun y ↦ ⟨sec₀ y, hsec₀ y⟩
  have h1 : pavesicTargetedTC f univ = pavesicFibrationTC f :=
    pavesicTargetedTC_univ_eq f hsurj
  have h2 : pavesicFibrationTC f = TauCeti.topologicalComplexity Y :=
    pavesicFibrationTC_eq_topologicalComplexity_codomain hf hsec
  have h3 : scottMapTC f ≤ mixedMapTC f := scottMapTC_le_mixedMapTC f
  have h4 : mixedMapTC f ≤ pavesicFibrationTC f := mixedMapTC_le_pavesicFibrationTC f
  have htcY_le_tcS : TauCeti.topologicalComplexity Y ≤ scottMapTC f := by
    rw [scottMapTC_eq_homotopicDistance₂]
    have hcomp1 : (f.comp ContinuousMap.fst).comp (sec₀.prodMap sec₀) =
        (ContinuousMap.fst : C(Y × Y, Y)) := by
      ext q; exact hsec₀ q.1
    have hcomp2 : (f.comp ContinuousMap.snd).comp (sec₀.prodMap sec₀) =
        (ContinuousMap.snd : C(Y × Y, Y)) := by
      ext q; exact hsec₀ q.2
    have hdist := homotopicDistance_comp_right_le
      (fun b : Bool ↦ bif b then f.comp ContinuousMap.snd else f.comp ContinuousMap.fst)
      (sec₀.prodMap sec₀)
    have hcongr := homotopicDistance_congr_homotopic
      (f := fun b : Bool ↦
        (bif b then f.comp ContinuousMap.snd else f.comp ContinuousMap.fst).comp
          (sec₀.prodMap sec₀))
      (g := fun b : Bool ↦ bif b then (ContinuousMap.snd : C(Y × Y, Y)) else ContinuousMap.fst)
      (fun b ↦ by cases b <;> [exact hcomp1 ▸ Homotopic.refl _; exact hcomp2 ▸ Homotopic.refl _])
    have heqY : TauCeti.topologicalComplexity Y ≤
        homotopicDistance₂ (ContinuousMap.fst : C(Y × Y, Y)) ContinuousMap.snd := by
      rw [TauCeti.topologicalComplexity_def, TauCeti.sectionalCategory_def,
        homotopicDistance₂_def, homotopicDistance_def]
      refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
      refine TauCeti.SectionalCover.sectionalCategoryCount_le
        { opens := c.opens
          subset_iUnion := fun q _ ↦ c.subset_iUnion (mem_univ q)
          hasHomotopySection := fun i ↦ ?_ }
      obtain ⟨H⟩ := c.pairwise_homotopic i false true
      let s : C(c.opens i, C(I, Y)) :=
        (H.toContinuousMap.comp
          ⟨fun p : c.opens i × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩).curry
      refine ⟨s, ⟨{
        toFun := fun p ↦ p.2.1
        continuous_toFun := continuous_subtype_val.comp continuous_snd
        map_zero_left := fun u ↦ Prod.ext (H.apply_zero u).symm (H.apply_one u).symm
        map_one_left := fun _ ↦ rfl }⟩⟩
    rw [homotopicDistance₂_def, ← hcongr] at heqY
    exact heqY.trans hdist
  have hS_eq : scottMapTC f = pavesicFibrationTC f :=
    le_antisymm (h3.trans h4) (h2 ▸ htcY_le_tcS)
  refine ⟨h1.trans hS_eq.symm, (murilloWuMapTC_eq_scottMapTC f).symm, ?_, ?_, h2⟩
  · rw [murilloWuMapTC_eq_scottMapTC]
    exact le_antisymm h3 (h4.trans hS_eq.symm.le)
  · exact le_antisymm h4 (hS_eq.symm.le.trans h3)

end Papers.arxiv_2209_06494
