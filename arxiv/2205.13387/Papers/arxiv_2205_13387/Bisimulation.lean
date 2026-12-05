module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, Kumar Sankar Ray, Prakash
   Chandra Mali, "Coalgebraic Fuzzy geometric logic", arXiv:2205.13387,
   https://arxiv.org/abs/2205.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13387.FinalModel
public import Papers.arxiv_2205_13387.FreeFrameCounterexample

import Mathlib.Logic.Small.Basic
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Bisimulations for Fuzzy Geometric Models and Intended-Domain Witnesses

This module formalizes Section 5 (Bisimulations for Fuzzy geometric models) of Litan Kumar Das,
Kumar Sankar Ray, and Prakash Chandra Mali, *Coalgebraic Fuzzy geometric logic*
(`arXiv:2205.13387`, `main.tex` lines 619–726), together with the Conclusion corollary on sober
models (`main.tex` line 733) and concrete non-degenerate intended-domain witnesses confirming
joint satisfiability of the main theorem hypotheses.

## Main definitions

* `relImage`, `relPreimage`, `fuzzyRelImage`, `fuzzyRelPreimage`: crisp and fuzzy direct/inverse
  images under a binary relation `R` (`main.tex` Definition `\label{21}` and lines 627–628).
* `IsAczelMendlerBisim`: Aczel–Mendler bisimulation between fuzzy geometric models
  (`main.tex` Definition `\label{22}`).
* `IsRelCoherent`: `R`-coherent pairs of fuzzy sets (`main.tex` lines 646–648).
* `IsSigmaBisim`, `SigmaBisimilar`, `SoberModel.IsSigmaBisim`, `SoberModel.SigmaBisimilar`:
  `Σ`-bisimulations and `Σ`-bisimilarity (`main.tex` Definition `\label{23}`).
* `crispDiscreteSpace`, `crispDiscreteBool`, `idSoberSignature`, `flipFlopModel`: non-degenerate
  intended-domain sober fuzzy spaces, characteristic monotone signature for `𝟭 SFuzzyTop`, and a
  two-state flip-flop model with small global Lindenbaum–Tarski quotient.

## Main results

* `isRelCoherent_iff_preimage_eq`: **Lemma 2** (`main.tex` unlabelled Lemma, lines 659–672),
  `(μ, η)` is `R`-coherent iff `π₁⁻¹(μ) = π₂⁻¹(η)`.
* `sigmaBisimilar_implies_modalEquiv`: **Corollary 2** (`main.tex` Corollary `\label{24}`),
  `Σ`-bisimilarity implies modal equivalence.
* `aczelMendlerBisim_is_sigmaBisim`: **Corollary 3** (`main.tex` Corollary `\label{25}`), every
  Aczel–Mendler bisimulation is a `Σ`-bisimulation (proved without needing monotonicity,
  generalizing the source statement).
* `iSup_sigmaBisim_is_sigmaBisim` & `sUnion_self_sigmaBisim_is_sigmaBisim`: **Theorem 4**
  (`main.tex` Theorem `\label{26}`), the union of all `Σ`-bisimulations on a model is a
  `Σ`-bisimulation.
* `sober_sigmaBisimilar_implies_behavEquiv`: Conclusion corollary (`main.tex` line 733), for an
  endofunctor on **SFuzzy-Top** with a characteristic signature, `Σ`-bisimilarity implies
  behavioural equivalence.
* `id_finalModel_nonvacuity`: concrete non-degenerate witness that the repaired **Theorem 2**
  (`finalModel_isTerminal`) is jointly inhabited on `𝟭 SFuzzyTop` with a 2-state flip-flop model.
-/

public section

namespace Papers.arxiv_2205_13387

open CategoryTheory unitInterval

universe u

/-! ### Relational direct and inverse images (`main.tex` Def `\label{21}`, lines 622–628) -/

/-- Direct image `R[E] = { d' | ∃ e ∈ E, R e d' }` of a crisp subset `E` under a relation `R`
(`main.tex` Definition `\label{21}`). -/
@[expose]
public def relImage {F F' : Type u} (R : F → F' → Prop) (E : Set F) : Set F' :=
  { d' | ∃ e ∈ E, R e d' }

/-- Inverse image `R⁻¹[E'] = { d | ∃ e' ∈ E', R d e' }` of a crisp subset `E'` under `R`
(`main.tex` Definition `\label{21}`). -/
@[expose]
public def relPreimage {F F' : Type u} (R : F → F' → Prop) (E' : Set F') : Set F :=
  { d | ∃ e' ∈ E', R d e' }

/-- Fuzzy direct image `R[μ](d') = ⋁ { μ(d) | R d d' }` (`main.tex` line 627). -/
@[expose]
public noncomputable def fuzzyRelImage {F F' : Type u} (R : F → F' → Prop) (μ : FuzzySet F) :
    FuzzySet F' :=
  fun d' ↦ ⨆ (d : F) (_ : R d d'), μ d

/-- Fuzzy inverse image `R⁻¹[η](d) = ⋁ { η(d') | R d d' }` (`main.tex` line 628). -/
@[expose]
public noncomputable def fuzzyRelPreimage {F F' : Type u} (R : F → F' → Prop) (η : FuzzySet F') :
    FuzzySet F :=
  fun d ↦ ⨆ (d' : F') (_ : R d d'), η d'

theorem fuzzyRelImage_mono_rel {F F' : Type u} {R₁ R₂ : F → F' → Prop}
    (hR : ∀ x y, R₁ x y → R₂ x y) (μ : FuzzySet F) :
    fuzzyRelImage R₁ μ ≤ fuzzyRelImage R₂ μ := by
  intro d'
  refine iSup₂_le fun d hd ↦ le_iSup₂_of_le d (hR d d' hd) le_rfl

theorem fuzzyRelPreimage_mono_rel {F F' : Type u} {R₁ R₂ : F → F' → Prop}
    (hR : ∀ x y, R₁ x y → R₂ x y) (η : FuzzySet F') :
    fuzzyRelPreimage R₁ η ≤ fuzzyRelPreimage R₂ η := by
  intro d
  refine iSup₂_le fun d' hd' ↦ le_iSup₂_of_le d' (hR d d' hd') le_rfl

/-- Identity `π₂(π₁⁻¹(μ)) = R[μ]` used in the proof of Lemma 2 (`main.tex` line 662). -/
theorem directImage_relSnd_preimage_relFst {X Y : FuzzyTop.{u}} (R : X → Y → Prop)
    (μ : FuzzySet X) :
    FuzzySet.directImage (relSnd R).toFun (FuzzySet.preimage (relFst R).toFun μ) =
      fuzzyRelImage R μ := by
  funext y
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    change p.1.2 = y at hp
    rw [← hp]
    exact le_iSup₂_of_le p.1.1 p.2 le_rfl
  · refine iSup₂_le fun x hx ↦ ?_
    exact le_iSup₂_of_le (⟨(x, y), hx⟩ : relSubspaceSpace R) rfl le_rfl

/-- Identity `π₁(π₂⁻¹(η)) = R⁻¹[η]` dual to `directImage_relSnd_preimage_relFst`. -/
theorem directImage_relFst_preimage_relSnd {X Y : FuzzyTop.{u}} (R : X → Y → Prop)
    (η : FuzzySet Y) :
    FuzzySet.directImage (relFst R).toFun (FuzzySet.preimage (relSnd R).toFun η) =
      fuzzyRelPreimage R η := by
  funext x
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    change p.1.1 = x at hp
    rw [← hp]
    exact le_iSup₂_of_le p.1.2 p.2 le_rfl
  · refine iSup₂_le fun y hy ↦ ?_
    exact le_iSup₂_of_le (⟨(x, y), hy⟩ : relSubspaceSpace R) rfl le_rfl

/-! ### Aczel–Mendler bisimulations, `R`-coherence, and `Σ`-bisimulations -/

/-- Aczel–Mendler bisimulation between fuzzy geometric models (`main.tex` Definition `\label{22}`,
lines 630–643). -/
@[expose]
public def IsAczelMendlerBisim {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (B₁ B₂ : FuzzyGeometricModel T Φ) (R : B₁.carrier → B₂.carrier → Prop) : Prop :=
  (∀ b₁ b₂, R b₁ b₂ → ∀ p : Φ, (B₁.val p).val b₁ = (B₂.val p).val b₂) ∧
    IsCoalgebraBisim B₁.toCoalgebra B₂.toCoalgebra R

/-- A pair `(r₁, r₂)` of fuzzy sets on `B` and `B'` is `R`-coherent iff `R[r₁] ≤ r₂` and
`R⁻¹[r₂] ≤ r₁` (`main.tex` lines 646–648). -/
@[expose]
public def IsRelCoherent {B B' : Type u} (R : B → B' → Prop)
    (r₁ : FuzzySet B) (r₂ : FuzzySet B') : Prop :=
  fuzzyRelImage R r₁ ≤ r₂ ∧ fuzzyRelPreimage R r₂ ≤ r₁

/-- `Σ`-bisimulation between fuzzy geometric models (`main.tex` Definition `\label{23}`, lines
650–657). -/
@[expose]
public def IsSigmaBisim {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (B₁ B₂ : FuzzyGeometricModel T Φ)
    (R : B₁.carrier → B₂.carrier → Prop) : Prop :=
  ∀ b₁ b₂, R b₁ b₂ →
    (∀ p : Φ, (B₁.val p).val b₁ = (B₂.val p).val b₂) ∧
    ∀ (op : sig.Op) (μ : Fin (sig.arity op) → FuzzyOpens B₁.carrier)
      (η : Fin (sig.arity op) → FuzzyOpens B₂.carrier),
      (∀ i, IsRelCoherent R (μ i).val (η i).val) →
      ((sig.lifting op).app B₁.carrier μ).val (B₁.str.toFun b₁) =
        ((sig.lifting op).app B₂.carrier η).val (B₂.str.toFun b₂)

/-- Two states `b₁ ∈ B₁` and `b₂ ∈ B₂` are `Σ`-bisimilar iff they are related by some
`Σ`-bisimulation (`main.tex` line 658). -/
@[expose]
public def SigmaBisimilar {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {B₁ B₂ : FuzzyGeometricModel T Φ}
    (b₁ : B₁.carrier) (b₂ : B₂.carrier) : Prop :=
  ∃ R : B₁.carrier → B₂.carrier → Prop, IsSigmaBisim sig B₁ B₂ R ∧ R b₁ b₂

/-- **Lemma 2** (`main.tex` unlabelled Lemma, lines 659–672): for a relation `R ⊆ B₁ × B₂`
equipped with the subspace fuzzy topology, a pair of fuzzy open sets `(μ, η)` is `R`-coherent
if and only if `π₁⁻¹(μ) = π₂⁻¹(η)`. -/
theorem isRelCoherent_iff_preimage_eq {B₁ B₂ : FuzzyTop.{u}} (R : B₁ → B₂ → Prop)
    (μ : FuzzyOpens B₁) (η : FuzzyOpens B₂) :
    IsRelCoherent R μ.val η.val ↔
      (relFst R).frameHom μ = (relSnd R).frameHom η := by
  constructor
  · rintro ⟨h₁, h₂⟩
    apply FuzzyOpens.ext
    apply le_antisymm
    · calc
        FuzzySet.preimage (relFst R).toFun μ.val
            ≤ FuzzySet.preimage (relSnd R).toFun
                (FuzzySet.directImage (relSnd R).toFun
                  (FuzzySet.preimage (relFst R).toFun μ.val)) :=
              FuzzySet.le_preimage_directImage _ _
        _ = FuzzySet.preimage (relSnd R).toFun (fuzzyRelImage R μ.val) := by
              rw [directImage_relSnd_preimage_relFst]
        _ ≤ FuzzySet.preimage (relSnd R).toFun η.val :=
              FuzzySet.preimage_mono _ h₁
    · calc
        FuzzySet.preimage (relSnd R).toFun η.val
            ≤ FuzzySet.preimage (relFst R).toFun
                (FuzzySet.directImage (relFst R).toFun
                  (FuzzySet.preimage (relSnd R).toFun η.val)) :=
              FuzzySet.le_preimage_directImage _ _
        _ = FuzzySet.preimage (relFst R).toFun (fuzzyRelPreimage R η.val) := by
              rw [directImage_relFst_preimage_relSnd]
        _ ≤ FuzzySet.preimage (relFst R).toFun μ.val :=
              FuzzySet.preimage_mono _ h₂
  · intro heq
    have hpt : ∀ b₁ b₂, R b₁ b₂ → μ.val b₁ = η.val b₂ := fun b₁ b₂ hR ↦
      congrFun (FuzzyOpens.ext_iff.mp heq) ⟨(b₁, b₂), hR⟩
    constructor
    · intro b₂
      refine iSup₂_le fun b₁ hR ↦ ?_
      rw [hpt b₁ b₂ hR]
    · intro b₁
      refine iSup₂_le fun b₂ hR ↦ ?_
      rw [← hpt b₁ b₂ hR]

/-! ### Corollary 2, Corollary 3, and Theorem 4 -/

private theorem isSigmaBisim_preserves_grade {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {B₁ B₂ : FuzzyGeometricModel T Φ}
    {R : B₁.carrier → B₂.carrier → Prop} (hR : IsSigmaBisim sig B₁ B₂ R) :
    ∀ (α : Formula Φ sig.Op sig.arity) (b₁ : B₁.carrier) (b₂ : B₂.carrier),
      R b₁ b₂ → B₁.grade sig b₁ α = B₂.grade sig b₂ α
  | .top, _, _, _ => rfl
  | .var p, b₁, b₂, hb => (hR b₁ b₂ hb).1 p
  | .inf α β, b₁, b₂, hb => by
      change B₁.grade sig b₁ α ⊓ B₁.grade sig b₁ β =
        B₂.grade sig b₂ α ⊓ B₂.grade sig b₂ β
      rw [isSigmaBisim_preserves_grade sig hR α b₁ b₂ hb,
          isSigmaBisim_preserves_grade sig hR β b₁ b₂ hb]
  | .iSup f, b₁, b₂, hb => by
      change (⨆ j, B₁.eval sig (f j)).val b₁ = (⨆ j, B₂.eval sig (f j)).val b₂
      rw [FuzzyOpens.val_iSup, FuzzyOpens.val_iSup, iSup_apply, iSup_apply]
      exact iSup_congr fun j ↦ isSigmaBisim_preserves_grade sig hR (f j) b₁ b₂ hb
  | .modal op args, b₁, b₂, hb => by
      have hcoh : ∀ i, IsRelCoherent R (B₁.eval sig (args i)).val (B₂.eval sig (args i)).val := by
        intro i
        rw [isRelCoherent_iff_preimage_eq]
        apply FuzzyOpens.ext
        funext p
        exact isSigmaBisim_preserves_grade sig hR (args i) p.1.1 p.1.2 p.2
      exact (hR b₁ b₂ hb).2 op (fun i ↦ B₁.eval sig (args i)) (fun i ↦ B₂.eval sig (args i)) hcoh

/-- **Corollary 2** (`main.tex` Corollary `\label{24}`, lines 675–683): `Σ`-bisimilarity implies
modal equivalence. -/
theorem sigmaBisimilar_implies_modalEquiv {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {B₁ B₂ : FuzzyGeometricModel T Φ}
    {b₁ : B₁.carrier} {b₂ : B₂.carrier} (h : SigmaBisimilar sig b₁ b₂) :
    FuzzyGeometricModel.ModalEquiv sig b₁ b₂ := by
  rcases h with ⟨R, hR, hb⟩
  intro α
  exact isSigmaBisim_preserves_grade sig hR α b₁ b₂ hb

/-- **Corollary 3** (`main.tex` Corollary `\label{25}`, lines 684–717): every Aczel–Mendler
bisimulation is a `Σ`-bisimulation. Because `R`-coherence of `(μᵢ, ηᵢ)` already yields exact
equality `π₁⁻¹(μᵢ) = π₂⁻¹(ηᵢ)` by Lemma 2, monotonicity of `sig` is not even needed, so this
strictly generalizes Corollary 3. -/
theorem aczelMendlerBisim_is_sigmaBisim {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {B₁ B₂ : FuzzyGeometricModel T Φ}
    {R : B₁.carrier → B₂.carrier → Prop} (hAM : IsAczelMendlerBisim B₁ B₂ R) :
    IsSigmaBisim sig B₁ B₂ R := by
  rcases hAM with ⟨hval, γ, hγ₁, hγ₂⟩
  intro b₁ b₂ hb
  refine ⟨hval b₁ b₂ hb, fun op μ η hcoh ↦ ?_⟩
  let p : relSubspaceSpace R := ⟨(b₁, b₂), hb⟩
  have hpre : (fun i ↦ (relFst R).frameHom (μ i)) = fun i ↦ (relSnd R).frameHom (η i) :=
    funext fun i ↦ (isRelCoherent_iff_preimage_eq R (μ i) (η i)).mp (hcoh i)
  have h₁ : B₁.str.toFun b₁ = (T.map (relFst R)).toFun (γ.toFun p) :=
    (congrArg (fun m : relSubspaceSpace R ⟶ T.obj B₁.carrier ↦ m.toFun p) hγ₁).symm
  have h₂ : B₂.str.toFun b₂ = (T.map (relSnd R)).toFun (γ.toFun p) :=
    (congrArg (fun m : relSubspaceSpace R ⟶ T.obj B₂.carrier ↦ m.toFun p) hγ₂).symm
  have hnat₁ := (sig.lifting op).naturality (relFst R) μ
  have hnat₂ := (sig.lifting op).naturality (relSnd R) η
  calc
    ((sig.lifting op).app B₁.carrier μ).val (B₁.str.toFun b₁)
        = ((sig.lifting op).app B₁.carrier μ).val ((T.map (relFst R)).toFun (γ.toFun p)) := by
          rw [h₁]
    _ = ((T.map (relFst R)).frameHom ((sig.lifting op).app B₁.carrier μ)).val (γ.toFun p) := rfl
    _ = ((sig.lifting op).app (relSubspaceSpace R) (fun i ↦ (relFst R).frameHom (μ i))).val
          (γ.toFun p) := by rw [hnat₁]
    _ = ((sig.lifting op).app (relSubspaceSpace R) (fun i ↦ (relSnd R).frameHom (η i))).val
          (γ.toFun p) := by rw [hpre]
    _ = ((T.map (relSnd R)).frameHom ((sig.lifting op).app B₂.carrier η)).val (γ.toFun p) := by
          rw [hnat₂]
    _ = ((sig.lifting op).app B₂.carrier η).val ((T.map (relSnd R)).toFun (γ.toFun p)) := rfl
    _ = ((sig.lifting op).app B₂.carrier η).val (B₂.str.toFun b₂) := by rw [← h₂]

/-- Union of all `Σ`-bisimulations between `B₁` and `B₂` is a `Σ`-bisimulation (generalizing
Theorem 4 to pairs of models). -/
theorem iSup_sigmaBisim_is_sigmaBisim {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (B₁ B₂ : FuzzyGeometricModel T Φ) :
    IsSigmaBisim sig B₁ B₂ (fun b₁ b₂ ↦ SigmaBisimilar sig b₁ b₂) := by
  rintro b₁ b₂ ⟨R, hR, hb⟩
  have hsub : ∀ x y, R x y → SigmaBisimilar sig x y := fun x y hxy ↦ ⟨R, hR, hxy⟩
  refine ⟨(hR b₁ b₂ hb).1, fun op μ η hcoh ↦ ?_⟩
  refine (hR b₁ b₂ hb).2 op μ η fun i ↦ ?_
  exact ⟨le_trans (fuzzyRelImage_mono_rel hsub (μ i).val) (hcoh i).1,
         le_trans (fuzzyRelPreimage_mono_rel hsub (η i).val) (hcoh i).2⟩

/-- **Theorem 4** (`main.tex` Theorem `\label{26}`, lines 718–724): for a fuzzy geometric model
`B`, the union `R' = ⋃ { R | R is a Σ-bisimulation from B to B }` is a `Σ`-bisimulation from
`B` to itself. -/
theorem sUnion_self_sigmaBisim_is_sigmaBisim {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (B : FuzzyGeometricModel T Φ) :
    IsSigmaBisim sig B B (fun b₁ b₂ ↦ ∃ R, IsSigmaBisim sig B B R ∧ R b₁ b₂) :=
  iSup_sigmaBisim_is_sigmaBisim sig B B

/-! ### Sober `Σ`-bisimulations and Conclusion corollary (`main.tex` line 733) -/

/-- `Σ`-bisimulation between sober fuzzy geometric models for `T : SFuzzyTop ⥤ SFuzzyTop`. -/
@[expose]
public def SoberModel.IsSigmaBisim {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (B₁ B₂ : SoberModel T Φ)
    (R : B₁.carrier.obj → B₂.carrier.obj → Prop) : Prop :=
  ∀ b₁ b₂, R b₁ b₂ →
    (∀ p : Φ, (B₁.val p).val b₁ = (B₂.val p).val b₂) ∧
    ∀ (op : sig.Op) (μ : Fin (sig.arity op) → FuzzyOpens B₁.carrier.obj)
      (η : Fin (sig.arity op) → FuzzyOpens B₂.carrier.obj),
      (∀ i, IsRelCoherent R (μ i).val (η i).val) →
      ((sig.lifting op).app B₁.carrier μ).val (B₁.str.hom.toFun b₁) =
        ((sig.lifting op).app B₂.carrier η).val (B₂.str.hom.toFun b₂)

/-- `Σ`-bisimilarity between states of sober fuzzy geometric models. -/
@[expose]
public def SoberModel.SigmaBisimilar {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) {B₁ B₂ : SoberModel T Φ}
    (b₁ : B₁.carrier.obj) (b₂ : B₂.carrier.obj) : Prop :=
  ∃ R : B₁.carrier.obj → B₂.carrier.obj → Prop, SoberModel.IsSigmaBisim sig B₁ B₂ R ∧ R b₁ b₂

private theorem sober_isSigmaBisim_preserves_grade {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) {B₁ B₂ : SoberModel T Φ}
    {R : B₁.carrier.obj → B₂.carrier.obj → Prop} (hR : SoberModel.IsSigmaBisim sig B₁ B₂ R) :
    ∀ (α : Formula Φ sig.Op sig.arity) (b₁ : B₁.carrier.obj) (b₂ : B₂.carrier.obj),
      R b₁ b₂ → B₁.grade sig b₁ α = B₂.grade sig b₂ α
  | .top, _, _, _ => rfl
  | .var p, b₁, b₂, hb => (hR b₁ b₂ hb).1 p
  | .inf α β, b₁, b₂, hb => by
      change B₁.grade sig b₁ α ⊓ B₁.grade sig b₁ β =
        B₂.grade sig b₂ α ⊓ B₂.grade sig b₂ β
      rw [sober_isSigmaBisim_preserves_grade sig hR α b₁ b₂ hb,
          sober_isSigmaBisim_preserves_grade sig hR β b₁ b₂ hb]
  | .iSup f, b₁, b₂, hb => by
      change (⨆ j, B₁.eval sig (f j)).val b₁ = (⨆ j, B₂.eval sig (f j)).val b₂
      rw [FuzzyOpens.val_iSup, FuzzyOpens.val_iSup, iSup_apply, iSup_apply]
      exact iSup_congr fun j ↦ sober_isSigmaBisim_preserves_grade sig hR (f j) b₁ b₂ hb
  | .modal op args, b₁, b₂, hb => by
      have hcoh : ∀ i, IsRelCoherent R (B₁.eval sig (args i)).val (B₂.eval sig (args i)).val := by
        intro i
        rw [isRelCoherent_iff_preimage_eq]
        apply FuzzyOpens.ext
        funext p
        exact sober_isSigmaBisim_preserves_grade sig hR (args i) p.1.1 p.1.2 p.2
      exact (hR b₁ b₂ hb).2 op (fun i ↦ B₁.eval sig (args i)) (fun i ↦ B₂.eval sig (args i)) hcoh

/-- Conclusion corollary (`main.tex` line 733): for an endofunctor `T` on **SFuzzy-Top** with a
characteristic fuzzy geometric modal signature `sig`, `Σ`-bisimilarity implies behavioural
equivalence. -/
theorem sober_sigmaBisimilar_implies_behavEquiv {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic)
    {B₁ B₂ : SoberModel T Φ} {b₁ : B₁.carrier.obj} {b₂ : B₂.carrier.obj}
    (h : SoberModel.SigmaBisimilar sig b₁ b₂) :
    SoberModel.BehavEquiv b₁ b₂ := by
  rcases h with ⟨R, hR, hb⟩
  exact modalEquiv_implies_behavEquiv sig hChar fun α ↦
    sober_isSigmaBisim_preserves_grade sig hR α b₁ b₂ hb

/-! ### Non-degenerate intended-domain witnesses (joint non-vacuity) -/

/-- The crisp discrete fuzzy topological space on a type `X`, whose fuzzy open sets are all
`{0, 1}`-valued functions `X → [0, 1]`. -/
@[expose]
public def crispDiscreteSpace (X : Type u) : FuzzyTop.{u} where
  carrier := X
  top :=
    { IsOpen := { μ : FuzzySet X | ∀ x, μ x = ⊥ ∨ μ x = ⊤ }
      isOpen_bot := fun _ ↦ Or.inl rfl
      isOpen_top := fun _ ↦ Or.inr rfl
      isOpen_inf := fun hμ hη x ↦ by
        rcases hμ x with h₁ | h₁ <;> rcases hη x with h₂ | h₂
        · left; simp [h₁, h₂]
        · left; simp [h₁, h₂]
        · left; simp [h₁, h₂]
        · right; simp [h₁, h₂]
      isOpen_sSup := fun {C} hC x ↦ by
        classical
        by_cases hex : ∃ μ ∈ C, μ x = ⊤
        · right
          rcases hex with ⟨μ, hμ, hx⟩
          apply le_antisymm le_top
          exact le_trans (le_of_eq hx.symm) (le_sSup (α := FuzzySet X) hμ x)
        · left
          push Not at hex
          apply le_antisymm _ bot_le
          rw [sSup_apply]
          refine iSup_le fun g ↦ ?_
          rcases hC g.1 g.2 x with h0 | h1
          · exact le_of_eq h0
          · exact False.elim (hex g.1 g.2 h1) }

/-- Every crisp discrete fuzzy topological space `(X, {0, 1}^X)` is sober. -/
theorem crispDiscreteSpace_isSober (X : Type u) : IsSober (crispDiscreteSpace X) := by
  classical
  let delta : X → FuzzyOpens (crispDiscreteSpace X) := fun x ↦
    ⟨fun y ↦ if y = x then ⊤ else ⊥, fun y ↦ by dsimp only; split_ifs <;> simp⟩
  constructor
  · intro x₁ x₂ heq
    have h1 := congrArg (fun k ↦ ptsApply k (delta x₁)) heq
    change (if x₁ = x₁ then (⊤ : I) else ⊥) = (if x₂ = x₁ then ⊤ else ⊥) at h1
    by_contra hne
    have hne' : x₂ ≠ x₁ := fun h ↦ hne h.symm
    simp only [↓reduceIte, hne'] at h1
    exact one_ne_zero h1
  · intro (h : FrameHom (Frm.of (FuzzyOpens (crispDiscreteSpace X))) I)
    have hsup_top : (⨆ x : X, delta x) = ⊤ := by
      apply FuzzyOpens.ext
      funext x
      rw [FuzzyOpens.val_iSup, iSup_apply]
      apply le_antisymm le_top
      exact le_trans (by simp [delta]) (le_iSup (fun y ↦ (delta y).val x) x)
    have hdisj : ∀ x₁ x₂ : X, x₁ ≠ x₂ → h (delta x₁) ⊓ h (delta x₂) = ⊥ := by
      intro x₁ x₂ hne
      rw [← map_inf]
      have hbot : delta x₁ ⊓ delta x₂ = ⊥ := by
        apply FuzzyOpens.ext
        funext (y : X)
        change (if y = x₁ then (⊤ : I) else ⊥) ⊓ (if y = x₂ then ⊤ else ⊥) = ⊥
        by_cases hy : y = x₁
        · subst hy
          simp [hne]
        · simp [hy]
      rw [hbot]
      exact map_bot h
    have hex_pos : ∃ x₀ : X, h (delta x₀) ≠ ⊥ := by
      by_contra hall
      push Not at hall
      have h1 : (⊤ : I) = ⊥ := by
        calc
          (⊤ : I) = h ⊤ := (map_top h).symm
          _ = h (⨆ x : X, delta x) := by rw [hsup_top]
          _ = ⨆ x : X, h (delta x) := map_iSup h delta
          _ = ⊥ := by simp [hall]
      exact one_ne_zero h1
    obtain ⟨x₀, hx₀⟩ := hex_pos
    have hother : ∀ x : X, x ≠ x₀ → h (delta x) = ⊥ := by
      intro x hne
      have hinf := hdisj x x₀ hne
      rcases le_total (h (delta x)) (h (delta x₀)) with hle | hle
      · rwa [inf_eq_left.mpr hle] at hinf
      · rw [inf_eq_right.mpr hle] at hinf
        exact False.elim (hx₀ hinf)
    have hx₀_one : h (delta x₀) = ⊤ := by
      have htop : (⨆ x : X, h (delta x)) = ⊤ := by
        rw [← map_iSup, hsup_top, map_top]
      rw [← htop]
      apply le_antisymm (le_iSup (fun x ↦ h (delta x)) x₀)
      refine iSup_le fun x ↦ ?_
      by_cases hxeq : x = x₀
      · subst hxeq; exact le_rfl
      · rw [hother x hxeq]; exact bot_le
    refine ⟨x₀, ?_⟩
    apply FrameHom.ext
    intro u
    have hu_eq : u = ⨆ x : { x : X | u.val x = ⊤ }, delta x.1 := by
      apply FuzzyOpens.ext
      funext y
      rw [FuzzyOpens.val_iSup, iSup_apply]
      rcases u.isOpen y with h0 | h1
      · rw [h0]
        symm
        apply le_antisymm _ bot_le
        refine iSup_le fun x ↦ ?_
        have hne : y ≠ x.1 := by
          intro heq
          subst heq
          have : (⊥ : I) = ⊤ := h0.symm.trans x.2
          exact zero_ne_one this
        simp [delta, hne]
      · rw [h1]
        symm
        apply le_antisymm le_top
        exact le_trans (by simp [delta])
          (le_iSup (fun x : { x : X | u.val x = ⊤ } ↦ (delta x.1).val y) ⟨y, h1⟩)
    change u.val x₀ = h u
    conv_rhs => rw [hu_eq, map_iSup]
    rcases u.isOpen x₀ with h0 | h1
    · rw [h0]
      symm
      apply le_antisymm _ bot_le
      refine iSup_le fun x ↦ ?_
      have hne : x.1 ≠ x₀ := by
        intro heq
        have : (⊤ : I) = ⊥ := x.2.symm.trans (heq ▸ h0)
        exact one_ne_zero this
      rw [hother x.1 hne]
    · rw [h1]
      symm
      apply le_antisymm le_top
      exact le_trans (le_of_eq hx₀_one.symm)
        (le_iSup (fun x : { x : X | u.val x = ⊤ } ↦ h (delta x.1)) ⟨x₀, h1⟩)

/-- The non-degenerate 2-point sober fuzzy topological space on `ULift Bool`. -/
@[expose]
public def crispDiscreteBool : SFuzzyTop.{u} :=
  ⟨crispDiscreteSpace (ULift.{u} Bool), crispDiscreteSpace_isSober (ULift.{u} Bool)⟩

/-- Characteristic monotone 1-operator signature `{id}` for the identity endofunctor
`𝟭 SFuzzyTop`. -/
@[expose]
public def idSoberSignature : SoberModalSignature (𝟭 SFuzzyTop.{u}) where
  Op := PUnit
  arity _ := 1
  lifting _ :=
    { app := fun _ μ ↦ μ 0
      naturality := fun _ _ ↦ rfl }

/-- `idSoberSignature` is characteristic for `𝟭 SFuzzyTop`. -/
theorem idSoberSignature_isCharacteristic : idSoberSignature.{u}.IsCharacteristic := by
  intro S
  have hsub : idSoberSignature.subbasisSet S = S.obj.top.IsOpen := by
    ext g
    constructor
    · rintro ⟨_, μ, rfl⟩
      exact (μ ⟨0, Nat.zero_lt_one⟩).isOpen
    · intro hg
      exact ⟨PUnit.unit, fun _ ↦ ⟨g, hg⟩, rfl⟩
  rw [hsub]
  refine ⟨Set.Subset.rfl, FuzzyTopologicalSpace.finiteMeets_subset_isOpen _ Set.Subset.rfl,
    fun _ hb₁ _ hb₂ ↦ FuzzyTopologicalSpace.finiteMeets_inf_mem hb₁ hb₂, fun t ht ↦ ?_⟩
  refine ⟨{t}, ?_, by simp⟩
  intro x hx
  have hx' : x = t := Set.mem_singleton_iff.mp hx
  subst hx'
  exact ⟨{x}, by simpa using ht, by simp⟩

/-- `idSoberSignature` is monotone. -/
theorem idSoberSignature_isMonotone : idSoberSignature.{u}.IsMonotone :=
  fun _ _ _ _ h ↦ h ⟨0, Nat.zero_lt_one⟩

private noncomputable def idFormulaToFree (Φ : Type u) :
    Formula Φ idSoberSignature.{u}.Op idSoberSignature.{u}.arity →
      FreeFrame (ULift.{u} ℕ × Φ)
  | .top => ⊤
  | .var p => FreeFrame.gen (⟨0⟩, p)
  | .inf α β => idFormulaToFree Φ α ⊓ idFormulaToFree Φ β
  | .iSup f => ⨆ j, idFormulaToFree Φ (f j)
  | .modal _ args =>
      FreeFrame.map (fun np : ULift.{u} ℕ × Φ ↦ (⟨np.1.down + 1⟩, np.2))
        (idFormulaToFree Φ (args ⟨0, Nat.zero_lt_one⟩))

private def iterEndo {X : SFuzzyTop.{u}} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => f ≫ iterEndo f n

private theorem eval_id_eq_lift {Φ : Type u} (B : SoberModel (𝟭 SFuzzyTop.{u}) Φ) :
    ∀ α : Formula Φ idSoberSignature.{u}.Op idSoberSignature.{u}.arity,
      B.eval idSoberSignature α =
        FreeFrame.lift (fun np : ULift.{u} ℕ × Φ ↦
            (iterEndo B.str np.1.down).hom.frameHom (B.val np.2))
          (idFormulaToFree Φ α)
  | .top => (map_top _).symm
  | .var p => by
      change B.val p = _
      rw [idFormulaToFree, FreeFrame.lift_gen]
      exact FuzzyOpens.ext rfl
  | .inf α β => by
      rw [SoberModel.eval_inf, idFormulaToFree, map_inf,
          eval_id_eq_lift B α, eval_id_eq_lift B β]
  | .iSup f => by
      rw [SoberModel.eval_iSup, idFormulaToFree, map_iSup]
      exact iSup_congr fun j ↦ eval_id_eq_lift B (f j)
  | .modal op args => by
      have h1 : B.eval idSoberSignature (.modal op args) =
          B.str.hom.frameHom (B.eval idSoberSignature (args ⟨0, Nat.zero_lt_one⟩)) := rfl
      rw [h1, idFormulaToFree, eval_id_eq_lift B (args ⟨0, Nat.zero_lt_one⟩)]
      change B.str.hom.frameHom
          (FreeFrame.lift _ (idFormulaToFree Φ (args ⟨0, Nat.zero_lt_one⟩))) =
        FreeFrame.lift _
          (FreeFrame.map _ (idFormulaToFree Φ (args ⟨0, Nat.zero_lt_one⟩)))
      let h₁ : FrameHom (FreeFrame (ULift.{u} ℕ × Φ)) (FuzzyOpens B.carrier.obj) :=
        B.str.hom.frameHom.comp (FreeFrame.lift fun np : ULift.{u} ℕ × Φ ↦
          (iterEndo B.str np.1.down).hom.frameHom (B.val np.2))
      let h₂ : FrameHom (FreeFrame (ULift.{u} ℕ × Φ)) (FuzzyOpens B.carrier.obj) :=
        (FreeFrame.lift fun np : ULift.{u} ℕ × Φ ↦
          (iterEndo B.str np.1.down).hom.frameHom (B.val np.2)).comp
          (FreeFrame.map fun np : ULift.{u} ℕ × Φ ↦ (⟨np.1.down + 1⟩, np.2))
      have heq : h₁ = h₂ := FreeFrame.hom_ext_gen fun np ↦ by
        change B.str.hom.frameHom (FreeFrame.lift _ (FreeFrame.gen np)) =
          FreeFrame.lift _ (FreeFrame.map _ (FreeFrame.gen np))
        rw [FreeFrame.lift_gen, FreeFrame.map_gen, FreeFrame.lift_gen]
        exact FuzzyOpens.ext rfl
      exact DFunLike.congr_fun heq (idFormulaToFree Φ (args ⟨0, Nat.zero_lt_one⟩))

/-- For `T = 𝟭 SFuzzyTop` and `sig = idSoberSignature`, the global Lindenbaum–Tarski quotient
is `Small.{u}` for every `Φ : Type u`, giving a concrete non-degenerate family of instances where
repaired **Theorem 2** (`finalModel_isTerminal`) applies. -/
theorem small_globalFormulaQuotient_id (Φ : Type u) :
    Small.{u} (GlobalFormulaQuotient (𝟭 SFuzzyTop.{u}) idSoberSignature Φ) := by
  let S : Set (FreeFrame (ULift.{u} ℕ × Φ)) := Set.range (idFormulaToFree Φ)
  let f : S → GlobalFormulaQuotient (𝟭 SFuzzyTop.{u}) idSoberSignature Φ :=
    fun s ↦ Quotient.mk (globalFormulaSetoid _ _ _) s.2.choose
  have hsurj : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q fun α ↦ ?_
    refine ⟨⟨idFormulaToFree Φ α, ⟨α, rfl⟩⟩, ?_⟩
    apply Quotient.sound
    intro B
    rw [eval_id_eq_lift B, eval_id_eq_lift B]
    have hch :
        idFormulaToFree Φ (⟨α, rfl⟩ : ∃ β, idFormulaToFree Φ β = idFormulaToFree Φ α).choose =
          idFormulaToFree Φ α :=
      (⟨α, rfl⟩ : ∃ β, idFormulaToFree Φ β = idFormulaToFree Φ α).choose_spec
    exact congrArg _ hch
  exact small_of_surjective hsurj

/-- Concrete non-degenerate 2-state flip-flop sober model on `crispDiscreteBool` with
transition `Bool.not` and nontrivial valuation separating the two states. -/
@[expose]
public def flipFlopModel : SoberModel (𝟭 SFuzzyTop.{u}) (ULift.{u} PUnit) where
  carrier := crispDiscreteBool.{u}
  str := ObjectProperty.homMk
    { toFun := fun b ↦ ⟨!b.down⟩
      continuous := fun g hg x ↦ hg ⟨!x.down⟩ }
  val _ := ⟨fun b ↦ if b.down then ⊤ else ⊥, fun b ↦ by cases b.down <;> simp⟩

/-- Joint non-vacuity witness for the repaired **Theorem 2** (`finalModel_isTerminal`): the final
model for `𝟭 SFuzzyTop` exists, is terminal, and distinguishes the two states `true ≠ false` of
`flipFlopModel` via the unique final morphism. -/
theorem id_finalModel_nonvacuity :
    ((finalModel_isTerminal (𝟭 SFuzzyTop.{u}) idSoberSignature (ULift.{u} PUnit)
        idSoberSignature_isCharacteristic.{u}
        (small_globalFormulaQuotient_id (ULift.{u} PUnit))).from flipFlopModel).toHom.hom.toFun
        ⟨true⟩ ≠
      ((finalModel_isTerminal (𝟭 SFuzzyTop.{u}) idSoberSignature (ULift.{u} PUnit)
        idSoberSignature_isCharacteristic.{u}
        (small_globalFormulaQuotient_id (ULift.{u} PUnit))).from flipFlopModel).toHom.hom.toFun
        ⟨false⟩ := by
  intro heq
  let hTerm := finalModel_isTerminal (𝟭 SFuzzyTop.{u}) idSoberSignature (ULift.{u} PUnit)
    idSoberSignature_isCharacteristic.{u} (small_globalFormulaQuotient_id (ULift.{u} PUnit))
  have hMod : SoberModel.ModalEquiv idSoberSignature (M₁ := flipFlopModel) (M₂ := flipFlopModel)
      ⟨true⟩ ⟨false⟩ :=
    SoberModel.behavEquiv_implies_modalEquiv idSoberSignature
      ⟨_, hTerm.from flipFlopModel, hTerm.from flipFlopModel, heq⟩
  have hp := hMod (.var ⟨PUnit.unit⟩)
  change (1 : I) = 0 at hp
  exact one_ne_zero hp

end Papers.arxiv_2205_13387
