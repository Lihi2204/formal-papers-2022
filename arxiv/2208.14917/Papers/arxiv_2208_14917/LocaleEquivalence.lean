module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_14917.LocaleComparison
public import Papers.arxiv_2208_14917.UniformityCriterion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Isomorphisms for Equivalent Locales and Surjectivity of `∂_X`

Formalizes Lemma 4.10 and Theorem 4.5 from
`arXiv:2208.14917v1`:
- `pointedConfigCastV`: canonical bijection `PointedConfig S base X.V ≃ PointedConfig S base X'.V`
  when `hV : X.V = X'.V`;
- `uniformFnEquivOfIsEquivalent`, `uniformFnZeroEquivOfIsEquivalent`: canonical `ℝ`-linear
  isomorphisms `UniformFn base X ≃ₗ[ℝ] UniformFn base X'` (`C_unif`) and
  `UniformFnZero base X ≃ₗ[ℝ] UniformFnZero base X'` (`C⁰_unif`);
- `closedUniformFormEquivOfIsEquivalent`: canonical `ℝ`-linear isomorphism
  `ClosedUniformForm I base X ≃ₗ[ℝ] ClosedUniformForm I base X'` commuting with `uniformDiff`
  and `uniformDiffZero`;
- `surjective_uniformDiff`: Theorem 4.5, surjectivity of
  `∂_X : C_unif(S^X) → Z¹_unif(S^X)` for any crystal lattice `L`.
-/

@[expose] public section
universe u v v' w uS
namespace Papers.arxiv_2208_14917
open SymMultigraph PointedConfig

section Equivalence
variable {S : Type uS} {I : Interaction S} {base : S}

private lemma castV_symm {V V' : Type u} (hV : V = V') (x' : V') : hV ▸ (hV.symm ▸ x') = x' := by
  subst hV; rfl
private lemma symm_castV {V V' : Type u} (hV : V = V') (x : V) : hV.symm ▸ (hV ▸ x) = x := by
  subst hV; rfl
private lemma castV_inj {V V' : Type u} (hV : V = V') :
    Function.Injective (fun x : V ↦ hV ▸ x) := by
  subst hV; exact fun _ _ h ↦ h

variable {X : SymMultigraph.{u, v}} {X' : SymMultigraph.{u, v'}}

/-- Canonical transport of `PointedConfig S base X.V` along `hV : X.V = X'.V`. -/
noncomputable def pointedConfigCastV (hV : X.V = X'.V) :
    PointedConfig S base X.V ≃ PointedConfig S base X'.V where
  toFun η := ⟨fun x' ↦ η (hV.symm ▸ x'), by
    refine (η.finite_support.image (fun x ↦ hV ▸ x)).subset fun x' hx' ↦ ?_
    refine ⟨hV.symm ▸ x', ?_, castV_symm hV x'⟩
    simpa [mem_support] using hx'⟩
  invFun η' := ⟨fun x ↦ η' (hV ▸ x), by
    refine (η'.finite_support.image (fun x' ↦ hV.symm ▸ x')).subset fun x hx ↦ ?_
    refine ⟨hV ▸ x, ?_, symm_castV hV x⟩
    simpa [mem_support] using hx⟩
  left_inv η := PointedConfig.ext fun x ↦ by dsimp; rw [symm_castV hV x]
  right_inv η' := PointedConfig.ext fun x' ↦ by dsimp; rw [castV_symm hV x']

@[simp] theorem pointedConfigCastV_rfl (η : PointedConfig S base X.V) :
    pointedConfigCastV (X := X) (X' := X) rfl η = η := by
  ext x; rfl

@[simp] theorem pointedConfigCastV_apply (hV : X.V = X'.V) (η : PointedConfig S base X.V)
    (x' : X'.V) : pointedConfigCastV hV η x' = η (hV.symm ▸ x') := rfl

@[simp] theorem pointedConfigCastV_symm_apply (hV : X.V = X'.V)
    (η' : PointedConfig S base X'.V) (x : X.V) :
    (pointedConfigCastV (X := X) (X' := X') hV).symm η' x = η' (hV ▸ x) := rfl

private theorem conservedEval_pointedConfigCastV_symm (hV : X.V = X'.V)
    (τ' : PointedConfig S base X'.V) :
    conservedEval I ((pointedConfigCastV (X := X) (X' := X') hV).symm τ') =
      conservedEval I τ' := by
  classical
  ext ξ; simp only [conservedEval_apply, conservedSum_def]
  exact Finset.sum_nbij' (fun x ↦ hV ▸ x) (fun x' ↦ hV.symm ▸ x')
    (fun x hx ↦ mem_support.mpr (by simpa [mem_support] using hx))
    (fun x' hx' ↦ mem_support.mpr (by simpa [mem_support, castV_symm] using hx'))
    (fun x _ ↦ symm_castV hV x) (fun x' _ ↦ castV_symm hV x') (fun _ _ ↦ rfl)

private theorem conservedEval_pointedConfigCastV (hV : X.V = X'.V)
    (τ : PointedConfig S base X.V) :
    conservedEval I (pointedConfigCastV (X := X) (X' := X') hV τ) = conservedEval I τ := by
  have h := conservedEval_pointedConfigCastV_symm (I := I) (X := X) (X' := X') hV
    (pointedConfigCastV hV τ)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private lemma clusterCoeff_castV_aux {V V' : Type u} (hV : V = V') (f : PointedConfig S base V → ℝ)
    (Λ : Finset V) (σ : ↥Λ → S) (σ' : ↥(Λ.map ⟨fun x ↦ hV ▸ x, castV_inj hV⟩) → S)
    (hσ : ∀ x : ↥Λ, σ x = σ' ⟨hV ▸ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩) :
    clusterCoeff base (fun η' : PointedConfig S base V' ↦ f ⟨fun x ↦ η' (hV ▸ x), by
        refine (η'.finite_support.image (fun x' ↦ hV.symm ▸ x')).subset fun x hx ↦
          ⟨hV ▸ x, ?_, symm_castV hV x⟩
        simpa [mem_support] using hx⟩)
      (Λ.map ⟨fun x ↦ hV ▸ x, castV_inj hV⟩) σ' =
    clusterCoeff base f Λ σ := by
  subst hV
  have hσeq : σ = fun x ↦ σ' ⟨x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ := funext hσ
  subst hσeq
  let e : V ↪ V := ⟨fun x ↦ x, castV_inj rfl⟩
  have h_emb : Λ.map e = Λ := by ext z; simp [e]
  have hf₀ : (fun η' : PointedConfig S base V ↦ f ⟨fun x ↦ η' x, by
      refine (η'.finite_support.image fun x ↦ x).subset fun x hx ↦ ⟨x, ?_, rfl⟩
      simpa [mem_support] using hx⟩) = f :=
    funext fun η' ↦ congrArg f (PointedConfig.ext fun _ ↦ rfl)
  change clusterCoeff base (fun η' : PointedConfig S base V ↦ f ⟨fun x ↦ η' x, by
      refine (η'.finite_support.image fun x ↦ x).subset fun x hx ↦ ⟨x, ?_, rfl⟩
      simpa [mem_support] using hx⟩) (Λ.map e) σ' = _
  rw [hf₀]
  have he : ∀ (M : Finset V) (τ : ↥M → S) (hM : M = Λ)
      (hτ : ∀ x : ↥Λ, τ ⟨x.1, hM ▸ x.2⟩ = σ' ⟨x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩),
      clusterCoeff base f M τ =
        clusterCoeff base f Λ (fun x ↦ σ' ⟨x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩) := by
    rintro M τ rfl hτ
    congr 1; ext x; exact hτ x
  exact he (Λ.map e) σ' h_emb fun x ↦ rfl

/-- Equivalence of `X` and `X'` induces invariance of `IsUniformFn` under `pointedConfigCastV`. -/
theorem isUniformFn_castV_iff {hV : X.V = X'.V} (heq : X.IsEquivalent X' hV)
    (f : PointedConfig S base X.V → ℝ) :
    IsUniformFn base X' (fun η' ↦ f ((pointedConfigCastV (X := X) (X' := X') hV).symm η')) ↔
      IsUniformFn base X f := by
  classical
  obtain ⟨K, K', _, _, hbd⟩ := SymMultigraph.exists_diam_le_of_isEquivalent heq
  let eV : X.V ≃ X'.V := ⟨fun x ↦ hV ▸ x, fun x' ↦ hV.symm ▸ x', symm_castV hV, castV_symm hV⟩
  have heV_symm : ∀ x', hV ▸ eV.symm x' = x' := fun x' ↦ castV_symm hV x'
  constructor
  · rintro ⟨R', hR'⟩
    refine ⟨K * R', fun Λ hΛ ↦ ?_⟩
    let Λ' := Λ.map ⟨fun x ↦ hV ▸ x, castV_inj hV⟩
    have hΛ' : ¬ X'.diam (↑Λ' : Set X'.V) ≤ R' := fun hle ↦ hΛ <| by
      have hb := (hbd ↑Λ).1
      have himg : (fun x ↦ hV ▸ x) '' (↑Λ : Set X.V) = ↑Λ' := by
        ext x'; simp [Λ']
      rw [himg] at hb
      refine hb.trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hle (bot_le : (0 : ℕ∞) ≤ K)
    have hc := hR' Λ' hΛ'
    funext σ
    let σ' : ↥Λ' → S := fun x' ↦ σ ⟨eV.symm x'.1, by
      obtain ⟨x, hx, hxx'⟩ := Finset.mem_map.mp x'.2
      have hx' : eV.symm x'.1 = x := eV.symm_apply_eq.mpr hxx'.symm
      rwa [hx']⟩
    have hcc := clusterCoeff_castV_aux hV f Λ σ σ' fun x ↦ by
      simp only [σ', eV]
      congr 1; ext; exact (symm_castV hV x.1).symm
    rw [← hcc]
    exact congrFun hc σ'
  · rintro ⟨R, hR⟩
    refine ⟨K' * R, fun Λ' hΛ' ↦ ?_⟩
    let Λ := Λ'.map eV.symm.toEmbedding
    have hΛ : ¬ X.diam (↑Λ : Set X.V) ≤ R := fun hle ↦ hΛ' <| by
      have hb := (hbd ↑Λ).2
      have himg : (fun x ↦ hV ▸ x) '' (↑Λ : Set X.V) = ↑Λ' := by
        ext x'; simp only [Λ, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image,
          Finset.mem_coe]
        constructor
        · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rwa [heV_symm y']
        · intro hx'; exact ⟨eV.symm x', ⟨x', hx', rfl⟩, heV_symm x'⟩
      rw [himg] at hb
      refine hb.trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hle (bot_le : (0 : ℕ∞) ≤ K')
    have hc := hR Λ hΛ
    funext σ'
    have hmap : Λ.map ⟨fun x ↦ hV ▸ x, castV_inj hV⟩ = Λ' := by
      ext x'; simp only [Λ, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rwa [heV_symm y']
      · intro hx'; exact ⟨eV.symm x', ⟨x', hx', rfl⟩, heV_symm x'⟩
    let σ : ↥Λ → S := fun x ↦ σ' ⟨hV ▸ x.1, by
      have hmx : (hV ▸ x.1) ∈ Λ.map ⟨fun x ↦ hV ▸ x, castV_inj hV⟩ :=
        Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩
      rwa [hmap] at hmx⟩
    let σ'' : ↥(Λ.map ⟨fun x ↦ hV ▸ x, castV_inj hV⟩) → S := fun y' ↦ σ' ⟨y'.1, hmap ▸ y'.2⟩
    have hcc := clusterCoeff_castV_aux hV f Λ σ σ'' (fun _ ↦ rfl)
    rw [hc] at hcc
    have hLHS : clusterCoeff base
        (fun η' ↦ f ((pointedConfigCastV (X := X) (X' := X') hV).symm η')) Λ' σ' =
        clusterCoeff base (fun η' ↦ f ((pointedConfigCastV (X := X) (X' := X') hV).symm η'))
          (Λ.map ⟨fun x ↦ hV ▸ x, castV_inj hV⟩) σ'' := by
      have aux : ∀ {A B : Finset X'.V} (hAB : A = B) (τB : ↥B → S),
          clusterCoeff base (fun η' ↦ f ((pointedConfigCastV (X := X) (X' := X') hV).symm η'))
            B τB =
          clusterCoeff base (fun η' ↦ f ((pointedConfigCastV (X := X) (X' := X') hV).symm η'))
            A (fun y ↦ τB ⟨y.1, hAB ▸ y.2⟩) := by
        rintro A B hAB τB; subst hAB; rfl
      exact aux hmap σ'
    rw [hLHS]
    exact hcc

/-- Canonical `ℝ`-linear isomorphism `C_unif(S^X) ≃ₗ[ℝ] C_unif(S^X')` for equivalent
locales. -/
noncomputable def uniformFnEquivOfIsEquivalent {hV : X.V = X'.V} (heq : X.IsEquivalent X' hV) :
    UniformFn base X ≃ₗ[ℝ] UniformFn base X' where
  toFun f := ⟨fun η' ↦ f.1 ((pointedConfigCastV hV).symm η'),
    (isUniformFn_castV_iff heq f.1).mpr f.2⟩
  invFun f' := ⟨fun η ↦ f'.1 (pointedConfigCastV hV η), by
    have h := (isUniformFn_castV_iff (SymMultigraph.isEquivalent_symm heq) f'.1).mpr f'.2
    have heqfn : (fun η ↦ f'.1 ((pointedConfigCastV hV.symm).symm η)) =
        (fun η ↦ f'.1 (pointedConfigCastV hV η)) := funext fun η ↦
      congrArg f'.1 (PointedConfig.ext fun x ↦ by simp [pointedConfigCastV])
    rwa [heqfn] at h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| funext fun η ↦ by simp
  right_inv f' := Subtype.ext <| funext fun η' ↦ by simp

@[simp] theorem uniformFnEquivOfIsEquivalent_apply {hV : X.V = X'.V} (heq : X.IsEquivalent X' hV)
    (f : UniformFn base X) (η' : PointedConfig S base X'.V) :
    (uniformFnEquivOfIsEquivalent heq f : PointedConfig S base X'.V → ℝ) η' =
      f.1 ((pointedConfigCastV hV).symm η') := rfl

/-- Canonical `ℝ`-linear isomorphism `C⁰_unif(S^X) ≃ₗ[ℝ] C⁰_unif(S^X')` for equivalent
locales. -/
noncomputable def uniformFnZeroEquivOfIsEquivalent {hV : X.V = X'.V} (heq : X.IsEquivalent X' hV) :
    UniformFnZero base X ≃ₗ[ℝ] UniformFnZero base X' where
  toFun f :=
    ⟨fun η' ↦ f.1 ((pointedConfigCastV hV).symm η'),
      (isUniformFn_castV_iff heq f.1).mpr f.2.1,
      by
        have hbase : (pointedConfigCastV (X := X) (X' := X') hV).symm
            (baseConfig : PointedConfig S base X'.V) =
            (baseConfig : PointedConfig S base X.V) :=
          PointedConfig.ext fun _ ↦ rfl
        dsimp only
        rw [hbase]
        exact f.2.2⟩
  invFun f' :=
    ⟨fun η ↦ f'.1 (pointedConfigCastV hV η),
      by
        have h := (isUniformFn_castV_iff (SymMultigraph.isEquivalent_symm heq) f'.1).mpr f'.2.1
        have heqfn : (fun η ↦ f'.1 ((pointedConfigCastV hV.symm).symm η)) =
            (fun η ↦ f'.1 (pointedConfigCastV hV η)) := funext fun η ↦
          congrArg f'.1 (PointedConfig.ext fun _ ↦ by simp [pointedConfigCastV])
        rwa [heqfn] at h,
      by
        have hbase : pointedConfigCastV (X := X) (X' := X') hV
            (baseConfig : PointedConfig S base X.V) =
            (baseConfig : PointedConfig S base X'.V) :=
          PointedConfig.ext fun _ ↦ rfl
        dsimp only
        rw [hbase]
        exact f'.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| funext fun η ↦ by simp
  right_inv f' := Subtype.ext <| funext fun η' ↦ by simp

@[simp] theorem uniformFnZeroEquivOfIsEquivalent_apply {hV : X.V = X'.V}
    (heq : X.IsEquivalent X' hV) (f : UniformFnZero base X) (η' : PointedConfig S base X'.V) :
    (uniformFnZeroEquivOfIsEquivalent heq f : PointedConfig S base X'.V → ℝ) η' =
      f.1 ((pointedConfigCastV hV).symm η') := rfl

private noncomputable def patchCfg {V : Type u} {Y₀ : Set V}
    (η_out : PointedConfig S base V) (σ : ↥Y₀ → S) (hfin : Y₀.Finite) :
    PointedConfig S base V :=
  ⟨by classical exact fun x ↦ if hx : x ∈ Y₀ then σ ⟨x, hx⟩ else η_out x, by
    classical exact (hfin.union η_out.finite_support).subset fun x hx ↦
      if hxY : x ∈ Y₀ then Or.inl hxY else Or.inr (by simpa [dite_eq_right hxY] using hx)⟩

private lemma patchCfg_transition {G : SymMultigraph.{u, v}} {Y₀ : Set G.V}
    (hfin : Y₀.Finite) (η_out : PointedConfig S base G.V)
    (σ : (G.inducedSubgraph Y₀).V → S) (e : G.E) (he : G.o e ∈ Y₀ ∧ G.t e ∈ Y₀) :
    I.pointedTransition base G (patchCfg η_out (fun x : ↑Y₀ ↦ σ x) hfin) e =
      patchCfg η_out (fun x : ↑Y₀ ↦ I.transition (G.inducedSubgraph Y₀) σ ⟨e, he⟩ x) hfin := by
  ext x; simp only [I.coe_pointedTransition, patchCfg]
  have he_iff : (G.inducedSubgraph Y₀).o ⟨e, he⟩ = (G.inducedSubgraph Y₀).t ⟨e, he⟩ ↔
      G.o e = G.t e := Subtype.ext_iff
  by_cases hl : G.o e = G.t e
  · rw [I.transition_of_loop _ hl, I.transition_of_loop _ (he_iff.mpr hl)]
  · have hl' := mt he_iff.mp hl; by_cases hxo : x = G.o e
    · subst hxo; rw [I.transition_apply_o _ hl, dite_eq_left he.1, dite_eq_left he.1,
        dite_eq_left he.2]
      exact (I.transition_apply_o σ hl').symm
    · by_cases hxt : x = G.t e
      · subst hxt; rw [I.transition_apply_t _ hl, dite_eq_left he.2, dite_eq_left he.1,
          dite_eq_left he.2]
        exact (I.transition_apply_t σ hl').symm
      · rw [I.transition_apply_of_ne _ hxo hxt]; by_cases hxY : x ∈ Y₀
        · rw [dite_eq_left hxY, dite_eq_left hxY]
          exact (I.transition_apply_of_ne (X := G.inducedSubgraph Y₀) (e := ⟨e, he⟩) σ
            (mt (congrArg Subtype.val) hxo) (mt (congrArg Subtype.val) hxt)).symm
        · rw [dite_eq_right hxY, dite_eq_right hxY]

private noncomputable def liftSubgraphConfigPathEq {G : SymMultigraph.{u, v}}
    {Y₀ : Set G.V} (hfin : Y₀.Finite) (η_out : PointedConfig S base G.V) :
    ∀ {σ₁ σ₂ : (I.configMultigraph (G.inducedSubgraph Y₀)).V},
      (I.configMultigraph (G.inducedSubgraph Y₀)).Path σ₁ σ₂ →
      {p : (I.pointedConfigMultigraph base G).Path
          (patchCfg η_out (fun x : ↑Y₀ ↦ σ₁ x) hfin)
          (patchCfg η_out (fun x : ↑Y₀ ↦ σ₂ x) hfin) //
        ∀ φ ∈ p.edges, G.o φ.2 ∈ Y₀ ∧ G.t φ.2 ∈ Y₀}
  | _, _, .nil => ⟨.nil, fun _ h ↦ by cases h⟩
  | _, _, .cons (σ, ⟨e, he⟩) ho ht q =>
      let ⟨p', hp'⟩ := liftSubgraphConfigPathEq hfin η_out q
      ⟨.cons (patchCfg η_out (fun x : ↑Y₀ ↦ σ x) hfin, e)
        (congrArg (fun τ : (I.configMultigraph (G.inducedSubgraph Y₀)).V ↦
          patchCfg η_out (fun x : ↑Y₀ ↦ τ x) hfin) ho)
        ((patchCfg_transition hfin η_out σ e he).trans
          (congrArg (fun τ : (I.configMultigraph (G.inducedSubgraph Y₀)).V ↦
            patchCfg η_out (fun x : ↑Y₀ ↦ τ x) hfin) ht))
        p',
        fun φ hφ ↦ (List.mem_cons.mp hφ).elim (· ▸ he) (hp' φ)⟩

private lemma pathIntegral_liftSubgraphConfigPathEq_eq {G : SymMultigraph.{u, v}}
    {Y₀ : Set G.V} (hfin : Y₀.Finite) (f : PointedConfig S base G.V → ℝ)
    (η₁ η₂ : PointedConfig S base G.V)
    (hstep_eq : ∀ (σ : (G.inducedSubgraph Y₀).V → S) (e : G.E),
      G.o e ∈ Y₀ ∧ G.t e ∈ Y₀ →
      (formDiff I base G f).edgeComp e (patchCfg η₁ σ hfin) =
        (formDiff I base G f).edgeComp e (patchCfg η₂ σ hfin)) :
    ∀ {σa σb : (G.inducedSubgraph Y₀).V → S}
      (γ : (I.configMultigraph (G.inducedSubgraph Y₀)).Path σa σb),
      pathIntegral (formDiff I base G f) (liftSubgraphConfigPathEq hfin η₁ γ).1 =
        pathIntegral (formDiff I base G f) (liftSubgraphConfigPathEq hfin η₂ γ).1
  | _, _, .nil => rfl
  | _, _, .cons (σ, ⟨e, he⟩) ho ht γ' =>
      let ih := pathIntegral_liftSubgraphConfigPathEq_eq hfin f η₁ η₂ hstep_eq γ'
      have h1 : pathIntegral (formDiff I base G f)
          (liftSubgraphConfigPathEq hfin η₁ (.cons (σ, ⟨e, he⟩) ho ht γ')).1 =
          formDiff I base G f (patchCfg η₁ (fun x : ↑Y₀ ↦ σ x) hfin, e) +
            pathIntegral (formDiff I base G f) (liftSubgraphConfigPathEq hfin η₁ γ').1 :=
        pathIntegral_cons (formDiff I base G f) (patchCfg η₁ (fun x : ↑Y₀ ↦ σ x) hfin, e)
          (congrArg (fun τ : (G.inducedSubgraph Y₀).V → S ↦
            patchCfg η₁ (fun x : ↑Y₀ ↦ τ x) hfin) ho)
          ((patchCfg_transition hfin η₁ σ e he).trans
            (congrArg (fun τ : (G.inducedSubgraph Y₀).V → S ↦
              patchCfg η₁ (fun x : ↑Y₀ ↦ τ x) hfin) ht))
          (liftSubgraphConfigPathEq hfin η₁ γ').1
      have h2 : pathIntegral (formDiff I base G f)
          (liftSubgraphConfigPathEq hfin η₂ (.cons (σ, ⟨e, he⟩) ho ht γ')).1 =
          formDiff I base G f (patchCfg η₂ (fun x : ↑Y₀ ↦ σ x) hfin, e) +
            pathIntegral (formDiff I base G f) (liftSubgraphConfigPathEq hfin η₂ γ').1 :=
        pathIntegral_cons (formDiff I base G f) (patchCfg η₂ (fun x : ↑Y₀ ↦ σ x) hfin, e)
          (congrArg (fun τ : (G.inducedSubgraph Y₀).V → S ↦
            patchCfg η₂ (fun x : ↑Y₀ ↦ τ x) hfin) ho)
          ((patchCfg_transition hfin η₂ σ e he).trans
            (congrArg (fun τ : (G.inducedSubgraph Y₀).V → S ↦
              patchCfg η₂ (fun x : ↑Y₀ ↦ τ x) hfin) ht))
          (liftSubgraphConfigPathEq hfin η₂ γ').1
      h1.trans ((congrArg₂ (· + ·)
        (by simpa [ConfigForm.edgeComp_apply] using hstep_eq σ e he) ih).trans h2.symm)

/-- If `∂_X f` is `R`-uniform and `X` is equivalent to `X'`, then `∂_{X'} (f ∘ castV⁻¹)` is
uniform. -/
theorem exists_rUniformForm_formDiff_castV {hV : X.V = X'.V} (heq : X.IsEquivalent X' hV)
    (hIQ : I.IsIrreduciblyQuantified base) {R : ℕ}
    (f : PointedConfig S base X.V → ℝ) (hf : IsRUniformForm R (formDiff I base X f)) :
    ∃ R' : ℕ,
      IsRUniformForm R' (formDiff I base X' (fun η' ↦ f ((pointedConfigCastV hV).symm η'))) := by
  classical
  obtain ⟨K, K', _, _, hbd⟩ := SymMultigraph.exists_nat_bounds_of_isEquivalent heq
  refine ⟨K' * (K + R), fun e' η₁' η₂' hball' ↦ ?_⟩
  let o₀ : X.V := hV.symm ▸ X'.o e'
  let t₀ : X.V := hV.symm ▸ X'.t e'
  have ho₀_cast : hV ▸ o₀ = X'.o e' := castV_symm hV (X'.o e')
  have ht₀_cast : hV ▸ t₀ = X'.t e' := castV_symm hV (X'.t e')
  have hdist : X.edist o₀ t₀ ≤ K := by
    have hb := (hbd o₀ t₀).1
    rw [ho₀_cast, ht₀_cast] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (X'.edist_o_t_le_one e') (bot_le : (0 : ℕ∞) ≤ K)
      |>.trans (by simp))
  let B₀ : Set X.V := X.ball o₀ K
  have hB₀_conn : X.IsConnectedSubset B₀ := X.ball_isConnectedSubset o₀ K
  have hB₀_fin : B₀.Finite := X.ball_finite heq.1.2 o₀ K
  have ho_B₀ : o₀ ∈ B₀ := X.mem_ball_self o₀ K
  have hball_sub : ∀ z ∈ B₀, ∀ w ∈ X.ball z R, (hV ▸ w) ∈ X'.ball (X'.o e') (K' * (K + R)) := by
    intro z hz w hw
    have hw_X : X.edist o₀ w ≤ ↑(K + R) := by
      have h1 : X.edist o₀ z ≤ K := X.mem_ball.mp hz
      have h2 : X.edist z w ≤ R := X.mem_ball.mp hw
      exact (X.edist_triangle _ _ _).trans (by
        calc X.edist o₀ z + X.edist z w ≤ (K : ℕ∞) + (R : ℕ∞) := add_le_add h1 h2
          _ = ↑(K + R) := by push_cast; rfl)
    have hwb := (hbd o₀ w).2
    rw [ho₀_cast] at hwb
    exact X'.mem_ball.mpr (hwb.trans (by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hw_X (bot_le : (0 : ℕ∞) ≤ K')))
  let Λ := X.inducedSubgraph B₀
  have hfinB₀ : Finite ↥B₀ := hB₀_fin.to_subtype
  have hΛlf : Λ.IsLocallyFinite := (SymMultigraph.isLocallyFinite_def Λ).mpr fun u ↦
    (((SymMultigraph.isLocallyFinite_def X).mp heq.1.2 u.1).preimage
      Subtype.val_injective.injOn).subset fun e he ↦
      Set.mem_preimage.mpr (SymMultigraph.mem_outEdges.mpr
        (congrArg Subtype.val (SymMultigraph.mem_outEdges.mp he)))
  have hΛloc : Λ.IsLocale := (SymMultigraph.isLocale_def Λ).mpr
    ⟨(SymMultigraph.isConnected_inducedSubgraph_iff ⟨o₀, ho_B₀⟩).mpr hB₀_conn, hΛlf⟩
  have hΛfin : Λ.IsFinite :=
    (SymMultigraph.isFinite_iff_finite_V_of_isLocallyFinite hΛlf).mpr hfinB₀
  let _ : Fintype ↥B₀ := @Fintype.ofFinite ↥B₀ hfinB₀
  let _ : Fintype Λ.V := @Fintype.ofFinite Λ.V hfinB₀
  let F := hB₀_fin.toFinset
  let eF : ↥B₀ ≃ ↥F := Equiv.subtypeEquivRight fun _ ↦ hB₀_fin.mem_toFinset.symm
  let η₁ := (pointedConfigCastV (X := X) (X' := X') hV).symm η₁'
  let η₂ := (pointedConfigCastV (X := X) (X' := X') hV).symm η₂'
  let η₁_step := (pointedConfigCastV (X := X) (X' := X') hV).symm
    (I.pointedTransition base X' η₁' e')
  let η₂_step := (pointedConfigCastV (X := X) (X' := X') hV).symm
    (I.pointedTransition base X' η₂' e')
  have hcast_inj : ∀ a b : X.V, (hV ▸ a) = (hV ▸ b) → a = b := castV_inj hV
  have h_u_o : ∀ u : X.V, hV ▸ u = X'.o e' ↔ u = o₀ := fun u ↦ by
    rw [← ho₀_cast]; exact ⟨fun h ↦ hcast_inj _ _ h, fun h ↦ by rw [h]⟩
  have h_u_t : ∀ u : X.V, hV ▸ u = X'.t e' ↔ u = t₀ := fun u ↦ by
    rw [← ht₀_cast]; exact ⟨fun h ↦ hcast_inj _ _ h, fun h ↦ by rw [h]⟩
  have hagree_o : ∀ (τ' : PointedConfig S base X'.V),
      ((pointedConfigCastV (X := X) (X' := X') hV).symm (I.pointedTransition base X' τ' e')) o₀ =
        if X'.o e' = X'.t e' then τ' (X'.o e') else (I.phi (τ' (X'.o e'), τ' (X'.t e'))).1 := by
    intro τ'
    rw [pointedConfigCastV_symm_apply, I.coe_pointedTransition, ho₀_cast]
    by_cases hl : X'.o e' = X'.t e'
    · rw [I.transition_of_loop _ hl, ite_eq_left hl]
    · rw [I.transition_apply_o _ hl, ite_eq_right hl]
  have hagree_t : ∀ (τ' : PointedConfig S base X'.V), o₀ ≠ t₀ →
      ((pointedConfigCastV (X := X) (X' := X') hV).symm (I.pointedTransition base X' τ' e')) t₀ =
        (I.phi (τ' (X'.o e'), τ' (X'.t e'))).2 := by
    intro τ' hne
    have hl : X'.o e' ≠ X'.t e' := fun h ↦
      hne (hcast_inj _ _ (ho₀_cast.trans (h.trans ht₀_cast.symm)))
    rw [pointedConfigCastV_symm_apply, I.coe_pointedTransition, ht₀_cast, I.transition_apply_t _ hl]
  have hagree_ne : ∀ (τ' : PointedConfig S base X'.V) (u : X.V), u ≠ o₀ → u ≠ t₀ →
      ((pointedConfigCastV (X := X) (X' := X') hV).symm (I.pointedTransition base X' τ' e')) u =
        ((pointedConfigCastV (X := X) (X' := X') hV).symm τ') u := by
    intro τ' u huo hut
    rw [pointedConfigCastV_symm_apply, pointedConfigCastV_symm_apply, I.coe_pointedTransition,
      I.transition_apply_of_ne _ (mt (h_u_o u).mp huo) (mt (h_u_t u).mp hut)]
  have hsame_out : ∀ {a : X.V}, a ∉ B₀ → η₁_step a = η₁ a ∧ η₂_step a = η₂ a := by
    intro a ha
    have hno : hV ▸ a ≠ X'.o e' := fun h ↦ ha <| by
      have hao : a = o₀ := hcast_inj a o₀ (h.trans ho₀_cast.symm)
      rwa [hao]
    have hnt : hV ▸ a ≠ X'.t e' := fun h ↦ ha <| by
      have hat : a = t₀ := hcast_inj a t₀ (h.trans ht₀_cast.symm)
      rwa [hat]
    exact ⟨I.transition_apply_of_ne η₁' hno hnt, I.transition_apply_of_ne η₂' hno hnt⟩
  let σ₀ : Λ.V → S := fun u ↦ η₁ u.1
  let σ₁ : Λ.V → S := fun u ↦ η₁_step u.1
  have heval_eq : conservedEvalFin I base σ₀ = conservedEvalFin I base σ₁ := by
    have h1 := conservedEvalOn_coe_finset I F η₁
    have h2 := conservedEvalOn_coe_finset I F η₁_step
    rw [hB₀_fin.coe_toFinset] at h1 h2
    have heon : conservedEvalOn I B₀ η₁ = conservedEvalOn I B₀ η₁_step :=
      LinearMap.ext fun ξ ↦ by
        rw [conservedEvalOn_apply, conservedEvalOn_apply]
        have hsum_cast : ∀ (τ' : PointedConfig S base X'.V),
            conservedSum base X.V ξ ((pointedConfigCastV (X := X) (X' := X') hV).symm τ') =
              conservedSum base X'.V ξ τ' := fun τ' ↦ by
          rw [conservedSum_def, conservedSum_def]
          refine Finset.sum_nbij' (fun x ↦ hV ▸ x) (fun x' ↦ hV.symm ▸ x')
            (fun x hx ↦ mem_support.mpr (by simpa [mem_support] using hx))
            (fun x' hx' ↦ mem_support.mpr (by simpa [mem_support, castV_symm] using hx'))
            (fun x _ ↦ symm_castV hV x) (fun x' _ ↦ castV_symm hV x')
            (fun x _ ↦ rfl)
        have hglobal : conservedSum base X.V ξ η₁_step = conservedSum base X.V ξ η₁ := by
          rw [hsum_cast (I.pointedTransition base X' η₁' e'), hsum_cast η₁',
            conservedSum_pointedTransition base X' ξ η₁' e']
        have hsplit (τ : PointedConfig S base X.V) :
            conservedSum base X.V ξ τ =
              conservedSumOn base B₀ ξ τ + conservedSumOn base (Set.univ \ B₀) ξ τ := by
          let _ : DecidablePred (· ∈ B₀) := Classical.decPred _
          rw [conservedSum_def, conservedSumOn_eq_sum, conservedSumOn_eq_sum]
          have hd : Disjoint (τ.support.filter (· ∈ B₀)) (τ.support.filter (· ∈ Set.univ \ B₀)) :=
            Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
              (Finset.mem_filter.mp hx₂).2.2 (Finset.mem_filter.mp hx₁).2
          have hu : τ.support.filter (· ∈ B₀) ∪ τ.support.filter (· ∈ Set.univ \ B₀) =
              τ.support := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Set.mem_sdiff, Set.mem_univ,
              true_and]; tauto
          rw [← Finset.sum_union hd, hu]
        have hout_sum : conservedSumOn base (Set.univ \ B₀) ξ η₁_step =
            conservedSumOn base (Set.univ \ B₀) ξ η₁ := by
          let _ : DecidablePred (· ∈ Set.univ \ B₀) := Classical.decPred _
          rw [conservedSumOn_eq_sum, conservedSumOn_eq_sum]
          have hsupp : η₁_step.support.filter (· ∈ Set.univ \ B₀) =
              η₁.support.filter (· ∈ Set.univ \ B₀) := by
            ext x; simp only [Finset.mem_filter, Set.mem_sdiff, Set.mem_univ, true_and, mem_support]
            constructor
            · rintro ⟨hx, hxB⟩; exact ⟨(hsame_out hxB).1 ▸ hx, hxB⟩
            · rintro ⟨hx, hxB⟩; exact ⟨(hsame_out hxB).1.symm ▸ hx, hxB⟩
          rw [hsupp]
          exact Finset.sum_congr rfl fun x hx ↦
            congrArg ξ.1 (hsame_out (Finset.mem_filter.mp hx).2.2).1
        rw [hsplit _, hsplit _, hout_sum] at hglobal
        linarith
    have hcomp₁ := conservedEvalFin_comp_equiv I base eF (PointedConfig.projFinset F η₁)
    have hcomp₂ := conservedEvalFin_comp_equiv I base eF (PointedConfig.projFinset F η₁_step)
    have hσ₀ : ((PointedConfig.projFinset F η₁) ∘ eF) = σ₀ := rfl
    have hσ₁ : ((PointedConfig.projFinset F η₁_step) ∘ eF) = σ₁ := rfl
    rw [hσ₀] at hcomp₁; rw [hσ₁] at hcomp₂
    exact hcomp₁.trans (h1.symm.trans (heon.trans (h2.trans hcomp₂.symm)))
  obtain ⟨q⟩ := hIQ.exists_path Λ hΛloc hΛfin σ₀ σ₁ heval_eq
  let τA₁ := patchCfg η₁ σ₀ hB₀_fin
  let τB₁ := patchCfg η₁ σ₁ hB₀_fin
  let τA₂ := patchCfg η₂ σ₀ hB₀_fin
  let τB₂ := patchCfg η₂ σ₁ hB₀_fin
  have hτA₁ : τA₁ = η₁ := PointedConfig.ext fun x ↦ by
    by_cases hx : x ∈ B₀ <;> simp [τA₁, patchCfg, σ₀]
  have hτB₁ : τB₁ = η₁_step := PointedConfig.ext fun x ↦ by
    by_cases hx : x ∈ B₀
    · simp [τB₁, patchCfg, hx, σ₁]
    · simp only [τB₁, patchCfg, dite_eq_right hx]; exact (hsame_out hx).1.symm
  have hτA₂ : τA₂ = η₂ := PointedConfig.ext fun x ↦ by
    by_cases hx : x ∈ B₀
    · simp only [τA₂, patchCfg, dite_eq_left hx, σ₀, η₁, η₂, pointedConfigCastV_symm_apply]
      exact hball' (hV ▸ x) (hball_sub x hx x (X.mem_ball_self x R))
    · simp [τA₂, patchCfg, hx]
  have hτB₂ : τB₂ = η₂_step := PointedConfig.ext fun x ↦ by
    by_cases hx : x ∈ B₀
    · simp only [τB₂, patchCfg, dite_eq_left hx, σ₁]
      have ho_eq : η₁' (X'.o e') = η₂' (X'.o e') := by
        have h := hball' (hV ▸ o₀) (hball_sub o₀ ho_B₀ o₀ (X.mem_ball_self o₀ R))
        rwa [ho₀_cast] at h
      have ht_eq : η₁' (X'.t e') = η₂' (X'.t e') := by
        have h := hball' (hV ▸ t₀) (hball_sub t₀ (X.mem_ball.mpr hdist) t₀ (X.mem_ball_self t₀ R))
        rwa [ht₀_cast] at h
      have hx_eq : η₁ x = η₂ x := hball' (hV ▸ x) (hball_sub x hx x (X.mem_ball_self x R))
      change η₁_step x = η₂_step x
      by_cases hxo : x = o₀
      · subst hxo; rw [hagree_o η₁', hagree_o η₂', ho_eq, ht_eq]
      · by_cases hxt : x = t₀
        · subst hxt
          have hne : o₀ ≠ t₀ := Ne.symm hxo
          rw [hagree_t η₁' hne, hagree_t η₂' hne, ho_eq, ht_eq]
        · rw [hagree_ne η₁' x hxo hxt, hagree_ne η₂' x hxo hxt]
          simpa [η₁, η₂] using hx_eq
    · simp only [τB₂, patchCfg, dite_eq_right hx]; exact (hsame_out hx).2.symm
  have hind : pathIntegral (formDiff I base X f) (liftSubgraphConfigPathEq hB₀_fin η₁ q).1 =
      pathIntegral (formDiff I base X f) (liftSubgraphConfigPathEq hB₀_fin η₂ q).1 :=
    pathIntegral_liftSubgraphConfigPathEq_eq hB₀_fin f η₁ η₂ (fun σ e he ↦ by
      refine hf e _ _ fun w hw ↦ ?_
      by_cases hwB : w ∈ B₀
      · simp [patchCfg, hwB]
      · simp only [patchCfg, dite_eq_right hwB, η₁, η₂, pointedConfigCastV_symm_apply]
        exact hball' (hV ▸ w) (hball_sub (X.o e) he.1 w hw)) q
  have hpath1 : pathIntegral (formDiff I base X f)
      (liftSubgraphConfigPathEq hB₀_fin η₁ q).1 = f τB₁ - f τA₁ :=
    pathIntegral_formDiff f _
  have hpath2 : pathIntegral (formDiff I base X f)
      (liftSubgraphConfigPathEq hB₀_fin η₂ q).1 = f τB₂ - f τA₂ :=
    pathIntegral_formDiff f _
  have heq_sub : f τB₁ - f τA₁ = f τB₂ - f τA₂ := hpath1.symm.trans (hind.trans hpath2)
  rw [hτA₁, hτB₁, hτA₂, hτB₂] at heq_sub
  simpa [formDiff_edgeComp, edgeDiff_apply, η₁, η₂, η₁_step, η₂_step] using heq_sub

/-- Canonical `ℝ`-linear isomorphism `Z¹_unif(S^X) ≃ₗ[ℝ] Z¹_unif(S^X')` for equivalent
locales. -/
noncomputable def closedUniformFormEquivOfIsEquivalent {hV : X.V = X'.V}
    (heq : X.IsEquivalent X' hV) (hIQ : I.IsIrreduciblyQuantified base) :
    ClosedUniformForm I base X ≃ₗ[ℝ] ClosedUniformForm I base X' := by
  classical
  let toF : ClosedUniformForm I base X → ClosedUniformForm I base X' := fun ω ↦
    let f := (isClosedForm_iff_exact.mp ω.2.2).choose
    have hf : formDiff I base X f = ω.1 := (isClosedForm_iff_exact.mp ω.2.2).choose_spec
    have hRunif : IsRUniformForm ω.2.1.choose (formDiff I base X f) := by
      rw [hf]; exact ω.2.1.choose_spec
    ⟨formDiff I base X' (fun η' ↦ f ((pointedConfigCastV hV).symm η')),
      mem_uniformForm.mpr
        ⟨_, (exists_rUniformForm_formDiff_castV heq hIQ f hRunif).choose_spec⟩,
      formDiff_mem_closedForm _⟩
  let invF : ClosedUniformForm I base X' → ClosedUniformForm I base X := fun ω' ↦
    let f' := (isClosedForm_iff_exact.mp ω'.2.2).choose
    have hf' : formDiff I base X' f' = ω'.1 := (isClosedForm_iff_exact.mp ω'.2.2).choose_spec
    have hRunif' : IsRUniformForm ω'.2.1.choose (formDiff I base X' f') := by
      rw [hf']; exact ω'.2.1.choose_spec
    have hfun_eq : (fun η ↦ f' (pointedConfigCastV hV η)) =
        (fun η ↦ f' ((pointedConfigCastV hV.symm).symm η)) := funext fun η ↦
      congrArg f' (PointedConfig.ext fun x ↦ by simp [pointedConfigCastV])
    let hEx := exists_rUniformForm_formDiff_castV (SymMultigraph.isEquivalent_symm heq) hIQ f'
      hRunif'
    ⟨formDiff I base X (fun η ↦ f' (pointedConfigCastV hV η)),
      mem_uniformForm.mpr ⟨hEx.choose, by simpa only [← hfun_eq] using hEx.choose_spec⟩,
      formDiff_mem_closedForm _⟩
  have hwell : ∀ (f₁ f₂ : PointedConfig S base X.V → ℝ),
      formDiff I base X f₁ = formDiff I base X f₂ →
      formDiff I base X' (fun η' ↦ f₁ ((pointedConfigCastV hV).symm η')) =
      formDiff I base X' (fun η' ↦ f₂ ((pointedConfigCastV hV).symm η')) := by
    intro f₁ f₂ heqf
    have hdiff0 : formDiff I base X (f₁ - f₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heqf
    have hfac := (formDiff_eq_zero_iff_of_isLocale heq.1 hIQ (f₁ - f₂)).mp hdiff0
    rw [← sub_eq_zero, ← map_sub]
    exact (formDiff_eq_zero_iff_of_isLocale heq.2.1 hIQ _).mpr fun η₁' η₂' hev' ↦
      hfac _ _ (by rw [conservedEval_pointedConfigCastV_symm hV η₁',
        conservedEval_pointedConfigCastV_symm hV η₂', hev'])
  have hwell' : ∀ (g₁ g₂ : PointedConfig S base X'.V → ℝ),
      formDiff I base X' g₁ = formDiff I base X' g₂ →
      formDiff I base X (fun η ↦ g₁ (pointedConfigCastV hV η)) =
      formDiff I base X (fun η ↦ g₂ (pointedConfigCastV hV η)) := by
    intro g₁ g₂ heqg
    have hdiff0 : formDiff I base X' (g₁ - g₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heqg
    have hfac := (formDiff_eq_zero_iff_of_isLocale heq.2.1 hIQ (g₁ - g₂)).mp hdiff0
    rw [← sub_eq_zero, ← map_sub]
    exact (formDiff_eq_zero_iff_of_isLocale heq.1 hIQ _).mpr fun η₁ η₂ hev ↦
      hfac _ _ (by rw [conservedEval_pointedConfigCastV hV η₁,
        conservedEval_pointedConfigCastV hV η₂, hev])
  refine
    { toFun := toF
      invFun := invF
      map_add' ω₁ ω₂ := Subtype.ext <| by
        let f₁ := (isClosedForm_iff_exact.mp ω₁.2.2).choose
        let f₂ := (isClosedForm_iff_exact.mp ω₂.2.2).choose
        let f₁₂ := (isClosedForm_iff_exact.mp (ω₁ + ω₂).2.2).choose
        have hf₁ : formDiff I base X f₁ = ω₁.1 := (isClosedForm_iff_exact.mp ω₁.2.2).choose_spec
        have hf₂ : formDiff I base X f₂ = ω₂.1 := (isClosedForm_iff_exact.mp ω₂.2.2).choose_spec
        have hf₁₂ : formDiff I base X f₁₂ = (ω₁ + ω₂).1 :=
          (isClosedForm_iff_exact.mp (ω₁ + ω₂).2.2).choose_spec
        have hsum := hwell f₁₂ (f₁ + f₂) (by rw [hf₁₂, map_add, hf₁, hf₂]; rfl)
        change formDiff I base X' (fun η' ↦ f₁₂ ((pointedConfigCastV hV).symm η')) =
          formDiff I base X' (fun η' ↦ f₁ ((pointedConfigCastV hV).symm η')) +
          formDiff I base X' (fun η' ↦ f₂ ((pointedConfigCastV hV).symm η'))
        rw [hsum, ← map_add]; rfl
      map_smul' r ω := Subtype.ext <| by
        let f := (isClosedForm_iff_exact.mp ω.2.2).choose
        let f' := (isClosedForm_iff_exact.mp (r • ω).2.2).choose
        have hf : formDiff I base X f = ω.1 := (isClosedForm_iff_exact.mp ω.2.2).choose_spec
        have hf' : formDiff I base X f' = (r • ω).1 :=
          (isClosedForm_iff_exact.mp (r • ω).2.2).choose_spec
        have hsm := hwell f' (r • f) (by rw [hf', map_smul, hf]; rfl)
        change formDiff I base X' (fun η' ↦ f' ((pointedConfigCastV hV).symm η')) =
          r • formDiff I base X' (fun η' ↦ f ((pointedConfigCastV hV).symm η'))
        rw [hsm, ← map_smul]; rfl
      left_inv ω := Subtype.ext <| by
        let f := (isClosedForm_iff_exact.mp ω.2.2).choose
        have hf : formDiff I base X f = ω.1 := (isClosedForm_iff_exact.mp ω.2.2).choose_spec
        let ω' := toF ω
        let f' := (isClosedForm_iff_exact.mp ω'.2.2).choose
        have hf' : formDiff I base X' f' = ω'.1 := (isClosedForm_iff_exact.mp ω'.2.2).choose_spec
        have h1 : formDiff I base X' f' =
            formDiff I base X' (fun η' ↦ f ((pointedConfigCastV hV).symm η')) := hf'
        have h2 := hwell' f' (fun η' ↦ f ((pointedConfigCastV hV).symm η')) h1
        change formDiff I base X (fun η ↦ f' (pointedConfigCastV hV η)) = ω.1
        rw [h2, ← hf]
        congr 1; ext η; simp
      right_inv ω' := Subtype.ext <| by
        let f' := (isClosedForm_iff_exact.mp ω'.2.2).choose
        have hf' : formDiff I base X' f' = ω'.1 := (isClosedForm_iff_exact.mp ω'.2.2).choose_spec
        let ω := invF ω'
        let f := (isClosedForm_iff_exact.mp ω.2.2).choose
        have hf : formDiff I base X f = ω.1 := (isClosedForm_iff_exact.mp ω.2.2).choose_spec
        have h1 : formDiff I base X f = formDiff I base X (fun η ↦ f' (pointedConfigCastV hV η)) :=
          hf
        have h2 := hwell f (fun η ↦ f' (pointedConfigCastV hV η)) h1
        change formDiff I base X' (fun η' ↦ f ((pointedConfigCastV hV).symm η')) = ω'.1
        rw [h2, ← hf']
        congr 1; ext η'; simp }

/-- Compatibility of `closedUniformFormEquivOfIsEquivalent` and `uniformFnEquivOfIsEquivalent`
with `uniformDiff`. -/
theorem closedUniformFormEquivOfIsEquivalent_uniformDiff {hV : X.V = X'.V}
    (heq : X.IsEquivalent X' hV) (hIQ : I.IsIrreduciblyQuantified base)
    (f : UniformFn base X) :
    closedUniformFormEquivOfIsEquivalent heq hIQ (uniformDiff I base X f) =
      uniformDiff I base X' (uniformFnEquivOfIsEquivalent heq f) := by
  classical
  apply Subtype.ext
  let ω₀ := uniformDiff I base X f
  let f₀ := (isClosedForm_iff_exact.mp ω₀.2.2).choose
  have hf₀ : formDiff I base X f₀ = ω₀.1 := (isClosedForm_iff_exact.mp ω₀.2.2).choose_spec
  have hdiff0 : formDiff I base X (f₀ - f.1) = 0 := by rw [map_sub, sub_eq_zero]; exact hf₀
  have hfac := (formDiff_eq_zero_iff_of_isLocale heq.1 hIQ _).mp hdiff0
  have hLHS : ((closedUniformFormEquivOfIsEquivalent heq hIQ (uniformDiff I base X f) :
      ClosedUniformForm I base X') : ConfigForm I base X') =
      formDiff I base X' (fun η' ↦ f₀ ((pointedConfigCastV hV).symm η')) := rfl
  rw [hLHS]
  change formDiff I base X' (fun η' ↦ f₀ ((pointedConfigCastV hV).symm η')) =
    formDiff I base X' (fun η' ↦ f.1 ((pointedConfigCastV hV).symm η'))
  rw [← sub_eq_zero, ← map_sub]
  refine (formDiff_eq_zero_iff_of_isLocale heq.2.1 hIQ _).mpr fun η₁' η₂' hev' ↦
    hfac _ _ (by rw [conservedEval_pointedConfigCastV_symm hV η₁',
      conservedEval_pointedConfigCastV_symm hV η₂', hev'])

/-- Compatibility of `closedUniformFormEquivOfIsEquivalent` and
`uniformFnZeroEquivOfIsEquivalent` with `uniformDiffZero`. -/
theorem closedUniformFormEquivOfIsEquivalent_uniformDiffZero {hV : X.V = X'.V}
    (heq : X.IsEquivalent X' hV) (hIQ : I.IsIrreduciblyQuantified base)
    (f : UniformFnZero base X) :
    closedUniformFormEquivOfIsEquivalent heq hIQ (uniformDiffZero I base X f) =
      uniformDiffZero I base X' (uniformFnZeroEquivOfIsEquivalent heq f) :=
  closedUniformFormEquivOfIsEquivalent_uniformDiff heq hIQ ⟨f.1, f.2.1⟩

end Equivalence

section Surjectivity
variable {S : Type uS} {I : Interaction S} {base : S}
  {G : Type w} [CommGroup G] [Group.FG G]

/-- For every crystal lattice `L` and irreducibly quantified interaction `(S, φ)` (assuming
`(S, φ)` is simple if `L.dim = 1`), the restricted differential
`∂_X : C_unif(S^X) →ₗ[ℝ] Z¹_unif(S^X)` is surjective. -/
theorem surjective_uniformDiff (L : CrystalLattice.{u, v, w} G)
    (hIQ : I.IsIrreduciblyQuantified base) (hsimp : L.dim = 1 → I.IsSimple base) :
    Function.Surjective (uniformDiff I base L.toSymMultigraph) := by
  classical
  obtain ⟨S⟩ := nonempty_freePartSplitting G
  obtain ⟨L', hV, _, hdim', hEE', heq⟩ := L.exists_essentiallyEuclidean_equivalent S
  let _ : Group.FG S.freeSubgrp := inferInstance
  have hsurj' : Function.Surjective (uniformDiff I base L'.toSymMultigraph) :=
    surjective_uniformDiff_of_isEssentiallyEuclidean hEE' hIQ
      (fun hd' ↦ hsimp (hdim'.symm.trans hd'))
  intro ω
  obtain ⟨f', hf'⟩ := hsurj' (closedUniformFormEquivOfIsEquivalent heq hIQ ω)
  refine ⟨(uniformFnEquivOfIsEquivalent heq).symm f', ?_⟩
  apply (closedUniformFormEquivOfIsEquivalent heq hIQ).injective
  rw [closedUniformFormEquivOfIsEquivalent_uniformDiff heq hIQ, LinearEquiv.apply_symm_apply, hf']

end Surjectivity
end Papers.arxiv_2208_14917
