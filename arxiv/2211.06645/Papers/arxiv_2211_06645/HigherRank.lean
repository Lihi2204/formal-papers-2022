module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Zohrabi, Pasha Zusmanovich, "A
   δ-first Whitehead Lemma", arXiv:2211.06645, https://arxiv.org/abs/2211.06645, DOI:
   https://doi.org/10.1016/j.jalgebra.2020.12.040. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Module
public import PaperLib.Algebra.Lie.DeltaDerivation.GradedModule
public import PaperLib.Algebra.Lie.RankOne
public import PaperLib.Algebra.Lie.SemisimpleProduct
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.Algebra.Lie.Weights.IsSimple

/-!
# $\delta$-Derivations of Simple Lie Algebras Other Than $\mathfrak{sl}_2$

This module formalizes Section 4 (Lemma 10) of Arezoo Zohrabi and Pasha Zusmanovich,
*A $\delta$-first Whitehead Lemma* (`arXiv:2211.06645`), under standard Lean axioms:

Let $K$ be an algebraically closed field of characteristic zero, let $\mathfrak{g}$ be a
finite-dimensional simple Lie algebra over $K$ not isomorphic to $\mathfrak{sl}_2(K)$, and let
$V$ be a finite-dimensional irreducible $\mathfrak{g}$-module. If $D : \mathfrak{g} \to V$ is a
nonzero $\delta$-derivation with $\delta \neq 1$, then:

1. $\delta = \frac{1}{2}$,
2. $V$ is isomorphic as a $\mathfrak{g}$-module to the adjoint module $\mathfrak{g}$, and
3. $D$ is a nonzero scalar multiple of any $\mathfrak{g}$-module isomorphism
   $\mathfrak{g} \simeq V$.

The proof chooses a splitting Cartan subalgebra $\mathfrak{h} \subseteq \mathfrak{g}$ (which has
dimension at least $2$ since $\mathfrak{g} \not\simeq \mathfrak{sl}_2(K)$), decomposes
$\mathfrak{g}$ and $V$ into weight spaces with respect to $\mathfrak{h}$, reduces to a
homogeneous $\delta$-derivation of weight $\gamma$, rules out $\gamma \neq 0$ (both when
$\gamma$ is not a root and when $\gamma$ is a root) using higher-rank root-sum decompositions, and
analyzes the zero-weight case $\gamma = 0$ via root-separation on $\mathfrak{h}$ and Schur's
lemma.

## Main declarations

* `Papers.arxiv_2211_06645.simple_not_sl2_delta_classification`: if $\delta \neq 1$ and
  $D \neq 0$ is a $\delta$-derivation from $\mathfrak{g} \not\simeq \mathfrak{sl}_2(K)$ into a
  finite-dimensional irreducible $\mathfrak{g}$-module $V$, then $\delta = 2^{-1}$,
  $\mathfrak{g} \simeq V$ as $\mathfrak{g}$-modules, and $D = c \cdot e$ for some $c \neq 0$.
* `Papers.arxiv_2211_06645.simple_not_sl2_deltaDerivationSubmodule_eq_bot_of_ne`: for
  $\delta \neq 1$ and $\delta \neq 2^{-1}$, $\mathrm{Der}_\delta(\mathfrak{g}, V) = 0$.
* `Papers.arxiv_2211_06645.simple_not_sl2_half_finrank_eq_one`: when $V \simeq \mathfrak{g}$,
  $\dim_K \mathrm{Der}_{1/2}(\mathfrak{g}, V) = 1$.
* `Papers.arxiv_2211_06645.simple_not_sl2_half_eq_bot_of_isEmpty_equiv`: when
  $V \not\simeq \mathfrak{g}$, $\mathrm{Der}_{1/2}(\mathfrak{g}, V) = 0$.
-/

public section

namespace Papers.arxiv_2211_06645

open LieAlgebra LieAlgebra.IsKilling LieModule Module
open scoped DirectSum

/-! ### 1. Weight-space grading and Cartan/root helpers -/

section GradingSetup

variable {K g V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] [IsSimple K g]
  [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V] [FiniteDimensional K V]

private abbrev rootGrad (H : LieSubalgebra K g) [H.IsCartanSubalgebra] :
    (H → K) → Submodule K g :=
  fun χ ↦ (genWeightSpace g χ).toSubmodule

private abbrev modGrad (H : LieSubalgebra K g) [H.IsCartanSubalgebra] :
    (H → K) → Submodule K V :=
  fun χ ↦ (genWeightSpace V χ).toSubmodule

@[instance_reducible]
private noncomputable def instDecRootGrad (H : LieSubalgebra K g) [H.IsCartanSubalgebra]
    [DecidableEq (H → K)] : DirectSum.Decomposition (rootGrad (K := K) (g := g) H) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H g))
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr
      (iSup_genWeightSpace_eq_top K H g))).chooseDecomposition

@[instance_reducible]
private noncomputable def instDecModGrad (H : LieSubalgebra K g) [H.IsCartanSubalgebra]
    [DecidableEq (H → K)] : DirectSum.Decomposition (modGrad (K := K) (g := g) (V := V) H) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H V))
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr
      (iSup_genWeightSpace_eq_top K H V))).chooseDecomposition

@[instance_reducible]
private noncomputable def instGradedLieAlg (H : LieSubalgebra K g) [H.IsCartanSubalgebra]
    [DecidableEq (H → K)] :
    let _ : DirectSum.Decomposition (rootGrad (K := K) (g := g) H) := instDecRootGrad H
    GradedLieAlgebra (rootGrad (K := K) (g := g) H) :=
  let _ : DirectSum.Decomposition (rootGrad (K := K) (g := g) H) := instDecRootGrad H
  { bracket_mem := fun {χ₁ χ₂ _ _} hx hy ↦
      mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K g H g χ₁ χ₂ hx hy }

private theorem instGradedLieMod (H : LieSubalgebra K g) [H.IsCartanSubalgebra]
    [DecidableEq (H → K)] :
    let _ : DirectSum.Decomposition (rootGrad (K := K) (g := g) H) := instDecRootGrad H
    let _ : GradedLieAlgebra (rootGrad (K := K) (g := g) H) := instGradedLieAlg H
    let _ : DirectSum.Decomposition (modGrad (K := K) (g := g) (V := V) H) := instDecModGrad H
    GradedLieModule (rootGrad (K := K) (g := g) H) (modGrad (K := K) (g := g) (V := V) H) :=
  let _ : DirectSum.Decomposition (rootGrad (K := K) (g := g) H) := instDecRootGrad H
  let _ : GradedLieAlgebra (rootGrad (K := K) (g := g) H) := instGradedLieAlg H
  let _ : DirectSum.Decomposition (modGrad (K := K) (g := g) (V := V) H) := instDecModGrad H
  { bracket_mem := fun {χ₁ χ₂ _ _} hx hv ↦
      mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K g H V χ₁ χ₂ hx hv }

private lemma cartan_bracket_of_mem_modGrad {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    {χ : H → K} {v : V} (hv : v ∈ modGrad (K := K) (g := g) (V := V) H χ) (h : H) :
    ⁅(h : g), v⁆ = χ h • v :=
  TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hv h

omit [IsAlgClosed K] [CharZero K] [IsSimple K g] in
private lemma cartan_mem_rootGrad_zero {H : LieSubalgebra K g} [H.IsCartanSubalgebra] (h : H) :
    (h : g) ∈ rootGrad (K := K) (g := g) H 0 := by
  change (h : g) ∈ rootSpace H 0
  rw [rootSpace_zero_eq K g H, LieSubalgebra.mem_toLieSubmodule]
  exact h.2

omit [IsAlgClosed K] [CharZero K] [IsSimple K g] in
private lemma exists_cartan_eval_ne_zero {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    (α : H.root) : ∃ h : H, (α : Weight K H g) h ≠ 0 :=
  Function.ne_iff.mp (H.isNonZero_coe_root α)

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K g] [IsSimple K g] in
private lemma exists_cartan_sep_of_not_smul {H : LieSubalgebra K g}
    {α γ : Dual K H} (hα : α ≠ 0) (hnotsmul : ∀ c : K, γ ≠ c • α) :
    ∃ h : H, γ h = 0 ∧ α h ≠ 0 := by
  by_contra h
  push Not at h
  have hker : LinearMap.ker γ ≤ LinearMap.ker α := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    exact h x (LinearMap.mem_ker.mp hx)
  obtain ⟨y, hy⟩ : ∃ y : H, α y ≠ 0 := by
    by_contra hy0
    push Not at hy0
    exact hα (LinearMap.ext hy0)
  have hγy : γ y ≠ 0 := fun h0 ↦ hy (LinearMap.mem_ker.mp (hker h0))
  refine hnotsmul (γ y / α y) (LinearMap.ext fun x ↦ ?_)
  have hdiff : x - (γ x / γ y) • y ∈ LinearMap.ker γ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hγy, sub_self]
  have hαdiff := LinearMap.mem_ker.mp (hker hdiff)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hαdiff
  rw [LinearMap.smul_apply, smul_eq_mul, hαdiff]
  field_simp

omit [CharZero K] [IsSimple K g] [LieRingModule g V] [LieModule K g V] [FiniteDimensional K V] in
private lemma eq_zero_of_forall_rootSpace_and_cartan {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    {E : g →ₗ[K] V}
    (hH : ∀ h : H, E (h : g) = 0)
    (hR : ∀ (α : H.root) {x : g}, x ∈ rootSpace H α.1 → E x = 0) :
    E = 0 := by
  refine LinearMap.ker_eq_top.mp (top_le_iff.mp ?_)
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' K H g)]
  refine iSup_le fun χ x hx ↦ ?_
  rw [LieSubmodule.mem_toSubmodule] at hx
  rw [LinearMap.mem_ker]
  by_cases hχ : χ.IsZero
  · have hxH : x ∈ H.toSubmodule := by
      have hsub := TauCeti.toSubmodule_rootSpace_eq_of_isZero (K := K) (L := g) (H := H) hχ
      exact (SetLike.ext_iff.mp hsub x).mp hx
    exact hH ⟨x, hxH⟩
  · let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
    exact hR α hx

private lemma coroot_eq_lie_of_root {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    (α : H.root) :
    ∃ (e f : g), e ∈ rootSpace H α.1 ∧ f ∈ rootSpace H (-α.1) ∧
      ((rootSystem H).coroot α : g) = ⁅e, f⁆ := by
  obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root α)
  obtain rfl := t.h_eq_coroot (H.isNonZero_coe_root α) he hf
  exact ⟨e, f, he, hf, t.lie_e_f.symm⟩

omit [LieModule K g V] [FiniteDimensional K V] in
private lemma eq_zero_on_cartan_of_forall_rootSpace_eq_zero {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] {δ : K} {E : g →ₗ[K] V} (hE : IsDeltaDerivation δ E)
    (hR : ∀ (α : H.root) {x : g}, x ∈ rootSpace H α.1 → E x = 0) (h : H) :
    E (h : g) = 0 := by
  have hmem : h ∈ Submodule.span K (Set.range (rootSystem H).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]
    trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, rfl⟩ := hy
    obtain ⟨e, f, he, hf, hcor⟩ := coroot_eq_lie_of_root α
    have hneg : (-α : H.root).1 = -α.1 := val_neg_root
    have hf' : f ∈ rootSpace H (-α : H.root).1 := hneg ▸ hf
    rw [hcor, hE e f, hR α he, hR (-α) hf', lie_zero, lie_zero, sub_self, smul_zero]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [hy]

private lemma decompose_bracket_cartan {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    [DecidableEq (H → K)] (h : H) (v : V) (μ : H → K) :
    let _ : DirectSum.Decomposition (modGrad (K := K) (g := g) (V := V) H) := instDecModGrad H
    (DirectSum.decompose (modGrad (K := K) (g := g) (V := V) H) ⁅(h : g), v⁆ μ : V) =
      ⁅(h : g), (DirectSum.decompose (modGrad (K := K) (g := g) (V := V) H) v μ : V)⁆ := by
  let _ : DirectSum.Decomposition (modGrad (K := K) (g := g) (V := V) H) := instDecModGrad H
  induction v using DirectSum.Decomposition.inductionOn (modGrad (K := K) (g := g) (V := V) H) with
  | zero => simp
  | homogeneous w =>
    rename_i ν
    have hmem : ⁅(h : g), (w : V)⁆ ∈ modGrad (K := K) (g := g) (V := V) H ν := by
      rw [cartan_bracket_of_mem_modGrad w.2 h]
      exact (modGrad (K := K) (g := g) (V := V) H ν).smul_mem _ w.2
    dsimp only
    by_cases hν : ν = μ
    · subst hν
      rw [DirectSum.decompose_of_mem_same (modGrad (K := K) (g := g) (V := V) H) hmem,
        DirectSum.decompose_of_mem_same (modGrad (K := K) (g := g) (V := V) H) w.2]
    · rw [DirectSum.decompose_of_mem_ne (modGrad (K := K) (g := g) (V := V) H) hmem hν,
        DirectSum.decompose_of_mem_ne (modGrad (K := K) (g := g) (V := V) H) w.2 hν, lie_zero]
  | add v₁ v₂ ih₁ ih₂ =>
    simp only [lie_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂]

private lemma exists_cartan_formula_of_weight {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    {δ : K} (hδ0 : δ ≠ 0) {E : g →ₗ[K] V} (hE : IsDeltaDerivation δ E)
    {γ : H → K} (hγ : γ ≠ 0)
    (hEw : ∀ β : H → K, ∀ x ∈ rootGrad (K := K) (g := g) H β,
      E x ∈ modGrad (K := K) (g := g) (V := V) H (β - γ)) :
    ∃ w ∈ modGrad (K := K) (g := g) (V := V) H (-γ),
      (∀ h : H, E (h : g) = -(γ h) • w) ∧
      (∀ (h : H) (α : H.root) {x : g}, x ∈ rootSpace H α.1 →
        ((1 - δ) * α.1 h + δ * γ h) • E x = (δ * γ h) • ⁅x, w⁆) := by
  classical
  let _ : DirectSum.Decomposition (modGrad (K := K) (g := g) (V := V) H) := instDecModGrad H
  let EH : H →ₗ[K] V := E.comp H.incl.toLinearMap
  have hEH : IsDeltaDerivation δ EH := fun h₁ h₂ ↦ hE (h₁ : g) (h₂ : g)
  have hspan : ⨆ χ : H → K, (weightSpace V χ).toSubmodule = ⊤ := by
    simp_rw [← TauCeti.genWeightSpace_eq_weightSpace]
    exact LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top K H V)
  obtain ⟨φ, v, hv⟩ := hEH.exists_add_inner_of_iSup_weightSpace_eq_top hspan hδ0
  let w : V := (DirectSum.decompose (modGrad (K := K) (g := g) (V := V) H) v (-γ) : V)
  have hw : w ∈ modGrad (K := K) (g := g) (V := V) H (-γ) :=
    (DirectSum.decompose (modGrad (K := K) (g := g) (V := V) H) v (-γ)).2
  have hEh : ∀ h : H, E (h : g) = -(γ h) • w := by
    intro h
    have h1 : E (h : g) ∈ modGrad (K := K) (g := g) (V := V) H (-γ) := by
      have hm := hEw 0 (h : g) (cartan_mem_rootGrad_zero h)
      rwa [zero_sub] at hm
    have h2 : (φ h : V) ∈ modGrad (K := K) (g := g) (V := V) H 0 := by
      change (φ h : V) ∈ genWeightSpace V 0
      rw [TauCeti.genWeightSpace_eq_weightSpace, weightSpace_zero]
      exact (φ h).2
    have h0ne : (0 : H → K) ≠ -γ := fun h0 ↦ hγ (neg_eq_zero.mp h0.symm)
    have hdec := congrArg
      (fun u : V ↦ (DirectSum.decompose (modGrad (K := K) (g := g) (V := V) H) u (-γ) : V))
      (hv h)
    change (DirectSum.decompose (modGrad (K := K) (g := g) (V := V) H) (E (h : g)) (-γ) : V) =
      (DirectSum.decompose (modGrad (K := K) (g := g) (V := V) H)
        ((φ h : V) + ⁅(h : g), v⁆) (-γ) : V) at hdec
    rw [DirectSum.decompose_of_mem_same (modGrad (K := K) (g := g) (V := V) H) h1,
      DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_ne (modGrad (K := K) (g := g) (V := V) H) h2 h0ne,
      zero_add, decompose_bracket_cartan h v (-γ),
      cartan_bracket_of_mem_modGrad hw h] at hdec
    rw [hdec, Pi.neg_apply, neg_smul]
  refine ⟨w, hw, hEh, fun h α {x} hx ↦ ?_⟩
  have hEx_mem : E x ∈ modGrad (K := K) (g := g) (V := V) H (α.1 - γ) := hEw α.1 x hx
  have hbr := hE (h : g) x
  rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hx h, map_smul,
    cartan_bracket_of_mem_modGrad hEx_mem h, hEh h, lie_smul, neg_smul, Pi.sub_apply,
    sub_eq_add_neg, smul_add] at hbr
  have hlin : α.1 h • E x - (δ • ((α.1 h - γ h) • E x) + δ • (- -(γ h • ⁅x, w⁆))) = 0 := by
    rw [← hbr, sub_self]
  calc ((1 - δ) * α.1 h + δ * γ h) • E x
      = ((1 - δ) * α.1 h + δ * γ h) • E x -
          (α.1 h • E x - (δ • ((α.1 h - γ h) • E x) + δ • (- -(γ h • ⁅x, w⁆)))) := by
          rw [hlin, sub_zero]
    _ = (δ * γ h) • ⁅x, w⁆ := by module

/-! ### 2. Vanishing of nonzero-weight components in higher rank -/

private lemma eq_zero_of_weight_ne_zero {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    [IsIrreducible K g V] (hH2 : 2 ≤ finrank K H)
    {δ : K} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) {E : g →ₗ[K] V} (hE : IsDeltaDerivation δ E)
    {γ : H → K} (hγ : γ ≠ 0)
    (hEw : ∀ β : H → K, ∀ x ∈ rootGrad (K := K) (g := g) H β,
      E x ∈ modGrad (K := K) (g := g) (V := V) H (β - γ)) :
    E = 0 := by
  by_contra hEne
  -- Step 1: Since `E ≠ 0`, `γ` is the difference of a weight of `g` and a weight of `V`,
  -- hence `K`-linear on `H`.
  have hex_lin : ∃ γL : Dual K H, ∀ h : H, γ h = γL h := by
    have hex : ∃ (β : H → K) (x : g), x ∈ rootGrad (K := K) (g := g) H β ∧ E x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hEne (eq_zero_of_forall_rootSpace_and_cartan
        (fun h ↦ hall 0 (h : g) (cartan_mem_rootGrad_zero h))
        (fun α {x} hx ↦ hall α.1 x hx))
    obtain ⟨β, x, hx, hEx⟩ := hex
    have hβ_ne : genWeightSpace g β ≠ ⊥ := fun hbot ↦ by
      have : x ∈ (⊥ : LieSubmodule K H g) := hbot ▸ hx
      rw [LieSubmodule.mem_bot] at this
      exact hEx (by rw [this, map_zero])
    have hβγ_ne : genWeightSpace V (β - γ) ≠ ⊥ := fun hbot ↦ by
      have : E x ∈ (⊥ : LieSubmodule K H V) := hbot ▸ hEw β x hx
      rw [LieSubmodule.mem_bot] at this
      exact hEx this
    let w₁ : Weight K H g := ⟨β, hβ_ne⟩
    let w₂ : Weight K H V := ⟨β - γ, hβγ_ne⟩
    refine ⟨w₁.toLinear - w₂.toLinear, fun h ↦ ?_⟩
    simp only [LinearMap.sub_apply, Weight.toLinear_apply, Weight.coe_weight_mk,
      Pi.sub_apply, w₁, w₂]
    ring
  obtain ⟨γL, hγL⟩ := hex_lin
  have hγL_ne : γL ≠ 0 := fun h0 ↦ hγ (funext fun h ↦ by
    rw [hγL h, h0, LinearMap.zero_apply, Pi.zero_apply])
  obtain ⟨w, _, hEh, hrel⟩ := exists_cartan_formula_of_weight hδ0 hE hγ hEw
  -- Step 2: Whenever `γL` is not proportional to `α`, both `E` and `ad(·) w` kill `rootSpace H α`.
  have h_not_smul : ∀ (α : H.root), (∀ c : K, γL ≠ c • (α.1 : Dual K H)) →
      ∀ {x : g}, x ∈ rootSpace H α.1 → E x = 0 ∧ ⁅x, w⁆ = 0 := by
    intro α hnotsmul x hx
    have hα_ne : (α.1 : Dual K H) ≠ 0 :=
      Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)
    obtain ⟨h, hγh, hαh⟩ := exists_cartan_sep_of_not_smul hα_ne hnotsmul
    have hr := hrel h α hx
    rw [hγL h, hγh, mul_zero, add_zero, zero_smul] at hr
    have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.symm
    have hEx : E x = 0 :=
      (smul_eq_zero.mp hr).resolve_left (mul_ne_zero h1δ hαh)
    obtain ⟨h₀, hh₀⟩ := Function.ne_iff.mp hγ
    have hr₀ := hrel h₀ α hx
    rw [hEx, smul_zero] at hr₀
    have hxw : ⁅x, w⁆ = 0 :=
      (smul_eq_zero.mp hr₀.symm).resolve_left (mul_ne_zero hδ0 hh₀)
    exact ⟨hEx, hxw⟩
  -- Step 3: Show `w = 0` using irreducibility of `V` and higher-rank root sums.
  have hw0 : w = 0 := by
    by_contra hw_ne
    have hxw_all : ∀ (α : H.root) {x : g}, x ∈ rootSpace H α.1 → ⁅x, w⁆ = 0 := by
      intro α x hx
      by_cases hsmul : ∀ c : K, γL ≠ c • (α.1 : Dual K H)
      · exact (h_not_smul α hsmul hx).2
      · push Not at hsmul
        obtain ⟨c, hc⟩ := hsmul
        have hc0 : c ≠ 0 := fun h0 ↦ hγL_ne (by rw [hc, h0, zero_smul])
        obtain ⟨β₁, β₂, hβ₁α, hβ₂α, hsum, hbr⟩ :=
          exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH2 α
        obtain ⟨e₁, he₁, he₁0⟩ := β₁.1.exists_ne_zero
        obtain ⟨e₂, he₂, he₂0⟩ := β₂.1.exists_ne_zero
        obtain ⟨hbr_mem, hbr_ne⟩ := hbr he₁ he₁0 he₂ he₂0
        have hnot_smul_of_ne : ∀ β : H.root, β ≠ α → (β.1 : H → K) + α.1 ≠ 0 →
            ∀ c' : K, γL ≠ c' • (β.1 : Dual K H) := by
          intro β hβα hβneg c' hc'
          have hc'0 : c' ≠ 0 := fun h0 ↦ hγL_ne (by rw [hc', h0, zero_smul])
          have hfun : (β.1 : H → K) = (c'⁻¹ * c) • (α.1 : H → K) := by
            ext h
            have h1 := LinearMap.congr_fun (hc.symm.trans hc') h
            simp only [LinearMap.smul_apply, Weight.toLinear_apply, smul_eq_mul] at h1
            simp only [Pi.smul_apply, smul_eq_mul]
            calc β.1 h = c'⁻¹ * (c' * β.1 h) := by rw [inv_mul_cancel_left₀ hc'0]
              _ = c'⁻¹ * (c * α.1 h) := by rw [h1]
              _ = c'⁻¹ * c * α.1 h := by ring
          rcases eq_neg_or_eq_of_eq_smul α.1 β.1 (H.isNonZero_coe_root β) (c'⁻¹ * c) hfun with
            hneg | heq
          · exact hβneg (by rw [hneg, Weight.coe_neg, neg_add_cancel])
          · exact hβα (Subtype.ext heq)
        have hnot_two : ∀ β : H.root, (β.1 : H → K) = (2 : K) • (α.1 : H → K) → False := by
          intro β hβ
          rcases eq_neg_or_eq_of_eq_smul α.1 β.1 (H.isNonZero_coe_root β) 2 hβ with hneg | heq
          · obtain ⟨h₀, hh₀⟩ := exists_cartan_eval_ne_zero α
            have h1 := congrFun hβ h₀
            rw [hneg] at h1
            simp only [Weight.coe_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
            have h3 : (3 : K) * α.1 h₀ = 0 := by linear_combination -h1
            exact hh₀ ((mul_eq_zero.mp h3).resolve_left (by norm_num))
          · obtain ⟨h₀, hh₀⟩ := exists_cartan_eval_ne_zero α
            have h1 := congrFun hβ h₀
            rw [heq] at h1
            simp only [Pi.smul_apply, smul_eq_mul] at h1
            exact hh₀ (by linear_combination -h1)
        have hβ₁neg : (β₁.1 : H → K) + α.1 ≠ 0 := by
          intro h0
          refine hnot_two β₂ (funext fun h ↦ ?_)
          have h1 := congrFun h0 h
          have h2 := congrFun hsum h
          simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          linear_combination h2 - h1
        have hβ₂neg : (β₂.1 : H → K) + α.1 ≠ 0 := by
          intro h0
          refine hnot_two β₁ (funext fun h ↦ ?_)
          have h1 := congrFun h0 h
          have h2 := congrFun hsum h
          simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          linear_combination h2 - h1
        have he₁w : ⁅e₁, w⁆ = 0 := (h_not_smul β₁ (hnot_smul_of_ne β₁ hβ₁α hβ₁neg) he₁).2
        have he₂w : ⁅e₂, w⁆ = 0 := (h_not_smul β₂ (hnot_smul_of_ne β₂ hβ₂α hβ₂neg) he₂).2
        have hbrw : ⁅⁅e₁, e₂⁆, w⁆ = 0 := by
          rw [lie_lie, he₁w, he₂w, lie_zero, lie_zero, sub_zero]
        obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero'
          (⟨⁅e₁, e₂⁆, hbr_mem⟩ : rootSpace H α.1)
          (by simpa [Subtype.ext_iff] using hbr_ne)).mp
          (finrank_rootSpace_eq_one α.1 (H.isNonZero_coe_root α)) ⟨x, hx⟩
        have hxr : x = r • ⁅e₁, e₂⁆ := by simpa [Subtype.ext_iff] using hr.symm
        rw [hxr, smul_lie, hbrw, smul_zero]
    have hhw_all : ∀ h : H, ⁅(h : g), w⁆ = 0 := by
      intro h
      have hmem : h ∈ Submodule.span K (Set.range (rootSystem H).coroot) := by
        rw [RootPairing.IsRootSystem.span_coroot_eq_top]
        trivial
      induction hmem using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨α, rfl⟩ := hy
        obtain ⟨e, f, he, hf, hcor⟩ := coroot_eq_lie_of_root α
        have hneg : (-α : H.root).1 = -α.1 := val_neg_root
        rw [hcor, lie_lie, hxw_all α he, hxw_all (-α) (hneg ▸ hf), lie_zero, lie_zero, sub_zero]
      | zero => simp
      | add y z _ _ hy hz => simp [add_lie, hy, hz]
      | smul c y _ hy => simp [smul_lie, hy]
    have hw_triv : w ∈ maxTrivSubmodule K g V := by
      rw [mem_maxTrivSubmodule]
      intro z
      have hz : z ∈ ⨆ χ : Weight K H g, (rootSpace H χ.1).toSubmodule := by
        change z ∈ ⨆ χ : Weight K H g, (genWeightSpace g χ).toSubmodule
        rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' K H g)]
        exact Submodule.mem_top
      induction hz using Submodule.iSup_induction' with
      | mem χ u hu =>
        rw [LieSubmodule.mem_toSubmodule] at hu
        by_cases hχ : χ.IsZero
        · have huH : u ∈ H.toSubmodule := by
            have hsub := TauCeti.toSubmodule_rootSpace_eq_of_isZero (K := K) (L := g) (H := H) hχ
            exact (SetLike.ext_iff.mp hsub u).mp hu
          exact hhw_all ⟨u, huH⟩
        · let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
          exact hxw_all α hu
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_lie, ih₁, ih₂, add_zero]
    rcases IsSimpleOrder.eq_bot_or_eq_top (maxTrivSubmodule K g V) with hbot | htop
    · have : w ∈ (⊥ : LieSubmodule K g V) := hbot ▸ hw_triv
      rw [LieSubmodule.mem_bot] at this
      exact hw_ne this
    · have htriv : IsTrivial g V := ⟨fun z v ↦
        (mem_maxTrivSubmodule K g V v).mp (htop ▸ LieSubmodule.mem_top v) z⟩
      exact hEne (hE.eq_zero_of_isTrivial_of_derivedSeries_eq_top
        (derivedSeries_one_eq_top_of_isSimple K g))
  -- Step 4: Since `w = 0`, `E` vanishes on `H` and on all root spaces outside `(δ / (δ - 1)) • γ`,
  -- and higher-rank root sums force `E` to vanish there as well.
  let β₀ : H → K := (δ / (δ - 1)) • γ
  have hE_ne_β₀ : ∀ (α : H.root), (α.1 : H → K) ≠ β₀ →
      ∀ {x : g}, x ∈ rootSpace H α.1 → E x = 0 := by
    intro α hαβ₀ x hx
    have hexh : ∃ h : H, (1 - δ) * α.1 h + δ * γ h ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hαβ₀
      ext h
      have h1 := hall h
      have hδ1' : δ - 1 ≠ 0 := sub_ne_zero.mpr hδ1
      simp only [β₀, Pi.smul_apply, smul_eq_mul]
      calc α.1 h = ((1 - δ) * α.1 h) / (1 - δ) := by
              rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hδ1.symm)]
        _ = (-(δ * γ h)) / (1 - δ) := by rw [eq_neg_of_add_eq_zero_left h1]
        _ = δ / (δ - 1) * γ h := by field_simp; ring
    obtain ⟨h, hh⟩ := hexh
    have hr := hrel h α hx
    rw [hw0, lie_zero, smul_zero] at hr
    exact (smul_eq_zero.mp hr).resolve_left hh
  have hE_all_roots : ∀ (α : H.root) {x : g}, x ∈ rootSpace H α.1 → E x = 0 := by
    intro α x hx
    by_cases hαβ₀ : (α.1 : H → K) = β₀
    · obtain ⟨α₁, α₂, hα₁α, hα₂α, _, hbr⟩ :=
        exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH2 α
      obtain ⟨e₁, he₁, he₁0⟩ := α₁.1.exists_ne_zero
      obtain ⟨e₂, he₂, he₂0⟩ := α₂.1.exists_ne_zero
      obtain ⟨hbr_mem, hbr_ne⟩ := hbr he₁ he₁0 he₂ he₂0
      have hEe₁ : E e₁ = 0 := hE_ne_β₀ α₁
        (fun h ↦ hα₁α (Subtype.ext (Weight.ext (congrFun (h.trans hαβ₀.symm))))) he₁
      have hEe₂ : E e₂ = 0 := hE_ne_β₀ α₂
        (fun h ↦ hα₂α (Subtype.ext (Weight.ext (congrFun (h.trans hαβ₀.symm))))) he₂
      have hEbr : E ⁅e₁, e₂⁆ = 0 := by
        rw [hE e₁ e₂, hEe₁, hEe₂, lie_zero, lie_zero, sub_self, smul_zero]
      obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero'
        (⟨⁅e₁, e₂⁆, hbr_mem⟩ : rootSpace H α.1)
        (by simpa [Subtype.ext_iff] using hbr_ne)).mp
        (finrank_rootSpace_eq_one α.1 (H.isNonZero_coe_root α)) ⟨x, hx⟩
      have hxr : x = r • ⁅e₁, e₂⁆ := by simpa [Subtype.ext_iff] using hr.symm
      rw [hxr, map_smul, hEbr, smul_zero]
    · exact hE_ne_β₀ α hαβ₀ hx
  exact hEne (eq_zero_of_forall_rootSpace_and_cartan
    (eq_zero_on_cartan_of_forall_rootSpace_eq_zero hE hE_all_roots) hE_all_roots)

/-! ### 3. Zero-weight case: forcing `δ = 1/2` and `g`-equivariance -/

private lemma half_and_map_lie_eq_of_weight_zero {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    [IsIrreducible K g V] (hH2 : 2 ≤ finrank K H)
    {δ : K} (hδ1 : δ ≠ 1) {E : g →ₗ[K] V} (hE : IsDeltaDerivation δ E) (hEne : E ≠ 0)
    (hEw : ∀ β : H → K, ∀ x ∈ rootGrad (K := K) (g := g) H β,
      E x ∈ modGrad (K := K) (g := g) (V := V) H β) :
    δ = (2 : K)⁻¹ ∧ ∀ x y : g, E ⁅x, y⁆ = ⁅x, E y⁆ := by
  have hδ1' : δ - 1 ≠ 0 := sub_ne_zero.mpr hδ1
  -- Step 1: Derive `χ h • E z = (δ / (δ - 1)) • ⁅z, E (h : g)⁆` for any weight vector `z`.
  have heq1 : ∀ (χ : H → K) {z : g}, z ∈ rootSpace H χ → ∀ h : H,
      χ h • E z = (δ / (δ - 1)) • ⁅z, E (h : g)⁆ := by
    intro χ z hz h
    have hEz : E z ∈ modGrad (K := K) (g := g) (V := V) H χ := hEw χ z hz
    have hbr := hE (h : g) z
    rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hz h, map_smul,
      cartan_bracket_of_mem_modGrad hEz h, smul_sub] at hbr
    have hzero : χ h • E z - (δ • (χ h • E z) - δ • ⁅z, E (h : g)⁆) = 0 :=
      sub_eq_zero.mpr hbr
    have hlin : (δ - 1) • (χ h • E z) = δ • ⁅z, E (h : g)⁆ := by
      calc (δ - 1) • (χ h • E z)
          = (δ - 1) • (χ h • E z) + (χ h • E z - (δ • (χ h • E z) - δ • ⁅z, E (h : g)⁆)) := by
              rw [hzero, add_zero]
        _ = δ • ⁅z, E (h : g)⁆ := by module
    calc χ h • E z = (δ - 1)⁻¹ • ((δ - 1) • (χ h • E z)) := by
            rw [smul_smul, inv_mul_cancel₀ hδ1', one_smul]
      _ = (δ - 1)⁻¹ • (δ • ⁅z, E (h : g)⁆) := by rw [hlin]
      _ = (δ / (δ - 1)) • ⁅z, E (h : g)⁆ := by rw [smul_smul, div_eq_inv_mul, mul_comm]
  -- Step 2: Derive the root-pair relation for any two roots `α, β`.
  have hpair_rel : ∀ (α β : H.root) {x y : g},
      x ∈ rootSpace H α.1 → y ∈ rootSpace H β.1 → ∀ h : H,
      ((δ - 1) * β.1 h + δ * α.1 h) • ⁅x, E y⁆ -
        ((δ - 1) * α.1 h + δ * β.1 h) • ⁅y, E x⁆ = 0 := by
    intro α β x y hx hy h
    have hxy_mem : ⁅x, y⁆ ∈ rootSpace H ((α.1 : H → K) + β.1) :=
      mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K g H g α.1 β.1 hx hy
    have h1 : (α.1 h + β.1 h) • E ⁅x, y⁆ =
        ⁅x, β.1 h • E y⁆ - ⁅y, α.1 h • E x⁆ := by
      calc (α.1 h + β.1 h) • E ⁅x, y⁆
          = ((α.1 : H → K) + β.1) h • E ⁅x, y⁆ := rfl
        _ = (δ / (δ - 1)) • ⁅⁅x, y⁆, E (h : g)⁆ := heq1 ((α.1 : H → K) + β.1) hxy_mem h
        _ = (δ / (δ - 1)) • (⁅x, ⁅y, E (h : g)⁆⁆ - ⁅y, ⁅x, E (h : g)⁆⁆) := by rw [lie_lie]
        _ = ⁅x, (δ / (δ - 1)) • ⁅y, E (h : g)⁆⁆ -
              ⁅y, (δ / (δ - 1)) • ⁅x, E (h : g)⁆⁆ := by
            rw [smul_sub, lie_smul, lie_smul]
        _ = ⁅x, β.1 h • E y⁆ - ⁅y, α.1 h • E x⁆ := by
            rw [← heq1 β.1 hy h, ← heq1 α.1 hx h]
    have h2 : β.1 h • ⁅x, E y⁆ - α.1 h • ⁅y, E x⁆ =
        (α.1 h + β.1 h) • (δ • (⁅x, E y⁆ - ⁅y, E x⁆)) := by
      rw [← lie_smul, ← lie_smul, ← h1, hE x y]
    have hzero : (α.1 h + β.1 h) • (δ • (⁅x, E y⁆ - ⁅y, E x⁆)) -
        (β.1 h • ⁅x, E y⁆ - α.1 h • ⁅y, E x⁆) = 0 :=
      sub_eq_zero.mpr h2.symm
    calc ((δ - 1) * β.1 h + δ * α.1 h) • ⁅x, E y⁆ -
            ((δ - 1) * α.1 h + δ * β.1 h) • ⁅y, E x⁆
        = (α.1 h + β.1 h) • (δ • (⁅x, E y⁆ - ⁅y, E x⁆)) -
            (β.1 h • ⁅x, E y⁆ - α.1 h • ⁅y, E x⁆) := by module
      _ = 0 := hzero
  -- Step 3: Deduce `δ • ⁅x, E y⁆ + (1 - δ) • ⁅y, E x⁆ = 0` for non-proportional roots `α ≠ ±β`.
  have hab_rel : ∀ (α β : H.root), α ≠ β → α ≠ -β →
      ∀ {x y : g}, x ∈ rootSpace H α.1 → y ∈ rootSpace H β.1 →
      δ • ⁅x, E y⁆ + (1 - δ) • ⁅y, E x⁆ = 0 := by
    intro α β hαβ hαneg x y hx hy
    obtain ⟨h, hαh, hβh⟩ := exists_apply_ne_zero_and_apply_eq_zero hαβ hαneg
    have hr := hpair_rel α β hx hy h
    rw [hβh, mul_zero, zero_add, mul_zero, add_zero] at hr
    have hscaled : (α.1 h) • (δ • ⁅x, E y⁆ + (1 - δ) • ⁅y, E x⁆) = 0 := by
      calc (α.1 h) • (δ • ⁅x, E y⁆ + (1 - δ) • ⁅y, E x⁆)
          = (δ * α.1 h) • ⁅x, E y⁆ - ((δ - 1) * α.1 h) • ⁅y, E x⁆ := by module
        _ = 0 := hr
    exact (smul_eq_zero.mp hscaled).resolve_left hαh
  have hnot_two : ∀ (γ δr : H.root), (δr.1 : H → K) = (2 : K) • (γ.1 : H → K) → False := by
    intro γ δr hδr
    rcases eq_neg_or_eq_of_eq_smul γ.1 δr.1 (H.isNonZero_coe_root δr) 2 hδr with hneg | heq
    · obtain ⟨h₀, hh₀⟩ := exists_cartan_eval_ne_zero γ
      have h1 := congrFun hδr h₀
      rw [hneg] at h1
      simp only [Weight.coe_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h3 : (3 : K) * γ.1 h₀ = 0 := by linear_combination -h1
      exact hh₀ ((mul_eq_zero.mp h3).resolve_left (by norm_num))
    · obtain ⟨h₀, hh₀⟩ := exists_cartan_eval_ne_zero γ
      have h1 := congrFun hδr h₀
      rw [heq] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact hh₀ (by linear_combination -h1)
  -- Step 4: Rule out `δ ≠ (2 : K)⁻¹` using higher-rank root sums and irreducibility of `V`.
  have hδ_half : δ = (2 : K)⁻¹ := by
    by_contra hδ_ne
    have h2δ1 : 2 * δ - 1 ≠ 0 := fun h0 ↦ hδ_ne (by linear_combination (1 / 2 : K) * h0)
    have hcomm_ne : ∀ (α β : H.root), α ≠ β → α ≠ -β →
        ∀ {x y : g}, x ∈ rootSpace H α.1 → y ∈ rootSpace H β.1 → ⁅x, E y⁆ = 0 := by
      intro α β hαβ hαneg x y hx hy
      have h1 := hab_rel α β hαβ hαneg hx hy
      have hβα : β ≠ α := hαβ.symm
      have hβneg : β ≠ -α := fun h ↦ hαneg (by rw [h, neg_neg])
      have h2 := hab_rel β α hβα hβneg hy hx
      have hcomb : (2 * δ - 1) • ⁅x, E y⁆ = 0 := by
        calc (2 * δ - 1) • ⁅x, E y⁆
            = δ • (δ • ⁅x, E y⁆ + (1 - δ) • ⁅y, E x⁆) -
                (1 - δ) • (δ • ⁅y, E x⁆ + (1 - δ) • ⁅x, E y⁆) := by module
          _ = 0 := by rw [h1, h2, smul_zero, smul_zero, sub_self]
      exact (smul_eq_zero.mp hcomb).resolve_left h2δ1
    have hnot_neg_two : ∀ (γ δr : H.root), (δr.1 : H → K) = (-2 : K) • (γ.1 : H → K) → False := by
      intro γ δr hδr
      rcases eq_neg_or_eq_of_eq_smul γ.1 δr.1 (H.isNonZero_coe_root δr) (-2) hδr with hneg | heq
      · obtain ⟨h₀, hh₀⟩ := exists_cartan_eval_ne_zero γ
        have h1 := congrFun hδr h₀
        rw [hneg] at h1
        simp only [Weight.coe_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
        exact hh₀ (by linear_combination h1)
      · obtain ⟨h₀, hh₀⟩ := exists_cartan_eval_ne_zero γ
        have h1 := congrFun hδr h₀
        rw [heq] at h1
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        have h3 : (3 : K) * γ.1 h₀ = 0 := by linear_combination h1
        exact hh₀ ((mul_eq_zero.mp h3).resolve_left (by norm_num))
    have hE_roots : ∀ (β : H.root) {y : g}, y ∈ rootSpace H β.1 → E y = 0 := by
      intro β y hy
      by_contra hEy_ne
      have h_all_roots_kill : ∀ (α : H.root) {x : g}, x ∈ rootSpace H α.1 → ⁅x, E y⁆ = 0 := by
        intro α x hx
        by_cases hαβ : α = β
        · subst hαβ
          obtain ⟨α₁, α₂, hα₁α, hα₂α, hsum, hbr⟩ :=
            exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH2 α
          obtain ⟨e₁, he₁, he₁0⟩ := α₁.1.exists_ne_zero
          obtain ⟨e₂, he₂, he₂0⟩ := α₂.1.exists_ne_zero
          obtain ⟨hbr_mem, hbr_ne⟩ := hbr he₁ he₁0 he₂ he₂0
          have hα₁neg : α₁ ≠ -α := by
            intro h0
            refine hnot_two α α₂ (funext fun h ↦ ?_)
            have h1 := congrFun hsum h
            simp only [h0, val_neg_root, Weight.coe_neg, Pi.add_apply, Pi.neg_apply,
              Pi.smul_apply, smul_eq_mul] at h1 ⊢
            linear_combination h1
          have hα₂neg : α₂ ≠ -α := by
            intro h0
            refine hnot_two α α₁ (funext fun h ↦ ?_)
            have h1 := congrFun hsum h
            simp only [h0, val_neg_root, Weight.coe_neg, Pi.add_apply, Pi.neg_apply,
              Pi.smul_apply, smul_eq_mul] at h1 ⊢
            linear_combination h1
          have he₁Ey : ⁅e₁, E y⁆ = 0 := hcomm_ne α₁ α hα₁α hα₁neg he₁ hy
          have he₂Ey : ⁅e₂, E y⁆ = 0 := hcomm_ne α₂ α hα₂α hα₂neg he₂ hy
          have hbrEy : ⁅⁅e₁, e₂⁆, E y⁆ = 0 := by
            rw [lie_lie, he₁Ey, he₂Ey, lie_zero, lie_zero, sub_zero]
          obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero'
            (⟨⁅e₁, e₂⁆, hbr_mem⟩ : rootSpace H α.1)
            (by simpa [Subtype.ext_iff] using hbr_ne)).mp
            (finrank_rootSpace_eq_one α.1 (H.isNonZero_coe_root α)) ⟨x, hx⟩
          have hxr : x = r • ⁅e₁, e₂⁆ := by simpa [Subtype.ext_iff] using hr.symm
          rw [hxr, smul_lie, hbrEy, smul_zero]
        · by_cases hαneg : α = -β
          · subst hαneg
            obtain ⟨α₁, α₂, hα₁negβ, hα₂negβ, hsum, hbr⟩ :=
              exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH2 (-β)
            obtain ⟨e₁, he₁, he₁0⟩ := α₁.1.exists_ne_zero
            obtain ⟨e₂, he₂, he₂0⟩ := α₂.1.exists_ne_zero
            obtain ⟨hbr_mem, hbr_ne⟩ := hbr he₁ he₁0 he₂ he₂0
            have hα₁β : α₁ ≠ β := by
              intro h0
              refine hnot_neg_two β α₂ (funext fun h ↦ ?_)
              have h1 := congrFun hsum h
              simp only [h0, val_neg_root, Weight.coe_neg, Pi.add_apply, Pi.neg_apply,
                Pi.smul_apply, smul_eq_mul] at h1 ⊢
              linear_combination h1
            have hα₂β : α₂ ≠ β := by
              intro h0
              refine hnot_neg_two β α₁ (funext fun h ↦ ?_)
              have h1 := congrFun hsum h
              simp only [h0, val_neg_root, Weight.coe_neg, Pi.add_apply, Pi.neg_apply,
                Pi.smul_apply, smul_eq_mul] at h1 ⊢
              linear_combination h1
            have he₁Ey : ⁅e₁, E y⁆ = 0 := hcomm_ne α₁ β hα₁β hα₁negβ he₁ hy
            have he₂Ey : ⁅e₂, E y⁆ = 0 := hcomm_ne α₂ β hα₂β hα₂negβ he₂ hy
            have hbrEy : ⁅⁅e₁, e₂⁆, E y⁆ = 0 := by
              rw [lie_lie, he₁Ey, he₂Ey, lie_zero, lie_zero, sub_zero]
            obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero'
              (⟨⁅e₁, e₂⁆, hbr_mem⟩ : rootSpace H (-β).1)
              (by simpa [Subtype.ext_iff] using hbr_ne)).mp
              (finrank_rootSpace_eq_one (-β).1 (H.isNonZero_coe_root (-β))) ⟨x, hx⟩
            have hxr : x = r • ⁅e₁, e₂⁆ := by simpa [Subtype.ext_iff] using hr.symm
            rw [hxr, smul_lie, hbrEy, smul_zero]
          · exact hcomm_ne α β hαβ hαneg hx hy
      have h_all_cartan_kill : ∀ h : H, ⁅(h : g), E y⁆ = 0 := by
        intro h
        have hmem : h ∈ Submodule.span K (Set.range (rootSystem H).coroot) := by
          rw [RootPairing.IsRootSystem.span_coroot_eq_top]
          trivial
        induction hmem using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨α, rfl⟩ := hu
          obtain ⟨e, f, he, hf, hcor⟩ := coroot_eq_lie_of_root α
          have hneg : (-α : H.root).1 = -α.1 := val_neg_root
          rw [hcor, lie_lie, h_all_roots_kill α he, h_all_roots_kill (-α) (hneg ▸ hf),
            lie_zero, lie_zero, sub_zero]
        | zero => simp
        | add u₁ u₂ _ _ ih₁ ih₂ => simp [add_lie, ih₁, ih₂]
        | smul c u _ ih => simp [smul_lie, ih]
      have hEy_triv : E y ∈ maxTrivSubmodule K g V := by
        rw [mem_maxTrivSubmodule]
        intro z
        have hz : z ∈ ⨆ χ : Weight K H g, (rootSpace H χ.1).toSubmodule := by
          change z ∈ ⨆ χ : Weight K H g, (genWeightSpace g χ).toSubmodule
          rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' K H g)]
          exact Submodule.mem_top
        induction hz using Submodule.iSup_induction' with
        | mem χ u hu =>
          rw [LieSubmodule.mem_toSubmodule] at hu
          by_cases hχ : χ.IsZero
          · have huH : u ∈ H.toSubmodule := by
              have hsub := TauCeti.toSubmodule_rootSpace_eq_of_isZero (K := K) (L := g) (H := H) hχ
              exact (SetLike.ext_iff.mp hsub u).mp hu
            exact h_all_cartan_kill ⟨u, huH⟩
          · let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
            exact h_all_roots_kill α hu
        | zero => simp
        | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_lie, ih₁, ih₂, add_zero]
      rcases IsSimpleOrder.eq_bot_or_eq_top (maxTrivSubmodule K g V) with hbot | htop
      · have : E y ∈ (⊥ : LieSubmodule K g V) := hbot ▸ hEy_triv
        rw [LieSubmodule.mem_bot] at this
        exact hEy_ne this
      · have htriv : IsTrivial g V := ⟨fun z v ↦
          (mem_maxTrivSubmodule K g V v).mp (htop ▸ LieSubmodule.mem_top v) z⟩
        exact hEne (hE.eq_zero_of_isTrivial_of_derivedSeries_eq_top
          (derivedSeries_one_eq_top_of_isSimple K g))
    exact hEne (eq_zero_of_forall_rootSpace_and_cartan
      (eq_zero_on_cartan_of_forall_rootSpace_eq_zero hE hE_roots) hE_roots)
  -- Step 5: With `δ = (2 : K)⁻¹`, establish `⁅x, E y⁆ + ⁅y, E x⁆ = 0` on all weight spaces.
  refine ⟨hδ_half, ?_⟩
  have h2δ : (2 : K) * δ = 1 := by rw [hδ_half]; norm_num
  have hdiv : δ / (δ - 1) = -1 := by rw [hδ_half]; norm_num
  have hEh_inv : ∀ h : H, E (h : g) ∈ maxTrivSubmodule K H V := fun h ↦ by
    have hm := hEw 0 (h : g) (cartan_mem_rootGrad_zero h)
    change E (h : g) ∈ genWeightSpace V 0 at hm
    rwa [TauCeti.genWeightSpace_eq_weightSpace, weightSpace_zero] at hm
  -- `⁅h, E x⁆ + ⁅x, E h⁆ = 0` for `h : H` and `x ∈ rootSpace H α.1`
  have heq2 : ∀ (h : H) (α : H.root) {x : g}, x ∈ rootSpace H α.1 →
      ⁅(h : g), E x⁆ + ⁅x, E (h : g)⁆ = 0 := by
    intro h α x hx
    have h1 := heq1 α.1 hx h
    rw [hdiv, neg_one_smul] at h1
    rw [cartan_bracket_of_mem_modGrad (hEw α.1 x hx) h, h1, neg_add_cancel]
  -- `⁅x, E y⁆ + ⁅y, E x⁆ = 0` for `α ≠ ±β`
  have hab2_ne : ∀ (α β : H.root), α ≠ β → α ≠ -β →
      ∀ {x y : g}, x ∈ rootSpace H α.1 → y ∈ rootSpace H β.1 →
      ⁅x, E y⁆ + ⁅y, E x⁆ = 0 := by
    intro α β hαβ hαneg x y hx hy
    have h1 := hab_rel α β hαβ hαneg hx hy
    rw [hδ_half] at h1
    have hhalf : (1 : K) - 2⁻¹ = 2⁻¹ := by norm_num
    rw [hhalf, ← smul_add] at h1
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  -- `⁅x, E y⁆ + ⁅y, E x⁆ = 0` for `α = β`
  have hab2_eq : ∀ (α : H.root) {x y : g}, x ∈ rootSpace H α.1 → y ∈ rootSpace H α.1 →
      ⁅x, E y⁆ + ⁅y, E x⁆ = 0 := by
    intro α x y hx hy
    obtain ⟨α₁, α₂, hα₁α, hα₂α, hsum, hbr⟩ :=
      exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH2 α
    obtain ⟨e₁, he₁, he₁0⟩ := α₁.1.exists_ne_zero
    obtain ⟨e₂, he₂, he₂0⟩ := α₂.1.exists_ne_zero
    obtain ⟨hbr_mem, hbr_ne⟩ := hbr he₁ he₁0 he₂ he₂0
    let eα : g := ⁅e₁, e₂⁆
    have hα₁_ne_α₂ : α₁ ≠ α₂ := by
      intro h0
      refine hnot_two α₁ α (funext fun h ↦ ?_)
      have h1 := congrFun hsum h
      simp only [h0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination -h1
    have hα₁_ne_neg_α₂ : α₁ ≠ -α₂ := by
      intro h0
      have hα0 : (α.1 : H → K) = 0 := by
        funext h
        have h1 := congrFun hsum h
        simp only [h0, val_neg_root, Weight.coe_neg, Pi.add_apply, Pi.neg_apply,
          Pi.zero_apply] at h1 ⊢
        linear_combination -h1
      exact H.isNonZero_coe_root α hα0
    have hEeα : E eα = ⁅e₁, E e₂⁆ := by
      have h1 := hab2_ne α₁ α₂ hα₁_ne_α₂ hα₁_ne_neg_α₂ he₁ he₂
      have hneg : -⁅e₂, E e₁⁆ = ⁅e₁, E e₂⁆ := (eq_neg_of_add_eq_zero_left h1).symm
      dsimp only [eα]
      rw [hE e₁ e₂, hδ_half, sub_eq_add_neg, hneg, ← two_smul K, smul_smul]
      norm_num
    have hα_ne_neg_α₁ : α ≠ -α₁ := by
      intro h0
      refine hnot_two α α₂ (funext fun h ↦ ?_)
      have h1 := congrFun hsum h
      simp only [h0, val_neg_root, Weight.coe_neg, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination h1
    have hα_ne_neg_α₂ : α ≠ -α₂ := by
      intro h0
      refine hnot_two α α₁ (funext fun h ↦ ?_)
      have h1 := congrFun hsum h
      simp only [h0, val_neg_root, Weight.coe_neg, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination h1
    have h1_rel : ⁅eα, E e₁⁆ = -⁅e₁, E eα⁆ :=
      eq_neg_of_add_eq_zero_left (hab2_ne α α₁ hα₁α.symm hα_ne_neg_α₁ hbr_mem he₁)
    have h2_rel : ⁅eα, E e₂⁆ = -⁅e₂, E eα⁆ :=
      eq_neg_of_add_eq_zero_left (hab2_ne α α₂ hα₂α.symm hα_ne_neg_α₂ hbr_mem he₂)
    have hEeαe₁ : E ⁅eα, e₁⁆ = -⁅e₁, E eα⁆ := by
      rw [hE eα e₁, hδ_half, h1_rel, sub_eq_add_neg, ← two_smul K, smul_smul]
      norm_num
    have hbr_term : ⁅⁅eα, e₁⁆, E e₂⁆ = -⁅e₂, E ⁅eα, e₁⁆⁆ := by
      have hmem1 : ⁅eα, e₁⁆ ∈ rootSpace H ((α.1 : H → K) + α₁.1) :=
        mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K g H g α.1 α₁.1 hbr_mem he₁
      by_cases hbot : rootSpace H ((α.1 : H → K) + α₁.1) = ⊥
      · have h0 : ⁅eα, e₁⁆ = 0 := by
          have : ⁅eα, e₁⁆ ∈ (⊥ : LieSubmodule K H g) := hbot ▸ hmem1
          rwa [LieSubmodule.mem_bot] at this
        rw [h0, zero_lie, map_zero, lie_zero, neg_zero]
      · let γ : Weight K H g := ⟨(α.1 : H → K) + α₁.1, hbot⟩
        have hγ_nz : γ.IsNonZero := by
          intro hγ0
          have hα_neg : α = -α₁ := Subtype.ext (Weight.ext fun h ↦ by
            have h1 := congrFun hγ0 h
            simp only [γ, Weight.coe_weight_mk, Pi.add_apply, Pi.zero_apply] at h1
            simp only [val_neg_root, Weight.coe_neg, Pi.neg_apply]
            linear_combination h1)
          exact hα_ne_neg_α₁ hα_neg
        let γr : H.root := ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ_nz⟩⟩
        have hγα₂ : γr ≠ α₂ := by
          intro h0
          have hα₁_zero : (α₁.1 : H → K) = 0 := by
            funext h
            have h1 := congrFun (congrArg (fun r : H.root ↦ (r.1 : H → K)) h0) h
            have h2 := congrFun hsum h
            simp only [γr, γ, Weight.coe_weight_mk, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
            have h2x : (2 : K) * α₁.1 h = 0 := by linear_combination h1 + h2
            exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
          exact H.isNonZero_coe_root α₁ hα₁_zero
        have hγnegα₂ : γr ≠ -α₂ := by
          intro h0
          have hα_zero : (α.1 : H → K) = 0 := by
            funext h
            have h1 := congrFun (congrArg (fun r : H.root ↦ (r.1 : H → K)) h0) h
            have h2 := congrFun hsum h
            simp only [γr, γ, Weight.coe_weight_mk, val_neg_root, Weight.coe_neg,
              Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
            have h2x : (2 : K) * α.1 h = 0 := by linear_combination h1 - h2
            exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
          exact H.isNonZero_coe_root α hα_zero
        exact eq_neg_of_add_eq_zero_left (hab2_ne γr α₂ hγα₂ hγnegα₂ hmem1 he₂)
    have hself : ⁅eα, E eα⁆ = 0 := by
      have hstep : ⁅eα, E eα⁆ = -⁅eα, E eα⁆ := by
        calc ⁅eα, E eα⁆ = ⁅eα, ⁅e₁, E e₂⁆⁆ := by rw [hEeα]
          _ = ⁅⁅eα, e₁⁆, E e₂⁆ + ⁅e₁, ⁅eα, E e₂⁆⁆ := leibniz_lie eα e₁ (E e₂)
          _ = -⁅e₂, E ⁅eα, e₁⁆⁆ + ⁅e₁, -⁅e₂, E eα⁆⁆ := by rw [hbr_term, h2_rel]
          _ = -⁅e₂, -⁅e₁, E eα⁆⁆ + ⁅e₁, -⁅e₂, E eα⁆⁆ := by rw [hEeαe₁]
          _ = -(⁅e₁, ⁅e₂, E eα⁆⁆ - ⁅e₂, ⁅e₁, E eα⁆⁆) := by
              rw [lie_neg, neg_neg, lie_neg]
              abel
          _ = -⁅eα, E eα⁆ := by rw [← lie_lie]
      have h2 : (2 : K) • ⁅eα, E eα⁆ = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr hstep
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    obtain ⟨rx, hrx⟩ := (finrank_eq_one_iff_of_ne_zero'
      (⟨eα, hbr_mem⟩ : rootSpace H α.1)
      (by simpa [Subtype.ext_iff] using hbr_ne)).mp
      (finrank_rootSpace_eq_one α.1 (H.isNonZero_coe_root α)) ⟨x, hx⟩
    obtain ⟨ry, hry⟩ := (finrank_eq_one_iff_of_ne_zero'
      (⟨eα, hbr_mem⟩ : rootSpace H α.1)
      (by simpa [Subtype.ext_iff] using hbr_ne)).mp
      (finrank_rootSpace_eq_one α.1 (H.isNonZero_coe_root α)) ⟨y, hy⟩
    have hxr : x = rx • eα := by simpa [Subtype.ext_iff] using hrx.symm
    have hyr : y = ry • eα := by simpa [Subtype.ext_iff] using hry.symm
    simp [hxr, hyr, smul_lie, lie_smul, hself]
  -- `⁅x, E y⁆ + ⁅y, E x⁆ = 0` for `β = -α` (`\eqref{eq-am2}`)
  have ham2 : ∀ (α : H.root) {x y : g},
      x ∈ rootSpace H α.1 → y ∈ rootSpace H (-α.1) → ⁅x, E y⁆ + ⁅y, E x⁆ = 0 := by
    intro α x y hx hy
    obtain ⟨h, hh⟩ := exists_cartan_eval_ne_zero α
    have hxy_mem : ⁅x, y⁆ ∈ rootSpace H 0 := by
      have hm := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K g H g α.1 (-α.1) hx hy
      rwa [add_neg_cancel] at hm
    rw [rootSpace_zero_eq K g H, LieSubalgebra.mem_toLieSubmodule] at hxy_mem
    have h0 : ⁅⁅x, y⁆, E (h : g)⁆ = 0 :=
      (mem_maxTrivSubmodule K H V (E (h : g))).mp (hEh_inv h) ⟨⁅x, y⁆, hxy_mem⟩
    have hneg : (-α : H.root).1 = -α.1 := val_neg_root
    have hy' : y ∈ rootSpace H (-α : H.root).1 := hneg ▸ hy
    have hxh : ⁅x, E (h : g)⁆ = -(α.1 h • E x) := by
      have h1 := eq_neg_of_add_eq_zero_right (heq2 h α hx)
      rwa [cartan_bracket_of_mem_modGrad (hEw α.1 x hx) h] at h1
    have hyh : ⁅y, E (h : g)⁆ = α.1 h • E y := by
      have h1 := eq_neg_of_add_eq_zero_right (heq2 h (-α) hy')
      rw [cartan_bracket_of_mem_modGrad (hEw (-α : H.root).1 y hy') h, hneg,
        Weight.coe_neg, Pi.neg_apply, neg_smul, neg_neg] at h1
      exact h1
    rw [lie_lie, hxh, hyh, lie_smul, lie_neg, lie_smul, sub_neg_eq_add, ← smul_add] at h0
    exact (smul_eq_zero.mp h0).resolve_left hh
  -- Combine all weight-space pairs by bilinearity.
  have hanti_weights : ∀ (χ₁ χ₂ : Weight K H g) {x y : g},
      x ∈ rootSpace H χ₁.1 → y ∈ rootSpace H χ₂.1 → ⁅x, E y⁆ + ⁅y, E x⁆ = 0 := by
    intro χ₁ χ₂ x y hx hy
    by_cases hχ₁ : χ₁.IsZero
    · have hxH : x ∈ H.toSubmodule := by
        have hsub := TauCeti.toSubmodule_rootSpace_eq_of_isZero (K := K) (L := g) (H := H) hχ₁
        exact (SetLike.ext_iff.mp hsub x).mp hx
      by_cases hχ₂ : χ₂.IsZero
      · have hyH : y ∈ H.toSubmodule := by
          have hsub := TauCeti.toSubmodule_rootSpace_eq_of_isZero (K := K) (L := g) (H := H) hχ₂
          exact (SetLike.ext_iff.mp hsub y).mp hy
        have h1 : ⁅(⟨x, hxH⟩ : H), E (y : g)⁆ = 0 :=
          (mem_maxTrivSubmodule K H V (E y)).mp (hEh_inv ⟨y, hyH⟩) ⟨x, hxH⟩
        have h2 : ⁅(⟨y, hyH⟩ : H), E (x : g)⁆ = 0 :=
          (mem_maxTrivSubmodule K H V (E x)).mp (hEh_inv ⟨x, hxH⟩) ⟨y, hyH⟩
        change ⁅(⟨x, hxH⟩ : H), E y⁆ + ⁅(⟨y, hyH⟩ : H), E x⁆ = 0
        rw [h1, h2, add_zero]
      · let β : H.root := ⟨χ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ₂⟩⟩
        exact heq2 ⟨x, hxH⟩ β hy
    · let α : H.root := ⟨χ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ₁⟩⟩
      by_cases hχ₂ : χ₂.IsZero
      · have hyH : y ∈ H.toSubmodule := by
          have hsub := TauCeti.toSubmodule_rootSpace_eq_of_isZero (K := K) (L := g) (H := H) hχ₂
          exact (SetLike.ext_iff.mp hsub y).mp hy
        rw [add_comm]
        exact heq2 ⟨y, hyH⟩ α hx
      · let β : H.root := ⟨χ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ₂⟩⟩
        by_cases hαβ : α = β
        · exact hab2_eq α hx (hαβ ▸ hy)
        · by_cases hαneg : α = -β
          · have hneg : (-β : H.root).1 = -β.1 := val_neg_root
            have hx' : x ∈ rootSpace H (-β.1) := by
              have hfun : (α.1 : H → K) = -β.1 := by
                rw [hαneg]
                exact congrArg DFunLike.coe hneg
              exact hfun ▸ hx
            rw [add_comm]
            exact ham2 β hy hx'
          · exact hab2_ne α β hαβ hαneg hx hy
  have hanti : ∀ x y : g, ⁅x, E y⁆ + ⁅y, E x⁆ = 0 := by
    have htop : ⨆ χ : Weight K H g, (rootSpace H χ.1).toSubmodule = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' K H g)
    intro x y
    have hx : x ∈ ⨆ χ : Weight K H g, (rootSpace H χ.1).toSubmodule := htop ▸ Submodule.mem_top
    have hy : y ∈ ⨆ χ : Weight K H g, (rootSpace H χ.1).toSubmodule := htop ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem χ₁ u hu =>
      rw [LieSubmodule.mem_toSubmodule] at hu
      induction hy using Submodule.iSup_induction' with
      | mem χ₂ v hv =>
        rw [LieSubmodule.mem_toSubmodule] at hv
        exact hanti_weights χ₁ χ₂ hu hv
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        calc ⁅u, E (v₁ + v₂)⁆ + ⁅v₁ + v₂, E u⁆
            = (⁅u, E v₁⁆ + ⁅v₁, E u⁆) + (⁅u, E v₂⁆ + ⁅v₂, E u⁆) := by
                rw [map_add, lie_add, add_lie]; abel
          _ = 0 := by rw [ih₁, ih₂, add_zero]
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      calc ⁅u₁ + u₂, E y⁆ + ⁅y, E (u₁ + u₂)⁆
          = (⁅u₁, E y⁆ + ⁅y, E u₁⁆) + (⁅u₂, E y⁆ + ⁅y, E u₂⁆) := by
              rw [add_lie, map_add, lie_add]; abel
        _ = 0 := by rw [ih₁, ih₂, add_zero]
  exact hE.map_lie_eq_of_two_mul_eq_one_of_lie_add_eq_zero h2δ hanti

end GradingSetup

/-! ### 4. Main classification theorems for simple `g ≄ sl₂(K)` -/

section Classification

variable {K g V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] [IsSimple K g]
  [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
  [FiniteDimensional K V] [IsIrreducible K g V]

/-- **Lemma 10 (`lemma-simple`)**: Let `K` be an algebraically closed field of characteristic zero,
`g` a finite-dimensional simple Lie algebra over `K` not isomorphic to `sl (Fin 2) K`, and `V` a
finite-dimensional irreducible `g`-module. If `D : g →ₗ[K] V` is a nonzero `δ`-derivation with
`δ ≠ 1`, then `δ = (2 : K)⁻¹`, `V` is isomorphic to the adjoint module `g`, and `D` is a nonzero
scalar multiple of any `g`-module equivalence `g ≃ₗ⁅K, g⁆ V`. -/
theorem simple_not_sl2_delta_classification
    (hnot : IsEmpty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    {δ : K} (hδ : δ ≠ 1) {D : g →ₗ[K] V} (hD : IsDeltaDerivation δ D) (hDne : D ≠ 0) :
    δ = (2 : K)⁻¹ ∧ Nonempty (g ≃ₗ⁅K, g⁆ V) ∧
      ∀ e : g ≃ₗ⁅K, g⁆ V, ∃ c : K, c ≠ 0 ∧ D = c • e.toLinearMap := by
  classical
  have hperf : derivedSeries K g 1 = ⊤ := derivedSeries_one_eq_top_of_isSimple K g
  have hδ0 : δ ≠ 0 := by
    intro h0
    subst h0
    exact hDne (hD.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top hperf)
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K g
  let H : LieSubalgebra K g := LieSubalgebra.engel K x₀
  have : H.IsCartanSubalgebra := hx₀
  have hH2 : 2 ≤ finrank K H :=
    two_le_finrank_cartan_of_isEmpty_lieEquiv_slFinTwo hnot
  let _ : DirectSum.Decomposition (rootGrad (K := K) (g := g) H) := instDecRootGrad H
  let _ : GradedLieAlgebra (rootGrad (K := K) (g := g) H) := instGradedLieAlg H
  let _ : DirectSum.Decomposition (modGrad (K := K) (g := g) (V := V) H) := instDecModGrad H
  let _ : GradedLieModule (rootGrad (K := K) (g := g) H) (modGrad (K := K) (g := g) (V := V) H) :=
    instGradedLieMod H
  -- Every nonzero homogeneous component of `D` must have degree `0` (weight `0`).
  have hcomp_zero_of_ne : ∀ α : H → K, α ≠ 0 →
      homogeneousComponent (rootGrad (K := K) (g := g) H)
        (modGrad (K := K) (g := g) (V := V) H) D α = 0 := by
    intro α hα
    have hE := hD.homogeneousComponent (rootGrad (K := K) (g := g) H)
      (modGrad (K := K) (g := g) (V := V) H) α
    have hEw : ∀ β : H → K, ∀ x ∈ rootGrad (K := K) (g := g) H β,
        homogeneousComponent (rootGrad (K := K) (g := g) H)
          (modGrad (K := K) (g := g) (V := V) H) D α x ∈
          modGrad (K := K) (g := g) (V := V) H (β - (-α)) := by
      intro β x hx
      rw [sub_neg_eq_add]
      exact homogeneousComponent_mem_of_mem (rootGrad (K := K) (g := g) H)
        (modGrad (K := K) (g := g) (V := V) H) D α hx
    exact eq_zero_of_weight_ne_zero hH2 hδ0 hδ hE (neg_ne_zero.mpr hα) hEw
  -- Since `g` is finite-dimensional, `D` equals its degree-`0` homogeneous component.
  have hD_eq_zero_comp :
      D = homogeneousComponent (rootGrad (K := K) (g := g) H)
        (modGrad (K := K) (g := g) (V := V) H) D 0 := by
    obtain ⟨F, hF⟩ := exists_finset_sum_homogeneousComponent_eq
      (rootGrad (K := K) (g := g) H) (modGrad (K := K) (g := g) (V := V) H) D
    by_cases h0F : (0 : H → K) ∈ F
    · conv_lhs => rw [← hF]
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro α _ hα
        exact hcomp_zero_of_ne α hα
      · intro hnot0
        exact absurd h0F hnot0
    · exfalso
      apply hDne
      rw [← hF]
      refine Finset.sum_eq_zero fun α hα ↦ hcomp_zero_of_ne α fun h0 ↦ h0F (h0 ▸ hα)
  -- Apply the zero-weight analysis to `D` itself.
  have hDw : ∀ β : H → K, ∀ x ∈ rootGrad (K := K) (g := g) H β,
      D x ∈ modGrad (K := K) (g := g) (V := V) H β := by
    intro β x hx
    rw [hD_eq_zero_comp]
    have hm := homogeneousComponent_mem_of_mem (rootGrad (K := K) (g := g) H)
      (modGrad (K := K) (g := g) (V := V) H) D 0 hx
    rwa [add_zero] at hm
  obtain ⟨hδ_half, hD_equiv⟩ := half_and_map_lie_eq_of_weight_zero hH2 hδ hD hDne hDw
  have hadj : Nonempty (g ≃ₗ⁅K, g⁆ V) :=
    nonempty_lieModuleEquiv_adjoint_of_map_lie_eq hD_equiv hDne
  refine ⟨hδ_half, hadj, fun e ↦ ?_⟩
  let φ : g →ₗ⁅K, g⁆ g :=
    { toLinearMap := e.symm.toLinearMap.comp D
      map_lie' := fun {x y} ↦ by
        change e.symm (D ⁅x, y⁆) = ⁅x, e.symm (D y)⁆
        rw [hD_equiv x y]
        exact e.symm.map_lie x (D y) }
  have : IsIrreducible K g g := { eq_bot_or_eq_top := IsSimple.eq_bot_or_eq_top }
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul K g g φ
  have hD_smul : D = c • e.toLinearMap := by
    ext x
    have h1 : e (φ x) = e (c • x) := congrArg e (hc x)
    have h2 : e (φ x) = D x := e.apply_symm_apply (D x)
    rw [h2, map_smul] at h1
    exact h1
  have hc_ne : c ≠ 0 := fun h0 ↦ hDne (by rw [hD_smul, h0, zero_smul])
  exact ⟨c, hc_ne, hD_smul⟩

variable (K g V)

/-- For `δ ≠ 1` and `δ ≠ (2 : K)⁻¹`, every `δ`-derivation from a finite-dimensional simple Lie
algebra `g ≄ sl (Fin 2) K` over an algebraically closed field of characteristic zero into a
finite-dimensional irreducible `g`-module `V` is zero. -/
theorem simple_not_sl2_deltaDerivationSubmodule_eq_bot_of_ne
    (hnot : IsEmpty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    {δ : K} (hδ1 : δ ≠ 1) (hδ2 : δ ≠ (2 : K)⁻¹) :
    deltaDerivationSubmodule K g V δ = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Submodule.mem_bot]
  by_contra hDne
  exact hδ2 (simple_not_sl2_delta_classification hnot hδ1 hD hDne).1

/-- When `V` is isomorphic to the adjoint module `g` of a finite-dimensional simple Lie algebra
`g ≄ sl (Fin 2) K` over an algebraically closed field of characteristic zero, the space of
`(2 : K)⁻¹`-derivations `g → V` is one-dimensional. -/
theorem simple_not_sl2_half_finrank_eq_one
    (hnot : IsEmpty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    (heq : Nonempty (g ≃ₗ⁅K,g⁆ V)) :
    finrank K (deltaDerivationSubmodule K g V (2 : K)⁻¹) = 1 := by
  obtain ⟨e⟩ := heq
  have he_mem : e.toLinearMap ∈ deltaDerivationSubmodule K g V (2 : K)⁻¹ :=
    isDeltaDerivation_of_two_mul_eq_one_of_map_lie_eq (by norm_num) fun x y ↦ e.map_lie x y
  have he_ne : (⟨e.toLinearMap, he_mem⟩ : deltaDerivationSubmodule K g V (2 : K)⁻¹) ≠ 0 := by
    intro h0
    have : Nontrivial g := IsSimple.nontrivial K g
    obtain ⟨x, hx⟩ := exists_ne (0 : g)
    have h1 := congrArg (fun f : deltaDerivationSubmodule K g V (2 : K)⁻¹ ↦ f.1 x) h0
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply] at h1
    exact hx (e.injective (h1.trans e.map_zero.symm))
  rw [finrank_eq_one_iff_of_ne_zero' _ he_ne]
  intro D
  by_cases hD0 : D.1 = 0
  · exact ⟨0, Subtype.ext (by simp [hD0])⟩
  · have hhalf_ne_one : (2 : K)⁻¹ ≠ 1 := by norm_num
    obtain ⟨_, _, hspan⟩ := simple_not_sl2_delta_classification hnot hhalf_ne_one D.2 hD0
    obtain ⟨c, _, hc⟩ := hspan e
    exact ⟨c, Subtype.ext hc.symm⟩

/-- When `V` is not isomorphic to the adjoint module `g` of a finite-dimensional simple Lie algebra
`g ≄ sl (Fin 2) K` over an algebraically closed field of characteristic zero, the space of
`(2 : K)⁻¹`-derivations `g → V` is zero. -/
theorem simple_not_sl2_half_eq_bot_of_isEmpty_equiv
    (hnot : IsEmpty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    (hempty : IsEmpty (g ≃ₗ⁅K,g⁆ V)) :
    deltaDerivationSubmodule K g V (2 : K)⁻¹ = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Submodule.mem_bot]
  by_contra hDne
  have hhalf_ne_one : (2 : K)⁻¹ ≠ 1 := by norm_num
  exact hempty.false (simple_not_sl2_delta_classification hnot hhalf_ne_one hD hDne).2.1.some

end Classification

end Papers.arxiv_2211_06645
