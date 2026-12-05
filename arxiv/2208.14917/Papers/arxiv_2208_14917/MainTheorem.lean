module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.Disjoint
public import Papers.arxiv_2208_14917.CrystalExamples
public import Papers.arxiv_2208_14917.ShiftInvariance

import Mathlib.Algebra.Exact.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Varadhan Decomposition Theorem, Exact Sequence Splitting, and Non-Vacuity

Formalizes Section 4.1 and Theorem 4.3, Section 4.3 (proof of Theorem 4.3
and Remark 4.14 on the exact sequence and explicit splitting for shift-invariant closed uniform
forms), and concrete intended-domain non-vacuity theorems (`arXiv:2208.14917v1`).

## Main declarations

- `Papers.arxiv_2208_14917.invariantClosedUniformForms_eq_sup`:
  `\mathcal{C} = \mathcal{E} \sqcup \partial_X \mathcal{V}`.
- `Papers.arxiv_2208_14917.isCompl_invariantExact_shiftWeightDiff`,
  `Papers.arxiv_2208_14917.varadhanDecompositionEquiv`:
  complementarity `IsCompl ℰ (∂_X 𝒱)` inside `invariantClosedUniformForms` and linear isomorphism
  `𝒞 ≃ₗ[ℝ] ℰ × ∂_X 𝒱`.
- `Papers.arxiv_2208_14917.varadhanInclusion`, `varadhanInvDiff`, `varadhanCoboundary`,
  `varadhanExact_inclusion_invDiff`, `varadhanExact_invDiff_coboundary`,
  `varadhanCoboundary_surjective`, `varadhanCoboundary_comp_section`: Remark 4.14 exact sequence
  `0 → Consv^φ(S) → C⁰_unif(S^X)^G → Z¹_unif(S^X)^G → ⨁_{j=1}^d Consv^φ(S) → 0` and its section
  splitting via `conservedPowToShiftWeightDiff`.
- `Papers.arxiv_2208_14917.euclidean_simpleExclusion_nonvacuity`,
  `Papers.arxiv_2208_14917.euclidean_multiSpeciesExclusion_nonvacuity`,
  `Papers.arxiv_2208_14917.hexagonal_multiSpeciesExclusion_nonvacuity`:
  non-vacuity theorems on `euclideanCrystalLattice` and `hexagonalCrystalLattice` with
  `simpleExclusion` and `multiSpeciesExclusion`, including nontrivial forms in `ℰ` and `∂_X 𝒱`.
-/

@[expose] public section

universe u v w uS

namespace Papers.arxiv_2208_14917

open SymMultigraph PointedConfig Multiplicative

section MainTheorem

variable {S : Type uS} (I : Interaction S) (base : S)
  {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G)
  (Sp : FreePartSplitting G) {Λ₀ : Set L.toSymMultigraph.V}
  (hΛ₀ : IsFundamentalDomain L.toSymMultigraph L.action Λ₀)

private theorem const_mem_uniformFn (c : ℝ) :
    (fun _ : PointedConfig S base L.toSymMultigraph.V ↦ c) ∈ UniformFn base L.toSymMultigraph := by
  classical
  refine ⟨0, fun Λ hΛ ↦ funext fun σ ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ Λ, ∃ v ∈ Λ, u ≠ v := by
    by_contra! h
    apply hΛ
    rw [SymMultigraph.diam_def]
    simp only [Nat.cast_zero, iSup_le_iff]
    intro a ha b hb
    simp [h a ha b hb]
  rw [clusterCoeff_def]
  simp only [Pi.zero_apply]
  have hwn := Finset.notMem_erase u Λ
  rw [← Finset.insert_erase hu, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, ← Finset.sum_add_distrib]
    · refine Finset.sum_eq_zero fun Δ h ↦ ?_
      have huΔ : u ∉ Δ := fun m ↦ hwn (Finset.mem_powerset.mp h m)
      have hcard := Finset.card_le_card (Finset.mem_powerset.mp h)
      simp only [Finset.card_insert_of_notMem hwn, Finset.card_insert_of_notMem huΔ]
      rw [show (Λ.erase u).card + 1 - Δ.card = ((Λ.erase u).card - Δ.card) + 1 by omega,
        Nat.add_sub_add_right, pow_succ]
      ring
    · intro Δ₁ h₁ Δ₂ h₂ heq
      have h1 : u ∉ Δ₁ := fun m ↦ hwn (Finset.mem_powerset.mp h₁ m)
      have h2 : u ∉ Δ₂ := fun m ↦ hwn (Finset.mem_powerset.mp h₂ m)
      ext z
      by_cases hzu : z = u
      · subst hzu; exact ⟨fun hz ↦ absurd hz h1, fun hz ↦ absurd hz h2⟩
      · have := Finset.ext_iff.mp heq z
        simpa [Finset.mem_insert, hzu] using this
  · refine Finset.disjoint_left.mpr fun Δ h₁ h₂ ↦ ?_
    obtain ⟨Δ', _, rfl⟩ := Finset.mem_image.mp h₂
    exact hwn (Finset.mem_powerset.mp h₁ (Finset.mem_insert_self u Δ'))

private noncomputable def shiftToZero (f : UniformFn base L.toSymMultigraph) :
    UniformFnZero base L.toSymMultigraph :=
  ⟨f.1 - fun _ ↦ f.1 baseConfig,
    Submodule.sub_mem _ f.2 (const_mem_uniformFn base L (f.1 baseConfig)),
    sub_self (f.1 baseConfig)⟩

private theorem uniformDiffZero_shiftToZero (f : UniformFn base L.toSymMultigraph) :
    uniformDiffZero I base L.toSymMultigraph (shiftToZero base L f) =
      uniformDiff I base L.toSymMultigraph f :=
  Subtype.ext <| ConfigForm.ext fun ⟨η, e⟩ ↦ by
    change (f.1 (I.pointedTransition base L.toSymMultigraph η e) - f.1 baseConfig) -
        (f.1 η - f.1 baseConfig) =
      f.1 (I.pointedTransition base L.toSymMultigraph η e) - f.1 η
    ring

private theorem smul_gen_shift_mem_ker {ω : ClosedUniformForm I base L.toSymMultigraph}
    (hω : ω ∈ invariantClosedUniformForms I base L)
    (f : UniformFnZero base L.toSymMultigraph)
    (hf : uniformDiffZero I base L.toSymMultigraph f = ω) (j : Fin L.dim) :
    f - uniformFnZeroSMul L (Sp.gen j) f ∈
      LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) := by
  change uniformDiffZero I base L.toSymMultigraph (f - uniformFnZeroSMul L (Sp.gen j) f) = 0
  rw [map_sub, ← smul_uniformDiffZero L (Sp.gen j) f, hf, hω (Sp.gen j), sub_self]

/-- Every element of `𝒞 = Z¹_unif(S^X)^G` lies in `ℰ ⊔ ∂_X 𝒱`. -/
theorem invariantClosedUniformForms_le_sup (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    invariantClosedUniformForms I base L ≤
      invariantExactUniformForms I base L ⊔ shiftWeightDiffSubspace I base L Sp hΛ₀ := by
  classical
  have _ : Infinite L.toSymMultigraph.V := L.infinite_V
  intro ω hω
  obtain ⟨f₁, hf₁⟩ := surjective_uniformDiff L hIQ hsimp ω
  let f : UniformFnZero base L.toSymMultigraph := shiftToZero base L f₁
  have hf : uniformDiffZero I base L.toSymMultigraph f = ω :=
    (uniformDiffZero_shiftToZero I base L f₁).trans hf₁
  let eqKer := conservedEquivKerUniformDiffZero (S := S) (I := I) (base := base) L.isLocale hIQ
  let ζ : Fin L.dim → ConservedSubspace I base := fun j ↦
    eqKer.symm ⟨f - uniformFnZeroSMul L (Sp.gen j) f,
      smul_gen_shift_mem_ker I base L Sp hω f hf j⟩
  have hζ (j : Fin L.dim) :
      (f - uniformFnZeroSMul L (Sp.gen j) f).1 = conservedSum base L.toSymMultigraph.V (ζ j) := by
    have h := eqKer.apply_symm_apply
      ⟨f - uniformFnZeroSMul L (Sp.gen j) f, smul_gen_shift_mem_ker I base L Sp hω f hf j⟩
    exact congrArg (fun u : LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) ↦ u.1.1) h.symm
  let g : UniformFnZero base L.toSymMultigraph := f - shiftWeightSumMap I base L Sp hΛ₀ ζ
  have hg_gen (k : Fin L.dim) : uniformFnZeroSMul L (Sp.gen k) g = g := by
    rw [← sub_eq_zero]
    have hact_f : configFnSMul L (Sp.gen k) f.1 =
        f.1 - conservedSum base L.toSymMultigraph.V (ζ k) := by
      ext η
      have e := congrFun (hζ k) η
      simp only [AddSubgroupClass.coe_sub, coe_uniformFnZeroSMul, Pi.sub_apply,
        smul_configFn_apply] at e ⊢
      linarith
    have hact_A : configFnSMul L (Sp.gen k) (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
        (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 -
          conservedSum base L.toSymMultigraph.V (ζ k) := by
      rw [coe_shiftWeightSumMap]
      have hsm : configFnSMul L (Sp.gen k) (∑ j : Fin L.dim, shiftWeightFn Sp hΛ₀ j (ζ j)) =
          ∑ j : Fin L.dim, configFnSMul L (Sp.gen k) (shiftWeightFn Sp hΛ₀ j (ζ j)) := by
        ext η; simp [Finset.sum_apply]
      have hdiff : (∑ j : Fin L.dim, shiftWeightFn Sp hΛ₀ j (ζ j)) -
          configFnSMul L (Sp.gen k) (∑ j : Fin L.dim, shiftWeightFn Sp hΛ₀ j (ζ j)) =
          conservedSum base L.toSymMultigraph.V (ζ k) := by
        rw [hsm, ← Finset.sum_sub_distrib]
        have hterm (j : Fin L.dim) :
            shiftWeightFn Sp hΛ₀ j (ζ j) -
              configFnSMul L (Sp.gen k) (shiftWeightFn Sp hΛ₀ j (ζ j)) =
              if j = k then conservedSum base L.toSymMultigraph.V (ζ k) else 0 := by
          rw [shiftWeightFn_sub_smul_gen Sp hΛ₀ k j (ζ j)]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        simp_rw [hterm]
        simp
      ext η
      have e := congrFun hdiff η
      simp only [Pi.sub_apply, Finset.sum_apply] at e ⊢
      linarith
    apply Subtype.ext
    ext η
    change configFnSMul L (Sp.gen k) g.1 η - g.1 η = 0
    have ef := congrFun hact_f η
    have eA := congrFun hact_A η
    simp only [g, AddSubgroupClass.coe_sub, Pi.sub_apply, smul_configFn_apply] at ef eA ⊢
    linarith
  have hg_inv : g ∈ UniformFnZeroInv base L := by
    intro τ
    obtain ⟨t, ht_ord, _, hτ_eq⟩ := Sp.exists_torsion_decomp τ
    have hg_tors : ∀ h : G, IsOfFinOrder h → uniformFnZeroSMul L h g = g := by
      intro h hord
      obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
      have hker_h : f - uniformFnZeroSMul L h f ∈
          LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) := by
        change uniformDiffZero I base L.toSymMultigraph (f - uniformFnZeroSMul L h f) = 0
        rw [map_sub, ← smul_uniformDiffZero L h f, hf, hω h, sub_self]
      obtain ⟨ξh, hξh⟩ := eqKer.surjective ⟨_, hker_h⟩
      have hξh_fn : (f - uniformFnZeroSMul L h f).1 = conservedSum base L.toSymMultigraph.V ξh :=
        congrArg (fun u : LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) ↦ u.1.1)
          hξh.symm
      have hA_tors : configFnSMul L h (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
          (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 := by
        have hcoord0 : ∀ j : Fin L.dim, Sp.coordInt h j = 0 := by
          intro j
          let j' : Fin (Module.finrank ℤ (Additive G)) := j
          have hz : (n : ℤ) * Sp.coordInt h j' = 0 := by
            calc (n : ℤ) * Sp.coordInt h j'
                = Sp.coordInt (h ^ (n : ℤ)) j' := (Sp.coordInt_zpow h n j').symm
              _ = Sp.coordInt (h ^ n) j' := by rw [zpow_natCast]
              _ = Sp.coordInt 1 j' := by rw [hn]
              _ = 0 := Sp.coordInt_one j'
          exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn_pos.ne')
        rw [coe_shiftWeightSumMap]
        have hsm : configFnSMul L h (∑ j : Fin L.dim, shiftWeightFn Sp hΛ₀ j (ζ j)) =
            ∑ j : Fin L.dim, configFnSMul L h (shiftWeightFn Sp hΛ₀ j (ζ j)) := by
          ext η; simp [Finset.sum_apply]
        rw [hsm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub := shiftWeightFn_sub_smul Sp hΛ₀ h j (ζ j)
        rw [hcoord0 j, Int.cast_zero, zero_smul] at hsub
        exact (sub_eq_zero.mp hsub).symm
      have hg_diff_con : (g - uniformFnZeroSMul L h g).1 =
          conservedSum base L.toSymMultigraph.V ξh := by
        ext η
        have e1 := congrFun hξh_fn η
        have e2 := congrFun hA_tors η
        simp only [g, AddSubgroupClass.coe_sub, coe_uniformFnZeroSMul, Pi.sub_apply,
          smul_configFn_apply] at e1 e2 ⊢
        linarith
      have hg_shift (m : ℕ) : configFnSMul L (h ^ m) g.1 =
          g.1 - (m : ℝ) • conservedSum base L.toSymMultigraph.V ξh := by
        induction m with
        | zero => simp [smul_configFn_one]
        | succ m ih =>
            have hact1 : configFnSMul L h g.1 = g.1 - conservedSum base L.toSymMultigraph.V ξh := by
              ext η; have e := congrFun hg_diff_con η
              simp only [AddSubgroupClass.coe_sub, coe_uniformFnZeroSMul, Pi.sub_apply,
                smul_configFn_apply] at e ⊢
              linarith
            have hinv_con : ∀ φ : PointedConfig S base L.toSymMultigraph.V → ℝ,
                configFnSMul L h (configFnSMul L (h ^ m) φ) =
                  configFnSMul L (h ^ (m + 1)) φ := fun φ ↦ by
              rw [← smul_configFn_mul, ← pow_succ']
            rw [← hinv_con, ih, smul_configFn_sub, smul_configFn_smul, hact1,
              smul_configFn_conservedSum]
            ext η
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
            ring
      have hpow_n := hg_shift n
      rw [hn, smul_configFn_one] at hpow_n
      have hξh_zero : (n : ℝ) • conservedSum base L.toSymMultigraph.V ξh = 0 := by
        ext η
        have e := congrFun hpow_n η
        simp only [Pi.sub_apply, Pi.zero_apply] at e ⊢
        linarith
      have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hcon0 : conservedSum base L.toSymMultigraph.V ξh = 0 := by
        ext η
        have e := congrFun hξh_zero η
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e ⊢
        exact (mul_eq_zero.mp e).resolve_left hn_real
      rw [hcon0] at hg_diff_con
      exact (sub_eq_zero.mp (Subtype.ext hg_diff_con)).symm
    have hg_free : ∀ v : Multiplicative (Fin (Module.finrank ℤ (Additive G)) → ℤ),
        uniformFnZeroSMul L (Sp.basisEquiv v : G) g = g := by
      intro v
      have hadd : ∀ w : Fin (Module.finrank ℤ (Additive G)) → ℤ,
          uniformFnZeroSMul L (Sp.basisEquiv (ofAdd w) : G) g = g := by
        intro w
        have hw_prod : (Sp.basisEquiv (ofAdd w) : G) = ∏ j : Fin L.dim, (Sp.gen j) ^ (w j) := by
          have hw_single : ofAdd w =
              ∏ j : Fin (Module.finrank ℤ (Additive G)), (ofAdd (Pi.single j (1 : ℤ))) ^ (w j) := by
            apply toAdd.injective
            ext i
            rw [toAdd_ofAdd, toAdd_prod]
            simp [toAdd_zpow, toAdd_ofAdd, Pi.single_apply]
          calc (Sp.basisEquiv (ofAdd w) : G)
              = Sp.freeSubgrp.subtype
                  (Sp.basisEquiv (∏ j, (ofAdd (Pi.single j (1 : ℤ))) ^ (w j))) := by
                rw [hw_single]; rfl
            _ = ∏ j : Fin (Module.finrank ℤ (Additive G)),
                  (Sp.freeSubgrp.subtype
                    (Sp.basisEquiv (ofAdd (Pi.single j (1 : ℤ))))) ^ (w j) := by
                rw [map_prod, map_prod]
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                rw [map_zpow, map_zpow]
            _ = ∏ j : Fin L.dim, (Sp.gen j) ^ (w j) := by
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                let j' : Fin (Module.finrank ℤ (Additive G)) := j
                change (Sp.freeSubgrp.subtype (Sp.basisEquiv (ofAdd (Pi.single j' (1 : ℤ))))) ^
                    (w j') =
                  (Sp.gen j') ^ (w j')
                rw [Sp.basisEquiv_single]
                rfl
        have hg_zpow (k : Fin L.dim) (m : ℤ) :
            uniformFnZeroSMul L ((Sp.gen k) ^ m) g = g := by
          let k' : Fin (Module.finrank ℤ (Additive G)) := k
          have hgen_inv : uniformFnZeroSMul L (Sp.gen k')⁻¹ g = g := by
            apply Subtype.ext
            have h0 : configFnSMul L (Sp.gen k') g.1 = g.1 := congrArg Subtype.val (hg_gen k')
            have h1 := congrArg (configFnSMul L (Sp.gen k')⁻¹) h0
            rw [← smul_configFn_mul, inv_mul_cancel, smul_configFn_one] at h1
            exact h1.symm
          induction m using Int.induction_on with
          | zero =>
              apply Subtype.ext
              rw [zpow_zero, coe_uniformFnZeroSMul, smul_configFn_one]
          | succ m ih =>
              apply Subtype.ext
              rw [zpow_add, zpow_one, coe_uniformFnZeroSMul, smul_configFn_mul,
                ← coe_uniformFnZeroSMul L (Sp.gen k') g, hg_gen k']
              exact congrArg Subtype.val ih
          | pred m ih =>
              apply Subtype.ext
              rw [zpow_sub, zpow_one, coe_uniformFnZeroSMul, ← div_eq_mul_inv,
                div_eq_mul_inv, smul_configFn_mul,
                ← coe_uniformFnZeroSMul L (Sp.gen k')⁻¹ g, hgen_inv]
              exact congrArg Subtype.val ih
        have hg_finset : ∀ s : Finset (Fin L.dim),
            uniformFnZeroSMul L (∏ j ∈ s, (Sp.gen j) ^ (w j)) g = g := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
              apply Subtype.ext
              rw [Finset.prod_empty, coe_uniformFnZeroSMul, smul_configFn_one]
          | @insert a s ha ih =>
              apply Subtype.ext
              rw [Finset.prod_insert ha, coe_uniformFnZeroSMul, smul_configFn_mul,
                ← coe_uniformFnZeroSMul L (∏ j ∈ s, (Sp.gen j) ^ (w j)) g, ih,
                ← coe_uniformFnZeroSMul L ((Sp.gen a) ^ (w a)) g, hg_zpow a (w a)]
        rw [hw_prod]
        exact hg_finset Finset.univ
      simpa using hadd (toAdd v)
    apply Subtype.ext
    rw [hτ_eq, coe_uniformFnZeroSMul, smul_configFn_mul,
      ← coe_uniformFnZeroSMul L (Sp.basisEquiv (Sp.coordProj τ) : G) g, hg_free (Sp.coordProj τ),
      ← coe_uniformFnZeroSMul L t g, hg_tors t ht_ord]
  have hω_eq : ω = uniformDiffZero I base L.toSymMultigraph g +
      uniformDiffZero I base L.toSymMultigraph (shiftWeightSumMap I base L Sp hΛ₀ ζ) := by
    rw [← map_add, show g + shiftWeightSumMap I base L Sp hΛ₀ ζ = f from sub_add_cancel _ _, hf]
  rw [hω_eq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨g, hg_inv, rfl⟩)
    (Submodule.mem_sup_right ⟨shiftWeightSumMap I base L Sp hΛ₀ ζ, ⟨ζ, rfl⟩, rfl⟩)

/-- Decomposition identity `𝒞 = ℰ ⊔ ∂_X 𝒱` inside `ClosedUniformForm I base L.toSymMultigraph`. -/
theorem invariantClosedUniformForms_eq_sup (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    invariantClosedUniformForms I base L =
      invariantExactUniformForms I base L ⊔ shiftWeightDiffSubspace I base L Sp hΛ₀ :=
  le_antisymm (invariantClosedUniformForms_le_sup I base L Sp hΛ₀ hIQ hsimp)
    (sup_le (invariantExactUniformForms_le_invariantClosedUniformForms I base L)
      (shiftWeightDiffSubspace_le_invariantClosedUniformForms I base L Sp hΛ₀))

/-- Complementarity inside `invariantClosedUniformForms I base L`: `ℰ` and `∂_X 𝒱` are
complementary submodules of `𝒞`. -/
theorem isCompl_invariantExact_shiftWeightDiff (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    IsCompl
      ((invariantExactUniformForms I base L).comap (invariantClosedUniformForms I base L).subtype)
      ((shiftWeightDiffSubspace I base L Sp hΛ₀).comap
        (invariantClosedUniformForms I base L).subtype) := by
  have hdisj : Disjoint
      ((invariantExactUniformForms I base L).comap (invariantClosedUniformForms I base L).subtype)
      ((shiftWeightDiffSubspace I base L Sp hΛ₀).comap
        (invariantClosedUniformForms I base L).subtype) := by
    rw [disjoint_iff]
    ext ⟨ω, hω⟩
    simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : ω ∈ invariantExactUniformForms I base L ⊓
          shiftWeightDiffSubspace I base L Sp hΛ₀ := ⟨h1, h2⟩
      rw [invariantExact_inf_shiftWeightDiff_eq_bot I base L Sp hΛ₀ hIQ] at h0
      exact Subtype.ext h0
    · intro h
      have h0 : ω = 0 := congrArg Subtype.val h
      subst h0
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  have hcodisj : Codisjoint
      ((invariantExactUniformForms I base L).comap (invariantClosedUniformForms I base L).subtype)
      ((shiftWeightDiffSubspace I base L Sp hΛ₀).comap
        (invariantClosedUniformForms I base L).subtype) := by
    rw [codisjoint_iff]
    ext ⟨ω, hω⟩
    simp only [Submodule.mem_top, iff_true]
    have hsup : ω ∈ invariantExactUniformForms I base L ⊔
        shiftWeightDiffSubspace I base L Sp hΛ₀ :=
      (invariantClosedUniformForms_le_sup I base L Sp hΛ₀ hIQ hsimp) hω
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsup
    have huC : u ∈ invariantClosedUniformForms I base L :=
      invariantExactUniformForms_le_invariantClosedUniformForms I base L hu
    have hvC : v ∈ invariantClosedUniformForms I base L :=
      shiftWeightDiffSubspace_le_invariantClosedUniformForms I base L Sp hΛ₀ hv
    refine Submodule.mem_sup.mpr ⟨⟨u, huC⟩, hu, ⟨v, hvC⟩, hv, Subtype.ext huv⟩
  exact ⟨hdisj, hcodisj⟩

/-- Varadhan's decomposition: direct-sum `ℝ`-linear isomorphism `𝒞 ≃ₗ[ℝ] ℰ × ∂_X 𝒱`
(`Z¹_unif(S^X)^G ≃ₗ[ℝ] ∂_X(C⁰_unif(S^X)^G) × ∂_X 𝒱`). -/
noncomputable def varadhanDecompositionEquiv (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    invariantClosedUniformForms I base L ≃ₗ[ℝ]
      invariantExactUniformForms I base L × shiftWeightDiffSubspace I base L Sp hΛ₀ := by
  classical
  have _ : Infinite L.toSymMultigraph.V := L.infinite_V
  let toF : invariantExactUniformForms I base L × shiftWeightDiffSubspace I base L Sp hΛ₀ →ₗ[ℝ]
      invariantClosedUniformForms I base L :=
    { toFun p := ⟨p.1.1 + p.2.1, Submodule.add_mem _
        (invariantExactUniformForms_le_invariantClosedUniformForms I base L p.1.2)
        (shiftWeightDiffSubspace_le_invariantClosedUniformForms I base L Sp hΛ₀ p.2.2)⟩
      map_add' _ _ := Subtype.ext (by simp [add_add_add_comm])
      map_smul' r p := Subtype.ext (by simp [smul_add]) }
  refine (LinearEquiv.ofBijective toF ⟨?_, ?_⟩).symm
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hsum : (a₁.1 - a₂.1) + (b₁.1 - b₂.1) = 0 := by
      have heq := congrArg Subtype.val h
      change a₁.1 + b₁.1 = a₂.1 + b₂.1 at heq
      rw [← sub_eq_zero] at heq
      simpa only [sub_add_sub_comm] using heq
    have ha_mem : a₁.1 - a₂.1 ∈ invariantExactUniformForms I base L :=
      Submodule.sub_mem _ a₁.2 a₂.2
    have hb_mem : b₁.1 - b₂.1 ∈ shiftWeightDiffSubspace I base L Sp hΛ₀ :=
      Submodule.sub_mem _ b₁.2 b₂.2
    have heq_neg : a₁.1 - a₂.1 = -(b₁.1 - b₂.1) := eq_neg_of_add_eq_zero_left hsum
    have ha_in_inf : a₁.1 - a₂.1 ∈
        invariantExactUniformForms I base L ⊓ shiftWeightDiffSubspace I base L Sp hΛ₀ :=
      ⟨ha_mem, heq_neg ▸ Submodule.neg_mem _ hb_mem⟩
    rw [invariantExact_inf_shiftWeightDiff_eq_bot I base L Sp hΛ₀ hIQ] at ha_in_inf
    have ha0 : a₁.1 - a₂.1 = 0 := ha_in_inf
    have hb0 : b₁.1 - b₂.1 = 0 := by rw [ha0, zero_add] at hsum; exact hsum
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha0)) (Subtype.ext (sub_eq_zero.mp hb0))
  · rintro ⟨ω, hω⟩
    have hsup := invariantClosedUniformForms_le_sup I base L Sp hΛ₀ hIQ hsimp hω
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsup
    exact ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, Subtype.ext huv⟩

/-- Direct-sum decomposition `𝒞 ≃ₗ[ℝ] ℰ × (Fin L.dim → Consv^φ(S))` identifying `∂_X 𝒱`
with `⨁_{j=1}^d Consv^φ(S)`. -/
noncomputable def varadhanDecompositionConservedEquiv (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    invariantClosedUniformForms I base L ≃ₗ[ℝ]
      invariantExactUniformForms I base L × (Fin L.dim → ConservedSubspace I base) :=
  (varadhanDecompositionEquiv I base L Sp hΛ₀ hIQ hsimp).trans
    ((LinearEquiv.refl ℝ _).prodCongr
      (conservedPowEquivShiftWeightDiffSubspace I base L Sp hΛ₀ hIQ).symm)

end MainTheorem

section ExactSequenceRemark

variable {S : Type uS} (I : Interaction S) (base : S)
  {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G)
  (Sp : FreePartSplitting G) {Λ₀ : Set L.toSymMultigraph.V}
  (hΛ₀ : IsFundamentalDomain L.toSymMultigraph L.action Λ₀)

/-- Inclusion `Consv^φ(S) →ₗ[ℝ] C⁰_unif(S^X)^G` sending `ξ` to `ξ_X`. -/
noncomputable def varadhanInclusion :
    ConservedSubspace I base →ₗ[ℝ] UniformFnZeroInv base L where
  toFun ξ :=
    ⟨⟨conservedSum base L.toSymMultigraph.V ξ,
        conservedSum_mem_uniformFnZero base L.toSymMultigraph ξ⟩,
      fun g ↦ Subtype.ext (smul_configFn_conservedSum L g ξ)⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| funext fun η ↦ by
    simp [conservedSum_def, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| funext fun η ↦ by
    simp [conservedSum_def, Finset.mul_sum]

/-- Invariant differential `∂_X : C⁰_unif(S^X)^G →ₗ[ℝ] Z¹_unif(S^X)^G`. -/
noncomputable def varadhanInvDiff :
    UniformFnZeroInv base L →ₗ[ℝ] invariantClosedUniformForms I base L where
  toFun f := ⟨uniformDiffZero I base L.toSymMultigraph f.1,
    fun g ↦ by rw [smul_uniformDiffZero, f.2 g]⟩
  map_add' _ _ := Subtype.ext (map_add (uniformDiffZero I base L.toSymMultigraph) _ _)
  map_smul' r _ := Subtype.ext (map_smul (uniformDiffZero I base L.toSymMultigraph) r _)

/-- Group-cohomology connecting homomorphism `δ : Z¹_unif(S^X)^G →ₗ[ℝ] ⨁_{j=1}^d Consv^φ(S)`
satisfying `δ(ω)_j = (1 - σ_j) f_ω` for any `f_ω ∈ C⁰_unif(S^X)` with `∂_X f_ω = ω`, implemented
linearly by sending `ω = ∂_X g + ∑_j ∂_X 𝔄^j_{ζ_j}` to `ζ`. -/
noncomputable def varadhanCoboundary (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    invariantClosedUniformForms I base L →ₗ[ℝ] (Fin L.dim → ConservedSubspace I base) :=
  LinearMap.snd ℝ (invariantExactUniformForms I base L) (Fin L.dim → ConservedSubspace I base) ∘ₗ
    (varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp).toLinearMap

/-- Canonical section `⨁_{j=1}^d Consv^φ(S) →ₗ[ℝ] Z¹_unif(S^X)^G` given by
`(ζ₁, …, ζ_d) ↦ ∑_j ∂_X 𝔄^j_{ζ_j}`. -/
noncomputable def varadhanSection :
    (Fin L.dim → ConservedSubspace I base) →ₗ[ℝ] invariantClosedUniformForms I base L where
  toFun ζ := ⟨(conservedPowToShiftWeightDiff I base L Sp hΛ₀ ζ).1,
    shiftWeightDiffSubspace_le_invariantClosedUniformForms I base L Sp hΛ₀
      (conservedPowToShiftWeightDiff I base L Sp hΛ₀ ζ).2⟩
  map_add' ζ₁ ζ₂ := Subtype.ext <|
    congrArg (fun u : shiftWeightDiffSubspace I base L Sp hΛ₀ ↦ u.1)
      (map_add (conservedPowToShiftWeightDiff I base L Sp hΛ₀) ζ₁ ζ₂)
  map_smul' r ζ := Subtype.ext <|
    congrArg (fun u : shiftWeightDiffSubspace I base L Sp hΛ₀ ↦ u.1)
      (map_smul (conservedPowToShiftWeightDiff I base L Sp hΛ₀) r ζ)

/-- Characterization of `varadhanCoboundary`: for any `f ∈ C⁰_unif(S^X)` with `∂_X f = ω`,
`conservedSum base L.toSymMultigraph.V (δ ω j) = f - σ_j • f`. -/
theorem varadhanCoboundary_spec (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) (ω : invariantClosedUniformForms I base L)
    (f : UniformFnZero base L.toSymMultigraph)
    (hf : uniformDiffZero I base L.toSymMultigraph f = ω.1) (j : Fin L.dim) :
    conservedSum base L.toSymMultigraph.V
        (varadhanCoboundary I base L Sp hΛ₀ hIQ hsimp ω j) =
      (f - uniformFnZeroSMul L (Sp.gen j) f).1 := by
  have _ : Infinite L.toSymMultigraph.V := L.infinite_V
  let eqDec := varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp
  let u := (eqDec ω).1
  let ζ := (eqDec ω).2
  have hω_sum : ω.1 = u.1 +
      uniformDiffZero I base L.toSymMultigraph (shiftWeightSumMap I base L Sp hΛ₀ ζ) := by
    have hinv := (varadhanDecompositionEquiv I base L Sp hΛ₀ hIQ hsimp).symm_apply_apply ω
    have hval := congrArg Subtype.val hinv
    have hright : ((conservedPowEquivShiftWeightDiffSubspace I base L Sp hΛ₀ hIQ) ζ).1 =
        uniformDiffZero I base L.toSymMultigraph (shiftWeightSumMap I base L Sp hΛ₀ ζ) := rfl
    change _ = ω.1 at hval
    rw [← hval]
    have hsub : (varadhanDecompositionEquiv I base L Sp hΛ₀ hIQ hsimp ω).2 =
        conservedPowEquivShiftWeightDiffSubspace I base L Sp hΛ₀ hIQ ζ := by
      simp [ζ, eqDec, varadhanDecompositionConservedEquiv]
    change u.1 + (varadhanDecompositionEquiv I base L Sp hΛ₀ hIQ hsimp ω).2.1 = _
    rw [hsub, hright]
  obtain ⟨g, hg_inv, hg_diff⟩ := u.2
  have hdiff0 : uniformDiffZero I base L.toSymMultigraph
      (f - (g + shiftWeightSumMap I base L Sp hΛ₀ ζ)) = 0 := by
    rw [map_sub, map_add, hf, hg_diff, hω_sum, sub_self]
  let eqKer := conservedEquivKerUniformDiffZero (S := S) (I := I) (base := base) L.isLocale hIQ
  obtain ⟨ξ, hξ⟩ := eqKer.surjective ⟨_, hdiff0⟩
  have hfn : (f - (g + shiftWeightSumMap I base L Sp hΛ₀ ζ)).1 =
      conservedSum base L.toSymMultigraph.V ξ :=
    congrArg (fun x : LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) ↦ x.1.1) hξ.symm
  have hf_eq : f.1 = g.1 + (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 +
      conservedSum base L.toSymMultigraph.V ξ := by
    ext η
    have e := congrFun hfn η
    change f.1 η - (g.1 η + (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 η) =
      conservedSum base L.toSymMultigraph.V ξ η at e
    change f.1 η = g.1 η + (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 η +
      conservedSum base L.toSymMultigraph.V ξ η
    linarith
  have hg_act : configFnSMul L (Sp.gen j) g.1 = g.1 := congrArg Subtype.val (hg_inv (Sp.gen j))
  have hA_diff : (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 -
      configFnSMul L (Sp.gen j) (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
      conservedSum base L.toSymMultigraph.V (ζ j) := by
    rw [coe_shiftWeightSumMap]
    have hsm : configFnSMul L (Sp.gen j) (∑ i : Fin L.dim, shiftWeightFn Sp hΛ₀ i (ζ i)) =
        ∑ i : Fin L.dim, configFnSMul L (Sp.gen j) (shiftWeightFn Sp hΛ₀ i (ζ i)) := by
      ext η; simp [Finset.sum_apply]
    rw [hsm, ← Finset.sum_sub_distrib]
    have hterm (i : Fin L.dim) :
        shiftWeightFn Sp hΛ₀ i (ζ i) -
          configFnSMul L (Sp.gen j) (shiftWeightFn Sp hΛ₀ i (ζ i)) =
          if i = j then conservedSum base L.toSymMultigraph.V (ζ j) else 0 := by
      rw [shiftWeightFn_sub_smul_gen Sp hΛ₀ j i (ζ i)]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hterm]; simp
  change conservedSum base L.toSymMultigraph.V (ζ j) = _
  ext η
  have eA := congrFun hA_diff η
  have exi := smul_conservedSum L (Sp.gen j)⁻¹ ξ η
  simp only [Pi.sub_apply, smul_configFn_apply] at eA
  simp only [AddSubgroupClass.coe_sub, coe_uniformFnZeroSMul, Pi.sub_apply, smul_configFn_apply]
  have e1 := congrFun hf_eq η
  have e2 := congrFun hf_eq (pointedConfigSMul L (Sp.gen j)⁻¹ η)
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2]
  have hgt : g.1 (pointedConfigSMul L (Sp.gen j)⁻¹ η) = g.1 η := congrFun hg_act η
  have hxit : conservedSum base L.toSymMultigraph.V ξ (pointedConfigSMul L (Sp.gen j)⁻¹ η) =
      conservedSum base L.toSymMultigraph.V ξ η := exi
  linarith

/-- Injectivity of `varadhanInclusion : Consv^φ(S) →ₗ[ℝ] C⁰_unif(S^X)^G`. -/
theorem varadhanInclusion_injective :
    Function.Injective (varadhanInclusion I base L) := fun _ _ h ↦
  have _ : Nonempty L.toSymMultigraph.V := L.isConnected.1
  conservedSum_injective base L.toSymMultigraph.V
    (congrArg (fun u : UniformFnZeroInv base L ↦ u.1.1) h)

/-- Exactness at `C⁰_unif(S^X)^G`: `ker ∂_X = range varadhanInclusion`. -/
theorem varadhanExact_inclusion_invDiff (hIQ : I.IsIrreduciblyQuantified base) :
    Function.Exact (varadhanInclusion I base L) (varadhanInvDiff I base L) := by
  have _ : Infinite L.toSymMultigraph.V := L.infinite_V
  rw [LinearMap.exact_iff]
  ext f
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    have hker : f.1 ∈ LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) :=
      congrArg Subtype.val hf
    obtain ⟨ξ, hξ⟩ := (conservedEquivKerUniformDiffZero L.isLocale hIQ).surjective ⟨f.1, hker⟩
    exact ⟨ξ, Subtype.ext (congrArg (fun u : LinearMap.ker _ ↦ u.1) hξ)⟩
  · rintro ⟨ξ, rfl⟩
    exact Subtype.ext (Subtype.ext (formDiff_conservedSum_eq_zero ξ))

/-- Exactness at `Z¹_unif(S^X)^G`: `ker δ = ℰ = range varadhanInvDiff`. -/
theorem varadhanExact_invDiff_coboundary (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    Function.Exact (varadhanInvDiff I base L)
      (varadhanCoboundary I base L Sp hΛ₀ hIQ hsimp) := by
  rw [LinearMap.exact_iff]
  ext ⟨ω, hω⟩
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hδ
    let eqDec := varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp
    have h0 : eqDec ⟨ω, hω⟩ = ((eqDec ⟨ω, hω⟩).1, 0) := Prod.ext rfl hδ
    have h1 := congrArg eqDec.symm h0
    rw [LinearEquiv.symm_apply_apply] at h1
    obtain ⟨g, hg_inv, hg_diff⟩ := (eqDec ⟨ω, hω⟩).1.2
    refine ⟨⟨g, hg_inv⟩, ?_⟩
    apply Subtype.ext
    have hval := congrArg Subtype.val h1.symm
    have hsymm_eq : (eqDec.symm ((eqDec ⟨ω, hω⟩).1, 0) :
        ClosedUniformForm I base L.toSymMultigraph) =
        (eqDec ⟨ω, hω⟩).1.1 +
          ((conservedPowEquivShiftWeightDiffSubspace I base L Sp hΛ₀ hIQ) 0).1 := rfl
    change (eqDec.symm ((eqDec ⟨ω, hω⟩).1, 0) :
      ClosedUniformForm I base L.toSymMultigraph) = ω at hval
    rw [hsymm_eq, map_zero, Submodule.coe_zero, add_zero] at hval
    exact hg_diff.trans hval
  · rintro ⟨⟨g, hg_inv⟩, hgw⟩
    let p : invariantExactUniformForms I base L × (Fin L.dim → ConservedSubspace I base) :=
      (⟨uniformDiffZero I base L.toSymMultigraph g, ⟨g, hg_inv, rfl⟩⟩, 0)
    have hp : (varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp).symm p = ⟨ω, hω⟩ := by
      apply Subtype.ext
      change (uniformDiffZero I base L.toSymMultigraph g) +
          ((conservedPowEquivShiftWeightDiffSubspace I base L Sp hΛ₀ hIQ) 0).1 = ω
      rw [map_zero, Submodule.coe_zero, add_zero]
      exact congrArg Subtype.val hgw
    have h_app := congrArg (varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp) hp.symm
    rw [LinearEquiv.apply_symm_apply] at h_app
    change (varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp ⟨ω, hω⟩).2 = 0
    rw [h_app]

/-- Splitting property `δ ∘ varadhanSection = id` on `⨁_{j=1}^d Consv^φ(S)`. -/
theorem varadhanCoboundary_comp_section (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    (varadhanCoboundary I base L Sp hΛ₀ hIQ hsimp).comp (varadhanSection I base L Sp hΛ₀) =
      LinearMap.id := by
  apply LinearMap.ext
  intro ζ
  funext j
  change varadhanCoboundary I base L Sp hΛ₀ hIQ hsimp (varadhanSection I base L Sp hΛ₀ ζ) j = ζ j
  let p : invariantExactUniformForms I base L × (Fin L.dim → ConservedSubspace I base) := (0, ζ)
  have hp : (varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp).symm p =
      varadhanSection I base L Sp hΛ₀ ζ := by
    apply Subtype.ext
    change (0 : ClosedUniformForm I base L.toSymMultigraph) +
        (conservedPowEquivShiftWeightDiffSubspace I base L Sp hΛ₀ hIQ ζ).1 =
      (conservedPowToShiftWeightDiff I base L Sp hΛ₀ ζ).1
    rw [zero_add]; rfl
  have h_app := congrArg (varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp) hp.symm
  rw [LinearEquiv.apply_symm_apply] at h_app
  change (varadhanDecompositionConservedEquiv I base L Sp hΛ₀ hIQ hsimp
    (varadhanSection I base L Sp hΛ₀ ζ)).2 j = ζ j
  rw [h_app]

/-- Surjectivity of `varadhanCoboundary : Z¹_unif(S^X)^G →ₗ[ℝ] ⨁_{j=1}^d Consv^φ(S)`. -/
theorem varadhanCoboundary_surjective (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    Function.Surjective (varadhanCoboundary I base L Sp hΛ₀ hIQ hsimp) := fun ζ ↦
  ⟨varadhanSection I base L Sp hΛ₀ ζ,
    congrArg (fun f ↦ f ζ) (varadhanCoboundary_comp_section I base L Sp hΛ₀ hIQ hsimp)⟩

end ExactSequenceRemark

section NonVacuity

private theorem singletonOriginDomain (d : ℕ) (hd : 0 < d) :
    IsFundamentalDomain (euclideanCrystalLattice d hd).toSymMultigraph
      (euclideanCrystalLattice d hd).action {(0 : Fin d → ℤ)} := by
  let L := euclideanCrystalLattice d hd
  let z0 : L.toSymMultigraph.V := (0 : Fin d → ℤ)
  refine ⟨fun x hx y hy ↦ by subst hx hy; exact ⟨.nil, fun _ h ↦ by cases h⟩, ⟨z0, rfl⟩,
    fun x ↦ ⟨ofAdd (x : Fin d → ℤ), ⟨z0, rfl, funext fun i ↦ by
      change toAdd (ofAdd (x : Fin d → ℤ)) i + (0 : ℤ) = (x : Fin d → ℤ) i
      simp⟩, fun g ⟨y, hy, hyg⟩ ↦ by
        subst hy
        have hyg' : toAdd g + (0 : Fin d → ℤ) = (x : Fin d → ℤ) := hyg
        rw [add_zero] at hyg'
        exact toAdd.injective (hyg'.trans (toAdd_ofAdd _).symm)⟩⟩

private noncomputable def pairInteractionFn {d : ℕ} (hd : 0 < d) :
    PointedConfig (Fin 2) 0 (euclideanCrystalLattice d hd).toSymMultigraph.V → ℝ :=
  fun η ↦ ∑ x ∈ η.support, if η x = 1 ∧ η (fun i ↦ x i + if i.1 = 0 then 1 else 0) = 1
    then (1 : ℝ) else 0

private lemma pairInteractionFn_eq_sum_of_subset {d : ℕ} (hd : 0 < d)
    (η : PointedConfig (Fin 2) 0 (euclideanCrystalLattice d hd).toSymMultigraph.V)
    {U : Finset (euclideanCrystalLattice d hd).toSymMultigraph.V} (hU : η.support ⊆ U) :
    pairInteractionFn hd η =
      ∑ x ∈ U, if η x = 1 ∧ η (fun i ↦ x i + if i.1 = 0 then 1 else 0) = 1
        then (1 : ℝ) else 0 := by
  rw [pairInteractionFn]
  refine Finset.sum_subset hU fun x _ hx ↦ ?_
  have hx0 : η x = 0 := not_ne_iff.mp (mt mem_support.mpr hx)
  simp [hx0]

private lemma pairInteractionFn_mem_uniformFnZero {d : ℕ} (hd : 0 < d) :
    pairInteractionFn hd ∈
      UniformFnZero (0 : Fin 2) (euclideanCrystalLattice d hd).toSymMultigraph := by
  classical
  refine ⟨⟨1, fun Λ hΛ ↦ funext fun σ ↦ ?_⟩, by simp [pairInteractionFn]⟩
  let η₀ := extendFinset (0 : Fin 2) Λ σ
  have hsupp_sub : ∀ Δ ∈ Λ.powerset, (η₀.restrict ↑Δ).support ⊆ Λ := fun Δ hΔ x hx ↦
    Finset.mem_powerset.mp hΔ (by
      by_contra hxΔ
      rw [mem_support, PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hxΔ)] at hx
      exact hx rfl)
  rw [clusterCoeff_def]
  have hsub : ∀ Δ ∈ Λ.powerset,
      (-1 : ℝ) ^ (Λ.card - Δ.card) * pairInteractionFn hd (η₀.restrict ↑Δ) =
        ∑ x ∈ Λ, (-1 : ℝ) ^ (Λ.card - Δ.card) *
          (if (η₀.restrict ↑Δ) x = 1 ∧
            (η₀.restrict ↑Δ) (fun i ↦ x i + if i.1 = 0 then 1 else 0) = 1
          then (1 : ℝ) else 0) := fun Δ hΔ ↦ by
    rw [pairInteractionFn_eq_sum_of_subset hd (η₀.restrict ↑Δ) (hsupp_sub Δ hΔ), Finset.mul_sum]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  let x' : (euclideanCrystalLattice d hd).toSymMultigraph.V :=
    fun i ↦ (x : Fin d → ℤ) i + if i.1 = 0 then 1 else 0
  have hdiam_not : ∃ w ∈ Λ, w ≠ x ∧ w ≠ x' := by
    by_contra! h
    apply hΛ
    rw [SymMultigraph.diam_def]
    refine iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ ?_
    have hed : (euclideanCrystalLattice d hd).toSymMultigraph.edist a b =
        ((∑ i : Fin d, Int.natAbs ((a : Fin d → ℤ) i - (b : Fin d → ℤ) i) : ℕ) : ℕ∞) :=
      edist_euclideanMultigraph (a : Fin d → ℤ) (b : Fin d → ℤ)
    rw [hed]
    have hstep1 : ∑ i : Fin d, Int.natAbs ((x : Fin d → ℤ) i - (x' : Fin d → ℤ) i) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [x']
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        simp [x', hi0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h1 : a = x ∨ a = x' :=
      if hax : a = x then Or.inl hax else Or.inr (h a ha hax)
    have h2 : b = x ∨ b = x' :=
      if hbx : b = x then Or.inl hbx else Or.inr (h b hb hbx)
    have hswap : ∑ i : Fin d, Int.natAbs ((x' : Fin d → ℤ) i - (x : Fin d → ℤ) i) = 1 := by
      have hsub : ∀ i : Fin d, Int.natAbs ((x' : Fin d → ℤ) i - (x : Fin d → ℤ) i) =
          Int.natAbs ((x : Fin d → ℤ) i - (x' : Fin d → ℤ) i) := fun i ↦ by
        rw [← Int.natAbs_neg, neg_sub]
      rw [Finset.sum_congr rfl fun i _ ↦ hsub i, hstep1]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · simp only [sub_self, Int.natAbs_zero, Finset.sum_const_zero, Nat.cast_zero, zero_le]
    · exact_mod_cast hstep1.le
    · exact_mod_cast hswap.le
    · simp only [sub_self, Int.natAbs_zero, Finset.sum_const_zero, Nat.cast_zero, zero_le]
  obtain ⟨w, hw, hwx, hwx'⟩ := hdiam_not
  have hwn := Finset.notMem_erase w Λ
  rw [← Finset.insert_erase hw, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, ← Finset.sum_add_distrib]
    · refine Finset.sum_eq_zero fun Δ h ↦ ?_
      have hwΔ : w ∉ Δ := fun m ↦ hwn (Finset.mem_powerset.mp h m)
      have hcard := Finset.card_le_card (Finset.mem_powerset.mp h)
      have hx_eq : (η₀.restrict ↑(insert w Δ)) x = (η₀.restrict ↑Δ) x := by
        by_cases hxΔ : x ∈ Δ
        · have hx1 : x ∈ insert w Δ := Finset.mem_insert_of_mem hxΔ
          rw [PointedConfig.restrict_apply_of_mem _ (Finset.mem_coe.mpr hx1),
            PointedConfig.restrict_apply_of_mem _ (Finset.mem_coe.mpr hxΔ)]
        · have hx1 : x ∉ insert w Δ := fun hm ↦
            (Finset.mem_insert.mp hm).elim (fun hxw ↦ hwx hxw.symm) hxΔ
          rw [PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hx1),
            PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hxΔ)]
      have hx'_eq : (η₀.restrict ↑(insert w Δ)) x' = (η₀.restrict ↑Δ) x' := by
        by_cases hxΔ : x' ∈ Δ
        · have hx1 : x' ∈ insert w Δ := Finset.mem_insert_of_mem hxΔ
          rw [PointedConfig.restrict_apply_of_mem _ (Finset.mem_coe.mpr hx1),
            PointedConfig.restrict_apply_of_mem _ (Finset.mem_coe.mpr hxΔ)]
        · have hx1 : x' ∉ insert w Δ := fun hm ↦
            (Finset.mem_insert.mp hm).elim (fun hxw ↦ hwx' hxw.symm) hxΔ
          rw [PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hx1),
            PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hxΔ)]
      change (-1 : ℝ) ^ ((insert w (Λ.erase w)).card - Δ.card) *
          (if (η₀.restrict ↑Δ) x = 1 ∧ (η₀.restrict ↑Δ) x' = 1 then (1 : ℝ) else 0) +
        (-1 : ℝ) ^ ((insert w (Λ.erase w)).card - (insert w Δ).card) *
          (if (η₀.restrict ↑(insert w Δ)) x = 1 ∧ (η₀.restrict ↑(insert w Δ)) x' = 1
          then (1 : ℝ) else 0) = 0
      rw [Finset.card_insert_of_notMem hwn, Finset.card_insert_of_notMem hwΔ, hx_eq, hx'_eq,
        show (Λ.erase w).card + 1 - Δ.card = ((Λ.erase w).card - Δ.card) + 1 by omega,
        Nat.add_sub_add_right, pow_succ]
      ring
    · intro Δ₁ h₁ Δ₂ h₂ heq
      have h1 : w ∉ Δ₁ := fun m ↦ hwn (Finset.mem_powerset.mp h₁ m)
      have h2 : w ∉ Δ₂ := fun m ↦ hwn (Finset.mem_powerset.mp h₂ m)
      ext z
      by_cases hzw : z = w
      · subst hzw; exact ⟨fun hz ↦ absurd hz h1, fun hz ↦ absurd hz h2⟩
      · have := Finset.ext_iff.mp heq z
        simpa [Finset.mem_insert, hzw] using this
  · refine Finset.disjoint_left.mpr fun Δ h₁ h₂ ↦ ?_
    obtain ⟨Δ', _, rfl⟩ := Finset.mem_image.mp h₂
    exact hwn (Finset.mem_powerset.mp h₁ (Finset.mem_insert_self w Δ'))

private lemma pairInteractionFn_smul {d : ℕ} (hd : 0 < d)
    (g : Multiplicative (Fin d → ℤ)) :
    configFnSMul (euclideanCrystalLattice d hd) g (pairInteractionFn hd) =
      pairInteractionFn hd := by
  classical
  funext η
  change pairInteractionFn hd (pointedConfigSMul (euclideanCrystalLattice d hd) g⁻¹ η) =
    pairInteractionFn hd η
  rw [pairInteractionFn, pairInteractionFn, support_smul_pointedConfig, Finset.sum_image]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy1 : pointedConfigSMul (euclideanCrystalLattice d hd) g⁻¹ η
        ((euclideanCrystalLattice d hd).action g⁻¹ • y) = η y := by
      rw [smul_pointedConfig_apply, _root_.inv_inv, ← mul_smul, ← map_mul, mul_inv_cancel,
        map_one, one_smul]
    let y' : (euclideanCrystalLattice d hd).toSymMultigraph.V :=
      fun i ↦ (y : Fin d → ℤ) i + if i.1 = 0 then 1 else 0
    have hy2 : (fun i ↦ ((euclideanCrystalLattice d hd).action g⁻¹ • y : Fin d → ℤ) i +
        if i.1 = 0 then 1 else 0) =
        (euclideanCrystalLattice d hd).action g⁻¹ • y' := by
      ext i
      change (toAdd g⁻¹ i + (y : Fin d → ℤ) i) + (if i.1 = 0 then 1 else 0) =
        toAdd g⁻¹ i + ((y : Fin d → ℤ) i + if i.1 = 0 then 1 else 0)
      ring
    have hy3 : pointedConfigSMul (euclideanCrystalLattice d hd) g⁻¹ η
        ((euclideanCrystalLattice d hd).action g⁻¹ • y') = η y' := by
      rw [smul_pointedConfig_apply, _root_.inv_inv, ← mul_smul, ← map_mul, mul_inv_cancel,
        map_one, one_smul]
    change (if pointedConfigSMul (euclideanCrystalLattice d hd) g⁻¹ η
          ((euclideanCrystalLattice d hd).action g⁻¹ • y) = 1 ∧
        pointedConfigSMul (euclideanCrystalLattice d hd) g⁻¹ η
          (fun i ↦ ((euclideanCrystalLattice d hd).action g⁻¹ • y : Fin d → ℤ) i +
            if i.1 = 0 then 1 else 0) = 1
      then (1 : ℝ) else 0) =
      if η y = 1 ∧ η y' = 1 then 1 else 0
    rw [hy1, hy2, hy3]
  · intro y₁ _ y₂ _ hy
    have hy' := congrArg (fun z ↦ (euclideanCrystalLattice d hd).action g • z) hy
    dsimp only at hy'
    simpa only [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] using hy'

private lemma pairInteractionFn_diff_ne_zero {d : ℕ} (hd : 0 < d) :
    uniformDiffZero simpleExclusion (0 : Fin 2) (euclideanCrystalLattice d hd).toSymMultigraph
      ⟨pairInteractionFn hd, pairInteractionFn_mem_uniformFnZero hd⟩ ≠ 0 := by
  classical
  intro h0
  let L := euclideanCrystalLattice d hd
  let z0 : L.toSymMultigraph.V := (0 : Fin d → ℤ)
  let e1 : L.toSymMultigraph.V := fun i ↦ if i.1 = 0 then 1 else 0
  let e2 : L.toSymMultigraph.V := fun i ↦ if i.1 = 0 then 2 else 0
  let e3 : L.toSymMultigraph.V := fun i ↦ if i.1 = 0 then 3 else 0
  let η : PointedConfig (Fin 2) 0 L.toSymMultigraph.V :=
    ⟨fun x ↦ if x = z0 ∨ x = e2 then 1 else 0, by
      refine (Set.finite_singleton z0 |>.union (Set.finite_singleton e2)).subset fun x hx ↦ ?_
      by_contra h
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
      exact hx (ite_eq_right_iff.mpr fun hdisj ↦ (hdisj.elim h.1 h.2).elim)⟩
  have he_cond : ∑ i : Fin d, Int.natAbs ((e1 : Fin d → ℤ) i - (e2 : Fin d → ℤ) i) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e1, e2]
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [e1, e2, hi0]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let edge : L.toSymMultigraph.E := ⟨(e1, e2), he_cond⟩
  have hval := congrArg (fun ω : ClosedUniformForm simpleExclusion 0 L.toSymMultigraph ↦
    ω.1 (η, edge)) h0
  change pairInteractionFn hd (simpleExclusion.pointedTransition 0 L.toSymMultigraph η edge) -
    pairInteractionFn hd η = 0 at hval
  have he12 : e1 ≠ e2 := fun h ↦ by
    have := congrFun h ⟨0, hd⟩; simp [e1, e2] at this
  have hz0e1 : z0 ≠ e1 := fun h ↦ by
    have := congrFun h ⟨0, hd⟩; simp [z0, e1] at this
  have hz0e2 : z0 ≠ e2 := fun h ↦ by
    have := congrFun h ⟨0, hd⟩; simp [z0, e2] at this
  have hz0e3 : z0 ≠ e3 := fun h ↦ by
    have := congrFun h ⟨0, hd⟩; simp [z0, e3] at this
  have he2e3 : e2 ≠ e3 := fun h ↦ by
    have := congrFun h ⟨0, hd⟩; simp [e2, e3] at this
  have hη_supp : η.support = ({z0, e2} : Finset L.toSymMultigraph.V) := by
    ext x
    rw [mem_support]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hx1 : x = z0 <;> by_cases hx2 : x = e2 <;> simp [η, hx1, hx2]
  have h1_step : (fun i ↦ (z0 : Fin d → ℤ) i + if i.1 = 0 then 1 else 0) = e1 := by
    ext i; simp [z0, e1]
  have h2_step : (fun i ↦ (e2 : Fin d → ℤ) i + if i.1 = 0 then 1 else 0) = e3 := by
    ext i; by_cases hi : i.1 = 0 <;> simp [e2, e3, hi]
  have h12_step : (fun i ↦ (e1 : Fin d → ℤ) i + if i.1 = 0 then 1 else 0) = e2 := by
    ext i; by_cases hi : i.1 = 0 <;> simp [e1, e2, hi]
  have hη_val : pairInteractionFn hd η = 0 := by
    rw [pairInteractionFn, hη_supp, Finset.sum_pair hz0e2]
    change (if η z0 = 1 ∧ η (fun i ↦ (z0 : Fin d → ℤ) i + if i.1 = 0 then 1 else 0) = 1
          then (1 : ℝ) else 0) +
        (if η e2 = 1 ∧ η (fun i ↦ (e2 : Fin d → ℤ) i + if i.1 = 0 then 1 else 0) = 1
          then (1 : ℝ) else 0) = 0
    have hη_e1 : η e1 = 0 := ite_eq_right_iff.mpr fun h ↦ (h.elim hz0e1.symm he12).elim
    have hη_e3 : η e3 = 0 := ite_eq_right_iff.mpr fun h ↦ (h.elim hz0e3.symm he2e3.symm).elim
    rw [h1_step, h2_step, hη_e1, hη_e3]
    simp
  let η' := simpleExclusion.pointedTransition 0 L.toSymMultigraph η edge
  have hη'_fn : ∀ x : L.toSymMultigraph.V, η' x = η (Equiv.swap e1 e2 x) := fun x ↦ by
    change (simpleExclusion.transition L.toSymMultigraph η edge) x = _
    rw [simpleExclusion_def, multiSpeciesExclusion_transition]
    change η ((@Equiv.swap L.toSymMultigraph.V (Classical.decEq _) e1 e2) x) =
      η ((@Equiv.swap L.toSymMultigraph.V inferInstance e1 e2) x)
    by_cases h1 : x = e1
    · subst h1
      have ha : (@Equiv.swap L.toSymMultigraph.V (Classical.decEq _) e1 e2) e1 = e2 :=
        @Equiv.swap_apply_left _ (Classical.decEq _) e1 e2
      have hb : (@Equiv.swap L.toSymMultigraph.V inferInstance e1 e2) e1 = e2 :=
        @Equiv.swap_apply_left _ inferInstance e1 e2
      exact congrArg η (ha.trans hb.symm)
    · by_cases h2 : x = e2
      · subst h2
        have ha : (@Equiv.swap L.toSymMultigraph.V (Classical.decEq _) e1 e2) e2 = e1 :=
          @Equiv.swap_apply_right _ (Classical.decEq _) e1 e2
        have hb : (@Equiv.swap L.toSymMultigraph.V inferInstance e1 e2) e2 = e1 :=
          @Equiv.swap_apply_right _ inferInstance e1 e2
        exact congrArg η (ha.trans hb.symm)
      · have ha : (@Equiv.swap L.toSymMultigraph.V (Classical.decEq _) e1 e2) x = x :=
          @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _) e1 e2 x h1 h2
        have hb : (@Equiv.swap L.toSymMultigraph.V inferInstance e1 e2) x = x :=
          @Equiv.swap_apply_of_ne_of_ne _ inferInstance e1 e2 x h1 h2
        exact congrArg η (ha.trans hb.symm)
  have hη'_supp : η'.support = ({z0, e1} : Finset L.toSymMultigraph.V) := by
    ext x
    rw [mem_support]
    simp only [Finset.mem_insert, Finset.mem_singleton, hη'_fn]
    by_cases h1 : x = e1
    · have h_val : η (Equiv.swap e1 e2 x) = 1 := by
        rw [h1, Equiv.swap_apply_left]
        exact ite_eq_left_iff.mpr fun hc ↦ absurd (Or.inr rfl) hc
      exact ⟨fun _ ↦ Or.inr h1, fun _ ↦ by rw [h_val]; decide⟩
    · by_cases h2 : x = e2
      · have h_val : η (Equiv.swap e1 e2 x) = 0 := by
          rw [h2, Equiv.swap_apply_right]
          exact ite_eq_right_iff.mpr fun hc ↦ (hc.elim hz0e1.symm he12).elim
        refine ⟨fun h ↦ absurd h_val h, fun h ↦ ?_⟩
        rw [h2] at h
        exact absurd (h.resolve_left hz0e2.symm) he12.symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        by_cases hz : x = z0
        · have h_val : η x = 1 := ite_eq_left_iff.mpr fun hc ↦ absurd (Or.inl hz) hc
          exact ⟨fun _ ↦ Or.inl hz, fun _ ↦ by rw [h_val]; decide⟩
        · have h_val : η x = 0 := ite_eq_right_iff.mpr fun hc ↦ (hc.elim hz h2).elim
          exact ⟨fun h ↦ absurd h_val h, fun h ↦ absurd h (by simp [hz, h1])⟩
  have hη'_val : pairInteractionFn hd η' = 1 := by
    rw [pairInteractionFn, hη'_supp, Finset.sum_pair hz0e1]
    change (if η' z0 = 1 ∧ η' (fun i ↦ (z0 : Fin d → ℤ) i + if i.1 = 0 then 1 else 0) = 1
          then (1 : ℝ) else 0) +
        (if η' e1 = 1 ∧ η' (fun i ↦ (e1 : Fin d → ℤ) i + if i.1 = 0 then 1 else 0) = 1
          then (1 : ℝ) else 0) = 1
    have h_z0 : η' z0 = 1 := by
      rw [hη'_fn, Equiv.swap_apply_of_ne_of_ne hz0e1 hz0e2]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
    have h_e1 : η' e1 = 1 := by
      rw [hη'_fn, Equiv.swap_apply_left]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h
    have h_e2 : η' e2 = 0 := by
      rw [hη'_fn, Equiv.swap_apply_right]
      exact ite_eq_right_iff.mpr fun h ↦ (h.elim hz0e1.symm he12).elim
    rw [h1_step, h12_step, h_z0, h_e1, h_e2]
    simp
  rw [hη_val, hη'_val] at hval
  norm_num at hval

/-- Joint intended-domain non-vacuity on `euclideanCrystalLattice d` with `simpleExclusion`
(`d > 0`): both `IsIrreduciblyQuantified` and `IsSimple` hold, the decomposition
`𝒞 = ℰ ⊔ ∂_X 𝒱` holds, `ℰ ≠ ⊥`, and `dim_ℝ(∂_X 𝒱) = d > 0` (`∂_X 𝒱 ≠ ⊥`). -/
theorem euclidean_simpleExclusion_nonvacuity (d : ℕ) (hd : 0 < d) :
    ∃ (Λ₀ : Set (euclideanCrystalLattice d hd).toSymMultigraph.V)
      (hΛ₀ : IsFundamentalDomain (euclideanCrystalLattice d hd).toSymMultigraph
        (euclideanCrystalLattice d hd).action Λ₀)
      (Sp : FreePartSplitting (Multiplicative (Fin d → ℤ))),
      simpleExclusion.IsIrreduciblyQuantified 0 ∧
        simpleExclusion.IsSimple 0 ∧
        (euclideanCrystalLattice d hd).dim = d ∧
        invariantClosedUniformForms simpleExclusion 0 (euclideanCrystalLattice d hd) =
          invariantExactUniformForms simpleExclusion 0 (euclideanCrystalLattice d hd) ⊔
            shiftWeightDiffSubspace simpleExclusion 0 (euclideanCrystalLattice d hd) Sp hΛ₀ ∧
        invariantExactUniformForms simpleExclusion 0 (euclideanCrystalLattice d hd) ≠ ⊥ ∧
        Module.finrank ℝ
          (shiftWeightDiffSubspace simpleExclusion 0 (euclideanCrystalLattice d hd) Sp hΛ₀) =
            d := by
  let L := euclideanCrystalLattice d hd
  have hΛ₀ : IsFundamentalDomain L.toSymMultigraph L.action {(0 : Fin d → ℤ)} :=
    singletonOriginDomain d hd
  obtain ⟨Sp⟩ := nonempty_freePartSplitting (Multiplicative (Fin d → ℤ))
  have hIQ : simpleExclusion.IsIrreduciblyQuantified 0 :=
    simpleExclusion_def ▸ isIrreduciblyQuantified_multiSpeciesExclusion 1
  have hS : simpleExclusion.IsSimple 0 := isSimple_simpleExclusion
  have hE_ne : invariantExactUniformForms simpleExclusion 0 L ≠ ⊥ := by
    intro hbot
    let f : UniformFnZero (0 : Fin 2) L.toSymMultigraph :=
      ⟨pairInteractionFn hd, pairInteractionFn_mem_uniformFnZero hd⟩
    have hf_inv : f ∈ UniformFnZeroInv (0 : Fin 2) L := fun g ↦
      Subtype.ext (pairInteractionFn_smul hd g)
    have hmem : uniformDiffZero simpleExclusion 0 L.toSymMultigraph f ∈
        invariantExactUniformForms simpleExclusion 0 L := ⟨f, hf_inv, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact pairInteractionFn_diff_ne_zero hd hmem
  have hdim_V : Module.finrank ℝ
      (shiftWeightDiffSubspace simpleExclusion 0 L Sp hΛ₀) = d := by
    rw [finrank_shiftWeightDiffSubspace simpleExclusion 0 L Sp hΛ₀ hIQ,
      simpleExclusion_def, finrank_conservedSubspace_multiSpeciesExclusion 1,
      dim_euclideanCrystalLattice d hd, one_mul]
  exact ⟨{(0 : Fin d → ℤ)}, hΛ₀, Sp, hIQ, hS, dim_euclideanCrystalLattice d hd,
    invariantClosedUniformForms_eq_sup simpleExclusion 0 L Sp hΛ₀ hIQ (fun _ ↦ hS),
    hE_ne, hdim_V⟩

/-- Joint intended-domain non-vacuity on `euclideanCrystalLattice d` (`d > 1`) with
`m`-species exclusion `multiSpeciesExclusion m`: the irreducibility hypothesis holds without
simplicity, giving `𝒞 = ℰ ⊔ ∂_X 𝒱` and `dim_ℝ(∂_X 𝒱) = m * d`. -/
theorem euclidean_multiSpeciesExclusion_nonvacuity (d : ℕ) (hd : 1 < d) (m : ℕ) :
    ∃ (Λ₀ : Set (euclideanCrystalLattice d (by omega)).toSymMultigraph.V)
      (hΛ₀ : IsFundamentalDomain (euclideanCrystalLattice d (by omega)).toSymMultigraph
        (euclideanCrystalLattice d (by omega)).action Λ₀)
      (Sp : FreePartSplitting (Multiplicative (Fin d → ℤ))),
      (multiSpeciesExclusion m).IsIrreduciblyQuantified 0 ∧
        (euclideanCrystalLattice d (by omega)).dim = d ∧
        invariantClosedUniformForms (multiSpeciesExclusion m) 0
            (euclideanCrystalLattice d (by omega)) =
          invariantExactUniformForms (multiSpeciesExclusion m) 0
              (euclideanCrystalLattice d (by omega)) ⊔
            shiftWeightDiffSubspace (multiSpeciesExclusion m) 0
              (euclideanCrystalLattice d (by omega)) Sp hΛ₀ ∧
        Module.finrank ℝ
          (shiftWeightDiffSubspace (multiSpeciesExclusion m) 0
            (euclideanCrystalLattice d (by omega)) Sp hΛ₀) = m * d := by
  let L := euclideanCrystalLattice d (by omega)
  have hΛ₀ : IsFundamentalDomain L.toSymMultigraph L.action {(0 : Fin d → ℤ)} :=
    singletonOriginDomain d (by omega)
  obtain ⟨Sp⟩ := nonempty_freePartSplitting (Multiplicative (Fin d → ℤ))
  have hIQ := isIrreduciblyQuantified_multiSpeciesExclusion m
  have hsimp : L.dim = 1 → (multiSpeciesExclusion m).IsSimple 0 := fun h ↦ by
    rw [dim_euclideanCrystalLattice] at h; omega
  have hdim_V := finrank_shiftWeightDiffSubspace (multiSpeciesExclusion m) 0 L Sp hΛ₀ hIQ
  rw [finrank_conservedSubspace_multiSpeciesExclusion m, dim_euclideanCrystalLattice] at hdim_V
  exact ⟨{(0 : Fin d → ℤ)}, hΛ₀, Sp, hIQ, dim_euclideanCrystalLattice d (by omega),
    invariantClosedUniformForms_eq_sup (multiSpeciesExclusion m) 0 L Sp hΛ₀ hIQ hsimp, hdim_V⟩

/-- Joint intended-domain non-vacuity on `hexagonalCrystalLattice` (`dim = 2`, non-Euclidean
2-vertex unit cell) with `multiSpeciesExclusion m`: `𝒞 = ℰ ⊔ ∂_X 𝒱` and `dim_ℝ(∂_X 𝒱) = 2 * m`. -/
theorem hexagonal_multiSpeciesExclusion_nonvacuity (m : ℕ) :
    ∃ (Λ₀ : Set hexagonalCrystalLattice.toSymMultigraph.V)
      (hΛ₀ : IsFundamentalDomain hexagonalCrystalLattice.toSymMultigraph
        hexagonalCrystalLattice.action Λ₀)
      (Sp : FreePartSplitting (Multiplicative (Fin 2 → ℤ))),
      (multiSpeciesExclusion m).IsIrreduciblyQuantified 0 ∧
        invariantClosedUniformForms (multiSpeciesExclusion m) 0 hexagonalCrystalLattice =
          invariantExactUniformForms (multiSpeciesExclusion m) 0 hexagonalCrystalLattice ⊔
            shiftWeightDiffSubspace (multiSpeciesExclusion m) 0 hexagonalCrystalLattice Sp hΛ₀ ∧
        Module.finrank ℝ
          (shiftWeightDiffSubspace (multiSpeciesExclusion m) 0 hexagonalCrystalLattice Sp hΛ₀) =
            m * 2 := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isFundamentalDomain hexagonalCrystalLattice.isConnected
    hexagonalCrystalLattice.isFree hexagonalCrystalLattice.quotient_isCrystal.1
  obtain ⟨Sp⟩ := nonempty_freePartSplitting (Multiplicative (Fin 2 → ℤ))
  have hIQ := isIrreduciblyQuantified_multiSpeciesExclusion m
  have hsimp : hexagonalCrystalLattice.dim = 1 → (multiSpeciesExclusion m).IsSimple 0 := fun h ↦ by
    rw [dim_hexagonalCrystalLattice] at h; omega
  have hdim_V := finrank_shiftWeightDiffSubspace (multiSpeciesExclusion m) 0
    hexagonalCrystalLattice Sp hΛ₀ hIQ
  rw [finrank_conservedSubspace_multiSpeciesExclusion m, dim_hexagonalCrystalLattice] at hdim_V
  exact ⟨Λ₀, hΛ₀, Sp, hIQ, invariantClosedUniformForms_eq_sup (multiSpeciesExclusion m) 0
    hexagonalCrystalLattice Sp hΛ₀ hIQ hsimp, hdim_V⟩

end NonVacuity

end Papers.arxiv_2208_14917
