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

public import Papers.arxiv_2211_06645.Auxiliary
public import Papers.arxiv_2211_06645.Sl2Case
public import Papers.arxiv_2211_06645.HigherRank

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part I): Simple and Semisimple Irreducible Assembly

This module formalizes the first half of Section 5 (*"Completion of the proof of the main
theorem"*, lines 868–913) of Arezoo Zohrabi and Pasha Zusmanovich,
*"A $\delta$-first Whitehead Lemma"* (`arXiv:2211.06645v2`, *J. Algebra* **573** (2021), 476–491),
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_06645.simple_irred_delta_classification`: classification of nonzero
  $\delta$-derivations ($\delta \neq 1$) from a finite-dimensional simple Lie algebra $\mathfrak{g}$
  over an algebraically closed field $K$ of characteristic zero into a finite-dimensional
  irreducible $\mathfrak{g}$-module $V$ into three mutually disjoint regimes:
  1. $\delta = -2 / n$ ($n \ge 1$), $\mathfrak{g} \simeq \mathfrak{sl}_2(K)$, $V \simeq V(n)$, and
     $\dim_K \mathrm{Der}_\delta(\mathfrak{g}, V) = n + 3$;
  2. $\delta = 2 / (n + 2)$ ($n \ge 3$), $\mathfrak{g} \simeq \mathfrak{sl}_2(K)$,
     $V \simeq V(n)$, and $\dim_K \mathrm{Der}_\delta(\mathfrak{g}, V) = n - 1$;
  3. $\delta = 1 / 2$, $V \simeq \mathfrak{g}$ (adjoint module), and
     $\dim_K \mathrm{Der}_\delta(\mathfrak{g}, V) = 1$.
* `Papers.arxiv_2211_06645.semisimple_irred_delta_classification`: extension to a
  finite-dimensional semisimple Lie algebra $\mathfrak{g} \simeq \prod_{i=1}^m \mathfrak{g}_i$
  acting on a finite-dimensional irreducible $\mathfrak{g}$-module $W$ ($\delta \neq 1$), showing
  that $\mathrm{Der}_\delta(\mathfrak{g}, W) \neq 0$ if and only if $W$ is nontrivial and
  irreducible over a unique simple ideal $\mathfrak{g}_i$, trivial over $\mathfrak{g}_\ell$
  ($\ell \neq i$), $\mathrm{Der}_\delta(\mathfrak{g}, W) \simeq
  \mathrm{Der}_\delta(\mathfrak{g}_i, W)$, and $(\mathfrak{g}_i, W)$ falls into one of the three
  mutually disjoint regimes.
-/

public section

namespace Papers.arxiv_2211_06645

open scoped DirectSum TensorProduct
open LieAlgebra LieModule Module TauCeti

/-! ### 1. Arithmetic disjointness and equivariant transport helpers -/

section Helpers

theorem negTwoDivN_ne_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (-2 : K) / (n : K) ≠ 1 := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro hc
  have h1 := congrArg (fun x ↦ x * (n : K)) hc
  field_simp at h1
  have hpos : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hpos
  exact hpos (by linear_combination -h1)

theorem twoDivNAddTwo_ne_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (2 : K) / ((n : K) + 2) ≠ 1 := by
  have hn_ne : (n : K) + 2 ≠ 0 := by
    have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h; exact h
  intro hc
  have h1 := congrArg (fun x ↦ x * ((n : K) + 2)) hc
  field_simp at h1
  have hn0 : (n : K) = 0 := by linear_combination -h1
  exact absurd (Nat.cast_eq_zero.mp hn0) (by omega)

theorem negTwoDivN_ne_twoDivNAddTwo {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hn : 1 ≤ n) :
    (-2 : K) / (n : K) ≠ 2 / ((m : K) + 2) := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : K) + 2 ≠ 0 := by
    have h : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h; exact h
  intro hc
  have h1 := congrArg (fun x ↦ x * ((n : K) * ((m : K) + 2))) hc
  field_simp at h1
  have hpos : ((2 * n + 2 * m + 4 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hpos
  exact hpos (by linear_combination -2 * h1)

theorem negTwoDivN_ne_half {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (-2 : K) / (n : K) ≠ (2 : K)⁻¹ := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro hc
  have h1 := congrArg (fun x ↦ x * ((n : K) * 2)) hc
  field_simp at h1
  have hpos : ((n + 4 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hpos
  exact hpos (by linear_combination -h1)

theorem twoDivNAddTwo_ne_half {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 3 ≤ n) :
    (2 : K) / ((n : K) + 2) ≠ (2 : K)⁻¹ := by
  have hn_ne : (n : K) + 2 ≠ 0 := by
    have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h; exact h
  intro hc
  have h1 := congrArg (fun x ↦ x * (((n : K) + 2) * 2)) hc
  field_simp at h1
  have hcast : (n : K) = ((2 : ℕ) : K) := by push_cast; linear_combination -h1
  have heq : n = 2 := Nat.cast_injective hcast
  omega

theorem negTwoDivN_inj {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : (-2 : K) / (n : K) = -2 / (m : K)) : n = m := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := congrArg (fun x ↦ x * ((n : K) * (m : K))) h
  field_simp at h1
  have hcast : (n : K) = (m : K) := by linear_combination h1
  exact Nat.cast_injective hcast

theorem twoDivNAddTwo_inj {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (h : (2 : K) / ((n : K) + 2) = 2 / ((m : K) + 2)) : n = m := by
  have hn_ne : (n : K) + 2 ≠ 0 := by
    have h0 : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h0; exact h0
  have hm_ne : (m : K) + 2 ≠ 0 := by
    have h0 : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h0; exact h0
  have h1 := congrArg (fun x ↦ x * (((n : K) + 2) * ((m : K) + 2))) h
  field_simp at h1
  have hcast : (n : K) = (m : K) := by linear_combination -h1
  exact Nat.cast_injective hcast

/-- Transport `LieModule.deltaDerivationSubmodule` along a Lie algebra equivalence
`e : L₁ ≃ₗ⁅R⁆ L₂`. -/
def derDeltaLieEquiv {R L₁ L₂ V : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    [AddCommGroup V] [Module R V] [LieRingModule L₁ V] [LieModule R L₁ V]
    (e : L₁ ≃ₗ⁅R⁆ L₂) (δ : R) :
    LieModule.deltaDerivationSubmodule R L₁ V δ ≃ₗ[R]
      LieModule.deltaDerivationSubmodule R L₂ (LieModule.Pullback e.symm.toLieHom V) δ :=
  LieModule.deltaDerivationSubmoduleCongr e
    (LieModule.Pullback.equiv e.symm.toLieHom).symm
    (fun x v ↦ (LieModule.Pullback.equiv e.symm.toLieHom).injective (by simp)) δ

/-- Non-vanishing of `deltaDerivationSubmodule` is preserved under linear equivalence. -/
theorem deltaDerivationSubmodule_ne_bot_iff_of_equiv
    {R L₁ V₁ L₂ V₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [AddCommGroup V₁] [Module R V₁]
    [LieRingModule L₁ V₁] [LieModule R L₁ V₁]
    [LieRing L₂] [LieAlgebra R L₂] [AddCommGroup V₂] [Module R V₂]
    [LieRingModule L₂ V₂] [LieModule R L₂ V₂] {δ : R}
    (e : LieModule.deltaDerivationSubmodule R L₁ V₁ δ ≃ₗ[R]
      LieModule.deltaDerivationSubmodule R L₂ V₂ δ) :
    LieModule.deltaDerivationSubmodule R L₁ V₁ δ ≠ ⊥ ↔
      LieModule.deltaDerivationSubmodule R L₂ V₂ δ ≠ ⊥ := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact e.toEquiv.nontrivial_congr

private theorem deltaDerivationSubmodule_eq_bot_of_eq_bot_of_equiv
    {R L₁ V₁ L₂ V₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [AddCommGroup V₁] [Module R V₁]
    [LieRingModule L₁ V₁] [LieModule R L₁ V₁]
    [LieRing L₂] [LieAlgebra R L₂] [AddCommGroup V₂] [Module R V₂]
    [LieRingModule L₂ V₂] [LieModule R L₂ V₂] {δ : R}
    (e : LieModule.deltaDerivationSubmodule R L₁ V₁ δ ≃ₗ[R]
      LieModule.deltaDerivationSubmodule R L₂ V₂ δ)
    (h : LieModule.deltaDerivationSubmodule R L₂ V₂ δ = ⊥) :
    LieModule.deltaDerivationSubmodule R L₁ V₁ δ = ⊥ := by
  by_contra hne
  exact ((deltaDerivationSubmodule_ne_bot_iff_of_equiv e).mp hne) h

private theorem adjoint_equiv_of_slFinTwo_equiv_two
    {K g V : Type*} [Field K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [AddCommGroup V] [Module K V]
    [LieRingModule g V]
    (φ : g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K)
    (ψ : LieModule.Pullback φ.symm.toLieHom V ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
      TauCeti.Sl2Std K 2) :
    Nonempty (g ≃ₗ⁅K,g⁆ V) := by
  obtain ⟨ψ₂⟩ := nonempty_sl2StdTwo_lieModuleEquiv_adjoint K
  let eLin : g ≃ₗ[K] V :=
    φ.toLinearEquiv.trans <|
      ψ₂.symm.toLinearEquiv.trans <|
        ψ.symm.toLinearEquiv.trans (LieModule.Pullback.equiv φ.symm.toLieHom)
  refine ⟨{ eLin with map_lie' := fun {x y} ↦ ?_ }⟩
  change LieModule.Pullback.equiv φ.symm.toLieHom (ψ.symm (ψ₂.symm (φ ⁅x, y⁆))) =
    ⁅x, LieModule.Pullback.equiv φ.symm.toLieHom (ψ.symm (ψ₂.symm (φ y)))⁆
  have hψ₂ : ψ₂.symm ⁅φ x, φ y⁆ = ⁅φ x, ψ₂.symm (φ y)⁆ :=
    ψ₂.symm.map_lie' (x := φ x) (m := φ y)
  have hψ : ψ.symm ⁅φ x, ψ₂.symm (φ y)⁆ = ⁅φ x, ψ.symm (ψ₂.symm (φ y))⁆ :=
    ψ.symm.map_lie' (x := φ x) (m := ψ₂.symm (φ y))
  rw [φ.map_lie, hψ₂, hψ, LieModule.Pullback.equiv_lie, LieEquiv.coe_toLieHom, φ.symm_apply_apply]

end Helpers

/-! ### 2. Simple-algebra + irreducible-module classification -/

section SimpleIrreducible

/-- **Simple-algebra + irreducible-module assembly**:
Let `K` be an algebraically closed field of characteristic zero, `g` a finite-dimensional simple
Lie `K`-algebra, `V` a finite-dimensional irreducible `g`-module, and `δ ≠ 1`. Whenever
`LieModule.deltaDerivationSubmodule K g V δ ≠ ⊥`, exactly one of three mutually disjoint cases
holds:
1. `δ = -2 / n` (`1 ≤ n`), `g ≃ sl (Fin 2) K`, `V ≃ V(n)`, and `finrank = n + 3`;
2. `δ = 2 / (n + 2)` (`3 ≤ n`), `g ≃ sl (Fin 2) K`, `V ≃ V(n)`, and `finrank = n - 1`
   (the `n = 2` case has `δ = 1 / 2` and `V(2) ≃ sl₂`, which belongs to Case 3);
3. `δ = (2 : K)⁻¹`, `V` is isomorphic to the adjoint module `g`, and `finrank = 1`. -/
theorem simple_irred_delta_classification
    {K g V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] [LieAlgebra.IsSimple K g]
    [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    [FiniteDimensional K V] [LieModule.IsIrreducible K g V]
    {δ : K} (hδ : δ ≠ 1)
    (hne : LieModule.deltaDerivationSubmodule K g V δ ≠ ⊥) :
    (∃ n : ℕ, 1 ≤ n ∧ δ = -2 / (n : K) ∧
      Nonempty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
      (∀ φ : g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
        Nonempty (LieModule.Pullback φ.symm.toLieHom V ≃ₗ⁅K,
          SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V δ) = n + 3) ∨
    (∃ n : ℕ, 3 ≤ n ∧ δ = 2 / ((n : K) + 2) ∧
      Nonempty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
      (∀ φ : g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
        Nonempty (LieModule.Pullback φ.symm.toLieHom V ≃ₗ⁅K,
          SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V δ) = n - 1) ∨
    (δ = (2 : K)⁻¹ ∧ Nonempty (g ≃ₗ⁅K, g⁆ V) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V δ) = 1) := by
  by_cases hsl2 : Nonempty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K)
  · obtain ⟨φ₀⟩ := hsl2
    have hV₀_irr : LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K)
        (LieModule.Pullback φ₀.symm.toLieHom V) :=
      LieModule.Pullback.isIrreducible_of_surjective _ φ₀.symm.surjective
    let eDer₀ := derDeltaLieEquiv (V := V) φ₀ δ
    have hne₀ : LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
        (LieModule.Pullback φ₀.symm.toLieHom V) δ ≠ ⊥ :=
      (deltaDerivationSubmodule_ne_bot_iff_of_equiv eDer₀).mp hne
    obtain ⟨n, ⟨_, hclass₀⟩, _⟩ := slFinTwo_irred_delta_classification
      (V := LieModule.Pullback φ₀.symm.toLieHom V) δ
    obtain ⟨hn1, hcases⟩ := hclass₀ hne₀
    have hfor_all_neg (hn_le : 1 ≤ n) (hδ_eq : δ = -2 / (n : K)) :
        ∀ φ : g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
          Nonempty (LieModule.Pullback φ.symm.toLieHom V ≃ₗ⁅K,
            SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n) := by
      intro φ
      have _ : LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K)
          (LieModule.Pullback φ.symm.toLieHom V) :=
        LieModule.Pullback.isIrreducible_of_surjective _ φ.symm.surjective
      let eDer := derDeltaLieEquiv (V := V) φ δ
      have hne_φ : LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
          (LieModule.Pullback φ.symm.toLieHom V) δ ≠ ⊥ :=
        (deltaDerivationSubmodule_ne_bot_iff_of_equiv eDer).mp hne
      obtain ⟨n', ⟨hn'_eq, hclass_φ⟩, _⟩ := slFinTwo_irred_delta_classification
        (V := LieModule.Pullback φ.symm.toLieHom V) δ
      obtain ⟨hn'1, hcases_φ⟩ := hclass_φ hne_φ
      rcases hcases_φ with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _, _⟩
      · exact absurd h1 hδ
      · have heq_n : n' = n := negTwoDivN_inj hn'1 hn_le (h2.symm.trans hδ_eq)
        exact heq_n ▸ hn'_eq
      · exact absurd (hδ_eq.symm.trans h3) (negTwoDivN_ne_twoDivNAddTwo hn_le)
    have hfor_all_pos (hδ_eq : δ = 2 / ((n : K) + 2)) :
        ∀ φ : g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
          Nonempty (LieModule.Pullback φ.symm.toLieHom V ≃ₗ⁅K,
            SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n) := by
      intro φ
      have _ : LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K)
          (LieModule.Pullback φ.symm.toLieHom V) :=
        LieModule.Pullback.isIrreducible_of_surjective _ φ.symm.surjective
      let eDer := derDeltaLieEquiv (V := V) φ δ
      have hne_φ : LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
          (LieModule.Pullback φ.symm.toLieHom V) δ ≠ ⊥ :=
        (deltaDerivationSubmodule_ne_bot_iff_of_equiv eDer).mp hne
      obtain ⟨n', ⟨hn'_eq, hclass_φ⟩, _⟩ := slFinTwo_irred_delta_classification
        (V := LieModule.Pullback φ.symm.toLieHom V) δ
      obtain ⟨hn'1, hcases_φ⟩ := hclass_φ hne_φ
      rcases hcases_φ with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _, _⟩
      · exact absurd h1 hδ
      · exact absurd (h2.symm.trans hδ_eq) (negTwoDivN_ne_twoDivNAddTwo hn'1)
      · have heq_n : n' = n := twoDivNAddTwo_inj (h3.symm.trans hδ_eq)
        exact heq_n ▸ hn'_eq
    rcases hcases with ⟨h1, _⟩ | ⟨h2, hdim⟩ | ⟨h3, hn2, hdim⟩
    · exact absurd h1 hδ
    · refine Or.inl ⟨n, hn1, h2, ⟨φ₀⟩, hfor_all_neg hn1 h2, ?_⟩
      rwa [eDer₀.finrank_eq]
    · by_cases hneq2 : n = 2
      · subst hneq2
        obtain ⟨ψ₀⟩ := hfor_all_pos h3 φ₀
        refine Or.inr (Or.inr ⟨?_, adjoint_equiv_of_slFinTwo_equiv_two φ₀ ψ₀, ?_⟩)
        · rw [h3]; norm_num
        · rw [eDer₀.finrank_eq, hdim]
      · refine Or.inr (Or.inl ⟨n, by omega, h3, ⟨φ₀⟩, hfor_all_pos h3, ?_⟩)
        rwa [eDer₀.finrank_eq]
  · have hnot : IsEmpty (g ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) := not_nonempty_iff.mp hsl2
    obtain ⟨D, hDne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne)
    have hD1_ne : D.1 ≠ 0 := fun h ↦ hDne (Subtype.ext h)
    obtain ⟨hδ_half, hadj, _⟩ := simple_not_sl2_delta_classification hnot hδ D.2 hD1_ne
    refine Or.inr (Or.inr ⟨hδ_half, hadj, ?_⟩)
    rw [hδ_half]
    exact simple_not_sl2_half_finrank_eq_one K g V hnot hadj

end SimpleIrreducible

/-! ### 3. Semisimple-algebra + irreducible-module classification -/

section SemisimpleIrreducible

universe u v w

private theorem nontrivial_iterExtTensor
    {K : Type u} [Field K] :
    ∀ {m : ℕ} (F : Fin m → Type w) [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
      [∀ i, Nontrivial (F i)],
      Nontrivial (LieModule.IterExtTensor K F)
  | 0, F, _, _, _ => (LieModule.IterExtTensor.equivZero (R := K) F).symm.injective.nontrivial
  | m + 1, F, _, _, _ => by
    have _ : Nontrivial (LieModule.IterExtTensor K (fun j : Fin m ↦ F j.succ)) :=
      nontrivial_iterExtTensor (fun j : Fin m ↦ F j.succ)
    exact inferInstanceAs (Nontrivial (LieModule.ExtTensor K (F 0)
      (LieModule.IterExtTensor K (fun j : Fin m ↦ F j.succ))))

private theorem isTrivial_iterExtTensor_of_forall
    {K : Type u} [Field K] :
    ∀ {m : ℕ} {G : Fin m → Type v} [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
      (F : Fin m → Type w) [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
      [∀ i, LieRingModule (G i) (F i)] [∀ i, LieModule K (G i) (F i)],
      (∀ i : Fin m, LieModule.IsTrivial (G i) (F i)) →
      LieModule.IsTrivial (∀ i, G i) (LieModule.IterExtTensor K F)
  | 0, _, _, _, F, _, _, _, _, _ => LieModule.IterExtTensor.instIsTrivialZero F
  | m + 1, G, _, _, F, _, _, _, _, htriv => by
    have htriv' : LieModule.IsTrivial (∀ j : Fin m, G j.succ)
        (LieModule.IterExtTensor K (fun j : Fin m ↦ F j.succ)) :=
      isTrivial_iterExtTensor_of_forall (fun j : Fin m ↦ F j.succ) (fun j : Fin m ↦ htriv j.succ)
    let eSucc := LieModule.IterExtTensor.equivSucc (R := K) (L := G) F
    refine ⟨fun x t ↦ eSucc.injective ?_⟩
    have hmap : eSucc ⁅x, t⁆ = ⁅x, eSucc t⁆ := eSucc.map_lie' (x := x) (m := t)
    rw [hmap, map_zero]
    let p : LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K (fun j : Fin m ↦ F j.succ)) :=
      eSucc t
    change ⁅LieEquiv.piFinSucc K G x, p⁆ = 0
    refine LieModule.ExtTensor.induction_on p (by simp) (fun v₀ t' ↦ ?_)
      (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
    simp only [LieModule.lie_extTmul, (htriv 0).trivial, htriv'.trivial, map_zero,
      LinearMap.zero_apply, add_zero]

private noncomputable def linearEquivSelfOfFinrankOne
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (hdim : Module.finrank K M = 1) :
    M ≃ₗ[K] K :=
  let ex := finrank_eq_one_iff'.mp hdim
  (LinearEquiv.ofBijective
    { toFun := fun c : K ↦ c • ex.choose
      map_add' := fun a b ↦ add_smul a b ex.choose
      map_smul' := fun r a ↦ mul_smul r a ex.choose }
    ⟨fun _ _ h ↦ smul_left_injective K ex.choose_spec.1 h, ex.choose_spec.2⟩).symm

private noncomputable def pullbackCompEquiv
    {R L₁ L₂ L₃ V : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]
    [AddCommGroup V] [Module R V] [LieRingModule L₃ V]
    (f : L₁ →ₗ⁅R⁆ L₂) (g : L₂ →ₗ⁅R⁆ L₃) :
    LieModule.Pullback (g.comp f) V ≃ₗ⁅R,L₁⁆ LieModule.Pullback f (LieModule.Pullback g V) where
  __ := LinearEquiv.refl R V
  map_lie' := rfl

private theorem isTrivial_iff_of_lieModuleEquiv
    {R L M₁ M₂ : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂]
    (e : M₁ ≃ₗ⁅R,L⁆ M₂) :
    LieModule.IsTrivial L M₁ ↔ LieModule.IsTrivial L M₂ := by
  refine ⟨fun h ↦ ⟨fun x m₂ ↦ ?_⟩, fun h ↦ ⟨fun x m₁ ↦ ?_⟩⟩
  · have h0 := h.trivial x (e.symm m₂)
    have h1 := congrArg e (e.symm.map_lie' (x := x) (m := m₂))
    change e (e.symm ⁅x, m₂⁆) = e ⁅x, e.symm m₂⁆ at h1
    rw [h0, map_zero, e.apply_symm_apply] at h1
    exact h1
  · have h0 := h.trivial x (e m₁)
    have h1 := e.map_lie' (x := x) (m := m₁)
    change e ⁅x, m₁⁆ = ⁅x, e m₁⁆ at h1
    rw [h0] at h1
    exact e.injective (h1.trans (map_zero e).symm)

private theorem isTrivial_pullback_single_iterExtTensor_iff
    {K : Type u} [Field K] :
    ∀ {m : ℕ} {G : Fin m → Type v} [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
      (F : Fin m → Type w) [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
      [∀ i, LieRingModule (G i) (F i)] [∀ i, LieModule K (G i) (F i)]
      [∀ i, Nontrivial (F i)] (k : Fin m),
      LieModule.IsTrivial (G k)
          (LieModule.Pullback (LieHom.single K G k) (LieModule.IterExtTensor K F)) ↔
        LieModule.IsTrivial (G k) (F k)
  | 0, _, _, _, _, _, _, _, _, _, k => Fin.elim0 k
  | m + 1, G, _, _, F, _, _, _, _, _, k => by
    let eSucc := LieModule.IterExtTensor.equivSucc (R := K) (L := G) F
    let G' := fun j : Fin m ↦ G j.succ
    let F' := fun j : Fin m ↦ F j.succ
    have _ : Nontrivial (LieModule.IterExtTensor K F') := nontrivial_iterExtTensor F'
    induction k using Fin.cases with
    | zero =>
      have hsingle0 :
          (LieEquiv.piFinSucc K G).toLieHom.comp (LieHom.single K G 0) =
            LieHom.inl K (G 0) (∀ j : Fin m, G' j) := by
        ext x <;> simp [LieHom.single_apply, G']
      have hPullEquiv :
          LieModule.Pullback (LieHom.single K G 0) (LieModule.IterExtTensor K F) ≃ₗ⁅K,G 0⁆
            LieModule.Pullback (LieHom.inl K (G 0) (∀ j : Fin m, G' j))
              (LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F')) :=
        (LieModule.Pullback.congr (LieHom.single K G 0) eSucc).trans
          { __ := LinearEquiv.refl K _
            map_lie' := fun {x v} ↦ by
              let v' : LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F') := v
              change ⁅(LieEquiv.piFinSucc K G).toLieHom (LieHom.single K G 0 x), v'⁆ =
                ⁅LieHom.inl K (G 0) (∀ j : Fin m, G' j) x, v'⁆
              rw [← LieHom.comp_apply, hsingle0] }
      rw [← LieModule.ExtTensor.isTrivial_pullback_inl_iff (K := K) (L₁ := G 0)
        (L₂ := ∀ j : Fin m, G' j) (V₁ := F 0) (V₂ := LieModule.IterExtTensor K F'),
        isTrivial_iff_of_lieModuleEquiv hPullEquiv]
    | succ k' =>
      have hsingleS :
          (LieEquiv.piFinSucc K G).toLieHom.comp (LieHom.single K G k'.succ) =
            (LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k') := by
        refine LieHom.ext fun x ↦ Prod.ext ?_ (funext fun j ↦ ?_)
        · simp [LieHom.single_apply]
        · simp only [LieEquiv.coe_toLieHom, LieHom.comp_apply, LieHom.single_apply,
            LieEquiv.piFinSucc_apply, LieHom.inr_apply, G']
          by_cases hjk : j = k'
          · subst hjk; simp
          · have hsucc : j.succ ≠ k'.succ := fun h ↦ hjk (Fin.succ_injective _ h)
            simp [Pi.single_eq_of_ne, hjk, hsucc]
      have hPullEquiv :
          LieModule.Pullback (LieHom.single K G k'.succ) (LieModule.IterExtTensor K F)
              ≃ₗ⁅K,G k'.succ⁆
            LieModule.Pullback (LieHom.single K G' k')
              (LieModule.Pullback (LieHom.inr K (G 0) (∀ j : Fin m, G' j))
                (LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F'))) :=
        (LieModule.Pullback.congr (LieHom.single K G k'.succ) eSucc).trans
          { __ := LinearEquiv.refl K _
            map_lie' := fun {x v} ↦ by
              let v' : LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F') := v
              change ⁅(LieEquiv.piFinSucc K G).toLieHom (LieHom.single K G k'.succ x), v'⁆ =
                ⁅(LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k') x, v'⁆
              rw [← LieHom.comp_apply, hsingleS] }
      rw [← isTrivial_pullback_single_iterExtTensor_iff (K := K) (G := G') F' k',
        isTrivial_iff_of_lieModuleEquiv hPullEquiv,
        LieModule.Pullback.isTrivial_iff, LieModule.Pullback.isTrivial_iff]
      refine ⟨fun h x z ↦ ?_, fun h x s ↦ ?_⟩
      · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F 0)
        by_contra hne
        have h0 := h x (LieModule.extTmul K v₀ z)
        change ⁅(LieHom.inr K (G 0) (∀ j : Fin m, G' j)) (LieHom.single K G' k' x),
          LieModule.extTmul K v₀ z⁆ = 0 at h0
        simp only [LieModule.lie_extTmul, LieHom.inr_apply, zero_lie, map_zero,
          LinearMap.zero_apply, zero_add] at h0
        exact LieModule.ExtTensor.extTmul_ne_zero hv₀ hne h0
      · let s' : LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F') := s
        change ⁅(LieHom.inr K (G 0) (∀ j : Fin m, G' j)) (LieHom.single K G' k' x), s'⁆ = 0
        refine LieModule.ExtTensor.induction_on s' (by simp) (fun v₀ z ↦ ?_)
          (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
        simp only [LieModule.lie_extTmul, LieHom.inr_apply, zero_lie, h x z, map_zero,
          LinearMap.zero_apply, add_zero]

private noncomputable def iterExtTensorPullbackSingleEquiv
    {K : Type u} [Field K] :
    ∀ {m : ℕ} {G : Fin m → Type v} [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
      (F : Fin m → Type w) [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
      [∀ i, LieRingModule (G i) (F i)] [∀ i, LieModule K (G i) (F i)]
      [∀ i, FiniteDimensional K (F i)] [∀ i, LieModule.IsIrreducible K (G i) (F i)]
      (k : Fin m),
      (∀ j : Fin m, j ≠ k → LieModule.IsTrivial (G j) (F j)) →
      LieModule.Pullback (LieHom.single K G k) (LieModule.IterExtTensor K F) ≃ₗ⁅K, G k⁆ F k
  | 0, _, _, _, _, _, _, _, _, _, _, k, _ => Fin.elim0 k
  | m + 1, G, _, _, F, _, _, _, _, _, _, k, htriv => by
    let eSucc := LieModule.IterExtTensor.equivSucc (R := K) (L := G) F
    let G' := fun j : Fin m ↦ G j.succ
    let F' := fun j : Fin m ↦ F j.succ
    induction k using Fin.cases with
    | zero =>
      have htriv_all' : ∀ j : Fin m, LieModule.IsTrivial (G' j) (F' j) :=
        fun j ↦ htriv j.succ (Fin.succ_ne_zero j)
      have _ : LieModule.IsTrivial (∀ j : Fin m, G' j) (LieModule.IterExtTensor K F') :=
        isTrivial_iterExtTensor_of_forall F' htriv_all'
      have hdim' : Module.finrank K (LieModule.IterExtTensor K F') = 1 := by
        rw [LieModule.IterExtTensor.finrank]
        exact Finset.prod_eq_one fun j _ ↦
          have _ := htriv_all' j
          LieModule.finrank_eq_one_of_isIrreducible_of_isTrivial (K := K) (L := G' j) (V := F' j)
      let eR : LieModule.IterExtTensor K F' ≃ₗ[K] K := linearEquivSelfOfFinrankOne hdim'
      let eFst := LieModule.ExtTensor.equivPullbackFst
        (L₁ := G 0) (L₂ := ∀ j : Fin m, G' j)
        (V₁ := F 0) (V₂ := LieModule.IterExtTensor K F') eR
      have hsingle0 :
          (LieEquiv.piFinSucc K G).toLieHom.comp (LieHom.single K G 0) =
            LieHom.inl K (G 0) (∀ j : Fin m, G' j) := by
        ext x <;> simp [LieHom.single_apply, G']
      have hfst_inl :
          (LieHom.fst K (G 0) (∀ j : Fin m, G' j)).comp
              (LieHom.inl K (G 0) (∀ j : Fin m, G' j)) = LieHom.id := by
        ext x; rfl
      let hStep1 :
          LieModule.Pullback (LieHom.single K G 0)
            (LieModule.Pullback (LieEquiv.piFinSucc K G).toLieHom
              (LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F'))) ≃ₗ⁅K, G 0⁆
            LieModule.Pullback (LieHom.inl K (G 0) (∀ j : Fin m, G' j))
              (LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F')) :=
        { __ := LinearEquiv.refl K _
          map_lie' := fun {x v} ↦ by
            let v' : LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F') := v
            change ⁅(LieEquiv.piFinSucc K G).toLieHom (LieHom.single K G 0 x), v'⁆ =
              ⁅LieHom.inl K (G 0) (∀ j : Fin m, G' j) x, v'⁆
            rw [← LieHom.comp_apply, hsingle0] }
      let hStep2 :
          LieModule.Pullback (LieHom.inl K (G 0) (∀ j : Fin m, G' j))
            (LieModule.Pullback (LieHom.fst K (G 0) (∀ j : Fin m, G' j)) (F 0)) ≃ₗ⁅K, G 0⁆ F 0 :=
        { __ := LinearEquiv.refl K _
          map_lie' := fun {x v} ↦ by
            change ⁅(LieHom.fst K (G 0) (∀ j : Fin m, G' j)).comp
              (LieHom.inl K (G 0) (∀ j : Fin m, G' j)) x, v⁆ = ⁅x, v⁆
            rw [hfst_inl]; rfl }
      exact (LieModule.Pullback.congr (LieHom.single K G 0) eSucc).trans <|
        hStep1.trans <|
          (LieModule.Pullback.congr (LieHom.inl K (G 0) (∀ j : Fin m, G' j)) eFst).trans hStep2
    | succ k' =>
      have _ : LieModule.IsTrivial (G 0) (F 0) := htriv 0 (Fin.succ_ne_zero k').symm
      have hdim0 : Module.finrank K (F 0) = 1 :=
        LieModule.finrank_eq_one_of_isIrreducible_of_isTrivial (K := K) (L := G 0) (V := F 0)
      let eL : F 0 ≃ₗ[K] K := linearEquivSelfOfFinrankOne hdim0
      let eSnd := LieModule.ExtTensor.equivPullbackSnd
        (L₁ := G 0) (L₂ := ∀ j : Fin m, G' j)
        (V₁ := F 0) (V₂ := LieModule.IterExtTensor K F') eL
      have hsingleS :
          (LieEquiv.piFinSucc K G).toLieHom.comp (LieHom.single K G k'.succ) =
            (LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k') := by
        refine LieHom.ext fun x ↦ Prod.ext ?_ (funext fun j ↦ ?_)
        · simp [LieHom.single_apply]
        · simp only [LieEquiv.coe_toLieHom, LieHom.comp_apply, LieHom.single_apply,
            LieEquiv.piFinSucc_apply, LieHom.inr_apply, G']
          by_cases hjk : j = k'
          · subst hjk; simp
          · have hsucc : j.succ ≠ k'.succ := fun h ↦ hjk (Fin.succ_injective _ h)
            simp [Pi.single_eq_of_ne, hjk, hsucc]
      have hsnd_inr :
          (LieHom.snd K (G 0) (∀ j : Fin m, G' j)).comp
              ((LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k')) =
            LieHom.single K G' k' := by
        ext x j; rfl
      let hStep1 :
          LieModule.Pullback (LieHom.single K G k'.succ)
            (LieModule.Pullback (LieEquiv.piFinSucc K G).toLieHom
              (LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F'))) ≃ₗ⁅K, G k'.succ⁆
            LieModule.Pullback
              ((LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k'))
              (LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F')) :=
        { __ := LinearEquiv.refl K _
          map_lie' := fun {x v} ↦ by
            let v' : LieModule.ExtTensor K (F 0) (LieModule.IterExtTensor K F') := v
            change ⁅(LieEquiv.piFinSucc K G).toLieHom (LieHom.single K G k'.succ x), v'⁆ =
              ⁅(LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k') x, v'⁆
            rw [← LieHom.comp_apply, hsingleS] }
      let hStep2 :
          LieModule.Pullback
            ((LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k'))
            (LieModule.Pullback (LieHom.snd K (G 0) (∀ j : Fin m, G' j))
              (LieModule.IterExtTensor K F')) ≃ₗ⁅K, G' k'⁆
            LieModule.Pullback (LieHom.single K G' k') (LieModule.IterExtTensor K F') :=
        { __ := LinearEquiv.refl K _
          map_lie' := fun {x v} ↦ by
            let v' : LieModule.IterExtTensor K F' := v
            change ⁅(LieHom.snd K (G 0) (∀ j : Fin m, G' j)).comp
                  ((LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k')) x, v'⁆ =
              ⁅LieHom.single K G' k' x, v'⁆
            rw [hsnd_inr] }
      exact (LieModule.Pullback.congr (LieHom.single K G k'.succ) eSucc).trans <|
        hStep1.trans <|
          (LieModule.Pullback.congr
            ((LieHom.inr K (G 0) (∀ j : Fin m, G' j)).comp (LieHom.single K G' k')) eSnd).trans <|
            hStep2.trans <|
              iterExtTensorPullbackSingleEquiv (G := G') F' k' fun j hjk ↦
                htriv j.succ fun h ↦ hjk (Fin.succ_injective _ h)

private theorem exists_iterExtTensor_deltaEquiv_and_isTrivial_iff
    {K g : Type*} {W : Type w} {m : ℕ} {G : Fin m → Type*}
    [Field K] [IsAlgClosed K]
    [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [AddCommGroup W] [Module K W] [LieRingModule g W] [LieModule K g W]
    [FiniteDimensional K W] [LieModule.IsIrreducible K g W]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (δ : K) :
    ∃ (F : Fin m → Type w)
      (_ : ∀ i, AddCommGroup (F i)) (_ : ∀ i, Module K (F i))
      (_ : ∀ i, LieRingModule (G i) (F i)) (_ : ∀ i, LieModule K (G i) (F i))
      (_ : ∀ i, FiniteDimensional K (F i)) (_ : ∀ i, LieModule.IsIrreducible K (G i) (F i)),
      Nonempty (LieModule.IterExtTensor K F ≃ₗ⁅K, ∀ i, G i⁆
          LieModule.Pullback eG.symm.toLieHom W) ∧
        Nonempty (LieModule.deltaDerivationSubmodule K g W δ ≃ₗ[K]
          LieModule.deltaDerivationSubmodule K (∀ i, G i) (LieModule.IterExtTensor K F) δ) ∧
        ∀ j : Fin m,
          LieModule.IsTrivial (G j) (F j) ↔
            LieModule.IsTrivial (G j)
              (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G j)) W) := by
  let W_pi := LieModule.Pullback eG.symm.toLieHom W
  have _ : LieModule.IsIrreducible K (∀ i, G i) W_pi :=
    LieModule.Pullback.isIrreducible_of_surjective _ eG.symm.surjective
  let eDerG := derDeltaLieEquiv (V := W) eG δ
  obtain ⟨F, iAdd, iMod, iLRM, iLM, iFin, iIrr, ⟨eF⟩⟩ :=
    LieModule.exists_iterExtTensor_equiv_of_isIrreducible (K := K) (L := G) (V := W_pi)
  have _ : ∀ j : Fin m, Nontrivial (F j) :=
    fun j ↦ LieModule.nontrivial_of_isIrreducible K (G j) (F j)
  let eDerF := LieModule.deltaDerivationSubmoduleCongrRight eF δ
  refine ⟨F, iAdd, iMod, iLRM, iLM, iFin, iIrr, ⟨eF⟩, ⟨eDerG.trans eDerF.symm⟩, fun j ↦ ?_⟩
  have ePull :
      LieModule.Pullback (LieHom.single K G j) (LieModule.IterExtTensor K F) ≃ₗ⁅K, G j⁆
        LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G j)) W :=
    (LieModule.Pullback.congr (LieHom.single K G j) eF).trans
      (pullbackCompEquiv (LieHom.single K G j) eG.symm.toLieHom).symm
  rw [← isTrivial_pullback_single_iterExtTensor_iff (K := K) F j,
    isTrivial_iff_of_lieModuleEquiv ePull]

/-- When a finite-dimensional irreducible `g`-module `W` over `g ≃ ∀ i : Fin m, G i` is nontrivial
over `G k` and trivial over `G l` for all `l ≠ k`, `Der_δ(g, W)` (`δ ≠ 1`) is `K`-linearly
equivalent to `Der_δ(G k, W)`. -/
theorem derDeltaSemisimpleIrredEquivSingle
    {K g W : Type*} {m : ℕ} {G : Fin m → Type*}
    [Field K] [IsAlgClosed K]
    [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [∀ i, LieAlgebra.IsSimple K (G i)]
    [AddCommGroup W] [Module K W] [LieRingModule g W] [LieModule K g W]
    [FiniteDimensional K W] [LieModule.IsIrreducible K g W]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) {δ : K} (hδ : δ ≠ 1) (k : Fin m)
    (hnt : ¬ LieModule.IsTrivial (G k)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W))
    (htriv : ∀ l : Fin m, l ≠ k → LieModule.IsTrivial (G l)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) W)) :
    Nonempty
      (LieModule.deltaDerivationSubmodule K g W δ ≃ₗ[K]
        LieModule.deltaDerivationSubmodule K (G k)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W) δ) := by
  obtain ⟨F, _, _, _, _, _, _, ⟨eF⟩, ⟨eDer⟩, hFactorTriv⟩ :=
    exists_iterExtTensor_deltaEquiv_and_isTrivial_iff (W := W) eG δ
  have hFnt : ¬ LieModule.IsTrivial (G k) (F k) := fun ht ↦ hnt ((hFactorTriv k).mp ht)
  have hFtriv : ∀ l : Fin m, l ≠ k → LieModule.IsTrivial (G l) (F l) :=
    fun l hlk ↦ (hFactorTriv l).mpr (htriv l hlk)
  let eSingle := derDeltaIterExtTensorPiEquivSingle K G F
    (fun j ↦ LieAlgebra.derivedSeries_one_eq_top_of_isSimple K (G j)) hδ k hFnt hFtriv
  let eFk : F k ≃ₗ⁅K, G k⁆
      LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W :=
    (iterExtTensorPullbackSingleEquiv F k hFtriv).symm.trans
      ((LieModule.Pullback.congr (LieHom.single K G k) eF).trans
        (pullbackCompEquiv (LieHom.single K G k) eG.symm.toLieHom).symm)
  exact ⟨eDer.trans (eSingle.trans (LieModule.deltaDerivationSubmoduleCongrRight eFk δ))⟩

private theorem derDeltaSemisimpleIrred_eq_bot_of_all_trivial
    {K g W : Type*} {m : ℕ} {G : Fin m → Type*}
    [Field K] [IsAlgClosed K]
    [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [∀ i, LieAlgebra.IsSimple K (G i)]
    [AddCommGroup W] [Module K W] [LieRingModule g W] [LieModule K g W]
    [FiniteDimensional K W] [LieModule.IsIrreducible K g W]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) {δ : K} (hδ : δ ≠ 1)
    (htriv : ∀ i : Fin m, LieModule.IsTrivial (G i)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W)) :
    LieModule.deltaDerivationSubmodule K g W δ = ⊥ := by
  obtain ⟨F, _, _, _, _, _, _, _, ⟨eDer⟩, hFactorTriv⟩ :=
    exists_iterExtTensor_deltaEquiv_and_isTrivial_iff (W := W) eG δ
  have hbotF := derDeltaIterExtTensorPi_eq_bot_of_all_trivial K G F
    (fun j ↦ LieAlgebra.derivedSeries_one_eq_top_of_isSimple K (G j)) hδ
    (fun j ↦ (hFactorTriv j).mpr (htriv j))
  exact deltaDerivationSubmodule_eq_bot_of_eq_bot_of_equiv eDer hbotF

private theorem derDeltaSemisimpleIrred_eq_bot_of_two_nontrivial
    {K g W : Type*} {m : ℕ} {G : Fin m → Type*}
    [Field K] [IsAlgClosed K]
    [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [∀ i, LieAlgebra.IsSimple K (G i)]
    [AddCommGroup W] [Module K W] [LieRingModule g W] [LieModule K g W]
    [FiniteDimensional K W] [LieModule.IsIrreducible K g W]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) {δ : K} (hδ : δ ≠ 1)
    (htwo : ∃ i j : Fin m, i ≠ j ∧
      ¬ LieModule.IsTrivial (G i)
        (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W) ∧
      ¬ LieModule.IsTrivial (G j)
        (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G j)) W)) :
    LieModule.deltaDerivationSubmodule K g W δ = ⊥ := by
  obtain ⟨F, _, _, _, _, _, _, _, ⟨eDer⟩, hFactorTriv⟩ :=
    exists_iterExtTensor_deltaEquiv_and_isTrivial_iff (W := W) eG δ
  obtain ⟨i, j, hij, hnti, hntj⟩ := htwo
  have hbotF := derDeltaIterExtTensorPi_eq_bot_of_two_nontrivial K G F
    (fun l ↦ LieAlgebra.derivedSeries_one_eq_top_of_isSimple K (G l)) hδ
    ⟨i, j, hij, fun ht ↦ hnti ((hFactorTriv i).mp ht), fun ht ↦ hntj ((hFactorTriv j).mp ht)⟩
  exact deltaDerivationSubmodule_eq_bot_of_eq_bot_of_equiv eDer hbotF

/-- **Semisimple-algebra + irreducible-module assembly**:
Given a simple-ideal product decomposition `eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i` of a finite-dimensional
semisimple Lie `K`-algebra `g` over an algebraically closed field `K` of characteristic zero, a
finite-dimensional irreducible `g`-module `W`, and `δ ≠ 1`, `deltaDerivationSubmodule K g W δ` is
nonzero if and only if there exists a unique simple factor index `i : Fin m` such that `W` is
nontrivial and irreducible over `G i`, trivial over `G l` for all `l ≠ i`,
`Der_δ(g, W) ≃ₗ[K] Der_δ(G i, W)`, and `(i, W)` belongs to one of the three mutually disjoint
exceptional regimes. -/
theorem semisimple_irred_delta_classification
    {K g W : Type*} {m : ℕ} {G : Fin m → Type*}
    [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [∀ i, FiniteDimensional K (G i)] [∀ i, LieAlgebra.IsSimple K (G i)]
    [AddCommGroup W] [Module K W] [LieRingModule g W] [LieModule K g W]
    [FiniteDimensional K W] [LieModule.IsIrreducible K g W]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) {δ : K} (hδ : δ ≠ 1) :
    LieModule.deltaDerivationSubmodule K g W δ ≠ ⊥ ↔
      ∃! i : Fin m,
        ¬ LieModule.IsTrivial (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W) ∧
        (∀ l : Fin m, l ≠ i →
          LieModule.IsTrivial (G l)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) W)) ∧
        LieModule.IsIrreducible K (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W) ∧
        Nonempty
          (LieModule.deltaDerivationSubmodule K g W δ ≃ₗ[K]
            LieModule.deltaDerivationSubmodule K (G i)
              (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W) δ) ∧
        ((∃ n : ℕ, 1 ≤ n ∧ δ = -2 / (n : K) ∧
            Nonempty (G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
            (∀ φ : G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
              Nonempty (LieModule.Pullback φ.symm.toLieHom
                  (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W) ≃ₗ⁅K,
                    SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)) ∧
            Module.finrank K (LieModule.deltaDerivationSubmodule K g W δ) = n + 3) ∨
         (∃ n : ℕ, 3 ≤ n ∧ δ = 2 / ((n : K) + 2) ∧
            Nonempty (G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
            (∀ φ : G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
              Nonempty (LieModule.Pullback φ.symm.toLieHom
                  (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W) ≃ₗ⁅K,
                    SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)) ∧
            Module.finrank K (LieModule.deltaDerivationSubmodule K g W δ) = n - 1) ∨
         (δ = (2 : K)⁻¹ ∧
            Nonempty (G i ≃ₗ⁅K, G i⁆
              LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) W) ∧
            Module.finrank K (LieModule.deltaDerivationSubmodule K g W δ) = 1)) := by
  constructor
  · intro hne
    let W_pi := LieModule.Pullback eG.symm.toLieHom W
    have _ : LieModule.IsIrreducible K (∀ i, G i) W_pi :=
      LieModule.Pullback.isIrreducible_of_surjective _ eG.symm.surjective
    rcases LieModule.isIrreducible_pi_trichotomy (K := K) (L := G) (V := W_pi) with
      ⟨htriv_pi, _⟩ | ⟨k, ⟨hntk, htrivk, hirrk⟩, hk_uniq⟩ | ⟨i, j, hij, hnti, hntj⟩
    · exfalso
      apply hne
      refine derDeltaSemisimpleIrred_eq_bot_of_all_trivial eG hδ fun i ↦ ?_
      have htriv_i : LieModule.IsTrivial (G i) (LieModule.Pullback (LieHom.single K G i) W_pi) :=
        LieModule.Pullback.instIsTrivial (V := W_pi) (LieHom.single K G i)
      rw [LieModule.Pullback.isTrivial_iff]
      intro x w
      exact (LieModule.Pullback.isTrivial_iff (V := W_pi) _).mp htriv_i x w
    · have hntk' : ¬ LieModule.IsTrivial (G k)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W) := by
        intro htriv
        apply hntk
        rw [LieModule.Pullback.isTrivial_iff]
        intro x w
        exact (LieModule.Pullback.isTrivial_iff _).mp htriv x w
      have htrivk' : ∀ l : Fin m, l ≠ k →
          LieModule.IsTrivial (G l)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) W) := by
        intro l hlk
        rw [LieModule.Pullback.isTrivial_iff]
        intro x w
        exact (LieModule.Pullback.isTrivial_iff _).mp (htrivk l hlk) x w
      have hirrk' : LieModule.IsIrreducible K (G k)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W) := by
        have ePull :
            LieModule.Pullback (LieHom.single K G k) W_pi ≃ₗ⁅K, G k⁆
              LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W :=
          (pullbackCompEquiv (LieHom.single K G k) eG.symm.toLieHom).symm
        refine { eq_bot_or_eq_top := fun N ↦ ?_, exists_pair_ne := hirrk.exists_pair_ne }
        let M : LieSubmodule K (G k) (LieModule.Pullback (LieHom.single K G k) W_pi) :=
          N.comap ePull.toLieModuleHom
        rcases IsSimpleOrder.eq_bot_or_eq_top M with hM | hM
        · left
          rw [LieSubmodule.eq_bot_iff] at hM ⊢
          intro w hw
          have hwM : ePull.symm w ∈ M := by
            change ePull (ePull.symm w) ∈ N
            rwa [ePull.apply_symm_apply]
          have h0 := hM (ePull.symm w) hwM
          simpa using congrArg ePull h0
        · right
          rw [eq_top_iff] at hM ⊢
          intro w _
          have hwM : ePull.symm w ∈ M := hM (LieSubmodule.mem_top _)
          change ePull (ePull.symm w) ∈ N at hwM
          rwa [ePull.apply_symm_apply] at hwM
      obtain ⟨eDer⟩ := derDeltaSemisimpleIrredEquivSingle eG hδ k hntk' htrivk'
      have hne_k : LieModule.deltaDerivationSubmodule K (G k)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W) δ ≠ ⊥ :=
        (deltaDerivationSubmodule_ne_bot_iff_of_equiv eDer).mp hne
      have hclass := simple_irred_delta_classification
        (g := G k)
        (V := LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k)) W) hδ hne_k
      refine ⟨k, ⟨hntk', htrivk', hirrk', ⟨eDer⟩, ?_⟩, fun k' ⟨hntk'', htrivk'', hirrk'', _⟩ ↦ ?_⟩
      · rcases hclass with ⟨n, hn, hδ_eq, hsl2, hfor_all, hdim⟩ |
          ⟨n, hn, hδ_eq, hsl2, hfor_all, hdim⟩ | ⟨hδ_eq, hadj, hdim⟩
        · exact Or.inl ⟨n, hn, hδ_eq, hsl2, hfor_all, eDer.finrank_eq.trans hdim⟩
        · exact Or.inr (Or.inl ⟨n, hn, hδ_eq, hsl2, hfor_all, eDer.finrank_eq.trans hdim⟩)
        · exact Or.inr (Or.inr ⟨hδ_eq, hadj, eDer.finrank_eq.trans hdim⟩)
      · refine hk_uniq k' ⟨?_, fun l hlk' ↦ ?_, ?_⟩
        · intro ht
          apply hntk''
          rw [LieModule.Pullback.isTrivial_iff]
          intro x w
          exact (LieModule.Pullback.isTrivial_iff _).mp ht x w
        · rw [LieModule.Pullback.isTrivial_iff]
          intro x w
          exact (LieModule.Pullback.isTrivial_iff _).mp (htrivk'' l hlk') x w
        · have ePull :
              LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k')) W ≃ₗ⁅K, G k'⁆
                LieModule.Pullback (LieHom.single K G k') W_pi :=
            pullbackCompEquiv (LieHom.single K G k') eG.symm.toLieHom
          refine { eq_bot_or_eq_top := fun N ↦ ?_, exists_pair_ne := hirrk''.exists_pair_ne }
          let M : LieSubmodule K (G k')
              (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G k')) W) :=
            N.comap ePull.toLieModuleHom
          rcases IsSimpleOrder.eq_bot_or_eq_top M with hM | hM
          · left
            rw [LieSubmodule.eq_bot_iff] at hM ⊢
            intro w hw
            have hwM : ePull.symm w ∈ M := by
              change ePull (ePull.symm w) ∈ N
              rwa [ePull.apply_symm_apply]
            have h0 := hM (ePull.symm w) hwM
            simpa using congrArg ePull h0
          · right
            rw [eq_top_iff] at hM ⊢
            intro w _
            have hwM : ePull.symm w ∈ M := hM (LieSubmodule.mem_top _)
            change ePull (ePull.symm w) ∈ N at hwM
            rwa [ePull.apply_symm_apply] at hwM
    · exfalso
      apply hne
      refine derDeltaSemisimpleIrred_eq_bot_of_two_nontrivial eG hδ ⟨i, j, hij, ?_, ?_⟩
      · intro ht
        apply hnti
        rw [LieModule.Pullback.isTrivial_iff]
        intro x w
        exact (LieModule.Pullback.isTrivial_iff _).mp ht x w
      · intro ht
        apply hntj
        rw [LieModule.Pullback.isTrivial_iff]
        intro x w
        exact (LieModule.Pullback.isTrivial_iff _).mp ht x w
  · rintro ⟨i, ⟨_, _, _, _, hreg⟩, _⟩
    have hpos : 0 < Module.finrank K (LieModule.deltaDerivationSubmodule K g W δ) := by
      rcases hreg with ⟨n, _, _, _, _, hdim⟩ | ⟨n, hn, _, _, _, hdim⟩ | ⟨_, _, hdim⟩ <;> omega
    exact Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hpos)

end SemisimpleIrreducible

end Papers.arxiv_2211_06645
