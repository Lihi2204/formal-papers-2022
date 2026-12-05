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
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Radical

/-!
# Source Discrepancies and Formal Counterexamples

This module formalizes compiling Lean 4 counterexamples on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers for two discrepancies in Arezoo Zohrabi and Pasha Zusmanovich,
*"A $\delta$-first Whitehead Lemma"* (`arXiv:2211.06645v2`, *J. Algebra* **573** (2021), 476–491),
under standard Lean axioms:

1. **Counterexample 1 (`lemma_u_dim_le_three_counterexample`, Lemma 8,
   line 450)**:
   Lemma 8 asserts that if a nonzero $\delta$-derivation $D : \mathfrak{g} \to V$ from a
   finite-dimensional simple Lie algebra $\mathfrak{g}$ over an algebraically closed field of
   characteristic zero into a finite-dimensional irreducible $\mathfrak{g}$-module $V$ satisfies
   $e_\alpha \bullet v = 0$ and $D(e_\alpha) = 0$ for some $v \neq 0$, some root $\beta$, and all
   roots $\alpha \neq \beta$, then $\mathfrak{g} \simeq \mathfrak{sl}(2)$ and $\dim V \le 3$.
   While $\mathfrak{g} \simeq \mathfrak{sl}(2)$ holds unconditionally (proved in
   `nonempty_lieEquiv_slFinTwo_of_root_vanishing`), the bound $\dim V \le 3$ fails for
   $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$, $V = V(3)$ ($\dim V = 4$),
   $\delta = -2/3$, $D = D^{(1)}$ (mapping $f \mapsto v_0$ and $e, h \mapsto 0$), $v = v_0$, and
   $\beta = -\alpha$, because $f^3 \bullet v_0 = 6 v_3 \neq 0$.

2. **Counterexample 2 (`mainTheorem_derOne_equiv_V_counterexample`, Main Theorem item (i),
   line 111)**:
   Item (i) of the Main Theorem states that when $\delta = 1$ and $\mathrm{Der}_1(\mathfrak{g}, V)$
   is nonzero, $\mathrm{Der}_1(\mathfrak{g}, V) \simeq V$. By Whitehead's First Lemma, the space of
   inner derivations is instead isomorphic to $V / V^{\mathfrak{g}}$. Over
   $\overline{\mathbb{Q}}$ with $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ and
   $V = V(2) \times V(0)$, $\dim \mathrm{Der}_1(\mathfrak{g}, V) = 3 \neq 4 = \dim V$, so
   $\mathrm{Der}_1(\mathfrak{g}, V)$ is nontrivial yet not linearly isomorphic to $V$.

## Main declarations

* `Papers.arxiv_2211_06645.lemma_u_dim_le_three_counterexample`
* `Papers.arxiv_2211_06645.mainTheorem_derOne_equiv_V_counterexample`
-/

public section

namespace Papers.arxiv_2211_06645

open LieAlgebra LieModule Module TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isSimple_slFinTwo_ce (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (SpecialLinear.sl (Fin 2) K) where
  eq_bot_or_eq_top J := by
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      have hne : ∃ x : SpecialLinear.sl (Fin 2) K, x ∈ J ∧ x ≠ 0 := by
        by_contra! hall; exact hJ ((LieSubmodule.eq_bot_iff J).mpr hall)
      obtain ⟨x, hxJ, hx0⟩ := hne
      let f : J →ₗ⁅K⁆ Matrix (Fin 2) (Fin 2) K :=
        (SpecialLinear.sl (Fin 2) K).incl.comp J.incl
      have hIde : f.IsIdealMorphism := by
        rw [LieHom.isIdealMorphism_iff]; intro A y
        obtain ⟨X, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq (R := K) (n := Fin 2)
          (fun _ ↦ isUnit_iff_ne_zero.mpr (by norm_num)) A
        refine ⟨⟨⁅X, (y : SpecialLinear.sl (Fin 2) K)⁆, J.lie_mem y.2⟩, ?_⟩
        simp [f, LieRing.of_associative_ring_bracket, add_mul, mul_add]
      have hx_not_center :
          (x : Matrix (Fin 2) (Fin 2) K) ∉ center K (Matrix (Fin 2) (Fin 2) K) := by
        intro hc
        let _ : Invertible (Fintype.card (Fin 2) : K) := invertibleOfNonzero (by norm_num)
        have hder : (x : Matrix (Fin 2) (Fin 2) K) ∈
            (derivedSeries K (Matrix (Fin 2) (Fin 2) K) 1).toSubmodule := by
          rw [TauCeti.derivedSeries_one_eq_slIdeal K (Fin 2), LieSubmodule.mem_toSubmodule,
            TauCeti.mem_slIdeal_iff]
          exact x.2
        exact hx0 (Subtype.ext
          ((TauCeti.isCompl_center_derivedSeries_one_matrix K (Fin 2)).disjoint.le_bot ⟨hc, hder⟩))
      have hsl_le : TauCeti.slIdeal K (Fin 2) ≤ f.idealRange :=
        TauCeti.slIdeal_le_of_notMem_center f.idealRange (by norm_num)
          (f.mem_idealRange ⟨x, hxJ⟩) hx_not_center
      rw [eq_top_iff]; intro y _
      have hy_mem : (y : Matrix (Fin 2) (Fin 2) K) ∈ f.idealRange :=
        hsl_le ((TauCeti.mem_slIdeal_iff (R := K) (n := Fin 2)).mpr y.2)
      rw [← LieIdeal.mem_toLieSubalgebra, hIde.eq] at hy_mem
      obtain ⟨z, hz⟩ := hy_mem
      exact (Subtype.ext hz : (z.1 : SpecialLinear.sl (Fin 2) K) = y) ▸ z.2
  non_abelian h := by
    have ht := TauCeti.isSl2Triple_single (R := K) (n := Fin 2) (i := (0 : Fin 2)) (j := 1)
      (by decide)
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans (h.trivial
      (⟨Matrix.single (0 : Fin 2) 1 (1 : K), by simp⟩ : SpecialLinear.sl (Fin 2) K)
      (⟨Matrix.single (1 : Fin 2) 0 (1 : K), by simp⟩ : SpecialLinear.sl (Fin 2) K)))

private theorem lemma_u_dim_le_three_counterexample_aux
    (K : Type*) [Field K] [CharZero K] :
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let H := TauCeti.slTwoDiagonalCartan K
    let V := TauCeti.Sl2Std K 3
    let δ : K := (-2 : K) / 3
    let D : g →ₗ[K] V := (sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩ : g →ₗ[K] V)
    let v : V := TauCeti.Sl2Std.basis K 3 0
    let β : H.root := -TauCeti.slTwoRootIndex K
    LieAlgebra.IsSimple K g ∧
      H.IsCartanSubalgebra ∧
      LieModule.IsTriangularizable K H g ∧
      LieModule.IsIrreducible K g V ∧
      D ≠ 0 ∧
      LieModule.IsDeltaDerivation δ D ∧
      v ≠ 0 ∧
      (∀ α : H.root, α ≠ β → ∀ e' ∈ LieAlgebra.rootSpace H α.1, ⁅e', v⁆ = 0 ∧ D e' = 0) ∧
      Module.finrank K V = 4 ∧
      ¬ Module.finrank K V ≤ 3 := by
  intro g H V δ D v β
  let _ : LieAlgebra.IsSimple K g := isSimple_slFinTwo_ce K
  have hD_eq : D = (slFinTwoBasis K).constr K ![0, Sl2Std.basisVector K 3 0, 0] := by
    simp [D, sl2NegTwoDivNBasis_apply_n_add_two]
  have hDe : D (slFinTwoBasis K 0) = 0 := by
    rw [hD_eq, Basis.constr_basis]; rfl
  have hDf : D (slFinTwoBasis K 1) = v := by
    rw [hD_eq, Basis.constr_basis]
    exact Sl2Std.basisVector_eq_basis (by omega : 0 < 3 + 1)
  have hv_ne : v ≠ 0 := (Sl2Std.basis K 3).ne_zero 0
  have hD_ne : D ≠ 0 := fun h0 ↦ hv_ne (by
    rw [← hDf, h0, LinearMap.zero_apply])
  have hD_delta : LieModule.IsDeltaDerivation δ D := by
    have hmem := (sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩).2
    rw [LieModule.mem_deltaDerivationSubmodule_iff] at hmem
    have hδ : (-2 / ((3 : ℕ) : K)) = δ := by norm_num [δ]
    exact Eq.subst (motive := fun x ↦ LieModule.IsDeltaDerivation x D) hδ hmem
  have hev : ⁅slFinTwoBasis K 0, v⁆ = 0 := by
    rw [Sl2Std.lie_slFinTwoBasis_zero, Sl2Std.raise_basis_zero]
  have hroot_span :
      (LieAlgebra.rootSpace H (TauCeti.slTwoRoot K)).toSubmodule = K ∙ slFinTwoBasis K 0 := by
    refine LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span (TauCeti.slTwoRoot K)
      TauCeti.slTwoRoot_isNonZero (slFinTwoBasis K 0) ((slFinTwoBasis K).ne_zero 0) ?_
    rw [slFinTwoBasis_zero]
    exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1
  have hdim : Module.finrank K V = 4 := Sl2Std.finrank_eq (K := K) (n := 3)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hD_ne, hD_delta, hv_ne,
    fun α hαβ e' he' ↦ ?_, hdim, by omega⟩
  have hα_eq : α.1 = TauCeti.slTwoRoot K := by
    rcases TauCeti.eq_slTwoRoot_or_eq_neg_slTwoRoot (H.isNonZero_coe_root α) with h1 | h2
    · exact h1
    · have h2' : (α : LieModule.Weight K H g) = ((-TauCeti.slTwoRootIndex K : H.root) :
          LieModule.Weight K H g) := by
        simpa [TauCeti.coe_slTwoRootIndex] using h2
      exact absurd (Subtype.ext h2' : α = -TauCeti.slTwoRootIndex K) hαβ
  have he'_mem : e' ∈ K ∙ slFinTwoBasis K 0 := by
    rw [← hroot_span, LieSubmodule.mem_toSubmodule, ← hα_eq]
    exact he'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he'_mem
  refine ⟨?_, ?_⟩
  · rw [smul_lie, hev, smul_zero]
  · rw [map_smul, hDe, smul_zero]

private theorem mainTheorem_derOne_equiv_V_counterexample_aux
    (K : Type*) [Field K] [CharZero K] :
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let V := TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0
    LieAlgebra.IsSemisimple K g ∧
      FiniteDimensional K V ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K)) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (1 : K)) = 3 ∧
      Module.finrank K V = 4 ∧
      IsEmpty (LieModule.deltaDerivationSubmodule K g V (1 : K) ≃ₗ[K] V) ∧
      Nonempty
        ((V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule) ≃ₗ[K]
          LieModule.deltaDerivationSubmodule K g V (1 : K)) := by
  intro g V
  let _ : LieAlgebra.IsSimple K g := isSimple_slFinTwo_ce K
  have hdim_der :
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (1 : K)) = 3 := by
    have eProd :=
      LieModule.deltaDerivationSubmoduleProdEquiv K g (TauCeti.Sl2Std K 2) (TauCeti.Sl2Std K 0)
        (1 : K)
    rw [eProd.finrank_eq, Module.finrank_prod,
      slFinTwo_derOne_finrank (K := K) 2 (by omega),
      slFinTwo_deltaDerivationSubmodule_zero_eq_bot (K := K) (1 : K),
      finrank_bot]
  have hdim_V : Module.finrank K V = 4 := by
    rw [Module.finrank_prod, Sl2Std.finrank_eq (K := K) (n := 2),
      Sl2Std.finrank_eq (K := K) (n := 0)]
  have hnt : Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K)) :=
    Module.finrank_pos_iff (R := K).mp (by omega)
  have hempty : IsEmpty (LieModule.deltaDerivationSubmodule K g V (1 : K) ≃ₗ[K] V) :=
    ⟨fun e ↦ by
      have h := e.finrank_eq
      omega⟩
  refine ⟨inferInstance, inferInstance, hnt, hdim_der, hdim_V, hempty,
    ⟨LieModule.innerDeltaDerivationEquivQuot K g V⟩⟩

/-- **Counterexample 1 (Lemma 8)**: Over `K = AlgebraicClosure ℚ`, for the
finite-dimensional simple Lie algebra `g = sl (Fin 2) K`, its splitting diagonal Cartan
subalgebra `H = TauCeti.slTwoDiagonalCartan K`, the `4`-dimensional irreducible `g`-module
`V = TauCeti.Sl2Std K 3` (`V(3)`), and `δ = -2 / 3`, the weight-`1` basis `δ`-derivation
`D = sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩` (sending `f ↦ v₀` and `e, h ↦ 0`), the
highest-weight vector `v = v₀`, and the negative root `β = -α` satisfy all hypotheses of Lemma 8
(`D ≠ 0`, `LieModule.IsDeltaDerivation δ D`, `v ≠ 0`, and `⁅e', v⁆ = 0 ∧ D e' = 0` for all roots
`α ≠ β` and all `e' ∈ LieAlgebra.rootSpace H α.1`), yet `Module.finrank K V = 4` (so
`¬ Module.finrank K V ≤ 3`). -/
theorem lemma_u_dim_le_three_counterexample :
    let K := AlgebraicClosure ℚ
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let H := TauCeti.slTwoDiagonalCartan K
    let V := TauCeti.Sl2Std K 3
    let δ : K := (-2 : K) / 3
    let D : g →ₗ[K] V := (sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩ : g →ₗ[K] V)
    let v : V := TauCeti.Sl2Std.basis K 3 0
    let β : H.root := -TauCeti.slTwoRootIndex K
    LieAlgebra.IsSimple K g ∧
      H.IsCartanSubalgebra ∧
      LieModule.IsTriangularizable K H g ∧
      LieModule.IsIrreducible K g V ∧
      D ≠ 0 ∧
      LieModule.IsDeltaDerivation δ D ∧
      v ≠ 0 ∧
      (∀ α : H.root, α ≠ β → ∀ e' ∈ LieAlgebra.rootSpace H α.1, ⁅e', v⁆ = 0 ∧ D e' = 0) ∧
      Module.finrank K V = 4 ∧
      ¬ Module.finrank K V ≤ 3 :=
  lemma_u_dim_le_three_counterexample_aux (AlgebraicClosure ℚ)

/-- **Counterexample 2 (Main Theorem, item (i))**: Over `K = AlgebraicClosure ℚ`, for the
finite-dimensional semisimple Lie algebra `g = sl (Fin 2) K` and the finite-dimensional reducible
`g`-module `V = TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0` (`V(2) ⊕ V(0)`, which has a `1`-dimensional
invariant subspace `V^g ≃ V(0)`), the space of `1`-derivations `Der_1(g, V)` is nonzero
(`Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K))`) and has `K`-dimension `3`,
whereas `Module.finrank K V = 4`. Consequently `IsEmpty (LieModule.deltaDerivationSubmodule K g V 1
≃ₗ[K] V)`, refuting the literal isomorphism `Der_1(g, V) ≃ V` in Main Theorem item (i) (the
correct general isomorphism being
`Der_1(g, V) ≃ₗ[K] V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule`
via `LieModule.innerDeltaDerivationEquivQuot`). -/
theorem mainTheorem_derOne_equiv_V_counterexample :
    let K := AlgebraicClosure ℚ
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let V := TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0
    LieAlgebra.IsSemisimple K g ∧
      FiniteDimensional K V ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K)) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (1 : K)) = 3 ∧
      Module.finrank K V = 4 ∧
      IsEmpty (LieModule.deltaDerivationSubmodule K g V (1 : K) ≃ₗ[K] V) ∧
      Nonempty
        ((V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule) ≃ₗ[K]
          LieModule.deltaDerivationSubmodule K g V (1 : K)) :=
  mainTheorem_derOne_equiv_V_counterexample_aux (AlgebraicClosure ℚ)

end Papers.arxiv_2211_06645
