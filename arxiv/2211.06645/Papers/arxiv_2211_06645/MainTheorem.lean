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

public import Papers.arxiv_2211_06645.SemisimpleAssembly
public import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Killing.Prod
import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
import TauCeti.Algebra.Lie.Weights.Rank

/-!
# Section 5 & Main Theorem: $\delta$-Derivations of Semisimple Lie Algebras into Modules

This module completes Section 5 (*"Completion of the proof of the main theorem"*, lines 868–917)
and formalizes the Main Theorem (lines 104–161) of Arezoo Zohrabi and Pasha Zusmanovich,
*"A $\delta$-first Whitehead Lemma"* (`arXiv:2211.06645v1`, *J. Algebra* **573** (2021), 476–491),
building on `Papers.arxiv_2211_06645.SemisimpleAssembly` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_06645.mainTheorem_derOne_iso`: at $\delta = 1$, every $1$-derivation is
  inner ($x \mapsto [x, v]$), $\mathrm{Der}_1(\mathfrak{g}, V) \simeq V / V^{\mathfrak{g}}$ (and
  $\mathrm{Der}_1(\mathfrak{g}, V) \simeq V$ when $V^{\mathfrak{g}} = 0$), and
  $\mathrm{Der}_1(\mathfrak{g}, V) \neq 0 \iff \neg\,\mathrm{IsTrivial}(\mathfrak{g}, V)$.
* `Papers.arxiv_2211_06645.mainTheorem_nonvanishing_iff`: necessary and sufficient criterion for
  $\mathrm{Der}_\delta(\mathfrak{g}, V) \neq 0$ for arbitrary finite-dimensional semisimple
  $\mathfrak{g}$, finite-dimensional $V$, and $\delta \in K$.
* `Papers.arxiv_2211_06645.IsNegTwoDivNMatch`, `Papers.arxiv_2211_06645.IsTwoDivNAddTwoMatch`,
  `Papers.arxiv_2211_06645.IsHalfMatch`, and
  `Papers.arxiv_2211_06645.mainTheorem_directSum_formulas`: explicit direct-sum decompositions
  and dimension formulas for $\delta = -2/n$ ($n \ge 1$), $\delta = 2/(n+2)$ ($n \ge 3$), and
  $\delta = 1/2$.
* `Papers.arxiv_2211_06645.mainTheorem_intended_domain_witness`: concrete non-degenerate
  intended-domain witness on $K = \overline{\mathbb{Q}}$,
  $\mathfrak{g} = \mathfrak{sl}_2(K) \times \mathfrak{sl}_2(K)$ (semisimple, non-simple, rank $2$),
  and $V = V(3) \boxtimes V(0)$, verifying $\dim_K \mathrm{Der}_{-2/3}(\mathfrak{g}, V) = 6$ and
  $\dim_K \mathrm{Der}_{2/5}(\mathfrak{g}, V) = 2$.
-/

public section

namespace Papers.arxiv_2211_06645

open scoped DirectSum TensorProduct
open LieAlgebra LieModule Module TauCeti

/-! ### 1. Main Theorem: `δ = 1`, nonvanishing criterion, and direct-sum formulas -/

section MainTheorem

/-- **Main Theorem (part (i), `δ = 1`, lines 110–113 of `main.tex`)**:
For a finite-dimensional semisimple Lie algebra `g` over an algebraically closed field `K` of
characteristic zero and a finite-dimensional `g`-module `V`:
1. every `1`-derivation `D : g →ₗ[K] V` is inner (`D x = ⁅x, v⁆` for some `v : V`);
2. `LieModule.deltaDerivationSubmodule K g V 1` is `K`-linearly isomorphic to
   `V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule` (and to `V` when
   `LieModule.maxTrivSubmodule K g V = ⊥`);
3. `Nontrivial (LieModule.deltaDerivationSubmodule K g V 1) ↔ ¬ LieModule.IsTrivial g V`. -/
theorem mainTheorem_derOne_iso
    {K g V : Type*} [Field K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] [LieAlgebra.IsSemisimple K g]
    [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    [FiniteDimensional K V] :
    (∀ D : g →ₗ[K] V, LieModule.IsDeltaDerivation (1 : K) D →
      ∃ v : V, D = LieModule.innerDeltaDerivation K g v) ∧
    Nonempty ((V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule) ≃ₗ[K]
      LieModule.deltaDerivationSubmodule K g V (1 : K)) ∧
    (LieModule.maxTrivSubmodule K g V = ⊥ →
      Nonempty (V ≃ₗ[K] LieModule.deltaDerivationSubmodule K g V (1 : K))) ∧
    (Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K)) ↔
      ¬ LieModule.IsTrivial g V) := by
  have _ : LieAlgebra.IsKilling K g := LieAlgebra.isKilling_of_isSemisimple K g
  refine ⟨fun _ hD ↦ LieModule.exists_eq_inner_of_isDeltaDerivation_one hD,
    ⟨LieModule.innerDeltaDerivationEquivQuot K g V⟩,
    fun hbot ↦ ⟨LieModule.innerDeltaDerivationEquiv K g V hbot⟩, ?_⟩
  constructor
  · intro hnt htriv
    have hbot : LieModule.deltaDerivationSubmodule K g V (1 : K) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun D hD ↦
        (LieModule.mem_deltaDerivationSubmodule_iff.mp
          hD).eq_zero_of_isTrivial_of_derivedSeries_eq_top
          (LieAlgebra.IsSemisimple.derivedSeries_one_eq_top K g)
    exact (Submodule.nontrivial_iff_ne_bot.mp hnt) hbot
  · intro hnt
    have hex : ∃ (x : g) (v : V), ⁅x, v⁆ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnt ⟨hall⟩
    obtain ⟨x, v, hxv⟩ := hex
    refine ⟨⟨LieModule.innerDeltaDerivationMap K g V v, 0, fun h0 ↦ hxv ?_⟩⟩
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h0) x
    simpa using h1

/-- **Main Theorem (nonvanishing criterion, lines 104–120 of `main.tex`)**:
For a finite-dimensional semisimple Lie algebra `g` over an algebraically closed field `K` of
characteristic zero, a finite-dimensional `g`-module `V`, and `δ : K`,
`LieModule.deltaDerivationSubmodule K g V δ` is nontrivial if and only if either:
- `δ = 1` and `¬ LieModule.IsTrivial g V`; or
- `δ` belongs to `{-2 / n | 1 ≤ n} ∪ {2 / (n + 2) | 3 ≤ n} ∪ {1 / 2}` and in a simple-ideal
  decomposition `g ≃ ∀ i : Fin m, S i` and an irreducible submodule decomposition `V = ⨁ j, W j`,
  at least one irreducible summand `W j` is nontrivial and irreducible over a unique simple ideal
  `S i` (trivial over `S l` for `l ≠ i`) and matches the corresponding parameter
  (`S i ≃ sl (Fin 2) K` and `W j ≃ V(n)` for `δ = -2 / n` or `δ = 2 / (n + 2)`, or `W j ≃ S i`
  for `δ = 1 / 2`). -/
theorem mainTheorem_nonvanishing_iff
    {K g V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] [LieAlgebra.IsSemisimple K g]
    [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    [FiniteDimensional K V] (δ : K) :
    Nontrivial (LieModule.deltaDerivationSubmodule K g V δ) ↔
      (δ = 1 ∧ ¬ LieModule.IsTrivial g V) ∨
      (((∃ n : ℕ, 1 ≤ n ∧ δ = -2 / (n : K)) ∨
        (∃ n : ℕ, 3 ≤ n ∧ δ = 2 / ((n : K) + 2)) ∨
        δ = (2 : K)⁻¹) ∧
       ∃ (m : ℕ) (S : Fin m → LieIdeal K g) (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, S i),
         (∀ i, IsAtom (S i)) ∧
         (∀ i, LieAlgebra.IsSimple K (S i)) ∧
         ∃ (r : ℕ) (W : Fin r → LieSubmodule K g V),
           DirectSum.IsInternal (fun j ↦ (W j).toSubmodule) ∧
           (∀ j, LieModule.IsIrreducible K g (W j)) ∧
           ∃ (j : Fin r) (i : Fin m),
             ¬ LieModule.IsTrivial (S i)
               (LieModule.Pullback
                 (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j)) ∧
             (∀ l : Fin m, l ≠ i →
               LieModule.IsTrivial (S l)
                 (LieModule.Pullback
                   (eG.symm.toLieHom.comp (LieHom.single K (fun l' ↦ S l') l)) (W j))) ∧
             LieModule.IsIrreducible K (S i)
               (LieModule.Pullback
                 (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j)) ∧
             ((∃ n : ℕ, 1 ≤ n ∧ δ = -2 / (n : K) ∧
                 Nonempty (S i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
                 ∀ φ : S i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
                   Nonempty (LieModule.Pullback φ.symm.toLieHom
                     (LieModule.Pullback
                       (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j))
                     ≃ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)) ∨
              (∃ n : ℕ, 3 ≤ n ∧ δ = 2 / ((n : K) + 2) ∧
                 Nonempty (S i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
                 ∀ φ : S i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
                   Nonempty (LieModule.Pullback φ.symm.toLieHom
                     (LieModule.Pullback
                       (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j))
                     ≃ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)) ∨
              (δ = (2 : K)⁻¹ ∧
                 Nonempty (S i ≃ₗ⁅K, S i⁆
                   LieModule.Pullback
                     (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j))))) := by
  have _ : LieAlgebra.IsKilling K g := LieAlgebra.isKilling_of_isSemisimple K g
  constructor
  · intro hnt
    by_cases hδ1 : δ = 1
    · subst hδ1
      exact Or.inl ⟨rfl, mainTheorem_derOne_iso.2.2.2.mp hnt⟩
    · right
      obtain ⟨m, S, hSatom, hSsimple, ⟨eG⟩⟩ :=
        LieAlgebra.IsSemisimple.exists_equivPi_isSimple K g
      obtain ⟨r, W, hW, hWirr⟩ :=
        TauCeti.exists_isInternal_isIrreducible_of_isKilling K g V
      let eDS := derDeltaIsInternalEquiv K g V W hW δ
      have hex_j : ∃ j : Fin r, LieModule.deltaDerivationSubmodule K g (W j) δ ≠ ⊥ := by
        by_contra hall
        push Not at hall
        have hsub_ds : Subsingleton (⨁ j : Fin r, LieModule.deltaDerivationSubmodule K g (W j) δ) :=
          ⟨fun f₁ f₂ ↦ DirectSum.ext fun j ↦ Subtype.ext <| by
            have hm1 : (f₁ j : g →ₗ[K] W j) ∈ (⊥ : Submodule K (g →ₗ[K] W j)) := by
              rw [← hall j]; exact (f₁ j).2
            have hm2 : (f₂ j : g →ₗ[K] W j) ∈ (⊥ : Submodule K (g →ₗ[K] W j)) := by
              rw [← hall j]; exact (f₂ j).2
            exact ((Submodule.mem_bot K).mp hm1).trans ((Submodule.mem_bot K).mp hm2).symm⟩
        have _ : Subsingleton (LieModule.deltaDerivationSubmodule K g V δ) :=
          eDS.toEquiv.subsingleton
        exact not_nontrivial _ hnt
      obtain ⟨j, hj_ne⟩ := hex_j
      have _ := hWirr j
      obtain ⟨i, ⟨hnti, htrivl, hirri, _, hreg⟩, _⟩ :=
        (semisimple_irred_delta_classification eG hδ1).mp hj_ne
      have hδ_param : (∃ n : ℕ, 1 ≤ n ∧ δ = -2 / (n : K)) ∨
          (∃ n : ℕ, 3 ≤ n ∧ δ = 2 / ((n : K) + 2)) ∨
          δ = (2 : K)⁻¹ := by
        rcases hreg with ⟨n, hn, hδ_eq, _, _, _⟩ | ⟨n, hn, hδ_eq, _, _, _⟩ | ⟨hδ_eq, _, _⟩
        · exact Or.inl ⟨n, hn, hδ_eq⟩
        · exact Or.inr (Or.inl ⟨n, hn, hδ_eq⟩)
        · exact Or.inr (Or.inr hδ_eq)
      refine ⟨hδ_param, m, S, eG, hSatom, hSsimple, r, W, hW, hWirr, j, i, hnti, htrivl, hirri, ?_⟩
      rcases hreg with ⟨n, hn, hδ_eq, hsl2, hfor_all, _⟩ |
        ⟨n, hn, hδ_eq, hsl2, hfor_all, _⟩ | ⟨hδ_eq, hadj, _⟩
      · exact Or.inl ⟨n, hn, hδ_eq, hsl2, hfor_all⟩
      · exact Or.inr (Or.inl ⟨n, hn, hδ_eq, hsl2, hfor_all⟩)
      · exact Or.inr (Or.inr ⟨hδ_eq, hadj⟩)
  · rintro (⟨rfl, hnt⟩ | ⟨hδ_param, m, S, eG, _, hSsimple, r, W, hW, hWirr, j, i,
        hnti, htrivl, hirri, hreg⟩)
    · exact mainTheorem_derOne_iso.2.2.2.mpr hnt
    · have hδ1 : δ ≠ 1 := by
        rcases hδ_param with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | rfl
        · exact negTwoDivN_ne_one hn
        · exact twoDivNAddTwo_ne_one (n := n) (by omega)
        · norm_num
      have _ := hWirr j
      obtain ⟨eDer_j⟩ := derDeltaSemisimpleIrredEquivSingle eG hδ1 i hnti htrivl
      have hne_i : LieModule.deltaDerivationSubmodule K (S i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j))
            δ ≠ ⊥ := by
        rcases hreg with ⟨n, hn, rfl, ⟨φ⟩, hfor_all⟩ | ⟨n, hn, rfl, ⟨φ⟩, hfor_all⟩ | ⟨rfl, hadj⟩
        · obtain ⟨ψ⟩ := hfor_all φ
          let e1 := derDeltaLieEquiv
            (V := LieModule.Pullback
              (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j))
            φ (-2 / (n : K))
          let e2 := LieModule.deltaDerivationSubmoduleCongrRight ψ (-2 / (n : K))
          have hpos : 0 < Module.finrank K
              (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
                (TauCeti.Sl2Std K n) (-2 / (n : K))) := by
            rw [slFinTwo_derNegTwoDivN_finrank n hn]; omega
          have hne_std : LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
              (TauCeti.Sl2Std K n) (-2 / (n : K)) ≠ ⊥ :=
            Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hpos)
          exact (deltaDerivationSubmodule_ne_bot_iff_of_equiv (e1.trans e2)).mpr hne_std
        · obtain ⟨ψ⟩ := hfor_all φ
          let e1 := derDeltaLieEquiv
            (V := LieModule.Pullback
              (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j))
            φ (2 / ((n : K) + 2))
          let e2 := LieModule.deltaDerivationSubmoduleCongrRight ψ (2 / ((n : K) + 2))
          have hpos : 0 < Module.finrank K
              (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
                (TauCeti.Sl2Std K n) (2 / ((n : K) + 2))) := by
            rw [slFinTwo_derTwoDivNAddTwo_finrank n (by omega)]; omega
          have hne_std : LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
              (TauCeti.Sl2Std K n) (2 / ((n : K) + 2)) ≠ ⊥ :=
            Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hpos)
          exact (deltaDerivationSubmodule_ne_bot_iff_of_equiv (e1.trans e2)).mpr hne_std
        · obtain ⟨ψ⟩ := hadj
          have hψ_mem : ψ.toLinearMap ∈ LieModule.deltaDerivationSubmodule K (S i)
              (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K (fun l ↦ S l) i)) (W j))
                (2 : K)⁻¹ :=
            LieModule.isDeltaDerivation_of_two_mul_eq_one_of_map_lie_eq (by norm_num)
              fun x y ↦ ψ.map_lie x y
          intro hbot
          have h0 : ψ.toLinearMap = 0 := (Submodule.mem_bot K).mp (hbot ▸ hψ_mem)
          have : Nontrivial (S i) := LieAlgebra.IsSimple.nontrivial K (S i)
          obtain ⟨x, hx⟩ := exists_ne (0 : S i)
          exact hx (ψ.injective ((LinearMap.congr_fun h0 x).trans ψ.map_zero.symm))
      have hne_j : LieModule.deltaDerivationSubmodule K g (W j) δ ≠ ⊥ :=
        (deltaDerivationSubmodule_ne_bot_iff_of_equiv eDer_j).mpr hne_i
      let eDS := derDeltaIsInternalEquiv K g V W hW δ
      have hnt_ds : Nontrivial (⨁ l : Fin r, LieModule.deltaDerivationSubmodule K g (W l) δ) := by
        have hex_j : ∃ D : g →ₗ[K] W j,
            D ∈ LieModule.deltaDerivationSubmodule K g (W j) δ ∧ D ≠ 0 := by
          by_contra! hall
          exact hne_j ((Submodule.eq_bot_iff _).mpr hall)
        obtain ⟨D, hDmem, hD0⟩ := hex_j
        refine ⟨⟨DirectSum.of (fun l : Fin r ↦ LieModule.deltaDerivationSubmodule K g (W l) δ)
          j ⟨D, hDmem⟩, 0, fun h0 ↦ hD0 ?_⟩⟩
        have h1 := congrArg (fun f : ⨁ l : Fin r, LieModule.deltaDerivationSubmodule K g (W l) δ ↦
          f j) h0
        simp only [DirectSum.of_eq_same, DirectSum.zero_apply] at h1
        exact congrArg Subtype.val h1
      obtain ⟨x, y, hxy⟩ := hnt_ds
      exact ⟨⟨eDS.symm x, eDS.symm y, fun h ↦ hxy (eDS.symm.injective h)⟩⟩

/-- Matching condition for the `δ = -2 / n` (`1 ≤ n`) summand `(i, j)` in the Main Theorem:
`W j` is nontrivial and irreducible over `G i`, trivial over `G l` for `l ≠ i`, `G i ≃ sl₂(K)`,
and `W j` as a `G i`-module is isomorphic to `V(n)`. -/
def IsNegTwoDivNMatch {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (n : ℕ) (i : Fin m) (j : Fin r) : Prop :=
  ¬ LieModule.IsTrivial (G i)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
    (∀ l : Fin m, l ≠ i →
      LieModule.IsTrivial (G l)
        (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) (W j))) ∧
    LieModule.IsIrreducible K (G i)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
    Nonempty (G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
    ∀ φ : G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
      Nonempty
        (LieModule.Pullback φ.symm.toLieHom
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ≃ₗ⁅K,
              SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)

/-- Definitional characterization of `IsNegTwoDivNMatch`. -/
theorem isNegTwoDivNMatch_def {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (n : ℕ) (i : Fin m) (j : Fin r) :
    IsNegTwoDivNMatch eG W n i j ↔
      ¬ LieModule.IsTrivial (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
        (∀ l : Fin m, l ≠ i →
          LieModule.IsTrivial (G l)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) (W j))) ∧
        LieModule.IsIrreducible K (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
        Nonempty (G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
        ∀ φ : G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
          Nonempty
            (LieModule.Pullback φ.symm.toLieHom
                (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ≃ₗ⁅K,
                  SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n) := Iff.rfl

/-- Matching condition for the `δ = 2 / (n + 2)` (`3 ≤ n`) summand `(i, j)` in the Main Theorem:
`W j` is nontrivial and irreducible over `G i`, trivial over `G l` for `l ≠ i`, `G i ≃ sl₂(K)`,
and `W j` as a `G i`-module is isomorphic to `V(n)`. -/
def IsTwoDivNAddTwoMatch {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (n : ℕ) (i : Fin m) (j : Fin r) : Prop :=
  ¬ LieModule.IsTrivial (G i)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
    (∀ l : Fin m, l ≠ i →
      LieModule.IsTrivial (G l)
        (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) (W j))) ∧
    LieModule.IsIrreducible K (G i)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
    Nonempty (G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
    ∀ φ : G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
      Nonempty
        (LieModule.Pullback φ.symm.toLieHom
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ≃ₗ⁅K,
              SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n)

/-- Definitional characterization of `IsTwoDivNAddTwoMatch`. -/
theorem isTwoDivNAddTwoMatch_def {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (n : ℕ) (i : Fin m) (j : Fin r) :
    IsTwoDivNAddTwoMatch eG W n i j ↔
      ¬ LieModule.IsTrivial (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
        (∀ l : Fin m, l ≠ i →
          LieModule.IsTrivial (G l)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) (W j))) ∧
        LieModule.IsIrreducible K (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
        Nonempty (G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ∧
        ∀ φ : G i ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K,
          Nonempty
            (LieModule.Pullback φ.symm.toLieHom
                (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ≃ₗ⁅K,
                  SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n) := Iff.rfl

/-- Matching condition for the `δ = 1 / 2` summand `(i, j)` in the Main Theorem:
`W j` is nontrivial and irreducible over `G i`, trivial over `G l` for `l ≠ i`, and `W j` as a
`G i`-module is isomorphic to the adjoint module `G i`. -/
def IsHalfMatch {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (i : Fin m) (j : Fin r) : Prop :=
  ¬ LieModule.IsTrivial (G i)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
    (∀ l : Fin m, l ≠ i →
      LieModule.IsTrivial (G l)
        (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) (W j))) ∧
    LieModule.IsIrreducible K (G i)
      (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
    Nonempty
      (G i ≃ₗ⁅K, G i⁆
        LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))

/-- Definitional characterization of `IsHalfMatch`. -/
theorem isHalfMatch_def {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (i : Fin m) (j : Fin r) :
    IsHalfMatch eG W i j ↔
      ¬ LieModule.IsTrivial (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
        (∀ l : Fin m, l ≠ i →
          LieModule.IsTrivial (G l)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) (W j))) ∧
        LieModule.IsIrreducible K (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
        Nonempty
          (G i ≃ₗ⁅K, G i⁆
            LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) := Iff.rfl

private noncomputable def directSumMatchReindex
    {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [IsAlgClosed K]
    [LieRing g] [LieAlgebra K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [∀ i, LieAlgebra.IsSimple K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    [FiniteDimensional K V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (hW : DirectSum.IsInternal fun j ↦ (W j).toSubmodule)
    (hWirr : ∀ j, LieModule.IsIrreducible K g (W j))
    {δ : K} (hδ : δ ≠ 1) (P : Fin m → Fin r → Prop)
    (hP_single : ∀ i j, P i j →
      ¬ LieModule.IsTrivial (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j)) ∧
        (∀ l : Fin m, l ≠ i →
          LieModule.IsTrivial (G l)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G l)) (W j))))
    (hP_of_ne_bot : ∀ j, LieModule.deltaDerivationSubmodule K g (W j) δ ≠ ⊥ → ∃ i, P i j) :
    LieModule.deltaDerivationSubmodule K g V δ ≃ₗ[K]
      ⨁ p : { p : Fin m × Fin r // P p.1 p.2 },
        LieModule.deltaDerivationSubmodule K (G p.1.1)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2)) δ := by
  have _ : ∀ j, LieModule.IsIrreducible K g (W j) := hWirr
  have hP_uniq : ∀ {j : Fin r} {i₁ i₂ : Fin m}, P i₁ j → P i₂ j → i₁ = i₂ := by
    intro j i₁ i₂ h1 h2
    by_contra hne
    exact (hP_single i₁ j h1).1 ((hP_single i₂ j h2).2 i₁ hne)
  let Q : Fin r → Prop := fun j ↦ ∃ i : Fin m, P i j
  let eIdx : { j : Fin r // Q j } ≃ { p : Fin m × Fin r // P p.1 p.2 } :=
    { toFun := fun q ↦ ⟨(q.2.choose, q.1), q.2.choose_spec⟩
      invFun := fun p ↦ ⟨p.1.2, p.1.1, p.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext
        (hP_uniq (⟨p.1.1, p.2⟩ : ∃ i : Fin m, P i p.1.2).choose_spec p.2) rfl) }
  let eSummand : (p : { p : Fin m × Fin r // P p.1 p.2 }) →
      LieModule.deltaDerivationSubmodule K g (W p.1.2) δ ≃ₗ[K]
        LieModule.deltaDerivationSubmodule K (G p.1.1)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2)) δ :=
    fun p ↦ (derDeltaSemisimpleIrredEquivSingle eG hδ p.1.1
      (hP_single p.1.1 p.1.2 p.2).1
      (hP_single p.1.1 p.1.2 p.2).2).some
  have hSummandZero : ∀ j : Fin r, ¬ Q j →
      ∀ D : LieModule.deltaDerivationSubmodule K g (W j) δ, D = 0 := by
    intro j hnotQ D
    have hbot : LieModule.deltaDerivationSubmodule K g (W j) δ = ⊥ := by
      by_contra hne
      exact hnotQ (hP_of_ne_bot j hne)
    exact Subtype.ext ((Submodule.mem_bot K).mp (hbot ▸ D.2))
  let e1 := derDeltaIsInternalEquiv K g V W hW δ
  let e2 :
      (⨁ j : Fin r, LieModule.deltaDerivationSubmodule K g (W j) δ) ≃ₗ[K]
        ⨁ q : { j : Fin r // Q j }, LieModule.deltaDerivationSubmodule K g (W q.1) δ := by
    classical
    exact LinearEquiv.ofLinearMap
      (DirectSum.toModule K (Fin r) _ fun j ↦
        if hq : Q j then
          DirectSum.lof K { j : Fin r // Q j }
            (fun q ↦ LieModule.deltaDerivationSubmodule K g (W q.1) δ) ⟨j, hq⟩
        else 0)
      (DirectSum.toModule K { j : Fin r // Q j } _ fun q ↦
        DirectSum.lof K (Fin r)
          (fun j ↦ LieModule.deltaDerivationSubmodule K g (W j) δ) q.1)
      (DirectSum.linearMap_ext K fun q ↦ LinearMap.ext fun D ↦ by
        simp [q.2])
      (DirectSum.linearMap_ext K fun j ↦ LinearMap.ext fun D ↦ by
        by_cases hq : Q j
        · simp [hq]
        · simp [hSummandZero j hq D])
  have hleft : ∀ (q : { j : Fin r // Q j }) (p : { p : Fin m × Fin r // P p.1 p.2 })
      (hpq : eIdx q = p) (y : LieModule.deltaDerivationSubmodule K g (W p.1.2) δ),
      DirectSum.lof K { p : Fin m × Fin r // P p.1 p.2 }
          (fun p ↦ LieModule.deltaDerivationSubmodule K (G p.1.1)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2)) δ)
          (eIdx q)
          (eSummand (eIdx q) ((congrArg (fun u ↦ u.1.2) hpq) ▸ y)) =
        DirectSum.lof K { p : Fin m × Fin r // P p.1 p.2 }
          (fun p ↦ LieModule.deltaDerivationSubmodule K (G p.1.1)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2)) δ)
          p (eSummand p y) := by
    rintro q _ rfl y
    simp
  have hright : ∀ (p : { p : Fin m × Fin r // P p.1 p.2 }) (q : { j : Fin r // Q j })
      (hpq : eIdx q = p)
      (z : LieModule.deltaDerivationSubmodule K (G (eIdx q).1.1)
        (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G (eIdx q).1.1))
          (W (eIdx q).1.2)) δ),
      DirectSum.lof K { j : Fin r // Q j }
          (fun q ↦ LieModule.deltaDerivationSubmodule K g (W q.1) δ)
          (eIdx.symm p)
          ((eSummand p).symm (hpq ▸ z)) =
        DirectSum.lof K { j : Fin r // Q j }
          (fun q ↦ LieModule.deltaDerivationSubmodule K g (W q.1) δ)
          q ((eSummand (eIdx q)).symm z) := by
    rintro _ q rfl z
    congr 1
  let e3 :
      (⨁ q : { j : Fin r // Q j }, LieModule.deltaDerivationSubmodule K g (W q.1) δ) ≃ₗ[K]
        ⨁ p : { p : Fin m × Fin r // P p.1 p.2 },
          LieModule.deltaDerivationSubmodule K (G p.1.1)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2)) δ :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule K { j : Fin r // Q j } _ fun q ↦
        (DirectSum.lof K { p : Fin m × Fin r // P p.1 p.2 }
          (fun p ↦ LieModule.deltaDerivationSubmodule K (G p.1.1)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2)) δ)
          (eIdx q)).comp (eSummand (eIdx q)).toLinearMap)
      (DirectSum.toModule K { p : Fin m × Fin r // P p.1 p.2 } _ fun p ↦
        (DirectSum.lof K { j : Fin r // Q j }
          (fun q ↦ LieModule.deltaDerivationSubmodule K g (W q.1) δ)
          (eIdx.symm p)).comp (eSummand p).symm.toLinearMap)
      (DirectSum.linearMap_ext K fun p ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe,
          LinearMap.id_apply]
        exact (hleft (eIdx.symm p) p (eIdx.apply_symm_apply p) ((eSummand p).symm x)).trans
          (by simp))
      (DirectSum.linearMap_ext K fun q ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe,
          LinearMap.id_apply]
        exact (hright (eIdx q) q rfl (eSummand (eIdx q) x)).trans (by simp))
  exact e1.trans (e2.trans e3)

/-- **Main Theorem (direct-sum decompositions & dimension formulas, lines 132–160 of `main.tex`)**:
For any simple-ideal product decomposition `eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i` of a finite-dimensional
semisimple Lie algebra `g` over an algebraically closed field `K` of characteristic zero and any
internal direct sum decomposition `W : Fin r → LieSubmodule K g V` into irreducible
`g`-submodules:
1. For `δ = -2 / n` (`1 ≤ n`), `Der_{-2/n}(g, V)` decomposes as the direct sum over matching
   pairs `(i, j)` of `Der_{-2/n}(G i, W j)` (each of dimension `n + 3`), so its dimension equals
   `#{matching (i, j)} * (n + 3)`.
2. For `δ = 2 / (n + 2)` (`3 ≤ n`), `Der_{2/(n+2)}(g, V)` decomposes as the direct sum over
   matching pairs `(i, j)` of `Der_{2/(n+2)}(G i, W j)` (each of dimension `n - 1`), so its
   dimension equals `#{matching (i, j)} * (n - 1)`.
3. For `δ = 1 / 2`, `Der_{1/2}(g, V)` decomposes as the direct sum over matching pairs `(i, j)`
   of `Der_{1/2}(G i, W j)` (each of dimension `1`), so its dimension equals
   `#{matching (i, j)}`. -/
theorem mainTheorem_directSum_formulas
    {K g V : Type*} {m r : ℕ} {G : Fin m → Type*}
    [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
    [∀ i, LieRing (G i)] [∀ i, LieAlgebra K (G i)]
    [∀ i, FiniteDimensional K (G i)] [∀ i, LieAlgebra.IsSimple K (G i)]
    [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    [FiniteDimensional K V]
    (eG : g ≃ₗ⁅K⁆ ∀ i : Fin m, G i) (W : Fin r → LieSubmodule K g V)
    (hW : DirectSum.IsInternal fun j ↦ (W j).toSubmodule)
    (hWirr : ∀ j, LieModule.IsIrreducible K g (W j))
    [∀ n, DecidablePred fun p : Fin m × Fin r ↦ IsNegTwoDivNMatch eG W n p.1 p.2]
    [∀ n, DecidablePred fun p : Fin m × Fin r ↦ IsTwoDivNAddTwoMatch eG W n p.1 p.2]
    [DecidablePred fun p : Fin m × Fin r ↦ IsHalfMatch eG W p.1 p.2] :
    (∀ (n : ℕ) (_ : 1 ≤ n),
      Nonempty
        (LieModule.deltaDerivationSubmodule K g V (-2 / (n : K)) ≃ₗ[K]
          ⨁ p : { p : Fin m × Fin r // IsNegTwoDivNMatch eG W n p.1 p.2 },
            LieModule.deltaDerivationSubmodule K (G p.1.1)
              (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2))
              (-2 / (n : K))) ∧
      (∀ (i : Fin m) (j : Fin r), IsNegTwoDivNMatch eG W n i j →
        Module.finrank K
          (LieModule.deltaDerivationSubmodule K (G i)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
            (-2 / (n : K))) = n + 3) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (-2 / (n : K))) =
        (Finset.univ.filter fun p : Fin m × Fin r ↦ IsNegTwoDivNMatch eG W n p.1 p.2).card *
          (n + 3)) ∧
    (∀ (n : ℕ) (_ : 3 ≤ n),
      Nonempty
        (LieModule.deltaDerivationSubmodule K g V (2 / ((n : K) + 2)) ≃ₗ[K]
          ⨁ p : { p : Fin m × Fin r // IsTwoDivNAddTwoMatch eG W n p.1 p.2 },
            LieModule.deltaDerivationSubmodule K (G p.1.1)
              (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2))
              (2 / ((n : K) + 2))) ∧
      (∀ (i : Fin m) (j : Fin r), IsTwoDivNAddTwoMatch eG W n i j →
        Module.finrank K
          (LieModule.deltaDerivationSubmodule K (G i)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
            (2 / ((n : K) + 2))) = n - 1) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (2 / ((n : K) + 2))) =
        (Finset.univ.filter fun p : Fin m × Fin r ↦ IsTwoDivNAddTwoMatch eG W n p.1 p.2).card *
          (n - 1)) ∧
    (Nonempty
      (LieModule.deltaDerivationSubmodule K g V (2 : K)⁻¹ ≃ₗ[K]
        ⨁ p : { p : Fin m × Fin r // IsHalfMatch eG W p.1 p.2 },
          LieModule.deltaDerivationSubmodule K (G p.1.1)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G p.1.1)) (W p.1.2))
            (2 : K)⁻¹) ∧
     (∀ (i : Fin m) (j : Fin r), IsHalfMatch eG W i j →
       Module.finrank K
         (LieModule.deltaDerivationSubmodule K (G i)
           (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
           (2 : K)⁻¹) = 1) ∧
     Module.finrank K (LieModule.deltaDerivationSubmodule K g V (2 : K)⁻¹) =
       (Finset.univ.filter fun p : Fin m × Fin r ↦ IsHalfMatch eG W p.1 p.2).card) := by
  have _ : ∀ j, LieModule.IsIrreducible K g (W j) := hWirr
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hdim_ij : ∀ (i : Fin m) (j : Fin r), IsNegTwoDivNMatch eG W n i j →
        Module.finrank K
          (LieModule.deltaDerivationSubmodule K (G i)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
            (-2 / (n : K))) = n + 3 := by
      rintro i j ⟨_, _, _, ⟨φ⟩, hfor_all⟩
      obtain ⟨ψ⟩ := hfor_all φ
      let e1 := derDeltaLieEquiv
        (V := LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
        φ (-2 / (n : K))
      let e2 := LieModule.deltaDerivationSubmoduleCongrRight ψ (-2 / (n : K))
      rw [(e1.trans e2).finrank_eq, slFinTwo_derNegTwoDivN_finrank n hn]
    let eDS := directSumMatchReindex eG W hW hWirr (negTwoDivN_ne_one hn)
      (IsNegTwoDivNMatch eG W n)
      (fun i j ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
      (fun j hne ↦ by
        obtain ⟨i, ⟨hnti, htrivl, hirri, _, hreg⟩, _⟩ :=
          (semisimple_irred_delta_classification eG (negTwoDivN_ne_one hn)).mp hne
        rcases hreg with ⟨n', hn', hδ_eq, hsl2, hfor_all, _⟩ |
          ⟨n', _, hδ_eq, _, _, _⟩ | ⟨hδ_eq, _, _⟩
        · have heq_n : n' = n := negTwoDivN_inj hn' hn hδ_eq.symm
          subst heq_n
          exact ⟨i, hnti, htrivl, hirri, hsl2, hfor_all⟩
        · exact absurd hδ_eq (negTwoDivN_ne_twoDivNAddTwo hn)
        · exact absurd hδ_eq (negTwoDivN_ne_half hn))
    refine ⟨⟨eDS⟩, hdim_ij, ?_⟩
    rw [eDS.finrank_eq, Module.finrank_directSum]
    simp_rw [fun p : { p : Fin m × Fin r // IsNegTwoDivNMatch eG W n p.1 p.2 } ↦
      hdim_ij p.1.1 p.1.2 p.2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, smul_eq_mul]
  · intro n hn
    have hdim_ij : ∀ (i : Fin m) (j : Fin r), IsTwoDivNAddTwoMatch eG W n i j →
        Module.finrank K
          (LieModule.deltaDerivationSubmodule K (G i)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
            (2 / ((n : K) + 2))) = n - 1 := by
      rintro i j ⟨_, _, _, ⟨φ⟩, hfor_all⟩
      obtain ⟨ψ⟩ := hfor_all φ
      let e1 := derDeltaLieEquiv
        (V := LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
        φ (2 / ((n : K) + 2))
      let e2 := LieModule.deltaDerivationSubmoduleCongrRight ψ (2 / ((n : K) + 2))
      rw [(e1.trans e2).finrank_eq, slFinTwo_derTwoDivNAddTwo_finrank n (by omega)]
    let eDS := directSumMatchReindex eG W hW hWirr (twoDivNAddTwo_ne_one (n := n) (by omega))
      (IsTwoDivNAddTwoMatch eG W n)
      (fun i j ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
      (fun j hne ↦ by
        obtain ⟨i, ⟨hnti, htrivl, hirri, _, hreg⟩, _⟩ :=
          (semisimple_irred_delta_classification eG
            (twoDivNAddTwo_ne_one (n := n) (by omega))).mp hne
        rcases hreg with ⟨n', hn', hδ_eq, _, _, _⟩ |
          ⟨n', _, hδ_eq, hsl2, hfor_all, _⟩ | ⟨hδ_eq, _, _⟩
        · exact absurd hδ_eq.symm (negTwoDivN_ne_twoDivNAddTwo hn')
        · have heq_n : n' = n := twoDivNAddTwo_inj hδ_eq.symm
          subst heq_n
          exact ⟨i, hnti, htrivl, hirri, hsl2, hfor_all⟩
        · exact absurd hδ_eq (twoDivNAddTwo_ne_half hn))
    refine ⟨⟨eDS⟩, hdim_ij, ?_⟩
    rw [eDS.finrank_eq, Module.finrank_directSum]
    simp_rw [fun p : { p : Fin m × Fin r // IsTwoDivNAddTwoMatch eG W n p.1 p.2 } ↦
      hdim_ij p.1.1 p.1.2 p.2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, smul_eq_mul]
  · have hhalf_ne_one : (2 : K)⁻¹ ≠ 1 := by norm_num
    have hdim_ij : ∀ (i : Fin m) (j : Fin r), IsHalfMatch eG W i j →
        Module.finrank K
          (LieModule.deltaDerivationSubmodule K (G i)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
            (2 : K)⁻¹) = 1 := by
      rintro i j ⟨hnti, htrivl, hirri, hadj⟩
      have hne_i : LieModule.deltaDerivationSubmodule K (G i)
          (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
            (2 : K)⁻¹ ≠ ⊥ := by
        obtain ⟨ψ⟩ := hadj
        have hψ_mem : ψ.toLinearMap ∈ LieModule.deltaDerivationSubmodule K (G i)
            (LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
              (2 : K)⁻¹ :=
          LieModule.isDeltaDerivation_of_two_mul_eq_one_of_map_lie_eq (by norm_num)
            fun x y ↦ ψ.map_lie x y
        intro hbot
        have h0 : ψ.toLinearMap = 0 := (Submodule.mem_bot K).mp (hbot ▸ hψ_mem)
        have : Nontrivial (G i) := LieAlgebra.IsSimple.nontrivial K (G i)
        obtain ⟨x, hx⟩ := exists_ne (0 : G i)
        exact hx (ψ.injective ((LinearMap.congr_fun h0 x).trans ψ.map_zero.symm))
      rcases simple_irred_delta_classification (g := G i)
        (V := LieModule.Pullback (eG.symm.toLieHom.comp (LieHom.single K G i)) (W j))
        hhalf_ne_one hne_i with ⟨n, hn, hδ_eq, _, _, _⟩ | ⟨n, hn, hδ_eq, _, _, _⟩ |
        ⟨_, _, hdim⟩
      · exact absurd hδ_eq.symm (negTwoDivN_ne_half hn)
      · exact absurd hδ_eq.symm (twoDivNAddTwo_ne_half hn)
      · exact hdim
    let eDS := directSumMatchReindex eG W hW hWirr hhalf_ne_one
      (IsHalfMatch eG W)
      (fun i j ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
      (fun j hne ↦ by
        obtain ⟨i, ⟨hnti, htrivl, hirri, _, hreg⟩, _⟩ :=
          (semisimple_irred_delta_classification eG hhalf_ne_one).mp hne
        rcases hreg with ⟨n, hn, hδ_eq, _, _, _⟩ | ⟨n, hn, hδ_eq, _, _, _⟩ | ⟨_, hadj, _⟩
        · exact absurd hδ_eq.symm (negTwoDivN_ne_half hn)
        · exact absurd hδ_eq.symm (twoDivNAddTwo_ne_half hn)
        · exact ⟨i, hnti, htrivl, hirri, hadj⟩)
    refine ⟨⟨eDS⟩, hdim_ij, ?_⟩
    rw [eDS.finrank_eq, Module.finrank_directSum]
    simp_rw [fun p : { p : Fin m × Fin r // IsHalfMatch eG W p.1 p.2 } ↦
      hdim_ij p.1.1 p.1.2 p.2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, smul_eq_mul, mul_one]

end MainTheorem

/-! ### 2. Non-degenerate intended-domain witness -/

section Witness

section Sl2Simplicity

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isSimple_slFinTwo (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (SpecialLinear.sl (Fin 2) K) where
  eq_bot_or_eq_top J := by
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      have hne : ∃ x : SpecialLinear.sl (Fin 2) K, x ∈ J ∧ x ≠ 0 := by
        by_contra! hall
        exact hJ ((LieSubmodule.eq_bot_iff J).mpr hall)
      obtain ⟨x, hxJ, hx0⟩ := hne
      let f : J →ₗ⁅K⁆ Matrix (Fin 2) (Fin 2) K :=
        (SpecialLinear.sl (Fin 2) K).incl.comp J.incl
      have hIde : f.IsIdealMorphism := by
        rw [LieHom.isIdealMorphism_iff]
        intro A y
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
      rw [eq_top_iff]
      intro y _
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

end Sl2Simplicity

private theorem isTrivial_sl2Std_zero (K : Type*) [Field K] :
    LieModule.IsTrivial (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K 0) where
  trivial x v := by
    rw [← (slFinTwoBasis K).sum_repr x, sum_lie]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_lie]
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [Sl2Std.lie_slFinTwoBasis_zero]
      have h0 : Sl2Std.raise K 0 v = 0 := by
        funext j
        rw [Sl2Std.raise_apply, dite_eq_right (by have := j.isLt; omega), Sl2Std.zero_apply]
      rw [h0, smul_zero]
    · simp only [Fin.mk_one]
      rw [Sl2Std.lie_slFinTwoBasis_one]
      have h0 : Sl2Std.lower K 0 v = 0 := by
        funext j
        have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
        rw [Sl2Std.lower_apply, dite_eq_right (by omega), Sl2Std.zero_apply]
      rw [h0, smul_zero]
    · simp only [Fin.reduceFinMk]
      rw [Sl2Std.lie_slFinTwoBasis_two]
      have h0 : Sl2Std.diag K 0 v = 0 := by
        funext j
        have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
        rw [Sl2Std.diag_apply, hj0, Nat.cast_zero, mul_zero, sub_self, zero_mul,
          Sl2Std.zero_apply]
      rw [h0, smul_zero]

private theorem maxTrivSubmodule_sl2Std_zero (K : Type*) [Field K] :
    LieModule.maxTrivSubmodule K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K 0) = ⊤ := by
  have _ := isTrivial_sl2Std_zero K
  exact eq_top_iff.mpr fun v _ ↦
    (LieModule.mem_maxTrivSubmodule _ _ _ v).mpr fun x ↦ LieModule.IsTrivial.trivial x v

private def prodSlTwoDiagonalCartan (K : Type*) [Field K] :
    LieSubalgebra K (SpecialLinear.sl (Fin 2) K × SpecialLinear.sl (Fin 2) K) where
  carrier := { p | p.1 ∈ TauCeti.slTwoDiagonalCartan K ∧ p.2 ∈ TauCeti.slTwoDiagonalCartan K }
  zero_mem' := ⟨(TauCeti.slTwoDiagonalCartan K).zero_mem, (TauCeti.slTwoDiagonalCartan K).zero_mem⟩
  add_mem' ha hb := ⟨(TauCeti.slTwoDiagonalCartan K).add_mem ha.1 hb.1,
    (TauCeti.slTwoDiagonalCartan K).add_mem ha.2 hb.2⟩
  smul_mem' c {_} ha := ⟨(TauCeti.slTwoDiagonalCartan K).smul_mem c ha.1,
    (TauCeti.slTwoDiagonalCartan K).smul_mem c ha.2⟩
  lie_mem' ha hb := ⟨(TauCeti.slTwoDiagonalCartan K).lie_mem ha.1 hb.1,
    (TauCeti.slTwoDiagonalCartan K).lie_mem ha.2 hb.2⟩

private theorem isCartanSubalgebra_prodSlTwoDiagonalCartan (K : Type*) [Field K] [CharZero K] :
    (prodSlTwoDiagonalCartan K).IsCartanSubalgebra := by
  have hAb : IsLieAbelian (prodSlTwoDiagonalCartan K) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((inferInstance : IsLieAbelian (TauCeti.slTwoDiagonalCartan K)).trivial
          ⟨a.1, ha.1⟩ ⟨b.1, hb.1⟩)
    · exact congrArg Subtype.val
        ((inferInstance : IsLieAbelian (TauCeti.slTwoDiagonalCartan K)).trivial
          ⟨a.2, ha.2⟩ ⟨b.2, hb.2⟩)⟩
  refine { nilpotent := inferInstance, self_normalizing := ?_ }
  refine le_antisymm (fun ⟨x₁, x₂⟩ hx ↦ ?_) (LieSubalgebra.le_normalizer _)
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  refine ⟨?_, ?_⟩
  · rw [← (inferInstance : (TauCeti.slTwoDiagonalCartan K).IsCartanSubalgebra).self_normalizing,
      LieSubalgebra.mem_normalizer_iff]
    intro y₁ hy₁
    exact (hx (y₁, 0) ⟨hy₁, (TauCeti.slTwoDiagonalCartan K).zero_mem⟩).1
  · rw [← (inferInstance : (TauCeti.slTwoDiagonalCartan K).IsCartanSubalgebra).self_normalizing,
      LieSubalgebra.mem_normalizer_iff]
    intro y₂ hy₂
    exact (hx (0, y₂) ⟨(TauCeti.slTwoDiagonalCartan K).zero_mem, hy₂⟩).2

private theorem finrank_prodSlTwoDiagonalCartan (K : Type*) [Field K] [CharZero K] :
    Module.finrank K ↥(prodSlTwoDiagonalCartan K) = 2 := by
  let e : ↥(prodSlTwoDiagonalCartan K) ≃ₗ[K]
      ↥(TauCeti.slTwoDiagonalCartan K) × ↥(TauCeti.slTwoDiagonalCartan K) :=
    { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Module.finrank K ↥(TauCeti.slTwoDiagonalCartan K) = 1 := by
    rw [← (TauCeti.slTwoDiagonalCartan K).rank_eq_finrank_cartan, LieAlgebra.rank_sl_fin_two K]
  rw [e.finrank_eq, Module.finrank_prod, h1]

/-- **Non-degenerate intended-domain witness**:
Over `K = AlgebraicClosure ℚ`, the product Lie algebra
`g = SpecialLinear.sl (Fin 2) K × SpecialLinear.sl (Fin 2) K` is finite-dimensional, semisimple,
non-simple, and of rank `2`. On the irreducible `g`-module
`V = LieModule.ExtTensor K (TauCeti.Sl2Std K 3) (TauCeti.Sl2Std K 0)` (of dimension `4`),
the Main Theorem produces:
- at `δ = -2 / 3`, a `6`-dimensional space of `(-2 / 3)`-derivations;
- at `δ = 2 / (3 + 2) = 2 / 5`, a `2`-dimensional space of `(2 / 5)`-derivations. -/
theorem mainTheorem_intended_domain_witness :
    let K := AlgebraicClosure ℚ
    let g := SpecialLinear.sl (Fin 2) K × SpecialLinear.sl (Fin 2) K
    let V := LieModule.ExtTensor K (TauCeti.Sl2Std K 3) (TauCeti.Sl2Std K 0)
    LieAlgebra.IsSemisimple K g ∧
      ¬ LieAlgebra.IsSimple K g ∧
      LieAlgebra.rank K g = 2 ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V (-2 / (3 : K))) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (-2 / (3 : K))) = 6 ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V (2 / ((3 : K) + 2))) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (2 / ((3 : K) + 2))) = 2 := by
  dsimp only
  have _ : LieAlgebra.IsSimple (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)) :=
    isSimple_slFinTwo (AlgebraicClosure ℚ)
  have _ : LieAlgebra.IsKilling (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)) :=
    LieAlgebra.isKilling_of_isSemisimple (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
  have _ : LieAlgebra.IsKilling (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
        SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)) := inferInstance
  have hss : LieAlgebra.IsSemisimple (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
        SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)) := inferInstance
  have hnot_simple : ¬ LieAlgebra.IsSimple (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
        SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)) := by
    intro hS
    have ht := TauCeti.isSl2Triple_single (R := AlgebraicClosure ℚ) (n := Fin 2)
      (i := (0 : Fin 2)) (j := 1) (by decide)
    let h : SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) :=
      ⟨Matrix.single (0 : Fin 2) 0 (1 : AlgebraicClosure ℚ) - Matrix.single 1 1 1, by simp⟩
    rcases hS.eq_bot_or_eq_top
        (LieHom.snd (AlgebraicClosure ℚ) (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))).ker with hbot | htop
    · have hmem : (h, (0 : SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))) ∈
          (LieHom.snd (AlgebraicClosure ℚ) (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
            (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))).ker := by simp
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact ht.h_ne_zero (congrArg Prod.fst hmem)
    · have hmem : ((0 : SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)), h) ∈
          (LieHom.snd (AlgebraicClosure ℚ) (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
            (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))).ker := by
        rw [htop]; exact LieSubmodule.mem_top _
      simp only [LieHom.mem_ker, LieHom.snd_apply] at hmem
      exact ht.h_ne_zero hmem
  have hrank : LieAlgebra.rank (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
        SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)) = 2 := by
    have _ : (prodSlTwoDiagonalCartan (AlgebraicClosure ℚ)).IsCartanSubalgebra :=
      isCartanSubalgebra_prodSlTwoDiagonalCartan (AlgebraicClosure ℚ)
    rw [(prodSlTwoDiagonalCartan (AlgebraicClosure ℚ)).rank_eq_finrank_cartan,
      finrank_prodSlTwoDiagonalCartan]
  have hperf : LieAlgebra.derivedSeries (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)) 1 = ⊤ :=
    LieAlgebra.derivedSeries_one_eq_top_of_isSimple (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
  have hfinrank_eq (δ : AlgebraicClosure ℚ) (hδ : δ ≠ 1) :
      Module.finrank (AlgebraicClosure ℚ)
        (LieModule.deltaDerivationSubmodule (AlgebraicClosure ℚ)
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
            SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (LieModule.ExtTensor (AlgebraicClosure ℚ)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 3)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0)) δ) =
        Module.finrank (AlgebraicClosure ℚ)
          (LieModule.deltaDerivationSubmodule (AlgebraicClosure ℚ)
            (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 3) δ) := by
    let e := derDeltaExtTensorProdEquiv (AlgebraicClosure ℚ)
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
      (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
      (TauCeti.Sl2Std (AlgebraicClosure ℚ) 3)
      (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0) hperf hperf hδ
    have hzero : Module.finrank (AlgebraicClosure ℚ)
        (LieModule.deltaDerivationSubmodule (AlgebraicClosure ℚ)
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0) δ) = 0 := by
      rw [slFinTwo_deltaDerivationSubmodule_zero_eq_bot δ, finrank_bot]
    have htriv0 : Module.finrank (AlgebraicClosure ℚ)
        (LieModule.maxTrivSubmodule (AlgebraicClosure ℚ)
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0)).toSubmodule = 1 := by
      rw [maxTrivSubmodule_sl2Std_zero (AlgebraicClosure ℚ), LieSubmodule.top_toSubmodule,
        finrank_top, Sl2Std.finrank_eq]
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct,
      Module.finrank_tensorProduct, htriv0, hzero, mul_one, mul_zero, add_zero]
  have hdim_neg :
      Module.finrank (AlgebraicClosure ℚ)
        (LieModule.deltaDerivationSubmodule (AlgebraicClosure ℚ)
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
            SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (LieModule.ExtTensor (AlgebraicClosure ℚ)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 3)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0))
          (-2 / (3 : AlgebraicClosure ℚ))) = 6 := by
    have h3 : (-2 / (3 : AlgebraicClosure ℚ)) = -2 / ((3 : ℕ) : AlgebraicClosure ℚ) := by
      norm_num
    rw [hfinrank_eq (-2 / (3 : AlgebraicClosure ℚ)) (negTwoDivN_ne_one (by omega : 1 ≤ 3)), h3,
      slFinTwo_derNegTwoDivN_finrank 3 (by omega : 1 ≤ 3)]
  have hdim_pos :
      Module.finrank (AlgebraicClosure ℚ)
        (LieModule.deltaDerivationSubmodule (AlgebraicClosure ℚ)
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
            SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (LieModule.ExtTensor (AlgebraicClosure ℚ)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 3)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0))
          (2 / ((3 : AlgebraicClosure ℚ) + 2))) = 2 := by
    have h3 : (2 / ((3 : AlgebraicClosure ℚ) + 2)) =
        2 / (((3 : ℕ) : AlgebraicClosure ℚ) + 2) := by
      norm_num
    rw [hfinrank_eq (2 / ((3 : AlgebraicClosure ℚ) + 2)) (twoDivNAddTwo_ne_one (n := 3) (by omega)),
      h3, slFinTwo_derTwoDivNAddTwo_finrank 3 (by omega : 2 ≤ 3)]
  have hpos_neg :
      0 < Module.finrank (AlgebraicClosure ℚ)
        (LieModule.deltaDerivationSubmodule (AlgebraicClosure ℚ)
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
            SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (LieModule.ExtTensor (AlgebraicClosure ℚ)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 3)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0))
          (-2 / (3 : AlgebraicClosure ℚ))) := by omega
  have hpos_pos :
      0 < Module.finrank (AlgebraicClosure ℚ)
        (LieModule.deltaDerivationSubmodule (AlgebraicClosure ℚ)
          (SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ) ×
            SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ))
          (LieModule.ExtTensor (AlgebraicClosure ℚ)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 3)
            (TauCeti.Sl2Std (AlgebraicClosure ℚ) 0))
          (2 / ((3 : AlgebraicClosure ℚ) + 2))) := by omega
  exact ⟨hss, hnot_simple, hrank,
    Module.finrank_pos_iff.mp hpos_neg, hdim_neg,
    Module.finrank_pos_iff.mp hpos_pos, hdim_pos⟩

end Witness

end Papers.arxiv_2211_06645
