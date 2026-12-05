module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Be’eri Greenfeld, "Affine Noetherian
   algebras, filtrations and presentations", arXiv:2211.00935, https://arxiv.org/abs/2211.00935,
   DOI: https://doi.org/10.1090/proc/16230. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.FreeAlgebra.GeneratingSet
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2211_00935.FilteredPresentations
public import Papers.arxiv_2211_00935.RescoSmallDefs
public import Papers.arxiv_2211_00935.RescoSmallNonFP

import PaperLib.LinearAlgebra.FreeAlgebra.Presentation
import Mathlib.Data.Nat.Pairing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Main Theorems: Negative Answers to McConnell–Robson and Irving–Small

This module proves the remaining headline results of Be'eri Greenfeld (`arXiv:2211.00935`,
Section 1 and Section 3), together with concrete intended-domain non-vacuity checks:

1. **Corollary 1.2 (`not_admitsNoetherianFiltration_rescoSmallAlgebra`,
   `not_admitsNoetherianFiltration_diffAlgebra`)**: combining Theorem 1.1
   (`AdmitsNoetherianFiltration.isAssocFinitelyPresented`) with the non-finite-presentation
   theorem (`not_isAssocFinitelyPresented_diffAlgebra`), no differential polynomial algebra
   $R_\lambda$ — and in particular the Resco–Small algebra $R_0$ — admits an exhaustive
   finite-dimensional filtration whose associated graded algebra is Noetherian.
2. **Continuum of tail-equivalence classes (`card_quotient_tailEquiv`)**: the quotient
   `(ℕ → ZMod p) ⧸ tailEquiv p` of sequences mod eventual agreement has cardinality
   `Cardinal.continuum` ($2^{\aleph_0}$).
3. **Theorem 1.3 (`exists_countable_field_continuum_affine_noetherian`)**: over the countable
   field $F = K^p$, the family of isomorphism classes of $R_\lambda$ yields a continuum
   (`#κ = Cardinal.continuum`) of pairwise non-isomorphic affine Noetherian $F$-algebras (left
   and right Noetherian).
4. **Corollary 1.4
   (`exists_countable_field_continuum_without_and_countable_with_noetherianFiltration`)**:
   over that same countable field $F$, there exists a continuum of pairwise non-isomorphic affine
   Noetherian $F$-algebras admitting no finite-dimensional Noetherian filtration, whereas up to
   `F`-algebra isomorphism there are only countably many affine $F$-algebras admitting a
   finite-dimensional Noetherian filtration.

## Main declarations

- `Papers.arxiv_2211_00935.not_admitsNoetherianFiltration_diffAlgebra`: generalized Corollary
  1.2 for all $R_\lambda$.
- `Papers.arxiv_2211_00935.not_admitsNoetherianFiltration_rescoSmallAlgebra`: Corollary 1.2.
- `Papers.arxiv_2211_00935.tailEquiv`, `Papers.arxiv_2211_00935.tailEquiv_def`,
  `Papers.arxiv_2211_00935.tailEquiv_iff`,
  `Papers.arxiv_2211_00935.card_quotient_tailEquiv`: tail equivalence on
  $\mathbb{F}_p^{\mathbb{N}}$ and its continuum cardinality.
- `Papers.arxiv_2211_00935.exists_countable_field_continuum_affine_noetherian`: Theorem 1.3.
- `Papers.arxiv_2211_00935.exists_countable_field_continuum_without_and_countable_with_`
  + `noetherianFiltration` (Corollary 1.4): see declaration below.
- `Papers.arxiv_2211_00935.rescoSmall_charTwo_witness`: concrete non-vacuity check in
  characteristic $2$ showing $R_0$ is simultaneously non-commutative, affine, Noetherian on both
  sides, and admits no finite-dimensional Noetherian filtration.

## Source correspondence

- `main.tex` (`arXiv:2211.00935`):
  - Section 1 & Section 2 (`\label{rescosmall}`, lines 102–104, 181):
    `not_admitsNoetherianFiltration_rescoSmallAlgebra`.
  - Section 1 & Section 3 (`\label{main_1}`, lines 109–111, 188–206): `tailEquiv`,
    `card_quotient_tailEquiv`, `exists_countable_field_continuum_affine_noetherian`.
  - Section 1 & Section 3 (`\label{almost}`, lines 115–117, 208–210):
    `exists_countable_field_continuum_without_and_countable_with_noetherianFiltration`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_00935

open scoped Cardinal

/-! ### 1. Negative answer to Resco–Small's question (Corollary 1.2) -/

/-- No differential polynomial algebra $R_\lambda$ admits a finite-dimensional filtration whose
associated graded algebra is Noetherian. -/
theorem not_admitsNoetherianFiltration_diffAlgebra (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    ¬ AdmitsNoetherianFiltration (baseField p) (DiffAlgebra p lam) := fun h ↦
  not_isAssocFinitelyPresented_diffAlgebra p lam h.isAssocFinitelyPresented

/-- For every prime $p$, the Resco–Small algebra $R_0 = K[x; \delta_0]$ over $F = K^p$ admits no
exhaustive finite-dimensional filtration whose associated graded algebra is Noetherian. -/
theorem not_admitsNoetherianFiltration_rescoSmallAlgebra (p : ℕ) [Fact p.Prime] :
    ¬ AdmitsNoetherianFiltration (baseField p) (RescoSmallAlgebra p) :=
  not_admitsNoetherianFiltration_diffAlgebra p 0

/-! ### 2. Tail equivalence on $\mathbb{F}_p^{\mathbb{N}}$ and its continuum cardinality -/

/-- Eventual-equality (finite-difference) equivalence on sequences `ℕ → ZMod p`. -/
def tailEquiv (p : ℕ) : Setoid (ℕ → ZMod p) where
  r a b := ∃ N : ℕ, ∀ k ≥ N, a k = b k
  iseqv :=
    { refl := fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
      symm := fun ⟨N, h⟩ ↦ ⟨N, fun k hk ↦ (h k hk).symm⟩
      trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun k hk ↦
        (h₁ k (le_trans (le_max_left N₁ N₂) hk)).trans
          (h₂ k (le_trans (le_max_right N₁ N₂) hk))⟩ }

/-- Definitional expansion of `tailEquiv`. -/
theorem tailEquiv_def (p : ℕ) (a b : ℕ → ZMod p) :
    tailEquiv p a b ↔ ∃ N : ℕ, ∀ k ≥ N, a k = b k :=
  Iff.rfl

/-- Two sequences `a b : ℕ → ZMod p` are tail-equivalent iff they agree from some index onward. -/
@[simp, grind =]
theorem tailEquiv_iff (p : ℕ) (a b : ℕ → ZMod p) :
    (Quotient.mk (tailEquiv p) a = Quotient.mk (tailEquiv p) b) ↔ ∃ N : ℕ, ∀ k ≥ N, a k = b k :=
  Quotient.eq (r := tailEquiv p)

private noncomputable def binaryTailEmbed (p : ℕ) (S : Set ℕ) :
    Quotient (tailEquiv p) :=
  let _ := Classical.propDecidable
  Quotient.mk (tailEquiv p) fun k ↦
    if (Nat.unpair k).1 ∈ S then (1 : ZMod p) else (0 : ZMod p)

private theorem binaryTailEmbed_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (binaryTailEmbed p) := by
  classical
  intro S T hST
  rw [binaryTailEmbed, binaryTailEmbed, tailEquiv_iff] at hST
  obtain ⟨N, hN⟩ := hST
  ext n
  have hk : Nat.pair n N ≥ N := Nat.right_le_pair n N
  have hval := hN (Nat.pair n N) hk
  simp only [Nat.unpair_pair] at hval
  by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T
  · exact iff_of_true hnS hnT
  · simp only [hnS, ↓reduceIte, hnT] at hval
    exact absurd hval one_ne_zero
  · simp only [hnS, ↓reduceIte, hnT] at hval
    exact absurd hval.symm one_ne_zero
  · exact iff_of_false hnS hnT

/-- The quotient of `ℕ → ZMod p` by eventual agreement has continuum cardinality $2^{\aleph_0}$. -/
theorem card_quotient_tailEquiv (p : ℕ) [Fact p.Prime] :
    #(Quotient (tailEquiv p)) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have hle : #(Quotient (tailEquiv p)) ≤ #(ℕ → ZMod p) :=
      Cardinal.mk_le_of_surjective Quotient.mk_surjective
    have hpow : #(ℕ → ZMod p) = 𝔠 := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_fintype, ZMod.card]
      simp only [Cardinal.lift_natCast, Cardinal.lift_aleph0]
      have hp2 : (2 : Cardinal) ≤ (p : Cardinal) := by
        exact_mod_cast (Fact.out : p.Prime).two_le
      have hp_le : (p : Cardinal) ≤ ℵ₀ :=
        (Cardinal.natCast_lt_aleph0 (n := p)).le
      rw [Cardinal.power_eq_two_power le_rfl hp2 hp_le, Cardinal.two_power_aleph0]
    exact hle.trans_eq hpow
  · rw [← Cardinal.mk_set_nat]
    exact Cardinal.mk_le_of_injective (binaryTailEmbed_injective p)

/-! ### 3. Continuum of affine Noetherian algebras over a countable field (Thm. 1.3 & Cor. 1.4) -/

/-- There exists a countable field `F` and a continuum (`#κ = 𝔠`) of pairwise non-isomorphic
affine left-and-right Noetherian `F`-algebras. -/
theorem exists_countable_field_continuum_affine_noetherian :
    ∃ (F : Type) (_ : Field F) (_ : Countable F)
      (κ : Type) (_ : #κ = 𝔠)
      (R : κ → Type) (_ : ∀ i, Ring (R i)) (_ : ∀ i, Algebra F (R i)),
      (∀ i, Algebra.FiniteType F (R i)) ∧
      (∀ i, IsNoetherianRing (R i)) ∧
      (∀ i, IsNoetherianRing (R i)ᵐᵒᵖ) ∧
      (∀ i j, i ≠ j → IsEmpty (R i ≃ₐ[F] R j)) := by
  let p : ℕ := 2
  let _ : Fact p.Prime := ⟨Nat.prime_two⟩
  refine ⟨baseField p, inferInstance, countable_baseField p,
    Quotient (tailEquiv p), card_quotient_tailEquiv p,
    fun q ↦ DiffAlgebra p q.out, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun q ↦ finiteType_diffAlgebra p q.out,
    fun q ↦ isNoetherianRing_diffAlgebra p q.out,
    fun q ↦ isNoetherianRing_mulOpposite_diffAlgebra p q.out,
    fun q₁ q₂ hne ↦ ⟨fun φ ↦ ?_⟩⟩
  have hev := eventually_eq_of_algEquiv ⟨φ⟩
  have hrel : tailEquiv p q₁.out q₂.out := hev
  have hq : q₁ = q₂ := by
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound hrel
  exact hne hq

/-- There exists a countable field `F` over which there is both:
1. a continuum (`#κ = 𝔠`) of pairwise non-isomorphic affine left-and-right Noetherian `F`-algebras
   admitting no finite-dimensional Noetherian filtration; and
2. a countable family of affine `F`-algebras admitting a finite-dimensional Noetherian filtration
   that represents every `F`-algebra in `Type` admitting such a filtration up to `F`-algebra
   isomorphism (and any pairwise non-isomorphic family of `F`-algebras admitting a
   Noetherian filtration has countable index type). -/
theorem exists_countable_field_continuum_without_and_countable_with_noetherianFiltration :
    ∃ (F : Type) (_ : Field F) (_ : Countable F),
      (∃ (κ : Type) (_ : #κ = 𝔠)
          (R : κ → Type) (_ : ∀ i, Ring (R i)) (_ : ∀ i, Algebra F (R i)),
          (∀ i, Algebra.FiniteType F (R i)) ∧
          (∀ i, IsNoetherianRing (R i)) ∧
          (∀ i, IsNoetherianRing (R i)ᵐᵒᵖ) ∧
          (∀ i, ¬ AdmitsNoetherianFiltration F (R i)) ∧
          (∀ i j, i ≠ j → IsEmpty (R i ≃ₐ[F] R j))) ∧
      (∃ (ι : Type) (_ : Countable ι)
          (S : ι → Type) (_ : ∀ j, Ring (S j)) (_ : ∀ j, Algebra F (S j)),
          (∀ j, Algebra.FiniteType F (S j)) ∧
          (∀ j, AdmitsNoetherianFiltration F (S j)) ∧
          ∀ (A : Type) [Ring A] [Algebra F A],
            AdmitsNoetherianFiltration F A → ∃ j, Nonempty (S j ≃ₐ[F] A)) ∧
      (∀ (ι : Type) (S : ι → Type) [∀ j, Ring (S j)] [∀ j, Algebra F (S j)],
        (∀ j, AdmitsNoetherianFiltration F (S j)) →
        (∀ j₁ j₂, j₁ ≠ j₂ → IsEmpty (S j₁ ≃ₐ[F] S j₂)) →
        Countable ι) := by
  let p : ℕ := 2
  let _ : Fact p.Prime := ⟨Nat.prime_two⟩
  refine ⟨baseField p, inferInstance, countable_baseField p, ?_, ?_, ?_⟩
  · refine ⟨Quotient (tailEquiv p), card_quotient_tailEquiv p,
      fun q ↦ DiffAlgebra p q.out, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun q ↦ finiteType_diffAlgebra p q.out,
      fun q ↦ isNoetherianRing_diffAlgebra p q.out,
      fun q ↦ isNoetherianRing_mulOpposite_diffAlgebra p q.out,
      fun q ↦ not_admitsNoetherianFiltration_diffAlgebra p q.out,
      fun q₁ q₂ hne ↦ ⟨fun φ ↦ ?_⟩⟩
    have hrel : tailEquiv p q₁.out q₂.out := eventually_eq_of_algEquiv ⟨φ⟩
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hrel
    exact hne hq
  · have _ : Countable (baseField p) := countable_baseField p
    obtain ⟨κ, hκ, Rep, instR, instA, hfp, hrep⟩ :=
      Algebra.exists_countable_rep_isAssocFinitelyPresented (baseField p)
    have _ : Countable κ := hκ
    let ι : Type := {k : κ // AdmitsNoetherianFiltration (baseField p) (Rep k)}
    refine ⟨ι, inferInstance, fun j ↦ Rep j.1, fun j ↦ instR j.1, fun j ↦ instA j.1,
      fun j ↦ (hfp j.1).finiteType, fun j ↦ j.2, fun A _ _ hA ↦ ?_⟩
    obtain ⟨k, ⟨e⟩⟩ := hrep A hA.isAssocFinitelyPresented
    exact ⟨⟨k, AdmitsNoetherianFiltration.of_algEquiv e.symm hA⟩, ⟨e⟩⟩
  · intro ι S _ _ hfilt hne
    have _ : Countable (baseField p) := countable_baseField p
    exact Algebra.countable_of_pairwise_nonisomorphic_isAssocFinitelyPresented
      (fun j ↦ (hfilt j).isAssocFinitelyPresented) hne

/-! ### 4. Concrete intended-domain non-vacuity witness -/

/-- Over `baseField 2`, the Resco–Small algebra `RescoSmallAlgebra 2` is simultaneously
non-commutative, affine, left and right Noetherian, not associatively finitely presented, and
admits no finite-dimensional Noetherian filtration. -/
theorem rescoSmall_charTwo_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Countable (baseField 2) ∧
      (∃ a b : RescoSmallAlgebra 2, a * b ≠ b * a) ∧
      Algebra.FiniteType (baseField 2) (RescoSmallAlgebra 2) ∧
      IsNoetherianRing (RescoSmallAlgebra 2) ∧
      IsNoetherianRing (RescoSmallAlgebra 2)ᵐᵒᵖ ∧
      ¬ Algebra.IsAssocFinitelyPresented (baseField 2) (RescoSmallAlgebra 2) ∧
      ¬ AdmitsNoetherianFiltration (baseField 2) (RescoSmallAlgebra 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨countable_baseField 2,
    exists_mul_ne_mul_diffAlgebra 2 0,
    finiteType_diffAlgebra 2 0,
    isNoetherianRing_diffAlgebra 2 0,
    isNoetherianRing_mulOpposite_diffAlgebra 2 0,
    not_isAssocFinitelyPresented_rescoSmallAlgebra 2,
    not_admitsNoetherianFiltration_rescoSmallAlgebra 2⟩

end Papers.arxiv_2211_00935

end
