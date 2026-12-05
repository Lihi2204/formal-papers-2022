module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasha Zusmanovich, "On the utility of
   Robinson-Amitsur ultrafilters. III", arXiv:2211.06633 (v1), https://arxiv.org/abs/2211.06633,
   DOI: https://doi.org/10.1007/s10998-021-00445-3. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import Papers.arxiv_2211_06633.UltraproductEmbedding

import Mathlib.Data.Nat.Nth

/-!
# Domain-Authentic Witnesses and Relational Counterexamples

This module establishes domain-authentic non-vacuity, sharpness, and relational counterexamples for
Pasha Zusmanovich's *On the utility of Robinson--Amitsur ultrafilters. III* (`arXiv:2211.06633v1`),
formalized under standard Lean axioms:

1. **Relational-signature counterexamples (`RelationalCounterexample`)**:
   Concrete nontrivial structures over a pure binary relational language `relTwoLanguage` refuting
   both kernel-only claims in `main.tex`:
   - `main.tex` (`lines 170–172`): a coordinate projection with `Ker(f ∘ p_{I, J}) = Δ(A)` need
     not lie in `factoringSets f` (`not_mem_factoringSets_of_ker_eq_bot_relational`).
   - `main.tex` (`lines 392–395`): an ultraproduct map whose pulled-back congruence equals `Δ(A)`
     need not induce an embedding into the ultraproduct
     (`not_ultraproduct_embedding_of_ker_eq_bot_relational`).
2. **Non-simple ring witnesses (`ZMod4Witnesses`)**:
   Non-simple subdirectly irreducible ring `ZMod 4` (`κ = ℵ₁`) embedded into `ℕ`-indexed mixed
   products `ZMod 4 × ∏_{n ≥ 1} ZMod 2`, establishing joint non-vacuity of
   `exists_kappaCompleteUltrafilter_embedding`, Proposition 1
   (`exists_comp_diag_of_isDecomposable`), Proposition 2
   (`exists_subset_isIndecomposable_projSub`), and sharpness of both indecomposability and finite
   subdirect irreducibility (via `ZMod 6`).
3. **Descending-chain sharpness for Proposition 2 (`IntChainSharpness`)**:
   General finite subdirect irreducibility of integral domains over `Language.ring` and an explicit
   embedding `ℤ ↪ ∀ n : ℕ, ZMod (2 ^ (n + 1))` showing that omitting descending-chain closure in
   Proposition 2 prevents thinning to any indecomposable subproduct embedding.

## Main declarations

- `Papers.arxiv_2211_06633.relTwoLanguage`, `Papers.arxiv_2211_06633.relTwoSymb`,
  `Papers.arxiv_2211_06633.RelTwoTrue`, `Papers.arxiv_2211_06633.relTwoFamily`,
  `Papers.arxiv_2211_06633.relTwoEmbedding`,
  `Papers.arxiv_2211_06633.not_mem_factoringSets_of_ker_eq_bot_relational`,
  `Papers.arxiv_2211_06633.not_ultraproduct_embedding_of_ker_eq_bot_relational`:
  relational counterexamples to kernel-only factorization (`main.tex:170–172, 392–395`).
- `Papers.arxiv_2211_06633.zmod4NatFamily`, `Papers.arxiv_2211_06633.zmod4NatEmbedding`,
  `Papers.arxiv_2211_06633.exists_kappaCompleteUltrafilter_embedding_zmod4Nat`,
  `Papers.arxiv_2211_06633.zmod4DoubleEmbedding`,
  `Papers.arxiv_2211_06633.exists_comp_diag_zmod4Double`,
  `Papers.arxiv_2211_06633.not_filter_factoringSets_zmod4Double`,
  `Papers.arxiv_2211_06633.exists_subset_isIndecomposable_projSub_zmod4Double`,
  `Papers.arxiv_2211_06633.zmod6BoolEmbedding`,
  `Papers.arxiv_2211_06633.not_zmod6_isFinitelySubdirectlyIrreducible`,
  `Papers.arxiv_2211_06633.zmod6Bool_no_ultraproduct_embedding`: non-vacuity and sharpness on
  non-simple rings.
- `Papers.arxiv_2211_06633.isFinitelySubdirectlyIrreducible_of_isDomain`,
  `Papers.arxiv_2211_06633.intPow2Embedding`,
  `Papers.arxiv_2211_06633.not_exists_subset_isIndecomposable_intPow2`: domain FSI and
  descending-chain sharpness of Proposition 2.

## Source correspondence

- Paper: P. Zusmanovich, *On the utility of Robinson--Amitsur ultrafilters. III*,
  `arXiv:2211.06633v1` (`main.tex`).
- Counterexamples to  (`lines 170–172`) and
  (`lines 392–395`): `RelationalCounterexample`.
- Non-vacuity and sharpness of  (Propositions 1–2) and :
  `ZMod4Witnesses`, `IntChainSharpness`.

## Formalization notes

- `not_mem_factoringSets_of_ker_eq_bot_relational` and
  `not_ultraproduct_embedding_of_ker_eq_bot_relational` formalize the relational-signature
  discrepancy documented in `README.md` (`## Formalization Notes`, `main.tex` lines 99–100,
  170–172, 392–395, `arXiv:2211.06633v1`).
-/

public section

universe u v w

namespace Papers.arxiv_2211_06633

open FirstOrder Filter Cardinal CategoryTheory
open FirstOrder.Language

/-! ### 1. Relational-Signature Counterexamples (`lines 170–172, 392–395`) -/

section RelationalCounterexample

/-- First-order language with empty function signature and a single binary relation symbol. -/
@[expose] def relTwoLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => PUnit
    | _ => Empty

/-- The unique binary relation symbol of `relTwoLanguage`. -/
def relTwoSymb : relTwoLanguage.Relations 2 := PUnit.unit

/-- Definitional unfolding of `relTwoSymb`. -/
theorem relTwoSymb_def : relTwoSymb = (PUnit.unit : relTwoLanguage.Relations 2) := by rfl

/-- Local `relTwoLanguage`-structure on `Bool` interpreting `relTwoSymb` as `False`. -/
@[instance_reducible]
local instance instStructureBoolRelFalse : relTwoLanguage.Structure Bool where
  funMap f := Empty.elim f
  RelMap _ _ := False

/-- Auxiliary copy of `Bool` carrying the full binary relation `True` over `relTwoLanguage`. -/
@[ext] structure RelTwoTrue : Type where
  /-- Underlying Boolean coordinate. -/
  val : Bool
  deriving DecidableEq

/-- The two-element carrier `RelTwoTrue` is nontrivial. -/
instance instNontrivialRelTwoTrue : Nontrivial RelTwoTrue :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg RelTwoTrue.val h)⟩⟩

/-- Local `relTwoLanguage`-structure on `RelTwoTrue` interpreting `relTwoSymb` as `True`. -/
@[instance_reducible]
local instance instStructureRelTwoTrue : relTwoLanguage.Structure RelTwoTrue where
  funMap f := Empty.elim f
  RelMap _ _ := True

/-- Two-factor family over `Fin 2`: coordinate `0` carries `RelTwoTrue` (full relation `True`),
while coordinate `1` carries `Bool` (empty relation `False`). -/
@[expose] def relTwoFamily : Fin 2 → Type
  | 0 => RelTwoTrue
  | 1 => Bool

/-- Coordinatewise `relTwoLanguage`-structure on `relTwoFamily`. -/
@[instance_reducible]
local instance instStructureRelTwoFamily : ∀ i : Fin 2, relTwoLanguage.Structure (relTwoFamily i)
  | 0 => instStructureRelTwoTrue
  | 1 => instStructureBoolRelFalse

/-- Diagonal `relTwoLanguage`-embedding `Bool ↪[relTwoLanguage] ∀ i : Fin 2, relTwoFamily i`
mapping `b : Bool` to `RelTwoTrue.mk b` at coordinate `0` and `b` at coordinate `1`. -/
def relTwoEmbedding : Bool ↪[relTwoLanguage] ∀ i : Fin 2, relTwoFamily i where
  toFun b
    | 0 => ⟨b⟩
    | 1 => b
  inj' _ _ h := congrFun h 1
  map_fun' {_} f := Empty.elim f
  map_rel' {_} r x := by
    rw [pi_relMap]
    refine ⟨fun h ↦ h 1, fun h ↦ ?_⟩
    exact False.elim h

/-- Coordinate evaluation of `relTwoEmbedding` at `0`. -/
@[simp] theorem relTwoEmbedding_apply_zero (b : Bool) : relTwoEmbedding b 0 = ⟨b⟩ := by rfl

/-- Coordinate evaluation of `relTwoEmbedding` at `1`. -/
@[simp] theorem relTwoEmbedding_apply_one (b : Bool) : relTwoEmbedding b 1 = b := by rfl

/-- **Relational-signature counterexample (subproduct factoring)**: over an arbitrary first-order
signature (`relTwoLanguage`), the projection of `relTwoEmbedding` onto `{0}` has trivial kernel
congruence `⊥`, yet `{0} ∉ factoringSets relTwoEmbedding` because coordinate `0` fails relation
reflection. -/
theorem not_mem_factoringSets_of_ker_eq_bot_relational :
    Congruence.ker ((projSub relTwoLanguage relTwoFamily {0}).comp
      relTwoEmbedding.toHom) = ⊥ ∧
      ({0} : Set (Fin 2)) ∉ factoringSets relTwoEmbedding := by
  refine ⟨(Congruence.ker_eq_bot_iff _).mpr fun a₁ a₂ h ↦ ?_, fun hmem ↦ ?_⟩
  · have h0 : relTwoEmbedding a₁ 0 = relTwoEmbedding a₂ 0 := by
      simpa only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using
        congrFun h ⟨0, Set.mem_singleton 0⟩
    exact congrArg RelTwoTrue.val h0
  · have hrel := (mem_factoringSets_iff_coords.mp hmem).2 relTwoSymb ![false, false]
      fun j hj ↦ by
        obtain rfl : j = 0 := Set.mem_singleton_iff.mp hj
        trivial
    exact hrel

/-- **Relational-signature counterexample (ultraproduct factorization)**: for
`U := pure (0 : Fin 2)`, composing `relTwoEmbedding` with the ultraproduct quotient map has
trivial kernel congruence (`⊥` / pullback `θ ∩ (A × A) = Δ(A)`), yet `Bool` admits no
`relTwoLanguage`-embedding into `U.Product relTwoFamily` at all. -/
theorem not_ultraproduct_embedding_of_ker_eq_bot_relational :
    let U : Ultrafilter (Fin 2) := pure 0
    Congruence.ker ((ReducedProduct.mk relTwoLanguage relTwoFamily (U : Filter (Fin 2))).comp
        relTwoEmbedding.toHom) = ⊥ ∧
      (Congruence.ker (ReducedProduct.mk relTwoLanguage relTwoFamily (U : Filter (Fin 2)))).comap
        relTwoEmbedding.toHom = ⊥ ∧
      IsEmpty (Bool ↪[relTwoLanguage] (U : Filter (Fin 2)).Product relTwoFamily) := by
  intro U
  have hker : Congruence.ker ((ReducedProduct.mk relTwoLanguage relTwoFamily
      (U : Filter (Fin 2))).comp relTwoEmbedding.toHom) = ⊥ := by
    refine (Congruence.ker_eq_bot_iff _).mpr fun a₁ a₂ h ↦ ?_
    rw [Hom.comp_apply, Hom.comp_apply, Embedding.coe_toHom, ReducedProduct.mk_eq_mk_iff] at h
    exact congrArg RelTwoTrue.val (Filter.mem_pure.mp h)
  refine ⟨hker, Congruence.ext fun a₁ a₂ ↦ Congruence.ext_iff.mp hker a₁ a₂, ⟨fun e ↦ ?_⟩⟩
  let x : Fin 2 → Bool := fun _ ↦ false
  let rep : Fin 2 → ∀ i : Fin 2, relTwoFamily i := fun k ↦ Quotient.out (e (x k))
  have heq : (fun k ↦ e (x k)) = fun k ↦ (rep k : (U : Filter (Fin 2)).Product relTwoFamily) :=
    funext fun k ↦ (Quotient.out_eq (e (x k))).symm
  have hrel_prod : Structure.RelMap relTwoSymb (fun k ↦ e (x k)) := by
    rw [heq]
    exact (ReducedProduct.relMap_cast relTwoSymb rep).mpr (Filter.eventually_pure.mpr trivial)
  exact (e.map_rel relTwoSymb x).mp hrel_prod

end RelationalCounterexample

/-! ### 2. Non-Simple Ring Witnesses on `ZMod 4` and `ZMod 6` -/

section ZMod4Witnesses

/-- Local `CompatibleRing` instance equipping `ZMod n` with its canonical `Language.ring`-structure
while preserving the product structure on `∀ i, ...` and `ZMod 2 × ZMod 3`. -/
@[instance_reducible]
local instance instCompatibleRingZModWit (n : ℕ) : Ring.CompatibleRing (ZMod n) :=
  Ring.compatibleRingOfRing (ZMod n)

/-- Over `Language.ring`, the non-simple ring `ZMod 4` is `κ`-subdirectly irreducible for every
cardinal `κ`. -/
theorem zmod4_isKappaSubdirectlyIrreducible (κ : Cardinal.{w}) :
    IsKappaSubdirectlyIrreducible Language.ring κ (ZMod 4) :=
  isKappaSubdirectlyIrreducible_of_isSubdirectlyIrreducible zmod4_isSubdirectlyIrreducible κ

/-- Over `Language.ring`, the non-simple ring `ZMod 4` is finitely subdirectly irreducible. -/
theorem zmod4_isFinitelySubdirectlyIrreducible :
    IsFinitelySubdirectlyIrreducible Language.ring (ZMod 4) :=
  isFinitelySubdirectlyIrreducible_of_isSubdirectlyIrreducible zmod4_isSubdirectlyIrreducible

/-- Mixed `ℕ`-indexed family with `ZMod 4` at coordinate `0` and `ZMod 2` at all `n + 1`. -/
@[expose] def zmod4NatFamily : ℕ → Type
  | 0 => ZMod 4
  | _ + 1 => ZMod 2

/-- Coordinatewise `Language.ring`-structure on `zmod4NatFamily`. -/
@[instance_reducible]
local instance instStructureZMod4NatFamily :
    ∀ n : ℕ, Language.ring.Structure (zmod4NatFamily n)
  | 0 => (instCompatibleRingZModWit 4).toStructure
  | _ + 1 => (instCompatibleRingZModWit 2).toStructure

/-- Indecomposable `Language.ring`-embedding `ZMod 4 ↪[Language.ring] ∀ n : ℕ, zmod4NatFamily n`
acting as the identity at `0` and reduction modulo `2` at all `n + 1`. -/
def zmod4NatEmbedding : ZMod 4 ↪[Language.ring] ∀ n : ℕ, zmod4NatFamily n where
  toFun x
    | 0 => x
    | _ + 1 => ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x
  inj' _ _ h := congrFun h 0
  map_fun' {_} f x := funext fun n ↦ by
    cases n with
    | zero => rfl
    | succ _ =>
      cases f with
      | add => exact map_add (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (x 0) (x 1)
      | mul => exact map_mul (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (x 0) (x 1)
      | neg => exact map_neg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (x 0)
      | zero => exact map_zero (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      | one => exact map_one (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  map_rel' {_} r := Empty.elim r

/-- Coordinate evaluation of `zmod4NatEmbedding` at `0`. -/
@[simp] theorem zmod4NatEmbedding_apply_zero (x : ZMod 4) : zmod4NatEmbedding x 0 = x := by rfl

/-- Coordinate evaluation of `zmod4NatEmbedding` at `n + 1`. -/
@[simp] theorem zmod4NatEmbedding_apply_succ (x : ZMod 4) (n : ℕ) :
    zmod4NatEmbedding x (n + 1) = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x := by
  rfl

/-- Characterization of factoring sets for `zmod4NatEmbedding`: `J ∈ factoringSets` iff `0 ∈ J`.
-/
theorem mem_factoringSets_zmod4Nat_iff {J : Set ℕ} :
    J ∈ factoringSets zmod4NatEmbedding ↔ 0 ∈ J := by
  rw [mem_factoringSets_iff_coords]
  refine ⟨fun h ↦ ?_, fun h0 ↦ ⟨fun a₁ a₂ ha ↦ ha 0 h0, fun {_} r ↦ Empty.elim r⟩⟩
  by_contra h0
  have heq : ∀ j ∈ J, zmod4NatEmbedding 0 j = zmod4NatEmbedding 2 j := by
    intro j hj
    cases j with
    | zero => exact absurd hj h0
    | succ _ =>
      change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (0 : ZMod 4) =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2
      decide
  exact absurd (h.1 0 2 heq) (by decide)

/-- `zmod4NatEmbedding` is indecomposable. -/
theorem isIndecomposable_zmod4Nat : IsIndecomposable zmod4NatEmbedding := by
  rw [isIndecomposable_iff]
  intro J
  rw [mem_factoringSets_zmod4Nat_iff, mem_factoringSets_zmod4Nat_iff, Set.mem_compl_iff]
  by_cases h0 : 0 ∈ J
  · exact Or.inl ⟨h0, not_not.mpr h0⟩
  · exact Or.inr ⟨h0, h0⟩

/-- **Joint intended-domain witness for cardinality-bounded ultraproduct embedding**: on the
non-simple `ℵ₁`-subdirectly irreducible ring `ZMod 4` (`κ = Cardinal.aleph 1 > ω`) and the
indecomposable embedding `zmod4NatEmbedding` into an infinite mixed product,
`exists_kappaCompleteUltrafilter_embedding` produces an `ℵ₁`-complete ultrafilter `U` (`U = pure 0`)
factoring `zmod4NatEmbedding` as a `Language.ring`-embedding into `U.Product zmod4NatFamily`. -/
theorem exists_kappaCompleteUltrafilter_embedding_zmod4Nat :
    ¬ IsSimpleStructure Language.ring (ZMod 4) ∧
      ∃ (U : Ultrafilter ℕ) (e : ZMod 4 ↪[Language.ring] (U : Filter ℕ).Product zmod4NatFamily),
        CardinalInterFilter (U : Filter ℕ) (Cardinal.aleph 1) ∧
          e.toHom = (ReducedProduct.mk Language.ring zmod4NatFamily (U : Filter ℕ)).comp
            zmod4NatEmbedding.toHom ∧
          U = pure 0 := by
  obtain ⟨U, e, hU, he⟩ := exists_kappaCompleteUltrafilter_embedding (Cardinal.aleph0_le_aleph 1)
    (zmod4_isKappaSubdirectlyIrreducible (Cardinal.aleph 1)) zmod4NatEmbedding
    isIndecomposable_zmod4Nat
  have h0U : ({0} : Set ℕ) ∈ U := by
    by_contra h0
    have hev : ∀ n : ℕ, ({n + 1} : Set ℕ)ᶜ ∈ (U : Filter ℕ) := fun n ↦ by
      by_contra hnc
      have hn : ({n + 1} : Set ℕ) ∈ U := (Ultrafilter.mem_or_compl_mem U {n + 1}).resolve_right hnc
      have h02 : (0 : ZMod 4) = 2 := by
        apply e.injective
        change e.toHom 0 = e.toHom 2
        rw [he]
        refine (ReducedProduct.mk_eq_mk_iff (L := Language.ring)).mpr
          (Filter.mem_of_superset hn fun j hj ↦ ?_)
        obtain rfl : j = n + 1 := Set.mem_singleton_iff.mp hj
        exact (by decide : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 0 =
          ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2)
      exact absurd h02 (by decide)
    have hlt : #(Set.range fun n : ℕ ↦ ({n + 1} : Set ℕ)ᶜ) < Cardinal.aleph 1 :=
      lt_of_le_of_lt Cardinal.mk_range_le
        (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_lt_aleph_one)
    have hinter : ⋂₀ (Set.range fun n : ℕ ↦ ({n + 1} : Set ℕ)ᶜ) ∈ (U : Filter ℕ) :=
      hU.cardinal_sInter_mem _ hlt fun _ ⟨n, hn⟩ ↦ hn ▸ hev n
    refine h0 (Filter.mem_of_superset hinter fun k hk ↦ ?_)
    cases k with
    | zero => exact Set.mem_singleton 0
    | succ n => exact False.elim (Set.mem_sInter.mp hk _ ⟨n, rfl⟩ rfl)
  have hUpure : U = pure 0 := Ultrafilter.ext fun S ↦
    ⟨fun hS ↦ by
      by_contra h0S
      have hdisj : ({0} : Set ℕ) ∩ S = ∅ := by ext x; simp_all
      exact U.empty_notMem (hdisj ▸ Filter.inter_mem h0U hS),
     fun h0S ↦ Filter.mem_of_superset h0U (Set.singleton_subset_iff.mpr h0S)⟩
  exact ⟨not_zmod4_isSimpleStructure, U, e, hU, he, hUpure⟩

/-- Doubled `ℕ ⊕ ℕ`-indexed embedding of `zmod4NatEmbedding`. -/
def zmod4DoubleEmbedding :
    ZMod 4 ↪[Language.ring] ∀ k : ℕ ⊕ ℕ, Sum.elim zmod4NatFamily zmod4NatFamily k :=
  doubleSumEmbedding zmod4NatEmbedding

/-- Definitional unfolding of `zmod4DoubleEmbedding`. -/
theorem zmod4DoubleEmbedding_def :
    zmod4DoubleEmbedding = doubleSumEmbedding zmod4NatEmbedding := by rfl

/-- Characterization of factoring sets for `zmod4DoubleEmbedding`:
`J ∈ factoringSets` if and only if `Sum.inl 0 ∈ J ∨ Sum.inr 0 ∈ J`. -/
theorem mem_factoringSets_zmod4Double_iff {J : Set (ℕ ⊕ ℕ)} :
    J ∈ factoringSets zmod4DoubleEmbedding ↔ Sum.inl 0 ∈ J ∨ Sum.inr 0 ∈ J := by
  rw [zmod4DoubleEmbedding_def, mem_factoringSets_iff_coords]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun a₁ a₂ ha ↦ ?_, fun {_} r ↦ Empty.elim r⟩⟩
  · by_contra hnot
    push Not at hnot
    have heq : ∀ k ∈ J, doubleSumEmbedding zmod4NatEmbedding 0 k =
        doubleSumEmbedding zmod4NatEmbedding 2 k := by
      intro k hk
      rcases k with n | n
      · cases n with
        | zero => exact absurd hk hnot.1
        | succ _ =>
          rw [doubleSumEmbedding_apply_inl, doubleSumEmbedding_apply_inl]
          exact (by decide : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 0 =
            ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2)
      · cases n with
        | zero => exact absurd hk hnot.2
        | succ _ =>
          rw [doubleSumEmbedding_apply_inr, doubleSumEmbedding_apply_inr]
          exact (by decide : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 0 =
            ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2)
    exact absurd (h.1 0 2 heq) (by decide)
  · rcases h with h0 | h0
    · have h' := ha (.inl 0) h0
      rw [doubleSumEmbedding_apply_inl, doubleSumEmbedding_apply_inl] at h'
      exact h'
    · have h' := ha (.inr 0) h0
      rw [doubleSumEmbedding_apply_inr, doubleSumEmbedding_apply_inr] at h'
      exact h'

/-- **Diagonal factorization witness**: `zmod4DoubleEmbedding` is decomposable and factors through
`Embedding.diag Language.ring (ZMod 4)`. -/
theorem exists_comp_diag_zmod4Double :
    ∃ g : ZMod 4 × ZMod 4 ↪[Language.ring]
        ∀ k : ℕ ⊕ ℕ, Sum.elim zmod4NatFamily zmod4NatFamily k,
      g.comp (Embedding.diag Language.ring (ZMod 4)) = zmod4DoubleEmbedding := by
  rw [zmod4DoubleEmbedding_def]
  exact exists_comp_diag_of_isDecomposable (isDecomposable_doubleSumEmbedding zmod4NatEmbedding)

/-- **Indecomposability sharpness witness**: dropping indecomposability from `zmod4DoubleEmbedding`
breaks binary intersection closure of `factoringSets`, since `{Sum.inl 0}` and `{Sum.inr 0}` both
lie in `factoringSets` while their intersection `∅` does not. -/
theorem not_filter_factoringSets_zmod4Double :
    ({Sum.inl 0} : Set (ℕ ⊕ ℕ)) ∈ factoringSets zmod4DoubleEmbedding ∧
      ({Sum.inr 0} : Set (ℕ ⊕ ℕ)) ∈ factoringSets zmod4DoubleEmbedding ∧
      ({Sum.inl 0} ∩ {Sum.inr 0} : Set (ℕ ⊕ ℕ)) ∉ factoringSets zmod4DoubleEmbedding := by
  refine ⟨mem_factoringSets_zmod4Double_iff.mpr (Or.inl rfl),
    mem_factoringSets_zmod4Double_iff.mpr (Or.inr rfl), fun h ↦ ?_⟩
  rcases mem_factoringSets_zmod4Double_iff.mp h with h0 | h0 <;> simp at h0

private lemma chain_sInter_mem_zmod4Double {C : Set (Set (ℕ ⊕ ℕ))}
    (hC : C ⊆ factoringSets zmod4DoubleEmbedding) (hc : IsChain (· ⊇ ·) C) :
    ⋂₀ C ∈ factoringSets zmod4DoubleEmbedding := by
  rw [mem_factoringSets_zmod4Double_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨J₁, hJ₁C, hJ₁inl⟩ : ∃ J₁ ∈ C, Sum.inl 0 ∉ J₁ := by
    simpa [Set.mem_sInter] using hnot.1
  obtain ⟨J₂, hJ₂C, hJ₂inr⟩ : ∃ J₂ ∈ C, Sum.inr 0 ∉ J₂ := by
    simpa [Set.mem_sInter] using hnot.2
  have hJ₁inr : Sum.inr 0 ∈ J₁ :=
    (mem_factoringSets_zmod4Double_iff.mp (hC hJ₁C)).resolve_left hJ₁inl
  have hJ₂inl : Sum.inl 0 ∈ J₂ :=
    (mem_factoringSets_zmod4Double_iff.mp (hC hJ₂C)).resolve_right hJ₂inr
  rcases hc.total hJ₁C hJ₂C with h21 | h12
  · exact hJ₁inl (h21 hJ₂inl)
  · exact hJ₂inr (h12 hJ₁inr)

/-- **Subproduct-thinning positive witness**: `zmod4DoubleEmbedding` satisfies descending-chain
closure in `factoringSets`, so `ZMod 4`'s finite subdirect irreducibility thins
`zmod4DoubleEmbedding` to an indecomposable subproduct embedding. -/
theorem exists_subset_isIndecomposable_projSub_zmod4Double :
    ∃ (J : Set (ℕ ⊕ ℕ))
      (fJ : ZMod 4 ↪[Language.ring] ∀ j : J, Sum.elim zmod4NatFamily zmod4NatFamily j.1),
      fJ.toHom = (projSub Language.ring _ J).comp zmod4DoubleEmbedding.toHom ∧
        IsIndecomposable fJ :=
  exists_subset_isIndecomposable_projSub zmod4_isFinitelySubdirectlyIrreducible
    zmod4DoubleEmbedding fun _ _ hC hc ↦ chain_sInter_mem_zmod4Double hC hc

/-- Canonical `Language.ring`-embedding `ZMod 6 ↪[Language.ring] ∀ b : Bool, bif b then ZMod 2
else ZMod 3` induced by the Chinese Remainder isomorphism. -/
def zmod6BoolEmbedding :
    ZMod 6 ↪[Language.ring] ∀ b : Bool, bif b then ZMod 2 else ZMod 3 :=
  (Equiv.prodEquivPiBool (L := Language.ring)).toEmbedding.comp zmod6RingEquivProd.toEmbedding

/-- Definitional unfolding of `zmod6BoolEmbedding`. -/
theorem zmod6BoolEmbedding_def :
    zmod6BoolEmbedding =
      (Equiv.prodEquivPiBool (L := Language.ring)).toEmbedding.comp
        zmod6RingEquivProd.toEmbedding := by
  rfl

/-- **Finite subdirect irreducibility sharpness**: `ZMod 6` is not finitely subdirectly irreducible
over `Language.ring`, and `zmod6BoolEmbedding` fails to factor through any ultraproduct over `Bool`.
-/
theorem not_zmod6_isFinitelySubdirectlyIrreducible :
    ¬ IsFinitelySubdirectlyIrreducible Language.ring (ZMod 6) := by
  intro hFSI
  obtain ⟨b, hb⟩ := exists_singleton_mem_factoringSets_of_finite hFSI zmod6BoolEmbedding
  have hinj := mem_factoringSets_iff_injective.mp hb
  cases b with
  | true =>
    have h02 : (0 : ZMod 6) = 2 := hinj (funext fun ⟨j, hj⟩ ↦ by
      obtain rfl : j = true := Set.mem_singleton_iff.mp hj
      simp only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply]
      change (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3) 0).1 =
        (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3) 2).1
      decide)
    exact absurd h02 (by decide)
  | false =>
    have h03 : (0 : ZMod 6) = 3 := hinj (funext fun ⟨j, hj⟩ ↦ by
      obtain rfl : j = false := Set.mem_singleton_iff.mp hj
      simp only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply]
      change (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3) 0).2 =
        (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3) 3).2
      decide)
    exact absurd h03 (by decide)

/-- `ZMod 6` admits no `Language.ring`-embedding into any ultraproduct over `Bool` of `ZMod 2` and
`ZMod 3`, illustrating that finite subdirect irreducibility cannot be omitted from the ultraproduct
embedding theorem. -/
theorem zmod6Bool_no_ultraproduct_embedding (U : Ultrafilter Bool) :
    IsEmpty (ZMod 6 ↪[Language.ring]
      (U : Filter Bool).Product (fun b : Bool ↦ bif b then ZMod 2 else ZMod 3)) := by
  refine ⟨fun e ↦ ?_⟩
  have hinj_at : ∀ b : Bool, ({b} : Set Bool) ∈ U →
      Function.Injective (fun x : ZMod 6 ↦ Quotient.out (e x) b) := fun b hb x y hxy ↦ by
    apply e.injective
    rw [← Quotient.out_eq (e x), ← Quotient.out_eq (e y)]
    refine Quotient.sound (Filter.mem_of_superset hb fun c hc ↦ ?_)
    obtain rfl : c = b := Set.mem_singleton_iff.mp hc
    exact hxy
  rcases Ultrafilter.mem_or_compl_mem U ({true} : Set Bool) with htrue | hfalse
  · have hcard := Fintype.card_le_of_injective (β := ZMod 2)
      (fun x : ZMod 6 ↦ Quotient.out (e x) true) (hinj_at true htrue)
    simp at hcard
  · have hfalse' : ({false} : Set Bool) ∈ U := by
      convert hfalse using 1; ext b; cases b <;> simp
    have hcard := Fintype.card_le_of_injective (β := ZMod 3)
      (fun x : ZMod 6 ↦ Quotient.out (e x) false) (hinj_at false hfalse')
    simp at hcard

end ZMod4Witnesses

/-! ### 3. Descending-Chain Sharpness for Proposition 2 on `ℤ` -/

section IntChainSharpness

/-- Any integral domain (`[Ring R] [IsDomain R] [Ring.CompatibleRing R]`) is finitely subdirectly
irreducible over `Language.ring`. -/
theorem isFinitelySubdirectlyIrreducible_of_isDomain (R : Type w) [Ring R] [IsDomain R]
    [Ring.CompatibleRing R] :
    IsFinitelySubdirectlyIrreducible Language.ring R :=
  isFinitelySubdirectlyIrreducible_iff_paperLib.mpr
    (PaperLib.FirstOrder.Language.isFinitelySubdirectlyIrreducible_of_isDomain R)

/-- Local `CompatibleRing` instance for `ℤ`. -/
@[instance_reducible]
local instance instCompatibleRingIntWit : Ring.CompatibleRing ℤ :=
  Ring.compatibleRingOfRing ℤ

/-- Local `CompatibleRing` instance for `ZMod (2 ^ (n + 1))`. -/
@[instance_reducible]
local instance instCompatibleRingZModPow2 (n : ℕ) : Ring.CompatibleRing (ZMod (2 ^ (n + 1))) :=
  Ring.compatibleRingOfRing (ZMod (2 ^ (n + 1)))

/-- Canonical `Language.ring`-embedding `ℤ ↪[Language.ring] ∀ n : ℕ, ZMod (2 ^ (n + 1))`. -/
def intPow2Embedding : ℤ ↪[Language.ring] ∀ n : ℕ, ZMod (2 ^ (n + 1)) where
  toFun x n := (x : ZMod (2 ^ (n + 1)))
  inj' a b h := by
    let n : ℕ := (a - b).natAbs
    have hdvd : ((2 ^ (n + 1) : ℕ) : ℤ) ∣ a - b :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub b a (2 ^ (n + 1))).mp (congrFun h n).symm
    by_contra hab
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hle : 2 ^ (n + 1) ≤ (a - b).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd)
    have hlt : n < 2 ^ (n + 1) :=
      lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self (by decide : 1 < 2))
    omega
  map_fun' {_} f x := funext fun n ↦ by
    let y : Fin _ → ZMod (2 ^ (n + 1)) := fun i ↦ (x i : ZMod (2 ^ (n + 1)))
    cases f with
    | add => exact (Int.cast_add _ _).trans ((instCompatibleRingZModPow2 n).funMap_add y).symm
    | mul => exact (Int.cast_mul _ _).trans ((instCompatibleRingZModPow2 n).funMap_mul y).symm
    | neg => exact (Int.cast_neg _).trans ((instCompatibleRingZModPow2 n).funMap_neg y).symm
    | zero => exact Int.cast_zero.trans ((instCompatibleRingZModPow2 n).funMap_zero y).symm
    | one => exact Int.cast_one.trans ((instCompatibleRingZModPow2 n).funMap_one y).symm
  map_rel' {_} r := Empty.elim r

/-- Evaluation of `intPow2Embedding x` at coordinate `n : ℕ`. -/
@[simp] theorem intPow2Embedding_apply (x : ℤ) (n : ℕ) :
    intPow2Embedding x n = (x : ZMod (2 ^ (n + 1))) := by rfl

/-- Characterization of factoring sets for `intPow2Embedding`: `J ∈ factoringSets` iff `J.Infinite`.
-/
theorem mem_factoringSets_intPow2_iff {J : Set ℕ} :
    J ∈ factoringSets intPow2Embedding ↔ J.Infinite := by
  rw [mem_factoringSets_iff_coords]
  refine ⟨fun h hfin ↦ ?_, fun hinf ↦ ⟨fun a b ha ↦ ?_, fun {_} r ↦ Empty.elim r⟩⟩
  · let N : ℕ := hfin.toFinset.sup id + 1
    have hp_ne : ((2 ^ N : ℕ) : ℤ) ≠ 0 := by positivity
    have heq : ∀ j ∈ J, intPow2Embedding ((2 ^ N : ℕ) : ℤ) j = intPow2Embedding 0 j := by
      intro j hj
      have hjle : j + 1 ≤ N :=
        Nat.succ_le_succ (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hj))
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 hjle
      simp only [intPow2Embedding_apply, Int.cast_zero, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff (2 ^ N) (2 ^ (j + 1))).mpr hdvd
    exact hp_ne (h.1 _ 0 heq)
  · obtain ⟨n, hnJ, hngt⟩ := hinf.exists_gt (a - b).natAbs
    have hn := ha n hnJ
    simp only [intPow2Embedding_apply] at hn
    have hdvd : ((2 ^ (n + 1) : ℕ) : ℤ) ∣ a - b :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub b a (2 ^ (n + 1))).mp hn.symm
    by_contra hab
    have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hdvd_nat : 2 ^ (n + 1) ∣ (a - b).natAbs := Int.natCast_dvd.mp hdvd
    have hle : 2 ^ (n + 1) ≤ (a - b).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hsub_ne) hdvd_nat
    have hpow : n + 1 < 2 ^ (n + 1) := Nat.lt_pow_self (by decide : 1 < 2)
    omega

/-- **Subproduct-thinning sharpness witness**: although `ℤ` is finitely subdirectly irreducible over
`Language.ring`, the descending chain `Set.range Set.Ici` in `factoringSets intPow2Embedding` has
empty intersection (`∉ factoringSets`), and consequently no subset `J : Set ℕ` makes the
subproduct projection of `intPow2Embedding` indecomposable. -/
theorem not_exists_subset_isIndecomposable_intPow2 :
    IsFinitelySubdirectlyIrreducible Language.ring ℤ ∧
      (let C := Set.range (fun n : ℕ ↦ Set.Ici n)
       C.Nonempty ∧ C ⊆ factoringSets intPow2Embedding ∧ IsChain (· ⊇ ·) C ∧
         ⋂₀ C ∉ factoringSets intPow2Embedding) ∧
      ¬ ∃ (J : Set ℕ) (fJ : ℤ ↪[Language.ring] ∀ j : J, ZMod (2 ^ (j.1 + 1))),
        fJ.toHom = (projSub Language.ring _ J).comp intPow2Embedding.toHom ∧
          IsIndecomposable fJ := by
  refine ⟨isFinitelySubdirectlyIrreducible_of_isDomain ℤ, ?_, ?_⟩
  · refine ⟨⟨Set.Ici 0, 0, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      rw [mem_factoringSets_intPow2_iff]
      exact Set.Ici_infinite n
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ _
      rcases le_total n m with h | h
      · exact Or.inl (Set.Ici_subset_Ici.mpr h)
      · exact Or.inr (Set.Ici_subset_Ici.mpr h)
    · rw [mem_factoringSets_intPow2_iff, Set.not_infinite]
      have hemp : ⋂₀ Set.range (fun n : ℕ ↦ Set.Ici n) = ∅ := by
        ext k
        simp only [Set.mem_sInter, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
          Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
        exact ⟨k + 1, Nat.lt_succ_self k⟩
      rw [hemp]
      exact Set.finite_empty
  · rintro ⟨J, fJ, hfJ, hfJ_ind⟩
    have hJinf : J.Infinite := mem_factoringSets_intPow2_iff.mp
      (mem_factoringSets_iff.mpr ⟨fJ, hfJ⟩)
    let e : ℕ → ℕ := Nat.nth (· ∈ J)
    have he_mem : ∀ k : ℕ, e k ∈ J := fun k ↦ Nat.nth_mem_of_infinite hJinf k
    have he_mono : StrictMono e := Nat.nth_strictMono hJinf
    let K : Set J := {j : J | ∃ k : ℕ, e (2 * k) = j.1}
    have hK_mem : K ∈ factoringSets fJ := by
      rw [mem_factoringSets_projSub_iff (B := fun i : ℕ ↦ ZMod (2 ^ (i + 1))) hfJ,
        mem_factoringSets_intPow2_iff]
      exact Set.infinite_of_injective_forall_mem
        (he_mono.injective.comp (fun a b h ↦ by omega))
        fun k ↦ ⟨⟨e (2 * k), he_mem (2 * k)⟩, ⟨k, rfl⟩, rfl⟩
    have hKc_mem : Kᶜ ∈ factoringSets fJ := by
      rw [mem_factoringSets_projSub_diff_iff
        (B := fun i : ℕ ↦ ZMod (2 ^ (i + 1))) hfJ, mem_factoringSets_intPow2_iff]
      refine Set.infinite_of_injective_forall_mem
        (he_mono.injective.comp (fun a b h ↦ by omega))
        fun k ↦ ⟨he_mem (2 * k + 1), ?_⟩
      rintro ⟨j, ⟨m, hm⟩, hjm⟩
      have hne : (2 * m : ℕ) ≠ 2 * k + 1 := by omega
      exact hne (he_mono.injective (hm.trans hjm))
    exact not_mem_compl_of_isIndecomposable hfJ_ind hK_mem hKc_mem

end IntChainSharpness

end Papers.arxiv_2211_06633
