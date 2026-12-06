module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Ó Conghaile, "Cohomology in Constraint
   Satisfaction and Structure Isomorphism", lipics-mfcs-2022-75, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.75. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import Papers.lipics_mfcs_2022_75.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic

/-!
# Presheaves of Local Homomorphisms, Isomorphisms, and Pebble Games (Section 3)

Formalization of Section 3 of Adam Ó Conghaile,
*Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`).

## Main results

* `Papers.«lipics-mfcs-2022-75».nonempty_hom_iff_globalSection` and
  `Papers.«lipics-mfcs-2022-75».nonempty_equiv_iff_globalSection` (Observation 1):
  CSP and SI correspond to global sections of `ℋ(A, B)` and `ℐ(A, B)`.
* `Papers.«lipics-mfcs-2022-75».nonempty_hom_iff_localGlobalSection` and
  `Papers.«lipics-mfcs-2022-75».nonempty_equiv_iff_localGlobalSection` (Lemma 2):
  local global-section characterizations for `ℋ_k(A, B)` (`k ≥ max 1 arity`) and
  `ℐ_k(A, B)` (`k ≥ max 2 arity`), together with sharpness counterexamples at `k = 0` and `k = 1`
  (`lemma2_csp_counterexample_zero`, `lemma2_si_counterexample_one`).
* `Papers.«lipics-mfcs-2022-75».positionalStrategyEquivFlasqueSubpresheaf` (Proposition 3):
  bijection between positional strategies in the existential `k`-pebble game and non-empty flasque
  subpresheaves of `ℋ_k(A, B)`.
* `Papers.«lipics-mfcs-2022-75».kConsistent_iff_coflasquification_nonempty` and
  `Papers.«lipics-mfcs-2022-75».kWLEquiv_iff_wlFixpoint_nonempty` (Sections 3.3.1–3.3.2):
  greatest-fixpoint characterizations of `→_k` and `≡_k`.
* `Papers.«lipics-mfcs-2022-75».KWLEquiv.bijPebbleWinsForever` and
  `Papers.«lipics-mfcs-2022-75».KWLEquiv.realize_countingFormula_iff`:
  bridge to `Cslib.Logic.FO.BijPebbleWinsForever` and `C^k` sentence indistinguishability.
-/

public section

universe u v w w'

open CategoryTheory FirstOrder Language Opposite

namespace Papers.lipics_mfcs_2022_75

private theorem bijective_of_injective_of_natCard_eq {A : Type w} {B : Type w'}
    [Finite A] [Finite B] (hcard : Nat.card A = Nat.card B) {f : A → B}
    (hinj : Function.Injective f) : Function.Bijective f := by
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  have hfc : Fintype.card A = Fintype.card B := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hfc⟩

/-! ### Observation 1: Global sections of `ℋ(A, B)` and `ℐ(A, B)` (Section 3.2) -/

section Observation1

variable {L : Language.{u, v}} [L.IsRelational]
  {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]

/-- Explicit equivalence between total homomorphisms `A →[L] B` and global sections of
`ℋ(A, B)`. -/
def homEquivGlobalSection : (A →[L] B) ≃ GlobalSection (homPresheaf L A B) where
  toFun f := (globalSectionEquiv (homPresheaf L A B)).symm
    ⟨fun U ↦ PartialHom.ofHom f U, fun h ↦ by
      rw [homPresheaf_map, PartialHom.restrict_ofHom]⟩
  invFun η :=
    let s := (globalSectionEquiv (homPresheaf L A B)) η
    let sU : PartialHom L A B Set.univ := s.1 Set.univ
    { toFun := fun a ↦ sU ⟨a, Set.mem_univ a⟩
      map_fun' := fun f _ ↦ isEmptyElim f
      map_rel' := fun R x hx ↦ sU.map_rel R (fun i ↦ ⟨x i, Set.mem_univ (x i)⟩) hx }
  left_inv f := by
    ext a
    let η := (globalSectionEquiv (homPresheaf L A B)).symm
      ⟨fun U ↦ PartialHom.ofHom f U, fun h ↦ by rw [homPresheaf_map, PartialHom.restrict_ofHom]⟩
    have h : globalSectionEquiv (homPresheaf L A B) η =
        ⟨fun U ↦ PartialHom.ofHom f U,
          fun h ↦ by rw [homPresheaf_map, PartialHom.restrict_ofHom]⟩ :=
      (globalSectionEquiv (homPresheaf L A B)).apply_symm_apply _
    have hU : (((globalSectionEquiv (homPresheaf L A B)) η).1 Set.univ :
        PartialHom L A B Set.univ) = PartialHom.ofHom f Set.univ :=
      congrFun (congrArg Subtype.val h) Set.univ
    exact (congrArg (fun p : PartialHom L A B Set.univ ↦ p ⟨a, Set.mem_univ a⟩) hU).trans
      (PartialHom.ofHom_apply f Set.univ ⟨a, Set.mem_univ a⟩)
  right_inv η := by
    apply (globalSectionEquiv (homPresheaf L A B)).injective
    simp only [Equiv.apply_symm_apply]
    ext U
    let sec (V : Set A) : PartialHom L A B V := (globalSectionEquiv (homPresheaf L A B) η).1 V
    change PartialHom.ofHom _ U = sec U
    apply DFunLike.ext
    intro x
    have hcomp : (sec Set.univ).restrict (Set.subset_univ U) = sec U :=
      (globalSectionEquiv (homPresheaf L A B) η).2 (Set.subset_univ U)
    have hval := congrFun (congrArg DFunLike.coe hcomp) x
    rw [PartialHom.restrict_apply] at hval
    rw [PartialHom.ofHom_apply]
    exact hval

/-- Observation 1 (CSP part): `(A, B) ∈ CSP ↔ ℋ(A, B)` has a global section. -/
theorem nonempty_hom_iff_globalSection :
    Nonempty (A →[L] B) ↔ Nonempty (GlobalSection (homPresheaf L A B)) :=
  (homEquivGlobalSection (L := L) (A := A) (B := B)).nonempty_congr

/-- Observation 1 (SI part): when `A` and `B` are finite with `|A| = |B|`,
`(A, B) ∈ SI ↔ ℐ(A, B)` has a global section. -/
theorem nonempty_equiv_iff_globalSection [Finite A] [Finite B] (hcard : Nat.card A = Nat.card B) :
    Nonempty (A ≃[L] B) ↔ Nonempty (GlobalSection (isoPresheaf L A B)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(globalSectionEquiv (isoPresheaf L A B)).symm
      ⟨fun U ↦ PartialIso.ofEquiv e U, fun h ↦ by
        rw [isoPresheaf_map, PartialIso.restrict_ofEquiv]⟩⟩
  · rintro ⟨η⟩
    let s := (globalSectionEquiv (isoPresheaf L A B)) η
    let sU : PartialIso L A B Set.univ := s.1 Set.univ
    let f : A → B := fun a ↦ sU ⟨a, Set.mem_univ a⟩
    have hinj : Function.Injective f := fun a₁ a₂ h ↦
      congrArg (Subtype.val : {a : A // a ∈ (Set.univ : Set A)} → A)
        (sU.injective (a₁ := ⟨a₁, Set.mem_univ a₁⟩) (a₂ := ⟨a₂, Set.mem_univ a₂⟩) h)
    have hbij : Function.Bijective f := bijective_of_injective_of_natCard_eq hcard hinj
    refine ⟨{ Equiv.ofBijective f hbij with
      map_fun' := fun fn _ ↦ isEmptyElim fn
      map_rel' := fun R x ↦ sU.map_rel_iff R (fun i ↦ ⟨x i, Set.mem_univ (x i)⟩) }⟩

end Observation1

/-! ### Lemma 2: Global sections of `ℋ_k(A, B)` and `ℐ_k(A, B)` (Section 3.2) -/

section Lemma2

variable {L : Language.{u, v}} [L.IsRelational]
  {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]

/-- Lemma 2 (CSP part): if `k ≥ 1` and `k ≥ arity(L)`, then
`(A, B) ∈ CSP ↔ ℋ_k(A, B)` has a global section. -/
theorem nonempty_hom_iff_localGlobalSection {k : ℕ} (hk : 1 ≤ k) (hL : HasArityLE L k) :
    Nonempty (A →[L] B) ↔ Nonempty (GlobalSection (localHomPresheaf L A B k)) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(globalSectionEquiv (localHomPresheaf L A B k)).symm
      ⟨fun U ↦ PartialHom.ofHom f U.carrier, fun h ↦ by
        rw [localHomPresheaf_map, PartialHom.restrict_ofHom]⟩⟩
  · rintro ⟨η⟩
    let s := (globalSectionEquiv (localHomPresheaf L A B k)) η
    let sec (U : SubsetsLE A k) : PartialHom L A B U.carrier := s.1 U
    let f : A → B := fun a ↦ sec (SubsetsLE.singleton a hk) ⟨a, SubsetsLE.mem_singleton a hk⟩
    have hcompat : ∀ (U : SubsetsLE A k) (x : U.carrier), sec U x = f x.1 := by
      intro U x
      have hle : SubsetsLE.singleton x.1 hk ≤ U := SubsetsLE.singleton_le_of_mem x.2 hk
      have hres : (sec U).restrict (SubsetsLE.le_iff.1 hle) = sec (SubsetsLE.singleton x.1 hk) :=
        s.2 hle
      have hval := congrFun (congrArg DFunLike.coe hres) ⟨x.1, SubsetsLE.mem_singleton x.1 hk⟩
      simpa only [PartialHom.restrict_apply] using hval
    refine ⟨{ toFun := f
              map_fun' := fun fn _ ↦ isEmptyElim fn
              map_rel' := fun R x hx ↦ ?_ }⟩
    let U := SubsetsLE.ofTuple x (hL.le R)
    have hrel := (sec U).map_rel R (fun i ↦ ⟨x i, SubsetsLE.mem_ofTuple x (hL.le R) i⟩) hx
    have heq : (fun i ↦ sec U ⟨x i, SubsetsLE.mem_ofTuple x (hL.le R) i⟩) = fun i ↦ f (x i) :=
      funext fun i ↦ hcompat U ⟨x i, SubsetsLE.mem_ofTuple x (hL.le R) i⟩
    change Structure.RelMap R (fun i ↦ f (x i))
    exact heq ▸ hrel

/-- Lemma 2 (SI part): if `k ≥ 2`, `k ≥ arity(L)`, and `A, B` are finite with `|A| = |B|`, then
`(A, B) ∈ SI ↔ ℐ_k(A, B)` has a global section. -/
theorem nonempty_equiv_iff_localGlobalSection [Finite A] [Finite B]
    (hcard : Nat.card A = Nat.card B) {k : ℕ} (hk : 2 ≤ k) (hL : HasArityLE L k) :
    Nonempty (A ≃[L] B) ↔ Nonempty (GlobalSection (localIsoPresheaf L A B k)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(globalSectionEquiv (localIsoPresheaf L A B k)).symm
      ⟨fun U ↦ PartialIso.ofEquiv e U.carrier, fun h ↦ by
        rw [localIsoPresheaf_map, PartialIso.restrict_ofEquiv]⟩⟩
  · rintro ⟨η⟩
    have hk1 : 1 ≤ k := le_trans (by decide) hk
    let s := (globalSectionEquiv (localIsoPresheaf L A B k)) η
    let sec (U : SubsetsLE A k) : PartialIso L A B U.carrier := s.1 U
    let f : A → B := fun a ↦ sec (SubsetsLE.singleton a hk1) ⟨a, SubsetsLE.mem_singleton a hk1⟩
    have hcompat : ∀ (U : SubsetsLE A k) (x : U.carrier), sec U x = f x.1 := by
      intro U x
      have hle : SubsetsLE.singleton x.1 hk1 ≤ U := SubsetsLE.singleton_le_of_mem x.2 hk1
      have hres : (sec U).restrict (SubsetsLE.le_iff.1 hle) = sec (SubsetsLE.singleton x.1 hk1) :=
        s.2 hle
      have hval := congrFun (congrArg DFunLike.coe hres) ⟨x.1, SubsetsLE.mem_singleton x.1 hk1⟩
      simpa only [PartialIso.restrict_apply] using hval
    have hinj : Function.Injective f := by
      intro a₁ a₂ hfa
      let U := SubsetsLE.pair a₁ a₂ hk
      have h1 : sec U ⟨a₁, SubsetsLE.mem_pair_left a₁ a₂ hk⟩ = f a₁ :=
        hcompat U ⟨a₁, SubsetsLE.mem_pair_left a₁ a₂ hk⟩
      have h2 : sec U ⟨a₂, SubsetsLE.mem_pair_right a₁ a₂ hk⟩ = f a₂ :=
        hcompat U ⟨a₂, SubsetsLE.mem_pair_right a₁ a₂ hk⟩
      exact congrArg (Subtype.val : U.carrier → A)
        ((sec U).injective (h1.trans (hfa.trans h2.symm)))
    have hbij : Function.Bijective f := bijective_of_injective_of_natCard_eq hcard hinj
    refine ⟨{ Equiv.ofBijective f hbij with
      map_fun' := fun fn _ ↦ isEmptyElim fn
      map_rel' := fun R x ↦ ?_ }⟩
    let U := SubsetsLE.ofTuple x (hL.le R)
    have heq : (fun i ↦ sec U ⟨x i, SubsetsLE.mem_ofTuple x (hL.le R) i⟩) = fun i ↦ f (x i) :=
      funext fun i ↦ hcompat U ⟨x i, SubsetsLE.mem_ofTuple x (hL.le R) i⟩
    change Structure.RelMap R (fun i ↦ f (x i)) ↔ Structure.RelMap R x
    rw [← heq]
    exact (sec U).map_rel_iff R (fun i ↦ ⟨x i, SubsetsLE.mem_ofTuple x (hL.le R) i⟩)

/-- Trivial structure over the empty language on any type. -/
@[instance_reducible]
private def emptyLangStructure (α : Type*) : Language.empty.Structure α where
  funMap f := isEmptyElim f
  RelMap r := isEmptyElim r

/-- Sharpness counterexample for Lemma 2 (CSP part) at `k = 0`: over the empty relational signature
(arity `0`), `ℋ_0(PUnit, PEmpty)` admits a global section while no homomorphism `PUnit → PEmpty`
exists, showing `1 ≤ k` is necessary. -/
theorem lemma2_csp_counterexample_zero :
    HasArityLE Language.empty 0 ∧
      ∃ (_ : Language.empty.Structure PUnit.{1}) (_ : Language.empty.Structure PEmpty.{1}),
        Nonempty (GlobalSection (localHomPresheaf Language.empty PUnit.{1} PEmpty.{1} 0)) ∧
        ¬ Nonempty (PUnit.{1} →[Language.empty] PEmpty.{1}) := by
  let _ := emptyLangStructure PUnit.{1}
  let _ := emptyLangStructure PEmpty.{1}
  refine ⟨hasArityLE_iff.2 fun R ↦ isEmptyElim R,
    emptyLangStructure PUnit.{1}, emptyLangStructure PEmpty.{1},
    ⟨(globalSectionEquiv _).symm ⟨fun U ↦
      { toFun := fun x ↦ by
          have hne : U.carrier.Nonempty := ⟨x.1, x.2⟩
          have hpos : 0 < U.carrier.ncard := (Set.ncard_pos U.finite).2 hne
          exact absurd (lt_of_lt_of_le hpos U.ncard_le) (Nat.lt_irrefl 0)
        map_rel' := fun R ↦ isEmptyElim R }, fun {U' U} h ↦ by
          change PartialHom.restrict (SubsetsLE.le_iff.1 h) _ = _
          apply DFunLike.ext
          intro x
          have hne : U'.carrier.Nonempty := ⟨x.1, x.2⟩
          have hpos : 0 < U'.carrier.ncard := (Set.ncard_pos U'.finite).2 hne
          exact absurd (lt_of_lt_of_le hpos U'.ncard_le) (Nat.lt_irrefl 0)⟩⟩,
    fun ⟨f⟩ ↦ PEmpty.elim (f PUnit.unit)⟩

/-- Unary relational signature with a single unary relation symbol, used to witness the necessity
of `2 ≤ k` in Lemma 2 (SI part). -/
@[expose]
def unaryRelLanguage : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => PUnit
    | _ => PEmpty

instance : unaryRelLanguage.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Two-element structure where the unary predicate holds on both elements. -/
@[instance_reducible]
private def unaryAllTrue : unaryRelLanguage.Structure (Fin 2) where
  funMap f := PEmpty.elim f
  RelMap := fun {n} R _ ↦
    match n, R with
    | 1, _ => True
    | 0, r => PEmpty.elim r
    | _ + 2, r => PEmpty.elim r

/-- Two-element structure on `Bool` where the unary predicate holds only on `false`. -/
@[instance_reducible]
private def unaryOnlyFalse : unaryRelLanguage.Structure Bool where
  funMap f := PEmpty.elim f
  RelMap := fun {n} R x ↦
    match n, R with
    | 1, _ => x 0 = false
    | 0, r => PEmpty.elim r
    | _ + 2, r => PEmpty.elim r

/-- Sharpness counterexample for Lemma 2 (SI part) at `k = 1`: over a unary signature (arity `1`),
two 2-element structures with `|A| = |B| = 2` can be non-isomorphic while `ℐ_1(A, B)` admits a
global section (sending every singleton to `false`), showing `2 ≤ k` is needed for injectivity. -/
theorem lemma2_si_counterexample_one :
    HasArityLE unaryRelLanguage 1 ∧
      ∃ (_ : unaryRelLanguage.Structure (Fin 2)) (_ : unaryRelLanguage.Structure Bool),
        Nat.card (Fin 2) = Nat.card Bool ∧
        Nonempty (GlobalSection (localIsoPresheaf unaryRelLanguage (Fin 2) Bool 1)) ∧
        ¬ Nonempty (Fin 2 ≃[unaryRelLanguage] Bool) := by
  let _ := unaryAllTrue
  let _ := unaryOnlyFalse
  refine ⟨hasArityLE_iff.2 fun {n} R ↦ ?_, unaryAllTrue, unaryOnlyFalse, by simp, ?_, ?_⟩
  · match n with
    | 0 => exact PEmpty.elim R
    | 1 => exact le_rfl
    | _ + 2 => exact PEmpty.elim R
  · refine ⟨(globalSectionEquiv _).symm ⟨fun U ↦
      { toFun := fun _ ↦ false
        map_rel' := fun {n} R _ _ ↦ by
          match n with
          | 0 => exact PEmpty.elim R
          | 1 => exact rfl
          | _ + 2 => exact PEmpty.elim R
        inj' := fun x y _ ↦ by
          by_contra hxy
          have hpair : ({x.1, y.1} : Set (Fin 2)) ⊆ U.carrier := by
            intro z hz
            rcases hz with rfl | rfl
            · exact x.2
            · exact y.2
          have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
          have h2 : ({x.1, y.1} : Set (Fin 2)).ncard = 2 := Set.ncard_pair hne
          have hle := Set.ncard_le_ncard hpair U.finite
          have hU := U.ncard_le
          omega
        map_rel_rev' := fun {n} R _ _ ↦ by
          match n with
          | 0 => exact PEmpty.elim R
          | 1 => exact trivial
          | _ + 2 => exact PEmpty.elim R }, fun {U' U} h ↦ by
            change PartialIso.restrict (SubsetsLE.le_iff.1 h) _ = _
            apply DFunLike.ext
            intro x
            rw [PartialIso.restrict_apply]
            rfl⟩⟩
  · rintro ⟨e⟩
    have h0 : e 0 = false := (e.map_rel (n := 1) PUnit.unit (fun _ ↦ 0)).2 trivial
    have h1 : e 1 = false := (e.map_rel (n := 1) PUnit.unit (fun _ ↦ 1)).2 trivial
    have h01 : (0 : Fin 2) = 1 := e.injective (h0.trans h1.symm)
    exact absurd h01 (by decide)

end Lemma2

/-! ### Proposition 3: Flasque subpresheaves and existential `k`-pebble strategies (Sec. 3.3.1) -/

section Proposition3

/-- A positional winning strategy for Duplicator in the existential `k`-pebble game from `A` to `B`
(Sections 2.2 & 3.3.1): a non-empty, downward-closed subset of `Hom_k(A, B)` satisfying `Forth`. -/
@[ext]
structure PositionalPebbleStrategy (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) where
  /-- The set of `k`-local partial homomorphisms in the strategy. -/
  carrier : Set (Σ U : SubsetsLE A k, PartialHom L A B U.carrier)
  /-- The strategy is non-empty. -/
  nonempty : carrier.Nonempty
  /-- Closure under restriction to subsets. -/
  down_closed : ∀ {U' U : SubsetsLE A k} (h : U' ≤ U) {s : PartialHom L A B U.carrier},
    ⟨U, s⟩ ∈ carrier → ⟨U', s.restrict h⟩ ∈ carrier
  /-- The forth property for every section with domain size `< k`. -/
  forth : ∀ {U : SubsetsLE A k} {s : PartialHom L A B U.carrier},
    ⟨U, s⟩ ∈ carrier → ∀ (hU : U.carrier.ncard < k) (a : A),
      ∃ s' : PartialHom L A B (U.insert a hU).carrier,
        ⟨U.insert a hU, s'⟩ ∈ carrier ∧ s'.restrict (U.le_insert a hU) = s

/-- A non-empty flasque subpresheaf of `ℋ_k(A, B)` (Section 3.3.1). -/
@[ext]
structure FlasqueSubpresheaf (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) where
  /-- The underlying subpresheaf of `ℋ_k(A, B)`. -/
  toSubpresheaf : Subpresheaf (localHomPresheaf L A B k)
  /-- Non-emptiness of the subpresheaf. -/
  nonempty : toSubpresheaf.Nonempty
  /-- Flasqueness (surjectivity of every restriction map). -/
  flasque : toSubpresheaf.IsFlasque

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

private theorem extend_by_diff_ncard (S : Subpresheaf (localHomPresheaf L A B k))
    (hforth : ∀ U s, s ∈ S.sections U → Forth S s) :
    ∀ (d : ℕ) {U' U : SubsetsLE A k} (h : U' ≤ U),
      (U.carrier \ U'.carrier).ncard = d →
      ∀ (s : PartialHom L A B U'.carrier), s ∈ S.sections U' →
        ∃ t : PartialHom L A B U.carrier, t ∈ S.sections U ∧ t.restrict h = s
  | 0, U', U, h, hd, s, hs => by
    have hdiff_fin : (U.carrier \ U'.carrier).Finite := U.finite.sdiff
    have hdiff_empty : U.carrier \ U'.carrier = ∅ := (Set.ncard_eq_zero hdiff_fin).1 hd
    have heq : U' = U := SubsetsLE.ext (Set.Subset.antisymm (SubsetsLE.le_iff.1 h)
      (Set.sdiff_eq_empty.1 hdiff_empty))
    subst heq
    exact ⟨s, hs, s.restrict_id⟩
  | d + 1, U', U, h, hd, s, hs => by
    have hdiff_fin : (U.carrier \ U'.carrier).Finite := U.finite.sdiff
    have hdiff_ne : (U.carrier \ U'.carrier).Nonempty :=
      (Set.ncard_pos hdiff_fin).1 (by omega)
    rcases hdiff_ne with ⟨a, haU, haU'⟩
    have hssub : U'.carrier ⊂ U.carrier :=
      Set.ssubset_iff_subset_ne.2 ⟨SubsetsLE.le_iff.1 h, fun heq ↦ haU' (heq.symm ▸ haU)⟩
    have hlt : U'.carrier.ncard < k :=
      lt_of_lt_of_le (Set.ncard_lt_ncard hssub U.finite) U.ncard_le
    rcases (forth_iff.1 (hforth U' s hs)) hlt a with ⟨s₁, hs₁, hres₁⟩
    let U₁ := U'.insert a hlt
    have hU₁U : U₁ ≤ U := by
      rw [SubsetsLE.le_iff, SubsetsLE.carrier_insert]
      exact Set.insert_subset haU (SubsetsLE.le_iff.1 h)
    have hdiff_eq : U.carrier \ U₁.carrier = (U.carrier \ U'.carrier) \ {a} := by
      ext x
      by_cases hxa : x = a
      · subst hxa
        simp only [U₁, SubsetsLE.carrier_insert, Set.mem_sdiff, Set.mem_singleton_iff,
          not_true_eq_false, and_false, iff_false, not_and, not_not]
        exact fun _ ↦ Or.inl rfl
      · simp only [U₁, SubsetsLE.carrier_insert, Set.mem_sdiff, Set.mem_singleton_iff, hxa,
          not_false_eq_true, and_true, and_congr_right_iff]
        exact fun _ ↦ ⟨fun h hx ↦ h (Or.inr hx), fun h hx ↦ hx.elim hxa h⟩
    have ha_mem : a ∈ U.carrier \ U'.carrier := ⟨haU, haU'⟩
    have hd₁ : (U.carrier \ U₁.carrier).ncard = d := by
      rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem ha_mem, hd]
      omega
    rcases extend_by_diff_ncard S hforth d hU₁U hd₁ s₁ hs₁ with ⟨t, ht, hrest⟩
    refine ⟨t, ht, ?_⟩
    calc
      t.restrict (SubsetsLE.le_iff.1 h)
          = (t.restrict (SubsetsLE.le_iff.1 hU₁U)).restrict
              (SubsetsLE.le_iff.1 (U'.le_insert a hlt)) := (t.restrict_comp _ _).symm
      _ = s₁.restrict (SubsetsLE.le_iff.1 (U'.le_insert a hlt)) := by rw [hrest]
      _ = s := hres₁

/-- A subpresheaf `𝒮 ⊆ ℋ_k(A, B)` is flasque if and only if every section satisfies `Forth`. -/
theorem isFlasque_iff_forall_forth (S : Subpresheaf (localHomPresheaf L A B k)) :
    S.IsFlasque ↔ ∀ U s, s ∈ S.sections U → Forth S s := by
  rw [Subpresheaf.isFlasque_iff]
  constructor
  · intro hflasque U s hs
    let s' : PartialHom L A B U.carrier := s
    change Forth S s'
    rw [forth_iff]
    intro hU a
    rcases hflasque (U.le_insert a hU) ⟨s', hs⟩ with ⟨⟨t, ht⟩, hres⟩
    let t' : PartialHom L A B (U.insert a hU).carrier := t
    have hval : (S.restrictMap (U.le_insert a hU) ⟨t', ht⟩).1 = s' := congrArg Subtype.val hres
    rw [Subpresheaf.restrictMap_coe] at hval
    exact ⟨t', ht, hval⟩
  · intro hforth U' U h ⟨s, hs⟩
    rcases extend_by_diff_ncard S hforth (U.carrier \ U'.carrier).ncard h rfl s hs with
      ⟨t, ht, hres⟩
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    rw [Subpresheaf.restrictMap_coe, localHomPresheaf_map]
    exact hres

/-- Proposition 3 (Abramsky): bijection between positional winning strategies in the existential
`k`-pebble game from `A` to `B` and non-empty flasque subpresheaves of `ℋ_k(A, B)`. -/
def positionalStrategyEquivFlasqueSubpresheaf :
    PositionalPebbleStrategy L A B k ≃ FlasqueSubpresheaf L A B k where
  toFun P :=
    let S : Subpresheaf (localHomPresheaf L A B k) :=
      { sections := fun U ↦ { s | ⟨U, s⟩ ∈ P.carrier }
        down_closed := fun {U' U} h {s} hs ↦ by
          let s' : PartialHom L A B U.carrier := s
          change ⟨U', s'.restrict (SubsetsLE.le_iff.1 h)⟩ ∈ P.carrier
          exact P.down_closed h hs }
    { toSubpresheaf := S
      nonempty := Subpresheaf.nonempty_iff.2 (let ⟨⟨U, s⟩, hs⟩ := P.nonempty; ⟨U, s, hs⟩)
      flasque := (isFlasque_iff_forall_forth S).2 fun _ _ hs ↦ forth_iff.2 (P.forth hs) }
  invFun F :=
    { carrier := { p | p.2 ∈ F.toSubpresheaf.sections p.1 }
      nonempty := let ⟨U, s, hs⟩ := Subpresheaf.nonempty_iff.1 F.nonempty; ⟨⟨U, s⟩, hs⟩
      down_closed := fun h _ hs ↦ by
        have hres := F.toSubpresheaf.down_closed h hs
        rwa [localHomPresheaf_map] at hres
      forth := fun hs ↦ forth_iff.1
        ((isFlasque_iff_forall_forth F.toSubpresheaf).1 F.flasque _ _ hs) }
  left_inv P := by
    ext ⟨U, s⟩
    rfl
  right_inv F := by
    ext U s
    rfl

/-- Coflasquification `overline{ℋ_k(A, B)}` is a flasque subpresheaf of `ℋ_k(A, B)`. -/
theorem coflasquification_isFlasque : (coflasquification L A B k).IsFlasque :=
  (isFlasque_iff_forall_forth _).2 coflasquification_forall_forth

/-- Coflasquification `overline{ℋ_k(A, B)}` is the largest flasque subpresheaf of `ℋ_k(A, B)`. -/
theorem le_coflasquification_of_isFlasque {S : Subpresheaf (localHomPresheaf L A B k)}
    (hS : S.IsFlasque) : S ≤ coflasquification L A B k :=
  le_coflasquification ((isFlasque_iff_forall_forth S).1 hS)

/-- Section 3.3.1: `A →_k B` holds if and only if the greatest fixpoint `overline{ℋ_k(A, B)}`
is non-empty. -/
theorem kConsistent_iff_coflasquification_nonempty :
    KConsistent L k A B ↔ (coflasquification L A B k).Nonempty := by
  rw [kConsistent_iff]
  constructor
  · rintro ⟨S, hne, hforth⟩
    exact Subpresheaf.nonempty_of_le (le_coflasquification hforth) hne
  · intro hne
    exact ⟨coflasquification L A B k, hne, coflasquification_forall_forth⟩

/-- Soundness of `k`-consistency: `A → B` implies `A →_k B`. -/
theorem kConsistent_of_hom (h : Nonempty (A →[L] B)) : KConsistent L k A B := by
  rcases h with ⟨f⟩
  refine kConsistent_iff.2
    ⟨{ sections := fun U ↦ {PartialHom.ofHom f U.carrier}
       down_closed := fun h _ hs ↦ by
         rcases Set.mem_singleton_iff.1 hs with rfl
         rw [localHomPresheaf_map, PartialHom.restrict_ofHom]
         exact Set.mem_singleton _ },
    Subpresheaf.nonempty_iff.2
      ⟨SubsetsLE.empty, PartialHom.ofHom f SubsetsLE.empty.carrier, Set.mem_singleton _⟩,
    fun U s hs ↦ forth_iff.2 fun hU a ↦ ?_⟩
  rcases Set.mem_singleton_iff.1 hs with rfl
  exact ⟨PartialHom.ofHom f (U.insert a hU).carrier, Set.mem_singleton _,
    PartialHom.restrict_ofHom f _⟩

/-- Monotonicity of `k`-consistency: if `k' ≤ k` and `A →_k B`, then `A →_{k'} B`. -/
theorem kConsistent_mono {k' : ℕ} (hkk : k' ≤ k) (h : KConsistent L k A B) :
    KConsistent L k' A B := by
  rcases kConsistent_iff.1 h with ⟨S, hne, hforth⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  let S' : Subpresheaf (localHomPresheaf L A B k') :=
    { sections := fun U ↦ S.sections (U.castLE hkk)
      down_closed := fun {U' U} h _ hs ↦ by
        have hle : U'.castLE hkk ≤ U.castLE hkk := SubsetsLE.le_iff.2 (SubsetsLE.le_iff.1 h)
        exact S.down_closed hle hs }
  have hbot : (SubsetsLE.empty : SubsetsLE A k').castLE hkk ≤ U₀ := by
    rw [SubsetsLE.le_iff, SubsetsLE.carrier_castLE, SubsetsLE.carrier_empty]
    exact Set.empty_subset _
  refine kConsistent_iff.2 ⟨S', Subpresheaf.nonempty_iff.2
    ⟨SubsetsLE.empty, (localHomPresheaf L A B k).map (homOfLE hbot).op s₀, S.down_closed hbot hs₀⟩,
    fun U s hs ↦ forth_iff.2 fun hU a ↦ ?_⟩
  have hU' : (U.castLE hkk).carrier.ncard < k := lt_of_lt_of_le hU hkk
  rcases forth_iff.1 (hforth (U.castLE hkk) s hs) hU' a with ⟨s', hs', hres⟩
  have hdom : (U.insert a hU).castLE hkk = (U.castLE hkk).insert a hU' := by
    ext x
    simp
  have hle : (U.insert a hU).castLE hkk ≤ (U.castLE hkk).insert a hU' := hdom.le
  have hsub : (U.insert a hU).carrier ⊆ ((U.castLE hkk).insert a hU').carrier :=
    SubsetsLE.le_iff.1 hle
  have hmem : s'.restrict hsub ∈ S.sections ((U.insert a hU).castLE hkk) := S.down_closed hle hs'
  refine ⟨s'.restrict hsub, hmem, ?_⟩
  rw [PartialHom.restrict_comp]
  exact hres

end Proposition3

/-! ### Section 3.3.2: `k`-Weisfeiler–Leman fixpoint and bridge to bijective pebble games -/

section Section332

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

/-- Every section in `wlFixpoint L A B k` satisfies `BijForth`. -/
theorem wlFixpoint_bijForth :
    ∀ U s, s ∈ (wlFixpoint L A B k).sections U → BijForth (wlFixpoint L A B k) s :=
  wlFixpoint_forall_bijForth

/-- Any subpresheaf whose sections satisfy `BijForth` is contained in `wlFixpoint L A B k`. -/
theorem le_wlFixpoint_of_bijForth {S : Subpresheaf (localIsoPresheaf L A B k)}
    (hS : ∀ U s, s ∈ S.sections U → BijForth S s) : S ≤ wlFixpoint L A B k :=
  le_wlFixpoint hS

/-- Section 3.3.2: `A ≡_k B` holds if and only if the greatest fixpoint `overline{overline{ℐ_k}}`
is non-empty. -/
theorem kWLEquiv_iff_wlFixpoint_nonempty :
    KWLEquiv L k A B ↔ (wlFixpoint L A B k).Nonempty := by
  rw [kWLEquiv_iff]
  constructor
  · rintro ⟨S, hne, hbij⟩
    exact Subpresheaf.nonempty_of_le (le_wlFixpoint hbij) hne
  · intro hne
    exact ⟨wlFixpoint L A B k, hne, wlFixpoint_forall_bijForth⟩

/-- Soundness of `k`-Weisfeiler–Leman: `A ≃[L] B` implies `A ≡_k B`. -/
theorem kWLEquiv_of_equiv (h : Nonempty (A ≃[L] B)) : KWLEquiv L k A B := by
  rcases h with ⟨e⟩
  refine kWLEquiv_iff.2
    ⟨{ sections := fun U ↦ {PartialIso.ofEquiv e U.carrier}
       down_closed := fun h _ hs ↦ by
         rcases Set.mem_singleton_iff.1 hs with rfl
         rw [localIsoPresheaf_map, PartialIso.restrict_ofEquiv]
         exact Set.mem_singleton _ },
    Subpresheaf.nonempty_iff.2
      ⟨SubsetsLE.empty, PartialIso.ofEquiv e SubsetsLE.empty.carrier, Set.mem_singleton _⟩,
    fun U s hs ↦ bijForth_iff.2 fun hU ↦ ?_⟩
  rcases Set.mem_singleton_iff.1 hs with rfl
  exact ⟨e.toEquiv, fun a ↦ ⟨PartialIso.ofEquiv e (U.insert a hU).carrier,
    Set.mem_singleton _, PartialIso.restrict_ofEquiv e _, PartialIso.ofEquiv_apply e _ _⟩⟩

/-- Monotonicity of `k`-Weisfeiler–Leman: if `k' ≤ k` and `A ≡_k B`, then `A ≡_{k'} B`. -/
theorem kWLEquiv_mono {k' : ℕ} (hkk : k' ≤ k) (h : KWLEquiv L k A B) :
    KWLEquiv L k' A B := by
  rcases kWLEquiv_iff.1 h with ⟨S, hne, hbij⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  let S' : Subpresheaf (localIsoPresheaf L A B k') :=
    { sections := fun U ↦ S.sections (U.castLE hkk)
      down_closed := fun {U' U} h _ hs ↦ by
        have hle : U'.castLE hkk ≤ U.castLE hkk := SubsetsLE.le_iff.2 (SubsetsLE.le_iff.1 h)
        exact S.down_closed hle hs }
  have hbot : (SubsetsLE.empty : SubsetsLE A k').castLE hkk ≤ U₀ := by
    rw [SubsetsLE.le_iff, SubsetsLE.carrier_castLE, SubsetsLE.carrier_empty]
    exact Set.empty_subset _
  refine kWLEquiv_iff.2 ⟨S', Subpresheaf.nonempty_iff.2
    ⟨SubsetsLE.empty, (localIsoPresheaf L A B k).map (homOfLE hbot).op s₀, S.down_closed hbot hs₀⟩,
    fun U s hs ↦ bijForth_iff.2 fun hU ↦ ?_⟩
  have hU' : (U.castLE hkk).carrier.ncard < k := lt_of_lt_of_le hU hkk
  rcases bijForth_iff.1 (hbij (U.castLE hkk) s hs) hU' with ⟨b, hb⟩
  refine ⟨b, fun a ↦ ?_⟩
  rcases hb a with ⟨s', hs', hres, ha⟩
  have hdom : (U.insert a hU).castLE hkk = (U.castLE hkk).insert a hU' := by
    ext x
    simp
  have hle : (U.insert a hU).castLE hkk ≤ (U.castLE hkk).insert a hU' := hdom.le
  have hsub : (U.insert a hU).carrier ⊆ ((U.castLE hkk).insert a hU').carrier :=
    SubsetsLE.le_iff.1 hle
  have hmem : s'.restrict hsub ∈ S.sections ((U.insert a hU).castLE hkk) := S.down_closed hle hs'
  refine ⟨s'.restrict hsub, hmem, ?_, ?_⟩
  · rw [PartialIso.restrict_comp]
    exact hres
  · rw [PartialIso.restrict_apply]
    exact ha

/-- Image of a placed-pebble set `P ⊆ Fin k` under an assignment `a : Fin k → A` belongs to
`A^{\le k}`. -/
private def pebbleImage (P : Set (Fin k)) (a : Fin k → A) : SubsetsLE A k where
  carrier := a '' P
  finite := (Set.toFinite P).image a
  ncard_le := by
    calc
      (a '' P).ncard ≤ P.ncard := Set.ncard_image_le (Set.toFinite P)
      _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_le_ncard (Set.subset_univ P) Set.finite_univ
      _ = k := by simp

private theorem pebbleImage_erase_ncard_lt (P : Set (Fin k)) (a : Fin k → A) (i : Fin k) :
    (pebbleImage (P \ {i}) a).carrier.ncard < k := by
  have hssub : P \ {i} ⊂ Set.univ := by
    refine Set.ssubset_iff_subset_ne.2 ⟨Set.subset_univ _, fun h ↦ ?_⟩
    have hi : i ∈ P \ {i} := h.symm ▸ Set.mem_univ i
    exact hi.2 rfl
  calc
    (a '' (P \ {i})).ncard ≤ (P \ {i}).ncard := Set.ncard_image_le (Set.toFinite _)
    _ < (Set.univ : Set (Fin k)).ncard := Set.ncard_lt_ncard hssub Set.finite_univ
    _ = k := by simp

/-- Bridge to `CslibFrontier`: if `A ≡_k B`, then Duplicator wins the infinite bijective
`k`-pebble game (`Cslib.Logic.FO.BijPebbleWinsForever`) from `∅`. -/
theorem KWLEquiv.bijPebbleWinsForever (h : KWLEquiv L k A B)
    (a₀ : Fin k → A) (b₀ : Fin k → B) :
    Cslib.Logic.FO.BijPebbleWinsForever L ∅ a₀ b₀ := by
  rcases kWLEquiv_iff.1 h with ⟨S, hne, hbij⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  let I : Set (Fin k) → (Fin k → A) → (Fin k → B) → Prop := fun P a b ↦
    ∃ s : PartialIso L A B (pebbleImage P a).carrier,
      s ∈ S.sections (pebbleImage P a) ∧ ∀ j (hj : j ∈ P), s ⟨a j, ⟨j, hj, rfl⟩⟩ = b j
  have hI : Cslib.Logic.FO.IsBijPebbleBackAndForth L I := by
    refine ⟨?_, ?_⟩
    · rintro P a b ⟨s, _, hsab⟩
      refine ⟨fun i hi j hj ↦ ?_, fun R f hf ↦ ?_⟩
      · rw [← hsab i hi, ← hsab j hj]
        constructor
        · intro hij
          exact congrArg s (Subtype.ext hij)
        · intro hsb
          exact congrArg Subtype.val (s.injective hsb)
      · have hcomp : (b ∘ f) = fun t ↦ s ⟨a (f t), ⟨f t, hf t, rfl⟩⟩ :=
          funext fun t ↦ (hsab (f t) (hf t)).symm
        rw [hcomp]
        exact (s.map_rel_iff R (fun t ↦ ⟨a (f t), ⟨f t, hf t, rfl⟩⟩)).symm
    · rintro P a b ⟨s, hs, hsab⟩ i
      let P' := P \ {i}
      have hsub : pebbleImage P' a ≤ pebbleImage P a :=
        SubsetsLE.le_iff.2 (Set.image_mono Set.sdiff_subset)
      let s' : PartialIso L A B (pebbleImage P' a).carrier := s.restrict (SubsetsLE.le_iff.1 hsub)
      have hs' : s' ∈ S.sections (pebbleImage P' a) := S.down_closed hsub hs
      have hlt : (pebbleImage P' a).carrier.ncard < k := pebbleImage_erase_ncard_lt P a i
      rcases bijForth_iff.1 (hbij (pebbleImage P' a) s' hs') hlt with ⟨f, hf⟩
      refine ⟨f, fun c ↦ ?_⟩
      rcases hf c with ⟨s₁, hs₁, hres₁, hc₁⟩
      have hdom : (pebbleImage (insert i P) (Function.update a i c)) =
          (pebbleImage P' a).insert c hlt := by
        ext x
        simp only [pebbleImage, SubsetsLE.carrier_insert, Set.mem_image, Set.mem_insert_iff, P']
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hji : j = i
          · subst hji
            exact Or.inl (Function.update_self j c a)
          · exact Or.inr ⟨j, ⟨hj.resolve_left hji, hji⟩, (Function.update_of_ne hji c a).symm⟩
        · intro hx
          rcases hx with hx | ⟨j, ⟨hjP, hji⟩, rfl⟩
          · rw [hx]
            exact ⟨i, Or.inl rfl, Function.update_self i c a⟩
          · exact ⟨j, Or.inr hjP, Function.update_of_ne hji c a⟩
      have hle : pebbleImage (insert i P) (Function.update a i c) ≤
          (pebbleImage P' a).insert c hlt := hdom.le
      refine ⟨s₁.restrict (SubsetsLE.le_iff.1 hle), S.down_closed hle hs₁, fun j hj ↦ ?_⟩
      rw [PartialIso.restrict_apply]
      by_cases hji : j = i
      · subst hji
        have harg : (⟨Function.update a j c j,
            SubsetsLE.le_iff.1 hle ⟨j, hj, rfl⟩⟩ :
              ((pebbleImage P' a).insert c hlt).carrier) =
            ⟨c, (pebbleImage P' a).mem_insert_self c hlt⟩ :=
          Subtype.ext (Function.update_self j c a)
        rw [harg, hc₁, Function.update_self]
      · have hjP' : j ∈ P' := ⟨(Set.mem_insert_iff.1 hj).resolve_left hji, hji⟩
        have harg : (⟨Function.update a i c j,
            SubsetsLE.le_iff.1 hle ⟨j, hj, rfl⟩⟩ :
              ((pebbleImage P' a).insert c hlt).carrier) =
            ⟨a j, (pebbleImage P' a).mem_insert_of_mem c hlt ⟨j, hjP', rfl⟩⟩ :=
          Subtype.ext (Function.update_of_ne hji c a)
        rw [harg, Function.update_of_ne hji]
        have hr := congrFun (congrArg DFunLike.coe hres₁) ⟨a j, ⟨j, hjP', rfl⟩⟩
        rw [PartialIso.restrict_apply] at hr
        have hs'j : s' ⟨a j, ⟨j, hjP', rfl⟩⟩ = s ⟨a j, ⟨j, hjP'.1, rfl⟩⟩ :=
          PartialIso.restrict_apply _ s _
        exact hr.trans (hs'j.trans (hsab j hjP'.1))
  have hle : pebbleImage ∅ a₀ ≤ U₀ := SubsetsLE.le_iff.2 (by simp [pebbleImage])
  refine hI.bijPebbleWinsForever
    ⟨s₀.restrict (SubsetsLE.le_iff.1 hle), S.down_closed hle hs₀, fun _ hj ↦ hj.elim⟩

/-- Consequence of `KWLEquiv.bijPebbleWinsForever`: if `A ≡_k B`, then `A` and `B` satisfy the
exact same `C^k` counting sentences (`Cslib.Logic.FO.FiniteVariable.CountingFormula L k`). -/
theorem KWLEquiv.realize_countingFormula_iff (h : KWLEquiv L k A B)
    {φ : Cslib.Logic.FO.FiniteVariable.CountingFormula L k} (hφ : φ.freeVars = ∅)
    (a₀ : Fin k → A) (b₀ : Fin k → B) :
    φ.Realize a₀ ↔ φ.Realize b₀ :=
  (h.bijPebbleWinsForever a₀ b₀).realize_iff (by simp [hφ])

end Section332

attribute [nolint defsWithUnderscore]
  homEquivGlobalSection unaryRelLanguage PositionalPebbleStrategy.carrier
  FlasqueSubpresheaf.toSubpresheaf positionalStrategyEquivFlasqueSubpresheaf

end Papers.lipics_mfcs_2022_75
