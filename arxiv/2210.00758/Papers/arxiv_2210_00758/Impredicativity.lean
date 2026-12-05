module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sterling, "Reflections on
   existential types", arXiv:2210.00758, https://arxiv.org/abs/2210.00758. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00758.ReflectiveSubuniverse
import Mathlib.Logic.Equiv.Basic

/-!
# Small Reflective Subuniverses and Impredicativity

This module formalizes Section 3.2 (`sec:main`), the Appendix (`lem:warmup:main`), and
Reynolds's set-theoretic obstruction (Section 4.1, `main.tex:1446-1452`) of Jonathan Sterling's
*"Reflections on existential types"* (`arXiv:2210.00758`):

- `HasUniversalTypes` (`def:universal-types`, `main.tex:1378-1383`): closure of a nested universe
  `U ∈ V` under `V`-indexed dependent products.
- `WildReflection`, `IsNatural`, `ActualReflection`, and `reflects_of_fun_closed`
  (`lem:warmup:main`, `main.tex:1724-1786`): the Awodey–Frey–Speight impredicative construction
  of reflections via natural families of polymorphically typed continuations.
- `hasUniversalTypes_of_isReflective` and `hasUniversalTypes_iff_isReflective_of_closedUnderSigma`
  (`lem:universal-vs-reflective`, `main.tex:1414-1420`, `1788-1790`): equivalence between universal
  types and reflectivity for a small subuniverse `U ∈ V`, `U ⊆ V`.
- `reynolds_subsingleton` (`main.tex:1446-1452`) and `hasUniversalTypes_iff_isReflective`:
  in the classical category of sets (`Type u`), any small nested subuniverse `U ∈ V, U ⊆ V` with
  universal types consists solely of propositions, yielding the literal equivalence
  `HasUniversalTypes U.toUniverse V ↔ U.IsReflective` without additional `Σ`-closure hypotheses.
  Non-degenerate (non-subsingleton) models live in the realizability universes of
  `Realizability.lean` and `SyntheticDomainTheory.lean`.
-/

public section

namespace Papers.arxiv_2210_00758

universe u v w

/-! ## Section 3.2: Closure Conditions and Universal Types -/

/-- A universe `V` is closed under dependent products (`main.tex:1374-1375`). -/
public def Universe.ClosedUnderPi (V : Universe.{u, v}) : Prop :=
  ∀ (A : V.Carrier) (B : V.El A → V.Carrier),
    Nonempty (ClosedUnder V ((x : V.El A) → V.El (B x)))

/-- A universe `U` is closed under dependent sums (`main.tex:1718`). -/
public def Universe.ClosedUnderSigma (U : Universe.{u, v}) : Prop :=
  ∀ (A : U.Carrier) (B : U.El A → U.Carrier),
    Nonempty (ClosedUnder U (Σ x : U.El A, U.El (B x)))

/-- A universe `U` is closed under function types (`main.tex:1718`). -/
public def Universe.ClosedUnderArrow (U : Universe.{u, v}) : Prop :=
  ∀ (A B : U.Carrier), Nonempty (ClosedUnder U (U.El A → U.El B))

/-- A universe `U` is closed under identification types (`main.tex:1417`, `1718`). -/
public def Universe.ClosedUnderEq (U : Universe.{u, v}) : Prop :=
  ∀ (A : U.Carrier) (a b : U.El A), Nonempty (ClosedUnder U (PLift (a = b)))

/-- The nested universe `U ∈ V` has *universal types* when for all `A : V` and `B : A → U`,
the dependent product `Π x : A, B x` lies in `U` (`def:universal-types`, `main.tex:1378-1383`). -/
public def HasUniversalTypes (U : Universe.{u, v}) (V : Universe.{u, w}) : Prop :=
  ∀ (A : V.Carrier) (B : V.El A → U.Carrier),
    Nonempty (ClosedUnder U ((x : V.El A) → U.El (B x)))

/-- Helper: if `U` has universal types over `V` and `T` is closed in `V`, then any `T`-indexed
product of `U`-types is closed in `U`. -/
private theorem closedUnder_pi_of_closedUnder {U : Universe.{u, v}} {V : Universe.{u, w}}
    (hUniv : HasUniversalTypes U V) {T : Type*} (hT : ClosedUnder V T) (B : T → U.Carrier) :
    Nonempty (ClosedUnder U ((t : T) → U.El (B t))) := by
  obtain ⟨c⟩ := hUniv hT.code (fun x ↦ B (hT.equiv x))
  exact ⟨c.ofEquiv (Equiv.piCongrLeft (fun t ↦ U.El (B t)) hT.equiv)⟩

/-! ## Appendix: Awodey–Frey–Speight Reflection (`lem:warmup:main`) -/

/-- The "wild" reflection `Ã := Π C : U, (A → C) → C` of a type `A` in `U`
(`main.tex:1736-1739`). -/
public abbrev WildReflection (U : Universe.{u, v}) (A : Type u) : Type (max u v) :=
  (C : U.Carrier) → (A → U.El C) → U.El C

/-- Naturality condition `isNatural u` for an element `u : Ã` of the wild reflection
(`main.tex:1746-1753`). -/
public def IsNatural (U : Universe.{u, v}) (A : Type u) (u : WildReflection U A) : Prop :=
  ∀ (C D : U.Carrier) (f : U.El C → U.El D) (h : A → U.El C),
    u D (f ∘ h) = f (u C h)

/-- The actual impredicative reflection `A|_U := { u : Ã // isNatural u }`
(`main.tex:1757-1760`). -/
@[ext]
public structure ActualReflection (U : Universe.{u, v}) (A : Type u) : Type (max u v) where
  /-- The underlying continuation family in the wild reflection `Ã`. -/
  run : WildReflection U A
  /-- Naturality of `run` across all functions between `U`-types. -/
  natural : IsNatural U A run

/-- The unit `η_A : A → ActualReflection U A` sending `a` to `λ C k. k a`
(`main.tex:1762-1764`). -/
public def actualReflectionUnit (U : Universe.{u, v}) (A : Type u) :
    A → ActualReflection U A :=
  fun a ↦ ⟨fun _ k ↦ k a, fun _ _ _ _ ↦ rfl⟩

/-- The extension `f^♯ u := u B f` of `f : A → B` along `actualReflectionUnit`
(`main.tex:1768-1773`). -/
public def actualReflectionExtend {U : Universe.{u, v}} {A : Type u}
    (B : U.Carrier) (f : A → U.El B) : ActualReflection U A → U.El B :=
  fun u ↦ u.run B f

/-- `actualReflectionExtend B f (actualReflectionUnit U A a) = f a` (`main.tex:1770-1773`). -/
@[simp]
public theorem actualReflectionExtend_unit {U : Universe.{u, v}} {A : Type u}
    (B : U.Carrier) (f : A → U.El B) (a : A) :
    actualReflectionExtend B f (actualReflectionUnit U A a) = f a := by
  rfl

/-- Core universal property of `ActualReflection U A`: once `ActualReflection U A` is closed in
`U`, precomposition with `η_A` is an equivalence for every `B : U` (`main.tex:1765-1785`). -/
public def actualReflection_toReflection {U : Universe.{u, v}} {A : Type u}
    (hAct : ClosedUnder U (ActualReflection U A)) : Reflection U A where
  code := hAct.code
  unit := fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a)
  isEquiv_precomp B := fun f ↦
    let fSharp : U.El hAct.code → U.El B := fun x ↦ actualReflectionExtend B f (hAct.equiv x)
    have hfSharp : precomp (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a)) (U.El B)
        fSharp = f := by
      funext a
      simp only [precomp_apply, fSharp, Equiv.apply_symm_apply]
      rfl
    { center := ⟨fSharp, hfSharp⟩
      contr := fun ⟨h, hp⟩ ↦ by
        ext x
        have hcomp : h ∘ (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a)) = f :=
          (precomp_eq_comp _ _ h).symm.trans hp
        let u : ActualReflection U A := hAct.equiv x
        have hx : x = hAct.equiv.symm u := (hAct.equiv.symm_apply_apply x).symm
        -- Step 1: By naturality of `u` applied to `h : El hAct.code → El B`,
        -- `u.run B f = h (u.run hAct.code η)`.
        have hnat1 : u.run B f =
            h (u.run hAct.code (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a))) := by
          rw [← hcomp]
          exact u.natural hAct.code B h (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a))
        -- Step 2: By naturality of `u` applied to evaluation at `(C, k)`,
        -- `hAct.equiv (u.run hAct.code η) = u`.
        have hnat2 : hAct.equiv (u.run hAct.code
            (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a))) = u := by
          ext C k
          let ev : U.El hAct.code → U.El C := fun y ↦ (hAct.equiv y).run C k
          have hev : ev ∘ (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a)) = k := by
            funext a
            simp only [Function.comp_apply, ev, Equiv.apply_symm_apply, actualReflectionUnit]
          have hStep := u.natural hAct.code C ev
            (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a))
          rw [hev] at hStep
          exact hStep.symm
        have hnat2' : u.run hAct.code
            (fun a ↦ hAct.equiv.symm (actualReflectionUnit U A a)) = x := by
          apply hAct.equiv.injective
          exact hnat2
        change u.run B f = h x
        rw [hnat1, hnat2'] }

/-- **Appendix Lemma (`lem:warmup:main`, `main.tex:1724-1786`)**:
Let `U` be a universe closed under dependent sums, function types, and identification types, with
`U ∈ V`, every `U`-type belonging to `V`, and `U ∈ V` closed under universal types. Then any
type `A` such that `A → C` lies in `U` for all `C : U` is reflected by `U`. -/
public theorem reflects_of_fun_closed {U : Universe.{u, v}} {V : Universe.{u, w}}
    (hUV : ClosedUnder V U.Carrier)
    (hSub : ∀ C : U.Carrier, Nonempty (ClosedUnder V (U.El C)))
    (hUniv : HasUniversalTypes U V)
    (hSig : U.ClosedUnderSigma)
    (hArr : U.ClosedUnderArrow)
    (hEq : U.ClosedUnderEq)
    (A : Type u)
    (hA : ∀ C : U.Carrier, Nonempty (ClosedUnder U (A → U.El C))) :
    Reflects U A := by
  classical
  -- Step 1: `Ã = Π C : U, (A → C) → C` lies in `U`.
  have hInner : ∀ C : U.Carrier, Nonempty (ClosedUnder U ((A → U.El C) → U.El C)) := by
    intro C
    obtain ⟨cAC⟩ := hA C
    obtain ⟨cEnd⟩ := hArr cAC.code C
    refine ⟨cEnd.ofEquiv ?_⟩
    exact Equiv.arrowCongr cAC.equiv (Equiv.refl _)
  let inner : (C : U.Carrier) → ClosedUnder U ((A → U.El C) → U.El C) :=
    fun C ↦ Classical.choice (hInner C)
  have hWild : Nonempty (ClosedUnder U (WildReflection U A)) := by
    obtain ⟨cW⟩ := closedUnder_pi_of_closedUnder hUniv hUV (fun C ↦ (inner C).code)
    refine ⟨cW.ofEquiv ?_⟩
    exact Equiv.piCongrRight fun C ↦ (inner C).equiv
  obtain ⟨cWild⟩ := hWild
  -- Step 2: For each `u : Ã`, `PLift (IsNatural U A u)` lies in `U`.
  have hNatClosed : ∀ u : WildReflection U A,
      Nonempty (ClosedUnder U (PLift (IsNatural U A u))) := by
    intro u
    have h4 : ∀ (C D : U.Carrier) (f : U.El C → U.El D),
        Nonempty (ClosedUnder U ((h : A → U.El C) → PLift (u D (f ∘ h) = f (u C h)))) := by
      intro C D f
      obtain ⟨cAC⟩ := hA C
      obtain ⟨cACV⟩ := hSub cAC.code
      let cACV' : ClosedUnder V (A → U.El C) := cACV.ofEquiv cAC.equiv
      let eqF : (h : A → U.El C) → ClosedUnder U (PLift (u D (f ∘ h) = f (u C h))) :=
        fun h ↦ Classical.choice (hEq D (u D (f ∘ h)) (f (u C h)))
      obtain ⟨cP⟩ := closedUnder_pi_of_closedUnder hUniv cACV' (fun h ↦ (eqF h).code)
      exact ⟨cP.ofEquiv (Equiv.piCongrRight fun h ↦ (eqF h).equiv)⟩
    have h3 : ∀ (C D : U.Carrier),
        Nonempty (ClosedUnder U ((f : U.El C → U.El D) → (h : A → U.El C) →
          PLift (u D (f ∘ h) = f (u C h)))) := by
      intro C D
      obtain ⟨cCD⟩ := hArr C D
      obtain ⟨cCDV⟩ := hSub cCD.code
      let cCDV' : ClosedUnder V (U.El C → U.El D) := cCDV.ofEquiv cCD.equiv
      let pF := fun f ↦ Classical.choice (h4 C D f)
      obtain ⟨cP⟩ := closedUnder_pi_of_closedUnder hUniv cCDV' (fun f ↦ (pF f).code)
      exact ⟨cP.ofEquiv (Equiv.piCongrRight fun f ↦ (pF f).equiv)⟩
    have h2 : ∀ C : U.Carrier,
        Nonempty (ClosedUnder U ((D : U.Carrier) → (f : U.El C → U.El D) → (h : A → U.El C) →
          PLift (u D (f ∘ h) = f (u C h)))) := by
      intro C
      let pF := fun D ↦ Classical.choice (h3 C D)
      obtain ⟨cP⟩ := closedUnder_pi_of_closedUnder hUniv hUV (fun D ↦ (pF D).code)
      exact ⟨cP.ofEquiv (Equiv.piCongrRight fun D ↦ (pF D).equiv)⟩
    let pF := fun C ↦ Classical.choice (h2 C)
    obtain ⟨cP⟩ := closedUnder_pi_of_closedUnder hUniv hUV (fun C ↦ (pF C).code)
    refine ⟨(cP.ofEquiv (Equiv.piCongrRight fun C ↦ (pF C).equiv)).ofEquiv ?_⟩
    exact
      { toFun := fun g ↦ ⟨fun C D f h ↦ (g C D f h).down⟩
        invFun := fun p C D f h ↦ ⟨p.down C D f h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  -- Step 3: `ActualReflection U A ≃ Σ u : Ã, PLift (IsNatural U A u)` lies in `U` by `Σ`-closure.
  let natF : (x : U.El cWild.code) → ClosedUnder U (PLift (IsNatural U A (cWild.equiv x))) :=
    fun x ↦ Classical.choice (hNatClosed (cWild.equiv x))
  obtain ⟨cAct⟩ := hSig cWild.code (fun x ↦ (natF x).code)
  let eAct : (Σ x : U.El cWild.code, U.El (natF x).code) ≃ ActualReflection U A :=
    { toFun := fun ⟨x, p⟩ ↦ ⟨cWild.equiv x, ((natF x).equiv p).down⟩
      invFun := fun u ↦ ⟨cWild.equiv.symm u.run,
        (natF (cWild.equiv.symm u.run)).equiv.symm ⟨by
          have hrun : cWild.equiv (cWild.equiv.symm u.run) = u.run :=
            cWild.equiv.apply_symm_apply u.run
          rw [hrun]
          exact u.natural⟩⟩
      left_inv := fun ⟨x, p⟩ ↦ by
        refine Sigma.ext (cWild.equiv.symm_apply_apply x) ?_
        have hSub' : ∀ y, Subsingleton (U.El (natF y).code) := fun y ↦ (natF y).equiv.subsingleton
        exact Subsingleton.helim (congrArg (fun y ↦ U.El (natF y).code)
          (cWild.equiv.symm_apply_apply x)) _ p
      right_inv := fun u ↦ by
        ext C k
        simp }
  exact (actualReflection_toReflection (cAct.ofEquiv eAct)).reflects

/-! ## Section 3.2: Universal Types vs. Reflectivity (`lem:universal-vs-reflective`) -/

/-- Reverse direction of `lem:universal-vs-reflective` (`main.tex:1414-1420`):
if `V` is closed under dependent products and `U ⊆ V` is reflective in `V`, then `U` has
universal types over `V`. -/
public theorem hasUniversalTypes_of_isReflective {V : Universe.{u, w}}
    (hVPi : V.ClosedUnderPi) {U : Subuniverse V} (hRefl : U.IsReflective) :
    HasUniversalTypes U.toUniverse V := by
  intro A B
  obtain ⟨cPi⟩ := hVPi A (fun x ↦ (B x).1)
  have hMem : U.Mem cPi.code := hRefl.mem_pi (fun x ↦ (B x).2) cPi.equiv
  exact ⟨⟨⟨cPi.code, hMem⟩, cPi.equiv⟩⟩

/-- Constructive Appendix form of `lem:universal-vs-reflective` (`main.tex:1414-1420`,
`1718-1790`): assuming `U ⊆ V` with `U ∈ V`, `V` closed under dependent products, and `U`
closed under dependent sums and identification types, `U ∈ V` has universal types iff `U` is
reflective in `V`. -/
public theorem hasUniversalTypes_iff_isReflective_of_closedUnderSigma {V : Universe.{u, w}}
    (hVPi : V.ClosedUnderPi) {U : Subuniverse V}
    (hUV : ClosedUnder V U.toUniverse.Carrier)
    (hSig : U.toUniverse.ClosedUnderSigma)
    (hEq : U.toUniverse.ClosedUnderEq) :
    HasUniversalTypes U.toUniverse V ↔ U.IsReflective := by
  refine ⟨fun hUniv ↦ (U.isReflective_iff).mpr fun A ↦ ?_, hasUniversalTypes_of_isReflective hVPi⟩
  have hSub : ∀ C : U.toUniverse.Carrier, Nonempty (ClosedUnder V (U.toUniverse.El C)) :=
    fun C ↦ ⟨V.closedUnder_el C.1⟩
  have hArr : U.toUniverse.ClosedUnderArrow := fun C D ↦ hUniv C.1 (fun _ ↦ D)
  exact reflects_of_fun_closed hUV hSub hUniv hSig hArr hEq (V.El A)
    (fun C ↦ hUniv A (fun _ ↦ C))

/-! ## Section 4.1 Prose: Reynolds's Set-Theoretic Obstruction & Literal Lemma -/

/-- **Reynolds's Theorem (1984)** (`main.tex:1446-1452`): in classical set-theoretic types
(`Type u`), any small nested subuniverse `U ⊆ V` (`U ∈ V`) with universal types consists solely
of propositions (subsingletons). -/
public theorem reynolds_subsingleton {V : Universe.{u, w}} {U : Subuniverse V}
    (hUV : ClosedUnder V U.toUniverse.Carrier)
    (hUniv : HasUniversalTypes U.toUniverse V)
    (B₀ : U.toUniverse.Carrier) : IsProp (U.toUniverse.El B₀) := by
  classical
  rw [isProp_iff]
  intro b₀ b₁
  by_contra hne
  let fam : U.toUniverse.Carrier → U.toUniverse.Carrier :=
    fun X ↦ if Nonempty (U.toUniverse.El X) then X else B₀
  have hfamNonempty : ∀ X, Nonempty (U.toUniverse.El (fam X)) := by
    intro X
    by_cases hX : Nonempty (U.toUniverse.El X)
    · simp only [fam, hX, ↓reduceIte]
    · simpa only [fam, hX, ↓reduceIte] using ⟨b₀⟩
  obtain ⟨cP⟩ := closedUnder_pi_of_closedUnder hUniv hUV fam
  let P := U.toUniverse.El cP.code
  obtain ⟨cQ⟩ := hUniv cP.code.1 (fun _ ↦ B₀)
  have hQNonempty : Nonempty (U.toUniverse.El cQ.code) :=
    ⟨cQ.equiv.symm (fun _ ↦ b₀)⟩
  have hfamQ : fam cQ.code = cQ.code := by
    simp only [fam, hQNonempty, ↓reduceIte]
  let evalQ : P → (P → U.toUniverse.El B₀) := fun p ↦
    cQ.equiv (cast (congrArg U.toUniverse.El hfamQ) (cP.equiv p cQ.code))
  have hSurj : Function.Surjective evalQ := by
    intro f
    let g : (X : U.toUniverse.Carrier) → U.toUniverse.El (fam X) := fun X ↦
      if h : X = cQ.code then
        have hEqFam : fam X = cQ.code := by rw [h, hfamQ]
        cast (congrArg U.toUniverse.El hEqFam.symm) (cQ.equiv.symm f)
      else
        Classical.choice (hfamNonempty X)
    refine ⟨cP.equiv.symm g, ?_⟩
    change cQ.equiv (cast (congrArg U.toUniverse.El hfamQ)
      (cP.equiv (cP.equiv.symm g) cQ.code)) = f
    rw [Equiv.apply_symm_apply]
    simp only [g, ↓reduceDIte]
    have hcast :
        cast (congrArg U.toUniverse.El hfamQ)
          (cast (congrArg U.toUniverse.El hfamQ.symm) (cQ.equiv.symm f)) = cQ.equiv.symm f := by
      simp
    rw [hcast]
    exact cQ.equiv.apply_symm_apply f
  let diag : P → U.toUniverse.El B₀ := fun p ↦
    if evalQ p p = b₀ then b₁ else b₀
  obtain ⟨p₀, hp₀⟩ := hSurj diag
  have hAt : evalQ p₀ p₀ = diag p₀ := congrFun hp₀ p₀
  by_cases hEq : evalQ p₀ p₀ = b₀
  · simp only [diag, hEq, ↓reduceIte] at hAt
    exact hne hAt
  · simp only [diag, hEq, ↓reduceIte] at hAt

/-- **Lemma (`lem:universal-vs-reflective`, `main.tex:1414-1420`)** in `Type u`:
for a universe `V` closed under dependent products and a small replete subuniverse `U ⊆ V`
(`U ∈ V`), `U` has universal types iff `U` is reflective in `V`. -/
public theorem hasUniversalTypes_iff_isReflective {V : Universe.{u, w}}
    (hVPi : V.ClosedUnderPi) {U : Subuniverse V}
    (hUV : ClosedUnder V U.toUniverse.Carrier) :
    HasUniversalTypes U.toUniverse V ↔ U.IsReflective := by
  classical
  refine ⟨fun hUniv ↦ (U.isReflective_iff).mpr ?_, hasUniversalTypes_of_isReflective hVPi⟩
  have hProp : ∀ B : U.toUniverse.Carrier, IsProp (U.toUniverse.El B) :=
    reynolds_subsingleton hUV hUniv
  -- Step 1: `PUnit` is closed in `U`.
  have hUnit : Nonempty (ClosedUnder U.toUniverse PUnit.{u + 1}) := by
    by_cases hNonemptyU : Nonempty U.toUniverse.Carrier
    · obtain ⟨A₀⟩ := hNonemptyU
      by_cases hA₀ : Nonempty (U.toUniverse.El A₀)
      · obtain ⟨a₀⟩ := hA₀
        exact ⟨⟨A₀, Equiv.mk (fun _ ↦ PUnit.unit) (fun _ ↦ a₀)
          (fun x ↦ (hProp A₀).elim a₀ x) (fun _ ↦ rfl)⟩⟩
      · have hEmp : IsEmpty (U.toUniverse.El A₀) := ⟨fun x ↦ hA₀ ⟨x⟩⟩
        obtain ⟨c⟩ := hUniv A₀.1 (fun _ ↦ A₀)
        exact ⟨c.ofEquiv (Equiv.mk (fun _ ↦ PUnit.unit)
          (fun _ x ↦ (hEmp.false x).elim)
          (fun f ↦ funext fun x ↦ (hEmp.false x).elim) (fun _ ↦ rfl))⟩
    · obtain ⟨c⟩ := closedUnder_pi_of_closedUnder hUniv hUV (fun X ↦ X)
      exact (hNonemptyU ⟨c.code⟩).elim
  obtain ⟨cUnit⟩ := hUnit
  -- Step 2: Reflect every `A : V` using `cUnit` (if `A` is nonempty or `U` has no empty type)
  -- or an empty code in `U` (if `A` is empty and `U` has an empty type).
  intro A
  by_cases hA : Nonempty (V.El A)
  · refine Reflection.reflects ⟨cUnit.code, fun _ ↦ cUnit.equiv.symm PUnit.unit, fun B ↦ ?_⟩
    by_cases hB : Nonempty (U.toUniverse.El B)
    · let b₀ := Classical.choice hB
      exact isEquiv_of_inverse (fun _ _ ↦ b₀)
        (fun f ↦ funext fun x ↦ (hProp B).elim _ _)
        (fun g ↦ funext fun a ↦ (hProp B).elim _ _)
    · let a₀ := Classical.choice hA
      exact isEquiv_of_inverse (fun g _ ↦ g a₀)
        (fun f ↦ funext fun x ↦ (hB ⟨f x⟩).elim)
        (fun g ↦ funext fun a ↦ (hB ⟨g a⟩).elim)
  · by_cases hEmp : ∃ E : U.toUniverse.Carrier, IsEmpty (U.toUniverse.El E)
    · obtain ⟨E, hE⟩ := hEmp
      refine Reflection.reflects ⟨E, fun a ↦ (hA ⟨a⟩).elim, fun B ↦ ?_⟩
      exact isEquiv_of_inverse (fun _ x ↦ (hE.false x).elim)
        (fun f ↦ funext fun x ↦ (hE.false x).elim)
        (fun g ↦ funext fun a ↦ (hA ⟨a⟩).elim)
    · refine Reflection.reflects ⟨cUnit.code, fun _ ↦ cUnit.equiv.symm PUnit.unit, fun B ↦ ?_⟩
      have hB : Nonempty (U.toUniverse.El B) := by
        by_contra hne
        exact hEmp ⟨B, ⟨fun x ↦ hne ⟨x⟩⟩⟩
      let b₀ := Classical.choice hB
      exact isEquiv_of_inverse (fun _ _ ↦ b₀)
        (fun f ↦ funext fun x ↦ (hProp B).elim _ _)
        (fun g ↦ funext fun a ↦ (hProp B).elim _ _)

/-! ## Non-Vacuity Witness for the Type-Theoretic Metalanguage -/

/-- The universe of `Type 0` types, closed under dependent products. -/
@[expose]
public def typeUniverse : Universe.{0, 1} where
  Carrier := Type 0
  El A := A

/-- The subuniverse of propositions (`Subsingleton A`) inside `typeUniverse`. -/
@[expose]
public def propSubuniverse : Subuniverse typeUniverse where
  Mem A := IsProp A
  replete e hB := isProp_iff.mpr fun x y ↦ e.injective (hB.elim (e x) (e y))

/-- Joint non-vacuity witness for Sections 2–3: `propSubuniverse ⊆ typeUniverse` is a small
reflective subuniverse, closed under dependent sums, identification types, and universal types. -/
public theorem propSubuniverse_isReflective_and_hasUniversalTypes :
    typeUniverse.ClosedUnderPi ∧
    propSubuniverse.toUniverse.ClosedUnderSigma ∧
    propSubuniverse.toUniverse.ClosedUnderEq ∧
    HasUniversalTypes propSubuniverse.toUniverse typeUniverse ∧
    propSubuniverse.IsReflective := by
  have hVPi : typeUniverse.ClosedUnderPi :=
    fun A B ↦ ⟨⟨(x : A) → B x, Equiv.refl _⟩⟩
  have hSig : propSubuniverse.toUniverse.ClosedUnderSigma := by
    intro A B
    have hMem : propSubuniverse.Mem (Σ x : A.1, (B x).1) :=
      isProp_iff.mpr fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
        have hx : x₁ = x₂ := A.2.elim x₁ x₂
        subst hx
        exact congrArg (Sigma.mk x₁) ((B x₁).2.elim y₁ y₂)
    exact ⟨⟨⟨Σ x : A.1, (B x).1, hMem⟩, Equiv.refl _⟩⟩
  have hEq : propSubuniverse.toUniverse.ClosedUnderEq := fun A a b ↦
    ⟨⟨⟨PLift (a = b), isProp_iff.mpr fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩, Equiv.refl _⟩⟩
  have hUniv : HasUniversalTypes propSubuniverse.toUniverse typeUniverse := by
    intro A B
    have hMem : propSubuniverse.Mem ((x : A) → (B x).1) := isProp_iff.mpr fun f g ↦
      funext fun x ↦ (B x).2.elim (f x) (g x)
    exact ⟨⟨⟨(x : A) → (B x).1, hMem⟩, Equiv.refl _⟩⟩
  have hRefl : propSubuniverse.IsReflective := (propSubuniverse.isReflective_iff).mpr fun A ↦ by
    let code : propSubuniverse.toUniverse.Carrier :=
      ⟨PLift (Nonempty A), isProp_iff.mpr fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
    refine Reflection.reflects ⟨code, fun a ↦ ⟨⟨a⟩⟩, fun B ↦ ?_⟩
    exact isEquiv_of_inverse
      (fun g h ↦ g (Classical.choice h.down))
      (fun f ↦ funext fun x ↦ B.2.elim _ _)
      (fun g ↦ funext fun a ↦ B.2.elim _ _)
  exact ⟨hVPi, hSig, hEq, hUniv, hRefl⟩

end Papers.arxiv_2210_00758
