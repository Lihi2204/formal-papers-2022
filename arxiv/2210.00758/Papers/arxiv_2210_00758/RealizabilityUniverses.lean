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

public import CslibFrontier.Languages.CombinatoryLogic.KleeneFirstModel
public import Papers.arxiv_2210_00758.Realizability

/-!
# Realizability Universes and First-Class Modules (Section 4.1)

This module formalizes the universe constructions, internal Awodey–Frey–Speight reflection
theorem, and realizability model of first-class modules from Section 4.1 (`sec:in-realizability`,
`main.tex:1526-1568`) of Jonathan Sterling's *"Reflections on existential types"*
(`arXiv:2210.00758`):

- Small internal universes `AsmUniverse P` in `Assembly.{u, u} P`.
- Construction `con:universe-of-assemblies` (`universeOfAssemblies P`, `V`) and the universe of
  PERs (`universeOfPERs P`, `U`) (`main.tex:1526-1543`).
- Internal Awodey–Frey–Speight reflection (`asm_reflects_of_universal_and_equalizer`) and
  equivalence between universal types and reflectivity (`asm_hasUniversalTypes_iff_isReflective`).
- Fact 4.1 (`universeOfPERs_mem_assemblies`, `universeOfPERs_sub_assemblies`,
  `universeOfPERs_hasUniversalTypes`, `main.tex:1546-1552`) and Corollary
  `cor:realizability-modules` (`universeOfPERs_isReflective`, `main.tex:1554-1560`).
- Derived internal existential and universal types (`asmExType`, `asmPack`, `asmUnpack`,
  `asmAllType`, `asmTlam`, `asmTapp`) and a non-degenerate witness on Kleene's first model
  `Cslib.PartialCombinatoryAlgebra.kleeneOne`.
-/

public section

namespace Papers.arxiv_2210_00758

open Cslib Cslib.PartialCombinatoryAlgebra

universe u

section RealizabilityUniverses

variable {A : Type u} (P : PartialCombinatoryAlgebra A)

/-! ## Internal Universes and Constructions (`main.tex:1526-1543`) -/

/-- A small internal universe in `Assembly.{u, u} P`: a small assembly of codes `code` together
with a decoding family `el` into small assemblies (`def:universe`, `main.tex:1244-1250`). -/
public structure AsmUniverse : Type (u + 1) where
  /-- The small assembly of codes (so `U ∈ V` automatically). -/
  code : Assembly.{u, u} P
  /-- The decoding family `El_U`. -/
  el : code.Carrier → Assembly.{u, u} P

/-- **Construction (`con:universe-of-assemblies`, `main.tex:1526-1534`)**:
the large assembly `V` of `Type u`-small assemblies, with `Γ V = Assembly.{u, u} P` and
`E_V X = A` (codiscrete). -/
public abbrev universeOfAssemblies : Assembly.{u, u + 1} P where
  Carrier := Assembly.{u, u} P
  realizes _ _ := True
  realizes_nonempty _ := ⟨P.k, trivial⟩

/-- **Construction (Universe of partial equivalence relations, `main.tex:1536-1543`)**:
the small assembly `U` of all PERs on `P`, with `Γ U = PER P`, `E_U R = A`, and `El_U R = M_R`. -/
public abbrev universeOfPERs : AsmUniverse P where
  code :=
    { Carrier := PER P
      realizes := fun _ _ ↦ True
      realizes_nonempty := fun _ ↦ ⟨P.k, trivial⟩ }
  el R := modestSet R

/-- Internal closure of a small assembly universe `U` under a small assembly `X`. -/
public structure AsmClosedUnder {P : PartialCombinatoryAlgebra A}
    (U : AsmUniverse P) (X : Assembly.{u, u} P) : Type (u + 1) where
  /-- Code in `U` representing `X`. -/
  code : U.code.Carrier
  /-- Assembly isomorphism `El_U code ≅ X`. -/
  iso : AsmIso (U.el code) X

/-- Internal universal types for `U` over `V = Assembly.{u, u} P` (`def:universal-types`,
`main.tex:1378-1383`). -/
public abbrev AsmHasUniversalTypes {P : PartialCombinatoryAlgebra A} (U : AsmUniverse P) : Prop :=
  ∀ (X : Assembly.{u, u} P) (B : AsmHom X U.code),
    Nonempty (AsmClosedUnder U (asmPi X (fun x ↦ U.el (B x))))

/-- Internal closure of `U` under equalizers of parallel morphisms between `U`-types. -/
public abbrev AsmClosedUnderEqualizers {P : PartialCombinatoryAlgebra A}
    (U : AsmUniverse P) : Prop :=
  ∀ (c₁ c₂ : U.code.Carrier) (f g : AsmHom (U.el c₁) (U.el c₂)),
    Nonempty (AsmClosedUnder U (asmEqualizer f g))

/-- Internal reflection of an assembly `X` in `U` (`def:reflection`, `main.tex:1271-1287`):
a code `code : U.code`, unit morphism `unit : X ⟶ El_U code`, and an internally tracked family
of recursion operators `Π c : U, (X → El_U c) → (El_U code → El_U c)` inverse to precomposition
along `unit`. -/
public structure AsmReflection {P : PartialCombinatoryAlgebra A}
    (U : AsmUniverse P) (X : Assembly.{u, u} P) : Type (u + 1) where
  /-- The reflection code `X|_U : U`. -/
  code : U.code.Carrier
  /-- The unit morphism `η_X : X ⟶ El_U (X|_U)`. -/
  unit : AsmHom X (U.el code)
  /-- Uniformly tracked family of recursion operators `Π c : U, (X → c) → (X|_U → c)`. -/
  recSec : AsmSection U.code
    (fun c ↦ asmArrow (asmArrow X (U.el c)) (asmArrow (U.el code) (U.el c)))
  /-- Computation law (`β`): `recSec c f ∘ unit = f`. -/
  precomp_recHom : ∀ (c : U.code.Carrier) (f : AsmHom X (U.el c)),
    asmPrecomp unit (recSec.toFun c |>.toFun f) = f
  /-- Extensionality law (`η`): `recSec c (g ∘ unit) = g`. -/
  recHom_precomp : ∀ (c : U.code.Carrier) (g : AsmHom (U.el code) (U.el c)),
    (recSec.toFun c).toFun (asmPrecomp unit g) = g

/-- Pointwise recursion operator `(X → El c) ⟶ (X|_U → El c)` of an `AsmReflection`. -/
public def AsmReflection.recHom {P : PartialCombinatoryAlgebra A}
    {U : AsmUniverse P} {X : Assembly.{u, u} P} (r : AsmReflection U X) (c : U.code.Carrier) :
    AsmHom (asmArrow X (U.el c)) (asmArrow (U.el r.code) (U.el c)) :=
  r.recSec.toFun c

/-- Applying `r.recHom c` after `asmPrecomp r.unit` recovers `g`. -/
@[simp]
public theorem AsmReflection.recHom_apply_precomp {P : PartialCombinatoryAlgebra A}
    {U : AsmUniverse P} {X : Assembly.{u, u} P} (r : AsmReflection U X) (c : U.code.Carrier)
    (g : AsmHom (U.el r.code) (U.el c)) :
    r.recHom c (asmPrecomp r.unit g) = g :=
  r.recHom_precomp c g

/-- Precomposing `r.recHom c f` with `r.unit` recovers `f`. -/
@[simp]
public theorem AsmReflection.precomp_apply_recHom {P : PartialCombinatoryAlgebra A}
    {U : AsmUniverse P} {X : Assembly.{u, u} P} (r : AsmReflection U X) (c : U.code.Carrier)
    (f : AsmHom X (U.el c)) :
    asmPrecomp r.unit (r.recHom c f) = f :=
  r.precomp_recHom c f

/-- Extract the assembly isomorphism `(X|_U → B) ≅ (X → B)` from an `AsmReflection`. -/
public noncomputable def AsmReflection.precompIso {P : PartialCombinatoryAlgebra A}
    {U : AsmUniverse P} {X : Assembly.{u, u} P} (r : AsmReflection U X) (c : U.code.Carrier) :
    AsmIso (asmArrow (U.el r.code) (U.el c)) (asmArrow X (U.el c)) where
  hom := asmPrecomp r.unit
  inv := r.recHom c
  hom_inv_id := r.recHom_precomp c
  inv_hom_id := r.precomp_recHom c

/-- `U` internally reflects `X`. -/
public abbrev AsmReflects {P : PartialCombinatoryAlgebra A}
    (U : AsmUniverse P) (X : Assembly.{u, u} P) : Prop :=
  Nonempty (AsmReflection U X)

/-- `U` is a small reflective subuniverse of `V = Assembly.{u, u} P`
(`def:reflective-subuniverse`, `main.tex:1318-1323`). -/
public abbrev AsmIsReflective {P : PartialCombinatoryAlgebra A} (U : AsmUniverse P) : Prop :=
  ∀ X : Assembly.{u, u} P, AsmReflects U X

/-! ## Internal Awodey–Frey–Speight Reflection Theorem in `Assembly P` -/

/-- **Internal Awodey–Frey–Speight Reflection Theorem in `Assembly P`**:
any small universe `U` in `Assembly P` that has universal types over `V` and is closed under
equalizers is reflective in `V = Assembly.{u, u} P`. -/
public theorem asm_reflects_of_universal_and_equalizer {P : PartialCombinatoryAlgebra A}
    (U : AsmUniverse P)
    (hUniv : AsmHasUniversalTypes U)
    (hEqz : AsmClosedUnderEqualizers U) : AsmIsReflective U := by
  intro X
  -- Step 1: Uncurried wild reflection `WildAsm := Π ⟨c, h⟩ : (Σ c : U, X → c), c` lies in `U`.
  let WildIdx : Assembly.{u, u} P := asmSigma U.code (fun c ↦ asmArrow X (U.el c))
  let proj₁ : AsmHom WildIdx U.code :=
    { toFun := fun p ↦ p.1
      tracked := ⟨PCA.fst P, fun _ _ hp ↦ hp.1⟩ }
  let WildAsm : Assembly.{u, u} P := asmPi WildIdx (fun p ↦ U.el (proj₁ p))
  obtain ⟨cWild⟩ := hUniv WildIdx proj₁
  -- Step 2: Uncurried naturality codomain `NatCod := Π ⟨c, ⟨d, (f, h)⟩⟩, d` lies in `U`.
  let NatIdx : Assembly.{u, u} P :=
    asmSigma U.code fun c ↦
      asmSigma U.code fun d ↦
        asmProd (asmArrow (U.el c) (U.el d)) (asmArrow X (U.el c))
  let proj₂ : AsmHom NatIdx U.code :=
    { toFun := fun q ↦ q.2.1
      tracked := ⟨PCA.comp P (PCA.fst P) (PCA.snd P), fun q r hr ↦ by
        obtain ⟨r₂, hr₂, hq₂⟩ := hr.2
        obtain ⟨d, hd, hqd⟩ := hq₂.1
        refine ⟨d, ?_, hqd⟩
        rw [PCA.app_comp, PCA.ap_eq_of_mem P (Part.mem_some _) hr₂]
        exact hd⟩ }
  let NatCod : Assembly.{u, u} P := asmPi NatIdx (fun q ↦ U.el (proj₂ q))
  obtain ⟨cCod⟩ := hUniv NatIdx proj₂
  -- Step 3: Parallel morphisms `lhs, rhs : WildAsm ⟶ NatCod` encoding naturality.
  let tLhs : Term A 2 :=
    .app (.var 0)
      (.app (.app (.const (PCA.pairComb P))
          (.app (.const (PCA.fst P)) (.app (.const (PCA.snd P)) (.var 1))))
        (.app (.app (.const (PCA.compComb P))
            (.app (.const (PCA.fst P))
              (.app (.const (PCA.snd P)) (.app (.const (PCA.snd P)) (.var 1)))))
          (.app (.const (PCA.snd P))
            (.app (.const (PCA.snd P)) (.app (.const (PCA.snd P)) (.var 1))))))
  have hlhsEval : ∀ (u : AsmSection WildIdx (fun p ↦ U.el (proj₁ p))) (eu : A),
      WildAsm.realizes u eu →
      ∀ (q : NatIdx.Carrier) (r : A), NatIdx.realizes q r →
        ∃ res : A, res ∈ P.app (PCA.lam₂App P tLhs eu) r ∧
          (U.el q.2.1).realizes (u.toFun ⟨q.2.1, AsmHom.comp q.2.2.1 q.2.2.2⟩) res := by
    intro u eu heu q r hr
    obtain ⟨r₂, hr₂, hq₂⟩ := hr.2
    obtain ⟨rd, hrd, hqd⟩ := hq₂.1
    obtain ⟨rp, hrp, hqp⟩ := hq₂.2
    obtain ⟨rf, hrf, hqf⟩ := hqp.1
    obtain ⟨rh, hrh, hqh⟩ := hqp.2
    have hrfh_tracks : Tracks (PCA.compVal P rf rh) (AsmHom.comp q.2.2.1 q.2.2.2).toFun := by
      intro x a ha
      obtain ⟨b, hb, hhb⟩ := hqh ha
      obtain ⟨z, hz, hfz⟩ := hqf hhb
      refine ⟨z, ?_, ?_⟩
      · rw [PCA.app_compVal]
        exact PCA.mem_ap_of_mem P (Part.mem_some rf) hb hz
      · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
        exact hfz
    have hPairReal : WildIdx.realizes ⟨q.2.1, AsmHom.comp q.2.2.1 q.2.2.2⟩
        (PCA.pair P rd (PCA.compVal P rf rh)) :=
      ⟨⟨rd, by simp [PCA.app_fst_pair], hqd⟩,
        ⟨PCA.compVal P rf rh, by simp [PCA.app_snd_pair], hrfh_tracks⟩⟩
    obtain ⟨res, hres, hresR⟩ := heu hPairReal
    refine ⟨res, ?_, hresR⟩
    rw [PCA.app_lam₂App]
    simp only [tLhs, eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some]
    have hD : rd ∈ ap P.app (Part.some (PCA.fst P)) (P.app (PCA.snd P) r) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) hr₂ hrd
    have hP : rp ∈ ap P.app (Part.some (PCA.snd P)) (P.app (PCA.snd P) r) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) hr₂ hrp
    have hF : rf ∈ ap P.app (Part.some (PCA.fst P))
        (ap P.app (Part.some (PCA.snd P)) (P.app (PCA.snd P) r)) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) hP hrf
    have hH : rh ∈ ap P.app (Part.some (PCA.snd P))
        (ap P.app (Part.some (PCA.snd P)) (P.app (PCA.snd P) r)) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) hP hrh
    have hComp := PCA.mem_ap_compComb P rf rh hF hH
    have hPair := PCA.mem_ap_pairComb P rd (PCA.compVal P rf rh) hD hComp
    exact PCA.mem_ap_of_mem P (Part.mem_some eu) hPair hres
  let lhs : AsmHom WildAsm NatCod :=
    { toFun := fun (u : AsmSection WildIdx (fun p ↦ U.el (proj₁ p))) ↦
        { toFun := fun q ↦ u.toFun ⟨q.2.1, AsmHom.comp q.2.2.1 q.2.2.2⟩
          tracked := by
            obtain ⟨eu, heu⟩ := u.tracked
            exact ⟨PCA.lam₂App P tLhs eu, fun q r hr ↦ hlhsEval u eu heu q r hr⟩ }
      tracked := ⟨PCA.lam₂ P tLhs, fun (u : AsmSection WildIdx _) eu heu ↦
        ⟨PCA.lam₂App P tLhs eu,
          by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
          fun q r hr ↦ hlhsEval u eu heu q r hr⟩⟩ }
  let tRhs : Term A 2 :=
    .app (.app (.const (PCA.fst P))
        (.app (.const (PCA.snd P)) (.app (.const (PCA.snd P)) (.var 1))))
      (.app (.var 0)
        (.app (.app (.const (PCA.pairComb P))
            (.app (.const (PCA.fst P)) (.var 1)))
          (.app (.const (PCA.snd P))
            (.app (.const (PCA.snd P)) (.app (.const (PCA.snd P)) (.var 1))))))
  have hrhsEval : ∀ (u : AsmSection WildIdx (fun p ↦ U.el (proj₁ p))) (eu : A),
      WildAsm.realizes u eu →
      ∀ (q : NatIdx.Carrier) (r : A), NatIdx.realizes q r →
        ∃ res : A, res ∈ P.app (PCA.lam₂App P tRhs eu) r ∧
          (U.el q.2.1).realizes (q.2.2.1.toFun (u.toFun ⟨q.1, q.2.2.2⟩)) res := by
    intro u eu heu q r hr
    obtain ⟨rc, hrc, hqc⟩ := hr.1
    obtain ⟨r₂, hr₂, hq₂⟩ := hr.2
    obtain ⟨rp, hrp, hqp⟩ := hq₂.2
    obtain ⟨rf, hrf, hqf⟩ := hqp.1
    obtain ⟨rh, hrh, hqh⟩ := hqp.2
    have hPairReal : WildIdx.realizes ⟨q.1, q.2.2.2⟩ (PCA.pair P rc rh) :=
      ⟨⟨rc, by simp [PCA.app_fst_pair], hqc⟩, ⟨rh, by simp [PCA.app_snd_pair], hqh⟩⟩
    obtain ⟨val, hval, hvalR⟩ := heu hPairReal
    obtain ⟨res, hres, hresR⟩ := hqf hvalR
    refine ⟨res, ?_, hresR⟩
    rw [PCA.app_lam₂App]
    simp only [tRhs, eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some]
    have hP : rp ∈ ap P.app (Part.some (PCA.snd P)) (P.app (PCA.snd P) r) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) hr₂ hrp
    have hF : rf ∈ ap P.app (Part.some (PCA.fst P))
        (ap P.app (Part.some (PCA.snd P)) (P.app (PCA.snd P) r)) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) hP hrf
    have hH : rh ∈ ap P.app (Part.some (PCA.snd P))
        (ap P.app (Part.some (PCA.snd P)) (P.app (PCA.snd P) r)) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) hP hrh
    have hPair := PCA.mem_ap_pairComb P rc rh hrc hH
    have hVal := PCA.mem_ap_of_mem P (Part.mem_some eu) hPair hval
    exact PCA.mem_ap_of_mem P hF hVal hres
  let rhs : AsmHom WildAsm NatCod :=
    { toFun := fun (u : AsmSection WildIdx (fun p ↦ U.el (proj₁ p))) ↦
        { toFun := fun q ↦ q.2.2.1.toFun (u.toFun ⟨q.1, q.2.2.2⟩)
          tracked := by
            obtain ⟨eu, heu⟩ := u.tracked
            exact ⟨PCA.lam₂App P tRhs eu, fun q r hr ↦ hrhsEval u eu heu q r hr⟩ }
      tracked := ⟨PCA.lam₂ P tRhs, fun (u : AsmSection WildIdx _) eu heu ↦
        ⟨PCA.lam₂App P tRhs eu,
          by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
          fun q r hr ↦ hrhsEval u eu heu q r hr⟩⟩ }
  -- Step 4: Form the equalizer `ActualAsm := { u : WildAsm // lhs u = rhs u }` in `U`.
  let lhsC : AsmHom (U.el cWild.code) (U.el cCod.code) :=
    AsmHom.comp cCod.iso.inv (AsmHom.comp lhs cWild.iso.hom)
  let rhsC : AsmHom (U.el cWild.code) (U.el cCod.code) :=
    AsmHom.comp cCod.iso.inv (AsmHom.comp rhs cWild.iso.hom)
  obtain ⟨cAct⟩ := hEqz cWild.code cCod.code lhsC rhsC
  let ActualAsm : Assembly.{u, u} P := asmEqualizer lhs rhs
  let eqzIso : AsmIso (asmEqualizer lhsC rhsC) ActualAsm :=
    { hom :=
        { toFun := fun x ↦ ⟨cWild.iso.hom x.1, by
            have hx : cCod.iso.inv (lhs (cWild.iso.hom x.1)) =
                cCod.iso.inv (rhs (cWild.iso.hom x.1)) := by
              simpa only [lhsC, rhsC, AsmHom.comp_apply] using x.2
            have h := congrArg cCod.iso.hom hx
            rwa [cCod.iso.inv_hom_id, cCod.iso.inv_hom_id] at h⟩
          tracked := by
            obtain ⟨e, he⟩ := cWild.iso.hom.tracked
            exact ⟨e, fun x a ha ↦ he ha⟩ }
      inv :=
        { toFun := fun u ↦ ⟨cWild.iso.inv u.1, by
            simp only [lhsC, rhsC, AsmHom.comp_apply, cWild.iso.inv_hom_id, u.2]⟩
          tracked := by
            obtain ⟨e, he⟩ := cWild.iso.inv.tracked
            exact ⟨e, fun u a ha ↦ he ha⟩ }
      hom_inv_id := fun x ↦ Subtype.ext (cWild.iso.hom_inv_id x.1)
      inv_hom_id := fun u ↦ Subtype.ext (cWild.iso.inv_hom_id u.1) }
  let eAct : AsmIso (U.el cAct.code) ActualAsm := cAct.iso.trans eqzIso
  -- Step 5: Unit morphism `η : X ⟶ U.el cAct.code`.
  let tUnit : Term A 2 := .app (.app (.const (PCA.snd P)) (.var 1)) (.var 0)
  have hUnitEval : ∀ (x : X.Carrier) (ax : A), X.realizes x ax →
      ∀ (p : WildIdx.Carrier) (rp : A), WildIdx.realizes p rp →
        ∃ b : A, b ∈ P.app (PCA.lam₂App P tUnit ax) rp ∧
          (U.el p.1).realizes (p.2.toFun x) b := by
    intro x ax hax p rp hrp
    obtain ⟨rh, hrh, hph⟩ := hrp.2
    obtain ⟨b, hb, hpb⟩ := hph hax
    refine ⟨b, ?_, hpb⟩
    rw [PCA.app_lam₂App]
    simp only [tUnit, eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some]
    exact PCA.mem_ap_of_mem P hrh (Part.mem_some ax) hb
  let unitAct : AsmHom X ActualAsm :=
    { toFun := fun x ↦
        ⟨{ toFun := fun p ↦ p.2.toFun x
           tracked := by
             obtain ⟨ax, hax⟩ := X.realizes_nonempty x
             exact ⟨PCA.lam₂App P tUnit ax, fun p rp hrp ↦ hUnitEval x ax hax p rp hrp⟩ },
          by
            apply AsmSection.ext
            funext q
            exact AsmHom.comp_apply q.2.2.1 q.2.2.2 x⟩
      tracked := ⟨PCA.lam₂ P tUnit, fun x ax hax ↦
        ⟨PCA.lam₂App P tUnit ax,
          by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
          fun p rp hrp ↦ hUnitEval x ax hax p rp hrp⟩⟩ }
  let unit : AsmHom X (U.el cAct.code) := AsmHom.comp eAct.inv unitAct
  -- Step 6: Uniform recursion operator `recSec : Π c : U, (X → El c) → (El cAct.code → El c)`.
  let recHom (c : U.code.Carrier) :
      AsmHom (asmArrow X (U.el c)) (asmArrow (U.el cAct.code) (U.el c)) :=
    { toFun := fun (f : AsmHom X (U.el c)) ↦
        { toFun := fun y ↦ (eAct.hom y).1.toFun ⟨c, f⟩
          tracked := by
            obtain ⟨ec, hec⟩ := U.code.realizes_nonempty c
            obtain ⟨ef, hef⟩ := f.tracked
            obtain ⟨ee, hee⟩ := eAct.hom.tracked
            let t : Term A 1 :=
              .app (.app (.const ee) (.var 0)) (.const (PCA.pair P ec ef))
            refine ⟨PCA.lam₁ P t, fun y ay hay ↦ ?_⟩
            obtain ⟨eu, heu, huy⟩ := hee hay
            have hp : WildIdx.realizes ⟨c, f⟩ (PCA.pair P ec ef) :=
              ⟨⟨ec, by simp [PCA.app_fst_pair], hec⟩, ⟨ef, by simp [PCA.app_snd_pair], hef⟩⟩
            obtain ⟨b, hb, hbf⟩ := huy hp
            refine ⟨b, ?_, hbf⟩
            rw [PCA.app_lam₁]
            simp only [t, eval, Matrix.cons_val_zero, ap_some_some]
            exact PCA.mem_ap_of_mem P heu (Part.mem_some _) hb }
      tracked := by
        obtain ⟨ec, hec⟩ := U.code.realizes_nonempty c
        obtain ⟨ee, hee⟩ := eAct.hom.tracked
        let t : Term A 2 :=
          .app (.app (.const ee) (.var 1))
            (.app (.app (.const (PCA.pairComb P)) (.const ec)) (.var 0))
        refine ⟨PCA.lam₂ P t, fun (f : AsmHom X (U.el c)) ef hef ↦
          ⟨PCA.lam₂App P t ef,
            by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
            fun y ay hay ↦ ?_⟩⟩
        obtain ⟨eu, heu, huy⟩ := hee hay
        have hp : WildIdx.realizes ⟨c, f⟩ (PCA.pair P ec ef) :=
          ⟨⟨ec, by simp [PCA.app_fst_pair], hec⟩, ⟨ef, by simp [PCA.app_snd_pair], hef⟩⟩
        obtain ⟨b, hb, hbf⟩ := huy hp
        refine ⟨b, ?_, hbf⟩
        rw [PCA.app_lam₂App]
        simp only [t, eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some]
        have hPair : PCA.pair P ec ef ∈
            ap P.app (P.app (PCA.pairComb P) ec) (Part.some ef) := by
          rw [PCA.ap_pairComb]
          exact Part.mem_some _
        exact PCA.mem_ap_of_mem P heu hPair hb }
  let recSec : AsmSection U.code
      (fun c ↦ asmArrow (asmArrow X (U.el c)) (asmArrow (U.el cAct.code) (U.el c))) :=
    { toFun := recHom
      tracked := by
        obtain ⟨ee, hee⟩ := eAct.hom.tracked
        let t : Term A 3 :=
          .app (.app (.const ee) (.var 2))
            (.app (.app (.const (PCA.pairComb P)) (.var 0)) (.var 1))
        refine ⟨PCA.lam₃ P t, fun c ec hec ↦ ?_⟩
        have hd1 : (P.app (PCA.lam₃ P t) ec).Dom := PCA.dom_app_lam₃ P t ec
        refine ⟨(P.app (PCA.lam₃ P t) ec).get hd1, Part.get_mem hd1,
          fun (f : AsmHom X (U.el c)) ef hef ↦ ?_⟩
        have hd2 : (ap P.app (P.app (PCA.lam₃ P t) ec) (Part.some ef)).Dom :=
          PCA.dom_app_lam₃₂ P t ec ef
        have hd2' : (P.app ((P.app (PCA.lam₃ P t) ec).get hd1) ef).Dom := by
          rwa [app_get_eq_ap P.app]
        refine ⟨(P.app ((P.app (PCA.lam₃ P t) ec).get hd1) ef).get hd2',
          Part.get_mem hd2', fun y ay hay ↦ ?_⟩
        obtain ⟨eu, heu, huy⟩ := hee hay
        have hp : WildIdx.realizes ⟨c, f⟩ (PCA.pair P ec ef) :=
          ⟨⟨ec, by simp [PCA.app_fst_pair], hec⟩, ⟨ef, by simp [PCA.app_snd_pair], hef⟩⟩
        obtain ⟨b, hb, hbf⟩ := huy hp
        refine ⟨b, ?_, hbf⟩
        rw [app_get_eq_ap P.app, app_get_eq_ap P.app, PCA.ap_lam₃]
        simp only [t, eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, ap_some_some]
        have hPair : PCA.pair P ec ef ∈
            ap P.app (P.app (PCA.pairComb P) ec) (Part.some ef) := by
          rw [PCA.ap_pairComb]
          exact Part.mem_some _
        exact PCA.mem_ap_of_mem P heu hPair hb }
  -- Step 7: Verify `β` (`precomp_recHom`) and `η` (`recHom_precomp`) via naturality!
  refine ⟨⟨cAct.code, unit, recSec, ?_, ?_⟩⟩
  · intro c f
    apply AsmHom.ext
    funext x
    rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply]
    dsimp only [unit, recSec, recHom]
    rw [AsmHom.comp_apply]
    change (eAct.hom (eAct.inv (unitAct x))).1.toFun ⟨c, f⟩ = f.toFun x
    rw [eAct.inv_hom_id]
    rfl
  · intro c g
    apply AsmHom.ext
    funext y
    let u : ActualAsm.Carrier := eAct.hom y
    have hNat : ∀ (c₁ c₂ : U.code.Carrier) (f : AsmHom (U.el c₁) (U.el c₂))
        (h : AsmHom X (U.el c₁)),
        u.1.toFun ⟨c₂, AsmHom.comp f h⟩ = f (u.1.toFun ⟨c₁, h⟩) := by
      intro c₁ c₂ f h
      exact congrArg (fun (s : AsmSection NatIdx (fun q ↦ U.el (proj₂ q))) ↦
        s.toFun ⟨c₁, ⟨c₂, (f, h)⟩⟩) u.2
    -- Substep 7a: `u.1 ⟨cAct.code, unit⟩ = y` by naturality applied to evaluation at `(d, k)`.
    have hSelf : eAct.hom (u.1.toFun ⟨cAct.code, unit⟩) = u := by
      apply Subtype.ext
      apply AsmSection.ext
      funext ⟨d, k⟩
      have hEv := hNat cAct.code d ((recHom d).toFun k) unit
      have hComp : AsmHom.comp ((recHom d).toFun k) unit = k := by
        apply AsmHom.ext
        funext x
        rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
        dsimp only [unit, recHom]
        rw [AsmHom.comp_apply]
        change (eAct.hom (eAct.inv (unitAct x))).1.toFun ⟨d, k⟩ = k.toFun x
        rw [eAct.inv_hom_id]
        rfl
      rw [hComp] at hEv
      exact hEv.symm
    have hSelf' : u.1.toFun ⟨cAct.code, unit⟩ = y := by
      have := congrArg eAct.inv hSelf
      rwa [eAct.hom_inv_id, eAct.hom_inv_id] at this
    -- Substep 7b: `recHom c (g ∘ unit) y = g y`.
    rw [AsmHom.toFun_eq_coe, asmPrecomp_apply]
    change u.1.toFun ⟨c, AsmHom.comp g unit⟩ = g y
    rw [hNat cAct.code c g unit, hSelf']

/-- Reverse direction of internal `lem:universal-vs-reflective` in `Assembly P`:
any small reflective universe `U` in `Assembly P` has universal types over `V = Assembly.{u, u} P`.
-/
public theorem asm_universal_of_reflective {P : PartialCombinatoryAlgebra A}
    (U : AsmUniverse P) (hRefl : AsmIsReflective U) : AsmHasUniversalTypes U := by
  intro X B
  let PAsm : Assembly.{u, u} P := asmPi X (fun x ↦ U.el (B x))
  obtain ⟨r⟩ := hRefl PAsm
  let evAt (x : X.Carrier) : AsmHom PAsm (U.el (B x)) :=
    { toFun := fun (f : AsmSection X (fun x ↦ U.el (B x))) ↦ f.toFun x
      tracked := by
        obtain ⟨ax, hax⟩ := X.realizes_nonempty x
        exact ⟨PCA.lam₁ P (.app (.var 0) (.const ax)),
          fun (f : AsmSection X (fun x ↦ U.el (B x))) ef hef ↦ by
            obtain ⟨b, hb, hfb⟩ := hef hax
            refine ⟨b, ?_, hfb⟩
            rw [PCA.app_lam₁]
            simp only [eval, Matrix.cons_val_zero, ap_some_some]
            exact hb⟩ }
  obtain ⟨eB, heB⟩ := B.tracked
  obtain ⟨eRec, heRec⟩ := r.recSec.tracked
  let tEv : Term A 2 := .app (.var 1) (.var 0)
  have hevTrack : ∀ (x : X.Carrier) (ax : A), X.realizes x ax →
      Tracks (PCA.lam₂App P tEv ax) (evAt x).toFun := by
    intro x ax hax (f : AsmSection X (fun x ↦ U.el (B x))) ef hef
    obtain ⟨b, hb, hfb⟩ := hef hax
    refine ⟨b, ?_, hfb⟩
    rw [PCA.app_lam₂App]
    simp only [tEv, eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some]
    exact hb
  let tInv : Term A 2 :=
    .app (.app (.app (.const eRec) (.app (.const eB) (.var 1)))
      (.app (.const (PCA.lam₂ P tEv)) (.var 1))) (.var 0)
  have hInvEval : ∀ (y : (U.el r.code).Carrier) (ay : A), (U.el r.code).realizes y ay →
      ∀ (x : X.Carrier) (ax : A), X.realizes x ax →
        ∃ b : A, b ∈ P.app (PCA.lam₂App P tInv ay) ax ∧
          (U.el (B x)).realizes (((r.recHom (B x)).toFun (evAt x)).toFun y) b := by
    intro y ay hay x ax hax
    obtain ⟨eBx, heBx, hBxR⟩ := heB hax
    obtain ⟨r1, hr1, hr1R⟩ := heRec hBxR
    have hevA : (asmArrow PAsm (U.el (B x))).realizes (evAt x) (PCA.lam₂App P tEv ax) :=
      hevTrack x ax hax
    obtain ⟨r2, hr2, hr2R⟩ := hr1R hevA
    obtain ⟨b, hb, hfb⟩ := hr2R hay
    refine ⟨b, ?_, hfb⟩
    rw [PCA.app_lam₂App]
    simp only [tInv, eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some]
    have h1 : r1 ∈ ap P.app (Part.some eRec) (P.app eB ax) :=
      PCA.mem_ap_of_mem P (Part.mem_some _) heBx hr1
    have h2 : PCA.lam₂App P tEv ax ∈ P.app (PCA.lam₂ P tEv) ax := by
      rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _
    have h3 : r2 ∈ ap P.app (ap P.app (Part.some eRec) (P.app eB ax))
        (P.app (PCA.lam₂ P tEv) ax) :=
      PCA.mem_ap_of_mem P h1 h2 hr2
    exact PCA.mem_ap_of_mem P h3 (Part.mem_some ay) hb
  let invHom : AsmHom (U.el r.code) PAsm :=
    { toFun := fun y ↦
        { toFun := fun x ↦ ((r.recHom (B x)).toFun (evAt x)).toFun y
          tracked := by
            obtain ⟨ay, hay⟩ := (U.el r.code).realizes_nonempty y
            exact ⟨PCA.lam₂App P tInv ay, fun x ax hax ↦ hInvEval y ay hay x ax hax⟩ }
      tracked := ⟨PCA.lam₂ P tInv, fun y ay hay ↦
        ⟨PCA.lam₂App P tInv ay,
          by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
          fun x ax hax ↦ hInvEval y ay hay x ax hax⟩⟩ }
  have hLeft : ∀ f : PAsm.Carrier, invHom (r.unit f) = f := by
    intro (f : AsmSection X (fun x ↦ U.el (B x)))
    apply AsmSection.ext
    funext x
    have h := congrArg (fun (g : AsmHom PAsm (U.el (B x))) ↦ g f)
      (r.precomp_apply_recHom (B x) (evAt x))
    rw [asmPrecomp_apply, AsmHom.comp_apply] at h
    exact h
  have hRight : ∀ y : (U.el r.code).Carrier, r.unit (invHom y) = y := by
    have hEq : AsmHom.comp r.unit invHom = AsmHom.id (U.el r.code) := by
      have hPre : asmPrecomp r.unit (AsmHom.comp r.unit invHom) =
          asmPrecomp r.unit (AsmHom.id (U.el r.code)) := by
        apply AsmHom.ext
        funext f
        rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
          AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.id_apply, hLeft f]
      have h1 : (r.recHom r.code).toFun (asmPrecomp r.unit (AsmHom.comp r.unit invHom)) =
          AsmHom.comp r.unit invHom := r.recHom_apply_precomp r.code _
      have h2 : (r.recHom r.code).toFun (asmPrecomp r.unit (AsmHom.id (U.el r.code))) =
          AsmHom.id (U.el r.code) := r.recHom_apply_precomp r.code _
      rw [← h1, hPre, h2]
    intro y
    have hy := congrArg (fun (g : AsmHom (U.el r.code) (U.el r.code)) ↦ g y) hEq
    simpa only [AsmHom.comp_apply, AsmHom.id_apply] using hy
  exact ⟨⟨r.code, ⟨invHom, r.unit, hRight, hLeft⟩⟩⟩

/-- **Internal `lem:universal-vs-reflective` in `Assembly P`** (`main.tex:1414-1420`):
for any small assembly universe `U` closed under equalizers, `U` has universal types over
`V = Assembly.{u, u} P` iff `U` is reflective in `V`. -/
public theorem asm_hasUniversalTypes_iff_isReflective {P : PartialCombinatoryAlgebra A}
    (U : AsmUniverse P) (hEqz : AsmClosedUnderEqualizers U) :
    AsmHasUniversalTypes U ↔ AsmIsReflective U :=
  ⟨fun hUniv ↦ asm_reflects_of_universal_and_equalizer U hUniv hEqz,
    asm_universal_of_reflective U⟩

/-! ## Fact 4.1 & Corollary `cor:realizability-modules` (`main.tex:1546-1560`) -/

/-- **Fact 4.1 (Part 1, `main.tex:1546-1549`)**:
the universe `U = universeOfPERs P` is a small assembly, hence an element of
`V = universeOfAssemblies P` (`U ∈ V`). -/
public def universeOfPERs_mem_assemblies : (universeOfAssemblies P).Carrier :=
  (universeOfPERs P).code

/-- **Fact 4.1 (Part 2, `main.tex:1546-1549`)**:
the replete subuniverse of `V = universeOfAssemblies P` spanned by `U = universeOfPERs P`
consists precisely of the modest sets (`U ⊆ V`). -/
public theorem universeOfPERs_sub_assemblies (X : (universeOfAssemblies P).Carrier) :
    Nonempty (AsmClosedUnder (universeOfPERs P) X) ↔ IsModest X := by
  constructor
  · rintro ⟨⟨R, e⟩⟩
    exact (isModest_modestSet R).of_iso e.symm
  · intro hX
    exact ⟨⟨perOfModest X hX, (isoModestSetOfModest X hX).symm⟩⟩

/-- **Fact 4.1 (Part 3, `main.tex:1549-1551`)**:
the universe `U = universeOfPERs P` has universal types over `V = universeOfAssemblies P`. -/
public theorem universeOfPERs_hasUniversalTypes :
    AsmHasUniversalTypes (universeOfPERs P) := by
  intro X B
  exact (universeOfPERs_sub_assemblies P _).mpr
    (isModest_asmPi X (fun x ↦ modestSet (B x)) fun x ↦ isModest_modestSet (B x))

/-- The universe `U = universeOfPERs P` is closed under equality types (`main.tex:1556`). -/
public theorem universeOfPERs_closedUnderEq (R : (universeOfPERs P).code.Carrier)
    (x y : ((universeOfPERs P).el R).Carrier) :
    Nonempty (AsmClosedUnder (universeOfPERs P) (asmEq ((universeOfPERs P).el R) x y)) :=
  (universeOfPERs_sub_assemblies P _).mpr (isModest_asmEq _ x y)

/-- The universe `U = universeOfPERs P` is closed under dependent sums. -/
public theorem universeOfPERs_closedUnderSigma (R : (universeOfPERs P).code.Carrier)
    (B : ((universeOfPERs P).el R).Carrier → (universeOfPERs P).code.Carrier) :
    Nonempty (AsmClosedUnder (universeOfPERs P)
      (asmSigma ((universeOfPERs P).el R) (fun x ↦ (universeOfPERs P).el (B x)))) :=
  (universeOfPERs_sub_assemblies P _).mpr
    (isModest_asmSigma (isModest_modestSet R) fun x ↦ isModest_modestSet (B x))

/-- The universe `U = universeOfPERs P` is closed under equalizers. -/
public theorem universeOfPERs_closedUnderEqualizers :
    AsmClosedUnderEqualizers (universeOfPERs P) := by
  intro R₁ R₂ f g
  exact (universeOfPERs_sub_assemblies P _).mpr
    (isModest_asmEqualizer (isModest_modestSet R₁) f g)

/-- **Corollary (`cor:realizability-modules`, `main.tex:1554-1560`)**:
the universe `U = universeOfPERs P` of partial equivalence relations is a small reflective
subuniverse of `V = universeOfAssemblies P`, yielding a concrete realizability model of
first-class modules. -/
public theorem universeOfPERs_isReflective :
    AsmIsReflective (universeOfPERs P) :=
  asm_reflects_of_universal_and_equalizer (universeOfPERs P)
    (universeOfPERs_hasUniversalTypes P)
    (universeOfPERs_closedUnderEqualizers P)

/-! ## Derived Existential and Universal Types in `Assembly P` (Section 2 + 4.1) -/

section InternalFirstClassModules

variable {P} {U : AsmUniverse P}

/-- Internal existential type `∃ x : X, B x := ◯ (Σ x : X, B x)` in a reflective assembly
universe `U` (`main.tex:608-613`, `1562-1567`). -/
public noncomputable def asmExType (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) : U.code.Carrier :=
  (Classical.choice (hRefl (asmSigma X (fun x ↦ U.el (B x))))).code

/-- Internal existential `pack : (Σ x : X, B x) ⟶ ∃ x : X, B x`. -/
public noncomputable def asmPack (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) :
    AsmHom (asmSigma X (fun x ↦ U.el (B x))) (U.el (asmExType hRefl X B)) :=
  (Classical.choice (hRefl (asmSigma X (fun x ↦ U.el (B x))))).unit

/-- Internal existential `unpack` into any modal target `C : U.code`. -/
public noncomputable def asmUnpack (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) (C : U.code.Carrier) :
    AsmHom (asmArrow (asmSigma X (fun x ↦ U.el (B x))) (U.el C))
      (asmArrow (U.el (asmExType hRefl X B)) (U.el C)) :=
  (Classical.choice (hRefl (asmSigma X (fun x ↦ U.el (B x))))).recHom C

/-- Internal existential computation rule (`∃-comp`, `main.tex:672-683`). -/
@[simp]
public theorem asmUnpack_pack (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) (C : U.code.Carrier)
    (w : AsmHom (asmSigma X (fun x ↦ U.el (B x))) (U.el C))
    (x : X.Carrier) (y : (U.el (B x)).Carrier) :
    asmUnpack hRefl X B C w (asmPack hRefl X B ⟨x, y⟩) = w ⟨x, y⟩ := by
  have h := congrArg (fun (f : AsmHom (asmSigma X (fun x ↦ U.el (B x))) (U.el C)) ↦ f ⟨x, y⟩)
    ((Classical.choice (hRefl (asmSigma X (fun x ↦ U.el (B x))))).precomp_apply_recHom C w)
  rw [asmPrecomp_apply, AsmHom.comp_apply] at h
  exact h

/-- Internal existential extensionality rule (`∃-ext`, `main.tex:685-690`). -/
public theorem asmEx_ext (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) (C : U.code.Carrier)
    {u v : AsmHom (U.el (asmExType hRefl X B)) (U.el C)}
    (h : ∀ (x : X.Carrier) (y : (U.el (B x)).Carrier),
      u (asmPack hRefl X B ⟨x, y⟩) = v (asmPack hRefl X B ⟨x, y⟩)) :
    u = v := by
  dsimp only [asmExType, asmPack] at u v h ⊢
  let r := Classical.choice (hRefl (asmSigma X (fun x ↦ U.el (B x))))
  have hcomp : asmPrecomp r.unit u = asmPrecomp r.unit v := by
    apply AsmHom.ext
    funext ⟨x, y⟩
    rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
      AsmHom.comp_apply, AsmHom.comp_apply]
    exact h x y
  have h1 : (r.recHom C).toFun (asmPrecomp r.unit u) = u := r.recHom_apply_precomp C u
  have h2 : (r.recHom C).toFun (asmPrecomp r.unit v) = v := r.recHom_apply_precomp C v
  rw [← h1, hcomp, h2]

/-- Internal universal type `∀ x : X, B x := ◯ (Π x : X, B x)` in a reflective assembly
universe `U` (`main.tex:783-787`, `956-967`). -/
public noncomputable def asmAllType (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) : U.code.Carrier :=
  (Classical.choice (hRefl (asmPi X (fun x ↦ U.el (B x))))).code

/-- Internal universal abstraction `Λ : (Π x : X, B x) ⟶ ∀ x : X, B x`. -/
public noncomputable def asmTlam (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) :
    AsmHom (asmPi X (fun x ↦ U.el (B x))) (U.el (asmAllType hRefl X B)) :=
  (Classical.choice (hRefl (asmPi X (fun x ↦ U.el (B x))))).unit

/-- Internal universal application `u [v] : B v`. -/
public noncomputable def asmTapp (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier) (v : X.Carrier) :
    AsmHom (U.el (asmAllType hRefl X B)) (U.el (B v)) :=
  ((Classical.choice (hRefl (asmPi X (fun x ↦ U.el (B x))))).recHom (B v)).toFun
    { toFun := fun (f : AsmSection X (fun x ↦ U.el (B x))) ↦ f.toFun v
      tracked := by
        obtain ⟨av, hav⟩ := X.realizes_nonempty v
        exact ⟨PCA.lam₁ P (.app (.var 0) (.const av)),
          fun (f : AsmSection X (fun x ↦ U.el (B x))) ef hef ↦ by
            obtain ⟨b, hb, hfb⟩ := hef hav
            refine ⟨b, ?_, hfb⟩
            rw [PCA.app_lam₁]
            simp only [eval, Matrix.cons_val_zero, ap_some_some]
            exact hb⟩ }

/-- Internal universal computation rule (`∀-comp`, `main.tex:834-845`). -/
@[simp]
public theorem asmTapp_tlam (hRefl : AsmIsReflective U)
    (X : Assembly.{u, u} P) (B : X.Carrier → U.code.Carrier)
    (f : AsmSection X (fun x ↦ U.el (B x))) (v : X.Carrier) :
    asmTapp hRefl X B v (asmTlam hRefl X B f) = f.toFun v := by
  have h := congrArg (fun (g : AsmHom (asmPi X (fun x ↦ U.el (B x))) (U.el (B v))) ↦ g f)
    ((Classical.choice (hRefl (asmPi X (fun x ↦ U.el (B x))))).precomp_apply_recHom (B v)
      { toFun := fun (g : AsmSection X (fun x ↦ U.el (B x))) ↦ g.toFun v
        tracked := by
          obtain ⟨av, hav⟩ := X.realizes_nonempty v
          exact ⟨PCA.lam₁ P (.app (.var 0) (.const av)),
            fun (g : AsmSection X (fun x ↦ U.el (B x))) ef hef ↦ by
              obtain ⟨b, hb, hfb⟩ := hef hav
              refine ⟨b, ?_, hfb⟩
              rw [PCA.app_lam₁]
              simp only [eval, Matrix.cons_val_zero, ap_some_some]
              exact hb⟩ })
  rw [asmPrecomp_apply, AsmHom.comp_apply] at h
  exact h

end InternalFirstClassModules

/-! ## Non-Degenerate Intended-Domain Witness (`kleeneOne`) -/

/-- The discrete natural numbers PER on Kleene's first model `K₁` (`kleeneOne`):
`m ~ n ↔ m = n`. -/
public def kleeneNatPER : PER kleeneOne where
  rel m n := m = n
  symm' _ _ h := h.symm
  trans' _ _ _ h₁ h₂ := h₁.trans h₂

/-- The discrete Booleans PER on `K₁` (`kleeneOne`): `{0}` and `{1}`. -/
public def kleeneBoolPER : PER kleeneOne where
  rel m n := m = n ∧ m < 2
  symm' _ _ h := ⟨h.1.symm, h.1 ▸ h.2⟩
  trans' _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2⟩

/-- Non-degeneracy of the realizability model of first-class modules over Kleene's first model
`K₁` (`Cslib.PartialCombinatoryAlgebra.kleeneOne`): `universeOfPERs kleeneOne` is a small
reflective subuniverse with universal types containing non-subsingleton types (`kleeneBoolPER`
has two distinct elements, and `kleeneNatPER` is infinite), overcoming Reynolds's set-theoretic
obstruction (`main.tex:1458-1467`). -/
public theorem kleeneOne_realizability_nondegenerate :
    AsmIsReflective (universeOfPERs kleeneOne) ∧
    AsmHasUniversalTypes (universeOfPERs kleeneOne) ∧
    ∃ x y : ((universeOfPERs kleeneOne).el kleeneBoolPER).Carrier, x ≠ y := by
  refine ⟨universeOfPERs_isReflective kleeneOne, universeOfPERs_hasUniversalTypes kleeneOne, ?_⟩
  refine ⟨Quotient.mk kleeneBoolPER.domSetoid ⟨0, rfl, by decide⟩,
    Quotient.mk kleeneBoolPER.domSetoid ⟨1, rfl, by decide⟩, ?_⟩
  intro hEq
  have hRel : kleeneBoolPER.rel 0 1 := Quotient.exact hEq
  exact Nat.zero_ne_one hRel.1

end RealizabilityUniverses

end Papers.arxiv_2210_00758
