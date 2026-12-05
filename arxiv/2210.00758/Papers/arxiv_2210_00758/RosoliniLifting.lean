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
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Papers.arxiv_2210_00758.Realizability
import Mathlib.Computability.PartrecCode

/-!
# Rosolini Dominance, Lifting Monad, Initial Algebra `I`, and Final Coalgebra `F` (Section 4.2)

This module constructs the synthetic domain theory foundations in `Assembly kleeneOne`
(`Cslib.PartialCombinatoryAlgebra.kleeneOne`) from Section 4.2 (`sec:sdt`, `main.tex:1570-1597`)
of Jonathan Sterling's *"Reflections on existential types"* (`arXiv:2210.00758`):

- `omega`: an everywhere-diverging code in `kleeneOne`.
- `asmProp` (`ℙ`) and the Rosolini dominance `rosoliniSigma` (`Σ ⊆ ℙ`, `main.tex:1578-1583`) of
  recursively enumerable propositions, proved modest (`rosoliniSigma_isModest`) and closed under
  dependent conjunction (`rosoliniExists`).
- The lifting monad `liftAsm` (`L A := Σ p : Σ, (p → A)`, `main.tex:1583-1587`), functoriality
  `liftFunctor`, unit `liftEta`, multiplication `liftMu`, and modesty preservation
  `isModest_liftAsm`.
- The initial `L`-algebra `initAlg` (`I`, `main.tex:1589-1593`) and proof `initAlg_isInitial` in
  `CategoryTheory.Endofunctor.Algebra liftFunctor`.
- The final `L`-coalgebra `finalCoalg` (`F`, `main.tex:1589-1593`) and proof `finalCoalg_isTerminal`
  in `CategoryTheory.Endofunctor.Coalgebra liftFunctor`.
- The canonical embedding `iota : initAlg ⟶ finalCoalg` (`main.tex:1593-1596`), proved injective and
  compatible with Lambek's lemma from both `Algebra.Initial.strInv` and
  `Coalgebra.Terminal.strInv`.
-/

public section

namespace Papers.arxiv_2210_00758

open Cslib Cslib.PartialCombinatoryAlgebra CategoryTheory

/-! ## Kleene's First Model (`kleeneOne`) Helpers -/

/-- Convenience rewrite for evaluating a `fixVal` of a 2-argument PCA abstraction. -/
public theorem app_fixVal_lam₂ (t : Term ℕ 2) (a : ℕ) :
    kleeneOne.app (PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne t)) a =
      kleeneOne.eval t ![PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne t), a] := by
  rw [PCA.app_fixVal, PCA.app_lam₂_eq_some, ap_some_some, PCA.app_lam₂App]

/-- `a ∈ kleeneOne.app kleeneOne.i a`. -/
public theorem mem_kleeneOne_i (a : ℕ) : a ∈ kleeneOne.app kleeneOne.i a := by
  rw [kleeneOne.app_i]
  exact Part.mem_some a

/-- `(kleeneOne.app kleeneOne.i a).Dom`. -/
public theorem dom_kleeneOne_i (a : ℕ) : (kleeneOne.app kleeneOne.i a).Dom :=
  Part.dom_iff_mem.mpr ⟨a, mem_kleeneOne_i a⟩

/-- `a ∈ kleeneOne.app (PCA.fst kleeneOne) (PCA.pair kleeneOne a b)`. -/
public theorem mem_kleeneOne_fst_pair (a b : ℕ) :
    a ∈ kleeneOne.app (PCA.fst kleeneOne) (PCA.pair kleeneOne a b) := by
  rw [PCA.app_fst_pair]
  exact Part.mem_some a

/-- `b ∈ kleeneOne.app (PCA.snd kleeneOne) (PCA.pair kleeneOne a b)`. -/
public theorem mem_kleeneOne_snd_pair (a b : ℕ) :
    b ∈ kleeneOne.app (PCA.snd kleeneOne) (PCA.pair kleeneOne a b) := by
  rw [PCA.app_snd_pair]
  exact Part.mem_some b

/-- `PCA.compVal kleeneOne f g ∈ ap kleeneOne.app (kleeneOne.app (PCA.compComb kleeneOne) f) y`
when `g ∈ y`. -/
public theorem mem_kleeneOne_compComb_left (f g : ℕ) {y : Part ℕ} (hg : g ∈ y) :
    PCA.compVal kleeneOne f g ∈
      ap kleeneOne.app (kleeneOne.app (PCA.compComb kleeneOne) f) y := by
  rw [Part.eq_some_iff.mpr hg, PCA.ap_compComb]
  exact Part.mem_some _

/-- `PCA.pair kleeneOne a b ∈ ap kleeneOne.app (kleeneOne.app (PCA.pairComb kleeneOne) a) y`
when `b ∈ y`. -/
public theorem mem_kleeneOne_pairComb_left (a b : ℕ) {y : Part ℕ} (hb : b ∈ y) :
    PCA.pair kleeneOne a b ∈
      ap kleeneOne.app (kleeneOne.app (PCA.pairComb kleeneOne) a) y := by
  rw [Part.eq_some_iff.mpr hb, PCA.ap_pairComb]
  exact Part.mem_some _

/-- Code of the everywhere-diverging partial recursive function `rfind' (succ ∘ zero)`. -/
private def omegaCode : Nat.Partrec.Code :=
  .rfind' (.comp .succ .zero)

/-- An everywhere-diverging code `omega : ℕ` in Kleene's first model `kleeneOne`. -/
public def omega : ℕ :=
  Encodable.encode omegaCode

/-- `omega` diverges on every natural number input. -/
public theorem not_dom_app_omega (n : ℕ) : ¬(kleeneOne.app omega n).Dom := by
  intro hdom
  rw [kleeneOne_app, omega, Denumerable.ofNat_encode] at hdom
  have hconst1 : ∀ x : ℕ, (Nat.Partrec.Code.comp .succ .zero).eval x = Part.some 1 := by
    intro x
    change (Part.some 0 >>= fun m ↦ Part.some (Nat.succ m)) = Part.some 1
    simp
  have heval : omegaCode.eval n =
      (Nat.rfind (fun _ ↦ Part.some false : ℕ →. Bool)).map (· + n.unpair.2) := by
    change (Nat.rfind fun k ↦ (fun m ↦ m = 0) <$>
      (Nat.Partrec.Code.comp .succ .zero).eval (Nat.pair n.unpair.1 (k + n.unpair.2))).map
        (· + n.unpair.2) = _
    congr 1
    congr 1
    funext k
    rw [hconst1]
    rfl
  rw [heval] at hdom
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  simp only [Part.mem_map_iff] at hy
  rcases hy with ⟨k, hk, _⟩
  have hmem := (Nat.mem_rfind (p := (fun _ ↦ Part.some false : ℕ →. Bool))).mp hk
  simp at hmem

/-! ## The Universe `ℙ` of Propositions and Rosolini Dominance `Σ` (`main.tex:1578-1583`) -/

/-- The assembly `ℙ` of `¬¬`-closed propositions in `Assembly kleeneOne` (codiscrete modest
assembly with carrier `Prop`). -/
public abbrev asmProp : Assembly.{0, 0} kleeneOne where
  Carrier := Prop
  realizes _ _ := True
  realizes_nonempty _ := ⟨0, trivial⟩

/-- The assembly `asmOfProp p` associated to a proposition `p : Prop` (carrier `PLift p`,
codiscrete realizers). -/
public abbrev asmOfProp (p : Prop) : Assembly.{0, 0} kleeneOne where
  Carrier := PLift p
  realizes _ _ := True
  realizes_nonempty _ := ⟨0, trivial⟩

/-- The **Rosolini dominance** `Σ` (`main.tex:1580-1583`): propositions realized by Kleene codes
that halt on `0` iff the proposition holds. -/
public abbrev rosoliniSigma : Assembly.{0, 0} kleeneOne where
  Carrier := Prop
  realizes P e := P ↔ (kleeneOne.app e 0).Dom
  realizes_nonempty P := by
    by_cases hP : P
    · exact ⟨kleeneOne.i, iff_of_true hP (dom_kleeneOne_i 0)⟩
    · exact ⟨omega, iff_of_false hP (not_dom_app_omega 0)⟩

/-- `rosoliniSigma` is a modest set (hence lies in `U = universeOfPERs kleeneOne`,
`main.tex:1582-1583`). -/
public theorem rosoliniSigma_isModest : IsModest rosoliniSigma := by
  intro P Q e hP hQ
  exact propext (hP.trans hQ.symm)

/-- Inclusion morphism `Σ ↪ ℙ`, tracked by `kleeneOne.i`. -/
public noncomputable def rosoliniSigmaIncl : AsmHom rosoliniSigma asmProp where
  toFun P := P
  tracked := ⟨kleeneOne.i, fun _ a _ ↦ ⟨a, mem_kleeneOne_i a, trivial⟩⟩

/-- The Rosolini dominance is closed under dependent conjunction (dominance axiom):
`(Σ p : Σ, (p → Σ)) ⟶ Σ`. -/
public noncomputable def rosoliniExists :
    AsmHom (asmSigma rosoliniSigma (fun p ↦ asmArrow (asmOfProp p) rosoliniSigma))
      rosoliniSigma where
  toFun s := s.1 ∧ ∀ hp : s.1, s.2 ⟨hp⟩
  tracked := by
    let tAnd : Term ℕ 2 :=
      .app (.app (.app (.const (PCA.snd kleeneOne)) (.var 0))
        (.app (.app (.const (PCA.fst kleeneOne)) (.var 0)) (.var 1))) (.var 1)
    refine ⟨PCA.lam₂ kleeneOne tAnd, fun s r hr ↦ ?_⟩
    obtain ⟨e₁, he₁, hp⟩ := hr.1
    obtain ⟨e₂, he₂, hq⟩ := hr.2
    refine ⟨PCA.lam₂App kleeneOne tAnd r,
      by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _, ?_⟩
    have heval : kleeneOne.app (PCA.lam₂App kleeneOne tAnd r) 0 =
        ap kleeneOne.app (ap kleeneOne.app (Part.some e₂) (kleeneOne.app e₁ 0)) (Part.some 0) := by
      rw [PCA.app_lam₂App]
      simp only [tAnd, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        ap_some_some]
      rw [Part.eq_some_iff.mpr he₁, Part.eq_some_iff.mpr he₂, ap_some_some]
    constructor
    · rintro ⟨hpS, hqAll⟩
      have hqS := hqAll hpS
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp (hp.mp hpS)
      obtain ⟨eq_, heq_, hqReal⟩ := hq (x := ⟨hpS⟩) (a := v) trivial
      obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp (hqReal.mp hqS)
      rw [heval]
      exact Part.dom_iff_mem.mpr ⟨w, PCA.mem_ap_of_mem kleeneOne
        (PCA.mem_ap_of_mem kleeneOne (Part.mem_some e₂) hv heq_) (Part.mem_some 0) hw⟩
    · intro hdom
      rw [heval] at hdom
      obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hdom
      rw [PCA.mem_ap_iff] at hw
      rcases hw with ⟨eq_, z, heqM, hz, hw⟩
      rw [Part.mem_some_iff] at hz
      subst hz
      rw [PCA.mem_ap_iff] at heqM
      rcases heqM with ⟨e₂', v, he₂', hv, heq_⟩
      rw [Part.mem_some_iff] at he₂'
      subst he₂'
      have hpS : s.1 := hp.mpr (Part.dom_iff_mem.mpr ⟨v, hv⟩)
      obtain ⟨eq_', heq_', hqReal⟩ := hq (x := ⟨hpS⟩) (a := v) trivial
      rw [Part.mem_unique heq_ heq_'] at hw
      exact ⟨hpS, fun _ ↦ hqReal.mpr (Part.dom_iff_mem.mpr ⟨w, hw⟩)⟩

/-- Evaluation of `rosoliniExists`. -/
@[simp]
public theorem rosoliniExists_apply
    (s : (asmSigma rosoliniSigma (fun p ↦ asmArrow (asmOfProp p) rosoliniSigma)).Carrier) :
    rosoliniExists s = (s.1 ∧ ∀ hp : s.1, s.2 ⟨hp⟩) := by
  rfl

/-! ## The Lifting Monad `L` (`main.tex:1583-1587`) -/

/-- The **lifting assembly** `L A := Σ p : Σ, (p → A)` (`main.tex:1585-1587`). -/
public noncomputable abbrev liftAsm (A : Assembly.{0, 0} kleeneOne) : Assembly.{0, 0} kleeneOne :=
  asmSigma rosoliniSigma (fun p ↦ asmArrow (asmOfProp p) A)

/-- Extensionality for elements of `liftAsm A`: equality of support propositions and values under
proof of support. -/
public theorem liftAsm_ext {A : Assembly.{0, 0} kleeneOne}
    {x y : (liftAsm A).Carrier} (hp : x.1 = y.1)
    (hval : ∀ (hx : x.1) (hy : y.1), x.2 ⟨hx⟩ = y.2 ⟨hy⟩) : x = y := by
  rcases x with ⟨px, fx⟩
  rcases y with ⟨py, fy⟩
  dsimp only at hp hval
  subst hp
  congr 1
  apply AsmHom.ext
  funext ⟨h⟩
  exact hval h h

/-- Functorial action `L f : L A ⟶ L B` of the lifting monad on assembly morphisms. -/
public noncomputable def liftMap {A B : Assembly.{0, 0} kleeneOne} (f : AsmHom A B) :
    AsmHom (liftAsm A) (liftAsm B) where
  toFun s := ⟨s.1, AsmHom.comp f s.2⟩
  tracked := by
    obtain ⟨ef, hef⟩ := f.tracked
    let tMap : Term ℕ 1 :=
      .app (.app (.const (PCA.pairComb kleeneOne))
        (.app (.const (PCA.fst kleeneOne)) (.var 0)))
        (.app (.app (.const (PCA.compComb kleeneOne)) (.const ef))
          (.app (.const (PCA.snd kleeneOne)) (.var 0)))
    refine ⟨PCA.lam₁ kleeneOne tMap, fun s r hr ↦ ?_⟩
    obtain ⟨e₁, he₁, hp⟩ := hr.1
    obtain ⟨e₂, he₂, hg⟩ := hr.2
    refine ⟨PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne ef e₂), ?_, ?_, ?_⟩
    · rw [PCA.app_lam₁]
      simp only [tMap, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
      exact PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne ef e₂) he₁
        (mem_kleeneOne_compComb_left ef e₂ he₂)
    · exact ⟨e₁, mem_kleeneOne_fst_pair _ _, hp⟩
    · refine ⟨PCA.compVal kleeneOne ef e₂, mem_kleeneOne_snd_pair _ _, fun u a _ ↦ ?_⟩
      obtain ⟨b, hb, hgb⟩ := hg (x := u) (a := a) trivial
      obtain ⟨c, hc, hfc⟩ := hef hgb
      refine ⟨c, ?_, ?_⟩
      · rw [PCA.app_compVal]
        exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some ef) hb hc
      · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
        exact hfc

/-- Evaluation of `liftMap f`. -/
@[simp]
public theorem liftMap_apply {A B : Assembly.{0, 0} kleeneOne} (f : AsmHom A B)
    (s : (liftAsm A).Carrier) :
    liftMap f s = ⟨s.1, AsmHom.comp f s.2⟩ := by
  rfl

/-- The **lifting endofunctor** `L : Assembly kleeneOne ⥤ Assembly kleeneOne`
(`main.tex:1583-1587`). -/
public noncomputable abbrev liftFunctor :
    Assembly.{0, 0} kleeneOne ⥤ Assembly.{0, 0} kleeneOne where
  obj := liftAsm
  map := liftMap
  map_id A := by
    apply AsmHom.ext
    funext s
    change liftMap (AsmHom.id A) s = AsmHom.id (liftAsm A) s
    rw [liftMap_apply, AsmHom.id_apply]
    refine liftAsm_ext rfl fun hx _ ↦ ?_
    change (AsmHom.comp (AsmHom.id A) s.2) ⟨hx⟩ = s.2 ⟨hx⟩
    rw [AsmHom.comp_apply, AsmHom.id_apply]
  map_comp {A B C} f g := by
    apply AsmHom.ext
    funext s
    change liftMap (AsmHom.comp g f) s = AsmHom.comp (liftMap g) (liftMap f) s
    rw [AsmHom.comp_apply, liftMap_apply, liftMap_apply, liftMap_apply]
    refine liftAsm_ext rfl fun hx _ ↦ ?_
    change (AsmHom.comp (AsmHom.comp g f) s.2) ⟨hx⟩ =
      (AsmHom.comp g (AsmHom.comp f s.2)) ⟨hx⟩
    rw [AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply]

/-- `L` preserves modest sets (`L : U → U`, `main.tex:1583-1587`). -/
public theorem isModest_liftAsm {A : Assembly.{0, 0} kleeneOne} (hA : IsModest A) :
    IsModest (liftAsm A) :=
  isModest_asmSigma rosoliniSigma_isModest fun _ ↦ isModest_asmArrow _ hA

/-- Unit `η_A : A ⟶ L A` of the lifting monad. -/
public noncomputable def liftEta (A : Assembly.{0, 0} kleeneOne) :
    AsmHom A (liftAsm A) where
  toFun a := ⟨True, AsmHom.const (asmOfProp True) a⟩
  tracked := by
    let tConst : Term ℕ 2 := .var 0
    let tEta : Term ℕ 1 :=
      .app (.app (.const (PCA.pairComb kleeneOne)) (.const kleeneOne.i))
        (.app (.const (PCA.lam₂ kleeneOne tConst)) (.var 0))
    refine ⟨PCA.lam₁ kleeneOne tEta, fun x a ha ↦ ?_⟩
    let c := PCA.lam₂App kleeneOne tConst a
    refine ⟨PCA.pair kleeneOne kleeneOne.i c, ?_, ?_, ?_⟩
    · rw [PCA.app_lam₁]
      simp only [tEta, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
      exact mem_kleeneOne_pairComb_left kleeneOne.i c
        (by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _)
    · exact ⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, iff_of_true trivial (dom_kleeneOne_i 0)⟩
    · refine ⟨c, mem_kleeneOne_snd_pair _ _, fun u w _ ↦ ?_⟩
      refine ⟨a, ?_, ?_⟩
      · dsimp only [c]
        rw [PCA.app_lam₂App]
        simp only [tConst, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero]
        exact Part.mem_some a
      · rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
        exact ha

/-- Evaluation of `liftEta A`. -/
@[simp]
public theorem liftEta_apply (A : Assembly.{0, 0} kleeneOne) (a : A.Carrier) :
    liftEta A a = ⟨True, AsmHom.const (asmOfProp True) a⟩ := by
  rfl

/-- Multiplication `μ_A : L (L A) ⟶ L A` of the lifting monad. -/
public noncomputable def liftMu (A : Assembly.{0, 0} kleeneOne) :
    AsmHom (liftAsm (liftAsm A)) (liftAsm A) where
  toFun s :=
    ⟨s.1 ∧ ∀ hp : s.1, (s.2 ⟨hp⟩).1,
      { toFun := fun h ↦ (s.2 ⟨h.down.1⟩).2 ⟨h.down.2 h.down.1⟩
        tracked := by
          obtain ⟨r, hr⟩ := (liftAsm (liftAsm A)).realizes_nonempty s
          obtain ⟨e₂, _, hg⟩ := hr.2
          let tVal : Term ℕ 1 :=
            .app (.app (.const (PCA.snd kleeneOne)) (.app (.const e₂) (.var 0))) (.var 0)
          refine ⟨PCA.lam₁ kleeneOne tVal, fun h u _ ↦ ?_⟩
          obtain ⟨rg, hrg, hgr⟩ := hg (x := ⟨h.down.1⟩) (a := u) trivial
          obtain ⟨eVal, heVal, hVal⟩ := hgr.2
          obtain ⟨a, ha, haR⟩ := hVal (x := ⟨h.down.2 h.down.1⟩) (a := u) trivial
          refine ⟨a, ?_, haR⟩
          rw [PCA.app_lam₁]
          simp only [tVal, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
          exact PCA.mem_ap_of_mem kleeneOne
            (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hrg heVal) (Part.mem_some u) ha }⟩
  tracked := by
    let tMuFst : Term ℕ 2 :=
      .app (.app (.const (PCA.fst kleeneOne))
        (.app (.app (.const (PCA.snd kleeneOne)) (.var 0))
          (.app (.app (.const (PCA.fst kleeneOne)) (.var 0)) (.var 1)))) (.var 1)
    let tMuSnd : Term ℕ 2 :=
      .app (.app (.const (PCA.snd kleeneOne))
        (.app (.app (.const (PCA.snd kleeneOne)) (.var 0)) (.var 1))) (.var 1)
    let tMu : Term ℕ 1 :=
      .app (.app (.const (PCA.pairComb kleeneOne))
        (.app (.const (PCA.lam₂ kleeneOne tMuFst)) (.var 0)))
        (.app (.const (PCA.lam₂ kleeneOne tMuSnd)) (.var 0))
    refine ⟨PCA.lam₁ kleeneOne tMu, fun s r hr ↦ ?_⟩
    obtain ⟨e₁, he₁, hp⟩ := hr.1
    obtain ⟨e₂, he₂, hg⟩ := hr.2
    let f₁ := PCA.lam₂App kleeneOne tMuFst r
    let f₂ := PCA.lam₂App kleeneOne tMuSnd r
    refine ⟨PCA.pair kleeneOne f₁ f₂, ?_, ?_, ?_⟩
    · rw [PCA.app_lam₁]
      simp only [tMu, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
      exact PCA.mem_ap_pairComb kleeneOne f₁ f₂
        (by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _)
        (by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _)
    · refine ⟨f₁, mem_kleeneOne_fst_pair _ _, ?_⟩
      have heval : kleeneOne.app f₁ 0 =
          ap kleeneOne.app
            (ap kleeneOne.app (Part.some (PCA.fst kleeneOne))
              (ap kleeneOne.app (Part.some e₂) (kleeneOne.app e₁ 0)))
            (Part.some 0) := by
        dsimp only [f₁]
        rw [PCA.app_lam₂App]
        simp only [tMuFst, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
          Matrix.cons_val_one, ap_some_some]
        rw [Part.eq_some_iff.mpr he₁, Part.eq_some_iff.mpr he₂, ap_some_some]
      constructor
      · rintro ⟨hpS, hqAll⟩
        have hqS := hqAll hpS
        obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp (hp.mp hpS)
        obtain ⟨rg, hrg, hgr⟩ := hg (x := ⟨hpS⟩) (a := v) trivial
        obtain ⟨eq_, heq_, hqReal⟩ := hgr.1
        obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp (hqReal.mp hqS)
        rw [heval]
        exact Part.dom_iff_mem.mpr ⟨w, PCA.mem_ap_of_mem kleeneOne
          (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _)
            (PCA.mem_ap_of_mem kleeneOne (Part.mem_some e₂) hv hrg) heq_)
          (Part.mem_some 0) hw⟩
      · intro hdom
        rw [heval] at hdom
        obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hdom
        rw [PCA.mem_ap_iff] at hw
        rcases hw with ⟨eq_, z, heqM, hz, hw⟩
        rw [Part.mem_some_iff] at hz; subst hz
        rw [PCA.mem_ap_iff] at heqM
        rcases heqM with ⟨fst', rg, hfst', hrgM, heq_⟩
        rw [Part.mem_some_iff] at hfst'; subst hfst'
        rw [PCA.mem_ap_iff] at hrgM
        rcases hrgM with ⟨e₂', v, he₂', hv, hrg⟩
        rw [Part.mem_some_iff] at he₂'; subst he₂'
        have hpS : s.1 := hp.mpr (Part.dom_iff_mem.mpr ⟨v, hv⟩)
        obtain ⟨rg', hrg', hgr⟩ := hg (x := ⟨hpS⟩) (a := v) trivial
        rw [Part.mem_unique hrg hrg'] at heq_
        obtain ⟨eq_', heq_', hqReal⟩ := hgr.1
        rw [Part.mem_unique heq_ heq_'] at hw
        exact ⟨hpS, fun _ ↦ hqReal.mpr (Part.dom_iff_mem.mpr ⟨w, hw⟩)⟩
    · refine ⟨f₂, mem_kleeneOne_snd_pair _ _, fun h u _ ↦ ?_⟩
      obtain ⟨rg, hrg, hgr⟩ := hg (x := ⟨h.down.1⟩) (a := u) trivial
      obtain ⟨eVal, heVal, hVal⟩ := hgr.2
      obtain ⟨a, ha, haR⟩ := hVal (x := ⟨h.down.2 h.down.1⟩) (a := u) trivial
      refine ⟨a, ?_, haR⟩
      dsimp only [f₂]
      rw [PCA.app_lam₂App]
      simp only [tMuSnd, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        ap_some_some]
      rw [Part.eq_some_iff.mpr he₂, ap_some_some]
      exact PCA.mem_ap_of_mem kleeneOne
        (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hrg heVal) (Part.mem_some u) ha

/-- Whenever the outer support `s.1` holds, `liftMu A s` evaluates to `s.2 ⟨hp⟩`. -/
public theorem liftMu_eq_of_true {A : Assembly.{0, 0} kleeneOne}
    (s : (liftAsm (liftAsm A)).Carrier) (hp : s.1) :
    liftMu A s = s.2 ⟨hp⟩ := by
  refine liftAsm_ext ?_ fun _ _ ↦ rfl
  exact propext ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun hq ↦ ⟨hp, fun _ ↦ hq⟩⟩

/-- Monad left-unit law: `μ_A (η_{L A} x) = x`. -/
public theorem liftMu_liftEta {A : Assembly.{0, 0} kleeneOne} (x : (liftAsm A).Carrier) :
    liftMu A (liftEta (liftAsm A) x) = x := by
  rw [liftMu_eq_of_true _ trivial]
  change AsmHom.const (asmOfProp True) x ⟨trivial⟩ = x
  rw [AsmHom.const_apply]

/-! ## Initial `L`-Algebra `I` (`main.tex:1589-1596`) -/

/-- Inductive realizability relation for the initial `L`-algebra `I` (generalized natural
numbers). -/
@[expose]
public def InitRealizes : ℕ → ℕ → Prop
  | 0, r =>
      (∃ e₁, e₁ ∈ kleeneOne.app (PCA.fst kleeneOne) r ∧ ¬(kleeneOne.app e₁ 0).Dom) ∧
      (∃ e₂, e₂ ∈ kleeneOne.app (PCA.snd kleeneOne) r)
  | n + 1, r =>
      (∃ e₁, e₁ ∈ kleeneOne.app (PCA.fst kleeneOne) r ∧ (kleeneOne.app e₁ 0).Dom) ∧
      (∃ e₂, e₂ ∈ kleeneOne.app (PCA.snd kleeneOne) r ∧
        ∀ u, ∃ b, b ∈ kleeneOne.app e₂ u ∧ InitRealizes n b)

/-- Canonical realizer `r₀ = pair omega i` of `0 : I`. -/
public noncomputable def initZeroRealizer : ℕ :=
  PCA.pair kleeneOne omega kleeneOne.i

/-- `initZeroRealizer` realizes `0` in `initAlg`. -/
public theorem initRealizes_zero_realizer : InitRealizes 0 initZeroRealizer :=
  ⟨⟨omega, mem_kleeneOne_fst_pair _ _, not_dom_app_omega 0⟩,
    ⟨kleeneOne.i, mem_kleeneOne_snd_pair _ _⟩⟩

/-- Canonical realizer of `n + 1` built from a realizer of `n`. -/
public noncomputable def initSuccRealizer (r : ℕ) : ℕ :=
  PCA.pair kleeneOne kleeneOne.i (PCA.const kleeneOne r)

/-- If `r` realizes `n`, then `initSuccRealizer r` realizes `n + 1`. -/
public theorem initRealizes_succ_realizer {n r : ℕ} (hr : InitRealizes n r) :
    InitRealizes (n + 1) (initSuccRealizer r) :=
  ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
    ⟨PCA.const kleeneOne r, mem_kleeneOne_snd_pair _ _,
      fun u ↦ ⟨r, by rw [PCA.app_const]; exact Part.mem_some r, hr⟩⟩⟩

/-- Every `n : ℕ` has an `InitRealizes` realizer. -/
public theorem exists_initRealizes : ∀ n : ℕ, ∃ r : ℕ, InitRealizes n r
  | 0 => ⟨initZeroRealizer, initRealizes_zero_realizer⟩
  | n + 1 =>
      let ⟨r, hr⟩ := exists_initRealizes n
      ⟨initSuccRealizer r, initRealizes_succ_realizer hr⟩

/-- The assembly `I` carrying the initial `L`-algebra (`main.tex:1589-1593`). -/
public abbrev initAlg : Assembly.{0, 0} kleeneOne where
  Carrier := ℕ
  realizes := InitRealizes
  realizes_nonempty := exists_initRealizes

/-- `initAlg` is a modest set (hence lies in `U = universeOfPERs kleeneOne`). -/
public theorem initAlg_isModest : IsModest initAlg := by
  intro m n r hm hn
  induction m generalizing n r with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨⟨e₁, he₁, hdiv⟩, _⟩ := hm
      obtain ⟨⟨e₁', he₁', hdom⟩, _⟩ := hn
      rw [Part.mem_unique he₁ he₁'] at hdiv
      exact (hdiv hdom).elim
  | succ m ih =>
    cases n with
    | zero =>
      obtain ⟨⟨e₁, he₁, hdom⟩, _⟩ := hm
      obtain ⟨⟨e₁', he₁', hdiv⟩, _⟩ := hn
      rw [Part.mem_unique he₁ he₁'] at hdom
      exact (hdiv hdom).elim
    | succ n =>
      obtain ⟨_, ⟨e₂, he₂, hm'⟩⟩ := hm
      obtain ⟨_, ⟨e₂', he₂', hn'⟩⟩ := hn
      rw [Part.mem_unique he₂ he₂'] at hm'
      obtain ⟨b, hb, hmb⟩ := hm' 0
      obtain ⟨b', hb', hnb'⟩ := hn' 0
      rw [Part.mem_unique hb hb'] at hmb
      exact congrArg Nat.succ (ih hmb hnb')

/-- Structure morphism `sup : L I ⟶ I`, tracked by `kleeneOne.i`. -/
public noncomputable def initSup : AsmHom (liftAsm initAlg) initAlg where
  toFun s := by
    classical
    exact if hp : s.1 then s.2 ⟨hp⟩ + 1 else 0
  tracked := by
    classical
    refine ⟨kleeneOne.i, fun s r hr ↦ ⟨r, mem_kleeneOne_i r, ?_⟩⟩
    obtain ⟨e₁, he₁, hp⟩ := hr.1
    obtain ⟨e₂, he₂, hf⟩ := hr.2
    by_cases h : s.1
    · change InitRealizes (if hp : s.1 then s.2 ⟨hp⟩ + 1 else 0) r
      simp only [h, ↓reduceDIte]
      exact ⟨⟨e₁, he₁, hp.mp h⟩, ⟨e₂, he₂, fun u ↦ hf (x := ⟨h⟩) (a := u) trivial⟩⟩
    · change InitRealizes (if hp : s.1 then s.2 ⟨hp⟩ + 1 else 0) r
      simp only [h, ↓reduceDIte]
      exact ⟨⟨e₁, he₁, fun hdom ↦ h (hp.mpr hdom)⟩, ⟨e₂, he₂⟩⟩

/-- Evaluation of `initSup` when support holds. -/
public theorem initSup_of_true {s : (liftAsm initAlg).Carrier} (hp : s.1) :
    initSup s = s.2 ⟨hp⟩ + 1 := by
  classical
  change (if h : s.1 then s.2 ⟨h⟩ + 1 else 0) = _
  split_ifs
  rfl

/-- Evaluation of `initSup` when support is false. -/
public theorem initSup_of_false {s : (liftAsm initAlg).Carrier} (h : ¬s.1) :
    initSup s = 0 := by
  classical
  change (if hp : s.1 then s.2 ⟨hp⟩ + 1 else 0) = _
  split_ifs
  rfl

/-- Inverse structure morphism `pred : I ⟶ L I`, tracked by `kleeneOne.i`. -/
public noncomputable def initPred : AsmHom initAlg (liftAsm initAlg) where
  toFun
    | 0 => ⟨False, { toFun := fun h ↦ h.down.elim, tracked := ⟨kleeneOne.i, fun h ↦ h.down.elim⟩ }⟩
    | n + 1 => ⟨True, AsmHom.const (asmOfProp True) n⟩
  tracked := by
    refine ⟨kleeneOne.i, fun n r hr ↦ ⟨r, mem_kleeneOne_i r, ?_⟩⟩
    cases n with
    | zero =>
      obtain ⟨⟨e₁, he₁, hdiv⟩, ⟨e₂, he₂⟩⟩ := hr
      exact ⟨⟨e₁, he₁, iff_of_false not_false hdiv⟩, ⟨e₂, he₂, fun h ↦ h.down.elim⟩⟩
    | succ n =>
      obtain ⟨⟨e₁, he₁, hdom⟩, ⟨e₂, he₂, hf⟩⟩ := hr
      refine ⟨⟨e₁, he₁, iff_of_true trivial hdom⟩, ⟨e₂, he₂, fun _ u _ ↦ ?_⟩⟩
      obtain ⟨b, hb, hbn⟩ := hf u
      refine ⟨b, hb, ?_⟩
      rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
      exact hbn

/-- The `Endofunctor.Algebra liftFunctor` object `(I, initSup)`. -/
public noncomputable abbrev initAlgObj : Endofunctor.Algebra liftFunctor where
  a := initAlg
  str := initSup

/-- Empty-domain morphism `asmOfProp False ⟶ A`. -/
private noncomputable def asmFalseHom (A : Assembly.{0, 0} kleeneOne) :
    AsmHom (asmOfProp False) A where
  toFun h := h.down.elim
  tracked := ⟨kleeneOne.i, fun h ↦ h.down.elim⟩

/-- Recursive carrier map `ℕ → Y.a.Carrier` for the initial `L`-algebra morphism. -/
private noncomputable def initFoldFn {X : Assembly.{0, 0} kleeneOne}
    (α : AsmHom (liftAsm X) X) : ℕ → X.Carrier
  | 0 => α ⟨False, asmFalseHom X⟩
  | n + 1 => α ⟨True, AsmHom.const (asmOfProp True) (initFoldFn α n)⟩

/-- **Initiality of `I`** (`main.tex:1589-1593`): `initAlgObj` is an initial object in
`Endofunctor.Algebra liftFunctor`. -/
public noncomputable def initAlg_isInitial : Limits.IsInitial initAlgObj := by
  refine Limits.IsInitial.ofUniqueHom
    (fun Y ↦
      let α : AsmHom (liftAsm Y.a) Y.a := Y.str
      have hfoldTracked : ∃ e : ℕ, Tracks (X := initAlg) (Y := Y.a) e (initFoldFn α) := by
        obtain ⟨eα, heα⟩ := α.tracked
        let tFold : Term ℕ 2 :=
          .app (.const eα)
            (.app (.app (.const (PCA.pairComb kleeneOne))
              (.app (.const (PCA.fst kleeneOne)) (.var 1)))
              (.app (.app (.const (PCA.compComb kleeneOne)) (.var 0))
                (.app (.const (PCA.snd kleeneOne)) (.var 1))))
        let eFold := PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tFold)
        refine ⟨eFold, fun n r hr ↦ ?_⟩
        induction n generalizing r with
        | zero =>
          obtain ⟨⟨e₁, he₁, hdiv⟩, ⟨e₂, he₂⟩⟩ := hr
          let s₀ : (liftAsm Y.a).Carrier := ⟨False, asmFalseHom Y.a⟩
          have hs₀R : (liftAsm Y.a).realizes s₀
              (PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne eFold e₂)) :=
            ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, iff_of_false not_false hdiv⟩,
              ⟨PCA.compVal kleeneOne eFold e₂, mem_kleeneOne_snd_pair _ _,
                fun h ↦ h.down.elim⟩⟩
          obtain ⟨b, hb, hbR⟩ := heα hs₀R
          refine ⟨b, ?_, hbR⟩
          dsimp only [eFold]
          rw [app_fixVal_lam₂]
          simp only [tFold, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
            Matrix.cons_val_one, ap_some_some]
          exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eα)
            (PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne eFold e₂) he₁
              (mem_kleeneOne_compComb_left eFold e₂ he₂))
            hb
        | succ n ih =>
          obtain ⟨⟨e₁, he₁, hdom⟩, ⟨e₂, he₂, hrn⟩⟩ := hr
          let s₁ : (liftAsm Y.a).Carrier := ⟨True, AsmHom.const (asmOfProp True) (initFoldFn α n)⟩
          have hs₁R : (liftAsm Y.a).realizes s₁
              (PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne eFold e₂)) := by
            refine ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, iff_of_true trivial hdom⟩,
              ⟨PCA.compVal kleeneOne eFold e₂, mem_kleeneOne_snd_pair _ _, fun _ u _ ↦ ?_⟩⟩
            obtain ⟨b, hb, hbn⟩ := hrn u
            obtain ⟨y, hy, hyR⟩ := ih b hbn
            refine ⟨y, ?_, ?_⟩
            · rw [PCA.app_compVal]
              exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eFold) hb hy
            · rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
              exact hyR
          obtain ⟨b, hb, hbR⟩ := heα hs₁R
          refine ⟨b, ?_, hbR⟩
          dsimp only [eFold]
          rw [app_fixVal_lam₂]
          simp only [tFold, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
            Matrix.cons_val_one, ap_some_some]
          exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eα)
            (PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne eFold e₂) he₁
              (mem_kleeneOne_compComb_left eFold e₂ he₂))
            hb
      let foldHom : AsmHom initAlg Y.a := { toFun := initFoldFn α, tracked := hfoldTracked }
      { f := foldHom
        h := by
          apply AsmHom.ext
          funext s
          change AsmHom.comp α (liftMap foldHom) s = AsmHom.comp foldHom initSup s
          rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply]
          by_cases hp : s.1
          · rw [initSup_of_true hp]
            change α ⟨s.1, AsmHom.comp foldHom s.2⟩ =
              α ⟨True, AsmHom.const (asmOfProp True) (initFoldFn α (s.2 ⟨hp⟩))⟩
            congr 1
            refine liftAsm_ext (propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩) fun hx _ ↦ ?_
            change (AsmHom.comp foldHom s.2) ⟨hx⟩ = _
            rw [AsmHom.comp_apply, AsmHom.const_apply]
            rfl
          · rw [initSup_of_false hp]
            change α ⟨s.1, AsmHom.comp foldHom s.2⟩ = α ⟨False, asmFalseHom Y.a⟩
            congr 1
            refine liftAsm_ext (propext ⟨fun hx ↦ hp hx, False.elim⟩) fun hx _ ↦ (hp hx).elim })
    (fun Y m ↦ by
      let α : AsmHom (liftAsm Y.a) Y.a := Y.str
      let mf : AsmHom initAlg Y.a := m.f
      apply Endofunctor.Algebra.Hom.ext
      apply AsmHom.ext
      funext n
      change mf n = initFoldFn α n
      induction n with
      | zero =>
        let s₀ : (liftAsm initAlg).Carrier := ⟨False, asmFalseHom initAlg⟩
        have hm := congrArg (fun (g : AsmHom (liftAsm initAlg) Y.a) ↦ g s₀) m.h
        change AsmHom.comp α (liftMap mf) s₀ = AsmHom.comp mf initSup s₀ at hm
        rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply, initSup_of_false not_false] at hm
        rw [← hm]
        change α ⟨False, AsmHom.comp mf (asmFalseHom initAlg)⟩ = α ⟨False, asmFalseHom Y.a⟩
        congr 1
        refine liftAsm_ext rfl fun hx _ ↦ hx.elim
      | succ n ih =>
        let s₁ : (liftAsm initAlg).Carrier := ⟨True, AsmHom.const (asmOfProp True) n⟩
        have hm := congrArg (fun (g : AsmHom (liftAsm initAlg) Y.a) ↦ g s₁) m.h
        change AsmHom.comp α (liftMap mf) s₁ = AsmHom.comp mf initSup s₁ at hm
        rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply, initSup_of_true trivial] at hm
        have hval : s₁.2 ⟨trivial⟩ = n :=
          AsmHom.const_apply (Y := initAlg) (asmOfProp True) n ⟨trivial⟩
        rw [hval] at hm
        rw [← hm]
        change α ⟨True, AsmHom.comp mf (AsmHom.const (asmOfProp True) n)⟩ =
          α ⟨True, AsmHom.const (asmOfProp True) (initFoldFn α n)⟩
        congr 1
        refine liftAsm_ext rfl fun hx _ ↦ ?_
        change (AsmHom.comp mf (AsmHom.const (asmOfProp True) n)) ⟨hx⟩ = _
        rw [AsmHom.comp_apply, AsmHom.const_apply, AsmHom.const_apply]
        exact ih)

/-! ## Final `L`-Coalgebra `F` (`main.tex:1589-1596`) -/

/-- Step-indexed realizability approximation for the final `L`-coalgebra `F`
(carrier `Option ℕ`, where `some n` represents finite `n` and `none` represents `∞`). -/
@[expose]
public def FinalStep : ℕ → Option ℕ → ℕ → Prop
  | 0, _, _ => True
  | _ + 1, some 0, r =>
      (∃ e₁, e₁ ∈ kleeneOne.app (PCA.fst kleeneOne) r ∧ ¬(kleeneOne.app e₁ 0).Dom) ∧
      (∃ e₂, e₂ ∈ kleeneOne.app (PCA.snd kleeneOne) r)
  | k + 1, some (n + 1), r =>
      (∃ e₁, e₁ ∈ kleeneOne.app (PCA.fst kleeneOne) r ∧ (kleeneOne.app e₁ 0).Dom) ∧
      (∃ e₂, e₂ ∈ kleeneOne.app (PCA.snd kleeneOne) r ∧
        ∀ u, ∃ b, b ∈ kleeneOne.app e₂ u ∧ FinalStep k (some n) b)
  | k + 1, none, r =>
      (∃ e₁, e₁ ∈ kleeneOne.app (PCA.fst kleeneOne) r ∧ (kleeneOne.app e₁ 0).Dom) ∧
      (∃ e₂, e₂ ∈ kleeneOne.app (PCA.snd kleeneOne) r ∧
        ∀ u, ∃ b, b ∈ kleeneOne.app e₂ u ∧ FinalStep k none b)

/-- Realizability relation for the final `L`-coalgebra `F` (`∀ k, FinalStep k x r`). -/
@[expose]
public def FinalRealizes (x : Option ℕ) (r : ℕ) : Prop :=
  ∀ k : ℕ, FinalStep k x r

/-- On finite elements `some n`, `FinalRealizes` coincides with `InitRealizes`. -/
public theorem finalRealizes_some_iff (n r : ℕ) :
    FinalRealizes (some n) r ↔ InitRealizes n r := by
  constructor
  · intro h
    induction n generalizing r with
    | zero => exact h 1
    | succ n ih =>
      obtain ⟨h1, ⟨e₂, he₂, _⟩⟩ := h 1
      refine ⟨h1, e₂, he₂, fun u ↦ ?_⟩
      obtain ⟨_, ⟨e₂', he₂', h2⟩⟩ := h 2
      rw [Part.mem_unique he₂' he₂] at h2
      obtain ⟨b, hb, _⟩ := h2 u
      refine ⟨b, hb, ih b fun k ↦ ?_⟩
      obtain ⟨_, ⟨e₂k, he₂k, hk⟩⟩ := h (k + 1)
      rw [Part.mem_unique he₂k he₂] at hk
      obtain ⟨b', hb', hbk⟩ := hk u
      rwa [Part.mem_unique hb' hb] at hbk
  · intro h k
    induction k generalizing n r with
    | zero => trivial
    | succ k ih =>
      cases n with
      | zero => exact h
      | succ n =>
        obtain ⟨h1, ⟨e₂, he₂, h2⟩⟩ := h
        exact ⟨h1, e₂, he₂, fun u ↦
          let ⟨b, hb, hbn⟩ := h2 u
          ⟨b, hb, ih n b hbn⟩⟩

/-- Unfolding characterization of `FinalRealizes none r`. -/
public theorem finalRealizes_none_iff (r : ℕ) :
    FinalRealizes none r ↔
      (∃ e₁, e₁ ∈ kleeneOne.app (PCA.fst kleeneOne) r ∧ (kleeneOne.app e₁ 0).Dom) ∧
      (∃ e₂, e₂ ∈ kleeneOne.app (PCA.snd kleeneOne) r ∧
        ∀ u, ∃ b, b ∈ kleeneOne.app e₂ u ∧ FinalRealizes none b) := by
  constructor
  · intro h
    obtain ⟨h1, ⟨e₂, he₂, _⟩⟩ := h 1
    refine ⟨h1, e₂, he₂, fun u ↦ ?_⟩
    obtain ⟨_, ⟨e₂', he₂', h2⟩⟩ := h 2
    rw [Part.mem_unique he₂' he₂] at h2
    obtain ⟨b, hb, _⟩ := h2 u
    refine ⟨b, hb, fun k ↦ ?_⟩
    obtain ⟨_, ⟨e₂k, he₂k, hk⟩⟩ := h (k + 1)
    rw [Part.mem_unique he₂k he₂] at hk
    obtain ⟨b', hb', hbk⟩ := hk u
    rwa [Part.mem_unique hb' hb] at hbk
  · rintro ⟨h1, ⟨e₂, he₂, h2⟩⟩ k
    cases k with
    | zero => trivial
    | succ k =>
      exact ⟨h1, e₂, he₂, fun u ↦
        let ⟨b, hb, hbn⟩ := h2 u
        ⟨b, hb, hbn k⟩⟩

/-- Canonical infinite realizer `r_∞` of `none : F`, built with `PCA.fixVal`. -/
public noncomputable def finalInftyRealizer : ℕ :=
  let tInfty : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne)) (.const kleeneOne.i)) (.var 0)
  let fInfty := PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tInfty)
  PCA.pair kleeneOne kleeneOne.i fInfty

/-- `finalInftyRealizer` realizes `none` (`∞`) in `finalCoalg`. -/
public theorem finalRealizes_infty : FinalRealizes none finalInftyRealizer := by
  let tInfty : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne)) (.const kleeneOne.i)) (.var 0)
  let fInfty := PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tInfty)
  have hfApp : ∀ u : ℕ, kleeneOne.app fInfty u = Part.some finalInftyRealizer := by
    intro u
    change kleeneOne.app (PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tInfty)) u = _
    rw [app_fixVal_lam₂]
    simp only [tInfty, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
    exact PCA.ap_pairComb kleeneOne kleeneOne.i fInfty
  intro k
  induction k with
  | zero => trivial
  | succ k ih =>
    exact ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
      ⟨fInfty, mem_kleeneOne_snd_pair _ _,
        fun u ↦ ⟨finalInftyRealizer, by rw [hfApp u]; exact Part.mem_some _, ih⟩⟩⟩

/-- The assembly `F` carrying the final `L`-coalgebra (`main.tex:1589-1593`). -/
public abbrev finalCoalg : Assembly.{0, 0} kleeneOne where
  Carrier := Option ℕ
  realizes := FinalRealizes
  realizes_nonempty
    | some n =>
        let ⟨r, hr⟩ := exists_initRealizes n
        ⟨r, (finalRealizes_some_iff n r).mpr hr⟩
    | none => ⟨finalInftyRealizer, finalRealizes_infty⟩

/-- Auxiliary uniqueness for finite elements of `finalCoalg`. -/
private theorem finalCoalg_unique_some :
    ∀ (n : ℕ) {y : Option ℕ} {r : ℕ},
      FinalRealizes (some n) r → FinalRealizes y r → y = some n
  | 0, some 0, _, _, _ => rfl
  | 0, some (m + 1), r, h0, hm => by
      obtain ⟨⟨e₁, he₁, hdiv⟩, _⟩ := h0 1
      obtain ⟨⟨e₁', he₁', hdom⟩, _⟩ := hm 1
      rw [Part.mem_unique he₁ he₁'] at hdiv
      exact (hdiv hdom).elim
  | 0, none, r, h0, hinf => by
      obtain ⟨⟨e₁, he₁, hdiv⟩, _⟩ := h0 1
      obtain ⟨⟨e₁', he₁', hdom⟩, _⟩ := hinf 1
      rw [Part.mem_unique he₁ he₁'] at hdiv
      exact (hdiv hdom).elim
  | n + 1, some 0, r, hn, h0 => by
      obtain ⟨⟨e₁, he₁, hdom⟩, _⟩ := hn 1
      obtain ⟨⟨e₁', he₁', hdiv⟩, _⟩ := h0 1
      rw [Part.mem_unique he₁ he₁'] at hdom
      exact (hdiv hdom).elim
  | n + 1, some (m + 1), r, hn, hm => by
      rw [finalRealizes_some_iff] at hn hm
      obtain ⟨_, ⟨e₂, he₂, h2n⟩⟩ := hn
      obtain ⟨_, ⟨e₂', he₂', h2m⟩⟩ := hm
      rw [Part.mem_unique he₂ he₂'] at h2n
      obtain ⟨b, hb, hbn⟩ := h2n 0
      obtain ⟨b', hb', hbm⟩ := h2m 0
      rw [Part.mem_unique hb hb'] at hbn
      have heq := finalCoalg_unique_some n ((finalRealizes_some_iff n b').mpr hbn)
        ((finalRealizes_some_iff m b').mpr hbm)
      cases heq
      rfl
  | n + 1, none, r, hn, hinf => by
      rw [finalRealizes_some_iff] at hn
      rw [finalRealizes_none_iff] at hinf
      obtain ⟨_, ⟨e₂, he₂, h2n⟩⟩ := hn
      obtain ⟨_, ⟨e₂', he₂', h2i⟩⟩ := hinf
      rw [Part.mem_unique he₂ he₂'] at h2n
      obtain ⟨b, hb, hbn⟩ := h2n 0
      obtain ⟨b', hb', hbi⟩ := h2i 0
      rw [Part.mem_unique hb hb'] at hbn
      have heq := finalCoalg_unique_some n ((finalRealizes_some_iff n b').mpr hbn) hbi
      cases heq

/-- `finalCoalg` is a modest set (hence lies in `U = universeOfPERs kleeneOne`). -/
public theorem finalCoalg_isModest : IsModest finalCoalg := by
  intro x y r hx hy
  cases x with
  | some n => exact (finalCoalg_unique_some n hx hy).symm
  | none =>
    cases y with
    | some m => exact finalCoalg_unique_some m hy hx
    | none => rfl

/-- Structure morphism `out : F ⟶ L F`, tracked by `kleeneOne.i`. -/
public noncomputable def finalOut : AsmHom finalCoalg (liftAsm finalCoalg) where
  toFun
    | some 0 =>
        ⟨False, { toFun := fun h ↦ h.down.elim, tracked := ⟨kleeneOne.i, fun h ↦ h.down.elim⟩ }⟩
    | some (n + 1) => ⟨True, AsmHom.const (asmOfProp True) (some n)⟩
    | none => ⟨True, AsmHom.const (asmOfProp True) none⟩
  tracked := by
    refine ⟨kleeneOne.i, fun x r hr ↦ ⟨r, mem_kleeneOne_i r, ?_⟩⟩
    cases x with
    | some n =>
      change FinalRealizes (some n) r at hr
      rw [finalRealizes_some_iff] at hr
      cases n with
      | zero =>
        obtain ⟨⟨e₁, he₁, hdiv⟩, ⟨e₂, he₂⟩⟩ := hr
        exact ⟨⟨e₁, he₁, iff_of_false not_false hdiv⟩, ⟨e₂, he₂, fun h ↦ h.down.elim⟩⟩
      | succ n =>
        obtain ⟨⟨e₁, he₁, hdom⟩, ⟨e₂, he₂, hf⟩⟩ := hr
        refine ⟨⟨e₁, he₁, iff_of_true trivial hdom⟩, ⟨e₂, he₂, fun _ u _ ↦ ?_⟩⟩
        obtain ⟨b, hb, hbn⟩ := hf u
        refine ⟨b, hb, ?_⟩
        rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
        exact (finalRealizes_some_iff n b).mpr hbn
    | none =>
      change FinalRealizes none r at hr
      rw [finalRealizes_none_iff] at hr
      obtain ⟨⟨e₁, he₁, hdom⟩, ⟨e₂, he₂, hf⟩⟩ := hr
      refine ⟨⟨e₁, he₁, iff_of_true trivial hdom⟩, ⟨e₂, he₂, fun _ u _ ↦ ?_⟩⟩
      obtain ⟨b, hb, hbn⟩ := hf u
      refine ⟨b, hb, ?_⟩
      rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
      exact hbn

/-- Inverse structure morphism `in : L F ⟶ F`, tracked by `kleeneOne.i`. -/
public noncomputable def finalIn : AsmHom (liftAsm finalCoalg) finalCoalg where
  toFun s := by
    classical
    exact if hp : s.1 then
      match s.2 ⟨hp⟩ with
      | some n => some (n + 1)
      | none => none
      else some 0
  tracked := by
    classical
    refine ⟨kleeneOne.i, fun s r hr ↦ ⟨r, mem_kleeneOne_i r, ?_⟩⟩
    obtain ⟨e₁, he₁, hp⟩ := hr.1
    obtain ⟨e₂, he₂, hf⟩ := hr.2
    by_cases h : s.1
    · change FinalRealizes (if hp : s.1 then
        match s.2 ⟨hp⟩ with | some n => some (n + 1) | none => none
        else some 0) r
      simp only [h, ↓reduceDIte]
      cases hval : s.2 ⟨h⟩ with
      | some n =>
        rw [finalRealizes_some_iff]
        refine ⟨⟨e₁, he₁, hp.mp h⟩, ⟨e₂, he₂, fun u ↦ ?_⟩⟩
        obtain ⟨b, hb, hbr⟩ := hf (x := ⟨h⟩) (a := u) trivial
        rw [AsmHom.toFun_eq_coe, hval] at hbr
        exact ⟨b, hb, (finalRealizes_some_iff n b).mp hbr⟩
      | none =>
        rw [finalRealizes_none_iff]
        refine ⟨⟨e₁, he₁, hp.mp h⟩, ⟨e₂, he₂, fun u ↦ ?_⟩⟩
        obtain ⟨b, hb, hbr⟩ := hf (x := ⟨h⟩) (a := u) trivial
        rw [AsmHom.toFun_eq_coe, hval] at hbr
        exact ⟨b, hb, hbr⟩
    · change FinalRealizes (if hp : s.1 then
        match s.2 ⟨hp⟩ with | some n => some (n + 1) | none => none
        else some 0) r
      simp only [h, ↓reduceDIte, finalRealizes_some_iff]
      exact ⟨⟨e₁, he₁, fun hdom ↦ h (hp.mpr hdom)⟩, ⟨e₂, he₂⟩⟩

/-- Evaluation of `finalIn` when support holds. -/
public theorem finalIn_of_true {s : (liftAsm finalCoalg).Carrier} (hp : s.1) :
    finalIn s = match s.2 ⟨hp⟩ with | some n => some (n + 1) | none => none := by
  classical
  change (if h : s.1 then
    match s.2 ⟨h⟩ with | some n => some (n + 1) | none => none else some 0) = _
  split_ifs
  rfl

/-- Evaluation of `finalIn` when support is false. -/
public theorem finalIn_of_false {s : (liftAsm finalCoalg).Carrier} (h : ¬s.1) :
    finalIn s = some 0 := by
  classical
  change (if hp : s.1 then
    match s.2 ⟨hp⟩ with | some n => some (n + 1) | none => none else some 0) = _
  split_ifs
  rfl

/-- Iterated coalgebra step used to define the unique coalgebra morphism into `F`. -/
private noncomputable def coalgIter {X : Assembly.{0, 0} kleeneOne}
    (γ : AsmHom X (liftAsm X)) : ℕ → X.Carrier → Option X.Carrier
  | 0, x => some x
  | k + 1, x => by
      classical
      exact match coalgIter γ k x with
        | none => none
        | some y => if hp : (γ y).1 then some ((γ y).2 ⟨hp⟩) else none

private theorem coalgIter_succ_eq {X : Assembly.{0, 0} kleeneOne}
    (γ : AsmHom X (liftAsm X)) (x : X.Carrier) (hp : (γ x).1) :
    ∀ k : ℕ, coalgIter γ (k + 1) x = coalgIter γ k ((γ x).2 ⟨hp⟩)
  | 0 => by
      classical
      change (if h : (γ x).1 then some ((γ x).2 ⟨h⟩) else none) = _
      split_ifs
      rfl
  | k + 1 => by
      classical
      change (match coalgIter γ (k + 1) x with
        | none => none
        | some y => if h : (γ y).1 then some ((γ y).2 ⟨h⟩) else none) = _
      rw [coalgIter_succ_eq γ x hp k]
      rfl

/-- Unique set-theoretic unfolding map `X → Option ℕ` of an `L`-coalgebra `(X, γ)`. -/
private noncomputable def coalgUnfoldFn {X : Assembly.{0, 0} kleeneOne}
    (γ : AsmHom X (liftAsm X)) (x : X.Carrier) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, coalgIter γ (n + 1) x = none then some (Nat.find h) else none

private theorem coalgUnfoldFn_of_not {X : Assembly.{0, 0} kleeneOne}
    (γ : AsmHom X (liftAsm X)) {x : X.Carrier} (h : ¬(γ x).1) :
    coalgUnfoldFn γ x = some 0 := by
  classical
  have h0 : coalgIter γ 1 x = none := by
    change (if hp : (γ x).1 then some ((γ x).2 ⟨hp⟩) else none) = none
    split_ifs
    rfl
  have hex : ∃ n : ℕ, coalgIter γ (n + 1) x = none := ⟨0, h0⟩
  change (if h' : _ then some (Nat.find h') else none) = _
  split_ifs
  congr 1
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)

private theorem coalgUnfoldFn_of_true {X : Assembly.{0, 0} kleeneOne}
    (γ : AsmHom X (liftAsm X)) {x : X.Carrier} (hp : (γ x).1) :
    coalgUnfoldFn γ x =
      match coalgUnfoldFn γ ((γ x).2 ⟨hp⟩) with
      | some n => some (n + 1)
      | none => none := by
  classical
  have h1 : coalgIter γ 1 x = some ((γ x).2 ⟨hp⟩) := by
    change (if h : (γ x).1 then some ((γ x).2 ⟨h⟩) else none) = _
    split_ifs
    rfl
  by_cases hsub : ∃ n : ℕ, coalgIter γ (n + 1) ((γ x).2 ⟨hp⟩) = none
  · have hex : ∃ m : ℕ, coalgIter γ (m + 1) x = none := by
      obtain ⟨n, hn⟩ := hsub
      exact ⟨n + 1, by rw [coalgIter_succ_eq γ x hp (n + 1)]; exact hn⟩
    change (if h' : _ then some (Nat.find h') else none) =
      match (if h'' : _ then some (Nat.find h'') else none) with
      | some n => some (n + 1) | none => none
    simp only [hex, hsub, ↓reduceDIte]
    congr 1
    apply Nat.le_antisymm
    · exact Nat.find_min' hex (by
        rw [coalgIter_succ_eq γ x hp]
        exact Nat.find_spec hsub)
    · have hspec := Nat.find_spec hex
      cases hm : Nat.find hex with
      | zero =>
        rw [hm] at hspec
        simp [h1] at hspec
      | succ k =>
        rw [hm, coalgIter_succ_eq γ x hp] at hspec
        exact Nat.succ_le_succ (Nat.find_min' hsub hspec)
  · have hnot : ¬∃ m : ℕ, coalgIter γ (m + 1) x = none := by
      rintro ⟨m, hm⟩
      cases m with
      | zero => simp [h1] at hm
      | succ k =>
        rw [coalgIter_succ_eq γ x hp] at hm
        exact hsub ⟨k, hm⟩
    change (if h' : _ then some (Nat.find h') else none) =
      match (if h'' : _ then some (Nat.find h'') else none) with
      | some n => some (n + 1) | none => none
    simp only [hnot, hsub, ↓reduceDIte]

/-- The `Endofunctor.Coalgebra liftFunctor` object `(F, finalOut)`. -/
public noncomputable abbrev finalCoalgObj : Endofunctor.Coalgebra liftFunctor where
  V := finalCoalg
  str := finalOut

/-- Helper projection extracting the value of a `liftAsm` element when support holds. -/
private noncomputable def liftValOpt {A : Assembly.{0, 0} kleeneOne}
    (s : (liftAsm A).Carrier) : Option A.Carrier := by
  classical
  exact if hp : s.1 then some (s.2 ⟨hp⟩) else none

private theorem liftValOpt_of_true {A : Assembly.{0, 0} kleeneOne}
    {s : (liftAsm A).Carrier} (hp : s.1) :
    liftValOpt s = some (s.2 ⟨hp⟩) := by
  classical
  change (if h : s.1 then some (s.2 ⟨h⟩) else none) = _
  split_ifs
  rfl

/-- **Finality of `F`** (`main.tex:1589-1593`): `finalCoalgObj` is a terminal object in
`Endofunctor.Coalgebra liftFunctor`. -/
public noncomputable def finalCoalg_isTerminal : Limits.IsTerminal finalCoalgObj := by
  refine Limits.IsTerminal.ofUniqueHom
    (fun Y ↦
      let γ : AsmHom Y.V (liftAsm Y.V) := Y.str
      have hUnfoldTracked : ∃ e : ℕ, Tracks (X := Y.V) (Y := finalCoalg) e (coalgUnfoldFn γ) := by
        obtain ⟨eγ, heγ⟩ := γ.tracked
        let tUnf : Term ℕ 2 :=
          .app (.app (.const (PCA.pairComb kleeneOne))
            (.app (.const (PCA.fst kleeneOne)) (.app (.const eγ) (.var 1))))
            (.app (.app (.const (PCA.compComb kleeneOne)) (.var 0))
              (.app (.const (PCA.snd kleeneOne)) (.app (.const eγ) (.var 1))))
        let eUnf := PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tUnf)
        have hStep : ∀ (k : ℕ) (x : Y.V.Carrier) (a : ℕ), Y.V.realizes x a →
            ∃ r : ℕ, r ∈ kleeneOne.app eUnf a ∧ FinalStep k (coalgUnfoldFn γ x) r := by
          intro k
          induction k with
          | zero =>
            intro x a ha
            obtain ⟨rγ, hrγ, hγR⟩ := heγ ha
            obtain ⟨e₁, he₁, _⟩ := hγR.1
            obtain ⟨e₂, he₂, _⟩ := hγR.2
            refine ⟨PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne eUnf e₂), ?_, trivial⟩
            dsimp only [eUnf]
            rw [app_fixVal_lam₂]
            simp only [tUnf, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
              Matrix.cons_val_one, ap_some_some]
            exact PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne eUnf e₂)
              (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hrγ he₁)
              (mem_kleeneOne_compComb_left eUnf e₂
                (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hrγ he₂))
          | succ k ih =>
            intro x a ha
            obtain ⟨rγ, hrγ, hγR⟩ := heγ ha
            obtain ⟨e₁, he₁, hp⟩ := hγR.1
            obtain ⟨e₂, he₂, hf⟩ := hγR.2
            refine ⟨PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne eUnf e₂), ?_, ?_⟩
            · dsimp only [eUnf]
              rw [app_fixVal_lam₂]
              simp only [tUnf, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
                Matrix.cons_val_one, ap_some_some]
              exact PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne eUnf e₂)
                (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hrγ he₁)
                (mem_kleeneOne_compComb_left eUnf e₂
                  (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hrγ he₂))
            · by_cases h : (γ x).1
              · rw [coalgUnfoldFn_of_true γ h]
                cases hsub : coalgUnfoldFn γ ((γ x).2 ⟨h⟩) with
                | some n =>
                  refine ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, hp.mp h⟩,
                    ⟨PCA.compVal kleeneOne eUnf e₂, mem_kleeneOne_snd_pair _ _, fun u ↦ ?_⟩⟩
                  obtain ⟨a', ha', ha'R⟩ := hf (x := ⟨h⟩) (a := u) trivial
                  obtain ⟨r', hr', hStep'⟩ := ih _ _ ha'R
                  change FinalStep k (coalgUnfoldFn γ ((γ x).2 ⟨h⟩)) r' at hStep'
                  rw [hsub] at hStep'
                  refine ⟨r', ?_, hStep'⟩
                  rw [PCA.app_compVal]
                  exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eUnf) ha' hr'
                | none =>
                  refine ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, hp.mp h⟩,
                    ⟨PCA.compVal kleeneOne eUnf e₂, mem_kleeneOne_snd_pair _ _, fun u ↦ ?_⟩⟩
                  obtain ⟨a', ha', ha'R⟩ := hf (x := ⟨h⟩) (a := u) trivial
                  obtain ⟨r', hr', hStep'⟩ := ih _ _ ha'R
                  change FinalStep k (coalgUnfoldFn γ ((γ x).2 ⟨h⟩)) r' at hStep'
                  rw [hsub] at hStep'
                  refine ⟨r', ?_, hStep'⟩
                  rw [PCA.app_compVal]
                  exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eUnf) ha' hr'
              · rw [coalgUnfoldFn_of_not γ h]
                exact ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, fun hdom ↦ h (hp.mpr hdom)⟩,
                  ⟨PCA.compVal kleeneOne eUnf e₂, mem_kleeneOne_snd_pair _ _⟩⟩
        refine ⟨eUnf, fun x a ha ↦ ?_⟩
        obtain ⟨r, hr, _⟩ := hStep 0 x a ha
        refine ⟨r, hr, fun k ↦ ?_⟩
        obtain ⟨r', hr', hk⟩ := hStep k x a ha
        rwa [Part.mem_unique hr' hr] at hk
      let unfHom : AsmHom Y.V finalCoalg :=
        { toFun := coalgUnfoldFn γ, tracked := hUnfoldTracked }
      { f := unfHom
        h := by
          apply AsmHom.ext
          funext x
          change AsmHom.comp (liftMap unfHom) γ x = AsmHom.comp finalOut unfHom x
          rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply]
          by_cases h : (γ x).1
          · have hunf := coalgUnfoldFn_of_true γ h
            change ⟨(γ x).1, AsmHom.comp unfHom (γ x).2⟩ = finalOut (coalgUnfoldFn γ x)
            rw [hunf]
            cases hsub : coalgUnfoldFn γ ((γ x).2 ⟨h⟩) with
            | some n =>
              refine liftAsm_ext (propext ⟨fun _ ↦ trivial, fun _ ↦ h⟩) fun hx _ ↦ ?_
              change (AsmHom.comp unfHom (γ x).2) ⟨hx⟩ =
                AsmHom.const (Y := finalCoalg) (asmOfProp True) (some n) ⟨trivial⟩
              rw [AsmHom.comp_apply, AsmHom.const_apply]
              exact hsub
            | none =>
              refine liftAsm_ext (propext ⟨fun _ ↦ trivial, fun _ ↦ h⟩) fun hx _ ↦ ?_
              change (AsmHom.comp unfHom (γ x).2) ⟨hx⟩ =
                AsmHom.const (Y := finalCoalg) (asmOfProp True) none ⟨trivial⟩
              rw [AsmHom.comp_apply, AsmHom.const_apply]
              exact hsub
          · have hunf := coalgUnfoldFn_of_not γ h
            change ⟨(γ x).1, AsmHom.comp unfHom (γ x).2⟩ = finalOut (coalgUnfoldFn γ x)
            rw [hunf]
            refine liftAsm_ext (propext ⟨fun hx ↦ h hx, False.elim⟩) fun hx _ ↦ (h hx).elim })
    (fun Y m ↦ by
      let γ : AsmHom Y.V (liftAsm Y.V) := Y.str
      let mf : AsmHom Y.V finalCoalg := m.f
      apply Endofunctor.Coalgebra.Hom.ext
      apply AsmHom.ext
      funext x
      have hKey : ∀ (k : ℕ) (z : Y.V.Carrier),
          mf z = some k ↔ coalgUnfoldFn γ z = some k := by
        intro k
        induction k with
        | zero =>
          intro z
          have hm := congrArg (fun (g : AsmHom Y.V (liftAsm finalCoalg)) ↦ (g z).1) m.h
          change (AsmHom.comp (liftMap mf) γ z).1 = (AsmHom.comp finalOut mf z).1 at hm
          rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply] at hm
          constructor
          · intro hz
            rw [hz] at hm
            have hnot : ¬(γ z).1 := by rw [hm]; exact not_false
            exact coalgUnfoldFn_of_not γ hnot
          · intro hunf
            by_cases h : (γ z).1
            · rw [coalgUnfoldFn_of_true γ h] at hunf
              cases hsub : coalgUnfoldFn γ ((γ z).2 ⟨h⟩) <;> rw [hsub] at hunf <;> cases hunf
            · cases hmz : mf z with
              | none =>
                rw [hmz] at hm
                exact (h (by rw [hm]; trivial)).elim
              | some n =>
                cases n with
                | zero => rfl
                | succ n =>
                  rw [hmz] at hm
                  exact (h (by rw [hm]; trivial)).elim
        | succ k ih =>
          intro z
          have hm := congrArg (fun (g : AsmHom Y.V (liftAsm finalCoalg)) ↦ g z) m.h
          change AsmHom.comp (liftMap mf) γ z = AsmHom.comp finalOut mf z at hm
          rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply] at hm
          have hm1 : (γ z).1 = (finalOut (mf z)).1 := congrArg Sigma.fst hm
          constructor
          · intro hz
            rw [hz] at hm hm1
            have h : (γ z).1 := by rw [hm1]; trivial
            have hval : mf ((γ z).2 ⟨h⟩) = some k := by
              have h2 := congrArg liftValOpt hm
              rw [liftValOpt_of_true (s := ⟨(γ z).1, AsmHom.comp mf (γ z).2⟩) h,
                liftValOpt_of_true (s := finalOut (some (k + 1))) (by trivial)] at h2
              have h2' := Option.some.inj h2
              change (AsmHom.comp mf (γ z).2) ⟨h⟩ =
                AsmHom.const (Y := finalCoalg) (asmOfProp True) (some k) ⟨trivial⟩ at h2'
              rw [AsmHom.comp_apply, AsmHom.const_apply] at h2'
              exact h2'
            rw [coalgUnfoldFn_of_true γ h, (ih _).mp hval]
          · intro hunf
            by_cases h : (γ z).1
            · rw [coalgUnfoldFn_of_true γ h] at hunf
              cases hsub : coalgUnfoldFn γ ((γ z).2 ⟨h⟩) with
              | none => simp [hsub] at hunf
              | some n =>
                rw [hsub] at hunf
                have hnk : n = k := Nat.succ.inj (Option.some.inj hunf)
                subst hnk
                have hmf : mf ((γ z).2 ⟨h⟩) = some n := (ih _).mpr hsub
                cases hmz : mf z with
                | none =>
                  rw [hmz] at hm
                  have h2 := congrArg liftValOpt hm
                  rw [liftValOpt_of_true (s := ⟨(γ z).1, AsmHom.comp mf (γ z).2⟩) h,
                    liftValOpt_of_true (s := finalOut none) (by trivial)] at h2
                  have h2' := Option.some.inj h2
                  change (AsmHom.comp mf (γ z).2) ⟨h⟩ =
                    AsmHom.const (Y := finalCoalg) (asmOfProp True) none ⟨trivial⟩ at h2'
                  rw [AsmHom.comp_apply, AsmHom.const_apply, hmf] at h2'
                  cases h2'
                | some j =>
                  cases j with
                  | zero =>
                    rw [hmz] at hm1
                    change (γ z).1 = False at hm1
                    have hF : False := by rw [← hm1]; exact h
                    exact hF.elim
                  | succ j =>
                    rw [hmz] at hm
                    have h2 := congrArg liftValOpt hm
                    rw [liftValOpt_of_true (s := ⟨(γ z).1, AsmHom.comp mf (γ z).2⟩) h,
                      liftValOpt_of_true (s := finalOut (some (j + 1))) (by trivial)] at h2
                    have h2' := Option.some.inj h2
                    change (AsmHom.comp mf (γ z).2) ⟨h⟩ =
                      AsmHom.const (Y := finalCoalg) (asmOfProp True) (some j) ⟨trivial⟩ at h2'
                    rw [AsmHom.comp_apply, AsmHom.const_apply, hmf] at h2'
                    rw [Option.some.inj h2']
            · rw [coalgUnfoldFn_of_not γ h] at hunf
              cases Option.some.inj hunf
      change mf x = coalgUnfoldFn γ x
      cases h1 : mf x with
      | some k => exact ((hKey k x).mp h1).symm
      | none =>
        cases h2 : coalgUnfoldFn γ x with
        | none => rfl
        | some k => exact (((hKey k x).mpr h2).symm.trans h1).symm)

/-! ## Canonical Embedding `ι : I ↪ F` and Lambek Compatibility (`main.tex:1593-1596`) -/

/-- The canonical embedding `ι : I ↪ F` sending each finite generalized natural number `n` to
itself (`some n`), tracked by `kleeneOne.i` (`main.tex:1593-1596`). -/
public noncomputable def iota : AsmHom initAlg finalCoalg where
  toFun := some
  tracked := ⟨kleeneOne.i, fun n r hr ↦
    ⟨r, mem_kleeneOne_i r, (finalRealizes_some_iff n r).mpr hr⟩⟩

/-- Evaluation of `iota`. -/
@[simp]
public theorem iota_apply (n : ℕ) : iota n = some n := by
  rfl

/-- `iota : I ↪ F` is injective. -/
public theorem iota_injective : Function.Injective iota :=
  Option.some_injective ℕ

/-- `iota` is a morphism of `L`-algebras `(I, initSup) ⟶ (F, finalIn)`. -/
public theorem iota_algebra_comm :
    liftFunctor.map iota ≫ finalIn = initSup ≫ iota := by
  apply AsmHom.ext
  funext s
  change AsmHom.comp finalIn (liftMap iota) s = AsmHom.comp iota initSup s
  rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply]
  by_cases h : s.1
  · rw [finalIn_of_true h, initSup_of_true h, iota_apply]
    change (match (AsmHom.comp iota s.2) ⟨h⟩ with | some n => some (n + 1) | none => none) = _
    rw [AsmHom.comp_apply, iota_apply]
  · rw [finalIn_of_false h, initSup_of_false h, iota_apply]

/-- `iota` is a morphism of `L`-coalgebras `(I, initPred) ⟶ (F, finalOut)`. -/
public theorem iota_coalgebra_comm :
    initPred ≫ liftFunctor.map iota = iota ≫ finalOut := by
  apply AsmHom.ext
  funext n
  change AsmHom.comp (liftMap iota) initPred n = AsmHom.comp finalOut iota n
  rw [AsmHom.comp_apply, AsmHom.comp_apply, liftMap_apply, iota_apply]
  cases n with
  | zero =>
    refine liftAsm_ext rfl fun hx _ ↦ hx.elim
  | succ n =>
    refine liftAsm_ext rfl fun hx _ ↦ ?_
    change (AsmHom.comp iota (AsmHom.const (asmOfProp True) n)) ⟨hx⟩ =
      AsmHom.const (asmOfProp True) (some n) ⟨trivial⟩
    rw [AsmHom.comp_apply, AsmHom.const_apply, AsmHom.const_apply, iota_apply]

/-- `initPred` is the Lambek inverse `Algebra.Initial.strInv initAlg_isInitial` of `initSup`. -/
public theorem initPred_eq_lambek_strInv :
    initPred = Endofunctor.Algebra.Initial.strInv initAlg_isInitial := by
  have hInv : initSup ≫ initPred = 𝟙 (liftAsm initAlg) := by
    apply AsmHom.ext
    funext s
    change AsmHom.comp initPred initSup s = AsmHom.id (liftAsm initAlg) s
    rw [AsmHom.comp_apply, AsmHom.id_apply]
    by_cases h : s.1
    · rw [initSup_of_true h]
      refine liftAsm_ext (propext ⟨fun _ ↦ h, fun _ ↦ trivial⟩) fun _ hy ↦ ?_
      change AsmHom.const (asmOfProp True) (s.2 ⟨h⟩) ⟨trivial⟩ = s.2 ⟨hy⟩
      rw [AsmHom.const_apply]
    · rw [initSup_of_false h]
      refine liftAsm_ext (propext ⟨False.elim, fun hy ↦ h hy⟩) fun hx _ ↦ hx.elim
  have hLeft : initPred ≫ initSup = 𝟙 initAlg := by
    apply AsmHom.ext
    funext n
    change AsmHom.comp initSup initPred n = AsmHom.id initAlg n
    rw [AsmHom.comp_apply, AsmHom.id_apply]
    cases n with
    | zero => exact initSup_of_false not_false
    | succ n =>
      rw [initSup_of_true trivial]
      change AsmHom.const (Y := initAlg) (asmOfProp True) n ⟨trivial⟩ + 1 = n + 1
      rw [AsmHom.const_apply]
  let hAlg : Endofunctor.Algebra.Hom initAlgObj
      ⟨liftFunctor.obj initAlgObj.a, liftFunctor.map initAlgObj.str⟩ :=
    { f := initPred
      h := by
        change liftFunctor.map initPred ≫ liftFunctor.map initSup = initSup ≫ initPred
        rw [← liftFunctor.map_comp, hLeft, liftFunctor.map_id, hInv] }
  have hUniq := initAlg_isInitial.hom_ext hAlg
    (initAlg_isInitial.to ⟨liftFunctor.obj initAlgObj.a, liftFunctor.map initAlgObj.str⟩)
  dsimp only [Endofunctor.Algebra.Initial.strInv]
  exact congrArg Endofunctor.Algebra.Hom.f hUniq

/-- `finalIn` is the Lambek inverse `Coalgebra.Terminal.strInv finalCoalg_isTerminal` of
`finalOut`. -/
public theorem finalIn_eq_lambek_strInv :
    finalIn = Endofunctor.Coalgebra.Terminal.strInv finalCoalg_isTerminal := by
  have hRight : finalOut ≫ finalIn = 𝟙 finalCoalg := by
    apply AsmHom.ext
    funext x
    change AsmHom.comp finalIn finalOut x = AsmHom.id finalCoalg x
    rw [AsmHom.comp_apply, AsmHom.id_apply]
    cases x with
    | none =>
      rw [finalIn_of_true trivial]
      change (match AsmHom.const (Y := finalCoalg) (asmOfProp True) none ⟨trivial⟩ with
        | some n => some (n + 1) | none => none) = none
      rw [AsmHom.const_apply]
    | some n =>
      cases n with
      | zero => exact finalIn_of_false not_false
      | succ n =>
        rw [finalIn_of_true trivial]
        change (match AsmHom.const (Y := finalCoalg) (asmOfProp True) (some n) ⟨trivial⟩ with
          | some k => some (k + 1) | none => none) = some (n + 1)
        rw [AsmHom.const_apply]
  have hLeft : finalIn ≫ finalOut = 𝟙 (liftAsm finalCoalg) := by
    apply AsmHom.ext
    funext s
    change AsmHom.comp finalOut finalIn s = AsmHom.id (liftAsm finalCoalg) s
    rw [AsmHom.comp_apply, AsmHom.id_apply]
    by_cases h : s.1
    · rw [finalIn_of_true h]
      cases hval : s.2 ⟨h⟩ with
      | some n =>
        refine liftAsm_ext (propext ⟨fun _ ↦ h, fun _ ↦ trivial⟩) fun _ hy ↦ ?_
        change AsmHom.const (Y := finalCoalg) (asmOfProp True) (some n) ⟨trivial⟩ = s.2 ⟨hy⟩
        rw [AsmHom.const_apply, ← hval]
      | none =>
        refine liftAsm_ext (propext ⟨fun _ ↦ h, fun _ ↦ trivial⟩) fun _ hy ↦ ?_
        change AsmHom.const (Y := finalCoalg) (asmOfProp True) none ⟨trivial⟩ = s.2 ⟨hy⟩
        rw [AsmHom.const_apply, ← hval]
    · rw [finalIn_of_false h]
      refine liftAsm_ext (propext ⟨False.elim, fun hy ↦ h hy⟩) fun hx _ ↦ hx.elim
  let hCoalg : Endofunctor.Coalgebra.Hom
      ⟨liftFunctor.obj finalCoalgObj.V, liftFunctor.map finalCoalgObj.str⟩ finalCoalgObj :=
    { f := finalIn
      h := by
        change liftFunctor.map finalOut ≫ liftFunctor.map finalIn = finalIn ≫ finalOut
        rw [← liftFunctor.map_comp, hRight, liftFunctor.map_id, hLeft] }
  have hUniq := finalCoalg_isTerminal.hom_ext hCoalg
    (finalCoalg_isTerminal.from
      ⟨liftFunctor.obj finalCoalgObj.V, liftFunctor.map finalCoalgObj.str⟩)
  dsimp only [Endofunctor.Coalgebra.Terminal.strInv]
  exact congrArg Endofunctor.Coalgebra.Hom.f hUniq

/-- **Lambek characterization of `ι` via the initial `L`-algebra** (`main.tex:1593-1596`):
`iota` equals the unique `L`-algebra morphism from `I` to `(F, strInv)` induced by Lambek's lemma.
-/
public theorem iota_eq_initial_to_final :
    iota = (initAlg_isInitial.to
      ⟨finalCoalg, Endofunctor.Coalgebra.Terminal.strInv finalCoalg_isTerminal⟩).f := by
  let hAlg : Endofunctor.Algebra.Hom initAlgObj
      ⟨finalCoalg, Endofunctor.Coalgebra.Terminal.strInv finalCoalg_isTerminal⟩ :=
    { f := iota
      h := by
        rw [← finalIn_eq_lambek_strInv]
        exact iota_algebra_comm }
  have hUniq := initAlg_isInitial.hom_ext hAlg
    (initAlg_isInitial.to
      ⟨finalCoalg, Endofunctor.Coalgebra.Terminal.strInv finalCoalg_isTerminal⟩)
  exact congrArg Endofunctor.Algebra.Hom.f hUniq

/-- **Lambek characterization of `ι` via the final `L`-coalgebra** (`main.tex:1593-1596`):
`iota` equals the unique `L`-coalgebra morphism from `(I, strInv)` to `F` induced by Lambek's lemma.
-/
public theorem iota_eq_final_from_initial :
    iota = (finalCoalg_isTerminal.from
      ⟨initAlg, Endofunctor.Algebra.Initial.strInv initAlg_isInitial⟩).f := by
  let hCoalg : Endofunctor.Coalgebra.Hom
      ⟨initAlg, Endofunctor.Algebra.Initial.strInv initAlg_isInitial⟩ finalCoalgObj :=
    { f := iota
      h := by
        rw [← initPred_eq_lambek_strInv]
        exact iota_coalgebra_comm }
  have hUniq := finalCoalg_isTerminal.hom_ext hCoalg
    (finalCoalg_isTerminal.from
      ⟨initAlg, Endofunctor.Algebra.Initial.strInv initAlg_isInitial⟩)
  exact congrArg Endofunctor.Coalgebra.Hom.f hUniq

end Papers.arxiv_2210_00758
