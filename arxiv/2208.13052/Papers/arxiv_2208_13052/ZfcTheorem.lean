module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapani Hyttinen, Jouko Väänänen, "On highly
   equivalent non-isomorphic countable models of arithmetic and set theory", arXiv:2208.13052,
   https://arxiv.org/abs/2208.13052. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13052.Defs
public import Papers.arxiv_2208_13052.KarpBackAndForth
public import Papers.arxiv_2208_13052.MainTheorem
public import PaperLib.ModelTheory.SequentialTheory.FirstOrderZFC
public import PaperLib.ModelTheory.SequentialTheory.InternalOmega
public import PaperLib.ModelTheory.SequentialTheory.ZFCModels

import PaperLib.ModelTheory.BackAndForth.PartialIsomorphism
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.FinCases

/-!
# Highly Equivalent Non-Isomorphic Countable Models of $\mathsf{ZFC}$ and Scott Height

Formalization of Theorem `\ref{zfc}`, Claim D, and Corollary 6 (`\mathsf{ZFC}` Scott heights
unbounded in `ω₁`) from Hyttinen–Väänänen, *"On highly equivalent non-isomorphic countable models
of arithmetic and set theory"* (`arXiv:2208.13052`), strictly under standard Lean axioms.

## Main declarations

- `zfcSkolemLang`, `zfcMorleyLang`, `ltStarFormula`: Skolem expansion language `L₀` of
  `Language.setTheory`, Morleyized language `L*`, and strict order formula on `ω`.
- `ZfcOmegaStar`, `zfcOmegaStarStructure`, `zfcMorleyTheory`, `zfcMorleyTheory_isShelahTheory`:
  Morleyized structure `M*` on `ω^M` and verification that `Th(M*)` is a Shelah theory.
- `ZfcDerived`, `jDerived`, `claimD_realize_iff`, `derived_models_zfcTheory`,
  `mem_range_jDerived_iff_isNat`: derived model construction from `A* ⊨ Th(M*)`, Claim D,
  satisfaction of `zfcTheory`, and `ω^{A} = range(j_A)`.
- `derived_infEquivLe_of_star`, `isEmpty_equiv_derived_of_isEmpty_equiv_star`: back-and-forth
  and non-isomorphism transfers from `A*, B*` to their derived models.
- `zfc_highly_equiv_non_isomorphic_of_wellOrder`, `zfc_highly_equiv_non_isomorphic`,
  `zfc_highly_equiv_non_isomorphic_strict`, `zfc_scottHeight_unbounded`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2208.13052`), lines 216–330.
- None in this module (`qrank < α` vs `qrank ≤ α` is recorded under `## Formalization Notes` in
  `Papers/arxiv-2208.13052/README.md`).
-/

public section

namespace Papers.arxiv_2208_13052

open FirstOrder FirstOrder.Language FirstOrder.SetTheory FirstOrder.SetTheory.ZFC
open scoped Ordinal

section FormulaHelpers
universe u v w

private lemma empty_elim_eq {α : Type*} (v : Empty → α) : v = Empty.elim := Subsingleton.elim _ _
private lemma realize_boundVar {L : Language.{u, v}} {K : Type w} [L.Structure K] {n : ℕ}
    (v : Empty → K) (xs : Fin n → K) (i : Fin n) :
    Term.realize (Sum.elim v xs) (&i : L.Term _) = xs i := rfl
private lemma comp_snoc_val {α β : Type*} {n : ℕ} (f : α → β) (xs : Fin n → α) (x : α) :
    (fun i ↦ f (Fin.snoc (α := fun _ ↦ α) xs x i)) =
      Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (xs i)) (f x) :=
  funext <| Fin.lastCases (by simp) (fun _ ↦ by simp)
private lemma snoc_comp_castSucc {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) v x ∘ Fin.castSucc = v := funext fun _ ↦ by simp
private lemma comp_append {α β : Type*} {m n : ℕ} (f : α → β) (u : Fin m → α) (v : Fin n → α) :
    f ∘ Fin.append u v = Fin.append (f ∘ u) (f ∘ v) :=
  funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
private lemma realize_last1 {L : Language.{u, v}} {M : Type w} [L.Structure M] {m : ℕ}
    (v : Empty → M) (xs : Fin (m + 1) → M) : (fun i : Fin 1 ↦ Term.realize (Sum.elim v xs)
      ((![&(Fin.last m)] : Fin 1 → L.Term _) i)) = ![xs (Fin.last m)] := by
  ext i; fin_cases i; simp
private lemma realize_liftSnocLast {L : Language.{u, v}} {K : Type w} [L.Structure K]
    {m l : ℕ} (v : Fin m → K) (y : K) (zs : Fin l → K) :
    (fun i : Fin (l + 1) ↦ Term.realize (Sum.elim Empty.elim (Fin.append (Fin.snoc v y) zs))
      ((Fin.snoc (fun j : Fin l ↦ &(Fin.natAdd (m + 1) j))
        &(Fin.castAdd l (Fin.last m)) : Fin (l + 1) → L.Term _) i)) = Fin.snoc zs y :=
  funext <| Fin.lastCases (by simp [Fin.append_left]) (fun _ ↦ by simp [Fin.append_right])
private def rebind {L : Language.{u, v}} {m n : ℕ} (φ : L.BoundedFormula Empty m)
    (f : Fin m → Fin n) : L.BoundedFormula Empty n := φ.substBound fun i ↦ &(f i)
private lemma realize_rebind {L : Language.{u, v}} {M : Type w} [L.Structure M] {m n : ℕ}
    (φ : L.BoundedFormula Empty m) (f : Fin m → Fin n) (v : Empty → M) (xs : Fin n → M) :
    (rebind φ f).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  rw [rebind, BoundedFormula.realize_substBound]; rfl
private def exN {L : Language.{u, v}} :
    ∀ {m : ℕ} (k : ℕ), L.BoundedFormula Empty (m + k) → L.BoundedFormula Empty m
  | _, 0, φ => φ | m, k + 1, φ => exN (m := m) k φ.ex
private lemma realize_exN {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    ∀ {m k : ℕ} (φ : L.BoundedFormula Empty (m + k)) (v : Empty → M) (xs : Fin m → M),
      (exN k φ).Realize v xs ↔ ∃ zs : Fin k → M, φ.Realize v (Fin.append xs zs)
  | _, 0, _, _, xs => ⟨fun h ↦ ⟨Fin.elim0, by rwa [show Fin.append xs Fin.elim0 = xs from
      funext (Fin.append_left _ _)]⟩, fun ⟨zs, h⟩ ↦ by rwa [show Fin.append xs zs = xs from
      funext (Fin.append_left _ _)] at h⟩
  | m, k + 1, φ, v, xs => (realize_exN (m := m) (k := k) φ.ex v xs).trans
      ⟨fun ⟨_, h⟩ ↦ let ⟨z, hz⟩ := BoundedFormula.realize_ex.mp h
          ⟨Fin.snoc _ z, by simpa only [Fin.append_snoc] using hz⟩,
        fun ⟨zs, h⟩ ↦ ⟨Fin.init zs, BoundedFormula.realize_ex.mpr ⟨zs (Fin.last k),
          by simpa only [← Fin.append_snoc, Fin.snoc_init_self] using h⟩⟩⟩
private def conjList {L : Language.{u, v}} {m : ℕ} :
    List (L.BoundedFormula Empty m) → L.BoundedFormula Empty m
  | [] => ⊤ | φ :: l => φ ⊓ conjList l
private lemma realize_conjList_map {L : Language.{u, v}} {M : Type w} [L.Structure M] {m : ℕ}
    {α : Type*} (f : α → L.BoundedFormula Empty m) (v : Empty → M) (xs : Fin m → M) :
    ∀ l : List α, (conjList (l.map f)).Realize v xs ↔ ∀ a ∈ l, (f a).Realize v xs
  | [] => by simp [conjList]
  | a :: l => by simp [conjList, realize_conjList_map f v xs l]
private def bindTerms {L : Language.{u, v}} {m n k : ℕ} (f : Fin m → Fin n)
    (gs : Fin k → L.BoundedFormula Empty (m + 1)) (body : L.BoundedFormula Empty (n + k)) :
    L.BoundedFormula Empty n :=
  exN k (conjList ((List.finRange k).map fun j : Fin k ↦ (gs j).substBound
    (Fin.snoc (fun i : Fin m ↦ &(Fin.castAdd k (f i))) &(Fin.natAdd n j))) ⊓ body)
private lemma realize_bindTerms {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m n k : ℕ} (f : Fin m → Fin n) (gs : Fin k → L.BoundedFormula Empty (m + 1))
    (body : L.BoundedFormula Empty (n + k)) (xs : Fin n → M) :
    (bindTerms f gs body).Realize Empty.elim xs ↔
      ∃ zs : Fin k → M, (∀ j : Fin k, (gs j).Realize Empty.elim (Fin.snoc (xs ∘ f) (zs j))) ∧
        body.Realize Empty.elim (Fin.append xs zs) := by
  rw [bindTerms, realize_exN]; refine exists_congr fun zs ↦ ?_
  simp only [BoundedFormula.realize_inf, realize_conjList_map, List.mem_finRange, true_implies,
    BoundedFormula.realize_substBound]
  exact and_congr (forall_congr' fun j ↦ iff_of_eq (congrArg _ (funext <|
    Fin.lastCases (by simp [Fin.append_right]) (fun _ ↦ by simp [Fin.append_left])))) Iff.rfl

end FormulaHelpers

section MorleyLanguage

/-- Definable Skolem expansion `L₀` of the first-order language of set theory. -/
abbrev zfcSkolemLang : Language.{0, 0} := skolemLanguage Language.setTheory

/-- Canonical language homomorphism embedding `Language.setTheory` into `zfcSkolemLang`. -/
@[expose] def setTheoryToSkolem : Language.setTheory →ᴸ zfcSkolemLang where
  onFunction _ f := f.elim
  onRelation _ R := R

/-- Countability of all symbols in `zfcSkolemLang`. -/
instance instCountableZfcSkolemLangSymbols : Countable zfcSkolemLang.Symbols :=
  (inferInstance : Countable ((Σ n, zfcSkolemLang.Functions n) ⊕
    (Σ n, Language.setTheory.Relations n)))

/-- Morleyized language `L*` whose `n`-ary function symbols are `zfcSkolemLang`-terms in
`Fin n` and whose `n`-ary relation symbols are `zfcSkolemLang`-formulas in `n` bound
variables. -/
abbrev zfcMorleyLang : Language.{0, 0} :=
  ⟨fun n ↦ zfcSkolemLang.Term (Fin n), fun n ↦ zfcSkolemLang.BoundedFormula Empty n⟩

/-- Countability of all symbols in `zfcMorleyLang`. -/
instance instCountableZfcMorleyLangSymbols : Countable zfcMorleyLang.Symbols :=
  (inferInstance : Countable ((Σ n, zfcSkolemLang.Term (Fin n)) ⊕
    (Σ n, zfcSkolemLang.BoundedFormula Empty n)))

/-- The atomic membership formula `v₀ ∈ v₁` in `zfcSkolemLang`. -/
def skolemMemFormula : zfcSkolemLang.BoundedFormula Empty 2 :=
  Relations.boundedFormula₂ (L := zfcSkolemLang)
    (setTheoryToSkolem.onRelation Language.setTheory.memSymb) (&0) (&1)
theorem skolemMemFormula_def : skolemMemFormula = Relations.boundedFormula₂ (L := zfcSkolemLang)
    (setTheoryToSkolem.onRelation Language.setTheory.memSymb) (&0) (&1) := by rfl

/-- Semantic characterization of `skolemMemFormula`. -/
@[simp, grind =]
theorem realize_skolemMemFormula {M : Type*} [zfcSkolemLang.Structure M]
    (v : Empty → M) (xs : Fin 2 → M) :
    skolemMemFormula.Realize v xs ↔ Structure.RelMap (L := zfcSkolemLang)
      (setTheoryToSkolem.onRelation Language.setTheory.memSymb) xs := by
  rw [skolemMemFormula_def, BoundedFormula.realize_rel₂]
  exact iff_of_eq (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl))

/-- The strict-order relation formula `R_{v₀ ∈ v₁}(v₀, v₁)` in `zfcMorleyLang`. -/
def ltStarFormula : zfcMorleyLang.BoundedFormula Empty 2 :=
  Relations.boundedFormula₂ (L := zfcMorleyLang) skolemMemFormula (&0) (&1)
theorem ltStarFormula_def : ltStarFormula =
    Relations.boundedFormula₂ (L := zfcMorleyLang) skolemMemFormula (&0) (&1) := by rfl

/-- Semantic characterization of `ltStarFormula`. -/
@[simp, grind =]
theorem realize_ltStarFormula {M : Type*} [zfcMorleyLang.Structure M]
    (v : Empty → M) (xs : Fin 2 → M) :
    ltStarFormula.Realize v xs ↔ Structure.RelMap (L := zfcMorleyLang) skolemMemFormula xs := by
  rw [ltStarFormula_def, BoundedFormula.realize_rel₂]
  exact iff_of_eq (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl))

/-- First-order `Language.setTheory` formula `isZeroFormula` asserting `∀ y, y ∉ v₀`. -/
def isZeroFormula : Language.setTheory.BoundedFormula Empty 1 := ∀' ∼(setMemFormula (&1) (&0))
theorem isZeroFormula_def : isZeroFormula = ∀' ∼(setMemFormula (&1) (&0)) := by rfl

/-- Semantic characterization of `isZeroFormula`. -/
@[simp, grind =]
theorem realize_isZeroFormula_iff {M : Type*} [Language.setTheory.Structure M] (x : M) :
    isZeroFormula.Realize Empty.elim ![x] ↔
      ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  rw [isZeroFormula_def]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_not, realize_setMemFormula]
  exact forall_congr' fun y ↦ not_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp)))

end MorleyLanguage

section ZfcOmegaStarModel

/-- Extracting `strictLinearOrderSent r` from `M ⊨ wellOrderTheory r`. -/
theorem strictLinearOrderSent_of_wellOrderTheory {M : Type*} [Language.setTheory.Structure M]
    {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r) :
    M ⊨ strictLinearOrderSent r := by
  obtain ⟨hi, ht, htr⟩ :=
    (realize_strictLinearOrderSentence_iff M r).mp ((realize_wellOrderTheory_iff M r).mp hr).1
  exact (realize_strictLinearOrderSent r).mpr
    { irrefl := hi, trans := ht, trichotomous := fun x y hxy hyx ↦ by
        rcases htr x y with h | h | h <;> [exact absurd h hxy; exact h; exact absurd h hyx] }

/-- Extracting `a1LeastSent r ψ` from `M ⊨ wellOrderTheory r`. -/
theorem a1LeastSent_of_wellOrderTheory {M : Type*} [Language.setTheory.Structure M]
    {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r)
    {k : ℕ} (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) : M ⊨ a1LeastSent r ψ := by
  rw [realize_a1LeastSent]; intro y hex
  obtain ⟨x₀, hx₀, hmin⟩ := (realize_wellOrderLeastSentence_iff M k r ψ).mp
    (((realize_wellOrderTheory_iff M r).mp hr).2 k ψ) y hex
  exact ⟨x₀, hx₀, fun x hlt hψ ↦ hmin x hψ hlt⟩

/-- Definable `zfcSkolemLang`-structure `M⁺` on a nonempty model `M ⊨ wellOrderTheory r`. -/
@[instance_reducible]
noncomputable def zfcSkolemModelStructure (M : Type*) [Language.setTheory.Structure M]
    [Nonempty M] (r : Language.setTheory.BoundedFormula Empty 2)
    (hr : M ⊨ wellOrderTheory r) : zfcSkolemLang.Structure M where
  funMap {_} f xs := f.elim (fun f₀ ↦ f₀.elim) (fun φ ↦ definableSkolemFn r M
    (strictLinearOrderSent_of_wellOrderTheory hr) (a1LeastSent_of_wellOrderTheory hr) φ xs)
  RelMap {_} R xs := Structure.RelMap (L := Language.setTheory) R xs
private lemma realize_setTheory_skolemModel {M : Type*} [Language.setTheory.Structure M]
    [Nonempty M] {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r)
    {n : ℕ} (φ : Language.setTheory.BoundedFormula Empty n) (v : Empty → M) (xs : Fin n → M) :
    @BoundedFormula.Realize zfcSkolemLang M (zfcSkolemModelStructure M r hr) Empty n
        (setTheoryToSkolem.onBoundedFormula φ) v xs ↔ φ.Realize v xs := by
  let _ := zfcSkolemModelStructure M r hr
  have _ : setTheoryToSkolem.IsExpansionOn M := ⟨fun f _ ↦ f.elim, fun _ _ ↦ rfl⟩
  exact LHom.realize_onBoundedFormula setTheoryToSkolem φ

/-- Graph formula in `Language.setTheory` defining `t(v₀,…,v_{m-1}) = x` for a
`zfcSkolemLang`-term `t` in `zfcSkolemModelStructure M r hr`. -/
def zfcTermGraphFormula (r : Language.setTheory.BoundedFormula Empty 2) {m : ℕ} :
    zfcSkolemLang.Term (Fin m) → Language.setTheory.BoundedFormula Empty (m + 1)
  | .var i => &(Fin.castSucc i) =' &(Fin.last m)
  | .func (.inl f₀) _ => f₀.elim
  | .func (.inr φ) ts => bindTerms Fin.castSucc (fun j ↦ zfcTermGraphFormula r (ts j))
      ((skolemGraphFormula r φ).substBound
        (Fin.snoc (fun j ↦ &(Fin.natAdd (m + 1) j)) &(Fin.castAdd _ (Fin.last m))))

/-- Semantic correctness of `zfcTermGraphFormula` in `zfcSkolemModelStructure M r hr`. -/
theorem realize_zfcTermGraphFormula_iff {M : Type*} [Language.setTheory.Structure M] [Nonempty M]
    {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r) {m : ℕ}
    (t : zfcSkolemLang.Term (Fin m)) (v : Fin m → M) (x : M) :
    (zfcTermGraphFormula r t).Realize Empty.elim (Fin.snoc v x) ↔
      @Term.realize zfcSkolemLang M (zfcSkolemModelStructure M r hr) (Fin m) v t = x := by
  let _ := zfcSkolemModelStructure M r hr
  have hord := strictLinearOrderSent_of_wellOrderTheory hr
  have ha1 := fun {k} ↦ a1LeastSent_of_wellOrderTheory hr (k := k)
  induction t generalizing x with
  | var i => simp [zfcTermGraphFormula]
  | @func l f ts ih =>
    rw [Term.realize_func]; cases f with
    | inl f₀ => exact f₀.elim
    | inr φ =>
      dsimp only [zfcTermGraphFormula]; rw [realize_bindTerms, snoc_comp_castSucc]
      simp_rw [ih, BoundedFormula.realize_substBound, realize_liftSnocLast]
      exact ⟨fun ⟨_, hzs, hb⟩ ↦ (definableSkolemFn_eq_iff r hord ha1 φ _ x).mpr (funext hzs ▸ hb),
        fun heq ↦ ⟨_, fun _ ↦ rfl, (definableSkolemFn_eq_iff r hord ha1 φ _ x).mp heq⟩⟩

/-- The internal natural-numbers carrier `ω^M` of a `Language.setTheory`-structure `M`. -/
@[ext]
structure ZfcOmegaStar (M : Type*) [Language.setTheory.Structure M] : Type _ where
  /-- Underlying element of `M`. -/
  val : M
  /-- Proof that `val` is an internal natural number in `M`. -/
  isNat : isNatFormula.Realize Empty.elim ![val]

/-- Countability of `ZfcOmegaStar M` when `M` is countable. -/
instance instCountableZfcOmegaStar {M : Type*} [Language.setTheory.Structure M] [Countable M] :
    Countable (ZfcOmegaStar M) :=
  Function.Injective.countable (f := ZfcOmegaStar.val) fun _ _ h ↦ ZfcOmegaStar.ext h

/-- Chosen empty-set element `0` inside `ZfcOmegaStar M` when `M ⊨ zfcTheory`. -/
noncomputable def zeroOmegaStar (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ zfcTheory] : ZfcOmegaStar M :=
  ⟨zfc_empty.choose, isNat_empty zfc_empty.choose_spec⟩

/-- Every model `M ⊨ zfcTheory` yields a nonempty `ZfcOmegaStar M`. -/
instance instNonemptyZfcOmegaStar {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ zfcTheory] : Nonempty (ZfcOmegaStar M) := ⟨zeroOmegaStar M⟩

private theorem eq_zeroOmegaStar_val_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ zfcTheory] (y : M) :
    (zeroOmegaStar M).val = y ↔ isZeroFormula.Realize Empty.elim ![y] := by
  refine ⟨by rintro rfl; exact (realize_isZeroFormula_iff _).mpr zfc_empty.choose_spec, ?_⟩
  intro hy; rw [realize_isZeroFormula_iff] at hy
  exact zfc_ext fun w ↦ ⟨fun h ↦ absurd h (zfc_empty.choose_spec w), fun h ↦ absurd h (hy w)⟩

/-- Morleyized `zfcMorleyLang`-structure `M*` on `ZfcOmegaStar M`. -/
@[instance_reducible]
noncomputable def zfcOmegaStarStructure (M : Type*) [Language.setTheory.Structure M]
    [Nonempty M] [M ⊨ zfcTheory] (r : Language.setTheory.BoundedFormula Empty 2)
    (hr : M ⊨ wellOrderTheory r) : zfcMorleyLang.Structure (ZfcOmegaStar M) where
  funMap {_} t xs :=
    let _ := zfcSkolemModelStructure M r hr; let _ := Classical.propDecidable
    let val : M := t.realize (fun i ↦ (xs i).val)
    if h : isNatFormula.Realize Empty.elim ![val] then ⟨val, h⟩ else zeroOmegaStar M
  RelMap {_} φ xs :=
    let _ := zfcSkolemModelStructure M r hr; φ.Realize Empty.elim (fun i ↦ (xs i).val)

section OmegaStarAPIs
variable {M : Type*} [Language.setTheory.Structure M] [Nonempty M] [M ⊨ zfcTheory]
  (r : Language.setTheory.BoundedFormula Empty 2) (hr : M ⊨ wellOrderTheory r)
@[simp] theorem zfcOmegaStarStructure_relMap {n : ℕ} (φ : zfcMorleyLang.Relations n)
    (xs : Fin n → ZfcOmegaStar M) :
    @Structure.RelMap zfcMorleyLang (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr) n φ xs ↔
      @BoundedFormula.Realize zfcSkolemLang M (zfcSkolemModelStructure M r hr)
        Empty n φ Empty.elim (fun i ↦ (xs i).val) := Iff.rfl
@[simp] theorem zfcOmegaStarStructure_funMap_val {n : ℕ} (t : zfcMorleyLang.Functions n)
    (xs : Fin n → ZfcOmegaStar M) :
    let _ := zfcSkolemModelStructure M r hr; let _ := Classical.propDecidable
    (@Structure.funMap zfcMorleyLang (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr) n t xs).val =
      if isNatFormula.Realize Empty.elim ![t.realize (fun i ↦ (xs i).val)] then
        t.realize (fun i ↦ (xs i).val) else (zeroOmegaStar M).val := by
  change (let _ := Classical.propDecidable; if h : _ then ZfcOmegaStar.mk _ h else _).val = _
  split_ifs <;> rfl
theorem zfcOmegaStarStructure_relMap_ltStar (x y : ZfcOmegaStar M) :
    @ltOfFormula zfcMorleyLang ltStarFormula (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr) x y ↔
      Structure.RelMap Language.setTheory.memSymb ![x.val, y.val] := by
  let _ := zfcOmegaStarStructure M r hr; let _ := zfcSkolemModelStructure M r hr
  rw [ltOfFormula_iff, realize_ltStarFormula, zfcOmegaStarStructure_relMap,
    realize_skolemMemFormula]
  exact iff_of_eq (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl))
end OmegaStarAPIs

/-- The complete `zfcMorleyLang`-theory `Th(M*)` of `ZfcOmegaStar M`. -/
noncomputable def zfcMorleyTheory (M : Type*) [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] (r : Language.setTheory.BoundedFormula Empty 2)
    (hr : M ⊨ wellOrderTheory r) : zfcMorleyLang.Theory :=
  @Language.completeTheory zfcMorleyLang (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr)
theorem zfcMorleyTheory_def (M : Type*) [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] (r : Language.setTheory.BoundedFormula Empty 2)
    (hr : M ⊨ wellOrderTheory r) : zfcMorleyTheory M r hr =
      @Language.completeTheory zfcMorleyLang (ZfcOmegaStar M)
        (zfcOmegaStarStructure M r hr) := by rfl

/-- Translation of any `zfcSkolemLang`-formula into an equivalent `Language.setTheory`-formula. -/
def trZeroFormula (r : Language.setTheory.BoundedFormula Empty 2) :
    ∀ {n : ℕ}, zfcSkolemLang.BoundedFormula Empty n → Language.setTheory.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (zfcTermGraphFormula r (t₁.relabel (Sum.elim Empty.elim id)) ⊓
      zfcTermGraphFormula r (t₂.relabel (Sum.elim Empty.elim id))).ex
  | n, .rel (l := _) R ts =>
      bindTerms id (fun j ↦ zfcTermGraphFormula r ((ts j).relabel (Sum.elim Empty.elim id)))
        (BoundedFormula.rel (L := Language.setTheory) (R : Language.setTheory.Relations _)
          fun j ↦ &(Fin.natAdd n j))
  | _, .imp φ₁ φ₂ => (trZeroFormula r φ₁).imp (trZeroFormula r φ₂)
  | _, .all φ => (trZeroFormula r φ).all

/-- Semantic correctness of `trZeroFormula` in `M` with `zfcSkolemModelStructure`. -/
theorem realize_trZeroFormula_iff {M : Type*} [Language.setTheory.Structure M] [Nonempty M]
    {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r) :
    ∀ {n : ℕ} (φ : zfcSkolemLang.BoundedFormula Empty n) (xs : Fin n → M),
      (trZeroFormula r φ).Realize Empty.elim xs ↔
        @BoundedFormula.Realize zfcSkolemLang M (zfcSkolemModelStructure M r hr)
          Empty n φ Empty.elim xs := by
  let _ := zfcSkolemModelStructure M r hr
  have hrelab {n : ℕ} (t : zfcSkolemLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
      t.realize (Sum.elim Empty.elim xs) = (t.relabel (Sum.elim Empty.elim id)).realize xs := by
    rw [Term.realize_relabel]; congr 1; ext (_ | _) <;> [exact Empty.elim ‹_›; rfl]
  intro n φ; induction φ with
  | falsum => intro _; rfl
  | equal t₁ t₂ =>
    intro xs; simp only [trZeroFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_zfcTermGraphFormula_iff hr, BoundedFormula.Realize, hrelab t₁ xs, hrelab t₂ xs]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ⟨_, rfl, h.symm⟩⟩
  | rel R ts =>
    intro xs; simp only [trZeroFormula, realize_bindTerms, realize_zfcTermGraphFormula_iff hr,
      Function.comp_id, BoundedFormula.Realize, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.append_right]
    exact ⟨fun ⟨_, hzs, hR⟩ ↦ by rwa [show (fun j ↦ (ts j).realize (Sum.elim Empty.elim xs)) =
        _ from funext fun j ↦ (hrelab (ts j) xs).trans (hzs j)],
      fun hR ↦ ⟨_, fun j ↦ (hrelab (ts j) xs).symm, hR⟩⟩
  | imp _ _ ih₁ ih₂ => intro _; simp only [trZeroFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih => intro _; simp only [trZeroFormula, BoundedFormula.realize_all, ih]

/-- First-order `Language.setTheory`-formula defining the graph of `funMap t` in `ZfcOmegaStar M`,
truncated to `zeroOmegaStar M` outside `ω^M`. -/
def skolemTruncGraphFormula (r : Language.setTheory.BoundedFormula Empty 2) {k : ℕ}
    (t : zfcSkolemLang.Term (Fin k)) : Language.setTheory.BoundedFormula Empty (k + 1) :=
  let tg := zfcTermGraphFormula r t
  let tgLift := tg.substBound
    (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc)) &(Fin.last (k + 1)))
  (tg ⊓ isNatFormula.substBound ![&(Fin.last k)]) ⊔
    ((tgLift ⊓ ∼(isNatFormula.substBound ![&(Fin.last (k + 1))])).ex ⊓
      isZeroFormula.substBound ![&(Fin.last k)])

/-- Semantic characterization of `skolemTruncGraphFormula`. -/
theorem realize_skolemTruncGraphFormula_iff {M : Type*} [Language.setTheory.Structure M]
    [Nonempty M] {r : Language.setTheory.BoundedFormula Empty 2}
    (hr : M ⊨ wellOrderTheory r) {k : ℕ} (t : zfcSkolemLang.Term (Fin k))
    (zs : Fin k → M) (y : M) :
    (skolemTruncGraphFormula r t).Realize Empty.elim (Fin.snoc zs y) ↔
      let val := @Term.realize zfcSkolemLang M (zfcSkolemModelStructure M r hr) (Fin k) zs t
      (isNatFormula.Realize Empty.elim ![val] ∧ val = y) ∨
        (¬ isNatFormula.Realize Empty.elim ![val] ∧ isZeroFormula.Realize Empty.elim ![y]) := by
  let val := @Term.realize zfcSkolemLang M (zfcSkolemModelStructure M r hr) (Fin k) zs t
  simp only [skolemTruncGraphFormula, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_substBound, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_zfcTermGraphFormula_iff hr, realize_last1, Fin.snoc_last]
  have harg (w : M) : (fun i : Fin (k + 1) ↦ Term.realize
      (Sum.elim Empty.elim (Fin.snoc (Fin.snoc zs y) w))
      ((Fin.snoc (fun j : Fin k ↦ &(j.castSucc.castSucc)) &(Fin.last (k + 1)) :
        Fin (k + 1) → Language.setTheory.Term _) i)) = Fin.snoc zs w :=
    funext <| Fin.lastCases (by simp) (fun _ ↦ by simp)
  refine or_congr ⟨by rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩, by rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩⟩
    (and_congr ⟨fun ⟨w, htw, hwnat⟩ ↦ by
        rw [harg w, realize_zfcTermGraphFormula_iff hr] at htw; rwa [htw],
      fun hnot ↦ ⟨val, by rw [harg val, realize_zfcTermGraphFormula_iff hr], hnot⟩⟩ Iff.rfl)
private theorem realize_skolemTruncGraphFormula_val_iff {M : Type*}
    [Language.setTheory.Structure M] [Nonempty M] [M ⊨ zfcTheory]
    {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r) {k : ℕ}
    (t : zfcSkolemLang.Term (Fin k)) (xs : Fin k → ZfcOmegaStar M) (y : M) :
    (skolemTruncGraphFormula r t).Realize Empty.elim (Fin.snoc (fun i ↦ (xs i).val) y) ↔
      (@Structure.funMap zfcMorleyLang (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr)
        k t xs).val = y := by
  let _ := zfcSkolemModelStructure M r hr; let _ := zfcOmegaStarStructure M r hr
  rw [realize_skolemTruncGraphFormula_iff hr, zfcOmegaStarStructure_funMap_val]
  by_cases hnat : isNatFormula.Realize Empty.elim ![t.realize (fun i ↦ (xs i).val)] <;>
    simp [hnat, eq_zeroOmegaStar_val_iff]

/-- Equivalence between `skolemTruncGraphFormula` and `Structure.funMap` in `ZfcOmegaStar M`. -/
theorem realize_skolemTruncGraphFormula_funMap_iff {M : Type*} [Language.setTheory.Structure M]
    [Nonempty M] [M ⊨ zfcTheory] {r : Language.setTheory.BoundedFormula Empty 2}
    (hr : M ⊨ wellOrderTheory r) {k : ℕ} (t : zfcSkolemLang.Term (Fin k))
    (xs : Fin k → ZfcOmegaStar M) (y : ZfcOmegaStar M) :
    (skolemTruncGraphFormula r t).Realize Empty.elim (Fin.snoc (fun i ↦ (xs i).val) y.val) ↔
      @Structure.funMap zfcMorleyLang (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr)
        k t xs = y :=
  (realize_skolemTruncGraphFormula_val_iff hr t xs y.val).trans ZfcOmegaStar.ext_iff.symm

/-- Graph formula in `Language.setTheory` for a `zfcMorleyLang`-term evaluated in
`ZfcOmegaStar M`. -/
def trStarTermGraph (r : Language.setTheory.BoundedFormula Empty 2) {n : ℕ} :
    zfcMorleyLang.Term (Empty ⊕ Fin n) → Language.setTheory.BoundedFormula Empty (n + 1)
  | .var (.inl e) => e.elim
  | .var (.inr i) => &(Fin.castSucc i) =' &(Fin.last n)
  | .func (l := k) f ts => bindTerms Fin.castSucc (fun j ↦ trStarTermGraph r (ts j))
      ((skolemTruncGraphFormula r f).substBound
        (Fin.snoc (fun j ↦ &(Fin.natAdd (n + 1) j)) &(Fin.castAdd k (Fin.last n))))

/-- Semantic correctness of `trStarTermGraph` in `ZfcOmegaStar M`. -/
theorem realize_trStarTermGraph_iff {M : Type*} [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] {r : Language.setTheory.BoundedFormula Empty 2}
    (hr : M ⊨ wellOrderTheory r) {n : ℕ} (t : zfcMorleyLang.Term (Empty ⊕ Fin n))
    (xs : Fin n → ZfcOmegaStar M) (y : M) :
    (trStarTermGraph r t).Realize Empty.elim (Fin.snoc (fun i ↦ (xs i).val) y) ↔
      (@Term.realize zfcMorleyLang (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr)
        (Empty ⊕ Fin n) (Sum.elim Empty.elim xs) t).val = y := by
  let _ := zfcOmegaStarStructure M r hr
  induction t generalizing y with
  | var x => cases x with | inl e => exact e.elim | inr i => simp [trStarTermGraph]
  | @func l f ts ih =>
    dsimp only [trStarTermGraph]; rw [realize_bindTerms, snoc_comp_castSucc]
    simp_rw [ih, BoundedFormula.realize_substBound, realize_liftSnocLast, Term.realize_func]
    exact ⟨fun ⟨_, hzs, hb⟩ ↦ by rwa [← funext hzs, realize_skolemTruncGraphFormula_val_iff]
        at hb,
      fun heq ↦ ⟨_, fun _ ↦ rfl, (realize_skolemTruncGraphFormula_val_iff hr f _ y).mpr heq⟩⟩

/-- Translation of any `zfcMorleyLang`-formula into a `Language.setTheory`-formula over `ω^M`. -/
def trStarFormula (r : Language.setTheory.BoundedFormula Empty 2) :
    ∀ {n : ℕ}, zfcMorleyLang.BoundedFormula Empty n → Language.setTheory.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (trStarTermGraph r t₁ ⊓ trStarTermGraph r t₂).ex
  | n, .rel φ ts =>
      bindTerms id (fun j ↦ trStarTermGraph r (ts j)) (rebind (trZeroFormula r φ) (Fin.natAdd n))
  | _, .imp ψ₁ ψ₂ => (trStarFormula r ψ₁).imp (trStarFormula r ψ₂)
  | n, .all ψ => ∀' ((isNatFormula.substBound ![&(Fin.last n)]) ⟹ trStarFormula r ψ)

/-- Semantic correctness of `trStarFormula` in `ZfcOmegaStar M`. -/
theorem realize_trStarFormula_iff {M : Type*} [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] {r : Language.setTheory.BoundedFormula Empty 2}
    (hr : M ⊨ wellOrderTheory r) :
    ∀ {n : ℕ} (ψ : zfcMorleyLang.BoundedFormula Empty n) (xs : Fin n → ZfcOmegaStar M),
      (trStarFormula r ψ).Realize Empty.elim (fun i ↦ (xs i).val) ↔
        @BoundedFormula.Realize zfcMorleyLang (ZfcOmegaStar M) (zfcOmegaStarStructure M r hr)
          Empty n ψ Empty.elim xs := by
  let _ := zfcOmegaStarStructure M r hr; let _ := zfcSkolemModelStructure M r hr
  intro n ψ; induction ψ with
  | falsum => intro _; rfl
  | equal t₁ t₂ =>
    intro xs; simp only [trStarFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_trStarTermGraph_iff hr, BoundedFormula.Realize]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ZfcOmegaStar.ext (h1.trans h2.symm),
      fun h ↦ ⟨_, rfl, congrArg ZfcOmegaStar.val h.symm⟩⟩
  | rel _ _ =>
    intro xs; simp only [trStarFormula, realize_bindTerms, Function.comp_id,
      realize_trStarTermGraph_iff hr, realize_rebind, realize_trZeroFormula_iff hr,
      show ∀ zs : Fin _ → M, Fin.append (fun i ↦ (xs i).val) zs ∘ Fin.natAdd _ = zs from
        fun _ ↦ funext (Fin.append_right _ _)]
    exact ⟨fun ⟨_, hzs, hφ⟩ ↦ by rwa [← funext hzs] at hφ, fun hφ ↦ ⟨_, fun _ ↦ rfl, hφ⟩⟩
  | imp _ _ ih₁ ih₂ => intro _; simp only [trStarFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    intro xs; simp only [trStarFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_substBound, realize_last1, Fin.snoc_last]
    refine ⟨fun h a ↦ (ih _).mp (by simpa only [← comp_snoc_val] using h a.val a.isNat),
      fun h a ha ↦ by simpa only [comp_snoc_val] using (ih (Fin.snoc xs ⟨a, ha⟩)).mpr (h ⟨a, ha⟩)⟩

/-- The Morleyized complete theory `zfcMorleyTheory M r hr` of `ZfcOmegaStar M` is a Shelah
theory relative to `ltStarFormula`. -/
theorem zfcMorleyTheory_isShelahTheory (M : Type*) [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] (r : Language.setTheory.BoundedFormula Empty 2)
    (hr : M ⊨ wellOrderTheory r) : IsShelahTheory (zfcMorleyTheory M r hr) ltStarFormula := by
  let _ := zfcOmegaStarStructure M r hr
  have mod_of {σ : zfcMorleyLang.Sentence} (hσ : ZfcOmegaStar M ⊨ σ) :
      zfcMorleyTheory M r hr ⊨ᵇ σ :=
    Theory.models_sentence_of_mem (zfcMorleyTheory_def M r hr ▸ mem_completeTheory.mpr hσ)
  have _ : ZfcOmegaStar M ⊨ zfcMorleyTheory M r hr :=
    ⟨fun _ hσ ↦ mem_completeTheory.mp (zfcMorleyTheory_def M r hr ▸ hσ)⟩
  have hltR := zfcOmegaStarStructure_relMap_ltStar r hr
  refine ⟨Theory.Model.isSatisfiable (ZfcOmegaStar M), mod_of ?_,
    fun {k} ψ ↦ mod_of ?_, mod_of ?_, mod_of ?_⟩
  · rw [realize_strictLinearOrderSent]
    refine { irrefl := fun x hx ↦ isNat_mem_irrefl x.isNat ((hltR x x).mp hx)
             trans := fun x y z hxy hyz ↦ (hltR x z).mpr
               (isNat_mem_trans z.isNat ((hltR x y).mp hxy) ((hltR y z).mp hyz))
             trichotomous := fun x y hxy hyx ↦ ?_ }
    rw [hltR] at hxy hyx; rcases isNat_mem_trichotomous x.isNat y.isNat with h | h | h <;>
      [exact absurd h hxy; exact ZfcOmegaStar.ext h; exact absurd h hyx]
  · rw [realize_a1LeastSent]; intro y ⟨x, hx⟩; have htr := realize_trStarFormula_iff hr ψ
    obtain ⟨x₀, hx₀Nat, _, hmin⟩ := isNat_least_of_models_zfcTheory (trStarFormula r ψ)
      (fun i ↦ (y i).val) ⟨x.val, x.isNat, by
        rw [← comp_snoc_val ZfcOmegaStar.val y x]; exact (htr (Fin.snoc y x)).mpr hx⟩
    refine ⟨⟨x₀, hx₀Nat⟩, (htr (Fin.snoc y ⟨x₀, hx₀Nat⟩)).mp
      (by rwa [comp_snoc_val ZfcOmegaStar.val y ⟨x₀, hx₀Nat⟩]), fun z hlt hψ ↦ ?_⟩
    have hzψ := (htr (Fin.snoc y z)).mpr hψ; rw [comp_snoc_val ZfcOmegaStar.val y z] at hzψ
    rw [hltR] at hlt; rcases hmin z.val z.isNat hzψ with rfl | hmem <;>
      [exact isNat_mem_irrefl hx₀Nat hlt; exact zfc_mem_asym hlt hmem]
  · rw [realize_a2PredSent]; intro x₀ ⟨z, hz⟩; rw [hltR] at hz
    obtain ⟨u, huNat, hu⟩ := isNat_pred_of_nonempty x₀.isNat ⟨z.val, hz⟩
    refine ⟨⟨u, huNat⟩, (hltR _ _).mpr ((hu u).mpr (Or.inr rfl)), fun w hw hlt ↦ ?_⟩
    rw [hltR] at hw hlt; rcases (hu w.val).mp hw with hwu | rfl <;>
      [exact zfc_mem_asym hlt hwu; exact isNat_mem_irrefl huNat hlt]
  · rw [realize_a3NoMaxSent]; intro x; obtain ⟨s, hs⟩ := zfc_succ x.val
    exact ⟨⟨s, isNat_succ x.isNat hs⟩, (hltR _ _).mpr ((hs x.val).mpr (Or.inr rfl))⟩

end ZfcOmegaStarModel

section DerivedModel

private lemma append_comp_val {M : Type*} [Language.setTheory.Structure M] {a b m : ℕ}
    (x : Fin m → ZfcOmegaStar M) (fa : Fin a → Fin m) (fb : Fin b → Fin m) :
    (fun i ↦ (x (Fin.append fa fb i)).val) =
      Fin.append (fun i ↦ (x (fa i)).val) (fun i ↦ (x (fb i)).val) :=
  funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
private abbrev mSat {M : Type*} [Language.setTheory.Structure M] [Nonempty M]
    {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r)
    {n : ℕ} (φ : zfcSkolemLang.BoundedFormula Empty n) (xs : Fin n → M) : Prop :=
  @BoundedFormula.Realize zfcSkolemLang M (zfcSkolemModelStructure M r hr) Empty n φ Empty.elim xs

section StarTransfer
variable {M : Type*} [Language.setTheory.Structure M] [Nonempty M] [M ⊨ zfcTheory]
  {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r)
  {A_star : Type*} [zfcMorleyLang.Structure A_star] [A_star ⊨ zfcMorleyTheory M r hr]
include hr
private theorem star_alls_transfer {m : ℕ} (φ : zfcMorleyLang.BoundedFormula Empty m)
    (hM : ∀ x : Fin m → ZfcOmegaStar M, @BoundedFormula.Realize zfcMorleyLang (ZfcOmegaStar M)
      (zfcOmegaStarStructure M r hr) Empty m φ Empty.elim x) (a : Fin m → A_star) :
    φ.Realize Empty.elim a := by
  let _ := zfcOmegaStarStructure M r hr
  have hAθ := Theory.realize_sentence_of_mem (M := A_star) (zfcMorleyTheory M r hr)
    (zfcMorleyTheory_def M r hr ▸ mem_completeTheory.mpr (BoundedFormula.realize_alls.mpr fun x ↦
      by simpa only [empty_elim_eq default] using hM x))
  simpa only [empty_elim_eq default] using BoundedFormula.realize_alls.mp hAθ a
private theorem star_relMap_imp_list (m : ℕ)
    (hyps : List (Σ n, zfcSkolemLang.BoundedFormula Empty n × (Fin n → Fin m)))
    (n₀ : ℕ) (goal : zfcSkolemLang.BoundedFormula Empty n₀) (g₀ : Fin n₀ → Fin m)
    (hM : ∀ x : Fin m → ZfcOmegaStar M, (∀ h ∈ hyps, mSat hr h.2.1 (fun i ↦ (x (h.2.2 i)).val)) →
      mSat hr goal (fun i ↦ (x (g₀ i)).val)) (a : Fin m → A_star)
    (ha : ∀ h ∈ hyps, Structure.RelMap (L := zfcMorleyLang) h.2.1 (a ∘ h.2.2)) :
    Structure.RelMap (L := zfcMorleyLang) goal (a ∘ g₀) := by
  let _ := zfcOmegaStarStructure M r hr
  let lhsF := conjList (hyps.map fun h ↦
    Relations.boundedFormula (L := zfcMorleyLang) h.2.1 fun i ↦ &(h.2.2 i))
  let rhsF : zfcMorleyLang.BoundedFormula Empty m :=
    Relations.boundedFormula (L := zfcMorleyLang) goal fun i ↦ &(g₀ i)
  have hA := star_alls_transfer hr (lhsF ⟹ rhsF) (fun x ↦ by
    simp only [BoundedFormula.realize_imp, lhsF, realize_conjList_map, rhsF,
      BoundedFormula.realize_rel, realize_boundVar, zfcOmegaStarStructure_relMap]; exact hM x) a
  simp only [BoundedFormula.realize_imp, lhsF, realize_conjList_map, rhsF,
    BoundedFormula.realize_rel, realize_boundVar] at hA; exact hA ha
private theorem star_relMap_comp {m n₀ : ℕ} (goal : zfcSkolemLang.BoundedFormula Empty n₀)
    (g₀ : Fin n₀ → Fin m)
    (hM : ∀ x : Fin m → ZfcOmegaStar M, mSat hr goal (fun i ↦ (x (g₀ i)).val))
    (a : Fin m → A_star) : Structure.RelMap (L := zfcMorleyLang) goal (a ∘ g₀) :=
  star_relMap_imp_list hr m [] n₀ goal g₀ (fun x _ ↦ hM x) a (fun _ h ↦ nomatch h)
private theorem star_relMap_imp1 {m n₁ n₂ : ℕ} (φ₁ : zfcSkolemLang.BoundedFormula Empty n₁)
    (g₁ : Fin n₁ → Fin m) (φ₂ : zfcSkolemLang.BoundedFormula Empty n₂) (g₂ : Fin n₂ → Fin m)
    (hM : ∀ x : Fin m → ZfcOmegaStar M,
      mSat hr φ₁ (fun i ↦ (x (g₁ i)).val) → mSat hr φ₂ (fun i ↦ (x (g₂ i)).val))
    (a : Fin m → A_star) (ha : Structure.RelMap (L := zfcMorleyLang) φ₁ (a ∘ g₁)) :
    Structure.RelMap (L := zfcMorleyLang) φ₂ (a ∘ g₂) :=
  star_relMap_imp_list hr m [⟨n₁, φ₁, g₁⟩] n₂ φ₂ g₂
    (fun x hx ↦ hM x (hx _ List.mem_cons_self)) a (by simpa)
private theorem star_relMap_iff_of_model {m n₁ n₂ : ℕ}
    (φ₁ : zfcSkolemLang.BoundedFormula Empty n₁) (g₁ : Fin n₁ → Fin m)
    (φ₂ : zfcSkolemLang.BoundedFormula Empty n₂) (g₂ : Fin n₂ → Fin m)
    (hM : ∀ x : Fin m → ZfcOmegaStar M,
      mSat hr φ₁ (fun i ↦ (x (g₁ i)).val) ↔ mSat hr φ₂ (fun i ↦ (x (g₂ i)).val))
    (a : Fin m → A_star) : Structure.RelMap (L := zfcMorleyLang) φ₁ (a ∘ g₁) ↔
      Structure.RelMap (L := zfcMorleyLang) φ₂ (a ∘ g₂) :=
  ⟨star_relMap_imp1 hr φ₁ g₁ φ₂ g₂ (fun x h ↦ (hM x).mp h) a,
    star_relMap_imp1 hr φ₂ g₂ φ₁ g₁ (fun x h ↦ (hM x).mpr h) a⟩
private theorem star_relMap_not_iff {m : ℕ} (φ : zfcSkolemLang.BoundedFormula Empty m)
    (a : Fin m → A_star) : Structure.RelMap (L := zfcMorleyLang) (∼φ) a ↔
      ¬ Structure.RelMap (L := zfcMorleyLang) φ a := by
  let _ := zfcOmegaStarStructure M r hr
  simpa [BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_rel] using
    star_alls_transfer hr (Relations.boundedFormula (L := zfcMorleyLang) (∼φ) (fun i ↦ &i) ⇔
      ∼(Relations.boundedFormula (L := zfcMorleyLang) φ fun i ↦ &i)) (fun _ ↦ by simp) a
end StarTransfer

/-- Pre-elements `⟨n, t, a⟩` for the derived model from `A_star`. -/
abbrev PreDerived (A_star : Type*) : Type _ :=
  Σ n : ℕ, zfcSkolemLang.Term (Fin n) × (Fin n → A_star)

/-- Formula `t₁(left) = t₂(right)` in `zfcSkolemLang` over `Fin (n₁ + n₂)`. -/
def eqSkolemFormula {n₁ n₂ : ℕ} (t₁ : zfcSkolemLang.Term (Fin n₁))
    (t₂ : zfcSkolemLang.Term (Fin n₂)) : zfcSkolemLang.BoundedFormula Empty (n₁ + n₂) :=
  (t₁.relabel (Sum.inr ∘ Fin.castAdd n₂)) =' (t₂.relabel (Sum.inr ∘ Fin.natAdd n₁))

@[simp]
theorem realize_eqSkolemFormula {K : Type*} [zfcSkolemLang.Structure K] {n₁ n₂ : ℕ}
    (t₁ : zfcSkolemLang.Term (Fin n₁)) (t₂ : zfcSkolemLang.Term (Fin n₂))
    (x₁ : Fin n₁ → K) (x₂ : Fin n₂ → K) :
    (eqSkolemFormula t₁ t₂).Realize Empty.elim (Fin.append x₁ x₂) ↔
      t₁.realize x₁ = t₂.realize x₂ := by
  simp only [eqSkolemFormula, BoundedFormula.realize_bdEqual, Term.realize_relabel]
  rw [show Sum.elim Empty.elim (Fin.append x₁ x₂) ∘ (Sum.inr ∘ Fin.castAdd n₂) = x₁ from
      funext (Fin.append_left _ _),
    show Sum.elim Empty.elim (Fin.append x₁ x₂) ∘ (Sum.inr ∘ Fin.natAdd n₁) = x₂ from
      funext (Fin.append_right _ _)]

/-- Equality relation on `PreDerived A_star` tested via `R_{t₁(left) = t₂(right)}`. -/
def derivedEquiv {A_star : Type*} [zfcMorleyLang.Structure A_star]
    (p q : PreDerived A_star) : Prop :=
  Structure.RelMap (L := zfcMorleyLang) (eqSkolemFormula p.2.1 q.2.1) (Fin.append p.2.2 q.2.2)

theorem derivedEquiv_equivalence {M : Type*} [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] {r : Language.setTheory.BoundedFormula Empty 2}
    (hr : M ⊨ wellOrderTheory r) {A_star : Type*} [zfcMorleyLang.Structure A_star]
    [A_star ⊨ zfcMorleyTheory M r hr] : Equivalence (derivedEquiv (A_star := A_star)) where
  refl p := by
    let _ := zfcSkolemModelStructure M r hr; dsimp only [derivedEquiv]
    rw [← show p.2.2 ∘ Fin.append id id = Fin.append p.2.2 p.2.2 by rw [comp_append]; rfl]
    exact star_relMap_comp hr _ _ (fun _ ↦ by
      rw [mSat, append_comp_val, realize_eqSkolemFormula]) p.2.2
  symm {p q} hpq := by
    let _ := zfcSkolemModelStructure M r hr
    let g₂ := Fin.append (Fin.natAdd p.1) (Fin.castAdd q.1); dsimp only [derivedEquiv]
    rw [← show Fin.append p.2.2 q.2.2 ∘ g₂ = Fin.append q.2.2 p.2.2 from by
      rw [comp_append]; congr 1 <;> ext i <;> simp [Fin.append_left, Fin.append_right] ]
    refine star_relMap_imp1 hr _ (fun i ↦ i) _ g₂ (fun x hx ↦ ?_) _ hpq
    rw [mSat, show (fun i ↦ (x i).val) = Fin.append (fun i ↦ (x (Fin.castAdd q.1 i)).val)
      (fun i ↦ (x (Fin.natAdd p.1 i)).val) from funext (Fin.addCases (by simp) (by simp)),
      realize_eqSkolemFormula] at hx
    rw [mSat, append_comp_val, realize_eqSkolemFormula]; exact hx.symm
  trans {p q s} hpq hqs := by
    let _ := zfcSkolemModelStructure M r hr; let N := (p.1 + q.1) + s.1
    let i₁ : Fin p.1 → Fin N := Fin.castAdd s.1 ∘ Fin.castAdd q.1
    let i₂ : Fin q.1 → Fin N := Fin.castAdd s.1 ∘ Fin.natAdd p.1
    let i₃ : Fin s.1 → Fin N := Fin.natAdd (p.1 + q.1)
    let A := Fin.append (Fin.append p.2.2 q.2.2) s.2.2
    have h1 : A ∘ i₁ = p.2.2 := funext fun _ ↦ by simp [A, i₁]
    have h2 : A ∘ i₂ = q.2.2 := funext fun _ ↦ by simp [A, i₂]
    have h3 : A ∘ i₃ = s.2.2 := funext (Fin.append_right _ _)
    dsimp only [derivedEquiv] at hpq hqs ⊢
    rw [← show A ∘ Fin.append i₁ i₃ = Fin.append p.2.2 s.2.2 by rw [comp_append, h1, h3] ]
    refine star_relMap_imp_list hr N [⟨_, eqSkolemFormula p.2.1 q.2.1, Fin.append i₁ i₂⟩,
      ⟨_, eqSkolemFormula q.2.1 s.2.1, Fin.append i₂ i₃⟩] _ _ _ (fun x hx ↦ ?_) A (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by rwa [comp_append, h1, h2], by rwa [comp_append, h2, h3]⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mSat,
      append_comp_val, realize_eqSkolemFormula] at hx ⊢
    exact hx.1.trans hx.2

/-- Setoid of `derivedEquiv` on `PreDerived A_star`. -/
@[expose] def derivedSetoid (M : Type*) [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] (r : Language.setTheory.BoundedFormula Empty 2)
    (hr : M ⊨ wellOrderTheory r) (A_star : Type*) [zfcMorleyLang.Structure A_star]
    [A_star ⊨ zfcMorleyTheory M r hr] : Setoid (PreDerived A_star) :=
  ⟨derivedEquiv, derivedEquiv_equivalence hr⟩

/-- The derived model `A` constructed from `A_star ⊨ zfcMorleyTheory M r hr`. -/
abbrev ZfcDerived (M : Type*) [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] (r : Language.setTheory.BoundedFormula Empty 2)
    (hr : M ⊨ wellOrderTheory r) (A_star : Type*) [zfcMorleyLang.Structure A_star]
    [A_star ⊨ zfcMorleyTheory M r hr] : Type _ :=
  Quotient (derivedSetoid M r hr A_star)

/-- Total flattened arity of a tuple of `PreDerived` elements. -/
noncomputable def flatCard {A_star : Type*} {k : ℕ} (ps : Fin k → PreDerived A_star) : ℕ :=
  Fintype.card (Σ j : Fin k, Fin (ps j).1)

/-- Indexing equivalence between `(Σ j, Fin (ps j).1)` and `Fin (flatCard ps)`. -/
noncomputable def flatEquiv {A_star : Type*} {k : ℕ} (ps : Fin k → PreDerived A_star) :
    (Σ j : Fin k, Fin (ps j).1) ≃ Fin (flatCard ps) :=
  Fintype.equivFin (Σ j : Fin k, Fin (ps j).1)

/-- Flattened parameter tuple extracted from `ps : Fin k → PreDerived A_star`. -/
noncomputable def flatTuple {A_star : Type*} {k : ℕ} (ps : Fin k → PreDerived A_star) :
    Fin (flatCard ps) → A_star :=
  fun idx ↦ (ps ((flatEquiv ps).symm idx).1).2.2 ((flatEquiv ps).symm idx).2

/-- `j`-th term in `ps` relabelled into the flattened variable context `Fin (flatCard ps)`. -/
noncomputable def flatTerm {A_star : Type*} {k : ℕ} (ps : Fin k → PreDerived A_star)
    (j : Fin k) : zfcSkolemLang.Term (Fin (flatCard ps)) :=
  (ps j).2.1.relabel fun i ↦ flatEquiv ps ⟨j, i⟩

private lemma flatTuple_apply {A_star : Type*} {k : ℕ} (ps : Fin k → PreDerived A_star)
    (j : Fin k) (i : Fin (ps j).1) : flatTuple ps (flatEquiv ps ⟨j, i⟩) = (ps j).2.2 i := by
  dsimp only [flatTuple]; rw [(flatEquiv ps).symm_apply_apply ⟨j, i⟩]
private lemma flatTuple_congr_eq {A_star : Type*} {k : ℕ} (ps : Fin k → PreDerived A_star)
    {j : Fin k} {p : PreDerived A_star} (hp : ps j = p) (i : Fin (ps j).1) :
    flatTuple ps (flatEquiv ps ⟨j, i⟩) = p.2.2 (Fin.cast (by rw [hp]) i) := by
  cases hp; exact flatTuple_apply ps j i
private lemma realize_flatTerm_congr {M : Type*} [zfcSkolemLang.Structure M]
    {A_star : Type*} {k : ℕ} (ps : Fin k → PreDerived A_star) {j : Fin k}
    {p : PreDerived A_star} (hp : ps j = p) (x : Fin (flatCard ps) → M)
    {y : Fin p.1 → M} (hy : ∀ i : Fin p.1, x (flatEquiv ps ⟨j, Fin.cast (by rw [hp]) i⟩) = y i) :
    (flatTerm ps j).realize x = p.2.1.realize y := by
  cases hp; rw [flatTerm, Term.realize_relabel]
  exact congrArg (fun fn ↦ Term.realize fn (ps j).2.1) (funext hy)
private lemma append_flatTuple_comp {A_star : Type*} {k : ℕ} (ps qs : Fin k → PreDerived A_star)
    (j : Fin k) : Fin.append (flatTuple ps) (flatTuple qs) ∘ Fin.append
      (fun i ↦ Fin.castAdd (flatCard qs) (flatEquiv ps ⟨j, i⟩))
      (fun i ↦ Fin.natAdd (flatCard ps) (flatEquiv qs ⟨j, i⟩)) =
    Fin.append (ps j).2.2 (qs j).2.2 := by
  rw [comp_append]
  congr 1 <;> ext i <;> simp [Fin.append_left, Fin.append_right, flatTuple_apply]
private lemma snoc_flat_map {A_star : Type*} {k' K : ℕ} (ps : Fin k' → PreDerived A_star)
    (q : PreDerived A_star) (fCast : Fin (flatCard ps) → Fin K) (fLast : Fin q.1 → Fin K)
    (target : Fin K → A_star) (hCast : target ∘ fCast = flatTuple ps)
    (hLast : target ∘ fLast = q.2.2) : ∃ g : Fin (flatCard (Fin.snoc ps q)) → Fin K,
      target ∘ g = flatTuple (Fin.snoc ps q) ∧
      ∀ {M' : Type*} [zfcSkolemLang.Structure M'] (u : Fin K → M'),
        (fun j ↦ ((flatTerm (Fin.snoc ps q) j).relabel Sum.inr).realize
          (Sum.elim Empty.elim (fun i ↦ u (g i)))) = Fin.snoc
          (fun j ↦ (flatTerm ps j).realize (fun i ↦ u (fCast i)))
          (q.2.1.realize (fun i ↦ u (fLast i))) := by
  let ps' : Fin (k' + 1) → PreDerived A_star := Fin.snoc ps q
  have hL : ps' (Fin.last k') = q := by simp [ps']
  have hC j : ps' j.castSucc = ps j := by simp [ps']
  let g : Fin (flatCard ps') → Fin K := fun idx ↦ let p := (flatEquiv ps').symm idx
    Fin.lastCases (motive := fun x ↦ Fin (ps' x).1 → Fin K)
      (fun i ↦ fLast (Fin.cast (by rw [hL]) i))
      (fun j i ↦ fCast (flatEquiv ps ⟨j, Fin.cast (by rw [hC j]) i⟩)) p.1 p.2
  have hgL i : g (flatEquiv ps' ⟨Fin.last k', i⟩) = fLast (Fin.cast (by rw [hL]) i) := by
    dsimp only [g]; rw [(flatEquiv ps').symm_apply_apply, Fin.lastCases_last]
  have hgC j i : g (flatEquiv ps' ⟨j.castSucc, i⟩) =
      fCast (flatEquiv ps ⟨j, Fin.cast (by rw [hC j]) i⟩) := by
    dsimp only [g]; rw [(flatEquiv ps').symm_apply_apply, Fin.lastCases_castSucc]
  refine ⟨g, funext fun idx ↦ ?_, fun u ↦ funext (Fin.lastCases ?_ fun j ↦ ?_)⟩
  · obtain ⟨⟨j, i⟩, rfl⟩ := (flatEquiv ps').surjective idx
    refine Fin.lastCases (fun i ↦ ?_) (fun j i ↦ ?_) j i
    · dsimp; rw [hgL, flatTuple_congr_eq ps' hL]; exact congrFun hLast _
    · dsimp; rw [hgC, flatTuple_congr_eq ps' (hC j), ← flatTuple_apply ps j _]
      exact congrFun hCast _
  · rw [Fin.snoc_last, Term.realize_relabel]
    exact realize_flatTerm_congr ps' hL _ fun i ↦ by dsimp; rw [hgL]; simp
  · rw [Fin.snoc_castSucc, Term.realize_relabel,
      show Sum.elim Empty.elim (fun i ↦ u (g i)) ∘ Sum.inr = fun i ↦ u (g i) from rfl,
      realize_flatTerm_congr ps' (hC j) _ (y := fun i ↦ u (fCast (flatEquiv ps ⟨j, i⟩)))
        fun i ↦ by rw [hgC]; simp]; rw [flatTerm, Term.realize_relabel]; rfl

/-- Function application on `PreDerived` representatives. -/
noncomputable def applyFuncPre {A_star : Type*} {k : ℕ} (f : zfcSkolemLang.Functions k)
    (ps : Fin k → PreDerived A_star) : PreDerived A_star :=
  ⟨flatCard ps, Term.func f (flatTerm ps), flatTuple ps⟩

/-- Relation evaluation on `PreDerived` representatives. -/
noncomputable def relMapPre {A_star : Type*} [zfcMorleyLang.Structure A_star] {k : ℕ}
    (R : zfcSkolemLang.Relations k) (ps : Fin k → PreDerived A_star) : Prop :=
  Structure.RelMap (L := zfcMorleyLang)
    (R.boundedFormula (fun j ↦ (flatTerm ps j).relabel Sum.inr)) (flatTuple ps)

section DerivedCore
variable {M : Type*} [Language.setTheory.Structure M] [Nonempty M] [M ⊨ zfcTheory]
  {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r)
  {A_star : Type*} [zfcMorleyLang.Structure A_star] [A_star ⊨ zfcMorleyTheory M r hr]

section PreDerivedCongr
include hr
private noncomputable def eqIdx {k : ℕ} (ps qs : Fin k → PreDerived A_star) (j : Fin k) :
    Fin ((ps j).1 + (qs j).1) → Fin (flatCard ps + flatCard qs) :=
  Fin.append (fun i ↦ Fin.castAdd (flatCard qs) (flatEquiv ps ⟨j, i⟩))
    (fun i ↦ Fin.natAdd (flatCard ps) (flatEquiv qs ⟨j, i⟩))
omit [M ⊨ zfcTheory] [zfcMorleyLang.Structure A_star] [A_star ⊨ zfcMorleyTheory M r hr] in
private lemma flatTerm_eq_of_eqHyps {k : ℕ} (ps qs : Fin k → PreDerived A_star)
    (x : Fin (flatCard ps + flatCard qs) → ZfcOmegaStar M)
    (hx : ∀ j : Fin k, mSat hr (eqSkolemFormula (ps j).2.1 (qs j).2.1)
      (fun i ↦ (x (eqIdx ps qs j i)).val)) (j : Fin k) :
    @Term.realize zfcSkolemLang M (zfcSkolemModelStructure M r hr) (Fin (flatCard ps))
      (fun i ↦ (x (Fin.castAdd (flatCard qs) i)).val) (flatTerm ps j) =
    @Term.realize zfcSkolemLang M (zfcSkolemModelStructure M r hr) (Fin (flatCard qs))
      (fun i ↦ (x (Fin.natAdd (flatCard ps) i)).val) (flatTerm qs j) := by
  let _ := zfcSkolemModelStructure M r hr; have hj := hx j
  rw [mSat, eqIdx, append_comp_val, realize_eqSkolemFormula] at hj
  rw [flatTerm, Term.realize_relabel, flatTerm, Term.realize_relabel]; exact hj
private theorem realize_subst_congr_of_equiv {k : ℕ} (φ : zfcSkolemLang.BoundedFormula Empty k)
    (ps qs : Fin k → PreDerived A_star) (heq : ∀ j : Fin k, derivedEquiv (ps j) (qs j)) :
    Structure.RelMap (L := zfcMorleyLang)
        (φ.substBound (fun j ↦ (flatTerm ps j).relabel Sum.inr)) (flatTuple ps) ↔
      Structure.RelMap (L := zfcMorleyLang)
        (φ.substBound (fun j ↦ (flatTerm qs j).relabel Sum.inr)) (flatTuple qs) := by
  let _ := zfcSkolemModelStructure M r hr
  let sub (xs : Fin k → PreDerived A_star) :=
    φ.substBound fun j ↦ (flatTerm xs j).relabel Sum.inr
  have hImp (ps' qs' : Fin k → PreDerived A_star) (heq' : ∀ j, derivedEquiv (ps' j) (qs' j))
      (h : Structure.RelMap (L := zfcMorleyLang) (sub ps') (flatTuple ps')) :
      Structure.RelMap (L := zfcMorleyLang) (sub qs') (flatTuple qs') := by
    let A' := Fin.append (flatTuple ps') (flatTuple qs')
    rw [← funext (Fin.append_right (flatTuple ps') (flatTuple qs'))]
    refine star_relMap_imp_list hr _ (⟨flatCard ps', sub ps', Fin.castAdd _⟩ :: List.ofFn
      fun j : Fin k ↦ ⟨(ps' j).1 + (qs' j).1, eqSkolemFormula (ps' j).2.1 (qs' j).2.1,
        eqIdx ps' qs' j⟩) _ (sub qs') (Fin.natAdd _) (fun x hx ↦ ?_) A' (by
      simp only [List.mem_cons, List.mem_ofFn, forall_eq_or_imp,
        forall_exists_index, forall_apply_eq_imp_iff]
      exact ⟨by rwa [show A' ∘ Fin.castAdd _ = flatTuple ps' from funext (Fin.append_left _ _)],
        fun j ↦ by simpa only [derivedEquiv, A', eqIdx, append_flatTuple_comp] using heq' j⟩)
    have hts := funext (flatTerm_eq_of_eqHyps hr ps' qs' x
      (fun j ↦ hx _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩))))
    have hl := hx _ List.mem_cons_self
    simp only [mSat, sub, BoundedFormula.realize_substBound, Term.realize_relabel] at hl ⊢
    rwa [show (fun j ↦ Term.realize (Sum.elim Empty.elim (fun i ↦
      (x (Fin.natAdd (flatCard ps') i)).val) ∘ Sum.inr) (flatTerm qs' j)) = _ from hts.symm]
  exact ⟨hImp ps qs heq, hImp qs ps fun j ↦ (derivedEquiv_equivalence hr).symm (heq j)⟩
private lemma applyFuncPre_congr {k : ℕ} (f : zfcSkolemLang.Functions k)
    (ps qs : Fin k → PreDerived A_star) (heq : ∀ j : Fin k, derivedEquiv (ps j) (qs j)) :
    derivedEquiv (applyFuncPre f ps) (applyFuncPre f qs) := by
  let _ := zfcSkolemModelStructure M r hr; let A := Fin.append (flatTuple ps) (flatTuple qs)
  change Structure.RelMap (L := zfcMorleyLang)
    (eqSkolemFormula (Term.func f (flatTerm ps)) (Term.func f (flatTerm qs))) (A ∘ fun i ↦ i)
  refine star_relMap_imp_list hr _ (List.ofFn fun j : Fin k ↦ ⟨(ps j).1 + (qs j).1,
      eqSkolemFormula (ps j).2.1 (qs j).2.1, eqIdx ps qs j⟩) _ _ (fun i ↦ i) (fun x hx ↦ ?_)
    A (by simpa only [derivedEquiv, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, eqIdx, A, append_flatTuple_comp] using heq)
  rw [mSat, show (fun i ↦ (x i).val) = Fin.append (fun i ↦ (x (Fin.castAdd (flatCard qs) i)).val)
      (fun i ↦ (x (Fin.natAdd (flatCard ps) i)).val) from funext (Fin.addCases (by simp)
      (by simp)), realize_eqSkolemFormula, Term.realize_func, Term.realize_func]
  exact congrArg (Structure.funMap f)
    (funext (flatTerm_eq_of_eqHyps hr ps qs x fun j ↦ hx _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
private lemma relMapPre_congr {k : ℕ} (R : zfcSkolemLang.Relations k)
    (ps qs : Fin k → PreDerived A_star) (heq : ∀ j : Fin k, derivedEquiv (ps j) (qs j)) :
    relMapPre R ps ↔ relMapPre R qs :=
  realize_subst_congr_of_equiv hr (R.boundedFormula fun j ↦ &j) ps qs heq
end PreDerivedCongr

/-- Canonical `zfcSkolemLang.Structure` on `ZfcDerived M r hr A_star`. -/
noncomputable instance instStructureZfcSkolemLangZfcDerived :
    zfcSkolemLang.Structure (ZfcDerived M r hr A_star) where
  funMap {_} f xs :=
    Quotient.mk (derivedSetoid M r hr A_star) (applyFuncPre f (fun j ↦ Quotient.out (xs j)))
  RelMap {_} R xs := relMapPre R (fun j ↦ Quotient.out (xs j))

/-- Canonical `Language.setTheory.Structure` reduct on `ZfcDerived M r hr A_star`. -/
@[instance_reducible]
noncomputable instance instStructureSetTheoryZfcDerived :
    Language.setTheory.Structure (ZfcDerived M r hr A_star) :=
  setTheoryToSkolem.reduct (ZfcDerived M r hr A_star)

@[simp]
theorem funMap_derived_mk {k : ℕ} (f : zfcSkolemLang.Functions k)
    (ps : Fin k → PreDerived A_star) :
    Structure.funMap (L := zfcSkolemLang) f
        (fun j ↦ Quotient.mk (derivedSetoid M r hr A_star) (ps j)) =
      Quotient.mk (derivedSetoid M r hr A_star) (applyFuncPre f ps) :=
  Quotient.sound (applyFuncPre_congr hr f _ ps fun j ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk (derivedSetoid M r hr A_star) (ps j))))

@[simp]
theorem relMap_derived_mk {k : ℕ} (R : zfcSkolemLang.Relations k)
    (ps : Fin k → PreDerived A_star) :
    Structure.RelMap (L := zfcSkolemLang) R
        (fun j ↦ Quotient.mk (derivedSetoid M r hr A_star) (ps j)) ↔ relMapPre R ps :=
  relMapPre_congr hr R _ ps fun j ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk (derivedSetoid M r hr A_star) (ps j)))

private theorem realize_term_derived {k : ℕ} (t : zfcSkolemLang.Term (Empty ⊕ Fin k))
    (ps : Fin k → PreDerived A_star) :
    t.realize (Sum.elim Empty.elim (fun j ↦ Quotient.mk (derivedSetoid M r hr A_star) (ps j))) =
      Quotient.mk (derivedSetoid M r hr A_star) ⟨flatCard ps,
        (t.relabel (Sum.elim Empty.elim id)).subst (flatTerm ps), flatTuple ps⟩ := by
  let _ := zfcSkolemModelStructure M r hr
  induction t with
  | var x =>
    cases x with | inl e => exact e.elim | inr j => ?_
    apply Quotient.sound; let g₁ := Fin.append (fun i ↦ flatEquiv ps ⟨j, i⟩) id
    change derivedEquiv _ _; dsimp only [derivedEquiv]
    rw [← show flatTuple ps ∘ g₁ = Fin.append (ps j).2.2 (flatTuple ps) from by
      rw [comp_append]; congr 1; exact funext (flatTuple_apply ps j)]
    exact star_relMap_comp hr _ g₁ (fun _ ↦ by
      dsimp only [Term.relabel, Term.subst]
      rw [mSat, append_comp_val, realize_eqSkolemFormula, flatTerm, Term.realize_relabel]; rfl) _
  | func f ts ih =>
    simp only [Term.realize_func, ih, funMap_derived_mk]; apply Quotient.sound
    let qs : Fin _ → PreDerived A_star := fun l ↦
      ⟨flatCard ps, ((ts l).relabel (Sum.elim Empty.elim id)).subst (flatTerm ps), flatTuple ps⟩
    let g₁ : Fin (flatCard qs + flatCard ps) → Fin (flatCard ps) :=
      Fin.append (fun idx ↦ ((flatEquiv qs).symm idx).2) id
    change derivedEquiv (applyFuncPre f qs) _; dsimp only [derivedEquiv, applyFuncPre]
    rw [← show flatTuple ps ∘ g₁ = Fin.append (flatTuple qs) (flatTuple ps) by
      rw [comp_append]; rfl]
    refine star_relMap_comp hr _ g₁ (fun x ↦ ?_) (flatTuple ps)
    rw [mSat, append_comp_val, realize_eqSkolemFormula]
    simp only [Term.relabel, Term.subst, Term.realize_func, flatTerm, Term.realize_relabel]
    exact congrArg (Structure.funMap f) (funext fun l ↦ congrArg (fun fn ↦ Term.realize fn
      (qs l).2.1) (funext fun i ↦ by dsimp; rw [(flatEquiv qs).symm_apply_apply ⟨l, i⟩]))

/-- Realization of any `zfcSkolemLang`-formula `φ` on derived elements `[p_j]` coincides with
realization of the Morleyized relation `R_{φ(t₁,…,tₖ)}` in `A_star`. -/
theorem claimD_realize_iff :
    ∀ {k : ℕ} (φ : zfcSkolemLang.BoundedFormula Empty k) (ps : Fin k → PreDerived A_star),
      φ.Realize (L := zfcSkolemLang) Empty.elim
          (fun j ↦ (Quotient.mk (derivedSetoid M r hr A_star) (ps j))) ↔
        Structure.RelMap (L := zfcMorleyLang)
          (φ.substBound (fun j ↦ (flatTerm ps j).relabel Sum.inr)) (flatTuple ps) := by
  let _ := zfcSkolemModelStructure M r hr; intro k φ; induction φ with
  | falsum =>
    intro ps; exact ⟨False.elim, fun h ↦ (star_relMap_not_iff hr _ (flatTuple ps)).mp
      (star_relMap_comp hr (∼⊥) id (fun _ ↦ by simp [mSat]) (flatTuple ps)) h⟩
  | equal t₁ t₂ =>
    intro ps; dsimp only [BoundedFormula.Realize]
    rw [realize_term_derived hr t₁ ps, realize_term_derived hr t₂ ps, Quotient.eq]
    let g₁ := Fin.append (fun i : Fin (flatCard ps) ↦ i) (fun i ↦ i)
    change derivedEquiv _ _ ↔ _; dsimp only [derivedEquiv]
    rw [← show flatTuple ps ∘ g₁ = Fin.append (flatTuple ps) (flatTuple ps) by
      rw [comp_append]; rfl]
    refine star_relMap_iff_of_model hr _ g₁ _ (fun i ↦ i) (fun x ↦ ?_) (flatTuple ps)
    rw [mSat, mSat, append_comp_val, realize_eqSkolemFormula, BoundedFormula.realize_substBound]
    have ht (t : zfcSkolemLang.Term (Empty ⊕ Fin _)) : t.realize (Sum.elim Empty.elim fun j ↦
        ((flatTerm ps j).relabel Sum.inr).realize (Sum.elim Empty.elim fun i ↦ (x i).val)) =
        ((t.relabel (Sum.elim Empty.elim id)).subst (flatTerm ps)).realize
          (fun i ↦ (x i).val) := by
      rw [Term.realize_subst, Term.realize_relabel]; exact congrArg (fun fn ↦ Term.realize fn t)
        (funext (Sum.rec (fun e ↦ e.elim) fun j ↦ by dsimp; rw [Term.realize_relabel]; rfl))
    dsimp only [BoundedFormula.Realize]; rw [ht t₁, ht t₂]
  | rel R ts =>
    intro ps; dsimp only [BoundedFormula.Realize]; simp_rw [realize_term_derived hr _ ps]
    rw [relMap_derived_mk]
    let qs : Fin _ → PreDerived A_star := fun l ↦
      ⟨flatCard ps, ((ts l).relabel (Sum.elim Empty.elim id)).subst (flatTerm ps), flatTuple ps⟩
    change relMapPre R qs ↔ _; dsimp only [relMapPre]
    let g₁ : Fin (flatCard qs) → Fin (flatCard ps) := fun idx ↦ ((flatEquiv qs).symm idx).2
    refine star_relMap_iff_of_model hr _ g₁ _ (fun i : Fin (flatCard ps) ↦ i)
      (fun x ↦ ?_) (flatTuple ps)
    dsimp only [mSat]; rw [BoundedFormula.realize_substBound, BoundedFormula.realize_rel]
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun l ↦ ?_))
    simp only [qs, g₁, flatTerm, Term.realize_relabel, Term.realize_subst]
    refine congrArg (fun fn ↦ Term.realize (M := M) fn (ts l))
      (funext (Sum.rec (fun e ↦ e.elim) fun j ↦ congrArg (fun fn ↦ Term.realize (M := M) fn
        (ps j).2.1) (funext fun i ↦ by
        dsimp only [Function.comp_apply, Sum.elim_inr, id_eq]
        exact congrArg (fun idx ↦ (x idx.2).val)
          ((flatEquiv qs).symm_apply_apply ⟨l, flatEquiv ps ⟨j, i⟩⟩))))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ps; dsimp only [BoundedFormula.Realize]; rw [ih₁ ps, ih₂ ps]
    let f1 := φ₁.substBound (fun j ↦ (flatTerm ps j).relabel Sum.inr)
    let f2 := φ₂.substBound (fun j ↦ (flatTerm ps j).relabel Sum.inr)
    let f12 := (φ₁.imp φ₂).substBound (fun j ↦ (flatTerm ps j).relabel Sum.inr)
    refine ⟨fun himp ↦ ?_, fun h12 h1 ↦ star_relMap_imp_list hr (flatCard ps)
      [⟨_, f12, id⟩, ⟨_, f1, id⟩] _ f2 id (fun x hx ↦ ?_) (flatTuple ps)
      (by simpa using ⟨h12, h1⟩)⟩
    · by_cases h1 : Structure.RelMap (L := zfcMorleyLang) f1 (flatTuple ps)
      · exact star_relMap_imp1 hr f2 id f12 id (fun _ hx _ ↦ by
          simpa [mSat, f12, f2] using hx) (flatTuple ps) (himp h1)
      · exact star_relMap_imp1 hr (∼f1) id f12 id (fun _ hx h ↦ absurd h (by
          simpa [mSat, f1] using hx)) (flatTuple ps) ((star_relMap_not_iff hr f1 _).mpr h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mSat,
        f12, f1, f2, BoundedFormula.realize_substBound, BoundedFormula.realize_imp] at hx ⊢
      exact hx.1 hx.2
  | @all k' ψ ih =>
    intro ps; rw [BoundedFormula.realize_all]
    let N := flatCard ps; let a := flatTuple ps
    let mkD := Quotient.mk (derivedSetoid M r hr A_star)
    let σ₀ : Fin (k' + 1) → zfcSkolemLang.Term (Empty ⊕ Fin (N + 1)) := Fin.snoc (fun j : Fin k' ↦
      ((flatTerm ps j).relabel Sum.inr).relabel (Sum.map id Fin.castSucc)) (&(Fin.last N))
    let ψ' : zfcSkolemLang.BoundedFormula Empty (N + 1) := ψ.substBound σ₀
    change (∀ x, _) ↔ Structure.RelMap (L := zfcMorleyLang) ψ'.all a
    have hσ₀ (u : Fin N → M) (y : M) :
        (fun j ↦ (σ₀ j).realize (Sum.elim Empty.elim (Fin.snoc u y))) =
          Fin.snoc (fun j ↦ (flatTerm ps j).realize u) y := funext <| Fin.lastCases
      (by simp [σ₀]) fun j ↦ by
        simp only [σ₀, Fin.snoc_castSucc, Term.realize_relabel]; congr 1; ext _; simp
    constructor
    · intro hAll; by_contra hNot
      let fWit : zfcSkolemLang.Term (Fin N) := Term.func (.inr (trZeroFormula r (∼ψ'))) Term.var
      let substWit : Fin (N + 1) → zfcSkolemLang.Term (Empty ⊕ Fin N) :=
        Fin.snoc (fun i : Fin N ↦ &i) (fWit.relabel Sum.inr)
      have hsub (v : Fin N → M) : (fun i ↦ (substWit i).realize (Sum.elim Empty.elim v)) =
          Fin.snoc v (fWit.realize v) := funext <| Fin.lastCases
        (by simp [substWit, Term.realize_relabel]) (fun _ ↦ by simp [substWit])
      have hNotWit : Structure.RelMap (L := zfcMorleyLang) (∼(ψ'.substBound substWit)) a := by
        refine star_relMap_imp1 hr (∼ψ'.all) (fun i ↦ i) _ (fun i ↦ i) (fun x hx ↦ ?_) a
          ((star_relMap_not_iff hr ψ'.all a).mpr hNot)
        simp only [mSat, BoundedFormula.realize_not, BoundedFormula.realize_all] at hx
        push Not at hx; obtain ⟨y, hy⟩ := hx
        have hfw := (realize_trZeroFormula_iff hr (∼ψ') _).mp (definableSkolemFn_spec r
          (strictLinearOrderSent_of_wellOrderTheory hr) (a1LeastSent_of_wellOrderTheory hr)
          _ _ ⟨y, (realize_trZeroFormula_iff hr (∼ψ') _).mpr hy⟩).1
        dsimp only [mSat]
        rwa [BoundedFormula.realize_not, BoundedFormula.realize_substBound, hsub]
      let qWit : PreDerived A_star := ⟨N, fWit, a⟩
      have hAllQ := hAll (mkD qWit); rw [← comp_snoc_val mkD ps qWit] at hAllQ
      obtain ⟨g, harg, hev⟩ := snoc_flat_map ps qWit (fun i ↦ i) (fun i ↦ i) a rfl rfl
      refine (star_relMap_not_iff hr _ a).mp hNotWit (star_relMap_imp1 hr _ g _ (fun i ↦ i)
        (fun x hx ↦ ?_) a (by simpa [harg] using (ih (Fin.snoc ps qWit)).mp hAllQ))
      simp only [mSat, BoundedFormula.realize_substBound, ψ', hsub] at hx ⊢
      rw [hσ₀]; rwa [hev (fun i ↦ (x i).val)] at hx
    · intro hAll x; obtain ⟨q, rfl⟩ := Quotient.exists_rep x
      rw [← comp_snoc_val mkD ps q]; refine (ih (Fin.snoc ps q)).mpr ?_
      let A := Fin.append a q.2.2
      obtain ⟨g, harg, hev⟩ := snoc_flat_map ps q (Fin.castAdd q.1) (Fin.natAdd N) A
        (funext (Fin.append_left a q.2.2)) (funext (Fin.append_right a q.2.2))
      rw [← harg]; refine star_relMap_imp1 hr ψ'.all (Fin.castAdd q.1) _ g (fun u hu ↦ ?_) A
        (by rwa [show A ∘ Fin.castAdd q.1 = a from funext (Fin.append_left a q.2.2)])
      simp only [mSat, ψ', BoundedFormula.realize_all, BoundedFormula.realize_substBound] at hu ⊢
      have huy0 := hu (q.2.1.realize (fun i ↦ (u (Fin.natAdd N i)).val))
      rw [hσ₀] at huy0; rwa [hev (fun i ↦ (u i).val)]

/-- Single-context satisfaction transfer for terms over a shared tuple `a : Fin n → A_star`. -/
theorem claimD_realize_same_iff {n k : ℕ} (φ : zfcSkolemLang.BoundedFormula Empty k)
    (ts : Fin k → zfcSkolemLang.Term (Fin n)) (a : Fin n → A_star) :
    φ.Realize (L := zfcSkolemLang) Empty.elim
        (fun j ↦ (Quotient.mk (derivedSetoid M r hr A_star) ⟨n, ts j, a⟩)) ↔
      Structure.RelMap (L := zfcMorleyLang)
        (φ.substBound (fun j ↦ (ts j).relabel Sum.inr)) a := by
  let _ := zfcSkolemModelStructure M r hr
  let ps : Fin k → PreDerived A_star := fun j ↦ ⟨n, ts j, a⟩
  rw [claimD_realize_iff hr φ ps]
  refine star_relMap_iff_of_model hr _ (fun idx ↦ ((flatEquiv ps).symm idx).2) _ (fun i ↦ i)
    (fun x ↦ ?_) a
  simp only [mSat, BoundedFormula.realize_substBound, flatTerm, Term.realize_relabel]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun j ↦
    congrArg (fun fn ↦ Term.realize fn (ts j)) (funext fun i ↦ by
      dsimp only [Function.comp_apply, Sum.elim_inr]
      rw [(flatEquiv ps).symm_apply_apply ⟨j, i⟩])))

/-- Canonical embedding `j_A : A_star → ZfcDerived M r hr A_star` mapping `a ↦ [⟨id, a⟩]`. -/
def jDerived (a : A_star) : ZfcDerived M r hr A_star :=
  Quotient.mk (derivedSetoid M r hr A_star) ⟨1, Term.var 0, ![a]⟩

/-- `jDerived` is injective. -/
theorem jDerived_injective : Function.Injective (jDerived hr (A_star := A_star)) := by
  let _ := zfcOmegaStarStructure M r hr; let _ := zfcSkolemModelStructure M r hr; intro a₁ a₂ h
  have hA := star_alls_transfer hr (Relations.boundedFormula (L := zfcMorleyLang)
    (eqSkolemFormula (Term.var (0 : Fin 1)) (Term.var (0 : Fin 1))) (fun i : Fin 2 ↦ &i) ⟹
    (&0 =' &1)) (fun x ↦ by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel,
        BoundedFormula.realize_bdEqual, realize_boundVar, zfcOmegaStarStructure_relMap]
      intro hx; rw [show (fun i : Fin 2 ↦ (x i).val) = Fin.append ![(x 0).val] ![(x 1).val] from
        funext fun i ↦ by fin_cases i <;> rfl, realize_eqSkolemFormula] at hx
      exact ZfcOmegaStar.ext hx) (Fin.append ![a₁] ![a₂])
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel,
    BoundedFormula.realize_bdEqual, realize_boundVar] at hA; exact hA (Quotient.exact h)

private theorem mk_var_eq_jDerived {n : ℕ} (j : Fin n) (a : Fin n → A_star) :
    Quotient.mk (derivedSetoid M r hr A_star) ⟨n, Term.var j, a⟩ = jDerived hr (a j) := by
  let _ := zfcSkolemModelStructure M r hr; apply Quotient.sound
  let g₁ := Fin.append (id : Fin n → Fin n) ![j]
  change derivedEquiv _ _; dsimp only [derivedEquiv]
  rw [← show a ∘ g₁ = Fin.append a ![a j] by rw [comp_append]; congr 1; ext b; fin_cases b; rfl]
  refine star_relMap_comp hr _ g₁ (fun x ↦ by
    rw [mSat, show (fun i ↦ (x (g₁ i)).val) = Fin.append (fun i ↦ (x i).val) ![(x j).val] from by
      ext i; refine Fin.addCases (fun _ ↦ by simp [g₁]) (fun b ↦ by fin_cases b; simp [g₁]) i,
      realize_eqSkolemFormula]; rfl) a

/-- Satisfaction transfer for `zfcSkolemLang`-formulas on tuples in the image of `jDerived`. -/
theorem claimD_jDerived_iff {k : ℕ} (φ : zfcSkolemLang.BoundedFormula Empty k)
    (a : Fin k → A_star) :
    φ.Realize (L := zfcSkolemLang) Empty.elim (jDerived hr ∘ a) ↔
      Structure.RelMap (L := zfcMorleyLang) φ a := by
  rw [show jDerived hr ∘ a = fun j ↦ Quotient.mk (derivedSetoid M r hr A_star)
      ⟨k, Term.var j, a⟩ from funext fun j ↦ (mk_var_eq_jDerived hr j a).symm,
    claimD_realize_same_iff hr φ Term.var a]
  exact star_relMap_iff_of_model hr _ id φ id
    (fun _ ↦ by let _ := zfcSkolemModelStructure M r hr; simp [mSat]) a

/-- Realization of `Language.setTheory`-formulas in `ZfcDerived` agrees with realization of their
`setTheoryToSkolem`-translations. -/
theorem realize_setTheory_zfcDerived_iff {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty k)
    (xs : Fin k → ZfcDerived M r hr A_star) :
    φ.Realize Empty.elim xs ↔ (setTheoryToSkolem.onBoundedFormula φ).Realize Empty.elim xs :=
  (LHom.realize_onBoundedFormula setTheoryToSkolem φ).symm

/-- Any `Language.setTheory`-sentence true in `M` transfers to `ZfcDerived M r hr A_star`. -/
theorem derived_realize_sentence_of_model (σ : Language.setTheory.Sentence) (hMσ : M ⊨ σ) :
    ZfcDerived M r hr A_star ⊨ σ := by
  let _ := zfcSkolemModelStructure M r hr; let σ₀ := setTheoryToSkolem.onBoundedFormula σ
  have hD := (claimD_jDerived_iff hr σ₀ Fin.elim0).mpr <|
    star_relMap_comp hr (A_star := A_star) σ₀ (fun i ↦ i) (fun x ↦ by
      rw [mSat, ← empty_elim_eq (default : Empty → M),
        ← Subsingleton.elim (default : Fin 0 → M) (fun i ↦ (x i).val)]
      exact (realize_setTheory_skolemModel hr σ default default).mpr hMσ) Fin.elim0
  change BoundedFormula.Realize σ default default
  rw [empty_elim_eq (default : Empty → _), realize_setTheory_zfcDerived_iff hr]
  simpa only [Subsingleton.elim (default : Fin 0 → _) (jDerived hr ∘ Fin.elim0)] using hD

/-- `ZfcDerived M r hr A_star` models `zfcTheory`. -/
theorem derived_models_zfcTheory : ZfcDerived M r hr A_star ⊨ zfcTheory :=
  ⟨fun σ hσ ↦ derived_realize_sentence_of_model hr σ
    (Theory.realize_sentence_of_mem zfcTheory hσ)⟩

/-- `ZfcDerived M r hr A_star` models `wellOrderTheory r`. -/
theorem derived_models_wellOrder : ZfcDerived M r hr A_star ⊨ wellOrderTheory r :=
  ⟨fun σ hσ ↦ derived_realize_sentence_of_model hr σ
    (Theory.realize_sentence_of_mem (wellOrderTheory r) hσ)⟩

/-- Countability of `ZfcDerived M r hr A_star` when `A_star` is countable. -/
instance instCountableZfcDerived [Countable A_star] : Countable (ZfcDerived M r hr A_star) :=
  Quotient.countable

/-- Nonemptiness of `ZfcDerived M r hr A_star` when `A_star` is nonempty. -/
instance instNonemptyZfcDerived [Nonempty A_star] : Nonempty (ZfcDerived M r hr A_star) :=
  ⟨jDerived hr (Classical.arbitrary A_star)⟩

/-- Identification of the internal natural numbers `ω^A` of `ZfcDerived M r hr A_star` with
`Set.range (jDerived hr)`. -/
theorem mem_range_jDerived_iff_isNat (b : ZfcDerived M r hr A_star) :
    b ∈ Set.range (jDerived hr (A_star := A_star)) ↔ isNatFormula.Realize Empty.elim ![b] := by
  let _ := zfcOmegaStarStructure M r hr; let _ := zfcSkolemModelStructure M r hr
  let isNat₀ := setTheoryToSkolem.onBoundedFormula isNatFormula
  constructor
  · rintro ⟨a, rfl⟩
    rw [realize_setTheory_zfcDerived_iff hr,
      show ![jDerived hr a] = jDerived hr ∘ ![a] from funext fun i ↦ by fin_cases i; rfl]
    change isNat₀.Realize (L := zfcSkolemLang) Empty.elim (jDerived hr ∘ ![a])
    rw [claimD_jDerived_iff hr isNat₀ ![a] ]
    exact star_relMap_comp hr isNat₀ (fun i ↦ i) (fun x ↦ by
      rw [mSat, realize_setTheory_skolemModel hr, show (fun i : Fin 1 ↦ (x i).val) =
        ![(x 0).val] from funext fun i ↦ by fin_cases i; rfl]; exact (x 0).isNat) ![a]
  · intro hb; obtain ⟨⟨n, t, a⟩, rfl⟩ := Quotient.exists_rep b
    rw [realize_setTheory_zfcDerived_iff hr, show ![Quotient.mk (derivedSetoid M r hr A_star)
        ⟨n, t, a⟩] = fun j ↦ Quotient.mk (derivedSetoid M r hr A_star) ⟨n, (fun _ ↦ t) j, a⟩ by
        exact funext fun j ↦ by fin_cases j; rfl] at hb
    change isNat₀.Realize (L := zfcSkolemLang) Empty.elim _ at hb
    rw [claimD_realize_same_iff hr isNat₀ (fun _ ↦ t) a] at hb
    let rhsArgs : Fin (n + 1) → zfcMorleyLang.Term (Empty ⊕ Fin n) :=
      Fin.append (fun i : Fin n ↦ &i) ![Term.func (L := zfcMorleyLang) t fun i ↦ &i]
    have hAθ := star_alls_transfer hr (Relations.boundedFormula (L := zfcMorleyLang)
      (isNat₀.substBound (fun _ ↦ t.relabel Sum.inr)) (fun i : Fin n ↦ &i) ⟹
      Relations.boundedFormula (L := zfcMorleyLang) (eqSkolemFormula t (Term.var 0)) rhsArgs)
      (fun x ↦ by
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel, realize_boundVar,
          zfcOmegaStarStructure_relMap, BoundedFormula.realize_substBound, isNat₀,
          realize_setTheory_skolemModel hr, Term.realize_relabel]
        intro hnat
        rw [show (fun _ : Fin 1 ↦ Term.realize ((Sum.elim Empty.elim
            fun i ↦ (x i).val) ∘ Sum.inr) t) = ![t.realize (fun i ↦ (x i).val)] from
          funext fun j ↦ by fin_cases j; rfl] at hnat
        rw [show (fun i ↦ (Term.realize (Sum.elim Empty.elim x) (rhsArgs i)).val) =
            Fin.append (fun i ↦ (x i).val) ![t.realize (fun i ↦ (x i).val)] by
          ext i; refine Fin.addCases (fun _ ↦ by simp [rhsArgs]) (fun k ↦ by
            fin_cases k; simp [rhsArgs, Term.realize_func, zfcOmegaStarStructure_funMap_val,
              hnat]) i, realize_eqSkolemFormula]; rfl) a
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel, realize_boundVar] at hAθ
    rw [show (fun i : Fin (n + 1) ↦ Term.realize (Sum.elim Empty.elim a) (rhsArgs i)) =
        Fin.append a ![Structure.funMap (L := zfcMorleyLang) t a] by
      ext i; refine Fin.addCases (fun _ ↦ by simp [rhsArgs]) (fun k ↦ by
        fin_cases k; simp [rhsArgs, Term.realize_func]) i] at hAθ
    exact ⟨Structure.funMap (L := zfcMorleyLang) t a,
      (Quotient.sound (s := derivedSetoid M r hr A_star) (hAθ hb)).symm⟩

end DerivedCore

end DerivedModel

section TransferAndMainTheorem

private lemma bfSeq_forth_finset {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
    {δ : Ordinal.{0}} {P : Ordinal.{0} → Set (FinitePartialIso L M N)}
    (hP : IsFiniteBackAndForthSeq δ P) (s : Finset M) {ξ : Ordinal.{0}}
    (hξ : ξ + (s.card : Ordinal.{0}) ≤ δ) {p : FinitePartialIso L M N}
    (hp : p ∈ P (ξ + (s.card : Ordinal.{0}))) : ∃ p' ∈ P ξ, p ≤ p' ∧ (s : Set M) ⊆ p'.dom := by
  let _ := Classical.decEq M; induction s using Finset.induction generalizing p with
  | empty => exact ⟨p, by simpa using hp, le_rfl, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, ← add_assoc] at hξ hp
    obtain ⟨p₁, hp₁, hpp₁, ha₁⟩ := hP.forth ((Order.lt_succ _).trans_le hξ) p hp a
    obtain ⟨p', hp', hp₁p', hs'⟩ := ih (le_trans le_self_add hξ) hp₁
    exact ⟨p', hp', hpp₁.trans hp₁p', Finset.coe_insert a s ▸
      Set.insert_subset (FinitePartialIso.dom_le_dom hp₁p' ha₁) hs'⟩
private lemma bfSeq_back_finset {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
    {δ : Ordinal.{0}} {P : Ordinal.{0} → Set (FinitePartialIso L M N)}
    (hP : IsFiniteBackAndForthSeq δ P) (s : Finset N) {ξ : Ordinal.{0}}
    (hξ : ξ + (s.card : Ordinal.{0}) ≤ δ) {p : FinitePartialIso L M N}
    (hp : p ∈ P (ξ + (s.card : Ordinal.{0}))) : ∃ p' ∈ P ξ, p ≤ p' ∧ (s : Set N) ⊆ p'.cod :=
  let ⟨q, hq, hpq, hs⟩ := bfSeq_forth_finset hP.symm s hξ (by simpa using hp)
  ⟨q.symm, hq, FinitePartialIso.symm_le_iff.mp hpq, by simpa using hs⟩

section DerivedMapHelpers
variable {M : Type*} [Language.setTheory.Structure M] [Nonempty M] [M ⊨ zfcTheory]
  {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r)
  {X_star Y_star : Type*} [zfcMorleyLang.Structure X_star] [zfcMorleyLang.Structure Y_star]
  [X_star ⊨ zfcMorleyTheory M r hr] [Y_star ⊨ zfcMorleyTheory M r hr]
private def derivedSet (D : Set X_star) : Set (ZfcDerived M r hr X_star) :=
  {x | ∃ (n : ℕ) (t : zfcSkolemLang.Term (Fin n)) (a : Fin n → D),
    x = Quotient.mk (derivedSetoid M r hr X_star) ⟨n, t, fun i ↦ (a i).1⟩}
private noncomputable def derivedMap {D : Set X_star} {C : Set Y_star} (e : D ≃ C)
    (x : ZfcDerived M r hr X_star) (hx : x ∈ derivedSet hr D) : ZfcDerived M r hr Y_star :=
  Quotient.mk (derivedSetoid M r hr Y_star)
    ⟨hx.choose, hx.choose_spec.choose, fun i ↦ (e (hx.choose_spec.choose_spec.choose i) : Y_star)⟩
private lemma derivedMap_mem {D : Set X_star} {C : Set Y_star} (e : D ≃ C)
    (x : ZfcDerived M r hr X_star) (hx : x ∈ derivedSet hr D) :
    derivedMap hr e x hx ∈ derivedSet hr C :=
  ⟨hx.choose, hx.choose_spec.choose, fun i ↦ e (hx.choose_spec.choose_spec.choose i), rfl⟩
private lemma fpi_eqSkolem_iff (p : FinitePartialIso zfcMorleyLang X_star Y_star) {n₀ n₁ : ℕ}
    (t₀ : zfcSkolemLang.Term (Fin n₀)) (t₁ : zfcSkolemLang.Term (Fin n₁))
    (a₀ : Fin n₀ → ↥p.dom) (a₁ : Fin n₁ → ↥p.dom) :
    Structure.RelMap (L := zfcMorleyLang) (eqSkolemFormula t₀ t₁)
        (Fin.append (fun i ↦ (a₀ i).1) (fun i ↦ (a₁ i).1)) ↔
      Structure.RelMap (L := zfcMorleyLang) (eqSkolemFormula t₀ t₁) (Fin.append
        (fun i ↦ (p.toEquiv (a₀ i) : Y_star)) (fun i ↦ (p.toEquiv (a₁ i) : Y_star))) := by
  have h := p.map_rel (eqSkolemFormula t₀ t₁ : zfcMorleyLang.Relations _) (Fin.append a₀ a₁)
    Term.var
  change Structure.RelMap _ (Subtype.val ∘ Fin.append a₀ a₁) ↔ Structure.RelMap _
    ((fun x : ↥p.dom ↦ (p.toEquiv x : Y_star)) ∘ Fin.append a₀ a₁) at h
  rwa [comp_append, comp_append] at h
private lemma derivedMap_fpi (p : FinitePartialIso zfcMorleyLang X_star Y_star)
    {x : ZfcDerived M r hr X_star} {n : ℕ} (t : zfcSkolemLang.Term (Fin n)) (a : Fin n → ↥p.dom)
    (hx : x ∈ derivedSet hr p.dom)
    (h : x = Quotient.mk (derivedSetoid M r hr X_star) ⟨n, t, fun i ↦ (a i).1⟩) :
    derivedMap hr p.toEquiv x hx =
      Quotient.mk (derivedSetoid M r hr Y_star) ⟨n, t, fun i ↦ (p.toEquiv (a i) : Y_star)⟩ := by
  subst h; exact Quotient.sound <| (fpi_eqSkolem_iff p _ t _ a).mp
    (Quotient.exact hx.choose_spec.choose_spec.choose_spec.symm)
private lemma derivedMap_fpi_symm (p : FinitePartialIso zfcMorleyLang X_star Y_star)
    {y : ZfcDerived M r hr Y_star} {n : ℕ} (t : zfcSkolemLang.Term (Fin n)) (b : Fin n → ↥p.cod)
    (hy : y ∈ derivedSet hr p.cod)
    (h : y = Quotient.mk (derivedSetoid M r hr Y_star) ⟨n, t, fun i ↦ (b i).1⟩) :
    derivedMap hr p.toEquiv.symm y hy = Quotient.mk (derivedSetoid M r hr X_star)
      ⟨n, t, fun i ↦ (p.toEquiv.symm (b i) : X_star)⟩ := by
  subst h; exact Quotient.sound <| (fpi_eqSkolem_iff p _ t _ _).mpr <| by
    have hex : derivedEquiv ⟨hy.choose, hy.choose_spec.choose, _⟩ ⟨n, t, fun i ↦ (b i).1⟩ :=
      Quotient.exact hy.choose_spec.choose_spec.choose_spec.symm
    dsimp only [derivedEquiv] at hex; simpa only [Equiv.apply_symm_apply] using hex
end DerivedMapHelpers

/-- Back-and-forth transfer: `(ω * δ)`-equivalence of `A_star` and `B_star` implies
`δ`-equivalence of their derived models `ZfcDerived M r hr A_star` and
`ZfcDerived M r hr B_star`. -/
theorem derived_infEquivLe_of_star {M : Type*} [Language.setTheory.Structure M] [Nonempty M]
    [M ⊨ zfcTheory] {r : Language.setTheory.BoundedFormula Empty 2}
    (hr : M ⊨ wellOrderTheory r) {A_star B_star : Type*} [zfcMorleyLang.Structure A_star]
    [zfcMorleyLang.Structure B_star] [A_star ⊨ zfcMorleyTheory M r hr]
    [B_star ⊨ zfcMorleyTheory M r hr] [Countable B_star]
    {δ : Ordinal.{0}} (heqv : InfEquivLe zfcMorleyLang ℕ (ω * δ) A_star B_star) :
    InfEquivLe Language.setTheory ℕ δ (ZfcDerived M r hr A_star) (ZfcDerived M r hr B_star) := by
  classical
  obtain ⟨P_star, hP_star⟩ := (infEquivLe_iff_exists_isFiniteBackAndForthSeq (ω * δ)).mp heqv
  let DA := ZfcDerived M r hr A_star; let DB := ZfcDerived M r hr B_star
  let sA := derivedSetoid M r hr A_star; let sB := derivedSetoid M r hr B_star
  let toPE (p : FinitePartialIso zfcMorleyLang A_star B_star) : DA ≃ₚ[Language.setTheory] DB :=
    { dom := { carrier := derivedSet hr p.dom, fun_mem := fun f _ ↦ f.elim }
      cod := { carrier := derivedSet hr p.cod, fun_mem := fun f _ ↦ f.elim }
      toEquiv :=
        { toFun := fun x ↦ ⟨derivedMap hr p.toEquiv x.1 x.2, derivedMap_mem hr p.toEquiv x.1 x.2⟩
          invFun := fun y ↦ ⟨derivedMap hr p.toEquiv.symm y.1 y.2, derivedMap_mem hr _ _ _⟩
          left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext <| let ⟨n, t, a, hxa⟩ := id hx
            (derivedMap_fpi_symm hr p t _ _ (derivedMap_fpi hr p t a hx hxa)).trans <| by
              simpa only [Equiv.symm_apply_apply] using hxa.symm
          right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext <| let ⟨n, t, b, hyb⟩ := id hy
            (derivedMap_fpi hr p t _ _ (derivedMap_fpi_symm hr p t b hy hyb)).trans <| by
              simpa only [Equiv.apply_symm_apply] using hyb.symm
          map_fun' := fun f _ ↦ f.elim
          map_rel' := fun {l} R xs ↦ by
            choose n t a ha using fun j : Fin l ↦ (xs j).2
            let psA : Fin l → PreDerived A_star := fun j ↦ ⟨n j, t j, fun i ↦ (a j i).1⟩
            let psB : Fin l → PreDerived B_star :=
              fun j ↦ ⟨n j, t j, fun i ↦ (p.toEquiv (a j i) : B_star)⟩
            change Structure.RelMap (L := zfcSkolemLang) (M := DB)
                (setTheoryToSkolem.onRelation R)
                (fun j ↦ derivedMap hr p.toEquiv (xs j).1 (xs j).2) ↔
              Structure.RelMap (L := zfcSkolemLang) (M := DA)
                (setTheoryToSkolem.onRelation R) (fun j ↦ (xs j : DA))
            rw [show (fun j ↦ derivedMap hr p.toEquiv (xs j).1 (xs j).2) = fun j ↦
                Quotient.mk sB (psB j) from funext fun j ↦ derivedMap_fpi hr p _ _ _ (ha j),
              show (fun j ↦ (xs j : DA)) = fun j ↦ Quotient.mk sA (psA j) from funext ha,
              relMap_derived_mk, relMap_derived_mk]
            exact (p.map_rel ((setTheoryToSkolem.onRelation R).boundedFormula fun j ↦
              (flatTerm psA j).relabel Sum.inr) (fun idx ↦
              a ((flatEquiv psA).symm idx).1 ((flatEquiv psA).symm idx).2) Term.var).symm } }
  have toPE_le {p p' : FinitePartialIso zfcMorleyLang A_star B_star} (hpp' : p ≤ p') :
      toPE p ≤ toPE p' :=
    PartialEquiv.le_iff.mpr ⟨fun _ ⟨n, t, a, h⟩ ↦ ⟨n, t, fun i ↦ ⟨(a i).1,
        FinitePartialIso.dom_le_dom hpp' (a i).2⟩, h⟩, fun _ ⟨n, t, b, h⟩ ↦ ⟨n, t, fun i ↦
        ⟨(b i).1, FinitePartialIso.cod_le_cod hpp' (b i).2⟩, h⟩, fun ⟨_, ⟨n, t, a, rfl⟩⟩ ↦
      Subtype.ext <| (derivedMap_fpi hr p t a _ rfl).trans <| Eq.trans (congrArg
        (fun f ↦ Quotient.mk sB ⟨n, t, f⟩) (funext fun i ↦
          (FinitePartialIso.toEquiv_apply_of_le hpp' (a i).2).symm))
        (derivedMap_fpi hr p' t _ _ rfl).symm⟩
  have hord (β : Ordinal.{0}) (k : ℕ) (hβ : β < δ) :
      ω * β + (k : Ordinal.{0}) ≤ ω * (β + 1) ∧ ω * (β + 1) ≤ ω * δ :=
    ⟨by rw [mul_add, mul_one]; exact add_le_add_right (Ordinal.natCast_lt_omega0 k).le (ω * β),
      mul_le_mul_right (Order.add_one_le_of_lt hβ) ω⟩
  have hI : IsBackAndForthSeq δ
      (fun ξ ↦ {f : DA ≃ₚ[Language.setTheory] DB | ∃ p ∈ P_star (ω * ξ), f = toPE p}) :=
    { nonempty := let ⟨p, hp⟩ := hP_star.nonempty; ⟨toPE p, p, hp, rfl⟩
      antitone := fun _ _ h₁ h₂ _ ⟨p, hp, h⟩ ↦
        ⟨p, hP_star.antitone (mul_le_mul_right h₁ ω) (mul_le_mul_right h₂ ω) hp, h⟩
      forth := fun β hβ _ ⟨p, hp, hpe⟩ x ↦ by
        subst hpe; obtain ⟨⟨n, t, a⟩, rfl⟩ := Quotient.exists_rep x
        have ⟨hle, hδo⟩ := hord β (Finset.univ.image a).card hβ
        obtain ⟨p', hp', hpp', hd⟩ := bfSeq_forth_finset hP_star _ (hle.trans hδo)
          (hP_star.antitone hle hδo hp)
        exact ⟨toPE p', ⟨p', hp', rfl⟩, toPE_le hpp', ⟨n, t, fun i ↦ ⟨a i, hd (by simp)⟩, rfl⟩⟩
      back := fun β hβ _ ⟨p, hp, hpe⟩ y ↦ by
        subst hpe; obtain ⟨⟨n, t, b⟩, rfl⟩ := Quotient.exists_rep y
        have ⟨hle, hδo⟩ := hord β (Finset.univ.image b).card hβ
        obtain ⟨p', hp', hpp', hc⟩ := bfSeq_back_finset hP_star _ (hle.trans hδo)
          (hP_star.antitone hle hδo hp)
        exact ⟨toPE p', ⟨p', hp', rfl⟩, toPE_le hpp', ⟨n, t, fun i ↦ ⟨b i, hc (by simp)⟩, rfl⟩⟩ }
  exact fun φ hφ ↦ hI.realize_sentenceInf_iff_of_qrank_le φ hφ

section NonIsoHelpers
variable {M : Type*} [Language.setTheory.Structure M] [Nonempty M] [M ⊨ zfcTheory]
  {r : Language.setTheory.BoundedFormula Empty 2} (hr : M ⊨ wellOrderTheory r)
private lemma jDerived_funMap_skolemTrunc {C_star : Type*} [zfcMorleyLang.Structure C_star]
    [C_star ⊨ zfcMorleyTheory M r hr] {n : ℕ} (t : zfcMorleyLang.Functions n)
    (c : Fin n → C_star) : (skolemTruncGraphFormula r t).Realize Empty.elim
      (Fin.snoc (jDerived hr ∘ c) (jDerived hr (Structure.funMap (L := zfcMorleyLang) t c))) := by
  let _ := zfcOmegaStarStructure M r hr; let _ := zfcSkolemModelStructure M r hr
  let skT := setTheoryToSkolem.onBoundedFormula (skolemTruncGraphFormula r t)
  rw [realize_setTheory_zfcDerived_iff hr]
  change skT.Realize (L := zfcSkolemLang) Empty.elim _
  rw [← Fin.comp_snoc, claimD_jDerived_iff hr]
  let args : Fin (n + 1) → zfcMorleyLang.Term (Empty ⊕ Fin n) :=
    Fin.snoc (fun i ↦ &i) (Term.func t fun i ↦ &i)
  simpa [BoundedFormula.realize_rel, show (fun i ↦ Term.realize (Sum.elim Empty.elim c)
      (args i)) = Fin.snoc c (Structure.funMap (L := zfcMorleyLang) t c) from
    funext (Fin.lastCases (by simp [args, Term.realize_func]) (fun _ ↦ by simp [args]))] using
    star_alls_transfer hr (Relations.boundedFormula (L := zfcMorleyLang) skT args) (fun x ↦ by
      simp only [BoundedFormula.realize_rel, zfcOmegaStarStructure_relMap, skT,
        realize_setTheory_skolemModel hr]
      rw [show (fun i ↦ (Term.realize (Sum.elim Empty.elim x) (args i)).val) =
          Fin.snoc (fun i ↦ (x i).val) (Structure.funMap (L := zfcMorleyLang) t x).val from
        funext (Fin.lastCases (by simp [args, Term.realize_func]) (fun _ ↦ by simp [args])),
        realize_skolemTruncGraphFormula_funMap_iff hr]) c
private lemma relMap_skolemTrunc_imp_funMap {C_star : Type*} [zfcMorleyLang.Structure C_star]
    [C_star ⊨ zfcMorleyTheory M r hr] {n : ℕ} (t : zfcMorleyLang.Functions n)
    (c : Fin n → C_star) (y : C_star) (h : Structure.RelMap (L := zfcMorleyLang)
      (setTheoryToSkolem.onBoundedFormula (skolemTruncGraphFormula r t)) (Fin.snoc c y)) :
    Structure.funMap (L := zfcMorleyLang) t c = y := by
  let _ := zfcOmegaStarStructure M r hr; let _ := zfcSkolemModelStructure M r hr
  let skT := setTheoryToSkolem.onBoundedFormula (skolemTruncGraphFormula r t)
  simpa [BoundedFormula.realize_imp, BoundedFormula.realize_rel, BoundedFormula.realize_bdEqual,
    Term.realize_func] using star_alls_transfer hr (Relations.boundedFormula (L := zfcMorleyLang)
    skT (fun i : Fin (n + 1) ↦ &i) ⟹ (Term.func t (fun i : Fin n ↦ &(Fin.castSucc i)) ='
    &(Fin.last n))) (fun x ↦ by
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel,
      BoundedFormula.realize_bdEqual, realize_boundVar, zfcOmegaStarStructure_relMap,
      Term.realize_func, skT, realize_setTheory_skolemModel hr]
    intro hx; rw [show (fun i : Fin (n + 1) ↦ (x i).val) = Fin.snoc
        (fun i : Fin n ↦ (x i.castSucc).val) (x (Fin.last n)).val from
      funext (Fin.lastCases (by simp) (fun _ ↦ by simp)),
      realize_skolemTruncGraphFormula_funMap_iff hr] at hx; exact hx) (Fin.snoc c y) h
private lemma relMap_morley_iff_trZero {C_star : Type*} [zfcMorleyLang.Structure C_star]
    [C_star ⊨ zfcMorleyTheory M r hr] {n : ℕ} (φ : zfcMorleyLang.Relations n)
    (c : Fin n → C_star) : Structure.RelMap (L := zfcMorleyLang) φ c ↔
      Structure.RelMap (L := zfcMorleyLang)
        (setTheoryToSkolem.onBoundedFormula (trZeroFormula r φ)) c :=
  star_relMap_iff_of_model hr φ id _ id (fun _ ↦ by
    dsimp only [mSat]; rw [realize_setTheory_skolemModel hr]
    exact (realize_trZeroFormula_iff hr φ _).symm) c
private lemma nat_img_of_equiv {X_star Y_star : Type*} [zfcMorleyLang.Structure X_star]
    [zfcMorleyLang.Structure Y_star] [X_star ⊨ zfcMorleyTheory M r hr]
    [Y_star ⊨ zfcMorleyTheory M r hr]
    (τ : ZfcDerived M r hr X_star ≃[Language.setTheory] ZfcDerived M r hr Y_star) (x : X_star) :
    ∃ y : Y_star, jDerived hr y = τ (jDerived hr x) := by
  have hy := (StrongHomClass.realize_boundedFormula τ isNatFormula (v := Empty.elim)
    (xs := ![jDerived hr x])).mpr ((mem_range_jDerived_iff_isNat hr _).mp ⟨x, rfl⟩)
  rw [empty_elim_eq (τ ∘ Empty.elim), show τ ∘ ![jDerived hr x] = ![τ (jDerived hr x)] from
    funext fun i ↦ by fin_cases i; rfl] at hy
  exact (mem_range_jDerived_iff_isNat hr _).mpr hy
end NonIsoHelpers

/-- Non-isomorphism transfer: `A_star ≇ B_star` implies
`ZfcDerived M r hr A_star ≇ ZfcDerived M r hr B_star`. -/
theorem isEmpty_equiv_derived_of_isEmpty_equiv_star {M : Type*} [Language.setTheory.Structure M]
    [Nonempty M] [M ⊨ zfcTheory] {r : Language.setTheory.BoundedFormula Empty 2}
    (hr : M ⊨ wellOrderTheory r) {A_star B_star : Type*} [zfcMorleyLang.Structure A_star]
    [zfcMorleyLang.Structure B_star] [A_star ⊨ zfcMorleyTheory M r hr]
    [B_star ⊨ zfcMorleyTheory M r hr] (hEmpty : IsEmpty (A_star ≃[zfcMorleyLang] B_star)) :
    IsEmpty (ZfcDerived M r hr A_star ≃[Language.setTheory] ZfcDerived M r hr B_star) := by
  classical
  refine ⟨fun σ ↦ hEmpty.false ?_⟩
  have hfor := nat_img_of_equiv hr σ; have hinv := nat_img_of_equiv hr σ.symm
  let σ_star : A_star ≃ B_star :=
    { toFun := fun a ↦ (hfor a).choose, invFun := fun b ↦ (hinv b).choose
      left_inv := fun a ↦ jDerived_injective hr <| by
        rw [(hinv _).choose_spec, (hfor a).choose_spec, σ.symm_apply_apply]
      right_inv := fun b ↦ jDerived_injective hr <| by
        rw [(hfor _).choose_spec, (hinv b).choose_spec, σ.apply_symm_apply] }
  have hσ_j (a : A_star) : jDerived hr (σ_star a) = σ (jDerived hr a) := (hfor a).choose_spec
  refine
    { toEquiv := σ_star
      map_fun' := fun {n} t a ↦ by
        have hσ := (StrongHomClass.realize_boundedFormula σ (skolemTruncGraphFormula r t)
          (v := Empty.elim) (xs := Fin.snoc (jDerived hr ∘ a)
            (jDerived hr (Structure.funMap t a)))).mpr (jDerived_funMap_skolemTrunc hr t a)
        rw [empty_elim_eq (σ ∘ Empty.elim), Fin.comp_snoc,
          show σ ∘ (jDerived hr ∘ a) = jDerived hr ∘ (σ_star ∘ a) from
            funext fun i ↦ (hσ_j (a i)).symm, ← hσ_j,
          realize_setTheory_zfcDerived_iff hr, ← Fin.comp_snoc, claimD_jDerived_iff hr] at hσ
        exact (relMap_skolemTrunc_imp_funMap hr t (σ_star ∘ a) _ hσ).symm
      map_rel' := fun {n} φ a ↦ by
        change Structure.RelMap (L := zfcMorleyLang) φ (σ_star ∘ a) ↔ _
        rw [relMap_morley_iff_trZero hr φ (σ_star ∘ a), relMap_morley_iff_trZero hr φ a,
          ← claimD_jDerived_iff hr, ← claimD_jDerived_iff hr,
          ← realize_setTheory_zfcDerived_iff hr, ← realize_setTheory_zfcDerived_iff hr]
        have hσ := StrongHomClass.realize_boundedFormula σ (trZeroFormula r φ)
          (v := Empty.elim) (xs := jDerived hr ∘ a)
        rwa [empty_elim_eq (σ ∘ Empty.elim), show σ ∘ (jDerived hr ∘ a) =
          jDerived hr ∘ (σ_star ∘ a) from funext fun i ↦ (hσ_j (a i)).symm] at hσ }

/-- For every countable ordinal `δ < ω₁` and nonempty model `M ⊨ zfcTheory ∪ wellOrderTheory r`,
there exist countable nonempty models `A, B ⊨ zfcTheory` that are `δ`-equivalent yet
non-isomorphic. -/
theorem zfc_highly_equiv_non_isomorphic_of_wellOrder (M : Type*)
    [Language.setTheory.Structure M] [Nonempty M] [M ⊨ zfcTheory]
    (r : Language.setTheory.BoundedFormula Empty 2) (hr : M ⊨ wellOrderTheory r)
    (δ : Ordinal.{0}) (hδ : δ < ω₁) :
    ∃ (A B : Type) (_ : Language.setTheory.Structure A) (_ : Language.setTheory.Structure B),
      Countable A ∧ Countable B ∧ Nonempty A ∧ Nonempty B ∧ A ⊨ zfcTheory ∧ B ⊨ zfcTheory ∧
      InfEquivLe Language.setTheory ℕ δ A B ∧ IsEmpty (A ≃[Language.setTheory] B) := by
  obtain ⟨A_star, B_star, _, _, _, _, _, _, _, _, heqv, hiso⟩ :=
    shelah_main_theorem (zfcMorleyTheory_isShelahTheory M r hr) (ω * δ)
      (Ordinal.isPrincipal_mul_omega 1 Ordinal.omega0_lt_omega_one hδ)
  exact ⟨ZfcDerived M r hr A_star, ZfcDerived M r hr B_star, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, derived_models_zfcTheory hr,
    derived_models_zfcTheory hr, derived_infEquivLe_of_star hr heqv,
    isEmpty_equiv_derived_of_isEmpty_equiv_star hr hiso⟩

/-- **Exact-rank highly equivalent non-isomorphic models of `ZFC`**: for every countable ordinal
`δ < ω₁` there exist countable nonempty models `A, B ⊨ zfcTheory` satisfying
`InfEquivLe Language.setTheory ℕ δ A B` and `IsEmpty (A ≃[Language.setTheory] B)`. -/
theorem zfc_highly_equiv_non_isomorphic (δ : Ordinal.{0}) (hδ : δ < ω₁) :
    ∃ (A B : Type) (_ : Language.setTheory.Structure A) (_ : Language.setTheory.Structure B),
      Countable A ∧ Countable B ∧ Nonempty A ∧ Nonempty B ∧ A ⊨ zfcTheory ∧ B ⊨ zfcTheory ∧
      InfEquivLe Language.setTheory ℕ δ A B ∧ IsEmpty (A ≃[Language.setTheory] B) := by
  obtain ⟨M, _, r, _, _, _, hMwo⟩ := exists_countable_zfc_model_with_wellOrder.{0}
  exact zfc_highly_equiv_non_isomorphic_of_wellOrder M r hMwo δ hδ

/-- **Strict-rank highly equivalent non-isomorphic models of `ZFC`**: for every countable ordinal
`δ < ω₁`, there exist countable nonempty models `A, B ⊨ zfcTheory` satisfying
`InfEquivLt Language.setTheory ℕ δ A B` and `IsEmpty (A ≃[Language.setTheory] B)`. -/
theorem zfc_highly_equiv_non_isomorphic_strict (δ : Ordinal.{0}) (hδ : δ < ω₁) :
    ∃ (A B : Type) (_ : Language.setTheory.Structure A) (_ : Language.setTheory.Structure B),
      Countable A ∧ Countable B ∧ Nonempty A ∧ Nonempty B ∧ A ⊨ zfcTheory ∧ B ⊨ zfcTheory ∧
      InfEquivLt Language.setTheory ℕ δ A B ∧ IsEmpty (A ≃[Language.setTheory] B) :=
  let ⟨A, B, iA, iB, hcA, hcB, hneA, hneB, hA, hB, heqv, hiso⟩ :=
    zfc_highly_equiv_non_isomorphic δ hδ
  ⟨A, B, iA, iB, hcA, hcB, hneA, hneB, hA, hB, heqv.toInfEquivLt, hiso⟩

/-- The Scott heights of countable models of `FirstOrder.SetTheory.ZFC.zfcTheory` are unbounded
in `ω₁`. -/
theorem zfc_scottHeight_unbounded (α : Ordinal.{0}) (hα : α < ω₁) :
    ∃ (A B : Type) (_ : Language.setTheory.Structure A) (_ : Language.setTheory.Structure B),
      Countable A ∧ Countable B ∧ Nonempty A ∧ Nonempty B ∧ A ⊨ zfcTheory ∧ B ⊨ zfcTheory ∧
      InfEquivLe Language.setTheory ℕ (α + ω) A B ∧ IsEmpty (A ≃[Language.setTheory] B) ∧
      α < scottHeightGeneral Language.setTheory A ∧
      α < scottHeightGeneral Language.setTheory B := by
  obtain ⟨A, B, iA, iB, hcA, hcB, hneA, hneB, hA, hB, heqv, hiso⟩ :=
    zfc_highly_equiv_non_isomorphic (α + ω)
      (Ordinal.isPrincipal_add_omega 1 hα Ordinal.omega0_lt_omega_one)
  exact ⟨A, B, iA, iB, hcA, hcB, hneA, hneB, hA, hB, heqv, hiso,
    lt_scottHeightGeneral_of_infEquivLt_add_omega hiso heqv.toInfEquivLt,
    lt_scottHeightGeneral_of_infEquivLt_add_omega ⟨fun e ↦ hiso.false e.symm⟩
      heqv.symm.toInfEquivLt⟩

end TransferAndMainTheorem

end Papers.arxiv_2208_13052
