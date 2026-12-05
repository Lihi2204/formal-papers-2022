module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.DatalogBoundedness
public import Papers.arxiv_2209_04837.DatalogSeparation
public import Papers.arxiv_2209_04837.UniversalElim
import Mathlib.Tactic.FinCases

/-!
# Preservation, Datalog Correspondence, and Expressiveness of SO-HORN Fragments

This module formalizes Lemma 2, Corollary 4, Proposition 4, and Corollary 5 of Section 4 of
Feng and Zhao (`arXiv:2209.04837`):

* **Lemma 2 (`lem:clo_under_subsruc`)**: Closure under substructures and closure under extensions
  are preserved by both existential (`∃ R`) and universal (`∀ R`) second-order quantification.
* **Corollary 4**: Every `SO-HORN` formula is closed under substructures, and on finite structures
  `SO-HORN ⊂ SO-HORN*`.
* **Proposition 4 (`pro:HORN=NegDATALOG`)**: Over any relational-and-constant vocabulary, each of
  `SO-HORN`, `SO-HORN*`, `SO-HORN^r`, and `SO-HORN^{*r}` expresses the exact negations of
  `DATALOG`, `DATALOG*`, `DATALOG^r`, and `DATALOG^{*r}`, respectively (on all structures).
* **Corollary 5**: `SO-HORN* ⊆ SO-HORN^r ≡ SO-HORN^{*r}` on all structures.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w w'

/-! ### Lemma 2 & Corollary 4: Closure under Substructures and Extensions -/

section Preservation

variable {L : Language.{u, v}}

/-- Restrict a relation environment on `N` to `M` along an `L`-embedding `f : M ↪[L] N`. -/
@[expose]
def relEnvComap {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) {Γ : List ℕ} (ρ : Operator.RelEnv Γ N) : Operator.RelEnv Γ M :=
  fun {_} r => {t | f ∘ t ∈ ρ r}

private theorem relEnv_eq {Γ : List ℕ} {M : Type w} {ρ₁ ρ₂ : Operator.RelEnv Γ M}
    (h : ∀ {k} (r : Operator.RelVar Γ k), ρ₁ r = ρ₂ r) :
    @Eq (Operator.RelEnv Γ M) ρ₁ ρ₂ := by
  funext k r
  exact h r

private theorem soFormula_realize_relEnv_congr {Γ : List ℕ} {α : Type} (φ : SOFormula L Γ α)
    {M : Type w} [L.Structure M] {ρ₁ ρ₂ : Operator.RelEnv Γ M}
    (h : ∀ {k} (r : Operator.RelVar Γ k), ρ₁ r = ρ₂ r) (v : α → M) :
    φ.Realize ρ₁ v ↔ φ.Realize ρ₂ v :=
  iff_of_eq (congrArg (fun ρ => φ.Realize ρ v) (relEnv_eq h))

private theorem relEnvComap_cons_realize {k : ℕ} {Γ : List ℕ} {α : Type}
    (φ : SOFormula L (k :: Γ) α) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (R : Set (Fin k → N)) (ρ : Operator.RelEnv Γ N) (v : α → M) :
    φ.Realize (relEnvComap f (Operator.RelEnv.cons R ρ)) v ↔
      φ.Realize (Operator.RelEnv.cons {t | f ∘ t ∈ R} (relEnvComap f ρ)) v := by
  refine soFormula_realize_relEnv_congr φ (fun {m} r => ?_) v
  cases r <;> rfl

private theorem relEnvComap_cons_image_realize {k : ℕ} {Γ : List ℕ} {α : Type}
    (φ : SOFormula L (k :: Γ) α) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (R' : Set (Fin k → M)) (ρ : Operator.RelEnv Γ N) (v : α → M) :
    φ.Realize (relEnvComap f (Operator.RelEnv.cons {t | ∃ s ∈ R', f ∘ s = t} ρ)) v ↔
      φ.Realize (Operator.RelEnv.cons R' (relEnvComap f ρ)) v := by
  refine soFormula_realize_relEnv_congr φ (fun {m} r => ?_) v
  cases r with
  | here =>
    ext s
    constructor
    · rintro ⟨s', hs', hEq⟩
      have hss : s' = s := funext fun j => f.injective (congrFun hEq j)
      rwa [← hss]
    · intro hs
      exact ⟨s, hs, rfl⟩
  | there _ => rfl

/-- A second-order formula `φ : SOFormula L Γ α` is closed under substructures when truth in `N`
along an embedding `f : M ↪[L] N` implies truth in `M` under the pulled-back environment. -/
@[expose]
def ClosedUnderSubstructures {Γ : List ℕ} {α : Type} (φ : SOFormula L Γ α) : Prop :=
  ∀ {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (ρ : Operator.RelEnv Γ N) (v : α → M),
    φ.Realize ρ (f ∘ v) → φ.Realize (relEnvComap f ρ) v

/-- A second-order formula `φ : SOFormula L Γ α` is closed under extensions when truth in `M`
under the pulled-back environment implies truth in `N` along an embedding `f : M ↪[L] N`. -/
@[expose]
def ClosedUnderExtensions {Γ : List ℕ} {α : Type} (φ : SOFormula L Γ α) : Prop :=
  ∀ {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (ρ : Operator.RelEnv Γ N) (v : α → M),
    φ.Realize (relEnvComap f ρ) v → φ.Realize ρ (f ∘ v)

/-- For closed second-order environments (`Γ = []`), `ClosedUnderSubstructures` reduces to the
standard statement `N ⊨ φ[f ∘ v] → M ⊨ φ[v]`. -/
theorem closedUnderSubstructures_nil_iff {α : Type} (φ : SOFormula L [] α) :
    ClosedUnderSubstructures.{u, v, w, w'} φ ↔
      ∀ {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
        (f : M ↪[L] N) (v : α → M),
        φ.Realize Operator.RelEnv.empty (f ∘ v) → φ.Realize Operator.RelEnv.empty v := by
  constructor
  · intro h M N _ _ f v hN
    have hM := h f Operator.RelEnv.empty v hN
    exact (soFormula_realize_relEnv_congr φ (fun r => nomatch r) v).1 hM
  · intro h M N _ _ f ρ v hN
    have hN' := (soFormula_realize_relEnv_congr φ (ρ₂ := Operator.RelEnv.empty)
      (fun r => nomatch r) (f ∘ v)).1 hN
    exact (soFormula_realize_relEnv_congr φ (ρ₁ := relEnvComap f ρ)
      (ρ₂ := Operator.RelEnv.empty) (fun r => nomatch r) v).2 (h f v hN')

/-- For closed second-order environments (`Γ = []`), `ClosedUnderExtensions` reduces to the
standard statement `M ⊨ φ[v] → N ⊨ φ[f ∘ v]`. -/
theorem closedUnderExtensions_nil_iff {α : Type} (φ : SOFormula L [] α) :
    ClosedUnderExtensions.{u, v, w, w'} φ ↔
      ∀ {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
        (f : M ↪[L] N) (v : α → M),
        φ.Realize Operator.RelEnv.empty v → φ.Realize Operator.RelEnv.empty (f ∘ v) := by
  constructor
  · intro h M N _ _ f v hM
    exact h f Operator.RelEnv.empty v
      ((soFormula_realize_relEnv_congr φ (fun r => nomatch r) v).2 hM)
  · intro h M N _ _ f ρ v hM
    have hM' := (soFormula_realize_relEnv_congr φ (ρ₂ := Operator.RelEnv.empty)
      (fun r => nomatch r) v).1 hM
    exact (soFormula_realize_relEnv_congr φ (ρ₁ := Operator.RelEnv.empty)
      (ρ₂ := ρ) (fun r => nomatch r) (f ∘ v)).1 (h f v hM')

/-- **Lemma 2** (`lem:clo_under_subsruc`, `revisedhorn.tex:903-955`):
If `φ` is closed under substructures, then both `∃ R, φ` and `∀ R, φ` are closed under
substructures. -/
theorem lemma2_closed_under_substructures {k : ℕ} {Γ : List ℕ} {α : Type}
    (φ : SOFormula L (k :: Γ) α) (hφ : ClosedUnderSubstructures.{u, v, w, w'} φ) :
    ClosedUnderSubstructures.{u, v, w, w'} (SOFormula.exRel k φ) ∧
      ClosedUnderSubstructures.{u, v, w, w'} (SOFormula.allRel k φ) := by
  refine ⟨?_, ?_⟩
  · rintro M N _ _ f ρ v ⟨R, hR⟩
    refine ⟨{t | f ∘ t ∈ R}, ?_⟩
    exact (relEnvComap_cons_realize φ f R ρ v).1 (hφ f (Operator.RelEnv.cons R ρ) v hR)
  · intro M N _ _ f ρ v hAll
    simp only [SOFormula.realize_allRel] at hAll ⊢
    intro R'
    let R : Set (Fin k → N) := {t | ∃ s ∈ R', f ∘ s = t}
    have hM := hφ f (Operator.RelEnv.cons R ρ) v (hAll R)
    exact (relEnvComap_cons_image_realize φ f R' ρ v).1 hM

/-- **Lemma 2** (`lem:clo_under_subsruc`, `revisedhorn.tex:903-955`):
If `φ` is closed under extensions, then both `∃ R, φ` and `∀ R, φ` are closed under
extensions. -/
theorem lemma2_closed_under_extensions {k : ℕ} {Γ : List ℕ} {α : Type}
    (φ : SOFormula L (k :: Γ) α) (hφ : ClosedUnderExtensions.{u, v, w, w'} φ) :
    ClosedUnderExtensions.{u, v, w, w'} (SOFormula.exRel k φ) ∧
      ClosedUnderExtensions.{u, v, w, w'} (SOFormula.allRel k φ) := by
  refine ⟨?_, ?_⟩
  · rintro M N _ _ f ρ v ⟨R', hR'⟩
    let R : Set (Fin k → N) := {t | ∃ s ∈ R', f ∘ s = t}
    have hR'' := (relEnvComap_cons_image_realize φ f R' ρ v).2 hR'
    exact ⟨R, hφ f (Operator.RelEnv.cons R ρ) v hR''⟩
  · intro M N _ _ f ρ v hAll
    simp only [SOFormula.realize_allRel] at hAll ⊢
    intro R
    have hM := (relEnvComap_cons_realize φ f R ρ v).2 (hAll {t | f ∘ t ∈ R})
    exact hφ f (Operator.RelEnv.cons R ρ) v hM

private theorem relAtom_holds_comap {n : ℕ} {ar : Fin n → ℕ} {α : Type}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (R : RelInterp ar N) (a : RelAtom L ar α) (v : α → M) :
    a.Holds (fun i => {t | f ∘ t ∈ R i}) v ↔ a.Holds R (f ∘ v) := by
  simp only [RelAtom.holds_def, Set.mem_ofPred_eq]
  have hcomp : f ∘ (fun i => (a.args i).realize v) = fun i => (a.args i).realize (f ∘ v) := by
    funext i
    exact (HomClass.realize_term f (t := a.args i)).symm
  rw [hcomp]

private theorem literal_realize_embedding {α : Type}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (l : Literal L α) (v : α → M) :
    l.Realize (f ∘ v) ↔ l.Realize v := by
  rw [← Literal.realize_toFormula, ← Literal.realize_toFormula]
  have h := l.isQF_toFormula.realize_embedding f (v := v) (xs := Fin.elim0)
  have h0 : f ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := funext fun i => i.elim0
  rwa [h0] at h

private theorem hornClause_holds_comap {n free : ℕ} {ar : Fin n → ℕ}
    (C : HornClause L ar free) (hAt : C.IsAtomicBody) (hLit : C.HasOnlyLiteralGuards)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (R : RelInterp ar N) (a : Fin free → M) :
    C.Holds R (f ∘ a) → C.Holds (fun i => {t | f ∘ t ∈ R i}) a := by
  intro hN x hBody hLits _
  have hN_inst := hN (f ∘ x)
  have hSum : Sum.elim (f ∘ a) (f ∘ x) = f ∘ Sum.elim a x := by
    funext s
    cases s <;> rfl
  have hBodyN : ∀ α ∈ C.body, α.Holds R (Sum.elim (f ∘ a) (f ∘ x)) := by
    intro α hα
    have hb0 : α.bound = 0 := hAt α hα
    rw [hSum]
    intro u
    have hu0 := hBody α hα (fun q => Fin.elim0 (hb0 ▸ q))
    have hcomp1 : Sum.elim (f ∘ Sum.elim a x) u =
        f ∘ Sum.elim (Sum.elim a x) (fun q => Fin.elim0 (hb0 ▸ q)) := by
      funext s
      cases s with
      | inl _ => rfl
      | inr b => exact Fin.elim0 (hb0 ▸ b)
    rw [hcomp1]
    have hterm : (fun j => (α.args j).realize
        (f ∘ Sum.elim (Sum.elim a x) (fun q => Fin.elim0 (hb0 ▸ q)))) =
        f ∘ (fun j => (α.args j).realize
          (Sum.elim (Sum.elim a x) (fun q => Fin.elim0 (hb0 ▸ q)))) := by
      funext j
      exact HomClass.realize_term f (t := α.args j)
    rw [hterm]
    exact hu0
  have hLitsN : ∀ l ∈ C.lits, l.Realize (Sum.elim (f ∘ a) (f ∘ x)) := by
    intro l hl
    rw [hSum, literal_realize_embedding]
    exact hLits l hl
  have hFoN : ∀ φ ∈ C.foGuards, φ.Realize (Sum.elim (f ∘ a) (f ∘ x)) := by
    intro φ hφ
    rw [hLit] at hφ
    simp at hφ
  have hRes := hN_inst hBodyN hLitsN hFoN
  cases hHead : C.head with
  | none =>
    rw [hHead] at hRes
    exact hRes
  | some h =>
    rw [hHead] at hRes
    simp only [Option.elim_some] at hRes ⊢
    rw [relAtom_holds_comap, ← hSum]
    exact hRes

private theorem evalPrefix_substructure {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) {n : ℕ} (q : Fin n → SOQuantifier) (ar : Fin n → ℕ)
    (PM : RelInterp ar M → Prop) (PN : RelInterp ar N → Prop)
    (hP : ∀ R : RelInterp ar N, PN R → PM (fun i => {t | f ∘ t ∈ R i})) :
    evalPrefix q ar PN → evalPrefix q ar PM := by
  have hcons : ∀ {m : ℕ} {ar : Fin (m + 1) → ℕ} (R₀ : Set (Fin (ar 0) → N))
      (R : RelInterp (fun i : Fin m => ar i.succ) N),
      (fun i : Fin (m + 1) =>
        {t : Fin (ar i) → M | f ∘ t ∈ Fin.cons (α := fun j => Set (Fin (ar j) → N)) R₀ R i}) =
        Fin.cons (α := fun j => Set (Fin (ar j) → M))
          {t : Fin (ar 0) → M | f ∘ t ∈ R₀}
          (fun i : Fin m => {t : Fin (ar i.succ) → M | f ∘ t ∈ R i}) := by
    intro m ar R₀ R
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl
  induction n with
  | zero =>
    intro h
    rw [evalPrefix_zero] at h ⊢
    convert hP (fun i => i.elim0) h using 2
  | succ n ih =>
    intro h
    rw [evalPrefix_succ] at h ⊢
    cases hq : q 0 with
    | ex =>
      simp only [hq] at h ⊢
      obtain ⟨R₀, hR₀⟩ := h
      refine ⟨{t | f ∘ t ∈ R₀}, ?_⟩
      exact ih (fun i => q i.succ) (fun i => ar i.succ)
        (fun R => PM (Fin.cons {t | f ∘ t ∈ R₀} R))
        (fun R => PN (Fin.cons R₀ R))
        (fun R hPR => by
          have h1 := hP (Fin.cons R₀ R) hPR
          rwa [hcons R₀ R] at h1)
        hR₀
    | all =>
      simp only [hq] at h ⊢
      intro R₀'
      let R₀ : Set (Fin (ar 0) → N) := {t | ∃ s ∈ R₀', f ∘ s = t}
      have hsub : {t | f ∘ t ∈ R₀} = R₀' := by
        ext s
        constructor
        · rintro ⟨s', hs', he⟩
          have : s' = s := funext fun j => f.injective (congrFun he j)
          rwa [← this]
        · intro hs
          exact ⟨s, hs, rfl⟩
      exact ih (fun i => q i.succ) (fun i => ar i.succ)
        (fun R => PM (Fin.cons R₀' R))
        (fun R => PN (Fin.cons R₀ R))
        (fun R hPR => by
          have h1 := hP (Fin.cons R₀ R) hPR
          rw [hcons R₀ R, hsub] at h1
          exact h1)
        (h R₀)

/-- **Corollary 4** (`revisedhorn.tex:956-963`):
Every `SO-HORN` formula is closed under substructures: for any `L`-embedding `f : M ↪[L] N`,
if `N ⊨ Φ[f ∘ a]` then `M ⊨ Φ[a]`. -/
theorem cor4_soHorn_closed_under_substructures {free : ℕ} (Φ : SOHornFormula L free)
    (hΦ : Φ.IsHorn) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (a : Fin free → M) :
    Φ.Realize (M := N) (f ∘ a) → Φ.Realize (M := M) a := by
  rw [SOHornFormula.realize_def, SOHornFormula.realize_def]
  refine evalPrefix_substructure f Φ.quant Φ.arity
    (fun R => ∀ C ∈ Φ.clauses, C.Holds R a)
    (fun R => ∀ C ∈ Φ.clauses, C.Holds R (f ∘ a))
    (fun R hN C hC =>
      hornClause_holds_comap C (hΦ C hC).1 (hΦ C hC).2 f R a (hN C hC))

/-! ### Separation `SO-HORN ⊂ SO-HORN*` (Corollary 4 consequence) -/

/-- Monadic language with one unary relation symbol `P` (`SO-HORN ⊂ SO-HORN*` witness). -/
abbrev unaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

instance : unaryLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The unary relation symbol of `unaryLang`. -/
@[expose]
def unaryRel : unaryLang.Relations 1 := ()

/-- A two-element structure on `Fin 2` where `unaryRel 1` holds (`∃ x, P x` is true). -/
@[expose, instance_reducible]
def unaryTwoStruct : unaryLang.Structure (Fin 2) where
  RelMap {n} r x :=
    match n, r with
    | 1, () => x 0 = 1

/-- The singleton substructure `Fin 1` embedded into `Fin 2` at `0`, where `unaryRel` is empty. -/
@[expose, instance_reducible]
def unaryOneStruct : unaryLang.Structure (Fin 1) where
  RelMap {n} r _ :=
    match n, r with
    | 1, () => False

/-- The canonical embedding `Fin 1 ↪[unaryLang] Fin 2` sending `0 ↦ 0`. -/
def unaryEmb : @Language.Embedding unaryLang (Fin 1) (Fin 2) unaryOneStruct unaryTwoStruct :=
  let _ := unaryOneStruct
  let _ := unaryTwoStruct
  { toFun := fun _ => 0
    inj' := fun a b _ => Subsingleton.elim a b
    map_fun' := fun f => Empty.elim f
    map_rel' := fun {n} r _ => by
      rcases n with _ | _ | n'
      · exact Empty.elim r
      · cases r
        simp [RelMap]
      · exact Empty.elim r }

/-- The `SO-HORN*` sentence `∀ (), (¬ ∃ x, P x) → ⊥`, equivalent to `∃ x, P x`. -/
abbrev existsUnaryFormula : SOHornFormula unaryLang 0 where
  numRel := 0
  arity := Fin.elim0
  quant := Fin.elim0
  clauses :=
    [{ width := 0
       body := []
       lits := []
       foGuards := [∼ (BoundedFormula.ex (.rel unaryRel ![.var (.inr 0)]))]
       head := none }]

theorem existsUnaryFormula_isHornStar : existsUnaryFormula.IsHornStar := by
  intro C hC α hα
  rw [List.mem_singleton] at hC
  subst hC
  simp at hα

theorem existsUnaryFormula_realize_iff {M : Type} [unaryLang.Structure M] :
    existsUnaryFormula.Realize (M := M) Fin.elim0 ↔ ∃ x : M, RelMap unaryRel ![x] := by
  rw [SOHornFormula.realize_def, evalPrefix_zero]
  dsimp only [existsUnaryFormula]
  simp only [List.mem_singleton, forall_eq, HornClause.holds_def, Option.elim_none]
  constructor
  · intro h
    by_contra hno
    apply h Fin.elim0 (fun _ hα => by simp at hα) (fun _ hl => by simp at hl)
    intro hEx
    apply hno
    simp only [BoundedFormula.realize_ex] at hEx
    obtain ⟨x, hx⟩ := hEx
    dsimp only [BoundedFormula.Realize] at hx
    refine ⟨x, ?_⟩
    convert hx using 1
    funext i; fin_cases i; rfl
  · rintro ⟨x, hx⟩ _ _ _ hfo
    apply hfo
    simp only [BoundedFormula.realize_ex]
    dsimp only [BoundedFormula.Realize]
    refine ⟨x, ?_⟩
    convert hx using 1
    funext i; fin_cases i; rfl

/-- On finite structures, `SO-HORN` is a proper sublogic of `SO-HORN*`:
every `SO-HORN` formula is in `SO-HORN*`, while `∃ x, P x` belongs to `SO-HORN*` and is not
definable by any `SO-HORN` formula (since it is not closed under substructures). -/
theorem soHorn_ssubset_soHornStar :
    (∀ {L : Language.{0, 0}} {free : ℕ}
      (Q : ∀ (M : Type) [L.Structure M] [Finite M], (Fin free → M) → Prop),
      SOHornFormula.DefinableBy SOHornFormula.IsHorn Q →
        SOHornFormula.DefinableBy SOHornFormula.IsHornStar Q) ∧
    (∃ Φ : SOHornFormula unaryLang 0, Φ.IsHornStar ∧
      ¬ ∃ Ψ : SOHornFormula unaryLang 0, Ψ.IsHorn ∧
        ∀ (M : Type) [unaryLang.Structure M] [Finite M] (a : Fin 0 → M),
          Ψ.Realize a ↔ Φ.Realize a) := by
  refine ⟨fun Q h => SOHornFormula.soHorn_subset_soHornStar Q h, ?_⟩
  refine ⟨existsUnaryFormula, existsUnaryFormula_isHornStar, ?_⟩
  rintro ⟨Ψ, hHorn, hEq⟩
  let _ := unaryOneStruct
  let _ := unaryTwoStruct
  have hTwo : existsUnaryFormula.Realize (M := Fin 2) Fin.elim0 :=
    existsUnaryFormula_realize_iff.mpr ⟨1, rfl⟩
  have hΨTwo : Ψ.Realize (M := Fin 2) Fin.elim0 := (hEq (Fin 2) Fin.elim0).mpr hTwo
  have hΨOne : Ψ.Realize (M := Fin 1) Fin.elim0 := by
    have hSub := cor4_soHorn_closed_under_substructures Ψ hHorn unaryEmb Fin.elim0
    have hcomp : unaryEmb ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 := by
      funext i; exact i.elim0
    rw [hcomp] at hSub
    exact hSub hΨTwo
  have hOne : existsUnaryFormula.Realize (M := Fin 1) Fin.elim0 :=
    (hEq (Fin 1) Fin.elim0).mp hΨOne
  obtain ⟨x, hx⟩ := existsUnaryFormula_realize_iff.mp hOne
  exact hx

end Preservation

/-! ### Proposition 4: `SO-HORN` (and variants) ≡ `¬ DATALOG` (and variants) -/

section Prop4

variable {L : Language.{u, v}}

private theorem evalPrefix_eq_exists_of_isExistential {M : Type w} {n : ℕ}
    (q : Fin n → SOQuantifier) (ar : Fin n → ℕ) (hq : ∀ i, q i = .ex)
    (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔ ∃ R : RelInterp ar M, P R := by
  induction n with
  | zero =>
    rw [evalPrefix_zero]
    exact ⟨fun h => ⟨fun i => i.elim0, by convert h using 1⟩,
      fun ⟨_, hR⟩ => by convert hR using 1⟩
  | succ n ih =>
    rw [evalPrefix_succ]
    simp only [hq 0]
    constructor
    · rintro ⟨R₀, hR₀⟩
      obtain ⟨Rrest, hR⟩ := (ih (fun i => q i.succ) (fun i => ar i.succ)
        (fun i => hq i.succ) (fun R => P (Fin.cons R₀ R))).mp hR₀
      exact ⟨Fin.cons R₀ Rrest, hR⟩
    · rintro ⟨R, hR⟩
      refine ⟨R 0, (ih (fun i => q i.succ) (fun i => ar i.succ)
        (fun i => hq i.succ) (fun Rrest => P (Fin.cons (R 0) Rrest))).mpr
          ⟨fun i => R i.succ, ?_⟩⟩
      convert hR using 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

private theorem sum_elim_comp_finSumFinEquiv {M : Type w} {m n : ℕ}
    (a : Fin m → M) (b : Fin n → M) :
    Fin.append a b ∘ finSumFinEquiv (m := m) (n := n) = Sum.elim a b := by
  funext s
  cases s with
  | inl i => exact Fin.append_left a b i
  | inr j => exact Fin.append_right a b j

/-- Forward direction of Proposition 4: every existential `SO-HORN^{*r}` formula is equivalent to
the negation of a `DATALOG^{*r}` formula (preserving `IsHorn`, `IsHornStar`, `IsHornR`) on all
structures. -/
private theorem existential_soHorn_to_neg_datalog {free : ℕ}
    (Ψ : SOHornFormula L free) (hEx : Ψ.IsExistential) :
    ∃ F : DatalogFormula L free,
      (Ψ.IsHorn → F.prog.IsDatalog) ∧
      (Ψ.IsHornStar → F.prog.IsDatalogStar) ∧
      (Ψ.IsHornR → F.prog.IsDatalogR) ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
        F.Realize a ↔ ¬ Ψ.Realize a := by
  let N := Ψ.numRel
  let ar : Fin (N + 1) → ℕ
    | ⟨0, _⟩ => free
    | ⟨i + 1, hi⟩ => Ψ.arity ⟨i, Nat.lt_of_succ_lt_succ hi⟩ + free
  have har_succ : ∀ i : Fin N, ar i.succ = Ψ.arity i + free := fun _ => rfl
  let fse (w' : ℕ) : Fin free ⊕ Fin w' → Fin (free + w') := finSumFinEquiv (m := free) (n := w')
  let toRule (C : HornClause L Ψ.arity free) : DatalogRule L ar :=
    { width := free + C.width
      head := match C.head with
        | some h =>
          ⟨h.rel.succ, Fin.addCases
            (fun j => (h.args j).relabel (fse C.width))
            (fun k => .var (Fin.castAdd C.width k)) ∘ Fin.cast (har_succ h.rel)⟩
        | none =>
          ⟨0, fun k => .var (Fin.castAdd C.width k)⟩
      body := C.body.map fun α =>
        ⟨α.bound, α.rel.succ, Fin.addCases
          (fun j => (α.args j).relabel (Sum.map (fse C.width) id))
          (fun k => .var (.inl (Fin.castAdd C.width k))) ∘ Fin.cast (har_succ α.rel)⟩
      lits := C.lits.map (Literal.relabel (fse C.width))
      foGuards := C.foGuards.map (Formula.relabel (fse C.width)) }
  let P : DatalogProgram L :=
    { numIDB := N + 1
      arity := ar
      rules := Ψ.clauses.map toRule }
  let F : DatalogFormula L free :=
    { prog := P
      target := 0
      arity_target := rfl }
  have hStar : Ψ.IsHornStar → F.prog.IsDatalogStar := by
    intro h r hr α hα
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
    obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
    exact h C hC α₀ hα₀
  have hR : Ψ.IsHornR → F.prog.IsDatalogR := by
    intro h r hr
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
    change C.foGuards.map (Formula.relabel (fse C.width)) = []
    rw [h C hC]; rfl
  have hDat : Ψ.IsHorn → F.prog.IsDatalog := fun h r hr =>
    ⟨hStar (fun C hC => (h C hC).1) r hr, hR (fun C hC => (h C hC).2) r hr⟩
  refine ⟨F, hDat, hStar, hR, fun M _ a => ?_⟩
  rw [SOHornFormula.realize_def, evalPrefix_eq_exists_of_isExistential Ψ.quant Ψ.arity hEx]
  have hEqGoal : (a ∘ Fin.cast F.arity_target) = a := by funext k; rfl
  rw [DatalogFormula.realize_def, hEqGoal]
  constructor
  · rintro hGoal ⟨R, hCl⟩
    let I : RelInterp ar M
      | ⟨0, _⟩ => {b : Fin free → M | b ≠ a}
      | ⟨i + 1, hi⟩ =>
        {t | (fun k => t (Fin.natAdd (Ψ.arity ⟨i, Nat.lt_of_succ_lt_succ hi⟩) k)) ≠ a ∨
          (fun j => t (Fin.castAdd free j)) ∈ R ⟨i, Nat.lt_of_succ_lt_succ hi⟩}
    have hPre : P.step M I ≤ I := by
      intro i t ht
      rw [DatalogProgram.mem_step_iff] at ht
      obtain ⟨r, hr, v, hbody, hhead⟩ := ht
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
      let b : Fin free → M := fun k => v (Fin.castAdd C.width k)
      let x : Fin C.width → M := fun k => v (Fin.natAdd free k)
      have hv : v = Fin.append b x := by
        funext j
        refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [b, x]
      have hvsym : v ∘ fse C.width = Sum.elim b x := by
        rw [hv]
        exact sum_elim_comp_finSumFinEquiv b x
      by_cases hb : b = a
      · have hBodyC : (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) ∧
            (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) ∧
            (∀ φ ∈ C.foGuards, φ.Realize (Sum.elim a x)) := by
          refine ⟨fun α hα u => ?_, fun l hl => ?_, fun φ hφ => ?_⟩
          · have h1 := hbody.1 _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
            change (fun j => Term.realize (Sum.elim v u) _) ∈ I α.rel.succ at h1
            dsimp only [I] at h1
            have hSub : Sum.elim (Sum.elim a x) u = Sum.elim v u ∘ Sum.map (fse C.width) id := by
              funext s
              cases s with
              | inl q =>
                simpa [Sum.map_inl, Function.comp_apply, hb] using (congrFun hvsym q).symm
              | inr q => rfl
            have hsuf : (fun k => Term.realize (Sum.elim v u)
                (((Fin.addCases (fun j => (α.args j).relabel (Sum.map (fse C.width) id))
                  (fun k => .var (.inl (Fin.castAdd C.width k)))) ∘ Fin.cast (har_succ α.rel))
                  (Fin.natAdd (Ψ.arity ⟨α.rel.val, α.rel.isLt⟩) k))) = a := by
              funext k
              have hcast : Fin.cast (har_succ α.rel)
                  (Fin.natAdd (Ψ.arity ⟨α.rel.val, α.rel.isLt⟩) k) =
                  Fin.natAdd (Ψ.arity α.rel) k := Fin.ext rfl
              rw [Function.comp_apply, hcast, Fin.addCases_right]
              exact congrFun hb k
            rcases h1 with hne | hin
            · exact absurd hsuf hne
            · convert hin using 1
              funext j
              have hcast : Fin.cast (har_succ α.rel) (Fin.castAdd free j) = Fin.castAdd free j :=
                Fin.ext rfl
              dsimp only
              rw [Function.comp_apply, hcast, Fin.addCases_left, Term.realize_relabel, hSub]
          · have h1 := hbody.2.1 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
            rwa [Literal.realize_relabel, hvsym, hb] at h1
          · have h1 := hbody.2.2 _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
            rwa [Formula.realize_relabel, hvsym, hb] at h1
        have hHeadC := hCl C hC x hBodyC.1 hBodyC.2.1 hBodyC.2.2
        cases hH : C.head with
        | none =>
          rw [hH] at hHeadC
          exact hHeadC.elim
        | some h =>
          rw [hH] at hHeadC
          dsimp only [Option.elim] at hHeadC
          rw [RelAtom.holds_def] at hHeadC
          dsimp only [toRule] at hhead
          rw [hH] at hhead
          dsimp only at hhead
          have hi : h.rel.succ = i := (Sigma.ext_iff.mp hhead).1
          subst hi
          have htEq : t = (Fin.addCases
              (fun j => (h.args j).realize (Sum.elim a x)) a) ∘ Fin.cast (har_succ h.rel) := by
            have he := eq_of_heq (Sigma.ext_iff.mp hhead).2
            funext idx
            have hidx := congrFun he idx
            dsimp only at hidx
            rw [← hidx, Function.comp_apply, Function.comp_apply]
            refine Fin.addCases (fun j => ?_) (fun k => ?_) (Fin.cast (har_succ h.rel) idx)
            · simp [Fin.addCases_left, Term.realize_relabel, hvsym, hb]
            · simp only [Fin.addCases_right, Term.realize_var]
              exact congrFun hb k
          rw [htEq]
          dsimp only [I]
          right
          convert hHeadC using 1
          funext j
          have hcast : Fin.cast (har_succ h.rel) (Fin.castAdd free j) = Fin.castAdd free j :=
            Fin.ext rfl
          rw [Function.comp_apply, hcast, Fin.addCases_left]
      · cases hH : C.head with
        | none =>
          dsimp only [toRule] at hhead
          rw [hH] at hhead
          dsimp only at hhead
          have hi : (0 : Fin (N + 1)) = i := (Sigma.ext_iff.mp hhead).1
          subst hi
          have htEq : t = b := by
            have he := eq_of_heq (Sigma.ext_iff.mp hhead).2
            funext k
            have hk := congrFun he k
            dsimp only at hk
            simpa [b] using hk.symm
          rw [htEq]
          exact hb
        | some h =>
          dsimp only [toRule] at hhead
          rw [hH] at hhead
          dsimp only at hhead
          have hi : h.rel.succ = i := (Sigma.ext_iff.mp hhead).1
          subst hi
          have htEq : (fun k => t (Fin.natAdd (Ψ.arity ⟨h.rel.val, h.rel.isLt⟩) k)) = b := by
            have he := eq_of_heq (Sigma.ext_iff.mp hhead).2
            funext k
            have hk := congrFun he (Fin.natAdd (Ψ.arity ⟨h.rel.val, h.rel.isLt⟩) k)
            have hcast : Fin.cast (har_succ h.rel)
                (Fin.natAdd (Ψ.arity ⟨h.rel.val, h.rel.isLt⟩) k) =
                Fin.natAdd (Ψ.arity h.rel) k := Fin.ext rfl
            dsimp only at hk
            rw [Function.comp_apply, hcast, Fin.addCases_right] at hk
            exact hk.symm.trans (by simp [b])
          dsimp only [I]
          left
          rw [htEq]
          exact hb
    have hNotIn : a ∉ I 0 := by change ¬ (a ≠ a); simp
    exact hNotIn ((P.step M).lfp_le hPre 0 hGoal)
  · intro hNo
    by_contra hNotGoal
    apply hNo
    let R : RelInterp Ψ.arity M := fun i => {t | Fin.append t a ∈ P.lfp M i.succ}
    refine ⟨R, fun C hC x hBody hLits hFo => ?_⟩
    let v : Fin (free + C.width) → M := Fin.append a x
    have hvsym : v ∘ fse C.width = Sum.elim a x :=
      sum_elim_comp_finSumFinEquiv a x
    have hRuleBody : (toRule C).BodyHolds (P.lfp M) v := by
      refine ⟨fun α' hα' u => ?_, fun l' hl' => ?_, fun φ' hφ' => ?_⟩
      · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
        have h1 := hBody α hα u
        dsimp only [R, Set.mem_ofPred_eq] at h1 ⊢
        have hSub : Sum.elim v u ∘ Sum.map (fse C.width) id = Sum.elim (Sum.elim a x) u := by
          funext s
          cases s with
          | inl q => exact congrFun hvsym q
          | inr q => rfl
        have hApp : (fun j => Term.realize (Sum.elim v u)
            (((Fin.addCases (fun j => (α.args j).relabel (Sum.map (fse C.width) id))
              (fun k => .var (.inl (Fin.castAdd C.width k)))) ∘ Fin.cast (har_succ α.rel)) j)) =
            Fin.append (fun j => (α.args j).realize (Sum.elim (Sum.elim a x) u)) a := by
          funext idx
          rw [Function.comp_apply]
          refine Fin.addCases (fun j => ?_) (fun k => ?_) idx
          · have hcast : Fin.cast (har_succ α.rel) (Fin.castAdd free j) =
                Fin.castAdd free j := Fin.ext rfl
            rw [hcast, Fin.addCases_left, Fin.append_left, Term.realize_relabel, hSub]
          · have hcast : Fin.cast (har_succ α.rel) (Fin.natAdd (Ψ.arity α.rel) k) =
                Fin.natAdd (Ψ.arity α.rel) k := Fin.ext rfl
            rw [hcast, Fin.addCases_right, Fin.append_right]
            simp [v]
        rw [hApp]
        exact h1
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        rw [Literal.realize_relabel, hvsym]
        exact hLits l hl
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
        rw [Formula.realize_relabel, hvsym]
        exact hFo φ hφ
    cases hH : C.head with
    | none =>
      exfalso
      apply hNotGoal
      change a ∘ Fin.cast F.arity_target ∈ P.lfp M F.target
      rw [DatalogProgram.lfp_def, ← (P.step M).map_lfp, DatalogProgram.mem_step_iff]
      refine ⟨toRule C, List.mem_map.mpr ⟨C, hC, rfl⟩, v, hRuleBody, ?_⟩
      dsimp only [toRule]; rw [hH]; dsimp only
      refine Sigma.ext rfl (heq_of_eq (funext fun k => ?_))
      dsimp only [v]
      exact (Fin.append_left a x _).trans (congrArg a (Fin.ext rfl))
    | some h =>
      dsimp only [Option.elim]
      rw [RelAtom.holds_def]
      dsimp only [R, Set.mem_ofPred_eq]
      change Fin.append (fun j => (h.args j).realize (Sum.elim a x)) a ∘
        Fin.cast (har_succ h.rel) ∈ P.lfp M h.rel.succ
      rw [DatalogProgram.lfp_def, ← (P.step M).map_lfp, DatalogProgram.mem_step_iff]
      refine ⟨toRule C, List.mem_map.mpr ⟨C, hC, rfl⟩, v, hRuleBody, ?_⟩
      dsimp only [toRule]; rw [hH]; dsimp only
      refine Sigma.ext rfl (heq_of_eq (funext fun idx => ?_))
      dsimp only
      rw [Function.comp_apply, Function.comp_apply]
      refine Fin.addCases (fun j => ?_) (fun k => ?_) (Fin.cast (har_succ h.rel) idx)
      · rw [Fin.addCases_left, Fin.append_left, Term.realize_relabel, hvsym]
      · rw [Fin.addCases_right, Fin.append_right]
        simp [v]

/-- Converse direction of Proposition 4: every `DATALOG` / `DATALOG*` / `DATALOG^r` /
`DATALOG^{*r}` formula `F(x̄)` has an existential `SO-HORN` (resp. `*`, `^r`, `*r`) formula `Φ(x̄)`
equivalent to `¬ F(x̄)` on all structures. -/
theorem prop4_datalog_to_soHorn {free : ℕ} (F : DatalogFormula L free) :
    ∃ Φ : SOHornFormula L free,
      Φ.IsExistential ∧
      (F.prog.IsDatalog → Φ.IsHorn) ∧
      (F.prog.IsDatalogStar → Φ.IsHornStar) ∧
      (F.prog.IsDatalogR → Φ.IsHornR) ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
        Φ.Realize a ↔ ¬ F.Realize a := by
  let goalClause : HornClause L F.prog.arity free :=
    { width := 0
      body :=
        [⟨0, F.target, fun j => .var (.inl (.inl (Fin.cast F.arity_target j)))⟩]
      lits := []
      foGuards := []
      head := none }
  let ruleToClause (r : DatalogRule L F.prog.arity) : HornClause L F.prog.arity free :=
    { width := r.width
      body := r.body.map fun α =>
        ⟨α.bound, α.rel, fun j => (α.args j).relabel (Sum.map Sum.inr id)⟩
      lits := r.lits.map (Literal.relabel Sum.inr)
      foGuards := r.foGuards.map (Formula.relabel Sum.inr)
      head := some ⟨r.head.rel, fun j => (r.head.args j).relabel Sum.inr⟩ }
  let Φ : SOHornFormula L free :=
    { numRel := F.prog.numIDB
      arity := F.prog.arity
      quant := fun _ => .ex
      clauses := goalClause :: F.prog.rules.map ruleToClause }
  have hEx : Φ.IsExistential := fun _ => rfl
  have hStar : F.prog.IsDatalogStar → Φ.IsHornStar := by
    intro h C hC α hα
    simp only [Φ, List.mem_cons, List.mem_map] at hC
    rcases hC with rfl | ⟨r, hr, rfl⟩
    · simp only [goalClause, List.mem_singleton] at hα
      subst hα
      rfl
    · obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
      exact h r hr α₀ hα₀
  have hR : F.prog.IsDatalogR → Φ.IsHornR := by
    intro h C hC
    simp only [Φ, List.mem_cons, List.mem_map] at hC
    rcases hC with rfl | ⟨r, hr, rfl⟩
    · rfl
    · change r.foGuards.map (Formula.relabel Sum.inr) = []
      rw [h r hr]; rfl
  have hHorn : F.prog.IsDatalog → Φ.IsHorn := fun h C hC =>
    ⟨hStar (fun r hr => (h r hr).1) C hC, hR (fun r hr => (h r hr).2) C hC⟩
  refine ⟨Φ, hEx, hHorn, hStar, hR, fun M _ a => ?_⟩
  rw [SOHornFormula.realize_def, evalPrefix_eq_exists_of_isExistential Φ.quant Φ.arity hEx]
  have hRealize : (∃ R : RelInterp F.prog.arity M, ∀ C ∈ Φ.clauses, C.Holds R a) ↔
      ∃ R : RelInterp F.prog.arity M,
        F.prog.step M R ≤ R ∧ a ∘ Fin.cast F.arity_target ∉ R F.target := by
    constructor
    · rintro ⟨R, hCl⟩
      refine ⟨R, ?_, ?_⟩
      · intro i t ht
        rw [DatalogProgram.mem_step_iff] at ht
        obtain ⟨r, hr, v, hbody, hhead⟩ := ht
        have hC := hCl (ruleToClause r)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) v
        have hres := hC
          (fun α' hα' u => by
            obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
            have h1 := hbody.1 α hα u
            convert h1 using 1
            funext j
            simp only [Term.realize_relabel]
            congr 1; funext s; cases s <;> rfl)
          (fun l' hl' => by
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
            simpa [Literal.realize_relabel] using hbody.2.1 l hl)
          (fun φ' hφ' => by
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
            simpa [Formula.realize_relabel] using hbody.2.2 φ hφ)
        dsimp only [ruleToClause, Option.elim] at hres
        rw [RelAtom.holds_def] at hres
        have hheadEq : (⟨r.head.rel, fun j => (r.head.args j).realize v⟩ :
            Σ k, Fin (F.prog.arity k) → M) = ⟨i, t⟩ := hhead
        have hi : r.head.rel = i := (Sigma.ext_iff.mp hheadEq).1
        subst hi
        have htEq : t = fun j => (r.head.args j).realize v :=
          (eq_of_heq (Sigma.ext_iff.mp hheadEq).2).symm
        rw [htEq]
        convert hres using 1
        funext j
        simp [Term.realize_relabel]
      · intro hMem
        have hC := hCl goalClause List.mem_cons_self Fin.elim0
        apply hC
        · intro α hα u
          rw [List.mem_singleton] at hα
          subst hα
          exact hMem
        · intro l hl; simp [goalClause] at hl
        · intro φ hφ; simp [goalClause] at hφ
    · rintro ⟨R, hPre, hNot⟩
      refine ⟨R, fun C hC x hBody hLits hFo => ?_⟩
      simp only [Φ, List.mem_cons, List.mem_map] at hC
      rcases hC with rfl | ⟨r, hr, rfl⟩
      · apply hNot
        exact hBody _ List.mem_cons_self Fin.elim0
      · refine hPre r.head.rel ⟨r, hr, x, ⟨?_, ?_, ?_⟩,
            Sigma.ext rfl (heq_of_eq (funext fun j => ?_))⟩
        · intro α hα u
          have h1 := hBody _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
          convert h1 using 1
          funext j
          simp only [Term.realize_relabel]
          congr 1; funext s; cases s <;> rfl
        · intro l hl
          have h1 := hLits _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
          simpa [Literal.realize_relabel] using h1
        · intro φ hφ
          have h1 := hFo _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
          simpa [Formula.realize_relabel] using h1
        · simp [ruleToClause, Term.realize_relabel]
  rw [hRealize, DatalogFormula.realize_def]
  constructor
  · rintro ⟨R, hPre, hNot⟩ hMem
    exact hNot ((F.prog.step M).lfp_le hPre F.target hMem)
  · intro hNot
    exact ⟨F.prog.lfp M, le_of_eq (F.prog.step M).map_lfp, hNot⟩

/-- **Proposition 4** (`pro:HORN=NegDATALOG`, `revisedhorn.tex:969-1084`):
On all structures over any relational-and-constant vocabulary:
1. Every `SO-HORN` (resp. `SO-HORN*`, `SO-HORN^r`, `SO-HORN^{*r}`) formula `Φ` is equivalent to the
   negation `¬ F` of a `DATALOG` (resp. `DATALOG*`, `DATALOG^r`, `DATALOG^{*r}`) formula `F`.
2. Conversely, every `DATALOG` (resp. `DATALOG*`, `DATALOG^r`, `DATALOG^{*r}`) formula `F` is
   equivalent to the negation `¬ Φ` of an existential `SO-HORN` (resp. `SO-HORN*`, `SO-HORN^r`,
   `SO-HORN^{*r}`) formula `Φ`. -/
theorem prop4_soHorn_equiv_neg_datalog [IsRelOrConst L] {free : ℕ} :
    (∀ Φ : SOHornFormula L free,
      ∃ F : DatalogFormula L free,
        (Φ.IsHorn → F.prog.IsDatalog) ∧
        (Φ.IsHornStar → F.prog.IsDatalogStar) ∧
        (Φ.IsHornR → F.prog.IsDatalogR) ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
          F.Realize a ↔ ¬ Φ.Realize a) ∧
    (∀ F : DatalogFormula L free,
      ∃ Φ : SOHornFormula L free,
        Φ.IsExistential ∧
        (F.prog.IsDatalog → Φ.IsHorn) ∧
        (F.prog.IsDatalogStar → Φ.IsHornStar) ∧
        (F.prog.IsDatalogR → Φ.IsHornR) ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
          Φ.Realize a ↔ ¬ F.Realize a) := by
  refine ⟨fun Φ => ?_, fun F => prop4_datalog_to_soHorn F⟩
  obtain ⟨Ψ, hEx, hH, hS, hR, hEqΨ⟩ := soHorn_existential_collapse.{u, v, w} Φ
  obtain ⟨F, hDH, hDS, hDR, hEqF⟩ := existential_soHorn_to_neg_datalog.{u, v, w} Ψ hEx
  exact ⟨F, fun h => hDH (hH h), fun h => hDS (hS h), fun h => hDR (hR h),
    fun M _ a => (hEqF M a).trans (not_congr (hEqΨ M a))⟩

/-! ### Corollary 5: `SO-HORN* ⊆ SO-HORN^r ≡ SO-HORN^{*r}` -/

/-- **Corollary 5** (`revisedhorn.tex:1087-1106`):
On all structures over any relational-and-constant vocabulary:
1. Every `SO-HORN*` formula is equivalent to an `SO-HORN^r` formula (`SO-HORN* ⊆ SO-HORN^r`).
2. Every `SO-HORN^{*r}` formula is equivalent to an `SO-HORN^r` formula
   (`SO-HORN^r ≡ SO-HORN^{*r}`). -/
theorem cor5_soHornStar_subset_soHornR_equiv_soHornStarR [IsRelOrConst L] {free : ℕ} :
    (∀ Φ : SOHornFormula L free, Φ.IsHornStar →
      ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornR ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a) ∧
    (∀ Φ : SOHornFormula L free,
      ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornR ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a) := by
  have hAll : ∀ Φ : SOHornFormula L free,
      ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornR ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
    intro Φ
    obtain ⟨F, _, _, _, hEqF⟩ := (prop4_soHorn_equiv_neg_datalog.{u, v, w}).1 Φ
    obtain ⟨F', hFR, hEqF'⟩ := cor2_datalogStarR_equiv_datalogR.{u, v, w} F
    obtain ⟨Ψ, hEx, _, _, hΨR, hEqΨ⟩ := (prop4_soHorn_equiv_neg_datalog.{u, v, w}).2 F'
    refine ⟨Ψ, hEx, hΨR hFR, fun M _ a => ?_⟩
    rw [hEqΨ M a, hEqF' M a, hEqF M a, not_not]
  exact ⟨fun Φ _ => hAll Φ, hAll⟩

end Prop4

end Papers.arxiv_2209_04837
