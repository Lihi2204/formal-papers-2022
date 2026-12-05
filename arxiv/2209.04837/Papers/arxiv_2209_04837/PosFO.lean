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

public import Papers.arxiv_2209_04837.Datalog
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Positive First-Order Fixed-Point Systems Compiled into `DATALOG^r`

This helper module defines positive first-order formulas (`PosFOFormula`) and simultaneous
positive first-order least fixed-point systems (`PosFOSystem`), and compiles any `PosFOSystem`
into an equivalent `DATALOG^r` formula (`foGuards = []`), using `RevisedAtom` (`bound = 1`) for
universal quantifiers.

It is used in `Papers.arxiv_2209_04837.FixedPointCollapse` to compile the Gurevich–Shelah
stage-comparison system of a `MultiIFP` into `DATALOG^r`.

## References

* S. Feng and X. Zhao, *The Complexity and Expressive Power of Second-Order Extended Logic*,
  Studies in Logic 5 (2012), 11–34, `arXiv:2209.04837`, Section 3, Theorem 2.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure

universe u v w

/-- Positive first-order formulas (in negation normal form) over extensional language `L` and
positive intensional relation symbols `V` of arities `baseAr`. Extensional `L`-atoms may appear
with either polarity via `Literal L (Fin k)`; intensional relations appear only positively. -/
inductive PosFOFormula (L : Language.{u, v}) {V : Type} (baseAr : V → ℕ) :
    ℕ → Type (max u v)
  | top {k : ℕ} : PosFOFormula L baseAr k
  | bot {k : ℕ} : PosFOFormula L baseAr k
  | lit {k : ℕ} (l : Literal L (Fin k)) : PosFOFormula L baseAr k
  | idb {k : ℕ} (b : V) (args : Fin (baseAr b) → L.Term (Fin k)) : PosFOFormula L baseAr k
  | and {k : ℕ} (φ ψ : PosFOFormula L baseAr k) : PosFOFormula L baseAr k
  | or {k : ℕ} (φ ψ : PosFOFormula L baseAr k) : PosFOFormula L baseAr k
  | ex {k : ℕ} (φ : PosFOFormula L baseAr (k + 1)) : PosFOFormula L baseAr k
  | all {k : ℕ} (φ : PosFOFormula L baseAr (k + 1)) : PosFOFormula L baseAr k

namespace PosFOFormula

variable {L : Language.{u, v}} {V : Type} {baseAr : V → ℕ}

/-- Semantics of a positive first-order formula under base IDB interpretation `I`. -/
@[expose]
def Realize {M : Type w} [L.Structure M] (I : RelInterp baseAr M) :
    {k : ℕ} → PosFOFormula L baseAr k → (Fin k → M) → Prop
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .lit l, v => l.Realize v
  | _, .idb b args, v => (fun j => (args j).realize v) ∈ I b
  | _, .and φ ψ, v => φ.Realize I v ∧ ψ.Realize I v
  | _, .or φ ψ, v => φ.Realize I v ∨ ψ.Realize I v
  | _, .ex φ, v => ∃ y : M, φ.Realize I (Fin.snoc v y)
  | _, .all φ, v => ∀ y : M, φ.Realize I (Fin.snoc v y)

theorem realize_top {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (v : Fin k → M) : (PosFOFormula.top : PosFOFormula L baseAr k).Realize I v ↔ True := Iff.rfl

theorem realize_bot {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (v : Fin k → M) : (PosFOFormula.bot : PosFOFormula L baseAr k).Realize I v ↔ False := Iff.rfl

theorem realize_lit {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (l : Literal L (Fin k)) (v : Fin k → M) :
    (PosFOFormula.lit l : PosFOFormula L baseAr k).Realize I v ↔ l.Realize v := Iff.rfl

theorem realize_idb {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (b : V) (args : Fin (baseAr b) → L.Term (Fin k)) (v : Fin k → M) :
    (PosFOFormula.idb b args).Realize I v ↔ (fun j => (args j).realize v) ∈ I b := Iff.rfl

theorem realize_and {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (φ ψ : PosFOFormula L baseAr k) (v : Fin k → M) :
    (φ.and ψ).Realize I v ↔ φ.Realize I v ∧ ψ.Realize I v := Iff.rfl

theorem realize_or {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (φ ψ : PosFOFormula L baseAr k) (v : Fin k → M) :
    (φ.or ψ).Realize I v ↔ φ.Realize I v ∨ ψ.Realize I v := Iff.rfl

theorem realize_ex {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (φ : PosFOFormula L baseAr (k + 1)) (v : Fin k → M) :
    (φ.ex).Realize I v ↔ ∃ y : M, φ.Realize I (Fin.snoc v y) := Iff.rfl

theorem realize_all {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (φ : PosFOFormula L baseAr (k + 1)) (v : Fin k → M) :
    (φ.all).Realize I v ↔ ∀ y : M, φ.Realize I (Fin.snoc v y) := Iff.rfl

theorem Realize.mono {M : Type w} [L.Structure M] {I J : RelInterp baseAr M}
    (hIJ : I ≤ J) : {k : ℕ} → (φ : PosFOFormula L baseAr k) → {v : Fin k → M} →
    φ.Realize I v → φ.Realize J v
  | _, .top, _, h => h
  | _, .bot, _, h => h
  | _, .lit _, _, h => h
  | _, .idb b _, _, h => hIJ b h
  | _, .and φ ψ, _, h => ⟨Realize.mono hIJ φ h.1, Realize.mono hIJ ψ h.2⟩
  | _, .or φ ψ, _, h => h.elim (fun h₁ => Or.inl (Realize.mono hIJ φ h₁))
      (fun h₂ => Or.inr (Realize.mono hIJ ψ h₂))
  | _, .ex φ, _, h => h.elim fun y hy => ⟨y, Realize.mono hIJ φ hy⟩
  | _, .all φ, _, h => fun y => Realize.mono hIJ φ (h y)

/-- Relabel free variables along `f : Fin k₁ → Fin k₂`. -/
@[expose]
def relabel : {k₁ k₂ : ℕ} → (Fin k₁ → Fin k₂) →
    PosFOFormula L baseAr k₁ → PosFOFormula L baseAr k₂
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, f, .lit l => .lit (l.relabel f)
  | _, _, f, .idb b args => .idb b (fun j => (args j).relabel f)
  | _, _, f, .and φ ψ => .and (φ.relabel f) (ψ.relabel f)
  | _, _, f, .or φ ψ => .or (φ.relabel f) (ψ.relabel f)
  | _, _, f, .ex φ => .ex (φ.relabel (Fin.lastCases (Fin.last _) (fun p => (f p).castSucc)))
  | _, _, f, .all φ => .all (φ.relabel (Fin.lastCases (Fin.last _) (fun p => (f p).castSucc)))

private theorem snoc_comp_lift {M : Type w} {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    (v : Fin k₂ → M) (y : M) :
    Fin.snoc v y ∘ Fin.lastCases (Fin.last k₂) (fun p => (f p).castSucc) =
      Fin.snoc (v ∘ f) y := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro p; simp

theorem realize_relabel {M : Type w} [L.Structure M] (I : RelInterp baseAr M) :
    {k₁ k₂ : ℕ} → (f : Fin k₁ → Fin k₂) → (φ : PosFOFormula L baseAr k₁) → (v : Fin k₂ → M) →
    (φ.relabel f).Realize I v ↔ φ.Realize I (v ∘ f)
  | _, _, _, .top, _ => Iff.rfl
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, f, .lit l, v => Literal.realize_relabel f l v
  | _, _, f, .idb b args, v => by
      simp only [relabel, Realize, Term.realize_relabel]
  | _, _, f, .and φ ψ, v =>
      and_congr (realize_relabel I f φ v) (realize_relabel I f ψ v)
  | _, _, f, .or φ ψ, v =>
      or_congr (realize_relabel I f φ v) (realize_relabel I f ψ v)
  | _, _, f, .ex φ, v =>
      exists_congr fun y => by
        rw [realize_relabel I _ φ (Fin.snoc v y), snoc_comp_lift]
  | _, _, f, .all φ, v =>
      forall_congr' fun y => by
        rw [realize_relabel I _ φ (Fin.snoc v y), snoc_comp_lift]

/-- Conjunction over a finite list of `PosFOFormula`s. -/
@[expose]
def bigAnd {k : ℕ} : List (PosFOFormula L baseAr k) → PosFOFormula L baseAr k
  | [] => .top
  | φ :: fs => .and φ (bigAnd fs)

theorem realize_bigAnd {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (fs : List (PosFOFormula L baseAr k)) (v : Fin k → M) :
    (bigAnd fs).Realize I v ↔ ∀ φ ∈ fs, φ.Realize I v := by
  induction fs with
  | nil => simp [bigAnd, Realize]
  | cons φ fs ih => simp [bigAnd, Realize, ih]

/-- Disjunction over a finite list of `PosFOFormula`s. -/
@[expose]
def bigOr {k : ℕ} : List (PosFOFormula L baseAr k) → PosFOFormula L baseAr k
  | [] => .bot
  | φ :: fs => .or φ (bigOr fs)

theorem realize_bigOr {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ}
    (fs : List (PosFOFormula L baseAr k)) (v : Fin k → M) :
    (bigOr fs).Realize I v ↔ ∃ φ ∈ fs, φ.Realize I v := by
  induction fs with
  | nil => simp [bigOr, Realize]
  | cons φ fs ih => simp [bigOr, Realize, ih]

/-- Bind `n` existential quantifiers on the last `n` coordinates. -/
@[expose]
def exs {k : ℕ} : (n : ℕ) → PosFOFormula L baseAr (k + n) → PosFOFormula L baseAr k
  | 0, φ => φ
  | n + 1, φ => exs n (.ex φ)

/-- Bind `n` universal quantifiers on the last `n` coordinates. -/
@[expose]
def alls {k : ℕ} : (n : ℕ) → PosFOFormula L baseAr (k + n) → PosFOFormula L baseAr k
  | 0, φ => φ
  | n + 1, φ => alls n (.all φ)

theorem append_snoc_eq {M : Type w} {k n : ℕ} (v : Fin k → M) (u : Fin n → M) (y : M) :
    Fin.append v (Fin.snoc u y) = Fin.snoc (Fin.append v u) y := by
  funext i
  refine Fin.addCases (m := k) (n := n + 1) (fun p => ?_) (fun q => ?_) i
  · have h : Fin.castAdd (n + 1) p = (Fin.castAdd n p).castSucc := Fin.ext rfl
    rw [Fin.append_left, h, Fin.snoc_castSucc, Fin.append_left]
  · refine Fin.lastCases ?_ ?_ q
    · rw [Fin.append_right, Fin.snoc_last]
      simp [Fin.snoc]
    · intro r
      have h : Fin.natAdd k r.castSucc = (Fin.natAdd k r).castSucc := Fin.ext rfl
      rw [Fin.append_right, Fin.snoc_castSucc, h, Fin.snoc_castSucc, Fin.append_right]

theorem realize_exs {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ} :
    (n : ℕ) → (φ : PosFOFormula L baseAr (k + n)) → (v : Fin k → M) →
    (exs n φ).Realize I v ↔ ∃ u : Fin n → M, φ.Realize I (Fin.append v u)
  | 0, φ, v => by
      simp only [exs]
      have h : ∀ u : Fin 0 → M, Fin.append v u = v := fun u => by
        funext i; exact Fin.append_left v u i
      exact ⟨fun hv => ⟨Fin.elim0, by rw [h]; exact hv⟩, fun ⟨u, hu⟩ => by rwa [h] at hu⟩
  | n + 1, φ, v => by
      simp only [exs]
      rw [realize_exs I n (.ex φ) v]
      simp only [Realize]
      constructor
      · rintro ⟨u, y, hy⟩
        exact ⟨Fin.snoc u y, by rw [append_snoc_eq]; exact hy⟩
      · rintro ⟨u, hu⟩
        refine ⟨Fin.init u, u (Fin.last n), ?_⟩
        rw [← append_snoc_eq, Fin.snoc_init_self]
        exact hu

theorem realize_alls {M : Type w} [L.Structure M] (I : RelInterp baseAr M) {k : ℕ} :
    (n : ℕ) → (φ : PosFOFormula L baseAr (k + n)) → (v : Fin k → M) →
    (alls n φ).Realize I v ↔ ∀ u : Fin n → M, φ.Realize I (Fin.append v u)
  | 0, φ, v => by
      simp only [alls]
      have h : ∀ u : Fin 0 → M, Fin.append v u = v := fun u => by
        funext i; exact Fin.append_left v u i
      exact ⟨fun hv u => by rw [h]; exact hv, fun hu => by simpa [h] using hu Fin.elim0⟩
  | n + 1, φ, v => by
      simp only [alls]
      rw [realize_alls I n (.all φ) v]
      simp only [Realize]
      constructor
      · intro h u
        have := h (Fin.init u) (u (Fin.last n))
        rwa [← append_snoc_eq, Fin.snoc_init_self] at this
      · intro h u y
        rw [← append_snoc_eq]
        exact h (Fin.snoc u y)

/-- Subformula tree nodes of `φ`, used as auxiliary IDB indices without `Fin` arithmetic. -/
private def Node : {k : ℕ} → PosFOFormula L baseAr k → Type
  | _, .top => Unit
  | _, .bot => Unit
  | _, .lit _ => Unit
  | _, .idb _ _ => Unit
  | _, .and φ ψ => Unit ⊕ Node φ ⊕ Node ψ
  | _, .or φ ψ => Unit ⊕ Node φ ⊕ Node ψ
  | _, .ex φ => Unit ⊕ Node φ
  | _, .all φ => Unit ⊕ Node φ

@[implicit_reducible]
private def instFintypeNode : {k : ℕ} → (φ : PosFOFormula L baseAr k) → Fintype (Node φ)
  | _, .top => inferInstanceAs (Fintype Unit)
  | _, .bot => inferInstanceAs (Fintype Unit)
  | _, .lit _ => inferInstanceAs (Fintype Unit)
  | _, .idb _ _ => inferInstanceAs (Fintype Unit)
  | _, .and φ ψ =>
      let _ := instFintypeNode φ
      let _ := instFintypeNode ψ
      inferInstanceAs (Fintype (Unit ⊕ Node φ ⊕ Node ψ))
  | _, .or φ ψ =>
      let _ := instFintypeNode φ
      let _ := instFintypeNode ψ
      inferInstanceAs (Fintype (Unit ⊕ Node φ ⊕ Node ψ))
  | _, .ex φ =>
      let _ := instFintypeNode φ
      inferInstanceAs (Fintype (Unit ⊕ Node φ))
  | _, .all φ =>
      let _ := instFintypeNode φ
      inferInstanceAs (Fintype (Unit ⊕ Node φ))

/-- Root node of `φ`. -/
private def root : {k : ℕ} → (φ : PosFOFormula L baseAr k) → Node φ
  | _, .top => ()
  | _, .bot => ()
  | _, .lit _ => ()
  | _, .idb _ _ => ()
  | _, .and _ _ => .inl ()
  | _, .or _ _ => .inl ()
  | _, .ex _ => .inl ()
  | _, .all _ => .inl ()

/-- Arity of each subformula node. -/
private def nodeAr : {k : ℕ} → (φ : PosFOFormula L baseAr k) → Node φ → ℕ
  | k, .top, _ => k
  | k, .bot, _ => k
  | k, .lit _, _ => k
  | k, .idb _ _, _ => k
  | k, .and _ _, u => Sum.elim (fun _ => k) (Sum.elim (nodeAr _) (nodeAr _)) u
  | k, .or _ _, u => Sum.elim (fun _ => k) (Sum.elim (nodeAr _) (nodeAr _)) u
  | k, .ex _, u => Sum.elim (fun _ => k) (nodeAr _) u
  | k, .all _, u => Sum.elim (fun _ => k) (nodeAr _) u

private theorem nodeAr_root : {k : ℕ} → (φ : PosFOFormula L baseAr k) →
    nodeAr φ (root φ) = k
  | _, .top => rfl
  | _, .bot => rfl
  | _, .lit _ => rfl
  | _, .idb _ _ => rfl
  | _, .and _ _ => rfl
  | _, .or _ _ => rfl
  | _, .ex _ => rfl
  | _, .all _ => rfl

/-- Canonical interpretation of every subformula node under base interpretation `I`. -/
private def nodeEval {M : Type w} [L.Structure M] (I : RelInterp baseAr M) :
    {k : ℕ} → (φ : PosFOFormula L baseAr k) → (u : Node φ) → Set (Fin (nodeAr φ u) → M)
  | _, .top, _ => {v | Realize (L := L) I .top v}
  | _, .bot, _ => {v | Realize (L := L) I .bot v}
  | _, .lit l, _ => {v | Realize (L := L) I (.lit l) v}
  | _, .idb b args, _ => {v | Realize (L := L) I (.idb b args) v}
  | _, .and φ ψ, u =>
      match u with
      | .inl () => {v | Realize (L := L) I (.and φ ψ) v}
      | .inr (.inl u') => nodeEval I φ u'
      | .inr (.inr u') => nodeEval I ψ u'
  | _, .or φ ψ, u =>
      match u with
      | .inl () => {v | Realize (L := L) I (.or φ ψ) v}
      | .inr (.inl u') => nodeEval I φ u'
      | .inr (.inr u') => nodeEval I ψ u'
  | _, .ex φ, u =>
      match u with
      | .inl () => {v | Realize (L := L) I (.ex φ) v}
      | .inr u' => nodeEval I φ u'
  | _, .all φ, u =>
      match u with
      | .inl () => {v | Realize (L := L) I (.all φ) v}
      | .inr u' => nodeEval I φ u'

private theorem mem_nodeEval_root {M : Type w} [L.Structure M] (I : RelInterp baseAr M) :
    {k : ℕ} → (φ : PosFOFormula L baseAr k) → (v : Fin (nodeAr φ (root φ)) → M) →
    v ∈ nodeEval I φ (root φ) ↔ φ.Realize I (v ∘ Fin.cast (nodeAr_root φ).symm)
  | _, .top, _ => Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .lit _, _ => Iff.rfl
  | _, .idb _ _, _ => Iff.rfl
  | _, .and _ _, _ => Iff.rfl
  | _, .or _ _, _ => Iff.rfl
  | _, .ex _, _ => Iff.rfl
  | _, .all _, _ => Iff.rfl

end PosFOFormula

/-- Reindex IDB symbols of a `RelAtom` along an arity-preserving map. -/
private def RelAtom.mapIDB {L : Language.{u, v}} {V₁ V₂ α : Type}
    {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    (a : RelAtom L ar₁ α) : RelAtom L ar₂ α where
  rel := f a.rel
  args j := a.args (Fin.cast (hf a.rel) j)

/-- Reindex IDB symbols of a `RevisedAtom` along an arity-preserving map. -/
private def RevisedAtom.mapIDB {L : Language.{u, v}} {V₁ V₂ α : Type}
    {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    (a : RevisedAtom L ar₁ α) : RevisedAtom L ar₂ α where
  bound := a.bound
  rel := f a.rel
  args j := a.args (Fin.cast (hf a.rel) j)

/-- Reindex IDB symbols of a `DatalogRule` along an arity-preserving map. -/
private def DatalogRule.mapIDB {L : Language.{u, v}} {V₁ V₂ : Type}
    {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    (r : DatalogRule L ar₁) : DatalogRule L ar₂ where
  width := r.width
  head := r.head.mapIDB f hf
  body := r.body.map (RevisedAtom.mapIDB f hf)
  lits := r.lits
  foGuards := r.foGuards

private theorem RevisedAtom.holds_mapIDB {L : Language.{u, v}} {V₁ V₂ α : Type}
    {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    {M : Type w} [L.Structure M] (a : RevisedAtom L ar₁ α)
    (R : RelInterp ar₂ M) (v : α → M) :
    (a.mapIDB f hf).Holds R v ↔
      a.Holds (fun i => {t | t ∘ Fin.cast (hf i) ∈ R (f i)}) v :=
  Iff.rfl

private theorem DatalogRule.bodyHolds_mapIDB {L : Language.{u, v}} {V₁ V₂ : Type}
    {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    {M : Type w} [L.Structure M] (r : DatalogRule L ar₁)
    (R : RelInterp ar₂ M) (v : Fin r.width → M) :
    (r.mapIDB f hf).BodyHolds R v ↔
      r.BodyHolds (fun i => {t | t ∘ Fin.cast (hf i) ∈ R (f i)}) v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun α hα => (RevisedAtom.holds_mapIDB f hf α R v).mp
      (h1 _ (List.mem_map_of_mem hα)), h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun β hβ => ?_, h2, h3⟩
    rcases List.mem_map.mp hβ with ⟨α, hα, rfl⟩
    exact (RevisedAtom.holds_mapIDB f hf α R v).mpr (h1 α hα)

private theorem mem_relInterp_cast {α : Type} {ar : α → ℕ} {M : Type w}
    (C : RelInterp ar M) {s₁ s₂ : α} (hs : s₁ = s₂) (t : Fin (ar s₂) → M)
    (har : ar s₁ = ar s₂ := congrArg ar hs) :
    t ∘ Fin.cast har ∈ C s₁ ↔ t ∈ C s₂ := by
  subst hs; rfl

/-- Compile a `PosFOFormula` into `DATALOG^r` rules over IDB index type `V ⊕ Node φ`. -/
private def PosFOFormula.compileRules {L : Language.{u, v}} {V : Type} {baseAr : V → ℕ} :
    {k : ℕ} → (φ : PosFOFormula L baseAr k) →
    List (DatalogRule L (Sum.elim baseAr (nodeAr φ)))
  | k, .top =>
      [{ width := k
         head := ⟨.inr (), fun i => Term.var i⟩
         body := []
         lits := []
         foGuards := [] }]
  | _, .bot => []
  | k, .lit l =>
      [{ width := k
         head := ⟨.inr (), fun i => Term.var i⟩
         body := []
         lits := [l]
         foGuards := [] }]
  | k, .idb b args =>
      [{ width := k
         head := ⟨.inr (), fun i => Term.var i⟩
         body := [RevisedAtom.ofAtom ⟨.inl b, args⟩]
         lits := []
         foGuards := [] }]
  | k, .and φ ψ =>
      let fL : V ⊕ Node φ → V ⊕ Node (.and φ ψ) := Sum.map id (fun u => Sum.inr (Sum.inl u))
      let fR : V ⊕ Node ψ → V ⊕ Node (.and φ ψ) := Sum.map id (fun u => Sum.inr (Sum.inr u))
      let hfL : ∀ s, Sum.elim baseAr (nodeAr (.and φ ψ)) (fL s) =
          Sum.elim baseAr (nodeAr φ) s := fun s => by cases s <;> rfl
      let hfR : ∀ s, Sum.elim baseAr (nodeAr (.and φ ψ)) (fR s) =
          Sum.elim baseAr (nodeAr ψ) s := fun s => by cases s <;> rfl
      let topRule : DatalogRule L (Sum.elim baseAr (nodeAr (.and φ ψ))) :=
        { width := k
          head := ⟨.inr (Sum.inl ()), fun i => Term.var i⟩
          body :=
            [RevisedAtom.ofAtom ⟨.inr (Sum.inr (Sum.inl (root φ))),
              fun i => Term.var (Fin.cast (nodeAr_root φ) i)⟩,
             RevisedAtom.ofAtom ⟨.inr (Sum.inr (Sum.inr (root ψ))),
              fun i => Term.var (Fin.cast (nodeAr_root ψ) i)⟩]
          lits := []
          foGuards := [] }
      topRule :: ((compileRules φ).map (DatalogRule.mapIDB fL hfL) ++
        (compileRules ψ).map (DatalogRule.mapIDB fR hfR))
  | k, .or φ ψ =>
      let fL : V ⊕ Node φ → V ⊕ Node (.or φ ψ) := Sum.map id (fun u => Sum.inr (Sum.inl u))
      let fR : V ⊕ Node ψ → V ⊕ Node (.or φ ψ) := Sum.map id (fun u => Sum.inr (Sum.inr u))
      let hfL : ∀ s, Sum.elim baseAr (nodeAr (.or φ ψ)) (fL s) =
          Sum.elim baseAr (nodeAr φ) s := fun s => by cases s <;> rfl
      let hfR : ∀ s, Sum.elim baseAr (nodeAr (.or φ ψ)) (fR s) =
          Sum.elim baseAr (nodeAr ψ) s := fun s => by cases s <;> rfl
      let topL : DatalogRule L (Sum.elim baseAr (nodeAr (.or φ ψ))) :=
        { width := k
          head := ⟨.inr (Sum.inl ()), fun i => Term.var i⟩
          body := [RevisedAtom.ofAtom ⟨.inr (Sum.inr (Sum.inl (root φ))),
            fun i => Term.var (Fin.cast (nodeAr_root φ) i)⟩]
          lits := []
          foGuards := [] }
      let topR : DatalogRule L (Sum.elim baseAr (nodeAr (.or φ ψ))) :=
        { width := k
          head := ⟨.inr (Sum.inl ()), fun i => Term.var i⟩
          body := [RevisedAtom.ofAtom ⟨.inr (Sum.inr (Sum.inr (root ψ))),
            fun i => Term.var (Fin.cast (nodeAr_root ψ) i)⟩]
          lits := []
          foGuards := [] }
      topL :: topR :: ((compileRules φ).map (DatalogRule.mapIDB fL hfL) ++
        (compileRules ψ).map (DatalogRule.mapIDB fR hfR))
  | k, .ex φ =>
      let fC : V ⊕ Node φ → V ⊕ Node (.ex φ) := Sum.map id (fun u => Sum.inr u)
      let hfC : ∀ s, Sum.elim baseAr (nodeAr (.ex φ)) (fC s) =
          Sum.elim baseAr (nodeAr φ) s := fun s => by cases s <;> rfl
      let topRule : DatalogRule L (Sum.elim baseAr (nodeAr (.ex φ))) :=
        { width := k + 1
          head := ⟨.inr (Sum.inl ()), fun i => Term.var i.castSucc⟩
          body := [RevisedAtom.ofAtom ⟨.inr (Sum.inr (root φ)),
            fun i => Term.var (Fin.cast (nodeAr_root φ) i)⟩]
          lits := []
          foGuards := [] }
      topRule :: (compileRules φ).map (DatalogRule.mapIDB fC hfC)
  | k, .all φ =>
      let fC : V ⊕ Node φ → V ⊕ Node (.all φ) := Sum.map id (fun u => Sum.inr u)
      let hfC : ∀ s, Sum.elim baseAr (nodeAr (.all φ)) (fC s) =
          Sum.elim baseAr (nodeAr φ) s := fun s => by cases s <;> rfl
      let topRule : DatalogRule L (Sum.elim baseAr (nodeAr (.all φ))) :=
        { width := k
          head := ⟨.inr (Sum.inl ()), fun i => Term.var i⟩
          body := [⟨1, .inr (Sum.inr (root φ)), fun i =>
            Fin.lastCases (Term.var (.inr 0)) (fun p => Term.var (.inl p))
              (Fin.cast (nodeAr_root φ) i)⟩]
          lits := []
          foGuards := [] }
      topRule :: (compileRules φ).map (DatalogRule.mapIDB fC hfC)

private theorem PosFOFormula.compileRules_onlyLit {L : Language.{u, v}} {V : Type}
    {baseAr : V → ℕ} : {k : ℕ} → (φ : PosFOFormula L baseAr k) →
    ∀ r ∈ φ.compileRules, r.HasOnlyLiteralGuards
  | _, .top, r, hr => by simp only [compileRules, List.mem_singleton] at hr; subst hr; rfl
  | _, .bot, _, hr => by simp [compileRules] at hr
  | _, .lit _, r, hr => by simp only [compileRules, List.mem_singleton] at hr; subst hr; rfl
  | _, .idb _ _, r, hr => by simp only [compileRules, List.mem_singleton] at hr; subst hr; rfl
  | _, .and φ ψ, r, hr => by
      simp only [compileRules, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
      · rfl
      · exact compileRules_onlyLit φ r' hr'
      · exact compileRules_onlyLit ψ r' hr'
  | _, .or φ ψ, r, hr => by
      simp only [compileRules, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | rfl | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
      · rfl
      · rfl
      · exact compileRules_onlyLit φ r' hr'
      · exact compileRules_onlyLit ψ r' hr'
  | _, .ex φ, r, hr => by
      simp only [compileRules, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · rfl
      · exact compileRules_onlyLit φ r' hr'
  | _, .all φ, r, hr => by
      simp only [compileRules, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · rfl
      · exact compileRules_onlyLit φ r' hr'

private def sumRelInterp {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} {M : Type w}
    (I₁ : RelInterp ar₁ M) (I₂ : RelInterp ar₂ M) : RelInterp (Sum.elim ar₁ ar₂) M
  | .inl i => I₁ i
  | .inr j => I₂ j

/-- Every rule emitted by `compileRules φ` is sound for `sumRelInterp I (nodeEval I φ)`. -/
private theorem PosFOFormula.compileRules_sound {L : Language.{u, v}} {V : Type}
    {baseAr : V → ℕ} {M : Type w} [L.Structure M] (I : RelInterp baseAr M) :
    {k : ℕ} → (φ : PosFOFormula L baseAr k) →
    ∀ r ∈ φ.compileRules, ∀ v : Fin r.width → M,
      r.BodyHolds (sumRelInterp I (nodeEval I φ)) v →
      (fun j => (r.head.args j).realize v) ∈ sumRelInterp I (nodeEval I φ) r.head.rel
  | _, .top, r, hr, _, _ => by
      simp only [PosFOFormula.compileRules, List.mem_singleton] at hr; subst hr
      exact True.intro
  | _, .bot, _, hr, _, _ => by simp [PosFOFormula.compileRules] at hr
  | _, .lit l, r, hr, v, hb => by
      simp only [PosFOFormula.compileRules, List.mem_singleton] at hr; subst hr
      exact hb.2.1 l List.mem_cons_self
  | _, .idb b args, r, hr, v, hb => by
      simp only [PosFOFormula.compileRules, List.mem_singleton] at hr; subst hr
      have h1 := hb.1 _ List.mem_cons_self
      simp only [RevisedAtom.holds_ofAtom, RelAtom.holds_def] at h1
      exact h1
  | _, .and φ ψ, r, hr, v, hb => by
      simp only [PosFOFormula.compileRules, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
      · have h1 := hb.1 _ List.mem_cons_self
        have h2 := hb.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [RevisedAtom.holds_ofAtom, RelAtom.holds_def, Term.realize_var] at h1 h2
        have h1' := (mem_nodeEval_root I φ _).mp h1
        have h2' := (mem_nodeEval_root I ψ _).mp h2
        exact ⟨h1', h2'⟩
      · have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inl u)))
          (fun s => by cases s <;> rfl) r' (sumRelInterp I (nodeEval I (.and φ ψ))) v).mp hb
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            sumRelInterp I (nodeEval I (.and φ ψ))
              (Sum.map id (fun u => Sum.inr (Sum.inl u)) s)}) =
            sumRelInterp I (nodeEval I φ) := by
          funext s; cases s <;> rfl
        have ih := compileRules_sound I φ r' hr' v (hsub ▸ hb')
        rcases r' with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact ih
      · have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inr u)))
          (fun s => by cases s <;> rfl) r' (sumRelInterp I (nodeEval I (.and φ ψ))) v).mp hb
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            sumRelInterp I (nodeEval I (.and φ ψ))
              (Sum.map id (fun u => Sum.inr (Sum.inr u)) s)}) =
            sumRelInterp I (nodeEval I ψ) := by
          funext s; cases s <;> rfl
        have ih := compileRules_sound I ψ r' hr' v (hsub ▸ hb')
        rcases r' with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact ih
  | _, .or φ ψ, r, hr, v, hb => by
      simp only [PosFOFormula.compileRules, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | rfl | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
      · have h1 := hb.1 _ List.mem_cons_self
        simp only [RevisedAtom.holds_ofAtom, RelAtom.holds_def, Term.realize_var] at h1
        exact Or.inl ((mem_nodeEval_root I φ _).mp h1)
      · have h2 := hb.1 _ List.mem_cons_self
        simp only [RevisedAtom.holds_ofAtom, RelAtom.holds_def, Term.realize_var] at h2
        exact Or.inr ((mem_nodeEval_root I ψ _).mp h2)
      · have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inl u)))
          (fun s => by cases s <;> rfl) r' (sumRelInterp I (nodeEval I (.or φ ψ))) v).mp hb
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            sumRelInterp I (nodeEval I (.or φ ψ))
              (Sum.map id (fun u => Sum.inr (Sum.inl u)) s)}) =
            sumRelInterp I (nodeEval I φ) := by
          funext s; cases s <;> rfl
        have ih := compileRules_sound I φ r' hr' v (hsub ▸ hb')
        rcases r' with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact ih
      · have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inr u)))
          (fun s => by cases s <;> rfl) r' (sumRelInterp I (nodeEval I (.or φ ψ))) v).mp hb
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            sumRelInterp I (nodeEval I (.or φ ψ))
              (Sum.map id (fun u => Sum.inr (Sum.inr u)) s)}) =
            sumRelInterp I (nodeEval I ψ) := by
          funext s; cases s <;> rfl
        have ih := compileRules_sound I ψ r' hr' v (hsub ▸ hb')
        rcases r' with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact ih
  | k, .ex φ, r, hr, v, hb => by
      simp only [PosFOFormula.compileRules, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · have h1 := hb.1 _ List.mem_cons_self
        simp only [RevisedAtom.holds_ofAtom, RelAtom.holds_def, Term.realize_var] at h1
        have h1' := (mem_nodeEval_root I φ _).mp h1
        have hv1 : v = Fin.snoc (fun i : Fin k => v i.castSucc) (v (Fin.last k)) := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro p; simp
        exact ⟨v (Fin.last k), hv1 ▸ h1'⟩
      · have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr u))
          (fun s => by cases s <;> rfl) r' (sumRelInterp I (nodeEval I (.ex φ))) v).mp hb
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            sumRelInterp I (nodeEval I (.ex φ)) (Sum.map id (fun u => Sum.inr u) s)}) =
            sumRelInterp I (nodeEval I φ) := by
          funext s; cases s <;> rfl
        have ih := compileRules_sound I φ r' hr' v (hsub ▸ hb')
        rcases r' with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact ih
  | k, .all φ, r, hr, v, hb => by
      simp only [PosFOFormula.compileRules, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · have h1 := hb.1 _ List.mem_cons_self
        simp only [RevisedAtom.holds_def] at h1
        intro y
        have hy := (mem_nodeEval_root I φ _).mp (h1 (fun _ => y))
        have harg : (fun j => Term.realize (Sum.elim v fun _ : Fin 1 => y)
            (Fin.lastCases (Term.var (L := L) (Sum.inr 0)) (fun p => Term.var (Sum.inl p))
              (Fin.cast (nodeAr_root φ) j))) ∘ Fin.cast (nodeAr_root φ).symm = Fin.snoc v y := by
          funext i
          refine Fin.lastCases (by simp) (fun p => by simp) i
        exact harg ▸ hy
      · have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr u))
          (fun s => by cases s <;> rfl) r' (sumRelInterp I (nodeEval I (.all φ))) v).mp hb
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            sumRelInterp I (nodeEval I (.all φ)) (Sum.map id (fun u => Sum.inr u) s)}) =
            sumRelInterp I (nodeEval I φ) := by
          funext s; cases s <;> rfl
        have ih := compileRules_sound I φ r' hr' v (hsub ▸ hb')
        rcases r' with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact ih

/-- Completeness of `compileRules`: any model `R` closed under all rules of `compileRules φ`
and dominating `I` on `V` contains every tuple realizing `φ` under `I` at `root φ`. -/
private theorem PosFOFormula.compileRules_complete {L : Language.{u, v}} {V : Type}
    {baseAr : V → ℕ} {M : Type w} [L.Structure M] (I : RelInterp baseAr M) :
    {k : ℕ} → (φ : PosFOFormula L baseAr k) →
    (R : RelInterp (Sum.elim baseAr (nodeAr φ)) M) →
    (∀ b, I b ⊆ R (.inl b)) →
    (∀ r ∈ φ.compileRules, ∀ v : Fin r.width → M, r.BodyHolds R v →
      (fun j => (r.head.args j).realize v) ∈ R r.head.rel) →
    ∀ x : Fin k → M, φ.Realize I x → x ∘ Fin.cast (nodeAr_root φ) ∈ R (.inr (root φ))
  | _, .top, R, _, hclosed, x, _ =>
      hclosed _ List.mem_cons_self x ⟨by simp, by simp, by simp⟩
  | _, .bot, _, _, _, _, hx => hx.elim
  | _, .lit l, R, _, hclosed, x, hx =>
      hclosed _ List.mem_cons_self x
        ⟨by simp, fun l' hl' => by rw [List.mem_singleton.mp hl']; exact hx, by simp⟩
  | _, .idb b args, R, hI, hclosed, x, hx =>
      hclosed _ List.mem_cons_self x
        ⟨fun α hα => by
          rw [List.mem_singleton.mp hα, RevisedAtom.holds_ofAtom]
          exact hI b hx,
         by simp, by simp⟩
  | _, .and φ ψ, R, hI, hclosed, x, hx => by
      let RL : RelInterp (Sum.elim baseAr (nodeAr φ)) M := fun s =>
        match s with
        | .inl b => R (.inl b)
        | .inr u => R (.inr (Sum.inr (Sum.inl u)))
      let RR : RelInterp (Sum.elim baseAr (nodeAr ψ)) M := fun s =>
        match s with
        | .inl b => R (.inl b)
        | .inr u => R (.inr (Sum.inr (Sum.inr u)))
      have hRL : ∀ r ∈ φ.compileRules, ∀ v : Fin r.width → M, r.BodyHolds RL v →
          (fun j => (r.head.args j).realize v) ∈ RL r.head.rel := by
        intro r hr v hb
        have hmap : r.mapIDB (Sum.map id (fun u => Sum.inr (Sum.inl u)))
            (fun s => by cases s <;> rfl) ∈ (PosFOFormula.and φ ψ).compileRules :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hr))
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            R (Sum.map id (fun u => Sum.inr (Sum.inl u)) s)}) = RL := by
          funext s; cases s <;> rfl
        have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inl u)))
          (fun s => by cases s <;> rfl) r R v).mpr (hsub.symm ▸ hb)
        have := hclosed _ hmap v hb'
        rcases r with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact this
      have hRR : ∀ r ∈ ψ.compileRules, ∀ v : Fin r.width → M, r.BodyHolds RR v →
          (fun j => (r.head.args j).realize v) ∈ RR r.head.rel := by
        intro r hr v hb
        have hmap : r.mapIDB (Sum.map id (fun u => Sum.inr (Sum.inr u)))
            (fun s => by cases s <;> rfl) ∈ (PosFOFormula.and φ ψ).compileRules :=
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr))
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            R (Sum.map id (fun u => Sum.inr (Sum.inr u)) s)}) = RR := by
          funext s; cases s <;> rfl
        have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inr u)))
          (fun s => by cases s <;> rfl) r R v).mpr (hsub.symm ▸ hb)
        have := hclosed _ hmap v hb'
        rcases r with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact this
      have h1 := compileRules_complete I φ RL hI hRL x hx.1
      have h2 := compileRules_complete I ψ RR hI hRR x hx.2
      exact hclosed _ List.mem_cons_self x
        ⟨fun α hα => by
          rcases List.mem_cons.mp hα with rfl | hα
          · rw [RevisedAtom.holds_ofAtom]; exact h1
          · rw [List.mem_singleton.mp hα, RevisedAtom.holds_ofAtom]; exact h2,
         by simp, by simp⟩
  | _, .or φ ψ, R, hI, hclosed, x, hx => by
      rcases hx with hx₁ | hx₂
      · let RL : RelInterp (Sum.elim baseAr (nodeAr φ)) M := fun s =>
          match s with
          | .inl b => R (.inl b)
          | .inr u => R (.inr (Sum.inr (Sum.inl u)))
        have hRL : ∀ r ∈ φ.compileRules, ∀ v : Fin r.width → M, r.BodyHolds RL v →
            (fun j => (r.head.args j).realize v) ∈ RL r.head.rel := by
          intro r hr v hb
          have hmap : r.mapIDB (Sum.map id (fun u => Sum.inr (Sum.inl u)))
              (fun s => by cases s <;> rfl) ∈ (PosFOFormula.or φ ψ).compileRules :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_map_of_mem hr)))
          have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
              R (Sum.map id (fun u => Sum.inr (Sum.inl u)) s)}) = RL := by
            funext s; cases s <;> rfl
          have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inl u)))
            (fun s => by cases s <;> rfl) r R v).mpr (hsub.symm ▸ hb)
          have := hclosed _ hmap v hb'
          rcases r with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
          cases rel <;> exact this
        have h1 := compileRules_complete I φ RL hI hRL x hx₁
        exact hclosed _ List.mem_cons_self x
          ⟨fun α hα => by
            rw [List.mem_singleton.mp hα, RevisedAtom.holds_ofAtom]; exact h1,
           by simp, by simp⟩
      · let RR : RelInterp (Sum.elim baseAr (nodeAr ψ)) M := fun s =>
          match s with
          | .inl b => R (.inl b)
          | .inr u => R (.inr (Sum.inr (Sum.inr u)))
        have hRR : ∀ r ∈ ψ.compileRules, ∀ v : Fin r.width → M, r.BodyHolds RR v →
            (fun j => (r.head.args j).realize v) ∈ RR r.head.rel := by
          intro r hr v hb
          have hmap : r.mapIDB (Sum.map id (fun u => Sum.inr (Sum.inr u)))
              (fun s => by cases s <;> rfl) ∈ (PosFOFormula.or φ ψ).compileRules :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_map_of_mem hr)))
          have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
              R (Sum.map id (fun u => Sum.inr (Sum.inr u)) s)}) = RR := by
            funext s; cases s <;> rfl
          have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr (Sum.inr u)))
            (fun s => by cases s <;> rfl) r R v).mpr (hsub.symm ▸ hb)
          have := hclosed _ hmap v hb'
          rcases r with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
          cases rel <;> exact this
        have h2 := compileRules_complete I ψ RR hI hRR x hx₂
        exact hclosed _ (List.mem_cons_of_mem _ List.mem_cons_self) x
          ⟨fun α hα => by
            rw [List.mem_singleton.mp hα, RevisedAtom.holds_ofAtom]; exact h2,
           by simp, by simp⟩
  | k, .ex φ, R, hI, hclosed, x, hx => by
      rcases hx with ⟨y, hy⟩
      let RC : RelInterp (Sum.elim baseAr (nodeAr φ)) M := fun s =>
        match s with
        | .inl b => R (.inl b)
        | .inr u => R (.inr (Sum.inr u))
      have hRC : ∀ r ∈ φ.compileRules, ∀ v : Fin r.width → M, r.BodyHolds RC v →
          (fun j => (r.head.args j).realize v) ∈ RC r.head.rel := by
        intro r hr v hb
        have hmap : r.mapIDB (Sum.map id (fun u => Sum.inr u)) (fun s => by cases s <;> rfl) ∈
            (PosFOFormula.ex φ).compileRules :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem hr)
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            R (Sum.map id (fun u => Sum.inr u) s)}) = RC := by
          funext s; cases s <;> rfl
        have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr u))
          (fun s => by cases s <;> rfl) r R v).mpr (hsub.symm ▸ hb)
        have := hclosed _ hmap v hb'
        rcases r with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact this
      have h1 := compileRules_complete I φ RC hI hRC (Fin.snoc x y) hy
      have hr := hclosed _ List.mem_cons_self (Fin.snoc x y)
        ⟨fun α hα => by
          rw [List.mem_singleton.mp hα, RevisedAtom.holds_ofAtom]; exact h1,
         by simp, by simp⟩
      have hhead : (fun i : Fin k =>
          (Term.var (L := L) i.castSucc).realize (Fin.snoc x y)) = x := by
        funext i; simp
      change (fun i : Fin k => (Term.var (L := L) i.castSucc).realize (Fin.snoc x y)) ∈
        R (.inr (root (.ex φ))) at hr
      rwa [hhead] at hr
  | k, .all φ, R, hI, hclosed, x, hx => by
      let RC : RelInterp (Sum.elim baseAr (nodeAr φ)) M := fun s =>
        match s with
        | .inl b => R (.inl b)
        | .inr u => R (.inr (Sum.inr u))
      have hRC : ∀ r ∈ φ.compileRules, ∀ v : Fin r.width → M, r.BodyHolds RC v →
          (fun j => (r.head.args j).realize v) ∈ RC r.head.rel := by
        intro r hr v hb
        have hmap : r.mapIDB (Sum.map id (fun u => Sum.inr u)) (fun s => by cases s <;> rfl) ∈
            (PosFOFormula.all φ).compileRules :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem hr)
        have hsub : (fun s => {t | t ∘ Fin.cast (by cases s <;> rfl) ∈
            R (Sum.map id (fun u => Sum.inr u) s)}) = RC := by
          funext s; cases s <;> rfl
        have hb' := (DatalogRule.bodyHolds_mapIDB (Sum.map id (fun u => Sum.inr u))
          (fun s => by cases s <;> rfl) r R v).mpr (hsub.symm ▸ hb)
        have := hclosed _ hmap v hb'
        rcases r with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact this
      exact hclosed _ List.mem_cons_self x
        ⟨fun α hα => by
          rw [List.mem_singleton.mp hα]
          intro u
          dsimp only
          have h1 := compileRules_complete I φ RC hI hRC (Fin.snoc x (u 0)) (hx (u 0))
          have harg : (fun j => Term.realize (Sum.elim x u)
              (Fin.lastCases (Term.var (L := L) (Sum.inr 0)) (fun p => Term.var (Sum.inl p))
                (Fin.cast (nodeAr_root φ) j))) =
              Fin.snoc x (u 0) ∘ Fin.cast (nodeAr_root φ) := by
            funext j
            let idx := Fin.cast (nodeAr_root φ) j
            refine Fin.lastCases (motive := fun i =>
              Term.realize (Sum.elim x u) (Fin.lastCases (Term.var (L := L) (Sum.inr 0))
                (fun p => Term.var (Sum.inl p)) i) = Fin.snoc (α := fun _ => M) x (u 0) i)
              (by simp) (fun p => by simp) idx
          exact harg.symm ▸ h1,
         by simp, by simp⟩

/-- A simultaneous positive first-order least fixed-point system over a finite IDB index type
`V`. -/
structure PosFOSystem (L : Language.{u, v}) (V : Type) [Fintype V] : Type (max u v) where
  /-- Arity of each intensional relation symbol in `V`. -/
  arity : V → ℕ
  /-- Positive first-order defining formula for each symbol in `V`. -/
  body : ∀ b : V, PosFOFormula L arity (arity b)

namespace PosFOSystem

variable {L : Language.{u, v}} {V : Type} [Fintype V]

/-- Immediate-consequence monotone operator of a `PosFOSystem`. -/
@[expose]
def step (S : PosFOSystem L V) (M : Type w) [L.Structure M] :
    RelInterp S.arity M →o RelInterp S.arity M where
  toFun I b := {x | (S.body b).Realize I x}
  monotone' _ _ hIJ b _ hx := hx.mono hIJ (S.body b)

/-- Least fixed point of a `PosFOSystem`. -/
@[expose]
def lfp (S : PosFOSystem L V) (M : Type w) [L.Structure M] : RelInterp S.arity M :=
  (S.step M).lfp

/-- Compile a `PosFOSystem` into a `DATALOG^r` formula for a target relation `b₀ : V`, preserving
least fixed-point semantics on **all** structures. -/
theorem to_datalogR (S : PosFOSystem L V) (b₀ : V) :
    ∃ F : DatalogFormula L (S.arity b₀),
      F.prog.IsDatalogR ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin (S.arity b₀) → M),
        F.Realize a ↔ a ∈ S.lfp M b₀ := by
  classical
  let _ : ∀ b : V, Fintype (PosFOFormula.Node (S.body b)) :=
    fun b => PosFOFormula.instFintypeNode (S.body b)
  let AllIDB := V ⊕ (Σ b : V, PosFOFormula.Node (S.body b))
  let allAr : AllIDB → ℕ
    | .inl b => S.arity b
    | .inr ⟨b, u⟩ => PosFOFormula.nodeAr (S.body b) u
  let e : AllIDB ≃ Fin (Fintype.card AllIDB) := Fintype.equivFin AllIDB
  let finAr : Fin (Fintype.card AllIDB) → ℕ := fun i => allAr (e.symm i)
  have he : ∀ s : AllIDB, finAr (e s) = allAr s := fun s => by simp [finAr]
  let baseRule (b : V) : DatalogRule L allAr :=
    { width := S.arity b
      head := ⟨.inl b, fun i => Term.var i⟩
      body := [RevisedAtom.ofAtom ⟨.inr ⟨b, PosFOFormula.root (S.body b)⟩,
        fun i => Term.var (Fin.cast (PosFOFormula.nodeAr_root (S.body b)) i)⟩]
      lits := []
      foGuards := [] }
  let injB (b : V) : V ⊕ PosFOFormula.Node (S.body b) → AllIDB
    | .inl c => .inl c
    | .inr u => .inr ⟨b, u⟩
  have hinjB : ∀ b s, allAr (injB b s) = Sum.elim S.arity (PosFOFormula.nodeAr (S.body b)) s :=
    fun b s => by cases s <;> rfl
  let allRules : List (DatalogRule L allAr) :=
    (Finset.univ.toList).flatMap fun b =>
      baseRule b :: (S.body b).compileRules.map (DatalogRule.mapIDB (injB b) (hinjB b))
  let P : DatalogProgram L :=
    { numIDB := Fintype.card AllIDB
      arity := finAr
      rules := allRules.map (DatalogRule.mapIDB e he) }
  have hDR : P.IsDatalogR := by
    intro r hr
    simp only [P, List.mem_map] at hr
    rcases hr with ⟨r', hr', rfl⟩
    simp only [allRules, List.mem_flatMap, List.mem_cons, List.mem_map] at hr'
    rcases hr' with ⟨b, _, rfl | ⟨r'', hr'', rfl⟩⟩
    · rfl
    · exact PosFOFormula.compileRules_onlyLit (S.body b) r'' hr''
  refine ⟨⟨P, e (.inl b₀), he (.inl b₀)⟩, hDR, fun M _ a => ?_⟩
  let lfpAll : RelInterp allAr M := fun s => {t | t ∘ Fin.cast (he s) ∈ P.lfp M (e s)}
  have hlfp_closed : ∀ r ∈ allRules, ∀ v : Fin r.width → M, r.BodyHolds lfpAll v →
      (fun j => (r.head.args j).realize v) ∈ lfpAll r.head.rel := by
    intro r hr v hb
    have hstep : P.step M (P.lfp M) = P.lfp M := (P.step M).map_lfp
    have hmem : (fun j => (r.head.args j).realize v) ∘ Fin.cast (he r.head.rel) ∈
        P.step M (P.lfp M) (e r.head.rel) := by
      refine ⟨r.mapIDB e he, List.mem_map.mpr ⟨r, hr, rfl⟩, v, ?_, rfl⟩
      rw [DatalogRule.bodyHolds_mapIDB]
      exact hb
    rw [hstep] at hmem
    exact hmem
  let canonAll : RelInterp allAr M
    | .inl b => S.lfp M b
    | .inr ⟨b, u⟩ => PosFOFormula.nodeEval (S.lfp M) (S.body b) u
  let canonFin : RelInterp finAr M := fun i => canonAll (e.symm i)
  have hle_canon : P.lfp M ≤ canonFin := by
    apply (P.step M).lfp_le
    intro i t ht
    rcases ht with ⟨r, hr, v, hb, hhead⟩
    simp only [P, List.mem_map] at hr
    rcases hr with ⟨r', hr', rfl⟩
    have hcanon_pull : (fun s => {x | x ∘ Fin.cast (he s) ∈ canonFin (e s)}) = canonAll := by
      funext s; ext x
      exact mem_relInterp_cast canonAll (e.symm_apply_apply s) x (he s)
    have hb1 := (DatalogRule.bodyHolds_mapIDB e he r' canonFin v).mp hb
    rw [hcanon_pull] at hb1
    have hhead_canon : (fun j => (r'.head.args j).realize v) ∈ canonAll r'.head.rel := by
      simp only [allRules, List.mem_flatMap, List.mem_cons, List.mem_map] at hr'
      rcases hr' with ⟨b, _, rfl | ⟨r'', hr'', rfl⟩⟩
      · have h1 := (RevisedAtom.holds_ofAtom
          ⟨.inr ⟨b, PosFOFormula.root (S.body b)⟩,
            fun i => Term.var (Fin.cast (PosFOFormula.nodeAr_root (S.body b)) i)⟩
          canonAll v).mp (hb1.1 _ List.mem_cons_self)
        have h1' := (PosFOFormula.mem_nodeEval_root (S.lfp M) (S.body b) _).mp h1
        have hfix : S.step M (S.lfp M) = S.lfp M := (S.step M).map_lfp
        change (fun j => v j) ∈ S.lfp M b
        rw [← hfix]
        exact h1'
      · have hb2 := (DatalogRule.bodyHolds_mapIDB (injB b) (hinjB b) r'' canonAll v).mp hb1
        have hpull : (fun s => {x | x ∘ Fin.cast (hinjB b s) ∈ canonAll (injB b s)}) =
            sumRelInterp (S.lfp M) (PosFOFormula.nodeEval (S.lfp M) (S.body b)) := by
          funext s; cases s <;> rfl
        rw [hpull] at hb2
        have hsound := PosFOFormula.compileRules_sound (S.lfp M) (S.body b) r'' hr'' v hb2
        rcases r'' with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
        cases rel <;> exact hsound
    have hi : e r'.head.rel = i := congrArg Sigma.fst hhead
    subst hi
    have ht' : t = (fun j => ((r'.head.mapIDB e he).args j).realize v) :=
      (eq_of_heq (Sigma.ext_iff.mp hhead).2).symm
    rw [ht']
    exact (mem_relInterp_cast canonAll (e.symm_apply_apply r'.head.rel) _
      (he r'.head.rel)).mpr hhead_canon
  have hge_lfp : S.lfp M ≤ fun b => lfpAll (.inl b) := by
    apply (S.step M).lfp_le
    intro b x hx
    let Rb : RelInterp (Sum.elim S.arity (PosFOFormula.nodeAr (S.body b))) M := fun s =>
      match s with
      | .inl c => lfpAll (.inl c)
      | .inr u => lfpAll (.inr ⟨b, u⟩)
    have hRb : ∀ r ∈ (S.body b).compileRules, ∀ v : Fin r.width → M, r.BodyHolds Rb v →
        (fun j => (r.head.args j).realize v) ∈ Rb r.head.rel := by
      intro r hr v hb
      have hmem : r.mapIDB (injB b) (hinjB b) ∈ allRules := by
        simp only [allRules, List.mem_flatMap, List.mem_cons, List.mem_map]
        exact ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), Or.inr ⟨r, hr, rfl⟩⟩
      have hsub : (fun s => {t | t ∘ Fin.cast (hinjB b s) ∈ lfpAll (injB b s)}) = Rb := by
        funext s; cases s <;> rfl
      have hb' := (DatalogRule.bodyHolds_mapIDB (injB b) (hinjB b) r lfpAll v).mpr
        (hsub.symm ▸ hb)
      have := hlfp_closed _ hmem v hb'
      rcases r with ⟨w, ⟨rel, args⟩, body, lits, guards⟩
      cases rel <;> exact this
    have hroot := PosFOFormula.compileRules_complete (fun c => lfpAll (.inl c)) (S.body b) Rb
      (fun _ _ h => h) hRb x hx
    have hbase : baseRule b ∈ allRules := by
      simp only [allRules, List.mem_flatMap, List.mem_cons]
      exact ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), Or.inl rfl⟩
    exact hlfp_closed _ hbase x
      ⟨fun α hα => by
        rw [List.mem_singleton.mp hα, RevisedAtom.holds_ofAtom]
        exact hroot,
       by simp [baseRule], by simp [baseRule]⟩
  constructor
  · intro ha
    have hc := hle_canon (e (.inl b₀)) ha
    exact (mem_relInterp_cast canonAll (e.symm_apply_apply (.inl b₀)) a (he (.inl b₀))).mp hc
  · intro ha
    exact hge_lfp b₀ ha

end PosFOSystem

end Papers.arxiv_2209_04837
