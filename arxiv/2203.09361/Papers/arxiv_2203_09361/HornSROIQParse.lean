module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQDef
public import Papers.arxiv_2203_09361.HornALCHOIQComplete
public import Papers.arxiv_2203_09361.HornALCHOIQCompleteAPI
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith


/-!
# Syntactic Parsing, Non-Simple Roles, and Regularity Compression for Horn-SROIQ

This module provides:
1. Exact syntactic parsing `parseHornSROIQTBox : TBox → Option HornSROIQTBox` inverting
   `HornSROIQTBox.toTBox`.
2. Computable non-simple role closure `nonSimpleRolesB` matching `HornSROIQTBox.IsNonSimple`.
3. Rank compression `isRegular_iff_exists_vals` characterizing `HornSROIQTBox.IsRegular` via
   bounded rank/direction assignments on `T.evenRoles`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Exact Syntactic Parser for `HornSROIQTBox.toTBox` -/

/-- Parse a `FOFormula.bigAnd` of concept atoms `C(x₀)` into the list of concept identifiers. -/
@[expose]
def parseBigAndConcepts : FOFormula → Option (List ℕ)
  | .top => some []
  | .and (.atom ⟨⟨c, 1⟩, [.var 0]⟩) rest =>
      (parseBigAndConcepts rest).map (c :: ·)
  | _ => none

theorem parseBigAndConcepts_bigAnd (lhs : List ℕ) :
    parseBigAndConcepts (.bigAnd (lhs.map fun c => .atom ⟨conceptPred c, [.var 0]⟩)) =
      some lhs := by
  induction lhs with
  | nil => rfl
  | cons c tl ih =>
    simp only [List.map_cons, FOFormula.bigAnd_def, List.foldr_cons, conceptPred_def,
      parseBigAndConcepts]
    rw [show List.foldr FOFormula.and FOFormula.top
      (tl.map fun c => FOFormula.atom ⟨⟨c, 1⟩, [.var 0]⟩) =
      FOFormula.bigAnd (tl.map fun c => FOFormula.atom ⟨conceptPred c, [.var 0]⟩) from rfl, ih]
    rfl

theorem parseBigAndConcepts_eq_some {φ : FOFormula} {lhs : List ℕ}
    (h : parseBigAndConcepts φ = some lhs) :
    φ = .bigAnd (lhs.map fun c => .atom ⟨conceptPred c, [.var 0]⟩) := by
  induction φ generalizing lhs with
  | top =>
    simp only [parseBigAndConcepts, Option.some.injEq] at h; subst h; rfl
  | and a b _ ihb =>
    cases a with
    | atom at_ =>
      rcases at_ with ⟨⟨c, ar⟩, args⟩
      cases ar with
      | zero => simp [parseBigAndConcepts] at h
      | succ ar' =>
        cases ar' with
        | succ _ => simp [parseBigAndConcepts] at h
        | zero =>
          cases args with
          | nil => simp [parseBigAndConcepts] at h
          | cons t1 tl =>
            cases tl with
            | cons _ _ => simp [parseBigAndConcepts] at h
            | nil =>
              cases t1 with
              | const _ => simp [parseBigAndConcepts] at h
              | var v =>
                cases v with
                | succ _ => simp [parseBigAndConcepts] at h
                | zero =>
                  change (parseBigAndConcepts b).map (c :: ·) = some lhs at h
                  rw [Option.map_eq_some_iff] at h
                  obtain ⟨rest, hrest, rfl⟩ := h
                  rw [ihb hrest]; rfl
    | _ => simp [parseBigAndConcepts] at h
  | _ => simp [parseBigAndConcepts] at h

/-- Tagged parsed item from a `HornSROIQTBox.toTBox` sentence. -/
inductive ParsedSROIQItem where
  | ax (a : HornALCHOIQAxiom)
  | inv (r : ℕ)
  | chain (c : ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Parse a single first-order sentence from `HornSROIQTBox.toTBox`. -/
@[expose]
def parseSROIQFormula : FOFormula → Option ParsedSROIQItem
  | .atom ⟨⟨c, 1⟩, [.const a]⟩ => some (.ax (.nomL a c))
  | .all 0 (.or (.not (.atom ⟨⟨c, 1⟩, [.var 0]⟩))
      (.ex 1 (.and (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩) (.atom ⟨⟨d, 1⟩, [.var 1]⟩)))) =>
      some (.ax (.exR c r d))
  | .all 0 (.or (.not (.atom ⟨⟨c, 1⟩, [.var 0]⟩)) (.eq (.var 0) (.const a))) =>
      some (.ax (.nomR c a))
  | .all 0 (.or (.not body) (.atom ⟨⟨d, 1⟩, [.var 0]⟩)) =>
      (parseBigAndConcepts body).map fun lhs => .ax (.conj lhs (some d))
  | .all 0 (.or (.not body) .bot) =>
      (parseBigAndConcepts body).map fun lhs => .ax (.conj lhs none)
  | .all 0 (.all 1 (.or (.not (.and (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩)
      (.atom ⟨⟨c, 1⟩, [.var 1]⟩))) (.atom ⟨⟨d, 1⟩, [.var 0]⟩))) =>
      some (.ax (.exL r c d))
  | .all 0 (.all 1 (.or (.not (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩))
      (.atom ⟨⟨s, 2⟩, [.var 0, .var 1]⟩))) =>
      some (.ax (.roleSub r s))
  | .all 0 (.all 1 (.or (.not (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩))
      (.atom ⟨⟨s, 2⟩, [.var 1, .var 0]⟩))) =>
      if s == invRole r then some (.inv r) else none
  | .all 0 (.all 1 (.all 2 (.or (.not (.and (.atom ⟨⟨c, 1⟩, [.var 0]⟩)
      (.and (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩)
        (.and (.atom ⟨⟨d, 1⟩, [.var 1]⟩)
          (.and (.atom ⟨⟨r', 2⟩, [.var 0, .var 2]⟩)
            (.atom ⟨⟨d', 1⟩, [.var 2]⟩)))))) (.eq (.var 1) (.var 2))))) =>
      if r' == r && d' == d then some (.ax (.func c r d)) else none
  | .all 0 (.all 1 (.all 2 (.or (.not (.and (.atom ⟨⟨r₁, 2⟩, [.var 0, .var 1]⟩)
      (.atom ⟨⟨r₂, 2⟩, [.var 1, .var 2]⟩))) (.atom ⟨⟨s, 2⟩, [.var 0, .var 2]⟩)))) =>
      some (.chain (r₁, r₂, s))
  | _ => none

theorem parseSROIQFormula_ax (a : HornALCHOIQAxiom) :
    parseSROIQFormula a.toFO = some (.ax a) := by
  cases a with
  | conj lhs rhs =>
    cases rhs with
    | none =>
      simp only [HornALCHOIQAxiom.toFO_eq2, FOFormula.imp_def, parseSROIQFormula,
        parseBigAndConcepts_bigAnd, Option.map_some]
    | some d =>
      rcases lhs with _ | ⟨c, _ | ⟨c2, tl⟩⟩
      · simp [HornALCHOIQAxiom.toFO_eq1, FOFormula.imp_def, FOFormula.bigAnd_def, conceptPred_def,
          parseSROIQFormula, parseBigAndConcepts]
      · simp [HornALCHOIQAxiom.toFO_eq1, FOFormula.imp_def, FOFormula.bigAnd_def, conceptPred_def,
          parseSROIQFormula, parseBigAndConcepts]
      · have htl := parseBigAndConcepts_bigAnd tl
        simp only [FOFormula.bigAnd_def, conceptPred_def] at htl
        simp [HornALCHOIQAxiom.toFO_eq1, FOFormula.imp_def, FOFormula.bigAnd_def, conceptPred_def,
          parseSROIQFormula, parseBigAndConcepts, htl]
  | exR c r d => simp [HornALCHOIQAxiom.toFO_eq3, FOFormula.imp_def, conceptPred_def, rolePred_def,
    parseSROIQFormula]
  | exL r c d => simp [HornALCHOIQAxiom.toFO_eq4, FOFormula.imp_def, conceptPred_def, rolePred_def,
    parseSROIQFormula]
  | func c r d =>
    simp [HornALCHOIQAxiom.toFO_eq5, FOFormula.imp_def, conceptPred_def,
      rolePred_def, parseSROIQFormula]
  | nomR c a => simp [HornALCHOIQAxiom.toFO_eq6,
    FOFormula.imp_def, conceptPred_def, parseSROIQFormula]
  | roleSub r s => simp [HornALCHOIQAxiom.toFO_eq7,
    FOFormula.imp_def, rolePred_def, parseSROIQFormula]
  | nomL a c => simp [HornALCHOIQAxiom.toFO_eq8, conceptPred_def, parseSROIQFormula]

theorem parseSROIQFormula_inv (r : ℕ) :
    parseSROIQFormula (invRoleFO r) = some (.inv r) := by
  simp [invRoleFO_def, FOFormula.imp_def, rolePred_def, parseSROIQFormula]

theorem parseSROIQFormula_chain (r₁ r₂ s : ℕ) :
    parseSROIQFormula (roleChainFO r₁ r₂ s) = some (.chain (r₁, r₂, s)) := by
  simp [roleChainFO_def, FOFormula.imp_def, rolePred_def, parseSROIQFormula]

/-- Convert a `ParsedSROIQItem` back to its canonical `FOFormula`. -/
@[expose]
def ParsedSROIQItem.toFO : ParsedSROIQItem → FOFormula
  | .ax a => a.toFO
  | .inv r => invRoleFO r
  | .chain c => roleChainFO c.1 c.2.1 c.2.2

theorem parseSROIQFormula_eq_some {φ : FOFormula} {it : ParsedSROIQItem}
    (h : parseSROIQFormula φ = some it) : φ = it.toFO := by
  unfold parseSROIQFormula at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨lhs, hlhs, rfl⟩ := h
    rw [parseBigAndConcepts_eq_some hlhs]; rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨lhs, hlhs, rfl⟩ := h
    rw [parseBigAndConcepts_eq_some hlhs]; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [beq_iff_eq] at h
    split_ifs at h with hs
    simp only [Option.some.injEq] at h; subst h; subst hs; rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    split_ifs at h with hrd
    simp only [Option.some.injEq] at h; subst h; rcases hrd with ⟨rfl, rfl⟩; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

/-- Concepts mentioned in a `HornALCHOIQAxiom`. -/
@[expose]
def HornALCHOIQAxiom.concepts : HornALCHOIQAxiom → List ℕ
  | .conj lhs (some d) => d :: lhs
  | .conj lhs none => lhs
  | .exR c _ d => [c, d]
  | .exL _ c d => [c, d]
  | .func c _ d => [c, d]
  | .nomR c _ => [c]
  | .roleSub _ _ => []
  | .nomL _ c => [c]

/-- Individuals mentioned in a `HornALCHOIQAxiom`. -/
@[expose]
def HornALCHOIQAxiom.inds : HornALCHOIQAxiom → List ℕ
  | .nomR _ a => [a]
  | .nomL a _ => [a]
  | _ => []

/-- Deduplicate a list preserving first occurrence. -/
@[expose]
def dedupList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

theorem mem_dedupList {α : Type*} [DecidableEq α] {xs : List α} {x : α} :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    split_ifs with hy
    · rw [ih, List.mem_cons]; exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hy) id⟩
    · simp [ih]

theorem nodup_dedupList {α : Type*} [DecidableEq α] (xs : List α) : (dedupList xs).Nodup := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    split_ifs with hy
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => hy (mem_dedupList.mp h), ih⟩

/-- Split a parsed item list into contiguous `(axioms, roles, chains)` segments. -/
@[expose]
def splitSROIQItems (phase : ℕ) :
    List ParsedSROIQItem → Option (List HornALCHOIQAxiom × List ℕ × List (ℕ × ℕ × ℕ))
  | [] => some ([], [], [])
  | .ax a :: rest =>
      if phase = 0 then (splitSROIQItems 0 rest).map fun t => (a :: t.1, t.2.1, t.2.2)
      else none
  | .inv r :: rest =>
      if phase ≤ 1 then (splitSROIQItems 1 rest).map fun t => (t.1, r :: t.2.1, t.2.2)
      else none
  | .chain c :: rest =>
      (splitSROIQItems 2 rest).map fun t => (t.1, t.2.1, c :: t.2.2)

private theorem splitSROIQItems_chains (cs : List (ℕ × ℕ × ℕ)) (p : ℕ) :
    splitSROIQItems p (cs.map ParsedSROIQItem.chain) = some ([], [], cs) := by
  induction cs generalizing p with
  | nil => rfl
  | cons c tl ih => simp [splitSROIQItems, ih 2]

private theorem splitSROIQItems_roles_chains (rs : List ℕ) (cs : List (ℕ × ℕ × ℕ))
    {p : ℕ} (hp : p ≤ 1) :
    splitSROIQItems p (rs.map ParsedSROIQItem.inv ++ cs.map ParsedSROIQItem.chain) =
      some ([], rs, cs) := by
  induction rs generalizing p with
  | nil => simp [splitSROIQItems_chains]
  | cons r tl ih =>
    simp only [List.map_cons, List.cons_append, splitSROIQItems, hp, ↓reduceIte, ih le_rfl,
      Option.map_some]

private theorem splitSROIQItems_all (axs : List HornALCHOIQAxiom) (rs : List ℕ)
    (cs : List (ℕ × ℕ × ℕ)) :
    splitSROIQItems 0 (axs.map ParsedSROIQItem.ax ++ rs.map ParsedSROIQItem.inv ++
      cs.map ParsedSROIQItem.chain) = some (axs, rs, cs) := by
  induction axs with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    exact splitSROIQItems_roles_chains rs cs (by omega)
  | cons a tl ih =>
    simp only [List.map_cons, List.cons_append, splitSROIQItems, ↓reduceIte, ih, Option.map_some]

private theorem splitSROIQItems_sound {p : ℕ} {items : List ParsedSROIQItem}
    {axs : List HornALCHOIQAxiom} {rs : List ℕ} {cs : List (ℕ × ℕ × ℕ)}
    (h : splitSROIQItems p items = some (axs, rs, cs)) :
    items = axs.map .ax ++ rs.map .inv ++ cs.map .chain := by
  induction items generalizing p axs rs cs with
  | nil =>
    simp only [splitSROIQItems, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | cons it rest ih =>
    cases it with
    | ax a =>
      simp only [splitSROIQItems] at h
      split_ifs at h with hp
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨axs', rs', cs'⟩, hrec, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      rw [ih hrec]; rfl
    | inv r =>
      simp only [splitSROIQItems] at h
      split_ifs at h with hp
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨axs', rs', cs'⟩, hrec, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have haxs : axs' = [] := by
        cases rest with
        | nil =>
          simp only [splitSROIQItems, Option.some.injEq, Prod.mk.injEq] at hrec
          exact hrec.1.symm
        | cons it' _ =>
          cases it' with
          | ax _ => simp [splitSROIQItems] at hrec
          | inv _ =>
            have := ih hrec
            cases axs' with
            | nil => rfl
            | cons _ _ => simp at this
          | chain _ =>
            have := ih hrec
            cases axs' with
            | nil => rfl
            | cons _ _ => simp at this
      subst haxs
      rw [ih hrec]; rfl
    | chain c =>
      simp only [splitSROIQItems, Option.map_eq_some_iff] at h
      obtain ⟨⟨axs', rs', cs'⟩, hrec, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hrec_eq := ih hrec
      have hnil : axs' = [] ∧ rs' = [] := by
        cases rest with
        | nil =>
          simp only [splitSROIQItems, Option.some.injEq, Prod.mk.injEq] at hrec
          exact ⟨hrec.1.symm, hrec.2.1.symm⟩
        | cons it' _ =>
          cases it' with
          | ax _ => simp [splitSROIQItems] at hrec
          | inv _ => simp [splitSROIQItems] at hrec
          | chain _ =>
            cases axs' with
            | cons _ _ => simp at hrec_eq
            | nil =>
              cases rs' with
              | cons _ _ => simp at hrec_eq
              | nil => exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hnil
      rw [hrec_eq]; rfl

/-- Exact inverse parser recovering a canonical `HornSROIQTBox` from `T.toTBox`. -/
@[expose]
def parseHornSROIQTBox (tb : TBox) : Option HornSROIQTBox := do
  let items ← tb.mapM parseSROIQFormula
  let (axs, rs, cs) ← splitSROIQItems 0 items
  let concepts := dedupList (axs.flatMap HornALCHOIQAxiom.concepts)
  let inds := dedupList (axs.flatMap HornALCHOIQAxiom.inds)
  some ⟨⟨concepts, rs, inds, axs⟩, cs⟩

theorem parseHornSROIQTBox_toTBox {tb : TBox} {T : HornSROIQTBox}
    (h : parseHornSROIQTBox tb = some T) : T.toTBox = tb := by
  unfold parseHornSROIQTBox at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨items, hmap, ⟨axs, rs, cs⟩, hsplit, rfl⟩ := h
  have hitems := splitSROIQItems_sound hsplit
  have htb : tb = items.map ParsedSROIQItem.toFO := by
    clear hitems hsplit
    induction tb generalizing items with
    | nil => simp only [List.mapM_nil, pure, Option.some.injEq] at hmap; subst hmap; rfl
    | cons φ tl ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmap
      obtain ⟨it, hit, rest, hrest, rfl⟩ := hmap
      rw [parseSROIQFormula_eq_some hit, ih rest hrest]; rfl
  rw [htb, hitems]
  simp only [HornSROIQTBox.toTBox_def, HornALCHOIQTBox.toTBox_def, List.map_append, List.map_map]
  rfl

private theorem isNonSimple_of_eq {T₁ T₂ : HornSROIQTBox}
    (hax : T₁.base.axioms = T₂.base.axioms) (hch : T₁.roleChains = T₂.roleChains) {r : ℕ}
    (h : T₁.IsNonSimple r) : T₂.IsNonSimple r := by
  induction h with
  | chain hc => exact HornSROIQTBox.IsNonSimple.chain (hch ▸ hc)
  | inv _ ih => exact HornSROIQTBox.IsNonSimple.inv ih
  | sub _ hsub ih => exact HornSROIQTBox.IsNonSimple.sub ih (hax ▸ hsub)

theorem parseHornSROIQTBox_of_wellFormed {T : HornSROIQTBox} (hwf : T.WellFormed) :
    ∃ T₀ : HornSROIQTBox,
      parseHornSROIQTBox T.toTBox = some T₀ ∧
      T₀.WellFormed ∧
      T₀.toTBox = T.toTBox ∧
      T₀.base.axioms = T.base.axioms ∧
      T₀.base.roles = T.base.roles ∧
      T₀.roleChains = T.roleChains := by
  have hmap : T.toTBox.mapM parseSROIQFormula =
      some (T.base.axioms.map .ax ++ T.base.roles.map .inv ++ T.roleChains.map .chain) := by
    have h1 : ∀ (axs : List HornALCHOIQAxiom),
        (axs.map HornALCHOIQAxiom.toFO).mapM parseSROIQFormula = some (axs.map .ax) := by
      intro axs; induction axs with
      | nil => rfl
      | cons a tl ih => simp [parseSROIQFormula_ax, ih]
    have h2 : ∀ (rs : List ℕ),
        (rs.map invRoleFO).mapM parseSROIQFormula = some (rs.map .inv) := by
      intro rs; induction rs with
      | nil => rfl
      | cons r tl ih => simp [parseSROIQFormula_inv, ih]
    have h3 : ∀ (cs : List (ℕ × ℕ × ℕ)),
        (cs.map fun c => roleChainFO c.1 c.2.1 c.2.2).mapM parseSROIQFormula =
          some (cs.map .chain) := by
      intro cs; induction cs with
      | nil => rfl
      | cons c tl ih => simp [parseSROIQFormula_chain, ih]
    have hm_app : ∀ (l₁ l₂ : List FOFormula) (o₁ o₂ : List ParsedSROIQItem),
        l₁.mapM parseSROIQFormula = some o₁ → l₂.mapM parseSROIQFormula = some o₂ →
        (l₁ ++ l₂).mapM parseSROIQFormula = some (o₁ ++ o₂) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ o₁ o₂ h1 h2
        simp only [List.mapM_nil, pure, Option.some.injEq] at h1; subst h1; simpa using h2
      | cons φ tl ih =>
        intro l₂ o₁ o₂ h1 h2
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
        obtain ⟨it, hit, rest, hrest, rfl⟩ := h1
        simp only [List.cons_append, List.mapM_cons, bind, hit, Option.bind_some,
          ih l₂ rest o₂ hrest h2, pure]
    dsimp only [HornSROIQTBox.toTBox_def, HornALCHOIQTBox.toTBox_def]
    exact hm_app _ _ _ _ (hm_app _ _ _ _ (h1 _) (h2 _)) (h3 _)
  let T₀ : HornSROIQTBox :=
    ⟨⟨dedupList (T.base.axioms.flatMap HornALCHOIQAxiom.concepts),
      T.base.roles,
      dedupList (T.base.axioms.flatMap HornALCHOIQAxiom.inds),
      T.base.axioms⟩,
     T.roleChains⟩
  refine ⟨T₀, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · unfold parseHornSROIQTBox
    simp only [bind, Option.bind, hmap, splitSROIQItems_all, T₀]
  · obtain ⟨⟨_, hnr, hinv, hax⟩, hch, hreg, hfunc⟩ := hwf
    refine ⟨⟨nodup_dedupList _, hnr, hinv, fun ax hmem => ?_⟩, hch, hreg,
      fun c r d hmem hns => hfunc c r d hmem (isNonSimple_of_eq (T₁ := T₀) (T₂ := T) rfl rfl hns)⟩
    have hax' := hax ax hmem
    cases ax with
    | conj lhs rhs =>
      cases rhs with
      | none =>
        intro c hc
        exact mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.conj lhs none, hmem, hc⟩)
      | some d =>
        exact ⟨fun c hc => mem_dedupList.mpr (List.mem_flatMap.mpr
            ⟨.conj lhs (some d), hmem, List.mem_cons_of_mem _ hc⟩),
          mem_dedupList.mpr (List.mem_flatMap.mpr
            ⟨.conj lhs (some d), hmem, List.mem_cons_self⟩)⟩
    | exR c r d =>
      exact ⟨mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.exR c r d, hmem,
        by simp [HornALCHOIQAxiom.concepts]⟩),
        hax'.2.1,
        mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.exR c r d, hmem,
          by simp [HornALCHOIQAxiom.concepts]⟩)⟩
    | exL r c d =>
      exact ⟨hax'.1,
        mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.exL r c d, hmem,
          by simp [HornALCHOIQAxiom.concepts]⟩),
        mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.exL r c d, hmem,
          by simp [HornALCHOIQAxiom.concepts]⟩)⟩
    | func c r d =>
      exact ⟨mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.func c r d, hmem,
        by simp [HornALCHOIQAxiom.concepts]⟩),
        hax'.2.1,
        mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.func c r d, hmem,
          by simp [HornALCHOIQAxiom.concepts]⟩)⟩
    | nomR c a =>
      exact ⟨mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.nomR c a, hmem,
        by simp [HornALCHOIQAxiom.concepts]⟩),
        mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.nomR c a, hmem, by simp [HornALCHOIQAxiom.inds]⟩)⟩
    | roleSub r s => exact hax'
    | nomL a c =>
      exact ⟨mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.nomL a c, hmem,
        by simp [HornALCHOIQAxiom.inds]⟩),
        mem_dedupList.mpr (List.mem_flatMap.mpr ⟨.nomL a c, hmem,
          by simp [HornALCHOIQAxiom.concepts]⟩)⟩

/-! ### Computable Non-Simple Roles and Regularity Rank Compression -/

/-- One fixpoint step for computing non-simple roles of `T`. -/
@[expose]
def nonSimpleStep (T : HornSROIQTBox) (cur : List ℕ) : List ℕ :=
  T.base.roles.filter fun s =>
    cur.contains s ||
    cur.contains (invRole s) ||
    T.roleChains.any (fun c => c.2.2 == s) ||
    T.base.axioms.any (fun ax => match ax with
      | .roleSub r s' => s' == s && cur.contains r
      | _ => false)

/-- Computable list of all non-simple roles of `T`. -/
@[expose]
def nonSimpleRolesB (T : HornSROIQTBox) : List ℕ :=
  (nonSimpleStep T)^[T.base.roles.length + 1] []

private theorem nonSimpleStep_mono (T : HornSROIQTBox) {l₁ l₂ : List ℕ}
    (h : ∀ x ∈ l₁, x ∈ l₂) {x : ℕ} (hx : x ∈ nonSimpleStep T l₁) :
    x ∈ nonSimpleStep T l₂ := by
  simp only [nonSimpleStep, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with ((h1 | h2) | ⟨c, hc, rfl⟩) | ⟨ax, hax, hm⟩
  · exact Or.inl (Or.inl (Or.inl (h _ h1)))
  · exact Or.inl (Or.inl (Or.inr (h _ h2)))
  · exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
  · right; refine ⟨ax, hax, ?_⟩
    cases ax with
    | roleSub r s' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hm ⊢
      exact ⟨hm.1, h _ hm.2⟩
    | _ => simp at hm

private theorem nonSimpleStep_subset_roles (T : HornSROIQTBox) (l : List ℕ) {x : ℕ}
    (hx : x ∈ nonSimpleStep T l) : x ∈ T.base.roles :=
  (List.mem_filter.mp hx).1

private theorem nonSimpleStep_sound (T : HornSROIQTBox) {l : List ℕ}
    (hl : ∀ x ∈ l, T.IsNonSimple x) {x : ℕ} (hx : x ∈ nonSimpleStep T l) :
    T.IsNonSimple x := by
  simp only [nonSimpleStep, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at hx
  rcases hx.2 with ((h1 | h2) | ⟨c, hc, rfl⟩) | ⟨ax, hax, hm⟩
  · exact hl _ h1
  · simpa [invRole_invRole] using HornSROIQTBox.IsNonSimple.inv (hl _ h2)
  · exact HornSROIQTBox.IsNonSimple.chain hc
  · cases ax with
    | roleSub r s' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hm
      obtain ⟨rfl, hmem⟩ := hm
      exact HornSROIQTBox.IsNonSimple.sub (hl _ hmem) hax
    | _ => simp at hm

private theorem nonSimpleStep_iter_fixed (T : HornSROIQTBox) :
    ∀ x ∈ nonSimpleStep T (nonSimpleRolesB T), x ∈ nonSimpleRolesB T := by
  let f (n : ℕ) : Finset ℕ := ((nonSimpleStep T)^[n] []).toFinset
  have hmono : ∀ n, f n ⊆ f (n + 1) := by
    intro n
    induction n with
    | zero => intro x hx; simp [f] at hx
    | succ n ih =>
      intro x hx
      simp only [f, List.mem_toFinset] at hx ⊢
      rw [Function.iterate_succ_apply'] at hx ⊢
      exact nonSimpleStep_mono T
        (fun y hy => List.mem_toFinset.mp (ih (List.mem_toFinset.mpr hy))) hx
  have hsubR : ∀ n, f n ⊆ T.base.roles.toFinset := by
    intro n x hx
    cases n with
    | zero => simp [f] at hx
    | succ n =>
      simp only [f, List.mem_toFinset] at hx ⊢
      rw [Function.iterate_succ_apply'] at hx
      exact nonSimpleStep_subset_roles T _ hx
  have hfix : ∃ k ≤ T.base.roles.length, f (k + 1) = f k := by
    by_contra hno
    push Not at hno
    have hcard : ∀ n ≤ T.base.roles.length + 1, n ≤ (f n).card := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        have hlt : (f n).card < (f (n + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hmono n, fun heq => hno n (by omega) heq.symm⟩)
        have := ih (by omega); omega
    have h1 := hcard (T.base.roles.length + 1) le_rfl
    have h2 := Finset.card_le_card (hsubR (T.base.roles.length + 1))
    have h3 : T.base.roles.toFinset.card ≤ T.base.roles.length := List.toFinset_card_le _
    omega
  obtain ⟨k, hk, heq⟩ := hfix
  have hconst : ∀ m, k ≤ m → f m = f k := by
    intro m hm
    induction m with
    | zero => rw [show k = 0 by omega]
    | succ m ih =>
      by_cases hkm : k ≤ m
      · have hm_eq := ih hkm
        apply Finset.Subset.antisymm _ (hm_eq ▸ hmono m)
        intro x hx
        simp only [f, List.mem_toFinset] at hx ⊢
        rw [Function.iterate_succ_apply'] at hx
        have hstep := nonSimpleStep_mono T (fun y hy => by
          have hy' : y ∈ f m := List.mem_toFinset.mpr hy
          rw [hm_eq] at hy'
          exact List.mem_toFinset.mp hy') hx
        have hx1 : x ∈ f (k + 1) := by
          simp only [f, List.mem_toFinset]; rw [Function.iterate_succ_apply']; exact hstep
        rw [heq] at hx1
        exact List.mem_toFinset.mp hx1
      · have : m + 1 = k := by omega
        rw [this]
  intro x hx
  have hx1 : x ∈ f (T.base.roles.length + 2) := by
    simp only [f, List.mem_toFinset]; rw [Function.iterate_succ_apply']; exact hx
  have h1 := hconst (T.base.roles.length + 2) (by omega)
  have h2 := hconst (T.base.roles.length + 1) (by omega)
  rw [h1, ← h2] at hx1
  exact List.mem_toFinset.mp hx1

theorem mem_nonSimpleRolesB_iff {T : HornSROIQTBox}
    (hinv : ∀ r ∈ T.base.roles, invRole r ∈ T.base.roles)
    (hsub : ∀ r s, .roleSub r s ∈ T.base.axioms → r ∈ T.base.roles ∧ s ∈ T.base.roles)
    (hch : ∀ c ∈ T.roleChains, c.1 ∈ T.base.roles ∧ c.2.1 ∈ T.base.roles ∧ c.2.2 ∈ T.base.roles)
    (r : ℕ) :
    r ∈ nonSimpleRolesB T ↔ T.IsNonSimple r := by
  constructor
  · intro hr
    have hall : ∀ n, ∀ x ∈ (nonSimpleStep T)^[n] [], T.IsNonSimple x := by
      intro n
      induction n with
      | zero => intro x hx; cases hx
      | succ n ih =>
        intro x hx; rw [Function.iterate_succ_apply'] at hx
        exact nonSimpleStep_sound T ih hx
    exact hall _ r hr
  · intro hns
    induction hns with
    | chain hc =>
      apply nonSimpleStep_iter_fixed T
      simp only [nonSimpleStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact ⟨(hch _ hc).2.2, Or.inl (Or.inr ⟨_, hc, rfl⟩)⟩
    | @inv s _ ih =>
      apply nonSimpleStep_iter_fixed T
      have hsR : s ∈ T.base.roles := by
        have hsub0 : ∀ n, ∀ x ∈ (nonSimpleStep T)^[n] [], x ∈ T.base.roles := by
          intro n x hx
          cases n with
          | zero => cases hx
          | succ n =>
            rw [Function.iterate_succ_apply'] at hx
            exact nonSimpleStep_subset_roles T _ hx
        exact hsub0 _ s ih
      simp only [nonSimpleStep, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
        invRole_invRole]
      exact ⟨hinv s hsR, Or.inl (Or.inl (Or.inr ih))⟩
    | @sub s t _ hax ih =>
      apply nonSimpleStep_iter_fixed T
      simp only [nonSimpleStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true]
      refine ⟨(hsub s t hax).2, Or.inr ⟨.roleSub s t, hax, ?_⟩⟩
      simp [ih]

/-- Check whether `(rank, dir)` witnesses `T.IsRegular` (assuming `rank`/`dir` already satisfy the
involution laws). -/
@[expose]
def checkRankDir (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) : Bool :=
  T.base.axioms.all (fun ax => match ax with
    | .roleSub r s =>
        decide (rank r ≤ rank s) && (decide (rank r ≠ rank s) || (r == s) || (r == invRole s))
    | _ => true) &&
  T.roleChains.all (fun c =>
    let r₁ := c.1; let r₂ := c.2.1; let s := c.2.2
    (decide (rank r₁ < rank s) && decide (rank r₂ < rank s)) ||
    ((r₁ == s) && (r₂ == s)) ||
    (!T.base.axioms.contains (.roleSub (invRole s) s) &&
     !T.base.axioms.contains (.roleSub s (invRole s)) &&
     ((dir s && (r₁ == s) && decide (rank r₂ < rank s)) ||
      (!dir s && decide (rank r₁ < rank s) && (r₂ == s)))))

/-- Build `(rank, dir)` from an assignment list `vals` on the even roles `evenRoles` of `T`. -/
@[expose]
def rankFromVals (evenRoles vals : List ℕ) (r : ℕ) : ℕ :=
  let e := if r % 2 = 0 then r else invRole r
  match evenRoles.idxOf? e with
  | some i => (vals.getD i 0) / 2
  | none => 0

/-- Build `dir` from an assignment list `vals` on the even roles `evenRoles` of `T`. -/
@[expose]
def dirFromVals (evenRoles vals : List ℕ) (r : ℕ) : Bool :=
  let e := if r % 2 = 0 then r else invRole r
  let d := match evenRoles.idxOf? e with
    | some i => (vals.getD i 0) % 2 == 0
    | none => true
  if r % 2 = 0 then d else !d

theorem rankFromVals_inv (evenRoles vals : List ℕ) (r : ℕ) :
    rankFromVals evenRoles vals (invRole r) = rankFromVals evenRoles vals r := by
  dsimp only [rankFromVals, invRole_def]
  split_ifs <;> try omega
  rfl

theorem dirFromVals_inv (evenRoles vals : List ℕ) (r : ℕ) :
    dirFromVals evenRoles vals (invRole r) = !dirFromVals evenRoles vals r := by
  dsimp only [dirFromVals, invRole_def]
  split_ifs with h1 h2 h3 <;> try omega
  · have h_eq : r + 1 - 1 = r := by omega
    simp [h_eq]
  · simp

theorem rankFromVals_lt {evenRoles vals : List ℕ} {B : ℕ}
    (hB : ∀ v ∈ vals, v < 2 * B) (hpos : 0 < B) (r : ℕ) :
    rankFromVals evenRoles vals r < B := by
  unfold rankFromVals
  dsimp only
  cases h : evenRoles.idxOf? (if r % 2 = 0 then r else invRole r) with
  | none => exact hpos
  | some i =>
    dsimp only
    by_cases hi : i < vals.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have := hB _ (List.getElem_mem hi); omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact hpos

private theorem list_contains_eq_false_iff {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (x : α) : l.contains x = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

theorem checkRankDir_iff (T : HornSROIQTBox) {rank : ℕ → ℕ} {dir : ℕ → Bool} :
    checkRankDir T rank dir = true ↔
      (∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
        rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s)) ∧
      (∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
        (rank r₁ < rank s ∧ rank r₂ < rank s) ∨
        (r₁ = s ∧ r₂ = s) ∨
        (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
         HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
         ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
          (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s)))) := by
  simp only [checkRankDir, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, list_contains_eq_false_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r s hrs => ?_, fun r₁ r₂ s hch => ?_⟩
    · have h := h1 (.roleSub r s) hrs
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      refine ⟨h.1, fun heq => ?_⟩
      rcases h.2 with (hne | rfl) | rfl
      · exact absurd heq hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have h := h2 (r₁, r₂, s) hch
      dsimp only at h
      rcases h with (⟨h1', h2'⟩ | ⟨rfl, rfl⟩) | ⟨⟨hn1, hn2⟩, ⟨⟨hd, rfl⟩, hlt⟩ | ⟨⟨hd, hlt⟩, rfl⟩⟩
      · exact Or.inl ⟨h1', h2'⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨hn1, hn2, Or.inl ⟨hd, rfl, hlt⟩⟩)
      · exact Or.inr (Or.inr ⟨hn1, hn2, Or.inr ⟨hd, hlt, rfl⟩⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun ax hax => ?_, fun c hc => ?_⟩
    · cases ax with
      | roleSub r s =>
        have ⟨hle, heq⟩ := h1 r s hax
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨hle, ?_⟩
        by_cases h : rank r = rank s
        · rcases heq h with rfl | rfl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl
        · exact Or.inl (Or.inl h)
      | _ => rfl
    · rcases c with ⟨r₁, r₂, s⟩
      dsimp only
      rcases h2 r₁ r₂ s hc with ⟨h1', h2'⟩ | ⟨rfl, rfl⟩ | ⟨hn1, hn2, ⟨hd, rfl, hlt⟩ | ⟨hd, hlt,
        rfl⟩⟩
      · exact Or.inl (Or.inl ⟨h1', h2'⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr ⟨⟨hn1, hn2⟩, Or.inl ⟨⟨hd, rfl⟩, hlt⟩⟩
      · exact Or.inr ⟨⟨hn1, hn2⟩, Or.inr ⟨⟨hd, hlt⟩, rfl⟩⟩

/-- Canonical list of even roles in `T.base.roles`. -/
@[expose]
def HornSROIQTBox.evenRoles (T : HornSROIQTBox) : List ℕ :=
  T.base.roles.filter fun r => r % 2 == 0

/-- Rank compression: `T.IsRegular` holds iff some bounded assignment on `T.evenRoles` passes
`checkRankDir`. -/
theorem isRegular_iff_exists_vals {T : HornSROIQTBox}
    (hnodup : T.base.roles.Nodup)
    (hinvR : ∀ r ∈ T.base.roles, invRole r ∈ T.base.roles)
    (hsubR : ∀ r s, .roleSub r s ∈ T.base.axioms → r ∈ T.base.roles ∧ s ∈ T.base.roles)
    (hchR : ∀ c ∈ T.roleChains, c.1 ∈ T.base.roles ∧ c.2.1 ∈ T.base.roles ∧ c.2.2 ∈ T.base.roles) :
    T.IsRegular ↔
      ∃ vals : List ℕ, vals.length = T.evenRoles.length ∧
        (∀ v ∈ vals, v < 2 * (T.evenRoles.length + 1)) ∧
        checkRankDir T (rankFromVals T.evenRoles vals) (dirFromVals T.evenRoles vals) = true := by
  constructor
  · rintro ⟨rank, dir, hinv, hdir, hsub, hch⟩
    let E := T.evenRoles
    let rkSet : Finset ℕ := E.toFinset.image rank
    let comp (r : ℕ) : ℕ := (rkSet.filter (· < rank r)).card
    have hcomp_lt : ∀ r, comp r < E.length + 1 := fun r => by
      have h1 : (rkSet.filter (· < rank r)).card ≤ rkSet.card := Finset.card_filter_le _ _
      have h2 : rkSet.card ≤ E.toFinset.card := Finset.card_image_le
      have h3 : E.toFinset.card ≤ E.length := List.toFinset_card_le E
      dsimp only [comp]; omega
    have hcomp_mono : ∀ r s, rank r ≤ rank s → comp r ≤ comp s := fun r s hle =>
      Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
    have hcomp_strict : ∀ r s, r ∈ T.base.roles → rank r < rank s → comp r < comp s := by
      intro r s hrR hlt
      let er := if r % 2 = 0 then r else invRole r
      have herE : er ∈ E := by
        simp only [E, HornSROIQTBox.evenRoles, List.mem_filter, beq_iff_eq]
        by_cases hr2 : r % 2 = 0
        · simp [er, hr2, hrR]
        · have : invRole r % 2 = 0 := by dsimp only [invRole_def]; split_ifs; omega
          simp [er, hr2, hinvR r hrR, this]
      have her_rk : rank er = rank r := by
        dsimp only [er]; split_ifs
        · rfl
        · exact hinv r
      have hmem : rank r ∈ rkSet := by
        rw [← her_rk]; exact Finset.mem_image.mpr ⟨er, List.mem_toFinset.mpr herE, rfl⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
        (fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1,
          lt_trans hx.2 hlt⟩) |>.mpr
        ⟨rank r, Finset.mem_filter.mpr ⟨hmem, hlt⟩, by simp⟩)
    let vals : List ℕ := E.map fun e => 2 * comp e + if dir e then 0 else 1
    have hE_nodup : E.Nodup := hnodup.filter _
    have hvals_len : vals.length = E.length := List.length_map _
    have hvals_lt : ∀ v ∈ vals, v < 2 * (E.length + 1) := by
      intro v hv
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
      have := hcomp_lt e; split_ifs <;> omega
    have hrk_eq : ∀ r ∈ T.base.roles, rankFromVals E vals r = comp r := by
      intro r hr
      let e := if r % 2 = 0 then r else invRole r
      have heE : e ∈ E := by
        simp only [E, HornSROIQTBox.evenRoles, List.mem_filter, beq_iff_eq]
        by_cases hr2 : r % 2 = 0
        · simp [e, hr2, hr]
        · have : invRole r % 2 = 0 := by dsimp only [invRole_def]; split_ifs; omega
          simp [e, hr2, hinvR r hr, this]
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem heE
      have hidx : E.idxOf? e = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hi, hei, fun j hj => ?_⟩
        intro heq
        have := hE_nodup.getElem_inj_iff.mp (heq.trans hei.symm)
        omega
      have hcomp_e : comp e = comp r := by
        dsimp only [comp, e]; split_ifs
        · rfl
        · rw [hinv]
      unfold rankFromVals
      dsimp only
      change (match E.idxOf? e with | some i => vals.getD i 0 / 2 | none => 0) = comp r
      rw [hidx]; dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvals_len]; exact hi),
        Option.getD_some]
      simp only [vals, List.getElem_map, hei, hcomp_e]
      split_ifs <;> simp [Nat.mul_add_div (by decide : 0 < 2)]
    have hdir_eq : ∀ r ∈ T.base.roles, dirFromVals E vals r = dir r := by
      intro r hr
      let e := if r % 2 = 0 then r else invRole r
      have heE : e ∈ E := by
        simp only [E, HornSROIQTBox.evenRoles, List.mem_filter, beq_iff_eq]
        by_cases hr2 : r % 2 = 0
        · simp [e, hr2, hr]
        · have : invRole r % 2 = 0 := by dsimp only [invRole_def]; split_ifs; omega
          simp [e, hr2, hinvR r hr, this]
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem heE
      have hidx : E.idxOf? e = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hi, hei, fun j hj => ?_⟩
        intro heq
        have := hE_nodup.getElem_inj_iff.mp (heq.trans hei.symm)
        omega
      unfold dirFromVals
      dsimp only
      change (if r % 2 = 0 then
        match E.idxOf? e with | some i => vals.getD i 0 % 2 == 0 | none => true
      else !(match E.idxOf? e with | some i => vals.getD i 0 % 2 == 0 | none => true)) = dir r
      rw [hidx]; dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvals_len]; exact hi),
        Option.getD_some]
      simp only [vals, List.getElem_map, hei]
      by_cases hr2 : r % 2 = 0
      · have he_eq : e = r := by simp [e, hr2]
        rw [he_eq]; cases hde : dir r <;> simp [hr2]
      · have he_eq : e = invRole r := by simp [e, hr2]
        rw [he_eq, hdir r]; cases hde : dir r <;> simp [hr2]
    refine ⟨vals, hvals_len, hvals_lt, (checkRankDir_iff T).mpr ⟨?_, ?_⟩⟩
    · intro r s hrs
      obtain ⟨hrR, hsR⟩ := hsubR r s hrs
      obtain ⟨hle, heq⟩ := hsub r s hrs
      rw [hrk_eq r hrR, hrk_eq s hsR]
      refine ⟨hcomp_mono r s hle, fun hce => heq ?_⟩
      by_contra hne
      have hlt : rank r < rank s := lt_of_le_of_ne hle hne
      exact absurd hce (ne_of_lt (hcomp_strict r s hrR hlt))
    · intro r₁ r₂ s hc
      obtain ⟨h1R, h2R, hsR⟩ := hchR _ hc
      rw [hrk_eq r₁ h1R, hrk_eq r₂ h2R, hrk_eq s hsR, hdir_eq s hsR]
      rcases hch r₁ r₂ s hc with ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨hn1, hn2, ⟨hd, rfl, hlt⟩ | ⟨hd, hlt, rfl⟩⟩
      · exact Or.inl ⟨hcomp_strict _ _ h1R h1, hcomp_strict _ _ h2R h2⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨hn1, hn2, Or.inl ⟨hd, rfl, hcomp_strict _ _ h2R hlt⟩⟩)
      · exact Or.inr (Or.inr ⟨hn1, hn2, Or.inr ⟨hd, hcomp_strict _ _ h1R hlt, rfl⟩⟩)
  · rintro ⟨vals, _, _, hchk⟩
    obtain ⟨hsub, hch⟩ := (checkRankDir_iff T).mp hchk
    exact ⟨rankFromVals T.evenRoles vals, dirFromVals T.evenRoles vals,
      rankFromVals_inv _ _, dirFromVals_inv _ _, hsub, hch⟩

theorem parseBigAndConcepts_eq3 :
    ∀ (x : FOFormula),
      (x = FOFormula.top → False) →
        (∀ (c : ℕ) (rest : FOFormula),
            x =
                (FOFormula.atom
                      { pred := { id := c, arity := 1 }, args := [Term.var 0] }).and
                  rest →
              False) →
          parseBigAndConcepts x = none :=
  parseBigAndConcepts.eq_3

theorem parseSROIQFormula_eq4 :
    ∀ (body : FOFormula) (d : ℕ),
      parseSROIQFormula
          (FOFormula.all 0
            (body.not.or
              (FOFormula.atom
                { pred := { id := d, arity := 1 }, args := [Term.var 0] }))) =
        Option.map (fun lhs => ParsedSROIQItem.ax (HornALCHOIQAxiom.conj lhs (some d)))
          (parseBigAndConcepts body) :=
  parseSROIQFormula.eq_4

theorem parseSROIQFormula_eq5 :
    ∀ (body : FOFormula),
      parseSROIQFormula (FOFormula.all 0 (body.not.or FOFormula.bot)) =
        Option.map (fun lhs => ParsedSROIQItem.ax (HornALCHOIQAxiom.conj lhs none))
          (parseBigAndConcepts body) :=
  parseSROIQFormula.eq_5

theorem parseSROIQFormula_eq11 :
    ∀ (x : FOFormula),
      (∀ (c a : ℕ),
          x = FOFormula.atom { pred := { id := c, arity := 1 }, args := [Term.const a] } →
            False) →
        (∀ (c r d : ℕ),
            x =
                FOFormula.all 0
                  ((FOFormula.atom
                          { pred := { id := c, arity := 1 },
                            args := [Term.var 0] }).not.or
                    (FOFormula.ex 1
                      ((FOFormula.atom
                            { pred := { id := r, arity := 2 },
                              args := [Term.var 0, Term.var 1] }).and
                        (FOFormula.atom
                          { pred := { id := d, arity := 1 }, args := [Term.var 1] })))) →
              False) →
          (∀ (c a : ℕ),
              x =
                  FOFormula.all 0
                    ((FOFormula.atom
                            { pred := { id := c, arity := 1 },
                              args := [Term.var 0] }).not.or
                      (FOFormula.eq (Term.var 0) (Term.const a))) →
                False) →
            (∀ (body : FOFormula) (d : ℕ),
                x =
                    FOFormula.all 0
                      (body.not.or
                        (FOFormula.atom
                          { pred := { id := d, arity := 1 }, args := [Term.var 0] })) →
                  False) →
              (∀ (body : FOFormula),
                  x = FOFormula.all 0 (body.not.or FOFormula.bot) → False) →
                (∀ (r c d : ℕ),
                    x =
                        FOFormula.all 0
                          (FOFormula.all 1
                            (((FOFormula.atom
                                        { pred := { id := r, arity := 2 },
                                          args := [Term.var 0, Term.var 1] }).and
                                    (FOFormula.atom
                                      { pred := { id := c, arity := 1 },
                                        args := [Term.var 1] })).not.or
                              (FOFormula.atom
                                { pred := { id := d, arity := 1 },
                                  args := [Term.var 0] }))) →
                      False) →
                  (∀ (r s : ℕ),
                      x =
                          FOFormula.all 0
                            (FOFormula.all 1
                              ((FOFormula.atom
                                      { pred := { id := r, arity := 2 },
                                        args := [Term.var 0, Term.var 1] }).not.or
                                (FOFormula.atom
                                  { pred := { id := s, arity := 2 },
                                    args := [Term.var 0, Term.var 1] }))) →
                        False) →
                    (∀ (r s : ℕ),
                        x =
                            FOFormula.all 0
                              (FOFormula.all 1
                                ((FOFormula.atom
                                        { pred := { id := r, arity := 2 },
                                          args := [Term.var 0, Term.var 1] }).not.or
                                  (FOFormula.atom
                                    { pred := { id := s, arity := 2 },
                                      args := [Term.var 1, Term.var 0] }))) →
                          False) →
                      (∀ (c r d r' d' : ℕ),
                          x =
                              FOFormula.all 0
                                (FOFormula.all 1
                                  (FOFormula.all 2
                                    (((FOFormula.atom
                                                { pred := { id := c, arity := 1 },
                                                  args := [Term.var 0] }).and
                                            ((FOFormula.atom
                                                  { pred := { id := r, arity := 2 },
                                                    args :=
                                                      [Term.var 0, Term.var 1] }).and
                                              ((FOFormula.atom
                                                    { pred := { id := d, arity := 1 },
                                                      args := [Term.var 1] }).and
                                                ((FOFormula.atom
                                                      { pred := { id := r', arity := 2 },
                                                        args :=
                                                          [Term.var 0, Term.var 2] }).and
                                                  (FOFormula.atom
                                                    { pred := { id := d', arity := 1 },
                                                      args := [Term.var 2] }))))).not.or
                                      (FOFormula.eq (Term.var 1) (Term.var 2))))) →
                            False) →
                        (∀ (r₁ r₂ s : ℕ),
                            x =
                                FOFormula.all 0
                                  (FOFormula.all 1
                                    (FOFormula.all 2
                                      (((FOFormula.atom
                                                  { pred := { id := r₁, arity := 2 },
                                                    args :=
                                                      [Term.var 0, Term.var 1] }).and
                                              (FOFormula.atom
                                                { pred := { id := r₂, arity := 2 },
                                                  args :=
                                                    [Term.var 1, Term.var 2] })).not.or
                                        (FOFormula.atom
                                          { pred := { id := s, arity := 2 },
                                            args := [Term.var 0, Term.var 2] })))) →
                              False) →
                          parseSROIQFormula x = none :=
  parseSROIQFormula.eq_11

theorem HornSROIQTBox.evenRoles_def (T : HornSROIQTBox) :
    HornSROIQTBox.evenRoles T = (
  T.base.roles.filter fun r => r % 2 == 0
  ) := rfl

theorem checkRankDir_def (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) :
    checkRankDir T rank dir = (
  T.base.axioms.all (fun ax => match ax with
    | .roleSub r s =>
        decide (rank r ≤ rank s) && (decide (rank r ≠ rank s) || (r == s) || (r == invRole s))
    | _ => true) &&
  T.roleChains.all (fun c =>
    let r₁ := c.1; let r₂ := c.2.1; let s := c.2.2
    (decide (rank r₁ < rank s) && decide (rank r₂ < rank s)) ||
    ((r₁ == s) && (r₂ == s)) ||
    (!T.base.axioms.contains (.roleSub (invRole s) s) &&
     !T.base.axioms.contains (.roleSub s (invRole s)) &&
     ((dir s && (r₁ == s) && decide (rank r₂ < rank s)) ||
      (!dir s && decide (rank r₁ < rank s) && (r₂ == s)))))
) := rfl

theorem dedupList_eq1 {α : Type*} [inst : DecidableEq α] :
    dedupList ([] : List α) = [] := rfl

theorem dedupList_eq2 {α : Type*} [inst : DecidableEq α] (x_1 : α) (xs : List α) :
    dedupList (x_1 :: xs) = if x_1 ∈ xs then dedupList xs else x_1 :: dedupList xs := rfl

theorem dirFromVals_def (evenRoles vals : List ℕ) (r : ℕ) :
    dirFromVals evenRoles vals r = (
  let e := if r % 2 = 0 then r else invRole r
  let d := match evenRoles.idxOf? e with
    | some i => (vals.getD i 0) % 2 == 0
    | none => true
  if r % 2 = 0 then d else !d
) := rfl

theorem parseBigAndConcepts_eq1 :
    parseBigAndConcepts FOFormula.top = some [] := rfl

theorem parseBigAndConcepts_eq2 (c : ℕ) (rest : FOFormula) :
    parseBigAndConcepts
          ((FOFormula.atom { pred := { id := c, arity := 1 }, args := [Term.var 0] }).and
            rest) =
        Option.map (fun x => c :: x) (parseBigAndConcepts rest) :=
  rfl

theorem parseHornSROIQTBox_def (tb : TBox) :
    parseHornSROIQTBox tb = (
 do
  let items ← tb.mapM parseSROIQFormula
  let (axs, rs, cs) ← splitSROIQItems 0 items
  let concepts := dedupList (axs.flatMap HornALCHOIQAxiom.concepts)
  let inds := dedupList (axs.flatMap HornALCHOIQAxiom.inds)
  some ⟨⟨concepts, rs, inds, axs⟩, cs⟩
) := rfl

theorem parseSROIQFormula_eq1 (c a : ℕ) :
    parseSROIQFormula
          (FOFormula.atom { pred := { id := c, arity := 1 }, args := [Term.const a] }) =
        some (ParsedSROIQItem.ax (HornALCHOIQAxiom.nomL a c)) :=
  rfl

theorem parseSROIQFormula_eq2 (c r d : ℕ) :
    parseSROIQFormula
          (FOFormula.all 0
            ((FOFormula.atom
                    { pred := { id := c, arity := 1 }, args := [Term.var 0] }).not.or
              (FOFormula.ex 1
                ((FOFormula.atom
                      { pred := { id := r, arity := 2 },
                        args := [Term.var 0, Term.var 1] }).and
                  (FOFormula.atom
                    { pred := { id := d, arity := 1 }, args := [Term.var 1] }))))) =
        some (ParsedSROIQItem.ax (HornALCHOIQAxiom.exR c r d)) :=
  rfl

theorem parseSROIQFormula_eq3 (c a : ℕ) :
    parseSROIQFormula
          (FOFormula.all 0
            ((FOFormula.atom
                    { pred := { id := c, arity := 1 }, args := [Term.var 0] }).not.or
              (FOFormula.eq (Term.var 0) (Term.const a)))) =
        some (ParsedSROIQItem.ax (HornALCHOIQAxiom.nomR c a)) :=
  rfl

theorem parseSROIQFormula_eq6 (r c d : ℕ) :
    parseSROIQFormula
          (FOFormula.all 0
            (FOFormula.all 1
              (((FOFormula.atom
                          { pred := { id := r, arity := 2 },
                            args := [Term.var 0, Term.var 1] }).and
                      (FOFormula.atom
                        { pred := { id := c, arity := 1 }, args := [Term.var 1] })).not.or
                (FOFormula.atom
                  { pred := { id := d, arity := 1 }, args := [Term.var 0] })))) =
        some (ParsedSROIQItem.ax (HornALCHOIQAxiom.exL r c d)) :=
  rfl

theorem parseSROIQFormula_eq7 (r s : ℕ) :
    parseSROIQFormula
          (FOFormula.all 0
            (FOFormula.all 1
              ((FOFormula.atom
                      { pred := { id := r, arity := 2 },
                        args := [Term.var 0, Term.var 1] }).not.or
                (FOFormula.atom
                  { pred := { id := s, arity := 2 },
                    args := [Term.var 0, Term.var 1] })))) =
        some (ParsedSROIQItem.ax (HornALCHOIQAxiom.roleSub r s)) :=
  rfl

theorem parseSROIQFormula_eq8 (r s : ℕ) :
    parseSROIQFormula
          (FOFormula.all 0
            (FOFormula.all 1
              ((FOFormula.atom
                      { pred := { id := r, arity := 2 },
                        args := [Term.var 0, Term.var 1] }).not.or
                (FOFormula.atom
                  { pred := { id := s, arity := 2 },
                    args := [Term.var 1, Term.var 0] })))) =
        if (s == invRole r) = true then some (ParsedSROIQItem.inv r) else none :=
  rfl

theorem parseSROIQFormula_eq9 (c r d r' d' : ℕ) :
    parseSROIQFormula
          (FOFormula.all 0
            (FOFormula.all 1
              (FOFormula.all 2
                (((FOFormula.atom
                            { pred := { id := c, arity := 1 }, args := [Term.var 0] }).and
                        ((FOFormula.atom
                              { pred := { id := r, arity := 2 },
                                args := [Term.var 0, Term.var 1] }).and
                          ((FOFormula.atom
                                { pred := { id := d, arity := 1 },
                                  args := [Term.var 1] }).and
                            ((FOFormula.atom
                                  { pred := { id := r', arity := 2 },
                                    args := [Term.var 0, Term.var 2] }).and
                              (FOFormula.atom
                                { pred := { id := d', arity := 1 },
                                  args := [Term.var 2] }))))).not.or
                  (FOFormula.eq (Term.var 1) (Term.var 2)))))) =
        if (r' == r && d' == d) = true then
          some (ParsedSROIQItem.ax (HornALCHOIQAxiom.func c r d))
        else none :=
  rfl

theorem parseSROIQFormula_eq10 (r₁ r₂ s : ℕ) :
    parseSROIQFormula
          (FOFormula.all 0
            (FOFormula.all 1
              (FOFormula.all 2
                (((FOFormula.atom
                            { pred := { id := r₁, arity := 2 },
                              args := [Term.var 0, Term.var 1] }).and
                        (FOFormula.atom
                          { pred := { id := r₂, arity := 2 },
                            args := [Term.var 1, Term.var 2] })).not.or
                  (FOFormula.atom
                    { pred := { id := s, arity := 2 },
                      args := [Term.var 0, Term.var 2] }))))) =
        some (ParsedSROIQItem.chain (r₁, r₂, s)) :=
  rfl

theorem rankFromVals_def (evenRoles vals : List ℕ) (r : ℕ) :
    rankFromVals evenRoles vals r = (
  let e := if r % 2 = 0 then r else invRole r
  match evenRoles.idxOf? e with
  | some i => (vals.getD i 0) / 2
  | none => 0
) := rfl

theorem splitSROIQItems_eq1 (phase : ℕ) :
    splitSROIQItems phase [] = some ([], [], []) := rfl

theorem splitSROIQItems_eq2 (phase : ℕ) (a : HornALCHOIQAxiom) (rest : List ParsedSROIQItem) :
    splitSROIQItems phase (ParsedSROIQItem.ax a :: rest) =
        if phase = 0 then
          Option.map (fun t => (a :: t.1, t.2.1, t.2.2)) (splitSROIQItems 0 rest)
        else none :=
  rfl

theorem splitSROIQItems_eq3 (phase r : ℕ) (rest : List ParsedSROIQItem) :
    splitSROIQItems phase (ParsedSROIQItem.inv r :: rest) =
        if phase ≤ 1 then
          Option.map (fun t => (t.1, r :: t.2.1, t.2.2)) (splitSROIQItems 1 rest)
        else none :=
  rfl

theorem splitSROIQItems_eq4 (phase : ℕ) (c : ℕ × ℕ × ℕ) (rest : List ParsedSROIQItem) :
    splitSROIQItems phase (ParsedSROIQItem.chain c :: rest) =
        Option.map (fun t => (t.1, t.2.1, c :: t.2.2)) (splitSROIQItems 2 rest) :=
  rfl

theorem parseBigAndConcepts_unfold (φ : FOFormula) :
    parseBigAndConcepts φ =
      match φ with
      | .top => some []
      | .and (.atom ⟨⟨c, 1⟩, [.var 0]⟩) rest => (parseBigAndConcepts rest).map (c :: ·)
      | _ => none := by
  rw [parseBigAndConcepts.eq_def]

theorem parseSROIQFormula_unfold (φ : FOFormula) :
    parseSROIQFormula φ =
      match φ with
      | .atom ⟨⟨c, 1⟩, [.const a]⟩ => some (.ax (.nomL a c))
      | .all 0 (.or (.not (.atom ⟨⟨c, 1⟩, [.var 0]⟩))
          (.ex 1 (.and (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩) (.atom ⟨⟨d, 1⟩, [.var 1]⟩)))) =>
          some (.ax (.exR c r d))
      | .all 0 (.or (.not (.atom ⟨⟨c, 1⟩, [.var 0]⟩)) (.eq (.var 0) (.const a))) =>
          some (.ax (.nomR c a))
      | .all 0 (.or (.not body) (.atom ⟨⟨d, 1⟩, [.var 0]⟩)) =>
          (parseBigAndConcepts body).map fun lhs => .ax (.conj lhs (some d))
      | .all 0 (.or (.not body) .bot) =>
          (parseBigAndConcepts body).map fun lhs => .ax (.conj lhs none)
      | .all 0 (.all 1 (.or (.not (.and (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩)
          (.atom ⟨⟨c, 1⟩, [.var 1]⟩))) (.atom ⟨⟨d, 1⟩, [.var 0]⟩))) =>
          some (.ax (.exL r c d))
      | .all 0 (.all 1 (.or (.not (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩))
          (.atom ⟨⟨s, 2⟩, [.var 0, .var 1]⟩))) =>
          some (.ax (.roleSub r s))
      | .all 0 (.all 1 (.or (.not (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩))
          (.atom ⟨⟨s, 2⟩, [.var 1, .var 0]⟩))) =>
          if s == invRole r then some (.inv r) else none
      | .all 0 (.all 1 (.all 2 (.or (.not (.and (.atom ⟨⟨c, 1⟩, [.var 0]⟩)
          (.and (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩)
            (.and (.atom ⟨⟨d, 1⟩, [.var 1]⟩)
              (.and (.atom ⟨⟨r', 2⟩, [.var 0, .var 2]⟩)
                (.atom ⟨⟨d', 1⟩, [.var 2]⟩)))))) (.eq (.var 1) (.var 2))))) =>
          if r' == r && d' == d then some (.ax (.func c r d)) else none
      | .all 0 (.all 1 (.all 2 (.or (.not (.and (.atom ⟨⟨r₁, 2⟩, [.var 0, .var 1]⟩)
          (.atom ⟨⟨r₂, 2⟩, [.var 1, .var 2]⟩))) (.atom ⟨⟨s, 2⟩, [.var 0, .var 2]⟩)))) =>
          some (.chain (r₁, r₂, s))
      | _ => none := by
  rw [parseSROIQFormula.eq_def]

end Papers.arxiv_2203_09361
