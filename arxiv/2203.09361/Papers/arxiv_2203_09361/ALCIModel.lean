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

public import Papers.arxiv_2203_09361.ALCIDef
import Mathlib.Tactic.Linarith

/-!
# Faithful $\mathcal{ALCI}$ Model (Theorem 6, $\mathcal{ALCI}$ half)

This module proves completeness of the $\mathcal{ALCI}$ ATM reduction via a faithful bipartite
V-tree model (`ALCINode`, `alciModel`) with exact tree-distance metric `listDist`, proves
polynomial encoding size of the resulting $\mathcal{ALCI}$ eKAB domains (`alci_domain_enc_poly`),
and establishes unconditionally that no polynomial compilation scheme from $\mathcal{ALCI}$ eKABs
to PDDL with derived predicates preserves plan size polynomially (`alci_no_poly_compilation`,
Theorem 6 of `arXiv:2203.09361` for $\mathcal{ALCI}$).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### Tree-Path Metric (`lcpLen` and `listDist`) -/

/-- Length of the longest common prefix of two lists. -/
@[expose] def lcpLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then 1 + lcpLen as bs else 0

/-- Tree-path distance between two lists `p` and `q` (sum of lengths minus twice their LCP). -/
@[expose] def listDist {α : Type*} [DecidableEq α] (p q : List α) : ℕ :=
  p.length + q.length - 2 * lcpLen p q

theorem lcpLen_le_left {α : Type*} [DecidableEq α] :
    ∀ p q : List α, lcpLen p q ≤ p.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    simp only [lcpLen, List.length_cons]
    split_ifs
    · have := lcpLen_le_left as bs; omega
    · omega

theorem lcpLen_le_right {α : Type*} [DecidableEq α] :
    ∀ p q : List α, lcpLen p q ≤ q.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    simp only [lcpLen, List.length_cons]
    split_ifs
    · have := lcpLen_le_right as bs; omega
    · omega

theorem lcpLen_self {α : Type*} [DecidableEq α] :
    ∀ p : List α, lcpLen p p = p.length
  | [] => rfl
  | a :: as => by simp [lcpLen, lcpLen_self as]; omega

theorem lcpLen_comm {α : Type*} [DecidableEq α] :
    ∀ p q : List α, lcpLen p q = lcpLen q p
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [lcpLen]
    by_cases h : a = b
    · subst h; simp [lcpLen_comm as bs]
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']

theorem min_lcpLen_le {α : Type*} [DecidableEq α] :
    ∀ p q r : List α, min (lcpLen p q) (lcpLen q r) ≤ lcpLen p r
  | [], _, _ => by simp [lcpLen]
  | _, [], _ => by simp [lcpLen]
  | _, q, [] => by cases q <;> simp [lcpLen]
  | a :: as, b :: bs, c :: cs => by
    simp only [lcpLen]
    by_cases hab : a = b
    · by_cases hbc : b = c
      · subst hab; subst hbc
        have ih := min_lcpLen_le as bs cs
        simp only [↓reduceIte]; omega
      · simp [hab, hbc]
    · simp [hab]

theorem listDist_self {α : Type*} [DecidableEq α] (p : List α) : listDist p p = 0 := by
  simp only [listDist, lcpLen_self]; omega

theorem listDist_comm {α : Type*} [DecidableEq α] (p q : List α) :
    listDist p q = listDist q p := by
  simp only [listDist, lcpLen_comm p q]; omega

theorem listDist_triangle {α : Type*} [DecidableEq α] (p q r : List α) :
    listDist p r ≤ listDist p q + listDist q r := by
  have h1 := lcpLen_le_left p q
  have h2 := lcpLen_le_right p q
  have h3 := lcpLen_le_left q r
  have h4 := lcpLen_le_right q r
  have h5 := lcpLen_le_left p r
  have h6 := lcpLen_le_right p r
  have hm := min_lcpLen_le p q r
  simp only [listDist]
  omega

theorem lcpLen_append_left {α : Type*} [DecidableEq α] :
    ∀ (pre p q : List α), lcpLen (pre ++ p) (pre ++ q) = pre.length + lcpLen p q
  | [], p, q => by simp
  | a :: as, p, q => by
    simp only [List.cons_append, lcpLen, ↓reduceIte, List.length_cons, lcpLen_append_left as p q]
    omega

theorem lcpLen_append_singleton_self {α : Type*} [DecidableEq α] (p : List α) (e : α) :
    lcpLen (p ++ [e]) p = p.length := by
  simpa [lcpLen] using lcpLen_append_left p [e] []

theorem listDist_append_singleton {α : Type*} [DecidableEq α] (p : List α) (e : α) :
    listDist (p ++ [e]) p = 1 := by
  simp only [listDist, lcpLen_append_singleton_self, List.length_append, List.length_cons,
    List.length_nil]
  omega

theorem lcpLen_lt_of_ne_of_not_prefix {α : Type*} [DecidableEq α] :
    ∀ (p q : List α), p ≠ q → (∀ r, p ++ r ≠ q) → (∀ r, q ++ r ≠ p) →
      lcpLen p q < p.length ∧ lcpLen p q < q.length ∧
      ∀ ext : List α, lcpLen p (q ++ ext) = lcpLen p q
  | [], q, hne, hnp, _ => absurd (by simp : [] ++ q = q) (hnp q)
  | p, [], hne, _, hnq => absurd (by simp : [] ++ p = p) (hnq p)
  | a :: as, b :: bs, hne, hnp, hnq => by
    by_cases hab : a = b
    · subst hab
      have hne' : as ≠ bs := fun h => hne (by rw [h])
      have hnp' : ∀ r, as ++ r ≠ bs := fun r h => hnp r (by simp [h])
      have hnq' : ∀ r, bs ++ r ≠ as := fun r h => hnq r (by simp [h])
      obtain ⟨h1, h2, h3⟩ := lcpLen_lt_of_ne_of_not_prefix as bs hne' hnp' hnq'
      refine ⟨by simp [lcpLen]; omega, by simp [lcpLen]; omega, fun ext => ?_⟩
      simp [lcpLen, h3 ext]
    · refine ⟨by simp [lcpLen, hab], by simp [lcpLen, hab], fun ext => by simp [lcpLen, hab]⟩

/-! ### Faithful $\mathcal{ALCI}$ Bipartite V-Tree Model -/

/-- Main tree nodes of the faithful $\mathcal{ALCI}$ model. -/
inductive ALCIMain where
  | root
  | tree (k : ATMCfgKey) (p : List Bool)
  | bridge (k k' : ATMCfgKey)
  | tail1 (k : ATMCfgKey) (p : List Bool)
  | tail2 (k : ATMCfgKey) (p : List Bool)
  deriving DecidableEq

/-- Domain elements (main nodes + V-step midpoints) of the faithful $\mathcal{ALCI}$ model. -/
inductive ALCINode where
  | main (m : ALCIMain)
  | midInit
  | midTree (k : ATMCfgKey) (p : List Bool) (b : Bool)
  | midCfg1 (k k' : ATMCfgKey)
  | midCfg2 (k k' : ATMCfgKey)
  | midTail1 (k : ATMCfgKey) (p : List Bool)
  | midTail2 (k : ATMCfgKey) (p : List Bool)
  deriving DecidableEq

instance : Nonempty ALCINode := ⟨.main .root⟩

/-- Edge-label alphabet for the canonical path from `.root` to any `ALCIMain` node. -/
inductive ALCIStep where
  | init
  | cfgBridge (k' : ATMCfgKey)
  | cfgNext (k' : ATMCfgKey)
  | bit (b : Bool)
  | t1
  | t2
  deriving DecidableEq

/-- Build the $\mathcal{ALCI}$ tree-path suffix from coin prefix `pfx` through remaining coins. -/
@[expose] noncomputable def atmCoinsPathAux {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (pfx : List Bool) :
    List Bool → List ALCIStep
  | [] => []
  | b :: rem =>
    let isU := match (atmCfgOf atm w pfx).state with
      | some q => atm.universal q
      | none => false
    let step := if isU then
      [.cfgBridge (pfx, some b), .cfgNext (pfx, some b),
       .cfgBridge (pfx ++ [b], none), .cfgNext (pfx ++ [b], none)]
    else
      [.cfgBridge (pfx ++ [b], none), .cfgNext (pfx ++ [b], none)]
    step ++ atmCoinsPathAux atm w (pfx ++ [b]) rem

private theorem atmCoinsPathAux_append {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (pfx xs ys : List Bool) :
    atmCoinsPathAux atm w pfx (xs ++ ys) =
      atmCoinsPathAux atm w pfx xs ++ atmCoinsPathAux atm w (pfx ++ xs) ys := by
  induction xs generalizing pfx with
  | nil => simp [atmCoinsPathAux]
  | cons b xs ih =>
    simp only [List.cons_append, atmCoinsPathAux]
    rw [ih (pfx ++ [b]), ← List.append_assoc, List.append_assoc pfx [b] xs]; rfl

/-- Canonical $\mathcal{ALCI}$ tree path from the root to the configuration for coins `cs`. -/
@[expose] noncomputable def atmCoinsPath {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (cs : List Bool) : List ALCIStep :=
  .init :: atmCoinsPathAux atm w [] cs

theorem atmCoinsPath_nil {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) :
    atmCoinsPath atm w [] = [.init] := rfl

theorem atmCoinsPath_snoc {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (pre : List Bool) (b : Bool) :
    atmCoinsPath atm w (pre ++ [b]) =
      let isU := match (atmCfgOf atm w pre).state with
        | some q => atm.universal q
        | none => false
      if isU then
        atmCoinsPath atm w pre ++ [.cfgBridge (pre, some b), .cfgNext (pre, some b),
          .cfgBridge (pre ++ [b], none), .cfgNext (pre ++ [b], none)]
      else
        atmCoinsPath atm w pre ++ [.cfgBridge (pre ++ [b], none), .cfgNext (pre ++ [b], none)] := by
  unfold atmCoinsPath
  rw [atmCoinsPathAux_append]
  simp only [List.nil_append, atmCoinsPathAux, List.append_nil]
  split_ifs <;> rfl

/-- Canonical $\mathcal{ALCI}$ tree path from the root to an ATM configuration key. -/
@[expose] noncomputable def atmKeyPath {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) : ATMCfgKey → List ALCIStep
  | (cs, none) => atmCoinsPath atm w cs
  | (cs, some b) => atmCoinsPath atm w cs ++ [.cfgBridge (cs, some b), .cfgNext (cs, some b)]

theorem atmKeyPath_next {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {k k' : ATMCfgKey}
    (h : ATMNext atm w k k') :
    atmKeyPath atm w k' = atmKeyPath atm w k ++ [.cfgBridge k', .cfgNext k'] := by
  rcases k with ⟨cs, md⟩
  rcases h with ⟨hclone, rfl | rfl⟩ | ⟨b, hexec, rfl⟩
  · cases md with
    | none => simp [atmKeyPath]
    | some _ => simp [atmIsCloning_def] at hclone
  · cases md with
    | none => simp [atmKeyPath]
    | some _ => simp [atmIsCloning_def] at hclone
  · cases md with
    | none =>
      simp only [atmExecBranch_def] at hexec
      cases hst : (atmCfgOf atm w cs).state with
      | none => rw [hst] at hexec; cases hexec
      | some q =>
        rw [hst] at hexec
        cases hu : atm.universal q with
        | true => simp only [hu, ↓reduceIte] at hexec; cases hexec
        | false =>
          simp [atmKeyPath, atmCoinsPath_snoc, hst, hu]
    | some b0 =>
      simp only [atmExecBranch_def] at hexec
      cases hst : (atmCfgOf atm w cs).state with
      | none => rw [hst] at hexec; cases hexec
      | some q =>
        rw [hst] at hexec
        cases hu : atm.universal q with
        | false => simp only [hu, Bool.false_eq_true, ↓reduceIte] at hexec; cases hexec
        | true =>
          simp only [hu, ↓reduceIte, Option.some.injEq] at hexec
          subst hexec
          simp [atmKeyPath, atmCoinsPath_snoc, hst, hu, List.append_assoc]

theorem atmKeyPath_no_bit {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (k : ATMCfgKey) :
    ∀ s ∈ atmKeyPath atm w k, ∀ b : Bool, s ≠ .bit b := by
  have hcoins : ∀ cs, ∀ s ∈ atmCoinsPath atm w cs, ∀ b : Bool, s ≠ .bit b := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil =>
      intro s hs b
      simp only [atmCoinsPath_nil, List.mem_singleton] at hs; subst hs; intro h; cases h
    | append_singleton pre b0 ih =>
      intro s hs b
      rw [atmCoinsPath_snoc] at hs
      dsimp only at hs
      split_ifs at hs <;>
        (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs;
         rcases hs with hs | hs
         · exact ih s hs b
         · rcases hs with rfl | rfl | rfl | rfl <;> (intro h; cases h))
  cases k with
  | mk cs md =>
    cases md with
    | none => exact hcoins cs
    | some b0 =>
      intro s hs b
      simp only [atmKeyPath, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with hs | rfl | rfl
      · exact hcoins cs s hs b
      · intro h; cases h
      · intro h; cases h

theorem atmKeyPath_last {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (k : ATMCfgKey) :
    (atmKeyPath atm w k).getLast? =
      if k = ([], none) then some .init else some (.cfgNext k) := by
  have hcoins : ∀ cs, (atmCoinsPath atm w cs).getLast? =
      if cs = [] then some .init else some (.cfgNext (cs, none)) := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil => rfl
    | append_singleton pre b0 _ =>
      rw [atmCoinsPath_snoc]; dsimp only
      split_ifs <;> simp_all
  cases k with
  | mk cs md =>
    cases md with
    | none =>
      simpa [atmKeyPath] using hcoins cs
    | some b0 =>
      have hne : (cs, some b0) ≠ ([], none) := by intro h; cases h
      simp [atmKeyPath, hne]

theorem atmKeyPath_inj {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {k1 k2 : ATMCfgKey}
    (h : atmKeyPath atm w k1 = atmKeyPath atm w k2) : k1 = k2 := by
  have h1 := atmKeyPath_last atm w k1
  have h2 := atmKeyPath_last atm w k2
  rw [h, h2] at h1
  split_ifs at h1 with hc1 hc2 hc2
  · rw [hc1, hc2]
  · simp at h1
  · simp at h1
  · simp at h1; exact h1.symm

/-- Canonical tree path of a main node in the $\mathcal{ALCI}$ countermodel. -/
@[expose] noncomputable def alciMainPath {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) : ALCIMain → List ALCIStep
  | .root => []
  | .tree k p => atmKeyPath atm w k ++ p.map .bit
  | .bridge k k' => atmKeyPath atm w k ++ [.cfgBridge k']
  | .tail1 k p => atmKeyPath atm w k ++ p.map .bit ++ [.t1]
  | .tail2 k p => atmKeyPath atm w k ++ p.map .bit ++ [.t1, .t2]

/-- Single `alciRoleS` edge relation in the bipartite $\mathcal{ALCI}$ countermodel. -/
@[expose] def alciSEdge {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (D : ℕ) (x y : ALCINode) : Prop :=
  match y, x with
  | .midInit, .main .root => True
  | .midInit, .main (.tree ([], none) []) => True
  | .midTree k' p' b, .main (.tree k p) =>
      DLATMReach atm w k ∧ k' = k ∧ p'.length < D ∧ (p = p' ∨ p = p' ++ [b])
  | .midCfg1 k1 k2, .main (.tree k []) => DLATMReach atm w k ∧ k1 = k ∧ ATMNext atm w k k2
  | .midCfg1 k1' k2', .main (.bridge k1 k2) =>
      DLATMReach atm w k1 ∧ k1' = k1 ∧ k2' = k2 ∧ ATMNext atm w k1 k2
  | .midCfg2 k1' k2', .main (.bridge k1 k2) =>
      DLATMReach atm w k1 ∧ k1' = k1 ∧ k2' = k2 ∧ ATMNext atm w k1 k2
  | .midCfg2 k1 k2, .main (.tree k []) =>
      DLATMReach atm w k1 ∧ ATMNext atm w k1 k2 ∧ k = k2
  | .midTail1 k' p', .main (.tree k p) => DLATMReach atm w k ∧ k' = k ∧ p' = p ∧ p.length = D
  | .midTail1 k' p', .main (.tail1 k p) => DLATMReach atm w k ∧ k' = k ∧ p' = p ∧ p.length = D
  | .midTail2 k' p', .main (.tail1 k p) => DLATMReach atm w k ∧ k' = k ∧ p' = p ∧ p.length = D
  | .midTail2 k' p', .main (.tail2 k p) => DLATMReach atm w k ∧ k' = k ∧ p' = p ∧ p.length = D
  | _, _ => False

theorem alciSEdge_main_left {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (D : ℕ) {a m : ALCINode}
    (h : alciSEdge atm w D a m) : ∃ am : ALCIMain, a = .main am := by
  cases a with
  | main am => exact ⟨am, rfl⟩
  | _ => cases m <;> exact False.elim h

theorem alciVStep_dist_le_one {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (D : ℕ) {a b : ALCIMain} {m : ALCINode}
    (ha : alciSEdge atm w D (.main a) m) (hb : alciSEdge atm w D (.main b) m) :
    listDist (alciMainPath atm w a) (alciMainPath atm w b) ≤ 1 := by
  cases m with
  | main _ => exact False.elim ha
  | midInit =>
    have hcases : ∀ x : ALCIMain, alciSEdge atm w D (.main x) .midInit →
        alciMainPath atm w x = [] ∨ alciMainPath atm w x = [.init] := by
      intro x hx
      cases x with
      | root => left; rfl
      | tree k p =>
        cases k with
        | mk cs md =>
          cases cs with
          | nil =>
            cases md with
            | none => cases p with
              | nil => right; simp [alciMainPath, atmKeyPath, atmCoinsPath_nil]
              | cons _ _ => exact False.elim hx
            | some _ => exact False.elim hx
          | cons _ _ => exact False.elim hx
      | _ => exact False.elim hx
    rcases hcases a ha with h1 | h1 <;> rcases hcases b hb with h2 | h2
    · rw [h1, h2, listDist_self]; omega
    · rw [h1, h2, listDist_comm]; simpa using (listDist_append_singleton [] ALCIStep.init).le
    · rw [h1, h2]; simpa using (listDist_append_singleton [] ALCIStep.init).le
    · rw [h1, h2, listDist_self]; omega
  | midTree k' p' b0 =>
    have hcases : ∀ x : ALCIMain, alciSEdge atm w D (.main x) (.midTree k' p' b0) →
        alciMainPath atm w x = atmKeyPath atm w k' ++ p'.map .bit ∨
        alciMainPath atm w x = (atmKeyPath atm w k' ++ p'.map .bit) ++ [.bit b0] := by
      intro x hx
      cases x with
      | tree k p =>
        obtain ⟨_, rfl, _, rfl | rfl⟩ := hx
        · left; rfl
        · right; simp [alciMainPath, List.append_assoc]
      | _ => exact False.elim hx
    rcases hcases a ha with h1 | h1 <;> rcases hcases b hb with h2 | h2
    · rw [h1, h2, listDist_self]; omega
    · rw [h1, h2, listDist_comm, listDist_append_singleton]
    · rw [h1, h2, listDist_append_singleton]
    · rw [h1, h2, listDist_self]; omega
  | midCfg1 k1 k2 =>
    have hcases : ∀ x : ALCIMain, alciSEdge atm w D (.main x) (.midCfg1 k1 k2) →
        alciMainPath atm w x = atmKeyPath atm w k1 ∨
        alciMainPath atm w x = atmKeyPath atm w k1 ++ [.cfgBridge k2] := by
      intro x hx
      cases x with
      | tree k p =>
        cases p with
        | nil => obtain ⟨_, rfl, _⟩ := hx; left; simp [alciMainPath]
        | cons _ _ => exact False.elim hx
      | bridge k1' k2' =>
        obtain ⟨_, rfl, rfl, _⟩ := hx; right; rfl
      | _ => exact False.elim hx
    rcases hcases a ha with h1 | h1 <;> rcases hcases b hb with h2 | h2
    · rw [h1, h2, listDist_self]; omega
    · rw [h1, h2, listDist_comm, listDist_append_singleton]
    · rw [h1, h2, listDist_append_singleton]
    · rw [h1, h2, listDist_self]; omega
  | midCfg2 k1 k2 =>
    have hcases : ∀ x : ALCIMain, alciSEdge atm w D (.main x) (.midCfg2 k1 k2) →
        alciMainPath atm w x = atmKeyPath atm w k1 ++ [.cfgBridge k2] ∨
        alciMainPath atm w x = (atmKeyPath atm w k1 ++ [.cfgBridge k2]) ++ [.cfgNext k2] := by
      intro x hx
      cases x with
      | bridge k1' k2' => obtain ⟨_, rfl, rfl, _⟩ := hx; left; rfl
      | tree k p =>
        cases p with
        | nil =>
          obtain ⟨_, hnext, rfl⟩ := hx
          right; simp [alciMainPath, atmKeyPath_next atm w hnext, List.append_assoc]
        | cons _ _ => exact False.elim hx
      | _ => exact False.elim hx
    rcases hcases a ha with h1 | h1 <;> rcases hcases b hb with h2 | h2
    · rw [h1, h2, listDist_self]; omega
    · rw [h1, h2, listDist_comm, listDist_append_singleton]
    · rw [h1, h2, listDist_append_singleton]
    · rw [h1, h2, listDist_self]; omega
  | midTail1 k' p' =>
    have hcases : ∀ x : ALCIMain, alciSEdge atm w D (.main x) (.midTail1 k' p') →
        alciMainPath atm w x = atmKeyPath atm w k' ++ p'.map .bit ∨
        alciMainPath atm w x = (atmKeyPath atm w k' ++ p'.map .bit) ++ [.t1] := by
      intro x hx
      cases x with
      | tree k p => obtain ⟨_, rfl, rfl, _⟩ := hx; left; rfl
      | tail1 k p => obtain ⟨_, rfl, rfl, _⟩ := hx; right; rfl
      | _ => exact False.elim hx
    rcases hcases a ha with h1 | h1 <;> rcases hcases b hb with h2 | h2
    · rw [h1, h2, listDist_self]; omega
    · rw [h1, h2, listDist_comm, listDist_append_singleton]
    · rw [h1, h2, listDist_append_singleton]
    · rw [h1, h2, listDist_self]; omega
  | midTail2 k' p' =>
    have hcases : ∀ x : ALCIMain, alciSEdge atm w D (.main x) (.midTail2 k' p') →
        alciMainPath atm w x = atmKeyPath atm w k' ++ p'.map .bit ++ [.t1] ∨
        alciMainPath atm w x = (atmKeyPath atm w k' ++ p'.map .bit ++ [.t1]) ++ [.t2] := by
      intro x hx
      cases x with
      | tail1 k p => obtain ⟨_, rfl, rfl, _⟩ := hx; left; rfl
      | tail2 k p => obtain ⟨_, rfl, rfl, _⟩ := hx; right; simp [alciMainPath, List.append_assoc]
      | _ => exact False.elim hx
    rcases hcases a ha with h1 | h1 <;> rcases hcases b hb with h2 | h2
    · rw [h1, h2, listDist_self]; omega
    · rw [h1, h2, listDist_comm, listDist_append_singleton]
    · rw [h1, h2, listDist_append_singleton]
    · rw [h1, h2, listDist_self]; omega

/-- Canonical $\mathcal{ALCI}$ bipartite countermodel witnessing non-acceptance of an ATM on `w`. -/
@[expose] noncomputable def alciModel {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) : Interpretation ALCINode :=
  let D := B + tapeBitsOf kT + 1
  { const := fun _ => .main .root
    interp := fun pred args =>
      if pred = atmGoalPred then args = [] ∧ goalVal
      else if pred.arity = 1 then
        match args with
        | [x] =>
          if pred.id = cInitRoot then x = .main .root
          else if pred.id < 33 ∨ pred.id % 64 < 33 then
            match x with
            | .main .root =>
              pred.id % 64 = 13 ∧
              let m := (pred.id / 64) / 3
              let s := (pred.id / 64) % 3
              m < w.length + 2 ∧ s = inputSymAt w m
            | .main (.tree k p) =>
              DLATMReach atm w k ∧ p.length ≤ D ∧ atmNodeConcept atm eS w B k p pred.id
            | _ => False
          else if pred.id = alciInitMid then x = .midInit
          else if pred.id % 64 = 34 then
            let d := pred.id / 64
            ∃ k p b, x = .midTree k p b ∧ DLATMReach atm w k ∧ p.length = d ∧ d < D
          else if pred.id = alciCfgMid1 then
            ∃ k1 k2, x = .midCfg1 k1 k2 ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2
          else if pred.id = alciCfgBridge then
            ∃ k1 k2, x = .main (.bridge k1 k2) ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2
          else if pred.id = alciCfgMid2 then
            ∃ k1 k2, x = .midCfg2 k1 k2 ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2
          else if pred.id = alciTailMid1 then
            ∃ k p, x = .midTail1 k p ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciTail1 then
            ∃ k p, x = .main (.tail1 k p) ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciTailMid2 then
            ∃ k p, x = .midTail2 k p ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciTail2 then
            ∃ k p, x = .main (.tail2 k p) ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciNotCurBit then
            ∃ k p, x = .main (.tree k p) ∧ DLATMReach atm w k ∧ p.length = D ∧
              cfgLeafBit (atmCfgOf atm w k.1) B p = false
          else if pred.id = alciNotExpBit then
            ∃ k p, x = .main (.tree k p) ∧ DLATMReach atm w k ∧ p.length = D ∧
              atmExpBit atm w B k p = false
          else if pred.id % 64 = 44 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail1 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail2 k p) ∧ p.getD d false = false))
          else if pred.id % 64 = 45 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail2 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail1 k p) ∧ p.getD d false = false))
          else if pred.id % 64 = 46 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail2 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail1 k p) ∧ p.getD d false = false))
          else if pred.id % 64 = 47 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail1 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail2 k p) ∧ p.getD d false = false))
          else False
        | _ => False
      else if pred.arity = 2 then
        match args with
        | [x, y] =>
          if pred.id = alciS then alciSEdge atm w D x y
          else if pred.id = alciSInv then alciSEdge atm w D y x
          else False
        | _ => False
      else False }

/-! ### Helper Evaluation Lemmas for `alciModel` -/

private theorem cId_mod64 (tag arg : ℕ) (ht : tag < 64) : cId tag arg % 64 = tag := by
  simp only [cId_def]; omega

private theorem cId_div64 (tag arg : ℕ) (ht : tag < 64) : cId tag arg / 64 = arg := by
  simp only [cId_def]; omega

theorem alciModel_role_S {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (x y : ALCINode) :
    (alciModel atm eS w B goalVal).interp (rolePred alciS) [x, y] ↔
      alciSEdge atm w (B + tapeBitsOf kT + 1) x y := by
  simp [alciModel, atmGoalPred_def, rolePred_def]

theorem alciModel_role_SInv {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (x y : ALCINode) :
    (alciModel atm eS w B goalVal).interp (rolePred alciSInv) [x, y] ↔
      alciSEdge atm w (B + tapeBitsOf kT + 1) y x := by
  simp [alciModel, atmGoalPred_def, rolePred_def, alciS_def, alciSInv_def, invRole_def]

theorem alciModel_inv {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (x y : ALCINode) :
    (alciModel atm eS w B goalVal).interp (rolePred alciS) [x, y] ↔
      (alciModel atm eS w B goalVal).interp (rolePred alciSInv) [y, x] := by
  rw [alciModel_role_S, alciModel_role_SInv]

theorem alciModel_atm_tree_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) {c : ℕ} (hne : c ≠ cInitRoot) (hlt : c % 64 < 33)
    (k : ATMCfgKey) (p : List Bool) :
    (alciModel atm eS w B goalVal).interp (conceptPred c) [.main (.tree k p)] ↔
      DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 ∧
        atmNodeConcept atm eS w B k p c := by
  simp [alciModel, atmGoalPred_def, conceptPred_def, hne, hlt]

theorem alciModel_dLevel_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (x : ALCINode) :
    (alciModel atm eS w B goalVal).interp (conceptPred (dLevel d)) [x] ↔
      ∃ k p, x = .main (.tree k p) ∧ DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 ∧
        p.length = d := by
  have hmod : dLevel d % 64 = 3 := cId_mod64 3 d (by omega)
  have hdiv : dLevel d / 64 = d := cId_div64 3 d (by omega)
  have hne : dLevel d ≠ cInitRoot := fun h => by rw [h] at hmod; cases hmod
  have hlt : dLevel d % 64 < 33 := by omega
  cases x with
  | main m =>
    cases m with
    | tree k p =>
      rw [alciModel_atm_tree_iff atm eS w B goalVal hne hlt]
      simp only [atmNodeConcept_def, hmod, hdiv]
      constructor
      · rintro ⟨hr, hle, heq, _⟩; exact ⟨k, p, rfl, hr, hle, heq⟩
      · rintro ⟨_, _, h, hr, hle, heq⟩; cases h; exact ⟨hr, hle, heq, by omega⟩
    | root => simp [alciModel, atmGoalPred_def, conceptPred_def, hne, hmod]
    | _ => simp [alciModel, atmGoalPred_def, conceptPred_def, hne, hlt]
  | _ => simp [alciModel, atmGoalPred_def, conceptPred_def, hne, hlt]

theorem alciModel_dAddrBit_tree_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (k : ATMCfgKey) (p : List Bool) :
    (alciModel atm eS w B goalVal).interp (conceptPred (dAddrBit d)) [.main (.tree k p)] ↔
      DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 ∧
        d < p.length ∧ p.getD d false = true := by
  have hmod : dAddrBit d % 64 = 4 := cId_mod64 4 d (by omega)
  have hdiv : dAddrBit d / 64 = d := cId_div64 4 d (by omega)
  rw [alciModel_atm_tree_iff atm eS w B goalVal (fun h => by rw [h] at hmod; cases hmod) (by omega)]
  simp [atmNodeConcept_def, hmod, hdiv]

theorem alciModel_tag_ge33 {c tag arg : ℕ} (hc : c = cId tag arg)
    (h33 : 33 ≤ tag) (h64 : tag < 64) :
    c ≠ cInitRoot ∧ ¬ c < 33 ∧ ¬ c % 64 < 33 ∧ c % 64 = tag ∧ c / 64 = arg := by
  have hmod : c % 64 = tag := by rw [hc]; exact cId_mod64 tag arg h64
  have hdiv : c / 64 = arg := by rw [hc]; exact cId_div64 tag arg h64
  refine ⟨(fun h => by rw [h] at hmod; simp [cInitRoot_def, cId_def] at hmod; omega),
    ?_, by omega, hmod, hdiv⟩
  rw [hc, cId_def]; omega

theorem alciModel_marker_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (x : ALCINode) :
    ((alciModel atm eS w B goalVal).interp (conceptPred (alciPA d)) [x] ↔
      ∃ k p, DLATMReach atm w k ∧ p.length = B + tapeBitsOf kT + 1 ∧
        ((x = .main (.tail1 k p) ∧ p.getD d false = true) ∨
         (x = .main (.tail2 k p) ∧ p.getD d false = false))) ∧
    ((alciModel atm eS w B goalVal).interp (conceptPred (alciQA d)) [x] ↔
      ∃ k p, DLATMReach atm w k ∧ p.length = B + tapeBitsOf kT + 1 ∧
        ((x = .main (.tail2 k p) ∧ p.getD d false = true) ∨
         (x = .main (.tail1 k p) ∧ p.getD d false = false))) ∧
    ((alciModel atm eS w B goalVal).interp (conceptPred (alciPB d)) [x] ↔
      ∃ k p, DLATMReach atm w k ∧ p.length = B + tapeBitsOf kT + 1 ∧
        ((x = .main (.tail2 k p) ∧ p.getD d false = true) ∨
         (x = .main (.tail1 k p) ∧ p.getD d false = false))) ∧
    ((alciModel atm eS w B goalVal).interp (conceptPred (alciQB d)) [x] ↔
      ∃ k p, DLATMReach atm w k ∧ p.length = B + tapeBitsOf kT + 1 ∧
        ((x = .main (.tail1 k p) ∧ p.getD d false = true) ∨
         (x = .main (.tail2 k p) ∧ p.getD d false = false))) := by
  have h44 := alciModel_tag_ge33 (c := alciPA d) rfl (by omega) (by omega)
  have h45 := alciModel_tag_ge33 (c := alciQA d) rfl (by omega) (by omega)
  have h46 := alciModel_tag_ge33 (c := alciPB d) rfl (by omega) (by omega)
  have h47 := alciModel_tag_ge33 (c := alciQB d) rfl (by omega) (by omega)
  have hne : ∀ c tag, c % 64 = tag → 44 ≤ tag →
      c ≠ alciInitMid ∧ c % 64 ≠ 34 ∧ c ≠ alciCfgMid1 ∧ c ≠ alciCfgBridge ∧
      c ≠ alciCfgMid2 ∧ c ≠ alciTailMid1 ∧ c ≠ alciTail1 ∧ c ≠ alciTailMid2 ∧
      c ≠ alciTail2 ∧ c ≠ alciNotCurBit ∧ c ≠ alciNotExpBit := by
    intro c tag hmod ht
    refine ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; rw [
        h] at hmod; simp [alciInitMid_def, alciCfgMid1_def, alciCfgBridge_def, alciCfgMid2_def,
        alciTailMid1_def, alciTail1_def, alciTailMid2_def, alciTail2_def, alciNotCurBit_def,
          alciNotExpBit_def,
        cId_def] at hmod; omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hne _ _ h44.2.2.2.1 (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hne _ _ h45.2.2.2.1 (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hne _ _ h46.2.2.2.1 (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := hne _ _ h47.2.2.2.1 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [alciModel, atmGoalPred_def, conceptPred_def, h44.1, h44.2.1, a1, a3, a4, a5, a6,
      a7, a8, a9, a10, a11, h44.2.2.2.1, h44.2.2.2.2]
  · simp [alciModel, atmGoalPred_def, conceptPred_def, h45.1, h45.2.1, b1, b3, b4, b5, b6,
      b7, b8, b9, b10, b11, h45.2.2.2.1, h45.2.2.2.2]
  · simp [alciModel, atmGoalPred_def, conceptPred_def, h46.1, h46.2.1, c1, c3, c4, c5, c6,
      c7, c8, c9, c10, c11, h46.2.2.2.1, h46.2.2.2.2]
  · simp [alciModel, atmGoalPred_def, conceptPred_def, h47.1, h47.2.1, d1, d3, d4, d5, d6,
      d7, d8, d9, d10, d11, h47.2.2.2.1, h47.2.2.2.2]

private noncomputable def alciAsTree {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (B : ℕ) :
    ALCINode → Option (ATMCfgKey × List Bool)
  | .main (.tree k p) =>
      by classical exact
        if DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 then some (k, p) else none
  | _ => none

private theorem alciModel_spec {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) :
    let I := alciModel atm eS w B goalVal
    ATMModelSpec atm eS w B I alciMod (alciCfgStep I) (alciTreeStep I) (alciAsTree atm w B) := by
  set D := B + tapeBitsOf kT + 1
  set I := alciModel atm eS w B goalVal
  have hInv := alciModel_inv atm eS w B goalVal
  have hLt33 : ∀ c ∈ atmDLConcepts (compileATM atm eS) w.length B, c % 64 < 33 := by
    intro c hc
    simp only [atmDLConcepts_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, List.mem_range] at hc
    rcases hc with (((((((((((((((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨q, _, rfl⟩) | ⟨o, _, rfl⟩) | ⟨m, _, rfl⟩) |
      ⟨s, _, rfl⟩) | ⟨m, _, s, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) |
      ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, s, _, rfl⟩) |
      ⟨i, _, s, _, rfl⟩) | ⟨i, _, mv, _, rfl⟩) | ⟨mv, _, rfl⟩) | ⟨idx, _, rfl⟩
    all_goals
      simp only [cInitRoot_def, dCfg_def, dInitNode_def, dCurBit_def, dExpBit_def, dClone_def,
        dFresh_def, dExec_def, dReject_def,
        dLevel_def, dAddrBit_def, dState_def, dOut_def, dInPos_def, dCurInSym_def, cInSym_def,
          dInMove_def, dReadSym_def,
        dWriteSym_def, dMove_def, dWorkHead_def, dNextWorkHead_def, dCarry_def, dBorrow_def,
          dHeadMatch_def, dRow_def, cId_def]
      omega
  refine ⟨alciModSpec I hInv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x k p hx
    cases x with
    | main m =>
      cases m with
      | tree k0 p0 =>
        dsimp only [alciAsTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx; exact hv
      | _ => simp [alciAsTree] at hx
    | _ => simp [alciAsTree] at hx
  · intro x k p hx c hc hne
    cases x with
    | main m =>
      cases m with
      | tree k0 p0 =>
        dsimp only [alciAsTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        rw [alciModel_atm_tree_iff atm eS w B goalVal hne (hLt33 c hc)]
        exact ⟨fun h => h.2.2, fun h => ⟨hv.1, hv.2, h⟩⟩
      | _ => simp [alciAsTree] at hx
    | _ => simp [alciAsTree] at hx
  · intro x hx
    have hnot : ∀ c tag arg, c = cId tag arg → tag < 33 → tag ≠ 13 → tag ≠ 0 →
        ¬ I.interp (conceptPred c) [x] := by
      intro c tag arg hc hlt h13 h0
      have hmod : c % 64 = tag := by rw [hc]; exact cId_mod64 tag arg (by omega)
      have hne0 : c ≠ cInitRoot := fun h => h0 (by rw [← hmod, h]; decide)
      have hlt' : c % 64 < 33 := by omega
      cases x with
      | main m =>
        cases m with
        | root => simp [I, alciModel, atmGoalPred_def, conceptPred_def, hne0, hmod, h13]
        | tree k p =>
          dsimp only [alciAsTree] at hx
          split_ifs at hx with hv
          rw [alciModel_atm_tree_iff atm eS w B goalVal hne0 hlt']
          rintro ⟨hr, hlen, _⟩; exact hv ⟨hr, hlen⟩
        | _ => simp [I, alciModel, atmGoalPred_def, conceptPred_def, hne0, hlt']
      | _ => simp [I, alciModel, atmGoalPred_def, conceptPred_def, hne0, hlt']
    exact ⟨hnot dCfg 1 0 rfl (by omega) (by omega) (by omega),
      fun d => hnot (dLevel d) 3 d rfl (by omega) (by omega) (by omega),
      fun o => hnot (dOut o) 10 o rfl (by omega) (by omega) (by omega),
      fun idx => hnot (dRow idx) 23 idx rfl (by omega) (by omega) (by omega)⟩
  · intro x k p hx hlt b
    cases x with
    | main m =>
      cases m with
      | tree k0 p0 =>
        dsimp only [alciAsTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := And.intro hx.1.symm hx.2.symm
        refine ⟨.main (.tree k (p ++ [b])), ⟨.midTree k p b, ?_, ?_, ?_, ?_⟩,
          by simp [alciAsTree, hv.1]; omega⟩
        · rw [alciModel_role_S]; exact ⟨hv.1, rfl, hlt, Or.inl rfl⟩
        · have h34 := alciModel_tag_ge33 (c := alciTreeMid p.length) rfl (by omega) (by omega)
          have hneI : alciTreeMid p.length ≠ alciInitMid := by
            intro h; have := congrArg (· % 64) h
            rw [h34.2.2.2.1] at this; simp [alciInitMid_def, cId_def] at this
          simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, h34.1, h34.2.1, hneI,
            h34.2.2.2.1, h34.2.2.2.2]
          exact ⟨k, p, b, rfl, hv.1, rfl, hlt⟩
        · rw [alciModel_role_S]; exact ⟨hv.1, rfl, hlt, Or.inr rfl⟩
        · rw [alciModel_dLevel_iff]; exact ⟨k, p ++ [b], rfl, hv.1, by simp; omega, by simp⟩
      | _ => simp [alciAsTree] at hx
    | _ => simp [alciAsTree] at hx
  · intro x k p hx hlt y ⟨m, h1, h2, h3, h4⟩
    cases x with
    | main mx =>
      cases mx with
      | tree k0 p0 =>
        dsimp only [alciAsTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := And.intro hx.1.symm hx.2.symm
        have h34 := alciModel_tag_ge33 (c := alciTreeMid p.length) rfl (by omega) (by omega)
        have hneI : alciTreeMid p.length ≠ alciInitMid := by
          intro h; have := congrArg (· % 64) h
          rw [h34.2.2.2.1] at this; simp [alciInitMid_def, cId_def] at this
        have hm_eq : ∃ km pm b, m = .midTree km pm b ∧ DLATMReach atm w km ∧
            pm.length = p.length ∧ p.length < D := by
          simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, h34.1, h34.2.1, hneI,
            h34.2.2.2.1, h34.2.2.2.2] at h2
          exact h2
        obtain ⟨km, pm, b, rfl, _, hpmlen, _⟩ := hm_eq
        have h1' := (alciModel_role_S atm eS w B goalVal _ _).mp h1
        obtain ⟨_, rfl, _, hpm_eq | hpm_eq⟩ := h1'
        · subst hpm_eq
          obtain ⟨ky, py, rfl, hry, hley, hpylen⟩ :=
            (alciModel_dLevel_iff atm eS w B goalVal _ _).mp h4
          have h3' := (alciModel_role_S atm eS w B goalVal _ _).mp h3
          obtain ⟨_, hkeq, _, rfl | rfl⟩ := h3'
          · omega
          · subst hkeq
            exact ⟨b, by simp [alciAsTree, hv.1]; omega⟩
        · have : p.length = pm.length + 1 := by rw [hpm_eq]; simp
          omega
      | _ => simp [alciAsTree] at hx
    | _ => simp [alciAsTree] at hx
  · intro u k hu k' hnext
    cases u with
    | main mu =>
      cases mu with
      | tree k0 p0 =>
        dsimp only [alciAsTree] at hu
        split_ifs at hu with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := And.intro hu.1.symm hu.2.symm
        have hr' : DLATMReach atm w k' := DLATMReach.step hv.1 hnext
        refine ⟨.main (.tree k' []),
          ⟨.main (.bridge k k'),
            ⟨.midCfg1 k k', ?_, ?_, ?_, ?_⟩,
            ⟨.midCfg2 k k', ?_, ?_, ?_, ?_⟩⟩,
          by simp [alciAsTree, hr']⟩
        · rw [alciModel_role_S]; exact ⟨hv.1, rfl, hnext⟩
        · simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciCfgMid1 ≠ cInitRoot by decide,
            show ¬ (alciCfgMid1 < 33 ∨ alciCfgMid1 % 64 < 33) by decide,
            show alciCfgMid1 ≠ alciInitMid by decide,
            show alciCfgMid1 % 64 ≠ 34 by decide]
          exact ⟨k, k', rfl, hv.1, hnext⟩
        · rw [alciModel_role_S]; exact ⟨hv.1, rfl, rfl, hnext⟩
        · simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciCfgBridge ≠ cInitRoot by decide,
            show ¬ (alciCfgBridge < 33 ∨ alciCfgBridge % 64 < 33) by decide,
            show alciCfgBridge ≠ alciInitMid by decide,
            show alciCfgBridge % 64 ≠ 34 by decide,
            show alciCfgBridge ≠ alciCfgMid1 by decide]
          exact ⟨k, k', rfl, hv.1, hnext⟩
        · rw [alciModel_role_S]; exact ⟨hv.1, rfl, rfl, hnext⟩
        · simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciCfgMid2 ≠ cInitRoot by decide,
            show ¬ (alciCfgMid2 < 33 ∨ alciCfgMid2 % 64 < 33) by decide,
            show alciCfgMid2 ≠ alciInitMid by decide,
            show alciCfgMid2 % 64 ≠ 34 by decide,
            show alciCfgMid2 ≠ alciCfgMid1 by decide,
            show alciCfgMid2 ≠ alciCfgBridge by decide]
          exact ⟨k, k', rfl, hv.1, hnext⟩
        · rw [alciModel_role_S]; exact ⟨hv.1, hnext, rfl⟩
        · rw [alciModel_atm_tree_iff atm eS w B goalVal (by decide) (by decide)]
          exact ⟨hr', Nat.zero_le _, by simp [atmNodeConcept_def, dCfg_def, cId_def]⟩
      | _ => simp [alciAsTree] at hu
    | _ => simp [alciAsTree] at hu
  · intro u k hu v ⟨br, ⟨m1, h1, h2, h3, h4⟩, ⟨m2, h5, h6, h7, h8⟩⟩
    cases u with
    | main mu =>
      cases mu with
      | tree k0 p0 =>
        dsimp only [alciAsTree] at hu
        split_ifs at hu with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := And.intro hu.1.symm hu.2.symm
        have hm1 : ∃ k1 k2, m1 = .midCfg1 k1 k2 ∧
            DLATMReach atm w k1 ∧ ATMNext atm w k1 k2 := by
          simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciCfgMid1 ≠ cInitRoot by decide,
            show ¬ (alciCfgMid1 < 33 ∨ alciCfgMid1 % 64 < 33) by decide,
            show alciCfgMid1 ≠ alciInitMid by decide,
            show alciCfgMid1 % 64 ≠ 34 by decide] at h2
          exact h2
        obtain ⟨k1, k2, rfl, _, hnext⟩ := hm1
        have h1' := (alciModel_role_S atm eS w B goalVal _ _).mp h1
        obtain ⟨_, hk1, _⟩ := h1'
        rw [hk1] at h3 hnext
        have hbr : ∃ a b, br = .main (.bridge a b) ∧
            DLATMReach atm w a ∧ ATMNext atm w a b := by
          simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciCfgBridge ≠ cInitRoot by decide,
            show ¬ (alciCfgBridge < 33 ∨ alciCfgBridge % 64 < 33) by decide,
            show alciCfgBridge ≠ alciInitMid by decide,
            show alciCfgBridge % 64 ≠ 34 by decide,
            show alciCfgBridge ≠ alciCfgMid1 by decide] at h4
          exact h4
        obtain ⟨a, b, rfl, _, _⟩ := hbr
        have h3' := (alciModel_role_S atm eS w B goalVal _ _).mp h3
        obtain ⟨_, ha, hb, _⟩ := h3'
        rw [← ha, ← hb] at h5
        have hm2 : ∃ c d, m2 = .midCfg2 c d ∧
            DLATMReach atm w c ∧ ATMNext atm w c d := by
          simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciCfgMid2 ≠ cInitRoot by decide,
            show ¬ (alciCfgMid2 < 33 ∨ alciCfgMid2 % 64 < 33) by decide,
            show alciCfgMid2 ≠ alciInitMid by decide,
            show alciCfgMid2 % 64 ≠ 34 by decide,
            show alciCfgMid2 ≠ alciCfgMid1 by decide,
            show alciCfgMid2 ≠ alciCfgBridge by decide] at h6
          exact h6
        obtain ⟨c, d, rfl, _, _⟩ := hm2
        have h5' := (alciModel_role_S atm eS w B goalVal _ _).mp h5
        obtain ⟨_, hc, hd, _⟩ := h5'
        rw [hc, hd] at h7
        have h7' := (alciModel_role_S atm eS w B goalVal _ _).mp h7
        cases v with
        | main mv =>
          cases mv with
          | tree k' p' =>
            cases p' with
            | nil =>
              obtain ⟨_, _, hk'⟩ := h7'
              rw [hk']
              have hr2 : DLATMReach atm w k2 := DLATMReach.step hv.1 hnext
              exact ⟨k2, hnext, by simp [alciAsTree, hr2]⟩
            | cons _ _ => exact False.elim h7'
          | bridge _ _ =>
            simp [I, alciModel, atmGoalPred_def, conceptPred_def, dCfg_def, cInitRoot_def,
              cId_def] at h8
          | _ => exact False.elim h7'
        | _ => exact False.elim h7'
      | _ => simp [alciAsTree] at hu
    | _ => simp [alciAsTree] at hu

theorem alciModel_satisfies_state_and_tbox {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1))
    (goalVal : Prop) :
    let I := alciModel atm eS w B goalVal
    I.satisfiesState (mkATMSROIQInit w) ∧
    I.satisfiesTBox (mkALCIATMTBox (compileATM atm eS) w.length B).toTBox := by
  set D := B + tapeBitsOf kT + 1
  set I := alciModel atm eS w B goalVal
  have hInv := alciModel_inv atm eS w B goalVal
  have hSpec := alciModel_spec atm eS w B goalVal
  let asTree := alciAsTree atm w B
  constructor
  · intro a ha
    simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at ha
    rcases ha with rfl | ⟨m, hm, rfl⟩
    · simp [I, alciModel, atmGoalPred_def, conceptPred_def, cInitRoot_def]
    · have hlt3 : inputSymAt w m < 3 := by
        dsimp only [inputSymAt_def]; split_ifs <;> omega
      have hmod : cInSym m (inputSymAt w m) % 64 = 13 := cId_mod64 13 _ (by omega)
      have hdiv : cInSym m (inputSymAt w m) / 64 = 3 * m + inputSymAt w m :=
        cId_div64 13 _ (by omega)
      have hne0 : cInSym m (inputSymAt w m) ≠ cInitRoot := fun h => by rw [h] at hmod; cases hmod
      have hq3 : (3 * m + inputSymAt w m) / 3 = m := by omega
      have hr3 : (3 * m + inputSymAt w m) % 3 = inputSymAt w m := by omega
      simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq, Nat.one_ne_zero,
        and_false, ↓reduceIte, List.map_cons, List.map_nil, hne0, hmod,
        show (13 : ℕ) < 33 by decide, or_true, hdiv, hq3, hr3]
      exact ⟨trivial, hm, trivial⟩
  · rw [ALCITBox.satisfiesTBox_iff]
    refine ⟨?_, ?_⟩
    · intro g hg x hlhs
      simp only [mkALCIATMTBox_def, List.mem_append] at hg
      rcases hg with hg | hg
      · exact atmModel_satisfies_atmDLGCIs atm eS w hB hS hSB I alciMod
          (alciCfgStep I) (alciTreeStep I) asTree hSpec g hg x hlhs
      · -- Helper to unpack a tail1/tail2 V-step from a leaf `(.main (.tree k p))`
        have hTail1Step : ∀ {k p y}, p.length = D →
            alciVStep I alciTailMid1 alciTail1 (.main (.tree k p)) y →
            y = .main (.tail1 k p) := by
          intro k p y hlen ⟨m, h1, h2, h3, h4⟩
          have hm : ∃ km pm, m = .midTail1 km pm ∧ DLATMReach atm w km ∧ pm.length = D := by
            simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show alciTailMid1 ≠ cInitRoot by decide,
              show ¬ (alciTailMid1 < 33 ∨ alciTailMid1 % 64 < 33) by decide,
              show alciTailMid1 ≠ alciInitMid by decide, show alciTailMid1 % 64 ≠ 34 by decide,
              show alciTailMid1 ≠ alciCfgMid1 by decide,
              show alciTailMid1 ≠ alciCfgBridge by decide,
              show alciTailMid1 ≠ alciCfgMid2 by decide] at h2
            exact h2
          obtain ⟨km, pm, rfl, _, _⟩ := hm
          have h1' := (alciModel_role_S atm eS w B goalVal _ _).mp h1
          obtain ⟨_, rfl, rfl, _⟩ := h1'
          have hy : ∃ ky py, y = .main (.tail1 ky py) ∧ DLATMReach atm w ky ∧ py.length = D := by
            simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show alciTail1 ≠ cInitRoot by decide,
              show ¬ (alciTail1 < 33 ∨ alciTail1 % 64 < 33) by decide,
              show alciTail1 ≠ alciInitMid by decide, show alciTail1 % 64 ≠ 34 by decide,
              show alciTail1 ≠ alciCfgMid1 by decide,
              show alciTail1 ≠ alciCfgBridge by decide, show alciTail1 ≠ alciCfgMid2 by decide,
              show alciTail1 ≠ alciTailMid1 by decide] at h4
            exact h4
          obtain ⟨ky, py, rfl, _, _⟩ := hy
          have h3' := (alciModel_role_S atm eS w B goalVal _ _).mp h3
          obtain ⟨_, rfl, rfl, _⟩ := h3'
          rfl
        have hTail2Step : ∀ {k p z}, p.length = D →
            alciVStep I alciTailMid2 alciTail2 (.main (.tail1 k p)) z →
            z = .main (.tail2 k p) := by
          intro k p z hlen ⟨m, h1, h2, h3, h4⟩
          have hm : ∃ km pm, m = .midTail2 km pm ∧ DLATMReach atm w km ∧ pm.length = D := by
            simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show alciTailMid2 ≠ cInitRoot by decide,
              show ¬ (alciTailMid2 < 33 ∨ alciTailMid2 % 64 < 33) by decide,
              show alciTailMid2 ≠ alciInitMid by decide, show alciTailMid2 % 64 ≠ 34 by decide,
              show alciTailMid2 ≠ alciCfgMid1 by decide,
              show alciTailMid2 ≠ alciCfgBridge by decide,
              show alciTailMid2 ≠ alciCfgMid2 by decide,
              show alciTailMid2 ≠ alciTailMid1 by decide,
              show alciTailMid2 ≠ alciTail1 by decide] at h2
            exact h2
          obtain ⟨km, pm, rfl, _, _⟩ := hm
          have h1' := (alciModel_role_S atm eS w B goalVal _ _).mp h1
          obtain ⟨_, rfl, rfl, _⟩ := h1'
          have hz : ∃ kz pz, z = .main (.tail2 kz pz) ∧ DLATMReach atm w kz ∧ pz.length = D := by
            simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show alciTail2 ≠ cInitRoot by decide,
              show ¬ (alciTail2 < 33 ∨ alciTail2 % 64 < 33) by decide,
              show alciTail2 ≠ alciInitMid by decide, show alciTail2 % 64 ≠ 34 by decide,
              show alciTail2 ≠ alciCfgMid1 by decide,
              show alciTail2 ≠ alciCfgBridge by decide, show alciTail2 ≠ alciCfgMid2 by decide,
              show alciTail2 ≠ alciTailMid1 by decide, show alciTail2 ≠ alciTail1 by decide,
              show alciTail2 ≠ alciTailMid2 by decide] at h4
            exact h4
          obtain ⟨kz, pz, rfl, _, _⟩ := hz
          have h3' := (alciModel_role_S atm eS w B goalVal _ _).mp h3
          obtain ⟨_, rfl, rfl, _⟩ := h3'
          rfl
        simp only [alciExtraGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_map, List.mem_range] at hg
        rcases hg with ((rfl | rfl | rfl | rfl) | ⟨m, hm, s, hs, rfl⟩) |
          ⟨d, hd, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
          dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3,
            DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7,
            DLConcept.eval_eq8] at hlhs ⊢
        · have hx : x = .main .root := by
            simpa [I, alciModel, atmGoalPred_def, conceptPred_def] using hlhs
          subst hx
          rw [alciVEx_eval_iff I hInv]
          refine ⟨.main (.tree ([], none) []), ⟨.midInit, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [alciModel_role_S]; trivial
          · simp [I, alciModel, atmGoalPred_def, conceptPred_def, alciInitMid_def, cInitRoot_def,
              cId_def]
          · rw [alciModel_role_S]; trivial
          · rw [alciModel_atm_tree_iff atm eS w B goalVal (by decide) (by decide)]
            exact ⟨DLATMReach.init, Nat.zero_le _, by simp [atmNodeConcept_def, dCfg_def, cId_def]⟩
          · dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3,
              DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7,
              DLConcept.eval_eq8]
            rw [alciModel_atm_tree_iff atm eS w B goalVal (by decide) (by decide)]
            exact ⟨DLATMReach.init, Nat.zero_le _, by simp [atmNodeConcept_def, dInitNode_def,
              cId_def]⟩
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs
          rw [alciVEx_eval_iff I hInv]
          refine ⟨.main (.tail1 k p), ⟨.midTail1 k p, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [alciModel_role_S]; exact ⟨hr, rfl, rfl, hlen⟩
          · simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show alciTailMid1 ≠ cInitRoot by decide,
              show ¬ (alciTailMid1 < 33 ∨ alciTailMid1 % 64 < 33) by decide,
              show alciTailMid1 ≠ alciInitMid by decide, show alciTailMid1 % 64 ≠ 34 by decide,
              show alciTailMid1 ≠ alciCfgMid1 by decide,
              show alciTailMid1 ≠ alciCfgBridge by decide,
              show alciTailMid1 ≠ alciCfgMid2 by decide]
            exact ⟨k, p, rfl, hr, hlen⟩
          · rw [alciModel_role_S]; exact ⟨hr, rfl, rfl, hlen⟩
          · simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show alciTail1 ≠ cInitRoot by decide,
              show ¬ (alciTail1 < 33 ∨ alciTail1 % 64 < 33) by decide,
              show alciTail1 ≠ alciInitMid by decide, show alciTail1 % 64 ≠ 34 by decide,
              show alciTail1 ≠ alciCfgMid1 by decide,
              show alciTail1 ≠ alciCfgBridge by decide, show alciTail1 ≠ alciCfgMid2 by decide,
              show alciTail1 ≠ alciTailMid1 by decide]
            exact ⟨k, p, rfl, hr, hlen⟩
          · rw [alciVEx_eval_iff I hInv]
            refine ⟨.main (.tail2 k p), ⟨.midTail2 k p, ?_, ?_, ?_, ?_⟩, trivial⟩
            · rw [alciModel_role_S]; exact ⟨hr, rfl, rfl, hlen⟩
            · simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
                Nat.one_ne_zero,
                and_false, ↓reduceIte, show alciTailMid2 ≠ cInitRoot by decide,
                show ¬ (alciTailMid2 < 33 ∨ alciTailMid2 % 64 < 33) by decide,
                show alciTailMid2 ≠ alciInitMid by decide, show alciTailMid2 % 64 ≠ 34 by decide,
                show alciTailMid2 ≠ alciCfgMid1 by decide,
                show alciTailMid2 ≠ alciCfgBridge by decide,
                show alciTailMid2 ≠ alciCfgMid2 by decide,
                show alciTailMid2 ≠ alciTailMid1 by decide,
                show alciTailMid2 ≠ alciTail1 by decide]
              exact ⟨k, p, rfl, hr, hlen⟩
            · rw [alciModel_role_S]; exact ⟨hr, rfl, rfl, hlen⟩
            · simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
                Nat.one_ne_zero,
                and_false, ↓reduceIte, show alciTail2 ≠ cInitRoot by decide,
                show ¬ (alciTail2 < 33 ∨ alciTail2 % 64 < 33) by decide,
                show alciTail2 ≠ alciInitMid by decide, show alciTail2 % 64 ≠ 34 by decide,
                show alciTail2 ≠ alciCfgMid1 by decide,
                show alciTail2 ≠ alciCfgBridge by decide, show alciTail2 ≠ alciCfgMid2 by decide,
                show alciTail2 ≠ alciTailMid1 by decide, show alciTail2 ≠ alciTail1 by decide,
                show alciTail2 ≠ alciTailMid2 by decide]
              exact ⟨k, p, rfl, hr, hlen⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ :=
            (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hcb : cfgLeafBit (atmCfgOf atm w k.1) B p = false := by
            cases hb : cfgLeafBit (atmCfgOf atm w k.1) B p
            · rfl
            · exfalso; apply hlhs.2
              rw [alciModel_atm_tree_iff atm eS w B goalVal (by decide) (by decide)]
              exact ⟨hr, hle, by simp [atmNodeConcept_def, dCurBit_def, cId_def, hlen, hb, D]⟩
          simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciNotCurBit ≠ cInitRoot by decide,
            show ¬ (alciNotCurBit < 33 ∨ alciNotCurBit % 64 < 33) by decide,
            show alciNotCurBit ≠ alciInitMid by decide, show alciNotCurBit % 64 ≠ 34 by decide,
            show alciNotCurBit ≠ alciCfgMid1 by decide,
            show alciNotCurBit ≠ alciCfgBridge by decide,
            show alciNotCurBit ≠ alciCfgMid2 by decide, show alciNotCurBit ≠ alciTailMid1 by decide,
            show alciNotCurBit ≠ alciTail1 by decide, show alciNotCurBit ≠ alciTailMid2 by decide,
            show alciNotCurBit ≠ alciTail2 by decide]
          exact ⟨k, p, rfl, hr, hlen, hcb⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ :=
            (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have heb : atmExpBit atm w B k p = false := by
            cases hb : atmExpBit atm w B k p
            · rfl
            · exfalso; apply hlhs.2
              rw [alciModel_atm_tree_iff atm eS w B goalVal (by decide) (by decide)]
              exact ⟨hr, hle, by simp [atmNodeConcept_def, dExpBit_def, cId_def, hlen, hb, D]⟩
          simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show alciNotExpBit ≠ cInitRoot by decide,
            show ¬ (alciNotExpBit < 33 ∨ alciNotExpBit % 64 < 33) by decide,
            show alciNotExpBit ≠ alciInitMid by decide, show alciNotExpBit % 64 ≠ 34 by decide,
            show alciNotExpBit ≠ alciCfgMid1 by decide,
            show alciNotExpBit ≠ alciCfgBridge by decide,
            show alciNotExpBit ≠ alciCfgMid2 by decide, show alciNotExpBit ≠ alciTailMid1 by decide,
            show alciNotExpBit ≠ alciTail1 by decide, show alciNotExpBit ≠ alciTailMid2 by decide,
            show alciNotExpBit ≠ alciTail2 by decide, show alciNotExpBit ≠ alciNotCurBit by decide]
          exact ⟨k, p, rfl, hr, hlen, heb⟩
        · have hx : x = .main .root := by
            simpa [I, alciModel, atmGoalPred_def, conceptPred_def] using hlhs.1
          subst hx
          have hmodI : cInSym m s % 64 = 13 := cId_mod64 13 _ (by omega)
          have hdivI : cInSym m s / 64 = 3 * m + s := cId_div64 13 _ (by omega)
          have hq3 : (3 * m + s) / 3 = m := by omega
          have hr3 : (3 * m + s) % 3 = s := by omega
          have hne0 : cInSym m s ≠ cInitRoot := fun h => by rw [h] at hmodI; cases hmodI
          have hsym : s = inputSymAt w m := by
            have h2 := hlhs.2
            simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, hne0, hmodI, show (13 : ℕ) < 33 by decide, or_true, hdivI,
              hq3, hr3] at h2
            exact h2.2.2
          rw [alciVAll_eval_iff I hInv]
          rintro y ⟨mid, h1, h2, h3, h4⟩
          have hmid : mid = .midInit := by
            simp only [I, alciModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show alciInitMid ≠ cInitRoot by decide,
              show ¬ (alciInitMid < 33 ∨ alciInitMid % 64 < 33) by decide] at h2
            exact h2
          subst hmid
          have h3' := (alciModel_role_S atm eS w B goalVal _ _).mp h3
          cases y with
          | main my =>
            cases my with
            | root =>
              simp [I, alciModel, atmGoalPred_def, conceptPred_def, dCfg_def, cInitRoot_def,
                cId_def] at h4
            | tree k p =>
              cases k with
              | mk cs md =>
                cases cs with
                | nil =>
                  cases md with
                  | none =>
                    cases p with
                    | nil =>
                      dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3,
                        DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
                        DLConcept.eval_eq7, DLConcept.eval_eq8]
                      rw [alciModel_atm_tree_iff atm eS w B goalVal hne0 (by omega)]
                      refine ⟨DLATMReach.init, Nat.zero_le _, ?_⟩
                      simp only [atmNodeConcept_def, hmodI, hdivI, hq3, hr3]
                      exact ⟨trivial, hm, hsym⟩
                    | cons _ _ => exact False.elim h3'
                  | some _ => exact False.elim h3'
                | cons _ _ => exact False.elim h3'
            | _ => exact False.elim h3'
          | _ => exact False.elim h3'
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have haddr := (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mp hlhs.2
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy]
          exact (alciModel_marker_iff atm eS w B goalVal d _).1.mpr
            ⟨k, p, hr, hlen, Or.inl ⟨rfl, haddr.2.2.2⟩⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ :=
            (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hdD : d < D := by simp only [compileATM_def] at hd; exact hd
          have hpf : p.getD d false = false := by
            cases hb : p.getD d false
            · rfl
            · exfalso; apply hlhs.2
              exact (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mpr
                ⟨hr, hle, by omega, hb⟩
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy, alciVAll_eval_iff I hInv]; intro z hz
          rw [hTail2Step hlen hz]
          exact (alciModel_marker_iff atm eS w B goalVal d _).1.mpr
            ⟨k, p, hr, hlen, Or.inr ⟨rfl, hpf⟩⟩
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have haddr := (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mp hlhs.2
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy, alciVAll_eval_iff I hInv]; intro z hz
          rw [hTail2Step hlen hz]
          exact (alciModel_marker_iff atm eS w B goalVal d _).2.1.mpr
            ⟨k, p, hr, hlen, Or.inl ⟨rfl, haddr.2.2.2⟩⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ :=
            (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hdD : d < D := by simp only [compileATM_def] at hd; exact hd
          have hpf : p.getD d false = false := by
            cases hb : p.getD d false
            · rfl
            · exfalso; apply hlhs.2
              exact (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mpr
                ⟨hr, hle, by omega, hb⟩
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy]
          exact (alciModel_marker_iff atm eS w B goalVal d _).2.1.mpr
            ⟨k, p, hr, hlen, Or.inr ⟨rfl, hpf⟩⟩
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have haddr := (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mp hlhs.2
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy, alciVAll_eval_iff I hInv]; intro z hz
          rw [hTail2Step hlen hz]
          exact (alciModel_marker_iff atm eS w B goalVal d _).2.2.1.mpr
            ⟨k, p, hr, hlen, Or.inl ⟨rfl, haddr.2.2.2⟩⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ :=
            (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hdD : d < D := by simp only [compileATM_def] at hd; exact hd
          have hpf : p.getD d false = false := by
            cases hb : p.getD d false
            · rfl
            · exfalso; apply hlhs.2
              exact (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mpr
                ⟨hr, hle, by omega, hb⟩
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy]
          exact (alciModel_marker_iff atm eS w B goalVal d _).2.2.1.mpr
            ⟨k, p, hr, hlen, Or.inr ⟨rfl, hpf⟩⟩
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have haddr := (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mp hlhs.2
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy]
          exact (alciModel_marker_iff atm eS w B goalVal d _).2.2.2.mpr
            ⟨k, p, hr, hlen, Or.inl ⟨rfl, haddr.2.2.2⟩⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ :=
            (alciModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hdD : d < D := by simp only [compileATM_def] at hd; exact hd
          have hpf : p.getD d false = false := by
            cases hb : p.getD d false
            · rfl
            · exfalso; apply hlhs.2
              exact (alciModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mpr
                ⟨hr, hle, by omega, hb⟩
          rw [alciVAll_eval_iff I hInv]; intro y hy
          rw [hTail1Step hlen hy, alciVAll_eval_iff I hInv]; intro z hz
          rw [hTail2Step hlen hz]
          exact (alciModel_marker_iff atm eS w B goalVal d _).2.2.2.mpr
            ⟨k, p, hr, hlen, Or.inr ⟨rfl, hpf⟩⟩
    · intro r hr x y hxy
      simp only [mkALCIATMTBox_def, alciRoles_def, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hInv x y).mp hxy
      · rw [show invRole alciSInv = alciS from invRole_invRole alciS]
        exact (hInv y x).mpr hxy

theorem lcpLen_eq2 :
    ∀ {α : Type*} [DecidableEq α] (x : List α),
      (x = [] → False) → lcpLen x [] = 0 :=
  lcpLen.eq_2

theorem alciMainPath_eq1 {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) :
    alciMainPath atm w ALCIMain.root = [] := rfl

theorem alciMainPath_eq2 {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k : ATMCfgKey) (p : List Bool) :
    alciMainPath atm w (ALCIMain.tree k p) =
        atmKeyPath atm w k ++ List.map ALCIStep.bit p :=
  rfl

theorem alciMainPath_eq3 {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k k' : ATMCfgKey) :
    alciMainPath atm w (ALCIMain.bridge k k') =
        atmKeyPath atm w k ++ [ALCIStep.cfgBridge k'] :=
  rfl

theorem alciMainPath_eq4 {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k : ATMCfgKey) (p : List Bool) :
    alciMainPath atm w (ALCIMain.tail1 k p) =
        atmKeyPath atm w k ++ List.map ALCIStep.bit p ++ [ALCIStep.t1] :=
  rfl

theorem alciMainPath_eq5 {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k : ATMCfgKey) (p : List Bool) :
    alciMainPath atm w (ALCIMain.tail2 k p) =
        atmKeyPath atm w k ++ List.map ALCIStep.bit p ++ [ALCIStep.t1, ALCIStep.t2] :=
  rfl

theorem alciModel_def {kT numStates : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (eS : QState ≃ Fin numStates) (w : List Bool) (B : ℕ) (goalVal : Prop) :
    alciModel atm eS w B goalVal = (
  let D := B + tapeBitsOf kT + 1
  { const := fun _ => .main .root
    interp := fun pred args =>
      if pred = atmGoalPred then args = [] ∧ goalVal
      else if pred.arity = 1 then
        match args with
        | [x] =>
          if pred.id = cInitRoot then x = .main .root
          else if pred.id < 33 ∨ pred.id % 64 < 33 then
            match x with
            | .main .root =>
              pred.id % 64 = 13 ∧
              let m := (pred.id / 64) / 3
              let s := (pred.id / 64) % 3
              m < w.length + 2 ∧ s = inputSymAt w m
            | .main (.tree k p) =>
              DLATMReach atm w k ∧ p.length ≤ D ∧ atmNodeConcept atm eS w B k p pred.id
            | _ => False
          else if pred.id = alciInitMid then x = .midInit
          else if pred.id % 64 = 34 then
            let d := pred.id / 64
            ∃ k p b, x = .midTree k p b ∧ DLATMReach atm w k ∧ p.length = d ∧ d < D
          else if pred.id = alciCfgMid1 then
            ∃ k1 k2, x = .midCfg1 k1 k2 ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2
          else if pred.id = alciCfgBridge then
            ∃ k1 k2, x = .main (.bridge k1 k2) ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2
          else if pred.id = alciCfgMid2 then
            ∃ k1 k2, x = .midCfg2 k1 k2 ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2
          else if pred.id = alciTailMid1 then
            ∃ k p, x = .midTail1 k p ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciTail1 then
            ∃ k p, x = .main (.tail1 k p) ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciTailMid2 then
            ∃ k p, x = .midTail2 k p ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciTail2 then
            ∃ k p, x = .main (.tail2 k p) ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = alciNotCurBit then
            ∃ k p, x = .main (.tree k p) ∧ DLATMReach atm w k ∧ p.length = D ∧
              cfgLeafBit (atmCfgOf atm w k.1) B p = false
          else if pred.id = alciNotExpBit then
            ∃ k p, x = .main (.tree k p) ∧ DLATMReach atm w k ∧ p.length = D ∧
              atmExpBit atm w B k p = false
          else if pred.id % 64 = 44 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail1 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail2 k p) ∧ p.getD d false = false))
          else if pred.id % 64 = 45 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail2 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail1 k p) ∧ p.getD d false = false))
          else if pred.id % 64 = 46 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail2 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail1 k p) ∧ p.getD d false = false))
          else if pred.id % 64 = 47 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .main (.tail1 k p) ∧ p.getD d false = true) ∨
               (x = .main (.tail2 k p) ∧ p.getD d false = false))
          else False
        | _ => False
      else if pred.arity = 2 then
        match args with
        | [x, y] =>
          if pred.id = alciS then alciSEdge atm w D x y
          else if pred.id = alciSInv then alciSEdge atm w D y x
          else False
        | _ => False
      else False }
) := rfl

theorem lcpLen_eq1 {α : Type*} [DecidableEq α] (x : List α) :
    lcpLen [] x = 0 := rfl

theorem lcpLen_eq3 {α : Type*} [DecidableEq α] (a : α) (as : List α) (b : α) (bs : List α) :
    lcpLen (a :: as) (b :: bs) = if a = b then 1 + lcpLen as bs else 0 := rfl

theorem listDist_def {α : Type*} [DecidableEq α] (p q : List α) :
    listDist p q = p.length + q.length - 2 * lcpLen p q := rfl

end Papers.arxiv_2203_09361
