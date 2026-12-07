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
public import Papers.arxiv_2203_09361.HornSROIQParse
import Mathlib.Tactic.Linarith

/-!
# Regular Role NFAs for Horn-SROIQ

This module implements the rank-inductive Thompson NFA construction `buildRoleNFAs` for regular
Horn-$\mathcal{SROIQ}$ RBoxes, proving inverse duality, `roleSub` and `roleChains` closure,
model soundness, simple-role invariance, and single-exponential state-count bounds.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Regular Role NFA Construction (`buildRoleNFAs`) -/

/-- Swap states `0` and `1`, leaving all states `≥ 2` unchanged. -/
@[expose]
def swap01 (q : ℕ) : ℕ :=
  if q = 0 then 1 else if q = 1 then 0 else q

theorem swap01_swap01 (q : ℕ) : swap01 (swap01 q) = q := by
  unfold swap01; by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> simp [h0, h1]

theorem swap01_lt {q n : ℕ} (hn : 2 ≤ n) (hq : q < n) : swap01 q < n := by
  unfold swap01; split_ifs <;> omega

theorem invWord_append (w₁ w₂ : List ℕ) : invWord (w₁ ++ w₂) = invWord w₂ ++ invWord w₁ := by
  simp [invWord_def, List.map_append, List.reverse_append]

/-- Reverse and role-invert a `RoleNFA` (accepting `invWord w` iff `A` accepts `w`). -/
@[expose]
def revNFA (A : RoleNFA) : RoleNFA :=
  ⟨A.numStates, A.edges.map fun e => (swap01 e.2.2, e.2.1.map invRole, swap01 e.1)⟩

theorem revNFA_wellFormed {A : RoleNFA} (h : A.WellFormed) : (revNFA A).WellFormed := by
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have := h.2 e' he'
  exact ⟨swap01_lt h.1 this.2, swap01_lt h.1 this.1⟩

theorem revNFA_steps {A : RoleNFA} {q₁ q₂ : ℕ} {w : List ℕ}
    (h : RoleNFA.Steps A.edges q₁ w q₂) :
    RoleNFA.Steps (revNFA A).edges (swap01 q₂) (invWord w) (swap01 q₁) := by
  induction h with
  | refl q => exact RoleNFA.Steps.refl _
  | eps he _ ih =>
    simpa using ih.trans (RoleNFA.Steps.eps
      (List.mem_map.mpr ⟨(_, none, _), he, rfl⟩) (RoleNFA.Steps.refl _))
  | role hr _ ih =>
    simp only [invWord_def, List.map_cons, List.reverse_cons]
    exact ih.trans (RoleNFA.Steps.role
      (List.mem_map.mpr ⟨(_, some _, _), hr, rfl⟩) (RoleNFA.Steps.refl _))

theorem revNFA_revNFA (A : RoleNFA) : revNFA (revNFA A) = A := by
  rcases A with ⟨n, es⟩
  simp only [revNFA, List.map_map]
  congr 1
  have hfun : (fun e : ℕ × Option ℕ × ℕ =>
      (swap01 (swap01 e.1), (e.2.1.map invRole).map invRole, swap01 (swap01 e.2.2))) = id := by
    funext ⟨a, l, b⟩
    simp only [id_eq, swap01_swap01, Option.map_map]
    cases l <;> simp [invRole_invRole]
  exact (List.map_congr_left fun e _ => congrFun hfun e).trans (List.map_id es)

theorem revNFA_accepts_iff (A : RoleNFA) (w : List ℕ) :
    (revNFA A).Accepts w ↔ A.Accepts (invWord w) := by
  constructor
  · intro h
    have h' := revNFA_steps h
    rw [revNFA_revNFA] at h'
    simpa [RoleNFA.Accepts_def, swap01] using h'
  · intro h
    have h' := revNFA_steps h
    rw [invWord_invWord] at h'
    simpa [RoleNFA.Accepts_def, swap01] using h'

/-- Minimal 2-state NFA recognizing `{[r]}`. -/
@[expose]
def singleRoleNFA (r : ℕ) : RoleNFA :=
  ⟨2, [(0, some r, 1)]⟩

theorem singleRoleNFA_wellFormed (r : ℕ) : (singleRoleNFA r).WellFormed := by
  refine ⟨le_rfl, fun e he => ?_⟩
  simp only [singleRoleNFA, List.mem_singleton] at he; subst he; simp [singleRoleNFA]

theorem singleRoleNFA_accepts_iff (r : ℕ) (w : List ℕ) :
    (singleRoleNFA r).Accepts w ↔ w = [r] := by
  constructor
  · intro h
    dsimp only [RoleNFA.Accepts_def] at h
    cases h with
    | eps he => simp [singleRoleNFA] at he
    | role hr hrest =>
      simp only [singleRoleNFA, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hr
      obtain ⟨_, rfl, rfl⟩ := hr
      cases hrest with
      | refl => rfl
      | eps he => simp [singleRoleNFA] at he
      | role hr2 => simp [singleRoleNFA] at hr2
  · rintro rfl
    exact RoleNFA.Steps.role (by simp [singleRoleNFA]) (RoleNFA.Steps.refl 1)

theorem RoleNFA.steps_glue_sub {acc sub : RoleNFA} {src dst : ℕ} {w : List ℕ}
    (h : sub.Accepts w) :
    RoleNFA.Steps (acc.glue sub src dst).edges src w dst := by
  have h1 : (src, none, acc.numStates) ∈ (acc.glue sub src dst).edges := by
    simp [RoleNFA.glue_def]
  have h2 : (acc.numStates + 1, none, dst) ∈ (acc.glue sub src dst).edges := by
    simp [RoleNFA.glue_def]
  have hsub : ∀ e ∈ shiftEdges acc.numStates sub.edges, e ∈ (acc.glue sub src dst).edges := by
    intro e he; simp [RoleNFA.glue_def, he]
  have hmid := (steps_shiftEdges (off := acc.numStates) h).mono hsub
  simp only [Nat.zero_add, Nat.add_comm 1 acc.numStates] at hmid
  exact RoleNFA.Steps.eps h1
    (by simpa using hmid.trans (RoleNFA.Steps.eps h2 (RoleNFA.Steps.refl dst)))

theorem RoleNFA.steps_glueSeq_sub {acc sub₁ sub₂ : RoleNFA} {src dst : ℕ} {w₁ w₂ : List ℕ}
    (h₁ : sub₁.Accepts w₁) (h₂ : sub₂.Accepts w₂) :
    RoleNFA.Steps (acc.glueSeq sub₁ sub₂ src dst).edges src (w₁ ++ w₂) dst := by
  let o₁ := acc.numStates
  let o₂ := o₁ + sub₁.numStates
  have he1 : (src, none, o₁) ∈ (acc.glueSeq sub₁ sub₂ src dst).edges := by
    simp [RoleNFA.glueSeq_def, o₁]
  have he2 : (o₁ + 1, none, o₂) ∈ (acc.glueSeq sub₁ sub₂ src dst).edges := by
    simp [RoleNFA.glueSeq_def, o₁, o₂]
  have he3 : (o₂ + 1, none, dst) ∈ (acc.glueSeq sub₁ sub₂ src dst).edges := by
    simp [RoleNFA.glueSeq_def, o₁, o₂]
  have hs1 : ∀ e ∈ shiftEdges o₁ sub₁.edges, e ∈ (acc.glueSeq sub₁ sub₂ src dst).edges := by
    intro e he; simp [RoleNFA.glueSeq_def, o₁, he]
  have hs2 : ∀ e ∈ shiftEdges o₂ sub₂.edges, e ∈ (acc.glueSeq sub₁ sub₂ src dst).edges := by
    intro e he; simp [RoleNFA.glueSeq_def, o₁, o₂, he]
  have hm1 := (steps_shiftEdges (off := o₁) h₁).mono hs1
  have hm2 := (steps_shiftEdges (off := o₂) h₂).mono hs2
  simp only [Nat.zero_add, Nat.add_comm 1 o₁, Nat.add_comm 1 o₂] at hm1 hm2
  exact RoleNFA.Steps.eps he1
    (hm1.trans (RoleNFA.Steps.eps he2
      (by simpa using hm2.trans (RoleNFA.Steps.eps he3 (RoleNFA.Steps.refl dst)))))

/-- Helper: build the base (rank-decreasing) NFA for an even role `e` of rank `k`, given lower-rank
NFAs `prev`. -/
@[expose]
def buildBaseEvenNFA (T : HornSROIQTBox) (rank : ℕ → ℕ) (k : ℕ)
    (prev : ℕ → RoleNFA) (e : ℕ) : RoleNFA :=
  let a0 : RoleNFA := singleRoleNFA e
  let a1 : RoleNFA := T.base.axioms.foldl (fun acc ax =>
    match ax with
    | .roleSub s t =>
        if t == e && decide (rank s < k) then acc.glue (prev s) 0 1
        else if t == invRole e && decide (rank s < k) then acc.glue (revNFA (prev s)) 0 1
        else acc
    | _ => acc) a0
  T.roleChains.foldl (fun acc c =>
    let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
    if t == e && decide (rank r₁ < k) && decide (rank r₂ < k) then
      acc.glueSeq (prev r₁) (prev r₂) 0 1
    else if t == invRole e && decide (rank r₁ < k) && decide (rank r₂ < k) then
      acc.glueSeq (revNFA (prev r₂)) (revNFA (prev r₁)) 0 1
    else acc) a1

/-- Build the NFA for an even role `e` of rank `k` from lower-rank NFAs `prev`. -/
@[expose]
def buildEvenNFA (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (k : ℕ)
    (prev : ℕ → RoleNFA) (e : ℕ) : RoleNFA :=
  let base := buildBaseEvenNFA T rank k prev e
  let isSym := T.base.axioms.contains (.roleSub (invRole e) e) ||
               T.base.axioms.contains (.roleSub e (invRole e))
  let isTrans := T.roleChains.contains (e, e, e) ||
                 T.roleChains.contains (invRole e, invRole e, invRole e)
  let a1 := if isSym then base.glue (revNFA base) 0 1 else base
  let a2 := if isSym then a1
    else if dir e then
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₁ == e && decide (rank r₂ < k) then acc.glue (prev r₂) 1 1
        else if t == invRole e && r₂ == invRole e && decide (rank r₁ < k) then
          acc.glue (revNFA (prev r₁)) 1 1
        else acc) a1
    else
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₂ == e && decide (rank r₁ < k) then acc.glue (prev r₁) 0 0
        else if t == invRole e && r₁ == invRole e && decide (rank r₂ < k) then
          acc.glue (revNFA (prev r₂)) 0 0
        else acc) a1
  if isTrans then ⟨a2.numStates, (1, none, 0) :: a2.edges⟩ else a2

/-- Rank-inductive NFA family for all roles of rank `< k`. -/
@[expose]
def buildRoleNFAsUpTo (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) :
    ℕ → ℕ → RoleNFA
  | 0, r => singleRoleNFA r
  | k + 1, r =>
      let prev := buildRoleNFAsUpTo T rank dir k
      if r ∈ T.base.roles then
        if rank r < k then prev r
        else if rank r = k then
          if r % 2 = 0 then buildEvenNFA T rank dir k prev r
          else revNFA (buildEvenNFA T rank dir k prev (invRole r))
        else singleRoleNFA r
      else singleRoleNFA r

/-- Complete regular role NFA family for `T` with rank bound `B` (all roles have `rank r < B`). -/
@[expose]
def buildRoleNFAs (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ) (r : ℕ) :
    RoleNFA :=
  buildRoleNFAsUpTo T rank dir B r

/-! ### Structural Soundness and Completeness of `buildRoleNFAs` -/

/-- A `RoleNFA` is sound relative to a role relation `R₀` and target `E` if all edges use roles in
`T.base.roles` and every run `0 → 1` preserves `E`. We use a stronger compositional invariant
tracking `RoleWalk` soundness of every glued sub-NFA. -/
theorem steps_glue_decomp {acc sub : RoleNFA} {src dst : ℕ}
    (hacc : acc.WellFormed) (_hsub : sub.WellFormed)
    (hsrc : src < acc.numStates) (hdst : dst < acc.numStates)
    {P : ℕ → List ℕ → ℕ → Prop}
    (hrefl : ∀ q < acc.numStates, P q [] q)
    (htrans : ∀ q₁ q₂ q₃ w₁ w₂, P q₁ w₁ q₂ → P q₂ w₂ q₃ → P q₁ (w₁ ++ w₂) q₃)
    (haccE : ∀ e ∈ acc.edges, match e.2.1 with
      | none => P e.1 [] e.2.2
      | some r => P e.1 [r] e.2.2)
    (hsubP : ∀ w, sub.Accepts w → P src w dst)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < acc.numStates) (hq₂ : q₂ < acc.numStates) {w : List ℕ}
    (h : RoleNFA.Steps (acc.glue sub src dst).edges q₁ w q₂) :
    P q₁ w q₂ := by
  let off := acc.numStates
  -- Track whether we are inside `acc` (`q < off`) or inside `sub` (`q = off + s`, `s <
  -- sub.numStates`)
  have hgen : ∀ q₁ w q₂, RoleNFA.Steps (acc.glue sub src dst).edges q₁ w q₂ →
      (q₁ < off → q₂ < off → P q₁ w q₂) ∧
      (∀ s₁, q₁ = off + s₁ → q₂ < off →
        ∃ w₁ w₂, w = w₁ ++ w₂ ∧ RoleNFA.Steps sub.edges s₁ w₁ 1 ∧ P dst w₂ q₂) := by
    intro q₁ w q₂ hst
    induction hst with
    | refl q =>
      refine ⟨fun hq _ => hrefl q hq, fun s₁ hs₁ hlt => by omega⟩
    | @eps q₁ q₂ q₃ w he hrest ih =>
      simp only [RoleNFA.glue_def, shiftEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map] at he
      rcases he with (he | (he | he)) | ⟨⟨a, l, b⟩, he', heq⟩
      · have hq2 := (hacc.2 _ he).2
        refine ⟨fun _ hq3 => ?_, fun s₁ hs₁ _ => by have := (hacc.2 _ he).1; omega⟩
        have hstep := haccE _ he
        simpa using htrans _ _ _ [] w hstep (ih.1 hq2 hq3)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, _, rfl⟩ := he
        refine ⟨fun _ hq3 => ?_, fun s₁ hs₁ _ => by omega⟩
        obtain ⟨w₁, w₂, rfl, hsub1, hp2⟩ := ih.2 0 (by omega) hq3
        exact htrans _ _ _ w₁ w₂ (hsubP w₁ hsub1) hp2
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, _, rfl⟩ := he
        refine ⟨fun hlt _ => by omega, fun s₁ hs₁ hq3 => ?_⟩
        have hs1 : s₁ = 1 := by omega
        subst hs1
        exact ⟨[], w, rfl, RoleNFA.Steps.refl 1, ih.1 hdst hq3⟩
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, hl, rfl⟩ := heq
        cases l with
        | some _ => simp at hl
        | none =>
          refine ⟨fun hlt _ => by omega, fun s₁ hs₁ hq3 => ?_⟩
          have ha : a = s₁ := by omega
          subst ha
          obtain ⟨w₁, w₂, rfl, hsub1, hp2⟩ := ih.2 b (by omega) hq3
          exact ⟨w₁, w₂, rfl, RoleNFA.Steps.eps he' hsub1, hp2⟩
    | @role q₁ q₂ q₃ r w hr hrest ih =>
      simp only [RoleNFA.glue_def, shiftEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map] at hr
      rcases hr with (hr | (hr | hr)) | ⟨⟨a, l, b⟩, hr', heq⟩
      · have hq2 := (hacc.2 _ hr).2
        refine ⟨fun _ hq3 => ?_, fun s₁ hs₁ _ => by have := (hacc.2 _ hr).1; omega⟩
        have hstep := haccE _ hr
        simpa using htrans _ _ _ [r] w hstep (ih.1 hq2 hq3)
      · simp at hr
      · simp at hr
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, hl, rfl⟩ := heq
        cases l with
        | none => simp at hl
        | some r' =>
          simp only [Option.some.injEq] at hl; subst hl
          refine ⟨fun hlt _ => by omega, fun s₁ hs₁ hq3 => ?_⟩
          have ha : a = s₁ := by omega
          subst ha
          obtain ⟨w₁, w₂, rfl, hsub1, hp2⟩ := ih.2 b (by omega) hq3
          exact ⟨r' :: w₁, w₂, rfl, RoleNFA.Steps.role hr' hsub1, hp2⟩
  exact (hgen q₁ w q₂ h).1 hq₁ hq₂

/-- Analogous decomposition lemma for `RoleNFA.glueSeq`. -/
theorem steps_glueSeq_decomp {acc sub₁ sub₂ : RoleNFA} {src dst : ℕ}
    (hacc : acc.WellFormed) (h₁ : sub₁.WellFormed) (h₂ : sub₂.WellFormed)
    (hsrc : src < acc.numStates) (hdst : dst < acc.numStates)
    {P : ℕ → List ℕ → ℕ → Prop}
    (hrefl : ∀ q < acc.numStates, P q [] q)
    (htrans : ∀ q₁ q₂ q₃ w₁ w₂, P q₁ w₁ q₂ → P q₂ w₂ q₃ → P q₁ (w₁ ++ w₂) q₃)
    (haccE : ∀ e ∈ acc.edges, match e.2.1 with
      | none => P e.1 [] e.2.2
      | some r => P e.1 [r] e.2.2)
    (hsubP : ∀ w₁ w₂, sub₁.Accepts w₁ → sub₂.Accepts w₂ → P src (w₁ ++ w₂) dst)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < acc.numStates) (hq₂ : q₂ < acc.numStates) {w : List ℕ}
    (h : RoleNFA.Steps (acc.glueSeq sub₁ sub₂ src dst).edges q₁ w q₂) :
    P q₁ w q₂ := by
  have h1_ge : 2 ≤ sub₁.numStates := h₁.1
  have h2_ge : 2 ≤ sub₂.numStates := h₂.1
  let o₁ := acc.numStates
  let o₂ := o₁ + sub₁.numStates
  have hgen : ∀ q₁ w q₂, RoleNFA.Steps (acc.glueSeq sub₁ sub₂ src dst).edges q₁ w q₂ →
      (q₁ < o₁ → q₂ < o₁ → P q₁ w q₂) ∧
      (∀ s₁, s₁ < sub₁.numStates → q₁ = o₁ + s₁ → q₂ < o₁ →
        ∃ w₁ w₂ w₃, w = w₁ ++ w₂ ++ w₃ ∧
          RoleNFA.Steps sub₁.edges s₁ w₁ 1 ∧ sub₂.Accepts w₂ ∧ P dst w₃ q₂) ∧
      (∀ s₂, s₂ < sub₂.numStates → q₁ = o₂ + s₂ → q₂ < o₁ →
        ∃ w₂ w₃, w = w₂ ++ w₃ ∧ RoleNFA.Steps sub₂.edges s₂ w₂ 1 ∧ P dst w₃ q₂) := by
    intro q₁ w q₂ hst
    induction hst with
    | refl q =>
      refine ⟨fun hq _ => hrefl q hq, fun s₁ _ hs₁ hlt => by omega, fun s₂ _ hs₂ hlt => by omega⟩
    | @eps q₁ q₂ q₃ w he hrest ih =>
      simp only [RoleNFA.glueSeq_def, shiftEdges_def, List.mem_append, List.mem_cons,
        List.not_mem_nil,
        or_false, List.mem_map] at he
      rcases he with ((he | (he | he | he)) | ⟨⟨a, l, b⟩, he', heq⟩) | ⟨⟨a, l, b⟩, he', heq⟩
      · have hq1 := (hacc.2 _ he).1; have hq2 := (hacc.2 _ he).2
        refine ⟨fun _ hq3 => by simpa using htrans _ _ _ [] w (haccE _ he) (ih.1 hq2 hq3),
          fun _ _ hs₁ _ => by omega, fun _ _ hs₂ _ => by omega⟩
      · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, _, rfl⟩ := he
        refine ⟨fun _ hq3 => ?_, fun _ _ hs₁ _ => by omega, fun _ _ hs₂ _ => by omega⟩
        obtain ⟨w₁, w₂, w₃, rfl, hs1, hs2, hp3⟩ := ih.2.1 0 (by omega) (by omega) hq3
        simpa [List.append_assoc] using htrans _ _ _ (w₁ ++ w₂) w₃ (hsubP w₁ w₂ hs1 hs2) hp3
      · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, _, rfl⟩ := he
        refine ⟨fun hlt _ => by omega, fun s₁ _ hs₁ hq3 => ?_, fun _ _ hs₂ _ => by omega⟩
        have : s₁ = 1 := by omega
        subst this
        obtain ⟨w₂, w₃, rfl, hs2, hp3⟩ := ih.2.2 0 (by omega) (by omega) hq3
        exact ⟨[], w₂, w₃, rfl, RoleNFA.Steps.refl 1, hs2, hp3⟩
      · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, _, rfl⟩ := he
        refine ⟨fun hlt _ => by omega, fun s₁ hs1' hs₁ _ => by omega, fun s₂ _ hs₂ hq3 => ?_⟩
        have : s₂ = 1 := by omega
        subst this
        exact ⟨[], w, rfl, RoleNFA.Steps.refl 1, ih.1 hdst hq3⟩
      · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, hl, rfl⟩ := heq
        cases l with
        | some _ => simp at hl
        | none =>
          have hab := h₁.2 _ he'
          refine ⟨fun hlt _ => by omega, fun s₁ _ hs₁ hq3 => ?_, fun s₂ _ hs₂ _ => by omega⟩
          have ha : a = s₁ := by omega
          subst ha
          obtain ⟨w₁, w₂, w₃, rfl, hs1, hs2, hp3⟩ := ih.2.1 b hab.2 (by omega) hq3
          exact ⟨w₁, w₂, w₃, rfl, RoleNFA.Steps.eps he' hs1, hs2, hp3⟩
      · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, hl, rfl⟩ := heq
        cases l with
        | some _ => simp at hl
        | none =>
          have hab := h₂.2 _ he'
          refine ⟨fun hlt _ => by omega, fun s₁ hs1' hs₁ _ => by omega, fun s₂ _ hs₂ hq3 => ?_⟩
          have ha : a = s₂ := by omega
          subst ha
          obtain ⟨w₂, w₃, rfl, hs2, hp3⟩ := ih.2.2 b hab.2 (by omega) hq3
          exact ⟨w₂, w₃, rfl, RoleNFA.Steps.eps he' hs2, hp3⟩
    | @role q₁ q₂ q₃ r w hr hrest ih =>
      simp only [RoleNFA.glueSeq_def, shiftEdges_def, List.mem_append, List.mem_cons,
        List.not_mem_nil,
        or_false, List.mem_map] at hr
      rcases hr with ((hr | (hr | hr | hr)) | ⟨⟨a, l, b⟩, hr', heq⟩) | ⟨⟨a, l, b⟩, hr', heq⟩
      · have hq1 := (hacc.2 _ hr).1; have hq2 := (hacc.2 _ hr).2
        refine ⟨fun _ hq3 => by simpa using htrans _ _ _ [r] w (haccE _ hr) (ih.1 hq2 hq3),
          fun _ _ hs₁ _ => by omega, fun _ _ hs₂ _ => by omega⟩
      · simp at hr
      · simp at hr
      · simp at hr
      · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, hl, rfl⟩ := heq
        cases l with
        | none => simp at hl
        | some r' =>
          simp only [Option.some.injEq] at hl; subst hl
          have hab := h₁.2 _ hr'
          refine ⟨fun hlt _ => by omega, fun s₁ _ hs₁ hq3 => ?_, fun s₂ _ hs₂ _ => by omega⟩
          have ha : a = s₁ := by omega
          subst ha
          obtain ⟨w₁, w₂, w₃, rfl, hs1, hs2, hp3⟩ := ih.2.1 b hab.2 (by omega) hq3
          exact ⟨r' :: w₁, w₂, w₃, rfl, RoleNFA.Steps.role hr' hs1, hs2, hp3⟩
      · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, hl, rfl⟩ := heq
        cases l with
        | none => simp at hl
        | some r' =>
          simp only [Option.some.injEq] at hl; subst hl
          have hab := h₂.2 _ hr'
          refine ⟨fun hlt _ => by omega, fun s₁ hs1' hs₁ _ => by omega, fun s₂ _ hs₂ hq3 => ?_⟩
          have ha : a = s₂ := by omega
          subst ha
          obtain ⟨w₂, w₃, rfl, hs2, hp3⟩ := ih.2.2 b hab.2 (by omega) hq3
          exact ⟨r' :: w₂, w₃, rfl, RoleNFA.Steps.role hr' hs2, hp3⟩
  exact (hgen q₁ w q₂ h).1 hq₁ hq₂

/-- Every `RoleNFA` built by `buildRoleNFAsUpTo` is well-formed and only labels edges with roles in
`T.base.roles` (when `r ∈ T.base.roles`). -/
theorem buildRoleNFAsUpTo_wellFormed {T : HornSROIQTBox} (hwf : T.WellFormed)
    (rank : ℕ → ℕ) (dir : ℕ → Bool) (k : ℕ) (r : ℕ) :
    (buildRoleNFAsUpTo T rank dir k r).WellFormed ∧
    (r ∈ T.base.roles → ∀ e ∈ (buildRoleNFAsUpTo T rank dir k r).edges,
      ∀ s, e.2.1 = some s → s ∈ T.base.roles) := by
  have hRolesIn : ∀ A : RoleNFA, (∀ e ∈ A.edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles) →
      ∀ e ∈ (revNFA A).edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles := by
    intro A hA e he s hs
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases hl : e'.2.1 with
    | none => simp [hl] at hs
    | some s' =>
      simp only [hl, Option.map_some, Option.some.injEq] at hs; subst hs
      exact hwf.1.2.2.1 s' (hA e' he' s' hl)
  have hGlueR : ∀ (acc sub : RoleNFA) (src dst : ℕ),
      (∀ e ∈ acc.edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles) →
      (∀ e ∈ sub.edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles) →
      ∀ e ∈ (acc.glue sub src dst).edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles := by
    intro acc sub src dst ha hb e he s hs
    simp only [RoleNFA.glue_def, shiftEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at he
    rcases he with (he | (rfl | rfl)) | ⟨e', he', rfl⟩
    · exact ha e he s hs
    · simp at hs
    · simp at hs
    · exact hb e' he' s hs
  have hGlueSeqR : ∀ (acc sub₁ sub₂ : RoleNFA) (src dst : ℕ),
      (∀ e ∈ acc.edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles) →
      (∀ e ∈ sub₁.edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles) →
      (∀ e ∈ sub₂.edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles) →
      ∀ e ∈ (acc.glueSeq sub₁ sub₂ src dst).edges, ∀ s, e.2.1 = some s → s ∈ T.base.roles := by
    intro acc sub₁ sub₂ src dst ha h1 h2 e he s hs
    simp only [RoleNFA.glueSeq_def, shiftEdges_def, List.mem_append, List.mem_cons,
      List.not_mem_nil,
      or_false, List.mem_map] at he
    rcases he with ((he | (rfl | rfl | rfl)) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
    · exact ha e he s hs
    · simp at hs
    · simp at hs
    · simp at hs
    · exact h1 e' he' s hs
    · exact h2 e' he' s hs
  induction k generalizing r with
  | zero =>
    refine ⟨singleRoleNFA_wellFormed r, fun hr e he s hs => ?_⟩
    simp only [buildRoleNFAsUpTo, singleRoleNFA, List.mem_singleton] at he; subst he
    simp only [Option.some.injEq] at hs; subst hs; exact hr
  | succ k ih =>
    have hEven : ∀ e ∈ T.base.roles,
        (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).WellFormed ∧
        (∀ ed ∈ (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).edges,
          ∀ s, ed.2.1 = some s → s ∈ T.base.roles) := by
      intro e heR
      have hBase : (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).WellFormed ∧
          (∀ ed ∈ (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).edges,
            ∀ s, ed.2.1 = some s → s ∈ T.base.roles) := by
        unfold buildBaseEvenNFA
        have ha0 : (singleRoleNFA e).WellFormed ∧
            (∀ ed ∈ (singleRoleNFA e).edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles) :=
          ⟨singleRoleNFA_wellFormed e, fun ed hed s hs => by
            simp only [singleRoleNFA, List.mem_singleton] at hed; subst hed
            simp only [Option.some.injEq] at hs; subst hs; exact heR⟩
        have hax_fold : ∀ (l : List HornALCHOIQAxiom) (acc : RoleNFA),
            (∀ ax ∈ l, ax ∈ T.base.axioms) →
            (acc.WellFormed ∧ ∀ ed ∈ acc.edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles) →
            let res := l.foldl (fun acc ax =>
              match ax with
              | .roleSub s t =>
                  if t == e && decide (rank s < k) then
                    acc.glue (buildRoleNFAsUpTo T rank dir k s) 0 1
                  else if t == invRole e && decide (rank s < k) then
                    acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k s)) 0 1
                  else acc
              | _ => acc) acc
            res.WellFormed ∧ ∀ ed ∈ res.edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles := by
          intro l
          induction l with
          | nil => intro acc _ h; exact h
          | cons ax tl ihL =>
            intro acc hsub ⟨hw, hr⟩
            apply ihL _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            cases ax with
            | roleSub s t =>
              have hsR : s ∈ T.base.roles := (hwf.1.2.2.2 _ (hsub _ List.mem_cons_self)).1
              dsimp only
              split_ifs
              · exact ⟨RoleNFA.glue_wellFormed hw (ih s).1
                    (by have := hw.1; omega) (by have := hw.1; omega),
                  hGlueR _ _ _ _ hr ((ih s).2 hsR)⟩
              · exact ⟨RoleNFA.glue_wellFormed hw (revNFA_wellFormed (ih s).1)
                    (by have := hw.1; omega) (by have := hw.1; omega),
                  hGlueR _ _ _ _ hr (hRolesIn _ ((ih s).2 hsR))⟩
              · exact ⟨hw, hr⟩
            | _ => exact ⟨hw, hr⟩
        have ha1 := hax_fold T.base.axioms (singleRoleNFA e) (fun _ h => h) ha0
        have hch_fold : ∀ (l : List (ℕ × ℕ × ℕ)) (acc : RoleNFA),
            (∀ c ∈ l, c ∈ T.roleChains) →
            (acc.WellFormed ∧ ∀ ed ∈ acc.edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles) →
            let res := l.foldl (fun acc c =>
              let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
              if t == e && decide (rank r₁ < k) && decide (rank r₂ < k) then
                acc.glueSeq (buildRoleNFAsUpTo T rank dir k r₁)
                  (buildRoleNFAsUpTo T rank dir k r₂) 0 1
              else if t == invRole e && decide (rank r₁ < k) && decide (rank r₂ < k) then
                acc.glueSeq (revNFA (buildRoleNFAsUpTo T rank dir k r₂))
                  (revNFA (buildRoleNFAsUpTo T rank dir k r₁)) 0 1
              else acc) acc
            res.WellFormed ∧ ∀ ed ∈ res.edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles := by
          intro l
          induction l with
          | nil => intro acc _ h; exact h
          | cons c tl ihL =>
            intro acc hsub ⟨hw, hr⟩
            apply ihL _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            have hcR := hwf.2.1 c (hsub _ List.mem_cons_self)
            dsimp only
            split_ifs
            · exact ⟨RoleNFA.glueSeq_wellFormed hw (ih c.1).1 (ih c.2.1).1
                  (by have := hw.1; omega) (by have := hw.1; omega),
                hGlueSeqR _ _ _ _ _ hr ((ih c.1).2 hcR.1) ((ih c.2.1).2 hcR.2.1)⟩
            · exact ⟨RoleNFA.glueSeq_wellFormed hw (revNFA_wellFormed (ih c.2.1).1)
                  (revNFA_wellFormed (ih c.1).1) (by have := hw.1; omega) (by have := hw.1; omega),
                hGlueSeqR _ _ _ _ _ hr (hRolesIn _ ((ih c.2.1).2 hcR.2.1))
                  (hRolesIn _ ((ih c.1).2 hcR.1))⟩
            · exact ⟨hw, hr⟩
        exact hch_fold T.roleChains _ (fun _ h => h) ha1
      unfold buildEvenNFA
      dsimp only
      have hLoop : ∀ (b : Bool) (l : List (ℕ × ℕ × ℕ)) (acc : RoleNFA),
          (∀ c ∈ l, c ∈ T.roleChains) →
          (acc.WellFormed ∧ ∀ ed ∈ acc.edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles) →
          let res := if b then
            l.foldl (fun acc c =>
              if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
                acc.glue (buildRoleNFAsUpTo T rank dir k c.2.1) 1 1
              else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
                acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1
              else acc) acc
          else
            l.foldl (fun acc c =>
              if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
                acc.glue (buildRoleNFAsUpTo T rank dir k c.1) 0 0
              else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
                acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0
              else acc) acc
          res.WellFormed ∧ ∀ ed ∈ res.edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles := by
        intro b l
        induction l with
        | nil => intro acc _ h; cases b <;> exact h
        | cons c tl ihL =>
          intro acc hsub ⟨hw, hr⟩
          have hcR := hwf.2.1 c (hsub _ List.mem_cons_self)
          cases b
          · apply ihL _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            dsimp only; split_ifs
            · exact ⟨RoleNFA.glue_wellFormed hw (ih c.1).1
                  (by have := hw.1; omega) (by have := hw.1; omega),
                hGlueR _ _ _ _ hr ((ih c.1).2 hcR.1)⟩
            · exact ⟨RoleNFA.glue_wellFormed hw (revNFA_wellFormed (ih c.2.1).1)
                  (by have := hw.1; omega) (by have := hw.1; omega),
                hGlueR _ _ _ _ hr (hRolesIn _ ((ih c.2.1).2 hcR.2.1))⟩
            · exact ⟨hw, hr⟩
          · apply ihL _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            dsimp only; split_ifs
            · exact ⟨RoleNFA.glue_wellFormed hw (ih c.2.1).1
                  (by have := hw.1; omega) (by have := hw.1; omega),
                hGlueR _ _ _ _ hr ((ih c.2.1).2 hcR.2.1)⟩
            · exact ⟨RoleNFA.glue_wellFormed hw (revNFA_wellFormed (ih c.1).1)
                  (by have := hw.1; omega) (by have := hw.1; omega),
                hGlueR _ _ _ _ hr (hRolesIn _ ((ih c.1).2 hcR.1))⟩
            · exact ⟨hw, hr⟩
      have ha2 : ∀ (res : RoleNFA),
          (res.WellFormed ∧ ∀ ed ∈ res.edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles) →
          (if (T.roleChains.contains (e, e, e) ||
              T.roleChains.contains (invRole e, invRole e, invRole e)) = true then
            RoleNFA.mk res.numStates ((1, none, 0) :: res.edges)
          else res).WellFormed ∧
          ∀ ed ∈ (if (T.roleChains.contains (e, e, e) ||
              T.roleChains.contains (invRole e, invRole e, invRole e)) = true then
            RoleNFA.mk res.numStates ((1, none, 0) :: res.edges)
          else res).edges, ∀ s, ed.2.1 = some s → s ∈ T.base.roles := by
        intro res ⟨hw, hr⟩
        split_ifs
        · refine ⟨⟨hw.1, fun ed hed => ?_⟩, fun ed hed s hs => ?_⟩
          · rcases List.mem_cons.mp hed with rfl | hed'
            · exact ⟨by dsimp only; have := hw.1; omega, by dsimp only; have := hw.1; omega⟩
            · exact hw.2 ed hed'
          · rcases List.mem_cons.mp hed with rfl | hed'
            · simp at hs
            · exact hr ed hed' s hs
        · exact ⟨hw, hr⟩
      apply ha2
      split_ifs
      · exact ⟨RoleNFA.glue_wellFormed hBase.1 (revNFA_wellFormed hBase.1)
            (by have := hBase.1.1; omega) (by have := hBase.1.1; omega),
          hGlueR _ _ _ _ hBase.2 (hRolesIn _ hBase.2)⟩
      · exact hLoop true T.roleChains _ (fun _ h => h) hBase
      · exact hLoop false T.roleChains _ (fun _ h => h) hBase
    unfold buildRoleNFAsUpTo
    split_ifs with hR hlt heq heven
    · exact ih r
    · exact ⟨(hEven r hR).1, fun _ => (hEven r hR).2⟩
    · have hiR := hwf.1.2.2.1 r hR
      exact ⟨revNFA_wellFormed (hEven (invRole r) hiR).1,
        fun _ => hRolesIn _ (hEven (invRole r) hiR).2⟩
    · exact ⟨singleRoleNFA_wellFormed r, fun hr ed hed s hs => by
        simp only [singleRoleNFA, List.mem_singleton] at hed; subst hed
        simp only [Option.some.injEq] at hs; subst hs; exact hr⟩
    · exact ⟨singleRoleNFA_wellFormed r, fun hr => absurd hr hR⟩

/-- Rank stabilization: once `rank r < k`, `buildRoleNFAsUpTo` never changes `r`'s NFA. -/
theorem buildRoleNFAsUpTo_eq_of_rank_lt (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    {k k' r : ℕ} (hk : rank r < k) (hle : k ≤ k') :
    buildRoleNFAsUpTo T rank dir k' r = buildRoleNFAsUpTo T rank dir k r := by
  induction k' with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [← ih hkm]
      conv_lhs => unfold buildRoleNFAsUpTo
      by_cases hR : r ∈ T.base.roles
      · have hlt : rank r < m := by omega
        simp [hR, hlt]
      · simp only [hR, ↓reduceIte]
        have : buildRoleNFAsUpTo T rank dir m r = singleRoleNFA r := by
          cases m with
          | zero => rfl
          | succ m' => simp [buildRoleNFAsUpTo, hR]
        exact this.symm
    · have : m + 1 = k := by omega
      rw [this]

/-- Inverse duality of `buildRoleNFAsUpTo`:
`(nfa (invRole r)).Accepts (invWord w) ↔ (nfa r).Accepts w`. -/
theorem buildRoleNFAsUpTo_accepts_inv_iff {T : HornSROIQTBox}
    (hinvR : ∀ r ∈ T.base.roles, invRole r ∈ T.base.roles)
    {rank : ℕ → ℕ} (hrankInv : ∀ r, rank (invRole r) = rank r) (dir : ℕ → Bool)
    (k r : ℕ) (w : List ℕ) :
    (buildRoleNFAsUpTo T rank dir k (invRole r)).Accepts (invWord w) ↔
      (buildRoleNFAsUpTo T rank dir k r).Accepts w := by
  induction k generalizing r w with
  | zero =>
    simp only [buildRoleNFAsUpTo, singleRoleNFA_accepts_iff]
    constructor
    · intro h
      have := congrArg invWord h
      rw [invWord_invWord] at this
      simpa [invWord_def, invRole_invRole] using this
    · rintro rfl; simp [invWord_def]
  | succ k ih =>
    unfold buildRoleNFAsUpTo
    by_cases hR : r ∈ T.base.roles
    · have hiR : invRole r ∈ T.base.roles := hinvR r hR
      simp only [hR, hiR, ↓reduceIte, hrankInv]
      split_ifs with hlt heq h1 h2
      · exact ih r w
      · exfalso; dsimp only [invRole_def] at h1; split_ifs at h1; omega
      · rw [revNFA_accepts_iff]
      · rw [revNFA_accepts_iff, invRole_invRole, invWord_invWord]
      · exfalso; dsimp only [invRole_def] at h1; split_ifs at h1; omega
      · simp only [singleRoleNFA_accepts_iff]
        constructor
        · intro h
          have := congrArg invWord h
          rw [invWord_invWord] at this
          simpa [invWord_def, invRole_invRole] using this
        · rintro rfl; simp [invWord_def]
    · have hiR : invRole r ∉ T.base.roles :=
        fun h => hR (by simpa [invRole_invRole] using hinvR _ h)
      simp only [hR, hiR, ↓reduceIte, singleRoleNFA_accepts_iff]
      constructor
      · intro h
        have := congrArg invWord h
        rw [invWord_invWord] at this
        simpa [invWord_def, invRole_invRole] using this
      · rintro rfl; simp [invWord_def]

/-- Monotonicity of `RoleNFA.edges` through `glue` and `glueSeq`. -/
theorem steps_mono_glue {acc sub : RoleNFA} {src dst q₁ q₂ : ℕ} {w : List ℕ}
    (h : RoleNFA.Steps acc.edges q₁ w q₂) :
    RoleNFA.Steps (acc.glue sub src dst).edges q₁ w q₂ :=
  h.mono fun e he => by simp [RoleNFA.glue_def, he]

theorem steps_mono_glueSeq {acc sub₁ sub₂ : RoleNFA} {src dst q₁ q₂ : ℕ} {w : List ℕ}
    (h : RoleNFA.Steps acc.edges q₁ w q₂) :
    RoleNFA.Steps (acc.glueSeq sub₁ sub₂ src dst).edges q₁ w q₂ :=
  h.mono fun e he => by simp [RoleNFA.glueSeq_def, he]

theorem foldl_steps_mono {α : Type*} (l : List α) (f : RoleNFA → α → RoleNFA)
    (hstep : ∀ acc x e, e ∈ acc.edges → e ∈ (f acc x).edges)
    (acc : RoleNFA) {q₁ q₂ : ℕ} {w : List ℕ} (h : RoleNFA.Steps acc.edges q₁ w q₂) :
    RoleNFA.Steps (l.foldl f acc).edges q₁ w q₂ := by
  induction l generalizing acc with
  | nil => exact h
  | cons x tl ih => exact ih (f acc x) (h.mono fun e he => hstep acc x e he)

theorem buildEvenNFA_accepts_base (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (k : ℕ) (prev : ℕ → RoleNFA) (e : ℕ) {w : List ℕ}
    (h : (buildBaseEvenNFA T rank k prev e).Accepts w) :
    (buildEvenNFA T rank dir k prev e).Accepts w := by
  unfold buildEvenNFA
  dsimp only
  have h1 : ∀ acc, RoleNFA.Steps acc.edges 0 w 1 →
      RoleNFA.Steps (if (T.roleChains.contains (e, e, e) ||
          T.roleChains.contains (invRole e, invRole e, invRole e)) = true then
        RoleNFA.mk acc.numStates ((1, none, 0) :: acc.edges) else acc).edges 0 w 1 := by
    intro acc ha
    split_ifs
    · exact ha.mono fun ed hed => List.mem_cons_of_mem _ hed
    · exact ha
  apply h1
  split_ifs
  · exact steps_mono_glue h
  · exact foldl_steps_mono _ _ (fun acc c ed hed => by
      split_ifs <;> simp [RoleNFA.glue_def, hed]) _ h
  · exact foldl_steps_mono _ _ (fun acc c ed hed => by
      split_ifs <;> simp [RoleNFA.glue_def, hed]) _ h

/-- Every role `r` accepts `[r]` in `buildRoleNFAsUpTo`. -/
theorem buildRoleNFAsUpTo_accepts_self (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (k r : ℕ) : (buildRoleNFAsUpTo T rank dir k r).Accepts [r] := by
  have hBaseSelf : ∀ k' prev e, (buildBaseEvenNFA T rank k' prev e).Accepts [e] := by
    intro k' prev e
    unfold buildBaseEvenNFA
    have h0 : (singleRoleNFA e).Accepts [e] := (singleRoleNFA_accepts_iff e [e]).mpr rfl
    apply foldl_steps_mono
    · intro acc c ed hed
      dsimp only; split_ifs <;> simp [RoleNFA.glueSeq_def, hed]
    · apply foldl_steps_mono
      · intro acc ax ed hed
        cases ax with
        | roleSub s t => dsimp only; split_ifs <;> simp [RoleNFA.glue_def, hed]
        | _ => exact hed
      · exact h0
  induction k generalizing r with
  | zero => exact (singleRoleNFA_accepts_iff r [r]).mpr rfl
  | succ k ih =>
    unfold buildRoleNFAsUpTo
    split_ifs with hR hlt heq heven
    · exact ih r
    · exact buildEvenNFA_accepts_base T rank dir k _ r (hBaseSelf k _ r)
    · rw [revNFA_accepts_iff]
      simpa [invWord_def] using buildEvenNFA_accepts_base T rank dir k _ (invRole r)
        (hBaseSelf k _ (invRole r))
    · exact (singleRoleNFA_accepts_iff r [r]).mpr rfl
    · exact (singleRoleNFA_accepts_iff r [r]).mpr rfl

/-- Structural invariant: well-formed NFA with no edge entering `0` and no edge leaving `1`. -/
@[expose] def NoIn0Out1 (A : RoleNFA) : Prop :=
  A.WellFormed ∧ ∀ ed ∈ A.edges, ed.1 ≠ 1 ∧ ed.2.2 ≠ 0

theorem steps_to_zero_of_noIn0 {E : List (ℕ × Option ℕ × ℕ)}
    (h : ∀ ed ∈ E, ed.2.2 ≠ 0) {q₁ : ℕ} {w : List ℕ}
    (hs : RoleNFA.Steps E q₁ w 0) : q₁ = 0 ∧ w = [] := by
  have hgen : ∀ q₁ w q₂, RoleNFA.Steps E q₁ w q₂ → q₂ = 0 → q₁ = 0 ∧ w = [] := by
    intro q₁ w q₂ hst
    induction hst with
    | refl q => intro hq; exact ⟨hq, rfl⟩
    | eps he _ ih =>
      intro hq
      obtain ⟨rfl, rfl⟩ := ih hq
      exact absurd rfl (h _ he)
    | role hr _ ih =>
      intro hq
      obtain ⟨rfl, rfl⟩ := ih hq
      exact absurd rfl (h _ hr)
  exact hgen q₁ w 0 hs rfl

theorem steps_from_one_of_noOut1 {E : List (ℕ × Option ℕ × ℕ)}
    (h : ∀ ed ∈ E, ed.1 ≠ 1) {q₂ : ℕ} {w : List ℕ}
    (hs : RoleNFA.Steps E 1 w q₂) : q₂ = 1 ∧ w = [] := by
  cases hs with
  | refl => exact ⟨rfl, rfl⟩
  | eps he => exact absurd rfl (h _ he)
  | role hr => exact absurd rfl (h _ hr)

theorem NoIn0Out1.single (r : ℕ) : NoIn0Out1 (singleRoleNFA r) := by
  refine ⟨singleRoleNFA_wellFormed r, fun ed hed => ?_⟩
  simp only [singleRoleNFA, List.mem_singleton] at hed; subst hed
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem NoIn0Out1.glue01 {acc sub : RoleNFA}
    (hacc : NoIn0Out1 acc) (hsub : sub.WellFormed) : NoIn0Out1 (acc.glue sub 0 1) := by
  have h2 := hacc.1.1
  refine ⟨RoleNFA.glue_wellFormed hacc.1 hsub (by omega) (by omega), fun ed hed => ?_⟩
  simp only [RoleNFA.glue_def, shiftEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hed
  rcases hed with (hed | (rfl | rfl)) | ⟨e', _, rfl⟩
  · exact hacc.2 ed hed
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

theorem NoIn0Out1.glueSeq01 {acc sub₁ sub₂ : RoleNFA}
    (hacc : NoIn0Out1 acc) (h₁ : sub₁.WellFormed) (h₂ : sub₂.WellFormed) :
    NoIn0Out1 (acc.glueSeq sub₁ sub₂ 0 1) := by
  have h0 := hacc.1.1; have h1 := h₁.1
  refine ⟨RoleNFA.glueSeq_wellFormed hacc.1 h₁ h₂ (by omega) (by omega), fun ed hed => ?_⟩
  simp only [RoleNFA.glueSeq_def, shiftEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hed
  rcases hed with ((hed | (rfl | rfl | rfl)) | ⟨e', _, rfl⟩) | ⟨e', _, rfl⟩
  · exact hacc.2 ed hed
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

theorem accepts_glue_01_iff {acc sub : RoleNFA}
    (hacc : NoIn0Out1 acc) (hsub : sub.WellFormed) (w : List ℕ) :
    (acc.glue sub 0 1).Accepts w ↔ acc.Accepts w ∨ sub.Accepts w := by
  constructor
  · intro h
    let P (q₁ : ℕ) (v : List ℕ) (q₂ : ℕ) : Prop :=
      RoleNFA.Steps acc.edges q₁ v q₂ ∨ (q₁ = 0 ∧ q₂ = 1 ∧ sub.Accepts v)
    have hP : P 0 w 1 :=
      steps_glue_decomp hacc.1 hsub (by have := hacc.1.1; omega) (by have := hacc.1.1; omega)
        (P := P) (fun q _ => Or.inl (RoleNFA.Steps.refl q))
        (fun q₁ q₂ q₃ w₁ w₂ hp1 hp2 => by
          rcases hp1 with hs1 | ⟨rfl, rfl, hsub1⟩
          · rcases hp2 with hs2 | ⟨rfl, rfl, hsub2⟩
            · exact Or.inl (hs1.trans hs2)
            · obtain ⟨rfl, rfl⟩ := steps_to_zero_of_noIn0 (fun e he => (hacc.2 e he).2) hs1
              exact Or.inr ⟨rfl, rfl, by simpa using hsub2⟩
          · rcases hp2 with hs2 | ⟨h01, _, _⟩
            · obtain ⟨rfl, rfl⟩ := steps_from_one_of_noOut1 (fun e he => (hacc.2 e he).1) hs2
              exact Or.inr ⟨rfl, rfl, by simpa using hsub1⟩
            · omega)
        (fun e he => by
          cases hl : e.2.1 with
          | none => exact Or.inl (RoleNFA.Steps.eps (by rwa [← hl]) (RoleNFA.Steps.refl _))
          | some r => exact Or.inl (RoleNFA.Steps.role (by rwa [← hl]) (RoleNFA.Steps.refl _)))
        (fun v hv => Or.inr ⟨rfl, rfl, hv⟩)
        (by have := hacc.1.1; omega) (by have := hacc.1.1; omega) h
    rcases hP with hs | ⟨_, _, hsub'⟩
    · exact Or.inl hs
    · exact Or.inr hsub'
  · rintro (h | h)
    · exact steps_mono_glue h
    · exact RoleNFA.steps_glue_sub h

theorem accepts_glueSeq_01_iff {acc sub₁ sub₂ : RoleNFA}
    (hacc : NoIn0Out1 acc) (h₁ : sub₁.WellFormed) (h₂ : sub₂.WellFormed) (w : List ℕ) :
    (acc.glueSeq sub₁ sub₂ 0 1).Accepts w ↔
      acc.Accepts w ∨ ∃ w₁ w₂, w = w₁ ++ w₂ ∧ sub₁.Accepts w₁ ∧ sub₂.Accepts w₂ := by
  constructor
  · intro h
    let P (q₁ : ℕ) (v : List ℕ) (q₂ : ℕ) : Prop :=
      RoleNFA.Steps acc.edges q₁ v q₂ ∨
      (q₁ = 0 ∧ q₂ = 1 ∧ ∃ w₁ w₂, v = w₁ ++ w₂ ∧ sub₁.Accepts w₁ ∧ sub₂.Accepts w₂)
    have hP : P 0 w 1 :=
      steps_glueSeq_decomp hacc.1 h₁ h₂ (by have := hacc.1.1; omega) (by have := hacc.1.1; omega)
        (P := P) (fun q _ => Or.inl (RoleNFA.Steps.refl q))
        (fun q₁ q₂ q₃ w₁ w₂ hp1 hp2 => by
          rcases hp1 with hs1 | ⟨rfl, rfl, hsub1⟩
          · rcases hp2 with hs2 | ⟨rfl, rfl, hsub2⟩
            · exact Or.inl (hs1.trans hs2)
            · obtain ⟨rfl, rfl⟩ := steps_to_zero_of_noIn0 (fun e he => (hacc.2 e he).2) hs1
              exact Or.inr ⟨rfl, rfl, by simpa using hsub2⟩
          · rcases hp2 with hs2 | ⟨h01, _, _⟩
            · obtain ⟨rfl, rfl⟩ := steps_from_one_of_noOut1 (fun e he => (hacc.2 e he).1) hs2
              exact Or.inr ⟨rfl, rfl, by simpa using hsub1⟩
            · omega)
        (fun e he => by
          cases hl : e.2.1 with
          | none => exact Or.inl (RoleNFA.Steps.eps (by rwa [← hl]) (RoleNFA.Steps.refl _))
          | some r => exact Or.inl (RoleNFA.Steps.role (by rwa [← hl]) (RoleNFA.Steps.refl _)))
        (fun w₁ w₂ hs1 hs2 => Or.inr ⟨rfl, rfl, w₁, w₂, rfl, hs1, hs2⟩)
        (by have := hacc.1.1; omega) (by have := hacc.1.1; omega) h
    rcases hP with hs | ⟨_, _, hseq⟩
    · exact Or.inl hs
    · exact Or.inr hseq
  · rintro (h | ⟨w₁, w₂, rfl, hs1, hs2⟩)
    · exact steps_mono_glueSeq h
    · exact RoleNFA.steps_glueSeq_sub hs1 hs2

theorem buildBaseEvenNFA_spec (T : HornSROIQTBox) (rank : ℕ → ℕ) (k : ℕ)
    (prev : ℕ → RoleNFA) (hprev : ∀ s, (prev s).WellFormed) (e : ℕ) :
    NoIn0Out1 (buildBaseEvenNFA T rank k prev e) ∧
    ∀ w, (buildBaseEvenNFA T rank k prev e).Accepts w ↔
      w = [e] ∨
      (∃ s, .roleSub s e ∈ T.base.axioms ∧ rank s < k ∧ (prev s).Accepts w) ∨
      (∃ s, .roleSub s (invRole e) ∈ T.base.axioms ∧ rank s < k ∧
        (prev s).Accepts (invWord w)) ∨
      (∃ r₁ r₂, (r₁, r₂, e) ∈ T.roleChains ∧ rank r₁ < k ∧ rank r₂ < k ∧
        ∃ w₁ w₂, w = w₁ ++ w₂ ∧ (prev r₁).Accepts w₁ ∧ (prev r₂).Accepts w₂) ∨
      (∃ r₁ r₂, (r₁, r₂, invRole e) ∈ T.roleChains ∧ rank r₁ < k ∧ rank r₂ < k ∧
        ∃ w₁ w₂, w = w₁ ++ w₂ ∧
          (prev r₂).Accepts (invWord w₁) ∧ (prev r₁).Accepts (invWord w₂)) := by
  have hInvNe : invRole e ≠ e := by dsimp only [invRole_def]; split_ifs <;> omega
  have hax : ∀ (l : List HornALCHOIQAxiom) (acc : RoleNFA), NoIn0Out1 acc →
      let res := l.foldl (fun acc ax =>
        match ax with
        | .roleSub s t =>
            if t == e && decide (rank s < k) then acc.glue (prev s) 0 1
            else if t == invRole e && decide (rank s < k) then acc.glue (revNFA (prev s)) 0 1
            else acc
        | _ => acc) acc
      NoIn0Out1 res ∧ ∀ w, res.Accepts w ↔ acc.Accepts w ∨
        (∃ s, HornALCHOIQAxiom.roleSub s e ∈ l ∧ rank s < k ∧ (prev s).Accepts w) ∨
        (∃ s, HornALCHOIQAxiom.roleSub s (invRole e) ∈ l ∧ rank s < k ∧
          (prev s).Accepts (invWord w)) := by
    intro l
    induction l with
    | nil =>
      intro acc hacc; refine ⟨hacc, fun w => by simp⟩
    | cons ax tl ih =>
      intro acc hacc
      cases ax with
      | roleSub s t =>
        dsimp only [List.foldl_cons]
        by_cases h1 : t = e ∧ rank s < k
        · have hc : (t == e && decide (rank s < k)) = true := by simp [h1.1, h1.2]
          simp only [hc, ↓reduceIte]
          have ⟨hn, hiff⟩ := ih _ (hacc.glue01 (hprev s))
          refine ⟨hn, fun w => ?_⟩
          rw [hiff, accepts_glue_01_iff hacc (hprev s)]
          constructor
          · rintro ((ha | hp) | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
            · exact Or.inl ha
            · exact Or.inr (Or.inl ⟨s, h1.1 ▸ List.mem_cons_self, h1.2, hp⟩)
            · exact Or.inr (Or.inl ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
            · exact Or.inr (Or.inr ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
          · rintro (ha | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
            · exact Or.inl (Or.inl ha)
            · rcases List.mem_cons.mp hs' with heq | hmem
              · cases heq; exact Or.inl (Or.inr hp')
              · exact Or.inr (Or.inl ⟨s', hmem, hr', hp'⟩)
            · rcases List.mem_cons.mp hs' with heq | hmem
              · cases heq; exact absurd h1.1 hInvNe
              · exact Or.inr (Or.inr ⟨s', hmem, hr', hp'⟩)
        · have hc1 : (t == e && decide (rank s < k)) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
            exact not_and_or.mp h1
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : t = invRole e ∧ rank s < k
          · have hc2 : (t == invRole e && decide (rank s < k)) = true := by simp [h2.1, h2.2]
            simp only [hc2, ↓reduceIte]
            have ⟨hn, hiff⟩ := ih _ (hacc.glue01 (revNFA_wellFormed (hprev s)))
            refine ⟨hn, fun w => ?_⟩
            rw [hiff, accepts_glue_01_iff hacc (revNFA_wellFormed (hprev s)), revNFA_accepts_iff]
            constructor
            · rintro ((ha | hp) | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
              · exact Or.inl ha
              · exact Or.inr (Or.inr ⟨s, h2.1 ▸ List.mem_cons_self, h2.2, hp⟩)
              · exact Or.inr (Or.inl ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
              · exact Or.inr (Or.inr ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
            · rintro (ha | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
              · exact Or.inl (Or.inl ha)
              · rcases List.mem_cons.mp hs' with heq | hmem
                · cases heq; exact absurd h2.1.symm hInvNe
                · exact Or.inr (Or.inl ⟨s', hmem, hr', hp'⟩)
              · rcases List.mem_cons.mp hs' with heq | hmem
                · cases heq; exact Or.inl (Or.inr hp')
                · exact Or.inr (Or.inr ⟨s', hmem, hr', hp'⟩)
          · have hc2 : (t == invRole e && decide (rank s < k)) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
              exact not_and_or.mp h2
            simp only [hc2, Bool.false_eq_true, ↓reduceIte]
            have ⟨hn, hiff⟩ := ih acc hacc
            refine ⟨hn, fun w => ?_⟩
            rw [hiff]
            constructor
            · rintro (ha | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
              · exact Or.inl ha
              · exact Or.inr (Or.inl ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
              · exact Or.inr (Or.inr ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
            · rintro (ha | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
              · exact Or.inl ha
              · rcases List.mem_cons.mp hs' with heq | hmem
                · cases heq; exact absurd ⟨rfl, hr'⟩ h1
                · exact Or.inr (Or.inl ⟨s', hmem, hr', hp'⟩)
              · rcases List.mem_cons.mp hs' with heq | hmem
                · cases heq; exact absurd ⟨rfl, hr'⟩ h2
                · exact Or.inr (Or.inr ⟨s', hmem, hr', hp'⟩)
      | _ =>
        dsimp only [List.foldl_cons]
        have ⟨hn, hiff⟩ := ih acc hacc
        refine ⟨hn, fun w => ?_⟩
        rw [hiff]
        constructor
        · rintro (ha | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
          · exact Or.inl ha
          · exact Or.inr (Or.inl ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
          · exact Or.inr (Or.inr ⟨s', List.mem_cons_of_mem _ hs', hr', hp'⟩)
        · rintro (ha | ⟨s', hs', hr', hp'⟩ | ⟨s', hs', hr', hp'⟩)
          · exact Or.inl ha
          · rcases List.mem_cons.mp hs' with heq | hmem
            · cases heq
            · exact Or.inr (Or.inl ⟨s', hmem, hr', hp'⟩)
          · rcases List.mem_cons.mp hs' with heq | hmem
            · cases heq
            · exact Or.inr (Or.inr ⟨s', hmem, hr', hp'⟩)
  have hch : ∀ (l : List (ℕ × ℕ × ℕ)) (acc : RoleNFA), NoIn0Out1 acc →
      let res := l.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && decide (rank r₁ < k) && decide (rank r₂ < k) then
          acc.glueSeq (prev r₁) (prev r₂) 0 1
        else if t == invRole e && decide (rank r₁ < k) && decide (rank r₂ < k) then
          acc.glueSeq (revNFA (prev r₂)) (revNFA (prev r₁)) 0 1
        else acc) acc
      NoIn0Out1 res ∧ ∀ w, res.Accepts w ↔ acc.Accepts w ∨
        (∃ r₁ r₂, (r₁, r₂, e) ∈ l ∧ rank r₁ < k ∧ rank r₂ < k ∧
          ∃ w₁ w₂, w = w₁ ++ w₂ ∧ (prev r₁).Accepts w₁ ∧ (prev r₂).Accepts w₂) ∨
        (∃ r₁ r₂, (r₁, r₂, invRole e) ∈ l ∧ rank r₁ < k ∧ rank r₂ < k ∧
          ∃ w₁ w₂, w = w₁ ++ w₂ ∧
            (prev r₂).Accepts (invWord w₁) ∧ (prev r₁).Accepts (invWord w₂)) := by
    intro l
    induction l with
    | nil => intro acc hacc; refine ⟨hacc, fun w => by simp⟩
    | cons c tl ih =>
      rcases c with ⟨r₁, r₂, t⟩
      intro acc hacc
      dsimp only [List.foldl_cons]
      by_cases h1 : t = e ∧ rank r₁ < k ∧ rank r₂ < k
      · have hc : (t == e && decide (rank r₁ < k) && decide (rank r₂ < k)) = true := by
          simp [h1.1, h1.2.1, h1.2.2]
        simp only [hc, ↓reduceIte]
        have ⟨hn, hiff⟩ := ih _ (hacc.glueSeq01 (hprev r₁) (hprev r₂))
        refine ⟨hn, fun w => ?_⟩
        rw [hiff, accepts_glueSeq_01_iff hacc (hprev r₁) (hprev r₂)]
        constructor
        · rintro ((ha | hseq) | ⟨a, b, hm, h1', h2', hseq⟩ | ⟨a, b, hm, h1', h2', hseq⟩)
          · exact Or.inl ha
          · exact Or.inr (Or.inl ⟨r₁, r₂, h1.1 ▸ List.mem_cons_self, h1.2.1, h1.2.2, hseq⟩)
          · exact Or.inr (Or.inl ⟨a, b, List.mem_cons_of_mem _ hm, h1', h2', hseq⟩)
          · exact Or.inr (Or.inr ⟨a, b, List.mem_cons_of_mem _ hm, h1', h2', hseq⟩)
        · rintro (ha | ⟨a, b, hm, h1', h2', hseq⟩ | ⟨a, b, hm, h1', h2', hseq⟩)
          · exact Or.inl (Or.inl ha)
          · rcases List.mem_cons.mp hm with heq | hmem
            · cases heq; exact Or.inl (Or.inr hseq)
            · exact Or.inr (Or.inl ⟨a, b, hmem, h1', h2', hseq⟩)
          · rcases List.mem_cons.mp hm with heq | hmem
            · cases heq; exact absurd h1.1 hInvNe
            · exact Or.inr (Or.inr ⟨a, b, hmem, h1', h2', hseq⟩)
      · have hc1 : (t == e && decide (rank r₁ < k) && decide (rank r₂ < k)) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          by_cases ht : t = e
          · by_cases hr1 : rank r₁ < k
            · right; intro hr2; exact h1 ⟨ht, hr1, hr2⟩
            · left; right; exact hr1
          · left; left; exact ht
        simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : t = invRole e ∧ rank r₁ < k ∧ rank r₂ < k
        · have hc2 : (t == invRole e && decide (rank r₁ < k) && decide (rank r₂ < k)) = true := by
            simp [h2.1, h2.2.1, h2.2.2]
          simp only [hc2, ↓reduceIte]
          have ⟨hn, hiff⟩ := ih _ (hacc.glueSeq01 (revNFA_wellFormed (hprev r₂))
            (revNFA_wellFormed (hprev r₁)))
          refine ⟨hn, fun w => ?_⟩
          rw [hiff, accepts_glueSeq_01_iff hacc (revNFA_wellFormed (hprev r₂))
            (revNFA_wellFormed (hprev r₁))]
          simp only [revNFA_accepts_iff]
          constructor
          · rintro ((ha | hseq) | ⟨a, b, hm, h1', h2', hseq⟩ | ⟨a, b, hm, h1', h2', hseq⟩)
            · exact Or.inl ha
            · exact Or.inr (Or.inr ⟨r₁, r₂, h2.1 ▸ List.mem_cons_self, h2.2.1, h2.2.2, hseq⟩)
            · exact Or.inr (Or.inl ⟨a, b, List.mem_cons_of_mem _ hm, h1', h2', hseq⟩)
            · exact Or.inr (Or.inr ⟨a, b, List.mem_cons_of_mem _ hm, h1', h2', hseq⟩)
          · rintro (ha | ⟨a, b, hm, h1', h2', hseq⟩ | ⟨a, b, hm, h1', h2', hseq⟩)
            · exact Or.inl (Or.inl ha)
            · rcases List.mem_cons.mp hm with heq | hmem
              · cases heq; exact absurd h2.1.symm hInvNe
              · exact Or.inr (Or.inl ⟨a, b, hmem, h1', h2', hseq⟩)
            · rcases List.mem_cons.mp hm with heq | hmem
              · cases heq; exact Or.inl (Or.inr hseq)
              · exact Or.inr (Or.inr ⟨a, b, hmem, h1', h2', hseq⟩)
        · have hc2 : (t == invRole e && decide (rank r₁ < k) && decide (rank r₂ < k)) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
            by_cases ht : t = invRole e
            · by_cases hr1 : rank r₁ < k
              · right; intro hr2; exact h2 ⟨ht, hr1, hr2⟩
              · left; right; exact hr1
            · left; left; exact ht
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          have ⟨hn, hiff⟩ := ih acc hacc
          refine ⟨hn, fun w => ?_⟩
          rw [hiff]
          constructor
          · rintro (ha | ⟨a, b, hm, h1', h2', hseq⟩ | ⟨a, b, hm, h1', h2', hseq⟩)
            · exact Or.inl ha
            · exact Or.inr (Or.inl ⟨a, b, List.mem_cons_of_mem _ hm, h1', h2', hseq⟩)
            · exact Or.inr (Or.inr ⟨a, b, List.mem_cons_of_mem _ hm, h1', h2', hseq⟩)
          · rintro (ha | ⟨a, b, hm, h1', h2', hseq⟩ | ⟨a, b, hm, h1', h2', hseq⟩)
            · exact Or.inl ha
            · rcases List.mem_cons.mp hm with heq | hmem
              · cases heq; exact absurd ⟨rfl, h1', h2'⟩ h1
              · exact Or.inr (Or.inl ⟨a, b, hmem, h1', h2', hseq⟩)
            · rcases List.mem_cons.mp hm with heq | hmem
              · cases heq; exact absurd ⟨rfl, h1', h2'⟩ h2
              · exact Or.inr (Or.inr ⟨a, b, hmem, h1', h2', hseq⟩)
  dsimp only [buildBaseEvenNFA]
  have ⟨hn1, hiff1⟩ := hax T.base.axioms (singleRoleNFA e) (NoIn0Out1.single e)
  have ⟨hn2, hiff2⟩ := hch T.roleChains _ hn1
  refine ⟨hn2, fun w => ?_⟩
  exact (hiff2 w).trans (by rw [hiff1, singleRoleNFA_accepts_iff]; simp only [or_assoc])

/-- Non-empty concatenation closure (`L⁺`) of an NFA's accepted language. -/
inductive PlusAccept (A : RoleNFA) : List ℕ → Prop where
  | single {w : List ℕ} : A.Accepts w → PlusAccept A w
  | append {w₁ w₂ : List ℕ} : A.Accepts w₁ → PlusAccept A w₂ → PlusAccept A (w₁ ++ w₂)

theorem PlusAccept.trans {A : RoleNFA} {w₁ w₂ : List ℕ}
    (h₁ : PlusAccept A w₁) (h₂ : PlusAccept A w₂) : PlusAccept A (w₁ ++ w₂) := by
  induction h₁ with
  | single ha => exact PlusAccept.append ha h₂
  | append ha _ ih => rw [List.append_assoc]; exact PlusAccept.append ha ih

theorem PlusAccept.inv {A : RoleNFA} (hinv : ∀ u, A.Accepts u → A.Accepts (invWord u))
    {w : List ℕ} (h : PlusAccept A w) : PlusAccept A (invWord w) := by
  induction h with
  | single ha => exact PlusAccept.single (hinv _ ha)
  | append ha _ ih =>
    rw [invWord_append]
    exact ih.trans (PlusAccept.single (hinv _ ha))

theorem steps_addBackEps_iff (A : RoleNFA) (w : List ℕ) :
    RoleNFA.Steps ((1, none, 0) :: A.edges) 0 w 1 ↔ PlusAccept A w := by
  constructor
  · intro h
    have hgen : ∀ q₁ u q₂, RoleNFA.Steps ((1, none, 0) :: A.edges) q₁ u q₂ → q₂ = 1 →
        RoleNFA.Steps A.edges q₁ u 1 ∨
        ∃ u₁ u₂, u = u₁ ++ u₂ ∧ RoleNFA.Steps A.edges q₁ u₁ 1 ∧ PlusAccept A u₂ := by
      intro q₁ u q₂ hs
      induction hs with
      | refl q => rintro rfl; exact Or.inl (RoleNFA.Steps.refl 1)
      | @eps q₁ q₂ q₃ u he hrest ih =>
        intro hq3
        rcases List.mem_cons.mp he with heq | heA
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, _, rfl⟩ := heq
          rcases ih hq3 with h0 | ⟨u₁, u₂, rfl, h0, hp⟩
          · exact Or.inr ⟨[], u, rfl, RoleNFA.Steps.refl 1, PlusAccept.single h0⟩
          · exact Or.inr ⟨[], u₁ ++ u₂, rfl, RoleNFA.Steps.refl 1, PlusAccept.append h0 hp⟩
        · rcases ih hq3 with h0 | ⟨u₁, u₂, rfl, h0, hp⟩
          · exact Or.inl (RoleNFA.Steps.eps heA h0)
          · exact Or.inr ⟨u₁, u₂, rfl, RoleNFA.Steps.eps heA h0, hp⟩
      | @role q₁ q₂ q₃ r u hr hrest ih =>
        intro hq3
        rcases List.mem_cons.mp hr with heq | hrA
        · simp at heq
        · rcases ih hq3 with h0 | ⟨u₁, u₂, rfl, h0, hp⟩
          · exact Or.inl (RoleNFA.Steps.role hrA h0)
          · exact Or.inr ⟨r :: u₁, u₂, rfl, RoleNFA.Steps.role hrA h0, hp⟩
    rcases hgen 0 w 1 h rfl with h0 | ⟨u₁, u₂, rfl, h0, hp⟩
    · exact PlusAccept.single h0
    · exact PlusAccept.append h0 hp
  · intro h
    induction h with
    | single ha => exact ha.mono fun e he => List.mem_cons_of_mem _ he
    | append ha _ ih =>
      exact (ha.mono fun e he => List.mem_cons_of_mem _ he).trans
        (RoleNFA.Steps.eps List.mem_cons_self ih)

theorem buildBaseEvenNFA_def (T : HornSROIQTBox) (rank : ℕ → ℕ) (k : ℕ) (prev : ℕ → RoleNFA)
    (e : ℕ) :
    buildBaseEvenNFA T rank k prev e = (
  let a0 : RoleNFA := singleRoleNFA e
  let a1 : RoleNFA := T.base.axioms.foldl (fun acc ax =>
    match ax with
    | .roleSub s t =>
        if t == e && decide (rank s < k) then acc.glue (prev s) 0 1
        else if t == invRole e && decide (rank s < k) then acc.glue (revNFA (prev s)) 0 1
        else acc
    | _ => acc) a0
  T.roleChains.foldl (fun acc c =>
    let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
    if t == e && decide (rank r₁ < k) && decide (rank r₂ < k) then
      acc.glueSeq (prev r₁) (prev r₂) 0 1
    else if t == invRole e && decide (rank r₁ < k) && decide (rank r₂ < k) then
      acc.glueSeq (revNFA (prev r₂)) (revNFA (prev r₁)) 0 1
    else acc) a1
) := rfl

theorem buildEvenNFA_def (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (k : ℕ)
    (prev : ℕ → RoleNFA) (e : ℕ) :
    buildEvenNFA T rank dir k prev e = (
  let base := buildBaseEvenNFA T rank k prev e
  let isSym := T.base.axioms.contains (.roleSub (invRole e) e) ||
               T.base.axioms.contains (.roleSub e (invRole e))
  let isTrans := T.roleChains.contains (e, e, e) ||
                 T.roleChains.contains (invRole e, invRole e, invRole e)
  let a1 := if isSym then base.glue (revNFA base) 0 1 else base
  let a2 := if isSym then a1
    else if dir e then
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₁ == e && decide (rank r₂ < k) then acc.glue (prev r₂) 1 1
        else if t == invRole e && r₂ == invRole e && decide (rank r₁ < k) then
          acc.glue (revNFA (prev r₁)) 1 1
        else acc) a1
    else
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₂ == e && decide (rank r₁ < k) then acc.glue (prev r₁) 0 0
        else if t == invRole e && r₁ == invRole e && decide (rank r₂ < k) then
          acc.glue (revNFA (prev r₂)) 0 0
        else acc) a1
  if isTrans then ⟨a2.numStates, (1, none, 0) :: a2.edges⟩ else a2
) := rfl

theorem buildRoleNFAs_def (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ) (r : ℕ) :
    buildRoleNFAs T rank dir B r = buildRoleNFAsUpTo T rank dir B r := rfl

theorem buildRoleNFAsUpTo_eq1 (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (x : ℕ) :
    buildRoleNFAsUpTo T rank dir 0 x = singleRoleNFA x := rfl

theorem buildRoleNFAsUpTo_eq2 (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (x k : ℕ) :
    buildRoleNFAsUpTo T rank dir k.succ x =
        if x ∈ T.base.roles then
          if rank x < k then buildRoleNFAsUpTo T rank dir k x
          else
            if rank x = k then
              if x % 2 = 0 then
                buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) x
              else
                revNFA
                  (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) (invRole x))
            else singleRoleNFA x
        else singleRoleNFA x :=
  rfl

theorem revNFA_def (A : RoleNFA) :
    revNFA A = (
  ⟨A.numStates, A.edges.map fun e => (swap01 e.2.2, e.2.1.map invRole, swap01 e.1)⟩
  ) := rfl

theorem singleRoleNFA_def (r : ℕ) : singleRoleNFA r = ⟨2, [(0, some r, 1)]⟩ := rfl

theorem swap01_def (q : ℕ) :
    swap01 q = (
  if q = 0 then 1 else if q = 1 then 0 else q
) := rfl

end Papers.arxiv_2203_09361
