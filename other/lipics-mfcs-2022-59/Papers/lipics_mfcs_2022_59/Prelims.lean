module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.OBDD

/-!
# Dags Solving Relations, Proposition 4, and Remark 5

Formalization of Definition 3 (`FDag`, `DecisionDag`, `BoxDag`), Proposition 4 (equivalence of
resolution refutations and decision dags with respect to size and block-width), and Remark 5
(converting `π`-OBDD(`∧`, weakening) refutations to `ℱ`-dags).
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms

/-- **Definition 3 ([25])**: an `ℱ`-dag solving a relation `S : 𝒳 → 𝒪 → Prop`.
Nodes are indexed topologically by `Fin size` (so edges go strictly downward, enforcing
acyclicity), with a designated `root` whose set is `Set.univ`. -/
structure FDag (𝒳 𝒪 : Type*) (ℱ : Set (Set 𝒳)) (S : 𝒳 → 𝒪 → Prop) where
  /-- Number of nodes in the dag. -/
  size : ℕ
  /-- Root (source) node. -/
  root : Fin size
  /-- Family member `R_u ∈ ℱ` labelling node `u`. -/
  label : Fin size → Set 𝒳
  /-- Every node label belongs to `ℱ`. -/
  label_mem : ∀ u, label u ∈ ℱ
  /-- Root condition: `R_root = 𝒳`. -/
  root_eq : label root = Set.univ
  /-- Each node is either a leaf (sink) labelled by an output `o` or an internal node with two
  earlier children `v, w < u`. -/
  step : (u : Fin size) → 𝒪 ⊕ (Fin u.val × Fin u.val)
  /-- Leaf condition: for each leaf labelled `o`, all `x ∈ R_u` satisfy `S x o`. -/
  leaf_ok : ∀ u o, step u = .inl o → ∀ x ∈ label u, S x o
  /-- Local condition: for each inner node with children `(v, w)`, `R_u ⊆ R_v ∪ R_w`. -/
  inner_ok : ∀ u v w, step u = .inr (v, w) →
    label u ⊆ label (v.castLE (Nat.le_of_lt u.isLt)) ∪ label (w.castLE (Nat.le_of_lt u.isLt))

/-- A partial assignment over variables `V`: `none` means `*` (unassigned). -/
abbrev PartialAssign (V : Type*) := V → Option Bool

/-- The subcube `Cube(ρ)` of all full assignments agreeing with partial assignment `ρ`. -/
@[expose] def Cube {V : Type*} (ρ : PartialAssign V) : Set (V → Bool) :=
  {x | ∀ v b, ρ v = some b → x v = b}

theorem mem_cube_iff {V : Type*} {ρ : PartialAssign V} {x : V → Bool} :
    x ∈ Cube ρ ↔ ∀ v b, ρ v = some b → x v = b := Iff.rfl

@[simp] theorem cube_empty {V : Type*} :
    Cube (fun _ : V => (none : Option Bool)) = Set.univ := by
  ext x; simp [Cube]

/-- The family of all subcubes over `V`. -/
@[expose] def subcubeFamily (V : Type*) : Set (Set (V → Bool)) :=
  {A | ∃ ρ : PartialAssign V, A = Cube ρ}

/-- A decision dag solving `S : (V → Bool) → 𝒪 → Prop` with explicit partial assignments at
every node. -/
structure DecisionDag (V 𝒪 : Type*) (S : (V → Bool) → 𝒪 → Prop) where
  /-- Number of nodes. -/
  size : ℕ
  /-- Root node. -/
  root : Fin size
  /-- Partial assignment at each node. -/
  assign : Fin size → PartialAssign V
  /-- Root is the empty partial assignment (`Cube = univ`). -/
  root_eq : assign root = fun _ => none
  /-- Leaf or pair of earlier children. -/
  step : (u : Fin size) → 𝒪 ⊕ (Fin u.val × Fin u.val)
  /-- Leaf condition. -/
  leaf_ok : ∀ u o, step u = .inl o → ∀ x ∈ Cube (assign u), S x o
  /-- Local covering condition. -/
  inner_ok : ∀ u v w, step u = .inr (v, w) →
    Cube (assign u) ⊆
      Cube (assign (v.castLE (Nat.le_of_lt u.isLt))) ∪
      Cube (assign (w.castLE (Nat.le_of_lt u.isLt)))

/-- Convert a `DecisionDag` to an `FDag` over `subcubeFamily V`. -/
def DecisionDag.toFDag {V 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    (D : DecisionDag V 𝒪 S) : FDag (V → Bool) 𝒪 (subcubeFamily V) S where
  size := D.size
  root := D.root
  label u := Cube (D.assign u)
  label_mem u := ⟨D.assign u, rfl⟩
  root_eq := by rw [D.root_eq, cube_empty]
  step := D.step
  leaf_ok := D.leaf_ok
  inner_ok := D.inner_ok

/-- The partial assignment has block-width at most `b` under `part : V → ι` if the set of blocks
containing at least one fixed variable has cardinality at most `b`. -/
@[expose] def PartialAssign.BlockWidthLE {V ι : Type*} (part : V → ι)
    (ρ : PartialAssign V) (b : ℕ) : Prop :=
  ∃ B : Finset ι, B.card ≤ b ∧ ∀ v, (ρ v).isSome → part v ∈ B

/-- A decision dag has block-width at most `b` under `part`. -/
@[expose] def DecisionDag.BlockWidthLE {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    (part : V → ι) (D : DecisionDag V 𝒪 S) (b : ℕ) : Prop :=
  ∀ u, (D.assign u).BlockWidthLE part b

/-- The partial assignment corresponding to a clause `c`: falsified precisely on `Cube`. -/
@[expose] def partialAssignOfClause {V : Type*} [DecidableEq V] (c : Clause V) :
    PartialAssign V :=
  fun v =>
    if (v, true) ∈ c then some false
    else if (v, false) ∈ c then some true
    else none

theorem cube_partialAssignOfClause {V : Type*} [DecidableEq V] {c : Clause V}
    (hnt : ¬ ClauseIsTaut c) :
    Cube (partialAssignOfClause c) = {x | c.eval x = false} := by
  ext x
  simp only [Cube, partialAssignOfClause, Set.mem_ofPred_eq]
  constructor
  · intro h
    cases hc : c.eval x with
    | false => rfl
    | true =>
      obtain ⟨⟨v, b⟩, hmem, hxv⟩ := (Clause.eval_eq_true_iff x c).1 hc
      cases b with
      | true =>
        have := h v false (by simp [hmem])
        rw [hxv] at this; cases this
      | false =>
        have hntrue : (v, true) ∉ c := fun h1 => hnt ⟨v, h1, hmem⟩
        have := h v true (by simp [hntrue, hmem])
        rw [hxv] at this; cases this
  · intro h v b hb
    split_ifs at hb with h1 h2
    · cases hb
      cases hxv : x v with
      | false => rfl
      | true =>
        have := (Clause.eval_eq_true_iff x c).2 ⟨(v, true), h1, hxv⟩
        rw [h] at this; cases this
    · cases hb
      cases hxv : x v with
      | true => rfl
      | false =>
        have := (Clause.eval_eq_true_iff x c).2 ⟨(v, false), h2, hxv⟩
        rw [h] at this; cases this

theorem blockWidthLE_partialAssignOfClause {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (part : V → ι) (c : Clause V) :
    (partialAssignOfClause c).BlockWidthLE part (clauseBlockWidth part c) := by
  refine ⟨(c.map fun l => part l.1).toFinset, le_rfl, fun v hv => ?_⟩
  simp only [partialAssignOfClause] at hv
  split_ifs at hv with h1 h2
  · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(v, true), h1, rfl⟩)
  · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(v, false), h2, rfl⟩)
  · simp at hv

/-- Subcube covering lemma: if `Cube ρ ⊆ Cube ρ₁ ∪ Cube ρ₂`, then either `Cube ρ ⊆ Cube ρ₁`,
or `Cube ρ ⊆ Cube ρ₂`, or there exists a variable `v` fixed oppositely by `ρ₁` and `ρ₂` such
that all other fixed variables of `ρ₁` and `ρ₂` agree with `ρ`. -/
theorem cube_subset_union_cases {V : Type*} {ρ ρ₁ ρ₂ : PartialAssign V}
    (h : Cube ρ ⊆ Cube ρ₁ ∪ Cube ρ₂) :
    (Cube ρ ⊆ Cube ρ₁) ∨ (Cube ρ ⊆ Cube ρ₂) ∨
      ∃ v : V, ∃ b : Bool,
        ρ₁ v = some b ∧ ρ₂ v = some (!b) ∧
        (∀ w c, w ≠ v → ρ₁ w = some c → ρ w = some c) ∧
        (∀ w c, w ≠ v → ρ₂ w = some c → ρ w = some c) := by
  classical
  by_cases h1 : Cube ρ ⊆ Cube ρ₁
  · exact Or.inl h1
  by_cases h2 : Cube ρ ⊆ Cube ρ₂
  · exact Or.inr (Or.inl h2)
  right; right
  rw [Set.not_subset] at h1 h2
  obtain ⟨x₁, hx₁ρ, hx₁n1⟩ := h1
  obtain ⟨x₂, hx₂ρ, hx₂n2⟩ := h2
  have hx₁2 : x₁ ∈ Cube ρ₂ := (h hx₁ρ).resolve_left hx₁n1
  have hx₂1 : x₂ ∈ Cube ρ₁ := (h hx₂ρ).resolve_right hx₂n2
  simp only [Cube, Set.mem_ofPred_eq, not_forall] at hx₁n1
  obtain ⟨v, b, hv1, hne1⟩ := hx₁n1
  have hρv : ρ v = none := by
    cases hrv : ρ v with
    | none => rfl
    | some c =>
      have hc1 : x₁ v = c := hx₁ρ v c hrv
      have hc2 : x₂ v = c := hx₂ρ v c hrv
      have hb2 : x₂ v = b := hx₂1 v b hv1
      exact (hne1 (hc1.trans (hc2.symm.trans hb2))).elim
  have hv2 : ρ₂ v = some (!b) := by
    by_contra hnv2
    let y : V → Bool := Function.update x₂ v (!b)
    have hyρ : y ∈ Cube ρ := by
      intro w c hwc
      by_cases hwv : w = v
      · subst hwv; rw [hρv] at hwc; cases hwc
      · simp [y, hwv, hx₂ρ w c hwc]
    have hyn1 : y ∉ Cube ρ₁ := by
      intro hy1
      have := hy1 v b hv1
      simp [y] at this
    have hy2 : y ∈ Cube ρ₂ := (h hyρ).resolve_left hyn1
    simp only [Cube, Set.mem_ofPred_eq, not_forall] at hx₂n2
    obtain ⟨u, d, hu2, hne2⟩ := hx₂n2
    have huv : u = v := by
      by_contra hne
      have := hy2 u d hu2
      simp only [y, Function.update_of_ne hne] at this
      exact hne2 this
    subst huv
    have hd : d = !b := by
      have := hy2 u d hu2
      simp only [y, Function.update_self] at this
      exact this.symm
    exact hnv2 (hd ▸ hu2)
  refine ⟨v, b, hv1, hv2, ?_, ?_⟩
  · intro w c hwv hwc
    by_contra hne
    let y : V → Bool := fun u =>
      if u = v then b
      else if u = w then !c
      else (ρ u).getD false
    have hyρ : y ∈ Cube ρ := by
      intro u d hud
      by_cases huv : u = v
      · subst huv; rw [hρv] at hud; cases hud
      · by_cases huw : u = w
        · subst huw
          have : d ≠ c := fun hdc => hne (hdc ▸ hud)
          have hdb : d = !c := by cases c <;> cases d <;> simp_all
          simp [y, huv, hdb]
        · simp [y, huv, huw, hud]
    rcases h hyρ with hy1 | hy2
    · have := hy1 w c hwc
      simp [y, hwv] at this
    · have := hy2 v (!b) hv2
      simp [y] at this
  · intro w c hwv hwc
    by_contra hne
    let y : V → Bool := fun u =>
      if u = v then !b
      else if u = w then !c
      else (ρ u).getD false
    have hyρ : y ∈ Cube ρ := by
      intro u d hud
      by_cases huv : u = v
      · subst huv; rw [hρv] at hud; cases hud
      · by_cases huw : u = w
        · subst huw
          have : d ≠ c := fun hdc => hne (hdc ▸ hud)
          have hdb : d = !c := by cases c <;> cases d <;> simp_all
          simp [y, huv, hdb]
        · simp [y, huv, huw, hud]
    rcases h hyρ with hy1 | hy2
    · have := hy1 v b hv1
      simp [y] at this
    · have := hy2 w c hwc
      simp [y, hwv] at this

private theorem lastCases_castLE {α : Type*} {n : ℕ} (a : α) (f : Fin n → α)
    {m : ℕ} (hm : m ≤ n) (v : Fin m) :
    Fin.lastCases a f (v.castLE (Nat.le_succ_of_le hm)) = f (v.castLE hm) := by
  have hcast : v.castLE (Nat.le_succ_of_le hm) = (v.castLE hm).castSucc := Fin.ext rfl
  rw [hcast, Fin.lastCases_castSucc]

/-- **Proposition 4 ([10])**: Equivalence between resolution refutations of `φ` and decision dags
solving `Search_φ` with respect to size and block-width. -/
theorem proposition4_resolution_iff_decisionDag {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (part : V → ι) (φ : CNF V) (s b : ℕ) :
    RefutableInSizeAndBlockWidth part φ s b ↔
      ∃ D : DecisionDag V (Clause V) (searchRel φ), D.size ≤ s ∧ D.BlockWidthLE part b := by
  constructor
  · rintro ⟨ls, hp, hnil, hlen, hbw⟩
    obtain ⟨ls', hp', hlen', hnt', hsub'⟩ := exists_nontaut_isProof hp
    obtain ⟨c₀, hc₀m, hc₀s⟩ := hsub' [] hnil not_clauseIsTaut_nil
    have hc₀ : c₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      List.not_mem_nil (hc₀s l hl)
    subst hc₀
    have hbw' : ∀ c' ∈ ls', clauseBlockWidth part c' ≤ b := fun c' hc' => by
      obtain ⟨_, c, hcm, hcs⟩ := hnt' c' hc'
      exact (clauseBlockWidth_mono part hcs).trans (hbw c hcm)
    suffices hdag : ∀ {ms : List (Clause V)}, φ.IsProof ms →
        (∀ c ∈ ms, ¬ ClauseIsTaut c ∧ clauseBlockWidth part c ≤ b) →
        ∃ (assign : Fin ms.length → PartialAssign V)
          (step : (u : Fin ms.length) → Clause V ⊕ (Fin u.val × Fin u.val)),
          (∀ u, assign u = partialAssignOfClause (ms.reverse[u.val]'(by simp))) ∧
          (∀ u, (assign u).BlockWidthLE part b) ∧
          (∀ u c, step u = .inl c → ∀ x ∈ Cube (assign u), searchRel φ x c) ∧
          (∀ u v w, step u = .inr (v, w) →
            Cube (assign u) ⊆
              Cube (assign (v.castLE (Nat.le_of_lt u.isLt))) ∪
              Cube (assign (w.castLE (Nat.le_of_lt u.isLt)))) by
      obtain ⟨assign, step, hassign, hdbw, hleaf, hinner⟩ :=
        hdag hp' (fun c hc => ⟨(hnt' c hc).1, hbw' c hc⟩)
      have hnilRev : [] ∈ ls'.reverse := List.mem_reverse.2 hc₀m
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hnilRev
      refine ⟨{
        size := ls'.length
        root := ⟨idx, by simpa using hidx_lt⟩
        assign := assign
        root_eq := by
          rw [hassign ⟨idx, by simpa using hidx_lt⟩]
          simp only [hidx_eq]
          funext v; simp [partialAssignOfClause]
        step := step
        leaf_ok := hleaf
        inner_ok := hinner }, hlen'.trans hlen, hdbw⟩
    intro ms hms
    induction hms with
    | nil =>
      intro _
      exact ⟨fun u => u.elim0, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0,
        fun u => u.elim0, fun u => u.elim0⟩
    | @mem ms c _ hc ih =>
      intro hinfo
      obtain ⟨assign, step, hassign, hdbw, hleaf, hinner⟩ :=
        ih fun d hd => hinfo d (List.mem_cons_of_mem _ hd)
      let assign' : Fin (c :: ms).length → PartialAssign V :=
        Fin.lastCases (partialAssignOfClause c) assign
      let step' : (u : Fin (c :: ms).length) → Clause V ⊕ (Fin u.val × Fin u.val) :=
        Fin.lastCases (.inl c) (fun u => step u)
      refine ⟨assign', step', ?_, ?_, ?_, ?_⟩
      · intro u
        induction u using Fin.lastCases with
        | last => simp [assign']
        | cast u =>
          simpa [assign', List.reverse_cons, List.getElem_append_left] using hassign u
      · intro u
        induction u using Fin.lastCases with
        | last =>
          simp only [assign', Fin.lastCases_last]
          obtain ⟨B, hBcard, hB⟩ := blockWidthLE_partialAssignOfClause part c
          exact ⟨B, hBcard.trans (hinfo c List.mem_cons_self).2, hB⟩
        | cast u =>
          simp only [assign', Fin.lastCases_castSucc]
          exact hdbw u
      · intro u d hd x hx
        induction u using Fin.lastCases with
        | last =>
          simp only [step', Fin.lastCases_last, Sum.inl.injEq] at hd
          subst hd
          simp only [assign', Fin.lastCases_last] at hx
          rw [cube_partialAssignOfClause (hinfo c List.mem_cons_self).1] at hx
          exact ⟨hc, hx⟩
        | cast u =>
          simp only [step', Fin.lastCases_castSucc] at hd
          simp only [assign', Fin.lastCases_castSucc] at hx
          exact hleaf u d hd x hx
      · intro u v w hvw
        induction u using Fin.lastCases with
        | last => simp [step'] at hvw
        | cast u =>
          simp only [step', Fin.lastCases_castSucc] at hvw
          have hv : assign' (v.castLE (Nat.le_of_lt u.castSucc.isLt)) =
              assign (v.castLE (Nat.le_of_lt u.isLt)) :=
            lastCases_castLE _ _ (Nat.le_of_lt u.isLt) v
          have hw : assign' (w.castLE (Nat.le_of_lt u.castSucc.isLt)) =
              assign (w.castLE (Nat.le_of_lt u.isLt)) :=
            lastCases_castLE _ _ (Nat.le_of_lt u.isLt) w
          simpa only [assign', Fin.lastCases_castSucc, hv, hw] using hinner u v w hvw
    | @resolvent ms c₁ c₂ v _ h₁ h₂ _ _ ih =>
      intro hinfo
      obtain ⟨assign, step, hassign, hdbw, hleaf, hinner⟩ :=
        ih fun d hd => hinfo d (List.mem_cons_of_mem _ hd)
      set r := c₁.resolvent c₂ v
      obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.getElem_of_mem (List.mem_reverse.2 h₁)
      obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.getElem_of_mem (List.mem_reverse.2 h₂)
      let idx₁ : Fin ms.length := ⟨i₁, by simpa using hi₁_lt⟩
      let idx₂ : Fin ms.length := ⟨i₂, by simpa using hi₂_lt⟩
      let assign' : Fin (r :: ms).length → PartialAssign V :=
        Fin.lastCases (partialAssignOfClause r) assign
      let step' : (u : Fin (r :: ms).length) → Clause V ⊕ (Fin u.val × Fin u.val) :=
        Fin.lastCases (.inr (idx₁, idx₂)) (fun u => step u)
      refine ⟨assign', step', ?_, ?_, ?_, ?_⟩
      · intro u
        induction u using Fin.lastCases with
        | last => simp [assign']
        | cast u =>
          simpa [assign', List.reverse_cons, List.getElem_append_left] using hassign u
      · intro u
        induction u using Fin.lastCases with
        | last =>
          simp only [assign', Fin.lastCases_last]
          obtain ⟨B, hBcard, hB⟩ := blockWidthLE_partialAssignOfClause part r
          exact ⟨B, hBcard.trans (hinfo r List.mem_cons_self).2, hB⟩
        | cast u =>
          simp only [assign', Fin.lastCases_castSucc]
          exact hdbw u
      · intro u d hd x hx
        induction u using Fin.lastCases with
        | last => simp [step'] at hd
        | cast u =>
          simp only [step', Fin.lastCases_castSucc] at hd
          simp only [assign', Fin.lastCases_castSucc] at hx
          exact hleaf u d hd x hx
      · intro u w₁ w₂ hvw
        induction u using Fin.lastCases with
        | last =>
          simp only [step', Fin.lastCases_last, Sum.inr.injEq, Prod.mk.injEq] at hvw
          obtain ⟨rfl, rfl⟩ := hvw
          intro x hx
          have hv : assign' (idx₁.castLE (Nat.le_of_lt (Fin.last ms.length).isLt)) = assign idx₁ :=
            lastCases_castLE _ _ le_rfl idx₁
          have hw : assign' (idx₂.castLE (Nat.le_of_lt (Fin.last ms.length).isLt)) = assign idx₂ :=
            lastCases_castLE _ _ le_rfl idx₂
          rw [hv, hw, hassign idx₁, hassign idx₂]
          simp only [assign', Fin.lastCases_last] at hx
          rw [cube_partialAssignOfClause (hinfo r List.mem_cons_self).1] at hx
          simp only [idx₁, idx₂, hi₁_eq, hi₂_eq]
          rw [cube_partialAssignOfClause (hinfo c₁ (List.mem_cons_of_mem _ h₁)).1,
            cube_partialAssignOfClause (hinfo c₂ (List.mem_cons_of_mem _ h₂)).1]
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          by_contra hboth
          push Not at hboth
          have ht1 : c₁.eval x = true := by cases hc1 : c₁.eval x <;> simp_all
          have ht2 : c₂.eval x = true := by cases hc2 : c₂.eval x <;> simp_all
          have htr := Clause.eval_resolvent v ht1 ht2
          rw [hx] at htr
          cases htr
        | cast u =>
          simp only [step', Fin.lastCases_castSucc] at hvw
          have hv : assign' (w₁.castLE (Nat.le_of_lt u.castSucc.isLt)) =
              assign (w₁.castLE (Nat.le_of_lt u.isLt)) :=
            lastCases_castLE _ _ (Nat.le_of_lt u.isLt) w₁
          have hw : assign' (w₂.castLE (Nat.le_of_lt u.castSucc.isLt)) =
              assign (w₂.castLE (Nat.le_of_lt u.isLt)) :=
            lastCases_castLE _ _ (Nat.le_of_lt u.isLt) w₂
          simpa only [assign', Fin.lastCases_castSucc, hv, hw] using hinner u w₁ w₂ hvw
  · rintro ⟨D, hsz, hbw⟩
    let clauseMatches (c : Clause V) (ρ : PartialAssign V) : Prop :=
      ∀ l ∈ c, ρ l.1 = some (!l.2)
    have hbw_of_matches : ∀ {c : Clause V} {ρ : PartialAssign V},
        clauseMatches c ρ → ρ.BlockWidthLE part b → clauseBlockWidth part c ≤ b := by
      rintro c ρ hm ⟨B, hBcard, hB⟩
      refine (Finset.card_le_card (t := B) fun q hq => ?_).trans hBcard
      rw [List.mem_toFinset, List.mem_map] at hq
      obtain ⟨l, hl, rfl⟩ := hq
      exact hB l.1 (by simp [hm l hl])
    suffices hind : ∀ k (_ : k ≤ D.size),
        ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ k ∧
          (∀ c ∈ ls, clauseBlockWidth part c ≤ b) ∧
          (∀ u : Fin D.size, u.val < k → ∃ c ∈ ls, clauseMatches c (D.assign u)) by
      obtain ⟨ls, hp, hlen, hlbw, hmatch⟩ := hind D.size le_rfl
      obtain ⟨c₀, hc₀m, hc₀match⟩ := hmatch D.root D.root.isLt
      have hc₀_nil : c₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
        have := hc₀match l hl
        rw [D.root_eq] at this
        cases this
      exact ⟨ls, hp, hc₀_nil ▸ hc₀m, hlen.trans hsz, hlbw⟩
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], .nil, le_rfl, fun _ h => (List.not_mem_nil h).elim, fun u hu => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ls, hp, hlen, hlbw, hmatch⟩ := ih (Nat.le_of_lt hk)
      let u : Fin D.size := ⟨k, hk⟩
      cases hsu : D.step u with
      | inl c =>
        have hcφ : c ∈ φ := by
          let x₀ : V → Bool := fun v => (D.assign u v).getD false
          have hx₀ : x₀ ∈ Cube (D.assign u) := fun v val hv => by simp [x₀, hv]
          exact (D.leaf_ok u c hsu x₀ hx₀).1
        have hcm : clauseMatches c (D.assign u) := by
          intro ⟨v, val⟩ hmem
          by_contra hne
          let x : V → Bool := fun w => if w = v then val else (D.assign u w).getD false
          have hx : x ∈ Cube (D.assign u) := by
            intro w d hwd
            by_cases hwv : w = v
            · subst hwv
              have hdv : d = val := by cases val <;> cases d <;> simp_all
              simp [x, hdv]
            · simp [x, hwv, hwd]
          have hfalse := (D.leaf_ok u c hsu x hx).2
          have htrue : c.eval x = true :=
            (Clause.eval_eq_true_iff x c).2 ⟨(v, val), hmem, by simp [x]⟩
          rw [hfalse] at htrue
          cases htrue
        refine ⟨c :: ls, hp.mem hcφ, Nat.succ_le_succ hlen, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact hbw_of_matches hcm (hbw u)
          · exact hlbw d hd
        · intro w hw
          rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hlt | heq
          · obtain ⟨d, hdm, hdmatch⟩ := hmatch w hlt
            exact ⟨d, List.mem_cons_of_mem _ hdm, hdmatch⟩
          · exact (Fin.ext heq : w = u) ▸ ⟨c, List.mem_cons_self, hcm⟩
      | inr vw =>
        rcases vw with ⟨v₁, v₂⟩
        let w₁ : Fin D.size := v₁.castLE (Nat.le_of_lt u.isLt)
        let w₂ : Fin D.size := v₂.castLE (Nat.le_of_lt u.isLt)
        obtain ⟨c₁, hc₁m, hc₁match⟩ := hmatch w₁ v₁.isLt
        obtain ⟨c₂, hc₂m, hc₂match⟩ := hmatch w₂ v₂.isLt
        have hcov := D.inner_ok u v₁ v₂ hsu
        rcases cube_subset_union_cases hcov with hsub1 | hsub2 | ⟨p, pb, hp1, hp2, hrest1, hrest2⟩
        · have hm1 : clauseMatches c₁ (D.assign u) := by
            intro ⟨v, val⟩ hmem
            have h1 := hc₁match (v, val) hmem
            by_contra hne
            let x : V → Bool := fun w => if w = v then val else (D.assign u w).getD false
            have hx : x ∈ Cube (D.assign u) := by
              intro w d hwd
              by_cases hwv : w = v
              · subst hwv
                have hdv : d = val := by cases val <;> cases d <;> simp_all
                simp [x, hdv]
              · simp [x, hwv, hwd]
            have hx1 := hsub1 hx v (!val) h1
            simp [x] at hx1
          refine ⟨ls, hp, hlen.trans (Nat.le_succ _), hlbw, fun w hw => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hlt | heq
          · exact hmatch w hlt
          · exact (Fin.ext heq : w = u) ▸ ⟨c₁, hc₁m, hm1⟩
        · have hm2 : clauseMatches c₂ (D.assign u) := by
            intro ⟨v, val⟩ hmem
            have h2 := hc₂match (v, val) hmem
            by_contra hne
            let x : V → Bool := fun w => if w = v then val else (D.assign u w).getD false
            have hx : x ∈ Cube (D.assign u) := by
              intro w d hwd
              by_cases hwv : w = v
              · subst hwv
                have hdv : d = val := by cases val <;> cases d <;> simp_all
                simp [x, hdv]
              · simp [x, hwv, hwd]
            have hx2 := hsub2 hx v (!val) h2
            simp [x] at hx2
          refine ⟨ls, hp, hlen.trans (Nat.le_succ _), hlbw, fun w hw => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hlt | heq
          · exact hmatch w hlt
          · exact (Fin.ext heq : w = u) ▸ ⟨c₂, hc₂m, hm2⟩
        · by_cases hboth : (p, !pb) ∈ c₁ ∧ (p, pb) ∈ c₂
          · set r := if pb = false then c₁.resolvent c₂ p else c₂.resolvent c₁ p
            have hpr : φ.IsProof (r :: ls) := by
              cases pb with
              | false => exact hp.resolvent p hc₁m hc₂m hboth.1 hboth.2
              | true => exact hp.resolvent p hc₂m hc₁m hboth.2 hboth.1
            have hrcm : clauseMatches r (D.assign u) := by
              intro ⟨v, val⟩ hmem
              cases pb with
              | false =>
                simp only [r, ↓reduceIte] at hmem
                rcases List.mem_append.1 hmem with h1 | h2
                · obtain ⟨hl1, hne⟩ := List.mem_filter.1 h1
                  have hne_p : v ≠ p := by
                    intro heq; subst heq
                    have := hc₁match (v, val) hl1; rw [hp1] at this
                    cases val <;> simp_all
                  exact hrest1 v (!val) hne_p (hc₁match (v, val) hl1)
                · obtain ⟨hl2, hne⟩ := List.mem_filter.1 h2
                  have hne_p : v ≠ p := by
                    intro heq; subst heq
                    have := hc₂match (v, val) hl2; rw [hp2] at this
                    cases val <;> simp_all
                  exact hrest2 v (!val) hne_p (hc₂match (v, val) hl2)
              | true =>
                simp only [r, Bool.true_eq_false, ↓reduceIte] at hmem
                rcases List.mem_append.1 hmem with h2 | h1
                · obtain ⟨hl2, hne⟩ := List.mem_filter.1 h2
                  have hne_p : v ≠ p := by
                    intro heq; subst heq
                    have := hc₂match (v, val) hl2; rw [hp2] at this
                    cases val <;> simp_all
                  exact hrest2 v (!val) hne_p (hc₂match (v, val) hl2)
                · obtain ⟨hl1, hne⟩ := List.mem_filter.1 h1
                  have hne_p : v ≠ p := by
                    intro heq; subst heq
                    have := hc₁match (v, val) hl1; rw [hp1] at this
                    cases val <;> simp_all
                  exact hrest1 v (!val) hne_p (hc₁match (v, val) hl1)
            refine ⟨r :: ls, hpr, Nat.succ_le_succ hlen, ?_, ?_⟩
            · intro d hd
              rcases List.mem_cons.1 hd with rfl | hd
              · exact hbw_of_matches hrcm (hbw u)
              · exact hlbw d hd
            · intro w hw
              rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hlt | heq
              · obtain ⟨d, hdm, hdmatch⟩ := hmatch w hlt
                exact ⟨d, List.mem_cons_of_mem _ hdm, hdmatch⟩
              · exact (Fin.ext heq : w = u) ▸ ⟨r, List.mem_cons_self, hrcm⟩
          · rw [not_and_or] at hboth
            rcases hboth with hno1 | hno2
            · have hm1 : clauseMatches c₁ (D.assign u) := by
                intro ⟨v, val⟩ hl
                have hne_p : v ≠ p := by
                  intro heq; subst heq
                  have := hc₁match (v, val) hl; rw [hp1] at this
                  have hval : val = !pb := by cases val <;> cases pb <;> simp_all
                  exact hno1 (hval ▸ hl)
                exact hrest1 v (!val) hne_p (hc₁match (v, val) hl)
              refine ⟨ls, hp, hlen.trans (Nat.le_succ _), hlbw, fun w hw => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hlt | heq
              · exact hmatch w hlt
              · exact (Fin.ext heq : w = u) ▸ ⟨c₁, hc₁m, hm1⟩
            · have hm2 : clauseMatches c₂ (D.assign u) := by
                intro ⟨v, val⟩ hl
                have hne_p : v ≠ p := by
                  intro heq; subst heq
                  have := hc₂match (v, val) hl; rw [hp2] at this
                  have hval : val = pb := by cases val <;> cases pb <;> simp_all
                  exact hno2 (hval ▸ hl)
                exact hrest2 v (!val) hne_p (hc₂match (v, val) hl)
              refine ⟨ls, hp, hlen.trans (Nat.le_succ _), hlbw, fun w hw => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hlt | heq
              · exact hmatch w hlt
              · exact (Fin.ext heq : w = u) ▸ ⟨c₂, hc₂m, hm2⟩

/-- Corollary of Proposition 4: minimum block-width of resolution refutations equals minimum
block-width of decision dags solving `Search_φ`. -/
theorem refutableInBlockWidth_iff_decisionDag {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (part : V → ι) (φ : CNF V) (b : ℕ) :
    RefutableInBlockWidth part φ b ↔
      ∃ D : DecisionDag V (Clause V) (searchRel φ), D.BlockWidthLE part b := by
  constructor
  · rintro ⟨ls, hp, hnil, hbw⟩
    obtain ⟨D, -, hDbw⟩ :=
      (proposition4_resolution_iff_decisionDag part φ ls.length b).1 ⟨ls, hp, hnil, le_rfl, hbw⟩
    exact ⟨D, hDbw⟩
  · rintro ⟨D, hDbw⟩
    obtain ⟨ls, hp, hnil, -, hbw⟩ :=
      (proposition4_resolution_iff_decisionDag part φ D.size b).2 ⟨D, le_rfl, hDbw⟩
    exact ⟨ls, hp, hnil, hbw⟩

/-- A `k`-dimensional box in `∀ i : Fin k, X i`. -/
@[expose] def IsBox {k : ℕ} {X : Fin k → Type*} (B : Set ((i : Fin k) → X i)) : Prop :=
  ∃ A : (i : Fin k) → Set (X i), B = {x | ∀ i, x i ∈ A i}

/-- The family of all boxes in `∀ i : Fin k, X i`. -/
@[expose] def boxFamily {k : ℕ} (X : Fin k → Type*) : Set (Set ((i : Fin k) → X i)) :=
  {B | IsBox B}

/-- A `k`-dimensional box dag solving `S : ((i : Fin k) → X i) → 𝒪 → Prop`. -/
abbrev BoxDag {k : ℕ} (X : Fin k → Type*) (𝒪 : Type*)
    (S : ((i : Fin k) → X i) → 𝒪 → Prop) :=
  FDag ((i : Fin k) → X i) 𝒪 (boxFamily X) S

/-- The family of zero-sets of `rank`-OBDDs of size at most `S`. -/
@[expose] def obddZeroSetFamily {V : Type*} (rank : V → ℕ) (S : ℕ) : Set (Set (V → Bool)) :=
  {A | ∃ D : BranchingProgram V Bool, IsOBDD rank D ∧ D.size ≤ S ∧
    A = {x | D.eval x = false}}

private theorem mem_le_sum_nat {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

/-- **Remark 5**: A `rank`-OBDD(`∧`, weakening) refutation of `φ` of size `S` converts to an
`ℱ`-dag of size at most `S` for `Search_φ`, where `ℱ` consists of zero-sets of `rank`-OBDDs of
size at most `S`. -/
theorem remark5_obddRefutation_to_fDag {V : Type*}
    {rank : V → ℕ} {φ : CNF V} {ds : List (BranchingProgram V Bool)}
    (href : IsOBDDRefutation rank φ ds) :
    ∃ G : FDag (V → Bool) (Clause V) (obddZeroSetFamily rank (obddProofSize ds)) (searchRel φ),
      G.size ≤ ds.length ∧ G.size ≤ obddProofSize ds := by
  obtain ⟨hp, D₀, hD₀m, hD₀false⟩ := href
  set S := obddProofSize ds
  have hle_sum : ∀ (ms : List (BranchingProgram V Bool)), ms.length ≤ obddProofSize ms := by
    intro ms
    induction ms with
    | nil => simp
    | cons D ms ih =>
      simp only [obddProofSize_cons, List.length_cons] at ih ⊢
      have hpos : 1 ≤ D.size := Nat.one_le_of_lt D.start.isLt
      omega
  suffices hbuild : ∀ {ms : List (BranchingProgram V Bool)}, IsOBDDProof rank φ ms →
      (∀ D ∈ ms, D.size ≤ S) →
      ∃ (label : Fin ms.length → Set (V → Bool))
        (step : (u : Fin ms.length) → Clause V ⊕ (Fin u.val × Fin u.val)),
        (∀ u, label u = {x | (ms.reverse[u.val]'(by simp)).eval x = false}) ∧
        (∀ u, label u ∈ obddZeroSetFamily rank S) ∧
        (∀ u c, step u = .inl c → ∀ x ∈ label u, searchRel φ x c) ∧
        (∀ u v w, step u = .inr (v, w) →
          label u ⊆ label (v.castLE (Nat.le_of_lt u.isLt)) ∪
            label (w.castLE (Nat.le_of_lt u.isLt))) by
    have hDsz : ∀ D ∈ ds, D.size ≤ S := fun D hD =>
      mem_le_sum_nat (List.mem_map.2 ⟨D, hD, rfl⟩)
    obtain ⟨label, step, hlabel, hmemF, hleaf, hinner⟩ := hbuild hp hDsz
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (List.mem_reverse.2 hD₀m)
    refine ⟨{
      size := ds.length
      root := ⟨idx, by simpa using hidx_lt⟩
      label := label
      label_mem := hmemF
      root_eq := by
        rw [hlabel ⟨idx, by simpa using hidx_lt⟩]
        simp only [hidx_eq]
        ext x; simp [hD₀false x]
      step := step
      leaf_ok := hleaf
      inner_ok := hinner }, le_rfl, hle_sum ds⟩
  intro ms hms
  induction hms with
  | nil =>
    intro _
    exact ⟨fun u => u.elim0, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0,
      fun u => u.elim0, fun u => u.elim0⟩
  | @axiomClause ms D c _ hord hc heval ih =>
    intro hsz
    obtain ⟨label, step, hlabel, hmemF, hleaf, hinner⟩ :=
      ih fun E hE => hsz E (List.mem_cons_of_mem _ hE)
    let label' : Fin (D :: ms).length → Set (V → Bool) :=
      Fin.lastCases {x | D.eval x = false} label
    let step' : (u : Fin (D :: ms).length) → Clause V ⊕ (Fin u.val × Fin u.val) :=
      Fin.lastCases (.inl c) (fun u => step u)
    refine ⟨label', step', ?_, ?_, ?_, ?_⟩
    · intro u
      induction u using Fin.lastCases with
      | last => simp [label']
      | cast u =>
        simpa [label', List.reverse_cons, List.getElem_append_left] using hlabel u
    · intro u
      induction u using Fin.lastCases with
      | last =>
        simp only [label', Fin.lastCases_last]
        exact ⟨D, hord, hsz D List.mem_cons_self, rfl⟩
      | cast u =>
        simp only [label', Fin.lastCases_castSucc]
        exact hmemF u
    · intro u d hd x hx
      induction u using Fin.lastCases with
      | last =>
        simp only [step', Fin.lastCases_last, Sum.inl.injEq] at hd
        subst hd
        simp only [label', Fin.lastCases_last, Set.mem_ofPred_eq] at hx
        exact ⟨hc, (heval x).symm.trans hx⟩
      | cast u =>
        simp only [step', Fin.lastCases_castSucc] at hd
        simp only [label', Fin.lastCases_castSucc] at hx
        exact hleaf u d hd x hx
    · intro u v w hvw
      induction u using Fin.lastCases with
      | last => simp [step'] at hvw
      | cast u =>
        simp only [step', Fin.lastCases_castSucc] at hvw
        have hv : label' (v.castLE (Nat.le_of_lt u.castSucc.isLt)) =
            label (v.castLE (Nat.le_of_lt u.isLt)) :=
          lastCases_castLE _ _ (Nat.le_of_lt u.isLt) v
        have hw : label' (w.castLE (Nat.le_of_lt u.castSucc.isLt)) =
            label (w.castLE (Nat.le_of_lt u.isLt)) :=
          lastCases_castLE _ _ (Nat.le_of_lt u.isLt) w
        simpa only [label', Fin.lastCases_castSucc, hv, hw] using hinner u v w hvw
  | @conj ms D D₁ D₂ _ hord h₁ h₂ heval ih =>
    intro hsz
    obtain ⟨label, step, hlabel, hmemF, hleaf, hinner⟩ :=
      ih fun E hE => hsz E (List.mem_cons_of_mem _ hE)
    obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.getElem_of_mem (List.mem_reverse.2 h₁)
    obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.getElem_of_mem (List.mem_reverse.2 h₂)
    let idx₁ : Fin ms.length := ⟨i₁, by simpa using hi₁_lt⟩
    let idx₂ : Fin ms.length := ⟨i₂, by simpa using hi₂_lt⟩
    let label' : Fin (D :: ms).length → Set (V → Bool) :=
      Fin.lastCases {x | D.eval x = false} label
    let step' : (u : Fin (D :: ms).length) → Clause V ⊕ (Fin u.val × Fin u.val) :=
      Fin.lastCases (.inr (idx₁, idx₂)) (fun u => step u)
    refine ⟨label', step', ?_, ?_, ?_, ?_⟩
    · intro u
      induction u using Fin.lastCases with
      | last => simp [label']
      | cast u =>
        simpa [label', List.reverse_cons, List.getElem_append_left] using hlabel u
    · intro u
      induction u using Fin.lastCases with
      | last =>
        simp only [label', Fin.lastCases_last]
        exact ⟨D, hord, hsz D List.mem_cons_self, rfl⟩
      | cast u =>
        simp only [label', Fin.lastCases_castSucc]
        exact hmemF u
    · intro u d hd x hx
      induction u using Fin.lastCases with
      | last => simp [step'] at hd
      | cast u =>
        simp only [step', Fin.lastCases_castSucc] at hd
        simp only [label', Fin.lastCases_castSucc] at hx
        exact hleaf u d hd x hx
    · intro u v w hvw
      induction u using Fin.lastCases with
      | last =>
        simp only [step', Fin.lastCases_last, Sum.inr.injEq, Prod.mk.injEq] at hvw
        obtain ⟨rfl, rfl⟩ := hvw
        intro x hx
        have hv : label' (idx₁.castLE (Nat.le_of_lt (Fin.last ms.length).isLt)) = label idx₁ :=
          lastCases_castLE _ _ le_rfl idx₁
        have hw : label' (idx₂.castLE (Nat.le_of_lt (Fin.last ms.length).isLt)) = label idx₂ :=
          lastCases_castLE _ _ le_rfl idx₂
        rw [hv, hw, hlabel idx₁, hlabel idx₂]
        simp only [label', Fin.lastCases_last, Set.mem_ofPred_eq] at hx
        simp only [idx₁, idx₂, hi₁_eq, hi₂_eq, Set.mem_union, Set.mem_ofPred_eq]
        rw [heval x, Bool.and_eq_false_iff] at hx
        exact hx
      | cast u =>
        simp only [step', Fin.lastCases_castSucc] at hvw
        have hv : label' (v.castLE (Nat.le_of_lt u.castSucc.isLt)) =
            label (v.castLE (Nat.le_of_lt u.isLt)) :=
          lastCases_castLE _ _ (Nat.le_of_lt u.isLt) v
        have hw : label' (w.castLE (Nat.le_of_lt u.castSucc.isLt)) =
            label (w.castLE (Nat.le_of_lt u.isLt)) :=
          lastCases_castLE _ _ (Nat.le_of_lt u.isLt) w
        simpa only [label', Fin.lastCases_castSucc, hv, hw] using hinner u v w hvw
  | @weaken ms D D₁ _ hord h₁ himp ih =>
    intro hsz
    obtain ⟨label, step, hlabel, hmemF, hleaf, hinner⟩ :=
      ih fun E hE => hsz E (List.mem_cons_of_mem _ hE)
    obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.getElem_of_mem (List.mem_reverse.2 h₁)
    let idx₁ : Fin ms.length := ⟨i₁, by simpa using hi₁_lt⟩
    let label' : Fin (D :: ms).length → Set (V → Bool) :=
      Fin.lastCases {x | D.eval x = false} label
    let step' : (u : Fin (D :: ms).length) → Clause V ⊕ (Fin u.val × Fin u.val) :=
      Fin.lastCases (.inr (idx₁, idx₁)) (fun u => step u)
    refine ⟨label', step', ?_, ?_, ?_, ?_⟩
    · intro u
      induction u using Fin.lastCases with
      | last => simp [label']
      | cast u =>
        simpa [label', List.reverse_cons, List.getElem_append_left] using hlabel u
    · intro u
      induction u using Fin.lastCases with
      | last =>
        simp only [label', Fin.lastCases_last]
        exact ⟨D, hord, hsz D List.mem_cons_self, rfl⟩
      | cast u =>
        simp only [label', Fin.lastCases_castSucc]
        exact hmemF u
    · intro u d hd x hx
      induction u using Fin.lastCases with
      | last => simp [step'] at hd
      | cast u =>
        simp only [step', Fin.lastCases_castSucc] at hd
        simp only [label', Fin.lastCases_castSucc] at hx
        exact hleaf u d hd x hx
    · intro u v w hvw
      induction u using Fin.lastCases with
      | last =>
        simp only [step', Fin.lastCases_last, Sum.inr.injEq, Prod.mk.injEq] at hvw
        obtain ⟨rfl, rfl⟩ := hvw
        intro x hx
        have hv : label' (idx₁.castLE (Nat.le_of_lt (Fin.last ms.length).isLt)) = label idx₁ :=
          lastCases_castLE _ _ le_rfl idx₁
        rw [Set.union_self, hv, hlabel idx₁]
        simp only [label', Fin.lastCases_last, Set.mem_ofPred_eq] at hx
        simp only [idx₁, hi₁_eq, Set.mem_ofPred_eq]
        cases h1x : D₁.eval x with
        | false => rfl
        | true =>
          have := himp x h1x
          rw [hx] at this; cases this
      | cast u =>
        simp only [step', Fin.lastCases_castSucc] at hvw
        have hv : label' (v.castLE (Nat.le_of_lt u.castSucc.isLt)) =
            label (v.castLE (Nat.le_of_lt u.isLt)) :=
          lastCases_castLE _ _ (Nat.le_of_lt u.isLt) v
        have hw : label' (w.castLE (Nat.le_of_lt u.castSucc.isLt)) =
            label (w.castLE (Nat.le_of_lt u.isLt)) :=
          lastCases_castLE _ _ (Nat.le_of_lt u.isLt) w
        simpa only [label', Fin.lastCases_castSucc, hv, hw] using hinner u v w hvw

end Papers.lipics_mfcs_2022_59

end
