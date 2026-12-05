module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.PathSemantics

/-!
# Monotone Leaf-Bit Automaton for Attack Trees

A deterministic, idempotent, monotone leaf-bit memory automaton (`stepMem`, `everMem`, `runMem`)
carrying one Boolean bit per leaf of an attack tree `τ`:

* Exact semantic correspondence (`runMem_iff_pathSemantics`): on any valid path `π`,
  `now = true ↔ π ∈ Paths_S(τ)` and `ever = true ↔ ∃ π', π' <+: π ∧ π' ∈ Paths_S(τ)`.
* Monotonicity (`memLe_stepMem`), idempotence (`stepMem_idempotent`), and full-weight readout
  (`count_true_lt_numLeaves_of_everMem_false`).
-/

public section

namespace Papers.arxiv_2209_10322

universe u v

section LeafAutomaton

variable {S : Type u} {PropVar : Type v}

/-- One step of the deterministic leaf-bit memory automaton for attack tree `τ` on state `s`,
given activation flag `active` and leaf-bit vector `m : List Bool` of length `τ.numLeaves`.
Returns `(now, ever, m')`. -/
noncomputable def stepMem (ts : TransitionSystem S PropVar) :
    (τ : AttackTree PropVar) → Bool → List Bool → S → Bool × Bool × List Bool
  | .leaf φ, active, m, s =>
      let _ := Classical.propDecidable (ts.Satisfies s φ)
      let now := active && decide (ts.Satisfies s φ)
      let ever := m.headD false || now
      (now, ever, [ever])
  | .node .or head tail, active, m, s =>
      let (nh, eh, mh) := stepMem ts head active (m.take head.numLeaves) s
      let (nt, et, mt) := stepMemOrList ts active (m.drop head.numLeaves) s tail
      (nh || nt, eh || et, mh ++ mt)
  | .node .and head tail, active, m, s =>
      let (nh, eh, mh) := stepMem ts head active (m.take head.numLeaves) s
      let (nt, et, mt) := stepMemAndList ts active (m.drop head.numLeaves) s tail
      let ever := eh && et
      ((nh || nt) && ever, ever, mh ++ mt)
  | .node .sand head tail, active, m, s =>
      let (nh, eh, mh) := stepMem ts head active (m.take head.numLeaves) s
      let (nt, et, mt) := stepMemSandList ts nh eh (m.drop head.numLeaves) s tail
      (nt, et, mh ++ mt)
where
  /-- Helper stepping the remaining children of an `OR` node. -/
  stepMemOrList (ts : TransitionSystem S PropVar) (active : Bool) (m : List Bool) (s : S) :
      List (AttackTree PropVar) → Bool × Bool × List Bool
    | [] => (false, false, [])
    | t :: ts' =>
        let (n₁, e₁, m₁) := stepMem ts t active (m.take t.numLeaves) s
        let (n₂, e₂, m₂) := stepMemOrList ts active (m.drop t.numLeaves) s ts'
        (n₁ || n₂, e₁ || e₂, m₁ ++ m₂)
  /-- Helper stepping the remaining children of an `AND` node. -/
  stepMemAndList (ts : TransitionSystem S PropVar) (active : Bool) (m : List Bool) (s : S) :
      List (AttackTree PropVar) → Bool × Bool × List Bool
    | [] => (false, true, [])
    | t :: ts' =>
        let (n₁, e₁, m₁) := stepMem ts t active (m.take t.numLeaves) s
        let (n₂, e₂, m₂) := stepMemAndList ts active (m.drop t.numLeaves) s ts'
        (n₁ || n₂, e₁ && e₂, m₁ ++ m₂)
  /-- Helper threading activation left-to-right across the remaining children of a `SAND` node. -/
  stepMemSandList (ts : TransitionSystem S PropVar) (prevNow prevEver : Bool) (m : List Bool)
      (s : S) : List (AttackTree PropVar) → Bool × Bool × List Bool
    | [] => (prevNow, prevEver, [])
    | t :: ts' =>
        let (n₁, e₁, m₁) := stepMem ts t prevEver (m.take t.numLeaves) s
        let (n₂, e₂, m₂) := stepMemSandList ts n₁ e₁ (m.drop t.numLeaves) s ts'
        (n₂, e₂, m₁ ++ m₂)

/-- Pure readout `everMem τ m` of whether memory vector `m` witnesses satisfaction of `τ`. -/
@[expose]
def everMem : (τ : AttackTree PropVar) → List Bool → Bool
  | .leaf _, m => m.headD false
  | .node .or head tail, m =>
      everMem head (m.take head.numLeaves) || everMemOrList (m.drop head.numLeaves) tail
  | .node .and head tail, m =>
      everMem head (m.take head.numLeaves) && everMemAndList (m.drop head.numLeaves) tail
  | .node .sand head tail, m =>
      everMemSandList (everMem head (m.take head.numLeaves)) (m.drop head.numLeaves) tail
where
  /-- Helper computing `everMem` for the tail of an `OR` node. -/
  everMemOrList (m : List Bool) : List (AttackTree PropVar) → Bool
    | [] => false
    | t :: ts' => everMem t (m.take t.numLeaves) || everMemOrList (m.drop t.numLeaves) ts'
  /-- Helper computing `everMem` for the tail of an `AND` node. -/
  everMemAndList (m : List Bool) : List (AttackTree PropVar) → Bool
    | [] => true
    | t :: ts' => everMem t (m.take t.numLeaves) && everMemAndList (m.drop t.numLeaves) ts'
  /-- Helper computing `everMem` for the tail of a `SAND` node (readout of the last child). -/
  everMemSandList (prev : Bool) (m : List Bool) : List (AttackTree PropVar) → Bool
    | [] => prev
    | t :: ts' => everMemSandList (everMem t (m.take t.numLeaves)) (m.drop t.numLeaves) ts'

/-- The initial (all-`false`) leaf-bit vector of length `τ.numLeaves`. -/
@[expose]
def initMem (τ : AttackTree PropVar) : List Bool :=
  List.replicate τ.numLeaves false

/-- Length of `initMem τ` is `τ.numLeaves`. -/
@[simp]
theorem length_initMem (τ : AttackTree PropVar) : (initMem τ).length = τ.numLeaves :=
  List.length_replicate

/-- Pointwise order on leaf-bit lists: `m₁ ≤ m₂` iff they have equal length and every `true`
bit in `m₁` is also `true` in `m₂`. -/
@[expose]
def MemLe (m₁ m₂ : List Bool) : Prop :=
  ∃ hlen : m₁.length = m₂.length,
    ∀ (i : ℕ) (hi : i < m₁.length), m₁[i] = true → m₂[i]'(hlen ▸ hi) = true

/-- Reflexivity of `MemLe`. -/
theorem MemLe.refl (m : List Bool) : MemLe m m := ⟨rfl, fun _ _ h => h⟩

/-- Transitivity of `MemLe`. -/
theorem MemLe.trans {m₁ m₂ m₃ : List Bool} (h₁₂ : MemLe m₁ m₂) (h₂₃ : MemLe m₂ m₃) :
    MemLe m₁ m₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun i hi h => h₂₃.2 i (h₁₂.1 ▸ hi) (h₁₂.2 i hi h)⟩

/-- `MemLe` is preserved by list concatenation. -/
theorem MemLe.append {a₁ a₂ b₁ b₂ : List Bool} (ha : MemLe a₁ a₂) (hb : MemLe b₁ b₂) :
    MemLe (a₁ ++ b₁) (a₂ ++ b₂) := by
  refine ⟨by simp [ha.1, hb.1], fun i hi h => ?_⟩
  by_cases hilt : i < a₁.length
  · rw [List.getElem_append_left hilt] at h
    rw [List.getElem_append_left (ha.1 ▸ hilt)]
    exact ha.2 i hilt h
  · rw [List.getElem_append_right (Nat.le_of_not_lt hilt)] at h
    rw [List.getElem_append_right (ha.1 ▸ Nat.le_of_not_lt hilt)]
    have hidx : i - a₂.length = i - a₁.length := by rw [ha.1]
    have hbi : i - a₁.length < b₁.length := by simp at hi; omega
    simpa [hidx] using hb.2 (i - a₁.length) hbi h

/-- A strict increase under `MemLe` strictly increases the count of `true` bits. -/
theorem count_true_lt_of_memLe_ne {m₁ m₂ : List Bool} (hle : MemLe m₁ m₂) (hne : m₁ ≠ m₂) :
    m₁.count true < m₂.count true := by
  induction m₁ generalizing m₂ with
  | nil =>
    cases m₂ with
    | nil => exact (hne rfl).elim
    | cons _ _ => exact absurd hle.1 (by simp)
  | cons b₁ t₁ ih =>
    cases m₂ with
    | nil => exact absurd hle.1 (by simp)
    | cons b₂ t₂ =>
      have htlen : t₁.length = t₂.length := by simpa using hle.1
      have htail : MemLe t₁ t₂ :=
        ⟨htlen, fun i hi h => by
          have := hle.2 (i + 1) (by simp; omega) (by simpa using h)
          simpa using this⟩
      have hb : b₁ = true → b₂ = true := fun h => by
        have := hle.2 0 (by simp) (by simpa using h)
        simpa using this
      cases b₁ <;> cases b₂
      · have ht : t₁ ≠ t₂ := fun h => hne (by rw [h])
        have := ih htail ht
        simp [this]
      · have htail_le : t₁.count true ≤ t₂.count true := by
          by_cases ht : t₁ = t₂
          · subst ht; exact le_rfl
          · exact le_of_lt (ih htail ht)
        simp
        omega
      · exact absurd (hb rfl) Bool.false_ne_true
      · have ht : t₁ ≠ t₂ := fun h => hne (by rw [h])
        have := ih htail ht
        simp
        omega

/-- Every `stepMem` output has memory length `τ.numLeaves` and `ever = everMem τ m'`. -/
theorem stepMem_length_and_ever (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) :
    ∀ (active : Bool) (m : List Bool) (s : S),
      (stepMem ts τ active m s).2.2.length = τ.numLeaves ∧
      (stepMem ts τ active m s).2.1 = everMem τ (stepMem ts τ active m s).2.2 := by
  induction τ using AttackTree.induction with
  | leaf φ =>
    intro active m s
    simp [stepMem, everMem]
  | node op head tail ihh iht =>
    intro active m s
    cases op with
    | or =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            (stepMem ts t active m s).2.2.length = t.numLeaves ∧
            (stepMem ts t active m s).2.1 = everMem t (stepMem ts t active m s).2.2) →
          ∀ (m : List Bool),
            (stepMem.stepMemOrList ts active m s ts').2.2.length =
              (ts'.map AttackTree.numLeaves).sum ∧
            (stepMem.stepMemOrList ts active m s ts').2.1 =
              everMem.everMemOrList (stepMem.stepMemOrList ts active m s ts').2.2 ts' := by
        intro ts' hts'
        induction ts' with
        | nil => intro m; simp [stepMem.stepMemOrList, everMem.everMemOrList]
        | cons t tl ih =>
          intro m
          have h1 := hts' t (List.mem_cons_self ..) active (m.take t.numLeaves) s
          have h2 := ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu)) (m.drop t.numLeaves)
          simp only [stepMem.stepMemOrList, everMem.everMemOrList, List.map_cons, List.sum_cons,
            List.length_append, h1.1, h2.1, List.take_left' h1.1, List.drop_left' h1.1,
            h1.2, h2.2, and_self]
      have h1 := ihh active (m.take head.numLeaves) s
      have h2 := hlist tail iht (m.drop head.numLeaves)
      simp only [stepMem, everMem, AttackTree.numLeaves_node, List.length_append,
        h1.1, h2.1, List.take_left' h1.1, List.drop_left' h1.1, h1.2, h2.2, and_self]
    | and =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            (stepMem ts t active m s).2.2.length = t.numLeaves ∧
            (stepMem ts t active m s).2.1 = everMem t (stepMem ts t active m s).2.2) →
          ∀ (m : List Bool),
            (stepMem.stepMemAndList ts active m s ts').2.2.length =
              (ts'.map AttackTree.numLeaves).sum ∧
            (stepMem.stepMemAndList ts active m s ts').2.1 =
              everMem.everMemAndList (stepMem.stepMemAndList ts active m s ts').2.2 ts' := by
        intro ts' hts'
        induction ts' with
        | nil => intro m; simp [stepMem.stepMemAndList, everMem.everMemAndList]
        | cons t tl ih =>
          intro m
          have h1 := hts' t (List.mem_cons_self ..) active (m.take t.numLeaves) s
          have h2 := ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu)) (m.drop t.numLeaves)
          simp only [stepMem.stepMemAndList, everMem.everMemAndList, List.map_cons, List.sum_cons,
            List.length_append, h1.1, h2.1, List.take_left' h1.1, List.drop_left' h1.1,
            h1.2, h2.2, and_self]
      have h1 := ihh active (m.take head.numLeaves) s
      have h2 := hlist tail iht (m.drop head.numLeaves)
      simp only [stepMem, everMem, AttackTree.numLeaves_node, List.length_append,
        h1.1, h2.1, List.take_left' h1.1, List.drop_left' h1.1, h1.2, h2.2, and_self]
    | sand =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            (stepMem ts t active m s).2.2.length = t.numLeaves ∧
            (stepMem ts t active m s).2.1 = everMem t (stepMem ts t active m s).2.2) →
          ∀ (pN pE : Bool) (m : List Bool),
            (stepMem.stepMemSandList ts pN pE m s ts').2.2.length =
              (ts'.map AttackTree.numLeaves).sum ∧
            (stepMem.stepMemSandList ts pN pE m s ts').2.1 =
              everMem.everMemSandList pE (stepMem.stepMemSandList ts pN pE m s ts').2.2 ts' := by
        intro ts' hts'
        induction ts' with
        | nil => intro pN pE m; simp [stepMem.stepMemSandList, everMem.everMemSandList]
        | cons t tl ih =>
          intro pN pE m
          have h1 := hts' t (List.mem_cons_self ..) pE (m.take t.numLeaves) s
          have h2 := ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))
            (stepMem ts t pE (m.take t.numLeaves) s).1
            (stepMem ts t pE (m.take t.numLeaves) s).2.1
            (m.drop t.numLeaves)
          simp only [stepMem.stepMemSandList, everMem.everMemSandList, List.map_cons, List.sum_cons,
            List.length_append, h1.1, h2.1, List.take_left' h1.1, List.drop_left' h1.1, ← h1.2,
            h2.2, and_self]
      have h1 := ihh active (m.take head.numLeaves) s
      have h2 := hlist tail iht (stepMem ts head active (m.take head.numLeaves) s).1
        (stepMem ts head active (m.take head.numLeaves) s).2.1 (m.drop head.numLeaves)
      simp only [stepMem, everMem, AttackTree.numLeaves_node, List.length_append,
        h1.1, h2.1, List.take_left' h1.1, List.drop_left' h1.1, ← h1.2, h2.2, and_self]

/-- `stepMem` is monotone on leaf-bit vectors of length `τ.numLeaves`. -/
theorem memLe_stepMem (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) :
    ∀ (active : Bool) (m : List Bool) (s : S),
      m.length = τ.numLeaves → MemLe m (stepMem ts τ active m s).2.2 := by
  induction τ using AttackTree.induction with
  | leaf φ =>
    intro active m s hm
    cases m with
    | nil => simp at hm
    | cons b bs =>
      cases bs with
      | nil =>
        refine ⟨rfl, fun i hi h => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [List.getElem_cons_zero] at h
        simp [stepMem, h]
      | cons _ _ => simp at hm
  | node op head tail ihh iht =>
    intro active m s hm
    have hm_len : m.length = head.numLeaves + (tail.map AttackTree.numLeaves).sum := by
      simpa [AttackTree.numLeaves_node] using hm
    have htake : (m.take head.numLeaves).length = head.numLeaves := by simp; omega
    have hdrop : (m.drop head.numLeaves).length = (tail.map AttackTree.numLeaves).sum := by
      simp; omega
    cases op with
    | or =>
      have h1 := ihh active (m.take head.numLeaves) s htake
      have h2 : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            m.length = t.numLeaves → MemLe m (stepMem ts t active m s).2.2) →
          ∀ (m' : List Bool), m'.length = (ts'.map AttackTree.numLeaves).sum →
            MemLe m' (stepMem.stepMemOrList ts active m' s ts').2.2 := by
        intro ts' hts'
        induction ts' with
        | nil =>
          intro m' hm'
          cases m' with
          | nil => exact MemLe.refl []
          | cons _ _ => simp at hm'
        | cons t tl ih =>
          intro m' hm'
          simp only [List.map_cons, List.sum_cons] at hm'
          have hml := hts' t (List.mem_cons_self ..) active (m'.take t.numLeaves) s (by simp; omega)
          have hmr := ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))
            (m'.drop t.numLeaves) (by simp; omega)
          have hcat := MemLe.append hml hmr
          rw [List.take_append_drop] at hcat
          exact hcat
      have hcat := MemLe.append h1 (h2 tail iht (m.drop head.numLeaves) hdrop)
      rw [List.take_append_drop] at hcat
      exact hcat
    | and =>
      have h1 := ihh active (m.take head.numLeaves) s htake
      have h2 : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            m.length = t.numLeaves → MemLe m (stepMem ts t active m s).2.2) →
          ∀ (m' : List Bool), m'.length = (ts'.map AttackTree.numLeaves).sum →
            MemLe m' (stepMem.stepMemAndList ts active m' s ts').2.2 := by
        intro ts' hts'
        induction ts' with
        | nil =>
          intro m' hm'
          cases m' with
          | nil => exact MemLe.refl []
          | cons _ _ => simp at hm'
        | cons t tl ih =>
          intro m' hm'
          simp only [List.map_cons, List.sum_cons] at hm'
          have hml := hts' t (List.mem_cons_self ..) active (m'.take t.numLeaves) s (by simp; omega)
          have hmr := ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))
            (m'.drop t.numLeaves) (by simp; omega)
          have hcat := MemLe.append hml hmr
          rw [List.take_append_drop] at hcat
          exact hcat
      have hcat := MemLe.append h1 (h2 tail iht (m.drop head.numLeaves) hdrop)
      rw [List.take_append_drop] at hcat
      exact hcat
    | sand =>
      have h1 := ihh active (m.take head.numLeaves) s htake
      have h2 : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            m.length = t.numLeaves → MemLe m (stepMem ts t active m s).2.2) →
          ∀ (pN pE : Bool) (m' : List Bool), m'.length = (ts'.map AttackTree.numLeaves).sum →
            MemLe m' (stepMem.stepMemSandList ts pN pE m' s ts').2.2 := by
        intro ts' hts'
        induction ts' with
        | nil =>
          intro _ _ m' hm'
          cases m' with
          | nil => exact MemLe.refl []
          | cons _ _ => simp at hm'
        | cons t tl ih =>
          intro pN pE m' hm'
          simp only [List.map_cons, List.sum_cons] at hm'
          have hml := hts' t (List.mem_cons_self ..) pE (m'.take t.numLeaves) s (by simp; omega)
          let r := stepMem ts t pE (m'.take t.numLeaves) s
          have hmr := ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu)) r.1 r.2.1
            (m'.drop t.numLeaves) (by simp; omega)
          have hcat := MemLe.append hml hmr
          rw [List.take_append_drop] at hcat
          exact hcat
      let r₁ := stepMem ts head active (m.take head.numLeaves) s
      have hcat := MemLe.append h1 (h2 tail iht r₁.1 r₁.2.1 (m.drop head.numLeaves) hdrop)
      rw [List.take_append_drop] at hcat
      exact hcat

/-- **Idempotence of `stepMem`**: applying `stepMem` twice on the same state `s` and activation
flag `active` yields the exact same output `(now, ever, m')`. -/
theorem stepMem_idempotent (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) :
    ∀ (active : Bool) (m : List Bool) (s : S),
      stepMem ts τ active (stepMem ts τ active m s).2.2 s = stepMem ts τ active m s := by
  induction τ using AttackTree.induction with
  | leaf φ =>
    intro active m s
    simp only [stepMem, List.headD_cons]
    cases active <;> cases m.headD false <;> simp
  | node op head tail ihh iht =>
    intro active m s
    have hhead_len := (stepMem_length_and_ever ts head active (m.take head.numLeaves) s).1
    cases op with
    | or =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            stepMem ts t active (stepMem ts t active m s).2.2 s = stepMem ts t active m s) →
          ∀ (m' : List Bool),
            stepMem.stepMemOrList ts active (stepMem.stepMemOrList ts active m' s ts').2.2 s ts' =
              stepMem.stepMemOrList ts active m' s ts' := by
        intro ts' hts'
        induction ts' with
        | nil => intro _; rfl
        | cons t tl ih =>
          intro m'
          have htlen := (stepMem_length_and_ever ts t active (m'.take t.numLeaves) s).1
          simp only [stepMem.stepMemOrList, List.take_left' htlen, List.drop_left' htlen,
            hts' t (List.mem_cons_self ..),
            ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))]
      simp only [stepMem, List.take_left' hhead_len, List.drop_left' hhead_len, ihh, hlist tail iht]
    | and =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            stepMem ts t active (stepMem ts t active m s).2.2 s = stepMem ts t active m s) →
          ∀ (m' : List Bool),
            stepMem.stepMemAndList ts active (stepMem.stepMemAndList ts active m' s ts').2.2 s ts' =
              stepMem.stepMemAndList ts active m' s ts' := by
        intro ts' hts'
        induction ts' with
        | nil => intro _; rfl
        | cons t tl ih =>
          intro m'
          have htlen := (stepMem_length_and_ever ts t active (m'.take t.numLeaves) s).1
          simp only [stepMem.stepMemAndList, List.take_left' htlen, List.drop_left' htlen,
            hts' t (List.mem_cons_self ..),
            ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))]
      simp only [stepMem, List.take_left' hhead_len, List.drop_left' hhead_len, ihh, hlist tail iht]
    | sand =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ active m s,
            stepMem ts t active (stepMem ts t active m s).2.2 s = stepMem ts t active m s) →
          ∀ (pN pE : Bool) (m' : List Bool),
            stepMem.stepMemSandList ts pN pE
              (stepMem.stepMemSandList ts pN pE m' s ts').2.2 s ts' =
              stepMem.stepMemSandList ts pN pE m' s ts' := by
        intro ts' hts'
        induction ts' with
        | nil => intro _ _ _; rfl
        | cons t tl ih =>
          intro pN pE m'
          have htlen := (stepMem_length_and_ever ts t pE (m'.take t.numLeaves) s).1
          simp only [stepMem.stepMemSandList, List.take_left' htlen, List.drop_left' htlen,
            hts' t (List.mem_cons_self ..),
            ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))]
      simp only [stepMem, List.take_left' hhead_len, List.drop_left' hhead_len, ihh, hlist tail iht]

/-- Stepping with `active = false` leaves `initMem τ` unchanged and outputs `(false, false)`. -/
theorem stepMem_false_initMem (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) (s : S) :
    stepMem ts τ false (initMem τ) s = (false, false, initMem τ) := by
  induction τ using AttackTree.induction with
  | leaf φ => simp [stepMem, initMem]
  | node op head tail ihh iht =>
    have htake : (initMem (.node op head tail)).take head.numLeaves = initMem head := by
      simp [initMem, AttackTree.numLeaves_node, List.take_replicate]
    have hdrop : (initMem (.node op head tail)).drop head.numLeaves =
        List.replicate (tail.map AttackTree.numLeaves).sum false := by
      simp [initMem, AttackTree.numLeaves_node, List.drop_replicate]
    have hcat : initMem head ++ List.replicate (tail.map AttackTree.numLeaves).sum false =
        initMem (.node op head tail) := by
      simp only [initMem, AttackTree.numLeaves_node, List.replicate_append_replicate]
    cases op with
    | or =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', stepMem ts t false (initMem t) s = (false, false, initMem t)) →
          stepMem.stepMemOrList ts false
            (List.replicate (ts'.map AttackTree.numLeaves).sum false) s ts' =
            (false, false, List.replicate (ts'.map AttackTree.numLeaves).sum false) := by
        intro ts' hts'
        induction ts' with
        | nil => rfl
        | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, stepMem.stepMemOrList, List.take_replicate,
            List.drop_replicate, Nat.min_eq_left (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          rw [show List.replicate t.numLeaves false = initMem t from rfl,
            hts' t (List.mem_cons_self ..), ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))]
          simp only [initMem, Bool.false_or, List.replicate_append_replicate]
      simp only [stepMem, htake, hdrop, ihh, hlist tail iht, Bool.false_or, hcat]
    | and =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', stepMem ts t false (initMem t) s = (false, false, initMem t)) →
          stepMem.stepMemAndList ts false
            (List.replicate (ts'.map AttackTree.numLeaves).sum false) s ts' =
            (false, ts'.isEmpty, List.replicate (ts'.map AttackTree.numLeaves).sum false) := by
        intro ts' hts'
        induction ts' with
        | nil => rfl
        | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, stepMem.stepMemAndList, List.take_replicate,
            List.drop_replicate, Nat.min_eq_left (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          rw [show List.replicate t.numLeaves false = initMem t from rfl,
            hts' t (List.mem_cons_self ..), ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))]
          simp only [initMem, Bool.false_or, Bool.false_and, List.isEmpty_cons,
            List.replicate_append_replicate]
      simp only [stepMem, htake, hdrop, ihh, hlist tail iht, Bool.false_and, Bool.false_or, hcat]
    | sand =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', stepMem ts t false (initMem t) s = (false, false, initMem t)) →
          stepMem.stepMemSandList ts false false
            (List.replicate (ts'.map AttackTree.numLeaves).sum false) s ts' =
            (false, false, List.replicate (ts'.map AttackTree.numLeaves).sum false) := by
        intro ts' hts'
        induction ts' with
        | nil => rfl
        | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, stepMem.stepMemSandList, List.take_replicate,
            List.drop_replicate, Nat.min_eq_left (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          rw [show List.replicate t.numLeaves false = initMem t from rfl,
            hts' t (List.mem_cons_self ..), ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu))]
          simp only [initMem, List.replicate_append_replicate]
      simp only [stepMem, htake, hdrop, ihh, hlist tail iht, hcat]

/-- If every bit in `m` is `true` (and `m.length = τ.numLeaves`), then `everMem τ m = true`. -/
theorem everMem_of_all_true (τ : AttackTree PropVar) :
    ∀ (m : List Bool), m.length = τ.numLeaves → (∀ b ∈ m, b = true) → everMem τ m = true := by
  induction τ using AttackTree.induction with
  | leaf _ =>
    intro m hm hall
    cases m with
    | nil => simp at hm
    | cons b bs =>
      have hb : b = true := hall b (List.mem_cons_self ..)
      simp [everMem, hb]
  | node op head tail ihh iht =>
    intro m hm hall
    have htake_len : (m.take head.numLeaves).length = head.numLeaves := by
      simp [AttackTree.numLeaves_node] at hm ⊢; omega
    have hdrop_len : (m.drop head.numLeaves).length = (tail.map AttackTree.numLeaves).sum := by
      simp [AttackTree.numLeaves_node] at hm ⊢; omega
    have htake_all : ∀ b ∈ m.take head.numLeaves, b = true := fun b hb =>
      hall b (List.mem_of_mem_take hb)
    have hdrop_all : ∀ b ∈ m.drop head.numLeaves, b = true := fun b hb =>
      hall b (List.mem_of_mem_drop hb)
    have hh := ihh _ htake_len htake_all
    cases op with
    | or => simp [everMem, hh]
    | and =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ m, m.length = t.numLeaves → (∀ b ∈ m, b = true) → everMem t m = true) →
          ∀ m', m'.length = (ts'.map AttackTree.numLeaves).sum → (∀ b ∈ m', b = true) →
            everMem.everMemAndList m' ts' = true := by
        intro ts' hts'
        induction ts' with
        | nil => intro _ _ _; rfl
        | cons t tl ih =>
          intro m' hm' hall'
          simp only [List.map_cons, List.sum_cons] at hm'
          simp only [everMem.everMemAndList, Bool.and_eq_true]
          exact ⟨hts' t (List.mem_cons_self ..) _ (by simp; omega)
              (fun b hb => hall' b (List.mem_of_mem_take hb)),
            ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu)) _ (by simp; omega)
              (fun b hb => hall' b (List.mem_of_mem_drop hb))⟩
      simp [everMem, hh, hlist tail iht _ hdrop_len hdrop_all]
    | sand =>
      have hlist : ∀ (ts' : List (AttackTree PropVar)),
          (∀ t ∈ ts', ∀ m, m.length = t.numLeaves → (∀ b ∈ m, b = true) → everMem t m = true) →
          ∀ m', m'.length = (ts'.map AttackTree.numLeaves).sum → (∀ b ∈ m', b = true) →
            everMem.everMemSandList true m' ts' = true := by
        intro ts' hts'
        induction ts' with
        | nil => intro _ _ _; rfl
        | cons t tl ih =>
          intro m' hm' hall'
          simp only [List.map_cons, List.sum_cons] at hm'
          simp only [everMem.everMemSandList]
          rw [hts' t (List.mem_cons_self ..) _ (by simp; omega)
            (fun b hb => hall' b (List.mem_of_mem_take hb))]
          exact ih (fun u hu => hts' u (List.mem_cons_of_mem _ hu)) _ (by simp; omega)
            (fun b hb => hall' b (List.mem_of_mem_drop hb))
      simp [everMem, hh, hlist tail iht _ hdrop_len hdrop_all]

/-- Therefore, any memory vector `m` of length `τ.numLeaves` with `everMem τ m = false` has
strictly fewer than `τ.numLeaves` `true` bits (`m.count true < τ.numLeaves`). -/
theorem count_true_lt_numLeaves_of_everMem_false (τ : AttackTree PropVar) {m : List Bool}
    (hm : m.length = τ.numLeaves) (hf : everMem τ m = false) :
    m.count true < τ.numLeaves := by
  have hle : m.count true ≤ m.length := List.count_le_length
  have hne : m.count true ≠ m.length := by
    intro heq
    have hall : ∀ b ∈ m, b = true := fun b hb => (List.count_eq_length.mp heq b hb).symm
    have htrue := everMem_of_all_true τ m hm hall
    rw [htrue] at hf
    exact Bool.noConfusion hf
  omega

/-- Running `stepMem` along a list of `(active, state)` pairs starting from memory `m`. -/
noncomputable def runMemAux (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) :
    List Bool → List (Bool × S) → Bool × Bool × List Bool
  | m, [] => (false, everMem τ m, m)
  | m, [(a, s)] => stepMem ts τ a m s
  | m, (a, s) :: rest =>
      let (_, _, m') := stepMem ts τ a m s
      runMemAux ts τ m' rest

/-- Running `stepMem` with constant `active = true` along a path `π` starting from `initMem τ`. -/
noncomputable def runMem (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) (π : List S) :
    Bool × Bool × List Bool :=
  runMemAux ts τ (initMem τ) (π.map (fun s => (true, s)))

/-- Append equation for `runMemAux` when adding a single final step. -/
theorem runMemAux_append_singleton (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    (m : List Bool) (xs : List (Bool × S)) (a : Bool) (s : S) :
    runMemAux ts τ m (xs ++ [(a, s)]) = stepMem ts τ a (runMemAux ts τ m xs).2.2 s := by
  induction xs generalizing m with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append, runMemAux]
      exact ih (stepMem ts τ x.1 m x.2).2.2

/-- Running `runMem` on `π ++ [s]` steps the memory of `runMem` on `π`. -/
theorem runMem_append_singleton (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    (π : List S) (s : S) :
    runMem ts τ (π ++ [s]) = stepMem ts τ true (runMem ts τ π).2.2 s := by
  simp only [runMem, List.map_append, List.map_singleton]
  exact runMemAux_append_singleton ts τ (initMem τ) _ true s

/-- `runMem` on a singleton `[s]` is one step from `initMem τ`. -/
theorem runMem_singleton (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) (s : S) :
    runMem ts τ [s] = stepMem ts τ true (initMem τ) s := by
  simp [runMem, runMemAux]

/-- `everMem` readout of `runMemAux` matches its second component. -/
theorem runMemAux_length_and_ever (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    (m : List Bool) (hm : m.length = τ.numLeaves) (xs : List (Bool × S)) :
    (runMemAux ts τ m xs).2.2.length = τ.numLeaves ∧
    (runMemAux ts τ m xs).2.1 = everMem τ (runMemAux ts τ m xs).2.2 := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨hm, rfl⟩
  | append_singleton xs x _ =>
    rw [runMemAux_append_singleton]
    exact stepMem_length_and_ever ts τ x.1 _ x.2

/-- `runMem` always produces a memory vector of length `τ.numLeaves` whose `everMem` matches
its `ever` flag. -/
theorem runMem_length_and_ever (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    (π : List S) :
    (runMem ts τ π).2.2.length = τ.numLeaves ∧
    (runMem ts τ π).2.1 = everMem τ (runMem ts τ π).2.2 :=
  runMemAux_length_and_ever ts τ (initMem τ) (length_initMem τ) _

/-- Leading `false`-activation steps from `initMem τ` are ignored. -/
theorem runMemAux_false_prefix (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    (us : List S) (vs : List (Bool × S)) (hvs : vs ≠ []) :
    runMemAux ts τ (initMem τ) (us.map (fun s => (false, s)) ++ vs) =
      runMemAux ts τ (initMem τ) vs := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have hne : us.map (fun s => (false, s)) ++ vs ≠ [] := by
      intro h
      exact hvs (List.append_eq_nil_iff.mp h).2
    cases hrest : us.map (fun s => (false, s)) ++ vs with
    | nil => exact (hne hrest).elim
    | cons y ys =>
      simp only [List.map_cons, List.cons_append, hrest, runMemAux, stepMem_false_initMem]
      rw [← hrest]
      exact ih

private theorem zip_map_self {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun a => (a, f a) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem replicate_sum_numLeaves (l : List (AttackTree PropVar)) :
    List.replicate (l.map AttackTree.numLeaves).sum false = (l.map initMem).flatten := by
  induction l with
  | nil => rfl
  | cons t tl ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, ← ih, initMem,
      List.replicate_append_replicate]

private noncomputable def everTrace (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) :
    List Bool → List (Bool × S) → List (Bool × S)
  | _, [] => []
  | m, (a, s) :: rest =>
      let (_, e, m') := stepMem ts τ a m s
      (e, s) :: everTrace ts τ m' rest

private theorem everTrace_append_singleton (ts : TransitionSystem S PropVar)
    (τ : AttackTree PropVar) (m : List Bool) (xs : List (Bool × S)) (a : Bool) (s : S) :
    everTrace ts τ m (xs ++ [(a, s)]) =
      everTrace ts τ m xs ++ [((stepMem ts τ a (runMemAux ts τ m xs).2.2 s).2.1, s)] := by
  induction xs generalizing m with
  | nil => simp [everTrace, runMemAux]
  | cons x rest ih =>
    cases rest with
    | nil => simp [everTrace, runMemAux]
    | cons y ys =>
      simp only [List.cons_append, everTrace, runMemAux]
      exact congrArg _ (ih (stepMem ts τ x.1 m x.2).2.2)

private theorem length_everTrace (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    (m : List Bool) (xs : List (Bool × S)) :
    (everTrace ts τ m xs).length = xs.length := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp [everTrace, ih]

private theorem getElem_everTrace (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    (m : List Bool) (xs : List (Bool × S)) (i : ℕ) (hi : i < xs.length) :
    (everTrace ts τ m xs)[i]'(by rw [length_everTrace]; exact hi) =
      ((runMemAux ts τ m (xs.take (i + 1))).2.1, xs[i].2) := by
  induction xs generalizing m i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [everTrace, runMemAux]
    | succ j =>
      simp only [everTrace, List.getElem_cons_succ]
      rw [ih (stepMem ts τ x.1 m x.2).2.2 j (by simpa using hi)]
      cases htake : xs.take (j + 1) with
      | nil =>
        have hlen : (xs.take (j + 1)).length = 0 := by rw [htake]; rfl
        simp only [List.length_take] at hlen
        have : xs.length = 0 := by omega
        simp [this] at hi
      | cons y ys =>
        simp [List.take_succ_cons, htake, runMemAux]

private theorem runMemAux_or (ts : TransitionSystem S PropVar) (head : AttackTree PropVar)
    (tail : List (AttackTree PropVar)) (xs : List (Bool × S)) (hxs : xs ≠ []) :
    (runMemAux ts (.node .or head tail) (initMem (.node .or head tail)) xs).1 =
      (head :: tail).any (fun t => (runMemAux ts t (initMem t) xs).1) ∧
    (runMemAux ts (.node .or head tail) (initMem (.node .or head tail)) xs).2.1 =
      (head :: tail).any (fun t => (runMemAux ts t (initMem t) xs).2.1) ∧
    (runMemAux ts (.node .or head tail) (initMem (.node .or head tail)) xs).2.2 =
      ((head :: tail).map (fun t => (runMemAux ts t (initMem t) xs).2.2)).flatten := by
  induction xs using List.reverseRecOn with
  | nil => exact (hxs rfl).elim
  | append_singleton xs x ih =>
    rcases x with ⟨a, s⟩
    have hsplit : ∀ (ts' : List (AttackTree PropVar)) (ms : List (List Bool)),
        List.Forall₂ (fun t m => m.length = t.numLeaves) ts' ms →
        stepMem.stepMemOrList ts a ms.flatten s ts' =
          ((ts'.zip ms).any (fun p => (stepMem ts p.1 a p.2 s).1),
           (ts'.zip ms).any (fun p => (stepMem ts p.1 a p.2 s).2.1),
           ((ts'.zip ms).map (fun p => (stepMem ts p.1 a p.2 s).2.2)).flatten) := by
      intro ts' ms hms
      induction hms with
      | nil => rfl
      | cons hm₀ _ ihs =>
        simp only [List.flatten_cons, stepMem.stepMemOrList, List.take_left' hm₀,
          List.drop_left' hm₀, ihs, List.zip_cons_cons, List.any_cons, List.map_cons]
    have hmem_prev :
        (runMemAux ts (.node .or head tail) (initMem (.node .or head tail)) xs).2.2 =
          ((head :: tail).map (fun t => (runMemAux ts t (initMem t) xs).2.2)).flatten := by
      cases xs with
      | nil =>
        simp only [runMemAux, List.map_cons, List.flatten_cons]
        rw [← replicate_sum_numLeaves]
        simp only [initMem, AttackTree.numLeaves_node, List.replicate_append_replicate]
      | cons y ys => exact (ih (List.cons_ne_nil _ _)).2.2
    rw [runMemAux_append_singleton, hmem_prev]
    have hlen_head : (runMemAux ts head (initMem head) xs).2.2.length = head.numLeaves :=
      (runMemAux_length_and_ever ts head (initMem head) (length_initMem head) xs).1
    have hstep_tl := hsplit tail (tail.map fun t => (runMemAux ts t (initMem t) xs).2.2)
      (List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun t _ =>
        (runMemAux_length_and_ever ts t (initMem t) (length_initMem t) xs).1)
    rw [zip_map_self] at hstep_tl
    simp only [List.map_cons, List.flatten_cons, stepMem, List.take_left' hlen_head,
      List.drop_left' hlen_head, hstep_tl, List.any_cons, List.any_map, List.map_map]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Function.comp_def, runMemAux_append_singleton]

private theorem runMemAux_and (ts : TransitionSystem S PropVar) (head : AttackTree PropVar)
    (tail : List (AttackTree PropVar)) (xs : List (Bool × S)) (hxs : xs ≠ []) :
    (runMemAux ts (.node .and head tail) (initMem (.node .and head tail)) xs).1 =
      ((head :: tail).any (fun t => (runMemAux ts t (initMem t) xs).1) &&
       (head :: tail).all (fun t => (runMemAux ts t (initMem t) xs).2.1)) ∧
    (runMemAux ts (.node .and head tail) (initMem (.node .and head tail)) xs).2.1 =
      (head :: tail).all (fun t => (runMemAux ts t (initMem t) xs).2.1) ∧
    (runMemAux ts (.node .and head tail) (initMem (.node .and head tail)) xs).2.2 =
      ((head :: tail).map (fun t => (runMemAux ts t (initMem t) xs).2.2)).flatten := by
  induction xs using List.reverseRecOn with
  | nil => exact (hxs rfl).elim
  | append_singleton xs x ih =>
    rcases x with ⟨a, s⟩
    have hsplit : ∀ (ts' : List (AttackTree PropVar)) (ms : List (List Bool)),
        List.Forall₂ (fun t m => m.length = t.numLeaves) ts' ms →
        stepMem.stepMemAndList ts a ms.flatten s ts' =
          ((ts'.zip ms).any (fun p => (stepMem ts p.1 a p.2 s).1),
           (ts'.zip ms).all (fun p => (stepMem ts p.1 a p.2 s).2.1),
           ((ts'.zip ms).map (fun p => (stepMem ts p.1 a p.2 s).2.2)).flatten) := by
      intro ts' ms hms
      induction hms with
      | nil => rfl
      | cons hm₀ _ ihs =>
        simp only [List.flatten_cons, stepMem.stepMemAndList, List.take_left' hm₀,
          List.drop_left' hm₀, ihs, List.zip_cons_cons, List.any_cons, List.all_cons,
          List.map_cons]
    have hmem_prev :
        (runMemAux ts (.node .and head tail) (initMem (.node .and head tail)) xs).2.2 =
          ((head :: tail).map (fun t => (runMemAux ts t (initMem t) xs).2.2)).flatten := by
      cases xs with
      | nil =>
        simp only [runMemAux, List.map_cons, List.flatten_cons]
        rw [← replicate_sum_numLeaves]
        simp only [initMem, AttackTree.numLeaves_node, List.replicate_append_replicate]
      | cons y ys => exact (ih (List.cons_ne_nil _ _)).2.2
    rw [runMemAux_append_singleton, hmem_prev]
    have hlen_head : (runMemAux ts head (initMem head) xs).2.2.length = head.numLeaves :=
      (runMemAux_length_and_ever ts head (initMem head) (length_initMem head) xs).1
    have hstep_tl := hsplit tail (tail.map fun t => (runMemAux ts t (initMem t) xs).2.2)
      (List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun t _ =>
        (runMemAux_length_and_ever ts t (initMem t) (length_initMem t) xs).1)
    rw [zip_map_self] at hstep_tl
    simp only [List.map_cons, List.flatten_cons, stepMem, List.take_left' hlen_head,
      List.drop_left' hlen_head, hstep_tl, List.any_cons, List.all_cons, List.any_map,
      List.all_map, List.map_map]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Function.comp_def, runMemAux_append_singleton]

private theorem runMemAux_sand_cons (ts : TransitionSystem S PropVar)
    (head t : AttackTree PropVar) (tail : List (AttackTree PropVar))
    (xs : List (Bool × S)) (hxs : xs ≠ []) :
    (runMemAux ts (.node .sand head (t :: tail))
        (initMem (.node .sand head (t :: tail))) xs).1 =
      (runMemAux ts (.node .sand t tail) (initMem (.node .sand t tail))
        (everTrace ts head (initMem head) xs)).1 ∧
    (runMemAux ts (.node .sand head (t :: tail))
        (initMem (.node .sand head (t :: tail))) xs).2.1 =
      (runMemAux ts (.node .sand t tail) (initMem (.node .sand t tail))
        (everTrace ts head (initMem head) xs)).2.1 ∧
    (runMemAux ts (.node .sand head (t :: tail))
        (initMem (.node .sand head (t :: tail))) xs).2.2 =
      (runMemAux ts head (initMem head) xs).2.2 ++
        (runMemAux ts (.node .sand t tail) (initMem (.node .sand t tail))
          (everTrace ts head (initMem head) xs)).2.2 := by
  induction xs using List.reverseRecOn with
  | nil => exact (hxs rfl).elim
  | append_singleton xs x ih =>
    rcases x with ⟨a, s⟩
    have hmem_prev :
        (runMemAux ts (.node .sand head (t :: tail))
          (initMem (.node .sand head (t :: tail))) xs).2.2 =
        (runMemAux ts head (initMem head) xs).2.2 ++
          (runMemAux ts (.node .sand t tail) (initMem (.node .sand t tail))
            (everTrace ts head (initMem head) xs)).2.2 := by
      cases xs with
      | nil =>
        simp only [runMemAux, everTrace, initMem, AttackTree.numLeaves_node, List.map_cons,
          List.sum_cons]
        rw [List.replicate_append_replicate]
      | cons y ys => exact (ih (List.cons_ne_nil _ _)).2.2
    have hlen_head : (runMemAux ts head (initMem head) xs).2.2.length = head.numLeaves :=
      (runMemAux_length_and_ever ts head (initMem head) (length_initMem head) xs).1
    rw [runMemAux_append_singleton, hmem_prev, everTrace_append_singleton,
      runMemAux_append_singleton, runMemAux_append_singleton]
    simp only [stepMem, List.take_left' hlen_head, List.drop_left' hlen_head,
      stepMem.stepMemSandList, and_self]

private theorem runMemAux_sand_nil (ts : TransitionSystem S PropVar)
    (head : AttackTree PropVar) (xs : List (Bool × S)) (hxs : xs ≠ []) :
    runMemAux ts (.node .sand head []) (initMem (.node .sand head [])) xs =
      runMemAux ts head (initMem head) xs := by
  induction xs using List.reverseRecOn with
  | nil => exact (hxs rfl).elim
  | append_singleton xs x ih =>
    have hprev : (runMemAux ts (.node .sand head []) (initMem (.node .sand head [])) xs).2.2 =
        (runMemAux ts head (initMem head) xs).2.2 := by
      cases xs with
      | nil => simp [runMemAux, initMem]
      | cons y ys => exact congrArg (fun p => p.2.2) (ih (List.cons_ne_nil _ _))
    have hlen : (runMemAux ts head (initMem head) xs).2.2.length = head.numLeaves :=
      (runMemAux_length_and_ever ts head (initMem head) (length_initMem head) xs).1
    rw [runMemAux_append_singleton, runMemAux_append_singleton, hprev]
    simp [stepMem, stepMem.stepMemSandList, List.take_of_length_le (le_of_eq hlen)]

/-- **Fundamental correctness theorem for the leaf-bit automaton**: for every attack tree `τ`
and every valid path `π` of `ts`, running `runMem ts τ π` produces:
1. `now = true ↔ π ∈ pathSemantics ts τ`,
2. `ever = true ↔ ∃ π', π' <+: π ∧ π' ∈ pathSemantics ts τ`. -/
theorem runMem_iff_pathSemantics (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) :
    ∀ (π : List S), ts.IsPath π →
      ((runMem ts τ π).1 = true ↔ π ∈ pathSemantics ts τ) ∧
      ((runMem ts τ π).2.1 = true ↔ ∃ π', π' <+: π ∧ π' ∈ pathSemantics ts τ) := by
  induction τ using AttackTree.induction with
  | leaf φ =>
    intro π hπ
    have hpart1 : ∀ (w : List S), ts.IsPath w →
        ((runMem ts (.leaf φ) w).1 = true ↔ w ∈ pathSemantics ts (.leaf φ)) := by
      intro w hw
      cases w using List.reverseRecOn with
      | nil => exact (hw.ne_nil rfl).elim
      | append_singleton u s =>
        rw [runMem_append_singleton]
        simp only [stepMem, Bool.true_and, decide_eq_true_eq, mem_pathSemantics_leaf]
        exact ⟨fun hsat => ⟨hw, by simpa using hsat⟩, fun ⟨_, hsat⟩ => by simpa using hsat⟩
    refine ⟨hpart1 π hπ, ?_⟩
    have hpart2 : ∀ (w : List S), ts.IsPath w →
        ((runMem ts (.leaf φ) w).2.1 = true ↔
          ∃ w', w' <+: w ∧ w' ∈ pathSemantics ts (.leaf φ)) := by
      intro w hw
      induction w using List.reverseRecOn with
      | nil => exact (hw.ne_nil rfl).elim
      | append_singleton u' s' ih =>
        rw [runMem_append_singleton]
        simp only [stepMem, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        cases u' with
        | nil =>
          simp only [runMem, List.map_nil, runMemAux, initMem, AttackTree.numLeaves_leaf,
            List.replicate_one, List.headD_cons, Bool.false_eq_true, false_or, List.nil_append]
          constructor
          · intro hsat
            exact ⟨[s'], List.prefix_rfl, hw, by simpa using hsat⟩
          · rintro ⟨w', hpref, hw', hsat⟩
            have hw'eq : w' = [s'] := by
              obtain ⟨r, hr⟩ := hpref
              cases w' with
              | nil => exact (hw'.ne_nil rfl).elim
              | cons x xs =>
                cases xs with
                | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
                  rw [hr.1]
                | cons _ _ => simp at hr
            subst hw'eq
            simpa using hsat
        | cons a as =>
          have hu' : ts.IsPath (a :: as) :=
            IsStepChain.of_prefix hw (List.prefix_append _ _) (List.cons_ne_nil _ _)
          have hhead : (runMem ts (.leaf φ) (a :: as)).2.2.headD false =
              (runMem ts (.leaf φ) (a :: as)).2.1 :=
            (runMem_length_and_ever ts (.leaf φ) (a :: as)).2.symm
          rw [hhead, ih hu']
          constructor
          · rintro (⟨w', hpref, hmem⟩ | hsat)
            · exact ⟨w', hpref.trans (List.prefix_append _ _), hmem⟩
            · exact ⟨(a :: as) ++ [s'], List.prefix_rfl, hw, by simpa using hsat⟩
          · rintro ⟨w', hpref, hmem⟩
            by_cases heq : w' = (a :: as) ++ [s']
            · subst heq
              exact .inr (by simpa using hmem.2)
            · left
              have hle_a : w'.length ≤ (a :: as).length := by
                have hle := hpref.length_le
                have hne_len : w'.length ≠ ((a :: as) ++ [s']).length := fun h =>
                  heq (List.IsPrefix.eq_of_length hpref h)
                simp only [List.length_append, List.length_singleton] at hle hne_len
                omega
              have hpref' : w' <+: a :: as := by
                obtain ⟨r, hr⟩ := hpref
                have htake := congrArg (List.take (a :: as).length) hr
                rw [List.take_left, List.take_append, List.take_of_length_le hle_a] at htake
                exact ⟨r.take ((a :: as).length - w'.length), htake⟩
              exact ⟨w', hpref', hmem⟩
    exact hpart2 π hπ
  | node op head tail ihh iht =>
    intro π hπ
    have hne : (π.map fun s => (true, s)) ≠ [] := by simp [hπ.ne_nil]
    cases op with
    | or =>
      have hdecomp := runMemAux_or ts head tail (π.map fun s => (true, s)) hne
      constructor
      · rw [runMem, hdecomp.1, List.any_eq_true, mem_pathSemantics_or]
        refine exists_congr fun t => and_congr_right fun ht => ?_
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact (ihh π hπ).1
        · exact (iht t ht' π hπ).1
      · rw [runMem, hdecomp.2.1, List.any_eq_true]
        constructor
        · rintro ⟨t, ht, hev⟩
          obtain ⟨π', hpref, hmem⟩ : ∃ π', π' <+: π ∧ π' ∈ pathSemantics ts t := by
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact (ihh π hπ).2.mp hev
            · exact (iht t ht' π hπ).2.mp hev
          exact ⟨π', hpref, (mem_pathSemantics_or ts head tail).mpr ⟨t, ht, hmem⟩⟩
        · rintro ⟨π', hpref, hmem⟩
          obtain ⟨t, ht, htmem⟩ := (mem_pathSemantics_or ts head tail).mp hmem
          refine ⟨t, ht, ?_⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact (ihh π hπ).2.mpr ⟨π', hpref, htmem⟩
          · exact (iht t ht' π hπ).2.mpr ⟨π', hpref, htmem⟩
    | and =>
      have hdecomp := runMemAux_and ts head tail (π.map fun s => (true, s)) hne
      constructor
      · rw [runMem, hdecomp.1, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
          mem_pathSemantics_and]
        refine and_congr ?_ ?_
        · refine exists_congr fun t => and_congr_right fun ht => ?_
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact (ihh π hπ).1
          · exact (iht t ht' π hπ).1
        · refine forall_congr' fun t => imp_congr_right fun ht => ?_
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ((ihh π hπ).2).trans (by simp [and_comm])
          · exact ((iht t ht' π hπ).2).trans (by simp [and_comm])
      · rw [runMem, hdecomp.2.1, List.all_eq_true]
        constructor
        · intro hall
          have hall' : ∀ t ∈ head :: tail, ∃ π', π' <+: π ∧ π' ∈ pathSemantics ts t := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact (ihh π hπ).2.mp (hall t ht)
            · exact (iht t ht' π hπ).2.mp (hall t ht)
          have hpick : ∀ (l : List (AttackTree PropVar)), l ≠ [] →
              (∀ t ∈ l, ∃ π', π' <+: π ∧ π' ∈ pathSemantics ts t) →
              ∃ πm, πm <+: π ∧ (∃ t ∈ l, πm ∈ pathSemantics ts t) ∧
                ∀ t ∈ l, ∃ π' ∈ pathSemantics ts t, π' <+: πm := by
            intro l
            induction l with
            | nil => intro h; exact (h rfl).elim
            | cons a as ih =>
              intro _ hal
              obtain ⟨πa, hpa, hma⟩ := hal a (List.mem_cons_self ..)
              cases as with
              | nil =>
                refine ⟨πa, hpa, ⟨a, List.mem_cons_self .., hma⟩, fun t ht => ?_⟩
                rcases List.mem_singleton.mp ht with rfl
                exact ⟨πa, hma, List.prefix_rfl⟩
              | cons b bs =>
                obtain ⟨πb, hpb, ⟨tb, htb, hmb⟩, hallb⟩ :=
                  ih (List.cons_ne_nil _ _) (fun t ht => hal t (List.mem_cons_of_mem _ ht))
                rcases prefix_total_of_prefix hpa hpb with hab | hba
                · refine ⟨πb, hpb, ⟨tb, List.mem_cons_of_mem _ htb, hmb⟩, fun t ht => ?_⟩
                  rcases List.mem_cons.mp ht with rfl | ht'
                  · exact ⟨πa, hma, hab⟩
                  · exact hallb t ht'
                · refine ⟨πa, hpa, ⟨a, List.mem_cons_self .., hma⟩, fun t ht => ?_⟩
                  rcases List.mem_cons.mp ht with rfl | ht'
                  · exact ⟨πa, hma, List.prefix_rfl⟩
                  · obtain ⟨π', hm', hp'⟩ := hallb t ht'
                    exact ⟨π', hm', hp'.trans hba⟩
          obtain ⟨πm, hpm, hmemm, hallm⟩ := hpick (head :: tail) (List.cons_ne_nil _ _) hall'
          exact ⟨πm, hpm, (mem_pathSemantics_and ts head tail).mpr ⟨hmemm, hallm⟩⟩
        · rintro ⟨π', hpref, hmem⟩ t ht
          obtain ⟨-, hall'⟩ := (mem_pathSemantics_and ts head tail).mp hmem
          obtain ⟨πt, hmt, hpt⟩ := hall' t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact (ihh π hπ).2.mpr ⟨πt, hpt.trans hpref, hmt⟩
          · exact (iht t ht' π hπ).2.mpr ⟨πt, hpt.trans hpref, hmt⟩
    | sand =>
      have hsand : ∀ (h₀ : AttackTree PropVar) (tl : List (AttackTree PropVar)),
          (∀ w, ts.IsPath w →
            ((runMem ts h₀ w).1 = true ↔ w ∈ pathSemantics ts h₀) ∧
            ((runMem ts h₀ w).2.1 = true ↔ ∃ w', w' <+: w ∧ w' ∈ pathSemantics ts h₀)) →
          (∀ t ∈ tl, ∀ w, ts.IsPath w →
            ((runMem ts t w).1 = true ↔ w ∈ pathSemantics ts t) ∧
            ((runMem ts t w).2.1 = true ↔ ∃ w', w' <+: w ∧ w' ∈ pathSemantics ts t)) →
          ∀ w, ts.IsPath w →
            ((runMem ts (.node .sand h₀ tl) w).1 = true ↔
              w ∈ pathSemantics ts (.node .sand h₀ tl)) ∧
            ((runMem ts (.node .sand h₀ tl) w).2.1 = true ↔
              ∃ w', w' <+: w ∧ w' ∈ pathSemantics ts (.node .sand h₀ tl)) := by
        intro h₀ tl
        induction tl generalizing h₀ with
        | nil =>
          intro hh₀ _ w hw
          have hne' : (w.map fun s => (true, s)) ≠ [] := by simp [hw.ne_nil]
          rw [runMem, runMemAux_sand_nil ts h₀ _ hne', pathSemantics_sand_nil]
          exact hh₀ w hw
        | cons t tl' ih_tl =>
          intro hh₀ htl w hw
          have hne' : (w.map fun s => (true, s)) ≠ [] := by simp [hw.ne_nil]
          have hdecomp := runMemAux_sand_cons ts h₀ t tl' (w.map fun s => (true, s)) hne'
          set τ₂ := AttackTree.node .sand t tl'
          have hτ₂ := ih_tl t (htl t (List.mem_cons_self ..))
            (fun u hu => htl u (List.mem_cons_of_mem _ hu))
          set tr := everTrace ts h₀ (initMem h₀) (w.map fun s => (true, s))
          have htr_len : tr.length = w.length := by simp [tr, length_everTrace]
          have htr_get : ∀ (i : ℕ) (hi : i < w.length),
              tr[i]'(by rw [htr_len]; exact hi) = ((runMem ts h₀ (w.take (i + 1))).2.1, w[i]) := by
            intro i hi
            have hg := getElem_everTrace ts h₀ (initMem h₀) (w.map fun s => (true, s)) i
              (by simpa using hi)
            simpa [tr, runMem, List.map_take] using hg
          by_cases hev : (runMem ts h₀ w).2.1 = true
          · have hw_sub : w.length - 1 + 1 = w.length := by
              have := List.length_pos_iff.mpr hw.ne_nil
              omega
            have hex : ∃ i < w.length, (runMem ts h₀ (w.take (i + 1))).2.1 = true :=
              ⟨w.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hw.ne_nil) Nat.zero_lt_one,
                by simpa [hw_sub] using hev⟩
            classical
            let p₀ := Nat.find hex
            have hp₀_spec : p₀ < w.length ∧ (runMem ts h₀ (w.take (p₀ + 1))).2.1 = true :=
              Nat.find_spec hex
            have hp₀_lt : p₀ < w.length := hp₀_spec.1
            have hp₀_min : ∀ j < p₀, (runMem ts h₀ (w.take (j + 1))).2.1 = false := by
              intro j hj
              have hnot := Nat.find_min hex hj
              cases hval : (runMem ts h₀ (w.take (j + 1))).2.1
              · rfl
              · exact (hnot ⟨by omega, hval⟩).elim
            have hp₀_ge : ∀ j (hj : j < w.length), p₀ ≤ j →
                (runMem ts h₀ (w.take (j + 1))).2.1 = true := by
              intro j hj hle
              have hwj : ts.IsPath (w.take (j + 1)) :=
                IsStepChain.of_prefix hw (List.take_prefix _ _) (by simp [hw.ne_nil])
              have hwp₀ : ts.IsPath (w.take (p₀ + 1)) :=
                IsStepChain.of_prefix hw (List.take_prefix _ _) (by simp [hw.ne_nil])
              obtain ⟨w', hpref', hmem'⟩ := (hh₀ _ hwp₀).2.mp hp₀_spec.2
              have hpref_j : w.take (p₀ + 1) <+: w.take (j + 1) := by
                have htk : w.take (p₀ + 1) = (w.take (j + 1)).take (p₀ + 1) := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                rw [htk]
                exact List.take_prefix _ _
              exact (hh₀ _ hwj).2.mpr ⟨w', hpref'.trans hpref_j, hmem'⟩
            have hp₀_mem : w.take (p₀ + 1) ∈ pathSemantics ts h₀ := by
              have hwp₀ : ts.IsPath (w.take (p₀ + 1)) :=
                IsStepChain.of_prefix hw (List.take_prefix _ _) (by simp [hw.ne_nil])
              obtain ⟨w', hpref', hmem'⟩ := (hh₀ _ hwp₀).2.mp hp₀_spec.2
              have hw'_ne : w' ≠ [] := (pathSemantics_subset_paths ts h₀ hmem').ne_nil
              have hw'_len : w'.length ≤ p₀ + 1 := by
                have := hpref'.length_le
                simp only [List.length_take] at this
                omega
              by_cases heq : w'.length = p₀ + 1
              · have hlen_eq : w'.length = (w.take (p₀ + 1)).length := by
                  simp [heq]; omega
                rwa [List.IsPrefix.eq_of_length hpref' hlen_eq] at hmem'
              · have hj_lt : w'.length - 1 < p₀ := by
                  have := List.length_pos_iff.mpr hw'_ne
                  omega
                have hw'_eq : w' = w.take (w'.length - 1 + 1) := by
                  have hsub : w'.length - 1 + 1 = w'.length := by
                    have := List.length_pos_iff.mpr hw'_ne; omega
                  rw [hsub]
                  have hp := hpref'.trans (List.take_prefix (p₀ + 1) w)
                  obtain ⟨r, hr⟩ := hp
                  have := congrArg (List.take w'.length) hr
                  rw [List.take_left] at this
                  exact this
                have hwj : ts.IsPath (w.take (w'.length - 1 + 1)) :=
                  IsStepChain.of_prefix hw (List.take_prefix _ _) (by simp [hw.ne_nil])
                have htrue := (hh₀ _ hwj).2.mpr ⟨w', hw'_eq ▸ List.prefix_rfl, hmem'⟩
                rw [hp₀_min (w'.length - 1) hj_lt] at htrue
                exact Bool.noConfusion htrue
            have htr_eq : tr = (w.take p₀).map (fun s => (false, s)) ++
                (w.drop p₀).map (fun s => (true, s)) := by
              apply List.ext_getElem
              · simp [htr_len]; omega
              · intro i hi₁ hi₂
                have hiw : i < w.length := by rwa [htr_len] at hi₁
                rw [htr_get i hiw]
                by_cases hip : i < p₀
                · rw [List.getElem_append_left (by simp; omega)]
                  simp [hp₀_min i hip]
                · rw [List.getElem_append_right (by simp; omega)]
                  simp only [List.length_map, List.getElem_map, List.getElem_drop,
                    hp₀_ge i hiw (by omega)]
                  congr 2
                  simp [Nat.min_eq_left (le_of_lt hp₀_lt)]
                  omega
            have hdrop_ne : (w.drop p₀).map (fun s => (true, s)) ≠ [] := by
              simp only [ne_eq, List.map_eq_nil_iff, List.drop_eq_nil_iff]
              omega
            have hrun_eq : runMemAux ts τ₂ (initMem τ₂) tr = runMem ts τ₂ (w.drop p₀) := by
              rw [htr_eq, runMemAux_false_prefix ts τ₂ (w.take p₀) _ hdrop_ne, runMem]
            have hdrop_path : ts.IsPath (w.drop p₀) :=
              IsStepChain.of_suffix hw (List.drop_suffix p₀ w) (by
                intro h; exact hdrop_ne (by simp [h]))
            have hnow_iff : w.drop p₀ ∈ pathSemantics ts τ₂ ↔
                w ∈ pathSemantics ts (.node .sand h₀ (t :: tl')) := by
              rw [pathSemantics_sand_cons]
              constructor
              · intro hmem₂
                have htake_eq : w.take (p₀ + 1) = w.take p₀ ++ [w[p₀]] :=
                  List.take_succ_eq_append_getElem hp₀_lt
                have hdrop_eq : w.drop p₀ = w[p₀] :: w.drop (p₀ + 1) :=
                  List.drop_eq_getElem_cons hp₀_lt
                refine ⟨w.take p₀, w[p₀], w.drop (p₀ + 1), htake_eq ▸ hp₀_mem, hdrop_eq ▸ hmem₂, ?_⟩
                rw [← hdrop_eq, List.take_append_drop]
              · rintro ⟨u, s, v, hu, hv, hw_eq⟩
                have hu_len : u.length < w.length := by
                  have := congrArg List.length hw_eq
                  simp at this
                  omega
                have hu_take : w.take (u.length + 1) = u ++ [s] := by
                  rw [hw_eq]
                  have : u ++ s :: v = (u ++ [s]) ++ v := by simp
                  rw [this, List.take_left' (by simp)]
                have hp₀_le_u : p₀ ≤ u.length := by
                  by_contra hlt
                  have hwu : ts.IsPath (w.take (u.length + 1)) :=
                    IsStepChain.of_prefix hw (List.take_prefix _ _) (by simp [hw.ne_nil])
                  have htrue := (hh₀ _ hwu).2.mpr ⟨u ++ [s], hu_take ▸ List.prefix_rfl, hu⟩
                  rw [hp₀_min u.length (by omega)] at htrue
                  exact Bool.noConfusion htrue
                have hmid_path : ts.IsPath ((u.drop p₀) ++ [s]) := by
                  have hsub : (u.drop p₀) ++ [s] = (u ++ [s]).drop p₀ := by
                    rw [List.drop_append_of_le_length hp₀_le_u]
                  rw [hsub]
                  exact IsStepChain.of_suffix (pathSemantics_subset_paths ts h₀ hu)
                    (List.drop_suffix p₀ _) (by
                      intro h; rw [List.drop_eq_nil_iff] at h; simp at h; omega)
                have hdrop_split : w.drop p₀ = (u.drop p₀) ++ s :: v := by
                  rw [hw_eq, List.drop_append_of_le_length hp₀_le_u]
                rw [hdrop_split]
                exact mem_pathSemantics_append_left ts τ₂ hmid_path hv
            constructor
            · rw [runMem, hdecomp.1, hrun_eq, (hτ₂ _ hdrop_path).1, hnow_iff]
            · rw [runMem, hdecomp.2.1, hrun_eq, (hτ₂ _ hdrop_path).2]
              constructor
              · rintro ⟨v', hv'pref, hv'mem⟩
                have hv'ne : v' ≠ [] := (pathSemantics_subset_paths ts τ₂ hv'mem).ne_nil
                obtain ⟨r, hr⟩ := hv'pref
                have htake_eq : w.take (p₀ + 1) = w.take p₀ ++ [w[p₀]] :=
                  List.take_succ_eq_append_getElem hp₀_lt
                have hdrop_eq : w.drop p₀ = w[p₀] :: w.drop (p₀ + 1) :=
                  List.drop_eq_getElem_cons hp₀_lt
                cases v' with
                | nil => exact (hv'ne rfl).elim
                | cons s' tail' =>
                  have hs' : s' = w[p₀] := by
                    rw [hdrop_eq, List.cons_append] at hr
                    exact (List.cons.inj hr).1
                  subst hs'
                  refine ⟨w.take p₀ ++ w[p₀] :: tail', ?_, ?_⟩
                  · refine ⟨r, ?_⟩
                    rw [List.append_assoc, hr, List.take_append_drop]
                  · rw [pathSemantics_sand_cons]
                    exact ⟨w.take p₀, w[p₀], tail', htake_eq ▸ hp₀_mem, hv'mem, rfl⟩
              · rintro ⟨w', hw'pref, hw'mem⟩
                rw [pathSemantics_sand_cons] at hw'mem
                obtain ⟨u, s, v, hu, hv, rfl⟩ := hw'mem
                have hulen : u.length < w.length := by
                  have := hw'pref.length_le
                  simp at this
                  omega
                have hu_take : w.take (u.length + 1) = u ++ [s] := by
                  obtain ⟨r, hr⟩ := hw'pref
                  rw [← hr]
                  have : (u ++ s :: v) ++ r = (u ++ [s]) ++ (v ++ r) := by simp [List.append_assoc]
                  rw [this, List.take_left' (by simp)]
                have hp₀_le_u : p₀ ≤ u.length := by
                  by_contra hlt
                  have hwu : ts.IsPath (w.take (u.length + 1)) :=
                    IsStepChain.of_prefix hw (List.take_prefix _ _) (by simp [hw.ne_nil])
                  have htrue := (hh₀ _ hwu).2.mpr ⟨u ++ [s], hu_take ▸ List.prefix_rfl, hu⟩
                  rw [hp₀_min u.length (by omega)] at htrue
                  exact Bool.noConfusion htrue
                have hmid_path : ts.IsPath ((u.drop p₀) ++ [s]) := by
                  have hsub : (u.drop p₀) ++ [s] = (u ++ [s]).drop p₀ := by
                    rw [List.drop_append_of_le_length hp₀_le_u]
                  rw [hsub]
                  exact IsStepChain.of_suffix (pathSemantics_subset_paths ts h₀ hu)
                    (List.drop_suffix p₀ _) (by
                      intro h; rw [List.drop_eq_nil_iff] at h; simp at h; omega)
                refine ⟨u.drop p₀ ++ s :: v, ?_, mem_pathSemantics_append_left ts τ₂ hmid_path hv⟩
                obtain ⟨r, hr⟩ := hw'pref
                rw [← hr, List.drop_append_of_le_length (by simp; omega),
                  List.drop_append_of_le_length hp₀_le_u]
                exact List.prefix_append _ _
          · have hall_false : ∀ i (hi : i < w.length),
                (runMem ts h₀ (w.take (i + 1))).2.1 = false := by
              intro i hi
              cases hval : (runMem ts h₀ (w.take (i + 1))).2.1
              · rfl
              · exfalso
                apply hev
                have hwi : ts.IsPath (w.take (i + 1)) :=
                  IsStepChain.of_prefix hw (List.take_prefix _ _) (by simp [hw.ne_nil])
                obtain ⟨w', hpref', hmem'⟩ := (hh₀ _ hwi).2.mp hval
                exact (hh₀ _ hw).2.mpr ⟨w', hpref'.trans (List.take_prefix _ _), hmem'⟩
            have htr_false : tr = w.map (fun s => (false, s)) := by
              apply List.ext_getElem
              · simp [htr_len]
              · intro i hi₁ hi₂
                have hiw : i < w.length := by rwa [htr_len] at hi₁
                rw [htr_get i hiw, hall_false i hiw]
                simp
            have hrun_false : runMemAux ts τ₂ (initMem τ₂) tr = (false, false, initMem τ₂) := by
              rw [htr_false]
              cases w using List.reverseRecOn with
              | nil => exact (hw.ne_nil rfl).elim
              | append_singleton u s =>
                have : (u ++ [s]).map (fun s => (false, s)) =
                    u.map (fun s => (false, s)) ++ [(false, s)] := by simp
                rw [this, runMemAux_false_prefix ts τ₂ u [(false, s)] (by simp), runMemAux,
                  stepMem_false_initMem]
            have hno_pref :
                ¬∃ w', w' <+: w ∧ w' ∈ pathSemantics ts (.node .sand h₀ (t :: tl')) := by
              rintro ⟨w', hw'pref, hw'mem⟩
              rw [pathSemantics_sand_cons] at hw'mem
              obtain ⟨u, s, v, hu, -, rfl⟩ := hw'mem
              apply hev
              refine (hh₀ w hw).2.mpr ⟨u ++ [s], ?_, hu⟩
              have hupref : u ++ [s] <+: u ++ s :: v := by
                have : u ++ s :: v = (u ++ [s]) ++ v := by simp
                rw [this]
                exact List.prefix_append _ _
              exact hupref.trans hw'pref
            constructor
            · rw [runMem, hdecomp.1, hrun_false]
              exact iff_of_false Bool.false_ne_true fun h => hno_pref ⟨w, List.prefix_rfl, h⟩
            · rw [runMem, hdecomp.2.1, hrun_false]
              exact iff_of_false Bool.false_ne_true hno_pref
      exact hsand head tail ihh iht π hπ

end LeafAutomaton

end Papers.arxiv_2209_10322
