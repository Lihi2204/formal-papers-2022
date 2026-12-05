module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Sequential Minimax Games and General-Loss Regret (`arXiv:2205.03728v1`, Sections 1–2)

Formalizes causal fixed-design and sequential (online) prediction strategies, recursive sequential
minimax game operators, general-loss fixed-design and sequential minimax regret, and Lemma 1
(`\label{th-general}`) comparing fixed-design and sequential minimax regret from Sections 1–2 of
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Causal strategies & recursive sequential minimax operators**:
  `Papers.«arxiv-2205.03728».prefixOf`,
  `Papers.«arxiv-2205.03728».strictPrefixOf`,
  `Papers.«arxiv-2205.03728».FixedDesignStrategy`,
  `Papers.«arxiv-2205.03728».evalFixedStrategy`,
  `Papers.«arxiv-2205.03728».OnlineStrategy`,
  `Papers.«arxiv-2205.03728».evalOnlineStrategy`,
  `Papers.«arxiv-2205.03728».onlineToFixedStrategy`,
  `Papers.«arxiv-2205.03728».seqGameGiven`,
  `Papers.«arxiv-2205.03728».seqGame`,
  `Papers.«arxiv-2205.03728».seqGameGiven_eq_iInf_fixedDesignStrategy`,
  `Papers.«arxiv-2205.03728».seqGame_le_of_evalOnlineStrategy_le`.
- **General-loss regret & Lemma 1 (`\label{th-general}`)**:
  `Papers.«arxiv-2205.03728».generalPointwiseRegret`,
  `Papers.«arxiv-2205.03728».generalFixedDesignRegretGiven`,
  `Papers.«arxiv-2205.03728».generalFixedDesignRegret`,
  `Papers.«arxiv-2205.03728».generalSeqRegretGiven`,
  `Papers.«arxiv-2205.03728».generalSeqRegret`,
  `Papers.«arxiv-2205.03728».generalSeqRegretGiven_eq_generalFixedDesignRegretGiven`,
  `Papers.«arxiv-2205.03728».generalFixedDesignRegret_le_generalSeqRegret`,
  `Papers.«arxiv-2205.03728».exists_generalFixedDesignRegret_lt_generalSeqRegret`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - `\label{eq-regret-fd1}` (line 298): `generalFixedDesignRegretGiven`.
  - `\label{eq-mx}` (line 304): `generalFixedDesignRegret`.
  - `\label{eq-regret-fxm}` (line 321): `generalSeqRegret`.
  - `\label{th-general}` (lines 554–565): `generalSeqRegretGiven_eq_generalFixedDesignRegretGiven`,
    `generalFixedDesignRegret_le_generalSeqRegret`,
    `exists_generalFixedDesignRegret_lt_generalSeqRegret`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. Causal Strategies and Recursive Sequential Minimax Games -/

/-- The initial prefix `(x_0, ..., x_t)` of length `t + 1` extracted from a horizon-`T` sequence
`x : Fin T → X` at step `t : Fin T`. -/
def prefixOf {T : ℕ} {X : Type*} (x : Fin T → X) (t : Fin T) : Fin (t.1 + 1) → X :=
  fun s ↦ x ⟨s.1, Nat.lt_of_lt_of_le s.2 t.2⟩

/-- The strict past prefix `(y_0, ..., y_{t-1})` of length `t` extracted from `y : Fin T → Y`
before step `t : Fin T`. -/
def strictPrefixOf {T : ℕ} {Y : Type*} (y : Fin T → Y) (t : Fin T) : Fin t.1 → Y :=
  fun s ↦ y ⟨s.1, Nat.lt_trans s.2 t.2⟩

@[simp, grind =]
lemma prefixOf_last {T : ℕ} {X : Type*} (x : Fin T → X) (t : Fin T) :
    prefixOf x t (Fin.last t.1) = x t :=
  rfl

@[simp]
lemma prefixOf_cons_zero {n : ℕ} {X : Type*} (x₀ : X) (x : Fin n → X) :
    prefixOf (Fin.cons x₀ x) 0 = fun _ ↦ x₀ := by
  ext ⟨s, hs⟩
  have hs0 : s = 0 := Nat.lt_one_iff.mp hs
  subst hs0
  rfl

@[simp]
lemma prefixOf_cons_succ {n : ℕ} {X : Type*} (x₀ : X) (x : Fin n → X) (i : Fin n) :
    prefixOf (Fin.cons x₀ x) i.succ = Fin.cons x₀ (prefixOf x i) := by
  ext s
  refine Fin.cases rfl (fun _ ↦ rfl) s

@[simp]
lemma strictPrefixOf_zero {n : ℕ} {Y : Type*} (y : Fin (n + 1) → Y) :
    strictPrefixOf y 0 = Fin.elim0 := by
  ext s
  exact Fin.elim0 s

@[simp]
lemma strictPrefixOf_cons_succ {n : ℕ} {Y : Type*} (y₀ : Y) (y : Fin n → Y) (i : Fin n) :
    strictPrefixOf (Fin.cons y₀ y) i.succ = Fin.cons y₀ (strictPrefixOf y i) := by
  ext s
  refine Fin.cases rfl (fun _ ↦ rfl) s

/-- A fixed-design prediction strategy over `T` rounds when the feature sequence `x^T` is known in
advance: at round `t`, the learner observes the past labels `y^{t-1} : Fin t.1 → Y` and outputs a
prediction in `Ŷ`. -/
def FixedDesignStrategy (T : ℕ) (Y Ŷ : Type*) : Type _ :=
  (t : Fin T) → (Fin t.1 → Y) → Ŷ

instance {T : ℕ} {Y Ŷ : Type*} [Inhabited Ŷ] : Inhabited (FixedDesignStrategy T Y Ŷ) :=
  ⟨fun _ _ ↦ default⟩

instance {T : ℕ} {Y Ŷ : Type*} [Nonempty Ŷ] : Nonempty (FixedDesignStrategy T Y Ŷ) :=
  ⟨fun _ _ ↦ Classical.arbitrary Ŷ⟩

/-- Rollout of a fixed-design prediction strategy `φ` against a label sequence `y : Fin T → Y`. -/
def evalFixedStrategy {T : ℕ} {Y Ŷ : Type*} (φ : FixedDesignStrategy T Y Ŷ)
    (y : Fin T → Y) : Fin T → Ŷ :=
  fun t ↦ φ t (strictPrefixOf y t)

@[simp, grind =]
lemma evalFixedStrategy_apply {T : ℕ} {Y Ŷ : Type*} (φ : FixedDesignStrategy T Y Ŷ)
    (y : Fin T → Y) (t : Fin T) :
    evalFixedStrategy φ y t = φ t (strictPrefixOf y t) :=
  rfl

/-- A sequential (online) prediction strategy over `T` rounds: at round `t`, the learner observes
the feature prefix `x^t : Fin (t.1 + 1) → X` and the past labels `y^{t-1} : Fin t.1 → Y`, and
outputs a prediction in `Ŷ`. -/
def OnlineStrategy (T : ℕ) (X Y Ŷ : Type*) : Type _ :=
  (t : Fin T) → (Fin (t.1 + 1) → X) → (Fin t.1 → Y) → Ŷ

instance {T : ℕ} {X Y Ŷ : Type*} [Inhabited Ŷ] : Inhabited (OnlineStrategy T X Y Ŷ) :=
  ⟨fun _ _ _ ↦ default⟩

instance {T : ℕ} {X Y Ŷ : Type*} [Nonempty Ŷ] : Nonempty (OnlineStrategy T X Y Ŷ) :=
  ⟨fun _ _ _ ↦ Classical.arbitrary Ŷ⟩

/-- Rollout of an online prediction strategy `φ` on feature sequence `x : Fin T → X` and label
sequence `y : Fin T → Y`. -/
def evalOnlineStrategy {T : ℕ} {X Y Ŷ : Type*} (φ : OnlineStrategy T X Y Ŷ)
    (x : Fin T → X) (y : Fin T → Y) : Fin T → Ŷ :=
  fun t ↦ φ t (prefixOf x t) (strictPrefixOf y t)

@[simp, grind =]
lemma evalOnlineStrategy_apply {T : ℕ} {X Y Ŷ : Type*} (φ : OnlineStrategy T X Y Ŷ)
    (x : Fin T → X) (y : Fin T → Y) (t : Fin T) :
    evalOnlineStrategy φ x y t = φ t (prefixOf x t) (strictPrefixOf y t) :=
  rfl

/-- Restriction of an online strategy `φ` to a fixed feature sequence `x : Fin T → X`. -/
def onlineToFixedStrategy {T : ℕ} {X Y Ŷ : Type*} (φ : OnlineStrategy T X Y Ŷ)
    (x : Fin T → X) : FixedDesignStrategy T Y Ŷ :=
  fun t yPrev ↦ φ t (prefixOf x t) yPrev

@[simp, grind =]
lemma evalFixedStrategy_onlineToFixedStrategy {T : ℕ} {X Y Ŷ : Type*}
    (φ : OnlineStrategy T X Y Ŷ) (x : Fin T → X) (y : Fin T → Y) :
    evalFixedStrategy (onlineToFixedStrategy φ x) y = evalOnlineStrategy φ x y :=
  rfl

/-- Recursive sequential minimax value
$\inf_{\hat{y}_1} \sup_{y_1} \cdots \inf_{\hat{y}_n} \sup_{y_n} F(\hat{y}^n, y^n)$
when the feature sequence is fixed. -/
noncomputable def seqGameGiven {Ŷ Y : Type*} :
    {n : ℕ} → ((Fin n → Ŷ) → (Fin n → Y) → ℝ) → ℝ
  | 0, F => F Fin.elim0 Fin.elim0
  | _ + 1, F =>
    ⨅ ŷ₀ : Ŷ, ⨆ y₀ : Y,
      seqGameGiven (fun ŷ y ↦ F (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))

/-- Recursive sequential minimax value
$\sup_{x_1} \inf_{\hat{y}_1} \sup_{y_1} \cdots \sup_{x_n} \inf_{\hat{y}_n} \sup_{y_n}
F(x^n, \hat{y}^n, y^n)$. -/
noncomputable def seqGame {X Ŷ Y : Type*} :
    {n : ℕ} → ((Fin n → X) → (Fin n → Ŷ) → (Fin n → Y) → ℝ) → ℝ
  | 0, F => F Fin.elim0 Fin.elim0 Fin.elim0
  | _ + 1, F =>
    ⨆ x₀ : X, ⨅ ŷ₀ : Ŷ, ⨆ y₀ : Y,
      seqGame (fun x ŷ y ↦ F (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))

@[simp]
lemma seqGameGiven_zero {Ŷ Y : Type*} (F : (Fin 0 → Ŷ) → (Fin 0 → Y) → ℝ) :
    seqGameGiven F = F Fin.elim0 Fin.elim0 :=
  rfl

@[simp]
lemma seqGameGiven_succ {Ŷ Y : Type*} {n : ℕ}
    (F : (Fin (n + 1) → Ŷ) → (Fin (n + 1) → Y) → ℝ) :
    seqGameGiven F =
      ⨅ ŷ₀ : Ŷ, ⨆ y₀ : Y,
        seqGameGiven (fun ŷ y ↦ F (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y)) :=
  rfl

@[simp]
lemma seqGame_zero {X Ŷ Y : Type*} (F : (Fin 0 → X) → (Fin 0 → Ŷ) → (Fin 0 → Y) → ℝ) :
    seqGame F = F Fin.elim0 Fin.elim0 Fin.elim0 :=
  rfl

@[simp]
lemma seqGame_succ {X Ŷ Y : Type*} {n : ℕ}
    (F : (Fin (n + 1) → X) → (Fin (n + 1) → Ŷ) → (Fin (n + 1) → Y) → ℝ) :
    seqGame F =
      ⨆ x₀ : X, ⨅ ŷ₀ : Ŷ, ⨆ y₀ : Y,
        seqGame (fun x ŷ y ↦ F (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y)) :=
  rfl

/-- Bounds on `seqGameGiven` propagate inductively when the leaf payoff lies in `[a, b]`. -/
lemma seqGameGiven_mem_Icc {Ŷ Y : Type*} [Nonempty Ŷ] [Nonempty Y] [Finite Y] :
    ∀ {n : ℕ} {F : (Fin n → Ŷ) → (Fin n → Y) → ℝ} {a b : ℝ},
      (∀ ŷ y, F ŷ y ∈ Set.Icc a b) → seqGameGiven F ∈ Set.Icc a b
  | 0, F, a, b, hF => hF Fin.elim0 Fin.elim0
  | n + 1, F, a, b, hF => by
    have hchild : ∀ ŷ₀ y₀,
        seqGameGiven (fun ŷ y ↦ F (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y)) ∈ Set.Icc a b :=
      fun ŷ₀ y₀ ↦ seqGameGiven_mem_Icc (fun ŷ y ↦ hF (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
    have hsup : ∀ ŷ₀,
        (⨆ y₀ : Y, seqGameGiven (fun ŷ y ↦ F (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))) ∈ Set.Icc a b := by
      intro ŷ₀
      refine ⟨?_, ?_⟩
      · obtain ⟨y₀⟩ := ‹Nonempty Y›
        exact le_ciSup_of_le (Set.finite_range _).bddAbove y₀ (hchild ŷ₀ y₀).1
      · exact ciSup_le fun y₀ ↦ (hchild ŷ₀ y₀).2
    refine ⟨?_, ?_⟩
    · exact le_ciInf fun ŷ₀ ↦ (hsup ŷ₀).1
    · obtain ⟨ŷ₀⟩ := ‹Nonempty Ŷ›
      exact ciInf_le_of_le ⟨a, Set.forall_mem_range.2 fun ŷ₁ ↦ (hsup ŷ₁).1⟩ ŷ₀ (hsup ŷ₀).2

/-- Monotonicity of `seqGameGiven` with respect to pointwise bounded leaf payoffs. -/
lemma seqGameGiven_mono {Ŷ Y : Type*} [Nonempty Ŷ] [Nonempty Y] [Finite Y] :
    ∀ {n : ℕ} {F G : (Fin n → Ŷ) → (Fin n → Y) → ℝ} {a b : ℝ},
      (∀ ŷ y, F ŷ y ∈ Set.Icc a b) →
      (∀ ŷ y, G ŷ y ∈ Set.Icc a b) →
      (∀ ŷ y, F ŷ y ≤ G ŷ y) →
      seqGameGiven F ≤ seqGameGiven G
  | 0, F, G, _, _, _, _, hFG => hFG Fin.elim0 Fin.elim0
  | n + 1, F, G, a, b, hF, hG, hFG => by
    simp only [seqGameGiven_succ]
    refine ciInf_mono ?_ fun ŷ₀ ↦ ?_
    · refine ⟨a, Set.forall_mem_range.2 fun ŷ₀ ↦ ?_⟩
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact le_ciSup_of_le (Set.finite_range _).bddAbove y₀
        (seqGameGiven_mem_Icc (fun ŷ y ↦ hF (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))).1
    · refine ciSup_mono (Set.finite_range _).bddAbove fun y₀ ↦ ?_
      exact seqGameGiven_mono
        (fun ŷ y ↦ hF (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
        (fun ŷ y ↦ hG (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
        (fun ŷ y ↦ hFG (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))

/-- Bounds on `seqGame` propagate inductively when the leaf payoff lies in `[a, b]`. -/
lemma seqGame_mem_Icc {X Ŷ Y : Type*} [Nonempty X] [Nonempty Ŷ] [Nonempty Y] [Finite Y] :
    ∀ {n : ℕ} {F : (Fin n → X) → (Fin n → Ŷ) → (Fin n → Y) → ℝ} {a b : ℝ},
      (∀ x ŷ y, F x ŷ y ∈ Set.Icc a b) → seqGame F ∈ Set.Icc a b
  | 0, F, a, b, hF => hF Fin.elim0 Fin.elim0 Fin.elim0
  | n + 1, F, a, b, hF => by
    have hchild : ∀ x₀ ŷ₀ y₀,
        seqGame (fun x ŷ y ↦ F (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y)) ∈
          Set.Icc a b :=
      fun x₀ ŷ₀ y₀ ↦
        seqGame_mem_Icc (fun x ŷ y ↦ hF (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
    have hsup : ∀ x₀ ŷ₀,
        (⨆ y₀ : Y, seqGame (fun x ŷ y ↦ F (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))) ∈
          Set.Icc a b := by
      intro x₀ ŷ₀
      refine ⟨?_, ?_⟩
      · obtain ⟨y₀⟩ := ‹Nonempty Y›
        exact le_ciSup_of_le (Set.finite_range _).bddAbove y₀ (hchild x₀ ŷ₀ y₀).1
      · exact ciSup_le fun y₀ ↦ (hchild x₀ ŷ₀ y₀).2
    have hinf : ∀ x₀,
        (⨅ ŷ₀ : Ŷ, ⨆ y₀ : Y,
          seqGame (fun x ŷ y ↦ F (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))) ∈
          Set.Icc a b := by
      intro x₀
      refine ⟨le_ciInf fun ŷ₀ ↦ (hsup x₀ ŷ₀).1, ?_⟩
      obtain ⟨ŷ₀⟩ := ‹Nonempty Ŷ›
      exact ciInf_le_of_le ⟨a, Set.forall_mem_range.2 fun ŷ₁ ↦ (hsup x₀ ŷ₁).1⟩ ŷ₀ (hsup x₀ ŷ₀).2
    refine ⟨?_, ciSup_le fun x₀ ↦ (hinf x₀).2⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact le_ciSup_of_le ⟨b, Set.forall_mem_range.2 fun x₁ ↦ (hinf x₁).2⟩ x₀ (hinf x₀).1

/-- For any fixed feature sequence `x`, `seqGameGiven (F x) ≤ seqGame F`. -/
lemma seqGameGiven_le_seqGame {X Ŷ Y : Type*} [Nonempty Ŷ] [Nonempty Y] [Finite Y] :
    ∀ {n : ℕ} {F : (Fin n → X) → (Fin n → Ŷ) → (Fin n → Y) → ℝ} {a b : ℝ},
      (∀ x ŷ y, F x ŷ y ∈ Set.Icc a b) →
      ∀ x : Fin n → X, seqGameGiven (F x) ≤ seqGame F
  | 0, F, _, _, _, x => by
    simp [Subsingleton.elim x Fin.elim0]
  | n + 1, F, a, b, hF, x => by
    have : Nonempty X := ⟨x 0⟩
    rw [seqGameGiven_succ, seqGame_succ]
    have hStep :
        (⨅ ŷ₀ : Ŷ, ⨆ y₀ : Y,
          seqGameGiven (fun ŷ y ↦ F x (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))) ≤
        (⨅ ŷ₀ : Ŷ, ⨆ y₀ : Y,
          seqGame (fun x' ŷ y ↦ F (Fin.cons (x 0) x') (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))) := by
      refine ciInf_mono ?_ fun ŷ₀ ↦ ?_
      · refine ⟨a, Set.forall_mem_range.2 fun ŷ₀ ↦ ?_⟩
        obtain ⟨y₀⟩ := ‹Nonempty Y›
        exact le_ciSup_of_le (Set.finite_range _).bddAbove y₀
          (seqGameGiven_mem_Icc (fun ŷ y ↦ hF x (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))).1
      · refine ciSup_mono (Set.finite_range _).bddAbove fun y₀ ↦ ?_
        have hx : F x = F (Fin.cons (x 0) (Fin.tail x)) := by
          rw [Fin.cons_self_tail]
        rw [hx]
        exact seqGameGiven_le_seqGame
          (fun x' ŷ y ↦ hF (Fin.cons (x 0) x') (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
          (Fin.tail x)
    refine hStep.trans (le_ciSup_of_le ?_ (x 0) le_rfl)
    refine ⟨b, Set.forall_mem_range.2 fun x₀ ↦ ?_⟩
    obtain ⟨ŷ₀⟩ := ‹Nonempty Ŷ›
    refine ciInf_le_of_le ?_ ŷ₀ ?_
    · refine ⟨a, Set.forall_mem_range.2 fun ŷ₁ ↦ ?_⟩
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact le_ciSup_of_le (Set.finite_range _).bddAbove y₀
        (seqGame_mem_Icc (fun x' ŷ y ↦
          hF (Fin.cons x₀ x') (Fin.cons ŷ₁ ŷ) (Fin.cons y₀ y))).1
    · exact ciSup_le fun y₀ ↦
        (seqGame_mem_Icc (fun x' ŷ y ↦
          hF (Fin.cons x₀ x') (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))).2

/-- Decomposition of a horizon-`(n + 1)` fixed-design strategy into its initial prediction `ŷ₀`
and its continuation strategy family indexed by the first label `y₀ : Y`. -/
def consFixedStrategy {n : ℕ} {Y Ŷ : Type*} (ŷ₀ : Ŷ)
    (Φ : Y → FixedDesignStrategy n Y Ŷ) : FixedDesignStrategy (n + 1) Y Ŷ :=
  fun t ↦ Fin.cases (fun _ ↦ ŷ₀)
    (fun i yPrev ↦ Φ (yPrev ⟨0, Nat.succ_pos i.1⟩) i
      (fun s ↦ yPrev ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩)) t

/-- Head prediction of a horizon-`(n + 1)` fixed-design strategy. -/
def headFixedStrategy {n : ℕ} {Y Ŷ : Type*} (φ : FixedDesignStrategy (n + 1) Y Ŷ) : Ŷ :=
  φ 0 Fin.elim0

/-- Continuation strategy of a horizon-`(n + 1)` fixed-design strategy after observing `y₀ : Y`. -/
def tailFixedStrategy {n : ℕ} {Y Ŷ : Type*} (φ : FixedDesignStrategy (n + 1) Y Ŷ)
    (y₀ : Y) : FixedDesignStrategy n Y Ŷ :=
  fun t yPrev ↦ φ t.succ (Fin.cons y₀ yPrev)

@[simp]
lemma evalFixedStrategy_zero {Y Ŷ : Type*} (φ : FixedDesignStrategy 0 Y Ŷ)
    (y : Fin 0 → Y) : evalFixedStrategy φ y = Fin.elim0 := by
  ext t
  exact Fin.elim0 t

lemma evalFixedStrategy_consFixedStrategy {n : ℕ} {Y Ŷ : Type*} (ŷ₀ : Ŷ)
    (Φ : Y → FixedDesignStrategy n Y Ŷ) (y₀ : Y) (y : Fin n → Y) :
    evalFixedStrategy (consFixedStrategy ŷ₀ Φ) (Fin.cons y₀ y) =
      Fin.cons ŷ₀ (evalFixedStrategy (Φ y₀) y) := by
  ext t
  refine Fin.cases ?_ (fun i ↦ ?_) t
  · rfl
  · simp only [evalFixedStrategy, consFixedStrategy, Fin.cases_succ, strictPrefixOf_cons_succ,
      Fin.cons_succ]
    rfl

@[simp]
lemma evalFixedStrategy_head_tail {n : ℕ} {Y Ŷ : Type*}
    (φ : FixedDesignStrategy (n + 1) Y Ŷ) (y₀ : Y) (y : Fin n → Y) :
    evalFixedStrategy φ (Fin.cons y₀ y) =
      Fin.cons (headFixedStrategy φ) (evalFixedStrategy (tailFixedStrategy φ y₀) y) := by
  ext t
  refine Fin.cases ?_ (fun i ↦ ?_) t
  · simp [evalFixedStrategy, headFixedStrategy]
  · simp [evalFixedStrategy, tailFixedStrategy]

/-- Finite-index Skolemization of `⨆ y : Y, ⨅ ψ : α, f y ψ = ⨅ Ψ : Y → α, ⨆ y : Y, f y (Ψ y)`. -/
private lemma ciSup_ciInf_eq_ciInf_ciSup {Y α : Type*} [Finite Y] [Nonempty Y] [Nonempty α]
    (f : Y → α → ℝ) {a b : ℝ} (hf : ∀ y ψ, f y ψ ∈ Set.Icc a b) :
    (⨆ y : Y, ⨅ ψ : α, f y ψ) = ⨅ Ψ : Y → α, ⨆ y : Y, f y (Ψ y) := by
  have hBddBelow : ∀ y, BddBelow (Set.range (f y)) :=
    fun y ↦ ⟨a, Set.forall_mem_range.2 fun ψ ↦ (hf y ψ).1⟩
  have hBddBelowSup : BddBelow (Set.range fun Ψ : Y → α ↦ ⨆ y : Y, f y (Ψ y)) := by
    refine ⟨a, Set.forall_mem_range.2 fun Ψ ↦ ?_⟩
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact le_ciSup_of_le (Set.finite_range _).bddAbove y₀ (hf y₀ (Ψ y₀)).1
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun Ψ ↦ ciSup_mono (Set.finite_range _).bddAbove fun y ↦ ?_
    exact ciInf_le (hBddBelow y) (Ψ y)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h_exists : ∀ y : Y, ∃ ψ : α, f y ψ < (⨅ ψ' : α, f y ψ') + ε :=
      fun y ↦ exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)
    choose Ψ hΨ using h_exists
    refine (ciInf_le hBddBelowSup Ψ).trans ?_
    refine ciSup_le fun y ↦ (hΨ y).le.trans ?_
    gcongr
    exact le_ciSup_of_le (Set.finite_range _).bddAbove y le_rfl

/-- Equivalence between the recursive sequential minimax value `seqGameGiven F` and the
strategic fixed-design minimax value `⨅ φ, ⨆ y, F (evalFixedStrategy φ y) y`. -/
theorem seqGameGiven_eq_iInf_fixedDesignStrategy {Ŷ Y : Type*} [Nonempty Ŷ] [Nonempty Y]
    [Finite Y] :
    ∀ {n : ℕ} (F : (Fin n → Ŷ) → (Fin n → Y) → ℝ) {a b : ℝ},
      (∀ ŷ y, F ŷ y ∈ Set.Icc a b) →
      seqGameGiven F =
        ⨅ φ : FixedDesignStrategy n Y Ŷ, ⨆ y : Fin n → Y, F (evalFixedStrategy φ y) y
  | 0, F, _, _, _ => by
    simp only [seqGameGiven_zero, evalFixedStrategy_zero, ciSup_unique, ciInf_const]
    rw [Subsingleton.elim (default : Fin 0 → Y) Fin.elim0]
  | n + 1, F, a, b, hF => by
    rw [seqGameGiven_succ]
    have hIH : ∀ ŷ₀ y₀,
        seqGameGiven (fun ŷ y ↦ F (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y)) =
          ⨅ ψ : FixedDesignStrategy n Y Ŷ, ⨆ y : Fin n → Y,
            F (Fin.cons ŷ₀ (evalFixedStrategy ψ y)) (Fin.cons y₀ y) :=
      fun ŷ₀ y₀ ↦ seqGameGiven_eq_iInf_fixedDesignStrategy _
        (fun ŷ y ↦ hF (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
    simp_rw [hIH]
    have hSkolem : ∀ ŷ₀ : Ŷ,
        (⨆ y₀ : Y, ⨅ ψ : FixedDesignStrategy n Y Ŷ, ⨆ y : Fin n → Y,
          F (Fin.cons ŷ₀ (evalFixedStrategy ψ y)) (Fin.cons y₀ y)) =
        ⨅ Φ : Y → FixedDesignStrategy n Y Ŷ, ⨆ y₀ : Y, ⨆ y : Fin n → Y,
          F (Fin.cons ŷ₀ (evalFixedStrategy (Φ y₀) y)) (Fin.cons y₀ y) := by
      intro ŷ₀
      refine ciSup_ciInf_eq_ciInf_ciSup _ (a := a) (b := b) fun y₀ ψ ↦ ⟨?_, ?_⟩
      · obtain ⟨y⟩ := (inferInstance : Nonempty (Fin n → Y))
        exact le_ciSup_of_le (Set.finite_range _).bddAbove y
          (hF (Fin.cons ŷ₀ (evalFixedStrategy ψ y)) (Fin.cons y₀ y)).1
      · exact ciSup_le fun y ↦ (hF (Fin.cons ŷ₀ (evalFixedStrategy ψ y)) (Fin.cons y₀ y)).2
    simp_rw [hSkolem]
    have hBdd₁ : BddBelow (Set.range fun φ : FixedDesignStrategy (n + 1) Y Ŷ ↦
        ⨆ y : Fin (n + 1) → Y, F (evalFixedStrategy φ y) y) := by
      refine ⟨a, Set.forall_mem_range.2 fun φ ↦ ?_⟩
      obtain ⟨y⟩ := (inferInstance : Nonempty (Fin (n + 1) → Y))
      exact le_ciSup_of_le (Set.finite_range _).bddAbove y (hF _ _).1
    have hLower₂ : ∀ (ŷ₀ : Ŷ) (Φ : Y → FixedDesignStrategy n Y Ŷ),
        a ≤ ⨆ y₀ : Y, ⨆ y : Fin n → Y,
          F (Fin.cons ŷ₀ (evalFixedStrategy (Φ y₀) y)) (Fin.cons y₀ y) := by
      intro ŷ₀ Φ
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      obtain ⟨y⟩ := (inferInstance : Nonempty (Fin n → Y))
      refine le_ciSup_of_le (Set.finite_range _).bddAbove y₀ ?_
      exact le_ciSup_of_le (Set.finite_range _).bddAbove y (hF _ _).1
    have hBdd₂ : ∀ ŷ₀ : Ŷ, BddBelow (Set.range fun Φ : Y → FixedDesignStrategy n Y Ŷ ↦
        ⨆ y₀ : Y, ⨆ y : Fin n → Y,
          F (Fin.cons ŷ₀ (evalFixedStrategy (Φ y₀) y)) (Fin.cons y₀ y)) :=
      fun ŷ₀ ↦ ⟨a, Set.forall_mem_range.2 (hLower₂ ŷ₀)⟩
    have hBdd₃ : BddBelow (Set.range fun ŷ₀ : Ŷ ↦
        ⨅ Φ : Y → FixedDesignStrategy n Y Ŷ, ⨆ y₀ : Y, ⨆ y : Fin n → Y,
          F (Fin.cons ŷ₀ (evalFixedStrategy (Φ y₀) y)) (Fin.cons y₀ y)) :=
      ⟨a, Set.forall_mem_range.2 fun ŷ₀ ↦ le_ciInf (hLower₂ ŷ₀)⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun φ ↦ ?_
      refine (ciInf_le hBdd₃ (headFixedStrategy φ)).trans ?_
      refine (ciInf_le (hBdd₂ (headFixedStrategy φ)) (tailFixedStrategy φ)).trans ?_
      refine ciSup_le fun y₀ ↦ ciSup_le fun y ↦ ?_
      rw [← evalFixedStrategy_head_tail]
      exact le_ciSup_of_le (Set.finite_range _).bddAbove (Fin.cons y₀ y) le_rfl
    · refine le_ciInf fun ŷ₀ ↦ le_ciInf fun Φ ↦ ?_
      refine (ciInf_le hBdd₁ (consFixedStrategy ŷ₀ Φ)).trans ?_
      refine ciSup_le fun yFull ↦ ?_
      rw [← Fin.cons_self_tail yFull, evalFixedStrategy_consFixedStrategy]
      refine le_ciSup_of_le (Set.finite_range _).bddAbove (yFull 0) ?_
      exact le_ciSup_of_le (Set.finite_range _).bddAbove (Fin.tail yFull) le_rfl

/-- Sharp online strategy upper bound for `seqGame F`: if an online strategy `φ` achieves payoff at
most `B` on every trajectory `(x, y)` (while `F` takes values in `[a, b]`), then `seqGame F ≤ B`. -/
theorem seqGame_le_of_evalOnlineStrategy_le {X Ŷ Y : Type*} [Nonempty X] [Nonempty Ŷ]
    [Nonempty Y] [Finite Y] :
    ∀ {n : ℕ} (F : (Fin n → X) → (Fin n → Ŷ) → (Fin n → Y) → ℝ)
      (φ : OnlineStrategy n X Y Ŷ) {a b B : ℝ},
      (∀ x ŷ y, F x ŷ y ∈ Set.Icc a b) →
      (∀ x y, F x (evalOnlineStrategy φ x y) y ≤ B) →
      seqGame F ≤ B
  | 0, F, φ, _, _, _, _, hB => by
    have h0 : evalOnlineStrategy φ Fin.elim0 Fin.elim0 = Fin.elim0 := by
      ext t
      exact Fin.elim0 t
    have hB0 := hB Fin.elim0 Fin.elim0
    rw [h0] at hB0
    exact hB0
  | n + 1, F, φ, a, b, B, hF, hB => by
    rw [seqGame_succ]
    refine ciSup_le fun x₀ ↦ ?_
    let ŷ₀ : Ŷ := φ 0 (fun _ ↦ x₀) Fin.elim0
    have hBddInf : BddBelow (Set.range fun ŷ₁ : Ŷ ↦
        ⨆ y₀ : Y, seqGame (fun x ŷ y ↦
          F (Fin.cons x₀ x) (Fin.cons ŷ₁ ŷ) (Fin.cons y₀ y))) := by
      refine ⟨a, Set.forall_mem_range.2 fun ŷ₁ ↦ ?_⟩
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact le_ciSup_of_le (Set.finite_range _).bddAbove y₀
        (seqGame_mem_Icc (fun x ŷ y ↦
          hF (Fin.cons x₀ x) (Fin.cons ŷ₁ ŷ) (Fin.cons y₀ y))).1
    refine (ciInf_le hBddInf ŷ₀).trans ?_
    refine ciSup_le fun y₀ ↦ ?_
    let φTail : OnlineStrategy n X Y Ŷ :=
      fun t xPref yPrev ↦ φ t.succ (Fin.cons x₀ xPref) (Fin.cons y₀ yPrev)
    refine seqGame_le_of_evalOnlineStrategy_le
      (fun x ŷ y ↦ F (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
      φTail
      (fun x ŷ y ↦ hF (Fin.cons x₀ x) (Fin.cons ŷ₀ ŷ) (Fin.cons y₀ y))
      (fun x y ↦ ?_)
    have hRoll :
        Fin.cons ŷ₀ (evalOnlineStrategy φTail x y) =
          evalOnlineStrategy φ (Fin.cons x₀ x) (Fin.cons y₀ y) := by
      ext t
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · simp [evalOnlineStrategy, ŷ₀]
      · simp [evalOnlineStrategy, φTail]
    rw [hRoll]
    exact hB (Fin.cons x₀ x) (Fin.cons y₀ y)

/-! ### 2. General Loss Regret and Lemma 1 (`\label{th-general}`) -/

/-- Pointwise regret of predictions `ŷ^T` against hypothesis class `H` on `(x^T, y^T)` under a
general loss function `ℓ : Ŷ → Y → ℝ`. -/
noncomputable def generalPointwiseRegret {T : ℕ} {X Ŷ Y : Type*} (ℓ : Ŷ → Y → ℝ)
    (H : Set (X → Ŷ)) (x : Fin T → X) (ŷ : Fin T → Ŷ) (y : Fin T → Y) : ℝ :=
  (∑ t : Fin T, ℓ (ŷ t) (y t)) - ⨅ h : H, ∑ t : Fin T, ℓ (h.1 (x t)) (y t)

lemma generalPointwiseRegret_def {T : ℕ} {X Ŷ Y : Type*} (ℓ : Ŷ → Y → ℝ)
    (H : Set (X → Ŷ)) (x : Fin T → X) (ŷ : Fin T → Ŷ) (y : Fin T → Y) :
    generalPointwiseRegret ℓ H x ŷ y =
      (∑ t : Fin T, ℓ (ŷ t) (y t)) - ⨅ h : H, ∑ t : Fin T, ℓ (h.1 (x t)) (y t) :=
  rfl

/-- Fixed-design minimax regret $r_T^*(\mathcal{H} \mid \mathbf{x}^T)$ under a general loss
function `ℓ` for a fixed feature sequence `x^T`. -/
noncomputable def generalFixedDesignRegretGiven {T : ℕ} {X Ŷ Y : Type*} (ℓ : Ŷ → Y → ℝ)
    (H : Set (X → Ŷ)) (x : Fin T → X) : ℝ :=
  ⨅ φ : FixedDesignStrategy T Y Ŷ, ⨆ y : Fin T → Y,
    generalPointwiseRegret ℓ H x (evalFixedStrategy φ y) y

/-- Fixed-design maximal minimax regret $r_T^*(\mathcal{H}) = \sup_{\mathbf{x}^T}
r_T^*(\mathcal{H} \mid \mathbf{x}^T)$ under a general loss function `ℓ`. -/
noncomputable def generalFixedDesignRegret (T : ℕ) {X Ŷ Y : Type*} (ℓ : Ŷ → Y → ℝ)
    (H : Set (X → Ŷ)) : ℝ :=
  ⨆ x : Fin T → X, generalFixedDesignRegretGiven ℓ H x

/-- Sequential minimax regret $r_T^a(\mathcal{H} \mid \mathbf{x}^T)$ conditioned on a feature
sequence `x^T` under a general loss function `ℓ`. -/
noncomputable def generalSeqRegretGiven {T : ℕ} {X Ŷ Y : Type*} (ℓ : Ŷ → Y → ℝ)
    (H : Set (X → Ŷ)) (x : Fin T → X) : ℝ :=
  seqGameGiven (fun ŷ y ↦ generalPointwiseRegret ℓ H x ŷ y)

/-- Sequential (agnostic) maximal minimax regret $r_T^a(\mathcal{H})$ under a general loss function
`ℓ`. -/
noncomputable def generalSeqRegret (T : ℕ) {X Ŷ Y : Type*} (ℓ : Ŷ → Y → ℝ)
    (H : Set (X → Ŷ)) : ℝ :=
  seqGame (n := T) (fun x ŷ y ↦ generalPointwiseRegret ℓ H x ŷ y)

lemma generalPointwiseRegret_mem_Icc {T : ℕ} {X Ŷ Y : Type*} (ℓ : Ŷ → Y → ℝ)
    (H : Set (X → Ŷ)) (hH : H.Nonempty) {a b : ℝ} (hℓ : ∀ ŷ y, ℓ ŷ y ∈ Set.Icc a b)
    (x : Fin T → X) (ŷ : Fin T → Ŷ) (y : Fin T → Y) :
    generalPointwiseRegret ℓ H x ŷ y ∈ Set.Icc (T * (a - b)) (T * (b - a)) := by
  have : Nonempty H := hH.to_subtype
  have hsum_mem : ∀ f : Fin T → Ŷ, (∑ t : Fin T, ℓ (f t) (y t)) ∈ Set.Icc (T * a) (T * b) := by
    intro f
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ (hℓ (f t) (y t)).1)
    · simpa [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ (hℓ (f t) (y t)).2)
  have hBdd : BddBelow (Set.range fun h : H ↦ ∑ t : Fin T, ℓ (h.1 (x t)) (y t)) :=
    ⟨T * a, Set.forall_mem_range.2 fun h ↦ (hsum_mem (fun t ↦ h.1 (x t))).1⟩
  have hinf_mem : (⨅ h : H, ∑ t : Fin T, ℓ (h.1 (x t)) (y t)) ∈ Set.Icc (T * a) (T * b) := by
    obtain ⟨h₀, hh₀⟩ := hH
    refine ⟨?_, ?_⟩
    · exact le_ciInf fun h ↦ (hsum_mem (fun t ↦ h.1 (x t))).1
    · exact ciInf_le_of_le hBdd ⟨h₀, hh₀⟩ (hsum_mem (fun t ↦ h₀ (x t))).2
  refine ⟨?_, ?_⟩
  · dsimp [generalPointwiseRegret]
    linarith [(hsum_mem ŷ).1, hinf_mem.2]
  · dsimp [generalPointwiseRegret]
    linarith [(hsum_mem ŷ).2, hinf_mem.1]

/-- First identity of Lemma 1 (`\label{th-general}`): for any fixed feature sequence `x^T`, the
sequential minimax regret conditioned on `x^T` equals the fixed-design minimax regret
$r_T^a(\mathcal{H} \mid \mathbf{x}^T) = r_T^*(\mathcal{H} \mid \mathbf{x}^T)$. -/
theorem generalSeqRegretGiven_eq_generalFixedDesignRegretGiven {T : ℕ} {X Ŷ Y : Type*}
    [Nonempty Ŷ] [Nonempty Y] [Finite Y] (ℓ : Ŷ → Y → ℝ) (H : Set (X → Ŷ))
    (hH : H.Nonempty) {a b : ℝ} (hℓ : ∀ ŷ y, ℓ ŷ y ∈ Set.Icc a b) (x : Fin T → X) :
    generalSeqRegretGiven ℓ H x = generalFixedDesignRegretGiven ℓ H x :=
  seqGameGiven_eq_iInf_fixedDesignStrategy _
    (fun ŷ y ↦ generalPointwiseRegret_mem_Icc ℓ H hH hℓ x ŷ y)

/-- Second inequality of Lemma 1 (`\label{th-general}`): the sequential minimax regret upper-bounds
the fixed-design maximal minimax regret $r_T^a(\mathcal{H}) \ge r_T^*(\mathcal{H})$. -/
theorem generalFixedDesignRegret_le_generalSeqRegret {T : ℕ} {X Ŷ Y : Type*}
    [Nonempty X] [Nonempty Ŷ] [Nonempty Y] [Finite Y] (ℓ : Ŷ → Y → ℝ) (H : Set (X → Ŷ))
    (hH : H.Nonempty) {a b : ℝ} (hℓ : ∀ ŷ y, ℓ ŷ y ∈ Set.Icc a b) :
    generalFixedDesignRegret T ℓ H ≤ generalSeqRegret T ℓ H := by
  refine ciSup_le fun x ↦ ?_
  rw [← generalSeqRegretGiven_eq_generalFixedDesignRegretGiven ℓ H hH hℓ x]
  exact seqGameGiven_le_seqGame (n := T)
    (fun x' ŷ y ↦ generalPointwiseRegret_mem_Icc ℓ H hH hℓ x' ŷ y) x

/-- Third assertion of Lemma 1 (`\label{th-general}`): there exist a hypothesis class `H` and loss
function `ℓ` for which $r_T^a(\mathcal{H}) > r_T^*(\mathcal{H})$ holds strictly.

In this 2-round witness on `X = Fin 3`, `Y = Ŷ = Bool` under 0-1 loss `ℓ(ŷ, y) = 1{ŷ ≠ y}`, four
experts `{h0, h1, h2, h3}` split `2-2` at feature `0` (`{h0, h1}` predict `false`, `{h2, h3}`
predict `true`), while `{h0, h1}` disagree at feature `1` (where `{h2, h3}` agree) and `{h2, h3}`
disagree at feature `2` (where `{h0, h1}` agree). Knowing `x_2` in advance in fixed design reveals
which subtree is deeper (`r_2^*(\mathcal{H}) \le 1`), whereas a sequential learner must commit at
round 1 before `x_2` is revealed (`r_2^a(\mathcal{H}) \ge 2`). -/
theorem exists_generalFixedDesignRegret_lt_generalSeqRegret :
    ∃ (ℓ : Bool → Bool → ℝ) (H : Set (Fin 3 → Bool)),
      H.Nonempty ∧
      generalFixedDesignRegret 2 ℓ H < generalSeqRegret 2 ℓ H := by
  let ℓ : Bool → Bool → ℝ := fun ŷ y ↦ if ŷ = y then 0 else 1
  let h0 : Fin 3 → Bool := ![false, false, false]
  let h1 : Fin 3 → Bool := ![false, true, false]
  let h2 : Fin 3 → Bool := ![true, false, false]
  let h3 : Fin 3 → Bool := ![true, false, true]
  let H : Set (Fin 3 → Bool) := {h0, h1, h2, h3}
  have hH : H.Nonempty := ⟨h0, by simp [H]⟩
  refine ⟨ℓ, H, hH, ?_⟩
  have hℓ : ∀ ŷ y, ℓ ŷ y ∈ Set.Icc (0 : ℝ) 1 := by
    intro ŷ y
    dsimp [ℓ]
    split_ifs <;> constructor <;> norm_num
  have hFixed : generalFixedDesignRegret 2 ℓ H ≤ 1 := by
    refine ciSup_le fun x ↦ ?_
    rw [← generalSeqRegretGiven_eq_generalFixedDesignRegretGiven ℓ H hH hℓ x]
    dsimp [generalSeqRegretGiven, seqGameGiven]
    let ŷ₀ : Bool := decide (x 0 = 0 ∧ x 1 = 2)
    let ŷ₁ : Bool → Bool := fun y₀ ↦
      if x 0 = 0 ∧ x 1 = 0 then y₀
      else if x 0 = 1 ∧ y₀ then h1 (x 1)
      else if x 0 = 2 ∧ y₀ then h3 (x 1)
      else false
    refine (ciInf_le (Set.finite_range _).bddBelow ŷ₀).trans (ciSup_le fun y₀ ↦ ?_)
    refine (ciInf_le (Set.finite_range _).bddBelow (ŷ₁ y₀)).trans (ciSup_le fun y₁ ↦ ?_)
    dsimp [generalPointwiseRegret]
    rw [sub_le_comm]
    refine le_ciInf fun ⟨h, hh⟩ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one]
    have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
    have hx1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by omega
    rcases hh with rfl | rfl | rfl | rfl <;>
      rcases hx0 with h0x | h0x | h0x <;>
      rcases hx1 with h1x | h1x | h1x <;>
      cases y₀ <;> cases y₁ <;>
      norm_num [h0x, h1x, ŷ₀, ŷ₁, ℓ, h0, h1, h2, h3]
  have hSeq : 2 ≤ generalSeqRegret 2 ℓ H := by
    dsimp [generalSeqRegret, seqGame]
    refine le_ciSup_of_le (Set.finite_range _).bddAbove (0 : Fin 3) ?_
    refine le_ciInf fun ŷ₀ ↦ ?_
    refine le_ciSup_of_le (Set.finite_range _).bddAbove (!ŷ₀) ?_
    refine le_ciSup_of_le (Set.finite_range _).bddAbove (if ŷ₀ then (1 : Fin 3) else 2) ?_
    refine le_ciInf fun ŷ₁ ↦ ?_
    refine le_ciSup_of_le (Set.finite_range _).bddAbove (!ŷ₁) ?_
    dsimp [generalPointwiseRegret]
    let hStar : Fin 3 → Bool :=
      if ŷ₀ then (if ŷ₁ then h0 else h1) else (if ŷ₁ then h2 else h3)
    have hMem : hStar ∈ H := by
      dsimp [hStar]
      cases ŷ₀ <;> cases ŷ₁ <;> simp [H]
    refine (sub_le_sub_left
      (ciInf_le (Set.finite_range _).bddBelow (⟨hStar, hMem⟩ : H)) _).trans' ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    cases ŷ₀ <;> cases ŷ₁ <;> norm_num [hStar, ℓ, h0, h1, h2, h3]
  linarith

end Papers.arxiv_2205_03728
