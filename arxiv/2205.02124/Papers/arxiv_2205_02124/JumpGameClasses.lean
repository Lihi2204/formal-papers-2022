module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v1), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.KJumpGames

/-!
# Shift Invariance, Product Measurability, and Vertex Classes of $k$-Jump Trees

Shift invariance, product measurability, vertex decompositions $\mathcal{C}_{i,j,n}$ and
$\mathcal{D}_{i,j,n}$, and concrete finite/infinite tree witnesses for $k$-jump normal and
misère combinatorial games on rooted Ulam–Harris trees:

1. **Shift invariance & product measurability**: `mem_normalWinIn_append_iff`,
   `mem_normalLoseIn_append_iff`, `mem_normalDrawIn_append_iff`, `mem_misereWinIn_append_iff`,
   `mem_misereLoseIn_append_iff`, `mem_misereDrawIn_append_iff`, `mem_normalWin_append_iff`,
   `mem_normalLose_append_iff`, `mem_normalDraw_append_iff`, `mem_misereWin_append_iff`,
   `mem_misereLose_append_iff`, `mem_misereDraw_append_iff`, `normalDuration_append`,
   `measurableSet_mem_normalWinIn`, `measurableSet_mem_normalLoseIn`,
   `measurableSet_mem_normalDrawIn`, `measurableSet_mem_misereWinIn`,
   `measurableSet_mem_misereLoseIn`, `measurableSet_mem_misereDrawIn`,
   `measurableSet_mem_normalWin`, `measurableSet_mem_normalLose`,
   `measurableSet_mem_normalDraw`, `measurableSet_mem_misereWin`,
   `measurableSet_mem_misereLose`, `measurableSet_mem_misereDraw`, `measurable_normalDuration`.
2. **Vertex classes $\mathcal{C}_{i,j,n}$ and $\mathcal{D}_{i,j,n}$**: `jumpClassC`, `jumpClassD`,
   `jumpClassC_subset_normalWinIn`, `jumpClassC_disjoint`, `jumpClassC_disjoint_normalLoseIn`,
   `mem_normalWinIn_succ_iff_jumpClassC`, `mem_normalWinIn_child_iff_jumpClassC`,
   `mem_normalLoseIn_succ_succ_iff_jumpClassC`, `mem_jumpClassC_zero_one_iff`,
   `mem_jumpClassC_zero_succ_iff`, `mem_jumpClassC_succ_iff`, `mem_jumpClassC_append_iff`,
   `measurableSet_mem_jumpClassC`, and misère analogues `jumpClassD_*`.
3. **Concrete non-vacuity witnesses**: `depthTree`, `root_mem_normalLose_and_misereWin_const_zero`,
   `depthOne_witness`, `depthTwo_and_three_class_witness`, `const_one_draw_and_dist_witness`.

## Source correspondence

`Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v1`):
`\S 1.1`, `\S 1.3`,
`\eqref{C_{i,j,n}_defn}`--`\eqref{c_{i,j,n}_recursion}`,
`\eqref{nw^{(n+1)}_in_terms_of_c_{0,j,n}}`, `\eqref{nl^{(n+1)}_in_terms_of_c_{k-1,k,n}}`,
`\eqref{D_{i,j,n}_defn}`--`\eqref{d_{i,j,n}_recursion}`, `\S 9`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_02124

open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Shift invariance and product measurability of game outcomes -/

section ShiftAndMeasurability

private lemma mem_boundedIn_append_iff (ω : List ℕ → ℕ) (k n : ℕ) (w u : List ℕ) :
    (w ++ u ∈ normalWinIn ω k n ↔ u ∈ normalWinIn (ulamHarrisShift w ω) k n) ∧
    (w ++ u ∈ normalLoseIn ω k n ↔ u ∈ normalLoseIn (ulamHarrisShift w ω) k n) ∧
    (w ++ u ∈ misereWinIn ω k n ↔ u ∈ misereWinIn (ulamHarrisShift w ω) k n) ∧
    (w ++ u ∈ misereLoseIn ω k n ↔ u ∈ misereLoseIn (ulamHarrisShift w ω) k n) := by
  induction n generalizing u with | zero => simp | succ n ih =>
    simp only [normalWinIn_succ_iff, normalLoseIn_succ_iff, misereWinIn_succ_iff,
      misereLoseIn_succ_iff, jumpDescendantsFinset_append, image_eq_empty, image_nonempty,
      mem_image]
    refine ⟨⟨fun ⟨_, ⟨v, hv, rfl⟩, hl⟩ ↦ ⟨v, hv, (ih v).2.1.mp hl⟩,
        fun ⟨v, hv, hl⟩ ↦ ⟨w ++ v, ⟨v, hv, rfl⟩, (ih v).2.1.mpr hl⟩⟩,
      ⟨fun h v hv ↦ (ih v).1.mp (h (w ++ v) ⟨v, hv, rfl⟩),
        fun h _ ⟨v, hv, eq⟩ ↦ eq ▸ (ih v).1.mpr (h v hv)⟩,
      ⟨Or.imp_right fun ⟨_, ⟨v, hv, rfl⟩, hl⟩ ↦ ⟨v, hv, (ih v).2.2.2.mp hl⟩,
        Or.imp_right fun ⟨v, hv, hl⟩ ↦ ⟨w ++ v, ⟨v, hv, rfl⟩, (ih v).2.2.2.mpr hl⟩⟩,
      ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun v hv ↦ (ih v).2.2.1.mp (h (w ++ v) ⟨v, hv, rfl⟩)⟩,
        fun ⟨hn, h⟩ ↦ ⟨hn, fun _ ⟨v, hv, eq⟩ ↦ eq ▸ (ih v).2.2.1.mpr (h v hv)⟩⟩⟩

theorem mem_normalWinIn_append_iff (ω : List ℕ → ℕ) (k n : ℕ) (w u : List ℕ) :
    w ++ u ∈ normalWinIn ω k n ↔ u ∈ normalWinIn (ulamHarrisShift w ω) k n :=
  (mem_boundedIn_append_iff ω k n w u).1

theorem mem_normalLoseIn_append_iff (ω : List ℕ → ℕ) (k n : ℕ) (w u : List ℕ) :
    w ++ u ∈ normalLoseIn ω k n ↔ u ∈ normalLoseIn (ulamHarrisShift w ω) k n :=
  (mem_boundedIn_append_iff ω k n w u).2.1

theorem mem_normalDrawIn_append_iff (ω : List ℕ → ℕ) (k n : ℕ) (w u : List ℕ) :
    w ++ u ∈ normalDrawIn ω k n ↔ u ∈ normalDrawIn (ulamHarrisShift w ω) k n := by
  simp only [mem_normalDrawIn_iff, mem_normalWinIn_append_iff, mem_normalLoseIn_append_iff]

theorem mem_misereWinIn_append_iff (ω : List ℕ → ℕ) (k n : ℕ) (w u : List ℕ) :
    w ++ u ∈ misereWinIn ω k n ↔ u ∈ misereWinIn (ulamHarrisShift w ω) k n :=
  (mem_boundedIn_append_iff ω k n w u).2.2.1

theorem mem_misereLoseIn_append_iff (ω : List ℕ → ℕ) (k n : ℕ) (w u : List ℕ) :
    w ++ u ∈ misereLoseIn ω k n ↔ u ∈ misereLoseIn (ulamHarrisShift w ω) k n :=
  (mem_boundedIn_append_iff ω k n w u).2.2.2

theorem mem_misereDrawIn_append_iff (ω : List ℕ → ℕ) (k n : ℕ) (w u : List ℕ) :
    w ++ u ∈ misereDrawIn ω k n ↔ u ∈ misereDrawIn (ulamHarrisShift w ω) k n := by
  simp only [mem_misereDrawIn_iff, mem_misereWinIn_append_iff, mem_misereLoseIn_append_iff]

theorem mem_normalWin_append_iff (ω : List ℕ → ℕ) (k : ℕ) (w u : List ℕ) :
    w ++ u ∈ normalWin ω k ↔ u ∈ normalWin (ulamHarrisShift w ω) k := by
  simp only [normalWin_eq_iUnion, Set.mem_iUnion, mem_normalWinIn_append_iff]

theorem mem_normalLose_append_iff (ω : List ℕ → ℕ) (k : ℕ) (w u : List ℕ) :
    w ++ u ∈ normalLose ω k ↔ u ∈ normalLose (ulamHarrisShift w ω) k := by
  simp only [normalLose_eq_iUnion, Set.mem_iUnion, mem_normalLoseIn_append_iff]

theorem mem_normalDraw_append_iff (ω : List ℕ → ℕ) (k : ℕ) (w u : List ℕ) :
    w ++ u ∈ normalDraw ω k ↔ u ∈ normalDraw (ulamHarrisShift w ω) k := by
  simp only [mem_normalDraw_iff, mem_normalWin_append_iff, mem_normalLose_append_iff]

theorem mem_misereWin_append_iff (ω : List ℕ → ℕ) (k : ℕ) (w u : List ℕ) :
    w ++ u ∈ misereWin ω k ↔ u ∈ misereWin (ulamHarrisShift w ω) k := by
  simp only [misereWin_eq_iUnion, Set.mem_iUnion, mem_misereWinIn_append_iff]

theorem mem_misereLose_append_iff (ω : List ℕ → ℕ) (k : ℕ) (w u : List ℕ) :
    w ++ u ∈ misereLose ω k ↔ u ∈ misereLose (ulamHarrisShift w ω) k := by
  simp only [misereLose_eq_iUnion, Set.mem_iUnion, mem_misereLoseIn_append_iff]

theorem mem_misereDraw_append_iff (ω : List ℕ → ℕ) (k : ℕ) (w u : List ℕ) :
    w ++ u ∈ misereDraw ω k ↔ u ∈ misereDraw (ulamHarrisShift w ω) k := by
  simp only [mem_misereDraw_iff, mem_misereWin_append_iff, mem_misereLose_append_iff]

/-- Shift invariance of `normalDuration`. -/
theorem normalDuration_append (ω : List ℕ → ℕ) (k : ℕ) (w u : List ℕ) :
    normalDuration ω k (w ++ u) = normalDuration (ulamHarrisShift w ω) k u := by
  simp only [normalDuration_def, mem_normalWinIn_append_iff, mem_normalLoseIn_append_iff]

private lemma measurableSet_exists_mem_jumpDescendantsFinset {k : ℕ} {u : List ℕ}
    {S : (List ℕ → ℕ) → Set (List ℕ)} (hS : ∀ v, MeasurableSet {ω | v ∈ S ω}) :
    MeasurableSet {ω : List ℕ → ℕ | ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ S ω} := by
  rw [show {ω : List ℕ → ℕ | ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ S ω} =
    ⋃ v : List ℕ, {ω | v ∈ jumpDescendantsFinset ω k u} ∩ {ω | v ∈ S ω} by ext ω; simp]
  exact MeasurableSet.iUnion fun v ↦ (measurableSet_mem_jumpDescendantsFinset k u v).inter (hS v)

private lemma measurableSet_forall_mem_jumpDescendantsFinset {k : ℕ} {u : List ℕ}
    {S : (List ℕ → ℕ) → Set (List ℕ)} (hS : ∀ v, MeasurableSet {ω | v ∈ S ω}) :
    MeasurableSet {ω : List ℕ → ℕ | ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ S ω} := by
  rw [show {ω : List ℕ → ℕ | ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ S ω} =
    ⋂ v : List ℕ, {ω | v ∈ jumpDescendantsFinset ω k u}ᶜ ∪ {ω | v ∈ S ω} by
      ext ω; simp [imp_iff_not_or]]
  exact MeasurableSet.iInter fun v ↦
    (measurableSet_mem_jumpDescendantsFinset k u v).compl.union (hS v)

private lemma measurableSet_boundedIn (k n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalWinIn ω k n} ∧
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalLoseIn ω k n} ∧
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereWinIn ω k n} ∧
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereLoseIn ω k n} := by
  induction n generalizing u with | zero => simp | succ n ih =>
    have hne : MeasurableSet {ω : List ℕ → ℕ | (jumpDescendantsFinset ω k u).Nonempty} := by
      rw [show {ω : List ℕ → ℕ | (jumpDescendantsFinset ω k u).Nonempty} =
        ⋃ v : List ℕ, {ω | v ∈ jumpDescendantsFinset ω k u} by ext ω; simp [Finset.Nonempty]]
      exact MeasurableSet.iUnion fun v ↦ measurableSet_mem_jumpDescendantsFinset k u v
    have hem : MeasurableSet {ω : List ℕ → ℕ | jumpDescendantsFinset ω k u = ∅} := by
      rw [show {ω : List ℕ → ℕ | jumpDescendantsFinset ω k u = ∅} =
        {ω : List ℕ → ℕ | (jumpDescendantsFinset ω k u).Nonempty}ᶜ by
          ext ω; simp [Finset.not_nonempty_iff_eq_empty]]
      exact hne.compl
    simp_rw [normalWinIn_succ_iff, normalLoseIn_succ_iff, misereWinIn_succ_iff,
      misereLoseIn_succ_iff]
    exact ⟨measurableSet_exists_mem_jumpDescendantsFinset fun v ↦ (ih v).2.1,
      measurableSet_forall_mem_jumpDescendantsFinset fun v ↦ (ih v).1,
      hem.union (measurableSet_exists_mem_jumpDescendantsFinset fun v ↦ (ih v).2.2.2),
      hne.inter (measurableSet_forall_mem_jumpDescendantsFinset fun v ↦ (ih v).2.2.1)⟩

/-- Product measurability of `{ω | u ∈ normalWinIn ω k n}`. -/
theorem measurableSet_mem_normalWinIn (k n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalWinIn ω k n} := (measurableSet_boundedIn k n u).1

/-- Product measurability of `{ω | u ∈ normalLoseIn ω k n}`. -/
theorem measurableSet_mem_normalLoseIn (k n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalLoseIn ω k n} := (measurableSet_boundedIn k n u).2.1

/-- Product measurability of `{ω | u ∈ normalDrawIn ω k n}`. -/
theorem measurableSet_mem_normalDrawIn (k n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalDrawIn ω k n} :=
  (measurableSet_mem_normalWinIn k n u).compl.inter (measurableSet_mem_normalLoseIn k n u).compl

/-- Product measurability of `{ω | u ∈ misereWinIn ω k n}`. -/
theorem measurableSet_mem_misereWinIn (k n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereWinIn ω k n} := (measurableSet_boundedIn k n u).2.2.1

/-- Product measurability of `{ω | u ∈ misereLoseIn ω k n}`. -/
theorem measurableSet_mem_misereLoseIn (k n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereLoseIn ω k n} := (measurableSet_boundedIn k n u).2.2.2

/-- Product measurability of `{ω | u ∈ misereDrawIn ω k n}`. -/
theorem measurableSet_mem_misereDrawIn (k n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereDrawIn ω k n} :=
  (measurableSet_mem_misereWinIn k n u).compl.inter (measurableSet_mem_misereLoseIn k n u).compl

private lemma measurableSet_iUnion_mem {S : ℕ → (List ℕ → ℕ) → Set (List ℕ)}
    {T : (List ℕ → ℕ) → Set (List ℕ)} {u : List ℕ} (hT : ∀ ω, T ω = ⋃ n, S n ω)
    (hS : ∀ n, MeasurableSet {ω | u ∈ S n ω}) : MeasurableSet {ω : List ℕ → ℕ | u ∈ T ω} := by
  rw [show {ω : List ℕ → ℕ | u ∈ T ω} = ⋃ n, {ω | u ∈ S n ω} by ext ω; simp [hT ω]]
  exact MeasurableSet.iUnion hS

/-- Product measurability of `{ω | u ∈ normalWin ω k}`. -/
theorem measurableSet_mem_normalWin (k : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalWin ω k} :=
  measurableSet_iUnion_mem (normalWin_eq_iUnion · k) (measurableSet_mem_normalWinIn k · u)

/-- Product measurability of `{ω | u ∈ normalLose ω k}`. -/
theorem measurableSet_mem_normalLose (k : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalLose ω k} :=
  measurableSet_iUnion_mem (normalLose_eq_iUnion · k) (measurableSet_mem_normalLoseIn k · u)

/-- Product measurability of `{ω | u ∈ normalDraw ω k}`. -/
theorem measurableSet_mem_normalDraw (k : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ normalDraw ω k} :=
  (measurableSet_mem_normalWin k u).compl.inter (measurableSet_mem_normalLose k u).compl

/-- Product measurability of `{ω | u ∈ misereWin ω k}`. -/
theorem measurableSet_mem_misereWin (k : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereWin ω k} :=
  measurableSet_iUnion_mem (misereWin_eq_iUnion · k) (measurableSet_mem_misereWinIn k · u)

/-- Product measurability of `{ω | u ∈ misereLose ω k}`. -/
theorem measurableSet_mem_misereLose (k : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereLose ω k} :=
  measurableSet_iUnion_mem (misereLose_eq_iUnion · k) (measurableSet_mem_misereLoseIn k · u)

/-- Product measurability of `{ω | u ∈ misereDraw ω k}`. -/
theorem measurableSet_mem_misereDraw (k : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ misereDraw ω k} :=
  (measurableSet_mem_misereWin k u).compl.inter (measurableSet_mem_misereLose k u).compl

/-- Measurability of `fun ω ↦ normalDuration ω k u` on `List ℕ → ℕ`. -/
theorem measurable_normalDuration (k : ℕ) (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ normalDuration ω k u) := by
  intro s _; classical
  rw [show (fun ω ↦ normalDuration ω k u) ⁻¹' s =
    ⋃ d : ℕ∞, if d ∈ s then {ω | normalDuration ω k u = d} else ∅ by ext ω; simp]
  refine MeasurableSet.iUnion fun d ↦ ?_; split_ifs
  · cases d with
    | top => simpa [normalDuration_eq_top_iff] using measurableSet_mem_normalDraw k u
    | coe n =>
      rw [show {ω | normalDuration ω k u = (n : ℕ∞)} =
          {ω | u ∈ normalDrawIn ω k n} \ {ω | u ∈ normalDrawIn ω k (n + 1)} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff,
          ← le_normalDuration_iff_mem_normalDrawIn]
        refine ⟨fun h ↦ ⟨h ▸ le_rfl, h ▸ not_le_of_gt (by exact_mod_cast Nat.lt_succ_self n)⟩,
          fun ⟨h1, h2⟩ ↦ ?_⟩
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp fun (ht : normalDuration ω k u = ⊤) ↦
          h2 (ht ▸ le_top)
        rw [← hm] at h1 h2 ⊢; exact_mod_cast (show m = n by
          have : n ≤ m := by exact_mod_cast h1
          have : ¬ n + 1 ≤ m := by exact_mod_cast h2
          omega)]
      exact (measurableSet_mem_normalDrawIn k n u).diff (measurableSet_mem_normalDrawIn k (n + 1) u)
  · exact MeasurableSet.empty

end ShiftAndMeasurability

/-! ### 2. Vertex classes $\mathcal{C}_{i,j,n}$ and $\mathcal{D}_{i,j,n}$ -/

section VertexClasses

/-- Vertex class $\mathcal{C}_{i,j,n}$ for the $k$-jump normal game (\eqref{C_{i,j,n}_defn}). -/
def jumpClassC (ω : List ℕ → ℕ) (k i j n : ℕ) : Set (List ℕ) :=
  {u | (∀ v ∈ jumpDescendantsFinset ω i u, v ∈ normalWinIn ω k (n + 1)) ∧
    (∀ v ∈ jumpDescendantsFinset ω (j - 1) u, v ∉ normalLoseIn ω k n) ∧
    (∃ v ∈ jumpDescendantsFinset ω j u, v ∈ normalLoseIn ω k n)}

/-- Vertex class $\mathcal{D}_{i,j,n}$ for the $k$-jump misère game (\eqref{D_{i,j,n}_defn}). -/
def jumpClassD (ω : List ℕ → ℕ) (k i j n : ℕ) : Set (List ℕ) :=
  {u | (∀ v ∈ jumpDescendantsFinset ω i u, v ∈ misereWinIn ω k (n + 1)) ∧
    (∀ v ∈ jumpDescendantsFinset ω (j - 1) u, v ∉ misereLoseIn ω k n) ∧
    (∃ v ∈ jumpDescendantsFinset ω j u, v ∈ misereLoseIn ω k n)}

private def genJumpClass (ω : List ℕ → ℕ) (W L : Set (List ℕ)) (i j : ℕ) : Set (List ℕ) :=
  {u | (∀ v ∈ jumpDescendantsFinset ω i u, v ∈ W) ∧
    (∀ v ∈ jumpDescendantsFinset ω (j - 1) u, v ∉ L) ∧
    (∃ v ∈ jumpDescendantsFinset ω j u, v ∈ L)}

private lemma genJumpClass_disjoint {ω : List ℕ → ℕ} {W L : Set (List ℕ)} {i i' j j' : ℕ}
    (hj : j ≠ j') : Disjoint (genJumpClass ω W L i j) (genJumpClass ω W L i' j') := by
  rw [Set.disjoint_left]; rintro u ⟨_, hn1, v1, hv1, h1⟩ ⟨_, hn2, v2, hv2, h2⟩
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact hn2 v1 (jumpDescendantsFinset_mono (by omega) u hv1) h1
  · exact hn1 v2 (jumpDescendantsFinset_mono (by omega) u hv2) h2

private lemma genJumpClass_zero_le_empty_iff (ω : List ℕ → ℕ) (W L : Set (List ℕ))
    (m : ℕ) (c : List ℕ) :
    (∀ v ∈ jumpDescendantsFinset ω m c, v ∉ L) ↔
      ∀ l ∈ Set.Icc 1 m, c ∉ genJumpClass ω W L 0 l := by
  induction m with | zero => simp | succ m ih =>
    refine ⟨fun h l hl ⟨_, _, v, hv, hvL⟩ ↦ h v (jumpDescendantsFinset_mono hl.2 c hv) hvL,
      fun h v hv hvL ↦ ?_⟩
    by_cases hp : ∀ w ∈ jumpDescendantsFinset ω m c, w ∉ L
    · exact h (m + 1) ⟨by omega, le_rfl⟩ ⟨by simp, hp, v, hv, hvL⟩
    · rw [ih] at hp; push Not at hp; obtain ⟨l, hl, hm⟩ := hp
      exact h l ⟨hl.1, hl.2.trans (Nat.le_succ m)⟩ hm

private lemma exists_mem_jumpDescendantsFinset_iff_genJumpClass (ω : List ℕ → ℕ)
    (W L : Set (List ℕ)) (k : ℕ) (u : List ℕ) :
    (∃ v ∈ jumpDescendantsFinset ω k u, v ∈ L) ↔
      ∃ j ∈ Set.Icc 1 k, u ∈ genJumpClass ω W L 0 j := by
  refine ⟨fun ⟨v, hv, hvL⟩ ↦ ?_,
    fun ⟨j, hj, _, _, v, hv, hvL⟩ ↦ ⟨v, jumpDescendantsFinset_mono hj.2 u hv, hvL⟩⟩
  by_contra hnone; push Not at hnone
  exact (genJumpClass_zero_le_empty_iff ω W L k u).mpr hnone v hv hvL

private lemma exists_mem_jumpDescendantsFinset_child_iff_genJumpClass (ω : List ℕ → ℕ)
    (W L : Set (List ℕ)) {k : ℕ} (hk : 1 ≤ k) (u : List ℕ) :
    (∃ v ∈ jumpDescendantsFinset ω k u, v ∈ L) ↔ ∃ m < ω u,
      u ++ [m] ∈ L ∨ ∃ j ∈ Set.Icc 1 (k - 1), u ++ [m] ∈ genJumpClass ω W L 0 j := by
  rw [show k = (k - 1) + 1 by omega]; simp only [mem_jumpDescendantsFinset_iff_child]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, ⟨m, hm, rfl | hm'⟩, hvL⟩
    · exact ⟨m, hm, Or.inl hvL⟩
    · exact ⟨m, hm, Or.inr ((exists_mem_jumpDescendantsFinset_iff_genJumpClass ω W L (k - 1)
        (u ++ [m])).mp ⟨v, hm', hvL⟩)⟩
  · rintro ⟨m, hm, hL | ⟨j, hj, _, _, v, hv, hvL⟩⟩
    · exact ⟨u ++ [m], ⟨m, hm, Or.inl rfl⟩, hL⟩
    · exact ⟨v, ⟨m, hm, Or.inr (jumpDescendantsFinset_mono hj.2 _ hv)⟩, hvL⟩

private lemma genJumpClass_zero_succ_iff (ω : List ℕ → ℕ) (W L : Set (List ℕ)) {j : ℕ}
    (hj : 2 ≤ j) (u : List ℕ) :
    u ∈ genJumpClass ω W L 0 j ↔
      (∀ m < ω u, u ++ [m] ∉ L ∧ ∀ l ∈ Set.Icc 1 (j - 2), u ++ [m] ∉ genJumpClass ω W L 0 l) ∧
      (∃ m < ω u, u ++ [m] ∈ genJumpClass ω W L 0 (j - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h0_iff : ∀ c r, c ∈ genJumpClass ω W L 0 r ↔
      (∀ v ∈ jumpDescendantsFinset ω (r - 1) c, v ∉ L) ∧
        ∃ v ∈ jumpDescendantsFinset ω r c, v ∈ L := fun c r ↦ by simp [genJumpClass]
  have hdisj : (∀ v ∈ jumpDescendantsFinset ω (d + 1) u, v ∉ L) ↔
      ∀ m < ω u, u ++ [m] ∉ L ∧ ∀ l ∈ Set.Icc 1 d, u ++ [m] ∉ genJumpClass ω W L 0 l :=
    ⟨fun h m hm ↦ ⟨h _ (mem_jumpDescendantsFinset_iff_child.mpr ⟨m, hm, Or.inl rfl⟩),
        (genJumpClass_zero_le_empty_iff ω W L d _).mp fun w hw ↦
          h w (mem_jumpDescendantsFinset_iff_child.mpr ⟨m, hm, Or.inr hw⟩)⟩, fun h v hv ↦ by
      rcases mem_jumpDescendantsFinset_iff_child.mp hv with ⟨m, hm, rfl | hm'⟩
      · exact (h m hm).1
      · exact (genJumpClass_zero_le_empty_iff ω W L d _).mpr (h m hm).2 v hm'⟩
  rw [h0_iff, show 2 + d - 1 = d + 1 by omega, show 2 + d - 2 = d by omega, hdisj]
  refine ⟨fun ⟨hno, v, hv, hvL⟩ ↦ ⟨hno, ?_⟩, fun ⟨hno, m, hm, hm_mem⟩ ↦ ⟨hno, ?_⟩⟩
  · rw [show 2 + d = (d + 1) + 1 by omega, mem_jumpDescendantsFinset_iff_child] at hv
    rcases hv with ⟨m, hm, rfl | hm'⟩
    · exact absurd hvL (hno m hm).1
    · exact ⟨m, hm, (h0_iff _ (d + 1)).mpr
        ⟨by simpa using (genJumpClass_zero_le_empty_iff ω W L d _).mpr (hno m hm).2, v, hm', hvL⟩⟩
  · obtain ⟨w, hw, hwL⟩ := ((h0_iff _ (d + 1)).mp hm_mem).2
    exact ⟨w, by rw [show 2 + d = (d + 1) + 1 by omega, mem_jumpDescendantsFinset_iff_child]
                 exact ⟨m, hm, Or.inr hw⟩, hwL⟩

private lemma genJumpClass_succ_common {ω : List ℕ → ℕ} {W L : Set (List ℕ)} {k i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hdisj : Disjoint W L)
    (hW_ne : ∀ c, 0 < ω c → c ∈ W → ∃ w ∈ jumpDescendantsFinset ω k c, w ∈ L) (u : List ℕ) :
    u ∈ genJumpClass ω W L i j ↔
      (∀ m < ω u, u ++ [m] ∈ W ∧ (0 < ω (u ++ [m]) →
        ∃ l ∈ Set.Icc (j - 1) k, u ++ [m] ∈ genJumpClass ω W L (i - 1) l)) ∧
      (∃ m < ω u, u ++ [m] ∈ genJumpClass ω W L (i - 1) (j - 1)) := by
  cases i with | zero => exact (Nat.not_succ_le_zero 0 hi).elim | succ i' =>
    have hj2 : 2 ≤ j := by omega
    have hnot0 : ∀ {c d} {v : List ℕ}, ω c = 0 → v ∈ jumpDescendantsFinset ω d c → False :=
      fun h0 hv ↦ by
        rcases mem_jumpDescendantsFinset.mp hv with ⟨s, hs, _, _, ha⟩
        cases s with | nil => exact hs rfl | cons a t =>
          simp only [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq,
            ulamHarrisShift_apply, List.append_nil, h0] at ha; omega
    simp only [Nat.add_sub_cancel]
    refine ⟨fun ⟨hW, hno, v, hv, hvL⟩ ↦ ⟨fun m hm ↦ ?_, ?_⟩, fun ⟨hch, m₀, hm₀, hm₀_mem⟩ ↦ ?_⟩
    · have hcW : u ++ [m] ∈ W := hW _ (mem_jumpDescendantsFinset_iff_child.mpr ⟨m, hm, Or.inl rfl⟩)
      refine ⟨hcW, fun hpos ↦ ?_⟩
      obtain ⟨w, hw, hwL⟩ := hW_ne _ hpos hcW
      obtain ⟨l, hl, _, hno_l, w', hw', hw'L⟩ :=
        (exists_mem_jumpDescendantsFinset_iff_genJumpClass ω W L k (u ++ [m])).mp ⟨w, hw, hwL⟩
      have hl_ge : j - 1 ≤ l := by
        by_contra hlt; exact hno w' (by
          rw [show j - 1 = (j - 2) + 1 by omega, mem_jumpDescendantsFinset_iff_child]
          exact ⟨m, hm, Or.inr (jumpDescendantsFinset_mono (by omega) _ hw')⟩) hw'L
      exact ⟨l, ⟨hl_ge, hl.2⟩, fun z hz ↦ hW z (mem_jumpDescendantsFinset_iff_child.mpr
        ⟨m, hm, Or.inr hz⟩), hno_l, w', hw', hw'L⟩
    · rw [show j = (j - 1) + 1 by omega, mem_jumpDescendantsFinset_iff_child] at hv
      rcases hv with ⟨m, hm, rfl | hm'⟩
      · exact absurd hvL (hno _ (jumpDescendantsFinset_mono (show 1 ≤ j - 1 by omega) u
          (mem_jumpDescendantsFinset_iff_child (k := 0).mpr ⟨m, hm, Or.inl rfl⟩)))
      · refine ⟨m, hm, fun z hz ↦ hW z (mem_jumpDescendantsFinset_iff_child.mpr
          ⟨m, hm, Or.inr hz⟩), fun z hz ↦ hno z ?_, v, hm', hvL⟩
        rw [show j - 1 = (j - 2) + 1 by omega, mem_jumpDescendantsFinset_iff_child]
        exact ⟨m, hm, Or.inr (by rwa [show j - 2 = j - 1 - 1 by omega])⟩
    · refine ⟨fun v hv ↦ ?_, fun v hv hvL ↦ ?_, ?_⟩
      · rcases mem_jumpDescendantsFinset_iff_child.mp hv with ⟨m, hm, rfl | hm'⟩
        · exact (hch m hm).1
        · exact if hp : 0 < ω (u ++ [m]) then ((hch m hm).2 hp).choose_spec.2.1 v hm'
            else (hnot0 (by omega) hm').elim
      · rw [show j - 1 = (j - 2) + 1 by omega, mem_jumpDescendantsFinset_iff_child] at hv
        rcases hv with ⟨m, hm, rfl | hm'⟩
        · exact (Set.disjoint_left.mp hdisj) (hch m hm).1 hvL
        · by_cases hp : 0 < ω (u ++ [m])
          · obtain ⟨l, hl, _, hno_l, _⟩ := (hch m hm).2 hp
            exact hno_l v (jumpDescendantsFinset_mono (by have := hl.1; omega) _ hm') hvL
          · exact (hnot0 (by omega) hm').elim
      · obtain ⟨_, _, v, hv, hvL⟩ := hm₀_mem
        exact ⟨v, by rw [show j = (j - 1) + 1 by omega, mem_jumpDescendantsFinset_iff_child]
                     exact ⟨m₀, hm₀, Or.inr hv⟩, hvL⟩

private lemma genJumpClass_append_iff {ω : List ℕ → ℕ} {W W' L L' : Set (List ℕ)} {i j : ℕ}
    {w u : List ℕ} (hW : ∀ v, w ++ v ∈ W ↔ v ∈ W') (hL : ∀ v, w ++ v ∈ L ↔ v ∈ L') :
    w ++ u ∈ genJumpClass ω W L i j ↔ u ∈ genJumpClass (ulamHarrisShift w ω) W' L' i j := by
  simp only [genJumpClass, Set.mem_ofPred_eq, jumpDescendantsFinset_append]
  rw [forall_mem_image, forall_mem_image]; simp_rw [hW, hL]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_); simp only [mem_image]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvL⟩ ↦ ⟨v, hv, (hL v).mp hvL⟩,
    fun ⟨v, hv, hvL⟩ ↦ ⟨w ++ v, ⟨v, hv, rfl⟩, (hL v).mpr hvL⟩⟩

private lemma measurableSet_genJumpClass {i j : ℕ} {u : List ℕ}
    {W L : (List ℕ → ℕ) → Set (List ℕ)} (hW : ∀ v, MeasurableSet {ω | v ∈ W ω})
    (hL : ∀ v, MeasurableSet {ω | v ∈ L ω}) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ genJumpClass ω (W ω) (L ω) i j} := by
  rw [show {ω : List ℕ → ℕ | u ∈ genJumpClass ω (W ω) (L ω) i j} =
    ({ω | ∀ v ∈ jumpDescendantsFinset ω i u, v ∈ W ω} ∩
      {ω | ∀ v ∈ jumpDescendantsFinset ω (j - 1) u, v ∈ (L ω)ᶜ}) ∩
      {ω | ∃ v ∈ jumpDescendantsFinset ω j u, v ∈ L ω} by ext ω; simp [genJumpClass, and_assoc]]
  exact ((measurableSet_forall_mem_jumpDescendantsFinset hW).inter
    (measurableSet_forall_mem_jumpDescendantsFinset (S := fun ω ↦ (L ω)ᶜ)
      fun v ↦ (hL v).compl)).inter (measurableSet_exists_mem_jumpDescendantsFinset hL)

private lemma child_mem_jumpDescendantsFinset {ω : List ℕ → ℕ} {k m : ℕ} (hk : 1 ≤ k)
    {u v : List ℕ} (hm : m < ω u)
    (hv : v = u ++ [m] ∨ v ∈ jumpDescendantsFinset ω (k - 1) (u ++ [m])) :
    v ∈ jumpDescendantsFinset ω k u := by
  rw [show k = (k - 1) + 1 by omega, mem_jumpDescendantsFinset_iff_child]; exact ⟨m, hm, hv⟩

/-- Inclusion $\mathcal{C}_{i,j,n} \subseteq \NW_k^{(n+1)}$. -/
theorem jumpClassC_subset_normalWinIn {ω : List ℕ → ℕ} {k i j n : ℕ} (hj : j ≤ k) :
    jumpClassC ω k i j n ⊆ normalWinIn ω k (n + 1) := fun u ⟨_, _, v, hv, hvL⟩ ↦
  (normalWinIn_succ_iff ω k n u).mpr ⟨v, jumpDescendantsFinset_mono hj u hv, hvL⟩

/-- Pairwise disjointness of $\mathcal{C}_{i,j,n}$ in the second index $j$. -/
theorem jumpClassC_disjoint {ω : List ℕ → ℕ} {k i i' j j' n : ℕ} (hj : j ≠ j') :
    Disjoint (jumpClassC ω k i j n) (jumpClassC ω k i' j' n) := genJumpClass_disjoint hj

/-- Disjointness of $\mathcal{C}_{i,j,n}$ from $\NL_k^{(n)}$ when $j \le k$. -/
theorem jumpClassC_disjoint_normalLoseIn {ω : List ℕ → ℕ} {k i j n : ℕ} (hj : j ≤ k) :
    Disjoint (jumpClassC ω k i j n) (normalLoseIn ω k n) :=
  Set.disjoint_of_subset_left (jumpClassC_subset_normalWinIn hj)
    (normalWinIn_disjoint_normalLoseIn ω k (n + 1) n)

/-- Partition decomposition $\NW_k^{(n+1)} = \bigcup_{j=1}^k \mathcal{C}_{0,j,n}$. -/
theorem mem_normalWinIn_succ_iff_jumpClassC {ω : List ℕ → ℕ} {k n : ℕ} (u : List ℕ) :
    u ∈ normalWinIn ω k (n + 1) ↔ ∃ j ∈ Set.Icc 1 k, u ∈ jumpClassC ω k 0 j n := by
  rw [normalWinIn_succ_iff, exists_mem_jumpDescendantsFinset_iff_genJumpClass ω
    (normalWinIn ω k (n + 1)) (normalLoseIn ω k n) k u]; rfl

/-- Child decomposition of $u \in \NW_k^{(n+1)}$ (\eqref{nw^{(n+1)}_in_terms_of_c_{0,j,n}}). -/
theorem mem_normalWinIn_child_iff_jumpClassC {ω : List ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k)
    (u : List ℕ) :
    u ∈ normalWinIn ω k (n + 1) ↔ ∃ m < ω u, u ++ [m] ∈ normalLoseIn ω k n ∨
      ∃ j ∈ Set.Icc 1 (k - 1), u ++ [m] ∈ jumpClassC ω k 0 j n := by
  rw [normalWinIn_succ_iff]
  exact exists_mem_jumpDescendantsFinset_child_iff_genJumpClass ω
    (normalWinIn ω k (n + 1)) (normalLoseIn ω k n) hk u

/-- Child decomposition of $\NL_k^{(n+2)}$ (\eqref{nl^{(n+1)}_in_terms_of_c_{k-1,k,n}}). -/
theorem mem_normalLoseIn_succ_succ_iff_jumpClassC {ω : List ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k)
    (u : List ℕ) :
    u ∈ normalLoseIn ω k (n + 2) ↔ ∀ m < ω u, u ++ [m] ∈ jumpClassC ω k (k - 1) k n := by
  rw [normalLoseIn_succ_iff]
  have hdisj := normalWinIn_disjoint_normalLoseIn ω k (n + 1) n
  refine ⟨fun h m hm ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨w, hw, hwL⟩ := (normalWinIn_succ_iff ω k n _).mp
      (h _ (child_mem_jumpDescendantsFinset hk hm (Or.inl rfl)))
    exact ⟨fun z hz ↦ h z (child_mem_jumpDescendantsFinset hk hm (Or.inr hz)),
      fun z hz ↦ (Set.disjoint_left.mp hdisj)
        (h z (child_mem_jumpDescendantsFinset hk hm (Or.inr hz))), w, hw, hwL⟩
  · rw [show k = (k - 1) + 1 by omega, mem_jumpDescendantsFinset_iff_child] at hv
    rcases hv with ⟨m, hm, rfl | hm'⟩
    · exact jumpClassC_subset_normalWinIn le_rfl (h m hm)
    · exact (h m hm).1 v hm'

theorem mem_jumpClassC_zero_one_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ jumpClassC ω k 0 1 n ↔ ∃ m < ω u, u ++ [m] ∈ normalLoseIn ω k n := by simp [jumpClassC]

/-- Child characterization of $\mathcal{C}_{0,j,n}$ for $j \ge 2$ (\eqref{c_{0,j,n}_recursion}). -/
theorem mem_jumpClassC_zero_succ_iff (ω : List ℕ → ℕ) (k j n : ℕ) (hj : 2 ≤ j) (u : List ℕ) :
    u ∈ jumpClassC ω k 0 j n ↔
      (∀ m < ω u, u ++ [m] ∉ normalLoseIn ω k n ∧
        ∀ l ∈ Set.Icc 1 (j - 2), u ++ [m] ∉ jumpClassC ω k 0 l n) ∧
      (∃ m < ω u, u ++ [m] ∈ jumpClassC ω k 0 (j - 1) n) :=
  genJumpClass_zero_succ_iff ω (normalWinIn ω k (n + 1)) (normalLoseIn ω k n) hj u

/-- Child characterization of $\mathcal{C}_{i,j,n}$ for $1 \le i < j \le k$
(\eqref{c_{i,j,n}_recursion}). -/
theorem mem_jumpClassC_succ_iff (ω : List ℕ → ℕ) (k i j n : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hjk : j ≤ k) (u : List ℕ) :
    u ∈ jumpClassC ω k i j n ↔
      (∀ m < ω u, ∃ l ∈ Set.Icc (j - 1) k, u ++ [m] ∈ jumpClassC ω k (i - 1) l n) ∧
      (∃ m < ω u, u ++ [m] ∈ jumpClassC ω k (i - 1) (j - 1) n) := by
  have hcomm := genJumpClass_succ_common (ω := ω) (W := normalWinIn ω k (n + 1))
    (L := normalLoseIn ω k n) hi hij (normalWinIn_disjoint_normalLoseIn ω k (n + 1) n)
    (fun c _ hc ↦ (normalWinIn_succ_iff ω k n c).mp hc) u
  change u ∈ genJumpClass ω (normalWinIn ω k (n + 1)) (normalLoseIn ω k n) i j ↔ _
  rw [hcomm]
  refine and_congr_left fun _ ↦ forall₂_congr fun m _ ↦ ⟨fun ⟨hcW, h2⟩ ↦ ?_, fun ⟨l, hl, hm⟩ ↦ ?_⟩
  · obtain ⟨v, hv, _⟩ := (normalWinIn_succ_iff ω k n _).mp hcW
    exact h2 ((jumpDescendantsFinset_nonempty_iff (by omega) _).mp ⟨v, hv⟩)
  · exact ⟨jumpClassC_subset_normalWinIn hl.2 hm, fun _ ↦ ⟨l, hl, hm⟩⟩

theorem mem_jumpClassC_append_iff (ω : List ℕ → ℕ) (k i j n : ℕ) (w u : List ℕ) :
    w ++ u ∈ jumpClassC ω k i j n ↔ u ∈ jumpClassC (ulamHarrisShift w ω) k i j n :=
  genJumpClass_append_iff (mem_normalWinIn_append_iff ω k (n + 1) w)
    (mem_normalLoseIn_append_iff ω k n w)

/-- Product measurability of `{ω | u ∈ jumpClassC ω k i j n}`. -/
theorem measurableSet_mem_jumpClassC (k i j n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ jumpClassC ω k i j n} :=
  measurableSet_genJumpClass (measurableSet_mem_normalWinIn k (n + 1))
    (measurableSet_mem_normalLoseIn k n)

/-- Inclusion $\mathcal{D}_{i,j,n} \subseteq \MW_k^{(n+1)}$. -/
theorem jumpClassD_subset_misereWinIn {ω : List ℕ → ℕ} {k i j n : ℕ} (hj : j ≤ k) :
    jumpClassD ω k i j n ⊆ misereWinIn ω k (n + 1) := fun u ⟨_, _, v, hv, hvL⟩ ↦
  (misereWinIn_succ_iff ω k n u).mpr (Or.inr ⟨v, jumpDescendantsFinset_mono hj u hv, hvL⟩)

/-- Pairwise disjointness of $\mathcal{D}_{i,j,n}$ in the second index $j$. -/
theorem jumpClassD_disjoint {ω : List ℕ → ℕ} {k i i' j j' n : ℕ} (hj : j ≠ j') :
    Disjoint (jumpClassD ω k i j n) (jumpClassD ω k i' j' n) := genJumpClass_disjoint hj

/-- Disjointness of $\mathcal{D}_{i,j,n}$ from $\ML_k^{(n)}$ when $j \le k$. -/
theorem jumpClassD_disjoint_misereLoseIn {ω : List ℕ → ℕ} {k i j n : ℕ} (hj : j ≤ k) :
    Disjoint (jumpClassD ω k i j n) (misereLoseIn ω k n) :=
  Set.disjoint_of_subset_left (jumpClassD_subset_misereWinIn hj)
    (misereWinIn_disjoint_misereLoseIn ω k (n + 1) n)

/-- Partition decomposition of $\MW_k^{(n+1)}$ into $\{\omega(u) = 0\} \cup \bigcup_{j=1}^k
\mathcal{D}_{0,j,n}$. -/
theorem mem_misereWinIn_succ_iff_jumpClassD {ω : List ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k)
    (u : List ℕ) :
    u ∈ misereWinIn ω k (n + 1) ↔ ω u = 0 ∨ ∃ j ∈ Set.Icc 1 k, u ∈ jumpClassD ω k 0 j n := by
  rw [misereWinIn_succ_iff, jumpDescendantsFinset_eq_empty_iff hk,
    exists_mem_jumpDescendantsFinset_iff_genJumpClass ω (misereWinIn ω k (n + 1))
      (misereLoseIn ω k n) k u]; rfl

/-- Child decomposition of $u \in \MW_k^{(n+1)}$. -/
theorem mem_misereWinIn_child_iff_jumpClassD {ω : List ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k)
    (u : List ℕ) :
    u ∈ misereWinIn ω k (n + 1) ↔ ω u = 0 ∨ ∃ m < ω u, u ++ [m] ∈ misereLoseIn ω k n ∨
      ∃ j ∈ Set.Icc 1 (k - 1), u ++ [m] ∈ jumpClassD ω k 0 j n := by
  rw [misereWinIn_succ_iff, jumpDescendantsFinset_eq_empty_iff hk]
  exact or_congr_right (exists_mem_jumpDescendantsFinset_child_iff_genJumpClass ω
    (misereWinIn ω k (n + 1)) (misereLoseIn ω k n) hk u)

/-- Child decomposition of $\ML_k^{(n+2)}$. -/
theorem mem_misereLoseIn_succ_succ_iff_jumpClassD {ω : List ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k)
    (u : List ℕ) :
    u ∈ misereLoseIn ω k (n + 2) ↔ 0 < ω u ∧
      ∀ m < ω u, ω (u ++ [m]) = 0 ∨ u ++ [m] ∈ jumpClassD ω k (k - 1) k n := by
  rw [misereLoseIn_succ_iff, jumpDescendantsFinset_nonempty_iff hk]
  have hdisj := misereWinIn_disjoint_misereLoseIn ω k (n + 1) n
  refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ ?_, fun h v hv ↦ ?_⟩
  · by_cases h0 : ω (u ++ [m]) = 0; · exact Or.inl h0
    right; have hne : jumpDescendantsFinset ω k (u ++ [m]) ≠ ∅ := by
      rwa [ne_eq, jumpDescendantsFinset_eq_empty_iff hk]
    obtain ⟨w, hw, hwL⟩ := ((misereWinIn_succ_iff ω k n _).mp
      (h _ (child_mem_jumpDescendantsFinset hk hm (Or.inl rfl)))).resolve_left hne
    exact ⟨fun z hz ↦ h z (child_mem_jumpDescendantsFinset hk hm (Or.inr hz)),
      fun z hz ↦ (Set.disjoint_left.mp hdisj)
        (h z (child_mem_jumpDescendantsFinset hk hm (Or.inr hz))), w, hw, hwL⟩
  · rw [show k = (k - 1) + 1 by omega, mem_jumpDescendantsFinset_iff_child] at hv
    rcases hv with ⟨m, hm, rfl | hm'⟩
    · rcases h m hm with h0 | hc
      · exact (misereWinIn_succ_iff ω k n _).mpr
          (Or.inl ((jumpDescendantsFinset_eq_empty_iff hk _).mpr h0))
      · exact jumpClassD_subset_misereWinIn le_rfl hc
    · rcases h m hm with h0 | hc
      · exfalso; rcases mem_jumpDescendantsFinset.mp hm' with ⟨s, hs, _, _, ha⟩
        cases s with | nil => exact hs rfl | cons a t =>
          simp only [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq,
            ulamHarrisShift_apply, List.append_nil, h0] at ha; omega
      · exact hc.1 v hm'

theorem mem_jumpClassD_zero_one_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ jumpClassD ω k 0 1 n ↔ ∃ m < ω u, u ++ [m] ∈ misereLoseIn ω k n := by simp [jumpClassD]

/-- Child characterization of $\mathcal{D}_{0,j,n}$ for $j \ge 2$. -/
theorem mem_jumpClassD_zero_succ_iff (ω : List ℕ → ℕ) (k j n : ℕ) (hj : 2 ≤ j) (u : List ℕ) :
    u ∈ jumpClassD ω k 0 j n ↔
      (∀ m < ω u, u ++ [m] ∉ misereLoseIn ω k n ∧
        ∀ l ∈ Set.Icc 1 (j - 2), u ++ [m] ∉ jumpClassD ω k 0 l n) ∧
      (∃ m < ω u, u ++ [m] ∈ jumpClassD ω k 0 (j - 1) n) :=
  genJumpClass_zero_succ_iff ω (misereWinIn ω k (n + 1)) (misereLoseIn ω k n) hj u

/-- Child characterization of $\mathcal{D}_{i,j,n}$ for $1 \le i < j \le k$
(\eqref{d_{i,j,n}_recursion}). -/
theorem mem_jumpClassD_succ_iff (ω : List ℕ → ℕ) (k i j n : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hjk : j ≤ k) (u : List ℕ) :
    u ∈ jumpClassD ω k i j n ↔
      (∀ m < ω u, ω (u ++ [m]) = 0 ∨
        ∃ l ∈ Set.Icc (j - 1) k, u ++ [m] ∈ jumpClassD ω k (i - 1) l n) ∧
      (∃ m < ω u, u ++ [m] ∈ jumpClassD ω k (i - 1) (j - 1) n) := by
  have hk : 1 ≤ k := by omega
  have hcomm := genJumpClass_succ_common (ω := ω) (W := misereWinIn ω k (n + 1))
    (L := misereLoseIn ω k n) hi hij (misereWinIn_disjoint_misereLoseIn ω k (n + 1) n)
    (fun c hpos hc ↦ ((misereWinIn_succ_iff ω k n c).mp hc).resolve_left
      (by rw [jumpDescendantsFinset_eq_empty_iff hk]; omega)) u
  change u ∈ genJumpClass ω (misereWinIn ω k (n + 1)) (misereLoseIn ω k n) i j ↔ _
  rw [hcomm]
  refine and_congr_left fun _ ↦ forall₂_congr fun m _ ↦ ⟨fun ⟨_, h2⟩ ↦ ?_, ?_⟩
  · by_cases h0 : ω (u ++ [m]) = 0; · exact Or.inl h0
    exact Or.inr (h2 (Nat.pos_of_ne_zero h0))
  · rintro (h0 | ⟨l, hl, hm⟩)
    · exact ⟨(misereWinIn_succ_iff ω k n _).mpr
        (Or.inl ((jumpDescendantsFinset_eq_empty_iff hk _).mpr h0)), fun hp ↦ absurd h0 (by omega)⟩
    · exact ⟨jumpClassD_subset_misereWinIn hl.2 hm, fun _ ↦ ⟨l, hl, hm⟩⟩

theorem mem_jumpClassD_append_iff (ω : List ℕ → ℕ) (k i j n : ℕ) (w u : List ℕ) :
    w ++ u ∈ jumpClassD ω k i j n ↔ u ∈ jumpClassD (ulamHarrisShift w ω) k i j n :=
  genJumpClass_append_iff (mem_misereWinIn_append_iff ω k (n + 1) w)
    (mem_misereLoseIn_append_iff ω k n w)

/-- Product measurability of `{ω | u ∈ jumpClassD ω k i j n}`. -/
theorem measurableSet_mem_jumpClassD (k i j n : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ jumpClassD ω k i j n} :=
  measurableSet_genJumpClass (measurableSet_mem_misereWinIn k (n + 1))
    (measurableSet_mem_misereLoseIn k n)

end VertexClasses

/-! ### 3. Concrete non-vacuity witnesses -/

section Witnesses

/-- Unary finite-depth tree of depth $d$: vertex $u$ has $1$ child if $|u| < d$ and $0$ otherwise.
-/
def depthTree (d : ℕ) : List ℕ → ℕ := fun u ↦ if u.length < d then 1 else 0

private lemma mem_jumpDescendantsFinset_depthTree_leaf {d k : ℕ} {u v : List ℕ} (hd : 1 ≤ d)
    (hu : u.length = d - 1) (hv : v ∈ jumpDescendantsFinset (depthTree d) k u) :
    v = u ++ [0] := by
  obtain ⟨s, hs, _, rfl, halive⟩ := mem_jumpDescendantsFinset.mp hv
  cases s with | nil => exact (hs rfl).elim | cons a t =>
    simp only [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq, ulamHarrisShift_apply,
      List.append_nil] at halive
    have ha0 : a = 0 := by
      have : depthTree d u = 1 := by simp [depthTree, show u.length < d by omega]
      omega
    cases t with | nil => simp [ha0] | cons b c =>
      simp only [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq, ulamHarrisShift_apply,
        List.append_nil] at halive
      have hleaf : depthTree d (u ++ [a]) = 0 := by simp [depthTree, hu]; omega
      omega

/-- Trivial tree witness on `fun _ ↦ 0`. -/
theorem root_mem_normalLose_and_misereWin_const_zero (k : ℕ) :
    [] ∈ normalLose (fun _ ↦ 0) k ∧ [] ∈ misereWin (fun _ ↦ 0) k ∧
      normalDuration (fun _ ↦ 0) k [] = 0 := by
  have hemp : jumpDescendantsFinset (fun _ ↦ 0) k [] = ∅ := by
    cases k with | zero => rfl | succ k => simp [jumpDescendantsFinset_succ]
  exact ⟨(normalLose_iff _ k []).mpr (by simp [hemp]), (misereWin_iff _ k []).mpr (Or.inl hemp),
    (normalDuration_eq_zero_iff (fun _ ↦ 0) k []).mpr hemp⟩

/-- Depth-1 tree witness on `depthTree 1`. -/
theorem depthOne_witness {k : ℕ} (hk : 1 ≤ k) :
    [] ∈ normalWin (depthTree 1) k ∧ [] ∈ misereLose (depthTree 1) k ∧
      [] ∈ jumpClassC (depthTree 1) k 0 1 1 ∧ normalDuration (depthTree 1) k [] = 1 := by
  have hc_nl : [0] ∈ normalLoseIn (depthTree 1) k 1 :=
    (normalLoseIn_one_iff_eq_zero hk _ _).mpr (by simp [depthTree])
  have hr_nw2 : [] ∈ normalWinIn (depthTree 1) k 2 :=
    (normalWinIn_succ_iff _ k 1 []).mpr ⟨[0], by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm]
      exact mem_jumpDescendantsFinset_iff_child.mpr ⟨0, by simp [depthTree], Or.inl rfl⟩, hc_nl⟩
  refine ⟨normalWinIn_subset_normalWin _ k 2 hr_nw2, misereLoseIn_subset_misereLose _ k 2
      ((misereLoseIn_succ_iff _ k 1 []).mpr ⟨(jumpDescendantsFinset_nonempty_iff hk _).mpr
        (by simp [depthTree]), fun v hv ↦ by
        rw [mem_jumpDescendantsFinset_depthTree_leaf le_rfl rfl hv]
        exact (misereWinIn_one_iff_eq_zero hk _ _).mpr (by simp [depthTree])⟩),
    (mem_jumpClassC_zero_one_iff _ k 1 []).mpr ⟨0, by simp [depthTree], hc_nl⟩,
    le_antisymm (sInf_le ⟨1, rfl, Or.inl hr_nw2⟩) ?_⟩
  change ((1 : ℕ) : ℕ∞) ≤ normalDuration (depthTree 1) k []
  rw [le_normalDuration_iff_mem_normalDrawIn, mem_normalDrawIn_iff, normalWinIn_one,
    normalLoseIn_one_iff_eq_zero hk]; simp [depthTree]

/-- Depth-2 and depth-3 class witnesses for $\mathcal{C}_{1,2,1}$ and $\mathcal{D}_{1,2,2}$. -/
theorem depthTwo_and_three_class_witness :
    [] ∈ jumpClassC (depthTree 2) 2 1 2 1 ∧ [] ∈ jumpClassD (depthTree 3) 2 1 2 2 := by
  have hc1 : [0] ∈ jumpClassC (depthTree 2) 2 0 1 1 :=
    (mem_jumpClassC_zero_one_iff _ 2 1 [0]).mpr ⟨0, by simp [depthTree],
      (normalLoseIn_one_iff_eq_zero (by decide) _ _).mpr (by simp [depthTree])⟩
  have hd1 : [0] ∈ jumpClassD (depthTree 3) 2 0 1 2 :=
    (mem_jumpClassD_zero_one_iff _ 2 2 [0]).mpr ⟨0, by simp [depthTree],
      (misereLoseIn_succ_iff _ 2 1 _).mpr ⟨(jumpDescendantsFinset_nonempty_iff (by decide) _).mpr
        (by simp [depthTree]), fun v hv ↦ by
        rw [mem_jumpDescendantsFinset_depthTree_leaf (by decide) rfl hv]
        exact (misereWinIn_one_iff_eq_zero (by decide) _ _).mpr (by simp [depthTree])⟩⟩
  refine ⟨(mem_jumpClassC_succ_iff _ 2 1 2 1 le_rfl (by decide) le_rfl []).mpr
      ⟨fun m hm ↦ ?_, 0, by simp [depthTree], hc1⟩,
    (mem_jumpClassD_succ_iff _ 2 1 2 2 le_rfl (by decide) le_rfl []).mpr
      ⟨fun m hm ↦ ?_, 0, by simp [depthTree], hd1⟩⟩
  · have hm0 : m = 0 := by simp [depthTree] at hm; omega
    subst hm0; exact ⟨1, ⟨le_rfl, by decide⟩, hc1⟩
  · have hm0 : m = 0 := by simp [depthTree] at hm; omega
    subst hm0; exact Or.inr ⟨1, ⟨le_rfl, by decide⟩, hd1⟩

/-- Infinite unary tree witness: on `fun _ ↦ 1`, every vertex is a draw, duration is $\top$,
and geodesic distance from `[]` to `[0, 0]` is $2$. -/
theorem const_one_draw_and_dist_witness {k : ℕ} (hk : 1 ≤ k) :
    [] ∈ normalDraw (fun _ ↦ 1) k ∧ [] ∈ misereDraw (fun _ ↦ 1) k ∧
      normalDuration (fun _ ↦ 1) k [] = ⊤ ∧
      ∃ h0 h2, (aliveTreeGraph (fun _ ↦ 1)).dist ⟨[], h0⟩ ⟨[0, 0], h2⟩ = 2 := by
  have hdraw : ∀ n u, u ∈ normalDrawIn (fun _ ↦ 1) k n ∧ u ∈ misereDrawIn (fun _ ↦ 1) k n :=
    fun n ↦ by induction n with | zero => intro u; simp | succ n ih =>
      intro u; obtain ⟨v, hv⟩ := (jumpDescendantsFinset_nonempty_iff hk (ω := fun _ ↦ 1) u).mpr
        Nat.zero_lt_one
      refine ⟨⟨fun h ↦ let ⟨w, _, hwL⟩ := (normalWinIn_succ_iff _ k n _).mp h; (ih w).1.2 hwL,
          fun h ↦ (ih v).1.1 ((normalLoseIn_succ_iff _ k n _).mp h v hv)⟩,
        ⟨fun h ↦ ((misereWinIn_succ_iff _ k n _).mp h).elim (fun he ↦
            ((jumpDescendantsFinset_nonempty_iff hk (ω := fun _ ↦ 1) u).mpr
              Nat.zero_lt_one).ne_empty he) fun ⟨w, _, hwL⟩ ↦ (ih w).2.2 hwL,
          fun h ↦ (ih v).2.1 (((misereLoseIn_succ_iff _ k n _).mp h).2 v hv)⟩⟩
  have h0 : [] ∈ ulamHarrisAliveSet (fun _ ↦ 1) := nil_mem_ulamHarrisAliveSet _
  have h2 : [0, 0] ∈ ulamHarrisAliveSet (fun _ ↦ 1) := by
    simp [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, ulamHarrisAlive_nil,
      ulamHarrisShift_apply]
  exact ⟨(normalDraw_eq_iInter _ k).symm ▸ Set.mem_iInter.mpr fun n ↦ (hdraw n []).1,
    (misereDraw_eq_iInter _ k).symm ▸ Set.mem_iInter.mpr fun n ↦ (hdraw n []).2,
    (normalDuration_eq_top_iff _ k []).mpr
      ((normalDraw_eq_iInter _ k).symm ▸ Set.mem_iInter.mpr fun n ↦ (hdraw n []).1),
    h0, h2, by rw [dist_aliveTreeGraph_eq_sub_of_prefix h0 h2 ⟨[0, 0], rfl⟩]; decide⟩

end Witnesses

end Papers.arxiv_2205_02124
