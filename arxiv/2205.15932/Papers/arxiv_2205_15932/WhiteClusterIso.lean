module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import Papers.arxiv_2205_15932.ParkingProcess

/-!
# White Void Clusters and Ordered Ulam–Harris Tree Isomorphism

Defines white clusters of void vertices in the parking configuration on `𝔹 = List Bool`, establishes
shifted subtree embeddings and barrier properties, constructs the canonical Ulam–Harris
offspring configuration `whiteTreeCfg ω` scanning void left children (`false`) before right
children (`true`), and builds the root- and length-preserving graph isomorphism
`whiteClusterIso : ProbabilityTheory.aliveTreeGraph (whiteTreeCfg ω) ≃g binTreeGraph.induce
(whiteCluster ω [])`.

## Main declarations

* `Papers.arxiv_2205_15932.whiteCluster`, `whiteCluster_def`, `mem_whiteCluster_nil_iff`,
  `whiteCluster_binShift_subset`, `prefix_of_mem_whiteCluster_of_not_isVoid`: white clusters of
  empty vertices in `𝔹` and their subtree embedding and barrier properties.
* `Papers.arxiv_2205_15932.voidChildrenCount`, `voidChildrenCount_def`, `whiteUlamRel`,
  `whiteTreeCfg`, `whiteTreeCfg_def`, `whiteTreeCfg_nil`, `ulamHarrisAlive_whiteTreeCfg_iff`:
  ordered Ulam–Harris traversal and offspring representation of the root white cluster.
* `Papers.arxiv_2205_15932.whiteClusterIso`, `infinite_whiteCluster_nil_iff`: graph isomorphism
  between `ProbabilityTheory.aliveTreeGraph (whiteTreeCfg ω)` and `binTreeGraph.induce
  (whiteCluster ω [])`, and characterization of infinitude via `HasInfiniteUlamHarrisRay`.

## Source correspondence

`ParkingBinary.tex` (`arXiv:2205.15932`): Section 1 (white
clusters of void vertices, lines 260, 273–276).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15932

open ProbabilityTheory Set

private abbrev Cfg := List Bool → ℕ

/-! ### White Void Clusters and Ordered Ulam–Harris Tree Isomorphism -/

/-- Connected component (white cluster) of empty vertices containing `u` in `binTreeGraph`. -/
def whiteCluster (ω : List Bool → ℕ) (u : List Bool) : Set (List Bool) :=
  {v | IsVoid ω u ∧ IsVoid ω v ∧
    ∃ p : binTreeGraph.Walk u v, ∀ w ∈ p.support, IsVoid ω w}

/-- Definitional unfolding of `whiteCluster`. -/
theorem whiteCluster_def (ω : List Bool → ℕ) (u : List Bool) :
    whiteCluster ω u = {v | IsVoid ω u ∧ IsVoid ω v ∧
      ∃ p : binTreeGraph.Walk u v, ∀ w ∈ p.support, IsVoid ω w} := by rfl

private lemma prefix_snoc_iff {w u : List Bool} {b : Bool} :
    w <+: u ++ [b] ↔ w <+: u ∨ w = u ++ [b] := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_,
    fun h ↦ h.elim (·.trans (List.prefix_append _ _)) (· ▸ List.prefix_rfl)⟩
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil] at ht; exact Or.inr ht
  | append_singleton _ _ _ =>
    rw [← List.append_assoc] at ht; exact Or.inl ⟨_, by simpa using congrArg List.dropLast ht⟩

private def walkFromNil (u : List Bool) : binTreeGraph.Walk [] u :=
  List.reverseRecOn u .nil fun _ b p ↦ p.concat (binTreeGraph_adj.mpr (Or.inl ⟨b, rfl⟩))

private lemma support_walkFromNil {u w : List Bool} (hw : w ∈ (walkFromNil u).support) :
    w <+: u := by
  induction u using List.reverseRecOn with
  | nil => exact (by simpa [walkFromNil] using hw : w = []) ▸ List.prefix_rfl
  | append_singleton _ _ ih =>
    simp only [walkFromNil, List.reverseRecOn_concat, SimpleGraph.Walk.support_concat,
      List.mem_append, List.mem_singleton] at hw
    exact prefix_snoc_iff.mpr (hw.imp ih id)

private lemma crossing_mem {u x y : List Bool} {b : Bool} (p : binTreeGraph.Walk x y)
    (hx : ¬(u ++ [b] <+: x)) (hy : u ++ [b] <+: y) :
    u ∈ p.support ∧ u ++ [b] ∈ p.support := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons x z _ hadj q ih =>
    by_cases hz : u ++ [b] <+: z
    · rcases binTreeGraph_adj.mp hadj with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · refine (prefix_snoc_iff.mp hz).elim (fun h ↦ (hx h).elim) fun heq ↦ ?_
        obtain rfl : x = u := by simpa using congrArg List.dropLast heq.symm
        obtain rfl : c = b := by simpa using heq.symm
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ q.start_mem_support⟩
      · exact (hx (hz.trans (List.prefix_append z [c]))).elim
    · obtain ⟨h1, h2⟩ := ih hz hy
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- Membership in the root white cluster `whiteCluster ω []` holds iff every prefix of `v` is
empty after parking. -/
theorem mem_whiteCluster_nil_iff {ω : List Bool → ℕ} {v : List Bool} :
    v ∈ whiteCluster ω [] ↔ ∀ w : List Bool, w <+: v → IsVoid ω w := by
  refine ⟨fun ⟨h0, _, p, hp⟩ w hw ↦ ?_, fun h ↦ ⟨h [] List.nil_prefix, h v List.prefix_rfl,
    walkFromNil v, fun w hw ↦ h w (support_walkFromNil hw)⟩⟩
  induction w using List.reverseRecOn with
  | nil => exact h0
  | append_singleton u b _ => exact hp _ (crossing_mem p (by simp) hw).2

/-- Shifted subtree embedding into `whiteCluster ω u`: whenever `IsVoid ω u`, translating the
root white cluster of `binShift u ω` by `u ++ ·` lands inside `whiteCluster ω u`. -/
theorem whiteCluster_binShift_subset {ω : List Bool → ℕ} {u : List Bool} (hω : IsVoid ω u) :
    (fun v ↦ u ++ v) '' whiteCluster (binShift u ω) [] ⊆ whiteCluster ω u := by
  rintro _ ⟨v, hv, rfl⟩
  have hmem := mem_whiteCluster_nil_iff.mp hv
  let f : binTreeGraph →g binTreeGraph :=
    ⟨(u ++ ·), fun {a b} hab ↦ by simpa [binTreeGraph_adj, List.append_assoc] using hab⟩
  have hwalk : ∀ w ∈ (((walkFromNil v).map f).copy (List.append_nil u) rfl).support,
      IsVoid ω w := by
    intro w hw
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨z, hz, rfl⟩
    have hz_void := hmem z (support_walkFromNil hz)
    rw [isVoid_def, parkingVisits_binShift] at hz_void
    exact (isVoid_def ω (u ++ z)).mpr hz_void
  have hv_void : IsVoid ω (u ++ v) := by
    have h0 := hmem v List.prefix_rfl
    rw [isVoid_def, parkingVisits_binShift] at h0
    exact (isVoid_def ω (u ++ v)).mpr h0
  exact ⟨hω, hv_void, ((walkFromNil v).map f).copy (List.append_nil u) rfl, hwalk⟩

/-- Barrier property: if `u` is not empty (`¬IsVoid ω u`), then every vertex in the white cluster
of a child `u ++ [b]` lies in the subtree above `u ++ [b]`. -/
theorem prefix_of_mem_whiteCluster_of_not_isVoid {ω : List Bool → ℕ} {u : List Bool}
    (hocc : ¬IsVoid ω u) (b : Bool) {v : List Bool} (hv : v ∈ whiteCluster ω (u ++ [b])) :
    u ++ [b] <+: v := by
  by_contra hnv
  exact hocc (hv.2.2.choose_spec u (List.mem_reverse.mp
    (SimpleGraph.Walk.support_reverse hv.2.2.choose ▸
      (crossing_mem hv.2.2.choose.reverse hnv List.prefix_rfl).1)))

/-- Number of empty children among `[false]` and `[true]` of the root `[]` under `η`. -/
noncomputable def voidChildrenCount (η : List Bool → ℕ) : ℕ :=
  have := Classical.propDecidable
  (if IsVoid η [false] then 1 else 0) + (if IsVoid η [true] then 1 else 0)

/-- Definitional unfolding of `voidChildrenCount`. -/
theorem voidChildrenCount_def (η : List Bool → ℕ) :
    voidChildrenCount η =
      @ite ℕ (IsVoid η [false]) (Classical.propDecidable _) 1 0 +
        @ite ℕ (IsVoid η [true]) (Classical.propDecidable _) 1 0 := by rfl

/-- `voidChildrenCount η = 2` when both `[false]` and `[true]` are void. -/
theorem voidChildrenCount_eq_two {η : List Bool → ℕ} (hf : IsVoid η [false])
    (ht : IsVoid η [true]) : voidChildrenCount η = 2 := by
  rw [voidChildrenCount_def, ite_eq_left_of_eq_true _ _ (eq_true hf),
    ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- `voidChildrenCount η = 1` when `[false]` is void and `[true]` is not void. -/
theorem voidChildrenCount_eq_one_false {η : List Bool → ℕ} (hf : IsVoid η [false])
    (ht : ¬IsVoid η [true]) : voidChildrenCount η = 1 := by
  rw [voidChildrenCount_def, ite_eq_left_of_eq_true _ _ (eq_true hf),
    ite_eq_right_of_eq_false _ _ (eq_false ht)]

/-- `voidChildrenCount η = 1` when `[false]` is not void and `[true]` is void. -/
theorem voidChildrenCount_eq_one_true {η : List Bool → ℕ} (hf : ¬IsVoid η [false])
    (ht : IsVoid η [true]) : voidChildrenCount η = 1 := by
  rw [voidChildrenCount_def, ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- `voidChildrenCount η = 0` when neither `[false]` nor `[true]` is void. -/
theorem voidChildrenCount_eq_zero {η : List Bool → ℕ} (hf : ¬IsVoid η [false])
    (ht : ¬IsVoid η [true]) : voidChildrenCount η = 0 := by
  rw [voidChildrenCount_def, ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_right_of_eq_false _ _ (eq_false ht)]

/-- `voidChildrenCount η ≤ 2` for every configuration `η`. -/
theorem voidChildrenCount_le_two (η : List Bool → ℕ) : voidChildrenCount η ≤ 2 := by
  by_cases hf : IsVoid η [false] <;> by_cases ht : IsVoid η [true]
  · simp [voidChildrenCount_eq_two hf ht]
  · simp [voidChildrenCount_eq_one_false hf ht]
  · simp [voidChildrenCount_eq_one_true hf ht]
  · simp [voidChildrenCount_eq_zero hf ht]

/-- Canonical traversal sending an Ulam–Harris word `u : List ℕ` to the corresponding word in the
binary tree `𝔹`, scanning void left children (`false`) before void right children (`true`). -/
noncomputable def whiteUlamRel (η : List Bool → ℕ) : List ℕ → Option (List Bool)
  | [] => some []
  | 0 :: u =>
      have := Classical.propDecidable
      if IsVoid η [false] then (whiteUlamRel (binShift [false] η) u).map (false :: ·)
      else if IsVoid η [true] then (whiteUlamRel (binShift [true] η) u).map (true :: ·)
      else none
  | 1 :: u =>
      have := Classical.propDecidable
      if IsVoid η [false] ∧ IsVoid η [true] then
        (whiteUlamRel (binShift [true] η) u).map (true :: ·)
      else none
  | (_ + 2) :: _ => none

/-- Evaluation of `whiteUlamRel` on `[]`. -/
@[simp] theorem whiteUlamRel_nil (η : List Bool → ℕ) : whiteUlamRel η [] = some [] := by rfl

/-- Evaluation of `whiteUlamRel` on `0 :: u` when `[false]` is void. -/
theorem whiteUlamRel_zero_of_false {η : List Bool → ℕ} (u : List ℕ) (hf : IsVoid η [false]) :
    whiteUlamRel η (0 :: u) = (whiteUlamRel (binShift [false] η) u).map (false :: ·) := by
  rw [whiteUlamRel, ite_eq_left_of_eq_true _ _ (eq_true hf)]

/-- Evaluation of `whiteUlamRel` on `0 :: u` when `[false]` is not void and `[true]` is void. -/
theorem whiteUlamRel_zero_of_not_false {η : List Bool → ℕ} (u : List ℕ)
    (hf : ¬IsVoid η [false]) (ht : IsVoid η [true]) :
    whiteUlamRel η (0 :: u) = (whiteUlamRel (binShift [true] η) u).map (true :: ·) := by
  rw [whiteUlamRel, ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- Evaluation of `whiteUlamRel` on `0 :: u` when neither `[false]` nor `[true]` is void. -/
theorem whiteUlamRel_zero_of_neither {η : List Bool → ℕ} (u : List ℕ)
    (hf : ¬IsVoid η [false]) (ht : ¬IsVoid η [true]) :
    whiteUlamRel η (0 :: u) = none := by
  rw [whiteUlamRel, ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_right_of_eq_false _ _ (eq_false ht)]

/-- Evaluation of `whiteUlamRel` on `1 :: u` when both `[false]` and `[true]` are void. -/
theorem whiteUlamRel_one_of_both {η : List Bool → ℕ} (u : List ℕ) (hf : IsVoid η [false])
    (ht : IsVoid η [true]) :
    whiteUlamRel η (1 :: u) = (whiteUlamRel (binShift [true] η) u).map (true :: ·) := by
  rw [whiteUlamRel, ite_eq_left_of_eq_true _ _ (eq_true ⟨hf, ht⟩)]

/-- Evaluation of `whiteUlamRel` on `1 :: u` when not both children are void. -/
theorem whiteUlamRel_one_of_not {η : List Bool → ℕ} (u : List ℕ)
    (h : ¬(IsVoid η [false] ∧ IsVoid η [true])) :
    whiteUlamRel η (1 :: u) = none := by
  rw [whiteUlamRel, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Evaluation of `whiteUlamRel` on `(k + 2) :: u`. -/
@[simp] theorem whiteUlamRel_add_two (η : List Bool → ℕ) (k : ℕ) (u : List ℕ) :
    whiteUlamRel η ((k + 2) :: u) = none := by rfl

/-- Ordered Ulam–Harris offspring configuration `List ℕ → ℕ` induced by the root white cluster of
`ω : List Bool → ℕ`. -/
noncomputable def whiteTreeCfg (ω : List Bool → ℕ) (u : List ℕ) : ℕ :=
  match whiteUlamRel ω u with
  | none => 0
  | some v => voidChildrenCount (binShift v ω)

/-- Definitional unfolding of `whiteTreeCfg`. -/
theorem whiteTreeCfg_def (ω : List Bool → ℕ) (u : List ℕ) :
    whiteTreeCfg ω u = match whiteUlamRel ω u with
      | none => 0
      | some v => voidChildrenCount (binShift v ω) := by rfl

/-- Value of `whiteTreeCfg ω` at the root `[]`. -/
@[simp] theorem whiteTreeCfg_nil (ω : List Bool → ℕ) :
    whiteTreeCfg ω [] = voidChildrenCount ω := by
  simp [whiteTreeCfg_def]

/-- Shift of `whiteTreeCfg ω` by `[0]` when the left root child `[false]` is void. -/
theorem ulamHarrisShift_zero_whiteTreeCfg_of_false {ω : List Bool → ℕ}
    (hf : IsVoid ω [false]) :
    ProbabilityTheory.ulamHarrisShift [0] (whiteTreeCfg ω) =
      whiteTreeCfg (binShift [false] ω) := by
  ext u
  rw [ProbabilityTheory.ulamHarrisShift_apply, List.singleton_append, whiteTreeCfg_def,
    whiteTreeCfg_def, whiteUlamRel_zero_of_false u hf]
  cases whiteUlamRel (binShift [false] ω) u with
  | none => rfl
  | some v => simp [← binShift_append]

/-- Shift of `whiteTreeCfg ω` by `[0]` when `[false]` is not void and `[true]` is void. -/
theorem ulamHarrisShift_zero_whiteTreeCfg_of_not_false {ω : List Bool → ℕ}
    (hf : ¬IsVoid ω [false]) (ht : IsVoid ω [true]) :
    ProbabilityTheory.ulamHarrisShift [0] (whiteTreeCfg ω) =
      whiteTreeCfg (binShift [true] ω) := by
  ext u
  rw [ProbabilityTheory.ulamHarrisShift_apply, List.singleton_append, whiteTreeCfg_def,
    whiteTreeCfg_def, whiteUlamRel_zero_of_not_false u hf ht]
  cases whiteUlamRel (binShift [true] ω) u with
  | none => rfl
  | some v => simp [← binShift_append]

/-- Shift of `whiteTreeCfg ω` by `[1]` when both `[false]` and `[true]` are void. -/
theorem ulamHarrisShift_one_whiteTreeCfg {ω : List Bool → ℕ}
    (hf : IsVoid ω [false]) (ht : IsVoid ω [true]) :
    ProbabilityTheory.ulamHarrisShift [1] (whiteTreeCfg ω) =
      whiteTreeCfg (binShift [true] ω) := by
  ext u
  rw [ProbabilityTheory.ulamHarrisShift_apply, List.singleton_append, whiteTreeCfg_def,
    whiteTreeCfg_def, whiteUlamRel_one_of_both u hf ht]
  cases whiteUlamRel (binShift [true] ω) u with
  | none => rfl
  | some v => simp [← binShift_append]

/-- An Ulam–Harris word `u` is alive in `whiteTreeCfg ω` iff `whiteUlamRel ω u` is `some _`. -/
theorem ulamHarrisAlive_whiteTreeCfg_iff (ω : List Bool → ℕ) (u : List ℕ) :
    ProbabilityTheory.ulamHarrisAlive (whiteTreeCfg ω) u = true ↔ (whiteUlamRel ω u).isSome := by
  induction u generalizing ω with
  | nil => simp
  | cons i u ih =>
    rw [ProbabilityTheory.ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq,
      whiteTreeCfg_nil]
    rcases i with _ | _ | k
    · by_cases hf : IsVoid ω [false]
      · rw [whiteUlamRel_zero_of_false u hf, Option.isSome_map,
          ulamHarrisShift_zero_whiteTreeCfg_of_false hf, ih]
        by_cases ht : IsVoid ω [true]
        · simp [voidChildrenCount_eq_two hf ht]
        · simp [voidChildrenCount_eq_one_false hf ht]
      · by_cases ht : IsVoid ω [true]
        · rw [whiteUlamRel_zero_of_not_false u hf ht, Option.isSome_map,
            ulamHarrisShift_zero_whiteTreeCfg_of_not_false hf ht, ih,
            voidChildrenCount_eq_one_true hf ht]
          simp
        · simp [whiteUlamRel_zero_of_neither u hf ht, voidChildrenCount_eq_zero hf ht]
    · by_cases hf : IsVoid ω [false] <;> by_cases ht : IsVoid ω [true]
      · rw [whiteUlamRel_one_of_both u hf ht, Option.isSome_map,
          ulamHarrisShift_one_whiteTreeCfg hf ht, ih, voidChildrenCount_eq_two hf ht]
        simp
      · simp [whiteUlamRel_one_of_not u (by tauto), voidChildrenCount_eq_one_false hf ht]
      · simp [whiteUlamRel_one_of_not u (by tauto), voidChildrenCount_eq_one_true hf ht]
      · simp [whiteUlamRel_one_of_not u (by tauto), voidChildrenCount_eq_zero hf ht]
    · have hle := voidChildrenCount_le_two ω
      simp only [whiteUlamRel_add_two, Option.isSome_none, Bool.false_eq_true, iff_false, not_and]
      intro hlt; omega

private lemma whiteUlamRel_some_mem_and_length {ω : List Bool → ℕ} (hω : IsVoid ω [])
    {u : List ℕ} {v : List Bool} (hv : whiteUlamRel ω u = some v) :
    v ∈ whiteCluster ω [] ∧ v.length = u.length := by
  induction u generalizing ω v with
  | nil =>
    simp only [whiteUlamRel_nil, Option.some.injEq] at hv
    subst hv
    exact ⟨mem_whiteCluster_nil_iff.mpr fun w hw ↦ by
      obtain rfl : w = [] := by simpa using hw
      exact hω, rfl⟩
  | cons i u ih =>
    have hstep (b : Bool) (hb : IsVoid ω [b]) {v' : List Bool}
        (hsub : whiteUlamRel (binShift [b] ω) u = some v') (heq : b :: v' = v) :
        v ∈ whiteCluster ω [] ∧ v.length = (i :: u).length := by
      have hroot' : IsVoid (binShift [b] ω) [] := by
        simpa [isVoid_def, parkingVisits_binShift] using hb
      obtain ⟨hv'_mem, hv'_len⟩ := ih hroot' hsub
      subst heq
      refine ⟨mem_whiteCluster_nil_iff.mpr fun w hw ↦ ?_, by simp [hv'_len]⟩
      cases w with
      | nil => exact hω
      | cons c w' =>
        rcases List.cons_prefix_iff.mp hw with ⟨w'', heq', hw'⟩
        rcases List.cons.inj heq' with ⟨hb_eq, hv'_eq⟩
        subst hb_eq
        simpa [isVoid_def, parkingVisits_binShift] using
          mem_whiteCluster_nil_iff.mp hv'_mem w' (hv'_eq ▸ hw')
    rcases i with _ | _ | _
    · by_cases hf : IsVoid ω [false]
      · rw [whiteUlamRel_zero_of_false u hf] at hv
        rcases Option.map_eq_some_iff.mp hv with ⟨v', hv', rfl⟩
        exact hstep false hf hv' rfl
      · by_cases ht : IsVoid ω [true]
        · rw [whiteUlamRel_zero_of_not_false u hf ht] at hv
          rcases Option.map_eq_some_iff.mp hv with ⟨v', hv', rfl⟩
          exact hstep true ht hv' rfl
        · rw [whiteUlamRel_zero_of_neither u hf ht] at hv; cases hv
    · by_cases hft : IsVoid ω [false] ∧ IsVoid ω [true]
      · rw [whiteUlamRel_one_of_both u hft.1 hft.2] at hv
        rcases Option.map_eq_some_iff.mp hv with ⟨v', hv', rfl⟩
        exact hstep true hft.2 hv' rfl
      · rw [whiteUlamRel_one_of_not u hft] at hv; cases hv
    · simp at hv

private lemma whiteUlamRel_cons_eq_some {ω : List Bool → ℕ} {i : ℕ} {u : List ℕ} {v : List Bool}
    (h : whiteUlamRel ω (i :: u) = some v) :
    ∃ (b : Bool) (v' : List Bool),
      v = b :: v' ∧ whiteUlamRel (binShift [b] ω) u = some v' ∧
        ((i = 0 ∧ b = false ∧ IsVoid ω [false]) ∨
         (i = 0 ∧ b = true ∧ ¬IsVoid ω [false] ∧ IsVoid ω [true]) ∨
         (i = 1 ∧ b = true ∧ IsVoid ω [false] ∧ IsVoid ω [true])) := by
  rcases i with _ | _ | _
  · by_cases hf : IsVoid ω [false]
    · rw [whiteUlamRel_zero_of_false u hf] at h
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨false, v', rfl, hv', Or.inl ⟨rfl, rfl, hf⟩⟩
    · by_cases ht : IsVoid ω [true]
      · rw [whiteUlamRel_zero_of_not_false u hf ht] at h
        obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨true, v', rfl, hv', Or.inr (Or.inl ⟨rfl, rfl, hf, ht⟩)⟩
      · rw [whiteUlamRel_zero_of_neither u hf ht] at h; cases h
  · by_cases hft : IsVoid ω [false] ∧ IsVoid ω [true]
    · rw [whiteUlamRel_one_of_both u hft.1 hft.2] at h
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨true, v', rfl, hv', Or.inr (Or.inr ⟨rfl, rfl, hft.1, hft.2⟩)⟩
    · rw [whiteUlamRel_one_of_not u hft] at h; cases h
  · simp at h

private lemma whiteUlamRel_inj {ω : List Bool → ℕ} {u₁ u₂ : List ℕ} {v : List Bool}
    (h₁ : whiteUlamRel ω u₁ = some v) (h₂ : whiteUlamRel ω u₂ = some v) : u₁ = u₂ := by
  induction u₁ generalizing ω u₂ v with
  | nil =>
    simp only [whiteUlamRel_nil, Option.some.injEq] at h₁
    subst h₁
    cases u₂ with
    | nil => rfl
    | cons _ _ => obtain ⟨_, _, hnil, _⟩ := whiteUlamRel_cons_eq_some h₂; cases hnil
  | cons i₁ w₁ ih =>
    cases u₂ with
    | nil =>
      simp only [whiteUlamRel_nil, Option.some.injEq] at h₂
      subst h₂
      obtain ⟨_, _, hnil, _⟩ := whiteUlamRel_cons_eq_some h₁
      cases hnil
    | cons i₂ w₂ =>
      obtain ⟨b₁, v₁, rfl, hw₁, hc₁⟩ := whiteUlamRel_cons_eq_some h₁
      obtain ⟨b₂, v₂, hveq, hw₂, hc₂⟩ := whiteUlamRel_cons_eq_some h₂
      rcases List.cons.inj hveq with ⟨rfl, rfl⟩
      obtain rfl : i₁ = i₂ := by
        rcases hc₁ with ⟨rfl, rfl, h₁⟩ | ⟨rfl, rfl, h₁, _⟩ | ⟨rfl, rfl, h₁, _⟩ <;>
          rcases hc₂ with ⟨rfl, hb, h₂⟩ | ⟨rfl, hb, h₂, _⟩ | ⟨rfl, hb, h₂, _⟩ <;>
          first | rfl | (cases hb; done) | exact (h₁ h₂).elim | exact (h₂ h₁).elim
      exact congrArg (i₁ :: ·) (ih hw₁ hw₂)

private lemma whiteUlamRel_surj {ω : List Bool → ℕ} (hω : IsVoid ω []) {v : List Bool}
    (hv : v ∈ whiteCluster ω []) : ∃ u : List ℕ, whiteUlamRel ω u = some v := by
  induction v generalizing ω with
  | nil => exact ⟨[], rfl⟩
  | cons b v' ih =>
    have hmem := mem_whiteCluster_nil_iff.mp hv
    have hb : IsVoid ω [b] := hmem [b] (by simp)
    have hroot' : IsVoid (binShift [b] ω) [] := by
      simpa [isVoid_def, parkingVisits_binShift] using hb
    have hv' : v' ∈ whiteCluster (binShift [b] ω) [] :=
      mem_whiteCluster_nil_iff.mpr fun w hw ↦ by
        simpa [isVoid_def, parkingVisits_binShift] using hmem (b :: w) (by simpa using hw)
    obtain ⟨w, hw⟩ := ih hroot' hv'
    cases b with
    | false => exact ⟨0 :: w, by rw [whiteUlamRel_zero_of_false w hb, hw]; rfl⟩
    | true =>
      by_cases hf : IsVoid ω [false]
      · exact ⟨1 :: w, by rw [whiteUlamRel_one_of_both w hf hb, hw]; rfl⟩
      · exact ⟨0 :: w, by rw [whiteUlamRel_zero_of_not_false w hf hb, hw]; rfl⟩

private lemma whiteUlamRel_snoc_some_iff {ω : List Bool → ℕ} {u : List ℕ} {i : ℕ}
    {v : List Bool} (hv : whiteUlamRel ω u = some v) :
    whiteUlamRel ω (u ++ [i]) = (whiteUlamRel (binShift v ω) [i]).map (v ++ ·) := by
  induction u generalizing ω v with
  | nil =>
    simp only [whiteUlamRel_nil, Option.some.injEq] at hv
    subst hv
    simp
  | cons j w ih =>
    obtain ⟨b, v', rfl, hw, hc⟩ := whiteUlamRel_cons_eq_some hv
    have hleft : whiteUlamRel ω ((j :: w) ++ [i]) =
        (whiteUlamRel (binShift [b] ω) (w ++ [i])).map (b :: ·) := by
      rcases hc with ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl, hnf, ht⟩ | ⟨rfl, rfl, hf, ht⟩
      · exact whiteUlamRel_zero_of_false (w ++ [i]) hf
      · exact whiteUlamRel_zero_of_not_false (w ++ [i]) hnf ht
      · exact whiteUlamRel_one_of_both (w ++ [i]) hf ht
    rw [hleft, ih hw, Option.map_map, ← binShift_append]
    rfl

/-- Canonical root- and length-preserving graph isomorphism between the ordered Galton–Watson
tree `ProbabilityTheory.aliveTreeGraph (whiteTreeCfg ω)` and the root white cluster
`whiteCluster ω []` induced inside `binTreeGraph`, whenever `IsVoid ω []`. -/
noncomputable def whiteClusterIso (ω : List Bool → ℕ) (hω : IsVoid ω []) :
    ProbabilityTheory.aliveTreeGraph (whiteTreeCfg ω) ≃g
      binTreeGraph.induce (whiteCluster ω []) where
  toFun u :=
    let hu := (ulamHarrisAlive_whiteTreeCfg_iff ω u.1).mp u.2
    ⟨Option.get _ hu, (whiteUlamRel_some_mem_and_length hω (Option.get_mem hu)).1⟩
  invFun v :=
    let hv := whiteUlamRel_surj hω v.2
    ⟨hv.choose, (ulamHarrisAlive_whiteTreeCfg_iff ω _).mpr (by rw [hv.choose_spec]; rfl)⟩
  left_inv u := by
    let hu := (ulamHarrisAlive_whiteTreeCfg_iff ω u.1).mp u.2
    exact Subtype.ext <| whiteUlamRel_inj
      (whiteUlamRel_surj hω
        (whiteUlamRel_some_mem_and_length hω (Option.get_mem hu)).1).choose_spec
      (Option.get_mem hu)
  right_inv v := by
    let hv := whiteUlamRel_surj hω v.2
    let hu : (whiteUlamRel ω hv.choose).isSome = true := by rw [hv.choose_spec]; rfl
    exact Subtype.ext <| Option.some.inj ((Option.get_mem hu).symm.trans hv.choose_spec)
  map_rel_iff' {u₁ u₂} := by
    change binTreeGraph.Adj (Option.get _ _) (Option.get _ _) ↔
      (ProbabilityTheory.aliveTreeGraph (whiteTreeCfg ω)).Adj u₁ u₂
    rw [ProbabilityTheory.aliveTreeGraph_adj, ProbabilityTheory.ulamHarrisGraph_adj,
      binTreeGraph_adj]
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp
      ((ulamHarrisAlive_whiteTreeCfg_iff ω u₁.1).mp u₁.2)
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp
      ((ulamHarrisAlive_whiteTreeCfg_iff ω u₂.1).mp u₂.2)
    have hg₁ : Option.get _ ((ulamHarrisAlive_whiteTreeCfg_iff ω u₁.1).mp u₁.2) = v₁ :=
      Option.some.inj ((Option.get_mem _).symm.trans hv₁)
    have hg₂ : Option.get _ ((ulamHarrisAlive_whiteTreeCfg_iff ω u₂.1).mp u₂.2) = v₂ :=
      Option.some.inj ((Option.get_mem _).symm.trans hv₂)
    rw [hg₁, hg₂]
    have hchild (u u' : List ℕ) (v v' : List Bool) (hu : whiteUlamRel ω u = some v)
        (hu' : whiteUlamRel ω u' = some v') :
        (∃ b : Bool, v' = v ++ [b]) ↔ ∃ i : ℕ, u' = u ++ [i] := by
      refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · have hv_mem := (whiteUlamRel_some_mem_and_length hω hu').1
        have hvb : IsVoid (binShift v ω) [b] := by
          rw [isVoid_def, parkingVisits_binShift]
          exact (isVoid_def ω (v ++ [b])).mp
            (mem_whiteCluster_nil_iff.mp hv_mem (v ++ [b]) (hb ▸ List.prefix_rfl))
        have hstep : ∃ i : ℕ, whiteUlamRel (binShift v ω) [i] = some [b] := by
          cases b with
          | false => exact ⟨0, by rw [whiteUlamRel_zero_of_false [] hvb]; rfl⟩
          | true =>
            by_cases hf : IsVoid (binShift v ω) [false]
            · exact ⟨1, by rw [whiteUlamRel_one_of_both [] hf hvb]; rfl⟩
            · exact ⟨0, by rw [whiteUlamRel_zero_of_not_false [] hf hvb]; rfl⟩
        obtain ⟨i, hi⟩ := hstep
        have hrel : whiteUlamRel ω (u ++ [i]) = some v' := by
          rw [whiteUlamRel_snoc_some_iff hu, hi, Option.map_some, ← hb]
        exact ⟨i, whiteUlamRel_inj hu' hrel⟩
      · obtain rfl := hi
        have hrel := whiteUlamRel_snoc_some_iff (i := i) hu
        rw [hu'] at hrel
        obtain ⟨s, hs, hvs⟩ := Option.map_eq_some_iff.mp hrel.symm
        obtain ⟨b, s', rfl, hs', _⟩ := whiteUlamRel_cons_eq_some hs
        simp only [whiteUlamRel_nil, Option.some.injEq] at hs'
        subst hs'
        exact ⟨b, hvs.symm⟩
    exact or_congr (hchild u₁.1 u₂.1 v₁ v₂ hv₁ hv₂) (hchild u₂.1 u₁.1 v₂ v₁ hv₂ hv₁)

/-- When `IsVoid ω []`, the root white cluster `whiteCluster ω []` is infinite if and only if
`ProbabilityTheory.HasInfiniteUlamHarrisRay (whiteTreeCfg ω)`. -/
theorem infinite_whiteCluster_nil_iff {ω : List Bool → ℕ} (hω : IsVoid ω []) :
    (whiteCluster ω []).Infinite ↔
      ProbabilityTheory.HasInfiniteUlamHarrisRay (whiteTreeCfg ω) := by
  rw [ProbabilityTheory.hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet,
    ← Set.infinite_coe_iff, ← Set.infinite_coe_iff]
  exact (whiteClusterIso ω hω).toEquiv.infinite_iff.symm

end Papers.arxiv_2205_15932
