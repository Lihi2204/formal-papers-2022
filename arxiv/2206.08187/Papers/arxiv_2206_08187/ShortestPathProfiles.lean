module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2206_08187.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.BigOperators

/-!
# Walk Profiles, Cycle Bypassing, and Value-Count Bounds (Section 3.1)

This module formalizes the mathematical foundation of Section 3.1 (`main.tex:963-1048`) of
Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- Surjective uniform-width indexing `loc : V → Fin σ → M` of nonempty uncertainty sets `U_i`
  (`exists_loc_surj`), walk edge costs `walkEdgeCost`, exact simple-path profiles `pathProfile`,
  and recursive walk profiles `walkProfile`.
- Exact agreement between `walkProfile` and `pathProfile` / `weightRobustCost` on every simple
  path (`walkProfile_eq_pathProfile_of_isPath`,
  `profileMax_walkProfile_eq_weightRobustCost_of_isPath`).
- Pointwise cycle-bypassing monotonicity `walkProfile_bypass_le` under any non-negative symmetric
  weight function `d` (without requiring the triangle inequality).
- Disproof `not_simple_path_dp_recursion_literal` of the literal simple-path recursion equality
  (`eq:recursion`, `main.tex:1010-1015`).
- Profile tables `dpWalkTable`, profile and value counts `dpProfileCount` (`n_P`) and `dpValCount`
  (`n_val`), the fundamental bound `n_P ≤ (n_val) ^ σ` (`dpProfileCount_le_dpValCount_pow`),
  the small-metric bound `n_val ≤ n ^ (|M| * (|M| - 1) / 2)` (`dpValCount_le_small_metric`),
  and the integer-weight bound `n_val ≤ n * D` (`dpValCount_le_integer_weights`).
-/

public section

namespace Papers.arxiv_2206_08187

/-- `Finset.univ : Finset (Fin σ)` is nonempty whenever `0 < σ`. -/
theorem finUnivNonempty {σ : ℕ} (hσ : 0 < σ) : (Finset.univ : Finset (Fin σ)).Nonempty :=
  ⟨⟨0, hσ⟩, Finset.mem_univ _⟩

section WalkProfiles

variable {V M : Type*} {G : SimpleGraph V}

/-- The uncertainty finset of vertex `i` induced by an indexed location table `loc : V → Fin σ → M`.
-/
noncomputable def locFinset {σ : ℕ} (loc : V → Fin σ → M) (i : V) : Finset M := by
  classical
  exact Finset.univ.image (loc i)

/-- Membership in `locFinset`. -/
theorem mem_locFinset_iff {σ : ℕ} (loc : V → Fin σ → M) {i : V} {x : M} :
    x ∈ locFinset loc i ↔ ∃ ℓ : Fin σ, loc i ℓ = x := by
  classical
  simp [locFinset]

/-- When `0 < σ`, every `locFinset loc i` is nonempty. -/
theorem locFinset_nonempty {σ : ℕ} (hσ : 0 < σ) (loc : V → Fin σ → M) (i : V) :
    (locFinset loc i).Nonempty :=
  ⟨loc i ⟨0, hσ⟩, (mem_locFinset_iff loc).mpr ⟨⟨0, hσ⟩, rfl⟩⟩

/-- Any family of nonempty uncertainty finsets of cardinality at most `σ` can be surjectively
indexed by `Fin σ`. -/
theorem exists_loc_surj {σ : ℕ} (U : V → Finset M)
    (hU : ∀ i, (U i).Nonempty) (hcard : ∀ i, (U i).card ≤ σ) :
    ∃ loc : V → Fin σ → M, ∀ i, locFinset loc i = U i := by
  classical
  have hex : ∀ i : V, ∃ f : Fin σ → M, Finset.univ.image f = U i := by
    intro i
    let e := (U i).equivFin
    let x₀ : M := (hU i).choose
    have hx₀ : x₀ ∈ U i := (hU i).choose_spec
    refine ⟨fun ℓ ↦ if h : ℓ.1 < (U i).card then (e.symm ⟨ℓ.1, h⟩).1 else x₀, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, rfl⟩
      split_ifs with h
      · exact (e.symm ⟨ℓ.1, h⟩).2
      · exact hx₀
    · intro hx
      let k := e ⟨x, hx⟩
      have hk : k.1 < σ := lt_of_lt_of_le k.2 (hcard i)
      refine ⟨⟨k.1, hk⟩, ?_⟩
      simp [k, k.2]
  choose loc hloc using hex
  exact ⟨loc, fun i ↦ by
    ext x
    rw [mem_locFinset_iff, ← hloc i]
    simp⟩

/-- Sum of edge weights along a walk `w` under vertex placement `u : V → M`. -/
def walkEdgeCost (d : M → M → ℝ) (u : V → M) : ∀ {i j : V}, G.Walk i j → ℝ
  | _, _, .nil => 0
  | i, _, .cons (v := j) _ w => d (u i) (u j) + walkEdgeCost d u w

/-- `walkEdgeCost` on `nil` is `0`. -/
@[simp]
theorem walkEdgeCost_nil (d : M → M → ℝ) (u : V → M) (i : V) :
    walkEdgeCost d u (SimpleGraph.Walk.nil : G.Walk i i) = 0 := by
  rfl

/-- `walkEdgeCost` on `cons`. -/
@[simp]
theorem walkEdgeCost_cons (d : M → M → ℝ) (u : V → M) {i j t : V} (hadj : G.Adj i j)
    (w : G.Walk j t) :
    walkEdgeCost d u (SimpleGraph.Walk.cons hadj w) = d (u i) (u j) + walkEdgeCost d u w := by
  rfl

/-- `walkEdgeCost` depends only on `u` restricted to `w.support`. -/
theorem walkEdgeCost_congr_on_support (d : M → M → ℝ) {u₁ u₂ : V → M} {i t : V}
    (w : G.Walk i t) (h : ∀ v ∈ w.support, u₁ v = u₂ v) :
    walkEdgeCost d u₁ w = walkEdgeCost d u₂ w := by
  induction w with
  | nil => rfl
  | cons hadj w' ih =>
    rename_i a b c
    have ha : u₁ a = u₂ a := h a (by simp)
    have hb : u₁ b = u₂ b := h b (by simp)
    have hw' : ∀ v ∈ w'.support, u₁ v = u₂ v := fun v hv ↦ h v (by simp [hv])
    simp only [walkEdgeCost_cons, ha, hb, ih hw']

/-- `walkEdgeCost` equals the list sum of `sym2Weight d hsym u` over `w.edges`. -/
theorem walkEdgeCost_eq_list_sum (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x) (u : V → M)
    {i t : V} (w : G.Walk i t) :
    walkEdgeCost d u w = (w.edges.map (sym2Weight d hsym u)).sum := by
  induction w with
  | nil => simp
  | cons hadj w' ih =>
    simp [walkEdgeCost_cons, SimpleGraph.Walk.edges_cons, sym2Weight_mk, ih]

/-- For every simple path `P` (indeed every trail), `walkEdgeCost d u P` agrees with
`weightCost d hsym u P.toSubgraph.spanningCoe` from `Defs.lean`. -/
theorem walkEdgeCost_eq_weightCost_of_isPath [Fintype V] (d : M → M → ℝ)
    (hsym : ∀ x y, d x y = d y x) (u : V → M) {i t : V} {P : G.Walk i t} (hP : P.IsPath) :
    walkEdgeCost d u P = weightCost d hsym u P.toSubgraph.spanningCoe := by
  classical
  rw [walkEdgeCost_eq_list_sum d hsym u P, weightCost_eq_sum]
  have hnodup : P.edges.Nodup := P.edges_nodup_of_support_nodup hP.support_nodup
  rw [← List.sum_toFinset _ hnodup]
  congr 1
  ext e
  rw [List.mem_toFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.Subgraph.edgeSet_spanningCoe,
    SimpleGraph.Walk.mem_edges_toSubgraph]

/-- Maximum coordinate of a profile vector `p : Fin σ → ℝ` (`x_p = max_ℓ p_ℓ`, `main.tex:1003`). -/
noncomputable def profileMax {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℝ) : ℝ :=
  Finset.univ.sup' (finUnivNonempty hσ) p

/-- Every coordinate `p ℓ` is bounded above by `profileMax hσ p`. -/
theorem le_profileMax {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℝ) (ℓ : Fin σ) :
    p ℓ ≤ profileMax hσ p :=
  Finset.le_sup' p (Finset.mem_univ ℓ)

/-- `profileMax hσ p ≤ r` iff every coordinate is at most `r`. -/
theorem profileMax_le_iff {σ : ℕ} (hσ : 0 < σ) {p : Fin σ → ℝ} {r : ℝ} :
    profileMax hσ p ≤ r ↔ ∀ ℓ : Fin σ, p ℓ ≤ r := by
  unfold profileMax
  rw [Finset.sup'_le_iff]
  simp

/-- Attainment of `profileMax hσ p` at some index `ℓ : Fin σ`. -/
theorem exists_profileMax_attained {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℝ) :
    ∃ ℓ : Fin σ, p ℓ = profileMax hσ p := by
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_sup' (finUnivNonempty hσ) p
  exact ⟨ℓ, hℓ.symm⟩

/-- Pointwise monotonicity of `profileMax`. -/
theorem profileMax_mono {σ : ℕ} (hσ : 0 < σ) {p q : Fin σ → ℝ} (h : ∀ ℓ, p ℓ ≤ q ℓ) :
    profileMax hσ p ≤ profileMax hσ q :=
  (profileMax_le_iff hσ).mpr fun ℓ ↦ (h ℓ).trans (le_profileMax hσ q ℓ)

/-- Profile extension operator `p(i, κ, j, p')` (`main.tex:1010`):
`(profileExtend hσ d loc i j p') ℓ = max_{ℓ'} (d (loc i ℓ) (loc j ℓ') + p' ℓ')`. -/
noncomputable def profileExtend {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℝ) : Fin σ → ℝ :=
  fun ℓ ↦ Finset.univ.sup' (finUnivNonempty hσ) fun ℓ' ↦ d (loc i ℓ) (loc j ℓ') + p' ℓ'

/-- Characterization of `profileExtend` at coordinate `ℓ`. -/
theorem profileExtend_apply {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℝ) (ℓ : Fin σ) :
    profileExtend hσ d loc i j p' ℓ =
      Finset.univ.sup' (finUnivNonempty hσ) fun ℓ' ↦ d (loc i ℓ) (loc j ℓ') + p' ℓ' := by
  rfl

/-- Characterization of `profileExtend` in terms of `profileMax`. -/
theorem profileExtend_eq_profileMax {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℝ) (ℓ : Fin σ) :
    profileExtend hσ d loc i j p' ℓ =
      profileMax hσ (fun ℓ' ↦ d (loc i ℓ) (loc j ℓ') + p' ℓ') := by
  rfl

/-- Independent-visit walk profile `Pr̃(w) : Fin σ → ℝ`, defined recursively along the walk `w`.
For every simple path `P`, this coincides identically with the paper's profile `Pr(P)`. -/
noncomputable def walkProfile {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M) :
    ∀ {i t : V}, G.Walk i t → Fin σ → ℝ
  | _, _, .nil => fun _ ↦ 0
  | i, _, .cons (v := j) _ w => profileExtend hσ d loc i j (walkProfile hσ d loc w)

/-- `walkProfile` on `nil` is identically `0`. -/
@[simp]
theorem walkProfile_nil {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M) (t : V) :
    walkProfile hσ d loc (SimpleGraph.Walk.nil : G.Walk t t) = fun _ ↦ 0 := by
  rfl

/-- `walkProfile` on `cons` equals `profileExtend`. -/
@[simp]
theorem walkProfile_cons {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    {i j t : V} (hadj : G.Adj i j) (w : G.Walk j t) :
    walkProfile hσ d loc (SimpleGraph.Walk.cons hadj w) =
      profileExtend hσ d loc i j (walkProfile hσ d loc w) := by
  rfl

/-- Exact conditional worst-case cost `c^x(P) = max { c(u, P) | u ∈ ∏ U_v, u_i = x }`
(`main.tex:983`). -/
noncomputable def pathCondCost [Fintype V] (d : M → M → ℝ) (U : V → Finset M)
    {i t : V} (P : G.Walk i t) (x : M) : ℝ := by
  classical
  let S := (realizations U).filter (fun u ↦ u i = x)
  exact if h : S.Nonempty then S.sup' h (fun u ↦ walkEdgeCost d u P) else 0

/-- Exact simple-path profile `Pr(P) = (c^ℓ(P))_{ℓ : Fin σ}` (`main.tex:983`). -/
noncomputable def pathProfile [Fintype V] {σ : ℕ} (d : M → M → ℝ) (loc : V → Fin σ → M)
    {i t : V} (P : G.Walk i t) : Fin σ → ℝ :=
  fun ℓ ↦ pathCondCost d (locFinset loc) P (loc i ℓ)

/-- Every realization `u` with `u i = loc i ℓ` has walk cost at most `walkProfile hσ d loc w ℓ`. -/
theorem walkEdgeCost_le_walkProfile {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    {u : V → M} (hu : IsRealization (locFinset loc) u) {i t : V} (w : G.Walk i t)
    {ℓ : Fin σ} (hℓ : u i = loc i ℓ) :
    walkEdgeCost d u w ≤ walkProfile hσ d loc w ℓ := by
  induction w generalizing ℓ with
  | nil => simp
  | cons hadj w' ih =>
    rename_i a b c
    obtain ⟨ℓ', hℓ'⟩ := (mem_locFinset_iff loc).mp ((isRealization_iff _ _).mp hu b)
    have hstep := ih hℓ'.symm
    rw [walkEdgeCost_cons, hℓ, ← hℓ', walkProfile_cons, profileExtend_apply]
    exact (add_le_add le_rfl hstep).trans
      (Finset.le_sup' (f := fun k ↦ d (loc a ℓ) (loc b k) + walkProfile hσ d loc w' k)
        (Finset.mem_univ ℓ'))

/-- For any simple path `P : G.Walk i t` and any `ℓ : Fin σ`, `walkProfile hσ d loc P ℓ` is
attained by a realization `u ∈ ∏ locFinset loc v` with `u i = loc i ℓ`. -/
theorem exists_realization_walkEdgeCost_eq_walkProfile {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) {i t : V} {P : G.Walk i t} (hP : P.IsPath) (ℓ : Fin σ) :
    ∃ u : V → M, IsRealization (locFinset loc) u ∧ u i = loc i ℓ ∧
      walkEdgeCost d u P = walkProfile hσ d loc P ℓ := by
  classical
  induction P generalizing ℓ with
  | nil =>
    rename_i a
    refine ⟨fun v ↦ if v = a then loc a ℓ else loc v ⟨0, hσ⟩, ?_, by simp, by simp⟩
    exact (isRealization_iff _ _).mpr fun v ↦ by
      split_ifs with hv
      · subst hv; exact (mem_locFinset_iff loc).mpr ⟨ℓ, rfl⟩
      · exact (mem_locFinset_iff loc).mpr ⟨⟨0, hσ⟩, rfl⟩
  | cons hadj P' ih =>
    rename_i a b c
    have hcons := SimpleGraph.Walk.cons_isPath_iff hadj P' |>.mp hP
    have hP' : P'.IsPath := hcons.1
    have ha_notMem : a ∉ P'.support := hcons.2
    obtain ⟨ℓ', _, hℓ'_eq⟩ := Finset.exists_mem_eq_sup' (finUnivNonempty hσ)
      (fun k : Fin σ ↦ d (loc a ℓ) (loc b k) + walkProfile hσ d loc P' k)
    obtain ⟨u', hu', hu'b, hcost'⟩ := ih hP' ℓ'
    let u : V → M := Function.update u' a (loc a ℓ)
    have hu : IsRealization (locFinset loc) u := (isRealization_iff _ _).mpr fun v ↦ by
      by_cases hv : v = a
      · subst hv
        simp only [u, Function.update_self]
        exact (mem_locFinset_iff loc).mpr ⟨ℓ, rfl⟩
      · simp only [u, Function.update_of_ne hv]
        exact (isRealization_iff _ _).mp hu' v
    have hua : u a = loc a ℓ := by simp [u]
    have hub : u b = loc b ℓ' := by
      have hba : b ≠ a := hadj.ne.symm
      simp [u, Function.update_of_ne hba, hu'b]
    have hcongr : walkEdgeCost d u P' = walkEdgeCost d u' P' :=
      walkEdgeCost_congr_on_support d P' fun v hv ↦ by
        have hva : v ≠ a := fun h ↦ ha_notMem (h ▸ hv)
        simp [u, Function.update_of_ne hva]
    refine ⟨u, hu, hua, ?_⟩
    rw [walkEdgeCost_cons, hua, hub, hcongr, hcost', walkProfile_cons, profileExtend_apply,
      ← hℓ'_eq]

/-- For every simple path `P`, the recursive `walkProfile` equals the exact `pathProfile` `Pr(P)`
of `main.tex:983`. -/
theorem walkProfile_eq_pathProfile_of_isPath [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) {i t : V} {P : G.Walk i t} (hP : P.IsPath) :
    walkProfile hσ d loc P = pathProfile d loc P := by
  classical
  funext ℓ
  obtain ⟨u₀, hu₀, hu₀i, hcost₀⟩ := exists_realization_walkEdgeCost_eq_walkProfile hσ d loc hP ℓ
  let S := (realizations (locFinset loc)).filter (fun u ↦ u i = loc i ℓ)
  have hu₀S : u₀ ∈ S :=
    Finset.mem_filter.mpr ⟨(mem_realizations_iff _ _).mpr hu₀, hu₀i⟩
  have hSne : S.Nonempty := ⟨u₀, hu₀S⟩
  simp only [pathProfile, pathCondCost]
  rw [dite_eq_left hSne]
  apply le_antisymm
  · rw [← hcost₀]
    exact Finset.le_sup' (fun u ↦ walkEdgeCost d u P) hu₀S
  · rw [Finset.sup'_le_iff]
    intro u hu
    obtain ⟨hu_real, hui⟩ := Finset.mem_filter.mp hu
    exact walkEdgeCost_le_walkProfile hσ d loc ((mem_realizations_iff _ _).mp hu_real) P hui

/-- For every simple path `P`, `profileMax hσ (walkProfile hσ d loc P)` equals the robust cost
`weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe` (`main.tex:986`). -/
theorem profileMax_walkProfile_eq_weightRobustCost_of_isPath [Fintype V] {σ : ℕ} (hσ : 0 < σ)
    (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x) (loc : V → Fin σ → M) {i t : V}
    {P : G.Walk i t} (hP : P.IsPath) :
    profileMax hσ (walkProfile hσ d loc P) =
      weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe := by
  apply le_antisymm
  · rw [profileMax_le_iff]
    intro ℓ
    obtain ⟨u, hu, _, hcost⟩ := exists_realization_walkEdgeCost_eq_walkProfile hσ d loc hP ℓ
    rw [← hcost, walkEdgeCost_eq_weightCost_of_isPath d hsym u hP]
    exact weightCost_le_weightRobustCost hsym hu P.toSubgraph.spanningCoe
  · rw [weightRobustCost_le_iff hsym (locFinset_nonempty hσ loc)]
    intro u hu
    obtain ⟨ℓ, hℓ⟩ := (mem_locFinset_iff loc).mp ((isRealization_iff _ _).mp hu i)
    rw [← walkEdgeCost_eq_weightCost_of_isPath d hsym u hP]
    exact (walkEdgeCost_le_walkProfile hσ d loc hu P hℓ.symm).trans
      (le_profileMax hσ (walkProfile hσ d loc P) ℓ)

/-- Appending a non-negative prefix cannot decrease `walkProfile`: for every suffix `w₂` of
`w₁.append w₂` and every `ℓ₂`, there is some start index `ℓ₁` with
`walkProfile w₂ ℓ₂ ≤ walkProfile (w₁.append w₂) ℓ₁`. -/
theorem exists_walkProfile_le_append {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (loc : V → Fin σ → M) {a b c : V}
    (w₁ : G.Walk a b) (w₂ : G.Walk b c) (ℓ₂ : Fin σ) :
    ∃ ℓ₁ : Fin σ, walkProfile hσ d loc w₂ ℓ₂ ≤ walkProfile hσ d loc (w₁.append w₂) ℓ₁ := by
  induction w₁ with
  | nil => exact ⟨ℓ₂, le_rfl⟩
  | cons hadj w₁' ih =>
    rename_i x y z
    obtain ⟨ℓy, hℓy⟩ := ih w₂
    refine ⟨⟨0, hσ⟩, ?_⟩
    rw [SimpleGraph.Walk.cons_append, walkProfile_cons, profileExtend_apply]
    have h1 : walkProfile hσ d loc (w₁'.append w₂) ℓy ≤
        d (loc x ⟨0, hσ⟩) (loc y ℓy) + walkProfile hσ d loc (w₁'.append w₂) ℓy :=
      le_add_of_nonneg_left (hd_nonneg _ _)
    exact (hℓy.trans h1).trans
      (Finset.le_sup' (f := fun k ↦ d (loc x ⟨0, hσ⟩) (loc y k) +
          walkProfile hσ d loc (w₁'.append w₂) k) (Finset.mem_univ ℓy))

/-- Suffix monotonicity of `profileMax ∘ walkProfile`: under non-negative weights, any suffix `w₂`
of `w₁.append w₂` has maximum walk-profile cost at most that of `w₁.append w₂`. -/
theorem profileMax_walkProfile_suffix_le {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (loc : V → Fin σ → M) {a b c : V}
    (w₁ : G.Walk a b) (w₂ : G.Walk b c) :
    profileMax hσ (walkProfile hσ d loc w₂) ≤
      profileMax hσ (walkProfile hσ d loc (w₁.append w₂)) := by
  rw [profileMax_le_iff]
  intro ℓ₂
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_walkProfile_le_append hσ hd_nonneg loc w₁ w₂ ℓ₂
  exact hℓ₁.trans (le_profileMax hσ _ ℓ₁)

/-- Key cycle-bypassing monotonicity lemma: under any non-negative weight function `d` (without
requiring the triangle inequality), `SimpleGraph.Walk.bypass` never increases `walkProfile` at any
coordinate `ℓ`. -/
theorem walkProfile_bypass_le [DecidableEq V] {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (loc : V → Fin σ → M) {i t : V}
    (w : G.Walk i t) (ℓ : Fin σ) :
    walkProfile hσ d loc w.bypass ℓ ≤ walkProfile hσ d loc w ℓ := by
  induction w generalizing ℓ with
  | nil => simp [SimpleGraph.Walk.bypass]
  | cons hadj p ih =>
    rename_i a b c
    rw [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have htake := p.bypass.take_spec hs
      obtain ⟨ℓb, hℓb⟩ := exists_walkProfile_le_append hσ hd_nonneg loc
        (p.bypass.takeUntil a hs) (p.bypass.dropUntil a hs) ℓ
      rw [htake] at hℓb
      have h1 : walkProfile hσ d loc (p.bypass.dropUntil a hs) ℓ ≤
          walkProfile hσ d loc p ℓb := hℓb.trans (ih ℓb)
      have h2 : walkProfile hσ d loc p ℓb ≤
          d (loc a ℓ) (loc b ℓb) + walkProfile hσ d loc p ℓb :=
        le_add_of_nonneg_left (hd_nonneg _ _)
      rw [walkProfile_cons, profileExtend_apply]
      exact (h1.trans h2).trans
        (Finset.le_sup' (f := fun k ↦ d (loc a ℓ) (loc b k) + walkProfile hσ d loc p k)
          (Finset.mem_univ ℓb))
    · rw [walkProfile_cons, walkProfile_cons, profileExtend_apply, profileExtend_apply,
        Finset.sup'_le_iff]
      intro ℓ' _
      exact (add_le_add le_rfl (ih ℓ')).trans
        (Finset.le_sup' (f := fun k ↦ d (loc a ℓ) (loc b k) + walkProfile hσ d loc p k)
          (Finset.mem_univ ℓ'))

/-- Consequently, bypassing cycles in any walk `w` yields a simple path whose robust cost is at
most `profileMax hσ (walkProfile hσ d loc w)`. -/
theorem weightRobustCost_bypass_le [Fintype V] [DecidableEq V] {σ : ℕ} (hσ : 0 < σ)
    {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (loc : V → Fin σ → M) {i t : V} (w : G.Walk i t) :
    weightRobustCost d hsym (locFinset loc) w.bypass.toSubgraph.spanningCoe ≤
      profileMax hσ (walkProfile hσ d loc w) := by
  rw [← profileMax_walkProfile_eq_weightRobustCost_of_isPath hσ d hsym loc w.bypass_isPath]
  exact profileMax_mono hσ (walkProfile_bypass_le hσ hd_nonneg loc w)

end WalkProfiles

/-! ### Counterexample to the Literal Simple-Path DP Recursion (`eq:recursion`) -/

section LiteralRecursionDisproof

variable {V M : Type*}

/-- Set of exact simple-path profiles `P^{(i, κ)} = {Pr(P) | P ∈ G^{i → t}_≤ κ}` (`main.tex:984`).
-/
def simplePathProfiles [Fintype V] {σ : ℕ} (d : M → M → ℝ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t : V) (κ : ℕ) (i : V) : Set (Fin σ → ℝ) :=
  {p | ∃ P : G.Walk i t, P.IsPath ∧ P.length ≤ κ ∧ pathProfile d loc P = p}

/-- The DP profile set produced by the walk-profile recursion (`dpWalkTable`), starting from
`{0}` at `(t, 0)` and applying `profileExtend` across neighbors `j ∈ N(i)`. -/
noncomputable def dpWalkTable [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) : ℕ → V → Finset (Fin σ → ℝ)
  | 0, i => by
    classical
    exact if i = t then {fun _ ↦ 0} else ∅
  | κ + 1, i => by
    classical
    exact dpWalkTable hσ d loc G t κ i ∪
      (Finset.univ.filter (G.Adj i)).biUnion fun j ↦
        (dpWalkTable hσ d loc G t κ j).image (profileExtend hσ d loc i j)

/-- Exact characterization of `dpWalkTable` at step `0`. -/
theorem mem_dpWalkTable_zero_iff [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t i : V) (p : Fin σ → ℝ) :
    p ∈ dpWalkTable hσ d loc G t 0 i ↔ i = t ∧ p = fun _ ↦ 0 := by
  classical
  simp only [dpWalkTable]
  split_ifs with hit
  · simp [hit]
  · simp [hit]

/-- Exact characterization of `dpWalkTable` at step `κ + 1`. -/
theorem mem_dpWalkTable_succ_iff [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (κ : ℕ) (i : V) (p : Fin σ → ℝ) :
    p ∈ dpWalkTable hσ d loc G t (κ + 1) i ↔
      p ∈ dpWalkTable hσ d loc G t κ i ∨
        ∃ j, G.Adj i j ∧ ∃ p' ∈ dpWalkTable hσ d loc G t κ j,
          profileExtend hσ d loc i j p' = p := by
  classical
  simp [dpWalkTable]

/-- Exact characterization of `dpWalkTable`: a profile lies in `dpWalkTable ... κ i` iff it is
`walkProfile` of some `i → t` walk of length at most `κ`. -/
theorem mem_dpWalkTable_iff [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (κ : ℕ) (i : V) (p : Fin σ → ℝ) :
    p ∈ dpWalkTable hσ d loc G t κ i ↔
      ∃ w : G.Walk i t, w.length ≤ κ ∧ walkProfile hσ d loc w = p := by
  classical
  induction κ generalizing i p with
  | zero =>
    simp only [dpWalkTable]
    constructor
    · intro hp
      split_ifs at hp with hit
      · subst hit
        rw [Finset.mem_singleton] at hp
        exact ⟨.nil, le_rfl, hp.symm⟩
      · simp at hp
    · rintro ⟨w, hlen, rfl⟩
      cases w with
      | nil => simp
      | cons _ _ => simp at hlen
  | succ κ ih =>
    simp only [dpWalkTable, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (hp | ⟨j, hadj, p', hp', rfl⟩)
      · obtain ⟨w, hlen, rfl⟩ := (ih i p).mp hp
        exact ⟨w, Nat.le_succ_of_le hlen, rfl⟩
      · obtain ⟨w', hlen, rfl⟩ := (ih j p').mp hp'
        exact ⟨.cons hadj w', Nat.succ_le_succ hlen, rfl⟩
    · rintro ⟨w, hlen, rfl⟩
      by_cases hle : w.length ≤ κ
      · exact Or.inl ((ih i _).mpr ⟨w, hle, rfl⟩)
      · cases w with
        | nil => simp at hle
        | cons hadj w' =>
          rename_i j
          refine Or.inr ⟨j, hadj, walkProfile hσ d loc w', ?_, rfl⟩
          exact (ih j _).mpr ⟨w', by simp at hlen; omega, rfl⟩

/-- **Disproof of the literal simple-path recursion equality (`eq:recursion`,
`main.tex:1010-1015`)**: even after correcting the base-vertex typo `s ↔ t` and including `≤ κ`
paths, iterating the recursion `p(i, κ, j, p')` on a 4-vertex graph with a single edge `(0, 1)`
produces the non-simple walk profile `(3)` at `(s = 0, κ = 3 = n - 1)`, which does not lie in the
simple-path profile set `P^{(0, 3)}` (whose only element is `(1)`). -/
theorem not_simple_path_dp_recursion_literal :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s((0 : Fin 4), (1 : Fin 4))}
    let loc : Fin 4 → Fin 1 → ℝ := fun v _ ↦ if v = 1 then (1 : ℝ) else 0
    (fun _ : Fin 1 ↦ (3 : ℝ)) ∈ dpWalkTable (by omega : 0 < 1) dist loc G 1 3 0 ∧
      (fun _ : Fin 1 ↦ (3 : ℝ)) ∉ simplePathProfiles dist loc G 1 3 0 := by
  intro G loc
  have h01 : G.Adj 0 1 := by
    simp [G, SimpleGraph.fromEdgeSet_adj]
  have h10 : G.Adj 1 0 := h01.symm
  constructor
  · rw [mem_dpWalkTable_iff]
    refine ⟨SimpleGraph.Walk.cons h01 (.cons h10 (.cons h01 .nil)), by simp, ?_⟩
    funext ℓ
    fin_cases ℓ
    simp only [walkProfile_cons, walkProfile_nil, profileExtend_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton, add_zero, loc,
      show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte, Real.dist_eq]
    norm_num
  · rintro ⟨P, hP, _hlen, hprof⟩
    have hP_eq : P = SimpleGraph.Walk.cons h01 .nil := by
      cases P with
      | @cons _ v₁ _ hadj₁ Q =>
        have hv₁ : v₁ = 1 := by
          have hmem : s((0 : Fin 4), v₁) = s(0, 1) := by
            simpa [G, SimpleGraph.fromEdgeSet_adj] using hadj₁.1
          rcases Sym2.eq_iff.mp hmem with ⟨_, rfl⟩ | ⟨h01', _⟩
          · rfl
          · exact absurd h01' (by decide)
        subst hv₁
        cases Q with
        | nil => rfl
        | @cons _ v₂ _ hadj₂ R =>
          have hv₂ : v₂ = 0 := by
            have hmem : s((1 : Fin 4), v₂) = s(0, 1) := by
              simpa [G, SimpleGraph.fromEdgeSet_adj] using hadj₂.1
            rcases Sym2.eq_iff.mp hmem with ⟨h10', _⟩ | ⟨_, rfl⟩
            · exact absurd h10' (by decide)
            · rfl
          subst hv₂
          have h0_mem : (0 : Fin 4) ∈ (SimpleGraph.Walk.cons hadj₂ R).support := by simp
          exact absurd h0_mem (SimpleGraph.Walk.cons_isPath_iff hadj₁ _ |>.mp hP).2
    have h1 : walkProfile (by omega : 0 < 1) dist loc P = pathProfile dist loc P :=
      walkProfile_eq_pathProfile_of_isPath (by omega) dist loc hP
    have hval : walkProfile (by omega : 0 < 1) dist loc P 0 = 3 := by
      rw [h1, hprof]
    rw [hP_eq] at hval
    simp only [walkProfile_cons, walkProfile_nil, profileExtend_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton, add_zero, loc,
      show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte, Real.dist_eq] at hval
    norm_num at hval

end LiteralRecursionDisproof

/-! ### Profile Counts, Value Sets, and Structural Bounds (`Val(I)`, `n_val`, `n_P`) -/

section ProfileBounds

variable {V M : Type*}

/-- Universe of all walk profiles generated across `i ∈ V` and `0 ≤ κ ≤ n - 1` (`main.tex:988`).
-/
noncomputable def dpAllProfiles [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) : Finset (Fin σ → ℝ) := by
  classical
  exact Finset.univ.biUnion fun i : V ↦
    (Finset.range (Fintype.card V)).biUnion fun κ ↦ dpWalkTable hσ d loc G t κ i

/-- Total number of distinct DP profiles `n_P = |⋃_{i, κ} P^{(i, κ)}|` (`main.tex:988`). -/
noncomputable def dpProfileCount [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) : ℕ :=
  (dpAllProfiles hσ d loc G t).card

/-- Set of all coordinate values `Val(I)` occurring in DP profiles (`main.tex:988`). -/
noncomputable def dpValSet [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) : Finset ℝ := by
  classical
  exact (dpAllProfiles hσ d loc G t).biUnion fun p ↦ Finset.univ.image p

/-- Number of distinct coordinate values `n_val = |Val(I)|` (`main.tex:988`). -/
noncomputable def dpValCount [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) : ℕ :=
  (dpValSet hσ d loc G t).card

/-- Every table `dpWalkTable ... κ i` for `κ < n` is a subset of `dpAllProfiles`. -/
theorem dpWalkTable_subset_dpAllProfiles [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) {κ : ℕ} (hκ : κ < Fintype.card V)
    (i : V) :
    dpWalkTable hσ d loc G t κ i ⊆ dpAllProfiles hσ d loc G t := by
  classical
  intro p hp
  simp only [dpAllProfiles, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_range, true_and]
  exact ⟨i, κ, hκ, hp⟩

/-- Every table `dpWalkTable ... κ i` (`κ < n`) has cardinality at most `dpProfileCount`. -/
theorem card_dpWalkTable_le_dpProfileCount [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) {κ : ℕ} (hκ : κ < Fintype.card V)
    (i : V) :
    (dpWalkTable hσ d loc G t κ i).card ≤ dpProfileCount hσ d loc G t :=
  Finset.card_le_card (dpWalkTable_subset_dpAllProfiles hσ d loc G t hκ i)

/-- Because `(0)` lies in `dpWalkTable ... 0 t`, `1 ≤ dpProfileCount`. -/
theorem one_le_dpProfileCount [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) :
    1 ≤ dpProfileCount hσ d loc G t := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have hmem : (fun _ : Fin σ ↦ (0 : ℝ)) ∈ dpAllProfiles hσ d loc G t := by
    refine dpWalkTable_subset_dpAllProfiles hσ d loc G t hpos t ?_
    exact (mem_dpWalkTable_iff hσ d loc G t 0 t _).mpr ⟨.nil, le_rfl, rfl⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- Fundamental bound `n_P ≤ (n_val)^σ` (`main.tex:1042`). -/
theorem dpProfileCount_le_dpValCount_pow [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) :
    dpProfileCount hσ d loc G t ≤ (dpValCount hσ d loc G t) ^ σ := by
  classical
  let vals := dpValSet hσ d loc G t
  have hsub : dpAllProfiles hσ d loc G t ⊆
      (Finset.univ : Finset (Fin σ → vals)).image (fun f ℓ ↦ (f ℓ).1) := by
    intro p hp
    have hmem : ∀ ℓ : Fin σ, p ℓ ∈ vals := fun ℓ ↦ by
      simp only [vals, dpValSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨p, hp, ℓ, rfl⟩
    refine Finset.mem_image.mpr ⟨fun ℓ ↦ ⟨p ℓ, hmem ℓ⟩, Finset.mem_univ _, rfl⟩
  calc dpProfileCount hσ d loc G t
      ≤ ((Finset.univ : Finset (Fin σ → vals)).image (fun f ℓ ↦ (f ℓ).1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin σ → vals)).card := Finset.card_image_le
    _ = (dpValCount hσ d loc G t) ^ σ := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        rfl

/-- Every coordinate `walkProfile hσ d loc w ℓ` is a sum of `w.length` pairwise weights `d x y`. -/
theorem exists_walkProfile_eq_edgeList_sum {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (hsym : ∀ x y, d x y = d y x) (loc : V → Fin σ → M) {G : SimpleGraph V} {i t : V}
    (w : G.Walk i t) (ℓ : Fin σ) :
    ∃ L : List (Sym2 M), L.length = w.length ∧
      walkProfile hσ d loc w ℓ = (L.map (Sym2.lift ⟨d, hsym⟩)).sum := by
  induction w generalizing ℓ with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons hadj w' ih =>
    rename_i a b c
    obtain ⟨ℓ', _, hℓ'⟩ := Finset.exists_mem_eq_sup' (finUnivNonempty hσ)
      (fun k : Fin σ ↦ d (loc a ℓ) (loc b k) + walkProfile hσ d loc w' k)
    obtain ⟨L', hlen', hsum'⟩ := ih ℓ'
    refine ⟨s(loc a ℓ, loc b ℓ') :: L', by simp [hlen'], ?_⟩
    rw [walkProfile_cons, profileExtend_apply, hℓ', List.map_cons, List.sum_cons, Sym2.lift_mk,
      hsum']

/-- Number of unordered off-diagonal pairs in a finite type `M` equals `|M| * (|M| - 1) / 2`. -/
private theorem card_offDiag_sym2 [Fintype M] [DecidableEq M] :
    (Finset.univ.filter (fun e : Sym2 M ↦ ¬ e.IsDiag)).card =
      Fintype.card M * (Fintype.card M - 1) / 2 := by
  classical
  let offPairs : Finset (M × M) := Finset.univ.filter (fun p : M × M ↦ p.1 ≠ p.2)
  let offSym2 : Finset (Sym2 M) := Finset.univ.filter (fun e : Sym2 M ↦ ¬ e.IsDiag)
  have hcard_pairs : offPairs.card = Fintype.card M * (Fintype.card M - 1) := by
    have hdisj : Disjoint offPairs (Finset.univ.image (fun x : M ↦ (x, x))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp2
      exact (Finset.mem_filter.mp hp1).2 rfl
    have hunion : offPairs ∪ Finset.univ.image (fun x : M ↦ (x, x)) = Finset.univ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, exists_eq_right, offPairs, iff_true]
      exact (ne_or_eq a b).imp_right Eq.symm
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_prod,
      Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ] at htot
    have hmul : Fintype.card M * (Fintype.card M - 1) + Fintype.card M =
        Fintype.card M * Fintype.card M := by
      cases hc : Fintype.card M with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hdouble : offPairs.card = 2 * offSym2.card := by
    have hmaps : ∀ p ∈ offPairs, s(p.1, p.2) ∈ offSym2 := fun p hp ↦ by
      simp only [offSym2, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact (Finset.mem_filter.mp hp).2
    have hfib : ∀ e ∈ offSym2, (offPairs.filter (fun p ↦ s(p.1, p.2) = e)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by
          simpa [offSym2, Sym2.mk_isDiag_iff] using (Finset.mem_filter.mp he).2
        have hset : offPairs.filter (fun p ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, offPairs, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair]
        intro hEq
        exact hxy (Prod.mk.inj hEq).1
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  change offSym2.card = Fintype.card M * (Fintype.card M - 1) / 2
  omega

/-- Small-metric value-count bound (`main.tex:1047`): if `M` is finite and `d x x = 0`, then
`n_val ≤ n ^ (|M| * (|M| - 1) / 2)`. -/
theorem dpValCount_le_small_metric [Fintype V] [Fintype M] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (hsym : ∀ x y, d x y = d y x) (hself : ∀ x, d x x = 0) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t : V) :
    dpValCount hσ d loc G t ≤ (Fintype.card V) ^ (Fintype.card M * (Fintype.card M - 1) / 2) := by
  classical
  let offSym2 : Finset (Sym2 M) := Finset.univ.filter (fun e : Sym2 M ↦ ¬ e.IsDiag)
  let evalMult : (offSym2 → Fin (Fintype.card V)) → ℝ :=
    fun m ↦ ∑ e : offSym2, ((m e : ℕ) : ℝ) * Sym2.lift ⟨d, hsym⟩ e.1
  have hsub : dpValSet hσ d loc G t ⊆ Finset.univ.image evalMult := by
    intro v hv
    simp only [dpValSet, dpAllProfiles, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_range,
      Finset.mem_image, true_and] at hv
    obtain ⟨p, ⟨i, κ, hκ, hp⟩, ℓ, rfl⟩ := hv
    obtain ⟨w, hlen, rfl⟩ := (mem_dpWalkTable_iff hσ d loc G t κ i p).mp hp
    obtain ⟨L, hLlen, hLsum⟩ := exists_walkProfile_eq_edgeList_sum hσ d hsym loc w ℓ
    have hlt_n : L.length < Fintype.card V := by omega
    let m : offSym2 → Fin (Fintype.card V) :=
      fun e ↦ ⟨L.count e.1, lt_of_le_of_lt List.count_le_length hlt_n⟩
    refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩
    rw [hLsum]
    dsimp only [evalMult, m]
    clear m hLsum hlt_n hlen hκ hp hLlen
    induction L with
    | nil => simp
    | cons e rest ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      by_cases hdiag : e.IsDiag
      · induction e using Sym2.ind with
        | _ x y =>
          have hxy : x = y := Sym2.mk_isDiag_iff.mp hdiag
          subst hxy
          have hzero : Sym2.lift ⟨d, hsym⟩ s(x, x) = 0 := hself x
          rw [hzero, zero_add]
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          have hne : e'.1 ≠ s(x, x) := by
            intro hEq
            have := (Finset.mem_filter.mp e'.2).2
            rw [hEq] at this
            exact this (Sym2.mk_isDiag_iff.mpr rfl)
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]
      · have he : e ∈ offSym2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag⟩
        have hsplit :
            ∀ f : offSym2 → ℝ,
              ∑ e' : offSym2, f e' =
                f ⟨e, he⟩ + ∑ e' ∈ (Finset.univ : Finset offSym2).erase ⟨e, he⟩, f e' := fun f ↦
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨e, he⟩)).symm
        rw [hsplit (fun e' ↦ ((List.count e'.1 (e :: rest) : ℕ) : ℝ) * Sym2.lift ⟨d, hsym⟩ e'.1),
          hsplit (fun e' ↦ ((List.count e'.1 rest : ℕ) : ℝ) * Sym2.lift ⟨d, hsym⟩ e'.1)]
        have hrest_eq :
            ∑ e' ∈ (Finset.univ : Finset offSym2).erase ⟨e, he⟩,
                ((List.count e'.1 (e :: rest) : ℕ) : ℝ) * Sym2.lift ⟨d, hsym⟩ e'.1 =
              ∑ e' ∈ (Finset.univ : Finset offSym2).erase ⟨e, he⟩,
                ((List.count e'.1 rest : ℕ) : ℝ) * Sym2.lift ⟨d, hsym⟩ e'.1 := by
          refine Finset.sum_congr rfl fun e' he' ↦ ?_
          have hne : e'.1 ≠ e := fun hEq ↦ (Finset.mem_erase.mp he').1 (Subtype.ext hEq)
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]
        rw [hrest_eq, List.count_cons_self]
        push_cast
        ring
  calc dpValCount hσ d loc G t
      ≤ (Finset.univ.image evalMult).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (offSym2 → Fin (Fintype.card V))).card := Finset.card_image_le
    _ = (Fintype.card V) ^ offSym2.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ = (Fintype.card V) ^ (Fintype.card M * (Fintype.card M - 1) / 2) := by
        rw [card_offDiag_sym2]

/-- Integer-weight value-count bound (`main.tex:1047`): if every pairwise weight `d x y` is a
natural number at most `D` (`1 ≤ D`), then `n_val ≤ n * D`. -/
theorem dpValCount_le_integer_weights [Fintype V] {σ D : ℕ} (hσ : 0 < σ) (hD : 1 ≤ D)
    (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x)
    (hint : ∀ x y, ∃ k : ℕ, k ≤ D ∧ d x y = (k : ℝ))
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) :
    dpValCount hσ d loc G t ≤ Fintype.card V * D := by
  classical
  have hsub : dpValSet hσ d loc G t ⊆
      (Finset.range (Fintype.card V * D)).image (fun k : ℕ ↦ (k : ℝ)) := by
    intro v hv
    simp only [dpValSet, dpAllProfiles, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_range,
      Finset.mem_image, true_and] at hv
    obtain ⟨p, ⟨i, κ, hκ, hp⟩, ℓ, rfl⟩ := hv
    obtain ⟨w, hlen, rfl⟩ := (mem_dpWalkTable_iff hσ d loc G t κ i p).mp hp
    obtain ⟨L, hLlen, hLsum⟩ := exists_walkProfile_eq_edgeList_sum hσ d hsym loc w ℓ
    have hsum_nat : ∃ K : ℕ, K ≤ L.length * D ∧ (L.map (Sym2.lift ⟨d, hsym⟩)).sum = (K : ℝ) := by
      clear hLsum hLlen hlen hκ hp
      induction L with
      | nil => exact ⟨0, by simp, by simp⟩
      | cons e rest ih =>
        obtain ⟨K', hK'le, hK'eq⟩ := ih
        have he_nat : ∃ k : ℕ, k ≤ D ∧ Sym2.lift ⟨d, hsym⟩ e = (k : ℝ) := by
          induction e using Sym2.ind with
          | _ x y => simpa [Sym2.lift_mk] using hint x y
        obtain ⟨k, hkle, hkeq⟩ := he_nat
        refine ⟨k + K', ?_, ?_⟩
        · simp only [List.length_cons, Nat.add_mul, one_mul]; omega
        · rw [List.map_cons, List.sum_cons, hkeq, hK'eq]; push_cast; rfl
    obtain ⟨K, hKle, hKeq⟩ := hsum_nat
    have hKlt : K < Fintype.card V * D := by
      have h1 : L.length + 1 ≤ Fintype.card V := by omega
      have h2 : L.length * D + D ≤ Fintype.card V * D := by
        simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right D h1
      omega
    refine Finset.mem_image.mpr ⟨K, Finset.mem_range.mpr hKlt, ?_⟩
    rw [hLsum, hKeq]
  calc dpValCount hσ d loc G t
      ≤ ((Finset.range (Fintype.card V * D)).image (fun k : ℕ ↦ (k : ℝ))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (Fintype.card V * D)).card := Finset.card_image_le
    _ = Fintype.card V * D := Finset.card_range _

end ProfileBounds

end Papers.arxiv_2206_08187
