module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Precedence DAGs, Longest Paths, and Kahn Priority Topological Sorting

Graph-theoretic foundations for resource-constrained project scheduling with precedence constraints
(`main_arXiv.tex`, `arXiv:2209.02029`, Sections 2.1, 3, 4, and
5.1). Throughout, a precedence digraph `D : Digraph J` follows the paper's arc convention:
`D.Adj j k` means job `k ∈ P_j`, i.e., job `k` must finish before job `j` starts.

1. **Transitive closure and transitive reduction (Section 2.1)**:
   `transClosure` (`\hat{P}`), `transReduction` (`\breve{P}`), preservation of acyclicity, equality
   of transitive closures on finite acyclic digraphs, minimality, and uniqueness among digraphs
   with minimal arc sets preserving reachability.
2. **Longest weighted path $\Delta_{ji}$ (Section 3)**:
   `walkDuration` with arc length $w_{jk} := p_j$ (sum of processing times at arc tails), upper
   bounds via path simplicity on finite DAGs, and `longestPathDuration` with attaining walks,
   superadditivity, and Bellman optimality.
3. **Topological ordering and Kahn priority sort (Sections 4 & 5.1)**:
   `IsTopologicalOrder`, `exists_isTopologicalOrder`, `kahnPrioritySort` iteratively choosing a
   ready vertex minimizing a linear priority key, and `profitPriorityKey` (`(cI j, -f j)`).

## Main declarations

- `Papers.arxiv_2209_02029.transClosure`, `Papers.arxiv_2209_02029.transReduction`,
  `Papers.arxiv_2209_02029.transGen_transClosure_iff`,
  `Papers.arxiv_2209_02029.isAcyclic_transClosure_iff`,
  `Papers.arxiv_2209_02029.transGen_transReduction_iff`,
  `Papers.arxiv_2209_02029.transReduction_le_of_transGen_iff`,
  `Papers.arxiv_2209_02029.transReduction_unique_of_isAcyclic`.
- `Papers.arxiv_2209_02029.walkDuration`, `Papers.arxiv_2209_02029.longestPathDuration`,
  `Papers.arxiv_2209_02029.exists_arrowWalk_longestPathDuration`,
  `Papers.arxiv_2209_02029.longestPathDuration_add_le`,
  `Papers.arxiv_2209_02029.exists_adj_longestPathDuration_eq_add`.
- `Papers.arxiv_2209_02029.IsTopologicalOrder`,
  `Papers.arxiv_2209_02029.exists_isTopologicalOrder`,
  `Papers.arxiv_2209_02029.exists_min_ready_of_isAcyclic`,
  `Papers.arxiv_2209_02029.kahnPrioritySort`,
  `Papers.arxiv_2209_02029.isTopologicalOrder_kahnPrioritySort`,
  `Papers.arxiv_2209_02029.kahnPrioritySort_min_ready`,
  `Papers.arxiv_2209_02029.profitPriorityKey`,
  `Papers.arxiv_2209_02029.isTopologicalOrder_profitPriority`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`):
  - Section 2.1 (line 128): `transClosure`, `transReduction`, `transGen_transReduction_iff`,
    `transReduction_le_of_transGen_iff`, `transReduction_unique_of_isAcyclic`.
  - Section 3 (line 203, $\Delta_{ji}$): `walkDuration`, `longestPathDuration`,
    `longestPathDuration_add_le`, `exists_adj_longestPathDuration_eq_add`.
  - Section 4 & Algorithm 1 (lines 278, 286): `IsTopologicalOrder`, `exists_isTopologicalOrder`.
  - Section 5.1 (line 391): `kahnPrioritySort`, `isTopologicalOrder_kahnPrioritySort`,
    `kahnPrioritySort_min_ready`, `profitPriorityKey`, `isTopologicalOrder_profitPriority`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Relation

/-! ### 1. Transitive Closure and Transitive Reduction (Section 2.1) -/

section TransitiveClosureReduction
variable {J : Type*}

/-- The transitive closure `\hat{P}` of a precedence digraph `D`: `(j, k)` is an arc whenever
`k` is reachable from `j` in one or more directed steps along `D`. -/
def transClosure (D : Digraph J) : Digraph J where
  Adj j k := TransGen D.Adj j k

/-- Definitional unfolding of `transClosure`. -/
lemma transClosure_def (D : Digraph J) :
    transClosure D = ⟨fun j k ↦ TransGen D.Adj j k⟩ := rfl

/-- Adjacency characterization for `transClosure`. -/
@[simp, grind =] theorem transClosure_adj (D : Digraph J) (j k : J) :
    (transClosure D).Adj j k ↔ TransGen D.Adj j k := .rfl

/-- Every arc of `D` is an arc of `transClosure D`. -/
theorem le_transClosure (D : Digraph J) : D ≤ transClosure D :=
  fun _ _ h ↦ TransGen.single h

/-- Positive-length reachability in `transClosure D` agrees with positive-length reachability in
`D`. -/
@[simp] theorem transGen_transClosure_iff (D : Digraph J) {j k : J} :
    TransGen (transClosure D).Adj j k ↔ TransGen D.Adj j k := by
  refine ⟨fun h ↦ ?_, fun h ↦ TransGen.mono (le_transClosure D) j k h⟩
  induction h with
  | single hadj => exact hadj
  | tail _ hadj ih => exact ih.trans hadj

/-- `transClosure D` is acyclic if and only if `D` is acyclic. -/
@[simp] theorem isAcyclic_transClosure_iff (D : Digraph J) :
    (transClosure D).IsAcyclic ↔ D.IsAcyclic := by
  simp only [Digraph.isAcyclic_iff, transGen_transClosure_iff]

/-- Taking the transitive closure is idempotent. -/
@[simp] theorem transClosure_idem (D : Digraph J) :
    transClosure (transClosure D) = transClosure D := by
  ext j k
  simp only [transClosure_adj, transGen_transClosure_iff]

/-- The transitive reduction `\breve{P}` of a precedence digraph `D`, keeping an arc `(j, k)` of
`D` precisely when no positive-length path from `j` to `k` factors through an intermediate vertex
`m`. -/
def transReduction (D : Digraph J) : Digraph J where
  Adj j k := D.Adj j k ∧ ¬ ∃ m : J, TransGen D.Adj j m ∧ TransGen D.Adj m k

/-- Definitional unfolding of `transReduction`. -/
lemma transReduction_def (D : Digraph J) :
    transReduction D =
      ⟨fun j k ↦ D.Adj j k ∧ ¬ ∃ m : J, TransGen D.Adj j m ∧ TransGen D.Adj m k⟩ := rfl

/-- Adjacency characterization for `transReduction`. -/
@[simp, grind =] theorem transReduction_adj (D : Digraph J) (j k : J) :
    (transReduction D).Adj j k ↔
      D.Adj j k ∧ ¬ ∃ m : J, TransGen D.Adj j m ∧ TransGen D.Adj m k := .rfl

/-- The transitive reduction of `D` is a spanning subdigraph of `D`. -/
theorem transReduction_le (D : Digraph J) : transReduction D ≤ D :=
  fun _ _ h ↦ h.1

/-- The transitive reduction of an acyclic digraph is acyclic. -/
theorem isAcyclic_transReduction {D : Digraph J} (hD : D.IsAcyclic) :
    (transReduction D).IsAcyclic :=
  hD.anti (transReduction_le D)

/-- On a finite acyclic digraph `D`, positive-length reachability in `transReduction D` coincides
with positive-length reachability in `D` (equivalently, `transClosure (transReduction D) =
transClosure D`). -/
theorem transGen_transReduction_iff [Finite J] {D : Digraph J} (hD : D.IsAcyclic) {u v : J} :
    TransGen (transReduction D).Adj u v ↔ TransGen D.Adj u v := by
  refine ⟨fun h ↦ TransGen.mono (transReduction_le D) u v h, fun huv ↦ ?_⟩
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  have hlt : ∀ ⦃a b : J⦄, TransGen D.Adj a b → (σ a : ℕ) < (σ b : ℕ) := by
    intro a b hab
    induction hab with
    | single h => exact hσ h
    | tail _ hbc ih => exact ih.trans (hσ hbc)
  have hmain : ∀ n : ℕ, ∀ u v : J, (σ v : ℕ) - (σ u : ℕ) = n →
      TransGen D.Adj u v → TransGen (transReduction D).Adj u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v hn huv
      by_cases hsplit : ∃ m : J, TransGen D.Adj u m ∧ TransGen D.Adj m v
      · obtain ⟨m, hum, hmv⟩ := hsplit
        have hm1 : (σ u : ℕ) < (σ m : ℕ) := hlt hum
        have hm2 : (σ m : ℕ) < (σ v : ℕ) := hlt hmv
        have hr1 := ih ((σ m : ℕ) - (σ u : ℕ)) (by omega) u m rfl hum
        have hr2 := ih ((σ v : ℕ) - (σ m : ℕ)) (by omega) m v rfl hmv
        exact hr1.trans hr2
      · rcases TransGen.head'_iff.mp huv with ⟨w, huw, hwr⟩
        rcases reflTransGen_iff_eq_or_transGen.mp hwr with rfl | htr
        · exact TransGen.single ⟨huw, hsplit⟩
        · exact (hsplit ⟨w, .single huw, htr⟩).elim
  exact hmain ((σ v : ℕ) - (σ u : ℕ)) u v rfl huv

/-- **Minimality of transitive reduction**: any digraph `H` on `J` having the same positive-length
reachability as `D` contains `transReduction D` as a spanning subdigraph. -/
theorem transReduction_le_of_transGen_iff {D H : Digraph J}
    (hH : ∀ u v : J, TransGen H.Adj u v ↔ TransGen D.Adj u v) :
    transReduction D ≤ H := by
  intro j k ⟨hjk, hno⟩
  have htr : TransGen H.Adj j k := (hH j k).mpr (.single hjk)
  obtain ⟨m, hjm, hmk⟩ := TransGen.head'_iff.mp htr
  rcases reflTransGen_iff_eq_or_transGen.mp hmk with rfl | htr'
  · exact hjm
  · exact (hno ⟨m, (hH j m).mp (.single hjm), (hH m k).mp htr'⟩).elim

/-- **Uniqueness of transitive reduction**: on a finite acyclic digraph `D`, `transReduction D`
is the unique minimal spanning subdigraph preserving positive-length reachability. -/
theorem transReduction_unique_of_isAcyclic [Finite J] {D H : Digraph J} (hD : D.IsAcyclic)
    (hH : ∀ u v : J, TransGen H.Adj u v ↔ TransGen D.Adj u v)
    (hmin : ∀ H' : Digraph J, (∀ u v : J, TransGen H'.Adj u v ↔ TransGen D.Adj u v) →
      H' ≤ H → H = H') :
    H = transReduction D :=
  hmin (transReduction D) (fun _ _ ↦ transGen_transReduction_iff hD)
    (transReduction_le_of_transGen_iff hH)

end TransitiveClosureReduction

/-! ### 2. Longest Weighted Path $\Delta_{ji}$ (Section 3) -/

section LongestPath
variable {J : Type*}

/-- Total precedence-span duration of a directed walk `q : ArrowWalk D.AdjHom u v`, where each
arc `(j, k)` contributes processing time `p j` at its tail. -/
def walkDuration {D : Digraph J} (p : J → ℕ) {u : J} :
    ∀ {v : J}, TauCeti.ArrowWalk D.AdjHom u v → ℕ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ t _ q _ => walkDuration p q + p t

/-- The zero-length walk has duration `0`. -/
@[simp] theorem walkDuration_nil {D : Digraph J} (p : J → ℕ) (u : J) :
    walkDuration p (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) = 0 := rfl

/-- Extending a walk `q : u ⟶ t` by an arc `t ⟶ v` adds `p t` to its duration. -/
@[simp] theorem walkDuration_cons {D : Digraph J} (p : J → ℕ) {u t v : J}
    (q : TauCeti.ArrowWalk D.AdjHom u t) (e : D.AdjHom t v) :
    walkDuration p (q.cons e) = walkDuration p q + p t := rfl

/-- Definitional characterization of `walkDuration` as the sum of processing times at
the tails of the arrows traversed by `q`. -/
lemma walkDuration_def {D : Digraph J} (p : J → ℕ) {u v : J}
    (q : TauCeti.ArrowWalk D.AdjHom u v) :
    walkDuration p q = (q.arrows.map fun a ↦ p a.1).sum := by
  induction q with
  | nil => simp [walkDuration_nil]
  | @cons t _ q e ih =>
    change walkDuration p q + p t =
      ((TauCeti.ArrowWalk.cons q e).arrows.map fun a ↦ p a.1).sum
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton]

/-- Walk duration is additive under walk concatenation. -/
@[simp] theorem walkDuration_comp {D : Digraph J} (p : J → ℕ) {u v w : J}
    (q₁ : TauCeti.ArrowWalk D.AdjHom u v) (q₂ : TauCeti.ArrowWalk D.AdjHom v w) :
    walkDuration p (q₁.comp q₂) = walkDuration p q₁ + walkDuration p q₂ := by
  induction q₂ with
  | nil => rfl
  | @cons t x q₂ e ih =>
    change walkDuration p (TauCeti.ArrowWalk.cons (q₁.comp q₂) e) =
      walkDuration p q₁ + (walkDuration p q₂ + p t)
    rw [walkDuration_cons, ih]
    omega

/-- In an acyclic digraph, any closed walk has duration `0`. -/
theorem walkDuration_self_eq_zero {D : Digraph J} (hD : D.IsAcyclic) (p : J → ℕ) {u : J}
    (q : TauCeti.ArrowWalk D.AdjHom u u) : walkDuration p q = 0 := by
  have hlen : q.length = 0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD u q
  cases q with
  | nil => rfl
  | cons q' e =>
    change TauCeti.ArrowWalk.length q' + 1 = 0 at hlen
    omega

/-- Any walk has duration at most `q.length * Finset.univ.sup p`. -/
theorem walkDuration_le_length_mul_sup [Fintype J] {D : Digraph J} (p : J → ℕ) {u v : J}
    (q : TauCeti.ArrowWalk D.AdjHom u v) :
    walkDuration p q ≤ q.length * Finset.univ.sup p := by
  induction q with
  | nil => simp
  | @cons t _ q e ih =>
    have hpt : p t ≤ Finset.univ.sup p := Finset.le_sup (Finset.mem_univ t)
    change walkDuration p q + p t ≤ (TauCeti.ArrowWalk.length q + 1) * Finset.univ.sup p
    rw [Nat.add_one_mul]
    exact Nat.add_le_add ih hpt

/-- In a finite acyclic digraph `D`, every directed walk `q` is simple (`ArrowWalk.IsPath`), so
its duration is bounded above by `Fintype.card J * Finset.univ.sup p`. -/
theorem walkDuration_le_card_mul_sup [Fintype J] {D : Digraph J} (hD : D.IsAcyclic) (p : J → ℕ)
    {u v : J} (q : TauCeti.ArrowWalk D.AdjHom u v) :
    walkDuration p q ≤ Fintype.card J * Finset.univ.sup p := by
  have hnodup : q.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def q).mp (hD.isPath_arrowWalk q)
  have hcard : q.vertices.length ≤ Fintype.card J := hnodup.length_le_card
  have hvlen : q.vertices.length = q.length + 1 := by
    rw [q.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map, q.length_arrows]
  have hlen : q.length ≤ Fintype.card J := by omega
  exact (walkDuration_le_length_mul_sup p q).trans (Nat.mul_le_mul_right _ hlen)

/-- The longest weighted path duration `\Delta_{ji}` from job `j` to job `i` in an acyclic
precedence digraph `D` with arc weights `w_{ab} := p a`. Returns `0` when `i` is not reachable
from `j`. -/
noncomputable def longestPathDuration (D : Digraph J) (_hD : D.IsAcyclic) (p : J → ℕ)
    (j i : J) : ℕ :=
  sSup { n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom j i, walkDuration p q = n }

/-- Definitional unfolding of `longestPathDuration`. -/
lemma longestPathDuration_def (D : Digraph J) (hD : D.IsAcyclic) (p : J → ℕ) (j i : J) :
    longestPathDuration D hD p j i =
      sSup { n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom j i, walkDuration p q = n } := rfl

/-- On a finite acyclic digraph, the set of walk durations from `j` to `i` is bounded above. -/
theorem longestPathDuration_bddAbove [Finite J] (D : Digraph J) (hD : D.IsAcyclic)
    (p : J → ℕ) (j i : J) :
    BddAbove { n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom j i, walkDuration p q = n } := by
  let _ : Fintype J := Fintype.ofFinite J
  refine ⟨Fintype.card J * Finset.univ.sup p, ?_⟩
  rintro n ⟨q, rfl⟩
  exact walkDuration_le_card_mul_sup hD p q

/-- Every walk from `j` to `i` has duration at most `longestPathDuration D hD p j i`. -/
theorem walkDuration_le_longestPathDuration [Finite J] {D : Digraph J} (hD : D.IsAcyclic)
    (p : J → ℕ) {j i : J} (q : TauCeti.ArrowWalk D.AdjHom j i) :
    walkDuration p q ≤ longestPathDuration D hD p j i :=
  le_csSup (longestPathDuration_bddAbove D hD p j i) ⟨q, rfl⟩

/-- If `i` is reachable from `j` in zero or more steps, some walk attains
`longestPathDuration D hD p j i`. -/
theorem exists_arrowWalk_longestPathDuration [Finite J] {D : Digraph J} (hD : D.IsAcyclic)
    (p : J → ℕ) {j i : J} (hji : ReflTransGen D.Adj j i) :
    ∃ q : TauCeti.ArrowWalk D.AdjHom j i, walkDuration p q = longestPathDuration D hD p j i := by
  obtain ⟨q₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hji
  have hne : { n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom j i, walkDuration p q = n }.Nonempty :=
    ⟨walkDuration p q₀, q₀, rfl⟩
  exact Nat.sSup_mem hne (longestPathDuration_bddAbove D hD p j i)

/-- The longest-path duration from any vertex `j` to itself in an acyclic digraph is `0`. -/
@[simp] theorem longestPathDuration_self (D : Digraph J) (hD : D.IsAcyclic)
    (p : J → ℕ) (j : J) :
    longestPathDuration D hD p j j = 0 := by
  rw [longestPathDuration_def]
  have hset : { n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom j j, walkDuration p q = n } = {0} := by
    ext n
    refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact walkDuration_self_eq_zero hD p q
    · rintro rfl
      exact ⟨TauCeti.ArrowWalk.nil j, rfl⟩
  rw [hset, csSup_singleton]

/-- If `i` is not reachable from `j`, `longestPathDuration D hD p j i = 0`. -/
theorem longestPathDuration_eq_zero_of_not_reflTransGen {D : Digraph J} (hD : D.IsAcyclic)
    (p : J → ℕ) {j i : J} (hnot : ¬ ReflTransGen D.Adj j i) :
    longestPathDuration D hD p j i = 0 := by
  rw [longestPathDuration_def]
  have hempty :
      { n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom j i, walkDuration p q = n } = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro q _
    exact hnot (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩)
  rw [hempty]
  simp

/-- For every arc `D.Adj j k`, `p j ≤ longestPathDuration D hD p j k`. -/
theorem le_longestPathDuration_of_adj [Finite J] {D : Digraph J} (hD : D.IsAcyclic)
    (p : J → ℕ) {j k : J} (hjk : D.Adj j k) :
    p j ≤ longestPathDuration D hD p j k := by
  have hle := walkDuration_le_longestPathDuration hD p ((TauCeti.ArrowWalk.nil j).cons ⟨hjk⟩)
  simpa using hle

/-- If `D.Adj j k` and `k` reaches `i`, then
`p j + longestPathDuration D hD p k i ≤ longestPathDuration D hD p j i`. -/
theorem add_longestPathDuration_le_of_adj [Finite J] {D : Digraph J} (hD : D.IsAcyclic)
    (p : J → ℕ) {j k i : J} (hjk : D.Adj j k) (hki : ReflTransGen D.Adj k i) :
    p j + longestPathDuration D hD p k i ≤ longestPathDuration D hD p j i := by
  obtain ⟨q, hq⟩ := exists_arrowWalk_longestPathDuration hD p hki
  have hle :=
    walkDuration_le_longestPathDuration hD p (((TauCeti.ArrowWalk.nil j).cons ⟨hjk⟩).comp q)
  simpa [hq] using hle

/-- Superadditivity (triangle inequality for longest paths) along reachable triples `j →* k →* i`.
-/
theorem longestPathDuration_add_le [Finite J] {D : Digraph J} (hD : D.IsAcyclic)
    (p : J → ℕ) {j k i : J} (hjk : ReflTransGen D.Adj j k) (hki : ReflTransGen D.Adj k i) :
    longestPathDuration D hD p j k + longestPathDuration D hD p k i ≤
      longestPathDuration D hD p j i := by
  obtain ⟨q₁, hq₁⟩ := exists_arrowWalk_longestPathDuration hD p hjk
  obtain ⟨q₂, hq₂⟩ := exists_arrowWalk_longestPathDuration hD p hki
  have hle := walkDuration_le_longestPathDuration hD p (q₁.comp q₂)
  simpa [hq₁, hq₂] using hle

private lemma arrowWalk_eq_cons_comp_of_length_pos {D : Digraph J} :
    ∀ {u v : J} (q : TauCeti.ArrowWalk D.AdjHom u v), 0 < q.length →
      ∃ (k : J) (e : D.AdjHom u k) (q' : TauCeti.ArrowWalk D.AdjHom k v),
        q = (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil u) e).comp q' := by
  intro u v q hpos
  induction q with
  | nil => simp at hpos
  | @cons t x q e ih =>
    cases q with
    | nil => exact ⟨x, e, TauCeti.ArrowWalk.nil x, rfl⟩
    | @cons s _ q₀ e₀ =>
      obtain ⟨k, e₁, q₁, hq₁⟩ := ih (Nat.succ_pos _)
      exact ⟨k, e₁, TauCeti.ArrowWalk.cons q₁ e, by rw [hq₁]; rfl⟩

/-- **Bellman optimality for longest paths**: whenever `i` is reachable from `j` in at least one
step in a finite acyclic precedence digraph, some out-neighbor `k` of `j` attains
`longestPathDuration D hD p j i = p j + longestPathDuration D hD p k i`. -/
theorem exists_adj_longestPathDuration_eq_add [Finite J] {D : Digraph J} (hD : D.IsAcyclic)
    (p : J → ℕ) {j i : J} (hji : TransGen D.Adj j i) :
    ∃ k : J, D.Adj j k ∧ ReflTransGen D.Adj k i ∧
      longestPathDuration D hD p j i = p j + longestPathDuration D hD p k i := by
  obtain ⟨q, hq⟩ := exists_arrowWalk_longestPathDuration hD p hji.to_reflTransGen
  have hne : j ≠ i := hD.ne_of_transGen hji
  have hpos : 0 < q.length := Nat.pos_of_ne_zero fun h0 ↦
    hne (@Quiver.Path.eq_of_length_zero J ⟨D.AdjHom⟩ j i q h0)
  obtain ⟨k, e, q', hq'⟩ := arrowWalk_eq_cons_comp_of_length_pos q hpos
  have hjk : D.Adj j k := e.down
  have hki : ReflTransGen D.Adj k i := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩
  have hle₁ : longestPathDuration D hD p j i ≤ p j + longestPathDuration D hD p k i := by
    rw [← hq, hq', walkDuration_comp, walkDuration_cons, walkDuration_nil, zero_add]
    exact Nat.add_le_add_left (walkDuration_le_longestPathDuration hD p q') (p j)
  exact ⟨k, hjk, hki, le_antisymm hle₁ (add_longestPathDuration_le_of_adj hD p hjk hki)⟩

end LongestPath

/-! ### 3. Topological Orderings and Kahn Priority Sort (Sections 4 & 5.1) -/

section TopologicalSort
variable {J : Type*}

/-- A list `σ : List J` is a **topological order** of a job subset `S : Finset J` with respect to
precedence digraph `D` if `σ` is duplicate-free, lists precisely the elements of `S`, and places
every predecessor `k ∈ P_j` (`D.Adj j k`) strictly before `j` in `σ`. -/
def IsTopologicalOrder [DecidableEq J] (D : Digraph J) (S : Finset J) (σ : List J) : Prop :=
  σ.Nodup ∧ (∀ j : J, j ∈ σ ↔ j ∈ S) ∧
    ∀ ⦃j k : J⦄, j ∈ S → k ∈ S → D.Adj j k → σ.idxOf k < σ.idxOf j

/-- Definitional unfolding of `IsTopologicalOrder`. -/
lemma isTopologicalOrder_def [DecidableEq J] (D : Digraph J) (S : Finset J) (σ : List J) :
    IsTopologicalOrder D S σ =
      (σ.Nodup ∧ (∀ j : J, j ∈ σ ↔ j ∈ S) ∧
        ∀ ⦃j k : J⦄, j ∈ S → k ∈ S → D.Adj j k → σ.idxOf k < σ.idxOf j) := rfl

/-- Characterization of `IsTopologicalOrder`. -/
@[simp, grind =] theorem isTopologicalOrder_iff [DecidableEq J] {D : Digraph J} {S : Finset J}
    {σ : List J} :
    IsTopologicalOrder D S σ ↔
      σ.Nodup ∧ (∀ j : J, j ∈ σ ↔ j ∈ S) ∧
        ∀ ⦃j k : J⦄, j ∈ S → k ∈ S → D.Adj j k → σ.idxOf k < σ.idxOf j := .rfl

/-- Every nonempty finite job set `S` in an acyclic precedence digraph `D` contains a ready job
(having no predecessors in `S`) that minimizes `prio` among all ready jobs in `S`. -/
theorem exists_min_ready_of_isAcyclic {α : Type*} [LinearOrder α] (D : Digraph J)
    (hD : D.IsAcyclic) (prio : J → α) {S : Finset J} (hS : S.Nonempty) :
    ∃ j ∈ S, (∀ k ∈ S, ¬ D.Adj j k) ∧ ∀ j' ∈ S, (∀ k ∈ S, ¬ D.Adj j' k) → prio j ≤ prio j' := by
  classical
  let _ : Nonempty (S : Set J) := hS.coe_sort
  obtain ⟨⟨j, hjS⟩, hsink⟩ := (hD.induce (S : Set J)).exists_isSink
  have hj_ready : ∀ k ∈ S, ¬ D.Adj j k := fun k hkS hadj ↦
    hsink ⟨k, hkS⟩ (Digraph.induce_adj.mpr hadj)
  let ready : Finset J := S.filter fun x ↦ ∀ k ∈ S, ¬ D.Adj x k
  have hj_mem : j ∈ ready := Finset.mem_filter.mpr ⟨hjS, hj_ready⟩
  obtain ⟨m, hm_ready, hm_min⟩ := ready.exists_min_image prio ⟨j, hj_mem⟩
  rw [Finset.mem_filter] at hm_ready
  exact ⟨m, hm_ready.1, hm_ready.2, fun j' hj'S hj'_ready ↦
    hm_min j' (Finset.mem_filter.mpr ⟨hj'S, hj'_ready⟩)⟩

/-- **Priority Kahn topological sorting** (Section 5.1): given an acyclic precedence digraph `D`,
a linear priority key `prio : J → α`, and a finite job set `S : Finset J`, repeatedly emits a
ready vertex `j ∈ S` (having no remaining precedences in `S`, i.e., `∀ k ∈ S, ¬ D.Adj j k`)
that minimizes `prio j`. -/
noncomputable def kahnPrioritySort [DecidableEq J] {α : Type*} [LinearOrder α]
    (D : Digraph J) (hD : D.IsAcyclic) (prio : J → α) (S : Finset J) : List J :=
  if hS : S.Nonempty then
    let j := Classical.choose (exists_min_ready_of_isAcyclic D hD prio hS)
    j :: kahnPrioritySort D hD prio (S.erase j)
  else
    []
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem
    (Classical.choose_spec (exists_min_ready_of_isAcyclic D hD prio hS)).1

/-- On the empty job set, `kahnPrioritySort` returns `[]`. -/
@[simp] theorem kahnPrioritySort_empty [DecidableEq J] {α : Type*} [LinearOrder α]
    (D : Digraph J) (hD : D.IsAcyclic) (prio : J → α) :
    kahnPrioritySort D hD prio ∅ = [] := by
  rw [kahnPrioritySort]
  simp

private lemma kahnPrioritySort_step [DecidableEq J] {α : Type*} [LinearOrder α]
    (D : Digraph J) (hD : D.IsAcyclic) (prio : J → α) {S : Finset J} (hS : S.Nonempty) :
    ∃ j ∈ S, (∀ k ∈ S, ¬ D.Adj j k) ∧
      (∀ j' ∈ S, (∀ k ∈ S, ¬ D.Adj j' k) → prio j ≤ prio j') ∧
      kahnPrioritySort D hD prio S = j :: kahnPrioritySort D hD prio (S.erase j) := by
  let j := Classical.choose (exists_min_ready_of_isAcyclic D hD prio hS)
  have hj := Classical.choose_spec (exists_min_ready_of_isAcyclic D hD prio hS)
  refine ⟨j, hj.1, hj.2.1, hj.2.2, ?_⟩
  conv_lhs => rw [kahnPrioritySort]
  simp only [hS, ↓reduceDIte]
  rfl

/-- Unfolding lemma for `kahnPrioritySort` when a ready job `j ∈ S` strictly minimizes `prio`
among all ready jobs in `S`. -/
theorem kahnPrioritySort_eq_cons_of_unique_min [DecidableEq J] {α : Type*} [LinearOrder α]
    (D : Digraph J) (hD : D.IsAcyclic) (prio : J → α) {S : Finset J} {j : J}
    (hjS : j ∈ S) (hj_ready : ∀ k ∈ S, ¬ D.Adj j k)
    (hj_min : ∀ j' ∈ S, (∀ k ∈ S, ¬ D.Adj j' k) → j' ≠ j → prio j < prio j') :
    kahnPrioritySort D hD prio S = j :: kahnPrioritySort D hD prio (S.erase j) := by
  obtain ⟨j₀, hj₀S, hj₀_ready, hj₀_min, heq⟩ := kahnPrioritySort_step D hD prio ⟨j, hjS⟩
  have hle : prio j₀ ≤ prio j := hj₀_min j hjS hj_ready
  have hjeq : j₀ = j := by
    by_contra hne
    exact not_lt_of_ge hle (hj_min j₀ hj₀S hj₀_ready hne)
  rwa [hjeq] at heq

/-- `kahnPrioritySort D hD prio S` produces a valid topological ordering of `S` for `D`. -/
theorem isTopologicalOrder_kahnPrioritySort [DecidableEq J] {α : Type*} [LinearOrder α]
    (D : Digraph J) (hD : D.IsAcyclic) (prio : J → α) (S : Finset J) :
    IsTopologicalOrder D S (kahnPrioritySort D hD prio S) := by
  have hstrong : ∀ n : ℕ, ∀ S : Finset J, S.card = n →
      IsTopologicalOrder D S (kahnPrioritySort D hD prio S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [kahnPrioritySort_empty, isTopologicalOrder_iff]
        exact ⟨List.nodup_nil, fun _ ↦ by simp, fun _ _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
      · obtain ⟨j, hjS, hj_ready, -, heq⟩ := kahnPrioritySort_step D hD prio hS
        have hlt : (S.erase j).card < n := hcard ▸ Finset.card_erase_lt_of_mem hjS
        have hrec := (isTopologicalOrder_iff.mp (ih _ hlt (S.erase j) rfl))
        rw [heq, isTopologicalOrder_iff]
        refine ⟨?_, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨fun hjmem ↦ Finset.notMem_erase j S ((hrec.2.1 j).mp hjmem),
            hrec.1⟩
        · intro x
          rw [List.mem_cons, hrec.2.1 x, Finset.mem_erase]
          exact ⟨fun h ↦ h.elim (fun hxj ↦ hxj ▸ hjS) (fun h ↦ h.2),
            fun hxS ↦ if hxj : x = j then .inl hxj else .inr ⟨hxj, hxS⟩⟩
        · intro a b haS hbS hab
          have haj : a ≠ j := fun heq_aj ↦ hj_ready b hbS (heq_aj ▸ hab)
          have ha_erase : a ∈ S.erase j := Finset.mem_erase.mpr ⟨haj, haS⟩
          rw [List.idxOf_cons_ne _ haj.symm]
          by_cases hbj : b = j
          · rw [List.idxOf_cons_eq _ hbj.symm]
            exact Nat.succ_pos _
          · rw [List.idxOf_cons_ne _ (Ne.symm hbj)]
            exact Nat.succ_lt_succ (hrec.2.2 ha_erase (Finset.mem_erase.mpr ⟨hbj, hbS⟩) hab)
  exact hstrong S.card S rfl

/-- At every step `kahnPrioritySort D hD prio S = pref ++ j :: suf`, the emitted job `j` belongs
to `S \ pref`, has no remaining precedences in `S \ pref`, and minimizes `prio` among all ready
jobs in `S \ pref`. -/
theorem kahnPrioritySort_min_ready [DecidableEq J] {α : Type*} [LinearOrder α]
    (D : Digraph J) (hD : D.IsAcyclic) (prio : J → α) (S : Finset J)
    {pref suf : List J} {j : J} (heq : kahnPrioritySort D hD prio S = pref ++ j :: suf) :
    j ∈ S ∧ j ∉ pref ∧ (∀ k ∈ S, k ∉ pref → ¬ D.Adj j k) ∧
      ∀ j' ∈ S, j' ∉ pref → (∀ k ∈ S, k ∉ pref → ¬ D.Adj j' k) → prio j ≤ prio j' := by
  have hstrong : ∀ n : ℕ, ∀ (S : Finset J) (pref suf : List J) (j : J),
      S.card = n → kahnPrioritySort D hD prio S = pref ++ j :: suf →
      j ∈ S ∧ j ∉ pref ∧ (∀ k ∈ S, k ∉ pref → ¬ D.Adj j k) ∧
      ∀ j' ∈ S, j' ∉ pref → (∀ k ∈ S, k ∉ pref → ¬ D.Adj j' k) → prio j ≤ prio j' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S pref suf j hcard heq
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [kahnPrioritySort_empty] at heq
        cases pref <;> simp at heq
      · obtain ⟨hd, hhdS, hhd_ready, hhd_min, hstep⟩ := kahnPrioritySort_step D hD prio hS
        rw [hstep] at heq
        cases pref with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨hhdS, List.not_mem_nil, fun k hkS _ ↦ hhd_ready k hkS,
            fun j' hj'S _ hj'_ready ↦ hhd_min j' hj'S fun k hkS ↦ hj'_ready k hkS List.not_mem_nil⟩
        | cons hd' pref' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, htail⟩ := heq
          have hlt : (S.erase hd).card < n := hcard ▸ Finset.card_erase_lt_of_mem hhdS
          obtain ⟨hj_er, hj_not, hj_ready, hj_min⟩ :=
            ih _ hlt (S.erase hd) pref' suf j rfl htail
          have hjhd : j ≠ hd := (Finset.mem_erase.mp hj_er).1
          refine ⟨(Finset.mem_erase.mp hj_er).2, ?_, ?_, ?_⟩
          · rw [List.mem_cons, not_or]
            exact ⟨hjhd, hj_not⟩
          · intro k hkS hk_not
            rw [List.mem_cons, not_or] at hk_not
            exact hj_ready k (Finset.mem_erase.mpr ⟨hk_not.1, hkS⟩) hk_not.2
          · intro j' hj'S hj'_not hj'_ready
            rw [List.mem_cons, not_or] at hj'_not
            refine hj_min j' (Finset.mem_erase.mpr ⟨hj'_not.1, hj'S⟩) hj'_not.2 ?_
            intro k hk_er hk_not
            refine hj'_ready k (Finset.mem_erase.mp hk_er).2 ?_
            rw [List.mem_cons, not_or]
            exact ⟨(Finset.mem_erase.mp hk_er).1, hk_not⟩
  exact hstrong S.card S pref suf j rfl heq

/-- Every finite acyclic digraph admits a topological ordering of all its vertices. -/
theorem exists_isTopologicalOrder [Fintype J] [DecidableEq J] {D : Digraph J}
    (hD : D.IsAcyclic) :
    ∃ σ : List J, IsTopologicalOrder D Finset.univ σ :=
  ⟨kahnPrioritySort D hD (fun _ ↦ (0 : ℕ)) Finset.univ,
    isTopologicalOrder_kahnPrioritySort D hD (fun _ ↦ (0 : ℕ)) Finset.univ⟩

/-- Priority key `(cI j, -f j)` in lexicographic order `ℕ ×ₗ ℝ`, ordering ready jobs first by
increasing aggregated interval `cI j` and breaking ties by highest profit `f j` (Section 5.1). -/
def profitPriorityKey (cI : J → ℕ) (f : J → ℝ) (j : J) : ℕ ×ₗ ℝ :=
  toLex (cI j, -f j)

/-- Definitional unfolding of `profitPriorityKey`. -/
lemma profitPriorityKey_def (cI : J → ℕ) (f : J → ℝ) (j : J) :
    profitPriorityKey cI f j = toLex (cI j, -f j) := rfl

/-- Strict priority comparison: `j₁` has strictly smaller `profitPriorityKey` than `j₂` iff
`cI j₁ < cI j₂`, or `cI j₁ = cI j₂` and `f j₂ < f j₁`. -/
theorem profitPriorityKey_lt_iff (cI : J → ℕ) (f : J → ℝ) (j₁ j₂ : J) :
    profitPriorityKey cI f j₁ < profitPriorityKey cI f j₂ ↔
      cI j₁ < cI j₂ ∨ cI j₁ = cI j₂ ∧ f j₂ < f j₁ := by
  simp only [profitPriorityKey_def, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]

/-- Priority Kahn sorting with `profitPriorityKey cI f` yields a valid topological order. -/
theorem isTopologicalOrder_profitPriority [DecidableEq J] {D : Digraph J} (hD : D.IsAcyclic)
    (cI : J → ℕ) (f : J → ℝ) (S : Finset J) :
    IsTopologicalOrder D S (kahnPrioritySort D hD (profitPriorityKey cI f) S) :=
  isTopologicalOrder_kahnPrioritySort D hD (profitPriorityKey cI f) S

end TopologicalSort

end Papers.arxiv_2209_02029
