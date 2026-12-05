module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Arauza Rivera, Matt McClinton, David
   Smith, "A Mathematical Foundation for the Numberlink Game", arXiv:2210.02888 (v1),
   https://arxiv.org/abs/2210.02888. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2210_02888.Configurations

/-!
# The $\tau$ Algorithm, Uniqueness of $\tau$-Solved Grids, and Demonstration Puzzle

Formalizes the builder function $u(p, \omega^*(p))$, the forced-connection characterizations of
Steps 1–3, the iterative $\tau$ algorithm (`TauStep`, `TauReach`, and executable `tau`), the main
uniqueness theorem showing that any $k$-grid solved by $\tau$ is uniquely solved, and the 17-node
$5 \times 5$ Expert $2$-grid demonstration puzzle from Andrea Arauza Rivera, Matt McClinton, and
David Smith, *A Mathematical Foundation for the Numberlink Game* (`arXiv:2210.02888v1`), proved
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_02888.builder`: Definition 6 builder update $u(p, \omega^*(p))$.
- `Papers.arxiv_2210_02888.count_omegaStar_step1`,
  `Papers.arxiv_2210_02888.omegaStar_step1_of_isInitial`,
  `Papers.arxiv_2210_02888.omegaStar_step2`,
  `Papers.arxiv_2210_02888.omegaStar_step3`:
  forced-connection characterizations of Steps 1, 2, and 3 of the $\tau$ algorithm.
- `Papers.arxiv_2210_02888.TauStep`, `Papers.arxiv_2210_02888.TauReach`,
  `Papers.arxiv_2210_02888.tau`: relational and executable formulations of the $\tau$ algorithm.
- `Papers.arxiv_2210_02888.eq_of_tauReach_of_magn_zero_of_solves`,
  `Papers.arxiv_2210_02888.isUniquelySolved_of_tauReach_solves`,
  `Papers.arxiv_2210_02888.isUniquelySolved_of_tau_solves`,
  `Papers.arxiv_2210_02888.isUniquelySolved_of_tau_isSolved`:
  main theorem guaranteeing uniqueness of solution whenever $\tau(\Gamma_k)$ solves $\Gamma_k$.
- `Papers.arxiv_2210_02888.tauExGrid`, `Papers.arxiv_2210_02888.tauExSolution`,
  `Papers.arxiv_2210_02888.tauExSolution_solves`,
  `Papers.arxiv_2210_02888.tauReach_tauExGrid_tauExSolution`,
  `Papers.arxiv_2210_02888.tau_tauExGrid_eq`,
  `Papers.arxiv_2210_02888.tau_tauExGrid_solves`,
  `Papers.arxiv_2210_02888.tauExGrid_isUniquelySolved`:
  worked $5 \times 5$ Expert $2$-grid demonstration puzzle.

## Source correspondence
- `main.tex`:
  - Section 3.2, Definition 6 (`main.tex:529-539`): `builder`, `builder_magn`, `builder_mult`,
    `incidenceCount_add_magn_builder`, `solves_builder_of_solves`, `sum_magn_builder_lt`
  - Section 3.2, $\tau$ Algorithm Steps 1–5 (`main.tex:549-567`): `count_omegaStar_step1`,
    `omegaStar_step1_of_isInitial`, `omegaStar_step2`, `omegaStar_step3`, `TauStep`, `TauReach`,
    `tauNodeTier`, `tauPriorityKey`, `tauActiveNodes`, `tauSelectNode`, `tau`, `tauReach_tau`,
    `forall_omegaStar_tau_eq_zero`, `tau_halting`, `tau_solves_iff_isSolved`
  - Section 3.2, Main Theorem (`main.tex:569-578`): `eq_of_tauReach_of_magn_zero_of_solves`,
    `isUniquelySolved_of_tauReach_solves`, `isUniquelySolved_of_tau_solves`,
    `isUniquelySolved_of_tau_isSolved`
  - Section 3.2, Figure 7 (`main.tex:591-596`, `pics/Taudemo1.PNG`): `tauExNodes`, `tauExMagn`,
    `tauExGrid`, `tauExSolution`, `tauExSolution_solves`, `tauReach_tauExGrid_tauExSolution`,
    `tau_tauExGrid_eq`, `tau_tauExGrid_solves`, `tauExGrid_isUniquelySolved`

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2210_02888

open Set
open scoped Graph Sym2

/-! ### Builder Function $u(p, \omega^*(p))$ (Definition 6) -/

/-- The builder function $u(p, \omega^*(p))$ updating a numbered $k$-grid `Γ` at node `p` by its
guaranteed connections `omegaStar Γ p`. -/
def builder (Γ : NumberedGrid) (p : ℕ × ℕ) : NumberedGrid :=
  applyBuilder Γ p (omegaStar Γ p)

/-- Definitional unfolding of `builder`. -/
theorem builder_def (Γ : NumberedGrid) (p : ℕ × ℕ) :
    builder Γ p = applyBuilder Γ p (omegaStar Γ p) := by rfl

/-- `builder` preserves the capacity parameter `k`. -/
@[simp] theorem builder_k (Γ : NumberedGrid) (p : ℕ × ℕ) :
    (builder Γ p).k = Γ.k := applyBuilder_k Γ p (omegaStar Γ p)

/-- `builder` preserves the node set `nodes`. -/
@[simp] theorem builder_nodes (Γ : NumberedGrid) (p : ℕ × ℕ) :
    (builder Γ p).nodes = Γ.nodes := applyBuilder_nodes Γ p (omegaStar Γ p)

/-- Magnitude update formula for `builder Γ p` when `p ∈ Γ.nodes`. -/
@[simp] theorem builder_magn {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∈ Γ.nodes) (u : ℕ × ℕ) :
    (builder Γ p).magn u =
      if u = p then Γ.magn p - (omegaStar Γ p).card
      else Γ.magn u - dirCountTo Γ.nodes p u (omegaStar Γ p) :=
  applyBuilder_magn (builderValid_omegaStar hp) u

/-- Edge-multiplicity update formula for `builder Γ p` when `p ∈ Γ.nodes`. -/
@[simp] theorem builder_mult {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∈ Γ.nodes)
    (e : Sym2 (ℕ × ℕ)) :
    (builder Γ p).mult e = Γ.mult e + edgeDelta Γ.nodes p (omegaStar Γ p) e :=
  applyBuilder_mult (builderValid_omegaStar hp) e

/-- Outside `Γ.nodes`, `builder Γ p` acts as the identity. -/
theorem builder_of_not_mem {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∉ Γ.nodes) :
    builder Γ p = Γ := by
  rw [builder_def]
  exact applyBuilder_of_not_valid fun hv ↦ hp ((builderValid_iff _ _ _).mp hv).1

/-- When `omegaStar Γ p = 0`, `builder Γ p` leaves `Γ` unchanged. -/
theorem builder_of_omegaStar_eq_zero {Γ : NumberedGrid} {p : ℕ × ℕ}
    (h : omegaStar Γ p = 0) : builder Γ p = Γ := by
  rw [builder_def, h, applyBuilder_zero]

/-- Applying `builder` at `p ∈ Γ.nodes` preserves `incidenceCount u + magn u` at every vertex
`u`. -/
theorem incidenceCount_add_magn_builder {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∈ Γ.nodes)
    (u : ℕ × ℕ) :
    (builder Γ p).toGraph.incidenceCount u + (builder Γ p).magn u =
      Γ.toGraph.incidenceCount u + Γ.magn u :=
  incidenceCount_add_magn_applyBuilder (builderValid_omegaStar hp) u

/-- Applying `builder` never decreases edge multiplicities. -/
theorem mult_le_builder (Γ : NumberedGrid) (p : ℕ × ℕ) (e : Sym2 (ℕ × ℕ)) :
    Γ.mult e ≤ (builder Γ p).mult e := by
  by_cases hp : p ∈ Γ.nodes
  · rw [builder_mult hp]; exact Nat.le_add_right _ _
  · rw [builder_of_not_mem hp]

/-- Applying `builder` never increases node magnitudes. -/
theorem magn_builder_le (Γ : NumberedGrid) (p u : ℕ × ℕ) :
    (builder Γ p).magn u ≤ Γ.magn u := by
  by_cases hp : p ∈ Γ.nodes
  · rw [builder_magn hp]; split_ifs with hup <;> [subst hup; skip] <;> exact Nat.sub_le _ _
  · rw [builder_of_not_mem hp]

/-- Every solution `S` of `Γ` remains a solution of `builder Γ p` for `p ∈ Γ.nodes`. -/
theorem solves_builder_of_solves {S Γ : NumberedGrid} (hS : S.Solves Γ) {p : ℕ × ℕ}
    (hp : p ∈ Γ.nodes) : S.Solves (builder Γ p) :=
  solves_applyBuilder_omegaStar hS hp

/-- Whenever `p ∈ Γ.nodes` has `omegaStar Γ p ≠ 0`, applying `builder Γ p` strictly decreases
the total remaining magnitude across `Γ.nodes`. -/
theorem sum_magn_builder_lt {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∈ Γ.nodes)
    (hne : omegaStar Γ p ≠ 0) :
    ∑ u ∈ (builder Γ p).nodes, (builder Γ p).magn u < ∑ u ∈ Γ.nodes, Γ.magn u := by
  rw [builder_nodes]
  refine Finset.sum_lt_sum (fun u _ ↦ magn_builder_le Γ p u) ⟨p, hp, ?_⟩
  rw [builder_magn hp]; simp only [↓reduceIte]
  have hpos : 0 < (omegaStar Γ p).card := Multiset.card_pos.mpr hne
  have hle := ((builderValid_iff _ _ _).mp (builderValid_omegaStar hp)).2.1
  omega

/-! ### Forced-Connection Characterizations of Steps 1, 2, and 3 -/

private theorem sum_dir_univ (f : Dir → ℕ) :
    ∑ d : Dir, f d = f .top + f .right + f .bottom + f .left := by
  have huniv : (Finset.univ : Finset Dir) = {.top, .right, .bottom, .left} := by
    ext d; cases d <;> simp
  rw [huniv]; simp [add_assoc]

private theorem sum_count_eq_card (ω : Multiset Dir) : ∑ d : Dir, ω.count d = ω.card := by
  rw [sum_dir_univ, card_dir_multiset_eq_sum_counts]

private theorem mem_nodes_of_phiFeasible_nonempty {Γ : NumberedGrid} {p : ℕ × ℕ}
    (hne : (phiFeasible Γ p).Nonempty) : p ∈ Γ.nodes := by
  obtain ⟨ω, hω⟩ := hne
  exact ((feasibleConfig_iff Γ p ω).mp (mem_phiFeasible_iff.mp hω)).1

private theorem count_eq_zero_of_neighbor?_eq_none {Γ : NumberedGrid} {p : ℕ × ℕ}
    {ω : Multiset Dir} (hω : ω ∈ phiFeasible Γ p) {d : Dir}
    (hd : neighbor? Γ.nodes p d = none) : ω.count d = 0 := by
  by_contra hne
  obtain ⟨q, hq, _⟩ := ((feasibleConfig_iff Γ p ω).mp (mem_phiFeasible_iff.mp hω)).2.2.1 d
    (Nat.pos_of_ne_zero hne)
  simp [hd] at hq

private theorem count_le_of_mem_phiFeasible {Γ : NumberedGrid} {p q : ℕ × ℕ}
    {ω : Multiset Dir} (hω : ω ∈ phiFeasible Γ p) {d : Dir}
    (hd : neighbor? Γ.nodes p d = some q) :
    ω.count d ≤ Γ.k - Γ.mult s(p, q) ∧ ω.count d ≤ Γ.magn q := by
  by_cases h0 : ω.count d = 0
  · simp [h0]
  · obtain ⟨q', hq', hk, hm⟩ := ((feasibleConfig_iff Γ p ω).mp
      (mem_phiFeasible_iff.mp hω)).2.2.1 d (Nat.pos_of_ne_zero h0)
    cases Option.some.inj (hq'.symm.trans hd)
    exact ⟨by omega, hm⟩

private def step1DirCap (Γ : NumberedGrid) (p : ℕ × ℕ) (d : Dir) : ℕ :=
  match neighbor? Γ.nodes p d with | some q => Γ.k - Γ.mult s(p, q) | none => 0

private theorem count_omegaStar_eq_step1DirCap {Γ : NumberedGrid} {p : ℕ × ℕ}
    (hne : (phiFeasible Γ p).Nonempty)
    (hsum : ∑ q ∈ neighborFinset Γ.nodes p, (Γ.k - Γ.mult s(p, q)) = Γ.magn p) (d : Dir) :
    (omegaStar Γ p).count d = step1DirCap Γ p d := by
  have heq_cnt : ∀ ω ∈ phiFeasible Γ p, ω.count d = step1DirCap Γ p d := fun ω hω ↦ by
    have hle : ∀ d' : Dir, ω.count d' ≤ step1DirCap Γ p d' := fun d' ↦ by
      rw [step1DirCap]
      cases hnbr : neighbor? Γ.nodes p d' with
      | none => simp [count_eq_zero_of_neighbor?_eq_none hω hnbr]
      | some q => exact (count_le_of_mem_phiFeasible hω hnbr).1
    have hcard := (mem_nodePhi_iff.mp
      ((feasibleConfig_iff Γ p ω).mp (mem_phiFeasible_iff.mp hω)).2.1).1
    have htot : ∑ d' : Dir, ω.count d' = ∑ d' : Dir, step1DirCap Γ p d' := by
      rw [sum_count_eq_card, hcard, ← hsum, sum_neighborFinset]; rfl
    rw [sum_dir_univ, sum_dir_univ] at htot
    have := hle .top; have := hle .right; have := hle .bottom; have := hle .left
    cases d <;> omega
  obtain ⟨ω₀, hω₀⟩ := id hne
  apply le_antisymm
  · rw [count_omegaStar_eq_inf' hne d]
    exact (Finset.inf'_le (fun ω ↦ ω.count d) hω₀).trans (heq_cnt ω₀ hω₀).le
  · rw [count_omegaStar_eq_inf' hne d, Finset.le_inf'_iff]
    exact fun ω hω ↦ (heq_cnt ω hω).ge

/-- Forced connections when remaining magnitude equals total residual edge capacity: every
neighbor direction `d` receives `Γ.k - Γ.mult s(p, q)` guaranteed connections. -/
theorem count_omegaStar_step1 {Γ : NumberedGrid} {p q : ℕ × ℕ} {d : Dir}
    (hne : (phiFeasible Γ p).Nonempty)
    (hsum : ∑ r ∈ neighborFinset Γ.nodes p, (Γ.k - Γ.mult s(p, r)) = Γ.magn p)
    (hd : neighbor? Γ.nodes p d = some q) :
    (omegaStar Γ p).count d = Γ.k - Γ.mult s(p, q) := by
  rw [count_omegaStar_eq_step1DirCap hne hsum d, step1DirCap, hd]

/-- Under the saturated-capacity hypothesis, `builder Γ p` completes node `p` (`magn = 0`). -/
theorem builder_magn_step1 {Γ : NumberedGrid} {p : ℕ × ℕ}
    (hne : (phiFeasible Γ p).Nonempty)
    (hsum : ∑ r ∈ neighborFinset Γ.nodes p, (Γ.k - Γ.mult s(p, r)) = Γ.magn p) :
    (builder Γ p).magn p = 0 := by
  rw [builder_magn (mem_nodes_of_phiFeasible_nonempty hne)]; simp only [↓reduceIte]
  have hcard : (omegaStar Γ p).card = Γ.magn p := by
    rw [← sum_count_eq_card]
    calc ∑ d : Dir, (omegaStar Γ p).count d
        = ∑ d : Dir, step1DirCap Γ p d :=
          Finset.sum_congr rfl fun d _ ↦ count_omegaStar_eq_step1DirCap hne hsum d
      _ = ∑ r ∈ neighborFinset Γ.nodes p, (Γ.k - Γ.mult s(p, r)) := by
            rw [sum_neighborFinset]; rfl
      _ = Γ.magn p := hsum
  omega

/-- On an initial $k$-grid, if node `p` has magnitude `r * k` where `r = Γ.neighborCount p`,
then `omegaStar Γ p` forms `Γ.k` connections with every neighbor and `builder Γ p` completes
`p`. -/
theorem omegaStar_step1_of_isInitial {Γ : NumberedGrid} {p : ℕ × ℕ}
    (hinit : Γ.IsInitial) (hne : (phiFeasible Γ p).Nonempty)
    (hmagn : Γ.magn p = Γ.neighborCount p * Γ.k) :
    (∀ d q, neighbor? Γ.nodes p d = some q → (omegaStar Γ p).count d = Γ.k) ∧
      (builder Γ p).magn p = 0 := by
  have hmult0 := ((NumberedGrid.isInitial_def Γ).mp hinit).1
  have hsum : ∑ r ∈ neighborFinset Γ.nodes p, (Γ.k - Γ.mult s(p, r)) = Γ.magn p := by
    calc ∑ r ∈ neighborFinset Γ.nodes p, (Γ.k - Γ.mult s(p, r))
        = ∑ _r ∈ neighborFinset Γ.nodes p, Γ.k :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hmult0, Nat.sub_zero]
      _ = Γ.magn p := by rw [Finset.sum_const, smul_eq_mul, ← Γ.neighborCount_def, hmagn]
  exact ⟨fun d q hd ↦ by rw [count_omegaStar_step1 hne hsum hd, hmult0, Nat.sub_zero],
    builder_magn_step1 hne hsum⟩

/-- Forced connections when `q` (along direction `d`) is the unique remaining incomplete neighbor
of `p`: `omegaStar Γ p` sends all `Γ.magn p` connections along `d`. -/
theorem omegaStar_step3 {Γ : NumberedGrid} {p q : ℕ × ℕ} {d : Dir}
    (hne : (phiFeasible Γ p).Nonempty) (hd : neighbor? Γ.nodes p d = some q)
    (hrem : ∀ r ∈ neighborFinset Γ.nodes p, r ≠ q → Γ.magn r = 0) :
    omegaStar Γ p = Multiset.replicate (Γ.magn p) d := by
  have hsingle : ∀ ω ∈ phiFeasible Γ p, ω = Multiset.replicate (Γ.magn p) d := fun ω hω ↦ by
    have hother : ∀ d' : Dir, d' ≠ d → ω.count d' = 0 := fun d' hne_d ↦ by
      cases hnbr : neighbor? Γ.nodes p d' with
      | none => exact count_eq_zero_of_neighbor?_eq_none hω hnbr
      | some r =>
        have hr_ne : r ≠ q := fun heq ↦ hne_d (neighbor?_inj_dir (heq ▸ hnbr) hd)
        have hle := (count_le_of_mem_phiFeasible hω hnbr).2
        rw [hrem r (mem_neighborFinset_iff.mpr ⟨d', hnbr⟩) hr_ne] at hle; omega
    have hcard := (mem_nodePhi_iff.mp
      ((feasibleConfig_iff Γ p ω).mp (mem_phiFeasible_iff.mp hω)).2.1).1
    have hsum := (sum_count_eq_card ω).trans hcard
    rw [Finset.sum_eq_single d (fun d' _ hne_d ↦ hother d' hne_d)
      (fun hd_not ↦ absurd (Finset.mem_univ d) hd_not)] at hsum
    ext d'
    by_cases heq : d' = d
    · subst heq; simp [hsum]
    · rw [hother d' heq, Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h.symm heq]
  obtain ⟨ω₀, hω₀⟩ := id hne
  exact le_antisymm (hsingle ω₀ hω₀ ▸ omegaStar_le_of_mem_phiFeasible hω₀)
    ((le_omegaStar_iff hne).mpr fun ω hω ↦ (hsingle ω hω).ge)

/-- Under the single-incomplete-neighbor hypothesis, `builder Γ p` completes node `p`. -/
theorem builder_magn_step3 {Γ : NumberedGrid} {p q : ℕ × ℕ} {d : Dir}
    (hne : (phiFeasible Γ p).Nonempty) (hd : neighbor? Γ.nodes p d = some q)
    (hrem : ∀ r ∈ neighborFinset Γ.nodes p, r ≠ q → Γ.magn r = 0) :
    (builder Γ p).magn p = 0 := by
  rw [builder_magn (neighbor?_mem hd).1, omegaStar_step3 hne hd hrem]; simp

/-- Forced connections when `p` has only a single neighbor `q` (along direction `d`):
`omegaStar Γ p` sends all `Γ.magn p` connections along `d`. -/
theorem omegaStar_step2 {Γ : NumberedGrid} {p q : ℕ × ℕ} {d : Dir}
    (hne : (phiFeasible Γ p).Nonempty) (hd : neighbor? Γ.nodes p d = some q)
    (hone : Γ.neighborCount p = 1) :
    omegaStar Γ p = Multiset.replicate (Γ.magn p) d := by
  refine omegaStar_step3 hne hd fun r hr hrq ↦ ?_
  have hq : q ∈ neighborFinset Γ.nodes p := mem_neighborFinset_iff.mpr ⟨d, hd⟩
  have hsub : ({r, q} : Finset (ℕ × ℕ)) ⊆ neighborFinset Γ.nodes p := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxq
    · exact hr
    · exact Finset.mem_singleton.mp hxq ▸ hq
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hrq, ← Γ.neighborCount_def, hone] at hcard; omega

/-- When `p` has only a single neighbor `q`, `builder Γ p` completes node `p` (`magn = 0`). -/
theorem builder_magn_step2 {Γ : NumberedGrid} {p q : ℕ × ℕ} {d : Dir}
    (hne : (phiFeasible Γ p).Nonempty) (hd : neighbor? Γ.nodes p d = some q)
    (hone : Γ.neighborCount p = 1) :
    (builder Γ p).magn p = 0 := by
  rw [builder_magn (neighbor?_mem hd).1, omegaStar_step2 hne hd hone]; simp

/-! ### The $\tau$ Algorithm (`TauStep`, `TauReach`, and Executable `tau`) -/

/-- One builder step of the $\tau$ algorithm at some node `p ∈ Γ.nodes`. -/
def TauStep (Γ Γ' : NumberedGrid) : Prop := ∃ p ∈ Γ.nodes, Γ' = builder Γ p

/-- Characterization of `TauStep`. -/
theorem tauStep_iff (Γ Γ' : NumberedGrid) :
    TauStep Γ Γ' ↔ ∃ p ∈ Γ.nodes, Γ' = builder Γ p := Iff.rfl

/-- Reflexive-transitive closure of `TauStep` representing multi-step $\tau$ derivations. -/
def TauReach : NumberedGrid → NumberedGrid → Prop := Relation.ReflTransGen TauStep

/-- Definitional unfolding of `TauReach`. -/
theorem tauReach_def : TauReach = Relation.ReflTransGen TauStep := by rfl

namespace TauReach

/-- Reflexivity of `TauReach`. -/
theorem refl (Γ : NumberedGrid) : TauReach Γ Γ := Relation.ReflTransGen.refl

/-- Single `TauStep` embeds into `TauReach`. -/
theorem single {Γ Γ' : NumberedGrid} (h : TauStep Γ Γ') : TauReach Γ Γ' :=
  Relation.ReflTransGen.single h

/-- Single `builder` step at `p ∈ Γ.nodes` embeds into `TauReach`. -/
theorem step_builder {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∈ Γ.nodes) :
    TauReach Γ (builder Γ p) := single ⟨p, hp, rfl⟩

/-- Appending a `TauStep` on the right of `TauReach`. -/
theorem tail {Γ₁ Γ₂ Γ₃ : NumberedGrid} (h₁ : TauReach Γ₁ Γ₂) (h₂ : TauStep Γ₂ Γ₃) :
    TauReach Γ₁ Γ₃ := Relation.ReflTransGen.tail h₁ h₂

/-- Prepending a `TauStep` on the left of `TauReach`. -/
theorem head {Γ₁ Γ₂ Γ₃ : NumberedGrid} (h₁ : TauStep Γ₁ Γ₂) (h₂ : TauReach Γ₂ Γ₃) :
    TauReach Γ₁ Γ₃ := Relation.ReflTransGen.head h₁ h₂

/-- Transitivity of `TauReach`. -/
theorem trans {Γ₁ Γ₂ Γ₃ : NumberedGrid} (h₁ : TauReach Γ₁ Γ₂) (h₂ : TauReach Γ₂ Γ₃) :
    TauReach Γ₁ Γ₃ := Relation.ReflTransGen.trans h₁ h₂

/-- `TauReach` preserves the capacity parameter `k`. -/
theorem k_eq {Γ Γ' : NumberedGrid} (h : TauReach Γ Γ') : Γ'.k = Γ.k := by
  induction h with
  | refl => rfl
  | @tail b _ _ hbc ih => rcases hbc with ⟨p, _, rfl⟩; exact (builder_k b p).trans ih

/-- `TauReach` preserves the node set `nodes`. -/
theorem nodes_eq {Γ Γ' : NumberedGrid} (h : TauReach Γ Γ') : Γ'.nodes = Γ.nodes := by
  induction h with
  | refl => rfl
  | @tail b _ _ hbc ih => rcases hbc with ⟨p, _, rfl⟩; exact (builder_nodes b p).trans ih

/-- Edge multiplicities increase monotonically along `TauReach`. -/
theorem mult_le {Γ Γ' : NumberedGrid} (h : TauReach Γ Γ') (e : Sym2 (ℕ × ℕ)) :
    Γ.mult e ≤ Γ'.mult e := by
  induction h with
  | refl => exact le_rfl
  | @tail b _ _ hbc ih => rcases hbc with ⟨p, _, rfl⟩; exact ih.trans (mult_le_builder b p e)

/-- Node magnitudes decrease monotonically along `TauReach`. -/
theorem magn_le {Γ Γ' : NumberedGrid} (h : TauReach Γ Γ') (u : ℕ × ℕ) :
    Γ'.magn u ≤ Γ.magn u := by
  induction h with
  | refl => exact le_rfl
  | @tail b _ _ hbc ih => rcases hbc with ⟨p, _, rfl⟩; exact (magn_builder_le b p u).trans ih

/-- `incidenceCount u + magn u` is invariant along `TauReach` at every vertex `u`. -/
theorem incidenceCount_add_magn_eq {Γ Γ' : NumberedGrid} (h : TauReach Γ Γ') (u : ℕ × ℕ) :
    Γ'.toGraph.incidenceCount u + Γ'.magn u = Γ.toGraph.incidenceCount u + Γ.magn u := by
  induction h with
  | refl => rfl
  | @tail b _ _ hbc ih =>
    rcases hbc with ⟨p, hp, rfl⟩; exact (incidenceCount_add_magn_builder hp u).trans ih

/-- Every solution `S` of `Γ` remains a solution of any reachable grid `Γ'`. -/
theorem solves_of_solves {S Γ Γ' : NumberedGrid} (h : TauReach Γ Γ') (hS : S.Solves Γ) :
    S.Solves Γ' := by
  induction h with
  | refl => exact hS
  | @tail b _ _ hbc ih => rcases hbc with ⟨p, hp, rfl⟩; exact solves_builder_of_solves ih hp

/-- Along `TauReach Γ Γ'`, `Γ'` solves `Γ` if and only if `Γ'` is in a solved state `IsSolved`. -/
theorem solves_iff_isSolved {Γ Γ' : NumberedGrid} (h : TauReach Γ Γ') :
    Γ'.Solves Γ ↔ Γ'.IsSolved := by
  rw [NumberedGrid.solves_iff, NumberedGrid.isSolved_def]
  refine ⟨fun ⟨_, _, _, hm, _, hnc, hconn⟩ ↦ ⟨fun p hp ↦ hm p (h.nodes_eq ▸ hp), hnc, hconn⟩,
    fun ⟨hm, hnc, hconn⟩ ↦ ⟨h.k_eq, h.nodes_eq, h.mult_le, fun p hp ↦ hm p (h.nodes_eq.symm ▸ hp),
      fun p hp ↦ ?_, hnc, hconn⟩⟩
  have hinc := h.incidenceCount_add_magn_eq p
  rw [hm p (h.nodes_eq.symm ▸ hp), add_zero] at hinc; exact hinc

end TauReach

/-- Node priority tier (`0` to `3`) encoding Steps 1–4 of the $\tau$ algorithm. -/
def tauNodeTier (Γ : NumberedGrid) (p : ℕ × ℕ) : ℕ :=
  if 0 < Γ.magn p ∧ Γ.magn p = Γ.neighborCount p * Γ.k then 0
  else if 0 < Γ.magn p ∧ Γ.neighborCount p = 1 then 1
  else if 0 < Γ.magn p ∧ ((neighborFinset Γ.nodes p).filter fun q ↦ 0 < Γ.magn q).card = 1 then 2
  else 3

/-- Definitional unfolding of `tauNodeTier`. -/
theorem tauNodeTier_def (Γ : NumberedGrid) (p : ℕ × ℕ) :
    tauNodeTier Γ p =
      if 0 < Γ.magn p ∧ Γ.magn p = Γ.neighborCount p * Γ.k then 0
      else if 0 < Γ.magn p ∧ Γ.neighborCount p = 1 then 1
      else if 0 < Γ.magn p ∧
          ((neighborFinset Γ.nodes p).filter fun q ↦ 0 < Γ.magn q).card = 1 then 2
      else 3 := by rfl

/-- Lexicographic priority-key type `(tier, neighborCount, midProximity, x, y)`. -/
abbrev TauPriorityKey : Type := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- Lexicographic priority key of `p` in `Γ`: orders by `tauNodeTier`, then fewest neighbors,
then largest distance of `Γ.magn p` from `(Γ.neighborCount p * Γ.k) / 2`, then coordinates. -/
def tauPriorityKey (Γ : NumberedGrid) (p : ℕ × ℕ) : TauPriorityKey :=
  let rk := Γ.neighborCount p * Γ.k
  let midProx := rk - Int.natAbs (2 * (Γ.magn p : ℤ) - (rk : ℤ))
  toLex (tauNodeTier Γ p, toLex (Γ.neighborCount p, toLex (midProx, toLex (p.1, p.2))))

/-- Definitional unfolding of `tauPriorityKey`. -/
theorem tauPriorityKey_def (Γ : NumberedGrid) (p : ℕ × ℕ) :
    tauPriorityKey Γ p =
      let rk := Γ.neighborCount p * Γ.k
      let midProx := rk - Int.natAbs (2 * (Γ.magn p : ℤ) - (rk : ℤ))
      toLex (tauNodeTier Γ p, toLex (Γ.neighborCount p, toLex (midProx, toLex (p.1, p.2)))) :=
  by rfl

private def decodeTauPriorityKey (x : TauPriorityKey) : ℕ × ℕ :=
  ofLex (ofLex (ofLex (ofLex x).2).2).2

private theorem decode_tauPriorityKey (Γ : NumberedGrid) (p : ℕ × ℕ) :
    decodeTauPriorityKey (tauPriorityKey Γ p) = p := rfl

/-- Active nodes in `Γ` having nonempty guaranteed connections `omegaStar Γ p ≠ 0`. -/
def tauActiveNodes (Γ : NumberedGrid) : Finset (ℕ × ℕ) :=
  Γ.nodes.filter fun p ↦ omegaStar Γ p ≠ 0

/-- Definitional unfolding of `tauActiveNodes`. -/
theorem tauActiveNodes_def (Γ : NumberedGrid) :
    tauActiveNodes Γ = Γ.nodes.filter fun p ↦ omegaStar Γ p ≠ 0 := by rfl

/-- Membership characterization for `tauActiveNodes`. -/
@[simp] theorem mem_tauActiveNodes_iff {Γ : NumberedGrid} {p : ℕ × ℕ} :
    p ∈ tauActiveNodes Γ ↔ p ∈ Γ.nodes ∧ omegaStar Γ p ≠ 0 := Finset.mem_filter

/-- Deterministic selector picking the node in `tauActiveNodes Γ` minimizing `tauPriorityKey`. -/
def tauSelectNode (Γ : NumberedGrid) (h : (tauActiveNodes Γ).Nonempty) : ℕ × ℕ :=
  decodeTauPriorityKey (((tauActiveNodes Γ).image (tauPriorityKey Γ)).min' (h.image _))

/-- The node chosen by `tauSelectNode` belongs to `tauActiveNodes Γ` and minimizes
`tauPriorityKey` across `tauActiveNodes Γ`. -/
theorem tauSelectNode_spec {Γ : NumberedGrid} (h : (tauActiveNodes Γ).Nonempty) :
    tauSelectNode Γ h ∈ tauActiveNodes Γ ∧
      ∀ q ∈ tauActiveNodes Γ, tauPriorityKey Γ (tauSelectNode Γ h) ≤ tauPriorityKey Γ q := by
  let s := (tauActiveNodes Γ).image (tauPriorityKey Γ)
  have hs : s.Nonempty := h.image (tauPriorityKey Γ)
  obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  have hsel : tauSelectNode Γ h = p := by
    change decodeTauPriorityKey (s.min' hs) = p; rw [← hp_eq, decode_tauPriorityKey]
  refine ⟨hsel ▸ hp, fun q hq ↦ ?_⟩
  rw [hsel, hp_eq]; exact Finset.min'_le s (tauPriorityKey Γ q) (Finset.mem_image_of_mem _ hq)

/-- Executable $\tau$ algorithm: iteratively applies `builder` to the highest-priority node with
`omegaStar Γ p ≠ 0` until either all magnitudes vanish or no guaranteed connections remain. -/
def tau (Γ : NumberedGrid) : NumberedGrid :=
  if h : (tauActiveNodes Γ).Nonempty then tau (builder Γ (tauSelectNode Γ h)) else Γ
termination_by ∑ u ∈ Γ.nodes, Γ.magn u
decreasing_by
  have hmem := mem_tauActiveNodes_iff.mp (tauSelectNode_spec h).1
  simpa only [builder_nodes] using sum_magn_builder_lt hmem.1 hmem.2

/-- One-step unfolding equation of `tau`. -/
theorem tau_def (Γ : NumberedGrid) :
    tau Γ =
      if h : (tauActiveNodes Γ).Nonempty then tau (builder Γ (tauSelectNode Γ h)) else Γ := by
  rw [tau]

/-- Executing `tau Γ` produces a grid reachable from `Γ` via `TauReach`. -/
theorem tauReach_tau (Γ : NumberedGrid) : TauReach Γ (tau Γ) := by
  induction hsum : ∑ u ∈ Γ.nodes, Γ.magn u using Nat.strong_induction_on generalizing Γ with
  | ind n ih =>
    rw [tau_def]; split_ifs with hact
    · have hmem := mem_tauActiveNodes_iff.mp (tauSelectNode_spec hact).1
      exact (TauReach.step_builder hmem.1).trans
        (ih _ (hsum ▸ sum_magn_builder_lt hmem.1 hmem.2) _ rfl)
    · exact TauReach.refl Γ

/-- `tau` preserves the capacity parameter `k`. -/
@[simp] theorem tau_k (Γ : NumberedGrid) : (tau Γ).k = Γ.k := (tauReach_tau Γ).k_eq

/-- `tau` preserves the node set `nodes`. -/
@[simp] theorem tau_nodes (Γ : NumberedGrid) : (tau Γ).nodes = Γ.nodes :=
  (tauReach_tau Γ).nodes_eq

/-- When `tau` halts, no node in `Γ.nodes` has any remaining guaranteed connections. -/
theorem forall_omegaStar_tau_eq_zero (Γ : NumberedGrid) :
    ∀ p ∈ Γ.nodes, omegaStar (tau Γ) p = 0 := by
  have hempty : tauActiveNodes (tau Γ) = ∅ := by
    induction hsum : ∑ u ∈ Γ.nodes, Γ.magn u using Nat.strong_induction_on generalizing Γ with
    | ind n ih =>
      rw [tau_def]; split_ifs with hact
      · have hmem := mem_tauActiveNodes_iff.mp (tauSelectNode_spec hact).1
        exact ih _ (hsum ▸ sum_magn_builder_lt hmem.1 hmem.2) _ rfl
      · exact Finset.not_nonempty_iff_eq_empty.mp hact
  intro p hp; by_contra hne
  have hmem := mem_tauActiveNodes_iff.mpr ⟨(tau_nodes Γ).symm ▸ hp, hne⟩
  rw [hempty] at hmem; exact Finset.notMem_empty p hmem

/-- Halting dichotomy of `tau`: upon termination, either every node in `Γ.nodes` has remaining
magnitude `0`, or every node with positive remaining magnitude has `omegaStar (tau Γ) p = 0`. -/
theorem tau_halting (Γ : NumberedGrid) :
    (∀ p ∈ Γ.nodes, (tau Γ).magn p = 0) ∨
      (∀ p ∈ Γ.nodes, 0 < (tau Γ).magn p → omegaStar (tau Γ) p = 0) :=
  Or.inr fun p hp _ ↦ forall_omegaStar_tau_eq_zero Γ p hp

/-- If `omegaStar Γ p = 0` for every `p ∈ Γ.nodes`, then `tau` halts immediately (`tau Γ = Γ`). -/
theorem tau_eq_self_of_forall_omegaStar_eq_zero {Γ : NumberedGrid}
    (h : ∀ p ∈ Γ.nodes, omegaStar Γ p = 0) : tau Γ = Γ := by
  have hnot : ¬ (tauActiveNodes Γ).Nonempty := fun ⟨p, hp⟩ ↦
    (mem_tauActiveNodes_iff.mp hp).2 (h p (mem_tauActiveNodes_iff.mp hp).1)
  rw [tau_def]; simp [hnot]

/-- Idempotence of `tau`. -/
@[simp] theorem tau_idem (Γ : NumberedGrid) : tau (tau Γ) = tau Γ :=
  tau_eq_self_of_forall_omegaStar_eq_zero fun p hp ↦
    forall_omegaStar_tau_eq_zero Γ p ((tau_nodes Γ) ▸ hp)

/-- `(tau Γ).Solves Γ` holds if and only if `tau Γ` is in a solved state `IsSolved`. -/
theorem tau_solves_iff_isSolved (Γ : NumberedGrid) :
    (tau Γ).Solves Γ ↔ (tau Γ).IsSolved := (tauReach_tau Γ).solves_iff_isSolved

/-! ### Main Theorem: Uniqueness of Solutions Found by $\tau$ -/

/-- Any completed grid (`magn = 0` on `nodes`) is equal to every grid `S` solving it. -/
theorem eq_of_solves_of_magn_zero {S Γ : NumberedGrid} (hS : S.Solves Γ)
    (hzero : ∀ u ∈ Γ.nodes, Γ.magn u = 0) : S = Γ := by
  obtain ⟨hSk, hSn, _, hSm, _, _, _⟩ := (NumberedGrid.solves_iff S Γ).mp hS
  refine NumberedGrid.ext hSk hSn (funext fun x ↦ ?_) (funext fun x ↦ ?_)
  · by_cases hx : x ∈ Γ.nodes
    · rw [hSm x hx, hzero x hx]
    · rw [S.magn_support x fun hmem ↦ hx (hSn ▸ hmem), Γ.magn_support x hx]
  · refine Sym2.ind (fun u v ↦ ?_) x
    by_cases hu : u ∈ Γ.nodes
    · exact mult_eq_of_solves_of_magn_zero hS hu (hzero u hu) v
    · have hS0 : S.mult s(u, v) = 0 := by
        by_contra hne; exact hu (hSn ▸ (S.mult_support u v hne).1)
      have hG0 : Γ.mult s(u, v) = 0 := by
        by_contra hne; exact hu (Γ.mult_support u v hne).1
      rw [hS0, hG0]

/-- If `TauReach Γ Γ'` reaches a grid `Γ'` with all magnitudes `0`, then every solution `S` of `Γ`
must equal `Γ'`. -/
theorem eq_of_tauReach_of_magn_zero_of_solves {Γ Γ' S : NumberedGrid}
    (hreach : TauReach Γ Γ') (hzero : ∀ u ∈ Γ'.nodes, Γ'.magn u = 0) (hS : S.Solves Γ) :
    S = Γ' :=
  eq_of_solves_of_magn_zero (hreach.solves_of_solves hS) hzero

/-- If a $\tau$-reachable grid `Γ'` solves `Γ`, then `Γ` is uniquely solved. -/
theorem isUniquelySolved_of_tauReach_solves {Γ Γ' : NumberedGrid}
    (hreach : TauReach Γ Γ') (hsol : Γ'.Solves Γ) : Γ.IsUniquelySolved := by
  rw [NumberedGrid.isUniquelySolved_iff]
  have hzero : ∀ u ∈ Γ'.nodes, Γ'.magn u = 0 := fun u hu ↦
    ((NumberedGrid.solves_iff Γ' Γ).mp hsol).2.2.2.1 u (hreach.nodes_eq ▸ hu)
  exact ⟨Γ', hsol, fun S hS ↦ eq_of_tauReach_of_magn_zero_of_solves hreach hzero hS⟩

/-- Main theorem: if `tau Γ` solves `Γ`, then `Γ` is uniquely solved. -/
theorem isUniquelySolved_of_tau_solves {Γ : NumberedGrid}
    (h : (tau Γ).Solves Γ) : Γ.IsUniquelySolved :=
  isUniquelySolved_of_tauReach_solves (tauReach_tau Γ) h

/-- Equivalent form: if `tau Γ` is a solved grid (`IsSolved`), then `Γ` is uniquely solved. -/
theorem isUniquelySolved_of_tau_isSolved {Γ : NumberedGrid}
    (h : (tau Γ).IsSolved) : Γ.IsUniquelySolved :=
  isUniquelySolved_of_tau_solves ((tau_solves_iff_isSolved Γ).mpr h)

/-! ### Worked Demonstration Puzzle: $5 \times 5$ Expert $2$-Grid (`fig:TauEx`) -/

/-- Node set of the 17-node $5 \times 5$ Expert $2$-grid demonstration puzzle. -/
def tauExNodes : Finset (ℕ × ℕ) :=
  {(1, 4), (2, 4), (3, 4), (4, 4), (0, 3), (3, 3), (0, 2), (2, 2), (3, 2), (4, 2),
   (0, 1), (1, 1), (4, 1), (1, 0), (2, 0), (3, 0), (4, 0)}

/-- Definitional unfolding of `tauExNodes`. -/
theorem tauExNodes_def :
    tauExNodes =
      {(1, 4), (2, 4), (3, 4), (4, 4), (0, 3), (3, 3), (0, 2), (2, 2), (3, 2), (4, 2),
       (0, 1), (1, 1), (4, 1), (1, 0), (2, 0), (3, 0), (4, 0)} := by rfl

/-- Initial node magnitudes of the $5 \times 5$ Expert $2$-grid demonstration puzzle. -/
def tauExMagn : ℕ × ℕ → ℕ
  | (1, 4) => 1
  | (2, 4) | (4, 4) | (0, 3) | (1, 1) | (1, 0) => 2
  | (3, 4) | (3, 3) | (0, 1) | (4, 1) | (2, 0) | (3, 0) | (4, 0) => 3
  | (4, 2) => 5
  | (0, 2) | (3, 2) => 6
  | (2, 2) => 7
  | _ => 0

/-- Initial numbered $2$-grid of the $5 \times 5$ Expert demonstration puzzle. -/
def tauExGrid : NumberedGrid where
  k := 2
  k_pos := Nat.zero_lt_two
  nodes := tauExNodes
  magn := tauExMagn
  magn_support := by
    rintro ⟨_ | _ | _ | _ | _ | x, _ | _ | _ | _ | _ | y⟩ h <;>
      first | rfl | exact absurd (by decide) h
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 2
  mult_support := fun _ _ h ↦ absurd rfl h

/-- `tauExGrid` is a valid initial $2$-grid. -/
theorem tauExGrid_isInitial : tauExGrid.IsInitial := by
  rw [NumberedGrid.isInitial_def]; exact ⟨fun _ ↦ rfl, by decide⟩

private def tauExRawMult : ℕ × ℕ → ℕ × ℕ → ℕ
  | (0, 1), (1, 1) | (1, 0), (1, 1) | (1, 0), (2, 0) | (1, 4), (2, 4) | (2, 2), (2, 4)
  | (3, 0), (3, 2) | (3, 2), (3, 3) | (3, 4), (4, 4) | (4, 0), (4, 1) | (4, 2), (4, 4) => 1
  | (0, 1), (0, 2) | (0, 2), (0, 3) | (0, 2), (2, 2) | (2, 0), (2, 2) | (2, 2), (3, 2)
  | (3, 0), (4, 0) | (3, 2), (4, 2) | (3, 3), (3, 4) | (4, 1), (4, 2) => 2
  | _, _ => 0

private theorem tauExRawMult_spec {u v : ℕ × ℕ} (h : tauExRawMult u v ≠ 0) :
    tauExRawMult u v ≤ 2 ∧ tauExRawMult v u = 0 ∧
      u ∈ tauExNodes ∧ v ∈ tauExNodes ∧ AreNeighbors tauExNodes u v := by
  unfold tauExRawMult at h; split at h <;> first | exact absurd rfl h | decide

/-- Edge-multiplicity function of the completed solution to `tauExGrid`. -/
def tauExSolMult : Sym2 (ℕ × ℕ) → ℕ :=
  Sym2.lift ⟨fun u v ↦ tauExRawMult u v + tauExRawMult v u, fun _ _ ↦ add_comm _ _⟩

/-- Explicit completed $2$-grid solving `tauExGrid`. -/
def tauExSolution : NumberedGrid where
  k := 2
  k_pos := Nat.zero_lt_two
  nodes := tauExNodes
  magn := fun _ ↦ 0
  magn_support := fun _ _ ↦ rfl
  mult := tauExSolMult
  mult_le_k := Sym2.ind fun u v ↦ by
    change tauExRawMult u v + tauExRawMult v u ≤ 2
    by_cases h1 : tauExRawMult u v = 0
    · by_cases h2 : tauExRawMult v u = 0 <;> [omega; (have := tauExRawMult_spec h2; omega)]
    · have := tauExRawMult_spec h1; omega
  mult_support := fun u v hne ↦ by
    change tauExRawMult u v + tauExRawMult v u ≠ 0 at hne
    by_cases h1 : tauExRawMult u v ≠ 0
    · obtain ⟨_, _, hu, hv, hadj⟩ := tauExRawMult_spec h1; exact ⟨hu, hv, hadj⟩
    · push Not at h1; rw [h1, zero_add] at hne
      obtain ⟨_, _, hv, hu, hadj⟩ := tauExRawMult_spec hne
      exact ⟨hu, hv, areNeighbors_comm.mp hadj⟩

private theorem reachable_of_mult_pos {S : NumberedGrid} {u v : ℕ × ℕ}
    (hm : 0 < S.mult s(u, v)) : S.toGraph.Reachable u v := by
  obtain ⟨hu, hv, hnbr⟩ := S.mult_support u v (Nat.ne_of_gt hm)
  have hne : u ≠ v := fun h ↦ by subst h; exact areNeighbors_irrefl S.nodes u hnbr
  exact (show S.toGraph.IsLink (s(u, v), 0) u v from ⟨hu, hv, hne, rfl, hm⟩).reachable

private theorem connected_of_reachable_from_base {S : NumberedGrid} {x₀ : ℕ × ℕ}
    (hx₀ : x₀ ∈ S.nodes) (hreach : ∀ y ∈ S.nodes, S.toGraph.Reachable x₀ y) :
    S.toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨x₀, hx₀⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩

private def tauExRawPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (1, 1)), ((1, 0), (1, 1)), ((1, 0), (2, 0)), ((1, 4), (2, 4)), ((2, 2), (2, 4)),
   ((3, 0), (3, 2)), ((3, 2), (3, 3)), ((3, 4), (4, 4)), ((4, 0), (4, 1)), ((4, 2), (4, 4)),
   ((0, 1), (0, 2)), ((0, 2), (0, 3)), ((0, 2), (2, 2)), ((2, 0), (2, 2)), ((2, 2), (3, 2)),
   ((3, 0), (4, 0)), ((3, 2), (4, 2)), ((3, 3), (3, 4)), ((4, 1), (4, 2))]

private theorem mem_tauExRawPairs {u v : ℕ × ℕ} (h : tauExRawMult u v ≠ 0) :
    (u, v) ∈ tauExRawPairs := by
  unfold tauExRawMult at h; split at h <;> first | exact absurd rfl h | decide

private theorem tauExSolution_isNonCrossing : tauExSolution.IsNonCrossing := by
  rw [NumberedGrid.isNonCrossing_def]
  have hnc : ∀ e₁ ∈ tauExRawPairs, ∀ e₂ ∈ tauExRawPairs,
      ¬ EdgesCross e₁.1 e₁.2 e₂.1 e₂.2 := by decide
  have mem_or : ∀ {u v}, 0 < tauExSolution.mult s(u, v) →
      (u, v) ∈ tauExRawPairs ∨ (v, u) ∈ tauExRawPairs := fun {u v} hm ↦ by
    change 0 < tauExRawMult u v + tauExRawMult v u at hm
    by_cases h1 : tauExRawMult u v ≠ 0
    · exact Or.inl (mem_tauExRawPairs h1)
    · exact Or.inr (mem_tauExRawPairs (by omega))
  intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcr
  rcases mem_or hm₁ with h1 | h1 <;> rcases mem_or hm₂ with h2 | h2
  · exact hnc _ h1 _ h2 hcr
  · exact hnc _ h1 _ h2 ((edgesCross_swap_right _ _ _ _).mp hcr)
  · exact hnc _ h1 _ h2 ((edgesCross_swap_left _ _ _ _).mp hcr)
  · exact hnc _ h1 _ h2
      ((edgesCross_swap_right _ _ _ _).mp ((edgesCross_swap_left _ _ _ _).mp hcr))

/-- `tauExSolution` is a valid solution to `tauExGrid`. -/
theorem tauExSolution_solves : tauExSolution.Solves tauExGrid := by
  rw [NumberedGrid.solves_iff]
  refine ⟨rfl, rfl, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, ?_,
    tauExSolution_isNonCrossing, ?_⟩
  · intro p hp
    rw [tauExSolution.incidenceCount_toGraph_eq_sum_neighbors p,
      tauExGrid.incidenceCount_toGraph_eq_sum_neighbors p]
    have hzero : ∑ q ∈ neighborFinset tauExGrid.nodes p, tauExGrid.mult s(p, q) = 0 := by
      simp [tauExGrid]
    rw [hzero, zero_add]; revert p hp; decide
  · refine connected_of_reachable_from_base (x₀ := (0, 2)) (by decide) ?_
    have r03 := reachable_of_mult_pos (S := tauExSolution) (u := (0, 2)) (v := (0, 3)) (by decide)
    have r01 := reachable_of_mult_pos (S := tauExSolution) (u := (0, 2)) (v := (0, 1)) (by decide)
    have r11 := r01.trans (reachable_of_mult_pos (v := (1, 1)) (by decide))
    have r10 := r11.trans (reachable_of_mult_pos (v := (1, 0)) (by decide))
    have r20 := r10.trans (reachable_of_mult_pos (v := (2, 0)) (by decide))
    have r22 := reachable_of_mult_pos (S := tauExSolution) (u := (0, 2)) (v := (2, 2)) (by decide)
    have r24 := r22.trans (reachable_of_mult_pos (v := (2, 4)) (by decide))
    have r14 := r24.trans (reachable_of_mult_pos (v := (1, 4)) (by decide))
    have r32 := r22.trans (reachable_of_mult_pos (v := (3, 2)) (by decide))
    have r30 := r32.trans (reachable_of_mult_pos (v := (3, 0)) (by decide))
    have r40 := r30.trans (reachable_of_mult_pos (v := (4, 0)) (by decide))
    have r41 := r40.trans (reachable_of_mult_pos (v := (4, 1)) (by decide))
    have r42 := r32.trans (reachable_of_mult_pos (v := (4, 2)) (by decide))
    have r44 := r42.trans (reachable_of_mult_pos (v := (4, 4)) (by decide))
    have r34 := r44.trans (reachable_of_mult_pos (v := (3, 4)) (by decide))
    have r33 := r32.trans (reachable_of_mult_pos (v := (3, 3)) (by decide))
    intro y hy
    simp only [tauExSolution, tauExNodes, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [r14, r24, r34, r44, r03, r33,
      Graph.Reachable.refl (show (0, 2) ∈ tauExNodes by decide),
      r22, r32, r42, r01, r11, r41, r10, r20, r30, r40]

private def tauExNodeList : List (ℕ × ℕ) :=
  [(1, 4), (2, 4), (3, 4), (4, 4), (0, 3), (3, 3), (0, 2), (2, 2), (3, 2), (4, 2),
   (0, 1), (1, 1), (4, 1), (1, 0), (2, 0), (3, 0), (4, 0)]

private theorem mem_tauExNodes_iff_list (u : ℕ × ℕ) : u ∈ tauExNodes ↔ u ∈ tauExNodeList := by
  have h1 : ∀ x ∈ tauExNodes, x ∈ tauExNodeList := by decide
  have h2 : ∀ x ∈ tauExNodeList, x ∈ tauExNodes := by decide
  exact ⟨h1 u, h2 u⟩

private def tauExNbrTuple : ℕ × ℕ →
    Option (ℕ × ℕ) × Option (ℕ × ℕ) × Option (ℕ × ℕ) × Option (ℕ × ℕ)
  | (0, 1) => (some (0, 2), some (1, 1), none, none)
  | (0, 2) => (some (0, 3), some (2, 2), some (0, 1), none)
  | (0, 3) => (none, some (3, 3), some (0, 2), none)
  | (1, 0) => (some (1, 1), some (2, 0), none, none)
  | (1, 1) => (some (1, 4), some (4, 1), some (1, 0), some (0, 1))
  | (1, 4) => (none, some (2, 4), some (1, 1), none)
  | (2, 0) => (some (2, 2), some (3, 0), none, some (1, 0))
  | (2, 2) => (some (2, 4), some (3, 2), some (2, 0), some (0, 2))
  | (2, 4) => (none, some (3, 4), some (2, 2), some (1, 4))
  | (3, 0) => (some (3, 2), some (4, 0), none, some (2, 0))
  | (3, 2) => (some (3, 3), some (4, 2), some (3, 0), some (2, 2))
  | (3, 3) => (some (3, 4), none, some (3, 2), some (0, 3))
  | (3, 4) => (none, some (4, 4), some (3, 3), some (2, 4))
  | (4, 0) => (some (4, 1), none, none, some (3, 0))
  | (4, 1) => (some (4, 2), none, some (4, 0), some (1, 1))
  | (4, 2) => (some (4, 4), none, some (4, 1), some (3, 2))
  | (4, 4) => (none, none, some (4, 2), some (3, 4))
  | _ => (none, none, none, none)

private def tauExNbr? (p : ℕ × ℕ) : Dir → Option (ℕ × ℕ)
  | .top => (tauExNbrTuple p).1
  | .right => (tauExNbrTuple p).2.1
  | .bottom => (tauExNbrTuple p).2.2.1
  | .left => (tauExNbrTuple p).2.2.2

private theorem tauExNbr?_eq (p : ℕ × ℕ) (d : Dir) :
    tauExNbr? p d = neighbor? tauExNodes p d := by
  by_cases hp : p ∈ tauExNodes
  · have hmem : ∀ q ∈ tauExNodeList, ∀ d' : Dir, tauExNbr? q d' = neighbor? tauExNodes q d' := by
      decide
    exact hmem p ((mem_tauExNodes_iff_list p).mp hp) d
  · have hnone : neighbor? tauExNodes p d = none := by
      cases h : neighbor? tauExNodes p d with
      | none => rfl
      | some q => exact absurd (neighbor?_mem h).1 hp
    have h2 : tauExNbrTuple p = (none, none, none, none) := by
      rcases p with ⟨_ | _ | _ | _ | _ | x, _ | _ | _ | _ | _ | y⟩ <;>
        first | rfl | exact absurd (by decide) hp
    cases d <;> simp [tauExNbr?, h2, hnone]

private def optBit : Option (ℕ × ℕ) → ℕ | some _ => 1 | none => 0
private def incBit (m : ℕ × ℕ → ℕ) : Option (ℕ × ℕ) → ℕ
  | some q => if 0 < m q then 1 else 0 | none => 0

private def fastNbrCount (p : ℕ × ℕ) : ℕ :=
  let t := tauExNbrTuple p
  optBit t.1 + optBit t.2.1 + optBit t.2.2.1 + optBit t.2.2.2

private def fastIncCount (m : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  let t := tauExNbrTuple p
  incBit m t.1 + incBit m t.2.1 + incBit m t.2.2.1 + incBit m t.2.2.2

private theorem fastNbrCount_eq (p : ℕ × ℕ) :
    fastNbrCount p = (neighborFinset tauExNodes p).card := by
  symm
  calc (neighborFinset tauExNodes p).card
      = ∑ _q ∈ neighborFinset tauExNodes p, 1 := Finset.card_eq_sum_ones _
    _ = ∑ d : Dir, optBit (neighbor? tauExNodes p d) := by
          rw [sum_neighborFinset]; refine Finset.sum_congr rfl fun d _ ↦ ?_
          cases neighbor? tauExNodes p d <;> rfl
    _ = fastNbrCount p := by
          rw [sum_dir_univ]; simp only [← tauExNbr?_eq, tauExNbr?, fastNbrCount]

private theorem fastIncCount_eq (m : ℕ × ℕ → ℕ) (p : ℕ × ℕ) :
    fastIncCount m p = ((neighborFinset tauExNodes p).filter fun q ↦ 0 < m q).card := by
  symm
  calc ((neighborFinset tauExNodes p).filter fun q ↦ 0 < m q).card
      = ∑ q ∈ neighborFinset tauExNodes p, (if 0 < m q then 1 else 0) := Finset.card_filter _ _
    _ = ∑ d : Dir, incBit m (neighbor? tauExNodes p d) := by
          rw [sum_neighborFinset]; refine Finset.sum_congr rfl fun d _ ↦ ?_
          cases neighbor? tauExNodes p d <;> rfl
    _ = fastIncCount m p := by
          rw [sum_dir_univ]; simp only [← tauExNbr?_eq, tauExNbr?, fastIncCount]

private abbrev Cfg4 : Type := ℕ × ℕ × ℕ × ℕ

private def cfgGet (c : Cfg4) : Dir → ℕ
  | .top => c.1 | .right => c.2.1 | .bottom => c.2.2.1 | .left => c.2.2.2

private def cfgCard (c : Cfg4) : ℕ := c.1 + c.2.1 + c.2.2.1 + c.2.2.2

private def cfgMs (c : Cfg4) : Multiset Dir :=
  dirMultisetOfCounts c.1 c.2.1 c.2.2.1 c.2.2.2

private theorem count_cfgMs (c : Cfg4) (d : Dir) : (cfgMs c).count d = cfgGet c d := by
  cases d <;> simp [cfgMs, cfgGet]

private theorem card_cfgMs (c : Cfg4) : (cfgMs c).card = cfgCard c :=
  card_dirMultisetOfCounts c.1 c.2.1 c.2.2.1 c.2.2.2

private theorem not_edgesCross_self_left (p q₁ q₂ : ℕ × ℕ) : ¬ EdgesCross p q₁ p q₂ := by
  rintro (⟨_, _, hlo, hhi, _, _⟩ | ⟨_, _, hlo, hhi, _, _⟩) <;> omega

private def fastDirCount (p u : ℕ × ℕ) (c : Cfg4) : ℕ :=
  (if tauExNbr? p .top = some u then c.1 else 0) +
  (if tauExNbr? p .right = some u then c.2.1 else 0) +
  (if tauExNbr? p .bottom = some u then c.2.2.1 else 0) +
  (if tauExNbr? p .left = some u then c.2.2.2 else 0)

private theorem fastDirCount_eq (p u : ℕ × ℕ) (c : Cfg4) :
    fastDirCount p u c = dirCountTo tauExNodes p u (cfgMs c) := by
  rw [dirCountTo_def, sum_dir_univ]
  simp only [fastDirCount, tauExNbr?_eq, count_cfgMs, cfgGet]

private def fastEdgeDir (p : ℕ × ℕ) (c : Cfg4) (e : Sym2 (ℕ × ℕ)) (d : Dir) : ℕ :=
  match tauExNbr? p d with | some q => if e = s(p, q) then cfgGet c d else 0 | none => 0

private theorem fastEdgeDir_eq (p : ℕ × ℕ) (c : Cfg4) (e : Sym2 (ℕ × ℕ)) (d : Dir) :
    fastEdgeDir p c e d =
      match neighbor? tauExNodes p d with
      | some q => if e = s(p, q) then (cfgMs c).count d else 0
      | none => 0 := by
  rw [fastEdgeDir, tauExNbr?_eq, count_cfgMs]

private def fastEdgeDelta (p : ℕ × ℕ) (c : Cfg4) (e : Sym2 (ℕ × ℕ)) : ℕ :=
  fastEdgeDir p c e .top + fastEdgeDir p c e .right +
    fastEdgeDir p c e .bottom + fastEdgeDir p c e .left

private theorem fastEdgeDelta_eq (p : ℕ × ℕ) (c : Cfg4) (e : Sym2 (ℕ × ℕ)) :
    fastEdgeDelta p c e = edgeDelta tauExNodes p (cfgMs c) e := by
  rw [edgeDelta_def, sum_dir_univ, fastEdgeDelta, fastEdgeDir_eq, fastEdgeDir_eq,
    fastEdgeDir_eq, fastEdgeDir_eq]; rfl

private def fastMagn : List ((ℕ × ℕ) × Cfg4) → ℕ × ℕ → ℕ
  | [], u => tauExMagn u
  | (p, c) :: rest, u =>
    if u = p then fastMagn rest u - cfgCard c else fastMagn rest u - fastDirCount p u c

private theorem fastMagn_le (l : List ((ℕ × ℕ) × Cfg4)) (u : ℕ × ℕ) :
    fastMagn l u ≤ tauExMagn u := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => simp only [fastMagn]; split_ifs <;> exact (Nat.sub_le _ _).trans ih

private def fastMultAux : List ((ℕ × ℕ) × Cfg4) → Sym2 (ℕ × ℕ) → ℕ
  | [], _ => 0
  | (p, c) :: rest, e => fastMultAux rest e + fastEdgeDelta p c e

private def fastGrid (l : List ((ℕ × ℕ) × Cfg4)) : NumberedGrid where
  k := 2
  k_pos := Nat.zero_lt_two
  nodes := tauExNodes
  magn := fastMagn l
  magn_support := fun u hu ↦
    Nat.eq_zero_of_le_zero ((fastMagn_le l u).trans (tauExGrid.magn_support u hu).le)
  mult := fun e ↦ min (fastMultAux l e) (tauExSolMult e)
  mult_le_k := fun e ↦ (min_le_right _ _).trans (tauExSolution.mult_le_k e)
  mult_support := fun u v hne ↦
    tauExSolution.mult_support u v fun h0 ↦
      hne (by change tauExSolMult s(u, v) = 0 at h0; simp [h0])

private def fastPrioKey (l : List ((ℕ × ℕ) × Cfg4)) (p : ℕ × ℕ) : TauPriorityKey :=
  let mp := fastMagn l p
  let r := fastNbrCount p
  let rk := r * 2
  let tier :=
    if 0 < mp ∧ mp = rk then 0
    else if 0 < mp ∧ r = 1 then 1
    else if 0 < mp ∧ fastIncCount (fastMagn l) p = 1 then 2
    else 3
  let midProx := rk - Int.natAbs (2 * (mp : ℤ) - (rk : ℤ))
  toLex (tier, toLex (r, toLex (midProx, toLex (p.1, p.2))))

private theorem fastPrioKey_eq (l : List ((ℕ × ℕ) × Cfg4)) (p : ℕ × ℕ) :
    fastPrioKey l p = tauPriorityKey (fastGrid l) p := by
  simp only [tauPriorityKey_def, tauNodeTier_def, NumberedGrid.neighborCount_def, fastGrid,
    ← fastNbrCount_eq, ← fastIncCount_eq, fastPrioKey]

private def crossesEdgeDirBool (Γ : NumberedGrid) (p q u : ℕ × ℕ) (d : Dir) : Bool :=
  match tauExNbr? u d with
  | some v => decide (EdgesCross p q u v) && decide (0 < Γ.mult s(u, v))
  | none => false

private def crossesActiveBool (Γ : NumberedGrid) (p q : ℕ × ℕ) : Bool :=
  tauExNodeList.any fun u ↦
    crossesEdgeDirBool Γ p q u .top || crossesEdgeDirBool Γ p q u .right ||
      crossesEdgeDirBool Γ p q u .bottom || crossesEdgeDirBool Γ p q u .left

private def localUpper (Γ : NumberedGrid) (p : ℕ × ℕ) (d : Dir) : ℕ :=
  match tauExNbr? p d with
  | none => 0
  | some q => if crossesActiveBool Γ p q then 0 else min (Γ.k - Γ.mult s(p, q)) (Γ.magn q)

private theorem localUpper_le_k (Γ : NumberedGrid) (p : ℕ × ℕ) (d : Dir) :
    localUpper Γ p d ≤ Γ.k := by
  rw [localUpper]; cases tauExNbr? p d with
  | none => exact Nat.zero_le _
  | some q => dsimp only; split_ifs <;> omega

private theorem count_le_localUpper {Γ : NumberedGrid} (hnodes : Γ.nodes = tauExNodes)
    {p : ℕ × ℕ} {ω : Multiset Dir} (hω : ω ∈ phiFeasible Γ p) (d : Dir) :
    ω.count d ≤ localUpper Γ p d := by
  by_cases h0 : ω.count d = 0
  · simp [h0]
  · have hfc := mem_phiFeasible_iff.mp hω
    have hfe := (feasibleConfig_iff Γ p ω).mp hfc
    obtain ⟨q, hd, hk, hm⟩ := hfe.2.2.1 d (Nat.pos_of_ne_zero h0)
    have hd' : tauExNbr? p d = some q := by rw [tauExNbr?_eq, ← hnodes, hd]
    rw [localUpper, hd']; dsimp only
    split_ifs with hcross
    · exfalso
      simp only [crossesActiveBool, List.any_eq_true, Bool.or_eq_true] at hcross
      rcases hcross with ⟨u, _, hdirs⟩
      have hex : ∃ d' : Dir, crossesEdgeDirBool Γ p q u d' = true := by
        rcases hdirs with ((ht | hr) | hb) | hl
        exacts [⟨.top, ht⟩, ⟨.right, hr⟩, ⟨.bottom, hb⟩, ⟨.left, hl⟩]
      rcases hex with ⟨d', hmch⟩
      rw [crossesEdgeDirBool] at hmch
      cases hnbr : tauExNbr? u d' with
      | none => simp [hnbr] at hmch
      | some v =>
        simp only [hnbr, Bool.and_eq_true, decide_eq_true_eq] at hmch
        have hv := hfc.builderValid
        have hmult_pq : 0 < (applyBuilder Γ p ω).mult s(p, q) := by
          rw [applyBuilder_mult hv, edgeDelta_mk_left, dirCountTo_of_neighbor? hd]; omega
        have hmult_uv : 0 < (applyBuilder Γ p ω).mult s(u, v) := by
          rw [applyBuilder_mult hv]; omega
        exact ((NumberedGrid.isNonCrossing_def _).mp hfe.2.2.2.1) p q u v
          hmult_pq hmult_uv hmch.1
    · exact le_min (by omega) hm

private def localLowerCfg (Γ : NumberedGrid) (p : ℕ × ℕ) : Cfg4 :=
  let uT := localUpper Γ p .top
  let uR := localUpper Γ p .right
  let uB := localUpper Γ p .bottom
  let uL := localUpper Γ p .left
  let mp := Γ.magn p
  (mp - (uR + uB + uL), mp - (uT + uB + uL), mp - (uT + uR + uL), mp - (uT + uR + uB))

private theorem localLower_le_omegaStar {Γ : NumberedGrid} (hnodes : Γ.nodes = tauExNodes)
    {p : ℕ × ℕ} (hne : (phiFeasible Γ p).Nonempty) :
    cfgMs (localLowerCfg Γ p) ≤ omegaStar Γ p := by
  rw [le_omegaStar_iff hne]
  intro ω hω; rw [Multiset.le_iff_count]; intro d
  have hcard :=
    (mem_nodePhi_iff.mp ((feasibleConfig_iff Γ p ω).mp (mem_phiFeasible_iff.mp hω)).2.1).1
  have hsum := (card_dir_multiset_eq_sum_counts ω).symm.trans hcard
  have ht := count_le_localUpper hnodes hω .top
  have hr := count_le_localUpper hnodes hω .right
  have hb := count_le_localUpper hnodes hω .bottom
  have hl := count_le_localUpper hnodes hω .left
  cases d <;> simp only [localLowerCfg, count_cfgMs, cfgGet] <;> omega

private def stepPosRaw (mu : ℕ × ℕ → ℕ × ℕ → ℕ)
    (go : ℕ × ℕ → Bool) (u : ℕ × ℕ) (d : Dir) : Bool :=
  match tauExNbr? u d with | some v => decide (0 < mu u v) && go v | none => false

private def reachList (m : ℕ × ℕ → ℕ)
    (mu : ℕ × ℕ → ℕ × ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => tauExNodeList.filter fun u ↦ decide (0 < m u)
  | n + 1 =>
    let prev := reachList m mu n
    let go (u : ℕ × ℕ) : Bool := decide (u ∈ prev)
    tauExNodeList.filter fun u ↦
      go u || stepPosRaw mu go u .top || stepPosRaw mu go u .right ||
        stepPosRaw mu go u .bottom || stepPosRaw mu go u .left

private theorem reachable_pos_of_mem_reachList {Γ' : NumberedGrid}
    (hnodes : Γ'.nodes = tauExNodes)
    {m : ℕ × ℕ → ℕ} {mu : ℕ × ℕ → ℕ × ℕ → ℕ}
    (hm : ∀ u, Γ'.magn u = m u) (hmu : ∀ u v, Γ'.mult s(u, v) = mu u v) :
    ∀ n {u : ℕ × ℕ}, u ∈ reachList m mu n →
      ∃ v ∈ Γ'.nodes, 0 < Γ'.magn v ∧ Γ'.toGraph.Reachable u v
  | 0, u, h => by
    obtain ⟨huL, hpos⟩ := List.mem_filter.mp h
    have hu : u ∈ Γ'.nodes := hnodes.symm ▸ (mem_tauExNodes_iff_list u).mpr huL
    simp only [decide_eq_true_eq] at hpos
    exact ⟨u, hu, (hm u).symm ▸ hpos, Graph.Reachable.refl (by simpa using hu)⟩
  | n + 1, u, h => by
    obtain ⟨_, hor⟩ := List.mem_filter.mp h
    have hstep : ∀ d : Dir,
        stepPosRaw mu (fun x ↦ decide (x ∈ reachList m mu n)) u d = true →
          ∃ v ∈ Γ'.nodes, 0 < Γ'.magn v ∧ Γ'.toGraph.Reachable u v := fun d hd ↦ by
      rw [stepPosRaw] at hd
      cases hnbr : tauExNbr? u d with
      | none => simp [hnbr] at hd
      | some w =>
        simp only [hnbr, Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨v, hv, hv_pos, hv_reach⟩ := reachable_pos_of_mem_reachList hnodes hm hmu n hd.2
        exact ⟨v, hv, hv_pos, (reachable_of_mult_pos ((hmu u w).symm ▸ hd.1)).trans hv_reach⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
    rcases hor with (((h0 | ht) | hr) | hb) | hl
    exacts [reachable_pos_of_mem_reachList hnodes hm hmu n h0,
      hstep .top ht, hstep .right hr, hstep .bottom hb, hstep .left hl]

private def dirZeroMagnBool (m' : ℕ × ℕ → ℕ) (u : ℕ × ℕ) (d : Dir) : Bool :=
  match tauExNbr? u d with | some v => decide (m' v = 0) | none => true

private def fastFeasibleCfg (Γ : NumberedGrid) (p : ℕ × ℕ) (c : Cfg4) : Bool :=
  decide (cfgCard c = Γ.magn p) &&
  decide (p ∈ tauExNodeList) &&
  decide (c.1 ≤ localUpper Γ p .top ∧ c.2.1 ≤ localUpper Γ p .right ∧
    c.2.2.1 ≤ localUpper Γ p .bottom ∧ c.2.2.2 ≤ localUpper Γ p .left) &&
  (let m' : ℕ × ℕ → ℕ := fun u ↦
     if u = p then Γ.magn p - cfgCard c else Γ.magn u - fastDirCount p u c
   let mu' : ℕ × ℕ → ℕ × ℕ → ℕ := fun u v ↦
     Γ.mult s(u, v) + fastEdgeDelta p c s(u, v)
   let rset := reachList m' mu' 5
   !(tauExNodeList.any fun u ↦ decide (0 < m' u) && dirZeroMagnBool m' u .top &&
       dirZeroMagnBool m' u .right && dirZeroMagnBool m' u .bottom &&
       dirZeroMagnBool m' u .left) &&
   (tauExNodeList.all fun u₀ ↦ !(decide (m' u₀ = 0)) || decide (u₀ ∈ rset)))

private theorem exists_dir_of_edgeDelta_pos {nodes : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    {ω : Multiset Dir} {e : Sym2 (ℕ × ℕ)} (h : 0 < edgeDelta nodes p ω e) :
    ∃ d q, neighbor? nodes p d = some q ∧ e = s(p, q) ∧ 0 < ω.count d := by
  rw [edgeDelta_def] at h
  obtain ⟨d, _, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
  cases hnbr : neighbor? nodes p d with
  | none => simp [hnbr] at hdne
  | some q =>
    simp only [hnbr] at hdne
    by_cases heq : e = s(p, q)
    · simp only [heq, ↓reduceIte] at hdne; exact ⟨d, q, hnbr, heq, Nat.pos_of_ne_zero hdne⟩
    · simp [heq] at hdne

private theorem mem_phiFeasible_of_fastFeasibleCfg {Γ : NumberedGrid}
    (hnodes : Γ.nodes = tauExNodes) (hncΓ : Γ.IsNonCrossing) {p : ℕ × ℕ} {c : Cfg4}
    (h : fastFeasibleCfg Γ p c = true) : cfgMs c ∈ phiFeasible Γ p := by
  simp only [fastFeasibleCfg, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h
  rcases h with ⟨⟨⟨hcard_c, hp_list⟩, hluT, hluR, hluB, hluL⟩, hstr, hreach⟩
  let ω := cfgMs c
  have hcard : ω.card = Γ.magn p := (card_cfgMs c).trans hcard_c
  have hp : p ∈ Γ.nodes := hnodes.symm ▸ (mem_tauExNodes_iff_list p).mpr hp_list
  have hlu : ∀ d : Dir, ω.count d ≤ localUpper Γ p d := fun d ↦ by
    rw [count_cfgMs]; cases d <;> assumption
  have hdir_full : ∀ d : Dir, 0 < ω.count d → ∃ q, neighbor? Γ.nodes p d = some q ∧
      crossesActiveBool Γ p q = false ∧
      Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q := fun d hpos ↦ by
    have hlu_d := hlu d; rw [localUpper] at hlu_d
    cases hnbr : tauExNbr? p d with
    | none => rw [hnbr] at hlu_d; dsimp only at hlu_d; omega
    | some q =>
      have hnbr' : neighbor? Γ.nodes p d = some q := by rw [hnodes, ← tauExNbr?_eq, hnbr]
      rw [hnbr] at hlu_d; dsimp only at hlu_d
      cases hcr : crossesActiveBool Γ p q
      · rw [hcr] at hlu_d; simp only [Bool.false_eq_true, ↓reduceIte, le_min_iff] at hlu_d
        have hmk := Γ.mult_le_k s(p, q); exact ⟨q, hnbr', hcr, by omega, hlu_d.2⟩
      · rw [hcr] at hlu_d; simp only [↓reduceIte] at hlu_d; omega
  have hdir : ∀ d : Dir, 0 < ω.count d → ∃ q, neighbor? Γ.nodes p d = some q ∧
      Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q :=
    fun d hpos ↦ let ⟨q, hq, _, hk, hm⟩ := hdir_full d hpos; ⟨q, hq, hk, hm⟩
  have hv : BuilderValid Γ p ω := (builderValid_iff Γ p ω).mpr ⟨hp, hcard.le, hdir⟩
  let Γ' := applyBuilder Γ p ω
  have hnodes' : Γ'.nodes = tauExNodes := (applyBuilder_nodes Γ p ω).trans hnodes
  have hm : ∀ u, Γ'.magn u =
      if u = p then Γ.magn p - cfgCard c else Γ.magn u - fastDirCount p u c := fun u ↦ by
    rw [applyBuilder_magn hv, card_cfgMs, hnodes, ← fastDirCount_eq]
  have hmu : ∀ u v, Γ'.mult s(u, v) = Γ.mult s(u, v) + fastEdgeDelta p c s(u, v) := fun u v ↦ by
    rw [applyBuilder_mult hv, hnodes, ← fastEdgeDelta_eq]
  have hno_new_old : ∀ {d q u v}, neighbor? Γ.nodes p d = some q → 0 < ω.count d →
      0 < Γ.mult s(u, v) → ¬ EdgesCross p q u v := fun {d q u v} hd hpos hm_uv hcr ↦ by
    obtain ⟨q', hq', hcrf, _⟩ := hdir_full d hpos
    cases Option.some.inj (hq'.symm.trans hd)
    obtain ⟨hu, _, hadj⟩ := Γ.mult_support u v (Nat.ne_of_gt hm_uv)
    obtain ⟨d', hd'⟩ := areNeighbors_iff.mp hadj
    have hd'_ex : tauExNbr? u d' = some v := by rw [tauExNbr?_eq, ← hnodes, hd']
    have htrue : crossesActiveBool Γ p q = true := by
      simp only [crossesActiveBool, List.any_eq_true, Bool.or_eq_true]
      refine ⟨u, (mem_tauExNodes_iff_list u).mp (hnodes ▸ hu), ?_⟩
      cases d' <;> simp [crossesEdgeDirBool, hd'_ex, hcr, hm_uv]
    rw [hcrf] at htrue; cases htrue
  rw [mem_phiFeasible_iff, feasibleConfig_iff]
  refine ⟨hp, mem_nodePhi_iff.mpr ⟨hcard, fun d ↦ (hlu d).trans (localUpper_le_k Γ p d)⟩,
    hdir, ?_, ?_, ?_⟩
  · rw [NumberedGrid.isNonCrossing_def]
    intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcr
    rw [applyBuilder_mult hv] at hm₁ hm₂
    have split_edge : ∀ {a b}, 0 < Γ.mult s(a, b) + edgeDelta Γ.nodes p ω s(a, b) →
        0 < Γ.mult s(a, b) ∨ ∃ d q, neighbor? Γ.nodes p d = some q ∧
          s(a, b) = s(p, q) ∧ 0 < ω.count d := fun {a b} hsum ↦ by
      by_cases h0 : 0 < Γ.mult s(a, b)
      · exact Or.inl h0
      · exact Or.inr (exists_dir_of_edgeDelta_pos (by omega))
    rcases split_edge hm₁ with ho₁ | ⟨d₁, q₁, hd₁, he₁, hp₁⟩ <;>
      rcases split_edge hm₂ with ho₂ | ⟨d₂, q₂, hd₂, he₂, hp₂⟩
    · exact ((NumberedGrid.isNonCrossing_def Γ).mp hncΓ) u₁ v₁ u₂ v₂ ho₁ ho₂ hcr
    · rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_new_old hd₂ hp₂ ho₁ ((edgesCross_comm _ _ _ _).mp hcr)
      · exact hno_new_old hd₂ hp₂ ho₁
          ((edgesCross_swap_left _ _ _ _).mp ((edgesCross_comm _ _ _ _).mp hcr))
    · rcases Sym2.eq_iff.mp he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_new_old hd₁ hp₁ ho₂ hcr
      · exact hno_new_old hd₁ hp₁ ho₂ ((edgesCross_swap_left _ _ _ _).mp hcr)
    · rcases Sym2.eq_iff.mp he₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases Sym2.eq_iff.mp he₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
        subst u₁ v₁ u₂ v₂
      · exact not_edgesCross_self_left p q₁ q₂ hcr
      · exact not_edgesCross_self_left p q₁ q₂ ((edgesCross_swap_right _ _ _ _).mp hcr)
      · exact not_edgesCross_self_left p q₁ q₂ ((edgesCross_swap_left _ _ _ _).mp hcr)
      · exact not_edgesCross_self_left p q₁ q₂
          ((edgesCross_swap_right _ _ _ _).mp ((edgesCross_swap_left _ _ _ _).mp hcr))
  · rintro ⟨U, ⟨u₀, hu₀U⟩, hUssub, hUzero, hcut⟩
    have hu₀N : u₀ ∈ tauExNodes := hnodes ▸ hUssub.1 hu₀U
    have hm0 : (if u₀ = p then Γ.magn p - cfgCard c else Γ.magn u₀ - fastDirCount p u₀ c) = 0 :=
      (hm u₀).symm.trans (hUzero u₀ hu₀U)
    rcases hreach u₀ ((mem_tauExNodes_iff_list u₀).mp hu₀N) with hne | hr
    · exact absurd hm0 hne
    · obtain ⟨v, _, hv_pos, hv_reach⟩ := reachable_pos_of_mem_reachList hnodes' hm hmu 5 hr
      exact absurd (hUzero v (hv_reach.mem_of_edgeCut_eq_empty hcut hu₀U)) (Nat.ne_of_gt hv_pos)
  · rintro ⟨u, hu, hu_pos, hv0⟩
    have hdz : ∀ d : Dir, dirZeroMagnBool
        (fun x ↦ if x = p then Γ.magn p - cfgCard c else Γ.magn x - fastDirCount p x c)
        u d = true := fun d ↦ by
      rw [dirZeroMagnBool]
      cases hnbr : tauExNbr? u d with
      | none => rfl
      | some v =>
        have hnbr' : neighbor? Γ.nodes u d = some v := by rw [hnodes, ← tauExNbr?_eq, hnbr]
        simp [hm v ▸ hv0 v (mem_neighborFinset_iff.mpr ⟨d, hnbr'⟩)]
    exact hstr u ((mem_tauExNodes_iff_list u).mp (hnodes ▸ hu))
      ⟨⟨⟨⟨hm u ▸ hu_pos, hdz .top⟩, hdz .right⟩, hdz .bottom⟩, hdz .left⟩

private def fastSolCount (Γ : NumberedGrid) (q : ℕ × ℕ) (d : Dir) : ℕ :=
  match tauExNbr? q d with | some r => tauExSolMult s(q, r) - Γ.mult s(q, r) | none => 0

private theorem fastSolCount_eq {Γ : NumberedGrid} (hnodes : Γ.nodes = tauExNodes)
    (q : ℕ × ℕ) (d : Dir) : fastSolCount Γ q d = dirSolutionCount Γ tauExSolution q d := by
  have hdef : dirSolutionCount Γ tauExSolution q d =
      match neighbor? Γ.nodes q d with
      | some r => tauExSolution.mult s(q, r) - Γ.mult s(q, r) | none => 0 := rfl
  rw [fastSolCount, hdef, hnodes, tauExNbr?_eq]; rfl

private def range3 : List ℕ := [0, 1, 2]

private def existsZeroCfgBool (Γ : NumberedGrid) (q : ℕ × ℕ) : Dir → Bool
  | .top => range3.any fun r ↦ range3.any fun b ↦ range3.any fun l ↦
      fastFeasibleCfg Γ q (0, r, b, l)
  | .right => range3.any fun t ↦ range3.any fun b ↦ range3.any fun l ↦
      fastFeasibleCfg Γ q (t, 0, b, l)
  | .bottom => range3.any fun t ↦ range3.any fun r ↦ range3.any fun l ↦
      fastFeasibleCfg Γ q (t, r, 0, l)
  | .left => range3.any fun t ↦ range3.any fun r ↦ range3.any fun b ↦
      fastFeasibleCfg Γ q (t, r, b, 0)

private def fastDirZeroBool (Γ : NumberedGrid) (q : ℕ × ℕ) (d : Dir) : Bool :=
  decide (fastSolCount Γ q d = 0) || existsZeroCfgBool Γ q d

private def fastOmegaZeroBool (Γ : NumberedGrid) (q : ℕ × ℕ) : Bool :=
  decide (Γ.magn q = 0) ||
    (fastDirZeroBool Γ q .top && fastDirZeroBool Γ q .right &&
      fastDirZeroBool Γ q .bottom && fastDirZeroBool Γ q .left)

private theorem count_omegaStar_eq_zero_of_fastDirZeroBool {Γ : NumberedGrid}
    (hnodes : Γ.nodes = tauExNodes) (hS : tauExSolution.Solves Γ)
    {q : ℕ × ℕ} (hq : q ∈ Γ.nodes) {d : Dir}
    (h : fastDirZeroBool Γ q d = true) : (omegaStar Γ q).count d = 0 := by
  simp only [fastDirZeroBool, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hsol0 | hex
  · have hle := Multiset.le_iff_count.mp (omegaStar_le_solutionConfig hS hq) d
    rw [count_solutionConfig, ← fastSolCount_eq hnodes, hsol0] at hle
    exact Nat.eq_zero_of_le_zero hle
  · have ⟨c, hcd0, hfeas⟩ : ∃ c : Cfg4, cfgGet c d = 0 ∧ fastFeasibleCfg Γ q c = true := by
      cases d <;> simp only [existsZeroCfgBool, List.any_eq_true] at hex <;>
        rcases hex with ⟨a, _, b, _, g, _, hf⟩
      exacts [⟨(0, a, b, g), rfl, hf⟩, ⟨(a, 0, b, g), rfl, hf⟩,
        ⟨(a, b, 0, g), rfl, hf⟩, ⟨(a, b, g, 0), rfl, hf⟩]
    have hω := mem_phiFeasible_of_fastFeasibleCfg hnodes hS.isNonCrossing_right hfeas
    have hle := Multiset.le_iff_count.mp (omegaStar_le_of_mem_phiFeasible hω) d
    rw [count_cfgMs, hcd0] at hle; exact Nat.eq_zero_of_le_zero hle

private theorem omegaStar_eq_zero_of_fastOmegaZeroBool {Γ : NumberedGrid}
    (hnodes : Γ.nodes = tauExNodes) (hS : tauExSolution.Solves Γ)
    {q : ℕ × ℕ} (hq : q ∈ Γ.nodes)
    (h : fastOmegaZeroBool Γ q = true) : omegaStar Γ q = 0 := by
  simp only [fastOmegaZeroBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | ⟨⟨⟨ht, hr⟩, hb⟩, hl⟩
  · exact omegaStar_eq_zero_of_magn_zero h0
  · ext d; simp only [Multiset.count_zero]
    cases d <;> [exact count_omegaStar_eq_zero_of_fastDirZeroBool hnodes hS hq ht;
      exact count_omegaStar_eq_zero_of_fastDirZeroBool hnodes hS hq hr;
      exact count_omegaStar_eq_zero_of_fastDirZeroBool hnodes hS hq hb;
      exact count_omegaStar_eq_zero_of_fastDirZeroBool hnodes hS hq hl]

private theorem applyBuilder_fastGrid_eq (l : List ((ℕ × ℕ) × Cfg4))
    (hmult : ∀ e, fastMultAux l e ≤ tauExSolMult e)
    (hS : tauExSolution.Solves (fastGrid l))
    {p : ℕ × ℕ} (hp : p ∈ tauExNodes) {c : Cfg4}
    (hle : cfgMs c ≤ solutionConfig (fastGrid l) tauExSolution p) :
    applyBuilder (fastGrid l) p (cfgMs c) = fastGrid ((p, c) :: l) ∧
      (∀ e, fastMultAux ((p, c) :: l) e ≤ tauExSolMult e) ∧
      tauExSolution.Solves (fastGrid ((p, c) :: l)) := by
  have hv := (builderValid_solutionConfig hS hp).2.mono_multiset hle
  have hS' := solves_applyBuilder_of_le_solutionConfig hS hp hle
  have hmult' : ∀ e, fastMultAux ((p, c) :: l) e ≤ tauExSolMult e := fun e ↦ by
    have hle_S := ((NumberedGrid.solves_iff _ _).mp hS').2.2.1 e
    rw [applyBuilder_mult hv] at hle_S
    change min (fastMultAux l e) (tauExSolMult e) + edgeDelta tauExNodes p (cfgMs c) e ≤
      tauExSolMult e at hle_S
    rw [min_eq_left (hmult e), ← fastEdgeDelta_eq] at hle_S; exact hle_S
  have heq : applyBuilder (fastGrid l) p (cfgMs c) = fastGrid ((p, c) :: l) := by
    refine NumberedGrid.ext (applyBuilder_k _ _ _) (applyBuilder_nodes _ _ _)
      (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · rw [applyBuilder_magn hv]
      change (if x = p then fastMagn l p - (cfgMs c).card
        else fastMagn l x - dirCountTo tauExNodes p x (cfgMs c)) = fastMagn ((p, c) :: l) x
      rw [card_cfgMs, ← fastDirCount_eq]
      by_cases hxp : x = p <;> simp [fastMagn, hxp]
    · rw [applyBuilder_mult hv]
      change min (fastMultAux l x) (tauExSolMult x) + edgeDelta tauExNodes p (cfgMs c) x =
        min (fastMultAux ((p, c) :: l) x) (tauExSolMult x)
      rw [← fastEdgeDelta_eq, min_eq_left (hmult x), min_eq_left (hmult' x)]; rfl
  exact ⟨heq, hmult', heq ▸ hS'⟩

private def stepValidBool (l : List ((ℕ × ℕ) × Cfg4)) (p : ℕ × ℕ) (c : Cfg4)
    (alts : List Cfg4) : Bool :=
  let G := fastGrid l
  let lo := localLowerCfg G p
  let hi (d : Dir) : ℕ := alts.foldl (fun acc τ ↦ min acc (cfgGet τ d)) (fastSolCount G p d)
  decide (p ∈ tauExNodeList) &&
  decide (0 < cfgCard c) &&
  alts.all (fastFeasibleCfg G p) &&
  decide (c.1 ≤ lo.1 ∧ c.2.1 ≤ lo.2.1 ∧ c.2.2.1 ≤ lo.2.2.1 ∧ c.2.2.2 ≤ lo.2.2.2) &&
  decide (hi .top ≤ c.1 ∧ hi .right ≤ c.2.1 ∧ hi .bottom ≤ c.2.2.1 ∧ hi .left ≤ c.2.2.2) &&
  (tauExNodeList.all fun q ↦
    !(decide (fastPrioKey l q < fastPrioKey l p)) || fastOmegaZeroBool G q)

private theorem fastStep (l : List ((ℕ × ℕ) × Cfg4))
    (hmult : ∀ e, fastMultAux l e ≤ tauExSolMult e)
    (hS : tauExSolution.Solves (fastGrid l))
    (p : ℕ × ℕ) (c : Cfg4) (alts : List Cfg4)
    (hv_step : stepValidBool l p c alts = true) :
    TauStep (fastGrid l) (fastGrid ((p, c) :: l)) ∧
      tau (fastGrid l) = tau (fastGrid ((p, c) :: l)) ∧
      (∀ e, fastMultAux ((p, c) :: l) e ≤ tauExSolMult e) ∧
      tauExSolution.Solves (fastGrid ((p, c) :: l)) := by
  simp only [stepValidBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hv_step
  rcases hv_step with ⟨⟨⟨⟨⟨hp_list, hpos_c⟩, halts⟩, hloT, hloR, hloB, hloL⟩,
    hhiT, hhiR, hhiB, hhiL⟩, hprio⟩
  have hp : p ∈ tauExNodes := (mem_tauExNodes_iff_list p).mpr hp_list
  have hne_ω : cfgMs c ≠ 0 := fun h0 ↦ by
    have := congrArg Multiset.card h0; rw [card_cfgMs, Multiset.card_zero] at this; omega
  have hfold_ge : ∀ (as : List Cfg4) (init : ℕ) (d : Dir),
      (∀ τ ∈ as, fastFeasibleCfg (fastGrid l) p τ = true) →
      (omegaStar (fastGrid l) p).count d ≤ init →
      (omegaStar (fastGrid l) p).count d ≤ as.foldl (fun acc τ ↦ min acc (cfgGet τ d)) init := by
    intro as
    induction as with
    | nil => intro init _ _ hinit; exact hinit
    | cons τ rest ih =>
      intro init d hall hinit
      have hτ := mem_phiFeasible_of_fastFeasibleCfg rfl hS.isNonCrossing_right
        (hall τ List.mem_cons_self)
      have hle_τ := Multiset.le_iff_count.mp (omegaStar_le_of_mem_phiFeasible hτ) d
      rw [count_cfgMs] at hle_τ
      exact ih (min init (cfgGet τ d)) d (fun σ hσ ↦ hall σ (List.mem_cons_of_mem τ hσ))
        (le_min hinit hle_τ)
  have hne : (phiFeasible (fastGrid l) p).Nonempty := ⟨_, solutionConfig_mem_phiFeasible hS hp⟩
  have hup : omegaStar (fastGrid l) p ≤ cfgMs c := Multiset.le_iff_count.mpr fun d ↦ by
    have hsol_d : (omegaStar (fastGrid l) p).count d ≤ fastSolCount (fastGrid l) p d := by
      rw [fastSolCount_eq rfl, ← count_solutionConfig]
      exact Multiset.le_iff_count.mp (omegaStar_le_solutionConfig hS hp) d
    have hfd := hfold_ge alts _ d halts hsol_d
    rw [count_cfgMs]; cases d <;> [exact hfd.trans hhiT; exact hfd.trans hhiR;
      exact hfd.trans hhiB; exact hfd.trans hhiL]
  have hlo : cfgMs c ≤ cfgMs (localLowerCfg (fastGrid l) p) :=
    Multiset.le_iff_count.mpr fun d ↦ by
      rw [count_cfgMs, count_cfgMs]; cases d <;> assumption
  have hω : omegaStar (fastGrid l) p = cfgMs c :=
    le_antisymm hup (hlo.trans (localLower_le_omegaStar rfl hne))
  obtain ⟨heq, hm', hS'⟩ :=
    applyBuilder_fastGrid_eq l hmult hS hp (hω ▸ omegaStar_le_solutionConfig hS hp)
  have hp_act : p ∈ tauActiveNodes (fastGrid l) := mem_tauActiveNodes_iff.mpr ⟨hp, hω ▸ hne_ω⟩
  have hact : (tauActiveNodes (fastGrid l)).Nonempty := ⟨p, hp_act⟩
  obtain ⟨hsel_mem, hsel_le⟩ := tauSelectNode_spec hact
  obtain ⟨hq_nodes, hq_ne⟩ := mem_tauActiveNodes_iff.mp hsel_mem
  have hkey_eq : tauPriorityKey (fastGrid l) (tauSelectNode (fastGrid l) hact) =
      tauPriorityKey (fastGrid l) p := by
    apply le_antisymm (hsel_le p hp_act)
    by_contra! hlt
    rw [← fastPrioKey_eq, ← fastPrioKey_eq] at hlt
    rcases hprio _ ((mem_tauExNodes_iff_list _).mp hq_nodes) with hnot | hz
    · exact hnot hlt
    · exact hq_ne (omegaStar_eq_zero_of_fastOmegaZeroBool rfl hS hq_nodes hz)
  have hsel_eq : tauSelectNode (fastGrid l) hact = p := by
    simpa only [decode_tauPriorityKey] using congrArg decodeTauPriorityKey hkey_eq
  have htau_eq : tau (fastGrid l) = tau (fastGrid ((p, c) :: l)) := by
    rw [tau_def]; simp only [hact, ↓reduceDIte, hsel_eq, builder_def, hω, heq]
  exact ⟨⟨p, hp, ((builder_def (fastGrid l) p).trans (hω ▸ heq)).symm⟩, htau_eq, hm', hS'⟩

private theorem finish_tauEx {l : List ((ℕ × ℕ) × Cfg4)}
    (hr : TauReach tauExGrid (fastGrid l)) (he : tau tauExGrid = tau (fastGrid l))
    (hz : (tauExNodeList.all fun u ↦ decide (fastMagn l u = 0)) = true) :
    TauReach tauExGrid tauExSolution ∧ tau tauExGrid = tauExSolution := by
  have hzero : ∀ u ∈ (fastGrid l).nodes, (fastGrid l).magn u = 0 := fun u hu ↦ by
    have hmem := (mem_tauExNodes_iff_list u).mp hu
    change fastMagn l u = 0
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hz u hmem
  have heq := eq_of_tauReach_of_magn_zero_of_solves hr hzero tauExSolution_solves
  have htau_end := tau_eq_self_of_forall_omegaStar_eq_zero fun q hq ↦
    omegaStar_eq_zero_of_magn_zero (hzero q hq)
  exact ⟨heq ▸ hr, he.trans (htau_end.trans heq.symm)⟩

private theorem tauEx_run :
    TauReach tauExGrid tauExSolution ∧ tau tauExGrid = tauExSolution := by
  have h0_eq : fastGrid [] = tauExGrid := by ext x <;> rfl
  have hm0 : ∀ e, fastMultAux [] e ≤ tauExSolMult e := fun _ ↦ Nat.zero_le _
  have hs0 : tauExSolution.Solves (fastGrid []) := h0_eq.symm ▸ tauExSolution_solves
  obtain ⟨t1, e1, hm1, hs1⟩ := fastStep [] hm0 hs0 (0, 2) (2, 2, 2, 0) [] (by decide)
  obtain ⟨t2, e2, hm2, hs2⟩ := fastStep _ hm1 hs1 (0, 1) (0, 1, 0, 0) [] (by decide)
  obtain ⟨t3, e3, hm3, hs3⟩ := fastStep _ hm2 hs2 (1, 4) (0, 1, 0, 0) [] (by decide)
  obtain ⟨t4, e4, hm4, hs4⟩ := fastStep _ hm3 hs3 (4, 0) (1, 0, 0, 1) [(2, 0, 0, 1)] (by decide)
  obtain ⟨t5, e5, hm5, hs5⟩ := fastStep _ hm4 hs4 (1, 0) (0, 1, 0, 0) [(0, 2, 0, 0)] (by decide)
  obtain ⟨t6, e6, hm6, hs6⟩ :=
    fastStep _ hm5 hs5 (4, 2) (1, 0, 1, 1) [(2, 0, 1, 2), (2, 0, 2, 1)] (by decide)
  obtain ⟨t7, e7, hm7, hs7⟩ := fastStep _ hm6 hs6 (3, 3) (1, 0, 1, 0) [(1, 0, 2, 0)] (by decide)
  obtain ⟨t8, e8, hm8, hs8⟩ := fastStep _ hm7 hs7 (2, 2) (1, 2, 2, 0) [] (by decide)
  obtain ⟨t9, e9, hm9, hs9⟩ := fastStep _ hm8 hs8 (1, 0) (1, 0, 0, 0) [] (by decide)
  obtain ⟨t10, e10, hm10, hs10⟩ :=
    fastStep _ hm9 hs9 (3, 0) (1, 0, 0, 0) [(2, 0, 0, 0)] (by decide)
  obtain ⟨t11, e11, hm11, hs11⟩ := fastStep _ hm10 hs10 (3, 4) (0, 1, 1, 0) [] (by decide)
  obtain ⟨t12, e12, hm12, hs12⟩ := fastStep _ hm11 hs11 (4, 2) (0, 0, 1, 1) [] (by decide)
  obtain ⟨t13, e13, _, _⟩ := fastStep _ hm12 hs12 (4, 0) (0, 0, 0, 1) [] (by decide)
  have t1' : TauStep tauExGrid _ := h0_eq ▸ t1
  exact finish_tauEx
    ((((((((((((TauReach.single t1').tail t2).tail t3).tail t4).tail t5).tail t6).tail
      t7).tail t8).tail t9).tail t10).tail t11).tail t12 |>.tail t13)
    ((congrArg tau h0_eq.symm).trans
      (((((((((((e1.trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans
        e9).trans e10).trans e11).trans e12 |>.trans e13))
    (by decide)

/-- `tauExSolution` is reachable from `tauExGrid` via 13 guaranteed-connection builder steps. -/
theorem tauReach_tauExGrid_tauExSolution : TauReach tauExGrid tauExSolution :=
  tauEx_run.1

/-- Executing `tau` on `tauExGrid` produces `tauExSolution`. -/
theorem tau_tauExGrid_eq : tau tauExGrid = tauExSolution :=
  tauEx_run.2

/-- Executing `tau` on `tauExGrid` solves `tauExGrid`. -/
theorem tau_tauExGrid_solves : (tau tauExGrid).Solves tauExGrid :=
  tau_tauExGrid_eq ▸ tauExSolution_solves

/-- The $5 \times 5$ Expert $2$-grid puzzle `tauExGrid` is uniquely solved. -/
theorem tauExGrid_isUniquelySolved : tauExGrid.IsUniquelySolved :=
  isUniquelySolved_of_tau_solves tau_tauExGrid_solves

end Papers.arxiv_2210_02888
