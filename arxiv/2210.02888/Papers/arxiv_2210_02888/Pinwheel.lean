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

public import Papers.arxiv_2210_02888.Configurations
public import Papers.arxiv_2210_02888.TauAlgorithm

/-!
# The Pinwheel $2$-Grid: Unique Solvability with Zero Guaranteed Connections

This module formalizes the 21-node $7 \times 7$ Pinwheel $2$-grid puzzle from Andrea Arauza
Rivera, Matt McClinton, and David Smith, *A Mathematical Foundation for the Numberlink Game*
(`arXiv:2210.02888v1`), proved under standard Lean axioms. The Pinwheel demonstrates that the
converse of the $\tau$-algorithm uniqueness theorem fails: a numbered $k$-grid can be uniquely
solved while having $\omega^*(p) = \emptyset$ at every node (so $\tau$ halts without solving it).

## Main declarations
- `Papers.arxiv_2210_02888.feasibleConfig_of_initial_strict_neighbors`: general sufficient
  criterion guaranteeing `FeasibleConfig Γ p ω` on an initial numbered $k$-grid when every node
  has more than one neighbor and all active directions strictly leave positive residual magnitude.
- `Papers.arxiv_2210_02888.pinwheelNodes`, `Papers.arxiv_2210_02888.pinwheelMagn`,
  `Papers.arxiv_2210_02888.pinwheelGrid`: the 21-node $7 \times 7$ Pinwheel $2$-grid.
- `Papers.arxiv_2210_02888.pinwheelGrid_isInitial`,
  `Papers.arxiv_2210_02888.pinwheelGrid_neighborCount_gt_one_and_magn_lt`: verification that
  `pinwheelGrid` is initial and every node has `r > 1` neighbors with `magn p < r * k`.
- `Papers.arxiv_2210_02888.omegaStar_pinwheelGrid_eq_zero`: every node of the Pinwheel has empty
  guaranteed-connection multiset `omegaStar pinwheelGrid p = 0`.
- `Papers.arxiv_2210_02888.tau_pinwheelGrid_eq`,
  `Papers.arxiv_2210_02888.not_solves_tau_pinwheelGrid`: `tau` stalls immediately on
  `pinwheelGrid` (`tau pinwheelGrid = pinwheelGrid`), so `tau pinwheelGrid` does not solve
  `pinwheelGrid`.
- `Papers.arxiv_2210_02888.pinwheelSolutionMult`, `Papers.arxiv_2210_02888.pinwheelSolution`,
  `Papers.arxiv_2210_02888.pinwheelSolution_solves`,
  `Papers.arxiv_2210_02888.solves_pinwheelGrid_iff`,
  `Papers.arxiv_2210_02888.pinwheelGrid_isUniquelySolved`,
  `Papers.arxiv_2210_02888.pinwheelGrid_converse_counterexample`: explicit solution, uniqueness
  proof via $90^\circ$ rotational symmetry, crossing elimination, and $4$-node cut bounds, and the
  counterexample showing the converse of the main theorem fails.

## Source correspondence
- `main.tex`:
  - Section 3.2, Figure 6 (`main.tex:581-590`, `fig:Pinwheel`, `pics/NicePinwheel.PNG`):
    `pinwheelNodes`, `pinwheelMagn`, `pinwheelGrid`, `pinwheelGrid_isInitial`,
    `pinwheelGrid_neighborCount_gt_one_and_magn_lt`, `omegaStar_pinwheelGrid_eq_zero`,
    `tau_pinwheelGrid_eq`, `not_solves_tau_pinwheelGrid`, `pinwheelSolution`,
    `pinwheelSolution_solves`, `pinwheelGrid_isUniquelySolved`,
    `pinwheelGrid_converse_counterexample`

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2210_02888

open Set
open scoped Graph Sym2

/-! ### Sufficient Feasibility Criteria on Initial Grids -/

private theorem sym2_map_pair (f : ℕ × ℕ → ℕ × ℕ) (u v : ℕ × ℕ) :
    (s(u, v) : Sym2 (ℕ × ℕ)).map f = s(f u, f v) := rfl

private theorem areNeighbors_coords {nodes : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (h : AreNeighbors nodes u v) :
    (u.2 = v.2 ∧ u.1 ≠ v.1 ∧
      ∀ r ∈ nodes, r.2 = u.2 → ¬ (min u.1 v.1 < r.1 ∧ r.1 < max u.1 v.1)) ∨
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧
      ∀ r ∈ nodes, r.1 = u.1 → ¬ (min u.2 v.2 < r.2 ∧ r.2 < max u.2 v.2)) := by
  obtain ⟨d, hd⟩ := areNeighbors_iff.mp h
  cases d
  · obtain ⟨_, _, h1, h2, hmin⟩ := neighbor?_top_eq_some_iff.mp hd
    refine Or.inr ⟨h1.symm, by omega, fun r hr hr1 ⟨_, _⟩ ↦ ?_⟩
    have := hmin r hr hr1 (by omega); omega
  · obtain ⟨_, _, h2, h1, hmin⟩ := neighbor?_right_eq_some_iff.mp hd
    refine Or.inl ⟨h2.symm, by omega, fun r hr hr2 ⟨_, _⟩ ↦ ?_⟩
    have := hmin r hr hr2 (by omega); omega
  · obtain ⟨_, _, h1, h2, hmax⟩ := neighbor?_bottom_eq_some_iff.mp hd
    refine Or.inr ⟨h1.symm, by omega, fun r hr hr1 ⟨_, _⟩ ↦ ?_⟩
    have := hmax r hr hr1 (by omega); omega
  · obtain ⟨_, _, h2, h1, hmax⟩ := neighbor?_left_eq_some_iff.mp hd
    refine Or.inl ⟨h2.symm, by omega, fun r hr hr2 ⟨_, _⟩ ↦ ?_⟩
    have := hmax r hr hr2 (by omega); omega

private theorem not_areNeighbors_triangle {nodes : Finset (ℕ × ℕ)} {p q u : ℕ × ℕ}
    (hpq : AreNeighbors nodes p q) (hup : AreNeighbors nodes u p)
    (huq : AreNeighbors nodes u q) : False := by
  have ⟨hp, hq⟩ := hpq.mem; have ⟨hu, _⟩ := hup.mem
  rcases areNeighbors_coords hpq with ⟨hy_pq, hx_pq, hno_pq⟩ | ⟨hx_pq, hy_pq, hno_pq⟩ <;>
    rcases areNeighbors_coords hup with ⟨hy_up, hx_up, hno_up⟩ | ⟨hx_up, hy_up, hno_up⟩ <;>
    rcases areNeighbors_coords huq with ⟨hy_uq, hx_uq, hno_uq⟩ | ⟨hx_uq, hy_uq, hno_uq⟩
  · have := hno_pq u hu hy_up; have := hno_up q hq (hy_pq.symm.trans hy_up.symm)
    have := hno_uq p hp hy_up.symm; omega
  all_goals try omega
  · have := hno_pq u hu hx_up; have := hno_up q hq (hx_pq.symm.trans hx_up.symm)
    have := hno_uq p hp hx_up.symm; omega

private theorem not_edgesCross_of_incident {p u₁ v₁ u₂ v₂ : ℕ × ℕ}
    (h₁ : u₁ = p ∨ v₁ = p) (h₂ : u₂ = p ∨ v₂ = p) : ¬ EdgesCross u₁ v₁ u₂ v₂ := by
  have haux : ∀ {a b c d : ℕ × ℕ}, (a = p ∨ b = p) → (c = p ∨ d = p) → ¬ CrossHV a b c d := by
    rintro a b c d (rfl | rfl) (rfl | rfl) ⟨_, _, _, _, _, _⟩ <;> omega
  rintro (hc | hc) <;> [exact haux h₁ h₂ hc; exact haux h₂ h₁ hc]

private theorem feasibleConfig_of_initial_at_most_one_eq {Γ : NumberedGrid} {p q₁ : ℕ × ℕ}
    {ω : Multiset Dir} (hinit : Γ.IsInitial) (hp : p ∈ Γ.nodes)
    (hnbr : ∀ u ∈ Γ.nodes, 1 < Γ.neighborCount u) (hω : ω ∈ nodePhi Γ p)
    (hvalid : ∀ d : Dir, 0 < ω.count d →
      ∃ q, neighbor? Γ.nodes p d = some q ∧ ω.count d ≤ Γ.magn q)
    (hopen : ∃ d₀ : Dir, ∃ q₀, 0 < ω.count d₀ ∧ neighbor? Γ.nodes p d₀ = some q₀ ∧
      ω.count d₀ < Γ.magn q₀)
    (hone : ∀ d : Dir, ∀ q, 0 < ω.count d → neighbor? Γ.nodes p d = some q →
      ω.count d < Γ.magn q ∨ q = q₁) :
    FeasibleConfig Γ p ω := by
  obtain ⟨hmult0, hpos_all⟩ := (NumberedGrid.isInitial_def Γ).mp hinit
  obtain ⟨hcard, hle_k⟩ := mem_nodePhi_iff.mp hω
  have hdir : ∀ d : Dir, 0 < ω.count d → ∃ q, neighbor? Γ.nodes p d = some q ∧
      Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q := fun d hd ↦ by
    obtain ⟨q, hq, hle⟩ := hvalid d hd
    exact ⟨q, hq, by rw [hmult0, zero_add]; exact hle_k d, hle⟩
  have hv : BuilderValid Γ p ω := (builderValid_iff Γ p ω).mpr ⟨hp, hcard.le, hdir⟩
  let Γ' := applyBuilder Γ p ω
  have hzero_char : ∀ v ∈ Γ.nodes, Γ'.magn v = 0 →
      v = p ∨ (v = q₁ ∧ AreNeighbors Γ.nodes p v ∧ 0 < Γ'.mult s(p, v)) := by
    intro v hvN hz
    by_cases hvp : v = p
    · exact Or.inl hvp
    · right
      rw [applyBuilder_magn hv, ite_eq_right_iff.mpr fun hc ↦ absurd hc hvp] at hz
      have hvm_pos := hpos_all v hvN
      have hcnt_pos : 0 < dirCountTo Γ.nodes p v ω := by omega
      have hv_nbr : v ∈ neighborFinset Γ.nodes p := by
        by_contra hnot; rw [dirCountTo_eq_zero_of_not_mem_neighborFinset hnot] at hcnt_pos; omega
      obtain ⟨d, hd⟩ := mem_neighborFinset_iff.mp hv_nbr
      rw [dirCountTo_of_neighbor? hd] at hz hcnt_pos
      refine ⟨(hone d v hcnt_pos hd).resolve_left (by omega), hv_nbr, ?_⟩
      rw [applyBuilder_mult hv, hmult0, zero_add, edgeDelta_mk_left, dirCountTo_of_neighbor? hd]
      exact hcnt_pos
  rw [feasibleConfig_iff]
  refine ⟨hp, hω, hdir, ?_, ?_, ?_⟩
  · rw [NumberedGrid.isNonCrossing_def]
    intro u₁ v₁ u₂ v₂ hm₁ hm₂
    have hinc : ∀ {a b}, 0 < Γ'.mult s(a, b) → a = p ∨ b = p := fun {a b} hm ↦ by
      rw [applyBuilder_mult hv, hmult0, zero_add] at hm
      by_contra! hab; rw [edgeDelta_eq_zero_of_ne hab.1 hab.2] at hm; omega
    exact not_edgesCross_of_incident (hinc hm₁) (hinc hm₂)
  · rintro ⟨U, ⟨u₀, hu₀U⟩, hUssub, hUzero, hcut⟩
    obtain ⟨d₀, q₀, hd₀_pos, hq₀_nbr, hq₀_lt⟩ := hopen
    have hq₀_mem : q₀ ∈ Γ.nodes := (neighbor?_mem hq₀_nbr).2
    have hq₀_ne : p ≠ q₀ := neighbor?_ne hq₀_nbr
    have hq₀_magn_pos : 0 < (applyBuilder Γ p ω).magn q₀ := by
      rw [applyBuilder_magn hv, ite_eq_right_iff.mpr fun (hc : q₀ = p) ↦ absurd hc.symm hq₀_ne,
        dirCountTo_of_neighbor? hq₀_nbr]; omega
    have hq₀_notU : q₀ ∉ U := fun hmem ↦ by have := hUzero q₀ hmem; omega
    by_cases hpU : p ∈ U
    · have hmult_pos : 0 < Γ'.mult s(p, q₀) := by
        rw [applyBuilder_mult hv, hmult0, zero_add, edgeDelta_mk_left,
          dirCountTo_of_neighbor? hq₀_nbr]; exact hd₀_pos
      have he : (s(p, q₀), 0) ∈ Γ'.toGraph.edgeCut (U : Set (ℕ × ℕ)) :=
        Graph.mem_edgeCut_iff.mpr ⟨p, q₀, (NumberedGrid.isLink_toGraph_iff Γ' _ p q₀).mpr
          ⟨by simpa [Γ'] using hp, by simpa [Γ'] using hq₀_mem, hq₀_ne, rfl, hmult_pos⟩,
          hpU, hq₀_notU⟩
      rw [hcut] at he; exact he
    · have hu₀N : u₀ ∈ Γ.nodes := hUssub.1 hu₀U
      rcases hzero_char u₀ hu₀N (hUzero u₀ hu₀U) with rfl | ⟨_, _, hmult_pos⟩
      · exact hpU hu₀U
      · have hne_up : u₀ ≠ p := fun heq ↦ hpU (heq ▸ hu₀U)
        have he : (s(u₀, p), 0) ∈ Γ'.toGraph.edgeCut (U : Set (ℕ × ℕ)) :=
          Graph.mem_edgeCut_iff.mpr ⟨u₀, p, (NumberedGrid.isLink_toGraph_iff Γ' _ u₀ p).mpr
            ⟨by simpa [Γ'] using hu₀N, by simpa [Γ'] using hp, hne_up, rfl,
              by simpa only [Sym2.eq_swap] using hmult_pos⟩, hu₀U, hpU⟩
        rw [hcut] at he; exact he
  · rintro ⟨u, huN, _, hv_all_zero⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_ne⟩ := Finset.one_lt_card.mp (hnbr u huN)
    have h₁ := hzero_char v₁ (AreNeighbors.mem hv₁).2 (hv_all_zero v₁ hv₁)
    have h₂ := hzero_char v₂ (AreNeighbors.mem hv₂).2 (hv_all_zero v₂ hv₂)
    rcases h₁ with rfl | ⟨rfl, hpv₁, _⟩ <;> rcases h₂ with rfl | ⟨rfl, hpv₂, _⟩
    · exact hv_ne rfl
    · exact not_areNeighbors_triangle hpv₂ hv₁ hv₂
    · exact not_areNeighbors_triangle hpv₁ hv₂ hv₁
    · exact hv_ne rfl

/-- On an initial numbered $k$-grid in which every node has at least two neighbors, any
configuration `ω ∈ nodePhi Γ p` whose active directions point to existing neighbors `q` with
strict inequality `ω.count d < Γ.magn q` is feasible (`FeasibleConfig Γ p ω`). -/
theorem feasibleConfig_of_initial_strict_neighbors {Γ : NumberedGrid} {p : ℕ × ℕ}
    {ω : Multiset Dir} (hinit : Γ.IsInitial) (hp : p ∈ Γ.nodes)
    (hnbr : ∀ u ∈ Γ.nodes, 1 < Γ.neighborCount u) (hω : ω ∈ nodePhi Γ p)
    (hstrict : ∀ d : Dir, 0 < ω.count d →
      ∃ q, neighbor? Γ.nodes p d = some q ∧ ω.count d < Γ.magn q) :
    FeasibleConfig Γ p ω := by
  obtain ⟨_, hpos_all⟩ := (NumberedGrid.isInitial_def Γ).mp hinit
  have hcard_pos : 0 < ω.card := (mem_nodePhi_iff.mp hω).1.symm ▸ hpos_all p hp
  rw [card_dir_multiset_eq_sum_counts] at hcard_pos
  have hex_dir : ∃ d₀ : Dir, 0 < ω.count d₀ := by
    by_contra! hall
    have := hall .top; have := hall .right; have := hall .bottom; have := hall .left; omega
  obtain ⟨d₀, hd₀⟩ := hex_dir
  obtain ⟨q₀, hq₀, hlt₀⟩ := hstrict d₀ hd₀
  refine feasibleConfig_of_initial_at_most_one_eq (q₁ := p) hinit hp hnbr hω
    (fun d hd ↦ let ⟨q, hq, hlt⟩ := hstrict d hd; ⟨q, hq, hlt.le⟩)
    ⟨d₀, q₀, hd₀, hq₀, hlt₀⟩ fun d q hd hq ↦ Or.inl ?_
  obtain ⟨q', hq', hlt'⟩ := hstrict d hd
  exact Option.some.inj (hq'.symm.trans hq) ▸ hlt'

/-! ### Definition and Basic Properties of the 21-Node Pinwheel $2$-Grid -/

/-- The 21 grid coordinates of the $7 \times 7$ Pinwheel $2$-grid. -/
def pinwheelNodes : Finset (ℕ × ℕ) :=
  {(3, 3), (3, 6), (0, 3), (3, 0), (6, 3), (0, 6), (0, 0), (6, 0), (6, 6),
   (5, 6), (0, 5), (1, 0), (6, 1), (5, 5), (1, 5), (1, 1), (5, 1),
   (4, 5), (1, 4), (2, 1), (5, 2)}

/-- Definitional unfolding of `pinwheelNodes`. -/
theorem pinwheelNodes_def :
    pinwheelNodes =
      {(3, 3), (3, 6), (0, 3), (3, 0), (6, 3), (0, 6), (0, 0), (6, 0), (6, 6),
       (5, 6), (0, 5), (1, 0), (6, 1), (5, 5), (1, 5), (1, 1), (5, 1),
       (4, 5), (1, 4), (2, 1), (5, 2)} := by rfl

private def pinwheelMagnTwoNodes : Finset (ℕ × ℕ) :=
  {(0, 6), (0, 0), (6, 0), (6, 6), (4, 5), (1, 4), (2, 1), (5, 2)}

private def pinwheelMagnThreeNodes : Finset (ℕ × ℕ) :=
  {(3, 6), (0, 3), (3, 0), (6, 3), (5, 6), (0, 5), (1, 0), (6, 1),
   (5, 5), (1, 5), (1, 1), (5, 1)}

/-- Initial node magnitudes of the Pinwheel $2$-grid (`0` outside `pinwheelNodes`). -/
def pinwheelMagn (p : ℕ × ℕ) : ℕ :=
  if p = (3, 3) then 4
  else if p ∈ pinwheelMagnTwoNodes then 2
  else if p ∈ pinwheelMagnThreeNodes then 3
  else 0

/-- Definitional unfolding of `pinwheelMagn`. -/
theorem pinwheelMagn_def (p : ℕ × ℕ) :
    pinwheelMagn p =
      if p = (3, 3) then 4
      else if p ∈ ({(0, 6), (0, 0), (6, 0), (6, 6), (4, 5), (1, 4), (2, 1), (5, 2)} :
          Finset (ℕ × ℕ)) then 2
      else if p ∈ ({(3, 6), (0, 3), (3, 0), (6, 3), (5, 6), (0, 5), (1, 0), (6, 1),
          (5, 5), (1, 5), (1, 1), (5, 1)} : Finset (ℕ × ℕ)) then 3
      else 0 := by rfl

private theorem pinwheelMagn_eq_zero_of_notMem {p : ℕ × ℕ} (hp : p ∉ pinwheelNodes) :
    pinwheelMagn p = 0 := by
  have hsub2 : pinwheelMagnTwoNodes ⊆ pinwheelNodes := by decide
  have hsub3 : pinwheelMagnThreeNodes ⊆ pinwheelNodes := by decide
  have h33 : (3, 3) ∈ pinwheelNodes := by decide
  simp [pinwheelMagn, show p ≠ (3, 3) from fun h ↦ hp (h ▸ h33),
    show p ∉ pinwheelMagnTwoNodes from fun h ↦ hp (hsub2 h),
    show p ∉ pinwheelMagnThreeNodes from fun h ↦ hp (hsub3 h)]

/-- The initial 21-node $7 \times 7$ Pinwheel $2$-grid (`k = 2`). -/
def pinwheelGrid : NumberedGrid where
  k := 2
  k_pos := Nat.zero_lt_two
  nodes := pinwheelNodes
  magn := pinwheelMagn
  magn_support := fun _ hp ↦ pinwheelMagn_eq_zero_of_notMem hp
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 2
  mult_support := fun _ _ h ↦ absurd rfl h

@[simp] theorem pinwheelGrid_k : pinwheelGrid.k = 2 := by rfl
@[simp] theorem pinwheelGrid_nodes : pinwheelGrid.nodes = pinwheelNodes := by rfl
@[simp] theorem pinwheelGrid_magn (p : ℕ × ℕ) : pinwheelGrid.magn p = pinwheelMagn p := by rfl
@[simp] theorem pinwheelGrid_mult (e : Sym2 (ℕ × ℕ)) : pinwheelGrid.mult e = 0 := by rfl

/-- `pinwheelGrid` is an initial numbered $2$-grid. -/
theorem pinwheelGrid_isInitial : pinwheelGrid.IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ by rfl, ?_⟩
  change ∀ p ∈ pinwheelNodes, 0 < pinwheelMagn p; decide

/-- Every node `p` of `pinwheelGrid` has `r > 1` neighbors and `magn p < r * k`, so none of the
initial forced-connection rules apply. -/
theorem pinwheelGrid_neighborCount_gt_one_and_magn_lt :
    ∀ p ∈ pinwheelGrid.nodes,
      1 < pinwheelGrid.neighborCount p ∧
      pinwheelGrid.magn p < pinwheelGrid.neighborCount p * pinwheelGrid.k := by
  change ∀ p ∈ pinwheelNodes,
    1 < (neighborFinset pinwheelNodes p).card ∧
    pinwheelMagn p < (neighborFinset pinwheelNodes p).card * 2
  decide

/-! ### $90^\circ$ Rotational Symmetry Around `(3, 3)` -/

private def pinwheelRot (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ 6 ∧ p.2 ≤ 6 then (6 - p.2, p.1) else p

private def pinwheelRotInv (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ 6 ∧ p.2 ≤ 6 then (p.2, 6 - p.1) else p

private theorem pinwheelRotInv_apply (p : ℕ × ℕ) : pinwheelRotInv (pinwheelRot p) = p := by
  dsimp only [pinwheelRot, pinwheelRotInv]
  split_ifs with h1 h2 <;> [exact Prod.ext rfl (by omega); exact absurd ⟨by omega, h1.1⟩ h2; rfl]

private theorem pinwheelRot_inv_apply (p : ℕ × ℕ) : pinwheelRot (pinwheelRotInv p) = p := by
  dsimp only [pinwheelRot, pinwheelRotInv]
  split_ifs with h1 h2 <;> [exact Prod.ext (by omega) rfl; exact absurd ⟨h1.2, by omega⟩ h2; rfl]

private theorem pinwheelRot_injective : Function.Injective pinwheelRot :=
  Function.LeftInverse.injective pinwheelRotInv_apply

private theorem coords_le_six_of_mem_pinwheelNodes {p : ℕ × ℕ} (hp : p ∈ pinwheelNodes) :
    p.1 ≤ 6 ∧ p.2 ≤ 6 := by revert p hp; decide

private theorem pinwheelRot_mem_iff {p : ℕ × ℕ} :
    pinwheelRot p ∈ pinwheelNodes ↔ p ∈ pinwheelNodes := by
  have hfwd : ∀ q ∈ pinwheelNodes, pinwheelRot q ∈ pinwheelNodes := by decide
  have hbwd : ∀ q ∈ pinwheelNodes, pinwheelRotInv q ∈ pinwheelNodes := by decide
  exact ⟨fun h ↦ pinwheelRotInv_apply p ▸ hbwd _ h, fun h ↦ hfwd p h⟩

private theorem pinwheelRotInv_mem_iff {p : ℕ × ℕ} :
    pinwheelRotInv p ∈ pinwheelNodes ↔ p ∈ pinwheelNodes := by
  rw [← pinwheelRot_mem_iff, pinwheelRot_inv_apply]

private theorem pinwheelMagn_pinwheelRot (p : ℕ × ℕ) :
    pinwheelMagn (pinwheelRot p) = pinwheelMagn p := by
  by_cases hp : p ∈ pinwheelNodes
  · revert p hp; decide
  · rw [pinwheelMagn_eq_zero_of_notMem hp,
      pinwheelMagn_eq_zero_of_notMem (mt pinwheelRot_mem_iff.mp hp)]

private def rotDir : Dir → Dir
  | .top => .left | .right => .top | .bottom => .right | .left => .bottom

private def rotDirInv : Dir → Dir
  | .top => .right | .right => .bottom | .bottom => .left | .left => .top

private theorem rotDir_rotDirInv (d : Dir) : rotDir (rotDirInv d) = d := by cases d <;> rfl
private theorem rotDirInv_rotDir (d : Dir) : rotDirInv (rotDir d) = d := by cases d <;> rfl
private theorem rotDir_injective : Function.Injective rotDir :=
  Function.LeftInverse.injective rotDirInv_rotDir

private theorem neighbor?_pinwheelRot (p : ℕ × ℕ) (d : Dir) :
    neighbor? pinwheelNodes (pinwheelRot p) (rotDir d) =
      (neighbor? pinwheelNodes p d).map pinwheelRot := by
  by_cases hp : p ∈ pinwheelNodes
  · have hall : ∀ q ∈ pinwheelNodes, ∀ d' : Dir,
        neighbor? pinwheelNodes (pinwheelRot q) (rotDir d') =
          (neighbor? pinwheelNodes q d').map pinwheelRot := by decide
    exact hall p hp d
  · simp [neighbor?_def, hp, mt pinwheelRot_mem_iff.mp hp]

private theorem areNeighbors_pinwheelRot_iff {u v : ℕ × ℕ} :
    AreNeighbors pinwheelNodes (pinwheelRot u) (pinwheelRot v) ↔
      AreNeighbors pinwheelNodes u v := by
  simp only [areNeighbors_iff]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨rotDirInv d, ?_⟩, fun ⟨d, hd⟩ ↦ ⟨rotDir d, ?_⟩⟩
  · rw [← rotDir_rotDirInv d, neighbor?_pinwheelRot] at hd
    cases h : neighbor? pinwheelNodes u (rotDirInv d) with
    | none => simp [h] at hd
    | some q => simp only [h, Option.map_some, Option.some.injEq] at hd
                exact congrArg some (pinwheelRot_injective hd)
  · rw [neighbor?_pinwheelRot, hd, Option.map_some]

private theorem edgesCross_pinwheelRot {u₁ v₁ u₂ v₂ : ℕ × ℕ}
    (hu₁ : u₁ ∈ pinwheelNodes) (hv₁ : v₁ ∈ pinwheelNodes)
    (hu₂ : u₂ ∈ pinwheelNodes) (hv₂ : v₂ ∈ pinwheelNodes)
    (hcross : EdgesCross u₁ v₁ u₂ v₂) :
    EdgesCross (pinwheelRot u₁) (pinwheelRot v₁) (pinwheelRot u₂) (pinwheelRot v₂) := by
  have c₁ := coords_le_six_of_mem_pinwheelNodes hu₁
  have c₂ := coords_le_six_of_mem_pinwheelNodes hv₁
  have c₃ := coords_le_six_of_mem_pinwheelNodes hu₂
  have c₄ := coords_le_six_of_mem_pinwheelNodes hv₂
  simp only [pinwheelRot, c₁, c₂, c₃, c₄, and_self, ↓reduceIte]
  rcases hcross with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩
  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Zero Guaranteed Connections Everywhere (`omegaStar pinwheelGrid p = 0`) -/

private def ValidAtMostOneEq (p q₁ : ℕ × ℕ) (ω : Multiset Dir) : Prop :=
  ω ∈ nodePhi pinwheelGrid p ∧
  (∀ d' : Dir, 0 < ω.count d' →
    ∃ q, neighbor? pinwheelNodes p d' = some q ∧ ω.count d' ≤ pinwheelMagn q) ∧
  (∃ d₀ : Dir, ∃ q₀, 0 < ω.count d₀ ∧ neighbor? pinwheelNodes p d₀ = some q₀ ∧
    ω.count d₀ < pinwheelMagn q₀) ∧
  (∀ d' : Dir, ∀ q, 0 < ω.count d' → neighbor? pinwheelNodes p d' = some q →
    ω.count d' < pinwheelMagn q ∨ q = q₁)

private def HasValidZeroCover (p : ℕ × ℕ) : Prop :=
  p ∈ pinwheelNodes ∧ ∀ d : Dir, ∃ q₁ ω, ValidAtMostOneEq p q₁ ω ∧ ω.count d = 0

private theorem count_map_rotDir (ω : Multiset Dir) (d : Dir) :
    (ω.map rotDir).count d = ω.count (rotDirInv d) := by
  rw [← rotDir_rotDirInv d, Multiset.count_map_eq_count' _ _ rotDir_injective, rotDir_rotDirInv]

private theorem hasValidZeroCover_pinwheelRot {p : ℕ × ℕ} (h : HasValidZeroCover p) :
    HasValidZeroCover (pinwheelRot p) := by
  refine ⟨pinwheelRot_mem_iff.mpr h.1, fun d ↦ ?_⟩
  obtain ⟨q₁, ω, ⟨hω, hval, ⟨d₀, q₀, hd₀, hq₀, hlt₀⟩, hone⟩, hcnt0⟩ := h.2 (rotDirInv d)
  refine ⟨pinwheelRot q₁, ω.map rotDir, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨hcard, hlek⟩ := mem_nodePhi_iff.mp hω
    rw [pinwheelGrid_magn] at hcard
    rw [mem_nodePhi_iff, Multiset.card_map, pinwheelGrid_magn, pinwheelMagn_pinwheelRot]
    exact ⟨hcard, fun d' ↦ count_map_rotDir ω d' ▸ hlek (rotDirInv d')⟩
  · intro d' hd'; rw [count_map_rotDir] at hd' ⊢
    obtain ⟨q, hq, hle⟩ := hval (rotDirInv d') hd'
    refine ⟨pinwheelRot q, ?_, pinwheelMagn_pinwheelRot q ▸ hle⟩
    rw [← rotDir_rotDirInv d', neighbor?_pinwheelRot, hq, Option.map_some]
  · refine ⟨rotDir d₀, pinwheelRot q₀, ?_, ?_, ?_⟩
    · rw [count_map_rotDir, rotDirInv_rotDir]; exact hd₀
    · rw [neighbor?_pinwheelRot, hq₀, Option.map_some]
    · rw [count_map_rotDir, rotDirInv_rotDir, pinwheelMagn_pinwheelRot]; exact hlt₀
  · intro d' q hd' hq; rw [count_map_rotDir] at hd' ⊢
    rw [← rotDir_rotDirInv d', neighbor?_pinwheelRot] at hq
    cases hq_orig : neighbor? pinwheelNodes p (rotDirInv d') with
    | none => simp [hq_orig] at hq
    | some r =>
      simp only [hq_orig, Option.map_some, Option.some.injEq] at hq; subst hq
      rw [pinwheelMagn_pinwheelRot]
      exact (hone (rotDirInv d') r hd' hq_orig).imp id (congrArg pinwheelRot)
  · rw [count_map_rotDir]; exact hcnt0

private theorem omegaStar_eq_zero_of_hasValidZeroCover {p : ℕ × ℕ} (h : HasValidZeroCover p) :
    omegaStar pinwheelGrid p = 0 := by
  have hnbr : ∀ u ∈ pinwheelGrid.nodes, 1 < pinwheelGrid.neighborCount u :=
    fun u hu ↦ (pinwheelGrid_neighborCount_gt_one_and_magn_lt u hu).1
  have hp' : p ∈ pinwheelGrid.nodes := by simpa using h.1
  ext d; simp only [Multiset.count_zero]
  obtain ⟨q₁, ω, ⟨hω, hval, hopen, hone⟩, hcnt0⟩ := h.2 d
  have hfeas := feasibleConfig_of_initial_at_most_one_eq pinwheelGrid_isInitial hp' hnbr
    hω (by simpa using hval) (by simpa using hopen) (by simpa using hone)
  have hle := Multiset.le_iff_count.mp
    (omegaStar_le_of_mem_phiFeasible (mem_phiFeasible_iff.mpr hfeas)) d
  omega

private def strictDirCheck (p : ℕ × ℕ) (a b c d : ℕ) : Bool :=
  decide (a + b + c + d = pinwheelMagn p ∧ a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2) &&
  (if 0 < a then match neighbor? pinwheelNodes p .top with
    | some q => decide (a < pinwheelMagn q) | none => false else true) &&
  (if 0 < b then match neighbor? pinwheelNodes p .right with
    | some q => decide (b < pinwheelMagn q) | none => false else true) &&
  (if 0 < c then match neighbor? pinwheelNodes p .bottom with
    | some q => decide (c < pinwheelMagn q) | none => false else true) &&
  (if 0 < d then match neighbor? pinwheelNodes p .left with
    | some q => decide (d < pinwheelMagn q) | none => false else true)

private theorem validAtMostOneEq_of_strictDirCheck {p : ℕ × ℕ} (hp : p ∈ pinwheelNodes)
    {a b c d : ℕ} (hok : strictDirCheck p a b c d = true) :
    ValidAtMostOneEq p p (dirMultisetOfCounts a b c d) := by
  simp only [strictDirCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hsum, ha2, hb2, hc2, hd2⟩, htop⟩, hright⟩, hbot⟩, hleft⟩
  have hω : dirMultisetOfCounts a b c d ∈ nodePhi pinwheelGrid p := by
    rw [mem_nodePhi_iff, card_dirMultisetOfCounts, pinwheelGrid_magn, pinwheelGrid_k]
    exact ⟨hsum, fun dir ↦ by cases dir <;> simp [ha2, hb2, hc2, hd2]⟩
  have hstrict : ∀ dir : Dir, 0 < (dirMultisetOfCounts a b c d).count dir →
      ∃ q, neighbor? pinwheelNodes p dir = some q ∧
        (dirMultisetOfCounts a b c d).count dir < pinwheelMagn q := by
    intro dir hpos; cases dir
    · simp only [count_dirMultisetOfCounts_top] at hpos ⊢; simp only [hpos, ↓reduceIte] at htop
      cases hq : neighbor? pinwheelNodes p .top with
      | none => simp [hq] at htop
      | some q => simp only [hq, decide_eq_true_eq] at htop; exact ⟨q, rfl, htop⟩
    · simp only [count_dirMultisetOfCounts_right] at hpos ⊢
      simp only [hpos, ↓reduceIte] at hright
      cases hq : neighbor? pinwheelNodes p .right with
      | none => simp [hq] at hright
      | some q => simp only [hq, decide_eq_true_eq] at hright; exact ⟨q, rfl, hright⟩
    · simp only [count_dirMultisetOfCounts_bottom] at hpos ⊢; simp only [hpos, ↓reduceIte] at hbot
      cases hq : neighbor? pinwheelNodes p .bottom with
      | none => simp [hq] at hbot
      | some q => simp only [hq, decide_eq_true_eq] at hbot; exact ⟨q, rfl, hbot⟩
    · simp only [count_dirMultisetOfCounts_left] at hpos ⊢; simp only [hpos, ↓reduceIte] at hleft
      cases hq : neighbor? pinwheelNodes p .left with
      | none => simp [hq] at hleft
      | some q => simp only [hq, decide_eq_true_eq] at hleft; exact ⟨q, rfl, hleft⟩
  have hpos_m : 0 < pinwheelMagn p := by
    simpa only [pinwheelGrid_nodes, pinwheelGrid_magn] using
      ((NumberedGrid.isInitial_def _).mp pinwheelGrid_isInitial).2 p hp
  have hex_d : ∃ d₀ : Dir, 0 < (dirMultisetOfCounts a b c d).count d₀ := by
    by_contra! hall
    have := hall .top; have := hall .right; have := hall .bottom; have := hall .left
    simp at *; omega
  obtain ⟨d₀, hd₀⟩ := hex_d; obtain ⟨q₀, hq₀, hlt₀⟩ := hstrict d₀ hd₀
  refine ⟨hω, fun d' hd' ↦ let ⟨q, hq, hlt⟩ := hstrict d' hd'; ⟨q, hq, hlt.le⟩,
    ⟨d₀, q₀, hd₀, hq₀, hlt₀⟩, fun d' q hd' hq ↦ Or.inl ?_⟩
  obtain ⟨q', hq', hlt'⟩ := hstrict d' hd'
  exact Option.some.inj (hq'.symm.trans hq) ▸ hlt'

/-- At every node `p` of the Pinwheel $2$-grid, the multiset of guaranteed connections is empty
(`omegaStar pinwheelGrid p = 0`). -/
theorem omegaStar_pinwheelGrid_eq_zero :
    ∀ p ∈ pinwheelGrid.nodes, omegaStar pinwheelGrid p = 0 := by
  have hiter : ∀ {r}, HasValidZeroCover r → ∀ k : ℕ, HasValidZeroCover ((pinwheelRot^[k]) r) := by
    intro r hr k; induction k with
    | zero => exact hr
    | succ k ih => rw [Function.iterate_succ_apply']; exact hasValidZeroCover_pinwheelRot ih
  have hc33 : HasValidZeroCover (3, 3) := ⟨by decide, fun d ↦ by
    have w1 := validAtMostOneEq_of_strictDirCheck (p := (3, 3)) (a := 2) (b := 2) (c := 0)
      (d := 0) (by decide) (by decide)
    have w2 := validAtMostOneEq_of_strictDirCheck (p := (3, 3)) (a := 0) (b := 0) (c := 2)
      (d := 2) (by decide) (by decide)
    cases d <;> [exact ⟨_, _, w2, by simp⟩; exact ⟨_, _, w2, by simp⟩;
                 exact ⟨_, _, w1, by simp⟩; exact ⟨_, _, w1, by simp⟩]⟩
  have hc06 : HasValidZeroCover (0, 6) := ⟨by decide, fun d ↦ by
    have w1 := validAtMostOneEq_of_strictDirCheck (p := (0, 6)) (a := 0) (b := 2) (c := 0)
      (d := 0) (by decide) (by decide)
    have w2 := validAtMostOneEq_of_strictDirCheck (p := (0, 6)) (a := 0) (b := 0) (c := 2)
      (d := 0) (by decide) (by decide)
    cases d <;> [exact ⟨_, _, w1, by simp⟩; exact ⟨_, _, w2, by simp⟩;
                 exact ⟨_, _, w1, by simp⟩; exact ⟨_, _, w1, by simp⟩]⟩
  have hc45 : HasValidZeroCover (4, 5) := ⟨by decide, fun d ↦ by
    have w1 := validAtMostOneEq_of_strictDirCheck (p := (4, 5)) (a := 0) (b := 2) (c := 0)
      (d := 0) (by decide) (by decide)
    have w2 := validAtMostOneEq_of_strictDirCheck (p := (4, 5)) (a := 0) (b := 0) (c := 0)
      (d := 2) (by decide) (by decide)
    cases d <;> [exact ⟨_, _, w1, by simp⟩; exact ⟨_, _, w2, by simp⟩;
                 exact ⟨_, _, w1, by simp⟩; exact ⟨_, _, w1, by simp⟩]⟩
  have hc36 : HasValidZeroCover (3, 6) := ⟨by decide, fun d ↦ by
    have w1 := validAtMostOneEq_of_strictDirCheck (p := (3, 6)) (a := 0) (b := 1) (c := 2)
      (d := 0) (by decide) (by decide)
    have w2 := validAtMostOneEq_of_strictDirCheck (p := (3, 6)) (a := 0) (b := 0) (c := 2)
      (d := 1) (by decide) (by decide)
    have w3 := validAtMostOneEq_of_strictDirCheck (p := (3, 6)) (a := 0) (b := 2) (c := 0)
      (d := 1) (by decide) (by decide)
    cases d <;> [exact ⟨_, _, w1, by simp⟩; exact ⟨_, _, w2, by simp⟩;
                 exact ⟨_, _, w3, by simp⟩; exact ⟨_, _, w1, by simp⟩]⟩
  have hc56 : HasValidZeroCover (5, 6) := ⟨by decide, fun d ↦ by
    have w1 := validAtMostOneEq_of_strictDirCheck (p := (5, 6)) (a := 0) (b := 0) (c := 1)
      (d := 2) (by decide) (by decide)
    have w2 := validAtMostOneEq_of_strictDirCheck (p := (5, 6)) (a := 0) (b := 1) (c := 0)
      (d := 2) (by decide) (by decide)
    have w3 := validAtMostOneEq_of_strictDirCheck (p := (5, 6)) (a := 0) (b := 1) (c := 2)
      (d := 0) (by decide) (by decide)
    cases d <;> [exact ⟨_, _, w1, by simp⟩; exact ⟨_, _, w1, by simp⟩;
                 exact ⟨_, _, w2, by simp⟩; exact ⟨_, _, w3, by simp⟩]⟩
  have hc55 : HasValidZeroCover (5, 5) := ⟨by decide, fun d ↦ by
    have w1 := validAtMostOneEq_of_strictDirCheck (p := (5, 5)) (a := 2) (b := 0) (c := 0)
      (d := 1) (by decide) (by decide)
    have w2 := validAtMostOneEq_of_strictDirCheck (p := (5, 5)) (a := 2) (b := 0) (c := 1)
      (d := 0) (by decide) (by decide)
    cases d
    · have hbot : neighbor? pinwheelNodes (5, 5) .bottom = some (5, 2) := by decide
      have hleft : neighbor? pinwheelNodes (5, 5) .left = some (4, 5) := by decide
      have hm55 : pinwheelMagn (5, 5) = 3 := by decide
      have hm52 : pinwheelMagn (5, 2) = 2 := by decide
      have hm45 : pinwheelMagn (4, 5) = 2 := by decide
      have hphi : dirMultisetOfCounts 0 0 2 1 ∈ nodePhi pinwheelGrid (5, 5) := by
        rw [mem_nodePhi_iff, card_dirMultisetOfCounts, pinwheelGrid_magn, pinwheelGrid_k]
        exact ⟨by omega, fun d' ↦ by cases d' <;> simp⟩
      refine ⟨(5, 2), dirMultisetOfCounts 0 0 2 1,
        ⟨hphi, ?_, ⟨.left, (4, 5), by simp, hleft, by simp [hm45]⟩, ?_⟩, by simp⟩
      · intro d' hd'; cases d' <;>
          [simp at hd'; simp at hd'; exact ⟨(5, 2), hbot, by simp [hm52]⟩;
           exact ⟨(4, 5), hleft, by simp [hm45]⟩]
      · intro d' q hd' hq; cases d' <;>
          [simp at hd'; simp at hd'; exact Or.inr (Option.some.inj (hq.symm.trans hbot));
           (have hq45 := Option.some.inj (hq.symm.trans hleft); subst hq45
            exact Or.inl (by simp [hm45]))]
    · exact ⟨_, _, w1, by simp⟩
    · exact ⟨_, _, w1, by simp⟩
    · exact ⟨_, _, w2, by simp⟩⟩
  have horbits : ∀ p ∈ pinwheelNodes,
      ∃ r ∈ ({(3, 3), (0, 6), (4, 5), (3, 6), (5, 6), (5, 5)} : Finset (ℕ × ℕ)),
        ∃ k ∈ Finset.range 4, p = (pinwheelRot^[k]) r := by decide
  intro p hp; rw [pinwheelGrid_nodes] at hp
  obtain ⟨r, hr, k, _, rfl⟩ := horbits p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact omegaStar_eq_zero_of_hasValidZeroCover (hiter hc33 k)
  · exact omegaStar_eq_zero_of_hasValidZeroCover (hiter hc06 k)
  · exact omegaStar_eq_zero_of_hasValidZeroCover (hiter hc45 k)
  · exact omegaStar_eq_zero_of_hasValidZeroCover (hiter hc36 k)
  · exact omegaStar_eq_zero_of_hasValidZeroCover (hiter hc56 k)
  · exact omegaStar_eq_zero_of_hasValidZeroCover (hiter hc55 k)

/-! ### Explicit Solution and Unique Solvability of the Pinwheel -/

private def normEdgePair (u v : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2) then (u, v) else (v, u)

private theorem normEdgePair_comm (u v : ℕ × ℕ) : normEdgePair u v = normEdgePair v u := by
  dsimp only [normEdgePair]
  split_ifs with h1 h2
  · have : u = v := Prod.ext (by omega) (by omega)
    subst this; rfl
  · rfl
  · rfl
  · exfalso; omega

private def pinwheelDoubleList : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((4, 5), (5, 5)), ((1, 4), (1, 5)), ((1, 1), (2, 1)), ((5, 1), (5, 2))]

private def pinwheelSingleList : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((3, 3), (3, 6)), ((0, 3), (3, 3)), ((3, 0), (3, 3)), ((3, 3), (6, 3)),
   ((3, 6), (5, 6)), ((5, 5), (5, 6)), ((5, 6), (6, 6)), ((6, 3), (6, 6)),
   ((0, 3), (0, 5)), ((0, 5), (1, 5)), ((0, 5), (0, 6)), ((0, 6), (3, 6)),
   ((1, 0), (3, 0)), ((1, 0), (1, 1)), ((0, 0), (1, 0)), ((0, 0), (0, 3)),
   ((6, 1), (6, 3)), ((5, 1), (6, 1)), ((6, 0), (6, 1)), ((3, 0), (6, 0))]

private def pinwheelSolutionMultAux (u v : ℕ × ℕ) : ℕ :=
  let pq := normEdgePair u v
  if pq ∈ pinwheelDoubleList then 2
  else if pq ∈ pinwheelSingleList then 1
  else 0

private theorem pinwheelSolutionMultAux_comm (u v : ℕ × ℕ) :
    pinwheelSolutionMultAux u v = pinwheelSolutionMultAux v u := by
  simp only [pinwheelSolutionMultAux, normEdgePair_comm u v]

/-- Edge multiplicities of the unique solution to the Pinwheel $2$-grid. -/
def pinwheelSolutionMult : Sym2 (ℕ × ℕ) → ℕ :=
  Sym2.lift ⟨pinwheelSolutionMultAux, pinwheelSolutionMultAux_comm⟩

private theorem pinwheelSolutionMult_mk (u v : ℕ × ℕ) :
    pinwheelSolutionMult s(u, v) = pinwheelSolutionMultAux u v := rfl

private theorem mem_active_list_of_solutionMult_pos {u v : ℕ × ℕ}
    (h : 0 < pinwheelSolutionMult s(u, v)) :
    normEdgePair u v ∈ pinwheelDoubleList ++ pinwheelSingleList := by
  rw [pinwheelSolutionMult_mk] at h
  by_contra hnot
  rw [List.mem_append, not_or] at hnot
  simp [pinwheelSolutionMultAux, hnot.1, hnot.2] at h

private theorem sym2_normEdgePair (u v : ℕ × ℕ) :
    s((normEdgePair u v).1, (normEdgePair u v).2) = s(u, v) := by
  dsimp only [normEdgePair]; split_ifs <;> [rfl; exact Sym2.eq_swap]

/-- The unique solved $2$-grid completing `pinwheelGrid`. -/
def pinwheelSolution : NumberedGrid where
  k := 2
  k_pos := Nat.zero_lt_two
  nodes := pinwheelNodes
  magn := fun _ ↦ 0
  magn_support := fun _ _ ↦ rfl
  mult := pinwheelSolutionMult
  mult_le_k := Sym2.ind fun u v ↦ by
    rw [pinwheelSolutionMult_mk]; dsimp only [pinwheelSolutionMultAux]; split_ifs <;> decide
  mult_support := fun u v hne ↦ by
    have hall : ∀ pq ∈ pinwheelDoubleList ++ pinwheelSingleList,
        AreNeighbors pinwheelNodes pq.1 pq.2 := by decide
    have hmem := mem_active_list_of_solutionMult_pos (Nat.pos_of_ne_zero hne)
    have hnbr_pq := hall _ hmem
    rcases Sym2.eq_iff.mp (sym2_normEdgePair u v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hnbr_pq; exact ⟨hnbr_pq.mem.1, hnbr_pq.mem.2, hnbr_pq⟩
    · rw [h1, h2] at hnbr_pq
      exact ⟨hnbr_pq.mem.2, hnbr_pq.mem.1, areNeighbors_comm.mp hnbr_pq⟩

@[simp] theorem pinwheelSolution_k : pinwheelSolution.k = 2 := by rfl
@[simp] theorem pinwheelSolution_nodes : pinwheelSolution.nodes = pinwheelNodes := by rfl
@[simp] theorem pinwheelSolution_magn (p : ℕ × ℕ) : pinwheelSolution.magn p = 0 := by rfl
@[simp] theorem pinwheelSolution_mult (e : Sym2 (ℕ × ℕ)) :
    pinwheelSolution.mult e = pinwheelSolutionMult e := by rfl

private theorem walk_pinwheelRot {S : NumberedGrid} (hSn : S.nodes = pinwheelNodes)
    (hrot_mult : ∀ u v, S.mult s(pinwheelRot u, pinwheelRot v) = S.mult s(u, v))
    {x y : ℕ × ℕ} (w : S.toGraph.Walk x y) (hy : y ∈ pinwheelNodes) :
    S.toGraph.Reachable (pinwheelRot x) (pinwheelRot y) := by
  induction w with
  | nil =>
    refine Graph.Reachable.refl ?_
    rw [NumberedGrid.vertexSet_toGraph, hSn, Finset.mem_coe]
    exact pinwheelRot_mem_iff.mpr hy
  | @cons a b _ e hlink _ ih =>
    obtain ⟨ha, hb, hne, _, hlt⟩ := (S.isLink_toGraph_iff e a b).mp hlink
    have ha' : pinwheelRot a ∈ S.nodes := hSn ▸ pinwheelRot_mem_iff.mpr (hSn ▸ ha)
    have hb' : pinwheelRot b ∈ S.nodes := hSn ▸ pinwheelRot_mem_iff.mpr (hSn ▸ hb)
    have hlink' : S.toGraph.IsLink (s(pinwheelRot a, pinwheelRot b), 0)
        (pinwheelRot a) (pinwheelRot b) :=
      ⟨ha', hb', fun h ↦ hne (pinwheelRot_injective h), rfl,
        by rw [hrot_mult]; exact Nat.pos_of_ne_zero (by omega)⟩
    exact hlink'.reachable.trans (ih hy)

/-- `pinwheelSolution` solves `pinwheelGrid`. -/
theorem pinwheelSolution_solves : pinwheelSolution.Solves pinwheelGrid := by
  rw [NumberedGrid.solves_iff]
  refine ⟨by simp, by simp, fun _ ↦ Nat.zero_le _, fun _ _ ↦ by simp, ?_, ?_, ?_⟩
  · intro p hp; rw [pinwheelGrid_nodes] at hp
    rw [pinwheelSolution.incidenceCount_toGraph_eq_sum_neighbors,
      pinwheelGrid.incidenceCount_toGraph_eq_sum_neighbors]
    simp only [pinwheelSolution_nodes, pinwheelSolution_mult, pinwheelSolutionMult_mk,
      pinwheelGrid_mult, Finset.sum_const_zero, zero_add, pinwheelGrid_magn]
    revert p hp; decide
  · rw [NumberedGrid.isNonCrossing_def]
    have hnc_pairs : ∀ p₁ ∈ pinwheelDoubleList ++ pinwheelSingleList,
        ∀ p₂ ∈ pinwheelDoubleList ++ pinwheelSingleList,
          ¬ EdgesCross p₁.1 p₁.2 p₂.1 p₂.2 := by decide
    intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
    rw [pinwheelSolution_mult] at hm₁ hm₂
    have hp₁ := mem_active_list_of_solutionMult_pos hm₁
    have hp₂ := mem_active_list_of_solutionMult_pos hm₂
    have hc₁ : EdgesCross (normEdgePair u₁ v₁).1 (normEdgePair u₁ v₁).2 u₂ v₂ := by
      rcases Sym2.eq_iff.mp (sym2_normEdgePair u₁ v₁) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hcross
      · rw [h1, h2]; exact (edgesCross_swap_left _ _ _ _).mpr hcross
    have hc₂ : EdgesCross (normEdgePair u₁ v₁).1 (normEdgePair u₁ v₁).2
        (normEdgePair u₂ v₂).1 (normEdgePair u₂ v₂).2 := by
      rcases Sym2.eq_iff.mp (sym2_normEdgePair u₂ v₂) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hc₁
      · rw [h1, h2]; exact (edgesCross_swap_right _ _ _ _).mpr hc₁
    exact hnc_pairs _ hp₁ _ hp₂ hc₂
  · have hrot_mult : ∀ u v,
        pinwheelSolution.mult s(pinwheelRot u, pinwheelRot v) =
          pinwheelSolution.mult s(u, v) := by
      have hall : ∀ u' ∈ pinwheelNodes, ∀ v' ∈ neighborFinset pinwheelNodes u',
          pinwheelSolutionMultAux (pinwheelRot u') (pinwheelRot v') =
            pinwheelSolutionMultAux u' v' := by decide
      intro u v
      by_cases hnbr : AreNeighbors pinwheelNodes u v
      · rw [pinwheelSolution_mult, pinwheelSolution_mult, pinwheelSolutionMult_mk,
          pinwheelSolutionMult_mk]
        exact hall u hnbr.mem.1 v hnbr
      · have hnbr' : ¬ AreNeighbors pinwheelNodes (pinwheelRot u) (pinwheelRot v) :=
          mt areNeighbors_pinwheelRot_iff.mp hnbr
        rw [pinwheelSolution.mult_eq_zero_of_not_areNeighbors (by simpa using hnbr'),
          pinwheelSolution.mult_eq_zero_of_not_areNeighbors (by simpa using hnbr)]
    have hlink : ∀ {u v}, u ∈ pinwheelNodes → v ∈ pinwheelNodes → u ≠ v →
        0 < pinwheelSolutionMultAux u v → pinwheelSolution.toGraph.Reachable u v :=
      fun hu hv hne hm ↦ Graph.IsLink.reachable (e := (s(_, _), 0))
        ((NumberedGrid.isLink_toGraph_iff pinwheelSolution _ _ _).mpr
          ⟨by simpa using hu, by simpa using hv, hne, rfl,
            by simpa [pinwheelSolutionMult_mk] using hm⟩)
    have r36 := hlink (u := (3, 3)) (v := (3, 6)) (by decide) (by decide) (by decide) (by decide)
    have r56 := r36.trans
      (hlink (u := (3, 6)) (v := (5, 6)) (by decide) (by decide) (by decide) (by decide))
    have r66 := r56.trans
      (hlink (u := (5, 6)) (v := (6, 6)) (by decide) (by decide) (by decide) (by decide))
    have r55 := r56.trans
      (hlink (u := (5, 6)) (v := (5, 5)) (by decide) (by decide) (by decide) (by decide))
    have r45 := r55.trans
      (hlink (u := (5, 5)) (v := (4, 5)) (by decide) (by decide) (by decide) (by decide))
    have hiter : ∀ {q}, q ∈ pinwheelNodes → pinwheelSolution.toGraph.Reachable (3, 3) q →
        ∀ k : ℕ, (pinwheelRot^[k]) q ∈ pinwheelNodes ∧
          pinwheelSolution.toGraph.Reachable (3, 3) ((pinwheelRot^[k]) q) := by
      intro q hq hr k; induction k with
      | zero => exact ⟨hq, hr⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hfix : pinwheelRot (3, 3) = (3, 3) := by decide
        exact ⟨pinwheelRot_mem_iff.mpr ih.1,
          ih.2.elim fun w ↦ hfix ▸ walk_pinwheelRot pinwheelSolution_nodes hrot_mult w ih.1⟩
    have horbits : ∀ y ∈ pinwheelNodes,
        ∃ r ∈ ({(3, 3), (6, 6), (4, 5), (3, 6), (5, 6), (5, 5)} : Finset (ℕ × ℕ)),
          ∃ k ∈ Finset.range 4, y = (pinwheelRot^[k]) r := by decide
    have h33_mem : (3, 3) ∈ V(pinwheelSolution.toGraph) := by
      rw [NumberedGrid.vertexSet_toGraph, pinwheelSolution_nodes, Finset.mem_coe]; decide
    have hall : ∀ y ∈ pinwheelNodes, pinwheelSolution.toGraph.Reachable (3, 3) y := fun y hy ↦ by
      obtain ⟨r, hr, k, _, rfl⟩ := horbits y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hiter (by decide) (Graph.Reachable.refl h33_mem) k).2
      · exact (hiter (by decide) r66 k).2
      · exact (hiter (by decide) r45 k).2
      · exact (hiter (by decide) r36 k).2
      · exact (hiter (by decide) r56 k).2
      · exact (hiter (by decide) r55 k).2
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨(3, 3), h33_mem⟩, fun x y hx hy ↦ ?_⟩
    rw [NumberedGrid.vertexSet_toGraph, pinwheelSolution_nodes, Finset.mem_coe] at hx hy
    exact (hall x hx).symm.trans (hall y hy)

/-! ### Rotational Transport of Solutions and Quadrant Uniqueness Proof -/

private def pullRotGrid (S : NumberedGrid) (hSn : S.nodes = pinwheelNodes) : NumberedGrid where
  k := S.k
  k_pos := S.k_pos
  nodes := pinwheelNodes
  magn := fun p ↦ S.magn (pinwheelRot p)
  magn_support := fun p hp ↦ S.magn_support _ (hSn ▸ mt pinwheelRot_mem_iff.mp hp)
  mult := fun e ↦ S.mult (e.map pinwheelRot)
  mult_le_k := fun e ↦ S.mult_le_k _
  mult_support := fun u v hne ↦ by
    rw [sym2_map_pair] at hne
    obtain ⟨hu, hv, hnbr⟩ := S.mult_support _ _ hne
    rw [hSn] at hu hv hnbr
    exact ⟨pinwheelRot_mem_iff.mp hu, pinwheelRot_mem_iff.mp hv,
      areNeighbors_pinwheelRot_iff.mp hnbr⟩

private theorem walk_pullRotGrid {S : NumberedGrid} (hSn : S.nodes = pinwheelNodes)
    {a b : ℕ × ℕ} (w : S.toGraph.Walk a b) (hb : b ∈ pinwheelNodes) :
    (pullRotGrid S hSn).toGraph.Reachable (pinwheelRotInv a) (pinwheelRotInv b) := by
  let S' := pullRotGrid S hSn
  induction w with
  | nil =>
    refine Graph.Reachable.refl ?_
    rw [NumberedGrid.vertexSet_toGraph]
    exact pinwheelRotInv_mem_iff.mpr hb
  | @cons c d _ e hlink _ ih =>
    obtain ⟨hc, hd, hne, _, hlt⟩ := (S.isLink_toGraph_iff e c d).mp hlink
    rw [hSn] at hc hd
    have hne' : pinwheelRotInv c ≠ pinwheelRotInv d := fun h ↦ by
      have := congrArg pinwheelRot h
      rw [pinwheelRot_inv_apply, pinwheelRot_inv_apply] at this; exact hne this
    have hmult' : 0 < S'.mult s(pinwheelRotInv c, pinwheelRotInv d) := by
      change 0 < S.mult (s(pinwheelRotInv c, pinwheelRotInv d).map pinwheelRot)
      rw [sym2_map_pair, pinwheelRot_inv_apply, pinwheelRot_inv_apply]; omega
    have hlink' : S'.toGraph.IsLink (s(pinwheelRotInv c, pinwheelRotInv d), 0)
        (pinwheelRotInv c) (pinwheelRotInv d) :=
      ⟨pinwheelRotInv_mem_iff.mpr hc, pinwheelRotInv_mem_iff.mpr hd, hne', rfl, hmult'⟩
    exact hlink'.reachable.trans (ih hb)

private theorem pullRotGrid_solves {S : NumberedGrid} (hS : S.Solves pinwheelGrid)
    (hSn : S.nodes = pinwheelNodes) :
    (pullRotGrid S hSn).Solves pinwheelGrid := by
  obtain ⟨hSk, _, _, hSm, hdeg, hnc, hconn⟩ := (S.solves_iff pinwheelGrid).mp hS
  rw [pinwheelGrid_nodes] at hSm hdeg
  let S' := pullRotGrid S hSn
  rw [NumberedGrid.solves_iff]
  refine ⟨hSk, pinwheelGrid_nodes.symm, fun e ↦ by rw [pinwheelGrid_mult]; exact Nat.zero_le _,
    fun p hp ↦ hSm _ (pinwheelRot_mem_iff.mpr (pinwheelGrid_nodes ▸ hp)), ?_, ?_, ?_⟩
  · intro p hp; rw [pinwheelGrid_nodes] at hp
    have hdeg0 : pinwheelGrid.toGraph.incidenceCount p = 0 := by
      rw [pinwheelGrid.incidenceCount_toGraph_eq_sum_neighbors]; simp
    have hdeg0' : pinwheelGrid.toGraph.incidenceCount (pinwheelRot p) = 0 := by
      rw [pinwheelGrid.incidenceCount_toGraph_eq_sum_neighbors]; simp
    have hdeg_rot := hdeg (pinwheelRot p) (pinwheelRot_mem_iff.mpr hp)
    rw [hdeg0', zero_add, pinwheelGrid_magn, pinwheelMagn_pinwheelRot] at hdeg_rot
    rw [hdeg0, zero_add, pinwheelGrid_magn, ← hdeg_rot, S'.incidenceCount_toGraph_eq_sum_neighbors,
      S.incidenceCount_toGraph_eq_sum_neighbors, hSn]
    refine Finset.sum_bij (fun q _ ↦ pinwheelRot q) ?_ ?_ ?_ ?_
    · exact fun _ hq ↦ areNeighbors_pinwheelRot_iff.mpr hq
    · exact fun _ _ _ _ h ↦ pinwheelRot_injective h
    · intro q' hq'
      have hq_nbr : AreNeighbors pinwheelNodes (pinwheelRot p) q' := hq'
      rw [← pinwheelRot_inv_apply q'] at hq_nbr
      exact ⟨pinwheelRotInv q', areNeighbors_pinwheelRot_iff.mp hq_nbr, pinwheelRot_inv_apply q'⟩
    · exact fun _ _ ↦ rfl
  · rw [NumberedGrid.isNonCrossing_def] at hnc ⊢
    intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
    have hs₁ := S'.mult_support u₁ v₁ (Nat.ne_of_gt hm₁)
    have hs₂ := S'.mult_support u₂ v₂ (Nat.ne_of_gt hm₂)
    exact hnc (pinwheelRot u₁) (pinwheelRot v₁) (pinwheelRot u₂) (pinwheelRot v₂)
      (by simpa [S', pullRotGrid, sym2_map_pair] using hm₁)
      (by simpa [S', pullRotGrid, sym2_map_pair] using hm₂)
      (edgesCross_pinwheelRot hs₁.1 hs₁.2.1 hs₂.1 hs₂.2.1 hcross)
  · rw [Graph.connected_iff_forall_reachable]
    have h33 : (3, 3) ∈ V(S'.toGraph) := by
      rw [NumberedGrid.vertexSet_toGraph]; exact (by decide : (3, 3) ∈ pinwheelNodes)
    refine ⟨⟨(3, 3), h33⟩, fun x y hx hy ↦ ?_⟩
    have hxN : x ∈ pinwheelNodes := hx; have hyN : y ∈ pinwheelNodes := hy
    have hr := hconn.reachable (by simpa [hSn] using pinwheelRot_mem_iff.mpr hxN)
      (by simpa [hSn] using pinwheelRot_mem_iff.mpr hyN)
    exact hr.elim fun w ↦ by
      simpa only [pinwheelRotInv_apply] using
        walk_pullRotGrid hSn w (pinwheelRot_mem_iff.mpr hyN)

private def boundaryEdges (U : Finset (ℕ × ℕ)) : Finset (Sym2 (ℕ × ℕ)) :=
  U.biUnion fun u ↦ ((neighborFinset pinwheelNodes u) \ U).image fun v ↦ s(u, v)

private theorem false_of_boundaryEdges_mult_zero {S : NumberedGrid}
    (hS : S.Solves pinwheelGrid) {U : Finset (ℕ × ℕ)} {x₀ : ℕ × ℕ}
    (hx₀U : x₀ ∈ U) (hx₀N : x₀ ∈ pinwheelNodes) (h33 : (3, 3) ∉ U)
    (hzero : ∀ e ∈ boundaryEdges U, S.mult e = 0) : False := by
  obtain ⟨_, hSn, _, _, _, _, hconn⟩ := (S.solves_iff pinwheelGrid).mp hS
  rw [pinwheelGrid_nodes] at hSn
  have hr := hconn.reachable (by simpa [hSn] using hx₀N)
    (by simpa [hSn] using (by decide : (3, 3) ∈ pinwheelNodes))
  refine hr.elim fun w ↦ h33 ?_
  have hwalk : ∀ {a b}, S.toGraph.Walk a b → a ∈ U → b ∈ U := by
    intro a b w ha; induction w with
    | nil => exact ha
    | @cons c d _ e hlink _ ih =>
      apply ih; by_contra hd
      have hlt : e.2 < S.mult s(c, d) := ((S.isLink_toGraph_iff e c d).mp hlink).2.2.2.2
      have hnbr : d ∈ neighborFinset pinwheelNodes c := by
        simpa [hSn] using (S.mult_support c d (by omega)).2.2
      have hz := hzero _ (Finset.mem_biUnion.mpr ⟨c, ha,
        Finset.mem_image.mpr ⟨d, Finset.mem_sdiff.mpr ⟨hnbr, hd⟩, rfl⟩⟩)
      omega
  exact hwalk w hx₀U

private theorem cut_top_right {S : NumberedGrid} (hS : S.Solves pinwheelGrid)
    (h1 : S.mult s((1, 5), (4, 5)) = 0) (h2 : S.mult s((5, 2), (5, 5)) = 0)
    (h3 : S.mult s((3, 6), (5, 6)) = 0) (h4 : S.mult s((6, 6), (6, 3)) = 0) : False := by
  let U : Finset (ℕ × ℕ) := {(4, 5), (5, 5), (5, 6), (6, 6)}
  have hbnd : ∀ e ∈ boundaryEdges U,
      e = s((1, 5), (4, 5)) ∨ e = s((5, 2), (5, 5)) ∨
      e = s((3, 6), (5, 6)) ∨ e = s((6, 6), (6, 3)) := by decide
  refine false_of_boundaryEdges_mult_zero hS (U := U) (x₀ := (4, 5))
    (by decide) (by decide) (by decide) fun e he ↦ ?_
  rcases hbnd e he with rfl | rfl | rfl | rfl <;> assumption

private theorem cut_top_left {S : NumberedGrid} (hS : S.Solves pinwheelGrid)
    (h1 : S.mult s((0, 6), (3, 6)) = 0) (h2 : S.mult s((0, 3), (0, 5)) = 0)
    (h3 : S.mult s((1, 5), (4, 5)) = 0) (h4 : S.mult s((1, 1), (1, 4)) = 0) : False := by
  let U : Finset (ℕ × ℕ) := {(0, 6), (0, 5), (1, 5), (1, 4)}
  have hbnd : ∀ e ∈ boundaryEdges U,
      e = s((0, 6), (3, 6)) ∨ e = s((0, 3), (0, 5)) ∨
      e = s((1, 5), (4, 5)) ∨ e = s((1, 1), (1, 4)) := by decide
  refine false_of_boundaryEdges_mult_zero hS (U := U) (x₀ := (0, 6))
    (by decide) (by decide) (by decide) fun e he ↦ ?_
  rcases hbnd e he with rfl | rfl | rfl | rfl <;> assumption

private theorem sum_neighbors_of_solves {S : NumberedGrid} (hS : S.Solves pinwheelGrid)
    {p : ℕ × ℕ} (hp : p ∈ pinwheelNodes) :
    ∑ q ∈ neighborFinset pinwheelNodes p, S.mult s(p, q) = pinwheelMagn p := by
  obtain ⟨_, hSn, _, _, hdeg, _, _⟩ := (S.solves_iff pinwheelGrid).mp hS
  rw [pinwheelGrid_nodes] at hSn hdeg
  have hd := hdeg p hp
  have hdeg0 : pinwheelGrid.toGraph.incidenceCount p = 0 := by
    rw [pinwheelGrid.incidenceCount_toGraph_eq_sum_neighbors]; simp
  rw [S.incidenceCount_toGraph_eq_sum_neighbors, hSn, hdeg0, zero_add, pinwheelGrid_magn] at hd
  exact hd

private theorem deg_pair {S : NumberedGrid} (hS : S.Solves pinwheelGrid)
    {p q₁ q₂ : ℕ × ℕ} (m : ℕ) (hp : p ∈ pinwheelNodes) (hne : q₁ ≠ q₂)
    (hnbr : neighborFinset pinwheelNodes p = {q₁, q₂}) (hm : pinwheelMagn p = m) :
    S.mult s(p, q₁) + S.mult s(p, q₂) = m := by
  have hd := sum_neighbors_of_solves hS hp
  rw [hnbr, Finset.sum_pair hne, hm] at hd; exact hd

private theorem deg_triple {S : NumberedGrid} (hS : S.Solves pinwheelGrid)
    {p q₁ q₂ q₃ : ℕ × ℕ} (m : ℕ) (hp : p ∈ pinwheelNodes)
    (h1 : q₁ ∉ ({q₂, q₃} : Finset (ℕ × ℕ))) (h23 : q₂ ≠ q₃)
    (hnbr : neighborFinset pinwheelNodes p = {q₁, q₂, q₃}) (hm : pinwheelMagn p = m) :
    S.mult s(p, q₁) + S.mult s(p, q₂) + S.mult s(p, q₃) = m := by
  have hd := sum_neighbors_of_solves hS hp
  rw [hnbr, Finset.sum_insert h1, Finset.sum_pair h23, ← add_assoc, hm] at hd; exact hd

private theorem top_quadrant_degrees {S : NumberedGrid} (hS : S.Solves pinwheelGrid) :
    S.mult s((1, 5), (4, 5)) + S.mult s((4, 5), (5, 5)) = 2 ∧
    S.mult s((4, 5), (5, 5)) + S.mult s((5, 5), (5, 6)) + S.mult s((5, 2), (5, 5)) = 3 ∧
    S.mult s((3, 3), (3, 6)) + S.mult s((0, 6), (3, 6)) + S.mult s((3, 6), (5, 6)) = 3 ∧
    S.mult s((3, 6), (5, 6)) + S.mult s((5, 5), (5, 6)) + S.mult s((5, 6), (6, 6)) = 3 ∧
    S.mult s((5, 6), (6, 6)) + S.mult s((6, 6), (6, 3)) = 2 ∧
    S.mult s((0, 5), (0, 6)) + S.mult s((0, 6), (3, 6)) = 2 ∧
    S.mult s((0, 5), (0, 6)) + S.mult s((0, 5), (1, 5)) + S.mult s((0, 3), (0, 5)) = 3 ∧
    S.mult s((0, 5), (1, 5)) + S.mult s((1, 4), (1, 5)) + S.mult s((1, 5), (4, 5)) = 3 ∧
    S.mult s((1, 4), (1, 5)) + S.mult s((1, 1), (1, 4)) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Sym2.eq_swap] using deg_pair hS (p := (4, 5)) (q₁ := (1, 5)) (q₂ := (5, 5)) 2
      (by decide) (by decide) (by decide) (by decide)
  · have h := deg_triple hS (p := (5, 5)) (q₁ := (4, 5)) (q₂ := (5, 6)) (q₃ := (5, 2)) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show s((5, 5), (4, 5)) = s((4, 5), (5, 5)) from Sym2.eq_swap,
      show s((5, 5), (5, 2)) = s((5, 2), (5, 5)) from Sym2.eq_swap] at h
  · have h := deg_triple hS (p := (3, 6)) (q₁ := (3, 3)) (q₂ := (0, 6)) (q₃ := (5, 6)) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show s((3, 6), (3, 3)) = s((3, 3), (3, 6)) from Sym2.eq_swap,
      show s((3, 6), (0, 6)) = s((0, 6), (3, 6)) from Sym2.eq_swap] at h
  · have h := deg_triple hS (p := (5, 6)) (q₁ := (3, 6)) (q₂ := (5, 5)) (q₃ := (6, 6)) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show s((5, 6), (3, 6)) = s((3, 6), (5, 6)) from Sym2.eq_swap,
      show s((5, 6), (5, 5)) = s((5, 5), (5, 6)) from Sym2.eq_swap] at h
  · have h := deg_pair hS (p := (6, 6)) (q₁ := (5, 6)) (q₂ := (6, 3)) 2
      (by decide) (by decide) (by decide) (by decide)
    rwa [show s((6, 6), (5, 6)) = s((5, 6), (6, 6)) from Sym2.eq_swap] at h
  · have h := deg_pair hS (p := (0, 6)) (q₁ := (0, 5)) (q₂ := (3, 6)) 2
      (by decide) (by decide) (by decide) (by decide)
    rwa [show s((0, 6), (0, 5)) = s((0, 5), (0, 6)) from Sym2.eq_swap] at h
  · have h := deg_triple hS (p := (0, 5)) (q₁ := (0, 6)) (q₂ := (1, 5)) (q₃ := (0, 3)) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show s((0, 5), (0, 3)) = s((0, 3), (0, 5)) from Sym2.eq_swap] at h
  · have h := deg_triple hS (p := (1, 5)) (q₁ := (0, 5)) (q₂ := (1, 4)) (q₃ := (4, 5)) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show s((1, 5), (0, 5)) = s((0, 5), (1, 5)) from Sym2.eq_swap,
      show s((1, 5), (1, 4)) = s((1, 4), (1, 5)) from Sym2.eq_swap] at h
  · have h := deg_pair hS (p := (1, 4)) (q₁ := (1, 5)) (q₂ := (1, 1)) 2
      (by decide) (by decide) (by decide) (by decide)
    rwa [show s((1, 4), (1, 1)) = s((1, 1), (1, 4)) from Sym2.eq_swap] at h

private theorem mult_eq_zero_of_cross_of_solves {S : NumberedGrid} (hS : S.Solves pinwheelGrid)
    {u₁ v₁ u₂ v₂ : ℕ × ℕ} (hpos : 0 < S.mult s(u₁, v₁)) (hcross : EdgesCross u₁ v₁ u₂ v₂) :
    S.mult s(u₂, v₂) = 0 := by
  by_contra hne
  exact (NumberedGrid.isNonCrossing_def S).mp ((S.solves_iff pinwheelGrid).mp hS).2.2.2.2.2.1
    u₁ v₁ u₂ v₂ hpos (Nat.pos_of_ne_zero hne) hcross

private theorem mult_center_top_ne_two {S : NumberedGrid} (hS : S.Solves pinwheelGrid) :
    S.mult s((3, 3), (3, 6)) ≠ 2 := by
  intro h2
  have hSk : S.k = 2 := by simpa using ((S.solves_iff pinwheelGrid).mp hS).1
  have hle : ∀ e, S.mult e ≤ 2 := fun e ↦ hSk ▸ S.mult_le_k e
  have hc_15_45 := mult_eq_zero_of_cross_of_solves hS (u₁ := (3, 3)) (v₁ := (3, 6))
    (u₂ := (1, 5)) (v₂ := (4, 5)) (by omega) (by decide)
  obtain ⟨hd_45, hd_55, hd_36, hd_56, hd_66, hd_06, hd_05, hd_15, hd_14⟩ :=
    top_quadrant_degrees hS
  have := hle s((5, 6), (6, 6)); have := hle s((1, 4), (1, 5))
  rcases (by omega : S.mult s((3, 6), (5, 6)) = 0 ∨ S.mult s((0, 6), (3, 6)) = 0) with h0 | h0
  · exact cut_top_right hS hc_15_45 (by omega) h0 (by omega)
  · exact cut_top_left hS h0 (by omega) hc_15_45 (by omega)

private theorem center_edges_eq_one_of_solves {S : NumberedGrid} (hS : S.Solves pinwheelGrid) :
    S.mult s((3, 3), (3, 6)) = 1 ∧ S.mult s((3, 3), (0, 3)) = 1 ∧
    S.mult s((3, 3), (3, 0)) = 1 ∧ S.mult s((3, 3), (6, 3)) = 1 := by
  obtain ⟨hSk, hSn, _, _, _, _, _⟩ := (S.solves_iff pinwheelGrid).mp hS
  rw [pinwheelGrid_k] at hSk; rw [pinwheelGrid_nodes] at hSn
  have hle : ∀ e, S.mult e ≤ 2 := fun e ↦ hSk ▸ S.mult_le_k e
  let S₁ := pullRotGrid S hSn; have hS₁ := pullRotGrid_solves hS hSn
  let S₂ := pullRotGrid S₁ rfl; have hS₂ := pullRotGrid_solves hS₁ rfl
  let S₃ := pullRotGrid S₂ rfl; have hS₃ := pullRotGrid_solves hS₂ rfl
  have hn0 := mult_center_top_ne_two hS
  have hn1 : S.mult s((3, 3), (0, 3)) ≠ 2 := by
    have heq : (s((3, 3), (3, 6)) : Sym2 (ℕ × ℕ)).map pinwheelRot = s((3, 3), (0, 3)) := by decide
    simpa only [S₁, pullRotGrid, heq] using mult_center_top_ne_two hS₁
  have hn2 : S.mult s((3, 3), (3, 0)) ≠ 2 := by
    have heq : ((s((3, 3), (3, 6)) : Sym2 (ℕ × ℕ)).map pinwheelRot).map pinwheelRot =
        s((3, 3), (3, 0)) := by decide
    simpa only [S₁, S₂, pullRotGrid, heq] using mult_center_top_ne_two hS₂
  have hn3 : S.mult s((3, 3), (6, 3)) ≠ 2 := by
    have heq : (((s((3, 3), (3, 6)) : Sym2 (ℕ × ℕ)).map pinwheelRot).map pinwheelRot).map
        pinwheelRot = s((3, 3), (6, 3)) := by decide
    simpa only [S₁, S₂, S₃, pullRotGrid, heq] using mult_center_top_ne_two hS₃
  have := hle s((3, 3), (3, 6)); have := hle s((3, 3), (0, 3))
  have := hle s((3, 3), (3, 0)); have := hle s((3, 3), (6, 3))
  have hd33 : S.mult s((3, 3), (3, 6)) + S.mult s((3, 3), (0, 3)) +
      S.mult s((3, 3), (3, 0)) + S.mult s((3, 3), (6, 3)) = 4 := by
    have h := sum_neighbors_of_solves hS (p := (3, 3)) (by decide)
    have hnbr : neighborFinset pinwheelNodes (3, 3) =
        {(3, 6), (0, 3), (3, 0), (6, 3)} := by decide
    rw [hnbr, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at h
    have hm : pinwheelMagn (3, 3) = 4 := by decide
    omega
  omega

private def pinwheelRepPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((3, 3), (3, 6)), ((1, 5), (4, 5)), ((4, 5), (5, 5)), ((5, 5), (5, 6)),
   ((3, 6), (5, 6)), ((5, 6), (6, 6)), ((6, 6), (6, 3))]

private theorem rep_edges_eq_of_solves {S : NumberedGrid} (hS : S.Solves pinwheelGrid) :
    ∀ pq ∈ pinwheelRepPairs, S.mult s(pq.1, pq.2) = pinwheelSolution.mult s(pq.1, pq.2) := by
  obtain ⟨hc_top, hc_left, _, hc_right⟩ := center_edges_eq_one_of_solves hS
  have hc_15_45 := mult_eq_zero_of_cross_of_solves hS (u₁ := (3, 3)) (v₁ := (3, 6))
    (u₂ := (1, 5)) (v₂ := (4, 5)) (by omega) (by decide)
  have hc_52_55 := mult_eq_zero_of_cross_of_solves hS (u₁ := (3, 3)) (v₁ := (6, 3))
    (u₂ := (5, 2)) (v₂ := (5, 5)) (by omega) (by decide)
  have hc_11_14 := mult_eq_zero_of_cross_of_solves hS (u₁ := (3, 3)) (v₁ := (0, 3))
    (u₂ := (1, 1)) (v₂ := (1, 4)) (by omega) (by decide)
  obtain ⟨hd_45, hd_55, hd_36, hd_56, hd_66, hd_06, hd_05, hd_15, hd_14⟩ :=
    top_quadrant_degrees hS
  have h36_56_ne0 : S.mult s((3, 6), (5, 6)) ≠ 0 := fun h0 ↦
    cut_top_right hS hc_15_45 hc_52_55 h0 (by omega)
  have h06_36_ne0 : S.mult s((0, 6), (3, 6)) ≠ 0 := fun h0 ↦
    cut_top_left hS h0 (by omega) hc_15_45 hc_11_14
  intro pq hpq
  rw [pinwheelSolution_mult, pinwheelSolutionMult_mk]
  simp only [pinwheelRepPairs, List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc_top.trans (by decide)
  · exact hc_15_45.trans (by decide)
  · exact (show S.mult s((4, 5), (5, 5)) = 2 by omega).trans (by decide)
  · exact (show S.mult s((5, 5), (5, 6)) = 1 by omega).trans (by decide)
  · exact (show S.mult s((3, 6), (5, 6)) = 1 by omega).trans (by decide)
  · exact (show S.mult s((5, 6), (6, 6)) = 1 by omega).trans (by decide)
  · exact (show S.mult s((6, 6), (6, 3)) = 1 by omega).trans (by decide)

/-- Complete characterization of solutions to `pinwheelGrid`: a numbered grid `S` solves
`pinwheelGrid` if and only if `S = pinwheelSolution`. -/
theorem solves_pinwheelGrid_iff {S : NumberedGrid} :
    S.Solves pinwheelGrid ↔ S = pinwheelSolution := by
  refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ pinwheelSolution_solves⟩
  obtain ⟨hSk, hSn, _, hSm, _, _, _⟩ := (S.solves_iff pinwheelGrid).mp hS
  rw [pinwheelGrid_k] at hSk; rw [pinwheelGrid_nodes] at hSn hSm
  let S₁ := pullRotGrid S hSn; have hS₁ := pullRotGrid_solves hS hSn
  let S₂ := pullRotGrid S₁ rfl; have hS₂ := pullRotGrid_solves hS₁ rfl
  let S₃ := pullRotGrid S₂ rfl; have hS₃ := pullRotGrid_solves hS₂ rfl
  have hr0 := rep_edges_eq_of_solves hS
  have hr1 := rep_edges_eq_of_solves hS₁
  have hr2 := rep_edges_eq_of_solves hS₂
  have hr3 := rep_edges_eq_of_solves hS₃
  have hsol_rot : ∀ pq ∈ pinwheelRepPairs,
      pinwheelSolutionMultAux (pinwheelRot pq.1) (pinwheelRot pq.2) =
        pinwheelSolutionMultAux pq.1 pq.2 ∧
      pinwheelSolutionMultAux ((pinwheelRot^[2]) pq.1) ((pinwheelRot^[2]) pq.2) =
        pinwheelSolutionMultAux pq.1 pq.2 ∧
      pinwheelSolutionMultAux ((pinwheelRot^[3]) pq.1) ((pinwheelRot^[3]) pq.2) =
        pinwheelSolutionMultAux pq.1 pq.2 := by decide
  have hall_nbr : ∀ u ∈ pinwheelNodes, ∀ v ∈ neighborFinset pinwheelNodes u,
      ∃ pq ∈ pinwheelRepPairs,
        s(u, v) = s(pq.1, pq.2) ∨
        s(u, v) = s(pinwheelRot pq.1, pinwheelRot pq.2) ∨
        s(u, v) = s((pinwheelRot^[2]) pq.1, (pinwheelRot^[2]) pq.2) ∨
        s(u, v) = s((pinwheelRot^[3]) pq.1, (pinwheelRot^[3]) pq.2) := by decide
  ext1
  · exact hSk.trans pinwheelSolution_k.symm
  · exact hSn.trans pinwheelSolution_nodes.symm
  · ext p; rw [pinwheelSolution_magn]
    exact if hp : p ∈ pinwheelNodes then hSm p hp else S.magn_support p (hSn ▸ hp)
  · ext e; refine Sym2.ind (fun u v ↦ ?_) e
    by_cases hnbr : AreNeighbors pinwheelNodes u v
    · obtain ⟨pq, hpq, h0 | h1 | h2 | h3⟩ := hall_nbr u hnbr.mem.1 v hnbr
      · rw [h0]; exact hr0 pq hpq
      · rw [h1]; exact (hr1 pq hpq).trans
          (by simpa only [pinwheelSolution_mult, pinwheelSolutionMult_mk] using
            (hsol_rot pq hpq).1.symm)
      · rw [h2]; exact (hr2 pq hpq).trans
          (by simpa only [pinwheelSolution_mult, pinwheelSolutionMult_mk] using
            (hsol_rot pq hpq).2.1.symm)
      · rw [h3]; exact (hr3 pq hpq).trans
          (by simpa only [pinwheelSolution_mult, pinwheelSolutionMult_mk] using
            (hsol_rot pq hpq).2.2.symm)
    · rw [S.mult_eq_zero_of_not_areNeighbors (hSn ▸ hnbr),
        pinwheelSolution.mult_eq_zero_of_not_areNeighbors (pinwheelSolution_nodes ▸ hnbr)]

/-- The Pinwheel $2$-grid is uniquely solved (`pinwheelGrid.IsUniquelySolved`). -/
theorem pinwheelGrid_isUniquelySolved : pinwheelGrid.IsUniquelySolved := by
  rw [NumberedGrid.isUniquelySolved_iff]
  exact ⟨pinwheelSolution, pinwheelSolution_solves, fun _ hS ↦ solves_pinwheelGrid_iff.mp hS⟩

/-- Because `omegaStar pinwheelGrid p = 0` at every node, executing `tau` on `pinwheelGrid`
halts immediately without making any connections. -/
theorem tau_pinwheelGrid_eq : tau pinwheelGrid = pinwheelGrid :=
  tau_eq_self_of_forall_omegaStar_eq_zero omegaStar_pinwheelGrid_eq_zero

/-- Executing `tau` on `pinwheelGrid` does not solve `pinwheelGrid`. -/
theorem not_solves_tau_pinwheelGrid : ¬ (tau pinwheelGrid).Solves pinwheelGrid := by
  rw [tau_pinwheelGrid_eq]
  intro hsol
  have hm := ((pinwheelGrid.solves_iff pinwheelGrid).mp hsol).2.2.2.1 (3, 3) (by decide)
  have h4 : pinwheelGrid.magn (3, 3) = 4 := by decide
  omega

/-- Failure of the converse of the $\tau$-algorithm uniqueness theorem: there exists a numbered
$k$-grid that is uniquely solved yet `tau Γ` fails to solve `Γ`. -/
theorem pinwheelGrid_converse_counterexample :
    ∃ Γ : NumberedGrid, Γ.IsUniquelySolved ∧ ¬ (tau Γ).Solves Γ :=
  ⟨pinwheelGrid, pinwheelGrid_isUniquelySolved, not_solves_tau_pinwheelGrid⟩

end Papers.arxiv_2210_02888
