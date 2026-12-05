module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Decardi-Nelson, Jinfeng Liu,
   "Computing control invariant sets of nonlinear systems: decomposition and distributed
   computing", arXiv:2205.05622 (v1), https://arxiv.org/abs/2205.05622. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05622.DistributedAlgorithm
public import Mathlib.Data.Finset.Card

/-!
# Set Validation, Boundary Cell Flagging, Complexity, and Distributed Pipeline

Formalization of Sections 4.2--4.3 and 5.1 (`arXiv:2205.05622v1`): incoming-neighbor flagging of
candidate boundary cells (Definition 8 and ), iterative set validation
(Algorithm 3, ), end-to-end soundness and finite termination of
the distributed CIS pipeline, full-set validation fixpoint characterization, Section 4.3
computational complexity bounds, the 9-cell digraph analysis
(, Figure 11), and a concrete 3D linear cascade
non-vacuity witness.

## Main declarations

- `leavingCells`, `inNeighborsSet`, `inNeighborsSet_eq_biUnion_inNeighborSet`,
  `flaggedSub2Cells`, `succ_mem_nonLeavingCells_of_not_flaggedSub2Cells`, `flaggedPairs`,
  `flaggedPairs_subset_reconstructedPairs`
- `validationStep`, `validationIter`, `validationIter_antitone_both`, `validationIter_antitone`,
  `validationIter_fst_subset_snd`, `validationIter_eq_of_snd_eq`,
  `validationIter_stabilizes_of_finite`, `largestControlInvariantSet_subset_validationIter`,
  `validatedSet_all_non_dead_end_subset_nonLeavingCells`
- `distributed_pipeline_sound_and_terminates`
- `validationIter_self_fst_eq_snd`, `validationIter_self_stabilized_subset_nonLeavingCells`
- `complexity_subsystem_lt_full`, `ncard_flaggedPairs_le_reconstructedPairs`
- `fig11G1`, `fig11G1_nonLeavingCells_eq`, `fig11G2`, `fig11_flaggedSub2Cells_eq`
- `distributed_pipeline_nonVacuity_witness`

## Source correspondence

In `main.tex` (`arXiv:2205.05622v1`):
- Section 4.2 unlabelled Definition (Incoming neighbors, line 545): `inNeighborsSet`,
  `inNeighborsSet_eq_biUnion_inNeighborSet`.
- : `leavingCells`, `flaggedSub2Cells`, `flaggedPairs`,
  `succ_mem_nonLeavingCells_of_not_flaggedSub2Cells`, `flaggedPairs_subset_reconstructedPairs`.
-  (Figure 11, line 561): `fig11G1`,
  `fig11G1_nonLeavingCells_eq`, `fig11G2`, `fig11_flaggedSub2Cells_eq`.
-  (Algorithm 3, Set validation): `validationStep`,
  `validationIter`, `validationIter_antitone`, `validationIter_stabilizes_of_finite`,
  `largestControlInvariantSet_subset_validationIter`,
  `validatedSet_all_non_dead_end_subset_nonLeavingCells`,
  `distributed_pipeline_sound_and_terminates`, `validationIter_self_fst_eq_snd`,
  `validationIter_self_stabilized_subset_nonLeavingCells`.
- Section 4.3 (`main.tex:604--609`): `complexity_subsystem_lt_full`,
  `ncard_flaggedPairs_le_reconstructedPairs`.
- Section 5.1 (, `main.tex:618--626`):
  `distributed_pipeline_nonVacuity_witness`.

## Formalization notes

- **Algorithm 3 (, `main.tex:569--602`)**: the loop variable
  `cont` is initialized to `true` and never assigned `false` when `tmp = \emptyset` in the
  pseudocode; the accompanying prose (line 563: *"until no cell is removed"*) confirms the
  intended termination guard `tmp \neq \emptyset`, formalized directly by stabilization of
  `validationIter` (`validationIter_stabilizes_of_finite`).
-/

public section

namespace Papers.arxiv_2205_05622

section GraphFlaggingAndValidation
variable {X V V₁ V₂ : Type*}

/-- Leaving cells $\mathcal{C}^{lc} = V \setminus I^+(G)$: vertices lacking an infinite forward
admissible path. -/
def leavingCells (D : Digraph V) : Set V :=
  (nonLeavingCells D)ᶜ

@[simp] lemma mem_leavingCells_iff {D : Digraph V} {v : V} :
    v ∈ leavingCells D ↔ v ∉ nonLeavingCells D := .rfl

/-- Incoming neighbors $\mathrm{in}(G, S)$ of a vertex set `S : Set V` in digraph `D`. -/
def inNeighborsSet (D : Digraph V) (S : Set V) : Set V :=
  {v | ∃ u ∈ S, D.Adj v u}

@[simp] lemma mem_inNeighborsSet_iff {D : Digraph V} {S : Set V} {v : V} :
    v ∈ inNeighborsSet D S ↔ ∃ u ∈ S, D.Adj v u := .rfl

/-- Equivalence between `inNeighborsSet` and the indexed union of `Digraph.inNeighborSet`. -/
theorem inNeighborsSet_eq_biUnion_inNeighborSet (D : Digraph V) (S : Set V) :
    inNeighborsSet D S = ⋃ u ∈ S, D.inNeighborSet u := by
  ext v
  simp [inNeighborsSet, Digraph.inNeighborSet_def]

/-- **Candidate boundary cells for validation**:
$\mathcal{C}_2^t = \mathrm{in}(G_2, \mathcal{C}_2^{lc}) \cap R_2$. -/
def flaggedSub2Cells (G₂ : Digraph V₂) : Set V₂ :=
  inNeighborsSet G₂ (leavingCells G₂) ∩ nonLeavingCells G₂

@[simp] lemma mem_flaggedSub2Cells_iff {G₂ : Digraph V₂} {v₂ : V₂} :
    v₂ ∈ flaggedSub2Cells G₂ ↔
      (∃ u₂ ∉ nonLeavingCells G₂, G₂.Adj v₂ u₂) ∧ v₂ ∈ nonLeavingCells G₂ := .rfl

/-- **Structural soundness of unflagged cells**: every non-leaving cell `v₂ ∈ R₂ \ 𝒞₂ᵗ` has all
of its `G₂`-successors inside `R₂`. -/
theorem succ_mem_nonLeavingCells_of_not_flaggedSub2Cells {G₂ : Digraph V₂} {v₂ w₂ : V₂}
    (hv₂ : v₂ ∈ nonLeavingCells G₂) (hnot : v₂ ∉ flaggedSub2Cells G₂)
    (hadj : G₂.Adj v₂ w₂) :
    w₂ ∈ nonLeavingCells G₂ := by
  by_contra hw₂
  exact hnot ⟨⟨w₂, hw₂, hadj⟩, hv₂⟩

/-- Reconstructed 3D cell pairs flagged for validation. -/
def flaggedPairs {X₁ X₂ X₃ : Type*} (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) (G₂ : Digraph V₂) : Set (V₁ × V₂) :=
  {p ∈ reconstructedPairs cells₁ cells₂ R₁ (nonLeavingCells G₂) | p.2 ∈ flaggedSub2Cells G₂}

@[simp] lemma mem_flaggedPairs_iff {X₁ X₂ X₃ : Type*} {cells₁ : V₁ → Set (X₁ × X₂)}
    {cells₂ : V₂ → Set (X₂ × X₃)} {R₁ : Set V₁} {G₂ : Digraph V₂} {p : V₁ × V₂} :
    p ∈ flaggedPairs cells₁ cells₂ R₁ G₂ ↔
      p ∈ reconstructedPairs cells₁ cells₂ R₁ (nonLeavingCells G₂) ∧
        p.2 ∈ flaggedSub2Cells G₂ := .rfl

/-- Every flagged cell pair belongs to the full reconstructed pair set. -/
theorem flaggedPairs_subset_reconstructedPairs {X₁ X₂ X₃ : Type*}
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃))
    (R₁ : Set V₁) (G₂ : Digraph V₂) :
    flaggedPairs cells₁ cells₂ R₁ G₂ ⊆ reconstructedPairs cells₁ cells₂ R₁ (nonLeavingCells G₂) :=
  fun _ hp ↦ hp.1

/-- **Single-pass validation step**: removes from `R` and `C_t`
the subset `tmp` of flagged cells `p ∈ C_t` whose set-valued image `F(cellOf p)` is disjoint from
`⋃ q ∈ R, cellOf q`. -/
def validationStep {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    (state : Set ι × Set ι) : Set ι × Set ι :=
  let C_t := state.1
  let R := state.2
  let tmp := {p ∈ C_t | Disjoint (cellImage F (cellOf p)) (⋃ q ∈ R, cellOf q)}
  (C_t \ tmp, R \ tmp)

/-- Iterative execution of `validationStep` for `k : ℕ` rounds.
-/
def validationIter {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    (C_t₀ R₀ : Set ι) : ℕ → Set ι × Set ι
  | 0 => (C_t₀, R₀)
  | k + 1 => validationStep F cellOf (validationIter F cellOf C_t₀ R₀ k)

@[simp] lemma validationIter_zero {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    (C_t₀ R₀ : Set ι) :
    validationIter F cellOf C_t₀ R₀ 0 = (C_t₀, R₀) := by
  simp [validationIter]

@[simp] lemma validationIter_succ {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    (C_t₀ R₀ : Set ι) (k : ℕ) :
    validationIter F cellOf C_t₀ R₀ (k + 1) =
      validationStep F cellOf (validationIter F cellOf C_t₀ R₀ k) := by
  simp [validationIter]

/-- Both components of `validationIter` are antitone in the iteration count `k`. -/
theorem validationIter_antitone_both {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    (C_t₀ R₀ : Set ι) {m n : ℕ} (hmn : m ≤ n) :
    (validationIter F cellOf C_t₀ R₀ n).1 ⊆ (validationIter F cellOf C_t₀ R₀ m).1 ∧
      (validationIter F cellOf C_t₀ R₀ n).2 ⊆ (validationIter F cellOf C_t₀ R₀ m).2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.le_add_right m d)
    exact ⟨fun p hp ↦ h1 hp.1, fun p hp ↦ h2 hp.1⟩

/-- The candidate cell set `(validationIter ... k).2` is antitone in `k`. -/
theorem validationIter_antitone {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    (C_t₀ R₀ : Set ι) :
    Antitone (fun k ↦ (validationIter F cellOf C_t₀ R₀ k).2) :=
  fun _ _ hmn ↦ (validationIter_antitone_both F cellOf C_t₀ R₀ hmn).2

/-- When `C_t₀ ⊆ R₀`, the inclusion `(validationIter ... k).1 ⊆ (validationIter ... k).2` is
preserved at every step `k`. -/
theorem validationIter_fst_subset_snd {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    {C_t₀ R₀ : Set ι} (hsub : C_t₀ ⊆ R₀) (k : ℕ) :
    (validationIter F cellOf C_t₀ R₀ k).1 ⊆ (validationIter F cellOf C_t₀ R₀ k).2 := by
  induction k with
  | zero => exact hsub
  | succ k ih =>
    intro p hp
    exact ⟨ih hp.1, hp.2⟩

/-- Once `validationIter` fixes `R` at step `k` under `C_t₀ ⊆ R₀`, all subsequent iterates equal
step `k`. -/
theorem validationIter_eq_of_snd_eq {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    {C_t₀ R₀ : Set ι} (hsub : C_t₀ ⊆ R₀) {k : ℕ}
    (hfix : (validationIter F cellOf C_t₀ R₀ (k + 1)).2 =
      (validationIter F cellOf C_t₀ R₀ k).2) :
    ∀ m ≥ k, validationIter F cellOf C_t₀ R₀ m = validationIter F cellOf C_t₀ R₀ k := by
  have hfst : (validationIter F cellOf C_t₀ R₀ (k + 1)).1 =
      (validationIter F cellOf C_t₀ R₀ k).1 := by
    ext p
    simp only [validationIter_succ, validationStep, Set.mem_sdiff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun hbad ↦ ?_⟩⟩
    have hpR : p ∈ (validationIter F cellOf C_t₀ R₀ k).2 :=
      validationIter_fst_subset_snd F cellOf hsub k hp
    have hpR' : p ∈ (validationIter F cellOf C_t₀ R₀ (k + 1)).2 := hfix ▸ hpR
    exact hpR'.2 hbad
  have hstep_eq : validationIter F cellOf C_t₀ R₀ (k + 1) =
      validationIter F cellOf C_t₀ R₀ k := Prod.ext hfst hfix
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, validationIter_succ, ih (Nat.le_add_right k d)]
    exact hstep_eq

/-- **Finite termination of set validation**: on any finite cell index type `ι` with `C_t₀ ⊆ R₀`,
`validationIter` reaches a fixed point within `Fintype.card ι` iterations. -/
theorem validationIter_stabilizes_of_finite {ι : Type*} [Fintype ι]
    (F : X → Set X) (cellOf : ι → Set X) {C_t₀ R₀ : Set ι} (hsub : C_t₀ ⊆ R₀) :
    ∃ k ≤ Fintype.card ι,
      ∀ m ≥ k, validationIter F cellOf C_t₀ R₀ m = validationIter F cellOf C_t₀ R₀ k := by
  classical
  let cardR : ℕ → ℕ := fun k ↦
    (Finset.univ.filter fun p ↦ p ∈ (validationIter F cellOf C_t₀ R₀ k).2).card
  have hle0 : cardR 0 ≤ Fintype.card ι := Finset.card_filter_le _ _
  have hanti : ∀ k, cardR (k + 1) ≤ cardR k := fun k ↦
    Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hp ↦
      validationIter_antitone F cellOf C_t₀ R₀ (Nat.le_succ k) hp)
  have hex : ∃ k ≤ Fintype.card ι, cardR (k + 1) = cardR k := by
    by_contra hstrict
    push Not at hstrict
    have hdrop : ∀ k ≤ Fintype.card ι + 1, cardR k + k ≤ cardR 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : cardR (k + 1) < cardR k :=
          Nat.lt_of_le_of_ne (hanti k) (hstrict k (by omega))
        have hprev := ih (by omega)
        omega
    have hcontra := hdrop (Fintype.card ι + 1) le_rfl
    omega
  obtain ⟨k, hk_le, hcard_eq⟩ := hex
  have hsub_fin : (Finset.univ.filter fun p ↦ p ∈ (validationIter F cellOf C_t₀ R₀ (k + 1)).2) ⊆
      (Finset.univ.filter fun p ↦ p ∈ (validationIter F cellOf C_t₀ R₀ k).2) :=
    Finset.monotone_filter_right _ fun _ _ hp ↦
      validationIter_antitone F cellOf C_t₀ R₀ (Nat.le_succ k) hp
  dsimp only [cardR] at hcard_eq
  have hfin_eq := Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
  have hset_eq : (validationIter F cellOf C_t₀ R₀ (k + 1)).2 =
      (validationIter F cellOf C_t₀ R₀ k).2 := by
    ext p
    have hp := Finset.ext_iff.mp hfin_eq p
    simpa using hp
  exact ⟨k, hk_le, validationIter_eq_of_snd_eq F cellOf hsub hset_eq⟩

/-- **Invariant preservation across set validation**: if `R_X ⊆ ⋃ p ∈ R₀, cellOf p`, then at
every iteration `k : ℕ`, `R_X` remains covered by
`(validationIter (setValuedMap f 𝕌) cellOf C_t₀ R₀ k).2`. -/
theorem largestControlInvariantSet_subset_validationIter {U ι : Type*}
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U}
    (cellOf : ι → Set X) (C_t₀ R₀ : Set ι)
    (hcov₀ : largestControlInvariantSet f 𝕏 𝕌 ⊆ ⋃ p ∈ R₀, cellOf p) (k : ℕ) :
    largestControlInvariantSet f 𝕏 𝕌 ⊆
      ⋃ p ∈ (validationIter (setValuedMap f 𝕌) cellOf C_t₀ R₀ k).2, cellOf p := by
  induction k with
  | zero => exact hcov₀
  | succ k ih =>
    intro x hx
    obtain ⟨p, hpR, hxp⟩ := Set.mem_iUnion₂.mp (ih hx)
    refine Set.mem_iUnion₂.mpr ⟨p, ⟨hpR, ?_⟩, hxp⟩
    rintro ⟨_, hdisj⟩
    obtain ⟨u, huU, hstep⟩ := (isControlInvariantSet_largestControlInvariantSet f 𝕏 𝕌).2 x hx
    have hfx_img : f x u ∈ cellImage (setValuedMap f 𝕌) (cellOf p) :=
      mem_cellImage_setValuedMap_iff.mpr ⟨x, hxp, u, huU, rfl⟩
    have hfx_cov : f x u ∈
        ⋃ q ∈ (validationIter (setValuedMap f 𝕌) cellOf C_t₀ R₀ k).2, cellOf q :=
      ih hstep
    exact Set.disjoint_left.mp hdisj hfx_img hfx_cov

/-- **Non-dead-end fixpoint guarantee**: if every cell `p ∈ R*` satisfies
`F(cellOf p) ∩ (⋃ q ∈ R*, cellOf q) ≠ ∅`, then every cell in `R*` admits an infinite forward
admissible path inside `R*` in the symbolic image digraph. -/
theorem validatedSet_all_non_dead_end_subset_nonLeavingCells {ι : Type*}
    (F : X → Set X) (cellOf : ι → Set X) {R_star : Set ι}
    (hstep : ∀ p ∈ R_star, (cellImage F (cellOf p) ∩ ⋃ q ∈ R_star, cellOf q).Nonempty) :
    R_star ⊆ nonLeavingCells (symbolicImage F cellOf) := by
  intro p₀ hp₀
  have hex : ∀ p ∈ R_star, ∃ q ∈ R_star, (symbolicImage F cellOf).Adj p q := by
    intro p hp
    obtain ⟨y, hyF, hyU⟩ := hstep p hp
    obtain ⟨q, hqR, hyq⟩ := Set.mem_iUnion₂.mp hyU
    exact ⟨q, hqR, ⟨y, hyF, hyq⟩⟩
  classical
  let nxt : ι → ι := fun p ↦ if hp : p ∈ R_star then Classical.choose (hex p hp) else p
  have hnxt_mem : ∀ p ∈ R_star, nxt p ∈ R_star := by
    intro p hp; simp only [nxt, hp, ↓reduceDIte]
    exact (Classical.choose_spec (hex p hp)).1
  have hnxt_adj : ∀ p ∈ R_star, (symbolicImage F cellOf).Adj p (nxt p) := by
    intro p hp; simp only [nxt, hp, ↓reduceDIte]
    exact (Classical.choose_spec (hex p hp)).2
  let γ : ℕ → ι := Nat.rec p₀ (fun _ p ↦ nxt p)
  have hγ_mem : ∀ k, γ k ∈ R_star := by
    intro k
    induction k with
    | zero => exact hp₀
    | succ k ih => exact hnxt_mem (γ k) ih
  exact ⟨γ, rfl, fun k ↦ hnxt_adj (γ k) (hγ_mem k)⟩

/-- When `C_t₀ = R₀`, both components of `validationIter` remain equal at every round `k`. -/
theorem validationIter_self_fst_eq_snd {ι : Type*} (F : X → Set X) (cellOf : ι → Set X)
    (R₀ : Set ι) (k : ℕ) :
    (validationIter F cellOf R₀ R₀ k).1 = (validationIter F cellOf R₀ R₀ k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [validationIter_succ, validationStep, ih]

/-- When full-set validation (`C_t₀ = R₀`) stabilizes at step `k`, every surviving cell in
`(validationIter F cellOf R₀ R₀ k).2` is non-leaving in `symbolicImage F cellOf`. -/
theorem validationIter_self_stabilized_subset_nonLeavingCells {ι : Type*}
    (F : X → Set X) (cellOf : ι → Set X) (R₀ : Set ι) {k : ℕ}
    (hfix : (validationIter F cellOf R₀ R₀ (k + 1)).2 =
      (validationIter F cellOf R₀ R₀ k).2) :
    (validationIter F cellOf R₀ R₀ k).2 ⊆ nonLeavingCells (symbolicImage F cellOf) := by
  refine validatedSet_all_non_dead_end_subset_nonLeavingCells F cellOf fun p hp ↦ ?_
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  have hp1 : p ∈ (validationIter F cellOf R₀ R₀ k).1 :=
    (validationIter_self_fst_eq_snd F cellOf R₀ k).symm ▸ hp
  have hp_next : p ∈ (validationIter F cellOf R₀ R₀ (k + 1)).2 := hfix ▸ hp
  exact hp_next.2 ⟨hp1, hempty⟩

/-- **End-to-end soundness and finite termination of the distributed CIS pipeline**:
given a consistent overlapping decomposition `(f₁, f₂)` of `f` whose cell collections `cells₁`
and `cells₂` are finite (`[Fintype V₁] [Fintype V₂]`) and cover the projections of `R_X`,
running `distributedStep`, reconstructing candidate pairs `R₀` and boundary flagged pairs `C_t₀`,
and iterating `validationIter`:
1. terminates in at most `Fintype.card (V₁ × V₂)` rounds; and
2. maintains the outer-approximation invariant `R_X ⊆ reconstructedSet cells₁ cells₂ R_k` at
   every round `k : ℕ`. -/
theorem distributed_pipeline_sound_and_terminates
    {X₁ X₂ X₃ U : Type*} [Fintype V₁] [Fintype V₂]
    {f : X₁ × X₂ × X₃ → U → X₁ × X₂ × X₃}
    {f₁ : X₁ × X₂ → U → X₁ × X₂}
    {f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃}
    (hcons : IsConsistentOverlappingDecomp f f₁ f₂)
    {𝕏 : Set (X₁ × X₂ × X₃)} {𝕌 : Set U}
    {cells₁ : V₁ → Set (X₁ × X₂)} {cells₂ : V₂ → Set (X₂ × X₃)}
    (hcov₁ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₁, (x.1, x.2.1) ∈ cells₁ v₁)
    (hcov₂ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₂, (x.2.1, x.2.2) ∈ cells₂ v₂) :
    let bundle := distributedStep f₁ f₂ 𝕌 cells₁ cells₂
    let R₁ := bundle.2.1
    let G₂ := bundle.2.2.1
    let R₂ := bundle.2.2.2
    let R₀ := reconstructedPairs cells₁ cells₂ R₁ R₂
    let C_t₀ := flaggedPairs cells₁ cells₂ R₁ G₂
    (∃ k ≤ Fintype.card (V₁ × V₂),
      ∀ m ≥ k,
        validationIter (setValuedMap f 𝕌) (reconstructedCell cells₁ cells₂) C_t₀ R₀ m =
          validationIter (setValuedMap f 𝕌) (reconstructedCell cells₁ cells₂) C_t₀ R₀ k) ∧
    (∀ k, largestControlInvariantSet f 𝕏 𝕌 ⊆
      reconstructedSet cells₁ cells₂
        (validationIter (setValuedMap f 𝕌) (reconstructedCell cells₁ cells₂) C_t₀ R₀ k).2) := by
  intro bundle R₁ G₂ R₂ R₀ C_t₀
  have hsub : C_t₀ ⊆ R₀ := by
    have hR2 : R₂ = nonLeavingCells G₂ := distributedStep_R2 f₁ f₂ 𝕌 cells₁ cells₂
    simpa only [C_t₀, R₀, hR2] using flaggedPairs_subset_reconstructedPairs cells₁ cells₂ R₁ G₂
  have hcov₀ : largestControlInvariantSet f 𝕏 𝕌 ⊆
      ⋃ p ∈ R₀, reconstructedCell cells₁ cells₂ p := by
    have hbase :=
      largestControlInvariantSet_subset_distributedStep_reconstructedSet hcons hcov₁ hcov₂
    rwa [fullReconstructedSet_eq, reconstructedSet_eq_biUnion] at hbase
  refine ⟨validationIter_stabilizes_of_finite (setValuedMap f 𝕌) (reconstructedCell cells₁ cells₂)
      hsub, fun k ↦ ?_⟩
  rw [reconstructedSet_eq_biUnion]
  exact largestControlInvariantSet_subset_validationIter (reconstructedCell cells₁ cells₂)
    C_t₀ R₀ hcov₀ k

/-- **Subsystem symbolic-image complexity bound**: when each state coordinate is partitioned into
`n_c ≥ 2` intervals and subsystems `S₁, S₂` have state dimensions `n₁ < n` and `n₂ < n`, the
worst-case subsystem cell count `max (n_c ^ n₁) (n_c ^ n₂)` is strictly smaller than the
full-system cell count `n_c ^ n`. -/
theorem complexity_subsystem_lt_full {n n₁ n₂ n_c : ℕ}
    (h₁ : n₁ < n) (h₂ : n₂ < n) (hc : 2 ≤ n_c) :
    max (n_c ^ n₁) (n_c ^ n₂) < n_c ^ n :=
  max_lt (Nat.pow_lt_pow_right (by omega) h₁) (Nat.pow_lt_pow_right (by omega) h₂)

/-- **Validation-set cardinality bound**: the number of boundary cell pairs flagged for
validation (`n_t = |𝒞ᵗ|`) is at most the total number of reconstructed pairs `|R|`. -/
theorem ncard_flaggedPairs_le_reconstructedPairs {X₁ X₂ X₃ : Type*}
    [Finite V₁] [Finite V₂]
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃))
    (R₁ : Set V₁) (G₂ : Digraph V₂) :
    (flaggedPairs cells₁ cells₂ R₁ G₂).ncard ≤
      (reconstructedPairs cells₁ cells₂ R₁ (nonLeavingCells G₂)).ncard :=
  Set.ncard_le_ncard (flaggedPairs_subset_reconstructedPairs cells₁ cells₂ R₁ G₂)

end GraphFlaggingAndValidation

section Figure11Benchmark

/-- Arc relation on `Fin 9` (0-indexed cells `0..8` corresponding to labels `1..9`) for
Subsystem 1 in :
cycle `1 → 2 → 5 → 4 → 1` (cells `2, 3, 6, 5`), feeding path `3 → 0 → 1` (cells `4, 1`), and
leaving paths `3 → 6`, `4 → 7`, `8 → 7 → 6` (cells `7, 8, 9`). -/
def fig11G1 : Digraph (Fin 9) where
  Adj u v :=
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨
    (u = 8 ∧ v = 7) ∨ (u = 7 ∧ v = 6)

/-- Arc relation on `Fin 9` (0-indexed cells `0..8` corresponding to labels `1..9`) for
Subsystem 2 in :
cycle `1 → 2 → 5 → 4 → 1` (`R₂ = {2, 3, 5, 6}`), outgoing edges `4 → 7` (`5 → 8`) and
`5 → 8` (`6 → 9`), and edge `8 → 7` (`9 → 8`), while cells `0, 3, 6` (`1, 4, 7`) are isolated. -/
def fig11G2 : Digraph (Fin 9) where
  Adj u v :=
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 8) ∨ (u = 8 ∧ v = 7)

private def fig11Cycle : ℕ → Fin 9
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 4
  | n + 4 => fig11Cycle n

private lemma fig11Cycle_adj_G1 (k : ℕ) : fig11G1.Adj (fig11Cycle k) (fig11Cycle (k + 1)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | k
    · simp [fig11Cycle, fig11G1]
    · simp [fig11Cycle, fig11G1]
    · simp [fig11Cycle, fig11G1]
    · simp [fig11Cycle, fig11G1]
    · simpa [fig11Cycle] using ih k (by omega)

private lemma fig11G1_no_out_of_sink (v : Fin 9) : ¬ fig11G1.Adj 6 v := by
  fin_cases v <;> simp [fig11G1]

private lemma fig11G1_not_nonLeaving {u : Fin 9} (hu : u = 6 ∨ u = 7 ∨ u = 8) :
    u ∉ nonLeavingCells fig11G1 := by
  rintro ⟨γ, h0, hstep⟩
  rcases hu with rfl | rfl | rfl
  · exact fig11G1_no_out_of_sink (γ 1) (h0 ▸ hstep 0)
  · have h1 : fig11G1.Adj 7 (γ 1) := h0 ▸ hstep 0
    have hγ1 : γ 1 = 6 := by
      have : ∀ w : Fin 9, fig11G1.Adj 7 w → w = 6 := by
        intro w; fin_cases w <;> simp [fig11G1]
      exact this (γ 1) h1
    exact fig11G1_no_out_of_sink (γ 2) (hγ1 ▸ hstep 1)
  · have h1 : fig11G1.Adj 8 (γ 1) := h0 ▸ hstep 0
    have hγ1 : γ 1 = 7 := by
      have : ∀ w : Fin 9, fig11G1.Adj 8 w → w = 7 := by
        intro w; fin_cases w <;> simp [fig11G1]
      exact this (γ 1) h1
    have h2 : fig11G1.Adj 7 (γ 2) := hγ1 ▸ hstep 1
    have hγ2 : γ 2 = 6 := by
      have : ∀ w : Fin 9, fig11G1.Adj 7 w → w = 6 := by
        intro w; fin_cases w <;> simp [fig11G1]
      exact this (γ 2) h2
    exact fig11G1_no_out_of_sink (γ 3) (hγ2 ▸ hstep 2)

private lemma fig11G1_transGen_cycle :
    Relation.TransGen fig11G1.Adj 1 1 ∧
      Relation.TransGen fig11G1.Adj 2 2 ∧
      Relation.TransGen fig11G1.Adj 4 4 ∧
      Relation.TransGen fig11G1.Adj 5 5 := by
  have h12 : fig11G1.Adj 1 2 := by simp [fig11G1]
  have h25 : fig11G1.Adj 2 5 := by simp [fig11G1]
  have h54 : fig11G1.Adj 5 4 := by simp [fig11G1]
  have h41 : fig11G1.Adj 4 1 := by simp [fig11G1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (.tail (.tail (.tail (.single h12) h25) h54) h41)
  · exact (.tail (.tail (.tail (.single h25) h54) h41) h12)
  · exact (.tail (.tail (.tail (.single h41) h12) h25) h54)
  · exact (.tail (.tail (.tail (.single h54) h41) h12) h25)

private lemma fig11G1_mem_trap_of_adj {a b : Fin 9}
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7)
    (hab : fig11G1.Adj a b) :
    b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ha ⊢

private lemma fig11G1_mem_innerTrap_of_adj {a b : Fin 9}
    (ha : a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7)
    (hab : fig11G1.Adj a b) :
    b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ha ⊢

private lemma fig11G1_not_transGen_non_scc {u : Fin 9}
    (hu : u = 0 ∨ u = 3 ∨ u = 6 ∨ u = 7 ∨ u = 8) :
    ¬ Relation.TransGen fig11G1.Adj u u := by
  intro hself
  obtain ⟨w, huw, hwu⟩ := Relation.TransGen.head'_iff.mp hself
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · have hw1 : w = 1 := by fin_cases w <;> simp [fig11G1] at huw ⊢
    subst hw1
    have hreach : ∀ x, Relation.ReflTransGen fig11G1.Adj 1 x →
        x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
      intro x h1x
      induction h1x with
      | refl => exact Or.inl rfl
      | tail _ hbc ih => exact fig11G1_mem_innerTrap_of_adj ih hbc
    have h0 := hreach 0 hwu
    simp at h0
  · have hw06 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by
      fin_cases w <;> simp [fig11G1] at huw ⊢
    have hreach : ∀ x, Relation.ReflTransGen fig11G1.Adj w x →
        x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
      intro x hwx
      induction hwx with
      | refl => exact hw06
      | tail _ hbc ih => exact fig11G1_mem_trap_of_adj ih hbc
    have h3 := hreach 3 hwu
    simp at h3
  · exact fig11G1_no_out_of_sink w huw
  · have hw6 : w = 6 := by fin_cases w <;> simp [fig11G1] at huw ⊢
    subst hw6
    cases hwu using Relation.ReflTransGen.head_induction_on with
    | head h6z _ => exact fig11G1_no_out_of_sink _ h6z
  · have hw7 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by
      fin_cases w <;> simp [fig11G1] at huw ⊢
    have hreach : ∀ x, Relation.ReflTransGen fig11G1.Adj w x →
        x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
      intro x hwx
      induction hwx with
      | refl => exact hw7
      | tail _ hbc ih => exact fig11G1_mem_trap_of_adj ih hbc
    have h8 := hreach 8 hwu
    simp at h8

/-- Exact verification of Subsystem 1 in :
`nonLeavingCells fig11G1 = {0, 1, 2, 3, 4, 5}` (cells `1..6`),
`leavingCells fig11G1 = {6, 7, 8}` (cells `7, 8, 9`), and the nontrivial strongly connected
component is `{1, 2, 4, 5}` (cells `2, 3, 5, 6`). -/
theorem fig11G1_nonLeavingCells_eq :
    nonLeavingCells fig11G1 = {0, 1, 2, 3, 4, 5} ∧
      leavingCells fig11G1 = {6, 7, 8} ∧
      {u : Fin 9 | IsNontrivialSCC (fig11G1.toSCC u)} = {1, 2, 4, 5} := by
  have hR₁ : nonLeavingCells fig11G1 = {0, 1, 2, 3, 4, 5} := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact False.elim (fig11G1_not_nonLeaving (Or.inl rfl) hu)
      · exact False.elim (fig11G1_not_nonLeaving (Or.inr (Or.inl rfl)) hu)
      · exact False.elim (fig11G1_not_nonLeaving (Or.inr (Or.inr rfl)) hu)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · refine ⟨fun | 0 => 0 | k + 1 => fig11Cycle k, rfl, fun k ↦ ?_⟩
        cases k with
        | zero => simp [fig11Cycle, fig11G1]
        | succ k => exact fig11Cycle_adj_G1 k
      · exact ⟨fun k ↦ fig11Cycle k, rfl, fig11Cycle_adj_G1⟩
      · exact ⟨fun k ↦ fig11Cycle (k + 1), rfl, fun k ↦ fig11Cycle_adj_G1 (k + 1)⟩
      · refine ⟨fun | 0 => 3 | 1 => 0 | k + 2 => fig11Cycle k, rfl, fun k ↦ ?_⟩
        rcases k with _ | _ | k
        · simp [fig11G1]
        · simp [fig11Cycle, fig11G1]
        · exact fig11Cycle_adj_G1 k
      · exact ⟨fun k ↦ fig11Cycle (k + 3), rfl, fun k ↦ fig11Cycle_adj_G1 (k + 3)⟩
      · exact ⟨fun k ↦ fig11Cycle (k + 2), rfl, fun k ↦ fig11Cycle_adj_G1 (k + 2)⟩
  have hlc : leavingCells fig11G1 = {6, 7, 8} := by
    ext u
    simp only [leavingCells, Set.mem_compl_iff, hR₁, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> decide
  refine ⟨hR₁, hlc, ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, isNontrivialSCC_toSCC_iff_transGen, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  obtain ⟨hc1, hc2, hc4, hc5⟩ := fig11G1_transGen_cycle
  fin_cases u
  · exact ⟨fun h ↦ False.elim (fig11G1_not_transGen_non_scc (Or.inl rfl) h), fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hc1⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hc2⟩
  · exact ⟨fun h ↦ False.elim (fig11G1_not_transGen_non_scc (Or.inr (Or.inl rfl)) h),
      fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ hc4⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ ↦ hc5⟩
  · exact ⟨fun h ↦ False.elim (fig11G1_not_transGen_non_scc (Or.inr (Or.inr (Or.inl rfl))) h),
      fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦
      False.elim (fig11G1_not_transGen_non_scc (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h),
      fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦
      False.elim (fig11G1_not_transGen_non_scc (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h),
      fun h ↦ by simp at h⟩

private lemma fig11G2_no_out_of_sink {u : Fin 9}
    (hu : u = 0 ∨ u = 3 ∨ u = 6 ∨ u = 7) (v : Fin 9) :
    ¬ fig11G2.Adj u v := by
  fin_cases u <;> simp_all [fig11G2]

private lemma fig11G2_not_nonLeaving {u : Fin 9}
    (hu : u = 0 ∨ u = 3 ∨ u = 6 ∨ u = 7 ∨ u = 8) :
    u ∉ nonLeavingCells fig11G2 := by
  rintro ⟨γ, h0, hstep⟩
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact fig11G2_no_out_of_sink (Or.inl rfl) (γ 1) (h0 ▸ hstep 0)
  · exact fig11G2_no_out_of_sink (Or.inr (Or.inl rfl)) (γ 1) (h0 ▸ hstep 0)
  · exact fig11G2_no_out_of_sink (Or.inr (Or.inr (Or.inl rfl))) (γ 1) (h0 ▸ hstep 0)
  · exact fig11G2_no_out_of_sink (Or.inr (Or.inr (Or.inr rfl))) (γ 1) (h0 ▸ hstep 0)
  · have h1 : fig11G2.Adj 8 (γ 1) := h0 ▸ hstep 0
    have hγ1 : γ 1 = 7 := by
      have : ∀ w : Fin 9, fig11G2.Adj 8 w → w = 7 := by
        intro w; fin_cases w <;> simp [fig11G2]
      exact this (γ 1) h1
    exact fig11G2_no_out_of_sink (Or.inr (Or.inr (Or.inr rfl))) (γ 2) (hγ1 ▸ hstep 1)

private lemma fig11Cycle_adj (k : ℕ) : fig11G2.Adj (fig11Cycle k) (fig11Cycle (k + 1)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | k
    · simp [fig11Cycle, fig11G2]
    · simp [fig11Cycle, fig11G2]
    · simp [fig11Cycle, fig11G2]
    · simp [fig11Cycle, fig11G2]
    · simpa [fig11Cycle] using ih k (by omega)

/-- Exact verification of Subsystem 2 in :
on `fig11G2`, `R₂ = {1, 2, 4, 5}` (cells `{B₂, B₃, B₅, B₆}`) and the cells flagged for
validation are `𝒞₂ᵗ = in(G₂, 𝒞₂ˡᶜ) ∩ R₂ = {4, 5}` (cells `{B₅, B₆}`). Note neutrally that
the prose description writes `{B₂, ..., B₆}` while the corresponding diagram depicts
`{B₂, B₃, B₅, B₆}` (cell `B₄` is shaded red and isolated along with `B₁, B₇`), and in both
readings `𝒞₂ᵗ = {B₅, B₆}`. -/
theorem fig11_flaggedSub2Cells_eq :
    nonLeavingCells fig11G2 = {1, 2, 4, 5} ∧
      flaggedSub2Cells fig11G2 = {4, 5} := by
  have hR₂ : nonLeavingCells fig11G2 = {1, 2, 4, 5} := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      fin_cases u
      · exact False.elim (fig11G2_not_nonLeaving (Or.inl rfl) hu)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (fig11G2_not_nonLeaving (Or.inr (Or.inl rfl)) hu)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim (fig11G2_not_nonLeaving (Or.inr (Or.inr (Or.inl rfl))) hu)
      · exact False.elim (fig11G2_not_nonLeaving (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hu)
      · exact False.elim (fig11G2_not_nonLeaving (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hu)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨fun k ↦ fig11Cycle k, rfl, fig11Cycle_adj⟩
      · exact ⟨fun k ↦ fig11Cycle (k + 1), rfl, fun k ↦ fig11Cycle_adj (k + 1)⟩
      · exact ⟨fun k ↦ fig11Cycle (k + 3), rfl, fun k ↦ fig11Cycle_adj (k + 3)⟩
      · exact ⟨fun k ↦ fig11Cycle (k + 2), rfl, fun k ↦ fig11Cycle_adj (k + 2)⟩
  refine ⟨hR₂, ?_⟩
  ext u
  simp only [flaggedSub2Cells, Set.mem_inter_iff, mem_inNeighborsSet_iff, mem_leavingCells_iff,
    hR₂, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases u
  · simp [fig11G2]
  · simp [fig11G2]
  · simp [fig11G2]
  · simp [fig11G2]
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨⟨7, by decide, by simp [fig11G2]⟩, by decide⟩⟩
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨⟨8, by decide, by simp [fig11G2]⟩, by decide⟩⟩
  · simp [fig11G2]
  · simp [fig11G2]
  · simp [fig11G2]

/-- **Concrete non-vacuity witness for the distributed CIS pipeline**: for the 3D cascade linear
system
`x₁⁺ = 2 x₁ + u`, `x₂⁺ = x₁ + 2 x₂`, `x₃⁺ = x₂ + 2 x₃` on `𝕏 = [-5, 5]³` and `𝕌 = [-1, 1]`
with two-cell box partitions `cells₁, cells₂ : Fin 2 → Set (ℝ × ℝ)` of `[-5, 5]²`, the
overlapping decomposition is consistent, the covers contain the projections of `R_X`,
`(0, 0, 0) ∈ R_X`, and the stabilized output of `validationIter` covers `(0, 0, 0)`. -/
theorem distributed_pipeline_nonVacuity_witness :
    let f : ℝ × ℝ × ℝ → ℝ → ℝ × ℝ × ℝ :=
      fun x u ↦ (2 * x.1 + u, x.1 + 2 * x.2.1, x.2.1 + 2 * x.2.2)
    let f₁ : ℝ × ℝ → ℝ → ℝ × ℝ := fun z₁ u ↦ (2 * z₁.1 + u, z₁.1 + 2 * z₁.2)
    let f₂ : ℝ × ℝ → ℝ → ℝ → ℝ × ℝ := fun z₂ _ x₁ ↦ (x₁ + 2 * z₂.1, z₂.1 + 2 * z₂.2)
    let 𝕏 : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5
    let 𝕌 : Set ℝ := Set.Icc (-1 : ℝ) 1
    let cells₁ : Fin 2 → Set (ℝ × ℝ) := fun i ↦
      if i = 0 then Set.Icc (-5 : ℝ) 0 ×ˢ Set.Icc (-5 : ℝ) 5
      else Set.Icc (0 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5
    let cells₂ : Fin 2 → Set (ℝ × ℝ) := fun i ↦
      if i = 0 then Set.Icc (-5 : ℝ) 0 ×ˢ Set.Icc (-5 : ℝ) 5
      else Set.Icc (0 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5
    let bundle := distributedStep f₁ f₂ 𝕌 cells₁ cells₂
    let R₁ := bundle.2.1
    let G₂ := bundle.2.2.1
    let R₂ := bundle.2.2.2
    let R₀ := reconstructedPairs cells₁ cells₂ R₁ R₂
    let C_t₀ := flaggedPairs cells₁ cells₂ R₁ G₂
    IsConsistentOverlappingDecomp f f₁ f₂ ∧
      (∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₁, (x.1, x.2.1) ∈ cells₁ v₁) ∧
      (∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₂, (x.2.1, x.2.2) ∈ cells₂ v₂) ∧
      (0, 0, 0) ∈ largestControlInvariantSet f 𝕏 𝕌 ∧
      ∃ k ≤ Fintype.card (Fin 2 × Fin 2),
        (∀ m ≥ k,
          validationIter (setValuedMap f 𝕌) (reconstructedCell cells₁ cells₂) C_t₀ R₀ m =
            validationIter (setValuedMap f 𝕌) (reconstructedCell cells₁ cells₂) C_t₀ R₀ k) ∧
        (0, 0, 0) ∈ reconstructedSet cells₁ cells₂
          (validationIter (setValuedMap f 𝕌) (reconstructedCell cells₁ cells₂) C_t₀ R₀ k).2 := by
  intro f f₁ f₂ 𝕏 𝕌 cells₁ cells₂ bundle R₁ G₂ R₂ R₀ C_t₀
  have hcons : IsConsistentOverlappingDecomp f f₁ f₂ :=
    isConsistentOverlappingDecomp_iff.mpr fun _ _ _ _ ↦ ⟨rfl, rfl⟩
  have hcov₁ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₁, (x.1, x.2.1) ∈ cells₁ v₁ := by
    intro x hx
    obtain ⟨hx₁, hx₂, _⟩ := largestControlInvariantSet_subset f 𝕏 𝕌 hx
    by_cases hle : x.1 ≤ 0
    · refine ⟨0, ?_⟩
      simp only [cells₁, ↓reduceIte, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨hx₁.1, hle⟩, hx₂.1, hx₂.2⟩
    · refine ⟨1, ?_⟩
      have hge : (0 : ℝ) ≤ x.1 := le_of_not_ge hle
      simp only [cells₁, one_ne_zero, ↓reduceIte, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨hge, hx₁.2⟩, hx₂.1, hx₂.2⟩
  have hcov₂ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₂, (x.2.1, x.2.2) ∈ cells₂ v₂ := by
    intro x hx
    obtain ⟨_, hx₂, hx₃⟩ := largestControlInvariantSet_subset f 𝕏 𝕌 hx
    by_cases hle : x.2.1 ≤ 0
    · refine ⟨0, ?_⟩
      simp only [cells₂, ↓reduceIte, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨hx₂.1, hle⟩, hx₃.1, hx₃.2⟩
    · refine ⟨1, ?_⟩
      have hge : (0 : ℝ) ≤ x.2.1 := le_of_not_ge hle
      simp only [cells₂, one_ne_zero, ↓reduceIte, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨hge, hx₂.2⟩, hx₃.1, hx₃.2⟩
  have h0_inv : Dynamics.IsControlInvariantSet f 𝕏 𝕌 {(0, 0, 0)} := by
    refine ⟨?_, ?_⟩
    · rintro x rfl
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num⟩⟩
    · rintro x rfl
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp [f]
  have h0_mem : (0, 0, 0) ∈ largestControlInvariantSet f 𝕏 𝕌 :=
    subset_largestControlInvariantSet h0_inv rfl
  obtain ⟨⟨k, hk_le, hstab⟩, hcov_k⟩ :=
    distributed_pipeline_sound_and_terminates hcons hcov₁ hcov₂
  exact ⟨hcons, hcov₁, hcov₂, h0_mem, k, hk_le, hstab, hcov_k k h0_mem⟩

end Figure11Benchmark

end Papers.arxiv_2205_05622
