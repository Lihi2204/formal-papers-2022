module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00539.Defs

/-!
# Structural Transfer, Prefix Unrolling, and Symmetry for Ladder GSAWs

Graph isomorphism invariance, barrier congruence, component separation, induced-subgraph transfer,
prefix-walk length-width unrolling, and starting-vertex symmetry theorems for growing self-avoiding
walks (GSAWs) on ladder graphs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_00539.trappedProb_map_iso`,
  `Papers.arxiv_2207_00539.trappedProbLW_map_iso`:
  graph isomorphism invariance of trapping distributions.
* `Papers.arxiv_2207_00539.trappedProb_congr_barrier_of_sep`,
  `Papers.arxiv_2207_00539.trappedProbLW_congr_barrier_of_sep`,
  `Papers.arxiv_2207_00539.trappedProb_induce_of_sep`,
  `Papers.arxiv_2207_00539.trappedProbLW_induce_of_sep`:
  component separation and induced-subgraph transfer theorems.
* `Papers.arxiv_2207_00539.prefixTrappedProbLW`:
  prefix-accumulating joint length-width distribution for unrolling initial segments.
* `Papers.arxiv_2207_00539.trappedProbLW_oneSidedSquare_row_symm`,
  `Papers.arxiv_2207_00539.trappedProbLW_twoSidedSquare_vertex_symm`:
  starting-vertex symmetry on `L*_∞` and `L_∞`.

## Source correspondence

Corresponds to the symmetry, barrier-separation, and renewal-cut arguments in Sections 2.1–2.4 of
Klotz and Sullivan (`arXiv:2207.00539v1`), including Figure `figure:one-sided-ladder` and Figure
`figure:one-sided-ladder-base-weight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00539

open scoped BigOperators

/-! ### 1. Isomorphism Invariance & Barrier Congruence for Walks -/

section WalkTransfer

variable {V : Type*} (G : SimpleGraph V)

lemma isTrapped_map_iso {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (B : Finset V) {u v : V} (p : G.Walk u v) :
    IsTrapped H (B.map e.toEquiv.toEmbedding) (p.map e.toHom) ↔ IsTrapped G B p := by
  have hinj : Function.Injective e.toHom := e.injective
  simp only [isTrapped_iff, SimpleGraph.Walk.isPath_map_iff_of_injective hinj,
    SimpleGraph.Walk.support_map, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hp, hAv, hTr⟩
    refine ⟨hp, fun x hx hB ↦ hAv (e x) ⟨x, hx, rfl⟩ ⟨x, hB, rfl⟩, fun w hw ↦ ?_⟩
    exact (hTr (e w) (e.map_rel_iff.mpr hw)).imp (fun ⟨_, hz, he⟩ ↦ e.injective he ▸ hz)
      (fun ⟨_, hz, he⟩ ↦ e.injective he ▸ hz)
  · rintro ⟨hp, hAv, hTr⟩
    refine ⟨hp, fun _ ⟨x, hx, he⟩ ⟨_, hz, he'⟩ ↦ hAv x hx (e.injective (he'.trans he.symm) ▸ hz),
      fun y hy ↦ ?_⟩
    exact (hTr (e.symm y) (e.map_rel_iff.mp (by simpa using hy))).imp
      (fun hB ↦ ⟨e.symm y, hB, e.apply_symm_apply y⟩)
      (fun hS ↦ ⟨e.symm y, hS, e.apply_symm_apply y⟩)

private lemma isTrapped_induce_of_sep {S : Set V} {B_G : Finset V} {B_S : Finset S}
    (hSep : ∀ x : S, x ∉ B_S → ∀ w, G.Adj x.1 w → w ∈ S ∨ w ∈ B_G)
    (hMatch : ∀ x : S, x.1 ∈ B_G ↔ x ∈ B_S)
    {u v : S} (p : (G.induce S).Walk u v) :
    IsTrapped G B_G (p.map (SimpleGraph.Embedding.induce S).toHom) ↔
      IsTrapped (G.induce S) B_S p := by
  have hinj : Function.Injective (SimpleGraph.Embedding.induce S (G := G)).toHom :=
    Subtype.val_injective
  simp only [isTrapped_iff, SimpleGraph.Walk.isPath_map_iff_of_injective hinj,
    SimpleGraph.Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨hPath, hAv, hTr⟩
    refine ⟨hPath, fun x hx hBS ↦ hAv x.1 ⟨x, hx, rfl⟩ ((hMatch x).mpr hBS), fun w hw ↦ ?_⟩
    exact (hTr w.1 hw).imp (hMatch w).mp fun ⟨_, hx, hEq⟩ ↦ Subtype.ext hEq ▸ hx
  · rintro ⟨hPath, hAv, hTr⟩
    refine ⟨hPath, ?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ hBG; exact hAv x hx ((hMatch x).mp hBG)
    rcases hSep v (hAv v p.end_mem_support) w hw with hwS | hwB
    · exact (hTr ⟨w, hwS⟩ hw).imp (hMatch ⟨w, hwS⟩).mpr fun h ↦ ⟨⟨w, hwS⟩, h, rfl⟩
    · exact Or.inl hwB

private lemma walk_map_symm_map {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    {a b : V} (q : G.Walk a b) :
    ((q.map e.toHom).map e.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b) = q := by
  induction q with
  | nil => simp
  | cons h r ih =>
    rename_i x y z
    simp only [SimpleGraph.Walk.map_cons]
    have hcons : ∀ {a₁ a₂ b₁ c₁ c₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₁) (hc : c₁ = c₂)
        (h1 : G.Adj a₁ b₁) (h2 : G.Adj a₂ b₁) (r1 : G.Walk b₁ c₁) (r2 : G.Walk b₁ c₂),
        r1.copy hb hc = r2 → (SimpleGraph.Walk.cons h1 r1).copy ha hc = .cons h2 r2 := by
      rintro _ _ _ _ _ rfl _ rfl _ _ _ _ rfl; rfl
    have hSub : ∀ {y' : V} (hy : y' = y) (h' : G.Adj (e.symm.toHom (e.toHom x)) y')
        (r' : G.Walk y' (e.symm.toHom (e.toHom z))),
        r'.copy hy (e.symm_apply_apply z) = r →
        (SimpleGraph.Walk.cons h' r').copy (e.symm_apply_apply x) (e.symm_apply_apply z) =
          .cons h r := by
      rintro y' rfl h' r' hr
      exact hcons (e.symm_apply_apply x) rfl (e.symm_apply_apply z) h' h r' r hr
    exact hSub (e.symm_apply_apply y) _ _ ih

lemma neighborFinset_map_iso {W : Type*} {H : SimpleGraph W}
    [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (H.neighborSet w)] (e : G ≃g H) (u : V) :
    H.neighborFinset (e u) = (G.neighborFinset u).map e.toEquiv.toEmbedding := by
  ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using h), e.apply_symm_apply y⟩,
    fun ⟨_, hx, hEq⟩ ↦ hEq ▸ e.map_rel_iff.mpr hx⟩

end WalkTransfer

section GSAWTransfer

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

lemma isTrapped_congr_barrier {B₁ B₂ : Finset V} {u v : V} (p : G.Walk u v)
    (hAvoid : ∀ x ∈ p.support, x ∉ B₁ ∧ x ∉ B₂)
    (hAvail : availableNeighbors G B₁ v = availableNeighbors G B₂ v) :
    IsTrapped G B₁ p ↔ IsTrapped G B₂ p := by
  simp only [isTrapped_iff]
  have hB : ∀ w, G.Adj v w → (w ∈ B₁ ↔ w ∈ B₂) := fun w hw ↦ by
    have hmem := Finset.ext_iff.mp hAvail w
    simp only [mem_availableNeighbors, hw, true_and] at hmem; exact not_iff_not.mp hmem
  exact ⟨fun ⟨hp, _, hTr⟩ ↦ ⟨hp, fun x hx ↦ (hAvoid x hx).2,
      fun w hw ↦ (hTr w hw).imp (hB w hw).mp id⟩,
    fun ⟨hp, _, hTr⟩ ↦ ⟨hp, fun x hx ↦ (hAvoid x hx).1,
      fun w hw ↦ (hTr w hw).imp (hB w hw).mpr id⟩⟩

lemma availableNeighbors_map_iso {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    [∀ w, Fintype (H.neighborSet w)] (e : G ≃g H) (B : Finset V) (u : V) :
    availableNeighbors H (B.map e.toEquiv.toEmbedding) (e u) =
      (availableNeighbors G B u).map e.toEquiv.toEmbedding := by
  ext y; simp only [mem_availableNeighbors, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨hadj, hnot⟩ ↦ ⟨e.symm y, ⟨e.map_rel_iff.mp (by simpa using hadj),
      fun hmem ↦ hnot ⟨e.symm y, hmem, e.apply_symm_apply y⟩⟩, e.apply_symm_apply y⟩,
    fun ⟨_, ⟨hadj, hnot⟩, hEq⟩ ↦ hEq ▸ ⟨e.map_rel_iff.mpr hadj,
      fun ⟨_, hz, heq⟩ ↦ hnot (e.injective heq ▸ hz)⟩⟩

lemma neighborEnergy_map_iso {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    [∀ w, Fintype (H.neighborSet w)] (e : G ≃g H) (C : ℝ) (B : Finset V) (w : V) :
    neighborEnergy H C (B.map e.toEquiv.toEmbedding) (e w) = neighborEnergy G C B w := by
  rw [neighborEnergy_def, neighborEnergy_def]; congr 1
  rw [neighborFinset_map_iso G e w, ← Finset.map_inter, Finset.card_map]

lemma stepProb_map_iso {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    [∀ w, Fintype (H.neighborSet w)] (e : G ≃g H) (C : ℝ) (B : Finset V) (u w : V) :
    stepProb H C (B.map e.toEquiv.toEmbedding) (e u) (e w) = stepProb G C B u w := by
  rw [stepProb_def, stepProb_def, availableNeighbors_map_iso G e B u]
  have hmem : e w ∈ (availableNeighbors G B u).map e.toEquiv.toEmbedding ↔
      w ∈ availableNeighbors G B u := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, hx, heq⟩ ↦ e.injective heq ▸ hx, fun hw ↦ ⟨w, hw, rfl⟩⟩
  by_cases hw : w ∈ availableNeighbors G B u
  · simp only [hmem.mpr hw, hw, ↓reduceIte, neighborEnergy_map_iso G e C B w, Finset.sum_map]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ neighborEnergy_map_iso G e C B x
  · simp only [mt hmem.mp hw, hw, ↓reduceIte]

lemma walkProb_map_iso {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    [∀ w, Fintype (H.neighborSet w)] (e : G ≃g H) (C : ℝ) (B : Finset V)
    {u v : V} (p : G.Walk u v) :
    walkProb H C (B.map e.toEquiv.toEmbedding) (p.map e.toHom) = walkProb G C B p := by
  induction p generalizing B with
  | nil => simp
  | cons h q ih =>
    rename_i a b c
    rw [SimpleGraph.Walk.map_cons, walkProb_cons, walkProb_cons]
    have hins : insert (e.toHom a) (B.map e.toEquiv.toEmbedding) =
        (insert a B).map e.toEquiv.toEmbedding := by ext y; simp
    have hstep : stepProb H C (B.map e.toEquiv.toEmbedding) (e.toHom a) (e.toHom b) =
        stepProb G C B a b := stepProb_map_iso G e C B a b
    rw [hstep, hins, ih (insert a B)]

lemma walkProb_congr_barrier {C : ℝ} {B₁ B₂ : Finset V} {R : Set V}
    {u v : V} (p : G.Walk u v) (hsupp : ∀ x ∈ p.support, x ∈ R)
    (hR : ∀ x ∈ R, G.neighborFinset x ∩ B₁ = G.neighborFinset x ∩ B₂)
    (hStep : ∀ x ∈ R, ∀ w ∈ availableNeighbors G B₁ x,
      G.neighborFinset w ∩ B₁ = G.neighborFinset w ∩ B₂) :
    walkProb G C B₁ p = walkProb G C B₂ p := by
  induction p generalizing B₁ B₂ with
  | nil => simp
  | cons h q ih =>
    rename_i a b c
    have haR : a ∈ R := hsupp a (by simp)
    have hAvailEq : availableNeighbors G B₁ a = availableNeighbors G B₂ a := by
      ext y; have hInt := Finset.ext_iff.mp (hR a haR) y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hInt
      simp only [mem_availableNeighbors]; tauto
    have hstep : stepProb G C B₁ a b = stepProb G C B₂ a b := by
      rw [stepProb_def, stepProb_def, ← hAvailEq]; split_ifs with hb
      · rw [show neighborEnergy G C B₁ b = neighborEnergy G C B₂ b by
            simp [neighborEnergy_def, hStep a haR b hb],
          show ∑ x ∈ availableNeighbors G B₁ a, neighborEnergy G C B₁ x =
              ∑ x ∈ availableNeighbors G B₁ a, neighborEnergy G C B₂ x from
            Finset.sum_congr rfl fun x hx ↦ by simp [neighborEnergy_def, hStep a haR x hx]]
      · rfl
    have hR' : ∀ x ∈ R, G.neighborFinset x ∩ insert a B₁ = G.neighborFinset x ∩ insert a B₂ := by
      intro x hx; ext y; have hInt := Finset.ext_iff.mp (hR x hx) y
      simp only [Finset.mem_inter, Finset.mem_insert] at hInt ⊢; tauto
    have hStep' : ∀ x ∈ R, ∀ w ∈ availableNeighbors G (insert a B₁) x,
        G.neighborFinset w ∩ insert a B₁ = G.neighborFinset w ∩ insert a B₂ := by
      intro x hx w hw
      have hw' : w ∈ availableNeighbors G B₁ x := by
        simp only [mem_availableNeighbors, Finset.mem_insert, not_or] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
      ext y; have hInt := Finset.ext_iff.mp (hStep x hx w hw') y
      simp only [Finset.mem_inter, Finset.mem_insert] at hInt ⊢; tauto
    rw [walkProb_cons, walkProb_cons, hstep]; congr 1
    exact ih (fun x hx ↦ hsupp x (by simp [hx])) hR' hStep'

lemma walkProb_one_congr_barrier {B₁ B₂ : Finset V} {u v : V} (p : G.Walk u v)
    (hAvail : ∀ x ∈ p.support, availableNeighbors G B₁ x = availableNeighbors G B₂ x) :
    walkProb G 1 B₁ p = walkProb G 1 B₂ p := by
  induction p generalizing B₁ B₂ with
  | nil => simp
  | cons h q ih =>
    rename_i a b c
    have hstep : stepProb G 1 B₁ a b = stepProb G 1 B₂ a b := by
      rw [stepProb_unbiased, stepProb_unbiased, hAvail a (by simp)]
    rw [walkProb_cons, walkProb_cons, hstep]; congr 1
    refine ih fun x hx ↦ ?_; ext y
    have hy := Finset.ext_iff.mp (hAvail x (by simp [hx])) y
    simp only [mem_availableNeighbors, Finset.mem_insert, not_or] at hy ⊢; tauto

end GSAWTransfer

/-! ### 2. Graph Isomorphism Invariance of Trapping Distributions -/

section IsoInvariance

private lemma sum_trappedWalksOfLength_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (H.neighborSet w)]
    (e : G ≃g H) (B : Finset V) (v₀ : V) (ℓ : ℕ) (f : (Σ v : W, H.Walk (e v₀) v) → ℝ) :
    ∑ x ∈ trappedWalksOfLength H (B.map e.toEquiv.toEmbedding) (e v₀) ℓ, f x =
      ∑ x ∈ trappedWalksOfLength G B v₀ ℓ, f ⟨e x.1, x.2.map e.toHom⟩ := by
  symm
  refine Finset.sum_bij (fun x _ ↦ ⟨e x.1, x.2.map e.toHom⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro ⟨_, p⟩ hx
    simp only [mem_trappedWalksOfLength_iff] at hx ⊢
    exact ⟨by simp [hx.1], (isTrapped_map_iso G e B p).mpr hx.2⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
    obtain ⟨hvEq, hpEq⟩ := Sigma.mk.inj_iff.mp hEq
    obtain rfl := e.injective hvEq
    obtain rfl := SimpleGraph.Walk.map_injective_of_injective e.injective _ _ (eq_of_heq hpEq)
    rfl
  · intro ⟨v, p⟩ hx
    simp only [mem_trappedWalksOfLength_iff] at hx
    let q : G.Walk v₀ (e.symm v) := (p.map e.symm.toHom).copy (e.symm_apply_apply v₀) rfl
    have hMapQ : (q.map e.toHom).copy rfl (e.apply_symm_apply v) = p := by
      dsimp only [q]; rw [SimpleGraph.Walk.map_copy, SimpleGraph.Walk.copy_copy]
      exact walk_map_symm_map H e.symm p
    have hB : (B.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = B := by
      ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨a, ha, h1⟩, h2⟩ ↦ by
          have : a = z := by simpa [← h1] using h2
          exact this ▸ ha,
        fun hz ↦ ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩⟩
    have hTrapQ : IsTrapped G B q := by
      have h1 := (isTrapped_map_iso H e.symm (B.map e.toEquiv.toEmbedding) p).mpr hx.2
      rw [hB] at h1
      have hC : ∀ {a b a' b' : V} (r : G.Walk a b) (ha : a = a') (hb : b = b'),
          IsTrapped G B (r.copy ha hb) ↔ IsTrapped G B r := by rintro _ _ _ _ _ rfl rfl; rfl
      exact (hC _ _ _).mpr h1
    refine ⟨⟨e.symm v, q⟩, (mem_trappedWalksOfLength_iff G).mpr ⟨by simp [q, hx.1], hTrapQ⟩,
      Sigma.ext (e.apply_symm_apply v) ?_⟩
    have hheq : ∀ {a b b' : W} (r : H.Walk a b) (hb : b = b'), HEq (r.copy rfl hb) r := by
      rintro _ _ _ _ rfl; exact HEq.rfl
    exact (hheq (q.map e.toHom) (e.apply_symm_apply v)).symm.trans (heq_of_eq hMapQ)

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (H.neighborSet w)]

/-- Graph isomorphism invariance of the trapping length distribution. -/
theorem trappedProb_map_iso (e : G ≃g H) (C : ℝ) (B : Finset V) (v₀ : V) (ℓ : ℕ) :
    trappedProb H C (B.map e.toEquiv.toEmbedding) (e v₀) ℓ = trappedProb G C B v₀ ℓ := by
  rw [trappedProb_def, trappedProb_def, sum_trappedWalksOfLength_map_iso e B v₀ ℓ]
  exact Finset.sum_congr rfl fun x _ ↦ walkProb_map_iso G e C B x.2

/-- Graph isomorphism invariance of the joint length-width trapping distribution under an
`x`-coordinate isometry `xCoord' (e v) = ± xCoord v + c`. -/
theorem trappedProbLW_map_iso (e : G ≃g H) (C : ℝ) (B : Finset V) (v₀ : V)
    (xCoord : V → ℤ) (xCoord' : W → ℤ) (s c : ℤ)
    (hs : s = 1 ∨ s = -1) (hIso : ∀ v, xCoord' (e v) = s * xCoord v + c) (ℓ w : ℕ) :
    trappedProbLW H C (B.map e.toEquiv.toEmbedding) (e v₀) xCoord' ℓ w =
      trappedProbLW G C B v₀ xCoord ℓ w := by
  rw [trappedProbLW_def, trappedProbLW_def, Finset.sum_filter, Finset.sum_filter,
    sum_trappedWalksOfLength_map_iso e B v₀ ℓ]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [walkWidth_map_isometry G e.toHom xCoord xCoord' s c hs hIso x.2,
      walkProb_map_iso G e C B x.2]

end IsoInvariance

/-! ### 3. Component Separation & Induced-Subgraph Transfer Theorems -/

section Separation

/-- Local finiteness of an induced subgraph `G.induce S` on a decidable vertex set `S`. -/
local instance instFintypeInduceNeighborSetLocal {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    Fintype ((G.induce S).neighborSet u) :=
  Fintype.ofFinset ((G.neighborFinset u.1).subtype (· ∈ S))
    fun v ↦ by simp [SimpleGraph.mem_neighborSet]

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

private lemma trappedWalksOfLength_eq_of_sep {B₁ B₂ : Finset V} {R : Set V} {v₀ : V}
    (hv₀ : v₀ ∈ R) (hDisj₁ : ∀ x ∈ R, x ∉ B₁) (hDisj₂ : ∀ x ∈ R, x ∉ B₂)
    (hSep : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B₁)
    (hAvail : ∀ x ∈ R, availableNeighbors G B₁ x = availableNeighbors G B₂ x) (ℓ : ℕ) :
    trappedWalksOfLength G B₁ v₀ ℓ = trappedWalksOfLength G B₂ v₀ ℓ := by
  have hSep₂ : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B₂ := fun x hx w hw ↦
    (hSep x hx w hw).imp id fun hB₁ ↦ by
      have hmem := Finset.ext_iff.mp (hAvail x hx) w
      simp only [mem_availableNeighbors, hw, true_and] at hmem; tauto
  ext ⟨v, p⟩; simp only [mem_trappedWalksOfLength_iff]
  constructor
  · rintro ⟨hLen, hTr⟩
    have hTr' := (isTrapped_iff G).mp hTr
    have hR := support_subset_of_sep G p hv₀ hTr'.2.1 hSep
    exact ⟨hLen, (isTrapped_congr_barrier G p
      (fun x hx ↦ ⟨hDisj₁ x (hR x hx), hDisj₂ x (hR x hx)⟩)
      (hAvail v (hR v p.end_mem_support))).mp hTr⟩
  · rintro ⟨hLen, hTr⟩
    have hTr' := (isTrapped_iff G).mp hTr
    have hR := support_subset_of_sep G p hv₀ hTr'.2.1 hSep₂
    exact ⟨hLen, (isTrapped_congr_barrier G p
      (fun x hx ↦ ⟨hDisj₁ x (hR x hx), hDisj₂ x (hR x hx)⟩)
      (hAvail v (hR v p.end_mem_support))).mpr hTr⟩

private lemma walkProb_congr_of_sep {C : ℝ} {B₁ B₂ : Finset V} {R : Set V} {v₀ v : V}
    (hv₀ : v₀ ∈ R) (hSep : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B₁)
    (hNeigh : ∀ x ∈ R, G.neighborFinset x ∩ B₁ = G.neighborFinset x ∩ B₂)
    (p : G.Walk v₀ v) (hAvoid : ∀ x ∈ p.support, x ∉ B₁) :
    walkProb G C B₁ p = walkProb G C B₂ p :=
  walkProb_congr_barrier G p (support_subset_of_sep G p hv₀ hAvoid hSep) hNeigh
    fun x hxR w hw ↦ hNeigh w <|
      (hSep x hxR w ((mem_availableNeighbors G).mp hw).1).resolve_right
        ((mem_availableNeighbors G).mp hw).2

private lemma availEq_of_neighEq {B₁ B₂ : Finset V} {R : Set V}
    (hNeigh : ∀ x ∈ R, G.neighborFinset x ∩ B₁ = G.neighborFinset x ∩ B₂) :
    ∀ x ∈ R, availableNeighbors G B₁ x = availableNeighbors G B₂ x := by
  intro x hx; ext y; have hInt := Finset.ext_iff.mp (hNeigh x hx) y
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hInt
  simp only [mem_availableNeighbors]; tauto

/-- Component pruning / separation theorem: if `R` contains `v₀`, is disjoint from `B₁` and `B₂`,
every neighbor of `x ∈ R` lies in `R ∪ B₁`, and `B₁` and `B₂` have identical intersections with
`G.neighborFinset x` for all `x ∈ R`, then the trapping length distribution is unchanged. -/
theorem trappedProb_congr_barrier_of_sep {C : ℝ} {B₁ B₂ : Finset V} {R : Set V} {v₀ : V}
    (hv₀ : v₀ ∈ R) (hDisj₁ : ∀ x ∈ R, x ∉ B₁) (hDisj₂ : ∀ x ∈ R, x ∉ B₂)
    (hSep : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B₁)
    (hNeigh : ∀ x ∈ R, G.neighborFinset x ∩ B₁ = G.neighborFinset x ∩ B₂) (ℓ : ℕ) :
    trappedProb G C B₁ v₀ ℓ = trappedProb G C B₂ v₀ ℓ := by
  have hEq := trappedWalksOfLength_eq_of_sep G hv₀ hDisj₁ hDisj₂ hSep
    (availEq_of_neighEq G hNeigh) ℓ
  rw [trappedProb_def, trappedProb_def, hEq]
  refine Finset.sum_congr rfl fun x hx ↦
    walkProb_congr_of_sep G hv₀ hSep hNeigh x.2
      ((isTrapped_iff G).mp ((mem_trappedWalksOfLength_iff G).mp (hEq ▸ hx)).2).2.1

/-- Component pruning / separation theorem for the joint length-width distribution. -/
theorem trappedProbLW_congr_barrier_of_sep {C : ℝ} {B₁ B₂ : Finset V} {R : Set V} {v₀ : V}
    (xCoord : V → ℤ) (hv₀ : v₀ ∈ R) (hDisj₁ : ∀ x ∈ R, x ∉ B₁) (hDisj₂ : ∀ x ∈ R, x ∉ B₂)
    (hSep : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B₁)
    (hNeigh : ∀ x ∈ R, G.neighborFinset x ∩ B₁ = G.neighborFinset x ∩ B₂) (ℓ w : ℕ) :
    trappedProbLW G C B₁ v₀ xCoord ℓ w = trappedProbLW G C B₂ v₀ xCoord ℓ w := by
  have hEq := trappedWalksOfLength_eq_of_sep G hv₀ hDisj₁ hDisj₂ hSep
    (availEq_of_neighEq G hNeigh) ℓ
  rw [trappedProbLW_def, trappedProbLW_def, hEq]
  refine Finset.sum_congr rfl fun x hx ↦
    walkProb_congr_of_sep G hv₀ hSep hNeigh x.2
      ((isTrapped_iff G).mp
        ((mem_trappedWalksOfLength_iff G).mp (hEq ▸ (Finset.mem_filter.mp hx).1)).2).2.1

/-- Unbiased (`C = 1`) component separation theorem, requiring only matching available neighbors
on `R`. -/
theorem trappedProb_one_congr_barrier_of_sep {B₁ B₂ : Finset V} {R : Set V} {v₀ : V}
    (hv₀ : v₀ ∈ R) (hDisj₁ : ∀ x ∈ R, x ∉ B₁) (hDisj₂ : ∀ x ∈ R, x ∉ B₂)
    (hSep : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B₁)
    (hAvail : ∀ x ∈ R, availableNeighbors G B₁ x = availableNeighbors G B₂ x) (ℓ : ℕ) :
    trappedProb G 1 B₁ v₀ ℓ = trappedProb G 1 B₂ v₀ ℓ := by
  have hEq := trappedWalksOfLength_eq_of_sep G hv₀ hDisj₁ hDisj₂ hSep hAvail ℓ
  rw [trappedProb_def, trappedProb_def, hEq]
  refine Finset.sum_congr rfl fun x hx ↦ walkProb_one_congr_barrier G x.2 fun z hz ↦
    hAvail z (support_subset_of_sep G x.2 hv₀
      ((isTrapped_iff G).mp ((mem_trappedWalksOfLength_iff G).mp (hEq ▸ hx)).2).2.1 hSep z hz)

/-- Unbiased (`C = 1`) component separation theorem for the joint length-width distribution. -/
theorem trappedProbLW_one_congr_barrier_of_sep {B₁ B₂ : Finset V} {R : Set V} {v₀ : V}
    (xCoord : V → ℤ) (hv₀ : v₀ ∈ R) (hDisj₁ : ∀ x ∈ R, x ∉ B₁) (hDisj₂ : ∀ x ∈ R, x ∉ B₂)
    (hSep : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B₁)
    (hAvail : ∀ x ∈ R, availableNeighbors G B₁ x = availableNeighbors G B₂ x) (ℓ w : ℕ) :
    trappedProbLW G 1 B₁ v₀ xCoord ℓ w = trappedProbLW G 1 B₂ v₀ xCoord ℓ w := by
  have hEq := trappedWalksOfLength_eq_of_sep G hv₀ hDisj₁ hDisj₂ hSep hAvail ℓ
  rw [trappedProbLW_def, trappedProbLW_def, hEq]
  refine Finset.sum_congr rfl fun x hx ↦ walkProb_one_congr_barrier G x.2 fun z hz ↦
    hAvail z (support_subset_of_sep G x.2 hv₀
      ((isTrapped_iff G).mp
        ((mem_trappedWalksOfLength_iff G).mp (hEq ▸ (Finset.mem_filter.mp hx).1)).2).2.1
        hSep z hz)

private lemma card_inter_insert_eq {α : Type*} [DecidableEq α] (s t : Finset α) {a : α}
    (ha : a ∉ t) : (s ∩ insert a t).card = (s ∩ t).card + if a ∈ s then 1 else 0 := by
  by_cases has : a ∈ s
  · have hEq : s ∩ insert a t = insert a (s ∩ t) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hz, h⟩ ↦ h.elim Or.inl fun ht ↦ Or.inr ⟨hz, ht⟩,
        fun h ↦ h.elim (fun he ↦ ⟨he ▸ has, Or.inl he⟩) fun ⟨hz, ht⟩ ↦ ⟨hz, Or.inr ht⟩⟩
    simp only [has, ↓reduceIte]; rw [hEq, Finset.card_insert_of_notMem (by simp [ha])]
  · have hEq : s ∩ insert a t = s ∩ t := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, h.resolve_left fun he ↦ has (he ▸ hz)⟩,
        fun ⟨hz, ht⟩ ↦ ⟨hz, Or.inr ht⟩⟩
    simp only [has, ↓reduceIte, add_zero, hEq]

private lemma walkProb_induce_of_sep {S : Set V} [DecidablePred (· ∈ S)]
    {C : ℝ} {B_G : Finset V} {B_S : Finset S}
    (hSep : ∀ x : S, x ∉ B_S → ∀ w, G.Adj x.1 w → w ∈ S ∨ w ∈ B_G)
    (hMatch : ∀ x : S, x.1 ∈ B_G ↔ x ∈ B_S)
    (hEnergy : ∀ w : S, w ∉ B_S →
      neighborEnergy G C B_G w.1 = neighborEnergy (G.induce S) C B_S w)
    {u v : S} (p : (G.induce S).Walk u v) (hPath : p.IsPath)
    (hAvoid : ∀ x ∈ p.support, x ∉ B_S) :
    walkProb G C B_G (p.map (SimpleGraph.Embedding.induce S).toHom) =
      walkProb (G.induce S) C B_S p := by
  induction p generalizing B_G B_S with
  | nil => simp
  | cons h q ih =>
    rename_i a b c
    obtain ⟨hqPath, haNotQ⟩ := (SimpleGraph.Walk.cons_isPath_iff h q).mp hPath
    have haNot : a ∉ B_S := hAvoid a (by simp)
    have hbNot : b ∉ B_S := hAvoid b (by simp)
    have hAvailImg : availableNeighbors G B_G a.1 =
        (availableNeighbors (G.induce S) B_S a).map (Function.Embedding.subtype _) := by
      ext y; simp only [mem_availableNeighbors, Finset.mem_map, Function.Embedding.coe_subtype,
        Subtype.exists, SimpleGraph.induce_adj]
      exact ⟨fun ⟨hadj, hnotB⟩ ↦
          let hyS := (hSep a haNot y hadj).resolve_right hnotB
          ⟨y, hyS, ⟨hadj, fun hBS ↦ hnotB ((hMatch ⟨y, hyS⟩).mpr hBS)⟩, rfl⟩,
        fun ⟨_, hyS, ⟨hadj, hnotBS⟩, hEq⟩ ↦
          hEq ▸ ⟨hadj, fun hBG ↦ hnotBS ((hMatch ⟨_, hyS⟩).mp hBG)⟩⟩
    have hStepEq : stepProb G C B_G a.1 b.1 = stepProb (G.induce S) C B_S a b := by
      rw [stepProb_def, stepProb_def]
      have hbMemS : b ∈ availableNeighbors (G.induce S) B_S a :=
        (mem_availableNeighbors (G.induce S)).mpr ⟨h, hbNot⟩
      have hbMemG : b.1 ∈ availableNeighbors G B_G a.1 := by
        rw [hAvailImg]; exact Finset.mem_map.mpr ⟨b, hbMemS, rfl⟩
      simp only [hbMemG, hbMemS, ↓reduceIte]
      rw [hAvailImg, Finset.sum_map, hEnergy b hbNot]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦
        hEnergy x ((mem_availableNeighbors (G.induce S)).mp hx).2
    have hEnergyNext : ∀ w : S, w ∉ insert a B_S →
        neighborEnergy G C (insert a.1 B_G) w.1 =
          neighborEnergy (G.induce S) C (insert a B_S) w := fun w hw ↦ by
      have hw' : w ∉ B_S := fun h ↦ hw (Finset.mem_insert_of_mem h)
      have haNotBG : a.1 ∉ B_G := fun h ↦ haNot ((hMatch a).mp h)
      have hPrev := hEnergy w hw'; rw [neighborEnergy_def, neighborEnergy_def] at hPrev ⊢
      rw [card_inter_insert_eq (G.neighborFinset w.1) B_G haNotBG,
        card_inter_insert_eq ((G.induce S).neighborFinset w) B_S haNot, pow_add, pow_add, hPrev]
      have hiff : a.1 ∈ G.neighborFinset w.1 ↔ a ∈ (G.induce S).neighborFinset w := by
        simp [SimpleGraph.mem_neighborFinset]
      simp only [hiff]
    rw [SimpleGraph.Walk.map_cons, walkProb_cons, walkProb_cons]
    change stepProb G C B_G a.1 b.1 * walkProb G C (insert a.1 B_G) _ = _
    rw [hStepEq]; congr 1
    exact ih (fun x hx w hw ↦
        (hSep x (fun h ↦ hx (Finset.mem_insert_of_mem h)) w hw).imp id Finset.mem_insert_of_mem)
      (fun x ↦ by simp only [Finset.mem_insert, Subtype.ext_iff, hMatch x])
      hEnergyNext hqPath fun x hx hIns ↦
        (Finset.mem_insert.mp hIns).elim (fun h ↦ haNotQ (h ▸ hx)) (hAvoid x (by simp [hx]))

private lemma sum_trappedWalksOfLength_induce_of_sep {S : Set V} [DecidablePred (· ∈ S)]
    {B_G : Finset V} {B_S : Finset S} {v₀ : S}
    (hSep : ∀ x : S, x ∉ B_S → ∀ w, G.Adj x.1 w → w ∈ S ∨ w ∈ B_G)
    (hMatch : ∀ x : S, x.1 ∈ B_G ↔ x ∈ B_S)
    (ℓ : ℕ) (f : (Σ v : V, G.Walk v₀.1 v) → ℝ) :
    ∑ x ∈ trappedWalksOfLength G B_G v₀.1 ℓ, f x =
      ∑ x ∈ trappedWalksOfLength (G.induce S) B_S v₀ ℓ,
        f ⟨x.1.1, x.2.map (SimpleGraph.Embedding.induce S).toHom⟩ := by
  let R : Set V := {z : V | ∃ h : z ∈ S, (⟨z, h⟩ : S) ∉ B_S}
  have hSepR : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B_G := by
    rintro x ⟨hxS, hxNot⟩ w hw
    rcases hSep ⟨x, hxS⟩ hxNot w hw with hwS | hwB
    · by_cases hwBS : (⟨w, hwS⟩ : S) ∈ B_S
      · exact Or.inr ((hMatch ⟨w, hwS⟩).mpr hwBS)
      · exact Or.inl ⟨hwS, hwBS⟩
    · exact Or.inr hwB
  symm
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1.1, x.2.map (SimpleGraph.Embedding.induce S).toHom⟩)
    ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro ⟨_, p⟩ hx
    simp only [mem_trappedWalksOfLength_iff] at hx ⊢
    exact ⟨(SimpleGraph.Walk.length_map _ _).trans hx.1,
      (isTrapped_induce_of_sep G hSep hMatch p).mpr hx.2⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
    obtain ⟨hvEq, hpEq⟩ := Sigma.mk.inj_iff.mp hEq
    obtain rfl := Subtype.ext hvEq
    obtain rfl :=
      SimpleGraph.Walk.map_injective_of_injective Subtype.val_injective _ _ (eq_of_heq hpEq)
    rfl
  · intro ⟨v, p⟩ hx
    simp only [mem_trappedWalksOfLength_iff] at hx
    have hTr := (isTrapped_iff G).mp hx.2
    have hv₀Not : v₀ ∉ B_S := fun h ↦ hTr.2.1 v₀.1 p.start_mem_support ((hMatch v₀).mpr h)
    have hSuppS : ∀ z ∈ p.support, z ∈ S := fun z hz ↦
      (support_subset_of_sep G (R := R) p ⟨v₀.2, hv₀Not⟩ hTr.2.1 hSepR z hz).1
    let pS : (G.induce S).Walk v₀ ⟨v, hSuppS v p.end_mem_support⟩ :=
      (p.induce S hSuppS).copy (Subtype.ext rfl) rfl
    have hMap : pS.map (SimpleGraph.Embedding.induce S).toHom = p := by
      dsimp only [pS]; rw [SimpleGraph.Walk.map_copy, SimpleGraph.Walk.map_induce]; rfl
    refine ⟨⟨⟨v, hSuppS v p.end_mem_support⟩, pS⟩, ?_, Sigma.ext rfl (heq_of_eq hMap)⟩
    simp only [mem_trappedWalksOfLength_iff]
    exact ⟨(SimpleGraph.Walk.length_map _ pS).symm.trans
        ((congrArg SimpleGraph.Walk.length hMap).trans hx.1),
      (isTrapped_induce_of_sep G hSep hMatch pS).mp (hMap.symm ▸ hx.2)⟩

/-- Induced-subgraph transfer theorem for trapping length probabilities. -/
theorem trappedProb_induce_of_sep {S : Set V} [DecidablePred (· ∈ S)]
    {C : ℝ} {B_G : Finset V} {B_S : Finset S} {v₀ : S}
    (hSep : ∀ x : S, x ∉ B_S → ∀ w, G.Adj x.1 w → w ∈ S ∨ w ∈ B_G)
    (hMatch : ∀ x : S, x.1 ∈ B_G ↔ x ∈ B_S)
    (hEnergy : ∀ w : S, w ∉ B_S →
      neighborEnergy G C B_G w.1 = neighborEnergy (G.induce S) C B_S w)
    (ℓ : ℕ) :
    trappedProb G C B_G v₀.1 ℓ = trappedProb (G.induce S) C B_S v₀ ℓ := by
  rw [trappedProb_def, trappedProb_def, sum_trappedWalksOfLength_induce_of_sep G hSep hMatch ℓ]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hTr := (isTrapped_iff (G.induce S)).mp ((mem_trappedWalksOfLength_iff (G.induce S)).mp hx).2
  exact walkProb_induce_of_sep G hSep hMatch hEnergy x.2 hTr.1 hTr.2.1

/-- Induced-subgraph transfer theorem for the joint length-width trapping distribution. -/
theorem trappedProbLW_induce_of_sep {S : Set V} [DecidablePred (· ∈ S)]
    {C : ℝ} {B_G : Finset V} {B_S : Finset S} {v₀ : S}
    (xCoord : V → ℤ)
    (hSep : ∀ x : S, x ∉ B_S → ∀ w, G.Adj x.1 w → w ∈ S ∨ w ∈ B_G)
    (hMatch : ∀ x : S, x.1 ∈ B_G ↔ x ∈ B_S)
    (hEnergy : ∀ w : S, w ∉ B_S →
      neighborEnergy G C B_G w.1 = neighborEnergy (G.induce S) C B_S w)
    (ℓ w : ℕ) :
    trappedProbLW G C B_G v₀.1 xCoord ℓ w =
      trappedProbLW (G.induce S) C B_S v₀ (fun x ↦ xCoord x.1) ℓ w := by
  rw [trappedProbLW_def, trappedProbLW_def, Finset.sum_filter, Finset.sum_filter,
    sum_trappedWalksOfLength_induce_of_sep G hSep hMatch ℓ]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hTr := (isTrapped_iff (G.induce S)).mp ((mem_trappedWalksOfLength_iff (G.induce S)).mp hx).2
  have hW : walkWidth G xCoord (x.2.map (SimpleGraph.Embedding.induce S).toHom) =
      walkWidth (G.induce S) (fun y ↦ xCoord y.1) x.2 :=
    walkWidth_map_isometry (G.induce S) (SimpleGraph.Embedding.induce S).toHom
      (fun y ↦ xCoord y.1) xCoord 1 0 (Or.inl rfl) (fun _ ↦ by simp) x.2
  exact ite_congr (congrArg (· = w) hW)
    (fun _ ↦ walkProb_induce_of_sep G hSep hMatch hEnergy x.2 hTr.1 hTr.2.1) (fun _ ↦ rfl)

end Separation

/-! ### 4. Prefix-Accumulating Joint Length-Width Unrolling -/

section PrefixUnroll

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

/-- Joint length-width trapping weight from `u` avoiding barrier `B` when measuring total width
after prepending an already-traversed prefix walk `pPre : G.Walk v₀ u`. -/
noncomputable def prefixTrappedProbLW (C : ℝ) (xCoord : V → ℤ) {v₀ : V}
    (B : Finset V) (u : V) (pPre : G.Walk v₀ u) (ℓ w : ℕ) : ℝ :=
  ∑ y ∈ trappedWalksOfLength G B u ℓ,
    if walkWidth G xCoord (pPre.append y.2) = w then walkProb G C B y.2 else 0

@[simp] lemma prefixTrappedProbLW_nil (C : ℝ) (xCoord : V → ℤ) (B : Finset V) (v₀ : V) (ℓ w : ℕ) :
    prefixTrappedProbLW G C xCoord B v₀ (.nil : G.Walk v₀ v₀) ℓ w =
      trappedProbLW G C B v₀ xCoord ℓ w := by
  rw [prefixTrappedProbLW, trappedProbLW_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hw : walkWidth G xCoord y.2 = w <;> simp [hw]

lemma prefixTrappedProbLW_zero (C : ℝ) (xCoord : V → ℤ) {v₀ u : V} {B : Finset V} (hu : u ∉ B)
    (pPre : G.Walk v₀ u) (w : ℕ) :
    prefixTrappedProbLW G C xCoord B u pPre 0 w =
      if availableNeighbors G B u = ∅ ∧ walkWidth G xCoord pPre = w then 1 else 0 := by
  unfold prefixTrappedProbLW
  rw [sum_trappedWalksOfLength_zero G hu]
  by_cases hE : availableNeighbors G B u = ∅ <;> by_cases hw : walkWidth G xCoord pPre = w <;>
    simp [hE, hw]

lemma prefixTrappedProbLW_succ (C : ℝ) (xCoord : V → ℤ) {v₀ u : V} {B : Finset V} (hu : u ∉ B)
    (pPre : G.Walk v₀ u) (ℓ w : ℕ) :
    prefixTrappedProbLW G C xCoord B u pPre (ℓ + 1) w =
      ∑ u' ∈ (availableNeighbors G B u).attach,
        stepProb G C B u u'.1 *
          prefixTrappedProbLW G C xCoord (insert u B) u'.1
            (pPre.append (.cons ((mem_availableNeighbors G).mp u'.2).1 .nil)) ℓ w := by
  unfold prefixTrappedProbLW
  rw [sum_trappedWalksOfLength_succ G hu ℓ]
  refine Finset.sum_congr rfl fun ⟨u', hu'⟩ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have happ : pPre.append (.cons ((mem_availableNeighbors G).mp hu').1 y.2) =
      (pPre.append (.cons ((mem_availableNeighbors G).mp hu').1 .nil)).append y.2 := by
    rw [← SimpleGraph.Walk.append_assoc]; simp
  rw [happ, walkProb_cons]; split_ifs <;> ring

lemma prefixTrappedProbLW_cut_le (C : ℝ) (xCoord : V → ℤ) {v₀ u : V} {B : Finset V}
    (pPre : G.Walk v₀ u) (hp : walkMaxX G xCoord pPre ≤ xCoord u)
    (hSep : ∀ x : V, xCoord u ≤ xCoord x → ∀ z, G.Adj x z → xCoord u ≤ xCoord z ∨ z ∈ B)
    (ℓ w : ℕ) :
    prefixTrappedProbLW G C xCoord B u pPre ℓ w =
      if walkWidth G xCoord pPre ≤ w then
        trappedProbLW G C B u xCoord ℓ (w - walkWidth G xCoord pPre)
      else 0 := by
  unfold prefixTrappedProbLW
  rw [trappedProbLW_def, Finset.sum_filter]
  have hWidth : ∀ y ∈ trappedWalksOfLength G B u ℓ,
      walkWidth G xCoord (pPre.append y.2) = walkWidth G xCoord pPre + walkWidth G xCoord y.2 := by
    intro y hy
    have hTr := (isTrapped_iff G).mp ((mem_trappedWalksOfLength_iff G).mp hy).2
    have hSupp := support_subset_of_sep G (R := {x | xCoord u ≤ xCoord x}) y.2
      (le_rfl : xCoord u ≤ xCoord u) hTr.2.1 hSep
    have hMin : xCoord u ≤ walkMinX G xCoord y.2 := by
      have h : ∀ {a b : V} (q : G.Walk a b), (∀ z ∈ q.support, xCoord u ≤ xCoord z) →
          xCoord u ≤ walkMinX G xCoord q := by
        intro a b q; induction q with
        | nil => intro hq; simp only [walkMinX_nil]; exact hq _ (by simp)
        | cons _ _ ih =>
          intro hq; simp only [walkMinX_cons, le_min_iff]
          exact ⟨hq _ (by simp), ih fun z hz ↦ hq z (by simp [hz])⟩
      exact h y.2 hSupp
    exact walkWidth_append_of_le G xCoord pPre y.2 hp hMin
  split_ifs with hle
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [hWidth y hy]
    by_cases hEq : walkWidth G xCoord pPre + walkWidth G xCoord y.2 = w
    · have hEq' : walkWidth G xCoord y.2 = w - walkWidth G xCoord pPre := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hEq).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hEq').elim)]
    · have hNe' : walkWidth G xCoord y.2 ≠ w - walkWidth G xCoord pPre := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hEq h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hNe' h).elim)]
  · refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [hWidth y hy, ite_eq_right_iff.mpr (fun hEq ↦ absurd (by omega) hle)]

lemma prefixTrappedProbLW_cut_ge (C : ℝ) (xCoord : V → ℤ) {v₀ u : V} {B : Finset V}
    (pPre : G.Walk v₀ u) (hp : xCoord u ≤ walkMinX G xCoord pPre)
    (hSep : ∀ x : V, xCoord x ≤ xCoord u → ∀ z, G.Adj x z → xCoord z ≤ xCoord u ∨ z ∈ B)
    (ℓ w : ℕ) :
    prefixTrappedProbLW G C xCoord B u pPre ℓ w =
      if walkWidth G xCoord pPre ≤ w then
        trappedProbLW G C B u xCoord ℓ (w - walkWidth G xCoord pPre)
      else 0 := by
  unfold prefixTrappedProbLW
  rw [trappedProbLW_def, Finset.sum_filter]
  have hWidth : ∀ y ∈ trappedWalksOfLength G B u ℓ,
      walkWidth G xCoord (pPre.append y.2) = walkWidth G xCoord pPre + walkWidth G xCoord y.2 := by
    intro y hy
    have hTr := (isTrapped_iff G).mp ((mem_trappedWalksOfLength_iff G).mp hy).2
    have hSupp := support_subset_of_sep G (R := {x | xCoord x ≤ xCoord u}) y.2
      (le_rfl : xCoord u ≤ xCoord u) hTr.2.1 hSep
    have hMax : walkMaxX G xCoord y.2 ≤ xCoord u := by
      have h : ∀ {a b : V} (q : G.Walk a b), (∀ z ∈ q.support, xCoord z ≤ xCoord u) →
          walkMaxX G xCoord q ≤ xCoord u := by
        intro a b q; induction q with
        | nil => intro hq; simp only [walkMaxX_nil]; exact hq _ (by simp)
        | cons _ _ ih =>
          intro hq; simp only [walkMaxX_cons, max_le_iff]
          exact ⟨hq _ (by simp), ih fun z hz ↦ hq z (by simp [hz])⟩
      exact h y.2 hSupp
    exact walkWidth_append_of_ge G xCoord pPre y.2 hp hMax
  split_ifs with hle
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [hWidth y hy]
    by_cases hEq : walkWidth G xCoord pPre + walkWidth G xCoord y.2 = w
    · have hEq' : walkWidth G xCoord y.2 = w - walkWidth G xCoord pPre := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hEq).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hEq').elim)]
    · have hNe' : walkWidth G xCoord y.2 ≠ w - walkWidth G xCoord pPre := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hEq h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hNe' h).elim)]
  · refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [hWidth y hy, ite_eq_right_iff.mpr (fun hEq ↦ absurd (by omega) hle)]

end PrefixUnroll

/-! ### 5. Square-Ladder Symmetries and Starting-Vertex Invariance -/

/-- Row-flip automorphism `(r, n) ↦ (flipRow r, n)` of `oneSidedSquareLadder`. -/
def oneSidedRowFlipIso : oneSidedSquareLadder ≃g oneSidedSquareLadder where
  toFun v := (flipRow v.1, v.2)
  invFun v := (flipRow v.1, v.2)
  left_inv v := by rcases v with ⟨r, n⟩; simp
  right_inv v := by rcases v with ⟨r, n⟩; simp
  map_rel_iff' {a b} := by
    rcases a with ⟨r1, n1⟩; rcases b with ⟨r2, n2⟩
    simp only [Equiv.coe_fn_mk, oneSidedSquareLadder_adj]
    fin_cases r1 <;> fin_cases r2 <;> simp

/-- Starting-row symmetry on `L*_∞`: starting at `(1, 0)` yields the exact same joint length-width
trapping distribution as starting at `(0, 0)` for every bias `C`. -/
theorem trappedProbLW_oneSidedSquare_row_symm (C : ℝ) (ℓ w : ℕ) :
    trappedProbLW oneSidedSquareLadder C ∅ (1, 0) oneSidedSquareXCoord ℓ w =
      trappedProbLW oneSidedSquareLadder C ∅ (0, 0) oneSidedSquareXCoord ℓ w := by
  have hIso := trappedProbLW_map_iso oneSidedSquareLadder oneSidedSquareLadder oneSidedRowFlipIso
    C ∅ (0, 0) oneSidedSquareXCoord oneSidedSquareXCoord 1 0 (Or.inl rfl)
    (fun ⟨r, n⟩ ↦ by simp [oneSidedRowFlipIso]) ℓ w
  simpa [oneSidedRowFlipIso] using hIso

/-- Automorphism of `twoSidedSquareLadder` combining optional row flip and signed horizontal
translation `z ↦ s * z + z0` (`s = ±1`). -/
def twoSidedShiftFlipIso (r : Fin 2) (z0 s : ℤ) (hs : s = 1 ∨ s = -1) :
    twoSidedSquareLadder ≃g twoSidedSquareLadder where
  toFun v := (if r = 0 then v.1 else flipRow v.1, s * v.2 + z0)
  invFun v := (if r = 0 then v.1 else flipRow v.1, s * (v.2 - z0))
  left_inv v := by
    rcases v with ⟨t, z⟩; rcases hs with rfl | rfl <;> fin_cases r <;> simp
  right_inv v := by
    rcases v with ⟨t, z⟩; rcases hs with rfl | rfl <;> fin_cases r <;> simp
  map_rel_iff' {a b} := by
    rcases a with ⟨r1, z1⟩; rcases b with ⟨r2, z2⟩
    simp only [Equiv.coe_fn_mk, twoSidedSquareLadder_adj]
    rcases hs with rfl | rfl <;> fin_cases r <;> fin_cases r1 <;> fin_cases r2 <;>
      simp <;> omega

/-- Full vertex-transitivity of `L_∞`: starting at any vertex `v : Fin 2 × ℤ` yields the exact same
joint length-width trapping distribution as starting at `(0, 0)` for every bias `C`. -/
theorem trappedProbLW_twoSidedSquare_vertex_symm (C : ℝ) (v : Fin 2 × ℤ) (ℓ w : ℕ) :
    trappedProbLW twoSidedSquareLadder C ∅ v twoSidedSquareXCoord ℓ w =
      trappedProbLW twoSidedSquareLadder C ∅ (0, 0) twoSidedSquareXCoord ℓ w := by
  rcases v with ⟨r, z0⟩
  have hIso := trappedProbLW_map_iso twoSidedSquareLadder twoSidedSquareLadder
    (twoSidedShiftFlipIso r z0 1 (Or.inl rfl)) C ∅ (0, 0) twoSidedSquareXCoord
    twoSidedSquareXCoord 1 z0 (Or.inl rfl)
    (fun ⟨t, z⟩ ↦ by simp [twoSidedShiftFlipIso]) ℓ w
  have hv : twoSidedShiftFlipIso r z0 1 (Or.inl rfl) (0, 0) = (r, z0) := by
    fin_cases r <;> simp [twoSidedShiftFlipIso]
  simpa [hv] using hIso

end Papers.arxiv_2207_00539
