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


public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2207_00539.Graphs

/-!
# Growing Self-Avoiding Walks and Trapping Distributions

General framework for growing self-avoiding walks (GSAWs), nearest-neighbor self-attraction
weighting, trapped walks, and length and joint length-width trapping probability distributions
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_00539.IsTrapped`: predicate for a terminating (trapped) GSAW avoiding an
  initial barrier `B`.
* `Papers.arxiv_2207_00539.availableNeighbors`, `Papers.arxiv_2207_00539.neighborEnergy`,
  `Papers.arxiv_2207_00539.stepProb`, `Papers.arxiv_2207_00539.walkProb`:
  nearest-neighbor self-attraction step and walk transition probabilities (`C = 1` unbiased).
* `Papers.arxiv_2207_00539.pathsOfLength`, `Papers.arxiv_2207_00539.trappedWalksOfLength`,
  `Papers.arxiv_2207_00539.trappedProb`, `Papers.arxiv_2207_00539.trappedProbLW`:
  finite enumeration of trapped GSAWs, probability conservation, and summability.

## Source correspondence

Corresponds to Sections 2.1 and 2.4.1 of Klotz and Sullivan (`arXiv:2207.00539v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00539

open scoped BigOperators

/-! ### 4. Trapped Predicate and GSAW Transition Probabilities -/

section Trapped

variable {V : Type*} (G : SimpleGraph V)

/-- A walk `p` is trapped (a terminating GSAW) in `G` with initial barrier `B` if it is a simple
path avoiding `B` whose terminal vertex `v` has all neighbors in `B` or already on `p`. -/
def IsTrapped (B : Finset V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ (∀ x ∈ p.support, x ∉ B) ∧ ∀ w, G.Adj v w → w ∈ B ∨ w ∈ p.support

theorem isTrapped_iff {B : Finset V} {u v : V} {p : G.Walk u v} :
    IsTrapped G B p ↔
      p.IsPath ∧ (∀ x ∈ p.support, x ∉ B) ∧ ∀ w, G.Adj v w → w ∈ B ∨ w ∈ p.support := by rfl

lemma isTrapped_cons_iff [DecidableEq V] {B : Finset V} {u w v : V} (h : G.Adj u w)
    (q : G.Walk w v) :
    IsTrapped G B (.cons h q) ↔ u ∉ B ∧ IsTrapped G (insert u B) q := by
  unfold IsTrapped
  simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons, List.mem_cons,
    Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨hq, huQ⟩, hAv, hTr⟩
    refine ⟨hAv u (Or.inl rfl), hq, fun x hx ↦ ⟨fun he ↦ huQ (he ▸ hx), hAv x (Or.inr hx)⟩,
      fun y hy ↦ ?_⟩
    rcases hTr y hy with hB | rfl | hq'
    · exact Or.inl (Or.inr hB)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hq'
  · rintro ⟨huB, hq, hAvQ, hTrQ⟩
    refine ⟨⟨hq, fun hu ↦ (hAvQ u hu).1 rfl⟩,
      fun x hx ↦ hx.elim (fun h ↦ h ▸ huB) fun hx' ↦ (hAvQ x hx').2, fun y hy ↦ ?_⟩
    rcases hTrQ y hy with (rfl | hB) | hq'
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hB
    · exact Or.inr (Or.inr hq')

lemma support_cons_dropLast {a b c : V} (h : G.Adj a b) (p : G.Walk b c) :
    (SimpleGraph.Walk.cons h p).support.dropLast = a :: p.support.dropLast := by
  simp only [SimpleGraph.Walk.support_cons]
  have hne := SimpleGraph.Walk.support_ne_nil p
  cases hp : p.support with
  | nil => exact (hne hp).elim
  | cons _ _ => simp

lemma isTrapped_append_iff [DecidableEq V] {B : Finset V} {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) :
    IsTrapped G B (p.append q) ↔
      p.IsPath ∧ (∀ x ∈ p.support.dropLast, x ∉ B) ∧
        IsTrapped G (B ∪ p.support.dropLast.toFinset) q := by
  induction p generalizing B with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have hdrop := support_cons_dropLast G h p
    have hset : insert a B ∪ p.support.dropLast.toFinset =
        B ∪ (SimpleGraph.Walk.cons h p).support.dropLast.toFinset := by
      rw [hdrop]; ext z; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rw [SimpleGraph.Walk.cons_append, isTrapped_cons_iff, ih (B := insert a B), hset, hdrop,
      SimpleGraph.Walk.cons_isPath_iff]
    constructor
    · rintro ⟨haB, hpPath, hpDrop, hqTrap⟩
      have haNotP : a ∉ p.support := fun haP ↦ by
        by_cases haC : a = c
        · subst haC; exact hqTrap.2.1 a q.start_mem_support (by simp)
        · have hl := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil p)
          rw [SimpleGraph.Walk.getLast_support p] at hl
          have haApp : a ∈ p.support.dropLast ++ [c] := hl.symm ▸ haP
          simp only [List.mem_append, List.mem_singleton] at haApp
          exact hpDrop a (haApp.resolve_right haC) (Finset.mem_insert_self a B)
      refine ⟨⟨hpPath, haNotP⟩, fun x hx ↦ ?_, hqTrap⟩
      exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ haB)
        fun hx' hB ↦ hpDrop x hx' (Finset.mem_insert_of_mem hB)
    · rintro ⟨⟨hpPath, haNotP⟩, hDropB, hqTrap⟩
      refine ⟨hDropB a List.mem_cons_self, hpPath, fun x hx hIns ↦ ?_, hqTrap⟩
      exact (Finset.mem_insert.mp hIns).elim (fun h ↦ haNotP (h ▸ List.mem_of_mem_dropLast hx))
        (hDropB x (List.mem_cons_of_mem a hx))

lemma support_subset_of_sep {R : Set V} {B : Finset V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ R) (hAvoid : ∀ x ∈ p.support, x ∉ B)
    (hSep : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w ∈ B) :
    ∀ x ∈ p.support, x ∈ R := by
  induction p with
  | nil =>
    intro x hx; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | cons h q ih =>
    rename_i a b c
    have hbR : b ∈ R := (hSep a hu b h).resolve_right (hAvoid b (by simp))
    intro x hx; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ h ▸ hu) (ih hbR (fun z hz ↦ hAvoid z (by simp [hz])) x)

private lemma cons_sigma_inj {v₀ w : V} (h : G.Adj v₀ w) :
    Function.Injective
      (fun y : Σ v : V, G.Walk w v ↦ (⟨y.1, .cons h y.2⟩ : Σ v : V, G.Walk v₀ v)) := by
  rintro ⟨v₁, q₁⟩ ⟨v₂, q₂⟩ hEq
  obtain ⟨rfl, hW⟩ := Sigma.mk.inj_iff.mp hEq
  cases eq_of_heq hW; rfl

private lemma cons_sigma_disjoint {v₀ w₁ w₂ : V} [DecidableEq (Σ v : V, G.Walk v₀ v)]
    (h₁ : G.Adj v₀ w₁) (h₂ : G.Adj v₀ w₂) (hne : w₁ ≠ w₂)
    (s₁ : Finset (Σ v : V, G.Walk w₁ v)) (s₂ : Finset (Σ v : V, G.Walk w₂ v)) :
    Disjoint (s₁.image (fun y ↦ (⟨y.1, .cons h₁ y.2⟩ : Σ v : V, G.Walk v₀ v)))
      (s₂.image (fun y ↦ (⟨y.1, .cons h₂ y.2⟩ : Σ v : V, G.Walk v₀ v))) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  simp only [Finset.mem_image] at hx₁ hx₂
  rcases hx₁ with ⟨⟨_, _⟩, _, rfl⟩; rcases hx₂ with ⟨⟨_, _⟩, _, hEq⟩
  obtain ⟨rfl, hW⟩ := Sigma.mk.inj_iff.mp hEq
  cases eq_of_heq hW; exact hne rfl

end Trapped

section GSAW

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

/-- The finset of neighbors of `u` in `G` not belonging to the barrier `B`. -/
def availableNeighbors (B : Finset V) (u : V) : Finset V := G.neighborFinset u \ B

theorem availableNeighbors_def (B : Finset V) (u : V) :
    availableNeighbors G B u = G.neighborFinset u \ B := by rfl

@[simp] lemma mem_availableNeighbors {B : Finset V} {u w : V} :
    w ∈ availableNeighbors G B u ↔ G.Adj u w ∧ w ∉ B := by simp [availableNeighbors]

/-- The nearest-neighbor self-attraction Boltzmann weight `C ^ |N(w) ∩ B|` of a candidate step `w`
against previously occupied vertices `B`. -/
def neighborEnergy (C : ℝ) (B : Finset V) (w : V) : ℝ := C ^ (G.neighborFinset w ∩ B).card

theorem neighborEnergy_def (C : ℝ) (B : Finset V) (w : V) :
    neighborEnergy G C B w = C ^ (G.neighborFinset w ∩ B).card := by rfl

lemma neighborEnergy_pos {C : ℝ} (hC : 0 < C) (B : Finset V) (w : V) :
    0 < neighborEnergy G C B w := pow_pos hC _

@[simp] lemma neighborEnergy_one (B : Finset V) (w : V) : neighborEnergy G 1 B w = 1 := by
  simp [neighborEnergy]

@[simp] lemma neighborEnergy_empty (C : ℝ) (w : V) : neighborEnergy G C ∅ w = 1 := by
  simp [neighborEnergy]

/-- The one-step transition probability from `u` to `w` in `G` given previously occupied barrier `B`
and nearest-neighbor self-attraction parameter `C`. -/
noncomputable def stepProb (C : ℝ) (B : Finset V) (u w : V) : ℝ :=
  if w ∈ availableNeighbors G B u then
    neighborEnergy G C B w / ∑ x ∈ availableNeighbors G B u, neighborEnergy G C B x
  else 0

theorem stepProb_def (C : ℝ) (B : Finset V) (u w : V) :
    stepProb G C B u w =
      if w ∈ availableNeighbors G B u then
        neighborEnergy G C B w / ∑ x ∈ availableNeighbors G B u, neighborEnergy G C B x
      else 0 := by rfl

lemma stepProb_nonneg {C : ℝ} (hC : 0 < C) (B : Finset V) (u w : V) :
    0 ≤ stepProb G C B u w := by
  unfold stepProb; split_ifs
  · exact div_nonneg (le_of_lt (neighborEnergy_pos G hC B w))
      (Finset.sum_nonneg fun x _ ↦ le_of_lt (neighborEnergy_pos G hC B x))
  · exact le_rfl

lemma sum_stepProb_eq_one {C : ℝ} (hC : 0 < C) {B : Finset V} {u : V}
    (hAvail : (availableNeighbors G B u).Nonempty) :
    ∑ w ∈ availableNeighbors G B u, stepProb G C B u w = 1 := by
  have hDenPos : 0 < ∑ x ∈ availableNeighbors G B u, neighborEnergy G C B x :=
    Finset.sum_pos (fun x _ ↦ neighborEnergy_pos G hC B x) hAvail
  have hStep : ∑ w ∈ availableNeighbors G B u, stepProb G C B u w =
      ∑ w ∈ availableNeighbors G B u,
        neighborEnergy G C B w * (∑ x ∈ availableNeighbors G B u, neighborEnergy G C B x)⁻¹ :=
    Finset.sum_congr rfl fun w hw ↦ by simp [stepProb, hw, div_eq_mul_inv]
  rw [hStep, ← Finset.sum_mul, mul_inv_cancel₀ hDenPos.ne']

lemma stepProb_unbiased (B : Finset V) (u w : V) :
    stepProb G 1 B u w =
      if w ∈ availableNeighbors G B u then (1 : ℝ) / (availableNeighbors G B u).card else 0 := by
  unfold stepProb; split_ifs
  · simp [neighborEnergy_one]
  · rfl

lemma stepProb_singleton {C : ℝ} (hC : 0 < C) (B : Finset V) (u a : V)
    (hAvail : availableNeighbors G B u = {a}) : stepProb G C B u a = 1 := by
  have hsum := sum_stepProb_eq_one G hC (B := B) (u := u)
    (by rw [hAvail]; exact Finset.singleton_nonempty a)
  rwa [hAvail, Finset.sum_singleton] at hsum

lemma stepProb_pair (C : ℝ) (B : Finset V) (u a b : V) (hab : a ≠ b)
    (hAvail : availableNeighbors G B u = {a, b}) :
    stepProb G C B u a =
      neighborEnergy G C B a / (neighborEnergy G C B a + neighborEnergy G C B b) ∧
    stepProb G C B u b =
      neighborEnergy G C B b / (neighborEnergy G C B a + neighborEnergy G C B b) := by
  have ha : a ∈ availableNeighbors G B u := by rw [hAvail]; simp
  have hb : b ∈ availableNeighbors G B u := by rw [hAvail]; simp
  have hsum : ∑ x ∈ availableNeighbors G B u, neighborEnergy G C B x =
      neighborEnergy G C B a + neighborEnergy G C B b := by rw [hAvail, Finset.sum_pair hab]
  exact ⟨by rw [stepProb, ite_eq_left_iff.mpr (fun h ↦ (h ha).elim), hsum],
    by rw [stepProb, ite_eq_left_iff.mpr (fun h ↦ (h hb).elim), hsum]⟩

/-- The probability of realizing a walk `p` as the initial segment of a GSAW on `G` with bias `C`
and initial barrier `B`. -/
noncomputable def walkProb (C : ℝ) : Finset V → ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, _, .nil => 1
  | B, u, _, .cons (v := w) _ q => stepProb G C B u w * walkProb C (insert u B) q

@[simp] lemma walkProb_nil (C : ℝ) (B : Finset V) (u : V) :
    walkProb G C B (.nil : G.Walk u u) = 1 := by rfl
@[simp] lemma walkProb_cons (C : ℝ) (B : Finset V) {u w v : V} (h : G.Adj u w) (q : G.Walk w v) :
    walkProb G C B (.cons h q) = stepProb G C B u w * walkProb G C (insert u B) q := by rfl

lemma walkProb_nonneg {C : ℝ} (hC : 0 < C) (B : Finset V) {u v : V} (p : G.Walk u v) :
    0 ≤ walkProb G C B p := by
  induction p generalizing B with
  | nil => exact zero_le_one
  | cons _ _ ih => exact mul_nonneg (stepProb_nonneg G hC B _ _) (ih _)

lemma walkProb_append (C : ℝ) (B : Finset V) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkProb G C B (p.append q) =
      walkProb G C B p * walkProb G C (B ∪ p.support.dropLast.toFinset) q := by
  induction p generalizing B with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have hset : insert a B ∪ p.support.dropLast.toFinset =
        B ∪ (SimpleGraph.Walk.cons h p).support.dropLast.toFinset := by
      rw [support_cons_dropLast G h p]; ext z
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    simp only [SimpleGraph.Walk.cons_append, walkProb_cons, ih (insert a B), hset, mul_assoc]

lemma isTrapped_nil_iff {B : Finset V} {u : V} :
    IsTrapped G B (.nil : G.Walk u u) ↔ u ∉ B ∧ availableNeighbors G B u = ∅ := by
  unfold IsTrapped
  simp only [SimpleGraph.Walk.IsPath.nil, true_and, SimpleGraph.Walk.support_nil,
    List.mem_singleton, forall_eq, Finset.eq_empty_iff_forall_notMem, mem_availableNeighbors,
    not_and, not_not]
  exact ⟨fun ⟨hu, hall⟩ ↦ ⟨hu, fun w hw ↦ (hall w hw).resolve_right fun h ↦ hw.ne h.symm⟩,
    fun ⟨hu, hall⟩ ↦ ⟨hu, fun w hw ↦ Or.inl (hall w hw)⟩⟩

/-- Decidability of `IsTrapped` in a locally finite graph. -/
instance instDecidableIsTrapped (B : Finset V) {u v : V} (p : G.Walk u v) :
    Decidable (IsTrapped G B p) :=
  decidable_of_iff
    (p.support.Nodup ∧ (∀ x ∈ p.support, x ∉ B) ∧
      ∀ w ∈ G.neighborFinset v, w ∈ B ∨ w ∈ p.support)
    (by rw [isTrapped_iff]; simp [SimpleGraph.Walk.isPath_def])

/-! ### 5. Finite Enumeration and Trapping Distributions -/

/-- The finset of all simple paths of length `ℓ` starting at `v₀` in `G` avoiding the barrier `B`,
represented as dependent pairs `⟨v, p⟩` of endpoint and walk. -/
noncomputable def pathsOfLength (B : Finset V) (v₀ : V) : ℕ → Finset (Σ v : V, G.Walk v₀ v)
  | 0 => if v₀ ∉ B then {⟨v₀, .nil⟩} else ∅
  | ℓ + 1 =>
    if v₀ ∉ B then
      (availableNeighbors G B v₀).attach.biUnion fun ⟨w, hw⟩ ↦
        (pathsOfLength (insert v₀ B) w ℓ).image
          (fun x ↦ ⟨x.1, .cons ((mem_availableNeighbors G).mp hw).1 x.2⟩)
    else ∅

lemma mem_pathsOfLength_iff {B : Finset V} {v₀ : V} {ℓ : ℕ} {x : Σ v : V, G.Walk v₀ v} :
    x ∈ pathsOfLength G B v₀ ℓ ↔
      x.2.length = ℓ ∧ x.2.IsPath ∧ ∀ z ∈ x.2.support, z ∉ B := by
  classical
  induction ℓ generalizing B v₀ with
  | zero =>
    rcases x with ⟨v, p⟩
    by_cases hv₀ : v₀ ∉ B
    · simp only [pathsOfLength, hv₀, not_false_eq_true, ↓reduceIte, Finset.mem_singleton,
        Sigma.mk.inj_iff]
      cases p with
      | nil => simp [hv₀]
      | cons h q =>
        simp only [SimpleGraph.Walk.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          false_and, iff_false]
        rintro ⟨rfl, hEq⟩; cases eq_of_heq hEq
    · simp only [pathsOfLength, hv₀, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
      intro _ _ hAv; exact hv₀ (hAv v₀ p.start_mem_support)
  | succ ℓ ih =>
    rcases x with ⟨v, p⟩
    by_cases hv₀ : v₀ ∉ B
    · simp only [pathsOfLength, hv₀, not_false_eq_true, ↓reduceIte, Finset.mem_biUnion,
        Finset.mem_attach, true_and, Finset.mem_image, Subtype.exists, Sigma.exists]
      constructor
      · rintro ⟨w, hw, v', q, hqMem, hEq⟩
        obtain ⟨rfl, hqEq⟩ := Sigma.mk.inj_iff.mp hEq
        have hqEq' : SimpleGraph.Walk.cons ((mem_availableNeighbors G).mp hw).1 q = p :=
          eq_of_heq hqEq
        subst hqEq'
        obtain ⟨hLen, hPath, hAv⟩ := (ih (B := insert v₀ B) (v₀ := w) (x := ⟨v', q⟩)).mp hqMem
        refine ⟨by simp [hLen],
          (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
            ⟨hPath, fun h ↦ hAv v₀ h (Finset.mem_insert_self v₀ B)⟩,
          fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ h ▸ hv₀) fun hz' hzB ↦ hAv z hz' (Finset.mem_insert_of_mem hzB)
      · rintro ⟨hLen, hPath, hAv⟩
        cases p with
        | nil => simp at hLen
        | cons h q =>
          rename_i w
          obtain ⟨hqPath, hv₀NotQ⟩ := (SimpleGraph.Walk.cons_isPath_iff h q).mp hPath
          refine ⟨w, (mem_availableNeighbors G).mpr ⟨h, hAv w (by simp)⟩, v, q,
            (ih (B := insert v₀ B) (v₀ := w) (x := ⟨v, q⟩)).mpr
              ⟨by simpa using hLen, hqPath, fun z hz hIns ↦ ?_⟩, rfl⟩
          exact (Finset.mem_insert.mp hIns).elim (fun h ↦ hv₀NotQ (h ▸ hz)) (hAv z (by simp [hz]))
    · simp only [pathsOfLength, hv₀, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
      intro _ _ hAv; exact hv₀ (hAv v₀ p.start_mem_support)

/-- The finset of trapped GSAWs of length `ℓ` starting at `v₀` in `G` with initial barrier `B`. -/
noncomputable def trappedWalksOfLength (B : Finset V) (v₀ : V) (ℓ : ℕ) :
    Finset (Σ v : V, G.Walk v₀ v) :=
  (pathsOfLength G B v₀ ℓ).filter (fun x ↦ IsTrapped G B x.2)

lemma mem_trappedWalksOfLength_iff {B : Finset V} {v₀ : V} {ℓ : ℕ} {x : Σ v : V, G.Walk v₀ v} :
    x ∈ trappedWalksOfLength G B v₀ ℓ ↔ x.2.length = ℓ ∧ IsTrapped G B x.2 := by
  simp only [trappedWalksOfLength, Finset.mem_filter, mem_pathsOfLength_iff]
  exact ⟨fun ⟨⟨hLen, _, _⟩, hTr⟩ ↦ ⟨hLen, hTr⟩,
    fun ⟨hLen, hTr⟩ ↦ ⟨⟨hLen, hTr.1, hTr.2.1⟩, hTr⟩⟩

/-- The probability that a GSAW starting at `v₀` in `G` with bias `C` and initial barrier `B`
becomes trapped after exactly `ℓ` steps. -/
noncomputable def trappedProb (C : ℝ) (B : Finset V) (v₀ : V) (ℓ : ℕ) : ℝ :=
  ∑ x ∈ trappedWalksOfLength G B v₀ ℓ, walkProb G C B x.2

theorem trappedProb_def (C : ℝ) (B : Finset V) (v₀ : V) (ℓ : ℕ) :
    trappedProb G C B v₀ ℓ = ∑ x ∈ trappedWalksOfLength G B v₀ ℓ, walkProb G C B x.2 := by rfl

/-- The probability that a GSAW starting at `v₀` in `G` with bias `C` and initial barrier `B`
becomes trapped after exactly `ℓ` steps with horizontal width `w` (measured by `xCoord`). -/
noncomputable def trappedProbLW (C : ℝ) (B : Finset V) (v₀ : V) (xCoord : V → ℤ) (ℓ w : ℕ) : ℝ :=
  ∑ x ∈ (trappedWalksOfLength G B v₀ ℓ).filter (fun x ↦ walkWidth G xCoord x.2 = w),
    walkProb G C B x.2

theorem trappedProbLW_def (C : ℝ) (B : Finset V) (v₀ : V) (xCoord : V → ℤ) (ℓ w : ℕ) :
    trappedProbLW G C B v₀ xCoord ℓ w =
      ∑ x ∈ (trappedWalksOfLength G B v₀ ℓ).filter (fun x ↦ walkWidth G xCoord x.2 = w),
        walkProb G C B x.2 := by rfl

lemma trappedProb_nonneg {C : ℝ} (hC : 0 < C) (B : Finset V) (v₀ : V) (ℓ : ℕ) :
    0 ≤ trappedProb G C B v₀ ℓ := Finset.sum_nonneg fun x _ ↦ walkProb_nonneg G hC B x.2

lemma trappedProbLW_nonneg {C : ℝ} (hC : 0 < C) (B : Finset V) (v₀ : V)
    (xCoord : V → ℤ) (ℓ w : ℕ) :
    0 ≤ trappedProbLW G C B v₀ xCoord ℓ w :=
  Finset.sum_nonneg fun x _ ↦ walkProb_nonneg G hC B x.2

lemma trappedProbLW_eq_zero_of_lt {C : ℝ} {B : Finset V} {v₀ : V} {xCoord : V → ℤ}
    (hLip : ∀ a b, G.Adj a b → Int.natAbs (xCoord a - xCoord b) ≤ 1)
    {ℓ w : ℕ} (hlt : ℓ < w) :
    trappedProbLW G C B v₀ xCoord ℓ w = 0 := by
  unfold trappedProbLW; apply Finset.sum_eq_zero; intro x hx
  simp only [Finset.mem_filter, mem_trappedWalksOfLength_iff] at hx
  have := walkWidth_le_length G hLip x.2; omega

lemma sum_trappedProbLW_eq_trappedProb (C : ℝ) (B : Finset V) (v₀ : V) {xCoord : V → ℤ}
    (hLip : ∀ a b, G.Adj a b → Int.natAbs (xCoord a - xCoord b) ≤ 1) (ℓ : ℕ) :
    ∑ w ∈ Finset.range (ℓ + 1), trappedProbLW G C B v₀ xCoord ℓ w =
      trappedProb G C B v₀ ℓ := by
  unfold trappedProbLW trappedProb
  exact Finset.sum_fiberwise_of_maps_to (s := trappedWalksOfLength G B v₀ ℓ)
    (t := Finset.range (ℓ + 1)) (g := fun x ↦ walkWidth G xCoord x.2)
    (f := fun x ↦ walkProb G C B x.2) fun x hx ↦ by
      simp only [Finset.mem_range, mem_trappedWalksOfLength_iff] at hx ⊢
      have := walkWidth_le_length G hLip x.2; omega

private lemma sum_pathsOfLength_succ (C : ℝ) {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B) (n : ℕ) :
    ∑ x ∈ pathsOfLength G B v₀ (n + 1), walkProb G C B x.2 =
      ∑ w ∈ availableNeighbors G B v₀,
        stepProb G C B v₀ w *
          ∑ y ∈ pathsOfLength G (insert v₀ B) w n, walkProb G C (insert v₀ B) y.2 := by
  classical
  have hUnfold : pathsOfLength G B v₀ (n + 1) =
      (availableNeighbors G B v₀).attach.biUnion fun ⟨w, hw⟩ ↦
        (pathsOfLength G (insert v₀ B) w n).image
          (fun x ↦ ⟨x.1, .cons ((mem_availableNeighbors G).mp hw).1 x.2⟩) := by
    simp only [pathsOfLength, hv₀, not_false_eq_true, ↓reduceIte]
  rw [hUnfold, Finset.sum_biUnion fun ⟨_, _⟩ _ ⟨_, _⟩ _ hne ↦
      cons_sigma_disjoint G _ _ (fun h ↦ hne (Subtype.ext h)) _ _,
    ← Finset.sum_attach (s := availableNeighbors G B v₀)]
  refine Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ ?_
  rw [Finset.sum_image (cons_sigma_inj G _).injOn, Finset.mul_sum]; rfl

lemma sum_trappedWalksOfLength_zero {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B)
    (f : (Σ v : V, G.Walk v₀ v) → ℝ) :
    ∑ x ∈ trappedWalksOfLength G B v₀ 0, f x =
      if availableNeighbors G B v₀ = ∅ then f ⟨v₀, .nil⟩ else 0 := by
  unfold trappedWalksOfLength
  rw [show pathsOfLength G B v₀ 0 = {⟨v₀, .nil⟩} by simp [pathsOfLength, hv₀]]
  split_ifs with hEmpty
  · have hSing : ({⟨v₀, .nil⟩} : Finset (Σ v : V, G.Walk v₀ v)).filter
        (fun x ↦ IsTrapped G B x.2) = {⟨v₀, .nil⟩} := by
      ext ⟨_, p⟩; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨And.left, fun hEq ↦ ⟨hEq, ?_⟩⟩
      obtain ⟨rfl, hW⟩ := Sigma.mk.inj_iff.mp hEq
      cases eq_of_heq hW; exact (isTrapped_nil_iff G).mpr ⟨hv₀, hEmpty⟩
    rw [hSing, Finset.sum_singleton]
  · have hFilt : ({⟨v₀, .nil⟩} : Finset (Σ v : V, G.Walk v₀ v)).filter
        (fun x ↦ IsTrapped G B x.2) = ∅ := by
      ext ⟨_, p⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hEq hTrap
      obtain ⟨rfl, hW⟩ := Sigma.mk.inj_iff.mp hEq
      cases eq_of_heq hW; exact hEmpty ((isTrapped_nil_iff G).mp hTrap).2
    rw [hFilt, Finset.sum_empty]

lemma trappedProb_zero_eq (C : ℝ) {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B) :
    trappedProb G C B v₀ 0 = if availableNeighbors G B v₀ = ∅ then 1 else 0 :=
  sum_trappedWalksOfLength_zero G hv₀ fun x ↦ walkProb G C B x.2

lemma trappedProbLW_zero_eq (C : ℝ) {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B)
    (xCoord : V → ℤ) (w : ℕ) :
    trappedProbLW G C B v₀ xCoord 0 w =
      if w = 0 ∧ availableNeighbors G B v₀ = ∅ then 1 else 0 := by
  unfold trappedProbLW; rw [Finset.sum_filter, sum_trappedWalksOfLength_zero G hv₀]
  by_cases hE : availableNeighbors G B v₀ = ∅ <;> by_cases hw : w = 0 <;> simp [hE, hw, eq_comm]

lemma sum_trappedWalksOfLength_succ {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B) (ℓ : ℕ)
    (f : (Σ v : V, G.Walk v₀ v) → ℝ) :
    ∑ x ∈ trappedWalksOfLength G B v₀ (ℓ + 1), f x =
      ∑ w ∈ (availableNeighbors G B v₀).attach,
        ∑ y ∈ trappedWalksOfLength G (insert v₀ B) w.1 ℓ,
          f ⟨y.1, .cons ((mem_availableNeighbors G).mp w.2).1 y.2⟩ := by
  classical
  have hFilter : trappedWalksOfLength G B v₀ (ℓ + 1) =
      (availableNeighbors G B v₀).attach.biUnion fun ⟨w, hw⟩ ↦
        (trappedWalksOfLength G (insert v₀ B) w ℓ).image
          (fun y ↦ ⟨y.1, .cons ((mem_availableNeighbors G).mp hw).1 y.2⟩) := by
    ext ⟨v, p⟩
    simp only [mem_trappedWalksOfLength_iff, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image, Subtype.exists, Sigma.exists]
    constructor
    · rintro ⟨hLen, hTrap⟩
      cases p with
      | nil => simp at hLen
      | cons h q =>
        rename_i w
        have hqTrap : IsTrapped G (insert v₀ B) q := ((isTrapped_cons_iff G h q).mp hTrap).2
        exact ⟨w, (mem_availableNeighbors G).mpr ⟨h, hTrap.2.1 w (by simp)⟩, v, q,
          ⟨by simpa using hLen, hqTrap⟩, rfl⟩
    · rintro ⟨w, hw, _, q, ⟨hLen, hqTrap⟩, hEq⟩
      obtain ⟨rfl, hW⟩ := Sigma.mk.inj_iff.mp hEq
      have hW' : SimpleGraph.Walk.cons ((mem_availableNeighbors G).mp hw).1 q = p := eq_of_heq hW
      subst hW'
      exact ⟨by simp [hLen], (isTrapped_cons_iff G _ q).mpr ⟨hv₀, hqTrap⟩⟩
  rw [hFilter, Finset.sum_biUnion fun ⟨_, _⟩ _ ⟨_, _⟩ _ hne ↦
      cons_sigma_disjoint G _ _ (fun h ↦ hne (Subtype.ext h)) _ _]
  exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ Finset.sum_image (cons_sigma_inj G _).injOn

lemma trappedProb_succ_eq (C : ℝ) {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B) (ℓ : ℕ) :
    trappedProb G C B v₀ (ℓ + 1) =
      ∑ w ∈ availableNeighbors G B v₀,
        stepProb G C B v₀ w * trappedProb G C (insert v₀ B) w ℓ := by
  unfold trappedProb
  rw [sum_trappedWalksOfLength_succ G hv₀ ℓ, ← Finset.sum_attach (s := availableNeighbors G B v₀)]
  exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by rw [Finset.mul_sum]; rfl

/-- Probability mass conservation: at every horizon `n`, the sum of probabilities of surviving
paths of length `n` plus the sum of trapping probabilities of length `< n` equals `1`. -/
lemma sum_pathsOfLength_add_sum_trappedProb_eq_one {C : ℝ} (hC : 0 < C)
    {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B) (n : ℕ) :
    (∑ x ∈ pathsOfLength G B v₀ n, walkProb G C B x.2) +
      ∑ ℓ ∈ Finset.range n, trappedProb G C B v₀ ℓ = 1 := by
  induction n generalizing B v₀ with
  | zero => simp [pathsOfLength, hv₀]
  | succ n ih =>
    rw [Finset.sum_range_succ', trappedProb_zero_eq G C hv₀, sum_pathsOfLength_succ G C hv₀ n]
    simp_rw [trappedProb_succ_eq G C hv₀]
    by_cases hAvail : (availableNeighbors G B v₀).Nonempty
    · simp only [hAvail.ne_empty, ↓reduceIte, add_zero]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      calc ∑ w ∈ availableNeighbors G B v₀,
            (stepProb G C B v₀ w *
              ∑ y ∈ pathsOfLength G (insert v₀ B) w n, walkProb G C (insert v₀ B) y.2 +
              ∑ ℓ ∈ Finset.range n, stepProb G C B v₀ w * trappedProb G C (insert v₀ B) w ℓ)
          = ∑ w ∈ availableNeighbors G B v₀, stepProb G C B v₀ w := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            have hwA := (mem_availableNeighbors G).mp hw
            rw [← Finset.mul_sum, ← mul_add, ih (by simp [hwA.1.ne.symm, hwA.2]), mul_one]
        _ = 1 := sum_stepProb_eq_one G hC hAvail
    · simp [Finset.not_nonempty_iff_eq_empty.mp hAvail]

lemma sum_trappedProb_le_one {C : ℝ} (hC : 0 < C) {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B) (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, trappedProb G C B v₀ ℓ ≤ 1 := by
  have := sum_pathsOfLength_add_sum_trappedProb_eq_one G hC hv₀ n
  have := Finset.sum_nonneg (s := pathsOfLength G B v₀ n) fun x _ ↦ walkProb_nonneg G hC B x.2
  linarith

lemma summable_trappedProb {C : ℝ} (hC : 0 < C) {B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ B) :
    Summable (trappedProb G C B v₀) :=
  summable_of_sum_range_le (c := 1) (trappedProb_nonneg G hC B v₀) (sum_trappedProb_le_one G hC hv₀)

end GSAW

end Papers.arxiv_2207_00539
