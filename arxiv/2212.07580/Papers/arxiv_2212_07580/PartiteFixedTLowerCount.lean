module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2212_07580.LinMapCounting
public import Papers.arxiv_2212_07580.PartiteFixedTLowerSetup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Papers.arxiv_2212_07580.BehrendLemma

/-!
# Partition and Isolated-Candidate Counting for Fixed Matching Size

Combinatorial partition bounds, span dimension estimates, and linear-functional counting lemmas
for candidate and isolated-candidate permutation tuples from Cosmin Pohoata, Lisa Sauermann, and
Dmitrii Zakharov, *Sharp bounds for rainbow matchings in hypergraphs*
(`main.tex`).

## Main declarations

- `Papers.arxiv_2212_07580.factorial_pow_le_pow`,
  `Papers.arxiv_2212_07580.componentPartition`,
  `Papers.arxiv_2212_07580.card_tuples_of_componentPartition_le`,
  `Papers.arxiv_2212_07580.card_tuples_of_finrank_eq_le`: factorial power inequality and
  sharing-tuple bounds by connected-component partitions.
- `Papers.arxiv_2212_07580.finrank_span_pair_bounds`: dimension bounds `t + 1 ≤ d ≤ 2 * t - 1`
  for distinct permutation tuples.
- `Papers.arxiv_2212_07580.IsCandidate`,
  `Papers.arxiv_2212_07580.IsIsolatedCandidate`,
  `Papers.arxiv_2212_07580.candidate_iff_exists_behrend`,
  `Papers.arxiv_2212_07580.card_filter_candidate_eq`,
  `Papers.arxiv_2212_07580.card_filter_candidate_pair_le`,
  `Papers.arxiv_2212_07580.card_filter_isolated_ge`: Behrend characterization and probability
  bounds for candidate and isolated-candidate tuples.

## Source correspondence (`main.tex`)

- `\label{claim-factorials}`: `Papers.arxiv_2212_07580.factorial_pow_le_pow`.
- `\label{claim-number-z-prime-given-components}`:
  `Papers.arxiv_2212_07580.card_tuples_of_componentPartition_le`.
- `\label{claim-bound-possibilities-z-prime}`:
  `Papers.arxiv_2212_07580.card_tuples_of_finrank_eq_le`.
- `\label{claim-values-of-d}`: `Papers.arxiv_2212_07580.finrank_span_pair_bounds`.
- `\label{claim-candidate-characterization}`:
  `Papers.arxiv_2212_07580.candidate_iff_exists_behrend`.
- `\label{claim-probability-single-candidate}`:
  `Papers.arxiv_2212_07580.card_filter_candidate_eq`.
- `\label{claim-prob-two-tuples-candidates}`:
  `Papers.arxiv_2212_07580.card_filter_candidate_pair_le`.
- `\label{lemma-probability-isolated-candidate}`:
  `Papers.arxiv_2212_07580.card_filter_isolated_ge`.
-/

public section

namespace Papers.arxiv_2212_07580

open Finset
open scoped BigOperators Nat Papers.arxiv_2212_07580

/-! ### Factorial inequality, component partitions, and sharing-tuple bounds -/

section PartitionCounting

/-- For every integer `1 ≤ a`, `(a)! ≤ a ^ (a - 1)`. -/
lemma factorial_le_pow_pred {a : ℕ} (ha : 1 ≤ a) : (a)! ≤ a ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc (n + 1)! = (n + 1) * (n)! := Nat.factorial_succ n
        _ ≤ (n + 1) * (n + 1) ^ (n - 1) :=
            Nat.mul_le_mul_left _ ((ih hn).trans (Nat.pow_le_pow_left (Nat.le_succ n) _))
        _ = (n + 1) ^ ((n + 1) - 1) := by rw [← pow_succ']; congr 1; omega

/-- **Factorial power inequality**: for integers `1 ≤ a ≤ b`,
`(a)! ^ (b - 1) ≤ (b)! ^ (a - 1)`. -/
theorem factorial_pow_le_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a)! ^ (b - 1) ≤ (b)! ^ (a - 1) := by
  induction b with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have han : a ≤ n := Nat.lt_succ_iff.mp hlt
      have hfac : (a)! ≤ (n + 1) ^ (a - 1) :=
        (factorial_le_pow_pred ha).trans (Nat.pow_le_pow_left (Nat.le_succ_of_le han) _)
      have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (le_trans ha han)
      calc (a)! ^ ((n + 1) - 1) = (a)! ^ ((n - 1) + 1) := by rw [Nat.add_sub_cancel, hn1]
        _ = (a)! ^ (n - 1) * (a)! := pow_succ _ _
        _ ≤ (n)! ^ (a - 1) * (n + 1) ^ (a - 1) := Nat.mul_le_mul (ih han) hfac
        _ = ((n + 1)!) ^ (a - 1) := by rw [← mul_pow, mul_comm, Nat.factorial_succ]

private theorem card_finpartition_le (t : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin t))) ≤ t ^ t := by
  classical
  let rep : Finpartition (Finset.univ : Finset (Fin t)) → (Fin t → Fin t) := fun Q x ↦
    (Q.part x).min' (Q.part_nonempty.mpr (Finset.mem_univ x))
  have hinj : Function.Injective rep := fun Q₁ Q₂ hrep ↦ by
    have hmem_iff : ∀ (Q : Finpartition (Finset.univ : Finset (Fin t))) (x y : Fin t),
        y ∈ Q.part x ↔ rep Q y = rep Q x := fun Q x y ↦
      ⟨fun hy ↦ by simp [rep, (Q.part_eq_iff_mem (Q.part_mem.mpr (Finset.mem_univ x))).mpr hy],
       fun hmin ↦ by
        have hmx : rep Q x ∈ Q.part x := Finset.min'_mem _ _
        have hmy : rep Q x ∈ Q.part y := by rw [← hmin]; exact Finset.min'_mem _ _
        rw [Q.eq_of_mem_parts (Q.part_mem.mpr (Finset.mem_univ x))
          (Q.part_mem.mpr (Finset.mem_univ y)) hmx hmy]
        exact Q.mem_part (Finset.mem_univ y)⟩
    have hpart_eq : ∀ x : Fin t, Q₁.part x = Q₂.part x := fun x ↦ by
      ext y; rw [hmem_iff Q₁ x y, hmem_iff Q₂ x y, hrep]
    ext A; refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · obtain ⟨x, hx⟩ := Q₁.nonempty_of_mem_parts hA
      rw [← Q₁.part_eq_of_mem hA hx, hpart_eq x]; exact Q₂.part_mem.mpr (Finset.mem_univ x)
    · obtain ⟨x, hx⟩ := Q₂.nonempty_of_mem_parts hA
      rw [← Q₂.part_eq_of_mem hA hx, ← hpart_eq x]
      exact Q₁.part_mem.mpr (Finset.mem_univ x)
  exact (Fintype.card_le_of_injective rep hinj).trans (by simp)

/-- The component partition of `Fin t` induced by
`auxiliaryBipartiteGraph P (permTupleVec P π) (permTupleVec P π')`: two indices `i, j : Fin t`
lie in the same part iff `Sum.inl i` and `Sum.inl j` lie in the same connected component. -/
noncomputable def componentPartition {r t : ℕ} (P : ℕ)
    (π π' : Fin (r - 1) → Equiv.Perm (Fin t)) :
    Finpartition (Finset.univ : Finset (Fin t)) := by
  classical
  exact Finpartition.ofSetoid
    { r := fun i j ↦
        (auxiliaryBipartiteGraph P (permTupleVec P π) (permTupleVec P π')).Reachable
          (Sum.inl i) (Sum.inl j)
      iseqv := ⟨fun _ ↦ SimpleGraph.Reachable.refl _, fun h ↦ h.symm,
        fun h₁ h₂ ↦ h₁.trans h₂⟩ }

private lemma mem_componentPartition_part_iff {r t : ℕ} (P : ℕ)
    (π π' : Fin (r - 1) → Equiv.Perm (Fin t)) (i j : Fin t) :
    j ∈ (componentPartition P π π').part i ↔
      (auxiliaryBipartiteGraph P (permTupleVec P π) (permTupleVec P π')).Reachable
        (Sum.inl i) (Sum.inl j) := by
  classical
  unfold componentPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

private lemma adj_inl_inr_self {r t : ℕ} (hr : 1 ≤ r) (P : ℕ)
    (π π' : Fin (r - 1) → Equiv.Perm (Fin t)) (i : Fin t) :
    (auxiliaryBipartiteGraph P (permTupleVec P π) (permTupleVec P π')).Adj
      (Sum.inl i) (Sum.inr i) :=
  (auxiliaryBipartiteGraph_adj_inl_inr P _ _ i i).mpr
    ⟨partVertexEquiv r t (⟨0, hr⟩, i), by simp, by simp⟩

private lemma card_parts_componentPartition_eq {r t : ℕ} (hr : 1 ≤ r) (P : ℕ)
    (π π' : Fin (r - 1) → Equiv.Perm (Fin t)) :
    (componentPartition P π π').parts.card = Nat.card (auxiliaryBipartiteGraph P
      (permTupleVec P π) (permTupleVec P π')).ConnectedComponent := by
  classical
  let G := auxiliaryBipartiteGraph P (permTupleVec P π) (permTupleVec P π')
  let Pq := componentPartition P π π'
  let f : Pq.parts → G.ConnectedComponent := fun A ↦
    G.connectedComponentMk (Sum.inl (Pq.nonempty_of_mem_parts A.2).choose)
  have hf_bij : Function.Bijective f := ⟨fun A B hAB ↦ by
    let i := (Pq.nonempty_of_mem_parts A.2).choose
    let j := (Pq.nonempty_of_mem_parts B.2).choose
    have hpart_mem : j ∈ Pq.part i :=
      (mem_componentPartition_part_iff P π π' i j).mpr (SimpleGraph.ConnectedComponent.exact hAB)
    exact Subtype.ext (Pq.eq_of_mem_parts A.2 B.2
      ((Pq.part_eq_of_mem A.2 (Pq.nonempty_of_mem_parts A.2).choose_spec).symm ▸ hpart_mem)
      (Pq.nonempty_of_mem_parts B.2).choose_spec),
   fun c ↦ by
    obtain ⟨u, rfl⟩ := Quot.mk_surjective c
    obtain ⟨i, hi⟩ :
        ∃ i : Fin t, G.connectedComponentMk (Sum.inl i) = G.connectedComponentMk u :=
      match u with
      | .inl i => ⟨i, rfl⟩
      | .inr j => ⟨j, SimpleGraph.ConnectedComponent.sound
          (adj_inl_inr_self hr P π π' j).reachable⟩
    have hAmem : Pq.part i ∈ Pq.parts := Pq.part_mem.mpr (Finset.mem_univ i)
    refine ⟨⟨_, hAmem⟩, ?_⟩
    have hj_rel := (mem_componentPartition_part_iff P π π' i _).mp
      (Pq.nonempty_of_mem_parts hAmem).choose_spec
    exact (SimpleGraph.ConnectedComponent.sound hj_rel.symm).trans hi⟩
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← Fintype.card_coe Pq.parts, Nat.card_eq_fintype_card]
  exact Fintype.card_of_bijective hf_bij

private lemma mem_componentPartition_perm_image {r t : ℕ} (hr : 1 ≤ r) (P : ℕ)
    (π π' : Fin (r - 1) → Equiv.Perm (Fin t))
    {A : Finset (Fin t)} (hA : A ∈ (componentPartition P π π').parts)
    (k : Fin (r - 1)) {i : Fin t} (hi : i ∈ A) :
    π' k i ∈ A.image (π k) := by
  classical
  let G := auxiliaryBipartiteGraph P (permTupleVec P π) (permTupleVec P π')
  let j : Fin t := (π k).symm (π' k i)
  have hadj1 : G.Adj (Sum.inl j) (Sum.inr i) :=
    (auxiliaryBipartiteGraph_adj_inl_inr P _ _ j i).mpr
      ⟨partVertexEquiv r t (⟨k.val + 1, by omega⟩, π' k i), by simp [j], by simp⟩
  have hadj2 : G.Adj (Sum.inr i) (Sum.inl i) := (adj_inl_inr_self hr P π π' i).symm
  have hj_part : j ∈ (componentPartition P π π').part i :=
    (mem_componentPartition_part_iff P π π' i j).mpr
      (hadj2.reachable.symm.trans hadj1.reachable.symm)
  rw [Finpartition.part_eq_of_mem _ hA hi] at hj_part
  exact Finset.mem_image.mpr ⟨j, hj_part, (π k).apply_symm_apply (π' k i)⟩

private lemma singleton_mem_componentPartition_of_vec_eq {r t P : ℕ} (hp : Nat.Prime P)
    {π π' : Fin (r - 1) → Equiv.Perm (Fin t)} {i : Fin t}
    (hvec : permTupleVec P π' i = permTupleVec P π i) :
    ({i} : Finset (Fin t)) ∈ (componentPartition P π π').parts := by
  classical
  have : Fact (Nat.Prime P) := ⟨hp⟩
  let G := auxiliaryBipartiteGraph P (permTupleVec P π) (permTupleVec P π')
  have hclosed : ∀ u v : Fin t ⊕ Fin t, (u = Sum.inl i ∨ u = Sum.inr i) → G.Adj u v →
      (v = Sum.inl i ∨ v = Sum.inr i) := by
    rintro u v (rfl | rfl) huv
    · cases v with
      | inl i' => exact False.elim ((not_auxiliaryBipartiteGraph_adj_inl_inl P _ _ i i') huv)
      | inr j =>
        right
        obtain ⟨s₀, hzi, hz'j⟩ := (auxiliaryBipartiteGraph_adj_inl_inr P _ _ i j).mp huv
        rw [← hvec] at hzi; obtain ⟨j₀, -, hj₀0⟩ := permTupleVec_unique_one P π' s₀
        have hij : i = j₀ := by by_contra h; rw [hj₀0 i h] at hzi; exact zero_ne_one hzi
        have hjj₀ : j = j₀ := by by_contra h; rw [hj₀0 j h] at hz'j; exact zero_ne_one hz'j
        rw [hij, hjj₀]
    · cases v with
      | inl j =>
        left
        obtain ⟨s₀, hzj, hz'i⟩ := (auxiliaryBipartiteGraph_adj_inr_inl P _ _ i j).mp huv
        rw [hvec] at hz'i; obtain ⟨j₀, -, hj₀0⟩ := permTupleVec_unique_one P π s₀
        have hij : i = j₀ := by by_contra h; rw [hj₀0 i h] at hz'i; exact zero_ne_one hz'i
        have hjj₀ : j = j₀ := by by_contra h; rw [hj₀0 j h] at hzj; exact zero_ne_one hzj
        rw [hij, hjj₀]
      | inr i' => exact False.elim ((not_auxiliaryBipartiteGraph_adj_inr_inr P _ _ i i') huv)
  have hreach_closed : ∀ {a b : Fin t ⊕ Fin t}, G.Reachable a b →
      (a = Sum.inl i ∨ a = Sum.inr i) → (b = Sum.inl i ∨ b = Sum.inr i) := by
    intro a b ⟨w⟩; induction w with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ _ ha hadj)
  have hpart_eq : (componentPartition P π π').part i = {i} := by
    ext j
    rw [mem_componentPartition_part_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ (hreach_closed h (Or.inl rfl)).elim Sum.inl.inj (absurd · Sum.inl_ne_inr),
      fun h ↦ h ▸ SimpleGraph.Reachable.refl _⟩
  rw [← hpart_eq]
  exact (componentPartition P π π').part_mem.mpr (Finset.mem_univ i)

private lemma card_perm_preserving_partition {t : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin t))) (τ : Equiv.Perm (Fin t)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦
      ∀ A ∈ Q.parts, ∀ i ∈ A, σ i ∈ A.image τ).card = ∏ A ∈ Q.parts, (A.card)! := by
  classical
  let S₁ := { σ : Equiv.Perm (Fin t) // ∀ A ∈ Q.parts, ∀ i ∈ A, σ i ∈ A.image τ }
  let S₂ := { ρ : Equiv.Perm (Fin t) // ∀ A ∈ Q.parts, ∀ i ∈ A, ρ i ∈ A }
  let partOf : Fin t → Q.parts := fun z ↦ ⟨Q.part z, Q.part_mem.mpr (Finset.mem_univ z)⟩
  have e₁ : S₁ ≃ S₂ :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨τ⁻¹ * σ, fun A hA i hi ↦ by
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (hσ A hA i hi)
        change τ⁻¹ (σ i) ∈ A; rw [← hj_eq]; simpa using hj⟩
      invFun := fun ⟨ρ, hρ⟩ ↦ ⟨τ * ρ, fun A hA i hi ↦
        Finset.mem_image.mpr ⟨ρ i, hρ A hA i hi, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  have e₂ : S₂ ≃ ∀ A : Q.parts, Equiv.Perm A.1 :=
    { toFun := fun ⟨ρ, hρ⟩ A ↦
        Equiv.ofBijective (fun x : A.1 ↦ ⟨ρ x.1, hρ A.1 A.2 x.1 x.2⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ hxy ↦ Subtype.ext (ρ.injective (congrArg Subtype.val hxy)), rfl⟩)
      invFun := fun f ↦ by
        let g : Fin t → Fin t := fun x ↦
          (f (partOf x) ⟨x, Q.mem_part (Finset.mem_univ x)⟩).1
        have happly_eq : ∀ {A B : Q.parts}, A = B → ∀ {z : Fin t} (hzA : z ∈ A.1)
            (hzB : z ∈ B.1), (f A ⟨z, hzA⟩).1 = (f B ⟨z, hzB⟩).1 := by
          rintro A _ rfl z _ _; rfl
        have hg_inj : Function.Injective g := fun x y hxy ↦ by
          have hx_part := (f (partOf x) ⟨x, Q.mem_part (Finset.mem_univ x)⟩).2
          have hy_part := (f (partOf y) ⟨y, Q.mem_part (Finset.mem_univ y)⟩).2
          have hy_in_x : g x ∈ (partOf y).1 := by
            change g y ∈ (partOf y).1 at hy_part; rwa [hxy]
          have hpart_eq : partOf x = partOf y :=
            Subtype.ext (Q.eq_of_mem_parts (partOf x).2 (partOf y).2 hx_part hy_in_x)
          have hval : f (partOf x) ⟨x, Q.mem_part (Finset.mem_univ x)⟩ =
              f (partOf x) ⟨y, hpart_eq ▸ Q.mem_part (Finset.mem_univ y)⟩ := Subtype.ext <|
            hxy.trans (happly_eq hpart_eq.symm _ _)
          exact congrArg Subtype.val ((f (partOf x)).injective hval)
        refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, rfl⟩), fun A hA i hi ↦ ?_⟩
        change g i ∈ A; rw [← Q.part_eq_of_mem hA hi]
        exact (f (partOf i) ⟨i, Q.mem_part (Finset.mem_univ i)⟩).2
      left_inv := fun ⟨_, _⟩ ↦ by ext x; rfl
      right_inv := fun f ↦ by
        ext A x
        simp only [Equiv.ofBijective_apply]
        have happly_eq : ∀ (B C : Q.parts), B = C → ∀ (z : Fin t) (hzB : z ∈ B.1)
            (hzC : z ∈ C.1), (f B ⟨z, hzB⟩).1 = (f C ⟨z, hzC⟩).1 := by
          rintro B _ rfl z _ _; rfl
        exact congrArg Fin.val (happly_eq (partOf x.1) A
          (Subtype.ext (Q.part_eq_of_mem A.2 x.2)) x.1 (Q.mem_part (Finset.mem_univ x.1)) x.2) }
  rw [← Fintype.card_subtype, Fintype.card_congr (e₁.trans e₂), Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_coe]
  exact Finset.prod_coe_sort Q.parts (fun A ↦ (A.card)!)

/-- **Counting tuples by component partition**:
for any `π` and any partition `Q` of `Fin t`, the number of `π'` whose auxiliary bipartite
graph has component partition `Q` is at most `(∏ A ∈ Q.parts, (A.card)!) ^ (r - 1)`. -/
theorem card_tuples_of_componentPartition_le {r t : ℕ} (hr : 1 ≤ r) (P : ℕ)
    (π : Fin (r - 1) → Equiv.Perm (Fin t))
    (Q : Finpartition (Finset.univ : Finset (Fin t))) :
    Nat.card { π' : Fin (r - 1) → Equiv.Perm (Fin t) // componentPartition P π π' = Q } ≤
      (∏ A ∈ Q.parts, (A.card)!) ^ (r - 1) := by
  classical
  let box : Fin (r - 1) → Finset (Equiv.Perm (Fin t)) := fun k ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦
      ∀ A ∈ Q.parts, ∀ i ∈ A, σ i ∈ A.image (π k)
  have hsub : (Finset.univ.filter fun π' : Fin (r - 1) → Equiv.Perm (Fin t) ↦
      componentPartition P π π' = Q) ⊆ Fintype.piFinset box := fun π' hπ' ↦ by
    rw [Fintype.mem_piFinset]; intro k; rw [Finset.mem_filter] at hπ' ⊢
    exact ⟨Finset.mem_univ _, fun A hA i hi ↦
      mem_componentPartition_perm_image hr P π π' (hπ'.2.symm ▸ hA) k hi⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter fun π' : Fin (r - 1) → Equiv.Perm (Fin t) ↦
        componentPartition P π π' = Q).card
      ≤ (Fintype.piFinset box).card := Finset.card_le_card hsub
    _ = ∏ k : Fin (r - 1), (box k).card := Fintype.card_piFinset box
    _ = ∏ _k : Fin (r - 1), ∏ A ∈ Q.parts, (A.card)! :=
        Finset.prod_congr rfl fun k _ ↦ card_perm_preserving_partition Q (π k)
    _ = (∏ A ∈ Q.parts, (A.card)!) ^ (r - 1) := by simp

private lemma prod_factorial_pow_le_of_partition {t r d : ℕ}
    {Q : Finpartition (Finset.univ : Finset (Fin t))}
    (hparts_ge : 2 * t - d ≤ Q.parts.card)
    (hsize_le : ∀ A ∈ Q.parts, A.card ≤ t - 1) :
    ((∏ A ∈ Q.parts, (A.card)!) ^ (r - 1)) ^ (t - 2) ≤ ((t - 1)!) ^ ((r - 1) * (d - t)) := by
  have hprod_pow : (∏ A ∈ Q.parts, (A.card)!) ^ (t - 2) ≤ ((t - 1)!) ^ (d - t) := by
    calc (∏ A ∈ Q.parts, (A.card)!) ^ (t - 2)
        = ∏ A ∈ Q.parts, (A.card)! ^ (t - 2) := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ A ∈ Q.parts, ((t - 1)!) ^ (A.card - 1) := Finset.prod_le_prod fun A hA ↦ by
          simpa [Nat.sub_sub] using factorial_pow_le_pow
            (Finset.card_pos.mpr (Q.nonempty_of_mem_parts hA)) (hsize_le A hA)
      _ = ((t - 1)!) ^ (∑ A ∈ Q.parts, (A.card - 1)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((t - 1)!) ^ (d - t) := by
          refine Nat.pow_le_pow_right (Nat.factorial_pos _) ?_
          have hcard : Q.parts.card = ∑ _A ∈ Q.parts, 1 := by simp
          have hsum_add :
              ∑ A ∈ Q.parts, (A.card - 1) + Q.parts.card = ∑ A ∈ Q.parts, A.card := by
            rw [hcard, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            have hpos := Finset.card_pos.mpr (Q.nonempty_of_mem_parts hA); omega
          have hsum_t : ∑ A ∈ Q.parts, A.card = t := by simpa using Q.sum_card_parts
          omega
  calc ((∏ A ∈ Q.parts, (A.card)!) ^ (r - 1)) ^ (t - 2)
      = ((∏ A ∈ Q.parts, (A.card)!) ^ (t - 2)) ^ (r - 1) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (((t - 1)!) ^ (d - t)) ^ (r - 1) := Nat.pow_le_pow_left hprod_pow _
    _ = ((t - 1)!) ^ ((r - 1) * (d - t)) := by rw [← pow_mul, mul_comm (d - t) (r - 1)]

/-- **Bound on sharing tuples with fixed span dimension**: for `3 ≤ t`, `1 ≤ r`, prime `P`,
`t + 1 ≤ d`, and a fixed tuple `π`, the number of tuples `π'` sharing at least one
edge vector with `π` such that `dim span(z, z') = d` is at most
`t ^ t * (t - 1)! ^ ((r - 1) * (d - t) / (t - 2))`. -/
theorem card_tuples_of_finrank_eq_le {r t P d : ℕ} (ht : 3 ≤ t) (hr : 1 ≤ r)
    (hp : Nat.Prime P) (hd_lo : t + 1 ≤ d)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    (Nat.card { π' : Fin (r - 1) → Equiv.Perm (Fin t) //
      (∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i) ∧
        Module.finrank (ZMod P) (Submodule.span (ZMod P)
          (Set.range (Sum.elim (permTupleVec P π) (permTupleVec P π')))) = d } : ℝ) ≤
      (t : ℝ) ^ t *
        (((t - 1)! : ℝ)) ^ (((r - 1 : ℕ) * (d - t : ℕ) : ℝ) / ((t - 2 : ℕ) : ℝ)) := by
  classical
  let S : Finset (Fin (r - 1) → Equiv.Perm (Fin t)) :=
    Finset.univ.filter fun π' ↦
      (∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i) ∧
        Module.finrank (ZMod P) (Submodule.span (ZMod P)
          (Set.range (Sum.elim (permTupleVec P π) (permTupleVec P π')))) = d
  let validQ : Finset (Finpartition (Finset.univ : Finset (Fin t))) :=
    Finset.univ.filter fun Q ↦ 2 * t - d ≤ Q.parts.card ∧ ∀ A ∈ Q.parts, A.card ≤ t - 1
  have hmaps : ∀ π' ∈ S, componentPartition P π π' ∈ validQ := fun π' hπ' ↦ by
    obtain ⟨⟨i, hi⟩, hdim⟩ := (Finset.mem_filter.mp hπ').2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, fun A hA ↦ ?_⟩
    · rw [card_parts_componentPartition_eq hr P π π', ← hdim]
      exact le_card_connectedComponent_auxiliaryBipartiteGraph hp
        (permTupleVec_unique_one P π) (permTupleVec_unique_one P π')
    · have hsing := singleton_mem_componentPartition_of_vec_eq hp hi
      by_cases hAi : A = {i}
      · rw [hAi, Finset.card_singleton]; omega
      · have hiA : i ∉ A := fun h ↦
          Finset.disjoint_right.mp ((componentPartition P π π').disjoint hA hsing hAi)
            (Finset.mem_singleton_self i) h
        exact (Finset.card_le_card fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun hxi ↦ hiA (by subst hxi; exact hx), Finset.mem_univ x⟩).trans (by simp)
  let B : ℝ :=
    (((t - 1)! : ℝ)) ^ (((r - 1 : ℕ) * (d - t : ℕ) : ℝ) / ((t - 2 : ℕ) : ℝ))
  have hdt_pos : 1 ≤ d - t := by omega
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfac_pos : (0 : ℝ) < ((t - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (t - 1)
  have ht2_pos : (0 : ℝ) < ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 2)
  have ht2_ne : t - 2 ≠ 0 := by omega
  have hB_pow : B ^ (t - 2) = (((t - 1)! : ℝ)) ^ ((r - 1) * (d - t)) := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hfac_pos.le,
      div_mul_cancel₀ _ ht2_pos.ne', ← Nat.cast_mul, Real.rpow_natCast]
  have hterm_le : ∀ Q ∈ validQ,
      ((S.filter fun π' ↦ componentPartition P π π' = Q).card : ℝ) ≤ B := fun Q hQ ↦ by
    have hQspec := (Finset.mem_filter.mp hQ).2
    have h1 : (S.filter fun π' ↦ componentPartition P π π' = Q).card ≤
        (∏ A ∈ Q.parts, (A.card)!) ^ (r - 1) := by
      have hcard_le := card_tuples_of_componentPartition_le hr P π Q
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard_le
      exact (Finset.card_le_card fun π' hπ' ↦ by
        rw [Finset.mem_filter] at hπ' ⊢; exact ⟨Finset.mem_univ _, hπ'.2⟩).trans hcard_le
    have hnat : ((S.filter fun π' ↦ componentPartition P π π' = Q).card) ^ (t - 2) ≤
        ((t - 1)!) ^ ((r - 1) * (d - t)) :=
      (Nat.pow_le_pow_left h1 _).trans
        (prod_factorial_pow_le_of_partition hQspec.1 hQspec.2)
    exact le_of_pow_le_pow_left₀ ht2_ne hB_nonneg (by rw [hB_pow]; exact_mod_cast hnat)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (S.card : ℝ) = ∑ Q ∈ validQ,
        ((S.filter fun π' ↦ componentPartition P π π' = Q).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _Q ∈ validQ, B := Finset.sum_le_sum hterm_le
    _ = (validQ.card : ℝ) * B := by simp
    _ ≤ (Fintype.card (Finpartition (Finset.univ : Finset (Fin t))) : ℝ) * B := by
        gcongr; exact_mod_cast Finset.card_filter_le _ _
    _ ≤ (t : ℝ) ^ t * B := by gcongr; exact_mod_cast card_finpartition_le t

end PartitionCounting

/-! ### Dimension bounds, candidate characterization, and linear-map counting -/

section CandidateCounting

/-- **Dimension bounds for distinct tuples**: for distinct
tuples `π ≠ π'`, the `ZMod P`-span of `{z_i, z'_j}` has dimension `d` satisfying
`t + 1 ≤ d ≤ 2 * t - 1`. -/
theorem finrank_span_pair_bounds {r t P : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r) (hp : Nat.Prime P)
    {π π' : Fin (r - 1) → Equiv.Perm (Fin t)} (hne : π ≠ π') :
    let d := Module.finrank (ZMod P)
      (Submodule.span (ZMod P) (Set.range (Sum.elim (permTupleVec P π) (permTupleVec P π'))))
    t + 1 ≤ d ∧ d ≤ 2 * t - 1 := by
  have : Fact (Nat.Prime P) := ⟨hp⟩
  dsimp only
  constructor
  · obtain ⟨i, hi_ne⟩ : ∃ i : Fin t, permTupleVec P π' i ≠ permTupleVec P π i := by
      by_contra hall; push Not at hall; apply hne; ext k : 1
      exact Equiv.Perm.ext fun i ↦ eq_of_permTupleVec_eq hp (hall i).symm k
    let S₀ := Submodule.span (ZMod P) (Set.range (permTupleVec P π))
    have hS₀_dim : Module.finrank (ZMod P) S₀ = t := by
      rw [finrank_span_eq_card (linearIndependent_permTupleVec hr hp π), Fintype.card_fin]
    have hnotmem : permTupleVec P π' i ∉ S₀ := fun hmem ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod P)).mp hmem
      have hc_eq : ∀ v : Fin t, c v = if v = i then 1 else 0 := fun v ↦ by
        have hv := congr_fun hc (partVertexEquiv r t (⟨0, hr⟩, v))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permTupleVec_apply_partVertexEquiv,
          permAt_zero, Equiv.Perm.coe_one, id_eq] at hv
        rw [Finset.sum_eq_single v] at hv
        · simpa using hv
        · intro j _ hjv; simp [Ne.symm hjv]
        · simp
      apply hi_ne; rw [← hc]; ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc_eq]
      rw [Finset.sum_eq_single i] <;> simp_all
    have hS₀_lt : S₀ < Submodule.span (ZMod P)
        (Set.range (Sum.elim (permTupleVec P π) (permTupleVec P π'))) :=
      lt_of_le_of_ne (Submodule.span_mono (Set.range_subset_iff.mpr fun j ↦ ⟨Sum.inl j, rfl⟩))
        (fun heq ↦ hnotmem (heq.symm ▸ Submodule.subset_span ⟨Sum.inr i, rfl⟩))
    have hlt := Submodule.finrank_lt_finrank_of_lt hS₀_lt
    rw [hS₀_dim] at hlt; exact hlt
  · have hker_pos : 1 ≤ Module.finrank (ZMod P)
        (LinearMap.ker (diffLinearMap (permTupleVec P π) (permTupleVec P π'))) := by
      let ones : Fin t ⊕ Fin t → ZMod P := fun _ ↦ 1
      have hones_mem : ones ∈
          LinearMap.ker (diffLinearMap (permTupleVec P π) (permTupleVec P π')) := by
        rw [LinearMap.mem_ker]
        simp only [diffLinearMap_apply, ones, one_smul]
        rw [sum_permTupleVec, sum_permTupleVec, sub_self]
      have hones_ne : (⟨ones, hones_mem⟩ :
          LinearMap.ker (diffLinearMap (permTupleVec P π) (permTupleVec P π'))) ≠ 0 :=
        fun h0 ↦ one_ne_zero (congr_fun (congrArg Subtype.val h0) (Sum.inl ⟨0, by omega⟩))
      exact Nat.succ_le_of_lt
        (Module.finrank_pos_iff.mpr ⟨⟨⟨ones, hones_mem⟩, 0, hones_ne⟩⟩)
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (diffLinearMap (permTupleVec P π) (permTupleVec P π'))
    rw [range_diffLinearMap, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin] at hrk
    omega

/-- Predicate that `π : Fin (r - 1) → Equiv.Perm (Fin t)` is a **candidate `t`-tuple** for
the linear functional `f` and Behrend sets `Set.range (y i)`. -/
def IsCandidate {r t P R : ℕ} (y : Fin t → Fin R → ZMod P)
    (f : zeroOnOnesSubspace (ZMod P) (t * r))
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) : Prop :=
  ∀ i : Fin t, f.1 (permTupleVec P π i) ∈ Set.range (y i)

/-- Definitional unfolding of `Papers.arxiv_2212_07580.IsCandidate`. -/
lemma isCandidate_def {r t P R : ℕ} (y : Fin t → Fin R → ZMod P)
    (f : zeroOnOnesSubspace (ZMod P) (t * r))
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    IsCandidate y f π = (∀ i : Fin t, f.1 (permTupleVec P π i) ∈ Set.range (y i)) := (rfl)

/-- Characterization of `Papers.arxiv_2212_07580.IsCandidate`. -/
@[grind =]
lemma isCandidate_iff {r t P R : ℕ} {y : Fin t → Fin R → ZMod P}
    {f : zeroOnOnesSubspace (ZMod P) (t * r)}
    {π : Fin (r - 1) → Equiv.Perm (Fin t)} :
    IsCandidate y f π ↔ ∀ i : Fin t, f.1 (permTupleVec P π i) ∈ Set.range (y i) := Iff.rfl

/-- Predicate that `π` is an **isolated candidate `t`-tuple**: it is a candidate `t`-tuple and
no distinct candidate `t`-tuple `π'` shares an edge vector with `π`. -/
def IsIsolatedCandidate {r t P R : ℕ} (y : Fin t → Fin R → ZMod P)
    (f : zeroOnOnesSubspace (ZMod P) (t * r))
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) : Prop :=
  IsCandidate y f π ∧
    ∀ π' : Fin (r - 1) → Equiv.Perm (Fin t), IsCandidate y f π' →
      (∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i) → π' = π

/-- Definitional unfolding of `Papers.arxiv_2212_07580.IsIsolatedCandidate`. -/
lemma isIsolatedCandidate_def {r t P R : ℕ} (y : Fin t → Fin R → ZMod P)
    (f : zeroOnOnesSubspace (ZMod P) (t * r))
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    IsIsolatedCandidate y f π = (IsCandidate y f π ∧
      ∀ π' : Fin (r - 1) → Equiv.Perm (Fin t), IsCandidate y f π' →
        (∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i) → π' = π) := (rfl)

/-- Characterization of `Papers.arxiv_2212_07580.IsIsolatedCandidate`. -/
@[grind =]
lemma isIsolatedCandidate_iff {r t P R : ℕ} {y : Fin t → Fin R → ZMod P}
    {f : zeroOnOnesSubspace (ZMod P) (t * r)}
    {π : Fin (r - 1) → Equiv.Perm (Fin t)} :
    IsIsolatedCandidate y f π ↔ IsCandidate y f π ∧
      ∀ π' : Fin (r - 1) → Equiv.Perm (Fin t), IsCandidate y f π' →
        (∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i) → π' = π := Iff.rfl

/-- **Candidate characterization**: for `1 ≤ t`,
`π` is a candidate `t`-tuple iff `(f (z_0), ..., f (z_{t-1})) = (y 0 h, ..., y (t-1) h)` for
some `h : Fin R`. -/
theorem candidate_iff_exists_behrend {r t P R : ℕ} (ht : 1 ≤ t)
    (y : Fin t → Fin R → ZMod P)
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j)
    (f : zeroOnOnesSubspace (ZMod P) (t * r))
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    IsCandidate y f π ↔ ∃ h : Fin R, ∀ i : Fin t, f.1 (permTupleVec P π i) = y i h := by
  refine ⟨fun hcand ↦ ?_, fun ⟨h, hh⟩ i ↦ ⟨h, (hh i).symm⟩⟩
  choose h hh using hcand
  have hsum0 : ∑ i : Fin t, y i (h i) = 0 := by
    calc ∑ i : Fin t, y i (h i) = ∑ i : Fin t, f.1 (permTupleVec P π i) :=
          Finset.sum_congr rfl fun i _ ↦ hh i
      _ = f.1 (∑ i : Fin t, permTupleVec P π i) := (map_sum f.1 _ _).symm
      _ = f.1 (fun _ ↦ 1) := by rw [sum_permTupleVec]
      _ = 0 := zeroOnOnesSubspace_apply_ones f
  exact ⟨h ⟨0, ht⟩, fun i ↦ by rw [← hh i, (hy h).mp hsum0 i ⟨0, ht⟩]⟩

/-- **Single-candidate counting**: for `2 ≤ t`,
`1 ≤ r`, and prime `P`, exactly `R * P ^ (t * r - t)` functionals in
`zeroOnOnesSubspace (ZMod P) (t * r)` make `π` a candidate `t`-tuple. -/
theorem card_filter_candidate_eq {r t P R : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hp : Nat.Prime P) (y : Fin t → Fin R → ZMod P)
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    Nat.card { f : zeroOnOnesSubspace (ZMod P) (t * r) // IsCandidate y f π } =
      R * P ^ (t * r - t) := by
  classical
  have : Fact (Nat.Prime P) := ⟨hp⟩
  let fiber : Fin R → Finset (zeroOnOnesSubspace (ZMod P) (t * r)) := fun h ↦
    Finset.univ.filter fun f ↦ ∀ i : Fin t, f.1 (permTupleVec P π i) = y i h
  have hbiUnion : (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
      IsCandidate y f π) = Finset.univ.biUnion fiber := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    exact candidate_iff_exists_behrend (by omega) y hy f π
  have hdisj : ((Finset.univ : Finset (Fin R)) : Set (Fin R)).PairwiseDisjoint fiber := by
    intro h₁ _ h₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    exact hne (injective_of_behrend_sumFree_tuples ht hy ⟨0, by omega⟩
      (((Finset.mem_filter.mp hf₁).2 ⟨0, by omega⟩).symm.trans
        ((Finset.mem_filter.mp hf₂).2 ⟨0, by omega⟩)))
  have hfiber_card : ∀ h : Fin R, (fiber h).card = P ^ (t * r - t) := fun h ↦ by
    let x : Fin (t - 1) → Fin (t * r) → ZMod P :=
      fun j ↦ permTupleVec P π ⟨j.val, by omega⟩
    have hli := linearIndependent_cons_ones_permTupleVec (by omega) hr hp π
    have hsub_eq : fiber h =
        Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
          ∀ j : Fin (t - 1), f.1 (x j) = y ⟨j.val, by omega⟩ h := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber]
      refine ⟨fun hf j ↦ hf ⟨j.val, by omega⟩, fun hf i ↦ ?_⟩
      by_cases hilt : i.val < t - 1
      · exact hf ⟨i.val, hilt⟩
      · let lastIdx : Fin t := ⟨t - 1, by omega⟩
        rw [show i = lastIdx from Fin.ext (by dsimp [lastIdx]; omega)]
        have hsum_y : ∑ k : Fin t, y k h = 0 := (hy fun _ ↦ h).mpr fun _ _ ↦ rfl
        have hsum_z : ∑ k : Fin t, f.1 (permTupleVec P π k) = 0 := by
          rw [← map_sum, sum_permTupleVec]; exact zeroOnOnesSubspace_apply_ones f
        have hsplit_z := Finset.add_sum_erase Finset.univ
          (fun k : Fin t ↦ f.1 (permTupleVec P π k)) (Finset.mem_univ lastIdx)
        have hsplit_y := Finset.add_sum_erase Finset.univ
          (fun k : Fin t ↦ y k h) (Finset.mem_univ lastIdx)
        have hrest : ∑ k ∈ Finset.univ.erase lastIdx, f.1 (permTupleVec P π k) =
            ∑ k ∈ Finset.univ.erase lastIdx, y k h := Finset.sum_congr rfl fun k hk ↦ by
          have hne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
          exact hf ⟨k.val, by
            have := k.isLt; have hv : k.val ≠ t - 1 := fun h ↦ hne (Fin.ext h); omega⟩
        rw [hsum_z] at hsplit_z; rw [hsum_y, ← hrest] at hsplit_y
        exact add_right_cancel (hsplit_z.trans hsplit_y.symm)
    rw [hsub_eq]
    have hcount := card_filter_zeroOnOnesSubspace_eq (Nat.mul_pos (by omega) hr)
      x hli (fun j : Fin (t - 1) ↦ y ⟨j.val, by omega⟩ h)
    rw [ZMod.card] at hcount
    have : t ≤ t * r := Nat.le_mul_of_pos_right t hr
    rwa [show t * r - 1 - (t - 1) = t * r - t by omega] at hcount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hbiUnion, Finset.card_biUnion hdisj]
  simp [hfiber_card]

/-- **Two-tuple candidate counting**: if `π` and
`π'` share an edge vector, then at most `R * P ^ (t * r - d)` functionals in
`zeroOnOnesSubspace (ZMod P) (t * r)` make both `π` and `π'` candidate `t`-tuples,
where `d = dim span(z, z')`. -/
theorem card_filter_candidate_pair_le {r t P R : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hp : Nat.Prime P) (y : Fin t → Fin R → ZMod P)
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j)
    (π π' : Fin (r - 1) → Equiv.Perm (Fin t))
    (hshare : ∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i) :
    let d := Module.finrank (ZMod P)
      (Submodule.span (ZMod P) (Set.range (Sum.elim (permTupleVec P π) (permTupleVec P π'))))
    Nat.card { f : zeroOnOnesSubspace (ZMod P) (t * r) //
      IsCandidate y f π ∧ IsCandidate y f π' } ≤ R * P ^ (t * r - d) := by
  classical
  have : Fact (Nat.Prime P) := ⟨hp⟩
  let zPair : Fin t ⊕ Fin t → Fin (t * r) → ZMod P :=
    Sum.elim (permTupleVec P π) (permTupleVec P π')
  let d := Module.finrank (ZMod P) (Submodule.span (ZMod P) (Set.range zPair))
  let fiber : Fin R → Finset (zeroOnOnesSubspace (ZMod P) (t * r)) := fun h ↦
    Finset.univ.filter fun f ↦ ∀ u : Fin t ⊕ Fin t, f.1 (zPair u) = y (Sum.elim id id u) h
  have hsub : (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
      IsCandidate y f π ∧ IsCandidate y f π') ⊆ Finset.univ.biUnion fiber := fun f hf ↦ by
    obtain ⟨hf1, hf2⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨h₁, hh₁⟩ := (candidate_iff_exists_behrend (by omega) y hy f π).mp hf1
    obtain ⟨h₂, hh₂⟩ := (candidate_iff_exists_behrend (by omega) y hy f π').mp hf2
    obtain ⟨i, hi⟩ := hshare
    have hh_eq : h₁ = h₂ :=
      injective_of_behrend_sumFree_tuples ht hy i (by rw [← hh₁ i, ← hh₂ i, hi])
    subst hh_eq
    refine Finset.mem_biUnion.mpr ⟨h₁, Finset.mem_univ h₁,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ ?_⟩⟩
    cases u with | inl j => exact hh₁ j | inr j => exact hh₂ j
  have hones_mem : (fun _ : Fin (t * r) ↦ (1 : ZMod P)) ∈
      Submodule.span (ZMod P) (Set.range zPair) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
      (ones_mem_span_permTupleVec P π)
  have hfiber_le : ∀ h : Fin R, (fiber h).card ≤ P ^ (t * r - d) := fun h ↦ by
    have hle := card_filter_zeroOnOnesSubspace_le_of_mem_span_range
      (Nat.mul_pos (by omega) hr) zPair hones_mem (fun u ↦ y (Sum.elim id id u) h)
    rwa [ZMod.card] at hle
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
        IsCandidate y f π ∧ IsCandidate y f π').card
      ≤ (Finset.univ.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ h : Fin R, (fiber h).card := Finset.card_biUnion_le
    _ ≤ ∑ _h : Fin R, P ^ (t * r - d) := Finset.sum_le_sum fun h _ ↦ hfiber_le h
    _ = R * P ^ (t * r - d) := by simp

/-- **Isolated-candidate lower bound**: for
`3 ≤ t`, `2 ≤ r`, prime `P` satisfying `(2 * t ^ (t + 1)) ^ (t - 2) * (t - 1)! ^ (r - 1) ≤
P ^ (t - 2)`, and any fixed `π`, at least `R * P ^ (t * r - t) / 2` functionals in
`zeroOnOnesSubspace (ZMod P) (t * r)` make `π` an isolated candidate `t`-tuple. -/
theorem card_filter_isolated_ge {r t P R : ℕ} (ht : 3 ≤ t) (hr : 2 ≤ r)
    (hp : Nat.Prime P)
    (hP : (2 * t ^ (t + 1)) ^ (t - 2) * ((t - 1)!) ^ (r - 1) ≤ P ^ (t - 2))
    (y : Fin t → Fin R → ZMod P)
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    R * P ^ (t * r - t) ≤
      2 * Nat.card { f : zeroOnOnesSubspace (ZMod P) (t * r) //
        IsIsolatedCandidate y f π } := by
  classical
  have : Fact (Nat.Prime P) := ⟨hp⟩
  let candSet := Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
    IsCandidate y f π
  let isoSet := Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
    IsIsolatedCandidate y f π
  let nonIsoSet := Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
    IsCandidate y f π ∧ ¬ IsIsolatedCandidate y f π
  have hcand_le : candSet.card ≤ isoSet.card + nonIsoSet.card := by
    refine (Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_union_le _ _)
    by_cases hiso : IsIsolatedCandidate y f π
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2, hiso⟩)
  have hcand_eq : candSet.card = R * P ^ (t * r - t) := by
    have h := card_filter_candidate_eq (by omega) (by omega) hp y hy π
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  let shareSet := Finset.univ.filter fun π' : Fin (r - 1) → Equiv.Perm (Fin t) ↦
    π' ≠ π ∧ ∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i
  let pairSet : (Fin (r - 1) → Equiv.Perm (Fin t)) →
      Finset (zeroOnOnesSubspace (ZMod P) (t * r)) := fun π' ↦
    Finset.univ.filter fun f ↦ IsCandidate y f π ∧ IsCandidate y f π'
  have hnonIso_sub : nonIsoSet ⊆ shareSet.biUnion pairSet := fun f hf ↦ by
    obtain ⟨hcand, hniso⟩ := (Finset.mem_filter.mp hf).2
    rw [isIsolatedCandidate_iff] at hniso; push Not at hniso
    obtain ⟨π', hcand', hshare, hne⟩ := hniso hcand
    exact Finset.mem_biUnion.mpr ⟨π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hshare⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcand, hcand'⟩⟩
  let dimOf : (Fin (r - 1) → Equiv.Perm (Fin t)) → ℕ := fun π' ↦ Module.finrank (ZMod P)
    (Submodule.span (ZMod P) (Set.range (Sum.elim (permTupleVec P π) (permTupleVec P π'))))
  have hmaps : ∀ π' ∈ shareSet, dimOf π' ∈ Finset.Icc (t + 1) (2 * t - 1) :=
    fun π' hπ' ↦ Finset.mem_Icc.mpr (finrank_span_pair_bounds (by omega) (by omega) hp
      (Finset.mem_filter.mp hπ').2.1.symm)
  have hd_term : ∀ d ∈ Finset.Icc (t + 1) (2 * t - 1),
      (∑ π' ∈ shareSet.filter (fun π' ↦ dimOf π' = d), (pairSet π').card) *
        (2 * t ^ (t + 1)) ≤ R * P ^ (t * r - t) * t ^ t := fun d hd ↦ by
    rw [Finset.mem_Icc] at hd
    let S_d := Finset.univ.filter fun π' : Fin (r - 1) → Equiv.Perm (Fin t) ↦
      (∃ i : Fin t, permTupleVec P π' i = permTupleVec P π i) ∧ dimOf π' = d
    have hfilt_sub : shareSet.filter (fun π' ↦ dimOf π' = d) ⊆ S_d := fun π' hπ' ↦ by
      rw [Finset.mem_filter] at hπ' ⊢
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ'.1).2.2, hπ'.2⟩
    have hpair_le : ∀ π' ∈ shareSet.filter (fun π' ↦ dimOf π' = d),
        (pairSet π').card ≤ R * P ^ (t * r - d) := fun π' hπ' ↦ by
      have h := card_filter_candidate_pair_le (by omega) (by omega) hp y hy π π'
        (Finset.mem_filter.mp (Finset.mem_filter.mp hπ').1).2.2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      rwa [← (Finset.mem_filter.mp hπ').2]
    have hSd_pow' :
        S_d.card ^ (t - 2) ≤ (t ^ t) ^ (t - 2) * ((t - 1)!) ^ ((r - 1) * (d - t)) := by
      have hreal := card_tuples_of_finrank_eq_le ht (by omega) hp hd.1 π
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hreal
      have hfac_pos : (0 : ℝ) < ((t - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (t - 1)
      have ht2_pos : (0 : ℝ) < ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 2)
      have hreal_pow := pow_le_pow_left₀ (Nat.cast_nonneg _) hreal (t - 2)
      rw [mul_pow, ← Real.rpow_natCast (((t - 1)! : ℝ) ^ _), ← Real.rpow_mul hfac_pos.le,
        div_mul_cancel₀ _ ht2_pos.ne', ← Nat.cast_mul, Real.rpow_natCast] at hreal_pow
      exact_mod_cast hreal_pow
    have hSd_pow : S_d.card ^ (t - 2) * (2 * t ^ (t + 1)) ^ ((d - t) * (t - 2)) ≤
        (t ^ t * P ^ (d - t)) ^ (t - 2) := by
      have hpow_d := Nat.pow_le_pow_left hP (d - t)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow_d
      calc S_d.card ^ (t - 2) * (2 * t ^ (t + 1)) ^ ((d - t) * (t - 2))
          ≤ ((t ^ t) ^ (t - 2) * ((t - 1)!) ^ ((r - 1) * (d - t))) *
              (2 * t ^ (t + 1)) ^ ((t - 2) * (d - t)) := by
              rw [mul_comm (d - t) (t - 2)]; exact Nat.mul_le_mul_right _ hSd_pow'
        _ = (t ^ t) ^ (t - 2) *
              ((2 * t ^ (t + 1)) ^ ((t - 2) * (d - t)) * ((t - 1)!) ^ ((r - 1) * (d - t))) := by
              ring
        _ ≤ (t ^ t) ^ (t - 2) * P ^ ((t - 2) * (d - t)) := Nat.mul_le_mul_left _ hpow_d
        _ = (t ^ t * P ^ (d - t)) ^ (t - 2) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (t - 2) (d - t)]
    have ht2_ne : t - 2 ≠ 0 := by omega
    have hSd_mul : S_d.card * (2 * t ^ (t + 1)) ^ (d - t) ≤ t ^ t * P ^ (d - t) :=
      le_of_pow_le_pow_left₀ ht2_ne (Nat.zero_le _) (by rw [mul_pow, ← pow_mul]; exact hSd_pow)
    have hpow1 : 2 * t ^ (t + 1) ≤ (2 * t ^ (t + 1)) ^ (d - t) := le_self_pow₀
      (by have : 1 ≤ t ^ (t + 1) := Nat.one_le_pow _ _ (by omega); omega) (by omega)
    have hSd_step := le_trans (Nat.mul_le_mul_left _ hpow1) hSd_mul
    have hP_exp : P ^ (d - t) * P ^ (t * r - d) = P ^ (t * r - t) := by
      have : 2 * t ≤ t * r := by nlinarith
      rw [← pow_add]; congr 1; omega
    calc (∑ π' ∈ shareSet.filter (fun π' ↦ dimOf π' = d), (pairSet π').card) *
          (2 * t ^ (t + 1))
        ≤ (∑ _π' ∈ shareSet.filter (fun π' ↦ dimOf π' = d), (R * P ^ (t * r - d))) *
            (2 * t ^ (t + 1)) := by gcongr with π' hπ'; exact hpair_le π' hπ'
      _ = (shareSet.filter (fun π' ↦ dimOf π' = d)).card * (2 * t ^ (t + 1)) *
            (R * P ^ (t * r - d)) := by simp only [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (S_d.card * (2 * t ^ (t + 1))) * (R * P ^ (t * r - d)) := by gcongr
      _ ≤ (t ^ t * P ^ (d - t)) * (R * P ^ (t * r - d)) := by gcongr
      _ = R * P ^ (t * r - t) * t ^ t := by rw [← hP_exp]; ring
  have hnonIso_mul : nonIsoSet.card * (2 * t ^ (t + 1)) ≤ R * P ^ (t * r - t) * t ^ (t + 1) := by
    calc nonIsoSet.card * (2 * t ^ (t + 1))
        ≤ (∑ π' ∈ shareSet, (pairSet π').card) * (2 * t ^ (t + 1)) := by
            gcongr; exact (Finset.card_le_card hnonIso_sub).trans Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.Icc (t + 1) (2 * t - 1),
            (∑ π' ∈ shareSet.filter (fun π' ↦ dimOf π' = d), (pairSet π').card) *
              (2 * t ^ (t + 1)) := by
            rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]
      _ ≤ ∑ _d ∈ Finset.Icc (t + 1) (2 * t - 1), (R * P ^ (t * r - t) * t ^ t) :=
            Finset.sum_le_sum hd_term
      _ ≤ t * (R * P ^ (t * r - t) * t ^ t) := by
            simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; gcongr; omega
      _ = R * P ^ (t * r - t) * t ^ (t + 1) := by rw [pow_succ']; ring
  have h2nonIso : 2 * nonIsoSet.card ≤ R * P ^ (t * r - t) :=
    Nat.le_of_mul_le_mul_right (by calc
      (2 * nonIsoSet.card) * t ^ (t + 1) = nonIsoSet.card * (2 * t ^ (t + 1)) := by ring
      _ ≤ R * P ^ (t * r - t) * t ^ (t + 1) := hnonIso_mul) (Nat.pow_pos (by omega : 0 < t))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only [isoSet, candSet, nonIsoSet] at *
  omega

end CandidateCounting

end Papers.arxiv_2212_07580

end
