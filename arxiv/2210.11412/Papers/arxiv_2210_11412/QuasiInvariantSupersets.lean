module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Samir Kabbaj,
   "Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or
   supersets", arXiv:2210.11412, https://arxiv.org/abs/2210.11412 (2023). Original paper
   copyright (c) 2023 Nizar El Idrissi and Samir Kabbaj, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_11412.OrbitIntersection

/-!
# Finite Internally-1-Quasi-Invariant Supersets: Properties `P₁` and `P₂`

This module formalizes the predicates `P₁(φ, G, u)` and `P₂(φ, G, u)` governing assignments of
finite internally-`1`-quasi-invariant supersets to every nonempty finite subset of `I`, together
with their structural orbit decompositions and existential characterizations:

1. **Predicates `P₁` and `P₂` and elementary escape / endpoint lemmas**:
   `SatisfiesP1` and `SatisfiesP2`, showing that whenever `(forwardOrbit φ (u s))`
   is infinite under `P₁(φ, G, u)`, the next iterate `φ (u s)` escapes both `G s` and `s`
   (`apply_u_notMem_of_satisfiesP1_of_infinite`), and that under `P₂(φ, G, u)` with all
   `u s` having infinite forward orbits, `u` maps every finite iterate prefix
   `{b, φ b, …, (φ^[m]) b}` to its terminal iterate `(φ^[m]) b`
   (`u_orbitPrefix_eq_of_satisfiesP2_of_forall_infinite`,
   `u_image_range_iterate_eq`).
2. **Orbit prefixes and full solution to `P₁(β, G, v)`**:
   `orbitPrefix` representing `{a, β a, …, v}` up to `orbitHitTime β a v`, the
   structural characterization of `P₁(β, G, v)` via auxiliary finite-seed maps `H, H̄, H̃` splitting
   each `G s` into infinite-orbit prefixes meeting at `orbitMeet` or finite-orbit prefixes
   meeting at `v s` (`satisfiesP1_iff_exists_decomposition`), and the equivalence between
   `∃ G v, SatisfiesP1 β G v` and `PairwiseInfiniteOrbitsIntersect β`
   (`exists_satisfiesP1_iff_pairwiseInfiniteOrbitsIntersect`).
3. **Structural characterization and sufficient condition for `P₂(β, G, v)`**:
   the corresponding decomposition equivalence for `P₂(β, G, v)`
   (`satisfiesP2_iff_exists_decomposition`), sufficiency of
   `orbitIntersectionDomain β = Set.univ` with `orbitMeet β ⟨s, hs⟩ ∈ s.1` for the existence of
   `(G, v)` satisfying `P₂(β, G, v)`
   (`exists_satisfiesP2_of_orbitIntersectionDomain_eq_univ`), and concrete non-degenerate
   witnesses on `(ℕ, Nat.succ)` (`orbitIntersectionDomain_succ_eq_univ`,
   `orbitMeet_succ_eq_max'`, `satisfiesP2_succ_icc`,
   `exists_satisfiesP2_succ`).

## Main declarations

- `SatisfiesP1`, `SatisfiesP2`, `SatisfiesP2.satisfiesP1`,
  `SatisfiesP1.isIntOneQuasiInvariant`: properties `P₁(φ, G, u)` and `P₂(φ, G, u)` for
  finite internally-`1`-quasi-invariant superset assignments.
- `mem_forwardOrbit_of_satisfiesP1_of_infinite`,
  `apply_u_notMem_of_satisfiesP1_of_infinite`, `NonemptyFinset.iterateRange`,
  `u_orbitPrefix_eq_of_satisfiesP2_of_forall_infinite`,
  `u_image_range_iterate_eq`: orbit-membership, escape of `φ (u s)`, and endpoint pinning
  of `u` on finite iterate prefixes.
- `orbitPrefix`, `mapsTo_orbitPrefix_sdiff`,
  `orbitPrefix_subset_of_mapsTo_sdiff`: finite forward-orbit prefixes up to minimal
  hitting time and their quasi-invariance properties.
- `satisfiesP1_iff_exists_decomposition`,
  `exists_satisfiesP1_iff_pairwiseInfiniteOrbitsIntersect`: full structural solution to
  `P₁(β, G, v)` and equivalence of `∃ G v, P₁(β, G, v)` with `P̃(β)`.
- `satisfiesP2_iff_exists_decomposition`,
  `exists_satisfiesP2_of_orbitIntersectionDomain_eq_univ`,
  `orbitIntersectionDomain_succ_eq_univ`, `orbitMeet_succ_eq_max'`,
  `satisfiesP2_succ_icc`, `exists_satisfiesP2_succ`: structural equivalence and
  joint-intersection sufficient condition for `P₂(β, G, v)`, instantiated on `(ℕ, Nat.succ)`.

## Source correspondence

Corresponds to `article.tex`, Sections 7.1, 7.2, and the opening
of Section 7.3 (`\label{sectionSuperPreservUnderDirectImageUpToOneElement}`, lines 749–878):

- Unlabelled definitions of `P₁(φ, G, u)` and `P₂(φ, G, u)` (lines 754–762):
  `SatisfiesP1`, `satisfiesP1_def`, `satisfiesP1_iff`,
  `SatisfiesP1.isIntOneQuasiInvariant`, `SatisfiesP2`,
  `satisfiesP2_def`, `satisfiesP2_iff`, `SatisfiesP2.satisfiesP1`,
  `satisfiesP2_iff_satisfiesP1_and_mem`.
- `\label{lemmaRelationsPhiUG}` (lines 766–774):
  `apply_u_notMem_of_satisfiesP1_of_infinite`.
- Unlabelled iterate-prefix endpoint lemma (lines 778–785):
  `NonemptyFinset.iterateRange`,
  `u_orbitPrefix_eq_of_satisfiesP2_of_forall_infinite`,
  `u_image_range_iterate_eq`.
- `\label{propP1}` (lines 794–825):
  `orbitPrefix`, `orbitPrefix_def`, `mem_orbitPrefix_iff`,
  `self_mem_orbitPrefix`, `target_mem_orbitPrefix`,
  `orbitPrefix_subset_forwardOrbit`, `finite_orbitPrefix`,
  `mapsTo_orbitPrefix_sdiff`, `orbitPrefix_subset_of_mapsTo_sdiff`,
  `mem_forwardOrbit_of_satisfiesP1_of_infinite`,
  `satisfiesP1_iff_exists_decomposition`.
- `\label{propCharExistGvP1EquivPtilde}` (lines 829–844):
  `exists_satisfiesP1_iff_pairwiseInfiniteOrbitsIntersect`.
- `\label{propP2}` (lines 856–866):
  `satisfiesP2_iff_exists_decomposition`.
- `\label{propDbetaxibetainIImpliesExistGvP2}` (lines 870–877):
  `exists_satisfiesP2_of_orbitIntersectionDomain_eq_univ`,
  `orbitIntersectionDomain_succ_eq_univ`, `orbitMeet_succ_eq_max'`,
  `satisfiesP2_succ_icc`, `exists_satisfiesP2_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11412

open Dynamics

section PredicatesP1AndP2

/-- Property `P₁(φ, G, u)`: for every nonempty finite subset `s` of `I`, `u s ∈ (G s).1`,
`s.1 ⊆ (G s).1`, and `φ` maps `(G s).1 \ {u s}` into `(G s).1`. -/
def SatisfiesP1 {I : Type*} (φ : I → I)
    (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I) : Prop :=
  ∀ s : NonemptyFinset I,
    u s ∈ (G s).1 ∧ s.1 ⊆ (G s).1 ∧ Set.MapsTo φ (((G s).1 : Set I) \ {u s}) (G s).1

/-- Definitional unfolding of `SatisfiesP1`. -/
lemma satisfiesP1_def {I : Type*} (φ : I → I)
    (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I) :
    SatisfiesP1 φ G u =
      ∀ s : NonemptyFinset I,
        u s ∈ (G s).1 ∧ s.1 ⊆ (G s).1 ∧ Set.MapsTo φ (((G s).1 : Set I) \ {u s}) (G s).1 :=
  rfl

/-- Characterization of `SatisfiesP1`. -/
@[simp, grind =]
lemma satisfiesP1_iff {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I} :
    SatisfiesP1 φ G u ↔
      ∀ s : NonemptyFinset I,
        u s ∈ (G s).1 ∧ s.1 ⊆ (G s).1 ∧ Set.MapsTo φ (((G s).1 : Set I) \ {u s}) (G s).1 :=
  Iff.rfl

/-- Under `SatisfiesP1 φ G u`, every superset `(G s).1` is internally `1`-quasi-invariant
under `φ`. -/
theorem SatisfiesP1.isIntOneQuasiInvariant {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I}
    (h : SatisfiesP1 φ G u) (s : NonemptyFinset I) :
    IsIntOneQuasiInvariant φ ((G s).1 : Set I) := by
  obtain ⟨hu, _, hmaps⟩ := satisfiesP1_iff.mp h s
  exact isIntOneQuasiInvariant_iff.mpr ⟨u s, Finset.mem_coe.mpr hu, hmaps.image_subset⟩

/-- Property `P₂(φ, G, u)`: for every nonempty finite subset `s` of `I`, `u s ∈ s.1`,
`s.1 ⊆ (G s).1`, and `φ` maps `(G s).1 \ {u s}` into `(G s).1`. -/
def SatisfiesP2 {I : Type*} (φ : I → I)
    (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I) : Prop :=
  ∀ s : NonemptyFinset I,
    u s ∈ s.1 ∧ s.1 ⊆ (G s).1 ∧ Set.MapsTo φ (((G s).1 : Set I) \ {u s}) (G s).1

/-- Definitional unfolding of `SatisfiesP2`. -/
lemma satisfiesP2_def {I : Type*} (φ : I → I)
    (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I) :
    SatisfiesP2 φ G u =
      ∀ s : NonemptyFinset I,
        u s ∈ s.1 ∧ s.1 ⊆ (G s).1 ∧ Set.MapsTo φ (((G s).1 : Set I) \ {u s}) (G s).1 :=
  rfl

/-- Characterization of `SatisfiesP2`. -/
@[simp, grind =]
lemma satisfiesP2_iff {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I} :
    SatisfiesP2 φ G u ↔
      ∀ s : NonemptyFinset I,
        u s ∈ s.1 ∧ s.1 ⊆ (G s).1 ∧ Set.MapsTo φ (((G s).1 : Set I) \ {u s}) (G s).1 :=
  Iff.rfl

/-- Every triple `(φ, G, u)` satisfying `SatisfiesP2` also satisfies
`SatisfiesP1`. -/
theorem SatisfiesP2.satisfiesP1 {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I}
    (h : SatisfiesP2 φ G u) : SatisfiesP1 φ G u :=
  satisfiesP1_iff.mpr fun s ↦
    let ⟨hus, hsub, hmaps⟩ := satisfiesP2_iff.mp h s
    ⟨hsub hus, hsub, hmaps⟩

/-- `SatisfiesP2 φ G u` holds if and only if `SatisfiesP1 φ G u` holds and
`u s ∈ s.1` for every `s : NonemptyFinset I`. -/
theorem satisfiesP2_iff_satisfiesP1_and_mem {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I} :
    SatisfiesP2 φ G u ↔ SatisfiesP1 φ G u ∧ ∀ s : NonemptyFinset I, u s ∈ s.1 := by
  refine ⟨fun h ↦ ⟨h.satisfiesP1, fun s ↦ (satisfiesP2_iff.mp h s).1⟩, ?_⟩
  rintro ⟨hP1, hmem⟩
  exact satisfiesP2_iff.mpr fun s ↦
    let ⟨_, hsub, hmaps⟩ := satisfiesP1_iff.mp hP1 s
    ⟨hmem s, hsub, hmaps⟩

private lemma forwardOrbit_subset_of_mapsTo_sdiff_of_notMem {I : Type*} {φ : I → I}
    {S : Set I} {w a : I} (hmaps : Set.MapsTo φ (S \ {w}) S) (ha : a ∈ S)
    (hw : w ∉ forwardOrbit φ a) :
    forwardOrbit φ a ⊆ S := by
  have hiter : ∀ k : ℕ, (φ^[k]) a ∈ S := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine hmaps ⟨ih, fun hmem ↦ hw ?_⟩
      rw [Set.mem_singleton_iff] at hmem
      exact hmem ▸ iterate_mem_forwardOrbit φ a k
  intro y hy
  rcases mem_forwardOrbit_iff.mp hy with ⟨k, rfl⟩
  exact hiter k

private lemma forwardOrbit_infinite_of_mem_forwardOrbit {I : Type*} {φ : I → I} {a b : I}
    (ha : (forwardOrbit φ a).Infinite) (hb : b ∈ forwardOrbit φ a) :
    (forwardOrbit φ b).Infinite := by
  intro hbfin
  exact (Set.disjoint_left.mp (disjoint_forwardOrbit_of_infinite_of_finite ha hbfin) hb)
    (mem_forwardOrbit_self φ b)

/-- Under `SatisfiesP1 β G v`, if `a ∈ (G s).1` has an infinite forward orbit under `β`,
then `v s` belongs to `forwardOrbit β a` and itself has an infinite forward orbit under `β`. -/
theorem mem_forwardOrbit_of_satisfiesP1_of_infinite {I : Type*} {β : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {v : NonemptyFinset I → I}
    (hP1 : SatisfiesP1 β G v) {s : NonemptyFinset I} {a : I}
    (haG : a ∈ (G s).1) (hainf : (forwardOrbit β a).Infinite) :
    v s ∈ forwardOrbit β a ∧ (forwardOrbit β (v s)).Infinite := by
  have hmem : v s ∈ forwardOrbit β a := by
    by_contra hnot
    have hsub : forwardOrbit β a ⊆ (G s).1 :=
      forwardOrbit_subset_of_mapsTo_sdiff_of_notMem
        (satisfiesP1_iff.mp hP1 s).2.2 (Finset.mem_coe.mpr haG) hnot
    exact hainf ((G s).1.finite_toSet.subset hsub)
  exact ⟨hmem, forwardOrbit_infinite_of_mem_forwardOrbit hainf hmem⟩

/-- If `SatisfiesP1 φ G u` holds and `forwardOrbit φ (u s)` is infinite, then `φ (u s) ∉ (G s).1`
and `φ (u s) ∉ s.1`. -/
theorem apply_u_notMem_of_satisfiesP1_of_infinite {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I}
    (hP1 : SatisfiesP1 φ G u) {s : NonemptyFinset I}
    (hinf : (forwardOrbit φ (u s)).Infinite) :
    φ (u s) ∉ (G s).1 ∧ φ (u s) ∉ s.1 := by
  have hinj : Function.Injective (fun n : ℕ ↦ (φ^[n]) (u s)) :=
    (forwardOrbit_infinite_iff_injective φ (u s)).mp hinf
  have hnot_orb : u s ∉ forwardOrbit φ (φ (u s)) := by
    intro hmem
    rcases mem_forwardOrbit_iff.mp hmem with ⟨k, hk⟩
    have heq : (φ^[k + 1]) (u s) = (φ^[0]) (u s) := by
      simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using hk
    exact Nat.succ_ne_zero k (hinj heq)
  have hinf_succ : (forwardOrbit φ (φ (u s))).Infinite :=
    forwardOrbit_infinite_of_mem_forwardOrbit hinf
      (by simpa only [Function.iterate_one] using iterate_mem_forwardOrbit φ (u s) 1)
  have hnotG : φ (u s) ∉ (G s).1 := by
    intro hmemG
    have hsub : forwardOrbit φ (φ (u s)) ⊆ (G s).1 :=
      forwardOrbit_subset_of_mapsTo_sdiff_of_notMem
        (satisfiesP1_iff.mp hP1 s).2.2 (Finset.mem_coe.mpr hmemG) hnot_orb
    exact hinf_succ ((G s).1.finite_toSet.subset hsub)
  exact ⟨hnotG, fun hmems ↦ hnotG ((satisfiesP1_iff.mp hP1 s).2.1 hmems)⟩

/-- The nonempty finite subset `{(φ^[k]) b | k ≤ m}` of iterates of `b` up to `m`. -/
noncomputable def NonemptyFinset.iterateRange {I : Type*} (φ : I → I) (b : I) (m : ℕ) :
    NonemptyFinset I :=
  let _ := Classical.decEq I
  ⟨(Finset.range (m + 1)).image (fun k ↦ (φ^[k]) b),
    ⟨b, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), rfl⟩⟩⟩

/-- Definitional unfolding of `NonemptyFinset.iterateRange`. -/
lemma NonemptyFinset.iterateRange_def {I : Type*} (φ : I → I) (b : I) (m : ℕ) :
    NonemptyFinset.iterateRange φ b m =
      (let _ := Classical.decEq I
      ⟨(Finset.range (m + 1)).image (fun k ↦ (φ^[k]) b),
        ⟨b, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), rfl⟩⟩⟩) :=
  rfl

/-- Membership characterization for `NonemptyFinset.iterateRange`. -/
@[simp, grind =]
lemma NonemptyFinset.mem_iterateRange_iff {I : Type*} {φ : I → I} {b : I} {m : ℕ} {x : I} :
    x ∈ (NonemptyFinset.iterateRange φ b m).1 ↔ ∃ k ≤ m, (φ^[k]) b = x := by
  let _ := Classical.decEq I
  change x ∈ (Finset.range (m + 1)).image (fun k ↦ (φ^[k]) b) ↔ ∃ k ≤ m, (φ^[k]) b = x
  simp only [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- Set coercion of `NonemptyFinset.iterateRange`. -/
@[simp, grind =]
lemma NonemptyFinset.coe_iterateRange {I : Type*} (φ : I → I) (b : I) (m : ℕ) :
    ((NonemptyFinset.iterateRange φ b m).1 : Set I) =
      (fun k : ℕ ↦ (φ^[k]) b) '' Set.Iic m := by
  ext x
  simp only [Finset.mem_coe, NonemptyFinset.mem_iterateRange_iff, Set.mem_image, Set.mem_Iic]

/-- If `SatisfiesP2 φ G u` holds and `forwardOrbit φ (u s)` is infinite for every
`s : NonemptyFinset I`, then on any `s` whose underlying set is `{(φ^[k]) b | k ≤ m}` one has
`u s = (φ^[m]) b`. -/
theorem u_orbitPrefix_eq_of_satisfiesP2_of_forall_infinite {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I}
    (hP2 : SatisfiesP2 φ G u)
    (hinf : ∀ s : NonemptyFinset I, (forwardOrbit φ (u s)).Infinite)
    (b : I) (m : ℕ) (s : NonemptyFinset I)
    (hs : (s.1 : Set I) = (fun k : ℕ ↦ (φ^[k]) b) '' Set.Iic m) :
    u s = (φ^[m]) b := by
  have hus_mem : u s ∈ (s.1 : Set I) := Finset.mem_coe.mpr (satisfiesP2_iff.mp hP2 s).1
  rw [hs] at hus_mem
  rcases hus_mem with ⟨k, hk_le, hk_eq⟩
  rw [Set.mem_Iic] at hk_le
  have hk_eq_m : k = m := by
    by_contra hne
    have hk_lt : k < m := lt_of_le_of_ne hk_le hne
    have hsucc_mem : φ (u s) ∈ (s.1 : Set I) := by
      rw [hs]
      refine ⟨k + 1, Set.mem_Iic.mpr (Nat.succ_le_of_lt hk_lt), ?_⟩
      dsimp only at hk_eq ⊢
      rw [Function.iterate_succ_apply', hk_eq]
    have hnot := (apply_u_notMem_of_satisfiesP1_of_infinite hP2.satisfiesP1 (hinf s)).2
    exact hnot (Finset.mem_coe.mp hsucc_mem)
  rw [← hk_eq, hk_eq_m]

/-- If `SatisfiesP2 φ G u` holds and `forwardOrbit φ (u s)` is infinite for every
`s : NonemptyFinset I`, then `u (NonemptyFinset.iterateRange φ b m) = (φ^[m]) b` for all `b : I`
and `m : ℕ`. -/
theorem u_image_range_iterate_eq {I : Type*} {φ : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I}
    (hP2 : SatisfiesP2 φ G u)
    (hinf : ∀ s : NonemptyFinset I, (forwardOrbit φ (u s)).Infinite)
    (b : I) (m : ℕ) :
    u (NonemptyFinset.iterateRange φ b m) = (φ^[m]) b :=
  u_orbitPrefix_eq_of_satisfiesP2_of_forall_infinite hP2 hinf b m
    (NonemptyFinset.iterateRange φ b m) (NonemptyFinset.coe_iterateRange φ b m)

end PredicatesP1AndP2

section SolutionToP1

/-- The finite orbit prefix `{(β^[k]) a | k ≤ orbitHitTime β a v}` from `a` up to the minimal
hitting time of `v` along the forward `β`-orbit of `a`. -/
noncomputable def orbitPrefix {I : Type*} (β : I → I) (a v : I) : Set I :=
  (fun k : ℕ ↦ (β^[k]) a) '' Set.Iic (orbitHitTime β a v)

/-- Definitional unfolding of `orbitPrefix`. -/
lemma orbitPrefix_def {I : Type*} (β : I → I) (a v : I) :
    orbitPrefix β a v = (fun k : ℕ ↦ (β^[k]) a) '' Set.Iic (orbitHitTime β a v) :=
  rfl

/-- Membership characterization for `orbitPrefix`. -/
@[simp, grind =]
lemma mem_orbitPrefix_iff {I : Type*} {β : I → I} {a v x : I} :
    x ∈ orbitPrefix β a v ↔ ∃ k ≤ orbitHitTime β a v, (β^[k]) a = x := by
  simp only [orbitPrefix_def, Set.mem_image, Set.mem_Iic]

/-- The starting point `a` always belongs to `orbitPrefix β a v`. -/
lemma self_mem_orbitPrefix {I : Type*} (β : I → I) (a v : I) :
    a ∈ orbitPrefix β a v :=
  mem_orbitPrefix_iff.mpr ⟨0, Nat.zero_le _, rfl⟩

/-- When `v ∈ forwardOrbit β a`, the target `v` belongs to `orbitPrefix β a v`. -/
theorem target_mem_orbitPrefix {I : Type*} {β : I → I} {a v : I}
    (hv : v ∈ forwardOrbit β a) :
    v ∈ orbitPrefix β a v :=
  mem_orbitPrefix_iff.mpr ⟨orbitHitTime β a v, le_rfl, iterate_orbitHitTime hv⟩

/-- Every `orbitPrefix β a v` is contained in `Dynamics.forwardOrbit β a`. -/
theorem orbitPrefix_subset_forwardOrbit {I : Type*} (β : I → I) (a v : I) :
    orbitPrefix β a v ⊆ forwardOrbit β a := by
  intro x hx
  rcases mem_orbitPrefix_iff.mp hx with ⟨k, _, rfl⟩
  exact iterate_mem_forwardOrbit β a k

/-- Every `orbitPrefix β a v` is a finite set. -/
theorem finite_orbitPrefix {I : Type*} (β : I → I) (a v : I) :
    (orbitPrefix β a v).Finite :=
  (Set.finite_Iic (orbitHitTime β a v)).image (fun k : ℕ ↦ (β^[k]) a)

/-- When `v ∈ forwardOrbit β a`, `β` maps `orbitPrefix β a v \ {v}` into `orbitPrefix β a v`. -/
theorem mapsTo_orbitPrefix_sdiff {I : Type*} {β : I → I} {a v : I}
    (hv : v ∈ forwardOrbit β a) :
    Set.MapsTo β (orbitPrefix β a v \ {v}) (orbitPrefix β a v) := by
  rintro x ⟨hx, hxv⟩
  rcases mem_orbitPrefix_iff.mp hx with ⟨k, hk_le, rfl⟩
  have hk_lt : k < orbitHitTime β a v := by
    refine lt_of_le_of_ne hk_le fun heq ↦ hxv ?_
    rw [Set.mem_singleton_iff, heq]
    exact iterate_orbitHitTime hv
  exact mem_orbitPrefix_iff.mpr
    ⟨k + 1, Nat.succ_le_of_lt hk_lt, Function.iterate_succ_apply' β k a⟩

/-- If `β` maps `S \ {v}` into `S`, `a ∈ S`, and `v ∈ forwardOrbit β a`, then
`orbitPrefix β a v ⊆ S`. -/
theorem orbitPrefix_subset_of_mapsTo_sdiff {I : Type*} {β : I → I} {S : Set I} {a v : I}
    (hmaps : Set.MapsTo β (S \ {v}) S) (ha : a ∈ S) (hv : v ∈ forwardOrbit β a) :
    orbitPrefix β a v ⊆ S := by
  have hnot_before : ∀ j < orbitHitTime β a v, (β^[j]) a ≠ v :=
    (le_orbitHitTime hv).mp le_rfl
  have hiter : ∀ k ≤ orbitHitTime β a v, (β^[k]) a ∈ S := by
    intro k
    induction k with
    | zero => intro _; exact ha
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      refine hmaps ⟨ih (Nat.le_of_succ_le hk), fun hmem ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hmem
      exact hnot_before k (Nat.lt_of_succ_le hk) hmem
  intro x hx
  rcases mem_orbitPrefix_iff.mp hx with ⟨k, hk, rfl⟩
  exact hiter k hk

private lemma mapsTo_union_forwardOrbit_orbitPrefix {I : Type*} {β : I → I}
    {A B : Finset I} {w : I} (hw : ∀ a ∈ B, w ∈ forwardOrbit β a) :
    Set.MapsTo β
      (((⋃ a ∈ A, forwardOrbit β a) ∪ (⋃ a ∈ B, orbitPrefix β a w)) \ {w})
      ((⋃ a ∈ A, forwardOrbit β a) ∪ (⋃ a ∈ B, orbitPrefix β a w)) := by
  rintro x ⟨hx, hxw⟩
  rcases hx with hxA | hxB
  · rcases Set.mem_iUnion₂.mp hxA with ⟨a, haA, hxa⟩
    exact Or.inl (Set.mem_biUnion haA (mapsTo_forwardOrbit β a hxa))
  · rcases Set.mem_iUnion₂.mp hxB with ⟨a, haB, hxa⟩
    exact Or.inr (Set.mem_biUnion haB (mapsTo_orbitPrefix_sdiff (hw a haB) ⟨hxa, hxw⟩))

private lemma satisfiesP1_at_of_coe_eq_union {I : Type*} {β : I → I}
    {s gs : NonemptyFinset I} {A B : Finset I} {w : I}
    (hB : B.Nonempty) (hw : ∀ a ∈ B, w ∈ forwardOrbit β a)
    (hs_cov : (s.1 : Set I) ⊆ (A : Set I) ∪ (B : Set I))
    (hGeq : (gs.1 : Set I) = (⋃ a ∈ A, forwardOrbit β a) ∪ (⋃ a ∈ B, orbitPrefix β a w)) :
    w ∈ gs.1 ∧ s.1 ⊆ gs.1 ∧ Set.MapsTo β ((gs.1 : Set I) \ {w}) gs.1 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a₀, ha₀⟩ := hB
    rw [← Finset.mem_coe, hGeq]
    exact Or.inr (Set.mem_biUnion ha₀ (target_mem_orbitPrefix (hw a₀ ha₀)))
  · rw [← Finset.coe_subset, hGeq]
    intro x hxs
    rcases hs_cov hxs with hxA | hxB
    · exact Or.inl (Set.mem_biUnion hxA (mem_forwardOrbit_self β x))
    · exact Or.inr (Set.mem_biUnion hxB (self_mem_orbitPrefix β x w))
  · rw [hGeq]
    exact mapsTo_union_forwardOrbit_orbitPrefix hw

/-- Structural characterization of `SatisfiesP1 β G v` in terms of three finite-seed maps
`H, Hbar, Htilde : NonemptyFinset I → Finset I` decomposing each `G s` into full finite forward
orbits over `Htilde s` together with finite orbit prefixes over either `H s` (up to
`orbitMeet β ⟨⟨H s, hH⟩, hdom⟩` when `G s` meets an infinite forward orbit) or `Hbar s` (up to
`v s` when all elements of `G s` have finite forward orbits). -/
theorem satisfiesP1_iff_exists_decomposition {I : Type*} (β : I → I)
    (G : NonemptyFinset I → NonemptyFinset I) (v : NonemptyFinset I → I) :
    SatisfiesP1 β G v ↔
      ∃ H Hbar Htilde : NonemptyFinset I → Finset I,
        ∀ s : NonemptyFinset I,
          (s.1 : Set I) ⊆ (H s : Set I) ∪ (Hbar s : Set I) ∪ (Htilde s : Set I) ∧
          (∀ a ∈ H s, (forwardOrbit β a).Infinite) ∧
          (∀ a ∈ Hbar s, (forwardOrbit β a).Finite) ∧
          (∀ a ∈ Htilde s, (forwardOrbit β a).Finite) ∧
          (((∃ z ∈ (G s).1, (forwardOrbit β z).Infinite) ∧
              ∃ hH : (H s).Nonempty,
              ∃ hdom : (⟨H s, hH⟩ : NonemptyFinset I) ∈ orbitIntersectionDomain β,
                Hbar s = ∅ ∧
                ((G s).1 : Set I) =
                  (⋃ a ∈ Htilde s, forwardOrbit β a) ∪
                    (⋃ a ∈ H s, orbitPrefix β a (orbitMeet β ⟨⟨H s, hH⟩, hdom⟩)) ∧
                v s = orbitMeet β ⟨⟨H s, hH⟩, hdom⟩) ∨
            ((∀ a ∈ (G s).1, (forwardOrbit β a).Finite) ∧
              H s = ∅ ∧
              (Hbar s).Nonempty ∧
              (∀ a ∈ Hbar s, v s ∈ forwardOrbit β a) ∧
              ((G s).1 : Set I) =
                (⋃ a ∈ Htilde s, forwardOrbit β a) ∪
                  (⋃ a ∈ Hbar s, orbitPrefix β a (v s)))) := by
  classical
  constructor
  · intro hP1
    let H : NonemptyFinset I → Finset I :=
      fun s ↦ (G s).1.filter (fun a ↦ (forwardOrbit β a).Infinite)
    let Hbar : NonemptyFinset I → Finset I :=
      fun s ↦ (G s).1.filter (fun a ↦ (forwardOrbit β a).Finite ∧ v s ∈ forwardOrbit β a)
    let Htilde : NonemptyFinset I → Finset I :=
      fun s ↦ (G s).1.filter (fun a ↦ (forwardOrbit β a).Finite ∧ v s ∉ forwardOrbit β a)
    refine ⟨H, Hbar, Htilde, fun s ↦ ?_⟩
    obtain ⟨hvG, hsG, hmaps⟩ := satisfiesP1_iff.mp hP1 s
    have hG_part : ∀ a ∈ (G s).1, a ∈ H s ∨ a ∈ Hbar s ∨ a ∈ Htilde s := by
      intro a haG
      by_cases hainf : (forwardOrbit β a).Infinite
      · exact Or.inl (Finset.mem_filter.mpr ⟨haG, hainf⟩)
      · rw [Set.not_infinite] at hainf
        by_cases hvoorb : v s ∈ forwardOrbit β a
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨haG, hainf, hvoorb⟩))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨haG, hainf, hvoorb⟩))
    have hs_cov : (s.1 : Set I) ⊆ (H s : Set I) ∪ (Hbar s : Set I) ∪ (Htilde s : Set I) := by
      intro x hxs
      rcases hG_part x (hsG hxs) with hxH | hxHbar | hxHtilde
      · exact Or.inl (Or.inl hxH)
      · exact Or.inl (Or.inr hxHbar)
      · exact Or.inr hxHtilde
    refine ⟨hs_cov,
      fun a ha ↦ (Finset.mem_filter.mp ha).2,
      fun a ha ↦ (Finset.mem_filter.mp ha).2.1,
      fun a ha ↦ (Finset.mem_filter.mp ha).2.1, ?_⟩
    by_cases hex : ∃ z ∈ (G s).1, (forwardOrbit β z).Infinite
    · refine Or.inl ⟨hex, ?_⟩
      obtain ⟨z, hzG, hzinf⟩ := hex
      have hH : (H s).Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hzG, hzinf⟩⟩
      have hv_in_H : ∀ b ∈ H s, v s ∈ forwardOrbit β b := by
        intro b hb
        obtain ⟨hbG, hbinf⟩ := Finset.mem_filter.mp hb
        exact (mem_forwardOrbit_of_satisfiesP1_of_infinite hP1 hbG hbinf).1
      have hdom : (⟨H s, hH⟩ : NonemptyFinset I) ∈ orbitIntersectionDomain β :=
        mem_orbitIntersectionDomain_iff.mpr ⟨v s, Set.mem_iInter₂.mpr hv_in_H⟩
      let w : I := orbitMeet β ⟨⟨H s, hH⟩, hdom⟩
      have hv_inf : (forwardOrbit β (v s)).Infinite :=
        (mem_forwardOrbit_of_satisfiesP1_of_infinite hP1 hzG hzinf).2
      have hv_mem_H : v s ∈ H s := Finset.mem_filter.mpr ⟨hvG, hv_inf⟩
      have hvw : v s ∈ forwardOrbit β w := by
        have heq := iInter_forwardOrbit_eq_forwardOrbit_orbitMeet ⟨H s, hH⟩ hdom
        exact heq ▸ Set.mem_iInter₂.mpr hv_in_H
      have hwv : w ∈ forwardOrbit β (v s) :=
        Set.mem_iInter₂.mp (orbitMeet_mem_iInter β ⟨⟨H s, hH⟩, hdom⟩) (v s) hv_mem_H
      have hv_eq_w : v s = orbitMeet β ⟨⟨H s, hH⟩, hdom⟩ := by
        rcases mem_forwardOrbit_iff.mp hvw with ⟨m, hm⟩
        rcases mem_forwardOrbit_iff.mp hwv with ⟨n, hn⟩
        have hw_inf : (forwardOrbit β w).Infinite :=
          forwardOrbit_infinite_of_mem_forwardOrbit hzinf
            (Set.mem_iInter₂.mp (orbitMeet_mem_iInter β ⟨⟨H s, hH⟩, hdom⟩) z
              (Finset.mem_filter.mpr ⟨hzG, hzinf⟩))
        have hinj : Function.Injective (fun k : ℕ ↦ (β^[k]) w) :=
          (forwardOrbit_infinite_iff_injective β w).mp hw_inf
        have hnm : n + m = 0 := hinj (by
          dsimp only
          rw [Function.iterate_add_apply, hm, hn, Function.iterate_zero_apply])
        have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_left hnm
        rw [← hm, hm0, Function.iterate_zero_apply]
      have hHbar_empty : Hbar s = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
        obtain ⟨_, hafin, hvoorb⟩ := Finset.mem_filter.mp ha
        have hvz : v s ∈ forwardOrbit β z :=
          (mem_forwardOrbit_of_satisfiesP1_of_infinite hP1 hzG hzinf).1
        exact (Set.disjoint_left.mp
          (disjoint_forwardOrbit_of_infinite_of_finite hzinf hafin) hvz) hvoorb
      refine ⟨hH, hdom, hHbar_empty, ?_, hv_eq_w⟩
      apply Set.Subset.antisymm
      · intro a haG
        rcases hG_part a haG with haH | haHbar | haHtilde
        · exact Or.inr (Set.mem_biUnion haH (self_mem_orbitPrefix β a w))
        · rw [hHbar_empty] at haHbar
          exact (Finset.notMem_empty a haHbar).elim
        · exact Or.inl (Set.mem_biUnion haHtilde (mem_forwardOrbit_self β a))
      · refine Set.union_subset ?_ ?_
        · refine Set.iUnion₂_subset fun a ha ↦ ?_
          obtain ⟨haG, _, hvnot⟩ := Finset.mem_filter.mp ha
          exact forwardOrbit_subset_of_mapsTo_sdiff_of_notMem hmaps
            (Finset.mem_coe.mpr haG) hvnot
        · refine Set.iUnion₂_subset fun a ha ↦ ?_
          obtain ⟨haG, _⟩ := Finset.mem_filter.mp ha
          rw [← hv_eq_w]
          exact orbitPrefix_subset_of_mapsTo_sdiff hmaps
            (Finset.mem_coe.mpr haG) (hv_in_H a ha)
    · push Not at hex
      have hall_fin : ∀ a ∈ (G s).1, (forwardOrbit β a).Finite := hex
      have hH_empty : H s = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
        obtain ⟨haG, hainf⟩ := Finset.mem_filter.mp ha
        exact hainf (hall_fin a haG)
      have hHbar_ne : (Hbar s).Nonempty :=
        ⟨v s, Finset.mem_filter.mpr ⟨hvG, hall_fin (v s) hvG, mem_forwardOrbit_self β (v s)⟩⟩
      refine Or.inr ⟨hall_fin, hH_empty, hHbar_ne,
        fun a ha ↦ (Finset.mem_filter.mp ha).2.2, ?_⟩
      apply Set.Subset.antisymm
      · intro a haG
        rcases hG_part a haG with haH | haHbar | haHtilde
        · rw [hH_empty] at haH
          exact (Finset.notMem_empty a haH).elim
        · exact Or.inr (Set.mem_biUnion haHbar (self_mem_orbitPrefix β a (v s)))
        · exact Or.inl (Set.mem_biUnion haHtilde (mem_forwardOrbit_self β a))
      · refine Set.union_subset ?_ ?_
        · refine Set.iUnion₂_subset fun a ha ↦ ?_
          obtain ⟨haG, _, hvnot⟩ := Finset.mem_filter.mp ha
          exact forwardOrbit_subset_of_mapsTo_sdiff_of_notMem hmaps
            (Finset.mem_coe.mpr haG) hvnot
        · refine Set.iUnion₂_subset fun a ha ↦ ?_
          obtain ⟨haG, _, hvoorb⟩ := Finset.mem_filter.mp ha
          exact orbitPrefix_subset_of_mapsTo_sdiff hmaps (Finset.mem_coe.mpr haG) hvoorb
  · rintro ⟨H, Hbar, Htilde, hspec⟩
    refine satisfiesP1_iff.mpr fun s ↦ ?_
    obtain ⟨hs_cov, _, _, _, hcases⟩ := hspec s
    rcases hcases with ⟨_, hH, hdom, hHbar_empty, hGeq, hv_eq⟩ |
      ⟨_, hH_empty, hHbar_ne, hv_orb, hGeq⟩
    · have hw_orb : ∀ a ∈ H s, orbitMeet β ⟨⟨H s, hH⟩, hdom⟩ ∈ forwardOrbit β a :=
        fun a ha ↦ Set.mem_iInter₂.mp (orbitMeet_mem_iInter β ⟨⟨H s, hH⟩, hdom⟩) a ha
      have hs_cov' : (s.1 : Set I) ⊆ (Htilde s : Set I) ∪ (H s : Set I) := by
        intro x hxs
        rcases hs_cov hxs with (hxH | hxHbar) | hxHtilde
        · exact Or.inr hxH
        · rw [hHbar_empty, Finset.coe_empty] at hxHbar
          exact hxHbar.elim
        · exact Or.inl hxHtilde
      rw [hv_eq]
      exact satisfiesP1_at_of_coe_eq_union hH hw_orb hs_cov' hGeq
    · have hs_cov' : (s.1 : Set I) ⊆ (Htilde s : Set I) ∪ (Hbar s : Set I) := by
        intro x hxs
        rcases hs_cov hxs with (hxH | hxHbar) | hxHtilde
        · rw [hH_empty, Finset.coe_empty] at hxH
          exact hxH.elim
        · exact Or.inr hxHbar
        · exact Or.inl hxHtilde
      exact satisfiesP1_at_of_coe_eq_union hHbar_ne hv_orb hs_cov' hGeq

/-- For any self-map `β : I → I`, there exist `G : NonemptyFinset I → NonemptyFinset I` and
`v : NonemptyFinset I → I` satisfying `SatisfiesP1 β G v` if and only if
`PairwiseInfiniteOrbitsIntersect β` holds. -/
theorem exists_satisfiesP1_iff_pairwiseInfiniteOrbitsIntersect {I : Type*} (β : I → I) :
    (∃ (G : NonemptyFinset I → NonemptyFinset I) (v : NonemptyFinset I → I),
      SatisfiesP1 β G v) ↔ PairwiseInfiniteOrbitsIntersect β := by
  classical
  constructor
  · rintro ⟨G, v, hP1⟩
    rw [pairwiseInfiniteOrbitsIntersect_iff_inter_nonempty]
    intro a b ha hb
    let s : NonemptyFinset I := NonemptyFinset.pair a b
    have hsG := (satisfiesP1_iff.mp hP1 s).2.1
    have haG : a ∈ (G s).1 := hsG (NonemptyFinset.mem_pair_iff.mpr (Or.inl rfl))
    have hbG : b ∈ (G s).1 := hsG (NonemptyFinset.mem_pair_iff.mpr (Or.inr rfl))
    exact ⟨v s, (mem_forwardOrbit_of_satisfiesP1_of_infinite hP1 haG ha).1,
      (mem_forwardOrbit_of_satisfiesP1_of_infinite hP1 hbG hb).1⟩
  · intro hPtilde
    have hex : ∀ s : NonemptyFinset I, ∃ (gs : NonemptyFinset I) (vs : I),
        vs ∈ gs.1 ∧ s.1 ⊆ gs.1 ∧ Set.MapsTo β ((gs.1 : Set I) \ {vs}) gs.1 := by
      intro s
      let H : Finset I := s.1.filter (fun a ↦ (forwardOrbit β a).Infinite)
      let Htilde : Finset I := s.1.filter (fun a ↦ (forwardOrbit β a).Finite)
      have hHtilde_fin : (⋃ a ∈ Htilde, forwardOrbit β a).Finite :=
        Htilde.finite_toSet.biUnion fun a ha ↦ (Finset.mem_filter.mp ha).2
      by_cases hH : H.Nonempty
      · have hH_inf : ∀ a ∈ H, (forwardOrbit β a).Infinite :=
          fun a ha ↦ (Finset.mem_filter.mp ha).2
        have hdom : (⟨H, hH⟩ : NonemptyFinset I) ∈ orbitIntersectionDomain β :=
          pairwiseInfiniteOrbitsIntersect_iff_subset_orbitIntersectionDomain.mp
            hPtilde ⟨H, hH⟩ hH_inf
        let w : I := orbitMeet β ⟨⟨H, hH⟩, hdom⟩
        have hw_orb : ∀ a ∈ H, w ∈ forwardOrbit β a :=
          fun a ha ↦ Set.mem_iInter₂.mp (orbitMeet_mem_iInter β ⟨⟨H, hH⟩, hdom⟩) a ha
        let S : Set I := (⋃ a ∈ Htilde, forwardOrbit β a) ∪ (⋃ a ∈ H, orbitPrefix β a w)
        have hS_fin : S.Finite :=
          hHtilde_fin.union (H.finite_toSet.biUnion fun a _ ↦ finite_orbitPrefix β a w)
        have hs_sub_S : (s.1 : Set I) ⊆ S := by
          intro x hxs
          by_cases hxinf : (forwardOrbit β x).Infinite
          · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxs, hxinf⟩)
              (self_mem_orbitPrefix β x w))
          · exact Or.inl (Set.mem_biUnion
              (Finset.mem_filter.mpr ⟨hxs, Set.not_infinite.mp hxinf⟩)
              (mem_forwardOrbit_self β x))
        obtain ⟨a₀, ha₀⟩ := hH
        have hw_mem_S : w ∈ S :=
          Or.inr (Set.mem_biUnion ha₀ (target_mem_orbitPrefix (hw_orb a₀ ha₀)))
        let gs : NonemptyFinset I := ⟨hS_fin.toFinset, ⟨w, hS_fin.mem_toFinset.mpr hw_mem_S⟩⟩
        refine ⟨gs, w, hS_fin.mem_toFinset.mpr hw_mem_S, ?_, ?_⟩
        · intro x hxs
          exact hS_fin.mem_toFinset.mpr (hs_sub_S hxs)
        · rw [Set.Finite.coe_toFinset]
          exact mapsTo_union_forwardOrbit_orbitPrefix hw_orb
      · rw [Finset.not_nonempty_iff_eq_empty] at hH
        let S : Set I := ⋃ a ∈ Htilde, forwardOrbit β a
        have hs_sub_S : (s.1 : Set I) ⊆ S := by
          intro x hxs
          have hxfin : (forwardOrbit β x).Finite := by
            by_contra hxinf
            have hxH : x ∈ H := Finset.mem_filter.mpr ⟨hxs, hxinf⟩
            rw [hH] at hxH
            exact Finset.notMem_empty x hxH
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxs, hxfin⟩) (mem_forwardOrbit_self β x)
        let vs : I := s.2.choose
        have hvs_mem_S : vs ∈ S := hs_sub_S s.2.choose_spec
        let gs : NonemptyFinset I :=
          ⟨hHtilde_fin.toFinset, ⟨vs, hHtilde_fin.mem_toFinset.mpr hvs_mem_S⟩⟩
        refine ⟨gs, vs, hHtilde_fin.mem_toFinset.mpr hvs_mem_S, ?_, ?_⟩
        · intro x hxs
          exact hHtilde_fin.mem_toFinset.mpr (hs_sub_S hxs)
        · rw [Set.Finite.coe_toFinset]
          rintro x ⟨hxS, _⟩
          rcases Set.mem_iUnion₂.mp hxS with ⟨a, ha, hxa⟩
          exact Set.mem_biUnion ha (mapsTo_forwardOrbit β a hxa)
    exact ⟨fun s ↦ (hex s).choose, fun s ↦ (hex s).choose_spec.choose,
      satisfiesP1_iff.mpr fun s ↦ (hex s).choose_spec.choose_spec⟩

end SolutionToP1

section SolutionToP2

/-- Structural characterization of `SatisfiesP2 β G v` refining
`satisfiesP1_iff_exists_decomposition` with the membership condition `v s ∈ s.1` in both
infinite-orbit and finite-orbit branches. -/
theorem satisfiesP2_iff_exists_decomposition {I : Type*} (β : I → I)
    (G : NonemptyFinset I → NonemptyFinset I) (v : NonemptyFinset I → I) :
    SatisfiesP2 β G v ↔
      ∃ H Hbar Htilde : NonemptyFinset I → Finset I,
        ∀ s : NonemptyFinset I,
          (s.1 : Set I) ⊆ (H s : Set I) ∪ (Hbar s : Set I) ∪ (Htilde s : Set I) ∧
          (∀ a ∈ H s, (forwardOrbit β a).Infinite) ∧
          (∀ a ∈ Hbar s, (forwardOrbit β a).Finite) ∧
          (∀ a ∈ Htilde s, (forwardOrbit β a).Finite) ∧
          (((∃ z ∈ (G s).1, (forwardOrbit β z).Infinite) ∧
              ∃ hH : (H s).Nonempty,
              ∃ hdom : (⟨H s, hH⟩ : NonemptyFinset I) ∈ orbitIntersectionDomain β,
                Hbar s = ∅ ∧
                ((G s).1 : Set I) =
                  (⋃ a ∈ Htilde s, forwardOrbit β a) ∪
                    (⋃ a ∈ H s, orbitPrefix β a (orbitMeet β ⟨⟨H s, hH⟩, hdom⟩)) ∧
                v s = orbitMeet β ⟨⟨H s, hH⟩, hdom⟩ ∧
                v s ∈ s.1) ∨
            ((∀ a ∈ (G s).1, (forwardOrbit β a).Finite) ∧
              H s = ∅ ∧
              (Hbar s).Nonempty ∧
              (∀ a ∈ Hbar s, v s ∈ forwardOrbit β a) ∧
              ((G s).1 : Set I) =
                (⋃ a ∈ Htilde s, forwardOrbit β a) ∪
                  (⋃ a ∈ Hbar s, orbitPrefix β a (v s)) ∧
              v s ∈ s.1)) := by
  rw [satisfiesP2_iff_satisfiesP1_and_mem, satisfiesP1_iff_exists_decomposition]
  constructor
  · rintro ⟨⟨H, Hbar, Htilde, hspec⟩, hmem⟩
    refine ⟨H, Hbar, Htilde, fun s ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, hcases⟩ := hspec s
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases hcases with ⟨hex, hH, hdom, hHbar, hGeq, hv⟩ | ⟨hall, hH, hHbar, hvoorb, hGeq⟩
    · exact Or.inl ⟨hex, hH, hdom, hHbar, hGeq, hv, hmem s⟩
    · exact Or.inr ⟨hall, hH, hHbar, hvoorb, hGeq, hmem s⟩
  · rintro ⟨H, Hbar, Htilde, hspec⟩
    refine ⟨⟨H, Hbar, Htilde, fun s ↦ ?_⟩, fun s ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4, hcases⟩ := hspec s
      refine ⟨h1, h2, h3, h4, ?_⟩
      rcases hcases with ⟨hex, hH, hdom, hHbar, hGeq, hv, _⟩ |
        ⟨hall, hH, hHbar, hvoorb, hGeq, _⟩
      · exact Or.inl ⟨hex, hH, hdom, hHbar, hGeq, hv⟩
      · exact Or.inr ⟨hall, hH, hHbar, hvoorb, hGeq⟩
    · rcases (hspec s).2.2.2.2 with ⟨_, _, _, _, _, _, hvs⟩ | ⟨_, _, _, _, _, hvs⟩ <;> exact hvs

/-- If `orbitIntersectionDomain β = Set.univ` and `orbitMeet β ⟨s, hs⟩ ∈ s.1` for every
`s : NonemptyFinset I`, then there exist `G : NonemptyFinset I → NonemptyFinset I` and
`v : NonemptyFinset I → I` satisfying `SatisfiesP2 β G v`. -/
theorem exists_satisfiesP2_of_orbitIntersectionDomain_eq_univ {I : Type*} {β : I → I}
    (hdom_univ : orbitIntersectionDomain β = Set.univ)
    (hmeet_mem : ∀ (s : NonemptyFinset I) (hs : s ∈ orbitIntersectionDomain β),
      orbitMeet β ⟨s, hs⟩ ∈ s.1) :
    ∃ (G : NonemptyFinset I → NonemptyFinset I) (v : NonemptyFinset I → I),
      SatisfiesP2 β G v := by
  classical
  have hex : ∀ s : NonemptyFinset I, ∃ (gs : NonemptyFinset I) (vs : I),
      vs ∈ s.1 ∧ s.1 ⊆ gs.1 ∧ Set.MapsTo β ((gs.1 : Set I) \ {vs}) gs.1 := by
    intro s
    have hs : s ∈ orbitIntersectionDomain β := hdom_univ ▸ Set.mem_univ s
    rcases mem_orbitIntersectionDomain_subset_infinite_or_finite hs with hinf | hfin
    · let vs : I := orbitMeet β ⟨s, hs⟩
      have hvs_mem : vs ∈ s.1 := hmeet_mem s hs
      have hvs_orb : ∀ a ∈ s.1, vs ∈ forwardOrbit β a :=
        fun a ha ↦ Set.mem_iInter₂.mp (orbitMeet_mem_iInter β ⟨s, hs⟩) a ha
      let S : Set I := ⋃ a ∈ s.1, orbitPrefix β a vs
      have hS_fin : S.Finite :=
        s.1.finite_toSet.biUnion fun a _ ↦ finite_orbitPrefix β a vs
      have hs_sub_S : (s.1 : Set I) ⊆ S :=
        fun a ha ↦ Set.mem_biUnion ha (self_mem_orbitPrefix β a vs)
      let gs : NonemptyFinset I :=
        ⟨hS_fin.toFinset, ⟨vs, hS_fin.mem_toFinset.mpr (hs_sub_S hvs_mem)⟩⟩
      refine ⟨gs, vs, hvs_mem, fun a ha ↦ hS_fin.mem_toFinset.mpr (hs_sub_S ha), ?_⟩
      rw [Set.Finite.coe_toFinset]
      rintro x ⟨hxS, hxv⟩
      rcases Set.mem_iUnion₂.mp hxS with ⟨a, ha, hxa⟩
      exact Set.mem_biUnion ha (mapsTo_orbitPrefix_sdiff (hvs_orb a ha) ⟨hxa, hxv⟩)
    · let vs : I := s.2.choose
      have hvs_mem : vs ∈ s.1 := s.2.choose_spec
      let S : Set I := ⋃ a ∈ s.1, forwardOrbit β a
      have hS_fin : S.Finite := s.1.finite_toSet.biUnion hfin
      have hs_sub_S : (s.1 : Set I) ⊆ S :=
        fun a ha ↦ Set.mem_biUnion ha (mem_forwardOrbit_self β a)
      let gs : NonemptyFinset I :=
        ⟨hS_fin.toFinset, ⟨vs, hS_fin.mem_toFinset.mpr (hs_sub_S hvs_mem)⟩⟩
      refine ⟨gs, vs, hvs_mem, fun a ha ↦ hS_fin.mem_toFinset.mpr (hs_sub_S ha), ?_⟩
      rw [Set.Finite.coe_toFinset]
      rintro x ⟨hxS, _⟩
      rcases Set.mem_iUnion₂.mp hxS with ⟨a, ha, hxa⟩
      exact Set.mem_biUnion ha (mapsTo_forwardOrbit β a hxa)
  exact ⟨fun s ↦ (hex s).choose, fun s ↦ (hex s).choose_spec.choose,
    satisfiesP2_iff.mpr fun s ↦ (hex s).choose_spec.choose_spec⟩

private lemma nat_succ_iterate_apply (k a : ℕ) : (Nat.succ^[k]) a = a + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.succ_eq_add_one, add_assoc]

private lemma mem_forwardOrbit_succ_iff {a x : ℕ} :
    x ∈ forwardOrbit Nat.succ a ↔ a ≤ x := by
  rw [mem_forwardOrbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [nat_succ_iterate_apply]
    exact Nat.le_add_right a k
  · intro hle
    exact ⟨x - a, by rw [nat_succ_iterate_apply, Nat.add_sub_cancel' hle]⟩

private lemma forwardOrbit_succ_infinite (a : ℕ) :
    (forwardOrbit Nat.succ a).Infinite := by
  refine (forwardOrbit_infinite_iff_injective Nat.succ a).mpr fun m n hmn ↦ ?_
  dsimp only at hmn
  rw [nat_succ_iterate_apply, nat_succ_iterate_apply] at hmn
  omega

/-- Every nonempty finite subset of `ℕ` belongs to `orbitIntersectionDomain Nat.succ`. -/
theorem orbitIntersectionDomain_succ_eq_univ :
    orbitIntersectionDomain Nat.succ = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ mem_orbitIntersectionDomain_iff.mpr ?_
  refine ⟨s.1.max' s.2, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
  exact mem_forwardOrbit_succ_iff.mpr (Finset.le_max' s.1 a ha)

/-- For every `s : NonemptyFinset ℕ` and `hs : s ∈ orbitIntersectionDomain Nat.succ`, the nearest
joint-orbit intersection point `orbitMeet Nat.succ ⟨s, hs⟩` equals `s.1.max' s.2`. -/
theorem orbitMeet_succ_eq_max' (s : NonemptyFinset ℕ)
    (hs : s ∈ orbitIntersectionDomain Nat.succ) :
    orbitMeet Nat.succ ⟨s, hs⟩ = s.1.max' s.2 := by
  refine orbitMeet_eq_of_isOrbitMeetMinimizer_of_forall_infinite ⟨s, hs⟩
    (fun a _ ↦ forwardOrbit_succ_infinite a) ?_
  refine isOrbitMeetMinimizer_iff.mpr ⟨?_, fun w hw ↦ ?_⟩
  · exact Set.mem_iInter₂.mpr fun a ha ↦ mem_forwardOrbit_succ_iff.mpr (Finset.le_max' s.1 a ha)
  · have hmw : s.1.max' s.2 ≤ w :=
      mem_forwardOrbit_succ_iff.mp
        (Set.mem_iInter₂.mp hw (s.1.max' s.2) (Finset.max'_mem s.1 s.2))
    rw [orbitHitTimeSum_def, orbitHitTimeSum_def]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ham : a ≤ s.1.max' s.2 := Finset.le_max' s.1 a ha
    have hhit_m : orbitHitTime Nat.succ a (s.1.max' s.2) ≤ s.1.max' s.2 - a :=
      orbitHitTime_le (by rw [nat_succ_iterate_apply, Nat.add_sub_cancel' ham])
    have hwa : w ∈ forwardOrbit Nat.succ a := Set.mem_iInter₂.mp hw a ha
    have hiter_w : a + orbitHitTime Nat.succ a w = w := by
      simpa only [nat_succ_iterate_apply] using iterate_orbitHitTime hwa
    omega

/-- Explicit closed-interval witness on `(ℕ, Nat.succ)`: assigning to each `s : NonemptyFinset ℕ`
the interval `[min s, max s]` and endpoint `max s` satisfies `SatisfiesP2`. -/
theorem satisfiesP2_succ_icc :
    SatisfiesP2 Nat.succ
      (fun s ↦ (NatInterval.icc (s.1.min' s.2) (s.1.max' s.2)
        (Finset.min'_le s.1 _ (Finset.max'_mem s.1 s.2))).toNonemptyFinset)
      (fun s ↦ s.1.max' s.2) := by
  refine satisfiesP2_iff.mpr fun s ↦ ⟨Finset.max'_mem s.1 s.2, ?_, ?_⟩
  · intro x hx
    rw [NatInterval.toNonemptyFinset_val, NatInterval.icc_val, Finset.mem_Icc]
    exact ⟨Finset.min'_le s.1 x hx, Finset.le_max' s.1 x hx⟩
  · rintro x ⟨hxG, hxmax⟩
    rw [NatInterval.toNonemptyFinset_val, NatInterval.icc_val, Finset.mem_coe,
      Finset.mem_Icc] at hxG ⊢
    rw [Set.mem_singleton_iff] at hxmax
    omega

/-- Non-degenerate infinite-system witness: `(ℕ, Nat.succ)` satisfies the joint-intersection
hypotheses of `exists_satisfiesP2_of_orbitIntersectionDomain_eq_univ` and hence admits
`(G, v)` satisfying `SatisfiesP2 Nat.succ G v`. -/
theorem exists_satisfiesP2_succ :
    ∃ (G : NonemptyFinset ℕ → NonemptyFinset ℕ) (v : NonemptyFinset ℕ → ℕ),
      SatisfiesP2 Nat.succ G v :=
  exists_satisfiesP2_of_orbitIntersectionDomain_eq_univ orbitIntersectionDomain_succ_eq_univ
    fun s hs ↦ orbitMeet_succ_eq_max' s hs ▸ Finset.max'_mem s.1 s.2

end SolutionToP2

end Papers.arxiv_2210_11412
