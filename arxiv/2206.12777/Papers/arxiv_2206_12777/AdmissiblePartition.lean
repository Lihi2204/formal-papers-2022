module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12777.Switching

/-!
# Admissible Six-Partitions, Graphic Three-Way Switching, Theorem 3.6, and Figure 1

Graphic structural characterization of three-way switching via admissible six-partitions
$V(M) = \bigcup_{i=0}^5 V_{\omega^i}$, equivalence with algebraic edge-wise three-way switching,
Theorem 3.6 (cospectrality under graphic three-way switching), and a concrete 12-vertex realization
of Figure 1, adapted from Section 3 of Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian
adjacency matrices of mixed multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.SixPartition`, `Papers.arxiv_2206_12777.SixPartition.toFun`,
  `Papers.arxiv_2206_12777.sixPartitionOfFun`: six-part partitions of a vertex set indexed by
  `Fin 6` (corresponding to $\omega^i \in \mathfrak{W}$) and their bijection with vertex labelings
  into `sixthRootsSubgroup`.
* `Papers.arxiv_2206_12777.MixedMultigraph.IsAdmissiblePartition`,
  `Papers.arxiv_2206_12777.MixedMultigraph.isAdmissiblePartition_iff`,
  `Papers.arxiv_2206_12777.MixedMultigraph.isAdmissiblePartition_sixPartitionOfFun_iff`:
  admissible six-partitions and their equivalence with existence of a three-way switched mixed
  multigraph.
* `Papers.arxiv_2206_12777.MixedMultigraph.partitionSwitch`,
  `Papers.arxiv_2206_12777.MixedMultigraph.areThreeWaySwitching_partitionSwitch`,
  `Papers.arxiv_2206_12777.MixedMultigraph.areThreeWaySwitching_iff_exists_partitionSwitch`:
  graphic three-way switching via rules `(1)`–`(3)` and full equivalence with
  `AreThreeWaySwitching`.
* `MixedMultigraph.areCospectral_partitionSwitch`: Theorem 3.6, cospectrality of graphic
  three-way switching.
* `Papers.arxiv_2206_12777.Fig1Edge`, `Papers.arxiv_2206_12777.fig1MixedGraph`,
  `Papers.arxiv_2206_12777.fig1Partition`,
  `Papers.arxiv_2206_12777.fig1Partition_isAdmissible`: concrete 12-vertex realization of
  Figure 1 with verified edge transformations and cospectrality.

## Source correspondence

* Section 3 (lines 431–442, 608–610): `SixPartition`, `SixPartition.toFun`, `sixPartitionOfFun`,
  `MixedMultigraph.IsAdmissiblePartition`, `MixedMultigraph.isAdmissiblePartition_iff`,
  `MixedMultigraph.isAdmissiblePartition_sixPartitionOfFun_iff`.
* Section 3 (lines 444, 571–576): `MixedMultigraph.partitionSwitch`,
  `MixedMultigraph.areThreeWaySwitching_partitionSwitch`,
  `MixedMultigraph.areThreeWaySwitching_iff_exists_partitionSwitch`.
* Section 3, Theorem 3.6 `\label{COS}` (lines 578–585):
  `MixedMultigraph.areCospectral_partitionSwitch`.
* Section 3, Figure 1 `\label{f1}` (lines 445–568): `Fig1Edge`, `fig1MixedGraph`,
  `fig1Partition`, `fig1Partition_isAdmissible`, `fig1MixedGraph_partitionSwitch_edges`,
  `fig1MixedGraph_areCospectral_partitionSwitch`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set Function
open scoped Graph

universe u v

/-! ### Private Algebraic Helpers for `Fin 6` Indexing of $\mathfrak{W}$ -/

private theorem sixthRootOmega_pow_val_add (i k : Fin 6) :
    sixthRootOmega ^ ((i + k : Fin 6) : ℕ) =
      sixthRootOmega ^ (i : ℕ) * sixthRootOmega ^ (k : ℕ) := by
  have hmod : ((i + k : Fin 6) : ℕ) = ((i : ℕ) + (k : ℕ)) % 6 := rfl
  rw [hmod, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod ((i : ℕ) + (k : ℕ)) 6]
  rw [pow_add, pow_mul, sixthRootOmega_pow_six, one_pow, one_mul]

private theorem coe_inv_mul_finSixEquivSixthRootsSubgroup (i k : Fin 6) :
    ((finSixEquivSixthRootsSubgroup i : ℂˣ) : ℂ)⁻¹ *
        ((finSixEquivSixthRootsSubgroup (i + k) : ℂˣ) : ℂ) =
      sixthRootOmega ^ (k : ℕ) := by
  rw [coe_finSixEquivSixthRootsSubgroup_apply, coe_finSixEquivSixthRootsSubgroup_apply,
    sixthRootOmega_pow_val_add, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ sixthRootOmega_ne_zero), one_mul]

private theorem one_ne_sixthRootOmega : (1 : ℂ) ≠ sixthRootOmega := fun h ↦ by
  simpa using (sixthRootOmega_sector_eq_iff (p₁ := 1) (q₁ := 0) (r₁ := 0)
    (p₂ := 0) (q₂ := 1) (r₂ := 0) (Or.inl rfl) (Or.inr rfl)).mp (by simpa using h)

private theorem sixthRootOmega_ne_star_sixthRootOmega : sixthRootOmega ≠ star sixthRootOmega :=
  fun h ↦ by
    simpa using (sixthRootOmega_sector_eq_iff (p₁ := 0) (q₁ := 1) (r₁ := 0)
      (p₂ := 0) (q₂ := 0) (r₂ := 1) (Or.inr rfl) (Or.inl rfl)).mp (by simpa using h)

private theorem edgeWeight_eq_omega_iff {α : Type u} {β : Type v} {M : MixedMultigraph α β}
    {e : β} {u v : α} (h : M.underlyingGraph.IsLink e u v) :
    M.edgeWeight e u v = sixthRootOmega ↔ M.isArc e u v := by
  refine ⟨fun hw ↦ ?_, M.edgeWeight_of_isArc⟩
  rcases M.isLink_trichotomy h with hu | hf | hb
  · rw [M.edgeWeight_of_isUndir hu] at hw
    exact absurd hw one_ne_sixthRootOmega
  · exact hf
  · rw [M.edgeWeight_of_isArc_rev hb] at hw
    exact absurd hw.symm sixthRootOmega_ne_star_sixthRootOmega

/-! ### Six-Partitions Indexed by `Fin 6` -/

/-- A partition of a set `V` into six (possibly empty) pairwise disjoint parts indexed by `Fin 6`,
corresponding to $V_1, V_\omega, V_{\omega^2}, V_{\omega^3}, V_{\omega^4}, V_{\omega^5}$. -/
structure SixPartition {α : Type u} (V : Set α) where
  /-- The part $V_{\omega^i}$ associated with index `i : Fin 6`. -/
  part : Fin 6 → Set α
  /-- Every part is a subset of `V`. -/
  subset : ∀ i : Fin 6, part i ⊆ V
  /-- The union of the six parts equals `V`. -/
  union_eq : (⋃ i : Fin 6, part i) = V
  /-- Distinct parts are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on part)

namespace SixPartition

variable {α : Type u} {V : Set α}

@[ext]
theorem ext {P₁ P₂ : SixPartition V} (h : ∀ i : Fin 6, P₁.part i = P₂.part i) : P₁ = P₂ := by
  cases P₁
  cases P₂
  have hp : _ = _ := funext h
  cases hp
  rfl

/-- Any element belonging to a part of `P` lies in `V`. -/
theorem mem_of_mem_part (P : SixPartition V) {i : Fin 6} {x : α} (hx : x ∈ P.part i) : x ∈ V :=
  P.subset i hx

/-- Membership in two parts of a six-partition forces the part indices to coincide. -/
theorem eq_of_mem_part (P : SixPartition V) {i j : Fin 6} {x : α}
    (hi : x ∈ P.part i) (hj : x ∈ P.part j) : i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hi hj

/-- Every element of `V` lies in a unique part of `P`. -/
theorem exists_mem (P : SixPartition V) {x : α} (hx : x ∈ V) : ∃! i : Fin 6, x ∈ P.part i := by
  rw [← P.union_eq, Set.mem_iUnion] at hx
  rcases hx with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj ↦ P.eq_of_mem_part hj hi⟩

/-- The vertex labeling $f : \alpha \to \mathfrak{W}$ associated with a six-partition `P`,
sending $x \in V_{\omega^i}$ to $\omega^i$ and elements outside `V` to `1`. -/
noncomputable def toFun (P : SixPartition V) (x : α) : sixthRootsSubgroup :=
  @dite _ (x ∈ V) (Classical.propDecidable _)
    (fun hx ↦ finSixEquivSixthRootsSubgroup (P.exists_mem hx).choose)
    (fun _ ↦ 1)

theorem toFun_def (P : SixPartition V) (x : α) :
    P.toFun x =
      @dite _ (x ∈ V) (Classical.propDecidable _)
        (fun hx ↦ finSixEquivSixthRootsSubgroup (P.exists_mem hx).choose)
        (fun _ ↦ 1) := by
  rfl

/-- On each part `P.part i`, `P.toFun` equals `finSixEquivSixthRootsSubgroup i`. -/
theorem toFun_of_mem_part (P : SixPartition V) {i : Fin 6} {x : α} (hx : x ∈ P.part i) :
    P.toFun x = finSixEquivSixthRootsSubgroup i := by
  have hxV : x ∈ V := P.mem_of_mem_part hx
  rw [toFun_def, dite_eq_left hxV]
  exact congrArg finSixEquivSixthRootsSubgroup
    (P.eq_of_mem_part (P.exists_mem hxV).choose_spec.1 hx)

/-- Outside `V`, `P.toFun` defaults to `1`. -/
theorem toFun_of_not_mem (P : SixPartition V) {x : α} (hx : x ∉ V) : P.toFun x = 1 := by
  rw [toFun_def, dite_eq_right hx]

/-- For `x ∈ V`, `P.toFun x = finSixEquivSixthRootsSubgroup i` iff `x ∈ P.part i`. -/
theorem toFun_mem_part_iff (P : SixPartition V) {x : α} (hx : x ∈ V) (i : Fin 6) :
    P.toFun x = finSixEquivSixthRootsSubgroup i ↔ x ∈ P.part i := by
  refine ⟨fun hf ↦ ?_, P.toFun_of_mem_part⟩
  rcases P.exists_mem hx with ⟨j, hj, _⟩
  rw [P.toFun_of_mem_part hj] at hf
  exact finSixEquivSixthRootsSubgroup.injective hf ▸ hj

end SixPartition

/-- The six-partition of `V` induced by a vertex labeling `f : α → sixthRootsSubgroup`,
defined by $V_{\omega^i} = \{v \in V \mid f(v) = \omega^i\}$. -/
noncomputable def sixPartitionOfFun {α : Type u} (V : Set α)
    (f : α → sixthRootsSubgroup) : SixPartition V where
  part i := {v ∈ V | f v = finSixEquivSixthRootsSubgroup i}
  subset _ _ hv := hv.1
  union_eq := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := finSixEquivSixthRootsSubgroup.surjective (f x)
    exact ⟨i, hx, hi.symm⟩
  pairwise_disjoint := by
    intro i j hij
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij (finSixEquivSixthRootsSubgroup.injective (hi.2.symm.trans hj.2))

@[simp, grind =]
theorem mem_sixPartitionOfFun_part_iff {α : Type u} (V : Set α)
    (f : α → sixthRootsSubgroup) (i : Fin 6) (x : α) :
    x ∈ (sixPartitionOfFun V f).part i ↔ x ∈ V ∧ f x = finSixEquivSixthRootsSubgroup i := by
  rfl

/-- Recovering a six-partition from its associated labeling `P.toFun`. -/
@[simp]
theorem sixPartitionOfFun_toFun {α : Type u} {V : Set α} (P : SixPartition V) :
    sixPartitionOfFun V P.toFun = P := by
  ext i x
  simp only [mem_sixPartitionOfFun_part_iff]
  exact ⟨fun ⟨hxV, hf⟩ ↦ (P.toFun_mem_part_iff hxV i).mp hf,
    fun hx ↦ ⟨P.mem_of_mem_part hx, P.toFun_of_mem_part hx⟩⟩

/-- Recovering a vertex labeling `f` on `V` from the induced six-partition. -/
@[simp]
theorem toFun_sixPartitionOfFun {α : Type u} (V : Set α) (f : α → sixthRootsSubgroup)
    {x : α} (hx : x ∈ V) :
    (sixPartitionOfFun V f).toFun x = f x := by
  obtain ⟨i, hi⟩ := finSixEquivSixthRootsSubgroup.surjective (f x)
  rw [(sixPartitionOfFun V f).toFun_of_mem_part (i := i) ⟨hx, hi.symm⟩, hi]

/-! ### Admissible Six-Partitions and Graphic Three-Way Switching -/

namespace MixedMultigraph

section AdmissiblePartition

variable {α : Type u} {β : Type v}

/-- A six-partition `P` of `M.vertexSet` is admissible when:
1. no arcs are directed from $V_{\omega^i}$ to $V_{\omega^{i+1}}$;
2. no edges (undirected or directed) join $V_{\omega^i}$ and $V_{\omega^{i+3}}$;
3. every edge between $V_{\omega^i}$ and $V_{\omega^{i+4}}$ is an arc directed from
   $V_{\omega^i}$ to $V_{\omega^{i+4}}$. -/
def IsAdmissiblePartition (M : MixedMultigraph α β) (P : SixPartition M.vertexSet) : Prop :=
  (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 1) → ¬ M.isArc e u v) ∧
  (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 3) →
    ¬ M.underlyingGraph.IsLink e u v) ∧
  (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 4) →
    M.underlyingGraph.IsLink e u v → M.isArc e u v)

theorem isAdmissiblePartition_def (M : MixedMultigraph α β) (P : SixPartition M.vertexSet) :
    M.IsAdmissiblePartition P ↔
      (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 1) → ¬ M.isArc e u v) ∧
      (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 3) →
        ¬ M.underlyingGraph.IsLink e u v) ∧
      (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 4) →
        M.underlyingGraph.IsLink e u v → M.isArc e u v) :=
  Iff.rfl

/-- Unfolded characterization of `IsAdmissiblePartition`. -/
theorem isAdmissiblePartition_iff (M : MixedMultigraph α β) (P : SixPartition M.vertexSet) :
    M.IsAdmissiblePartition P ↔
      (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 1) → ¬ M.isArc e u v) ∧
      (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 3) →
        ¬ M.underlyingGraph.IsLink e u v) ∧
      (∀ i : Fin 6, ∀ ⦃e : β⦄ ⦃u v : α⦄, u ∈ P.part i → v ∈ P.part (i + 4) →
        M.underlyingGraph.IsLink e u v → M.isArc e u v) :=
  Iff.rfl

private def partitionSwitchArc (M : MixedMultigraph α β) (P : SixPartition M.vertexSet)
    (e : β) (u v : α) : Prop :=
  ∃ i : Fin 6, u ∈ P.part i ∧
    ((v ∈ P.part i ∧ M.isArc e u v) ∨
     (v ∈ P.part (i + 1) ∧ M.isUndir e u v) ∨
     (v ∈ P.part (i + 2) ∧ M.isArc e v u))

private theorem partitionSwitchArc_isLink (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {e : β} {u v : α} (h : partitionSwitchArc M P e u v) :
    M.underlyingGraph.IsLink e u v := by
  rcases h with ⟨_, _, ⟨_, harc⟩ | ⟨_, hund⟩ | ⟨_, hrev⟩⟩
  · exact M.isArc_isLink harc
  · exact ((M.isUndir_iff e u v).mp hund).1
  · exact (M.isArc_isLink hrev).symm

private theorem partitionSwitchArc_part_diff (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {i j : Fin 6} {e : β} {u v : α}
    (hu : u ∈ P.part i) (hv : v ∈ P.part j) (h : partitionSwitchArc M P e u v) :
    (j = i ∧ M.isArc e u v) ∨ (j = i + 1 ∧ M.isUndir e u v) ∨ (j = i + 2 ∧ M.isArc e v u) := by
  rcases h with ⟨k, huk, ⟨hvk, ha⟩ | ⟨hvk, hu'⟩ | ⟨hvk, hr⟩⟩
  · rcases P.eq_of_mem_part huk hu with rfl
    exact Or.inl ⟨P.eq_of_mem_part hv hvk, ha⟩
  · rcases P.eq_of_mem_part huk hu with rfl
    exact Or.inr (Or.inl ⟨P.eq_of_mem_part hv hvk, hu'⟩)
  · rcases P.eq_of_mem_part huk hu with rfl
    exact Or.inr (Or.inr ⟨P.eq_of_mem_part hv hvk, hr⟩)

private theorem fin6_ne_add {k : Fin 6} (hk : k ≠ 0) (i : Fin 6) : i ≠ i + k := by
  fin_cases i <;> fin_cases k <;> simp_all

private theorem fin6_add_ne_add {k₁ k₂ : Fin 6} (hk : k₁ ≠ k₂) (i : Fin 6) : i + k₁ ≠ i + k₂ := by
  fin_cases i <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all

private theorem fin6_add_cycle_contra {i j : Fin 6}
    (h : ((j = i + 1 ∨ j = i + 2) ∧ i = j) ∨
         ((j = i ∨ j = i + 1 ∨ j = i + 2) ∧ (i = j + 1 ∨ i = j + 2))) : False := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

private theorem partitionSwitchArc_no_digon (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {e₁ e₂ : β} {u v : α}
    (h₁ : partitionSwitchArc M P e₁ u v) (h₂ : partitionSwitchArc M P e₂ v u) : False := by
  obtain ⟨i, hu, _⟩ :=
    P.exists_mem (M.vertexSet_def.symm ▸ (partitionSwitchArc_isLink M P h₁).left_mem)
  obtain ⟨j, hv, _⟩ :=
    P.exists_mem (M.vertexSet_def.symm ▸ (partitionSwitchArc_isLink M P h₁).right_mem)
  have h1' := partitionSwitchArc_part_diff M P hu hv h₁
  have h2' := partitionSwitchArc_part_diff M P hv hu h₂
  rcases h1' with ⟨h1, ha₁⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases h2' with ⟨h2, ha₂⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
  · subst h1; exact M.no_digon ha₁ ha₂
  · exact fin6_add_cycle_contra (Or.inr ⟨Or.inl h1, Or.inl h2⟩)
  · exact fin6_add_cycle_contra (Or.inr ⟨Or.inl h1, Or.inr h2⟩)
  · exact fin6_add_cycle_contra (Or.inl ⟨Or.inl h1, h2⟩)
  · exact fin6_add_cycle_contra (Or.inr ⟨Or.inr (Or.inl h1), Or.inl h2⟩)
  · exact fin6_add_cycle_contra (Or.inr ⟨Or.inr (Or.inl h1), Or.inr h2⟩)
  · exact fin6_add_cycle_contra (Or.inl ⟨Or.inr h1, h2⟩)
  · exact fin6_add_cycle_contra (Or.inr ⟨Or.inr (Or.inr h1), Or.inl h2⟩)
  · exact fin6_add_cycle_contra (Or.inr ⟨Or.inr (Or.inr h1), Or.inr h2⟩)

/-- Graphic three-way switching of `M` with respect to a six-partition `P`, obtained by:
1. replacing each undirected edge between $V_{\omega^i}$ and $V_{\omega^{i+1}}$ with an arc
   $V_{\omega^i} \to V_{\omega^{i+1}}$;
2. replacing each arc $V_{\omega^i} \to V_{\omega^{i+5}}$ with an undirected edge;
3. reversing all arcs $V_{\omega^i} \to V_{\omega^{i+4}}$ to $V_{\omega^{i+4}} \to V_{\omega^i}$.
-/
def partitionSwitch (M : MixedMultigraph α β) (P : SixPartition M.vertexSet) :
    MixedMultigraph α β where
  underlyingGraph := M.underlyingGraph
  isArc := partitionSwitchArc M P
  loopless := M.loopless
  isArc_isLink _ _ _ h := partitionSwitchArc_isLink M P h
  no_digon _ _ _ _ h₁ h₂ := partitionSwitchArc_no_digon M P h₁ h₂

@[simp, grind =]
theorem partitionSwitch_underlyingGraph (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) :
    (M.partitionSwitch P).underlyingGraph = M.underlyingGraph := by
  rfl

@[grind =]
theorem partitionSwitch_vertexSet (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) :
    (M.partitionSwitch P).vertexSet = M.vertexSet := by
  rw [vertexSet_def, vertexSet_def, partitionSwitch_underlyingGraph]

theorem partitionSwitch_isArc_iff (M : MixedMultigraph α β) (P : SixPartition M.vertexSet)
    (e : β) (u v : α) :
    (M.partitionSwitch P).isArc e u v ↔
      ∃ i : Fin 6, u ∈ P.part i ∧
        ((v ∈ P.part i ∧ M.isArc e u v) ∨
         (v ∈ P.part (i + 1) ∧ M.isUndir e u v) ∨
         (v ∈ P.part (i + 2) ∧ M.isArc e v u)) := by
  rfl

/-- Intra-part undirected edges remain undirected after `partitionSwitch`. -/
theorem partitionSwitch_isUndir_of_same_part (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {i : Fin 6} {e : β} {u v : α}
    (hu : u ∈ P.part i) (hv : v ∈ P.part i) (h : M.isUndir e u v) :
    (M.partitionSwitch P).isUndir e u v := by
  rw [isUndir_iff, mem_arcSet_iff]
  refine ⟨((M.isUndir_iff e u v).mp h).1, ?_⟩
  rintro ⟨x, y, hxy⟩
  have hlink : M.underlyingGraph.IsLink e x y := (M.partitionSwitch P).isArc_isLink hxy
  rcases ((M.isUndir_iff e u v).mp h).1.eq_and_eq_or_eq_and_eq hlink with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases partitionSwitchArc_part_diff M P hu hv hxy with ⟨_, ha⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact M.isUndir_not_isArc h u v ha
    · exact absurd h' (fin6_ne_add (by decide) i)
    · exact absurd h' (fin6_ne_add (by decide) i)
  · rcases partitionSwitchArc_part_diff M P hv hu hxy with ⟨_, ha⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact M.isUndir_not_isArc h v u ha
    · exact absurd h' (fin6_ne_add (by decide) i)
    · exact absurd h' (fin6_ne_add (by decide) i)

/-- Intra-part directed arcs retain their orientation after `partitionSwitch`. -/
theorem partitionSwitch_isArc_of_same_part (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {i : Fin 6} {e : β} {u v : α}
    (hu : u ∈ P.part i) (hv : v ∈ P.part i) (h : M.isArc e u v) :
    (M.partitionSwitch P).isArc e u v :=
  ⟨i, hu, Or.inl ⟨hv, h⟩⟩

/-- Graphic rule (1): each undirected edge between $V_{\omega^i}$ and $V_{\omega^{i+1}}$ becomes
an arc directed from $V_{\omega^i}$ to $V_{\omega^{i+1}}$. -/
theorem partitionSwitch_isArc_of_undir_add_one (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {i : Fin 6} {e : β} {u v : α}
    (hu : u ∈ P.part i) (hv : v ∈ P.part (i + 1)) (h : M.isUndir e u v) :
    (M.partitionSwitch P).isArc e u v :=
  ⟨i, hu, Or.inr (Or.inl ⟨hv, h⟩)⟩

/-- Graphic rule (2): each arc directed from $V_{\omega^i}$ to $V_{\omega^{i+5}}$ becomes an
undirected edge. -/
theorem partitionSwitch_isUndir_of_arc_add_five (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {i : Fin 6} {e : β} {u v : α}
    (hu : u ∈ P.part i) (hv : v ∈ P.part (i + 5)) (h : M.isArc e u v) :
    (M.partitionSwitch P).isUndir e u v := by
  rw [isUndir_iff, mem_arcSet_iff]
  refine ⟨M.isArc_isLink h, ?_⟩
  rintro ⟨x, y, hxy⟩
  have hlink : M.underlyingGraph.IsLink e x y := (M.partitionSwitch P).isArc_isLink hxy
  rcases (M.isArc_isLink h).eq_and_eq_or_eq_and_eq hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases partitionSwitchArc_part_diff M P hu hv hxy with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact absurd h'.symm (fin6_ne_add (by decide) i)
    · exact absurd h' (fin6_add_ne_add (by decide) i)
    · exact absurd h' (fin6_add_ne_add (by decide) i)
  · rcases partitionSwitchArc_part_diff M P hv hu hxy with ⟨h', _⟩ | ⟨_, hund⟩ | ⟨h', _⟩
    · exact absurd h' (fin6_ne_add (by decide) i)
    · exact M.isUndir_not_isArc hund u v h
    · rw [add_assoc] at h'
      exact absurd h' (fin6_ne_add (by decide) i)

/-- Graphic rule (3): each arc directed from $V_{\omega^i}$ to $V_{\omega^{i+4}}$ reverses to an
arc directed from $V_{\omega^{i+4}}$ to $V_{\omega^i}$. -/
theorem partitionSwitch_isArc_rev_of_arc_add_four (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) {i : Fin 6} {e : β} {u v : α}
    (hu : u ∈ P.part i) (hv : v ∈ P.part (i + 4)) (h : M.isArc e u v) :
    (M.partitionSwitch P).isArc e v u := by
  refine ⟨i + 4, hv, Or.inr (Or.inr ⟨?_, h⟩)⟩
  have hi42 : i + 4 + 2 = i := by fin_cases i <;> decide
  simpa only [hi42] using hu

/-- On every link of an admissible six-partition `P`, graphic switching `M.partitionSwitch P`
transforms edge weights by conjugation with `P.toFun`. -/
theorem partitionSwitch_edgeWeight (M : MixedMultigraph α β) (P : SixPartition M.vertexSet)
    (hP : M.IsAdmissiblePartition P) {e : β} {u v : α} (hlink : M.underlyingGraph.IsLink e u v) :
    ((P.toFun u : ℂˣ) : ℂ)⁻¹ * M.edgeWeight e u v * ((P.toFun v : ℂˣ) : ℂ) =
      (M.partitionSwitch P).edgeWeight e u v := by
  obtain ⟨i, hu, _⟩ := P.exists_mem (M.vertexSet_def.symm ▸ hlink.left_mem)
  obtain ⟨j, hv, _⟩ := P.exists_mem (M.vertexSet_def.symm ▸ hlink.right_mem)
  obtain ⟨k, hj_eq⟩ : ∃ k : Fin 6, i + k = j := ⟨j - i, add_sub_cancel i j⟩
  have hvk : v ∈ P.part (i + k) := hj_eq ▸ hv
  have hscale :
      ((P.toFun u : ℂˣ) : ℂ)⁻¹ * M.edgeWeight e u v * ((P.toFun v : ℂˣ) : ℂ) =
        sixthRootOmega ^ (k : ℕ) * M.edgeWeight e u v := by
    rw [P.toFun_of_mem_part hu, P.toFun_of_mem_part hvk]
    calc
      ((finSixEquivSixthRootsSubgroup i : ℂˣ) : ℂ)⁻¹ * M.edgeWeight e u v *
          ((finSixEquivSixthRootsSubgroup (i + k) : ℂˣ) : ℂ)
          = (((finSixEquivSixthRootsSubgroup i : ℂˣ) : ℂ)⁻¹ *
              ((finSixEquivSixthRootsSubgroup (i + k) : ℂˣ) : ℂ)) * M.edgeWeight e u v := by ring
      _ = sixthRootOmega ^ (k : ℕ) * M.edgeWeight e u v := by
          rw [coe_inv_mul_finSixEquivSixthRootsSubgroup]
  rw [hscale]
  fin_cases k
  · simp only [Fin.zero_eta, add_zero] at hvk
    simp only [pow_zero, one_mul]
    rcases M.isLink_trichotomy hlink with hund | hf | hb
    · rw [M.edgeWeight_of_isUndir hund,
        (M.partitionSwitch P).edgeWeight_of_isUndir
          (M.partitionSwitch_isUndir_of_same_part P hu hvk hund)]
    · rw [M.edgeWeight_of_isArc hf,
        (M.partitionSwitch P).edgeWeight_of_isArc
          (M.partitionSwitch_isArc_of_same_part P hu hvk hf)]
    · rw [M.edgeWeight_of_isArc_rev hb,
        (M.partitionSwitch P).edgeWeight_of_isArc_rev
          (M.partitionSwitch_isArc_of_same_part P hvk hu hb)]
  · simp only [Fin.mk_one, pow_one] at hvk ⊢
    rcases M.isLink_trichotomy hlink with hund | hf | hb
    · rw [M.edgeWeight_of_isUndir hund, mul_one,
        (M.partitionSwitch P).edgeWeight_of_isArc
          (M.partitionSwitch_isArc_of_undir_add_one P hu hvk hund)]
    · exact absurd hf (hP.1 i hu hvk)
    · have hu5 : u ∈ P.part ((i + 1) + 5) := by
        have h15 : i + 1 + 5 = i := by fin_cases i <;> decide
        simpa only [h15] using hu
      rw [M.edgeWeight_of_isArc_rev hb, sixthRootOmega_mul_star,
        (M.partitionSwitch P).edgeWeight_of_isUndir
          ((M.partitionSwitch P).isUndir_symm
            (M.partitionSwitch_isUndir_of_arc_add_five P hvk hu5 hb))]
  · have hu4 : u ∈ P.part ((i + 2) + 4) := by
      have h24 : i + 2 + 4 = i := by fin_cases i <;> decide
      simpa only [h24] using hu
    have hb : M.isArc e v u := hP.2.2 (i + 2) hvk hu4 hlink.symm
    have hsq : sixthRootOmega ^ (2 : ℕ) * star sixthRootOmega = sixthRootOmega := by
      calc
        sixthRootOmega ^ (2 : ℕ) * star sixthRootOmega
            = sixthRootOmega * (sixthRootOmega * star sixthRootOmega) := by ring
        _ = sixthRootOmega := by rw [sixthRootOmega_mul_star, mul_one]
    rw [M.edgeWeight_of_isArc_rev hb]
    change sixthRootOmega ^ (2 : ℕ) * star sixthRootOmega = _
    rw [hsq, (M.partitionSwitch P).edgeWeight_of_isArc
      (M.partitionSwitch_isArc_rev_of_arc_add_four P hvk hu4 hb)]
  · exact absurd hlink (hP.2.1 i hu hvk)
  · have hf : M.isArc e u v := hP.2.2 i hu hvk hlink
    have hfive : sixthRootOmega ^ (4 : ℕ) * sixthRootOmega = star sixthRootOmega := by
      calc
        sixthRootOmega ^ (4 : ℕ) * sixthRootOmega = sixthRootOmega ^ 5 := by ring
        _ = star sixthRootOmega := sixthRootOmega_pow_five
    rw [M.edgeWeight_of_isArc hf]
    change sixthRootOmega ^ (4 : ℕ) * sixthRootOmega = _
    rw [hfive, (M.partitionSwitch P).edgeWeight_of_isArc_rev
      (M.partitionSwitch_isArc_rev_of_arc_add_four P hu hvk hf)]
  · have hu1 : u ∈ P.part ((i + 5) + 1) := by
      have h51 : i + 5 + 1 = i := by fin_cases i <;> decide
      simpa only [h51] using hu
    rcases M.isLink_trichotomy hlink with hund | hf | hb
    · rw [M.edgeWeight_of_isUndir hund, mul_one]
      change sixthRootOmega ^ (5 : ℕ) = _
      rw [sixthRootOmega_pow_five, (M.partitionSwitch P).edgeWeight_of_isArc_rev
        (M.partitionSwitch_isArc_of_undir_add_one P hvk hu1 (M.isUndir_symm hund))]
    · rw [M.edgeWeight_of_isArc hf]
      change sixthRootOmega ^ (5 : ℕ) * sixthRootOmega = _
      rw [sixthRootOmega_pow_five, star_mul_sixthRootOmega,
        (M.partitionSwitch P).edgeWeight_of_isUndir
          (M.partitionSwitch_isUndir_of_arc_add_five P hu hvk hf)]
    · exact absurd hb (hP.1 (i + 5) hvk hu1)

/-- Graphic three-way switching with respect to an admissible six-partition is an edge-wise
three-way switching (witnessed by `P.toFun`). -/
theorem areThreeWaySwitching_partitionSwitch (M : MixedMultigraph α β)
    (P : SixPartition M.vertexSet) (hP : M.IsAdmissiblePartition P) :
    M.AreThreeWaySwitching (M.partitionSwitch P) :=
  (areThreeWaySwitching_def _ _).mpr
    ⟨rfl, P.toFun, fun _ _ _ hlink ↦ M.partitionSwitch_edgeWeight P hP hlink⟩

/-- A six-partition induced by a vertex labeling `f : α → sixthRootsSubgroup` is admissible if and
only if there exists a mixed multigraph `M'` on the same underlying graph whose edge weights arise
from `M` by conjugating with `f`. -/
theorem isAdmissiblePartition_sixPartitionOfFun_iff (M : MixedMultigraph α β)
    (f : α → sixthRootsSubgroup) :
    M.IsAdmissiblePartition (sixPartitionOfFun M.vertexSet f) ↔
      ∃ M' : MixedMultigraph α β,
        M'.underlyingGraph = M.underlyingGraph ∧
        ∀ ⦃e : β⦄ ⦃u v : α⦄, M.underlyingGraph.IsLink e u v →
          ((f u : ℂˣ) : ℂ)⁻¹ * M.edgeWeight e u v * ((f v : ℂˣ) : ℂ) = M'.edgeWeight e u v := by
  refine ⟨fun hP ↦ ⟨M.partitionSwitch (sixPartitionOfFun M.vertexSet f), rfl, ?_⟩, ?_⟩
  · intro e u v hlink
    have hsw := M.partitionSwitch_edgeWeight (sixPartitionOfFun M.vertexSet f) hP hlink
    rw [toFun_sixPartitionOfFun M.vertexSet f (M.vertexSet_def.symm ▸ hlink.left_mem),
      toFun_sixPartitionOfFun M.vertexSet f (M.vertexSet_def.symm ▸ hlink.right_mem)] at hsw
    exact hsw
  · rintro ⟨M', hg, hf⟩
    have hrot : ∀ (i k : Fin 6) ⦃e : β⦄ ⦃u v : α⦄,
        u ∈ (sixPartitionOfFun M.vertexSet f).part i →
        v ∈ (sixPartitionOfFun M.vertexSet f).part (i + k) →
        M.underlyingGraph.IsLink e u v →
        sixthRootOmega ^ (k : ℕ) * M.edgeWeight e u v = M'.edgeWeight e u v := by
      intro i k e u v hu hv hlink
      have h1 := hf hlink
      rw [hu.2, hv.2] at h1
      calc
        sixthRootOmega ^ (k : ℕ) * M.edgeWeight e u v
            = (((finSixEquivSixthRootsSubgroup i : ℂˣ) : ℂ)⁻¹ *
                ((finSixEquivSixthRootsSubgroup (i + k) : ℂˣ) : ℂ)) * M.edgeWeight e u v := by
              rw [coe_inv_mul_finSixEquivSixthRootsSubgroup]
        _ = ((finSixEquivSixthRootsSubgroup i : ℂˣ) : ℂ)⁻¹ * M.edgeWeight e u v *
              ((finSixEquivSixthRootsSubgroup (i + k) : ℂˣ) : ℂ) := by ring
        _ = M'.edgeWeight e u v := h1
    refine ⟨?_, ?_, ?_⟩
    · intro i e u v hu hv harc
      have hlink := M.isArc_isLink harc
      have halpha := (sixthRootOmega_pow_mul_edgeWeight_alphabet_iff 1
        (M.edgeWeight_mem_alphabet hlink)
        (M'.edgeWeight_mem_alphabet (hg.symm ▸ hlink))).mp (hrot i 1 hu hv hlink)
      rw [M.edgeWeight_of_isArc harc] at halpha
      rcases halpha with ⟨h, _⟩ | ⟨h, _⟩
      · exact one_ne_sixthRootOmega h.symm
      · exact sixthRootOmega_ne_star_sixthRootOmega h
    · intro i e u v hu hv hlink
      exact (sixthRootOmega_pow_mul_edgeWeight_alphabet_iff 3
        (M.edgeWeight_mem_alphabet hlink)
        (M'.edgeWeight_mem_alphabet (hg.symm ▸ hlink))).mp (hrot i 3 hu hv hlink)
    · intro i e u v hu hv hlink
      have halpha := (sixthRootOmega_pow_mul_edgeWeight_alphabet_iff 4
        (M.edgeWeight_mem_alphabet hlink)
        (M'.edgeWeight_mem_alphabet (hg.symm ▸ hlink))).mp (hrot i 4 hu hv hlink)
      exact (edgeWeight_eq_omega_iff hlink).mp halpha.1

/-- Equivalence between algebraic edge-wise three-way switching (`AreThreeWaySwitching`) and
graphic three-way switching with respect to an admissible six-partition (`partitionSwitch`). -/
theorem areThreeWaySwitching_iff_exists_partitionSwitch (M M' : MixedMultigraph α β) :
    M.AreThreeWaySwitching M' ↔
      ∃ P : SixPartition M.vertexSet, M.IsAdmissiblePartition P ∧ M' = M.partitionSwitch P := by
  refine ⟨fun hsw ↦ ?_, fun ⟨P, hP, hM'⟩ ↦ hM' ▸ M.areThreeWaySwitching_partitionSwitch P hP⟩
  rcases (areThreeWaySwitching_def _ _).mp hsw with ⟨hg, f, hf⟩
  let P := sixPartitionOfFun M.vertexSet f
  have hP : M.IsAdmissiblePartition P :=
    (M.isAdmissiblePartition_sixPartitionOfFun_iff f).mpr ⟨M', hg.symm, hf⟩
  refine ⟨P, hP, MixedMultigraph.ext_of_underlyingGraph_eq hg.symm fun e u v ↦ ?_⟩
  by_cases hlink : M.underlyingGraph.IsLink e u v
  · have hlink' : M'.underlyingGraph.IsLink e u v := hg ▸ hlink
    have hlinkP : (M.partitionSwitch P).underlyingGraph.IsLink e u v := hlink
    have heq : M'.edgeWeight e u v = (M.partitionSwitch P).edgeWeight e u v := by
      have hswP := M.partitionSwitch_edgeWeight P hP hlink
      rw [toFun_sixPartitionOfFun M.vertexSet f (M.vertexSet_def.symm ▸ hlink.left_mem),
        toFun_sixPartitionOfFun M.vertexSet f (M.vertexSet_def.symm ▸ hlink.right_mem)] at hswP
      exact (hf hlink).symm.trans hswP
    rw [← edgeWeight_eq_omega_iff hlink', ← edgeWeight_eq_omega_iff hlinkP, heq]
  · refine iff_of_false (fun h ↦ hlink (hg.symm ▸ M'.isArc_isLink h))
      (fun h ↦ hlink ((M.partitionSwitch P).isArc_isLink h))

scoped instance instFinitePartitionSwitchVertexSet (M : MixedMultigraph α β) [Finite M.vertexSet]
    (P : SixPartition M.vertexSet) : Finite (M.partitionSwitch P).vertexSet :=
  M.partitionSwitch_vertexSet P ▸ ‹Finite M.vertexSet›

/-- Theorem 3.6: If `P` is an admissible six-partition of a finite-vertex mixed
multigraph `M`, then the graphic three-way switched mixed multigraph `M.partitionSwitch P` is
cospectral with `M`. -/
theorem areCospectral_partitionSwitch (M : MixedMultigraph α β) [Finite M.vertexSet]
    (P : SixPartition M.vertexSet) (hP : M.IsAdmissiblePartition P) :
    M.AreCospectral (M.partitionSwitch P) :=
  (M.areThreeWaySwitching_partitionSwitch P hP).areCospectral

end AdmissiblePartition

end MixedMultigraph

/-! ### Concrete 12-Vertex Realization of Figure 1 -/

section Figure1

open scoped MixedMultigraph

/-- Edge labels for the 12-vertex prototype of Figure 1: for each part index `i : Fin 6`,
an intra-part undirected edge, an intra-part directed arc, an adjacent undirected edge between
$V_{\omega^i}$ and $V_{\omega^{i+1}}$, an adjacent directed arc from $V_{\omega^{i+1}}$ to
$V_{\omega^i}$, and a diagonal directed arc from $V_{\omega^i}$ to $V_{\omega^{i+4}}$. -/
inductive Fig1Edge : Type
  | intraUndir (i : Fin 6)
  | intraArc (i : Fin 6)
  | adjUndir (i : Fin 6)
  | adjArc (i : Fin 6)
  | diagArc (i : Fin 6)
  deriving DecidableEq

private def fig1Ends : Fig1Edge → (Fin 6 × Fin 2) × (Fin 6 × Fin 2)
  | .intraUndir i => ((i, 0), (i, 1))
  | .intraArc i => ((i, 0), (i, 1))
  | .adjUndir i => ((i, 0), (i + 1, 0))
  | .adjArc i => ((i + 1, 0), (i, 0))
  | .diagArc i => ((i, 0), (i + 4, 0))

private theorem fig1Ends_ne (e : Fig1Edge) : (fig1Ends e).1 ≠ (fig1Ends e).2 := by
  cases e with
  | intraUndir i | intraArc i | adjUndir i | adjArc i | diagArc i =>
    fin_cases i <;> decide

private def fig1IsLink (e : Fig1Edge) (u v : Fin 6 × Fin 2) : Prop :=
  (u = (fig1Ends e).1 ∧ v = (fig1Ends e).2) ∨ (u = (fig1Ends e).2 ∧ v = (fig1Ends e).1)

/-- Underlying 12-vertex loopless multigraph on `Fin 6 × Fin 2` for Figure 1. -/
def fig1UnderlyingGraph : Graph (Fin 6 × Fin 2) Fig1Edge where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := fig1IsLink
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fig1IsLink]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(fig1Ends e).1, (fig1Ends e).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private theorem fig1UnderlyingGraph_loopless : fig1UnderlyingGraph.Loopless where
  not_isLoopAt e x h := by
    have hl : fig1IsLink e x x := (Graph.isLink_self_iff).mp h
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fig1Ends_ne e (h1.symm.trans h2)
    · exact fig1Ends_ne e (h2.symm.trans h1)

private def fig1IsArc : Fig1Edge → Fin 6 × Fin 2 → Fin 6 × Fin 2 → Prop
  | .intraArc i, u, v => u = (i, 0) ∧ v = (i, 1)
  | .adjArc i, u, v => u = (i + 1, 0) ∧ v = (i, 0)
  | .diagArc i, u, v => u = (i, 0) ∧ v = (i + 4, 0)
  | .intraUndir _, _, _ => False
  | .adjUndir _, _, _ => False

private theorem fig1IsArc_no_digon {e₁ e₂ : Fig1Edge} {u v : Fin 6 × Fin 2}
    (h₁ : fig1IsArc e₁ u v) (h₂ : fig1IsArc e₂ v u) : False := by
  cases e₁ with
  | intraUndir _ | adjUndir _ => exact h₁
  | intraArc i =>
    rcases h₁ with ⟨rfl, rfl⟩
    cases e₂ with
    | intraUndir _ | adjUndir _ => exact h₂
    | intraArc j | adjArc j | diagArc j =>
      rcases h₂ with ⟨h21, h22⟩
      revert i j h21 h22; decide
  | adjArc i =>
    rcases h₁ with ⟨rfl, rfl⟩
    cases e₂ with
    | intraUndir _ | adjUndir _ => exact h₂
    | intraArc j | adjArc j | diagArc j =>
      rcases h₂ with ⟨h21, h22⟩
      revert i j h21 h22; decide
  | diagArc i =>
    rcases h₁ with ⟨rfl, rfl⟩
    cases e₂ with
    | intraUndir _ | adjUndir _ => exact h₂
    | intraArc j | adjArc j | diagArc j =>
      rcases h₂ with ⟨h21, h22⟩
      revert i j h21 h22; decide

/-- Concrete 12-vertex mixed multigraph realizing the top hexagon of Figure 1: every part
$V_{\omega^i}$ contains two vertices `(i, 0)` and `(i, 1)` joined by both an undirected edge and an
arc, every adjacent pair $(V_{\omega^i}, V_{\omega^{i+1}})$ has an undirected edge and an arc
$V_{\omega^{i+1}} \to V_{\omega^i}$, every diagonal pair $(V_{\omega^i}, V_{\omega^{i+4}})$ has
an arc $V_{\omega^i} \to V_{\omega^{i+4}}$, and opposite pairs $(V_{\omega^i}, V_{\omega^{i+3}})$
have no edges. -/
def fig1MixedGraph : MixedMultigraph (Fin 6 × Fin 2) Fig1Edge where
  underlyingGraph := fig1UnderlyingGraph
  isArc := fig1IsArc
  loopless := fig1UnderlyingGraph_loopless
  isArc_isLink e u v h := by
    cases e with
    | intraUndir _ | adjUndir _ => exact h.elim
    | intraArc _ | adjArc _ | diagArc _ => exact Or.inl h
  no_digon _ _ _ _ h₁ h₂ := fig1IsArc_no_digon h₁ h₂

theorem fig1MixedGraph_vertexSet : fig1MixedGraph.vertexSet = Set.univ := by
  rw [MixedMultigraph.vertexSet_def]
  rfl

/-- The Figure 1 prototype has order $12$. -/
theorem fig1MixedGraph_order : fig1MixedGraph.order = 12 := by
  rw [MixedMultigraph.order_def, fig1MixedGraph_vertexSet, Set.ncard_univ, Nat.card_prod,
    Nat.card_fin, Nat.card_fin]

/-- The canonical six-partition of `fig1MixedGraph.vertexSet` assigning `(i, b)` to $V_{\omega^i}$.
-/
def fig1Partition : SixPartition fig1MixedGraph.vertexSet where
  part i := {v : Fin 6 × Fin 2 | v.1 = i}
  subset _ _ _ := by rw [fig1MixedGraph_vertexSet]; exact Set.mem_univ _
  union_eq := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, fig1MixedGraph_vertexSet, Set.mem_univ, iff_true]
    exact ⟨v.1, rfl⟩
  pairwise_disjoint := by
    intro i j hij
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro v hi hj
    exact hij (hi.symm.trans hj)

@[simp, grind =]
theorem mem_fig1Partition_part_iff (i : Fin 6) (v : Fin 6 × Fin 2) :
    v ∈ fig1Partition.part i ↔ v.1 = i := by
  rfl

/-- The canonical six-partition `fig1Partition` is admissible for `fig1MixedGraph`. -/
theorem fig1Partition_isAdmissible : fig1MixedGraph.IsAdmissiblePartition fig1Partition := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e u v hu hv harc
    rw [mem_fig1Partition_part_iff] at hu hv
    cases e with
    | intraUndir _ | adjUndir _ => exact harc
    | intraArc j | adjArc j | diagArc j =>
      rcases harc with ⟨rfl, rfl⟩
      revert i j hu hv; decide
  · intro i e u v hu hv hlink
    rw [mem_fig1Partition_part_iff] at hu hv
    cases e with
    | intraUndir j | intraArc j | adjUndir j | adjArc j | diagArc j =>
      rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp only [fig1Ends] at hu hv; revert i j hu hv; decide)
  · intro i e u v hu hv hlink
    rw [mem_fig1Partition_part_iff] at hu hv
    cases e with
    | intraUndir j | intraArc j | adjUndir j | adjArc j =>
      rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp only [fig1Ends] at hu hv; exfalso; revert i j hu hv; decide)
    | diagArc j =>
      rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · dsimp only [fig1Ends] at hu hv
        exfalso
        revert i j hu hv; decide

/-- Verification of every edge class in the bottom hexagon of Figure 1 after applying graphic
three-way switching `fig1MixedGraph.partitionSwitch fig1Partition`. -/
theorem fig1MixedGraph_partitionSwitch_edges (i : Fin 6) :
    (fig1MixedGraph.partitionSwitch fig1Partition).isUndir (.intraUndir i) (i, 0) (i, 1) ∧
    (fig1MixedGraph.partitionSwitch fig1Partition).isArc (.intraArc i) (i, 0) (i, 1) ∧
    (fig1MixedGraph.partitionSwitch fig1Partition).isArc (.adjUndir i) (i, 0) (i + 1, 0) ∧
    (fig1MixedGraph.partitionSwitch fig1Partition).isUndir (.adjArc i) (i + 1, 0) (i, 0) ∧
    (fig1MixedGraph.partitionSwitch fig1Partition).isArc (.diagArc i) (i + 4, 0) (i, 0) := by
  have hIU : fig1MixedGraph.isUndir (.intraUndir i) (i, 0) (i, 1) := by
    rw [MixedMultigraph.isUndir_iff, MixedMultigraph.mem_arcSet_iff]
    exact ⟨Or.inl ⟨rfl, rfl⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hIA : fig1MixedGraph.isArc (.intraArc i) (i, 0) (i, 1) := ⟨rfl, rfl⟩
  have hAU : fig1MixedGraph.isUndir (.adjUndir i) (i, 0) (i + 1, 0) := by
    rw [MixedMultigraph.isUndir_iff, MixedMultigraph.mem_arcSet_iff]
    exact ⟨Or.inl ⟨rfl, rfl⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hAA : fig1MixedGraph.isArc (.adjArc i) (i + 1, 0) (i, 0) := ⟨rfl, rfl⟩
  have hDA : fig1MixedGraph.isArc (.diagArc i) (i, 0) (i + 4, 0) := ⟨rfl, rfl⟩
  have hi0 : (i, (0 : Fin 2)) ∈ fig1Partition.part i := (mem_fig1Partition_part_iff _ _).mpr rfl
  have hi1 : (i, (1 : Fin 2)) ∈ fig1Partition.part i := (mem_fig1Partition_part_iff _ _).mpr rfl
  have hi_add1 : (i + 1, (0 : Fin 2)) ∈ fig1Partition.part (i + 1) :=
    (mem_fig1Partition_part_iff _ _).mpr rfl
  have hi_add4 : (i + 4, (0 : Fin 2)) ∈ fig1Partition.part (i + 4) :=
    (mem_fig1Partition_part_iff _ _).mpr rfl
  have hi5 : (i, (0 : Fin 2)) ∈ fig1Partition.part ((i + 1) + 5) := by
    rw [mem_fig1Partition_part_iff]
    fin_cases i <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fig1MixedGraph.partitionSwitch_isUndir_of_same_part fig1Partition hi0 hi1 hIU
  · exact fig1MixedGraph.partitionSwitch_isArc_of_same_part fig1Partition hi0 hi1 hIA
  · exact fig1MixedGraph.partitionSwitch_isArc_of_undir_add_one fig1Partition hi0 hi_add1 hAU
  · exact fig1MixedGraph.partitionSwitch_isUndir_of_arc_add_five fig1Partition hi_add1 hi5 hAA
  · exact fig1MixedGraph.partitionSwitch_isArc_rev_of_arc_add_four fig1Partition hi0 hi_add4 hDA

/-- The switched Figure 1 mixed multigraph is strictly distinct from the original `fig1MixedGraph`.
-/
theorem fig1MixedGraph_ne_partitionSwitch :
    fig1MixedGraph ≠ fig1MixedGraph.partitionSwitch fig1Partition := by
  intro heq
  have harc : (fig1MixedGraph.partitionSwitch fig1Partition).isArc (.adjUndir 0) (0, 0) (1, 0) :=
    (fig1MixedGraph_partitionSwitch_edges 0).2.2.1
  rw [← heq] at harc
  exact harc

/-- By Theorem 3.6, the top and bottom mixed multigraphs of Figure 1 are cospectral. -/
theorem fig1MixedGraph_areCospectral_partitionSwitch :
    fig1MixedGraph.AreCospectral (fig1MixedGraph.partitionSwitch fig1Partition) :=
  fig1MixedGraph.areCospectral_partitionSwitch fig1Partition fig1Partition_isAdmissible

end Figure1

end Papers.arxiv_2206_12777
