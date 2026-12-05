module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2211_16058.Tiling

/-!
# Induced Bipartite Graph, Iterative Leaves Removal, and Finite-Degree Reduction

Graph-theoretic framework, iterative leaves removal, Borel measurability, edge-counting identities,
and finite-degree tiling representative reduction (`lemFinDegTile`) for Etkind & Lev, *Functions
tiling simultaneously with two arithmetic progressions* (`arXiv:2211.16058`), Section 7
(Subsections 7.1–7.4).

## Main declarations

- Induced graph & degrees: `inducedGraph`, `inducedLeftVerts`, `inducedRightVerts`,
  `inducedLeftDeg`, `inducedRightDeg`, `inducedLeftDegSet`, `inducedRightDegSet`,
  `inducedLeftLeaves`, `inducedRightLeaves`, `inducedLeftStars`, `inducedRightStars`,
  `FiniteDegrees`, `finiteDegrees_iff_cosets_finite`, `finiteDegrees_iff_int_fibers_finite`,
  `edgePair_injective`.
- Leaves removal & jumps: `removeLeftLeaves`, `removeRightLeaves`, `iterRemoveLeaves`,
  `removedLeavesLeft`, `removedLeavesLeft_def`, `removedLeavesLeft_even`,
  `removedLeavesLeft_odd`, `removedLeavesRight`, `removedLeavesRight_def`,
  `removedLeavesRight_even`, `removedLeavesRight_odd`, `removedLeaves`, `removedLeaves_def`,
  `removedLeaves_even`, `removedLeaves_odd`, `jumpVertsLeft`, `jumpVertsLeft_def`,
  `jumpVertsLeft_even`, `jumpVertsLeft_odd`, `jumpVertsRight`, `jumpVertsRight_def`,
  `jumpVertsRight_even`, `jumpVertsRight_odd`, `jumpSet`, `jumpSet_def`, `jumpSet_even`,
  `jumpSet_odd`, `inducedLeftVerts_removeLeftLeaves`, `inducedRightVerts_removeLeftLeaves`,
  `inducedRightVerts_removeRightLeaves`, `inducedLeftVerts_removeRightLeaves`,
  `iterRemoveLeaves_antitone`, `inducedGraph_iterRemoveLeaves_succ_adj_iff`.
- Measurability & tiling representative: `mesLem`, `mesLemRN`, `mesLemRN_left`, `mesLemRN_right`,
  `volume_inter_preimage_inducedLeftDegSet`, `volume_inter_preimage_inducedRightDegSet`,
  `lemFinDegTile`.

## Source correspondence

- , , , : `inducedGraph`,
  `inducedLeftVerts`, `inducedRightVerts`, `inducedLeftDeg`, `inducedRightDeg`,
  `inducedLeftDegSet`, `inducedRightDegSet`, `inducedLeftLeaves`, `inducedRightLeaves`,
  `inducedLeftStars`, `inducedRightStars`, `FiniteDegrees`, `edgePair_injective`,
  `inducedLeftStars_eq_diff`, `inducedRightStars_eq_diff`
- , , , ,
  : `removeLeftLeaves`, `removeRightLeaves`, `iterRemoveLeaves`,
  `removedLeaves`, `inducedLeftVerts_removeLeftLeaves`, `inducedRightVerts_removeLeftLeaves`,
  `inducedRightVerts_removeRightLeaves`, `inducedLeftVerts_removeRightLeaves`,
  `iterRemoveLeaves_antitone`, `inducedGraph_iterRemoveLeaves_succ_adj_iff`
- , , , ,
  : `mesLem`, `mesLemRN`, `mesLemRN_left`, `mesLemRN_right`,
  `volume_inter_preimage_inducedLeftDegSet`, `volume_inter_preimage_inducedRightDegSet`,
  `lemFinDegTile`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2211_16058

section InducedGraph

/-- The bipartite simple graph on `AddCircle α ⊕ AddCircle β` induced by `Ω ⊆ ℝ`. -/
def inducedGraph (α β : ℝ) (Ω : Set ℝ) : SimpleGraph (AddCircle α ⊕ AddCircle β) :=
  SimpleGraph.bipartiteOfRel fun a b ↦ ∃ x ∈ Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b
theorem inducedGraph_def (α β : ℝ) (Ω : Set ℝ) : inducedGraph α β Ω = SimpleGraph.bipartiteOfRel
    (fun a b ↦ ∃ x ∈ Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b) := rfl
theorem inducedGraph_adj (α β : ℝ) (Ω : Set ℝ) (u v : AddCircle α ⊕ AddCircle β) :
    (inducedGraph α β Ω).Adj u v ↔
      (∃ a b, u = .inl a ∧ v = .inr b ∧ ∃ x ∈ Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b) ∨
        (∃ a b, u = .inr b ∧ v = .inl a ∧
          ∃ x ∈ Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b) :=
  SimpleGraph.bipartiteOfRel_adj _ u v
@[simp, grind =] theorem inducedGraph_adj_inl_inr (α β : ℝ) (Ω : Set ℝ) (a : AddCircle α)
    (b : AddCircle β) : (inducedGraph α β Ω).Adj (.inl a) (.inr b) ↔
    ∃ x ∈ Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b := Iff.rfl
@[simp, grind =] theorem inducedGraph_adj_inr_inl (α β : ℝ) (Ω : Set ℝ) (b : AddCircle β)
    (a : AddCircle α) : (inducedGraph α β Ω).Adj (.inr b) (.inl a) ↔
    ∃ x ∈ Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b := Iff.rfl
@[simp, grind =] theorem inducedGraph_adj_inl_inl (α β : ℝ) (Ω : Set ℝ) (a a' : AddCircle α) :
    (inducedGraph α β Ω).Adj (.inl a) (.inl a') ↔ False := Iff.rfl
@[simp, grind =] theorem inducedGraph_adj_inr_inr (α β : ℝ) (Ω : Set ℝ) (b b' : AddCircle β) :
    (inducedGraph α β Ω).Adj (.inr b) (.inr b') ↔ False := Iff.rfl
theorem inducedGraph_mono {α β : ℝ} {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) :
    inducedGraph α β Ω₁ ≤ inducedGraph α β Ω₂ := by
  rintro (a | b) (a' | b') hadj <;>
    first | exact False.elim hadj | exact let ⟨x, hx, ha, hb⟩ := hadj; ⟨x, h hx, ha, hb⟩
theorem isBipartite_inducedGraph (α β : ℝ) (Ω : Set ℝ) : (inducedGraph α β Ω).IsBipartite :=
  SimpleGraph.isBipartite_bipartiteOfRel _

/-- The `AddCircle α`-side vertex set `((↑) '' Ω)`. -/
def inducedLeftVerts (α : ℝ) (Ω : Set ℝ) : Set (AddCircle α) := ((↑) : ℝ → AddCircle α) '' Ω
theorem inducedLeftVerts_def (α : ℝ) (Ω : Set ℝ) :
    inducedLeftVerts α Ω = ((↑) : ℝ → AddCircle α) '' Ω := rfl
@[simp, grind =] theorem mem_inducedLeftVerts_iff {α : ℝ} {Ω : Set ℝ} {a : AddCircle α} :
    a ∈ inducedLeftVerts α Ω ↔ ∃ x ∈ Ω, (x : AddCircle α) = a := Iff.rfl
theorem inducedLeftVerts_mono {α : ℝ} {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) :
    inducedLeftVerts α Ω₁ ⊆ inducedLeftVerts α Ω₂ := image_mono h
/-- The `AddCircle β`-side vertex set `((↑) '' Ω)`. -/
def inducedRightVerts (β : ℝ) (Ω : Set ℝ) : Set (AddCircle β) := ((↑) : ℝ → AddCircle β) '' Ω
theorem inducedRightVerts_def (β : ℝ) (Ω : Set ℝ) :
    inducedRightVerts β Ω = ((↑) : ℝ → AddCircle β) '' Ω := rfl
@[simp, grind =] theorem mem_inducedRightVerts_iff {β : ℝ} {Ω : Set ℝ} {b : AddCircle β} :
    b ∈ inducedRightVerts β Ω ↔ ∃ x ∈ Ω, (x : AddCircle β) = b := Iff.rfl
theorem inducedRightVerts_mono {β : ℝ} {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) :
    inducedRightVerts β Ω₁ ⊆ inducedRightVerts β Ω₂ := image_mono h
/-- Fiber cardinality of `Ω` above `a : AddCircle α`. -/
noncomputable def inducedLeftDeg (α : ℝ) (Ω : Set ℝ) (a : AddCircle α) : ℕ :=
  {x ∈ Ω | (x : AddCircle α) = a}.ncard
theorem inducedLeftDeg_def (α : ℝ) (Ω : Set ℝ) (a : AddCircle α) :
    inducedLeftDeg α Ω a = {x ∈ Ω | (x : AddCircle α) = a}.ncard := rfl
@[simp, grind =] theorem inducedLeftDeg_apply (α : ℝ) (Ω : Set ℝ) (a : AddCircle α) :
    inducedLeftDeg α Ω a = {x ∈ Ω | (x : AddCircle α) = a}.ncard := rfl
/-- Fiber cardinality of `Ω` above `b : AddCircle β`. -/
noncomputable def inducedRightDeg (β : ℝ) (Ω : Set ℝ) (b : AddCircle β) : ℕ :=
  {x ∈ Ω | (x : AddCircle β) = b}.ncard
theorem inducedRightDeg_def (β : ℝ) (Ω : Set ℝ) (b : AddCircle β) :
    inducedRightDeg β Ω b = {x ∈ Ω | (x : AddCircle β) = b}.ncard := rfl
@[simp, grind =] theorem inducedRightDeg_apply (β : ℝ) (Ω : Set ℝ) (b : AddCircle β) :
    inducedRightDeg β Ω b = {x ∈ Ω | (x : AddCircle β) = b}.ncard := rfl
/-- The set `A_k` of left vertices of degree `k`. -/
def inducedLeftDegSet (α : ℝ) (Ω : Set ℝ) (k : ℕ) : Set (AddCircle α) :=
  {a ∈ inducedLeftVerts α Ω | inducedLeftDeg α Ω a = k}
theorem inducedLeftDegSet_def (α : ℝ) (Ω : Set ℝ) (k : ℕ) :
    inducedLeftDegSet α Ω k = {a ∈ inducedLeftVerts α Ω | inducedLeftDeg α Ω a = k} := rfl
@[simp, grind =] theorem mem_inducedLeftDegSet_iff {α : ℝ} {Ω : Set ℝ} {k : ℕ} {a : AddCircle α} :
    a ∈ inducedLeftDegSet α Ω k ↔ a ∈ inducedLeftVerts α Ω ∧ inducedLeftDeg α Ω a = k := Iff.rfl
theorem inducedLeftDegSet_subset (α : ℝ) (Ω : Set ℝ) (k : ℕ) :
    inducedLeftDegSet α Ω k ⊆ inducedLeftVerts α Ω := fun _ h ↦ h.1
theorem pairwise_disjoint_inducedLeftDegSet (α : ℝ) (Ω : Set ℝ) :
    Pairwise fun j k ↦ Disjoint (inducedLeftDegSet α Ω j) (inducedLeftDegSet α Ω k) :=
  fun _ _ hjk ↦ Set.disjoint_left.mpr fun _ hj hk ↦ hjk (hj.2.symm.trans hk.2)
/-- The set `B_k` of right vertices of degree `k`. -/
def inducedRightDegSet (β : ℝ) (Ω : Set ℝ) (k : ℕ) : Set (AddCircle β) :=
  {b ∈ inducedRightVerts β Ω | inducedRightDeg β Ω b = k}
theorem inducedRightDegSet_def (β : ℝ) (Ω : Set ℝ) (k : ℕ) :
    inducedRightDegSet β Ω k = {b ∈ inducedRightVerts β Ω | inducedRightDeg β Ω b = k} := rfl
@[simp, grind =] theorem mem_inducedRightDegSet_iff {β : ℝ} {Ω : Set ℝ} {k : ℕ}
    {b : AddCircle β} : b ∈ inducedRightDegSet β Ω k ↔
    b ∈ inducedRightVerts β Ω ∧ inducedRightDeg β Ω b = k := Iff.rfl
theorem inducedRightDegSet_subset (β : ℝ) (Ω : Set ℝ) (k : ℕ) :
    inducedRightDegSet β Ω k ⊆ inducedRightVerts β Ω := fun _ h ↦ h.1
theorem pairwise_disjoint_inducedRightDegSet (β : ℝ) (Ω : Set ℝ) :
    Pairwise fun j k ↦ Disjoint (inducedRightDegSet β Ω j) (inducedRightDegSet β Ω k) :=
  pairwise_disjoint_inducedLeftDegSet β Ω
/-- The set `A_1` of leaves on the `AddCircle α` side. -/
def inducedLeftLeaves (α : ℝ) (Ω : Set ℝ) : Set (AddCircle α) := inducedLeftDegSet α Ω 1
theorem inducedLeftLeaves_def (α : ℝ) (Ω : Set ℝ) :
    inducedLeftLeaves α Ω = inducedLeftDegSet α Ω 1 := rfl
@[simp, grind =] theorem mem_inducedLeftLeaves_iff {α : ℝ} {Ω : Set ℝ} {a : AddCircle α} :
    a ∈ inducedLeftLeaves α Ω ↔ a ∈ inducedLeftVerts α Ω ∧ inducedLeftDeg α Ω a = 1 := Iff.rfl
theorem inducedLeftLeaves_subset (α : ℝ) (Ω : Set ℝ) :
    inducedLeftLeaves α Ω ⊆ inducedLeftVerts α Ω := inducedLeftDegSet_subset α Ω 1
/-- The set `B_1` of leaves on the `AddCircle β` side. -/
def inducedRightLeaves (β : ℝ) (Ω : Set ℝ) : Set (AddCircle β) := inducedRightDegSet β Ω 1
theorem inducedRightLeaves_def (β : ℝ) (Ω : Set ℝ) :
    inducedRightLeaves β Ω = inducedRightDegSet β Ω 1 := rfl
@[simp, grind =] theorem mem_inducedRightLeaves_iff {β : ℝ} {Ω : Set ℝ} {b : AddCircle β} :
    b ∈ inducedRightLeaves β Ω ↔ b ∈ inducedRightVerts β Ω ∧ inducedRightDeg β Ω b = 1 := Iff.rfl
theorem inducedRightLeaves_subset (β : ℝ) (Ω : Set ℝ) :
    inducedRightLeaves β Ω ⊆ inducedRightVerts β Ω := inducedRightDegSet_subset β Ω 1
/-- The set `A_*` of star vertices on the `AddCircle α` side. -/
def inducedLeftStars (α β : ℝ) (Ω : Set ℝ) : Set (AddCircle α) :=
  {a ∈ inducedLeftVerts α Ω |
    ∀ x ∈ Ω, (x : AddCircle α) = a → (x : AddCircle β) ∈ inducedRightLeaves β Ω}
theorem inducedLeftStars_def (α β : ℝ) (Ω : Set ℝ) : inducedLeftStars α β Ω =
    {a ∈ inducedLeftVerts α Ω |
      ∀ x ∈ Ω, (x : AddCircle α) = a → (x : AddCircle β) ∈ inducedRightLeaves β Ω} := rfl
@[simp, grind =] theorem mem_inducedLeftStars_iff {α β : ℝ} {Ω : Set ℝ} {a : AddCircle α} :
    a ∈ inducedLeftStars α β Ω ↔ a ∈ inducedLeftVerts α Ω ∧
      ∀ x ∈ Ω, (x : AddCircle α) = a → (x : AddCircle β) ∈ inducedRightLeaves β Ω := Iff.rfl
theorem inducedLeftStars_subset (α β : ℝ) (Ω : Set ℝ) :
    inducedLeftStars α β Ω ⊆ inducedLeftVerts α Ω := fun _ h ↦ h.1
/-- The set `B_*` of star vertices on the `AddCircle β` side. -/
def inducedRightStars (α β : ℝ) (Ω : Set ℝ) : Set (AddCircle β) :=
  {b ∈ inducedRightVerts β Ω |
    ∀ x ∈ Ω, (x : AddCircle β) = b → (x : AddCircle α) ∈ inducedLeftLeaves α Ω}
theorem inducedRightStars_def (α β : ℝ) (Ω : Set ℝ) : inducedRightStars α β Ω =
    {b ∈ inducedRightVerts β Ω |
      ∀ x ∈ Ω, (x : AddCircle β) = b → (x : AddCircle α) ∈ inducedLeftLeaves α Ω} := rfl
@[simp, grind =] theorem mem_inducedRightStars_iff {α β : ℝ} {Ω : Set ℝ} {b : AddCircle β} :
    b ∈ inducedRightStars α β Ω ↔ b ∈ inducedRightVerts β Ω ∧
      ∀ x ∈ Ω, (x : AddCircle β) = b → (x : AddCircle α) ∈ inducedLeftLeaves α Ω := Iff.rfl
theorem inducedRightStars_subset (α β : ℝ) (Ω : Set ℝ) :
    inducedRightStars α β Ω ⊆ inducedRightVerts β Ω := fun _ h ↦ h.1
/-- The left star set `inducedLeftStars α β Ω` equals `inducedLeftVerts α Ω` minus the
`AddCircle α`-projections of points in `Ω` whose `AddCircle β`-projection is a non-leaf vertex. -/
theorem inducedLeftStars_eq_diff (α β : ℝ) (Ω : Set ℝ) :
    inducedLeftStars α β Ω = inducedLeftVerts α Ω \ ((↑) : ℝ → AddCircle α) ''
      (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' (inducedRightVerts β Ω \ inducedRightLeaves β Ω)) := by
  ext a; simp only [mem_inducedLeftStars_iff, Set.mem_sdiff, mem_image, mem_inter_iff, mem_preimage]
  refine and_congr_right fun _ ↦ ⟨?_, fun h x hx hxa ↦ ?_⟩
  · rintro h ⟨x, ⟨hxΩ, hnot⟩, hxa⟩; exact hnot.2 (h x hxΩ hxa)
  · by_contra hnot; exact h ⟨x, ⟨hx, ⟨⟨x, hx, rfl⟩, hnot⟩⟩, hxa⟩
/-- The right star set `inducedRightStars α β Ω` equals `inducedRightVerts β Ω` minus the
`AddCircle β`-projections of points in `Ω` whose `AddCircle α`-projection is a non-leaf vertex. -/
theorem inducedRightStars_eq_diff (α β : ℝ) (Ω : Set ℝ) :
    inducedRightStars α β Ω = inducedRightVerts β Ω \ ((↑) : ℝ → AddCircle β) ''
      (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' (inducedLeftVerts α Ω \ inducedLeftLeaves α Ω)) :=
  inducedLeftStars_eq_diff β α Ω
/-- The finite degrees assumption for `Ω ⊆ ℝ` with respect to `α` and `β`. -/
def FiniteDegrees (α β : ℝ) (Ω : Set ℝ) : Prop :=
  (∀ a : AddCircle α, {x ∈ Ω | (x : AddCircle α) = a}.Finite) ∧
    (∀ b : AddCircle β, {x ∈ Ω | (x : AddCircle β) = b}.Finite)
theorem finiteDegrees_def (α β : ℝ) (Ω : Set ℝ) : FiniteDegrees α β Ω =
    ((∀ a : AddCircle α, {x ∈ Ω | (x : AddCircle α) = a}.Finite) ∧
      (∀ b : AddCircle β, {x ∈ Ω | (x : AddCircle β) = b}.Finite)) := rfl
@[simp, grind =] theorem finiteDegrees_iff {α β : ℝ} {Ω : Set ℝ} : FiniteDegrees α β Ω ↔
    (∀ a : AddCircle α, {x ∈ Ω | (x : AddCircle α) = a}.Finite) ∧
      (∀ b : AddCircle β, {x ∈ Ω | (x : AddCircle β) = b}.Finite) := Iff.rfl
theorem FiniteDegrees.symm {α β : ℝ} {Ω : Set ℝ} (h : FiniteDegrees α β Ω) :
    FiniteDegrees β α Ω := ⟨h.2, h.1⟩
theorem FiniteDegrees.subset {α β : ℝ} {Ω₁ Ω₂ : Set ℝ} (hsub : Ω₁ ⊆ Ω₂)
    (h : FiniteDegrees α β Ω₂) : FiniteDegrees α β Ω₁ :=
  ⟨fun a ↦ (h.1 a).subset fun _ hx ↦ ⟨hsub hx.1, hx.2⟩,
    fun b ↦ (h.2 b).subset fun _ hx ↦ ⟨hsub hx.1, hx.2⟩⟩
private lemma fiber_eq_inter_coset (α : ℝ) (Ω : Set ℝ) (x₀ : ℝ) :
    {y ∈ Ω | (y : AddCircle α) = (x₀ : AddCircle α)} =
      Ω ∩ ((x₀ + ·) '' (AddSubgroup.zmultiples α : Set ℝ)) := by
  ext y; simp only [mem_ofPred_eq, mem_inter_iff, mem_image, SetLike.mem_coe,
    AddSubgroup.mem_zmultiples_iff]
  refine and_congr_right fun _ ↦ ?_; rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(-k : ℤ) • α, ⟨-k, rfl⟩, ?_⟩, fun ⟨_, ⟨k, rfl⟩, hy⟩ ↦ ⟨-k, ?_⟩⟩
  · simp only [zsmul_eq_mul, Int.cast_neg] at hk ⊢; linarith
  · simp only [zsmul_eq_mul, Int.cast_neg] at hy ⊢; linarith

/-- Characterization of `FiniteDegrees α β Ω` via coset intersections. -/
theorem finiteDegrees_iff_cosets_finite {α β : ℝ} {Ω : Set ℝ} : FiniteDegrees α β Ω ↔
    (∀ x : ℝ, (Ω ∩ ((x + ·) '' (AddSubgroup.zmultiples α : Set ℝ))).Finite) ∧
      (∀ x : ℝ, (Ω ∩ ((x + ·) '' (AddSubgroup.zmultiples β : Set ℝ))).Finite) := by
  rw [finiteDegrees_iff]; refine and_congr ?_ ?_ <;>
  · refine ⟨fun h x ↦ fiber_eq_inter_coset _ Ω x ▸ h _, fun h a ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    simpa only [← fiber_eq_inter_coset] using h x
private lemma fiber_finite_iff_int_finite {γ : ℝ} (hγ : γ ≠ 0) (Ω : Set ℝ) :
    (∀ a : AddCircle γ, {y ∈ Ω | (y : AddCircle γ) = a}.Finite) ↔
      ∀ x : ℝ, {k : ℤ | x + k * γ ∈ Ω}.Finite := by
  refine ⟨fun h x ↦ ?_, fun h a ↦ ?_⟩
  · have himg : (fun k : ℤ ↦ x + k * γ) '' {k : ℤ | x + k * γ ∈ Ω} ⊆
        {y ∈ Ω | (y : AddCircle γ) = (x : AddCircle γ)} := by
      rintro y ⟨k, hk, rfl⟩; exact ⟨hk, QuotientAddGroup.eq.mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, by simp [zsmul_eq_mul]⟩)⟩
    have hinj : Function.Injective (fun k : ℤ ↦ x + (k : ℝ) * γ) := fun k₁ k₂ hk ↦
      Int.cast_injective (mul_right_cancel₀ hγ (by linarith : (k₁ : ℝ) * γ = (k₂ : ℝ) * γ))
    exact ((h (x : AddCircle γ)).subset himg).of_finite_image hinj.injOn
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ((h x).image (fun k : ℤ ↦ x + k * γ)).subset fun y ⟨hyΩ, hyx⟩ ↦ ?_
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hyx)
    have hk' : (k : ℝ) * γ = -y + x := by simpa [zsmul_eq_mul] using hk
    have heq : x + ((-k : ℤ) : ℝ) * γ = y := by push_cast; linarith
    exact ⟨-k, by simpa only [mem_ofPred_eq, heq] using hyΩ, heq⟩

/-- Characterization of `FiniteDegrees α β Ω` via `ℤ`-indexed translates when `α ≠ 0`, `β ≠ 0`. -/
theorem finiteDegrees_iff_int_fibers_finite {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {Ω : Set ℝ} :
    FiniteDegrees α β Ω ↔ (∀ x : ℝ, {k : ℤ | x + k * α ∈ Ω}.Finite) ∧
      (∀ x : ℝ, {k : ℤ | x + k * β ∈ Ω}.Finite) := by
  rw [finiteDegrees_iff, fiber_finite_iff_int_finite hα, fiber_finite_iff_int_finite hβ]

/-- Positive finite-degrees witness: any singleton `{x}` has finite degrees. -/
theorem finiteDegrees_singleton (α β x : ℝ) : FiniteDegrees α β {x} :=
  ⟨fun _ ↦ (finite_singleton x).subset fun _ h ↦ h.1,
    fun _ ↦ (finite_singleton x).subset fun _ h ↦ h.1⟩

/-- Uncountable positive witness: `(0, 1)` satisfies `FiniteDegrees 1 √2 (Ioo 0 1)`. -/
theorem finiteDegrees_Ioo_one_sqrt_two : FiniteDegrees 1 (Real.sqrt 2) (Ioo 0 1) := by
  have h1 : ∀ γ : ℝ, 1 ≤ γ → ∀ x : ℝ, {k : ℤ | x + k * γ ∈ Ioo (0 : ℝ) 1}.Finite := fun γ hγ x ↦ by
    have hγp : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
    refine (finite_Icc ⌈-x / γ⌉ ⌊(1 - x) / γ⌋).subset fun k hk ↦ ⟨Int.ceil_le.mpr ?_, ?_⟩
    · rw [div_le_iff₀ hγp]; linarith [hk.1]
    · exact Int.le_floor.mpr ((le_div_iff₀ hγp).mpr (by linarith [hk.2]))
  rw [finiteDegrees_iff_int_fibers_finite one_ne_zero (by positivity)]
  exact ⟨h1 1 le_rfl, h1 (Real.sqrt 2) (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))⟩

/-- Negative witness: `AddSubgroup.zmultiples (1 : ℝ)` fails `FiniteDegrees 1 β`. -/
theorem not_finiteDegrees_zmultiples_one (β : ℝ) :
    ¬ FiniteDegrees 1 β (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := fun h ↦ by
  have heq : {x ∈ (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) | (x : AddCircle (1 : ℝ)) = 0} =
      Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp [AddSubgroup.mem_zmultiples_iff, QuotientAddGroup.eq_zero_iff, zsmul_eq_mul]
  exact Set.infinite_range_of_injective Int.cast_injective (heq ▸ h.1 0)

/-- Edge-identification lemma: when `α / β` is irrational, the joint circle projection
`x ↦ ((x : AddCircle α), (x : AddCircle β))` is injective on `ℝ`. -/
theorem edgePair_injective {α β : ℝ} (hirr : Irrational (α / β)) :
    Function.Injective (fun x : ℝ ↦ ((x : AddCircle α), (x : AddCircle β))) := by
  intro x y hxy
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hirr; exact not_irrational_zero hirr
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (congrArg (·.1) hxy))
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (congrArg (·.2) hxy))
  have hk' : (k : ℝ) * α = -x + y := by simpa [zsmul_eq_mul] using hk
  have hm' : (m : ℝ) * β = -x + y := by simpa [zsmul_eq_mul] using hm
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, zero_mul] at hk'; linarith
  · exact False.elim (hirr.ne_rational m k (by
      have hmul : (k : ℝ) * α = (m : ℝ) * β := hk'.trans hm'.symm
      field_simp [hβ0, (Int.cast_ne_zero.mpr hk0 : (k : ℝ) ≠ 0)]; linarith))
theorem inducedGraph_neighborSet_inl_eq (α β : ℝ) (Ω : Set ℝ) (a : AddCircle α) :
    (inducedGraph α β Ω).neighborSet (.inl a) =
      (fun x : ℝ ↦ Sum.inr (x : AddCircle β)) '' {x ∈ Ω | (x : AddCircle α) = a} := by
  ext (a' | b); · simp
  · simp only [SimpleGraph.mem_neighborSet, inducedGraph_adj_inl_inr, mem_image, mem_ofPred_eq,
      Sum.inr.injEq]
    exact ⟨fun ⟨x, hx, ha, hb⟩ ↦ ⟨x, ⟨hx, ha⟩, hb⟩, fun ⟨x, ⟨hx, ha⟩, hb⟩ ↦ ⟨x, hx, ha, hb⟩⟩
theorem inducedGraph_neighborSet_inr_eq (α β : ℝ) (Ω : Set ℝ) (b : AddCircle β) :
    (inducedGraph α β Ω).neighborSet (.inr b) =
      (fun x : ℝ ↦ Sum.inl (x : AddCircle α)) '' {x ∈ Ω | (x : AddCircle β) = b} := by
  ext (a | b')
  · simp only [SimpleGraph.mem_neighborSet, inducedGraph_adj_inr_inl, mem_image, mem_ofPred_eq,
      Sum.inl.injEq]
    exact ⟨fun ⟨x, hx, ha, hb⟩ ↦ ⟨x, ⟨hx, hb⟩, ha⟩, fun ⟨x, ⟨hx, hb⟩, ha⟩ ↦ ⟨x, hx, ha, hb⟩⟩
  · simp
theorem finite_inducedGraph_neighborSet {α β : ℝ} {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) :
    ∀ v, ((inducedGraph α β Ω).neighborSet v).Finite
  | .inl a => by rw [inducedGraph_neighborSet_inl_eq]; exact (hfin.1 a).image _
  | .inr b => by rw [inducedGraph_neighborSet_inr_eq]; exact (hfin.2 b).image _
theorem ncard_inducedGraph_neighborSet_inl {α β : ℝ} (hirr : Irrational (α / β)) (Ω : Set ℝ)
    (a : AddCircle α) :
    ((inducedGraph α β Ω).neighborSet (.inl a)).ncard = inducedLeftDeg α Ω a := by
  rw [inducedGraph_neighborSet_inl_eq, inducedLeftDeg_apply]
  exact Set.InjOn.ncard_image fun _ hx _ hy hxy ↦
    edgePair_injective hirr (Prod.ext (hx.2.trans hy.2.symm) (Sum.inr.inj hxy))
theorem ncard_inducedGraph_neighborSet_inr {α β : ℝ} (hirr : Irrational (α / β)) (Ω : Set ℝ)
    (b : AddCircle β) :
    ((inducedGraph α β Ω).neighborSet (.inr b)).ncard = inducedRightDeg β Ω b := by
  rw [inducedGraph_neighborSet_inr_eq, inducedRightDeg_apply]
  exact Set.InjOn.ncard_image fun _ hx _ hy hxy ↦
    edgePair_injective hirr (Prod.ext (Sum.inl.inj hxy) (hx.2.trans hy.2.symm))
theorem degree_inducedGraph_inl {α β : ℝ} (hirr : Irrational (α / β)) (Ω : Set ℝ) (a : AddCircle α)
    [Fintype ((inducedGraph α β Ω).neighborSet (.inl a))] :
    (inducedGraph α β Ω).degree (.inl a) = inducedLeftDeg α Ω a :=
  (SimpleGraph.ncard_neighborSet _ _).symm.trans (ncard_inducedGraph_neighborSet_inl hirr Ω a)
theorem degree_inducedGraph_inr {α β : ℝ} (hirr : Irrational (α / β)) (Ω : Set ℝ) (b : AddCircle β)
    [Fintype ((inducedGraph α β Ω).neighborSet (.inr b))] :
    (inducedGraph α β Ω).degree (.inr b) = inducedRightDeg β Ω b :=
  (SimpleGraph.ncard_neighborSet _ _).symm.trans (ncard_inducedGraph_neighborSet_inr hirr Ω b)
theorem ncard_neighborSet_inl_eq_one_iff {α β : ℝ} (hirr : Irrational (α / β)) (Ω : Set ℝ)
    (a : AddCircle α) :
    ((inducedGraph α β Ω).neighborSet (.inl a)).ncard = 1 ↔ a ∈ inducedLeftLeaves α Ω := by
  rw [ncard_inducedGraph_neighborSet_inl hirr, mem_inducedLeftLeaves_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h
  have hxm : x ∈ {y ∈ Ω | (y : AddCircle α) = a} := hx ▸ mem_singleton x; exact ⟨x, hxm.1, hxm.2⟩
theorem ncard_neighborSet_inr_eq_one_iff {α β : ℝ} (hirr : Irrational (α / β)) (Ω : Set ℝ)
    (b : AddCircle β) :
    ((inducedGraph α β Ω).neighborSet (.inr b)).ncard = 1 ↔ b ∈ inducedRightLeaves β Ω := by
  rw [ncard_inducedGraph_neighborSet_inr hirr, mem_inducedRightLeaves_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h
  have hxm : x ∈ {y ∈ Ω | (y : AddCircle β) = b} := hx ▸ mem_singleton x; exact ⟨x, hxm.1, hxm.2⟩

end InducedGraph

section LeavesRemoval

/-- One-step left-leaf removal on `Ω ⊆ ℝ`, deleting all points `x ∈ Ω` whose projection in
`AddCircle α` lies in `inducedLeftLeaves α Ω`. -/
def removeLeftLeaves (α : ℝ) (Ω : Set ℝ) : Set ℝ :=
  Ω \ ((↑) : ℝ → AddCircle α) ⁻¹' inducedLeftLeaves α Ω
theorem removeLeftLeaves_def (α : ℝ) (Ω : Set ℝ) :
    removeLeftLeaves α Ω = Ω \ ((↑) : ℝ → AddCircle α) ⁻¹' inducedLeftLeaves α Ω := rfl
@[simp, grind =] theorem mem_removeLeftLeaves_iff {α : ℝ} {Ω : Set ℝ} {x : ℝ} :
    x ∈ removeLeftLeaves α Ω ↔ x ∈ Ω ∧ (x : AddCircle α) ∉ inducedLeftLeaves α Ω := Iff.rfl
theorem removeLeftLeaves_subset (α : ℝ) (Ω : Set ℝ) : removeLeftLeaves α Ω ⊆ Ω := Set.sdiff_subset

/-- One-step right-leaf removal on `Ω ⊆ ℝ`, deleting all points `x ∈ Ω` whose projection in
`AddCircle β` lies in `inducedRightLeaves β Ω`. -/
def removeRightLeaves (β : ℝ) (Ω : Set ℝ) : Set ℝ :=
  Ω \ ((↑) : ℝ → AddCircle β) ⁻¹' inducedRightLeaves β Ω
theorem removeRightLeaves_def (β : ℝ) (Ω : Set ℝ) :
    removeRightLeaves β Ω = Ω \ ((↑) : ℝ → AddCircle β) ⁻¹' inducedRightLeaves β Ω := rfl
@[simp, grind =] theorem mem_removeRightLeaves_iff {β : ℝ} {Ω : Set ℝ} {x : ℝ} :
    x ∈ removeRightLeaves β Ω ↔ x ∈ Ω ∧ (x : AddCircle β) ∉ inducedRightLeaves β Ω := Iff.rfl
theorem removeRightLeaves_subset (β : ℝ) (Ω : Set ℝ) : removeRightLeaves β Ω ⊆ Ω := Set.sdiff_subset

/-- Removing left leaves deletes `inducedLeftLeaves α Ω` from the left vertex set
`inducedLeftVerts α Ω`. -/
theorem inducedLeftVerts_removeLeftLeaves (α : ℝ) (Ω : Set ℝ) :
    inducedLeftVerts α (removeLeftLeaves α Ω) = inducedLeftVerts α Ω \ inducedLeftLeaves α Ω := by
  ext a; simp only [mem_inducedLeftVerts_iff, mem_removeLeftLeaves_iff, Set.mem_sdiff]
  exact ⟨fun ⟨x, ⟨hx, hn⟩, h⟩ ↦ ⟨⟨x, hx, h⟩, h ▸ hn⟩,
    fun ⟨⟨x, hx, h⟩, hn⟩ ↦ ⟨x, ⟨hx, h ▸ hn⟩, h⟩⟩

/-- Removing left leaves deletes the right star set `inducedRightStars α β Ω` from the right vertex
set `inducedRightVerts β Ω`. -/
theorem inducedRightVerts_removeLeftLeaves (α β : ℝ) (Ω : Set ℝ) :
    inducedRightVerts β (removeLeftLeaves α Ω) =
      inducedRightVerts β Ω \ inducedRightStars α β Ω := by
  ext b; simp only [mem_inducedRightVerts_iff, mem_removeLeftLeaves_iff, Set.mem_sdiff,
    mem_inducedRightStars_iff]
  refine ⟨fun ⟨x, ⟨hxΩ, hxnot⟩, hb⟩ ↦ ⟨⟨x, hxΩ, hb⟩, fun ⟨_, hall⟩ ↦ hxnot (hall x hxΩ hb)⟩, ?_⟩
  rintro ⟨⟨x₀, hx₀Ω, rfl⟩, hnot⟩
  have hna : ¬ ∀ x ∈ Ω, (x : AddCircle β) = (x₀ : AddCircle β) →
      (x : AddCircle α) ∈ inducedLeftLeaves α Ω := fun hall ↦ hnot ⟨⟨x₀, hx₀Ω, rfl⟩, hall⟩
  push Not at hna; rcases hna with ⟨x, hxΩ, hxb, hnotL⟩; exact ⟨x, ⟨hxΩ, hnotL⟩, hxb⟩

/-- Removing right leaves deletes `inducedRightLeaves β Ω` from the right vertex set
`inducedRightVerts β Ω`. -/
theorem inducedRightVerts_removeRightLeaves (β : ℝ) (Ω : Set ℝ) :
    inducedRightVerts β (removeRightLeaves β Ω) =
      inducedRightVerts β Ω \ inducedRightLeaves β Ω := inducedLeftVerts_removeLeftLeaves β Ω

/-- Removing right leaves deletes the left star set `inducedLeftStars α β Ω` from the left vertex
set `inducedLeftVerts α Ω`. -/
theorem inducedLeftVerts_removeRightLeaves (α β : ℝ) (Ω : Set ℝ) :
    inducedLeftVerts α (removeRightLeaves β Ω) =
      inducedLeftVerts α Ω \ inducedLeftStars α β Ω := inducedRightVerts_removeLeftLeaves β α Ω
theorem inducedLeftLeaves_removeLeftLeaves (α : ℝ) (Ω : Set ℝ) :
    inducedLeftLeaves α (removeLeftLeaves α Ω) = ∅ := by
  ext a; simp only [mem_inducedLeftLeaves_iff, mem_empty_iff_false, iff_false, not_and]
  intro ha hdeg1; rw [inducedLeftVerts_removeLeftLeaves] at ha
  have hfib : {x ∈ removeLeftLeaves α Ω | (x : AddCircle α) = a} =
      {x ∈ Ω | (x : AddCircle α) = a} := by
    ext x; simp only [mem_ofPred_eq, mem_removeLeftLeaves_iff]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ ha.2⟩, h.2⟩⟩
  rw [inducedLeftDeg_apply, hfib] at hdeg1; exact ha.2 ⟨ha.1, hdeg1⟩
theorem inducedRightLeaves_removeRightLeaves (β : ℝ) (Ω : Set ℝ) :
    inducedRightLeaves β (removeRightLeaves β Ω) = ∅ := inducedLeftLeaves_removeLeftLeaves β Ω

/-- Alternating iterative leaf-removal sequence starting from `Ω`, applying `removeLeftLeaves α` at
even stages `n` and `removeRightLeaves β` at odd stages `n`. -/
def iterRemoveLeaves (α β : ℝ) (Ω : Set ℝ) : ℕ → Set ℝ
  | 0 => Ω
  | n + 1 => if Even n then removeLeftLeaves α (iterRemoveLeaves α β Ω n)
    else removeRightLeaves β (iterRemoveLeaves α β Ω n)
@[simp] theorem iterRemoveLeaves_zero (α β : ℝ) (Ω : Set ℝ) : iterRemoveLeaves α β Ω 0 = Ω := rfl
theorem iterRemoveLeaves_succ_even {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Even n) :
    iterRemoveLeaves α β Ω (n + 1) = removeLeftLeaves α (iterRemoveLeaves α β Ω n) := by
  simp [iterRemoveLeaves, hn]
theorem iterRemoveLeaves_succ_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Odd n) :
    iterRemoveLeaves α β Ω (n + 1) = removeRightLeaves β (iterRemoveLeaves α β Ω n) := by
  simp [iterRemoveLeaves, Nat.not_even_iff_odd.mpr hn]
theorem iterRemoveLeaves_succ_subset (α β : ℝ) (Ω : Set ℝ) (n : ℕ) :
    iterRemoveLeaves α β Ω (n + 1) ⊆ iterRemoveLeaves α β Ω n := by
  by_cases hn : Even n
  · rw [iterRemoveLeaves_succ_even hn]; exact removeLeftLeaves_subset α _
  · rw [iterRemoveLeaves_succ_odd (Nat.not_even_iff_odd.mp hn)]; exact removeRightLeaves_subset β _
/-- The iterative leaf-removal sequence `n ↦ iterRemoveLeaves α β Ω n` is antitone in `n`. -/
theorem iterRemoveLeaves_antitone (α β : ℝ) (Ω : Set ℝ) : Antitone (iterRemoveLeaves α β Ω) :=
  antitone_nat_of_succ_le (iterRemoveLeaves_succ_subset α β Ω)
theorem iterRemoveLeaves_subset (α β : ℝ) (Ω : Set ℝ) (n : ℕ) :
    iterRemoveLeaves α β Ω n ⊆ Ω := iterRemoveLeaves_antitone α β Ω (Nat.zero_le n)
theorem FiniteDegrees.iterRemoveLeaves {α β : ℝ} {Ω : Set ℝ} (h : FiniteDegrees α β Ω) (n : ℕ) :
    FiniteDegrees α β (iterRemoveLeaves α β Ω n) := h.subset (iterRemoveLeaves_subset α β Ω n)
theorem inducedRightLeaves_iterRemoveLeaves_even_pos {α β : ℝ} {Ω : Set ℝ} {n : ℕ}
    (he : Even n) (hn : 0 < n) : inducedRightLeaves β (iterRemoveLeaves α β Ω n) = ∅ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterRemoveLeaves_succ_odd (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he))]
  exact inducedRightLeaves_removeRightLeaves β _
theorem inducedLeftLeaves_iterRemoveLeaves_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (ho : Odd n) :
    inducedLeftLeaves α (iterRemoveLeaves α β Ω n) = ∅ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ho.pos.ne'
  rw [iterRemoveLeaves_succ_even (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho))]
  exact inducedLeftLeaves_removeLeftLeaves α _

/-- The `AddCircle α`-side leaves removed at step `n` (active on even `n`, empty on odd `n`). -/
def removedLeavesLeft (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : Set (AddCircle α) :=
  if Even n then inducedLeftLeaves α (iterRemoveLeaves α β Ω n) else ∅
theorem removedLeavesLeft_def (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : removedLeavesLeft α β Ω n =
    if Even n then inducedLeftLeaves α (iterRemoveLeaves α β Ω n) else ∅ := rfl
theorem removedLeavesLeft_even {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Even n) :
    removedLeavesLeft α β Ω n = inducedLeftLeaves α (iterRemoveLeaves α β Ω n) := by
  simp [removedLeavesLeft_def, hn]
theorem removedLeavesLeft_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Odd n) :
    removedLeavesLeft α β Ω n = ∅ := by simp [removedLeavesLeft_def, Nat.not_even_iff_odd.mpr hn]
/-- The `AddCircle β`-side leaves removed at step `n` (empty on even `n`, active on odd `n`). -/
def removedLeavesRight (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : Set (AddCircle β) :=
  if Even n then ∅ else inducedRightLeaves β (iterRemoveLeaves α β Ω n)
theorem removedLeavesRight_def (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : removedLeavesRight α β Ω n =
    if Even n then ∅ else inducedRightLeaves β (iterRemoveLeaves α β Ω n) := rfl
theorem removedLeavesRight_even {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Even n) :
    removedLeavesRight α β Ω n = ∅ := by simp [removedLeavesRight_def, hn]
theorem removedLeavesRight_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Odd n) :
    removedLeavesRight α β Ω n = inducedRightLeaves β (iterRemoveLeaves α β Ω n) := by
  simp [removedLeavesRight_def, Nat.not_even_iff_odd.mpr hn]
/-- The unified set `L^(n)` of leaves removed at step `n`. -/
def removedLeaves (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : Set (AddCircle α ⊕ AddCircle β) :=
  Sum.inl '' removedLeavesLeft α β Ω n ∪ Sum.inr '' removedLeavesRight α β Ω n
theorem removedLeaves_def (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : removedLeaves α β Ω n =
    Sum.inl '' removedLeavesLeft α β Ω n ∪ Sum.inr '' removedLeavesRight α β Ω n := rfl
theorem removedLeaves_even {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Even n) :
    removedLeaves α β Ω n = Sum.inl '' inducedLeftLeaves α (iterRemoveLeaves α β Ω n) := by
  simp [removedLeaves_def, removedLeavesLeft_even hn, removedLeavesRight_even hn]
theorem removedLeaves_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Odd n) :
    removedLeaves α β Ω n = Sum.inr '' inducedRightLeaves β (iterRemoveLeaves α β Ω n) := by
  simp [removedLeaves_def, removedLeavesLeft_odd hn, removedLeavesRight_odd hn]

/-- The `AddCircle α`-side jump set `J^(n)` (active on odd `n`). -/
def jumpVertsLeft (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : Set (AddCircle α) :=
  if Even n then ∅ else inducedLeftStars α β (iterRemoveLeaves α β Ω n)
theorem jumpVertsLeft_def (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : jumpVertsLeft α β Ω n =
    if Even n then ∅ else inducedLeftStars α β (iterRemoveLeaves α β Ω n) := rfl
theorem jumpVertsLeft_even {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Even n) :
    jumpVertsLeft α β Ω n = ∅ := by simp [jumpVertsLeft_def, hn]
theorem jumpVertsLeft_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Odd n) :
    jumpVertsLeft α β Ω n = inducedLeftStars α β (iterRemoveLeaves α β Ω n) := by
  simp [jumpVertsLeft_def, Nat.not_even_iff_odd.mpr hn]
/-- The `AddCircle β`-side jump set `J^(n)` (active on even `n`). -/
def jumpVertsRight (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : Set (AddCircle β) :=
  if Even n then inducedRightStars α β (iterRemoveLeaves α β Ω n) else ∅
theorem jumpVertsRight_def (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : jumpVertsRight α β Ω n =
    if Even n then inducedRightStars α β (iterRemoveLeaves α β Ω n) else ∅ := rfl
theorem jumpVertsRight_even {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Even n) :
    jumpVertsRight α β Ω n = inducedRightStars α β (iterRemoveLeaves α β Ω n) := by
  simp [jumpVertsRight_def, hn]
theorem jumpVertsRight_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Odd n) :
    jumpVertsRight α β Ω n = ∅ := by simp [jumpVertsRight_def, Nat.not_even_iff_odd.mpr hn]
/-- The unified jump set `J^(n)` in `AddCircle α ⊕ AddCircle β`. -/
def jumpSet (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : Set (AddCircle α ⊕ AddCircle β) :=
  Sum.inl '' jumpVertsLeft α β Ω n ∪ Sum.inr '' jumpVertsRight α β Ω n
theorem jumpSet_def (α β : ℝ) (Ω : Set ℝ) (n : ℕ) : jumpSet α β Ω n =
    Sum.inl '' jumpVertsLeft α β Ω n ∪ Sum.inr '' jumpVertsRight α β Ω n := rfl
theorem jumpSet_even {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Even n) :
    jumpSet α β Ω n = Sum.inr '' inducedRightStars α β (iterRemoveLeaves α β Ω n) := by
  simp [jumpSet_def, jumpVertsLeft_even hn, jumpVertsRight_even hn]
theorem jumpSet_odd {α β : ℝ} {Ω : Set ℝ} {n : ℕ} (hn : Odd n) :
    jumpSet α β Ω n = Sum.inl '' inducedLeftStars α β (iterRemoveLeaves α β Ω n) := by
  simp [jumpSet_def, jumpVertsLeft_odd hn, jumpVertsRight_odd hn]
theorem removedLeavesLeft_subset (α β : ℝ) (Ω : Set ℝ) (n : ℕ) :
    removedLeavesLeft α β Ω n ⊆ inducedLeftVerts α Ω := by
  by_cases hn : Even n <;> simp only [removedLeavesLeft_def, hn, ↓reduceIte, empty_subset]
  exact (inducedLeftLeaves_subset _ _).trans
    (inducedLeftVerts_mono (iterRemoveLeaves_subset α β Ω n))
theorem removedLeavesRight_subset (α β : ℝ) (Ω : Set ℝ) (n : ℕ) :
    removedLeavesRight α β Ω n ⊆ inducedRightVerts β Ω := by
  by_cases hn : Even n <;> simp only [removedLeavesRight_def, hn, ↓reduceIte, empty_subset]
  exact (inducedRightLeaves_subset _ _).trans
    (inducedRightVerts_mono (iterRemoveLeaves_subset α β Ω n))
private lemma pairwise_disjoint_of_lt {γ : Type*} {f : ℕ → Set γ}
    (hlt : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (f i) (f j)) : Pairwise fun i j ↦ Disjoint (f i) (f j) :=
  fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h) fun h ↦ (hlt h).symm
theorem pairwise_disjoint_removedLeavesLeft (α β : ℝ) (Ω : Set ℝ) :
    Pairwise fun i j ↦ Disjoint (removedLeavesLeft α β Ω i) (removedLeavesLeft α β Ω j) :=
  pairwise_disjoint_of_lt fun i j hij ↦ by
    by_cases hi : Even i <;> by_cases hj : Even j <;> simp only [removedLeavesLeft_def, hi, hj,
      ↓reduceIte, disjoint_empty, empty_disjoint]
    rw [Set.disjoint_left]; intro a hai haj
    have ha := inducedLeftVerts_mono (iterRemoveLeaves_antitone α β Ω hij)
      (inducedLeftLeaves_subset _ _ haj)
    rw [iterRemoveLeaves_succ_even hi, inducedLeftVerts_removeLeftLeaves] at ha; exact ha.2 hai
theorem pairwise_disjoint_removedLeavesRight (α β : ℝ) (Ω : Set ℝ) :
    Pairwise fun i j ↦ Disjoint (removedLeavesRight α β Ω i) (removedLeavesRight α β Ω j) :=
  pairwise_disjoint_of_lt fun i j hij ↦ by
    by_cases hi : Even i <;> by_cases hj : Even j <;> simp only [removedLeavesRight_def, hi, hj,
      ↓reduceIte, disjoint_empty, empty_disjoint]
    rw [Set.disjoint_left]; intro b hbi hbj
    have hb := inducedRightVerts_mono (iterRemoveLeaves_antitone α β Ω hij)
      (inducedRightLeaves_subset _ _ hbj)
    rw [iterRemoveLeaves_succ_odd (Nat.not_even_iff_odd.mp hi),
      inducedRightVerts_removeRightLeaves] at hb; exact hb.2 hbi

private lemma adj_removeLeftLeaves {γ δ : ℝ} (Ω' : Set ℝ) (a : AddCircle γ) (b : AddCircle δ) :
    (inducedGraph γ δ (removeLeftLeaves γ Ω')).Adj (.inl a) (.inr b) ↔
      (inducedGraph γ δ Ω').Adj (.inl a) (.inr b) ∧ a ∉ inducedLeftLeaves γ Ω' :=
  ⟨fun ⟨x, hx, ha, hb⟩ ↦ ⟨⟨x, (mem_removeLeftLeaves_iff.mp hx).1, ha, hb⟩,
      ha ▸ (mem_removeLeftLeaves_iff.mp hx).2⟩,
    fun ⟨⟨x, hx, ha, hb⟩, hn⟩ ↦ ⟨x, mem_removeLeftLeaves_iff.mpr ⟨hx, ha.symm ▸ hn⟩, ha, hb⟩⟩

private lemma adj_removeRightLeaves {γ δ : ℝ} (Ω' : Set ℝ) (a : AddCircle γ) (b : AddCircle δ) :
    (inducedGraph γ δ (removeRightLeaves δ Ω')).Adj (.inl a) (.inr b) ↔
      (inducedGraph γ δ Ω').Adj (.inl a) (.inr b) ∧ b ∉ inducedRightLeaves δ Ω' :=
  ⟨fun ⟨x, hx, ha, hb⟩ ↦ ⟨⟨x, (mem_removeRightLeaves_iff.mp hx).1, ha, hb⟩,
      hb ▸ (mem_removeRightLeaves_iff.mp hx).2⟩,
    fun ⟨⟨x, hx, ha, hb⟩, hn⟩ ↦ ⟨x, mem_removeRightLeaves_iff.mpr ⟨hx, hb.symm ▸ hn⟩, ha, hb⟩⟩

/-- Two vertices `u, v` are adjacent in `inducedGraph α β (iterRemoveLeaves α β Ω (n + 1))` if and
only if they are adjacent at stage `n` and neither belongs to `removedLeaves α β Ω n`. -/
theorem inducedGraph_iterRemoveLeaves_succ_adj_iff (α β : ℝ) (Ω : Set ℝ) (n : ℕ)
    (u v : AddCircle α ⊕ AddCircle β) :
    (inducedGraph α β (iterRemoveLeaves α β Ω (n + 1))).Adj u v ↔
      (inducedGraph α β (iterRemoveLeaves α β Ω n)).Adj u v ∧
        u ∉ removedLeaves α β Ω n ∧ v ∉ removedLeaves α β Ω n := by
  by_cases hn : Even n
  · rw [iterRemoveLeaves_succ_even hn, removedLeaves_even hn]
    cases u <;> cases v <;> simp only [inducedGraph_adj_inl_inl, inducedGraph_adj_inr_inr,
      false_and, iff_self, mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, not_false_eq_true, and_true, true_and]
    · exact adj_removeLeftLeaves _ _ _
    · rw [(inducedGraph α β _).adj_comm (.inr _) (.inl _),
        (inducedGraph α β _).adj_comm (.inr _) (.inl _)]; exact adj_removeLeftLeaves _ _ _
  · have hodd := Nat.not_even_iff_odd.mp hn
    rw [iterRemoveLeaves_succ_odd hodd, removedLeaves_odd hodd]
    cases u <;> cases v <;> simp only [inducedGraph_adj_inl_inl, inducedGraph_adj_inr_inr,
      false_and, iff_self, mem_image, Sum.inr.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, not_false_eq_true, and_true, true_and]
    · exact adj_removeRightLeaves _ _ _
    · rw [(inducedGraph α β _).adj_comm (.inr _) (.inl _),
        (inducedGraph α β _).adj_comm (.inr _) (.inl _)]; exact adj_removeRightLeaves _ _ _

end LeavesRemoval

section Measurability
private lemma automorphize_indicator_one_eq_encard {γ : ℝ} [Fact (0 < γ)] (Ω : Set ℝ)
    (a : AddCircle γ) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ)
        (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))) a =
      ({y ∈ Ω | (y : AddCircle γ) = a}.encard : ℝ≥0∞) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [AddCircle.automorphize_indicator_one_coe_eq_encard]
  have himg : {y ∈ Ω | (y : AddCircle γ) = (x : AddCircle γ)} =
      (fun k : ℤ ↦ x + k * γ) '' {k : ℤ | x + k * γ ∈ Ω} := by
    ext y; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hyΩ, hyx⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ hy ▸ ⟨hk, QuotientAddGroup.eq.mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, by simp [zsmul_eq_mul]⟩)⟩⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hyx)
    have hk' : (k : ℝ) * γ = -y + x := by simpa [zsmul_eq_mul] using hk
    have heq : x + ((-k : ℤ) : ℝ) * γ = y := by push_cast; linarith
    exact ⟨-k, by simpa only [mem_ofPred_eq, heq] using hyΩ, heq⟩
  have hinj : Function.Injective (fun k : ℤ ↦ x + (k : ℝ) * γ) := fun k₁ k₂ hk ↦
    Int.cast_injective
      (mul_right_cancel₀ (Fact.out : 0 < γ).ne' (by linarith : (k₁ : ℝ) * γ = (k₂ : ℝ) * γ))
  rw [himg, hinj.injOn.encard_image]
theorem automorphize_indicator_one_eq_inducedLeftDeg {α : ℝ} [Fact (0 < α)] {Ω : Set ℝ}
    (hfin : ∀ a : AddCircle α, {x ∈ Ω | (x : AddCircle α) = a}.Finite) (a : AddCircle α) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α)
        (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))) a = (inducedLeftDeg α Ω a : ℝ≥0∞) := by
  rw [automorphize_indicator_one_eq_encard, inducedLeftDeg_apply,
    (hfin a).encard_eq_coe_toFinset_card, Set.ncard_def, (hfin a).encard_eq_coe_toFinset_card,
    ENat.toNat_natCast, ENat.toENNReal_coe]
theorem automorphize_indicator_one_eq_inducedRightDeg {β : ℝ} [Fact (0 < β)] {Ω : Set ℝ}
    (hfin : ∀ b : AddCircle β, {x ∈ Ω | (x : AddCircle β) = b}.Finite) (b : AddCircle β) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β)
        (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))) b = (inducedRightDeg β Ω b : ℝ≥0∞) :=
  automorphize_indicator_one_eq_inducedLeftDeg hfin b
theorem measurableSet_inducedLeftVerts {α : ℝ} (hα : 0 < α) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    MeasurableSet (inducedLeftVerts α Ω) :=
  let _ : Fact (0 < α) := ⟨hα⟩; AddCircle.measurableSet_coe_image hΩ
theorem measurableSet_inducedRightVerts {β : ℝ} (hβ : 0 < β) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    MeasurableSet (inducedRightVerts β Ω) := measurableSet_inducedLeftVerts hβ hΩ
theorem measurable_inducedLeftDeg {α : ℝ} (hα : 0 < α) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    Measurable (inducedLeftDeg α Ω) := by
  have : Fact (0 < α) := ⟨hα⟩
  let I : AddCircle α → ℝ≥0∞ := QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α)
    (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)))
  have hI : Measurable I :=
    AddCircle.measurable_automorphize_ennreal (measurable_const.indicator hΩ)
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hpre : inducedLeftDeg α Ω ⁻¹' {0} = I ⁻¹' {(⊤ : ℝ≥0∞), 0} := by
      ext a; simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, inducedLeftDeg_apply, I,
        automorphize_indicator_one_eq_encard, Set.ncard_def]
      cases ({y ∈ Ω | (y : AddCircle α) = a}.encard) <;> simp [or_comm]
    rw [hpre]; exact hI ((measurableSet_singleton (0 : ℝ≥0∞)).insert (⊤ : ℝ≥0∞))
  · have hpre : inducedLeftDeg α Ω ⁻¹' {k} = I ⁻¹' {(k : ℝ≥0∞)} := by
      ext a; simp only [mem_preimage, mem_singleton_iff, inducedLeftDeg_apply, I,
        automorphize_indicator_one_eq_encard, Set.ncard_def]
      cases ({y ∈ Ω | (y : AddCircle α) = a}.encard) with
      | top => simp [Ne.symm hk]
      | coe m => simp [ENat.toNat_natCast, Nat.cast_inj]
    rw [hpre]; exact hI (measurableSet_singleton (k : ℝ≥0∞))
theorem measurable_inducedRightDeg {β : ℝ} (hβ : 0 < β) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    Measurable (inducedRightDeg β Ω) := measurable_inducedLeftDeg hβ hΩ
theorem measurableSet_inducedLeftDegSet {α : ℝ} (hα : 0 < α) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (k : ℕ) : MeasurableSet (inducedLeftDegSet α Ω k) :=
  (measurableSet_inducedLeftVerts hα hΩ).inter
    ((measurable_inducedLeftDeg hα hΩ) (measurableSet_singleton k))
theorem measurableSet_inducedRightDegSet {β : ℝ} (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (k : ℕ) : MeasurableSet (inducedRightDegSet β Ω k) :=
  measurableSet_inducedLeftDegSet hβ hΩ k
theorem measurableSet_inducedLeftLeaves {α : ℝ} (hα : 0 < α) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    MeasurableSet (inducedLeftLeaves α Ω) := measurableSet_inducedLeftDegSet hα hΩ 1
theorem measurableSet_inducedRightLeaves {β : ℝ} (hβ : 0 < β) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    MeasurableSet (inducedRightLeaves β Ω) := measurableSet_inducedLeftLeaves hβ hΩ
theorem measurableSet_inducedLeftStars {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) : MeasurableSet (inducedLeftStars α β Ω) := by
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩; rw [inducedLeftStars_eq_diff]
  exact (measurableSet_inducedLeftVerts hα hΩ).diff (AddCircle.measurableSet_coe_image
    (hΩ.inter (((measurableSet_inducedRightVerts hβ hΩ).diff
      (measurableSet_inducedRightLeaves hβ hΩ)).preimage AddCircle.measurable_mk')))
theorem measurableSet_inducedRightStars {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) : MeasurableSet (inducedRightStars α β Ω) :=
  measurableSet_inducedLeftStars hβ hα hΩ
theorem measurableSet_edgePreimage_left {α : ℝ} (hα : 0 < α) {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {S : Set (AddCircle α)} (hS : MeasurableSet S) :
    MeasurableSet (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' S) :=
  let _ : Fact (0 < α) := ⟨hα⟩; hΩ.inter (hS.preimage AddCircle.measurable_mk')
theorem measurableSet_edgePreimage_right {β : ℝ} (hβ : 0 < β) {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {S : Set (AddCircle β)} (hS : MeasurableSet S) :
    MeasurableSet (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' S) := measurableSet_edgePreimage_left hβ hΩ hS
theorem measurableSet_iterRemoveLeaves {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) : ∀ n : ℕ, MeasurableSet (iterRemoveLeaves α β Ω n)
  | 0 => hΩ
  | n + 1 => by
    have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩
    have ih := measurableSet_iterRemoveLeaves hα hβ hΩ n
    by_cases hn : Even n
    · rw [iterRemoveLeaves_succ_even hn]
      exact ih.diff ((measurableSet_inducedLeftLeaves hα ih).preimage AddCircle.measurable_mk')
    · rw [iterRemoveLeaves_succ_odd (Nat.not_even_iff_odd.mp hn)]
      exact ih.diff ((measurableSet_inducedRightLeaves hβ ih).preimage AddCircle.measurable_mk')
theorem measurableSet_removedLeavesLeft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (n : ℕ) : MeasurableSet (removedLeavesLeft α β Ω n) := by
  by_cases hn : Even n <;> simp only [removedLeavesLeft_def, hn, ↓reduceIte, MeasurableSet.empty]
  exact measurableSet_inducedLeftLeaves hα (measurableSet_iterRemoveLeaves hα hβ hΩ n)
theorem measurableSet_removedLeavesRight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (n : ℕ) : MeasurableSet (removedLeavesRight α β Ω n) := by
  by_cases hn : Even n <;> simp only [removedLeavesRight_def, hn, ↓reduceIte, MeasurableSet.empty]
  exact measurableSet_inducedRightLeaves hβ (measurableSet_iterRemoveLeaves hα hβ hΩ n)
/-- If `0 < α`, `0 < β`, and `Ω ⊆ ℝ` is Borel measurable, then all degree slices
`inducedLeftDegSet α Ω k` and `inducedRightDegSet β Ω k`, star sets `inducedLeftStars α β Ω` and
`inducedRightStars α β Ω`, measurable edge preimages, and leaf-removal iterates `Ω^(n)` are Borel
measurable. -/
theorem mesLem {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    (∀ k, MeasurableSet (inducedLeftDegSet α Ω k) ∧ MeasurableSet (inducedRightDegSet β Ω k)) ∧
      MeasurableSet (inducedLeftStars α β Ω) ∧ MeasurableSet (inducedRightStars α β Ω) ∧
      (∀ S : Set (AddCircle α), MeasurableSet S →
        MeasurableSet (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' S)) ∧
      (∀ T : Set (AddCircle β), MeasurableSet T →
        MeasurableSet (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' T)) ∧
      ∀ n : ℕ, MeasurableSet (iterRemoveLeaves α β Ω n) :=
  ⟨fun k ↦ ⟨measurableSet_inducedLeftDegSet hα hΩ k, measurableSet_inducedRightDegSet hβ hΩ k⟩,
    measurableSet_inducedLeftStars hα hβ hΩ, measurableSet_inducedRightStars hα hβ hΩ,
    fun _ hS ↦ measurableSet_edgePreimage_left hα hΩ hS,
    fun _ hT ↦ measurableSet_edgePreimage_right hβ hΩ hT, measurableSet_iterRemoveLeaves hα hβ hΩ⟩
/-- For measurable `Ω ⊆ ℝ` with finite `AddCircle α`-fibers (`0 < α`) and measurable `S`,
`volume (Ω ∩ (↑) ⁻¹' S) = ∫⁻ a in S, inducedLeftDeg α Ω a`. -/
theorem mesLemRN_left {α : ℝ} [Fact (0 < α)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hfin : ∀ a : AddCircle α, {x ∈ Ω | (x : AddCircle α) = a}.Finite)
    {S : Set (AddCircle α)} (hS : MeasurableSet S) :
    volume (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' S) = ∫⁻ a in S, (inducedLeftDeg α Ω a : ℝ≥0∞) := by
  let f : ℝ → ℝ≥0∞ := Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hset := AddCircle.setLIntegral_automorphize_eq (p := α) (f := f)
    (measurable_const.indicator hΩ).aemeasurable hS.nullMeasurableSet
  have hind : (((↑) : ℝ → AddCircle α) ⁻¹' S).indicator f =
      (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases h1 : x ∈ Ω <;> by_cases h2 : (x : AddCircle α) ∈ S <;> simp [f, h1, h2]
  rw [← lintegral_indicator (hS.preimage AddCircle.measurable_mk'), hind,
    lintegral_indicator (measurableSet_edgePreimage_left Fact.out hΩ hS), setLIntegral_one] at hset
  exact hset.symm.trans (setLIntegral_congr_fun hS fun a _ ↦
    automorphize_indicator_one_eq_inducedLeftDeg hfin a)
/-- For measurable `Ω ⊆ ℝ` with finite `AddCircle β`-fibers (`0 < β`) and measurable `T`,
`volume (Ω ∩ (↑) ⁻¹' T) = ∫⁻ b in T, inducedRightDeg β Ω b`. -/
theorem mesLemRN_right {β : ℝ} [Fact (0 < β)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hfin : ∀ b : AddCircle β, {x ∈ Ω | (x : AddCircle β) = b}.Finite)
    {T : Set (AddCircle β)} (hT : MeasurableSet T) :
    volume (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' T) = ∫⁻ b in T, (inducedRightDeg β Ω b : ℝ≥0∞) :=
  mesLemRN_left hΩ hfin hT
/-- For measurable `Ω ⊆ ℝ` with finite `AddCircle α`-fibers (`0 < α`), the preimage of
`inducedLeftDegSet α Ω k` in `Ω` has volume `k * volume (inducedLeftDegSet α Ω k)`. -/
theorem volume_inter_preimage_inducedLeftDegSet {α : ℝ} [Fact (0 < α)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hfin : ∀ a : AddCircle α, {x ∈ Ω | (x : AddCircle α) = a}.Finite)
    (k : ℕ) : volume (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' inducedLeftDegSet α Ω k) =
      (k : ℝ≥0∞) * volume (inducedLeftDegSet α Ω k) := by
  have hS := measurableSet_inducedLeftDegSet (Fact.out : 0 < α) hΩ k
  rw [mesLemRN_left hΩ hfin hS,
    setLIntegral_congr_fun hS (fun a ha ↦ congrArg Nat.cast ha.2), setLIntegral_const]
/-- For measurable `Ω ⊆ ℝ` with finite `AddCircle β`-fibers (`0 < β`), the preimage of
`inducedRightDegSet β Ω k` in `Ω` has volume `k * volume (inducedRightDegSet β Ω k)`. -/
theorem volume_inter_preimage_inducedRightDegSet {β : ℝ} [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hfin : ∀ b : AddCircle β, {x ∈ Ω | (x : AddCircle β) = b}.Finite)
    (k : ℕ) : volume (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' inducedRightDegSet β Ω k) =
      (k : ℝ≥0∞) * volume (inducedRightDegSet β Ω k) :=
  volume_inter_preimage_inducedLeftDegSet hΩ hfin k
/-- For measurable `Ω ⊆ ℝ` satisfying `FiniteDegrees α β Ω` (`0 < α, β`), both degree functions are
measurable and integrate over any measurable vertex subset (in particular `A_k`, `B_k`) to the
Lebesgue measure of its preimage in `Ω`. -/
theorem mesLemRN {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hfin : FiniteDegrees α β Ω) :
    Measurable (inducedLeftDeg α Ω) ∧ Measurable (inducedRightDeg β Ω) ∧
      (∀ S : Set (AddCircle α), MeasurableSet S →
        volume (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' S) = ∫⁻ a in S, (inducedLeftDeg α Ω a : ℝ≥0∞)) ∧
      (∀ T : Set (AddCircle β), MeasurableSet T →
        volume (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' T) = ∫⁻ b in T, (inducedRightDeg β Ω b : ℝ≥0∞)) ∧
      (∀ k : ℕ, volume (Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' inducedLeftDegSet α Ω k) =
        (k : ℝ≥0∞) * volume (inducedLeftDegSet α Ω k)) ∧
      (∀ k : ℕ, volume (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' inducedRightDegSet β Ω k) =
        (k : ℝ≥0∞) * volume (inducedRightDegSet β Ω k)) :=
  ⟨measurable_inducedLeftDeg Fact.out hΩ, measurable_inducedRightDeg Fact.out hΩ,
    fun _ hS ↦ mesLemRN_left hΩ hfin.1 hS, fun _ hT ↦ mesLemRN_right hΩ hfin.2 hT,
    volume_inter_preimage_inducedLeftDegSet hΩ hfin.1,
    volume_inter_preimage_inducedRightDegSet hΩ hfin.2⟩
end Measurability

section FinDegTile
private lemma tsum_fiber_sub_mul_eq {f : ℝ → ℂ} {γ : ℝ} (hγ : γ ≠ 0) {x : ℝ}
    {a : AddCircle γ} (hxa : (x : AddCircle γ) = a) :
    (∑' y : {y ∈ Function.support f | (y : AddCircle γ) = a}, f y.1) = ∑' k : ℤ, f (x - k * γ) := by
  classical
  let S : Set ℝ := {y ∈ Function.support f | (y : AddCircle γ) = a}
  let K : Set ℤ := {k : ℤ | x - k * γ ∈ Function.support f}
  have hex : ∀ y : S, ∃ k : ℤ, k • γ = -y.1 + x := fun y ↦
    AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (y.2.2.trans hxa.symm))
  have hmemS : ∀ k : K, x - (k.1 : ℝ) * γ ∈ S := fun k ↦ ⟨k.2, by
    rw [← hxa, QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k.1, by simp [zsmul_eq_mul]⟩⟩
  have hspec (y : S) : ((Classical.choose (hex y) : ℤ) : ℝ) * γ = -y.1 + x := by
    simpa [zsmul_eq_mul] using Classical.choose_spec (hex y)
  let e : K ≃ S :=
    { toFun k := ⟨x - k.1 * γ, hmemS k⟩
      invFun y := ⟨Classical.choose (hex y), by
        have heq : x - ((Classical.choose (hex y) : ℤ) : ℝ) * γ = y.1 := by linarith [hspec y]
        change Classical.choose (hex y) ∈ K; simp only [K, mem_ofPred_eq, heq]; exact y.2.1⟩
      left_inv k := by
        ext; exact_mod_cast mul_right_cancel₀ hγ (by linarith [hspec ⟨x - k.1 * γ, hmemS k⟩] :
          ((Classical.choose (hex ⟨x - k.1 * γ, hmemS k⟩) : ℤ) : ℝ) * γ = (k.1 : ℝ) * γ)
      right_inv y := by ext; dsimp only; linarith [hspec y] }
  rw [show (∑' y : S, f y.1) = ∑' k : K, f (x - k.1 * γ) from by rw [← e.tsum_eq]; rfl,
    tsum_subtype K (fun k : ℤ ↦ f (x - k * γ))]
  exact tsum_congr fun k ↦ if hk : k ∈ K then by simp [hk]
    else by simp [hk, Function.notMem_support.mp hk]
/-- Null-set modification to finite degrees: any measurable `f₀ : ℝ → ℂ` with finite-measure support
satisfying `SimultaneousTile f₀ α β p q` (`0 < α, β`) admits an a.e.-equal measurable `f` with
`support f ⊆ support f₀`, `FiniteDegrees α β (support f)`, and pointwise fiber sums `p` and `q`. -/
theorem lemFinDegTile {f₀ : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hf₀ : Measurable f₀)
    (hsupp₀ : volume (Function.support f₀) ≠ ⊤) {p q : ℂ} (htile : SimultaneousTile f₀ α β p q) :
    ∃ f : ℝ → ℂ, Measurable f ∧ f =ᵐ[volume] f₀ ∧ Function.support f ⊆ Function.support f₀ ∧
      FiniteDegrees α β (Function.support f) ∧ SimultaneousTile f α β p q ∧
      (∀ x ∈ Function.support f,
        Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) ∧ (∑' k : ℤ, f (x - k * α)) = p ∧
        Summable (fun k : ℤ ↦ ‖f (x - k * β)‖) ∧ (∑' k : ℤ, f (x - k * β)) = q) ∧
      (∀ a ∈ inducedLeftVerts α (Function.support f),
        (∑' y : {y ∈ Function.support f | (y : AddCircle α) = a}, f y.1) = p) ∧
      (∀ b ∈ inducedRightVerts β (Function.support f),
        (∑' y : {y ∈ Function.support f | (y : AddCircle β) = b}, f y.1) = q) := by
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩; let Ω₀ := Function.support f₀
  let X₀ : Set ℝ := {x : ℝ | {k : ℤ | x - k * α ∈ Ω₀}.Finite ∧
    Summable (fun k : ℤ ↦ ‖f₀ (x - k * α)‖) ∧ (∑' k : ℤ, f₀ (x - k * α)) = p ∧
    {k : ℤ | x - k * β ∈ Ω₀}.Finite ∧
    Summable (fun k : ℤ ↦ ‖f₀ (x - k * β)‖) ∧ (∑' k : ℤ, f₀ (x - k * β)) = q}
  have hX₀_ae : ∀ᵐ x ∂volume, x ∈ X₀ := by
    filter_upwards [AddCircle.ae_real_finite_mem_sub_mul_of_measure_ne_top (p := α) hsupp₀,
      tilesProgReal_iff.mp htile.left,
      AddCircle.ae_real_finite_mem_sub_mul_of_measure_ne_top (p := β) hsupp₀,
      tilesProgReal_iff.mp htile.right] with x h1 ⟨h2a, h2b⟩ h3 ⟨h4a, h4b⟩
    exact ⟨h1, h2a, h2b, h3, h4a, h4b⟩
  obtain ⟨N₀, hX₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hX₀_ae)
  let N : Set ℝ := ⋃ nm : ℤ × ℤ, (fun x : ℝ ↦ x + nm.1 * α + nm.2 * β) ⁻¹' N₀
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun _ ↦ hN₀_meas.preimage ((measurable_id.add_const _).add_const _)
  have hN_null : volume N = 0 := measure_iUnion_null fun nm ↦ by
    simpa only [add_assoc, hN₀_null] using
      (measurePreserving_add_right volume ((nm.1 : ℝ) * α + (nm.2 : ℝ) * β)).measure_preimage
        hN₀_meas.nullMeasurableSet
  let X : Set ℝ := Nᶜ
  have hX_ae : ∀ᵐ x ∂volume, x ∈ X := ae_iff.mpr (by simpa [X] using hN_null)
  have hX_sub : X ⊆ X₀ := fun x hx ↦ by
    by_contra hx0; exact hx (mem_iUnion.mpr ⟨(0, 0), by simpa using hX₀_sub hx0⟩)
  have hX_shift : ∀ {x : ℝ}, x ∈ X → ∀ m n : ℤ, x + m * α + n * β ∈ X := fun {x} hx m n hmem ↦ by
    obtain ⟨⟨k, l⟩, hkl⟩ := mem_iUnion.mp hmem
    refine hx (mem_iUnion.mpr ⟨(k + m, l + n), ?_⟩)
    have heq : x + ((k + m : ℤ) : ℝ) * α + ((l + n : ℤ) : ℝ) * β =
        x + (m : ℝ) * α + (n : ℝ) * β + (k : ℝ) * α + (l : ℝ) * β := by push_cast; ring
    simpa only [mem_preimage, heq] using hkl
  let f : ℝ → ℂ := X.indicator f₀
  have hfae : f =ᵐ[volume] f₀ := hX_ae.mono fun x hx ↦ indicator_of_mem hx f₀
  have hsupp_sub : Function.support f ⊆ Ω₀ := fun x hx ↦ by
    by_contra hn; exact hx (by simp [f, Function.notMem_support.mp hn])
  have hsupp_X : Function.support f ⊆ X := fun _ hx ↦
    not_not.mp fun hn ↦ hx (indicator_of_notMem hn f₀)
  have hfin_side : ∀ {γ : ℝ}, (∀ x ∈ X, {k : ℤ | x - k * γ ∈ Ω₀}.Finite) →
      ∀ a : AddCircle γ, {y ∈ Function.support f | (y : AddCircle γ) = a}.Finite := by
    intro γ hxγ a; by_cases hne : {y ∈ Function.support f | (y : AddCircle γ) = a}.Nonempty
    · obtain ⟨x, hxsupp, rfl⟩ := hne
      refine ((hxγ x (hsupp_X hxsupp)).image (fun k : ℤ ↦ x - k * γ)).subset fun y ⟨hy, hyx⟩ ↦ ?_
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hyx)
      have hk' : (k : ℝ) * γ = -y + x := by simpa [zsmul_eq_mul] using hk
      have heq : x - (k : ℝ) * γ = y := by linarith
      exact ⟨k, by rw [mem_ofPred_eq, heq]; exact hsupp_sub hy, heq⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact finite_empty
  have hpoint : ∀ x ∈ Function.support f,
      Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) ∧ (∑' k : ℤ, f (x - k * α)) = p ∧
      Summable (fun k : ℤ ↦ ‖f (x - k * β)‖) ∧ (∑' k : ℤ, f (x - k * β)) = q := fun x hx ↦ by
    have hxX := hsupp_X hx; have hx₀ := hX_sub hxX
    have heqα : ∀ k : ℤ, f (x - k * α) = f₀ (x - k * α) := fun k ↦
      indicator_of_mem (by simpa [sub_eq_add_neg] using hX_shift hxX (-k) 0) f₀
    have heqβ : ∀ k : ℤ, f (x - k * β) = f₀ (x - k * β) := fun k ↦
      indicator_of_mem (by simpa [sub_eq_add_neg] using hX_shift hxX 0 (-k)) f₀
    exact ⟨hx₀.2.1.congr (fun k ↦ congrArg (‖·‖) (heqα k).symm), (tsum_congr heqα).trans hx₀.2.2.1,
      hx₀.2.2.2.2.1.congr (fun k ↦ congrArg (‖·‖) (heqβ k).symm),
      (tsum_congr heqβ).trans hx₀.2.2.2.2.2⟩
  refine ⟨f, hf₀.indicator hN_meas.compl, hfae, hsupp_sub,
    ⟨hfin_side fun x hx ↦ (hX_sub hx).1, hfin_side fun x hx ↦ (hX_sub hx).2.2.2.1⟩,
    htile.congr_ae hfae.symm, hpoint, ?_, ?_⟩
  · rintro a ⟨x, hx, hxa⟩; rw [← (hpoint x hx).2.1]; exact tsum_fiber_sub_mul_eq hα.ne' hxa
  · rintro b ⟨x, hx, hxb⟩; rw [← (hpoint x hx).2.2.2]; exact tsum_fiber_sub_mul_eq hβ.ne' hxb
end FinDegTile


end Papers.arxiv_2211_16058
