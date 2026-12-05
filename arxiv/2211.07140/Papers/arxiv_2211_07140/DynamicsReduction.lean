module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.TilingReduction
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions

import Mathlib.Tactic.Abel

/-!
# Topological Dynamical Systems and Conjugacy Reduction (Section 3 & Corollary 3.1)

Formalizes Section 3 and Corollary 3.1 of Meyerovitch,
Sanadhya, and Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`).

## Main declarations

- `Papers.arxiv_2211_07140.toSetTuple`, `Papers.arxiv_2211_07140.TileSpace`,
  `Papers.arxiv_2211_07140.TileZeroSpace`: Cantor product space `(Fin k → (Γ → Bool))`
  modeling $(2^\Gamma)^k$, together with the closed tile spaces $\mathrm{Tile}(F_1, \dots,
  F_k; \Gamma)$ and $\mathrm{Tile}_0(F_1, \dots, F_k; \Gamma)$.
- `Papers.arxiv_2211_07140.shiftHomeo`, `Papers.arxiv_2211_07140.shiftActionPi`,
  `Papers.arxiv_2211_07140.shiftAction`, `Papers.arxiv_2211_07140.scaledShiftAction`,
  `Papers.arxiv_2211_07140.restrictTileActionPi`,
  `Papers.arxiv_2211_07140.restrictTileScaledAction`: continuous $\mathbb{Z}^d$-shift actions
  $\sigma^{(\pi)}, \sigma, \sigma^{(N)}$ on $(2^\Gamma)^k$, $(2^{\mathbb{Z}^d})^k$, and their
  compact invariant tile subspaces.
- `Papers.arxiv_2211_07140.isClosed_tileSpace`,
  `Papers.arxiv_2211_07140.compactSpace_tileSpace`,
  `Papers.arxiv_2211_07140.tileSpace_shiftActionPi_invariant`:
  $\mathrm{Tile}(F_1, \dots, F_k; \Gamma)$ is a closed, compact, $\sigma^{(\pi)}$-invariant
  subset of $(2^\Gamma)^k$.
- `Papers.arxiv_2211_07140.nonnegBoxFinset`, `Papers.arxiv_2211_07140.nonnegBoxFinset_card`,
  `Papers.arxiv_2211_07140.nonnegBoxFinset_isFundamentalDomain`: the cube
  $D_N = \{0, \dots, N-1\}^d \subset \mathbb{Z}^d$ of cardinality $N^d$ forming a fundamental
  domain for $N \mathbb{Z}^d$.
- `Papers.arxiv_2211_07140.tileShiftPiece`: clopen $\sigma^{(N)}$-invariant pieces
  $X_t = \bigcup_{v \in N\mathbb{Z}^d + t} \sigma_v(\mathrm{Tile}_0(\tilde F_1, \dots, \tilde F_k;
  \mathbb{Z}^d))$ partitioning $\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d)$.
- `Papers.arxiv_2211_07140.dynamics_reduction_of_zero_mem`,
  `Papers.arxiv_2211_07140.dynamics_reduction`: **Corollary 3.1**, proving topological conjugacy of
  $(\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d), \sigma^{(N)})$ with
  $(\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \times \{1, \dots, N^d\}, \sigma^{(\pi)} \times
  \mathrm{Id})$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  - Lines 450–458: `toSetTuple`, `TileSpace`, `shiftHomeo`, `shiftActionPi`,
    `isClosed_tileSpace`, `compactSpace_tileSpace`, `tileSpace_shiftActionPi_invariant`.
  - Lines 461–478: `shiftAction`, `scaledShiftAction`, `nonnegBoxFinset`, `tileShiftPiece`.
  -  (lines 481–485): `dynamics_reduction_of_zero_mem`,
    `dynamics_reduction`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set Topology
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Cantor Cube Representation, Shift Actions, and Closedness of Tile Spaces -/

section ShiftDynamics

/-- Conversion from a tuple of Boolean indicator functions `Fin k → (Γ → Bool)` in $(2^\Gamma)^k$
to a tuple of sets `Fin k → Set Γ`. -/
def toSetTuple {k : ℕ} {Γ : Type*} (A : Fin k → (Γ → Bool)) : Fin k → Set Γ :=
  fun j ↦ {g : Γ | A j g = true}

@[simp, grind =]
theorem mem_toSetTuple_iff {k : ℕ} {Γ : Type*} (A : Fin k → (Γ → Bool)) (j : Fin k) (g : Γ) :
    g ∈ toSetTuple A j ↔ A j g = true :=
  Iff.rfl

/-- Classical inverse `Fin k → Set Γ → Fin k → (Γ → Bool)`. -/
noncomputable def ofSetTuple {k : ℕ} {Γ : Type*} (A : Fin k → Set Γ) : Fin k → (Γ → Bool) :=
  fun j g ↦ by classical exact decide (g ∈ A j)

@[simp]
theorem toSetTuple_ofSetTuple {k : ℕ} {Γ : Type*} (A : Fin k → Set Γ) :
    toSetTuple (ofSetTuple A) = A := by
  ext j g
  classical
  simp [toSetTuple, ofSetTuple]

@[simp]
theorem ofSetTuple_toSetTuple {k : ℕ} {Γ : Type*} (A : Fin k → (Γ → Bool)) :
    ofSetTuple (toSetTuple A) = A := by
  ext j g
  classical
  cases h : A j g <;> simp [toSetTuple, ofSetTuple, h]

/-- Co-tile space $\mathrm{Tile}(F_1, \dots, F_k; E)$ realized inside the compact Cantor product
$(2^\Gamma)^k \cong \mathrm{Fin}\, k \to (\Gamma \to \mathrm{Bool})$. -/
def TileSpace {k : ℕ} {Γ : Type*} [AddCommGroup Γ] (F : Fin k → Finset Γ) (E : Set Γ) :
    Set (Fin k → (Γ → Bool)) :=
  {A | toSetTuple A ∈ Tile (fun j ↦ (F j : Set Γ)) E}

@[simp, grind =]
theorem mem_tileSpace_iff {k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {F : Fin k → Finset Γ} {E : Set Γ} {A : Fin k → (Γ → Bool)} :
    A ∈ TileSpace F E ↔ toSetTuple A ∈ Tile (fun j ↦ (F j : Set Γ)) E :=
  Iff.rfl

/-- Origin-anchored co-tile space $\mathrm{Tile}_0(F_1, \dots, F_k; E)$ realized inside the
compact Cantor product $(2^\Gamma)^k$. -/
def TileZeroSpace {k : ℕ} {Γ : Type*} [AddCommGroup Γ] (F : Fin k → Finset Γ) (E : Set Γ) :
    Set (Fin k → (Γ → Bool)) :=
  {A | toSetTuple A ∈ TileZero (fun j ↦ (F j : Set Γ)) E}

@[simp, grind =]
theorem mem_tileZeroSpace_iff {k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {F : Fin k → Finset Γ} {E : Set Γ} {A : Fin k → (Γ → Bool)} :
    A ∈ TileZeroSpace F E ↔ toSetTuple A ∈ TileZero (fun j ↦ (F j : Set Γ)) E :=
  Iff.rfl

/-- Translation homeomorphism $A \mapsto (A_1 + g, \dots, A_k + g)$ on $(2^\Gamma)^k$ equipped
with the Cantor product topology. -/
def shiftHomeo {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (g : Γ) :
    (Fin k → (Γ → Bool)) ≃ₜ (Fin k → (Γ → Bool)) where
  toFun A j x := A j (-g + x)
  invFun A j x := A j (g + x)
  left_inv A := by ext j x; simp [← add_assoc]
  right_inv A := by ext j x; simp [← add_assoc]
  continuous_toFun := continuous_pi fun j ↦ continuous_pi fun x ↦
    (continuous_apply (-g + x)).comp (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦ continuous_pi fun x ↦
    (continuous_apply (g + x)).comp (continuous_apply j)

@[simp, grind =]
theorem shiftHomeo_apply {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (g : Γ)
    (A : Fin k → (Γ → Bool)) (j : Fin k) (x : Γ) :
    shiftHomeo g A j x = A j (-g + x) :=
  rfl

@[simp, grind =]
theorem toSetTuple_shiftHomeo {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (g : Γ)
    (A : Fin k → (Γ → Bool)) (j : Fin k) :
    toSetTuple (shiftHomeo g A) j = g +ᵥ toSetTuple A j := by
  ext x
  simp only [mem_toSetTuple_iff, shiftHomeo_apply, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun hx ↦ ⟨-g + x, hx, by abel⟩,
    fun ⟨y, hy, hyx⟩ ↦ by
      have hy_eq : -g + x = y := by rw [← hyx]; abel
      rwa [hy_eq]⟩

@[simp]
theorem shiftHomeo_zero {Γ : Type*} [AddCommGroup Γ] {k : ℕ} :
    shiftHomeo (0 : Γ) (k := k) = Homeomorph.refl _ := by
  ext A j x; simp

@[simp]
theorem shiftHomeo_add {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (g₁ g₂ : Γ)
    (A : Fin k → (Γ → Bool)) :
    shiftHomeo (g₁ + g₂) A = shiftHomeo g₁ (shiftHomeo g₂ A) := by
  ext j x; simp [add_assoc]

/-- Group homomorphism $\sigma^{(\pi)} : \mathbb{Z}^d \to^* \mathrm{Homeo}((2^\Gamma)^k)$ defined
by $\sigma^{(\pi)}_v(A_1, \dots, A_k) = (A_1 + \pi(v), \dots, A_k + \pi(v))$. -/
def shiftActionPi {d k : ℕ} {Γ : Type*} [AddCommGroup Γ] (π : (Fin d → ℤ) →+ Γ) :
    Multiplicative (Fin d → ℤ) →*
      ((Fin k → (Γ → Bool)) ≃ₜ (Fin k → (Γ → Bool))) where
  toFun v := shiftHomeo (π (Multiplicative.toAdd v))
  map_one' := by ext A j x; simp
  map_mul' u v := by ext A j x; simp [add_assoc]

@[simp, grind =]
theorem shiftActionPi_apply {d k : ℕ} {Γ : Type*} [AddCommGroup Γ] (π : (Fin d → ℤ) →+ Γ)
    (v : Multiplicative (Fin d → ℤ)) (A : Fin k → (Γ → Bool)) :
    shiftActionPi π v A = shiftHomeo (π (Multiplicative.toAdd v)) A :=
  rfl

/-- Standard shift action $\sigma : \mathbb{Z}^d \to^* \mathrm{Homeo}((2^{\mathbb{Z}^d})^k)$,
$\sigma_v(A_1, \dots, A_k) = (A_1 + v, \dots, A_k + v)$. -/
def shiftAction {d k : ℕ} :
    Multiplicative (Fin d → ℤ) →*
      ((Fin k → ((Fin d → ℤ) → Bool)) ≃ₜ (Fin k → ((Fin d → ℤ) → Bool))) :=
  shiftActionPi (AddMonoidHom.id (Fin d → ℤ))

@[simp, grind =]
theorem shiftAction_apply {d k : ℕ} (v : Multiplicative (Fin d → ℤ))
    (A : Fin k → ((Fin d → ℤ) → Bool)) :
    shiftAction v A = shiftHomeo (Multiplicative.toAdd v) A :=
  rfl

/-- Scaled shift action $\sigma^{(N)} : \mathbb{Z}^d \to^* \mathrm{Homeo}((2^{\mathbb{Z}^d})^k)$,
$\sigma^{(N)}_v(A_1, \dots, A_k) = (A_1 + N v, \dots, A_k + N v)$. -/
def scaledShiftAction {d k : ℕ} (N : ℕ) :
    Multiplicative (Fin d → ℤ) →*
      ((Fin k → ((Fin d → ℤ) → Bool)) ≃ₜ (Fin k → ((Fin d → ℤ) → Bool))) :=
  shiftActionPi (nsmulAddMonoidHom N)

@[simp, grind =]
theorem scaledShiftAction_apply {d k : ℕ} (N : ℕ) (v : Multiplicative (Fin d → ℤ))
    (A : Fin k → ((Fin d → ℤ) → Bool)) :
    scaledShiftAction N v A = shiftHomeo (N • Multiplicative.toAdd v) A :=
  rfl

/-- For any finite tile tuple $(F_1, \dots, F_k)$, $\mathrm{Tile}(F_1, \dots, F_k; \Gamma)$ is a
closed subset of $(2^\Gamma)^k$ in the product topology. -/
theorem isClosed_tileSpace {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Finset Γ) :
    IsClosed (TileSpace F Set.univ) := by
  classical
  have heq : TileSpace F Set.univ =
      ⋂ x : Γ, {A : Fin k → (Γ → Bool) |
        ∃! p : Σ j : Fin k, F j, A p.1 (x - p.2.1) = true} := by
    ext A
    rw [mem_tileSpace_iff, mem_tile_iff, Set.mem_iInter]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hds, hdisj, hunion⟩ x
      have hx : x ∈ ⋃ j : Fin k, (F j : Set Γ) + toSetTuple A j := hunion ▸ Set.mem_univ x
      obtain ⟨_, ⟨j, rfl⟩, f, hf, a, ha, hfa⟩ := hx
      have hsub : x - f ∈ toSetTuple A j := by
        have : a = x - f := eq_sub_of_add_eq' hfa
        rwa [← this]
      refine ⟨⟨j, ⟨f, hf⟩⟩, hsub, fun ⟨j', ⟨f', hf'⟩⟩ hsub' ↦ ?_⟩
      have heq_sum : f' + (x - f') = f + (x - f) := by abel
      by_cases hjj' : j' = j
      · subst hjj'
        have hf_eq := ((isDirectSum_iff.mp (hds j')).2.1 f' hf' (x - f') hsub'
          f hf (x - f) hsub heq_sum).1
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hf_eq))
      · exfalso
        exact Set.disjoint_left.mp (hdisj hjj')
          ⟨f', hf', x - f', hsub', rfl⟩ ⟨f, hf, x - f, hsub, heq_sum.symm⟩
    · intro hall
      refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · rw [isDirectSum_add_iff]
        intro f₁ hf₁ a₁ ha₁ f₂ hf₂ a₂ ha₂ heq
        obtain ⟨_, _, huniq⟩ := hall (f₁ + a₁)
        have h1 : (⟨j, ⟨f₁, hf₁⟩⟩ : Σ l : Fin k, F l) = ⟨j, ⟨f₂, hf₂⟩⟩ := by
          have hp₁ := huniq ⟨j, ⟨f₁, hf₁⟩⟩ (by simpa [add_sub_cancel_left] using ha₁)
          have hp₂ := huniq ⟨j, ⟨f₂, hf₂⟩⟩ (by
            have hsub2 : f₁ + a₁ - f₂ = a₂ := by rw [heq]; exact add_sub_cancel_left f₂ a₂
            change A j (f₁ + a₁ - f₂) = true
            rw [hsub2]
            exact ha₂)
          exact hp₁.trans hp₂.symm
        have hf_eq : f₁ = f₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
        subst hf_eq
        exact ⟨rfl, add_left_cancel heq⟩
      · rw [Function.onFun, Set.disjoint_left]
        rintro x ⟨fi, hfi, ai, hai, rfl⟩ ⟨fj, hfj, aj, haj, heq⟩
        change fj + aj = fi + ai at heq
        obtain ⟨_, _, huniq⟩ := hall (fi + ai)
        have hp₁ := huniq ⟨i, ⟨fi, hfi⟩⟩ (by simpa [add_sub_cancel_left] using hai)
        have hp₂ := huniq ⟨j, ⟨fj, hfj⟩⟩ (by
          have hsub2 : fi + ai - fj = aj := by rw [← heq]; exact add_sub_cancel_left fj aj
          change A j (fi + ai - fj) = true
          rw [hsub2]
          exact haj)
        exact hij (congrArg Sigma.fst (hp₁.trans hp₂.symm))
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨⟨j, ⟨f, hf⟩⟩, hxf, _⟩ := hall x
        exact ⟨j, f, hf, x - f, hxf, add_sub_cancel f x⟩
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  let ev : (Fin k → (Γ → Bool)) → ((Σ j : Fin k, F j) → Bool) :=
    fun A p ↦ A p.1 (x - p.2.1)
  have hev_cont : Continuous ev :=
    continuous_pi fun p ↦ (continuous_apply (x - p.2.1)).comp (continuous_apply p.1)
  let good : Set ((Σ j : Fin k, F j) → Bool) := {w | ∃! p, w p = true}
  have hgood_cl : IsClosed good := (Set.toFinite good).isClosed
  exact hgood_cl.preimage hev_cont

/-- Compactness of $\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \subseteq (2^\Gamma)^k$ as a
closed subspace of a compact Cantor product. -/
theorem compactSpace_tileSpace {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Finset Γ) :
    CompactSpace ↥(TileSpace F Set.univ) :=
  isCompact_iff_compactSpace.mp (isClosed_tileSpace F).isCompact

/-- Translation invariance of $\mathrm{Tile}(F_1, \dots, F_k; \Gamma)$ under $\sigma^{(\pi)}_v$. -/
theorem tileSpace_shiftActionPi_invariant {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (F : Fin k → Finset Γ) (v : Multiplicative (Fin d → ℤ)) :
    Set.MapsTo (shiftActionPi π v) (TileSpace F Set.univ) (TileSpace F Set.univ) := by
  intro A hA
  rw [mem_tileSpace_iff] at hA ⊢
  have htu : toSetTuple (shiftActionPi π v A) =
      fun j ↦ π (Multiplicative.toAdd v) +ᵥ toSetTuple A j := by
    ext j x; simp
  rw [htu]
  exact Tile.vadd_univ hA (π (Multiplicative.toAdd v))

/-- Restricted continuous $\mathbb{Z}^d$-action $\sigma^{(\pi)}$ on the compact space
$\mathrm{Tile}(F_1, \dots, F_k; \Gamma)$. -/
def restrictTileActionPi {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (F : Fin k → Finset Γ) :
    Multiplicative (Fin d → ℤ) →*
      (↥(TileSpace F Set.univ) ≃ₜ ↥(TileSpace F Set.univ)) where
  toFun v :=
    { toFun A := ⟨shiftActionPi π v A.1, tileSpace_shiftActionPi_invariant π F v A.2⟩
      invFun A := ⟨shiftActionPi π v⁻¹ A.1, tileSpace_shiftActionPi_invariant π F v⁻¹ A.2⟩
      left_inv A := Subtype.ext <| by
        dsimp [shiftActionPi, shiftHomeo]
        ext j x
        simp
      right_inv A := Subtype.ext <| by
        dsimp [shiftActionPi, shiftHomeo]
        ext j x
        simp
      continuous_toFun :=
        ((shiftActionPi π v).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((shiftActionPi π v⁻¹).continuous.comp continuous_subtype_val).subtype_mk _ }
  map_one' := by ext A j x; simp
  map_mul' u v := by ext A j x; simp

@[simp, grind =]
theorem restrictTileActionPi_apply {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (F : Fin k → Finset Γ) (v : Multiplicative (Fin d → ℤ))
    (A : ↥(TileSpace F Set.univ)) :
    (restrictTileActionPi π F v A : Fin k → (Γ → Bool)) = shiftActionPi π v A.1 :=
  rfl

/-- Restricted continuous $\mathbb{Z}^d$-action $\sigma^{(N)}$ on the compact space
$\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d)$. -/
def restrictTileScaledAction {d k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ)) (N : ℕ) :
    Multiplicative (Fin d → ℤ) →*
      (↥(TileSpace F_tilde Set.univ) ≃ₜ ↥(TileSpace F_tilde Set.univ)) :=
  restrictTileActionPi (nsmulAddMonoidHom N) F_tilde

@[simp, grind =]
theorem restrictTileScaledAction_apply {d k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ))
    (N : ℕ) (v : Multiplicative (Fin d → ℤ)) (A : ↥(TileSpace F_tilde Set.univ)) :
    (restrictTileScaledAction F_tilde N v A : Fin k → ((Fin d → ℤ) → Bool)) =
      scaledShiftAction N v A.1 :=
  rfl

end ShiftDynamics

/-! ### Cube Fundamental Domain $D_N = \{0, \dots, N-1\}^d$ -/

section NonnegBox

/-- The $d$-dimensional cube $D_N := \{0, \dots, N-1\}^d \subset \mathbb{Z}^d$. -/
def nonnegBoxFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ (Finset.range N).map ⟨Nat.cast, Nat.cast_injective⟩

theorem mem_nonnegBoxFinset_iff {d N : ℕ} {v : Fin d → ℤ} :
    v ∈ nonnegBoxFinset d N ↔ ∀ i : Fin d, 0 ≤ v i ∧ v i < (N : ℤ) := by
  simp only [nonnegBoxFinset, Fintype.mem_piFinset, Finset.mem_map, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  constructor
  · intro h i
    obtain ⟨k, hk, hkv⟩ := h i
    rw [← hkv]
    exact ⟨Nat.cast_nonneg k, by omega⟩
  · intro h i
    exact ⟨(v i).toNat, by have := h i; omega, Int.toNat_of_nonneg (h i).1⟩

theorem nonnegBoxFinset_card (d N : ℕ) : (nonnegBoxFinset d N).card = N ^ d := by
  simp [nonnegBoxFinset, Fintype.card_piFinset]

/-- The cube $D_N = \{0, \dots, N-1\}^d$ is a fundamental domain for $N \mathbb{Z}^d$ whenever
$N > 0$. -/
theorem nonnegBoxFinset_isFundamentalDomain {d N : ℕ} (hN : 0 < N) :
    IsFundamentalDomain (nonnegBoxFinset d N : Set (Fin d → ℤ)) (scaleSubgroup N ⊤) := by
  rw [isFundamentalDomain_def, isDirectSum_iff]
  have hNpos : (0 : ℤ) < N := by omega
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro t₁ ht₁ _ ⟨q₁, _, rfl⟩ t₂ ht₂ _ ⟨q₂, _, rfl⟩ heq
    rw [Finset.mem_coe, mem_nonnegBoxFinset_iff] at ht₁ ht₂
    have hq : q₁ = q₂ := by
      ext i
      have hi : t₁ i + (N : ℤ) * q₁ i = t₂ i + (N : ℤ) * q₂ i := congrFun heq i
      have h1 := ht₁ i
      have h2 := ht₂ i
      have hdiff : t₁ i - t₂ i = (N : ℤ) * (q₂ i - q₁ i) := by rw [mul_sub]; omega
      have htri : q₂ i - q₁ i ≤ -1 ∨ q₂ i - q₁ i = 0 ∨ 1 ≤ q₂ i - q₁ i := by omega
      rcases htri with hlt | heq0 | hgt
      · have hle : (N : ℤ) * (q₂ i - q₁ i) ≤ -(N : ℤ) := by nlinarith
        omega
      · omega
      · have hge : (N : ℤ) ≤ (N : ℤ) * (q₂ i - q₁ i) := by nlinarith
        omega
    subst hq
    exact ⟨add_right_cancel heq, rfl⟩
  · intro z _
    let q : Fin d → ℤ := fun i ↦ z i / (N : ℤ)
    let r : Fin d → ℤ := fun i ↦ z i % (N : ℤ)
    refine ⟨r, ?_, nsmulAddMonoidHom N q, ⟨q, trivial, rfl⟩, ?_⟩
    · rw [Finset.mem_coe, mem_nonnegBoxFinset_iff]
      intro i
      exact ⟨Int.emod_nonneg (z i) hNpos.ne', Int.emod_lt_of_pos (z i) hNpos⟩
    · ext i
      change z i % (N : ℤ) + (N : ℤ) * (z i / (N : ℤ)) = z i
      exact Int.emod_add_mul_ediv (z i) (N : ℤ)

end NonnegBox

/-! ### Clopen Shift Pieces and Topological Conjugacy (Corollary 3.1) -/

section ConjugacyReduction

/-- Clopen shift piece $X_t := \bigcup_{v \in N \mathbb{Z}^d + t}
\sigma_v(\mathrm{Tile}_0(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d))$ in $(2^{\mathbb{Z}^d})^k$.
-/
def tileShiftPiece {d k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ)) (N : ℕ)
    (t : Fin d → ℤ) : Set (Fin k → ((Fin d → ℤ) → Bool)) :=
  ⋃ v ∈ (t +ᵥ (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))),
    (shiftAction (Multiplicative.ofAdd v)) '' TileZeroSpace F_tilde Set.univ

theorem mem_tileShiftPiece_iff {d k : ℕ} {F_tilde : Fin k → Finset (Fin d → ℤ)}
    {N : ℕ} {t : Fin d → ℤ} {A : Fin k → ((Fin d → ℤ) → Bool)} :
    A ∈ tileShiftPiece F_tilde N t ↔
      ∃ v ∈ (t +ᵥ (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))),
        ∃ B ∈ TileZeroSpace F_tilde Set.univ, shiftAction (Multiplicative.ofAdd v) B = A := by
  simp [tileShiftPiece]

private lemma tileShiftPiece_subset_tileSpace {d k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ))
    (N : ℕ) (t : Fin d → ℤ) :
    tileShiftPiece F_tilde N t ⊆ TileSpace F_tilde Set.univ := by
  intro A hA
  rw [mem_tileShiftPiece_iff] at hA
  obtain ⟨v, _, B, hB, rfl⟩ := hA
  rw [mem_tileSpace_iff, show toSetTuple (shiftAction (Multiplicative.ofAdd v) B) =
      fun j ↦ v +ᵥ toSetTuple B j from by ext j x; simp]
  rw [mem_tileZeroSpace_iff, mem_tileZero_iff] at hB
  exact Tile.vadd_univ hB.1 v

private lemma tileShiftPiece_eq_finite_witness {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (t : Fin d → ℤ) (A : Fin k → ((Fin d → ℤ) → Bool))
    (hA : A ∈ TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ) :
    A ∈ tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N t ↔
      ∃ j : Fin k, ∃ f ∈ reducedTile π hsurj hD N T_tuple F j,
        A j (-f) = true ∧ (-f - t) ∈ scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) := by
  let F_tilde := reducedTile π hsurj hD N T_tuple F
  have h0_tilde : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ (F_tilde j : Set (Fin d → ℤ)) := by
    intro j; dsimp [F_tilde]; rw [coe_reducedTile]; exact Or.inr (hT0 ⟨k + j.1, by omega⟩)
  constructor
  · intro hmem
    rw [mem_tileShiftPiece_iff] at hmem
    obtain ⟨v, hv, B, hB, rfl⟩ := hmem
    have hB_img : toSetTuple B ∈
        (fun C ↦ scaleTuple N (preimageTuple π C)) '' TileZero (fun j ↦ (F j : Set Γ)) Set.univ :=
      hred F h0 ▸ (mem_tileZeroSpace_iff.mp hB)
    obtain ⟨C, _, hCB⟩ := hB_img
    have hA_cov : (0 : Fin d → ℤ) ∈
        ⋃ j : Fin k, (F_tilde j : Set (Fin d → ℤ)) +
          toSetTuple (shiftAction (Multiplicative.ofAdd v) B) j := by
      have htile := (mem_tileSpace_iff.mp hA)
      exact (mem_tile_iff.mp htile).2.2 ▸ Set.mem_univ 0
    obtain ⟨_, ⟨j, rfl⟩, f, hf, a, ha, hfa⟩ := hA_cov
    have ha_eq : a = -f := eq_neg_of_add_eq_zero_right hfa
    subst ha_eq
    refine ⟨j, f, hf, ha, ?_⟩
    rw [mem_toSetTuple_iff, shiftAction_apply, shiftHomeo_apply] at ha
    have hmemB : -v + -f ∈ toSetTuple B j := ha
    dsimp only at hCB
    rw [← hCB, scaleTuple_apply, mem_scaleSet_iff] at hmemB
    obtain ⟨u, _, hu⟩ := hmemB
    obtain ⟨w, hw, hwv⟩ := hv
    have hw_mem : w ∈ (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := hw
    have hu_mem : nsmulAddMonoidHom N u ∈
        (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := ⟨u, trivial, rfl⟩
    have hdiff : -f - t = nsmulAddMonoidHom N u + w := by
      have hv_eq : t + w = v := hwv
      have hu_eq : nsmulAddMonoidHom N u = -v + -f := hu
      calc -f - t = (-v + -f) + (v - t) := by abel
        _ = nsmulAddMonoidHom N u + w := by rw [hu_eq, ← hv_eq]; abel
    rw [hdiff]
    exact (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ))).add_mem hu_mem hw_mem
  · rintro ⟨j, f, hf, haf, hft⟩
    rw [mem_tileShiftPiece_iff]
    refine ⟨-f, ?_, shiftAction (Multiplicative.ofAdd f) A, ?_, ?_⟩
    · refine ⟨-f - t, hft, ?_⟩
      change t + (-f - t) = -f
      abel
    · rw [mem_tileZeroSpace_iff, mem_tileZero_iff_of_zero_mem h0_tilde]
      refine ⟨?_, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      · have htu : toSetTuple (shiftAction (Multiplicative.ofAdd f) A) =
            fun i ↦ f +ᵥ toSetTuple A i := by
          ext i x; simp
        rw [htu]
        exact Tile.vadd_univ (mem_tileSpace_iff.mp hA) f
      · rw [mem_toSetTuple_iff, shiftAction_apply, shiftHomeo_apply]
        simpa [neg_add_cancel] using haf
    · ext i x; dsimp [shiftAction, shiftActionPi, shiftHomeo]; simp

private lemma isClopen_tileShiftPiece_aux {d k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ))
    (N : ℕ) (t : Fin d → ℤ) :
    IsClopen {A : Fin k → ((Fin d → ℤ) → Bool) |
      ∃ j : Fin k, ∃ f ∈ F_tilde j,
        A j (-f) = true ∧ (-f - t) ∈ scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ))} := by
  classical
  have heq :
      {A : Fin k → ((Fin d → ℤ) → Bool) |
        ∃ j : Fin k, ∃ f ∈ F_tilde j,
          A j (-f) = true ∧ (-f - t) ∈ scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ))} =
        ⋃ (p : Σ j : Fin k, F_tilde j),
          if (-p.2.1 - t) ∈ scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) then
            (fun A : Fin k → ((Fin d → ℤ) → Bool) ↦ A p.1 (-p.2.1)) ⁻¹' ({true} : Set Bool)
          else ∅ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Sigma.exists]
    constructor
    · rintro ⟨j, f, hf, hAf, hft⟩
      refine ⟨j, ⟨f, hf⟩, ?_⟩
      simp only [hft, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff, hAf]
    · rintro ⟨j, ⟨f, hf⟩, hmem⟩
      split_ifs at hmem with hft
      · exact ⟨j, f, hf, hmem, hft⟩
      · exact False.elim hmem
  rw [heq]
  refine ⟨?_, ?_⟩
  · refine isClosed_iUnion_of_finite fun p ↦ ?_
    split_ifs
    · exact isClosed_singleton.preimage ((continuous_apply (-p.2.1)).comp (continuous_apply p.1))
    · exact isClosed_empty
  · refine isOpen_iUnion fun p ↦ ?_
    split_ifs
    · exact isOpen_discrete _ |>.preimage ((continuous_apply (-p.2.1)).comp (continuous_apply p.1))
    · exact isOpen_empty

private lemma tileShiftPiece_preimage_eq {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) (t : Fin d → ℤ) :
    (Subtype.val ⁻¹' tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N t :
        Set ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) =
      Subtype.val ⁻¹' {A : Fin k → ((Fin d → ℤ) → Bool) |
        ∃ j : Fin k, ∃ f ∈ reducedTile π hsurj hD N T_tuple F j,
          A j (-f) = true ∧ (-f - t) ∈ scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ))} := by
  ext ⟨A, hA⟩
  exact tileShiftPiece_eq_finite_witness π hsurj hD hT0 hred h0 t A hA

private lemma tileShiftPiece_biUnion_and_disjoint {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    (TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ =
        ⋃ t ∈ nonnegBoxFinset d N,
          tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N t) ∧
      (nonnegBoxFinset d N : Set (Fin d → ℤ)).PairwiseDisjoint
        (tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N) := by
  let F_tilde := reducedTile π hsurj hD N T_tuple F
  have hfd := nonnegBoxFinset_isFundamentalDomain (d := d) hN
  rw [isFundamentalDomain_def, isDirectSum_iff] at hfd
  refine ⟨?_, ?_⟩
  · ext A
    constructor
    · intro hA
      have hcov : (0 : Fin d → ℤ) ∈ ⋃ j : Fin k, (F_tilde j : Set (Fin d → ℤ)) + toSetTuple A j :=
        (mem_tile_iff.mp (mem_tileSpace_iff.mp hA)).2.2 ▸ Set.mem_univ 0
      obtain ⟨_, ⟨j, rfl⟩, f, hf, a, ha, hfa⟩ := hcov
      have ha_eq : a = -f := eq_neg_of_add_eq_zero_right hfa
      subst ha_eq
      obtain ⟨t, ht, w, hw, htw⟩ := hfd.2.2 (-f) (Set.mem_univ (-f))
      refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ?_⟩⟩
      rw [tileShiftPiece_eq_finite_witness π hsurj hD hT0 hred h0 t A hA]
      refine ⟨j, f, hf, ha, ?_⟩
      have hft : -f - t = w := by rw [← htw]; abel
      rwa [hft]
    · intro hA
      obtain ⟨t, _, hAt⟩ := Set.mem_iUnion₂.mp hA
      exact tileShiftPiece_subset_tileSpace F_tilde N t hAt
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro A hA₁ hA₂
    have hA : A ∈ TileSpace F_tilde Set.univ := tileShiftPiece_subset_tileSpace F_tilde N t₁ hA₁
    rw [tileShiftPiece_eq_finite_witness π hsurj hD hT0 hred h0 t₁ A hA] at hA₁
    rw [tileShiftPiece_eq_finite_witness π hsurj hD hT0 hred h0 t₂ A hA] at hA₂
    obtain ⟨j₁, f₁, hf₁, hAf₁, hft₁⟩ := hA₁
    obtain ⟨j₂, f₂, hf₂, hAf₂, hft₂⟩ := hA₂
    have hts : t₁ ∈ (nonnegBoxFinset d N : Set (Fin d → ℤ)) := ht₁
    have hts₂ : t₂ ∈ (nonnegBoxFinset d N : Set (Fin d → ℤ)) := ht₂
    have htile := (mem_tile_iff.mp (mem_tileSpace_iff.mp hA)).2
    have hds := (mem_tile_iff.mp (mem_tileSpace_iff.mp hA)).1
    have hcov₁ : f₁ + (-f₁) = (0 : Fin d → ℤ) := add_neg_cancel f₁
    have hcov₂ : f₂ + (-f₂) = (0 : Fin d → ℤ) := add_neg_cancel f₂
    have hfeq : f₁ = f₂ := by
      by_cases hjj : j₁ = j₂
      · subst hjj
        exact ((isDirectSum_iff.mp (hds j₁)).2.1 f₁ hf₁ (-f₁) hAf₁ f₂ hf₂ (-f₂) hAf₂
          (hcov₁.trans hcov₂.symm)).1
      · exfalso
        exact Set.disjoint_left.mp (htile.1 hjj)
          ⟨f₁, hf₁, -f₁, hAf₁, hcov₁⟩ ⟨f₂, hf₂, -f₂, hAf₂, hcov₂⟩
    subst hfeq
    let w₁ := -f₁ - t₁
    let w₂ := -f₁ - t₂
    have hw₁ : w₁ ∈ (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := hft₁
    have hw₂ : w₂ ∈ (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := hft₂
    have hsum : t₁ + w₁ = t₂ + w₂ := by dsimp [w₁, w₂]; abel
    exact hne (hfd.2.1 t₁ hts w₁ hw₁ t₂ hts₂ w₂ hw₂ hsum).1

private lemma tileShiftPiece_mapsTo_scaledShift {d k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ))
    (N : ℕ) (t v : Fin d → ℤ) :
    Set.MapsTo (scaledShiftAction N (Multiplicative.ofAdd v)) (tileShiftPiece F_tilde N t)
      (tileShiftPiece F_tilde N t) := by
  intro A hA
  rw [mem_tileShiftPiece_iff] at hA ⊢
  obtain ⟨u, ⟨w, hw, hu⟩, B, hB, rfl⟩ := hA
  refine ⟨N • v + u, ⟨N • v + w, ?_, ?_⟩, B, hB, ?_⟩
  · exact (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ))).add_mem ⟨v, trivial, rfl⟩ hw
  · dsimp at hu ⊢; rw [← hu]; abel
  · simp [scaledShiftAction_apply, shiftAction_apply]

private noncomputable def boxEquiv (d N : ℕ) : Fin (N ^ d) ≃ nonnegBoxFinset d N :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, nonnegBoxFinset_card])).symm

private lemma tileShiftPiece_existsUnique {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) :
    ∃! i : Fin (N ^ d),
      A.1 ∈ tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N (boxEquiv d N i).1 := by
  let F_tilde := reducedTile π hsurj hD N T_tuple F
  obtain ⟨hunion, hdisj⟩ := tileShiftPiece_biUnion_and_disjoint π hsurj hD hN hT0 hred h0
  have hA' : A.1 ∈ ⋃ t ∈ nonnegBoxFinset d N, tileShiftPiece F_tilde N t := hunion ▸ A.2
  obtain ⟨t, ht, hAt⟩ := Set.mem_iUnion₂.mp hA'
  refine ⟨(boxEquiv d N).symm ⟨t, ht⟩, by simpa using hAt, fun i' hi' ↦ ?_⟩
  by_contra hne
  have hne_t : (boxEquiv d N i').1 ≠ (boxEquiv d N ((boxEquiv d N).symm ⟨t, ht⟩)).1 :=
    fun heq ↦ hne ((boxEquiv d N).injective (Subtype.ext heq))
  have hdj := hdisj (boxEquiv d N i').2 (boxEquiv d N ((boxEquiv d N).symm ⟨t, ht⟩)).2 hne_t
  exact Set.disjoint_left.mp hdj hi' (by simpa using hAt)

private noncomputable def tilePieceIdx {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) : Fin (N ^ d) :=
  (tileShiftPiece_existsUnique π hsurj hD hN hT0 hred h0 A).choose

private lemma tilePieceIdx_mem {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) :
    A.1 ∈ tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N
      (boxEquiv d N (tilePieceIdx π hsurj hD hN hT0 hred h0 A)).1 :=
  (tileShiftPiece_existsUnique π hsurj hD hN hT0 hred h0 A).choose_spec.1

private lemma tilePieceIdx_eq_of_mem {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) (i : Fin (N ^ d))
    (hi : A.1 ∈ tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N (boxEquiv d N i).1) :
    tilePieceIdx π hsurj hD hN hT0 hred h0 A = i :=
  ((tileShiftPiece_existsUnique π hsurj hD hN hT0 hred h0 A).choose_spec.2 i hi).symm

private lemma continuous_tilePieceIdx {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    Continuous (tilePieceIdx π hsurj hD hN hT0 hred h0) := by
  classical
  let pieceIdx := tilePieceIdx π hsurj hD hN hT0 hred h0
  rw [continuous_def]
  intro S _
  have hpre : pieceIdx ⁻¹' S =
      ⋃ i ∈ S, (Subtype.val ⁻¹'
        tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N (boxEquiv d N i).1 :
          Set ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) := by
    ext A
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hS
      exact ⟨pieceIdx A, hS, tilePieceIdx_mem π hsurj hD hN hT0 hred h0 A⟩
    · rintro ⟨i, hiS, hiA⟩
      have hi := tilePieceIdx_eq_of_mem π hsurj hD hN hT0 hred h0 A i hiA
      change pieceIdx A ∈ S
      rwa [show pieceIdx A = i from hi]
  rw [hpre]
  refine isOpen_biUnion fun i _ ↦ ?_
  rw [tileShiftPiece_preimage_eq π hsurj hD hT0 hred h0]
  exact (isClopen_tileShiftPiece_aux (reducedTile π hsurj hD N T_tuple F) N
    (boxEquiv d N i).1).isOpen.preimage continuous_subtype_val

private lemma tilePiece_to_tile {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) (i : Fin (N ^ d))
    (hi : A.1 ∈ tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N (boxEquiv d N i).1) :
    ∃ C' : Fin k → Set Γ, C' ∈ Tile (fun j ↦ (F j : Set Γ)) Set.univ ∧
      (∀ j g, A.1 j ((N : ℤ) • cosetRep π hsurj hD g + (boxEquiv d N i).1) = true ↔
        g ∈ C' j) ∧
      (∀ j, toSetTuple A.1 j = (boxEquiv d N i).1 +ᵥ scaleSet N (π ⁻¹' C' j)) := by
  let s := cosetRep π hsurj hD
  have hs : ∀ g : Γ, π (s g) = g := map_cosetRep π hsurj hD
  rw [mem_tileShiftPiece_iff] at hi
  obtain ⟨v, ⟨w, ⟨q, _, hqw⟩, hwv⟩, B, hB, hBA⟩ := hi
  have hB_img : toSetTuple B ∈
      (fun C ↦ scaleTuple N (preimageTuple π C)) '' TileZero (fun j ↦ (F j : Set Γ)) Set.univ :=
    hred F h0 ▸ mem_tileZeroSpace_iff.mp hB
  obtain ⟨C, hC, hCB⟩ := hB_img
  have hC_tile : C ∈ Tile (fun j ↦ (F j : Set Γ)) Set.univ := (mem_tileZero_iff.mp hC).1
  let C' : Fin k → Set Γ := fun j ↦ π q +ᵥ C j
  have hC'_tile : C' ∈ Tile (fun j ↦ (F j : Set Γ)) Set.univ := Tile.vadd_univ hC_tile (π q)
  have hA_set : ∀ j : Fin k, toSetTuple A.1 j = (boxEquiv d N i).1 +ᵥ scaleSet N (π ⁻¹' C' j) := by
    intro j
    have h1 : toSetTuple A.1 j = v +ᵥ toSetTuple B j := by
      rw [← hBA]; simp
    have h2 : toSetTuple B j = scaleSet N (π ⁻¹' C j) := by
      rw [← hCB]; rfl
    have hv_eq : v = (boxEquiv d N i).1 + (N : ℤ) • q := by
      have hw' : w = (N : ℤ) • q := by simpa [natCast_zsmul] using hqw.symm
      change (boxEquiv d N i).1 + w = v at hwv
      rw [← hwv, hw']
    rw [h1, h2, hv_eq]
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, mem_scaleSet_iff, Set.mem_preimage, C',
      natCast_zsmul]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨(N : ℤ) • (u + q), ⟨u + q, ?_, rfl⟩, ?_⟩
      · change π (u + q) ∈ π q +ᵥ C j
        rw [map_add]
        simp only [Set.mem_vadd_set, vadd_eq_add]
        exact ⟨π u, hu, add_comm (π q) (π u)⟩
      · simp only [natCast_zsmul, smul_add]; abel
    · rintro ⟨_, ⟨u, ⟨c, hc, hcu⟩, rfl⟩, rfl⟩
      refine ⟨(N : ℤ) • (u - q), ⟨u - q, ?_, rfl⟩, ?_⟩
      · rw [map_sub, ← hcu, add_sub_cancel_left]
        exact hc
      · simp only [natCast_zsmul, smul_sub]; abel
  refine ⟨C', hC'_tile, fun j g ↦ ?_, hA_set⟩
  have hmem_iff := Set.ext_iff.mp (hA_set j) ((N : ℤ) • s g + (boxEquiv d N i).1)
  rw [mem_toSetTuple_iff] at hmem_iff
  rw [hmem_iff]
  simp only [Set.mem_vadd_set, vadd_eq_add, mem_scaleSet_iff, Set.mem_preimage, natCast_zsmul]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
    have heq' : (boxEquiv d N i).1 + (N : ℤ) • u = (N : ℤ) • s g + (boxEquiv d N i).1 := by
      simpa [natCast_zsmul] using heq
    have heq_mul : (N : ℤ) • u = (N : ℤ) • s g := by
      calc (N : ℤ) • u = (boxEquiv d N i).1 + (N : ℤ) • u - (boxEquiv d N i).1 := by abel
        _ = ((N : ℤ) • s g + (boxEquiv d N i).1) - (boxEquiv d N i).1 := by rw [heq']
        _ = (N : ℤ) • s g := by abel
    have hu_eq : u = s g := nsmul_fin_int_injective hN (by simpa [natCast_zsmul] using heq_mul)
    subst hu_eq
    rwa [hs g] at hu
  · intro hg
    refine ⟨(N : ℤ) • s g, ⟨s g, by rwa [hs g], rfl⟩, add_comm _ _⟩

private lemma tile_to_tilePiece {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (C' : ↥(TileSpace F Set.univ)) (i : Fin (N ^ d)) :
    (by
      classical
      exact fun j v ↦
        if h : ∃ u : Fin d → ℤ, (N : ℤ) • u = v - (boxEquiv d N i).1 then
          C'.1 j (π h.choose)
        else false) ∈ tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N (boxEquiv d N i).1 := by
  classical
  let F_tilde := reducedTile π hsurj hD N T_tuple F
  have hC' : toSetTuple C'.1 ∈ Tile (fun j ↦ (F j : Set Γ)) Set.univ := mem_tileSpace_iff.mp C'.2
  have h0_cov : (0 : Γ) ∈ ⋃ j : Fin k, (F j : Set Γ) + toSetTuple C'.1 j := by
    rw [(mem_tile_iff.mp hC').2.2]
    exact Set.mem_univ (0 : Γ)
  obtain ⟨_, ⟨j₀, rfl⟩, _, _, c₀, hc₀, _⟩ := h0_cov
  let C : Fin k → Set Γ := fun j ↦ (-c₀) +ᵥ toSetTuple C'.1 j
  have hC_zero : C ∈ TileZero (fun j ↦ (F j : Set Γ)) Set.univ := by
    rw [mem_tileZero_iff_of_zero_mem h0]
    refine ⟨Tile.vadd_univ hC' (-c₀), Set.mem_iUnion.mpr ⟨j₀, ?_⟩⟩
    simp only [C, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨c₀, hc₀, neg_add_cancel c₀⟩
  have hB_img : scaleTuple N (preimageTuple π C) ∈
      TileZero (fun j ↦ (F_tilde j : Set (Fin d → ℤ))) Set.univ := by
    rw [hred F h0]
    exact Set.mem_image_of_mem _ hC_zero
  let B : Fin k → ((Fin d → ℤ) → Bool) := ofSetTuple (scaleTuple N (preimageTuple π C))
  have hB_mem : B ∈ TileZeroSpace F_tilde Set.univ := by
    rw [mem_tileZeroSpace_iff, toSetTuple_ofSetTuple]
    exact hB_img
  obtain ⟨q, hq⟩ := hsurj c₀
  let v : Fin d → ℤ := (boxEquiv d N i).1 + (N : ℤ) • q
  have hv_mem : v ∈ (boxEquiv d N i).1 +ᵥ
      (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
    ⟨(N : ℤ) • q, ⟨q, trivial, rfl⟩, rfl⟩
  rw [mem_tileShiftPiece_iff]
  refine ⟨v, hv_mem, B, hB_mem, ?_⟩
  ext j x
  simp only [shiftAction_apply, shiftHomeo_apply, B, ofSetTuple]
  by_cases hex : ∃ u : Fin d → ℤ, (N : ℤ) • u = x - (boxEquiv d N i).1
  · simp only [hex, ↓reduceDIte]
    let u := hex.choose
    have hu : (N : ℤ) • u = x - (boxEquiv d N i).1 := hex.choose_spec
    have hdiff : -v + x = (N : ℤ) • (u - q) := by
      dsimp [v]
      rw [smul_sub, hu]; abel
    rw [toAdd_ofAdd, hdiff]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [scaleTuple_apply, mem_scaleSet_iff, preimageTuple_apply, Set.mem_preimage, C,
      Set.mem_vadd_set, vadd_eq_add, mem_toSetTuple_iff, natCast_zsmul]
    constructor
    · rintro ⟨w, ⟨c, hc, hcw⟩, hw⟩
      have hwu : w = u - q := nsmul_fin_int_injective hN (by simpa [natCast_zsmul] using hw)
      subst hwu
      have hπ : π u = c := by
        calc π u = π (u - q) + π q := by rw [← map_add, sub_add_cancel]
          _ = (-c₀ + c) + c₀ := by rw [← hcw, hq]
          _ = c := by abel
      rwa [hπ]
    · intro huC
      refine ⟨u - q, ⟨π u, huC, ?_⟩, rfl⟩
      rw [map_sub, hq]; abel
  · simp only [hex, ↓reduceDIte, decide_eq_false_iff_not]
    rintro ⟨w, _, hw⟩
    have hw' : (N : ℤ) • w = -v + x := by simpa [natCast_zsmul] using hw
    apply hex
    refine ⟨w + q, ?_⟩
    rw [smul_add, hw']
    dsimp [v]
    abel

private noncomputable def pieceConjFun {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ)) :
    ↥(TileSpace F Set.univ) × Fin (N ^ d) :=
  let i := tilePieceIdx π hsurj hD hN hT0 hred h0 A
  let raw : Fin k → (Γ → Bool) :=
    fun j g ↦ A.1 j ((N : ℤ) • cosetRep π hsurj hD g + (boxEquiv d N i).1)
  have hmem : raw ∈ TileSpace F Set.univ := by
    obtain ⟨C', hC'_tile, hC'_eq, _⟩ :=
      tilePiece_to_tile π hsurj hD hN hred h0 A i (tilePieceIdx_mem π hsurj hD hN hT0 hred h0 A)
    rw [mem_tileSpace_iff]
    have heq : toSetTuple raw = C' := by ext j g; exact hC'_eq j g
    rwa [heq]
  (⟨raw, hmem⟩, i)

private noncomputable def pieceConjInv {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    (p : ↥(TileSpace F Set.univ) × Fin (N ^ d)) :
    ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ) :=
  let raw : Fin k → ((Fin d → ℤ) → Bool) := by
    classical
    exact fun j v ↦
      if h : ∃ u : Fin d → ℤ, (N : ℤ) • u = v - (boxEquiv d N p.2).1 then
        p.1.1 j (π h.choose)
      else false
  have hmem : raw ∈ TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ :=
    tileShiftPiece_subset_tileSpace _ N (boxEquiv d N p.2).1
      (by simpa [raw] using tile_to_tilePiece π hsurj hD hN hred h0 p.1 p.2)
  ⟨raw, hmem⟩

private lemma pieceConj_left_inv {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    LeftInverse (pieceConjInv π hsurj hD hN hred h0)
      (pieceConjFun π hsurj hD hN hT0 hred h0) := by
  classical
  intro A
  ext j x
  let i := tilePieceIdx π hsurj hD hN hT0 hred h0 A
  let s := cosetRep π hsurj hD
  have hs : ∀ g : Γ, π (s g) = g := map_cosetRep π hsurj hD
  obtain ⟨C', _, _, hA_set⟩ :=
    tilePiece_to_tile π hsurj hD hN hred h0 A i (tilePieceIdx_mem π hsurj hD hN hT0 hred h0 A)
  dsimp [pieceConjInv, pieceConjFun]
  change (if h : ∃ u : Fin d → ℤ, (N : ℤ) • u = x - (boxEquiv d N i).1 then
      A.1 j ((N : ℤ) • s (π h.choose) + (boxEquiv d N i).1) else false) = A.1 j x
  by_cases hex : ∃ u : Fin d → ℤ, (N : ℤ) • u = x - (boxEquiv d N i).1
  · simp only [hex, ↓reduceDIte]
    have hch : (N : ℤ) • hex.choose = x - (boxEquiv d N i).1 := hex.choose_spec
    have hx_mem : x ∈ toSetTuple A.1 j ↔
        (N : ℤ) • s (π hex.choose) + (boxEquiv d N i).1 ∈ toSetTuple A.1 j := by
      rw [hA_set j]
      simp only [Set.mem_vadd_set, vadd_eq_add, mem_scaleSet_iff, Set.mem_preimage, natCast_zsmul]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hwx⟩
        have hwx' : (boxEquiv d N i).1 + (N : ℤ) • w = x := by
          simpa [natCast_zsmul] using hwx
        have hw_eq : w = hex.choose := by
          apply nsmul_fin_int_injective hN
          simp only [natCast_zsmul]
          calc (N : ℤ) • w = (boxEquiv d N i).1 + (N : ℤ) • w - (boxEquiv d N i).1 := by abel
            _ = x - (boxEquiv d N i).1 := by rw [hwx']
            _ = (N : ℤ) • hex.choose := hch.symm
        subst hw_eq
        refine ⟨(N : ℤ) • s (π hex.choose),
          ⟨s (π hex.choose), by rwa [hs (π hex.choose)], rfl⟩, add_comm _ _⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, heq⟩
        have heq' : (boxEquiv d N i).1 + (N : ℤ) • w =
            (N : ℤ) • s (π hex.choose) + (boxEquiv d N i).1 := by
          simpa [natCast_zsmul] using heq
        have hw_eq : w = s (π hex.choose) := by
          apply nsmul_fin_int_injective hN
          simp only [natCast_zsmul]
          calc (N : ℤ) • w = (boxEquiv d N i).1 + (N : ℤ) • w - (boxEquiv d N i).1 := by abel
            _ = ((N : ℤ) • s (π hex.choose) + (boxEquiv d N i).1) -
                (boxEquiv d N i).1 := by rw [heq']
            _ = (N : ℤ) • s (π hex.choose) := by abel
        subst hw_eq
        rw [hs (π hex.choose)] at hw
        refine ⟨(N : ℤ) • hex.choose, ⟨hex.choose, hw, rfl⟩, ?_⟩
        rw [hch]; abel
    exact Bool.eq_iff_iff.mpr hx_mem.symm
  · simp only [hex, ↓reduceDIte]
    symm
    rw [Bool.eq_false_iff]
    intro htrue
    have hx_mem : x ∈ toSetTuple A.1 j := htrue
    rw [hA_set j] at hx_mem
    obtain ⟨_, ⟨u, _, rfl⟩, hux⟩ := hx_mem
    apply hex
    refine ⟨u, ?_⟩
    change (boxEquiv d N i).1 + N • u = x at hux
    rw [← hux, natCast_zsmul]; abel

private lemma pieceConj_right_inv {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    RightInverse (pieceConjInv π hsurj hD hN hred h0)
      (pieceConjFun π hsurj hD hN hT0 hred h0) := by
  classical
  rintro ⟨B, i⟩
  let s := cosetRep π hsurj hD
  have hs : ∀ g : Γ, π (s g) = g := map_cosetRep π hsurj hD
  have hinv_mem : (pieceConjInv π hsurj hD hN hred h0 (B, i)).1 ∈
      tileShiftPiece (reducedTile π hsurj hD N T_tuple F) N (boxEquiv d N i).1 := by
    simpa [pieceConjInv] using tile_to_tilePiece π hsurj hD hN hred h0 B i
  have hidx : tilePieceIdx π hsurj hD hN hT0 hred h0
      (pieceConjInv π hsurj hD hN hred h0 (B, i)) = i :=
    tilePieceIdx_eq_of_mem π hsurj hD hN hT0 hred h0 _ i hinv_mem
  refine Prod.ext (Subtype.ext ?_) hidx
  ext j g
  dsimp [pieceConjFun]
  rw [hidx]
  dsimp [pieceConjInv]
  have hex : ∃ u : Fin d → ℤ, (N : ℤ) • u = ((N : ℤ) • s g + (boxEquiv d N i).1) -
      (boxEquiv d N i).1 :=
    ⟨s g, by abel⟩
  have hch : hex.choose = s g :=
    nsmul_fin_int_injective hN (by
      simpa [natCast_zsmul] using hex.choose_spec.trans (add_sub_cancel_right _ _))
  change (if h : ∃ u : Fin d → ℤ, (N : ℤ) • u = ((N : ℤ) • s g + (boxEquiv d N i).1) -
      (boxEquiv d N i).1 then B.1 j (π h.choose) else false) = B.1 j g
  simp only [hex, ↓reduceDIte, hch, hs g]

private lemma continuous_pieceConjFun {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    Continuous (pieceConjFun π hsurj hD hN hT0 hred h0) := by
  let pieceIdx := tilePieceIdx π hsurj hD hN hT0 hred h0
  have hpiece_cont : Continuous pieceIdx :=
    continuous_tilePieceIdx π hsurj hD hN hT0 hred h0
  refine Continuous.prodMk (Continuous.subtype_mk ?_
    fun A ↦ (pieceConjFun π hsurj hD hN hT0 hred h0 A).1.2) hpiece_cont
  refine continuous_pi fun j ↦ continuous_pi fun g ↦ ?_
  rw [continuous_def]
  intro S _
  have hpre : (fun A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ) ↦
        A.1 j ((N : ℤ) • cosetRep π hsurj hD g + (boxEquiv d N (pieceIdx A)).1)) ⁻¹' S =
      ⋃ i : Fin (N ^ d), (pieceIdx ⁻¹' {i}) ∩
        ((fun A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ) ↦
          A.1 j ((N : ℤ) • cosetRep π hsurj hD g + (boxEquiv d N i).1)) ⁻¹' S) := by
    ext A
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨pieceIdx A, rfl, h⟩, fun ⟨i, hi, h⟩ ↦ hi ▸ h⟩
  change IsOpen ((fun A : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ) ↦
    A.1 j ((N : ℤ) • cosetRep π hsurj hD g + (boxEquiv d N (pieceIdx A)).1)) ⁻¹' S)
  rw [hpre]
  refine isOpen_iUnion fun i ↦ IsOpen.inter (hpiece_cont.isOpen_preimage _ (isOpen_discrete _)) ?_
  have h1 : Continuous (fun A : Fin k → ((Fin d → ℤ) → Bool) ↦
      A j ((N : ℤ) • cosetRep π hsurj hD g + (boxEquiv d N i).1)) :=
    (continuous_apply ((N : ℤ) • cosetRep π hsurj hD g + (boxEquiv d N i).1)).comp
      (continuous_apply j)
  exact (h1.comp continuous_subtype_val).isOpen_preimage S (isOpen_discrete S)

private lemma continuous_pieceConjInv {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    Continuous (pieceConjInv π hsurj hD hN hred h0) := by
  classical
  refine Continuous.subtype_mk ?_ fun p ↦ (pieceConjInv π hsurj hD hN hred h0 p).2
  refine continuous_pi fun j ↦ continuous_pi fun v ↦ ?_
  rw [continuous_def]
  intro S _
  have hpre : (fun p : ↥(TileSpace F Set.univ) × Fin (N ^ d) ↦
        (pieceConjInv π hsurj hD hN hred h0 p).1 j v) ⁻¹' S =
      ⋃ i : Fin (N ^ d),
        ({p : ↥(TileSpace F Set.univ) × Fin (N ^ d) | p.2 = i} ∩
          if h : ∃ u : Fin d → ℤ, (N : ℤ) • u = v - (boxEquiv d N i).1 then
            (fun p : ↥(TileSpace F Set.univ) × Fin (N ^ d) ↦ p.1.1 j (π h.choose)) ⁻¹' S
          else
            if (false ∈ S) then Set.univ else ∅) := by
    ext ⟨B, i₀⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      pieceConjInv]
    constructor
    · intro h
      refine ⟨i₀, rfl, ?_⟩
      by_cases hex : ∃ u : Fin d → ℤ, (N : ℤ) • u = v - (boxEquiv d N i₀).1
      · simp only [hex, ↓reduceDIte] at h ⊢; exact h
      · simp only [hex, ↓reduceDIte] at h ⊢
        simp [h]
    · rintro ⟨_, rfl, h⟩
      by_cases hex : ∃ u : Fin d → ℤ, (N : ℤ) • u = v - (boxEquiv d N i₀).1
      · simp only [hex, ↓reduceDIte] at h ⊢; exact h
      · simp only [hex, ↓reduceDIte] at h ⊢
        by_cases hf : false ∈ S
        · exact hf
        · simp [hf] at h
  change IsOpen ((fun p : ↥(TileSpace F Set.univ) × Fin (N ^ d) ↦
    (pieceConjInv π hsurj hD hN hred h0 p).1 j v) ⁻¹' S)
  rw [hpre]
  refine isOpen_iUnion fun i ↦ IsOpen.inter ?_ ?_
  · exact (continuous_snd.isOpen_preimage {i} (isOpen_discrete {i}))
  · split_ifs with hex hf
    · have h1 : Continuous (fun B : Fin k → (Γ → Bool) ↦ B j (π hex.choose)) :=
        (continuous_apply (π hex.choose)).comp (continuous_apply j)
      exact (h1.comp (continuous_subtype_val.comp continuous_fst)).isOpen_preimage S
        (isOpen_discrete S)
    · exact isOpen_univ
    · exact isOpen_empty

/-- **Corollary 3.1 — Explicit reduction when $0 \in F_j$**:
given a surjective homomorphism $\pi : \mathbb{Z}^d \to+ \Gamma$, a fundamental domain $D$ for
$\ker(\pi)$, and any $k$-tuple $(F_1, \dots, F_k)$ of finite subsets of $\Gamma$ with $0 \in F_j$
for all $j$, the reduction parameters $(N, T_1, \dots, T_{2k})$ from Theorem 1.1 produce a
topological conjugacy between the $\mathbb{Z}^d$-dynamical system
$(\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d), \sigma^{(N)})$ and
$(\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \times \{1, \dots, N^d\}, \sigma^{(\pi)} \times
\mathrm{Id})$. -/
theorem dynamics_reduction_of_zero_mem {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} (hN : 0 < N) {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    ∃ Φ : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ) ≃ₜ
        ↥(TileSpace F Set.univ) × Fin (N ^ d),
      ∀ v : Fin d → ℤ,
        Φ.IsTopologicalConjugacy
          (restrictTileScaledAction (reducedTile π hsurj hD N T_tuple F) N
            (Multiplicative.ofAdd v))
          ((restrictTileActionPi π F (Multiplicative.ofAdd v)).prodCongr
            (Homeomorph.refl (Fin (N ^ d)))) := by
  let Φ : ↥(TileSpace (reducedTile π hsurj hD N T_tuple F) Set.univ) ≃ₜ
      ↥(TileSpace F Set.univ) × Fin (N ^ d) :=
    { toFun := pieceConjFun π hsurj hD hN hT0 hred h0
      invFun := pieceConjInv π hsurj hD hN hred h0
      left_inv := pieceConj_left_inv π hsurj hD hN hT0 hred h0
      right_inv := pieceConj_right_inv π hsurj hD hN hT0 hred h0
      continuous_toFun := continuous_pieceConjFun π hsurj hD hN hT0 hred h0
      continuous_invFun := continuous_pieceConjInv π hsurj hD hN hred h0 }
  refine ⟨Φ, fun v A ↦ ?_⟩
  let F_tilde := reducedTile π hsurj hD N T_tuple F
  let s := cosetRep π hsurj hD
  have hs : ∀ g : Γ, π (s g) = g := map_cosetRep π hsurj hD
  have hA_inv : (restrictTileScaledAction F_tilde N (Multiplicative.ofAdd v) A).1 ∈
      tileShiftPiece F_tilde N (boxEquiv d N (tilePieceIdx π hsurj hD hN hT0 hred h0 A)).1 :=
    tileShiftPiece_mapsTo_scaledShift F_tilde N _ v (tilePieceIdx_mem π hsurj hD hN hT0 hred h0 A)
  have hidx_v : tilePieceIdx π hsurj hD hN hT0 hred h0
        (restrictTileScaledAction F_tilde N (Multiplicative.ofAdd v) A) =
      tilePieceIdx π hsurj hD hN hT0 hred h0 A :=
    tilePieceIdx_eq_of_mem π hsurj hD hN hT0 hred h0 _ _ hA_inv
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext j g
    change (restrictTileScaledAction F_tilde N (Multiplicative.ofAdd v) A).1 j
        ((N : ℤ) • s g + (boxEquiv d N (tilePieceIdx π hsurj hD hN hT0 hred h0
          (restrictTileScaledAction F_tilde N (Multiplicative.ofAdd v) A))).1) =
      (shiftActionPi π (Multiplicative.ofAdd v)
        (pieceConjFun π hsurj hD hN hT0 hred h0 A).1.1) j g
    rw [hidx_v, restrictTileScaledAction_apply, scaledShiftAction_apply, shiftHomeo_apply,
      shiftActionPi_apply, shiftHomeo_apply]
    dsimp [pieceConjFun]
    obtain ⟨C', _, _, hA_set⟩ := tilePiece_to_tile π hsurj hD hN hred h0 A
      (tilePieceIdx π hsurj hD hN hT0 hred h0 A) (tilePieceIdx_mem π hsurj hD hN hT0 hred h0 A)
    let i₀ := tilePieceIdx π hsurj hD hN hT0 hred h0 A
    rw [Bool.eq_iff_iff]
    change -(N • v) + ((N : ℤ) • s g + (boxEquiv d N i₀).1) ∈ toSetTuple A.1 j ↔
      (N : ℤ) • s (-π v + g) + (boxEquiv d N i₀).1 ∈ toSetTuple A.1 j
    rw [hA_set j]
    simp only [Set.mem_vadd_set, vadd_eq_add, mem_scaleSet_iff, Set.mem_preimage, natCast_zsmul]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      have heq' : (boxEquiv d N i₀).1 + (N : ℤ) • u =
          -((N : ℤ) • v) + ((N : ℤ) • s g + (boxEquiv d N i₀).1) := by
        simpa [natCast_zsmul] using heq
      have hu_eq : u = -v + s g := by
        apply nsmul_fin_int_injective hN
        calc (N : ℤ) • u = (boxEquiv d N i₀).1 + (N : ℤ) • u - (boxEquiv d N i₀).1 := by abel
          _ = (-((N : ℤ) • v) + ((N : ℤ) • s g + (boxEquiv d N i₀).1)) -
              (boxEquiv d N i₀).1 := by rw [heq']
          _ = (N : ℤ) • (-v + s g) := by
            rw [smul_add, smul_neg]; abel
      subst hu_eq
      refine ⟨(N : ℤ) • s (-π v + g), ⟨s (-π v + g), ?_, rfl⟩, add_comm _ _⟩
      rw [hs (-π v + g)]
      rwa [map_add, map_neg, hs g] at hu
    · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      have heq' : (boxEquiv d N i₀).1 + (N : ℤ) • u =
          (N : ℤ) • s (-π v + g) + (boxEquiv d N i₀).1 := by
        simpa [natCast_zsmul] using heq
      have hu_eq : u = s (-π v + g) := by
        apply nsmul_fin_int_injective hN
        calc (N : ℤ) • u = (boxEquiv d N i₀).1 + (N : ℤ) • u - (boxEquiv d N i₀).1 := by abel
          _ = ((N : ℤ) • s (-π v + g) + (boxEquiv d N i₀).1) -
              (boxEquiv d N i₀).1 := by rw [heq']
          _ = (N : ℤ) • s (-π v + g) := by abel
      subst hu_eq
      rw [hs (-π v + g)] at hu
      refine ⟨(N : ℤ) • (-v + s g), ⟨-v + s g, ?_, rfl⟩, ?_⟩
      · rwa [map_add, map_neg, hs g]
      · rw [smul_add, smul_neg]; simp only [natCast_zsmul]; abel
  · exact hidx_v

/-- **Corollary 3.1**:
for every $k$-tuple $(F_1, \dots, F_k)$ of nonempty finite subsets of $\Gamma$ (where
$\pi : \mathbb{Z}^d \to+ \Gamma$ is surjective), there exist $N \in \mathbb{N}$ ($0 < N$) and a
$k$-tuple $(\tilde F_1, \dots, \tilde F_k)$ of finite subsets of $\mathbb{Z}^d$ such that the
$\mathbb{Z}^d$-topological dynamical system
$(\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d), \sigma^{(N)})$ is topologically
conjugate to $(\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \times \{1, \dots, N^d\},
\sigma^{(\pi)} \times \mathrm{Id})$. -/
theorem dynamics_reduction {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    (F : Fin k → Finset Γ) (hne : ∀ j : Fin k, (F j).Nonempty) :
    ∃ (N : ℕ) (F_tilde : Fin k → Finset (Fin d → ℤ))
      (Φ : ↥(TileSpace F_tilde Set.univ) ≃ₜ ↥(TileSpace F Set.univ) × Fin (N ^ d)),
      0 < N ∧
      ∀ v : Fin d → ℤ,
        Φ.IsTopologicalConjugacy
          (restrictTileScaledAction F_tilde N (Multiplicative.ofAdd v))
          ((restrictTileActionPi π F (Multiplicative.ofAdd v)).prodCongr
            (Homeomorph.refl (Fin (N ^ d)))) := by
  classical
  let f₀ : Fin k → Γ := fun j ↦ (hne j).choose
  let F' : Fin k → Finset Γ := fun j ↦ (F j).image (fun x ↦ x - f₀ j)
  have h0' : ∀ j : Fin k, (0 : Γ) ∈ F' j := fun j ↦
    Finset.mem_image.mpr ⟨f₀ j, (hne j).choose_spec, sub_self (f₀ j)⟩
  have hcoe' : ∀ j : Fin k, (F' j : Set Γ) = (-f₀ j) +ᵥ (F j : Set Γ) := by
    intro j; ext x
    simp only [F', Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx, sub_eq_neg_add]⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx, sub_eq_neg_add]⟩⟩
  let shiftF : (Fin k → (Γ → Bool)) ≃ₜ (Fin k → (Γ → Bool)) :=
    { toFun A j x := A j (-f₀ j + x)
      invFun A j x := A j (f₀ j + x)
      left_inv A := by ext j x; simp [← add_assoc]
      right_inv A := by ext j x; simp [← add_assoc]
      continuous_toFun := continuous_pi fun j ↦ continuous_pi fun x ↦
        (continuous_apply (-f₀ j + x)).comp (continuous_apply j)
      continuous_invFun := continuous_pi fun j ↦ continuous_pi fun x ↦
        (continuous_apply (f₀ j + x)).comp (continuous_apply j) }
  have hshift_mem : ∀ A : Fin k → (Γ → Bool),
      A ∈ TileSpace F Set.univ ↔ shiftF A ∈ TileSpace F' Set.univ := by
    intro A
    simp only [mem_tileSpace_iff]
    have htu : toSetTuple (shiftF A) = fun j ↦ f₀ j +ᵥ toSetTuple A j := by
      ext j x
      simp only [mem_toSetTuple_iff, Set.mem_vadd_set, vadd_eq_add]
      change A j (-f₀ j + x) = true ↔ ∃ y, A j y = true ∧ f₀ j + y = x
      exact ⟨fun hx ↦ ⟨-f₀ j + x, hx, by abel⟩, fun ⟨y, hy, hyx⟩ ↦ by
        have h : -f₀ j + x = y := by rw [← hyx]; abel
        rwa [h]⟩
    rw [htu]
    have hv := vadd_mem_tile_iff (E := Set.univ) (F := fun j ↦ (F j : Set Γ))
      (A := toSetTuple A) (fun j ↦ -f₀ j)
    simpa only [hcoe', vadd_vadd, neg_add_cancel, zero_vadd, neg_neg] using hv.symm
  let shiftTileHomeo : ↥(TileSpace F' Set.univ) ≃ₜ ↥(TileSpace F Set.univ) :=
    { toFun A := ⟨shiftF.symm A.1, (hshift_mem (shiftF.symm A.1)).mpr (by simp)⟩
      invFun A := ⟨shiftF A.1, (hshift_mem A.1).mp A.2⟩
      left_inv A := by ext j x; simp
      right_inv A := by ext j x; simp
      continuous_toFun := (shiftF.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (shiftF.continuous.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨D, hD_comp, _⟩ := π.ker.exists_isComplement_left 0
  have hD : IsFundamentalDomain D π.ker :=
    (isDirectSum_univ_iff_isComplement (A := D) (B := (π.ker : Set (Fin d → ℤ)))).mpr hD_comp
  obtain ⟨N, T_tuple, hN, hT0, hred⟩ := tiling_reduction (k := k) π hsurj hD
  obtain ⟨Φ₀, hΦ₀⟩ :=
    dynamics_reduction_of_zero_mem π hsurj hD hN hT0 (fun F h0 ↦ (hred F h0).2.2) h0'
  let Φ := Φ₀.trans (shiftTileHomeo.prodCongr (Homeomorph.refl (Fin (N ^ d))))
  refine ⟨N, reducedTile π hsurj hD N T_tuple F', Φ, hN, fun v A ↦ ?_⟩
  have h0_conj := congrArg Prod.fst (hΦ₀ v A)
  have h1_conj := congrArg Prod.snd (hΦ₀ v A)
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext j g
    have hcomp := congrFun (congrFun (congrArg Subtype.val h0_conj) j) (f₀ j + g)
    simpa [Φ, shiftTileHomeo, shiftF, add_left_comm] using hcomp
  · exact h1_conj

end ConjugacyReduction

end Papers.arxiv_2211_07140
