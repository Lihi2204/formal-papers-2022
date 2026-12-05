module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Ikenmeyer, Igor Pak, and Greta Panova, "Positivity of the Symmetric Group Characters
Is as Hard as the Polynomial Time Hierarchy", arXiv:2207.05423 (IMRN 2023,
https://doi.org/10.1093/imrn/rnad273), https://arxiv.org/abs/2207.05423. Original paper copyright
(c) 2022-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Matching Gadgets and Base-`r` Packing Arithmetic

This module formalizes the 3D- and 4D-matching counting framework, the padding and join
constructions joining two `#3DM` instances into a single `#4DM` instance with two distinguished
hyperedges `H` and `H'`, and the base-`r` radix packing and multiplicity arithmetic used in the
auxiliary and modified `SetPartition` reductions of Ikenmeyer, Pak, and Panova
(`arXiv:2207.05423`).

## Main declarations

- **3D- and 4D-matching predicates, counts, and covering**:
  `IsThreeDMatching`, `countThreeDMatching`, `CoversThreeD`, `IsFourDMatching`,
  `countFourDMatching`, `CoversFourD`, together with permutation-tuple characterizations
  `isThreeDMatching_iff_exists_equiv` and `isFourDMatching_iff_exists_equiv`.
- **Padding of 3D-matching instances**:
  `padThreeD`, `countThreeDMatching_padThreeD`, and `coversThreeD_padThreeD`.
- **Join of two 3D-matching instances**:
  `joinSize`, `shiftOne`, `joinFirstEdge`, `joinSecondEdge`, `joinHypergraph`,
  `coversFourD_joinHypergraph`, `eq_joinFirstEdge_or_joinSecondEdge_of_last_eq`,
  `isFourDMatching_join_mem_first_or_second`, `countFourDMatching_join_erase_second`, and
  `countFourDMatching_join_erase_first`.
- **Base-`r` packing arithmetic and multiplicity parameters**:
  `radixPack`, `radixPack_add_eq_iff`, `radixPack_int_offset_eq_iff`, `vertexMult`, `auxRadix`,
  `betaCoeff`, `deltaFactor`, `vertexMult_pos_of_coversFourD`, `sum_vertexMult_eq_card`,
  `deltaFactor_pos`, and `tenth_coord_purity_iff`.

## Source correspondence

- `ss:3DM` (`#3DM`, `#4DM`): `IsThreeDMatching`, `countThreeDMatching`, `IsFourDMatching`,
  `countFourDMatching`.
- Section 4.2 (padding $E_u$ and $\mathrm{join}(E, E')$): `padThreeD`,
  `countThreeDMatching_padThreeD`, `joinSize`, `shiftOne`, `joinFirstEdge`, `joinSecondEdge`,
  `joinHypergraph`, `eq_joinFirstEdge_or_joinSecondEdge_of_last_eq`,
  `coversFourD_joinHypergraph`.
- `lem:joinminusH`: `countFourDMatching_join_erase_second` and
  `countFourDMatching_join_erase_first`.
- Sections 4.3–4.4 (radix packing, vertex multiplicities, $\beta$, $\delta$, and 10th-coordinate
  purity): `radixPack`, `radixPack_add_eq_iff`, `radixPack_int_offset_eq_iff`, `vertexMult`,
  `auxRadix`, `betaCoeff`, `deltaFactor`, `vertexMult_pos_of_coversFourD`,
  `sum_vertexMult_eq_card`, `deltaFactor_pos`, `tenth_coord_purity_iff`.

## Formalization Notes

None. The join lemma requires the standing assumption `1 ≤ k ∨ 1 ≤ k'` (equivalently
`2 ≤ joinSize k k'`) so that `joinFirstEdge k k' ≠ joinSecondEdge k k'`, matching the paper's
convention that $\mathbb{Z}_k = \{1, \dots, k\}$ is nonempty.
-/

@[expose] public section

namespace Papers.arxiv_2207_05423

/-! ### 3D- and 4D-Matching Predicates, Counts, and Covering -/

section MatchingDefs

/-- A subset `M` of a 3-uniform tripartite hypergraph `E ⊆ (Fin k)^3` is a 3D-matching if
`M ⊆ E`, `M.card = k`, and any two distinct triples in `M` disagree in every coordinate. -/
def IsThreeDMatching {k : ℕ} (E M : Finset (Fin k × Fin k × Fin k)) : Prop :=
  M ⊆ E ∧ M.card = k ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2

/-- Unfolding lemma for `IsThreeDMatching`. -/
theorem isThreeDMatching_def {k : ℕ} (E M : Finset (Fin k × Fin k × Fin k)) :
    IsThreeDMatching E M ↔
      M ⊆ E ∧ M.card = k ∧
        ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2 :=
  Iff.rfl

/-- Decidability of `IsThreeDMatching`. -/
instance instDecidableIsThreeDMatching {k : ℕ} (E M : Finset (Fin k × Fin k × Fin k)) :
    Decidable (IsThreeDMatching E M) :=
  inferInstanceAs (Decidable (M ⊆ E ∧ M.card = k ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2))

/-- The number of 3D-matchings contained in `E ⊆ (Fin k)^3`, corresponding to `#3DM(E)`. -/
def countThreeDMatching {k : ℕ} (E : Finset (Fin k × Fin k × Fin k)) : ℕ :=
  (E.powerset.filter fun M ↦ IsThreeDMatching E M).card

/-- Unfolding lemma for `countThreeDMatching`. -/
theorem countThreeDMatching_def {k : ℕ} (E : Finset (Fin k × Fin k × Fin k)) :
    countThreeDMatching E = (E.powerset.filter fun M ↦ IsThreeDMatching E M).card :=
  rfl

/-- `E ⊆ (Fin k)^3` covers `(Fin k)^3` if every vertex in each of the three parts belongs to
at least one hyperedge in `E`. -/
def CoversThreeD {k : ℕ} (E : Finset (Fin k × Fin k × Fin k)) : Prop :=
  (∀ x : Fin k, ∃ e ∈ E, e.1 = x) ∧
  (∀ y : Fin k, ∃ e ∈ E, e.2.1 = y) ∧
  (∀ z : Fin k, ∃ e ∈ E, e.2.2 = z)

/-- Unfolding lemma for `CoversThreeD`. -/
theorem coversThreeD_def {k : ℕ} (E : Finset (Fin k × Fin k × Fin k)) :
    CoversThreeD E ↔
      (∀ x : Fin k, ∃ e ∈ E, e.1 = x) ∧
      (∀ y : Fin k, ∃ e ∈ E, e.2.1 = y) ∧
      (∀ z : Fin k, ∃ e ∈ E, e.2.2 = z) :=
  Iff.rfl

/-- Decidability of `CoversThreeD`. -/
instance instDecidableCoversThreeD {k : ℕ} (E : Finset (Fin k × Fin k × Fin k)) :
    Decidable (CoversThreeD E) :=
  inferInstanceAs (Decidable ((∀ x : Fin k, ∃ e ∈ E, e.1 = x) ∧
    (∀ y : Fin k, ∃ e ∈ E, e.2.1 = y) ∧ (∀ z : Fin k, ∃ e ∈ E, e.2.2 = z)))

/-- A subset `M` of a 4-uniform 4-partite hypergraph `J ⊆ (Fin u)^4` is a 4D-matching if
`M ⊆ J`, `M.card = u`, and any two distinct quadruples in `M` disagree in every coordinate. -/
def IsFourDMatching {u : ℕ} (J M : Finset (Fin u × Fin u × Fin u × Fin u)) : Prop :=
  M ⊆ J ∧ M.card = u ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2.1 ≠ e₂.2.2.1 ∧ e₁.2.2.2 ≠ e₂.2.2.2

/-- Unfolding lemma for `IsFourDMatching`. -/
theorem isFourDMatching_def {u : ℕ} (J M : Finset (Fin u × Fin u × Fin u × Fin u)) :
    IsFourDMatching J M ↔
      M ⊆ J ∧ M.card = u ∧
        ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2.1 ≠ e₂.2.2.1 ∧ e₁.2.2.2 ≠ e₂.2.2.2 :=
  Iff.rfl

/-- Decidability of `IsFourDMatching`. -/
instance instDecidableIsFourDMatching {u : ℕ} (J M : Finset (Fin u × Fin u × Fin u × Fin u)) :
    Decidable (IsFourDMatching J M) :=
  inferInstanceAs (Decidable (M ⊆ J ∧ M.card = u ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2.1 ≠ e₂.2.2.1 ∧ e₁.2.2.2 ≠ e₂.2.2.2))

/-- The number of 4D-matchings contained in `J ⊆ (Fin u)^4`, corresponding to `#4DM(J)`. -/
def countFourDMatching {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : ℕ :=
  (J.powerset.filter fun M ↦ IsFourDMatching J M).card

/-- Unfolding lemma for `countFourDMatching`. -/
theorem countFourDMatching_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    countFourDMatching J = (J.powerset.filter fun M ↦ IsFourDMatching J M).card :=
  rfl

/-- `J ⊆ (Fin u)^4` covers `(Fin u)^4` if every vertex in each of the four parts belongs to
at least one hyperedge in `J`. -/
def CoversFourD {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : Prop :=
  (∀ w : Fin u, ∃ e ∈ J, e.1 = w) ∧
  (∀ x : Fin u, ∃ e ∈ J, e.2.1 = x) ∧
  (∀ y : Fin u, ∃ e ∈ J, e.2.2.1 = y) ∧
  (∀ z : Fin u, ∃ e ∈ J, e.2.2.2 = z)

/-- Unfolding lemma for `CoversFourD`. -/
theorem coversFourD_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    CoversFourD J ↔
      (∀ w : Fin u, ∃ e ∈ J, e.1 = w) ∧
      (∀ x : Fin u, ∃ e ∈ J, e.2.1 = x) ∧
      (∀ y : Fin u, ∃ e ∈ J, e.2.2.1 = y) ∧
      (∀ z : Fin u, ∃ e ∈ J, e.2.2.2 = z) :=
  Iff.rfl

/-- Decidability of `CoversFourD`. -/
instance instDecidableCoversFourD {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    Decidable (CoversFourD J) :=
  inferInstanceAs (Decidable ((∀ w : Fin u, ∃ e ∈ J, e.1 = w) ∧
    (∀ x : Fin u, ∃ e ∈ J, e.2.1 = x) ∧
    (∀ y : Fin u, ∃ e ∈ J, e.2.2.1 = y) ∧
    (∀ z : Fin u, ∃ e ∈ J, e.2.2.2 = z)))

private lemma exists_unique_of_injOn_card {α : Type*} {n : ℕ}
    {M : Finset α} (hcard : M.card = n) (f : α → Fin n)
    (hinj : Set.InjOn f (M : Set α)) (t : Fin n) :
    ∃! e, e ∈ M ∧ f e = t := by
  classical
  have huniv : M.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
  have hmem : t ∈ M.image f := by rw [huniv]; exact Finset.mem_univ t
  rcases Finset.mem_image.mp hmem with ⟨e, heM, rfl⟩
  exact ⟨e, ⟨heM, rfl⟩, fun e' ⟨he'M, he'eq⟩ ↦ hinj he'M heM he'eq⟩

/-- Every 3D-matching covers every vertex in each of the three parts uniquely. -/
theorem IsThreeDMatching.existsUnique_coords {k : ℕ} {E M : Finset (Fin k × Fin k × Fin k)}
    (hM : IsThreeDMatching E M) :
    (∀ x : Fin k, ∃! e, e ∈ M ∧ e.1 = x) ∧
    (∀ y : Fin k, ∃! e, e ∈ M ∧ e.2.1 = y) ∧
    (∀ z : Fin k, ∃! e, e ∈ M ∧ e.2.2 = z) := by
  rcases hM with ⟨_, hcard, hdisj⟩
  refine ⟨fun x ↦ exists_unique_of_injOn_card hcard (fun e ↦ e.1) ?_ x,
    fun y ↦ exists_unique_of_injOn_card hcard (fun e ↦ e.2.1) ?_ y,
    fun z ↦ exists_unique_of_injOn_card hcard (fun e ↦ e.2.2) ?_ z⟩
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne; exact (hdisj e₁ he₁ e₂ he₂ hne).1 heq
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne; exact (hdisj e₁ he₁ e₂ he₂ hne).2.1 heq
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne; exact (hdisj e₁ he₁ e₂ he₂ hne).2.2 heq

/-- Every 4D-matching covers every vertex in each of the four parts uniquely. -/
theorem IsFourDMatching.existsUnique_coords {u : ℕ}
    {J M : Finset (Fin u × Fin u × Fin u × Fin u)} (hM : IsFourDMatching J M) :
    (∀ w : Fin u, ∃! e, e ∈ M ∧ e.1 = w) ∧
    (∀ x : Fin u, ∃! e, e ∈ M ∧ e.2.1 = x) ∧
    (∀ y : Fin u, ∃! e, e ∈ M ∧ e.2.2.1 = y) ∧
    (∀ z : Fin u, ∃! e, e ∈ M ∧ e.2.2.2 = z) := by
  rcases hM with ⟨_, hcard, hdisj⟩
  refine ⟨fun w ↦ exists_unique_of_injOn_card hcard (fun e ↦ e.1) ?_ w,
    fun x ↦ exists_unique_of_injOn_card hcard (fun e ↦ e.2.1) ?_ x,
    fun y ↦ exists_unique_of_injOn_card hcard (fun e ↦ e.2.2.1) ?_ y,
    fun z ↦ exists_unique_of_injOn_card hcard (fun e ↦ e.2.2.2) ?_ z⟩
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne; exact (hdisj e₁ he₁ e₂ he₂ hne).1 heq
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne; exact (hdisj e₁ he₁ e₂ he₂ hne).2.1 heq
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne; exact (hdisj e₁ he₁ e₂ he₂ hne).2.2.1 heq
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne; exact (hdisj e₁ he₁ e₂ he₂ hne).2.2.2 heq

/-- A 3D-matching in `E ⊆ (Fin k)^3` is equivalent to a pair of permutations
`σ, τ : Equiv.Perm (Fin k)` with `M = Finset.univ.image (fun x ↦ (x, σ x, τ x))` and `M ⊆ E`. -/
theorem isThreeDMatching_iff_exists_equiv {k : ℕ} (E M : Finset (Fin k × Fin k × Fin k)) :
    IsThreeDMatching E M ↔
      M ⊆ E ∧ ∃ σ τ : Equiv.Perm (Fin k),
        M = Finset.univ.image (fun x ↦ (x, σ x, τ x)) := by
  constructor
  · intro hM
    refine ⟨hM.1, ?_⟩
    obtain ⟨hx, _, _⟩ := hM.existsUnique_coords
    choose f hf using hx
    have hf1 : ∀ x, (f x).1 = x := fun x ↦ (hf x).1.2
    have hfM : ∀ x, f x ∈ M := fun x ↦ (hf x).1.1
    have hbij : ∀ (g : Fin k × Fin k × Fin k → Fin k),
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → g e₁ ≠ g e₂) →
        Function.Bijective (fun x ↦ g (f x)) := by
      intro g hg
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
      by_contra hne
      have hne' : f x₁ ≠ f x₂ := fun heq ↦ hne (by simpa [hf1] using congrArg Prod.fst heq)
      exact hg _ (hfM x₁) _ (hfM x₂) hne' h
    refine ⟨Equiv.ofBijective _ (hbij (fun e ↦ e.2.1) fun _ h₁ _ h₂ h ↦ (hM.2.2 _ h₁ _ h₂ h).2.1),
      Equiv.ofBijective _ (hbij (fun e ↦ e.2.2) fun _ h₁ _ h₂ h ↦ (hM.2.2 _ h₁ _ h₂ h).2.2), ?_⟩
    ext ⟨x, y, z⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.ofBijective_apply]
    constructor
    · intro hmem
      have heq : (x, y, z) = f x := (hf x).2 (x, y, z) ⟨hmem, rfl⟩
      exact ⟨x, by simp [← heq]⟩
    · rintro ⟨x', hx'⟩
      have hfx : f x' = (x', (f x').2.1, (f x').2.2) := by
        rcases hfx' : f x' with ⟨a, b, c⟩
        have ha : a = x' := by simpa [hfx'] using hf1 x'
        subst ha; rfl
      rw [← hx', ← hfx]; exact hfM x'
  · rintro ⟨hsub, σ, τ, rfl⟩
    refine ⟨hsub, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_fin]
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨x₂, _, rfl⟩
      have hx : x₁ ≠ x₂ := fun h ↦ hne (by subst h; rfl)
      exact ⟨hx, σ.injective.ne hx, τ.injective.ne hx⟩

/-- A 4D-matching in `J ⊆ (Fin u)^4` is equivalent to a triple of permutations
`ρ, σ, τ : Equiv.Perm (Fin u)` with `M = Finset.univ.image (fun w ↦ (w, ρ w, σ w, τ w))`
and `M ⊆ J`. -/
theorem isFourDMatching_iff_exists_equiv {u : ℕ}
    (J M : Finset (Fin u × Fin u × Fin u × Fin u)) :
    IsFourDMatching J M ↔
      M ⊆ J ∧ ∃ ρ σ τ : Equiv.Perm (Fin u),
        M = Finset.univ.image (fun w ↦ (w, ρ w, σ w, τ w)) := by
  constructor
  · intro hM
    refine ⟨hM.1, ?_⟩
    obtain ⟨hw, _, _, _⟩ := hM.existsUnique_coords
    choose f hf using hw
    have hf1 : ∀ w, (f w).1 = w := fun w ↦ (hf w).1.2
    have hfM : ∀ w, f w ∈ M := fun w ↦ (hf w).1.1
    have hbij : ∀ (g : Fin u × Fin u × Fin u × Fin u → Fin u),
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → g e₁ ≠ g e₂) →
        Function.Bijective (fun w ↦ g (f w)) := by
      intro g hg
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun w₁ w₂ h ↦ ?_, rfl⟩
      by_contra hne
      have hne' : f w₁ ≠ f w₂ := fun heq ↦ hne (by simpa [hf1] using congrArg Prod.fst heq)
      exact hg _ (hfM w₁) _ (hfM w₂) hne' h
    refine ⟨Equiv.ofBijective _ (hbij (fun e ↦ e.2.1) fun _ h₁ _ h₂ h ↦ (hM.2.2 _ h₁ _ h₂ h).2.1),
      Equiv.ofBijective _ (hbij (fun e ↦ e.2.2.1) fun _ h₁ _ h₂ h ↦ (hM.2.2 _ h₁ _ h₂ h).2.2.1),
      Equiv.ofBijective _ (hbij (fun e ↦ e.2.2.2) fun _ h₁ _ h₂ h ↦ (hM.2.2 _ h₁ _ h₂ h).2.2.2),
      ?_⟩
    ext ⟨w, x, y, z⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.ofBijective_apply]
    constructor
    · intro hmem
      have heq : (w, x, y, z) = f w := (hf w).2 (w, x, y, z) ⟨hmem, rfl⟩
      exact ⟨w, by simp [← heq]⟩
    · rintro ⟨w', hw'⟩
      have hfw : f w' = (w', (f w').2.1, (f w').2.2.1, (f w').2.2.2) := by
        rcases hfw' : f w' with ⟨a, b, c, d⟩
        have ha : a = w' := by simpa [hfw'] using hf1 w'
        subst ha; rfl
      rw [← hw', ← hfw]; exact hfM w'
  · rintro ⟨hsub, ρ, σ, τ, rfl⟩
    refine ⟨hsub, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_fin]
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨w₂, _, rfl⟩
      have hw : w₁ ≠ w₂ := fun h ↦ hne (by subst h; rfl)
      exact ⟨hw, ρ.injective.ne hw, σ.injective.ne hw, τ.injective.ne hw⟩

end MatchingDefs

/-! ### Padding of 3D-Matching Instances -/

section Padding

/-- Embed a triple in `(Fin k)^3` into `(Fin u)^3` via `Fin.castLE hku`. -/
def embedTriple {k u : ℕ} (hku : k ≤ u) (e : Fin k × Fin k × Fin k) :
    Fin u × Fin u × Fin u :=
  (Fin.castLE hku e.1, Fin.castLE hku e.2.1, Fin.castLE hku e.2.2)

/-- Unfolding lemma for `embedTriple`. -/
@[simp, grind =]
theorem embedTriple_apply {k u : ℕ} (hku : k ≤ u) (x y z : Fin k) :
    embedTriple hku (x, y, z) = (Fin.castLE hku x, Fin.castLE hku y, Fin.castLE hku z) :=
  rfl

/-- `embedTriple hku` is injective. -/
theorem embedTriple_injective {k u : ℕ} (hku : k ≤ u) :
    Function.Injective (embedTriple hku) := by
  intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  simp only [embedTriple, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castLE_injective hku h.1)
    (Prod.ext (Fin.castLE_injective hku h.2.1) (Fin.castLE_injective hku h.2.2))

/-- The diagonal padding triples `(x, x, x)` for `x : Fin u` with `k ≤ x.1`. -/
def padDiag (k u : ℕ) : Finset (Fin u × Fin u × Fin u) :=
  (Finset.univ.filter fun x : Fin u ↦ k ≤ x.1).image fun x ↦ (x, x, x)

/-- Membership characterization for `padDiag`. -/
@[simp, grind =]
theorem mem_padDiag_iff {k u : ℕ} {e : Fin u × Fin u × Fin u} :
    e ∈ padDiag k u ↔ ∃ x : Fin u, k ≤ x.1 ∧ e = (x, x, x) := by
  simp [padDiag, eq_comm]

/-- The padding `E_u ⊆ (Fin u)^3` of `E ⊆ (Fin k)^3` for `k ≤ u`, obtained by embedding `E` via
`Fin.castLE hku` and adjoining `(x, x, x)` for every `x : Fin u` with `k ≤ x.1`. -/
def padThreeD {k : ℕ} (E : Finset (Fin k × Fin k × Fin k)) (u : ℕ) (hku : k ≤ u) :
    Finset (Fin u × Fin u × Fin u) :=
  E.image (embedTriple hku) ∪ padDiag k u

/-- Unfolding lemma for `padThreeD`. -/
theorem padThreeD_def {k : ℕ} (E : Finset (Fin k × Fin k × Fin k)) (u : ℕ) (hku : k ≤ u) :
    padThreeD E u hku = E.image (embedTriple hku) ∪ padDiag k u :=
  rfl

/-- Membership characterization for `padThreeD`. -/
@[simp, grind =]
theorem mem_padThreeD_iff {k u : ℕ} {hku : k ≤ u} {E : Finset (Fin k × Fin k × Fin k)}
    {e : Fin u × Fin u × Fin u} :
    e ∈ padThreeD E u hku ↔
      (∃ e₀ ∈ E, embedTriple hku e₀ = e) ∨ (∃ x : Fin u, k ≤ x.1 ∧ e = (x, x, x)) := by
  simp [padThreeD]

private lemma embedTriple_notMem_padDiag {k u : ℕ} (hku : k ≤ u) (e : Fin k × Fin k × Fin k) :
    embedTriple hku e ∉ padDiag k u := by
  intro h
  rcases mem_padDiag_iff.mp h with ⟨x, hkx, hx⟩
  have h1 : e.1.1 = x.1 := by
    have := congrArg (fun p : Fin u × Fin u × Fin u ↦ p.1.1) hx
    simpa [embedTriple] using this
  exact absurd e.1.2 (by omega)

/-- The embedded image of `E` and the diagonal padding `padDiag k u` are disjoint. -/
theorem disjoint_image_embedTriple_padDiag {k u : ℕ} (hku : k ≤ u)
    (E : Finset (Fin k × Fin k × Fin k)) :
    Disjoint (E.image (embedTriple hku)) (padDiag k u) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases Finset.mem_image.mp he₁ with ⟨e₀, _, rfl⟩
  exact embedTriple_notMem_padDiag hku e₀ he₂

/-- Every 3D-matching of `padThreeD E u hku` must contain every diagonal triple `(x, x, x)` with
`k ≤ x.1`. -/
theorem padDiag_subset_of_isThreeDMatching_padThreeD {k u : ℕ} {hku : k ≤ u}
    {E : Finset (Fin k × Fin k × Fin k)} {M : Finset (Fin u × Fin u × Fin u)}
    (hM : IsThreeDMatching (padThreeD E u hku) M) :
    padDiag k u ⊆ M := by
  intro e he
  rcases mem_padDiag_iff.mp he with ⟨x, hkx, rfl⟩
  obtain ⟨e', ⟨he'M, he'1⟩, _⟩ := hM.existsUnique_coords.1 x
  rcases mem_padThreeD_iff.mp (hM.1 he'M) with ⟨⟨a, b, c⟩, _, heq⟩ | ⟨w, _, rfl⟩
  · have hax : a.1 = x.1 := by
      have := congrArg (fun p : Fin u × Fin u × Fin u ↦ p.1.1) heq
      simpa [embedTriple, he'1] using this
    exact absurd a.2 (by omega)
  · have hwx : w = x := he'1
    simpa [hwx] using he'M

/-- Padding preserves the covering property of a 3D-matching instance. -/
theorem coversThreeD_padThreeD {k u : ℕ} (hku : k ≤ u) {E : Finset (Fin k × Fin k × Fin k)}
    (hE : CoversThreeD E) : CoversThreeD (padThreeD E u hku) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x.1 < k
    · rcases hE.1 ⟨x.1, hx⟩ with ⟨e, heE, he1⟩
      refine ⟨embedTriple hku e, mem_padThreeD_iff.mpr (Or.inl ⟨e, heE, rfl⟩), ?_⟩
      ext; simpa [embedTriple] using congrArg Fin.val he1
    · exact ⟨(x, x, x), mem_padThreeD_iff.mpr (Or.inr ⟨x, by omega, rfl⟩), rfl⟩
  · intro y
    by_cases hy : y.1 < k
    · rcases hE.2.1 ⟨y.1, hy⟩ with ⟨e, heE, he2⟩
      refine ⟨embedTriple hku e, mem_padThreeD_iff.mpr (Or.inl ⟨e, heE, rfl⟩), ?_⟩
      ext; simpa [embedTriple] using congrArg Fin.val he2
    · exact ⟨(y, y, y), mem_padThreeD_iff.mpr (Or.inr ⟨y, by omega, rfl⟩), rfl⟩
  · intro z
    by_cases hz : z.1 < k
    · rcases hE.2.2 ⟨z.1, hz⟩ with ⟨e, heE, he3⟩
      refine ⟨embedTriple hku e, mem_padThreeD_iff.mpr (Or.inl ⟨e, heE, rfl⟩), ?_⟩
      ext; simpa [embedTriple] using congrArg Fin.val he3
    · exact ⟨(z, z, z), mem_padThreeD_iff.mpr (Or.inr ⟨z, by omega, rfl⟩), rfl⟩

/-- The cardinality of `padDiag k u` equals `u - k`. -/
theorem card_padDiag (k u : ℕ) : (padDiag k u).card = u - k := by
  rw [padDiag, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
  have hbij : (Finset.univ.filter fun x : Fin u ↦ k ≤ x.1).card = (Finset.Ico k u).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Ico.mpr ⟨hx, x.2⟩
    · intro b hb
      rcases Finset.mem_Ico.mp hb with ⟨hkb, hbu⟩
      exact ⟨⟨b, hbu⟩, by simp [hkb], rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Padding a 3D-matching instance `E ⊆ (Fin k)^3` to `(Fin u)^3` preserves the number of
3D-matchings: `#3DM(E_u) = #3DM(E)`. -/
theorem countThreeDMatching_padThreeD {k u : ℕ} (hku : k ≤ u)
    (E : Finset (Fin k × Fin k × Fin k)) :
    countThreeDMatching (padThreeD E u hku) = countThreeDMatching E := by
  classical
  rw [countThreeDMatching_def, countThreeDMatching_def]
  symm
  refine Finset.card_bij (fun M _ ↦ M.image (embedTriple hku) ∪ padDiag k u) ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM ⊢
    rcases hM with ⟨_, hMatch⟩
    have hsub : M.image (embedTriple hku) ∪ padDiag k u ⊆ padThreeD E u hku := by
      intro e he
      rcases Finset.mem_union.mp he with he₁ | he₂
      · rcases Finset.mem_image.mp he₁ with ⟨e₀, he₀M, rfl⟩
        exact mem_padThreeD_iff.mpr (Or.inl ⟨e₀, hMatch.1 he₀M, rfl⟩)
      · exact Finset.mem_union_right _ he₂
    refine ⟨hsub, hsub, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (disjoint_image_embedTriple_padDiag hku M),
        Finset.card_image_of_injective _ (embedTriple_injective hku),
        hMatch.2.1, card_padDiag]
      omega
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_union.mp he₁ with h₁ | h₁ <;>
        rcases Finset.mem_union.mp he₂ with h₂ | h₂
      · rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
        have hd := hMatch.2.2 a₁ ha₁ a₂ ha₂ (fun h ↦ hne (by rw [h]))
        exact ⟨fun h ↦ hd.1 (Fin.castLE_injective hku h),
          fun h ↦ hd.2.1 (Fin.castLE_injective hku h),
          fun h ↦ hd.2.2 (Fin.castLE_injective hku h)⟩
      · rcases Finset.mem_image.mp h₁ with ⟨a₁, _, rfl⟩
        rcases mem_padDiag_iff.mp h₂ with ⟨x₂, hkx₂, rfl⟩
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have : a₁.1.1 = x₂.1 := congrArg Fin.val h; exact absurd a₁.1.2 (by omega)
        · have : a₁.2.1.1 = x₂.1 := congrArg Fin.val h; exact absurd a₁.2.1.2 (by omega)
        · have : a₁.2.2.1 = x₂.1 := congrArg Fin.val h; exact absurd a₁.2.2.2 (by omega)
      · rcases mem_padDiag_iff.mp h₁ with ⟨x₁, hkx₁, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨a₂, _, rfl⟩
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have : x₁.1 = a₂.1.1 := congrArg Fin.val h; exact absurd a₂.1.2 (by omega)
        · have : x₁.1 = a₂.2.1.1 := congrArg Fin.val h; exact absurd a₂.2.1.2 (by omega)
        · have : x₁.1 = a₂.2.2.1 := congrArg Fin.val h; exact absurd a₂.2.2.2 (by omega)
      · rcases mem_padDiag_iff.mp h₁ with ⟨x₁, _, rfl⟩
        rcases mem_padDiag_iff.mp h₂ with ⟨x₂, _, rfl⟩
        have hx : x₁ ≠ x₂ := fun h ↦ hne (by rw [h])
        exact ⟨hx, hx, hx⟩
  · intro M₁ _ M₂ _ heq
    ext e
    have hmem : embedTriple hku e ∈ M₁.image (embedTriple hku) ∪ padDiag k u ↔
        embedTriple hku e ∈ M₂.image (embedTriple hku) ∪ padDiag k u := by rw [heq]
    simp only [Finset.mem_union, embedTriple_notMem_padDiag hku e, or_false, Finset.mem_image,
      (embedTriple_injective hku).eq_iff, exists_eq_right] at hmem
    exact hmem
  · intro M' hM'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM'
    rcases hM' with ⟨_, hMatch'⟩
    have hdiag : padDiag k u ⊆ M' := padDiag_subset_of_isThreeDMatching_padThreeD hMatch'
    let M : Finset (Fin k × Fin k × Fin k) := E.filter fun e ↦ embedTriple hku e ∈ M'
    have himg : M.image (embedTriple hku) = M' \ padDiag k u := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, M]
      constructor
      · rintro ⟨e₀, ⟨_, he₀M'⟩, rfl⟩
        exact ⟨he₀M', embedTriple_notMem_padDiag hku e₀⟩
      · rintro ⟨heM', heNot⟩
        rcases mem_padThreeD_iff.mp (hMatch'.1 heM') with ⟨e₀, he₀E, rfl⟩ | ⟨x, hkx, rfl⟩
        · exact ⟨e₀, ⟨he₀E, heM'⟩, rfl⟩
        · exact absurd (mem_padDiag_iff.mpr ⟨x, hkx, rfl⟩) heNot
    have hEqM' : M.image (embedTriple hku) ∪ padDiag k u = M' := by
      rw [himg, Finset.sdiff_union_of_subset hdiag]
    have hMsub : M ⊆ E := Finset.filter_subset _ E
    have hMcard : M.card = k := by
      have h1 : (M.image (embedTriple hku)).card = M'.card - (padDiag k u).card := by
        rw [himg, Finset.card_sdiff_of_subset hdiag]
      rw [Finset.card_image_of_injective _ (embedTriple_injective hku),
        hMatch'.2.1, card_padDiag] at h1
      omega
    have hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2 := by
      intro e₁ he₁ e₂ he₂ hne
      have hd := hMatch'.2.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
        ((embedTriple_injective hku).ne hne)
      exact ⟨fun h ↦ hd.1 (by simp [embedTriple, h]),
        fun h ↦ hd.2.1 (by simp [embedTriple, h]),
        fun h ↦ hd.2.2 (by simp [embedTriple, h])⟩
    refine ⟨M, ?_, hEqM'⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hMsub, hMsub, hMcard, hMdisj⟩

end Padding

/-! ### The Join of Two 3D-Matchings (Section 4.2) -/

section JoinConstruction

/-- The common ground-set size `u = max k k' + 1` of the join of two 3D-matching instances
on `Fin k` and `Fin k'`. -/
def joinSize (k k' : ℕ) : ℕ :=
  max k k' + 1

/-- Unfolding lemma for `joinSize`. -/
@[simp, grind =]
theorem joinSize_def (k k' : ℕ) : joinSize k k' = max k k' + 1 :=
  rfl

/-- `NeZero` instance for `joinSize k k'` (since `joinSize k k' = max k k' + 1 ≥ 1`). -/
instance instNeZeroJoinSize (k k' : ℕ) : NeZero (joinSize k k') :=
  ⟨Nat.succ_ne_zero _⟩

/-- `k ≤ joinSize k k'`. -/
theorem left_le_joinSize (k k' : ℕ) : k ≤ joinSize k k' := by
  simp only [joinSize]
  omega

/-- `k' ≤ joinSize k k'`. -/
theorem right_le_joinSize (k k' : ℕ) : k' ≤ joinSize k k' := by
  simp only [joinSize]
  omega

/-- `1 ≤ joinSize k k'`. -/
theorem one_le_joinSize (k k' : ℕ) : 1 ≤ joinSize k k' := by
  simp only [joinSize]
  omega

/-- `2 ≤ joinSize k k'` whenever at least one of `k` or `k'` is positive. -/
theorem two_le_joinSize {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k') : 2 ≤ joinSize k k' := by
  simp only [joinSize]
  omega

/-- Cyclic shift by `+1` modulo `u` on `Fin u`, representing `x +_u 1`. -/
def shiftOne (u : ℕ) (x : Fin u) : Fin u :=
  ⟨(x.1 + 1) % u, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos x).ne')⟩

/-- Unfolding lemma for the value of `shiftOne`. -/
@[simp, grind =]
theorem val_shiftOne (u : ℕ) (x : Fin u) : (shiftOne u x).1 = (x.1 + 1) % u :=
  rfl

/-- `shiftOne u` is injective. -/
theorem shiftOne_injective (u : ℕ) : Function.Injective (shiftOne u) := by
  intro x y h
  have hv : (x.1 + 1) % u = (y.1 + 1) % u := congrArg Fin.val h
  rcases u with _ | u'
  · exact Fin.elim0 x
  · by_cases hx : x.1 < u' <;> by_cases hy : y.1 < u'
    · have h1 : (x.1 + 1) % (u' + 1) = x.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (y.1 + 1) % (u' + 1) = y.1 + 1 := Nat.mod_eq_of_lt (by omega)
      exact Fin.ext (by omega)
    · have h1 : (x.1 + 1) % (u' + 1) = x.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hy' : y.1 = u' := by omega
      have h2 : (y.1 + 1) % (u' + 1) = 0 := by rw [hy', Nat.mod_self]
      omega
    · have hx' : x.1 = u' := by omega
      have h1 : (x.1 + 1) % (u' + 1) = 0 := by rw [hx', Nat.mod_self]
      have h2 : (y.1 + 1) % (u' + 1) = y.1 + 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · exact Fin.ext (by omega)

/-- `shiftOne u` is bijective on `Fin u`. -/
theorem shiftOne_bijective (u : ℕ) : Function.Bijective (shiftOne u) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨shiftOne_injective u, rfl⟩

/-- `shiftOne u` has no fixed points whenever `2 ≤ u`. -/
theorem shiftOne_ne_self {u : ℕ} (hu : 2 ≤ u) (x : Fin u) : shiftOne u x ≠ x := by
  intro h
  have hv : (x.1 + 1) % u = x.1 := congrArg Fin.val h
  by_cases hx : x.1 + 1 < u
  · rw [Nat.mod_eq_of_lt hx] at hv; omega
  · have hxu : x.1 + 1 = u := by omega
    rw [hxu, Nat.mod_self] at hv; omega

/-- `shiftOne (u + 1)` maps `Fin.last u` to `0`. -/
@[simp, grind =]
theorem shiftOne_last (u : ℕ) : shiftOne (u + 1) (Fin.last u) = 0 := by
  ext
  simp [shiftOne, Fin.last]

/-- Iteration of `shiftOne u` by `n` steps shifts by `+ n` modulo `u`. -/
theorem val_shiftOne_iterate (u : ℕ) (n : ℕ) (x : Fin u) :
    ((shiftOne u)^[n] x).1 = (x.1 + n) % u := by
  induction n generalizing x with
  | zero =>
    simp [Nat.mod_eq_of_lt x.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, val_shiftOne, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega

/-- Every element of `Fin u` is reachable from any starting element `x₀` by iterating
`shiftOne u`. -/
theorem exists_shiftOne_iterate_eq {u : ℕ} (x₀ w : Fin u) :
    ∃ n : ℕ, (shiftOne u)^[n] x₀ = w := by
  refine ⟨(w.1 + u - x₀.1) % u, ?_⟩
  ext
  rw [val_shiftOne_iterate, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : x₀.1 + (w.1 + u - x₀.1) = w.1 + u := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt w.2]

/-- The first distinguished hyperedge `H = (u, u, u, u)` (in 0-based coordinates,
`(last, last, last, last)`) of the join `join(E, E')`. -/
def joinFirstEdge (k k' : ℕ) :
    Fin (joinSize k k') × Fin (joinSize k k') × Fin (joinSize k k') × Fin (joinSize k k') :=
  let m : Fin (joinSize k k') := Fin.last (max k k')
  (m, m, m, m)

/-- The second distinguished hyperedge `H' = (1, u, u, u)` (in 0-based coordinates,
`(0, last, last, last)`) of the join `join(E, E')`. -/
def joinSecondEdge (k k' : ℕ) :
    Fin (joinSize k k') × Fin (joinSize k k') × Fin (joinSize k k') × Fin (joinSize k k') :=
  let m : Fin (joinSize k k') := Fin.last (max k k')
  (0, m, m, m)

/-- Lift a padded triple `(x, y, z)` into `(x, x, y, z)` for the first branch of the join. -/
def joinLeftLift {u : ℕ} (e : Fin u × Fin u × Fin u) :
    Fin u × Fin u × Fin u × Fin u :=
  (e.1, e.1, e.2.1, e.2.2)

/-- Lift a padded triple `(x, y, z)` into `(x +_u 1, x, y, z)` for the second branch of
the join. -/
def joinRightLift {u : ℕ} (e : Fin u × Fin u × Fin u) :
    Fin u × Fin u × Fin u × Fin u :=
  (shiftOne u e.1, e.1, e.2.1, e.2.2)

/-- Unfolding lemma for `joinLeftLift`. -/
@[simp, grind =]
theorem joinLeftLift_apply {u : ℕ} (x y z : Fin u) :
    joinLeftLift (x, y, z) = (x, x, y, z) :=
  rfl

/-- Unfolding lemma for `joinRightLift`. -/
@[simp, grind =]
theorem joinRightLift_apply {u : ℕ} (x y z : Fin u) :
    joinRightLift (x, y, z) = (shiftOne u x, x, y, z) :=
  rfl

/-- `joinLeftLift` is injective. -/
theorem joinLeftLift_injective {u : ℕ} : Function.Injective (@joinLeftLift u) := by
  intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  simp only [joinLeftLift, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.2.1 h.2.2.2)

/-- `joinRightLift` is injective. -/
theorem joinRightLift_injective {u : ℕ} : Function.Injective (@joinRightLift u) := by
  intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  simp only [joinRightLift, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)

/-- The 4-uniform 4-partite hypergraph `J ⊆ (Fin u)^4` of the join `join(E, E')` from Section 4.2,
formed as the union of `{(x, x, y, z) | (x, y, z) ∈ E_u}` and
`{(x +_u 1, x, y, z) | (x, y, z) ∈ E'_u}`. -/
def joinHypergraph {k k' : ℕ}
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    Finset (Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k')) :=
  (padThreeD E (joinSize k k') (left_le_joinSize k k')).image joinLeftLift ∪
    (padThreeD E' (joinSize k k') (right_le_joinSize k k')).image joinRightLift

/-- Unfolding lemma for `joinHypergraph`. -/
theorem joinHypergraph_def {k k' : ℕ}
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    joinHypergraph E E' =
      (padThreeD E (joinSize k k') (left_le_joinSize k k')).image joinLeftLift ∪
        (padThreeD E' (joinSize k k') (right_le_joinSize k k')).image joinRightLift :=
  rfl

/-- Membership characterization for `joinHypergraph`. -/
@[simp, grind =]
theorem mem_joinHypergraph_iff {k k' : ℕ}
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {e : Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k')} :
    e ∈ joinHypergraph E E' ↔
      (∃ t ∈ padThreeD E (joinSize k k') (left_le_joinSize k k'), joinLeftLift t = e) ∨
      (∃ t ∈ padThreeD E' (joinSize k k') (right_le_joinSize k k'), joinRightLift t = e) := by
  simp only [joinHypergraph, Finset.mem_union, Finset.mem_image]

/-- The two branches of `joinHypergraph E E'` are disjoint whenever `1 ≤ k ∨ 1 ≤ k'`. -/
theorem disjoint_joinHypergraph_branches {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    Disjoint
      ((padThreeD E (joinSize k k') (left_le_joinSize k k')).image joinLeftLift)
      ((padThreeD E' (joinSize k k') (right_le_joinSize k k')).image joinRightLift) := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨⟨x, y, z⟩, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨⟨x', y', z'⟩, _, hEq⟩
  simp only [joinLeftLift, joinRightLift, Prod.mk.injEq] at hEq
  rw [hEq.2.1] at hEq
  exact shiftOne_ne_self (two_le_joinSize hpos) x hEq.1

/-- `joinFirstEdge k k'` always belongs to `joinHypergraph E E'`. -/
theorem joinFirstEdge_mem_joinHypergraph {k k' : ℕ}
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    joinFirstEdge k k' ∈ joinHypergraph E E' := by
  refine mem_joinHypergraph_iff.mpr (Or.inl ?_)
  refine ⟨(Fin.last (max k k'), Fin.last (max k k'), Fin.last (max k k')), ?_, rfl⟩
  exact mem_padThreeD_iff.mpr (Or.inr ⟨Fin.last (max k k'), by simp [Fin.last], rfl⟩)

/-- `joinSecondEdge k k'` always belongs to `joinHypergraph E E'`. -/
theorem joinSecondEdge_mem_joinHypergraph {k k' : ℕ}
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    joinSecondEdge k k' ∈ joinHypergraph E E' := by
  refine mem_joinHypergraph_iff.mpr (Or.inr ?_)
  refine ⟨(Fin.last (max k k'), Fin.last (max k k'), Fin.last (max k k')), ?_, ?_⟩
  · exact mem_padThreeD_iff.mpr (Or.inr ⟨Fin.last (max k k'), by simp [Fin.last], rfl⟩)
  · ext <;> simp [joinRightLift, joinSecondEdge, shiftOne, Fin.last, joinSize]

/-- `joinFirstEdge k k'` and `joinSecondEdge k k'` are distinct whenever `1 ≤ k ∨ 1 ≤ k'`. -/
theorem joinFirstEdge_ne_joinSecondEdge {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k') :
    joinFirstEdge k k' ≠ joinSecondEdge k k' := by
  intro h
  have h1 : (Fin.last (max k k') : Fin (joinSize k k')).1 = (0 : Fin (joinSize k k')).1 :=
    congrArg (fun p ↦ p.1.1) h
  simp only [Fin.val_last, Fin.val_zero] at h1
  omega

/-- `joinFirstEdge` and `joinSecondEdge` are the only hyperedges in `joinHypergraph E E'` whose
last coordinate equals `Fin.last (max k k')` (corresponding to `u` in 1-based indexing). -/
theorem eq_joinFirstEdge_or_joinSecondEdge_of_last_eq {k k' : ℕ}
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {e : Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k')}
    (he : e ∈ joinHypergraph E E') (hlast : e.2.2.2 = Fin.last (max k k')) :
    e = joinFirstEdge k k' ∨ e = joinSecondEdge k k' := by
  rcases mem_joinHypergraph_iff.mp he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · left
    rcases mem_padThreeD_iff.mp ht with ⟨⟨a, b, c⟩, _, rfl⟩ | ⟨x, _, rfl⟩
    · have hval : c.1 = max k k' := congrArg Fin.val hlast
      have hlt : c.1 < k := c.2
      omega
    · have hx : x = Fin.last (max k k') := hlast
      simp [joinLeftLift, joinFirstEdge, hx]
  · right
    rcases mem_padThreeD_iff.mp ht with ⟨⟨a, b, c⟩, _, rfl⟩ | ⟨x, _, rfl⟩
    · have hval : c.1 = max k k' := congrArg Fin.val hlast
      have hlt : c.1 < k' := c.2
      omega
    · have hx : x = Fin.last (max k k') := hlast
      subst hx
      ext <;> simp [joinRightLift, joinSecondEdge, shiftOne, Fin.last, joinSize]

/-- If `E` covers `(Fin k)^3`, then `joinHypergraph E E'` covers `(Fin (joinSize k k'))^4`. -/
theorem coversFourD_joinHypergraph {k k' : ℕ}
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    CoversFourD (joinHypergraph E E') := by
  have hpad : CoversThreeD (padThreeD E (joinSize k k') (left_le_joinSize k k')) :=
    coversThreeD_padThreeD (left_le_joinSize k k') hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w; rcases hpad.1 w with ⟨t, ht, ht1⟩
    exact ⟨joinLeftLift t, mem_joinHypergraph_iff.mpr (Or.inl ⟨t, ht, rfl⟩), ht1⟩
  · intro x; rcases hpad.1 x with ⟨t, ht, ht1⟩
    exact ⟨joinLeftLift t, mem_joinHypergraph_iff.mpr (Or.inl ⟨t, ht, rfl⟩), ht1⟩
  · intro y; rcases hpad.2.1 y with ⟨t, ht, ht2⟩
    exact ⟨joinLeftLift t, mem_joinHypergraph_iff.mpr (Or.inl ⟨t, ht, rfl⟩), ht2⟩
  · intro z; rcases hpad.2.2 z with ⟨t, ht, ht3⟩
    exact ⟨joinLeftLift t, mem_joinHypergraph_iff.mpr (Or.inl ⟨t, ht, rfl⟩), ht3⟩

/-- Every hyperedge in `joinHypergraph E E'` has first coordinate equal either to its second
coordinate `x` or to `shiftOne u x`. -/
theorem joinHypergraph_fst_eq_snd_or_shiftOne {k k' : ℕ}
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {e : Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k')}
    (he : e ∈ joinHypergraph E E') :
    e.1 = e.2.1 ∨ e.1 = shiftOne (joinSize k k') e.2.1 := by
  rcases mem_joinHypergraph_iff.mp he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If a 4D-matching `M` of `joinHypergraph E E'` contains a hyperedge with `e.1 = e.2.1`, then
every hyperedge in `M` has `e.1 = e.2.1` (and hence lies in the first branch). -/
theorem IsFourDMatching.all_fst_eq_snd_of_exists {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {M : Finset (Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k'))}
    (hM : IsFourDMatching (joinHypergraph E E') M)
    {e₀ : Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k')}
    (he₀ : e₀ ∈ M) (he₀eq : e₀.1 = e₀.2.1) :
    ∀ e ∈ M, e.1 = e.2.1 := by
  have hstep : ∀ x : Fin (joinSize k k'), (∃ e ∈ M, e.1 = x ∧ e.2.1 = x) →
      ∃ e ∈ M, e.1 = shiftOne (joinSize k k') x ∧ e.2.1 = shiftOne (joinSize k k') x := by
    intro x ⟨e, heM, he1, he2⟩
    obtain ⟨e', ⟨he'M, he'1⟩, _⟩ := hM.existsUnique_coords.1 (shiftOne (joinSize k k') x)
    refine ⟨e', he'M, he'1, ?_⟩
    rcases joinHypergraph_fst_eq_snd_or_shiftOne (hM.1 he'M) with hsame | hshift
    · exact hsame.symm.trans he'1
    · exfalso
      have h2eq : e'.2.1 = x := shiftOne_injective _ (hshift.symm.trans he'1)
      have hne : e' ≠ e := by
        intro hEq
        rw [hEq, he1] at he'1
        exact shiftOne_ne_self (two_le_joinSize hpos) x he'1.symm
      exact (hM.2.2 e' he'M e heM hne).2.1 (h2eq.trans he2.symm)
  have hiter : ∀ n : ℕ, ∃ e ∈ M,
      e.1 = (shiftOne (joinSize k k'))^[n] e₀.1 ∧
      e.2.1 = (shiftOne (joinSize k k'))^[n] e₀.1 := by
    intro n
    induction n with
    | zero => exact ⟨e₀, he₀, rfl, he₀eq.symm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  intro e heM
  rcases exists_shiftOne_iterate_eq e₀.1 e.1 with ⟨n, hn⟩
  rcases hiter n with ⟨e', he'M, he'1, he'2⟩
  have heq : e = e' := (hM.existsUnique_coords.1 e.1).unique ⟨heM, rfl⟩ ⟨he'M, he'1.trans hn⟩
  rw [heq, he'1, he'2]

/-- If a 4D-matching `M` of `joinHypergraph E E'` contains a hyperedge with
`e.1 = shiftOne u e.2.1`, then every hyperedge in `M` has `e.1 = shiftOne u e.2.1` (and hence lies
in the second branch). -/
theorem IsFourDMatching.all_fst_eq_shiftOne_of_exists {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {M : Finset (Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k'))}
    (hM : IsFourDMatching (joinHypergraph E E') M)
    {e₀ : Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k')}
    (he₀ : e₀ ∈ M) (he₀eq : e₀.1 = shiftOne (joinSize k k') e₀.2.1) :
    ∀ e ∈ M, e.1 = shiftOne (joinSize k k') e.2.1 := by
  have hstep : ∀ x : Fin (joinSize k k'),
      (∃ e ∈ M, e.1 = shiftOne (joinSize k k') x ∧ e.2.1 = x) →
      ∃ e ∈ M, e.1 = shiftOne (joinSize k k') (shiftOne (joinSize k k') x) ∧
        e.2.1 = shiftOne (joinSize k k') x := by
    intro x ⟨e, heM, he1, he2⟩
    obtain ⟨e', ⟨he'M, he'2⟩, _⟩ := hM.existsUnique_coords.2.1 (shiftOne (joinSize k k') x)
    refine ⟨e', he'M, ?_, he'2⟩
    rcases joinHypergraph_fst_eq_snd_or_shiftOne (hM.1 he'M) with hsame | hshift
    · exfalso
      have hne : e' ≠ e := by
        intro hEq
        rw [hEq, he2] at he'2
        exact shiftOne_ne_self (two_le_joinSize hpos) x he'2.symm
      exact (hM.2.2 e' he'M e heM hne).1 (hsame.trans (he'2.trans he1.symm))
    · exact hshift.trans (congrArg (shiftOne (joinSize k k')) he'2)
  have hiter : ∀ n : ℕ, ∃ e ∈ M,
      e.1 = shiftOne (joinSize k k') ((shiftOne (joinSize k k'))^[n] e₀.2.1) ∧
      e.2.1 = (shiftOne (joinSize k k'))^[n] e₀.2.1 := by
    intro n
    induction n with
    | zero => exact ⟨e₀, he₀, he₀eq, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  intro e heM
  rcases exists_shiftOne_iterate_eq e₀.2.1 e.2.1 with ⟨n, hn⟩
  rcases hiter n with ⟨e', he'M, he'1, he'2⟩
  have heq : e = e' :=
    (hM.existsUnique_coords.2.1 e.2.1).unique ⟨heM, rfl⟩ ⟨he'M, he'2.trans hn⟩
  rw [heq, he'1, he'2]

/-- Every 4D-matching `M` of `joinHypergraph E E'` contains either `joinFirstEdge k k'` or
`joinSecondEdge k k'`, and never both (when `1 ≤ k ∨ 1 ≤ k'`). -/
theorem isFourDMatching_join_mem_first_or_second {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {M : Finset (Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k'))}
    (hM : IsFourDMatching (joinHypergraph E E') M) :
    (joinFirstEdge k k' ∈ M ∧ joinSecondEdge k k' ∉ M) ∨
      (joinSecondEdge k k' ∈ M ∧ joinFirstEdge k k' ∉ M) := by
  obtain ⟨e, ⟨heM, he4⟩, _⟩ := hM.existsUnique_coords.2.2.2 (Fin.last (max k k'))
  rcases eq_joinFirstEdge_or_joinSecondEdge_of_last_eq (hM.1 heM) he4 with rfl | rfl
  · left
    refine ⟨heM, fun h2 ↦ ?_⟩
    exact (hM.2.2 _ h2 _ heM (joinFirstEdge_ne_joinSecondEdge hpos).symm).2.2.2 rfl
  · right
    refine ⟨heM, fun h1 ↦ ?_⟩
    exact (hM.2.2 _ h1 _ heM (joinFirstEdge_ne_joinSecondEdge hpos)).2.2.2 rfl

/-- A 4D-matching of `J \ {H'}` is precisely a 4D-matching of `J` containing `H`. -/
theorem isFourDMatching_join_mem_first_iff_erase_second {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {M : Finset (Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k'))} :
    IsFourDMatching ((joinHypergraph E E').erase (joinSecondEdge k k')) M ↔
      IsFourDMatching (joinHypergraph E E') M ∧ joinFirstEdge k k' ∈ M := by
  constructor
  · intro hM
    have hsub : M ⊆ joinHypergraph E E' := hM.1.trans (Finset.erase_subset _ _)
    have hM' : IsFourDMatching (joinHypergraph E E') M := ⟨hsub, hM.2.1, hM.2.2⟩
    refine ⟨hM', ?_⟩
    obtain ⟨e, ⟨heM, he4⟩, _⟩ := hM'.existsUnique_coords.2.2.2 (Fin.last (max k k'))
    rcases eq_joinFirstEdge_or_joinSecondEdge_of_last_eq (hsub heM) he4 with rfl | rfl
    · exact heM
    · exact absurd (hM.1 heM) (Finset.notMem_erase _ _)
  · rintro ⟨hM, h1⟩
    refine ⟨fun e heM ↦ Finset.mem_erase.mpr ⟨fun h2 ↦ ?_, hM.1 heM⟩, hM.2.1, hM.2.2⟩
    subst h2
    exact (hM.2.2 _ heM _ h1 (joinFirstEdge_ne_joinSecondEdge hpos).symm).2.2.2 rfl

/-- A 4D-matching of `J \ {H}` is precisely a 4D-matching of `J` containing `H'`. -/
theorem isFourDMatching_join_mem_second_iff_erase_first {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} {E' : Finset (Fin k' × Fin k' × Fin k')}
    {M : Finset (Fin (joinSize k k') × Fin (joinSize k k') ×
      Fin (joinSize k k') × Fin (joinSize k k'))} :
    IsFourDMatching ((joinHypergraph E E').erase (joinFirstEdge k k')) M ↔
      IsFourDMatching (joinHypergraph E E') M ∧ joinSecondEdge k k' ∈ M := by
  constructor
  · intro hM
    have hsub : M ⊆ joinHypergraph E E' := hM.1.trans (Finset.erase_subset _ _)
    have hM' : IsFourDMatching (joinHypergraph E E') M := ⟨hsub, hM.2.1, hM.2.2⟩
    refine ⟨hM', ?_⟩
    obtain ⟨e, ⟨heM, he4⟩, _⟩ := hM'.existsUnique_coords.2.2.2 (Fin.last (max k k'))
    rcases eq_joinFirstEdge_or_joinSecondEdge_of_last_eq (hsub heM) he4 with rfl | rfl
    · exact absurd (hM.1 heM) (Finset.notMem_erase _ _)
    · exact heM
  · rintro ⟨hM, h2⟩
    refine ⟨fun e heM ↦ Finset.mem_erase.mpr ⟨fun h1 ↦ ?_, hM.1 heM⟩, hM.2.1, hM.2.2⟩
    subst h1
    exact (hM.2.2 _ heM _ h2 (joinFirstEdge_ne_joinSecondEdge hpos)).2.2.2 rfl

/-- Removing `joinSecondEdge k k'` from `joinHypergraph E E'` yields a 4D-matching instance with
exactly `countThreeDMatching E` solutions (`lem:joinminusH`, first equality). -/
theorem countFourDMatching_join_erase_second {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    countFourDMatching ((joinHypergraph E E').erase (joinSecondEdge k k')) =
      countThreeDMatching E := by
  classical
  rw [← countThreeDMatching_padThreeD (left_le_joinSize k k') E,
    countFourDMatching_def, countThreeDMatching_def]
  symm
  refine Finset.card_bij (fun M _ ↦ M.image joinLeftLift) ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM ⊢
    rcases hM with ⟨_, hMatch⟩
    have hsub : M.image joinLeftLift ⊆ (joinHypergraph E E').erase (joinSecondEdge k k') := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨x, y, z⟩, htM, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_,
        mem_joinHypergraph_iff.mpr (Or.inl ⟨(x, y, z), hMatch.1 htM, rfl⟩)⟩
      have h1 : x = (0 : Fin (joinSize k k')) := (Prod.mk.inj hEq).1
      have h2 : x = Fin.last (max k k') := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have hval : (0 : Fin (joinSize k k')).1 = (Fin.last (max k k') : Fin (joinSize k k')).1 :=
        congrArg Fin.val (h1.symm.trans h2)
      simp only [Fin.val_zero, Fin.val_last] at hval
      omega
    refine ⟨hsub, hsub, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ joinLeftLift_injective, hMatch.2.1]
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨t₂, ht₂, rfl⟩
      have hd := hMatch.2.2 t₁ ht₁ t₂ ht₂ (fun h ↦ hne (by rw [h]))
      exact ⟨hd.1, hd.1, hd.2.1, hd.2.2⟩
  · intro M₁ _ M₂ _ heq
    ext t
    have hiff : joinLeftLift t ∈ M₁.image joinLeftLift ↔
        joinLeftLift t ∈ M₂.image joinLeftLift := by rw [heq]
    simpa only [Finset.mem_image, joinLeftLift_injective.eq_iff, exists_eq_right] using hiff
  · intro M' hM'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM'
    rcases hM' with ⟨_, hMatch'⟩
    obtain ⟨hMatchJ, h1M'⟩ :=
      (isFourDMatching_join_mem_first_iff_erase_second hpos).mp hMatch'
    have hall : ∀ e ∈ M', e.1 = e.2.1 :=
      hMatchJ.all_fst_eq_snd_of_exists hpos h1M' rfl
    let M : Finset (Fin (joinSize k k') × Fin (joinSize k k') × Fin (joinSize k k')) :=
      M'.image fun e ↦ (e.2.1, e.2.2.1, e.2.2.2)
    have hMimg : M.image joinLeftLift = M' := by
      ext ⟨w, x, y, z⟩
      simp only [Finset.mem_image, M]
      constructor
      · rintro ⟨_, ⟨⟨w', x', y', z'⟩, he'M', rfl⟩, hEq⟩
        have hwx' : w' = x' := hall _ he'M'
        simp only [joinLeftLift, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        simpa [hwx'] using he'M'
      · intro heM'
        have hwx : w = x := hall _ heM'
        exact ⟨(x, y, z), ⟨(w, x, y, z), heM', rfl⟩, by simp [joinLeftLift, hwx]⟩
    have hMsub : M ⊆ padThreeD E (joinSize k k') (left_le_joinSize k k') := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨e, heM', rfl⟩
      rcases mem_joinHypergraph_iff.mp (hMatchJ.1 heM') with ⟨t₀, ht₀, rfl⟩ | ⟨t₀, _, rfl⟩
      · exact ht₀
      · exfalso
        exact shiftOne_ne_self (two_le_joinSize hpos) t₀.1 (hall _ heM')
    have hMcard : M.card = joinSize k k' := by
      have hcard := congrArg Finset.card hMimg
      rw [Finset.card_image_of_injective _ joinLeftLift_injective, hMatch'.2.1] at hcard
      exact hcard
    have hMdisj : ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ →
        t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2 := by
      intro t₁ ht₁ t₂ ht₂ hne
      have he₁ : joinLeftLift t₁ ∈ M' := by rw [← hMimg]; exact Finset.mem_image_of_mem _ ht₁
      have he₂ : joinLeftLift t₂ ∈ M' := by rw [← hMimg]; exact Finset.mem_image_of_mem _ ht₂
      have hd := hMatch'.2.2 _ he₁ _ he₂ (joinLeftLift_injective.ne hne)
      exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2⟩
    refine ⟨M, ?_, hMimg⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hMsub, hMsub, hMcard, hMdisj⟩

/-- Removing `joinFirstEdge k k'` from `joinHypergraph E E'` yields a 4D-matching instance with
exactly `countThreeDMatching E'` solutions (`lem:joinminusH`, second equality). -/
theorem countFourDMatching_join_erase_first {k k' : ℕ} (hpos : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    countFourDMatching ((joinHypergraph E E').erase (joinFirstEdge k k')) =
      countThreeDMatching E' := by
  classical
  rw [← countThreeDMatching_padThreeD (right_le_joinSize k k') E',
    countFourDMatching_def, countThreeDMatching_def]
  symm
  refine Finset.card_bij (fun M _ ↦ M.image joinRightLift) ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM ⊢
    rcases hM with ⟨_, hMatch⟩
    have hsub : M.image joinRightLift ⊆ (joinHypergraph E E').erase (joinFirstEdge k k') := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨x, y, z⟩, htM, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_,
        mem_joinHypergraph_iff.mpr (Or.inr ⟨(x, y, z), hMatch.1 htM, rfl⟩)⟩
      have h1 : shiftOne (joinSize k k') x = Fin.last (max k k') := (Prod.mk.inj hEq).1
      have h2 : x = Fin.last (max k k') := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      exact shiftOne_ne_self (two_le_joinSize hpos) x (h1.trans h2.symm)
    refine ⟨hsub, hsub, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ joinRightLift_injective, hMatch.2.1]
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨t₂, ht₂, rfl⟩
      have hd := hMatch.2.2 t₁ ht₁ t₂ ht₂ (fun h ↦ hne (by rw [h]))
      exact ⟨(shiftOne_injective _).ne hd.1, hd.1, hd.2.1, hd.2.2⟩
  · intro M₁ _ M₂ _ heq
    ext t
    have hiff : joinRightLift t ∈ M₁.image joinRightLift ↔
        joinRightLift t ∈ M₂.image joinRightLift := by rw [heq]
    simpa only [Finset.mem_image, joinRightLift_injective.eq_iff, exists_eq_right] using hiff
  · intro M' hM'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM'
    rcases hM' with ⟨_, hMatch'⟩
    obtain ⟨hMatchJ, h2M'⟩ :=
      (isFourDMatching_join_mem_second_iff_erase_first hpos).mp hMatch'
    have h2shift : (joinSecondEdge k k').1 =
        shiftOne (joinSize k k') (joinSecondEdge k k').2.1 := by
      ext; simp [joinSecondEdge, shiftOne, Fin.last, joinSize]
    have hall : ∀ e ∈ M', e.1 = shiftOne (joinSize k k') e.2.1 :=
      hMatchJ.all_fst_eq_shiftOne_of_exists hpos h2M' h2shift
    let M : Finset (Fin (joinSize k k') × Fin (joinSize k k') × Fin (joinSize k k')) :=
      M'.image fun e ↦ (e.2.1, e.2.2.1, e.2.2.2)
    have hMimg : M.image joinRightLift = M' := by
      ext ⟨w, x, y, z⟩
      simp only [Finset.mem_image, M]
      constructor
      · rintro ⟨_, ⟨⟨w', x', y', z'⟩, he'M', rfl⟩, hEq⟩
        have hwx' : w' = shiftOne (joinSize k k') x' := hall _ he'M'
        simp only [joinRightLift, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        simpa [hwx'] using he'M'
      · intro heM'
        have hwx : w = shiftOne (joinSize k k') x := hall _ heM'
        exact ⟨(x, y, z), ⟨(w, x, y, z), heM', rfl⟩, by simp [joinRightLift, hwx]⟩
    have hMsub : M ⊆ padThreeD E' (joinSize k k') (right_le_joinSize k k') := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨e, heM', rfl⟩
      rcases mem_joinHypergraph_iff.mp (hMatchJ.1 heM') with ⟨t₀, _, rfl⟩ | ⟨t₀, ht₀, rfl⟩
      · exfalso
        exact shiftOne_ne_self (two_le_joinSize hpos) t₀.1 (hall _ heM').symm
      · exact ht₀
    have hMcard : M.card = joinSize k k' := by
      have hcard := congrArg Finset.card hMimg
      rw [Finset.card_image_of_injective _ joinRightLift_injective, hMatch'.2.1] at hcard
      exact hcard
    have hMdisj : ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ →
        t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2 := by
      intro t₁ ht₁ t₂ ht₂ hne
      have he₁ : joinRightLift t₁ ∈ M' := by rw [← hMimg]; exact Finset.mem_image_of_mem _ ht₁
      have he₂ : joinRightLift t₂ ∈ M' := by rw [← hMimg]; exact Finset.mem_image_of_mem _ ht₂
      have hd := hMatch'.2.2 _ he₁ _ he₂ (joinRightLift_injective.ne hne)
      exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2⟩
    refine ⟨M, ?_, hMimg⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hMsub, hMsub, hMcard, hMdisj⟩

end JoinConstruction

/-! ### Base-`r` Packing Arithmetic and Multiplicity Parameters -/

section RadixAndParameters

/-- Base-`r` packing `[v 0, v 1, ..., v 9] = ∑ i : Fin 10, v i * r ^ (i.1 + 1)` used in the
auxiliary and modified `SetPartition` instances. -/
def radixPack (r : ℕ) (v : Fin 10 → ℕ) : ℕ :=
  ∑ i : Fin 10, v i * r ^ (i.1 + 1)

/-- Unfolding lemma for `radixPack`. -/
theorem radixPack_def (r : ℕ) (v : Fin 10 → ℕ) :
    radixPack r v = ∑ i : Fin 10, v i * r ^ (i.1 + 1) :=
  rfl

/-- `radixPack` is additive in the coefficient vector. -/
@[simp]
theorem radixPack_add (r : ℕ) (v w : Fin 10 → ℕ) :
    radixPack r (fun i ↦ v i + w i) = radixPack r v + radixPack r w := by
  simp only [radixPack, Nat.add_mul, Finset.sum_add_distrib]

/-- `radixPack` of the zero vector is `0`. -/
@[simp, grind =]
theorem radixPack_zero (r : ℕ) : radixPack r (fun _ ↦ 0) = 0 := by
  simp [radixPack]

/-- `radixPack` commutes with finite sums of coefficient vectors. -/
theorem sum_radixPack {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → Fin 10 → ℕ) :
    ∑ a ∈ s, radixPack r (f a) = radixPack r (fun i ↦ ∑ a ∈ s, f a i) := by
  simp only [radixPack, Finset.sum_mul]
  exact Finset.sum_comm

/-- `radixPack` is always divisible by `r`. -/
theorem dvd_radixPack (r : ℕ) (v : Fin 10 → ℕ) : r ∣ radixPack r v := by
  rw [radixPack]
  refine Finset.dvd_sum fun i _ ↦ ?_
  rw [pow_succ]
  exact dvd_mul_of_dvd_right (dvd_mul_left r _) _

private lemma radix_sum_eq_iff :
    ∀ (n r : ℕ) (a b : Fin n → ℕ),
      (∀ i, a i < r) → (∀ i, b i < r) →
      (∑ i : Fin n, a i * r ^ i.1 = ∑ i : Fin n, b i * r ^ i.1 ↔ a = b) := by
  intro n
  induction n with
  | zero =>
    intro r a b _ _
    simp [Subsingleton.elim a b]
  | succ n ih =>
    intro r a b ha hb
    constructor
    · intro hsum
      have hsplit : ∀ f : Fin (n + 1) → ℕ,
          ∑ i : Fin (n + 1), f i * r ^ i.1 =
            f 0 + r * ∑ i : Fin n, f i.succ * r ^ i.1 := by
        intro f
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ r _
      rw [hsplit a, hsplit b] at hsum
      have h0 : a 0 = b 0 := by
        have hmod := congrArg (· % r) hsum
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
        exact hmod
      have hr : 0 < r :=
        Nat.pos_of_ne_zero (by intro hr0; subst hr0; exact Nat.not_lt_zero _ (ha 0))
      have htail_mul : r * ∑ i : Fin n, a i.succ * r ^ i.1 =
          r * ∑ i : Fin n, b i.succ * r ^ i.1 := by omega
      have htail : ∑ i : Fin n, a i.succ * r ^ i.1 = ∑ i : Fin n, b i.succ * r ^ i.1 :=
        Nat.eq_of_mul_eq_mul_left hr htail_mul
      have hsucc : (fun i : Fin n ↦ a i.succ) = (fun i : Fin n ↦ b i.succ) :=
        (ih r (fun i ↦ a i.succ) (fun i ↦ b i.succ)
          (fun i ↦ ha i.succ) (fun i ↦ hb i.succ)).mp htail
      funext i
      exact Fin.cases h0 (fun j ↦ congrFun hsucc j) i
    · rintro rfl; rfl

/-- Base-`r` coefficient uniqueness with an additive offset strictly smaller than `r`: if
`a₀, b₀ < r` and all coordinates of `v, w : Fin 10 → ℕ` are `< r`, then
`a₀ + radixPack r v = b₀ + radixPack r w` if and only if `a₀ = b₀ ∧ v = w`. -/
theorem radixPack_add_eq_iff {r a₀ b₀ : ℕ} {v w : Fin 10 → ℕ}
    (ha₀ : a₀ < r) (hb₀ : b₀ < r) (hv : ∀ i : Fin 10, v i < r) (hw : ∀ i : Fin 10, w i < r) :
    a₀ + radixPack r v = b₀ + radixPack r w ↔ a₀ = b₀ ∧ v = w := by
  let a : Fin 11 → ℕ := Fin.cons a₀ v
  let b : Fin 11 → ℕ := Fin.cons b₀ w
  have ha : ∀ i : Fin 11, a i < r := Fin.cases ha₀ hv
  have hb : ∀ i : Fin 11, b i < r := Fin.cases hb₀ hw
  have hsum_a : ∑ i : Fin 11, a i * r ^ i.1 = a₀ + radixPack r v := by
    rw [Fin.sum_univ_succ]; simp [a, radixPack]
  have hsum_b : ∑ i : Fin 11, b i * r ^ i.1 = b₀ + radixPack r w := by
    rw [Fin.sum_univ_succ]; simp [b, radixPack]
  rw [← hsum_a, ← hsum_b, radix_sum_eq_iff 11 r a b ha hb]
  constructor
  · intro hab
    refine ⟨by simpa [a, b] using congrFun hab 0, ?_⟩
    funext i
    simpa [a, b] using congrFun hab i.succ
  · rintro ⟨h0, hvw⟩
    funext i
    exact Fin.cases (by simpa [a, b] using h0) (fun j ↦ by simpa [a, b] using congrFun hvw j) i

/-- Signed base-`r` coefficient uniqueness: if `-(r : ℤ) < c < r` and all coordinates of
`v, w : Fin 10 → ℕ` are `< r`, then `c + (radixPack r v : ℤ) = (radixPack r w : ℤ)` if and only
if `c = 0 ∧ v = w`. -/
theorem radixPack_int_offset_eq_iff {r : ℕ} {c : ℤ} {v w : Fin 10 → ℕ}
    (hc_lo : -(r : ℤ) < c) (hc_hi : c < r)
    (hv : ∀ i : Fin 10, v i < r) (hw : ∀ i : Fin 10, w i < r) :
    c + (radixPack r v : ℤ) = (radixPack r w : ℤ) ↔ c = 0 ∧ v = w := by
  constructor
  · intro heq
    have hr_pos : 0 < r := by omega
    by_cases hcn : 0 ≤ c
    · lift c to ℕ using hcn
      have hc_lt : c < r := by omega
      have hnat : c + radixPack r v = 0 + radixPack r w := by omega
      obtain ⟨hc0, hvw⟩ := (radixPack_add_eq_iff hc_lt hr_pos hv hw).mp hnat
      exact ⟨by omega, hvw⟩
    · have hneg : 0 ≤ -c := by omega
      lift -c to ℕ using hneg with d hd
      have hd_lt : d < r := by omega
      have hnat : 0 + radixPack r v = d + radixPack r w := by omega
      obtain ⟨hd0, hvw⟩ := (radixPack_add_eq_iff hr_pos hd_lt hv hw).mp hnat
      exact ⟨by omega, hvw⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The coordinate extraction of a 4-tuple `e : Fin u × Fin u × Fin u × Fin u` at part
`j : Fin 4`. -/
def fourTupleCoord {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) : Fin 4 → Fin u
  | ⟨0, _⟩ => e.1
  | ⟨1, _⟩ => e.2.1
  | ⟨2, _⟩ => e.2.2.1
  | ⟨3, _⟩ => e.2.2.2

/-- First coordinate extraction for `fourTupleCoord`. -/
@[simp, grind =]
theorem fourTupleCoord_zero {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    fourTupleCoord e 0 = e.1 := rfl

/-- Second coordinate extraction for `fourTupleCoord`. -/
@[simp, grind =]
theorem fourTupleCoord_one {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    fourTupleCoord e 1 = e.2.1 := rfl

/-- Third coordinate extraction for `fourTupleCoord`. -/
@[simp, grind =]
theorem fourTupleCoord_two {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    fourTupleCoord e 2 = e.2.2.1 := rfl

/-- Fourth coordinate extraction for `fourTupleCoord`. -/
@[simp, grind =]
theorem fourTupleCoord_three {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    fourTupleCoord e 3 = e.2.2.2 := rfl

/-- The multiplicity `mult(i, j)` of vertex `(i, j) ∈ Fin u × Fin 4` in the 4-uniform hypergraph
`J ⊆ (Fin u)^4`, i.e., the number of hyperedges `e ∈ J` whose `j`-th coordinate equals `i`. -/
def vertexMult {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) (i : Fin u) (j : Fin 4) : ℕ :=
  (J.filter fun e ↦ fourTupleCoord e j = i).card

/-- Unfolding lemma for `vertexMult`. -/
theorem vertexMult_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (i : Fin u) (j : Fin 4) :
    vertexMult J i j = (J.filter fun e ↦ fourTupleCoord e j = i).card :=
  rfl

/-- If `J` covers `(Fin u)^4`, then every vertex `(i, j)` has positive multiplicity
`1 ≤ vertexMult J i j`. -/
theorem vertexMult_pos_of_coversFourD {u : ℕ}
    {J : Finset (Fin u × Fin u × Fin u × Fin u)} (hJ : CoversFourD J) (i : Fin u) (j : Fin 4) :
    0 < vertexMult J i j := by
  rw [vertexMult_def, Finset.card_pos]
  match j with
  | ⟨0, _⟩ => rcases hJ.1 i with ⟨e, heJ, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨heJ, he⟩⟩
  | ⟨1, _⟩ => rcases hJ.2.1 i with ⟨e, heJ, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨heJ, he⟩⟩
  | ⟨2, _⟩ => rcases hJ.2.2.1 i with ⟨e, heJ, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨heJ, he⟩⟩
  | ⟨3, _⟩ => rcases hJ.2.2.2 i with ⟨e, heJ, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨heJ, he⟩⟩

/-- For each part `j : Fin 4`, the vertex multiplicities `vertexMult J i j` sum over `i : Fin u`
to `J.card`. -/
theorem sum_vertexMult_eq_card {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) (j : Fin 4) :
    ∑ i : Fin u, vertexMult J i j = J.card := by
  simp only [vertexMult_def]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun e ↦ fourTupleCoord e j) (t := Finset.univ)]
  intro _ _
  exact Finset.mem_univ _

/-- The base `r = 16 * (max 4 u * (5 * m) + 1)` used in Sections 4.3–4.4 for an instance on
`(Fin u)^4` with `m = J.card` hyperedges. -/
def auxRadix (u m : ℕ) : ℕ :=
  16 * (max 4 u * (5 * m) + 1)

/-- Unfolding lemma for `auxRadix`. -/
@[simp, grind =]
theorem auxRadix_def (u m : ℕ) : auxRadix u m = 16 * (max 4 u * (5 * m) + 1) :=
  rfl

/-- `auxRadix u m` is always at least `16`. -/
theorem sixteen_le_auxRadix (u m : ℕ) : 16 ≤ auxRadix u m := by
  simp only [auxRadix]
  omega

/-- Every sum of at most `5 * m` coefficients each bounded by `max 4 u` is strictly smaller than
`auxRadix u m`. -/
theorem max_mul_five_lt_auxRadix (u m : ℕ) : max 4 u * (5 * m) < auxRadix u m := by
  simp only [auxRadix]
  omega

/-- The dummy 10th-coordinate coefficient `β : Fin 4 → ℕ`, equal to `4` for parts `0, 1, 2` and
`0` for part `3`. -/
def betaCoeff : Fin 4 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 0

/-- Value of `betaCoeff` at `0`. -/
@[simp, grind =]
theorem betaCoeff_zero : betaCoeff 0 = 4 := rfl

/-- Value of `betaCoeff` at `1`. -/
@[simp, grind =]
theorem betaCoeff_one : betaCoeff 1 = 4 := rfl

/-- Value of `betaCoeff` at `2`. -/
@[simp, grind =]
theorem betaCoeff_two : betaCoeff 2 = 4 := rfl

/-- Value of `betaCoeff` at `3`. -/
@[simp, grind =]
theorem betaCoeff_three : betaCoeff 3 = 0 := rfl

/-- The multiplicity factor
`δ = |J|! * ∏_{(i, j) ∈ Fin u × Fin 4} (mult(i, j) - 1)!`
counting bin and dummy-vertex permutations in `lem:auxplacement` and `lem:deltaPcd`. -/
def deltaFactor {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : ℕ :=
  J.card.factorial * ∏ p : Fin u × Fin 4, (vertexMult J p.1 p.2 - 1).factorial

/-- Unfolding lemma for `deltaFactor`. -/
theorem deltaFactor_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    deltaFactor J =
      J.card.factorial * ∏ p : Fin u × Fin 4, (vertexMult J p.1 p.2 - 1).factorial :=
  rfl

/-- `deltaFactor J` is always positive. -/
theorem deltaFactor_pos {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    0 < deltaFactor J := by
  rw [deltaFactor_def]
  have hprod : 0 < ∏ p : Fin u × Fin 4, (vertexMult J p.1 p.2 - 1).factorial := by
    refine Finset.induction_on Finset.univ ?_ ?_
    · simp
    · intro a s _ ih
      rw [Finset.prod_insert (by assumption)]
      exact Nat.mul_pos (Nat.factorial_pos _) ih
  exact Nat.mul_pos (Nat.factorial_pos _) hprod

/-- 10th-coordinate purity lemma (core step of `lem:auxplacement`): for four Boolean indicators
`c₀, c₁, c₂, c₃` (`true` = real vertex item of 10th coordinate `3`, `false` = dummy vertex item
of 10th coordinate `β(j)`), the sum of 10th coordinates equals `12` if and only if all four vertex
items have the same type (either all real or all dummy). -/
theorem tenth_coord_purity_iff (c₀ c₁ c₂ c₃ : Bool) :
    (if c₀ then 3 else betaCoeff 0) + (if c₁ then 3 else betaCoeff 1) +
      (if c₂ then 3 else betaCoeff 2) + (if c₃ then 3 else betaCoeff 3) = 12 ↔
      c₀ = c₁ ∧ c₁ = c₂ ∧ c₂ = c₃ := by
  cases c₀ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;> decide

end RadixAndParameters

/-! ### Concrete Non-Vacuity Verification -/

section ConcreteChecks

/-- Non-vacuity check: on concrete `k = 1`, `k' = 2` instances `E = {(0, 0, 0)}` (1 matching) and
`E' = {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}` (2 matchings), the join
`J = joinHypergraph E E'` covers `(Fin 3)^4` and satisfies
`#4DM(J \ {H'}) = 1 = #3DM(E)` and `#4DM(J \ {H}) = 2 = #3DM(E')`. -/
theorem concrete_join_check :
    let E : Finset (Fin 1 × Fin 1 × Fin 1) := {(0, 0, 0)}
    let E' : Finset (Fin 2 × Fin 2 × Fin 2) := {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}
    CoversFourD (joinHypergraph E E') ∧
    countFourDMatching ((joinHypergraph E E').erase (joinSecondEdge 1 2)) = 1 ∧
    countFourDMatching ((joinHypergraph E E').erase (joinFirstEdge 1 2)) = 2 := by
  intro E E'
  have hcov : CoversFourD (joinHypergraph E E') :=
    coversFourD_joinHypergraph E' (by decide)
  have h1 : countFourDMatching ((joinHypergraph E E').erase (joinSecondEdge 1 2)) = 1 := by
    rw [countFourDMatching_join_erase_second (Or.inl le_rfl)]
    decide
  have h2 : countFourDMatching ((joinHypergraph E E').erase (joinFirstEdge 1 2)) = 2 := by
    rw [countFourDMatching_join_erase_first (Or.inl le_rfl)]
    decide
  exact ⟨hcov, h1, h2⟩

end ConcreteChecks

end Papers.arxiv_2207_05423
