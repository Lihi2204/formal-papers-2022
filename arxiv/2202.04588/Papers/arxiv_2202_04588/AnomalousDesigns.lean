module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import Papers.arxiv_2202_04588.Defs
public import Papers.arxiv_2202_04588.DifferenceFamilies

/-!
# Anomalous `2-(q^n, q, 1)` Designs and Dimension Lifting (`arXiv:2202.04588v2`, Section 6)

Formalizes the anomalous design definitions (`IsAnomalousDesign`, `ExistsAnomalousDesign`),
Euclid's parallel-axiom non-isomorphism test (`not_affineLines_iso_of_failed_parallel`), and
the dimension-lifting theorem (`prop_anomalous_lift_ge`, `cor_existsAnomalousDesign_ge`,
Proposition 6.1) from Marco Buratti and Anamari Nakić, *"Super-regular Steiner 2-designs"*
(`arXiv:2202.04588v2`), under standard Lean axioms.

## Main declarations

- `IsAnomalousDesign`, `ExistsAnomalousDesign`,
  `existsSuperRegularSteinerDesign_of_existsAnomalousDesign`: anomalous design predicates and bridge
  to `ExistsSuperRegularSteinerDesign`.
- `not_affineLines_iso_of_failed_parallel`: Euclid parallel-axiom obstruction showing a
  `2-(q^n, q, 1)` design with two intersecting lines, a transversal, and two intersecting
  coplanar lines disjoint from one of the first two lines cannot be isomorphic to `AG(n, q)`.
- `prop_anomalous_lift_ge`, `cor_existsAnomalousDesign_ge`: lifting an anomalous `2-(q^n, q, 1)`
  design to `m ≥ n` by replacing lines in every coset `V + c`.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v2`):
  - Section 6 (`L801-L816`): anomalous definition and Proposition 6.1.

## Formalization Notes

In the proof of Proposition 6.1 (`main.tex` `L812-L815`), replacing only the `AG(m, q)` lines
inside the subspace `V` (`x_{n+1} = ... = x_m = 0`) breaks translation-regularity across cosets
`V + c` when `m > n`. `prop_anomalous_lift_ge` proves the theorem faithfully by replacing the lines
inside every coset `V + c` simultaneously.
-/

public section

namespace Papers.arxiv_2202_04588

section Section6AnomalousDefs

/-- A `2-(q^n, q, 1)` design `ℬ` on `Fin n → F` (`q = Fintype.card F`) is *anomalous*
(`IsAnomalousDesign`) if it is `(Fin n → F)`-super-regular and not isomorphic to the point-line
design `Finset.affineLines F (Fin n → F)` of `AG(n, q)` (`main.tex` L803–804). -/
def IsAnomalousDesign (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (ℬ : Finset (Finset (Fin n → F))) : Prop :=
  IsSteinerTwoDesign ℬ (Fintype.card F ^ n) (Fintype.card F) ∧
    ℬ.IsSuperRegular (Fin n → F) ∧
    ¬ ∃ e : (Fin n → F) ≃ (Fin n → F),
      by
        classical
        exact ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
          Finset.affineLines F (Fin n → F)

/-- Definitional unfolding of `IsAnomalousDesign`. -/
lemma isAnomalousDesign_def (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (ℬ : Finset (Finset (Fin n → F))) :
    IsAnomalousDesign F n ℬ =
      (IsSteinerTwoDesign ℬ (Fintype.card F ^ n) (Fintype.card F) ∧
        ℬ.IsSuperRegular (Fin n → F) ∧
        ¬ ∃ e : (Fin n → F) ≃ (Fin n → F),
          by
            classical
            exact ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
              Finset.affineLines F (Fin n → F)) := by
  rfl

/-- Characterization of `IsAnomalousDesign` using an explicit `[DecidableEq F]` instance. -/
lemma isAnomalousDesign_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {ℬ : Finset (Finset (Fin n → F))} :
    IsAnomalousDesign F n ℬ ↔
      IsSteinerTwoDesign ℬ (Fintype.card F ^ n) (Fintype.card F) ∧
        ℬ.IsSuperRegular (Fin n → F) ∧
        ¬ ∃ e : (Fin n → F) ≃ (Fin n → F),
          ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
            Finset.affineLines F (Fin n → F) := by
  rw [isAnomalousDesign_def]
  congr!

/-- Underlying Steiner `2-(q^n, q, 1)` design property of an anomalous design. -/
lemma IsAnomalousDesign.isSteinerTwoDesign {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ℬ : Finset (Finset (Fin n → F))} (h : IsAnomalousDesign F n ℬ) :
    IsSteinerTwoDesign ℬ (Fintype.card F ^ n) (Fintype.card F) :=
  h.1

/-- Underlying super-regularity property of an anomalous design. -/
lemma IsAnomalousDesign.isSuperRegular {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ℬ : Finset (Finset (Fin n → F))} (h : IsAnomalousDesign F n ℬ) :
    ℬ.IsSuperRegular (Fin n → F) :=
  h.2.1

/-- Non-isomorphism with `Finset.affineLines F (Fin n → F)` of an anomalous design. -/
lemma IsAnomalousDesign.not_iso_affineLines {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {ℬ : Finset (Finset (Fin n → F))} (h : IsAnomalousDesign F n ℬ) :
    ¬ ∃ e : (Fin n → F) ≃ (Fin n → F),
      ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
        Finset.affineLines F (Fin n → F) :=
  (isAnomalousDesign_iff.mp h).2.2

/-- Any anomalous design over `F` forces `2 < Fintype.card F`. -/
lemma IsAnomalousDesign.two_lt_card {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ℬ : Finset (Finset (Fin n → F))} (h : IsAnomalousDesign F n ℬ) :
    2 < Fintype.card F := by
  have h2 : 2 ≤ Fintype.card F := h.isSteinerTwoDesign.two_le_k
  have hns : ¬ IsSinglyEven (Fintype.card F) :=
    (prop_superRegular_necessary h.isSteinerTwoDesign h.isSuperRegular).2.2.2
  rw [isSinglyEven_iff] at hns
  omega

/-- Any anomalous design on `Fin n → F` forces `1 ≤ n`. -/
lemma IsAnomalousDesign.one_le_dim {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ℬ : Finset (Finset (Fin n → F))} (h : IsAnomalousDesign F n ℬ) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  have hle := h.isSteinerTwoDesign.le_v
  have h2 := h.isSteinerTwoDesign.two_le_k
  rw [pow_zero] at hle
  omega

/-- Existence of an anomalous `2-(q^n, q, 1)` design over a finite field of order `q`. -/
def ExistsAnomalousDesign (q n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (ℬ : Finset (Finset (Fin n → F))),
    Fintype.card F = q ∧ IsAnomalousDesign F n ℬ

/-- Definitional unfolding of `ExistsAnomalousDesign`. -/
lemma existsAnomalousDesign_def (q n : ℕ) :
    ExistsAnomalousDesign q n =
      (∃ (F : Type) (_ : Field F) (_ : Fintype F) (ℬ : Finset (Finset (Fin n → F))),
        Fintype.card F = q ∧ IsAnomalousDesign F n ℬ) := by
  rfl

/-- Characterization of `ExistsAnomalousDesign`. -/
lemma existsAnomalousDesign_iff {q n : ℕ} :
    ExistsAnomalousDesign q n ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (ℬ : Finset (Finset (Fin n → F))),
        Fintype.card F = q ∧ IsAnomalousDesign F n ℬ := by
  rfl

/-- Every anomalous `2-(q^n, q, 1)` design gives a super-regular `2-(q^n, q, 1)` Steiner design.
-/
theorem existsSuperRegularSteinerDesign_of_existsAnomalousDesign {q n : ℕ}
    (h : ExistsAnomalousDesign q n) : ExistsSuperRegularSteinerDesign (q ^ n) q := by
  rcases h with ⟨F, _, _, ℬ, hq, hℬ⟩
  refine existsSuperRegularSteinerDesign_of_group (G := Fin n → F) ?_
  rw [existsSuperRegularSteinerDesignUnder_iff, ← hq]
  exact ⟨ℬ, hℬ.isSteinerTwoDesign, hℬ.isSuperRegular⟩

/-- **Euclid's parallel axiom obstruction**: If `ℬ` contains `B₀, B₁, C, D, D'` where `B₀, B₁`
intersect at `x₀`, `C` meets `B₀` at `p₀ ≠ x₀` and `B₁` at `p₁ ≠ x₀` (`p₀ ≠ p₁`), `q ∈ B₁ ∩ D ∩ D'`,
`D ≠ D'` each contain a second point in `B₀ ∪ B₁ ∪ C`, and both `D` and `D'` are disjoint from `B₀`,
then `ℬ` is not isomorphic to `Finset.affineLines F V`. -/
theorem not_affineLines_iso_of_failed_parallel {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] {ℬ : Finset (Finset V)}
    {B₀ B₁ C D D' : Finset V} (hB₀ : B₀ ∈ ℬ) (hB₁ : B₁ ∈ ℬ) (hC : C ∈ ℬ)
    (hD : D ∈ ℬ) (hD' : D' ∈ ℬ) (hDD' : D ≠ D')
    (hDisjD : Disjoint D B₀) (hDisjD' : Disjoint D' B₀)
    {x₀ p₀ p₁ q d₂ d'₂ : V}
    (hx₀₀ : x₀ ∈ B₀) (hx₀₁ : x₀ ∈ B₁)
    (hp₀₀ : p₀ ∈ B₀) (hp₀C : p₀ ∈ C) (hp₀_ne : p₀ ≠ x₀)
    (hp₁₁ : p₁ ∈ B₁) (hp₁C : p₁ ∈ C) (hp₁_ne_x₀ : p₁ ≠ x₀) (hp₀₁ : p₀ ≠ p₁)
    (hq₁ : q ∈ B₁) (hqD : q ∈ D) (hqD' : q ∈ D')
    (hd₂ : d₂ ∈ B₀ ∨ d₂ ∈ B₁ ∨ d₂ ∈ C) (hd₂D : d₂ ∈ D) (hd₂_ne : d₂ ≠ q)
    (hd'₂ : d'₂ ∈ B₀ ∨ d'₂ ∈ B₁ ∨ d'₂ ∈ C) (hd'₂D' : d'₂ ∈ D') (hd'₂_ne : d'₂ ≠ q) :
    ¬ ∃ e : V ≃ V,
      ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding = Finset.affineLines F V := by
  rintro ⟨e, he⟩
  have he_line : ∀ {B : Finset V} {u v : V},
      B ∈ ℬ → u ∈ B → v ∈ B → u ≠ v →
        B.map e.toEmbedding = Finset.affineLineFinset F (e u) (e v - e u) := by
    intro B u v hB hu hv huv
    have hmem : B.map e.toEmbedding ∈ Finset.affineLines F V := by
      rw [← he, Finset.mem_map]
      exact ⟨B, hB, rfl⟩
    rcases Finset.mem_affineLines_iff.mp hmem with ⟨a, dir, _, hL⟩
    rw [← hL]
    exact Finset.affineLineFinset_eq_of_mem_of_mem_of_ne
      (hL ▸ Finset.mem_map_of_mem _ hu) (hL ▸ Finset.mem_map_of_mem _ hv) (e.injective.ne huv)
  set a : V := e x₀
  set v₀ : V := e p₀ - a
  set v₁ : V := e p₁ - a
  set π_dir : Submodule F V := Submodule.span F {v₀, v₁}
  have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr (e.injective.ne hp₀_ne)
  have hv₁_ne : v₁ ≠ 0 := sub_ne_zero.mpr (e.injective.ne hp₁_ne_x₀)
  have hv₀_mem : v₀ ∈ π_dir := Submodule.subset_span (Set.mem_insert v₀ _)
  have hv₁_mem : v₁ ∈ π_dir :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton v₁))
  have hB₀_eq : B₀.map e.toEmbedding = Finset.affineLineFinset F a v₀ :=
    he_line hB₀ hx₀₀ hp₀₀ hp₀_ne.symm
  have hB₁_eq : B₁.map e.toEmbedding = Finset.affineLineFinset F a v₁ :=
    he_line hB₁ hx₀₁ hp₁₁ hp₁_ne_x₀.symm
  have hC_eq : C.map e.toEmbedding = Finset.affineLineFinset F (e p₀) (e p₁ - e p₀) :=
    he_line hC hp₀C hp₁C hp₀₁
  have h_in_π : ∀ {x : V}, (x ∈ B₀ ∨ x ∈ B₁ ∨ x ∈ C) → e x - a ∈ π_dir := by
    intro x hx
    rcases hx with hx0 | hx1 | hxC
    · have hmem : e x ∈ Finset.affineLineFinset F a v₀ := hB₀_eq ▸ Finset.mem_map_of_mem _ hx0
      rcases Finset.mem_affineLineFinset_iff.mp hmem with ⟨t, ht⟩
      rw [← ht, add_sub_cancel_left]
      exact π_dir.smul_mem t hv₀_mem
    · have hmem : e x ∈ Finset.affineLineFinset F a v₁ := hB₁_eq ▸ Finset.mem_map_of_mem _ hx1
      rcases Finset.mem_affineLineFinset_iff.mp hmem with ⟨t, ht⟩
      rw [← ht, add_sub_cancel_left]
      exact π_dir.smul_mem t hv₁_mem
    · have hmem : e x ∈ Finset.affineLineFinset F (e p₀) (e p₁ - e p₀) :=
        hC_eq ▸ Finset.mem_map_of_mem _ hxC
      rcases Finset.mem_affineLineFinset_iff.mp hmem with ⟨t, ht⟩
      have hdiff : e x - a = v₀ + t • (v₁ - v₀) := by
        rw [← ht]
        dsimp only [v₀, v₁]
        abel_nf
      rw [hdiff]
      exact π_dir.add_mem hv₀_mem (π_dir.smul_mem t (π_dir.sub_mem hv₁_mem hv₀_mem))
  have hqa : e q - a ∈ π_dir := h_in_π (Or.inr (Or.inl hq₁))
  have hD_eq : D.map e.toEmbedding = Finset.affineLineFinset F (e q) (e d₂ - e q) :=
    he_line hD hqD hd₂D hd₂_ne.symm
  have hD'_eq : D'.map e.toEmbedding = Finset.affineLineFinset F (e q) (e d'₂ - e q) :=
    he_line hD' hqD' hd'₂D' hd'₂_ne.symm
  have hw_mem : e d₂ - e q ∈ π_dir := by
    have hsub : e d₂ - e q = (e d₂ - a) - (e q - a) := by abel
    rw [hsub]
    exact π_dir.sub_mem (h_in_π hd₂) hqa
  have hw'_mem : e d'₂ - e q ∈ π_dir := by
    have hsub : e d'₂ - e q = (e d'₂ - a) - (e q - a) := by abel
    rw [hsub]
    exact π_dir.sub_mem (h_in_π hd'₂) hqa
  have hparallel : ∀ {w : V} {E : Finset V},
      w ≠ 0 → w ∈ π_dir → E.map e.toEmbedding = Finset.affineLineFinset F (e q) w →
        Disjoint E B₀ → ∃ α : F, α ≠ 0 ∧ w = α • v₀ := by
    intro w E hw0 hw hE_eq hdisj
    have hmem_span : ∀ {u : V}, u ∈ π_dir → ∃ c₀ c₁ : F, u = c₀ • v₀ + c₁ • v₁ := by
      intro u hu
      have hspan : π_dir = (F ∙ v₀) ⊔ (F ∙ v₁) := by
        rw [show π_dir = Submodule.span F ({v₀} ∪ {v₁}) from rfl, Submodule.span_union]
      rw [hspan, Submodule.mem_sup] at hu
      rcases hu with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu₀ with ⟨c₀, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu₁ with ⟨c₁, rfl⟩
      exact ⟨c₀, c₁, rfl⟩
    obtain ⟨c₀, c₁, hqa_eq⟩ := hmem_span hqa
    obtain ⟨α₀, α₁, hw_eq⟩ := hmem_span hw
    by_cases hα₁ : α₁ = 0
    · refine ⟨α₀, ?_, by rw [hw_eq, hα₁, zero_smul, add_zero]⟩
      rintro rfl
      exact hw0 (by simp [hw_eq, hα₁])
    · set t : F := -c₁ * α₁⁻¹
      have hpt_eq : e q + t • w = a + (c₀ + t * α₀) • v₀ := by
        have hq_eq : e q = a + (e q - a) := (add_sub_cancel a (e q)).symm
        rw [hq_eq, hqa_eq, hw_eq]
        have h1 : c₁ + t * α₁ = 0 := by
          dsimp only [t]
          rw [mul_assoc, inv_mul_cancel₀ hα₁, mul_one, add_neg_cancel]
        calc a + (c₀ • v₀ + c₁ • v₁) + t • (α₀ • v₀ + α₁ • v₁)
            = a + (c₀ + t * α₀) • v₀ + (c₁ + t * α₁) • v₁ := by
              rw [smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
          _ = a + (c₀ + t * α₀) • v₀ := by rw [h1, zero_smul, add_zero]
      have hpt_E : e q + t • w ∈ E.map e.toEmbedding :=
        hE_eq ▸ Finset.mem_affineLineFinset_iff.mpr ⟨t, rfl⟩
      have hpt_B₀ : e q + t • w ∈ B₀.map e.toEmbedding :=
        hB₀_eq ▸ Finset.mem_affineLineFinset_iff.mpr ⟨c₀ + t * α₀, hpt_eq.symm⟩
      rcases Finset.mem_map.mp hpt_E with ⟨x₁, hx₁, hx₁_eq⟩
      rcases Finset.mem_map.mp hpt_B₀ with ⟨x₂, hx₂, hx₂_eq⟩
      have hx_eq : x₁ = x₂ := e.injective (hx₁_eq.trans hx₂_eq.symm)
      exact (Finset.disjoint_left.mp hdisj hx₁ (hx_eq ▸ hx₂)).elim
  obtain ⟨α, hα, hw_eq⟩ := hparallel (sub_ne_zero.mpr (e.injective.ne hd₂_ne)) hw_mem hD_eq hDisjD
  obtain ⟨β, hβ, hw'_eq⟩ :=
    hparallel (sub_ne_zero.mpr (e.injective.ne hd'₂_ne)) hw'_mem hD'_eq hDisjD'
  have hlines_eq : D.map e.toEmbedding = D'.map e.toEmbedding := by
    have hc : β * α⁻¹ ≠ 0 := mul_ne_zero hβ (inv_ne_zero hα)
    have hw'_mul : e d'₂ - e q = (β * α⁻¹) • (e d₂ - e q) := by
      rw [hw'_eq, hw_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hα, mul_one]
    rw [hD_eq, hD'_eq, hw'_mul, Finset.affineLineFinset_smul_right F (e q) hc]
  exact hDD' (Finset.map_injective e.toEmbedding hlines_eq)

end Section6AnomalousDefs

section Section6DimensionLift

private def splitPiAddEquiv (F : Type*) [AddCommMonoid F] (n k : ℕ) :
    (Fin n → F) × (Fin k → F) ≃+ (Fin (n + k) → F) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i ↦ v (Fin.castAdd k i), fun j ↦ v (Fin.natAdd n j))
  left_inv _ := by ext <;> simp [Fin.append_left, Fin.append_right]
  right_inv v := by
    ext i
    induction i using Fin.addCases with
    | left j => exact Fin.append_left _ _ j
    | right j => exact Fin.append_right _ _ j
  map_add' p q := by
    ext i
    induction i using Fin.addCases with
    | left j =>
      change Fin.append (p.1 + q.1) (p.2 + q.2) (Fin.castAdd k j) =
        Fin.append p.1 p.2 (Fin.castAdd k j) + Fin.append q.1 q.2 (Fin.castAdd k j)
      rw [Fin.append_left, Fin.append_left, Fin.append_left]; rfl
    | right j =>
      change Fin.append (p.1 + q.1) (p.2 + q.2) (Fin.natAdd n j) =
        Fin.append p.1 p.2 (Fin.natAdd n j) + Fin.append q.1 q.2 (Fin.natAdd n j)
      rw [Fin.append_right, Fin.append_right, Fin.append_right]; rfl

private noncomputable def liftSliceEmbed {F : Type*} [AddCommMonoid F]
    {n k : ℕ} (c : Fin k → F) : (Fin n → F) ↪ (Fin (n + k) → F) where
  toFun x := splitPiAddEquiv F n k (x, c)
  inj' _ _ h := (Prod.mk.inj ((splitPiAddEquiv F n k).injective h)).1

private lemma liftSliceEmbed_apply {F : Type*} [AddCommMonoid F]
    {n k : ℕ} (c : Fin k → F) (x : Fin n → F) :
    liftSliceEmbed c x = splitPiAddEquiv F n k (x, c) := rfl

private lemma liftSliceEmbed_tail {F : Type*} [AddCommMonoid F] {n k : ℕ}
    (c : Fin k → F) (x : Fin n → F) :
    (fun j ↦ liftSliceEmbed c x (Fin.natAdd n j)) = c := by
  ext j; exact Fin.append_right x c j

private lemma liftSliceEmbed_eq_self {F : Type*} [AddCommMonoid F] {n k : ℕ}
    (v : Fin (n + k) → F) :
    liftSliceEmbed (fun j ↦ v (Fin.natAdd n j)) (fun i ↦ v (Fin.castAdd k i)) = v :=
  (splitPiAddEquiv F n k).apply_symm_apply v

private lemma liftSliceEmbed_add_split {F : Type*} [AddCommMonoid F] {n k : ℕ}
    (c : Fin k → F) (x : Fin n → F) (g : Fin (n + k) → F) :
    liftSliceEmbed c x + g = liftSliceEmbed (c + fun j ↦ g (Fin.natAdd n j))
      (x + fun i ↦ g (Fin.castAdd k i)) := by
  ext i; induction i using Fin.addCases with
  | left j =>
    change Fin.append x c (Fin.castAdd k j) + g (Fin.castAdd k j) =
      Fin.append (x + _) (c + _) (Fin.castAdd k j)
    rw [Fin.append_left, Fin.append_left]; rfl
  | right j =>
    change Fin.append x c (Fin.natAdd n j) + g (Fin.natAdd n j) =
      Fin.append (x + _) (c + _) (Fin.natAdd n j)
    rw [Fin.append_right, Fin.append_right]; rfl

private lemma affineLines_closed_iff {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [DecidableEq V] (hF : 2 < Fintype.card F) (S : Finset V) (hS : S.Nonempty)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y →
      Finset.affineLineFinset F x (y - x) ⊆ S) :
    ∃ A : AffineSubspace F V, (A : Set V) = (S : Set V) := by
  classical
  have hα : ∃ α : F, α ≠ 0 ∧ α ≠ 1 := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset F) ⊆ ({0, 1} : Finset F) := fun x _ ↦
      Finset.mem_insert.mpr (by_cases (fun h0 : x = 0 ↦ Or.inl h0)
        fun h0 ↦ Or.inr (Finset.mem_singleton.mpr (hno x h0)))
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at hle; omega
  obtain ⟨α, hα0, hα1⟩ := hα
  have h1α : (1 - α : F) ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hline_all : ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → ∀ t : F, x + t • (y - x) ∈ S := fun x y hx hy t ↦
    by_cases (fun hxy : x = y ↦ by subst hxy; simpa using hx) fun hxy ↦
      hclosed hx hy hxy (Finset.mem_affineLineFinset_iff.mpr ⟨t, rfl⟩)
  obtain ⟨p₀, hp₀⟩ := hS
  have hsmul : ∀ {v : V}, p₀ + v ∈ S → ∀ c : F, p₀ + c • v ∈ S := fun hv c ↦ by
    simpa [add_sub_cancel_left] using hline_all hp₀ hv c
  let D : Submodule F V :=
    { carrier := {v : V | p₀ + v ∈ S}
      zero_mem' := by simpa using hp₀
      add_mem' := fun {u v} hu hv ↦ by
        have hcomb := hline_all (hsmul hu (1 - α)⁻¹) (hsmul hv α⁻¹) α
        have hsub : (p₀ + α⁻¹ • v) - (p₀ + (1 - α)⁻¹ • u) = α⁻¹ • v - (1 - α)⁻¹ • u := by abel
        have hc : (1 - α)⁻¹ - α * (1 - α)⁻¹ = 1 := by field_simp [h1α]
        have heq : (p₀ + (1 - α)⁻¹ • u) + α • ((p₀ + α⁻¹ • v) - (p₀ + (1 - α)⁻¹ • u)) =
            p₀ + (u + v) := by
          rw [hsub, smul_sub, smul_smul, mul_inv_cancel₀ hα0, one_smul, smul_smul]
          calc (p₀ + (1 - α)⁻¹ • u) + (v - (α * (1 - α)⁻¹) • u)
              = p₀ + (((1 - α)⁻¹ - α * (1 - α)⁻¹) • u + v) := by rw [sub_smul]; abel
            _ = p₀ + (u + v) := by rw [hc, one_smul]
        rwa [heq] at hcomb
      smul_mem' := fun c _ hv ↦ hsmul hv c }
  refine ⟨AffineSubspace.mk' p₀ D, ?_⟩
  ext x; change p₀ + (x - p₀) ∈ S ↔ x ∈ S; rw [add_sub_cancel]

private lemma card_affineSubspace_eq {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] (A : AffineSubspace F V) (hA : (A : Set V).Nonempty) [Fintype ↥A] :
    Fintype.card ↥A = Fintype.card F ^ Module.finrank F A.direction := by
  classical
  obtain ⟨p₀, hp₀⟩ := hA
  let _ : Finite ↥A := Finite.of_fintype ↥A
  let e : A ≃ A.direction :=
    ⟨fun x ↦ ⟨x.1 - p₀, AffineSubspace.vsub_mem_direction x.2 hp₀⟩,
     fun v ↦ ⟨v.1 +ᵥ p₀, AffineSubspace.vadd_mem_of_mem_direction v.2 hp₀⟩,
     fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  let _ : Fintype ↥A.direction := Fintype.ofEquiv ↥A e
  rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := F) (V := A.direction)]

private lemma sliceSplit_fin_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (c : Fin k → F) :
    (Finset.univ : Finset (Fin n → F)).map (liftSliceEmbed c) =
      (Finset.univ : Finset (Fin (n + k) → F)).filter
        fun v ↦ (fun j ↦ v (Fin.natAdd n j)) = c := by
  ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ liftSliceEmbed_tail c x, fun hc ↦
    ⟨fun i ↦ v (Fin.castAdd k i), by rw [← hc]; exact liftSliceEmbed_eq_self v⟩⟩

private lemma affineLines_slice_eq_or_disjoint_tail {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k : ℕ} (L : Finset (Fin (n + k) → F))
    (hL : L ∈ Finset.affineLines F (Fin (n + k) → F)) :
    (∃ c : Fin k → F, ∃ a v : Fin n → F, v ≠ 0 ∧
      L = (Finset.affineLineFinset F a v).map (liftSliceEmbed c)) ∨
    (∀ c : Fin k → F, ∀ u v : Fin n → F,
      ({liftSliceEmbed c u, liftSliceEmbed c v} : Finset _) ⊆ L → u = v) := by
  rcases Finset.mem_affineLines_iff.mp hL with ⟨a₀, w₀, hw₀, rfl⟩
  by_cases htail : (fun j : Fin k ↦ w₀ (Fin.natAdd n j)) = 0
  · left
    refine ⟨fun j ↦ a₀ (Fin.natAdd n j), fun i ↦ a₀ (Fin.castAdd k i),
      fun i ↦ w₀ (Fin.castAdd k i), fun h0 ↦ hw₀ ?_, ?_⟩
    · ext i; induction i using Fin.addCases with
      | left j => exact congrFun h0 j
      | right j => exact congrFun htail j
    · ext x; simp only [Finset.mem_affineLineFinset_iff, Finset.mem_map]
      have hpt : ∀ t : F, liftSliceEmbed (fun j ↦ a₀ (Fin.natAdd n j))
          ((fun i ↦ a₀ (Fin.castAdd k i)) + t • (fun i ↦ w₀ (Fin.castAdd k i))) =
          a₀ + t • w₀ := fun t ↦ by
        ext i; induction i using Fin.addCases with
        | left j =>
          change Fin.append _ _ (Fin.castAdd k j) = a₀ (Fin.castAdd k j) + t * w₀ (Fin.castAdd k j)
          rw [Fin.append_left]; rfl
        | right j =>
          have hj0 : w₀ (Fin.natAdd n j) = 0 := congrFun htail j
          change Fin.append _ _ (Fin.natAdd n j) = a₀ (Fin.natAdd n j) + t * w₀ (Fin.natAdd n j)
          rw [Fin.append_right, hj0, mul_zero, add_zero]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨_, ⟨t, rfl⟩, (hpt t).trans ht⟩,
        fun ⟨_, ⟨t, rfl⟩, hx⟩ ↦ ⟨t, (hpt t).symm.trans hx⟩⟩
  · right
    intro c u v hsub
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    rcases Finset.mem_affineLineFinset_iff.mp hsub.1 with ⟨tu, htu⟩
    rcases Finset.mem_affineLineFinset_iff.mp hsub.2 with ⟨tv, htv⟩
    have htu_eq : tv = tu := by_contra fun hne ↦ htail <| by
      ext j
      have hj := congrFun (by rw [← htu, ← htv, sub_smul]; abel :
        (tv - tu) • w₀ = liftSliceEmbed c v - liftSliceEmbed c u) (Fin.natAdd n j)
      change (tv - tu) * w₀ (Fin.natAdd n j) =
        Fin.append v c (Fin.natAdd n j) - Fin.append u c (Fin.natAdd n j) at hj
      rw [Fin.append_right, Fin.append_right, sub_self] at hj
      exact (mul_eq_zero.mp hj).resolve_left (sub_ne_zero.mpr hne)
    exact (liftSliceEmbed c).injective (by rw [← htu, ← htv, htu_eq])

/-- **Proposition 6.1 (`main.tex` L806–816)**: If there exists an anomalous `2-(q^n, q, 1)` design
over a finite field `F` of cardinality `q`, then for every integer `m ≥ n` there exists an
anomalous `2-(q^m, q, 1)` design over `F`.

(*Proof repair note*: `main.tex` L812–815 states to replace only the blocks contained in the
subspace `V = {x | x_{n+1} = ... = x_m = 0}`, which breaks translation-regularity across
cosets `V + c` when `m > n`. Replacing the `AG(m, q)` lines simultaneously in every coset `V + c`
produces a genuine super-regular, non-`AG(m, q)` `2-(q^m, q, 1)` design.) -/
theorem prop_anomalous_lift_ge {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ℬ₀ : Finset (Finset (Fin n → F))} (hℬ₀ : IsAnomalousDesign F n ℬ₀) :
    ∀ m : ℕ, n ≤ m → ∃ ℬ : Finset (Finset (Fin m → F)), IsAnomalousDesign F m ℬ := by
  classical
  intro m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · exact ⟨ℬ₀, hℬ₀⟩
  have hF2 : 2 < Fintype.card F := hℬ₀.two_lt_card
  have hn1 : 1 ≤ n := hℬ₀.one_le_dim
  have hst₀ := hℬ₀.isSteinerTwoDesign
  have hsup₀ := hℬ₀.isSuperRegular
  let ℬ_in : Finset (Finset (Fin (n + k) → F)) :=
    (Finset.univ : Finset (Fin k → F)).biUnion fun c ↦
      ℬ₀.map (Finset.mapEmbedding (liftSliceEmbed c)).toEmbedding
  let ℬ_out : Finset (Finset (Fin (n + k) → F)) :=
    (Finset.affineLines F (Fin (n + k) → F)).filter fun L ↦
      ¬ ∃ c : Fin k → F, L ⊆ (Finset.univ : Finset (Fin n → F)).map (liftSliceEmbed c)
  let ℬ : Finset (Finset (Fin (n + k) → F)) := ℬ_in ∪ ℬ_out
  have hmem_in : ∀ {B : Finset (Fin (n + k) → F)},
      B ∈ ℬ_in ↔ ∃ c : Fin k → F, ∃ B₀ ∈ ℬ₀, B₀.map (liftSliceEmbed c) = B := by
    intro B; simp only [ℬ_in, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]; rfl
  have hslice_mem : ∀ {c : Fin k → F} {x : Fin (n + k) → F},
      x ∈ (Finset.univ : Finset (Fin n → F)).map (liftSliceEmbed c) ↔
        (fun j ↦ x (Fin.natAdd n j)) = c := fun {c x} ↦ by
    rw [sliceSplit_fin_eq c, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  have hmem_in_slice : ∀ {B : Finset (Fin (n + k) → F)}, B ∈ ℬ_in →
      ∃ c : Fin k → F, B ⊆ (Finset.univ : Finset (Fin n → F)).map (liftSliceEmbed c) := by
    intro B hB; rcases hmem_in.mp hB with ⟨c, B₀, _, rfl⟩
    exact ⟨c, fun _ hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact Finset.mem_map_of_mem _ (Finset.mem_univ y)⟩
  have hline_in_out : ∀ {L : Finset (Fin (n + k) → F)},
      L ∈ Finset.affineLines F (Fin (n + k) → F) →
      (L ∈ ℬ_out ↔ ∀ c : Fin k → F, ∀ u v : Fin n → F,
        ({liftSliceEmbed c u, liftSliceEmbed c v} : Finset _) ⊆ L → u = v) := fun {L} hL ↦ by
    rw [Finset.mem_filter]
    refine ⟨fun ⟨_, hnot⟩ c u v huv ↦ ?_, fun hall ↦ ⟨hL, ?_⟩⟩
    · rcases affineLines_slice_eq_or_disjoint_tail L hL with ⟨c', a, w, _, rfl⟩ | hall
      · exact False.elim <| hnot ⟨c', fun _ hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
          exact Finset.mem_map_of_mem _ (Finset.mem_univ y)⟩
      · exact hall c u v huv
    · rintro ⟨c, hsub⟩; rcases Finset.mem_affineLines_iff.mp hL with ⟨a₀, w₀, hw₀, rfl⟩
      rcases Finset.mem_map.mp (hsub (Finset.mem_affineLineFinset_self F a₀ w₀)) with ⟨u, _, hu_eq⟩
      rcases Finset.mem_map.mp (hsub (Finset.add_mem_affineLineFinset F a₀ w₀)) with ⟨v, _, hv_eq⟩
      have huv_sub : ({liftSliceEmbed c u, liftSliceEmbed c v} : Finset _) ⊆
          Finset.affineLineFinset F a₀ w₀ := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu_eq ▸ Finset.mem_affineLineFinset_self F a₀ w₀
        · rw [Finset.mem_singleton.mp hz']; exact hv_eq ▸ Finset.add_mem_affineLineFinset F a₀ w₀
      exact hw₀ (add_left_cancel (a := a₀) <| by
        rw [add_zero]
        exact hu_eq.symm.trans
          (congrArg (liftSliceEmbed c) (hall c u v huv_sub) |>.trans hv_eq)).symm
  have hbibd_ag : (Finset.affineLines F (Fin (n + k) → F)).IsBIBD
      (Fintype.card (Fin (n + k) → F)) (Fintype.card F) 1 :=
    Finset.isBIBD_affineLines (by rw [Module.finrank_fin_fun]; omega)
  have hbibd : ℬ.IsBIBD (Fintype.card F ^ (n + k)) (Fintype.card F) 1 := by
    rw [Finset.isBIBD_iff]
    refine ⟨by rw [Fintype.card_fun, Fintype.card_fin], Nat.zero_lt_one,
      fun B hB ↦ ?_, fun T hT ↦ ?_⟩
    · rcases Finset.mem_union.mp hB with hB_in | hB_out
      · rcases hmem_in.mp hB_in with ⟨c, B₀, hB₀, rfl⟩
        rw [Finset.card_map]; exact hst₀.isBIBD.card_block hB₀
      · exact hbibd_ag.card_block (Finset.mem_filter.mp hB_out).1
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
      by_cases hsame : (fun j ↦ x (Fin.natAdd n j)) = (fun j ↦ y (Fin.natAdd n j))
      · set c : Fin k → F := fun j ↦ x (Fin.natAdd n j)
        set u : Fin n → F := fun i ↦ x (Fin.castAdd k i)
        set v : Fin n → F := fun i ↦ y (Fin.castAdd k i)
        have hx_eq : liftSliceEmbed c u = x := liftSliceEmbed_eq_self x
        have hy_eq : liftSliceEmbed c v = y := by
          have hy' := liftSliceEmbed_eq_self y; rwa [← hsame] at hy'
        have huv : u ≠ v :=
          fun h ↦ hxy (hx_eq.symm.trans (congrArg (liftSliceEmbed c) h |>.trans hy_eq))
        have hnone_out : ∀ B ∈ ℬ_out, ¬ ({x, y} : Finset _) ⊆ B := fun B hB hsub ↦ huv <|
          (hline_in_out (Finset.mem_filter.mp hB).1).mp hB c u v fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hsub (by rw [← hx_eq]; exact Finset.mem_insert_self _ _)
            · rw [Finset.mem_singleton.mp hz']
              exact hsub
                (by rw [← hy_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hfilt_eq : ℬ.filter ({x, y} ⊆ ·) =
            (ℬ₀.filter ({u, v} ⊆ ·)).map (Finset.mapEmbedding (liftSliceEmbed c)).toEmbedding := by
          ext B; simp only [Finset.mem_filter, Finset.mem_map]; constructor
          · rintro ⟨hB, hsub⟩
            rcases Finset.mem_union.mp hB with hBin | hBout
            · rcases hmem_in.mp hBin with ⟨c', B₀, hB₀, rfl⟩
              have hx_in : liftSliceEmbed c u ∈ B₀.map (liftSliceEmbed c') :=
                hsub (by rw [← hx_eq]; exact Finset.mem_insert_self _ _)
              rcases Finset.mem_map.mp hx_in with ⟨u', _, hu'⟩
              have hcc' : c' = c := by
                have := congrArg (fun z j ↦ z (Fin.natAdd n j)) hu'
                simpa [liftSliceEmbed_tail] using this
              subst hcc'
              refine ⟨B₀, ⟨hB₀, fun z hz ↦ ?_⟩, rfl⟩
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact (Finset.mem_map' (liftSliceEmbed c)).mp hx_in
              · rw [Finset.mem_singleton.mp hz']
                exact (Finset.mem_map' (liftSliceEmbed c)).mp
                  (hsub (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · exact (hnone_out B hBout hsub).elim
          · rintro ⟨B₀, ⟨hB₀, hsub₀⟩, rfl⟩
            refine ⟨Finset.mem_union.mpr (Or.inl (hmem_in.mpr ⟨c, B₀, hB₀, rfl⟩)), fun z hz ↦ ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_eq ▸ Finset.mem_map_of_mem _ (hsub₀ (Finset.mem_insert_self u {v}))
            · rw [Finset.mem_singleton.mp hz']
              exact hy_eq ▸ Finset.mem_map_of_mem _
                (hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
        rw [hfilt_eq, Finset.card_map]
        exact hst₀.isBIBD.card_filter_subset_eq (Finset.card_pair huv)
      · have hnone_in : ∀ B ∈ ℬ_in, ¬ ({x, y} ⊆ B) := fun B hB hsub ↦ by
          rcases hmem_in_slice hB with ⟨c, hc⟩
          exact hsame ((hslice_mem.mp (hc (hsub (Finset.mem_insert_self x {y})))).trans
            (hslice_mem.mp (hc (hsub (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self y))))).symm)
        have hfilt_eq : ℬ.filter ({x, y} ⊆ ·) =
            (Finset.affineLines F (Fin (n + k) → F)).filter ({x, y} ⊆ ·) := by
          ext L; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hL_mem, hsub⟩
            rcases Finset.mem_union.mp hL_mem with hLin | hLout
            · exact (hnone_in L hLin hsub).elim
            · exact ⟨(Finset.mem_filter.mp hLout).1, hsub⟩
          · rintro ⟨hL, hsub⟩
            refine ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hL, ?_⟩)), hsub⟩
            rintro ⟨c, hc⟩
            exact hsame ((hslice_mem.mp (hc (hsub (Finset.mem_insert_self x {y})))).trans
              (hslice_mem.mp (hc (hsub (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self y))))).symm)
        rw [hfilt_eq]; exact hbibd_ag.card_filter_subset_eq (Finset.card_pair hxy)
  have hst : IsSteinerTwoDesign ℬ (Fintype.card F ^ (n + k)) (Fintype.card F) :=
    isSteinerTwoDesign_iff.mpr ⟨by omega,
      calc Fintype.card F = Fintype.card F ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card F ^ (n + k) := Nat.pow_le_pow_right (by omega) (by omega), hbibd⟩
  have hsup : ℬ.IsSuperRegular (Fin (n + k) → F) := by
    rw [Finset.isSuperRegular_iff, Finset.isGroupRegular_iff, Finset.isZeroSumBlocks_iff]
    refine ⟨fun B hB g ↦ ?_, fun B hB ↦ ?_⟩
    · set g₁ : Fin n → F := fun i ↦ g (Fin.castAdd k i)
      set g₂ : Fin k → F := fun j ↦ g (Fin.natAdd n j)
      rcases Finset.mem_union.mp hB with hBin | hBout
      · rcases hmem_in.mp hBin with ⟨c, B₀, hB₀, rfl⟩
        refine Finset.mem_union.mpr (Or.inl (hmem_in.mpr
          ⟨c + g₂, B₀.image (· + g₁),
            Finset.isGroupRegular_iff.mp hsup₀.isGroupRegular B₀ hB₀ g₁, ?_⟩))
        ext z; simp only [Finset.mem_image, Finset.mem_map]; constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨liftSliceEmbed c b, ⟨b, hb, rfl⟩, liftSliceEmbed_add_split c b g⟩
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨b + g₁, ⟨b, hb, rfl⟩, (liftSliceEmbed_add_split c b g).symm⟩
      · have hL := (Finset.mem_filter.mp hBout).1
        have hLg :=
          Finset.isGroupRegular_iff.mp (isGroupRegular_affineLines F (Fin (n + k) → F)) B hL g
        refine Finset.mem_union.mpr (Or.inr ((hline_in_out hLg).mpr fun c u v huv ↦ ?_))
        have hsub_pre : ({liftSliceEmbed (c - g₂) (u - g₁),
            liftSliceEmbed (c - g₂) (v - g₁)} : Finset _) ⊆ B := fun z hz ↦ by
          have hz_mem : z + g ∈ B.image (· + g) := huv <| by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · have heq : liftSliceEmbed (c - g₂) (u - g₁) + g = liftSliceEmbed c u := by
                rw [liftSliceEmbed_add_split]; simp [g₁, g₂, sub_add_cancel]
              exact heq ▸ Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hz']
              have heq : liftSliceEmbed (c - g₂) (v - g₁) + g = liftSliceEmbed c v := by
                rw [liftSliceEmbed_add_split]; simp [g₁, g₂, sub_add_cancel]
              exact heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_image.mp hz_mem with ⟨w, hw, hwg⟩
          exact (add_right_cancel hwg) ▸ hw
        exact sub_left_inj.mp ((hline_in_out hL).mp hBout (c - g₂) (u - g₁) (v - g₁) hsub_pre)
    · rcases Finset.mem_union.mp hB with hBin | hBout
      · rcases hmem_in.mp hBin with ⟨c, B₀, hB₀, rfl⟩
        rw [Finset.sum_map]
        have hcomp : ∀ x : Fin n → F, liftSliceEmbed c x =
            splitPiAddEquiv F n k (x, 0) + splitPiAddEquiv F n k (0, c) := fun x ↦ by
          rw [← map_add (splitPiAddEquiv F n k)]; simp [liftSliceEmbed_apply]
        have hsum_pair : ∑ x ∈ B₀, (x, (0 : Fin k → F)) = (∑ x ∈ B₀, x, 0) :=
          Prod.ext (map_sum (AddMonoidHom.fst (Fin n → F) (Fin k → F)) _ _)
            ((map_sum (AddMonoidHom.snd (Fin n → F) (Fin k → F)) _ _).trans
              Finset.sum_const_zero)
        simp_rw [hcomp, Finset.sum_add_distrib, Finset.sum_const,
          ← map_sum (splitPiAddEquiv F n k), hsum_pair]
        rw [Finset.isZeroSumBlocks_iff.mp hsup₀.isZeroSumBlocks B₀ hB₀,
          hst₀.isBIBD.card_block hB₀, Finset.card_field_nsmul_eq_zero F,
          show ((0 : Fin n → F), (0 : Fin k → F)) = 0 from rfl, map_zero, add_zero]
      · exact Finset.isZeroSumBlocks_iff.mp (Finset.isZeroSumBlocks_affineLines hF2) B
          (Finset.mem_filter.mp hBout).1
  have hnot_iso : ¬ ∃ e : (Fin (n + k) → F) ≃ (Fin (n + k) → F),
      ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
        Finset.affineLines F (Fin (n + k) → F) := by
    rintro ⟨e, he⟩
    let V₀ : Finset (Fin (n + k) → F) := (Finset.univ : Finset (Fin n → F)).map (liftSliceEmbed 0)
    have hV₀_closed : ∀ ⦃x y : Fin (n + k) → F⦄, x ∈ V₀ → y ∈ V₀ → x ≠ y →
        ∀ B ∈ ℬ, x ∈ B → y ∈ B → B ⊆ V₀ := by
      intro x y hx hy hxy B hB hxB hyB
      rcases Finset.mem_union.mp hB with hBin | hBout
      · rcases hmem_in.mp hBin with ⟨c, B₀, _, rfl⟩
        rcases Finset.mem_map.mp hxB with ⟨u, _, rfl⟩
        have hc0 : c = 0 := (liftSliceEmbed_tail c u).symm.trans (hslice_mem.mp hx)
        subst hc0; intro z hz
        rcases Finset.mem_map.mp hz with ⟨w, _, rfl⟩
        exact Finset.mem_map_of_mem _ (Finset.mem_univ w)
      · set u : Fin n → F := fun i ↦ x (Fin.castAdd k i)
        set v : Fin n → F := fun i ↦ y (Fin.castAdd k i)
        have hx_eq : liftSliceEmbed (0 : Fin k → F) u = x := by
          have h := liftSliceEmbed_eq_self x; rwa [hslice_mem.mp hx] at h
        have hy_eq : liftSliceEmbed (0 : Fin k → F) v = y := by
          have h := liftSliceEmbed_eq_self y; rwa [hslice_mem.mp hy] at h
        have huv : u ≠ v :=
          fun h ↦ hxy (hx_eq.symm.trans (congrArg (liftSliceEmbed 0) h |>.trans hy_eq))
        have hsub : ({liftSliceEmbed 0 u, liftSliceEmbed 0 v} : Finset _) ⊆ B := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx_eq ▸ hxB
          · rw [Finset.mem_singleton.mp hz']; exact hy_eq ▸ hyB
        exact (huv ((hline_in_out (Finset.mem_filter.mp hBout).1).mp hBout 0 u v hsub)).elim
    let S : Finset (Fin (n + k) → F) := V₀.map e.toEmbedding
    have hS_ne : S.Nonempty := ⟨e (liftSliceEmbed 0 0),
      Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))⟩
    have hS_closed : ∀ ⦃x y : Fin (n + k) → F⦄, x ∈ S → y ∈ S → x ≠ y →
        Finset.affineLineFinset F x (y - x) ⊆ S := by
      intro x y hx hy hxy
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      have hxy' : x' ≠ y' := fun h ↦ hxy (congrArg e h)
      obtain ⟨B, hB⟩ := Finset.card_pos.mp (hbibd.card_filter_pair_eq hxy' ▸ Nat.zero_lt_one)
      rcases Finset.mem_filter.mp hB with ⟨hB_mem, hx'B, hy'B⟩
      have hBe_mem : B.map e.toEmbedding ∈ Finset.affineLines F (Fin (n + k) → F) := by
        rw [← he, Finset.mem_map]; exact ⟨B, hB_mem, rfl⟩
      rcases Finset.mem_affineLines_iff.mp hBe_mem with ⟨a, dir, _, hL⟩
      have hline_eq : B.map e.toEmbedding = Finset.affineLineFinset F (e x') (e y' - e x') :=
        hL.symm.trans (Finset.affineLineFinset_eq_of_mem_of_mem_of_ne
          (hL ▸ Finset.mem_map_of_mem _ hx'B) (hL ▸ Finset.mem_map_of_mem _ hy'B) hxy)
      change Finset.affineLineFinset F (e x') (e y' - e x') ⊆ S
      rw [← hline_eq]; exact Finset.map_subset_map.mpr (hV₀_closed hx' hy' hxy' B hB_mem hx'B hy'B)
    obtain ⟨A, hA_set⟩ := affineLines_closed_iff hF2 S hS_ne hS_closed
    have hA_ne : (A : Set (Fin (n + k) → F)).Nonempty := by rw [hA_set]; exact hS_ne
    let _ : Nonempty ↥A := ⟨⟨hA_ne.some, hA_ne.some_mem⟩⟩
    have hA_card : Fintype.card ↥A = Fintype.card F ^ n := by
      have hA_eqv : ↥A ≃ ↥(S : Set (Fin (n + k) → F)) :=
        ⟨fun x ↦ ⟨x.1, by rw [← hA_set]; exact x.2⟩,
         fun x ↦ ⟨x.1, by change x.1 ∈ (A : Set _); rw [hA_set]; exact x.2⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      have hsc : Fintype.card ↥(S : Set (Fin (n + k) → F)) = S.card := Fintype.card_coe S
      rw [Fintype.card_congr hA_eqv, hsc, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hfinrank : Module.finrank F A.direction = n :=
      Nat.pow_right_injective (by omega : 2 ≤ Fintype.card F)
        ((card_affineSubspace_eq A hA_ne).symm.trans hA_card)
    let lin : A.direction ≃ₗ[F] (Fin n → F) :=
      LinearEquiv.ofFinrankEq A.direction (Fin n → F) (by rw [hfinrank, Module.finrank_fin_fun])
    obtain ⟨a₀, ha₀⟩ := hA_ne
    let φFun : (Fin n → F) → (Fin n → F) := fun x ↦ lin ⟨e (liftSliceEmbed 0 x) - a₀, by
      have hxA : e (liftSliceEmbed 0 x) ∈ A := by
        change e (liftSliceEmbed 0 x) ∈ (A : Set _); rw [hA_set]
        exact Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ (Finset.mem_univ x))
      exact AffineSubspace.vsub_mem_direction hxA ha₀⟩
    let φInv : (Fin n → F) → (Fin n → F) := fun y i ↦
      (e.symm ((lin.symm y : Fin (n + k) → F) + a₀)) (Fin.castAdd k i)
    let φ : (Fin n → F) ≃ (Fin n → F) :=
      { toFun := φFun
        invFun := φInv
        left_inv := fun x ↦ by
          have hsub : ((lin.symm (φFun x) : Fin (n + k) → F) + a₀) = e (liftSliceEmbed 0 x) := by
            change (lin.symm (lin _) : Fin (n + k) → F) + a₀ = _
            rw [lin.symm_apply_apply, sub_add_cancel]
          change (fun i ↦ (e.symm ((lin.symm (φFun x) : Fin (n + k) → F) + a₀))
            (Fin.castAdd k i)) = x
          rw [hsub, Equiv.symm_apply_apply, liftSliceEmbed_apply]
          ext i; exact Fin.append_left x 0 i
        right_inv := fun y ↦ by
          have hmemS : (lin.symm y : Fin (n + k) → F) + a₀ ∈ S := by
            change (lin.symm y : Fin (n + k) → F) + a₀ ∈ (S : Set _); rw [← hA_set]
            exact AffineSubspace.vadd_mem_of_mem_direction (lin.symm y).2 ha₀
          rcases Finset.mem_map.mp hmemS with ⟨z, hzV₀, hze⟩
          rcases Finset.mem_map.mp hzV₀ with ⟨x, _, rfl⟩
          have hze' : e (liftSliceEmbed 0 x) = (lin.symm y : Fin (n + k) → F) + a₀ := hze
          have hz_eq : liftSliceEmbed 0 x = e.symm ((lin.symm y : Fin (n + k) → F) + a₀) := by
            rw [← hze', e.symm_apply_apply]
          have hx_eq : φInv y = x := by
            ext i; change (e.symm ((lin.symm y : Fin (n + k) → F) + a₀)) (Fin.castAdd k i) = x i
            rw [← hz_eq, liftSliceEmbed_apply]; exact Fin.append_left x 0 i
          change φFun (φInv y) = y; rw [hx_eq]; apply lin.symm.injective; ext i
          change (lin.symm (lin _) : Fin (n + k) → F) i = _
          rw [lin.symm_apply_apply]
          exact congrFun (by rw [hze', add_sub_cancel_right] :
            e (liftSliceEmbed 0 x) - a₀ = (lin.symm y : Fin (n + k) → F)) i }
    have hφ_def : ∀ x : Fin n → F,
        (lin.symm (φ x) : Fin (n + k) → F) = e (liftSliceEmbed 0 x) - a₀ := fun x ↦ by
      change (lin.symm (lin _) : Fin (n + k) → F) = _; rw [lin.symm_apply_apply]
    have himg_in : ∀ B₀ ∈ ℬ₀, B₀.map φ.toEmbedding ∈ Finset.affineLines F (Fin n → F) := by
      intro B₀ hB₀
      have hBe : (B₀.map (liftSliceEmbed 0)).map e.toEmbedding ∈
          Finset.affineLines F (Fin (n + k) → F) := by
        rw [← he, Finset.mem_map]
        exact ⟨B₀.map (liftSliceEmbed 0),
          Finset.mem_union.mpr (Or.inl (hmem_in.mpr ⟨0, B₀, hB₀, rfl⟩)), rfl⟩
      rcases Finset.mem_affineLines_iff.mp hBe with ⟨a, w, hw, hL⟩
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        Finset.one_lt_card.mp (by rw [hst₀.isBIBD.card_block hB₀]; omega)
      have hB_eq : (B₀.map (liftSliceEmbed 0)).map e.toEmbedding =
          Finset.affineLineFinset F (e (liftSliceEmbed 0 x))
            (e (liftSliceEmbed 0 y) - e (liftSliceEmbed 0 x)) :=
        hL.symm.trans (Finset.affineLineFinset_eq_of_mem_of_mem_of_ne
          (hL ▸ Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hx))
          (hL ▸ Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hy))
          (e.injective.ne ((liftSliceEmbed 0).injective.ne hxy)))
      have hlin_pt : ∀ t : F, (lin.symm (φ x + t • (φ y - φ x)) : Fin (n + k) → F) + a₀ =
          e (liftSliceEmbed 0 x) +
            t • (e (liftSliceEmbed 0 y) - e (liftSliceEmbed 0 x)) := fun t ↦ by
        have hlin : (lin.symm (φ x + t • (φ y - φ x)) : Fin (n + k) → F) =
            (lin.symm (φ x) : Fin (n + k) → F) +
              t • ((lin.symm (φ y) : Fin (n + k) → F) - (lin.symm (φ x) : Fin (n + k) → F)) := by
          rw [map_add, map_smul, map_sub]; rfl
        rw [hlin, hφ_def x, hφ_def y]; abel_nf
      refine Finset.mem_affineLines_iff.mpr
        ⟨φ x, φ y - φ x, sub_ne_zero.mpr (φ.injective.ne hxy.symm), ?_⟩
      ext z; rw [Finset.mem_affineLineFinset_iff, Finset.mem_map]; constructor
      · rintro ⟨t, rfl⟩
        have hz_mem : (lin.symm (φ x + t • (φ y - φ x)) : Fin (n + k) → F) + a₀ ∈
            (B₀.map (liftSliceEmbed 0)).map e.toEmbedding :=
          hB_eq ▸ Finset.mem_affineLineFinset_iff.mpr ⟨t, (hlin_pt t).symm⟩
        rcases Finset.mem_map.mp hz_mem with ⟨p, hp, hpe⟩
        rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
        refine ⟨u, hu, ?_⟩
        change φ u = φ x + t • (φ y - φ x)
        apply lin.symm.injective; ext i
        have h2 : (lin.symm (φ x + t • (φ y - φ x)) : Fin (n + k) → F) =
            e (liftSliceEmbed 0 u) - a₀ := by
          have hpe' : e (liftSliceEmbed 0 u) =
              (lin.symm (φ x + t • (φ y - φ x)) : Fin (n + k) → F) + a₀ := hpe
          rw [hpe', add_sub_cancel_right]
        exact congrFun ((hφ_def u).trans h2.symm) i
      · rintro ⟨u, hu, rfl⟩
        have hu_mem : e (liftSliceEmbed 0 u) ∈
            Finset.affineLineFinset F (e (liftSliceEmbed 0 x))
              (e (liftSliceEmbed 0 y) - e (liftSliceEmbed 0 x)) :=
          hB_eq ▸ Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hu)
        rcases Finset.mem_affineLineFinset_iff.mp hu_mem with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        change _ = φ u; apply lin.symm.injective; ext i
        have heq := (congrArg (· - a₀) ((hlin_pt t).trans ht)).symm
        rw [add_sub_cancel_right] at heq
        exact congrFun (heq.symm.trans (hφ_def u).symm) i
    have hsub_ag : ℬ₀.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding ⊆
        Finset.affineLines F (Fin n → F) := fun _ hL ↦ by
      rcases Finset.mem_map.mp hL with ⟨B₀, hB₀, rfl⟩; exact himg_in B₀ hB₀
    have hcard_ag : (Finset.affineLines F (Fin n → F)).card =
        (ℬ₀.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding).card := by
      have hbibd₀ : (ℬ₀.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding).IsBIBD
          (Fintype.card (Fin n → F)) (Fintype.card F) 1 := by
        rw [Equiv.isBIBD_map_iff, Fintype.card_fun, Fintype.card_fin]; exact hst₀.isBIBD
      have hbibd_ag₀ : (Finset.affineLines F (Fin n → F)).IsBIBD
          (Fintype.card (Fin n → F)) (Fintype.card F) 1 :=
        Finset.isBIBD_affineLines (by rw [Module.finrank_fin_fun]; exact hn1)
      exact Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (by omega))
        (hbibd_ag₀.card_mul_choose_eq.trans hbibd₀.card_mul_choose_eq.symm)
    exact hℬ₀.not_iso_affineLines ⟨φ, Finset.eq_of_subset_of_card_le hsub_ag hcard_ag.le⟩
  exact ⟨ℬ, isAnomalousDesign_iff.mpr ⟨hst, hsup, hnot_iso⟩⟩

/-- Existence version of Proposition 6.1: `ExistsAnomalousDesign q n` implies
`ExistsAnomalousDesign q m` for every `m ≥ n`. -/
theorem cor_existsAnomalousDesign_ge {q n : ℕ} (h : ExistsAnomalousDesign q n) :
    ∀ m : ℕ, n ≤ m → ExistsAnomalousDesign q m := by
  intro m hm
  classical
  rcases h with ⟨F, _, _, ℬ₀, hq, hℬ₀⟩
  obtain ⟨ℬ, hℬ⟩ := prop_anomalous_lift_ge hℬ₀ m hm
  exact ⟨F, inferInstance, inferInstance, ℬ, hq, hℬ⟩

end Section6DimensionLift

end Papers.arxiv_2202_04588
