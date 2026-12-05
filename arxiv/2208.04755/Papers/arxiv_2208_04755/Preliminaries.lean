module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingming Zhu, Jiawen Zhang,
   "Characterisations for uniform amenability", arXiv:2208.04755,
   https://arxiv.org/abs/2208.04755. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04755.Defs

import TauCeti.GroupTheory.Amenable.Reiter

/-!
# Preliminaries on Coarse Geometry, Word Metrics, Amenability, and Property A

This module establishes the preliminary geometric, group-theoretic, and analytic results from
Section 2 of Jingming Zhu and Jiawen Zhang, *"Characterisations for uniform amenability"*,
`arXiv:2208.04755` (CC0 1.0):

- **Word metrics, ball growth, and generator changes**: closed-ball cardinality upper bounds
  `(2 * L + 1) ^ ⌊R⌋₊`, bounded geometry of `Group.WithWordDist S`, and Gromov's coarse equivalence
  between word metrics associated to different finite generating sets.
- **Coarse disjoint unions**: mutual coarse equivalence between any two coarse disjoint unions of a
  sequence of finite metric spaces, and equivalence between bounded geometry of a coarse disjoint
  union of finite generated groups and uniform cardinality bounds on their generating sets.
- **Hulanicki–Reiter characterizations of amenability**: equivalence of word-metric Følner
  amenability `IsWordMetricAmenable` with the $\ell^2$ Hulanicki–Reiter condition, together with its
  finite-radius variation strengthening and the uniform family equivalence
  (`isUniformlyAmenableFamily_iff_uniformFoelner`).
- **Higson–Roe characterization of Property A**: equivalence of `HasPropertyA` with the $\ell^2$
  Higson–Roe variation condition under bounded geometry, reduction from arbitrary radius $R > 0$
  to radius $1$ on group word metrics (both single-group and uniform-family forms), and the
  implication from word-metric amenability to Property A.

## Main declarations

- `ncard_closedBall_withWordDist_le`, `hasBoundedGeometry_withWordDist`,
  `isCoarseEquivalence_withWordDist_of_finite`, `isCoarselyEquivalent_withWordDist_of_finite`.
- `IsCoarseDisjointUnion.isCoarseEquivalence_comp_symm`,
  `IsCoarseDisjointUnion.isCoarselyEquivalent`,
  `IsCoarseDisjointUnion.hasBoundedGeometry_iff_bdd_ncard`.
- `isWordMetricAmenable_iff_exists_lpUnitNonneg`,
  `exists_lpUnitNonneg_gen_iff_wordLength_le`,
  `isUniformlyAmenableFamily_iff_uniformFoelner`.
- `hasPropertyA_iff_exists_higsonRoe`,
  `exists_higsonRoe_withWordDist_iff_one_variation`,
  `hasUniformPropertyA_withWordDist_iff_one_variation`,
  `IsWordMetricAmenable.hasPropertyA`.

## Source correspondence

Corresponds to `characterisations_for_uniform_amenability_rev.tex`
(`arXiv:2208.04755`, Section 2):
- Section 2.1 (word metrics and generator change) — `ncard_closedBall_withWordDist_le`,
  `hasBoundedGeometry_withWordDist`, `isCoarseEquivalence_withWordDist_of_finite`,
  `isCoarselyEquivalent_withWordDist_of_finite`.
- Section 2.1 ( discussion) and Section 2.2 —
  `IsCoarseDisjointUnion.isCoarseEquivalence_comp_symm`,
  `IsCoarseDisjointUnion.isCoarselyEquivalent`,
  `IsCoarseDisjointUnion.hasBoundedGeometry_iff_bdd_ncard`.
-  and following remark —
  `isWordMetricAmenable_iff_exists_lpUnitNonneg`,
  `exists_lpUnitNonneg_gen_iff_wordLength_le`.
-  —
  `isUniformlyAmenableFamily_iff_uniformFoelner`.
-  — `hasPropertyA_iff_exists_higsonRoe`.
-  and following paragraph —
  `exists_higsonRoe_withWordDist_iff_one_variation`,
  `hasUniformPropertyA_withWordDist_iff_one_variation`,
  `IsWordMetricAmenable.hasPropertyA`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Pointwise symmDiff

namespace Papers.arxiv_2208_04755

open Group

/-! ### 1. Word-metric ball growth, bounded geometry, and generator-change coarse equivalence -/

section WordMetricGeometry
variable {G : Type*} [Group G]

private lemma finite_and_ncard_pow_le {U : Set G} (hU : U.Finite) {M : ℕ} (hM : U.ncard ≤ M) :
    ∀ k : ℕ, (U ^ k).Finite ∧ (U ^ k).ncard ≤ M ^ k
  | 0 => by
    rw [pow_zero, ← Set.singleton_one, pow_zero]
    exact ⟨Set.finite_singleton 1, by simp⟩
  | k + 1 => by
    obtain ⟨hfin, hcard⟩ := finite_and_ncard_pow_le hU hM k
    have himg : U ^ (k + 1) = (fun p : G × G ↦ p.1 * p.2) '' ((U ^ k) ×ˢ U) := by
      rw [pow_succ]; ext g; simp only [Set.mem_mul, Set.mem_image, Prod.exists, Set.mem_prod]
      exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩,
        fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩⟩
    have hprod_fin : ((U ^ k) ×ˢ U).Finite := hfin.prod hU
    rw [himg]
    refine ⟨hprod_fin.image _, (Set.ncard_image_le hprod_fin).trans ?_⟩
    rw [Set.ncard_prod, pow_succ]
    exact Nat.mul_le_mul hcard hM

private lemma finite_and_ncard_symmUnit_le {S : Set G} (hS : S.Finite) {L : ℕ} (hL : S.ncard ≤ L) :
    (symmUnit S).Finite ∧ (symmUnit S).ncard ≤ 2 * L + 1 := by
  rw [symmUnit_def]
  have hinv_eq : S⁻¹ = Inv.inv '' S := by
    ext g; simp only [Set.mem_inv, Set.mem_image]
    exact ⟨fun h ↦ ⟨g⁻¹, h, inv_inv g⟩, fun ⟨a, ha, h⟩ ↦ h ▸ by simpa using ha⟩
  have hSinv_fin : S⁻¹.Finite := hinv_eq ▸ hS.image Inv.inv
  have hSinv_card : S⁻¹.ncard = S.ncard := hinv_eq ▸ Set.ncard_image_of_injective S inv_injective
  refine ⟨(hS.union hSinv_fin).union (Set.finite_singleton 1), ?_⟩
  have h1 := Set.ncard_union_le (S ∪ S⁻¹) {1}
  have h2 := Set.ncard_union_le S S⁻¹
  rw [Set.ncard_singleton] at h1
  rw [hSinv_card] at h2
  omega

/-- Closed balls of radius $R \ge 0$ in `Group.WithWordDist S` over a finite generating set
$S \subseteq G$ with $\sharp S \le L$ are finite and have cardinality at most
$(2 L + 1)^{\lfloor R \rfloor_+}$. -/
theorem ncard_closedBall_withWordDist_le {S : Set G} [hgen : Fact (Subgroup.closure S = ⊤)]
    (hS : S.Finite) {L : ℕ} (hL : S.ncard ≤ L) {R : ℝ} (hR : 0 ≤ R) (x : WithWordDist S) :
    (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ (2 * L + 1) ^ ⌊R⌋₊ := by
  obtain ⟨hU_fin, hU_card⟩ := finite_and_ncard_symmUnit_le hS hL
  obtain ⟨hpow_fin, hpow_card⟩ := finite_and_ncard_pow_le hU_fin hU_card ⌊R⌋₊
  let φ : G → WithWordDist S := fun g ↦ .ofGroup (x.toGroup * g)
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    mul_left_cancel (congrArg WithWordDist.toGroup h)
  have hball : Metric.closedBall x R = φ '' (symmUnit S ^ ⌊R⌋₊) := by
    ext y
    simp only [Metric.mem_closedBall, dist_comm, dist_withWordDist, wordDist_def, Set.mem_image, φ]
    refine ⟨fun hy ↦ ⟨x.toGroup⁻¹ * y.toGroup,
      mem_symmUnit_pow_of_wordLength_le (hgen.out ▸ Subgroup.mem_top _) (Nat.le_floor hy),
      by ext; simp [mul_inv_cancel_left]⟩, ?_⟩
    rintro ⟨g, hg, rfl⟩
    simp only [inv_mul_cancel_left]
    exact (Nat.cast_le.mpr (wordLength_le_of_mem_symmUnit_pow hg)).trans (Nat.floor_le hR)
  rw [hball]
  exact ⟨hpow_fin.image φ, (Set.ncard_image_of_injective _ hφ_inj).trans_le hpow_card⟩

/-- For any finite generating set $S \subseteq G$, the word-metric space `Group.WithWordDist S`
is uniformly locally finite (`CoarseSpace.IsUniformlyLocallyFinite`, i.e., has bounded
geometry). -/
theorem hasBoundedGeometry_withWordDist {S : Set G} [Fact (Subgroup.closure S = ⊤)]
    (hS : S.Finite) :
    @CoarseSpace.IsUniformlyLocallyFinite (WithWordDist S)
      (CoarseSpace.ofPseudoMetricSpace (WithWordDist S)) := by
  rw [isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_finite_ncard_le]
  exact fun R hR ↦ ⟨(2 * S.ncard + 1) ^ ⌊R⌋₊,
    fun x ↦ ncard_closedBall_withWordDist_le hS le_rfl hR.le x⟩

/-- Changing from one finite generating set $S_1 \subseteq G$ to another finite generating set
$S_2 \subseteq G$ induces a coarse equivalence (`CoarseSpace.IsCoarseEquiv`) on
`Group.WithWordDist` via the underlying identity map on $G$. -/
theorem isCoarseEquivalence_withWordDist_of_finite {S₁ S₂ : Set G}
    [h₁ : Fact (Subgroup.closure S₁ = ⊤)] [h₂ : Fact (Subgroup.closure S₂ = ⊤)]
    (hS₁ : S₁.Finite) (hS₂ : S₂.Finite) :
    @CoarseSpace.IsCoarseEquiv _ _ (CoarseSpace.ofPseudoMetricSpace _)
      (CoarseSpace.ofPseudoMetricSpace _)
      (fun x : WithWordDist S₁ ↦ WithWordDist.ofGroup (A := S₂) x.toGroup) := by
  let f : WithWordDist S₁ → WithWordDist S₂ := fun x ↦ .ofGroup x.toGroup
  obtain ⟨K₁, hK₁, hle₁⟩ := exists_wordLength_le_mul_wordLength h₁.out hS₁ h₂.out
  obtain ⟨K₂, hK₂, hle₂⟩ := exists_wordLength_le_mul_wordLength h₂.out hS₂ h₁.out
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK₁
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr hK₂
  rw [isCoarseEquiv_ofPseudoMetricSpace_iff_rho_rNeighborhood,
    isCoarseEmbedding_ofPseudoMetricSpace_iff_rho]
  refine ⟨⟨fun t ↦ t / (K₂ : ℝ), fun t ↦ (K₁ : ℝ) * t,
    fun _ _ hab ↦ div_le_div_of_nonneg_right hab hK₂_pos.le,
    fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hK₁_pos.le,
    fun t ht ↦ ⟨div_nonneg ht hK₂_pos.le, mul_nonneg hK₁_pos.le ht⟩,
    Filter.tendsto_id.atTop_div_const hK₂_pos,
    Filter.Tendsto.const_mul_atTop hK₁_pos Filter.tendsto_id, fun x y ↦ ?_⟩, 1, zero_lt_one, ?_⟩
  · simp only [dist_withWordDist, wordDist_def]
    exact ⟨(div_le_iff₀ hK₂_pos).mpr (by rw [mul_comm]; exact_mod_cast hle₂ _),
      by exact_mod_cast hle₁ _⟩
  · have hrange : Set.range f = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun y ↦ ⟨.ofGroup y.toGroup, WithWordDist.ofGroup_toGroup y⟩
    rw [hrange]
    exact Set.eq_univ_of_univ_subset (subset_rNeighborhood 1 Set.univ)

/-- Word-metric spaces `Group.WithWordDist S₁` and `Group.WithWordDist S₂` over any two finite
generating sets $S_1, S_2 \subseteq G$ are coarsely equivalent
(`CoarseSpace.IsCoarselyEquivalent`). -/
theorem isCoarselyEquivalent_withWordDist_of_finite {S₁ S₂ : Set G}
    [Fact (Subgroup.closure S₁ = ⊤)] [Fact (Subgroup.closure S₂ = ⊤)]
    (hS₁ : S₁.Finite) (hS₂ : S₂.Finite) :
    @CoarseSpace.IsCoarselyEquivalent (WithWordDist S₁) (WithWordDist S₂)
      (CoarseSpace.ofPseudoMetricSpace (WithWordDist S₁))
      (CoarseSpace.ofPseudoMetricSpace (WithWordDist S₂)) :=
  (@CoarseSpace.isCoarselyEquivalent_iff _ _ (CoarseSpace.ofPseudoMetricSpace _)
    (CoarseSpace.ofPseudoMetricSpace _)).mpr
    ⟨_, isCoarseEquivalence_withWordDist_of_finite hS₁ hS₂⟩

end WordMetricGeometry

/-! ### 2. Coarse disjoint unions: mutual coarse equivalence and bounded geometry -/

section CoarseDisjointUnionProps

private noncomputable def prefixDistSet {X : ℕ → Type*} {Y : Type*} [MetricSpace Y]
    (e : (Σ n : ℕ, X n) ≃ Y) (N : ℕ) : Set ℝ :=
  insert 0 (Set.range fun pq : (Σ k : Fin (N + 1), X k) × (Σ k : Fin (N + 1), X k) ↦
    dist (e ⟨pq.1.1, pq.1.2⟩) (e ⟨pq.2.1, pq.2.2⟩))

private lemma finite_prefixDistSet {X : ℕ → Type*} [∀ n, Finite (X n)] {Y : Type*} [MetricSpace Y]
    (e : (Σ n : ℕ, X n) ≃ Y) (N : ℕ) : (prefixDistSet e N).Finite :=
  (Set.finite_range _).insert 0

private lemma zero_le_sSup_prefixDistSet {X : ℕ → Type*} [∀ n, Finite (X n)] {Y : Type*}
    [MetricSpace Y] (e : (Σ n : ℕ, X n) ≃ Y) (N : ℕ) : 0 ≤ sSup (prefixDistSet e N) :=
  le_csSup (finite_prefixDistSet e N).bddAbove (Set.mem_insert 0 _)

private lemma dist_le_sSup_prefixDistSet {X : ℕ → Type*} [∀ n, Finite (X n)] {Y : Type*}
    [MetricSpace Y] (e : (Σ n : ℕ, X n) ≃ Y) {N n m : ℕ} {x : X n} {y : X m}
    (hn : n ≤ N) (hm : m ≤ N) : dist (e ⟨n, x⟩) (e ⟨m, y⟩) ≤ sSup (prefixDistSet e N) :=
  le_csSup (finite_prefixDistSet e N).bddAbove (Set.mem_insert_of_mem 0
    ⟨(⟨⟨n, Nat.lt_succ_of_le hn⟩, x⟩, ⟨⟨m, Nat.lt_succ_of_le hm⟩, y⟩), rfl⟩)

/-- Any two coarse disjoint unions $Y_1$ and $Y_2$ of the same sequence $\{X_n\}_{n \in \mathbb{N}}$
of finite metric spaces are coarsely equivalent (`CoarseSpace.IsCoarseEquiv`) via the canonical
identification $e_2 \circ e_1^{-1}$. -/
theorem IsCoarseDisjointUnion.isCoarseEquivalence_comp_symm {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)] {Y₁ Y₂ : Type*} [MetricSpace Y₁] [MetricSpace Y₂]
    {e₁ : (Σ n : ℕ, X n) ≃ Y₁} {e₂ : (Σ n : ℕ, X n) ≃ Y₂}
    (he₁ : IsCoarseDisjointUnion X e₁) (he₂ : IsCoarseDisjointUnion X e₂) :
    @CoarseSpace.IsCoarseEquiv _ _ (CoarseSpace.ofPseudoMetricSpace _)
      (CoarseSpace.ofPseudoMetricSpace _) (e₂ ∘ e₁.symm) := by
  classical
  obtain ⟨h1_same, h1_ne⟩ := isCoarseDisjointUnion_iff.mp he₁
  obtain ⟨h2_same, h2_ne⟩ := isCoarseDisjointUnion_iff.mp he₂
  let K : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 + sSup (prefixDistSet e₁ k)
  have hK_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ K k := fun k ↦ by
    dsimp [K]; linarith [zero_le_sSup_prefixDistSet e₁ k]
  have hK_step : ∀ {k : ℕ} {p q : Σ n : ℕ, X n},
      K k ≤ dist (e₁ p) (e₁ q) → (k : ℝ) ≤ dist (e₂ p) (e₂ q) := by
    rintro k ⟨n, x⟩ ⟨m, y⟩ hdist
    by_cases hnm : n = m
    · subst hnm; rw [h2_same, ← h1_same]; linarith [hK_ge k]
    · have hnotboth : ¬ (n ≤ k ∧ m ≤ k) := fun ⟨hn, hm⟩ ↦ by
        dsimp [K] at hdist
        linarith [dist_le_sSup_prefixDistSet e₁ (x := x) (y := y) hn hm]
      have hsum : (k : ℝ) ≤ (n : ℝ) + (m : ℝ) := by
        have hk_or : k < n ∨ k < m := by omega
        rcases hk_or with hkn | hkm
        · linarith [show (k : ℝ) ≤ n from Nat.cast_le.mpr hkn.le, Nat.cast_nonneg (α := ℝ) m]
        · linarith [show (k : ℝ) ≤ m from Nat.cast_le.mpr hkm.le, Nat.cast_nonneg (α := ℝ) n]
      linarith [h2_ne hnm x y, Metric.diam_nonneg (s := (Set.univ : Set (X n))),
        Metric.diam_nonneg (s := (Set.univ : Set (X m)))]
  let ρ_minus : ℝ → ℝ := fun t ↦
    ((((Finset.range (⌊t⌋₊ + 1)).filter (fun k ↦ K k ≤ t)).sup id : ℕ) : ℝ)
  let ρ_plus : ℝ → ℝ := fun t ↦ max 0 t + sSup (prefixDistSet e₂ ⌊t⌋₊)
  rw [isCoarseEquiv_ofPseudoMetricSpace_iff_rho_rNeighborhood,
    isCoarseEmbedding_ofPseudoMetricSpace_iff_rho]
  refine ⟨⟨ρ_minus, ρ_plus, ?_, ?_, fun t _ ↦ ⟨Nat.cast_nonneg _,
      add_nonneg (le_max_left 0 t) (zero_le_sSup_prefixDistSet e₂ ⌊t⌋₊)⟩, ?_, ?_, ?_⟩,
    1, zero_lt_one, ?_⟩
  · intro a b hab
    refine Nat.cast_le.mpr (Finset.sup_mono fun k hk ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨lt_of_lt_of_le hk.1 (Nat.add_le_add_right (Nat.floor_mono hab) 1), hk.2.trans hab⟩
  · intro a b hab
    have hsub : prefixDistSet e₂ ⌊a⌋₊ ⊆ prefixDistSet e₂ ⌊b⌋₊ := by
      rintro _ (rfl | ⟨⟨⟨⟨k₁, hk₁⟩, x₁⟩, ⟨⟨k₂, hk₂⟩, x₂⟩⟩, rfl⟩)
      · exact Set.mem_insert 0 _
      · have hle := Nat.add_le_add_right (Nat.floor_mono hab) 1
        exact Set.mem_insert_of_mem 0
          ⟨(⟨⟨k₁, lt_of_lt_of_le hk₁ hle⟩, x₁⟩, ⟨⟨k₂, lt_of_lt_of_le hk₂ hle⟩, x₂⟩), rfl⟩
    exact add_le_add (max_le_max_left 0 hab)
      (csSup_le_csSup (finite_prefixDistSet e₂ ⌊b⌋₊).bddAbove ⟨0, Set.mem_insert 0 _⟩ hsub)
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    let N : ℕ := ⌈max 0 b⌉₊
    refine ⟨K N, fun t ht ↦ ?_⟩
    have hN_mem : N ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun k ↦ K k ≤ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor (by linarith [hK_ge N]))), ht⟩
    exact ((le_max_right 0 b).trans (Nat.le_ceil _)).trans
      (Nat.cast_le.mpr (Finset.le_sup (f := id) hN_mem))
  · refine Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id
    dsimp [ρ_plus]; linarith [le_max_right 0 t, zero_le_sSup_prefixDistSet e₂ ⌊t⌋₊]
  · intro u v
    set p := e₁.symm u; set q := e₁.symm v
    have hu : u = e₁ p := (e₁.apply_symm_apply u).symm
    have hv : v = e₁ q := (e₁.apply_symm_apply v).symm
    simp only [Function.comp_apply, hu, hv, Equiv.symm_apply_apply]
    refine ⟨?_, ?_⟩
    · set S := (Finset.range (⌊dist (e₁ p) (e₁ q)⌋₊ + 1)).filter
        (fun k ↦ K k ≤ dist (e₁ p) (e₁ q))
      rcases S.eq_empty_or_nonempty with hS | hS
      · simp [ρ_minus, S, hS, dist_nonneg]
      · obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup S hS id
        change ((S.sup id : ℕ) : ℝ) ≤ dist (e₂ p) (e₂ q)
        rw [hsup]; exact hK_step (Finset.mem_filter.mp hk).2
    · rcases p with ⟨n, x⟩; rcases q with ⟨m, y⟩
      by_cases hnm : n = m
      · subst hnm; dsimp [ρ_plus]; rw [h2_same, ← h1_same]
        linarith [le_max_right 0 (dist (e₁ ⟨n, x⟩) (e₁ ⟨n, y⟩)),
          zero_le_sSup_prefixDistSet e₂ ⌊dist (e₁ ⟨n, x⟩) (e₁ ⟨n, y⟩)⌋₊]
      · have hsep := h1_ne hnm x y
        have hd1 := Metric.diam_nonneg (s := (Set.univ : Set (X n)))
        have hd2 := Metric.diam_nonneg (s := (Set.univ : Set (X m)))
        have hn_le : (n : ℝ) ≤ dist (e₁ ⟨n, x⟩) (e₁ ⟨m, y⟩) := by
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hm_le : (m : ℝ) ≤ dist (e₁ ⟨n, x⟩) (e₁ ⟨m, y⟩) := by
          linarith [Nat.cast_nonneg (α := ℝ) n]
        dsimp [ρ_plus]
        linarith [dist_le_sSup_prefixDistSet e₂ (x := x) (y := y)
          (Nat.le_floor hn_le) (Nat.le_floor hm_le), le_max_left 0 (dist (e₁ ⟨n, x⟩) (e₁ ⟨m, y⟩))]
  · rw [(e₂.surjective.comp e₁.symm.surjective).range_eq]
    exact Set.eq_univ_of_univ_subset (subset_rNeighborhood 1 Set.univ)

/-- Any two coarse disjoint unions $Y_1$ and $Y_2$ of the same sequence $\{X_n\}_{n \in \mathbb{N}}$
of finite metric spaces are coarsely equivalent (`CoarseSpace.IsCoarselyEquivalent`). -/
theorem IsCoarseDisjointUnion.isCoarselyEquivalent {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)] {Y₁ Y₂ : Type*} [MetricSpace Y₁] [MetricSpace Y₂]
    {e₁ : (Σ n : ℕ, X n) ≃ Y₁} {e₂ : (Σ n : ℕ, X n) ≃ Y₂}
    (he₁ : IsCoarseDisjointUnion X e₁) (he₂ : IsCoarseDisjointUnion X e₂) :
    @CoarseSpace.IsCoarselyEquivalent Y₁ Y₂ (CoarseSpace.ofPseudoMetricSpace Y₁)
      (CoarseSpace.ofPseudoMetricSpace Y₂) :=
  (@CoarseSpace.isCoarselyEquivalent_iff _ _ (CoarseSpace.ofPseudoMetricSpace _)
    (CoarseSpace.ofPseudoMetricSpace _)).mpr ⟨_, he₁.isCoarseEquivalence_comp_symm he₂⟩

/-- A coarse disjoint union $Y$ of a sequence of finite groups $\{G_n\}_{n \in \mathbb{N}}$
equipped with word metrics from generating sets $\{S_n\}_{n \in \mathbb{N}}$ is uniformly locally
finite (`CoarseSpace.IsUniformlyLocallyFinite`, i.e., has bounded geometry) if and only if
$\sup_{n \in \mathbb{N}} \sharp S_n < \infty$. -/
theorem IsCoarseDisjointUnion.hasBoundedGeometry_iff_bdd_ncard {G : ℕ → Type*}
    [∀ n, Group (G n)] [∀ n, Finite (G n)] {S : ∀ n, Set (G n)}
    [∀ n, Fact (Subgroup.closure (S n) = ⊤)] {Y : Type*} [MetricSpace Y]
    {e : (Σ n : ℕ, Group.WithWordDist (S n)) ≃ Y}
    (he : IsCoarseDisjointUnion (fun n ↦ Group.WithWordDist (S n)) e) :
    @CoarseSpace.IsUniformlyLocallyFinite Y (CoarseSpace.ofPseudoMetricSpace Y) ↔
      ∃ L : ℕ, ∀ n : ℕ, (S n).ncard ≤ L := by
  obtain ⟨he_same, he_ne⟩ := isCoarseDisjointUnion_iff.mp he
  rw [isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_finite_ncard_le]
  constructor
  · intro hBG
    obtain ⟨M, hM⟩ := hBG 1 zero_lt_one
    refine ⟨M, fun n ↦ ?_⟩
    let φ : G n → Y := fun g ↦ e ⟨n, .ofGroup g⟩
    have hφ_inj : Function.Injective φ := fun _ _ h ↦
      congrArg Group.WithWordDist.toGroup (eq_of_heq (Sigma.ext_iff.mp (e.injective h)).2)
    have hsub : φ '' S n ⊆ Metric.closedBall (e ⟨n, .ofGroup 1⟩) 1 := by
      rintro _ ⟨s, hs, rfl⟩
      rw [Metric.mem_closedBall, he_same, dist_comm, Group.dist_withWordDist, Group.wordDist_def]
      simp only [inv_one, one_mul]
      exact_mod_cast Group.wordLength_le_one_of_mem hs
    obtain ⟨hfin, hcard⟩ := hM (e ⟨n, .ofGroup 1⟩)
    exact (Set.ncard_image_of_injective (S n) hφ_inj).symm.trans_le
      ((Set.ncard_le_ncard hsub hfin).trans hcard)
  · rintro ⟨L, hL⟩ R hR
    have hfin_W : ∀ n, Finite (Group.WithWordDist (S n)) := fun n ↦
      Finite.of_injective Group.WithWordDist.toGroup fun _ _ h ↦ Group.WithWordDist.ext h
    let U : Set Y := Set.range fun p : Σ m : Fin (⌊R⌋₊ + 1), Group.WithWordDist (S m) ↦
      e ⟨p.1, p.2⟩
    have hU_fin : U.Finite := Set.finite_range _
    refine ⟨(2 * L + 1) ^ ⌊R⌋₊ + U.ncard, fun y ↦ ?_⟩
    obtain ⟨⟨n, x⟩, rfl⟩ := e.surjective y
    obtain ⟨hball_fin, hball_card⟩ :=
      ncard_closedBall_withWordDist_le (Set.toFinite (S n)) (hL n) hR.le x
    let Bsame : Set Y := (fun w : Group.WithWordDist (S n) ↦ e ⟨n, w⟩) '' Metric.closedBall x R
    have hBsame_inj : Function.Injective (fun w : Group.WithWordDist (S n) ↦ e ⟨n, w⟩) :=
      fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (e.injective h)).2
    have hsub : Metric.closedBall (e ⟨n, x⟩) R ⊆ Bsame ∪ U := by
      intro z hz
      obtain ⟨⟨m, w⟩, rfl⟩ := e.surjective z
      rw [Metric.mem_closedBall] at hz
      by_cases hmn : m = n
      · subst hmn; exact Or.inl ⟨w, by rwa [Metric.mem_closedBall, ← he_same], rfl⟩
      · have hm_le : (m : ℝ) ≤ R := by
          linarith [he_ne hmn w x, Nat.cast_nonneg (α := ℝ) n,
            Metric.diam_nonneg (s := (Set.univ : Set (Group.WithWordDist (S m)))),
            Metric.diam_nonneg (s := (Set.univ : Set (Group.WithWordDist (S n))))]
        exact Or.inr ⟨⟨⟨m, Nat.lt_succ_of_le (Nat.le_floor hm_le)⟩, w⟩, rfl⟩
    have hunion_fin : (Bsame ∪ U).Finite := (hball_fin.image _).union hU_fin
    refine ⟨hunion_fin.subset hsub, (Set.ncard_le_ncard hsub hunion_fin).trans ?_⟩
    refine (Set.ncard_union_le Bsame U).trans ?_
    rw [Set.ncard_image_of_injective _ hBsame_inj]
    exact Nat.add_le_add_right hball_card _

end CoarseDisjointUnionProps

/-! ### 3. Hulanicki–Reiter and uniform Følner characterizations of amenability -/

theorem summable_and_tsum_abs_re_sq_sub_le {X : Type*}
    {u v : lp (fun _ : X ↦ ℂ) 2} (hu : u ∈ lpUnitNonneg X 2) (hv : v ∈ lpUnitNonneg X 2) :
    Summable (fun x : X ↦ |((u x).re) ^ 2 - ((v x).re) ^ 2|) ∧
      (∑' x : X, |((u x).re) ^ 2 - ((v x).re) ^ 2|) ≤ 2 * ‖u - v‖ := by
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hu_sum := hasSum_re_sq_of_mem_lpUnitNonneg hu
  have hv_sum := hasSum_re_sq_of_mem_lpUnitNonneg hv
  have hdom : ∀ x : X, |((u x).re) ^ 2 - ((v x).re) ^ 2| ≤ ((u x).re) ^ 2 + ((v x).re) ^ 2 :=
    fun x ↦ abs_le.mpr ⟨by nlinarith [sq_nonneg (u x).re, sq_nonneg (v x).re],
      by nlinarith [sq_nonneg (u x).re, sq_nonneg (v x).re]⟩
  have hsumm : Summable (fun x : X ↦ |((u x).re) ^ 2 - ((v x).re) ^ 2|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom (hu_sum.summable.add hv_sum.summable)
  refine ⟨hsumm, hsumm.tsum_le_of_sum_le fun s ↦ ?_⟩
  have hfactor : ∀ x : X, |((u x).re) ^ 2 - ((v x).re) ^ 2| =
      |(u x).re - (v x).re| * ((u x).re + (v x).re) := fun x ↦ by
    have hnn := add_nonneg (re_nonneg_of_mem_lpUnitNonneg hu x) (re_nonneg_of_mem_lpUnitNonneg hv x)
    rw [show ((u x).re) ^ 2 - ((v x).re) ^ 2 = ((u x).re - (v x).re) * ((u x).re + (v x).re)
      by ring, abs_mul, abs_of_nonneg hnn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun x ↦ |(u x).re - (v x).re|) (fun x ↦ (u x).re + (v x).re)
  simp_rw [← hfactor, sq_abs] at hcs
  have hdiff_sum : HasSum (fun x : X ↦ ((u x).re - (v x).re) ^ 2) (‖u - v‖ ^ 2) := by
    have hn := lp.hasSum_norm h2pos (u - v)
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hn
    refine hn.congr_fun fun x ↦ ?_
    have hux := apply_eq_ofReal_re_of_mem_lpUnitNonneg hu x
    have hvx := apply_eq_ofReal_re_of_mem_lpUnitNonneg hv x
    have hsub : ((u - v : lp (fun _ : X ↦ ℂ) 2) : X → ℂ) x =
        (((u x).re - (v x).re : ℝ) : ℂ) :=
      ((congrArg₂ Sub.sub hux hvx).trans (Complex.ofReal_sub _ _).symm)
    rw [← sq_abs ((u x).re - (v x).re), ← Real.norm_eq_abs, ← Complex.norm_real, ← hsub,
      Real.rpow_two]
  have h1 : ∑ x ∈ s, ((u x).re - (v x).re) ^ 2 ≤ ‖u - v‖ ^ 2 :=
    sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hdiff_sum
  have h2 : ∑ x ∈ s, ((u x).re + (v x).re) ^ 2 ≤ 4 := by
    have hpt : ∀ x ∈ s, ((u x).re + (v x).re) ^ 2 ≤ 2 * (((u x).re) ^ 2 + ((v x).re) ^ 2) :=
      fun x _ ↦ by nlinarith [sq_nonneg ((u x).re - (v x).re)]
    have hle := sum_le_hasSum s (fun x _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hu_sum.add hv_sum)
    linarith [Finset.sum_le_sum hpt, Finset.mul_sum s (fun x ↦ ((u x).re) ^ 2 + ((v x).re) ^ 2) 2]
  have hmul : (∑ x ∈ s, ((u x).re - (v x).re) ^ 2) * (∑ x ∈ s, ((u x).re + (v x).re) ^ 2) ≤
      (2 * ‖u - v‖) ^ 2 := by
    linarith [mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _),
      show ‖u - v‖ ^ 2 * 4 = (2 * ‖u - v‖) ^ 2 by ring]
  nlinarith [norm_nonneg (u - v),
    Finset.sum_nonneg fun x (_ : x ∈ s) ↦ abs_nonneg (((u x).re) ^ 2 - ((v x).re) ^ 2)]

private lemma exists_ofRealFun_mem_lpUnitNonneg {X : Type*} {S : Finset X} {φ : X → ℝ}
    (hnn : ∀ x : X, 0 ≤ φ x) (hzero : ∀ x : X, x ∉ S → φ x = 0)
    (hsum : ∑ x ∈ S, (φ x) ^ 2 = 1) :
    ∃ hφ : Memℓp φ 2, ofRealFun 2 φ hφ ∈ lpUnitNonneg X 2 := by
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hφ : Memℓp φ 2 := by
    rw [memℓp_gen_iff h2pos]
    exact summable_of_ne_finset_zero (s := S) fun x hx ↦ by simp [hzero x hx]
  refine ⟨hφ, ?_⟩
  rw [ofRealFun_mem_lpUnitNonneg_iff]
  refine ⟨?_, hnn⟩
  have hsq : ‖toLp φ hφ‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
    rw [lp.norm_rpow_eq_tsum h2pos,
      tsum_eq_sum (s := S) fun x hx ↦ by simp [hzero x hx]]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hsum
    rw [toLp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [lp.norm_nonneg' (toLp φ hφ)])

section AmenabilityAndUniformFoelner

private lemma norm_sub_rightTranslateLp_le_of_mem_symmUnit {G : Type*} [Group G] {S : Set G}
    {f : lp (fun _ : G ↦ ℂ) 2} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ δ) {u : G} (hu : u ∈ symmUnit S) :
    ‖f - rightTranslateLp 2 u f‖ ≤ δ := by
  rcases mem_symmUnit_iff.mp hu with hS | hinv | rfl
  · exact hf u hS
  · simpa only [norm_sub_rightTranslateLp_inv, inv_inv] using hf u⁻¹ hinv
  · simp [hδ]

private lemma norm_sub_rightTranslateLp_le_mul_of_mem_symmUnit_pow {G : Type*} [Group G]
    {S : Set G} {f : lp (fun _ : G ↦ ℂ) 2} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ δ) :
    ∀ {k : ℕ} {γ : G}, γ ∈ symmUnit S ^ k → ‖f - rightTranslateLp 2 γ f‖ ≤ (k : ℝ) * δ
  | 0, _, hγ => by rw [pow_zero, Set.mem_one] at hγ; subst hγ; simp
  | k + 1, _, hγ => by
    rw [pow_succ] at hγ
    rcases Set.mem_mul.mp hγ with ⟨a, ha, u, hu, rfl⟩
    calc
      ‖f - rightTranslateLp 2 (a * u) f‖
          = ‖f - rightTranslateLp 2 a (rightTranslateLp 2 u f)‖ := by rw [rightTranslateLp_mul]
      _ ≤ ‖f - rightTranslateLp 2 a f‖ +
            ‖rightTranslateLp 2 a f - rightTranslateLp 2 a (rightTranslateLp 2 u f)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖f - rightTranslateLp 2 a f‖ + ‖f - rightTranslateLp 2 u f‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      _ ≤ (k : ℝ) * δ + δ :=
        add_le_add (norm_sub_rightTranslateLp_le_mul_of_mem_symmUnit_pow hδ hf ha)
          (norm_sub_rightTranslateLp_le_of_mem_symmUnit hδ hf hu)
      _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

private lemma norm_sub_rightTranslateLp_le_mul_wordLength {G : Type*} [Group G]
    {S : Set G} [hgen : Fact (Subgroup.closure S = ⊤)] {f : lp (fun _ : G ↦ ℂ) 2} {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ δ) (γ : G) :
    ‖f - rightTranslateLp 2 γ f‖ ≤ (wordLength S γ : ℝ) * δ :=
  norm_sub_rightTranslateLp_le_mul_of_mem_symmUnit_pow hδ hf
    (mem_symmUnit_pow_wordLength hgen.out γ)

/-- For a generated group $(G, S)$, existence of finitely supported vectors in $\ell^2(G)_{1,+}$
almost right-invariant under generators $s \in S$ is equivalent to existence of finitely supported
vectors in $\ell^2(G)_{1,+}$ almost right-invariant on arbitrary word-length balls
$\{\gamma \in G : | \gamma |_S \le R\}$. -/
theorem exists_lpUnitNonneg_gen_iff_wordLength_le {G : Type*} [Group G] {S : Set G}
    [Fact (Subgroup.closure S = ⊤)] :
    (∀ ε : ℝ, 0 < ε → ∃ f : lp (fun _ : G ↦ ℂ) 2,
      f ∈ lpUnitNonneg G 2 ∧
      (∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε) ∧
      (Function.support (f : G → ℂ)).Finite) ↔
    (∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → ∃ f : lp (fun _ : G ↦ ℂ) 2,
      f ∈ lpUnitNonneg G 2 ∧
      (∀ γ : G, (wordLength S γ : ℝ) ≤ R → ‖f - rightTranslateLp 2 γ f‖ ≤ ε) ∧
      (Function.support (f : G → ℂ)).Finite) := by
  constructor
  · intro h ε hε R _
    let N : ℕ := max ⌊R⌋₊ 1
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hδ : 0 < ε / (N : ℝ) := div_pos hε hN_pos
    obtain ⟨f, hf_unit, hf_gen, hf_supp⟩ := h (ε / (N : ℝ)) hδ
    refine ⟨f, hf_unit, fun γ hγ ↦ ?_, hf_supp⟩
    have hγN : (wordLength S γ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_floor hγ).trans (le_max_left ⌊R⌋₊ 1)
    exact (norm_sub_rightTranslateLp_le_mul_wordLength hδ.le hf_gen γ).trans
      ((mul_le_mul_of_nonneg_right hγN hδ.le).trans_eq (mul_div_cancel₀ ε hN_pos.ne'))
  · intro h ε hε
    obtain ⟨f, hf_unit, hf_ball, hf_supp⟩ := h ε hε 1 zero_lt_one
    exact ⟨f, hf_unit,
      fun s hs ↦ hf_ball s (by exact_mod_cast wordLength_le_one_of_mem hs), hf_supp⟩

private lemma invReSq_props {G : Type*} [Group G] {f : lp (fun _ : G ↦ ℂ) 2}
    (hf : f ∈ lpUnitNonneg G 2) :
    let p : G → ℝ := fun x ↦ ((f x⁻¹).re) ^ 2
    0 ≤ p ∧ Function.support p ⊆ Inv.inv '' Function.support (f : G → ℂ) ∧
      (∑' x : G, p x) = 1 ∧
      ∀ g : G, (∑' x : G, |p (g⁻¹ * x) - p x|) ≤ 2 * ‖f - rightTranslateLp 2 g f‖ := by
  refine ⟨fun _ ↦ sq_nonneg _, fun x hx ↦ ?_, ?_, fun g ↦ ?_⟩
  · refine ⟨x⁻¹, ?_, inv_inv x⟩
    rw [Function.mem_support] at hx ⊢
    exact fun h0 ↦ hx (by rw [h0]; simp)
  · exact ((Equiv.inv G).tsum_eq (fun y : G ↦ ((f y).re) ^ 2)).trans
      (tsum_re_sq_of_mem_lpUnitNonneg hf)
  · have hfg_unit : rightTranslateLp 2 g f ∈ lpUnitNonneg G 2 :=
      (mem_lpUnitNonneg_rightTranslateLp_iff g).mpr hf
    have hmazur := (summable_and_tsum_abs_re_sq_sub_le hfg_unit hf).2
    have hreindex : (∑' x : G, |((f (g⁻¹ * x)⁻¹).re) ^ 2 - ((f x⁻¹).re) ^ 2|) =
        ∑' y : G, |(((rightTranslateLp 2 g f) y).re) ^ 2 - ((f y).re) ^ 2| := by
      rw [← (Equiv.inv G).tsum_eq]
      refine tsum_congr fun x ↦ ?_
      rw [Equiv.inv_apply, mul_inv_rev, inv_inv, inv_inv, ← rightTranslateLp_apply 2 g f x]
    rw [hreindex, norm_sub_rev]
    exact hmazur

private lemma rBoundary_image_inv_finite_and_ncard_le_sum {G : Type*} [Group G] [DecidableEq G]
    {S : Set G} [hgen : Fact (Subgroup.closure S = ⊤)] (hS : S.Finite)
    {R : ℝ} (hR : 0 ≤ R) (E : Finset G) :
    let F : Set (WithWordDist S) := (fun g : G ↦ WithWordDist.ofGroup g⁻¹) '' (E : Set G)
    let B : Finset G := (finite_setOf_wordLength_le hgen.out hS ⌊R⌋₊).toFinset
    (rBoundary R F).Finite ∧
      ((rBoundary R F).ncard : ℝ) ≤ ∑ g ∈ B, (((g • E) ∆ E).card : ℝ) := by
  intro F B
  let invMap : G → WithWordDist S := fun g ↦ .ofGroup g⁻¹
  have hinv_inj : Function.Injective invMap := fun _ _ h ↦
    inv_injective (congrArg WithWordDist.toGroup h)
  have hF_fin : F.Finite := E.finite_toSet.image invMap
  let U : Finset G := B.biUnion fun g ↦ (g • E) ∆ E
  have hsub : rBoundary R F ⊆ invMap '' (U : Set G) := by
    intro x hx
    rw [mem_rBoundary_iff_exists_dist_le_of_finite hF_fin hR] at hx
    rcases hx with ⟨hxF, _, ⟨v, hvE, rfl⟩, hdist⟩
    let u : G := x.toGroup⁻¹
    have hxu : invMap u = x := by ext; simp [invMap, u]
    have huE : u ∉ E := fun hu ↦ hxF ⟨u, hu, hxu⟩
    have hlen : wordLength S (u * v⁻¹) ≤ ⌊R⌋₊ := by
      rw [← hxu, dist_withWordDist, wordDist_def] at hdist
      simp only [invMap, inv_inv] at hdist
      exact Nat.le_floor hdist
    have hgB : u * v⁻¹ ∈ B :=
      (finite_setOf_wordLength_le hgen.out hS ⌊R⌋₊).mem_toFinset.mpr hlen
    have hu_smul : u ∈ (u * v⁻¹) • E :=
      Finset.mem_smul_finset.mpr ⟨v, Finset.mem_coe.mp hvE, by simp [smul_eq_mul]⟩
    refine ⟨u, ?_, hxu⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨u * v⁻¹, hgB, Finset.mem_symmDiff.mpr (Or.inl ⟨hu_smul, huE⟩)⟩
  have himg_fin : (invMap '' (U : Set G)).Finite := U.finite_toSet.image invMap
  refine ⟨himg_fin.subset hsub, ?_⟩
  have hcard_nat : (rBoundary R F).ncard ≤ ∑ g ∈ B, ((g • E) ∆ E).card :=
    (Set.ncard_le_ncard hsub himg_fin).trans
      ((Set.ncard_image_of_injective _ hinv_inj).trans_le
        ((Set.ncard_coe_finset U).trans_le Finset.card_biUnion_le))
  exact_mod_cast hcard_nat

private lemma exists_indicator_lpUnitNonneg_of_rBoundary_one {G : Type*} [Group G]
    {S : Set G} [Fact (Subgroup.closure S = ⊤)] {F : Set (WithWordDist S)}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) (hB_fin : (rBoundary 1 F).Finite) :
    ∃ f : lp (fun _ : G ↦ ℂ) 2,
      f ∈ lpUnitNonneg G 2 ∧
      Function.support (f : G → ℂ) = WithWordDist.toGroup '' F ∧
      ∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ^ 2 ≤
        2 * (((rBoundary 1 F).ncard : ℝ) / (F.ncard : ℝ)) := by
  classical
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  let A : Set G := WithWordDist.toGroup '' F
  have hto_inj : Function.Injective (WithWordDist.toGroup : WithWordDist S → G) :=
    fun _ _ h ↦ WithWordDist.ext h
  have hA_fin : A.Finite := hF_fin.image _
  have hA_card : A.ncard = F.ncard := Set.ncard_image_of_injective F hto_inj
  have hF_pos : (0 : ℝ) < (F.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hF_fin).mpr hF_ne)
  let c : ℝ := (√(F.ncard : ℝ))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hF_pos)
  have hc_sq : c ^ 2 = (F.ncard : ℝ)⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hF_pos.le]
  let φ : G → ℝ := A.indicator (fun _ ↦ c)
  have hφ_zero : ∀ γ : G, γ ∉ hA_fin.toFinset → φ γ = 0 := fun γ hγ ↦ by
    have hnotA : γ ∉ A := fun h ↦ hγ (hA_fin.mem_toFinset.mpr h)
    simp [φ, hnotA]
  have hφ_sum : ∑ γ ∈ hA_fin.toFinset, (φ γ) ^ 2 = 1 := by
    have hterm : ∀ γ ∈ hA_fin.toFinset, (φ γ) ^ 2 = (F.ncard : ℝ)⁻¹ := fun γ hγ ↦ by
      have hγA : γ ∈ A := hA_fin.mem_toFinset.mp hγ
      simp [φ, hγA, hc_sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_coe_finset, hA_fin.coe_toFinset, hA_card, mul_inv_cancel₀ hF_pos.ne']
  have hφ_supp : Function.support φ = A := by
    ext γ; by_cases hγ : γ ∈ A <;> simp [φ, hγ, hc_pos.ne']
  have hpt_le : ∀ (s : G), ∀ γ ∈ hA_fin.toFinset.filter (fun γ ↦ γ * s ∉ A) ∪
      (hA_fin.toFinset.image (· * s⁻¹)).filter (fun γ ↦ γ ∉ A),
      (φ γ - φ (γ * s)) ^ 2 ≤ (F.ncard : ℝ)⁻¹ := fun s γ _ ↦ by
    have hinv_nn : 0 ≤ (F.ncard : ℝ)⁻¹ := inv_nonneg.mpr hF_pos.le
    by_cases h1 : γ ∈ A <;> by_cases h2 : γ * s ∈ A <;> simp [φ, h1, h2, hc_sq, hinv_nn]
  obtain ⟨hφ_mem, hf_unit⟩ := exists_ofRealFun_mem_lpUnitNonneg
    (fun γ ↦ Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) γ) hφ_zero hφ_sum
  refine ⟨ofRealFun 2 φ hφ_mem, hf_unit,
    (support_ofRealFun 2 φ hφ_mem).trans hφ_supp, fun s hs ↦ ?_⟩
  let D₁ : Finset G := hA_fin.toFinset.filter (fun γ ↦ γ * s ∉ A)
  let D₂ : Finset G := (hA_fin.toFinset.image (· * s⁻¹)).filter (fun γ ↦ γ ∉ A)
  have hD₁_card : D₁.card ≤ (rBoundary 1 F).ncard := by
    let ψ₁ : G → WithWordDist S := fun γ ↦ .ofGroup (γ * s)
    have hψ₁_inj : Function.Injective ψ₁ := fun _ _ h ↦
      mul_right_cancel (congrArg WithWordDist.toGroup h)
    have hsub₁ : ψ₁ '' (D₁ : Set G) ⊆ rBoundary 1 F := by
      rintro _ ⟨γ, hγ, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, hA_fin.mem_toFinset] at hγ
      rcases hγ with ⟨⟨a, haF, ha_eq⟩, hnotA⟩
      rw [mem_rBoundary_iff_exists_dist_le_of_finite hF_fin zero_le_one]
      refine ⟨fun hm ↦ hnotA ⟨_, hm, rfl⟩, a, haF, ?_⟩
      rw [dist_comm, dist_withWordDist, wordDist_def]
      have hmul : a.toGroup⁻¹ * (ψ₁ γ).toGroup = s := by simp [ψ₁, ha_eq]
      rw [hmul]
      exact_mod_cast wordLength_le_one_of_mem hs
    exact (Set.ncard_coe_finset D₁).symm.trans_le
      ((Set.ncard_image_of_injective _ hψ₁_inj).symm.trans_le (Set.ncard_le_ncard hsub₁ hB_fin))
  have hD₂_card : D₂.card ≤ (rBoundary 1 F).ncard := by
    let ψ₂ : G → WithWordDist S := WithWordDist.ofGroup
    have hψ₂_inj : Function.Injective ψ₂ := fun _ _ h ↦ congrArg WithWordDist.toGroup h
    have hsub₂ : ψ₂ '' (D₂ : Set G) ⊆ rBoundary 1 F := by
      rintro _ ⟨γ, hγ, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hγ
      rcases hγ with ⟨⟨b, hb, rfl⟩, hnotA⟩
      rcases hA_fin.mem_toFinset.mp hb with ⟨a, haF, ha_eq⟩
      rw [mem_rBoundary_iff_exists_dist_le_of_finite hF_fin zero_le_one]
      refine ⟨fun hm ↦ hnotA ⟨_, hm, rfl⟩, a, haF, ?_⟩
      rw [dist_comm, dist_withWordDist, wordDist_def]
      have hmul : a.toGroup⁻¹ * (b * s⁻¹) = s⁻¹ := by simp [ha_eq]
      rw [hmul, wordLength_inv]
      exact_mod_cast wordLength_le_one_of_mem hs
    exact (Set.ncard_coe_finset D₂).symm.trans_le
      ((Set.ncard_image_of_injective _ hψ₂_inj).symm.trans_le (Set.ncard_le_ncard hsub₂ hB_fin))
  have hnorm_sq : ‖ofRealFun 2 φ hφ_mem - rightTranslateLp 2 s (ofRealFun 2 φ hφ_mem)‖ ^ 2 =
      ∑ γ ∈ D₁ ∪ D₂, (φ γ - φ (γ * s)) ^ 2 := by
    have hrpow := lp.norm_rpow_eq_tsum h2pos
      (ofRealFun 2 φ hφ_mem - rightTranslateLp 2 s (ofRealFun 2 φ hφ_mem))
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
    rw [hrpow]
    have hterm_eq : ∀ γ : G,
        ‖(ofRealFun 2 φ hφ_mem - rightTranslateLp 2 s (ofRealFun 2 φ hφ_mem)) γ‖ ^
            (2 : ℝ≥0∞).toReal = (φ γ - φ (γ * s)) ^ 2 := fun γ ↦ by
      change ‖(ofRealFun 2 φ hφ_mem : G → ℂ) γ -
          (rightTranslateLp 2 s (ofRealFun 2 φ hφ_mem) : G → ℂ) γ‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [ofRealFun_apply, rightTranslateLp_apply, ofRealFun_apply, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    refine (tsum_congr hterm_eq).trans (tsum_eq_sum fun γ hγ ↦ ?_)
    rw [Finset.mem_union, not_or] at hγ
    by_cases h1 : γ ∈ A <;> by_cases h2 : γ * s ∈ A
    · dsimp only [φ]; rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, sub_self, sq, mul_zero]
    · exact absurd (Finset.mem_filter.mpr ⟨hA_fin.mem_toFinset.mpr h1, h2⟩) hγ.1
    · have himg : γ ∈ hA_fin.toFinset.image (· * s⁻¹) :=
        Finset.mem_image.mpr ⟨γ * s, hA_fin.mem_toFinset.mpr h2, mul_inv_cancel_right γ s⟩
      exact absurd (Finset.mem_filter.mpr ⟨himg, h1⟩) hγ.2
    · dsimp only [φ]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self, sq, mul_zero]
  rw [hnorm_sq]
  have hcard_u : ((D₁ ∪ D₂).card : ℝ) ≤ 2 * ((rBoundary 1 F).ncard : ℝ) := by
    have := Finset.card_union_le D₁ D₂
    exact_mod_cast (by omega : (D₁ ∪ D₂).card ≤ 2 * (rBoundary 1 F).ncard)
  calc
    ∑ γ ∈ D₁ ∪ D₂, (φ γ - φ (γ * s)) ^ 2
        ≤ ∑ _ ∈ D₁ ∪ D₂, (F.ncard : ℝ)⁻¹ := Finset.sum_le_sum (hpt_le s)
    _ = ((D₁ ∪ D₂).card : ℝ) * (F.ncard : ℝ)⁻¹ := by simp [nsmul_eq_mul]
    _ ≤ (2 * ((rBoundary 1 F).ncard : ℝ)) * (F.ncard : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hcard_u (inv_nonneg.mpr hF_pos.le)
    _ = 2 * (((rBoundary 1 F).ncard : ℝ) / (F.ncard : ℝ)) := by ring

private lemma isWordMetricAmenable_of_hasFoelnerSets {G : Type*} [Group G] {S : Set G}
    [hgen : Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) (hFoel : TauCeti.HasFoelnerSets G) :
    IsWordMetricAmenable S := by
  classical
  rw [isWordMetricAmenable_iff]
  rw [TauCeti.hasFoelnerSets_iff] at hFoel
  intro R hR ε hε
  let B : Finset G := (finite_setOf_wordLength_le hgen.out hS ⌊R⌋₊).toFinset
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, by simp [B]⟩)
  obtain ⟨E, hE_ne, hEB⟩ := hFoel B (ε / (B.card : ℝ)) (div_pos hε hB_pos)
  let invMap : G → WithWordDist S := fun g ↦ .ofGroup g⁻¹
  have hinv_inj : Function.Injective invMap := fun _ _ h ↦
    inv_injective (congrArg WithWordDist.toGroup h)
  let F : Set (WithWordDist S) := invMap '' (E : Set G)
  have hF_card : F.ncard = E.card :=
    (Set.ncard_image_of_injective _ hinv_inj).trans (Set.ncard_coe_finset E)
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
  obtain ⟨hB_fin, hB_le⟩ := rBoundary_image_inv_finite_and_ncard_le_sum hS hR.le E
  refine ⟨F, E.finite_toSet.image invMap, (Finset.coe_nonempty.mpr hE_ne).image invMap,
    hB_fin, ?_⟩
  rw [hF_card, div_le_iff₀ hE_pos]
  refine hB_le.trans ((Finset.sum_le_sum fun g hg ↦ (hEB g hg).le).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ ε hB_pos.ne']

/-- Hulanicki–Reiter characterization of amenability for a finitely generated group $(G, S)$:
word-metric amenability `IsWordMetricAmenable S` holds if and only if for every
$\varepsilon > 0$ there exists a finitely supported unit nonnegative vector
$f \in \ell^2(G)_{1,+}$ with $\|f - s \cdot f\|_2 \le \varepsilon$ for all $s \in S$. -/
theorem isWordMetricAmenable_iff_exists_lpUnitNonneg {G : Type*} [Group G] {S : Set G}
    [Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) :
    IsWordMetricAmenable S ↔
      ∀ ε : ℝ, 0 < ε → ∃ f : lp (fun _ : G ↦ ℂ) 2,
        f ∈ lpUnitNonneg G 2 ∧
        (∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε) ∧
        (Function.support (f : G → ℂ)).Finite := by
  constructor
  · intro hAmen ε hε
    rw [isWordMetricAmenable_iff] at hAmen
    obtain ⟨F, hF_fin, hF_ne, hB_fin, hratio⟩ := hAmen 1 zero_lt_one (ε ^ 2 / 2) (by positivity)
    obtain ⟨f, hf_unit, hf_supp, hf_var⟩ :=
      exists_indicator_lpUnitNonneg_of_rBoundary_one hF_fin hF_ne hB_fin
    refine ⟨f, hf_unit, fun s hs ↦ ?_, hf_supp ▸ hF_fin.image _⟩
    have hsq : ‖f - rightTranslateLp 2 s f‖ ^ 2 ≤ ε ^ 2 := (hf_var s hs).trans (by linarith)
    nlinarith [norm_nonneg (f - rightTranslateLp 2 s f)]
  · intro hHR
    classical
    refine isWordMetricAmenable_of_hasFoelnerSets hS ?_
    refine TauCeti.hasFoelnerSets_of_forall_exists_sum_tsum_abs_sub_lt fun K ε hε ↦ ?_
    let L_max : ℕ := K.sup (wordLength S)
    let R : ℝ := max (L_max : ℝ) 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := ε / (4 * ((K.card : ℝ) + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨f, hf_unit, hf_ball, hf_supp⟩ :=
      exists_lpUnitNonneg_gen_iff_wordLength_le.mp hHR δ hδ_pos R hR_pos
    obtain ⟨hp_nn, hp_sub, hp_tsum, hp_var⟩ := invReSq_props hf_unit
    refine ⟨fun x ↦ ((f x⁻¹).re) ^ 2, hp_nn, (hf_supp.image Inv.inv).subset hp_sub, hp_tsum, ?_⟩
    have hterm_le : ∀ g ∈ K,
        (∑' x : G, |((f (g⁻¹ * x)⁻¹).re) ^ 2 - ((f x⁻¹).re) ^ 2|) ≤ 2 * δ := fun g hg ↦ by
      have hk : wordLength S g ≤ L_max := Finset.le_sup (f := wordLength S) hg
      have hglen : (wordLength S g : ℝ) ≤ R := (Nat.cast_le.mpr hk).trans (le_max_left _ 1)
      exact (hp_var g).trans (mul_le_mul_of_nonneg_left (hf_ball g hglen) (by positivity))
    refine (Finset.sum_le_sum hterm_le).trans_lt ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    dsimp [δ]
    have hden : (0 : ℝ) < 4 * ((K.card : ℝ) + 1) := by positivity
    rw [show (K.card : ℝ) * (2 * (ε / (4 * ((K.card : ℝ) + 1)))) =
      (2 * (K.card : ℝ) * ε) / (4 * ((K.card : ℝ) + 1)) by ring, div_lt_iff₀ hden]
    nlinarith [Nat.cast_nonneg (α := ℝ) K.card]

/-- Uniform Hulanicki–Reiter and Følner equivalence for an indexed family of finitely generated
groups $\{(G_i, S_i)\}_{i \in I}$ with uniformly bounded generator cardinalities
$\sup_{i \in I} \sharp S_i < \infty$: `IsUniformlyAmenableFamily S` holds if and only if for
every $R > 0$ and $\varepsilon > 0$ there exist $D' > 0$ and finite nonempty subsets
$F_i \subseteq B(1_{G_i}, D')$ satisfying $\sharp \partial_R F_i / \sharp F_i \le \varepsilon$. -/
theorem isUniformlyAmenableFamily_iff_uniformFoelner {I : Type*} {G : I → Type*}
    [∀ i, Group (G i)] {S : ∀ i, Set (G i)} [hgen : ∀ i, Fact (Subgroup.closure (S i) = ⊤)]
    (hS : ∀ i, (S i).Finite) (hL : ∃ L : ℕ, ∀ i : I, (S i).ncard ≤ L) :
    IsUniformlyAmenableFamily S ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ D' : ℝ, 0 < D' ∧
        ∃ F : ∀ i, Set (WithWordDist (S i)), ∀ i : I,
          (F i).Finite ∧ (F i).Nonempty ∧ (rBoundary R (F i)).Finite ∧
          ((rBoundary R (F i)).ncard : ℝ) / ((F i).ncard : ℝ) ≤ ε ∧
          F i ⊆ Metric.closedBall (.ofGroup 1) D' := by
  classical
  rw [isUniformlyAmenableFamily_iff_lpUnitNonneg]
  constructor
  · rintro hUA R hR ε hε
    rcases hL with ⟨L, hSL⟩
    let M : ℕ := (2 * L + 1) ^ ⌊R⌋₊
    let N : ℕ := max ⌊R⌋₊ 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    let δ : ℝ := ε / (4 * (M : ℝ) * (N : ℝ))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨D, hD_pos, f, hf⟩ := hUA δ hδ_pos
    have hex : ∀ i : I, ∃ Fi : Set (WithWordDist (S i)),
        Fi.Finite ∧ Fi.Nonempty ∧ (rBoundary R Fi).Finite ∧
        ((rBoundary R Fi).ncard : ℝ) / (Fi.ncard : ℝ) ≤ ε ∧
        Fi ⊆ Metric.closedBall (.ofGroup 1) D := fun i ↦ by
      obtain ⟨hf_unit, hf_gen, hf_supp⟩ := hf i
      obtain ⟨hp_nn, hp_sub_inv, hp_tsum, hp_var⟩ := invReSq_props hf_unit
      let p : G i → ℝ := fun x ↦ (((f i) x⁻¹).re) ^ 2
      have hp_sub_D : Function.support p ⊆ {x : G i | wordDist (S i) 1 x ≤ D} := by
        refine hp_sub_inv.trans ?_
        rintro _ ⟨y, hy, rfl⟩
        have hd := hf_supp hy
        simpa only [Set.mem_ofPred_eq, wordDist_def, inv_one, one_mul, wordLength_inv] using hd
      have hp_fin : Function.HasFiniteSupport p :=
        (finite_setOf_wordLength_le (hgen i).out (hS i) ⌊D⌋₊).subset
          (hp_sub_D.trans fun x hx ↦ by
            simp only [Set.mem_ofPred_eq, wordDist_def, inv_one, one_mul] at hx
            exact Nat.le_floor hx)
      have hBR_fin := finite_setOf_wordLength_le (hgen i).out (hS i) ⌊R⌋₊
      let B : Finset (G i) := hBR_fin.toFinset
      have hB_card : B.card ≤ M := by
        obtain ⟨hcb_fin, hcb_card⟩ :=
          ncard_closedBall_withWordDist_le (hS i) (hSL i) hR.le (.ofGroup 1)
        have hsub_cb : WithWordDist.ofGroup '' (B : Set (G i)) ⊆
            Metric.closedBall (.ofGroup 1 : WithWordDist (S i)) R := by
          rintro _ ⟨g, hg, rfl⟩
          rw [Finset.mem_coe, hBR_fin.mem_toFinset] at hg
          rw [Metric.mem_closedBall, dist_comm, dist_withWordDist, wordDist_def]
          simp only [inv_one, one_mul]
          exact (Nat.cast_le.mpr hg).trans (Nat.floor_le hR.le)
        have hof_inj : Function.Injective (WithWordDist.ofGroup : G i → WithWordDist (S i)) :=
          fun _ _ h ↦ congrArg WithWordDist.toGroup h
        exact (Set.ncard_coe_finset B).symm.trans_le
          ((Set.ncard_image_of_injective _ hof_inj).symm.trans_le
            ((Set.ncard_le_ncard hsub_cb hcb_fin).trans hcb_card))
      have hsum_lt : (∑ g ∈ B, ∑' x : G i, |p (g⁻¹ • x) - p x|) < ε * ∑' x : G i, p x := by
        have hterm : ∀ g ∈ B, (∑' x : G i, |p (g⁻¹ • x) - p x|) ≤ 2 * ((N : ℝ) * δ) :=
          fun g hg ↦ by
            have hglen : wordLength (S i) g ≤ N :=
              (hBR_fin.mem_toFinset.mp hg).trans (le_max_left ⌊R⌋₊ 1)
            have hvar_g : ‖f i - rightTranslateLp 2 g (f i)‖ ≤ (N : ℝ) * δ :=
              (norm_sub_rightTranslateLp_le_mul_wordLength hδ_pos.le hf_gen g).trans
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hglen) hδ_pos.le)
            exact (hp_var g).trans (mul_le_mul_of_nonneg_left hvar_g (by positivity))
        rw [hp_tsum, mul_one]
        refine (Finset.sum_le_sum hterm).trans_lt ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB_card) (by positivity)).trans_lt ?_
        have hhalf : (M : ℝ) * (2 * ((N : ℝ) * δ)) = ε / 2 := by
          dsimp [δ]; field_simp [hM_pos.ne', hN_pos.ne']; ring
        linarith
      obtain ⟨w, hw, -, hmass, hboundary⟩ :=
        TauCeti.exists_finsupp_layerCake (G := G i) (p := p) hp_nn hp_fin
      let E_lvl : ℝ → Finset (G i) := fun t ↦ hp_fin.toFinset.filter (fun x ↦ t < p x)
      have hsum_w : (∑ t ∈ w.support, w t * ∑ g ∈ B, (((g • E_lvl t) ∆ E_lvl t).card : ℝ)) <
          ∑ t ∈ w.support, w t * (ε * ((E_lvl t).card : ℝ)) := by
        rw [hmass, Finset.sum_congr rfl fun g _ ↦ hboundary g] at hsum_lt
        simp only [Finsupp.sum] at hsum_lt
        rw [Finset.sum_comm] at hsum_lt
        simpa only [E_lvl, ← Finset.mul_sum, Finset.mul_sum, mul_left_comm] using hsum_lt
      obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt hsum_w
      have hlt_t : ∑ g ∈ B, (((g • E_lvl t) ∆ E_lvl t).card : ℝ) < ε * ((E_lvl t).card : ℝ) :=
        lt_of_mul_lt_mul_left ht (hw t)
      have hE_ne : (E_lvl t).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero,
          mul_zero] at hlt_t
        exact (not_lt_of_ge (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) hlt_t
      let invMap : G i → WithWordDist (S i) := fun g ↦ .ofGroup g⁻¹
      have hinv_inj : Function.Injective invMap := fun _ _ h ↦
        inv_injective (congrArg WithWordDist.toGroup h)
      let Fi : Set (WithWordDist (S i)) := invMap '' (E_lvl t : Set (G i))
      have hFi_card : Fi.ncard = (E_lvl t).card :=
        (Set.ncard_image_of_injective _ hinv_inj).trans (Set.ncard_coe_finset _)
      have hE_pos : (0 : ℝ) < ((E_lvl t).card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
      obtain ⟨hB_fin, hB_le⟩ :=
        rBoundary_image_inv_finite_and_ncard_le_sum (hS i) hR.le (E_lvl t)
      refine ⟨Fi, (E_lvl t).finite_toSet.image invMap,
        (Finset.coe_nonempty.mpr hE_ne).image invMap, hB_fin,
        by rw [hFi_card, div_le_iff₀ hE_pos]; exact hB_le.trans hlt_t.le, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, hp_fin.mem_toFinset] at hu
      have huD : wordDist (S i) 1 u ≤ D := hp_sub_D hu.1
      rw [Metric.mem_closedBall, dist_comm, dist_withWordDist]
      simpa only [invMap, wordDist_def, inv_one, one_mul, wordLength_inv] using huD
    choose F hF using hex
    exact ⟨D, hD_pos, F, hF⟩
  · intro hFoel ε hε
    obtain ⟨D', hD'_pos, F, hF⟩ := hFoel 1 zero_lt_one (ε ^ 2 / 2) (by positivity)
    have hex : ∀ i : I, ∃ fi : lp (fun _ : G i ↦ ℂ) 2,
        fi ∈ lpUnitNonneg (G i) 2 ∧
        (∀ s ∈ S i, ‖fi - rightTranslateLp 2 s fi‖ ≤ ε) ∧
        Function.support (fi : G i → ℂ) ⊆ {γ : G i | wordDist (S i) 1 γ ≤ D'} := fun i ↦ by
      obtain ⟨hFi_fin, hFi_ne, hBi_fin, hratio, hFi_sub⟩ := hF i
      obtain ⟨fi, hfi_unit, hfi_supp, hfi_var⟩ :=
        exists_indicator_lpUnitNonneg_of_rBoundary_one hFi_fin hFi_ne hBi_fin
      refine ⟨fi, hfi_unit, fun s hs ↦ ?_, ?_⟩
      · have hsq : ‖fi - rightTranslateLp 2 s fi‖ ^ 2 ≤ ε ^ 2 :=
          (hfi_var s hs).trans (by linarith)
        nlinarith [norm_nonneg (fi - rightTranslateLp 2 s fi)]
      · rw [hfi_supp]
        rintro _ ⟨a, ha, rfl⟩
        have hcb := hFi_sub ha
        rwa [Metric.mem_closedBall, dist_comm, dist_withWordDist] at hcb
    choose f hf using hex
    exact ⟨D', hD'_pos, f, hf⟩

end AmenabilityAndUniformFoelner

/-! ### 4. Higson–Roe characterization of Property A under bounded geometry -/

section HigsonRoePropertyA

private lemma sq_sqrt_sub_sqrt_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 ≤ |a - b| := by
  have haux : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → (√x - √y) ^ 2 ≤ x - y := fun {x y} hy hyx ↦ by
    have hsub : 0 ≤ √x - √y := sub_nonneg.mpr (Real.sqrt_le_sqrt hyx)
    calc
      (√x - √y) ^ 2 ≤ (√x - √y) * (√x + √y) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg y]) hsub
      _ = (√x) ^ 2 - (√y) ^ 2 := by ring
      _ = x - y := by rw [Real.sq_sqrt (hy.trans hyx), Real.sq_sqrt hy]
  rcases le_total b a with hba | hab
  · exact (haux hb hba).trans_eq (abs_of_nonneg (sub_nonneg.mpr hba)).symm
  · rw [show (√a - √b) ^ 2 = (√b - √a) ^ 2 by ring, abs_sub_comm]
    exact (haux ha hab).trans_eq (abs_of_nonneg (sub_nonneg.mpr hab)).symm

private lemma sum_abs_unif_sub_inter_le {α : Type*} [DecidableEq α] {U P I : Finset α}
    (hIP : I ⊆ P) (hPU : P ⊆ U) (hI_ne : I.Nonempty) :
    ∑ p ∈ U, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) - (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| ≤
      2 * (((P \ I).card : ℝ) / (I.card : ℝ)) := by
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (hI_ne.mono hIP).card_pos
  have hIP_le : (I.card : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hIP)
  have hinv_le : (P.card : ℝ)⁻¹ ≤ (I.card : ℝ)⁻¹ := inv_anti₀ hI_pos hIP_le
  have hsplitP : P = I ∪ (P \ I) := (Finset.union_sdiff_of_subset hIP).symm
  have hdisj : Disjoint I (P \ I) := Finset.disjoint_sdiff
  have hcard_add : (I.card : ℝ) + ((P \ I).card : ℝ) = (P.card : ℝ) := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hsplitP] at h1; exact_mod_cast h1.symm
  have hsum_U : ∑ p ∈ U, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
      ∑ p ∈ P, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) - (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| :=
    (Finset.sum_subset hPU fun p _ hpP ↦ by
      have hpI : p ∉ I := fun h ↦ hpP (hIP h)
      simp [hpP, hpI]).symm
  have hsplit_sum : ∑ p ∈ P, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
      (∑ p ∈ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)|) +
      ∑ p ∈ P \ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| := by
    conv_lhs => arg 1; rw [hsplitP]
    exact Finset.sum_union hdisj
  rw [hsum_U, hsplit_sum]
  have h_on_I : ∑ p ∈ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
      (I.card : ℝ) * ((I.card : ℝ)⁻¹ - (P.card : ℝ)⁻¹) := by
    rw [Finset.sum_congr rfl fun p hp ↦ by
      rw [ite_eq_left (hIP hp), ite_eq_left hp, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hinv_le)], Finset.sum_const, nsmul_eq_mul]
  have h_on_diff : ∑ p ∈ P \ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
      (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| = ((P \ I).card : ℝ) * (P.card : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl fun p hp ↦ by
      rw [ite_eq_left (Finset.mem_sdiff.mp hp).1, ite_eq_right (Finset.mem_sdiff.mp hp).2, sub_zero,
        abs_of_nonneg (inv_nonneg.mpr hP_pos.le)], Finset.sum_const, nsmul_eq_mul]
  rw [h_on_I, h_on_diff, show (I.card : ℝ) * ((I.card : ℝ)⁻¹ - (P.card : ℝ)⁻¹) +
    ((P \ I).card : ℝ) * (P.card : ℝ)⁻¹ = 2 * (((P \ I).card : ℝ) / (P.card : ℝ)) by
      rw [mul_sub, mul_inv_cancel₀ hI_pos.ne', div_eq_mul_inv, ← mul_inv_cancel₀ hP_pos.ne',
        ← hcard_add]
      ring]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hI_pos hIP_le) (by positivity)

private lemma hasPropertyA_imp_higsonRoe {X : Type*} [PseudoMetricSpace X] (hPA : HasPropertyA X) :
    ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ (ξ : X → lp (fun _ : X ↦ ℂ) 2) (S : ℝ), 0 < S ∧
        (∀ x : X, ξ x ∈ lpUnitNonneg X 2) ∧
        HasVariation ε R ξ ∧
        ∀ x : X, Function.support (ξ x : X → ℂ) ⊆ Metric.closedBall x S := by
  classical
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [hasPropertyA_iff] at hPA
  intro ε hε R hR
  obtain ⟨A, S, hS_pos, hAfin_ne, hAvar, hAsupp⟩ := hPA (ε ^ 2 / 2) (by positivity) R hR
  let FA : X → Finset (X × ℕ) := fun x ↦ (hAfin_ne x).1.toFinset
  have hFA_pos : ∀ x : X, (0 : ℝ) < ((FA x).card : ℝ) := fun x ↦
    Nat.cast_pos.mpr ((hAfin_ne x).1.toFinset_nonempty.mpr (hAfin_ne x).2).card_pos
  let η : X → X → ℝ := fun x z ↦
    (((FA x).filter (fun p ↦ p.1 = z)).card : ℝ) / ((FA x).card : ℝ)
  have hη_nonneg : ∀ x z : X, 0 ≤ η x z := fun x _ ↦
    div_nonneg (Nat.cast_nonneg _) (hFA_pos x).le
  have hη_zero : ∀ x z : X, z ∉ (FA x).image Prod.fst → η x z = 0 := fun x z hz ↦ by
    have hempty : (FA x).filter (fun p ↦ p.1 = z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp heq ↦
        hz (heq ▸ Finset.mem_image_of_mem Prod.fst hp)
    simp [η, hempty]
  have hψ_unit : ∀ x : X, ∃ hψ : Memℓp (fun z ↦ √(η x z)) 2,
      ofRealFun 2 (fun z ↦ √(η x z)) hψ ∈ lpUnitNonneg X 2 := fun x ↦ by
    refine exists_ofRealFun_mem_lpUnitNonneg (S := (FA x).image Prod.fst)
      (fun _ ↦ Real.sqrt_nonneg _) (fun z hz ↦ by simp [hη_zero x z hz]) ?_
    have hsq_eq : ∑ z ∈ (FA x).image Prod.fst, (√(η x z)) ^ 2 =
        ∑ z ∈ (FA x).image Prod.fst, η x z :=
      Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (hη_nonneg x z)
    rw [hsq_eq]
    dsimp [η]
    rw [← Finset.sum_div]
    have hcast : (∑ z ∈ (FA x).image Prod.fst, (((FA x).filter (fun p ↦ p.1 = z)).card : ℝ)) =
        ((FA x).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_image Prod.fst (FA x)).symm
    rw [hcast, div_self (hFA_pos x).ne']
  choose hψ hξ_unit using hψ_unit
  refine ⟨fun x ↦ ofRealFun 2 (fun z ↦ √(η x z)) (hψ x), S, hS_pos, hξ_unit,
    hasVariation_iff.mpr fun x y hxy ↦ ?_, fun x z hz ↦ ?_⟩
  · obtain ⟨hinter_ne, hratio⟩ := hAvar x y hxy
    let P := FA x; let Q := FA y; let I := P ∩ Q
    have hI_coe : (I : Set (X × ℕ)) = A x ∩ A y := by simp [I, P, Q, FA]
    have hsymm_coe : ((P ∆ Q : Finset (X × ℕ)) : Set (X × ℕ)) = symmDiff (A x) (A y) := by
      rw [Finset.coe_symmDiff]; simp [P, Q, FA]
    have hI_ne : I.Nonempty := Finset.coe_nonempty.mp (hI_coe ▸ hinter_ne)
    have hratio_fin : ((P ∆ Q).card : ℝ) / (I.card : ℝ) ≤ ε ^ 2 / 2 := by
      rwa [← Set.ncard_coe_finset (P ∆ Q), ← Set.ncard_coe_finset I, hsymm_coe, hI_coe]
    rw [dist_eq_norm]
    refine lp.norm_le_of_tsum_le h2pos hε.le ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    let U := P ∪ Q; let Z := U.image Prod.fst
    rw [tsum_eq_sum (s := Z) fun z hz ↦ by
      have hzx : z ∉ P.image Prod.fst := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
        exact hz (Finset.mem_image_of_mem _ (Finset.mem_union_left Q hp))
      have hzy : z ∉ Q.image Prod.fst := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
        exact hz (Finset.mem_image_of_mem _ (Finset.mem_union_right P hp))
      simp [hη_zero x z hzx, hη_zero y z hzy]]
    let μP : X × ℕ → ℝ := fun p ↦ if p ∈ P then (P.card : ℝ)⁻¹ else 0
    let μQ : X × ℕ → ℝ := fun p ↦ if p ∈ Q then (Q.card : ℝ)⁻¹ else 0
    let μI : X × ℕ → ℝ := fun p ↦ if p ∈ I then (I.card : ℝ)⁻¹ else 0
    have hηP_fib : ∀ z : X, η x z = ∑ p ∈ U.filter (fun p ↦ p.1 = z), μP p := fun z ↦ by
      have hsub : P.filter (fun p ↦ p.1 = z) ⊆ U.filter (fun p ↦ p.1 = z) :=
        Finset.filter_subset_filter _ Finset.subset_union_left
      rw [← Finset.sum_subset hsub fun p hpU hpP ↦ by
        have hnotP : p ∉ P := fun h ↦ hpP (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpU).2⟩)
        simp [μP, hnotP], Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).1,
        Finset.sum_const, nsmul_eq_mul]
      exact div_eq_mul_inv _ _
    have hηQ_fib : ∀ z : X, η y z = ∑ p ∈ U.filter (fun p ↦ p.1 = z), μQ p := fun z ↦ by
      have hsub : Q.filter (fun p ↦ p.1 = z) ⊆ U.filter (fun p ↦ p.1 = z) :=
        Finset.filter_subset_filter _ Finset.subset_union_right
      rw [← Finset.sum_subset hsub fun p hpU hpQ ↦ by
        have hnotQ : p ∉ Q := fun h ↦ hpQ (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpU).2⟩)
        simp [μQ, hnotQ], Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).1,
        Finset.sum_const, nsmul_eq_mul]
      exact div_eq_mul_inv _ _
    have hP_diff : P \ I = P \ Q := by ext p; simp [I]
    have hQ_diff : Q \ I = Q \ P := by ext p; simp [I, and_comm]
    have hsymm_add : ((P \ Q).card : ℝ) + ((Q \ P).card : ℝ) = ((P ∆ Q).card : ℝ) := by
      rw [Finset.symmDiff_def]
      exact_mod_cast (Finset.card_union_of_disjoint disjoint_sdiff_sdiff).symm
    calc
      ∑ z ∈ Z, ‖((ofRealFun 2 (fun z ↦ √(η x z)) (hψ x) -
          ofRealFun 2 (fun z ↦ √(η y z)) (hψ y) : lp (fun _ : X ↦ ℂ) 2) : X → ℂ) z‖ ^ (2 : ℝ)
          ≤ ∑ z ∈ Z, |η x z - η y z| := Finset.sum_le_sum fun z _ ↦ by
            simp only [lp.coeFn_sub, Pi.sub_apply, ofRealFun_apply, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs]
            exact sq_sqrt_sub_sqrt_le_abs_sub (hη_nonneg x z) (hη_nonneg y z)
      _ ≤ ∑ z ∈ Z, ∑ p ∈ U.filter (fun p ↦ p.1 = z), |μP p - μQ p| :=
        Finset.sum_le_sum fun z _ ↦ by
          rw [hηP_fib z, hηQ_fib z, ← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ U, |μP p - μQ p| :=
        Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp) _
      _ ≤ (∑ p ∈ U, |μP p - μI p|) + ∑ p ∈ U, |μQ p - μI p| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p _ ↦ by
          simpa [abs_sub_comm (μI p) (μQ p)] using abs_sub_le (μP p) (μI p) (μQ p)
      _ ≤ 2 * (((P \ I).card : ℝ) / (I.card : ℝ)) + 2 * (((Q \ I).card : ℝ) / (I.card : ℝ)) :=
        add_le_add
          (sum_abs_unif_sub_inter_le Finset.inter_subset_left Finset.subset_union_left hI_ne)
          (sum_abs_unif_sub_inter_le Finset.inter_subset_right Finset.subset_union_right hI_ne)
      _ = 2 * (((P ∆ Q).card : ℝ) / (I.card : ℝ)) := by
        rw [hP_diff, hQ_diff, ← mul_add, ← add_div, hsymm_add]
      _ ≤ ε ^ 2 := by linarith
  · rw [support_ofRealFun, Function.mem_support] at hz
    by_contra hnotB
    have hnot_img : z ∉ (FA x).image Prod.fst := fun himg ↦ by
      rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
      exact hnotB (hAsupp x ((hAfin_ne x).1.mem_toFinset.mp hp)).1
    exact hz (by simp [hη_zero x z hnot_img])

private lemma floor_max_sub_min_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((max ⌊u⌋₊ ⌊v⌋₊ - min ⌊u⌋₊ ⌊v⌋₊ : ℕ) : ℝ) ≤ |u - v| + 1 := by
  rcases le_total ⌊u⌋₊ ⌊v⌋₊ with huv | hvu
  · rw [max_eq_right huv, min_eq_left huv, Nat.cast_sub huv]
    linarith [Nat.floor_le hv, Nat.sub_one_lt_floor u, abs_sub_comm u v ▸ le_abs_self (v - u)]
  · rw [max_eq_left hvu, min_eq_right hvu, Nat.cast_sub hvu]
    linarith [Nat.floor_le hu, Nat.sub_one_lt_floor v, le_abs_self (u - v)]

private def discreteGraf {α : Type*} [DecidableEq α] (B : Finset α) (k : α → ℕ) :
    Finset (α × ℕ) :=
  B.biUnion fun z ↦ (Finset.range (k z)).map ⟨fun j ↦ (z, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private lemma mem_discreteGraf_iff {α : Type*} [DecidableEq α] {B : Finset α} {k : α → ℕ}
    (hk : ∀ z ∉ B, k z = 0) (p : α × ℕ) :
    p ∈ discreteGraf B k ↔ p.2 < k p.1 := by
  rcases p with ⟨z, j⟩
  dsimp only [discreteGraf]
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨z', _, a, ha, hpair⟩
    have hpair' : (z', a) = (z, j) := hpair
    rcases Prod.mk.inj hpair' with ⟨rfl, rfl⟩
    exact ha
  · intro hj
    have hkz : k z ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le j) hj)
    have hzB : z ∈ B := by by_contra hnot; exact hkz (hk z hnot)
    exact ⟨z, hzB, j, hj, rfl⟩

private lemma card_discreteGraf {α : Type*} [DecidableEq α] (B : Finset α) (k : α → ℕ) :
    (discreteGraf B k).card = ∑ z ∈ B, k z := by
  let fibEmb : α → ℕ ↪ α × ℕ := fun z ↦ ⟨fun j ↦ (z, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hdisj : (B : Set α).PairwiseDisjoint (fun z ↦ (Finset.range (k z)).map (fibEmb z)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, hpair⟩
      exact hne (Prod.mk.inj hpair).1.symm
  change (B.biUnion fun z ↦ (Finset.range (k z)).map (fibEmb z)).card = ∑ z ∈ B, k z
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_map, Finset.card_range]

private lemma card_symmDiff_discreteGraf {α : Type*} [DecidableEq α] {B₁ B₂ : Finset α}
    {k₁ k₂ : α → ℕ} (hk₁ : ∀ z ∉ B₁, k₁ z = 0) (hk₂ : ∀ z ∉ B₂, k₂ z = 0) :
    (discreteGraf B₁ k₁ ∆ discreteGraf B₂ k₂).card =
      ∑ z ∈ B₁ ∪ B₂, (max (k₁ z) (k₂ z) - min (k₁ z) (k₂ z)) := by
  let fibEmb : α → ℕ ↪ α × ℕ := fun z ↦ ⟨fun j ↦ (z, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsymm_eq : discreteGraf B₁ k₁ ∆ discreteGraf B₂ k₂ = (B₁ ∪ B₂).biUnion (fun z ↦
      (Finset.Ico (min (k₁ z) (k₂ z)) (max (k₁ z) (k₂ z))).map (fibEmb z)) := by
    ext ⟨z, j⟩
    simp only [Finset.mem_symmDiff, mem_discreteGraf_iff hk₁, mem_discreteGraf_iff hk₂,
      Finset.mem_biUnion, Finset.mem_map, Finset.mem_Ico]
    refine ⟨fun h ↦ ?_, fun ⟨z', _, a, ⟨hlo, hhi⟩, hpair⟩ ↦ ?_⟩
    · have hpos_max : 0 < max (k₁ z) (k₂ z) := by rcases h with ⟨hj, _⟩ | ⟨hj, _⟩ <;> omega
      have hzU : z ∈ B₁ ∪ B₂ := by
        by_contra hnotU; rw [Finset.mem_union, not_or] at hnotU
        simp [hk₁ z hnotU.1, hk₂ z hnotU.2] at hpos_max
      exact ⟨z, hzU, j, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, rfl⟩
    · have hpair' : (z', a) = (z, j) := hpair
      rcases Prod.mk.inj hpair' with ⟨rfl, rfl⟩
      omega
  have hdisj_U : ((B₁ ∪ B₂ : Finset α) : Set α).PairwiseDisjoint
      (fun z ↦ (Finset.Ico (min (k₁ z) (k₂ z)) (max (k₁ z) (k₂ z))).map (fibEmb z)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, hpair⟩
      exact hne (Prod.mk.inj hpair).1.symm
  rw [hsymm_eq, Finset.card_biUnion hdisj_U]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_map, Nat.card_Ico]

private lemma higsonRoe_imp_hasPropertyA {X : Type*} [PseudoMetricSpace X]
    (hBG : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X))
    (hHR : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ (ξ : X → lp (fun _ : X ↦ ℂ) 2) (S : ℝ), 0 < S ∧
        (∀ x : X, ξ x ∈ lpUnitNonneg X 2) ∧
        HasVariation ε R ξ ∧
        ∀ x : X, Function.support (ξ x : X → ℂ) ⊆ Metric.closedBall x S) :
    HasPropertyA X := by
  classical
  rw [hasPropertyA_iff]
  intro ε hε R hR
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1
  let δ : ℝ := ε₀ / 8
  obtain ⟨ξ, S, hS_pos, hξ_unit, hξ_var, hξ_supp⟩ := hHR δ (div_pos hε₀_pos (by positivity)) R hR
  obtain ⟨M₀, hM₀⟩ :=
    isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_finite_ncard_le.mp hBG S hS_pos
  let M : ℕ := M₀ + 1
  have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_add_left 1 M₀
  let B : X → Finset X := fun x ↦ (hM₀ x).1.toFinset
  have hB_card : ∀ x : X, ((B x).card : ℝ) ≤ (M : ℝ) := fun x ↦ by
    have h1 : (B x).card ≤ M := by
      rw [← Set.ncard_coe_finset, (hM₀ x).1.coe_toFinset]
      exact (hM₀ x).2.trans (Nat.le_succ M₀)
    exact_mod_cast h1
  let η : X → X → ℝ := fun x z ↦ (((ξ x) z).re) ^ 2
  have hη_nonneg : ∀ x z : X, 0 ≤ η x z := fun _ _ ↦ sq_nonneg _
  have hη_zero : ∀ x z : X, z ∉ B x → η x z = 0 := fun x z hz ↦ by
    have hnot : z ∉ Function.support (ξ x : X → ℂ) :=
      fun h ↦ hz ((hM₀ x).1.mem_toFinset.mpr (hξ_supp x h))
    rw [Function.notMem_support] at hnot
    change (((ξ x : X → ℂ) z).re) ^ 2 = 0; rw [hnot]; simp
  have hη_sum : ∀ x : X, ∑ z ∈ B x, η x z = 1 := fun x ↦
    (tsum_eq_sum (s := B x) fun z hz ↦ hη_zero x z hz).symm.trans
      (tsum_re_sq_of_mem_lpUnitNonneg (hξ_unit x))
  let K : ℕ := ⌈(24 * (M : ℝ)) / ε₀⌉₊ + 12 * M + 1
  have hK_ge_12M : 12 * (M : ℝ) + 1 ≤ (K : ℝ) := by
    dsimp [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(24 * (M : ℝ)) / ε₀⌉₊]
  have hK_ge_ratio : (24 * (M : ℝ)) / ε₀ ≤ (K : ℝ) := by
    dsimp [K]; push_cast; linarith [Nat.le_ceil ((24 * (M : ℝ)) / ε₀), Nat.cast_nonneg (α := ℝ) M]
  let k : X → X → ℕ := fun x z ↦ ⌊(K : ℝ) * η x z⌋₊
  have hk_zero : ∀ (x z : X), z ∉ B x → k x z = 0 :=
    fun x z hz ↦ by simp [k, hη_zero x z hz]
  let FA : X → Finset (X × ℕ) := fun x ↦ discreteGraf (B x) (k x)
  have hcard_FA : ∀ x : X, (K : ℝ) - (M : ℝ) ≤ ((FA x).card : ℝ) := fun x ↦ by
    have hcard_eq : ((FA x).card : ℝ) = ∑ z ∈ B x, (k x z : ℝ) := by
      exact_mod_cast card_discreteGraf (B x) (k x)
    rw [hcard_eq]
    have hlo : ∑ z ∈ B x, ((K : ℝ) * η x z - 1) ≤ ∑ z ∈ B x, (k x z : ℝ) :=
      Finset.sum_le_sum fun z _ ↦ (Nat.sub_one_lt_floor ((K : ℝ) * η x z)).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hη_sum x, mul_one, Finset.sum_const,
      nsmul_eq_mul, mul_one] at hlo
    linarith [hB_card x]
  let A : X → Set (X × ℕ) := fun x ↦ (FA x : Set (X × ℕ))
  refine ⟨A, S, hS_pos, fun x ↦ ⟨(FA x).finite_toSet, ?_⟩, fun x y hxy ↦ ?_, fun x ⟨z, j⟩ hp ↦ ?_⟩
  · refine Finset.coe_nonempty.mpr (Finset.card_pos.mp ?_)
    have hpos : (0 : ℝ) < ((FA x).card : ℝ) := by linarith [hcard_FA x]
    exact_mod_cast hpos
  · let U := B x ∪ B y
    have hU_card : (U.card : ℝ) ≤ 2 * (M : ℝ) := by
      have h1 : (U.card : ℝ) ≤ ((B x).card : ℝ) + ((B y).card : ℝ) := by
        exact_mod_cast Finset.card_union_le (B x) (B y)
      linarith [hB_card x, hB_card y]
    have hsymm_card : ((FA x ∆ FA y).card : ℝ) ≤ (K : ℝ) * (2 * δ) + 2 * (M : ℝ) := by
      have hcast : ((FA x ∆ FA y).card : ℝ) =
          ∑ z ∈ U, ((max (k x z) (k y z) - min (k x z) (k y z) : ℕ) : ℝ) := by
        exact_mod_cast card_symmDiff_discreteGraf (hk_zero x) (hk_zero y)
      rw [hcast]
      have hpt : ∀ z ∈ U, ((max (k x z) (k y z) - min (k x z) (k y z) : ℕ) : ℝ) ≤
          (K : ℝ) * |η x z - η y z| + 1 := fun z _ ↦ by
        have hfl := floor_max_sub_min_le (u := (K : ℝ) * η x z) (v := (K : ℝ) * η y z)
          (mul_nonneg (Nat.cast_nonneg K) (hη_nonneg x z))
          (mul_nonneg (Nat.cast_nonneg K) (hη_nonneg y z))
        rwa [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg K)] at hfl
      obtain ⟨hsumm, htsum⟩ := summable_and_tsum_abs_re_sq_sub_le (hξ_unit x) (hξ_unit y)
      have hsum_U_le : ∑ z ∈ U, |η x z - η y z| ≤ 2 * δ :=
        (sum_le_hasSum U (fun _ _ ↦ abs_nonneg _) hsumm.hasSum).trans
          (htsum.trans (mul_le_mul_of_nonneg_left
            (dist_eq_norm (ξ x) (ξ y) ▸ hasVariation_iff.mp hξ_var x y hxy) (by positivity)))
      calc
        ∑ z ∈ U, ((max (k x z) (k y z) - min (k x z) (k y z) : ℕ) : ℝ)
            ≤ ∑ z ∈ U, ((K : ℝ) * |η x z - η y z| + 1) := Finset.sum_le_sum hpt
        _ = (K : ℝ) * (∑ z ∈ U, |η x z - η y z|) + (U.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (K : ℝ) * (2 * δ) + 2 * (M : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_U_le (Nat.cast_nonneg K)) hU_card
    have hinter_sub : FA x ⊆ (FA x ∩ FA y) ∪ (FA x ∆ FA y) := fun p hp ↦ by
      by_cases hpy : p ∈ FA y
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, hpy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hp, hpy⟩))
    have hinter_ge : (K : ℝ) / 2 ≤ ((FA x ∩ FA y).card : ℝ) := by
      have hcast_u : ((FA x).card : ℝ) ≤ ((FA x ∩ FA y).card : ℝ) + ((FA x ∆ FA y).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hinter_sub).trans (Finset.card_union_le _ _)
      have hδ_le : 2 * δ ≤ 1 / 4 := by dsimp [δ]; linarith
      nlinarith [hcard_FA x, Nat.cast_nonneg (α := ℝ) K]
    have hinter_pos : (0 : ℝ) < ((FA x ∩ FA y).card : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · have hfin_ne : (FA x ∩ FA y).Nonempty := Finset.card_pos.mp (by exact_mod_cast hinter_pos)
      simpa [A, Finset.coe_inter] using Finset.coe_nonempty.mpr hfin_ne
    · rw [show (symmDiff (A x) (A y)).ncard = (FA x ∆ FA y).card by
        rw [← Finset.coe_symmDiff, Set.ncard_coe_finset],
        show (A x ∩ A y).ncard = (FA x ∩ FA y).card by
        rw [← Finset.coe_inter, Set.ncard_coe_finset], div_le_iff₀ hinter_pos]
      have h2M_le : 2 * (M : ℝ) ≤ (ε₀ / 12) * (K : ℝ) := by
        linarith [(div_le_iff₀ hε₀_pos).mp hK_ge_ratio]
      calc
        ((FA x ∆ FA y).card : ℝ) ≤ (ε₀ / 4) * (K : ℝ) + 2 * (M : ℝ) := by
            linarith [hsymm_card, show (K : ℝ) * (2 * δ) = (ε₀ / 4) * (K : ℝ) by dsimp [δ]; ring]
        _ ≤ ε₀ * ((K : ℝ) / 2) := by linarith
        _ ≤ ε₀ * ((FA x ∩ FA y).card : ℝ) := mul_le_mul_of_nonneg_left hinter_ge hε₀_pos.le
        _ ≤ ε * ((FA x ∩ FA y).card : ℝ) := mul_le_mul_of_nonneg_right hε₀_le_ε hinter_pos.le
  · rw [Finset.mem_coe, mem_discreteGraf_iff (hk_zero x)] at hp
    have hkz : k x z ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le j) hp)
    have hzB : z ∈ B x := by by_contra hnot; exact hkz (hk_zero x z hnot)
    exact ⟨(hM₀ x).1.mem_toFinset.mp hzB, trivial⟩

/-- Higson–Roe characterization of Yu's Property A for uniformly locally finite pseudometric spaces
(`CoarseSpace.IsUniformlyLocallyFinite`, i.e., bounded geometry): `HasPropertyA X` holds if and
only if for every $\varepsilon > 0$ and $R > 0$ there exist $S > 0$ and
$\xi : X \to \ell^2(X)_{1,+}$ with $(\varepsilon, R)$-variation and
$\mathrm{supp}(\xi(x)) \subseteq B(x, S)$ for all $x \in X$. -/
theorem hasPropertyA_iff_exists_higsonRoe {X : Type*} [PseudoMetricSpace X]
    (hBG : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X)) :
    HasPropertyA X ↔
      ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
        ∃ (ξ : X → lp (fun _ : X ↦ ℂ) 2) (S : ℝ), 0 < S ∧
          (∀ x : X, ξ x ∈ lpUnitNonneg X 2) ∧
          HasVariation ε R ξ ∧
          ∀ x : X, Function.support (ξ x : X → ℂ) ⊆ Metric.closedBall x S :=
  ⟨hasPropertyA_imp_higsonRoe, higsonRoe_imp_hasPropertyA hBG⟩

end HigsonRoePropertyA

/-! ### 5. Unit-radius variation on group word metrics and amenability implies Property A -/

section WordMetricPropertyA

private lemma hasVariation_of_hasVariation_one_withWordDist {G : Type*} [Group G] {S : Set G}
    [Fact (Subgroup.closure S = ⊤)] {Y : Type*} [PseudoMetricSpace Y] {ξ : WithWordDist S → Y}
    {δ R : ℝ} (hδ : 0 ≤ δ) (hvar : HasVariation δ 1 ξ) {N : ℕ}
    (hRN : ⌊R⌋₊ ≤ N) : HasVariation ((N : ℝ) * δ) R ξ := by
  rw [hasVariation_iff] at hvar ⊢
  intro x y hxy
  set n := wordLength S (x.toGroup⁻¹ * y.toGroup)
  have hn_le_R : (n : ℝ) ≤ R := by simpa [dist_withWordDist, wordDist_def, n] using hxy
  have hn_le_N : n ≤ N := (Nat.le_floor hn_le_R).trans hRN
  obtain ⟨γ, hγ0, hγn, hγ_dist⟩ := exists_isometric_geodesic_withWordDist x y
  have hchain : ∀ m ≤ n, dist (ξ (γ 0)) (ξ (γ m)) ≤ (m : ℝ) * δ := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      have hstep : dist (γ m) (γ (m + 1)) ≤ 1 := by
        rw [hγ_dist m hm_le (m + 1) hm, show (m : ℝ) - ((m + 1 : ℕ) : ℝ) = -1 by push_cast; ring]
        norm_num
      exact (dist_triangle _ (ξ (γ m)) _).trans
        ((add_le_add (ih hm_le) (hvar _ _ hstep)).trans_eq (by push_cast; ring))
  rw [← hγ0, ← hγn]
  exact (hchain n le_rfl).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_le_N) hδ)

/-- On the word-metric space `Group.WithWordDist S` of a generated group $(G, S)$, the Higson–Roe
condition for arbitrary radii $R > 0$ is equivalent to the Higson–Roe condition at radius
$R = 1$. -/
theorem exists_higsonRoe_withWordDist_iff_one_variation {G : Type*} [Group G] {S : Set G}
    [Fact (Subgroup.closure S = ⊤)] :
    (∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ (ξ : WithWordDist S → lp (fun _ : WithWordDist S ↦ ℂ) 2) (D : ℝ), 0 < D ∧
        (∀ x, ξ x ∈ lpUnitNonneg (WithWordDist S) 2) ∧
        HasVariation ε R ξ ∧
        ∀ x, Function.support (ξ x : WithWordDist S → ℂ) ⊆ Metric.closedBall x D) ↔
    (∀ ε : ℝ, 0 < ε →
      ∃ (ξ : WithWordDist S → lp (fun _ : WithWordDist S ↦ ℂ) 2) (D : ℝ), 0 < D ∧
        (∀ x, ξ x ∈ lpUnitNonneg (WithWordDist S) 2) ∧
        HasVariation ε 1 ξ ∧
        ∀ x, Function.support (ξ x : WithWordDist S → ℂ) ⊆ Metric.closedBall x D) := by
  refine ⟨fun h ε hε ↦ h ε hε 1 zero_lt_one, fun h ε hε R _ ↦ ?_⟩
  let N : ℕ := max ⌊R⌋₊ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hδ : 0 < ε / (N : ℝ) := div_pos hε hN_pos
  obtain ⟨ξ, D, hD, hunit, hvar1, hsupp⟩ := h (ε / (N : ℝ)) hδ
  have hvarR := hasVariation_of_hasVariation_one_withWordDist hδ.le hvar1 (le_max_left ⌊R⌋₊ 1)
  rw [mul_div_cancel₀ ε hN_pos.ne'] at hvarR
  exact ⟨ξ, D, hD, hunit, hvarR, hsupp⟩

/-- For a family $\{(G_i, S_i)\}_{i \in I}$ of generated groups equipped with their word metrics,
`HasUniformPropertyA` is equivalent to existence of uniformly supported Higson–Roe families
having $(\varepsilon, 1)$-variation for every $\varepsilon > 0$. -/
theorem hasUniformPropertyA_withWordDist_iff_one_variation {I : Type*} {G : I → Type*}
    [∀ i, Group (G i)] {S : ∀ i, Set (G i)} [∀ i, Fact (Subgroup.closure (S i) = ⊤)] :
    HasUniformPropertyA (fun i ↦ WithWordDist (S i)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
        ∃ ξ : ∀ i, WithWordDist (S i) → lp (fun _ : WithWordDist (S i) ↦ ℂ) 2,
          ∀ i : I,
            (∀ x, ξ i x ∈ lpUnitNonneg (WithWordDist (S i)) 2) ∧
            HasVariation ε 1 (ξ i) ∧
            ∀ x, Function.support (ξ i x : WithWordDist (S i) → ℂ) ⊆ Metric.closedBall x D := by
  rw [hasUniformPropertyA_iff]
  refine ⟨fun h ε hε ↦ h ε hε 1 zero_lt_one, fun h ε hε R _ ↦ ?_⟩
  let N : ℕ := max ⌊R⌋₊ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hδ : 0 < ε / (N : ℝ) := div_pos hε hN_pos
  obtain ⟨D, hD, ξ, hξ⟩ := h (ε / (N : ℝ)) hδ
  refine ⟨D, hD, ξ, fun i ↦ ?_⟩
  obtain ⟨hunit, hvar1, hsupp⟩ := hξ i
  have hvarR := hasVariation_of_hasVariation_one_withWordDist hδ.le hvar1 (le_max_left ⌊R⌋₊ 1)
  rw [mul_div_cancel₀ ε hN_pos.ne'] at hvarR
  exact ⟨hunit, hvarR, hsupp⟩

/-- Every finitely generated amenable group $(G, S)$ has Yu's Property A in its word metric
`Group.WithWordDist S`. -/
theorem IsWordMetricAmenable.hasPropertyA {G : Type*} [Group G] {S : Set G}
    [hgen : Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) (hAmen : IsWordMetricAmenable S) :
    HasPropertyA (WithWordDist S) := by
  classical
  rw [hasPropertyA_iff_exists_higsonRoe (hasBoundedGeometry_withWordDist hS),
    exists_higsonRoe_withWordDist_iff_one_variation]
  intro ε hε
  obtain ⟨f, hf_unit, hf_gen, hf_supp⟩ :=
    (isWordMetricAmenable_iff_exists_lpUnitNonneg hS).mp hAmen ε hε
  let L_supp : ℕ := hf_supp.toFinset.sup (wordLength S)
  let D : ℝ := (L_supp : ℝ) + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let e : WithWordDist S → G ≃ WithWordDist S := fun x ↦
    { toFun := fun h ↦ .ofGroup (x.toGroup * h⁻¹)
      invFun := fun z ↦ z.toGroup⁻¹ * x.toGroup
      left_inv := fun h ↦ by simp [mul_inv_rev]
      right_inv := fun z ↦ by ext; simp [mul_inv_rev] }
  let ξ : WithWordDist S → lp (fun _ : WithWordDist S ↦ ℂ) 2 := fun x ↦ congrEquiv 2 (e x) f
  refine ⟨ξ, D, hD_pos, fun x ↦ (mem_lpUnitNonneg_congrEquiv_iff (e x)).mpr hf_unit,
    hasVariation_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · let u : G := x.toGroup⁻¹ * y.toGroup
    have hu_symm : u ∈ symmUnit S := by
      have hlen : wordLength S u ≤ 1 := by
        rw [dist_withWordDist, wordDist_def] at hxy; exact_mod_cast hxy
      simpa only [pow_one] using
        mem_symmUnit_pow_of_wordLength_le (hgen.out ▸ Subgroup.mem_top u) hlen
    have hpull : (congrEquiv 2 (e x)).symm (ξ y) = rightTranslateLp 2 u f := by
      ext h; simp [ξ, e, u, mul_inv_rev, mul_assoc]
    rw [dist_eq_norm, ← (congrEquiv 2 (e x)).symm.norm_map (ξ x - ξ y), map_sub,
      LinearIsometryEquiv.symm_apply_apply, hpull]
    exact norm_sub_rightTranslateLp_le_of_mem_symmUnit hε.le hf_gen hu_symm
  · rw [support_congrEquiv]
    rintro _ ⟨h, hh, rfl⟩
    rw [Metric.mem_closedBall, dist_comm, dist_withWordDist, wordDist_def]
    simp only [e, Equiv.coe_fn_mk, inv_mul_cancel_left, wordLength_inv]
    have hsup : wordLength S h ≤ L_supp :=
      Finset.le_sup (f := wordLength S) (hf_supp.mem_toFinset.mpr hh)
    dsimp [D]
    linarith [show (wordLength S h : ℝ) ≤ (L_supp : ℝ) from Nat.cast_le.mpr hsup]

end WordMetricPropertyA

end Papers.arxiv_2208_04755

end
