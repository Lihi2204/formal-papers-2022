module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander O. Ivanov and Alexey A. Tuzhilin, "Calculating Gromov-Hausdorff Distance by means of
Borsuk Number", arXiv:2203.04030 (https://arxiv.org/abs/2203.04030, 2022). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2203_04030.BaconSphere
public import Papers.arxiv_2203_04030.IrreducibleCorrespondence
public import Papers.arxiv_2203_04030.PartitionExamples

/-!
# Borsuk Number and Gromov–Hausdorff Distance Formulas

This module formalizes Sections 3 and 4 of Ivanov and Tuzhilin (`arXiv:2203.04030`), introducing
the single-distance simplex space $\Delta_m$, partitions of a bounded metric space into subsets of
strictly smaller diameter, the generalized Borsuk criterion for
$2 d_{\mathrm{GH}}(\lambda \Delta_m, X)$, the Borsuk number $\beta(X)$, the main exact
Gromov–Hausdorff formula when $\# X < \beta(Y)$ and $\mathrm{diam}\, X \le \mathrm{diam}\, Y$, and
its corollaries for simplices $\lambda \Delta_m$, $\mathrm{dLS}_n$-spaces, intrinsic spheres
$S^n(R)$, and Borsuk–Gromov–Hausdorff reductions.

## Main declarations

- `Papers.arxiv_2203_04030.UnitSimplex`: the single-distance metric space $\Delta_m$ of
  cardinality $m$ in which all distinct points have distance $1$, together with
  `Papers.arxiv_2203_04030.diam_dilatedSpace_unitSimplex`.
- `Papers.arxiv_2203_04030.IsSmallerDiamPartition`,
  `Papers.arxiv_2203_04030.HasSmallerDiamPartition`, and
  `Papers.arxiv_2203_04030.exists_indexedPartition_card_of_le`: partitions into subsets of
  strictly smaller diameter and cardinal refinement of partitions.
- `Papers.arxiv_2203_04030.hasSmallerDiamPartition_iff_two_mul_ghDistReal_lt` and
  `Papers.arxiv_2203_04030.two_mul_ghDistReal_unitSimplex_eq_diam_of_not_hasSmallerDiamPartition`:
  the generalized Borsuk characterization of partitions into $m$ subsets of strictly smaller
  diameter via $2 d_{\mathrm{GH}}(\lambda \Delta_m, X) < \mathrm{diam}\, X$.
- `Papers.arxiv_2203_04030.borsukNumber`, `Papers.arxiv_2203_04030.borsukNumber_le_card`,
  `Papers.arxiv_2203_04030.two_le_borsukNumber`, and
  `Papers.arxiv_2203_04030.borsukNumber_unitSimplex`: the Borsuk number $\beta(X)$, its cardinal
  bounds $2 \le \beta(X) \le \# X$, and the identity $\beta(\Delta_m) = m$.
- `Papers.arxiv_2203_04030.two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber`: main theorem
  showing $2 d_{\mathrm{GH}}(X, Y) = \mathrm{diam}\, Y$ whenever $\# X < \beta(Y)$ and
  $\mathrm{diam}\, X \le \mathrm{diam}\, Y$.
- `Papers.arxiv_2203_04030.ghDistReal_dilatedSpace_unitSimplex_eq_half`,
  `Papers.arxiv_2203_04030.natCast_lt_borsukNumber_of_isDLSSpace`,
  `Papers.arxiv_2203_04030.two_mul_ghDistReal_eq_diam_of_isDLSSpace`,
  `Papers.arxiv_2203_04030.ghDistReal_intrinsicSphere_eq_pi_mul_div_two`, and
  `Papers.arxiv_2203_04030.two_mul_ghDistReal_eq_diam_of_two_mul_ghDistReal_unitSimplex_eq`:
  corollaries for $\lambda \Delta_m$, $\mathrm{dLS}_n$-spaces ($\beta(X) > n$), intrinsic spheres
  $S^n(R)$, and simplex-distance reductions.

## Source correspondence

- `main.tex` (`arXiv:2203.04030`), Section 3:
  - Lines 431–433 (partitions of strictly smaller diameter): `IsSmallerDiamPartition`,
    `HasSmallerDiamPartition`, `exists_indexedPartition_card_of_le`,
    `HasSmallerDiamPartition.mono_card`.
  - Line 435 (single-distance space $\Delta_m$): `UnitSimplex`,
    `UnitSimplex.ediam_univ_of_nontrivial`, `UnitSimplex.diam_univ_of_nontrivial`,
    `diam_dilatedSpace_unitSimplex`.
  - Theorem 3.1 (, lines 437–439):
    `hasSmallerDiamPartition_iff_two_mul_ghDistReal_lt`,
    `two_mul_ghDistReal_unitSimplex_eq_diam_of_not_hasSmallerDiamPartition`.
  - Line 441 (Borsuk number $\beta(X)$): `borsukNumber`, `borsukNumber_le_card`,
    `hasSmallerDiamPartition_borsukNumber`, `two_le_borsukNumber`.
- `main.tex` (`arXiv:2203.04030`), Section 4:
  - Theorem 4.1 (, lines 449–454):
    `two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber`,
    `two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber_sameUniv`.
  - Corollary 4.2 (, lines 466–468):
    `borsukNumber_unitSimplex`, `borsukNumber_dilatedSpace_unitSimplex`,
    `ghDistReal_dilatedSpace_unitSimplex_eq_half`,
    `two_mul_ghDistReal_dilatedSpace_unitSimplex_eq`.
  - Line 482 ($\mathrm{dLS}_n \implies \beta(X) > n$):
    `natCast_lt_borsukNumber_of_isDLSSpace`.
  - Corollary 4.4 (, lines 484–486):
    `two_mul_ghDistReal_eq_diam_of_isDLSSpace`.
  - Corollary 4.5 (, lines 490–492):
    `ghDistReal_intrinsicSphere_eq_pi_mul_div_two`,
    `two_mul_ghDistReal_intrinsicSphere_eq_pi_mul`.
  - Corollary 4.6 (, lines 496–498):
    `two_mul_ghDistReal_eq_diam_of_two_mul_ghDistReal_unitSimplex_eq`.

## Formalization Notes

- Corollary 4.2 (, line 467) states
  $d_{\mathrm{GH}}(X, \lambda \Delta_m) = \lambda$, omitting the factor $1 / 2$ present in
  Theorem 4.1 ($2 d_{\mathrm{GH}}(X, Y) = \mathrm{diam}\, Y$) and Example 2.8
  ($d_{\mathrm{GH}}(\Delta_1, \Delta_2) = 1 / 2$). Formalized as
  `ghDistReal_dilatedSpace_unitSimplex_eq_half`
  ($d_{\mathrm{GH}}(X, \lambda \Delta_m) = \lambda / 2$).
- Corollary 4.5 (, line 491) states $d_{\mathrm{GH}}(X, S^n(R)) = R$ for the
  intrinsic-metric sphere $S^n(R)$ of diameter $\pi R$, omitting the factor $\pi / 2$. Formalized
  as `ghDistReal_intrinsicSphere_eq_pi_mul_div_two` ($d_{\mathrm{GH}}(X, S^n(R)) = \pi R / 2$).
-/

@[expose] public section

open scoped Cardinal ENNReal NNReal Topology

universe u v

namespace Papers.arxiv_2203_04030

open Metric TopologicalSpace

/-! ### Single-Distance Metric Space $\Delta_m$ -/

/-- The single-distance metric space $\Delta_I$ on an index type `I`, in which all distinct
elements lie at distance `1`. -/
@[ext]
structure UnitSimplex (I : Type u) : Type u where
  /-- The underlying index element. -/
  val : I

namespace UnitSimplex

/-- Canonical wrapper sending `i : I` to `UnitSimplex I`. -/
def ofVal {I : Type u} (i : I) : UnitSimplex I := ⟨i⟩

/-- Equational unfolding of `UnitSimplex.ofVal`. -/
theorem ofVal_def {I : Type u} (i : I) : ofVal i = ⟨i⟩ := rfl

@[simp, grind =]
theorem ofVal_val {I : Type u} (i : I) : (ofVal i).val = i := rfl

@[simp, grind =]
theorem val_ofVal {I : Type u} (x : UnitSimplex I) : ofVal x.val = x := rfl

/-- Canonical bijection `UnitSimplex I ≃ I`. -/
def equivVal (I : Type u) : UnitSimplex I ≃ I :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equivVal_apply {I : Type u} (x : UnitSimplex I) : equivVal I x = x.val := rfl

@[simp, grind =]
theorem equivVal_symm_apply {I : Type u} (i : I) : (equivVal I).symm i = ofVal i := rfl

/-- Cardinality `#(UnitSimplex I) = #I`. -/
@[simp]
theorem card_eq (I : Type u) : #(UnitSimplex I) = #I :=
  Cardinal.mk_congr (equivVal I)

instance instNonempty {I : Type u} [Nonempty I] : Nonempty (UnitSimplex I) :=
  (equivVal I).nonempty

instance instInhabited {I : Type u} [Inhabited I] : Inhabited (UnitSimplex I) :=
  ⟨⟨default⟩⟩

instance instSubsingleton {I : Type u} [Subsingleton I] : Subsingleton (UnitSimplex I) :=
  (equivVal I).subsingleton

instance instNontrivial {I : Type u} [Nontrivial I] : Nontrivial (UnitSimplex I) :=
  (equivVal I).nontrivial

instance instFinite {I : Type u} [Finite I] : Finite (UnitSimplex I) :=
  Finite.of_equiv I (equivVal I).symm

/-- Auxiliary distance function on `UnitSimplex I`: `0` on the diagonal and `1` off-diagonal. -/
noncomputable def unitSimplexDist {I : Type u} (a b : UnitSimplex I) : ℝ :=
  by classical exact if a = b then 0 else 1

/-- Auxiliary extended distance function on `UnitSimplex I`: `0` on the diagonal and `1`
off-diagonal. -/
noncomputable def unitSimplexEDist {I : Type u} (a b : UnitSimplex I) : ℝ≥0∞ :=
  by classical exact if a = b then 0 else 1

/-- Discrete single-distance `MetricSpace` structure on `UnitSimplex I`, where distinct points
have distance `1`. -/
noncomputable instance instMetricSpace (I : Type u) : MetricSpace (UnitSimplex I) where
  dist := unitSimplexDist
  edist := unitSimplexEDist
  dist_self a := by unfold unitSimplexDist; split_ifs with h <;> simp_all
  dist_comm a b := by
    unfold unitSimplexDist
    split_ifs with h1 h2 h3 <;> simp_all [eq_comm]
  dist_triangle a b c := by
    unfold unitSimplexDist
    split_ifs <;> norm_num; simp_all
  edist_dist a b := by
    unfold unitSimplexDist unitSimplexEDist
    split_ifs <;> simp_all
  eq_of_dist_eq_zero {a b} h := by
    unfold unitSimplexDist at h
    split_ifs at h with hab
    · exact hab
    · norm_num at h

/-- `UnitSimplex I` is bounded with diameter at most `1`. -/
instance instBoundedSpace (I : Type u) : BoundedSpace (UnitSimplex I) where
  bounded_univ := by
    refine isBounded_iff.mpr ⟨1, fun a _ b _ ↦ ?_⟩
    change unitSimplexDist a b ≤ 1
    unfold unitSimplexDist
    split_ifs <;> norm_num

/-- Distance formula on `UnitSimplex I`. -/
theorem dist_eq {I : Type u} [DecidableEq (UnitSimplex I)] (a b : UnitSimplex I) :
    dist a b = if a = b then 0 else 1 := by
  change unitSimplexDist a b = if a = b then 0 else 1
  unfold unitSimplexDist
  split_ifs <;> simp_all

/-- Distinct elements of `UnitSimplex I` have distance `1`. -/
@[simp]
theorem dist_of_ne {I : Type u} {a b : UnitSimplex I} (hab : a ≠ b) : dist a b = 1 := by
  change unitSimplexDist a b = 1
  unfold unitSimplexDist
  split_ifs
  · contradiction
  · rfl

/-- Distinct elements of `UnitSimplex I` have extended distance `1`. -/
@[simp]
theorem edist_of_ne {I : Type u} {a b : UnitSimplex I} (hab : a ≠ b) : edist a b = 1 := by
  change unitSimplexEDist a b = 1
  unfold unitSimplexEDist
  split_ifs
  · contradiction
  · rfl

/-- Extended diameter of `UnitSimplex I` equals `1` whenever `I` has at least two elements. -/
@[simp]
theorem ediam_univ_of_nontrivial (I : Type u) [Nontrivial I] :
    ediam (Set.univ : Set (UnitSimplex I)) = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (UnitSimplex I)
  refine le_antisymm (ediam_le fun x _ y _ ↦ ?_) ?_
  · by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
  · rw [← edist_of_ne hab]
    exact edist_le_ediam_of_mem (Set.mem_univ a) (Set.mem_univ b)

/-- Real diameter of `UnitSimplex I` equals `1` whenever `I` has at least two elements. -/
@[simp]
theorem diam_univ_of_nontrivial (I : Type u) [Nontrivial I] :
    diam (Set.univ : Set (UnitSimplex I)) = 1 := by
  rw [diam, ediam_univ_of_nontrivial, ENNReal.toReal_one]

end UnitSimplex

/-- When `r ≠ 0` and `X` is a nontrivial metric space, `DilatedSpace r X` is nontrivial. -/
instance DilatedSpace.instNontrivial {r : ℝ≥0} {X : Type u} [MetricSpace X] [Nontrivial X]
    [NeZero r] : Nontrivial (DilatedSpace r X) :=
  (DilatedSpace.equiv r X).symm.injective.nontrivial

/-- Real diameter of the dilated simplex $\lambda \Delta_I$ equals $\lambda$ when $\# I \ge 2$. -/
theorem diam_dilatedSpace_unitSimplex (r : ℝ≥0) (I : Type u) [Nontrivial I] :
    diam (Set.univ : Set (DilatedSpace r (UnitSimplex I))) = (r : ℝ) := by
  rw [DilatedSpace.diam_univ, UnitSimplex.diam_univ_of_nontrivial, mul_one]

/-- Distinct points of the dilated simplex $\lambda \Delta_I$ ($\lambda > 0$) lie at distance
$\lambda$. -/
theorem dist_dilatedSpace_unitSimplex_of_ne (r : ℝ≥0) [NeZero r] {I : Type u}
    {a b : DilatedSpace r (UnitSimplex I)} (hab : a ≠ b) : dist a b = (r : ℝ) := by
  let e := DilatedSpace.equiv r (UnitSimplex I)
  have hxy : e a ≠ e b := fun h ↦ hab (e.injective h)
  have ha : DilatedSpace.mkOf r (e a) = a := e.symm_apply_apply a
  have hb : DilatedSpace.mkOf r (e b) = b := e.symm_apply_apply b
  rw [← ha, ← hb, DilatedSpace.dist_mkOf, UnitSimplex.dist_of_ne hxy, mul_one]

/-! ### Partitions into Subsets of Strictly Smaller Diameter -/

section SmallerDiamPartitions

/-- An indexed partition `D : I → Set X` of a pseudometric space `X` has *strictly smaller
diameters* if there exists $\varepsilon > 0$ such that $\mathrm{diam}(D_i) \le \mathrm{diam}(X) -
\varepsilon$ for every $i \in I$. -/
def IsSmallerDiamPartition {I X : Type*} [PseudoMetricSpace X] (D : I → Set X) : Prop :=
  Nonempty (IndexedPartition D) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : I, diam (D i) ≤ diam (Set.univ : Set X) - ε

/-- Equational unfolding of `IsSmallerDiamPartition`. -/
theorem isSmallerDiamPartition_def {I X : Type*} [PseudoMetricSpace X] (D : I → Set X) :
    IsSmallerDiamPartition D =
      (Nonempty (IndexedPartition D) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ i : I, diam (D i) ≤ diam (Set.univ : Set X) - ε) :=
  rfl

@[simp, grind =]
theorem isSmallerDiamPartition_iff {I X : Type*} [PseudoMetricSpace X] {D : I → Set X} :
    IsSmallerDiamPartition D ↔
      Nonempty (IndexedPartition D) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ i : I, diam (D i) ≤ diam (Set.univ : Set X) - ε :=
  Iff.rfl

/-- A pseudometric space `X : Type u` admits a partition of cardinality `m : Cardinal.{u}` into
subsets of strictly smaller diameter. -/
def HasSmallerDiamPartition (X : Type u) [PseudoMetricSpace X] (m : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (D : I → Set X), IsSmallerDiamPartition D ∧ #I = m

/-- Equational unfolding of `HasSmallerDiamPartition`. -/
theorem hasSmallerDiamPartition_def (X : Type u) [PseudoMetricSpace X] (m : Cardinal.{u}) :
    HasSmallerDiamPartition X m =
      ∃ (I : Type u) (D : I → Set X), IsSmallerDiamPartition D ∧ #I = m :=
  rfl

@[simp, grind =]
theorem hasSmallerDiamPartition_iff {X : Type u} [PseudoMetricSpace X] {m : Cardinal.{u}} :
    HasSmallerDiamPartition X m ↔
      ∃ (I : Type u) (D : I → Set X), IsSmallerDiamPartition D ∧ #I = m :=
  Iff.rfl

/-- Any nonempty indexed partition into subsets of strictly smaller diameter forces
`0 < diam (Set.univ : Set X)`. -/
theorem IsSmallerDiamPartition.diam_univ_pos {I X : Type*} [PseudoMetricSpace X] [Nonempty I]
    {D : I → Set X} (hD : IsSmallerDiamPartition D) :
    0 < diam (Set.univ : Set X) := by
  obtain ⟨_, ε, hε, hle⟩ := hD
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have h1 := hle i₀
  have h2 : 0 ≤ diam (D i₀) := diam_nonneg
  linarith

/-- Any partition of a nonempty space into subsets of strictly smaller diameter has cardinality at
least `2`. -/
theorem HasSmallerDiamPartition.two_le {X : Type u} [PseudoMetricSpace X] [Nonempty X]
    {m : Cardinal.{u}} (hm : HasSmallerDiamPartition X m) : 2 ≤ m := by
  obtain ⟨I, D, ⟨⟨hpart⟩, ε, hε, hle⟩, rfl⟩ := hm
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Nonempty I := ⟨hpart.index x₀⟩
  rcases subsingleton_or_nontrivial I with hsub | hnt
  · let i₀ := hpart.index x₀
    have huniv : D i₀ = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
      rw [Subsingleton.elim i₀ (hpart.index x)]
      exact hpart.mem_index x
    have h1 := hle i₀
    rw [huniv] at h1
    linarith
  · exact Cardinal.two_le_iff.mpr (exists_pair_ne I)

private lemma exists_superset_mk_eq {X : Type u} (S₀ : Set X) {m : Cardinal.{u}}
    (hS₀m : #S₀ ≤ m) (hmX : m ≤ #X) :
    ∃ S : Set X, S₀ ⊆ S ∧ #S = m := by
  classical
  rcases hS₀m.eq_or_lt with h_eq | h_lt
  · exact ⟨S₀, Set.Subset.rfl, h_eq⟩
  have hsum : #S₀ + #(S₀ᶜ : Set X) = #X := Cardinal.mk_sum_compl S₀
  rcases lt_or_ge m Cardinal.aleph0 with hfin | hinf
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hfin
    obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (h_lt.trans hfin)
    have hkn : k < n := Nat.cast_lt.mp (hk ▸ h_lt)
    have hnk_le : ((n - k : ℕ) : Cardinal.{u}) ≤ #(S₀ᶜ : Set X) := by
      by_contra hnot
      have hlt_c : #(S₀ᶜ : Set X) < ((n - k : ℕ) : Cardinal.{u}) := lt_of_not_ge hnot
      obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp
        (hlt_c.trans (Cardinal.lt_aleph0.mpr ⟨n - k, rfl⟩))
      have hr_lt : r < n - k := Nat.cast_lt.mp (hr ▸ hlt_c)
      have hkr_lt : k + r < n := by omega
      have hX_lt : #X < (n : Cardinal.{u}) := by
        rw [← hsum, hk, hr]
        exact_mod_cast hkr_lt
      exact not_lt_of_ge hmX hX_lt
    obtain ⟨T, hTS, hT⟩ := Cardinal.le_mk_iff_exists_subset.mp hnk_le
    have hdisj : Disjoint S₀ T := Set.disjoint_left.mpr fun x hxS hxT ↦ hTS hxT hxS
    refine ⟨S₀ ∪ T, Set.subset_union_left, ?_⟩
    rw [Cardinal.mk_union_of_disjoint hdisj, hk, hT]
    exact_mod_cast Nat.add_sub_of_le hkn.le
  · have hm_compl : m ≤ #(S₀ᶜ : Set X) := by
      by_contra hnot
      have hlt_c : #(S₀ᶜ : Set X) < m := lt_of_not_ge hnot
      have hX_lt : #X < m := by
        rw [← hsum]
        exact Cardinal.add_lt_of_lt hinf h_lt hlt_c
      exact not_lt_of_ge hmX hX_lt
    obtain ⟨T, hTS, hT⟩ := Cardinal.le_mk_iff_exists_subset.mp hm_compl
    have hdisj : Disjoint S₀ T := Set.disjoint_left.mpr fun x hxS hxT ↦ hTS hxT hxS
    refine ⟨S₀ ∪ T, Set.subset_union_left, ?_⟩
    rw [Cardinal.mk_union_of_disjoint hdisj, hT, Cardinal.add_eq_right hinf h_lt.le]

/-- Any indexed partition `D : K → Set X` with `#K ≤ m ≤ #X` can be refined to an indexed
partition `E : J → Set X` of cardinality `#J = m` whose blocks are subsets of blocks of `D`. -/
theorem exists_indexedPartition_card_of_le {K X : Type u} {D : K → Set X}
    (hD : IndexedPartition D) {m : Cardinal.{u}} (hKm : #K ≤ m) (hmX : m ≤ #X) :
    ∃ (J : Type u) (E : J → Set X),
      Nonempty (IndexedPartition E) ∧ #J = m ∧ ∀ j : J, ∃ k : K, E j ⊆ D k := by
  classical
  let rep : K → X := fun k ↦ hD.some k
  have hrep_inj : Function.Injective rep := fun k₁ k₂ h ↦ by
    have hm : rep k₁ ∈ D k₂ := by rw [h]; exact hD.some_mem k₂
    exact hD.eq_of_mem (hD.some_mem k₁) hm
  let S₀ : Set X := Set.range rep
  have hS₀_card : #S₀ = #K := Cardinal.mk_range_eq rep hrep_inj
  obtain ⟨S, hS₀S, hS_card⟩ := exists_superset_mk_eq S₀ (hS₀_card.le.trans hKm) hmX
  let E : S → Set X := fun s ↦
    if hs : (s : X) ∈ S₀ then D (Classical.choose hs) \ (S \ {(s : X)}) else {(s : X)}
  have hE_mem_self : ∀ s : S, (s : X) ∈ E s := by
    intro s
    dsimp only [E]
    split_ifs with hs
    · refine ⟨?_, fun hmem ↦ hmem.2 rfl⟩
      have hspec : rep (Classical.choose hs) = (s : X) := Classical.choose_spec hs
      have hmem : rep (Classical.choose hs) ∈ D (Classical.choose hs) := hD.some_mem _
      rwa [hspec] at hmem
    · exact Set.mem_singleton _
  have hE_disj : ∀ s₁ s₂ : S, s₁ ≠ s₂ → Disjoint (E s₁) (E s₂) := by
    intro s₁ s₂ hsne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [E] at hx₁ hx₂
    split_ifs at hx₁ hx₂ with hs₁ hs₂
    · have hk_eq : Classical.choose hs₁ = Classical.choose hs₂ :=
        hD.eq_of_mem hx₁.1 hx₂.1
      have hval_eq : (s₁ : X) = (s₂ : X) :=
        (Classical.choose_spec hs₁).symm.trans
          ((congrArg rep hk_eq).trans (Classical.choose_spec hs₂))
      exact hsne (Subtype.ext hval_eq)
    · have hx2_eq : x = (s₂ : X) := Set.mem_singleton_iff.mp hx₂
      subst hx2_eq
      exact hx₁.2 ⟨s₂.2, fun h ↦ hsne (Subtype.ext (Set.mem_singleton_iff.mp h).symm)⟩
    · have hx1_eq : x = (s₁ : X) := Set.mem_singleton_iff.mp hx₁
      subst hx1_eq
      exact hx₂.2 ⟨s₁.2, fun h ↦ hsne (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
    · have hx1_eq : x = (s₁ : X) := Set.mem_singleton_iff.mp hx₁
      have hx2_eq : x = (s₂ : X) := Set.mem_singleton_iff.mp hx₂
      exact hsne (Subtype.ext (hx1_eq.symm.trans hx2_eq))
  have hE_cover : ∀ x : X, ∃ s : S, x ∈ E s := by
    intro x
    by_cases hxS : x ∈ S \ S₀
    · refine ⟨⟨x, hxS.1⟩, ?_⟩
      dsimp only [E]
      rw [dite_eq_right_of_eq_false (eq_false hxS.2)]
      exact Set.mem_singleton x
    · let k := hD.index x
      have hkS₀ : rep k ∈ S₀ := ⟨k, rfl⟩
      let s : S := ⟨rep k, hS₀S hkS₀⟩
      refine ⟨s, ?_⟩
      dsimp only [E]
      rw [dite_eq_left_of_eq_true (eq_true hkS₀)]
      have hchoose : Classical.choose hkS₀ = k := hrep_inj (Classical.choose_spec hkS₀)
      rw [hchoose]
      refine ⟨hD.mem_index x, fun hmem ↦ hmem.2 ?_⟩
      have hxS₀ : x ∈ S₀ := by
        by_contra hxnot
        exact hxS ⟨hmem.1, hxnot⟩
      obtain ⟨k', hk'⟩ := hxS₀
      have hk_eq : k' = k := hD.eq_of_mem (hk' ▸ hD.some_mem k') (hD.mem_index x)
      exact hk'.symm.trans (congrArg rep hk_eq)
  refine ⟨S, E, ⟨IndexedPartition.mk' E hE_disj (fun s ↦ ⟨s, hE_mem_self s⟩) hE_cover⟩, hS_card, ?_⟩
  intro s
  dsimp only [E]
  split_ifs with hs
  · exact ⟨Classical.choose hs, Set.sdiff_subset⟩
  · exact ⟨hD.index (s : X), Set.singleton_subset_iff.mpr (hD.mem_index (s : X))⟩

/-- Monotonicity of `HasSmallerDiamPartition` in the partition cardinality `m ≤ #X`. -/
theorem HasSmallerDiamPartition.mono_card {X : Type u} [PseudoMetricSpace X] [BoundedSpace X]
    {κ m : Cardinal.{u}} (hκ : HasSmallerDiamPartition X κ) (hκm : κ ≤ m) (hmX : m ≤ #X) :
    HasSmallerDiamPartition X m := by
  obtain ⟨K, D, ⟨⟨hpart⟩, ε, hε, hdiam⟩, rfl⟩ := hκ
  obtain ⟨J, E, ⟨hE⟩, hJ, hsub⟩ := exists_indexedPartition_card_of_le hpart hκm hmX
  refine ⟨J, E, ⟨⟨hE⟩, ε, hε, fun j ↦ ?_⟩, hJ⟩
  obtain ⟨k, hjk⟩ := hsub j
  exact (diam_mono hjk (BoundedSpace.bounded_univ.subset (Set.subset_univ _))).trans (hdiam k)

end SmallerDiamPartitions

/-! ### Generalized Borsuk Criterion via Gromov–Hausdorff Distance (Theorem 3.1) -/

section GeneralizedBorsuk

/-- **Theorem 3.1**: for a bounded metric space `X`, a cardinal `m` with
`2 ≤ m ≤ #X`, an index type `I` of cardinality `#I = m`, and `0 < r < diam X`, `X` admits a
partition into `m` subsets of strictly smaller diameter if and only if
`2 * ghDistReal (DilatedSpace r (UnitSimplex I)) X < diam (Set.univ : Set X)`. -/
theorem hasSmallerDiamPartition_iff_two_mul_ghDistReal_lt {X : Type u} [MetricSpace X]
    [BoundedSpace X] {m : Cardinal.{u}} (hm2 : 2 ≤ m) (hmX : m ≤ #X) {I : Type u} (hI : #I = m)
    {r : ℝ≥0} (hr0 : 0 < (r : ℝ)) (hrX : (r : ℝ) < diam (Set.univ : Set X)) :
    HasSmallerDiamPartition X m ↔
      2 * ghDistReal (DilatedSpace r (UnitSimplex I)) X < diam (Set.univ : Set X) := by
  have : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp
    (lt_of_lt_of_le (by norm_num) (hI ▸ hm2))
  have : Nonempty I := inferInstance
  have : Nonempty X := Cardinal.mk_ne_zero_iff.mp
    (ne_of_gt (lt_of_lt_of_le (by norm_num) (hm2.trans hmX)))
  have : NeZero r := ⟨NNReal.coe_ne_zero.mp hr0.ne'⟩
  constructor
  · rintro ⟨J, D, ⟨⟨hD⟩, ε, hε, hD_diam⟩, hJ⟩
    have : Nontrivial J := Cardinal.one_lt_iff_nontrivial.mp
      (lt_of_lt_of_le (by norm_num) (hJ ▸ hm2))
    have : Nonempty J := inferInstance
    have hcard_eq : #J = #(DilatedSpace r (UnitSimplex I)) := by
      rw [hJ, DilatedSpace.card_eq, UnitSimplex.card_eq, hI]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard_eq
    let DΔ : J → Set (DilatedSpace r (UnitSimplex I)) := fun j ↦ {e j}
    have hDΔ : IndexedPartition DΔ :=
      IndexedPartition.mk' DΔ
        (fun i j hij ↦ Set.disjoint_singleton.mpr fun h ↦ hij (e.injective h))
        (fun j ↦ Set.singleton_nonempty (e j))
        (fun x ↦ ⟨e.symm x, Set.mem_singleton_iff.mpr (e.apply_symm_apply x).symm⟩)
    let R : Set (DilatedSpace r (UnitSimplex I) × X) := ⋃ j : J, DΔ j ×ˢ D j
    have hR_corr : IsCorrespondence R := isCorrespondence_iUnion_prod_of_indexedPartition hDΔ hD
    have hpartDΔ : partitionDiam DΔ = 0 := by
      rw [partitionDiam_eq_iSup_diam]
      simp [DΔ]
    have hpartD : partitionDiam D ≤ diam (Set.univ : Set X) - ε := by
      refine (partitionDiam_le_iff ?_).mpr hD_diam
      obtain ⟨j₀⟩ := ‹Nonempty J›
      exact diam_nonneg.trans (hD_diam j₀)
    have hdist_R : distortion R ≤
        max (diam (Set.univ : Set X) - ε) (max (r : ℝ) (diam (Set.univ : Set X) - (r : ℝ))) := by
      rw [distortion_iUnion_prod_eq_max_offDiag hDΔ hD, hpartDΔ,
        max_eq_right (partitionDiam_nonneg D)]
      refine max_le (hpartD.trans (le_max_left _ _)) ?_
      obtain ⟨j₀, j₁, hj₀₁⟩ := exists_pair_ne J
      have hne : {v : ℝ | ∃ i j : J, i ≠ j ∧
          (v = setSupDist (DΔ i) (DΔ j) - setInfDist (D i) (D j) ∨
           v = setSupDist (D i) (D j) - setInfDist (DΔ i) (DΔ j))}.Nonempty :=
        ⟨_, j₀, j₁, hj₀₁, Or.inl rfl⟩
      refine csSup_le hne fun v ⟨i, j, hij, hv⟩ ↦ ?_
      have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
      have hsupΔ : setSupDist (DΔ i) (DΔ j) = (r : ℝ) := by
        rw [setSupDist_eq_sSup (Set.singleton_nonempty _) (Set.singleton_nonempty _)]
        have hset : {d : ℝ | ∃ a ∈ DΔ i, ∃ b ∈ DΔ j, dist a b = d} = {(r : ℝ)} := by
          ext d
          simp [DΔ, dist_dilatedSpace_unitSimplex_of_ne r heij, eq_comm]
        rw [hset, csSup_singleton]
      have hinfΔ : setInfDist (DΔ i) (DΔ j) = (r : ℝ) := by
        rw [setInfDist_eq_sInf (Set.singleton_nonempty _) (Set.singleton_nonempty _)]
        have hset : {d : ℝ | ∃ a ∈ DΔ i, ∃ b ∈ DΔ j, dist a b = d} = {(r : ℝ)} := by
          ext d
          simp [DΔ, dist_dilatedSpace_unitSimplex_of_ne r heij, eq_comm]
        rw [hset, csInf_singleton]
      rcases hv with rfl | rfl
      · rw [hsupΔ]
        have hle : (r : ℝ) - setInfDist (D i) (D j) ≤ (r : ℝ) :=
          sub_le_self _ (setInfDist_nonneg _ _)
        exact hle.trans (le_max_of_le_right (le_max_left _ _))
      · rw [hinfΔ]
        have hle : setSupDist (D i) (D j) - (r : ℝ) ≤ diam (Set.univ : Set X) - (r : ℝ) :=
          sub_le_sub_right (setSupDist_le_diam_univ _ _) _
        exact hle.trans (le_max_of_le_right (le_max_right _ _))
    have hgh_le : 2 * ghDistReal (DilatedSpace r (UnitSimplex I)) X ≤ distortion R := by
      rw [ghDistReal_eq_half_sInf_distortion]
      have hbdd : BddBelow (distortion '' {S : Set (DilatedSpace r (UnitSimplex I) × X) |
          IsCorrespondence S}) :=
        ⟨0, by rintro _ ⟨S, _, rfl⟩; exact distortion_nonneg S⟩
      have hle := csInf_le hbdd ⟨R, hR_corr, rfl⟩
      linarith
    have hmax_lt : max (diam (Set.univ : Set X) - ε)
        (max (r : ℝ) (diam (Set.univ : Set X) - (r : ℝ))) < diam (Set.univ : Set X) :=
      max_lt (by linarith) (max_lt hrX (by linarith))
    exact (hgh_le.trans hdist_R).trans_lt hmax_lt
  · intro hlt
    rw [ghDistReal_eq_half_sInf_irreducible] at hlt
    have hsInf_lt : sInf (distortion '' {R : Set (DilatedSpace r (UnitSimplex I) × X) |
        IsIrreducibleCorrespondence R}) < diam (Set.univ : Set X) := by linarith
    have hne : (distortion '' {R : Set (DilatedSpace r (UnitSimplex I) × X) |
        IsIrreducibleCorrespondence R}).Nonempty := by
      obtain ⟨R, hR⟩ := exists_isIrreducibleCorrespondence (DilatedSpace r (UnitSimplex I)) X
      exact ⟨distortion R, R, hR, rfl⟩
    have hbdd : BddBelow (distortion '' {R : Set (DilatedSpace r (UnitSimplex I) × X) |
        IsIrreducibleCorrespondence R}) :=
      ⟨0, by rintro _ ⟨S, _, rfl⟩; exact distortion_nonneg S⟩
    obtain ⟨_, ⟨R₀, hR₀_irr, rfl⟩, hR₀_lt⟩ := (csInf_lt_iff hbdd hne).mp hsInf_lt
    let K := irreducibleLeftBlocks R₀
    let DX : K → Set (DilatedSpace r (UnitSimplex I)) := Subtype.val
    let DY : K → Set X := Subtype.val ∘ irreducibleBlockEquiv hR₀_irr
    have hDX : IndexedPartition DX := indexedPartitionIrreducibleLeftBlocks hR₀_irr
    have hDY : IndexedPartition DY := indexedPartitionIrreducibleRightByLeft hR₀_irr
    have hR₀_eq : R₀ = ⋃ k : K, DX k ×ˢ DY k := eq_iUnion_irreducibleLeftBlocks hR₀_irr
    have hK_le_m : #K ≤ m := by
      calc #K = #(irreducibleRightBlocks R₀) :=
            Cardinal.mk_congr (irreducibleBlockEquiv hR₀_irr)
        _ ≤ #(DilatedSpace r (UnitSimplex I)) := card_irreducibleRightBlocks_le R₀
        _ = #I := by rw [DilatedSpace.card_eq, UnitSimplex.card_eq]
        _ = m := hI
    let ε : ℝ := diam (Set.univ : Set X) - distortion R₀
    have hε : 0 < ε := sub_pos.mpr hR₀_lt
    have hpart_bound : partitionDiam DY ≤ diam (Set.univ : Set X) - ε := by
      have hle := partitionDiam_right_le_distortion_iUnion_prod hDX hDY
      rw [← hR₀_eq] at hle
      have heq : diam (Set.univ : Set X) - ε = distortion R₀ := by dsimp [ε]; ring
      rwa [heq]
    have hK_has : HasSmallerDiamPartition X #K :=
      ⟨K, DY, ⟨⟨hDY⟩, ε, hε, fun k ↦ (diam_le_partitionDiam DY k).trans hpart_bound⟩, rfl⟩
    exact hK_has.mono_card hK_le_m hmX

/-- **Theorem 3.1 (, equality case)**: if `X` cannot be partitioned into `m`
subsets of strictly smaller diameter (`2 ≤ m ≤ #X`, `0 < r < diam X`), then
`2 * ghDistReal (DilatedSpace r (UnitSimplex I)) X = diam (Set.univ : Set X)`. -/
theorem two_mul_ghDistReal_unitSimplex_eq_diam_of_not_hasSmallerDiamPartition {X : Type u}
    [MetricSpace X] [BoundedSpace X] {m : Cardinal.{u}} (hm2 : 2 ≤ m) (hmX : m ≤ #X) {I : Type u}
    (hI : #I = m) {r : ℝ≥0} (hr0 : 0 < (r : ℝ)) (hrX : (r : ℝ) < diam (Set.univ : Set X))
    (hnot : ¬ HasSmallerDiamPartition X m) :
    2 * ghDistReal (DilatedSpace r (UnitSimplex I)) X = diam (Set.univ : Set X) := by
  have : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp
    (lt_of_lt_of_le (by norm_num) (hI ▸ hm2))
  have : Nonempty I := inferInstance
  have : Nonempty X := Cardinal.mk_ne_zero_iff.mp
    (ne_of_gt (lt_of_lt_of_le (by norm_num) (hm2.trans hmX)))
  have hle : 2 * ghDistReal (DilatedSpace r (UnitSimplex I)) X ≤ diam (Set.univ : Set X) := by
    have h1 := realizationEGHDist_toReal_le_half_max_diam (DilatedSpace r (UnitSimplex I)) X
    rw [← ghDistReal_def, diam_dilatedSpace_unitSimplex, max_eq_right hrX.le] at h1
    linarith
  have hnot_lt : ¬ (2 * ghDistReal (DilatedSpace r (UnitSimplex I)) X < diam (Set.univ : Set X)) :=
    fun hlt ↦ hnot ((hasSmallerDiamPartition_iff_two_mul_ghDistReal_lt hm2 hmX hI hr0 hrX).mpr hlt)
  exact le_antisymm hle (le_of_not_gt hnot_lt)

end GeneralizedBorsuk

/-! ### Borsuk Number $\beta(X)$ -/

section BorsukNumber

/-- The *Borsuk number* $\beta(X)$ of a bounded metric space `X` (`#X ≥ 2`), defined as the
infimum of cardinalities of partitions of `X` into subsets of strictly smaller diameter. -/
noncomputable def borsukNumber (X : Type u) [PseudoMetricSpace X] : Cardinal.{u} :=
  sInf {m : Cardinal.{u} | HasSmallerDiamPartition X m}

/-- Equational unfolding of `borsukNumber`. -/
theorem borsukNumber_def (X : Type u) [PseudoMetricSpace X] :
    borsukNumber X = sInf {m : Cardinal.{u} | HasSmallerDiamPartition X m} :=
  rfl

/-- Every bounded nontrivial metric space admits a partition of cardinality `#X` into subsets of
strictly smaller diameter (namely, the partition into singletons). -/
theorem hasSmallerDiamPartition_card (X : Type u) [MetricSpace X] [BoundedSpace X] [Nontrivial X] :
    HasSmallerDiamPartition X #X := by
  obtain ⟨x₀, x₁, hxne⟩ := exists_pair_ne X
  have hdiam_pos : 0 < diam (Set.univ : Set X) :=
    (dist_pos.mpr hxne).trans_le
      (dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x₀) (Set.mem_univ x₁))
  let D : X → Set X := fun x ↦ {x}
  have hD : IndexedPartition D :=
    IndexedPartition.mk' D
      (fun a b hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a ↦ Set.singleton_nonempty a)
      (fun a ↦ ⟨a, Set.mem_singleton a⟩)
  refine ⟨X, D, ⟨⟨hD⟩, diam (Set.univ : Set X), hdiam_pos, fun x ↦ ?_⟩, rfl⟩
  simp [D]

/-- For every bounded metric space `X` with `#X ≥ 2`, $\beta(X) \le \# X$. -/
theorem borsukNumber_le_card (X : Type u) [MetricSpace X] [BoundedSpace X] [Nontrivial X] :
    borsukNumber X ≤ #X :=
  csInf_le (OrderBot.bddBelow _) (hasSmallerDiamPartition_card X)

/-- `borsukNumber X` is attained by an actual partition of `X` into subsets of strictly smaller
diameter. -/
theorem hasSmallerDiamPartition_borsukNumber (X : Type u) [MetricSpace X] [BoundedSpace X]
    [Nontrivial X] : HasSmallerDiamPartition X (borsukNumber X) :=
  csInf_mem (s := {m : Cardinal.{u} | HasSmallerDiamPartition X m})
    ⟨#X, hasSmallerDiamPartition_card X⟩

/-- For every bounded metric space `X` with `#X ≥ 2`, $2 \le \beta(X)$. -/
theorem two_le_borsukNumber (X : Type u) [MetricSpace X] [BoundedSpace X] [Nontrivial X] :
    2 ≤ borsukNumber X :=
  (hasSmallerDiamPartition_borsukNumber X).two_le

/-- No partition of cardinality `m < borsukNumber X` can divide `X` into subsets of strictly
smaller diameter. -/
theorem not_hasSmallerDiamPartition_of_lt_borsukNumber {X : Type u} [PseudoMetricSpace X]
    {m : Cardinal.{u}} (hm : m < borsukNumber X) : ¬ HasSmallerDiamPartition X m :=
  notMem_of_lt_csInf hm (OrderBot.bddBelow _)

/-- If `X` admits a partition of cardinality `m` into subsets of strictly smaller diameter, then
`borsukNumber X ≤ m`. -/
theorem borsukNumber_le_of_hasSmallerDiamPartition {X : Type u} [PseudoMetricSpace X]
    {m : Cardinal.{u}} (hm : HasSmallerDiamPartition X m) : borsukNumber X ≤ m :=
  csInf_le (OrderBot.bddBelow _) hm

/-- The Borsuk number of the single-distance space $\Delta_I$ (`#I ≥ 2`) equals `#I`. -/
@[simp]
theorem borsukNumber_unitSimplex (I : Type u) [Nontrivial I] :
    borsukNumber (UnitSimplex I) = #I := by
  refine le_antisymm ?_ ?_
  · calc borsukNumber (UnitSimplex I) ≤ #(UnitSimplex I) := borsukNumber_le_card (UnitSimplex I)
      _ = #I := UnitSimplex.card_eq I
  · by_contra! hlt
    obtain ⟨J, D, ⟨⟨hD⟩, ε, hε, hle⟩, hJ⟩ := hasSmallerDiamPartition_borsukNumber (UnitSimplex I)
    have hJ_lt : #J < #(UnitSimplex I) := hJ.trans_lt (hlt.trans_eq (UnitSimplex.card_eq I).symm)
    have hnot_inj : ¬ Function.Injective hD.index := fun hinj ↦
      not_lt_of_ge (Cardinal.mk_le_of_injective hinj) hJ_lt
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hidx, hab⟩ := hnot_inj
    let j : J := hD.index a
    have ha : a ∈ D j := hD.mem_index a
    have hb : b ∈ D j := by dsimp only [j]; rw [hidx]; exact hD.mem_index b
    have hdiam_ge : 1 ≤ diam (D j) := by
      rw [← UnitSimplex.dist_of_ne hab]
      exact dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) ha hb
    have h1 := hle j
    rw [UnitSimplex.diam_univ_of_nontrivial] at h1
    linarith

/-- The Borsuk number of $\lambda \Delta_I$ ($\lambda > 0$, `#I ≥ 2`) equals `#I`. -/
@[simp]
theorem borsukNumber_dilatedSpace_unitSimplex (r : ℝ≥0) [NeZero r] (I : Type u) [Nontrivial I] :
    borsukNumber (DilatedSpace r (UnitSimplex I)) = #I := by
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne r))
  refine le_antisymm ?_ ?_
  · calc borsukNumber (DilatedSpace r (UnitSimplex I))
        ≤ #(DilatedSpace r (UnitSimplex I)) := borsukNumber_le_card _
      _ = #I := by rw [DilatedSpace.card_eq, UnitSimplex.card_eq]
  · by_contra! hlt
    obtain ⟨J, D, ⟨⟨hD⟩, ε, hε, hle⟩, hJ⟩ :=
      hasSmallerDiamPartition_borsukNumber (DilatedSpace r (UnitSimplex I))
    have hJ_lt : #J < #(DilatedSpace r (UnitSimplex I)) := by
      rw [DilatedSpace.card_eq, UnitSimplex.card_eq]
      exact hJ.trans_lt hlt
    have hnot_inj : ¬ Function.Injective hD.index := fun hinj ↦
      not_lt_of_ge (Cardinal.mk_le_of_injective hinj) hJ_lt
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hidx, hab⟩ := hnot_inj
    let j : J := hD.index a
    have ha : a ∈ D j := hD.mem_index a
    have hb : b ∈ D j := by dsimp only [j]; rw [hidx]; exact hD.mem_index b
    have hdiam_ge : (r : ℝ) ≤ diam (D j) := by
      rw [← dist_dilatedSpace_unitSimplex_of_ne r hab]
      exact dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) ha hb
    have h1 := hle j
    rw [diam_dilatedSpace_unitSimplex] at h1
    linarith

end BorsukNumber

/-! ### Main Theorem and Corollaries (Section 4) -/

section MainResults

/-- **Theorem 4.1**: let `X : Type u` and `Y : Type v` be
nonempty bounded metric spaces with `#X < β(Y)` (up to universe lift) and `diam X ≤ diam Y`. Then
`2 * ghDistReal X Y = diam (Set.univ : Set Y)`. -/
theorem two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber {X : Type u} {Y : Type v}
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nontrivial Y]
    (hcard : Cardinal.lift.{v} #X < Cardinal.lift.{u} (borsukNumber Y))
    (hdiam : diam (Set.univ : Set X) ≤ diam (Set.univ : Set Y)) :
    2 * ghDistReal X Y = diam (Set.univ : Set Y) := by
  have hub : 2 * ghDistReal X Y ≤ diam (Set.univ : Set Y) := by
    have h1 := realizationEGHDist_toReal_le_half_max_diam X Y
    rw [← ghDistReal_def, max_eq_right hdiam] at h1
    linarith
  have hlb : diam (Set.univ : Set Y) ≤ 2 * ghDistReal X Y := by
    rw [ghDistReal_eq_half_sInf_irreducible]
    have hne : (distortion '' {R : Set (X × Y) | IsIrreducibleCorrespondence R}).Nonempty := by
      obtain ⟨R, hR⟩ := exists_isIrreducibleCorrespondence X Y
      exact ⟨distortion R, R, hR, rfl⟩
    have hle_sInf : diam (Set.univ : Set Y) ≤
        sInf (distortion '' {R : Set (X × Y) | IsIrreducibleCorrespondence R}) := by
      refine le_csInf hne ?_
      rintro _ ⟨R, hR_irr, rfl⟩
      let K := irreducibleLeftBlocks R
      let DX : K → Set X := Subtype.val
      let DY : K → Set Y := Subtype.val ∘ irreducibleBlockEquiv hR_irr
      have hDX : IndexedPartition DX := indexedPartitionIrreducibleLeftBlocks hR_irr
      have hDY : IndexedPartition DY := indexedPartitionIrreducibleRightByLeft hR_irr
      have hR_eq : R = ⋃ k : K, DX k ×ˢ DY k := eq_iUnion_irreducibleLeftBlocks hR_irr
      let repY : K → Y := fun k ↦ hDY.some k
      have hrepY_inj : Function.Injective repY := fun k₁ k₂ h ↦ by
        have hm : repY k₁ ∈ DY k₂ := by rw [h]; exact hDY.some_mem k₂
        exact hDY.eq_of_mem (hDY.some_mem k₁) hm
      let K' : Set Y := Set.range repY
      let eK : K ≃ K' := Equiv.ofInjective repY hrepY_inj
      let DY' : K' → Set Y := fun k' ↦ DY (eK.symm k')
      have hDY' : IndexedPartition DY' :=
        IndexedPartition.mk' DY'
          (fun a b hab ↦ Set.disjoint_left.mpr fun y hya hyb ↦
            hab (eK.symm.injective (hDY.eq_of_mem hya hyb)))
          (fun a ↦ ⟨hDY.some (eK.symm a), hDY.some_mem (eK.symm a)⟩)
          (fun y ↦ ⟨eK (hDY.index y), by
            dsimp only [DY']
            rw [Equiv.symm_apply_apply]
            exact hDY.mem_index y⟩)
      have hK'_lt : #K' < borsukNumber Y := by
        have h1 : Cardinal.lift.{u} #K' = Cardinal.lift.{u} #(irreducibleRightBlocks R) :=
          congrArg Cardinal.lift.{u}
            (Cardinal.mk_congr (eK.symm.trans (irreducibleBlockEquiv hR_irr)))
        have h2 : Cardinal.lift.{u} #K' ≤ Cardinal.lift.{v} #X :=
          h1 ▸ card_lift_irreducibleRightBlocks_le R
        exact Cardinal.lift_lt.{v, u}.mp (h2.trans_lt hcard)
      have hnot_small : ¬ IsSmallerDiamPartition DY' := fun hsm ↦
        not_hasSmallerDiamPartition_of_lt_borsukNumber hK'_lt ⟨K', DY', hsm, rfl⟩
      rw [isSmallerDiamPartition_iff] at hnot_small
      push Not at hnot_small
      have hpart_eq : partitionDiam DY = diam (Set.univ : Set Y) := by
        refine le_antisymm (partitionDiam_le_diam_univ DY) ?_
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨k', hk'⟩ := hnot_small ⟨hDY'⟩ ε hε
        linarith [diam_le_partitionDiam DY (eK.symm k')]
      have hle_dist := partitionDiam_right_le_distortion_iUnion_prod hDX hDY
      rw [← hR_eq, hpart_eq] at hle_dist
      exact hle_dist
    linarith
  exact le_antisymm hub hlb

/-- Same-universe specialization of `two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber`. -/
theorem two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber_sameUniv {X Y : Type u}
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nontrivial Y]
    (hcard : #X < borsukNumber Y) (hdiam : diam (Set.univ : Set X) ≤ diam (Set.univ : Set Y)) :
    2 * ghDistReal X Y = diam (Set.univ : Set Y) :=
  two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber (Cardinal.lift_lt.mpr hcard) hdiam

/-- **Corollary 4.2**: for any nonempty bounded metric space `X`, any
`r : ℝ≥0` with `diam X ≤ r`, and any index type `I` with `#X < #I`, we have
`ghDistReal X (DilatedSpace r (UnitSimplex I)) = r / 2`. -/
theorem ghDistReal_dilatedSpace_unitSimplex_eq_half {X : Type u} {I : Type v}
    [MetricSpace X] [BoundedSpace X] [Nonempty X]
    (hcard : Cardinal.lift.{v} #X < Cardinal.lift.{u} #I)
    {r : ℝ≥0} (hdiam : diam (Set.univ : Set X) ≤ (r : ℝ)) :
    ghDistReal X (DilatedSpace r (UnitSimplex I)) = (r : ℝ) / 2 := by
  have hI_gt_one : (1 : Cardinal.{v}) < #I := by
    have h1 : (1 : Cardinal.{max u v}) ≤ Cardinal.lift.{v} #X :=
      Cardinal.one_le_iff_ne_zero.mpr (by simp [Cardinal.mk_ne_zero])
    exact Cardinal.lift_lt.{v, u}.mp (by simpa using h1.trans_lt hcard)
  have : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp hI_gt_one
  rcases eq_or_ne r 0 with rfl | hr_ne
  · have hX_diam : diam (Set.univ : Set X) = 0 := le_antisymm (by simpa using hdiam) diam_nonneg
    have hle := realizationEGHDist_toReal_le_half_max_diam X (DilatedSpace 0 (UnitSimplex I))
    rw [← ghDistReal_def, diam_dilatedSpace_unitSimplex, hX_diam] at hle
    simp only [NNReal.coe_zero, max_self, zero_div] at hle ⊢
    exact le_antisymm hle (ghDistReal_nonneg _ _)
  · have : NeZero r := ⟨hr_ne⟩
    have h2 := two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber
      (X := X) (Y := DilatedSpace r (UnitSimplex I))
      (by rwa [borsukNumber_dilatedSpace_unitSimplex])
      (by rwa [diam_dilatedSpace_unitSimplex])
    rw [diam_dilatedSpace_unitSimplex] at h2
    linarith

/-- Doubling form of Corollary 4.2:
`2 * ghDistReal X (DilatedSpace r (UnitSimplex I)) = (r : ℝ)`. -/
theorem two_mul_ghDistReal_dilatedSpace_unitSimplex_eq {X : Type u} {I : Type v}
    [MetricSpace X] [BoundedSpace X] [Nonempty X]
    (hcard : Cardinal.lift.{v} #X < Cardinal.lift.{u} #I)
    {r : ℝ≥0} (hdiam : diam (Set.univ : Set X) ≤ (r : ℝ)) :
    2 * ghDistReal X (DilatedSpace r (UnitSimplex I)) = (r : ℝ) := by
  rw [ghDistReal_dilatedSpace_unitSimplex_eq_half hcard hdiam]
  ring

/-- **Section 4, line 482**: if a nontrivial metric space `X` is a $\mathrm{dLS}_n$-space, then its
Borsuk number satisfies $\beta(X) > n$. -/
theorem natCast_lt_borsukNumber_of_isDLSSpace {X : Type u} [MetricSpace X] [Nontrivial X]
    {n : ℕ} (hX : IsDLSSpace n X) :
    (n : Cardinal.{u}) < borsukNumber X := by
  have : BoundedSpace X := hX.boundedSpace
  by_contra! hle
  obtain ⟨I, D, ⟨⟨hD⟩, ε, hε, hD_diam⟩, hI⟩ := hasSmallerDiamPartition_borsukNumber X
  have hI_le : #I ≤ (n : Cardinal.{u}) := hI.le.trans hle
  let C : I → Set X := fun i ↦ closure (D i)
  have hC_closed : ∀ i : I, IsClosed (C i) := fun _ ↦ isClosed_closure
  have hC_univ : (⋃ i : I, C i) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
    exact Set.mem_iUnion.2 ⟨hD.index x, subset_closure (hD.mem_index x)⟩
  obtain ⟨i, x, hx, x', hx', hdist⟩ := hX.2 I C hI_le hC_closed hC_univ
  have hdiam_C : diam (C i) = diam (D i) := Metric.diam_closure (s := D i)
  have hle_diam : dist x x' ≤ diam (C i) :=
    dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) hx hx'
  have h1 := hD_diam i
  linarith

/-- **Corollary 4.4**: let `Y` be a $\mathrm{dLS}_n$-space for some positive
integer `n > 0`, and let `X` be a nonempty finite metric space with `#X ≤ n` and
`diam X ≤ diam Y`. Then `2 * ghDistReal X Y = diam (Set.univ : Set Y)`. -/
theorem two_mul_ghDistReal_eq_diam_of_isDLSSpace {X : Type u} {Y : Type v}
    [MetricSpace X] [Nonempty X] [Finite X] [MetricSpace Y] [Nontrivial Y]
    {n : ℕ} (hn : 0 < n) (hY : IsDLSSpace n Y) (hcard : Nat.card X ≤ n)
    (hdiam : diam (Set.univ : Set X) ≤ diam (Set.univ : Set Y)) :
    2 * ghDistReal X Y = diam (Set.univ : Set Y) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : BoundedSpace Y := hY.boundedSpace
  have hn_lt : (n : Cardinal.{v}) < borsukNumber Y := natCast_lt_borsukNumber_of_isDLSSpace hY
  have hX_le : #X ≤ (n : Cardinal.{u}) := by
    have := Fintype.ofFinite X
    rw [Cardinal.mk_fintype, Fintype.card_eq_nat_card]
    exact Nat.cast_le.mpr hcard
  have hcard_lt : Cardinal.lift.{v} #X < Cardinal.lift.{u} (borsukNumber Y) := by
    calc Cardinal.lift.{v} #X ≤ Cardinal.lift.{v} (n : Cardinal.{u}) := Cardinal.lift_le.mpr hX_le
      _ = Cardinal.lift.{u} (n : Cardinal.{v}) := by simp
      _ < Cardinal.lift.{u} (borsukNumber Y) := Cardinal.lift_lt.mpr hn_lt
  exact two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber hcard_lt hdiam

/-- **Corollary 4.5**: let `X` be a nonempty finite metric space. Then
`ghDistReal X (IntrinsicSphere n R) = Real.pi * R / 2` for every `R ≥ (diam X) / π` and every
`n : ℕ` with `n + 1 ≥ #X`. -/
theorem ghDistReal_intrinsicSphere_eq_pi_mul_div_two {X : Type u}
    [MetricSpace X] [Nonempty X] [Finite X] {R : ℝ}
    (hR : diam (Set.univ : Set X) / Real.pi ≤ R) {n : ℕ} (hn : Nat.card X ≤ n + 1) :
    ghDistReal X (IntrinsicSphere n R) = Real.pi * R / 2 := by
  have hR_nonneg : 0 ≤ R := (div_nonneg diam_nonneg Real.pi_pos.le).trans hR
  rcases hR_nonneg.eq_or_lt with rfl | hR_pos
  · have hX_diam : diam (Set.univ : Set X) = 0 := by
      have h1 : diam (Set.univ : Set X) ≤ 0 * Real.pi := (div_le_iff₀ Real.pi_pos).mp hR
      linarith [diam_nonneg (s := (Set.univ : Set X))]
    have : Nonempty (IntrinsicSphere n 0) := IntrinsicSphere.nonempty_of_nonneg le_rfl
    have hle := realizationEGHDist_toReal_le_half_max_diam X (IntrinsicSphere n 0)
    rw [← ghDistReal_def, IntrinsicSphere.diam_univ le_rfl, hX_diam] at hle
    simp only [mul_zero, max_self, zero_div] at hle ⊢
    exact le_antisymm hle (ghDistReal_nonneg _ _)
  · have : Nontrivial (IntrinsicSphere n R) := IntrinsicSphere.nontrivial_of_pos hR_pos
    have hdiam_le : diam (Set.univ : Set X) ≤ diam (Set.univ : Set (IntrinsicSphere n R)) := by
      rw [IntrinsicSphere.diam_univ hR_pos.le, mul_comm]
      exact (div_le_iff₀ Real.pi_pos).mp hR
    have h2 := two_mul_ghDistReal_eq_diam_of_isDLSSpace (Nat.succ_pos n)
      (IntrinsicSphere.isDLSSpace_succ hR_pos) hn hdiam_le
    rw [IntrinsicSphere.diam_univ hR_pos.le] at h2
    linarith

/-- Doubling form of Corollary 4.5:
`2 * ghDistReal X (IntrinsicSphere n R) = Real.pi * R`. -/
theorem two_mul_ghDistReal_intrinsicSphere_eq_pi_mul {X : Type u}
    [MetricSpace X] [Nonempty X] [Finite X] {R : ℝ}
    (hR : diam (Set.univ : Set X) / Real.pi ≤ R) {n : ℕ} (hn : Nat.card X ≤ n + 1) :
    2 * ghDistReal X (IntrinsicSphere n R) = Real.pi * R := by
  rw [ghDistReal_intrinsicSphere_eq_pi_mul_div_two hR hn]
  ring

/-- **Corollary 4.6**: let `X` and `Y` be nonempty bounded metric spaces
with `diam X ≤ diam Y`. Assume that for some `r > 0` with `r < diam Y` and some index type `I`
with `#X < #I ≤ #Y`, we have `2 * ghDistReal (DilatedSpace r (UnitSimplex I)) Y = diam Y`. Then
`2 * ghDistReal X Y = diam (Set.univ : Set Y)`. -/
theorem two_mul_ghDistReal_eq_diam_of_two_mul_ghDistReal_unitSimplex_eq {X : Type u} {Y : Type v}
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y]
    (hdiam : diam (Set.univ : Set X) ≤ diam (Set.univ : Set Y)) {r : ℝ≥0} (hr0 : 0 < (r : ℝ))
    (hrY : (r : ℝ) < diam (Set.univ : Set Y)) {I : Type v}
    (hXI : Cardinal.lift.{v} #X < Cardinal.lift.{u} #I) (hIY : #I ≤ #Y)
    (hgh : 2 * ghDistReal (DilatedSpace r (UnitSimplex I)) Y = diam (Set.univ : Set Y)) :
    2 * ghDistReal X Y = diam (Set.univ : Set Y) := by
  have hI_gt_one : (1 : Cardinal.{v}) < #I := by
    have h1 : (1 : Cardinal.{max u v}) ≤ Cardinal.lift.{v} #X :=
      Cardinal.one_le_iff_ne_zero.mpr (by simp [Cardinal.mk_ne_zero])
    exact Cardinal.lift_lt.{v, u}.mp (by simpa using h1.trans_lt hXI)
  have : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp hI_gt_one
  have hm2 : (2 : Cardinal.{v}) ≤ #I :=
    Cardinal.two_le_iff.mpr (exists_pair_ne I)
  have hY_gt_one : (1 : Cardinal.{v}) < #Y := hI_gt_one.trans_le hIY
  have : Nontrivial Y := Cardinal.one_lt_iff_nontrivial.mp hY_gt_one
  have hI_le_borsuk : #I ≤ borsukNumber Y := by
    by_contra! hlt
    have hsmall : HasSmallerDiamPartition Y #I :=
      (hasSmallerDiamPartition_borsukNumber Y).mono_card hlt.le hIY
    have hgh_lt :=
      (hasSmallerDiamPartition_iff_two_mul_ghDistReal_lt hm2 hIY rfl hr0 hrY).mp hsmall
    linarith
  have hX_lt_borsuk : Cardinal.lift.{v} #X < Cardinal.lift.{u} (borsukNumber Y) :=
    hXI.trans_le (Cardinal.lift_le.mpr hI_le_borsuk)
  exact two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber hX_lt_borsuk hdiam

end MainResults

/-! ### Intended-Domain Non-Vacuity and Source Discrepancy Counterexamples -/

section NonVacuityAndErrata

private lemma diam_unitSimplex_fin1 :
    diam (Set.univ : Set (UnitSimplex (Fin 1))) = 0 :=
  le_antisymm
    (diam_le_of_forall_dist_le le_rfl fun x _ y _ ↦ by rw [Subsingleton.elim x y, dist_self])
    diam_nonneg

/-- Intended-domain non-vacuity check: for the 2-point metric space `UnitSimplex (Fin 2)` of
diameter `1` and the intrinsic unit circle `IntrinsicSphere 1 1` of diameter `π` (`dLS₂`, Borsuk
number `> 2`), the hypotheses of Corollary 4.5 are jointly satisfied and
yield `2 * ghDistReal (UnitSimplex (Fin 2)) (IntrinsicSphere 1 1) = Real.pi`. -/
example : 2 * ghDistReal (UnitSimplex (Fin 2)) (IntrinsicSphere 1 1) = Real.pi := by
  have hdiam : diam (Set.univ : Set (UnitSimplex (Fin 2))) / Real.pi ≤ 1 := by
    rw [UnitSimplex.diam_univ_of_nontrivial, div_le_one Real.pi_pos]
    linarith [Real.two_le_pi]
  have hcard : Nat.card (UnitSimplex (Fin 2)) ≤ 1 + 1 := by
    rw [Nat.card_congr (UnitSimplex.equivVal (Fin 2)), Nat.card_fin]
  simpa only [mul_one] using two_mul_ghDistReal_intrinsicSphere_eq_pi_mul hdiam hcard

/-- Counterexample to the missing `1 / 2` factor in Corollary 4.2:
for the one-point metric space `UnitSimplex (Fin 1)` (`#X = 1`, `diam X = 0`), `r = 1 ≥ diam X`,
and `#(Fin 2) = 2 > 1`, the Gromov–Hausdorff distance is `1 / 2` rather than `1`. -/
theorem cor_simplex_counterexample :
    ghDistReal (UnitSimplex (Fin 1)) (DilatedSpace 1 (UnitSimplex (Fin 2))) = 1 / 2 ∧
      ghDistReal (UnitSimplex (Fin 1)) (DilatedSpace 1 (UnitSimplex (Fin 2))) ≠ 1 := by
  have hcard : Cardinal.lift.{0} #(UnitSimplex (Fin 1)) < Cardinal.lift.{0} #(Fin 2) := by
    simp
  have hdiam : diam (Set.univ : Set (UnitSimplex (Fin 1))) ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [diam_unitSimplex_fin1]
    norm_num
  have heq : ghDistReal (UnitSimplex (Fin 1)) (DilatedSpace 1 (UnitSimplex (Fin 2))) = 1 / 2 := by
    simpa using ghDistReal_dilatedSpace_unitSimplex_eq_half hcard hdiam
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Counterexample to the missing `π / 2` factor in Corollary 4.5:
for the one-point metric space `UnitSimplex (Fin 1)` (`#X = 1`, `diam X = 0`), `n = 1`
(`n + 1 = 2 ≥ 1`), and `R = 1 ≥ (diam X) / π`, the Gromov–Hausdorff distance to the intrinsic
unit circle `IntrinsicSphere 1 1` is `Real.pi / 2` rather than `1`. -/
theorem cor_dLSph_counterexample :
    ghDistReal (UnitSimplex (Fin 1)) (IntrinsicSphere 1 1) = Real.pi / 2 ∧
      ghDistReal (UnitSimplex (Fin 1)) (IntrinsicSphere 1 1) ≠ 1 := by
  have hdiam : diam (Set.univ : Set (UnitSimplex (Fin 1))) / Real.pi ≤ 1 := by
    rw [diam_unitSimplex_fin1, zero_div]
    norm_num
  have hcard : Nat.card (UnitSimplex (Fin 1)) ≤ 1 + 1 := by
    rw [Nat.card_congr (UnitSimplex.equivVal (Fin 1)), Nat.card_fin]
    norm_num
  have heq : ghDistReal (UnitSimplex (Fin 1)) (IntrinsicSphere 1 1) = Real.pi / 2 := by
    simpa using ghDistReal_intrinsicSphere_eq_pi_mul_div_two hdiam hcard
  refine ⟨heq, fun h ↦ ?_⟩
  rw [heq] at h
  have hcos : Real.cos 1 = 0 := by rw [← h, Real.cos_pi_div_two]
  linarith [Real.cos_one_pos]

end NonVacuityAndErrata

end Papers.arxiv_2203_04030
