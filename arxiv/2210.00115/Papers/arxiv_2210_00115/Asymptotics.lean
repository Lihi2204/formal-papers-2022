module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Alejandro Maass, Samuel
   Petite, "A geometric framework for asymptoticity and expansivity in topological dynamics",
   arXiv:2210.00115v2, https://arxiv.org/abs/2210.00115v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00115.RelativeDistality
public import Papers.arxiv_2210_00115.RobinsonCrusoe

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Extensions of Schwartzman's Theorem (Relative and Directed Asymptotic Pairs)

This module formalizes Section 4.1 (and Theorem 1.1) of Sebastián Donoso, Alejandro Maass, and
Samuel Petite, *A geometric framework for asymptoticity and expansivity in topological dynamics*
(`arXiv:2210.00115`):

1. **Asymptotic pairs and bounded-to-one factor maps**: `IsAsymptoticPairRel`,
   `Papers.arxiv_2210_00115.IsAsymptoticPair`, `Papers.arxiv_2210_00115.IsBoundedToOne`.
2. **Existence of relative $(\varepsilon, H)$-asymptotic pairs** (`theo:factors_general1`,
   `thm_1_intro`): for any factor map $\pi : (X, T, G) \to (Y, S, G)$ of topological dynamical
   systems where $G$ is a non-compact group with a proper right-invariant metric, either $\pi$
   is bounded to one or for every $\varepsilon > 0$ there exist $j \in \partial G$ and an
   $(\varepsilon, H_j)$-asymptotic pair relative to $\pi$. In particular, for an infinite system
   $X$, there exists an $(\varepsilon, H)$-asymptotic pair (`exists_asymptotic_pair_of_infinite`).
3. **Directed existence of $(\varepsilon, H)$-asymptotic pairs** (`theo:factors_general`,
   `theo:factors_general2`): when $\pi$ is not bounded to one and $k \in G$ generates an
   unbounded cyclic subgroup $\langle k \rangle$, for every $\varepsilon > 0$ there exists an
   unbounded sequence $(g_n)$ such that the limit horoball $H' = \{\lim b_{g_n^{-1}} < 0\}$
   does not contain $k$ while $H = \{\lim b_{g_n} < 0\}$ admits an $(\varepsilon, H)$-asymptotic
   pair relative to $\pi$. When inversion $g \mapsto g^{-1}$ is an isometry, $H$ itself does
   not contain $k$ (`exists_directed_asymptotic_pair_rel`).

## Main declarations

- `Papers.arxiv_2210_00115.IsAsymptoticPairRel`, `Papers.arxiv_2210_00115.IsAsymptoticPair`,
  `Papers.arxiv_2210_00115.IsBoundedToOne`.
- `Papers.arxiv_2210_00115.isBoundedToOne_or_exists_asymptotic_pair_rel` (Theorem 4.3).
- `Papers.arxiv_2210_00115.exists_asymptotic_pair_of_infinite` (Theorem 1.1).
- `Papers.arxiv_2210_00115.exists_directed_asymptotic_pair_rel_general` (Theorem 4.5).
- `Papers.arxiv_2210_00115.exists_directed_asymptotic_pair_rel` (Theorem 4.4).

## Source correspondence

In `main.tex` (`arXiv:2210.00115`):
- Theorem 1.1 (`\label{thm_1_intro}`): `exists_asymptotic_pair_of_infinite`.
- Definition (Section 4, line 574): `IsAsymptoticPairRel`, `IsAsymptoticPair`, `IsBoundedToOne`.
- Theorem 4.3 (`\label{theo:factors_general1}`): `isBoundedToOne_or_exists_asymptotic_pair_rel`.
- Theorem 4.4 (`\label{theo:factors_general}`): `exists_directed_asymptotic_pair_rel`.
- Theorem 4.5 (`\label{theo:factors_general2}`): `exists_directed_asymptotic_pair_rel_general`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalGroup
open scoped Pointwise Topology

namespace Papers.arxiv_2210_00115

/-! ### Definitions: Asymptotic Pairs and Bounded-to-One Factors -/

section AsymptoticDefs

variable (G : Type*) {X Y : Type*} [MetricSpace X] [SMul G X]

/-- A pair $(x, y) \in X \times X$ is an $(\varepsilon, H)$-asymptotic pair relative to
$\pi : X \to Y$ if $x \neq y$, $\pi(x) = \pi(y)$, and $d(g \cdot x, g \cdot y) \le \varepsilon$
for all $g \in H$. -/
def IsAsymptoticPairRel (π : X → Y) (ε : ℝ) (H : Set G) (x y : X) : Prop :=
  x ≠ y ∧ π x = π y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsAsymptoticPairRel`. -/
lemma isAsymptoticPairRel_def (π : X → Y) (ε : ℝ) (H : Set G) (x y : X) :
    IsAsymptoticPairRel G π ε H x y =
      (x ≠ y ∧ π x = π y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε) := rfl

@[simp, grind =]
theorem isAsymptoticPairRel_iff {π : X → Y} {ε : ℝ} {H : Set G} {x y : X} :
    IsAsymptoticPairRel G π ε H x y ↔
      x ≠ y ∧ π x = π y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε := Iff.rfl

/-- An $(\varepsilon, H)$-asymptotic pair (relative to the trivial factor). -/
def IsAsymptoticPair (ε : ℝ) (H : Set G) (x y : X) : Prop :=
  x ≠ y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsAsymptoticPair`. -/
lemma isAsymptoticPair_def (ε : ℝ) (H : Set G) (x y : X) :
    IsAsymptoticPair G ε H x y = (x ≠ y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε) := rfl

@[simp, grind =]
theorem isAsymptoticPair_iff {ε : ℝ} {H : Set G} {x y : X} :
    IsAsymptoticPair G ε H x y ↔ x ≠ y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε := Iff.rfl

/-- A map $\pi : X \to Y$ is **bounded to one** if there exists a uniform integer bound $N \in \N$
such that every fiber $\pi^{-1}(\{y\})$ has cardinality at most $N$. -/
def IsBoundedToOne {X Y : Type*} (π : X → Y) : Prop :=
  ∃ N : ℕ, ∀ y : Y, (π ⁻¹' {y}).Finite ∧ (π ⁻¹' {y}).ncard ≤ N

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsBoundedToOne`. -/
lemma isBoundedToOne_def {X Y : Type*} (π : X → Y) :
    IsBoundedToOne π = (∃ N : ℕ, ∀ y : Y, (π ⁻¹' {y}).Finite ∧ (π ⁻¹' {y}).ncard ≤ N) := rfl

@[simp, grind =]
theorem isBoundedToOne_iff {X Y : Type*} {π : X → Y} :
    IsBoundedToOne π ↔ ∃ N : ℕ, ∀ y : Y, (π ⁻¹' {y}).Finite ∧ (π ⁻¹' {y}).ncard ≤ N := Iff.rfl

/-- A map $\pi : X \to Y$ is not bounded to one iff for every $m \in \N$ there exist $m$ pairwise
distinct points of $X$ lying in the same fiber of $\pi$. -/
theorem not_isBoundedToOne_iff_exists_fin {X Y : Type*} {π : X → Y} :
    ¬ IsBoundedToOne π ↔
      ∀ m : ℕ, ∃ f : Fin m → X, Injective f ∧ ∀ i j : Fin m, π (f i) = π (f j) := by
  classical
  rw [isBoundedToOne_iff]
  constructor
  · intro hnot m
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot m
    by_cases hfin : (π ⁻¹' {y}).Finite
    · have hlt : m < (π ⁻¹' {y}).ncard := hy hfin
      have hcard : m ≤ hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hlt.le
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
      let e : Fin m ≃ t := Fintype.equivOfCardEq (by simp [ht_card])
      refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun i j ↦ ?_⟩
      have hi : (e i).1 ∈ π ⁻¹' {y} := (hfin.mem_toFinset).mp (ht_sub (e i).2)
      have hj : (e j).1 ∈ π ⁻¹' {y} := (hfin.mem_toFinset).mp (ht_sub (e j).2)
      exact hi.trans hj.symm
    · have hinf : (π ⁻¹' {y}).Infinite := hfin
      obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq m
      let e : Fin m ≃ t := Fintype.equivOfCardEq (by simp [ht_card])
      refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun i j ↦ ?_⟩
      have hi : (e i).1 ∈ π ⁻¹' {y} := ht_sub (e i).2
      have hj : (e j).1 ∈ π ⁻¹' {y} := ht_sub (e j).2
      exact hi.trans hj.symm
  · rintro hex ⟨N, hN⟩
    obtain ⟨f, hfinj, hfeq⟩ := hex (N + 1)
    let y : Y := π (f ⟨0, Nat.succ_pos N⟩)
    have hsub : Set.range f ⊆ π ⁻¹' {y} := by
      rintro _ ⟨i, rfl⟩
      exact hfeq i ⟨0, Nat.succ_pos N⟩
    have hcard : (Set.range f).ncard ≤ (π ⁻¹' {y}).ncard :=
      Set.ncard_le_ncard hsub (hN y).1
    have hrange_card : (Set.range f).ncard = N + 1 := by
      rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle := hcard.trans (hN y).2
    omega

end AsymptoticDefs

/-! ### Theorems 4.3, 1.1, 4.4, and 4.5: Relative and Directed Asymptotic Pairs -/

section ExistenceAsymptotics

variable {G X Y : Type*} [Group G] [MetricSpace G] [ProperSpace G]
  [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [SMul G Y]

/-- If the off-diagonal fiber relation $O = R_\pi \setminus \Delta_X$ is closed in $R_\pi$, then
$\pi : X \to Y$ is bounded to one. -/
private lemma isBoundedToOne_of_isClosed_offDiag {π : X → Y}
    (hπ : Continuous π)
    (hOcl : IsClosed {p : fiberRel π | p.1.1 ≠ p.1.2}) :
    IsBoundedToOne π := by
  have : CompactSpace (fiberRel π) := isCompact_iff_compactSpace.mp (isCompact_fiberRel hπ)
  let O : Set (fiberRel π) := {p : fiberRel π | p.1.1 ≠ p.1.2}
  by_cases hOempty : O = ∅
  · refine ⟨1, fun y ↦ ?_⟩
    have hsub : (π ⁻¹' {y}).Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      by_contra hne
      have hmem : (⟨(x₁, x₂), hx₁.trans hx₂.symm⟩ : fiberRel π) ∈ O := hne
      rw [hOempty] at hmem
      exact hmem
    refine ⟨hsub.finite, ?_⟩
    have := hsub.finite.to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mpr hsub
  · have hOne : O.Nonempty := Set.nonempty_iff_ne_empty.mpr hOempty
    have hOcomp : IsCompact O := hOcl.isCompact
    obtain ⟨p₀, hp₀O, hp₀min⟩ :=
      hOcomp.exists_isMinOn hOne
        ((continuous_fst.comp continuous_subtype_val).dist
          (continuous_snd.comp continuous_subtype_val)).continuousOn
    set δ : ℝ := dist p₀.1.1 p₀.1.2
    have hδ : 0 < δ := dist_pos.mpr hp₀O
    obtain ⟨I, hI⟩ :=
      (isCompact_univ (X := X)).elim_finite_subcover (fun x : X ↦ Metric.ball x (δ / 2))
        (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ)⟩)
    refine ⟨I.card, fun y ↦ ?_⟩
    have hpick : ∀ x : (π ⁻¹' {y}), ∃ i : I, x.1 ∈ Metric.ball i.1 (δ / 2) := by
      intro x
      have hxI : x.1 ∈ ⋃ i ∈ I, Metric.ball i (δ / 2) := hI (mem_univ x.1)
      simp only [mem_iUnion] at hxI
      rcases hxI with ⟨i, hi, hxi⟩
      exact ⟨⟨i, hi⟩, hxi⟩
    let φ : (π ⁻¹' {y}) → I := fun x ↦ (hpick x).choose
    have hφ_inj : Injective φ := by
      intro x₁ x₂ hEq
      by_contra hne
      have hne_val : x₁.1 ≠ x₂.1 := fun h ↦ hne (Subtype.ext h)
      have hmemO : (⟨(x₁.1, x₂.1), x₁.2.trans x₂.2.symm⟩ : fiberRel π) ∈ O := hne_val
      have hge : δ ≤ dist x₁.1 x₂.1 := hp₀min hmemO
      have h1 : dist x₁.1 (φ x₁).1 < δ / 2 := (hpick x₁).choose_spec
      have h2 : dist x₂.1 (φ x₁).1 < δ / 2 := by rw [hEq]; exact (hpick x₂).choose_spec
      have htri := dist_triangle x₁.1 (φ x₁).1 x₂.1
      rw [dist_comm (φ x₁).1 x₂.1] at htri
      linarith
    have hfin_sub : Finite (π ⁻¹' {y}) := Finite.of_injective φ hφ_inj
    have hfin : (π ⁻¹' {y}).Finite := Set.finite_coe_iff.mp hfin_sub
    refine ⟨hfin, ?_⟩
    rw [← Nat.card_coe_set_eq]
    have hle := Nat.card_le_card_of_injective φ hφ_inj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hle

/-- **Theorem 4.3 (`theo:factors_general1`)**: Let $\pi : (X, T, G) \to (Y, S, G)$ be a factor
map where $G$ is a non-compact group with a proper right-invariant metric. Then either $\pi$ is
bounded to one, or for every $\varepsilon > 0$ there exist $j \in \partial G$ and an
$(\varepsilon, H_j)$-asymptotic pair $(x, y)$ relative to $\pi$. -/
theorem isBoundedToOne_or_exists_asymptotic_pair_rel
    (hd : IsRightInvariantDist (dist : G → G → ℝ)) (hnc : ¬ CompactSpace G)
    {π : X → Y} (hπ : IsFactorMap G π) :
    IsBoundedToOne π ∨
      ∀ ε > 0, ∃ j ∈ groupHoroboundary G, ∃ x y : X,
        IsAsymptoticPairRel G π ε (horoball j) x y := by
  let _ : MulAction G (fiberRel π) := fiberRelMulAction hπ.2.2
  have : ContinuousSMul G (fiberRel π) := continuousSMul_fiberRel hπ.2.2
  have : CompactSpace (fiberRel π) := isCompact_iff_compactSpace.mp (isCompact_fiberRel hπ.1)
  let O : Set (fiberRel π) := {p : fiberRel π | p.1.1 ≠ p.1.2}
  by_cases hOcl : IsClosed O
  · exact Or.inl (isBoundedToOne_of_isClosed_offDiag hπ.1 hOcl)
  · refine Or.inr fun ε hε ↦ ?_
    have hOopen : IsOpen O :=
      (isClosed_eq (continuous_fst.comp continuous_subtype_val)
        (continuous_snd.comp continuous_subtype_val)).isOpen_compl
    have hOinv : ∀ g : G, g • O = O := by
      intro g
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [Set.mem_smul_set, O, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨x', y'⟩, hxy'⟩, hne', hEq⟩
        have hx : g • x' = x := congrArg (fun p : fiberRel π ↦ p.1.1) hEq
        have hy : g • y' = y := congrArg (fun p : fiberRel π ↦ p.1.2) hEq
        intro hxy_eq
        apply hne'
        have := hx.trans (hxy_eq.trans hy.symm)
        exact MulAction.injective g this
      · intro hne
        refine ⟨⟨(g⁻¹ • x, g⁻¹ • y), ?_⟩, ?_, ?_⟩
        · change π (g⁻¹ • x) = π (g⁻¹ • y); rw [hπ.2.2, hπ.2.2, hxy]
        · intro heq; exact hne (MulAction.injective g⁻¹ heq)
        · apply Subtype.ext; apply Prod.ext <;> exact smul_inv_smul g _
    let U : Set (fiberRel π) := {p : fiberRel π | dist p.1.1 p.1.2 < ε}
    have hU_open : IsOpen U :=
      isOpen_lt ((continuous_fst.comp continuous_subtype_val).dist
        (continuous_snd.comp continuous_subtype_val)) continuous_const
    have hfr_sub : frontier O ⊆ U := by
      rintro ⟨⟨x, y⟩, hxy⟩ ⟨_, hnotint⟩
      rw [hOopen.interior_eq] at hnotint
      have hEq : x = y := by
        by_contra hne; exact hnotint hne
      change dist x y < ε
      rw [hEq, dist_self]
      exact hε
    have hU_nhds : U ∈ 𝓝ˢ (frontier O) := hU_open.mem_nhdsSet.mpr hfr_sub
    obtain ⟨j, hjG, ⟨⟨x, y⟩, hxy⟩, hmemO, hmemU⟩ :=
      robinson_crusoe hd hnc hOopen hOcl hOinv hU_nhds
    refine ⟨j, hjG, x, y, hmemO, hxy, fun g hg ↦ ?_⟩
    simp only [mem_iInter, mem_preimage] at hmemU
    exact (hmemU g hg).le

/-- **Theorem 1.1 (`thm_1_intro`)**: Let $(X, T, G)$ be an infinite topological dynamical system
where $G$ is a non-compact group with a proper right-invariant metric. Then for every
$\varepsilon > 0$ there exist $j \in \partial G$ and an $(\varepsilon, H_j)$-asymptotic pair
$(x, y)$ in $X$. -/
theorem exists_asymptotic_pair_of_infinite
    (hd : IsRightInvariantDist (dist : G → G → ℝ)) (hnc : ¬ CompactSpace G) [Infinite X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ∈ groupHoroboundary G, ∃ x y : X, IsAsymptoticPair G ε (horoball j) x y := by
  let _ : MulAction G Unit :=
    { smul := fun _ _ ↦ ()
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let π : X → Unit := fun _ ↦ ()
  have hπ : IsFactorMap G π :=
    ⟨continuous_const, fun _ ↦ ⟨Classical.arbitrary X, rfl⟩, fun _ _ ↦ rfl⟩
  have hnotbd : ¬ IsBoundedToOne π := by
    rintro ⟨N, hN⟩
    have hfin := (hN ()).1
    have huniv : π ⁻¹' {()} = Set.univ := by ext; simp [π]
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  rcases isBoundedToOne_or_exists_asymptotic_pair_rel hd hnc hπ with hbd | hex
  · exact (hnotbd hbd).elim
  · obtain ⟨j, hj, x, y, hne, -, hdist⟩ := hex ε hε
    exact ⟨j, hj, x, y, hne, hdist⟩

omit [ProperSpace G] in
/-- If a subgroup $\langle k \rangle \le G$ is unbounded, then for every $R \ge 0$ and
$\alpha \ge 0$ there exists $n \in \N$ such that $R < d(k^{-n}, 1)$ and
$b_{k^{-n}}(k) \ge -\alpha$. -/
private lemma exists_zpow_outside_ball_horo_ge
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {k : G} (hk : ¬ Bornology.IsBounded (Subgroup.zpowers k : Set G))
    (R : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ n : ℕ, R < dist (k⁻¹ ^ n) (1 : G) ∧
      -α ≤ (Metric.horofunctionEmb (1 : G) (k⁻¹ ^ n)).1 k := by
  have hunb_nat : ∃ m : ℕ, max R 0 + dist k (1 : G) < dist (k⁻¹ ^ m) (1 : G) := by
    by_contra h
    push Not at h
    apply hk
    refine (isBounded_closedBall (x := (1 : G)) (r := max R 0 + dist k (1 : G))).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall]
    cases z with
    | ofNat m =>
      change dist (k ^ (m : ℤ)) (1 : G) ≤ max R 0 + dist k (1 : G)
      rw [← dist_inv_one hd, zpow_natCast, ← inv_pow]
      exact h m
    | negSucc m =>
      change dist (k ^ Int.negSucc m) (1 : G) ≤ max R 0 + dist k (1 : G)
      rw [zpow_negSucc, ← inv_pow]
      exact h (m + 1)
  classical
  let n₀ : ℕ := Nat.find hunb_nat
  have hn₀ : max R 0 + dist k (1 : G) < dist (k⁻¹ ^ n₀) (1 : G) := Nat.find_spec hunb_nat
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have hz : n₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, pow_zero, dist_self] at hn₀
    have h1 : 0 ≤ max R 0 := le_max_right R 0
    linarith [dist_nonneg (x := k) (y := (1 : G))]
  let n : ℕ := n₀ - 1
  have hn_succ : n + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
  have hn_le : dist (k⁻¹ ^ n) (1 : G) ≤ max R 0 + dist k (1 : G) := by
    have hlt : n < n₀ := by omega
    exact not_lt.mp (Nat.find_min hunb_nat hlt)
  have hstep_dist : dist (k⁻¹ ^ n) k = dist (k⁻¹ ^ n₀) (1 : G) := by
    calc
      dist (k⁻¹ ^ n) k = dist (k⁻¹ ^ n * k⁻¹) (k * k⁻¹) := (hd _ _ _).symm
      _ = dist (k⁻¹ ^ (n + 1)) (1 : G) := by rw [pow_succ, mul_inv_cancel]
      _ = dist (k⁻¹ ^ n₀) (1 : G) := by rw [hn_succ]
  have htri : dist (k⁻¹ ^ n₀) (1 : G) ≤ dist (k⁻¹ ^ n) (1 : G) + dist k (1 : G) := by
    rw [← hstep_dist]
    have := dist_triangle (k⁻¹ ^ n) (1 : G) k
    rw [dist_comm (1 : G) k] at this
    exact this
  refine ⟨n, ?_, ?_⟩
  · have : max R 0 < dist (k⁻¹ ^ n) (1 : G) := by linarith
    exact (le_max_left R 0).trans_lt this
  · rw [Metric.horofunctionEmb_apply, dist_comm k (k⁻¹ ^ n), dist_comm (1 : G) (k⁻¹ ^ n),
      hstep_dist]
    linarith

omit [ProperSpace G] in
/-- If $\langle k \rangle \le G$ is unbounded, then the submonoid $\langle k \rangle_+$ is
infinite. -/
private lemma infinite_submonoid_closure_singleton
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {k : G} (hk : ¬ Bornology.IsBounded (Subgroup.zpowers k : Set G)) :
    (Submonoid.closure ({k} : Set G) : Set G).Infinite := by
  intro hfin
  have hbd_pos : Bornology.IsBounded (Submonoid.closure ({k} : Set G) : Set G) := hfin.isBounded
  obtain ⟨R, hR⟩ := hbd_pos.subset_closedBall (1 : G)
  apply hk
  refine (isBounded_closedBall (x := (1 : G)) (r := R)).subset ?_
  rintro _ ⟨z, rfl⟩
  rw [Metric.mem_closedBall]
  cases z with
  | ofNat m =>
    change dist (k ^ (m : ℤ)) (1 : G) ≤ R
    rw [zpow_natCast]
    have hmem : k ^ m ∈ (Submonoid.closure ({k} : Set G) : Set G) :=
      pow_mem (Submonoid.subset_closure (mem_singleton k)) m
    exact Metric.mem_closedBall.mp (hR hmem)
  | negSucc m =>
    change dist (k ^ Int.negSucc m) (1 : G) ≤ R
    rw [zpow_negSucc, dist_inv_one hd]
    have hmem : k ^ (m + 1) ∈ (Submonoid.closure ({k} : Set G) : Set G) :=
      pow_mem (Submonoid.subset_closure (mem_singleton k)) (m + 1)
    exact Metric.mem_closedBall.mp (hR hmem)

omit [ProperSpace G] [ContinuousSMul G X] in
/-- If $\pi : X \to Y$ is not bounded to one and $\langle k \rangle$ is unbounded, then the
off-diagonal fiber relation $O = R_\pi \setminus \Delta_X$ is not pointwise $\{k\}$-repulsed by
its frontier $\partial O$. -/
private lemma not_isPointwiseRepulsed_offDiag
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {π : X → Y} (hπ : IsFactorMap G π) (hnotbd : ¬ IsBoundedToOne π)
    {k : G} (hk : ¬ Bornology.IsBounded (Subgroup.zpowers k : Set G)) :
    let _ : MulAction G (fiberRel π) := fiberRelMulAction hπ.2.2
    ¬ IsPointwiseRepulsed G ({k} : Set G) {p : fiberRel π | p.1.1 ≠ p.1.2} := by
  intro _
  have : CompactSpace (fiberRel π) := isCompact_iff_compactSpace.mp (isCompact_fiberRel hπ.1)
  let O : Set (fiberRel π) := {p : fiberRel π | p.1.1 ≠ p.1.2}
  have hOopen : IsOpen O :=
    (isClosed_eq (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val)).isOpen_compl
  rw [isPointwiseRepulsed_iff]
  push Not
  intro δ hδ
  have hex_eps : ∃ ε > 0, ∀ p : fiberRel π, p ∈ O → dist p.1.1 p.1.2 ≤ ε →
      Metric.infDist p (frontier O) ≤ δ := by
    by_contra h
    push Not at h
    have hstep : ∀ n : ℕ, ∃ p : fiberRel π, p ∈ O ∧
        dist p.1.1 p.1.2 ≤ 1 / ((n : ℝ) + 1) ∧ δ < Metric.infDist p (frontier O) :=
      fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    choose p hpO hpdist hpfr using hstep
    obtain ⟨p₀, -, φ, hφ, hlim⟩ :=
      IsCompact.tendsto_subseq (isCompact_univ (X := fiberRel π)) (x := p) (fun _ ↦ mem_univ _)
    have hdist0 : dist p₀.1.1 p₀.1.2 = 0 := by
      refine le_antisymm ?_ dist_nonneg
      have hlim_d : Tendsto (fun k ↦ dist (p (φ k)).1.1 (p (φ k)).1.2) atTop
          (𝓝 (dist p₀.1.1 p₀.1.2)) :=
        (((continuous_fst.comp continuous_subtype_val).dist
          (continuous_snd.comp continuous_subtype_val)).tendsto p₀).comp hlim
      have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
      exact le_of_tendsto_of_tendsto hlim_d hzero (Eventually.of_forall fun k ↦ hpdist (φ k))
    have hp₀_eq : p₀.1.1 = p₀.1.2 := dist_eq_zero.mp hdist0
    have hp₀_fr : p₀ ∈ frontier O := by
      refine ⟨mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ hpO (φ k)), ?_⟩
      rw [hOopen.interior_eq]
      exact not_not.mpr hp₀_eq
    have hlim_fr : Tendsto (fun k ↦ Metric.infDist (p (φ k)) (frontier O)) atTop
        (𝓝 (Metric.infDist p₀ (frontier O))) :=
      ((Metric.continuous_infDist_pt (frontier O)).tendsto p₀).comp hlim
    have hge : δ ≤ Metric.infDist p₀ (frontier O) :=
      ge_of_tendsto hlim_fr (Eventually.of_forall fun k ↦ (hpfr (φ k)).le)
    rw [Metric.infDist_zero_of_mem hp₀_fr] at hge
    linarith
  obtain ⟨ε, hε, hε_fr⟩ := hex_eps
  obtain ⟨I, hI⟩ :=
    (isCompact_univ (X := X)).elim_finite_subcover (fun x : X ↦ Metric.ball x (ε / 2))
      (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩)
  obtain ⟨f, hfinj, hfeq⟩ := not_isBoundedToOne_iff_exists_fin.mp hnotbd (I.card + 1)
  classical
  let mkPair : Fin (I.card + 1) × Fin (I.card + 1) → fiberRel π :=
    fun ij ↦ ⟨(f ij.1, f ij.2), hfeq ij.1 ij.2⟩
  let F : Finset (fiberRel π) := Finset.univ.offDiag.image mkPair
  have hFO : (F : Set (fiberRel π)) ⊆ O := by
    rintro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨⟨i, j⟩, hij, rfl⟩
    exact fun h ↦ (Finset.mem_offDiag.mp hij).2.2 (hfinj h)
  refine ⟨F, hFO, ?_⟩
  have hsub : (Submonoid.closure ({k} : Set G) : Set G) ⊆
      {g : G | g ∈ Submonoid.closure ({k} : Set G) ∧
        ∃ p ∈ F, Metric.infDist (g • p) (frontier O) ≤ δ} := by
    intro g hg
    refine ⟨hg, ?_⟩
    have hpick : ∀ i : Fin (I.card + 1), ∃ c : I, g • f i ∈ Metric.ball c.1 (ε / 2) := by
      intro i
      have hmem : g • f i ∈ ⋃ c ∈ I, Metric.ball c (ε / 2) := hI (mem_univ _)
      simp only [mem_iUnion] at hmem
      rcases hmem with ⟨c, hc, hball⟩
      exact ⟨⟨c, hc⟩, hball⟩
    let box : Fin (I.card + 1) → I := fun i ↦ (hpick i).choose
    have hnotinj : ¬ Injective box := by
      intro hinj
      have hle := Fintype.card_le_of_injective box hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hle
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hbox_eq, hij_ne⟩ := hnotinj
    let p : fiberRel π := mkPair (i, j)
    have hpF : p ∈ F :=
      Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij_ne⟩, rfl⟩
    refine ⟨p, hpF, ?_⟩
    have hgpO : g • p ∈ O := by
      intro heq
      have h1 : g • f i = g • f j := heq
      exact hij_ne (hfinj (MulAction.injective g h1))
    have hdist_le : dist (g • p).1.1 (g • p).1.2 ≤ ε := by
      have h1 : dist (g • f i) (box i).1 < ε / 2 := (hpick i).choose_spec
      have h2 : dist (g • f j) (box i).1 < ε / 2 := by rw [hbox_eq]; exact (hpick j).choose_spec
      have htri := dist_triangle (g • f i) (box i).1 (g • f j)
      rw [dist_comm (box i).1 (g • f j)] at htri
      change dist (g • f i) (g • f j) ≤ ε
      linarith
    exact hε_fr (g • p) hgpO hdist_le
  exact (infinite_submonoid_closure_singleton hd hk).mono hsub

/-- **Theorem 4.5 (`theo:factors_general2`, general directed statement)**:
Let $\pi : (X, T, G) \to (Y, S, G)$ be a factor map where $G$ is a group with a proper
right-invariant metric. Assume $\pi$ is not bounded to one, and let $k \in G$ generate an
unbounded cyclic subgroup $\langle k \rangle$. Then for every $\varepsilon > 0$ there exist an
unbounded sequence $(g_n)$ in $G$ and horofunctions $j, j' \in \partial G$ with
$b_{g_n} \to j$ and $b_{g_n^{-1}} \to j'$ such that:
1. $k \notin H_{j'}$ (equivalently $j'(k) \ge 0$);
2. there exists an $(\varepsilon, H_j)$-asymptotic pair $(x, y)$ relative to $\pi$. -/
theorem exists_directed_asymptotic_pair_rel_general
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {π : X → Y} (hπ : IsFactorMap G π) (hnotbd : ¬ IsBoundedToOne π)
    {k : G} (hk : ¬ Bornology.IsBounded (Subgroup.zpowers k : Set G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℕ → G) (j j' : Metric.HorofunctionCompactification (1 : G)),
      Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop ∧
      Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)) atTop (𝓝 j) ∧
      Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)⁻¹) atTop (𝓝 j') ∧
      k ∉ horoball j' ∧
      ∃ x y : X, IsAsymptoticPairRel G π ε (horoball j) x y := by
  classical
  have : FirstCountableTopology (Metric.HorofunctionCompactification (1 : G)) :=
    Metric.firstCountableTopology_horofunctionCompactification (1 : G)
  let _ : MulAction G (fiberRel π) := fiberRelMulAction hπ.2.2
  have : ContinuousSMul G (fiberRel π) := continuousSMul_fiberRel hπ.2.2
  have : CompactSpace (fiberRel π) := isCompact_iff_compactSpace.mp (isCompact_fiberRel hπ.1)
  let O : Set (fiberRel π) := {p : fiberRel π | p.1.1 ≠ p.1.2}
  have hOopen : IsOpen O :=
    (isClosed_eq (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val)).isOpen_compl
  have hOnotcl : ¬ IsClosed O := fun hcl ↦ hnotbd (isBoundedToOne_of_isClosed_offDiag hπ.1 hcl)
  have hOinv : ∀ g : G, g • O = O := by
    intro g
    ext ⟨⟨x, y⟩, hxy⟩
    simp only [Set.mem_smul_set, O, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨x', y'⟩, hxy'⟩, hne', hEq⟩
      have hx : g • x' = x := congrArg (fun p : fiberRel π ↦ p.1.1) hEq
      have hy : g • y' = y := congrArg (fun p : fiberRel π ↦ p.1.2) hEq
      intro hxy_eq
      exact hne' (MulAction.injective g (hx.trans (hxy_eq.trans hy.symm)))
    · intro hne
      refine ⟨⟨(g⁻¹ • x, g⁻¹ • y), ?_⟩, fun heq ↦ hne (MulAction.injective g⁻¹ heq), ?_⟩
      · change π (g⁻¹ • x) = π (g⁻¹ • y); rw [hπ.2.2, hπ.2.2, hxy]
      · apply Subtype.ext; apply Prod.ext <;> exact smul_inv_smul g _
  have hnotrep : ¬ IsPointwiseRepulsed G ({k} : Set G) O :=
    not_isPointwiseRepulsed_offDiag hd hπ hnotbd hk
  let embPair : G → Metric.HorofunctionCompactification (1 : G) ×
      Metric.HorofunctionCompactification (1 : G) :=
    fun g ↦ (Metric.horofunctionEmb (1 : G) g, Metric.horofunctionEmb (1 : G) g⁻¹)
  let P : Set (Metric.HorofunctionCompactification (1 : G) ×
      Metric.HorofunctionCompactification (1 : G)) :=
    ⋂ R : ℕ, closure (embPair '' ((Metric.closedBall (1 : G) R)ᶜ : Set G))
  have hP_closed : IsClosed P := isClosed_iInter fun _ ↦ isClosed_closure
  have hP_comp : IsCompact P := hP_closed.isCompact
  have hmem_P_iff : ∀ p, p ∈ P ↔
      ∃ g : ℕ → G, Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop ∧
        Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)) atTop (𝓝 p.1) ∧
        Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)⁻¹) atTop (𝓝 p.2) := by
    intro p
    simp only [P, mem_iInter]
    constructor
    · intro hp
      obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 p)
      have hstep : ∀ n : ℕ, ∃ g : G, (n : ℝ) < dist g (1 : G) ∧ embPair g ∈ U n := by
        intro n
        obtain ⟨_, hUmem, g, hgout, rfl⟩ := mem_closure_iff_nhds.mp (hp n) (U n) (hU_basis.mem n)
        exact ⟨g, by simpa only [mem_compl_iff, Metric.mem_closedBall, not_le] using hgout, hUmem⟩
      choose g hgdist hgU using hstep
      have hlim_pair : Tendsto (fun n ↦ embPair (g n)) atTop (𝓝 p) :=
        hU_basis.tendsto_right_iff.mpr fun n _ ↦
          eventually_atTop.mpr ⟨n, fun m hm ↦ hU_basis.antitone hm (hgU m)⟩
      refine ⟨g, ?_, (continuous_fst.tendsto p).comp hlim_pair,
        (continuous_snd.tendsto p).comp hlim_pair⟩
      rw [Filter.tendsto_atTop]
      intro R
      obtain ⟨N, hN⟩ := exists_nat_gt R
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [hgdist n]⟩
    · rintro ⟨g, hdiv, hlim1, hlim2⟩ R
      have hlim_pair : Tendsto (fun n ↦ embPair (g n)) atTop (𝓝 p) := hlim1.prodMk_nhds hlim2
      refine mem_closure_of_tendsto hlim_pair ?_
      filter_upwards [(Filter.tendsto_atTop.mp hdiv ((R : ℝ) + 1))] with n hn
      exact ⟨g n, by simp only [mem_compl_iff, Metric.mem_closedBall, not_le]; linarith, rfl⟩
  have hpair_of_mem_Ainv : ∀ (α : ℝ) (j : Metric.HorofunctionCompactification (1 : G)),
      j ∈ subsetHoroboundary ({g : G | (Metric.horofunctionEmb (1 : G) g).1 k < -α}⁻¹)ᶜ →
      ∃ j', (j, j') ∈ P ∧ -α ≤ j'.1 k := by
    intro α j hj
    obtain ⟨g, hgmem, hdiv, hlim⟩ := (mem_subsetHoroboundary_iff).mp hj
    obtain ⟨j', -, φ, hφ, hlim'⟩ :=
      IsCompact.tendsto_subseq (isCompact_univ (X := Metric.HorofunctionCompactification (1 : G)))
        (x := fun n ↦ Metric.horofunctionEmb (1 : G) (g n)⁻¹) (fun _ ↦ mem_univ _)
    refine ⟨j', (hmem_P_iff (j, j')).mpr ⟨g ∘ φ, hdiv.comp hφ.tendsto_atTop,
      hlim.comp hφ.tendsto_atTop, hlim'⟩, ?_⟩
    have hge_all : ∀ m : ℕ, -α ≤ (Metric.horofunctionEmb (1 : G) (g (φ m))⁻¹).1 k := by
      intro m
      have hnot : ¬ (Metric.horofunctionEmb (1 : G) (g (φ m))⁻¹).1 k < -α := by
        simpa only [mem_compl_iff, Set.mem_inv, Set.mem_ofPred_eq] using hgmem (φ m)
      exact not_lt.mp hnot
    exact ge_of_tendsto (tendsto_eval_of_tendsto hlim' k) (Eventually.of_forall hge_all)
  by_contra hno
  push Not at hno
  have hFne : (frontier O).Nonempty := by
    have hsub : ¬ closure O ⊆ O := fun h ↦ hOnotcl (isClosed_of_closure_subset h)
    rw [Set.not_subset] at hsub
    obtain ⟨p, hpcl, hpnot⟩ := hsub
    exact ⟨p, hpcl, by rwa [hOopen.interior_eq]⟩
  have hFinv : ∀ g : G, g • frontier O = frontier O := by
    intro g
    let h : fiberRel π ≃ₜ fiberRel π := Homeomorph.smul g
    have h1 : h '' frontier O = frontier (h '' O) := h.image_frontier O
    have h2 : h '' O = O := hOinv g
    change h '' frontier O = frontier O
    rwa [h2] at h1
  let U : Set (fiberRel π) := {p : fiberRel π | dist p.1.1 p.1.2 < ε}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_fst.comp continuous_subtype_val).dist
      (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hU_nhds : U ∈ 𝓝ˢ (frontier O) := by
    refine hU_open.mem_nhdsSet.mpr fun ⟨⟨x, y⟩, hxy⟩ ⟨_, hnotint⟩ ↦ ?_
    rw [hOopen.interior_eq] at hnotint
    have hEq : x = y := by by_contra hne; exact hnotint hne
    change dist x y < ε
    rw [hEq, dist_self]; exact hε
  obtain ⟨η, hη, hηsub⟩ : ∃ η > 0, ∀ p : fiberRel π, Metric.infDist p (frontier O) < η → p ∈ U := by
    by_contra h
    push Not at h
    have hstep : ∀ n : ℕ, ∃ p : fiberRel π,
        Metric.infDist p (frontier O) < 1 / ((n : ℝ) + 1) ∧ p ∉ U :=
      fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    choose p hpinf hpnotU using hstep
    obtain ⟨p₀, -, φ, hφ, hlim⟩ :=
      IsCompact.tendsto_subseq (isCompact_univ (X := fiberRel π)) (x := p) (fun _ ↦ mem_univ _)
    have hinf0 : Metric.infDist p₀ (frontier O) = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hlim_inf : Tendsto (fun m ↦ Metric.infDist (p (φ m)) (frontier O)) atTop
          (𝓝 (Metric.infDist p₀ (frontier O))) :=
        ((Metric.continuous_infDist_pt (frontier O)).tendsto p₀).comp hlim
      have hzero : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
      exact le_of_tendsto_of_tendsto hlim_inf hzero (Eventually.of_forall fun m ↦ (hpinf (φ m)).le)
    have hp₀_fr : p₀ ∈ frontier O := (isClosed_frontier.mem_iff_infDist_zero hFne).mpr hinf0
    have hp₀U : p₀ ∈ U := by
      have := mem_nhdsSet_iff_forall.mp hU_nhds p₀ hp₀_fr
      exact mem_of_mem_nhds this
    obtain ⟨m, hmU⟩ := (hlim.eventually (hU_open.mem_nhds hp₀U)).exists
    exact hpnotU (φ m) hmU
  have hK_inf : ∀ j j', (j, j') ∈ P → 0 ≤ j'.1 k →
      ∀ p ∈ O, ∃ g ∈ horoball j, η ≤ Metric.infDist (g • p) (frontier O) := by
    intro j j' hPmem hj'k p hpO
    by_contra hall
    push Not at hall
    obtain ⟨gseq, hdiv, hlim1, hlim2⟩ := (hmem_P_iff (j, j')).mp hPmem
    have hnotmem : k ∉ horoball j' := by
      simp only [mem_horoball_iff, not_lt]; exact hj'k
    refine hno gseq j j' hdiv hlim1 hlim2 hnotmem p.1.1 p.1.2 ⟨hpO, p.2, fun g hg ↦ ?_⟩
    exact (hηsub (g • p) (hall g hg)).le
  obtain ⟨δ₀, hδ₀, hcont_ball⟩ : ∃ δ₀ > 0, ∀ h ∈ Metric.closedBall (1 : G) 1, ∀ p : fiberRel π,
      Metric.infDist p (frontier O) < δ₀ → Metric.infDist (h • p) (frontier O) < η / 2 := by
    have hcomp : IsCompact (Metric.closedBall (1 : G) 1 ×ˢ (Set.univ : Set (fiberRel π))) :=
      (isCompact_closedBall (1 : G) 1).prod isCompact_univ
    have huc : UniformContinuousOn (fun q : G × fiberRel π ↦ q.1 • q.2)
        (Metric.closedBall (1 : G) 1 ×ˢ (Set.univ : Set (fiberRel π))) :=
      hcomp.uniformContinuousOn_of_continuous continuous_smul.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₀, hδ₀, hdist⟩ := huc (η / 2) (half_pos hη)
    refine ⟨δ₀, hδ₀, fun h hh p hp ↦ ?_⟩
    obtain ⟨q, hqF, hpq⟩ := (Metric.infDist_lt_iff hFne).mp hp
    refine (Metric.infDist_lt_iff hFne).mpr ⟨h • q, by rw [← hFinv h]; exact ⟨q, hqF, rfl⟩, ?_⟩
    refine hdist (h, p) ⟨hh, mem_univ p⟩ (h, q) ⟨hh, mem_univ q⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hpq
  let ε₁ : ℝ := min η (min δ₀ 1) / 2
  have hε₁ : 0 < ε₁ := by
    have : 0 < min η (min δ₀ 1) := lt_min hη (lt_min hδ₀ one_pos)
    positivity
  have hε₁_lt_min : ε₁ < min δ₀ 1 := by
    have h1 : min η (min δ₀ 1) ≤ min δ₀ 1 := min_le_right _ _
    have h2 : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
    change min η (min δ₀ 1) / 2 < min δ₀ 1; linarith
  have hε₁_lt_η : ε₁ < η := by
    have h1 : min η (min δ₀ 1) ≤ η := min_le_left _ _
    change min η (min δ₀ 1) / 2 < η; linarith
  have hε₁_lt_δ₀ : ε₁ < δ₀ := hε₁_lt_min.trans_le (min_le_left _ _)
  have hex_alpha_M : ∃ α > 0, ∃ M : ℕ, ∀ j j', (j, j') ∈ P → -α ≤ j'.1 k →
      ∀ p ∈ O,
        (∀ g ∈ horoball j ∩ Metric.ball (1 : G) ((M + 1 : ℕ) : ℝ),
          ∃ h ∈ Metric.ball (1 : G) ε₁, Metric.infDist ((h * g) • p) (frontier O) < δ₀) →
        Metric.infDist p (frontier O) < ε₁ := by
    by_contra h
    push Not at h
    have hstep : ∀ n : ℕ, ∃ j j', (j, j') ∈ P ∧ -(1 / ((n : ℝ) + 1)) ≤ j'.1 k ∧
        ∃ p ∈ O,
          (∀ g ∈ horoball j ∩ Metric.ball (1 : G) ((n + 1 : ℕ) : ℝ),
            ∃ h ∈ Metric.ball (1 : G) ε₁, Metric.infDist ((h * g) • p) (frontier O) < δ₀) ∧
          ε₁ ≤ Metric.infDist p (frontier O) :=
      fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity) n
    choose j j' hP_n hj'_n p hpO hgood hpsep using hstep
    obtain ⟨⟨j₀, j'₀⟩, hP₀, φ₁, hφ₁, hlim_jj'⟩ :=
      hP_comp.tendsto_subseq (x := fun n ↦ (j n, j' n)) hP_n
    obtain ⟨p₀, -, φ₂, hφ₂, hlim_p⟩ :=
      IsCompact.tendsto_subseq (isCompact_univ (X := fiberRel π))
        (x := fun m ↦ p (φ₁ m)) (fun _ ↦ mem_univ _)
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ : StrictMono φ := hφ₁.comp hφ₂
    have hlim_j : Tendsto (fun m ↦ j (φ m)) atTop (𝓝 j₀) :=
      ((continuous_fst.tendsto (j₀, j'₀)).comp hlim_jj').comp hφ₂.tendsto_atTop
    have hlim_j' : Tendsto (fun m ↦ j' (φ m)) atTop (𝓝 j'₀) :=
      ((continuous_snd.tendsto (j₀, j'₀)).comp hlim_jj').comp hφ₂.tendsto_atTop
    have hj'₀_ge : 0 ≤ j'₀.1 k := by
      have hzero : Tendsto (fun m : ℕ ↦ -((1 : ℝ) / ((φ m : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        have hpos_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
        simpa only [neg_zero] using hpos_lim.neg
      exact le_of_tendsto_of_tendsto hzero (tendsto_eval_of_tendsto hlim_j' k)
        (Eventually.of_forall fun m ↦ hj'_n (φ m))
    have hp₀_sep : ε₁ ≤ Metric.infDist p₀ (frontier O) := by
      have hlim_d : Tendsto (fun m ↦ Metric.infDist (p (φ m)) (frontier O)) atTop
          (𝓝 (Metric.infDist p₀ (frontier O))) :=
        ((Metric.continuous_infDist_pt (frontier O)).tendsto p₀).comp hlim_p
      exact ge_of_tendsto hlim_d (Eventually.of_forall fun m ↦ hpsep (φ m))
    have hp₀O : p₀ ∈ O := by
      have hcl : p₀ ∈ closure O :=
        mem_closure_of_tendsto hlim_p (Eventually.of_forall fun m ↦ hpO (φ m))
      by_contra hnot
      have hfr : p₀ ∈ frontier O := ⟨hcl, by rwa [hOopen.interior_eq]⟩
      rw [Metric.infDist_zero_of_mem hfr] at hp₀_sep
      linarith
    obtain ⟨g, hgH₀, hgd₀⟩ := hK_inf j₀ j'₀ hP₀ hj'₀_ge p₀ hp₀O
    have hev_H : ∀ᶠ m in atTop, g ∈ horoball (j (φ m)) :=
      eventually_mem_horoball_of_tendsto hlim_j hgH₀
    obtain ⟨R, hR⟩ := exists_nat_gt (dist g (1 : G))
    have hev_R : ∀ᶠ m in atTop, R ≤ φ m := Filter.tendsto_atTop.mp hφ.tendsto_atTop R
    have hev_lt : ∀ᶠ m in atTop, Metric.infDist (g • p (φ m)) (frontier O) < η / 2 := by
      filter_upwards [hev_H, hev_R] with m hmH hmR
      have hgball : g ∈ Metric.ball (1 : G) ((φ m + 1 : ℕ) : ℝ) := by
        rw [Metric.mem_ball]
        have h1 : (R : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr hmR
        push_cast; linarith
      obtain ⟨h, hhball, hdist_hg⟩ := hgood (φ m) g ⟨hmH, hgball⟩
      have hhinv : h⁻¹ ∈ Metric.closedBall (1 : G) 1 := by
        rw [Metric.mem_closedBall, dist_inv_one hd]
        exact (Metric.mem_ball.mp hhball).le.trans (hε₁_lt_min.trans_le (min_le_right _ _)).le
      have hstep_d := hcont_ball h⁻¹ hhinv ((h * g) • p (φ m)) hdist_hg
      simpa only [← mul_smul, inv_mul_cancel_left] using hstep_d
    have hlim_g : Tendsto (fun m ↦ Metric.infDist (g • p (φ m)) (frontier O)) atTop
        (𝓝 (Metric.infDist (g • p₀) (frontier O))) :=
      ((Metric.continuous_infDist_pt (frontier O)).comp (continuous_const_smul g)).tendsto p₀
        |>.comp hlim_p
    have hle_half : Metric.infDist (g • p₀) (frontier O) ≤ η / 2 :=
      le_of_tendsto hlim_g (hev_lt.mono fun _ h ↦ h.le)
    linarith
  obtain ⟨α, hα, M, hMprop⟩ := hex_alpha_M
  let G₀ : Set G := {g : G | (Metric.horofunctionEmb (1 : G) g).1 k < -α}
  let A : Set G := G₀ᶜ
  have hAinv : A⁻¹ = (G₀⁻¹)ᶜ := by ext g; simp [A]
  have hA_unb : ¬ Bornology.IsBounded A := by
    intro hbd
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (1 : G)
    obtain ⟨n, hdist_gt, hhoro_ge⟩ := exists_zpow_outside_ball_horo_ge hd hk R hα.le
    have hmemA : k⁻¹ ^ n ∈ A := by
      simp only [A, G₀, mem_compl_iff, Set.mem_ofPred_eq, not_lt]; exact hhoro_ge
    have hle : dist (k⁻¹ ^ n) (1 : G) ≤ R := Metric.mem_closedBall.mp (hR hmemA)
    linarith
  have hAc_unb : ¬ Bornology.IsBounded (G₀⁻¹)ᶜ := by
    rw [← hAinv, not_isBounded_inv_iff hd]; exact hA_unb
  obtain ⟨n₀, hn₀⟩ :=
    exists_horoball_closure_inter_closedBall_mul_subset hd A (M := ((M + 1 : ℕ) : ℝ)) hε₁
  have hG₀_bound : ∀ j ∈ subsetHoroboundary G₀, j.1 (k⁻¹)⁻¹ < -(α / 2) := by
    intro j hj
    rw [inv_inv]
    obtain ⟨g, hgG₀, -, hlim⟩ := (mem_subsetHoroboundary_iff).mp hj
    have hle : j.1 k ≤ -α :=
      le_of_tendsto (tendsto_eval_of_tendsto hlim k) (Eventually.of_forall fun n ↦ (hgG₀ n).le)
    linarith
  obtain ⟨m₁, hm₁⟩ := exists_subset_inter_ball_mul_subset_ball hd hG₀_bound
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((n₀ : ℝ) + dist k⁻¹ (1 : G))
  let n₁ : ℕ := max m₁ m₂
  have hn1_lem : ∀ r : ℝ, (n₁ : ℝ) ≤ r →
      (· * k⁻¹) '' (G₀ ∩ Metric.ball (1 : G) (r + α / 2)) ⊆ Metric.ball (1 : G) r :=
    fun r hr ↦ hm₁ r ((Nat.cast_le.mpr (le_max_left m₁ m₂)).trans hr)
  have hn1_ball : Metric.closedBall k⁻¹ (n₀ : ℝ) ⊆ Metric.ball (1 : G) (n₁ : ℝ) := by
    intro z hz
    rw [Metric.mem_ball]
    have hz' : dist z k⁻¹ ≤ (n₀ : ℝ) := Metric.mem_closedBall.mp hz
    have htri : dist z (1 : G) ≤ dist z k⁻¹ + dist k⁻¹ (1 : G) := dist_triangle _ _ _
    have hmax : (m₂ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast le_max_right m₁ m₂
    linarith
  obtain ⟨δ, hδ, hδcont⟩ : ∃ δ > 0, ∀ g ∈ Metric.closedBall (1 : G) (n₁ : ℝ), ∀ p : fiberRel π,
      Metric.infDist p (frontier O) < δ → Metric.infDist (g • p) (frontier O) < ε₁ := by
    have hcomp : IsCompact (Metric.closedBall (1 : G) (n₁ : ℝ) ×ˢ (Set.univ : Set (fiberRel π))) :=
      (isCompact_closedBall (1 : G) (n₁ : ℝ)).prod isCompact_univ
    have huc : UniformContinuousOn (fun q : G × fiberRel π ↦ q.1 • q.2)
        (Metric.closedBall (1 : G) (n₁ : ℝ) ×ˢ (Set.univ : Set (fiberRel π))) :=
      hcomp.uniformContinuousOn_of_continuous continuous_smul.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hdist⟩ := huc ε₁ hε₁
    refine ⟨δ, hδ, fun g hg p hp ↦ ?_⟩
    obtain ⟨q, hqF, hpq⟩ := (Metric.infDist_lt_iff hFne).mp hp
    refine (Metric.infDist_lt_iff hFne).mpr ⟨g • q, by rw [← hFinv g]; exact ⟨q, hqF, rfl⟩, ?_⟩
    refine hdist (g, p) ⟨hg, mem_univ p⟩ (g, q) ⟨hg, mem_univ q⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hpq
  have hstep_ball : ∀ p ∈ O, ∀ R : ℝ, (n₁ : ℝ) ≤ R → ∀ g₀ : G,
      Metric.ball g₀ R ⊆ {g : G | Metric.infDist (g • p) (frontier O) < ε₁} →
      Metric.ball (k⁻¹ * g₀) (R + α / 2) ⊆
        {g : G | Metric.infDist (g • p) (frontier O) < ε₁} := by
    intro p hpO R hR g₀ hball
    let C : Set G := {g : G | Metric.infDist (g • p) (frontier O) < ε₁}
    have hC_open : IsOpen C :=
      isOpen_lt ((Metric.continuous_infDist_pt (frontier O)).comp
        (continuous_smul.comp (continuous_id.prodMk continuous_const))) continuous_const
    have hP_step : ∀ g : G, (∃ j ∈ subsetHoroboundary (G₀⁻¹)ᶜ,
        (· * g) '' (horoball j ∩ Metric.ball (1 : G) ((M + 1 : ℕ) : ℝ)) ⊆
          Metric.ball (1 : G) ε₁ * C) → g ∈ C := by
      rintro g ⟨j, hj, hsub⟩
      obtain ⟨j', hPmem, hj'k⟩ := hpair_of_mem_Ainv α j hj
      have hgpO : g • p ∈ O := by rw [← hOinv g]; exact ⟨p, hpO, rfl⟩
      refine hMprop j j' hPmem hj'k (g • p) hgpO fun h hh ↦ ?_
      have hhg : h * g ∈ Metric.ball (1 : G) ε₁ * C := hsub ⟨h, hh, rfl⟩
      rw [mem_ball_one_mul_iff hd] at hhg
      rcases hhg with ⟨u, huC, hdist_u⟩
      let hε_elem : G := u * (h * g)⁻¹
      have hhε_ball : hε_elem ∈ Metric.ball (1 : G) ε₁ := by
        rw [Metric.mem_ball]
        calc
          dist (u * (h * g)⁻¹) (1 : G) = dist (u * (h * g)⁻¹ * (h * g)) (1 * (h * g)) :=
            (hd _ _ _).symm
          _ = dist u (h * g) := by rw [inv_mul_cancel_right, one_mul]
          _ = dist (h * g) u := dist_comm _ _
          _ < ε₁ := hdist_u
      refine ⟨hε_elem, hhε_ball, ?_⟩
      have hmul_eq : (hε_elem * h) • (g • p) = u • p := by
        rw [← mul_smul, mul_assoc, show hε_elem * (h * g) = u from inv_mul_cancel_right u _]
      rw [hmul_eq]
      exact huC.trans hε₁_lt_δ₀
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨h₁, hh₁_ball, hh₁_notC⟩ := hnot
    let K_bad : Set G := Cᶜ ∩ Metric.closedBall (k⁻¹ * g₀) (dist h₁ (k⁻¹ * g₀))
    have hKbad_comp : IsCompact K_bad :=
      (isCompact_closedBall (k⁻¹ * g₀) (dist h₁ (k⁻¹ * g₀))).inter_left hC_open.isClosed_compl
    have hKbad_ne : K_bad.Nonempty := ⟨h₁, hh₁_notC, Metric.mem_closedBall.mpr le_rfl⟩
    obtain ⟨h_star, hh_star_mem, hh_star_min⟩ :=
      hKbad_comp.exists_isMinOn hKbad_ne
        (continuous_id.dist (continuous_const (y := k⁻¹ * g₀))).continuousOn
    have hball_sub_C : Metric.ball (k⁻¹ * g₀) (dist h_star (k⁻¹ * g₀)) ⊆ C := by
      intro z hz
      by_contra hznotC
      have hz_in : z ∈ K_bad :=
        ⟨hznotC, Metric.mem_closedBall.mpr
          ((Metric.mem_ball.mp hz).le.trans (Metric.mem_closedBall.mp hh_star_mem.2))⟩
      have hle_min : dist h_star (k⁻¹ * g₀) ≤ dist z (k⁻¹ * g₀) := hh_star_min hz_in
      linarith [Metric.mem_ball.mp hz]
    have hdist_lt_Reta : dist h_star (k⁻¹ * g₀) < R + α / 2 :=
      (Metric.mem_closedBall.mp hh_star_mem.2).trans_lt (Metric.mem_ball.mp hh₁_ball)
    have hcb_sub_C : Metric.closedBall (k⁻¹ * g₀) (n₀ : ℝ) ⊆ C := by
      intro z hz
      apply hball
      rw [mem_ball_iff_mul_inv hd]
      have hz' : z * g₀⁻¹ ∈ Metric.closedBall k⁻¹ (n₀ : ℝ) := by
        rw [Metric.mem_closedBall] at hz ⊢
        have heq : dist (z * g₀⁻¹) k⁻¹ = dist z (k⁻¹ * g₀) := by
          simpa only [mul_inv_cancel_right] using hd z (k⁻¹ * g₀) g₀⁻¹
        rwa [heq]
      exact Metric.ball_subset_ball hR (hn1_ball hz')
    have hgt_n₀ : (n₀ : ℝ) < dist h_star (k⁻¹ * g₀) := by
      by_contra hle
      push Not at hle
      exact hh_star_mem.1 (hcb_sub_C (Metric.mem_closedBall.mpr hle))
    by_cases hA_mem : h_star * (k⁻¹ * g₀)⁻¹ ∈ A
    · have hh_star_in : h_star ∈ (· * (k⁻¹ * g₀)) '' A :=
        ⟨h_star * (k⁻¹ * g₀)⁻¹, hA_mem, inv_mul_cancel_right h_star (k⁻¹ * g₀)⟩
      obtain ⟨j, hjAinv, hsub⟩ := hn₀ (k⁻¹ * g₀) h_star hh_star_in hgt_n₀.le
      rw [hAinv] at hjAinv
      have hstar_in_C : h_star ∈ C := hP_step h_star ⟨j, hjAinv, by
        rintro _ ⟨h, hh, rfl⟩
        have h1 : h * h_star ∈
            Metric.ball (1 : G) ε₁ * Metric.ball (k⁻¹ * g₀) (dist h_star (k⁻¹ * g₀)) :=
          hsub ⟨h, ⟨subset_closure hh.1, Metric.ball_subset_closedBall hh.2⟩, rfl⟩
        exact Set.mul_subset_mul_left hball_sub_C h1⟩
      exact hh_star_mem.1 hstar_in_C
    · have hG₀_mem : h_star * (k⁻¹ * g₀)⁻¹ ∈ G₀ := by
        simpa only [A, mem_compl_iff, not_not] using hA_mem
      have hball_mem : h_star * (k⁻¹ * g₀)⁻¹ ∈ Metric.ball (1 : G) (R + α / 2) := by
        rw [← mem_ball_iff_mul_inv hd]; exact hdist_lt_Reta
      have hprod_in : (h_star * (k⁻¹ * g₀)⁻¹) * k⁻¹ ∈ Metric.ball (1 : G) R :=
        hn1_lem R hR ⟨h_star * (k⁻¹ * g₀)⁻¹, ⟨hG₀_mem, hball_mem⟩, rfl⟩
      have hmul_simp : (h_star * (k⁻¹ * g₀)⁻¹) * k⁻¹ = h_star * g₀⁻¹ := by group
      rw [hmul_simp, ← mem_ball_iff_mul_inv hd] at hprod_in
      exact hh_star_mem.1 (hball hprod_in)
  have hind : ∀ m : ℕ, ∀ p ∈ O, Metric.infDist p (frontier O) < δ →
      Metric.ball (k⁻¹ ^ m) ((n₁ : ℝ) + (m : ℝ) * (α / 2)) ⊆
        {g : G | Metric.infDist (g • p) (frontier O) < ε₁} := by
    intro m p hpO hpδ
    induction m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
      intro g hg
      exact hδcont g (Metric.ball_subset_closedBall hg) p hpδ
    | succ m ih =>
      have hR_ge : (n₁ : ℝ) ≤ (n₁ : ℝ) + (m : ℝ) * (α / 2) := by
        have : 0 ≤ (m : ℝ) * (α / 2) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
        linarith
      have hstep := hstep_ball p hpO ((n₁ : ℝ) + (m : ℝ) * (α / 2)) hR_ge (k⁻¹ ^ m) ih
      have hrad : (n₁ : ℝ) + ((m + 1 : ℕ) : ℝ) * (α / 2) =
          ((n₁ : ℝ) + (m : ℝ) * (α / 2)) + α / 2 := by push_cast; ring
      rw [pow_succ', hrad]
      exact hstep
  obtain ⟨p, hpO, hinf_visits⟩ :=
    not_isPointwiseRepulsed_iff_exists_infinite_visits.mp hnotrep δ hδ
  have hall : ∀ h : G, Metric.infDist (h • p) (frontier O) < ε₁ := by
    intro h
    obtain ⟨K_len, hK_len⟩ := exists_nat_gt ((dist h (1 : G) - (n₁ : ℝ)) / (α / 2))
    have hfin_short : ((fun m : ℕ ↦ k ^ m) '' (Finset.range (K_len + 1) : Set ℕ)).Finite :=
      (Finset.finite_toSet _).image _
    obtain ⟨g_tilde, ⟨hg_mem, hg_dist⟩, hg_long⟩ := (hinf_visits.sdiff hfin_short).nonempty
    have hex_pow : ∃ m : ℕ, k ^ m = g_tilde := by
      rw [Submonoid.mem_closure_singleton] at hg_mem
      exact hg_mem
    obtain ⟨m, rfl⟩ := hex_pow
    have hm_gt : K_len < m := by
      by_contra hle
      push Not at hle
      exact hg_long ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), rfl⟩
    have hkpO : (k ^ m) • p ∈ O := by rw [← hOinv (k ^ m)]; exact ⟨p, hpO, rfl⟩
    have hball_y := hind m ((k ^ m) • p) hkpO hg_dist
    have hmem_ball : h * (k ^ m)⁻¹ ∈ Metric.ball (k⁻¹ ^ m) ((n₁ : ℝ) + (m : ℝ) * (α / 2)) := by
      rw [inv_pow, Metric.mem_ball]
      have hdist_eq : dist (h * (k ^ m)⁻¹) (k ^ m)⁻¹ = dist h (1 : G) := by
        simpa only [one_mul] using hd h 1 (k ^ m)⁻¹
      rw [hdist_eq]
      have h1 : (K_len : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm_gt
      have h2 : dist h (1 : G) - (n₁ : ℝ) < (K_len : ℝ) * (α / 2) :=
        (div_lt_iff₀ (half_pos hα)).mp hK_len
      nlinarith
    have hres : Metric.infDist ((h * (k ^ m)⁻¹) • ((k ^ m) • p)) (frontier O) < ε₁ :=
      hball_y hmem_ball
    simpa only [← mul_smul, inv_mul_cancel_right] using hres
  have hex_seq0 : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) < dist (k⁻¹ ^ m) (1 : G) ∧
      0 ≤ (Metric.horofunctionEmb (1 : G) (k⁻¹ ^ m)).1 k := by
    intro n
    simpa only [neg_zero] using exists_zpow_outside_ball_horo_ge hd hk (n : ℝ) le_rfl
  choose mseq hm_dist hm_ge using hex_seq0
  let gseq0 : ℕ → G := fun n ↦ (k⁻¹ ^ mseq n)⁻¹
  have hdiv0 : Tendsto (fun n ↦ dist (gseq0 n) (1 : G)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      change R ≤ dist (k⁻¹ ^ mseq n)⁻¹ (1 : G)
      rw [dist_inv_one hd]
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [hm_dist n]⟩
  obtain ⟨⟨j₀, j'₀⟩, -, φ, hφ, hlim0⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ (X := Metric.HorofunctionCompactification (1 : G) ×
      Metric.HorofunctionCompactification (1 : G))) (x := fun n ↦ embPair (gseq0 n))
      (fun _ ↦ mem_univ _)
  have hP0 : (j₀, j'₀) ∈ P := (hmem_P_iff (j₀, j'₀)).mpr
    ⟨gseq0 ∘ φ, hdiv0.comp hφ.tendsto_atTop,
      (continuous_fst.tendsto _).comp hlim0, (continuous_snd.tendsto _).comp hlim0⟩
  have hj'0_ge : 0 ≤ j'₀.1 k := by
    have hlim' : Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : G) (k⁻¹ ^ mseq (φ n))).1 k) atTop
        (𝓝 (j'₀.1 k)) := by
      have hraw : Tendsto (fun n ↦ (embPair (gseq0 (φ n))).2.1 k) atTop (𝓝 (j'₀.1 k)) :=
        tendsto_eval_of_tendsto ((continuous_snd.tendsto _).comp hlim0) k
      simpa only [embPair, gseq0, inv_inv] using hraw
    exact ge_of_tendsto hlim' (Eventually.of_forall fun n ↦ hm_ge (φ n))
  obtain ⟨g, -, hge⟩ := hK_inf j₀ j'₀ hP0 hj'0_ge p hpO
  linarith [hall g]

/-- **Theorem 4.4 (`theo:factors_general`)**: Let $\pi : (X, T, G) \to (Y, S, G)$ be a factor
map where $G$ is a group with a proper right-invariant metric for which inversion $g \mapsto g^{-1}$
is an isometry. Assume $\pi$ is not bounded to one, and let $k \in G$ generate an unbounded
subgroup $\langle k \rangle$. Then for every $\varepsilon > 0$ there exists a horofunction
$j \in \partial G$ whose horoball $H = \{j < 0\}$ does not contain $k$ and admits an
$(\varepsilon, H)$-asymptotic pair $(x, y)$ relative to $\pi$. -/
theorem exists_directed_asymptotic_pair_rel
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    (hinv : ∀ x y : G, dist x⁻¹ y⁻¹ = dist x y)
    {π : X → Y} (hπ : IsFactorMap G π) (hnotbd : ¬ IsBoundedToOne π)
    {k : G} (hk : ¬ Bornology.IsBounded (Subgroup.zpowers k : Set G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ∈ groupHoroboundary G, k ∉ horoball j ∧
      ∃ x y : X, IsAsymptoticPairRel G π ε (horoball j) x y := by
  have hk_inv : ¬ Bornology.IsBounded (Subgroup.zpowers k⁻¹ : Set G) := by
    rwa [Subgroup.zpowers_inv]
  obtain ⟨g, j, j', hdiv, hlim, hlim', hk'not, x, y, hpair⟩ :=
    exists_directed_asymptotic_pair_rel_general hd hπ hnotbd hk_inv hε
  refine ⟨j, (mem_groupHoroboundary_iff).mpr ⟨g, hdiv, hlim⟩, ?_, x, y, hpair⟩
  have heq_val : j.1 k = j'.1 k⁻¹ := by
    have h1 : Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : G) (g n)).1 k) atTop (𝓝 (j.1 k)) :=
      tendsto_eval_of_tendsto hlim k
    have h2 : Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : G) (g n)⁻¹).1 k⁻¹) atTop
        (𝓝 (j'.1 k⁻¹)) :=
      tendsto_eval_of_tendsto hlim' k⁻¹
    have hpt : ∀ n, (Metric.horofunctionEmb (1 : G) (g n)).1 k =
        (Metric.horofunctionEmb (1 : G) (g n)⁻¹).1 k⁻¹ := by
      intro n
      simp only [Metric.horofunctionEmb_apply]
      rw [← hinv k (g n), dist_comm (1 : G) (g n), dist_comm (1 : G) (g n)⁻¹, dist_inv_one hd]
    simp only [hpt] at h1
    exact tendsto_nhds_unique h1 h2
  simp only [mem_horoball_iff, not_lt] at hk'not ⊢
  rw [heq_val]
  exact hk'not

end ExistenceAsymptotics


end Papers.arxiv_2210_00115
