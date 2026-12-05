module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00268.TreeExtension
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Data.Nat.Pairing

/-!
# Topological and Algebraic Genericity of the Upper-Density-One Class $X(T, E)$

This module establishes the topological Baire-category and linear-algebraic genericity properties
of the class $X(T, E) \subseteq H(T, E)$ of generalized harmonic functions on a locally finite
rooted tree $(T, x_0)$ whose boundary level-evaluation hitting sets
$\{n \ge 1 \mid \omega_n(f) \in U\}$ have upper natural density equal to $1$ for every nonempty
open set $U \subseteq L^0(\partial T, E)$:

1. **Topological genericity in $H(T, E)$**: `upperDensityOneSet` ($X(T, E)$ as a subset of
   `harmonicSubmodule`), `isGδ_isUpperDensityOne` ($X(T, E)$ is a $G_\delta$ subset of $H(T, E)$),
   `dense_isUpperDensityOne` ($X(T, E)$ is dense in $H(T, E)$ for any separable metrizable
   complex topological vector space $E$, without completeness), and
   `isGδ_and_dense_isUpperDensityOne`.
2. **Linearity on sequence-universal harmonic functions**:
   `span_subset_isUpperDensityOne_union_zero` — if $f = (f_n)_{n \in \mathbb{N}} \in
   X(T, E^{\mathbb{N}})$ for a complex normed space $E$, then
   $\mathrm{span}_{\mathbb{C}}\{f_n : n \in \mathbb{N}\} \subseteq X(T, E) \cup \{0\}$.
3. **Dense sequence in $H(T, E)$ belonging to $X(T, E^{\mathbb{N}})$**:
   `exists_dense_seq_in_isUpperDensityOne` — for a separable complex normed space $E$, there
   exists $f \in X(T, E^{\mathbb{N}})$ whose coordinate sequence is dense in $H(T, E)$.
4. **Algebraic genericity of $X(T, E)$**: `exists_dense_submodule_upperDensityOne` — for a
   separable complex normed space $E$, there exists a dense $\mathbb{C}$-linear subspace
   $F \subseteq H(T, E)$ with $F \subseteq X(T, E) \cup \{0\}$.

## Main declarations

- `upperDensityOneSet`, `mem_upperDensityOneSet_iff`, `isGδ_isUpperDensityOne`,
  `dense_isUpperDensityOne`, `isGδ_and_dense_isUpperDensityOne`.
- `span_subset_isUpperDensityOne_union_zero`.
- `exists_dense_seq_in_isUpperDensityOne`.
- `exists_dense_submodule_upperDensityOne`.

## Source correspondence

Corresponds to `article.tex`:
- Section 2: `upperDensityOneSet`, `isGδ_isUpperDensityOne`,
  `dense_isUpperDensityOne`, `isGδ_and_dense_isUpperDensityOne`.
- Section 3: `span_subset_isUpperDensityOne_union_zero`.
- Section 3: `exists_dense_seq_in_isUpperDensityOne`.
- Section 3: `exists_dense_submodule_upperDensityOne`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Papers.arxiv_2201_00268

namespace Papers.arxiv_2201_00268

/-! ### 1. Topological Genericity (`IsGδ` and `Dense`) of $X(T, E)$ in $H(T, E)$ -/

section TopologicalGenericity

/-- The class $X(T, E) \subseteq H(T, E)$ of generalized harmonic functions whose boundary
level-evaluation hitting sets $\{n \ge 1 \mid \omega_n(f) \in U\}$ have upper natural density $1$
for every nonempty open set $U \subseteq L^0(\partial T, E)$. -/
def upperDensityOneSet {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) (w : V → V → ℂ)
    (E : Type*) [MetricSpace E] [AddCommGroup E] [Module ℂ E] :
    Set (harmonicSubmodule T hT x₀ w E) :=
  {f : harmonicSubmodule T hT x₀ w E | IsUpperDensityOne T hT x₀ q hq_pos hq_sum (f : V → E)}

/-- Membership in `upperDensityOneSet` is equivalent to `IsUpperDensityOne` for the underlying
function. -/
@[simp]
theorem mem_upperDensityOneSet_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) (w : V → V → ℂ)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    (f : harmonicSubmodule T hT x₀ w E) :
    f ∈ upperDensityOneSet T hT x₀ q hq_pos hq_sum w E ↔
      IsUpperDensityOne T hT x₀ q hq_pos hq_sum (f : V → E) :=
  Iff.rfl

/-- When $E$ is a separable metric space equipped with a complex vector space structure,
$X(T, E)$ is a $G_\delta$ subset of $H(T, E)$. -/
theorem isGδ_isUpperDensityOne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) (w : V → V → ℂ)
    (E : Type*) [MetricSpace E] [AddCommGroup E] [Module ℂ E] [SeparableSpace E] :
    IsGδ (upperDensityOneSet T hT x₀ q hq_pos hq_sum w E) := by
  classical
  obtain ⟨K, h, hK, hdense⟩ := exists_dense_seq_L0Boundary T hT x₀ q hq_pos hq_sum (E := E)
  let ψ : ℕ → L0Boundary T hT x₀ q hq_pos hq_sum E :=
    fun m ↦ L0Prob.mk (h m) (hK m).aestronglyMeasurable
  let evalHarm : ℕ → harmonicSubmodule T hT x₀ w E → L0Boundary T hT x₀ q hq_pos hq_sum E :=
    fun n f ↦ levelEval T hT x₀ q hq_pos hq_sum n (f : V → E)
  let hitSet :
      harmonicSubmodule T hT x₀ w E → Set (L0Boundary T hT x₀ q hq_pos hq_sum E) → Set ℕ :=
    fun f U ↦ {n : ℕ | 0 < n ∧ evalHarm n f ∈ U}
  let G : ℕ → ℕ → ℕ → ℕ → Set (harmonicSubmodule T hT x₀ w E) := fun m k r M ↦
    {f | ∃ N : ℕ, M < N ∧ 1 - 1 / ((r + 1 : ℕ) : ℝ) <
      ProbabilityTheory.natInitialDensity
        (hitSet f (Metric.ball (ψ m) (1 / ((k + 1 : ℕ) : ℝ)))) N}
  have hG_open : ∀ m k r M, IsOpen (G m k r M) := by
    intro m k r M
    rw [isOpen_iff_forall_mem_open]
    rintro f₀ ⟨N, hMN, hdens⟩
    let B := Metric.ball (ψ m) (1 / ((k + 1 : ℕ) : ℝ))
    let I : Finset ℕ := (Finset.range N).filter (fun n ↦ n ∈ hitSet f₀ B)
    let W : Set (harmonicSubmodule T hT x₀ w E) :=
      ⋂ n ∈ I, (evalHarm n) ⁻¹' B
    have hW_sub : W ⊆ G m k r M := by
      intro f hf
      refine ⟨N, hMN, hdens.trans_le ?_⟩
      rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialDensity_def]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg N)
      rw [ProbabilityTheory.natInitialCount_eq_card_filter,
        ProbabilityTheory.natInitialCount_eq_card_filter]
      refine Finset.card_le_card fun n hn ↦ ?_
      obtain ⟨hn_range, hn_pos, _⟩ := Finset.mem_filter.mp hn
      have hf_n : evalHarm n f ∈ B := by
        have hmem := Set.mem_iInter₂.mp hf n hn
        exact hmem
      exact Finset.mem_filter.mpr ⟨hn_range, hn_pos, hf_n⟩
    have hW_open : IsOpen W := by
      refine (Finset.finite_toSet I).isOpen_biInter fun n _ ↦ ?_
      exact Metric.isOpen_ball.preimage
        ((continuous_levelEval T hT x₀ q hq_pos hq_sum n).comp continuous_subtype_val)
    have hf₀_W : f₀ ∈ W := by
      refine Set.mem_iInter₂.mpr fun n hn ↦ ?_
      exact (Finset.mem_filter.mp hn).2.2
    exact ⟨W, hW_sub, hW_open, hf₀_W⟩
  have heq : upperDensityOneSet T hT x₀ q hq_pos hq_sum w E =
      ⋂ p : ℕ × ℕ × ℕ × ℕ, G p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    ext f
    simp only [mem_upperDensityOneSet_iff, isUpperDensityOne_def, Set.mem_iInter, Prod.forall]
    constructor
    · intro hf m k r M
      let B := Metric.ball (ψ m) (1 / ((k + 1 : ℕ) : ℝ))
      have hB_ne : B.Nonempty := ⟨ψ m, Metric.mem_ball_self (by positivity)⟩
      have hupper : Dynamics.upperNaturalDensity (hitSet f B) = 1 :=
        hf B hB_ne Metric.isOpen_ball
      rw [ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity] at hupper
      have hlt : 1 - 1 / ((r + 1 : ℕ) : ℝ) <
          Filter.limsup (ProbabilityTheory.natInitialDensity (hitSet f B)) Filter.atTop := by
        rw [hupper]
        linarith [show (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) by positivity]
      have hfreq := Filter.frequently_lt_of_lt_limsup
        (ProbabilityTheory.isCoboundedUnder_le_natInitialDensity (hitSet f B)) hlt
      obtain ⟨N, hNM, hNdens⟩ := (Filter.frequently_atTop.mp hfreq) (M + 1)
      exact ⟨N, by omega, hNdens⟩
    · intro hf U ⟨φ, hφ⟩ hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU φ hφ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hdense φ (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
      rw [dist_comm] at hm
      let B := Metric.ball (ψ m) (1 / ((k + 1 : ℕ) : ℝ))
      have hBU : B ⊆ U := by
        intro χ hχ
        refine hball (Metric.mem_ball.mpr ?_)
        have h1 : dist χ (ψ m) < 1 / ((k + 1 : ℕ) : ℝ) := Metric.mem_ball.mp hχ
        have h2 : dist (ψ m) φ < 1 / ((k + 1 : ℕ) : ℝ) := hm
        have h3 : (1 / ((k + 1 : ℕ) : ℝ) : ℝ) < ε / 2 := by simpa using hk
        exact (dist_triangle χ (ψ m) φ).trans_lt (by linarith)
      have hsub : hitSet f B ⊆ hitSet f U := fun n ⟨hn0, hnB⟩ ↦ ⟨hn0, hBU hnB⟩
      have hlim_le :
          Filter.limsup (ProbabilityTheory.natInitialDensity (hitSet f B)) Filter.atTop ≥ 1 := by
        have hr_le : ∀ r : ℕ, 1 - 1 / ((r + 1 : ℕ) : ℝ) ≤
            Filter.limsup (ProbabilityTheory.natInitialDensity (hitSet f B)) Filter.atTop := by
          intro r
          refine Filter.le_limsup_of_frequently_le ?_
            (ProbabilityTheory.isBoundedUnder_le_natInitialDensity (hitSet f B))
          rw [Filter.frequently_atTop]
          intro M
          obtain ⟨N, hMN, hNdens⟩ := hf m k r M
          exact ⟨N, hMN.le, hNdens.le⟩
        have htend : Tendsto (fun r : ℕ ↦ (1 : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))
            Filter.atTop (𝓝 (1 - 0)) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [sub_zero] at htend
        exact le_of_tendsto htend (Eventually.of_forall hr_le)
      rw [← ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity] at hlim_le
      exact le_antisymm (Dynamics.upperNaturalDensity_le_one _)
        (hlim_le.trans (Dynamics.upperNaturalDensity_mono hsub))
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun p ↦ hG_open p.1 p.2.1 p.2.2.1 p.2.2.2

/-- When $E$ is a separable metric space equipped with a complex vector space structure,
$X(T, E)$ is dense in $H(T, E)$. -/
theorem dense_isUpperDensityOne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    (E : Type*) [MetricSpace E] [AddCommGroup E] [Module ℂ E] [SeparableSpace E] :
    Dense (upperDensityOneSet T hT x₀ q hq_pos hq_sum w E) := by
  classical
  let _ := harmonicSubmoduleMetricSpace T hT x₀ hBranch w E
  have hw_abs : ∀ x, w x (absorbingChild T hT x₀ hBranch q x) ≠ 0 :=
    fun x ↦ hw_ne x _ (absorbingChild_mem T hT x₀ hBranch q x)
  rw [Metric.dense_iff]
  intro f₀ ε hε
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let N₀ : ℕ := (Finset.range J).sup (fun j ↦ T.dist x₀ (vertexEnum T hT x₀ hBranch j))
  obtain ⟨K, h, hK, hdense⟩ := exists_dense_seq_L0Boundary T hT x₀ q hq_pos hq_sum (E := E)
  let ψ : ℕ → L0Boundary T hT x₀ q hq_pos hq_sum E :=
    fun m ↦ L0Prob.mk (h m) (hK m).aestronglyMeasurable
  let pairSeq : ℕ → ℕ × ℕ := fun k ↦ ((Nat.unpair k).1, (Nat.unpair (Nat.unpair k).2).1)
  have ht_ex : ∀ j : ℕ, ∃ t : ℕ, (1 / 2 : ℝ) ^ t < 1 / ((j + 1 : ℕ) : ℝ) :=
    fun j ↦ exists_pow_lt_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  choose tSeq htSeq using ht_ex
  let stepPair : ℕ → (V → E) × ℕ → (V → E) × ℕ := fun k p ↦
    let m := (pairSeq k).1
    let j := (pairSeq k).2
    let L := max p.2 (K m)
    (concentrateExtend T hT x₀ hBranch q w p.1 (sectorVal T hT x₀ q hq_pos hq_sum (h m)) L,
      (k + 1) * (L + tSeq j + 1))
  let seq : ℕ → (V → E) × ℕ := Nat.rec ((f₀ : V → E), N₀) stepPair
  let g : ℕ → V → E := fun k ↦ (seq k).1
  let M : ℕ → ℕ := fun k ↦ (seq k).2
  have hM_succ : ∀ k : ℕ, M (k + 1) =
      (k + 1) * (max (M k) (K (pairSeq k).1) + tSeq (pairSeq k).2 + 1) :=
    fun _ ↦ rfl
  have hg_succ : ∀ k : ℕ, g (k + 1) = concentrateExtend T hT x₀ hBranch q w (g k)
      (sectorVal T hT x₀ q hq_pos hq_sum (h (pairSeq k).1)) (max (M k) (K (pairSeq k).1)) :=
    fun _ ↦ rfl
  have hM_strict : StrictMono M := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [hM_succ k]
    have h1 : M k ≤ max (M k) (K (pairSeq k).1) := le_max_left _ _
    have h2 : max (M k) (K (pairSeq k).1) <
        max (M k) (K (pairSeq k).1) + tSeq (pairSeq k).2 + 1 := by omega
    have h3 : max (M k) (K (pairSeq k).1) + tSeq (pairSeq k).2 + 1 ≤
        (k + 1) * (max (M k) (K (pairSeq k).1) + tSeq (pairSeq k).2 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega
  have hg_stab : ∀ {a b : ℕ} {x : V}, a ≤ b → T.dist x₀ x ≤ M a → g b x = g a x := by
    intro a b x hab hx
    induction b with
    | zero => obtain rfl := Nat.le_zero.mp hab; rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hak : a ≤ k := by omega
        have hxk : T.dist x₀ x ≤ max (M k) (K (pairSeq k).1) :=
          hx.trans ((hM_strict.monotone hak).trans (le_max_left _ _))
        rw [hg_succ k, concentrateExtend_eq_of_dist_le T hT x₀ hBranch q w _ _ hxk, ih hak]
  have hg_harm : ∀ k : ℕ, IsHarmonic T hT x₀ w (g k) := by
    intro k
    induction k with
    | zero => exact f₀.2
    | succ k ih =>
      rw [hg_succ k]
      exact isHarmonic_concentrateExtend T hT x₀ hBranch q w hw_abs ih _ _
  let fFun : V → E := fun x ↦ g (T.dist x₀ x) x
  have hf_eq : ∀ k : ℕ, ∀ x : V, T.dist x₀ x ≤ M k → fFun x = g k x := by
    intro k x hx
    rcases le_total (T.dist x₀ x) k with hdk | hkd
    · exact (hg_stab hdk (hM_strict.id_le _)).symm
    · exact hg_stab hkd hx
  have hf_harm : IsHarmonic T hT x₀ w fFun := by
    intro x
    let k := T.dist x₀ x + 1
    have hxk : T.dist x₀ x ≤ M k := (by omega : T.dist x₀ x ≤ k).trans (hM_strict.id_le k)
    rw [hf_eq k x hxk, hg_harm k x]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hdy : T.dist x₀ y = T.dist x₀ x + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp (hT.mem_childrenFinset_iff.mp hy)).2
    have hyk : T.dist x₀ y ≤ M k := (by omega : T.dist x₀ y ≤ k).trans (hM_strict.id_le k)
    rw [hf_eq k y hyk]
  let f : harmonicSubmodule T hT x₀ w E := ⟨fFun, hf_harm⟩
  have hf_mem : f ∈ upperDensityOneSet T hT x₀ q hq_pos hq_sum w E := by
    rw [mem_upperDensityOneSet_iff, isUpperDensityOne_def]
    intro U ⟨φ, hφ⟩ hU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU φ hφ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hdense φ (1 / ((j + 1 : ℕ) : ℝ)) (by positivity)
    rw [dist_comm] at hm
    have hBU : Metric.ball (ψ m) (1 / ((j + 1 : ℕ) : ℝ)) ⊆ U := by
      intro χ hχ
      refine hball (Metric.mem_ball.mpr ?_)
      have h1 : dist χ (ψ m) < 1 / ((j + 1 : ℕ) : ℝ) := Metric.mem_ball.mp hχ
      have h2 : dist (ψ m) φ < 1 / ((j + 1 : ℕ) : ℝ) := hm
      have h3 : (1 / ((j + 1 : ℕ) : ℝ) : ℝ) < δ / 2 := by simpa using hj
      exact (dist_triangle χ (ψ m) φ).trans_lt (by linarith)
    let S : Set ℕ := {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n fFun ∈ U}
    let kSeq : ℕ → ℕ := fun r ↦ Nat.pair m (Nat.pair j (r + 1))
    let NSeq : ℕ → ℕ := fun r ↦ M (kSeq r + 1)
    have hk_pair : ∀ r : ℕ, pairSeq (kSeq r) = (m, j) := by
      intro r
      simp [pairSeq, kSeq, Nat.unpair_pair]
    have hr_le_k : ∀ r : ℕ, r + 1 ≤ kSeq r := fun r ↦
      (Nat.right_le_pair j (r + 1)).trans (Nat.right_le_pair m (Nat.pair j (r + 1)))
    have hN_tendsto : Tendsto NSeq Filter.atTop Filter.atTop := by
      refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
      exact (Nat.le_of_succ_le (hr_le_k r)).trans
        ((Nat.le_succ _).trans (hM_strict.id_le (kSeq r + 1)))
    have hB_tendsto : Tendsto
        (fun r : ℕ ↦ (Dynamics.prefixCardIcc Set.univ (NSeq r) : ℝ) / (NSeq r : ℝ))
        Filter.atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun r ↦ ?_
      have hpos : 0 < NSeq r := (Nat.succ_pos (kSeq r)).trans_le (hM_strict.id_le (kSeq r + 1))
      rw [Dynamics.prefixCardIcc_univ, div_self (Nat.cast_ne_zero.mpr hpos.ne')]
    have herr_tendsto : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r + 2 : ℕ) : ℝ))
        Filter.atTop (𝓝 0) := by
      have h1 : (fun r : ℕ ↦ (1 : ℝ) / ((r + 2 : ℕ) : ℝ)) =
          fun r : ℕ ↦ (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) := by
        ext r
        push_cast
        ring
      rw [h1]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hle_ev : ∀ᶠ r : ℕ in Filter.atTop,
        1 * ((Dynamics.prefixCardIcc Set.univ (NSeq r) : ℝ) / (NSeq r : ℝ)) -
          1 / ((r + 2 : ℕ) : ℝ) ≤
        (Dynamics.prefixCardIcc S (NSeq r) : ℝ) / (NSeq r : ℝ) := by
      refine Eventually.of_forall fun r ↦ ?_
      let kr := kSeq r
      let Lr := max (M kr) (K m)
      let tr := tSeq j
      have hpair_m : (pairSeq kr).1 = m := by rw [hk_pair r]
      have hpair_j : (pairSeq kr).2 = j := by rw [hk_pair r]
      have hNr_eq : NSeq r = (kr + 1) * (Lr + tr + 1) := by
        dsimp only [NSeq]
        rw [hM_succ kr, hpair_m, hpair_j]
      have hN_pos : 0 < NSeq r := by rw [hNr_eq]; positivity
      have huniv_eq : (Dynamics.prefixCardIcc Set.univ (NSeq r) : ℝ) / (NSeq r : ℝ) = 1 := by
        rw [Dynamics.prefixCardIcc_univ, div_self (Nat.cast_ne_zero.mpr hN_pos.ne')]
      rw [huniv_eq, one_mul]
      have hIoc_sub : (Finset.Ioc (Lr + tr) (NSeq r) : Set ℕ) ⊆ S ∩ Set.Icc 1 (NSeq r) := by
        intro n hn
        rw [Finset.mem_coe, Finset.mem_Ioc] at hn
        obtain ⟨hn_gt, hn_le⟩ := hn
        have hn_pos : 0 < n := by omega
        have heval_eq : levelEval T hT x₀ q hq_pos hq_sum n fFun =
            levelEval T hT x₀ q hq_pos hq_sum n (g (kr + 1)) := by
          rw [levelEval_def, levelEval_def, L0Prob.mk_eq_mk]
          refine Eventually.of_forall fun e ↦ ?_
          rw [levelEvalFun_def, levelEvalFun_def]
          have hdist_n : T.dist x₀ ((e : hT.Boundary x₀).1 n) = n := by
            simpa using (e : hT.Boundary x₀).2.dist_root n
          exact hf_eq (kr + 1) _ (hdist_n.symm ▸ hn_le)
        have hdist_lt : dist (levelEval T hT x₀ q hq_pos hq_sum n fFun) (ψ m) <
            1 / ((j + 1 : ℕ) : ℝ) := by
          rw [heval_eq, hg_succ kr, hpair_m]
          have hconc := dist_levelEval_concentrateExtend_le T hT x₀ hBranch q hq_pos hq_sum
            w hw_abs hw_sum (g kr) (hK m) (hK m).aestronglyMeasurable
            (le_max_right (M kr) (K m)) (by omega : Lr + tr ≤ n)
          exact hconc.trans_lt (htSeq j)
        exact ⟨⟨hn_pos, hBU (Metric.mem_ball.mpr hdist_lt)⟩, hn_pos, hn_le⟩
      have hLt_le_N : Lr + tr ≤ NSeq r := by
        have hmul : Lr + tr + 1 ≤ (kr + 1) * (Lr + tr + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos kr)
        omega
      have hcard_le : NSeq r - (Lr + tr) ≤ Dynamics.prefixCardIcc S (NSeq r) := by
        rw [Dynamics.prefixCardIcc_def, ← Nat.card_Ioc (Lr + tr) (NSeq r),
          ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hIoc_sub
          ((Set.finite_Icc 1 (NSeq r)).subset Set.inter_subset_right)
      let Ar : ℕ := Lr + tr + 1
      have hAr_pos : (0 : ℝ) < Ar := by positivity
      have hkr_pos : (0 : ℝ) < (kr + 1 : ℕ) := by positivity
      have hnum_ge : kr * Ar ≤ NSeq r - (Lr + tr) := by
        have hmul : (kr + 1) * Ar = kr * Ar + Ar := Nat.succ_mul kr Ar
        dsimp only [Ar] at hmul ⊢
        omega
      have hle_nat : r + 2 ≤ kr + 1 := by
        have := hr_le_k r
        omega
      have hdiv_le : (1 : ℝ) / ((kr + 1 : ℕ) : ℝ) ≤ 1 / ((r + 2 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hle_nat)
      calc
        (1 : ℝ) - 1 / ((r + 2 : ℕ) : ℝ)
            ≤ 1 - 1 / ((kr + 1 : ℕ) : ℝ) := by linarith [hdiv_le]
          _ = (kr : ℝ) / ((kr + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_one]
              field_simp
              ring
          _ = ((kr * Ar : ℕ) : ℝ) / (((kr + 1) * Ar : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hAr_pos.ne']
          _ ≤ ((NSeq r - (Lr + tr) : ℕ) : ℝ) / (NSeq r : ℝ) := by
              rw [hNr_eq] at hnum_ge ⊢
              gcongr
          _ ≤ (Dynamics.prefixCardIcc S (NSeq r) : ℝ) / (NSeq r : ℝ) := by
              gcongr
    have hS_eq : {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n (f : V → E) ∈ U} = S :=
      rfl
    rw [hS_eq]
    have hle_one : 1 ≤ Dynamics.upperNaturalDensity S := by
      simpa using Dynamics.le_upperNaturalDensity_of_tendsto_subseq_eventually_Icc
        hN_tendsto hB_tendsto herr_tendsto hle_ev
    exact le_antisymm (Dynamics.upperNaturalDensity_le_one S) hle_one
  have hf_ball : f ∈ Metric.ball f₀ ε := by
    rw [Metric.mem_ball]
    change vertexProdDist (vertexEnum T hT x₀ hBranch) fFun (f₀ : V → E) < ε
    refine vertexProdDist_lt_of_eqOn (vertexEnum T hT x₀ hBranch) (fun j hj ↦ ?_) hJ
    have hj_dist : T.dist x₀ (vertexEnum T hT x₀ hBranch j) ≤ M 0 :=
      Finset.le_sup (f := fun j ↦ T.dist x₀ (vertexEnum T hT x₀ hBranch j))
        (Finset.mem_range.mpr hj)
    exact hf_eq 0 (vertexEnum T hT x₀ hBranch j) hj_dist
  exact ⟨f, hf_ball, hf_mem⟩

/-- When $E$ is a separable metric space equipped with a complex vector space structure,
$X(T, E)$ is a dense $G_\delta$ subset of $H(T, E)$. -/
theorem isGδ_and_dense_isUpperDensityOne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    (E : Type*) [MetricSpace E] [AddCommGroup E] [Module ℂ E] [SeparableSpace E] :
    IsGδ (upperDensityOneSet T hT x₀ q hq_pos hq_sum w E) ∧
      Dense (upperDensityOneSet T hT x₀ q hq_pos hq_sum w E) :=
  ⟨isGδ_isUpperDensityOne T hT x₀ q hq_pos hq_sum w E,
    dense_isUpperDensityOne T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum E⟩

end TopologicalGenericity

/-! ### 2. Linearity on Sequence-Universal Harmonic Functions (`lem:linearity`) -/

section LinearityLemma

private lemma div_one_add_mono_upper {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma dist_coord_L0Boundary_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} [MetricSpace E] (i : ℕ)
    (φ ψ : L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E)) :
    dist
      (L0Prob.mk (fun e ↦ φ e i)
        ((continuous_apply i).comp_aestronglyMeasurable φ.aestronglyMeasurable))
      (L0Prob.mk (fun e ↦ ψ e i)
        ((continuous_apply i).comp_aestronglyMeasurable ψ.aestronglyMeasurable)) ≤
      2 ^ (i + 2) * dist φ ψ := by
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  have hint : Integrable (fun e ↦ boundedDist (φ e i) (ψ e i)) μ := by
    refine (integrable_boundedDist
      (L0Prob.mk (fun e ↦ φ e i)
        ((continuous_apply i).comp_aestronglyMeasurable φ.aestronglyMeasurable))
      (L0Prob.mk (fun e ↦ ψ e i)
        ((continuous_apply i).comp_aestronglyMeasurable ψ.aestronglyMeasurable))).congr ?_
    filter_upwards [L0Prob.coeFn_mk (fun e ↦ φ e i) _, L0Prob.coeFn_mk (fun e ↦ ψ e i) _]
      with e he1 he2
    exact congrArg₂ boundedDist he1 he2
  rw [L0Prob.dist_eq, L0Prob.dist_eq, probDist_mk_mk, probDist_def, ← integral_const_mul]
  refine integral_mono hint
    ((integrable_boundedDist φ ψ).const_mul ((2 : ℝ) ^ (i + 2))) fun e ↦ ?_
  set b : ℝ := boundedDist (φ e i) (ψ e i)
  have hb_nonneg : 0 ≤ b := boundedDist_nonneg _ _
  have hb_le_one : b ≤ 1 := boundedDist_le_one _ _
  have hterm_le : (1 / 2 : ℝ) ^ (i + 1) * b ≤ dist (φ e) (ψ e) := by
    rw [seqProdMetricSpace_dist_eq, seqProdDist_def]
    exact (seqProdDist_summable (φ e) (ψ e)).le_tsum i
      (fun k _ ↦ mul_nonneg (by positivity) (boundedDist_nonneg _ _))
  have hbd_ge : ((1 / 2 : ℝ) ^ (i + 1) * b) / (1 + (1 / 2 : ℝ) ^ (i + 1) * b) ≤
      boundedDist (φ e) (ψ e) :=
    div_one_add_mono_upper (by positivity) hterm_le
  have hden_le : 1 + (1 / 2 : ℝ) ^ (i + 1) * b ≤ 2 := by
    have hp : (1 / 2 : ℝ) ^ (i + 1) * b ≤ 1 := by
      calc (1 / 2 : ℝ) ^ (i + 1) * b ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) hb_le_one hb_nonneg zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hdiv_ge : ((1 / 2 : ℝ) ^ (i + 1) * b) / 2 ≤
      ((1 / 2 : ℝ) ^ (i + 1) * b) / (1 + (1 / 2 : ℝ) ^ (i + 1) * b) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hpow_one : (2 : ℝ) ^ (i + 2) * (1 / 2 : ℝ) ^ (i + 2) = 1 := by
    rw [← mul_pow]
    norm_num
  have hpow_eq : (2 : ℝ) ^ (i + 2) * (((1 / 2 : ℝ) ^ (i + 1) * b) / 2) = b := by
    calc (2 : ℝ) ^ (i + 2) * (((1 / 2 : ℝ) ^ (i + 1) * b) / 2)
        = ((2 : ℝ) ^ (i + 2) * (1 / 2 : ℝ) ^ (i + 2)) * b := by ring
      _ = 1 * b := by rw [hpow_one]
      _ = b := one_mul b
  calc b = (2 : ℝ) ^ (i + 2) * (((1 / 2 : ℝ) ^ (i + 1) * b) / 2) := hpow_eq.symm
    _ ≤ (2 : ℝ) ^ (i + 2) * boundedDist (φ e) (ψ e) :=
        mul_le_mul_of_nonneg_left (hdiv_ge.trans hbd_ge) (by positivity)

private lemma continuous_coord_L0Boundary {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} [MetricSpace E] (i : ℕ) :
    Continuous (fun ψ : L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E) ↦
      L0Prob.mk (fun e ↦ ψ e i)
        ((continuous_apply i).comp_aestronglyMeasurable ψ.aestronglyMeasurable)) := by
  refine Metric.continuous_iff.mpr fun ψ ε hε ↦ ⟨(1 / 2 : ℝ) ^ (i + 2) * ε, by positivity, ?_⟩
  intro φ hφ
  have hle := dist_coord_L0Boundary_le T hT x₀ q hq_pos hq_sum i φ ψ
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i + 2) := by positivity
  have hpow_one : (2 : ℝ) ^ (i + 2) * (1 / 2 : ℝ) ^ (i + 2) = 1 := by
    rw [← mul_pow]
    norm_num
  calc dist _ _ ≤ (2 : ℝ) ^ (i + 2) * dist φ ψ := hle
    _ < (2 : ℝ) ^ (i + 2) * ((1 / 2 : ℝ) ^ (i + 2) * ε) :=
        mul_lt_mul_of_pos_left hφ hpow_pos
    _ = ((2 : ℝ) ^ (i + 2) * (1 / 2 : ℝ) ^ (i + 2)) * ε := by ring
    _ = ε := by rw [hpow_one, one_mul]

private lemma dist_sum_le_sum_dist {ι M : Type*} [MetricSpace M] [AddCommGroup M]
    [IsTranslationInvariantDist M] (I : Finset ι) (x y : ι → M) :
    dist (∑ i ∈ I, x i) (∑ i ∈ I, y i) ≤ ∑ i ∈ I, dist (x i) (y i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have htri : dist (x a + ∑ i ∈ I, x i) (y a + ∑ i ∈ I, y i) ≤
        dist (x a + ∑ i ∈ I, x i) (y a + ∑ i ∈ I, x i) +
          dist (y a + ∑ i ∈ I, x i) (y a + ∑ i ∈ I, y i) :=
      dist_triangle _ _ _
    have h1 : dist (x a + ∑ i ∈ I, x i) (y a + ∑ i ∈ I, x i) = dist (x a) (y a) :=
      IsTranslationInvariantDist.dist_add_right (x a) (y a) (∑ i ∈ I, x i)
    have h2 : dist (y a + ∑ i ∈ I, x i) (y a + ∑ i ∈ I, y i) =
        dist (∑ i ∈ I, x i) (∑ i ∈ I, y i) := by
      rw [add_comm (y a), add_comm (y a)]
      exact IsTranslationInvariantDist.dist_add_right _ _ (y a)
    linarith

private lemma instIsTranslationInvariantDistL0Boundary {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [ContinuousAdd E]
    [IsTranslationInvariantDist E] :
    IsTranslationInvariantDist (L0Boundary T hT x₀ q hq_pos hq_sum E) where
  dist_add_right ψ φ χ := by
    rw [L0Prob.dist_eq, L0Prob.dist_eq]
    exact probDist_add_right ψ φ χ

/-- If $E$ is a complex normed space and $f = (f_n)_{n \in \mathbb{N}} \in X(T, E^{\mathbb{N}})$,
then every element of $\mathrm{span}_{\mathbb{C}}\{f_n : n \in \mathbb{N}\}$ either vanishes or
belongs to $X(T, E)$. -/
theorem span_subset_isUpperDensityOne_union_zero {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) (w : V → V → ℂ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : harmonicSubmodule T hT x₀ w (ℕ → E))
    (hf : IsUpperDensityOne T hT x₀ q hq_pos hq_sum (f : V → ℕ → E)) :
    ∀ g ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦
        (⟨fun x ↦ (f : V → ℕ → E) x n,
          (isHarmonic_piNat_iff T hT x₀ w (f : V → ℕ → E)).mp f.2 n⟩ :
          harmonicSubmodule T hT x₀ w E)),
      (g : V → E) = 0 ∨ IsUpperDensityOne T hT x₀ q hq_pos hq_sum (g : V → E) := by
  classical
  let _ := seqProdMetricSpace E
  let _ := continuousSMul_L0Boundary_of_normed (T := T) (hT := hT) (x₀ := x₀)
    (q := q) (hq_pos := hq_pos) (hq_sum := hq_sum) (E := E)
  let _ := instIsTranslationInvariantDistL0Boundary T hT x₀ q hq_pos hq_sum (E := E)
  let fCoord : ℕ → harmonicSubmodule T hT x₀ w E := fun n ↦
    ⟨fun x ↦ (f : V → ℕ → E) x n, (isHarmonic_piNat_iff T hT x₀ w (f : V → ℕ → E)).mp f.2 n⟩
  intro g hg
  by_cases hg0 : (g : V → E) = 0
  · exact Or.inl hg0
  · refine Or.inr ?_
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg
    obtain ⟨c, rfl⟩ := hg
    let I : Finset ℕ := c.support
    have hs_ex : ∃ s ∈ I, c s ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hg0
      have hzero : c.sum (fun i a ↦ a • fCoord i) = 0 := by
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hnone i hi, zero_smul]
      rw [hzero]
      rfl
    obtain ⟨s, hsI, hcs⟩ := hs_ex
    have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hsI⟩)
    rw [isUpperDensityOne_def]
    intro U ⟨h, hh⟩ hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU h hh
    let δ : ℝ := ε / I.card
    have hδ_pos : 0 < δ := div_pos hε hI_pos
    let target : ℕ → L0Boundary T hT x₀ q hq_pos hq_sum E := fun i ↦ if i = s then h else 0
    let W : ℕ → Set (L0Boundary T hT x₀ q hq_pos hq_sum E) :=
      fun i ↦ (fun ψ ↦ c i • ψ) ⁻¹' Metric.ball (target i) δ
    have hW_open : ∀ i : ℕ, IsOpen (W i) := fun i ↦
      Metric.isOpen_ball.preimage (continuous_const_smul (c i))
    have hW_ne : ∀ i : ℕ, ∃ χ, χ ∈ W i := by
      intro i
      by_cases his : i = s
      · refine ⟨(c s)⁻¹ • h, ?_⟩
        simp only [W, Set.mem_preimage, target, ite_eq_left his]
        rw [his, smul_smul, mul_inv_cancel₀ hcs, one_smul]
        exact Metric.mem_ball_self hδ_pos
      · refine ⟨0, ?_⟩
        simp only [W, Set.mem_preimage, target, ite_eq_right his, smul_zero]
        exact Metric.mem_ball_self hδ_pos
    choose χ hχ using hW_ne
    let coord : ℕ → L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E) →
        L0Boundary T hT x₀ q hq_pos hq_sum E :=
      fun i ψ ↦ L0Prob.mk (fun e ↦ ψ e i)
        ((continuous_apply i).comp_aestronglyMeasurable ψ.aestronglyMeasurable)
    let Vhat : Set (L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E)) :=
      ⋂ i ∈ I, (coord i) ⁻¹' W i
    have hVhat_open : IsOpen Vhat :=
      (Finset.finite_toSet I).isOpen_biInter fun i _ ↦
        (hW_open i).preimage (continuous_coord_L0Boundary T hT x₀ q hq_pos hq_sum i)
    have hVhat_ne : Vhat.Nonempty := by
      let μ := boundaryProb T hT x₀ q hq_pos hq_sum
      let u : CompletedBoundary T hT x₀ q hq_pos hq_sum → ℕ → E :=
        fun e ↦ ∑ i ∈ I, Pi.single i ((χ i).aestronglyMeasurable.mk (χ i) e)
      have hu_meas : AEStronglyMeasurable u μ := by
        have hu_eq : u = ∑ i ∈ I, fun e ↦ Pi.single i ((χ i).aestronglyMeasurable.mk (χ i) e) := by
          ext e j
          simp [u]
        rw [hu_eq]
        refine Finset.aestronglyMeasurable_sum I fun i _ ↦ ?_
        have hsingle : Continuous (Pi.single (M := fun _ : ℕ ↦ E) i) :=
          continuous_pi_iff.mpr fun j ↦ by
            by_cases hij : j = i
            · subst hij
              simpa using continuous_id'
            · simpa [Pi.single_eq_of_ne hij] using continuous_const
        exact (hsingle.comp_stronglyMeasurable
          (χ i).aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable
      refine ⟨L0Prob.mk u hu_meas, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      have hcoord_eq : coord j (L0Prob.mk u hu_meas) = χ j := by
        refine L0Prob.ext (AEEqFun.ext ?_)
        filter_upwards [L0Prob.coeFn_mk (fun e ↦ (L0Prob.mk u hu_meas :
            CompletedBoundary T hT x₀ q hq_pos hq_sum → ℕ → E) e j) _,
          L0Prob.coeFn_mk u hu_meas, (χ j).aestronglyMeasurable.ae_eq_mk] with e he₁ he₂ he₃
        rw [he₁]
        have he₂j := congr_fun he₂ j
        rw [he₂j]
        dsimp only [u]
        rw [Finset.sum_apply, Finset.sum_eq_single j
          (fun i _ hij ↦ Pi.single_eq_of_ne hij.symm _)
          (fun hj' ↦ absurd hj hj'), Pi.single_eq_same, ← he₃]
      change coord j (L0Prob.mk u hu_meas) ∈ W j
      rw [hcoord_eq]
      exact hχ j
    have hsub : {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E) ∈ Vhat} ⊆
        {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n
          ((c.sum fun i a ↦ a • fCoord i : harmonicSubmodule T hT x₀ w E) : V → E) ∈ U} := by
      intro n ⟨hn0, hnV⟩
      refine ⟨hn0, hball (Metric.mem_ball.mpr ?_)⟩
      have hcoord_eval : ∀ i : ℕ,
          coord i (levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E)) =
            levelEval T hT x₀ q hq_pos hq_sum n (fCoord i : V → E) := by
        intro i
        change L0Prob.mk (fun e ↦ (levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E) :
            CompletedBoundary T hT x₀ q hq_pos hq_sum → ℕ → E) e i) _ =
          L0Prob.mk (levelEvalFun T hT x₀ q hq_pos hq_sum n (fCoord i : V → E)) _
        rw [L0Prob.mk_eq_mk]
        filter_upwards [L0Prob.coeFn_mk
          (levelEvalFun T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E))
          (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n
            (f : V → ℕ → E)).aestronglyMeasurable] with e he
        exact congr_fun he i
      have hterm_lt : ∀ i ∈ I,
          dist (levelEval T hT x₀ q hq_pos hq_sum n (c i • (fCoord i : V → E))) (target i) <
            δ := by
        intro i hi
        have hmem := Set.mem_iInter₂.mp hnV i hi
        change coord i (levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E)) ∈ W i at hmem
        rw [hcoord_eval i] at hmem
        simpa [W, levelEval_smul, Metric.mem_ball] using hmem
      have hsum_eval :
          levelEval T hT x₀ q hq_pos hq_sum n
            ((c.sum fun i a ↦ a • fCoord i : harmonicSubmodule T hT x₀ w E) : V → E) =
          ∑ i ∈ I, levelEval T hT x₀ q hq_pos hq_sum n (c i • (fCoord i : V → E)) := by
        have hcoe :
            ((c.sum fun i a ↦ a • fCoord i : harmonicSubmodule T hT x₀ w E) : V → E) =
            ∑ i ∈ I, c i • (fCoord i : V → E) := by
          rw [Finsupp.sum]
          push_cast
          rfl
        rw [hcoe, ← levelEvalLinear_apply, map_sum]
        simp [levelEvalLinear_apply]
      have hsum_target : (∑ i ∈ I, target i) = h := by
        simp [target, Finset.sum_ite_eq', hsI]
      rw [hsum_eval, ← hsum_target]
      calc dist (∑ i ∈ I, levelEval T hT x₀ q hq_pos hq_sum n (c i • (fCoord i : V → E)))
            (∑ i ∈ I, target i)
          ≤ ∑ i ∈ I, dist (levelEval T hT x₀ q hq_pos hq_sum n (c i • (fCoord i : V → E)))
              (target i) :=
            dist_sum_le_sum_dist I _ _
        _ < ∑ _i ∈ I, δ := Finset.sum_lt_sum_of_nonempty ⟨s, hsI⟩ hterm_lt
        _ = (I.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ε := mul_div_cancel₀ ε hI_pos.ne'
    exact le_antisymm (Dynamics.upperNaturalDensity_le_one _)
      ((hf Vhat hVhat_ne hVhat_open).symm.trans_le (Dynamics.upperNaturalDensity_mono hsub))

end LinearityLemma

/-! ### 3. Dense Sequence in $H(T, E)$ Belonging to $X(T, E^{\mathbb{N}})$ (`lem:density`) -/

section DensityInProduct

/-- When $E$ is a separable complex normed space, there exists
$f = (f_n)_{n \in \mathbb{N}} \in X(T, E^{\mathbb{N}})$ whose coordinate sequence
$\{f_n : n \in \mathbb{N}\}$ is dense in $H(T, E)$. -/
theorem exists_dense_seq_in_isUpperDensityOne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SeparableSpace E] :
    ∃ f : harmonicSubmodule T hT x₀ w (ℕ → E),
      DenseRange (fun n : ℕ ↦
        (⟨fun x ↦ (f : V → ℕ → E) x n,
          (isHarmonic_piNat_iff T hT x₀ w (f : V → ℕ → E)).mp f.2 n⟩ :
          harmonicSubmodule T hT x₀ w E)) ∧
      IsUpperDensityOne T hT x₀ q hq_pos hq_sum (f : V → ℕ → E) := by
  classical
  let _ := seqProdMetricSpace E
  let _ := instIsTranslationInvariantDistSeqProd (E := E)
  let _ := harmonicSubmoduleMetricSpace T hT x₀ hBranch w E
  let _ := continuousAdd_L0Boundary_of_translationInvariant (T := T) (hT := hT) (x₀ := x₀)
    (q := q) (hq_pos := hq_pos) (hq_sum := hq_sum) (E := ℕ → E)
  by_cases hnt : Nontrivial E
  · have hdense_pi := dense_isUpperDensityOne T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum (ℕ → E)
    obtain ⟨f₀, hf₀_mem⟩ := hdense_pi.nonempty
    rw [mem_upperDensityOneSet_iff] at hf₀_mem
    have _ : SeparableSpace (harmonicSubmodule T hT x₀ w E) :=
      separableSpace_harmonicSubmodule T hT x₀ w
    obtain ⟨φ, hφ_dense⟩ := TopologicalSpace.exists_dense_seq (harmonicSubmodule T hT x₀ w E)
    have hJ_ex : ∀ n : ℕ, ∃ J : ℕ, (1 / 2 : ℝ) ^ J < 1 / ((n + 1 : ℕ) : ℝ) :=
      fun n ↦ exists_pow_lt_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    choose J hJ using hJ_ex
    let N : ℕ → ℕ := fun n ↦
      (Finset.range (J n)).sup (fun j ↦ T.dist x₀ (vertexEnum T hT x₀ hBranch j))
    let f₀Coord : ℕ → V → E := fun n x ↦ (f₀ : V → ℕ → E) x n
    have hf₀Coord_harm : ∀ n : ℕ, IsHarmonic T hT x₀ w (f₀Coord n) :=
      (isHarmonic_piNat_iff T hT x₀ w (f₀ : V → ℕ → E)).mp f₀.2
    let u : ℕ → V → E := fun n ↦ (φ n : V → E) - f₀Coord n
    have hu_harm : ∀ n : ℕ, IsHarmonic T hT x₀ w (u n) :=
      fun n ↦ isHarmonic_sub T hT x₀ w (φ n).2 (hf₀Coord_harm n)
    let g : ℕ → V → E := fun n ↦ truncateHarmonic T hT x₀ (u n) (N n)
    have hg_harm : ∀ n : ℕ, IsHarmonic T hT x₀ w (g n) :=
      fun n ↦ isHarmonic_truncateHarmonic T hT x₀ w hw_sum (hu_harm n) (N n)
    let fFun : V → ℕ → E := fun x n ↦ f₀Coord n x + g n x
    have hfFun_harm : IsHarmonic T hT x₀ w fFun := by
      rw [isHarmonic_piNat_iff]
      intro n
      exact isHarmonic_add T hT x₀ w (hf₀Coord_harm n) (hg_harm n)
    let f : harmonicSubmodule T hT x₀ w (ℕ → E) := ⟨fFun, hfFun_harm⟩
    let fCoord : ℕ → harmonicSubmodule T hT x₀ w E := fun n ↦
      ⟨fun x ↦ (f : V → ℕ → E) x n, (isHarmonic_piNat_iff T hT x₀ w (f : V → ℕ → E)).mp f.2 n⟩
    refine ⟨f, ?_, ?_⟩
    · rw [Metric.denseRange_iff]
      intro ψ ε hε
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (half_pos hε)
      let B : Set (harmonicSubmodule T hT x₀ w E) := Metric.ball ψ (ε / 2)
      let F : Set (harmonicSubmodule T hT x₀ w E) := ((Finset.range K₀).image φ : Finset _)
      have hBF_open : IsOpen (B \ F) := Metric.isOpen_ball.sdiff (Finset.finite_toSet _).isClosed
      have hBF_ne : (B \ F).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hB_fin : B.Finite := (Finset.finite_toSet _).subset hemp
        have hBs_closed : IsClosed (B \ {ψ}) := (hB_fin.subset Set.sdiff_subset).isClosed
        have hsing_open : IsOpen ({ψ} : Set (harmonicSubmodule T hT x₀ w E)) := by
          have heq : ({ψ} : Set (harmonicSubmodule T hT x₀ w E)) = B \ (B \ {ψ}) := by
            ext χ
            simp only [Set.mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
            exact ⟨fun h ↦ ⟨h ▸ Metric.mem_ball_self (half_pos hε), fun _ ↦ h⟩,
              fun ⟨h1, h2⟩ ↦ h2 h1⟩
          rw [heq]
          exact Metric.isOpen_ball.sdiff hBs_closed
        have hcl := not_isolatedPt_harmonicSubmodule T hT x₀ w hw_sum ψ
        obtain ⟨χ, hχ1, hχ2⟩ :=
          clusterPt_principal_iff.mp hcl {ψ} (hsing_open.mem_nhds rfl)
        exact hχ2 hχ1
      obtain ⟨n, hnB, hnF⟩ := hφ_dense.exists_mem_open hBF_open hBF_ne
      have hKn : K₀ ≤ n := by
        by_contra! hlt
        exact hnF (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_range.mpr hlt)))
      refine ⟨n, ?_⟩
      rw [dist_comm]
      have hdist_fn : dist (fCoord n) (φ n) < 1 / ((n + 1 : ℕ) : ℝ) := by
        change vertexProdDist (vertexEnum T hT x₀ hBranch) (f₀Coord n + g n) (φ n : V → E) <
          1 / ((n + 1 : ℕ) : ℝ)
        rw [add_comm (f₀Coord n) (g n), ← sub_add_cancel (φ n : V → E) (f₀Coord n)]
        change vertexProdDist (vertexEnum T hT x₀ hBranch) (g n + f₀Coord n) (u n + f₀Coord n) <
          1 / ((n + 1 : ℕ) : ℝ)
        rw [vertexProdDist_add_right]
        refine vertexProdDist_lt_of_eqOn (vertexEnum T hT x₀ hBranch) (fun j hj ↦ ?_) (hJ n)
        have hle_sup : T.dist x₀ (vertexEnum T hT x₀ hBranch j) ≤ N n :=
          Finset.le_sup (f := fun j ↦ T.dist x₀ (vertexEnum T hT x₀ hBranch j))
            (Finset.mem_range.mpr hj)
        exact truncateHarmonic_eq_of_dist_le T hT x₀ (u n) hle_sup
      have h1 : (1 / ((n + 1 : ℕ) : ℝ) : ℝ) ≤ 1 / ((K₀ + 1 : ℕ) : ℝ) := by
        gcongr
      have h2 : (1 / ((K₀ + 1 : ℕ) : ℝ) : ℝ) < ε / 2 := by simpa using hK₀
      have h3 : dist (φ n) ψ < ε / 2 := Metric.mem_ball.mp hnB
      calc dist (fCoord n) ψ
          ≤ dist (fCoord n) (φ n) + dist (φ n) ψ := dist_triangle _ _ _
        _ < 1 / ((n + 1 : ℕ) : ℝ) + ε / 2 := add_lt_add hdist_fn h3
        _ ≤ 1 / ((K₀ + 1 : ℕ) : ℝ) + ε / 2 := add_le_add h1 le_rfl
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h2 le_rfl
        _ = ε := add_halves ε
    · rw [isUpperDensityOne_def]
      intro U ⟨ψ₀, hψ₀⟩ hU
      let Φ := piNatHomeomorph (boundaryProb T hT x₀ q hq_pos hq_sum) (E := E)
      have hΦU_open : IsOpen (Φ '' U) := Φ.isOpen_image.mpr hU
      have hΦψ₀ : Φ ψ₀ ∈ Φ '' U := Set.mem_image_of_mem Φ hψ₀
      rw [isOpen_pi_iff] at hΦU_open
      obtain ⟨I, Vcoord, hV, hVsub⟩ := hΦU_open (Φ ψ₀) hΦψ₀
      let B : Set (L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E)) :=
        Φ ⁻¹' {χ | ∀ i ∈ I, χ i ∈ Vcoord i}
      have hB_open : IsOpen B :=
        (isOpen_set_pi (Finset.finite_toSet I) fun i hi ↦ (hV i hi).1).preimage Φ.continuous
      have hψ₀B : ψ₀ ∈ B := fun i hi ↦ (hV i hi).2
      have hBU : B ⊆ U := fun ψ hψ ↦ by
        obtain ⟨ψ', hψ'U, hψ'_eq⟩ := hVsub hψ
        exact (Φ.injective hψ'_eq) ▸ hψ'U
      let L : ℕ := I.sup N
      let gSeq : V → ℕ → E := fun x i ↦ g i x
      let ωLg : L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E) :=
        levelEval T hT x₀ q hq_pos hq_sum L gSeq
      let W : Set (L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E)) :=
        (fun ψ ↦ ψ + ωLg) ⁻¹' B
      have hW_open : IsOpen W := hB_open.preimage (continuous_id.add continuous_const)
      have hW_ne : W.Nonempty := ⟨ψ₀ - ωLg, by simpa [W, sub_add_cancel] using hψ₀B⟩
      have hsub :
          {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n (f₀ : V → ℕ → E) ∈ W} \
            (Finset.range L : Set ℕ) ⊆
          {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E) ∈ U} := by
        intro n ⟨⟨hn0, hnW⟩, hnL⟩
        have hLn : L ≤ n := by
          rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnL
          exact hnL
        refine ⟨hn0, hBU fun i hi ↦ ?_⟩
        have hNiL : N i ≤ L := Finset.le_sup hi
        have hNin : N i ≤ n := hNiL.trans hLn
        have hadd_mem : levelEval T hT x₀ q hq_pos hq_sum n (f₀ : V → ℕ → E) + ωLg ∈ B := hnW
        have hcoord_mem := hadd_mem i hi
        have h_eq_add :
            Φ (levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E)) i =
            Φ (levelEval T hT x₀ q hq_pos hq_sum n (f₀ : V → ℕ → E) + ωLg) i := by
          change piNatLinearEquiv (boundaryProb T hT x₀ q hq_pos hq_sum)
              (levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E)) i =
            piNatLinearEquiv (boundaryProb T hT x₀ q hq_pos hq_sum)
              (levelEval T hT x₀ q hq_pos hq_sum n (f₀ : V → ℕ → E) + ωLg) i
          rw [map_add, Pi.add_apply]
          change Φ (levelEval T hT x₀ q hq_pos hq_sum n (f : V → ℕ → E)) i =
            Φ (levelEval T hT x₀ q hq_pos hq_sum n (f₀ : V → ℕ → E)) i +
              Φ (levelEval T hT x₀ q hq_pos hq_sum L gSeq) i
          rw [piNatHomeomorph_levelEval, piNatHomeomorph_levelEval, piNatHomeomorph_levelEval]
          have hfn : (fun x ↦ (f : V → ℕ → E) x i) = f₀Coord i + g i := rfl
          have hgL : levelEval T hT x₀ q hq_pos hq_sum L (fun x ↦ gSeq x i) =
              levelEval T hT x₀ q hq_pos hq_sum n (g i) := by
            change levelEval T hT x₀ q hq_pos hq_sum L (g i) =
              levelEval T hT x₀ q hq_pos hq_sum n (g i)
            rw [levelEval_truncateHarmonic_of_le T hT x₀ q hq_pos hq_sum (u i) hNiL,
              levelEval_truncateHarmonic_of_le T hT x₀ q hq_pos hq_sum (u i) hNin]
          rw [hfn, levelEval_add, hgL]
        rwa [h_eq_add]
      have hdiff_eq : Dynamics.upperNaturalDensity
          ({n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n (f₀ : V → ℕ → E) ∈ W} \
            (Finset.range L : Set ℕ)) = 1 := by
        rw [Dynamics.upperNaturalDensity_diff_finite _ (Finset.finite_toSet _)]
        exact hf₀_mem W hW_ne hW_open
      exact le_antisymm (Dynamics.upperNaturalDensity_le_one _)
        (hdiff_eq.symm.trans_le (Dynamics.upperNaturalDensity_mono hsub))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, Metric.denseRange_iff.mpr fun ψ ε hε ↦ ⟨0, ?_⟩, ?_⟩
    · have heq : (⟨fun x ↦ ((0 : harmonicSubmodule T hT x₀ w (ℕ → E)) : V → ℕ → E) x 0,
          (isHarmonic_piNat_iff T hT x₀ w
            ((0 : harmonicSubmodule T hT x₀ w (ℕ → E)) : V → ℕ → E)).mp
            (0 : harmonicSubmodule T hT x₀ w (ℕ → E)).2 0⟩ :
          harmonicSubmodule T hT x₀ w E) = ψ := Subsingleton.elim _ _
      rw [heq, dist_self]
      exact hε
    · rw [isUpperDensityOne_def]
      intro U ⟨ψ₀, hψ₀⟩ _
      have hU_univ : U = Set.univ := by
        ext χ
        simp only [Set.mem_univ, iff_true]
        have hsub : Subsingleton (L0Boundary T hT x₀ q hq_pos hq_sum (ℕ → E)) :=
          ⟨fun a b ↦ L0Prob.ext (AEEqFun.ext (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _))⟩
        exact (Subsingleton.elim χ ψ₀) ▸ hψ₀
      have hset_eq :
          {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n
            ((0 : harmonicSubmodule T hT x₀ w (ℕ → E)) : V → ℕ → E) ∈ U} =
          {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n
            ((0 : harmonicSubmodule T hT x₀ w (ℕ → E)) : V → ℕ → E) ∈ (Set.univ : Set _)} := by
        rw [hU_univ]
      rw [hset_eq, upperNaturalDensity_pos_levelEval_eq]
      simp

end DensityInProduct

/-! ### 4. Algebraic Genericity of $X(T, E)$ (`thm:Xalg`) -/

section AlgebraicGenericity

/-- When $E$ is a separable complex normed space, $H(T, E)$ admits a dense $\mathbb{C}$-linear
subspace $F$ contained in $X(T, E) \cup \{0\}$. -/
theorem exists_dense_submodule_upperDensityOne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SeparableSpace E] :
    ∃ F : Submodule ℂ (harmonicSubmodule T hT x₀ w E),
      Dense (F : Set (harmonicSubmodule T hT x₀ w E)) ∧
      ∀ f ∈ F, (f : V → E) = 0 ∨ IsUpperDensityOne T hT x₀ q hq_pos hq_sum (f : V → E) := by
  let _ := seqProdMetricSpace E
  obtain ⟨f, hdense, hf⟩ :=
    exists_dense_seq_in_isUpperDensityOne T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum E
  let fCoord : ℕ → harmonicSubmodule T hT x₀ w E := fun n ↦
    ⟨fun x ↦ (f : V → ℕ → E) x n, (isHarmonic_piNat_iff T hT x₀ w (f : V → ℕ → E)).mp f.2 n⟩
  refine ⟨Submodule.span ℂ (Set.range fCoord), hdense.mono Submodule.subset_span, ?_⟩
  exact span_subset_isUpperDensityOne_union_zero T hT x₀ q hq_pos hq_sum w f hf

end AlgebraicGenericity

end Papers.arxiv_2201_00268
