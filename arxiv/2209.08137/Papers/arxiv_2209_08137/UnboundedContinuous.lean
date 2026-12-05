module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Monetary Utility Functions
   on $C_b(X)$ Spaces", arXiv:2209.08137, https://arxiv.org/abs/2209.08137. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2209_08137.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Sequences

/-!
# Monetary Utility Functions on $C(X)$ Spaces: Automatic Fatou Property and Peak Sequences

This module formalizes Section 7 of Freddy Delbaen's *"Monetary Utility Functions on $C_b(X)$
Spaces"* (`arXiv:2209.08137`, `main.tex`, lines 353–417):

- Definitions of concave/coherent monetary utility functions (`IsConcaveMonetaryContinuous`) and
  the Fatou property (`HasFatouPropertyContinuous`) on the full space `C(X, ℝ)` of all continuous
  real-valued functions, together with restriction to bounded continuous functions `X →ᵇ ℝ`
  (`restrictToBoundedContinuous`).
- **Theorem 4**
  (`hasFatouPropertyContinuous_of_isConcaveMonetaryContinuous`): on any first-countable topological
  space `X` (in particular, any Polish space), every monetary functional on `C(X, ℝ)` satisfying
  concavity, cash additivity, and monotonicity automatically satisfies the Fatou property along
  downward pointwise converging sequences.
- **Lemma 3** (`exists_locallyFinite_peak_sequence`): on any metrizable topological space `X`
  (in particular, any Polish space), for any sequence `(x n)` with no convergent subsequence,
  there exists a sequence of peak functions `ψ n ∈ C(X, ℝ)` in `[0, 1]` with `ψ n (x n) = 1`
  and pairwise disjoint locally finite closed supports such that `∑' n, a n * ψ n z` converges
  pointwise to a continuous function on `X` for every coefficient sequence `a : ℕ → ℝ`.

All results are proved under standard Lean axioms.

## Source correspondence

- Section 7, Theorem 4 (`main.tex`, lines 356–389):
  `IsConcaveMonetaryContinuous`, `HasFatouPropertyContinuous`, `restrictToBoundedContinuous`,
  and `hasFatouPropertyContinuous_of_isConcaveMonetaryContinuous`.
- Section 7, Lemma 3 (`main.tex`, lines 399–416):
  `exists_locallyFinite_peak_sequence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_08137

open BoundedContinuousFunction Filter Metric Set Topology
open scoped ENNReal NNReal

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- A real-valued functional `u` on `C(X, ℝ)` is a coherent monetary utility function if it is
concave on `C(X, ℝ)`, positively homogeneous, cash-additive (`u (f + const X a) = u f + a`), and
monotone (`f ≤ g → u f ≤ u g`). -/
structure IsConcaveMonetaryContinuous (u : C(X, ℝ) → ℝ) : Prop where
  /-- Concavity of `u` on `C(X, ℝ)`. -/
  concave : ConcaveOn ℝ Set.univ u
  /-- Positive homogeneity of `u` on `C(X, ℝ)`. -/
  posHom : ∀ (f : C(X, ℝ)) (c : ℝ), 0 ≤ c → u (c • f) = c * u f
  /-- Cash additivity under constant shifts. -/
  translate : ∀ (f : C(X, ℝ)) (a : ℝ), u (f + ContinuousMap.const X a) = u f + a
  /-- Monotonicity with respect to the pointwise order on `C(X, ℝ)`. -/
  monotone : ∀ f g : C(X, ℝ), f ≤ g → u f ≤ u g

/-- A functional `u` on `C(X, ℝ)` has the Fatou property if `u (f n) → u f₀` whenever `(f n)` is
an antitone sequence in `C(X, ℝ)` converging pointwise to `f₀ : C(X, ℝ)`. -/
def HasFatouPropertyContinuous (u : C(X, ℝ) → ℝ) : Prop :=
  ∀ (f : ℕ → C(X, ℝ)) (f₀ : C(X, ℝ)),
    Antitone f →
    (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) →
    Filter.Tendsto (fun n ↦ u (f n)) Filter.atTop (nhds (u f₀))

/-- Unfolding lemma for `HasFatouPropertyContinuous`. -/
theorem hasFatouPropertyContinuous_iff (u : C(X, ℝ) → ℝ) :
    HasFatouPropertyContinuous u ↔
      ∀ (f : ℕ → C(X, ℝ)) (f₀ : C(X, ℝ)),
        Antitone f →
        (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) →
        Filter.Tendsto (fun n ↦ u (f n)) Filter.atTop (nhds (u f₀)) :=
  Iff.rfl

/-- Restriction of a functional `u : C(X, ℝ) → ℝ` to bounded continuous functions `X →ᵇ ℝ`. -/
def restrictToBoundedContinuous (u : C(X, ℝ) → ℝ) (f : X →ᵇ ℝ) : ℝ :=
  u f.toContinuousMap

/-- A functional `u` on `C(X, ℝ)` satisfying `IsConcaveMonetaryContinuous u` restricts to a
coherent monetary utility function on `X →ᵇ ℝ`. -/
theorem IsConcaveMonetaryContinuous.isCoherentMonetaryUtility_restrictToBoundedContinuous
    {u : C(X, ℝ) → ℝ} (hu : IsConcaveMonetaryContinuous u) :
    IsCoherentMonetaryUtility (restrictToBoundedContinuous u) where
  concave := by
    refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • f + b • g).toContinuousMap =
        a • f.toContinuousMap + b • g.toContinuousMap := by
      ext x
      rfl
    simpa only [restrictToBoundedContinuous, hlin, smul_eq_mul] using
      hu.concave.2 (Set.mem_univ f.toContinuousMap) (Set.mem_univ g.toContinuousMap) ha hb hab
  nonneg_of_nonneg f hf := by
    have hu0 : u 0 = 0 := by
      have h0 := hu.posHom 0 0 le_rfl
      simpa using h0
    have hle : (0 : C(X, ℝ)) ≤ f.toContinuousMap := fun x ↦ hf x
    simpa only [restrictToBoundedContinuous, hu0] using hu.monotone 0 f.toContinuousMap hle
  translate f a := by
    have htr : (f + BoundedContinuousFunction.const X a).toContinuousMap =
        f.toContinuousMap + ContinuousMap.const X a := by
      ext x
      rfl
    simpa only [restrictToBoundedContinuous, htr] using hu.translate f.toContinuousMap a
  posHom f c hc := by
    have hsm : (c • f).toContinuousMap = c • f.toContinuousMap := by
      ext x
      rfl
    simpa only [restrictToBoundedContinuous, hsm] using hu.posHom f.toContinuousMap c hc

/-- A functional `u` on `C(X, ℝ)` with `HasFatouPropertyContinuous u` restricts to a functional
with `HasFatouProperty` on `X →ᵇ ℝ`. -/
theorem HasFatouPropertyContinuous.hasFatouProperty_restrictToBoundedContinuous
    {u : C(X, ℝ) → ℝ} (hfatou : HasFatouPropertyContinuous u) :
    HasFatouProperty (restrictToBoundedContinuous u) := by
  intro f f₀ hant htend
  exact hfatou (fun n ↦ (f n).toContinuousMap) f₀.toContinuousMap
    (fun m n hmn x ↦ hant hmn x) htend

end Definitions

section Theorem4

/-- **Theorem 4** (Delbaen, `arXiv:2209.08137`, Section 7): on any first-countable topological
space `X` (in particular, any Polish space), a concave, cash-additive, monotone functional on
`C(X, ℝ)` automatically satisfies the Fatou property along downward pointwise converging
sequences. -/
theorem hasFatouPropertyContinuous_of_isConcaveMonetaryContinuous
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {u : C(X, ℝ) → ℝ} (hu : IsConcaveMonetaryContinuous u) :
    HasFatouPropertyContinuous u := by
  intro f f₀ hant htend
  have hf_ge : ∀ n : ℕ, f₀ ≤ f n := fun n x ↦
    le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hant hm x⟩)
  have hu_ge : ∀ n : ℕ, u f₀ ≤ u (f n) := fun n ↦ hu.monotone f₀ (f n) (hf_ge n)
  have hu_ant : Antitone (fun n ↦ u (f n)) := fun _ _ hmn ↦ hu.monotone _ _ (hant hmn)
  have hu_bdd : BddBelow (Set.range (fun n ↦ u (f n))) :=
    ⟨u f₀, by rintro _ ⟨n, rfl⟩; exact hu_ge n⟩
  by_contra hnot
  have htend_inf : Filter.Tendsto (fun n ↦ u (f n)) Filter.atTop (nhds (⨅ n, u (f n))) :=
    tendsto_atTop_ciInf hu_ant hu_bdd
  have hL_ge : u f₀ ≤ ⨅ n, u (f n) := le_ciInf hu_ge
  have hL_ne : (⨅ n, u (f n)) ≠ u f₀ := fun hL ↦ hnot (hL ▸ htend_inf)
  have hL_gt : u f₀ < ⨅ n, u (f n) := lt_of_le_of_ne hL_ge hL_ne.symm
  let δ : ℝ := ((⨅ n, u (f n)) - u f₀) / 3
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  have hu_fn_gt : ∀ n : ℕ, u f₀ + 2 * δ < u (f n) := by
    intro n
    have hle : (⨅ k, u (f k)) ≤ u (f n) := ciInf_le hu_bdd n
    dsimp only [δ] at *
    linarith
  let g : ℕ → C(X, ℝ) := fun n ↦ f₀ ⊔ (f n - ContinuousMap.const X δ)
  have hg_ant : Antitone g := by
    intro m n hmn x
    change max (f₀ x) (f n x - δ) ≤ max (f₀ x) (f m x - δ)
    exact max_le_max_left _ (sub_le_sub_right (hant hmn x) δ)
  have hg_ge : ∀ n : ℕ, f₀ ≤ g n := fun _ ↦ le_sup_left
  have hu_g_ge : ∀ n : ℕ, u f₀ + δ ≤ u (g n) := by
    intro n
    have hshift : f n - ContinuousMap.const X δ = f n + ContinuousMap.const X (-δ) := by
      ext x
      change f n x - δ = f n x + -δ
      ring
    have hle : u (f n - ContinuousMap.const X δ) ≤ u (g n) :=
      hu.monotone _ _ le_sup_right
    rw [hshift, hu.translate] at hle
    linarith [hu_fn_gt n]
  let G : ℕ → Set X := fun n ↦ {x : X | f₀ x < g n x}
  have hG_closure : ∀ n : ℕ, closure (G n) ⊆ {x : X | f₀ x + δ ≤ f n x} := by
    intro n
    have hcl : IsClosed {x : X | f₀ x + δ ≤ f n x} :=
      isClosed_le (f₀.continuous.add continuous_const) (f n).continuous
    refine hcl.closure_subset_iff.mpr fun x hx ↦ ?_
    change f₀ x < max (f₀ x) (f n x - δ) at hx
    have hlt : f₀ x < f n x - δ := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
    change f₀ x + δ ≤ f n x
    linarith
  have hG_iInter : (⋂ n : ℕ, closure (G n)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra! hx_all
    have hle_all : ∀ n : ℕ, f₀ x + δ ≤ f n x := fun n ↦ hG_closure n (hx_all n)
    have hlim : f₀ x + δ ≤ f₀ x := ge_of_tendsto' (htend x) hle_all
    linarith
  let h : ℕ → C(X, ℝ) := fun n ↦ ((n : ℝ) + 1) • f₀ - (n : ℝ) • g n
  have hh_eq_of_notMem : ∀ {N₀ : ℕ} {x : X}, x ∉ closure (G N₀) →
      ∀ n ≥ N₀, h n x = f₀ x := by
    intro N₀ x hxN₀ n hn
    have hxG : x ∉ G N₀ := fun hx ↦ hxN₀ (subset_closure hx)
    have hgN₀_le : g N₀ x ≤ f₀ x := not_lt.mp hxG
    have hgn_le : g n x ≤ g N₀ x := hg_ant hn x
    have hgn_ge : f₀ x ≤ g n x := hg_ge n x
    have hgn_eq : g n x = f₀ x := le_antisymm (le_trans hgn_le hgN₀_le) hgn_ge
    change ((n : ℝ) + 1) * f₀ x - (n : ℝ) * g n x = f₀ x
    rw [hgn_eq]
    ring
  have hh_bdd : ∀ x : X, BddBelow (Set.range (fun n ↦ h n x)) := by
    intro x
    have hx_not : x ∉ ⋂ n : ℕ, closure (G n) := by simp [hG_iInter]
    simp only [Set.mem_iInter, not_forall] at hx_not
    obtain ⟨N₀, hxN₀⟩ := hx_not
    let s : Finset ℝ := (Finset.range (N₀ + 1)).image (fun n ↦ h n x)
    have hs_ne : s.Nonempty := ⟨h 0 x, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀), rfl⟩⟩
    refine ⟨s.min' hs_ne, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ N₀
    · exact Finset.min'_le s _ (Finset.mem_image.mpr
        ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
    · have hN₀_mem : h N₀ x ∈ s := Finset.mem_image.mpr
        ⟨N₀, Finset.mem_range.mpr (Nat.lt_succ_self N₀), rfl⟩
      have heq_n : h n x = f₀ x := hh_eq_of_notMem hxN₀ n (Nat.le_of_not_ge hn)
      have heq_N₀ : h N₀ x = f₀ x := hh_eq_of_notMem hxN₀ N₀ le_rfl
      dsimp only
      rw [heq_n, ← heq_N₀]
      exact Finset.min'_le s _ hN₀_mem
  let F_fun : X → ℝ := fun x ↦ ⨅ n : ℕ, h n x
  have hF_eq_inf' : ∀ {N₀ : ℕ} {x : X}, x ∉ closure (G N₀) →
      F_fun x = Finset.inf' (Finset.range (N₀ + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ (fun n ↦ h n x) := by
    intro N₀ x hxN₀
    apply le_antisymm
    · refine (Finset.le_inf'_iff _ _).mpr fun n _ ↦ ciInf_le (hh_bdd x) n
    · refine le_ciInf fun n ↦ ?_
      by_cases hn : n ≤ N₀
      · exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      · have heq_n : h n x = f₀ x := hh_eq_of_notMem hxN₀ n (Nat.le_of_not_ge hn)
        have heq_N₀ : h N₀ x = f₀ x := hh_eq_of_notMem hxN₀ N₀ le_rfl
        rw [heq_n, ← heq_N₀]
        exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self N₀))
  have hF_cont : Continuous F_fun := by
    refine SeqContinuous.continuous fun u_seq x hux ↦ ?_
    let K : Set X := insert x (Set.range u_seq)
    have hK_comp : IsCompact K := hux.isCompact_insert_range
    have hK_disj : Disjoint K (⋂ n : ℕ, closure (G n)) :=
      Set.disjoint_iff_inter_eq_empty.mpr (by rw [hG_iInter, Set.inter_empty])
    obtain ⟨s, hs_disj⟩ := hK_comp.elim_finite_subfamily_closed (fun n ↦ closure (G n))
      (fun _ ↦ isClosed_closure) hK_disj
    let N₀ : ℕ := s.sup id
    have hG_ant : Antitone (fun n ↦ closure (G n)) := by
      intro m n hmn
      refine closure_mono fun z hz ↦ ?_
      exact lt_of_lt_of_le hz (hg_ant hmn z)
    have hK_notMem : ∀ z ∈ K, z ∉ closure (G N₀) := by
      intro z hzK hzN₀
      have hz_all : z ∈ ⋂ n ∈ s, closure (G n) := by
        simp only [Set.mem_iInter]
        intro n hn
        exact hG_ant (Finset.le_sup (f := id) hn) hzN₀
      exact Set.disjoint_left.mp hs_disj hzK hz_all
    have hfin_inf_cont : ∀ (t : Finset ℕ) (ht : t.Nonempty),
        Continuous (fun z : X ↦ t.inf' ht (fun n ↦ h n z)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => rintro ⟨_, hmem⟩; exact (Finset.notMem_empty _ hmem).elim
      | @insert a t ha ih =>
        intro _
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using (h a).continuous
        · have heq : (fun z : X ↦ (insert a t).inf' (Finset.insert_nonempty a t) (fun n ↦ h n z)) =
              fun z : X ↦ min (h a z) (t.inf' ht (fun n ↦ h n z)) := by
            ext z
            exact Finset.inf'_insert ht (f := fun n ↦ h n z)
          rw [heq]
          exact (h a).continuous.min (ih ht)
    let P : X → ℝ := fun z ↦ Finset.inf' (Finset.range (N₀ + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ (fun n ↦ h n z)
    have hP_cont : Continuous P := hfin_inf_cont _ _
    have hPx : F_fun x = P x := hF_eq_inf' (hK_notMem x (Set.mem_insert x _))
    have hPu : ∀ m : ℕ, F_fun (u_seq m) = P (u_seq m) := fun m ↦
      hF_eq_inf' (hK_notMem (u_seq m) (Set.mem_insert_of_mem x (Set.mem_range_self m)))
    rw [hPx]
    exact ((hP_cont.tendsto x).comp hux).congr fun m ↦ (hPu m).symm
  let F : C(X, ℝ) := ⟨F_fun, hF_cont⟩
  have huF_bound : ∀ n : ℕ, u F ≤ u f₀ - ((n : ℝ) + 1) * δ := by
    intro n
    have hF_le : F ≤ h (n + 1) := fun x ↦ ciInf_le (hh_bdd x) (n + 1)
    have huF_le : u F ≤ u (h (n + 1)) := hu.monotone F (h (n + 1)) hF_le
    let a : ℝ := 1 / ((n : ℝ) + 2)
    let b : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp
      ring
    have hcomb : a • h (n + 1) + b • g (n + 1) = f₀ := by
      ext x
      change a * ((((n + 1 : ℕ) : ℝ) + 1) * f₀ x - ((n + 1 : ℕ) : ℝ) * g (n + 1) x) +
        b * g (n + 1) x = f₀ x
      dsimp only [a, b]
      push_cast
      field_simp
      ring
    have hconc := hu.concave.2 (Set.mem_univ (h (n + 1))) (Set.mem_univ (g (n + 1))) ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have hmul : ((n : ℝ) + 2) * (a * u (h (n + 1)) + b * u (g (n + 1))) ≤
        ((n : ℝ) + 2) * u f₀ :=
      mul_le_mul_of_nonneg_left hconc hn2_pos.le
    have hmul_lhs : ((n : ℝ) + 2) * (a * u (h (n + 1)) + b * u (g (n + 1))) =
        u (h (n + 1)) + ((n : ℝ) + 1) * u (g (n + 1)) := by
      dsimp only [a, b]
      field_simp
    rw [hmul_lhs] at hmul
    have hg_term : ((n : ℝ) + 1) * (u f₀ + δ) ≤ ((n : ℝ) + 1) * u (g (n + 1)) :=
      mul_le_mul_of_nonneg_left (hu_g_ge (n + 1)) (by positivity)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((u f₀ - u F) / δ)
  have hN_mul : u f₀ - u F < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hcontra := huF_bound N
  linarith

end Theorem4

section Lemma3

/-- Helper for Lemma 3: if `(x n)` in a metrizable space `X` has no convergent subsequence and is
injective, there exist continuous peak functions `θ : ℕ → C(X, ℝ)` in `[0, 1]` with
`θ n (x n) = 1` supported in pairwise disjoint locally finite closed neighborhoods. -/
private theorem exists_locallyFinite_peak_sequence_of_injective
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (x : ℕ → X) (hx_inj : Function.Injective x)
    (hx : ∀ (y : X) (φ : ℕ → ℕ), StrictMono φ →
      ¬ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds y)) :
    ∃ θ : ℕ → C(X, ℝ),
      (∀ n z, 0 ≤ θ n z ∧ θ n z ≤ 1) ∧
      (∀ n, θ n (x n) = 1) ∧
      (∀ z : X, (∀ k : ℕ, θ k z = 0) ∨ ∃ k : ℕ, ∀ m ≠ k, θ m z = 0) ∧
      (∀ a : ℕ → ℝ, (∀ z : X, Summable (fun n ↦ a n * θ n z)) ∧
        Continuous (fun z : X ↦ ∑' n : ℕ, a n * θ n z)) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hclosed_image : ∀ J : Set ℕ, IsClosed (x '' J) := by
    intro J
    refine IsSeqClosed.isClosed fun u y huJ huy ↦ ?_
    choose k hkJ hkx using huJ
    by_cases hfin : (Set.range k).Finite
    · obtain ⟨⟨n₀, hn₀_mem⟩, hn₀_inf⟩ :=
        hfin.exists_infinite_fiber fun m : ℕ ↦ (⟨k m, Set.mem_range_self m⟩ : Set.range k)
      have hfreq : ∃ᶠ m in Filter.atTop, k m = n₀ := by
        rw [Filter.frequently_atTop]
        intro N
        have hinf' :
            ({m : ℕ | (⟨k m, Set.mem_range_self m⟩ : Set.range k) = ⟨n₀, hn₀_mem⟩} \
              ↑(Finset.range N)).Infinite :=
          Set.Infinite.sdiff (Set.infinite_coe_iff.mp hn₀_inf) (Finset.finite_toSet _)
        obtain ⟨m, hm_eq, hm_not⟩ := hinf'.nonempty
        rw [Finset.mem_coe, Finset.mem_range, not_lt] at hm_not
        exact ⟨m, hm_not, congrArg Subtype.val hm_eq⟩
      obtain ⟨φ, hφ_mono, hφ_eq⟩ := extraction_of_frequently_atTop hfreq
      have hconst : Filter.Tendsto (fun i ↦ u (φ i)) Filter.atTop (nhds (x n₀)) := by
        have heq : (fun i ↦ u (φ i)) = fun _ ↦ x n₀ := by
          ext i
          rw [← hkx (φ i), hφ_eq i]
        rw [heq]
        exact tendsto_const_nhds
      have hy_eq : y = x n₀ := tendsto_nhds_unique (huy.comp hφ_mono.tendsto_atTop) hconst
      rw [hy_eq]
      exact ⟨n₀, hφ_eq 0 ▸ hkJ (φ 0), rfl⟩
    · have hex_step : ∀ p : ℕ, ∃ m : ℕ, p < m ∧ k p < k m := by
        intro p
        let B : ℕ := ((Finset.range (p + 1)).image k).sup id
        have hinf : ((Set.range k) \ ↑(Finset.range (B + 1))).Infinite :=
          Set.Infinite.sdiff hfin (Finset.finite_toSet _)
        obtain ⟨_, ⟨⟨m, rfl⟩, hm_not⟩⟩ := hinf.nonempty
        rw [Finset.mem_coe, Finset.mem_range, not_lt] at hm_not
        have hB_lt : B < k m := Nat.lt_of_succ_le hm_not
        have hp_le_B : k p ≤ B := Finset.le_sup (f := id)
          (Finset.mem_image_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_self p)))
        refine ⟨m, ?_, lt_of_le_of_lt hp_le_B hB_lt⟩
        by_contra hmp
        have hm_le_B : k m ≤ B := Finset.le_sup (f := id)
          (Finset.mem_image_of_mem k
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt hmp))))
        exact not_lt_of_ge hm_le_B hB_lt
      let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hex_step prev)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦
        (Classical.choose_spec (hex_step (φ i))).1
      have hkφ_mono : StrictMono (k ∘ φ) := strictMono_nat_of_lt_succ fun i ↦
        (Classical.choose_spec (hex_step (φ i))).2
      have htend_sub : Filter.Tendsto (x ∘ (k ∘ φ)) Filter.atTop (nhds y) := by
        have heq : x ∘ (k ∘ φ) = u ∘ φ := by
          ext i
          exact hkx (φ i)
        rw [heq]
        exact huy.comp hφ_mono.tendsto_atTop
      exact False.elim (hx y (k ∘ φ) hkφ_mono htend_sub)
  have hIoi_ne : ∀ n : ℕ, (x '' Set.Ioi n).Nonempty := fun n ↦
    ⟨x (n + 1), ⟨n + 1, Nat.lt_succ_self n, rfl⟩⟩
  have hnotMem_Ioi : ∀ n : ℕ, x n ∉ x '' Set.Ioi n := by
    rintro n ⟨m, hm, hxm⟩
    exact Nat.ne_of_lt hm (hx_inj hxm.symm)
  have hinfDist_pos : ∀ n : ℕ, 0 < Metric.infDist (x n) (x '' Set.Ioi n) := by
    intro n
    have hcl : closure (x '' Set.Ioi n) = x '' Set.Ioi n := (hclosed_image (Set.Ioi n)).closure_eq
    have hnot_cl : x n ∉ closure (x '' Set.Ioi n) := by
      rw [hcl]
      exact hnotMem_Ioi n
    exact (Metric.infDist_pos_iff_notMem_closure (hIoi_ne n)).mp hnot_cl
  let η : ℕ → ℝ := Nat.rec
    ((1 / 4) * Metric.infDist (x 0) (x '' Set.Ioi 0))
    (fun n prev ↦ min (prev / 2) ((1 / 4) * Metric.infDist (x (n + 1)) (x '' Set.Ioi (n + 1))))
  have hη_pos : ∀ n : ℕ, 0 < η n := by
    intro n
    induction n with
    | zero =>
      have h0 : η 0 = (1 / 4) * Metric.infDist (x 0) (x '' Set.Ioi 0) := rfl
      rw [h0]
      linarith [hinfDist_pos 0]
    | succ n ih =>
      simp only [η] at ih ⊢
      exact lt_min (by linarith) (by linarith [hinfDist_pos (n + 1)])
  have hη_half : ∀ n : ℕ, η (n + 1) ≤ η n / 2 := fun _ ↦ min_le_left _ _
  have hη_quarter : ∀ n : ℕ, η n ≤ (1 / 4) * Metric.infDist (x n) (x '' Set.Ioi n) := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _
  have hη_ant : Antitone η := antitone_nat_of_succ_le fun n ↦ by
    linarith [hη_half n, hη_pos n]
  have hη_tend : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have hpow : ∀ n : ℕ, η n ≤ η 0 * (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          η (n + 1) ≤ η n / 2 := hη_half n
          _ ≤ (η 0 * (1 / 2 : ℝ) ^ n) / 2 := by linarith
          _ = η 0 * (1 / 2 : ℝ) ^ (n + 1) := by ring
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ η 0 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun n ↦ (hη_pos n).le) hpow
  let O : ℕ → Set X := fun n ↦ Metric.ball (x n) (η n)
  have hO_disj : Pairwise fun m n ↦ Disjoint (closure (O m)) (closure (O n)) := by
    have hlt_disj : ∀ {m n : ℕ}, m < n → Disjoint (closure (O m)) (closure (O n)) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro z hzm hzn
      have hdm : dist z (x m) ≤ η m := Metric.closure_ball_subset_closedBall hzm
      have hdn : dist z (x n) ≤ η n := Metric.closure_ball_subset_closedBall hzn
      have hη_nm : η n ≤ η m := hη_ant hmn.le
      have hd_mn : dist (x m) (x n) ≤ 2 * η m := by
        calc
          dist (x m) (x n) ≤ dist (x m) z + dist z (x n) := dist_triangle _ _ _
          _ = dist z (x m) + dist z (x n) := by rw [dist_comm (x m) z]
          _ ≤ η m + η n := add_le_add hdm hdn
          _ ≤ 2 * η m := by linarith
      have hinf_le : Metric.infDist (x m) (x '' Set.Ioi m) ≤ dist (x m) (x n) :=
        Metric.infDist_le_dist_of_mem ⟨n, hmn, rfl⟩
      have hq : 4 * η m ≤ Metric.infDist (x m) (x '' Set.Ioi m) := by linarith [hη_quarter m]
      linarith [hη_pos m]
    intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj hlt
    · exact (hlt_disj hgt).symm
  have hO_locFin : LocallyFinite (fun n ↦ closure (O n)) := by
    by_contra hnot_lf
    unfold LocallyFinite at hnot_lf
    push Not at hnot_lf
    obtain ⟨y, hy⟩ := hnot_lf
    let S : ℕ → Set ℕ := fun j ↦
      {n : ℕ | (closure (O n) ∩ Metric.ball y ((1 / 2 : ℝ) ^ j)).Nonempty}
    have hS_inf : ∀ j : ℕ, (S j).Infinite := fun j ↦
      hy (Metric.ball y ((1 / 2 : ℝ) ^ j)) (Metric.ball_mem_nhds y (by positivity))
    let φ : ℕ → ℕ := Nat.rec
      (Classical.choose (hS_inf 0).nonempty)
      (fun j prev ↦ Classical.choose
        ((hS_inf (j + 1)).sdiff (Finset.finite_toSet (Finset.range (prev + 1)))).nonempty)
    have hφ_mem : ∀ j : ℕ, φ j ∈ S j := by
      intro j
      cases j with
      | zero => exact Classical.choose_spec (hS_inf 0).nonempty
      | succ j =>
        exact (Classical.choose_spec
          ((hS_inf (j + 1)).sdiff (Finset.finite_toSet (Finset.range (φ j + 1)))).nonempty).1
    have hφ_mono : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun j ↦ ?_
      have hnot_mem := (Classical.choose_spec
        ((hS_inf (j + 1)).sdiff (Finset.finite_toSet (Finset.range (φ j + 1)))).nonempty).2
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot_mem
      exact Nat.lt_of_succ_le hnot_mem
    choose z hz_cl hz_ball using hφ_mem
    have hdist_tend : Filter.Tendsto (fun j ↦ dist (x (φ j)) y) Filter.atTop (nhds 0) := by
      have hbound : ∀ j : ℕ, dist (x (φ j)) y ≤ η j + (1 / 2 : ℝ) ^ j := by
        intro j
        have hd1 : dist (z j) (x (φ j)) ≤ η (φ j) :=
          Metric.closure_ball_subset_closedBall (hz_cl j)
        have hd2 : dist (z j) y < (1 / 2 : ℝ) ^ j := Metric.mem_ball.mp (hz_ball j)
        have hd3 : η (φ j) ≤ η j := hη_ant (hφ_mono.id_le j)
        calc
          dist (x (φ j)) y ≤ dist (x (φ j)) (z j) + dist (z j) y := dist_triangle _ _ _
          _ = dist (z j) (x (φ j)) + dist (z j) y := by rw [dist_comm]
          _ ≤ η (φ j) + (1 / 2 : ℝ) ^ j := add_le_add hd1 hd2.le
          _ ≤ η j + (1 / 2 : ℝ) ^ j := add_le_add_left hd3 ((1 / 2 : ℝ) ^ j)
      have hsum_tend : Filter.Tendsto (fun j : ℕ ↦ η j + (1 / 2 : ℝ) ^ j)
          Filter.atTop (nhds 0) := by
        simpa using hη_tend.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
        (fun _ ↦ dist_nonneg) hbound
    have htend_y : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds y) :=
      tendsto_iff_dist_tendsto_zero.mpr hdist_tend
    exact hx y φ hφ_mono htend_y
  have hO_biUnion_closed : ∀ I : Set ℕ, IsClosed (⋃ n ∈ I, closure (O n)) := by
    classical
    intro I
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨U, hU_nhds, hU_fin⟩ := hO_locFin y
    let s : Set ℕ := {n : ℕ | (closure (O n) ∩ U).Nonempty}
    have hs_fin : s.Finite := hU_fin
    let F : Set X := ⋃ n ∈ hs_fin.toFinset.filter (fun n ↦ n ∈ I), closure (O n)
    have hF_closed : IsClosed F :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
    have hyF : y ∉ F := by
      intro hyF
      simp only [F, Set.mem_iUnion] at hyF
      obtain ⟨n, hn_mem, hyn⟩ := hyF
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hn_mem
      exact hy (Set.mem_iUnion₂.mpr ⟨n, hn_mem.2, hyn⟩)
    have hV_nhds : U ∩ Fᶜ ∈ nhds y := Filter.inter_mem hU_nhds (hF_closed.isOpen_compl.mem_nhds hyF)
    refine Filter.mem_of_superset hV_nhds fun z ⟨hzU, hzF⟩ hz_union ↦ ?_
    obtain ⟨n, hnI, hzn⟩ := Set.mem_iUnion₂.mp hz_union
    have hns : n ∈ s := ⟨z, hzn, hzU⟩
    apply hzF
    simp only [F, Set.mem_iUnion]
    refine ⟨n, ?_, hzn⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hns, hnI⟩
  have hO_compl_ne : ∀ n : ℕ, (O n)ᶜ.Nonempty := by
    intro n
    refine ⟨x (n + 1), ?_⟩
    change ¬ dist (x (n + 1)) (x n) < η n
    rw [not_lt, dist_comm]
    have hinf : Metric.infDist (x n) (x '' Set.Ioi n) ≤ dist (x n) (x (n + 1)) :=
      Metric.infDist_le_dist_of_mem ⟨n + 1, Nat.lt_succ_self n, rfl⟩
    have hq : η n ≤ (1 / 4) * Metric.infDist (x n) (x '' Set.Ioi n) := hη_quarter n
    linarith [hη_pos n]
  have hO_denom_pos : ∀ n : ℕ, 0 < Metric.infDist (x n) (O n)ᶜ := by
    intro n
    have hcl : IsClosed (O n)ᶜ := Metric.isOpen_ball.isClosed_compl
    have hnot : x n ∉ closure (O n)ᶜ := by
      rw [hcl.closure_eq, Set.notMem_compl_iff]
      exact Metric.mem_ball_self (hη_pos n)
    exact (Metric.infDist_pos_iff_notMem_closure (hO_compl_ne n)).mp hnot
  let θ : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun z ↦ min (Metric.infDist z (O n)ᶜ) (Metric.infDist (x n) (O n)ᶜ) /
      Metric.infDist (x n) (O n)ᶜ,
      ((Metric.continuous_infDist_pt (O n)ᶜ).min continuous_const).div_const _⟩
  have hθ_range : ∀ n z, 0 ≤ θ n z ∧ θ n z ≤ 1 := by
    intro n z
    have hd_pos : 0 < Metric.infDist (x n) (O n)ᶜ := hO_denom_pos n
    refine ⟨div_nonneg (le_min Metric.infDist_nonneg hd_pos.le) hd_pos.le, ?_⟩
    change min (Metric.infDist z (O n)ᶜ) (Metric.infDist (x n) (O n)ᶜ) /
      Metric.infDist (x n) (O n)ᶜ ≤ 1
    rw [div_le_one hd_pos]
    exact min_le_right _ _
  have hθ_peak : ∀ n, θ n (x n) = 1 := by
    intro n
    have hd_pos : 0 < Metric.infDist (x n) (O n)ᶜ := hO_denom_pos n
    change min (Metric.infDist (x n) (O n)ᶜ) (Metric.infDist (x n) (O n)ᶜ) /
      Metric.infDist (x n) (O n)ᶜ = 1
    rw [min_self, div_self hd_pos.ne']
  have hθ_zero_of_notMem : ∀ {n : ℕ} {z : X}, z ∉ closure (O n) → θ n z = 0 := by
    intro n z hz
    have hzO : z ∉ O n := fun h ↦ hz (subset_closure h)
    have hinf0 : Metric.infDist z (O n)ᶜ = 0 := Metric.infDist_zero_of_mem hzO
    change min (Metric.infDist z (O n)ᶜ) (Metric.infDist (x n) (O n)ᶜ) /
      Metric.infDist (x n) (O n)ᶜ = 0
    rw [hinf0, min_eq_left (hO_denom_pos n).le, zero_div]
  have hθ_atMostOne : ∀ z : X, (∀ k : ℕ, θ k z = 0) ∨ ∃ k : ℕ, ∀ m ≠ k, θ m z = 0 := by
    intro z
    by_cases hz : ∃ k : ℕ, z ∈ closure (O k)
    · obtain ⟨k, hzk⟩ := hz
      refine Or.inr ⟨k, fun m hmk ↦ ?_⟩
      exact hθ_zero_of_notMem (Set.disjoint_left.mp (hO_disj (Ne.symm hmk)) hzk)
    · push Not at hz
      exact Or.inl fun k ↦ hθ_zero_of_notMem (hz k)
  refine ⟨θ, hθ_range, hθ_peak, hθ_atMostOne, fun a ↦ ?_⟩
  have hsumm : ∀ z : X, Summable (fun n ↦ a n * θ n z) := by
    intro z
    rcases hθ_atMostOne z with hall0 | ⟨k, hk0⟩
    · have hzero : (fun n ↦ a n * θ n z) = fun _ ↦ 0 := funext fun n ↦ by simp [hall0 n]
      rw [hzero]
      exact summable_zero
    · refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      rw [hk0 n hn, mul_zero]
  refine ⟨hsumm, continuous_iff_continuousAt.mpr fun y ↦ ?_⟩
  by_cases hy : ∃ k : ℕ, y ∈ closure (O k)
  · obtain ⟨k, hyk⟩ := hy
    let F_k : Set X := ⋃ n ∈ {n : ℕ | n ≠ k}, closure (O n)
    have hFk_closed : IsClosed F_k := hO_biUnion_closed {n : ℕ | n ≠ k}
    have hyFk : y ∉ F_k := by
      intro hyFk
      obtain ⟨n, hnk, hyn⟩ := Set.mem_iUnion₂.mp hyFk
      exact Set.disjoint_left.mp (hO_disj hnk) hyn hyk
    have hU_nhds : F_kᶜ ∈ nhds y := hFk_closed.isOpen_compl.mem_nhds hyFk
    have heq_on : ∀ᶠ z in nhds y,
        (∑' n : ℕ, a n * θ n z) = a k * θ k z := by
      refine Filter.mem_of_superset hU_nhds fun z hzU ↦ ?_
      refine tsum_eq_single k fun n hnk ↦ ?_
      have hzn : z ∉ closure (O n) := fun hzn ↦
        hzU (Set.mem_iUnion₂.mpr ⟨n, hnk, hzn⟩)
      rw [hθ_zero_of_notMem hzn, mul_zero]
    exact ((continuous_const.mul (θ k).continuous).continuousAt).congr_of_eventuallyEq heq_on
  · push Not at hy
    let F_all : Set X := ⋃ n ∈ (Set.univ : Set ℕ), closure (O n)
    have hFall_closed : IsClosed F_all := hO_biUnion_closed Set.univ
    have hyFall : y ∉ F_all := by
      intro hyFall
      obtain ⟨n, _, hyn⟩ := Set.mem_iUnion₂.mp hyFall
      exact hy n hyn
    have hU_nhds : F_allᶜ ∈ nhds y := hFall_closed.isOpen_compl.mem_nhds hyFall
    have heq_on : ∀ᶠ z in nhds y, (∑' n : ℕ, a n * θ n z) = 0 := by
      refine Filter.mem_of_superset hU_nhds fun z hzU ↦ ?_
      have hzero : (fun n ↦ a n * θ n z) = fun _ ↦ 0 := by
        ext n
        have hzn : z ∉ closure (O n) := fun hzn ↦
          hzU (Set.mem_iUnion₂.mpr ⟨n, Set.mem_univ n, hzn⟩)
        rw [hθ_zero_of_notMem hzn, mul_zero]
      dsimp only [Set.mem_ofPred_eq]
      rw [hzero, tsum_zero]
    exact continuousAt_const.congr_of_eventuallyEq heq_on

/-- **Lemma 3** (Delbaen, `arXiv:2209.08137`, Section 7): on any metrizable topological space `X`
(in particular, any Polish space), for any sequence `(x n)` with no convergent subsequence, there
exists a sequence `ψ : ℕ → C(X, ℝ)` of peak functions in `[0, 1]` with `ψ n (x n) = 1` such that
for every real sequence `a : ℕ → ℝ`, the series `∑' n, a n * ψ n z` converges at every `z : X`
and defines a continuous function on `X`. -/
theorem exists_locallyFinite_peak_sequence
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (x : ℕ → X)
    (hx : ∀ (y : X) (φ : ℕ → ℕ), StrictMono φ →
      ¬ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds y)) :
    ∃ ψ : ℕ → C(X, ℝ),
      (∀ n z, 0 ≤ ψ n z ∧ ψ n z ≤ 1) ∧
      (∀ n, ψ n (x n) = 1) ∧
      (∀ a : ℕ → ℝ, (∀ z : X, Summable (fun n ↦ a n * ψ n z)) ∧
        Continuous (fun z : X ↦ ∑' n : ℕ, a n * ψ n z)) := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hfiber_fin : ∀ y : X, {n : ℕ | x n = y}.Finite := by
    intro y
    by_contra hinf
    have hfreq : ∃ᶠ n in Filter.atTop, x n = y := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn_eq, hn_not⟩ :=
        (Set.Infinite.sdiff hinf (Finset.finite_toSet (Finset.range N))).nonempty
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hn_not
      exact ⟨n, hn_not, hn_eq⟩
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := extraction_of_frequently_atTop hfreq
    have htend : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds y) := by
      have heq : x ∘ φ = fun _ ↦ y := funext hφ_eq
      rw [heq]
      exact tendsto_const_nhds
    exact hx y φ hφ_mono htend
  have hex_new : ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ m ≤ k, x n ≠ x m := by
    intro k
    let used : Set ℕ := ⋃ m ∈ Finset.range (k + 1), {n : ℕ | x n = x m}
    have hused_fin : used.Finite :=
      (Finset.finite_toSet (Finset.range (k + 1))).biUnion fun m _ ↦ hfiber_fin (x m)
    have hbad_fin : (used ∪ ↑(Finset.range (k + 1))).Finite :=
      hused_fin.union (Finset.finite_toSet _)
    obtain ⟨n, hn_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    rw [Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Finset.mem_range, not_or, not_lt] at hn_not
    refine ⟨n, Nat.lt_of_succ_le hn_not.2.2, fun m hm heq ↦ hn_not.2.1 ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), heq⟩
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ @Nat.find _ (Classical.decPred _) (hex_new prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦
    (@Nat.find_spec _ (Classical.decPred _) (hex_new (φ i))).1
  have hxφ_inj : Function.Injective (x ∘ φ) := by
    have hlt_ne : ∀ {i j : ℕ}, i < j → x (φ i) ≠ x (φ j) := by
      intro i j hij heq
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
      have hspec := (@Nat.find_spec _ (Classical.decPred _) (hex_new (φ (i + k)))).2 (φ i)
        (hφ_mono.monotone (Nat.le_add_right i k))
      exact hspec heq.symm
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hlt_ne hlt hij)
    · rfl
    · exact False.elim (hlt_ne hgt hij.symm)
  have hxφ_no_conv : ∀ (y : X) (ρ : ℕ → ℕ), StrictMono ρ →
      ¬ Filter.Tendsto ((x ∘ φ) ∘ ρ) Filter.atTop (nhds y) := fun y ρ hρ ↦
    hx y (φ ∘ ρ) (hφ_mono.comp hρ)
  obtain ⟨θ, hθ_range, hθ_peak, hθ_atMostOne, hθ_sum⟩ :=
    exists_locallyFinite_peak_sequence_of_injective (x ∘ φ) hxφ_inj hxφ_no_conv
  have hex_idx : ∀ n : ℕ, ∃ k : ℕ, x n = x (φ k) := by
    intro n
    have hex0 : ∃ m : ℕ, x m = x n := ⟨n, rfl⟩
    let m₀ : ℕ := @Nat.find _ (Classical.decPred _) hex0
    have hm₀_eq : x m₀ = x n := @Nat.find_spec _ (Classical.decPred _) hex0
    have hm₀_min : ∀ m < m₀, x m₀ ≠ x m := fun m hm heq ↦
      @Nat.find_min _ (Classical.decPred _) hex0 m hm (heq.symm.trans hm₀_eq)
    by_contra hnot
    push Not at hnot
    have hlt : ∀ k : ℕ, φ k < m₀ := by
      intro k
      induction k with
      | zero =>
        change 0 < m₀
        refine Nat.pos_of_ne_zero fun hm0 ↦ hnot 0 ?_
        rw [← hm₀_eq, hm0]
        rfl
      | succ k ih =>
        have hcand : φ k < m₀ ∧ ∀ m ≤ φ k, x m₀ ≠ x m :=
          ⟨ih, fun m hm ↦ hm₀_min m (Nat.lt_of_le_of_lt hm ih)⟩
        have hle_m₀ : φ (k + 1) ≤ m₀ :=
          @Nat.find_min' _ (Classical.decPred _) (hex_new (φ k)) m₀ hcand
        refine lt_of_le_of_ne hle_m₀ fun heq_m₀ ↦ hnot (k + 1) ?_
        rw [← hm₀_eq, heq_m₀]
    have hmono_le : ∀ k : ℕ, k ≤ φ k := hφ_mono.id_le
    have : m₀ ≤ φ m₀ := hmono_le m₀
    exact not_lt_of_ge this (hlt m₀)
  choose idx hidx using hex_idx
  have hidx_fiber_fin : ∀ k : ℕ, {n : ℕ | idx n = k}.Finite := by
    intro k
    refine (hfiber_fin (x (φ k))).subset fun n hn ↦ ?_
    change x n = x (φ k)
    rw [hidx n, hn]
  refine ⟨fun n ↦ θ (idx n), fun n z ↦ hθ_range (idx n) z, ?_, fun a ↦ ?_⟩
  · intro n
    rw [hidx n]
    exact hθ_peak (idx n)
  · let b : ℕ → ℝ := fun k ↦ ∑ n ∈ (hidx_fiber_fin k).toFinset, a n
    have hpoint : ∀ z : X, Summable (fun n ↦ a n * θ (idx n) z) ∧
        (∑' n : ℕ, a n * θ (idx n) z) = ∑' k : ℕ, b k * θ k z := by
      intro z
      rcases hθ_atMostOne z with hall0 | ⟨k, hk0⟩
      · have hzero_n : (fun n ↦ a n * θ (idx n) z) = fun _ ↦ 0 :=
          funext fun n ↦ by simp [hall0 (idx n)]
        have hzero_k : (fun k ↦ b k * θ k z) = fun _ ↦ 0 :=
          funext fun k ↦ by simp [hall0 k]
        rw [hzero_n, hzero_k]
        simp
      · have hsupp : ∀ n ∉ (hidx_fiber_fin k).toFinset, a n * θ (idx n) z = 0 := by
          intro n hn
          rw [Set.Finite.mem_toFinset] at hn
          rw [hk0 (idx n) hn, mul_zero]
        refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
        rw [tsum_eq_sum hsupp, tsum_eq_single k (fun m hmk ↦ by rw [hk0 m hmk, mul_zero])]
        have hfactor : ∑ n ∈ (hidx_fiber_fin k).toFinset, a n * θ (idx n) z =
            ∑ n ∈ (hidx_fiber_fin k).toFinset, a n * θ k z := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Set.Finite.mem_toFinset] at hn
          rw [hn]
        rw [hfactor, ← Finset.sum_mul]
    exact ⟨fun z ↦ (hpoint z).1, ((hθ_sum b).2).congr fun z ↦ (hpoint z).2.symm⟩

end Lemma3

end Papers.arxiv_2209_08137
