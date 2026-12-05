module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Oliver Janzer, "Rational
   exponents near two", arXiv:2203.03375, https://arxiv.org/abs/2203.03375, DOI:
   https://doi.org/10.19086/aic.2022.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2203_03375.Defs
public import Papers.arxiv_2203_03375.HeavyStars
public import Papers.arxiv_2203_03375.RichCopies

import PaperLib.Combinatorics.ExtremalGraphTheory.AlmostRegular
import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks: Upper Bounds for $T_{r,s,s'}^t$

Formalizes Section 3 (`\section{Concluding remarks}`) of David Conlon and Oliver Janzer,
*Rational Exponents Near Two* (`arXiv:2203.03375`, *Advances in Combinatorics* 2022:9), proving the
upper bound $\mathrm{ex}(n, T_{r,s,s'}^t) = O(n^{2 - \frac{r+1}{rs+r+s'}})$ for all integers
$s' \ge 1$, $s \ge s' - 1$, $r \ge s - s' + 1$, and $t \ge 1$:

1. **Degenerate branch and leaf cases ($r = 0$ and $s = 0$)**:
   when $r = 0$, $T_{0,s,s'}^t \cong K_{s',t}$ embeds by $s'$-star counting; when $s = 0$ and
   $s' = 1$, $T_{r,0,1}^t$ is a subdivided star on $1 + t(r + 1)$ vertices with linear extremal
   number.
2. **Almost-regular bipartite embedding for $T_{r,s,s'}^t$**:
   `exists_tPower_of_almostRegular_bipartite` establishes the Section 3 analogue of the
   almost-regular bipartite embedding theorem by fixing $(r - 1)s + s'$ leaves, applying bipartite
   dependent random choice (`exists_fPower_of_bipartite_heavy_degree`) to place the $t$ centers of
   $F_{r,s}^t$ inside the generalized branch locus `commonBranchLocusWithExtra`, and extending by
   the $s'$ fixed extra leaves.
3. **Quantitative and asymptotic Turán bounds**:
   `exists_extremalNumber_tPower_le` and `extremalNumber_tPower_isBigO`.

## Main declarations

* `Papers.arxiv_2203_03375.exists_tPower_of_almostRegular_bipartite`
* `Papers.arxiv_2203_03375.exists_extremalNumber_tPower_le`
* `Papers.arxiv_2203_03375.extremalNumber_tPower_isBigO`

## Source correspondence

Corresponds to `aic_oliver.tex`:
- Section 3 (`\section{Concluding remarks}`, lines 395–410):
  `exists_tPower_of_almostRegular_bipartite`, `exists_extremalNumber_tPower_le`,
  `extremalNumber_tPower_isBigO`.

## Formalization Notes

None. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_03375

open Asymptotics Filter Finset Fintype SimpleGraph

/-! ### 1. Edge Case $r = 0$: Star-Counting Embedding for $T_{0,s,s'}^t$ -/

private lemma pow_le_factorial_mul_choose {m k : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hkm : k ≤ m)
    (hy : y + (k : ℝ) ≤ (m : ℝ) + 1) :
    y ^ k ≤ (Nat.factorial k : ℝ) * (m.choose k : ℝ) := by
  have hprod_real : (∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ)) =
      (Nat.factorial k : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range m k).symm.trans
      (Nat.descFactorial_eq_factorial_mul_choose m k)
  rw [← hprod_real, show y ^ k = ∏ _i ∈ Finset.range k, y by rw [Finset.prod_const, card_range]]
  gcongr with i hi
  rw [Finset.mem_range] at hi; rw [Nat.cast_sub (by omega : i ≤ m)]
  linarith [show (i : ℝ) + 1 ≤ (k : ℝ) by exact_mod_cast hi]

private noncomputable def copyTPowerZeroOfCommonNeighbors
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s s' t : ℕ} {S T : Finset V}
    (hS : #S = s') (hT : #T = t) (hsub : T ⊆ commonNeighbors G S) :
    (tPower 0 s s' t).Copy G := by
  let eS : Fin s' ≃ S :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS, Fintype.card_fin])).symm
  let eT : Fin t ≃ T :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hT, Fintype.card_fin])).symm
  have hadj_TS : ∀ (k : Fin t) (m : Fin s'), G.Adj (eT k).1 (eS m).1 := fun k m ↦
    (mem_commonNeighbors_iff G).mp (hsub (eT k).2) (eS m).1 (eS m).2
  have hclass : ∀ x : RootedPowerVertex (treeRootSet 0 s s') t,
      (∃ m : Fin s', x = .inl ⟨.extra m, mem_treeRootSet_extra m⟩) ∨
      (∃ k : Fin t, x = .inr (k, ⟨.center, mem_treeRootSet_center⟩)) := by
    rintro (⟨u, hu⟩ | ⟨k, ⟨u, hu⟩⟩) <;> cases u
    all_goals first
      | exact Fin.elim0 ‹_› | exact absurd hu mem_treeRootSet_center
      | exact absurd (mem_treeRootSet_extra _) hu
      | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨k, rfl⟩
  let toV : RootedPowerVertex (treeRootSet 0 s s') t → V
    | .inl ⟨.extra m, _⟩ => (eS m).1 | .inl ⟨.leaf i _, _⟩ => Fin.elim0 i
    | .inl ⟨.center, h⟩ => absurd h mem_treeRootSet_center | .inl ⟨.mid i, _⟩ => Fin.elim0 i
    | .inr (k, ⟨.center, _⟩) => (eT k).1 | .inr (_, ⟨.mid i, _⟩) => Fin.elim0 i
    | .inr (_, ⟨.leaf i _, _⟩) => Fin.elim0 i
    | .inr (_, ⟨.extra m, h⟩) => absurd (mem_treeRootSet_extra m) h
  have hinj : Function.Injective toV := fun x₁ x₂ h ↦ by
    rcases hclass x₁ with ⟨m₁, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hclass x₂ with ⟨m₂, rfl⟩ | ⟨k₂, rfl⟩
    exacts [by rw [eS.injective (Subtype.ext h)], absurd h (G.ne_of_adj (hadj_TS k₂ m₁)).symm,
      absurd h (G.ne_of_adj (hadj_TS k₁ m₂)), by rw [eT.injective (Subtype.ext h)]]
  have hhom : ∀ {x₁ x₂}, (tPower 0 s s' t).Adj x₁ x₂ → G.Adj (toV x₁) (toV x₂) := by
    intro x₁ x₂ hadj
    rcases hclass x₁ with ⟨m₁, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hclass x₂ with ⟨m₂, rfl⟩ | ⟨k₂, rfl⟩
    exacts [False.elim (rootedPower_adj_inl_inl.mp hadj), (hadj_TS k₂ m₁).symm,
      hadj_TS k₁ m₂, False.elim (rootedPower_adj_inr_inr.mp hadj).2]
  exact ⟨⟨toV, @hhom⟩, hinj⟩

private theorem exists_tPower_zero_of_min_degree
    {s s' t : ℕ} (hs' : 1 ≤ s') (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → ∀ δ : ℝ, (∀ v : V, δ ≤ (G.degree v : ℝ)) →
          C * (Fintype.card V : ℝ) ^ ((1 : ℝ) - 1 / (s' : ℝ)) ≤ δ →
          tPower 0 s s' t ⊑ G := by
  let B : ℝ := (s' : ℝ) + (t : ℝ) * (Nat.factorial s' : ℝ) + 1
  have hB_gt1 : 1 < B := by
    linarith [show (1 : ℝ) ≤ (s' : ℝ) by exact_mod_cast hs',
      show (0 : ℝ) ≤ (t : ℝ) * (Nat.factorial s' : ℝ) by positivity]
  refine ⟨2 * B, by positivity, fun {V} _ _ G _ hV δ hmin hδ ↦ ?_⟩
  by_cases hex : ∃ S ∈ (Finset.univ : Finset V).powersetCard s', t ≤ #(commonNeighbors G S)
  · obtain ⟨S, hS_mem, hSt⟩ := hex
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hSt
    exact ⟨copyTPowerZeroOfCommonNeighbors (Finset.mem_powersetCard.mp hS_mem).2 hT_card hT_sub⟩
  · exfalso; push Not at hex
    let n : ℕ := Fintype.card V
    have hn_pos : 1 ≤ n := Fintype.card_pos
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hexp_nonneg : 0 ≤ (1 : ℝ) - 1 / (s' : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hs'
    have hδ_ge_2B : 2 * B ≤ δ :=
      (mul_one (2 * B)).symm.le.trans ((mul_le_mul_of_nonneg_left
        (Real.one_le_rpow hnR_ge1 hexp_nonneg) (by positivity)).trans hδ)
    let stars : Finset (V × Finset V) :=
      ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V).powersetCard s').filter fun p ↦
        p.2 ⊆ G.neighborFinset p.1
    have hstars_left : #stars = ∑ v : V, (G.degree v).choose s' := by
      rw [Finset.card_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.card_filter, ← card_neighborFinset_eq_degree,
        ← Finset.card_powersetCard s' (G.neighborFinset v)]
      congr 1; ext S; simp [Finset.mem_powersetCard, and_comm]
    have hstars_right : #stars ≤ t * n ^ s' := by
      have hfib : #stars =
          ∑ S ∈ (Finset.univ : Finset V).powersetCard s', #(commonNeighbors G S) := by
        rw [Finset.card_filter, Finset.sum_product_right]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.card_filter]
        congr 1; ext v; simp [mem_commonNeighbors_iff, Finset.subset_iff, mem_neighborFinset]
      exact (hfib.trans_le (Finset.sum_le_sum fun S hS ↦ (hex S hS).le)).trans
        ((by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          mul_comm] : _ = t * n.choose s').trans_le
          (Nat.mul_le_mul_left t (Nat.choose_le_pow n s')))
    have hv_lower :
        ∀ v : V, (δ / 2) ^ s' ≤ (Nat.factorial s' : ℝ) * ((G.degree v).choose s' : ℝ) := fun v ↦ by
      have : (0 : ℝ) ≤ (t : ℝ) * (Nat.factorial s' : ℝ) := by positivity
      have hdeg_ge : 2 * s' ≤ G.degree v := by
        exact_mod_cast (by push_cast; linarith [hmin v] : ((2 * s' : ℕ) : ℝ) ≤ (G.degree v : ℝ))
      exact pow_le_factorial_mul_choose (by linarith) (by omega) (by linarith [hmin v])
    have hsum_lower : (n : ℝ) * (δ / 2) ^ s' ≤ (Nat.factorial s' : ℝ) * (#stars : ℝ) :=
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        (n : ℝ) * (δ / 2) ^ s' = ∑ _v : V, (δ / 2) ^ s').trans_le
        ((Finset.sum_le_sum fun v _ ↦ hv_lower v).trans_eq
          (by rw [← Finset.mul_sum, hstars_left, Nat.cast_sum]))
    have hB_pow : B ^ s' * (n : ℝ) ^ s' ≤ (n : ℝ) * (δ / 2) ^ s' := by
      have hhalf_ge : B * (n : ℝ) ^ ((1 : ℝ) - 1 / (s' : ℝ)) ≤ δ / 2 := by linarith
      have hrpow_id : (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) - 1 / (s' : ℝ))) ^ s' = (n : ℝ) ^ s' := by
        have hs'R_ne : (s' : ℝ) ≠ 0 := by positivity
        have hexp : (1 : ℝ) + ((1 : ℝ) - 1 / (s' : ℝ)) * (s' : ℝ) = (s' : ℝ) := by
          field_simp; ring
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) - 1 / (s' : ℝ))) s',
          ← Real.rpow_mul hnR_pos.le,
          ← Real.rpow_one_add' hnR_pos.le (by rw [hexp]; positivity), hexp, Real.rpow_natCast]
      exact (by rw [mul_pow, ← mul_assoc, mul_comm (n : ℝ) (B ^ s'), mul_assoc, hrpow_id] :
        B ^ s' * (n : ℝ) ^ s' = (n : ℝ) * (B * (n : ℝ) ^ ((1 : ℝ) - 1 / (s' : ℝ))) ^ s').trans_le
        (by gcongr)
    have hB_ge : B ≤ B ^ s' := le_self_pow₀ hB_gt1.le (by omega)
    have hstars_upper_real : (#stars : ℝ) ≤ (t : ℝ) * (n : ℝ) ^ s' := by exact_mod_cast hstars_right
    have hchain : B * (n : ℝ) ^ s' ≤ ((Nat.factorial s' : ℝ) * (t : ℝ)) * (n : ℝ) ^ s' :=
      (show B * (n : ℝ) ^ s' ≤ B ^ s' * (n : ℝ) ^ s' by gcongr).trans
        (hB_pow.trans (hsum_lower.trans
          ((show _ ≤ (Nat.factorial s' : ℝ) * ((t : ℝ) * (n : ℝ) ^ s') by gcongr).trans_eq
            (by ring))))
    have hB_le : B ≤ (Nat.factorial s' : ℝ) * (t : ℝ) :=
      le_of_mul_le_mul_right hchain (by positivity)
    linarith [show (0 : ℝ) ≤ (s' : ℝ) by positivity,
      show B = (s' : ℝ) + (t : ℝ) * (Nat.factorial s' : ℝ) + 1 from rfl]

/-! ### 2. Edge Case $s = 0, s' = 1$: Subdivided-Star Extremal Bound for $T_{r,0,1}^t$ -/

private theorem exists_tPower_s_zero_of_min_degree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (r t : ℕ) [Nonempty V] (hdeg : ∀ v : V, 1 + t * (r + 1) ≤ G.degree v) :
    tPower r 0 1 t ⊑ G := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hu₀_card : t ≤ #(G.neighborFinset u₀) := by
    rw [card_neighborFinset_eq_degree]; have := hdeg u₀; nlinarith
  obtain ⟨Sc, hSc_sub, hSc_card⟩ := Finset.exists_subset_card_eq hu₀_card
  let fc : Fin t ≃ Sc :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hSc_card, Fintype.card_fin])).symm
  have hadj_u₀ : ∀ k : Fin t, G.Adj u₀ (fc k).1 := fun k ↦
    (mem_neighborFinset G u₀ _).mp (hSc_sub (fc k).2)
  have hu₀_not_Sc : u₀ ∉ Sc := fun h ↦
    G.loopless.irrefl u₀ ((mem_neighborFinset G u₀ u₀).mp (hSc_sub h))
  let A : Finset V := insert u₀ Sc
  have hcard_A : #A = 1 + t := by rw [Finset.card_insert_of_notMem hu₀_not_Sc, hSc_card, add_comm]
  let idx : Fin t × Fin r ≃ Fin (t * r) := finProdFinEquiv
  have hgreedy : ∀ n : ℕ, (hn : n ≤ t * r) → ∃ z : Fin n → V, Function.Injective z ∧
      ∀ m : Fin n, G.Adj (fc (idx.symm ⟨m.1, lt_of_lt_of_le m.2 hn⟩).1).1 (z m) ∧ z m ∉ A := by
    intro n hn; induction n with
    | zero => exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ m ih =>
      obtain ⟨z, hz_inj, hz_prop⟩ := ih (Nat.le_of_succ_le hn)
      let p := idx.symm ⟨m, hn⟩
      let used : Finset V := A ∪ Finset.univ.image z
      have hused_card : #used ≤ 1 + t + m :=
        (Finset.card_union_le _ _).trans
          (hcard_A ▸ Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)
      have hdeg_p : 1 + t * (r + 1) ≤ #(G.neighborFinset (fc p.1).1) := by
        rw [card_neighborFinset_eq_degree]; exact hdeg _
      have hsdiff_pos : 0 < #(G.neighborFinset (fc p.1).1 \ used) := by
        have := Finset.le_card_sdiff used (G.neighborFinset (fc p.1).1)
        have : 1 + t + m < 1 + t * (r + 1) := by have : m < t * r := hn; nlinarith
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff_pos
      obtain ⟨hw_adj, hw_not_used⟩ := (Finset.mem_sdiff.mp hw).imp (mem_neighborFinset G _ _).mp id
      have hw_not_A : w ∉ A := fun h ↦ hw_not_used (Finset.mem_union_left _ h)
      have hw_ne_z : ∀ j : Fin m, w ≠ z j := fun j h ↦
        hw_not_used (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem z (Finset.mem_univ j)))
      let z' : Fin (m + 1) → V := fun j ↦ if hj : j.1 < m then z ⟨j.1, hj⟩ else w
      refine ⟨z', fun j₁ j₂ h ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [z'] at h
        by_cases h1 : j₁.1 < m <;> by_cases h2 : j₂.1 < m <;> simp only [h1, h2, ↓reduceDIte] at h
        exacts [Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hz_inj h)),
          absurd h.symm (hw_ne_z ⟨j₁.1, h1⟩), absurd h (hw_ne_z ⟨j₂.1, h2⟩), Fin.ext (by omega)]
      · by_cases hj : j.1 < m
        · simp only [z', hj, ↓reduceDIte]; exact hz_prop ⟨j.1, hj⟩
        · simp only [z', hj, ↓reduceDIte]
          rw [show (⟨j.1, lt_of_lt_of_le j.2 hn⟩ : Fin (t * r)) = ⟨m, hn⟩ from
            Fin.ext (by dsimp only; omega)]
          exact ⟨hw_adj, hw_not_A⟩
  obtain ⟨z0, hz0_inj, hz0_prop⟩ := hgreedy (t * r) le_rfl
  let fm (k : Fin t) (i : Fin r) : V := z0 (idx (k, i))
  have hfm_inj : ∀ k₁ k₂ i₁ i₂, fm k₁ i₁ = fm k₂ i₂ → k₁ = k₂ ∧ i₁ = i₂ :=
    fun _ _ _ _ h ↦ Prod.mk.inj (idx.injective (hz0_inj h))
  have hfm_adj : ∀ k i, G.Adj (fc k).1 (fm k i) := fun k i ↦ by
    simpa using (hz0_prop (idx (k, i))).1
  have hfm_notA : ∀ k i, fm k i ∉ A := fun k i ↦ (hz0_prop (idx (k, i))).2
  have hclass : ∀ x : RootedPowerVertex (treeRootSet r 0 1) t,
      x = .inl ⟨.extra 0, mem_treeRootSet_extra 0⟩ ∨
      (∃ k : Fin t, x = .inr (k, ⟨.center, mem_treeRootSet_center⟩)) ∨
      (∃ (k : Fin t) (i : Fin r), x = .inr (k, ⟨.mid i, mem_treeRootSet_mid i⟩)) := by
    rintro (⟨u, hu⟩ | ⟨k, ⟨u, hu⟩⟩) <;> cases u
    all_goals first
      | exact Fin.elim0 ‹_› | exact absurd hu mem_treeRootSet_center
      | exact absurd hu (mem_treeRootSet_mid _) | exact absurd (mem_treeRootSet_extra _) hu
      | exact Or.inl (congrArg Sum.inl
          (Subtype.ext (congrArg TreeRootedVertex.extra (Subsingleton.elim _ _))))
      | exact Or.inr (Or.inl ⟨k, rfl⟩) | exact Or.inr (Or.inr ⟨k, _, rfl⟩)
  let toV : RootedPowerVertex (treeRootSet r 0 1) t → V
    | .inl ⟨.extra _, _⟩ => u₀ | .inl ⟨.leaf _ j, _⟩ => Fin.elim0 j
    | .inl ⟨.center, h⟩ => absurd h mem_treeRootSet_center
    | .inl ⟨.mid i, h⟩ => absurd h (mem_treeRootSet_mid i)
    | .inr (k, ⟨.center, _⟩) => (fc k).1 | .inr (k, ⟨.mid i, _⟩) => fm k i
    | .inr (_, ⟨.leaf _ j, _⟩) => Fin.elim0 j
    | .inr (_, ⟨.extra m, h⟩) => absurd (mem_treeRootSet_extra m) h
  have hinj : Function.Injective toV := fun x₁ x₂ h ↦ by
    have hu₀_inA : u₀ ∈ A := Finset.mem_insert_self u₀ Sc
    have hfc_inA : ∀ k, (fc k).1 ∈ A := fun k ↦ Finset.mem_insert_of_mem (fc k).2
    rcases hclass x₁ with rfl | ⟨k₁, rfl⟩ | ⟨k₁, i₁, rfl⟩ <;>
      rcases hclass x₂ with rfl | ⟨k₂, rfl⟩ | ⟨k₂, i₂, rfl⟩ <;> dsimp only [toV] at h
    exacts [rfl, absurd (h ▸ (fc k₂).2) hu₀_not_Sc, absurd (h ▸ hu₀_inA) (hfm_notA k₂ i₂),
      absurd (h.symm ▸ (fc k₁).2) hu₀_not_Sc, by rw [fc.injective (Subtype.ext h)],
      absurd (h ▸ hfc_inA k₁) (hfm_notA k₂ i₂), absurd (h.symm ▸ hu₀_inA) (hfm_notA k₁ i₁),
      absurd (h.symm ▸ hfc_inA k₂) (hfm_notA k₁ i₁),
      by obtain ⟨rfl, rfl⟩ := hfm_inj k₁ k₂ i₁ i₂ h; rfl]
  have hhom : ∀ {x₁ x₂}, (tPower r 0 1 t).Adj x₁ x₂ → G.Adj (toV x₁) (toV x₂) := by
    intro x₁ x₂ hadj
    rcases hclass x₁ with rfl | ⟨k₁, rfl⟩ | ⟨k₁, i₁, rfl⟩ <;>
      rcases hclass x₂ with rfl | ⟨k₂, rfl⟩ | ⟨k₂, i₂, rfl⟩
    exacts [False.elim (rootedPower_adj_inl_inl.mp hadj), hadj_u₀ k₂,
      False.elim (rootedPower_adj_inl_inr.mp hadj), (hadj_u₀ k₁).symm,
      False.elim (rootedPower_adj_inr_inr.mp hadj).2,
      by obtain ⟨rfl, _⟩ := rootedPower_adj_inr_inr.mp hadj; exact hfm_adj k₁ i₂,
      False.elim (rootedPower_adj_inr_inl.mp hadj),
      by obtain ⟨rfl, _⟩ := rootedPower_adj_inr_inr.mp hadj; exact (hfm_adj k₁ i₁).symm,
      False.elim (rootedPower_adj_inr_inr.mp hadj).2]
  exact ⟨⟨toV, @hhom⟩, hinj⟩

private theorem extremalNumber_tPower_s_zero_le (r t n : ℕ) :
    extremalNumber n (tPower r 0 1 t) ≤ (1 + t * (r + 1)) * n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree; by_contra hlt; push Not at hlt
  obtain ⟨S, hS_ne, hmin⟩ := exists_induce_minDegree_ge_of_card_edgeFinset_gt hlt
  have _ : Nonempty S := hS_ne.to_subtype
  obtain ⟨φ⟩ := exists_tPower_s_zero_of_min_degree (G := G.induce (S : Set (Fin n))) r t
    fun v ↦ (Nat.le_succ _).trans (hmin.trans ((G.induce (S : Set (Fin n))).minDegree_le_degree v))
  exact hfree ⟨(Copy.induce G (S : Set (Fin n))).comp φ⟩

/-! ### 3. Counting and Extension Helpers for $1 \le r$, $1 \le s$, $1 \le s'$ -/

private lemma skipBranch_val {r : ℕ} (k : Fin r) (j : Fin (r - 1)) :
    (skipBranch k j).1 = if j.1 < k.1 then j.1 else j.1 + 1 := rfl

private lemma branchLeafSetT_eq_insert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r s s' : ℕ} (φ : LabelledTCopy G r s s') (i : Fin r) :
    branchLeafSetT φ i =
      insert (φ .center) (Finset.univ.image fun j : Fin s ↦ φ (.leaf i j)) := rfl

private lemma skipBranch_last_val {r : ℕ} (hr : 1 ≤ r) (i : Fin (r - 1)) :
    (skipBranch (⟨r - 1, by omega⟩ : Fin r) i).1 = i.1 := by
  rw [skipBranch_val, ite_eq_left_iff.mpr fun h ↦ absurd i.2 h]

private lemma eq_skipBranch_last_of_ne {r : ℕ} (hr : 1 ≤ r) {j : Fin r}
    (hj : j ≠ ⟨r - 1, by omega⟩) :
    ∃ i : Fin (r - 1), skipBranch (⟨r - 1, by omega⟩ : Fin r) i = j := by
  have hj_lt : j.1 < r - 1 := by
    have := j.2; have : j.1 ≠ r - 1 := fun h ↦ hj (Fin.ext h); omega
  exact ⟨⟨j.1, hj_lt⟩, Fin.ext (skipBranch_last_val hr ⟨j.1, hj_lt⟩)⟩

private noncomputable def allTCopiesFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r s s' : ℕ) : Finset (LabelledTCopy G r s s') := by
  classical
  let _ := Fintype.ofFinite (LabelledTCopy G r s s')
  exact Finset.univ

private lemma mem_allTCopiesFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r s s' : ℕ} (φ : LabelledTCopy G r s s') :
    φ ∈ allTCopiesFinset G r s s' := by
  classical
  simp [allTCopiesFinset]

private theorem card_allTCopiesFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s s' Δ : ℕ}
    (hmax : ∀ v : V, G.degree v ≤ Δ) :
    #(allTCopiesFinset G r s s') ≤ Fintype.card V * Δ ^ (r * s + r + s') := by
  let S₁ : V → Finset ((Fin r → V) × (Fin s' → V)) := fun u ↦
    (Fintype.piFinset fun _ : Fin r ↦ G.neighborFinset u) ×ˢ
      (Fintype.piFinset fun _ : Fin s' ↦ G.neighborFinset u)
  let S₂ : (Fin r → V) × (Fin s' → V) → Finset (Fin r × Fin s → V) := fun me ↦
    Fintype.piFinset fun p : Fin r × Fin s ↦ G.neighborFinset (me.1 p.1)
  let T := ((Finset.univ : Finset V).sigma S₁).sigma fun ume ↦ S₂ ume.2
  let f : LabelledTCopy G r s s' →
      Σ (ume : Σ _ : V, (Fin r → V) × (Fin s' → V)), (Fin r × Fin s → V) := fun φ ↦
    ⟨⟨φ .center, (fun i ↦ φ (.mid i), fun m ↦ φ (.extra m))⟩, fun p ↦ φ (.leaf p.1 p.2)⟩
  have hf_mem : ∀ φ ∈ allTCopiesFinset G r s s', f φ ∈ T := fun φ _ ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          (G.mem_neighborFinset _ _).mpr (φ.toHom.map_adj (treeRootedGraph_adj_center_mid i)),
        Fintype.mem_piFinset.mpr fun m ↦
          (G.mem_neighborFinset _ _).mpr (φ.toHom.map_adj (treeRootedGraph_adj_center_extra m))⟩⟩,
      Fintype.mem_piFinset.mpr fun p ↦ (G.mem_neighborFinset _ _).mpr
        (φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf p.1 p.1 p.2).mpr rfl))⟩
  have hf_inj : Set.InjOn f (allTCopiesFinset G r s s') := fun φ₁ _ φ₂ _ h ↦ by
    rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
    rcases Sigma.mk.inj_iff.mp h1 with ⟨hc, hme⟩
    have hleaf := eq_of_heq h2
    obtain ⟨hmid, hextra⟩ := Prod.mk.inj (eq_of_heq hme)
    ext z; cases z with
    | center => exact hc
    | mid i => exact congrFun hmid i
    | leaf i j => exact congrFun hleaf (i, j)
    | extra m => exact congrFun hextra m
  have hT_le : #T ≤ Fintype.card V * Δ ^ (r * s + r + s') := by
    rw [Finset.card_sigma]
    have hS₂_le : ∀ ume ∈ (Finset.univ : Finset V).sigma S₁, #(S₂ ume.2) ≤ Δ ^ (r * s) :=
      fun ume _ ↦ by
        rw [Fintype.card_piFinset]
        exact (by gcongr with p _; exact (card_neighborFinset_eq_degree G _).trans_le (hmax _) :
          _ ≤ ∏ _ : Fin r × Fin s, Δ).trans_eq (by simp)
    calc
      (∑ ume ∈ (Finset.univ : Finset V).sigma S₁, #(S₂ ume.2))
        ≤ (∑ u : V, #(S₁ u)) * Δ ^ (r * s) :=
          (Finset.sum_le_sum hS₂_le).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul, Finset.card_sigma])
      _ ≤ (∑ _u : V, Δ ^ r * Δ ^ s') * Δ ^ (r * s) := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun u _ ↦ ?_)
        rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
        exact Nat.mul_le_mul
          ((by gcongr with _ _; exact (card_neighborFinset_eq_degree G u).trans_le (hmax u) :
            _ ≤ ∏ _ : Fin r, Δ).trans_eq (by simp))
          ((by gcongr with _ _; exact (card_neighborFinset_eq_degree G u).trans_le (hmax u) :
            _ ≤ ∏ _ : Fin s', Δ).trans_eq (by simp))
      _ = Fintype.card V * Δ ^ (r * s + r + s') := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; simp only [← pow_add]; ring_nf
  exact (Finset.card_le_card_of_injOn f hf_mem hf_inj).trans hT_le

private theorem center_mem_commonBranchLocusWithExtra
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' : ℕ} {k : Fin r} {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V}
    {φ : LabelledTCopy G r s s'}
    (hx : omitBranchLeavesT φ k = x) (hw : extraLeaves φ = w) :
    φ .center ∈ commonBranchLocusWithExtra G x w := by
  rw [mem_commonBranchLocusWithExtra_iff]
  refine ⟨fun m ↦ ⟨?_, ?_⟩, fun i ↦ φ (.mid (skipBranch k i)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw, extraLeaves_apply]; exact fun h ↦ absurd (φ.injective h) (by simp)
  · rw [← hw, extraLeaves_apply]; exact φ.toHom.map_adj (treeRootedGraph_adj_center_extra m)
  · intro i₁ i₂ h; exact skipBranch_injective k (TreeRootedVertex.mid.inj (φ.injective h))
  · intro i h; exact absurd (φ.injective h) (by simp)
  · intro p h; rw [← hx, omitBranchLeavesT_apply] at h; exact absurd (φ.injective h) (by simp)
  · intro i p h; rw [← hx, omitBranchLeavesT_apply] at h; exact absurd (φ.injective h) (by simp)
  · intro i m h; rw [← hw, extraLeaves_apply] at h; exact absurd (φ.injective h) (by simp)
  · intro i; exact φ.toHom.map_adj (treeRootedGraph_adj_center_mid _)
  · intro i j
    rw [show x (i, j) = φ (.leaf (skipBranch k i) j) by rw [← hx, omitBranchLeavesT_apply]]
    exact φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf _ _ j).mpr rfl)

private theorem card_nice_fiber_center_mid_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' M Δ : ℕ} (hr : 1 ≤ r)
    {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V} (𝒜 : Finset (LabelledTCopy G r s s'))
    (h𝒜 : ∀ φ ∈ 𝒜, IsNiceTCopy G M φ ∧
      omitBranchLeavesT φ ⟨r - 1, by omega⟩ = x ∧ extraLeaves φ = w)
    (hmax : ∀ v : V, G.degree v ≤ Δ) (u v : V) :
    #(𝒜.filter fun φ ↦ φ .center = u ∧ φ (.mid ⟨r - 1, by omega⟩) = v) ≤ Δ ^ s * M ^ (r - 1) := by
  let kLast : Fin r := ⟨r - 1, by omega⟩
  let candMid : Fin (r - 1) → Finset V := fun i ↦
    let S := insert u (Finset.univ.image fun j : Fin s ↦ x (i, j))
    if #(commonNeighbors G S) < M then commonNeighbors G S else ∅
  have hcand_le : ∀ i : Fin (r - 1), #(candMid i) ≤ M := fun i ↦ by
    dsimp only [candMid]; split_ifs with hlt; · exact hlt.le
    · simp
  let box := (Fintype.piFinset fun _ : Fin s ↦ G.neighborFinset v) ×ˢ Fintype.piFinset candMid
  let f : LabelledTCopy G r s s' → (Fin s → V) × (Fin (r - 1) → V) := fun φ ↦
    (fun j ↦ φ (.leaf kLast j), fun i ↦ φ (.mid (skipBranch kLast i)))
  let F := 𝒜.filter fun φ ↦ φ .center = u ∧ φ (.mid kLast) = v
  have hf_mem : ∀ φ ∈ F, f φ ∈ box := fun φ hφ ↦ by
    obtain ⟨hφA, rfl, rfl⟩ := Finset.mem_filter.mp hφ
    obtain ⟨hnice, hx, _⟩ := h𝒜 φ hφA
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
      (G.mem_neighborFinset _ _).mpr
        (φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf kLast kLast j).mpr rfl)),
      Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    have hlight := (isLightStar_iff G).mp ((isNiceTCopy_iff G).mp hnice (skipBranch kLast i))
    have hS_eq : insert (φ .center) (Finset.univ.image fun j : Fin s ↦ x (i, j)) =
        branchLeafSetT φ (skipBranch kLast i) := by
      rw [branchLeafSetT_eq_insert]; congr 1
      refine Finset.image_congr fun j _ ↦ ?_; rw [← hx, omitBranchLeavesT_apply]
    dsimp only [candMid]
    rw [hS_eq, ite_eq_left_iff.mpr fun h ↦ absurd hlight.2.2 h, mem_commonNeighbors_iff]
    exact fun z hz ↦ (G.mem_neighborFinset _ _).mp (hlight.1 hz)
  have hf_inj : Set.InjOn f F := fun φ₁ hφ₁ φ₂ hφ₂ h ↦ by
    obtain ⟨hφ₁A, hu₁, hv₁⟩ := Finset.mem_filter.mp hφ₁
    obtain ⟨hφ₂A, hu₂, hv₂⟩ := Finset.mem_filter.mp hφ₂
    obtain ⟨_, hx₁, hw₁⟩ := h𝒜 φ₁ hφ₁A; obtain ⟨_, hx₂, hw₂⟩ := h𝒜 φ₂ hφ₂A
    obtain ⟨hleafLast, hmidOther⟩ := Prod.mk.inj h
    ext z; cases z with
    | center => exact hu₁.trans hu₂.symm
    | mid j =>
      by_cases hj : j = kLast
      · subst hj; exact hv₁.trans hv₂.symm
      · obtain ⟨i, rfl⟩ := eq_skipBranch_last_of_ne hr hj; exact congrFun hmidOther i
    | leaf j l =>
      by_cases hj : j = kLast
      · subst hj; exact congrFun hleafLast l
      · obtain ⟨i, rfl⟩ := eq_skipBranch_last_of_ne hr hj
        exact (by rw [← hx₁, omitBranchLeavesT_apply] : _ = x (i, l)).trans
          (by rw [← hx₂, omitBranchLeavesT_apply] : _ = x (i, l)).symm
    | extra m =>
      exact (by rw [← hw₁, extraLeaves_apply] : _ = w m).trans
        (by rw [← hw₂, extraLeaves_apply] : _ = w m).symm
  calc
    #F ≤ #box := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ = (∏ _j : Fin s, #(G.neighborFinset v)) * ∏ i : Fin (r - 1), #(candMid i) := by
      rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    _ ≤ Δ ^ s * M ^ (r - 1) :=
      Nat.mul_le_mul
        ((by gcongr with _ _; exact (card_neighborFinset_eq_degree G v).trans_le (hmax v) :
          _ ≤ ∏ _ : Fin s, Δ).trans_eq (by simp))
        ((by gcongr with i _; exact hcand_le i : _ ≤ ∏ _ : Fin (r - 1), M).trans_eq (by simp))

private theorem card_nice_with_leaves_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' M Δ : ℕ} (hr : 1 ≤ r)
    {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V} (𝒜 : Finset (LabelledTCopy G r s s'))
    (h𝒜 : ∀ φ ∈ 𝒜, IsNiceTCopy G M φ ∧
      omitBranchLeavesT φ ⟨r - 1, by omega⟩ = x ∧ extraLeaves φ = w)
    (hmax : ∀ v : V, G.degree v ≤ Δ) :
    #𝒜 ≤ #(commonBranchLocusWithExtra G x w) * Δ ^ (s + 1) * M ^ (r - 1) := by
  let kLast : Fin r := ⟨r - 1, by omega⟩
  let X := commonBranchLocusWithExtra G x w
  let pairs := X.sigma fun u ↦ G.neighborFinset u
  have hsub : 𝒜 ⊆ pairs.biUnion fun p ↦
      𝒜.filter fun φ ↦ φ .center = p.1 ∧ φ (.mid kLast) = p.2 := fun φ hφ ↦ by
    obtain ⟨_, hx, hw⟩ := h𝒜 φ hφ
    exact Finset.mem_biUnion.mpr ⟨⟨φ .center, φ (.mid kLast)⟩,
      Finset.mem_sigma.mpr ⟨center_mem_commonBranchLocusWithExtra hx hw,
        (G.mem_neighborFinset _ _).mpr (φ.toHom.map_adj (treeRootedGraph_adj_center_mid kLast))⟩,
      Finset.mem_filter.mpr ⟨hφ, rfl, rfl⟩⟩
  have hpairs_le : #pairs ≤ #X * Δ := by
    rw [Finset.card_sigma]
    exact (Finset.sum_le_sum fun u _ ↦
      (card_neighborFinset_eq_degree G u).trans_le (hmax u)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  calc
    #𝒜 ≤ ∑ p ∈ pairs, #(𝒜.filter fun φ ↦ φ .center = p.1 ∧ φ (.mid kLast) = p.2) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ #pairs * (Δ ^ s * M ^ (r - 1)) :=
      (Finset.sum_le_sum fun p _ ↦
        card_nice_fiber_center_mid_le hr 𝒜 h𝒜 hmax p.1 p.2).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    _ ≤ (#X * Δ) * (Δ ^ s * M ^ (r - 1)) := Nat.mul_le_mul_right _ hpairs_le
    _ = #X * Δ ^ (s + 1) * M ^ (r - 1) := by rw [pow_succ']; ring

private lemma card_injective_piFinset_ge (m : ℕ) {V : Type*} [DecidableEq V] (S : Finset V)
    {y : ℝ} (hy0 : 0 ≤ y) (hyS : y + (m : ℝ) ≤ (#S : ℝ) + 1) :
    y ^ m ≤ (#((Fintype.piFinset fun _ : Fin m ↦ S).filter Function.Injective) : ℝ) := by
  induction m with
  | zero =>
    have hne : ((Fintype.piFinset fun _ : Fin 0 ↦ S).filter Function.Injective).Nonempty :=
      ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ Fin.elim0 a,
        fun a ↦ Fin.elim0 a⟩⟩
    simp only [pow_zero]; exact_mod_cast Finset.card_pos.mpr hne
  | succ m ih =>
    let T_m := (Fintype.piFinset fun _ : Fin m ↦ S).filter Function.Injective
    let T_succ := (Fintype.piFinset fun _ : Fin (m + 1) ↦ S).filter Function.Injective
    let σ := T_m.sigma fun f ↦ S \ Finset.univ.image f
    have hbij : #σ ≤ #T_succ := by
      refine Finset.card_le_card_of_injOn (fun p ↦ Fin.snoc p.1 p.2)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      · obtain ⟨hf_mem, hx_mem⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hf_pi, hf_inj⟩ := Finset.mem_filter.mp hf_mem
        obtain ⟨hxS, hx_not⟩ := Finset.mem_sdiff.mp hx_mem
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, fun j₁ j₂ ↦ ?_⟩
        · dsimp only; refine Fin.lastCases ?_ (fun i ↦ ?_) j
          exacts [by simpa only [Fin.snoc_last] using hxS,
            by simpa only [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hf_pi i]
        · dsimp only
          refine Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂ <;>
            intro heq
          exacts [rfl,
            by simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
               exact absurd (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, heq.symm⟩) hx_not,
            by simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
               exact absurd (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, heq⟩) hx_not,
            by simp only [Fin.snoc_castSucc] at heq; exact congrArg Fin.castSucc (hf_inj heq)]
      · dsimp only at h
        have hhead : p₁.1 = p₂.1 := by
          ext i; simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc
        have hlast : p₁.2 = p₂.2 := by simpa only [Fin.snoc_last] using congrFun h (Fin.last m)
        cases p₁; cases p₂; dsimp only at hhead hlast; subst hhead hlast; rfl
    have hsdiff_ge : ∀ f ∈ T_m, y ≤ (#(S \ Finset.univ.image f) : ℝ) := fun f _ ↦ by
      have himg : #(Finset.univ.image f) ≤ m := Finset.card_image_le.trans (by simp)
      have hsdiff := Finset.le_card_sdiff (Finset.univ.image f) S
      have hS_ge_m : m ≤ #S := by
        exact_mod_cast (by push_cast at hyS; linarith : (m : ℝ) ≤ (#S : ℝ))
      have hcast : ((#S - m : ℕ) : ℝ) ≤ (#(S \ Finset.univ.image f) : ℝ) := by
        exact_mod_cast (by omega : #S - m ≤ #(S \ Finset.univ.image f))
      rw [Nat.cast_sub hS_ge_m] at hcast; push_cast at hyS; linarith
    have hih := ih (by push_cast at hyS; linarith)
    calc
      y ^ (m + 1) ≤ (#T_m : ℝ) * y := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hih hy0
      _ = ∑ _f ∈ T_m, y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#σ : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]; exact Finset.sum_le_sum hsdiff_ge
      _ ≤ (#T_succ : ℝ) := by exact_mod_cast hbij

private def assembleTCopyToFun
    {V : Type*} {r s s' : ℕ} (hr : 1 ≤ r)
    (u : V) (v : Fin (r - 1) → V) (x : Fin (r - 1) × Fin s → V) (w : Fin s' → V)
    (z : V) (y : Fin s → V) : TreeRootedVertex r s s' → V
  | .center => u
  | .mid j =>
    if hj : j = ⟨r - 1, by omega⟩ then z
    else v ⟨j.1, by have := j.2; have : j.1 ≠ r - 1 := fun h ↦ hj (Fin.ext h); omega⟩
  | .leaf j l =>
    if hj : j = ⟨r - 1, by omega⟩ then y l
    else x (⟨j.1, by have := j.2; have : j.1 ≠ r - 1 := fun h ↦ hj (Fin.ext h); omega⟩, l)
  | .extra m => w m

private def assembleTCopy
    {V : Type*} {G : SimpleGraph V} {r s s' : ℕ} (hr : 1 ≤ r)
    (u : V) (v : Fin (r - 1) → V) (x : Fin (r - 1) × Fin s → V) (w : Fin s' → V)
    (z : V) (y : Fin s → V)
    (hv_inj : Function.Injective v) (hx_inj : Function.Injective x)
    (hw_inj : Function.Injective w) (hy_inj : Function.Injective y)
    (huv : ∀ i, u ≠ v i) (hux : ∀ p, u ≠ x p) (huw : ∀ m, u ≠ w m)
    (hvx : ∀ i p, v i ≠ x p) (hvw : ∀ i m, v i ≠ w m) (hxw : ∀ p m, x p ≠ w m)
    (hzu : z ≠ u) (hzv : ∀ i, z ≠ v i) (hzx : ∀ p, z ≠ x p) (hzw : ∀ m, z ≠ w m)
    (hyu : ∀ j, y j ≠ u) (hyv : ∀ j i, y j ≠ v i) (hyx : ∀ j p, y j ≠ x p)
    (hyw : ∀ j m, y j ≠ w m) (hyz : ∀ j, y j ≠ z)
    (hadj_uv : ∀ i, G.Adj u (v i)) (hadj_uw : ∀ m, G.Adj u (w m))
    (hadj_uz : G.Adj u z) (hadj_vx : ∀ i j, G.Adj (v i) (x (i, j)))
    (hadj_zy : ∀ j, G.Adj z (y j)) :
    LabelledTCopy G r s s' where
  toHom :=
    { toFun := assembleTCopyToFun hr u v x w z y
      map_rel' := @fun a b hadj ↦ by
        cases a <;> cases b <;> try exact False.elim hadj
        · dsimp only [assembleTCopyToFun]; split_ifs; exacts [hadj_uz, hadj_uv _]
        · exact hadj_uw _
        · dsimp only [assembleTCopyToFun]; split_ifs; exacts [hadj_uz.symm, (hadj_uv _).symm]
        · change _ = _ at hadj; subst hadj; dsimp only [assembleTCopyToFun]; split_ifs
          exacts [hadj_zy _, hadj_vx _ _]
        · change _ = _ at hadj; subst hadj; dsimp only [assembleTCopyToFun]; split_ifs
          exacts [(hadj_zy _).symm, (hadj_vx _ _).symm]
        · exact (hadj_uw _).symm }
  injective' := fun a b h ↦ by
    let kLast : Fin r := ⟨r - 1, by omega⟩
    change assembleTCopyToFun hr u v x w z y a = assembleTCopyToFun hr u v x w z y b at h
    cases a <;> cases b <;> dsimp only [assembleTCopyToFun] at h
    · rfl
    · split_ifs at h; exacts [absurd h.symm hzu, absurd h (huv _)]
    · split_ifs at h; exacts [absurd h.symm (hyu _), absurd h (hux _)]
    · exact absurd h (huw _)
    · split_ifs at h; exacts [absurd h hzu, absurd h.symm (huv _)]
    · rename_i ja jb
      by_cases ha : ja = kLast <;> by_cases hb : jb = kLast <;>
        simp only [kLast, ha, hb, ↓reduceDIte] at h
      exacts [congrArg TreeRootedVertex.mid (ha.trans hb.symm), absurd h (hzv _),
        absurd h.symm (hzv _),
        congrArg TreeRootedVertex.mid (Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) (hv_inj h)))]
    · rename_i ja jb lb
      by_cases ha : ja = kLast <;> by_cases hb : jb = kLast <;>
        simp only [kLast, ha, hb, ↓reduceDIte] at h
      exacts [absurd h.symm (hyz _), absurd h (hzx _), absurd h.symm (hyv _ _),
        absurd h (hvx _ _)]
    · split_ifs at h; exacts [absurd h (hzw _), absurd h (hvw _ _)]
    · split_ifs at h; exacts [absurd h (hyu _), absurd h.symm (hux _)]
    · rename_i ja la jb
      by_cases ha : ja = kLast <;> by_cases hb : jb = kLast <;>
        simp only [kLast, ha, hb, ↓reduceDIte] at h
      exacts [absurd h (hyz _), absurd h (hyv _ _), absurd h.symm (hzx _),
        absurd h.symm (hvx _ _)]
    · rename_i ja la jb lb
      by_cases ha : ja = kLast <;> by_cases hb : jb = kLast <;>
        simp only [kLast, ha, hb, ↓reduceDIte] at h
      · subst ha hb; exact congrArg (TreeRootedVertex.leaf kLast) (hy_inj h)
      · exact absurd h (hyx _ _)
      · exact absurd h.symm (hyx _ _)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (hx_inj h)
        have hj : ja = jb := Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) h1)
        subst hj h2; rfl
    · split_ifs at h; exacts [absurd h (hyw _ _), absurd h (hxw _ _)]
    · exact absurd h.symm (huw _)
    · split_ifs at h; exacts [absurd h.symm (hzw _), absurd h.symm (hvw _ _)]
    · split_ifs at h; exacts [absurd h.symm (hyw _ _), absurd h.symm (hxw _ _)]
    · exact congrArg TreeRootedVertex.extra (hw_inj h)

private theorem card_allTCopiesWith_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' : ℕ} (hr : 1 ≤ r)
    {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V}
    (hx_inj : Function.Injective x) (hw_inj : Function.Injective w)
    (hxw_ne : ∀ p m, x p ≠ w m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_large : 2 * ((1 + r + r * s + s' + s + 1 : ℕ) : ℝ) ≤ δ)
    (hmin : ∀ v : V, δ ≤ (G.degree v : ℝ)) :
    let kLast : Fin r := ⟨r - 1, by omega⟩
    (#(commonBranchLocusWithExtra G x w) : ℝ) * (δ / 2) ^ (s + 1) ≤
      (#((allTCopiesFinset G r s s').filter fun φ ↦
        omitBranchLeavesT φ kLast = x ∧ extraLeaves φ = w) : ℝ) := by
  let _ := hδ0; intro kLast
  let X := commonBranchLocusWithExtra G x w
  let vChoice : ∀ u ∈ X, Fin (r - 1) → V := fun u hu ↦
    ((mem_commonBranchLocusWithExtra_iff G).mp hu).2.choose
  have hv_spec : ∀ (u : V) (hu : u ∈ X),
      Function.Injective (vChoice u hu) ∧
      (∀ i, u ≠ vChoice u hu i) ∧ (∀ p, u ≠ x p) ∧
      (∀ i p, vChoice u hu i ≠ x p) ∧ (∀ i m, vChoice u hu i ≠ w m) ∧
      (∀ i, G.Adj u (vChoice u hu i)) ∧ (∀ i j, G.Adj (vChoice u hu i) (x (i, j))) :=
    fun u hu ↦ ((mem_commonBranchLocusWithExtra_iff G).mp hu).2.choose_spec
  let usedBase : ∀ u ∈ X, Finset V := fun u hu ↦
    insert u ((Finset.univ.image (vChoice u hu)) ∪ (Finset.univ.image x) ∪ (Finset.univ.image w))
  have husedBase_le : ∀ (u : V) (hu : u ∈ X), #(usedBase u hu) ≤ 1 + r + r * s + s' := by
    intro u hu; dsimp only [usedBase]
    have h1 := Finset.card_insert_le u
      ((Finset.univ.image (vChoice u hu)) ∪ (Finset.univ.image x) ∪ (Finset.univ.image w))
    have h2 := Finset.card_union_le
      ((Finset.univ.image (vChoice u hu)) ∪ (Finset.univ.image x)) (Finset.univ.image w)
    have h3 := Finset.card_union_le (Finset.univ.image (vChoice u hu)) (Finset.univ.image x)
    have hv_c : #(Finset.univ.image (vChoice u hu)) ≤ r - 1 := Finset.card_image_le.trans (by simp)
    have hx_c : #(Finset.univ.image x) ≤ (r - 1) * s := Finset.card_image_le.trans (by simp)
    have hw_c : #(Finset.univ.image w) ≤ s' := Finset.card_image_le.trans (by simp)
    have hrs : (r - 1) * s ≤ r * s := Nat.mul_le_mul_right s (Nat.sub_le r 1)
    omega
  let zSet (u : V) (hu : u ∈ X) : Finset V := G.neighborFinset u \ usedBase u hu
  let ySet (u : V) (hu : u ∈ X) (z : V) : Finset (Fin s → V) :=
    (Fintype.piFinset fun _ : Fin s ↦ G.neighborFinset z \ insert z (usedBase u hu)).filter
      Function.Injective
  let dom := (X.attach.sigma fun u ↦ zSet u.1 u.2).sigma fun uz ↦ ySet uz.1.1 uz.1.2 uz.2
  let target := (allTCopiesFinset G r s s').filter fun φ ↦
    omitBranchLeavesT φ kLast = x ∧ extraLeaves φ = w
  have hu_in (u : V) (hu : u ∈ X) : u ∈ usedBase u hu := Finset.mem_insert_self _ _
  have hv_in (u : V) (hu : u ∈ X) (i) : vChoice u hu i ∈ usedBase u hu :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hx_in (u : V) (hu : u ∈ X) (p') : x p' ∈ usedBase u hu :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p'))))
  have hw_in (u : V) (hu : u ∈ X) (m) : w m ∈ usedBase u hu :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
  let mkFromDom : {p // p ∈ dom} → LabelledTCopy G r s s' := fun q ↦
    let u := q.1.1.1.1; let hu := q.1.1.1.2; let z := q.1.1.2; let y := q.1.2
    have hz_mem : z ∈ zSet u hu := (Finset.mem_sigma.mp (Finset.mem_sigma.mp q.2).1).2
    have hy_mem : y ∈ ySet u hu z := (Finset.mem_sigma.mp q.2).2
    have hz_not : z ∉ usedBase u hu := (Finset.mem_sdiff.mp hz_mem).2
    have hy_not (j) : y j ∉ insert z (usedBase u hu) :=
      (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy_mem).1 j)).2
    have hu_w := ((mem_commonBranchLocusWithExtra_iff G).mp hu).1
    have hv := hv_spec u hu
    assembleTCopy hr u (vChoice u hu) x w z y hv.1 hx_inj hw_inj (Finset.mem_filter.mp hy_mem).2
      hv.2.1 hv.2.2.1 (fun m ↦ (hu_w m).1) hv.2.2.2.1 hv.2.2.2.2.1 hxw_ne
      (fun h ↦ hz_not (by rw [h]; exact hu_in u hu))
      (fun i h ↦ hz_not (by rw [h]; exact hv_in u hu i))
      (fun p' h ↦ hz_not (by rw [h]; exact hx_in u hu p'))
      (fun m h ↦ hz_not (by rw [h]; exact hw_in u hu m))
      (fun j h ↦ hy_not j (Finset.mem_insert_of_mem (by rw [h]; exact hu_in u hu)))
      (fun j i h ↦ hy_not j (Finset.mem_insert_of_mem (by rw [h]; exact hv_in u hu i)))
      (fun j p' h ↦ hy_not j (Finset.mem_insert_of_mem (by rw [h]; exact hx_in u hu p')))
      (fun j m h ↦ hy_not j (Finset.mem_insert_of_mem (by rw [h]; exact hw_in u hu m)))
      (fun j h ↦ hy_not j (Finset.mem_insert.mpr (Or.inl h)))
      hv.2.2.2.2.2.1 (fun m ↦ (hu_w m).2)
      ((G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz_mem).1)
      hv.2.2.2.2.2.2 fun j ↦ (G.mem_neighborFinset z (y j)).mp
        (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy_mem).1 j)).1
  have hdom_le : #dom ≤ #target := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn mkFromDom (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_)
    · refine Finset.mem_filter.mpr
        ⟨mem_allTCopiesFinset _, ?_, by ext m; rw [extraLeaves_apply]; rfl⟩
      ext ⟨i, j⟩; rw [omitBranchLeavesT_apply]
      have hne : skipBranch kLast i ≠ kLast := skipBranch_ne kLast i
      change assembleTCopyToFun hr q.1.1.1.1 (vChoice q.1.1.1.1 q.1.1.1.2) x w q.1.1.2 q.1.2
        (.leaf (skipBranch kLast i) j) = x (i, j)
      dsimp only [assembleTCopyToFun]; simp only [kLast, hne, ↓reduceDIte]
      exact congrArg x (Prod.ext (Fin.ext (skipBranch_last_val hr i)) rfl)
    · rcases q₁ with ⟨⟨⟨⟨u₁, hu₁⟩, z₁⟩, y₁⟩, hp₁⟩
      rcases q₂ with ⟨⟨⟨⟨u₂, hu₂⟩, z₂⟩, y₂⟩, hp₂⟩
      have hpt (vtx) := congrArg (fun φ : LabelledTCopy G r s s' ↦ φ vtx) h
      have hu_eq : u₁ = u₂ := hpt .center
      have hz_eq : z₁ = z₂ := by
        have hm := hpt (.mid kLast)
        change assembleTCopyToFun hr u₁ (vChoice u₁ hu₁) x w z₁ y₁ (.mid kLast) =
          assembleTCopyToFun hr u₂ (vChoice u₂ hu₂) x w z₂ y₂ (.mid kLast) at hm
        simpa [assembleTCopyToFun, kLast] using hm
      have hy_eq : y₁ = y₂ := by
        ext j; have hl := hpt (.leaf kLast j)
        change assembleTCopyToFun hr u₁ (vChoice u₁ hu₁) x w z₁ y₁ (.leaf kLast j) =
          assembleTCopyToFun hr u₂ (vChoice u₂ hu₂) x w z₂ y₂ (.leaf kLast j) at hl
        simpa [assembleTCopyToFun, kLast] using hl
      subst hu_eq hz_eq hy_eq; rfl
  have hy_lower : ∀ (u : V) (hu : u ∈ X) (z : V), (δ / 2) ^ s ≤ (#(ySet u hu z) : ℝ) := by
    intro u hu z
    let S_z := G.neighborFinset z \ insert z (usedBase u hu)
    refine card_injective_piFinset_ge s S_z (by positivity) ?_
    have := Finset.card_insert_le z (usedBase u hu); have := husedBase_le u hu
    have hsdiff := Finset.le_card_sdiff (insert z (usedBase u hu)) (G.neighborFinset z)
    rw [card_neighborFinset_eq_degree] at hsdiff
    have hdeg_ge : 1 + r + r * s + s' + 1 ≤ G.degree z := by
      exact_mod_cast (by push_cast at hδ_large ⊢; linarith [hmin z] :
        ((1 + r + r * s + s' + 1 : ℕ) : ℝ) ≤ (G.degree z : ℝ))
    have hcast : ((G.degree z - (1 + r + r * s + s' + 1) : ℕ) : ℝ) ≤ (#S_z : ℝ) := by
      dsimp only [S_z]; exact_mod_cast (by omega : G.degree z - (1 + r + r * s + s' + 1) ≤ _)
    rw [Nat.cast_sub hdeg_ge] at hcast; push_cast at hδ_large hcast; linarith [hmin z]
  have hz_lower : ∀ (u : V) (hu : u ∈ X), δ / 2 ≤ (#(zSet u hu) : ℝ) := fun u hu ↦ by
    have hsdiff := Finset.le_card_sdiff (usedBase u hu) (G.neighborFinset u)
    rw [card_neighborFinset_eq_degree] at hsdiff; have := husedBase_le u hu
    have hdeg_ge : 1 + r + r * s + s' ≤ G.degree u := by
      exact_mod_cast (by push_cast at hδ_large ⊢; linarith [hmin u] :
        ((1 + r + r * s + s' : ℕ) : ℝ) ≤ (G.degree u : ℝ))
    have hcast : ((G.degree u - (1 + r + r * s + s') : ℕ) : ℝ) ≤ (#(zSet u hu) : ℝ) := by
      dsimp only [zSet]; exact_mod_cast (by omega : G.degree u - (1 + r + r * s + s') ≤ _)
    rw [Nat.cast_sub hdeg_ge] at hcast; push_cast at hδ_large hcast; linarith [hmin u]
  calc
    (#X : ℝ) * (δ / 2) ^ (s + 1) = ∑ _u ∈ X.attach, ((δ / 2) * (δ / 2) ^ s) := by
      rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, pow_succ']
    _ ≤ ∑ u ∈ X.attach, (#(zSet u.1 u.2) : ℝ) * (δ / 2) ^ s :=
      Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hz_lower u.1 u.2) (by positivity)
    _ = ∑ u ∈ X.attach, ∑ _z ∈ zSet u.1 u.2, (δ / 2) ^ s :=
      Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ X.attach, ∑ z ∈ zSet u.1 u.2, (#(ySet u.1 u.2 z) : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun z _ ↦ hy_lower u.1 u.2 z
    _ = (#dom : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_sigma]
    _ ≤ (#target : ℝ) := by exact_mod_cast hdom_le

private lemma commonBranchLocusWithExtra_adj_notMem_of_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' : ℕ} (hs' : 1 ≤ s') (hbip : G.IsBipartite)
    {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V} {u v : V}
    (hu : u ∈ commonBranchLocusWithExtra G x w) (hadj : G.Adj u v) :
    v ∉ commonBranchLocusWithExtra G x w := by
  intro hv
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  let m₀ : Fin s' := ⟨0, hs'⟩
  have hu_w : G.Adj u (w m₀) := (((mem_commonBranchLocusWithExtra_iff G).mp hu).1 m₀).2
  have hv_w : G.Adj v (w m₀) := (((mem_commonBranchLocusWithExtra_iff G).mp hv).1 m₀).2
  rcases hAB.mem_of_adj hu_w with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
  · exact Set.disjoint_left.mp hAB.disjoint
      (hAB.mem_of_mem_adj' hwB hv_w) (hAB.mem_of_mem_adj huA hadj)
  · exact Set.disjoint_left.mp hAB.disjoint
      (hAB.mem_of_mem_adj' huB hadj.symm) (hAB.mem_of_mem_adj hwA hv_w.symm)

private def fRootedPowerToT {r s s' t : ℕ} :
    RootedPowerVertex (fRootSet r s) t → RootedPowerVertex (treeRootSet r s s') t
  | .inl ⟨.leaf i j, _⟩ => .inl ⟨.leaf i j, mem_treeRootSet_leaf i j⟩
  | .inl ⟨.center, h⟩ => absurd h mem_treeRootSet_center
  | .inl ⟨.mid i, h⟩ => absurd h (mem_treeRootSet_mid i)
  | .inl ⟨.extra m, _⟩ => Fin.elim0 m
  | .inr (k, ⟨.center, _⟩) => .inr (k, ⟨.center, mem_treeRootSet_center⟩)
  | .inr (k, ⟨.mid i, _⟩) => .inr (k, ⟨.mid i, mem_treeRootSet_mid i⟩)
  | .inr (_, ⟨.leaf i j, h⟩) => absurd (mem_treeRootSet_leaf i j) h
  | .inr (_, ⟨.extra m, _⟩) => Fin.elim0 m

private def extendFPowerCopyToTPower
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V} (hw_inj : Function.Injective w)
    (ψ : (fPower r s t).Copy
      (G.between (commonBranchLocusWithExtra G x w : Set V)
        (((Finset.univ \ commonBranchLocusWithExtra G x w) \ Finset.univ.image w : Finset V) :
          Set V)))
    (hψ_centers : ∀ k : Fin t, ψ (.inr (k, ⟨.center, mem_treeRootSet_center⟩)) ∈
      commonBranchLocusWithExtra G x w) :
    (tPower r s s' t).Copy G := by
  let X := commonBranchLocusWithExtra G x w
  let Y := (Finset.univ \ X) \ Finset.univ.image w
  have hψ_ne_w : ∀ (z : RootedPowerVertex (fRootSet r s) t) (m : Fin s'), ψ z ≠ w m := by
    intro z m h
    have hex_nbr : ∃ z' : RootedPowerVertex (fRootSet r s) t, (fPower r s t).Adj z z' := by
      rcases z with ⟨u, hu⟩ | ⟨k, ⟨u, hu⟩⟩ <;> cases u
      all_goals first
        | exact Fin.elim0 ‹_› | exact absurd hu mem_treeRootSet_center
        | exact absurd hu (mem_treeRootSet_mid _) | exact absurd (mem_treeRootSet_leaf _ _) hu
        | exact ⟨.inr (⟨0, ht⟩, ⟨.mid _, mem_treeRootSet_mid _⟩),
            rootedPower_adj_inl_inr.mpr ((treeRootedGraph_adj_leaf_mid _ _ _).mpr rfl)⟩
        | exact ⟨.inr (k, ⟨.mid ⟨0, hr⟩, mem_treeRootSet_mid _⟩),
            rootedPower_adj_inr_inr.mpr ⟨rfl, treeRootedGraph_adj_center_mid _⟩⟩
        | exact ⟨.inr (k, ⟨.center, mem_treeRootSet_center⟩),
            rootedPower_adj_inr_inr.mpr ⟨rfl, treeRootedGraph_adj_mid_center _⟩⟩
    obtain ⟨z', hadj_zz'⟩ := hex_nbr
    rcases (between_adj.mp (ψ.toHom.map_adj hadj_zz')).2 with ⟨hzX, _⟩ | ⟨hzY, _⟩
    · exact (((mem_commonBranchLocusWithExtra_iff G).mp hzX).1 m).1 h
    · exact (Finset.mem_sdiff.mp hzY).2 (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ m))
  let toV : RootedPowerVertex (treeRootSet r s s') t → V
    | .inl ⟨.leaf i j, _⟩ => ψ (.inl ⟨.leaf i j, mem_treeRootSet_leaf i j⟩)
    | .inl ⟨.extra m, _⟩ => w m
    | .inl ⟨.center, h⟩ => absurd h mem_treeRootSet_center
    | .inl ⟨.mid i, h⟩ => absurd h (mem_treeRootSet_mid i)
    | .inr (k, ⟨.center, _⟩) => ψ (.inr (k, ⟨.center, mem_treeRootSet_center⟩))
    | .inr (k, ⟨.mid i, _⟩) => ψ (.inr (k, ⟨.mid i, mem_treeRootSet_mid i⟩))
    | .inr (_, ⟨.leaf i j, h⟩) => absurd (mem_treeRootSet_leaf i j) h
    | .inr (_, ⟨.extra m, h⟩) => absurd (mem_treeRootSet_extra m) h
  have hclass : ∀ a : RootedPowerVertex (treeRootSet r s s') t,
      (∃ z : RootedPowerVertex (fRootSet r s) t, a = fRootedPowerToT z ∧ toV a = ψ z) ∨
      (∃ m : Fin s', a = .inl ⟨.extra m, mem_treeRootSet_extra m⟩ ∧ toV a = w m) := by
    rintro (⟨u, hu⟩ | ⟨k, ⟨u, hu⟩⟩) <;> cases u
    all_goals first
      | exact absurd hu mem_treeRootSet_center | exact absurd hu (mem_treeRootSet_mid _)
      | exact absurd (mem_treeRootSet_leaf _ _) hu | exact absurd (mem_treeRootSet_extra _) hu
      | exact Or.inl ⟨.inl ⟨.leaf _ _, mem_treeRootSet_leaf _ _⟩, rfl, rfl⟩
      | exact Or.inr ⟨_, rfl, rfl⟩
      | exact Or.inl ⟨.inr (k, ⟨.center, mem_treeRootSet_center⟩), rfl, rfl⟩
      | exact Or.inl ⟨.inr (k, ⟨.mid _, mem_treeRootSet_mid _⟩), rfl, rfl⟩
  have hinj : Function.Injective toV := fun a₁ a₂ h ↦ by
    rcases hclass a₁ with ⟨z₁, rfl, h₁⟩ | ⟨m₁, rfl, h₁⟩ <;>
      rcases hclass a₂ with ⟨z₂, rfl, h₂⟩ | ⟨m₂, rfl, h₂⟩ <;> rw [h₁, h₂] at h
    exacts [by rw [ψ.injective h], absurd h (hψ_ne_w z₁ m₂),
      absurd h.symm (hψ_ne_w z₂ m₁), by rw [hw_inj h]]
  have hadj_f : ∀ (z₁ z₂ : RootedPowerVertex (fRootSet r s) t),
      (tPower r s s' t).Adj (fRootedPowerToT z₁) (fRootedPowerToT z₂) →
      (fPower r s t).Adj z₁ z₂ := by
    rintro (⟨u₁, hu₁⟩ | ⟨k₁, ⟨u₁, hu₁⟩⟩) (⟨u₂, hu₂⟩ | ⟨k₂, ⟨u₂, hu₂⟩⟩) hadj <;>
      cases u₁ <;> cases u₂
    all_goals first
      | exact Fin.elim0 ‹_›
      | exact absurd hu₁ mem_treeRootSet_center | exact absurd hu₁ (mem_treeRootSet_mid _)
      | exact absurd (mem_treeRootSet_leaf _ _) hu₁
      | exact absurd hu₂ mem_treeRootSet_center | exact absurd hu₂ (mem_treeRootSet_mid _)
      | exact absurd (mem_treeRootSet_leaf _ _) hu₂
      | exact hadj
  have hadj_extra : ∀ (z : RootedPowerVertex (fRootSet r s) t) (m : Fin s'),
      (tPower r s s' t).Adj (fRootedPowerToT z) (.inl ⟨.extra m, mem_treeRootSet_extra m⟩) →
      G.Adj (ψ z) (w m) := by
    rintro (⟨u, hu⟩ | ⟨k, ⟨u, hu⟩⟩) m hadj <;> cases u
    all_goals first
      | exact Fin.elim0 ‹_› | exact absurd hu mem_treeRootSet_center
      | exact absurd hu (mem_treeRootSet_mid _) | exact absurd (mem_treeRootSet_leaf _ _) hu
      | exact False.elim (rootedPower_adj_inl_inl.mp hadj)
      | exact False.elim (rootedPower_adj_inr_inl.mp hadj)
      | exact (((mem_commonBranchLocusWithExtra_iff G).mp (hψ_centers k)).1 m).2
  have hhom : ∀ {a₁ a₂}, (tPower r s s' t).Adj a₁ a₂ → G.Adj (toV a₁) (toV a₂) := by
    intro a₁ a₂ hadj
    rcases hclass a₁ with ⟨z₁, rfl, h₁⟩ | ⟨m₁, rfl, h₁⟩ <;>
      rcases hclass a₂ with ⟨z₂, rfl, h₂⟩ | ⟨m₂, rfl, h₂⟩
    exacts [by rw [h₁, h₂]; exact (ψ.toHom.map_adj (hadj_f z₁ z₂ hadj)).1,
      by rw [h₁, h₂]; exact hadj_extra z₁ m₂ hadj,
      by rw [h₁, h₂]; exact (hadj_extra z₂ m₁ hadj.symm).symm,
      False.elim (rootedPower_adj_inl_inl.mp hadj)]
  exact ⟨⟨toV, @hhom⟩, hinj⟩

/-! ### 4. Almost-Regular Bipartite Embedding and Proof of Theorem 3.1 -/

private lemma exists_good_fiber_two_bounds
    {α Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (R A : Finset α) (f : α → Ω) {B U : ℝ} (hB : 0 < B) (hU : 0 < U)
    (hR : B ≤ (#R : ℝ)) (hA : (#A : ℝ) ≤ U) :
    ∃ ω : Ω,
      (1 / 2 : ℝ) * B / (Fintype.card Ω : ℝ) ≤ (#(R.filter fun a ↦ f a = ω) : ℝ) ∧
        (B / (2 * U)) * (#(A.filter fun a ↦ f a = ω) : ℝ) ≤
          (#(R.filter fun a ↦ f a = ω) : ℝ) := by
  let R_fib (ω : Ω) : Finset α := R.filter fun a ↦ f a = ω
  let A_fib (ω : Ω) : Finset α := A.filter fun a ↦ f a = ω
  let θ : ℝ := (1 / 2 : ℝ) * B / (Fintype.card Ω : ℝ)
  have hθ_pos : 0 < θ := by positivity
  let Good : Finset Ω := Finset.univ.filter fun ω ↦ θ ≤ (#(R_fib ω) : ℝ)
  let Bad : Finset Ω := Finset.univ.filter fun ω ↦ ¬ θ ≤ (#(R_fib ω) : ℝ)
  have hsum_R_all : ∑ ω : Ω, (#(R_fib ω) : ℝ) = (#R : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)]
  have hsum_Good : (1 / 2 : ℝ) * B ≤ ∑ ω ∈ Good, (#(R_fib ω) : ℝ) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω ↦ θ ≤ (#(R_fib ω) : ℝ)) (fun ω ↦ (#(R_fib ω) : ℝ))).trans hsum_R_all
    have hBad_le : ∑ ω ∈ Bad, (#(R_fib ω) : ℝ) ≤ (1 / 2 : ℝ) * B :=
      (Finset.sum_le_sum fun ω hω ↦ le_of_not_ge (Finset.mem_filter.mp hω).2).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] : (∑ _ω ∈ Bad, θ) = (#Bad : ℝ) * θ).trans_le
          ((mul_le_mul_of_nonneg_right
            (show (#Bad : ℝ) ≤ (Fintype.card Ω : ℝ) by exact_mod_cast Finset.card_le_univ Bad)
            hθ_pos.le).trans_eq (by dsimp only [θ]; rw [mul_div_cancel₀ _ (by positivity)])))
    linarith
  have hGood_ne : Good.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hsum_Good
    linarith
  have hsum_A_Good :
      ∑ ω ∈ Good, (B / (2 * U)) * (#(A_fib ω) : ℝ) ≤ ∑ ω ∈ Good, (#(R_fib ω) : ℝ) := by
    have hsum_A_all : ∑ ω : Ω, (#(A_fib ω) : ℝ) = (#A : ℝ) := by
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)]
    have hGood_le_U : ∑ ω ∈ Good, (#(A_fib ω) : ℝ) ≤ U :=
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans_eq hsum_A_all).trans hA
    exact (Finset.mul_sum _ _ _).symm.trans_le
      ((mul_le_mul_of_nonneg_left hGood_le_U (by positivity)).trans
        ((by field_simp : (B / (2 * U)) * U = (1 / 2 : ℝ) * B).trans_le hsum_Good))
  obtain ⟨ω, hω_Good, hω_rel⟩ := Finset.exists_le_of_sum_le hGood_ne hsum_A_Good
  exact ⟨ω, (Finset.mem_filter.mp hω_Good).2, hω_rel⟩

private lemma card_filter_large_fibers_ge
    {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (𝒜 : Finset α) (f : α → β) {L : ℝ} (hL : 0 < L) (h𝒜 : L ≤ (#𝒜 : ℝ)) :
    L / 2 ≤ (#(𝒜.filter fun a ↦
      (L / 2) / (Fintype.card β : ℝ) ≤ (#(𝒜.filter fun a' ↦ f a' = f a) : ℝ)) : ℝ) := by
  let q₀ : ℝ := (L / 2) / (Fintype.card β : ℝ)
  have hq₀_pos : 0 < q₀ := by positivity
  let W_fib (y : β) : Finset α := 𝒜.filter fun a ↦ f a = y
  let GoodW : Finset β := Finset.univ.filter fun y ↦ q₀ ≤ (#(W_fib y) : ℝ)
  let BadW : Finset β := Finset.univ.filter fun y ↦ ¬ q₀ ≤ (#(W_fib y) : ℝ)
  let 𝒜_good := 𝒜.filter fun a ↦ f a ∈ GoodW
  let 𝒜_bad := 𝒜.filter fun a ↦ f a ∈ BadW
  have hpart : #𝒜_good + #𝒜_bad = #𝒜 := by
    rw [show 𝒜_bad = 𝒜.filter fun a ↦ f a ∉ GoodW by ext a; simp [𝒜_bad, GoodW, BadW]]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not 𝒜 (fun a ↦ f a ∈ GoodW) (fun _ ↦ (1 : ℕ))
  have hbad_eq : #𝒜_bad = ∑ y ∈ BadW, #(W_fib y) := by
    rw [Finset.card_eq_sum_card_fiberwise (s := 𝒜_bad) (t := BadW) (f := f)
      (fun _ ha ↦ (Finset.mem_filter.mp ha).2)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_; rw [Finset.filter_filter]; congr 1; ext a
    simp only [Finset.mem_filter, W_fib]
    exact ⟨fun ⟨ha, _, hfa⟩ ↦ ⟨ha, hfa⟩, fun ⟨ha, hfa⟩ ↦ ⟨ha, hfa ▸ hy, hfa⟩⟩
  have hbad_le : (#𝒜_bad : ℝ) ≤ L / 2 := by
    rw [hbad_eq, Nat.cast_sum]
    exact (Finset.sum_le_sum fun y hy ↦ le_of_not_ge (Finset.mem_filter.mp hy).2).trans
      ((by rw [Finset.sum_const, nsmul_eq_mul] : (∑ _y ∈ BadW, q₀) = (#BadW : ℝ) * q₀).trans_le
        ((mul_le_mul_of_nonneg_right
          (show (#BadW : ℝ) ≤ (Fintype.card β : ℝ) by exact_mod_cast Finset.card_le_univ BadW)
          hq₀_pos.le).trans_eq (by dsimp only [q₀]; rw [mul_div_cancel₀ _ (by positivity)])))
  have hgood_eq : 𝒜_good = 𝒜.filter fun a ↦ q₀ ≤ (#(𝒜.filter fun a' ↦ f a' = f a) : ℝ) := by
    ext a; simp [𝒜_good, GoodW, W_fib]
  rw [← hgood_eq]; linarith [show (#𝒜_good : ℝ) + (#𝒜_bad : ℝ) = (#𝒜 : ℝ) by exact_mod_cast hpart]

private theorem exists_heavy_edges_between_locus
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {r s s' M : ℕ} (hr1 : 1 ≤ r) (hs' : 1 ≤ s') (hM : 1 ≤ M)
    {K δ c c₁ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hc : 0 < c) (hc₁ : 0 < c₁)
    (hmax : ∀ v : V, (G.degree v : ℝ) ≤ K * δ)
    {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V}
    (𝒜 : Finset (LabelledTCopy G r s s')) (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_rich : ∀ φ ∈ 𝒜, IsRichCopyWithExtra G M c ⟨r - 1, by omega⟩ φ ∧
      omitBranchLeavesT φ ⟨r - 1, by omega⟩ = x ∧ extraLeaves φ = w)
    (h𝒜_lower : c₁ * (#(commonBranchLocusWithExtra G x w) : ℝ) * δ ^ (s + 1) ≤ (#𝒜 : ℝ)) :
    let X := commonBranchLocusWithExtra G x w
    let Y := (Finset.univ \ X) \ Finset.univ.image w
    let G' := G.between (X : Set V) (Y : Set V)
    let q := (c * c₁ / 2) * (#X : ℝ) * δ ^ (s + 1) / (Fintype.card V : ℝ) ^ s
    let p := (c₁ / (2 * K ^ s * (M : ℝ) ^ (r - 1))) * δ
    X.Nonempty ∧ G'.IsBipartiteWith (X : Set V) (Y : Set V) ∧
      (#X : ℝ) * p ≤
        (#((X ×ˢ (Y.filter fun y ↦ q ≤ (G'.degree y : ℝ))).filter fun e ↦ G'.Adj e.1 e.2) : ℝ) := by
  intro X Y G' q p
  let kLast : Fin r := ⟨r - 1, by omega⟩
  have hG'_bip : G'.IsBipartiteWith (X : Set V) (Y : Set V) := G.between_isBipartiteWith
    (Finset.disjoint_coe.mpr (Disjoint.mono_right sdiff_subset disjoint_sdiff_self_right))
  obtain ⟨φ₀, hφ₀⟩ := h𝒜_ne
  have hX_ne : X.Nonempty :=
    ⟨φ₀ .center, center_mem_commonBranchLocusWithExtra (h𝒜_rich φ₀ hφ₀).2.1 (h𝒜_rich φ₀ hφ₀).2.2⟩
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
  let L : ℝ := c₁ * (#X : ℝ) * δ ^ (s + 1)
  let lastLeaves : LabelledTCopy G r s s' → (Fin s → V) := fun φ j ↦ φ (.leaf kLast j)
  let q' : ℝ := (L / 2) / (Fintype.card (Fin s → V) : ℝ)
  have hq_eq : q = c * q' := by
    dsimp only [q, q', L]; simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; ring
  let 𝒜_good := 𝒜.filter fun φ ↦ q' ≤ (#(𝒜.filter fun φ' ↦ lastLeaves φ' = lastLeaves φ) : ℝ)
  have h𝒜_good_ge : L / 2 ≤ (#𝒜_good : ℝ) :=
    card_filter_large_fibers_ge 𝒜 lastLeaves (by positivity) h𝒜_lower
  let E_heavy := (X ×ˢ (Y.filter fun y ↦ q ≤ (G'.degree y : ℝ))).filter fun e ↦ G'.Adj e.1 e.2
  have hG'_deg_Y : ∀ v ∈ Y, G'.degree v = #(X.filter fun u ↦ G.Adj v u) := fun v hv ↦ by
    have hv_notX : v ∉ X := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
    rw [← card_neighborFinset_eq_degree]; congr 1; ext u
    simp only [mem_neighborFinset, between_adj, Finset.mem_coe, Finset.mem_filter, G']
    exact ⟨fun ⟨hadj, h⟩ ↦ h.elim (fun h1 ↦ absurd h1.1 hv_notX) (fun h2 ↦ ⟨h2.2, hadj⟩),
      fun ⟨huX, hadj⟩ ↦ ⟨hadj, Or.inr ⟨hv, huX⟩⟩⟩
  have hmap_edge : ∀ φ ∈ 𝒜_good, (φ .center, φ (.mid kLast)) ∈ E_heavy := fun φ hφ ↦ by
    obtain ⟨hφ𝒜, hφ_fib⟩ := Finset.mem_filter.mp hφ
    obtain ⟨hrich, hx, hw⟩ := h𝒜_rich φ hφ𝒜
    have hcu_X : φ .center ∈ X := center_mem_commonBranchLocusWithExtra hx hw
    have hadj_cm : G.Adj (φ .center) (φ (.mid kLast)) :=
      φ.toHom.map_adj (treeRootedGraph_adj_center_mid kLast)
    have hmv_notX : φ (.mid kLast) ∉ X :=
      commonBranchLocusWithExtra_adj_notMem_of_isBipartite hs' hbip hcu_X hadj_cm
    have hmv_notW : φ (.mid kLast) ∉ Finset.univ.image w := fun hm ↦ by
      obtain ⟨m, _, hwm⟩ := Finset.mem_image.mp hm
      rw [← hw, extraLeaves_apply] at hwm; exact absurd (φ.injective hwm) (by simp)
    have hmv_Y : φ (.mid kLast) ∈ Y :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmv_notX⟩, hmv_notW⟩
    have hsub_same : (𝒜.filter fun ψ ↦ lastLeaves ψ = lastLeaves φ) ⊆
        niceTCopiesWithSameLeaves G M φ := fun ψ hψ ↦ by
      obtain ⟨hψ𝒜, hψ_last⟩ := Finset.mem_filter.mp hψ
      obtain ⟨hψ_rich, hψx, hψw⟩ := h𝒜_rich ψ hψ𝒜
      refine (mem_niceTCopiesWithSameLeaves_iff G).mpr
        ⟨((isRichCopyWithExtra_iff G).mp hψ_rich).1, fun i j ↦ ?_, fun m ↦ ?_⟩
      · by_cases hi : i = kLast
        · subst hi; exact congrFun hψ_last j
        · obtain ⟨i', rfl⟩ := eq_skipBranch_last_of_ne hr1 hi
          exact (by rw [← hψx, omitBranchLeavesT_apply] : _ = x (i', j)).trans
            (by rw [← hx, omitBranchLeavesT_apply] : _ = x (i', j)).symm
      · exact (by rw [← hψw, extraLeaves_apply] : _ = w m).trans
          (by rw [← hw, extraLeaves_apply] : _ = w m).symm
    have hq'_same : q' ≤ (#(niceTCopiesWithSameLeaves G M φ) : ℝ) :=
      hφ_fib.trans (by exact_mod_cast Finset.card_le_card hsub_same)
    have hdeg_ge : q ≤ (G'.degree (φ (.mid kLast)) : ℝ) := by
      rw [hG'_deg_Y _ hmv_Y, hq_eq]
      refine (mul_le_mul_of_nonneg_left hq'_same hc.le).trans ?_
      have hrich' := ((isRichCopyWithExtra_iff G).mp hrich).2
      rwa [hx, hw] at hrich'
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hcu_X, Finset.mem_filter.mpr ⟨hmv_Y, hdeg_ge⟩⟩, ⟨hadj_cm, Or.inl ⟨hcu_X, hmv_Y⟩⟩⟩
  let Δ : ℕ := ⌊K * δ⌋₊
  have hmax_Δ : ∀ v : V, G.degree v ≤ Δ := fun v ↦ Nat.le_floor (hmax v)
  have hΔ_le : (Δ : ℝ) ≤ K * δ := Nat.floor_le (by positivity)
  have h𝒜_nice : ∀ φ ∈ 𝒜, IsNiceTCopy G M φ ∧
      omitBranchLeavesT φ kLast = x ∧ extraLeaves φ = w := fun φ hφ ↦
    ⟨((isRichCopyWithExtra_iff G).mp (h𝒜_rich φ hφ).1).1, (h𝒜_rich φ hφ).2⟩
  have hgood_le : (#𝒜_good : ℝ) ≤ (#E_heavy : ℝ) * ((K * δ) ^ s * (M : ℝ) ^ (r - 1)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap_edge, Nat.cast_sum]
    refine (Finset.sum_le_sum fun e _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hsub : (𝒜_good.filter fun φ ↦ (φ .center, φ (.mid kLast)) = e) ⊆
        𝒜.filter fun φ ↦ φ .center = e.1 ∧ φ (.mid kLast) = e.2 := fun φ hφ ↦
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).1,
          Prod.mk.inj (Finset.mem_filter.mp hφ).2⟩
    have hnat := (Finset.card_le_card hsub).trans
      (card_nice_fiber_center_mid_le hr1 𝒜 h𝒜_nice hmax_Δ e.1 e.2)
    exact (by exact_mod_cast hnat : _ ≤ (Δ : ℝ) ^ s * (M : ℝ) ^ (r - 1)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le s) (by positivity))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcomb := (div_le_iff₀ (by positivity : (0 : ℝ) < (K * δ) ^ s * (M : ℝ) ^ (r - 1))).mpr
    (h𝒜_good_ge.trans hgood_le)
  rw [show (L / 2) / ((K * δ) ^ s * (M : ℝ) ^ (r - 1)) = (#X : ℝ) * p by
    dsimp only [L, p]; rw [mul_pow, pow_succ]; field_simp] at hcomb
  exact ⟨hX_ne, hG'_bip, hcomb⟩

private lemma rpow_exp_tPower_ge_aux {r s s' : ℕ} (hr1 : 1 ≤ r) (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (hr : s + 1 ≤ r + s') :
    ((s ^ 2 : ℕ) : ℝ) ≤
      ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) *
        ((s ^ 2 + s + 1 : ℕ) : ℝ) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs'R : (1 : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'
  have hsrR : (s : ℝ) + 1 ≤ (r : ℝ) + (s' : ℝ) := by exact_mod_cast hr
  have heR_pos : (0 : ℝ) < (r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ) := by positivity
  rw [sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, add_comm,
    ← le_sub_iff_add_le, div_le_iff₀ heR_pos]
  have hdiff : (((s ^ 2 + s + 1 : ℕ) : ℝ) - ((s ^ 2 : ℕ) : ℝ)) *
        ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ)) -
      ((r : ℝ) + 1) * ((s ^ 2 + s + 1 : ℕ) : ℝ) =
      (s : ℝ) * ((r : ℝ) + (s' : ℝ) - ((s : ℝ) + 1)) + ((s' : ℝ) - 1) := by
    push_cast; ring
  nlinarith

private theorem exists_tPower_of_almostRegular_bipartite_of_rich.{u}
    {r s s' t : ℕ} (hr1 : 1 ≤ r) (hs : 1 ≤ s) (hs' : 1 ≤ s') (hr : s + 1 ≤ r + s') (ht : 1 ≤ t)
    {K : ℝ} (hK : 0 < K) {c C_rich : ℝ} (hc : 0 < c) (hC_rich : 0 < C_rich)
    (hmany :
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (tPower r s s' t).Free G → G.IsBipartite → ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) → (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          C_rich * (Fintype.card V : ℝ) ^
              ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤ δ →
          ∃ ℛ : Finset (LabelledTCopy G r s s'),
            (∀ φ ∈ ℛ, IsRichCopyWithExtra G
              (Fintype.card (RootedPowerVertex (treeRootSet r s s') t)) c ⟨r - 1, by omega⟩ φ) ∧
            c * (Fintype.card V : ℝ) * δ ^ (r * s + r + s') ≤ (#ℛ : ℝ)) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → G.IsBipartite → ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) → (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          C * (Fintype.card V : ℝ) ^
              ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤ δ →
          tPower r s s' t ⊑ G := by
  let _ := hC_rich
  let kLast : Fin r := ⟨r - 1, by omega⟩
  let e_edges : ℕ := r * s + r + s'
  let M : ℕ := Fintype.card (RootedPowerVertex (treeRootSet r s s') t)
  have hM_pos : 1 ≤ M := @Fintype.card_pos _ _ ⟨.inl ⟨.extra ⟨0, hs'⟩, mem_treeRootSet_extra _⟩⟩
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  obtain ⟨C₀, hC₀, hDRC⟩ := exists_fPower_of_bipartite_heavy_degree hr1 hs ht
  let c₁ : ℝ := c / (2 ^ (s + 2) * K ^ e_edges)
  have hc₁_pos : 0 < c₁ := by positivity
  let α_q : ℝ := (c * c₁ / 2) * (c / (2 * K ^ (s + 1) * (M : ℝ) ^ (r - 1)))
  let α_pq : ℝ := (c₁ / (2 * K ^ s * (M : ℝ) ^ (r - 1))) * (c * c₁ / 2) ^ s
  have hα_q_pos : 0 < α_q := by positivity
  have hα_pq_pos : 0 < α_pq := by positivity
  let D_deg : ℝ := 2 * ((1 + r + r * s + s' + s + 1 : ℕ) : ℝ)
  let C : ℝ := max (max (max 1 C_rich) D_deg) (max (C₀ / α_q) (C₀ / α_pq))
  have hC_ge1 : 1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  refine ⟨C, hC_pos, fun {V} _ _ G _ hV hbip δ hmin hmax hδ ↦ ?_⟩
  by_contra hfree
  let n : ℕ := Fintype.card V
  have hnR_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 1 ≤ n)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let eR : ℝ := (r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ)
  have heR_eq : eR = (e_edges : ℝ) := by dsimp only [eR, e_edges]; push_cast; ring
  have heR_pos : 0 < eR := by rw [heR_eq]; dsimp only [e_edges]; positivity
  let ε : ℝ := (1 : ℝ) - ((r : ℝ) + 1) / eR
  have hε_nonneg : 0 ≤ ε := by
    dsimp only [ε]; rw [sub_nonneg, div_le_one heR_pos, heR_eq]
    exact_mod_cast (show r + 1 ≤ e_edges by dsimp only [e_edges]; nlinarith)
  have hC_le_δ : C ≤ δ :=
    (mul_one C).symm.le.trans
      ((mul_le_mul_of_nonneg_left (Real.one_le_rpow hnR_one hε_nonneg) hC_pos.le).trans hδ)
  have hδ_pos : 0 < δ := lt_of_lt_of_le hC_pos hC_le_δ
  have hC_rich_le : C_rich ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  obtain ⟨ℛ, hℛ_rich, hℛ_card⟩ := hmany G hfree hbip δ hmin hmax
    ((mul_le_mul_of_nonneg_right hC_rich_le (by positivity)).trans hδ)
  let Δ : ℕ := ⌊K * δ⌋₊
  have hmax_Δ : ∀ v : V, G.degree v ≤ Δ := fun v ↦ Nat.le_floor (hmax v)
  have hΔ_le : (Δ : ℝ) ≤ K * δ := Nat.floor_le (by positivity)
  have hall_le : (#(allTCopiesFinset G r s s') : ℝ) ≤ (n : ℝ) * (K * δ) ^ e_edges :=
    (by exact_mod_cast card_allTCopiesFinset_le G hmax_Δ :
      _ ≤ (n : ℝ) * (Δ : ℝ) ^ e_edges).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le e_edges) hnR_pos.le)
  let LeafΩ := (Fin (r - 1) × Fin s → V) × (Fin s' → V)
  let leafProj : LabelledTCopy G r s s' → LeafΩ :=
    fun φ ↦ (omitBranchLeavesT φ kLast, extraLeaves φ)
  obtain ⟨⟨x, w⟩, h𝒜_many, h𝒜_rel⟩ :=
    exists_good_fiber_two_bounds ℛ (allTCopiesFinset G r s s') leafProj
      (B := c * (n : ℝ) * δ ^ e_edges) (U := (n : ℝ) * (K * δ) ^ e_edges)
      (by positivity) (by positivity) hℛ_card hall_le
  let 𝒜 := ℛ.filter fun φ ↦ leafProj φ = (x, w)
  let target := (allTCopiesFinset G r s s').filter fun φ ↦ leafProj φ = (x, w)
  have h𝒜_pos : 0 < #𝒜 := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) h𝒜_many : (0 : ℝ) < (#𝒜 : ℝ))
  obtain ⟨φ₀, hφ₀⟩ := Finset.card_pos.mp h𝒜_pos
  obtain ⟨hx₀, hw₀⟩ := Prod.mk.inj (Finset.mem_filter.mp hφ₀).2
  have hx_inj : Function.Injective x := fun p₁ p₂ hp ↦ by
    rw [← hx₀, omitBranchLeavesT_apply, omitBranchLeavesT_apply] at hp
    obtain ⟨hi, hj⟩ := TreeRootedVertex.leaf.inj (φ₀.injective hp)
    exact Prod.ext (skipBranch_injective kLast hi) hj
  have hw_inj : Function.Injective w := fun m₁ m₂ hm ↦ by
    rw [← hw₀, extraLeaves_apply, extraLeaves_apply] at hm
    exact TreeRootedVertex.extra.inj (φ₀.injective hm)
  have hxw_ne : ∀ p m, x p ≠ w m := fun p m h ↦ by
    rw [← hx₀, ← hw₀, omitBranchLeavesT_apply, extraLeaves_apply] at h
    exact absurd (φ₀.injective h) (by simp)
  let X := commonBranchLocusWithExtra G x w
  have htarget_ge : (#X : ℝ) * (δ / 2) ^ (s + 1) ≤ (#target : ℝ) := by
    have hD_le : D_deg ≤ δ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hC_le_δ
    have htarget_eq : target = (allTCopiesFinset G r s s').filter fun φ ↦
        omitBranchLeavesT φ kLast = x ∧ extraLeaves φ = w :=
      Finset.filter_congr fun _ _ ↦ (Prod.mk.injEq _ _ _ _).to_iff
    rw [htarget_eq]
    exact card_allTCopiesWith_ge hr1 hx_inj hw_inj hxw_ne hδ_pos.le hD_le hmin
  have h𝒜_lower_X : c₁ * (#X : ℝ) * δ ^ (s + 1) ≤ (#𝒜 : ℝ) := by
    have hBU_eq : (c * (n : ℝ) * δ ^ e_edges) / (2 * ((n : ℝ) * (K * δ) ^ e_edges)) =
        c / (2 * K ^ e_edges) := by rw [mul_pow]; field_simp
    exact (by dsimp only [c₁]; rw [div_pow, pow_add]; field_simp; ring :
      c₁ * (#X : ℝ) * δ ^ (s + 1) =
        (c / (2 * K ^ e_edges)) * ((#X : ℝ) * (δ / 2) ^ (s + 1))).trans_le
      ((mul_le_mul_of_nonneg_left htarget_ge (by positivity)).trans (by rwa [hBU_eq] at h𝒜_rel))
  have h𝒜_rich_prop : ∀ φ ∈ 𝒜, IsRichCopyWithExtra G M c kLast φ ∧
      omitBranchLeavesT φ kLast = x ∧ extraLeaves φ = w := fun φ hφ ↦
    ⟨hℛ_rich φ (Finset.mem_filter.mp hφ).1, Prod.mk.inj (Finset.mem_filter.mp hφ).2⟩
  have h𝒜_upper : (#𝒜 : ℝ) ≤ (#X : ℝ) * (K * δ) ^ (s + 1) * (M : ℝ) ^ (r - 1) := by
    have hnat := card_nice_with_leaves_le hr1 𝒜
      (fun φ hφ ↦ ⟨((isRichCopyWithExtra_iff G).mp (h𝒜_rich_prop φ hφ).1).1,
        (h𝒜_rich_prop φ hφ).2⟩) hmax_Δ
    exact (by exact_mod_cast hnat : _ ≤ (#X : ℝ) * (Δ : ℝ) ^ (s + 1) * (M : ℝ) ^ (r - 1)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le (s + 1))
          (Nat.cast_nonneg _)) (by positivity))
  obtain ⟨hX_ne, hG'_bip, hE_heavy⟩ :=
    exists_heavy_edges_between_locus hbip hr1 hs' hM_pos hK hδ_pos hc hc₁_pos hmax
      𝒜 ⟨φ₀, hφ₀⟩ h𝒜_rich_prop h𝒜_lower_X
  let Y := (Finset.univ \ X) \ Finset.univ.image w
  let G' := G.between (X : Set V) (Y : Set V)
  let q := (c * c₁ / 2) * (#X : ℝ) * δ ^ (s + 1) / (n : ℝ) ^ s
  let p := (c₁ / (2 * K ^ s * (M : ℝ) ^ (r - 1))) * δ
  have hn_δ_pow : C ^ e_edges * (n : ℝ) ^ (r * s + s') ≤ (n : ℝ) * δ ^ e_edges := by
    have hpow : (C * (n : ℝ) ^ ε) ^ e_edges ≤ δ ^ e_edges :=
      pow_le_pow_left₀ (by positivity) hδ e_edges
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hnR_pos.le] at hpow
    have hexp_mul : ε * (e_edges : ℝ) = eR - ((r : ℝ) + 1) := by
      dsimp only [ε]; rw [← heR_eq, sub_mul, div_mul_cancel₀ _ heR_pos.ne', one_mul]
    have h_id : (n : ℝ) * (n : ℝ) ^ (ε * (e_edges : ℝ)) = (n : ℝ) ^ (r * s + s') := by
      rw [hexp_mul]; nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hnR_pos]
      rw [show (1 : ℝ) + (eR - ((r : ℝ) + 1)) = ((r * s + s' : ℕ) : ℝ) by
        dsimp only [eR]; push_cast; ring, Real.rpow_natCast]
    exact (by rw [← h_id]; ring :
      C ^ e_edges * (n : ℝ) ^ (r * s + s') =
        (n : ℝ) * (C ^ e_edges * (n : ℝ) ^ (ε * (e_edges : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hpow hnR_pos.le)
  have hC₀_le_q : C₀ ≤ q := by
    have hΩ_card : (Fintype.card LeafΩ : ℝ) = (n : ℝ) ^ ((r - 1) * s + s') := by
      exact_mod_cast (by
        simp only [LeafΩ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add]; rfl :
        Fintype.card LeafΩ = n ^ ((r - 1) * s + s'))
    have h1 := h𝒜_many.trans h𝒜_upper
    rw [hΩ_card, div_le_iff₀ (by positivity)] at h1
    have hsplit_n : (n : ℝ) ^ (r * s + s') = (n : ℝ) ^ s * (n : ℝ) ^ ((r - 1) * s + s') := by
      rw [← pow_add]; congr 1; rcases r with _ | r'; exacts [by omega, by simp [Nat.succ_mul]; ring]
    have hX_lower : (1 / 2 : ℝ) * c * C ^ e_edges * (n : ℝ) ^ s ≤
        (#X : ℝ) * δ ^ (s + 1) * (K ^ (s + 1) * (M : ℝ) ^ (r - 1)) := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (n : ℝ) ^ ((r - 1) * s + s'))
      exact (by rw [hsplit_n]; ring :
        ((1 / 2 : ℝ) * c * C ^ e_edges * (n : ℝ) ^ s) * (n : ℝ) ^ ((r - 1) * s + s') =
          (1 / 2 : ℝ) * c * (C ^ e_edges * (n : ℝ) ^ (r * s + s'))).trans_le
        (((mul_le_mul_of_nonneg_left hn_δ_pow (by positivity)).trans_eq
          (by ring : (1 / 2 : ℝ) * c * ((n : ℝ) * δ ^ e_edges) =
            (1 / 2 : ℝ) * (c * (n : ℝ) * δ ^ e_edges))).trans
          (h1.trans_eq (by rw [mul_pow]; ring)))
    have hdiv : (c / (2 * K ^ (s + 1) * (M : ℝ) ^ (r - 1))) * C ^ e_edges ≤
        (#X : ℝ) * δ ^ (s + 1) / (n : ℝ) ^ s := by
      rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]; linarith
    have hq_ge : α_q * C ^ e_edges ≤ q :=
      (by dsimp only [α_q]; ring :
        α_q * C ^ e_edges =
          (c * c₁ / 2) * ((c / (2 * K ^ (s + 1) * (M : ℝ) ^ (r - 1))) * C ^ e_edges)).trans_le
        ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by dsimp only [q]; ring))
    have hC_pow : C ≤ C ^ e_edges := le_self_pow₀ hC_ge1 (by dsimp only [e_edges]; omega)
    have hC₀_α : C₀ ≤ α_q * C := by
      have h : C₀ / α_q ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      rwa [div_le_iff₀ hα_q_pos, mul_comm] at h
    exact hC₀_α.trans ((mul_le_mul_of_nonneg_left hC_pow hα_q_pos.le).trans hq_ge)
  have hC₀_le_pq : C₀ * (#X : ℝ) ^ s ≤ p * q ^ s := by
    have hn_pow_le : (n : ℝ) ^ (s ^ 2) ≤ ((n : ℝ) ^ ε) ^ (s ^ 2 + s + 1) := by
      rw [← Real.rpow_natCast (n : ℝ) (s ^ 2),
        ← Real.rpow_natCast ((n : ℝ) ^ ε) (s ^ 2 + s + 1), ← Real.rpow_mul hnR_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hnR_one (rpow_exp_tPower_ge_aux hr1 hs hs' hr)
    have hδ_pow_ge : C ^ (s ^ 2 + s + 1) ≤ δ ^ (s ^ 2 + s + 1) / (n : ℝ) ^ (s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hn_pow_le (by positivity)).trans
        ((mul_pow C ((n : ℝ) ^ ε) (s ^ 2 + s + 1)).symm.le.trans
          (pow_le_pow_left₀ (by positivity) hδ _))
    have hpq_eq :
        p * q ^ s = α_pq * (δ ^ (s ^ 2 + s + 1) / (n : ℝ) ^ (s ^ 2)) * (#X : ℝ) ^ s := by
      have h1 : δ * δ ^ ((s + 1) * s) = δ ^ (s ^ 2 + s + 1) := by rw [← pow_succ']; congr 1; ring
      have h2 : (n : ℝ) ^ (s * s) = (n : ℝ) ^ (s ^ 2) := by congr 1; ring
      dsimp only [p, q, α_pq]; rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, h2]
      rw [show c₁ / (2 * K ^ s * (M : ℝ) ^ (r - 1)) * δ *
            ((c * c₁ / 2) ^ s * (#X : ℝ) ^ s * δ ^ ((s + 1) * s) / (n : ℝ) ^ (s ^ 2)) =
          c₁ / (2 * K ^ s * (M : ℝ) ^ (r - 1)) * (c * c₁ / 2) ^ s *
            ((δ * δ ^ ((s + 1) * s)) / (n : ℝ) ^ (s ^ 2)) * (#X : ℝ) ^ s by ring, h1]
    have hC_pow : C ≤ C ^ (s ^ 2 + s + 1) := le_self_pow₀ hC_ge1 (by positivity)
    have hC₀_α : C₀ ≤ α_pq * C := by
      have h : C₀ / α_pq ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      rwa [div_le_iff₀ hα_pq_pos, mul_comm] at h
    rw [hpq_eq]
    exact mul_le_mul_of_nonneg_right
      (hC₀_α.trans (mul_le_mul_of_nonneg_left (hC_pow.trans hδ_pow_ge) hα_pq_pos.le))
      (by positivity)
  obtain ⟨ψ, hψ_centers⟩ := hDRC G' X Y hX_ne hG'_bip p q hC₀_le_q hC₀_le_pq hE_heavy
  exact hfree ⟨extendFPowerCopyToTPower hr1 ht hw_inj ψ hψ_centers⟩

private theorem exists_tPower_of_card_edges_ge_of_bipartite.{u}
    {r s s' t : ℕ} (hs : 1 ≤ s) (hs' : 1 ≤ s') (hr : s + 1 ≤ r + s')
    (hbip_emb :
      ∀ {K : ℝ}, 0 < K →
        ∃ C > (0 : ℝ),
          ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            Nonempty V → G.IsBipartite → ∀ δ : ℝ,
              (∀ v : V, δ ≤ (G.degree v : ℝ)) → (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
              C * (Fintype.card V : ℝ) ^
                  ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤ δ →
              tPower r s s' t ⊑ G) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V →
        C * (Fintype.card V : ℝ) ^
            ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤
          (#G.edgeFinset : ℝ) →
        tPower r s s' t ⊑ G := by
  let eR : ℝ := (r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ)
  let ε : ℝ := (1 : ℝ) - ((r : ℝ) + 1) / eR
  have he_lt : r + 1 < r * s + r + s' := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    exacts [by omega, by have := Nat.mul_pos hr_pos hs; omega]
  have heR_eq : eR = ((r * s + r + s' : ℕ) : ℝ) := by dsimp only [eR]; push_cast; ring
  have heR_pos : 0 < eR := by rw [heR_eq]; positivity
  have hε0 : 0 < ε := by
    dsimp only [ε]; rw [sub_pos, div_lt_one heR_pos, heR_eq]; exact_mod_cast he_lt
  have hε1 : ε < 1 := by
    dsimp only [ε]; linarith [div_pos (by positivity : 0 < (r : ℝ) + 1) heR_pos]
  obtain ⟨K₀, δ_ar, hK₀, hδ_ar, hAR⟩ := exists_almostRegular_inducedSubgraph hε0 hε1
  have h2K₀_pos : (0 : ℝ) < 2 * (K₀ : ℝ) := by
    have : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    positivity
  obtain ⟨C_bip, hC_bip, hEmb⟩ := hbip_emb h2K₀_pos
  let c : ℝ := 2 * C_bip / δ_ar
  obtain ⟨N₀, hN₀⟩ := hAR (by positivity : 0 < c)
  let C : ℝ := max c ((N₀ : ℝ) ^ 2 + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < c) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {V} _ _ G _ hV hE ↦ ?_⟩
  have hexp_1ε : 1 + ε = (2 : ℝ) - ((r : ℝ) + 1) / eR := by dsimp only [ε]; ring
  by_cases hn : N₀ ≤ Fintype.card V
  · obtain ⟨S, d, hS_ne, _, _, hd_lower, hS_ar⟩ := hN₀ G hn (by
      rw [hexp_1ε]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hE)
    let G₁ : SimpleGraph S := G.induce (S : Set V)
    obtain ⟨A, B, hMC⟩ := G₁.exists_isMaxCut
    have hAB : IsBipartition A B := (G₁.isMaxCut_iff.mp hMC).1
    let G₂ : SimpleGraph S := G₁.between (A : Set S) (B : Set S)
    have hG₂_bip : G₂.IsBipartite :=
      G₁.between_isBipartite (Finset.disjoint_coe.mpr (isBipartition_iff.mp hAB).1)
    have hG₂_deg : ∀ v : S, G₁.degree v ≤ 2 * G₂.degree v ∧ G₂.degree v ≤ G₁.degree v := fun v ↦ by
      have hsum := hAB.degreeIn_add_degreeIn (G := G₁) v
      rcases hAB.mem_or_mem v with hvA | hvB
      · have hv_notB : v ∉ B := Finset.disjoint_left.mp (isBipartition_iff.mp hAB).1 hvA
        have hdeg_eq : G₂.degree v = G₁.degreeIn B v := by
          rw [← card_neighborFinset_eq_degree, G₁.degreeIn_def B v]; congr 1; ext w
          simp only [mem_neighborFinset, between_adj, Finset.mem_coe, mem_neighborFinsetIn, G₂]
          exact ⟨fun ⟨hadj, h⟩ ↦ h.elim (fun h1 ↦ ⟨h1.2, hadj⟩) (fun h2 ↦ absurd h2.1 hv_notB),
            fun ⟨hwB, hadj⟩ ↦ ⟨hadj, Or.inl ⟨hvA, hwB⟩⟩⟩
        have hle := hMC.degreeIn_le_degreeIn_other hvA; omega
      · have hv_notA : v ∉ A := Finset.disjoint_right.mp (isBipartition_iff.mp hAB).1 hvB
        have hdeg_eq : G₂.degree v = G₁.degreeIn A v := by
          rw [← card_neighborFinset_eq_degree, G₁.degreeIn_def A v]; congr 1; ext w
          simp only [mem_neighborFinset, between_adj, Finset.mem_coe, mem_neighborFinsetIn, G₂]
          exact ⟨fun ⟨hadj, h⟩ ↦ h.elim (fun h1 ↦ absurd h1.1 hv_notA) (fun h2 ↦ ⟨h2.2, hadj⟩),
            fun ⟨hwA, hadj⟩ ↦ ⟨hadj, Or.inr ⟨hvB, hwA⟩⟩⟩
        have hle := hMC.degreeIn_le_degreeIn_other_right hvB; omega
    let δ₂ : ℝ := (d : ℝ) / 2
    have hG₂_lo : ∀ v : S, δ₂ ≤ (G₂.degree v : ℝ) := fun v ↦ by
      dsimp only [δ₂]
      linarith [show (d : ℝ) ≤ 2 * (G₂.degree v : ℝ) by
        exact_mod_cast (hS_ar.le_degree v).trans (hG₂_deg v).1]
    have hG₂_hi : ∀ v : S, (G₂.degree v : ℝ) ≤ (2 * (K₀ : ℝ)) * δ₂ := fun v ↦ by
      dsimp only [δ₂]
      linarith [show (G₂.degree v : ℝ) ≤ (K₀ : ℝ) * (d : ℝ) by
        exact_mod_cast (hG₂_deg v).2.trans (hS_ar.degree_le v)]
    have hδ₂_thresh : C_bip * (Fintype.card S : ℝ) ^ ε ≤ δ₂ := by
      rw [Fintype.card_coe]
      rw [show δ_ar * c = 2 * C_bip by dsimp only [c]; field_simp] at hd_lower
      dsimp only [δ₂]; linarith
    obtain ⟨φ₂⟩ := hEmb G₂ hS_ne.to_subtype hG₂_bip δ₂ hG₂_lo hG₂_hi hδ₂_thresh
    exact ⟨(Copy.induce G (S : Set V)).comp ((Copy.ofLE G₂ G₁ G₁.between_le).comp φ₂)⟩
  · exfalso
    have hn_lt : Fintype.card V ≤ N₀ := le_of_not_ge hn
    have hrpow_ge_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow (by exact_mod_cast Fintype.card_pos (α := V)) (by linarith)
    have hE_ge : (N₀ : ℝ) ^ 2 + 1 ≤ (#G.edgeFinset : ℝ) := by
      rw [← hexp_1ε] at hE
      exact (le_max_right c _).trans
        (((mul_one C).symm.le.trans (mul_le_mul_of_nonneg_left hrpow_ge_one hC_pos.le)).trans hE)
    have hdeg_sum := G.sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ v : V, G.degree v ≤ Fintype.card V * N₀ :=
      (Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le.trans hn_lt).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    linarith [show (#G.edgeFinset : ℝ) ≤ (N₀ : ℝ) ^ 2 by
      exact_mod_cast (by have := Nat.mul_le_mul_right N₀ hn_lt; have := (sq N₀).symm; omega :
        #G.edgeFinset ≤ N₀ ^ 2)]

/-- For `1 ≤ s`, `1 ≤ s'`, `s' ≤ s + 1`, `s + 1 ≤ r + s'`, `1 ≤ t`, and `K > 0`, there exists
`C > 0` such that every nonempty `K`-almost-regular bipartite graph on `V` with minimum degree
`δ ≥ C * (Fintype.card V : ℝ) ^ (1 - (r + 1) / (r * s + r + s'))` contains $T_{r,s,s'}^t$. -/
theorem exists_tPower_of_almostRegular_bipartite.{u}
    {r s s' t : ℕ} (hs : 1 ≤ s) (hs' : 1 ≤ s') (hs_bal : s' ≤ s + 1)
    (hr : s + 1 ≤ r + s') (ht : 1 ≤ t) {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V →
        G.IsBipartite →
        ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) →
          (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          C * (Fintype.card V : ℝ) ^
              ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤ δ →
          tPower r s s' t ⊑ G := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · obtain ⟨C, hC, h0⟩ := exists_tPower_zero_of_min_degree.{u} (s := s) hs' ht
    refine ⟨C, hC, fun {V} _ _ G _ hV _ δ hmin _ hδ ↦ h0 G hV δ hmin ?_⟩
    simpa using hδ
  · obtain ⟨c, hc, hmany_K⟩ :=
      exists_many_nice_richTCopies.{u} (r := r) (s := s) (t := t) s' hr1 hs ht hs_bal
    obtain ⟨C_rich, hC_rich, hmany⟩ := hmany_K hK
    exact exists_tPower_of_almostRegular_bipartite_of_rich.{u} hr1 hs hs' hr ht hK hc hC_rich
      fun {V} _ _ G _ hfree hbip δ hmin hmax hδ ↦
        ⟨richTCopies (s := s) (s' := s') G
          (Fintype.card (RootedPowerVertex (treeRootSet r s s') t)) c ⟨r - 1, by omega⟩,
         fun _ hφ ↦ mem_richTCopies_iff.mp hφ,
         hmany G hfree hbip δ hmin hmax hδ ⟨r - 1, by omega⟩⟩

/-- Quantitative Turán upper bound for rooted tree powers $T_{r,s,s'}^t$: when `1 ≤ s'`,
`s' ≤ s + 1`, `s + 1 ≤ r + s'`, and `1 ≤ t`, there exists `C > 0` such that
`ex(n, T_{r,s,s'}^t) ≤ C * n ^ (2 - (r + 1) / (r * s + r + s'))` for all `n`. -/
theorem exists_extremalNumber_tPower_le
    {r s s' t : ℕ} (hs' : 1 ≤ s') (hs : s' ≤ s + 1) (hr : s + 1 ≤ r + s') (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (tPower r s s' t) : ℝ) ≤
        C * (n : ℝ) ^
          ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · obtain rfl : s' = 1 := by omega
    have hexp :
        (2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * ((0 : ℕ) : ℝ) + (r : ℝ) + ((1 : ℕ) : ℝ)) = 1 := by
      have : (r : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring
    refine ⟨((1 + t * (r + 1) : ℕ) : ℝ), by positivity, fun n ↦ ?_⟩
    rw [hexp, Real.rpow_one]
    exact_mod_cast extremalNumber_tPower_s_zero_le r t n
  · obtain ⟨C, hC, hEdge⟩ := exists_tPower_of_card_edges_ge_of_bipartite.{0} hs_pos hs' hr
      (fun hK ↦ exists_tPower_of_almostRegular_bipartite.{0} hs_pos hs' hs hr ht hK)
    refine ⟨C, hC, fun n ↦ ?_⟩
    let B : ℝ := C * (n : ℝ) ^
      ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ)))
    have hB_nonneg : 0 ≤ B := by positivity
    have hex_le : extremalNumber n (tPower r s s' t) ≤ ⌊B⌋₊ := by
      rw [← Fintype.card_fin n, extremalNumber_le_iff]
      intro G _ hfree
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty G.edgeFinset)]; exact Nat.zero_le _
      · refine Nat.le_floor ?_; by_contra hlt; push Not at hlt
        have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        exact hfree (hEdge G ‹_› (by rw [Fintype.card_fin]; exact hlt.le))
    exact (by exact_mod_cast hex_le : _ ≤ (⌊B⌋₊ : ℝ)).trans (Nat.floor_le hB_nonneg)

/-- Asymptotic Turán upper bound $\mathrm{ex}(n, T_{r,s,s'}^t) = O(n^{2 - \frac{r+1}{rs+r+s'}})$
for `1 ≤ s'`, `s' ≤ s + 1`, `s + 1 ≤ r + s'`, and `1 ≤ t`. -/
theorem extremalNumber_tPower_isBigO
    {r s s' t : ℕ} (hs' : 1 ≤ s') (hs : s' ≤ s + 1) (hr : s + 1 ≤ r + s') (ht : 1 ≤ t) :
    (fun n : ℕ ↦ (extremalNumber n (tPower r s s' t) : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^
        ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) := by
  obtain ⟨C, _, hbound⟩ := exists_extremalNumber_tPower_le hs' hs hr ht
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound n

end Papers.arxiv_2203_03375
