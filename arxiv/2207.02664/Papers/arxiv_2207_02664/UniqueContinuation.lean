module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v1),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.DuvalReiner

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Unique Continuation Across Weak Nodal Domains

This module formalizes Lemma 4.4 of Zhang–Hou (`arXiv:2207.02664v1`): unconditional discrete
unique continuation across weak nodal domains of an eigenfunction of `Γ.normLaplacian` on any
finite signed hypergraph with positive vertex degrees (both component-wise via `VertReachable` and
globally on connected signed hypergraphs).

## Main declarations

- `SignedHypergraph.weakDomain_const_of_vertReachable`: component-wise discrete unique
  continuation for weak nodal domains lying in the same connected component.
- `SignedHypergraph.weakDomain_const_of_isEigenfunction`: Lemma 4.4 on connected signed
  hypergraphs.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v1`):
  - Lemma 4.4: `SignedHypergraph.weakDomain_const_of_vertReachable`,
    `SignedHypergraph.weakDomain_const_of_isEigenfunction`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset Matrix

namespace SignedHypergraph

section UniqueContinuationHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_edges_mul_eq_zero_of_zero (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {u : V → ℝ} {μ : ℝ}
    (hu : Γ.normLaplacian *ᵥ u = μ • u) {x : V} (hux : u x = 0) :
    ∑ e ∈ Γ.edges.filter (x ∈ ·), ∑ y ∈ e, Γ.edgeSign e * u y = 0 := by
  have h0 := congrFun hu x
  rw [normLaplacian_mulVec_apply] at h0
  simp only [hux, Pi.smul_apply, smul_eq_mul, mul_zero, zero_sub, neg_eq_zero] at h0
  have hd : (Γ.degree x : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (hdeg x).ne')
  have hadj0 : ∑ y : V, Γ.adjMatrix x y * u y = 0 := (mul_eq_zero.mp h0).resolve_left hd
  have hadj_x : ∀ y : V, Γ.adjMatrix x y * u y =
      ∑ e ∈ Γ.edges.filter (x ∈ ·), if y ∈ e ∧ x ≠ y then Γ.edgeSign e * u y else 0 := fun y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Γ.adjMatrix_apply_of_ne hxy, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp [hxy]; tauto
  have hsplit : ∑ y : V, Γ.adjMatrix x y * u y =
      ∑ e ∈ Γ.edges.filter (x ∈ ·), ∑ y ∈ e, Γ.edgeSign e * u y := by
    simp_rw [hadj_x]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h2 : ∑ y : V, (if y ∈ e ∧ x ≠ y then Γ.edgeSign e * u y else 0) =
        ∑ y : V, if y ∈ e then Γ.edgeSign e * u y else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp [hux]
      · simp [hxy]
    rw [h2, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y; simp
  linarith

private lemma edge_coeff_sq_zero_of_eigenfunction (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {f a g : V → ℝ} {μ : ℝ}
    (hf : Γ.normLaplacian *ᵥ f = μ • f) (hg_eig : Γ.normLaplacian *ᵥ g = μ • g)
    (hg_eq : g = fun v ↦ a v * f v)
    (hconst_pos : ∀ e ∈ Γ.edges, ∀ x ∈ e, ∀ y ∈ e,
      0 < Γ.edgeSign e * f x * f y → a x = a y) :
    ∀ e ∈ Γ.edges, ∀ x ∈ e, ∀ y ∈ e, Γ.edgeSign e * f x * f y * (a x - a y) ^ 2 = 0 := by
  have hquad := Γ.weightedInner_mul_normLaplacian_mul_eq_sum_edges hdeg a f
  rw [← hg_eq, hg_eig, hf] at hquad
  have hLHS : Γ.weightedInner g (μ • g) =
      Γ.weightedInner g (fun v ↦ a v * (μ • f) v) := by
    rw [hg_eq]
    simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hsum0' : ∑ e ∈ Γ.edges, ∑ x ∈ e, ∑ y ∈ e,
      Γ.edgeSign e * f x * f y * (a x - a y) ^ 2 = 0 := by linarith
  have hin_nonpos : ∀ e ∈ Γ.edges, ∀ x ∈ e, ∀ y ∈ e,
      Γ.edgeSign e * f x * f y * (a x - a y) ^ 2 ≤ 0 := fun e he x hx y hy ↦ by
    by_cases hpos : 0 < Γ.edgeSign e * f x * f y
    · rw [hconst_pos e he x hx y hy hpos, sub_self]; norm_num
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) (sq_nonneg _)
  have heq0 : ∀ e ∈ Γ.edges,
      ∑ x ∈ e, ∑ y ∈ e, Γ.edgeSign e * f x * f y * (a x - a y) ^ 2 = 0 := by
    have hnegsum : ∑ e ∈ Γ.edges,
        (-(∑ x ∈ e, ∑ y ∈ e, Γ.edgeSign e * f x * f y * (a x - a y) ^ 2)) = 0 := by
      rw [Finset.sum_neg_distrib, hsum0', neg_zero]
    have hnonneg : ∀ e ∈ Γ.edges,
        0 ≤ -(∑ x ∈ e, ∑ y ∈ e, Γ.edgeSign e * f x * f y * (a x - a y) ^ 2) := fun e he ↦
      neg_nonneg.mpr (Finset.sum_nonpos fun x hx ↦ Finset.sum_nonpos fun y hy ↦
        hin_nonpos e he x hx y hy)
    intro e he
    linarith [(Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hnegsum e he]
  intro e he x hx y hy
  have houter : ∑ u ∈ e, (-(∑ v ∈ e, Γ.edgeSign e * f u * f v * (a u - a v) ^ 2)) = 0 := by
    rw [Finset.sum_neg_distrib, heq0 e he, neg_zero]
  have houter_nonneg : ∀ u ∈ e,
      0 ≤ -(∑ v ∈ e, Γ.edgeSign e * f u * f v * (a u - a v) ^ 2) := fun u hu ↦
    neg_nonneg.mpr (Finset.sum_nonpos fun v hv ↦ hin_nonpos e he u hu v hv)
  have hinner_eq : ∑ v ∈ e, Γ.edgeSign e * f x * f v * (a x - a v) ^ 2 = 0 := by
    linarith [(Finset.sum_eq_zero_iff_of_nonneg houter_nonneg).mp houter x hx]
  have hinner_nonneg : ∀ v ∈ e, 0 ≤ -(Γ.edgeSign e * f x * f v * (a x - a v) ^ 2) :=
    fun v hv ↦ neg_nonneg.mpr (hin_nonpos e he x hx v hv)
  have hinner' : ∑ v ∈ e, (-(Γ.edgeSign e * f x * f v * (a x - a v) ^ 2)) = 0 := by
    rw [Finset.sum_neg_distrib, hinner_eq, neg_zero]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg).mp hinner' y hy]

omit [Fintype V] in
private lemma split_edge_sum_pos_neg (Γ : SignedHypergraph V) (f u : V → ℝ)
    {e : Finset V} (he : e ∈ Γ.edges) (hu0 : ∀ y ∈ e, f y = 0 → u y = 0) :
    ∑ y ∈ e, Γ.edgeSign e * u y =
      ∑ y ∈ e.filter (fun y ↦ 0 < Γ.edgeSign e * f y), Γ.edgeSign e * u y +
        ∑ y ∈ e.filter (fun y ↦ Γ.edgeSign e * f y < 0), Γ.edgeSign e * u y := by
  have hsgn_ne : Γ.edgeSign e ≠ 0 := Γ.edgeSign_ne_zero he
  rw [← Finset.sum_filter_add_sum_filter_not e (fun y ↦ 0 < Γ.edgeSign e * f y)]
  congr 1
  have hz : ∀ y ∈ e.filter (fun y ↦ ¬ 0 < Γ.edgeSign e * f y),
      Γ.edgeSign e * u y =
        if Γ.edgeSign e * f y < 0 then Γ.edgeSign e * u y else 0 := fun y hy ↦ by
    obtain ⟨hye, hle⟩ := Finset.mem_filter.mp hy
    split_ifs with hlt
    · rfl
    · have heq0 : Γ.edgeSign e * f y = 0 := le_antisymm (not_lt.mp hle) (not_lt.mp hlt)
      rw [hu0 y hye ((mul_eq_zero.mp heq0).resolve_left hsgn_ne), mul_zero]
  rw [Finset.sum_congr rfl hz, ← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hy, _, hlt⟩ ↦ ⟨hy, hlt⟩, fun ⟨hy, hlt⟩ ↦ ⟨hy, not_lt.mpr hlt.le, hlt⟩⟩

private lemma boundary_const_of_eigenfunction (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {f a g : V → ℝ} {μ : ℝ}
    (hf : Γ.normLaplacian *ᵥ f = μ • f) (hg_eig : Γ.normLaplacian *ᵥ g = μ • g)
    (hg0 : ∀ v : V, f v = 0 → g v = 0) (hg_eq : g = fun v ↦ a v * f v)
    (hedge_zero : ∀ e ∈ Γ.edges, ∀ x ∈ e, ∀ y ∈ e,
      Γ.edgeSign e * f x * f y * (a x - a y) ^ 2 = 0)
    (ha_wjump : ∀ {y₁ y₂ : V} {s : ℝ},
      f y₁ ≠ 0 → f y₂ ≠ 0 → Γ.SimpleZeroPath f s y₁ y₂ → 0 < f y₁ * s * f y₂ →
      a y₁ = a y₂)
    {x : V} (hx0 : f x = 0) (hx_bd : ∃ e ∈ Γ.edges, x ∈ e ∧ ∃ y ∈ e, f y ≠ 0) :
    ∃ c : ℝ, ∀ e ∈ Γ.edges, x ∈ e → ∀ y ∈ e, f y ≠ 0 → a y = c := by
  classical
  have hpair_pos : ∀ {e₁ : Finset V} {y₁ : V} {e₂ : Finset V} {y₂ : V},
      e₁ ∈ Γ.edges → x ∈ e₁ → y₁ ∈ e₁ → f y₁ ≠ 0 →
      e₂ ∈ Γ.edges → x ∈ e₂ → y₂ ∈ e₂ → f y₂ ≠ 0 →
      0 < (Γ.edgeSign e₁ * f y₁) * (Γ.edgeSign e₂ * f y₂) → a y₁ = a y₂ := by
    intro e₁ y₁ e₂ y₂ he₁ hxe₁ hy₁e₁ hy₁ he₂ hxe₂ hy₂e₂ hy₂ hpos
    by_cases hy₁₂ : y₁ = y₂
    · subst hy₁₂; rfl
    · by_cases he₁₂ : e₁ = e₂
      · subst he₁₂
        have hz := hedge_zero e₁ he₁ y₁ hy₁e₁ y₂ hy₂e₂
        have hprod_ne : Γ.edgeSign e₁ * f y₁ * f y₂ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Γ.edgeSign_ne_zero he₁) hy₁) hy₂
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hprod_ne))
      · have hx_ne₁ : x ≠ y₁ := fun h ↦ hy₁ (h ▸ hx0)
        have hx_ne₂ : x ≠ y₂ := fun h ↦ hy₂ (h ▸ hx0)
        let verts : Fin 3 → V := ![y₁, x, y₂]
        let edges : Fin 2 → Finset V := ![e₁, e₂]
        have hinj_v : Function.Injective verts := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [verts] at hij
          all_goals first
            | rfl | exact absurd hij hx_ne₁ | exact absurd hij.symm hx_ne₁
            | exact absurd hij hx_ne₂ | exact absurd hij.symm hx_ne₂
            | exact absurd hij hy₁₂ | exact absurd hij.symm hy₁₂
        have hinj_e : Function.Injective edges := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [edges] at hij
          all_goals first | rfl | exact absurd hij he₁₂ | exact absurd hij.symm he₁₂
        have hszp : Γ.SimpleZeroPath f (Γ.edgeSign e₁ * Γ.edgeSign e₂) y₁ y₂ := by
          refine ⟨2, by decide, verts, edges, rfl, rfl, hinj_v, hinj_e, ?_, ?_, ?_⟩
          · intro i; fin_cases i
            · exact ⟨he₁, hy₁e₁, hxe₁⟩
            · exact ⟨he₂, hxe₂, hy₂e₂⟩
          · intro k hk0 hkl
            fin_cases k
            · exact absurd rfl hk0
            · exact hx0
            · exact absurd rfl hkl
          · rw [Fin.prod_univ_two]; rfl
        have hmul : f y₁ * (Γ.edgeSign e₁ * Γ.edgeSign e₂) * f y₂ =
            (Γ.edgeSign e₁ * f y₁) * (Γ.edgeSign e₂ * f y₂) := by ring
        exact ha_wjump hy₁ hy₂ hszp (by linarith)
  let posPairs := (Γ.edges.filter (x ∈ ·)).biUnion fun e ↦
    (e.filter fun y ↦ 0 < Γ.edgeSign e * f y).map
      ⟨fun y ↦ (e, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let negPairs := (Γ.edges.filter (x ∈ ·)).biUnion fun e ↦
    (e.filter fun y ↦ Γ.edgeSign e * f y < 0).map
      ⟨fun y ↦ (e, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hmem_pos : ∀ p, p ∈ posPairs ↔
      p.1 ∈ Γ.edges ∧ x ∈ p.1 ∧ p.2 ∈ p.1 ∧ 0 < Γ.edgeSign p.1 * f p.2 := fun p ↦ by
    simp only [posPairs, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hxe⟩, y, ⟨hye, hpos⟩, hpe⟩
      change (e, y) = p at hpe
      rw [← hpe]; exact ⟨he, hxe, hye, hpos⟩
    · rintro ⟨he, hxe, hye, hpos⟩
      exact ⟨p.1, ⟨he, hxe⟩, p.2, ⟨hye, hpos⟩, rfl⟩
  have hmem_neg : ∀ p, p ∈ negPairs ↔
      p.1 ∈ Γ.edges ∧ x ∈ p.1 ∧ p.2 ∈ p.1 ∧ Γ.edgeSign p.1 * f p.2 < 0 := fun p ↦ by
    simp only [negPairs, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hxe⟩, y, ⟨hye, hneg⟩, hpe⟩
      change (e, y) = p at hpe
      rw [← hpe]; exact ⟨he, hxe, hye, hneg⟩
    · rintro ⟨he, hxe, hye, hneg⟩
      exact ⟨p.1, ⟨he, hxe⟩, p.2, ⟨hye, hneg⟩, rfl⟩
  have hsum_f := Γ.sum_edges_mul_eq_zero_of_zero hdeg hf hx0
  have hsum_g := Γ.sum_edges_mul_eq_zero_of_zero hdeg hg_eig (hg0 x hx0)
  let Spos : ℝ := ∑ p ∈ posPairs, Γ.edgeSign p.1 * f p.2
  let Sneg : ℝ := ∑ p ∈ negPairs, -(Γ.edgeSign p.1 * f p.2)
  have hSpos_eq : Spos = ∑ e ∈ Γ.edges.filter (x ∈ ·),
      ∑ y ∈ e.filter (fun y ↦ 0 < Γ.edgeSign e * f y), Γ.edgeSign e * f y := by
    simp only [Spos, posPairs]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_map]
      rfl
    · intro e₁ _ e₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        obtain ⟨y₁, _, h1'⟩ := Finset.mem_map.mp hp₁
        obtain ⟨y₂, _, h2'⟩ := Finset.mem_map.mp hp₂
        change (e₁, y₁) = p at h1'
        change (e₂, y₂) = p at h2'
        exact hne (Prod.ext_iff.mp (h1'.trans h2'.symm)).1
  have hSneg_eq : Sneg = ∑ e ∈ Γ.edges.filter (x ∈ ·),
      ∑ y ∈ e.filter (fun y ↦ Γ.edgeSign e * f y < 0), -(Γ.edgeSign e * f y) := by
    simp only [Sneg, negPairs]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_map]
      rfl
    · intro e₁ _ e₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        obtain ⟨y₁, _, h1'⟩ := Finset.mem_map.mp hp₁
        obtain ⟨y₂, _, h2'⟩ := Finset.mem_map.mp hp₂
        change (e₁, y₁) = p at h1'
        change (e₂, y₂) = p at h2'
        exact hne (Prod.ext_iff.mp (h1'.trans h2'.symm)).1
  have hf_split : ∑ e ∈ Γ.edges.filter (x ∈ ·), ∑ y ∈ e, Γ.edgeSign e * f y = Spos - Sneg := by
    rw [hSpos_eq, hSneg_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Γ.split_edge_sum_pos_neg f f (Finset.mem_filter.mp he).1 (fun _ _ hy0 ↦ hy0),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ (neg_neg _).symm
  have hS_eq : Spos = Sneg := by linarith
  have hS_pos : 0 < Spos := by
    obtain ⟨e₀, he₀, hxe₀, y₀, hy₀e, hy₀⟩ := hx_bd
    rcases lt_or_gt_of_ne (mul_ne_zero (Γ.edgeSign_ne_zero he₀) hy₀) with hneg | hpos
    · rw [hS_eq]
      refine Finset.sum_pos' (fun p hp ↦ ?_) ⟨(e₀, y₀), (hmem_neg _).mpr ⟨he₀, hxe₀, hy₀e, hneg⟩,
        neg_pos.mpr hneg⟩
      exact neg_nonneg.mpr ((hmem_neg _).mp hp).2.2.2.le
    · refine Finset.sum_pos' (fun p hp ↦ ?_) ⟨(e₀, y₀), (hmem_pos _).mpr ⟨he₀, hxe₀, hy₀e, hpos⟩,
        hpos⟩
      exact ((hmem_pos _).mp hp).2.2.2.le
  obtain ⟨p₀, hp₀⟩ : posPairs.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp only [Spos, hempty, Finset.sum_empty] at hS_pos
    exact lt_irrefl 0 hS_pos
  obtain ⟨q₀, hq₀⟩ : negPairs.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : Sneg = 0 := by simp [Sneg, hempty]
    rw [hS_eq, h0] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hp₀' := (hmem_pos p₀).mp hp₀
  have hq₀' := (hmem_neg q₀).mp hq₀
  have hpos_val : ∀ p ∈ posPairs, a p.2 = a p₀.2 := fun p hp ↦ by
    have hp' := (hmem_pos p).mp hp
    have hfp : f p.2 ≠ 0 := fun h0 ↦ by have := hp'.2.2.2; simp [h0] at this
    have hfp₀ : f p₀.2 ≠ 0 := fun h0 ↦ by have := hp₀'.2.2.2; simp [h0] at this
    exact hpair_pos hp'.1 hp'.2.1 hp'.2.2.1 hfp hp₀'.1 hp₀'.2.1 hp₀'.2.2.1 hfp₀
      (mul_pos hp'.2.2.2 hp₀'.2.2.2)
  have hneg_val : ∀ q ∈ negPairs, a q.2 = a q₀.2 := fun q hq ↦ by
    have hq' := (hmem_neg q).mp hq
    have hfq : f q.2 ≠ 0 := fun h0 ↦ by have := hq'.2.2.2; simp [h0] at this
    have hfq₀ : f q₀.2 ≠ 0 := fun h0 ↦ by have := hq₀'.2.2.2; simp [h0] at this
    exact hpair_pos hq'.1 hq'.2.1 hq'.2.2.1 hfq hq₀'.1 hq₀'.2.1 hq₀'.2.2.1 hfq₀
      (mul_pos_of_neg_of_neg hq'.2.2.2 hq₀'.2.2.2)
  have hg_split : ∑ e ∈ Γ.edges.filter (x ∈ ·), ∑ y ∈ e, Γ.edgeSign e * g y =
      a p₀.2 * Spos - a q₀.2 * Sneg := by
    have hg_term : ∀ e ∈ Γ.edges.filter (x ∈ ·), ∑ y ∈ e, Γ.edgeSign e * g y =
        (∑ y ∈ e.filter (fun y ↦ 0 < Γ.edgeSign e * f y), a p₀.2 * (Γ.edgeSign e * f y)) -
          (∑ y ∈ e.filter (fun y ↦ Γ.edgeSign e * f y < 0),
            a q₀.2 * (-(Γ.edgeSign e * f y))) := by
      intro e he
      have heE := (Finset.mem_filter.mp he).1
      have hxe := (Finset.mem_filter.mp he).2
      rw [Γ.split_edge_sum_pos_neg f g heE (fun y _ hy0 ↦ hg0 y hy0), sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy' := Finset.mem_filter.mp hy
        have hay : a y = a p₀.2 := hpos_val (e, y) ((hmem_pos _).mpr ⟨heE, hxe, hy'.1, hy'.2⟩)
        rw [hg_eq]
        change Γ.edgeSign e * (a y * f y) = a p₀.2 * (Γ.edgeSign e * f y)
        rw [hay]; ring
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy' := Finset.mem_filter.mp hy
        have hay : a y = a q₀.2 := hneg_val (e, y) ((hmem_neg _).mpr ⟨heE, hxe, hy'.1, hy'.2⟩)
        rw [hg_eq]
        change Γ.edgeSign e * (a y * f y) = -(a q₀.2 * -(Γ.edgeSign e * f y))
        rw [hay]; ring
    rw [Finset.sum_congr rfl hg_term, Finset.sum_sub_distrib, hSpos_eq, hSneg_eq]
    have hmulL : ∑ e ∈ Γ.edges.filter (x ∈ ·),
        ∑ y ∈ e.filter (fun y ↦ 0 < Γ.edgeSign e * f y), a p₀.2 * (Γ.edgeSign e * f y) =
        a p₀.2 * ∑ e ∈ Γ.edges.filter (x ∈ ·),
          ∑ y ∈ e.filter (fun y ↦ 0 < Γ.edgeSign e * f y), Γ.edgeSign e * f y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
    have hmulR : ∑ e ∈ Γ.edges.filter (x ∈ ·),
        ∑ y ∈ e.filter (fun y ↦ Γ.edgeSign e * f y < 0), a q₀.2 * -(Γ.edgeSign e * f y) =
        a q₀.2 * ∑ e ∈ Γ.edges.filter (x ∈ ·),
          ∑ y ∈ e.filter (fun y ↦ Γ.edgeSign e * f y < 0), -(Γ.edgeSign e * f y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
    rw [hmulL, hmulR]
  have ha_eq_pq : a p₀.2 = a q₀.2 := by
    have hmul_sub : (a p₀.2 - a q₀.2) * Spos = a p₀.2 * Spos - a q₀.2 * Sneg := by
      rw [hS_eq]; ring
    have h0 : (a p₀.2 - a q₀.2) * Spos = 0 := by rw [hmul_sub, ← hg_split, hsum_g]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hS_pos.ne')
  refine ⟨a p₀.2, fun e he hxe y hye hy ↦ ?_⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (Γ.edgeSign_ne_zero he) hy) with hneg | hpos
  · rw [hneg_val (e, y) ((hmem_neg _).mpr ⟨he, hxe, hye, hneg⟩), ← ha_eq_pq]
  · exact hpos_val (e, y) ((hmem_pos _).mpr ⟨he, hxe, hye, hpos⟩)

private lemma zeroChain_const_of_eigenfunction (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {f a : V → ℝ} {μ : ℝ}
    (hf : Γ.normLaplacian *ᵥ f = μ • f)
    (hbd : ∀ x : V, f x = 0 → (∃ e ∈ Γ.edges, x ∈ e ∧ ∃ y ∈ e, f y ≠ 0) →
      ∃ c : ℝ, ∀ e ∈ Γ.edges, x ∈ e → ∀ y ∈ e, f y ≠ 0 → a y = c)
    (ha_wjump : ∀ {y₁ y₂ : V} {s : ℝ},
      f y₁ ≠ 0 → f y₂ ≠ 0 → Γ.SimpleZeroPath f s y₁ y₂ → 0 < f y₁ * s * f y₂ →
      a y₁ = a y₂) :
    ∀ (q : ℕ) (verts : Fin (q + 1) → V) (edges : Fin q → Finset V),
      Function.Injective verts → Function.Injective edges →
      (∀ i : Fin q, edges i ∈ Γ.edges ∧ verts i.castSucc ∈ edges i ∧ verts i.succ ∈ edges i) →
      (∀ k : Fin (q + 1), f (verts k) = 0) →
      ∀ (e₀ : Finset V) (y₀ : V) (e₁ : Finset V) (y₁ : V),
        e₀ ∈ Γ.edges → verts 0 ∈ e₀ → y₀ ∈ e₀ → f y₀ ≠ 0 →
        e₁ ∈ Γ.edges → verts (Fin.last q) ∈ e₁ → y₁ ∈ e₁ → f y₁ ≠ 0 →
        a y₀ = a y₁ := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro verts edges hinj_v hinj_e hedges hv0 e₀ y₀ e₁ y₁ he₀ h0e₀ hy₀e₀ hy₀ he₁ hle₁ hy₁e₁ hy₁
    by_cases hq0 : q = 0
    · subst hq0
      have hy₁' : verts 0 ∈ e₁ := hle₁
      obtain ⟨c, hc⟩ := hbd (verts 0) (hv0 0) ⟨e₀, he₀, h0e₀, y₀, hy₀e₀, hy₀⟩
      rw [hc e₀ he₀ h0e₀ y₀ hy₀e₀ hy₀, hc e₁ he₁ hy₁' y₁ hy₁e₁ hy₁]
    · by_cases hint_bd : ∃ k : Fin (q + 1), k ≠ 0 ∧ k ≠ Fin.last q ∧
          ∃ e ∈ Γ.edges, verts k ∈ e ∧ ∃ y ∈ e, f y ≠ 0
      · obtain ⟨k, hk0, hkl, ek, hek, hvk_ek, yk, hyk_ek, hyk⟩ := hint_bd
        have hk_lt_q : k.1 < q := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
          fun h ↦ hkl (Fin.ext h)
        let q₁ : ℕ := k.1
        let v₁ : Fin (q₁ + 1) → V := fun j ↦ verts ⟨j.1, by omega⟩
        let e₁' : Fin q₁ → Finset V := fun j ↦ edges ⟨j.1, by omega⟩
        have h₁ : a y₀ = a yk := ih q₁ hk_lt_q v₁ e₁'
          (fun i j hij ↦ by have := congrArg Fin.val (hinj_v hij); ext; dsimp at this; omega)
          (fun i j hij ↦ by have := congrArg Fin.val (hinj_e hij); ext; dsimp at this; omega)
          (fun i ↦ hedges ⟨i.1, by omega⟩) (fun j ↦ hv0 ⟨j.1, by omega⟩)
          e₀ y₀ ek yk he₀ h0e₀ hy₀e₀ hy₀ hek
          (by simpa [v₁, Fin.last] using hvk_ek) hyk_ek hyk
        let q₂ : ℕ := q - k.1
        have hkq_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        let v₂ : Fin (q₂ + 1) → V := fun j ↦ verts ⟨k.1 + j.1, by omega⟩
        let e₂' : Fin q₂ → Finset V := fun j ↦ edges ⟨k.1 + j.1, by omega⟩
        have h₂ : a yk = a y₁ := ih q₂ (by omega) v₂ e₂'
          (fun i j hij ↦ by have := congrArg Fin.val (hinj_v hij); ext; dsimp at this; omega)
          (fun i j hij ↦ by have := congrArg Fin.val (hinj_e hij); ext; dsimp at this; omega)
          (fun i ↦ hedges ⟨k.1 + i.1, by omega⟩) (fun j ↦ hv0 ⟨k.1 + j.1, by omega⟩)
          ek yk e₁ y₁ hek (by simpa [v₂] using hvk_ek) hyk_ek hyk he₁
          (by convert hle₁ using 2; ext; dsimp [q₂]; omega) hy₁e₁ hy₁
        exact h₁.trans h₂
      · push Not at hint_bd
        obtain ⟨c₀, hc₀⟩ := hbd (verts 0) (hv0 0) ⟨e₀, he₀, h0e₀, y₀, hy₀e₀, hy₀⟩
        obtain ⟨c₁, hc₁⟩ := hbd (verts (Fin.last q)) (hv0 (Fin.last q))
          ⟨e₁, he₁, hle₁, y₁, hy₁e₁, hy₁⟩
        have ha_y₀ : a y₀ = c₀ := hc₀ e₀ he₀ h0e₀ y₀ hy₀e₀ hy₀
        have ha_y₁ : a y₁ = c₁ := hc₁ e₁ he₁ hle₁ y₁ hy₁e₁ hy₁
        have hc₀₁ : c₀ = c₁ := by
          by_cases heq_bd : ∃ (e'₀ : Finset V) (y'₀ : V) (e'₁ : Finset V) (y'₁ : V),
              e'₀ ∈ Γ.edges ∧ verts 0 ∈ e'₀ ∧ y'₀ ∈ e'₀ ∧ f y'₀ ≠ 0 ∧
              e'₁ ∈ Γ.edges ∧ verts (Fin.last q) ∈ e'₁ ∧ y'₁ ∈ e'₁ ∧ f y'₁ ≠ 0 ∧
              (y'₀ = y'₁ ∨ e'₀ = e'₁ ∨ ∃ i : Fin q, edges i = e'₀ ∨ edges i = e'₁)
          · rcases heq_bd with ⟨e'₀, y'₀, e'₁, y'₁, he'₀, hv'₀, hy'₀e, hy'₀, he'₁, hv'₁, hy'₁e,
              hy'₁, hmatch⟩
            have ha'₀ := hc₀ e'₀ he'₀ hv'₀ y'₀ hy'₀e hy'₀
            have ha'₁ := hc₁ e'₁ he'₁ hv'₁ y'₁ hy'₁e hy'₁
            rw [← ha'₀, ← ha'₁]
            rcases hmatch with rfl | rfl | ⟨i, hi | hi⟩
            · rfl
            · obtain ⟨c', hc'⟩ := hbd (verts 0) (hv0 0) ⟨e'₀, he'₀, hv'₀, y'₀, hy'₀e, hy'₀⟩
              have := hc' e'₀ he'₀ hv'₀ y'₀ hy'₀e hy'₀
              have := hc' e'₀ he'₀ hv'₀ y'₁ hy'₁e hy'₁
              linarith
            · rw [← hi] at hy'₀e hv'₀
              have hq1 : q = 1 := by
                by_contra hq_gt
                have hne_i : i.1 = 0 := by
                  by_contra hi0
                  exact hy'₀ (hint_bd i.castSucc (fun h ↦ hi0 (congrArg Fin.val h))
                    (Fin.ne_of_val_ne (by dsimp; omega)) (edges i) (hedges i).1
                    (hedges i).2.1 y'₀ hy'₀e)
                exact hy'₀ (hint_bd i.succ (Fin.ne_of_val_ne (Nat.succ_ne_zero _))
                  (Fin.ne_of_val_ne (by dsimp; omega)) (edges i) (hedges i).1
                  (hedges i).2.2 y'₀ hy'₀e)
              subst hq1
              have hi0 : i = 0 := Subsingleton.elim i 0
              subst hi0
              have h1_last : (0 : Fin 1).succ = Fin.last 1 := rfl
              exact (hc₁ (edges 0) (hedges 0).1 (h1_last ▸ (hedges 0).2.2)
                y'₀ hy'₀e hy'₀).trans ha'₁.symm
            · rw [← hi] at hy'₁e hv'₁
              have hq1 : q = 1 := by
                by_contra hq_gt
                have hne_il : i.1 + 1 = q := by
                  by_contra hil
                  exact hy'₁ (hint_bd i.succ (Fin.ne_of_val_ne (Nat.succ_ne_zero _))
                    (fun h ↦ hil (congrArg Fin.val h)) (edges i) (hedges i).1
                    (hedges i).2.2 y'₁ hy'₁e)
                exact hy'₁ (hint_bd i.castSucc (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega)) (edges i) (hedges i).1
                  (hedges i).2.1 y'₁ hy'₁e)
              subst hq1
              have hi0 : i = 0 := Subsingleton.elim i 0
              subst hi0
              have h0_zero : (0 : Fin 1).castSucc = 0 := rfl
              exact ha'₀.trans (hc₀ (edges 0) (hedges 0).1 (h0_zero ▸ (hedges 0).2.1)
                y'₁ hy'₁e hy'₁).symm
          · push Not at heq_bd
            have hy₀_not : ∀ k : Fin (q + 1), verts k ≠ y₀ := fun k hk ↦ hy₀ (hk ▸ hv0 k)
            let S₀ : ℝ := Γ.edgeSign e₀ * f y₀
            let S₁ : ℝ := Γ.edgeSign e₁ * f y₁
            let P : ℝ := ∏ i : Fin q, Γ.edgeSign (edges i)
            have hP_sq : P ^ 2 = 1 := by
              dsimp [P]; rw [← Finset.prod_pow]
              exact Finset.prod_eq_one fun i _ ↦ Γ.edgeSign_sq (hedges i).1
            have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_sq
            have hS₀_ne : S₀ ≠ 0 := mul_ne_zero (Γ.edgeSign_ne_zero he₀) hy₀
            have hS₁_ne : S₁ ≠ 0 := mul_ne_zero (Γ.edgeSign_ne_zero he₁) hy₁
            have hex_match : ∃ (e'₁ : Finset V) (y'₁ : V),
                e'₁ ∈ Γ.edges ∧ verts (Fin.last q) ∈ e'₁ ∧ y'₁ ∈ e'₁ ∧ f y'₁ ≠ 0 ∧
                0 < S₀ * P * (Γ.edgeSign e'₁ * f y'₁) := by
              by_cases hpos1 : 0 < S₀ * P * S₁
              · exact ⟨e₁, y₁, he₁, hle₁, hy₁e₁, hy₁, hpos1⟩
              · have hS_neg1 : S₀ * P * S₁ < 0 :=
                  lt_of_le_of_ne (not_lt.mp hpos1) (mul_ne_zero (mul_ne_zero hS₀_ne hP_ne) hS₁_ne)
                have hsum_f := Γ.sum_edges_mul_eq_zero_of_zero hdeg hf (hv0 (Fin.last q))
                have hpos_sum : ∑ e ∈ Γ.edges.filter (verts (Fin.last q) ∈ ·),
                    ∑ y ∈ e, (S₀ * P) * (Γ.edgeSign e * f y) = 0 := by
                  have hmul_out : ∑ e ∈ Γ.edges.filter (verts (Fin.last q) ∈ ·),
                      ∑ y ∈ e, (S₀ * P) * (Γ.edgeSign e * f y) =
                      (S₀ * P) * ∑ e ∈ Γ.edges.filter (verts (Fin.last q) ∈ ·),
                        ∑ y ∈ e, Γ.edgeSign e * f y := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
                  rw [hmul_out, hsum_f, mul_zero]
                have hex_pos : ∃ e ∈ Γ.edges.filter (verts (Fin.last q) ∈ ·),
                    ∃ y ∈ e, 0 < (S₀ * P) * (Γ.edgeSign e * f y) := by
                  by_contra hno
                  push Not at hno
                  have hsum_neg : ∑ e ∈ Γ.edges.filter (verts (Fin.last q) ∈ ·),
                      ∑ y ∈ e, (S₀ * P) * (Γ.edgeSign e * f y) < 0 :=
                    Finset.sum_neg' (fun e he ↦ Finset.sum_nonpos fun y hy ↦ hno e he y hy)
                      ⟨e₁, Finset.mem_filter.mpr ⟨he₁, hle₁⟩,
                        Finset.sum_neg' (fun y hy ↦ hno e₁ (Finset.mem_filter.mpr ⟨he₁, hle₁⟩)
                          y hy) ⟨y₁, hy₁e₁, hS_neg1⟩⟩
                  linarith
                obtain ⟨e'₁, he'₁f, y'₁, hy'₁e, hpos'⟩ := hex_pos
                obtain ⟨he'₁, hv'₁⟩ := Finset.mem_filter.mp he'₁f
                exact ⟨e'₁, y'₁, he'₁, hv'₁, hy'₁e, fun h0 ↦ by simp [h0] at hpos', hpos'⟩
            obtain ⟨e'₁, y'₁, he'₁, hv'₁, hy'₁e, hy'₁, hpos'⟩ := hex_match
            have hed' := heq_bd e₀ y₀ e'₁ y'₁ he₀ h0e₀ hy₀e₀ hy₀ he'₁ hv'₁ hy'₁e hy'₁
            have hy₀₁' : y₀ ≠ y'₁ := hed'.1
            have he₀₁' : e₀ ≠ e'₁ := hed'.2.1
            have hdisj_e' : ∀ i : Fin q, edges i ≠ e₀ ∧ edges i ≠ e'₁ := fun i ↦
              ⟨fun h ↦ (hed'.2.2 i).1 h, fun h ↦ (hed'.2.2 i).2 h⟩
            have hy'₁_not : ∀ k : Fin (q + 1), verts k ≠ y'₁ := fun k hk ↦ hy'₁ (hk ▸ hv0 k)
            let q' : ℕ := q + 2
            let verts' : Fin (q' + 1) → V := fun j ↦
              if hj0 : j.1 = 0 then y₀
              else if hjl : j.1 = q + 2 then y'₁
              else verts ⟨j.1 - 1, by have hj := j.2; dsimp [q'] at hj; omega⟩
            let edges' : Fin q' → Finset V := fun i ↦
              if hi0 : i.1 = 0 then e₀
              else if hil : i.1 = q + 1 then e'₁
              else edges ⟨i.1 - 1, by have hi := i.2; dsimp [q'] at hi; omega⟩
            have hv'_0 : verts' 0 = y₀ := by simp [verts']
            have hv'_l : verts' (Fin.last q') = y'₁ := by
              simp [verts', q']
            have hinj_v' : Function.Injective verts' := by
              intro a b hab
              by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
              · exact Fin.ext (ha0.trans hb0.symm)
              · simp only [verts', ha0, hb0, ↓reduceDIte] at hab
                by_cases hbl : b.1 = q + 2
                · simp only [hbl, ↓reduceDIte] at hab; exact absurd hab hy₀₁'
                · simp only [hbl, ↓reduceDIte] at hab; exact absurd hab.symm (hy₀_not _)
              · simp only [verts', ha0, hb0, ↓reduceDIte] at hab
                by_cases hal : a.1 = q + 2
                · simp only [hal, ↓reduceDIte] at hab; exact absurd hab.symm hy₀₁'
                · simp only [hal, ↓reduceDIte] at hab; exact absurd hab (hy₀_not _)
              · simp only [verts', ha0, hb0, ↓reduceDIte] at hab
                by_cases hal : a.1 = q + 2 <;> by_cases hbl : b.1 = q + 2
                · exact Fin.ext (hal.trans hbl.symm)
                · simp only [hal, hbl, ↓reduceDIte] at hab; exact absurd hab.symm (hy'₁_not _)
                · simp only [hal, hbl, ↓reduceDIte] at hab; exact absurd hab (hy'₁_not _)
                · simp only [hal, hbl, ↓reduceDIte] at hab
                  have := congrArg Fin.val (hinj_v hab); ext; dsimp at this; omega
            have hinj_e' : Function.Injective edges' := by
              intro a b hab
              by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
              · exact Fin.ext (ha0.trans hb0.symm)
              · simp only [edges', ha0, hb0, ↓reduceDIte] at hab
                by_cases hbl : b.1 = q + 1
                · simp only [hbl, ↓reduceDIte] at hab; exact absurd hab he₀₁'
                · simp only [hbl, ↓reduceDIte] at hab; exact absurd hab.symm (hdisj_e' _).1
              · simp only [edges', ha0, hb0, ↓reduceDIte] at hab
                by_cases hal : a.1 = q + 1
                · simp only [hal, ↓reduceDIte] at hab; exact absurd hab.symm he₀₁'
                · simp only [hal, ↓reduceDIte] at hab; exact absurd hab (hdisj_e' _).1
              · simp only [edges', ha0, hb0, ↓reduceDIte] at hab
                by_cases hal : a.1 = q + 1 <;> by_cases hbl : b.1 = q + 1
                · exact Fin.ext (hal.trans hbl.symm)
                · simp only [hal, hbl, ↓reduceDIte] at hab; exact absurd hab.symm (hdisj_e' _).2
                · simp only [hal, hbl, ↓reduceDIte] at hab; exact absurd hab (hdisj_e' _).2
                · simp only [hal, hbl, ↓reduceDIte] at hab
                  have := congrArg Fin.val (hinj_e hab); ext; dsimp at this; omega
            have hedges' : ∀ i : Fin q',
                edges' i ∈ Γ.edges ∧ verts' i.castSucc ∈ edges' i ∧ verts' i.succ ∈ edges' i := by
              intro i
              by_cases hi0 : i.1 = 0
              · have hc : verts' i.castSucc = y₀ := by
                  have h0 : i.castSucc.1 = 0 := by simp [hi0]
                  simp only [verts', h0, ↓reduceDIte]
                have hs : verts' i.succ = verts 0 := by
                  have h1 : i.succ.1 ≠ 0 := by simp
                  have h2 : i.succ.1 ≠ q + 2 := by simp [hi0]
                  simp only [verts', h1, h2, ↓reduceDIte]
                  congr 1; ext; dsimp; omega
                have he' : edges' i = e₀ := by simp only [edges', hi0, ↓reduceDIte]
                rw [he', hc, hs]; exact ⟨he₀, hy₀e₀, h0e₀⟩
              · by_cases hil : i.1 = q + 1
                · have h1 : i.castSucc.1 ≠ 0 := by simp [hi0]
                  have h2 : i.castSucc.1 ≠ q + 2 := by simp [hil]
                  have hc : verts' i.castSucc = verts (Fin.last q) := by
                    simp only [verts', h1, h2, ↓reduceDIte]
                    congr 1; ext; dsimp [Fin.last]; omega
                  have h4 : i.succ.1 = q + 2 := by simp [hil]
                  have hne0 : q + 2 ≠ 0 := by omega
                  have hs : verts' i.succ = y'₁ := by simp only [verts', h4, hne0, ↓reduceDIte]
                  have hne0e : q + 1 ≠ 0 := by omega
                  have he' : edges' i = e'₁ := by simp only [edges', hil, hne0e, ↓reduceDIte]
                  rw [he', hc, hs]; exact ⟨he'₁, hv'₁, hy'₁e⟩
                · have he' : edges' i = edges ⟨i.1 - 1, by
                      have hi := i.2; dsimp [q'] at hi; omega⟩ := by
                    simp only [edges', hi0, hil, ↓reduceDIte]
                  have h1 : i.castSucc.1 ≠ 0 := by simp [hi0]
                  have h2 : i.castSucc.1 ≠ q + 2 := by
                    have hi := i.2; dsimp [q'] at hi; simp; omega
                  have hc : verts' i.castSucc = verts (⟨i.1 - 1, by
                      have hi := i.2; dsimp [q'] at hi; omega⟩ : Fin q).castSucc := by
                    simp only [verts', h1, h2, ↓reduceDIte]
                    congr 1
                  have h3 : i.succ.1 ≠ 0 := by simp
                  have h4 : i.succ.1 ≠ q + 2 := by simp [hil]
                  have hs : verts' i.succ = verts (⟨i.1 - 1, by
                      have hi := i.2; dsimp [q'] at hi; omega⟩ : Fin q).succ := by
                    simp only [verts', h3, h4, ↓reduceDIte]
                    congr 1; ext; dsimp; omega
                  rw [he', hc, hs]; exact hedges ⟨i.1 - 1, by
                    have hi := i.2; dsimp [q'] at hi; omega⟩
            have hv'_int : ∀ k : Fin (q' + 1), k ≠ 0 → k ≠ Fin.last q' → f (verts' k) = 0 := by
              intro k hk0 hkl
              have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
              have hkl' : k.1 ≠ q + 2 := fun h ↦ hkl (Fin.ext h)
              simp only [verts', hk0', hkl', ↓reduceDIte]
              exact hv0 _
            have hprod' : ∏ i : Fin q', Γ.edgeSign (edges' i) =
                Γ.edgeSign e₀ * P * Γ.edgeSign e'₁ := by
              let f_step : Fin (q + 2) → ℝ := fun i ↦ Γ.edgeSign (edges' i)
              have h1 := Fin.prod_univ_succ f_step
              have h2 := Fin.prod_univ_castSucc (fun j : Fin (q + 1) ↦ f_step j.succ)
              have hf0 : f_step 0 = Γ.edgeSign e₀ := by simp [f_step, edges']
              have hfl : f_step (Fin.last q).succ = Γ.edgeSign e'₁ := by
                have hne0 : q + 1 ≠ 0 := by omega
                have heq : (Fin.last q).succ.1 = q + 1 := by simp [Fin.last]
                simp only [f_step, edges', heq, hne0, ↓reduceDIte]
              have hmid : (∏ x : Fin q, f_step x.castSucc.succ) = P := by
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                have hj0 : j.castSucc.succ.1 ≠ 0 := Nat.succ_ne_zero _
                have hjl : j.castSucc.succ.1 ≠ q + 1 := by simp; omega
                simp only [f_step, edges', hj0, hjl, ↓reduceDIte]
                congr 2
              change ∏ i : Fin q', f_step i = _
              rw [h1, h2, hf0, hmid, hfl]
              ring
            have hszp : Γ.SimpleZeroPath f (Γ.edgeSign e₀ * P * Γ.edgeSign e'₁) y₀ y'₁ :=
              ⟨q', by dsimp [q']; omega, verts', edges', hv'_0, hv'_l, hinj_v', hinj_e',
                hedges', hv'_int, hprod'.symm⟩
            have hmul : f y₀ * (Γ.edgeSign e₀ * P * Γ.edgeSign e'₁) * f y'₁ =
                S₀ * P * (Γ.edgeSign e'₁ * f y'₁) := by dsimp [S₀]; ring
            have ha_eq' := ha_wjump hy₀ hy'₁ hszp (by linarith)
            rw [← ha_y₀, ha_eq', hc₁ e'₁ he'₁ hv'₁ y'₁ hy'₁e hy'₁]
        rw [ha_y₀, ha_y₁, hc₀₁]

private lemma zeroWalk_const_of_eigenfunction {V : Type*} (Γ : SignedHypergraph V)
    {f a : V → ℝ}
    (hchain : ∀ (q : ℕ) (verts : Fin (q + 1) → V) (edges : Fin q → Finset V),
      Function.Injective verts → Function.Injective edges →
      (∀ i : Fin q, edges i ∈ Γ.edges ∧ verts i.castSucc ∈ edges i ∧ verts i.succ ∈ edges i) →
      (∀ k : Fin (q + 1), f (verts k) = 0) →
      ∀ (e₀ : Finset V) (y₀ : V) (e₁ : Finset V) (y₁ : V),
        e₀ ∈ Γ.edges → verts 0 ∈ e₀ → y₀ ∈ e₀ → f y₀ ≠ 0 →
        e₁ ∈ Γ.edges → verts (Fin.last q) ∈ e₁ → y₁ ∈ e₁ → f y₁ ≠ 0 →
        a y₀ = a y₁) :
    ∀ (n : ℕ) (verts : Fin (n + 1) → V) (edges : Fin n → Finset V),
      (∀ i : Fin n, edges i ∈ Γ.edges ∧ verts i.castSucc ∈ edges i ∧ verts i.succ ∈ edges i) →
      (∀ k : Fin (n + 1), f (verts k) = 0) →
      ∀ (e₀ : Finset V) (y₀ : V) (e₁ : Finset V) (y₁ : V),
        e₀ ∈ Γ.edges → verts 0 ∈ e₀ → y₀ ∈ e₀ → f y₀ ≠ 0 →
        e₁ ∈ Γ.edges → verts (Fin.last n) ∈ e₁ → y₁ ∈ e₁ → f y₁ ≠ 0 →
        a y₀ = a y₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro verts edges hedges hv0 e₀ y₀ e₁ y₁ he₀ h0e₀ hy₀e₀ hy₀ he₁ hle₁ hy₁e₁ hy₁
    by_cases hinj_v : Function.Injective verts
    · by_cases hinj_e : Function.Injective edges
      · exact hchain n verts edges hinj_v hinj_e hedges hv0 e₀ y₀ e₁ y₁
          he₀ h0e₀ hy₀e₀ hy₀ he₁ hle₁ hy₁e₁ hy₁
      · rw [Function.Injective] at hinj_e
        push Not at hinj_e
        obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj_e
        wlog hij_lt : i.1 < j.1 generalizing i j
        · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hij_lt)
            (fun h ↦ hij_ne (Fin.ext h).symm))
        let n' : ℕ := n - (j.1 - i.1)
        let v' : Fin (n' + 1) → V := fun k ↦
          if k.1 ≤ i.1 then verts ⟨k.1, by omega⟩
          else verts ⟨k.1 + (j.1 - i.1), by omega⟩
        let ed' : Fin n' → Finset V := fun k ↦
          if k.1 < i.1 then edges ⟨k.1, by omega⟩
          else if k.1 = i.1 then edges j
          else edges ⟨k.1 + (j.1 - i.1), by omega⟩
        have hv'0 : v' 0 = verts 0 := by simp [v']
        have hv'l : v' (Fin.last n') = verts (Fin.last n) := by
          have h0lt : ¬ (n' ≤ i.1) := by dsimp [n']; omega
          simp only [v', Fin.val_last, h0lt, ↓reduceIte]
          congr 1; ext; dsimp [n']; omega
        refine ih n' (by omega) v' ed' ?_
          (fun k ↦ by
            by_cases hk : k.1 ≤ i.1 <;> simp only [v', hk, ↓reduceIte] <;> exact hv0 _)
          e₀ y₀ e₁ y₁ he₀ (hv'0 ▸ h0e₀) hy₀e₀ hy₀ he₁ (hv'l ▸ hle₁) hy₁e₁ hy₁
        · intro k
          by_cases hk_lt : k.1 < i.1
          · have hk1 : k.1 ≤ i.1 := hk_lt.le
            have hk2 : k.1 + 1 ≤ i.1 := hk_lt
            have he' : ed' k = edges ⟨k.1, by omega⟩ := by simp [ed', hk_lt]
            have hc' : v' k.castSucc = verts (⟨k.1, by omega⟩ : Fin n).castSucc := by
              simp [v', hk1]
            have hs' : v' k.succ = verts (⟨k.1, by omega⟩ : Fin n).succ := by
              simp [v', hk2]
            rw [he', hc', hs']; exact hedges ⟨k.1, by omega⟩
          · by_cases hk_eq : k.1 = i.1
            · have hk1 : k.1 ≤ i.1 := hk_eq.le
              have hk2 : ¬ (k.1 + 1 ≤ i.1) := by omega
              have he' : ed' k = edges j := by simp [ed', hk_eq]
              have hc' : v' k.castSucc = verts i.castSucc := by
                simp only [v', Fin.val_castSucc, hk1, ↓reduceIte]
                congr 1; ext; exact hk_eq
              have hs' : v' k.succ = verts j.succ := by
                simp only [v', Fin.val_succ, hk2, ↓reduceIte]
                congr 1; ext; dsimp; omega
              rw [he', hc', hs']
              exact ⟨(hedges j).1, hij_eq ▸ (hedges i).2.1, (hedges j).2.2⟩
            · have hk1 : ¬ (k.1 ≤ i.1) := by omega
              have hk2 : ¬ (k.1 + 1 ≤ i.1) := by omega
              have he' : ed' k = edges ⟨k.1 + (j.1 - i.1), by omega⟩ := by
                simp [ed', hk_lt, hk_eq]
              have hc' : v' k.castSucc =
                  verts (⟨k.1 + (j.1 - i.1), by omega⟩ : Fin n).castSucc := by
                simp [v', hk1]
              have hs' : v' k.succ = verts (⟨k.1 + (j.1 - i.1), by omega⟩ : Fin n).succ := by
                simp only [v', Fin.val_succ, hk2, ↓reduceIte]
                congr 1; ext; dsimp; omega
              rw [he', hc', hs']; exact hedges ⟨k.1 + (j.1 - i.1), by omega⟩
    · rw [Function.Injective] at hinj_v
      push Not at hinj_v
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj_v
      wlog hij_lt : i.1 < j.1 generalizing i j
      · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hij_lt)
          (fun h ↦ hij_ne (Fin.ext h).symm))
      let n' : ℕ := n - (j.1 - i.1)
      let v' : Fin (n' + 1) → V := fun k ↦
        if k.1 ≤ i.1 then verts ⟨k.1, by omega⟩
        else verts ⟨k.1 + (j.1 - i.1), by omega⟩
      let ed' : Fin n' → Finset V := fun k ↦
        if k.1 < i.1 then edges ⟨k.1, by omega⟩
        else edges ⟨k.1 + (j.1 - i.1), by omega⟩
      have hj_le_n : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      have hv'0 : v' 0 = verts 0 := by simp [v']
      have hv'l : v' (Fin.last n') = verts (Fin.last n) := by
        by_cases hjn : j.1 = n
        · have hn' : n' = i.1 := by dsimp [n']; omega
          have hle : n' ≤ i.1 := hn'.le
          simp only [v', Fin.val_last, hle, ↓reduceIte]
          have hj_eq : j = Fin.last n := Fin.ext hjn
          have hi_eq : (⟨n', by omega⟩ : Fin (n + 1)) = i := Fin.ext hn'
          rw [hi_eq, hij_eq, hj_eq]
        · have h0lt : ¬ (n' ≤ i.1) := by dsimp [n']; omega
          simp only [v', Fin.val_last, h0lt, ↓reduceIte]
          congr 1; ext; dsimp [n']; omega
      refine ih n' (by omega) v' ed' ?_
        (fun k ↦ by
          by_cases hk : k.1 ≤ i.1 <;> simp only [v', hk, ↓reduceIte] <;> exact hv0 _)
        e₀ y₀ e₁ y₁ he₀ (hv'0 ▸ h0e₀) hy₀e₀ hy₀ he₁ (hv'l ▸ hle₁) hy₁e₁ hy₁
      · intro k
        by_cases hk_lt : k.1 < i.1
        · have hk1 : k.1 ≤ i.1 := hk_lt.le
          have hk2 : k.1 + 1 ≤ i.1 := hk_lt
          have he' : ed' k = edges ⟨k.1, by omega⟩ := by simp [ed', hk_lt]
          have hc' : v' k.castSucc = verts (⟨k.1, by omega⟩ : Fin n).castSucc := by
            simp [v', hk1]
          have hs' : v' k.succ = verts (⟨k.1, by omega⟩ : Fin n).succ := by
            simp [v', hk2]
          rw [he', hc', hs']; exact hedges ⟨k.1, by omega⟩
        · by_cases hk_eq : k.1 = i.1
          · have hk1 : k.1 ≤ i.1 := hk_eq.le
            have hk2 : ¬ (k.1 + 1 ≤ i.1) := by omega
            have he' : ed' k = edges ⟨k.1 + (j.1 - i.1), by omega⟩ := by
              simp [ed', hk_lt]
            have hc' : v' k.castSucc = verts i := by
              simp only [v', Fin.val_castSucc, hk1, ↓reduceIte]
              congr 1; ext; exact hk_eq
            have hc'' : verts j = verts (⟨k.1 + (j.1 - i.1), by omega⟩ : Fin n).castSucc := by
              congr 1; ext; dsimp; omega
            have hs' : v' k.succ = verts (⟨k.1 + (j.1 - i.1), by omega⟩ : Fin n).succ := by
              simp only [v', Fin.val_succ, hk2, ↓reduceIte]
              congr 1; ext; dsimp; omega
            rw [he', hc', hij_eq, hc'', hs']
            exact hedges ⟨k.1 + (j.1 - i.1), by omega⟩
          · have hk1 : ¬ (k.1 ≤ i.1) := by omega
            have hk2 : ¬ (k.1 + 1 ≤ i.1) := by omega
            have he' : ed' k = edges ⟨k.1 + (j.1 - i.1), by omega⟩ := by
              simp [ed', hk_lt]
            have hc' : v' k.castSucc = verts (⟨k.1 + (j.1 - i.1), by omega⟩ : Fin n).castSucc := by
              simp [v', hk1]
            have hs' : v' k.succ = verts (⟨k.1 + (j.1 - i.1), by omega⟩ : Fin n).succ := by
              simp only [v', Fin.val_succ, hk2, ↓reduceIte]
              congr 1; ext; dsimp; omega
            rw [he', hc', hs']; exact hedges ⟨k.1 + (j.1 - i.1), by omega⟩

end UniqueContinuationHelpers

section UniqueContinuation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Component-wise unique continuation (Lemma 4.4 without global connectedness): if `f` and
`g` (which vanishes on `f = 0` and equals `coeff D * f` on `supportSet f ∩ D`) are
`μ`-eigenfunctions of `Γ.normLaplacian`, then `coeff D₁ = coeff D₂` for any two weak nodal domains
`D₁, D₂` lying in the same connected component of `Γ`. -/
theorem weakDomain_const_of_vertReachable (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v)
    {f : V → ℝ} {μ : ℝ} (hf : Γ.normLaplacian *ᵥ f = μ • f)
    (coeff : Γ.weakDomains f → ℝ) {g : V → ℝ}
    (hg0 : ∀ v : V, f v = 0 → g v = 0)
    (hg_val : ∀ (D : Γ.weakDomains f) {v : V}, v ∈ D.1 → f v ≠ 0 → g v = coeff D * f v)
    (hg_eig : Γ.normLaplacian *ᵥ g = μ • g) :
    ∀ {D₁ D₂ : Γ.weakDomains f} {x y : V},
      x ∈ D₁.1 → y ∈ D₂.1 → Γ.toHypergraph.VertReachable x y → coeff D₁ = coeff D₂ := by
  classical
  let a : V → ℝ := fun v ↦
    if h : ∃ D : Γ.weakDomains f, v ∈ D.1 ∧ f v ≠ 0 then coeff h.choose else 0
  have ha_eq : ∀ (D : Γ.weakDomains f) {v : V}, v ∈ D.1 → f v ≠ 0 → a v = coeff D := by
    intro D v hv hfv
    have hex : ∃ D' : Γ.weakDomains f, v ∈ D'.1 ∧ f v ≠ 0 := ⟨D, hv, hfv⟩
    simp only [a, hex, ↓reduceDIte]
    have hD' := hex.choose_spec.1
    have heq : hex.choose = D := by
      obtain ⟨u₁, hu₁, huD₁⟩ := hex.choose.2
      obtain ⟨u₂, -, huD₂⟩ := D.2
      have h1 : v ∈ Γ.weakCoreOf f u₁ := (mem_weakDomainOf_of_ne_zero hfv).mp (huD₁ ▸ hD')
      have h2 : v ∈ Γ.weakCoreOf f u₂ := (mem_weakDomainOf_of_ne_zero hfv).mp (huD₂ ▸ hv)
      exact Subtype.ext (huD₁.symm.trans (((weakDomainOf_eq_iff hu₁).mpr
        (h1.trans h2.symm)).trans huD₂))
    rw [heq]
  have hg_eq_af : g = fun v ↦ a v * f v := by
    ext v
    by_cases hfv : f v = 0
    · rw [hg0 v hfv, hfv, mul_zero]
    · have hex : ∃ D' : Γ.weakDomains f, v ∈ D'.1 :=
        ⟨⟨Γ.weakDomainOf f v, Γ.weakDomainOf_mem_weakDomains hfv⟩,
          ⟨v, WPath.refl hfv, Or.inl ⟨rfl, hfv⟩⟩⟩
      rw [hg_val hex.choose hex.choose_spec hfv, ha_eq hex.choose hex.choose_spec hfv]
  have hconst_pos : ∀ e ∈ Γ.edges, ∀ x ∈ e, ∀ y ∈ e,
      0 < Γ.edgeSign e * f x * f y → a x = a y := fun e he x hx y hy hpos ↦ by
    have hfx : f x ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    have hfy : f y ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    have hx' : x ∈ Γ.weakDomainOf f x := ⟨x, WPath.refl hfx, Or.inl ⟨rfl, hfx⟩⟩
    have hy' : y ∈ Γ.weakDomainOf f x :=
      ⟨y, (SPath.of_sAdj ⟨e, he, hx, hy, by linarith⟩).wPath, Or.inl ⟨rfl, hfy⟩⟩
    have hDx : Γ.weakDomainOf f x ∈ Γ.weakDomains f := Γ.weakDomainOf_mem_weakDomains hfx
    rw [ha_eq ⟨_, hDx⟩ hx' hfx, ha_eq ⟨_, hDx⟩ hy' hfy]
  have hedge_zero := Γ.edge_coeff_sq_zero_of_eigenfunction hdeg hf hg_eig hg_eq_af hconst_pos
  have ha_wjump : ∀ {y₁ y₂ : V} {s : ℝ},
      f y₁ ≠ 0 → f y₂ ≠ 0 → Γ.SimpleZeroPath f s y₁ y₂ → 0 < f y₁ * s * f y₂ →
      a y₁ = a y₂ := fun {y₁ y₂ s} hy₁ hy₂ hszp hpos ↦ by
    have hwpath : Γ.WPath f y₁ y₂ := ⟨hy₁, hy₂, .single ⟨s, hszp, hpos⟩⟩
    have hD₁ : Γ.weakDomainOf f y₁ ∈ Γ.weakDomains f := Γ.weakDomainOf_mem_weakDomains hy₁
    have hy₁_mem : y₁ ∈ Γ.weakDomainOf f y₁ := ⟨y₁, WPath.refl hy₁, Or.inl ⟨rfl, hy₁⟩⟩
    have hy₂_mem : y₂ ∈ Γ.weakDomainOf f y₁ := ⟨y₂, hwpath, Or.inl ⟨rfl, hy₂⟩⟩
    rw [ha_eq ⟨_, hD₁⟩ hy₁_mem hy₁, ha_eq ⟨_, hD₁⟩ hy₂_mem hy₂]
  have hbd : ∀ x : V, f x = 0 → (∃ e ∈ Γ.edges, x ∈ e ∧ ∃ y ∈ e, f y ≠ 0) →
      ∃ c : ℝ, ∀ e ∈ Γ.edges, x ∈ e → ∀ y ∈ e, f y ≠ 0 → a y = c :=
    fun _ hx0 hx_bd ↦ Γ.boundary_const_of_eigenfunction hdeg hf hg_eig hg0 hg_eq_af
      hedge_zero ha_wjump hx0 hx_bd
  have hchain := Γ.zeroChain_const_of_eigenfunction hdeg hf hbd ha_wjump
  have hwalk := zeroWalk_const_of_eigenfunction Γ hchain
  have hadj_eq : ∀ D₁ D₂ : Γ.weakDomains f, (Γ.weakDomainGraph f).Adj D₁ D₂ →
      coeff D₁ = coeff D₂ := by
    intro D₁ D₂ ⟨hne, x₀, hx₀D₁, y₀, hy₀D₂, e₀, he₀, hx₀e, hy₀e⟩
    have hne_set : D₁.1 ≠ D₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨u₁, hu₁, huD₁⟩ := D₁.2
    obtain ⟨u₂, -, huD₂⟩ := D₂.2
    have hbd_of_zero : ∀ {D : Γ.weakDomains f} {x : V}, x ∈ D.1 → f x = 0 →
        ∃ (q : ℕ) (verts : Fin (q + 1) → V) (edges : Fin q → Finset V),
          Function.Injective verts ∧ Function.Injective edges ∧
          (∀ i : Fin q, edges i ∈ Γ.edges ∧ verts i.castSucc ∈ edges i ∧ verts i.succ ∈ edges i) ∧
          (∀ k : Fin (q + 1), f (verts k) = 0) ∧
          verts 0 = x ∧ ∃ (e : Finset V) (w : V),
            e ∈ Γ.edges ∧ verts (Fin.last q) ∈ e ∧ w ∈ e ∧ f w ≠ 0 ∧ w ∈ D.1 := by
      intro D x hxD hx0
      obtain ⟨u, hu, huD⟩ := D.2
      obtain ⟨w, hw, hr⟩ := huD ▸ hxD
      rcases hr with ⟨rfl, hwnz⟩ | ⟨-, hwnz, s, hszp⟩
      · exact absurd hx0 hwnz
      · obtain ⟨q, hq, verts, edges, hv0, hvl, hinj_v, hinj_e, hedges, hint, -⟩ := hszp
        let q' : ℕ := q - 1
        let verts' : Fin (q' + 1) → V := fun j ↦ verts ⟨j.1, by omega⟩
        let edges' : Fin q' → Finset V := fun i ↦ edges ⟨i.1, by omega⟩
        have hv_zero : ∀ k : Fin (q' + 1), f (verts' k) = 0 := fun k ↦ by
          by_cases hk0 : k.1 = 0
          · have hk' : (⟨k.1, by omega⟩ : Fin (q + 1)) = 0 := Fin.ext hk0
            simpa [verts', hk', hv0] using hx0
          · exact hint ⟨k.1, by omega⟩ (Fin.ne_of_val_ne hk0) (Fin.ne_of_val_ne (by dsimp; omega))
        refine ⟨q', verts', edges',
          (fun a b hab ↦ by have := congrArg Fin.val (hinj_v hab); ext; dsimp at this; omega),
          (fun a b hab ↦ by have := congrArg Fin.val (hinj_e hab); ext; dsimp at this; omega),
          (fun i ↦ hedges ⟨i.1, by omega⟩), hv_zero, hv0, edges ⟨q - 1, by omega⟩, w,
          (hedges ⟨q - 1, by omega⟩).1, ?_, ?_, hwnz, ?_⟩
        · have := (hedges ⟨q - 1, by omega⟩).2.1
          simpa [verts', Fin.last] using this
        · have hsucc : (⟨q - 1, by omega⟩ : Fin q).succ = Fin.last q := by ext; dsimp; omega
          simpa [hsucc, hvl] using (hedges ⟨q - 1, by omega⟩).2.2
        · exact huD ▸ ⟨w, hw, Or.inl ⟨rfl, hwnz⟩⟩
    by_cases hfx : f x₀ = 0 <;> by_cases hfy : f y₀ = 0
    · obtain ⟨q₁, v₁, ed₁, _, _, hed₁, hv0₁, hv0_eq₁, eb₁, w₁, heb₁, hvlast₁, hw₁e,
        hw₁nz, hw₁D⟩ := hbd_of_zero hx₀D₁ hfx
      obtain ⟨q₂, v₂, ed₂, _, _, hed₂, hv0₂, hv0_eq₂, eb₂, w₂, heb₂, hvlast₂, hw₂e,
        hw₂nz, hw₂D⟩ := hbd_of_zero hy₀D₂ hfy
      let n : ℕ := q₁ + 1 + q₂
      let v_rev : Fin (q₁ + 1) → V := v₁ ∘ Fin.rev
      let ed_rev : Fin q₁ → Finset V := ed₁ ∘ Fin.rev
      let vs : Fin (n + 1) → V := fun k ↦
        if hk : k.1 ≤ q₁ then v_rev ⟨k.1, by omega⟩
        else v₂ ⟨k.1 - (q₁ + 1), by omega⟩
      let eds : Fin n → Finset V := fun i ↦
        if hi1 : i.1 < q₁ then ed_rev ⟨i.1, hi1⟩
        else if hi2 : i.1 = q₁ then e₀
        else ed₂ ⟨i.1 - (q₁ + 1), by omega⟩
      have hvs0 : vs 0 = v_rev 0 := by simp [vs]
      have hvsl : vs (Fin.last n) = v₂ (Fin.last q₂) := by
        have hnot : ¬ (n ≤ q₁) := by simp [n]; omega
        simp only [vs, Fin.val_last, hnot, ↓reduceDIte]
        congr 1; ext; simp [n]
      have hc_eq : a w₁ = a w₂ := by
        refine hwalk n vs eds ?_
          (fun k ↦ by
            by_cases hk : k.1 ≤ q₁
            · simp only [vs, hk, ↓reduceDIte]; exact hv0₁ _
            · simp only [vs, hk, ↓reduceDIte]; exact hv0₂ _)
          eb₁ w₁ eb₂ w₂ heb₁ (by rw [hvs0]; simpa [v_rev, Fin.rev_zero] using hvlast₁) hw₁e hw₁nz
          heb₂ (hvsl ▸ hvlast₂) hw₂e hw₂nz
        · intro i
          by_cases hi1 : i.1 < q₁
          · have hc : i.castSucc.1 ≤ q₁ := by simp; omega
            have hs : i.succ.1 ≤ q₁ := by simp; omega
            have he' : eds i = ed_rev ⟨i.1, hi1⟩ := by simp [eds, hi1]
            have hc' : vs i.castSucc = v_rev ⟨i.1, by omega⟩ := by
              simp only [vs, hc, ↓reduceDIte]; rfl
            have hs' : vs i.succ = v_rev ⟨i.1 + 1, by omega⟩ := by
              simp only [vs, hs, ↓reduceDIte]; rfl
            rw [he', hc', hs']
            obtain ⟨he1, h1, h2⟩ := hed₁ (Fin.rev ⟨i.1, hi1⟩)
            have hc2 : v_rev ⟨i.1, by omega⟩ = v₁ (Fin.rev ⟨i.1, hi1⟩).succ := by
              change v₁ (Fin.rev ⟨i.1, by omega⟩) = v₁ (Fin.rev ⟨i.1, hi1⟩).succ
              congr 1; ext; simp [Fin.rev]; omega
            have hs1 : v_rev ⟨i.1 + 1, by omega⟩ = v₁ (Fin.rev ⟨i.1, hi1⟩).castSucc := by
              change v₁ (Fin.rev ⟨i.1 + 1, by omega⟩) = v₁ (Fin.rev ⟨i.1, hi1⟩).castSucc
              congr 1; ext; simp [Fin.rev]
            rw [hc2, hs1]
            exact ⟨he1, h2, h1⟩
          · by_cases hi2 : i.1 = q₁
            · have hc : i.castSucc.1 ≤ q₁ := by simp [hi2]
              have hs : ¬ (i.succ.1 ≤ q₁) := by simp [hi2]
              have he' : eds i = e₀ := by simp [eds, hi2]
              have hc' : vs i.castSucc = v_rev ⟨i.1, by omega⟩ := by
                simp only [vs, hc, ↓reduceDIte]; rfl
              have hs' : vs i.succ = v₂ ⟨i.1 + 1 - (q₁ + 1), by omega⟩ := by
                simp only [vs, hs, ↓reduceDIte]; rfl
              have hv_l : v_rev ⟨i.1, by omega⟩ = x₀ := by
                have hlast : (⟨i.1, by omega⟩ : Fin (q₁ + 1)) = Fin.last q₁ := Fin.ext hi2
                rw [hlast]; change v₁ (Fin.rev (Fin.last q₁)) = x₀; rw [Fin.rev_last, hv0_eq₁]
              have hv_0 : v₂ ⟨i.1 + 1 - (q₁ + 1), by omega⟩ = y₀ := by
                have hzero : (⟨i.1 + 1 - (q₁ + 1), by omega⟩ : Fin (q₂ + 1)) = 0 := by
                  ext; simp [hi2]
                rw [hzero, hv0_eq₂]
              rw [he', hc', hs', hv_l, hv_0]
              exact ⟨he₀, hx₀e, hy₀e⟩
            · have hc : ¬ (i.castSucc.1 ≤ q₁) := by simp; omega
              have hs : ¬ (i.succ.1 ≤ q₁) := by simp; omega
              have he' : eds i = ed₂ ⟨i.1 - (q₁ + 1), by omega⟩ := by simp [eds, hi1, hi2]
              have hc' : vs i.castSucc = v₂ (⟨i.1 - (q₁ + 1), by omega⟩ : Fin q₂).castSucc := by
                simp only [vs, hc, ↓reduceDIte]; rfl
              have hs' : vs i.succ = v₂ (⟨i.1 - (q₁ + 1), by omega⟩ : Fin q₂).succ := by
                simp only [vs, hs, ↓reduceDIte]
                congr 1; ext; dsimp; omega
              rw [he', hc', hs']; exact hed₂ ⟨i.1 - (q₁ + 1), by omega⟩
      rwa [ha_eq D₁ hw₁D hw₁nz, ha_eq D₂ hw₂D hw₂nz] at hc_eq
    · obtain ⟨q₁, v₁, ed₁, injv₁, inje₁, hed₁, hv0₁, hv0_eq₁, eb₁, w₁, heb₁, hvlast₁, hw₁e,
        hw₁nz, hw₁D⟩ := hbd_of_zero hx₀D₁ hfx
      have hc_eq : a w₁ = a y₀ := by
        let v_rev : Fin (q₁ + 1) → V := v₁ ∘ Fin.rev
        let ed_rev : Fin q₁ → Finset V := ed₁ ∘ Fin.rev
        have hed_rev : ∀ i : Fin q₁,
            ed_rev i ∈ Γ.edges ∧ v_rev i.castSucc ∈ ed_rev i ∧ v_rev i.succ ∈ ed_rev i := by
          intro i; obtain ⟨he', h1, h2⟩ := hed₁ (Fin.rev i)
          have hcs : Fin.rev i.castSucc = (Fin.rev i).succ := by ext; dsimp [Fin.rev]; omega
          have hsc : Fin.rev i.succ = (Fin.rev i).castSucc := by ext; dsimp [Fin.rev]; omega
          exact ⟨he', by simp only [v_rev, Function.comp_apply, hcs]; exact h2,
            by simp only [v_rev, Function.comp_apply, hsc]; exact h1⟩
        exact hchain q₁ v_rev ed_rev (injv₁.comp Fin.rev_injective)
          (inje₁.comp Fin.rev_injective) hed_rev (fun k ↦ hv0₁ (Fin.rev k))
          eb₁ w₁ e₀ y₀ heb₁ (by simpa [v_rev, Fin.rev_zero] using hvlast₁) hw₁e hw₁nz
          he₀ (by simpa [v_rev, Fin.rev_last, hv0_eq₁] using hx₀e) hy₀e hfy
      rwa [ha_eq D₁ hw₁D hw₁nz, ha_eq D₂ hy₀D₂ hfy] at hc_eq
    · obtain ⟨q₂, v₂, ed₂, injv₂, inje₂, hed₂, hv0₂, hv0_eq₂, eb₂, w₂, heb₂, hvlast₂, hw₂e,
        hw₂nz, hw₂D⟩ := hbd_of_zero hy₀D₂ hfy
      have hc_eq : a x₀ = a w₂ :=
        hchain q₂ v₂ ed₂ injv₂ inje₂ hed₂ hv0₂ e₀ x₀ eb₂ w₂
          he₀ (hv0_eq₂.symm ▸ hy₀e) hx₀e hfx heb₂ hvlast₂ hw₂e hw₂nz
      rwa [ha_eq D₁ hx₀D₁ hfx, ha_eq D₂ hw₂D hw₂nz] at hc_eq
    · have hneg : Γ.edgeSign e₀ * f x₀ * f y₀ < 0 := by
        by_contra hge
        have hpos : 0 < Γ.edgeSign e₀ * f x₀ * f y₀ :=
          lt_of_le_of_ne (not_lt.mp hge)
            (mul_ne_zero (mul_ne_zero (Γ.edgeSign_ne_zero he₀) hfx) hfy).symm
        have hs : Γ.SAdj f x₀ y₀ := ⟨e₀, he₀, hx₀e, hy₀e, by linarith⟩
        have h1 : x₀ ∈ Γ.weakCoreOf f u₁ := (mem_weakDomainOf_of_ne_zero hfx).mp (huD₁ ▸ hx₀D₁)
        have h2 : y₀ ∈ Γ.weakCoreOf f u₂ := (mem_weakDomainOf_of_ne_zero hfy).mp (huD₂ ▸ hy₀D₂)
        exact hne_set (huD₁.symm.trans (((weakDomainOf_eq_iff hu₁).mpr
          ((h1.trans (SPath.of_sAdj hs).wPath).trans h2.symm)).trans huD₂))
      have hz := hedge_zero e₀ he₀ x₀ hx₀e y₀ hy₀e
      have hsq : (a x₀ - a y₀) ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hneg.ne
      have ha_eq' : a x₀ = a y₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rwa [ha_eq D₁ hx₀D₁ hfx, ha_eq D₂ hy₀D₂ hfy] at ha_eq'
  intro D₁ D₂ x y hx hy hxy
  obtain ⟨w⟩ := Γ.weakDomainGraph_reachable_of_vertReachable hx hy hxy
  suffices ∀ {A B : Γ.weakDomains f}, (Γ.weakDomainGraph f).Walk A B → coeff A = coeff B from
    this w
  intro A B p
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih

/-- **Lemma 4.4 (Discrete unique continuation)**: Let `Γ` be a connected signed hypergraph with
positive vertex degrees, let `f` be an eigenfunction of `L = Γ.normLaplacian` for eigenvalue `μ`,
and let `{Dᵢ}` be its weak nodal domains. If `g = ∑_{D} a_D (f |_{D})` is also a `μ`-eigenfunction
of `L`, then all coefficients `a_D` are equal. -/
theorem weakDomain_const_of_isEigenfunction (Γ : SignedHypergraph V)
    (hconn : Γ.IsConnected) (hdeg : ∀ v : V, 0 < Γ.degree v)
    {f : V → ℝ} {μ : ℝ} (hf : Γ.normLaplacian *ᵥ f = μ • f)
    (coeff : Γ.weakDomains f → ℝ) {g : V → ℝ}
    (hg0 : ∀ v : V, f v = 0 → g v = 0)
    (hg_val : ∀ (D : Γ.weakDomains f) {v : V}, v ∈ D.1 → f v ≠ 0 → g v = coeff D * f v)
    (hg_eig : Γ.normLaplacian *ᵥ g = μ • g) :
    ∀ D₁ D₂ : Γ.weakDomains f, coeff D₁ = coeff D₂ := by
  intro D₁ D₂
  obtain ⟨x, hx⟩ := nonempty_of_mem_weakDomains D₁.2
  obtain ⟨y, hy⟩ := nonempty_of_mem_weakDomains D₂.2
  exact weakDomain_const_of_vertReachable Γ hdeg hf coeff hg0 hg_val hg_eig hx hy
    (hconn.2 (by simp) (by simp))

end UniqueContinuation

end SignedHypergraph

end Papers.arxiv_2207_02664
