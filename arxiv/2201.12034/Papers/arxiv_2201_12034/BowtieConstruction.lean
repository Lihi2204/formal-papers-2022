module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CliqueShadow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Bowtie Hypergraph Construction, Symmetries, and Eigenequations

Defines the `t`-pleated generalized bowtie `3`-uniform hypergraph `B_t` (`bowtie t`) from Section 4
of Clark, Thomaz, and Stephen, *"On the Effect of Data Dimensionality on Eigenvector Centrality"*
(`arXiv:2201.12034v1`), establishes its `3`-uniformity and connectivity for all `t : ℕ`, derives
orbit invariances under vertex automorphisms, and proves the five-orbit polynomial eigenequations
for `B_t` and Perron equations for its clique-shadow `∂* B_t`, under standard Lean axioms.

## Main declarations

- **Combinatorial & spectral helpers**: `ncard_triple_eq_three`, `prod_triple`, `sum_triple`,
  `prod_erase_fst`, `prod_erase_snd`, `prod_erase_thd`, `sum_erase_fst`, `sum_erase_snd`,
  `sum_erase_thd`, `sum_triple_edgeFinset`, `sum_inc_of_mem_iff`, `eigenvec_eq_of_swap`,
  `spectralRankSet_eq_pair_iff`, `spectralRankSet_eq_singleton_of_pair_iff`,
  `le_spectralRadius_three_of_nonneg`, `shadowSpectralRadius_le_of_mulVec_le`.
- **Generalized bowtie `B_t`**: `BowtieVert`, `bowtie`, `bowtie_def`, `bowtie_vertexSet`,
  `mem_edgeSet_bowtie_iff`, `bowtie_isUniform`, `bowtie_isConnected`, `bowtie_sum_vertices`,
  `bowtieCenterEdge`, `bowtieRightEdge`, `bowtieLeftEdge`, `bowtie_sum_edgeFinset`.
- **Orbit symmetries & eigenequations**: `principalEigenvec_bowtie_rightHub`,
  `principalEigenvec_bowtie_rightPleat`, `principalEigenvec_bowtie_leftPleat`,
  `shadowPrincipalVec_bowtie_rightHub`, `shadowPrincipalVec_bowtie_rightPleat`,
  `shadowPrincipalVec_bowtie_leftPleat`, `bowtie_hypergraph_eigenequations`,
  `bowtie_shadow_eigenequations`.

## Source correspondence

Corresponds to the definition of `B_t` and the orbit reduction in Section  of
`main.tex` (`arXiv:2201.12034v1`).

## Formalization Notes

None in this construction module (see `Papers.arxiv-2201.12034.BowtieErrata` for the union-index
discrepancy in the displayed formula for `B_t`).
-/

@[expose] public section

open scoped Finset Matrix Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 1: Combinatorial, spectral-rank, and variational helpers -/

section BowtieHelpers

lemma ncard_triple_eq_three {V : Type*} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set V).Finite ∧ ({a, b, c} : Set V).ncard = 3 :=
  ⟨Set.toFinite _, by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]⟩

lemma prod_triple {V : Type*} [DecidableEq V] (φ : V → ℝ) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ v ∈ ({a, b, c} : Finset V), φ v = φ a * φ b * φ c := by
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]

lemma sum_triple {V : Type*} [DecidableEq V] (φ : V → ℝ) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ v ∈ ({a, b, c} : Finset V), φ v = φ a + φ b + φ c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma erase_triple_fst {V : Type*} [DecidableEq V]
    {u a b : V} (hua : u ≠ a) (hub : u ≠ b) :
    ({u, a, b} : Finset V).erase u = ({a, b} : Finset V) := by
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, rfl | rfl | rfl⟩ <;> [exact (hx rfl).elim; exact Or.inl rfl; exact Or.inr rfl]
  · rintro (rfl | rfl) <;>
      [exact ⟨hua.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hub.symm, Or.inr (Or.inr rfl)⟩]

lemma prod_erase_fst {V : Type*} [DecidableEq V]
    {u a b : V} (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) (f : V → ℝ) :
    (∏ v ∈ ({u, a, b} : Finset V).erase u, f v) = f a * f b := by
  rw [erase_triple_fst hua hub, Finset.prod_pair hab]

lemma prod_erase_snd {V : Type*} [DecidableEq V]
    {a u b : V} (hau : a ≠ u) (hub : u ≠ b) (hab : a ≠ b) (f : V → ℝ) :
    (∏ v ∈ ({a, u, b} : Finset V).erase u, f v) = f a * f b := by
  rw [Finset.insert_comm a u {b}]; exact prod_erase_fst hau.symm hub hab f

lemma prod_erase_thd {V : Type*} [DecidableEq V]
    {a b u : V} (hau : a ≠ u) (hbu : b ≠ u) (hab : a ≠ b) (f : V → ℝ) :
    (∏ v ∈ ({a, b, u} : Finset V).erase u, f v) = f a * f b := by
  rw [Finset.pair_comm b u, Finset.insert_comm a u {b}]
  exact prod_erase_fst hau.symm hbu.symm hab f

lemma sum_erase_fst {V : Type*} [DecidableEq V]
    {u a b : V} (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) (f : V → ℝ) :
    (∑ v ∈ ({u, a, b} : Finset V).erase u, f v) = f a + f b := by
  rw [erase_triple_fst hua hub, Finset.sum_pair hab]

lemma sum_erase_snd {V : Type*} [DecidableEq V]
    {a u b : V} (hau : a ≠ u) (hub : u ≠ b) (hab : a ≠ b) (f : V → ℝ) :
    (∑ v ∈ ({a, u, b} : Finset V).erase u, f v) = f a + f b := by
  rw [Finset.insert_comm a u {b}]; exact sum_erase_fst hau.symm hub hab f

lemma sum_erase_thd {V : Type*} [DecidableEq V]
    {a b u : V} (hau : a ≠ u) (hbu : b ≠ u) (hab : a ≠ b) (f : V → ℝ) :
    (∑ v ∈ ({a, b, u} : Finset V).erase u, f v) = f a + f b := by
  rw [Finset.pair_comm b u, Finset.insert_comm a u {b}]
  exact sum_erase_fst hau.symm hbu.symm hab f

lemma sum_triple_edgeFinset {V : Type*} [Fintype V]
    {I J : Type*} [Fintype I] [Fintype J]
    (H : Hypergraph V) (e₀ : Finset V) (eR : I → Finset V) (eL : J → Finset V)
    (hedges : ∀ e : Set V, e ∈ E(H) ↔
      e = (e₀ : Set V) ∨ (∃ i, e = (eR i : Set V)) ∨ (∃ j, e = (eL j : Set V)))
    (hinjR : Function.Injective eR) (hinjL : Function.Injective eL)
    (hdisj : ∀ i j, eR i ≠ eL j) (hneR : ∀ i, e₀ ≠ eR i) (hneL : ∀ j, e₀ ≠ eL j)
    (f : Finset V → ℝ) :
    ∑ e ∈ H.edgeFinset, f e = f e₀ + (∑ i : I, f (eR i)) + (∑ j : J, f (eL j)) := by
  classical
  have hset : H.edgeFinset = insert e₀ ((Finset.univ.image eR) ∪ (Finset.univ.image eL)) := by
    ext e; simp only [Hypergraph.mem_edgeFinset, hedges, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, ← Finset.coe_inj, eq_comm]
  have hd : Disjoint (Finset.univ.image eR) (Finset.univ.image eL) := by
    rw [Finset.disjoint_left]; rintro e heR heL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp heR; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp heL
    exact hdisj i j hj.symm
  have hn : e₀ ∉ (Finset.univ.image eR) ∪ (Finset.univ.image eL) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨fun ⟨i, hi⟩ ↦ hneR i hi.symm, fun ⟨j, hj⟩ ↦ hneL j hj.symm⟩
  rw [hset, Finset.sum_insert hn, Finset.sum_union hd,
    Finset.sum_image (fun i₁ _ i₂ _ h ↦ hinjR h), Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinjL h)]
  ring

lemma sum_inc_of_mem_iff {V : Type*} [Fintype V]
    {I J : Type*} [Fintype I] [Fintype J]
    (H : Hypergraph V) (e₀ : Finset V) (eR : I → Finset V) (eL : J → Finset V)
    (hsum : ∀ f : Finset V → ℝ,
      ∑ e ∈ H.edgeFinset, f e = f e₀ + (∑ i : I, f (eR i)) + (∑ j : J, f (eL j)))
    {u : V} {c₀ : Prop} [Decidable c₀] (hc₀ : u ∈ e₀ ↔ c₀)
    {cR : I → Prop} [∀ i, Decidable (cR i)] (hcR : ∀ i, u ∈ eR i ↔ cR i)
    {cL : J → Prop} [∀ j, Decidable (cL j)] (hcL : ∀ j, u ∈ eL j ↔ cL j)
    (g : Finset V → ℝ) :
    ∑ e ∈ H.incEdgeFinset u, g e =
      (if c₀ then g e₀ else 0) +
      (∑ i : I, if cR i then g (eR i) else 0) +
      (∑ j : J, if cL j then g (eL j) else 0) := by
  rw [Hypergraph.incEdgeFinset_def, Finset.sum_filter, hsum]; simp only [hc₀, hcR, hcL]

private lemma cooccurrenceMatrix_perm_eq {V : Type*} (H : Hypergraph V) (σ : Equiv.Perm V)
    (hσ : ∀ e : Set V, σ '' e ∈ E(H) ↔ e ∈ E(H)) (u v : V) :
    H.cooccurrenceMatrix (σ u) (σ v) = H.cooccurrenceMatrix u v := by
  by_cases huv : u = v
  · subst huv; rw [H.cooccurrenceMatrix_apply_self, H.cooccurrenceMatrix_apply_self]
  · rw [H.cooccurrenceMatrix_apply_of_ne (fun h ↦ huv (σ.injective h)),
      H.cooccurrenceMatrix_apply_of_ne huv]
    congr 1
    refine Set.ncard_congr (fun e _ ↦ σ.symm '' e)
      (fun e he ↦ ⟨(hσ (σ.symm '' e)).mp (by simpa using he.1),
        ⟨σ u, he.2.1, by simp⟩, ⟨σ v, he.2.2, by simp⟩⟩)
      (fun _ _ _ _ h ↦ Set.image_injective.mpr σ.symm.injective h)
      (fun e' he' ↦ ⟨σ '' e',
        ⟨(hσ e').mpr he'.1, Set.mem_image_of_mem σ he'.2.1, Set.mem_image_of_mem σ he'.2.2⟩,
        by simp⟩)

lemma eigenvec_eq_of_swap {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (H : Hypergraph V) (hV : V(H) = Set.univ) (hU : H.IsUniform 3) (hConn : H.IsConnected)
    (x y : V) (h : ∀ e ∈ E(H), Equiv.swap x y '' e ∈ E(H)) :
    H.principalEigenvec 3 x = H.principalEigenvec 3 y ∧
      H.shadowPrincipalVec x = H.shadowPrincipalVec y := by
  have hiff : ∀ e : Set V, Equiv.swap x y '' e ∈ E(H) ↔ e ∈ E(H) :=
    fun e ↦ ⟨fun he ↦ by simpa [Set.image_image] using h _ he, h e⟩
  exact ⟨by simpa using (H.principalEigenvec_comp_perm (by omega) hV hU hConn
      (Equiv.swap x y) hiff x).symm,
    by simpa using (H.shadowPrincipalVec_comp_perm hV hConn
      (Equiv.swap x y) (cooccurrenceMatrix_perm_eq H (Equiv.swap x y) hiff) x).symm⟩

lemma spectralRankSet_eq_pair_iff {V : Type*} [Fintype V] [DecidableEq V] (w : V → ℝ)
    {u₀ u₁ u₂ : V} (hu₂₀ : u₂ ≠ u₀) (hu₂₁ : u₂ ≠ u₁) (heq : w u₀ = w u₁)
    (hlt : ∀ v : V, v ≠ u₀ → v ≠ u₁ → v ≠ u₂ → w v < w u₂) :
    Hypergraph.spectralRankSet w 1 = {u₀, u₁} ↔ w u₂ < w u₀ := by
  classical
  constructor
  · intro hs
    have hle : w u₂ ≤ w u₀ :=
      (Hypergraph.mem_spectralRankSet_one_iff w u₀).mp (hs ▸ Finset.mem_insert_self u₀ {u₁}) u₂
    by_contra hlt20; have heq20 : w u₂ = w u₀ := le_antisymm hle (le_of_not_gt hlt20)
    have hu₂_mem : u₂ ∈ Hypergraph.spectralRankSet w 1 := by
      rw [Hypergraph.mem_spectralRankSet_one_iff]; intro v
      rcases eq_or_ne v u₀ with rfl | hv0; · exact heq20.symm.le
      rcases eq_or_ne v u₁ with rfl | hv1; · exact (heq.symm.trans heq20.symm).le
      rcases eq_or_ne v u₂ with rfl | hv2; · exact le_rfl
      exact (hlt v hv0 hv1 hv2).le
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hu₂_mem
    rcases hu₂_mem with h | h <;> [exact hu₂₀ h; exact hu₂₁ h]
  · intro h20
    ext v; simp only [Hypergraph.mem_spectralRankSet_one_iff]
    constructor
    · intro hv; by_contra hnot
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rcases eq_or_ne v u₂ with rfl | hv2
      · exact (not_lt_of_ge (hv u₀)) h20
      · exact (not_lt_of_ge (hv u₀)) ((hlt v hnot.1 hnot.2 hv2).trans h20)
    · intro hv y
      have hmax : ∀ z : V, w z ≤ w u₀ := fun z ↦ by
        rcases eq_or_ne z u₀ with rfl | hz0; · exact le_rfl
        rcases eq_or_ne z u₁ with rfl | hz1; · exact heq.symm.le
        rcases eq_or_ne z u₂ with rfl | hz2; · exact h20.le
        exact ((hlt z hz0 hz1 hz2).trans h20).le
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> [exact hmax y; exact (hmax y).trans_eq heq]

lemma spectralRankSet_eq_singleton_of_pair_iff {V : Type*} [Fintype V]
    (w : V → ℝ) {u₀ u₁ u₂ : V} (hu₁₀ : u₁ ≠ u₀) (heq : w u₁ = w u₂)
    (hlt : ∀ v : V, v ≠ u₀ → v ≠ u₁ → v ≠ u₂ → w v < w u₀) :
    Hypergraph.spectralRankSet w 1 = {u₀} ↔ w u₁ < w u₀ := by
  classical
  constructor
  · intro hs
    have hle : w u₁ ≤ w u₀ :=
      (Hypergraph.mem_spectralRankSet_one_iff w u₀).mp (hs ▸ Finset.mem_singleton_self u₀) u₁
    by_contra hlt10; have heq10 : w u₁ = w u₀ := le_antisymm hle (le_of_not_gt hlt10)
    have hu₁_mem : u₁ ∈ Hypergraph.spectralRankSet w 1 := by
      rw [Hypergraph.mem_spectralRankSet_one_iff]; intro v
      rcases eq_or_ne v u₀ with rfl | hv0; · exact heq10.symm.le
      rcases eq_or_ne v u₁ with rfl | hv1; · exact le_rfl
      rcases eq_or_ne v u₂ with rfl | hv2; · exact heq.symm.le
      exact ((hlt v hv0 hv1 hv2).trans_eq heq10.symm).le
    rw [hs, Finset.mem_singleton] at hu₁_mem; exact hu₁₀ hu₁_mem
  · intro h10
    ext v; simp only [Hypergraph.mem_spectralRankSet_one_iff, Finset.mem_singleton]
    constructor
    · intro hv; by_contra hv0
      rcases eq_or_ne v u₁ with rfl | hv1; · exact (not_lt_of_ge (hv u₀)) h10
      rcases eq_or_ne v u₂ with rfl | hv2; · exact (not_lt_of_ge (hv u₀)) (heq ▸ h10)
      exact (not_lt_of_ge (hv u₀)) (hlt v hv0 hv1 hv2)
    · intro hvu y; rw [hvu]
      rcases eq_or_ne y u₀ with rfl | hy0; · exact le_rfl
      rcases eq_or_ne y u₁ with rfl | hy1; · exact h10.le
      rcases eq_or_ne y u₂ with rfl | hy2; · exact (heq ▸ h10).le
      exact (hlt y hy0 hy1 hy2).le

lemma le_spectralRadius_three_of_nonneg {V : Type*} [Fintype V] [Nonempty V]
    {H : Hypergraph V} (hU : H.IsUniform 3) (z : V → ℝ) (hz : ∀ u, 0 ≤ z u)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ u : V, z u ^ 3 = S) :
    (3 * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, z v) / S ≤ H.spectralRadius 3 := by
  let c : ℝ := S ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hS _
  have hc_cube : c ^ 3 = S := by rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]; norm_num
  let u : V → ℝ := fun v ↦ z v / c
  have hu_sph : u ∈ Hypermatrix.unitSphereNonneg 3 V :=
    ⟨fun v ↦ div_nonneg (hz v) hc_pos.le,
      by simp only [u, div_pow, hc_cube, ← Finset.sum_div, hsum, div_self hS.ne']⟩
  have hmax := (H.isGreatest_eval_adjTensor_of_isConnected (by omega : 2 ≤ 3) hU).2
    ⟨u, hu_sph, rfl⟩
  have heval : ((3 : ℕ) : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, u v =
      (3 * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, z v) / S := by
    have hprod : ∀ e ∈ H.edgeFinset, ∏ v ∈ e, u v = (∏ v ∈ e, z v) / S := fun e he ↦ by
      simp only [u, Finset.prod_div_distrib, Finset.prod_const,
        hU.card_eq_of_mem_edgeFinset he, hc_cube]
    rw [Finset.sum_congr rfl hprod, ← Finset.sum_div, mul_div_assoc']; norm_num
  exact heval ▸ hmax

lemma shadowSpectralRadius_le_of_mulVec_le {V : Type*} [Fintype V] [Nontrivial V]
    (H : Hypergraph V) (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (v : V → ℝ) (hv : ∀ u, 0 < v u) (μ : ℝ)
    (hMv : ∀ u, (H.cooccurrenceMatrix *ᵥ v) u ≤ μ * v u) :
    H.shadowSpectralRadius ≤ μ := by
  set x : V → ℝ := H.shadowPrincipalVec; set lam : ℝ := H.shadowSpectralRadius
  have hx_pos : ∀ u : V, 0 < x u := H.shadowPrincipalVec_pos hV hConn
  have hdot_pos : 0 < x ⬝ᵥ v :=
    Finset.sum_pos (fun u _ ↦ mul_pos (hx_pos u) (hv u)) Finset.univ_nonempty
  have hsym_dot : (H.cooccurrenceMatrix *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (H.cooccurrenceMatrix *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [H.cooccurrenceMatrix_isSymm.apply i j]; ring
  have h1 : lam * (x ⬝ᵥ v) = x ⬝ᵥ (H.cooccurrenceMatrix *ᵥ v) := by
    rw [← hsym_dot, H.cooccurrenceMatrix_mulVec_shadowPrincipalVec hV hConn,
      smul_dotProduct, smul_eq_mul]
  have h2 : x ⬝ᵥ (H.cooccurrenceMatrix *ᵥ v) ≤ μ * (x ⬝ᵥ v) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    calc x u * (H.cooccurrenceMatrix *ᵥ v) u
        ≤ x u * (μ * v u) := mul_le_mul_of_nonneg_left (hMv u) (hx_pos u).le
      _ = μ * (x u * v u) := by ring
  exact le_of_mul_le_mul_right (h1 ▸ h2) hdot_pos

end BowtieHelpers

/-! ### Section 2: The `t`-pleated generalized bowtie `bowtie t` -/

section BowtieDef

/-- Vertex type of the `t`-pleated generalized bowtie `3`-graph `B_t`, consisting of the center
`c`, two right hubs `r₁, r₂`, `t` right pleats `r₃, …, r_{t+2}`, one left hub `ℓ₁`, and `t + 1`
left pleats `ℓ₂, …, ℓ_{t+2}`. -/
inductive BowtieVert (t : ℕ) : Type
  | center
  | rightHub : Fin 2 → BowtieVert t
  | rightPleat : Fin t → BowtieVert t
  | leftHub
  | leftPleat : Fin (t + 1) → BowtieVert t
  deriving DecidableEq, Fintype

instance instNontrivialBowtieVert (t : ℕ) : Nontrivial (BowtieVert t) :=
  ⟨⟨.center, .leftHub, fun h ↦ by cases h⟩⟩

/-- The `t`-pleated generalized bowtie `3`-uniform hypergraph `B_t` on `BowtieVert t`. -/
def bowtie (t : ℕ) : Hypergraph (BowtieVert t) where
  vertexSet := Set.univ
  edgeSet :=
    {e | e = {.center, .rightHub 0, .rightHub 1} ∨
      (∃ i : Fin t, e = {.rightHub 0, .rightHub 1, .rightPleat i}) ∨
      (∃ j : Fin (t + 1), e = {.center, .leftHub, .leftPleat j})}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma bowtie_def (t : ℕ) :
    bowtie t =
      { vertexSet := Set.univ
        edgeSet :=
          {e | e = {.center, .rightHub 0, .rightHub 1} ∨
            (∃ i : Fin t, e = {.rightHub 0, .rightHub 1, .rightPleat i}) ∨
            (∃ j : Fin (t + 1), e = {.center, .leftHub, .leftPleat j})}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem bowtie_vertexSet (t : ℕ) : (bowtie t).vertexSet = Set.univ := rfl

@[simp, grind =] theorem mem_edgeSet_bowtie_iff (t : ℕ) (e : Set (BowtieVert t)) :
    e ∈ (bowtie t).edgeSet ↔
      e = {.center, .rightHub 0, .rightHub 1} ∨
      (∃ i : Fin t, e = {.rightHub 0, .rightHub 1, .rightPleat i}) ∨
      (∃ j : Fin (t + 1), e = {.center, .leftHub, .leftPleat j}) := Iff.rfl

/-- Every `t`-pleated bowtie `bowtie t` is `3`-uniform for all `t : ℕ`. -/
theorem bowtie_isUniform (t : ℕ) : (bowtie t).IsUniform 3 := by
  intro e he; rw [mem_edgeSet_bowtie_iff] at he
  rcases he with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ncard_triple_eq_three (by simp) (by simp)
      (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h))
  · exact ncard_triple_eq_three (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h))
      (by simp) (by simp)
  · exact ncard_triple_eq_three (by simp) (by simp) (by simp)

/-- Every `t`-pleated bowtie `bowtie t` is connected for all `t : ℕ`. -/
theorem bowtie_isConnected (t : ℕ) : (bowtie t).IsConnected := by
  rw [Hypergraph.isConnected_iff_exists_walk]
  refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  have hto : ∀ w : BowtieVert t, Nonempty ((bowtie t).Walk w .center) := fun w ↦ by
    cases w with
    | center => exact ⟨Hypergraph.Walk.nil (Set.mem_univ (BowtieVert.center : BowtieVert t))⟩
    | rightHub k =>
      rcases k with ⟨_ | _ | k, hk⟩
      · exact ⟨Hypergraph.Walk.single (H := bowtie t)
          ({.center, .rightHub 0, .rightHub 1} : Set (BowtieVert t))
          (Or.inl rfl) (by simp) (by simp) (by simp)⟩
      · exact ⟨Hypergraph.Walk.single (H := bowtie t)
          ({.center, .rightHub 0, .rightHub 1} : Set (BowtieVert t))
          (Or.inl rfl) (by simp) (by simp) (by simp)⟩
      · omega
    | rightPleat i =>
      exact ⟨Hypergraph.Walk.cons (v := .rightHub 0)
        ({.rightHub 0, .rightHub 1, .rightPleat i} : Set (BowtieVert t))
        (Or.inr (Or.inl ⟨i, rfl⟩)) (by simp) (by simp) (by simp)
        (Hypergraph.Walk.single (H := bowtie t)
          ({.center, .rightHub 0, .rightHub 1} : Set (BowtieVert t))
          (Or.inl rfl) (by simp) (by simp) (by simp))⟩
    | leftHub =>
      exact ⟨Hypergraph.Walk.single (H := bowtie t)
        ({.center, .leftHub, .leftPleat ⟨0, Nat.succ_pos t⟩} : Set (BowtieVert t))
        (Or.inr (Or.inr ⟨⟨0, Nat.succ_pos t⟩, rfl⟩)) (by simp) (by simp) (by simp)⟩
    | leftPleat j =>
      exact ⟨Hypergraph.Walk.single (H := bowtie t)
        ({.center, .leftHub, .leftPleat j} : Set (BowtieVert t))
        (Or.inr (Or.inr ⟨j, rfl⟩)) (by simp) (by simp) (by simp)⟩
  obtain ⟨wu⟩ := hto u; obtain ⟨wv⟩ := hto v; exact ⟨wu.append wv.reverse⟩

private abbrev bowtieVertEquiv (t : ℕ) :
    BowtieVert t ≃ Unit ⊕ Fin 2 ⊕ Fin t ⊕ Unit ⊕ Fin (t + 1) where
  toFun
    | .center => Sum.inl () | .rightHub k => Sum.inr (Sum.inl k)
    | .rightPleat i => Sum.inr (Sum.inr (Sum.inl i))
    | .leftHub => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .leftPleat j => Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))
  invFun
    | Sum.inl () => .center | Sum.inr (Sum.inl k) => .rightHub k
    | Sum.inr (Sum.inr (Sum.inl i)) => .rightPleat i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .leftHub
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => .leftPleat j
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | k | i | ⟨⟩ | j <;> rfl

lemma bowtie_sum_vertices (t : ℕ) (f : BowtieVert t → ℝ) :
    ∑ v : BowtieVert t, f v =
      f .center + (f (.rightHub 0) + f (.rightHub 1)) +
        (∑ i : Fin t, f (.rightPleat i)) + f .leftHub +
        (∑ j : Fin (t + 1), f (.leftPleat j)) := by
  rw [Fintype.sum_equiv (bowtieVertEquiv t) f (fun s ↦ f ((bowtieVertEquiv t).symm s))
    (fun x ↦ congrArg f ((bowtieVertEquiv t).symm_apply_apply x).symm)]
  dsimp only [Equiv.symm]
  simp only [Equiv.coe_fn_mk, Fintype.sum_sum_type, Fintype.sum_subsingleton _ (), Fin.sum_univ_two]
  ring

/-- Central triangle `{c, r₁, r₂}` of `bowtie t`. -/
def bowtieCenterEdge (t : ℕ) : Finset (BowtieVert t) :=
  {.center, .rightHub 0, .rightHub 1}

lemma bowtieCenterEdge_def (t : ℕ) :
    bowtieCenterEdge t = {.center, .rightHub 0, .rightHub 1} := rfl

/-- `i`-th right-wing triangle `{r₁, r₂, r_{i+3}}` of `bowtie t`. -/
def bowtieRightEdge (t : ℕ) (i : Fin t) : Finset (BowtieVert t) :=
  {.rightHub 0, .rightHub 1, .rightPleat i}

lemma bowtieRightEdge_def (t : ℕ) (i : Fin t) :
    bowtieRightEdge t i = {.rightHub 0, .rightHub 1, .rightPleat i} := rfl

/-- `j`-th left-wing triangle `{c, ℓ₁, ℓ_{j+2}}` of `bowtie t`. -/
def bowtieLeftEdge (t : ℕ) (j : Fin (t + 1)) : Finset (BowtieVert t) :=
  {.center, .leftHub, .leftPleat j}

lemma bowtieLeftEdge_def (t : ℕ) (j : Fin (t + 1)) :
    bowtieLeftEdge t j = {.center, .leftHub, .leftPleat j} := rfl

lemma bowtie_sum_edgeFinset (t : ℕ) (f : Finset (BowtieVert t) → ℝ) :
    ∑ e ∈ (bowtie t).edgeFinset, f e =
      f (bowtieCenterEdge t) + (∑ i : Fin t, f (bowtieRightEdge t i)) +
        (∑ j : Fin (t + 1), f (bowtieLeftEdge t j)) :=
  sum_triple_edgeFinset (bowtie t) (bowtieCenterEdge t) (bowtieRightEdge t) (bowtieLeftEdge t)
    (fun e ↦ by simp only [mem_edgeSet_bowtie_iff, bowtieCenterEdge, bowtieRightEdge,
      bowtieLeftEdge, Finset.coe_insert, Finset.coe_singleton])
    (fun i₁ i₂ h ↦ by simpa [bowtieRightEdge] using
      (h ▸ by simp [bowtieRightEdge] : BowtieVert.rightPleat i₁ ∈ bowtieRightEdge t i₂))
    (fun j₁ j₂ h ↦ by simpa [bowtieLeftEdge] using
      (h ▸ by simp [bowtieLeftEdge] : BowtieVert.leftPleat j₁ ∈ bowtieLeftEdge t j₂))
    (fun i j h ↦ by simpa [bowtieRightEdge] using
      (h ▸ by simp [bowtieLeftEdge] : (BowtieVert.leftHub : BowtieVert t) ∈ bowtieRightEdge t i))
    (fun i h ↦ by simpa [bowtieRightEdge] using
      (h.symm ▸ by simp [bowtieCenterEdge] :
        (BowtieVert.center : BowtieVert t) ∈ bowtieRightEdge t i))
    (fun j h ↦ by simpa [bowtieCenterEdge] using
      (h ▸ by simp [bowtieLeftEdge] : (BowtieVert.leftHub : BowtieVert t) ∈ bowtieCenterEdge t)) f

private lemma bowtie_inc_center_eq (t : ℕ) (g : Finset (BowtieVert t) → ℝ) :
    ∑ e ∈ (bowtie t).incEdgeFinset .center, g e =
      g (bowtieCenterEdge t) + ∑ j : Fin (t + 1), g (bowtieLeftEdge t j) := by
  simpa using sum_inc_of_mem_iff (bowtie t) _ _ _ (bowtie_sum_edgeFinset t)
    (c₀ := True) (by simp [bowtieCenterEdge])
    (cR := fun _ ↦ False) (fun i ↦ by simp [bowtieRightEdge])
    (cL := fun _ ↦ True) (fun j ↦ by simp [bowtieLeftEdge]) g

private lemma bowtie_inc_rightHub0_eq (t : ℕ) (g : Finset (BowtieVert t) → ℝ) :
    ∑ e ∈ (bowtie t).incEdgeFinset (.rightHub 0), g e =
      g (bowtieCenterEdge t) + ∑ i : Fin t, g (bowtieRightEdge t i) := by
  simpa using sum_inc_of_mem_iff (bowtie t) _ _ _ (bowtie_sum_edgeFinset t)
    (c₀ := True) (by simp [bowtieCenterEdge])
    (cR := fun _ ↦ True) (fun i ↦ by simp [bowtieRightEdge])
    (cL := fun _ ↦ False) (fun j ↦ by simp [bowtieLeftEdge]) g

private lemma bowtie_inc_rightPleat_eq (t : ℕ) (i₀ : Fin t) (g : Finset (BowtieVert t) → ℝ) :
    ∑ e ∈ (bowtie t).incEdgeFinset (.rightPleat i₀), g e = g (bowtieRightEdge t i₀) := by
  simpa using sum_inc_of_mem_iff (bowtie t) _ _ _ (bowtie_sum_edgeFinset t)
    (c₀ := False) (by simp [bowtieCenterEdge])
    (cR := fun i ↦ i = i₀) (fun i ↦ by simp [bowtieRightEdge, eq_comm])
    (cL := fun _ ↦ False) (fun j ↦ by simp [bowtieLeftEdge]) g

private lemma bowtie_inc_leftHub_eq (t : ℕ) (g : Finset (BowtieVert t) → ℝ) :
    ∑ e ∈ (bowtie t).incEdgeFinset .leftHub, g e = ∑ j : Fin (t + 1), g (bowtieLeftEdge t j) := by
  simpa using sum_inc_of_mem_iff (bowtie t) _ _ _ (bowtie_sum_edgeFinset t)
    (c₀ := False) (by simp [bowtieCenterEdge])
    (cR := fun _ ↦ False) (fun i ↦ by simp [bowtieRightEdge])
    (cL := fun _ ↦ True) (fun j ↦ by simp [bowtieLeftEdge]) g

private lemma bowtie_inc_leftPleat_eq (t : ℕ) (j₀ : Fin (t + 1)) (g : Finset (BowtieVert t) → ℝ) :
    ∑ e ∈ (bowtie t).incEdgeFinset (.leftPleat j₀), g e = g (bowtieLeftEdge t j₀) := by
  simpa using sum_inc_of_mem_iff (bowtie t) _ _ _ (bowtie_sum_edgeFinset t)
    (c₀ := False) (by simp [bowtieCenterEdge])
    (cR := fun _ ↦ False) (fun i ↦ by simp [bowtieRightEdge])
    (cL := fun j ↦ j = j₀) (fun j ↦ by simp [bowtieLeftEdge, eq_comm]) g

end BowtieDef

/-! ### Section 3: Automorphism symmetries and eigenequations of `bowtie t` -/

section BowtieSymmetriesAndEquations

private lemma bowtie_rightHub_swap_and_shadow (t : ℕ) :
    (bowtie t).principalEigenvec 3 (.rightHub 0) =
      (bowtie t).principalEigenvec 3 (.rightHub 1) ∧
    (bowtie t).shadowPrincipalVec (.rightHub 0) =
      (bowtie t).shadowPrincipalVec (.rightHub 1) := by
  refine eigenvec_eq_of_swap (bowtie t) rfl (bowtie_isUniform t) (bowtie_isConnected t)
    (.rightHub 0) (.rightHub 1) fun e he ↦ ?_
  rw [mem_edgeSet_bowtie_iff] at he ⊢
  rcases he with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (by simp [Equiv.swap_apply_of_ne_of_ne, Set.pair_comm])
  · exact Or.inr (Or.inl ⟨i, by simp [Equiv.swap_apply_of_ne_of_ne, Set.insert_comm]⟩)
  · exact Or.inr (Or.inr ⟨j, by simp [Equiv.swap_apply_of_ne_of_ne]⟩)

private lemma bowtie_rightPleat_swap_and_shadow (t : ℕ) (i₁ i₂ : Fin t) :
    (bowtie t).principalEigenvec 3 (.rightPleat i₁) =
      (bowtie t).principalEigenvec 3 (.rightPleat i₂) ∧
    (bowtie t).shadowPrincipalVec (.rightPleat i₁) =
      (bowtie t).shadowPrincipalVec (.rightPleat i₂) := by
  refine eigenvec_eq_of_swap (bowtie t) rfl (bowtie_isUniform t) (bowtie_isConnected t)
    (.rightPleat i₁) (.rightPleat i₂) fun e he ↦ ?_
  rw [mem_edgeSet_bowtie_iff] at he ⊢
  rcases he with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (by simp [Equiv.swap_apply_of_ne_of_ne])
  · refine Or.inr (Or.inl ?_)
    rcases eq_or_ne i i₁ with rfl | hi1; · exact ⟨i₂, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    rcases eq_or_ne i i₂ with rfl | hi2; · exact ⟨i₁, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    exact ⟨i, by simp [Equiv.swap_apply_of_ne_of_ne, hi1, hi2]⟩
  · exact Or.inr (Or.inr ⟨j, by simp [Equiv.swap_apply_of_ne_of_ne]⟩)

private lemma bowtie_leftPleat_swap_and_shadow (t : ℕ) (j₁ j₂ : Fin (t + 1)) :
    (bowtie t).principalEigenvec 3 (.leftPleat j₁) =
      (bowtie t).principalEigenvec 3 (.leftPleat j₂) ∧
    (bowtie t).shadowPrincipalVec (.leftPleat j₁) =
      (bowtie t).shadowPrincipalVec (.leftPleat j₂) := by
  refine eigenvec_eq_of_swap (bowtie t) rfl (bowtie_isUniform t) (bowtie_isConnected t)
    (.leftPleat j₁) (.leftPleat j₂) fun e he ↦ ?_
  rw [mem_edgeSet_bowtie_iff] at he ⊢
  rcases he with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (by simp [Equiv.swap_apply_of_ne_of_ne])
  · exact Or.inr (Or.inl ⟨i, by simp [Equiv.swap_apply_of_ne_of_ne]⟩)
  · refine Or.inr (Or.inr ?_)
    rcases eq_or_ne j j₁ with rfl | hj1; · exact ⟨j₂, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    rcases eq_or_ne j j₂ with rfl | hj2; · exact ⟨j₁, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    exact ⟨j, by simp [Equiv.swap_apply_of_ne_of_ne, hj1, hj2]⟩

/-- Automorphism symmetry of the principal hypergraph eigenvector on the right hubs
of `bowtie t`. -/
theorem principalEigenvec_bowtie_rightHub (t : ℕ) :
    (bowtie t).principalEigenvec 3 (.rightHub 0) =
      (bowtie t).principalEigenvec 3 (.rightHub 1) :=
  (bowtie_rightHub_swap_and_shadow t).1

/-- Automorphism symmetry of the principal hypergraph eigenvector on the right pleats
of `bowtie t`. -/
theorem principalEigenvec_bowtie_rightPleat (t : ℕ) (i₁ i₂ : Fin t) :
    (bowtie t).principalEigenvec 3 (.rightPleat i₁) =
      (bowtie t).principalEigenvec 3 (.rightPleat i₂) :=
  (bowtie_rightPleat_swap_and_shadow t i₁ i₂).1

/-- Automorphism symmetry of the principal hypergraph eigenvector on the left pleats
of `bowtie t`. -/
theorem principalEigenvec_bowtie_leftPleat (t : ℕ) (j₁ j₂ : Fin (t + 1)) :
    (bowtie t).principalEigenvec 3 (.leftPleat j₁) =
      (bowtie t).principalEigenvec 3 (.leftPleat j₂) :=
  (bowtie_leftPleat_swap_and_shadow t j₁ j₂).1

/-- Automorphism symmetry of the clique-shadow principal eigenvector on the right hubs
of `bowtie t`. -/
theorem shadowPrincipalVec_bowtie_rightHub (t : ℕ) :
    (bowtie t).shadowPrincipalVec (.rightHub 0) =
      (bowtie t).shadowPrincipalVec (.rightHub 1) :=
  (bowtie_rightHub_swap_and_shadow t).2

/-- Automorphism symmetry of the clique-shadow principal eigenvector on the right pleats
of `bowtie t`. -/
theorem shadowPrincipalVec_bowtie_rightPleat (t : ℕ) (i₁ i₂ : Fin t) :
    (bowtie t).shadowPrincipalVec (.rightPleat i₁) =
      (bowtie t).shadowPrincipalVec (.rightPleat i₂) :=
  (bowtie_rightPleat_swap_and_shadow t i₁ i₂).2

/-- Automorphism symmetry of the clique-shadow principal eigenvector on the left pleats
of `bowtie t`. -/
theorem shadowPrincipalVec_bowtie_leftPleat (t : ℕ) (j₁ j₂ : Fin (t + 1)) :
    (bowtie t).shadowPrincipalVec (.leftPleat j₁) =
      (bowtie t).shadowPrincipalVec (.leftPleat j₂) :=
  (bowtie_leftPleat_swap_and_shadow t j₁ j₂).2

/-- The five hypergraph principal eigenequations of `bowtie t` (`1 ≤ t`). -/
theorem bowtie_hypergraph_eigenequations {t : ℕ} (ht : 1 ≤ t) :
    let y := (bowtie t).principalEigenvec 3
    let ρ := (bowtie t).spectralRadius 3
    let α := y .center
    let β := y (.rightHub 0)
    let γ := y (.rightPleat ⟨0, ht⟩)
    let δ := y .leftHub
    let ε := y (.leftPleat ⟨0, Nat.succ_pos t⟩)
    ρ * α ^ 2 = β ^ 2 + (t + 1 : ℝ) * δ * ε ∧
    ρ * β ^ 2 = α * β + (t : ℝ) * β * γ ∧
    ρ * γ ^ 2 = β ^ 2 ∧
    ρ * δ ^ 2 = (t + 1 : ℝ) * α * ε ∧
    ρ * ε ^ 2 = α * δ := by
  intro y ρ α β γ δ ε
  have hU := bowtie_isUniform t
  have h01 : (BowtieVert.rightHub 0 : BowtieVert t) ≠ .rightHub 1 :=
    fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h)
  have hr1 : y (.rightHub 1) = β := (principalEigenvec_bowtie_rightHub t).symm
  have hrp : ∀ i : Fin t, y (.rightPleat i) = γ :=
    fun i ↦ principalEigenvec_bowtie_rightPleat t i ⟨0, ht⟩
  have hlp : ∀ j : Fin (t + 1), y (.leftPleat j) = ε :=
    fun j ↦ principalEigenvec_bowtie_leftPleat t j ⟨0, Nat.succ_pos t⟩
  have hdec : (fun a b : BowtieVert t ↦ Classical.propDecidable (a = b)) =
      instDecidableEqBowtieVert := Subsingleton.elim _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (bowtie t).spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3) hU .center
    rw [hdec] at h
    rw [bowtie_inc_center_eq, bowtieCenterEdge, prod_erase_fst (by simp) (by simp) h01] at h
    have hL : ∀ j : Fin (t + 1),
        (∏ v ∈ (bowtieLeftEdge t j).erase .center,
          (bowtie t).principalEigenvec 3 v) = δ * ε := fun j ↦ by
      rw [bowtieLeftEdge, prod_erase_fst (by simp) (by simp) (by simp)]
      exact congrArg (δ * ·) (hlp j)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    change ρ * α ^ 2 = y (.rightHub 0) * y (.rightHub 1) + ((t : ℝ) + 1) * (δ * ε) at h
    rw [hr1] at h; linarith [show β * β = β ^ 2 by ring]
  · have h :=
      (bowtie t).spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3) hU (.rightHub 0)
    rw [hdec] at h
    rw [bowtie_inc_rightHub0_eq, bowtieCenterEdge, prod_erase_snd (by simp) h01 (by simp)] at h
    have hR : ∀ i : Fin t,
        (∏ v ∈ (bowtieRightEdge t i).erase (.rightHub 0),
          (bowtie t).principalEigenvec 3 v) = β * γ := fun i ↦ by
      rw [bowtieRightEdge, prod_erase_fst h01 (by simp) (by simp)]
      exact congrArg₂ (· * ·) hr1 (hrp i)
    simp only [hR, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    change ρ * β ^ 2 = α * y (.rightHub 1) + (t : ℝ) * (β * γ) at h; rw [hr1] at h; linarith
  · have h := (bowtie t).spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3)
      hU (.rightPleat ⟨0, ht⟩)
    rw [hdec] at h
    rw [bowtie_inc_rightPleat_eq, bowtieRightEdge, prod_erase_thd (by simp) (by simp) h01] at h
    change ρ * γ ^ 2 = y (.rightHub 0) * y (.rightHub 1) at h
    rw [hr1] at h; linarith [show β * β = β ^ 2 by ring]
  · have h := (bowtie t).spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3) hU .leftHub
    rw [hdec] at h
    rw [bowtie_inc_leftHub_eq] at h
    have hL : ∀ j : Fin (t + 1),
        (∏ v ∈ (bowtieLeftEdge t j).erase .leftHub,
          (bowtie t).principalEigenvec 3 v) = α * ε := fun j ↦ by
      rw [bowtieLeftEdge, prod_erase_snd (by simp) (by simp) (by simp)]
      exact congrArg (α * ·) (hlp j)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    change ρ * δ ^ 2 = ((t : ℝ) + 1) * (α * ε) at h; linarith
  · have h := (bowtie t).spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3)
      hU (.leftPleat ⟨0, Nat.succ_pos t⟩)
    rw [hdec] at h
    rw [bowtie_inc_leftPleat_eq, bowtieLeftEdge,
      prod_erase_thd (by simp) (by simp) (by simp)] at h
    exact h

/-- The five clique-shadow Perron eigenequations of `∂* (bowtie t)` (`1 ≤ t`). -/
theorem bowtie_shadow_eigenequations {t : ℕ} (ht : 1 ≤ t) :
    let x := (bowtie t).shadowPrincipalVec
    let lam := (bowtie t).shadowSpectralRadius
    let a := x .center
    let b := x (.rightHub 0)
    let c := x (.rightPleat ⟨0, ht⟩)
    let d := x .leftHub
    let e := x (.leftPleat ⟨0, Nat.succ_pos t⟩)
    lam * a = 2 * b + (t + 1 : ℝ) * (d + e) ∧
    lam * b = a + (t + 1 : ℝ) * b + (t : ℝ) * c ∧
    lam * c = 2 * b ∧
    lam * d = (t + 1 : ℝ) * (a + e) ∧
    lam * e = a + d := by
  intro x lam a b c d e
  have hConn := bowtie_isConnected t
  have heig := (bowtie t).cooccurrenceMatrix_mulVec_shadowPrincipalVec rfl hConn
  have h01 : (BowtieVert.rightHub 0 : BowtieVert t) ≠ .rightHub 1 :=
    fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h)
  have hdec : (fun a b : BowtieVert t ↦ Classical.propDecidable (a = b)) =
      instDecidableEqBowtieVert := Subsingleton.elim _ _
  have hr1 : x (.rightHub 1) = b := (shadowPrincipalVec_bowtie_rightHub t).symm
  have hrp : ∀ i : Fin t, x (.rightPleat i) = c :=
    fun i ↦ shadowPrincipalVec_bowtie_rightPleat t i ⟨0, ht⟩
  have hlp : ∀ j : Fin (t + 1), x (.leftPleat j) = e :=
    fun j ↦ shadowPrincipalVec_bowtie_leftPleat t j ⟨0, Nat.succ_pos t⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (congrFun heig .center).symm
    rw [Pi.smul_apply, smul_eq_mul, (bowtie t).cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [bowtie_inc_center_eq, bowtieCenterEdge, sum_erase_fst (by simp) (by simp) h01] at h
    have hL : ∀ j : Fin (t + 1),
        (∑ v ∈ (bowtieLeftEdge t j).erase .center,
          (bowtie t).shadowPrincipalVec v) = d + e := fun j ↦ by
      rw [bowtieLeftEdge, sum_erase_fst (by simp) (by simp) (by simp)]
      exact congrArg (d + ·) (hlp j)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    change lam * a = (x (.rightHub 0) + x (.rightHub 1)) + ((t : ℝ) + 1) * (d + e) at h
    rw [hr1] at h; linarith
  · have h := (congrFun heig (.rightHub 0)).symm
    rw [Pi.smul_apply, smul_eq_mul, (bowtie t).cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [bowtie_inc_rightHub0_eq, bowtieCenterEdge, sum_erase_snd (by simp) h01 (by simp)] at h
    have hR : ∀ i : Fin t,
        (∑ v ∈ (bowtieRightEdge t i).erase (.rightHub 0),
          (bowtie t).shadowPrincipalVec v) = b + c := fun i ↦ by
      rw [bowtieRightEdge, sum_erase_fst h01 (by simp) (by simp)]
      exact congrArg₂ (· + ·) hr1 (hrp i)
    simp only [hR, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    change lam * b = (a + x (.rightHub 1)) + (t : ℝ) * (b + c) at h; rw [hr1] at h; linarith
  · have h := (congrFun heig (.rightPleat ⟨0, ht⟩)).symm
    rw [Pi.smul_apply, smul_eq_mul, (bowtie t).cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [bowtie_inc_rightPleat_eq, bowtieRightEdge, sum_erase_thd (by simp) (by simp) h01] at h
    change lam * c = x (.rightHub 0) + x (.rightHub 1) at h; rw [hr1] at h; linarith
  · have h := (congrFun heig .leftHub).symm
    rw [Pi.smul_apply, smul_eq_mul, (bowtie t).cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [bowtie_inc_leftHub_eq] at h
    have hL : ∀ j : Fin (t + 1),
        (∑ v ∈ (bowtieLeftEdge t j).erase .leftHub,
          (bowtie t).shadowPrincipalVec v) = a + e := fun j ↦ by
      rw [bowtieLeftEdge, sum_erase_snd (by simp) (by simp) (by simp)]
      exact congrArg (a + ·) (hlp j)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    change lam * d = ((t : ℝ) + 1) * (a + e) at h; linarith
  · have h := (congrFun heig (.leftPleat ⟨0, Nat.succ_pos t⟩)).symm
    rw [Pi.smul_apply, smul_eq_mul, (bowtie t).cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [bowtie_inc_leftPleat_eq, bowtieLeftEdge, sum_erase_thd (by simp) (by simp) (by simp)] at h
    exact h

end BowtieSymmetriesAndEquations

end Papers.arxiv_2201_12034
