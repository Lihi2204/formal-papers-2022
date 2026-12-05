module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Ni, Lele Liu, Liying Kang, "Spectral
   Turán-Type Problems on Cancellative Hypergraphs", arXiv:2207.03271,
   https://arxiv.org/abs/2207.03271, DOI: https://doi.org/10.37236/12345. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03271.CasePEqOne
public import Papers.arxiv_2207_03271.CasePEqThree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Turán Theorem for $p > 3$, Link Equalization, and Main Theorem

This module completes the formalization of Zhenyu Ni, Lele Liu, and Liying Kang,
*"Spectral Turán-Type Problems on Cancellative Hypergraphs"*, `arXiv:2207.03271`
(`main.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Spectral Turán theorem for $p > 3$**: `thm_p_gt_three`, proved by combining Nikiforov's power
   monotonicity `lem_nonincreasing` between $3$ and $p$, the $p = 3$ spectral Turán theorem
   `thm_p_eq_three`, and Bollobás's edge-extremal theorem `thm_edge_extremal`.
2. **General $p > 1$ spectral Turán characterization and full link-equalization lemma**:
   `thm_p_gt_one` and `lem_construction` (establishing $L_H(u) = L_H(v)$,
   $\lambda^{(p)}(H) = \lambda^{(p)}(G)$, and $d_H(w) \le d_G(w)$ for all $w$ and all $p > 1$).
3. **Combined main theorem**: `thm_main_p_ge_three`, `thm_main_p_eq_one`, and `thm_main`.
4. **Intended-domain non-vacuity benchmark**: `nonvacuity_balancedTripartite3_six` on
   `balancedTripartite3 6` ($n = 6$, $8$ hyperedges, $\lambda^{(3)} = 4$, $\lambda^{(1)} = 1/9$).

## Main declarations

- `Papers.arxiv_2207_03271.thm_p_gt_three`
- `Papers.arxiv_2207_03271.thm_p_gt_one`
- `Papers.arxiv_2207_03271.lem_construction`
- `Papers.arxiv_2207_03271.thm_main_p_ge_three`
- `Papers.arxiv_2207_03271.thm_main_p_eq_one`
- `Papers.arxiv_2207_03271.thm_main`
- `Papers.arxiv_2207_03271.nonvacuity_balancedTripartite3_six`

## Source correspondence

- `main.tex`:
  - `\label{thm:main}` (lines 171–177): `thm_main_p_ge_three`, `thm_main_p_eq_one`, `thm_main`.
  - `\label{lem:construction}` (lines 353–359): `lem_construction`.
  - `\label{thm:p>3}` (lines 641–661): `thm_p_gt_three`.

## Formalization Notes

In `\label{thm:main}` item (2) (`main.tex`, line 175), equality $\lambda^{(1)}(G) = 1/9$ requires
`G.edges.Nonempty`; see `README.md#formalization-notes`.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_03271

/-! ### 1. Helper Lemmas for Small Vertex Counts and `balancedTripartite3` Links -/

private lemma edges_eq_empty_of_lt_three {n : ℕ} (hn : n < 3)
    (G : UniformHypergraph 3 (Fin n)) : G.edges = ∅ := by
  refine eq_empty_of_forall_notMem fun e he ↦ ?_
  have h1 := G.edge_card e he
  have h2 : #e ≤ n := (card_le_card (subset_univ e)).trans_eq (Fintype.card_fin n)
  omega

private lemma eq_balancedTripartite3_of_lt_three {n : ℕ} (hn : n < 3)
    (G : UniformHypergraph 3 (Fin n)) : G = balancedTripartite3 n := by
  ext e
  rw [edges_eq_empty_of_lt_three hn G, edges_eq_empty_of_lt_three hn (balancedTripartite3 n)]

private lemma balancedTripartiteCount_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < balancedTripartiteCount n := by
  rw [balancedTripartiteCount_def]
  have h1 : 1 ≤ n / 3 := by omega
  have h2 : 1 ≤ (n + 1) / 3 := by omega
  have h3 : 1 ≤ (n + 2) / 3 := by omega
  positivity

private lemma pSpectralRadius_three_balancedTripartite3_eq_rpow (n : ℕ) :
    (balancedTripartite3 n).pSpectralRadius 3 =
      (balancedTripartiteCount n : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [pSpectralRadius_balancedTripartite3 (by norm_num : (1 : ℝ) < 3) n]
  have hsub : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [hsub, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  have h27 : (27 : ℝ) ^ ((2 : ℝ) / 3) = 9 := by
    have h27_eq : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h27_eq, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h27]
  ring

private lemma mem_edges_swap_of_mod_eq {n : ℕ} {G : UniformHypergraph 3 (Fin n)}
    (φ : G.Iso (balancedTripartite3 n)) {a b x y : Fin n}
    (hmod : (φ a).val % 3 = (φ b).val % 3) (hxy : x ≠ y)
    (he : ({a, x, y} : Finset (Fin n)) ∈ G.edges) :
    ({b, x, y} : Finset (Fin n)) ∈ G.edges := by
  have hcard_a : #({a, x, y} : Finset (Fin n)) = 3 := G.edge_card _ he
  have himg_a : ({a, x, y} : Finset (Fin n)).image φ ∈ (balancedTripartite3 n).edges :=
    (φ.mem_edges_image_iff hcard_a).mp he
  rw [image_insert, image_insert, image_singleton, mem_balancedTripartite3_edges_iff] at himg_a
  have hax_mod : (φ a).val % 3 ≠ (φ x).val % 3 :=
    himg_a.2 (φ a) (by simp) (φ x) (by simp) fun h ↦ by
      have hax : a = x := EquivLike.injective φ h
      subst hax
      have hle : #({a, a, y} : Finset (Fin n)) ≤ 2 := by
        rw [insert_eq_of_mem (by simp)]; exact card_insert_le _ _
      omega
  have hay_mod : (φ a).val % 3 ≠ (φ y).val % 3 :=
    himg_a.2 (φ a) (by simp) (φ y) (by simp) fun h ↦ by
      have hay : a = y := EquivLike.injective φ h
      subst hay
      have hle : #({a, x, a} : Finset (Fin n)) ≤ 2 := by
        have hsub : ({a, x, a} : Finset (Fin n)) ⊆ {a, x} := fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz ⊢; tauto
        exact (card_le_card hsub).trans (card_insert_le _ _)
      omega
  have hxy_mod : (φ x).val % 3 ≠ (φ y).val % 3 :=
    himg_a.2 (φ x) (by simp) (φ y) (by simp) fun h ↦ hxy (EquivLike.injective φ h)
  have hbx_mod : (φ b).val % 3 ≠ (φ x).val % 3 := hmod ▸ hax_mod
  have hby_mod : (φ b).val % 3 ≠ (φ y).val % 3 := hmod ▸ hay_mod
  have hbx : b ≠ x := fun h ↦ hbx_mod (by rw [h])
  have hby : b ≠ y := fun h ↦ hby_mod (by rw [h])
  have hcard_b : #({b, x, y} : Finset (Fin n)) = 3 := by
    rw [card_insert_of_notMem (by simp [hbx, hby]), card_pair hxy]
  refine (φ.mem_edges_image_iff hcard_b).mpr ?_
  rw [image_insert, image_insert, image_singleton, mem_balancedTripartite3_edges_iff]
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [show φ b ≠ φ x from fun h ↦ hbx (EquivLike.injective φ h),
      show φ b ≠ φ y from fun h ↦ hby (EquivLike.injective φ h)]),
      card_pair (fun h ↦ hxy (EquivLike.injective φ h))]
  · intro p hp q hq hpq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    exacts [absurd rfl hpq, hbx_mod, hby_mod, hbx_mod.symm, absurd rfl hpq,
      hxy_mod, hby_mod.symm, hxy_mod.symm, absurd rfl hpq]

private lemma linkGraph_eq_of_isIso_balancedTripartite3 {n : ℕ} (hn : 3 ≤ n)
    {G : UniformHypergraph 3 (Fin n)} (hiso : G.IsIso (balancedTripartite3 n))
    {u v : Fin n} (hnadj : ¬ G.shadowGraph.Adj u v) :
    G.linkGraph u = G.linkGraph v := by
  by_cases huv : u = v
  · subst huv; rfl
  · obtain ⟨φ⟩ := isIso_iff.mp hiso
    have hmod : (φ u).val % 3 = (φ v).val % 3 := by
      by_contra hne_mod
      let r : ℕ := 3 - (φ u).val % 3 - (φ v).val % 3
      have hr_lt3 : r < 3 := by omega
      let w0 : Fin n := ⟨r, lt_of_lt_of_le hr_lt3 hn⟩
      let z : Fin n := φ.toEquiv.symm w0
      have hφz : φ z = w0 := by
        rw [← φ.coe_toEquiv]
        exact φ.toEquiv.apply_symm_apply w0
      have hrz : (φ z).val % 3 = r := by rw [hφz]; exact Nat.mod_eq_of_lt hr_lt3
      have huz_mod : (φ u).val % 3 ≠ (φ z).val % 3 := by rw [hrz]; omega
      have hvz_mod : (φ v).val % 3 ≠ (φ z).val % 3 := by rw [hrz]; omega
      have huz : u ≠ z := fun h ↦ huz_mod (by rw [h])
      have hvz : v ≠ z := fun h ↦ hvz_mod (by rw [h])
      have hcard : #({u, v, z} : Finset (Fin n)) = 3 := by
        rw [card_insert_of_notMem (by simp [huv, huz]), card_pair hvz]
      have he : ({u, v, z} : Finset (Fin n)) ∈ G.edges := by
        refine (φ.mem_edges_image_iff hcard).mpr ?_
        rw [image_insert, image_insert, image_singleton, mem_balancedTripartite3_edges_iff]
        refine ⟨?_, ?_⟩
        · rw [card_insert_of_notMem (by simp [show φ u ≠ φ v from fun h ↦
              huv (EquivLike.injective φ h),
            show φ u ≠ φ z from fun h ↦ huz (EquivLike.injective φ h)]),
            card_pair (fun h ↦ hvz (EquivLike.injective φ h))]
        · intro p hp q hq hpq
          simp only [mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          exacts [absurd rfl hpq, hne_mod, huz_mod, Ne.symm hne_mod, absurd rfl hpq,
            hvz_mod, huz_mod.symm, hvz_mod.symm, absurd rfl hpq]
      exact hnadj ⟨huv, {u, v, z}, he, fun q hq ↦ by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp⟩
    ext x y
    simp only [linkGraph_adj]
    exact ⟨fun ⟨hxy, he⟩ ↦ ⟨hxy, mem_edges_swap_of_mod_eq φ hmod hxy he⟩,
      fun ⟨hxy, he⟩ ↦ ⟨hxy, mem_edges_swap_of_mod_eq φ hmod.symm hxy he⟩⟩

/-! ### 2. Spectral Turán Theorem for $p > 3$ -/

/-- For every $p > 3$ and every cancellative $3$-uniform hypergraph $G$ on `Fin n`,
$\lambda^{(p)}(G) \le \lambda^{(p)}(T_3(n))$, with equality if and only if $G$ is isomorphic to
$T_3(n)$. -/
theorem thm_p_gt_three {n : ℕ} {p : ℝ} (hp : 3 < p) {G : UniformHypergraph 3 (Fin n)}
    (hG : G.IsCancellative) :
    G.pSpectralRadius p ≤ (balancedTripartite3 n).pSpectralRadius p ∧
      (G.pSpectralRadius p = (balancedTripartite3 n).pSpectralRadius p ↔
        G.IsIso (balancedTripartite3 n)) := by
  have hp1 : (1 : ℝ) < p := by linarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have hextr_iso : ∀ {K : UniformHypergraph 3 (Fin n)},
      K ∈ spectralExtremalCancellative p n → K.IsIso (balancedTripartite3 n) := by
    intro K hK
    by_cases hn : 3 ≤ n
    · obtain ⟨hK_pos, hK_ne⟩ := pSpectralRadius_pos_of_mem_spectralExtremalCancellative hn hp1 hK
      have hK_can : K.IsCancellative := (mem_spectralExtremalCancellative_iff.mp hK).1
      set m : ℕ := #K.edges
      set t : ℕ := balancedTripartiteCount n
      have hm_pos : 0 < m := card_pos.mpr hK_ne
      have ht_pos : 0 < t := balancedTripartiteCount_pos_of_three_le hn
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have ht_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hmon : (K.pSpectralRadius p / ((3 : ℝ) * (m : ℝ))) ^ p ≤
          (K.pSpectralRadius 3 / ((3 : ℝ) * (m : ℝ))) ^ (3 : ℝ) := by
        simpa [scaledSpectralPower_apply, m] using
          scaledSpectralPower_le_of_le (by norm_num : (1 : ℝ) ≤ 3) hp.le K
      have hdiv_nn : 0 ≤ K.pSpectralRadius p / ((3 : ℝ) * (m : ℝ)) :=
        div_nonneg hK_pos.le (by positivity)
      have hdiv3_nn : 0 ≤ K.pSpectralRadius 3 / ((3 : ℝ) * (m : ℝ)) :=
        div_nonneg (K.pSpectralRadius_nonneg (by norm_num)) (by positivity)
      have hrpow_step :=
        Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn p) hmon (by positivity : 0 ≤ 1 / p)
      rw [← Real.rpow_mul hdiv_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hdiv3_nn, show (3 : ℝ) * (1 / p) = 3 / p by ring] at hrpow_step
      have hK3_le : K.pSpectralRadius 3 ≤ (t : ℝ) ^ ((2 : ℝ) / 3) := by
        simpa [t, pSpectralRadius_three_balancedTripartite3_eq_rpow] using
          (thm_p_eq_three hK_can).1
      have hupper : K.pSpectralRadius p / ((3 : ℝ) * (m : ℝ)) ≤
          ((t : ℝ) ^ ((2 : ℝ) / 3) / ((3 : ℝ) * (m : ℝ))) ^ ((3 : ℝ) / p) := by
        refine hrpow_step.trans (Real.rpow_le_rpow hdiv3_nn ?_ (by positivity))
        exact div_le_div_of_nonneg_right hK3_le (by positivity)
      have hlam_upper : K.pSpectralRadius p ≤
          ((3 : ℝ) * (m : ℝ)) ^ (1 - 3 / p) * (t : ℝ) ^ ((2 : ℝ) / p) := by
        have hmul := mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ (3 : ℝ) * (m : ℝ))
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        refine hmul.trans_eq ?_
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul ht_r.le]
        have hexp_t : ((2 : ℝ) / 3) * (3 / p) = 2 / p := by field_simp
        rw [hexp_t]
        have h3m_pos : (0 : ℝ) < (3 : ℝ) * (m : ℝ) := by positivity
        have hcomb : ((3 : ℝ) * (m : ℝ)) / ((3 : ℝ) * (m : ℝ)) ^ ((3 : ℝ) / p) =
            ((3 : ℝ) * (m : ℝ)) ^ (1 - 3 / p) := by
          rw [Real.rpow_sub h3m_pos, Real.rpow_one]
        calc ((3 : ℝ) * (m : ℝ)) *
              ((t : ℝ) ^ ((2 : ℝ) / p) / ((3 : ℝ) * (m : ℝ)) ^ ((3 : ℝ) / p))
            = (((3 : ℝ) * (m : ℝ)) / ((3 : ℝ) * (m : ℝ)) ^ ((3 : ℝ) / p)) *
              (t : ℝ) ^ ((2 : ℝ) / p) := by ring
          _ = ((3 : ℝ) * (m : ℝ)) ^ (1 - 3 / p) * (t : ℝ) ^ ((2 : ℝ) / p) := by rw [hcomb]
      have hlam_lower : ((3 : ℝ) * (t : ℝ)) ^ (1 - 3 / p) * (t : ℝ) ^ ((2 : ℝ) / p) ≤
          K.pSpectralRadius p := by
        have hge := (mem_spectralExtremalCancellative_iff.mp hK).2 (balancedTripartite3 n)
          (isCancellative_balancedTripartite3 n)
        rw [pSpectralRadius_balancedTripartite3 hp1 n] at hge
        refine le_trans (le_of_eq ?_) hge
        rw [Real.mul_rpow (by norm_num) ht_r.le, Real.mul_rpow (by norm_num) ht_r.le,
          mul_assoc, ← Real.rpow_add ht_r]
        have hexp1 : 1 - 3 / p + 2 / p = 1 - 1 / p := by ring
        rw [hexp1]
        have h27_eq : (27 : ℝ) ^ (1 - 1 / p) / 9 = (3 : ℝ) ^ (1 - 3 / p) := by
          have h27 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
          have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h27, h9, ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
          congr 1; ring
        calc (3 : ℝ) ^ (1 - 3 / p) * (t : ℝ) ^ (1 - 1 / p)
            = ((27 : ℝ) ^ (1 - 1 / p) / 9) * (t : ℝ) ^ (1 - 1 / p) := by rw [h27_eq]
          _ = (27 : ℝ) ^ (1 - 1 / p) * (t : ℝ) ^ (1 - 1 / p) / 9 := by ring
      have ht2p_pos : 0 < (t : ℝ) ^ ((2 : ℝ) / p) := Real.rpow_pos_of_pos ht_r _
      have hrpow_le : ((3 : ℝ) * (t : ℝ)) ^ (1 - 3 / p) ≤ ((3 : ℝ) * (m : ℝ)) ^ (1 - 3 / p) :=
        le_of_mul_le_mul_right (hlam_lower.trans hlam_upper) ht2p_pos
      have hexp_pos : 0 < 1 - 3 / p := by
        rw [sub_pos, div_lt_one hp_pos]; exact hp
      have h3t_le_3m : (3 : ℝ) * (t : ℝ) ≤ (3 : ℝ) * (m : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hrpow_le (by positivity : 0 ≤ 1 / (1 - 3 / p))
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hexp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hexp_pos.ne', Real.rpow_one] at h
      have ht_le_m : t ≤ m := by
        have htr : (t : ℝ) ≤ (m : ℝ) := by linarith
        exact_mod_cast htr
      obtain ⟨hm_le_t, hiff_iso⟩ := thm_edge_extremal hK_can
      exact hiff_iso.mp (le_antisymm hm_le_t ht_le_m)
    · rw [eq_balancedTripartite3_of_lt_three (by omega) K]
      exact isIso_refl _
  obtain ⟨Gstar, hGstar⟩ := exists_mem_spectralExtremalCancellative p n
  have hGstar_iso : Gstar.IsIso (balancedTripartite3 n) := hextr_iso hGstar
  have hGstar_eq : Gstar.pSpectralRadius p = (balancedTripartite3 n).pSpectralRadius p :=
    pSpectralRadius_congr_iso p hGstar_iso
  have hle : G.pSpectralRadius p ≤ (balancedTripartite3 n).pSpectralRadius p :=
    hGstar_eq ▸ (mem_spectralExtremalCancellative_iff.mp hGstar).2 G hG
  refine ⟨hle, ⟨fun hEq ↦ hextr_iso ?_, fun hiso ↦ pSpectralRadius_congr_iso p hiso⟩⟩
  refine mem_spectralExtremalCancellative_iff.mpr ⟨hG, fun H hH ↦ ?_⟩
  rw [hEq, ← hGstar_eq]
  exact (mem_spectralExtremalCancellative_iff.mp hGstar).2 H hH

/-! ### 3. General $p > 1$ Characterization and Link Equalization -/

/-- For every $p > 1$ and every cancellative $3$-uniform hypergraph $G$ on `Fin n`,
$\lambda^{(p)}(G) \le \lambda^{(p)}(T_3(n))$, with equality if and only if $G$ is isomorphic to
$T_3(n)$. -/
theorem thm_p_gt_one {n : ℕ} {p : ℝ} (hp : 1 < p) {G : UniformHypergraph 3 (Fin n)}
    (hG : G.IsCancellative) :
    G.pSpectralRadius p ≤ (balancedTripartite3 n).pSpectralRadius p ∧
      (G.pSpectralRadius p = (balancedTripartite3 n).pSpectralRadius p ↔
        G.IsIso (balancedTripartite3 n)) := by
  have hp_pos : (0 : ℝ) < p := by linarith
  have hextr_iso : ∀ {K : UniformHypergraph 3 (Fin n)},
      K ∈ spectralExtremalCancellative p n → K.IsIso (balancedTripartite3 n) := by
    intro K hK
    by_cases hn : 3 ≤ n
    · obtain ⟨hK_pos, hK_ne⟩ := pSpectralRadius_pos_of_mem_spectralExtremalCancellative hn hp hK
      have hK_can : K.IsCancellative := (mem_spectralExtremalCancellative_iff.mp hK).1
      set m : ℕ := #K.edges
      set t : ℕ := balancedTripartiteCount n
      have hm_pos : 0 < m := card_pos.mpr hK_ne
      have ht_pos : 0 < t := balancedTripartiteCount_pos_of_three_le hn
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have ht_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hmon : (K.pSpectralRadius p / ((3 : ℝ) * (m : ℝ))) ^ p ≤
          (1 / 9 : ℝ) / ((3 : ℝ) * (m : ℝ)) := by
        have h0 := scaledSpectralPower_le_of_le le_rfl hp.le K
        simpa [scaledSpectralPower_apply, Real.rpow_one, thm_p_eq_one hK_can hK_ne, m] using h0
      have hdiv_nn : 0 ≤ K.pSpectralRadius p / ((3 : ℝ) * (m : ℝ)) :=
        div_nonneg hK_pos.le (by positivity)
      have hrhs_eq : (1 / 9 : ℝ) / ((3 : ℝ) * (m : ℝ)) = ((27 : ℝ) * (m : ℝ))⁻¹ := by
        field_simp; ring
      rw [hrhs_eq] at hmon
      have hrpow_step :=
        Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn p) hmon (by positivity : 0 ≤ 1 / p)
      rw [← Real.rpow_mul hdiv_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.inv_rpow (by positivity)] at hrpow_step
      have hupper : K.pSpectralRadius p ≤ ((27 : ℝ) * (m : ℝ)) ^ (1 - 1 / p) / 9 := by
        have hmul := mul_le_mul_of_nonneg_left hrpow_step (by positivity : 0 ≤ (3 : ℝ) * (m : ℝ))
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        refine hmul.trans_eq ?_
        have h27m_pos : (0 : ℝ) < 27 * (m : ℝ) := by positivity
        rw [Real.rpow_sub h27m_pos, Real.rpow_one]
        field_simp
        ring
      have hlower : ((27 : ℝ) * (t : ℝ)) ^ (1 - 1 / p) / 9 ≤ K.pSpectralRadius p := by
        simpa [t, pSpectralRadius_balancedTripartite3 hp n] using
          (mem_spectralExtremalCancellative_iff.mp hK).2 (balancedTripartite3 n)
            (isCancellative_balancedTripartite3 n)
      have hexp_pos : 0 < 1 - 1 / p := by
        rw [sub_pos, div_lt_one hp_pos]; exact hp
      have hrpow_le : ((27 : ℝ) * (t : ℝ)) ^ (1 - 1 / p) ≤
          ((27 : ℝ) * (m : ℝ)) ^ (1 - 1 / p) := by
        linarith [hlower.trans hupper]
      have h27t_le_27m : (27 : ℝ) * (t : ℝ) ≤ (27 : ℝ) * (m : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hrpow_le (by positivity : 0 ≤ 1 / (1 - 1 / p))
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hexp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hexp_pos.ne', Real.rpow_one] at h
      have ht_le_m : t ≤ m := by
        have htr : (t : ℝ) ≤ (m : ℝ) := by linarith
        exact_mod_cast htr
      obtain ⟨hm_le_t, hiff_iso⟩ := thm_edge_extremal hK_can
      exact hiff_iso.mp (le_antisymm hm_le_t ht_le_m)
    · rw [eq_balancedTripartite3_of_lt_three (by omega) K]
      exact isIso_refl _
  obtain ⟨Gstar, hGstar⟩ := exists_mem_spectralExtremalCancellative p n
  have hGstar_iso : Gstar.IsIso (balancedTripartite3 n) := hextr_iso hGstar
  have hGstar_eq : Gstar.pSpectralRadius p = (balancedTripartite3 n).pSpectralRadius p :=
    pSpectralRadius_congr_iso p hGstar_iso
  have hle : G.pSpectralRadius p ≤ (balancedTripartite3 n).pSpectralRadius p :=
    hGstar_eq ▸ (mem_spectralExtremalCancellative_iff.mp hGstar).2 G hG
  refine ⟨hle, ⟨fun hEq ↦ hextr_iso ?_, fun hiso ↦ pSpectralRadius_congr_iso p hiso⟩⟩
  refine mem_spectralExtremalCancellative_iff.mpr ⟨hG, fun H hH ↦ ?_⟩
  rw [hEq, ← hGstar_eq]
  exact (mem_spectralExtremalCancellative_iff.mp hGstar).2 H hH

/-- For every $p > 1$, every extremal hypergraph $G \in \mathrm{Ex}_{sp}(n, \{F_4, F_5\})$, and
any two non-adjacent vertices $u, v$, there exists a cancellative $3$-uniform hypergraph $H$ on
`Fin n` such that $L_H(u) = L_H(v)$, $\lambda^{(p)}(H) = \lambda^{(p)}(G)$, and
$d_H(w) \le d_G(w)$ for all $w$. -/
theorem lem_construction {n : ℕ} {p : ℝ} (hp : 1 < p) {G : UniformHypergraph 3 (Fin n)}
    (hG : G ∈ spectralExtremalCancellative p n) {u v : Fin n}
    (hnadj : ¬ G.shadowGraph.Adj u v) :
    ∃ H : UniformHypergraph 3 (Fin n),
      H.IsCancellative ∧ H.linkGraph u = H.linkGraph v ∧
        H.pSpectralRadius p = G.pSpectralRadius p ∧ ∀ w : Fin n, H.degree w ≤ G.degree w := by
  have hG_can : G.IsCancellative := (mem_spectralExtremalCancellative_iff.mp hG).1
  by_cases hn : 3 ≤ n
  · have hEq_spec : G.pSpectralRadius p = (balancedTripartite3 n).pSpectralRadius p :=
      le_antisymm (thm_p_gt_one hp hG_can).1
        ((mem_spectralExtremalCancellative_iff.mp hG).2 (balancedTripartite3 n)
          (isCancellative_balancedTripartite3 n))
    have hiso : G.IsIso (balancedTripartite3 n) := (thm_p_gt_one hp hG_can).2.mp hEq_spec
    exact ⟨G, hG_can, linkGraph_eq_of_isIso_balancedTripartite3 hn hiso hnadj,
      rfl, fun _ ↦ le_rfl⟩
  · refine ⟨G, hG_can, ?_, rfl, fun _ ↦ le_rfl⟩
    have hemp : G.edges = ∅ := edges_eq_empty_of_lt_three (by omega) G
    ext a b
    simp [linkGraph_adj, hemp]

/-! ### 4. Main Theorem -/

/-- Part (1) of the main spectral Turán theorem: for all $p \ge 3$ and every cancellative
$3$-uniform hypergraph $G$ on `Fin n`, $\lambda^{(p)}(G) \le \lambda^{(p)}(T_3(n))$, with equality
if and only if $G$ is isomorphic to $T_3(n)$. -/
theorem thm_main_p_ge_three {n : ℕ} {p : ℝ} (hp : 3 ≤ p) {G : UniformHypergraph 3 (Fin n)}
    (hG : G.IsCancellative) :
    G.pSpectralRadius p ≤ (balancedTripartite3 n).pSpectralRadius p ∧
      (G.pSpectralRadius p = (balancedTripartite3 n).pSpectralRadius p ↔
        G.IsIso (balancedTripartite3 n)) := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact thm_p_eq_three hG
  · exact thm_p_gt_three hgt hG

/-- Part (2) of the main spectral Turán theorem: for every cancellative $3$-uniform hypergraph $G$
on `Fin n` with at least one edge, $\lambda^{(1)}(G) = 1/9$. -/
theorem thm_main_p_eq_one {n : ℕ} {G : UniformHypergraph 3 (Fin n)} (hG : G.IsCancellative)
    (hne : G.edges.Nonempty) :
    G.pSpectralRadius 1 = 1 / 9 :=
  thm_p_eq_one hG hne

/-- Combined main theorem on the $p$-spectral radius of cancellative $3$-uniform hypergraphs:
(1) if `3 ≤ p`, then `λ^{(p)}(G) ≤ λ^{(p)}(T_3(n))` with equality iff `G ≅ T_3(n)`;
(2) if `p = 1`, then `λ^{(1)}(G) ≤ 1/9`, with `λ^{(1)}(G) = 1/9` when `G.edges.Nonempty`. -/
theorem thm_main {n : ℕ} {p : ℝ} {G : UniformHypergraph 3 (Fin n)}
    (hG : G.IsCancellative) :
    (3 ≤ p → G.pSpectralRadius p ≤ (balancedTripartite3 n).pSpectralRadius p ∧
      (G.pSpectralRadius p = (balancedTripartite3 n).pSpectralRadius p ↔
        G.IsIso (balancedTripartite3 n))) ∧
    (p = 1 → (G.pSpectralRadius p ≤ 1 / 9 ∧ (G.edges.Nonempty → G.pSpectralRadius p = 1 / 9))) := by
  refine ⟨fun hp3 ↦ thm_main_p_ge_three hp3 hG, fun hp1 ↦ ?_⟩
  subst hp1
  exact ⟨thm_p_eq_one_le hG, thm_main_p_eq_one hG⟩

/-! ### 5. Intended-Domain Non-Vacuity Benchmark (`balancedTripartite3 6`) -/

/-- Joint non-vacuity and value verification on the balanced complete $3$-partite $3$-graph
`balancedTripartite3 6` ($6$ vertices, $8$ hyperedges, $\lambda^{(3)} = 4$,
$\lambda^{(1)} = 1/9$). -/
theorem nonvacuity_balancedTripartite3_six :
    (balancedTripartite3 6).IsCancellative ∧
      (balancedTripartite3 6).edges.Nonempty ∧
      #(balancedTripartite3 6).edges = 8 ∧
      balancedTripartite3 6 ∈ spectralExtremalCancellative 3 6 ∧
      (balancedTripartite3 6).pSpectralRadius 3 = 4 ∧
      (balancedTripartite3 6).pSpectralRadius 1 = 1 / 9 := by
  have hcan : (balancedTripartite3 6).IsCancellative := isCancellative_balancedTripartite3 6
  have hcard : #(balancedTripartite3 6).edges = 8 := by
    rw [card_edges_balancedTripartite3, balancedTripartiteCount_def]
  have hne : (balancedTripartite3 6).edges.Nonempty :=
    card_pos.mp (by rw [hcard]; decide)
  have hextr : balancedTripartite3 6 ∈ spectralExtremalCancellative 3 6 :=
    mem_spectralExtremalCancellative_iff.mpr ⟨hcan, fun _ hH ↦ (thm_p_eq_three hH).1⟩
  have hspec3 : (balancedTripartite3 6).pSpectralRadius 3 = 4 := by
    rw [pSpectralRadius_three_balancedTripartite3_eq_rpow, balancedTripartiteCount_def]
    norm_num
  exact ⟨hcan, hne, hcard, hextr, hspec3, thm_p_eq_one hcan hne⟩

end Papers.arxiv_2207_03271
