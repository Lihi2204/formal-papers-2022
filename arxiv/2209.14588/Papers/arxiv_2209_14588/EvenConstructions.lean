module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Yetgin, Uğur Odabaşı, Sibel Özkan,
   "On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes", arXiv:2209.14588 (v1),
   https://arxiv.org/abs/2209.14588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14588.Defs

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Even-Cycle Wreath and Blow-Up Constructions for `arXiv:2209.14588v1`

This module formalizes the general constructive results of Section 3 (*Even Cycle Sizes*,
`main.tex:157–222`) of Fatih Yetgin, Uğur Odabaşı, and Sibel Özkan, *On the Directed
Hamilton-Waterloo Problem with Two Cycle Sizes* (`arXiv:2209.14588v1`), proved entirely under
standard Lean axioms:

1. **Kotzig wreath $K_2^*$-factorization (Lemma 3.1)**: decomposing
   $K_x^* \wr \overline{K}_2$ (`(completeSymmDigraph x).lexProd ⊥`) into `2 * x - 2` spanning
   $K_2^*$-factors for every `x ≥ 2`.
2. **Even-cycle main blow-up construction (Lemma 3.2)**: lifting complete base solutions of
   $\mathrm{HWP}^*(h; m^{r'}, n^{s'})$ for `h = Nat.lcm m n` (`m ≥ 4`, `n ≥ 4` even) to
   $\mathrm{HWP}^*(hx; m^r, n^s)$ for every `r + s + 1 = h * x` via the product decomposition
   $K_{hx}^* \cong x K_h^* \oplus (K_x^* \wr \overline{K}_h)$, the wreath refinement into
   `2 * x - 2` copies of $K_{(h/2 : 2)}^*$, and Burgess–Šajna bipartite cycle decompositions.
3. **Wreath cycle factorizations of $\overrightarrow{C}_m \wr \overline{K}_2$ (Lemma 3.3)**:
   decomposing `(Digraph.directedCycle m).lexProd ⊥` into two directed `m`-cycle factors and into
   two directed `(2 * m)`-cycle factors for every even `m ≥ 2` via additive Cayley skew-product
   permutations over `ZMod 2 × ZMod m`.
4. **Two-cycle factorization of $\Gamma_m$ (Lemma 3.4)**: decomposing
   $\Gamma_m = (\overrightarrow{C}_m \wr \overline{K}_2) \oplus m K_2^*$ (`gammaDigraph m`) into
   one directed `m`-cycle factor and two directed `(2 * m)`-cycle factors for every `m ≥ 2`.

## Main declarations

- `Papers.arxiv_2209_14588.lem_3_1_wreath_k2_decomposition`
- `Papers.arxiv_2209_14588.lem_3_1_wreath_k2_factorization`
- `Papers.arxiv_2209_14588.lem_3_2_even_main_construction`
- `Papers.arxiv_2209_14588.lem_3_3_wreath_cycle_m_decomposition`
- `Papers.arxiv_2209_14588.lem_3_3_wreath_cycle_two_m_decomposition`
- `Papers.arxiv_2209_14588.lem_3_3_wreath_cycle_factorizations`
- `Papers.arxiv_2209_14588.lem_3_4_gamma_decomposition`
- `Papers.arxiv_2209_14588.lem_3_4_gamma_factorization`

## Source correspondence

-  (`main.tex:160–165`): `lem_3_1_wreath_k2_decomposition`,
  `lem_3_1_wreath_k2_factorization`.
-  (`main.tex:169–190`): `lem_3_2_even_main_construction`.
-  (`main.tex:192–211`): `lem_3_3_wreath_cycle_m_decomposition`,
  `lem_3_3_wreath_cycle_two_m_decomposition`, `lem_3_3_wreath_cycle_factorizations`.
-  (`main.tex:215–221`): `lem_3_4_gamma_decomposition`,
  `lem_3_4_gamma_factorization`.

## Formalization Notes

In the proof of Lemma 3.3 (`main.tex:204–210`), the second factor $F_4$ of the
$\overrightarrow{C}_{2m}$-factorization of $\overrightarrow{C}_m \wr \overline{K}_2$ is written as
$\overrightarrow{C}_{(3)} + (1, 0)$, which coincides with $F_3 = \overrightarrow{C}_{(3)}$ as a
subdigraph of $\overrightarrow{X}(\mathbb{Z}_2 \times \mathbb{Z}_m; \{(0, 1), (1, 1)\})$ (formalized
in `Papers/arxiv_2209_14588/Errata.lean`); Lemma 3.3 itself holds as stated for all even `m ≥ 2` by
pairing $\overrightarrow{C}_{(3)}$ with the complementary twist factor that crosses on the
`m - 1` steps `i ≠ -1` and steps straight at `i = -1`.
-/

public section

open Finset Function

namespace Papers.arxiv_2209_14588

/-! ### 1. Lemma 3.1: Kotzig $K_2^*$-Factorization of $K_x^* \wr \overline{K}_2$ -/

private lemma isEdgeDecomposition_toDigraph {V ι : Type*} {G : SimpleGraph V}
    {H : ι → SimpleGraph V} (h : G.IsEdgeDecomposition H) :
    G.toDigraph.IsArcDecomposition (fun i ↦ (H i).toDigraph) := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff, ← SimpleGraph.toDigraph_inf, (h.pairwise_disjoint hij).eq_bot,
      SimpleGraph.toDigraph_bot]
  · ext u v
    simp only [Digraph.iSup_adj, SimpleGraph.toDigraph_adj, h.adj_iff]

/-- **Lemma 3.1 (, `main.tex:160–165`, indexed arc-decomposition form)**:
for every integer `x ≥ 2`, the wreath product $K_x^* \wr \overline{K}_2$ decomposes into `2 * x - 2`
arc-disjoint spanning $K_2^*$-factors. -/
theorem lem_3_1_wreath_k2_decomposition {x : ℕ} (hx : 2 ≤ x) :
    ∃ F : Fin (2 * x - 2) → Digraph (Fin x × Fin 2),
      ((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin 2))).IsArcDecomposition F ∧
        ∀ i, ((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin 2))).IsHFactor
          (completeSymmDigraph 2) (F i) := by
  obtain ⟨F₀, hdecomp₀, hfac₀⟩ := SimpleGraph.kotzig_lexProd_bot_two_decomposition hx
  refine ⟨fun i ↦ (F₀ i).toDigraph, ?_, fun i ↦ ?_⟩
  · rw [completeSymmDigraph_def, ← Digraph.toDigraph_lexProd_bot]
    exact isEdgeDecomposition_toDigraph hdecomp₀
  · rw [completeSymmDigraph_def x, completeSymmDigraph_def 2, ← Digraph.toDigraph_lexProd_bot]
    exact (hfac₀ i).toDigraph

/-- **Lemma 3.1 (, `main.tex:160–165`)**:
for every integer `x ≥ 2`, $K_x^* \wr \overline{K}_2$ admits a $K_2^*$-factorization, obtained from
Kotzig's `1`-factorization of $K_{2x}$ via Lemma 2.2 (`lem_2_2_toDigraph_hasHFactorization`). -/
theorem lem_3_1_wreath_k2_factorization {x : ℕ} (hx : 2 ≤ x) :
    ((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin 2))).HasHFactorization
      (completeSymmDigraph 2) := by
  obtain ⟨F₀, hdecomp₀, hfac₀⟩ := SimpleGraph.kotzig_lexProd_bot_two_decomposition hx
  have hundir : ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 2))).HasHFactorization
      (⊤ : SimpleGraph (Fin 2)) :=
    SimpleGraph.HasHFactorization.of_isEdgeDecomposition (by omega : 0 < 2 * x - 2)
      hdecomp₀ hfac₀
  rw [completeSymmDigraph_def x, completeSymmDigraph_def 2, ← Digraph.toDigraph_lexProd_bot]
  exact lem_2_2_toDigraph_hasHFactorization _ _ hundir

/-! ### 2. Lemma 3.2: Main Blow-Up Construction for Even Cycle Sizes -/

private lemma bipartite_cycle_decomp_of_dvd {L h : ℕ} (hL : 4 ≤ L) (hL_even : Even L)
    (hh_pos : 0 < h) (hdvd : L ∣ h) :
    ∃ F : Fin (h / 2) → Digraph (Fin 2 × Fin (h / 2)),
      (completeEquipartiteSymmDigraph (h / 2) 2).IsArcDecomposition F ∧
        ∀ i, (completeEquipartiteSymmDigraph (h / 2) 2).IsDirectedCycleFactor L (F i) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := by omega
    simp [hq_eq] at hh_pos
  exact lem_2_3_bipartite_even_cycle_decomposition hL hL_even hq

private lemma wreath_equipartite_decomposition {x h : ℕ} (hx : 2 ≤ x) (hh_even : Even h) :
    ∃ W : Fin (2 * x - 2) → Digraph (Fin x × Fin h),
      ((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin h))).IsArcDecomposition W ∧
        ∀ j, ((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin h))).IsHFactor
          (completeEquipartiteSymmDigraph (h / 2) 2) (W j) := by
  have h2k : 2 * (h / 2) = h := by
    rcases hh_even with ⟨k, rfl⟩
    omega
  let eH : Fin 2 × Fin (h / 2) ≃ Fin h := finProdFinEquiv.trans (finCongr h2k)
  let isoBot : ((⊥ : Digraph (Fin 2)).lexProd (⊥ : Digraph (Fin (h / 2)))).Iso
      (⊥ : Digraph (Fin h)) :=
    { toEquiv := eH
      map_rel_iff' := by simp }
  let isoWreath :
      (((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin 2))).lexProd
        (⊥ : Digraph (Fin (h / 2)))).Iso
      ((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin h))) :=
    (Digraph.Iso.lexProdAssoc (completeSymmDigraph x) (⊥ : Digraph (Fin 2))
      (⊥ : Digraph (Fin (h / 2)))).trans
      (Digraph.Iso.lexProdCongr (RelIso.refl _) isoBot)
  obtain ⟨W₀, hW₀_decomp, hW₀_fac⟩ := lem_3_1_wreath_k2_decomposition hx
  have hblow_decomp := hW₀_decomp.lexProd_bot (Fin (h / 2))
  have hblow_fac : ∀ j,
      (((completeSymmDigraph x).lexProd (⊥ : Digraph (Fin 2))).lexProd
        (⊥ : Digraph (Fin (h / 2)))).IsHFactor
        (completeEquipartiteSymmDigraph (h / 2) 2)
        ((W₀ j).lexProd (⊥ : Digraph (Fin (h / 2)))) := by
    intro j
    rw [← top_lexProd_bot_eq_completeEquipartiteSymmDigraph 2 (h / 2)]
    exact (hW₀_fac j).lexProd_bot (Fin (h / 2))
  exact ⟨fun j ↦ ((W₀ j).lexProd (⊥ : Digraph (Fin (h / 2)))).mapEquiv isoWreath.toEquiv,
    hblow_decomp.congr isoWreath,
    fun j ↦ (hblow_fac j).congr isoWreath⟩

private lemma isArcDecomposition_disjointCopies {ι V κ : Type*} {D : Digraph V}
    {G : κ → Digraph V} (h : D.IsArcDecomposition G) :
    (Digraph.disjointCopies ι D).IsArcDecomposition (fun k ↦ Digraph.disjointCopies ι (G k)) := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun k₁ k₂ hne ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff]
    ext ⟨i₁, u⟩ ⟨i₂, v⟩
    simp only [Digraph.inf_adj, Digraph.disjointCopies_adj, Digraph.bot_adj, iff_false]
    rintro ⟨⟨-, h₁⟩, ⟨-, h₂⟩⟩
    have hbot : (G k₁ ⊓ G k₂).Adj u v := ⟨h₁, h₂⟩
    rw [(h.pairwise_disjoint hne).eq_bot] at hbot
    exact hbot
  · ext ⟨i₁, u⟩ ⟨i₂, v⟩
    simp only [Digraph.iSup_adj, Digraph.disjointCopies_adj, h.adj_iff]
    exact ⟨fun ⟨k, hij, hk⟩ ↦ ⟨hij, k, hk⟩, fun ⟨hij, k, hk⟩ ↦ ⟨k, hij, hk⟩⟩

private lemma reindex_block_two_cycle {V : Type*} {D W : Digraph V} {m n k a b : ℕ}
    {B : Fin (a + b) → Digraph V} (hB : W.IsArcDecomposition B)
    {Gm : Fin a → Fin k → Digraph V} {Gn : Fin b → Fin k → Digraph V}
    (hGm_decomp : ∀ p, (B (Fin.castAdd b p)).IsArcDecomposition (Gm p))
    (hGm_fac : ∀ p u, D.IsDirectedCycleFactor m (Gm p u))
    (hGn_decomp : ∀ q, (B (Fin.natAdd a q)).IsArcDecomposition (Gn q))
    (hGn_fac : ∀ q u, D.IsDirectedCycleFactor n (Gn q u)) :
    ∃ (Fm : Fin (k * a) → Digraph V) (Fn : Fin (k * b) → Digraph V),
      W.IsArcDecomposition (Sum.elim Fm Fn) ∧
        (∀ i, D.IsDirectedCycleFactor m (Fm i)) ∧
        (∀ j, D.IsDirectedCycleFactor n (Fn j)) := by
  have hB' : W.IsArcDecomposition (B ∘ finSumFinEquiv) := hB.comp_equiv finSumFinEquiv
  let sub : Fin a ⊕ Fin b → Fin k → Digraph V := Sum.elim Gm Gn
  have hsub : ∀ z : Fin a ⊕ Fin b, ((B ∘ finSumFinEquiv) z).IsArcDecomposition (sub z) := by
    rintro (p | q)
    · exact hGm_decomp p
    · exact hGn_decomp q
  have hsig := hB'.sigma hsub
  let eL : Fin (k * a) ≃ Fin a × Fin k :=
    (finCongr (Nat.mul_comm k a)).trans finProdFinEquiv.symm
  let eR : Fin (k * b) ≃ Fin b × Fin k :=
    (finCongr (Nat.mul_comm k b)).trans finProdFinEquiv.symm
  let eAll : Fin (k * a) ⊕ Fin (k * b) ≃ Σ _ : Fin a ⊕ Fin b, Fin k :=
    { toFun := Sum.elim (fun i ↦ ⟨Sum.inl (eL i).1, (eL i).2⟩)
        (fun j ↦ ⟨Sum.inr (eR j).1, (eR j).2⟩)
      invFun := fun ⟨z, u⟩ ↦ match z with
        | Sum.inl p => Sum.inl (eL.symm (p, u))
        | Sum.inr q => Sum.inr (eR.symm (q, u))
      left_inv := fun w ↦ by rcases w with i | j <;> simp
      right_inv := fun ⟨z, u⟩ ↦ by rcases z with p | q <;> simp }
  let Fm : Fin (k * a) → Digraph V := fun i ↦ Gm (eL i).1 (eL i).2
  let Fn : Fin (k * b) → Digraph V := fun j ↦ Gn (eR j).1 (eR j).2
  have hEq : Sum.elim Fm Fn = (fun s : Σ _ : Fin a ⊕ Fin b, Fin k ↦ sub s.1 s.2) ∘ eAll := by
    funext w; rcases w with i | j <;> rfl
  exact ⟨Fm, Fn, hEq ▸ hsig.comp_equiv eAll,
    fun i ↦ hGm_fac (eL i).1 (eL i).2, fun j ↦ hGn_fac (eR j).1 (eR j).2⟩

private lemma combine_binary_two_cycle {V : Type*} {D D₁ D₂ : Digraph V}
    (hD : D.IsArcDecomposition (Bool.rec D₁ D₂)) {m n r₁ s₁ r₂ s₂ : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    {Fm₁ : Fin r₁ → Digraph V} {Fn₁ : Fin s₁ → Digraph V}
    (h₁ : D₁.IsArcDecomposition (Sum.elim Fm₁ Fn₁))
    (hFm₁ : ∀ i, D.IsDirectedCycleFactor m (Fm₁ i))
    (hFn₁ : ∀ j, D.IsDirectedCycleFactor n (Fn₁ j))
    {Fm₂ : Fin r₂ → Digraph V} {Fn₂ : Fin s₂ → Digraph V}
    (h₂ : D₂.IsArcDecomposition (Sum.elim Fm₂ Fn₂))
    (hFm₂ : ∀ i, D.IsDirectedCycleFactor m (Fm₂ i))
    (hFn₂ : ∀ j, D.IsDirectedCycleFactor n (Fn₂ j)) :
    D.HasTwoDirectedCycleFactorization m (r₁ + r₂) n (s₁ + s₂) := by
  let κ : Bool → Type := Bool.rec (Fin r₁ ⊕ Fin s₁) (Fin r₂ ⊕ Fin s₂)
  let G : ∀ b : Bool, κ b → Digraph V :=
    Bool.rec (Sum.elim Fm₁ Fn₁) (Sum.elim Fm₂ Fn₂)
  have hsig : D.IsArcDecomposition (fun p : Σ b, κ b ↦ G p.1 p.2) :=
    hD.sigma (Bool.rec h₁ h₂)
  let eSplit : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin s₁ ⊕ Fin s₂) ≃ Σ b, κ b :=
    { toFun := fun w ↦ match w with
        | Sum.inl (Sum.inl i₁) => ⟨false, Sum.inl i₁⟩
        | Sum.inl (Sum.inr i₂) => ⟨true, Sum.inl i₂⟩
        | Sum.inr (Sum.inl j₁) => ⟨false, Sum.inr j₁⟩
        | Sum.inr (Sum.inr j₂) => ⟨true, Sum.inr j₂⟩
      invFun := fun ⟨b, z⟩ ↦ match b, z with
        | false, Sum.inl i₁ => Sum.inl (Sum.inl i₁)
        | false, Sum.inr j₁ => Sum.inr (Sum.inl j₁)
        | true, Sum.inl i₂ => Sum.inl (Sum.inr i₂)
        | true, Sum.inr j₂ => Sum.inr (Sum.inr j₂)
      left_inv := fun w ↦ by rcases w with (i₁ | i₂) | (j₁ | j₂) <;> rfl
      right_inv := fun ⟨b, z⟩ ↦ by cases b <;> rcases z with u | v <;> rfl }
  let eIdx : Fin (r₁ + r₂) ⊕ Fin (s₁ + s₂) ≃ Σ b, κ b :=
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans eSplit
  let Fm : Fin (r₁ + r₂) → Digraph V :=
    fun i ↦ Sum.elim Fm₁ Fm₂ (finSumFinEquiv.symm i)
  let Fn : Fin (s₁ + s₂) → Digraph V :=
    fun j ↦ Sum.elim Fn₁ Fn₂ (finSumFinEquiv.symm j)
  have hEq : Sum.elim Fm Fn = (fun p : Σ b, κ b ↦ G p.1 p.2) ∘ eIdx := by
    funext w
    rcases w with i | j
    · change Sum.elim Fm₁ Fm₂ (finSumFinEquiv.symm i) =
        G (eSplit (Sum.inl (finSumFinEquiv.symm i))).1
          (eSplit (Sum.inl (finSumFinEquiv.symm i))).2
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rfl
    · change Sum.elim Fn₁ Fn₂ (finSumFinEquiv.symm j) =
        G (eSplit (Sum.inr (finSumFinEquiv.symm j))).1
          (eSplit (Sum.inr (finSumFinEquiv.symm j))).2
      rcases finSumFinEquiv.symm j with j₁ | j₂ <;> rfl
  refine Digraph.hasTwoDirectedCycleFactorization_iff.mpr
    ⟨hm, hn, Fm, Fn, hEq ▸ hsig.comp_equiv eIdx, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [Fm]
    rcases finSumFinEquiv.symm i with i₁ | i₂
    · exact hFm₁ i₁
    · exact hFm₂ i₂
  · dsimp only [Fn]
    rcases finSumFinEquiv.symm j with j₁ | j₂
    · exact hFn₁ j₁
    · exact hFn₂ j₂

/-- **Lemma 3.2 (, `main.tex:169–190`)**:
let `m ≥ 4` and `n ≥ 4` be even integers and `h = Nat.lcm m n`. If $\mathrm{HWP}^*(h; m^{r'},
n^{s'})$ has a solution for all nonnegative integers `r', s'` satisfying `r' + s' + 1 = h`, then
$\mathrm{HWP}^*(h * x; m^r, n^s)$ has a solution for all nonnegative integers `r, s, x` satisfying
`r + s + 1 = h * x`. -/
theorem lem_3_2_even_main_construction {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    (hm_even : Even m) (hn_even : Even n)
    (hbase : ∀ r' s' : ℕ, r' + s' + 1 = Nat.lcm m n → HasDirectedHWP (Nat.lcm m n) m r' n s')
    {r s x : ℕ} (hrs : r + s + 1 = Nat.lcm m n * x) :
    HasDirectedHWP (Nat.lcm m n * x) m r n s := by
  classical
  set h := Nat.lcm m n
  have hm_dvd : m ∣ h := Nat.dvd_lcm_left m n
  have hn_dvd : n ∣ h := Nat.dvd_lcm_right m n
  have hh_pos : 0 < h := Nat.lcm_pos (by omega) (by omega)
  have hh4 : 4 ≤ h := le_trans hm (Nat.le_of_dvd hh_pos hm_dvd)
  have hh_even : Even h := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hm_even).trans hm_dvd)
  have hx1 : 1 ≤ x := by
    by_contra hx0
    have hx_eq : x = 0 := by omega
    rw [hx_eq, Nat.mul_zero] at hrs
    omega
  by_cases hx2 : x = 1
  · subst hx2
    rw [Nat.mul_one] at hrs ⊢
    exact hbase r s hrs
  · have hx : 2 ≤ x := by omega
    set k := h / 2
    have h2k : 2 * k = h := by
      rcases hh_even with ⟨q, hq⟩
      omega
    set a := min (r / k) (2 * x - 2)
    set b := (2 * x - 2) - a
    set r' := r - k * a
    set s' := h - 1 - r'
    have hab : a + b = 2 * x - 2 := Nat.add_sub_of_le (Nat.min_le_right _ _)
    have hka_le : k * a ≤ r :=
      le_trans (Nat.mul_le_mul_left k (Nat.min_le_left _ _)) (Nat.mul_div_le r k)
    have hkab : k * (2 * x - 2) + h = h * x := by
      have hsub : 2 * x - 2 = 2 * (x - 1) := by omega
      calc
        k * (2 * x - 2) + h = (2 * k) * (x - 1) + h := by rw [hsub]; ring
        _ = h * (x - 1) + h := by rw [h2k]
        _ = h * ((x - 1) + 1) := by ring
        _ = h * x := by congr 1; omega
    have hr'_le : r' ≤ h - 1 := by
      by_cases hcmp : r / k ≤ 2 * x - 2
      · have ha_eq : a = r / k := Nat.min_eq_left hcmp
        have hdiv := Nat.mod_add_div r k
        have hlt : r % k < k := Nat.mod_lt r (by omega)
        dsimp only [r']
        rw [ha_eq]
        omega
      · have ha_eq : a = 2 * x - 2 := Nat.min_eq_right (by omega)
        dsimp only [r']
        rw [ha_eq]
        omega
    have hrs' : r' + s' + 1 = h := by omega
    have hr_eq : r' + k * a = r := by omega
    have hs_eq : s' + k * b = s := by
      have hmul_ab : k * a + k * b = k * (2 * x - 2) := by rw [← Nat.mul_add, hab]
      omega
    let Dprod : Digraph (Fin x × Fin h) := (⊤ : SimpleGraph (Fin x × Fin h)).toDigraph
    let F₀ : Digraph (Fin x × Fin h) := Digraph.disjointCopies (Fin x) (completeSymmDigraph h)
    let W : Digraph (Fin x × Fin h) := (completeSymmDigraph x).lexProd (⊥ : Digraph (Fin h))
    have hDprod_decomp : Dprod.IsArcDecomposition (Bool.rec F₀ W) := by
      dsimp only [Dprod, F₀, W]
      rw [completeSymmDigraph_def h, completeSymmDigraph_def x]
      exact Digraph.isArcDecomposition_complete_prod (Fin x) (Fin h)
    have : Nonempty (Fin x) := ⟨⟨0, by omega⟩⟩
    obtain ⟨-, hbase_fac⟩ := hasDirectedHWP_iff.mp (hbase r' s' hrs')
    obtain ⟨-, -, Fm₀, Fn₀, hF₀_base, hFm₀, hFn₀⟩ :=
      Digraph.hasTwoDirectedCycleFactorization_iff.mp hbase_fac
    let Fm₀' : Fin r' → Digraph (Fin x × Fin h) :=
      fun i ↦ Digraph.disjointCopies (Fin x) (Fm₀ i)
    let Fn₀' : Fin s' → Digraph (Fin x × Fin h) :=
      fun j ↦ Digraph.disjointCopies (Fin x) (Fn₀ j)
    have hSum_disj :
        (fun z ↦ Digraph.disjointCopies (Fin x) (Sum.elim Fm₀ Fn₀ z)) =
          Sum.elim Fm₀' Fn₀' := by
      funext z; rcases z with i | j <;> rfl
    have hF₀_decomp : F₀.IsArcDecomposition (Sum.elim Fm₀' Fn₀') :=
      hSum_disj ▸ isArcDecomposition_disjointCopies hF₀_base
    have hFm₀' : ∀ i, Dprod.IsDirectedCycleFactor m (Fm₀' i) := fun i ↦
      Digraph.isDirectedCycleFactor_iff.mpr
        ⟨(hFm₀ i).two_le,
          ((hFm₀ i).isHFactor.disjointCopies (Fin x)).mono (hDprod_decomp.le false)⟩
    have hFn₀' : ∀ j, Dprod.IsDirectedCycleFactor n (Fn₀' j) := fun j ↦
      Digraph.isDirectedCycleFactor_iff.mpr
        ⟨(hFn₀ j).two_le,
          ((hFn₀ j).isHFactor.disjointCopies (Fin x)).mono (hDprod_decomp.le false)⟩
    obtain ⟨W₁, hW₁_decomp, hW₁_fac⟩ := wreath_equipartite_decomposition hx hh_even
    let B : Fin (a + b) → Digraph (Fin x × Fin h) := W₁ ∘ finCongr hab
    have hB_decomp : W.IsArcDecomposition B := hW₁_decomp.comp_equiv (finCongr hab)
    have hB_fac : ∀ t, Dprod.IsHFactor (completeEquipartiteSymmDigraph k 2) (B t) := fun t ↦
      (hW₁_fac (finCongr hab t)).mono (hDprod_decomp.le true)
    obtain ⟨Bm, hBm_decomp, hBm_fac⟩ :=
      bipartite_cycle_decomp_of_dvd hm hm_even hh_pos hm_dvd
    obtain ⟨Bn, hBn_decomp, hBn_fac⟩ :=
      bipartite_cycle_decomp_of_dvd hn hn_even hh_pos hn_dvd
    have hex_m : ∀ p : Fin a, ∃ G' : Fin k → Digraph (Fin x × Fin h),
        (B (Fin.castAdd b p)).IsArcDecomposition G' ∧
          ∀ u, Dprod.IsDirectedCycleFactor m (G' u) := by
      intro p
      obtain ⟨G', hG'_d, hG'_f⟩ :=
        (hB_fac (Fin.castAdd b p)).lift_isArcDecomposition hBm_decomp
          (fun u ↦ (hBm_fac u).isHFactor)
      exact ⟨G', hG'_d, fun u ↦ Digraph.isDirectedCycleFactor_iff.mpr ⟨by omega, hG'_f u⟩⟩
    have hex_n : ∀ q : Fin b, ∃ G' : Fin k → Digraph (Fin x × Fin h),
        (B (Fin.natAdd a q)).IsArcDecomposition G' ∧
          ∀ u, Dprod.IsDirectedCycleFactor n (G' u) := by
      intro q
      obtain ⟨G', hG'_d, hG'_f⟩ :=
        (hB_fac (Fin.natAdd a q)).lift_isArcDecomposition hBn_decomp
          (fun u ↦ (hBn_fac u).isHFactor)
      exact ⟨G', hG'_d, fun u ↦ Digraph.isDirectedCycleFactor_iff.mpr ⟨by omega, hG'_f u⟩⟩
    obtain ⟨Fm_W, Fn_W, hW_decomp, hFm_W, hFn_W⟩ :=
      reindex_block_two_cycle hB_decomp
        (fun p ↦ (hex_m p).choose_spec.1) (fun p ↦ (hex_m p).choose_spec.2)
        (fun q ↦ (hex_n q).choose_spec.1) (fun q ↦ (hex_n q).choose_spec.2)
    have hDprod_two : Dprod.HasTwoDirectedCycleFactorization m r n s := by
      rw [← hr_eq, ← hs_eq]
      exact combine_binary_two_cycle hDprod_decomp (by omega) (by omega)
        hF₀_decomp hFm₀' hFn₀' hW_decomp hFm_W hFn_W
    let eV : Fin x × Fin h ≃ Fin (h * x) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm x h))
    let isoTop : Dprod.Iso (completeSymmDigraph (h * x)) :=
      { toEquiv := eV
        map_rel_iff' := by simp [Dprod, eV.injective.eq_iff] }
    have hv2 : 2 ≤ h * x := by nlinarith
    exact hasDirectedHWP_iff.mpr ⟨hv2, isoTop.hasTwoDirectedCycleFactorization_iff.mp hDprod_two⟩

/-! ### 3. Lemma 3.3: Factorizations of $\overrightarrow{C}_m \wr \overline{K}_2$ -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def finEquivZMod (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun t := (t.val : ZMod m)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv t := Fin.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt])
  right_inv x := ZMod.natCast_zmod_val x

private def skewPerm {m : ℕ} (δ : ZMod m → ZMod 2) : Equiv.Perm (ZMod 2 × ZMod m) where
  toFun p := (p.1 + δ p.2, p.2 + 1)
  invFun p := (p.1 - δ (p.2 - 1), p.2 - 1)
  left_inv := fun ⟨b, i⟩ ↦ by simp
  right_inv := fun ⟨b, i⟩ ↦ by simp

private lemma skewPerm_iterate {m : ℕ} (δ : ZMod m → ZMod 2) (k : ℕ)
    (b : ZMod 2) (i : ZMod m) :
    ((skewPerm δ)^[k]) (b, i) =
      (b + ∑ t ∈ Finset.range k, δ (i + (t : ZMod m)), i + (k : ZMod m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ, Nat.cast_succ]
    simp [skewPerm, add_assoc]

private lemma sum_range_shift_eq_univ {m : ℕ} [NeZero m] (δ : ZMod m → ZMod 2) (i : ZMod m) :
    (∑ t ∈ Finset.range m, δ (i + (t : ZMod m))) = ∑ x : ZMod m, δ x := by
  rw [Finset.sum_range]
  let e : Fin m ≃ ZMod m := (finEquivZMod m).trans (Equiv.addLeft i)
  exact Equiv.sum_comp e δ

private lemma skewPerm_iterate_mul {m : ℕ} [NeZero m] (δ : ZMod m → ZMod 2) (q : ℕ)
    (b : ZMod 2) (i : ZMod m) :
    ((skewPerm δ)^[m * q]) (b, i) = (b + q • ∑ x : ZMod m, δ x, i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m * (q + 1) = m + m * q by ring, Function.iterate_add_apply, ih,
      skewPerm_iterate, sum_range_shift_eq_univ, ZMod.natCast_self, add_zero, add_nsmul, one_nsmul,
      add_assoc]

private lemma minimalPeriod_skewPerm_of_sum_zero {m : ℕ} [NeZero m] {δ : ZMod m → ZMod 2}
    (hsum : ∑ x : ZMod m, δ x = 0) (p : ZMod 2 × ZMod m) :
    Function.minimalPeriod (skewPerm δ) p = m := by
  have hper_m : Function.IsPeriodicPt (skewPerm δ) m p := by
    rcases p with ⟨b, i⟩
    change ((skewPerm δ)^[m]) (b, i) = (b, i)
    have h1 := skewPerm_iterate_mul δ 1 b i
    rw [Nat.mul_one, hsum, one_smul, add_zero] at h1
    exact h1
  have hdvd1 : Function.minimalPeriod (skewPerm δ) p ∣ m := hper_m.minimalPeriod_dvd
  have hdvd2 : m ∣ Function.minimalPeriod (skewPerm δ) p := by
    have hfix : ((skewPerm δ)^[Function.minimalPeriod (skewPerm δ) p]) p = p :=
      Function.isPeriodicPt_minimalPeriod (skewPerm δ) p
    rcases p with ⟨b, i⟩
    rw [skewPerm_iterate] at hfix
    have hi : ((Function.minimalPeriod (skewPerm δ) (b, i) : ℕ) : ZMod m) = 0 := by
      simpa using congrArg Prod.snd hfix
    exact (ZMod.natCast_eq_zero_iff _ m).mp hi
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma minimalPeriod_skewPerm_of_sum_one {m : ℕ} [NeZero m] {δ : ZMod m → ZMod 2}
    (hsum : ∑ x : ZMod m, δ x = 1) (p : ZMod 2 × ZMod m) :
    Function.minimalPeriod (skewPerm δ) p = 2 * m := by
  have hper_2m : Function.IsPeriodicPt (skewPerm δ) (2 * m) p := by
    rcases p with ⟨b, i⟩
    change ((skewPerm δ)^[2 * m]) (b, i) = (b, i)
    rw [Nat.mul_comm 2 m, skewPerm_iterate_mul, hsum,
      show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, add_zero]
  have hdvd1 : Function.minimalPeriod (skewPerm δ) p ∣ 2 * m := hper_2m.minimalPeriod_dvd
  have hdvd2 : 2 * m ∣ Function.minimalPeriod (skewPerm δ) p := by
    have hfix : ((skewPerm δ)^[Function.minimalPeriod (skewPerm δ) p]) p = p :=
      Function.isPeriodicPt_minimalPeriod (skewPerm δ) p
    rcases p with ⟨b, i⟩
    have hfix' := hfix
    rw [skewPerm_iterate] at hfix'
    have hi : ((Function.minimalPeriod (skewPerm δ) (b, i) : ℕ) : ZMod m) = 0 := by
      simpa using congrArg Prod.snd hfix'
    have hm_dvd : m ∣ Function.minimalPeriod (skewPerm δ) (b, i) :=
      (ZMod.natCast_eq_zero_iff _ m).mp hi
    obtain ⟨q, hq⟩ := hm_dvd
    rw [hq, skewPerm_iterate_mul, hsum, nsmul_one] at hfix
    have hq0 : (q : ZMod 2) = 0 := by simpa using congrArg Prod.fst hfix
    obtain ⟨t, rfl⟩ := (ZMod.natCast_eq_zero_iff q 2).mp hq0
    exact ⟨t, by linear_combination hq⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma isArcDecomposition_cayley_skewPerm {m : ℕ}
    {δ₁ δ₂ : ZMod m → ZMod 2} (hne : ∀ i, δ₁ i ≠ δ₂ i) :
    (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}).IsArcDecomposition
      (Bool.rec ⟨fun p q ↦ q = skewPerm δ₁ p⟩ ⟨fun p q ↦ q = skewPerm δ₂ p⟩) := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun b₁ b₂ hb ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff]
    ext p q
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
    rintro ⟨h₁, h₂⟩
    cases b₁ <;> cases b₂
    · exact hb rfl
    · dsimp only at h₁ h₂
      have hEq : skewPerm δ₁ p = skewPerm δ₂ p := h₁.symm.trans h₂
      exact hne p.2 (add_left_cancel (congrArg Prod.fst hEq))
    · dsimp only at h₁ h₂
      have hEq : skewPerm δ₂ p = skewPerm δ₁ p := h₁.symm.trans h₂
      exact hne p.2 (add_left_cancel (congrArg Prod.fst hEq)).symm
    · exact hb rfl
  · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Digraph.iSup_adj, Bool.exists_bool, addCayleyDigraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk_sub_mk, skewPerm, Equiv.coe_fn_mk, Prod.mk.injEq,
      sub_eq_iff_eq_add']
    have hcov : x₂ = x₁ + δ₁ y₁ ∨ x₂ = x₁ + δ₂ y₁ := by
      have hd := hne y₁
      rcases zmod2_eq_zero_or_one (δ₁ y₁) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (δ₂ y₁) with h2 | h2
      · exact (hd (h1.trans h2.symm)).elim
      · rw [h1, h2]
        rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one x₂ with rfl | rfl <;> decide
      · rw [h1, h2]
        rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one x₂ with rfl | rfl <;> decide
      · exact (hd (h1.trans h2.symm)).elim
    have hdiff : x₂ = x₁ + 0 ∨ x₂ = x₁ + 1 := by
      rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one x₂ with rfl | rfl <;> decide
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hdiff with hd | hd
      · exact Or.inl ⟨hd, rfl⟩
      · exact Or.inr ⟨hd, rfl⟩
      · exact Or.inl ⟨hd, rfl⟩
      · exact Or.inr ⟨hd, rfl⟩
    · have hy : y₂ = y₁ + 1 := by rcases h with ⟨-, hy⟩ | ⟨-, hy⟩ <;> exact hy
      rcases hcov with hx | hx
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩

private lemma isOneFactor_cayley_skewPerm {m : ℕ} (δ : ZMod m → ZMod 2) :
    (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}).IsOneFactor (skewPerm δ) := by
  rintro ⟨b, i⟩
  rw [addCayleyDigraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (b + δ i, i + 1) - (b, i) = (0, 1) ∨ (b + δ i, i + 1) - (b, i) = (1, 1)
  rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, Prod.mk.injEq, Prod.mk.injEq]
  rcases zmod2_eq_zero_or_one (δ i) with h | h <;> rw [h] <;> simp

/-- **Lemma 3.3 (, `main.tex:192–203`, $\overrightarrow{C}_m$-decomposition)**:
for every even integer `m ≥ 2`, $\overrightarrow{C}_m \wr \overline{K}_2$ decomposes into two
arc-disjoint spanning directed `m`-cycle factors $F_1$ and $F_2$. -/
theorem lem_3_3_wreath_cycle_m_decomposition {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ∃ F₁ F₂ : Digraph (Fin m × Fin 2),
      ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).IsArcDecomposition
        (Bool.rec F₁ F₂) ∧
        ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).IsDirectedCycleFactor m F₁ ∧
        ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).IsDirectedCycleFactor m F₂ := by
  have : NeZero m := ⟨by omega⟩
  let δ₁ : ZMod m → ZMod 2 := fun _ ↦ 0
  let δ₂ : ZMod m → ZMod 2 := fun _ ↦ 1
  let G₁ : Digraph (ZMod 2 × ZMod m) := ⟨fun p q ↦ q = skewPerm δ₁ p⟩
  let G₂ : Digraph (ZMod 2 × ZMod m) := ⟨fun p q ↦ q = skewPerm δ₂ p⟩
  have hsum₁ : ∑ x : ZMod m, δ₁ x = 0 := Finset.sum_const_zero
  have hsum₂ : ∑ x : ZMod m, δ₂ x = 0 := by
    dsimp only [δ₂]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one]
    exact (ZMod.natCast_eq_zero_iff m 2).mpr (even_iff_two_dvd.mp heven)
  have hfac₁ : (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}).IsDirectedCycleFactor m G₁ :=
    (Digraph.isDirectedCycleFactor_iff_exists_perm hm).mpr
      ⟨skewPerm δ₁, isOneFactor_cayley_skewPerm δ₁, minimalPeriod_skewPerm_of_sum_zero hsum₁, rfl⟩
  have hfac₂ : (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}).IsDirectedCycleFactor m G₂ :=
    (Digraph.isDirectedCycleFactor_iff_exists_perm hm).mpr
      ⟨skewPerm δ₂, isOneFactor_cayley_skewPerm δ₂, minimalPeriod_skewPerm_of_sum_zero hsum₂, rfl⟩
  have hdecomp := isArcDecomposition_cayley_skewPerm (δ₁ := δ₁) (δ₂ := δ₂)
    (fun _ ↦ by decide)
  let iso := (wreathCycleIsoAddCayley hm).symm
  have hrec :
      (Bool.rec (G₁.mapEquiv iso.toEquiv) (G₂.mapEquiv iso.toEquiv) :
        Bool → Digraph (Fin m × Fin 2)) =
        fun b : Bool ↦
          (Bool.rec (motive := fun _ ↦ Digraph (ZMod 2 × ZMod m)) G₁ G₂ b).mapEquiv
            iso.toEquiv := by
    funext b; cases b <;> rfl
  refine ⟨G₁.mapEquiv iso.toEquiv, G₂.mapEquiv iso.toEquiv, ?_, hfac₁.congr iso, hfac₂.congr iso⟩
  rw [hrec]
  exact hdecomp.congr iso

/-- **Lemma 3.3 (, `main.tex:204–211`, $\overrightarrow{C}_{2m}$-decomposition)**:
for every even integer `m ≥ 2`, $\overrightarrow{C}_m \wr \overline{K}_2$ decomposes into two
arc-disjoint spanning directed `(2 * m)`-cycle factors $F_3$ and $F_4$. -/
theorem lem_3_3_wreath_cycle_two_m_decomposition {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ∃ F₃ F₄ : Digraph (Fin m × Fin 2),
      ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).IsArcDecomposition
        (Bool.rec F₃ F₄) ∧
        ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).IsDirectedCycleFactor (2 * m)
          F₃ ∧
        ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).IsDirectedCycleFactor (2 * m)
          F₄ := by
  have : NeZero m := ⟨by omega⟩
  have h2m : 2 ≤ 2 * m := by omega
  let δ₃ : ZMod m → ZMod 2 := fun x ↦ if x = -1 then 1 else 0
  let δ₄ : ZMod m → ZMod 2 := fun x ↦ if x = -1 then 0 else 1
  let G₃ : Digraph (ZMod 2 × ZMod m) := ⟨fun p q ↦ q = skewPerm δ₃ p⟩
  let G₄ : Digraph (ZMod 2 × ZMod m) := ⟨fun p q ↦ q = skewPerm δ₄ p⟩
  have hsum₃ : ∑ x : ZMod m, δ₃ x = 1 := by
    simp [δ₃]
  have hsum₄ : ∑ x : ZMod m, δ₄ x = 1 := by
    have hadd : ∀ x : ZMod m, δ₃ x + δ₄ x = 1 := fun x ↦ by
      dsimp only [δ₃, δ₄]; split_ifs <;> rfl
    have htot : (∑ x : ZMod m, δ₃ x) + (∑ x : ZMod m, δ₄ x) = 0 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ ↦ hadd x, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_one]
      exact (ZMod.natCast_eq_zero_iff m 2).mpr (even_iff_two_dvd.mp heven)
    rw [hsum₃] at htot
    rcases zmod2_eq_zero_or_one (∑ x : ZMod m, δ₄ x) with hs | hs
    · rw [hs] at htot; exact absurd htot (by decide)
    · exact hs
  have hne : ∀ x : ZMod m, δ₃ x ≠ δ₄ x := fun x ↦ by
    dsimp only [δ₃, δ₄]; split_ifs <;> decide
  have hfac₃ :
      (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}).IsDirectedCycleFactor (2 * m) G₃ :=
    (Digraph.isDirectedCycleFactor_iff_exists_perm h2m).mpr
      ⟨skewPerm δ₃, isOneFactor_cayley_skewPerm δ₃, minimalPeriod_skewPerm_of_sum_one hsum₃, rfl⟩
  have hfac₄ :
      (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}).IsDirectedCycleFactor (2 * m) G₄ :=
    (Digraph.isDirectedCycleFactor_iff_exists_perm h2m).mpr
      ⟨skewPerm δ₄, isOneFactor_cayley_skewPerm δ₄, minimalPeriod_skewPerm_of_sum_one hsum₄, rfl⟩
  have hdecomp := isArcDecomposition_cayley_skewPerm hne
  let iso := (wreathCycleIsoAddCayley hm).symm
  have hrec :
      (Bool.rec (G₃.mapEquiv iso.toEquiv) (G₄.mapEquiv iso.toEquiv) :
        Bool → Digraph (Fin m × Fin 2)) =
        fun b : Bool ↦
          (Bool.rec (motive := fun _ ↦ Digraph (ZMod 2 × ZMod m)) G₃ G₄ b).mapEquiv
            iso.toEquiv := by
    funext b; cases b <;> rfl
  refine ⟨G₃.mapEquiv iso.toEquiv, G₄.mapEquiv iso.toEquiv, ?_, hfac₃.congr iso, hfac₄.congr iso⟩
  rw [hrec]
  exact hdecomp.congr iso

/-- **Lemma 3.3 (, `main.tex:192–211`)**:
for every even integer `m ≥ 2`, $\overrightarrow{C}_m \wr \overline{K}_2$ admits both a directed
`m`-cycle factorization and a directed `(2 * m)`-cycle factorization. -/
theorem lem_3_3_wreath_cycle_factorizations {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).HasDirectedCycleFactorization m ∧
      ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).HasDirectedCycleFactorization
        (2 * m) := by
  obtain ⟨F₁, F₂, hd₁, hf₁, hf₂⟩ := lem_3_3_wreath_cycle_m_decomposition hm heven
  obtain ⟨F₃, F₄, hd₂, hf₃, hf₄⟩ := lem_3_3_wreath_cycle_two_m_decomposition hm heven
  exact ⟨Digraph.HasDirectedCycleFactorization.of_isArcDecomposition hd₁ (Bool.rec hf₁ hf₂),
    Digraph.HasDirectedCycleFactorization.of_isArcDecomposition hd₂ (Bool.rec hf₃ hf₄)⟩

/-! ### 4. Lemma 3.4: $\{\overrightarrow{C}_m^1, \overrightarrow{C}_{2m}^2\}$-Factorization of
$\Gamma_m$ -/

private def gammaCyclePerm {m : ℕ} (c : ZMod 2) : Equiv.Perm (ZMod 2 × ZMod m) where
  toFun p := (p.1 + 1, if p.1 = c then p.2 else p.2 + 1)
  invFun p := (p.1 - 1, if p.1 - 1 = c then p.2 else p.2 - 1)
  left_inv := fun ⟨b, i⟩ ↦ by
    dsimp only
    rw [add_sub_cancel_right]
    split_ifs <;> simp
  right_inv := fun ⟨b, i⟩ ↦ by
    dsimp only
    rw [sub_add_cancel]
    split_ifs <;> simp

private lemma gammaCyclePerm_two_step {m : ℕ} (c : ZMod 2) (p : ZMod 2 × ZMod m) :
    gammaCyclePerm c (gammaCyclePerm c p) = (p.1, p.2 + 1) := by
  rcases p with ⟨b, i⟩
  dsimp only [gammaCyclePerm, Equiv.coe_fn_mk]
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide,
      show ¬ ((1 : ZMod 2) = 0) by decide]
  · simp [show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide,
      show ¬ ((0 : ZMod 2) = 1) by decide]
  · simp [show (1 : ZMod 2) + 1 = 0 by decide, show ¬ ((1 : ZMod 2) = 0) by decide]
  · simp [show (1 : ZMod 2) + 1 = 0 by decide, show ¬ ((0 : ZMod 2) = 1) by decide]

private lemma gammaCyclePerm_iterate_two_mul {m : ℕ} (c : ZMod 2) (t : ℕ) (p : ZMod 2 × ZMod m) :
    ((gammaCyclePerm c)^[2 * t]) p = (p.1, p.2 + (t : ZMod m)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 + 2 * t by omega, Function.iterate_add_apply, ih]
    change gammaCyclePerm c (gammaCyclePerm c (p.1, p.2 + (t : ZMod m))) = _
    rw [gammaCyclePerm_two_step, Nat.cast_succ, add_assoc]

private lemma gammaCyclePerm_fst_ne {m : ℕ} (c : ZMod 2) (p : ZMod 2 × ZMod m) :
    (gammaCyclePerm c p).1 ≠ p.1 := by
  rcases p with ⟨b, i⟩
  dsimp only [gammaCyclePerm, Equiv.coe_fn_mk]
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma minimalPeriod_gammaCyclePerm {m : ℕ} (hm : 2 ≤ m) (c : ZMod 2)
    (p : ZMod 2 × ZMod m) :
    Function.minimalPeriod (gammaCyclePerm c) p = 2 * m := by
  have : NeZero m := ⟨by omega⟩
  have hper_2m : Function.IsPeriodicPt (gammaCyclePerm c) (2 * m) p := by
    change ((gammaCyclePerm c)^[2 * m]) p = p
    rw [gammaCyclePerm_iterate_two_mul, ZMod.natCast_self, add_zero]
  have hdvd1 : Function.minimalPeriod (gammaCyclePerm c) p ∣ 2 * m := hper_2m.minimalPeriod_dvd
  have hdvd2 : 2 * m ∣ Function.minimalPeriod (gammaCyclePerm c) p := by
    have hfix : ((gammaCyclePerm c)^[Function.minimalPeriod (gammaCyclePerm c) p]) p = p :=
      Function.isPeriodicPt_minimalPeriod (gammaCyclePerm c) p
    rcases Nat.even_or_odd' (Function.minimalPeriod (gammaCyclePerm c) p) with ⟨t, hEq | hEq⟩
    · rw [hEq, gammaCyclePerm_iterate_two_mul] at hfix
      have ht0 : (t : ZMod m) = 0 := by simpa using congrArg Prod.snd hfix
      obtain ⟨q, rfl⟩ := (ZMod.natCast_eq_zero_iff t m).mp ht0
      exact ⟨q, by linear_combination hEq⟩
    · rw [hEq, Function.iterate_succ_apply', gammaCyclePerm_iterate_two_mul] at hfix
      have hfst : (gammaCyclePerm c (p.1, p.2 + (t : ZMod m))).1 = p.1 :=
        congrArg Prod.fst hfix
      exact (gammaCyclePerm_fst_ne c (p.1, p.2 + (t : ZMod m)) hfst).elim
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- **Lemma 3.4 (, `main.tex:215–221`, indexed arc-decomposition form)**:
for every integer `m ≥ 2`, $\Gamma_m = (\overrightarrow{C}_m \wr \overline{K}_2) \oplus m K_2^*$
(`gammaDigraph m`) decomposes into `1` spanning directed `m`-cycle factor and `2` spanning directed
`(2 * m)`-cycle factors. -/
theorem lem_3_4_gamma_decomposition {m : ℕ} (hm : 2 ≤ m) :
    ∃ (Fm : Fin 1 → Digraph (Fin m × Fin 2)) (F2m : Fin 2 → Digraph (Fin m × Fin 2)),
      (gammaDigraph m).IsArcDecomposition (Sum.elim Fm F2m) ∧
        (∀ i, (gammaDigraph m).IsDirectedCycleFactor m (Fm i)) ∧
        (∀ j, (gammaDigraph m).IsDirectedCycleFactor (2 * m) (F2m j)) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  have h2m : 2 ≤ 2 * m := by omega
  let Dγ : Digraph (ZMod 2 × ZMod m) :=
    addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 0), (1, 1)}
  let Gm : Fin 1 → Digraph (ZMod 2 × ZMod m) :=
    fun _ ↦ ⟨fun p q ↦ q = skewPerm (fun _ ↦ 0) p⟩
  let G2m : Fin 2 → Digraph (ZMod 2 × ZMod m) :=
    fun j ↦ ⟨fun p q ↦ q = gammaCyclePerm (j.val : ZMod 2) p⟩
  let outPt : Fin 1 ⊕ Fin 2 → ZMod 2 × ZMod m → ZMod 2 × ZMod m :=
    Sum.elim (fun _ ↦ skewPerm (fun _ ↦ 0)) (fun j ↦ gammaCyclePerm (j.val : ZMod 2))
  have hadj_out : ∀ z p q, (Sum.elim Gm G2m z).Adj p q ↔ q = outPt z p := by
    rintro (i | j) p q <;> rfl
  have hdecomp : Dγ.IsArcDecomposition (Sum.elim Gm G2m) := by
    refine Digraph.isArcDecomposition_iff.mpr ⟨fun z₁ z₂ hne ↦ ?_, ?_⟩
    · dsimp only
      rw [disjoint_iff]
      ext p q
      simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
      rw [hadj_out, hadj_out]
      rintro ⟨h₁, h₂⟩
      have hEq : outPt z₁ p = outPt z₂ p := h₁.symm.trans h₂
      rcases p with ⟨b, y⟩
      rcases z₁ with i₁ | j₁ <;> rcases z₂ with i₂ | j₂
      · exact hne (congrArg Sum.inl (Subsingleton.elim i₁ i₂))
      · have hfst : b + 0 = (gammaCyclePerm (j₂.val : ZMod 2) (b, y)).1 :=
          congrArg Prod.fst hEq
        rw [add_zero] at hfst
        exact gammaCyclePerm_fst_ne (j₂.val : ZMod 2) (b, y) hfst.symm
      · have hfst : (gammaCyclePerm (j₁.val : ZMod 2) (b, y)).1 = b + 0 :=
          congrArg Prod.fst hEq
        rw [add_zero] at hfst
        exact gammaCyclePerm_fst_ne (j₁.val : ZMod 2) (b, y) hfst
      · fin_cases j₁ <;> fin_cases j₂
        · exact hne rfl
        · rcases zmod2_eq_zero_or_one b with rfl | rfl
          · have hsnd : y = y + 1 := congrArg Prod.snd hEq
            simp at hsnd
          · have hsnd : y + 1 = y := congrArg Prod.snd hEq
            simp at hsnd
        · rcases zmod2_eq_zero_or_one b with rfl | rfl
          · have hsnd : y + 1 = y := congrArg Prod.snd hEq
            simp at hsnd
          · have hsnd : y = y + 1 := congrArg Prod.snd hEq
            simp at hsnd
        · exact hne rfl
    · ext ⟨b₁, y₁⟩ ⟨b₂, y₂⟩
      simp only [Digraph.iSup_adj, hadj_out, Sum.exists, Fin.exists_fin_one, Fin.exists_fin_two,
        Dγ, addCayleyDigraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk,
        outPt, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Nat.cast_zero, Fin.val_one,
        Nat.cast_one, skewPerm, gammaCyclePerm, Equiv.coe_fn_mk]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h0sub1 : (0 : ZMod 2) - 1 = 1 := by decide
      rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
      · simp [h01, sub_eq_iff_eq_add']
      · simp [h01, h10, sub_eq_iff_eq_add']
      · simp only [add_zero, h11, h0sub1, Prod.mk.injEq, h01, h10, false_and, true_and,
          ↓reduceIte, false_or, sub_eq_iff_eq_add']
        exact or_comm
      · simp [h10, h10.symm, h11, sub_eq_iff_eq_add']
  have hGm : ∀ i : Fin 1, Dγ.IsDirectedCycleFactor m (Gm i) := fun i ↦ by
    refine (Digraph.isDirectedCycleFactor_iff_exists_perm hm).mpr
      ⟨skewPerm (fun _ ↦ 0), fun p ↦ hdecomp.le (Sum.inl i) rfl, ?_, rfl⟩
    exact minimalPeriod_skewPerm_of_sum_zero Finset.sum_const_zero
  have hG2m : ∀ j : Fin 2, Dγ.IsDirectedCycleFactor (2 * m) (G2m j) := fun j ↦ by
    refine (Digraph.isDirectedCycleFactor_iff_exists_perm h2m).mpr
      ⟨gammaCyclePerm (j.val : ZMod 2), fun p ↦ hdecomp.le (Sum.inr j) rfl, ?_, rfl⟩
    exact minimalPeriod_gammaCyclePerm hm (j.val : ZMod 2)
  let iso := (gammaDigraphIsoAddCayley hm).symm
  let Fm : Fin 1 → Digraph (Fin m × Fin 2) := fun i ↦ (Gm i).mapEquiv iso.toEquiv
  let F2m : Fin 2 → Digraph (Fin m × Fin 2) := fun j ↦ (G2m j).mapEquiv iso.toEquiv
  have hSum : Sum.elim Fm F2m = fun z ↦ (Sum.elim Gm G2m z).mapEquiv iso.toEquiv := by
    funext z; rcases z with i | j <;> rfl
  refine ⟨Fm, F2m, ?_, fun i ↦ (hGm i).congr iso, fun j ↦ (hG2m j).congr iso⟩
  rw [hSum]
  exact hdecomp.congr iso

/-- **Lemma 3.4 (, `main.tex:215–221`)**:
for every integer `m ≥ 2`, $\Gamma_m$ (`gammaDigraph m`) admits a
$\{\overrightarrow{C}_m^1, \overrightarrow{C}_{2m}^2\}$-factorization. -/
theorem lem_3_4_gamma_factorization {m : ℕ} (hm : 2 ≤ m) :
    (gammaDigraph m).HasTwoDirectedCycleFactorization m 1 (2 * m) 2 := by
  obtain ⟨Fm, F2m, hdecomp, hFm, hF2m⟩ := lem_3_4_gamma_decomposition hm
  exact Digraph.hasTwoDirectedCycleFactorization_iff.mpr
    ⟨hm, by omega, Fm, F2m, hdecomp, hFm, hF2m⟩

end Papers.arxiv_2209_14588

end
