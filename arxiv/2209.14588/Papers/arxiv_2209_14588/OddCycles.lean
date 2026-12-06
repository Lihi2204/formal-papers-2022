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
import Papers.arxiv_2209_14588.OddAppendix

/-!
# Section 4: Odd Cycle Sizes (`arXiv:2209.14588v1`)

This module formalizes Section 4 (*Odd Cycle Sizes*, `main.tex:267–315`) of Fatih Yetgin, Uğur
Odabaşı, and Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes*
(`arXiv:2209.14588v1`), establishing the main blow-up construction for odd cycle lengths and
solving $\mathrm{HWP}^*(v; m^r, n^s)$ for `(m, n) ∈ {(3, 5), (3, 15), (5, 15)}` and odd `v`:

1. **Lemma 4.1 (`lem_4_1_odd_main_construction`, `main.tex:271–284`)**:
   for odd `m, n ≥ 3` with `3 ∣ h` (`h = Nat.lcm m n`), if $\mathrm{HWP}^*(h; m^{r'}, n^{s'})$
   has a solution whenever `r' + s' + 1 = h`, then $\mathrm{HWP}^*(hx; m^r, n^s)$ has a solution
   for every odd `x` and `r + s + 1 = hx`, proved via Kirkman decompositions of
   $K_x^* \wr \overline{K}_3$ into $K_3^*$-factors, wreath blow-ups into $K_{(h/3 : 3)}^*$-factors,
   and Liu's equipartite cycle-factorization theorem (`thm_2_4_liu_equipartite`).
2. **Lemma 4.2 (`lem_4_2_odd_15` and `lem_4_2_odd_15_unconditional`, `main.tex:286–294`)**:
   first proved with the paper's exact four excluded parameter tuples via Theorem 1.1
   (`thm_1_1_directed_oberwolfach`), Adams–Billington–Bryant–El-Zanati (`hasUndirectedHWP_15`) +
   Observation 2.1 (`obs_2_1_directed_of_undirected`), and the Appendix certificates
   (`hasDirectedHWP_15_appendix_odd`), and then strengthened unconditionally to all `(r, s)` using
   `hasDirectedHWP_15_four_remaining`.
3. **Theorem 4.3 (`thm_4_3_odd_sufficiency`, `thm_4_3_odd_cycles_iff`, and
   `thm_4_3_odd_cycles_all_iff`, `main.tex:298–311`)**:
   sufficiency whenever `Odd v`, `r + s + 1 = v`, and `15 ∣ v`; exact `15 ∣ v` characterization
   for positive multiplicities `0 < r` and `0 < s` across all odd `v`; and the complete all-`(r, s)`
   characterization including the uniform boundary cases `r = 0` and `s = 0`.
-/

public section

open Finset Function

namespace Papers.arxiv_2209_14588

/-! ### 1. Private Decomposition and Equipartite Helpers for Lemma 4.1 -/

private lemma isEdgeDecomposition_toDigraph {V ι : Type*} {G : SimpleGraph V}
    {H : ι → SimpleGraph V} (h : G.IsEdgeDecomposition H) :
    G.toDigraph.IsArcDecomposition (fun i ↦ (H i).toDigraph) := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff, ← SimpleGraph.toDigraph_inf, (h.pairwise_disjoint hij).eq_bot,
      SimpleGraph.toDigraph_bot]
  · ext u v
    simp only [Digraph.iSup_adj, SimpleGraph.toDigraph_adj, h.adj_iff]

private lemma isArcDecomposition_disjointCopies {ι V κ : Type*} {D : Digraph V}
    {G : κ → Digraph V} (h : D.IsArcDecomposition G) :
    (Digraph.disjointCopies ι D).IsArcDecomposition
      (fun k ↦ Digraph.disjointCopies ι (G k)) := by
  rw [Digraph.isArcDecomposition_iff]
  refine ⟨fun k₁ k₂ hne ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff]
    ext ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
    simp only [Digraph.inf_adj, Digraph.bot_adj, Digraph.disjointCopies_adj, iff_false]
    rintro ⟨⟨-, h₁⟩, -, h₂⟩
    exact absurd (h.adj_unique h₁ h₂) hne
  · ext ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
    simp [Digraph.iSup_adj, Digraph.disjointCopies_adj, h.adj_iff, exists_and_left]

private lemma outDegree_completeEquipartiteSymmDigraph_three (t : ℕ) (p : Fin 3 × Fin t) :
    (completeEquipartiteSymmDigraph t 3).outDegree p = 2 * t := by
  classical
  rw [Digraph.outDegree_def]
  have hset :
      (completeEquipartiteSymmDigraph t 3).outNeighborSet p =
        (((Finset.univ.erase p.1) ×ˢ (Finset.univ : Finset (Fin t)) :
          Finset (Fin 3 × Fin t)) : Set (Fin 3 × Fin t)) := by
    ext ⟨i, u⟩
    simp [Digraph.mem_outNeighborSet_iff, ne_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]

private def completeEquipartiteOneThreeIsoTop :
    (completeEquipartiteSymmDigraph 1 3).Iso ((⊤ : SimpleGraph (Fin 3)).toDigraph) where
  toEquiv :=
    { toFun := Prod.fst
      invFun := fun i ↦ (i, 0)
      left_inv := fun ⟨i, u⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {p q} := by
    simp [completeEquipartiteSymmDigraph_adj]

private lemma completeEquipartite_three_odd_decomposition {t c : ℕ}
    (ht : 1 ≤ t) (ht_odd : Odd t) (hc : 3 ≤ c) (hdvd : c ∣ t * 3) :
    ∃ Fc : Fin (2 * t) → Digraph (Fin 3 × Fin t),
      (completeEquipartiteSymmDigraph t 3).IsArcDecomposition Fc ∧
        ∀ i, (completeEquipartiteSymmDigraph t 3).IsDirectedCycleFactor c (Fc i) := by
  have : Nonempty (Fin 3 × Fin t) := ⟨(0, ⟨0, by omega⟩)⟩
  have hcf : (completeEquipartiteSymmDigraph t 3).HasDirectedCycleFactorization c := by
    by_cases ht1 : t = 1
    · subst ht1
      have hc_le : c ≤ 3 := Nat.le_of_dvd (by decide) (by simpa using hdvd)
      have hc3 : c = 3 := by omega
      subst hc3
      exact completeEquipartiteOneThreeIsoTop.hasDirectedCycleFactorization_iff.mpr
        Digraph.hasDirectedCycleFactorization_three_fin3
    · have ht2 : 2 ≤ t := by omega
      have hliu : (SimpleGraph.completeEquipartiteGraph 3 t).HasCycleFactorization c := by
        rw [thm_2_4_liu_equipartite hc ht2 (by decide : 2 ≤ 3)]
        refine ⟨hdvd, ⟨t, by ring⟩, fun h ↦ by omega, ?_, ?_, ?_, ?_⟩
        · intro h
          have ht_eq : t = 2 := congrArg Prod.fst h
          rcases ht_odd with ⟨q, hq⟩
          omega
        · intro h
          have ht_eq : t = 6 := congrArg Prod.fst h
          rcases ht_odd with ⟨q, hq⟩
          omega
        · intro h
          have h36 : (3 : ℕ) = 6 := congrArg (fun z ↦ z.2.1) h
          omega
        · intro h
          have h32 : (3 : ℕ) = 2 := congrArg (fun z ↦ z.2.1) h
          omega
      rw [completeEquipartiteSymmDigraph_def]
      exact hliu.toDigraph_hasDirectedCycleFactorization
  exact (hcf.exists_fin_of_outDegree (outDegree_completeEquipartiteSymmDigraph_three t)).2

private lemma hasTwoDirectedCycleFactorization_of_base_and_blocks
    {V : Type*} {D F₀ W₀ : Digraph V} {m n r' s' d a b r s : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hr_eq : r = r' + d * a) (hs_eq : s = s' + d * b)
    (hDW : D.IsArcDecomposition (Bool.rec F₀ W₀))
    {Fm₀ : Fin r' → Digraph V} {Fn₀ : Fin s' → Digraph V}
    (hF₀ : F₀.IsArcDecomposition (Sum.elim Fm₀ Fn₀))
    (hFm₀ : ∀ i, D.IsDirectedCycleFactor m (Fm₀ i))
    (hFn₀ : ∀ j, D.IsDirectedCycleFactor n (Fn₀ j))
    {F_blk : Fin a ⊕ Fin b → Digraph V}
    (hW₀ : W₀.IsArcDecomposition F_blk)
    {Km : Fin a → Fin d → Digraph V}
    (hKm_decomp : ∀ p, (F_blk (Sum.inl p)).IsArcDecomposition (Km p))
    (hKm_fac : ∀ p u, D.IsDirectedCycleFactor m (Km p u))
    {Kn : Fin b → Fin d → Digraph V}
    (hKn_decomp : ∀ q, (F_blk (Sum.inr q)).IsArcDecomposition (Kn q))
    (hKn_fac : ∀ q u, D.IsDirectedCycleFactor n (Kn q u)) :
    D.HasTwoDirectedCycleFactorization m r n s := by
  let G_blk : Fin a ⊕ Fin b → Fin d → Digraph V := Sum.elim Km Kn
  have hG_blk : ∀ z, (F_blk z).IsArcDecomposition (G_blk z) := fun z ↦ by
    cases z with
    | inl p => exact hKm_decomp p
    | inr q => exact hKn_decomp q
  have hW_sig : W₀.IsArcDecomposition (fun z : Σ _ : Fin a ⊕ Fin b, Fin d ↦ G_blk z.1 z.2) :=
    hW₀.sigma hG_blk
  let κ : Bool → Type := Bool.rec (Fin r' ⊕ Fin s') (Σ _ : Fin a ⊕ Fin b, Fin d)
  let G_top : ∀ b₀ : Bool, κ b₀ → Digraph V :=
    Bool.rec (motive := fun b₀ ↦ κ b₀ → Digraph V) (Sum.elim Fm₀ Fn₀)
      (fun z ↦ G_blk z.1 z.2)
  have hG_top : ∀ b₀ : Bool,
      (Bool.rec (motive := fun _ ↦ Digraph V) F₀ W₀ b₀).IsArcDecomposition (G_top b₀) :=
    fun b₀ ↦ by
      cases b₀
      · exact hF₀
      · exact hW_sig
  have hD_sig : D.IsArcDecomposition (fun p : Σ b₀, κ b₀ ↦ G_top p.1 p.2) :=
    hDW.sigma hG_top
  let em : Fin r ≃ Fin r' ⊕ Fin a × Fin d :=
    (finCongr hr_eq).trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))))
  let en : Fin s ≃ Fin s' ⊕ Fin b × Fin d :=
    (finCongr hs_eq).trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))))
  let e_mid : (Fin r' ⊕ Fin a × Fin d) ⊕ (Fin s' ⊕ Fin b × Fin d) ≃ Σ b₀, κ b₀ :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl i) => ⟨false, Sum.inl i⟩
        | Sum.inl (Sum.inr (p, u)) => ⟨true, ⟨Sum.inl p, u⟩⟩
        | Sum.inr (Sum.inl j) => ⟨false, Sum.inr j⟩
        | Sum.inr (Sum.inr (q, u)) => ⟨true, ⟨Sum.inr q, u⟩⟩
      invFun := fun y ↦ match y with
        | ⟨false, Sum.inl i⟩ => Sum.inl (Sum.inl i)
        | ⟨false, Sum.inr j⟩ => Sum.inr (Sum.inl j)
        | ⟨true, ⟨Sum.inl p, u⟩⟩ => Sum.inl (Sum.inr (p, u))
        | ⟨true, ⟨Sum.inr q, u⟩⟩ => Sum.inr (Sum.inr (q, u))
      left_inv := fun x ↦ by
        rcases x with (i | ⟨p, u⟩) | (j | ⟨q, u⟩) <;> rfl
      right_inv := fun y ↦ by
        rcases y with ⟨false | true, z⟩
        · rcases z with i | j <;> rfl
        · rcases z with ⟨p | q, u⟩ <;> rfl }
  let e_all : Fin r ⊕ Fin s ≃ Σ b₀, κ b₀ := (Equiv.sumCongr em en).trans e_mid
  let Fm : Fin r → Digraph V := fun i ↦ match em i with
    | Sum.inl i' => Fm₀ i'
    | Sum.inr (p, u) => Km p u
  let Fn : Fin s → Digraph V := fun j ↦ match en j with
    | Sum.inl j' => Fn₀ j'
    | Sum.inr (q, u) => Kn q u
  have hcomp : (fun p : Σ b₀, κ b₀ ↦ G_top p.1 p.2) ∘ e_all = Sum.elim Fm Fn := by
    funext x
    cases x with
    | inl i =>
      change G_top (e_mid (Sum.inl (em i))).1 (e_mid (Sum.inl (em i))).2 = Fm i
      dsimp only [Fm]
      rcases em i with i' | ⟨p, u⟩ <;> rfl
    | inr j =>
      change G_top (e_mid (Sum.inr (en j))).1 (e_mid (Sum.inr (en j))).2 = Fn j
      dsimp only [Fn]
      rcases en j with j' | ⟨q, u⟩ <;> rfl
  refine Digraph.hasTwoDirectedCycleFactorization_iff.mpr
    ⟨hm, hn, Fm, Fn, hcomp ▸ hD_sig.comp_equiv e_all, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [Fm]
    rcases em i with i' | ⟨p, u⟩
    · exact hFm₀ i'
    · exact hKm_fac p u
  · dsimp only [Fn]
    rcases en j with j' | ⟨q, u⟩
    · exact hFn₀ j'
    · exact hKn_fac q u

/-! ### 2. Lemma 4.1: Main Blow-Up Construction for Odd Cycle Sizes (`main.tex:271–284`) -/

/-- **Lemma 4.1 (, `main.tex:271–284`)**:
let `m ≥ 3` and `n ≥ 3` be odd integers with `h = Nat.lcm m n` divisible by `3`. If
$\mathrm{HWP}^*(h; m^{r'}, n^{s'})$ has a solution for every `r', s'` satisfying
`r' + s' + 1 = h`, then $\mathrm{HWP}^*(hx; m^r, n^s)$ has a solution for every odd integer `x`
and all `r, s` satisfying `r + s + 1 = hx`. -/
theorem lem_4_1_odd_main_construction {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hm_odd : Odd m) (hn_odd : Odd n) (hdiv3 : 3 ∣ Nat.lcm m n)
    (hbase : ∀ r' s' : ℕ, r' + s' + 1 = Nat.lcm m n →
      HasDirectedHWP (Nat.lcm m n) m r' n s')
    {r s x : ℕ} (hx_odd : Odd x) (hrs : r + s + 1 = Nat.lcm m n * x) :
    HasDirectedHWP (Nat.lcm m n * x) m r n s := by
  classical
  set h := Nat.lcm m n
  have hh_pos : 0 < h := Nat.lcm_pos (by omega) (by omega)
  have hh3 : 3 ≤ h := Nat.le_of_dvd hh_pos hdiv3
  have hh_odd : Odd h := Odd.of_dvd_nat (hm_odd.mul hn_odd) (Nat.lcm_dvd_mul m n)
  set t := h / 3
  have h3t : 3 * t = h := Nat.mul_div_cancel' hdiv3
  have ht_pos : 1 ≤ t := by omega
  have ht_odd : Odd t := (Nat.odd_mul.mp (h3t.symm ▸ hh_odd)).2
  by_cases hx1 : x = 1
  · subst hx1
    simpa only [Nat.mul_one] using hbase r s (by simpa only [Nat.mul_one] using hrs)
  · have hx3 : 3 ≤ x := by
      rcases hx_odd with ⟨q, hq⟩
      omega
    have hhx2 : 2 ≤ h * x := by nlinarith
    rw [hasDirectedHWP_iff]
    refine ⟨hhx2, ?_⟩
    let D₀ : Digraph (Fin x × Fin h) := (⊤ : SimpleGraph (Fin x × Fin h)).toDigraph
    let iso_vx : D₀.Iso (completeSymmDigraph (h * x)) :=
      { toEquiv := (Equiv.prodComm (Fin x) (Fin h)).trans finProdFinEquiv
        map_rel_iff' := fun {p q} ↦ by simp [D₀, completeSymmDigraph_adj] }
    rw [← iso_vx.hasTwoDirectedCycleFactorization_iff]
    let F₀ : Digraph (Fin x × Fin h) := Digraph.disjointCopies (Fin x) (completeSymmDigraph h)
    let W₀ : Digraph (Fin x × Fin h) :=
      ((⊤ : SimpleGraph (Fin x)).toDigraph).lexProd (⊥ : Digraph (Fin h))
    have hprod : D₀.IsArcDecomposition (Bool.rec F₀ W₀) := by
      simpa only [D₀, F₀, W₀, completeSymmDigraph_def] using
        Digraph.isArcDecomposition_complete_prod (Fin x) (Fin h)
    -- Step 1: Decompose W₀ into k = (3x - 3) / 2 copies of K_{(t:3)}^* via Kirkman.
    set k := (3 * x - 3) / 2
    have h2k : 2 * k + 3 = 3 * x := by
      rcases hx_odd with ⟨q, hq⟩
      omega
    obtain ⟨KF, hKF_decomp, hKF_fac⟩ :=
      PaperLib.SimpleGraph.kirkman_lexProd_bot_three_decomposition hx3 hx_odd
    let W_mid : Digraph (Fin x × Fin 3) :=
      ((⊤ : SimpleGraph (Fin x)).toDigraph).lexProd (⊥ : Digraph (Fin 3))
    have hKF_arc : W_mid.IsArcDecomposition (fun j ↦ (KF j).toDigraph) := by
      dsimp only [W_mid]
      rw [← Digraph.toDigraph_lexProd_bot]
      exact isEdgeDecomposition_toDigraph hKF_decomp
    have hKF_dfac : ∀ j : Fin k, W_mid.IsHFactor (completeSymmDigraph 3) ((KF j).toDigraph) := by
      intro j
      dsimp only [W_mid]
      rw [← Digraph.toDigraph_lexProd_bot, completeSymmDigraph_def]
      exact (hKF_fac j).toDigraph
    let W_src : Digraph ((Fin x × Fin 3) × Fin t) := W_mid.lexProd (⊥ : Digraph (Fin t))
    have hW_src_decomp :
        W_src.IsArcDecomposition (fun j ↦ ((KF j).toDigraph).lexProd (⊥ : Digraph (Fin t))) :=
      hKF_arc.lexProd_bot (Fin t)
    have hW_src_fac : ∀ j : Fin k,
        W_src.IsHFactor (completeEquipartiteSymmDigraph t 3)
          (((KF j).toDigraph).lexProd (⊥ : Digraph (Fin t))) := by
      intro j
      rw [← top_lexProd_bot_eq_completeEquipartiteSymmDigraph 3 t]
      exact (hKF_dfac j).lexProd_bot (Fin t)
    let botIso : ((⊥ : Digraph (Fin 3)).lexProd (⊥ : Digraph (Fin t))).Iso (⊥ : Digraph (Fin h)) :=
      { toEquiv := finProdFinEquiv.trans (finCongr h3t)
        map_rel_iff' := by simp }
    let isoW : W_src.Iso W₀ :=
      (Digraph.Iso.lexProdAssoc ((⊤ : SimpleGraph (Fin x)).toDigraph)
        (⊥ : Digraph (Fin 3)) (⊥ : Digraph (Fin t))).trans
          (Digraph.Iso.lexProdCongr (RelIso.refl _) botIso)
    let F_kirk : Fin k → Digraph (Fin x × Fin h) :=
      fun j ↦ (((KF j).toDigraph).lexProd (⊥ : Digraph (Fin t))).mapEquiv isoW.toEquiv
    have hW₀_decomp : W₀.IsArcDecomposition F_kirk := hW_src_decomp.congr isoW
    have hF_kirk_fac : ∀ j : Fin k, D₀.IsHFactor (completeEquipartiteSymmDigraph t 3) (F_kirk j) :=
      fun j ↦ ((hW_src_fac j).congr isoW).mono (hprod.le true)
    -- Step 2: Uniform directed m-cycle and n-cycle decompositions of K_{(t:3)}^* via Liu.
    have hm_dvd_t3 : m ∣ t * 3 := by
      rw [mul_comm, h3t]
      exact Nat.dvd_lcm_left m n
    have hn_dvd_t3 : n ∣ t * 3 := by
      rw [mul_comm, h3t]
      exact Nat.dvd_lcm_right m n
    obtain ⟨Em, hEm_decomp, hEm_fac⟩ :=
      completeEquipartite_three_odd_decomposition ht_pos ht_odd hm hm_dvd_t3
    obtain ⟨En, hEn_decomp, hEn_fac⟩ :=
      completeEquipartite_three_odd_decomposition ht_pos ht_odd hn hn_dvd_t3
    -- Step 3: Split r = r' + (2t)a and s = s' + (2t)b with a + b = k and r' + s' + 1 = h.
    set d := 2 * t
    set a := min (r / d) k
    set b := k - a
    set r' := r - d * a
    set s' := h - 1 - r'
    have hab : a + b = k := Nat.add_sub_of_le (Nat.min_le_right _ _)
    have hda_le : d * a ≤ r :=
      Nat.le_trans (Nat.mul_le_mul_left d (Nat.min_le_left _ _)) (Nat.mul_div_le r d)
    have hr_eq : r = r' + d * a := by omega
    have h_dk : h + d * k = h * x := by
      calc
        h + d * k = t * (2 * k + 3) := by rw [← h3t]; dsimp only [d]; ring
        _ = t * (3 * x) := by rw [h2k]
        _ = h * x := by rw [← h3t]; ring
    have hr'_le : r' ≤ h - 1 := by
      change r - d * a ≤ h - 1
      by_cases hle : r / d ≤ k
      · have ha_eq : a = r / d := Nat.min_eq_left hle
        rw [ha_eq]
        have hmod : r % d < d := Nat.mod_lt r (by omega)
        have hdiv_eq := Nat.div_add_mod r d
        have hd_def : d = 2 * t := rfl
        omega
      · have ha_eq : a = k := Nat.min_eq_right (by omega)
        rw [ha_eq]
        omega
    have hrs' : r' + s' + 1 = h := by omega
    have hs_eq : s = s' + d * b := by
      have hdk_ab : d * a + d * b = d * k := by rw [← Nat.mul_add, hab]
      omega
    -- Step 4: Instantiate F₀ from hbase and lift Em / En across the a + b Kirkman blocks.
    obtain ⟨Fm_h, Fn_h, h_hdecomp, hFm_h, hFn_h⟩ :=
      (Digraph.hasTwoDirectedCycleFactorization_iff.mp
        (hasDirectedHWP_iff.mp (hbase r' s' hrs')).2).2.2
    have : Nonempty (Fin x) := ⟨⟨0, by omega⟩⟩
    let Fm₀ : Fin r' → Digraph (Fin x × Fin h) := fun i ↦ Digraph.disjointCopies (Fin x) (Fm_h i)
    let Fn₀ : Fin s' → Digraph (Fin x × Fin h) := fun j ↦ Digraph.disjointCopies (Fin x) (Fn_h j)
    have hF₀_decomp : F₀.IsArcDecomposition (Sum.elim Fm₀ Fn₀) := by
      have hcop := isArcDecomposition_disjointCopies (ι := Fin x) h_hdecomp
      have hfun : (fun z ↦ Digraph.disjointCopies (Fin x) (Sum.elim Fm_h Fn_h z)) =
          Sum.elim Fm₀ Fn₀ := by
        funext z; cases z <;> rfl
      exact hfun ▸ hcop
    have hFm₀_fac : ∀ i, D₀.IsDirectedCycleFactor m (Fm₀ i) := fun i ↦
      Digraph.isDirectedCycleFactor_iff.mpr ⟨by omega,
        ((hFm_h i).isHFactor.disjointCopies (Fin x)).mono (hprod.le false)⟩
    have hFn₀_fac : ∀ j, D₀.IsDirectedCycleFactor n (Fn₀ j) := fun j ↦
      Digraph.isDirectedCycleFactor_iff.mpr ⟨by omega,
        ((hFn_h j).isHFactor.disjointCopies (Fin x)).mono (hprod.le false)⟩
    let e_ab : Fin a ⊕ Fin b ≃ Fin k := finSumFinEquiv.trans (finCongr hab)
    let F_blk : Fin a ⊕ Fin b → Digraph (Fin x × Fin h) := F_kirk ∘ e_ab
    have hW₀_blk : W₀.IsArcDecomposition F_blk := hW₀_decomp.comp_equiv e_ab
    have hKm_ex : ∀ p : Fin a, ∃ G' : Fin d → Digraph (Fin x × Fin h),
        (F_blk (Sum.inl p)).IsArcDecomposition G' ∧
          ∀ u, D₀.IsDirectedCycleFactor m (G' u) := by
      intro p
      obtain ⟨G', hG'_decomp, hG'_fac⟩ :=
        (hF_kirk_fac (e_ab (Sum.inl p))).lift_isArcDecomposition hEm_decomp
          (fun u ↦ (hEm_fac u).isHFactor)
      exact ⟨G', hG'_decomp, fun u ↦ Digraph.isDirectedCycleFactor_iff.mpr ⟨by omega, hG'_fac u⟩⟩
    have hKn_ex : ∀ q : Fin b, ∃ G' : Fin d → Digraph (Fin x × Fin h),
        (F_blk (Sum.inr q)).IsArcDecomposition G' ∧
          ∀ u, D₀.IsDirectedCycleFactor n (G' u) := by
      intro q
      obtain ⟨G', hG'_decomp, hG'_fac⟩ :=
        (hF_kirk_fac (e_ab (Sum.inr q))).lift_isArcDecomposition hEn_decomp
          (fun u ↦ (hEn_fac u).isHFactor)
      exact ⟨G', hG'_decomp, fun u ↦ Digraph.isDirectedCycleFactor_iff.mpr ⟨by omega, hG'_fac u⟩⟩
    exact hasTwoDirectedCycleFactorization_of_base_and_blocks (by omega) (by omega) hr_eq hs_eq
      hprod hF₀_decomp hFm₀_fac hFn₀_fac hW₀_blk
      (fun p ↦ (Classical.choose_spec (hKm_ex p)).1)
      (fun p u ↦ (Classical.choose_spec (hKm_ex p)).2 u)
      (fun q ↦ (Classical.choose_spec (hKn_ex q)).1)
      (fun q u ↦ (Classical.choose_spec (hKn_ex q)).2 u)

/-! ### 3. Lemma 4.2: Order-15 Base Characterization (`main.tex:286–294`) -/

private lemma oddCyclePairs_props {m n : ℕ} (hpair : (m, n) ∈ oddCyclePairs) :
    3 ≤ m ∧ 3 ≤ n ∧ Odd m ∧ Odd n ∧ m ∣ 15 ∧ n ∣ 15 ∧ Nat.lcm m n = 15 := by
  rcases mem_oddCyclePairs_iff.mp hpair with h | h | h <;>
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma hasDirectedHWP_odd_zero_right {v m r n : ℕ}
    (hv2 : 2 ≤ v) (hv_odd : Odd v) (hm3 : 3 ≤ m) (hm_odd : Odd m) (hn2 : 2 ≤ n)
    (hdvd : m ∣ v) (hr : r + 1 = v) :
    HasDirectedHWP v m r n 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    subst hk_zero
    omega
  have hk_odd : Odd k := (Nat.odd_mul.mp hv_odd).2
  have hne4 : (m, k) ≠ (4, 1) := by
    intro h
    rcases Prod.mk.inj h with ⟨rfl, -⟩
    rcases hm_odd with ⟨q, hq⟩
    omega
  have hne6 : (m, k) ≠ (6, 1) := by
    intro h
    rcases Prod.mk.inj h with ⟨rfl, -⟩
    rcases hm_odd with ⟨q, hq⟩
    omega
  have hOP : HasDirectedOP m k :=
    (thm_1_1_directed_oberwolfach hk1 (Or.inr ⟨hm3, hm_odd, hk_odd⟩)).mpr ⟨hne4, hne6⟩
  have hres := hasDirectedHWP_of_hasDirectedOP_left hn2 hOP
  have hr_eq : m * k - 1 = r := by omega
  rwa [hr_eq] at hres

private lemma hasDirectedHWP_odd_zero_left {v m n s : ℕ}
    (hv2 : 2 ≤ v) (hv_odd : Odd v) (hm2 : 2 ≤ m) (hn3 : 3 ≤ n) (hn_odd : Odd n)
    (hdvd : n ∣ v) (hs : s + 1 = v) :
    HasDirectedHWP v m 0 n s :=
  (hasDirectedHWP_odd_zero_right hv2 hv_odd hn3 hn_odd hm2 hdvd hs).symm

/-- **Lemma 4.2 (, `main.tex:286–294`)**:
for `(m, n) ∈ {(3, 5), (3, 15), (5, 15)}` and nonnegative integers `r, s` outside the four
parameter tuples `r ∈ {11, 12, 13}` when `(m, n) = (3, 5)` and `r = 13` when `(m, n) = (3, 15)`,
$\mathrm{HWP}^*(15; m^r, n^s)$ has a solution if and only if `r + s = 14`. -/
theorem lem_4_2_odd_15 {m n r s : ℕ} (hpair : (m, n) ∈ oddCyclePairs)
    (hex : ¬ ((m, n) = (3, 5) ∧ (r = 11 ∨ r = 12 ∨ r = 13)) ∧
      ¬ ((m, n) = (3, 15) ∧ r = 13)) :
    HasDirectedHWP 15 m r n s ↔ r + s = 14 := by
  refine ⟨fun h ↦ ?_, fun hrs ↦ ?_⟩
  · have hnec := (lem_1_2_necessary h).2.2
    omega
  · obtain ⟨hm3, hn3, hm_odd, hn_odd, hm_dvd, hn_dvd, -⟩ := oddCyclePairs_props hpair
    by_cases hr0 : r = 0
    · subst hr0
      exact hasDirectedHWP_odd_zero_left (by decide) (by decide) (by omega) hn3 hn_odd hn_dvd
        (by omega)
    · by_cases hs0 : s = 0
      · subst hs0
        exact hasDirectedHWP_odd_zero_right (by decide) (by decide) hm3 hm_odd (by omega) hm_dvd
          (by omega)
      · by_cases hr_even : Even r
        · rcases hr_even with ⟨r₀, hr₀_eq⟩
          set s₀ := s / 2
          have hr_2 : r = 2 * r₀ := by omega
          have hs_2 : s = 2 * s₀ := by omega
          have hr₀_pos : 0 < r₀ := by omega
          have hs₀_pos : 0 < s₀ := by omega
          have hrs₀ : r₀ + s₀ = 7 := by omega
          have hne : (m, n, r₀, s₀) ≠ (3, 5, 6, 1) := by
            intro hbad
            have hm_eq : m = 3 := congrArg Prod.fst hbad
            have hn_eq : n = 5 := congrArg (fun z ↦ z.2.1) hbad
            have hr₀_6 : r₀ = 6 := congrArg (fun z ↦ z.2.2.1) hbad
            exact hex.1 ⟨Prod.ext hm_eq hn_eq, Or.inr (Or.inl (by omega))⟩
          have hundir := hasUndirectedHWP_15 hpair hr₀_pos hs₀_pos hrs₀ hne
          rw [hr_2, hs_2]
          exact obs_2_1_directed_of_undirected (by decide : Odd 15) hundir
        · have hr_odd : Odd r := Nat.not_even_iff_odd.mp hr_even
          have hex_odd : ¬ ((m, n) = (3, 5) ∧ (r = 11 ∨ r = 13)) ∧
              ¬ ((m, n) = (3, 15) ∧ r = 13) := by
            refine ⟨fun ⟨hmn, hr11_13⟩ ↦ hex.1 ⟨hmn, ?_⟩, hex.2⟩
            rcases hr11_13 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
          exact hasDirectedHWP_15_appendix_odd hpair hr_odd hrs hex_odd

/-- **Unconditional strengthening of Lemma 4.2 (`main.tex:286–294`)**:
combining `lem_4_2_odd_15` with the four remaining order-`15` certificates
`hasDirectedHWP_15_four_remaining`, for every `(m, n) ∈ {(3, 5), (3, 15), (5, 15)}` and all
nonnegative integers `r, s`, $\mathrm{HWP}^*(15; m^r, n^s)$ has a solution if and only if
`r + s = 14`. -/
theorem lem_4_2_odd_15_unconditional {m n r s : ℕ} (hpair : (m, n) ∈ oddCyclePairs) :
    HasDirectedHWP 15 m r n s ↔ r + s = 14 := by
  refine ⟨fun h ↦ ?_, fun hrs ↦ ?_⟩
  · have hnec := (lem_1_2_necessary h).2.2
    omega
  · by_cases hex : ¬ ((m, n) = (3, 5) ∧ (r = 11 ∨ r = 12 ∨ r = 13)) ∧
        ¬ ((m, n) = (3, 15) ∧ r = 13)
    · exact (lem_4_2_odd_15 hpair hex).mpr hrs
    · obtain ⟨h11, h12, h13_5, h13_15⟩ := hasDirectedHWP_15_four_remaining
      rw [not_and_or, Classical.not_not, Classical.not_not] at hex
      rcases hex with h1 | h2
      · rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
        rcases h1.2 with rfl | rfl | rfl
        · have hs3 : s = 3 := by omega
          exact hs3 ▸ h11
        · have hs2 : s = 2 := by omega
          exact hs2 ▸ h12
        · have hs1 : s = 1 := by omega
          exact hs1 ▸ h13_5
      · rcases h2 with ⟨hmn, rfl⟩
        rcases Prod.mk.inj hmn with ⟨rfl, rfl⟩
        have hs1 : s = 1 := by omega
        exact hs1 ▸ h13_15

/-! ### 4. Theorem 4.3: Main Theorem for Odd Cycle Sizes (`main.tex:298–311`) -/

/-- **Theorem 4.3, sufficiency (, `main.tex:298–311`)**:
for every odd integer `v`, `(m, n) ∈ {(3, 5), (3, 15), (5, 15)}`, and `r, s` satisfying
`r + s + 1 = v` and `15 ∣ v`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution. -/
theorem thm_4_3_odd_sufficiency {v m n r s : ℕ} (hv_odd : Odd v)
    (hpair : (m, n) ∈ oddCyclePairs) (hrs : r + s + 1 = v) (hdiv : 15 ∣ v) :
    HasDirectedHWP v m r n s := by
  obtain ⟨hm3, hn3, hm_odd, hn_odd, -, -, hlcm⟩ := oddCyclePairs_props hpair
  rcases hdiv with ⟨x, rfl⟩
  have hx_odd : Odd x := (Nat.odd_mul.mp hv_odd).2
  have hdiv3 : 3 ∣ Nat.lcm m n := by
    rw [hlcm]
    decide
  have hbase : ∀ r' s' : ℕ, r' + s' + 1 = Nat.lcm m n →
      HasDirectedHWP (Nat.lcm m n) m r' n s' := by
    intro r' s' hrs'
    rw [hlcm] at hrs' ⊢
    exact (lem_4_2_odd_15_unconditional hpair).mpr (by omega)
  have hmain := lem_4_1_odd_main_construction hm3 hn3 hm_odd hn_odd hdiv3 hbase hx_odd
    (hlcm.symm ▸ hrs)
  rwa [hlcm] at hmain

/-- **Theorem 4.3, positive-multiplicity characterization (, `main.tex:298–311`,
generalized to all odd `v` with `0 < r` and `0 < s`)**:
for every odd integer `v`, `(m, n) ∈ {(3, 5), (3, 15), (5, 15)}`, and positive integers
`0 < r` and `0 < s`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution if and only if
`r + s + 1 = v` and `15 ∣ v`. -/
theorem thm_4_3_odd_cycles_iff {v m n r s : ℕ} (hv_odd : Odd v)
    (hpair : (m, n) ∈ oddCyclePairs) (hr : 0 < r) (hs : 0 < s) :
    HasDirectedHWP v m r n s ↔ r + s + 1 = v ∧ 15 ∣ v := by
  refine ⟨fun h ↦ ?_, fun ⟨hrs, hdiv⟩ ↦ thm_4_3_odd_sufficiency hv_odd hpair hrs hdiv⟩
  obtain ⟨hm_dvd, hn_dvd, hrs⟩ := lem_1_2_necessary h
  obtain ⟨-, -, -, -, -, -, hlcm⟩ := oddCyclePairs_props hpair
  exact ⟨hrs, hlcm ▸ Nat.lcm_dvd (hm_dvd hr) (hn_dvd hs)⟩

/-- **Theorem 4.3, complete all-`(r, s)` characterization (, `main.tex:298–311`,
including `r = 0` and `s = 0`)**:
for every odd integer `v`, `(m, n) ∈ {(3, 5), (3, 15), (5, 15)}`, and all nonnegative integers
`r, s`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution if and only if `2 ≤ v`, `r + s + 1 = v`,
`0 < r → m ∣ v`, and `0 < s → n ∣ v`. -/
theorem thm_4_3_odd_cycles_all_iff {v m n r s : ℕ} (hv_odd : Odd v)
    (hpair : (m, n) ∈ oddCyclePairs) :
    HasDirectedHWP v m r n s ↔
      2 ≤ v ∧ r + s + 1 = v ∧ (0 < r → m ∣ v) ∧ (0 < s → n ∣ v) := by
  refine ⟨fun h ↦ ?_, fun ⟨hv2, hrs, hm_dvd, hn_dvd⟩ ↦ ?_⟩
  · obtain ⟨hv2, hm_dvd, hn_dvd, hrs_sub⟩ := lem_1_2_necessary_sub h
    exact ⟨hv2, by omega, hm_dvd, hn_dvd⟩
  · obtain ⟨hm3, hn3, hm_odd, hn_odd, -, -, hlcm⟩ := oddCyclePairs_props hpair
    by_cases hr0 : r = 0
    · subst hr0
      have hs_pos : 0 < s := by omega
      exact hasDirectedHWP_odd_zero_left hv2 hv_odd (by omega) hn3 hn_odd (hn_dvd hs_pos)
        (by omega)
    · by_cases hs0 : s = 0
      · subst hs0
        have hr_pos : 0 < r := by omega
        exact hasDirectedHWP_odd_zero_right hv2 hv_odd hm3 hm_odd (by omega) (hm_dvd hr_pos)
          (by omega)
      · have hdiv15 : 15 ∣ v :=
          hlcm ▸ Nat.lcm_dvd (hm_dvd (by omega)) (hn_dvd (by omega))
        exact thm_4_3_odd_sufficiency hv_odd hpair hrs hdiv15

end Papers.arxiv_2209_14588

end
