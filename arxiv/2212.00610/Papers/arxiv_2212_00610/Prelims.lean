module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v2,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.PlanarLightVertices
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.LightEdges
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_00610.CycleConcat
public import Papers.arxiv_2212_00610.Planar

import Mathlib.Tactic

/-!
# Section 2 Preliminaries and Useful Lemmas for `arXiv:2212.00610v2`

Formalizes the preliminary lemmas of Section 2 of Cranston–LaFayette (`arXiv:2212.00610v2`), namely
subgraph monotonicity, the exact $t$-tone chromatic number of $C_4$, the $2$-tone star lower bound,
the constant-$\Delta$ greedy upper bound, the $k$-degenerate $t$-tone upper bound, structural
light-vertex/light-edge lemmas for planar and outerplanar graphs, and the tight $2$-tone chromatic
number bounds for the fat triangle $H_t$, using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_00610.lemma2_1_subgraph_coloring`,
  `Papers.arxiv_2212_00610.lemma2_1_subgraph_chromaticNumber`,
  `Papers.arxiv_2212_00610.lemma2_1_subgraph_chromaticNumber_of_hom_injective`: Lemma 2.1.
- `Papers.arxiv_2212_00610.lemma2_2_cycle_four`: Lemma 2.2 ($\tau_t(C_4) = 4t - 2$).
- `Papers.arxiv_2212_00610.lemma2_3_star_lower_bound`: Lemma 2.3 (star lower bound on $\tau_2$).
- `Papers.arxiv_2212_00610.lemma2_5_constant_delta_bound`: Lemma 2.5 (greedy $\Delta$ bound).
- `Papers.arxiv_2212_00610.lemma2_6_k_degenerate`,
  `Papers.arxiv_2212_00610.lemma2_6_k_degenerate_of_isDegenerate`: Lemma 2.6 ($k$-degenerate
  upper bound $\tau_t(G) \le kt + kt^2 \Delta(G)^{1 - 1/t}$).
- `Papers.arxiv_2212_00610.lemma2_7_planar_light_vertex`: Lemma 2.7 (planar light vertex).
- `Papers.arxiv_2212_00610.lemma2_8_outerplanar_light_edge`: Lemma 2.8 (outerplanar light edge).
- `Papers.arxiv_2212_00610.lemma2_9_fat_triangle`,
  `Papers.arxiv_2212_00610.lemma2_9_fat_triangle_gap_le_one`: Lemma 2.9 (fat triangle $H_t$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00610v2`), Section 2:
- Lemma 2.1 (`\label{prop: t-tone lower bound from subgraphs}`, lines 183–186).
- Lemma 2.2 (`\label{prop: t-tone coloring number of C_4}`, lines 188–194).
- Lemma 2.3 (`\label{prop:star}`, lines 196–205).
- Lemma 2.5 (`\label{lem: 2-tone constant Delta bound}`, lines 222–228).
- Lemma 2.6 (`\label{prop: t-tone coloring k-degenerate graphs}`, lines 231–240).
- Lemma 2.7 (`\label{lem: planar graphs have low degree vertex with at most two high degree
  neighbors}`, lines 242–247).
- Lemma 2.8 (`\label{lem: outerplanar graphs have a very low degree vertex with low degree
  neighbors}`, lines 249–253).
- Lemma 2.9 (`\label{lem:Ht}`, lines 259–333).
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Lemmas 2.1, 2.2, 2.3, and 2.5 -/

/-- Every $t$-tone coloring of `G` restricts to a $t$-tone coloring of any spanning subgraph
`H ≤ G`. -/
theorem lemma2_1_subgraph_coloring {V C : Type*} [DecidableEq C] {H G : SimpleGraph V} {t : ℕ}
    {f : V → Finset C} (hle : H ≤ G) (hf : G.IsTToneColoring t f) :
    H.IsTToneColoring t f :=
  hf.mono_graph hle

/-- Monotonicity of the $t$-tone chromatic number for spanning subgraphs `H ≤ G`. -/
theorem lemma2_1_subgraph_chromaticNumber {V : Type*} [Finite V] {H G : SimpleGraph V}
    (hle : H ≤ G) (t : ℕ) :
    H.tToneChromaticNumber t ≤ G.tToneChromaticNumber t :=
  SimpleGraph.tToneChromaticNumber_mono hle t

/-- Monotonicity of the $t$-tone chromatic number along any injective graph homomorphism. -/
theorem lemma2_1_subgraph_chromaticNumber_of_hom_injective {W V : Type*} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G) (hφ : Function.Injective φ) (t : ℕ) :
    H.tToneChromaticNumber t ≤ G.tToneChromaticNumber t :=
  SimpleGraph.tToneChromaticNumber_le_of_hom_injective φ hφ t

/-- Exact $t$-tone chromatic number of the $4$-cycle `cycleGraph 4` for all `t ≥ 1`. -/
theorem lemma2_2_cycle_four {t : ℕ} (ht : 1 ≤ t) :
    (cycleGraph 4).tToneChromaticNumber t = 4 * t - 2 :=
  tToneChromaticNumber_cycleGraph_four_eq ht

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (m * (m - 1)) := by
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q - 1), by ring⟩
    · exact ⟨(2 * q + 1) * q, by rw [show 2 * q + 1 - 1 = 2 * q by omega]; ring⟩
  rcases heven with ⟨q, hq⟩
  omega

/-- Star lower bound on the $2$-tone chromatic number: every finite graph `G` with `1 ≤ Δ(G)`
satisfies `⌈√(2Δ(G) + 1/4) + 5/2⌉₊ ≤ τ₂(G)`. -/
theorem lemma2_3_star_lower_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    ⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊ ≤ G.tToneChromaticNumber 2 := by
  classical
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : G.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
    omega
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  set k := G.tToneChromaticNumber 2
  obtain ⟨f, hf⟩ := (G.tToneChromaticNumber_spec 2).exists_isTToneColoring
  have hf' := isTToneColoring_iff.mp hf
  have hsub : ∀ w ∈ G.neighborFinset v, f w ∈ (Finset.univ \ f v).powersetCard 2 := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hlt : ((f v ∩ f w).card : ℕ∞) < 1 :=
      (SimpleGraph.edist_eq_one_iff_adj.mpr hadj) ▸ hf'.2 (G.ne_of_adj hadj)
    have hcard0 : (f v ∩ f w).card = 0 := by
      have : (f v ∩ f w).card < 1 := by exact_mod_cast hlt
      omega
    have hinter : f v ∩ f w = ∅ := Finset.card_eq_zero.mp hcard0
    refine Finset.mem_powersetCard.mpr ⟨fun c hc ↦ ?_, hf'.1 w⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hcv ↦ ?_⟩
    have hmem : c ∈ f v ∩ f w := Finset.mem_inter.mpr ⟨hcv, hc⟩
    rw [hinter] at hmem
    exact Finset.notMem_empty c hmem
  have hinj : Set.InjOn f (G.neighborFinset v : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    have h1 : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp hw₁
    have h2 : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp hw₂
    have hed : G.edist w₁ w₂ ≤ 2 := by
      simpa using (Walk.cons h1.symm (Walk.cons h2 Walk.nil)).edist_le
    have hlt : ((f w₁ ∩ f w₂).card : ℕ∞) < 2 := lt_of_lt_of_le (hf'.2 hne) hed
    rw [heq, Finset.inter_self, hf'.1 w₂] at hlt
    exact (lt_irrefl (2 : ℕ∞)) hlt
  have hΔ_le : G.maxDegree ≤ (k - 2).choose 2 := by
    have hcard_sdiff : (Finset.univ \ f v).card = k - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hf'.1 v]
    calc
      G.maxDegree = G.degree v := hv
      _ = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ = ((G.neighborFinset v).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ \ f v).powersetCard 2).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hsub)
      _ = (k - 2).choose 2 := by rw [Finset.card_powersetCard, hcard_sdiff]
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hc : (k - 2).choose 2 ≤ (1 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
    norm_num at hc
    omega
  have hmul : 2 * G.maxDegree ≤ (k - 2) * (k - 3) := by
    have hch := two_mul_choose_two_eq (k - 2)
    rw [show k - 2 - 1 = k - 3 by omega] at hch
    omega
  have hmulR : 2 * (G.maxDegree : ℝ) ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have h2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ k)
    have h3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by simpa using Nat.cast_sub (by omega : 3 ≤ k)
    have hcast : ((2 * G.maxDegree : ℕ) : ℝ) ≤ (((k - 2) * (k - 3) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    push_cast [h2, h3] at hcast
    exact hcast
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 5 / 2 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hsqrt : Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) ≤ (k : ℝ) - 5 / 2 :=
    Real.sqrt_le_iff.mpr ⟨hk_nonneg, by nlinarith⟩
  exact Nat.ceil_le.mpr (by linarith)

/-- Greedy $2$-tone chromatic number upper bound in terms of the maximum degree for graphs with
`1 ≤ Δ(G)`. -/
theorem lemma2_5_constant_delta_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    G.tToneChromaticNumber 2 ≤ ⌈(2 + Real.sqrt 2) * (G.maxDegree : ℝ)⌉₊ :=
  lemma2_5_two_tone_delta_bound G hΔ

/-! ### 2. Lemma 2.6: $t$-Tone Chromatic Number of $k$-Degenerate Graphs -/

section DegenerateBound

private def stepBound (k Δ r : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => stepBound k Δ r s * if s = r then k else if s = 0 then Δ else Δ - 1

private lemma stepBound_zero_eq (k Δ : ℕ) :
    ∀ s : ℕ, 1 ≤ s → stepBound k Δ 0 s = k * (Δ - 1) ^ (s - 1)
  | 0, hs => by omega
  | 1, _ => by simp [stepBound]
  | s + 2, _ => by
    rw [stepBound, stepBound_zero_eq k Δ (s + 1) (by omega)]
    simp [pow_succ, mul_assoc]

private lemma stepBound_pos_le (k Δ r : ℕ) (hr : 1 ≤ r) :
    ∀ s : ℕ, 1 ≤ s → s ≤ r → stepBound k Δ r s = Δ * (Δ - 1) ^ (s - 1)
  | 0, hs, _ => by omega
  | 1, _, _ => by simp [stepBound, show (0 : ℕ) ≠ r by omega]
  | s + 2, _, hsr => by
    rw [stepBound, stepBound_pos_le k Δ r hr (s + 1) (by omega) (by omega)]
    simp [show s + 1 ≠ r by omega, pow_succ, mul_assoc]

private lemma stepBound_pos_gt (k Δ r : ℕ) (hr : 1 ≤ r) :
    ∀ s : ℕ, r + 1 ≤ s → stepBound k Δ r s = k * Δ * (Δ - 1) ^ (s - 2)
  | 0, hs => by omega
  | s + 1, hs => by
    by_cases hsr : s = r
    · subst hsr
      rw [stepBound, stepBound_pos_le k Δ s hr s hr le_rfl, show s + 1 - 2 = s - 1 by omega]
      simp [mul_comm, mul_assoc]
    · rw [stepBound, stepBound_pos_gt k Δ r hr s (by omega),
        show s + 1 - 2 = (s - 2) + 1 by omega, pow_succ]
      simp [hsr, show s ≠ 0 by omega, mul_assoc]

private lemma stepBound_le (k Δ r d : ℕ) (hd : 2 ≤ d) (hr : r < d) :
    stepBound k Δ r d ≤ k * Δ * (Δ - 1) ^ (d - 2) := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [stepBound_zero_eq k Δ d (by omega), show d - 1 = (d - 2) + 1 by omega, pow_succ]
    calc
      k * ((Δ - 1) ^ (d - 2) * (Δ - 1)) = k * (Δ - 1) * (Δ - 1) ^ (d - 2) := by ring
      _ ≤ k * Δ * (Δ - 1) ^ (d - 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k (Nat.sub_le Δ 1))
  · exact (stepBound_pos_gt k Δ r (by omega) d (by omega)).le

private def nbWalks {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) (r s : ℕ) : Finset (Fin (s + 1) → Fin n) :=
  Finset.univ.filter fun w ↦
    w 0 = i ∧
    (∀ m : Fin s, G.Adj (ord (w m.castSucc)) (ord (w m.succ))) ∧
    (∀ m : Fin s, ∀ hm : m.val + 2 ≤ s, w ⟨m.val + 2, by omega⟩ ≠ w ⟨m.val, by omega⟩) ∧
    (∀ hr : r < s, w ⟨r + 1, by omega⟩ < w ⟨r, by omega⟩)

private lemma card_nbWalks_le {V : Type*} [Fintype V] {n k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ord : Fin n ≃ V) (hord : G.IsDegeneracyOrdering k ord)
    (i : Fin n) (r : ℕ) :
    ∀ s : ℕ, (nbWalks G ord i r s).card ≤ stepBound k G.maxDegree r s
  | 0 => by
    have hsub : nbWalks G ord i r 0 ⊆ {fun _ : Fin 1 ↦ i} := by
      intro w hw
      rw [Finset.mem_singleton]
      funext a
      have ha : a = 0 := Fin.ext (by omega)
      subst ha
      exact (Finset.mem_filter.mp hw).2.1
    exact (Finset.card_le_card hsub).trans (by simp [stepBound])
  | s + 1 => by
    classical
    let proj : (Fin (s + 2) → Fin n) → (Fin (s + 1) → Fin n) := fun w a ↦ w a.castSucc
    have hmaps : ∀ w ∈ nbWalks G ord i r (s + 1), proj w ∈ nbWalks G ord i r s := by
      intro w hw
      dsimp only [nbWalks] at hw ⊢
      rcases (Finset.mem_filter.mp hw).2 with ⟨h0, hadj, hnb, hdec⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun m ↦ ?_, fun m hm ↦ ?_, fun hr ↦ ?_⟩
      · simpa [proj] using hadj m.castSucc
      · simpa [proj] using hnb m.castSucc (by dsimp; omega)
      · simpa [proj] using hdec (by omega)
    have hfib : ∀ u ∈ nbWalks G ord i r s,
        ((nbWalks G ord i r (s + 1)).filter fun w ↦ proj w = u).card ≤
          if s = r then k else if s = 0 then G.maxDegree else G.maxDegree - 1 := by
      intro u hu
      let fib := (nbWalks G ord i r (s + 1)).filter fun w ↦ proj w = u
      have hinj : Set.InjOn (fun w : Fin (s + 2) → Fin n ↦ w (Fin.last (s + 1))) (fib : Set _) := by
        intro w₁ hw₁ w₂ hw₂ hlast
        have hp1 : proj w₁ = u := (Finset.mem_filter.mp hw₁).2
        have hp2 : proj w₂ = u := (Finset.mem_filter.mp hw₂).2
        funext a
        refine Fin.lastCases hlast (fun b ↦ ?_) a
        simpa [proj] using congrFun (hp1.trans hp2.symm) b
      have hadj_last : ∀ w ∈ fib, G.Adj (ord (u (Fin.last s))) (ord (w (Fin.last (s + 1)))) := by
        intro w hw
        have hw_nb : w ∈ nbWalks G ord i r (s + 1) := (Finset.mem_filter.mp hw).1
        have hw_proj : proj w = u := (Finset.mem_filter.mp hw).2
        have hlast_s : w (Fin.last s).castSucc = u (Fin.last s) := by
          simpa [proj] using congrFun hw_proj (Fin.last s)
        simpa [hlast_s] using (Finset.mem_filter.mp hw_nb).2.2.1 (Fin.last s)
      rw [← Finset.card_image_of_injOn hinj]
      split_ifs with hsr hs0
      · have himg : fib.image (fun w ↦ w (Fin.last (s + 1))) ⊆
            G.earlierNeighborFinset ord (u (Fin.last s)) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          have hw_nb : w ∈ nbWalks G ord i r (s + 1) := (Finset.mem_filter.mp hw).1
          have hw_proj : proj w = u := (Finset.mem_filter.mp hw).2
          have hlast_s : w (Fin.last s).castSucc = u (Fin.last s) := by
            simpa [proj] using congrFun hw_proj (Fin.last s)
          have hlt_s : w (Fin.last (s + 1)) < u (Fin.last s) := by
            have hd := (Finset.mem_filter.mp hw_nb).2.2.2.2 (by omega)
            rw [show (⟨r + 1, by omega⟩ : Fin (s + 2)) = Fin.last (s + 1) by ext; simp [hsr],
              show (⟨r, by omega⟩ : Fin (s + 2)) = (Fin.last s).castSucc by ext; simp [hsr],
              hlast_s] at hd
            exact hd
          exact G.mem_earlierNeighborFinset.mpr ⟨hlt_s, (hadj_last w hw).symm⟩
        exact (Finset.card_le_card himg).trans
          ((isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord) (u (Fin.last s)))
      · have himg : (fib.image (fun w ↦ w (Fin.last (s + 1)))).image ord ⊆
            G.neighborFinset (ord (u (Fin.last s))) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          exact (G.mem_neighborFinset _ _).mpr (hadj_last w hw)
        calc
          (fib.image (fun w ↦ w (Fin.last (s + 1)))).card
            = ((fib.image (fun w ↦ w (Fin.last (s + 1)))).image ord).card :=
                (Finset.card_image_of_injective _ ord.injective).symm
          _ ≤ (G.neighborFinset (ord (u (Fin.last s)))).card := Finset.card_le_card himg
          _ = G.degree (ord (u (Fin.last s))) := G.card_neighborFinset_eq_degree _
          _ ≤ G.maxDegree := G.degree_le_maxDegree _
      · let prev : Fin n := u ⟨s - 1, by omega⟩
        have hprev_mem : ord prev ∈ G.neighborFinset (ord (u (Fin.last s))) := by
          dsimp only [nbWalks] at hu
          have hm := (Finset.mem_filter.mp hu).2.2.1 ⟨s - 1, by omega⟩
          rw [show (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s by ext; simp; omega,
            show (⟨s - 1, by omega⟩ : Fin s).castSucc = ⟨s - 1, by omega⟩ by ext; simp] at hm
          exact (G.mem_neighborFinset _ _).mpr hm.symm
        have himg : (fib.image (fun w ↦ w (Fin.last (s + 1)))).image ord ⊆
            (G.neighborFinset (ord (u (Fin.last s)))).erase (ord prev) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          have hw_nb : w ∈ nbWalks G ord i r (s + 1) := (Finset.mem_filter.mp hw).1
          have hw_proj : proj w = u := (Finset.mem_filter.mp hw).2
          have hne_prev : w (Fin.last (s + 1)) ≠ prev := by
            have hnb' := (Finset.mem_filter.mp hw_nb).2.2.2.1 ⟨s - 1, by omega⟩ (by simp; omega)
            rw [show (⟨s - 1 + 2, by omega⟩ : Fin (s + 2)) = Fin.last (s + 1) by ext; simp; omega,
              show (⟨s - 1, by omega⟩ : Fin (s + 2)) =
                (⟨s - 1, by omega⟩ : Fin (s + 1)).castSucc by ext; simp] at hnb'
            have hprev_eq : w (⟨s - 1, by omega⟩ : Fin (s + 1)).castSucc = prev := by
              simpa [proj, prev] using congrFun hw_proj ⟨s - 1, by omega⟩
            rwa [hprev_eq] at hnb'
          exact Finset.mem_erase.mpr
            ⟨fun hEq ↦ hne_prev (ord.injective hEq),
              (G.mem_neighborFinset _ _).mpr (hadj_last w hw)⟩
        calc
          (fib.image (fun w ↦ w (Fin.last (s + 1)))).card
            = ((fib.image (fun w ↦ w (Fin.last (s + 1)))).image ord).card :=
                (Finset.card_image_of_injective _ ord.injective).symm
          _ ≤ ((G.neighborFinset (ord (u (Fin.last s)))).erase (ord prev)).card :=
                Finset.card_le_card himg
          _ = G.degree (ord (u (Fin.last s))) - 1 := by
                rw [Finset.card_erase_of_mem hprev_mem, G.card_neighborFinset_eq_degree]
          _ ≤ G.maxDegree - 1 := Nat.sub_le_sub_right (G.degree_le_maxDegree _) 1
    calc
      (nbWalks G ord i r (s + 1)).card
        = ∑ u ∈ nbWalks G ord i r s,
            ((nbWalks G ord i r (s + 1)).filter fun w ↦ proj w = u).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _u ∈ nbWalks G ord i r s,
            (if s = r then k else if s = 0 then G.maxDegree else G.maxDegree - 1) :=
            Finset.sum_le_sum hfib
      _ = (nbWalks G ord i r s).card *
            (if s = r then k else if s = 0 then G.maxDegree else G.maxDegree - 1) := by simp
      _ ≤ stepBound k G.maxDegree r s *
            (if s = r then k else if s = 0 then G.maxDegree else G.maxDegree - 1) :=
            Nat.mul_le_mul_right _ (card_nbWalks_le G ord hord i r s)
      _ = stepBound k G.maxDegree r (s + 1) := rfl

private lemma exists_descent_of_gt {d n : ℕ} (w : Fin (d + 1) → Fin n)
    (h : w (Fin.last d) < w 0) :
    ∃ r : Fin d, w r.succ < w r.castSucc := by
  by_contra hall
  push Not at hall
  have hmono : ∀ m : ℕ, (hm : m ≤ d) → w 0 ≤ w ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (hall ⟨m, by omega⟩)
  exact not_lt_of_ge (hmono d le_rfl) h

private lemma card_earlier_at_edist_le {V : Type*} [Fintype V] {n k d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ord : Fin n ≃ V) (hord : G.IsDegeneracyOrdering k ord)
    (i : Fin n) (hd : 2 ≤ d) :
    (Finset.univ.filter fun j : Fin n ↦ j < i ∧ G.edist (ord i) (ord j) = d).card ≤
      d * k * G.maxDegree * (G.maxDegree - 1) ^ (d - 2) := by
  classical
  have hsub : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ G.edist (ord i) (ord j) = d) ⊆
      (Finset.range d).biUnion fun r ↦
        (nbWalks G ord i r d).image fun w ↦ w (Fin.last d) := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hji, hed⟩
    obtain ⟨p0, hp0⟩ := G.exists_walk_of_edist_ne_top (by rw [hed]; simp)
    let p := p0.bypass
    have hp0_len : p0.length = d := by exact_mod_cast hp0.trans hed
    have hplen : p.length = d := by
      apply le_antisymm
      · exact p0.length_bypass_le_length.trans hp0_len.le
      · have := p.edist_le
        rw [hed] at this
        exact_mod_cast this
    have hp_path : p.IsPath := p0.bypass_isPath
    let w : Fin (d + 1) → Fin n := fun a ↦ ord.symm (p.getVert a.val)
    have hw0 : w 0 = i := by simp [w]
    have hwlast : w (Fin.last d) = j := by simp [w, ← hplen, Walk.getVert_length]
    obtain ⟨r, hdec⟩ := exists_descent_of_gt w (by rw [hw0, hwlast]; exact hji)
    refine Finset.mem_biUnion.mpr
      ⟨r.val, Finset.mem_range.mpr r.isLt, Finset.mem_image.mpr ⟨w, ?_, hwlast⟩⟩
    dsimp only [nbWalks]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, ?_, ?_, fun _ ↦ hdec⟩
    · intro m
      simpa [w] using p.adj_getVert_succ (by rw [hplen]; exact m.isLt)
    · intro m hm hEq
      have hgv : p.getVert (m.val + 2) = p.getVert m.val := ord.symm.injective hEq
      have hlen1 : m.val + 2 < p.support.length := by rw [Walk.length_support, hplen]; omega
      have hlen2 : m.val < p.support.length := by rw [Walk.length_support, hplen]; omega
      have hget : p.support[m.val + 2] = p.support[m.val] := by
        rw [← Walk.getVert_eq_support_getElem p (by rw [hplen]; omega),
          ← Walk.getVert_eq_support_getElem p (by rw [hplen]; omega)]
        exact hgv
      have hidx := (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp hget
      omega
  calc
    (Finset.univ.filter fun j : Fin n ↦ j < i ∧ G.edist (ord i) (ord j) = d).card
      ≤ ((Finset.range d).biUnion fun r ↦
          (nbWalks G ord i r d).image fun w ↦ w (Fin.last d)).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.range d, ((nbWalks G ord i r d).image fun w ↦ w (Fin.last d)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range d, (nbWalks G ord i r d).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ r ∈ Finset.range d, stepBound k G.maxDegree r d :=
          Finset.sum_le_sum fun r _ ↦ card_nbWalks_le G ord hord i r d
    _ ≤ ∑ _r ∈ Finset.range d, k * G.maxDegree * (G.maxDegree - 1) ^ (d - 2) :=
          Finset.sum_le_sum fun r hr ↦ stepBound_le k G.maxDegree r d hd (Finset.mem_range.mp hr)
    _ = d * k * G.maxDegree * (G.maxDegree - 1) ^ (d - 2) := by simp [mul_assoc]

private lemma card_forbidden_subsets_le {C : Type*} [DecidableEq C] {A' T : Finset C} {c t d : ℕ}
    (hA' : A'.card = c) (hT : T.card = t) :
    ((A'.powersetCard t).filter fun S ↦ d ≤ (S ∩ T).card).card ≤
      t.choose d * (c - d).choose (t - d) := by
  have hsub : ((A'.powersetCard t).filter fun S ↦ d ≤ (S ∩ T).card) ⊆
      ((A' ∩ T).powersetCard d).biUnion fun D ↦
        ((A' \ D).powersetCard (t - d)).image fun R ↦ D ∪ R := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hd⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨hSA', hScard⟩
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hd
    have hD_AT : D ⊆ A' ∩ T := fun x hx ↦
      Finset.mem_inter.mpr ⟨hSA' (Finset.mem_inter.mp (hDsub hx)).1,
        (Finset.mem_inter.mp (hDsub hx)).2⟩
    have hDS : D ⊆ S := hDsub.trans Finset.inter_subset_left
    refine Finset.mem_biUnion.mpr ⟨D, Finset.mem_powersetCard.mpr ⟨hD_AT, hDcard⟩,
      Finset.mem_image.mpr ⟨S \ D, Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff hSA' subset_rfl,
          by rw [Finset.card_sdiff_of_subset hDS, hScard, hDcard]⟩,
        Finset.union_sdiff_of_subset hDS⟩⟩
  calc
    ((A'.powersetCard t).filter fun S ↦ d ≤ (S ∩ T).card).card
      ≤ (((A' ∩ T).powersetCard d).biUnion fun D ↦
          ((A' \ D).powersetCard (t - d)).image fun R ↦ D ∪ R).card := Finset.card_le_card hsub
    _ ≤ ∑ D ∈ (A' ∩ T).powersetCard d,
          (((A' \ D).powersetCard (t - d)).image fun R ↦ D ∪ R).card := Finset.card_biUnion_le
    _ ≤ ∑ D ∈ (A' ∩ T).powersetCard d, ((A' \ D).powersetCard (t - d)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ _D ∈ (A' ∩ T).powersetCard d, (c - d).choose (t - d) := by
          refine Finset.sum_congr rfl fun D hD ↦ ?_
          rcases Finset.mem_powersetCard.mp hD with ⟨hDsub, hDcard⟩
          rw [Finset.card_powersetCard,
            Finset.card_sdiff_of_subset (hDsub.trans Finset.inter_subset_left), hA', hDcard]
    _ = (A' ∩ T).card.choose d * (c - d).choose (t - d) := by simp [Finset.card_powersetCard]
    _ ≤ t.choose d * (c - d).choose (t - d) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_choose d
            (by rw [← hT]; exact Finset.card_le_card Finset.inter_subset_right))

private lemma choose_sub_mul_pow_le {c t : ℕ} (htc : t ≤ c) :
    ∀ d : ℕ, d ≤ t → (c - d).choose (t - d) * c ^ d ≤ c.choose t * t ^ d
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := choose_sub_mul_pow_le htc d (by omega)
    have hident : (c - d) * (c - (d + 1)).choose (t - (d + 1)) =
        (c - d).choose (t - d) * (t - d) := by
      have h := Nat.add_one_mul_choose_eq (c - (d + 1)) (t - (d + 1))
      rw [show c - (d + 1) + 1 = c - d by omega, show t - (d + 1) + 1 = t - d by omega] at h
      linarith
    have htc_step : (t - d) * c ≤ t * (c - d) := by
      zify [show d ≤ t by omega, show d ≤ c by omega]; nlinarith
    have hmul : (c - d) * ((c - (d + 1)).choose (t - (d + 1)) * c ^ (d + 1)) ≤
        (c - d) * (c.choose t * t ^ (d + 1)) := by
      calc
        (c - d) * ((c - (d + 1)).choose (t - (d + 1)) * c ^ (d + 1))
          = ((c - d) * (c - (d + 1)).choose (t - (d + 1))) * (c ^ d * c) := by rw [pow_succ]; ring
        _ = ((c - d).choose (t - d) * c ^ d) * ((t - d) * c) := by rw [hident]; ring
        _ ≤ (c.choose t * t ^ d) * (t * (c - d)) := Nat.mul_le_mul ih htc_step
        _ = (c - d) * (c.choose t * t ^ (d + 1)) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma two_pow_sub_two_le_factorial :
    ∀ d : ℕ, 2 ≤ d → 2 ^ (d - 2) ≤ (d - 1).factorial
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, _ => by simp
  | d + 3, _ => by
    have ih := two_pow_sub_two_le_factorial (d + 2) (by omega)
    rw [show d + 3 - 2 = (d + 2 - 2) + 1 by omega, pow_succ',
      show d + 3 - 1 = (d + 2 - 1) + 1 by omega, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma choose_mul_self_mul_two_pow_le {t d : ℕ} (hd : 2 ≤ d) :
    t.choose d * d * 2 ^ (d - 2) ≤ t ^ d := by
  have hfac : d * 2 ^ (d - 2) ≤ d.factorial := by
    have hsub : d = (d - 1) + 1 := by omega
    calc
      d * 2 ^ (d - 2) ≤ d * (d - 1).factorial :=
        Nat.mul_le_mul_left d (two_pow_sub_two_le_factorial d hd)
      _ = d.factorial := by conv_rhs => rw [hsub, Nat.factorial_succ]; simp [← hsub]
  calc
    t.choose d * d * 2 ^ (d - 2) = t.choose d * (d * 2 ^ (d - 2)) := by ring
    _ ≤ t.choose d * d.factorial := Nat.mul_le_mul_left _ hfac
    _ = t.descFactorial d := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ t ^ d := Nat.descFactorial_le_pow t d

private lemma geom_sum_two_sevenths_lt (t : ℕ) :
    ∑ d ∈ Finset.Icc 2 t, (2 / 7 : ℝ) ^ d < 4 / 35 := by
  rcases t with _ | m
  · norm_num
  · have haux : ∀ n : ℕ,
        ∑ d ∈ Finset.Icc 2 (n + 1), (2 / 7 : ℝ) ^ d + (2 / 7 : ℝ) ^ (n + 2) * (7 / 5) = 4 / 35 := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hpow : (2 / 7 : ℝ) ^ (n + 3) = (2 / 7 : ℝ) ^ (n + 2) * (2 / 7) := by rw [pow_succ]
        linarith
    have hpos : (0 : ℝ) < (2 / 7 : ℝ) ^ (m + 2) * (7 / 5) := by positivity
    linarith [haux m]

private lemma degenerate_forbidden_sum_lt {k t Δ : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hΔ : 1 ≤ Δ) :
    let c := ⌊(k : ℝ) * (t : ℝ) ^ 2 * (Δ : ℝ) ^ (1 - 1 / (t : ℝ))⌋₊
    t ≤ c ∧
    ∑ d ∈ Finset.Icc 2 t,
      (d * k * Δ * (Δ - 1) ^ (d - 2)) * (t.choose d * (c - d).choose (t - d)) <
      c.choose t := by
  intro c
  set x : ℝ := (k : ℝ) * (t : ℝ) ^ 2 * (Δ : ℝ) ^ (1 - 1 / (t : ℝ))
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔpow_ge1 : (1 : ℝ) ≤ (Δ : ℝ) ^ (1 - 1 / (t : ℝ)) := by
    refine Real.one_le_rpow hΔR ?_
    have : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hx_ge : (k : ℝ) * (t : ℝ) ^ 2 ≤ x := by
    simpa [x] using mul_le_mul_of_nonneg_left hΔpow_ge1
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * (t : ℝ) ^ 2)
  have hc_gt : x - 1 < (c : ℝ) := Nat.sub_one_lt_floor x
  have htc : t ≤ c := by
    have : (t : ℝ) < (c : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast this)
  refine ⟨htc, ?_⟩
  have hc_ge : (7 / 8 : ℝ) * x ≤ (c : ℝ) := by nlinarith
  have hchoose_pos : (0 : ℝ) < (c.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htc
  have hterm : ∀ d ∈ Finset.Icc 2 t,
      (((d * k * Δ * (Δ - 1) ^ (d - 2)) * (t.choose d * (c - d).choose (t - d)) : ℕ) : ℝ) ≤
        (c.choose t : ℝ) * (8 * (2 / 7 : ℝ) ^ d) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd2, hdt⟩
    set A : ℝ := (((d * k * Δ * (Δ - 1) ^ (d - 2)) * (t.choose d * (c - d).choose (t - d)) : ℕ) : ℝ)
    have h1 : ((c - d).choose (t - d) : ℝ) * (c : ℝ) ^ d ≤ (c.choose t : ℝ) * (t : ℝ) ^ d := by
      exact_mod_cast choose_sub_mul_pow_le htc d hdt
    have h2 : (t.choose d : ℝ) * (d : ℝ) * (2 : ℝ) ^ (d - 2) ≤ (t : ℝ) ^ d := by
      exact_mod_cast choose_mul_self_mul_two_pow_le (t := t) hd2
    have hΔd : (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) ^ (d - 2) ≤ (Δ : ℝ) ^ (d - 1) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le Δ 1) _) (by positivity)
    have hupper : A * ((c : ℝ) ^ d * (2 : ℝ) ^ (d - 2)) ≤
        (c.choose t : ℝ) * ((t : ℝ) ^ (2 * d) * (k : ℝ) * (Δ : ℝ) ^ (d - 1)) := by
      simp only [A, Nat.cast_mul, Nat.cast_pow]
      have hp1 := mul_le_mul h2 h1 (by positivity) (by positivity)
      have hp2 := mul_le_mul_of_nonneg_left (mul_le_mul hp1 hΔd (by positivity) (by positivity))
        (by positivity : (0 : ℝ) ≤ (k : ℝ))
      rw [two_mul, pow_add]
      linarith
    have hΔ_rpow : (Δ : ℝ) ^ (d - 1) ≤ ((Δ : ℝ) ^ (1 - 1 / (t : ℝ))) ^ d := by
      rw [← Real.rpow_natCast (Δ : ℝ) (d - 1),
        ← Real.rpow_natCast ((Δ : ℝ) ^ (1 - 1 / (t : ℝ))) d, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hΔR ?_
      have hd_le_t : (d : ℝ) / (t : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact_mod_cast hdt
      have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ d) (R := ℝ)
      rw [hd_sub]
      have : (1 - 1 / (t : ℝ)) * (d : ℝ) = (d : ℝ) - (d : ℝ) / (t : ℝ) := by ring
      linarith
    have hk_pow : (k : ℝ) * (2 : ℝ) ^ (d - 1) ≤ (k : ℝ) ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hkR _) (by positivity)
    have hlower : ((7 / 2 : ℝ) ^ d / 8) * ((t : ℝ) ^ (2 * d) * (k : ℝ) * (Δ : ℝ) ^ (d - 1)) ≤
        (c : ℝ) ^ d * (2 : ℝ) ^ (d - 2) := by
      have hx_pow : x ^ d =
          (k : ℝ) ^ d * (t : ℝ) ^ (2 * d) * ((Δ : ℝ) ^ (1 - 1 / (t : ℝ))) ^ d := by
        simp only [x, mul_pow, ← pow_mul]
      have hpow_const : (7 / 8 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2) =
          (7 / 2 : ℝ) ^ d / 8 := by
        have h1 : (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2) * 8 = (4 : ℝ) ^ d := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_add,
            show d - 1 + (d - 2) + 3 = 2 * d by omega, pow_mul]
          norm_num
        have h2 : (7 / 8 : ℝ) ^ d * (4 : ℝ) ^ d = (7 / 2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        linarith [show (7 / 8 : ℝ) ^ d * ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2) * 8) =
            (7 / 8 : ℝ) ^ d * (4 : ℝ) ^ d by rw [h1]]
      have hstep :
          (7 / 8 : ℝ) ^ d * ((k : ℝ) * (2 : ℝ) ^ (d - 1)) * (t : ℝ) ^ (2 * d) *
              (Δ : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2) ≤ (c : ℝ) ^ d * (2 : ℝ) ^ (d - 2) := by
        calc
          _ ≤ (7 / 8 : ℝ) ^ d * (k : ℝ) ^ d * (t : ℝ) ^ (2 * d) *
                ((Δ : ℝ) ^ (1 - 1 / (t : ℝ))) ^ d * (2 : ℝ) ^ (d - 2) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hk_pow (by positivity)) (by positivity))
                  hΔ_rpow (by positivity) (by positivity)) (by positivity)
          _ = ((7 / 8 : ℝ) * x) ^ d * (2 : ℝ) ^ (d - 2) := by rw [mul_pow, hx_pow]; ring
          _ ≤ (c : ℝ) ^ d * (2 : ℝ) ^ (d - 2) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hc_ge d) (by positivity)
      have hlhs : ((7 / 2 : ℝ) ^ d / 8) * ((t : ℝ) ^ (2 * d) * (k : ℝ) * (Δ : ℝ) ^ (d - 1)) =
          (7 / 8 : ℝ) ^ d * ((k : ℝ) * (2 : ℝ) ^ (d - 1)) * (t : ℝ) ^ (2 * d) *
            (Δ : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2) := by rw [← hpow_const]; ring
      linarith
    have hcancel : A * ((7 / 2 : ℝ) ^ d / 8) ≤ (c.choose t : ℝ) := by
      have hmul := (mul_le_mul_of_nonneg_left hlower (by positivity : (0 : ℝ) ≤ A)).trans hupper
      exact le_of_mul_le_mul_right (by linarith)
        (by positivity : (0 : ℝ) < (t : ℝ) ^ (2 * d) * (k : ℝ) * (Δ : ℝ) ^ (d - 1))
    have hinv : ((7 / 2 : ℝ) ^ d / 8) * (8 * (2 / 7 : ℝ) ^ d) = 1 := by
      calc _ = ((7 / 2 : ℝ) * (2 / 7 : ℝ)) ^ d := by rw [mul_pow]; ring
        _ = 1 := by norm_num
    calc
      A = (A * ((7 / 2 : ℝ) ^ d / 8)) * (8 * (2 / 7 : ℝ) ^ d) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ (c.choose t : ℝ) * (8 * (2 / 7 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hcancel (by positivity)
  have hsumR :
      ((∑ d ∈ Finset.Icc 2 t,
          (d * k * Δ * (Δ - 1) ^ (d - 2)) * (t.choose d * (c - d).choose (t - d)) : ℕ) : ℝ) <
        (c.choose t : ℝ) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ d ∈ Finset.Icc 2 t, (c.choose t : ℝ) * (8 * (2 / 7 : ℝ) ^ d) :=
            Finset.sum_le_sum hterm
      _ = (c.choose t : ℝ) * (8 * ∑ d ∈ Finset.Icc 2 t, (2 / 7 : ℝ) ^ d) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ < (c.choose t : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (by linarith [geom_sum_two_sevenths_lt t]) hchoose_pos
      _ = (c.choose t : ℝ) := mul_one _
  exact_mod_cast hsumR

private lemma isTToneColorable_of_degeneracyOrdering {V : Type*} [Fintype V] {n k t c : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : Fin n ≃ V)
    (hord : G.IsDegeneracyOrdering k ord)
    (hsum : ∑ d ∈ Finset.Icc 2 t,
        (d * k * G.maxDegree * (G.maxDegree - 1) ^ (d - 2)) *
          (t.choose d * (c - d).choose (t - d)) < c.choose t) :
    G.IsTToneColorable t (c + k * t) := by
  classical
  have hrec : ∀ m : ℕ, m ≤ n →
      ∃ φ : V → Finset (Fin (c + k * t)),
        G.IsPartialTToneColoring t φ ∧
        (∀ i : Fin n, i.val < m → (φ (ord i)).card = t) ∧
        (∀ i : Fin n, m ≤ i.val → φ (ord i) = ∅) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ ↦ ∅, G.isPartialTToneColoring_empty t, fun i hi ↦ by omega, fun _ _ ↦ rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨φ, hφ, hcol, hemp⟩ := ih (by omega)
      have hφ' := isPartialTToneColoring_iff.mp hφ
      let i : Fin n := ⟨m, hm⟩
      let v : V := ord i
      let N₁ := G.earlierNeighborFinset ord i
      let F : Finset (Fin (c + k * t)) := N₁.biUnion fun j ↦ φ (ord j)
      let A : Finset (Fin (c + k * t)) := Finset.univ \ F
      have hF_card : F.card ≤ k * t := by
        calc
          F.card ≤ ∑ j ∈ N₁, (φ (ord j)).card := Finset.card_biUnion_le
          _ = ∑ _j ∈ N₁, t := Finset.sum_congr rfl fun j hj ↦
                hcol j (G.mem_earlierNeighborFinset.mp hj).1
          _ = N₁.card * t := by simp
          _ ≤ k * t := Nat.mul_le_mul_right t
                ((isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord) i)
      have hA_card : c ≤ A.card := by
        have : A.card = c + k * t - F.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        omega
      obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hA_card
      let E : ℕ → Finset (Fin n) := fun d ↦
        Finset.univ.filter fun j : Fin n ↦ j < i ∧ G.edist v (ord j) = d
      let Bad : Finset (Finset (Fin (c + k * t))) :=
        (Finset.Icc 2 t).biUnion fun d ↦
          (E d).biUnion fun j ↦ (A'.powersetCard t).filter fun S ↦ d ≤ (S ∩ φ (ord j)).card
      have hBad_lt : Bad.card < (A'.powersetCard t).card := by
        calc
          Bad.card ≤ ∑ d ∈ Finset.Icc 2 t,
              ((E d).biUnion fun j ↦
                (A'.powersetCard t).filter fun S ↦ d ≤ (S ∩ φ (ord j)).card).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc 2 t, ∑ j ∈ E d,
                ((A'.powersetCard t).filter fun S ↦ d ≤ (S ∩ φ (ord j)).card).card :=
                Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc 2 t, ∑ _j ∈ E d, t.choose d * (c - d).choose (t - d) :=
                Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun j hj ↦
                  card_forbidden_subsets_le hA'card (hcol j (Finset.mem_filter.mp hj).2.1)
          _ = ∑ d ∈ Finset.Icc 2 t, (E d).card * (t.choose d * (c - d).choose (t - d)) :=
                Finset.sum_congr rfl fun _ _ ↦ by simp
          _ ≤ ∑ d ∈ Finset.Icc 2 t,
                (d * k * G.maxDegree * (G.maxDegree - 1) ^ (d - 2)) *
                  (t.choose d * (c - d).choose (t - d)) :=
                Finset.sum_le_sum fun d hd ↦ Nat.mul_le_mul_right _
                  (card_earlier_at_edist_le G ord hord i (Finset.mem_Icc.mp hd).1)
          _ < c.choose t := hsum
          _ = (A'.powersetCard t).card := by rw [Finset.card_powersetCard, hA'card]
      obtain ⟨S, hSA', hSnotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
      rcases Finset.mem_powersetCard.mp hSA' with ⟨hS_sub_A', hS_card⟩
      refine ⟨Function.update φ v S, isPartialTToneColoring_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · intro u
        by_cases huv : u = v
        · subst huv; left; simpa using hS_card
        · simp only [Function.update_of_ne huv]; exact hφ'.1 u
      · have haux : ∀ w : V, w ≠ v → ((S ∩ φ w).card : ℕ∞) < G.edist v w := by
          intro w hwv
          let j := ord.symm w
          have hw_eq : ord j = w := ord.apply_symm_apply w
          have hji_ne : j ≠ i := fun hEq ↦ hwv (by rw [← hw_eq, hEq])
          rcases lt_or_gt_of_ne hji_ne with hji | hij
          · cases hdist : G.edist v w with
            | top => exact WithTop.coe_lt_top _
            | coe d =>
              have hd0 : d ≠ 0 := fun h0 ↦
                hwv (SimpleGraph.edist_eq_zero_iff.mp (by rw [hdist, h0]; rfl)).symm
              by_cases hd1 : d = 1
              · subst hd1
                have hadj : G.Adj v w :=
                  SimpleGraph.edist_eq_one_iff_adj.mp (by rw [hdist, Nat.cast_one])
                have hjN₁ : j ∈ N₁ := G.mem_earlierNeighborFinset.mpr
                  ⟨hji, by rw [hw_eq]; exact hadj.symm⟩
                have hinter : S ∩ φ w = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
                  (Finset.mem_sdiff.mp (hA'sub (hS_sub_A' (Finset.mem_inter.mp ha).1))).2
                    (Finset.mem_biUnion.mpr
                      ⟨j, hjN₁, by rw [hw_eq]; exact (Finset.mem_inter.mp ha).2⟩)
                rw [hinter, Finset.card_empty]
                exact_mod_cast Nat.zero_lt_one
              · by_cases hdt : d ≤ t
                · have hjE : j ∈ E d := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ j, hji, by rw [hw_eq]; exact hdist⟩
                  have hnot : ¬ (d ≤ (S ∩ φ (ord j)).card) := fun hge ↦
                    hSnotBad (Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, hdt⟩,
                      Finset.mem_biUnion.mpr ⟨j, hjE, Finset.mem_filter.mpr ⟨hSA', hge⟩⟩⟩)
                  rw [hw_eq] at hnot
                  exact_mod_cast (show (S ∩ φ w).card < d by omega)
                · have hle : (S ∩ φ w).card ≤ t :=
                    (Finset.card_le_card Finset.inter_subset_left).trans_eq hS_card
                  exact_mod_cast (show (S ∩ φ w).card < d by omega)
          · have hφw : φ w = ∅ := by rw [← hw_eq]; exact hemp j (le_of_lt hij)
            rw [hφw, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
            exact pos_iff_ne_zero.mpr fun h0 ↦ hwv (SimpleGraph.edist_eq_zero_iff.mp h0).symm
        intro x y hxy
        by_cases hxv : x = v
        · subst hxv; simp only [Function.update_self, Function.update_of_ne hxy.symm]
          exact haux y hxy.symm
        · by_cases hyv : y = v
          · subst hyv; simp only [Function.update_self, Function.update_of_ne hxv]
            rw [Finset.inter_comm, G.edist_comm]; exact haux x hxv
          · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]; exact hφ'.2 hxy
      · intro j hj
        by_cases hji : j = i
        · subst hji; simpa [v] using hS_card
        · rw [Function.update_of_ne (fun hEq ↦ hji (ord.injective hEq))]
          exact hcol j (by have : j.val ≠ m := fun hEq ↦ hji (Fin.ext hEq); omega)
      · intro j hj
        have hjv : ord j ≠ v := fun hEq ↦ by
          have : j = i := ord.injective hEq
          subst this; dsimp only [i] at hj; omega
        rw [Function.update_of_ne hjv]
        exact hemp j (by omega)
  obtain ⟨φ, hφ, hcol, _⟩ := hrec n le_rfl
  refine isTToneColorable_iff.mpr ⟨φ, isTToneColoring_iff.mpr ⟨fun v ↦ ?_,
    (isPartialTToneColoring_iff.mp hφ).2⟩⟩
  simpa using hcol (ord.symm v) (ord.symm v).isLt

end DegenerateBound

/-- Upper bound on the $t$-tone chromatic number of a $k$-degenerate graph (`k ≥ 2`, `t ≥ 1`):
`τ_t(G) ≤ k * t + k * t^2 * Δ(G)^(1 - 1/t)`. -/
theorem lemma2_6_k_degenerate {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t : ℕ} (hdeg : G.IsSubgraphDegenerate k) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    (G.tToneChromaticNumber t : ℝ) ≤
      (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) ^ 2 * (G.maxDegree : ℝ) ^ (1 - 1 / (t : ℝ)) := by
  by_cases ht1 : t = 1
  · subst ht1
    have hle : G.tToneChromaticNumber 1 ≤ k + 1 :=
      G.tToneChromaticNumber_le
        ((G.isTToneColorable_one_iff_colorable (k + 1)).mpr hdeg.colorable_of_finite)
    have hleR : (G.tToneChromaticNumber 1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hle
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one, one_pow]
    linarith
  · have ht2 : 2 ≤ t := by omega
    by_cases hΔ0 : G.maxDegree = 0
    · have hGbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro hadj
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
        have hle := G.degree_le_maxDegree u
        omega
      have hτ_le : G.tToneChromaticNumber t ≤ t := by
        by_cases hV : Nonempty V
        · rw [hGbot, SimpleGraph.tToneChromaticNumber_bot]
        · rw [not_nonempty_iff] at hV
          have h0 := G.tToneChromaticNumber_le_mul_card t
          simp at h0
          omega
      have hτR : (G.tToneChromaticNumber t : ℝ) ≤ (t : ℝ) := by exact_mod_cast hτ_le
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hterm_nonneg : (0 : ℝ) ≤ (k : ℝ) * (t : ℝ) ^ 2 * (G.maxDegree : ℝ) ^ (1 - 1 / (t : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      nlinarith
    · have hΔ1 : 1 ≤ G.maxDegree := by omega
      obtain ⟨ord, hord⟩ := isDegenerate_iff.mp hdeg.isDegenerate
      obtain ⟨_, hsum⟩ := degenerate_forbidden_sum_lt hk ht2 hΔ1
      set x : ℝ := (k : ℝ) * (t : ℝ) ^ 2 * (G.maxDegree : ℝ) ^ (1 - 1 / (t : ℝ))
      set c : ℕ := ⌊x⌋₊
      have hle : G.tToneChromaticNumber t ≤ c + k * t :=
        G.tToneChromaticNumber_le (isTToneColorable_of_degeneracyOrdering G ord hord hsum)
      have hc_le : (c : ℝ) ≤ x :=
        Nat.floor_le (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hleR : (G.tToneChromaticNumber t : ℝ) ≤ (c : ℝ) + (k : ℝ) * (t : ℝ) := by
        exact_mod_cast hle
      linarith

/-- Ordering-based $k$-degenerate $t$-tone chromatic number upper bound accepting
`G.IsDegenerate k`: `τ_t(G) ≤ kt + kt² Δ(G)^(1 - 1/t)` for `k ≥ 2` and `t ≥ 1`. -/
theorem lemma2_6_k_degenerate_of_isDegenerate {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k t : ℕ} (hdeg : G.IsDegenerate k) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    (G.tToneChromaticNumber t : ℝ) ≤
      (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) ^ 2 * (G.maxDegree : ℝ) ^ (1 - 1 / (t : ℝ)) :=
  lemma2_6_k_degenerate G hdeg.isSubgraphDegenerate hk ht

/-! ### 3. Lemmas 2.7 and 2.8: Structural Light Vertex and Light Edge Lemmas -/

/-- Every finite nonempty planar graph contains a vertex of degree at most `5` with at most `2`
neighbors of degree at least `11`. -/
theorem lemma2_7_planar_light_vertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hG : G.IsTopologicallyPlanar) :
    ∃ v : V, G.degree v ≤ 5 ∧
      ((G.neighborFinset v).filter fun w : V ↦ 11 ≤ G.degree w).card ≤ 2 :=
  hG.exists_degree_le_five_at_most_two_high

/-- Every finite outerplanar graph with at least one edge contains an edge `x ~ y` with
`d(x) = 1`, or `d(x) = 2` and `d(y) ≤ 4`. -/
theorem lemma2_8_outerplanar_light_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hO : G.IsOuterplanar) (hedge : ∃ u v : V, G.Adj u v) :
    ∃ x y : V, G.Adj x y ∧ (G.degree x = 1 ∨ (G.degree x = 2 ∧ G.degree y ≤ 4)) :=
  hO.exists_lightEdge hedge

/-! ### 4. Lemma 2.9: Tight $2$-Tone Chromatic Number Bounds for the Fat Triangle $H_t$ -/

section FatTriangle

private lemma fatTriangle_not_adj_inr_inr {t : ℕ} (b₁ b₂ : Fin 3) (i₁ i₂ : Fin t) :
    ¬ (fatTriangle t).Adj (Sum.inr (b₁, i₁)) (Sum.inr (b₂, i₂)) := by
  have hne : (Sum.inl b₁ : FatTriangleV t) ≠ Sum.inl (b₁ + 1) := by
    intro h
    have h1 := Sum.inl.inj h
    have h0 : (0 : Fin 3) = 1 := by
      calc (0 : Fin 3) = b₁ - b₁ := (sub_self b₁).symm
        _ = (b₁ + 1) - b₁ := by rw [← h1]
        _ = 1 := by abel
    exact (by decide : (0 : Fin 3) ≠ 1) h0
  have hsub : ({Sum.inl b₁, Sum.inl (b₁ + 1)} : Finset (FatTriangleV t)) ⊆
      (fatTriangle t).neighborFinset (Sum.inr (b₁, i₁)) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact ((fatTriangle_adj_inl_inr b₁ b₁ i₁).mpr (Or.inl rfl)).symm
    · exact ((fatTriangle_adj_inl_inr (b₁ + 1) b₁ i₁).mpr (Or.inr rfl)).symm
  have heq : ({Sum.inl b₁, Sum.inl (b₁ + 1)} : Finset (FatTriangleV t)) =
      (fatTriangle t).neighborFinset (Sum.inr (b₁, i₁)) :=
    Finset.eq_of_subset_of_card_le hsub
      (by
        rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree,
          fatTriangle_degree_inr])
  intro hadj
  have hmem : (Sum.inr (b₂, i₂) : FatTriangleV t) ∈
      ({Sum.inl b₁, Sum.inl (b₁ + 1)} : Finset (FatTriangleV t)) := by
    rw [heq, SimpleGraph.mem_neighborFinset]; exact hadj
  simp at hmem

private lemma fatTriangle_lower_bound {t : ℕ} (ht : 1 ≤ t) :
    ⌈Real.sqrt (3 * ((fatTriangle t).maxDegree : ℝ) + 1 / 4) + 1 / 2⌉₊ ≤
      (fatTriangle t).tToneChromaticNumber 2 := by
  classical
  rw [fatTriangle_maxDegree ht]
  set k := (fatTriangle t).tToneChromaticNumber 2
  obtain ⟨f, hf⟩ := ((fatTriangle t).tToneChromaticNumber_spec 2).exists_isTToneColoring
  have hf' := isTToneColoring_iff.mp hf
  have hinj : Function.Injective (fun p : Fin 3 × Fin t ↦ f (Sum.inr p)) := by
    intro p₁ p₂ heq
    dsimp only at heq
    by_contra hne
    have hlt : ((f (Sum.inr p₁) ∩ f (Sum.inr p₂)).card : ℕ∞) < 2 :=
      lt_of_lt_of_le (hf'.2 (fun h ↦ hne (Sum.inr.inj h)))
        (fatTriangle_edist_inr_le_two p₁.1 p₂.1 p₁.2 p₂.2)
    rw [heq, Finset.inter_self, hf'.1 (Sum.inr p₂)] at hlt
    exact (lt_irrefl (2 : ℕ∞)) hlt
  have hsub : (Finset.univ : Finset (Fin 3 × Fin t)).image (fun p ↦ f (Sum.inr p)) ⊆
      (Finset.univ : Finset (Fin k)).powersetCard 2 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨p, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf'.1 (Sum.inr p)⟩
  have h3t_le : 3 * t ≤ k.choose 2 := by
    calc
      3 * t = Fintype.card (Fin 3 × Fin t) := by simp
      _ = ((Finset.univ : Finset (Fin 3 × Fin t)).image (fun p ↦ f (Sum.inr p))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ ((Finset.univ : Finset (Fin k)).powersetCard 2).card := Finset.card_le_card hsub
      _ = k.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hc : k.choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
    norm_num at hc
    omega
  have hmul : 6 * t ≤ k * (k - 1) := by have := two_mul_choose_two_eq k; omega
  have hmulR : 6 * (t : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ k)
    have hcast : ((6 * t : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast [hk1] at hcast
    exact hcast
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 / 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    linarith
  have hsqrt : Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 1 / 4) ≤ (k : ℝ) - 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨hk_nonneg, by push_cast; nlinarith⟩
  exact Nat.ceil_le.mpr (by linarith)

private lemma card_inter_lt_two_of_ne_pair {C : Type*} [DecidableEq C] {S T : Finset C}
    (hS : S.card = 2) (hT : T.card = 2) (hne : S ≠ T) :
    (S ∩ T).card < 2 := by
  by_contra hge
  push Not at hge
  exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))

private lemma two_le_edist_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  cases hd : G.edist u v with
  | top => exact le_top
  | coe d =>
    have hd0 : d ≠ 0 := fun h0 ↦ huv (SimpleGraph.edist_eq_zero_iff.mp (by rw [hd, h0]; rfl))
    have hd1 : d ≠ 1 := fun h1 ↦
      hadj (SimpleGraph.edist_eq_one_iff_adj.mp (by rw [hd, h1, Nat.cast_one]))
    exact_mod_cast (show 2 ≤ d by omega)

private lemma fatTriangle_upper_bound {t : ℕ} (ht : 1 ≤ t) :
    (fatTriangle t).tToneChromaticNumber 2 ≤
      ⌈Real.sqrt (3 * ((fatTriangle t).maxDegree : ℝ) + 121 / 4) + 1 / 2⌉₊ := by
  classical
  rw [fatTriangle_maxDegree ht]
  set k := ⌈Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 121 / 4) + 1 / 2⌉₊
  have hk_ge : Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 121 / 4) + 1 / 2 ≤ (k : ℝ) := Nat.le_ceil _
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsqrt_gt6 : (6 : ℝ) < Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 121 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; push_cast; linarith
  have hk7 : 7 ≤ k := by
    have : 6 < k := by exact_mod_cast (show (6 : ℝ) < (k : ℝ) by linarith)
    omega
  set m := k - 6
  have hkm : k = m + 6 := by omega
  have h3t_le : 3 * t ≤ 6 * m + m.choose 2 := by
    have hsq : 3 * ((2 * t : ℕ) : ℝ) + 121 / 4 ≤ ((k : ℝ) - 1 / 2) ^ 2 := by
      have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (3 * ((2 * t : ℕ) : ℝ) + 121 / 4)])
        (by linarith : Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 121 / 4) ≤ (k : ℝ) - 1 / 2)
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ k)
    have hmul : 6 * t + 30 ≤ k * (k - 1) := by
      have hcast : ((6 * t + 30 : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by
        push_cast [hk1] at hsq ⊢; nlinarith
      exact_mod_cast hcast
    have hch_m := two_mul_choose_two_eq m
    have hexpand : k * (k - 1) = 12 * m + m * (m - 1) + 30 := by
      rw [show k - 1 = m + 5 by omega, hkm]
      rcases m with _ | m'
      · simp
      · rw [show m' + 1 - 1 = m' by omega]; ring
    omega
  let highPool : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ 6 ≤ c.val
  have hhigh_card : highPool.card = m := by
    have hcomp : highPool = Finset.univ \ (Finset.univ.filter fun c : Fin k ↦ c.val < 6) := by
      ext c
      simp only [highPool, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      omega
    have hlow_card : (Finset.univ.filter fun c : Fin k ↦ c.val < 6).card = 6 := by
      let emb : Fin 6 ↪ Fin k := ⟨fun x ↦ ⟨x.val, by omega⟩, fun x y h ↦ Fin.ext (by simpa using h)⟩
      have heq : (Finset.univ.filter fun c : Fin k ↦ c.val < 6) = Finset.univ.map emb := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hc ↦ ⟨⟨c.val, hc⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hlow_card]
  let freePool : Finset (Finset (Fin k)) := highPool.powersetCard 2
  have hfree_card : Fintype.card freePool = m.choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hhigh_card]
  let freeEquiv : Fin (m.choose 2) ≃ freePool := (Fintype.equivFinOfCardEq hfree_card).symm
  let branchColors : Fin 3 → Finset (Fin k) := fun a ↦
    {⟨2 * a.val, by omega⟩, ⟨2 * a.val + 1, by omega⟩}
  let sideColor : Fin 3 → Fin (2 * m) → Finset (Fin k) := fun b j ↦
    {⟨2 * (b + 2).val + j.val % 2, by have := (b + 2).isLt; omega⟩,
     ⟨6 + j.val / 2, by have := j.isLt; omega⟩}
  let f : FatTriangleV t → Finset (Fin k) := fun v ↦
    match v with
    | Sum.inl a => branchColors a
    | Sum.inr (b, i) =>
      if h : i.val < 2 * m then sideColor b ⟨i.val, h⟩
      else (freeEquiv ⟨3 * (i.val - 2 * m) + b.val, by omega⟩).val
  have hf_card : ∀ v : FatTriangleV t, (f v).card = 2 := by
    rintro (a | ⟨b, i⟩)
    · exact Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    · dsimp only [f]
      split_ifs with h
      · exact Finset.card_pair (fun h' ↦ by
          have := congrArg Fin.val h'; dsimp at this; have := (b + 2).isLt; omega)
      · exact (Finset.mem_powersetCard.mp (freeEquiv _).property).2
  have hbranch_lt6 : ∀ (a : Fin 3) (c : Fin k), c ∈ branchColors a → c.val < 6 := by
    intro a c hc
    simp only [branchColors, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> (have := a.isLt; dsimp; omega)
  have hfree_ge6 : ∀ (idx : Fin (m.choose 2)) (c : Fin k), c ∈ (freeEquiv idx).val → 6 ≤ c.val :=
    fun idx c hc ↦
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (freeEquiv idx).property).1 hc)).2
  have hside_mem : ∀ (b : Fin 3) (j : Fin (2 * m)) (c : Fin k),
      c ∈ sideColor b j ↔ c.val = 2 * (b + 2).val + j.val % 2 ∨ c.val = 6 + j.val / 2 := by
    intro b j c
    simp only [sideColor, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hbranch_disj : ∀ {a₁ a₂ : Fin 3}, a₁ ≠ a₂ → branchColors a₁ ∩ branchColors a₂ = ∅ := by
    intro a₁ a₂ hne
    refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
    rcases Finset.mem_inter.mp hc with ⟨h1, h2⟩
    simp only [branchColors, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
    have : a₁.val ≠ a₂.val := fun h ↦ hne (Fin.ext h)
    omega
  have hadj_disj : ∀ (a b : Fin 3) (i : Fin t),
      (fatTriangle t).Adj (Sum.inl a) (Sum.inr (b, i)) →
        f (Sum.inl a) ∩ f (Sum.inr (b, i)) = ∅ := by
    intro a b i hadj
    have hab : a = b ∨ a = b + 1 := (fatTriangle_adj_inl_inr a b i).mp hadj
    have hne_opp : a ≠ b + 2 := by fin_cases a <;> fin_cases b <;> simp_all
    refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
    rcases Finset.mem_inter.mp hc with ⟨h1, h2⟩
    dsimp only [f] at h1 h2
    have hlt6 := hbranch_lt6 a c h1
    split_ifs at h2 with h
    · rw [hside_mem] at h2
      rcases h2 with hlo | hhi
      · simp only [branchColors, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1
        have : a.val ≠ (b + 2).val := fun hv ↦ hne_opp (Fin.ext hv)
        omega
      · omega
    · have := hfree_ge6 _ c h2; omega
  have hne_inl_inr : ∀ (a b : Fin 3) (i : Fin t), f (Sum.inl a) ≠ f (Sum.inr (b, i)) := by
    intro a b i heq
    dsimp only [f] at heq
    split_ifs at heq with h
    · have hmem : (⟨6 + i.val / 2, by omega⟩ : Fin k) ∈ branchColors a := by
        rw [heq, hside_mem]; right; rfl
      have := hbranch_lt6 a _ hmem
      dsimp at this; omega
    · have hmem : (⟨2 * a.val, by omega⟩ : Fin k) ∈
          (freeEquiv ⟨3 * (i.val - 2 * m) + b.val, by omega⟩).val := by
        rw [← heq]; simp [branchColors]
      have h6 : 6 ≤ 2 * a.val := hfree_ge6 _ _ hmem
      have := a.isLt
      omega
  have hf_inj_inr : Function.Injective (fun p : Fin 3 × Fin t ↦ f (Sum.inr p)) := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2
    · have hmem_lo : (⟨2 * (b₁ + 2).val + i₁.val % 2, by have := (b₁ + 2).isLt; omega⟩ : Fin k) ∈
          sideColor b₂ ⟨i₂.val, h2⟩ := by rw [← heq, hside_mem]; left; rfl
      have hmem_hi : (⟨6 + i₁.val / 2, by omega⟩ : Fin k) ∈ sideColor b₂ ⟨i₂.val, h2⟩ := by
        rw [← heq, hside_mem]; right; rfl
      rw [hside_mem] at hmem_lo hmem_hi
      have hb1_lt := (b₁ + 2).isLt; have hb2_lt := (b₂ + 2).isLt
      have hlo_eq : 2 * (b₁ + 2).val + i₁.val % 2 = 2 * (b₂ + 2).val + i₂.val % 2 := by
        rcases hmem_lo with h | h <;> dsimp at h <;> omega
      have hhi_eq : 6 + i₁.val / 2 = 6 + i₂.val / 2 := by
        rcases hmem_hi with h | h <;> dsimp at h <;> omega
      have hb_opp : b₁ + 2 = b₂ + 2 := Fin.ext (by omega)
      have hb : b₁ = b₂ := by
        calc b₁ = (b₁ + 2) - 2 := by abel
          _ = (b₂ + 2) - 2 := by rw [hb_opp]
          _ = b₂ := by abel
      rw [hb, Fin.ext (by omega : i₁.val = i₂.val)]
    · exfalso
      have hmem : (⟨2 * (b₁ + 2).val + i₁.val % 2, by have := (b₁ + 2).isLt; omega⟩ : Fin k) ∈
          (freeEquiv ⟨3 * (i₂.val - 2 * m) + b₂.val, by omega⟩).val := by
        rw [← heq, hside_mem]; left; rfl
      have hge6 : 6 ≤ 2 * (b₁ + 2).val + i₁.val % 2 := hfree_ge6 _ _ hmem
      have := (b₁ + 2).isLt; omega
    · exfalso
      have hmem : (⟨2 * (b₂ + 2).val + i₂.val % 2, by have := (b₂ + 2).isLt; omega⟩ : Fin k) ∈
          (freeEquiv ⟨3 * (i₁.val - 2 * m) + b₁.val, by omega⟩).val := by
        rw [heq, hside_mem]; left; rfl
      have hge6 : 6 ≤ 2 * (b₂ + 2).val + i₂.val % 2 := hfree_ge6 _ _ hmem
      have := (b₂ + 2).isLt; omega
    · have hval := congrArg Fin.val (freeEquiv.injective (Subtype.ext heq))
      dsimp at hval
      have hb1 := b₁.isLt; have hb2 := b₂.isLt
      rw [Fin.ext (by omega : b₁.val = b₂.val), Fin.ext (by omega : i₁.val = i₂.val)]
  have hinl_inr : ∀ (a b : Fin 3) (i : Fin t),
      ((f (Sum.inl a) ∩ f (Sum.inr (b, i))).card : ℕ∞) <
        (fatTriangle t).edist (Sum.inl a) (Sum.inr (b, i)) := by
    intro a b i
    have huv : (Sum.inl a : FatTriangleV t) ≠ Sum.inr (b, i) := by simp
    by_cases hadj : (fatTriangle t).Adj (Sum.inl a) (Sum.inr (b, i))
    · rw [hadj_disj a b i hadj, Finset.card_empty, Nat.cast_zero]
      exact pos_iff_ne_zero.mpr fun h0 ↦ huv (SimpleGraph.edist_eq_zero_iff.mp h0)
    · have hlt := card_inter_lt_two_of_ne_pair (hf_card (Sum.inl a)) (hf_card (Sum.inr (b, i)))
        (hne_inl_inr a b i)
      exact lt_of_lt_of_le (by exact_mod_cast hlt) (two_le_edist_of_not_adj huv hadj)
  have hf_col : (fatTriangle t).IsTToneColoring 2 f := by
    refine isTToneColoring_iff.mpr ⟨hf_card, ?_⟩
    intro u v huv
    rcases u with a₁ | ⟨b₁, i₁⟩ <;> rcases v with a₂ | ⟨b₂, i₂⟩
    · rw [show f (Sum.inl a₁) ∩ f (Sum.inl a₂) = ∅ from hbranch_disj (fun h ↦ huv (by rw [h])),
        Finset.card_empty, Nat.cast_zero]
      exact pos_iff_ne_zero.mpr fun h0 ↦ huv (SimpleGraph.edist_eq_zero_iff.mp h0)
    · exact hinl_inr a₁ b₂ i₂
    · rw [Finset.inter_comm, (fatTriangle t).edist_comm]
      exact hinl_inr a₂ b₁ i₁
    · have hlt := card_inter_lt_two_of_ne_pair (hf_card (Sum.inr (b₁, i₁)))
        (hf_card (Sum.inr (b₂, i₂))) (fun h ↦ huv (congrArg Sum.inr (hf_inj_inr h)))
      exact lt_of_lt_of_le (by exact_mod_cast hlt)
        (two_le_edist_of_not_adj huv (fatTriangle_not_adj_inr_inr b₁ b₂ i₁ i₂))
  exact (fatTriangle t).tToneChromaticNumber_le (isTToneColorable_iff.mpr ⟨f, hf_col⟩)

/-- Tight $2$-tone chromatic number bounds for the fat triangle $H_t$ (`t ≥ 1`). -/
theorem lemma2_9_fat_triangle {t : ℕ} (ht : 1 ≤ t) :
    ⌈Real.sqrt (3 * ((fatTriangle t).maxDegree : ℝ) + 1 / 4) + 1 / 2⌉₊ ≤
      (fatTriangle t).tToneChromaticNumber 2 ∧
    (fatTriangle t).tToneChromaticNumber 2 ≤
      ⌈Real.sqrt (3 * ((fatTriangle t).maxDegree : ℝ) + 121 / 4) + 1 / 2⌉₊ :=
  ⟨fatTriangle_lower_bound ht, fatTriangle_upper_bound ht⟩

/-- For `t ≥ 33`, the lower and upper $2$-tone chromatic number bounds on `fatTriangle t` differ
by at most `1`. -/
theorem lemma2_9_fat_triangle_gap_le_one {t : ℕ} (ht : 33 ≤ t) :
    ⌈Real.sqrt (3 * ((fatTriangle t).maxDegree : ℝ) + 121 / 4) + 1 / 2⌉₊ -
      ⌈Real.sqrt (3 * ((fatTriangle t).maxDegree : ℝ) + 1 / 4) + 1 / 2⌉₊ ≤ 1 := by
  rw [fatTriangle_maxDegree (by omega)]
  by_cases h33 : t = 33
  · subst h33
    have hgt : (14 : ℝ) < Real.sqrt (3 * ((2 * 33 : ℕ) : ℝ) + 1 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlo : 15 ≤ ⌈Real.sqrt (3 * ((2 * 33 : ℕ) : ℝ) + 1 / 4) + 1 / 2⌉₊ := by
      have h14 : (14 : ℝ) < (⌈Real.sqrt (3 * ((2 * 33 : ℕ) : ℝ) + 1 / 4) + 1 / 2⌉₊ : ℝ) :=
        lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
      have : 14 < ⌈Real.sqrt (3 * ((2 * 33 : ℕ) : ℝ) + 1 / 4) + 1 / 2⌉₊ := by exact_mod_cast h14
      omega
    have hhi : ⌈Real.sqrt (3 * ((2 * 33 : ℕ) : ℝ) + 121 / 4) + 1 / 2⌉₊ ≤ 16 := by
      refine Nat.ceil_le.mpr ?_
      have hle : Real.sqrt (3 * ((2 * 33 : ℕ) : ℝ) + 121 / 4) ≤ 15.5 := by
        rw [Real.sqrt_le_iff]; norm_num
      linarith
    omega
  · by_cases h34 : t = 34
    · subst h34
      have hgt : (14 : ℝ) < Real.sqrt (3 * ((2 * 34 : ℕ) : ℝ) + 1 / 4) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hlo : 15 ≤ ⌈Real.sqrt (3 * ((2 * 34 : ℕ) : ℝ) + 1 / 4) + 1 / 2⌉₊ := by
        have h14 : (14 : ℝ) < (⌈Real.sqrt (3 * ((2 * 34 : ℕ) : ℝ) + 1 / 4) + 1 / 2⌉₊ : ℝ) :=
          lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
        have : 14 < ⌈Real.sqrt (3 * ((2 * 34 : ℕ) : ℝ) + 1 / 4) + 1 / 2⌉₊ := by exact_mod_cast h14
        omega
      have hhi : ⌈Real.sqrt (3 * ((2 * 34 : ℕ) : ℝ) + 121 / 4) + 1 / 2⌉₊ ≤ 16 := by
        refine Nat.ceil_le.mpr ?_
        have hle : Real.sqrt (3 * ((2 * 34 : ℕ) : ℝ) + 121 / 4) ≤ 15.5 := by
          rw [Real.sqrt_le_iff]; norm_num
        linarith
      omega
    · have ht35 : (35 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 35 ≤ t by omega)
      have hsqrt_ge : (29 / 2 : ℝ) ≤ Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 1 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        push_cast; linarith
      have hdiff : Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 121 / 4) ≤
          Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 1 / 4) + 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * ((2 * t : ℕ) : ℝ) + 1 / 4)
        nlinarith
      have hceil :
          ⌈Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 121 / 4) + 1 / 2⌉₊ ≤
            ⌈Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 1 / 4) + 1 / 2⌉₊ + 1 := by
        refine Nat.ceil_le.mpr ?_
        have hle := Nat.le_ceil (Real.sqrt (3 * ((2 * t : ℕ) : ℝ) + 1 / 4) + 1 / 2)
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      omega

end FatTriangle

end Papers.arxiv_2212_00610
