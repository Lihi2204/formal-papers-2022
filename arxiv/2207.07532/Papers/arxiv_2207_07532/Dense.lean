module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2207_07532.Preliminaries

/-!
# Local Rainbow Colorings for Dense Graphs

This file proves the $\Omega(n^{2/3})$ local rainbow number lower bounds for dense graphs:
complete graphs $K_r$ ($r \ge 8$), complete bipartite graphs $K_{s, t}$ ($t \ge s \ge 7$), and the
sparser disjoint union $P_3 \sqcup K_{5, 5} \sqcup \overline{K_h}$ for any $h \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_top`:
  $n^{2/3} = O(C(n, K_r))$ for every $r \ge 8$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_completeBipartiteGraph`:
  $n^{2/3} = O(C(n, K_{s, t}))$ for all $7 \le s \le t$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_completeBipartiteGraph_of_ge`:
  symmetric corollary $n^{2/3} = O(C(n, K_{s, t}))$ for all $7 \le s$ and $7 \le t$.
* `isBigO_rpow_localRainbowNumber_pathGraph_four_sum_completeBipartiteGraph_five`
  (in `Papers.arxiv_2207_07532`):
  $n^{2/3} = O(C(n, (P_3 \sqcup K_{5, 5}) \sqcup \overline{K_h}))$ for every $h \in \mathbb{N}$.

## Source correspondence

Formalizes Section 3 (, , and
), Theorem 1.4, Theorem 1.5 (complete
bipartite graphs $K_{s, t}$ with $t \ge s \ge 7$), Remark 3.1, and Remark 3.2 of Cheng and Xu,
*Local Rainbow Colorings for Various Graphs*, `arXiv:2207.07532`
(`main.tex`, lines 151–164 and 245–282).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section AuxiliaryHelpers

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_two_thirds_eq_sq_one_third {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((2 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_one_third_mul_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
  rw [rpow_two_thirds_eq_sq_one_third hx, ← pow_succ', rpow_one_third_cube hx]

private lemma le_rpow_one_third_of_cube_le {B n : ℕ} (h : ((B : ℕ) : ℝ) ^ 3 ≤ (n : ℝ)) :
    (B : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hpow := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow

private lemma choose_two_ge_real {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) ^ 2 / 4 ≤ ((m.choose 2 : ℕ) : ℝ) := by
  have hnat : m ^ 2 ≤ 4 * m.choose 2 := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have h4 : 4 * (m * (m - 1) / 2) = 2 * (m * (m - 1)) := by
      have := Nat.mul_div_cancel' hdvd; omega
    rw [h4]
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
    rw [show t + 4 - 1 = t + 3 by omega]; nlinarith
  have hreal : (m : ℝ) ^ 2 ≤ 4 * ((m.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private lemma offDiag_nonempty_of_card_ge_two {α : Type*} {S : Finset α} (hS : 2 ≤ S.card) :
    S.offDiag.Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [Finset.offDiag_card]; have : S.card + 1 ≤ S.card * S.card := by nlinarith
  omega

private lemma exists_superset_card_eq {α : Type*}
    {U A : Finset α} {m : ℕ} (hUA : U ⊆ A) (hUm : U.card ≤ m) (hmA : m ≤ A.card) :
    ∃ S : Finset α, U ⊆ S ∧ S ⊆ A ∧ S.card = m := by
  classical
  have hle : m - U.card ≤ (A \ U).card := by rw [Finset.card_sdiff_of_subset hUA]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint U T :=
    Finset.disjoint_left.mpr fun x hxU hxT ↦ (Finset.mem_sdiff.mp (hTsub hxT)).2 hxU
  refine ⟨U ∪ T, Finset.subset_union_left,
    Finset.union_subset hUA (hTsub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega

private lemma exists_endpoints_of_mem_edgesOn {V : Type*}
    {L : Finset V} {e : (⊤ : SimpleGraph V).edgeSet} (he : ∀ v ∈ e.1, v ∈ L) :
    ∃ u v : V, u ∈ L ∧ v ∈ L ∧ u ≠ v ∧ e.1 = s(u, v) := by
  rcases e with ⟨e, hne⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, he u (Sym2.mem_mk_left u v), he v (Sym2.mem_mk_right u v), hne, rfl⟩

/-- Given a finite set `C` of edges of `K_N` and a vertex set `U` with `U.card.choose 2 < C.card`,
there exists an edge `e ∈ C` having at least one endpoint outside `U`. -/
private lemma exists_edge_not_subset_of_card_gt {V : Type*} [Finite V]
    {C : Finset (⊤ : SimpleGraph V).edgeSet} {U : Finset V}
    (hcard : U.card.choose 2 < C.card) :
    ∃ e ∈ C, ∃ w ∈ e.1, w ∉ U := by
  classical
  have : Fintype (⊤ : SimpleGraph V).edgeSet := Fintype.ofFinite _
  by_contra hno
  push Not at hno
  have hsub : C ⊆ Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦ ∀ v ∈ e.1, v ∈ U :=
    fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hno e he⟩
  have hle : C.card ≤ U.card.choose 2 :=
    (Finset.card_le_card hsub).trans (card_edgesOn_eq_choose U).le
  omega

/-- Extending a 2-coloring `col : V → Bool` on `U` by a single edge `{a, b}` having at least one
endpoint outside `U` yields a 2-coloring agreeing with `col` on `U` that separates `a` and `b`. -/
private lemma extend_bipartition_by_edge {V : Type*}
    {U : Finset V} {col : V → Bool} {a b : V} (hab : a ≠ b)
    (hout : a ∉ U ∨ b ∉ U) :
    ∃ col' : V → Bool, (∀ v ∈ U, col' v = col v) ∧ col' a ≠ col' b := by
  classical
  rcases hout with ha | hb
  · refine ⟨fun v ↦ if v = a then !(col b) else col v, fun v hv ↦ ?_, by simp [hab.symm]⟩
    have hva : v ≠ a := fun h ↦ ha (h ▸ hv)
    simp [hva]
  · refine ⟨fun v ↦ if v = b then !(col a) else col v, fun v hv ↦ ?_, by simp [hab]⟩
    have hvb : v ≠ b := fun h ↦ hb (h ▸ hv)
    simp [hvb]

/-- Map `Fin r` into `V` by sending `0 ↦ a`, `1 ↦ b`, and `i ≥ 2` via `eqS` into `S`. -/
private def twoPlusEquivMap {V : Type*} {r : ℕ} {S : Finset V}
    (a b : V) (eqS : Fin (r - 2) ≃ S) (i : Fin r) : V :=
  if h0 : i.1 = 0 then a
  else if h1 : i.1 = 1 then b
  else (eqS ⟨i.1 - 2, by have := i.2; omega⟩).1

private lemma twoPlusEquivMap_injective {V : Type*} {r : ℕ} {S : Finset V}
    {a b : V} (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) (eqS : Fin (r - 2) ≃ S) :
    Function.Injective (twoPlusEquivMap a b eqS) := by
  intro i j hij
  dsimp only [twoPlusEquivMap] at hij
  split_ifs at hij
  · exact Fin.ext (by omega)
  · exact (hab hij).elim
  · exact (ha (hij ▸ (eqS _).2)).elim
  · exact (hab hij.symm).elim
  · exact Fin.ext (by omega)
  · exact (hb (hij ▸ (eqS _).2)).elim
  · exact (ha (hij.symm ▸ (eqS _).2)).elim
  · exact (hb (hij.symm ▸ (eqS _).2)).elim
  · have hidx := congrArg Fin.val (eqS.injective (Subtype.ext hij))
    dsimp only at hidx
    exact Fin.ext (by omega)

private lemma twoPlusEquivMap_surj_on {V : Type*} {r : ℕ} {S : Finset V}
    (a b : V) (eqS : Fin (r - 2) ≃ S) {v : V} (hv : v ∈ S) :
    ∃ i : Fin r, twoPlusEquivMap a b eqS i = v := by
  let j : Fin (r - 2) := eqS.symm ⟨v, hv⟩
  refine ⟨⟨j.1 + 2, by have := j.2; omega⟩, ?_⟩
  have hj : j.1 + 2 - 2 = j.1 := by omega
  have hfin : (⟨j.1 + 2 - 2, by have := j.2; omega⟩ : Fin (r - 2)) = j := Fin.ext hj
  simp only [twoPlusEquivMap, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte,
    show j.1 + 2 ≠ 1 by omega, hfin, j, Equiv.apply_symm_apply]

end AuxiliaryHelpers

section Cliques

/-- Given `E_A` induced by `A'` with `4 * k < E_A.card` and two vertices `b₁, b₂`, finds three
edges `e₁, e₂, e₃ ∈ E_A` with `e₂ ≠ e₁`, `e₃ ≠ e₁`, `f b₁ e₂ = f b₁ e₁`, and `f b₂ e₃ = f b₂ e₁`. -/
private lemma extract_three_clique_edges {N k : ℕ}
    (A' : Finset (Fin N)) (b₁ b₂ : Fin N)
    (f : Fin N → TopEdgeLabeling (Fin N) (Fin k))
    (hEA_gt : 4 * k < (Finset.univ.filter
      fun e : (⊤ : SimpleGraph (Fin N)).edgeSet ↦ ∀ v ∈ e.1, v ∈ A').card) :
    ∃ e₁ e₂ e₃ : (⊤ : SimpleGraph (Fin N)).edgeSet,
      (∀ v ∈ e₁.1, v ∈ A') ∧ (∀ v ∈ e₂.1, v ∈ A') ∧ (∀ v ∈ e₃.1, v ∈ A') ∧
      e₂ ≠ e₁ ∧ e₃ ≠ e₁ ∧ f b₁ e₂ = f b₁ e₁ ∧ f b₂ e₃ = f b₂ e₁ := by
  classical
  set E_A : Finset (⊤ : SimpleGraph (Fin N)).edgeSet :=
    Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ A'
  let g : Fin 2 → (⊤ : SimpleGraph (Fin N)).edgeSet → Fin k :=
    fun i e ↦ match i with | ⟨0, _⟩ => f b₁ e | ⟨1, _⟩ => f b₂ e
  have hpop_cond : (∑ i : Fin 2, ((3 : ℕ) - 1) * Fintype.card (Fin k)) < E_A.card := by
    have hsum : (∑ i : Fin 2, ((3 : ℕ) - 1) * Fintype.card (Fin k)) = 4 * k := by
      simp only [Fin.sum_univ_two, Fintype.card_fin]
      omega
    omega
  obtain ⟨e₁, he₁, he₁_pop⟩ :=
    exists_mem_forall_color_class_ge E_A g (fun _ ↦ 3) (fun _ ↦ by omega) hpop_cond
  have hpop0 : 3 ≤ (E_A.filter fun e ↦ f b₁ e = f b₁ e₁).card := by simpa [g] using he₁_pop 0
  have hpop1 : 3 ≤ (E_A.filter fun e ↦ f b₂ e = f b₂ e₁).card := by simpa [g] using he₁_pop 1
  have hex2 : ((E_A.filter fun e ↦ f b₁ e = f b₁ e₁).erase e₁).Nonempty := by
    refine Finset.card_pos.mp ?_
    have := Finset.pred_card_le_card_erase (s := E_A.filter fun e ↦ f b₁ e = f b₁ e₁) (a := e₁)
    omega
  obtain ⟨e₂, he₂_er⟩ := hex2
  have he₂_filt := Finset.mem_filter.mp (Finset.mem_erase.mp he₂_er).2
  have hex3 : (((E_A.filter fun e ↦ f b₂ e = f b₂ e₁).erase e₁).erase e₂).Nonempty := by
    refine Finset.card_pos.mp ?_
    have := Finset.pred_card_le_card_erase (s := E_A.filter fun e ↦ f b₂ e = f b₂ e₁) (a := e₁)
    have := Finset.pred_card_le_card_erase
      (s := (E_A.filter fun e ↦ f b₂ e = f b₂ e₁).erase e₁) (a := e₂)
    omega
  obtain ⟨e₃, he₃_er⟩ := hex3
  have he₃_er1 := Finset.mem_erase.mp he₃_er
  have he₃_filt := Finset.mem_filter.mp (Finset.mem_erase.mp he₃_er1.2).2
  exact ⟨e₁, e₂, e₃, (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂_filt.1).2,
    (Finset.mem_filter.mp he₃_filt.1).2, (Finset.mem_erase.mp he₂_er).1,
    (Finset.mem_erase.mp he₃_er1.2).1, he₂_filt.2, he₃_filt.2⟩

private lemma not_hasLocalRainbowColoring_top_of_bounds {r n k : ℕ}
    (hr : 8 ≤ r) (hk : 1 ≤ k)
    (hn_large : ((24 * r : ℕ) : ℝ) ^ 3 ≤ (n : ℝ))
    (hk_le : (k : ℝ) ≤ (1 / 24 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring (2 * n) (⊤ : SimpleGraph (Fin r)) k := by
  classical
  rintro ⟨f, hf⟩
  have hn13_ge : (24 * (r : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    simpa using le_rpow_one_third_of_cube_le hn_large
  have hn_ge2 : 2 ≤ n := by
    have hnat : (24 * r) ^ 3 ≤ n := by exact_mod_cast hn_large
    have h2 : 2 ≤ (24 * r) ^ 3 :=
      (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega : 2 ≤ 24 * r) 3)
    exact h2.trans hnat
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have h3k_le_n : 3 * k ≤ n := by
    have h1 : 3 * (k : ℝ) ≤ (n : ℝ) := by
      have hmul := rpow_one_third_mul_two_thirds hn_pos_real.le
      have hr8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hnn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn_pos_real.le _
      nlinarith
    exact_mod_cast h1
  obtain ⟨A, B, -, hB_card, hdisj, htriples⟩ := lemma_cliques hk h3k_le_n f
  have hB_off_ne : B.offDiag.Nonempty :=
    offDiag_nonempty_of_card_ge_two (hB_card.symm ▸ hn_ge2)
  obtain ⟨⟨b₁, b₂⟩, hb_mem, hA'_real⟩ :=
    exists_snd_fiber_card_ge_real A B.offDiag
      (fun a p ↦ ∃ (h₁ : a ≠ p.1) (h₂ : a ≠ p.2), (f a).get a p.1 h₁ = (f a).get a p.2 h₂)
      hB_off_ne htriples
  rcases Finset.mem_offDiag.mp hb_mem with ⟨hb₁B, hb₂B, hb₁₂⟩
  let A' : Finset (Fin (2 * n)) :=
    A.filter fun a ↦ ∃ (h₁ : a ≠ b₁) (h₂ : a ≠ b₂), (f a).get a b₁ h₁ = (f a).get a b₂ h₂
  have hA'_ge_8 : 8 * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (A'.card : ℝ) := by
    have hBoff_le : (B.offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (by rw [Finset.offDiag_card, hB_card, sq]; exact Nat.sub_le _ _)
    have hBoff_pos : (0 : ℝ) < (B.offDiag.card : ℝ) := by exact_mod_cast hB_off_ne.card_pos
    have hstep1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) ^ 3 / (3 * (k : ℝ)))
      hBoff_pos hBoff_le
    have hstep2 : 8 * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ 3 / (3 * (k : ℝ)) / (n : ℝ) ^ 2 := by
      have hsimp : (n : ℝ) ^ 3 / (3 * (k : ℝ)) / (n : ℝ) ^ 2 = (n : ℝ) / (3 * (k : ℝ)) := by
        field_simp [hn_pos_real.ne', hk_rpos.ne']
      rw [hsimp, le_div_iff₀ (by positivity)]
      have hmul := rpow_one_third_mul_two_thirds hn_pos_real.le
      nlinarith [Real.rpow_nonneg hn_pos_real.le ((1 : ℝ) / 3)]
    exact hstep2.trans (hstep1.trans hA'_real)
  have hA'_ge_r : r ≤ A'.card := by exact_mod_cast (show (r : ℝ) ≤ (A'.card : ℝ) by linarith)
  have hEA_gt : 4 * k < (Finset.univ.filter
      fun e : (⊤ : SimpleGraph (Fin (2 * n))).edgeSet ↦ ∀ v ∈ e.1, v ∈ A').card := by
    rw [card_edgesOn_eq_choose A']
    have hchoose := choose_two_ge_real (by omega : 4 ≤ A'.card)
    have hsq : 16 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (A'.card : ℝ) ^ 2 / 4 := by
      rw [rpow_two_thirds_eq_sq_one_third hn_pos_real.le]
      have hsq' : (8 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ≤ (A'.card : ℝ) ^ 2 := by gcongr
      nlinarith
    have hpos23 : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos_real _
    exact_mod_cast (show 4 * (k : ℝ) < ((A'.card.choose 2 : ℕ) : ℝ) by linarith)
  obtain ⟨e₁, e₂, e₃, he₁A, he₂A, he₃A, he₂_ne, he₃_ne1, he₂_col, he₃_col⟩ :=
    extract_three_clique_edges A' b₁ b₂ f hEA_gt
  obtain ⟨x₁, y₁, hx₁, hy₁, hxy₁, he₁_eq⟩ := exists_endpoints_of_mem_edgesOn he₁A
  obtain ⟨x₂, y₂, hx₂, hy₂, hxy₂, he₂_eq⟩ := exists_endpoints_of_mem_edgesOn he₂A
  obtain ⟨x₃, y₃, hx₃, hy₃, hxy₃, he₃_eq⟩ := exists_endpoints_of_mem_edgesOn he₃A
  let U : Finset (Fin (2 * n)) := {x₁, y₁, x₂, y₂, x₃, y₃}
  have hU_sub : U ⊆ A' := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU_card : U.card ≤ r - 2 := by
    have h6 : U.card ≤ 6 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨S, hUS, hSA', hS_card⟩ :=
    exists_superset_card_eq hU_sub hU_card (by omega : r - 2 ≤ A'.card)
  let eqS : Fin (r - 2) ≃ S := (Finset.equivFinOfCardEq hS_card).symm
  have hb₁_not_S : b₁ ∉ S := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.filter_subset _ A (hSA' h)) hb₁B
  have hb₂_not_S : b₂ ∉ S := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.filter_subset _ A (hSA' h)) hb₂B
  have hφ_inj := twoPlusEquivMap_injective hb₁₂ hb₁_not_S hb₂_not_S eqS
  let T : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph (Fin (2 * n))) :=
    { toHom := { toFun := twoPlusEquivMap b₁ b₂ eqS, map_rel' := fun hne ↦ hφ_inj.ne hne }
      injective' := hφ_inj }
  have hlift : ∀ {u v : Fin (2 * n)} {e : (⊤ : SimpleGraph (Fin (2 * n))).edgeSet},
      u ∈ U → v ∈ U → u ≠ v → e.1 = s(u, v) →
      ∃ eH : (⊤ : SimpleGraph (Fin r)).edgeSet, T.mapEdgeSet eH = e := by
    intro u v e hu hv huv he_eq
    obtain ⟨iu, hiu⟩ := twoPlusEquivMap_surj_on b₁ b₂ eqS (hUS hu)
    obtain ⟨iv, hiv⟩ := twoPlusEquivMap_surj_on b₁ b₂ eqS (hUS hv)
    have hiuv : iu ≠ iv := fun h ↦ huv (hiu ▸ hiv ▸ congrArg (twoPlusEquivMap b₁ b₂ eqS) h)
    refine ⟨⟨s(iu, iv), hiuv⟩, Subtype.ext ?_⟩
    change s(twoPlusEquivMap b₁ b₂ eqS iu, twoPlusEquivMap b₁ b₂ eqS iv) = e.1
    rw [hiu, hiv, he_eq]
  obtain ⟨e₁H, he₁H⟩ := hlift (by simp [U]) (by simp [U]) hxy₁ he₁_eq
  obtain ⟨e₂H, he₂H⟩ := hlift (by simp [U]) (by simp [U]) hxy₂ he₂_eq
  obtain ⟨e₃H, he₃H⟩ := hlift (by simp [U]) (by simp [U]) hxy₃ he₃_eq
  refine not_isLocalRainbowColoring_of_copy T (fun w ↦ ?_) hf
  by_cases hw0 : w.1 = 0
  · have hTw : T w = b₁ := by simp [T, twoPlusEquivMap, hw0]
    refine ⟨e₁H, e₂H,
      fun h ↦ he₂_ne (he₂H.symm.trans ((congrArg T.mapEdgeSet h.symm).trans he₁H)), ?_⟩
    rw [hTw, he₁H, he₂H, he₂_col]
  · by_cases hw1 : w.1 = 1
    · have hTw : T w = b₂ := by simp [T, twoPlusEquivMap, hw1]
      refine ⟨e₁H, e₃H,
        fun h ↦ he₃_ne1 (he₃H.symm.trans ((congrArg T.mapEdgeSet h.symm).trans he₁H)), ?_⟩
      rw [hTw, he₁H, he₃H, he₃_col]
    · have hTw_S : T w ∈ S := by
        change twoPlusEquivMap b₁ b₂ eqS w ∈ S
        simp [twoPlusEquivMap, hw0, hw1]
      obtain ⟨hw_b1, hw_b2, hw_col⟩ := (Finset.mem_filter.mp (hSA' hTw_S)).2
      let i₀ : Fin r := ⟨0, by omega⟩
      let i₁ : Fin r := ⟨1, by omega⟩
      have hTi₀ : T i₀ = b₁ := by simp [T, twoPlusEquivMap, i₀]
      have hTi₁ : T i₁ = b₂ := by simp [T, twoPlusEquivMap, i₁]
      have hwi₀ : w ≠ i₀ := fun h ↦ hw0 (congrArg Fin.val h)
      have hwi₁ : w ≠ i₁ := fun h ↦ hw1 (congrArg Fin.val h)
      have hne_edges :
          (⟨s(w, i₀), hwi₀⟩ : (⊤ : SimpleGraph (Fin r)).edgeSet) ≠ ⟨s(w, i₁), hwi₁⟩ := by
        intro h
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hi01⟩ | ⟨hwi, _⟩
        · exact absurd (congrArg Fin.val hi01) (by simp [i₀, i₁])
        · exact hwi₁ hwi
      refine ⟨⟨s(w, i₀), hwi₀⟩, ⟨s(w, i₁), hwi₁⟩, hne_edges, ?_⟩
      have hsub1 : T.mapEdgeSet ⟨s(w, i₀), hwi₀⟩ = ⟨s(T w, b₁), hw_b1⟩ :=
        Subtype.ext (by change s(T w, T i₀) = s(T w, b₁); rw [hTi₀])
      have hsub2 : T.mapEdgeSet ⟨s(w, i₁), hwi₁⟩ = ⟨s(T w, b₂), hw_b2⟩ :=
        Subtype.ext (by change s(T w, T i₁) = s(T w, b₂); rw [hTi₁])
      rw [hsub1, hsub2]
      exact hw_col

/-- For every integer `r ≥ 8`, the local rainbow number of the complete graph `K_r` satisfies
`n ^ (2 / 3) = O(C(n, K_r))`. -/
theorem isBigO_rpow_localRainbowNumber_top {r : ℕ} (hr : 8 ≤ r) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (⊤ : SimpleGraph (Fin r)) : ℝ)) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  refine isBigO_rpow_localRainbowNumber_of_scaled (m := 2) (N₀ := (24 * r) ^ 3)
    (α := (2 : ℝ) / 3) (c := (1 : ℝ) / 24) (by omega) (by norm_num) (by norm_num) ?_
  intro n hn k hk hk_le
  exact not_hasLocalRainbowColoring_top_of_bounds hr hk (by exact_mod_cast hn) hk_le

end Cliques

section CompleteBipartiteAndSparseUnion

/-- Given two distinct edges `e₁, e₂` in `K_N` whose endpoints lie in `L` (`4 ≤ L.card`), there
exist 4 pairwise distinct vertices `v₁, v₂, u₁, u₂ ∈ L` such that `e₁.1 = s(v₁, v₂)` and either
`e₂.1 = s(u₁, u₂)` or `e₂.1 = s(v₂, u₁)`. -/
private lemma exists_four_vertices_containing_two_edges {V : Type*}
    {L : Finset V} (hL : 4 ≤ L.card)
    {e₁ e₂ : (⊤ : SimpleGraph V).edgeSet} (hne : e₁ ≠ e₂)
    (he₁ : ∀ v ∈ e₁.1, v ∈ L) (he₂ : ∀ v ∈ e₂.1, v ∈ L) :
    ∃ v₁ v₂ u₁ u₂ : V,
      v₁ ∈ L ∧ v₂ ∈ L ∧ u₁ ∈ L ∧ u₂ ∈ L ∧
      v₁ ≠ v₂ ∧ v₁ ≠ u₁ ∧ v₁ ≠ u₂ ∧ v₂ ≠ u₁ ∧ v₂ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      e₁.1 = s(v₁, v₂) ∧ (e₂.1 = s(u₁, u₂) ∨ e₂.1 = s(v₂, u₁)) := by
  classical
  obtain ⟨a, b, ha, hb, hab, he₁_eq⟩ := exists_endpoints_of_mem_edgesOn he₁
  obtain ⟨c, d, hc, hd, hcd, he₂_eq⟩ := exists_endpoints_of_mem_edgesOn he₂
  have pick_fourth : ∀ {x y z : V}, x ∈ L → y ∈ L → z ∈ L →
      ∃ w ∈ L, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro x y z _ _ _
    have hcard : ({x, y, z} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hpos : 0 < (L \ {x, y, z}).card := by
      have := Finset.le_card_sdiff {x, y, z} L
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    push Not at hw
    exact ⟨w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  by_cases hac : a = c
  · subst hac
    have hdb : d ≠ b := fun h ↦ hne (Subtype.ext (he₁_eq.trans (by rw [he₂_eq, h])))
    obtain ⟨w, hwL, hwb, hwa, hwd⟩ := pick_fourth hb ha hd
    exact ⟨b, a, d, w, hb, ha, hd, hwL, hab.symm, hdb.symm, hwb.symm, hcd, hwa.symm, hwd.symm,
      he₁_eq.trans Sym2.eq_swap, Or.inr he₂_eq⟩
  · by_cases had : a = d
    · subst had
      have hcb : c ≠ b := fun h ↦
        hne (Subtype.ext (he₁_eq.trans (by rw [he₂_eq, h, Sym2.eq_swap])))
      obtain ⟨w, hwL, hwb, hwa, hwc⟩ := pick_fourth hb ha hc
      exact ⟨b, a, c, w, hb, ha, hc, hwL, hab.symm, hcb.symm, hwb.symm, hcd.symm, hwa.symm,
        hwc.symm, he₁_eq.trans Sym2.eq_swap, Or.inr (he₂_eq.trans Sym2.eq_swap)⟩
    · by_cases hbc : b = c
      · subst hbc
        obtain ⟨w, hwL, hwa, hwb, hwd⟩ := pick_fourth ha hb hd
        exact ⟨a, b, d, w, ha, hb, hd, hwL, hab, had, hwa.symm, hcd, hwb.symm, hwd.symm,
          he₁_eq, Or.inr he₂_eq⟩
      · by_cases hbd : b = d
        · subst hbd
          obtain ⟨w, hwL, hwa, hwb, hwc⟩ := pick_fourth ha hb hc
          exact ⟨a, b, c, w, ha, hb, hc, hwL, hab, hac, hwa.symm, hcd.symm, hwb.symm, hwc.symm,
            he₁_eq, Or.inr (he₂_eq.trans Sym2.eq_swap)⟩
        · exact ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, he₁_eq, Or.inl he₂_eq⟩

/-- Single bipartite-extension step: given `C ⊆ E_R` with `U.card.choose 2 < C.card` and an anchor
edge `e0` whose endpoints lie in `U`, yields an edge `e' ∈ C` (`e' ≠ e0`) together with endpoints
`x, y ∈ V_R'` and an extended 2-coloring agreeing with `col` on `U` and separating `x, y`. -/
private lemma choose_bipartite_step {V : Type*} [Finite V]
    {V_R' U : Finset V} {E_R C : Finset (⊤ : SimpleGraph V).edgeSet}
    {e0 : (⊤ : SimpleGraph V).edgeSet} {col : V → Bool}
    (hER : ∀ e ∈ E_R, ∀ v ∈ e.1, v ∈ V_R')
    (hCE : C ⊆ E_R) (he0U : ∀ v ∈ e0.1, v ∈ U)
    (hcard : U.card.choose 2 < C.card) :
    ∃ (e' : (⊤ : SimpleGraph V).edgeSet) (x y : V) (col' : V → Bool),
      e' ∈ C ∧ e' ≠ e0 ∧
      x ∈ V_R' ∧ y ∈ V_R' ∧ x ≠ y ∧ e'.1 = s(x, y) ∧
      (∀ v ∈ U, col' v = col v) ∧ col' x ≠ col' y := by
  obtain ⟨e', he'C, w, hw_mem, hw_out⟩ := exists_edge_not_subset_of_card_gt hcard
  obtain ⟨x, y, hx, hy, hxy, he'_eq⟩ := exists_endpoints_of_mem_edgesOn (hER e' (hCE he'C))
  have hout : x ∉ U ∨ y ∉ U := by
    rw [he'_eq, Sym2.mem_iff] at hw_mem
    rcases hw_mem with rfl | rfl
    · exact Or.inl hw_out
    · exact Or.inr hw_out
  obtain ⟨col', hagree, hsep⟩ := extend_bipartition_by_edge hxy hout
  exact ⟨e', x, y, col', he'C, fun h ↦ hw_out (he0U w (h ▸ hw_mem)),
    hx, hy, hxy, he'_eq, hagree, hsep⟩

/-- Given a 2-coloring `col : V → Bool` separating the endpoints of 5 edges `ep 0..4` inside `V_R'`,
produces disjoint subsets `B₁, B₂ ⊆ V_R'` of cardinality at most 5 such that every edge `ep i`
crosses between `B₁` and `B₂`. -/
private lemma exists_bipartition_parts_of_five_edges {V : Type*}
    {V_R' : Finset V} {ep : Fin 5 → (⊤ : SimpleGraph V).edgeSet}
    {col : V → Bool}
    (hend : ∀ i : Fin 5, ∃ x ∈ V_R', ∃ y ∈ V_R', (ep i).1 = s(x, y) ∧ col x ≠ col y) :
    ∃ B₁ B₂ : Finset V,
      B₁ ⊆ V_R' ∧ B₂ ⊆ V_R' ∧ Disjoint B₁ B₂ ∧ B₁.card ≤ 5 ∧ B₂.card ≤ 5 ∧
      ∀ i : Fin 5, ∃ a ∈ B₁, ∃ b ∈ B₂, (ep i).1 = s(a, b) := by
  classical
  have hchoice : ∀ i : Fin 5, ∃ a ∈ V_R', ∃ b ∈ V_R',
      (ep i).1 = s(a, b) ∧ col a = false ∧ col b = true := fun i ↦ by
    obtain ⟨x, hx, y, hy, heq, hne⟩ := hend i
    cases hcx : col x <;> cases hcy : col y
    · exact (hne (hcx.trans hcy.symm)).elim
    · exact ⟨x, hx, y, hy, heq, hcx, hcy⟩
    · exact ⟨y, hy, x, hx, heq.trans Sym2.eq_swap, hcy, hcx⟩
    · exact (hne (hcx.trans hcy.symm)).elim
  choose leftV hleft_mem rightV hright_mem hep_eq hleft_col hright_col using hchoice
  refine ⟨Finset.univ.image leftV, Finset.univ.image rightV, ?_, ?_, ?_,
    Finset.card_image_le.trans (by simp), Finset.card_image_le.trans (by simp), fun i ↦
      ⟨leftV i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
       rightV i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hep_eq i⟩⟩
  · intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hleft_mem i
  · intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hright_mem i
  · rw [Finset.disjoint_left]; intro v hv₁ hv₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv₂
    exact Bool.false_ne_true ((hleft_col i).symm.trans (hj ▸ hright_col j))

/-- Given `E_R` induced by `V_R'` with `50 * k < E_R.card` and 4 vertices `v₁, v₂, u₁, u₂`, finds 5
edges `ep 0..4` inside `V_R'` forming a bipartite graph (with parts `B₁, B₂ ⊆ V_R'` of size at most
5) such that `ep 1..4` are distinct from `ep 0` and match `ep 0` under `f v₁, f v₂, f u₁, f u₂`. -/
private lemma extract_five_bipartite_edges {N k : ℕ}
    (V_R' : Finset (Fin N)) (v₁ v₂ u₁ u₂ : Fin N)
    (f : Fin N → TopEdgeLabeling (Fin N) (Fin k))
    (hER_gt : 50 * k < (Finset.univ.filter
      fun e : (⊤ : SimpleGraph (Fin N)).edgeSet ↦ ∀ v ∈ e.1, v ∈ V_R').card) :
    ∃ (ep : Fin 5 → (⊤ : SimpleGraph (Fin N)).edgeSet) (B₁ B₂ : Finset (Fin N)),
      (ep 1 ≠ ep 0 ∧ f v₁ (ep 1) = f v₁ (ep 0)) ∧
      (ep 2 ≠ ep 0 ∧ f v₂ (ep 2) = f v₂ (ep 0)) ∧
      (ep 3 ≠ ep 0 ∧ f u₁ (ep 3) = f u₁ (ep 0)) ∧
      (ep 4 ≠ ep 0 ∧ f u₂ (ep 4) = f u₂ (ep 0)) ∧
      B₁ ⊆ V_R' ∧ B₂ ⊆ V_R' ∧ Disjoint B₁ B₂ ∧
      B₁.card ≤ 5 ∧ B₂.card ≤ 5 ∧
      (∀ i : Fin 5, ∃ a ∈ B₁, ∃ b ∈ B₂, (ep i).1 = s(a, b)) := by
  classical
  set E_R : Finset (⊤ : SimpleGraph (Fin N)).edgeSet :=
    Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ V_R'
  have hER_mem : ∀ e ∈ E_R, ∀ v ∈ e.1, v ∈ V_R' := fun e he ↦ (Finset.mem_filter.mp he).2
  let g : Fin 4 → (⊤ : SimpleGraph (Fin N)).edgeSet → Fin k :=
    fun i e ↦ match i with
      | ⟨0, _⟩ => f v₁ e | ⟨1, _⟩ => f v₂ e | ⟨2, _⟩ => f u₁ e | ⟨3, _⟩ => f u₂ e
  let m : Fin 4 → ℕ := ![2, 7, 16, 29]
  have hm : ∀ i : Fin 4, 1 ≤ m i := fun i ↦ by fin_cases i <;> decide
  have hpop_cond : (∑ i : Fin 4, (m i - 1) * Fintype.card (Fin k)) < E_R.card := by
    have hsum : (∑ i : Fin 4, (m i - 1) * Fintype.card (Fin k)) = 50 * k := by
      simp only [Fin.sum_univ_four, m, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fintype.card_fin]
      omega
    omega
  obtain ⟨e0, he0, he0_pop⟩ := exists_mem_forall_color_class_ge E_R g m hm hpop_cond
  have hpop0 : 2 ≤ (E_R.filter fun e ↦ f v₁ e = f v₁ e0).card := by simpa [g, m] using he0_pop 0
  have hpop1 : 7 ≤ (E_R.filter fun e ↦ f v₂ e = f v₂ e0).card := by simpa [g, m] using he0_pop 1
  have hpop2 : 16 ≤ (E_R.filter fun e ↦ f u₁ e = f u₁ e0).card := by simpa [g, m] using he0_pop 2
  have hpop3 : 29 ≤ (E_R.filter fun e ↦ f u₂ e = f u₂ e0).card := by simpa [g, m] using he0_pop 3
  obtain ⟨x0, y0, hx0, hy0, hxy0, he0_eq⟩ := exists_endpoints_of_mem_edgesOn (hER_mem e0 he0)
  set U1 : Finset (Fin N) := {x0, y0}
  let col1 : Fin N → Bool := fun v ↦ decide (v = x0)
  have hcol1_0 : col1 x0 ≠ col1 y0 := by simp [col1, hxy0.symm]
  have hU1_card : U1.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have he0_U1 : ∀ v ∈ e0.1, v ∈ U1 := by
    intro v hv; rw [he0_eq, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [U1]
  have hU1_ch : U1.card.choose 2 < (E_R.filter fun e ↦ f v₁ e = f v₁ e0).card := by
    have := (Nat.choose_le_choose 2 hU1_card).trans (by decide : Nat.choose 2 2 ≤ 1); omega
  obtain ⟨e1', x1, y1, col2, he1'_mem, he1'_ne0, hx1, hy1, _, he1'_eq, hcol2_ag, hcol2_1⟩ :=
    choose_bipartite_step hER_mem (Finset.filter_subset _ E_R) he0_U1 hU1_ch
  have hcol2_0 : col2 x0 ≠ col2 y0 := by
    rw [hcol2_ag x0 (by simp [U1]), hcol2_ag y0 (by simp [U1])]; exact hcol1_0
  set U2 : Finset (Fin N) := insert x1 (insert y1 U1)
  have hU2_card : U2.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hU1_card 1)) 1)
  have he0_U2 : ∀ v ∈ e0.1, v ∈ U2 := fun v hv ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he0_U1 v hv))
  have hU2_ch : U2.card.choose 2 < (E_R.filter fun e ↦ f v₂ e = f v₂ e0).card := by
    have := (Nat.choose_le_choose 2 hU2_card).trans (by decide : Nat.choose 4 2 ≤ 6); omega
  obtain ⟨e2', x2, y2, col3, he2'_mem, he2'_ne0, hx2, hy2, _, he2'_eq, hcol3_ag, hcol3_2⟩ :=
    choose_bipartite_step hER_mem (Finset.filter_subset _ E_R) he0_U2 hU2_ch
  have hcol3_0 : col3 x0 ≠ col3 y0 := by
    rw [hcol3_ag x0 (by simp [U2, U1]), hcol3_ag y0 (by simp [U2, U1])]; exact hcol2_0
  have hcol3_1 : col3 x1 ≠ col3 y1 := by
    rw [hcol3_ag x1 (by simp [U2]), hcol3_ag y1 (by simp [U2])]; exact hcol2_1
  set U3 : Finset (Fin N) := insert x2 (insert y2 U2)
  have hU3_card : U3.card ≤ 6 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hU2_card 1)) 1)
  have he0_U3 : ∀ v ∈ e0.1, v ∈ U3 := fun v hv ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he0_U2 v hv))
  have hU3_ch : U3.card.choose 2 < (E_R.filter fun e ↦ f u₁ e = f u₁ e0).card := by
    have := (Nat.choose_le_choose 2 hU3_card).trans (by decide : Nat.choose 6 2 ≤ 15); omega
  obtain ⟨e3', x3, y3, col4, he3'_mem, he3'_ne0, hx3, hy3, _, he3'_eq, hcol4_ag, hcol4_3⟩ :=
    choose_bipartite_step hER_mem (Finset.filter_subset _ E_R) he0_U3 hU3_ch
  have hcol4_0 : col4 x0 ≠ col4 y0 := by
    rw [hcol4_ag x0 (by simp [U3, U2, U1]), hcol4_ag y0 (by simp [U3, U2, U1])]; exact hcol3_0
  have hcol4_1 : col4 x1 ≠ col4 y1 := by
    rw [hcol4_ag x1 (by simp [U3, U2]), hcol4_ag y1 (by simp [U3, U2])]; exact hcol3_1
  have hcol4_2 : col4 x2 ≠ col4 y2 := by
    rw [hcol4_ag x2 (by simp [U3]), hcol4_ag y2 (by simp [U3])]; exact hcol3_2
  set U4 : Finset (Fin N) := insert x3 (insert y3 U3)
  have hU4_card : U4.card ≤ 8 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hU3_card 1)) 1)
  have he0_U4 : ∀ v ∈ e0.1, v ∈ U4 := fun v hv ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he0_U3 v hv))
  have hU4_ch : U4.card.choose 2 < (E_R.filter fun e ↦ f u₂ e = f u₂ e0).card := by
    have := (Nat.choose_le_choose 2 hU4_card).trans (by decide : Nat.choose 8 2 ≤ 28); omega
  obtain ⟨e4', x4, y4, col5, he4'_mem, he4'_ne0, hx4, hy4, _, he4'_eq, hcol5_ag, hcol5_4⟩ :=
    choose_bipartite_step hER_mem (Finset.filter_subset _ E_R) he0_U4 hU4_ch
  have hcol5_0 : col5 x0 ≠ col5 y0 := by
    rw [hcol5_ag x0 (by simp [U4, U3, U2, U1]), hcol5_ag y0 (by simp [U4, U3, U2, U1])]
    exact hcol4_0
  have hcol5_1 : col5 x1 ≠ col5 y1 := by
    rw [hcol5_ag x1 (by simp [U4, U3, U2]), hcol5_ag y1 (by simp [U4, U3, U2])]; exact hcol4_1
  have hcol5_2 : col5 x2 ≠ col5 y2 := by
    rw [hcol5_ag x2 (by simp [U4, U3]), hcol5_ag y2 (by simp [U4, U3])]; exact hcol4_2
  have hcol5_3 : col5 x3 ≠ col5 y3 := by
    rw [hcol5_ag x3 (by simp [U4]), hcol5_ag y3 (by simp [U4])]; exact hcol4_3
  let ep : Fin 5 → (⊤ : SimpleGraph (Fin N)).edgeSet := ![e0, e1', e2', e3', e4']
  have hend : ∀ i : Fin 5, ∃ x ∈ V_R', ∃ y ∈ V_R', (ep i).1 = s(x, y) ∧ col5 x ≠ col5 y := by
    intro i; fin_cases i
    · exact ⟨x0, hx0, y0, hy0, he0_eq, hcol5_0⟩
    · exact ⟨x1, hx1, y1, hy1, he1'_eq, hcol5_1⟩
    · exact ⟨x2, hx2, y2, hy2, he2'_eq, hcol5_2⟩
    · exact ⟨x3, hx3, y3, hy3, he3'_eq, hcol5_3⟩
    · exact ⟨x4, hx4, y4, hy4, he4'_eq, hcol5_4⟩
  obtain ⟨B₁, B₂, hB₁_sub, hB₂_sub, hB_disj, hB₁_card, hB₂_card, hep_cross⟩ :=
    exists_bipartition_parts_of_five_edges hend
  exact ⟨ep, B₁, B₂,
    ⟨he1'_ne0, (Finset.mem_filter.mp he1'_mem).2⟩,
    ⟨he2'_ne0, (Finset.mem_filter.mp he2'_mem).2⟩,
    ⟨he3'_ne0, (Finset.mem_filter.mp he3'_mem).2⟩,
    ⟨he4'_ne0, (Finset.mem_filter.mp he4'_mem).2⟩,
    hB₁_sub, hB₂_sub, hB_disj, hB₁_card, hB₂_card, hep_cross⟩

/-- Core extraction lemma for Section 3.2: given `3 * n` `k`-colorings `f` of `K_{3n}` with
`1 ≤ k ≤ (1 / 60) * n ^ (2 / 3)` and `((max 24 (M + 10)) ^ 3 ≤ n)`, produces disjoint vertex sets
`L, V_R'` with `M + 10 ≤ V_R'.card`, 4 distinct vertices `v₁, v₂, u₁, u₂ ∈ L` carrying two distinct
edges `e₁, e₂` monochromatic under every `f a` (`a ∈ V_R'`), and 5 bipartite edges `ep 0..4` inside
`V_R'` (with parts `B₁, B₂ ⊆ V_R'` of size at most 5) witnessing non-rainbow colorings at
`v₁, v₂, u₁, u₂`. -/
private lemma extract_bipartite_obstruction {n k M : ℕ}
    (hk : 1 ≤ k)
    (hn_large : ((max 24 (M + 10) : ℕ) : ℝ) ^ 3 ≤ (n : ℝ))
    (hk_le : (k : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3))
    (f : Fin (3 * n) → TopEdgeLabeling (Fin (3 * n)) (Fin k)) :
    ∃ (L V_R' : Finset (Fin (3 * n))) (v₁ v₂ u₁ u₂ : Fin (3 * n))
      (e₁ e₂ : (⊤ : SimpleGraph (Fin (3 * n))).edgeSet)
      (ep : Fin 5 → (⊤ : SimpleGraph (Fin (3 * n))).edgeSet)
      (B₁ B₂ : Finset (Fin (3 * n))),
      Disjoint L V_R' ∧ M + 10 ≤ V_R'.card ∧
      v₁ ∈ L ∧ v₂ ∈ L ∧ u₁ ∈ L ∧ u₂ ∈ L ∧
      v₁ ≠ v₂ ∧ v₁ ≠ u₁ ∧ v₁ ≠ u₂ ∧ v₂ ≠ u₁ ∧ v₂ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      e₁ ≠ e₂ ∧ e₁.1 = s(v₁, v₂) ∧ (e₂.1 = s(u₁, u₂) ∨ e₂.1 = s(v₂, u₁)) ∧
      (∀ a ∈ V_R', f a e₁ = f a e₂) ∧
      (ep 1 ≠ ep 0 ∧ f v₁ (ep 1) = f v₁ (ep 0)) ∧
      (ep 2 ≠ ep 0 ∧ f v₂ (ep 2) = f v₂ (ep 0)) ∧
      (ep 3 ≠ ep 0 ∧ f u₁ (ep 3) = f u₁ (ep 0)) ∧
      (ep 4 ≠ ep 0 ∧ f u₂ (ep 4) = f u₂ (ep 0)) ∧
      B₁ ⊆ V_R' ∧ B₂ ⊆ V_R' ∧ Disjoint B₁ B₂ ∧ B₁.card ≤ 5 ∧ B₂.card ≤ 5 ∧
      (∀ i : Fin 5, ∃ a ∈ B₁, ∃ b ∈ B₂, (ep i).1 = s(a, b)) := by
  classical
  have hn13_ge := le_rpow_one_third_of_cube_le hn_large
  have hn13_ge_24 : (24 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
    le_trans (by exact_mod_cast le_max_left 24 (M + 10)) hn13_ge
  have hn13_ge_M : ((M + 10 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
    le_trans (by exact_mod_cast le_max_right 24 (M + 10)) hn13_ge
  have hn_ge2 : 2 ≤ n := by
    have hnat : max 24 (M + 10) ^ 3 ≤ n := by exact_mod_cast hn_large
    have h2 : 2 ≤ max 24 (M + 10) ^ 3 :=
      (by decide : 2 ≤ 24 ^ 3).trans (Nat.pow_le_pow_left (le_max_left 24 (M + 10)) 3)
    exact h2.trans hnat
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2k_le_n2 : 2 * k ≤ n ^ 2 := by
    have hmul := rpow_one_third_mul_two_thirds hn_pos_real.le
    have hnn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn_pos_real.le _
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact_mod_cast (show 2 * (k : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)
  obtain ⟨X, L, -, hL_card, hdisj_XL, htriples⟩ := lemma_kst hk hn_ge2 h2k_le_n2 f
  let E_L : Finset (⊤ : SimpleGraph (Fin (3 * n))).edgeSet :=
    Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ L
  change (n : ℝ) ^ 5 / (3 * (k : ℝ)) ≤
    (((X ×ˢ E_L.offDiag).filter fun q ↦ f q.1 q.2.1 = f q.1 q.2.2).card : ℝ) at htriples
  have hEL_card : E_L.card = n * (2 * n - 1) :=
    (card_edgesOn_eq_choose L).trans (by
      rw [hL_card, Nat.choose_two_right, Nat.mul_assoc 2 n (2 * n - 1),
        Nat.mul_div_cancel_left _ (by decide)])
  have hEL_off_ne : E_L.offDiag.Nonempty := by
    refine offDiag_nonempty_of_card_ge_two ?_
    rw [hEL_card]
    exact le_trans (by decide : 2 ≤ 2 * 3) (Nat.mul_le_mul hn_ge2 (by omega))
  obtain ⟨⟨e₁, e₂⟩, he_off, hVR'_real⟩ :=
    exists_snd_fiber_card_ge_real X E_L.offDiag (fun b p ↦ f b p.1 = f b p.2) hEL_off_ne htriples
  rcases Finset.mem_offDiag.mp he_off with ⟨he₁_EL, he₂_EL, he₁₂⟩
  let V_R' : Finset (Fin (3 * n)) := X.filter fun b ↦ f b e₁ = f b e₂
  have hdisj_L_VR' : Disjoint L V_R' := hdisj_XL.symm.mono_right (Finset.filter_subset _ X)
  have hVR'_ge_5 : 5 * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (V_R'.card : ℝ) := by
    have hEL_off_le : (E_L.offDiag.card : ℝ) ≤ 4 * (n : ℝ) ^ 4 := by
      have hEL_le : E_L.card ≤ 2 * n ^ 2 := by
        rw [hEL_card]; have := Nat.sub_le (2 * n) 1; nlinarith
      exact_mod_cast (show E_L.offDiag.card ≤ 4 * n ^ 4 by
        rw [Finset.offDiag_card]
        have hsq := Nat.mul_le_mul hEL_le hEL_le
        have h4 : (2 * n ^ 2) * (2 * n ^ 2) = 4 * n ^ 4 := by ring
        omega)
    have hEL_off_pos : (0 : ℝ) < (E_L.offDiag.card : ℝ) := by exact_mod_cast hEL_off_ne.card_pos
    have hstep1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) ^ 5 / (3 * (k : ℝ)))
      hEL_off_pos hEL_off_le
    have hstep2 : 5 * (n : ℝ) ^ ((1 : ℝ) / 3) ≤
        (n : ℝ) ^ 5 / (3 * (k : ℝ)) / (4 * (n : ℝ) ^ 4) := by
      rw [show (n : ℝ) ^ 5 / (3 * (k : ℝ)) / (4 * (n : ℝ) ^ 4) = (n : ℝ) / (12 * (k : ℝ)) by
        field_simp [hn_pos_real.ne', hk_rpos.ne']; ring, le_div_iff₀ (by positivity)]
      nlinarith [rpow_one_third_mul_two_thirds hn_pos_real.le,
        Real.rpow_nonneg hn_pos_real.le ((1 : ℝ) / 3)]
    exact hstep2.trans (hstep1.trans hVR'_real)
  have hVR'_ge_M : M + 10 ≤ V_R'.card := by
    exact_mod_cast (show ((M + 10 : ℕ) : ℝ) ≤ (V_R'.card : ℝ) by linarith)
  obtain ⟨v₁, v₂, u₁, u₂, hv₁L, hv₂L, hu₁L, hu₂L,
      hv₁₂, hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂, hu₁₂, he₁_eq, he₂_eq⟩ :=
    exists_four_vertices_containing_two_edges (by omega : 4 ≤ L.card) he₁₂
      (Finset.mem_filter.mp he₁_EL).2 (Finset.mem_filter.mp he₂_EL).2
  have hER_gt : 50 * k < (Finset.univ.filter
      fun e : (⊤ : SimpleGraph (Fin (3 * n))).edgeSet ↦ ∀ v ∈ e.1, v ∈ V_R').card := by
    rw [card_edgesOn_eq_choose V_R']
    have hchoose := choose_two_ge_real (by omega : 4 ≤ V_R'.card)
    have hsq : 25 / 4 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (V_R'.card : ℝ) ^ 2 / 4 := by
      rw [rpow_two_thirds_eq_sq_one_third hn_pos_real.le]
      have hsq' : (5 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ≤ (V_R'.card : ℝ) ^ 2 := by gcongr
      nlinarith
    have hpos23 : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos_real _
    exact_mod_cast (show (50 * (k : ℝ)) < ((V_R'.card.choose 2 : ℕ) : ℝ) by linarith)
  obtain ⟨ep, B₁, B₂, h1, h2, h3, h4, hB₁_sub, hB₂_sub, hB_disj, hB₁_card, hB₂_card, hep_cross⟩ :=
    extract_five_bipartite_edges V_R' v₁ v₂ u₁ u₂ f hER_gt
  exact ⟨L, V_R', v₁, v₂, u₁, u₂, e₁, e₂, ep, B₁, B₂, hdisj_L_VR', hVR'_ge_M,
    hv₁L, hv₂L, hu₁L, hu₂L, hv₁₂, hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂, hu₁₂, he₁₂, he₁_eq, he₂_eq,
    fun a ha ↦ (Finset.mem_filter.mp ha).2, h1, h2, h3, h4,
    hB₁_sub, hB₂_sub, hB_disj, hB₁_card, hB₂_card, hep_cross⟩

/-- Helper padding two disjoint subsets `B₁, B₂ ⊆ V_R'` into disjoint subsets `A₁, A₂ ⊆ V_R'` of
prescribed sizes `p, q` (when `B₁.card ≤ p`, `B₂.card ≤ q`, and `p + q ≤ V_R'.card`). -/
private lemma exists_disjoint_supersets_card_eq {V : Type*}
    {B₁ B₂ V_R' : Finset V} {p q : ℕ}
    (hB₁ : B₁ ⊆ V_R') (hB₂ : B₂ ⊆ V_R') (hdisj : Disjoint B₁ B₂)
    (hp : B₁.card ≤ p) (hq : B₂.card ≤ q) (hpq : p + q ≤ V_R'.card) :
    ∃ A₁ A₂ : Finset V,
      B₁ ⊆ A₁ ∧ B₂ ⊆ A₂ ∧ A₁ ⊆ V_R' ∧ A₂ ⊆ V_R' ∧ Disjoint A₁ A₂ ∧
      A₁.card = p ∧ A₂.card = q := by
  classical
  have hB₁_sub : B₁ ⊆ V_R' \ B₂ := Finset.subset_sdiff.mpr ⟨hB₁, hdisj⟩
  have hp_le : p ≤ (V_R' \ B₂).card := by rw [Finset.card_sdiff_of_subset hB₂]; omega
  obtain ⟨A₁, hB₁A₁, hA₁_sub, hA₁_card⟩ := exists_superset_card_eq hB₁_sub hp hp_le
  have hA₁_VR : A₁ ⊆ V_R' := hA₁_sub.trans Finset.sdiff_subset
  have hdisj_A₁B₂ : Disjoint A₁ B₂ :=
    Finset.disjoint_left.mpr fun x hxA₁ hxB₂ ↦ (Finset.mem_sdiff.mp (hA₁_sub hxA₁)).2 hxB₂
  have hB₂_sub : B₂ ⊆ V_R' \ A₁ := Finset.subset_sdiff.mpr ⟨hB₂, hdisj_A₁B₂.symm⟩
  have hq_le : q ≤ (V_R' \ A₁).card := by rw [Finset.card_sdiff_of_subset hA₁_VR, hA₁_card]; omega
  obtain ⟨A₂, hB₂A₂, hA₂_sub, hA₂_card⟩ := exists_superset_card_eq hB₂_sub hq hq_le
  have hdisj_A₁A₂ : Disjoint A₁ A₂ :=
    Finset.disjoint_left.mpr fun x hxA₁ hxA₂ ↦ (Finset.mem_sdiff.mp (hA₂_sub hxA₂)).2 hxA₁
  exact ⟨A₁, A₂, hB₁A₁, hB₂A₂, hA₁_VR, hA₂_sub.trans Finset.sdiff_subset,
    hdisj_A₁A₂, hA₁_card, hA₂_card⟩

private lemma not_hasLocalRainbowColoring_completeBipartiteGraph_of_bounds {s t n k : ℕ}
    (hs : 7 ≤ s) (ht : 7 ≤ t) (hk : 1 ≤ k)
    (hn_large : ((max 24 ((s + t) + 10) : ℕ) : ℝ) ^ 3 ≤ (n : ℝ))
    (hk_le : (k : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring (3 * n) (completeBipartiteGraph (Fin s) (Fin t)) k := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨L, V_R', v₁, v₂, u₁, u₂, e₁, e₂, ep, B₁, B₂, hdisj_L_VR', hVR'_card,
      hv₁L, hv₂L, hu₁L, hu₂L, hv₁₂, hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂, hu₁₂,
      he₁₂, he₁_eq, he₂_eq, hVR'_col,
      ⟨hep1_ne, hep1_col⟩, ⟨hep2_ne, hep2_col⟩, ⟨hep3_ne, hep3_col⟩, ⟨hep4_ne, hep4_col⟩,
      hB₁_sub, hB₂_sub, hB_disj, hB₁_card, hB₂_card, hep_cross⟩ :=
    extract_bipartite_obstruction (M := s + t) hk hn_large hk_le f
  obtain ⟨A₁, A₂, hB₁A₁, hB₂A₂, hA₁_VR, hA₂_VR, hA_disj, hA₁_card, hA₂_card⟩ :=
    exists_disjoint_supersets_card_eq hB₁_sub hB₂_sub hB_disj
      (by omega : B₁.card ≤ s - 2) (by omega : B₂.card ≤ t - 2) (by omega)
  let eqA₁ : Fin (s - 2) ≃ A₁ := (Finset.equivFinOfCardEq hA₁_card).symm
  let eqA₂ : Fin (t - 2) ≃ A₂ := (Finset.equivFinOfCardEq hA₂_card).symm
  let leftMap : Fin s → Fin (3 * n) := twoPlusEquivMap v₁ u₁ eqA₁
  let rightMap : Fin t → Fin (3 * n) := twoPlusEquivMap v₂ u₂ eqA₂
  let φ_fun : Fin s ⊕ Fin t → Fin (3 * n) := Sum.elim leftMap rightMap
  have hL_not_VR' : ∀ x ∈ L, ∀ y ∈ V_R', x ≠ y :=
    fun x hx y hy h ↦ Finset.disjoint_left.mp hdisj_L_VR' hx (h ▸ hy)
  have hleft_inj : Function.Injective leftMap :=
    twoPlusEquivMap_injective hv₁u₁
      (fun h ↦ hL_not_VR' v₁ hv₁L v₁ (hA₁_VR h) rfl)
      (fun h ↦ hL_not_VR' u₁ hu₁L u₁ (hA₁_VR h) rfl) eqA₁
  have hright_inj : Function.Injective rightMap :=
    twoPlusEquivMap_injective hv₂u₂
      (fun h ↦ hL_not_VR' v₂ hv₂L v₂ (hA₂_VR h) rfl)
      (fun h ↦ hL_not_VR' u₂ hu₂L u₂ (hA₂_VR h) rfl) eqA₂
  have hleft_ne_right : ∀ i : Fin s, ∀ j : Fin t, leftMap i ≠ rightMap j := by
    intro i j hij
    dsimp only [leftMap, rightMap, twoPlusEquivMap] at hij
    split_ifs at hij
    · exact hv₁₂ hij
    · exact hv₁u₂ hij
    · exact hL_not_VR' v₁ hv₁L _ (hA₂_VR (eqA₂ _).2) hij
    · exact hv₂u₁ hij.symm
    · exact hu₁₂ hij
    · exact hL_not_VR' u₁ hu₁L _ (hA₂_VR (eqA₂ _).2) hij
    · exact hL_not_VR' v₂ hv₂L _ (hA₁_VR (eqA₁ _).2) hij.symm
    · exact hL_not_VR' u₂ hu₂L _ (hA₁_VR (eqA₁ _).2) hij.symm
    · exact Finset.disjoint_left.mp hA_disj (eqA₁ _).2 (hij ▸ (eqA₂ _).2)
  have hφ_inj : Function.Injective φ_fun := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (hleft_inj hij)
    · exact (hleft_ne_right i j hij).elim
    · exact (hleft_ne_right j i hij.symm).elim
    · exact congrArg Sum.inr (hright_inj hij)
  let T : (completeBipartiteGraph (Fin s) (Fin t)).Copy (⊤ : SimpleGraph (Fin (3 * n))) :=
    { toHom := { toFun := φ_fun, map_rel' := fun hadj ↦ hφ_inj.ne hadj.ne }
      injective' := hφ_inj }
  have hlift_ep : ∀ r : Fin 5,
      ∃ e : (completeBipartiteGraph (Fin s) (Fin t)).edgeSet, T.mapEdgeSet e = ep r := fun r ↦ by
    obtain ⟨a, haB₁, b, hbB₂, hr_eq⟩ := hep_cross r
    obtain ⟨i, hi⟩ := twoPlusEquivMap_surj_on v₁ u₁ eqA₁ (hB₁A₁ haB₁)
    obtain ⟨j, hj⟩ := twoPlusEquivMap_surj_on v₂ u₂ eqA₂ (hB₂A₂ hbB₂)
    refine ⟨⟨s(.inl i, .inr j), by simp⟩, Subtype.ext ?_⟩
    change s(leftMap i, rightMap j) = (ep r).1
    rw [show leftMap i = a from hi, show rightMap j = b from hj, hr_eq]
  obtain ⟨epH0, hepH0⟩ := hlift_ep 0
  obtain ⟨epH1, hepH1⟩ := hlift_ep 1
  obtain ⟨epH2, hepH2⟩ := hlift_ep 2
  obtain ⟨epH3, hepH3⟩ := hlift_ep 3
  obtain ⟨epH4, hepH4⟩ := hlift_ep 4
  let s0 : Fin s := ⟨0, by omega⟩
  let s1 : Fin s := ⟨1, by omega⟩
  let t0 : Fin t := ⟨0, by omega⟩
  let t1 : Fin t := ⟨1, by omega⟩
  let e1H : (completeBipartiteGraph (Fin s) (Fin t)).edgeSet := ⟨s(.inl s0, .inr t0), by simp⟩
  have he1H : T.mapEdgeSet e1H = e₁ := Subtype.ext (by
    change s(leftMap s0, rightMap t0) = e₁.1
    simp [leftMap, rightMap, twoPlusEquivMap, s0, t0, he₁_eq])
  have hlift_e2 :
      ∃ e2H : (completeBipartiteGraph (Fin s) (Fin t)).edgeSet, T.mapEdgeSet e2H = e₂ := by
    rcases he₂_eq with hdis | hshr
    · exact ⟨⟨s(.inl s1, .inr t1), by simp⟩, Subtype.ext (by
        change s(leftMap s1, rightMap t1) = e₂.1
        simp [leftMap, rightMap, twoPlusEquivMap, s1, t1, hdis])⟩
    · exact ⟨⟨s(.inl s1, .inr t0), by simp⟩, Subtype.ext (by
        change s(leftMap s1, rightMap t0) = e₂.1
        simp [leftMap, rightMap, twoPlusEquivMap, s1, t0, hshr, Sym2.eq_swap])⟩
  obtain ⟨e2H, he2H⟩ := hlift_e2
  have he12H : e1H ≠ e2H :=
    fun h ↦ he₁₂ (he1H.symm.trans ((congrArg T.mapEdgeSet h).trans he2H))
  have hne_ep {eH : (completeBipartiteGraph (Fin s) (Fin t)).edgeSet} {r : Fin 5}
      (heH : T.mapEdgeSet eH = ep r) (hne : ep r ≠ ep 0) : eH ≠ epH0 :=
    fun h ↦ hne (heH.symm.trans ((congrArg T.mapEdgeSet h).trans hepH0))
  refine not_isLocalRainbowColoring_of_copy T (fun w ↦ ?_) hf
  rcases w with i | j
  · by_cases hi0 : i.1 = 0
    · have hTi : T (.inl i) = v₁ := by simp [T, φ_fun, leftMap, twoPlusEquivMap, hi0]
      exact ⟨epH1, epH0, hne_ep hepH1 hep1_ne, by rw [hTi, hepH1, hepH0, hep1_col]⟩
    · by_cases hi1 : i.1 = 1
      · have hTi : T (.inl i) = u₁ := by simp [T, φ_fun, leftMap, twoPlusEquivMap, hi1]
        exact ⟨epH3, epH0, hne_ep hepH3 hep3_ne, by rw [hTi, hepH3, hepH0, hep3_col]⟩
      · have hTi : T (.inl i) ∈ V_R' := by
          change twoPlusEquivMap v₁ u₁ eqA₁ i ∈ V_R'
          simp only [twoPlusEquivMap, hi0, hi1, ↓reduceDIte]
          exact hA₁_VR (eqA₁ _).2
        exact ⟨e1H, e2H, he12H, by rw [he1H, he2H]; exact hVR'_col _ hTi⟩
  · by_cases hj0 : j.1 = 0
    · have hTj : T (.inr j) = v₂ := by simp [T, φ_fun, rightMap, twoPlusEquivMap, hj0]
      exact ⟨epH2, epH0, hne_ep hepH2 hep2_ne, by rw [hTj, hepH2, hepH0, hep2_col]⟩
    · by_cases hj1 : j.1 = 1
      · have hTj : T (.inr j) = u₂ := by simp [T, φ_fun, rightMap, twoPlusEquivMap, hj1]
        exact ⟨epH4, epH0, hne_ep hepH4 hep4_ne, by rw [hTj, hepH4, hepH0, hep4_col]⟩
      · have hTj : T (.inr j) ∈ V_R' := by
          change twoPlusEquivMap v₂ u₂ eqA₂ j ∈ V_R'
          simp only [twoPlusEquivMap, hj0, hj1, ↓reduceDIte]
          exact hA₂_VR (eqA₂ _).2
        exact ⟨e1H, e2H, he12H, by rw [he1H, he2H]; exact hVR'_col _ hTj⟩

/-- For all integers `7 ≤ s` and `7 ≤ t`, the local rainbow number of the complete bipartite graph
`K_{s, t}` satisfies `n ^ (2 / 3) = O(C(n, K_{s, t}))`. -/
theorem isBigO_rpow_localRainbowNumber_completeBipartiteGraph_of_ge {s t : ℕ}
    (hs : 7 ≤ s) (ht : 7 ≤ t) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ)) := by
  have : Nonempty (Fin s ⊕ Fin t) := ⟨.inl ⟨0, by omega⟩⟩
  refine isBigO_rpow_localRainbowNumber_of_scaled (m := 3) (N₀ := (max 24 ((s + t) + 10)) ^ 3)
    (α := (2 : ℝ) / 3) (c := (1 : ℝ) / 60) (by omega) (by norm_num) (by norm_num) ?_
  intro n hn k hk hk_le
  exact not_hasLocalRainbowColoring_completeBipartiteGraph_of_bounds hs ht hk
    (by exact_mod_cast hn) hk_le

/-- For all integers `7 ≤ s ≤ t`, the local rainbow number of the complete bipartite graph
`K_{s, t}` satisfies `n ^ (2 / 3) = O(C(n, K_{s, t}))`. -/
theorem isBigO_rpow_localRainbowNumber_completeBipartiteGraph {s t : ℕ}
    (hs : 7 ≤ s) (hst : s ≤ t) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ)) :=
  isBigO_rpow_localRainbowNumber_completeBipartiteGraph_of_ge hs (hs.trans hst)

private lemma not_hasLocalRainbowColoring_path4_sum_K55_sum_bot_of_bounds {h n k : ℕ}
    (hk : 1 ≤ k)
    (hn_large : ((max 24 ((h + 10) + 10) : ℕ) : ℝ) ^ 3 ≤ (n : ℝ))
    (hk_le : (k : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring (3 * n)
      ((pathGraph 4 ⊕g completeBipartiteGraph (Fin 5) (Fin 5)) ⊕g (⊥ : SimpleGraph (Fin h))) k := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨L, V_R', v₁, v₂, u₁, u₂, e₁, e₂, ep, B₁, B₂, hdisj_L_VR', hVR'_card,
      hv₁L, hv₂L, hu₁L, hu₂L, hv₁₂, hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂, hu₁₂,
      he₁₂, he₁_eq, he₂_eq, hVR'_col,
      ⟨hep1_ne, hep1_col⟩, ⟨hep2_ne, hep2_col⟩, ⟨hep3_ne, hep3_col⟩, ⟨hep4_ne, hep4_col⟩,
      hB₁_sub, hB₂_sub, hB_disj, hB₁_card, hB₂_card, hep_cross⟩ :=
    extract_bipartite_obstruction (M := h + 10) hk hn_large hk_le f
  obtain ⟨A₁, A₂, hB₁A₁, hB₂A₂, hA₁_VR, hA₂_VR, hA_disj, hA₁_card, hA₂_card⟩ :=
    exists_disjoint_supersets_card_eq hB₁_sub hB₂_sub hB_disj hB₁_card hB₂_card (by omega)
  have hrem_ge : h ≤ (V_R' \ (A₁ ∪ A₂)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hA₁_VR hA₂_VR),
      Finset.card_union_of_disjoint hA_disj, hA₁_card, hA₂_card]
    omega
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hrem_ge
  have hI_VR : I ⊆ V_R' := hI_sub.trans Finset.sdiff_subset
  have hdisj_I_A₁ : Disjoint I A₁ :=
    Finset.disjoint_left.mpr fun x hxI hxA₁ ↦
      (Finset.mem_sdiff.mp (hI_sub hxI)).2 (Finset.mem_union_left _ hxA₁)
  have hdisj_I_A₂ : Disjoint I A₂ :=
    Finset.disjoint_left.mpr fun x hxI hxA₂ ↦
      (Finset.mem_sdiff.mp (hI_sub hxI)).2 (Finset.mem_union_right _ hxA₂)
  let eqA₁ : Fin 5 ≃ A₁ := (Finset.equivFinOfCardEq hA₁_card).symm
  let eqA₂ : Fin 5 ≃ A₂ := (Finset.equivFinOfCardEq hA₂_card).symm
  let eqI : Fin h ≃ I := (Finset.equivFinOfCardEq hI_card).symm
  let pathMap : Fin 4 → Fin (3 * n) := ![v₁, v₂, u₁, u₂]
  let k55Map : Fin 5 ⊕ Fin 5 → Fin (3 * n) := Sum.elim (fun i ↦ (eqA₁ i).1) (fun j ↦ (eqA₂ j).1)
  let botMap : Fin h → Fin (3 * n) := fun i ↦ (eqI i).1
  let φ_fun : (Fin 4 ⊕ (Fin 5 ⊕ Fin 5)) ⊕ Fin h → Fin (3 * n) :=
    Sum.elim (Sum.elim pathMap k55Map) botMap
  have hpath_mem_L : ∀ i : Fin 4, pathMap i ∈ L := fun i ↦ by fin_cases i <;> assumption
  have hpath_inj : Function.Injective pathMap := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [pathMap] at hij
    all_goals first
      | rfl | exact (hv₁₂ hij).elim | exact (hv₁u₁ hij).elim | exact (hv₁u₂ hij).elim
      | exact (hv₁₂ hij.symm).elim | exact (hv₂u₁ hij).elim | exact (hv₂u₂ hij).elim
      | exact (hv₁u₁ hij.symm).elim | exact (hv₂u₁ hij.symm).elim | exact (hu₁₂ hij).elim
      | exact (hv₁u₂ hij.symm).elim | exact (hv₂u₂ hij.symm).elim | exact (hu₁₂ hij.symm).elim
  have hk55_mem_VR : ∀ z : Fin 5 ⊕ Fin 5, k55Map z ∈ V_R' := by
    rintro (i | j)
    · exact hA₁_VR (eqA₁ i).2
    · exact hA₂_VR (eqA₂ j).2
  have hk55_inj : Function.Injective k55Map := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (eqA₁.injective (Subtype.ext hij))
    · dsimp only [k55Map, Sum.elim_inl, Sum.elim_inr] at hij
      exact (Finset.disjoint_left.mp hA_disj (eqA₁ i).2 (hij ▸ (eqA₂ j).2)).elim
    · dsimp only [k55Map, Sum.elim_inl, Sum.elim_inr] at hij
      exact (Finset.disjoint_left.mp hA_disj (eqA₁ j).2 (hij.symm ▸ (eqA₂ i).2)).elim
    · exact congrArg Sum.inr (eqA₂.injective (Subtype.ext hij))
  have hbot_mem_VR : ∀ i : Fin h, botMap i ∈ V_R' := fun i ↦ hI_VR (eqI i).2
  have hbot_inj : Function.Injective botMap := fun i j hij ↦ eqI.injective (Subtype.ext hij)
  have hL_not_VR' : ∀ x ∈ L, ∀ y ∈ V_R', x ≠ y :=
    fun x hx y hy heq ↦ Finset.disjoint_left.mp hdisj_L_VR' hx (heq ▸ hy)
  have hφ_inj : Function.Injective φ_fun := by
    rintro ((i | z) | i) ((j | w) | j) hij
    · exact congrArg (Sum.inl ∘ Sum.inl) (hpath_inj hij)
    · exact (hL_not_VR' _ (hpath_mem_L i) _ (hk55_mem_VR w) hij).elim
    · exact (hL_not_VR' _ (hpath_mem_L i) _ (hbot_mem_VR j) hij).elim
    · exact (hL_not_VR' _ (hpath_mem_L j) _ (hk55_mem_VR z) hij.symm).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (hk55_inj hij)
    · exfalso
      rcases z with a | b <;> dsimp only [φ_fun, k55Map, botMap, Sum.elim_inl, Sum.elim_inr] at hij
      · exact Finset.disjoint_left.mp hdisj_I_A₁ (eqI j).2 (hij.symm ▸ (eqA₁ a).2)
      · exact Finset.disjoint_left.mp hdisj_I_A₂ (eqI j).2 (hij.symm ▸ (eqA₂ b).2)
    · exact (hL_not_VR' _ (hpath_mem_L j) _ (hbot_mem_VR i) hij.symm).elim
    · exfalso
      rcases w with a | b <;> dsimp only [φ_fun, k55Map, botMap, Sum.elim_inl, Sum.elim_inr] at hij
      · exact Finset.disjoint_left.mp hdisj_I_A₁ (eqI i).2 (hij ▸ (eqA₁ a).2)
      · exact Finset.disjoint_left.mp hdisj_I_A₂ (eqI i).2 (hij ▸ (eqA₂ b).2)
    · exact congrArg Sum.inr (hbot_inj hij)
  let H := (pathGraph 4 ⊕g completeBipartiteGraph (Fin 5) (Fin 5)) ⊕g (⊥ : SimpleGraph (Fin h))
  let T : H.Copy (⊤ : SimpleGraph (Fin (3 * n))) :=
    { toHom := { toFun := φ_fun, map_rel' := fun hadj ↦ hφ_inj.ne hadj.ne }
      injective' := hφ_inj }
  have hlift_ep : ∀ r : Fin 5, ∃ e : H.edgeSet, T.mapEdgeSet e = ep r := fun r ↦ by
    obtain ⟨a, haB₁, b, hbB₂, hr_eq⟩ := hep_cross r
    let i : Fin 5 := eqA₁.symm ⟨a, hB₁A₁ haB₁⟩
    let j : Fin 5 := eqA₂.symm ⟨b, hB₂A₂ hbB₂⟩
    refine ⟨⟨s(.inl (.inr (.inl i)), .inl (.inr (.inr j))), by simp [H]⟩, Subtype.ext ?_⟩
    change s((eqA₁ i).1, (eqA₂ j).1) = (ep r).1; simp [i, j, hr_eq]
  obtain ⟨epH0, hepH0⟩ := hlift_ep 0
  obtain ⟨epH1, hepH1⟩ := hlift_ep 1
  obtain ⟨epH2, hepH2⟩ := hlift_ep 2
  obtain ⟨epH3, hepH3⟩ := hlift_ep 3
  obtain ⟨epH4, hepH4⟩ := hlift_ep 4
  let e1H : H.edgeSet :=
    ⟨s(.inl (.inl (0 : Fin 4)), .inl (.inl (1 : Fin 4))), by simp [H, pathGraph_adj]⟩
  have he1H : T.mapEdgeSet e1H = e₁ :=
    Subtype.ext (by change s(pathMap 0, pathMap 1) = e₁.1; simp [pathMap, he₁_eq])
  have hlift_e2 : ∃ e2H : H.edgeSet, T.mapEdgeSet e2H = e₂ := by
    rcases he₂_eq with hdis | hshr
    · refine ⟨⟨s(.inl (.inl (2 : Fin 4)), .inl (.inl (3 : Fin 4))), by simp [H, pathGraph_adj]⟩,
        Subtype.ext (by change s(pathMap 2, pathMap 3) = e₂.1; simp [pathMap, hdis])⟩
    · refine ⟨⟨s(.inl (.inl (1 : Fin 4)), .inl (.inl (2 : Fin 4))), by simp [H, pathGraph_adj]⟩,
        Subtype.ext (by change s(pathMap 1, pathMap 2) = e₂.1; simp [pathMap, hshr])⟩
  obtain ⟨e2H, he2H⟩ := hlift_e2
  have he12H : e1H ≠ e2H :=
    fun h ↦ he₁₂ (he1H.symm.trans ((congrArg T.mapEdgeSet h).trans he2H))
  have hne_of_map {eH : H.edgeSet} {r : Fin 5} (heH : T.mapEdgeSet eH = ep r)
      (hne : ep r ≠ ep 0) : eH ≠ epH0 :=
    fun h ↦ hne (heH.symm.trans ((congrArg T.mapEdgeSet h).trans hepH0))
  refine not_isLocalRainbowColoring_of_copy T (fun w ↦ ?_) hf
  rcases w with (i | z) | i
  · fin_cases i
    · exact ⟨epH1, epH0, hne_of_map hepH1 hep1_ne,
        by change f v₁ (T.mapEdgeSet epH1) = f v₁ (T.mapEdgeSet epH0); rw [hepH1, hepH0, hep1_col]⟩
    · exact ⟨epH2, epH0, hne_of_map hepH2 hep2_ne,
        by change f v₂ (T.mapEdgeSet epH2) = f v₂ (T.mapEdgeSet epH0); rw [hepH2, hepH0, hep2_col]⟩
    · exact ⟨epH3, epH0, hne_of_map hepH3 hep3_ne,
        by change f u₁ (T.mapEdgeSet epH3) = f u₁ (T.mapEdgeSet epH0); rw [hepH3, hepH0, hep3_col]⟩
    · exact ⟨epH4, epH0, hne_of_map hepH4 hep4_ne,
        by change f u₂ (T.mapEdgeSet epH4) = f u₂ (T.mapEdgeSet epH0); rw [hepH4, hepH0, hep4_col]⟩
  · exact ⟨e1H, e2H, he12H, by rw [he1H, he2H]; exact hVR'_col _ (hk55_mem_VR z)⟩
  · exact ⟨e1H, e2H, he12H, by rw [he1H, he2H]; exact hVR'_col _ (hbot_mem_VR i)⟩

/-- For every `h : ℕ`, the local rainbow number of the disjoint union
`(pathGraph 4 ⊕g completeBipartiteGraph (Fin 5) (Fin 5)) ⊕g (⊥ : SimpleGraph (Fin h))`
($P_3 \sqcup K_{5, 5} \sqcup \overline{K_h}$) satisfies
`n ^ (2 / 3) = O(C(n, (P_3 ⊔ K_{5, 5}) ⊔ \overline{K_h}))`. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_four_sum_completeBipartiteGraph_five (h : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (localRainbowNumber n
          ((pathGraph 4 ⊕g completeBipartiteGraph (Fin 5) (Fin 5)) ⊕g
            (⊥ : SimpleGraph (Fin h))) : ℝ)) := by
  have : Nonempty ((Fin 4 ⊕ (Fin 5 ⊕ Fin 5)) ⊕ Fin h) := ⟨.inl (.inl 0)⟩
  refine isBigO_rpow_localRainbowNumber_of_scaled (m := 3) (N₀ := (max 24 ((h + 10) + 10)) ^ 3)
    (α := (2 : ℝ) / 3) (c := (1 : ℝ) / 60) (by omega) (by norm_num) (by norm_num) ?_
  intro n hn k hk hk_le
  exact not_hasLocalRainbowColoring_path4_sum_K55_sum_bot_of_bounds hk
    (by exact_mod_cast hn) hk_le

end CompleteBipartiteAndSparseUnion

end Papers.arxiv_2207_07532
