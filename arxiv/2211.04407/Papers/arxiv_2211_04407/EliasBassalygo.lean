module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.Density

/-!
# Euclidean Plotkin Bound, Elias–Bassalygo Upper Bound, and Large-List Converse

This module formalizes the Euclidean list-decoding Plotkin bound, translational volume-averaging
rate upper bounds, the Elias–Bassalygo upper bound `\eqref{eqn:compare-eb-unbdd}` on
$C_{L-1}(N)$ and $\overline{C}_{L-1}(N)$, the multiplicative asymptotic equivalence
`isEquivalent_spaceFractionDensity` completing Theorem ,
and the high-rate exponential list-size lower bound of Theorem
 item (2) for Yihan Zhang and Shashank Vatedka,
*Multiple Packing: Lower Bounds via Infinite Constellations* (`arXiv:2211.04407`,
`multipack-ppp-journal-mod2.tex`).

## Main declarations

- `Papers.arxiv_2211_04407.encard_inter_closedBall_le_of_isMultiplePacking`
- `Papers.arxiv_2211_04407.cubePackingRate_le_of_forall_encard_closedBall_le`
- `Papers.arxiv_2211_04407.ballPackingRate_le_of_forall_encard_closedBall_le`
- `Papers.arxiv_2211_04407.limsup_ballPackingRate_le_eliasBassalygo`
- `Papers.arxiv_2211_04407.listDecodingCapacity_le_eliasBassalygo`
- `Papers.arxiv_2211_04407.avgRadListDecodingCapacity_le_eliasBassalygo`
- `Papers.arxiv_2211_04407.isEquivalent_spaceFractionDensity`
- `Papers.arxiv_2211_04407.exists_exp_le_listSize_of_cubePackingRate_ge`

## Source correspondence

- `\eqref{eqn:compare-eb-unbdd}`: `encard_inter_closedBall_le_of_isMultiplePacking`,
  `cubePackingRate_le_of_forall_encard_closedBall_le`,
  `ballPackingRate_le_of_forall_encard_closedBall_le`,
  `listDecodingCapacity_le_eliasBassalygo`, `avgRadListDecodingCapacity_le_eliasBassalygo`
- : `isEquivalent_spaceFractionDensity`
-  item (2):
  `exists_exp_le_listSize_of_cubePackingRate_ge`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### 1. Multicolor Pair Ramsey Helper -/

section Ramsey

/-- Two-color asymmetric Ramsey theorem for pairs on `Fin`: for every $m_1, m_2 \in \mathbb{N}$
there exists $R \in \mathbb{N}$ such that every 2-coloring of ordered pairs $(a < b)$ of
`Fin R` contains either a 0-monochromatic strictly increasing `Fin m₁`-tuple or a 1-monochromatic
strictly increasing `Fin m₂`-tuple. -/
private lemma exists_twoColor_ramsey_fin (m₁ m₂ : ℕ) :
    ∃ R : ℕ, ∀ c : Fin R → Fin R → Bool,
      (∃ f : Fin m₁ → Fin R, StrictMono f ∧ ∀ a b : Fin m₁, a < b → c (f a) (f b) = false) ∨
      (∃ f : Fin m₂ → Fin R, StrictMono f ∧ ∀ a b : Fin m₂, a < b → c (f a) (f b) = true) := by
  suffices h : ∀ s m₁ m₂ : ℕ, m₁ + m₂ = s →
      ∃ R : ℕ, ∀ c : Fin R → Fin R → Bool,
        (∃ f : Fin m₁ → Fin R, StrictMono f ∧
          ∀ a b : Fin m₁, a < b → c (f a) (f b) = false) ∨
        (∃ f : Fin m₂ → Fin R, StrictMono f ∧
          ∀ a b : Fin m₂, a < b → c (f a) (f b) = true) from
    h (m₁ + m₂) m₁ m₂ rfl
  intro s
  induction s with
  | zero =>
    intro m₁ m₂ hs
    obtain ⟨rfl, rfl⟩ : m₁ = 0 ∧ m₂ = 0 := by omega
    exact ⟨0, fun _ ↦ Or.inl ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩⟩
  | succ s ih =>
    intro m₁ m₂ hs
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · exact ⟨0, fun _ ↦ Or.inl ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩⟩
    rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
    · exact ⟨0, fun _ ↦ Or.inr ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩⟩
    obtain ⟨R₁, hR₁⟩ := ih (m₁ - 1) m₂ (by omega)
    obtain ⟨R₂, hR₂⟩ := ih m₁ (m₂ - 1) (by omega)
    refine ⟨R₁ + R₂ + 1, fun c ↦ ?_⟩
    let v₀ : Fin (R₁ + R₂ + 1) := 0
    let S₀ : Finset (Fin (R₁ + R₂ + 1)) :=
      Finset.univ.filter fun x : Fin (R₁ + R₂ + 1) ↦ v₀ < x ∧ c v₀ x = false
    let S₁ : Finset (Fin (R₁ + R₂ + 1)) :=
      Finset.univ.filter fun x : Fin (R₁ + R₂ + 1) ↦ v₀ < x ∧ c v₀ x = true
    have hsplit : Finset.univ.erase v₀ ⊆ S₀ ∪ S₁ := by
      intro x hx
      have hne : x ≠ v₀ := (Finset.mem_erase.mp hx).1
      have hpos : v₀ < x := Fin.pos_of_ne_zero hne
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      cases c v₀ x
      · exact Or.inl ⟨Finset.mem_univ _, hpos, rfl⟩
      · exact Or.inr ⟨Finset.mem_univ _, hpos, rfl⟩
    have hcard_ge : R₁ + R₂ ≤ S₀.card + S₁.card := by
      have he : (Finset.univ.erase v₀).card = R₁ + R₂ := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
        omega
      calc R₁ + R₂ = (Finset.univ.erase v₀).card := he.symm
        _ ≤ (S₀ ∪ S₁).card := Finset.card_le_card hsplit
        _ ≤ S₀.card + S₁.card := Finset.card_union_le S₀ S₁
    have hcases : R₁ ≤ S₀.card ∨ R₂ ≤ S₁.card := by omega
    rcases hcases with h0 | h1
    · let emb : Fin S₀.card ≃o S₀ :=
        S₀.orderIsoOfFin rfl
      let take : Fin R₁ → Fin (R₁ + R₂ + 1) := fun i ↦ (emb (Fin.castLE h0 i)).1
      have htake_mono : StrictMono take := fun i j hij ↦
        emb.strictMono (show Fin.castLE h0 i < Fin.castLE h0 j from hij)
      have htake_mem : ∀ i : Fin R₁, take i ∈ S₀ := fun i ↦ (emb (Fin.castLE h0 i)).2
      let c' : Fin R₁ → Fin R₁ → Bool := fun i j ↦ c (take i) (take j)
      rcases hR₁ c' with ⟨g, hg_mono, hg_col⟩ | ⟨g, hg_mono, hg_col⟩
      · have hsm₁ : m₁ - 1 + 1 = m₁ := Nat.sub_add_cancel hm₁
        let f : Fin m₁ → Fin (R₁ + R₂ + 1) := fun a ↦
          if ha : a.1 = 0 then v₀ else take (g ⟨a.1 - 1, by omega⟩)
        refine Or.inl ⟨f, ?_, ?_⟩
        · intro a b hab
          by_cases ha0 : a.1 = 0
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            exact (Finset.mem_filter.mp (htake_mem _)).2.1
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            refine htake_mono (hg_mono ?_)
            exact Fin.mk_lt_mk.mpr (by omega)
        · intro a b hab
          by_cases ha0 : a.1 = 0
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            exact (Finset.mem_filter.mp (htake_mem _)).2.2
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            exact hg_col _ _ (Fin.mk_lt_mk.mpr (by omega))
      · refine Or.inr ⟨take ∘ g, htake_mono.comp hg_mono, fun a b hab ↦ ?_⟩
        exact hg_col a b hab
    · let emb : Fin S₁.card ≃o S₁ := S₁.orderIsoOfFin rfl
      let take : Fin R₂ → Fin (R₁ + R₂ + 1) := fun i ↦ (emb (Fin.castLE h1 i)).1
      have htake_mono : StrictMono take := fun i j hij ↦
        emb.strictMono (show Fin.castLE h1 i < Fin.castLE h1 j from hij)
      have htake_mem : ∀ i : Fin R₂, take i ∈ S₁ := fun i ↦ (emb (Fin.castLE h1 i)).2
      let c' : Fin R₂ → Fin R₂ → Bool := fun i j ↦ c (take i) (take j)
      rcases hR₂ c' with ⟨g, hg_mono, hg_col⟩ | ⟨g, hg_mono, hg_col⟩
      · refine Or.inl ⟨take ∘ g, htake_mono.comp hg_mono, fun a b hab ↦ ?_⟩
        exact hg_col a b hab
      · let f : Fin m₂ → Fin (R₁ + R₂ + 1) := fun a ↦
          if ha : a.1 = 0 then v₀ else take (g ⟨a.1 - 1, by omega⟩)
        refine Or.inr ⟨f, ?_, ?_⟩
        · intro a b hab
          by_cases ha0 : a.1 = 0
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            exact (Finset.mem_filter.mp (htake_mem _)).2.1
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            refine htake_mono (hg_mono ?_)
            exact Fin.mk_lt_mk.mpr (by omega)
        · intro a b hab
          by_cases ha0 : a.1 = 0
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            exact (Finset.mem_filter.mp (htake_mem _)).2.2
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [f, ha0, ↓reduceDIte, hb0]
            exact hg_col _ _ (Fin.mk_lt_mk.mpr (by omega))

/-- Multicolor Ramsey theorem for ordered pairs on `Fin`: for every $k \ge 1$ and
$m \in \mathbb{N}$ there exists $R \in \mathbb{N}$ such that every coloring
$c : \mathrm{Fin}\,R \to \mathrm{Fin}\,R \to \mathrm{Fin}\,k$ admits a strictly increasing
map $f : \mathrm{Fin}\,m \to \mathrm{Fin}\,R$ and a color $\mathrm{col} : \mathrm{Fin}\,k$
with $c(f(a), f(b)) = \mathrm{col}$ for all $a < b$. -/
private lemma exists_multicolor_ramsey_fin {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∃ R : ℕ, ∀ c : Fin R → Fin R → Fin k,
      ∃ (col : Fin k) (f : Fin m → Fin R),
        StrictMono f ∧ ∀ a b : Fin m, a < b → c (f a) (f b) = col := by
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    refine ⟨m, fun c ↦ ⟨0, id, strictMono_id, fun a b _ ↦ ?_⟩⟩
    exact Subsingleton.elim _ _
  | succ k hk ih =>
    obtain ⟨R₀, hR₀⟩ := ih m
    obtain ⟨R, hR⟩ := exists_twoColor_ramsey_fin m R₀
    refine ⟨R, fun c ↦ ?_⟩
    let c₂ : Fin R → Fin R → Bool := fun i j ↦ decide ((c i j).1 < k)
    rcases hR c₂ with ⟨f, hf_mono, hf_col⟩ | ⟨g, hg_mono, hg_col⟩
    · refine ⟨Fin.last k, f, hf_mono, fun a b hab ↦ ?_⟩
      have hdec := hf_col a b hab
      simp only [c₂, decide_eq_false_iff_not, not_lt] at hdec
      exact Fin.ext (le_antisymm (Nat.le_of_lt_succ (c (f a) (f b)).2) hdec)
    · let c' : Fin R₀ → Fin R₀ → Fin k := fun i j ↦
        if hij : i < j then
          have hlt : (c (g i) (g j)).1 < k := by
            simpa [c₂] using hg_col i j hij
          ⟨(c (g i) (g j)).1, hlt⟩
        else ⟨0, hk⟩
      obtain ⟨col, h, hh_mono, hh_col⟩ := hR₀ c'
      refine ⟨col.castSucc, g ∘ h, hg_mono.comp hh_mono, fun a b hab ↦ ?_⟩
      have h1 : h a < h b := hh_mono hab
      have h2 := hh_col a b hab
      simp only [c', h1, ↓reduceDIte] at h2
      have hval : (c (g (h a)) (g (h b))).1 = col.1 := congrArg (Fin.val (n := k)) h2
      exact Fin.ext hval

end Ramsey

/-! ### 2. Euclidean List-Decoding Plotkin Bound -/

section Plotkin

/-- Exact algebraic expansion of $L^2 \|w_i - \bar{w}\|^2$ in terms of individual squared norms
and off-diagonal inner products ($L \ge 1$). -/
private lemma sq_mul_norm_sub_listCentroid_eq {n L : ℕ} (hL : 0 < L)
    (w : Fin L → EuclideanSpace ℝ (Fin n)) (i : Fin L) :
    (L : ℝ) ^ 2 * ‖w i - listCentroid w‖ ^ 2 =
      ((L : ℝ) - 1) ^ 2 * ‖w i‖ ^ 2 -
        2 * ((L : ℝ) - 1) * (∑ j ∈ Finset.univ.erase i, inner ℝ (w i) (w j)) +
        ∑ j ∈ Finset.univ.erase i, ‖w j‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ (Finset.univ.erase i).erase j, inner ℝ (w j) (w k) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let s : Finset (Fin L) := Finset.univ.erase i
  let S : EuclideanSpace ℝ (Fin n) := ∑ j ∈ s, w j
  have hdiff : (L : ℝ) • (w i - listCentroid w) = ((L : ℝ) - 1) • w i - S := by
    rw [smul_sub, listCentroid_def, smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul,
      ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
    change (L : ℝ) • w i - (w i + S) = ((L : ℝ) - 1) • w i - S
    rw [sub_smul, one_smul]
    abel
  have hnorm : (L : ℝ) ^ 2 * ‖w i - listCentroid w‖ ^ 2 = ‖((L : ℝ) - 1) • w i - S‖ ^ 2 := by
    calc (L : ℝ) ^ 2 * ‖w i - listCentroid w‖ ^ 2
      _ = ‖(L : ℝ) • (w i - listCentroid w)‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos, mul_pow]
      _ = ‖((L : ℝ) - 1) • w i - S‖ ^ 2 := by rw [hdiff]
  rw [hnorm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_left]
  have hS_inner : inner ℝ (w i) S = ∑ j ∈ s, inner ℝ (w i) (w j) :=
    inner_sum s w (w i)
  have hS_sq : ‖S‖ ^ 2 = (∑ j ∈ s, ‖w j‖ ^ 2) +
      ∑ j ∈ s, ∑ k ∈ s.erase j, inner ℝ (w j) (w k) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (∑ j ∈ s, w j) (∑ k ∈ s, w k) = _
    rw [sum_inner]
    have hterm : ∀ j ∈ s, inner ℝ (w j) (∑ k ∈ s, w k) =
        ‖w j‖ ^ 2 + ∑ k ∈ s.erase j, inner ℝ (w j) (w k) := fun j hj ↦ by
      rw [inner_sum, ← Finset.add_sum_erase s (fun k ↦ inner ℝ (w j) (w k)) hj,
        real_inner_self_eq_norm_sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [hS_inner, hS_sq]
  ring

/-- **Euclidean List-Decoding Plotkin Bound (`\eqref{eqn:compare-eb-unbdd}`):**
For every list size $L \ge 2$ and $\varepsilon \in (0, 1)$, there exists a constant
$M_0 \in \mathbb{N}$ depending **only** on $L$ and $\varepsilon$ (independent of dimension
$n \ge 1$ and noise $N > 0$) such that for any $(N, L - 1)$-multiple packing
$\mathcal{C} \subseteq \mathbb{R}^n$ and any center $z \in \mathbb{R}^n$,
$$\left|\mathcal{C} \cap \overline{B}\!\left(z, \sqrt{\frac{L}{L - 1}(1 - \varepsilon) n N}
  \right)\right| \le M_0.$$ -/
theorem encard_inter_closedBall_le_of_isMultiplePacking {L : ℕ} (hL : 2 ≤ L) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ M₀ : ℕ, ∀ (n : ℕ), 0 < n → ∀ {N : ℝ}, 0 < N →
      ∀ {C : Set (EuclideanSpace ℝ (Fin n))}, IsMultiplePacking n N L C →
      ∀ (z : EuclideanSpace ℝ (Fin n)),
      (C ∩ closedBall z (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * n * N))).encard ≤ M₀ := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let c₀ : ℝ := (L : ℝ) / ((L : ℝ) - 1) * (1 - ε)
  have hc₀_pos : 0 < c₀ := by positivity
  let K : ℕ := Nat.ceil (12 * (L : ℝ) / (((L : ℝ) - 1) * ε)) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let m : ℕ := max L (Nat.ceil (3 * (L : ℝ) / (((L : ℝ) - 1) * ε)) + 2)
  have hm_ge_L : L ≤ m := le_max_left _ _
  have hm_ge_2 : 2 ≤ m := hL.trans hm_ge_L
  obtain ⟨R, hR⟩ := exists_multicolor_ramsey_fin hK_pos m
  refine ⟨R - 1, fun n hn N hN C hC z ↦ ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hge_R : (R : ℕ∞) ≤
      (C ∩ closedBall z (Real.sqrt (c₀ * n * N))).encard := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have h1 : ((R - 1 : ℕ) : ℕ∞) + 1 ≤ (C ∩ closedBall z (Real.sqrt (c₀ * n * N))).encard :=
        Order.add_one_le_of_lt hgt
      have h2 : ((R - 1 : ℕ) : ℕ∞) + 1 = (R : ℕ∞) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hR0)
      exact h2 ▸ h1
  obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_encard_eq hge_R
  have hS_fin : S.Finite := finite_of_encard_eq_coe hS_card
  let Sf : Finset (EuclideanSpace ℝ (Fin n)) := hS_fin.toFinset
  have hSf_card : Sf.card = R := by
    have h1 : (Sf.card : ℕ∞) = (R : ℕ∞) := by
      rw [← encard_coe_eq_coe_finsetCard, Finite.coe_toFinset, hS_card]
    exact Nat.cast_injective h1
  let e : Fin R ≃ Sf := (Fintype.equivFinOfCardEq (by simp [hSf_card])).symm
  let y : Fin R → EuclideanSpace ℝ (Fin n) := fun i ↦ (e i : EuclideanSpace ℝ (Fin n)) - z
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    have heq : (e i : EuclideanSpace ℝ (Fin n)) = (e j : EuclideanSpace ℝ (Fin n)) :=
      sub_left_injective hij
    exact e.injective (Subtype.ext heq)
  have hy_mem : ∀ i : Fin R, (e i : EuclideanSpace ℝ (Fin n)) ∈ C := fun i ↦
    (hS_sub (hS_fin.mem_toFinset.mp (e i).2)).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let r₀Sq : ℝ := c₀ * n * N
  have hr₀Sq_pos : 0 < r₀Sq := by positivity
  have hy_norm_sq : ∀ i : Fin R, ‖y i‖ ^ 2 ≤ r₀Sq := fun i ↦ by
    have hball := (hS_sub (hS_fin.mem_toFinset.mp (e i).2)).2
    rw [mem_closedBall, dist_eq_norm] at hball
    have h1 : ‖y i‖ ^ 2 ≤ Real.sqrt r₀Sq ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y i)]) hball
    rwa [Real.sq_sqrt hr₀Sq_pos.le] at h1
  have hy_inner_bound : ∀ i j : Fin R, -r₀Sq ≤ inner ℝ (y i) (y j) ∧ inner ℝ (y i) (y j) ≤ r₀Sq :=
    fun i j ↦ by
      have hcs : |inner ℝ (y i) (y j)| ≤ ‖y i‖ * ‖y j‖ := abs_real_inner_le_norm _ _
      have hni : ‖y i‖ ≤ Real.sqrt r₀Sq := Real.le_sqrt_of_sq_le (hy_norm_sq i)
      have hnj : ‖y j‖ ≤ Real.sqrt r₀Sq := Real.le_sqrt_of_sq_le (hy_norm_sq j)
      have hmul : ‖y i‖ * ‖y j‖ ≤ r₀Sq := by
        calc ‖y i‖ * ‖y j‖
          _ ≤ Real.sqrt r₀Sq * Real.sqrt r₀Sq :=
              mul_le_mul hni hnj (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = r₀Sq := Real.mul_self_sqrt hr₀Sq_pos.le
      exact abs_le.mp (hcs.trans hmul)
  let η : ℝ := 2 * r₀Sq / K
  have hη_pos : 0 < η := by positivity
  let bucket : ℝ → Fin K := fun t ↦
    ⟨min (K - 1) (Nat.floor ((t + r₀Sq) / η)),
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos zero_lt_one)⟩
  have hbucket_bounds : ∀ {t : ℝ}, -r₀Sq ≤ t → t ≤ r₀Sq →
      let b : ℝ := -r₀Sq + ((bucket t).1 : ℝ) * η
      b ≤ t ∧ t ≤ b + η := fun {t} ht_lo ht_hi ↦ by
    dsimp only
    have hK_eq : (K : ℝ) * η = 2 * r₀Sq := by
      dsimp only [η]
      field_simp [(Nat.cast_pos.mpr hK_pos).ne']
    have hratio_nn : 0 ≤ (t + r₀Sq) / η := div_nonneg (by linarith) hη_pos.le
    have hratio_le : (t + r₀Sq) / η ≤ K := by
      rw [div_le_iff₀ hη_pos, hK_eq]
      linarith
    set q : ℕ := Nat.floor ((t + r₀Sq) / η)
    by_cases hq : q ≤ K - 1
    · have hmin : (bucket t).1 = q := min_eq_right hq
      rw [hmin]
      have hfl_lo : (q : ℝ) ≤ (t + r₀Sq) / η := Nat.floor_le hratio_nn
      have hfl_hi : (t + r₀Sq) / η < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hη_pos] at hfl_lo
      rw [div_lt_iff₀ hη_pos] at hfl_hi
      exact ⟨by linarith, by linarith⟩
    · have hge : K - 1 ≤ q := by omega
      have hmin : (bucket t).1 = K - 1 := min_eq_left hge
      rw [hmin]
      have hq_ge : (K : ℝ) ≤ q := by
        exact_mod_cast (by omega : K ≤ q)
      have hfl_lo : (q : ℝ) ≤ (t + r₀Sq) / η := Nat.floor_le hratio_nn
      have hK1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK_pos, Nat.cast_one]
      rw [hK1_cast]
      have hK_le_ratio : (K : ℝ) ≤ (t + r₀Sq) / η := hq_ge.trans hfl_lo
      rw [le_div_iff₀ hη_pos] at hK_le_ratio
      exact ⟨by linarith, by linarith⟩
  let col : Fin R → Fin R → Fin K := fun i j ↦
    if i < j then bucket (inner ℝ (y i) (y j)) else bucket (inner ℝ (y j) (y i))
  obtain ⟨c₀k, f, hf_mono, hf_col⟩ := hR col
  let b : ℝ := -r₀Sq + (c₀k.1 : ℝ) * η
  have hf_inner : ∀ a₁ a₂ : Fin m, a₁ ≠ a₂ →
      b ≤ inner ℝ (y (f a₁)) (y (f a₂)) ∧ inner ℝ (y (f a₁)) (y (f a₂)) ≤ b + η := by
    intro a₁ a₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hfl := hf_mono hlt
      have hc := hf_col a₁ a₂ hlt
      dsimp only [col] at hc
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hfl).elim] at hc
      have hb := hbucket_bounds (hy_inner_bound (f a₁) (f a₂)).1
        (hy_inner_bound (f a₁) (f a₂)).2
      change -r₀Sq + ((bucket (inner ℝ (y (f a₁)) (y (f a₂)))).1 : ℝ) * η ≤
          inner ℝ (y (f a₁)) (y (f a₂)) ∧ _ at hb
      rwa [hc] at hb
    · have hfl := hf_mono hlt
      have hc := hf_col a₂ a₁ hlt
      dsimp only [col] at hc
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hfl).elim] at hc
      have hb := hbucket_bounds (hy_inner_bound (f a₂) (f a₁)).1
        (hy_inner_bound (f a₂) (f a₁)).2
      change -r₀Sq + ((bucket (inner ℝ (y (f a₂)) (y (f a₁)))).1 : ℝ) * η ≤
          inner ℝ (y (f a₂)) (y (f a₁)) ∧ _ at hb
      rw [hc] at hb
      rwa [real_inner_comm]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge_2
    linarith
  have hsum_sq : (0 : ℝ) ≤ (m : ℝ) * r₀Sq + (m : ℝ) * ((m : ℝ) - 1) * (b + η) := by
    have h0 : (0 : ℝ) ≤ ‖∑ a : Fin m, y (f a)‖ ^ 2 := sq_nonneg _
    have hexp : ‖∑ a : Fin m, y (f a)‖ ^ 2 =
        (∑ a : Fin m, ‖y (f a)‖ ^ 2) +
          ∑ a : Fin m, ∑ a' ∈ Finset.univ.erase a, inner ℝ (y (f a)) (y (f a')) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hrow : ∀ a : Fin m, inner ℝ (y (f a)) (∑ a' : Fin m, y (f a')) =
          ‖y (f a)‖ ^ 2 + ∑ a' ∈ Finset.univ.erase a, inner ℝ (y (f a)) (y (f a')) := fun a ↦ by
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ (fun a' ↦ inner ℝ (y (f a)) (y (f a')))
          (Finset.mem_univ a), real_inner_self_eq_norm_sq]
      simp_rw [hrow, Finset.sum_add_distrib]
    have h1 : (∑ a : Fin m, ‖y (f a)‖ ^ 2) ≤ (m : ℝ) * r₀Sq := by
      calc ∑ a : Fin m, ‖y (f a)‖ ^ 2
        _ ≤ ∑ _ : Fin m, r₀Sq := Finset.sum_le_sum fun a _ ↦ hy_norm_sq (f a)
        _ = (m : ℝ) * r₀Sq := by simp
    have h2 : (∑ a : Fin m, ∑ a' ∈ Finset.univ.erase a, inner ℝ (y (f a)) (y (f a'))) ≤
        (m : ℝ) * ((m : ℝ) - 1) * (b + η) := by
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      calc ∑ a : Fin m, ∑ a' ∈ Finset.univ.erase a, inner ℝ (y (f a)) (y (f a'))
        _ ≤ ∑ a : Fin m, ∑ _ ∈ Finset.univ.erase a, (b + η) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' ha' ↦ ?_
            exact (hf_inner a a' (Finset.ne_of_mem_erase ha').symm).2
        _ = (m : ℝ) * ((m : ℝ) - 1) * (b + η) := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1_cast]
            ring
    rw [hexp] at h0
    linarith
  have hneg_b : -b ≤ r₀Sq / ((m : ℝ) - 1) + η := by
    have hdiv : 0 ≤ (m : ℝ) * (r₀Sq + ((m : ℝ) - 1) * (b + η)) := by linarith
    have hpos_fac : 0 ≤ r₀Sq + ((m : ℝ) - 1) * (b + η) := nonneg_of_mul_nonneg_right hdiv hm_pos
    have h1 : -((m : ℝ) - 1) * b ≤ r₀Sq + ((m : ℝ) - 1) * η := by linarith
    have h2 : -b ≤ (r₀Sq + ((m : ℝ) - 1) * η) / ((m : ℝ) - 1) := by
      rw [le_div_iff₀ hm1_pos]
      linarith
    calc -b ≤ (r₀Sq + ((m : ℝ) - 1) * η) / ((m : ℝ) - 1) := h2
      _ = r₀Sq / ((m : ℝ) - 1) + η := by field_simp [hm1_pos.ne']
  let w : Fin L → EuclideanSpace ℝ (Fin n) := fun i ↦ y (f (Fin.castLE hm_ge_L i))
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    have := Fin.castLE_injective hm_ge_L (hf_mono.injective (hy_inj hij))
    exact Fin.ext (Fin.val_eq_of_eq this)
  have hw_rad : ∀ i : Fin L, ‖w i - listCentroid w‖ ^ 2 ≤ n * N := fun i ↦ by
    have hexp := sq_mul_norm_sub_listCentroid_eq (by omega : 0 < L) w i
    have hnorm_sum : ∑ j ∈ Finset.univ.erase i, ‖w j‖ ^ 2 ≤ ((L : ℝ) - 1) * r₀Sq := by
      have hL1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      calc ∑ j ∈ Finset.univ.erase i, ‖w j‖ ^ 2
        _ ≤ ∑ _ ∈ Finset.univ.erase i, r₀Sq :=
            Finset.sum_le_sum fun j _ ↦ hy_norm_sq _
        _ = ((L : ℝ) - 1) * r₀Sq := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ _), hL1_cast]
    have hinner1 : ((L : ℝ) - 1) * b ≤ ∑ j ∈ Finset.univ.erase i, inner ℝ (w i) (w j) := by
      have hL1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      calc ((L : ℝ) - 1) * b
        _ = ∑ _ ∈ Finset.univ.erase i, b := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ _), hL1_cast]
        _ ≤ ∑ j ∈ Finset.univ.erase i, inner ℝ (w i) (w j) := by
            refine Finset.sum_le_sum fun j hj ↦ (hf_inner _ _ ?_).1
            intro heq
            exact (Finset.ne_of_mem_erase hj).symm (Fin.castLE_injective hm_ge_L heq)
    have hinner2 : ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, inner ℝ (w j) (w k) ≤
        ((L : ℝ) - 1) * ((L : ℝ) - 2) * (b + η) := by
      have hL1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have hL2_cast : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by
        rw [Nat.cast_sub hL, Nat.cast_ofNat]
      calc ∑ j ∈ Finset.univ.erase i,
            ∑ k ∈ (Finset.univ.erase i).erase j, inner ℝ (w j) (w k)
        _ ≤ ∑ j ∈ Finset.univ.erase i,
            ∑ _ ∈ (Finset.univ.erase i).erase j, (b + η) := by
            refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
            refine (hf_inner _ _ ?_).2
            intro heq
            exact (Finset.ne_of_mem_erase hk).symm (Fin.castLE_injective hm_ge_L heq)
        _ = ((L : ℝ) - 1) * ((L : ℝ) - 2) * (b + η) := by
            have hcard_in : ∀ j ∈ Finset.univ.erase i,
                ((Finset.univ.erase i).erase j).card = L - 2 := fun j hj ↦ by
              rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]
              omega
            have hs_in : ∑ j ∈ Finset.univ.erase i,
                ∑ _ ∈ (Finset.univ.erase i).erase j, (b + η) =
                ∑ j ∈ Finset.univ.erase i, ((L : ℝ) - 2) * (b + η) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul, hcard_in j hj, hL2_cast]
            rw [hs_in, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hL1_cast]
            ring
    have hwi_sq : ‖w i‖ ^ 2 ≤ r₀Sq := hy_norm_sq _
    have hL2_le : (L : ℝ) ^ 2 * ‖w i - listCentroid w‖ ^ 2 ≤
        (L : ℝ) * ((L : ℝ) - 1) * (r₀Sq + (-b) + η) := by
      have hsub1 : -2 * ((L : ℝ) - 1) * (∑ j ∈ Finset.univ.erase i, inner ℝ (w i) (w j)) ≤
          -2 * ((L : ℝ) - 1) * (((L : ℝ) - 1) * b) :=
        mul_le_mul_of_nonpos_left hinner1 (by linarith)
      have hsq1 : ((L : ℝ) - 1) ^ 2 * ‖w i‖ ^ 2 ≤ ((L : ℝ) - 1) ^ 2 * r₀Sq :=
        mul_le_mul_of_nonneg_left hwi_sq (sq_nonneg _)
      have hcomb : (L : ℝ) ^ 2 * ‖w i - listCentroid w‖ ^ 2 ≤
          ((L : ℝ) - 1) ^ 2 * r₀Sq - 2 * ((L : ℝ) - 1) ^ 2 * b + ((L : ℝ) - 1) * r₀Sq +
            ((L : ℝ) - 1) * ((L : ℝ) - 2) * (b + η) := by
        linarith
      have hid : ((L : ℝ) - 1) ^ 2 * r₀Sq - 2 * ((L : ℝ) - 1) ^ 2 * b + ((L : ℝ) - 1) * r₀Sq +
          ((L : ℝ) - 1) * ((L : ℝ) - 2) * (b + η) =
          (L : ℝ) * ((L : ℝ) - 1) * (r₀Sq - b) +
            ((L : ℝ) - 1) * ((L : ℝ) - 2) * η := by ring
      have hη_mul : ((L : ℝ) - 1) * ((L : ℝ) - 2) * η ≤ (L : ℝ) * ((L : ℝ) - 1) * η :=
        mul_le_mul_of_nonneg_right (by nlinarith) hη_pos.le
      linarith
    have hnorm_le : ‖w i - listCentroid w‖ ^ 2 ≤
        ((L : ℝ) - 1) / (L : ℝ) * r₀Sq + r₀Sq / ((m : ℝ) - 1) + 2 * η := by
      have h1 : (L : ℝ) ^ 2 * ‖w i - listCentroid w‖ ^ 2 ≤
          (L : ℝ) ^ 2 * (((L : ℝ) - 1) / (L : ℝ) * r₀Sq + r₀Sq / ((m : ℝ) - 1) + 2 * η) := by
        have hL1_le_L : (L : ℝ) * ((L : ℝ) - 1) ≤ (L : ℝ) ^ 2 := by
          have : (L : ℝ) - 1 ≤ L := by linarith
          nlinarith
        have hnn : 0 ≤ r₀Sq / ((m : ℝ) - 1) + 2 * η := by positivity
        calc (L : ℝ) ^ 2 * ‖w i - listCentroid w‖ ^ 2
          _ ≤ (L : ℝ) * ((L : ℝ) - 1) * (r₀Sq + (-b) + η) := hL2_le
          _ ≤ (L : ℝ) * ((L : ℝ) - 1) * (r₀Sq + (r₀Sq / ((m : ℝ) - 1) + 2 * η)) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hL_pos.le hL1_pos.le)
          _ = (L : ℝ) * ((L : ℝ) - 1) * r₀Sq +
                (L : ℝ) * ((L : ℝ) - 1) * (r₀Sq / ((m : ℝ) - 1) + 2 * η) := by ring
          _ ≤ (L : ℝ) * ((L : ℝ) - 1) * r₀Sq +
                (L : ℝ) ^ 2 * (r₀Sq / ((m : ℝ) - 1) + 2 * η) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hL1_le_L hnn)
          _ = (L : ℝ) ^ 2 *
                (((L : ℝ) - 1) / (L : ℝ) * r₀Sq + r₀Sq / ((m : ℝ) - 1) + 2 * η) := by
              field_simp [hL_pos.ne']
              ring
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hL_pos)
    have hr0_main : ((L : ℝ) - 1) / (L : ℝ) * r₀Sq = (1 - ε) * (n * N) := by
      dsimp only [r₀Sq, c₀]
      field_simp [hL_pos.ne', hL1_pos.ne']
    have hr0_rem1 : r₀Sq / ((m : ℝ) - 1) ≤ (ε / 3) * (n * N) := by
      have hm_ceil : 3 * (L : ℝ) / (((L : ℝ) - 1) * ε) + 1 ≤ (m : ℝ) - 1 := by
        have hm_nat : Nat.ceil (3 * (L : ℝ) / (((L : ℝ) - 1) * ε)) + 2 ≤ m := le_max_right L _
        have h1 : ((Nat.ceil (3 * (L : ℝ) / (((L : ℝ) - 1) * ε)) + 2 : ℕ) : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr hm_nat
        have h1' : (Nat.ceil (3 * (L : ℝ) / (((L : ℝ) - 1) * ε)) : ℝ) + 2 ≤ (m : ℝ) := by
          simpa using h1
        have h2 : 3 * (L : ℝ) / (((L : ℝ) - 1) * ε) ≤
            (Nat.ceil (3 * (L : ℝ) / (((L : ℝ) - 1) * ε)) : ℝ) := Nat.le_ceil _
        linarith
      have h1_lt : 1 - ε < 1 := sub_lt_self 1 hε0
      have hc0_le : c₀ ≤ (L : ℝ) / ((L : ℝ) - 1) := by
        dsimp only [c₀]
        calc (L : ℝ) / ((L : ℝ) - 1) * (1 - ε)
          _ ≤ (L : ℝ) / ((L : ℝ) - 1) * 1 :=
              mul_le_mul_of_nonneg_left h1_lt.le (div_pos hL_pos hL1_pos).le
          _ = (L : ℝ) / ((L : ℝ) - 1) := mul_one _
      have hm_low : 3 * c₀ / ε ≤ (m : ℝ) - 1 := by
        have h1 : 3 * c₀ / ε ≤ 3 * ((L : ℝ) / ((L : ℝ) - 1)) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le (by norm_num)) hε0.le
        have h2 : 3 * ((L : ℝ) / ((L : ℝ) - 1)) / ε = 3 * (L : ℝ) / (((L : ℝ) - 1) * ε) := by
          rw [mul_div_assoc', div_div]
        linarith
      calc r₀Sq / ((m : ℝ) - 1)
        _ = (c₀ / ((m : ℝ) - 1)) * (n * N) := by dsimp only [r₀Sq]; ring
        _ ≤ (c₀ / (3 * c₀ / ε)) * (n * N) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_pos hn_pos hN).le
            exact div_le_div_of_nonneg_left hc₀_pos.le (by positivity) hm_low
        _ = (ε / 3) * (n * N) := by
            congr 1
            field_simp [hc₀_pos.ne', hε0.ne']
    have hr0_rem2 : 2 * η ≤ (ε / 3) * (n * N) := by
      have hK_ceil : 12 * (L : ℝ) / (((L : ℝ) - 1) * ε) ≤ (K : ℝ) := by
        have h1 : (Nat.ceil (12 * (L : ℝ) / (((L : ℝ) - 1) * ε)) : ℝ) + 1 = K := by
          dsimp only [K]
          push_cast
          rfl
        have h2 : 12 * (L : ℝ) / (((L : ℝ) - 1) * ε) ≤
            (Nat.ceil (12 * (L : ℝ) / (((L : ℝ) - 1) * ε)) : ℝ) := Nat.le_ceil _
        linarith
      have hc0_le : c₀ ≤ (L : ℝ) / ((L : ℝ) - 1) := by
        dsimp only [c₀]
        calc (L : ℝ) / ((L : ℝ) - 1) * (1 - ε)
          _ ≤ (L : ℝ) / ((L : ℝ) - 1) * 1 :=
              mul_le_mul_of_nonneg_left (sub_lt_self 1 hε0).le (div_pos hL_pos hL1_pos).le
          _ = (L : ℝ) / ((L : ℝ) - 1) := mul_one _
      have hK_low : 12 * c₀ / ε ≤ (K : ℝ) := by
        have h1 : 12 * c₀ / ε ≤ 12 * ((L : ℝ) / ((L : ℝ) - 1)) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le (by norm_num)) hε0.le
        have h2 : 12 * ((L : ℝ) / ((L : ℝ) - 1)) / ε = 12 * (L : ℝ) / (((L : ℝ) - 1) * ε) := by
          rw [mul_div_assoc', div_div]
        linarith
      calc 2 * η = (4 * c₀ / (K : ℝ)) * (n * N) := by dsimp only [η, r₀Sq]; ring
        _ ≤ (4 * c₀ / (12 * c₀ / ε)) * (n * N) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_pos hn_pos hN).le
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hK_low
        _ = (ε / 3) * (n * N) := by
            congr 1
            field_simp [hc₀_pos.ne', hε0.ne']
            norm_num
    linarith
  let xL : Fin L → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (e (f (Fin.castLE hm_ge_L i)) : EuclideanSpace ℝ (Fin n))
  have hxL_inj : Function.Injective xL := fun i j hij ↦
    hw_inj (by
      dsimp only [w, y]
      have hij' : (e (f (Fin.castLE hm_ge_L i)) : EuclideanSpace ℝ (Fin n)) =
          (e (f (Fin.castLE hm_ge_L j)) : EuclideanSpace ℝ (Fin n)) := hij
      rw [hij'])
  have hxL_mem : ∀ i : Fin L, xL i ∈ C := fun i ↦ hy_mem _
  have hcent_eq : listCentroid xL = z + listCentroid w := by
    ext j
    simp only [listCentroid_apply, PiLp.add_apply, xL, w, y, PiLp.sub_apply]
    have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
    have hsum_split :
        (∑ i : Fin L, ((e (f (Fin.castLE hm_ge_L i)) : EuclideanSpace ℝ (Fin n)) j)) =
        (L : ℝ) * z j +
          ∑ i : Fin L, ((e (f (Fin.castLE hm_ge_L i)) : EuclideanSpace ℝ (Fin n)) j - z j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hsum_split]
    field_simp [hL_ne]
  have hball_mem : z + listCentroid w ∈ ⋂ i : Fin L, closedBall (xL i) (Real.sqrt (n * N)) := by
    rw [mem_iInter]
    intro i
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    have hsub : xL i - (z + listCentroid w) = w i - listCentroid w := by
      dsimp only [xL, w, y]
      abel
    rw [hsub]
    exact Real.le_sqrt_of_sq_le (hw_rad i)
  have hempty := (isMultiplePacking_iff_iInter_closedBall_empty (by omega : 1 ≤ L) N C).mp hC
    xL hxL_inj hxL_mem
  rw [hempty] at hball_mem
  exact hball_mem

end Plotkin

/-! ### 3. Translational Volume-Averaging Rate Bounds -/

section VolumeAveraging

/-- Translation-averaging upper bound on `cubePackingRate`: if every closed ball of radius
$r_0 > 0$ contains at most $M_0 \ge 1$ points of $C \subseteq \mathbb{R}^n$ ($n \ge 1$), then
`cubePackingRate n C ≤
((n⁻¹ * Real.log (M₀ / (volume (closedBall 0 r₀)).toReal) : ℝ) : EReal)`. -/
theorem cubePackingRate_le_of_forall_encard_closedBall_le {n : ℕ} (hn : 0 < n) {r₀ : ℝ}
    (hr₀ : 0 < r₀) {M₀ : ℕ} (hM₀ : 0 < M₀) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hbound : ∀ z : EuclideanSpace ℝ (Fin n), (C ∩ closedBall z r₀).encard ≤ M₀) :
    cubePackingRate n C ≤
      (((n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) /
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)).toReal) : ℝ) : EReal) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM₀_pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  let V₀ : ℝ≥0∞ := volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
  have hV₀_pos : 0 < V₀ :=
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr₀)).trans_le
      (measure_mono ball_subset_closedBall)
  have hV₀_top : V₀ ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hV₀_real_pos : 0 < V₀.toReal := ENNReal.toReal_pos hV₀_pos.ne' hV₀_top
  have hfin : ∀ K : ℝ, (C ∩ scaledCube n K).Finite := fun K ↦ by
    have htb : TotallyBounded (scaledCube n K) := by
      refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
      have hcomp : IsCompact (scaledCube n K) := by
        let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
        have himg : scaledCube n K = e '' Set.pi univ (fun _ : Fin n ↦ Icc (-K) K) := by
          ext x
          simp only [mem_scaledCube, mem_image, mem_univ_pi]
          exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hy⟩
        rw [himg]
        exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
      exact Metric.totallyBounded_iff.mp hcomp.totallyBounded ε hε
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb r₀ hr₀
    have hsub : C ∩ scaledCube n K ⊆ ⋃ z ∈ t, C ∩ closedBall z r₀ := by
      rintro x ⟨hxC, hxK⟩
      obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hxK)
      exact mem_iUnion₂.mpr ⟨z, hzt, hxC, ball_subset_closedBall hxz⟩
    exact (ht_fin.biUnion fun z _ ↦ finite_of_encard_le_coe (hbound z)).subset hsub
  have hpt : ∀ K : ℝ, 0 < K →
      ((C ∩ scaledCube n K).encard : ℝ≥0∞) * V₀ ≤
        (M₀ : ℝ≥0∞) * volume (scaledCube n (K + r₀)) := fun K hK ↦ by
    classical
    let T := (hfin K).toFinset
    have hT_card : ((C ∩ scaledCube n K).encard : ℝ≥0∞) = (T.card : ℝ≥0∞) := by
      rw [(hfin K).encard_eq_coe_toFinset_card]
      simp [T]
    rw [hT_card]
    let Q := scaledCube n (K + r₀)
    have hQ_meas : MeasurableSet Q := by
      let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
      have himg : Q = e '' Set.pi univ (fun _ : Fin n ↦ Icc (-(K + r₀)) (K + r₀)) := by
        ext x
        simp only [Q, mem_scaledCube, mem_image, mem_univ_pi]
        exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hy⟩
      have hcomp : IsCompact Q := by
        rw [himg]
        exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
      exact hcomp.measurableSet
    have hsub_Q : ∀ x ∈ T, closedBall x r₀ ⊆ Q := fun x hx y hy ↦ by
      have hxK : x ∈ scaledCube n K := ((hfin K).mem_toFinset.mp hx).2
      rw [mem_scaledCube] at hxK ⊢
      rw [mem_closedBall, dist_eq_norm] at hy
      intro idx
      have hcoord : |y idx - x idx| ≤ r₀ := (PiLp.norm_apply_le (y - x) idx).trans hy
      have hxidx := hxK idx
      have hlo : -(K + r₀) ≤ y idx := by linarith [(abs_le.mp hcoord).1, hxidx.1]
      have hhi : y idx ≤ K + r₀ := by linarith [(abs_le.mp hcoord).2, hxidx.2]
      exact ⟨hlo, hhi⟩
    have hsum_ind : ∀ z : EuclideanSpace ℝ (Fin n),
        (∑ x ∈ T, (closedBall x r₀).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) ≤
          Q.indicator (fun _ ↦ (M₀ : ℝ≥0∞)) z := fun z ↦ by
      by_cases hzQ : z ∈ Q
      · rw [indicator_of_mem hzQ]
        let Tz : Finset (EuclideanSpace ℝ (Fin n)) := T.filter fun x ↦ z ∈ closedBall x r₀
        have hsum_eq : (∑ x ∈ T, (closedBall x r₀).indicator
            (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) = (Tz.card : ℝ≥0∞) := by
          have h1 : ∀ x ∈ T, (closedBall x r₀).indicator
              (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z =
                if z ∈ closedBall x r₀ then 1 else 0 :=
            fun x _ ↦ by simp only [Set.indicator_apply, Pi.one_apply]
          rw [Finset.sum_congr rfl h1, Finset.sum_boole]
        rw [hsum_eq]
        have hTz_sub : (Tz : Set (EuclideanSpace ℝ (Fin n))) ⊆ C ∩ closedBall z r₀ := by
          intro x hx
          obtain ⟨hxT, hzx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          exact ⟨((hfin K).mem_toFinset.mp hxT).1, by simpa [mem_closedBall, dist_comm] using hzx⟩
        have hcard_le : (Tz.card : ℕ∞) ≤ (M₀ : ℕ∞) := by
          calc (Tz.card : ℕ∞)
            _ = (Tz : Set (EuclideanSpace ℝ (Fin n))).encard := by simp
            _ ≤ (C ∩ closedBall z r₀).encard := encard_le_encard hTz_sub
            _ ≤ M₀ := hbound z
        exact_mod_cast hcard_le
      · rw [indicator_of_notMem hzQ]
        refine le_of_eq (Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem ?_ _)
        intro hzx
        exact hzQ (hsub_Q x hx hzx)
    have hlint := lintegral_mono (μ := volume) hsum_ind
    have hlhs : (∫⁻ z, ∑ x ∈ T, (closedBall x r₀).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) = (T.card : ℝ≥0∞) * V₀ := by
      rw [lintegral_finsetSum (f := fun x z ↦ (closedBall x r₀).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) T fun x _ ↦
        measurable_const.indicator isClosed_closedBall.measurableSet]
      have h1 : ∀ x ∈ T, (∫⁻ z, (closedBall x r₀).indicator
          (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) = V₀ := fun x _ ↦ by
        dsimp only [V₀]
        rw [lintegral_indicator_one isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hrhs : (∫⁻ z, Q.indicator (fun _ ↦ (M₀ : ℝ≥0∞)) z) = (M₀ : ℝ≥0∞) * volume Q := by
      rw [lintegral_indicator hQ_meas, setLIntegral_const]
    exact hlhs.symm.trans_le (hlint.trans_eq hrhs)
  have htend_ratio : Tendsto (fun K : ℝ ↦ Real.log ((1 + r₀ / K) ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ ↦ (1 + r₀ / K) ^ n) atTop (𝓝 ((1 + 0) ^ n)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow n
    rw [add_zero, one_pow] at h1
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Function.comp_def, Real.log_one] using hlog
  rw [cubePackingRate_eq_limsup_scaledCube]
  have hall_eps : ∀ ε : ℝ, 0 < ε →
      limsup (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (((C ∩ scaledCube n K).encard : ℝ≥0∞) / volume (scaledCube n K))) atTop ≤
      ((((n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) / V₀.toReal) + ε : ℝ)) : EReal) := by
    intro ε hε
    have hev_log : ∀ᶠ K : ℝ in atTop, Real.log ((1 + r₀ / K) ^ n) < n * ε :=
      (tendsto_order.mp htend_ratio).2 (n * ε) (mul_pos hn_pos hε)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_log] with K hK hlogK
    have hK_r0 : 0 ≤ K + r₀ := by linarith
    have hvolK : volume (scaledCube n K) = ENNReal.ofReal ((2 * K) ^ n) :=
      volume_scaledCube hK.le
    have hvolKr : volume (scaledCube n (K + r₀)) = ENNReal.ofReal ((2 * (K + r₀)) ^ n) :=
      volume_scaledCube hK_r0
    have hvolK_pos : 0 < (2 * K) ^ n := pow_pos (by linarith) n
    have hdiv_le : ((C ∩ scaledCube n K).encard : ℝ≥0∞) / volume (scaledCube n K) ≤
        ENNReal.ofReal ((M₀ : ℝ) / V₀.toReal * (1 + r₀ / K) ^ n) := by
      have h1 := hpt K hK
      rw [hvolKr] at h1
      rw [hvolK]
      have hreal : ((C ∩ scaledCube n K).encard : ℝ≥0∞) / ENNReal.ofReal ((2 * K) ^ n) ≤
          ((M₀ : ℝ≥0∞) * ENNReal.ofReal ((2 * (K + r₀)) ^ n)) /
            (V₀ * ENNReal.ofReal ((2 * K) ^ n)) := by
        have hmul_le : ((C ∩ scaledCube n K).encard : ℝ≥0∞) * V₀ ≤
            (M₀ : ℝ≥0∞) * ENNReal.ofReal ((2 * (K + r₀)) ^ n) := h1
        rw [← ENNReal.ofReal_toReal hV₀_top] at hmul_le ⊢
        have hLHS_div : ((C ∩ scaledCube n K).encard : ℝ≥0∞) / ENNReal.ofReal ((2 * K) ^ n) =
            (((C ∩ scaledCube n K).encard : ℝ≥0∞) * ENNReal.ofReal V₀.toReal) /
              (ENNReal.ofReal V₀.toReal * ENNReal.ofReal ((2 * K) ^ n)) := by
          rw [mul_comm (ENNReal.ofReal V₀.toReal), ENNReal.mul_div_mul_right _ _
            (ENNReal.ofReal_pos.mpr hV₀_real_pos).ne' ENNReal.ofReal_ne_top]
        rw [hLHS_div]
        exact ENNReal.div_le_div_right hmul_le _
      refine hreal.trans_eq ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hV₀_top,
        ← ENNReal.ofReal_mul hM₀_pos.le,
        ← ENNReal.ofReal_mul hV₀_real_pos.le,
        ← ENNReal.ofReal_div_of_pos (mul_pos hV₀_real_pos hvolK_pos)]
      congr 1
      rw [ENNReal.toReal_ofReal hV₀_real_pos.le]
      have hpow_eq : (2 * (K + r₀)) ^ n / (2 * K) ^ n = (1 + r₀ / K) ^ n := by
        rw [← div_pow]
        congr 1
        field_simp [hK.ne']
      calc ((M₀ : ℝ) * (2 * (K + r₀)) ^ n) / (V₀.toReal * (2 * K) ^ n)
        _ = ((M₀ : ℝ) / V₀.toReal) * ((2 * (K + r₀)) ^ n / (2 * K) ^ n) := by ring
        _ = (M₀ : ℝ) / V₀.toReal * (1 + r₀ / K) ^ n := by rw [hpow_eq]
    have hprod_pos : 0 < (M₀ : ℝ) / V₀.toReal * (1 + r₀ / K) ^ n :=
      mul_pos (div_pos hM₀_pos hV₀_real_pos) (pow_pos (by positivity) n)
    have hlog_le := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hdiv_le)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
    refine hlog_le.trans ?_
    rw [ENNReal.log_ofReal_of_pos hprod_pos, ← EReal.coe_mul, EReal.coe_le_coe_iff,
      Real.log_mul (div_pos hM₀_pos hV₀_real_pos).ne' (pow_pos (by positivity) n).ne']
    have hlt_eps : (n : ℝ)⁻¹ * Real.log ((1 + r₀ / K) ^ n) < ε := by
      calc (n : ℝ)⁻¹ * Real.log ((1 + r₀ / K) ^ n)
        _ < (n : ℝ)⁻¹ * (n * ε) := mul_lt_mul_of_pos_left hlogK (inv_pos.mpr hn_pos)
        _ = ε := inv_mul_cancel_left₀ hn_pos.ne' ε
    nlinarith
  refine le_of_forall_gt fun w hw ↦ ?_
  cases w with
  | bot => exact (not_lt_bot hw).elim
  | top => exact (hall_eps 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)
  | coe wr =>
    have hgt_r : (n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) / V₀.toReal) < wr :=
      EReal.coe_lt_coe_iff.mp hw
    let ε : ℝ := (wr - (n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) / V₀.toReal)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    exact (hall_eps ε hε).trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))

/-- Translation-averaging upper bound on `ballPackingRate`: if every closed ball of radius
$r_0 > 0$ contains at most $M_0 \ge 1$ points of $C \subseteq \mathbb{R}^n$ ($n \ge 1$), then
`ballPackingRate n C ≤
((n⁻¹ * Real.log (M₀ / (volume (closedBall 0 r₀)).toReal) : ℝ) : EReal)`. -/
theorem ballPackingRate_le_of_forall_encard_closedBall_le {n : ℕ} (hn : 0 < n) {r₀ : ℝ}
    (hr₀ : 0 < r₀) {M₀ : ℕ} (hM₀ : 0 < M₀) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hbound : ∀ z : EuclideanSpace ℝ (Fin n), (C ∩ closedBall z r₀).encard ≤ M₀) :
    ballPackingRate n C ≤
      (((n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) /
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)).toReal) : ℝ) : EReal) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM₀_pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  let V₀ : ℝ≥0∞ := volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
  have hV₀_pos : 0 < V₀ :=
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr₀)).trans_le
      (measure_mono ball_subset_closedBall)
  have hV₀_top : V₀ ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hV₀_real_pos : 0 < V₀.toReal := ENNReal.toReal_pos hV₀_pos.ne' hV₀_top
  have hfin : ∀ K : ℝ, (C ∩ closedBall 0 K).Finite := fun K ↦ by
    have htb : TotallyBounded (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) :=
      (isCompact_closedBall _ _).totallyBounded
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb r₀ hr₀
    have hsub : C ∩ closedBall 0 K ⊆ ⋃ z ∈ t, C ∩ closedBall z r₀ := by
      rintro x ⟨hxC, hxK⟩
      obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hxK)
      exact mem_iUnion₂.mpr ⟨z, hzt, hxC, ball_subset_closedBall hxz⟩
    exact (ht_fin.biUnion fun z _ ↦ finite_of_encard_le_coe (hbound z)).subset hsub
  have hpt : ∀ K : ℝ, 0 < K →
      ((C ∩ closedBall 0 K).encard : ℝ≥0∞) * V₀ ≤
        (M₀ : ℝ≥0∞) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + r₀)) := fun K hK ↦ by
    classical
    let T := (hfin K).toFinset
    have hT_card : ((C ∩ closedBall 0 K).encard : ℝ≥0∞) = (T.card : ℝ≥0∞) := by
      rw [(hfin K).encard_eq_coe_toFinset_card]
      simp [T]
    rw [hT_card]
    let Q : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (K + r₀)
    have hsub_Q : ∀ x ∈ T, closedBall x r₀ ⊆ Q := fun x hx y hy ↦ by
      have hxK : ‖x‖ ≤ K := mem_closedBall_zero_iff.mp ((hfin K).mem_toFinset.mp hx).2
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_closedBall_zero_iff]
      have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
      linarith
    have hsum_ind : ∀ z : EuclideanSpace ℝ (Fin n),
        (∑ x ∈ T, (closedBall x r₀).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) ≤
          Q.indicator (fun _ ↦ (M₀ : ℝ≥0∞)) z := fun z ↦ by
      by_cases hzQ : z ∈ Q
      · rw [indicator_of_mem hzQ]
        let Tz : Finset (EuclideanSpace ℝ (Fin n)) := T.filter fun x ↦ z ∈ closedBall x r₀
        have hsum_eq : (∑ x ∈ T, (closedBall x r₀).indicator
            (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) = (Tz.card : ℝ≥0∞) := by
          have h1 : ∀ x ∈ T, (closedBall x r₀).indicator
              (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z =
                if z ∈ closedBall x r₀ then 1 else 0 :=
            fun x _ ↦ by simp only [Set.indicator_apply, Pi.one_apply]
          rw [Finset.sum_congr rfl h1, Finset.sum_boole]
        rw [hsum_eq]
        have hTz_sub : (Tz : Set (EuclideanSpace ℝ (Fin n))) ⊆ C ∩ closedBall z r₀ := by
          intro x hx
          obtain ⟨hxT, hzx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          exact ⟨((hfin K).mem_toFinset.mp hxT).1, by simpa [mem_closedBall, dist_comm] using hzx⟩
        have hcard_le : (Tz.card : ℕ∞) ≤ (M₀ : ℕ∞) := by
          calc (Tz.card : ℕ∞)
            _ = (Tz : Set (EuclideanSpace ℝ (Fin n))).encard := by simp
            _ ≤ (C ∩ closedBall z r₀).encard := encard_le_encard hTz_sub
            _ ≤ M₀ := hbound z
        exact_mod_cast hcard_le
      · rw [indicator_of_notMem hzQ]
        refine le_of_eq (Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem ?_ _)
        intro hzx
        exact hzQ (hsub_Q x hx hzx)
    have hlint := lintegral_mono (μ := volume) hsum_ind
    have hlhs : (∫⁻ z, ∑ x ∈ T, (closedBall x r₀).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) = (T.card : ℝ≥0∞) * V₀ := by
      rw [lintegral_finsetSum (f := fun x z ↦ (closedBall x r₀).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) T fun x _ ↦
        measurable_const.indicator isClosed_closedBall.measurableSet]
      have h1 : ∀ x ∈ T, (∫⁻ z, (closedBall x r₀).indicator
          (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) z) = V₀ := fun x _ ↦ by
        dsimp only [V₀]
        rw [lintegral_indicator_one isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hrhs : (∫⁻ z, Q.indicator (fun _ ↦ (M₀ : ℝ≥0∞)) z) = (M₀ : ℝ≥0∞) * volume Q := by
      rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
    exact hlhs.symm.trans_le (hlint.trans_eq hrhs)
  have htend_ratio : Tendsto (fun K : ℝ ↦ Real.log ((1 + r₀ / K) ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ ↦ (1 + r₀ / K) ^ n) atTop (𝓝 ((1 + 0) ^ n)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow n
    rw [add_zero, one_pow] at h1
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Function.comp_def, Real.log_one] using hlog
  rw [ballPackingRate_eq_limsup_closedBall]
  have hall_eps : ∀ ε : ℝ, 0 < ε →
      limsup (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (((C ∩ closedBall 0 K).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K))) atTop ≤
      ((((n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) / V₀.toReal) + ε : ℝ)) : EReal) := by
    intro ε hε
    have hev_log : ∀ᶠ K : ℝ in atTop, Real.log ((1 + r₀ / K) ^ n) < n * ε :=
      (tendsto_order.mp htend_ratio).2 (n * ε) (mul_pos hn_pos hε)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_log] with K hK hlogK
    have hKr_pos : 0 < K + r₀ := add_pos hK hr₀
    have hVK : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) =
        ENNReal.ofReal (K ^ n) *
          ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma (n / 2 + 1)) := by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hK.le]
    have hVKr : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + r₀)) =
        ENNReal.ofReal ((K + r₀) ^ n) *
          ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma (n / 2 + 1)) := by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hKr_pos.le]
    let cₙ : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma (n / 2 + 1)
    have hcₙ_pos : 0 < cₙ :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) (Real.Gamma_pos_of_pos (by positivity))
    have hV_mul : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) =
        ENNReal.ofReal (K ^ n * cₙ) := by
      rw [hVK, ← ENNReal.ofReal_mul (pow_nonneg hK.le n)]
    have hVr_mul : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + r₀)) =
        ENNReal.ofReal ((K + r₀) ^ n * cₙ) := by
      rw [hVKr, ← ENNReal.ofReal_mul (pow_nonneg hKr_pos.le n)]
    have hVK_r_pos : 0 < K ^ n * cₙ := mul_pos (pow_pos hK n) hcₙ_pos
    have hdiv_le : ((C ∩ closedBall 0 K).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) ≤
        ENNReal.ofReal ((M₀ : ℝ) / V₀.toReal * (1 + r₀ / K) ^ n) := by
      have h1 := hpt K hK
      rw [hVr_mul] at h1
      rw [hV_mul]
      have hreal : ((C ∩ closedBall 0 K).encard : ℝ≥0∞) / ENNReal.ofReal (K ^ n * cₙ) ≤
          ((M₀ : ℝ≥0∞) * ENNReal.ofReal ((K + r₀) ^ n * cₙ)) /
            (V₀ * ENNReal.ofReal (K ^ n * cₙ)) := by
        rw [← ENNReal.ofReal_toReal hV₀_top] at h1 ⊢
        have hLHS_div : ((C ∩ closedBall 0 K).encard : ℝ≥0∞) / ENNReal.ofReal (K ^ n * cₙ) =
            (((C ∩ closedBall 0 K).encard : ℝ≥0∞) * ENNReal.ofReal V₀.toReal) /
              (ENNReal.ofReal V₀.toReal * ENNReal.ofReal (K ^ n * cₙ)) := by
          rw [mul_comm (ENNReal.ofReal V₀.toReal), ENNReal.mul_div_mul_right _ _
            (ENNReal.ofReal_pos.mpr hV₀_real_pos).ne' ENNReal.ofReal_ne_top]
        rw [hLHS_div]
        exact ENNReal.div_le_div_right h1 _
      refine hreal.trans_eq ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hV₀_top,
        ← ENNReal.ofReal_mul hM₀_pos.le,
        ← ENNReal.ofReal_mul hV₀_real_pos.le,
        ← ENNReal.ofReal_div_of_pos (mul_pos hV₀_real_pos hVK_r_pos)]
      congr 1
      rw [ENNReal.toReal_ofReal hV₀_real_pos.le]
      have hpow_eq : ((K + r₀) ^ n * cₙ) / (K ^ n * cₙ) = (1 + r₀ / K) ^ n := by
        rw [mul_div_mul_right _ _ hcₙ_pos.ne', ← div_pow]
        congr 1
        field_simp [hK.ne']
      calc ((M₀ : ℝ) * ((K + r₀) ^ n * cₙ)) / (V₀.toReal * (K ^ n * cₙ))
        _ = ((M₀ : ℝ) / V₀.toReal) * (((K + r₀) ^ n * cₙ) / (K ^ n * cₙ)) := by ring
        _ = (M₀ : ℝ) / V₀.toReal * (1 + r₀ / K) ^ n := by rw [hpow_eq]
    have hprod_pos : 0 < (M₀ : ℝ) / V₀.toReal * (1 + r₀ / K) ^ n :=
      mul_pos (div_pos hM₀_pos hV₀_real_pos) (pow_pos (by positivity) n)
    have hlog_le := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hdiv_le)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
    refine hlog_le.trans ?_
    rw [ENNReal.log_ofReal_of_pos hprod_pos, ← EReal.coe_mul, EReal.coe_le_coe_iff,
      Real.log_mul (div_pos hM₀_pos hV₀_real_pos).ne' (pow_pos (by positivity) n).ne']
    have hlt_eps : (n : ℝ)⁻¹ * Real.log ((1 + r₀ / K) ^ n) < ε := by
      calc (n : ℝ)⁻¹ * Real.log ((1 + r₀ / K) ^ n)
        _ < (n : ℝ)⁻¹ * (n * ε) := mul_lt_mul_of_pos_left hlogK (inv_pos.mpr hn_pos)
        _ = ε := inv_mul_cancel_left₀ hn_pos.ne' ε
    nlinarith
  refine le_of_forall_gt fun w hw ↦ ?_
  cases w with
  | bot => exact (not_lt_bot hw).elim
  | top => exact (hall_eps 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)
  | coe wr =>
    have hgt_r : (n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) / V₀.toReal) < wr :=
      EReal.coe_lt_coe_iff.mp hw
    let ε : ℝ := (wr - (n : ℝ)⁻¹ * Real.log ((M₀ : ℝ) / V₀.toReal)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    exact (hall_eps ε hε).trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))

end VolumeAveraging

/-! ### 4. Elias–Bassalygo Upper Bound and Multiplicative Density Equivalence -/

section EliasBassalygo

/-- Auxiliary limit for the ball-volume rate at radius
$\sqrt{\frac{L}{L - 1}(1 - \varepsilon) n N}$. -/
private lemma tendsto_neg_inv_nat_mul_log_volume_plotkin {L : ℕ} (hL : 2 ≤ L) {N ε : ℝ}
    (hN : 0 < N) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ -(((n + 1 : ℝ))⁻¹ *
      Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
        (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal))
      atTop
      (𝓝 (2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))))) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let N' : ℝ := (L : ℝ) / ((L : ℝ) - 1) * (1 - ε) * N
  have hN' : 0 < N' := mul_pos (mul_pos (div_pos hL_pos hL1_pos) (sub_pos.mpr hε1)) hN
  have ht := (tendsto_inv_nat_mul_log_volume_closedBall hN').neg
  have heq_fn : (fun n : ℕ ↦ -(((n + 1 : ℝ))⁻¹ *
      Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
        (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal)) =
      (fun n : ℕ ↦ -(((n + 1 : ℝ))⁻¹ *
        Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
          (Real.sqrt ((n + 1 : ℝ) * N')))).toReal)) := by
    ext n
    congr 4
    dsimp only [N']
    ring
  have heq_lim : -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N')) =
      2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) := by
    have hinv : (2 * Real.pi * Real.exp 1 * N')⁻¹ =
        (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε)) := by
      dsimp only [N']
      field_simp [Real.pi_pos.ne', hN.ne', hL_pos.ne', hL1_pos.ne', (sub_pos.mpr hε1).ne']
    rw [← mul_neg, ← Real.log_inv, hinv]
  rw [← heq_fn, heq_lim] at ht
  exact ht

/-- **Elias–Bassalygo `ballPackingRate` limsup upper bound (`\eqref{eqn:compare-eb-unbdd}`):**
For every $N > 0$, $L \ge 2$, and every sequence of $(N, L - 1)$-multiple packings
$C_n \subseteq \mathbb{R}^{n+1}$,
$$\limsup_{n \to \infty} R_{\mathrm{ball}}(C_n) \le
\frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL}.$$ -/
theorem limsup_ballPackingRate_le_eliasBassalygo {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L)
    (C : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hC : ∀ n : ℕ, IsMultiplePacking (n + 1) N L (C n)) :
    limsup (fun n : ℕ ↦ ballPackingRate (n + 1) (C n)) atTop ≤
      ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) : ℝ) : EReal) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hall_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      limsup (fun n : ℕ ↦ ballPackingRate (n + 1) (C n)) atTop ≤
        ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) : ℝ) :
          EReal) := by
    intro ε hε0 hε1
    obtain ⟨M₀, hM₀⟩ := encard_inter_closedBall_le_of_isMultiplePacking hL hε0 hε1
    let M₁ : ℕ := max 1 M₀
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
    have hpt : ∀ n : ℕ, ballPackingRate (n + 1) (C n) ≤
        ((((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ) - ((n + 1 : ℝ))⁻¹ *
          Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
            (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal :
            ℝ) : EReal) := fun n ↦ by
      have hr₀ : 0 < Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N) :=
        Real.sqrt_pos.mpr (by positivity)
      have hbd := ballPackingRate_le_of_forall_encard_closedBall_le (Nat.succ_pos n) hr₀ hM₁_pos
        (C := C n) fun z ↦ by
          have hz := hM₀ (n + 1) (Nat.succ_pos n) hN (hC n) z
          rw [Nat.cast_succ] at hz
          have hM₁_ge : (M₀ : ℕ∞) ≤ (M₁ : ℕ∞) := Nat.cast_le.mpr (le_max_right 1 M₀)
          exact hz.trans hM₁_ge
      refine hbd.trans_eq ?_
      congr 1
      have : Nonempty (Fin (n + 1)) := ⟨0⟩
      have hVpos : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
          (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal :=
        ENNReal.toReal_pos
          ((isOpen_ball.measure_pos volume (nonempty_ball.mpr hr₀)).trans_le
            (measure_mono ball_subset_closedBall)).ne'
          (isCompact_closedBall _ _).measure_lt_top.ne
      rw [Nat.cast_succ, Real.log_div (by positivity) hVpos.ne']
      ring
    have htend_rhs : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ) -
        ((n + 1 : ℝ))⁻¹ *
          Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
            (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal)
        atTop
        (𝓝 (2⁻¹ *
          Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))))) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_inv_mul, mul_comm] using
          (tendsto_const_nhds (x := Real.log (M₁ : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := tendsto_neg_inv_nat_mul_log_volume_plotkin hL hN hε0 hε1
      simpa [sub_eq_add_neg] using h0.add h1
    have hls_le := limsup_le_limsup (f := atTop) (Eventually.of_forall hpt)
      (by isBoundedDefault) (by isBoundedDefault)
    have hls_eq : limsup (fun n : ℕ ↦
        ((((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ) - ((n + 1 : ℝ))⁻¹ *
          Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
            (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal :
            ℝ) : EReal)) atTop =
        ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) : ℝ) :
          EReal) :=
      (EReal.tendsto_coe.mpr htend_rhs).limsup_eq
    exact hls_le.trans_eq hls_eq
  have htend_lim : Tendsto (fun ε : ℝ ↦
      2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)))) := by
    have hden_ne : (2 * Real.pi * Real.exp 1 * N * L * (1 - (0 : ℝ))) ≠ 0 := by
      rw [sub_zero, mul_one]
      positivity
    have hcont : ContinuousAt (fun ε : ℝ ↦
        2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε)))) 0 := by
      have hinner : ContinuousAt (fun ε : ℝ ↦
          (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) 0 :=
        ContinuousAt.div continuousAt_const
          ((continuousAt_const.sub continuousAt_id).const_mul _) hden_ne
      exact (hinner.log (div_ne_zero hL1_pos.ne' hden_ne)).const_mul _
    simpa [sub_zero, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_forall_gt fun w hw ↦ ?_
  cases w with
  | bot => exact (not_lt_bot hw).elim
  | top => exact (hall_eps (1 / 2) (by norm_num) (by norm_num)).trans_lt (EReal.coe_lt_top _)
  | coe wr =>
    have hlt_r : 2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) < wr :=
      EReal.coe_lt_coe_iff.mp hw
    have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) < wr :=
      (tendsto_order.mp htend_lim).2 wr hlt_r
    have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε ∧ ε < 1 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    obtain ⟨ε, hε_lt, hε0, hε1⟩ := (hev1.and hev2).exists
    exact (hall_eps ε hε0 hε1).trans_lt (EReal.coe_lt_coe_iff.mpr hε_lt)

/-- **Elias–Bassalygo Upper Bound on $C_{L-1}(N)$ (`\eqref{eqn:compare-eb-unbdd}`):**
For every $N > 0$ and $L \ge 2$,
$$C_{L-1}(N) \le \frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL}.$$ -/
theorem listDecodingCapacity_le_eliasBassalygo {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L) :
    listDecodingCapacity N L ≤
      ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) : ℝ) : EReal) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hall_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      listDecodingCapacity N L ≤
        ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) : ℝ) :
          EReal) := by
    intro ε hε0 hε1
    obtain ⟨M₀, hM₀⟩ := encard_inter_closedBall_le_of_isMultiplePacking hL hε0 hε1
    let M₁ : ℕ := max 1 M₀
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
    have hsup_pt : ∀ n : ℕ, (⨆ (C : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (_ : IsMultiplePacking (n + 1) N L C), cubePackingRate (n + 1) C) ≤
        ((((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ) - ((n + 1 : ℝ))⁻¹ *
          Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
            (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal :
            ℝ) : EReal) := fun n ↦ by
      refine iSup₂_le fun C hC ↦ ?_
      have hr₀ : 0 < Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N) :=
        Real.sqrt_pos.mpr (by positivity)
      have hbd := cubePackingRate_le_of_forall_encard_closedBall_le (Nat.succ_pos n) hr₀ hM₁_pos
        (C := C) fun z ↦ by
          have hz := hM₀ (n + 1) (Nat.succ_pos n) hN hC z
          rw [Nat.cast_succ] at hz
          have hM₁_ge : (M₀ : ℕ∞) ≤ (M₁ : ℕ∞) := Nat.cast_le.mpr (le_max_right 1 M₀)
          exact hz.trans hM₁_ge
      refine hbd.trans_eq ?_
      congr 1
      have : Nonempty (Fin (n + 1)) := ⟨0⟩
      have hVpos : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
          (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal :=
        ENNReal.toReal_pos
          ((isOpen_ball.measure_pos volume (nonempty_ball.mpr hr₀)).trans_le
            (measure_mono ball_subset_closedBall)).ne'
          (isCompact_closedBall _ _).measure_lt_top.ne
      rw [Nat.cast_succ, Real.log_div (by positivity) hVpos.ne']
      ring
    have htend_rhs : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ) -
        ((n + 1 : ℝ))⁻¹ *
          Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
            (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal)
        atTop
        (𝓝 (2⁻¹ *
          Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))))) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_inv_mul, mul_comm] using
          (tendsto_const_nhds (x := Real.log (M₁ : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := tendsto_neg_inv_nat_mul_log_volume_plotkin hL hN hε0 hε1
      simpa [sub_eq_add_neg] using h0.add h1
    rw [listDecodingCapacity_def]
    have hshift_eq : limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : IsMultiplePacking n N L C), cubePackingRate n C) atTop =
        limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (_ : IsMultiplePacking (n + 1) N L C), cubePackingRate (n + 1) C) atTop := by
      rw [← limsup_nat_add _ 1]
    rw [hshift_eq]
    have hls_le := limsup_le_limsup (f := atTop) (Eventually.of_forall hsup_pt)
      (by isBoundedDefault) (by isBoundedDefault)
    have hls_eq : limsup (fun n : ℕ ↦
        ((((n + 1 : ℝ))⁻¹ * Real.log (M₁ : ℝ) - ((n + 1 : ℝ))⁻¹ *
          Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
            (Real.sqrt ((L : ℝ) / (L - 1 : ℝ) * (1 - ε) * (n + 1 : ℝ) * N)))).toReal :
            ℝ) : EReal)) atTop =
        ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) : ℝ) :
          EReal) :=
      (EReal.tendsto_coe.mpr htend_rhs).limsup_eq
    exact hls_le.trans_eq hls_eq
  have htend_lim : Tendsto (fun ε : ℝ ↦
      2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)))) := by
    have hden_ne : (2 * Real.pi * Real.exp 1 * N * L * (1 - (0 : ℝ))) ≠ 0 := by
      rw [sub_zero, mul_one]
      positivity
    have hcont : ContinuousAt (fun ε : ℝ ↦
        2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε)))) 0 := by
      have hinner : ContinuousAt (fun ε : ℝ ↦
          (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) 0 :=
        ContinuousAt.div continuousAt_const
          ((continuousAt_const.sub continuousAt_id).const_mul _) hden_ne
      exact (hinner.log (div_ne_zero hL1_pos.ne' hden_ne)).const_mul _
    simpa [sub_zero, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_forall_gt fun w hw ↦ ?_
  cases w with
  | bot => exact (not_lt_bot hw).elim
  | top => exact (hall_eps (1 / 2) (by norm_num) (by norm_num)).trans_lt (EReal.coe_lt_top _)
  | coe wr =>
    have hlt_r : 2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) < wr :=
      EReal.coe_lt_coe_iff.mp hw
    have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L * (1 - ε))) < wr :=
      (tendsto_order.mp htend_lim).2 wr hlt_r
    have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε ∧ ε < 1 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    obtain ⟨ε, hε_lt, hε0, hε1⟩ := (hev1.and hev2).exists
    exact (hall_eps ε hε0 hε1).trans_lt (EReal.coe_lt_coe_iff.mpr hε_lt)

/-- **Elias–Bassalygo Upper Bound on $\overline{C}_{L-1}(N)$ (`\eqref{eqn:compare-eb-unbdd}`):**
For every $N > 0$ and $L \ge 2$,
$$\overline{C}_{L-1}(N) \le \frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL}.$$ -/
theorem avgRadListDecodingCapacity_le_eliasBassalygo {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L) :
    avgRadListDecodingCapacity N L ≤
      ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) : ℝ) : EReal) :=
  (avgRadListDecodingCapacity_le_listDecodingCapacity hN.le (by omega : 1 ≤ L)).trans
    (listDecodingCapacity_le_eliasBassalygo hN hL)

/-- **Multiplicative asymptotic equivalence:**
For any $N > 0$, $L \ge 2$, and any sequence of $(N, L - 1)$-multiple packings
$C_n \subseteq \mathbb{R}^{n+1}$ with finite ball rate
$R_{\mathrm{ball}}(C_n) = r_n \in \mathbb{R}$, the occupied-space density satisfies
$\Delta(C_n) = (\delta_n : \mathrm{EReal})$ with
$$\delta_n \sim_{n \to \infty} r_n + \frac{1}{2}\ln(2\pi\mathrm{e}N).$$ -/
theorem isEquivalent_spaceFractionDensity {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L)
    (C : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hC : ∀ n : ℕ, IsMultiplePacking (n + 1) N L (C n))
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, ballPackingRate (n + 1) (C n) = (r n : EReal)) :
    ∃ δ : ℕ → ℝ, (∀ n : ℕ, spaceFractionDensity (n + 1) N (C n) = (δ n : EReal)) ∧
      δ ~[atTop] fun n ↦ r n + 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N) := by
  obtain ⟨ε, htend_ε, hdiff⟩ := exists_tendsto_zero_spaceFractionDensity_diff hN hL
  let δ : ℕ → ℝ := fun n ↦ Classical.choose (hdiff n (C n) (r n) (hC n) (hr n))
  have hδ_spec : ∀ n : ℕ, spaceFractionDensity (n + 1) N (C n) = (δ n : EReal) ∧
      |δ n - (r n + 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N))| ≤ ε n :=
    fun n ↦ Classical.choose_spec (hdiff n (C n) (r n) (hC n) (hr n))
  refine ⟨δ, fun n ↦ (hδ_spec n).1, ?_⟩
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let gap : ℝ := 2⁻¹ * Real.log ((L : ℝ) / ((L : ℝ) - 1))
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    refine mul_pos (by norm_num) (Real.log_pos ?_)
    rw [one_lt_div hL1_pos]
    linarith
  have hlimsup_le := limsup_ballPackingRate_le_eliasBassalygo hN hL C hC
  have hlim_lt : limsup (fun n : ℕ ↦ ballPackingRate (n + 1) (C n)) atTop <
      ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) + gap / 2 : ℝ) :
        EReal) := by
    refine hlimsup_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hev_lt : ∀ᶠ n : ℕ in atTop, ballPackingRate (n + 1) (C n) <
      ((2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) + gap / 2 : ℝ) :
        EReal) :=
    eventually_lt_of_limsup_lt hlim_lt (by isBoundedDefault)
  let g : ℕ → ℝ := fun n ↦ r n + 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N)
  have hev_g_neg : ∀ᶠ n : ℕ in atTop, g n ≤ -(gap / 2) := by
    filter_upwards [hev_lt] with n hn
    rw [hr n, EReal.coe_lt_coe_iff] at hn
    have hlog_id : 2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) +
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N) = -gap := by
      have hpos1 : 0 < (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) := by positivity
      have hpos2 : 0 < 2 * Real.pi * Real.exp 1 * N := by positivity
      have hprod : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) *
          (2 * Real.pi * Real.exp 1 * N) = ((L : ℝ) / ((L : ℝ) - 1))⁻¹ := by
        field_simp [Real.pi_pos.ne', hN.ne', hL_pos.ne', hL1_pos.ne']
      calc 2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) +
            2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N)
        _ = 2⁻¹ * (Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) +
              Real.log (2 * Real.pi * Real.exp 1 * N)) := by ring
        _ = 2⁻¹ * Real.log (((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) *
              (2 * Real.pi * Real.exp 1 * N)) := by rw [← Real.log_mul hpos1.ne' hpos2.ne']
        _ = 2⁻¹ * Real.log (((L : ℝ) / ((L : ℝ) - 1))⁻¹) := by rw [hprod]
        _ = -gap := by rw [Real.log_inv]; dsimp only [gap]; ring
    dsimp only [g]
    linarith
  have ho : (fun n ↦ δ n - g n) =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev_eps : ∀ᶠ n : ℕ in atTop, ε n ≤ c * (gap / 2) := by
      have h1 := (tendsto_order.mp htend_ε).2 (c * (gap / 2)) (by positivity)
      exact h1.mono fun n hn ↦ hn.le
    filter_upwards [hev_g_neg, hev_eps] with n hgn heps
    have hnorm_diff : ‖δ n - g n‖ ≤ ε n := by
      simpa [Real.norm_eq_abs, g] using (hδ_spec n).2
    have hnorm_g : gap / 2 ≤ ‖g n‖ := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    calc ‖δ n - g n‖ ≤ ε n := hnorm_diff
      _ ≤ c * (gap / 2) := heps
      _ ≤ c * ‖g n‖ := mul_le_mul_of_nonneg_left hnorm_g hc.le
  exact ho.isEquivalent

end EliasBassalygo

/-! ### 5. Exponential List-Size Lower Bound Above Capacity -/

section LargeListConverse

/-- **Theorem , item (2):**
For every $N > 0$ and $\varepsilon > 0$, there exists $n_0 \in \mathbb{N}$ such that for all
$n \ge n_0$, $L \ge 2$, and every $(N, L - 1)$-multiple packing
$\mathcal{C} \subseteq \mathbb{R}^n$ satisfying
$R(\mathcal{C}) \ge \frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N} + \varepsilon$, the list size
satisfies $L \ge \exp(n \varepsilon / 2)$. -/
theorem exists_exp_le_listSize_of_cubePackingRate_ge {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ {L : ℕ}, 2 ≤ L →
      ∀ {C : Set (EuclideanSpace ℝ (Fin n))}, IsMultiplePacking n N L C →
        (((2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) + ε : ℝ)) : EReal) ≤
          cubePackingRate n C →
        Real.exp ((n : ℝ) * ε / 2) ≤ (L : ℝ) := by
  have hlim_neg : Tendsto (fun m : ℕ ↦ -(((m + 1 : ℝ))⁻¹ *
      Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
        (Real.sqrt ((m + 1 : ℝ) * N)))).toReal))
      atTop (𝓝 (2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)))) := by
    have ht := (tendsto_inv_nat_mul_log_volume_closedBall hN).neg
    have hlim_eq : -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N)) =
        2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) := by
      rw [← neg_mul, one_div, Real.log_inv]
      ring
    rwa [hlim_eq] at ht
  have hev : ∀ᶠ m : ℕ in atTop, -(((m + 1 : ℝ))⁻¹ *
      Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
        (Real.sqrt ((m + 1 : ℝ) * N)))).toReal) ≤
      2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) + ε / 2 :=
    ((tendsto_order.mp hlim_neg).2 _ (by linarith)).mono fun m hm ↦ hm.le
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  refine ⟨m₀ + 1, fun n hn L hL C hC hrate ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hL1_pos : 0 < L - 1 := by omega
  have hr₀ : 0 < Real.sqrt (n * N) := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn_pos) hN)
  have hcb := cubePackingRate_le_of_forall_encard_closedBall_le hn_pos hr₀ hL1_pos
    (fun z ↦ isMultiplePacking_iff.mp hC z)
  have hle_real : 2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) + ε ≤
      (n : ℝ)⁻¹ * Real.log (((L - 1 : ℕ) : ℝ) /
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * N)))).toReal) :=
    EReal.coe_le_coe_iff.mp (hrate.trans hcb)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have hVpos : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Real.sqrt (n * N)))).toReal :=
    ENNReal.toReal_pos
      ((isOpen_ball.measure_pos volume (nonempty_ball.mpr hr₀)).trans_le
        (measure_mono ball_subset_closedBall)).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hm_ge : m₀ ≤ n - 1 := by omega
  have hm_spec := hm₀ (n - 1) hm_ge
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_eq
  have hvol_ub : -((n : ℝ)⁻¹ * Real.log
      (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * N)))).toReal) ≤
      2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) + ε / 2 := by
    rw [hn_eq] at hm_spec
    simpa [hn_cast] using hm_spec
  have hL1_real_pos : (0 : ℝ) < (L - 1 : ℕ) := Nat.cast_pos.mpr hL1_pos
  have hsplit : (n : ℝ)⁻¹ * Real.log (((L - 1 : ℕ) : ℝ) /
      (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * N)))).toReal) =
      (n : ℝ)⁻¹ * Real.log ((L - 1 : ℕ) : ℝ) -
        (n : ℝ)⁻¹ * Real.log
          (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * N)))).toReal := by
    rw [Real.log_div hL1_real_pos.ne' hVpos.ne']
    ring
  rw [hsplit] at hle_real
  have hlogL1 : (n : ℝ) * ε / 2 ≤ Real.log ((L - 1 : ℕ) : ℝ) := by
    have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have h1 : ε / 2 ≤ (n : ℝ)⁻¹ * Real.log ((L - 1 : ℕ) : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn_r_pos.le
    rw [mul_inv_cancel_left₀ hn_r_pos.ne'] at h2
    linarith
  have hexp_le : Real.exp ((n : ℝ) * ε / 2) ≤ ((L - 1 : ℕ) : ℝ) := by
    calc Real.exp ((n : ℝ) * ε / 2)
      _ ≤ Real.exp (Real.log ((L - 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hlogL1
      _ = ((L - 1 : ℕ) : ℝ) := Real.exp_log hL1_real_pos
  have hL1_le_L : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
  exact hexp_le.trans hL1_le_L

end LargeListConverse

end Papers.arxiv_2211_04407
