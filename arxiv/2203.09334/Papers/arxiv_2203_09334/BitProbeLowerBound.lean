module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09334.SumsetIndependence
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Space Lower Bound for Non-Adaptive $2$-Bit-Probe $3\mathrm{SUM}$-Indexing (Theorem 5)

This module formalizes Section 5 (`bitprobe.tex:1-36`) of Eldon Chung and Kasper Green Larsen,
*Stronger 3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`), proving Theorem 5
(, `intro.tex:78-81`) strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Exhaustive classification of `2`-bit Boolean functions (`bitprobe.tex:18-24`)**: every
   function `f : Bool → Bool → Bool` is either 1-cell dependent (covering both Constant and Copy
   types), AND-type (`∃ a₀ b₀ out₀, ∀ a b, f a b = out₀ ↔ (a = a₀ ∧ b = b₀)`), or XOR-type
   (`∃ c, ∀ a b, f a b = ((a != b) != c)`).
2. **Copy-type and parallel-edge bounds via Lemma 3 (`bitprobe.tex:25-27`)**: under `3 ≤ n` and
   `2 * n ^ 2 ≤ |G|`, at most `1` query can depend on any single cell (`≤ S` 1-cell queries in
   total) and at most `2` queries can probe the same unordered pair `{u, v}` of distinct cells.
3. **Short monochromatic cycle contradiction via Lemma 4 (`bitprobe.tex:29-36`)**: if
   `S < |G| / 25`, either the AND-type or XOR-type simple graph `H` on `Fin S` has `> 6 * S` edges
   (average degree `d > 12 > 2`), so Lemma 4 (`girth_bound_of_two_lt_averageDegree`) yields a
   simple cycle of length `3 ≤ r ≤ log₂ |G| + 3 ≤ n`. On an AND-type cycle, conditioning on the
   unique input pair of the first edge leaves `r - 2` cell bits to realize `2 ^ (r - 1)` profiles;
   on an XOR-type cycle, summing answers in `ZMod 2` around the cycle cancels all vertex bits and
   forces a constant parity, contradicting `exists_threeSumInput_profile_eq`.

## Main results

* `Papers.arxiv_2203_09334.twoBitProbe_threeSum_linear_space_lower_bound`: Theorem 5
  (, `intro.tex:78-81`, `bitprobe.tex:10-36`), establishing
  `(1 / 25) * |G| ≤ S` whenever `2 * n ^ 2 ≤ |G|` and `Real.logb 2 |G| + 3 ≤ n`.
* `Papers.arxiv_2203_09334.exists_twoBitProbe_threeSum_witness`: non-degenerate intended-domain
  joint-hypothesis witness at `n = 12`, `G = ZMod 288`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_09334

open PaperLib PaperLib.CellProbe

/-! ### 1. Exhaustive Classification of Two-Bit Boolean Decoders -/

section TwoBitClassification

private def IsOneCellFunc (f : Bool → Bool → Bool) : Prop :=
  (∀ a b, f a b = f a false) ∨ (∀ a b, f a b = f false b)

private def IsAndTypeFunc (f : Bool → Bool → Bool) : Prop :=
  ∃ a₀ b₀ out₀ : Bool, ∀ a b : Bool, f a b = out₀ ↔ (a = a₀ ∧ b = b₀)

private def IsXorTypeFunc (f : Bool → Bool → Bool) : Prop :=
  ∃ c : Bool, ∀ a b : Bool, f a b = ((a != b) != c)

private lemma twoBitFunc_trichotomy (f : Bool → Bool → Bool) :
    IsOneCellFunc f ∨ IsAndTypeFunc f ∨ IsXorTypeFunc f := by
  have hdec : ∀ b₀₀ b₀₁ b₁₀ b₁₁ : Bool,
      let g : Bool → Bool → Bool := fun a b ↦
        match a, b with
        | false, false => b₀₀
        | false, true => b₀₁
        | true, false => b₁₀
        | true, true => b₁₁
      ((∀ a b, g a b = g a false) ∨ (∀ a b, g a b = g false b)) ∨
        (∃ a₀ b₀ out₀ : Bool, ∀ a b : Bool, g a b = out₀ ↔ (a = a₀ ∧ b = b₀)) ∨
        (∃ c : Bool, ∀ a b : Bool, g a b = ((a != b) != c)) := by
    decide
  have hfg : f = fun a b ↦
      match a, b with
      | false, false => f false false
      | false, true => f false true
      | true, false => f true false
      | true, true => f true true := by
    funext a b; cases a <;> cases b <;> rfl
  have h := hdec (f false false) (f false true) (f true false) (f true true)
  rwa [← hfg] at h

private def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private lemma boolToZMod2_bne (a b : Bool) :
    boolToZMod2 (a != b) = boolToZMod2 a + boolToZMod2 b := by
  revert a b; decide

private lemma zmod2_add_self (u : ZMod 2) : u + u = 0 := by
  fin_cases u <;> decide

private lemma boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b; revert a b; decide

end TwoBitClassification

/-! ### 2. Normalizing a `2`-Bit-Probe Non-Adaptive Scheme -/

section NormalizedQueries

private structure NormalizedQuery (S : ℕ) where
  u : Fin S
  v : Fin S
  hne : u ≠ v
  eval : Bool → Bool → Bool

private lemma exists_normalizedQuery {Input Query : Type*} {S : ℕ} (hS : 2 ≤ S)
    (D : NonAdaptiveScheme Input Query Bool S 1 2) (q : Query) :
    ∃ nq : NormalizedQuery S,
      (∀ c ∈ D.probeCells q, c = nq.u ∨ c = nq.v) ∧
      ∀ x : Input, D.ans x q = nq.eval (D.preprocess x nq.u 0) (D.preprocess x nq.v 0) := by
  classical
  have hcard := D.card_probeCells_le q
  have hex_pair : ∃ u v : Fin S, u ≠ v ∧ ∀ c ∈ D.probeCells q, c = u ∨ c = v := by
    rcases (by omega : (D.probeCells q).card = 0 ∨ (D.probeCells q).card = 1 ∨
        (D.probeCells q).card = 2) with h0 | h1 | h2
    · have hemp : D.probeCells q = ∅ := Finset.card_eq_zero.mp h0
      exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ne_of_apply_ne Fin.val (by norm_num),
        fun _ hc ↦ by simp [hemp] at hc⟩
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      let v : Fin S := if u.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have huv : u ≠ v := by
        intro heq
        have hv := congrArg Fin.val heq
        by_cases hu0 : u.1 = 0 <;> simp [v, hu0] at hv
      exact ⟨u, v, huv, fun c hc ↦ Or.inl (Finset.mem_singleton.mp (hu ▸ hc))⟩
    · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h2
      refine ⟨u, v, huv, fun c hc ↦ ?_⟩
      rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hc
      exact hc
  obtain ⟨u, v, huv, hcov⟩ := hex_pair
  let evalFn : Bool → Bool → Bool := fun bu bv ↦
    D.decode q fun c ↦ fun _ ↦ if c.1 = u then bu else bv
  refine ⟨⟨u, v, huv, evalFn⟩, hcov, fun x ↦ ?_⟩
  rw [NonAdaptiveScheme.ans_apply]
  dsimp only [evalFn]
  congr 1
  funext c j
  have hj0 : j = 0 := Fin.eq_zero j
  subst hj0
  rcases hcov c.1 c.2 with hcu | hcv
  · simp [hcu]
  · simp [hcv, huv.symm]

private lemma walk_adj_getVert_succ {V : Type*} {H : _root_.SimpleGraph V} :
    ∀ {a b : V} (p : H.Walk a b) {k : ℕ}, k < p.length →
      H.Adj (p.getVert k) (p.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons hadj _, 0, _ => by simpa using hadj
  | _, _, .cons _ p, k + 1, hk => by
      simp only [_root_.SimpleGraph.Walk.length_cons] at hk
      simpa using walk_adj_getVert_succ p (by omega)

end NormalizedQueries

/-! ### 3. Proof of Theorem 5 (, `bitprobe.tex:10-36`) -/

section BitProbeTheorem

/-- **Theorem 5 (, `intro.tex:78-81`, `bitprobe.tex:10-36`)**: any
non-adaptive `(S, 1, 2)`-cell-probe scheme solving `threeSumIndexing G n` over a finite abelian
group `G` with `2 * n ^ 2 ≤ |G|` and `Real.logb 2 |G| + 3 ≤ n` satisfies `(1 / 25) * |G| ≤ S`. -/
theorem twoBitProbe_threeSum_linear_space_lower_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n S : ℕ}
    (hG : 2 * n ^ 2 ≤ Fintype.card G)
    (hn_log : Real.logb 2 (Fintype.card G : ℝ) + 3 ≤ (n : ℝ))
    {D : NonAdaptiveScheme (ThreeSumInput G n) G Bool S 1 2}
    (hSolves : D.Solves (threeSumIndexing G n)) :
    (1 / 25 : ℝ) * (Fintype.card G : ℝ) ≤ (S : ℝ) := by
  classical
  have hG_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card G : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hG_pos)
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hG18 : 18 ≤ Fintype.card G := by nlinarith
  -- Step 1: Rule out `S < 2` by global profile counting on a 3-element subset of `G`.
  have hS2 : 2 ≤ S := by
    by_contra hlt2
    obtain ⟨Q₃, _, hQ₃_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset G)) (by simp; omega : 3 ≤ (Finset.univ : Finset G).card)
    have hprof_eq := card_restrictedProfiles_threeSumIndexing_eq hG (hQ₃_card.trans_le hn3)
    have hprof_le := D.toStaticScheme.card_answerProfiles_le
      (D.solves_toStaticScheme_iff.mpr hSolves) Finset.univ Q₃
    rw [hprof_eq, hQ₃_card, Nat.mul_one] at hprof_le
    have : 2 ^ S ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Choose normalized 2-bit queries `(u_z, v_z, eval_z)` for all `z ∈ G`.
  let nq : G → NormalizedQuery S :=
    fun z ↦ Classical.choose (exists_normalizedQuery hS2 D z)
  have hnq_ans : ∀ (x : ThreeSumInput G n) (z : G),
      threeSumIndexing G n x z =
        (nq z).eval (D.preprocess x (nq z).u 0) (D.preprocess x (nq z).v 0) := by
    intro x z
    rw [← NonAdaptiveScheme.solves_iff.mp hSolves x z]
    exact (Classical.choose_spec (exists_normalizedQuery hS2 D z)).2 x
  -- Step 2: Bound 1-cell-dependent (Constant + Copy) queries by `≤ S` (`bitprobe.tex:25, 27`).
  let OneCellSet : Finset G := Finset.univ.filter fun z ↦ IsOneCellFunc (nq z).eval
  have hOneCell_le_S : OneCellSet.card ≤ S := by
    let singleCell : G → Fin S := fun z ↦
      if ∀ a b, (nq z).eval a b = (nq z).eval a false then (nq z).u else (nq z).v
    have hdep : ∀ z ∈ OneCellSet, ∃ g : Bool → Bool, ∀ x : ThreeSumInput G n,
        threeSumIndexing G n x z = g (D.preprocess x (singleCell z) 0) := by
      intro z hz
      have hone : IsOneCellFunc (nq z).eval := (Finset.mem_filter.mp hz).2
      by_cases hleft : ∀ a b, (nq z).eval a b = (nq z).eval a false
      · refine ⟨fun a ↦ (nq z).eval a false, fun x ↦ ?_⟩
        have hcell_z : singleCell z = (nq z).u := ite_eq_left hleft
        rw [hcell_z, hnq_ans x z, hleft]
      · rcases hone with h₁ | hright
        · exact False.elim (hleft h₁)
        · refine ⟨fun b ↦ (nq z).eval false b, fun x ↦ ?_⟩
          have hcell_z : singleCell z = (nq z).v := ite_eq_right hleft
          rw [hcell_z, hnq_ans x z, hright]
    have hinj : Set.InjOn singleCell (OneCellSet : Set G) := by
      intro z₁ hz₁ z₂ hz₂ hcell
      by_contra hne
      obtain ⟨g₁, hg₁⟩ := hdep z₁ hz₁
      obtain ⟨g₂, hg₂⟩ := hdep z₂ hz₂
      let Q₂ : Finset G := {z₁, z₂}
      have hQ₂_card : Q₂.card = 2 := Finset.card_pair hne
      have hprof_eq := card_restrictedProfiles_threeSumIndexing_eq hG
        (hQ₂_card.trans_le (by omega : 2 ≤ n))
      let bitToProf : Bool → (Q₂ → Bool) :=
        fun b q ↦ if q.1 = z₁ then g₁ b else g₂ b
      have himg_sub : (Finset.univ.image fun (x : ThreeSumInput G n) (q : Q₂) ↦
          threeSumIndexing G n x q.1) ⊆ Finset.univ.image bitToProf := by
        intro prof hprof
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hprof
        refine Finset.mem_image.mpr ⟨D.preprocess x (singleCell z₁) 0, Finset.mem_univ _, ?_⟩
        funext ⟨q, hq⟩
        have hq_or : q = z₁ ∨ q = z₂ := by simpa [Q₂] using hq
        rcases hq_or with rfl | rfl
        · simp [bitToProf, hg₁ x]
        · simp only [bitToProf, Ne.symm hne, ↓reduceIte]
          rw [hg₂ x, hcell]
      have hcard_le : (Finset.univ.image bitToProf).card ≤ 2 :=
        Finset.card_image_le.trans (by simp)
      have h4_le_2 : 2 ^ 2 ≤ 2 := by
        calc 2 ^ 2 = 2 ^ Q₂.card := by rw [hQ₂_card]
          _ = _ := hprof_eq.symm
          _ ≤ (Finset.univ.image bitToProf).card := Finset.card_le_card himg_sub
          _ ≤ 2 := hcard_le
      omega
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin S))
  -- Step 3: Bound parallel-edge multiplicity by `≤ 2` (`bitprobe.tex:25`).
  let queryEdge : G → Sym2 (Fin S) := fun z ↦ s((nq z).u, (nq z).v)
  have hedge_mult_le2 : ∀ (C : Finset G) (e : Sym2 (Fin S)),
      (C.filter fun z ↦ queryEdge z = e).card ≤ 2 := by
    intro C e
    by_contra hgt2
    push Not at hgt2
    obtain ⟨Q₃, hQ₃_sub, hQ₃_card⟩ := Finset.exists_subset_card_eq hgt2
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < Q₃.card)
    have hz₀_e : queryEdge z₀ = e := (Finset.mem_filter.mp (hQ₃_sub hz₀)).2
    let C₀ : Finset (Fin S) := {(nq z₀).u, (nq z₀).v}
    have hC₀_card : C₀.card = 2 := Finset.card_pair (nq z₀).hne
    have hQ₃_prof := card_restrictedProfiles_threeSumIndexing_eq hG (hQ₃_card.trans_le hn3)
    let evalTwo : (C₀ → Bool) → (Q₃ → Bool) := fun μ q ↦
      have hq_e : s((nq q.1).u, (nq q.1).v) = s((nq z₀).u, (nq z₀).v) :=
        ((Finset.mem_filter.mp (hQ₃_sub q.2)).2).trans hz₀_e.symm
      have hu_mem : (nq q.1).u ∈ C₀ := by
        rcases Sym2.eq_iff.mp hq_e with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [C₀, h1]
      have hv_mem : (nq q.1).v ∈ C₀ := by
        rcases Sym2.eq_iff.mp hq_e with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [C₀, h2]
      (nq q.1).eval (μ ⟨(nq q.1).u, hu_mem⟩) (μ ⟨(nq q.1).v, hv_mem⟩)
    have himg_sub : (Finset.univ.image fun (x : ThreeSumInput G n) (q : Q₃) ↦
        threeSumIndexing G n x q.1) ⊆ Finset.univ.image evalTwo := by
      intro prof hprof
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hprof
      refine Finset.mem_image.mpr ⟨fun c ↦ D.preprocess x c.1 0, Finset.mem_univ _, ?_⟩
      funext q
      exact (hnq_ans x q.1).symm
    have hcard_evalTwo : (Finset.univ.image evalTwo).card ≤ 4 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hC₀_card]
      norm_num
    have h8_le_4 : 2 ^ 3 ≤ 4 := by
      calc 2 ^ 3 = 2 ^ Q₃.card := by rw [hQ₃_card]
        _ = _ := hQ₃_prof.symm
        _ ≤ (Finset.univ.image evalTwo).card := Finset.card_le_card himg_sub
        _ ≤ 4 := hcard_evalTwo
    omega
  -- Step 4: Assume for contradiction `S < |G| / 25`, i.e., `25 * S < |G|`.
  by_contra hS_small
  push Not at hS_small
  have h25S_lt : 25 * S < Fintype.card G := by
    have : 25 * (S : ℝ) < (Fintype.card G : ℝ) := by linarith
    exact_mod_cast this
  let AndSet : Finset G := Finset.univ.filter fun z ↦ IsAndTypeFunc (nq z).eval
  let XorSet : Finset G := Finset.univ.filter fun z ↦ IsXorTypeFunc (nq z).eval
  have huniv_cov : (Finset.univ : Finset G) ⊆ (OneCellSet ∪ AndSet) ∪ XorSet := by
    intro z _
    rcases twoBitFunc_trichotomy (nq z).eval with h1 | h2 | h3
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h3⟩)
  have hcard_sum : Fintype.card G ≤ OneCellSet.card + AndSet.card + XorSet.card := by
    calc
      Fintype.card G = (Finset.univ : Finset G).card := Finset.card_univ.symm
      _ ≤ ((OneCellSet ∪ AndSet) ∪ XorSet).card := Finset.card_le_card huniv_cov
      _ ≤ (OneCellSet ∪ AndSet).card + XorSet.card := Finset.card_union_le _ _
      _ ≤ OneCellSet.card + AndSet.card + XorSet.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hor_12S : 12 * S < AndSet.card ∨ 12 * S < XorSet.card := by omega
  -- Shared short-cycle extractor for any query class `C` with `12 * S < C.card`.
  have hex_cycle : ∀ C : Finset G, 12 * S < C.card →
      ∃ (r : ℕ) (vtx : Fin r → Fin S) (y : Fin r → G),
        3 ≤ r ∧ r ≤ n ∧ Function.Injective vtx ∧ Function.Injective y ∧
        (∀ i : Fin r, y i ∈ C) ∧
        (∀ i : Fin r,
          queryEdge (y i) =
            s(vtx i, vtx ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) := by
    intro C hC_gt
    let E_set : Finset (Sym2 (Fin S)) := C.image queryEdge
    have hC_fib : C.card ≤ 2 * E_set.card := by
      have hcard_one : C.card = ∑ _z ∈ C, 1 := by simp
      rw [hcard_one, ← Finset.sum_fiberwise_of_maps_to (g := queryEdge) (t := E_set)
        (fun z hz ↦ Finset.mem_image_of_mem queryEdge hz) (f := fun _ ↦ 1)]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      calc
        (∑ e ∈ E_set, (C.filter fun z ↦ queryEdge z = e).card)
          ≤ ∑ _e ∈ E_set, 2 := Finset.sum_le_sum fun e _ ↦ hedge_mult_le2 C e
        _ = 2 * E_set.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h6S_lt : 6 * S < E_set.card := by omega
    let H : _root_.SimpleGraph (Fin S) :=
      { Adj := fun a b ↦ s(a, b) ∈ E_set
        symm := ⟨fun a b h ↦ by rwa [Sym2.eq_swap]⟩
        loopless := ⟨fun a ha ↦ by
          obtain ⟨z, _, heq⟩ := Finset.mem_image.mp ha
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact (nq z).hne (h1.trans h2.symm)⟩ }
    have hH_edges : E_set ⊆ H.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ a b => exact H.mem_edgeFinset.mpr he
    have hH_card_gt : 6 * S < H.edgeFinset.card :=
      h6S_lt.trans_le (Finset.card_le_card hH_edges)
    have : Nonempty (Fin S) := ⟨⟨0, by omega⟩⟩
    have hH_avg_gt12 : 12 < H.averageDegree := by
      have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
      have h2e := H.averageDegree_mul_card_eq_two_mul_card_edgeFinset
      rw [Fintype.card_fin] at h2e
      have hgt_R : 12 * (S : ℝ) < 2 * (H.edgeFinset.card : ℝ) := by
        have : 6 * (S : ℝ) < (H.edgeFinset.card : ℝ) := by exact_mod_cast hH_card_gt
        linarith
      nlinarith
    have hgirth_bound := girth_bound_of_two_lt_averageDegree (G := H) (by linarith)
    rw [Fintype.card_fin] at hgirth_bound
    have hnot_acyc : ¬ H.IsAcyclic :=
      PaperLib.SimpleGraph.not_isAcyclic_of_two_lt_averageDegree (by linarith)
    obtain ⟨v₀, w, hw, hlen_eq⟩ := H.exists_girth_eq_length.mpr hnot_acyc
    let r : ℕ := H.girth
    have hr3 : 3 ≤ r := by
      have := hw.three_le_length
      dsimp [r]
      omega
    -- Bound `r ≤ n` from `2 * (d - 2) ^ (r / 2 - 2) ≤ S < |G|`.
    have hr_le_n : r ≤ n := by
      by_cases hr4 : r = 3
      · omega
      · have hr_ge4 : 4 ≤ r := by omega
        have hexp_nn : 0 ≤ (r : ℝ) / 2 - 2 := by
          have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge4
          linarith
        have h4_rpow : 2 * (4 : ℝ) ^ ((r : ℝ) / 2 - 2) ≤ (S : ℝ) := by
          have hbase : (4 : ℝ) ^ ((r : ℝ) / 2 - 2) ≤
              (H.averageDegree - 2) ^ ((r : ℝ) / 2 - 2) :=
            Real.rpow_le_rpow (by norm_num) (by linarith) hexp_nn
          linarith [hgirth_bound]
        have h2_pow : (2 : ℝ) ^ ((r : ℝ) - 3) = 2 * (4 : ℝ) ^ ((r : ℝ) / 2 - 2) := by
          have h4_eq : (4 : ℝ) ^ ((r : ℝ) / 2 - 2) = (2 : ℝ) ^ ((r : ℝ) - 4) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h4_eq, show (2 : ℝ) * (2 : ℝ) ^ ((r : ℝ) - 4) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((r : ℝ) - 4) by rw [Real.rpow_one],
            ← Real.rpow_add (by norm_num)]
          congr 1; ring
        have hS_lt_G : (S : ℝ) < (Fintype.card G : ℝ) := by
          have : S < Fintype.card G := by omega
          exact_mod_cast this
        have h2_le_G : (2 : ℝ) ^ ((r : ℝ) - 3) ≤ (Fintype.card G : ℝ) := by linarith
        have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2_le_G
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog_le
        have hr_R : (r : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast hr_R
    let vtx : Fin r → Fin S := fun i ↦ w.getVert i.1
    have hvtx_inj : Function.Injective vtx := by
      intro i j hij
      refine Fin.ext (hw.getVert_injOn' ?_ ?_ hij)
      · simp only [Set.mem_ofPred_eq, ← hlen_eq]; omega
      · simp only [Set.mem_ofPred_eq, ← hlen_eq]; omega
    have hadj_i : ∀ i : Fin r,
        s(vtx i, vtx ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) ∈ E_set := by
      intro i
      have hi_len : i.1 < w.length := hlen_eq ▸ i.2
      have hadj_raw : H.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) :=
        walk_adj_getVert_succ w hi_len
      have hnext_eq : vtx ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ = w.getVert (i.1 + 1) := by
        dsimp [vtx]
        by_cases hlt : i.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt]
        · have hi1_eq : i.1 + 1 = r := by omega
          rw [hi1_eq, Nat.mod_self, _root_.SimpleGraph.Walk.getVert_zero,
            show r = w.length from hlen_eq, _root_.SimpleGraph.Walk.getVert_length]
      rw [← hnext_eq] at hadj_raw
      exact hadj_raw
    let y : Fin r → G := fun i ↦ Classical.choose (Finset.mem_image.mp (hadj_i i))
    have hy_mem : ∀ i : Fin r, y i ∈ C :=
      fun i ↦ (Classical.choose_spec (Finset.mem_image.mp (hadj_i i))).1
    have hy_edge : ∀ i : Fin r,
        queryEdge (y i) = s(vtx i, vtx ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) :=
      fun i ↦ (Classical.choose_spec (Finset.mem_image.mp (hadj_i i))).2
    have hy_inj : Function.Injective y := by
      intro i j hij
      have hedge_eq : s(vtx i, vtx ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) =
          s(vtx j, vtx ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
        rw [← hy_edge i, ← hy_edge j, hij]
      rcases Sym2.eq_iff.mp hedge_eq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hvtx_inj h1
      · exfalso
        have hij1 : i.1 = (j.1 + 1) % r := congrArg Fin.val (hvtx_inj h1)
        have hij2 : (i.1 + 1) % r = j.1 := congrArg Fin.val (hvtx_inj h2)
        have hi_lt : i.1 < r := i.2
        have hj_lt : j.1 < r := j.2
        by_cases hi1 : i.1 + 1 < r <;> by_cases hj1 : j.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hj1] at hij1
          rw [Nat.mod_eq_of_lt hi1] at hij2
          omega
        · have hjr : j.1 + 1 = r := by omega
          rw [hjr, Nat.mod_self] at hij1
          rw [Nat.mod_eq_of_lt hi1] at hij2
          omega
        · have hir : i.1 + 1 = r := by omega
          rw [Nat.mod_eq_of_lt hj1] at hij1
          rw [hir, Nat.mod_self] at hij2
          omega
        · have hjr : j.1 + 1 = r := by omega
          rw [hjr, Nat.mod_self] at hij1
          omega
    exact ⟨r, vtx, y, hr3, hr_le_n, hvtx_inj, hy_inj, hy_mem, hy_edge⟩
  -- Step 5: Derive a contradiction in whichever of `AndSet` or `XorSet` has `> 12 * S` queries.
  rcases hor_12S with hAnd_gt | hXor_gt
  · -- AND-type cycle contradiction (`bitprobe.tex:31-32`).
    obtain ⟨r, vtx, y, hr3, hr_le_n, hvtx_inj, hy_inj, hy_and, hy_edge⟩ :=
      hex_cycle AndSet hAnd_gt
    let idx0 : Fin r := ⟨0, by omega⟩
    let idx1 : Fin r := ⟨1, by omega⟩
    have hy0_and : IsAndTypeFunc (nq (y idx0)).eval := (Finset.mem_filter.mp (hy_and idx0)).2
    obtain ⟨a₀, b₀, out₀, huniq0⟩ := hy0_and
    -- Orient `(a₀, b₀)` onto `(vtx idx0, vtx idx1)`.
    have hedge0 : s((nq (y idx0)).u, (nq (y idx0)).v) = s(vtx idx0, vtx idx1) := by
      have h0 := hy_edge idx0
      dsimp only [queryEdge] at h0
      have hidx1 :
          (⟨(idx0.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt idx0.2)⟩ : Fin r) = idx1 :=
        Fin.ext (by dsimp [idx0, idx1]; exact Nat.mod_eq_of_lt (by omega))
      rwa [hidx1] at h0
    let bit0 : Bool := if (nq (y idx0)).u = vtx idx0 then a₀ else b₀
    let bit1 : Bool := if (nq (y idx0)).u = vtx idx0 then b₀ else a₀
    have hfix_endpoints : ∀ x : ThreeSumInput G n,
        threeSumIndexing G n x (y idx0) = out₀ →
        D.preprocess x (vtx idx0) 0 = bit0 ∧ D.preprocess x (vtx idx1) 0 = bit1 := by
      intro x hans0
      rw [hnq_ans x (y idx0), huniq0] at hans0
      rcases Sym2.eq_iff.mp hedge0 with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · rw [hu0, hv1] at hans0
        simp only [bit0, bit1, hu0, ↓reduceIte]
        exact hans0
      · rw [hu1, hv0] at hans0
        have hne10 : vtx idx1 ≠ vtx idx0 := fun h ↦ by
          have := congrArg Fin.val (hvtx_inj h)
          simp [idx0, idx1] at this
        simp only [bit0, bit1, hu1, hne10, ↓reduceIte]
        exact ⟨hans0.2, hans0.1⟩
    -- All `r - 1` remaining queries `y (k + 1)` depend only on `(bit0, bit1)` and `r - 2` cells.
    let Q_cyc : Finset G := Finset.univ.image y
    have hQ_cyc_card : Q_cyc.card = r := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    let RemCells : Fin (r - 2) → Fin S := fun j ↦ vtx ⟨j.1 + 2, by omega⟩
    -- Every vertex `vtx i` is either `vtx idx0`, `vtx idx1`, or `RemCells ⟨i - 2, _⟩`.
    let readVtx : (Fin (r - 2) → Bool) → Fin r → Bool := fun ρ i ↦
      if i.1 = 0 then bit0
      else if i.1 = 1 then bit1
      else ρ ⟨i.1 - 2, by omega⟩
    have hreadVtx_eq : ∀ x : ThreeSumInput G n,
        threeSumIndexing G n x (y idx0) = out₀ →
        ∀ i : Fin r,
          D.preprocess x (vtx i) 0 = readVtx (fun j ↦ D.preprocess x (RemCells j) 0) i := by
      intro x hans0 i
      obtain ⟨hb0, hb1⟩ := hfix_endpoints x hans0
      dsimp [readVtx, RemCells]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = idx0 := Fin.ext hi0
        simp only [hi0, ↓reduceIte]
        rw [hi_eq, hb0]
      · by_cases hi1 : i.1 = 1
        · have hi_eq : i = idx1 := Fin.ext hi1
          simp only [hi1, one_ne_zero, ↓reduceIte]
          rw [hi_eq, hb1]
        · simp only [hi0, hi1, ↓reduceIte]
          congr 2
          exact Fin.ext (by dsimp only; omega)
    let decodeRem : (Fin (r - 2) → Bool) → (Fin (r - 1) → Bool) := fun ρ k ↦
      let i : Fin r := ⟨k.1 + 1, by omega⟩
      let i_next : Fin r := ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      let bu := if (nq (y i)).u = vtx i then readVtx ρ i else readVtx ρ i_next
      let bv := if (nq (y i)).v = vtx i then readVtx ρ i else readVtx ρ i_next
      (nq (y i)).eval bu bv
    -- Realize all `2 ^ (r - 1)` profiles on `RemQueries` while fixing `y idx0 ↦ out₀`.
    have hsurj : ∀ target : Fin (r - 1) → Bool,
        ∃ ρ : Fin (r - 2) → Bool, decodeRem ρ = target := by
      intro target
      have hmin_lt : ∀ m : ℕ, min m (r - 2) < r - 1 := fun m ↦
        lt_of_le_of_lt (min_le_right _ _) (by omega)
      let fullAssign : Q_cyc → Bool := fun q ↦
        let i : Fin r := Classical.choose (Finset.mem_image.mp q.2)
        if i.1 = 0 then out₀ else target ⟨min (i.1 - 1) (r - 2), hmin_lt (i.1 - 1)⟩
      obtain ⟨x, hx⟩ := exists_threeSumInput_profile_eq hG (hQ_cyc_card.trans_le hr_le_n) fullAssign
      have hy_val : ∀ i : Fin r,
          threeSumIndexing G n x (y i) =
            (if i.1 = 0 then out₀ else target ⟨min (i.1 - 1) (r - 2), hmin_lt (i.1 - 1)⟩) := by
        intro i
        have hmem : y i ∈ Q_cyc := Finset.mem_image_of_mem y (Finset.mem_univ i)
        have hxi := hx ⟨y i, hmem⟩
        dsimp [fullAssign] at hxi
        have hchoose_eq : Classical.choose (Finset.mem_image.mp hmem) = i :=
          hy_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        rwa [hchoose_eq] at hxi
      have hans0 : threeSumIndexing G n x (y idx0) = out₀ := by
        simpa [idx0] using hy_val idx0
      refine ⟨fun j ↦ D.preprocess x (RemCells j) 0, funext fun k ↦ ?_⟩
      let i : Fin r := ⟨k.1 + 1, by omega⟩
      let i_next : Fin r := ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      have htarget_k : threeSumIndexing G n x (y i) = target k := by
        have hval_i := hy_val i
        have hne0 : i.1 ≠ 0 := by dsimp [i]; omega
        have hk_sub : (⟨min (i.1 - 1) (r - 2), hmin_lt (i.1 - 1)⟩ : Fin (r - 1)) = k :=
          Fin.ext (by have := k.2; dsimp [i]; omega)
        simp only [hne0, ↓reduceIte, hk_sub] at hval_i
        exact hval_i
      rw [← htarget_k, hnq_ans x (y i)]
      change (nq (y i)).eval
          (if (nq (y i)).u = vtx i then
            readVtx (fun j ↦ D.preprocess x (RemCells j) 0) i
          else readVtx (fun j ↦ D.preprocess x (RemCells j) 0) i_next)
          (if (nq (y i)).v = vtx i then
            readVtx (fun j ↦ D.preprocess x (RemCells j) 0) i
          else readVtx (fun j ↦ D.preprocess x (RemCells j) 0) i_next) =
        (nq (y i)).eval (D.preprocess x (nq (y i)).u 0) (D.preprocess x (nq (y i)).v 0)
      have hedge_i : s((nq (y i)).u, (nq (y i)).v) = s(vtx i, vtx i_next) := hy_edge i
      have hread_i := hreadVtx_eq x hans0 i
      have hread_next := hreadVtx_eq x hans0 i_next
      have hnext_ne_i : vtx i_next ≠ vtx i := by
        intro h
        have hval := congrArg Fin.val (hvtx_inj h)
        have hi_lt : i.1 < r := i.2
        dsimp only [i_next] at hval
        by_cases hlt : i.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have hi_eq : i.1 + 1 = r := by omega
          rw [hi_eq, Nat.mod_self] at hval; omega
      rcases Sym2.eq_iff.mp hedge_i with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ <;>
        simp only [hu_eq, hv_eq, ↓reduceIte, hnext_ne_i, hread_i, hread_next]
    have hcard_lt : Fintype.card (Fin (r - 1) → Bool) ≤ Fintype.card (Fin (r - 2) → Bool) := by
      have himg_univ : (Finset.univ.image decodeRem) = Finset.univ := by
        ext target
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hsurj target
      have hle := Finset.card_image_le (f := decodeRem) (s := Finset.univ)
      rwa [himg_univ, Finset.card_univ, Finset.card_univ] at hle
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin] at hcard_lt
    have hpow_lt : 2 ^ (r - 2) < 2 ^ (r - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · -- XOR-type cycle contradiction (`bitprobe.tex:34-35`).
    obtain ⟨r, vtx, y, hr3, hr_le_n, hvtx_inj, hy_inj, hy_xor, hy_edge⟩ :=
      hex_cycle XorSet hXor_gt
    let nextEquiv : Fin r ≃ Fin r :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
        invFun := fun i ↦ ⟨(i.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i ↦ Fin.ext <| by
          dsimp only
          by_cases h : i.1 + 1 < r
          · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + r - 1 = i.1 + r by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have hi : i.1 = r - 1 := by omega
            rw [hi, show r - 1 + 1 = r by omega, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (by omega)]
        right_inv := fun i ↦ Fin.ext <| by
          dsimp only
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r),
              show r - 1 + 1 = r by omega, Nat.mod_self]
          · have hi_lt : i.1 < r := i.2
            have hlt : i.1 + r - 1 = (i.1 - 1) + r := by omega
            have hmod1 : (i.1 - 1) % r = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hlt, Nat.add_mod_right, hmod1, show i.1 - 1 + 1 = i.1 by omega,
              Nat.mod_eq_of_lt hi_lt] }
    let c_bit : Fin r → Bool := fun i ↦
      Classical.choose ((Finset.mem_filter.mp (hy_xor i)).2)
    have hc_spec : ∀ (i : Fin r) (a b : Bool),
        (nq (y i)).eval a b = ((a != b) != c_bit i) :=
      fun i ↦ Classical.choose_spec ((Finset.mem_filter.mp (hy_xor i)).2)
    -- Every input `x` produces the same `ZMod 2` cycle parity `C_par = ∑ i, boolToZMod2 (c_bit i)`.
    let C_par : ZMod 2 := ∑ i : Fin r, boolToZMod2 (c_bit i)
    have hcycle_parity : ∀ x : ThreeSumInput G n,
        (∑ i : Fin r, boolToZMod2 (threeSumIndexing G n x (y i))) = C_par := by
      intro x
      have hterm : ∀ i : Fin r,
          boolToZMod2 (threeSumIndexing G n x (y i)) =
            (boolToZMod2 (D.preprocess x (vtx i) 0) +
              boolToZMod2 (D.preprocess x (vtx (nextEquiv i)) 0)) +
              boolToZMod2 (c_bit i) := by
        intro i
        rw [hnq_ans x (y i), hc_spec i, boolToZMod2_bne, boolToZMod2_bne]
        have hedge_i : s((nq (y i)).u, (nq (y i)).v) = s(vtx i, vtx (nextEquiv i)) := hy_edge i
        rcases Sym2.eq_iff.mp hedge_i with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]
        · rw [hu, hv, add_comm (boolToZMod2 (D.preprocess x (vtx (nextEquiv i)) 0))]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hshift :
          (∑ i : Fin r, boolToZMod2 (D.preprocess x (vtx (nextEquiv i)) 0)) =
            ∑ i : Fin r, boolToZMod2 (D.preprocess x (vtx i) 0) :=
        nextEquiv.sum_comp fun i ↦ boolToZMod2 (D.preprocess x (vtx i) 0)
      rw [hshift, zmod2_add_self, zero_add]
    -- Realize a profile on `Q_cyc` with `y 0 ↦ true` and `y i ↦ false` (`i ≠ 0`) AND `y 0 ↦ false`:
    -- their parities differ by `1 ≠ 0` in `ZMod 2`, contradicting `hcycle_parity`!
    let Q_cyc : Finset G := Finset.univ.image y
    have hQ_cyc_card : Q_cyc.card = r := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨x₀, hx₀⟩ := exists_threeSumInput_profile_eq hG (hQ_cyc_card.trans_le hr_le_n)
      (fun _ ↦ false)
    let idx0 : Fin r := ⟨0, by omega⟩
    obtain ⟨x₁, hx₁⟩ := exists_threeSumInput_profile_eq hG (hQ_cyc_card.trans_le hr_le_n)
      (fun q ↦ decide (q.1 = y idx0))
    have hsum0 : (∑ i : Fin r, boolToZMod2 (threeSumIndexing G n x₀ (y i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmem : y i ∈ Q_cyc := Finset.mem_image_of_mem y (Finset.mem_univ i)
      rw [hx₀ ⟨y i, hmem⟩]
      rfl
    have hsum1 : (∑ i : Fin r, boolToZMod2 (threeSumIndexing G n x₁ (y i))) = 1 := by
      rw [Fintype.sum_eq_single idx0]
      · have hmem0 : y idx0 ∈ Q_cyc := Finset.mem_image_of_mem y (Finset.mem_univ idx0)
        rw [hx₁ ⟨y idx0, hmem0⟩]
        simp [boolToZMod2]
      · intro i hi
        have hmem : y i ∈ Q_cyc := Finset.mem_image_of_mem y (Finset.mem_univ i)
        have hne : y i ≠ y idx0 := fun h ↦ hi (hy_inj h)
        rw [hx₁ ⟨y i, hmem⟩]
        simp [hne, boolToZMod2]
    have h01 : (0 : ZMod 2) = 1 :=
      hsum0.symm.trans ((hcycle_parity x₀).trans ((hcycle_parity x₁).symm.trans hsum1))
    exact zero_ne_one h01

/-- **Joint Non-Vacuity Witness for Theorem 5**: on the non-degenerate
group `G = ZMod 288` at set size `n = 12` (`2 * 12 ^ 2 = 288 = |G|`,
`log₂ 288 + 3 < 9 + 3 = 12 = n`), the `(288, 1, 2)` indicator-table scheme satisfies all
hypotheses of `twoBitProbe_threeSum_linear_space_lower_bound`. -/
theorem exists_twoBitProbe_threeSum_witness :
    ∃ (n S : ℕ) (D : NonAdaptiveScheme (ThreeSumInput (ZMod 288) n) (ZMod 288) Bool S 1 2),
      2 * n ^ 2 ≤ Fintype.card (ZMod 288) ∧
        Real.logb 2 (Fintype.card (ZMod 288) : ℝ) + 3 ≤ (n : ℝ) ∧
        D.Solves (threeSumIndexing (ZMod 288) n) := by
  let e : ZMod 288 ≃ Fin 288 := (ZMod.finEquiv 288).toEquiv.symm
  let D : NonAdaptiveScheme (ThreeSumInput (ZMod 288) 12) (ZMod 288) Bool 288 1 2 :=
    NonAdaptiveScheme.ofTuple
      (fun x i _ ↦ threeSumIndexing (ZMod 288) 12 x (e.symm i))
      (fun z _ ↦ e z)
      (fun _ ρ ↦ ρ 0 0)
  refine ⟨12, 288, D, ?_, ?_, ?_⟩
  · rw [ZMod.card]; norm_num
  · rw [ZMod.card]
    have hlt : (288 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hlt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    norm_num at hle ⊢
    linarith
  · rw [NonAdaptiveScheme.solves_iff]; intro x z; simp [D]

end BitProbeTheorem

end Papers.arxiv_2203_09334
