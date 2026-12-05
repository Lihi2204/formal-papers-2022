module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04216.AlmostTreeUpper
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Decision-Tree, Adversary, and Yao Query Lower-Bound Machinery

This module establishes the general information-theoretic and adversary lower-bound tools used to
prove the Almost-Tree Lower Bound Theorem (`main.tex:915-921`) of Afshar and Goodrich
(`arXiv:2208.04216`), together with the degree-`2` sharpness remark.

## Main definitions

- `expectedQueriesENN`: expected sequential path-query cost of a randomized algorithm in `ℝ≥0∞`.

## Main results

- `kraft_freeM`, `avg_countQueries_ge_log2_of_kraft`: Kraft–Jensen decision-tree lower bound.
- `avg_countQueries_ge_of_unique_witness`: adversary single-query distinguishing lower bound.
- `yao_quad_mc`, `yao_kraft_mc`: Monte Carlo (`Pr ≥ 3/4`) Yao minimax lower bounds in `ℝ≥0∞`.
- `degree_two_almostTree_crossEdge_leaves`: sharpness remark explaining why `d ≥ 3` is required
  for the `Ω(n h)` cross-edge lower bound.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

/-! ## Section 1: Decision-Tree, Kraft–Jensen, Adversary, and Yao Lower Bounds -/

section QueryLowerBoundMachinery

variable {V : Type}

/-- Expected number of path queries made by a randomized sequential algorithm `alg` on digraph `G`,
valued in `ℝ≥0∞`. -/
@[expose] noncomputable def expectedQueriesENN (G : Digraph V)
    (alg : PMF (Cslib.FreeM (PathQuery V) (Digraph V))) : ℝ≥0∞ :=
  ∑' prog, alg prog * (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ≥0∞)

/-- Expected query cost of a deterministic program (`PMF.pure prog`) equals its exact query count.
-/
theorem expectedQueriesENN_pure (G : Digraph V)
    (prog : Cslib.FreeM (PathQuery V) (Digraph V)) :
    expectedQueriesENN G (PMF.pure prog) =
      ENNReal.ofReal (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ) := by
  unfold expectedQueriesENN
  rw [tsum_eq_single prog (fun p hp => by simp [PMF.pure_apply, hp])]
  simp [ENNReal.ofReal_natCast]

/-- **Kraft inequality for sequential path-query decision trees (`Cslib.FreeM`)**: if `prog`
distinguishes every pair of distinct digraphs in `F`, then `∑ G ∈ F, 2^(-countQueries G prog) ≤ 1`.
-/
theorem kraft_freeM {α : Type} (prog : Cslib.FreeM (PathQuery V) α) (F : Finset (Digraph V))
    (hinj : ∀ G₁ ∈ F, ∀ G₂ ∈ F,
      Cslib.FreeM.eval (pathOracle G₁) prog = Cslib.FreeM.eval (pathOracle G₂) prog → G₁ = G₂) :
    ∑ G ∈ F, (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G) prog : ℤ)) ≤ 1 := by
  classical
  induction prog generalizing F with
  | pure a =>
    have hcard : F.card ≤ 1 := Finset.card_le_one.mpr fun G₁ h₁ G₂ h₂ => hinj G₁ h₁ G₂ h₂ rfl
    have hsum : ∑ G ∈ F, (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G) (pure a) : ℤ)) =
        (F.card : ℝ) := by
      simp
    rw [hsum]
    exact_mod_cast hcard
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      let Ft := F.filter fun G => pathQuery G u v = true
      let Ff := F.filter fun G => pathQuery G u v = false
      have hpart : F = Ft ∪ Ff := by
        ext G
        simp only [Ft, Ff, Finset.mem_union, Finset.mem_filter]
        cases pathQuery G u v <;> simp
      have hdisj : Disjoint Ft Ff := by
        rw [Finset.disjoint_left]
        intro G ht hf
        have h1 := (Finset.mem_filter.mp ht).2
        have h2 := (Finset.mem_filter.mp hf).2
        rw [h1] at h2; cases h2
      have hinj_b : ∀ (b : Bool),
          ∀ G₁ ∈ F.filter (fun G => pathQuery G u v = b),
          ∀ G₂ ∈ F.filter (fun G => pathQuery G u v = b),
            Cslib.FreeM.eval (pathOracle G₁) (cont b) =
              Cslib.FreeM.eval (pathOracle G₂) (cont b) → G₁ = G₂ := by
        intro b G₁ h₁ G₂ h₂ heq
        rcases Finset.mem_filter.mp h₁ with ⟨h₁F, h₁b⟩
        rcases Finset.mem_filter.mp h₂ with ⟨h₂F, h₂b⟩
        refine hinj G₁ h₁F G₂ h₂F ?_
        change Cslib.FreeM.eval (pathOracle G₁) (cont (pathQuery G₁ u v)) =
          Cslib.FreeM.eval (pathOracle G₂) (cont (pathQuery G₂ u v))
        rw [h₁b, h₂b]
        exact heq
      have hstep : ∀ (b : Bool) (G : Digraph V), pathQuery G u v = b →
          (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G)
              ((Cslib.FreeM.lift (.ask u v)).bind cont) : ℤ)) =
            (1 / 2 : ℝ) *
              (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G) (cont b) : ℤ)) := by
        intro b G hb
        have hc : Cslib.FreeM.countQueries (pathOracle G)
            ((Cslib.FreeM.lift (.ask u v)).bind cont) =
            1 + Cslib.FreeM.countQueries (pathOracle G) (cont b) := by
          change 1 + Cslib.FreeM.countQueries (pathOracle G) (cont (pathQuery G u v)) = _
          rw [hb]
        rw [hc, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [hpart, Finset.sum_union hdisj]
      have hsum_t : ∑ G ∈ Ft, (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G)
            ((Cslib.FreeM.lift (.ask u v)).bind cont) : ℤ)) =
          (1 / 2 : ℝ) * ∑ G ∈ Ft,
            (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G) (cont true) : ℤ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun G hG => hstep true G (Finset.mem_filter.mp hG).2
      have hsum_f : ∑ G ∈ Ff, (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G)
            ((Cslib.FreeM.lift (.ask u v)).bind cont) : ℤ)) =
          (1 / 2 : ℝ) * ∑ G ∈ Ff,
            (2 : ℝ) ^ (-(Cslib.FreeM.countQueries (pathOracle G) (cont false) : ℤ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun G hG => hstep false G (Finset.mem_filter.mp hG).2
      rw [hsum_t, hsum_f]
      have iht := ih true Ft (hinj_b true)
      have ihf := ih false Ff (hinj_b false)
      linarith

/-- **Kraft–Jensen average-depth lower bound**: any `c : α → ℕ` on a nonempty finset `F` with
`∑ x ∈ F, 2^(-c x) ≤ 1` satisfies `|F| * (log |F| / log 2) ≤ ∑ x ∈ F, c x`. -/
theorem avg_countQueries_ge_log2_of_kraft {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {c : α → ℕ} (hkraft : ∑ x ∈ F, (2 : ℝ) ^ (-(c x : ℤ)) ≤ 1) :
    (F.card : ℝ) * (Real.log (F.card : ℝ) / Real.log 2) ≤ ∑ x ∈ F, (c x : ℝ) := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set μ : ℝ := (∑ x ∈ F, (c x : ℝ)) / (F.card : ℝ)
  have hterm : ∀ x ∈ F, 1 + (μ - (c x : ℝ)) * Real.log 2 ≤
      Real.exp (μ * Real.log 2) * (2 : ℝ) ^ (-(c x : ℤ)) := by
    intro x _
    have h1 := Real.add_one_le_exp ((μ - (c x : ℝ)) * Real.log 2)
    have hpow : Real.exp (-(c x : ℝ) * Real.log 2) = (2 : ℝ) ^ (-(c x : ℤ)) := by
      rw [← Real.rpow_intCast (2 : ℝ) (-(c x : ℤ)),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hmul : Real.exp ((μ - (c x : ℝ)) * Real.log 2) =
        Real.exp (μ * Real.log 2) * (2 : ℝ) ^ (-(c x : ℤ)) := by
      rw [← hpow, ← Real.exp_add]; congr 1; ring
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  have hlhs : ∑ x ∈ F, (1 + (μ - (c x : ℝ)) * Real.log 2) = (F.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hμ : (F.card : ℝ) * μ = ∑ x ∈ F, (c x : ℝ) := mul_div_cancel₀ _ hcard_pos.ne'
    rw [hμ]; ring
  have hrhs : ∑ x ∈ F, Real.exp (μ * Real.log 2) * (2 : ℝ) ^ (-(c x : ℤ)) ≤
      Real.exp (μ * Real.log 2) := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hkraft (Real.exp_pos _).le).trans (by rw [mul_one])
  have hexp_ge : (F.card : ℝ) ≤ Real.exp (μ * Real.log 2) := by linarith
  have hlog_le : Real.log (F.card : ℝ) ≤ μ * Real.log 2 := by
    have := Real.log_le_log hcard_pos hexp_ge
    rwa [Real.log_exp] at this
  have hdiv : Real.log (F.card : ℝ) / Real.log 2 ≤ μ := (div_le_iff₀ hlog2_pos).mpr hlog_le
  have hmul := mul_le_mul_of_nonneg_left hdiv hcard_pos.le
  rwa [mul_div_cancel₀ _ hcard_pos.ne'] at hmul

/-- Sequence of vertex pairs queried by `prog` when run against digraph `G`. -/
private noncomputable def queryTrace {α : Type} (G : Digraph V) :
    Cslib.FreeM (PathQuery V) α → List (V × V)
  | .pure _ => []
  | .liftBind (.ask u v) cont => (u, v) :: queryTrace G (cont (pathQuery G u v))

private theorem queryTrace_pure {α : Type} (G : Digraph V) (a : α) :
    queryTrace G (pure a) = [] := rfl

private theorem queryTrace_lift_bind {α : Type} (G : Digraph V) (u v : V)
    (cont : Bool → Cslib.FreeM (PathQuery V) α) :
    queryTrace G ((Cslib.FreeM.lift (.ask u v)).bind cont) =
      (u, v) :: queryTrace G (cont (pathQuery G u v)) := rfl

private theorem eval_eq_of_oracle_agree_on_trace {α : Type} (G₀ G₁ : Digraph V)
    (prog : Cslib.FreeM (PathQuery V) α)
    (hagree : ∀ p ∈ queryTrace G₀ prog, pathQuery G₁ p.1 p.2 = pathQuery G₀ p.1 p.2) :
    Cslib.FreeM.eval (pathOracle G₁) prog = Cslib.FreeM.eval (pathOracle G₀) prog := by
  induction prog with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      rw [queryTrace_lift_bind] at hagree
      have hhead : pathQuery G₁ u v = pathQuery G₀ u v := hagree (u, v) List.mem_cons_self
      change Cslib.FreeM.eval (pathOracle G₁) (cont (pathQuery G₁ u v)) =
        Cslib.FreeM.eval (pathOracle G₀) (cont (pathQuery G₀ u v))
      rw [hhead]
      exact ih (pathQuery G₀ u v) fun p hp => hagree p (List.mem_cons_of_mem _ hp)

private theorem countQueries_ge_idxOf_of_agree_before [DecidableEq V] {α : Type}
    (G₀ G₁ : Digraph V) (p : V × V)
    (hagree : ∀ q : V × V, q ≠ p → pathQuery G₁ q.1 q.2 = pathQuery G₀ q.1 q.2)
    (prog : Cslib.FreeM (PathQuery V) α) (hmem : p ∈ queryTrace G₀ prog) :
    (queryTrace G₀ prog).idxOf p + 1 ≤ Cslib.FreeM.countQueries (pathOracle G₁) prog := by
  induction prog with
  | pure a => rw [queryTrace_pure] at hmem; simp at hmem
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      rw [queryTrace_lift_bind] at hmem ⊢
      have hc : Cslib.FreeM.countQueries (pathOracle G₁)
          ((Cslib.FreeM.lift (.ask u v)).bind cont) =
          1 + Cslib.FreeM.countQueries (pathOracle G₁) (cont (pathQuery G₁ u v)) := rfl
      rw [hc]
      by_cases hEq : (u, v) = p
      · subst hEq; simp
      · have hidx : ((u, v) :: queryTrace G₀ (cont (pathQuery G₀ u v))).idxOf p =
            (queryTrace G₀ (cont (pathQuery G₀ u v))).idxOf p + 1 := by
          simp [hEq]
        rw [hidx]
        have hq : pathQuery G₁ u v = pathQuery G₀ u v := hagree (u, v) hEq
        have hmem' : p ∈ queryTrace G₀ (cont (pathQuery G₀ u v)) :=
          (List.mem_cons.mp hmem).resolve_left (Ne.symm hEq)
        rw [hq]
        have hrec := ih (pathQuery G₀ u v) hmem'
        omega

/-- Sum of `x + 1` over any finite set `S : Finset ℕ` is at least `|S| * (|S| + 1) / 2`. -/
private theorem sum_succ_ge_tri (S : Finset ℕ) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, (x + 1) := by
  induction h : S.card generalizing S with
  | zero => simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm : m ∈ S := Finset.max'_mem S hne
    have hm_ge : k ≤ m := by
      have hsub : S ⊆ Finset.range (m + 1) := fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, h] at hle
      omega
    have hcard_er : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hm, h]; simp
    have hrec := ih (S.erase m) hcard_er
    have hsum_er : ∑ x ∈ S, (x + 1) = (m + 1) + ∑ x ∈ S.erase m, (x + 1) :=
      (Finset.add_sum_erase S (fun x => x + 1) hm).symm
    rw [hsum_er]
    have hring : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

/-- **Adversary single-query distinguishing lower bound**: if every `G a` (`a ∈ I`) differs from a
base digraph `T₀` on at most one query pair `w a` (with `w` injective on `I`), and `prog` outputs
distinct answers on distinct `G a` (`a ∈ I`), then
`(|I| - 1) * |I| ≤ 2 * ∑ a ∈ I, countQueries (pathOracle (G a)) prog`. -/
theorem avg_countQueries_ge_of_unique_witness {ι : Type*}
    {α : Type} (T₀ : Digraph V) (I : Finset ι) (G : ι → Digraph V) (w : ι → V × V)
    (hw_inj : ∀ a ∈ I, ∀ b ∈ I, w a = w b → a = b)
    (hagree : ∀ a ∈ I, ∀ q : V × V, q ≠ w a → pathQuery (G a) q.1 q.2 = pathQuery T₀ q.1 q.2)
    (prog : Cslib.FreeM (PathQuery V) α)
    (hinj : ∀ a ∈ I, ∀ b ∈ I,
      Cslib.FreeM.eval (pathOracle (G a)) prog = Cslib.FreeM.eval (pathOracle (G b)) prog →
        a = b) :
    (I.card - 1) * I.card ≤ 2 * ∑ a ∈ I, Cslib.FreeM.countQueries (pathOracle (G a)) prog := by
  classical
  let L := queryTrace T₀ prog
  let Ihit := I.filter fun a => w a ∈ L
  have hmiss_le : (I \ Ihit).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have haI := (Finset.mem_sdiff.mp ha).1
    have hbI := (Finset.mem_sdiff.mp hb).1
    have ha_not : w a ∉ L := fun hmem =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨haI, hmem⟩)
    have hb_not : w b ∉ L := fun hmem =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbI, hmem⟩)
    have hea : Cslib.FreeM.eval (pathOracle (G a)) prog = Cslib.FreeM.eval (pathOracle T₀) prog :=
      eval_eq_of_oracle_agree_on_trace T₀ (G a) prog fun p hp =>
        hagree a haI p (fun hEq => ha_not (hEq ▸ hp))
    have heb : Cslib.FreeM.eval (pathOracle (G b)) prog = Cslib.FreeM.eval (pathOracle T₀) prog :=
      eval_eq_of_oracle_agree_on_trace T₀ (G b) prog fun p hp =>
        hagree b hbI p (fun hEq => hb_not (hEq ▸ hp))
    exact hinj a haI b hbI (hea.trans heb.symm)
  have hcard_hit : I.card - 1 ≤ Ihit.card := by
    have hsub : Ihit ⊆ I := Finset.filter_subset _ I
    have hsd := Finset.card_sdiff_of_subset hsub
    omega
  let f : ι → ℕ := fun a => L.idxOf (w a)
  have hf_inj : Set.InjOn f Ihit := by
    intro a ha b hb hEq
    rcases Finset.mem_filter.mp ha with ⟨haI, haL⟩
    rcases Finset.mem_filter.mp hb with ⟨hbI, hbL⟩
    have h1 : L[L.idxOf (w a)]'(List.idxOf_lt_length_of_mem haL) = w a := List.getElem_idxOf _
    have h2 : L[L.idxOf (w b)]'(List.idxOf_lt_length_of_mem hbL) = w b := List.getElem_idxOf _
    have hwEq : w a = w b := by
      rw [← h1, ← h2]
      simp only [f] at hEq
      congr 1
    exact hw_inj a haI b hbI hwEq
  have htri : Ihit.card * (Ihit.card + 1) ≤ 2 * ∑ a ∈ Ihit, (f a + 1) := by
    have hcard_im : (Ihit.image f).card = Ihit.card := Finset.card_image_of_injOn hf_inj
    have hsum_im : ∑ x ∈ Ihit.image f, (x + 1) = ∑ a ∈ Ihit, (f a + 1) :=
      Finset.sum_image hf_inj
    rw [← hcard_im, ← hsum_im]
    exact sum_succ_ge_tri (Ihit.image f)
  have hle_hit : ∑ a ∈ Ihit, (f a + 1) ≤
      ∑ a ∈ Ihit, Cslib.FreeM.countQueries (pathOracle (G a)) prog :=
    Finset.sum_le_sum fun a ha =>
      countQueries_ge_idxOf_of_agree_before T₀ (G a) (w a)
        (hagree a (Finset.mem_filter.mp ha).1) prog (Finset.mem_filter.mp ha).2
  have hle_all : ∑ a ∈ Ihit, Cslib.FreeM.countQueries (pathOracle (G a)) prog ≤
      ∑ a ∈ I, Cslib.FreeM.countQueries (pathOracle (G a)) prog :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ I)
  have hprod : (I.card - 1) * I.card ≤ Ihit.card * (Ihit.card + 1) := by
    by_cases h0 : I.card = 0
    · simp [h0]
    · exact Nat.mul_le_mul hcard_hit (by omega)
  omega

/-- Swap a finite sum and an `ℝ≥0∞`-valued `tsum`. -/
private theorem finset_sum_tsum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∑' a, f i a = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, ih, ← tsum_add]
    refine tsum_congr fun a => ?_
    rw [Finset.sum_insert hx]

/-- Strict finite-sum inequality in `ℝ≥0∞` against a constant upper bound `b`. -/
private theorem finset_sum_lt_const_ennreal {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ≥0∞} {b : ℝ≥0∞} (hlt : ∀ x ∈ s, f x < b) :
    ∑ x ∈ s, f x < (s.card : ℝ≥0∞) * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    by_cases hse : s.Nonempty
    · have h1 := hlt x (Finset.mem_insert_self x s)
      have h2 := ih hse fun y hy => hlt y (Finset.mem_insert_of_mem hy)
      have h3 := ENNReal.add_lt_add h1 h2
      simpa [add_comm] using h3
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      subst hs0
      simpa using hlt x (Finset.mem_insert_self x ∅)

/-- **Monte Carlo Yao lower bound for Family 1 (quadratic adversary lower bound)**:
if `alg` learns every `G ∈ F` with probability `≥ 3/4` and every `prog` satisfies
`(|S| - 1) * |S| ≤ 2 * ∑ G ∈ F, countQueries G prog` for every subset `S ⊆ F` on which `prog` is
exact, then for `|F| ≥ 16`, some `G ∈ F` has `expectedQueriesENN G alg ≥ (|F| : ℝ) / 4`. -/
theorem yao_quad_mc {F : Finset (Digraph V)} (hF16 : 16 ≤ F.card)
    (alg : PMF (Cslib.FreeM (PathQuery V) (Digraph V)))
    (hacc : ∀ G ∈ F, (3 / 4 : ℝ) ≤
      (alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G}).toReal)
    (hdet : ∀ (prog : Cslib.FreeM (PathQuery V) (Digraph V)) (S : Finset (Digraph V)),
      S ⊆ F → (∀ G ∈ S, Cslib.FreeM.eval (pathOracle G) prog = G) →
      (S.card - 1) * S.card ≤ 2 * ∑ G ∈ F, Cslib.FreeM.countQueries (pathOracle G) prog) :
    ∃ G ∈ F, ENNReal.ofReal ((F.card : ℝ) / 4) ≤ expectedQueriesENN G alg := by
  classical
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let M : ℝ := (F.card : ℝ)
  let t₀ : ℝ := (3 / 4 : ℝ) * M
  have hM16 : (16 : ℝ) ≤ M := show (16 : ℝ) ≤ (F.card : ℝ) by exact_mod_cast hF16
  have ht₀_ge : (12 : ℝ) ≤ t₀ := by simp only [t₀]; linarith
  have hsum_acc : ENNReal.ofReal t₀ ≤
      ∑' prog, alg prog * ((F.filter fun G =>
        Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) := by
    have h1 : ∀ G ∈ F, ENNReal.ofReal (3 / 4 : ℝ) ≤
        alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G} := by
      intro G hG
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hacc G hG)
    have hsum1 : ∑ G ∈ F, ENNReal.ofReal (3 / 4 : ℝ) ≤
        ∑ G ∈ F, alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G} :=
      Finset.sum_le_sum h1
    have hlhs : ∑ _G ∈ F, ENNReal.ofReal (3 / 4 : ℝ) = ENNReal.ofReal t₀ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; simp only [t₀, M]; ring
    have hrhs : ∑ G ∈ F, alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G} =
        ∑' prog, alg prog * ((F.filter fun G =>
          Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) := by
      simp_rw [PMF.toOuterMeasure_apply]
      rw [finset_sum_tsum_ennreal]
      refine tsum_congr fun prog => ?_
      have hcard_eq : ((F.filter fun G =>
          Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) =
          ∑ G ∈ F, if Cslib.FreeM.eval (pathOracle G) prog = G then (1 : ℝ≥0∞) else 0 := by
        rw [Finset.sum_boole]
      rw [hcard_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases he : Cslib.FreeM.eval (pathOracle G) prog = G
      · rw [Set.indicator_of_mem he, ite_eq_left he, mul_one]
      · rw [Set.indicator_of_notMem he, ite_eq_right he, mul_zero]
    rw [← hlhs, ← hrhs]
    exact hsum1
  have hpt : ∀ prog : Cslib.FreeM (PathQuery V) (Digraph V),
      ENNReal.ofReal (2 * t₀ - 1) *
        ((F.filter fun G => Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) ≤
      (2 : ℝ≥0∞) * (∑ G ∈ F, (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ≥0∞)) +
        ENNReal.ofReal (t₀ ^ 2) := by
    intro prog
    set S := F.filter fun G => Cslib.FreeM.eval (pathOracle G) prog = G
    have hquad_R : (2 * t₀ - 1) * (S.card : ℝ) ≤
        ((2 * ∑ G ∈ F, Cslib.FreeM.countQueries (pathOracle G) prog : ℕ) : ℝ) + t₀ ^ 2 := by
      have hdetR : (((S.card - 1) * S.card : ℕ) : ℝ) ≤
          ((2 * ∑ G ∈ F, Cslib.FreeM.countQueries (pathOracle G) prog : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hdet prog S (Finset.filter_subset _ F)
          fun G hG => (Finset.mem_filter.mp hG).2)
      have hnat_sub : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤ (((S.card - 1) * S.card : ℕ) : ℝ) := by
        cases hS : S.card with
        | zero => simp
        | succ k => push_cast; ring_nf; exact le_refl _
      nlinarith [sq_nonneg ((S.card : ℝ) - t₀)]
    have hE := ENNReal.ofReal_le_ofReal hquad_R
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (sq_nonneg t₀), ENNReal.ofReal_natCast,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hE
    exact hE
  have hsum_all : ENNReal.ofReal (2 * t₀ - 1) * ENNReal.ofReal t₀ ≤
      (2 : ℝ≥0∞) * (∑ G ∈ F, expectedQueriesENN G alg) + ENNReal.ofReal (t₀ ^ 2) := by
    calc ENNReal.ofReal (2 * t₀ - 1) * ENNReal.ofReal t₀
        ≤ ENNReal.ofReal (2 * t₀ - 1) *
            ∑' prog, alg prog * ((F.filter fun G =>
              Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) := by gcongr
      _ = ∑' prog, alg prog * (ENNReal.ofReal (2 * t₀ - 1) *
            ((F.filter fun G => Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞)) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun prog => by ring
      _ ≤ ∑' prog, alg prog *
            ((2 : ℝ≥0∞) * (∑ G ∈ F, (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ≥0∞)) +
              ENNReal.ofReal (t₀ ^ 2)) :=
          tsum_le_tsum fun prog => by gcongr; exact hpt prog
      _ = (2 : ℝ≥0∞) * (∑ G ∈ F, expectedQueriesENN G alg) + ENNReal.ofReal (t₀ ^ 2) := by
          simp_rw [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, alg.tsum_coe, one_mul]
          congr 1
          simp_rw [expectedQueriesENN]
          rw [finset_sum_tsum_ennreal, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun prog => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun G _ => by ring
  by_contra hnone
  push Not at hnone
  have hsum_lt : ∑ G ∈ F, expectedQueriesENN G alg <
      (F.card : ℝ≥0∞) * ENNReal.ofReal (M / 4) :=
    finset_sum_lt_const_ennreal hFne hnone
  have hsum_eq : (F.card : ℝ≥0∞) * ENNReal.ofReal (M / 4) = ENNReal.ofReal (M * (M / 4)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum_eq] at hsum_lt
  have hne_top : (2 : ℝ≥0∞) * (∑ G ∈ F, expectedQueriesENN G alg) ≤
      ENNReal.ofReal (2 * (M * (M / 4))) := by
    calc (2 : ℝ≥0∞) * (∑ G ∈ F, expectedQueriesENN G alg)
        = ENNReal.ofReal 2 * (∑ G ∈ F, expectedQueriesENN G alg) := by norm_num
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (M * (M / 4)) := by gcongr
      _ = ENNReal.ofReal (2 * (M * (M / 4))) := (ENNReal.ofReal_mul (by norm_num)).symm
  have hcontra : ENNReal.ofReal ((2 * t₀ - 1) * t₀) ≤
      ENNReal.ofReal (2 * (M * (M / 4)) + t₀ ^ 2) := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add (by positivity) (sq_nonneg t₀)]
    exact hsum_all.trans (add_le_add_left hne_top _)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcontra
  simp only [t₀] at hreal
  nlinarith

/-- **Monte Carlo Yao lower bound for Family 2 (Kraft–Jensen information-theoretic lower bound)**:
if `alg` learns every `G ∈ F` with probability `≥ 3/4` and `|F| ≥ 16`, then some `G ∈ F` has
`expectedQueriesENN G alg ≥ (3 / 4) * log (3 * |F| / 4) / log 2`. -/
theorem yao_kraft_mc {F : Finset (Digraph V)} (hF16 : 16 ≤ F.card)
    (alg : PMF (Cslib.FreeM (PathQuery V) (Digraph V)))
    (hacc : ∀ G ∈ F, (3 / 4 : ℝ) ≤
      (alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G}).toReal) :
    ∃ G ∈ F, ENNReal.ofReal ((3 / 4 : ℝ) * Real.log ((3 / 4 : ℝ) * (F.card : ℝ)) / Real.log 2) ≤
      expectedQueriesENN G alg := by
  classical
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let N : ℝ := (F.card : ℝ)
  let t₀ : ℝ := (3 / 4 : ℝ) * N
  have hN16 : (16 : ℝ) ≤ N := show (16 : ℝ) ≤ (F.card : ℝ) by exact_mod_cast hF16
  have ht₀_ge : (12 : ℝ) ≤ t₀ := by simp only [t₀]; linarith
  have hlogt₀_pos : 0 < Real.log t₀ := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_acc : ENNReal.ofReal t₀ ≤
      ∑' prog, alg prog * ((F.filter fun G =>
        Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) := by
    have h1 : ∀ G ∈ F, ENNReal.ofReal (3 / 4 : ℝ) ≤
        alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G} := by
      intro G hG
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hacc G hG)
    have hsum1 : ∑ G ∈ F, ENNReal.ofReal (3 / 4 : ℝ) ≤
        ∑ G ∈ F, alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G} :=
      Finset.sum_le_sum h1
    have hlhs : ∑ _G ∈ F, ENNReal.ofReal (3 / 4 : ℝ) = ENNReal.ofReal t₀ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; simp only [t₀, N]; ring
    have hrhs : ∑ G ∈ F, alg.toOuterMeasure {prog | Cslib.FreeM.eval (pathOracle G) prog = G} =
        ∑' prog, alg prog * ((F.filter fun G =>
          Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) := by
      simp_rw [PMF.toOuterMeasure_apply]
      rw [finset_sum_tsum_ennreal]
      refine tsum_congr fun prog => ?_
      have hcard_eq : ((F.filter fun G =>
          Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) =
          ∑ G ∈ F, if Cslib.FreeM.eval (pathOracle G) prog = G then (1 : ℝ≥0∞) else 0 := by
        rw [Finset.sum_boole]
      rw [hcard_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases he : Cslib.FreeM.eval (pathOracle G) prog = G
      · rw [Set.indicator_of_mem he, ite_eq_left he, mul_one]
      · rw [Set.indicator_of_notMem he, ite_eq_right he, mul_zero]
    rw [← hlhs, ← hrhs]
    exact hsum1
  have hpt : ∀ prog : Cslib.FreeM (PathQuery V) (Digraph V),
      ENNReal.ofReal (Real.log t₀ + 1) *
        ((F.filter fun G => Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.log 2) *
        (∑ G ∈ F, (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ≥0∞)) +
        ENNReal.ofReal t₀ := by
    intro prog
    set S := F.filter fun G => Cslib.FreeM.eval (pathOracle G) prog = G
    have htan_R : (Real.log t₀ + 1) * (S.card : ℝ) ≤
        Real.log 2 * ((∑ G ∈ F, Cslib.FreeM.countQueries (pathOracle G) prog : ℕ) : ℝ) + t₀ := by
      by_cases hS0 : S.card = 0
      · rw [hS0, Nat.cast_zero, mul_zero]; positivity
      · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
        have hinjS : ∀ G₁ ∈ S, ∀ G₂ ∈ S,
            Cslib.FreeM.eval (pathOracle G₁) prog = Cslib.FreeM.eval (pathOracle G₂) prog →
              G₁ = G₂ := by
          intro G₁ h₁ G₂ h₂ heq
          have e1 := (Finset.mem_filter.mp h₁).2
          have e2 := (Finset.mem_filter.mp h₂).2
          exact e1.symm.trans (heq.trans e2)
        have hkraft := avg_countQueries_ge_log2_of_kraft hSne (kraft_freeM prog S hinjS)
        have hSlog : (S.card : ℝ) * Real.log (S.card : ℝ) ≤
            Real.log 2 * ((∑ G ∈ F, Cslib.FreeM.countQueries (pathOracle G) prog : ℕ) : ℝ) := by
          have hsub : ∑ G ∈ S, (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ) ≤
              ∑ G ∈ F, (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F)
              (fun _ _ _ => Nat.cast_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left (hkraft.trans hsub) hlog2_pos.le
          have h2 : Real.log 2 * ((S.card : ℝ) * (Real.log (S.card : ℝ) / Real.log 2)) =
              (S.card : ℝ) * Real.log (S.card : ℝ) := by field_simp
          rw [h2, ← Nat.cast_sum] at h1
          exact h1
        have hexp := Real.add_one_le_exp (Real.log (t₀ / (S.card : ℝ)))
        rw [Real.exp_log (div_pos (by linarith) hSpos),
          Real.log_div (by linarith) hSpos.ne'] at hexp
        have hmul := mul_le_mul_of_nonneg_right hexp hSpos.le
        have hcancel : t₀ / (S.card : ℝ) * (S.card : ℝ) = t₀ := div_mul_cancel₀ _ hSpos.ne'
        linarith
    calc ENNReal.ofReal (Real.log t₀ + 1) * (S.card : ℝ≥0∞)
        = ENNReal.ofReal ((Real.log t₀ + 1) * (S.card : ℝ)) := by
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.log 2 *
            ((∑ G ∈ F, Cslib.FreeM.countQueries (pathOracle G) prog : ℕ) : ℝ) + t₀) :=
          ENNReal.ofReal_le_ofReal htan_R
      _ = ENNReal.ofReal (Real.log 2) *
            (∑ G ∈ F, (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ≥0∞)) +
            ENNReal.ofReal t₀ := by
          rw [ENNReal.ofReal_add (by positivity) (by linarith),
            ENNReal.ofReal_mul hlog2_pos.le, ENNReal.ofReal_natCast, Nat.cast_sum]
  have hsum_all : ENNReal.ofReal (Real.log t₀ + 1) * ENNReal.ofReal t₀ ≤
      ENNReal.ofReal (Real.log 2) * (∑ G ∈ F, expectedQueriesENN G alg) + ENNReal.ofReal t₀ := by
    calc ENNReal.ofReal (Real.log t₀ + 1) * ENNReal.ofReal t₀
        ≤ ENNReal.ofReal (Real.log t₀ + 1) *
            ∑' prog, alg prog * ((F.filter fun G =>
              Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞) := by gcongr
      _ = ∑' prog, alg prog * (ENNReal.ofReal (Real.log t₀ + 1) *
            ((F.filter fun G => Cslib.FreeM.eval (pathOracle G) prog = G).card : ℝ≥0∞)) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun prog => by ring
      _ ≤ ∑' prog, alg prog *
            (ENNReal.ofReal (Real.log 2) *
              (∑ G ∈ F, (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ≥0∞)) +
              ENNReal.ofReal t₀) :=
          tsum_le_tsum fun prog => by gcongr; exact hpt prog
      _ = ENNReal.ofReal (Real.log 2) * (∑ G ∈ F, expectedQueriesENN G alg) +
            ENNReal.ofReal t₀ := by
          simp_rw [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, alg.tsum_coe, one_mul]
          congr 1
          simp_rw [expectedQueriesENN]
          rw [finset_sum_tsum_ennreal, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun prog => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun G _ => by ring
  by_contra hnone
  push Not at hnone
  have hsum_lt : ∑ G ∈ F, expectedQueriesENN G alg <
      (F.card : ℝ≥0∞) * ENNReal.ofReal ((3 / 4 : ℝ) * Real.log t₀ / Real.log 2) :=
    finset_sum_lt_const_ennreal hFne hnone
  have hsum_eq : (F.card : ℝ≥0∞) * ENNReal.ofReal ((3 / 4 : ℝ) * Real.log t₀ / Real.log 2) =
      ENNReal.ofReal (t₀ * Real.log t₀ / Real.log 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; simp only [t₀, N]; ring
  rw [hsum_eq] at hsum_lt
  have hmul_lt : ENNReal.ofReal (Real.log 2) * (∑ G ∈ F, expectedQueriesENN G alg) <
      ENNReal.ofReal (t₀ * Real.log t₀) := by
    have h1 := ENNReal.mul_lt_mul_left
      (ENNReal.ofReal_pos.mpr hlog2_pos).ne' ENNReal.ofReal_ne_top hsum_lt
    rw [mul_comm _ (ENNReal.ofReal (Real.log 2)),
      mul_comm _ (ENNReal.ofReal (Real.log 2)), ← ENNReal.ofReal_mul hlog2_pos.le] at h1
    have hcancel : Real.log 2 * (t₀ * Real.log t₀ / Real.log 2) = t₀ * Real.log t₀ :=
      mul_div_cancel₀ _ hlog2_pos.ne'
    rwa [hcancel] at h1
  have hadd_lt : ENNReal.ofReal (Real.log 2) * (∑ G ∈ F, expectedQueriesENN G alg) +
      ENNReal.ofReal t₀ < ENNReal.ofReal ((Real.log t₀ + 1) * t₀) := by
    have h1 := ENNReal.add_lt_add_right (ENNReal.ofReal_ne_top (r := t₀)) hmul_lt
    rw [← ENNReal.ofReal_add (by positivity) (by linarith)] at h1
    convert h1 using 2; ring
  have hle_eq : ENNReal.ofReal (Real.log t₀ + 1) * ENNReal.ofReal t₀ =
      ENNReal.ofReal ((Real.log t₀ + 1) * t₀) :=
    (ENNReal.ofReal_mul (by linarith)).symm
  exact not_lt_of_ge (hle_eq ▸ hsum_all) hadd_lt

end QueryLowerBoundMachinery

/-! ## Section 2: Sharpness Remark for Degree `d = 2` -/

section DegreeTwoRemark

/-- **Degree-`2` sharpness remark**: in any `MaxDegreeLe G 2` almost-tree `G = T ⊔ singleEdge s t`
rooted at `r`, both endpoints `s` and `t` of the cross-edge must be leaves of `T` (vertices with
`outDegree T = 0`), and `T` has at most `2` leaves in total (so once `T` is learned, the cross-edge
can be identified in at most `2` queries rather than `Ω(n h)`). -/
theorem degree_two_almostTree_crossEdge_leaves {V : Type} [Fintype V]
    {G T : Digraph V} {r s t : V} (hG : IsAlmostTree G r) (hdeg : MaxDegreeLe G 2)
    (hT : IsArborescence T r) (hnot : ¬T.Adj s t) (hEq : G = T ⊔ singleEdge s t) :
    outDegree T s = 0 ∧ outDegree T t = 0 ∧
      (Finset.univ.filter fun v : V => outDegree T v = 0).card ≤ 2 := by
  classical
  have hstG : G.Adj s t := hEq ▸ Or.inr ⟨rfl, rfl⟩
  have hne_st : s ≠ t := fun h => hG.isDAG.not_adj_self s (h ▸ hstG)
  have htr_ne : t ≠ r := fun h => by
    have hrootG := (hG.isRootedDAG.root_unique r).mpr rfl
    exact hrootG s (h ▸ hstG)
  have hsr_ne : s ≠ r := by
    intro hsr
    subst hsr
    obtain ⟨p, hp, -⟩ := hT.unique_dipath t
    cases p with
    | nil => simp [Digraph.IsDipath] at hp
    | cons x xs =>
      have hxr : x = s := Option.some.inj hp.2.1
      subst x
      cases xs with
      | nil =>
        have hrt : s = t := Option.some.inj hp.2.2.1
        exact hne_st hrt
      | cons y ys =>
        have hry : T.Adj s y := (List.isChain_cons_cons.mp hp.2.2.2).1
        cases ys with
        | nil =>
          have hyt : y = t := Option.some.inj (by simpa using hp.2.2.1)
          exact hnot (hyt ▸ hry)
        | cons z zs =>
          have hpG : G.IsDipath s t (s :: y :: z :: zs) :=
            ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.imp fun _ _ h => hEq ▸ Or.inl h⟩
          exact hG.noTransitive s t ⟨hstG, s :: y :: z :: zs, hpG, by simp⟩
  have hinT_pos : ∀ v : V, v ≠ r → 1 ≤ inDegree T v := by
    intro v hv
    obtain ⟨u, huv, -⟩ := hT.existsUnique_parent hv
    exact Finset.card_pos.mpr ⟨u, mem_parents.mpr huv⟩
  have houtG_ge_s : outDegree T s + 1 ≤ outDegree G s := by
    rw [outDegree_eq_card_children (G := G)]
    have hsub : insert t (children T s) ⊆ children G s := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwT
      · exact mem_children.mpr hstG
      · exact mem_children.mpr (hEq ▸ Or.inl (mem_children.mp hwT))
    have ht_not : t ∉ children T s := fun h => hnot (mem_children.mp h)
    calc outDegree T s + 1 = (insert t (children T s)).card :=
          (Finset.card_insert_of_notMem ht_not).symm
      _ ≤ (children G s).card := Finset.card_le_card hsub
  have hinG_ge_s : inDegree T s ≤ inDegree G s :=
    Finset.card_le_card fun u hu => mem_parents.mpr (hEq ▸ Or.inl (mem_parents.mp hu))
  have hs_leaf : outDegree T s = 0 := by
    have h1 := hdeg s
    have h2 := hinT_pos s hsr_ne
    omega
  have hinG_ge_t : inDegree T t + 1 ≤ inDegree G t := by
    rw [inDegree_eq_card_parents (G := G)]
    have hsub : insert s (parents T t) ⊆ parents G t := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huT
      · exact mem_parents.mpr hstG
      · exact mem_parents.mpr (hEq ▸ Or.inl (mem_parents.mp huT))
    have hs_not : s ∉ parents T t := fun h => hnot (mem_parents.mp h)
    calc inDegree T t + 1 = (insert s (parents T t)).card :=
          (Finset.card_insert_of_notMem hs_not).symm
      _ ≤ (parents G t).card := Finset.card_le_card hsub
  have houtG_ge_t : outDegree T t ≤ outDegree G t :=
    Finset.card_le_card fun w hw => mem_children.mpr (hEq ▸ Or.inl (mem_children.mp hw))
  have ht_leaf : outDegree T t = 0 := by
    have h1 := hdeg t
    have h2 := hinT_pos t htr_ne
    omega
  have hdegT : ∀ v : V, inDegree T v + outDegree T v ≤ 2 := fun v => by
    have h1 := hdeg v
    have h2 : inDegree T v ≤ inDegree G v :=
      Finset.card_le_card fun u hu => mem_parents.mpr (hEq ▸ Or.inl (mem_parents.mp hu))
    have h3 : outDegree T v ≤ outDegree G v :=
      Finset.card_le_card fun w hw => mem_children.mpr (hEq ▸ Or.inl (mem_children.mp hw))
    omega
  have houtT_le : ∀ v : V, outDegree T v ≤ if v = r then 2 else 1 := by
    intro v
    by_cases hvr : v = r
    · simp only [hvr, ↓reduceIte]; have := hdegT r; omega
    · simp only [hvr, ↓reduceIte]; have := hdegT v; have := hinT_pos v hvr; omega
  have hsum_out : ∑ v ∈ (Finset.univ : Finset V), outDegree T v = Fintype.card V - 1 := by
    have hbi : ∑ v ∈ (Finset.univ : Finset V), outDegree T v =
        ∑ v ∈ (Finset.univ : Finset V), inDegree T v := by
      simp only [outDegree_eq_card_children, inDegree_eq_card_parents]
      have h1 : ∑ v ∈ (Finset.univ : Finset V), (children T v).card =
          (Finset.univ.filter fun p : V × V => T.Adj p.1 p.2).card := by
        have hEq1 : Finset.univ.filter (fun p : V × V => T.Adj p.1 p.2) =
            Finset.univ.biUnion fun u : V =>
              (children T u).map ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩ := by
          ext ⟨u, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map, mem_children]
          exact ⟨fun h => ⟨u, w, h, rfl⟩,
            fun ⟨a, b, hab, hEq⟩ => by rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hab⟩
        rw [hEq1, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun u _ => by rw [Finset.card_map]
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          obtain ⟨_, _, h1Eq⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, h2Eq⟩ := Finset.mem_map.mp h2
          exact hne ((Prod.mk.inj h1Eq).1.trans (Prod.mk.inj h2Eq).1.symm)
      have h2 : ∑ v ∈ (Finset.univ : Finset V), (parents T v).card =
          (Finset.univ.filter fun p : V × V => T.Adj p.1 p.2).card := by
        have hEq2 : Finset.univ.filter (fun p : V × V => T.Adj p.1 p.2) =
            Finset.univ.biUnion fun w : V =>
              (parents T w).map ⟨fun u => (u, w), fun _ _ h => (Prod.mk.inj h).1⟩ := by
          ext ⟨u, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map, mem_parents]
          exact ⟨fun h => ⟨w, u, h, rfl⟩,
            fun ⟨a, b, hab, hEq⟩ => by rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hab⟩
        rw [hEq2, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun w _ => by rw [Finset.card_map]
        · intro w₁ _ w₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          obtain ⟨_, _, h1Eq⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, h2Eq⟩ := Finset.mem_map.mp h2
          exact hne ((Prod.mk.inj h1Eq).2.trans (Prod.mk.inj h2Eq).2.symm)
      exact h1.trans h2.symm
    rw [hbi]
    have hin_eq : ∀ v : V, inDegree T v = if v = r then 0 else 1 := by
      intro v
      rw [inDegree_eq_card_parents]
      by_cases hvr : v = r
      · subst hvr
        simp only [↓reduceIte]
        have hem : parents T v = ∅ := by
          ext u; simp only [mem_parents, Finset.notMem_empty, iff_false]
          exact (hT.toIsRootedDAG.root_unique v).mpr rfl u
        simp [hem]
      · simp only [hvr, ↓reduceIte]
        obtain ⟨u, huv, hu_uniq⟩ := hT.existsUnique_parent hvr
        have hsing : parents T v = {u} := by
          ext x
          simp only [mem_parents, Finset.mem_singleton]
          exact ⟨fun hx => hu_uniq x hx, fun h => h ▸ huv⟩
        simp [hsing]
    simp_rw [hin_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun v : V => ¬v = r) = Finset.univ.erase r := by
      ext v; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  set L := Finset.univ.filter fun v : V => outDegree T v = 0
  have hsum_ub : ∑ v ∈ (Finset.univ : Finset V), outDegree T v ≤
      (Finset.univ \ L).card + 1 := by
    have hpart : ∑ v ∈ (Finset.univ : Finset V), outDegree T v =
        ∑ v ∈ Finset.univ \ L, outDegree T v := by
      rw [← Finset.sum_sdiff (Finset.subset_univ L)]
      have h0 : ∑ v ∈ L, outDegree T v = 0 :=
        Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
      rw [h0, add_zero]
    rw [hpart]
    calc ∑ v ∈ Finset.univ \ L, outDegree T v
        ≤ ∑ v ∈ Finset.univ \ L, (1 + if v = r then 1 else 0) :=
          Finset.sum_le_sum fun v _ => by
            have := houtT_le v; split_ifs at this ⊢ <;> omega
      _ = (Finset.univ \ L).card + ∑ v ∈ Finset.univ \ L, if v = r then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (Finset.univ \ L).card + 1 := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs <;> omega
  have hcard_sdiff : (Finset.univ \ L).card = Fintype.card V - L.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ]
  have hcard_L_le : L.card ≤ Fintype.card V := Finset.card_le_univ L
  have hn_ge2 : 2 ≤ Fintype.card V := by
    have : ({s, t} : Finset V).card = 2 := Finset.card_pair hne_st
    exact this ▸ Finset.card_le_univ _
  refine ⟨hs_leaf, ht_leaf, ?_⟩
  omega

end DegreeTwoRemark

end Papers.arxiv_2208_04216
