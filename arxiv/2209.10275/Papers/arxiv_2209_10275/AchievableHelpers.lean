module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10275.AchievableCore

import PaperLib.InformationTheory.Coding.MethodOfTypes

/-!
# WAK Achievable Rate Region: Empirical Types, Product Factorization, and Binning Helpers

Auxiliary finite-type combinatorics, empirical-count PMF constructors, conditional PMF
factorization, random-binning collision bounds, and sublinear polynomial-growth estimates used in
the direct proof of Theorem 1 (`arXiv:2209.10275`, Section II-B).

## Main declarations

- `Papers.arxiv_2209_10275.validCounts`, `Papers.arxiv_2209_10275.pmfOfCounts`,
  `Papers.arxiv_2209_10275.countsOfSeq`: empirical count vectors and induced empirical PMFs.
- `Papers.arxiv_2209_10275.condPMFLeft`: conditional distribution $P_{A \mid B = b}$.
- `Papers.arxiv_2209_10275.random_binning_collision_avg`: random-binning collision bound.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Theorem 1, Eqs. (1)–(2),
  `main.tex:266–282`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

/-! ### Empirical count vectors, conditional product factorization, and binning helpers -/

section AchievableRegionHelpers

private lemma exists_list_of_counts {α : Type*} [DecidableEq α] :
    ∀ (s : Finset α) (k : α → ℕ),
      ∃ l : List α, l.length = ∑ a ∈ s, k a ∧
        (∀ a ∈ s, l.count a = k a) ∧ (∀ a ∉ s, l.count a = 0) := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro k
    exact ⟨[], rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
  | insert a s ha ih =>
    intro k
    obtain ⟨l, hlen, hin, hout⟩ := ih k
    refine ⟨List.replicate (k a) a ++ l, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, hlen, Finset.sum_insert ha]
    · intro b hb
      rw [List.count_append, List.count_replicate]
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · simp [hout b ha]
      · have hne : b ≠ a := fun h ↦ ha (h ▸ hbs)
        simp [hne.symm, hin b hbs]
    · intro b hb
      have hna : b ≠ a := fun h ↦ hb (Finset.mem_insert.mpr (Or.inl h))
      have hns : b ∉ s := fun h ↦ hb (Finset.mem_insert.mpr (Or.inr h))
      rw [List.count_append, List.count_replicate, hout b hns]
      simp [hna.symm]

private lemma card_filter_list_get_eq_count {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α,
      (Finset.univ.filter fun i : Fin l.length ↦ l[i.val] = a).card = l.count a
  | [] => by simp
  | b :: t => by
    rw [Finset.card_filter]
    change (∑ i : Fin (t.length + 1), if (b :: t)[i.val] = a then 1 else 0) =
      List.count a (b :: t)
    rw [Fin.sum_univ_succ]
    have hih := card_filter_list_get_eq_count a t
    rw [Finset.card_filter] at hih
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, hih,
      List.count_cons, beq_iff_eq]
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, add_comm]
    · simp only [hba, ↓reduceIte, zero_add, add_zero]

/-- Construct a length-`n` sequence matching a prescribed histogram `k : α → ℕ` summing to `n`. -/
lemma exists_seq_of_counts {α : Type*} [Fintype α] [DecidableEq α]
    (k : α → ℕ) {n : ℕ} (hk : ∑ a : α, k a = n) :
    ∃ x : Fin n → α, ∀ a : α, (Finset.univ.filter fun i : Fin n ↦ x i = a).card = k a := by
  obtain ⟨l, hlen, hin, _⟩ := exists_list_of_counts (Finset.univ : Finset α) k
  have hlen' : l.length = n := hlen.trans hk
  let e : Fin n ≃ Fin l.length := finCongr hlen'.symm
  let x : Fin n → α := fun i ↦ l[(e i).val]
  refine ⟨x, fun a ↦ ?_⟩
  have hbij : (Finset.univ.filter fun i : Fin n ↦ x i = a).card =
      (Finset.univ.filter fun j : Fin l.length ↦ l[j.val] = a).card :=
    Finset.card_bij (fun i _ ↦ e i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [x] using (Finset.mem_filter.mp hj).2⟩,
        e.apply_symm_apply j⟩)
  rw [hbij, card_filter_list_get_eq_count, hin a (Finset.mem_univ a)]

/-- Finset of all valid empirical count vectors on alphabet `α` of total count `n`. -/
def validCounts (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (α → Fin (n + 1)) :=
  Finset.univ.filter fun c ↦ ∑ a : α, (c a).val = n

/-- Polynomial upper bound `(n + 1)^|α|` on the number of length-`n` empirical count vectors. -/
lemma validCounts_card_le (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    (validCounts α n).card ≤ (n + 1) ^ Fintype.card α := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Empirical PMF induced by a normalized count vector summing to `n ≥ 1`. -/
def pmfOfCounts {α : Type*} [Fintype α] {n : ℕ} (hn : 1 ≤ n)
    (c : α → Fin (n + 1)) (hc : ∑ a : α, (c a).val = n) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (((c a).val : ℝ) / (n : ℝ))) (by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_div,
      show (∑ a : α, ((c a).val : ℝ)) = (n : ℝ) by exact_mod_cast hc,
      div_self hn_ne, ENNReal.ofReal_one])

/-- Pointwise evaluation formula `(pmfOfCounts hn c hc a).toReal = c a / n`. -/
lemma pmfOfCounts_toReal {α : Type*} [Fintype α] {n : ℕ} (hn : 1 ≤ n)
    (c : α → Fin (n + 1)) (hc : ∑ a : α, (c a).val = n) (a : α) :
    (pmfOfCounts hn c hc a).toReal = ((c a).val : ℝ) / (n : ℝ) := by
  dsimp only [pmfOfCounts]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Any `pmfOfCounts` belongs to the empirical types of block length `n`. -/
lemma pmfOfCounts_isEmpiricalType {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (c : α → Fin (n + 1)) (hc : ∑ a : α, (c a).val = n) :
    IsEmpiricalType n (pmfOfCounts hn c hc) := by
  obtain ⟨x, hx⟩ := exists_seq_of_counts (fun a ↦ (c a).val) hc
  refine ⟨x, fun a ↦ ?_⟩
  rw [pmfOfCounts_toReal, hx a]

/-- Empirical count vector associated with a finite sequence `x : Fin n → α`. -/
def countsOfSeq {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    α → Fin (n + 1) :=
  fun a ↦ ⟨(Finset.univ.filter fun i : Fin n ↦ x i = a).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩

/-- Definitional unfolding of `countsOfSeq`. -/
lemma countsOfSeq_def {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    countsOfSeq x = fun a ↦ ⟨(Finset.univ.filter fun i : Fin n ↦ x i = a).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩ := rfl

/-- Pointwise value `(countsOfSeq x a).val` equals the number of occurrences of `a` in `x`. -/
@[simp] lemma countsOfSeq_apply {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    (countsOfSeq x a).val = (Finset.univ.filter fun i : Fin n ↦ x i = a).card := rfl

/-- The empirical counts of `x : Fin n → α` sum to `n`. -/
lemma countsOfSeq_sum {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    ∑ a : α, (countsOfSeq x a).val = n := by
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion fun a : α ↦ Finset.univ.filter fun i : Fin n ↦ x i = a := by
    ext i; simp [eq_comm]
  have hcard : (Finset.univ : Finset (Fin n)).card =
      ∑ a : α, (Finset.univ.filter fun i : Fin n ↦ x i = a).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun i h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  simpa [countsOfSeq] using hcard.symm

/-- Every sequence `x` belongs to the type class of its own empirical type `pmfOfCounts`. -/
lemma mem_typeClassFinset_pmfOfCounts {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) :
    x ∈ typeClassFinset n (pmfOfCounts hn (countsOfSeq x) (countsOfSeq_sum x)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_typeClassFinset_iff]
  intro a
  rw [pmfOfCounts_toReal]
  dsimp only [countsOfSeq]
  field_simp [hn_ne]

/-- Conditional PMF $P_{A \mid B = b}$ of the first coordinate given the second, defaulting to a
Dirac mass when the marginal at `b` is zero. -/
def condPMFLeft {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (P : PMF (A × B)) (b : B) : PMF A := by
  classical
  exact if hb : (P.map Prod.snd b).toReal = 0 then PMF.pure (Classical.arbitrary A)
  else PMF.ofFintype (fun a ↦ ENNReal.ofReal ((P (a, b)).toReal / (P.map Prod.snd b).toReal)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_div]
    have hsum : ∑ a : A, (P (a, b)).toReal = (P.map Prod.snd b).toReal := by
      rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsum, div_self hb, ENNReal.ofReal_one])

/-- Conditional PMF evaluation formula on the support of the second marginal. -/
lemma condPMFLeft_toReal {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (P : PMF (A × B)) {b : B} (hb : P.map Prod.snd b ≠ 0) (a : A) :
    (condPMFLeft P b a).toReal = (P (a, b)).toReal / (P.map Prod.snd b).toReal := by
  have hb_pos : 0 < (P.map Prod.snd b).toReal := ENNReal.toReal_pos hb (PMF.apply_ne_top _ _)
  dsimp only [condPMFLeft]
  split_ifs with h0
  · exact absurd h0 hb_pos.ne'
  · rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Chain-rule factorization of an i.i.d. joint product PMF into the second marginal product times
the product of left conditional PMFs. -/
lemma pi_prod_eq_pi_snd_mul_pi_condLeft {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    {n : ℕ} (P : PMF (A × B)) (x : Fin n → A) (y : Fin n → B)
    (hy : ∀ i : Fin n, P.map Prod.snd (y i) ≠ 0) :
    (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) y).toReal *
        (PMF.pi (fun i : Fin n ↦ condPMFLeft P (y i)) x).toReal := by
  simp only [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpi : (P.map Prod.snd (y i)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hy i) (PMF.apply_ne_top _ _)).ne'
  rw [condPMFLeft_toReal P (hy i) (x i), mul_div_cancel₀ _ hpi]

/-- Summing out the first coordinate of an i.i.d. product PMF yields the second marginal product. -/
lemma sum_pi_prod_eq_pi_snd {A B : Type*} [Fintype A] [Finite B] {n : ℕ}
    (P : PMF (A × B)) (y : Fin n → B) :
    (∑ x : Fin n → A, (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) y).toReal := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Fintype.prod_sum fun (i : Fin n) (a : A) ↦ (P (a, y i)).toReal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (y i)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ (y i)) h

/-- Random-binning collision avoidance bound: the fraction of functions `F : α → Fin M₁`
separating `x` from all other points of `S` is at least `1 - |(S.erase x)| / M₁`. -/
lemma random_binning_collision_avg {α : Type*} [Fintype α] [DecidableEq α]
    {M₁ : ℕ} (hM₁ : 1 ≤ M₁) (S : Finset α) (x : α) :
    (1 - ((S.erase x).card : ℝ) / (M₁ : ℝ)) * (Fintype.card (α → Fin M₁) : ℝ) ≤
      ((Finset.univ.filter fun F : α → Fin M₁ ↦
        ∀ x' ∈ S, x' ≠ x → F x' ≠ F x).card : ℝ) := by
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsingle : ∀ x' : α, x' ≠ x →
      (M₁ : ℝ) * ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) =
        (Fintype.card (α → Fin M₁) : ℝ) := by
    intro x' hxx'
    let φ : {F : α → Fin M₁ // F x' = F x} ≃ ({z : α // z ≠ x'} → Fin M₁) :=
      { toFun := fun F z ↦ F.1 z.1
        invFun := fun g ↦ ⟨fun z ↦ if h : z = x' then g ⟨x, hxx'.symm⟩ else g ⟨z, h⟩, by simp⟩
        left_inv := fun F ↦ Subtype.ext <| funext fun z ↦ by
          by_cases hz : z = x' <;> simp [hz, F.2]
        right_inv := fun g ↦ funext fun ⟨z, hz⟩ ↦ by simp [hz] }
    have hcard_eq : (Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card =
        Fintype.card ({z : α // z ≠ x'} → Fin M₁) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr φ
    have hcard_mul : M₁ * Fintype.card ({z : α // z ≠ x'} → Fin M₁) =
        Fintype.card (α → Fin M₁) := by
      have hsub : Fintype.card {z : α // z ≠ x'} = Fintype.card α - 1 := by
        rw [Fintype.card_subtype_compl (fun z : α ↦ z = x'), Fintype.card_subtype_eq]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hsub]
      have hpos_a : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
      rw [← pow_succ', Nat.sub_add_cancel hpos_a]
    exact_mod_cast (by rw [hcard_eq]; exact hcard_mul)
  let Bad := Finset.univ.filter fun F : α → Fin M₁ ↦ ¬ ∀ x' ∈ S, x' ≠ x → F x' ≠ F x
  have hbad_sub : Bad ⊆ (S.erase x).biUnion fun x' ↦
      Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x := by
    intro F hF
    have hnot := (Finset.mem_filter.mp hF).2
    push Not at hnot
    obtain ⟨x', hx'S, hx'ne, heq⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨x', Finset.mem_erase.mpr ⟨hx'ne, hx'S⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ F, heq⟩⟩
  have hbad_card : (M₁ : ℝ) * (Bad.card : ℝ) ≤
      ((S.erase x).card : ℝ) * (Fintype.card (α → Fin M₁) : ℝ) := by
    have h1 : (Bad.card : ℝ) ≤
        ∑ x' ∈ S.erase x, ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    calc
      (M₁ : ℝ) * (Bad.card : ℝ)
        ≤ (M₁ : ℝ) * ∑ x' ∈ S.erase x,
            ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) :=
            mul_le_mul_of_nonneg_left h1 hM₁_pos.le
      _ = ∑ x' ∈ S.erase x,
            (M₁ : ℝ) * ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) :=
            Finset.mul_sum _ _ _
      _ = ∑ _ ∈ S.erase x, (Fintype.card (α → Fin M₁) : ℝ) :=
            Finset.sum_congr rfl fun x' hx' ↦ hsingle x' (Finset.mem_erase.mp hx').1
      _ = ((S.erase x).card : ℝ) * (Fintype.card (α → Fin M₁) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcomp : ((Finset.univ.filter fun F : α → Fin M₁ ↦
      ∀ x' ∈ S, x' ≠ x → F x' ≠ F x).card : ℝ) =
      (Fintype.card (α → Fin M₁) : ℝ) - (Bad.card : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (α → Fin M₁)))
      (p := fun F ↦ ∀ x' ∈ S, x' ≠ x → F x' ≠ F x)
    have hcast : ((Finset.univ.filter fun F : α → Fin M₁ ↦
        ∀ x' ∈ S, x' ≠ x → F x' ≠ F x).card : ℝ) + (Bad.card : ℝ) =
        (Fintype.card (α → Fin M₁) : ℝ) := by
      exact_mod_cast hsum
    linarith
  rw [hcomp]
  have hbad_div : (Bad.card : ℝ) ≤
      (((S.erase x).card : ℝ) / (M₁ : ℝ)) * (Fintype.card (α → Fin M₁) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hM₁_pos, mul_comm]
    exact hbad_card
  linarith

/-- Logarithmic growth is dominated by any positive linear slope `δ * N` for all sufficiently
large `N`. -/
lemma exists_nat_mul_logb_add_one_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * Real.logb 2 ((N : ℝ) + 1) ≤ δ * (N : ℝ) := by
  let K : ℝ := 4 * C / (δ * Real.log 2) + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (K ^ 2)
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNK : K ^ 2 ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast (le_max_left N₀ 1).trans hN)
  have hK_nn : 0 ≤ K := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hsqrt_K : K ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt hK_nn (by positivity)]
    exact hNK
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlog_le : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
    have hsq : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
      rw [← Real.log_rpow hsqrt_pos, Real.rpow_two, Real.sq_sqrt (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsqrt_le : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h1 : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt (4 * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (4 * (N : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact h1.trans_eq h2
  have hlog_bd : Real.log ((N : ℝ) + 1) ≤ 4 * Real.sqrt (N : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound : 4 * C / Real.log 2 ≤ δ * Real.sqrt (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_K hδ.le
    have heq : δ * K = 4 * C / Real.log 2 + δ := by
      dsimp only [K]; field_simp [hδ.ne', hlog2.ne']
    linarith
  have hmulN : (4 * C / Real.log 2) * Real.sqrt (N : ℝ) ≤ δ * (N : ℝ) := by
    calc
      (4 * C / Real.log 2) * Real.sqrt (N : ℝ)
        ≤ (δ * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _)
      _ = δ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = δ * (N : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]
  calc
    C * Real.logb 2 ((N : ℝ) + 1)
      = (C / Real.log 2) * Real.log ((N : ℝ) + 1) := by rw [Real.logb]; ring
    _ ≤ (C / Real.log 2) * (4 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_bd (div_nonneg hC hlog2.le)
    _ = (4 * C / Real.log 2) * Real.sqrt (N : ℝ) := by ring
    _ ≤ δ * (N : ℝ) := hmulN

end AchievableRegionHelpers

end Papers.arxiv_2209_10275
