module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii, Nikolay V. Proskurin,
   "Polynomial Threshold Functions for Decision Lists", arXiv:2207.09371,
   https://arxiv.org/abs/2207.09371, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2022.52. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09371.BooleanCube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Degree–Weight Trade-off PTFs for Decision Lists on the Boolean Cube

This module formalizes Theorem  (Appendix A block decomposition) and all of its
Section 3 corollaries in Podolskii and Proskurin, *Polynomial Threshold Functions for Decision
Lists* (`arXiv:2207.09371`):

* Theorem  (lines 202–204, Appendix lines 309–328): integer PTF for decision lists
  of length $n$ on $\{0, 1\}^n$ with degree $O(\sqrt{h})$ and weight
  $2^{O(n/h + \sqrt{h}\log h)}$.
* Klivans–Servedio Theorem 7 (lines 142–144): deduced directly from Theorem .
* Degree-1 fallback `decisionList_degree_one_ptf` of weight $2^{n + 2}$.
* Corollary  (lines 206–208): degree-$d$ PTF of weight
  $2^{O(n/d^2 + d\log d)}$ for $1 \le d < \sqrt{n}$.
* Corollary (lines 221–223): PTF of degree $O(n^{1/3})$ and weight $2^{O(n^{1/3}\log n)}$.

## Main results

* `Papers.arxiv_2207_09371.optimal_decisionList_ptf`
* `Papers.arxiv_2207_09371.klivans_servedio_decisionList_ptf`
* `Papers.arxiv_2207_09371.decisionList_degree_one_ptf`
* `Papers.arxiv_2207_09371.optimal_deg_decisionList_ptf`
* `Papers.arxiv_2207_09371.cube_root_decisionList_ptf`
-/

public section

namespace Papers.arxiv_2207_09371

open Cslib Cslib.BitString Finset

/-! ### Theorem  (Section 3, lines 202–204; Appendix A, lines 309–328) -/

/-- Split a list into `B` contiguous blocks of size at most `h` (covering all elements when
`rs.length ≤ B * h`). -/
private def blockSlice {α : Type*} (rs : List α) (h j : ℕ) : List α :=
  (rs.drop (j * h)).take h

private theorem evalRules_take_mul {n : ℕ} (rs : List (Rule n)) (h B : ℕ) (x : BitString n) :
    evalRules (rs.take (B * h)) x =
      (List.finRange B).foldr
        (fun j acc => (evalRules (blockSlice rs h j.1) x).or acc) none := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit : rs.take ((B + 1) * h) = rs.take (B * h) ++ blockSlice rs h B := by
      rw [Nat.add_mul, one_mul, List.take_add, blockSlice]
    rw [hsplit, evalRules_append, ih]
    have hfin : List.finRange (B + 1) =
        (List.finRange B).map Fin.castSucc ++ [Fin.last B] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_finRange] at hi1
        by_cases hlt : i < B
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
          simp
        · have hiB : i = B := by omega
          subst hiB
          rw [List.getElem_append_right (by simp)]
          simp [Fin.ext_iff]
    rw [hfin, List.foldr_append, List.foldr_cons, List.foldr_nil, Option.or_none]
    clear hfin hsplit ih
    have hor_foldr : ∀ (l : List (Fin B)) (a : Option Bool),
        (l.foldr (fun j acc => (evalRules (blockSlice rs h j.1) x).or acc) none).or a =
          l.foldr (fun j acc => (evalRules (blockSlice rs h j.1) x).or acc) a := by
      intro l a
      induction l with
      | nil => simp
      | cons j l ihl =>
        simp only [List.foldr_cons, Option.or_assoc, ihl]
    rw [hor_foldr, List.foldr_map]
    rfl

private theorem evalRules_blocks_cases {n : ℕ} (rs : List (Rule n)) (h B : ℕ)
    (hcov : rs.length ≤ B * h) (x : BitString n) :
    (evalRules rs x = none ∧ ∀ j : Fin B, evalRules (blockSlice rs h j.1) x = none) ∨
      (∃ (i : Fin B) (b : Bool), evalRules rs x = some b ∧
        evalRules (blockSlice rs h i.1) x = some b ∧
        ∀ j : Fin B, j < i → evalRules (blockSlice rs h j.1) x = none) := by
  have htake : rs.take (B * h) = rs := List.take_of_length_le hcov
  have hfold := evalRules_take_mul rs h B x
  rw [htake] at hfold
  by_cases hall : ∀ j : Fin B, evalRules (blockSlice rs h j.1) x = none
  · left
    refine ⟨?_, hall⟩
    rw [hfold]
    have hnone : ∀ l : List (Fin B),
        (∀ j ∈ l, evalRules (blockSlice rs h j.1) x = none) →
        l.foldr (fun j acc => (evalRules (blockSlice rs h j.1) x).or acc) none = none := by
      intro l hl
      induction l with
      | nil => rfl
      | cons j l ihl =>
        simp [hl j List.mem_cons_self, ihl fun k hk => hl k (List.mem_cons_of_mem _ hk)]
    exact hnone _ fun j _ => hall j
  · right
    push Not at hall
    let nonemptyIdx := Finset.univ.filter fun j : Fin B =>
      (evalRules (blockSlice rs h j.1) x).isSome
    have hne : nonemptyIdx.Nonempty := by
      obtain ⟨j, hj⟩ := hall
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Option.isSome_iff_ne_none.mpr hj⟩⟩
    let i := nonemptyIdx.min' hne
    have hi_mem : i ∈ nonemptyIdx := Finset.min'_mem _ hne
    have hi_some : (evalRules (blockSlice rs h i.1) x).isSome := (Finset.mem_filter.mp hi_mem).2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hi_some
    have hprev : ∀ j : Fin B, j < i → evalRules (blockSlice rs h j.1) x = none := by
      intro j hj
      by_contra hne_j
      have hmem_j : j ∈ nonemptyIdx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Option.isSome_iff_ne_none.mpr hne_j⟩
      exact not_le_of_gt hj (Finset.min'_le _ j hmem_j)
    have hval : evalRules rs x = some b := by
      rw [hfold]
      have haux : ∀ (l : List (Fin B)), i ∈ l →
          (∀ j ∈ l, j < i → evalRules (blockSlice rs h j.1) x = none) →
          l.Pairwise (· < ·) →
          l.foldr (fun j acc => (evalRules (blockSlice rs h j.1) x).or acc) none = some b := by
        intro l hil hpl hpw
        induction l with
        | nil => cases hil
        | cons j l ihl =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hil with rfl | hi_in_l
          · simp [hb]
          · have hji : j < i := (List.pairwise_cons.mp hpw).1 i hi_in_l
            rw [hpl j List.mem_cons_self hji, Option.none_or]
            exact ihl hi_in_l (fun k hk => hpl k (List.mem_cons_of_mem _ hk))
              (List.pairwise_cons.mp hpw).2
      exact haux (List.finRange B) (List.mem_finRange i) (fun j _ => hprev j)
        (List.pairwise_lt_finRange B)
    exact ⟨i, b, hval, hb, hprev⟩

private theorem geom_sum_three_le (m : ℕ) :
    2 * ∑ r ∈ Finset.range m, (3 : ℝ) ^ (r + 1) + 3 = 3 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have : (3 : ℝ) ^ (m + 1 + 1) = 3 * (3 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    linarith

/-- **Theorem  (Section 3, lines 202–204; Appendix A, lines 309–328)**:
There exist universal constants `c_d, c_w > 0` such that for any $1 \le h < n$ and any decision
list $L$ of length $n$ on $\{0, 1\}^n$, $L$ is computed by an integer PTF of degree at most
$c_d \sqrt{h}$ and weight at most $2^{c_w (n / h + \sqrt{h} \log h)}$. -/
theorem optimal_decisionList_ptf :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ (n h : ℕ) (L : DecisionList n), L.length = n → 1 ≤ h → h < n →
        ∃ d : ℕ, (d : ℝ) ≤ c_d * Real.sqrt h ∧
          IsIntPTFOn Set.univ d
            ((2 : ℝ) ^ (c_w * ((n : ℝ) / h + Real.sqrt h * Real.log h))) L.eval := by
  obtain ⟨m_d, m_w, hm_d, hm_w, hM⟩ := ptf_modifiedDecisionList_sharedC
  set c_d : ℝ := m_d
  set c_w : ℝ := 12 + 4 * m_w / Real.log 2 + 4 * m_w
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c_d, c_w, hm_d, by positivity, fun n h L hlen hh1 hhn => ?_⟩
  obtain ⟨C, hCpos, hC_le, hblock⟩ := hM h
  set B : ℕ := (n + h - 1) / h
  have hB_pos : 1 ≤ B := by
    have : h ≤ n + h - 1 := by omega
    exact Nat.div_pos this hh1
  have hcov : L.rules.length ≤ B * h := by
    have hmod : h * B + (n + h - 1) % h = n + h - 1 := Nat.div_add_mod (n + h - 1) h
    have hlt : (n + h - 1) % h < h := Nat.mod_lt (n + h - 1) hh1
    have hL : L.rules.length = n := L.length_eq_rules_length ▸ hlen
    have hmul : h * B = B * h := mul_comm h B
    omega
  have hB_le : (B : ℝ) ≤ 2 * (n : ℝ) / h := by
    have hnat : B * h ≤ n + h - 1 := Nat.div_mul_le_self (n + h - 1) h
    have hnat2 : B * h ≤ 2 * n := by omega
    have hr : (B : ℝ) * (h : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < h)]
    linarith
  have hblocks : ∀ j : Fin B, ∃ p : MvPolynomial (Fin n) ℤ,
      (p.totalDegree : ℝ) ≤ m_d * Real.sqrt h ∧
      ((mvPolyWeight p : ℤ) : ℝ) ≤ (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) ∧
      (∀ x, |((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) -
          (C : ℝ) * (⟨blockSlice L.rules h j.1⟩ : ModifiedDecisionList n).evalReal x| ≤
        (C : ℝ) / 100) ∧
      (∀ x, (⟨blockSlice L.rules h j.1⟩ : ModifiedDecisionList n).evalInt x = 0 →
        MvPolynomial.eval (bitPoint x) p = 0) := by
    intro j
    have hlen_j : (⟨blockSlice L.rules h j.1⟩ : ModifiedDecisionList n).length ≤ h := by
      rw [ModifiedDecisionList.length_eq_rules_length]
      exact List.length_take_le h _
    obtain ⟨p, h1, h2, h3, h4, -⟩ := hblock n ⟨blockSlice L.rules h j.1⟩ hlen_j
    exact ⟨p, h1, h2, h3, h4⟩
  choose p hp_deg hp_wt hp_app hp_zero using hblocks
  let H : MvPolynomial (Fin n) ℤ :=
    (∑ j : Fin B, MvPolynomial.C ((3 : ℤ) ^ (B - j.1)) * p j) +
      MvPolynomial.C ((C : ℤ) * signInt L.defaultOut)
  refine ⟨H.totalDegree, ?_, isIntPTFOn_iff.mpr ⟨H, le_rfl, ?_, ?_⟩⟩
  · -- Degree bound: `H.totalDegree ≤ m_d * √h`
    have hHdeg : H.totalDegree ≤ Finset.univ.sup (fun j : Fin B => (p j).totalDegree) := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact Finset.le_sup (f := fun j : Fin B => (p j).totalDegree) (Finset.mem_univ j)
      · rw [MvPolynomial.totalDegree_C]
        exact Nat.zero_le _
    have hsup_le : ((Finset.univ.sup (fun j : Fin B => (p j).totalDegree) : ℕ) : ℝ) ≤
        m_d * Real.sqrt h := by
      have hne : (Finset.univ : Finset (Fin B)).Nonempty :=
        ⟨⟨0, hB_pos⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun j : Fin B => (p j).totalDegree)
      rw [hj₀]
      exact hp_deg j₀
    exact (by exact_mod_cast hHdeg : (H.totalDegree : ℝ) ≤ _).trans hsup_le
  · -- Weight bound: `mvPolyWeight H ≤ 2^(c_w * (n/h + √h * log h))`
    have hHwt_int : mvPolyWeight H ≤
        (∑ j : Fin B, (3 : ℤ) ^ (B - j.1) * mvPolyWeight (p j)) + (C : ℤ) := by
      refine (mvPolyWeight_add_le _ _).trans ?_
      rw [mvPolyWeight_C, abs_mul, abs_signInt, mul_one, abs_of_pos (by positivity)]
      refine add_le_add ?_ le_rfl
      refine (mvPolyWeight_sum_le (R := ℤ) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [mvPolyWeight_C_mul, abs_of_pos (by positivity)]
    have hHwt_r : ((mvPolyWeight H : ℤ) : ℝ) ≤
        (3 : ℝ) ^ (B + 1) * (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) := by
      have hcast : ((mvPolyWeight H : ℤ) : ℝ) ≤
          (∑ j : Fin B, (3 : ℝ) ^ (B - j.1) * ((mvPolyWeight (p j) : ℤ) : ℝ)) + (C : ℝ) := by
        exact_mod_cast hHwt_int
      have hsum_le : ∑ j : Fin B, (3 : ℝ) ^ (B - j.1) * ((mvPolyWeight (p j) : ℤ) : ℝ) ≤
          (∑ j : Fin B, (3 : ℝ) ^ (B - j.1)) * (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hp_wt j) (by positivity)
      have h3sum : ∑ j : Fin B, (3 : ℝ) ^ (B - j.1) =
          ∑ r ∈ Finset.range B, (3 : ℝ) ^ (r + 1) := by
        refine Finset.sum_bij (fun j _ => B - 1 - j.1) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ heq; ext; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          exact ⟨⟨B - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro j _
          congr 1; omega
      have hgeom : (∑ j : Fin B, (3 : ℝ) ^ (B - j.1)) + 1 ≤ (3 : ℝ) ^ (B + 1) := by
        rw [h3sum]
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.range B, (3 : ℝ) ^ (r + 1) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith [geom_sum_three_le B]
      have hM_nn : 0 ≤ (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) := by positivity
      calc ((mvPolyWeight H : ℤ) : ℝ)
          ≤ (∑ j : Fin B, (3 : ℝ) ^ (B - j.1)) * (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) +
              (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) := by linarith
        _ = ((∑ j : Fin B, (3 : ℝ) ^ (B - j.1)) + 1) * (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) := by
            ring
        _ ≤ (3 : ℝ) ^ (B + 1) * (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) :=
            mul_le_mul_of_nonneg_right hgeom hM_nn
    have h3_le : (3 : ℝ) ^ (B + 1) ≤ (2 : ℝ) ^ (12 * ((n : ℝ) / h)) := by
      have h34 : (3 : ℝ) ^ (B + 1) ≤ (2 : ℝ) ^ (2 * (B + 1)) := by
        calc (3 : ℝ) ^ (B + 1) ≤ (4 : ℝ) ^ (B + 1) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = ((2 : ℝ) ^ 2) ^ (B + 1) := by norm_num
          _ = (2 : ℝ) ^ (2 * (B + 1)) := by rw [← pow_mul]
      have hB1_le : ((2 * (B + 1) : ℕ) : ℝ) ≤ 12 * ((n : ℝ) / h) := by
        have hnh1 : (1 : ℝ) ≤ (n : ℝ) / h := by
          rw [one_le_div (by positivity)]; exact_mod_cast hhn.le
        have hB_le' : (B : ℝ) ≤ 2 * ((n : ℝ) / h) := by
          rw [← mul_div_assoc]; exact hB_le
        push_cast; linarith
      calc (3 : ℝ) ^ (B + 1) ≤ (2 : ℝ) ^ (2 * (B + 1)) := h34
        _ = (2 : ℝ) ^ ((2 * (B + 1) : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (12 * ((n : ℝ) / h)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hB1_le
    have hmax_le : (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) ≤
        (2 : ℝ) ^ ((4 * m_w / Real.log 2 + 4 * m_w) *
          ((n : ℝ) / h + Real.sqrt h * Real.log h)) := by
      have hbase_pos : 0 < max (h : ℝ) 2 := by positivity
      have hrewrite : (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) =
          (2 : ℝ) ^ (m_w * Real.sqrt h * (Real.log (max (h : ℝ) 2) / Real.log 2)) := by
        rw [Real.rpow_def_of_pos hbase_pos, Real.rpow_def_of_pos zero_lt_two]
        congr 1
        field_simp [hlog2_pos.ne']
      rw [hrewrite]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      by_cases hh2 : h = 1
      · subst hh2
        have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hlog1 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
        have hmax1 : max ((1 : ℕ) : ℝ) 2 = 2 := by norm_num
        rw [hmax1, hlog1, mul_zero, add_zero, div_self hlog2_pos.ne', mul_one, Nat.cast_one,
          Real.sqrt_one, mul_one]
        have h1 : 8 * m_w ≤ 4 * m_w * ((n : ℝ) / 1) := by rw [div_one]; nlinarith
        have h2 : 0 ≤ (4 * m_w / Real.log 2) * ((n : ℝ) / 1) := by positivity
        nlinarith
      · have hh_ge2 : 2 ≤ h := by omega
        have hmaxh : max (h : ℝ) 2 = (h : ℝ) := max_eq_left (by exact_mod_cast hh_ge2)
        rw [hmaxh]
        have hlogh_nn : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh1)
        have hnh_nn : 0 ≤ (n : ℝ) / h := by positivity
        have hmul_nn : 0 ≤ Real.sqrt h * Real.log h := mul_nonneg (Real.sqrt_nonneg _) hlogh_nn
        have h1 : m_w * Real.sqrt h * (Real.log h / Real.log 2) =
            (m_w / Real.log 2) * (Real.sqrt h * Real.log h) := by ring
        rw [h1]
        have h2 : m_w / Real.log 2 ≤ 4 * m_w / Real.log 2 + 4 * m_w := by
          have h4 : 4 * m_w / Real.log 2 = 4 * (m_w / Real.log 2) := by ring
          have hnn : 0 ≤ m_w / Real.log 2 := by positivity
          linarith
        have hstep1 : (m_w / Real.log 2) * (Real.sqrt h * Real.log h) ≤
            (4 * m_w / Real.log 2 + 4 * m_w) * (Real.sqrt h * Real.log h) :=
          mul_le_mul_of_nonneg_right h2 hmul_nn
        have hstep2 : 0 ≤ (4 * m_w / Real.log 2 + 4 * m_w) * ((n : ℝ) / h) := by positivity
        linarith
    calc ((mvPolyWeight H : ℤ) : ℝ)
        ≤ (3 : ℝ) ^ (B + 1) * (max (h : ℝ) 2) ^ (m_w * Real.sqrt h) := hHwt_r
      _ ≤ (2 : ℝ) ^ (12 * ((n : ℝ) / h)) *
            (2 : ℝ) ^ ((4 * m_w / Real.log 2 + 4 * m_w) *
              ((n : ℝ) / h + Real.sqrt h * Real.log h)) :=
          mul_le_mul h3_le hmax_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (12 * ((n : ℝ) / h) +
            (4 * m_w / Real.log 2 + 4 * m_w) * ((n : ℝ) / h + Real.sqrt h * Real.log h)) :=
          (Real.rpow_add zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ (c_w * ((n : ℝ) / h + Real.sqrt h * Real.log h)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hlogh_nn : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh1)
          have hmul_nn : 0 ≤ Real.sqrt h * Real.log h := mul_nonneg (Real.sqrt_nonneg _) hlogh_nn
          simp only [c_w]
          nlinarith
  · -- Correctness: `ComputesOn Set.univ H L.eval` (Appendix A, lines 317–328)
    rw [computesOn_iff]
    intro x _
    have hHeval : ((MvPolynomial.eval (bitPoint x) H : ℤ) : ℝ) =
        (∑ j : Fin B, (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)) +
          (C : ℝ) * signVal L.defaultOut := by
      simp only [H, map_add, map_sum, map_mul, MvPolynomial.eval_C, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, signInt_cast]
    rw [hHeval]
    have hC_r : (0 : ℝ) < C := by positivity
    rcases evalRules_blocks_cases L.rules h B hcov x with ⟨hnone, hall_none⟩ |
        ⟨i, b, hsome, hi_some, hprev_none⟩
    · -- No literal satisfied: every `p j` vanishes at `x`.
      have hLeval : L.eval x = L.defaultOut := DecisionList.eval_of_evalRules_none hnone
      have hp0 : ∀ j : Fin B, MvPolynomial.eval (bitPoint x) (p j) = 0 := fun j =>
        hp_zero j x (ModifiedDecisionList.evalInt_of_evalRules_none (hall_none j))
      rw [hLeval]
      simp only [hp0, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add]
      rw [show signVal L.defaultOut * ((C : ℝ) * signVal L.defaultOut) =
          (C : ℝ) * (signVal L.defaultOut * signVal L.defaultOut) by ring,
        signVal_mul_self, mul_one]
      exact hC_r
    · -- First satisfied literal is in block `i` with output `b`.
      have hLeval : L.eval x = b := DecisionList.eval_of_evalRules_some hsome
      rw [hLeval]
      have hprev0 : ∀ j : Fin B, j < i → MvPolynomial.eval (bitPoint x) (p j) = 0 := fun j hj =>
        hp_zero j x (ModifiedDecisionList.evalInt_of_evalRules_none (hprev_none j hj))
      have hsplit : ∑ j : Fin B,
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ) =
          (3 : ℝ) ^ (B - i.1) * ((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        have hfilt : Finset.univ.filter (fun j : Fin B => i < j) =
            (Finset.univ.erase i).filter (fun j : Fin B => i < j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
          exact ⟨fun h => ⟨ne_of_gt h, h⟩, fun h => h.2⟩
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        by_cases hgt : i < j
        · simp [hgt]
        · have hlt : j < i := lt_of_le_of_ne (not_lt.mp hgt) hjne
          simp [hgt, hprev0 j hlt]
      rw [hsplit]
      have hmain : |((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) -
          (C : ℝ) * signVal b| ≤ (C : ℝ) / 100 := by
        have happ := hp_app i x
        have hrew : (⟨blockSlice L.rules h i.1⟩ : ModifiedDecisionList n).evalReal x =
            signVal b := ModifiedDecisionList.evalReal_of_evalRules_some hi_some
        rwa [hrew] at happ
      have hrem : ∀ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
          |((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)| ≤ (C : ℝ) * (101 / 100) := by
        intro j _
        have hjapp := hp_app j x
        have hjf : |(⟨blockSlice L.rules h j.1⟩ : ModifiedDecisionList n).evalReal x| ≤ 1 := by
          rw [ModifiedDecisionList.evalReal_eq_cast]
          have := (⟨blockSlice L.rules h j.1⟩ : ModifiedDecisionList n).abs_evalInt_le_one x
          exact_mod_cast this
        have htri := abs_sub_abs_le_abs_sub
          ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)
          ((C : ℝ) * (⟨blockSlice L.rules h j.1⟩ : ModifiedDecisionList n).evalReal x)
        rw [abs_mul, abs_of_pos hC_r] at htri
        nlinarith
      have htail_abs : |∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)| ≤
          ((C : ℝ) * (101 / 100)) * (((3 : ℝ) ^ (B - i.1) - 3) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
              |(3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)| ≤
            ((C : ℝ) * (101 / 100)) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j), (3 : ℝ) ^ (B - j.1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_pos (by positivity)]
          have := hrem j hj
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (B - j.1)]
        refine h1.trans ?_
        have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j), (3 : ℝ) ^ (B - j.1) =
            ∑ r ∈ Finset.range (B - 1 - i.1), (3 : ℝ) ^ (r + 1) := by
          refine Finset.sum_bij (fun j _ => B - 1 - j.1) ?_ ?_ ?_ ?_
          · intro j hj
            have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ _ j₂ _ heq; ext; omega
          · intro r hr
            rw [Finset.mem_range] at hr
            exact ⟨⟨B - 1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change i.1 < B - 1 - r; omega⟩, by dsimp only; omega⟩
          · intro j _
            congr 1; omega
        rw [hsum_eq]
        have hg := geom_sum_three_le (B - 1 - i.1)
        have hexp : B - 1 - i.1 + 1 = B - i.1 := by omega
        rw [hexp] at hg
        have : ∑ r ∈ Finset.range (B - 1 - i.1), (3 : ℝ) ^ (r + 1) =
            ((3 : ℝ) ^ (B - i.1) - 3) / 2 := by linarith
        rw [this]
      have h3Bi : (3 : ℝ) ≤ (3 : ℝ) ^ (B - i.1) := by
        have hge1 : 1 ≤ B - i.1 := by omega
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hge1
      have hdiff : |((3 : ℝ) ^ (B - i.1) * ((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)) +
          (C : ℝ) * signVal L.defaultOut - (3 : ℝ) ^ (B - i.1) * (C : ℝ) * signVal b| <
          (3 : ℝ) ^ (B - i.1) * (C : ℝ) := by
        have hrew : ((3 : ℝ) ^ (B - i.1) * ((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
              (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)) +
            (C : ℝ) * signVal L.defaultOut - (3 : ℝ) ^ (B - i.1) * (C : ℝ) * signVal b =
          (3 : ℝ) ^ (B - i.1) * (((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) -
            (C : ℝ) * signVal b) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)) +
          (C : ℝ) * signVal L.defaultOut := by ring
        rw [hrew]
        have htri1 := abs_add_le
          ((3 : ℝ) ^ (B - i.1) * (((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) -
            (C : ℝ) * signVal b) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ))
          ((C : ℝ) * signVal L.defaultOut)
        have htri2 := abs_add_le
          ((3 : ℝ) ^ (B - i.1) * (((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) -
            (C : ℝ) * signVal b))
          (∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ))
        rw [abs_mul, abs_of_pos hC_r, abs_signVal, mul_one] at htri1
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (B - i.1))] at htri2
        have hm1 : (3 : ℝ) ^ (B - i.1) * |((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) -
            (C : ℝ) * signVal b| ≤ (3 : ℝ) ^ (B - i.1) * ((C : ℝ) / 100) := by gcongr
        nlinarith
      set Hx := ((3 : ℝ) ^ (B - i.1) * ((MvPolynomial.eval (bitPoint x) (p i) : ℤ) : ℝ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin B => i < j),
            (3 : ℝ) ^ (B - j.1) * ((MvPolynomial.eval (bitPoint x) (p j) : ℤ) : ℝ)) +
          (C : ℝ) * signVal L.defaultOut
      have hmul : |signVal b * Hx - (3 : ℝ) ^ (B - i.1) * (C : ℝ)| <
          (3 : ℝ) ^ (B - i.1) * (C : ℝ) := by
        have heq : signVal b * Hx - (3 : ℝ) ^ (B - i.1) * (C : ℝ) =
            signVal b * (Hx - (3 : ℝ) ^ (B - i.1) * (C : ℝ) * signVal b) := by
          have hsq : signVal b * signVal b = 1 := signVal_mul_self b
          calc signVal b * Hx - (3 : ℝ) ^ (B - i.1) * (C : ℝ)
              = signVal b * Hx - (3 : ℝ) ^ (B - i.1) * (C : ℝ) * (signVal b * signVal b) := by
                  rw [hsq, mul_one]
            _ = signVal b * (Hx - (3 : ℝ) ^ (B - i.1) * (C : ℝ) * signVal b) := by ring
        rw [heq, abs_mul, abs_signVal, one_mul]
        exact hdiff
      linarith [(abs_lt.mp hmul).1]

/-! ### Klivans–Servedio Theorem 7, Corollary , and $n^{1/3}$ Corollary -/

/-- **Klivans–Servedio Theorem 7** (Section 3, lines 142–144): immediate corollary of
`optimal_decisionList_ptf` for $2 \le h < n$, giving degree $O(\sqrt{h} \log h)$ and weight
$2^{O(n / h + \sqrt{h} \log^2 h)}$. -/
theorem klivans_servedio_decisionList_ptf :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ (n h : ℕ) (L : DecisionList n), L.length = n → 2 ≤ h → h < n →
        ∃ d : ℕ, (d : ℝ) ≤ c_d * Real.sqrt h * Real.log h ∧
          IsIntPTFOn Set.univ d
            ((2 : ℝ) ^ (c_w * ((n : ℝ) / h + Real.sqrt h * Real.log h ^ 2))) L.eval := by
  obtain ⟨c_d, c_w, hcd, hcw, hopt⟩ := optimal_decisionList_ptf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c_d / Real.log 2, c_w * max 1 (1 / Real.log 2), by positivity, by positivity,
    fun n h L hlen hh2 hhn => ?_⟩
  obtain ⟨d, hd, hptf⟩ := hopt n h L hlen (by omega) hhn
  have hlog_ge : Real.log 2 ≤ Real.log h := Real.log_le_log zero_lt_two (by exact_mod_cast hh2)
  have hlog_pos : 0 < Real.log h := lt_of_lt_of_le hlog2_pos hlog_ge
  refine ⟨d, ?_, hptf.mono_weight ?_⟩
  · calc (d : ℝ) ≤ c_d * Real.sqrt h := hd
      _ = (c_d / Real.log 2) * Real.sqrt h * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (c_d / Real.log 2) * Real.sqrt h * Real.log h := by gcongr
  · refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : Real.sqrt h * Real.log h ≤
        (1 / Real.log 2) * (Real.sqrt h * Real.log h ^ 2) := by
      have : Real.log 2 * Real.log h ≤ Real.log h ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg h)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos]
      nlinarith
    have h2 : (n : ℝ) / h ≤ max 1 (1 / Real.log 2) * ((n : ℝ) / h) := by
      have : (0 : ℝ) ≤ (n : ℝ) / h := by positivity
      nlinarith [le_max_left (1 : ℝ) (1 / Real.log 2)]
    have h3 : Real.sqrt h * Real.log h ≤
        max 1 (1 / Real.log 2) * (Real.sqrt h * Real.log h ^ 2) := by
      have : 0 ≤ Real.sqrt h * Real.log h ^ 2 := by positivity
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) this)
    nlinarith

/-- Every decision list of length `n` on `{0, 1}^n` has a degree-1 integer PTF of weight at most
`2^(n + 2)`. -/
theorem decisionList_degree_one_ptf {n : ℕ} (L : DecisionList n) :
    IsIntPTFOn Set.univ 1 ((2 : ℝ) ^ (L.length + 2)) L.eval := by
  let p : MvPolynomial (Fin n) ℤ :=
    (∑ i : Fin L.rules.length,
      MvPolynomial.C ((2 : ℤ) ^ (L.rules.length - i.1) * signInt (L.rules[i]).out) *
        (L.rules[i]).lit.arith ℤ) +
      MvPolynomial.C (signInt L.defaultOut)
  rw [isIntPTFOn_iff]
  refine ⟨p, ?_, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact Literal.totalDegree_arith_le _
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · have hwt : mvPolyWeight p ≤
        (∑ i : Fin L.rules.length, (2 : ℤ) ^ (L.rules.length - i.1) * 2) + 1 := by
      refine (mvPolyWeight_add_le _ _).trans ?_
      rw [mvPolyWeight_C, abs_signInt]
      refine add_le_add ?_ le_rfl
      refine (mvPolyWeight_sum_le (R := ℤ) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mvPolyWeight_C_mul, abs_mul, abs_signInt, mul_one, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Literal.mvPolyWeight_arith_le _) (by positivity)
    have hsum_pow : ∀ m : ℕ, ∑ i : Fin m, (2 : ℤ) ^ (m - i.1) * 2 + 1 ≤ (2 : ℤ) ^ (m + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_succ]
        have h0 : (2 : ℤ) ^ (m + 1 - 0) * 2 = (2 : ℤ) ^ (m + 2) := by
          rw [Nat.sub_zero, ← pow_succ]
        have htail : ∑ i : Fin m, (2 : ℤ) ^ (m + 1 - i.succ.1) * 2 =
            ∑ i : Fin m, (2 : ℤ) ^ (m - i.1) * 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
        rw [Fin.val_zero, h0, htail]
        have : (2 : ℤ) ^ (m + 3) = (2 : ℤ) ^ (m + 2) + (2 : ℤ) ^ (m + 2) := by
          rw [pow_succ]; ring
        linarith
    have hle : mvPolyWeight p ≤ (2 : ℤ) ^ (L.length + 2) := by
      rw [L.length_eq_rules_length]
      exact hwt.trans (hsum_pow L.rules.length)
    exact_mod_cast hle
  · rw [computesOn_iff]
    intro x _
    have hpeval : ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) =
        (∑ i : Fin L.rules.length,
          (2 : ℝ) ^ (L.rules.length - i.1) * signVal (L.rules[i]).out *
            bitVal ℝ ((L.rules[i]).lit.eval x)) + signVal L.defaultOut := by
      simp only [p, map_add, map_sum, map_mul, MvPolynomial.eval_C, Literal.eval_arith,
        Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, signInt_cast]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases (L.rules[i]).lit.eval x <;> simp [bitVal]
    rw [hpeval]
    cases hev : evalRules L.rules x with
    | none =>
      have hall := (evalRules_eq_none_iff L.rules x).mp hev
      have hsum0 : ∑ i : Fin L.rules.length,
          (2 : ℝ) ^ (L.rules.length - i.1) * signVal (L.rules[i]).out *
            bitVal ℝ ((L.rules[i]).lit.eval x) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hall (L.rules[i]) (List.getElem_mem i.isLt)]
        simp [bitVal]
      rw [hsum0, zero_add, DecisionList.eval_of_evalRules_none hev, signVal_mul_self]
      norm_num
    | some b =>
      obtain ⟨i₀, hi₀_true, hi₀_out, hi₀_first⟩ :=
        (evalRules_eq_some_iff_first L.rules x b).mp hev
      have hLeval : L.eval x = b := DecisionList.eval_of_evalRules_some hev
      rw [hLeval, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_out, hi₀_true, bitVal_true,
        mul_one]
      have htail_abs : |∑ i ∈ Finset.univ.erase i₀,
            (2 : ℝ) ^ (L.rules.length - i.1) * signVal (L.rules[i]).out *
              bitVal ℝ ((L.rules[i]).lit.eval x)| ≤ (2 : ℝ) ^ (L.rules.length - i₀.1) - 2 := by
        have hsum_gt : ∑ i ∈ Finset.univ.erase i₀,
              (2 : ℝ) ^ (L.rules.length - i.1) * signVal (L.rules[i]).out *
                bitVal ℝ ((L.rules[i]).lit.eval x) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin L.rules.length => i₀ < i),
              (2 : ℝ) ^ (L.rules.length - i.1) * signVal (L.rules[i]).out *
                bitVal ℝ ((L.rules[i]).lit.eval x) := by
          have hfilt : Finset.univ.filter (fun i : Fin L.rules.length => i₀ < i) =
              (Finset.univ.erase i₀).filter (fun i : Fin L.rules.length => i₀ < i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
            exact ⟨fun h => ⟨ne_of_gt h, h⟩, fun h => h.2⟩
          rw [hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          by_cases hgt : i₀ < i
          · simp [hgt]
          · have hlt : i < i₀ := lt_of_le_of_ne (not_lt.mp hgt) hine
            rw [hi₀_first i hlt]
            simp [hgt, bitVal]
        rw [hsum_gt]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin L.rules.length => i₀ < i),
              |(2 : ℝ) ^ (L.rules.length - i.1) * signVal (L.rules[i]).out *
                bitVal ℝ ((L.rules[i]).lit.eval x)| ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin L.rules.length => i₀ < i),
              (2 : ℝ) ^ (L.rules.length - i.1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_signVal, mul_one]
          cases (L.rules[i]).lit.eval x <;> simp [bitVal]
        refine h1.trans ?_
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin L.rules.length => i₀ < i),
              (2 : ℝ) ^ (L.rules.length - i.1) =
            ∑ r ∈ Finset.range (L.rules.length - 1 - i₀.1), (2 : ℝ) ^ (r + 1) := by
          refine Finset.sum_bij (fun i _ => L.rules.length - 1 - i.1) ?_ ?_ ?_ ?_
          · intro i hi
            have : i₀.1 < i.1 := (Finset.mem_filter.mp hi).2
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ _ i₂ _ heq; ext; omega
          · intro r hr
            rw [Finset.mem_range] at hr
            exact ⟨⟨L.rules.length - 1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by change i₀.1 < L.rules.length - 1 - r; omega⟩, by dsimp only; omega⟩
          · intro i _; congr 1; omega
        rw [hbij]
        have h2geom : ∀ m : ℕ, ∑ r ∈ Finset.range m, (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (m + 1) - 2 := by
          intro m
          induction m with
          | zero => norm_num
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, pow_succ]
            ring
        rw [h2geom, show L.rules.length - 1 - i₀.1 + 1 = L.rules.length - i₀.1 by omega]
      set tail := ∑ i ∈ Finset.univ.erase i₀,
        (2 : ℝ) ^ (L.rules.length - i.1) * signVal (L.rules[i]).out *
          bitVal ℝ ((L.rules[i]).lit.eval x)
      have hdiff : |signVal b * ((2 : ℝ) ^ (L.rules.length - i₀.1) * signVal b + tail +
          signVal L.defaultOut) - (2 : ℝ) ^ (L.rules.length - i₀.1)| ≤
          (2 : ℝ) ^ (L.rules.length - i₀.1) - 1 := by
        have heq : signVal b * ((2 : ℝ) ^ (L.rules.length - i₀.1) * signVal b + tail +
            signVal L.defaultOut) - (2 : ℝ) ^ (L.rules.length - i₀.1) =
            signVal b * (tail + signVal L.defaultOut) := by
          have hsq : signVal b * signVal b = 1 := signVal_mul_self b
          calc signVal b * ((2 : ℝ) ^ (L.rules.length - i₀.1) * signVal b + tail +
                  signVal L.defaultOut) - (2 : ℝ) ^ (L.rules.length - i₀.1)
              = (2 : ℝ) ^ (L.rules.length - i₀.1) * (signVal b * signVal b) +
                  signVal b * (tail + signVal L.defaultOut) -
                    (2 : ℝ) ^ (L.rules.length - i₀.1) := by ring
            _ = signVal b * (tail + signVal L.defaultOut) := by rw [hsq]; ring
        rw [heq, abs_mul, abs_signVal, one_mul]
        have htri := abs_add_le tail (signVal L.defaultOut)
        rw [abs_signVal] at htri
        linarith
      linarith [(abs_le.mp hdiff).1]

/-- **Corollary  (Section 3, lines 206–208)**:
There exists a universal constant `c_w > 0` such that for any $1 \le d < \sqrt{n}$ and any decision
list $L$ of length $n$ on $\{0, 1\}^n$, $L$ is computed by an integer PTF of degree at most $d$ and
weight at most $2^{c_w (n / d^2 + d \log d)}$. -/
theorem optimal_deg_decisionList_ptf :
    ∃ c_w : ℝ, 0 < c_w ∧
      ∀ (n d : ℕ) (L : DecisionList n), L.length = n → 1 ≤ d → (d : ℝ) < Real.sqrt n →
        IsIntPTFOn Set.univ d
          ((2 : ℝ) ^ (c_w * ((n : ℝ) / (d : ℝ) ^ 2 + (d : ℝ) * Real.log d))) L.eval := by
  obtain ⟨c_d, c_w0, hcd, hcw0, hopt⟩ := optimal_decisionList_ptf
  set c_d' := max c_d 1
  have hcd'_ge1 : 1 ≤ c_d' := le_max_right c_d 1
  set c_w : ℝ := max (3 * c_d' ^ 2) (c_w0 * (2 * c_d' ^ 2 + 2))
  refine ⟨c_w, by positivity, fun n d L hlen hd1 hd_lt => ?_⟩
  have hn_gt_d2 : (d : ℝ) ^ 2 < (n : ℝ) := by
    have h1 := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith [Real.sqrt_nonneg n]
  have hn_ge2 : 2 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        nlinarith
      linarith
    have : 1 < n := by exact_mod_cast this
    omega
  have hdlog_nn : 0 ≤ (d : ℝ) * Real.log d :=
    mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by exact_mod_cast hd1))
  by_cases hd_small : (d : ℝ) < c_d'
  · -- Small degree `1 ≤ d < c_d'`: use the degree-1 PTF of weight `≤ 2^(n + 2)`.
    have hdeg1 := (decisionList_degree_one_ptf L).mono_degree hd1
    refine hdeg1.mono_weight ?_
    rw [hlen, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : (n + 2 : ℕ) ≤ 3 * n := by omega
    have h2 : ((n + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h1
    have hd2_le : (d : ℝ) ^ 2 ≤ c_d' ^ 2 := by nlinarith
    have h3 : 3 * (n : ℝ) ≤ (3 * c_d' ^ 2) * ((n : ℝ) / (d : ℝ) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    have h4 : 3 * c_d' ^ 2 ≤ c_w := le_max_left _ _
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) / (d : ℝ) ^ 2 by positivity]
  · -- Main regime `c_d' ≤ d < √n`: set `h = ⌊(d / c_d')^2⌋`.
    push Not at hd_small
    set h : ℕ := Nat.floor (((d : ℝ) / c_d') ^ 2)
    have hratio_ge1 : 1 ≤ (d : ℝ) / c_d' := (one_le_div (by positivity)).mpr hd_small
    have hsq_ge1 : 1 ≤ ((d : ℝ) / c_d') ^ 2 := by nlinarith
    have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt : ((d : ℝ) / c_d') ^ 2 < 1 := (Nat.floor_eq_zero).mp h0
      linarith)
    have hh_le_sq : (h : ℝ) ≤ ((d : ℝ) / c_d') ^ 2 := Nat.floor_le (by positivity)
    have hhn : h < n := by
      have hlt : (h : ℝ) < (n : ℝ) := by
        have hle1 : ((d : ℝ) / c_d') ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [div_pow]
          exact div_le_self (by positivity) (by nlinarith)
        linarith
      exact_mod_cast hlt
    obtain ⟨d₀, hd₀, hptf⟩ := hopt n h L hlen hh1 hhn
    have hd₀_le_d : d₀ ≤ d := by
      have hsqrt_le : Real.sqrt h ≤ (d : ℝ) / c_d' := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hh_le_sq
      have hr : (d₀ : ℝ) ≤ (d : ℝ) := by
        calc (d₀ : ℝ) ≤ c_d * Real.sqrt h := hd₀
          _ ≤ c_d' * Real.sqrt h := by gcongr; exact le_max_left c_d 1
          _ ≤ c_d' * ((d : ℝ) / c_d') := by gcongr
          _ = (d : ℝ) := mul_div_cancel₀ _ (by positivity)
      exact_mod_cast hr
    refine (hptf.mono_degree hd₀_le_d).mono_weight ?_
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hh_ge_half : ((d : ℝ) / c_d') ^ 2 / 2 ≤ (h : ℝ) := by
      have hlt := Nat.lt_floor_add_one (((d : ℝ) / c_d') ^ 2)
      have hh1_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      linarith
    have hnh_le : (n : ℝ) / (h : ℝ) ≤ (2 * c_d' ^ 2) * ((n : ℝ) / (d : ℝ) ^ 2) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < h)]
      have hdiv_eq : (2 * c_d' ^ 2) * ((n : ℝ) / (d : ℝ) ^ 2) * (((d : ℝ) / c_d') ^ 2 / 2) =
          (n : ℝ) := by
        field_simp [show (d : ℝ) ≠ 0 by positivity, show c_d' ≠ 0 by positivity]
      calc (n : ℝ) = (2 * c_d' ^ 2) * ((n : ℝ) / (d : ℝ) ^ 2) * (((d : ℝ) / c_d') ^ 2 / 2) :=
            hdiv_eq.symm
        _ ≤ (2 * c_d' ^ 2) * ((n : ℝ) / (d : ℝ) ^ 2) * (h : ℝ) := by gcongr
    have hsqrt_log_le : Real.sqrt h * Real.log h ≤ 2 * ((d : ℝ) * Real.log d) := by
      have hsqrt_le : Real.sqrt h ≤ (d : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hle1 : ((d : ℝ) / c_d') ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [div_pow]; exact div_le_self (by positivity) (by nlinarith)
        exact hh_le_sq.trans hle1
      have hlog_le : Real.log h ≤ 2 * Real.log d := by
        have hle2 : (h : ℝ) ≤ (d : ℝ) ^ 2 := by
          have hle1 : ((d : ℝ) / c_d') ^ 2 ≤ (d : ℝ) ^ 2 := by
            rw [div_pow]; exact div_le_self (by positivity) (by nlinarith)
          exact hh_le_sq.trans hle1
        calc Real.log h ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log (by positivity) hle2
          _ = 2 * Real.log d := by rw [Real.log_pow]; norm_num
      have hlogh_nn : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh1)
      nlinarith
    have hcw_le : c_w0 * (2 * c_d' ^ 2 + 2) ≤ c_w := le_max_right _ _
    have hnn1 : 0 ≤ (n : ℝ) / (d : ℝ) ^ 2 := by positivity
    have hsum : (n : ℝ) / h + Real.sqrt h * Real.log h ≤
        (2 * c_d' ^ 2 + 2) * ((n : ℝ) / (d : ℝ) ^ 2 + (d : ℝ) * Real.log d) := by
      have h1 : (2 * c_d' ^ 2) * ((n : ℝ) / (d : ℝ) ^ 2) ≤
          (2 * c_d' ^ 2 + 2) * ((n : ℝ) / (d : ℝ) ^ 2) := by nlinarith
      have h2 : 2 * ((d : ℝ) * Real.log d) ≤
          (2 * c_d' ^ 2 + 2) * ((d : ℝ) * Real.log d) := by nlinarith
      linarith
    calc c_w0 * ((n : ℝ) / h + Real.sqrt h * Real.log h)
        ≤ c_w0 * ((2 * c_d' ^ 2 + 2) * ((n : ℝ) / (d : ℝ) ^ 2 + (d : ℝ) * Real.log d)) :=
          mul_le_mul_of_nonneg_left hsum hcw0.le
      _ = (c_w0 * (2 * c_d' ^ 2 + 2)) * ((n : ℝ) / (d : ℝ) ^ 2 + (d : ℝ) * Real.log d) := by ring
      _ ≤ c_w * ((n : ℝ) / (d : ℝ) ^ 2 + (d : ℝ) * Real.log d) :=
          mul_le_mul_of_nonneg_right hcw_le (by positivity)

/-- **Corollary (Section 3, lines 221–223)**:
There exist universal constants `c_d, c_w > 0` such that for every `n ≥ 2` and every decision list
`L` of length `n` on `{0, 1}^n`, `L` is computed by an integer PTF of degree at most
$c_d n^{1/3}$ and weight at most $2^{c_w n^{1/3} \log n}$. -/
theorem cube_root_decisionList_ptf :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ (n : ℕ) (L : DecisionList n), 2 ≤ n → L.length = n →
        ∃ d : ℕ, (d : ℝ) ≤ c_d * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
          IsIntPTFOn Set.univ d
            ((2 : ℝ) ^ (c_w * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n)) L.eval := by
  obtain ⟨c_d, c_w0, hcd, hcw0, hopt⟩ := optimal_decisionList_ptf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c_w : ℝ := c_w0 * (2 / Real.log 2 + 1)
  refine ⟨c_d, c_w, hcd, by positivity, fun n L hn2 hlen => ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (1 : ℝ) ≤ n := by linarith
  -- Choose `h = ⌊n^(2/3)⌋`.
  set h : ℕ := Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3))
  have hrpow23_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : (n : ℝ) ^ ((2 : ℝ) / 3) < 1 := (Nat.floor_eq_zero).mp h0
    linarith)
  have hh_le : (h : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hhn : h < n := by
    have hlt : (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    rw [Real.rpow_one] at hlt
    exact_mod_cast lt_of_le_of_lt hh_le hlt
  obtain ⟨d, hd, hptf⟩ := hopt n h L hlen hh1 hhn
  have hsqrt_le : Real.sqrt h ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    have hexp : ((1 : ℝ) / 3) * ((2 : ℕ) : ℝ) = (2 : ℝ) / 3 := by norm_num
    rw [hexp]
    exact hh_le
  refine ⟨d, hd.trans (by gcongr), hptf.mono_weight ?_⟩
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hh_ge_half : (n : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ (h : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((2 : ℝ) / 3))
    have hh1_r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    linarith
  have hnh_le : (n : ℝ) / h ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < h)]
    have hprod : 2 * (n : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) / 2) = (n : ℝ) := by
      have : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    calc (n : ℝ) = 2 * (n : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) / 2) := hprod.symm
      _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) * (h : ℝ) := by gcongr
  have hlog_le : Real.log h ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast hhn.le)
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn_ge2
  have hterm1 : (n : ℝ) / h ≤ (2 / Real.log 2) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by
    calc (n : ℝ) / h ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := hnh_le
      _ = (2 / Real.log 2) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log 2) := by
          field_simp [hlog2_pos.ne']
      _ ≤ (2 / Real.log 2) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by gcongr
  have hterm2 : Real.sqrt h * Real.log h ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n := by
    have hlogh_nn : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh1)
    exact mul_le_mul hsqrt_le hlog_le hlogh_nn (by positivity)
  simp only [c_w]
  nlinarith

end Papers.arxiv_2207_09371
