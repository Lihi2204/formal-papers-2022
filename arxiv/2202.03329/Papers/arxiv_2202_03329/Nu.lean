module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.NuSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The Mock Theta Function $\nu$: Part Excess, Non-Negativity, and Pentagonal Parity

This module formalizes in Lean under standard Lean axioms Theorem 4.2 (`nuExcess_eq_sum_rank`,
`nuExcess_eq_sum_oddPartCount_sub_one`, `nuExcess_nonneg`), the derivative identity at $z = 1$,
Theorem 4.3 (`card_aNuSet_even_eq_odd_add_pentagonal`), and Corollary 4.4
(`odd_nuExcess_iff_eight_mul_pentagonal`) for `arXiv:2202.03329v2` (Section 4).

## Formalization Notes

None.
-/

public section
open scoped BigOperators Finset
namespace Papers.arxiv_2202_03329
open TauCeti Filter Metric Real
open Finset (card_bij card_image_of_injOn card_insert_of_notMem card_union_of_disjoint
  disjoint_filter disjoint_filter_filter disjoint_left erase_subset even_sum filter_eq_empty_iff
  filter_singleton filter_subset filter_union insert_nonempty le_sup mem_biUnion mem_image
  mem_insert mem_insert_self mem_powerset mem_sdiff mem_union mem_val min'_le min'_mem mul_sum
  notMem_empty prod_congr prod_const prod_mul_distrib prod_one_add prod_pow_eq_pow_sum
  prod_range_succ range_one range_val sdiff_disjoint sdiff_union_of_subset sum_add_distrib
  sum_attach sum_coe_sort sum_congr sum_const sum_eq_multiset_sum sum_fiberwise_of_maps_to
  sum_filter sum_image sum_insert sum_le_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg
  sum_pair sum_range_succ sum_sdiff sum_sub_distrib univ_eq_attach)
open Multiset (card_add card_le_card card_map coe_card coe_nodup count_add count_cons
  count_cons_self count_eq_zero_of_notMem count_erase_of_ne count_filter count_pos count_replicate
  count_replicate_self count_sub eq_of_le_of_card_le filter_add filter_add_not filter_eq_nil
  le_iff_subset length_sort mem_coe mem_of_mem_filter mem_replicate mem_sort mem_toFinset
  nodup_iff_count_le_one pairwise_sort sum_add sum_coe sum_replicate)
private abbrev mulLeL := @mul_le_mul_of_nonneg_left
private abbrev mulLeR := @mul_le_mul_of_nonneg_right
private abbrev Frge := Finset.range
private abbrev Mrep := @Multiset.replicate ℕ

/-- Equality of bivariate partition counts $b_\nu(m, n) = a_{\nu,2}(m, n)$ for all $m, n \ge 0$.
-/
theorem bNuBivar_eq_aNuTwoBivar (m n : ℕ) : bNuBivar m n = aNuTwoBivar m n := by
  rcases lt_or_ge m (n + 2) with hm | hm
  · have hpoly (z : ℂ) : (∑ k ∈ Frge (n + 2), (bNuBivar k n : ℂ) * z ^ k) =
        ∑ k ∈ Frge (n + 2), (aNuTwoBivar k n : ℂ) * z ^ k := by
      have hh : ‖(1 / 2 : ℂ)‖ < 1 := by simp; norm_num
      have hsc {c : ℕ → ℕ → ℕ}
          (hc : Summable fun N ↦ (∑ k ∈ Frge (N + 2), (c k N : ℝ) * ‖z‖ ^ k) * 2⁻¹ ^ N) :
          Summable fun N ↦ ‖∑ k ∈ Frge (N + 2), (c k N : ℂ) * z ^ k‖ * (1 / 2 : ℝ) ^ N := by
        rw [one_div]
        exact hc.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
          mulLeR ((norm_sum_le _ _).trans_eq <| sum_congr rfl fun _ _ ↦ by
            rw [norm_mul, Complex.norm_natCast, norm_pow]) (by positivity)
      exact congrFun (nu_eq_tsum_eq (hsc (by simpa using (bNuBivarSeries_eq_tsum_bNuBivar hh z).1))
        (hsc (by simpa using (aNuTwoBivarSeries_eq_tsum_aNuTwoBivar hh z).1)) fun q hq ↦ by
          have hq1 : ‖q‖ < 1 := hq.trans (by norm_num)
          rw [← (bNuBivarSeries_eq_tsum_bNuBivar hq1 z).2,
            ← (aNuTwoBivarSeries_eq_tsum_aNuTwoBivar hq1 z).2,
            bNuBivarSeries_eq_aNuTwoBivarSeries hq1]) n
    have h0 {c : ℕ → ℂ} : Summable fun k ↦ ‖if k < n + 2 then c k else 0‖ * (1 / 2 : ℝ) ^ k :=
      summable_of_ne_finset_zero (s := Frge (n + 2)) fun k hk ↦ by
        simp [mt Finset.mem_range.mpr hk]
    have hts {c : ℕ → ℂ} (z : ℂ) : (∑' k : ℕ, (if k < n + 2 then c k else 0) * z ^ k) =
        ∑ k ∈ Frge (n + 2), c k * z ^ k := (tsum_eq_sum (s := Frge (n + 2)) fun k hk ↦ by
      simp [mt Finset.mem_range.mpr hk]).trans <|
        sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    exact Nat.cast_injective (R := ℂ) <| by
      simpa [hm] using congrFun (nu_eq_tsum_eq (h0 (c := fun k ↦ (bNuBivar k n : ℂ)))
        (h0 (c := fun k ↦ (aNuTwoBivar k n : ℂ))) fun z _ ↦ by rw [hts, hts, hpoly]) m
  · rw [show bNuBivar m n = 0 by
        rw [bNuBivar_def, Finset.card_eq_zero, filter_eq_empty_iff]
        intro p _ _; have := nParts_le p; omega,
      show aNuTwoBivar m n = 0 by
        rw [aNuTwoBivar_def, Finset.card_eq_zero, filter_eq_empty_iff]
        intro F hF _
        rw [OddFerrersDiagram.numRows_def] at *; have := card_rest_le hF; have := F.firstRow_le
        omega]

/-- Equality of total partition counts $b_\nu(n) = a_{\nu,2}(n)$ for all $n \ge 0$. -/
theorem bNuCount_eq_aNuTwoCount (n : ℕ) : bNuCount n = aNuTwoCount n := by
  have h1 := sum_bNuB_mul n (fun _ ↦ (1 : ℕ)); have h2 := sum_aNu2B_mul n (fun _ ↦ (1 : ℕ))
  simp only [mul_one, sum_const, smul_eq_mul, ← bNuCount_def, ← aNuTwoCount_def] at h1 h2
  rw [← h1, ← h2]; exact sum_congr rfl fun m _ ↦ bNuBivar_eq_aNuTwoBivar m n

/-- Equality of total partition counts $b_\nu(n) = a_\nu(n)$ for all $n \ge 0$. -/
theorem bNuCount_eq_aNuCount (n : ℕ) : bNuCount n = aNuCount n :=
  (bNuCount_eq_aNuTwoCount n).trans (aNuCount_eq_aNuTwoCount n).symm

/-! ### Beck-Type Part-Excess Identities, Non-Negativity, and Derivative Generating Series -/

/-- Combinatorial formula expressing the part excess $c(n)$ as the sum of diagram ranks over
$\mathcal{A}_{\nu,2}(n)$. -/
theorem nuExcess_eq_sum_rank (n : ℕ) : nuExcess n = ∑ F ∈ aNuTwoSet n, F.rank := by
  have hcol : (∑ p ∈ aNuSet n, (p.parts.card : ℤ)) = ∑ F ∈ aNuTwoSet n, (F.numCols : ℤ) := by
    rw [← sum_coe_sort (aNuSet n), ← sum_coe_sort (aNuTwoSet n),
      ← (aNuEquivANuTwo n).sum_comp (fun F : aNuTwoSet n ↦ (F.1.numCols : ℤ))]
    exact sum_congr rfl fun p _ ↦ by rw [OddFerrersDiagram.numCols_def, firstRow_aNuEquivANuTwo]
  have hrow : (∑ p ∈ bNuSet n, (p.numParts : ℤ)) = ∑ F ∈ aNuTwoSet n, (F.numRows : ℤ) := by
    rw [← sum_bNuB_mul n (fun m ↦ (m : ℤ)), ← sum_aNu2B_mul n (fun m ↦ (m : ℤ))]
    exact sum_congr rfl fun m _ ↦ by rw [bNuBivar_eq_aNuTwoBivar]
  rw [nuExcess_def, hcol, hrow, ← sum_sub_distrib]
  exact sum_congr rfl fun F _ ↦ (OddFerrersDiagram.rank_eq_numCols_sub_numRows F).symm

/-- Combinatorial formula expressing the part excess $c(n)$ as
$\sum_{\pi \in \mathcal{A}_\nu(n)} (\ell_o(\pi) - 1)$. -/
theorem nuExcess_eq_sum_oddPartCount_sub_one (n : ℕ) :
    nuExcess n = ∑ p ∈ aNuSet n, ((oddPartCount p : ℤ) - 1) := by
  rw [nuExcess_eq_sum_rank, ← sum_coe_sort (aNuTwoSet n),
    ← (aNuEquivANuTwo n).sum_comp (fun F : aNuTwoSet n ↦ F.1.rank), ← sum_coe_sort (aNuSet n)]
  exact sum_congr rfl fun p _ ↦ rank_aNuEquivANuTwo p

private lemma sum_nonneg_cancel {α : Type*} {S : Finset α} {f : α → ℤ}
    (h : (∃ x₀ ∈ S, ∃ x₁ ∈ S, f x₀ = -1 ∧ f x₁ = 1 ∧ ∀ x ∈ S, f x < 0 → x = x₀) ∨
      ∀ x ∈ S, 0 ≤ f x) : 0 ≤ ∑ x ∈ S, f x := by
  classical
  rcases h with ⟨x₀, hx₀, x₁, hx₁, hf₀, hf₁, huniq⟩ | hnn
  · have hne : x₀ ≠ x₁ := fun he ↦ by rw [he, hf₁] at hf₀; omega
    have hsub : ({x₀, x₁} : Finset α) ⊆ S := fun x hx ↦
      (mem_insert.mp hx).elim (· ▸ hx₀) fun h1 ↦ Finset.mem_singleton.mp h1 ▸ hx₁
    rw [← sum_sdiff hsub, sum_pair hne, hf₀, hf₁, neg_add_cancel, add_zero]
    exact sum_nonneg fun x hx ↦ not_lt.mp fun hlt ↦ (mem_sdiff.mp hx).2
      (mem_insert.mpr (Or.inl (huniq x (mem_sdiff.mp hx).1 hlt)))
  · exact sum_nonneg hnn

/-- Non-negativity $c(n) \ge 0$ for all $n \ge 1$, proved via odd Ferrers diagram conjugation on
$\mathcal{A}_{\nu,2}(n)$. -/
theorem nuExcess_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ nuExcess n := by
  rw [nuExcess_eq_sum_rank]; refine sum_nonneg_cancel ?_
  have hst {F : OddFerrersDiagram n} (hF : F ∈ aNuTwoSet n) (hlt : F.rank < 0) :
      F.rank = -1 ∧ F.rest.parts = (Multiset.range F.firstRow).map (2 * · + 1) ∧
        F.firstRow + F.firstRow ^ 2 = n := by
    have hle := card_rest_le hF; rw [OddFerrersDiagram.rank_def] at hlt ⊢
    have hp : F.rest.parts = (Multiset.range F.firstRow).map (2 * · + 1) :=
      eq_of_le_of_card_le ((le_iff_subset (mem_aNuTwoSet.mp hF)).mpr fun a ha ↦ by
        obtain ⟨m, rfl⟩ := F.rest_odd a ha; have := F.rest_bound _ ha
        exact Multiset.mem_map.mpr ⟨m, Multiset.mem_range.mpr (by omega), rfl⟩) (by simp; omega)
    have hsq (m : ℕ) : ((Multiset.range m).map (2 * · + 1)).sum = m ^ 2 := by
      induction m <;> simp [Multiset.range_succ, *]; ring
    exact ⟨by omega, hp, by have h := F.firstRow_add_sum_rest; rw [hp, hsq] at h; exact h⟩
  by_cases hex : ∃ F ∈ aNuTwoSet n, F.rank < 0
  · obtain ⟨F₀, hF₀, hlt₀⟩ := hex; obtain ⟨hrk₀, hp₀, hn₀⟩ := hst hF₀ hlt₀
    have hm := F₀.one_le_firstRow_of_pos hn
    have hF'_mem : F₀.conjugate ∈ aNuTwoSet n := by
      rw [mem_aNuTwoSet, F₀.conjugate_rest_parts hm, coe_nodup]
      have hlt_c {i j : ℕ} (hij : i < j) (hj : j < F₀.firstRow - 1) :
          (F₀.rest.parts.filter (2 * (j + 1) < ·)).card <
            (F₀.rest.parts.filter (2 * (i + 1) < ·)).card := by
        have ha₀ : 2 * (i + 1) + 1 ∈ F₀.rest.parts :=
          hp₀ ▸ Multiset.mem_map.mpr ⟨i + 1, Multiset.mem_range.mpr (by omega), rfl⟩
        have hle_c : ((2 * (i + 1) + 1) ::ₘ F₀.rest.parts.filter (2 * (j + 1) < ·)) ≤
            F₀.rest.parts.filter (2 * (i + 1) < ·) :=
          (le_iff_subset (((mem_aNuTwoSet.mp hF₀).filter _).cons fun h ↦ by
            have := (Multiset.mem_filter.mp h).2; omega)).mpr fun x hx ↦
            (Multiset.mem_cons.mp hx).elim (· ▸ Multiset.mem_filter.mpr ⟨ha₀, by omega⟩) fun hx' ↦
              Multiset.mem_filter.mpr ⟨(Multiset.mem_filter.mp hx').1,
                by have := (Multiset.mem_filter.mp hx').2; omega⟩
        exact Nat.lt_of_succ_le (by simpa using card_le_card hle_c)
      refine List.nodup_range.map_on fun i hi j hj _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji <;>
        [(have := hlt_c hij (List.mem_range.mp hj); omega); rfl;
          (have := hlt_c hji (List.mem_range.mp hi); omega)]
    exact Or.inl ⟨F₀, hF₀, F₀.conjugate, hF'_mem, hrk₀,
      by rw [F₀.rank_conjugate hm, hrk₀]; norm_num, fun F hF hlt ↦
        OddFerrersDiagram.eq_of_rest_parts_eq (by
          obtain ⟨_, hp, _⟩ := hst hF hlt
          rw [hp, hp₀, show F.firstRow = F₀.firstRow by nlinarith])⟩
  · push Not at hex; exact Or.inr hex

/-- Combinatorial proof of $c(n) \ge 0$ for $n \ge 1$ directly on $\mathcal{A}_\nu(n)$ by
splitting the largest part $2m$ of $(2m, 2m-2, \ldots, 2)$ into $(2m-1, 1)$. -/
theorem nuExcess_nonneg_via_aNuSet {n : ℕ} (hn : 1 ≤ n) : 0 ≤ nuExcess n := by
  rw [nuExcess_eq_sum_oddPartCount_sub_one]; refine sum_nonneg_cancel ?_
  have hst {p : n.Partition} (hp : p ∈ aNuSet n) (h0 : (oddPartCount p : ℤ) - 1 < 0) :
      oddPartCount p = 0 ∧ p.parts = evSt (evenPartCount p) ∧
        evenPartCount p * (evenPartCount p + 1) = n := by
    have ho0 : p.parts.filter Odd = 0 :=
      Multiset.card_eq_zero.mp (by rw [← oddPartCount_def]; omega)
    have hp0 : p.parts = evSt (evenPartCount p) := by
      rw [parts_ev_odd, (mem_aNu_st.mp hp).1, ho0, add_zero]
    exact ⟨by omega, hp0, by rw [← sum_evSt, ← hp0, p.parts_sum]⟩
  by_cases hex : ∃ p ∈ aNuSet n, (oddPartCount p : ℤ) - 1 < 0
  · obtain ⟨p₀, hp₀, hlt₀⟩ := hex; obtain ⟨h0, hparts₀, hn₀⟩ := hst hp₀ hlt₀
    set m := evenPartCount p₀
    have hm1 : 1 ≤ m := by by_contra h; rw [show m = 0 by omega] at hn₀; omega
    obtain ⟨p₁, hp₁, _, _, hfo₁⟩ := mk_mem_aNu (n := n) (ℓ := m - 1) (o := {2 * m - 1, 1})
      (fun a ha ↦ (Multiset.mem_cons.mp ha).elim (· ▸ ⟨m - 1, by omega⟩) fun h1 ↦
        Multiset.mem_singleton.mp h1 ▸ ⟨0, rfl⟩)
      (fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun _ ↦ by omega) fun h1 ↦ by
        rw [Multiset.mem_singleton.mp h1]; omega)
      (by change (m - 1) * (m - 1 + 1) + ((2 * m - 1) ::ₘ {1}).sum = n
          rw [Multiset.sum_cons, Multiset.sum_singleton, Nat.sub_add_cancel hm1]
          have hnm : m * (m + 1) = n := hn₀
          zify [hm1, show 1 ≤ 2 * m by omega] at hnm ⊢; nlinarith)
    exact Or.inl ⟨p₀, hp₀, p₁, hp₁, by simp [h0], by simp [show oddPartCount p₁ = 2 by
        rw [oddPartCount_def, hfo₁]; rfl], fun p hp hlt ↦ Nat.Partition.ext (by
          obtain ⟨_, hpp, _⟩ := hst hp hlt
          rw [hpp, hparts₀, show evenPartCount p = m by nlinarith])⟩
  · push Not at hex; exact Or.inr hex

private lemma ball1_bd {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ∈ ball (1 : ℂ) ((1 - ‖q‖) / 4)) :
    ‖w‖ ≤ 1 + (1 - ‖q‖) / 4 ∧ ‖w‖ ≤ 2 ∧ ‖w * q‖ ≤ (1 + ‖q‖) / 2 := by
  rw [mem_ball, Complex.dist_eq] at hw; have h1 := norm_sub_norm_le w (1 : ℂ); rw [norm_one] at h1
  have hwd : ‖w‖ ≤ 1 + (1 - ‖q‖) / 4 := by linarith
  refine ⟨hwd, by linarith [norm_nonneg q], ?_⟩
  rw [norm_mul]; exact (mulLeR hwd (norm_nonneg q)).trans (by nlinarith [norm_nonneg q])
private lemma deriv_qP_mul {q w : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) (m : ℕ) :
    HasDerivAt (fun z ↦ qPochhammer (z * q) (q ^ 2) m)
      (-qPochhammer (w * q) (q ^ 2) m * ∑ j ∈ Frge m, q ^ (2 * j + 1) / (1 - w * q ^ (2 * j + 1)))
      w := by
  induction m with
  | zero => simpa [qPochhammer_zero] using hasDerivAt_const w (1 : ℂ)
  | succ m ih =>
    have hne := one_sub_ne_zero (by
      rw [show w * q ^ (2 * m + 1) = (w * q) * q ^ (2 * m) by ring]
      exact (nrm_mul_pow_le hq _ (2 * m)).trans_lt hwq : ‖w * q ^ (2 * m + 1)‖ < 1)
    rw [show (fun z ↦ qPochhammer (z * q) (q ^ 2) (m + 1)) = fun z ↦
        qPochhammer (z * q) (q ^ 2) m * (1 - z * q ^ (2 * m + 1)) from
      funext fun _ ↦ by rw [qPochhammer_succ]; ring_nf]
    refine (ih.mul (by
      simpa using ((hasDerivAt_id w).mul_const (q ^ (2 * m + 1))).const_sub (1 : ℂ))).congr_deriv
      ?_
    rw [sum_range_succ, show qPochhammer (w * q) (q ^ 2) (m + 1) = qPochhammer (w * q) (q ^ 2) m *
      (1 - w * q ^ (2 * m + 1)) by rw [qPochhammer_succ]; ring_nf]; field_simp [hne]; ring

/-- Analytic derivative formula
$\left.\frac{\partial}{\partial z}(A_\nu(z; q) - B_\nu(z; q))\right|_{z=1} =
\sum_{k=0}^\infty \frac{q^{k^2+k}}{(q; q^2)_{k+1}}\left(\left(\sum_{j=0}^k
\frac{q^{2j+1}}{1 - q^{2j+1}}\right) - 1\right)$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_aNuBivarSeries_sub_bNuBivarSeries_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z ↦ aNuBivarSeries z q - bNuBivarSeries z q)
      (∑' k : ℕ, (q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1)) *
        ((∑ j ∈ Finset.range (k + 1), q ^ (2 * j + 1) / (1 - q ^ (2 * j + 1))) - 1)) 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  set δ : ℝ := (1 - ‖q‖) / 4; set r : ℝ := (1 + ‖q‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg q]
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨c₀_pos, _⟩ := norm_qP_ge hr0 hr1 hq2 (Complex.norm_of_nonneg hr0).le 0
  set c₀ := qPochhammerInf r ‖q ^ 2‖
  have hc₀ {w : ℂ} (hwr : ‖w * q‖ ≤ r) (m : ℕ) : c₀ ≤ ‖qPochhammer (w * q) (q ^ 2) m‖ :=
    (norm_qP_ge hr0 hr1 hq2 hwr m).2
  obtain ⟨B₄, _, hB₄⟩ := pow_q2_bd hq 4 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let g : ℕ → ℂ → ℂ := fun k z ↦ z ^ k * q ^ (k ^ 2 + k) / qPochhammer (z * q) (q ^ 2) (k + 1) -
    z ^ (k + 1) * q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1)
  let S : ℕ → ℂ → ℂ := fun k w ↦ ∑ j ∈ Frge (k + 1), q ^ (2 * j + 1) / (1 - w * q ^ (2 * j + 1))
  let g' : ℕ → ℂ → ℂ := fun k w ↦ ((k : ℂ) * w ^ (k - 1) + w ^ k * S k w) *
      (q ^ (k ^ 2 + k) / qPochhammer (w * q) (q ^ 2) (k + 1)) -
    ((k + 1 : ℂ) * w ^ k) * (q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1))
  have h1m : (1 : ℂ) ∈ ball (1 : ℂ) δ := mem_ball_self hδ
  have hgs1 : Summable (fun k ↦ g k 1) :=
    ((summable_bNuDiv hq 1).sub (summable_bNuDiv hq 1)).congr fun k ↦ by dsimp [g]; simp
  have hmain : HasDerivAt (fun z ↦ ∑' k, g k z) (∑' k, g' k 1) 1 := by
    refine hasDerivAt_tsum_of_isPreconnected
      ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        ((2 + 1 / (1 - r)) / c₀ * B₄)) isOpen_ball (convex_ball (1 : ℂ) δ).isPreconnected
      (fun k w hw ↦ ?_) (fun k w hw ↦ ?_) h1m hgs1 h1m
    · obtain ⟨_, _, hwr⟩ := ball1_bd hq hw
      have hne : qPochhammer (w * q) (q ^ 2) (k + 1) ≠ 0 := fun h0 ↦ by
        have := hc₀ hwr (k + 1); rw [h0, norm_zero] at this; linarith [c₀_pos]
      refine ((((hasDerivAt_pow k w).mul_const (q ^ (k ^ 2 + k))).div
        (deriv_qP_mul hq (hwr.trans_lt hr1) (k + 1)) hne).congr_deriv
        (by dsimp [S]; field_simp [hne]; ring : _ = ((k : ℂ) * w ^ (k - 1) + w ^ k * S k w) *
          (q ^ (k ^ 2 + k) / qPochhammer (w * q) (q ^ 2) (k + 1)))).sub ?_
      simp_rw [mul_div_assoc]
      exact ((hasDerivAt_pow (k + 1) w).mul_const _).congr_deriv (by push_cast; simp)
    · obtain ⟨_, hw2, hwr⟩ := ball1_bd hq hw
      have hk4 : (k + 1 : ℝ) * 2 ^ k ≤ 4 ^ k := (mulLeR (by norm_cast; exact Nat.lt_two_pow_self
        : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k) (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
      have hw_p {m : ℕ} (hm : m ≤ k) : ‖w ^ m‖ ≤ 2 ^ k := norm_pow w m ▸
        (pow_le_pow_left₀ (norm_nonneg w) hw2 m).trans (pow_le_pow_right₀ (by norm_num) hm)
      have hS_le : ‖S k w‖ ≤ (k + 1 : ℝ) * (1 / (1 - r)) := ((norm_sum_le _ _).trans
        (sum_le_sum (g := fun _ ↦ 1 / (1 - r)) fun j _ ↦ by
          have hj1 : ‖w * q ^ (2 * j + 1)‖ ≤ r := by
            rw [show w * q ^ (2 * j + 1) = (w * q) * q ^ (2 * j) by ring]
            exact (nrm_mul_pow_le hq _ (2 * j)).trans hwr
          have := norm_sub_norm_le (1 : ℂ) (w * q ^ (2 * j + 1)); rw [norm_one] at this
          rw [norm_div, norm_pow]; exact div_le_div₀ zero_le_one (pow_le_one₀
            (norm_nonneg q) hq.le) (sub_pos.mpr hr1) (by linarith))).trans_eq (by simp)
      have hp_d {u : ℂ} (hur : ‖u * q‖ ≤ r) :
          ‖q ^ (k ^ 2 + k) / qPochhammer (u * q) (q ^ 2) (k + 1)‖ ≤ ‖q‖ ^ (k ^ 2 + k) / c₀ := by
        rw [norm_div, norm_pow]; exact div_le_div₀ (by positivity) le_rfl c₀_pos (hc₀ hur (k + 1))
      have ht1 : ‖(k : ℂ) * w ^ (k - 1) + w ^ k * S k w‖ ≤ (1 + 1 / (1 - r)) * 4 ^ k := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast, norm_mul]
        exact (add_le_add (mul_le_mul (by linarith : (k : ℝ) ≤ k + 1) (hw_p (Nat.sub_le k 1))
          (norm_nonneg _) (by positivity)) (mul_le_mul (hw_p le_rfl) hS_le (norm_nonneg _)
          (by positivity))).trans <| (by ring : _ = (1 + 1 / (1 - r)) *
            ((k + 1 : ℝ) * 2 ^ k)).trans_le <| mulLeL hk4 (by have := sub_pos.mpr hr1; positivity)
      have ht2 : ‖(k + 1 : ℂ) * w ^ k‖ ≤ 4 ^ k := by
        rw [norm_mul, show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
          Complex.norm_natCast, Nat.cast_add_one]
        exact (mulLeL (hw_p le_rfl) (by positivity)).trans hk4
      have h4q : (4 : ℝ) ^ k * ‖q‖ ^ (k ^ 2 + k) ≤ B₄ * (1 / 2 : ℝ) ^ k := (mulLeL
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_add_right _ _)) (by positivity)).trans
        (by simpa [show max (1 : ℝ) 4 = 4 by norm_num] using hB₄ k)
      have hpos : 0 ≤ (2 + 1 / (1 - r)) / c₀ :=
        div_nonneg (by have := sub_pos.mpr hr1; positivity) c₀_pos.le
      refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
      exact (add_le_add (mul_le_mul ht1 (hp_d hwr) (norm_nonneg _)
          (by have := sub_pos.mpr hr1; positivity))
        (mul_le_mul ht2 (by simpa using hp_d (ball1_bd hq h1m).2.2) (norm_nonneg _)
          (by positivity))).trans <| (by ring : _ = (2 + 1 / (1 - r)) / c₀ *
            (4 ^ k * ‖q‖ ^ (k ^ 2 + k))).trans_le <| (mulLeL h4q hpos).trans_eq (by ring)
  have hev : (fun z ↦ aNuBivarSeries z q - bNuBivarSeries z q) =ᶠ[nhds 1]
      fun z ↦ ∑' k, g k z := by
    filter_upwards [ball_mem_nhds (1 : ℂ) hδ] with w hw
    rw [aNuBivarSeries_def, bNuBivarSeries_eq_tsum_div hq w,
      ← (sum_aNuT hq hr0 hr1 (ball1_bd hq hw).2.2).1.tsum_sub (summable_bNuDiv hq w)]
  exact (hmain.congr_of_eventuallyEq hev).congr_deriv <|
    tsum_congr fun k ↦ by dsimp [g', S]; simp only [one_pow, one_mul]; ring

private lemma deriv_bivar_poly {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (hsR : ∀ {R : ℝ}, 0 ≤ R → R * ‖q‖ < 1 →
      Summable fun n : ℕ ↦ (∑ m ∈ Frge (M n), (c m n : ℝ) * R ^ m) * ‖q‖ ^ n) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Frge (M n), (c m n : ℂ) * (m : ℂ)) * q ^ n) ∧
      HasDerivAt (fun z ↦ ∑' n : ℕ, (∑ m ∈ Frge (M n), (c m n : ℂ) * z ^ m) * q ^ n)
        (∑' n : ℕ, (∑ m ∈ Frge (M n), (c m n : ℂ) * (m : ℂ)) * q ^ n) 1 := by
  set δ : ℝ := (1 - ‖q‖) / 4; have hδ : 0 < δ := by dsimp [δ]; linarith
  set R₀ : ℝ := 1 + 2 * δ
  have hu := (hsR (R := R₀) (by positivity)
    (by dsimp [R₀, δ]; nlinarith [norm_nonneg q])).mul_left (1 / δ)
  have hg1 : Summable fun n ↦ (∑ m ∈ Frge (M n), (c m n : ℂ) * (1 : ℂ) ^ m) * q ^ n :=
    Summable.of_norm_bounded (hsR zero_le_one (by simpa using hq)) fun n ↦ by
      rw [norm_mul, norm_pow]; exact mulLeR
        ((norm_sum_le _ _).trans_eq <| sum_congr rfl fun _ _ ↦ by simp) (by positivity)
  have hmp (m : ℕ) : (m : ℝ) * δ * (1 + δ) ^ (m - 1) ≤ R₀ ^ m := by
    rcases m with _ | k; · simp
    simp only [Nat.add_sub_cancel]; induction k with | zero => simp [R₀]; linarith | succ k ih =>
      have hp := pow_le_pow_left₀ (by positivity) (by dsimp [R₀]; linarith : 1 + δ ≤ R₀) (k + 1)
      have h1 : ((k + 1 + 1 : ℕ) : ℝ) * δ * (1 + δ) ^ (k + 1) =
          ((k + 1 : ℕ) : ℝ) * δ * (1 + δ) ^ k * (1 + δ) + δ * (1 + δ) ^ (k + 1) := by
        push_cast; rw [pow_succ]; ring
      rw [h1, pow_succ R₀ (k + 1)]; dsimp [R₀] at ih hp ⊢
      nlinarith [(by positivity : 0 ≤ 1 + δ), (by positivity : 0 < δ)]
  have hg'_b (n : ℕ) (w : ℂ) (hw : w ∈ ball (1 : ℂ) δ) :
      ‖(∑ m ∈ Frge (M n), (c m n : ℂ) * ((m : ℂ) * w ^ (m - 1))) * q ^ n‖ ≤
        (1 / δ) * ((∑ m ∈ Frge (M n), (c m n : ℝ) * R₀ ^ m) * ‖q‖ ^ n) := by
    rw [norm_mul, norm_pow, ← mul_assoc, mul_sum]
    refine mulLeR ((norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
    have hm_le : (m : ℝ) * ‖w‖ ^ (m - 1) ≤ (1 / δ) * R₀ ^ m := by
      rw [one_div_mul_eq_div, le_div_iff₀ hδ]
      linarith [hmp m, mulLeL (pow_le_pow_left₀ (norm_nonneg w) (ball1_bd hq hw).1 (m - 1))
        (by positivity : 0 ≤ (m : ℝ) * δ)]
    exact (mulLeL hm_le (by positivity)).trans_eq (by ring)
  exact ⟨Summable.of_norm_bounded hu fun n ↦ by simpa using hg'_b n 1 (mem_ball_self hδ),
    (hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (1 : ℂ) δ).isPreconnected
      (fun n w _ ↦ (HasDerivAt.fun_sum fun m _ ↦
        (hasDerivAt_pow m w).const_mul (c m n : ℂ)).mul_const (q ^ n))
      hg'_b (mem_ball_self hδ) hg1 (mem_ball_self hδ)).congr_deriv (tsum_congr fun _ ↦ by simp)⟩

/-- Equality between the generating series $\sum_{n=0}^\infty c(n) q^n$ of the part excess
`nuExcess n` and the $q$-hypergeometric derivative expansion at $z = 1$ for $\lVert q \rVert < 1$.
-/
theorem tsum_nuExcess_eq_tsum_qPochhammer_deriv {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (nuExcess n : ℂ) * q ^ n) =
      ∑' k : ℕ, (q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1)) *
        ((∑ j ∈ Finset.range (k + 1), q ^ (2 * j + 1) / (1 - q ^ (2 * j + 1))) - 1) := by
  set δ : ℝ := (1 - ‖q‖) / 4; have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨hsum_dA, hdA⟩ := deriv_bivar_poly hq aNuBivar (· + 1) fun {R} hR0 _ ↦ by
    simpa [abs_of_nonneg hR0] using (aNuBivarSeries_eq_tsum_aNuBivar hq (z := (R : ℂ))
      (by rwa [norm_mul, Complex.norm_of_nonneg hR0])).1
  obtain ⟨hsum_dB, hdB⟩ := deriv_bivar_poly hq bNuBivar (· + 2) fun {R} hR0 _ ↦ by
    simpa [abs_of_nonneg hR0] using (bNuBivarSeries_eq_tsum_bNuBivar hq (R : ℂ)).1
  have hev : (fun z ↦ aNuBivarSeries z q - bNuBivarSeries z q) =ᶠ[nhds 1]
      fun z ↦ (∑' n : ℕ, (∑ m ∈ Frge (n + 1), (aNuBivar m n : ℂ) * z ^ m) * q ^ n) -
        ∑' n : ℕ, (∑ m ∈ Frge (n + 2), (bNuBivar m n : ℂ) * z ^ m) * q ^ n := by
    filter_upwards [ball_mem_nhds (1 : ℂ) hδ] with w hw
    rw [(aNuBivarSeries_eq_tsum_aNuBivar hq ((ball1_bd hq hw).2.2.trans_lt (by linarith))).2,
      (bNuBivarSeries_eq_tsum_bNuBivar hq w).2]
  have hval_eq :
      (∑' n : ℕ, (∑ m ∈ Frge (n + 1), (aNuBivar m n : ℂ) * (m : ℂ)) * q ^ n) -
        (∑' n : ℕ, (∑ m ∈ Frge (n + 2), (bNuBivar m n : ℂ) * (m : ℂ)) * q ^ n) =
        ∑' n : ℕ, (nuExcess n : ℂ) * q ^ n := by
    rw [← hsum_dA.tsum_sub hsum_dB]; refine tsum_congr fun n ↦ ?_
    rw [← sub_mul, sum_aNuB_mul n (fun m ↦ (m : ℂ)), sum_bNuB_mul n (fun m ↦ (m : ℂ)),
      nuExcess_def]; push_cast; rfl
  exact hval_eq ▸ ((hdA.sub hdB).congr_of_eventuallyEq hev).unique
    (hasDerivAt_aNuBivarSeries_sub_bNuBivarSeries_one hq)

/-! ### Franklin-Type Involution and Pentagonal Parity Theorems -/

private lemma pent_disjoint (j₁ j₂ : ℕ) : 3 * j₁ ^ 2 + 2 * j₁ ≠ 3 * j₂ ^ 2 + 4 * j₂ + 1 := by
  intro h
  have h1 : 3 * j₁ + 1 ≤ 3 * j₂ + 2 := by nlinarith
  have h2 : 3 * j₂ + 2 ≤ 3 * j₁ + 1 := by nlinarith
  omega

/-- Generalized pentagonal error term $e(n) \in \{1, -1, 0\}$, equal to $1$ if $n = 3j^2 + 2j$ for
some $j \ge 0$, $-1$ if $n = 3j^2 + 4j + 1$ for some $j \ge 0$, and $0$ otherwise. -/
noncomputable def nuPentagonalError (n : ℕ) : ℤ := by
  classical exact if ∃ j : ℕ, n = 3 * j ^ 2 + 2 * j then 1
    else if ∃ j : ℕ, n = 3 * j ^ 2 + 4 * j + 1 then -1 else 0

/-- Definitional unfolding of `nuPentagonalError`. -/
theorem nuPentagonalError_def (n : ℕ) : nuPentagonalError n = by
    classical exact if ∃ j : ℕ, n = 3 * j ^ 2 + 2 * j then 1
      else if ∃ j : ℕ, n = 3 * j ^ 2 + 4 * j + 1 then -1 else 0 := by rfl

/-- Exceptional subset $\widetilde{\mathcal{A}}_\nu(n) \subseteq \mathcal{A}_\nu(n)$ consisting of
partitions $\pi \in \mathcal{A}_\nu(n)$ whose odd parts form $(2\ell_e(\pi) + 1)^m$ with
$m \in \{\ell_e(\pi), \ell_e(\pi) + 1\}$. -/
def tildeANuSet (n : ℕ) : Finset n.Partition := (aNuSet n).filter fun p ↦
  let j := evenPartCount p
  p.parts.filter Odd = Multiset.replicate j (2 * j + 1) ∨
    p.parts.filter Odd = Multiset.replicate (j + 1) (2 * j + 1)

/-- Definitional unfolding of `tildeANuSet`. -/
theorem tildeANuSet_def (n : ℕ) : tildeANuSet n = (aNuSet n).filter fun p ↦
    let j := evenPartCount p
    p.parts.filter Odd = Multiset.replicate j (2 * j + 1) ∨
      p.parts.filter Odd = Multiset.replicate (j + 1) (2 * j + 1) := by rfl

/-- Membership characterization for `tildeANuSet`. -/
@[simp] theorem mem_tildeANuSet {n : ℕ} {p : n.Partition} : p ∈ tildeANuSet n ↔ p ∈ aNuSet n ∧
    (p.parts.filter Odd = Multiset.replicate (evenPartCount p) (2 * evenPartCount p + 1) ∨
      p.parts.filter Odd =
        Multiset.replicate (evenPartCount p + 1) (2 * evenPartCount p + 1)) := by
  simp only [tildeANuSet_def, Finset.mem_filter]

private lemma mk_tilde (n j m : ℕ) (hn : j * (j + 1) + m * (2 * j + 1) = n) :
    ∃ p : n.Partition, p ∈ aNuSet n ∧ p.parts = evSt j + Mrep m (2 * j + 1) ∧
      evenPartCount p = j ∧ p.parts.filter Odd = Mrep m (2 * j + 1) :=
  mk_mem_aNu (fun _ ha ↦ (mem_replicate.mp ha).2 ▸ ⟨j, rfl⟩)
    (fun _ ha ↦ by rw [(mem_replicate.mp ha).2]) (by rw [sum_replicate, smul_eq_mul, hn])
private lemma not_tilde_of {n j' : ℕ} {o' : Multiset ℕ} {q : n.Partition}
    (hbad : ∀ r, o' = Mrep r (2 * j' + 1) → r ≠ j' ∧ r ≠ j' + 1)
    (hqj : evenPartCount q = j') (hqo : q.parts.filter Odd = o') : q ∉ tildeANuSet n :=
  fun ht ↦ ((mem_tildeANuSet.mp ht).2.elim (fun h ↦ (hbad j' (by rwa [hqj, hqo] at h)).1 rfl)
    fun h ↦ (hbad (j' + 1) (by rwa [hqj, hqo] at h)).2 rfl)
private lemma cnt_erase (a b : ℕ) (s : Multiset ℕ) :
    (s.erase b).count a = s.count a - if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [h, count_erase_of_ne]
private def franklinCondI {n : ℕ} (p : n.Partition) : Prop :=
  ∀ a ∈ p.parts.filter Odd, 2 * (p.parts.filter Odd).count (2 * evenPartCount p + 1) + 1 ≤ a
private instance instDecidableFranklinCondI {n : ℕ} (p : n.Partition) :
    Decidable (franklinCondI p) := inferInstanceAs (Decidable (∀ a ∈ p.parts.filter Odd,
  2 * (p.parts.filter Odd).count (2 * evenPartCount p + 1) + 1 ≤ a))
private def franklinParts {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  let j := evenPartCount p; let o := p.parts.filter Odd
  let m := o.count (2 * j + 1); let o_lt := o.filter (· < 2 * j + 1)
  if hI : franklinCondI p then evSt (j - 1) + (Mrep (m + 1) (2 * j - 1) + (2 * m + 1) ::ₘ o_lt)
  else
    have hne : o.toFinset.Nonempty := by
      rw [franklinCondI] at hI; push Not at hI
      obtain ⟨a, ha, _⟩ := hI; exact ⟨a, mem_toFinset.mpr ha⟩
    let s := o.toFinset.min' hne
    evSt (j + 1) +
      (Mrep (s / 2) (2 * j + 3) + (((o.erase (2 * j + 1)).erase s) - Mrep (s / 2) (2 * j + 1)))
private lemma franklin_split_odd {n : ℕ} {p : n.Partition} (hpm : p ∈ aNuSet n) :
    let j := evenPartCount p; let o := p.parts.filter Odd
    o = Mrep (o.count (2 * j + 1)) (2 * j + 1) + o.filter (· < 2 * j + 1) ∧
      j * (j + 1) + o.sum = n ∧ p.parts.card = j + o.card ∧ evSt j + o = p.parts := by
  intro j o; have hle := (mem_aNu_st.mp hpm).2; refine ⟨?_, ?_, ?_, ?_⟩
  · ext a; simp only [count_add, count_replicate, count_filter]
    rcases eq_or_ne (2 * j + 1) a with rfl | hne; · simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_add]
    by_cases hlt : a < 2 * j + 1; · simp [hlt]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    exact count_eq_zero_of_notMem fun hm ↦ by have := hle a hm; omega
  · rw [← sum_evSt, ← (mem_aNu_st.mp hpm).1, ← sum_add, ← parts_ev_odd, p.parts_sum]
  · rw [← oddPartCount_add_evenPartCount p, oddPartCount_def, add_comm]
  · rw [← (mem_aNu_st.mp hpm).1, ← parts_ev_odd]
private lemma franklin_spec {n : ℕ} (p : ↑(aNuSet n \ tildeANuSet n)) :
    ∃ q : ↑(aNuSet n \ tildeANuSet n), q.1.parts = franklinParts p.1 ∧
      franklinParts q.1 = p.1.parts ∧ (Odd q.1.parts.card ↔ Even p.1.parts.card) := by
  classical obtain ⟨hpm, hpn⟩ := mem_sdiff.mp p.2
  let j := evenPartCount p.1; let o := p.1.parts.filter Odd
  let m := o.count (2 * j + 1); let o_lt := o.filter (· < 2 * j + 1)
  have hod : ∀ a ∈ o, Odd a := fun _ ha ↦ (Multiset.mem_filter.mp ha).2
  have hle : ∀ a ∈ o, a ≤ 2 * j + 1 := (mem_aNu_st.mp hpm).2
  obtain ⟨heq, hsum, hcrd, hrec⟩ := franklin_split_odd hpm
  have heq' : o = Mrep m (2 * j + 1) + o_lt := heq
  have hcrd' : p.1.parts.card = j + o.card := hcrd; have hrec' : evSt j + o = p.1.parts := hrec
  by_cases hI : franklinCondI p.1
  · have hI' : ∀ a ∈ o, 2 * m + 1 ≤ a := hI
    have hmj : m < j := by_contra fun hge ↦ by
      have h0 : o_lt = 0 := filter_eq_nil.mpr fun a ha _ ↦ by have := hI' a ha; omega
      have hme : m = j := (Nat.eq_zero_or_pos m).elim (by omega) fun hp ↦ by
        have := hI' _ (count_pos.mp hp); omega
      exact hpn (mem_tildeANuSet.mpr ⟨hpm, Or.inl (heq'.trans <| by rw [h0, add_zero, hme])⟩)
    let o' := Mrep (m + 1) (2 * j - 1) + (2 * m + 1) ::ₘ o_lt
    have hm_mem : 2 * m + 1 ∈ o' := Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
    have hs' : (j - 1) * (j - 1 + 1) + o'.sum = n := by
      have hos : o.sum = m * (2 * j + 1) + o_lt.sum := by
        conv_lhs => rw [heq']; rw [sum_add, sum_replicate, smul_eq_mul]
      have hje : (j - 1) * (j - 1 + 1) + (m + 1) * (2 * j - 1) + (2 * m + 1) =
          j * (j + 1) + m * (2 * j + 1) := by
        zify [show 1 ≤ j by omega, show 1 ≤ 2 * j by omega]; nlinarith
      dsimp only [o']; rw [sum_add, sum_replicate, smul_eq_mul, Multiset.sum_cons]
      have hsum' : j * (j + 1) + o.sum = n := hsum; linarith
    obtain ⟨q₀, hqm, hqp, hqj, hqo⟩ := mk_mem_aNu (o := o')
      (fun a ha ↦ (Multiset.mem_add.mp ha).elim
        (fun hr ↦ (mem_replicate.mp hr).2 ▸ ⟨j - 1, by omega⟩)
        fun hc ↦ (Multiset.mem_cons.mp hc).elim (· ▸ ⟨m, rfl⟩)
          fun h ↦ hod a (mem_of_mem_filter h))
      (fun a ha ↦ (Multiset.mem_add.mp ha).elim
        (fun hr ↦ by have := (mem_replicate.mp hr).2; omega)
        fun hc ↦ (Multiset.mem_cons.mp hc).elim (fun _ ↦ by omega) fun hlt ↦ by
          obtain ⟨h, _⟩ := Multiset.mem_filter.mp hlt; obtain ⟨_, rfl⟩ := hod a h; omega) hs'
    have hqn := not_tilde_of (fun r hr ↦ by
      have h2m : 2 * m + 1 = 2 * (j - 1) + 1 := (mem_replicate.mp (hr ▸ hm_mem)).2
      have hc := congrArg (Multiset.count (2 * (j - 1) + 1)) hr; rw [count_replicate_self] at hc
      have hcnt : m + 2 ≤ o'.count (2 * (j - 1) + 1) := by
        dsimp only [o']; rw [count_add, count_replicate,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 * j - 1 = 2 * (j - 1) + 1) h,
          ← h2m, count_cons_self]; omega
      exact ⟨by omega, by omega⟩) hqj hqo
    have hIq : ¬ franklinCondI q₀ := fun hc ↦ by
      have := hc (2 * m + 1) (hqo ▸ hm_mem)
      rw [hqj, hqo, show 2 * (j - 1) + 1 = 2 * j - 1 by omega] at this
      have : m + 1 ≤ o'.count (2 * j - 1) := by
        dsimp only [o']; rw [count_add, count_replicate_self]; omega
      omega
    have hmq (hne : o'.toFinset.Nonempty) : o'.toFinset.min' hne = 2 * m + 1 := le_antisymm
      (min'_le _ _ (mem_toFinset.mpr hm_mem)) (Finset.le_min' _ _ _ fun a ha ↦
        (Multiset.mem_add.mp (mem_toFinset.mp ha)).elim
          (fun hr ↦ by have := (mem_replicate.mp hr).2; omega)
          fun hc ↦ (Multiset.mem_cons.mp hc).elim
            (fun _ ↦ by omega) fun h ↦ hI' a (mem_of_mem_filter h))
    have hfp2 : franklinParts q₀ = p.1.parts := by
      dsimp only [franklinParts]; rw [dite_eq_right_of_eq_false (eq_false hIq)]
      simp only [hqj, hqo, hmq, show (2 * m + 1) / 2 = m by omega, show j - 1 + 1 = j by omega,
        show 2 * (j - 1) + 3 = 2 * j + 1 by omega, show 2 * (j - 1) + 1 = 2 * j - 1 by omega]
      rw [show ((o'.erase (2 * j - 1)).erase (2 * m + 1)) - Mrep m (2 * j - 1) = o_lt by
        ext a; dsimp only [o']
        simp only [count_sub, cnt_erase, count_add, count_replicate, count_cons]
        split_ifs <;> omega, ← heq']; exact hrec'
    exact ⟨⟨q₀, mem_sdiff.mpr ⟨hqm, hqn⟩⟩,
      hqp.trans (dite_eq_left_of_eq_true (eq_true hI) : franklinParts p.1 = _).symm, hfp2, by
      dsimp only; rw [show q₀.parts.card = p.1.parts.card + 1 by
        rw [hqp, hcrd', heq']; simp [card_evSt, o']; omega, Nat.odd_add_one,
        Nat.not_odd_iff_even]⟩
  · have hnI : ¬ ∀ a ∈ o, 2 * m + 1 ≤ a := hI; push Not at hnI
    have hne : o.toFinset.Nonempty := let ⟨a, ha, _⟩ := hnI; ⟨a, mem_toFinset.mpr ha⟩
    let s := o.toFinset.min' hne; let r := s / 2
    have hsm : s ∈ o := mem_toFinset.mp (min'_mem _ hne)
    have hsn : ∀ a ∈ o, s ≤ a := fun a ha ↦ min'_le _ a (mem_toFinset.mpr ha)
    have hse : s = 2 * r + 1 := by obtain ⟨_, _⟩ := hod s hsm; dsimp [r]; omega
    have hrm : r < m := by obtain ⟨a, ha, _⟩ := hnI; have := hsn a ha; omega
    have hrj : r ≤ j := by have := hle s hsm; omega
    have hmg : (if s = 2 * j + 1 then r + 2 else r + 1) ≤ m := by
      split_ifs with hsj
      · have h0 : o_lt = 0 := filter_eq_nil.mpr fun a ha _ ↦ by have := hsn a ha; omega
        by_contra; refine hpn (mem_tildeANuSet.mpr ⟨hpm, Or.inr (heq'.trans ?_)⟩)
        rw [h0, add_zero, show m = j + 1 by omega]
      · omega
    let o_rem := ((o.erase (2 * j + 1)).erase s) - Mrep r (2 * j + 1)
    have hrc : o = Mrep (r + 1) (2 * j + 1) + s ::ₘ o_rem := by
      ext a; dsimp only [o_rem]; simp only [count_add, count_replicate, count_cons, count_sub,
        cnt_erase]
      have hcs : a = s → 1 ≤ o.count a := fun h ↦ h ▸ count_pos.mpr hsm
      have hcj : a = 2 * j + 1 → o.count a = m := fun h ↦ h ▸ rfl
      split_ifs at hmg ⊢ <;> (try { have := hcs ‹_›; try { have := hcj ‹_› }; omega }) <;>
        (try { have := hcj ‹_›; omega }) <;> omega
    have hrs : ∀ a ∈ o_rem, a ∈ o := fun a ha ↦
      hrc ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem ha))
    let o'' := Mrep r (2 * (j + 1) + 1) + o_rem
    have hs'' : (j + 1) * (j + 1 + 1) + o''.sum = n := by
      have hos2 : o.sum = (r + 1) * (2 * j + 1) + (2 * r + 1 + o_rem.sum) := by
        conv_lhs => rw [hrc]; rw [sum_add, sum_replicate, smul_eq_mul, Multiset.sum_cons, hse]
      have hsum' : j * (j + 1) + o.sum = n := hsum
      dsimp only [o'']; rw [sum_add, sum_replicate, smul_eq_mul]; linarith
    obtain ⟨q₀, hqm, hqp, hqj, hqo⟩ := mk_mem_aNu (o := o'')
      (fun a ha ↦ (Multiset.mem_add.mp ha).elim (fun hr ↦ (mem_replicate.mp hr).2 ▸ ⟨j + 1, rfl⟩)
        fun hm ↦ hod a (hrs a hm)) (fun a ha ↦ (Multiset.mem_add.mp ha).elim (fun hr ↦ by
        have := (mem_replicate.mp hr).2; omega) fun hm ↦ by have := hle a (hrs a hm); omega) hs''
    have hc'' : o''.count (2 * (j + 1) + 1) = r := by dsimp only [o'']; rw [count_add,
      count_replicate_self, count_eq_zero_of_notMem fun hm ↦ by have := hle _ (hrs _ hm); omega,
      add_zero]
    have hqn := not_tilde_of (fun k hk ↦ by
      have hc := congrArg (Multiset.count (2 * (j + 1) + 1)) hk
      rw [hc'', count_replicate_self] at hc; exact ⟨by omega, by omega⟩) hqj hqo
    have hIq : franklinCondI q₀ := fun a ha ↦ by
      rw [hqj, hqo, hc'']; rw [hqo] at ha
      exact (Multiset.mem_add.mp ha).elim (fun hr ↦ by have := (mem_replicate.mp hr).2; omega)
        fun hm ↦ by have := hsn a (hrs a hm); omega
    have hflt : o''.filter (· < 2 * (j + 1) + 1) = o_rem := by dsimp only [o'']; rw [filter_add,
      filter_eq_nil.mpr fun a ha _ ↦ by have := (mem_replicate.mp ha).2; omega, zero_add,
      Multiset.filter_eq_self.mpr fun a ha ↦ by have := hle a (hrs a ha); omega]
    have hfp2 : franklinParts q₀ = p.1.parts := by
      dsimp only [franklinParts]; rw [dite_eq_left_of_eq_true (eq_true hIq), hqj, hqo,
        Nat.add_sub_cancel, hc'', hflt, show 2 * (j + 1) - 1 = 2 * j + 1 by omega, ← hse, ← hrc]
      exact hrec'
    exact ⟨⟨q₀, mem_sdiff.mpr ⟨hqm, hqn⟩⟩,
      hqp.trans (dite_eq_right_of_eq_false (eq_false hI) : franklinParts p.1 = _).symm, hfp2, by
      dsimp only; rw [← (by rw [hqp, hcrd', hrc]; simp [card_evSt, o'']; omega :
        q₀.parts.card + 1 = p.1.parts.card), Nat.even_add_one, Nat.not_even_iff_odd]⟩
private noncomputable def franklinFun {n : ℕ} (p : ↑(aNuSet n \ tildeANuSet n)) :
    ↑(aNuSet n \ tildeANuSet n) := (franklin_spec p).choose

/-- Parity-reversing Franklin-type involution on
$\mathcal{A}_\nu(n) \setminus \widetilde{\mathcal{A}}_\nu(n)$. -/
noncomputable def nuFranklinInvolution (n : ℕ) :
    ↑(aNuSet n \ tildeANuSet n) ≃ ↑(aNuSet n \ tildeANuSet n) where
  toFun := franklinFun; invFun := franklinFun
  left_inv p := Subtype.ext <| Nat.Partition.ext <|
    (franklin_spec (franklinFun p)).choose_spec.1.trans (franklin_spec p).choose_spec.2.1
  right_inv p := Subtype.ext <| Nat.Partition.ext <|
    (franklin_spec (franklinFun p)).choose_spec.1.trans (franklin_spec p).choose_spec.2.1

/-- `nuFranklinInvolution` flips the parity of the total number of parts. -/
theorem odd_card_nuFranklinInvolution_iff {n : ℕ} (p : ↑(aNuSet n \ tildeANuSet n)) :
    Odd (nuFranklinInvolution n p).1.parts.card ↔ Even p.1.parts.card :=
  (franklin_spec p).choose_spec.2.2

private lemma card_filt_eqv {α β : Type*} {S : Finset α} {T : Finset β} (e : ↑S ≃ ↑T)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x : ↑S, P x.1 ↔ Q (e x).1) : (S.filter P).card = (T.filter Q).card :=
  card_bij (fun a ha ↦ (e ⟨a, (Finset.mem_filter.mp ha).1⟩).1)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨(e _).2, (hPQ _).mp (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
    fun b hb ↦ ⟨(e.symm ⟨b, (Finset.mem_filter.mp hb).1⟩).1, Finset.mem_filter.mpr
      ⟨(e.symm _).2, (hPQ _).mpr (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2)⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩

private lemma tilde_char {m : ℕ} {p : m.Partition} : p ∈ tildeANuSet m ↔
    (∃ j : ℕ, m = 3 * j ^ 2 + 2 * j ∧ p.parts = evSt j + Mrep j (2 * j + 1)) ∨
      (∃ j : ℕ, m = 3 * j ^ 2 + 4 * j + 1 ∧ p.parts = evSt j + Mrep (j + 1) (2 * j + 1)) := by
  rw [mem_tildeANuSet]; refine ⟨fun ⟨hp, hr⟩ ↦ ?_, ?_⟩
  · have hs := p.parts_sum; rw [parts_ev_odd, (mem_aNu_st.mp hp).1] at hs ⊢
    rcases hr with hr | hr <;> [refine Or.inl ⟨evenPartCount p, ?_, hr ▸ rfl⟩;
      refine Or.inr ⟨evenPartCount p, ?_, hr ▸ rfl⟩] <;>
      (rw [hr, sum_add, sum_evSt, sum_replicate, smul_eq_mul] at hs; linarith)
  · rintro (⟨j, rfl, hp⟩ | ⟨j, rfl, hp⟩) <;> [
      (obtain ⟨q, hq, hqp, hqj, hqo⟩ := mk_tilde (3 * j ^ 2 + 2 * j) j j (by ring));
      (obtain ⟨q, hq, hqp, hqj, hqo⟩ := mk_tilde (3 * j ^ 2 + 4 * j + 1) j (j + 1) (by ring))] <;>
      exact (Nat.Partition.ext (hp.trans hqp.symm) : p = q) ▸ ⟨hq, by rw [hqo, hqj]; simp⟩

/-- Euler-type pentagonal parity theorem for $\mathcal{A}_\nu(n)$:
$|\{\pi \in \mathcal{A}_\nu(n) \mid \ell(\pi) \text{ even}\}| =
|\{\pi \in \mathcal{A}_\nu(n) \mid \ell(\pi) \text{ odd}\}| + e(n)$. -/
theorem card_aNuSet_even_eq_odd_add_pentagonal (n : ℕ) :
    (((aNuSet n).filter fun p ↦ Even p.parts.card).card : ℤ) =
      (((aNuSet n).filter fun p ↦ Odd p.parts.card).card : ℤ) + nuPentagonalError n := by
  classical
  have hsd {p₀ : n.Partition} (hs : tildeANuSet n = {p₀}) (h : ℤ)
      (hh : (if Even p₀.parts.card then (1 : ℤ) else -1) = h) :
      (((tildeANuSet n).filter fun p ↦ Even p.parts.card).card : ℤ) -
        (((tildeANuSet n).filter fun p ↦ Odd p.parts.card).card : ℤ) = h := by
    rw [hs, filter_singleton, filter_singleton, ← hh]
    by_cases he : Even p₀.parts.card <;> simp [he, ← Nat.not_even_iff_odd]
  have ht : (((tildeANuSet n).filter fun p ↦ Even p.parts.card).card : ℤ) -
      (((tildeANuSet n).filter fun p ↦ Odd p.parts.card).card : ℤ) = nuPentagonalError n := by
    rw [nuPentagonalError_def]; split_ifs with h1 h2
    · obtain ⟨j, rfl⟩ := h1
      obtain ⟨p₀, _, hp₀, _, _⟩ := mk_tilde (3 * j ^ 2 + 2 * j) j j (by ring)
      refine hsd (Finset.ext fun p ↦ ⟨fun hp ↦ Finset.mem_singleton.mpr <| (tilde_char.mp hp).elim
          (fun ⟨j', _, hp'⟩ ↦ Nat.Partition.ext (hp'.trans <| by rw [hp₀, show j' = j by
            nlinarith])) fun ⟨j', hj', _⟩ ↦ absurd hj' (pent_disjoint j j'),
        fun h ↦ tilde_char.mpr (Or.inl ⟨j, rfl, (Finset.mem_singleton.mp h) ▸ hp₀⟩)⟩) 1
        (ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hp₀, card_add, card_evSt]; exact ⟨j, by
          simp⟩) h)
    · obtain ⟨j, rfl⟩ := h2
      obtain ⟨p₀, _, hp₀, _, _⟩ := mk_tilde (3 * j ^ 2 + 4 * j + 1) j (j + 1) (by ring)
      refine hsd (Finset.ext fun p ↦ ⟨fun hp ↦ Finset.mem_singleton.mpr <| (tilde_char.mp hp).elim
          (fun ⟨j', hj', _⟩ ↦ absurd hj'.symm (pent_disjoint j' j)) fun ⟨j', _, hp'⟩ ↦
            Nat.Partition.ext (hp'.trans <| by rw [hp₀, show j' = j by nlinarith]),
        fun h ↦ tilde_char.mpr (Or.inr ⟨j, rfl, (Finset.mem_singleton.mp h) ▸ hp₀⟩)⟩) (-1)
        (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr (by
          rw [hp₀, card_add, card_evSt]; exact ⟨j, by simp; ring⟩)))
    · rw [show tildeANuSet n = ∅ from Finset.ext fun p ↦ by
        simp only [notMem_empty, iff_false, tilde_char]
        exact fun h ↦ h.elim (fun ⟨j, hj, _⟩ ↦ h1 ⟨j, hj⟩) fun ⟨j, hj, _⟩ ↦ h2 ⟨j, hj⟩]; simp
  have hsplit (P : n.Partition → Prop) [DecidablePred P] : ((aNuSet n).filter P).card =
      ((aNuSet n \ tildeANuSet n).filter P).card + ((tildeANuSet n).filter P).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint),
      ← filter_union, sdiff_union_of_subset (tildeANuSet_def n ▸ filter_subset _ _)]
  have hbij := card_filt_eqv (nuFranklinInvolution n) (fun p ↦ Even p.parts.card)
    (fun p ↦ Odd p.parts.card) fun p ↦ (odd_card_nuFranklinInvolution_iff p).symm
  have hs1 := hsplit (fun p ↦ Even p.parts.card)
  have hs2 := hsplit (fun p ↦ Odd p.parts.card); omega

/-- Pentagonal parity theorem transferred to odd Ferrers diagrams $\mathcal{A}_{\nu,2}(n)$ sorted
by top-row parity. -/
theorem card_aNuTwoSet_even_eq_odd_add_pentagonal (n : ℕ) :
    (((aNuTwoSet n).filter fun F ↦ Even F.firstRow).card : ℤ) =
      (((aNuTwoSet n).filter fun F ↦ Odd F.firstRow).card : ℤ) + nuPentagonalError n := by
  classical
  have htr (P : ℕ → Prop) [DecidablePred P] := card_filt_eqv (aNuEquivANuTwo n)
    (fun p ↦ P p.parts.card) (fun F ↦ P F.firstRow) fun p ↦ by rw [firstRow_aNuEquivANuTwo]
  have h1 := htr Even; have h2 := htr Odd
  have h3 := card_aNuSet_even_eq_odd_add_pentagonal n; omega

/-- Characterization of odd part-excess values: $c(n)$ is odd if and only if $n$ is eight times a
generalized pentagonal number. -/
theorem odd_nuExcess_iff_eight_mul_pentagonal (n : ℕ) :
    Odd (nuExcess n) ↔ ∃ k : ℤ, n = 8 * pentagonal k := by
  classical rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hmod : Odd (nuExcess n) ↔ Odd (nuPentagonalError n) := by
      have hdiff : Even (nuExcess n - (aNuCount n : ℤ)) := by
        rw [nuExcess_eq_sum_oddPartCount_sub_one, aNuCount_def, Finset.card_eq_sum_ones,
          Nat.cast_sum, ← sum_sub_distrib]
        exact even_sum _ fun p _ ↦ let ⟨m, _⟩ := (even_oddPartCount_iff p).mpr hn_even
          ⟨(m : ℤ) - 1, by omega⟩
      have htot : ((aNuSet n).filter fun p ↦ Even p.parts.card).card +
          ((aNuSet n).filter fun p ↦ Odd p.parts.card).card = aNuCount n := by
        rw [aNuCount_def, ← card_union_of_disjoint
          (disjoint_filter.mpr fun _ _ he ho ↦ Nat.not_even_iff_odd.mpr ho he)]
        congr 1; ext p; simp only [mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hm ↦ (Nat.even_or_odd p.parts.card).elim
          (fun he ↦ Or.inl ⟨hm, he⟩) (fun ho ↦ Or.inr ⟨hm, ho⟩)⟩
      have hp := card_aNuSet_even_eq_odd_add_pentagonal n; obtain ⟨r, _⟩ := hdiff
      exact ⟨fun ⟨u, _⟩ ↦ ⟨u - r - ((aNuSet n).filter fun p ↦ Odd p.parts.card).card, by omega⟩,
        fun ⟨u, _⟩ ↦ ⟨u + r + ((aNuSet n).filter fun p ↦ Odd p.parts.card).card, by omega⟩⟩
    have herr : Odd (nuPentagonalError n) ↔
        (∃ j : ℕ, n = 3 * j ^ 2 + 2 * j) ∨ (∃ j : ℕ, n = 3 * j ^ 2 + 4 * j + 1) := by
      rw [nuPentagonalError_def]; split_ifs with h1 h2
      · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ ⟨0, by ring⟩⟩
      · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ ⟨-1, by ring⟩⟩
      · exact ⟨fun ⟨k, _⟩ ↦ by omega, fun h ↦ False.elim (h.elim h1 h2)⟩
    rw [hmod, herr]; refine ⟨?_, ?_⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨-(m : ℤ), ?_⟩
        have hp := two_mul_natCast_pentagonal_neg (m : ℤ); zify; linear_combination -4 * hp
      · obtain ⟨u, hu⟩ := hn_even; ring_nf at hu; omega
      · obtain ⟨u, hu⟩ := hn_even; ring_nf at hu; omega
      · refine ⟨(m : ℤ) + 1, ?_⟩
        have hp := two_mul_natCast_pentagonal ((m : ℤ) + 1); zify; linear_combination -4 * hp
    · rintro ⟨k, rfl⟩; rcases le_or_gt 0 k with hk | hk
      · lift k to ℕ using hk; rcases k with _ | m
        · exact Or.inl ⟨0, by have := two_mul_natCast_pentagonal 0; simp; omega⟩
        · refine Or.inr ⟨2 * m + 1, ?_⟩
          have hp := two_mul_natCast_pentagonal ((m : ℤ) + 1); zify; linear_combination 4 * hp
      · lift -k to ℕ using (by omega) with m hm; refine Or.inl ⟨2 * m, ?_⟩
        have hp := two_mul_natCast_pentagonal_neg (m : ℤ)
        rw [show k = -(m : ℤ) by omega]; zify; linear_combination 4 * hp
  · refine iff_of_false (fun ho ↦ (Int.not_odd_iff_even.mpr ?_) ho)
      fun ⟨k, _⟩ ↦ by obtain ⟨m, _⟩ := hn_odd; omega
    rw [nuExcess_eq_sum_oddPartCount_sub_one]
    exact even_sum _ fun p _ ↦
      let ⟨m, _⟩ := (odd_oddPartCount_iff p).mpr hn_odd; ⟨(m : ℤ), by omega⟩

end Papers.arxiv_2202_03329
