module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.DifferentialAction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Denominator-Free and Reduced-Denominator Coefficient Formulas

This module derives the denominator-free structural expansion (Proposition 4, `prop_formnoden`),
the reduced-denominator expansion (Corollary 8, `cor_formwden`), and the core combinatorial
coefficient evaluation (`thm_coeffval_denfree_core`) for higher partial derivatives of implicit
functions from Sections 2 and 3 of Shaul Zemel, "On Higher Partial Derivatives of Implicit
Functions and their Combinatorics" (`arXiv:2212.10172`):

* Signed combinatorial recurrence (`prop_indcomb_signed`): shows
  `(-1)^(totalParts m) * combCoeff m` is a fixed point of `coeffRecStep`.
* Core denominator-free evaluation (`thm_coeffval_denfree_core`): inductive proof of the
  closed-form expansion of $f_y^{2|I|-1} y_I$ over $A_I$.
* Proposition 4 (`prop_formnoden_aTilde`, `prop_formnoden`, `prop_formnoden_implicitFunction`):
  general denominator-free expansion of $f_y^{2|I|-1} y_I$ as a universal linear combination of
  products of $|I| - 1$ building-block factors.
* Corollary 8 (`cor_formwden`, `cor_formwden_implicitFunction`): reduced-denominator expansion
  of $y_I$ over $A_I$.

All proofs use standard Lean axioms only.
-/

open Filter Finset MultiIndex
open scoped BigOperators ContDiff Nat Topology

namespace Papers.arxiv_2212_10172

public section

private lemma tsub_single_add_single_aux {N : ℕ} {m : PartMult N} {q : PartPair N}
    (hq : 1 ≤ m q) : m - Finsupp.single q 1 + Finsupp.single q 1 = m := by
  ext r; by_cases hrq : r = q
  · subst hrq; simp; omega
  · simp [Finsupp.single_eq_of_ne hrq]

private lemma wden_of_denfree_at {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (c : PartMult N → ℝ) (f : (Fin N → ℝ) × ℝ → ℝ) (q : (Fin N → ℝ) × ℝ)
    (hfy : MultiIndex.partialCoordY f q ≠ 0) :
    (∑ α : ASet I, c α.1 * deltaProd f q ((aTildeEquivA I hI).symm α).1) /
        MultiIndex.partialCoordY f q ^ (2 * I.degree - 1) =
      ∑ α : ASet I,
        c α.1 * deltaProd f q α.1 /
          MultiIndex.partialCoordY f q ^ (I.degree + totalParts α.1) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [deltaProd_aTildeEquivA_symm hI α f q]
  have hle : I.degree + totalParts α.1 ≤ 2 * I.degree - 1 := by
    have hb := (lemma_AItilde_totalParts_le hI α.2).1
    omega
  have hexp :
      MultiIndex.partialCoordY f q ^ (2 * I.degree - 1) =
        MultiIndex.partialCoordY f q ^ (I.degree + totalParts α.1) *
          MultiIndex.partialCoordY f q ^ (I.degree - 1 - totalParts α.1) := by
    rw [← pow_add]; congr 1; omega
  rw [hexp]
  have h1 : MultiIndex.partialCoordY f q ^ (I.degree + totalParts α.1) ≠ 0 := pow_ne_zero _ hfy
  have h2 : MultiIndex.partialCoordY f q ^ (I.degree - 1 - totalParts α.1) ≠ 0 :=
    pow_ne_zero _ hfy
  field_simp [h1, h2]

/-- The signed combinatorial coefficients `(-1)^(totalParts m) * combCoeff m` are fixed points of
`coeffRecStep`. -/
theorem prop_indcomb_signed {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    {μ : PartMult N} (hμ : IsA (I + Pi.single k 1) μ) :
    coeffRecStep (fun m ↦ (-1 : ℝ) ^ totalParts m * combCoeff m) k μ =
      (-1 : ℝ) ^ totalParts μ * combCoeff μ := by
  let F : PartMult N → ℝ := fun m ↦ (-1 : ℝ) ^ totalParts m * combCoeff m
  have h1 : indcombTermMinus F k μ =
      (-1 : ℝ) ^ totalParts μ * indcombTermMinus combCoeff k μ := by
    rw [indcombTermMinus_def, indcombTermMinus_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hpos : 1 ≤ μ r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
    split_ifs
    · dsimp only [F]; rw [totalParts_betaMinus k hpos]; ring
    · ring
  have h2 : indcombTermB F k μ =
      -((-1 : ℝ) ^ totalParts μ * indcombTermB combCoeff k μ) := by
    rw [indcombTermB_def, indcombTermB_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hpos : 1 ≤ μ r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hcond
    · dsimp only [F]; rw [← totalParts_betaB k hcond.1 hcond.2.1 hpos, pow_succ]; ring
    · ring
  have h3 : indcombTermD1 F k μ = -((-1 : ℝ) ^ totalParts μ * indcombTermD1 combCoeff k μ) := by
    rw [indcombTermD1_def, indcombTermD1_def]
    split_ifs with hpos
    · dsimp only [F]; rw [← totalParts_betaD k hpos, pow_succ]; ring
    · ring
  have h4 : indcombTermD2 F k μ = -((-1 : ℝ) ^ totalParts μ * indcombTermD2 combCoeff k μ) := by
    rw [indcombTermD2_def, indcombTermD2_def]
    split_ifs with hpos
    · dsimp only [F]; rw [← totalParts_betaD k hpos, pow_succ]; ring
    · ring
  rw [coeffRecStep_def]
  change indcombTermMinus F k μ - indcombTermB F k μ -
    (indcombTermD1 F k μ + indcombTermD2 F k μ) = _
  rw [h1, h2, h3, h4]
  linear_combination -((-1 : ℝ) ^ totalParts μ) * prop_indcomb hI k hμ

private lemma eventually_implicit_smooth_aux {N : ℕ} {k : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (k : ℕ∞ω) f p) (hy : ContDiffAt ℝ (k : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ (k : ℕ∞ω) f (x, y x) ∧ ContDiffAt ℝ (k : ℕ∞ω) y x ∧
      (∀ᶠ u in 𝓝 x, f (u, y u) = f (x, y x)) := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hne : ((k : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := fun h ↦ ENat.natCast_ne_top k (WithTop.coe_inj.mp h)
  have hf_ev := (continuousAt_id.prodMk hy.continuousAt).tendsto (hp.symm ▸ hf.eventually hne)
  filter_upwards [hf_ev, hy.eventually hne, hf_eq, eventually_eventuallyEq_nhds.mpr hf_eq] with
    x hfx hyx hfxp hcx
  exact ⟨hfx, hyx, hcx.mono fun u hu ↦ hu.trans hfxp.symm⟩

private lemma exists_single_add_of_pos_degree {N : ℕ} {I : MultiIndex N} (hI : 1 ≤ I.degree) :
    ∃ (J : MultiIndex N) (k : Fin N), I = J + Pi.single k 1 ∧ J.degree + 1 = I.degree := by
  have hex : ∃ k : Fin N, 1 ≤ I k := by
    by_contra hall; push Not at hall
    have h0 : I.degree = 0 := by
      rw [MultiIndex.degree_def]
      exact Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hall i)
    omega
  obtain ⟨k, hk⟩ := hex
  refine ⟨I - Pi.single k 1, k, ?_, ?_⟩
  · ext i; by_cases hik : i = k
    · subst hik; simp; omega
    · simp [Pi.single_eq_of_ne hik]
  · have hle : (Pi.single k 1 : MultiIndex N) ≤ I := (MultiIndex.le_iff _ _).mpr fun i ↦ by
      by_cases hik : i = k
      · subst hik; simpa using hk
      · simp [Pi.single_eq_of_ne hik]
    rw [MultiIndex.degree_sub hle, MultiIndex.degree_single]; omega

/-- Explicit denominator-free evaluation of `f_y^(2|I|-1) y_I` for any multi-index `I` with
`|I| ≥ 2` and any `C^{|I|}` local implicit solution `y`. -/
theorem thm_coeffval_denfree_core {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hy : ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) * MultiIndex.iterPartialDeriv I y p.1 =
      ∑ α : ASet I,
        ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          deltaProd f p ((aTildeEquivA I hI).symm α).1 := by
  suffices hmain : ∀ (n : ℕ) (hn : 2 ≤ n) (I : MultiIndex N) (hdeg : I.degree = n)
      {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ},
      ContDiffAt ℝ (I.degree : ℕ∞ω) f p → ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1 →
      y p.1 = p.2 → (∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) →
      MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) * MultiIndex.iterPartialDeriv I y p.1 =
        ∑ α : ASet I, ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          deltaProd f p ((aTildeEquivA I (by omega)).symm α).1 from
    hmain I.degree hI I rfl hf hy hy_at hf_eq
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro I hdeg f y p hf hy hy_at hf_eq
    obtain ⟨J, j, rfl, hJdeg⟩ := exists_single_add_of_pos_degree (by omega : 1 ≤ I.degree)
    obtain ⟨i, rfl⟩ := degree_eq_one_iff.mp (by omega : J.degree = 1)
    have hlhs := eq_yder2_deltaOp (by rwa [hdeg] at hf) (by rwa [hdeg] at hy) hy_at hf_eq i j
    set α₀ : ASet (Pi.single i 1 + Pi.single j 1) :=
      ⟨Finsupp.single (Pi.single i 1 + Pi.single j 1, 0) 1, (isA_degree_two_iff hdeg _).mpr rfl⟩
    have hrhs : (∑ α : ASet (Pi.single i 1 + Pi.single j 1),
        ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          deltaProd f p ((aTildeEquivA (Pi.single i 1 + Pi.single j 1) (by omega)).symm α).1) =
        -deltaOp f f (Pi.single i 1 + Pi.single j 1) p := by
      rw [Finset.sum_eq_single α₀]
      · rw [deltaProd_aTildeEquivA_symm (by omega) α₀ f p]
        simp only [α₀, totalParts_single, combCoeff_single_pair, deltaProd_single, hdeg,
          deltaTerm_def, MultiIndex.mixedPartialDeriv_zero_zero]; norm_num
      · exact fun α _ hne ↦ absurd (Subtype.ext ((isA_degree_two_iff hdeg α.1).mp α.2)) hne
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    rw [hrhs, ← hlhs, hdeg]
  | succ n hn ih =>
    intro I' hdeg' f y p hf hy hy_at hf_eq
    obtain ⟨I, k, rfl, hIdeg⟩ := exists_single_add_of_pos_degree (by omega : 1 ≤ I'.degree)
    have hI2 : 2 ≤ I.degree := by omega
    have hsmooth : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p := by
      rwa [show (I.degree + 1 : ℕ) = (I + Pi.single k 1).degree by omega]
    have hysmooth : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) y p.1 := by
      rwa [show (I.degree + 1 : ℕ) = (I + Pi.single k 1).degree by omega]
    have hev : ∀ᶠ u in 𝓝 p.1,
        MultiIndex.partialCoordY f (u, y u) ^ (2 * I.degree - 1) *
            MultiIndex.iterPartialDeriv I y u =
          ∑ α : ASet I, ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
            deltaProd f (u, y u) ((aTildeEquivA I hI2).symm α).1 := by
      filter_upwards [eventually_implicit_smooth_aux (k := I.degree)
        (hsmooth.of_le (by norm_cast; omega)) (hysmooth.of_le (by norm_cast; omega))
        hy_at hf_eq] with u hu
      exact ih I (by omega) hu.1 hu.2.1 rfl hu.2.2
    have hpow :
        MultiIndex.partialCoordY f p ^ (2 * (I + Pi.single k 1).degree - 1) =
          MultiIndex.partialCoordY f p ^ (2 * I.degree + 1) := by
      congr 1; omega
    rw [hpow,
      cor_contcbeta_denfree hI2 k (fun m ↦ (-1 : ℝ) ^ totalParts m * combCoeff m)
        hsmooth hysmooth hy_at hf_eq hev]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [prop_indcomb_signed hI2 k β.2]

/-- Universal denominator-free expansion of `f_y^(2|I|-1) y_I` indexed by `ATilde I`. -/
theorem prop_formnoden_aTilde {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) :
    ∃ c : ATilde I → ℝ,
      ∀ {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ},
        ContDiffAt ℝ (I.degree : ℕ∞ω) f p → ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1 →
        y p.1 = p.2 → (∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) →
        MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) * MultiIndex.iterPartialDeriv I y p.1 =
          ∑ αt : ATilde I, c αt * deltaProd f p αt.1 := by
  let e := aTildeEquivA I hI
  refine ⟨fun αt ↦ (-1 : ℝ) ^ totalParts (e αt).1 * combCoeff (e αt).1,
    fun {f} {y} {p} hf hy hy_at hf_eq ↦ ?_⟩
  rw [thm_coeffval_denfree_core hI hf hy hy_at hf_eq]
  simpa only [Equiv.apply_symm_apply] using Equiv.sum_comp e.symm (fun αt : ATilde I ↦
    ((-1 : ℝ) ^ totalParts (e αt).1 * combCoeff (e αt).1) * deltaProd f p αt.1)

private lemma exists_tuple_of_totalParts {N : ℕ} :
    ∀ (n : ℕ) (m : PartMult N), totalParts m = n →
      ∃ t : Fin n → PartPair N, (∑ e : Fin n, Finsupp.single (t e) 1) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by
      ext q; by_contra hq
      have hle : m q ≤ totalParts m := by
        rw [totalParts_def, Finsupp.sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hq)
      have := Nat.one_le_iff_ne_zero.mpr hq; omega
    exact ⟨Fin.elim0, by simp [hm0]⟩
  | n + 1, m, hm => by
    have hne : m.support.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [totalParts_def, Finsupp.sum, hempty, Finset.sum_empty] at hm; omega
    obtain ⟨q, hq⟩ := hne
    have hmq : 1 ≤ m q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
    have hadd : totalParts (m - Finsupp.single q 1) + 1 = totalParts m := by
      simpa [totalParts_add, totalParts_single] using
        congrArg totalParts (tsub_single_add_single_aux hmq)
    obtain ⟨t', ht'⟩ := exists_tuple_of_totalParts n (m - Finsupp.single q 1) (by omega)
    refine ⟨Fin.cons q t', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [ht', add_comm, tsub_single_add_single_aux hmq]

private lemma finset_sum_finsupp_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih => rw [Finset.sum_insert his, Finsupp.add_apply, ih, Finset.sum_insert his]

private lemma totalMultiIndex_finset_sum_single {N : ℕ} {ι : Type*} (s : Finset ι)
    (t : ι → PartPair N) : totalMultiIndex (∑ e ∈ s, Finsupp.single (t e) 1) =
      ∑ e ∈ s, (t e).1 := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, totalMultiIndex_add, totalMultiIndex_single, one_smul, ih,
      Finset.sum_insert has]

private lemma totalYOrder_finset_sum_single {N : ℕ} {ι : Type*} (s : Finset ι)
    (t : ι → PartPair N) : totalYOrder (∑ e ∈ s, Finsupp.single (t e) 1) = ∑ e ∈ s, (t e).2 := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, totalYOrder_add, totalYOrder_single, mul_one, ih,
      Finset.sum_insert has]

private lemma deltaProd_finset_sum_single {N : ℕ} {ι : Type*} (s : Finset ι)
    (t : ι → PartPair N) (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    deltaProd f p (∑ e ∈ s, Finsupp.single (t e) 1) = ∏ e ∈ s, deltaTerm f p (t e) := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, deltaProd_add, deltaProd_single, pow_one, ih, Finset.prod_insert has]

/-- General denominator-free structure of `f_y^(2|I|-1) y_I` as a universal linear combination of
products of `|I| - 1` building-block factors `∏ e, Δ_{J_e} f_{y^{r_e}}` whose indices sum to
`(I, |I| - 2)` and satisfy `r_e = 0 → 2 ≤ |J_e|`. -/
theorem prop_formnoden {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) :
    ∃ (s : Finset (Fin (I.degree - 1) → PartPair N))
      (c : (Fin (I.degree - 1) → PartPair N) → ℝ),
      (∀ t ∈ s,
        (∑ e : Fin (I.degree - 1), (t e).1) = I ∧
        (∑ e : Fin (I.degree - 1), (t e).2) = I.degree - 2 ∧
        (∀ e : Fin (I.degree - 1), (t e).2 = 0 → 2 ≤ (t e).1.degree)) ∧
      ∀ {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ},
        ContDiffAt ℝ (I.degree : ℕ∞ω) f p → ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1 →
        y p.1 = p.2 → (∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) →
        MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) * MultiIndex.iterPartialDeriv I y p.1 =
          ∑ t ∈ s, c t * ∏ e : Fin (I.degree - 1), deltaTerm f p (t e) := by
  classical
  obtain ⟨cA, hcA⟩ := prop_formnoden_aTilde hI
  let tup : ATilde I → (Fin (I.degree - 1) → PartPair N) := fun αt ↦
    (exists_tuple_of_totalParts (I.degree - 1) αt.1 ((isATilde_iff I αt.1).mp αt.2).2.1).choose
  have htup : ∀ αt : ATilde I, (∑ e : Fin (I.degree - 1), Finsupp.single (tup αt e) 1) = αt.1 :=
    fun αt ↦
      (exists_tuple_of_totalParts (I.degree -
        1) αt.1 ((isATilde_iff I αt.1).mp αt.2).2.1).choose_spec
  have hinj : Function.Injective tup := fun α₁ α₂ h ↦ Subtype.ext (by rw [← htup α₁, ← htup α₂, h])
  let c : (Fin (I.degree - 1) → PartPair N) → ℝ := fun t ↦
    if h : ∃ αt : ATilde I, tup αt = t then cA h.choose else 0
  refine ⟨Finset.univ.image tup, c, ?_, ?_⟩
  · intro t ht
    obtain ⟨αt, _, rfl⟩ := Finset.mem_image.mp ht
    rcases (isATilde_iff I αt.1).mp αt.2 with ⟨hvan, _, hy, hmulti⟩
    refine ⟨by rw [← totalMultiIndex_finset_sum_single, htup αt, hmulti],
      by rw [← totalYOrder_finset_sum_single, htup αt, hy], fun e hr0 ↦ ?_⟩
    by_contra hlt
    have hzero : αt.1 (tup αt e) = 0 := hvan (tup αt e) hr0 (by omega)
    have hge1 : 1 ≤ αt.1 (tup αt e) := by
      rw [← htup αt, finset_sum_finsupp_apply]
      simpa using Finset.single_le_sum
        (f := fun e' : Fin (I.degree - 1) ↦ (Finsupp.single (tup αt e') 1) (tup αt e))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
    omega
  · intro f y p hf hy hy_at hf_eq
    rw [hcA hf hy hy_at hf_eq, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun αt _ ↦ ?_
    have hc_eq : c (tup αt) = cA αt := by
      dsimp only [c]; split_ifs with h
      · exact congrArg cA (hinj h.choose_spec)
      · exact (h ⟨αt, rfl⟩).elim
    rw [hc_eq, ← deltaProd_finset_sum_single, htup αt]

/-- General denominator-free structure specialized to `ContDiffAt.implicitFunction`. -/
theorem prop_formnoden_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) :
    ∃ (s : Finset (Fin (I.degree - 1) → PartPair N))
      (c : (Fin (I.degree - 1) → PartPair N) → ℝ),
      (∀ t ∈ s,
        (∑ e : Fin (I.degree - 1), (t e).1) = I ∧
        (∑ e : Fin (I.degree - 1), (t e).2) = I.degree - 2 ∧
        (∀ e : Fin (I.degree - 1), (t e).2 = 0 → 2 ≤ (t e).1.degree)) ∧
      ∀ {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
        (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hfy : MultiIndex.partialCoordY f p ≠ 0),
        let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
        let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
        let y := hf.implicitFunction pn if₂
        MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) * MultiIndex.iterPartialDeriv I y p.1 =
          ∑ t ∈ s, c t * ∏ e : Fin (I.degree - 1), deltaTerm f p (t e) := by
  obtain ⟨s, c, hs, hform⟩ := prop_formnoden hI
  refine ⟨s, c, hs, fun hf hfy ↦ ?_⟩
  let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact hform hf (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂)

/-- Reduced-denominator expansion of `y_I` indexed by `ASet I` with universal coefficients. -/
theorem cor_formwden {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) :
    ∃ c : ASet I → ℝ,
      ∀ {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ},
        ContDiffAt ℝ (I.degree : ℕ∞ω) f p → ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1 →
        y p.1 = p.2 → (∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) →
        MultiIndex.partialCoordY f p ≠ 0 →
        MultiIndex.iterPartialDeriv I y p.1 =
          ∑ α : ASet I,
            c α * deltaProd f p α.1 /
              MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) := by
  refine ⟨fun α ↦ (-1 : ℝ) ^ totalParts α.1 * combCoeff α.1, ?_⟩
  intro f y p hf hy hy_at hf_eq hfy
  have hden := thm_coeffval_denfree_core hI hf hy hy_at hf_eq
  rw [← wden_of_denfree_at hI (fun m ↦ (-1 : ℝ) ^ totalParts m * combCoeff m) f p hfy, ← hden]
  have hne : MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) ≠ 0 := pow_ne_zero _ hfy
  field_simp [hne]

/-- Reduced-denominator expansion of `y_I` specialized to `ContDiffAt.implicitFunction`. -/
theorem cor_formwden_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) :
    ∃ c : ASet I → ℝ,
      ∀ {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
        (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hfy : MultiIndex.partialCoordY f p ≠ 0),
        let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
        let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
        let y := hf.implicitFunction pn if₂
        MultiIndex.iterPartialDeriv I y p.1 =
          ∑ α : ASet I,
            c α * deltaProd f p α.1 /
              MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) := by
  obtain ⟨c, hform⟩ := cor_formwden hI
  refine ⟨c, fun hf hfy ↦ ?_⟩
  let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact hform hf (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂) hfy

end

end Papers.arxiv_2212_10172
