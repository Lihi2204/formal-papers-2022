module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume
public import Papers.arxiv_2210_08480.RecursiveVolume
public import Papers.arxiv_2210_08480.PhiIdentities

import Mathlib.Topology.Algebra.Monoid

/-!
# Closed-Form Analytical Volume and Infinite-Time Reachable Volume (Theorem 3)

This module formalizes the all-`N` closed-form identity for `volumeFactorSum` and the infinite-time
reachable volume analysis from Section 2.4 of `arXiv:2210.08480v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `volumeFactorSum_eq_analyticalVolumeSum_all`:
  `volumeFactorSum N lam = analyticalVolumeSum N lam` for all `N : ℕ` when `λ_i ≠ 1` and
  `λ_i λ_j ≠ 1` (`i < j`), proved by polynomial interpolation for `N = 0` and Lemma 2.
- `tendsto_analyticalVolumeSum_atTop`, `tendsto_volumeFactorSum_atTop`:
  convergence to `phiFull lam` as `N → ∞` under Schur stability (`|λ_i| < 1`).
- `volumeReal_singleInputInfiniteReachableRegion_eq`,
  `errata_thm3_unstable_eigenvalue_counterexample` (`\label{th:t22020103}`,
  `\label{eq:e220219}`–`\label{eq:e220220}`): Theorem 3 and unstable-eigenvalue counterexample.

## Source correspondence & errata

Source: `paper13_2.tex` (`arXiv:2210.08480v1`).
Theorem 3 omits `|λ_i| < 1`: for `n = 1, A = [[2]],
b = [1]`, `singleInputInfiniteReachableRegion A b = Set.univ` has infinite Lebesgue measure
`volume (...) = ⊤`, whereas the Theorem 3 RHS evaluates to `2` (`⊤ ≠ ENNReal.ofReal 2`,
`errata_thm3_unstable_eigenvalue_counterexample`).
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology

/-! ### 1. Closed-form identity bridge `volumeFactorSum = analyticalVolumeSum` -/

private lemma signCoeff_eq_pow_add (n : ℕ) (J : Finset (Fin n)) :
    signCoeff n J = (-1 : ℝ) ^ ((n + 1) * J.card + ∑ i ∈ J, ((i : ℕ) + 1)) := by
  rw [signCoeff_def]
  have hle := sum_index_le_mul_card J
  rw [show (n + 1) * J.card + ∑ i ∈ J, ((i : ℕ) + 1) =
    ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1)) + 2 * ∑ i ∈ J, ((i : ℕ) + 1) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_eq_of_sum_even {a b k : ℕ} (h : a + b = 2 * k) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hmul : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, h, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℝ) ^ a = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : ℝ) ^ b := by rw [hmul, one_mul]

private def succAboveOrderEmb {m : ℕ} (q : Fin (m + 1)) : Fin m ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono q.succAbove fun _ _ hij ↦ Fin.succAbove_lt_succAbove_iff.mpr hij

@[simp]
private lemma succAboveOrderEmb_apply {m : ℕ} (q : Fin (m + 1)) (i : Fin m) :
    succAboveOrderEmb q i = q.succAbove i := by rfl

private lemma sum_subset_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) : (∑ q ∈ s, f q) = ∑ q : ι, if q ∈ s then f q else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma analyticalVolumeSum_succ {m : ℕ} (k : ℕ) (lam : Fin (m + 1) → ℝ)
    (h1 : ∀ i, lam i ≠ 1) (h2 : ∀ i j, i < j → lam i * lam j ≠ 1) :
    analyticalVolumeSum (k + 1) lam =
      upsilonProd lam Finset.univ * analyticalVolumeSum k lam +
        ∑ q : Fin (m + 1), (-1 : ℝ) ^ ((q : ℕ) + 2) *
          upsilonProd lam (Finset.univ.erase q) * analyticalVolumeSum k (lam ∘ q.succAbove) := by
  have hdiff : analyticalVolumeSum (k + 1) lam -
      upsilonProd lam Finset.univ * analyticalVolumeSum k lam =
      ∑ J : Finset (Fin (m + 1)), signCoeff (m + 1) J * upsilonPow lam J (k + 1) *
        phiFactor lam J * ((1 - upsilonProd lam Jᶜ) * phiFactor lam Jᶜ) := by
    rw [analyticalVolumeSum_def, analyticalVolumeSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hups : upsilonProd lam Finset.univ * upsilonPow lam J k =
        upsilonPow lam J (k + 1) * upsilonProd lam Jᶜ := by
      rw [upsilonProd_def, ← Finset.prod_mul_prod_compl J lam, upsilonPow_def, upsilonPow_def,
        mul_right_comm _ (∏ i ∈ Jᶜ, lam i), ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun i _ ↦ (pow_succ' (lam i) k).symm, upsilonProd_def]
    linear_combination -(signCoeff (m + 1) J * phiFactor lam J * phiFactor lam Jᶜ) * hups
  have hrec (J : Finset (Fin (m + 1))) : (1 - upsilonProd lam Jᶜ) * phiFactor lam Jᶜ =
      ∑ q ∈ Jᶜ, (-1 : ℝ) ^ (Jᶜ.filter (fun r ↦ r < q)).card *
        upsilonProd lam (Jᶜ.erase q) * phiFactor lam (Jᶜ.erase q) :=
    one_sub_upsilonProd_mul_phiFactor lam Jᶜ (fun i _ ↦ sub_ne_zero.mpr (h1 i).symm)
      (fun i _ j _ hij ↦ sub_ne_zero.mpr (h2 i j hij).symm)
  have hdiff' : analyticalVolumeSum (k + 1) lam -
      upsilonProd lam Finset.univ * analyticalVolumeSum k lam =
      ∑ q : Fin (m + 1), ∑ J : Finset (Fin (m + 1)),
        if q ∈ Jᶜ then signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J *
          ((-1 : ℝ) ^ (Jᶜ.filter (fun r ↦ r < q)).card *
            upsilonProd lam (Jᶜ.erase q) * phiFactor lam (Jᶜ.erase q)) else 0 := by
    rw [hdiff]
    trans ∑ J : Finset (Fin (m + 1)), ∑ q : Fin (m + 1),
        if q ∈ Jᶜ then signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J *
          ((-1 : ℝ) ^ (Jᶜ.filter (fun r ↦ r < q)).card *
            upsilonProd lam (Jᶜ.erase q) * phiFactor lam (Jᶜ.erase q)) else 0
    · refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [hrec J, Finset.mul_sum, sum_subset_ite]
    · exact Finset.sum_comm
  have hq_sum (q : Fin (m + 1)) :
      (∑ J : Finset (Fin (m + 1)),
        if q ∈ Jᶜ then signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J *
          ((-1 : ℝ) ^ (Jᶜ.filter (fun r ↦ r < q)).card *
            upsilonProd lam (Jᶜ.erase q) * phiFactor lam (Jᶜ.erase q)) else 0) =
        (-1 : ℝ) ^ ((q : ℕ) + 2) * upsilonProd lam (Finset.univ.erase q) *
          analyticalVolumeSum k (lam ∘ q.succAbove) := by
    rw [← Finset.sum_filter, analyticalVolumeSum_def, Finset.mul_sum]
    refine (Finset.sum_bij (fun (S : Finset (Fin m)) _ ↦ S.map (succAboveOrderEmb q).toEmbedding)
      (fun S _ ↦ by simp [Fin.succAbove_ne])
      (fun _ _ _ _ h ↦ Finset.map_injective (succAboveOrderEmb q).toEmbedding h)
      (fun J hJ ↦ ?_) (fun S _ ↦ ?_)).symm
    · have hqJ : q ∉ J := by simpa using (Finset.mem_filter.mp hJ).2
      refine ⟨J.preimage (succAboveOrderEmb q).toEmbedding (succAboveOrderEmb q).injective.injOn,
        Finset.mem_univ _, ?_⟩
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding,
        succAboveOrderEmb_apply]
      refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hxJ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (fun h : x = q ↦ hqJ (h ▸ hxJ))
      exact ⟨a, hxJ, rfl⟩
    · set J := S.map (succAboveOrderEmb q).toEmbedding
      have hJ_erase : Jᶜ.erase q = Sᶜ.map (succAboveOrderEmb q).toEmbedding := by
        ext x; simp only [J, Finset.mem_erase, Finset.mem_compl, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, succAboveOrderEmb_apply]
        refine ⟨fun ⟨hxq, hxS⟩ ↦ ?_, fun ⟨a, haS, hax⟩ ↦ ?_⟩
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxq
          exact ⟨a, fun ha ↦ hxS ⟨a, ha, rfl⟩, rfl⟩
        · subst hax; exact ⟨Fin.succAbove_ne q a,
            fun ⟨b, hb, hba⟩ ↦ haS (Fin.succAbove_right_injective hba ▸ hb)⟩
      have hups : upsilonPow lam J (k + 1) * upsilonProd lam (Jᶜ.erase q) =
          upsilonProd lam (Finset.univ.erase q) * upsilonPow (lam ∘ q.succAbove) S k := by
        have hu1 : upsilonPow lam J (k + 1) =
            upsilonProd (lam ∘ q.succAbove) S * upsilonPow (lam ∘ q.succAbove) S k := by
          rw [upsilonPow_def, Finset.prod_map, upsilonProd_def, upsilonPow_def,
            ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun a _ ↦ pow_succ' _ k
        have hu2 : upsilonProd lam (Jᶜ.erase q) = upsilonProd (lam ∘ q.succAbove) Sᶜ := by
          rw [hJ_erase, ← upsilonProd_comp_orderEmbedding]; rfl
        have hu3 : upsilonProd lam (Finset.univ.erase q) =
            upsilonProd (lam ∘ q.succAbove) S * upsilonProd (lam ∘ q.succAbove) Sᶜ := by
          rw [upsilonProd_def, upsilonProd_def, upsilonProd_def,
            Finset.prod_mul_prod_compl S (lam ∘ q.succAbove)]
          exact (Finset.prod_bij (fun (a : Fin m) _ ↦ q.succAbove a)
            (fun a _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne q a, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
            (fun x hx ↦ let ⟨a, ha⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
              ⟨a, Finset.mem_univ _, ha⟩) (fun _ _ ↦ rfl)).symm
        rw [hu1, hu2, hu3]; ring
      have hcard_lt : (J.filter (fun r ↦ r < q)).card + (Jᶜ.filter (fun r ↦ r < q)).card =
          (q : ℕ) := by
        have hdisj : Disjoint (J.filter (fun r ↦ r < q)) (Jᶜ.filter (fun r ↦ r < q)) :=
          Finset.disjoint_left.mpr fun r hr1 hr2 ↦
            Finset.mem_compl.mp (Finset.mem_filter.mp hr2).1 (Finset.mem_filter.mp hr1).1
        have hunion : J.filter (fun r ↦ r < q) ∪ Jᶜ.filter (fun r ↦ r < q) =
            Finset.univ.filter (fun r : Fin (m + 1) ↦ r < q) := by
          ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
            Finset.mem_univ, true_and]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion, ← Fin.card_Iio q]
        congr 1; ext r; simp
      have hsum_idx : (∑ r ∈ J, ((r : ℕ) + 1)) + (J.filter (fun r ↦ r < q)).card =
          (∑ a ∈ S, ((a : ℕ) + 1)) + S.card := by
        have hf : J.filter (fun r ↦ r < q) =
            (S.filter (fun a ↦ q.succAbove a < q)).map (succAboveOrderEmb q).toEmbedding := by
          ext r; simp only [J, Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding,
            succAboveOrderEmb_apply]
          exact ⟨fun ⟨⟨a, ha, har⟩, hrq⟩ ↦ ⟨a, ⟨ha, har ▸ hrq⟩, har⟩,
            fun ⟨a, ⟨ha, haq⟩, har⟩ ↦ ⟨⟨a, ha, har⟩, har ▸ haq⟩⟩
        rw [Finset.sum_map, hf, Finset.card_map, Finset.card_filter, ← Finset.sum_add_distrib,
          Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [RelEmbedding.coe_toEmbedding, succAboveOrderEmb_apply]
        by_cases ha : a.castSucc < q
        · rw [Fin.succAbove_of_castSucc_lt q a ha]; simp [ha]
        · have hge : q ≤ a.castSucc := not_lt.mp ha
          have hnotlt : ¬ a.succ < q := by
            simp only [Fin.lt_def, Fin.val_succ]; rw [Fin.le_def, Fin.val_castSucc] at hge; omega
          rw [Fin.succAbove_of_le_castSucc q a hge]; simp [hnotlt]
      have hsign : signCoeff (m + 1) J * (-1 : ℝ) ^ (Jᶜ.filter (fun r ↦ r < q)).card =
          (-1 : ℝ) ^ ((q : ℕ) + 2) * signCoeff m S := by
        rw [signCoeff_eq_pow_add, signCoeff_eq_pow_add, ← pow_add, ← pow_add]
        have hJcard : J.card = S.card := Finset.card_map _
        set fJ := (J.filter (fun r ↦ r < q)).card
        rw [show (-1 : ℝ) ^ ((m + 2) * J.card + ∑ r ∈ J, ((r : ℕ) + 1) +
            (Jᶜ.filter (fun r ↦ r < q)).card) =
          (-1 : ℝ) ^ ((m + 2) * J.card + ∑ r ∈ J, ((r : ℕ) + 1) +
            (Jᶜ.filter (fun r ↦ r < q)).card + 2 * fJ) by
            rw [pow_add _ _ (2 * fJ), (even_two_mul fJ).neg_one_pow, mul_one]]
        refine neg_one_pow_eq_of_sum_even (k := (m + 2) * S.card + ∑ a ∈ S, ((a : ℕ) + 1) +
          (q : ℕ) + 1) ?_
        rw [hJcard, show (m + 2) * S.card = (m + 1) * S.card + S.card by ring]; linarith
      have hphiS : phiFactor lam J = phiFactor (lam ∘ q.succAbove) S :=
        (phiFactor_comp_orderEmbedding lam (succAboveOrderEmb q) S).symm
      have hphiSc : phiFactor lam (Jᶜ.erase q) = phiFactor (lam ∘ q.succAbove) Sᶜ := by
        rw [hJ_erase]; exact (phiFactor_comp_orderEmbedding lam (succAboveOrderEmb q) Sᶜ).symm
      rw [hphiS, hphiSc]
      have hring : (-1 : ℝ) ^ ((q : ℕ) + 2) * upsilonProd lam (Finset.univ.erase q) *
          (signCoeff m S * upsilonPow (lam ∘ q.succAbove) S k *
            phiFactor (lam ∘ q.succAbove) S * phiFactor (lam ∘ q.succAbove) Sᶜ) =
          ((-1 : ℝ) ^ ((q : ℕ) + 2) * signCoeff m S) *
            (upsilonProd lam (Finset.univ.erase q) * upsilonPow (lam ∘ q.succAbove) S k) *
            phiFactor (lam ∘ q.succAbove) S * phiFactor (lam ∘ q.succAbove) Sᶜ := by ring
      rw [hring, ← hsign, ← hups]; ring
  rw [Finset.sum_congr rfl fun q _ ↦ hq_sum q] at hdiff'
  linarith

private def e0Emb (m : ℕ) : Fin m ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono Fin.succ fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr hij

@[simp]
private lemma e0Emb_apply (m : ℕ) (i : Fin m) : e0Emb m i = i.succ := by rfl

private lemma card_univ_filter_lt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun q : Fin n ↦ q < i)).card = (i : ℕ) := by
  rw [← Fin.card_Iio i]; congr 1; ext q; simp

private lemma card_univ_filter_gt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun q : Fin n ↦ i < q)).card = n - 1 - (i : ℕ) := by
  have hpart : Finset.univ.erase i = Finset.univ.filter (fun q : Fin n ↦ q < i) ∪
      Finset.univ.filter (fun q : Fin n ↦ i < q) := by ext q; simp [lt_or_lt_iff_ne]
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2),
    card_univ_filter_lt_fin, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hcard
  omega

private lemma neg_one_pow_eq_neg_of_sum_odd {a b k : ℕ} (h : a + b = 2 * k + 1) :
    (-1 : ℝ) ^ a = -(-1 : ℝ) ^ b := by
  have hmul : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
    rw [← pow_add, h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  calc (-1 : ℝ) ^ a = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = -(-1 : ℝ) ^ b := by rw [hmul, neg_one_mul]

private lemma analyticalVolumeSum_zero_of_inj_ne_zero {m : ℕ} (lam : Fin (m + 1) → ℝ)
    (h1 : ∀ i, lam i ≠ 1) (h2 : ∀ i j, i < j → lam i * lam j ≠ 1)
    (hinj : Function.Injective (lam ∘ Fin.succ)) (hne0 : ∀ r : Fin m, lam r.succ ≠ 0) :
    analyticalVolumeSum 0 lam = 0 := by
  classical
  let μ : Fin m → ℝ := lam ∘ Fin.succ
  let e0 : Fin m ↪o Fin (m + 1) := e0Emb m
  let proj : Finset (Fin (m + 1)) → Finset (Fin m) := fun J ↦
    (J.erase 0).preimage e0.toEmbedding e0.injective.injOn
  have hmap_proj (J : Finset (Fin (m + 1))) : (proj J).map e0.toEmbedding = J.erase 0 := by
    ext x; induction x using Fin.cases with | zero => simp [proj, e0] | succ _ => simp [proj, e0]
  have hcompl_proj (J : Finset (Fin (m + 1))) : (proj J)ᶜ.map e0.toEmbedding = Jᶜ.erase 0 := by
    ext x; induction x using Fin.cases with | zero => simp [e0] | succ _ => simp [proj, e0]
  have hproj_map (S : Finset (Fin m)) : proj (S.map e0.toEmbedding) = S := by ext r; simp [proj, e0]
  have hproj_ins (S : Finset (Fin m)) : proj (insert 0 (S.map e0.toEmbedding)) = S := by
    ext r; simp [proj, e0]
  have hphi_split (x : ℝ) (S : Finset (Fin m)) (hx1 : 1 - x ≠ 0)
      (hS_ne : ∀ r ∈ S, 1 - x * μ r ≠ 0) :
      phiFactor (Fin.cons x μ) (insert 0 (S.map e0.toEmbedding)) *
        ((1 - x) * ∏ r : Fin m, (1 - x * μ r)) =
      phiFactor μ S * ((∏ r ∈ S, (μ r - x)) * (∏ r ∈ Sᶜ, (1 - x * μ r))) := by
    let J := insert (0 : Fin (m + 1)) (S.map e0.toEmbedding)
    have h0J : 0 ∈ J := Finset.mem_insert_self _ _
    rw [phiFactor_extract (Fin.cons x μ) h0J, Finset.erase_insert (by simp [e0])]
    have hlt0 : J.filter (fun q ↦ q < 0) = ∅ := by ext q; simp
    have hgt0 : J.filter (fun q ↦ 0 < q) = S.map e0.toEmbedding := by
      ext q; induction q using Fin.cases with
      | zero => dsimp only [J, e0]; simp [Fin.succ_ne_zero]
      | succ _ => dsimp only [J, e0]; simp [Fin.succ_ne_zero]
    rw [hlt0, Finset.prod_empty, mul_one, hgt0, Finset.prod_map, ← phiFactor_comp_orderEmbedding]
    have hcomp : Fin.cons x μ ∘ e0 = μ := funext fun _ ↦ rfl
    have he0_coe : ∀ r : Fin m, e0.toEmbedding r = r.succ := fun _ ↦ rfl
    simp_rw [he0_coe, Fin.cons_succ, Fin.cons_zero]
    rw [hcomp, ← Finset.prod_mul_prod_compl S (fun r : Fin m ↦ 1 - x * μ r),
      Finset.prod_div_distrib]
    have hS_prod : (∏ r ∈ S, (1 - x * μ r)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS_ne
    have hring : (phiFactor μ S / (1 - x)) *
          ((∏ r ∈ S, (μ r - x)) / ∏ r ∈ S, (1 - x * μ r)) *
          ((1 - x) * ((∏ r ∈ S, (1 - x * μ r)) * ∏ r ∈ Sᶜ, (1 - x * μ r))) =
        ((phiFactor μ S / (1 - x)) * (1 - x)) *
          (((∏ r ∈ S, (μ r - x)) / ∏ r ∈ S, (1 - x * μ r)) * ∏ r ∈ S, (1 - x * μ r)) *
          ∏ r ∈ Sᶜ, (1 - x * μ r) := by ring
    rw [hring, div_mul_cancel₀ _ hx1, div_mul_cancel₀ _ hS_prod, mul_assoc]
  let term : Finset (Fin (m + 1)) → Polynomial ℝ := fun J ↦
    Polynomial.C (signCoeff (m + 1) J * phiFactor μ (proj J) * phiFactor μ (proj J)ᶜ) *
      (if (0 : Fin (m + 1)) ∈ J then
        (∏ r ∈ proj J, (Polynomial.C (μ r) - Polynomial.X)) *
          (∏ r ∈ (proj J)ᶜ, (1 - Polynomial.X * Polynomial.C (μ r)))
      else
        (∏ r ∈ (proj J)ᶜ, (Polynomial.C (μ r) - Polynomial.X)) *
          (∏ r ∈ proj J, (1 - Polynomial.X * Polynomial.C (μ r))))
  let P : Polynomial ℝ := ∑ J : Finset (Fin (m + 1)), term J
  let g : ℝ → Finset (Fin (m + 1)) → ℝ := fun x J ↦
    signCoeff (m + 1) J * phiFactor μ (proj J) * phiFactor μ (proj J)ᶜ *
      (if (0 : Fin (m + 1)) ∈ J then
        (∏ r ∈ proj J, (μ r - x)) * ∏ r ∈ (proj J)ᶜ, (1 - x * μ r)
      else (∏ r ∈ (proj J)ᶜ, (μ r - x)) * ∏ r ∈ proj J, (1 - x * μ r))
  have hP_eval (x : ℝ) : P.eval x = ∑ J : Finset (Fin (m + 1)), g x J := by
    simp only [P, term, Polynomial.eval_finsetSum, g]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs <;> simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have heval_P (x : ℝ) (hx1 : 1 - x ≠ 0) (hxμ : ∀ r : Fin m, 1 - x * μ r ≠ 0) : P.eval x =
      analyticalVolumeSum 0 (Fin.cons x μ) * ((1 - x) * ∏ r : Fin m, (1 - x * μ r)) := by
    rw [hP_eval x, analyticalVolumeSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hcomp : Fin.cons x μ ∘ e0 = μ := funext fun _ ↦ rfl
    dsimp only [g]
    by_cases h0 : (0 : Fin (m + 1)) ∈ J
    · simp only [h0, ↓reduceIte, upsilonPow_zero, mul_one]
      have h1' := hphi_split x (proj J) hx1 fun r _ ↦ hxμ r
      rw [hmap_proj, Finset.insert_erase h0] at h1'
      have hc : phiFactor (Fin.cons x μ) Jᶜ = phiFactor μ (proj J)ᶜ := by
        rw [← Finset.erase_eq_of_notMem (Finset.notMem_compl.mpr h0), ← hcompl_proj,
          ← phiFactor_comp_orderEmbedding, hcomp]
      rw [hc]; linear_combination (signCoeff (m + 1) J * phiFactor μ (proj J)ᶜ) * h1'.symm
    · simp only [h0, ↓reduceIte, upsilonPow_zero, mul_one]
      have h2' := hphi_split x (proj J)ᶜ hx1 fun r _ ↦ hxμ r
      rw [hcompl_proj, Finset.insert_erase (Finset.mem_compl.mpr h0), compl_compl] at h2'
      have hJ : phiFactor (Fin.cons x μ) J = phiFactor μ (proj J) := by
        nth_rw 1 [← Finset.erase_eq_of_notMem h0, ← hmap_proj]
        rw [← phiFactor_comp_orderEmbedding, hcomp]
      rw [hJ]; linear_combination (signCoeff (m + 1) J * phiFactor μ (proj J)) * h2'.symm
  have hP_deg : P.natDegree ≤ m := by
    have hprod_deg (T : Finset (Fin m)) (p : Fin m → Polynomial ℝ)
        (hp : ∀ r, (p r).natDegree ≤ 1) : (∏ r ∈ T, p r).natDegree ≤ T.card := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun r _ ↦ hp r
    have hdeg_pair (S : Finset (Fin m)) :
        ((∏ r ∈ S, (Polynomial.C (μ r) - Polynomial.X)) *
          (∏ r ∈ Sᶜ, (1 - Polynomial.X * Polynomial.C (μ r)))).natDegree ≤ m := by
      have h1d := hprod_deg S (fun r ↦ Polynomial.C (μ r) - Polynomial.X) fun r ↦
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) Polynomial.natDegree_X_le)
      have h2d := hprod_deg Sᶜ (fun r ↦ 1 - Polynomial.X * Polynomial.C (μ r)) fun r ↦
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le ((Polynomial.natDegree_one (R := ℝ)).symm ▸ Nat.zero_le 1)
            (le_trans Polynomial.natDegree_mul_le
              (by rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_X_le)))
      have hsc : S.card + Sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    have hterm_deg (J : Finset (Fin (m + 1))) : (term J).natDegree ≤ m := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      split_ifs
      · exact hdeg_pair (proj J)
      · simpa only [compl_compl] using hdeg_pair (proj J)ᶜ
    dsimp only [P]
    induction (Finset.univ : Finset (Finset (Fin (m + 1)))) using Finset.induction_on with
    | empty => simp
    | insert J s hJs ih =>
      rw [Finset.sum_insert hJs]
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hterm_deg J) ih)
  have hsum_split (f : Finset (Fin (m + 1)) → ℝ) :
      (∑ J : Finset (Fin (m + 1)), f J) =
        ∑ S : Finset (Fin m), (f (insert 0 (S.map e0.toEmbedding)) + f (S.map e0.toEmbedding)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun J : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ J), Finset.sum_add_distrib]
    congr 1
    · refine (Finset.sum_bij (fun (S : Finset (Fin m)) _ ↦ insert 0 (S.map e0.toEmbedding))
        (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ by simpa [hproj_ins] using congrArg proj h)
        (fun J hJ ↦ ⟨proj J, Finset.mem_univ _,
          by rw [hmap_proj, Finset.insert_erase (Finset.mem_filter.mp hJ).2]⟩)
        (fun _ _ ↦ rfl)).symm
    · refine (Finset.sum_bij (fun (S : Finset (Fin m)) _ ↦ S.map e0.toEmbedding)
        (fun S _ ↦ by simp [e0]) (fun _ _ _ _ h ↦ Finset.map_injective e0.toEmbedding h)
        (fun J hJ ↦ ⟨proj J, Finset.mem_univ _,
          by rw [hmap_proj, Finset.erase_eq_of_notMem (Finset.mem_filter.mp hJ).2]⟩)
        (fun _ _ ↦ rfl)).symm
  let R : Finset ℝ := insert 1 (Finset.univ.image (fun r : Fin m ↦ (μ r)⁻¹))
  have h1_not : (1 : ℝ) ∉ Finset.univ.image (fun r : Fin m ↦ (μ r)⁻¹) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r hr; exact h1 r.succ (by simpa [μ] using congrArg Inv.inv hr)
  have hcard_R : R.card = m + 1 := by
    dsimp [R]; rw [Finset.card_insert_of_notMem h1_not,
      Finset.card_image_of_injective _ (fun r s hrs ↦ hinj (inv_injective hrs)),
      Finset.card_univ, Fintype.card_fin]
  have heval_R : ∀ x ∈ R, P.eval x = 0 := by
    intro x hx; dsimp only [R] at hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨r, rfl⟩
    · rw [hP_eval 1, hsum_split]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      set J₀ := S.map e0.toEmbedding
      set J₁ := insert (0 : Fin (m + 1)) J₀
      have h0J₀ : (0 : Fin (m + 1)) ∉ J₀ := by simp [J₀, e0]
      have hflip (T : Finset (Fin m)) :
          (∏ r ∈ T, (μ r - 1)) = (-1 : ℝ) ^ T.card * ∏ r ∈ T, (1 - μ r) := by
        rw [Finset.prod_congr rfl (fun r _ ↦ show μ r - 1 = (-1 : ℝ) * (1 - μ r) by ring),
          Finset.prod_mul_distrib, Finset.prod_const]
      have hsign : signCoeff (m + 1) J₁ * (-1 : ℝ) ^ S.card =
          -(signCoeff (m + 1) J₀ * (-1 : ℝ) ^ Sᶜ.card) := by
        rw [signCoeff_eq_pow_add, signCoeff_eq_pow_add, ← pow_add, ← pow_add]
        have hJ₀_card : J₀.card = S.card := Finset.card_map _
        have hJ₁_card : J₁.card = S.card + 1 := by
          rw [Finset.card_insert_of_notMem h0J₀, hJ₀_card]
        have hJ₁_sum : (∑ i ∈ J₁, ((i : ℕ) + 1)) = 1 + ∑ i ∈ J₀, ((i : ℕ) + 1) := by
          rw [Finset.sum_insert h0J₀, Fin.val_zero, zero_add]
        have hsc : S.card + Sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
        refine neg_one_pow_eq_neg_of_sum_odd (k := (m + 2) * S.card +
          ∑ i ∈ J₀, ((i : ℕ) + 1) + m + 1) ?_
        have hm2 : m + 1 + 1 = m + 2 := by ring
        rw [hJ₀_card, hJ₁_card, hJ₁_sum, hm2,
          show (m + 2) * (S.card + 1) = (m + 2) * S.card + (m + 2) by ring]; omega
      dsimp only [g, J₁, J₀]
      have h0_not : (0 : Fin (m + 1)) ∉ S.map e0.toEmbedding := by simp [e0]
      simp only [Finset.mem_insert_self, h0_not, ↓reduceIte, hproj_ins, hproj_map, one_mul]
      rw [hflip S, hflip Sᶜ]
      linear_combination
        (phiFactor μ S * phiFactor μ Sᶜ * ((∏ r ∈ S, (1 - μ r)) * ∏ r ∈ Sᶜ, (1 - μ r))) * hsign
    · rw [hP_eval (μ r)⁻¹, hsum_split, Finset.sum_add_distrib]
      have har : μ r ≠ 0 := hne0 r
      have hsum_in : (∑ S : Finset (Fin m), g (μ r)⁻¹ (insert 0 (S.map e0.toEmbedding))) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ r ∉ S),
            g (μ r)⁻¹ (insert 0 ((insert r S).map e0.toEmbedding)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin m) ↦ r ∈ S)]
        have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ r ∉ S),
            g (μ r)⁻¹ (insert 0 (S.map e0.toEmbedding))) = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by
            have hr : r ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp hS).2
            dsimp [g]; simp only [Finset.mem_insert_self, ↓reduceIte, hproj_ins]
            rw [Finset.prod_eq_zero hr (by rw [inv_mul_cancel₀ har, sub_self]), mul_zero, mul_zero]
        rw [hzero, add_zero]
        refine (Finset.sum_bij (fun (S : Finset (Fin m)) _ ↦ insert r S)
          (fun _ _ ↦ by simp) (fun S₁ hS₁ S₂ hS₂ h ↦ by
            simpa [Finset.erase_insert (Finset.mem_filter.mp hS₁).2,
              Finset.erase_insert (Finset.mem_filter.mp hS₂).2] using
              congrArg (fun T : Finset (Fin m) ↦ T.erase r) h)
          (fun S hS ↦ ⟨S.erase r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.notMem_erase _ _⟩, Finset.insert_erase (Finset.mem_filter.mp hS).2⟩)
          (fun _ _ ↦ rfl)).symm
      have hsum_out : (∑ S : Finset (Fin m), g (μ r)⁻¹ (S.map e0.toEmbedding)) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ r ∉ S),
            g (μ r)⁻¹ (S.map e0.toEmbedding) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin m) ↦ r ∉ S)]
        have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ ¬ r ∉ S),
            g (μ r)⁻¹ (S.map e0.toEmbedding)) = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by
            have hr : r ∈ S := by simpa using (Finset.mem_filter.mp hS).2
            have h0 : (0 : Fin (m + 1)) ∉ S.map e0.toEmbedding := by simp [e0]
            dsimp [g]; simp only [h0, ↓reduceIte, hproj_map]
            rw [Finset.prod_eq_zero hr (by rw [inv_mul_cancel₀ har, sub_self]), mul_zero, mul_zero]
        rw [hzero, add_zero]
      rw [hsum_in, hsum_out, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hrS : r ∉ S := (Finset.mem_filter.mp hS).2
      set S₁ := insert r S
      set S₂ := Sᶜ.erase r
      have hS₁c : S₁ᶜ = S₂ := by ext j; by_cases hj : j = r <;> simp [S₁, S₂, hj]
      have hSc_ins : Sᶜ = insert r S₂ := (Finset.insert_erase (Finset.mem_compl.mpr hrS)).symm
      have hpair_prod (T : Finset (Fin m)) (hrT : r ∉ T) :
          (∏ j ∈ T, (μ r - μ j) / (1 - μ j * μ r)) * (∏ j ∈ T, (μ j - (μ r)⁻¹)) =
            (-1 : ℝ) ^ T.card * ∏ j ∈ T, (μ r - μ j) / μ r := by
        rw [← Finset.prod_mul_distrib]
        have hfac (j : Fin m) (hjT : j ∈ T) :
            ((μ r - μ j) / (1 - μ j * μ r)) * (μ j - (μ r)⁻¹) = (-1 : ℝ) * ((μ r - μ j) / μ r) := by
          have hne_jr : j ≠ r := fun h ↦ hrT (h ▸ hjT)
          have hprod_ne : 1 - μ j * μ r ≠ 0 := by
            rcases lt_or_gt_of_ne hne_jr with hlt | hgt
            · exact sub_ne_zero.mpr (h2 j.succ r.succ (Fin.succ_lt_succ_iff.mpr hlt)).symm
            · rw [mul_comm]
              exact sub_ne_zero.mpr (h2 r.succ j.succ (Fin.succ_lt_succ_iff.mpr hgt)).symm
          rw [show μ j - (μ r)⁻¹ = (μ j * μ r - 1) / μ r by field_simp [har], div_mul_div_comm,
            neg_one_mul, ← neg_div, div_eq_div_iff (mul_ne_zero hprod_ne har) har]; ring
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
      have hother_prod (T : Finset (Fin m)) :
          ∏ j ∈ T, (1 - (μ r)⁻¹ * μ j) = ∏ j ∈ T, (μ r - μ j) / μ r :=
        Finset.prod_congr rfl fun j _ ↦ by field_simp [har]
      have hdisj : Disjoint S S₂ := Finset.disjoint_left.mpr fun j hjS hjS₂ ↦
        Finset.mem_compl.mp (Finset.mem_of_mem_erase hjS₂) hjS
      have hunion : S ∪ S₂ = Finset.univ.erase r := by
        ext j; by_cases hj : j = r <;> simp [S₂, hj, hrS, em]
      have hfull_prod : (∏ j ∈ S, (μ r - μ j) / μ r) * (∏ j ∈ S₂, (μ r - μ j) / μ r) =
          ∏ j ∈ Finset.univ.erase r, (μ r - μ j) / μ r := by
        rw [← Finset.prod_union hdisj, hunion]
      set J₁ := insert (0 : Fin (m + 1)) (S₁.map e0.toEmbedding)
      set J₀ := S.map e0.toEmbedding
      have hg₁ : g (μ r)⁻¹ J₁ =
          signCoeff (m + 1) J₁ * (-1 : ℝ) ^ (S₁.filter (fun q ↦ r < q)).card * (-1 : ℝ) ^ S.card *
            (phiFactor μ S / (1 - μ r) * phiFactor μ S₂ * (μ r - (μ r)⁻¹) *
              ∏ j ∈ Finset.univ.erase r, (μ r - μ j) / μ r) := by
        dsimp only [g, J₁]; simp only [Finset.mem_insert_self, ↓reduceIte, hproj_ins, hS₁c]
        rw [phiFactor_eq_signed_extract μ (Finset.mem_insert_self r S), Finset.erase_insert hrS,
          Finset.prod_insert hrS, hother_prod S₂]
        have hmid : (∏ q ∈ S, (μ r - μ q) / (1 - μ q * μ r)) *
            ((∏ s ∈ S, (μ s - (μ r)⁻¹)) * ∏ j ∈ S₂, (μ r - μ j) / μ r) =
            (-1 : ℝ) ^ S.card * ∏ j ∈ Finset.univ.erase r, (μ r - μ j) / μ r := by
          rw [← mul_assoc, hpair_prod S hrS, mul_assoc, hfull_prod]
        linear_combination (signCoeff (m + 1) J₁ * (-1 : ℝ) ^ (S₁.filter (fun q ↦ r < q)).card *
          (phiFactor μ S / (1 - μ r)) * phiFactor μ S₂ * (μ r - (μ r)⁻¹)) * hmid
      have hg₀ : g (μ r)⁻¹ J₀ =
          signCoeff (m + 1) J₀ * (-1 : ℝ) ^ (Sᶜ.filter (fun q ↦ r < q)).card *
            (-1 : ℝ) ^ S₂.card * (phiFactor μ S / (1 - μ r) * phiFactor μ S₂ * (μ r - (μ r)⁻¹) *
              ∏ j ∈ Finset.univ.erase r, (μ r - μ j) / μ r) := by
        dsimp only [g, J₀]
        have h0_not : (0 : Fin (m + 1)) ∉ S.map e0.toEmbedding := by simp [e0]
        simp only [h0_not, ↓reduceIte, hproj_map]
        rw [phiFactor_eq_signed_extract μ (Finset.mem_compl.mpr hrS), show Sᶜ.erase r = S₂ by rfl,
          ← Finset.mul_prod_erase Sᶜ (fun s ↦ μ s - (μ r)⁻¹) (Finset.mem_compl.mpr hrS),
          show Sᶜ.erase r = S₂ by rfl, hother_prod S]
        have hmid : (∏ q ∈ S₂, (μ r - μ q) / (1 - μ q * μ r)) *
            ((∏ s ∈ S₂, (μ s - (μ r)⁻¹)) * ∏ j ∈ S, (μ r - μ j) / μ r) =
            (-1 : ℝ) ^ S₂.card * ∏ j ∈ Finset.univ.erase r, (μ r - μ j) / μ r := by
          rw [← mul_assoc, hpair_prod S₂ (Finset.notMem_erase r Sᶜ), mul_assoc,
            mul_comm (∏ j ∈ S₂, _), hfull_prod]
        linear_combination (signCoeff (m + 1) J₀ * phiFactor μ S *
          (-1 : ℝ) ^ (Sᶜ.filter (fun q ↦ r < q)).card * (phiFactor μ S₂ / (1 - μ r)) *
            (μ r - (μ r)⁻¹)) * hmid
      have hsign : signCoeff (m + 1) J₁ * (-1 : ℝ) ^ (S₁.filter (fun q ↦ r < q)).card *
            (-1 : ℝ) ^ S.card =
          -(signCoeff (m + 1) J₀ * (-1 : ℝ) ^ (Sᶜ.filter (fun q ↦ r < q)).card *
            (-1 : ℝ) ^ S₂.card) := by
        rw [signCoeff_eq_pow_add, signCoeff_eq_pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        have hr_not_map : e0.toEmbedding r ∉ S.map e0.toEmbedding := by simp [e0, hrS]
        have h0_not_S1 : (0 : Fin (m + 1)) ∉ S₁.map e0.toEmbedding := by simp [e0]
        have hJ₀_card : J₀.card = S.card := Finset.card_map _
        have hJ₁_card : J₁.card = S.card + 2 := by
          dsimp [J₁]; rw [Finset.card_insert_of_notMem h0_not_S1, Finset.card_map,
            Finset.card_insert_of_notMem hrS]
        have hJ₁_sum : (∑ i ∈ J₁, ((i : ℕ) + 1)) = 1 + ((r : ℕ) + 2) + ∑ i ∈ J₀, ((i : ℕ) + 1) := by
          dsimp [J₁, J₀]; rw [Finset.sum_insert h0_not_S1, Fin.val_zero, zero_add,
            Finset.map_insert, Finset.sum_insert hr_not_map]
          simp only [RelEmbedding.coe_toEmbedding, e0, e0Emb_apply, Fin.val_succ]; omega
        have hcard_S : S.card + S₂.card = m - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        have hfilt_ins (T : Finset (Fin m)) :
            (insert r T).filter (fun q ↦ r < q) = T.filter (fun q ↦ r < q) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hq, hrq⟩ ↦ ⟨hq.resolve_left (ne_of_gt hrq), hrq⟩,
            fun ⟨hq, hrq⟩ ↦ ⟨Or.inr hq, hrq⟩⟩
        have hcard_f : (S₁.filter (fun q ↦ r < q)).card + (Sᶜ.filter (fun q ↦ r < q)).card =
            m - 1 - (r : ℕ) := by
          rw [show S₁ = insert r S from rfl, hfilt_ins S, hSc_ins, hfilt_ins S₂,
            ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j hj1 hj2 ↦
              Finset.disjoint_left.mp hdisj
                (Finset.mem_filter.mp hj1).1 (Finset.mem_filter.mp hj2).1),
            ← Finset.filter_union, hunion]
          have heq : (Finset.univ.erase r).filter (fun q : Fin m ↦ r < q) =
              Finset.univ.filter (fun q : Fin m ↦ r < q) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_gt h, h⟩⟩
          rw [heq, card_univ_filter_gt_fin]
        have hm1 : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.2)
        have hrl : (r : ℕ) ≤ m - 1 := Nat.le_pred_of_lt r.2
        refine neg_one_pow_eq_neg_of_sum_odd (k := (m + 2) * S.card +
          ∑ i ∈ J₀, ((i : ℕ) + 1) + 2 * m + 2) ?_
        have hm2 : m + 1 + 1 = m + 2 := by ring
        rw [hJ₀_card, hJ₁_card, hJ₁_sum, hm2,
          show (m + 2) * (S.card + 2) = (m + 2) * S.card + 2 * (m + 2) by ring]; omega
      rw [hg₁, hg₀, hsign]; ring
  have hP0 : P = 0 := Polynomial.eq_of_natDegree_lt_card_of_eval_eq' P 0 R
    (fun x hx ↦ by rw [heval_R x hx, Polynomial.eval_zero])
    (by rw [hcard_R]; exact max_lt (Nat.lt_succ_of_le hP_deg) (by simp))
  have hev0 := congrArg (Polynomial.eval (lam 0)) hP0
  rw [Polynomial.eval_zero, heval_P (lam 0) (sub_ne_zero.mpr (h1 0).symm)
      (fun r ↦ sub_ne_zero.mpr (h2 0 r.succ (Fin.succ_pos r)).symm),
    show Fin.cons (lam 0) μ = lam from funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i] at hev0
  exact (mul_eq_zero.mp hev0).resolve_right (mul_ne_zero (sub_ne_zero.mpr (h1 0).symm)
    (Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr (h2 0 r.succ (Fin.succ_pos r)).symm))

private lemma continuousOn_prod' {α β R : Type*} [CommMonoid R] [TopologicalSpace β]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset α) (f : α → β → R) (U : Set β)
    (hf : ∀ a ∈ s, ContinuousOn (f a) U) : ContinuousOn (fun x ↦ ∏ a ∈ s, f a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_phiFactor {n : ℕ} (J : Finset (Fin n)) (U : Set (Fin n → ℝ))
    (hU1 : ∀ v ∈ U, ∀ i, v i ≠ 1) (hU2 : ∀ v ∈ U, ∀ i j, i < j → v i * v j ≠ 1) :
    ContinuousOn (fun v ↦ phiFactor v J) U := by
  rw [show (fun v : Fin n → ℝ ↦ phiFactor v J) = fun v : Fin n → ℝ ↦
      (∏ i ∈ J, ∏ j ∈ J.filter (fun j ↦ i < j), (v j - v i) / (1 - v i * v j)) *
        (∏ i ∈ J, 1 / (1 - v i)) from funext fun v ↦ phiFactor_def v J]
  refine ContinuousOn.mul
    (continuousOn_prod' J _ U fun i _ ↦ continuousOn_prod' _ _ U fun j hj ↦ ?_)
    (continuousOn_prod' J _ U fun i _ ↦ ?_)
  · exact ((continuous_apply j).continuousOn.sub (continuous_apply i).continuousOn).div
      (continuousOn_const.sub
        ((continuous_apply i).continuousOn.mul (continuous_apply j).continuousOn))
      fun v hv ↦ sub_ne_zero.mpr (hU2 v hv i j (Finset.mem_filter.mp hj).2).symm
  · exact continuousOn_const.div (continuousOn_const.sub (continuous_apply i).continuousOn)
      fun v hv ↦ sub_ne_zero.mpr (hU1 v hv i).symm

private lemma analyticalVolumeSum_zero_of_succ {m : ℕ} (lam : Fin (m + 1) → ℝ)
    (h1 : ∀ i, lam i ≠ 1) (h2 : ∀ i j, i < j → lam i * lam j ≠ 1) :
    analyticalVolumeSum 0 lam = 0 := by
  let U : Set (Fin (m + 1) → ℝ) := {v | (∀ i, v i ≠ 1) ∧ (∀ i j, i < j → v i * v j ≠ 1)}
  have hU_open : IsOpen U := by
    rw [show U = (⋂ i : Fin (m + 1), {v : Fin (m + 1) → ℝ | v i ≠ 1}) ∩
        (⋂ i : Fin (m + 1), ⋂ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
          {v : Fin (m + 1) → ℝ | v i * v j ≠ 1}) by ext v; simp [U]]
    exact IsOpen.inter (isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i))
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite
        fun _ ↦ isOpen_ne.preimage ((continuous_apply i).mul (continuous_apply j)))
  have hcont : ContinuousOn (analyticalVolumeSum 0) U := by
    rw [show analyticalVolumeSum 0 = fun v ↦ ∑ J : Finset (Fin (m + 1)),
        signCoeff (m + 1) J * upsilonPow v J 0 * phiFactor v J * phiFactor v Jᶜ
      from funext fun v ↦ analyticalVolumeSum_def 0 v]
    simp only [upsilonPow_zero, mul_one]
    have hterm (J : Finset (Fin (m + 1))) :
        ContinuousOn (fun v ↦ signCoeff (m + 1) J * phiFactor v J * phiFactor v Jᶜ) U :=
      (continuousOn_const.mul (continuousOn_phiFactor J U (fun _ hv ↦ hv.1) (fun _ hv ↦ hv.2))).mul
        (continuousOn_phiFactor Jᶜ U (fun _ hv ↦ hv.1) (fun _ hv ↦ hv.2))
    induction (Finset.univ : Finset (Finset (Fin (m + 1)))) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert J s hJs ih => simp only [Finset.sum_insert hJs]; exact (hterm J).add ih
  let f : ℝ → Fin (m + 1) → ℝ := fun ε i ↦ lam i + ε * ((i : ℝ) + 1)
  have hf_cont : Continuous f := continuous_pi_iff.mpr fun i ↦ by fun_prop
  have hf0 : f 0 = lam := by ext i; simp [f]
  have hev_U : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), f ε ∈ U :=
    nhdsWithin_le_nhds (hf_cont.continuousAt (hf0 ▸ hU_open.mem_nhds ⟨h1, h2⟩))
  have hev_ne (c : ℝ) : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ≠ c := by
    by_cases hc : (0 : ℝ) = c
    · exact Filter.Eventually.mono (self_mem_nhdsWithin :
          ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi (0 : ℝ))
        fun ε hε hεc ↦ ne_of_gt hε (hεc.trans hc.symm)
    · exact eventually_ne_nhdsWithin hc
  have hev_inj :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), Function.Injective (f ε ∘ Fin.succ) := by
    refine (eventually_all
      (p := fun (p : Fin m × Fin m) ε ↦ f ε p.1.succ = f ε p.2.succ → p.1 = p.2).mpr
      fun p ↦ ?_).mono fun ε h r s hrs ↦ h (r, s) hrs
    by_cases h : p.1 = p.2
    · exact Filter.Eventually.of_forall fun _ _ ↦ h
    · have hsub : (((p.1.succ : ℕ) : ℝ) - ((p.2.succ : ℕ) : ℝ)) ≠ 0 := fun heq ↦
        h (Fin.succ_inj.mp (Fin.ext (by exact_mod_cast sub_eq_zero.mp heq)))
      refine (hev_ne ((lam p.2.succ - lam p.1.succ) /
          (((p.1.succ : ℕ) : ℝ) - ((p.2.succ : ℕ) : ℝ)))).mono fun ε hε heq ↦ False.elim (hε ?_)
      have h_eq : ε * (((p.1.succ : ℕ) : ℝ) - ((p.2.succ : ℕ) : ℝ)) =
          lam p.2.succ - lam p.1.succ := by
        simp only [f, Fin.val_succ, Nat.cast_add, Nat.cast_one] at heq ⊢; linarith
      exact eq_div_of_mul_eq hsub h_eq
  have hev_nz : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ r : Fin m, f ε r.succ ≠ 0 :=
    eventually_all.mpr fun r ↦ (hev_ne (-lam r.succ / (((r.succ : ℕ) : ℝ) + 1))).mono
      fun ε hε heq ↦ hε (eq_div_of_mul_eq (by positivity) (by
        simp only [f, Fin.val_succ, Nat.cast_add, Nat.cast_one] at heq ⊢; linarith))
  have ht_val : Tendsto (fun ε ↦ analyticalVolumeSum 0 (f ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (analyticalVolumeSum 0 lam)) :=
    (hcont lam ⟨h1, h2⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hf0 ▸ hf_cont.continuousWithinAt, hev_U⟩)
  have hev0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), analyticalVolumeSum 0 (f ε) = 0 :=
    (hev_U.and (hev_inj.and hev_nz)).mono fun ε ⟨hUε, hinjε, hnzε⟩ ↦
      analyticalVolumeSum_zero_of_inj_ne_zero (f ε) hUε.1 hUε.2 hinjε hnzε
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  exact tendsto_nhds_unique ht_val (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))

private theorem volumeFactorSum_eq_analyticalVolumeSum_aux :
    ∀ {n N : ℕ} (lam : Fin n → ℝ),
      (∀ i, lam i ≠ 1) → (∀ i j, i < j → lam i * lam j ≠ 1) →
      volumeFactorSum N lam = analyticalVolumeSum N lam
  | 0, N, lam, _, _ => by
    rw [volumeFactorSum_fin_zero, analyticalVolumeSum_def, Finset.univ_unique, Finset.sum_singleton]
    have hempty : (default : Finset (Fin 0)) = ∅ := rfl
    have hcompl0 : (∅ : Finset (Fin 0))ᶜ = ∅ := by decide
    rw [hempty, signCoeff_empty, upsilonPow_empty, phiFactor_empty, hcompl0, phiFactor_empty]
    norm_num
  | m + 1, 0, lam, h1, h2 => by
    rw [volumeFactorSum_zero_right (Nat.succ_pos m), analyticalVolumeSum_zero_of_succ lam h1 h2]
  | m + 1, k + 1, lam, h1, h2 => by
    rw [volumeFactorSum_first_col_rec, analyticalVolumeSum_succ k lam h1 h2,
      volumeFactorSum_eq_analyticalVolumeSum_aux lam h1 h2]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [volumeFactorSum_eq_analyticalVolumeSum_aux (lam ∘ q.succAbove)
      (fun i ↦ h1 (q.succAbove i))
      (fun i j hij ↦ h2 (q.succAbove i) (q.succAbove j) (Fin.succAbove_lt_succAbove_iff.mpr hij))]

/-- Closed-form analytical formula: for every `N : ℕ` and every tuple
`lam : Fin n → ℝ` with `λ_i ≠ 1` and `λ_i λ_j ≠ 1` (`i < j`),
`volumeFactorSum N lam = analyticalVolumeSum N lam`. -/
theorem volumeFactorSum_eq_analyticalVolumeSum_all :
    ∀ {n : ℕ} (N : ℕ) (lam : Fin n → ℝ),
      (∀ i, lam i ≠ 1) → (∀ i j, i < j → lam i * lam j ≠ 1) →
      volumeFactorSum N lam = analyticalVolumeSum N lam :=
  fun _ lam h1 h2 ↦ volumeFactorSum_eq_analyticalVolumeSum_aux lam h1 h2

/-! ### 2. Asymptotic limit and Theorem 3 -/

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hnn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    linarith [mul_le_mul (h1 a (Finset.mem_insert_self a s)) hs hnn zero_le_one]

/-- **Asymptotic limit of `analyticalVolumeSum`**: when `|λ_i| < 1` for all
`i`, `analyticalVolumeSum N lam` converges to `phiFull lam` as `N → ∞`. -/
theorem tendsto_analyticalVolumeSum_atTop {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, |lam i| < 1) :
    Tendsto (fun N ↦ analyticalVolumeSum N lam) atTop (nhds (phiFull lam)) := by
  have hsingle (J : Finset (Fin n)) :
      Tendsto (fun N ↦ signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ)
        atTop (nhds (if J = ∅ then phiFull lam else 0)) := by
    by_cases hJ : J = ∅
    · subst hJ; simp [phiFull_def]
    · simp only [hJ, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      have habs_lt : |∏ i ∈ J, lam i| < 1 := by
        rw [Finset.abs_prod, ← Finset.mul_prod_erase J (fun i ↦ |lam i|) hi₀]
        have hle : (∏ i ∈ J.erase i₀, |lam i|) ≤ 1 := prod_le_one_of_nonneg (J.erase i₀)
          (fun i ↦ |lam i|) (fun i _ ↦ abs_nonneg _) (fun i _ ↦ le_of_lt (hlam i))
        calc |lam i₀| * (∏ i ∈ J.erase i₀, |lam i|) ≤ |lam i₀| * 1 :=
              mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ < 1 := by simpa using hlam i₀
      have hpow : Tendsto (fun N ↦ upsilonPow lam J N) atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        rw [show (fun N ↦ ‖upsilonPow lam J N‖) = fun N ↦ |∏ i ∈ J, lam i| ^ N from
          funext fun N ↦ by rw [Real.norm_eq_abs, upsilonPow_eq_upsilonProd_pow, abs_pow,
            upsilonProd_def]]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs_lt
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hpow.const_mul (signCoeff n J * phiFactor lam J * phiFactor lam Jᶜ)
  have hsum_s (s : Finset (Finset (Fin n))) : Tendsto (fun N ↦ ∑ J ∈ s,
      signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ)
      atTop (nhds (∑ J ∈ s, if J = ∅ then phiFull lam else 0)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hsingle a).add ih
  have hlim : (∑ J : Finset (Fin n), if J = ∅ then phiFull lam else 0) = phiFull lam := by
    rw [Finset.sum_ite_eq' Finset.univ ∅]; simp
  simp_rw [analyticalVolumeSum_def]
  simpa [hlim] using hsum_s Finset.univ

/-- **Asymptotic limit of `volumeFactorSum`**: when `|λ_i| < 1` for all `i`,
`volumeFactorSum N lam` converges to `phiFull lam` as `N → ∞`. -/
theorem tendsto_volumeFactorSum_atTop {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, |lam i| < 1) :
    Tendsto (fun N ↦ volumeFactorSum N lam) atTop (nhds (phiFull lam)) := by
  have h1 : ∀ i, lam i ≠ 1 := fun i h ↦ by
    have := hlam i; rw [h, abs_one] at this; exact lt_irrefl _ this
  have h2 : ∀ i j, i < j → lam i * lam j ≠ 1 := fun i j _ h ↦ by
    have hm : |lam i * lam j| < 1 := by
      rw [abs_mul]
      calc |lam i| * |lam j| ≤ |lam i| * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt (hlam j)) (abs_nonneg _)
        _ < 1 := by simpa using hlam i
    rw [h, abs_one] at hm; exact lt_irrefl _ hm
  rw [show (fun N ↦ volumeFactorSum N lam) = (fun N ↦ analyticalVolumeSum N lam) from
    funext fun N ↦ volumeFactorSum_eq_analyticalVolumeSum_all N lam h1 h2]
  exact tendsto_analyticalVolumeSum_atTop hlam

/-- **Theorem 3** (`\label{th:t22020103}`, `\label{eq:e220219}`–`\label{eq:e220220}`): for
diagonalizable `A` (`W * A * W⁻¹ = Matrix.diagonal lam`, `IsUnit W.det`) with distinct,
Schur-stable (`|λ_i| < 1`) eigenvalues of uniform sign,
`volume.real (singleInputInfiniteReachableRegion A b) =
  2 ^ n * |(W⁻¹).det| * |∏ i, (W *ᵥ b) i| * |phiAbsFull lam|`. -/
theorem volumeReal_singleInputInfiniteReachableRegion_eq {n : ℕ}
    {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hlam_lt : ∀ i, |lam i| < 1)
    (hlam_inj : Function.Injective lam) (hsign : (∀ i, 0 < lam i) ∨ (∀ i, lam i < 0)) :
    volume.real (singleInputInfiniteReachableRegion A b) =
      2 ^ n * |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i| * |phiAbsFull lam| := by
  let μ : Fin n → ℝ := fun i ↦ |lam i|
  have hμ_lt : ∀ i, |μ i| < 1 := fun i ↦ by simpa [μ] using hlam_lt i
  have hvol_N (N : ℕ) : volume.real (singleInputReachableRegion A b N) =
      (2 ^ n * |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i|) * |volumeFactorSum N μ| := by
    rcases hsign with hp | hn
    · have hμ_eq : μ = lam := funext fun i ↦ abs_of_pos (hp i)
      rw [hμ_eq]
      exact volumeReal_singleInputReachableRegion_of_conj_diagonal_pos b N hW hdiag hp hlam_inj
    · rw [volumeReal_singleInputReachableRegion_of_conj W A b N hW, hdiag,
        volumeReal_singleInputReachableRegion_diagonal_of_neg (W *ᵥ b) N hn hlam_inj]; ring
  have habs_phi : |phiFull μ| = |phiAbsFull lam| := by
    rcases hsign with hp | hn
    · rw [show μ = lam from funext fun i ↦ abs_of_pos (hp i),
        phiAbsFull_eq_phiFull_of_nonneg fun i ↦ le_of_lt (hp i)]
    · rw [phiFull_def, phiFactor_def, phiAbsFull_def, abs_mul, abs_mul]; congr 1
      rw [Finset.abs_prod, Finset.abs_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.abs_prod, Finset.abs_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [μ, abs_of_neg (hn i), abs_of_neg (hn k)]
      rw [abs_div, abs_div, show -lam k - -lam i = -(lam k - lam i) by ring, abs_neg,
        show 1 - (-lam i) * (-lam k) = 1 - lam i * lam k by ring]
  set L : ℝ := 2 ^ n * |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i| * |phiAbsFull lam|
  have ht_real : Tendsto (fun N ↦ volume.real (singleInputReachableRegion A b N))
      atTop (nhds L) := by
    simp_rw [hvol_N]; dsimp only [L]; rw [← habs_phi]
    exact ((tendsto_volumeFactorSum_atTop hμ_lt).abs).const_mul _
  have ht_enn : Tendsto (fun N ↦ volume (singleInputReachableRegion A b N))
      atTop (nhds (ENNReal.ofReal L)) :=
    ((ENNReal.continuous_ofReal.tendsto L).comp ht_real).congr fun N ↦ by
      have hc : IsCompact (singleInputReachableRegion A b N) := by
        rw [singleInputReachableRegion_eq_image_Icc]
        exact isCompact_Icc.image
          (singleInputControllabilityMatrix A b N).toLin'.continuous_of_finiteDimensional
      exact ENNReal.ofReal_toReal hc.measure_lt_top.ne
  have ht_union : Tendsto (fun N ↦ volume (singleInputReachableRegion A b N))
      atTop (nhds (volume (singleInputInfiniteReachableRegion A b))) := by
    rw [singleInputInfiniteReachableRegion_eq_iUnion]
    exact tendsto_measure_iUnion_atTop (singleInputReachableRegion_mono A b)
  rw [Measure.real, tendsto_nhds_unique ht_union ht_enn, ENNReal.toReal_ofReal (by positivity)]

/-- **Counterexample to Theorem 3 without Schur stability (`|λ_i| < 1`)**:
for `n = 1, A = [[2]], b = [1]`, `singleInputInfiniteReachableRegion A b = Set.univ` has infinite
Lebesgue measure `volume (...) = ⊤`, whereas the Theorem 3 formula evaluates to `2`
(`⊤ ≠ ENNReal.ofReal 2`). -/
theorem errata_thm3_unstable_eigenvalue_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let b : Fin 1 → ℝ := ![1]
    singleInputInfiniteReachableRegion A b = Set.univ ∧
      volume (singleInputInfiniteReachableRegion A b) = ⊤ ∧
      (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det| *
        |∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| * |phiAbsFull ![2]| = 2 ∧
      volume (singleInputInfiniteReachableRegion A b) ≠
        ENNReal.ofReal ((2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det| *
          |∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| * |phiAbsFull ![2]|) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  set b : Fin 1 → ℝ := ![1]
  have huniv : singleInputInfiniteReachableRegion A b = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro x
    rw [singleInputInfiniteReachableRegion_eq_iUnion, Set.mem_iUnion]
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|x 0| + 1) (by norm_num : (1 : ℝ) < 2)
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      cases N with
      | zero => simp at hN; linarith [abs_nonneg (x 0)]
      | succ N => exact le_self_pow₀ (by norm_num) (Nat.succ_ne_zero N)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by linarith
    refine ⟨N, ?_⟩
    rw [singleInputReachableRegion_eq_image_Icc]
    refine ⟨fun _ : Fin N ↦ x 0 / ((2 : ℝ) ^ N - 1), ?_, ?_⟩
    · rw [Set.mem_Icc]; constructor <;> intro k <;> simp only [Pi.neg_apply, Pi.one_apply]
      · rw [le_div_iff₀ hden_pos]
        linarith [(abs_le.mp (le_of_lt (by linarith : |x 0| < (2 : ℝ) ^ N - 1))).1]
      · rw [div_le_iff₀ hden_pos]
        linarith [(abs_le.mp (le_of_lt (by linarith : |x 0| < (2 : ℝ) ^ N - 1))).2]
    · ext i; fin_cases i
      have hApow : ∀ m : ℕ, A ^ m = Matrix.of fun _ _ ↦ (2 : ℝ) ^ m := by
        intro m; induction m with
        | zero => ext r c; fin_cases r; fin_cases c; simp [A]
        | succ m ihm => ext r c; fin_cases r; fin_cases c; simp [pow_succ, ihm, A, Matrix.mul_apply]
      have hcol (k : Fin N) : singleInputControllabilityMatrix A b N 0 k = (2 : ℝ) ^ (k : ℕ) := by
        rw [singleInputControllabilityMatrix_apply, hApow]; simp [Matrix.mulVec, dotProduct, b]
      change (∑ k : Fin N,
        singleInputControllabilityMatrix A b N 0 k * (x 0 / ((2 : ℝ) ^ N - 1))) = x 0
      simp_rw [hcol]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 : ℝ) ^ k),
        geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1),
        show ((2 : ℝ) ^ N - 1) / (2 - 1) = (2 : ℝ) ^ N - 1 by ring,
        mul_div_cancel₀ _ (ne_of_gt hden_pos)]
  have huniv_vol : volume (Set.univ : Set (Fin 1 → ℝ)) = ⊤ :=
    ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
      calc (r : ENNReal) = ∏ _ : Fin 1, ENNReal.ofReal ((r : ℝ) - 0) := by simp
        _ = volume (Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (r : ℝ))) :=
            (Real.volume_Icc_pi (a := fun _ : Fin 1 ↦ (0 : ℝ)) (b := fun _ : Fin 1 ↦ (r : ℝ))).symm
        _ ≤ volume Set.univ := measure_mono (Set.subset_univ _)
  have hvol : volume (singleInputInfiniteReachableRegion A b) = ⊤ := by
    rw [huniv]; exact huniv_vol
  have hrhs : (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det| *
      |∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| * |phiAbsFull ![2]| = 2 := by
    simp only [Matrix.det_one, inv_one, abs_one, Matrix.one_mulVec, Fin.prod_univ_one,
      Matrix.cons_val_zero, b, phiAbsFull_def]
    have hfilt : (Finset.univ.filter (fun k : Fin 1 ↦ (0 : Fin 1) < k)) = ∅ := by decide
    rw [hfilt]; simp only [Finset.prod_empty, mul_one]; norm_num
  refine ⟨huniv, hvol, hrhs, ?_⟩
  rw [hvol, hrhs]; simp

end Papers.arxiv_2210_08480
