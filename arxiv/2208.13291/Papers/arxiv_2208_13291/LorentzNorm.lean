module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Larger Greedy Sums for
   Reverse Partially Greedy Bases", arXiv:2208.13291, https://arxiv.org/abs/2208.13291. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GreedyBasis.ReverseGreedy

/-!
# Dyadic and Harmonic Lorentz Extended Norms for the Separation Space

Develops the dyadic set `dyadicSet = {2^n : n ∈ ℕ}`, weight sequences `uWeight k = 1 / √(k + 1)`
and `vWeight k = 1 / (k + 1)`, dyadic harmonic bounds, the generic Lorentz extended norm
`lorentzENorm w P x` (including indicator norms and tail convergence), and the combined extended
norm `sepENorm` on `ℕ → 𝕜` from Section 4 of Hung Viet Chu, *Larger greedy sums for reverse
partially greedy bases* (`arXiv:2208.13291`).

## Main declarations

- `Papers.arxiv_2208_13291.dyadicSet`, `Papers.arxiv_2208_13291.uWeight`,
  `Papers.arxiv_2208_13291.vWeight`
- `Papers.arxiv_2208_13291.one_add_half_mul_le_sum_range_vWeight`,
  `Papers.arxiv_2208_13291.sum_range_pred_pow_two_vWeight_le`,
  `Papers.arxiv_2208_13291.not_summable_vWeight`,
  `Papers.arxiv_2208_13291.not_summable_uWeight`
- `Papers.arxiv_2208_13291.lorentzENorm`, `Papers.arxiv_2208_13291.lorentzENorm_indicator`,
  `Papers.arxiv_2208_13291.tendsto_lorentzENorm_tail_zero`
- `Papers.arxiv_2208_13291.sepENorm`, `Papers.arxiv_2208_13291.sepENorm_le_of_tendsto`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.13291`), Section 4:
weights `u_n`, `v_n`, the Lorentz-type norm on `ℕ` partitioned by `D = {2^n : n ∈ ℕ_0}`, and the
analytic ingredients for completeness and indicator norm calculations.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set GreedyBasis
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2208_13291

/-! ### Dyadic index set, weights, and Lorentz extended norm -/

section WeightsAndENorm

/-- The dyadic index subset `D = {2^n : n ∈ ℕ} ⊂ ℕ`. -/
def dyadicSet : Set ℕ := Set.range (fun n : ℕ ↦ 2 ^ n)

theorem mem_dyadicSet_iff (n : ℕ) : n ∈ dyadicSet ↔ ∃ k : ℕ, 2 ^ k = n := Iff.rfl

instance instDecidablePredMemDyadicSet : DecidablePred (· ∈ dyadicSet) := fun n ↦
  decidable_of_iff (∃ k : Fin (n + 1), 2 ^ k.1 = n)
    ((Iff.intro (fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩) fun ⟨k, hk⟩ ↦
      ⟨⟨k, hk ▸ Nat.lt_succ_of_le (Nat.lt_pow_self (by norm_num)).le⟩, hk⟩).trans
      (mem_dyadicSet_iff n).symm)

/-- Dyadic weight sequence `u_k = 1 / √(k + 1)` (`0`-indexed). -/
noncomputable def uWeight (k : ℕ) : ℝ := 1 / Real.sqrt ((k : ℝ) + 1)

theorem uWeight_def (k : ℕ) : uWeight k = 1 / Real.sqrt ((k : ℝ) + 1) := (rfl)

@[simp, grind =] theorem uWeight_zero : uWeight 0 = 1 := by simp [uWeight]

theorem uWeight_pos (k : ℕ) : 0 < uWeight k := by rw [uWeight_def]; positivity

theorem uWeight_nonneg (k : ℕ) : 0 ≤ uWeight k := (uWeight_pos k).le

theorem uWeight_le_one (k : ℕ) : uWeight k ≤ 1 := by
  rw [uWeight_def, div_le_one (by positivity)]
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt h1

theorem uWeight_antitone : Antitone uWeight := fun a b hab ↦ by
  rw [uWeight_def, uWeight_def]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]))

/-- Harmonic weight sequence `v_k = 1 / (k + 1)` (`0`-indexed). -/
noncomputable def vWeight (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem vWeight_def (k : ℕ) : vWeight k = 1 / ((k : ℝ) + 1) := (rfl)

@[simp, grind =] theorem vWeight_zero : vWeight 0 = 1 := by simp [vWeight]

theorem vWeight_pos (k : ℕ) : 0 < vWeight k := by rw [vWeight_def]; positivity

theorem vWeight_nonneg (k : ℕ) : 0 ≤ vWeight k := (vWeight_pos k).le

theorem vWeight_le_one (k : ℕ) : vWeight k ≤ 1 := by
  rw [vWeight_def, div_le_one (by positivity)]
  linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]

theorem vWeight_antitone : Antitone vWeight := fun a b hab ↦ by
  rw [vWeight_def, vWeight_def]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab])

theorem vWeight_le_uWeight (k : ℕ) : vWeight k ≤ uWeight k := by
  rw [vWeight_def, uWeight_def]
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc Real.sqrt ((k : ℝ) + 1)
      ≤ Real.sqrt (((k : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt (le_self_pow₀ h1 (by norm_num : 2 ≠ 0))
    _ = (k : ℝ) + 1 := Real.sqrt_sq (by positivity)

/-- Dyadic harmonic lower bound: `1 + m / 2 ≤ ∑ k ∈ range (2 ^ m), vWeight k`. -/
theorem one_add_half_mul_le_sum_range_vWeight (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), vWeight k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.range (2 ^ (m + 1)) =
        Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hp : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    have hblock : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), vWeight k := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ vWeight k := fun k hk ↦ by
        rw [vWeight_def]
        have hklt : k < 2 ^ (m + 1) := (Finset.mem_Ico.mp hk).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hklt)
      calc (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            push_cast [pow_succ]; field_simp
        _ = ∑ _k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            congr 2; rw [pow_succ]; omega
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), vWeight k := Finset.sum_le_sum hterm
    rw [hsplit, Finset.sum_union hdisj]
    push_cast; linarith

/-- Dyadic harmonic upper bound: `∑ k ∈ range (2 ^ m - 1), vWeight k ≤ m`. -/
theorem sum_range_pred_pow_two_vWeight_le (m : ℕ) :
    ∑ k ∈ Finset.range (2 ^ m - 1), vWeight k ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hm2 : 2 ^ m - 1 ≤ 2 ^ (m + 1) - 1 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ m); omega
    have hsplit : Finset.range (2 ^ (m + 1) - 1) =
        Finset.range (2 ^ m - 1) ∪ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (2 ^ m - 1)) (Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    have hblock : ∑ k ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1), vWeight k ≤ 1 := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1),
          vWeight k ≤ 1 / ((2 ^ m : ℕ) : ℝ) := fun k hk ↦ by
        rw [vWeight_def]
        have hkge : 2 ^ m - 1 ≤ k := (Finset.mem_Ico.mp hk).1
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : 2 ^ m ≤ k + 1))
      calc ∑ k ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1), vWeight k
          ≤ ∑ _k ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1), (1 / ((2 ^ m : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ)) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            congr 2; rw [pow_succ]; omega
        _ = 1 := mul_one_div_cancel (by positivity)
    rw [hsplit, Finset.sum_union hdisj]
    push_cast; linarith

theorem not_summable_vWeight : ¬ Summable vWeight := fun h ↦ by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (∑' k, vWeight k))
  have h1 := one_add_half_mul_le_sum_range_vWeight m
  have h2 : ∑ k ∈ Finset.range (2 ^ m), vWeight k ≤ ∑' k, vWeight k :=
    h.sum_le_tsum (Finset.range (2 ^ m)) fun k _ ↦ vWeight_nonneg k
  linarith

theorem not_summable_uWeight : ¬ Summable uWeight := fun h ↦
  not_summable_vWeight (h.of_nonneg_of_le vWeight_nonneg vWeight_le_uWeight)

/-- Generic Lorentz extended norm on sequences `ℕ → 𝕜` supported on predicate `P` with weight
`w : ℕ → ℝ`. -/
noncomputable def lorentzENorm {𝕜 : Type*} [NormedField 𝕜] (w : ℕ → ℝ) (P : ℕ → Prop)
    (x : ℕ → 𝕜) : ℝ≥0∞ :=
  ⨆ (S : Finset ℕ) (_ : ∀ n ∈ S, P n) (σ : S ↪ ℕ),
    ∑ n : S, ENNReal.ofReal (w (σ n)) * ‖x n‖ₑ

section LorentzENormAPI

variable {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ} {P : ℕ → Prop}

private lemma orderEmb_ge (m : ℕ) (f : Fin m ↪o ℕ) (i : Fin m) : i.1 ≤ f i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle : k ≤ f ⟨k, hk'⟩ := ih hk'
    dsimp only
    omega

private lemma sum_le_sum_range_of_antitone (hw : Antitone w) (T : Finset ℕ) :
    ∑ t ∈ T, w t ≤ ∑ k ∈ Finset.range T.card, w k := by
  let e : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let f : Fin T.card ↪o ℕ := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ T))
  have h1 : ∑ t ∈ T, w t = ∑ i : Fin T.card, w (f i) := by
    rw [← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp e.toEquiv (fun t : T ↦ w t.1)).symm
  have h2 : ∑ i : Fin T.card, w (f i) ≤ ∑ i : Fin T.card, w i.1 :=
    Finset.sum_le_sum fun i _ ↦ hw (orderEmb_ge T.card f i)
  have h3 : ∑ i : Fin T.card, w i.1 = ∑ k ∈ Finset.range T.card, w k :=
    Fin.sum_univ_eq_sum_range w T.card
  exact (h1.trans_le h2).trans_eq h3

@[simp] theorem lorentzENorm_zero : lorentzENorm w P (0 : ℕ → 𝕜) = 0 := by
  simp [lorentzENorm]

theorem lorentzENorm_neg (x : ℕ → 𝕜) : lorentzENorm w P (-x) = lorentzENorm w P x := by
  simp [lorentzENorm]

theorem lorentzENorm_smul (c : 𝕜) (x : ℕ → 𝕜) :
    lorentzENorm w P (c • x) = ‖c‖ₑ * lorentzENorm w P x := by
  simp only [lorentzENorm, Pi.smul_apply, smul_eq_mul, eNorm_mul]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun S ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun σ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

theorem lorentzENorm_add_le (x y : ℕ → 𝕜) :
    lorentzENorm w P (x + y) ≤ lorentzENorm w P x + lorentzENorm w P y := by
  refine iSup_le fun S ↦ iSup_le fun hS ↦ iSup_le fun σ ↦ ?_
  calc ∑ n : S, ENNReal.ofReal (w (σ n)) * ‖x n + y n‖ₑ
      ≤ ∑ n : S, ENNReal.ofReal (w (σ n)) * (‖x n‖ₑ + ‖y n‖ₑ) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_right (eNorm_add_le _ _) _
    _ = (∑ n : S, ENNReal.ofReal (w (σ n)) * ‖x n‖ₑ) +
          (∑ n : S, ENNReal.ofReal (w (σ n)) * ‖y n‖ₑ) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ lorentzENorm w P x + lorentzENorm w P y :=
        add_le_add (le_iSup_of_le S <| le_iSup_of_le hS <| le_iSup_of_le σ le_rfl)
          (le_iSup_of_le S <| le_iSup_of_le hS <| le_iSup_of_le σ le_rfl)

theorem lorentzENorm_mono {x y : ℕ → 𝕜} (h : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) :
    lorentzENorm w P x ≤ lorentzENorm w P y :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_right (h n) _

theorem enorm_coord_le_lorentzENorm (hw0 : w 0 = 1) {x : ℕ → 𝕜} {n : ℕ} (hn : P n) :
    ‖x n‖ₑ ≤ lorentzENorm w P x := by
  let S : Finset ℕ := {n}
  have hS : ∀ m ∈ S, P m := fun m hm ↦ (Finset.mem_singleton.mp hm) ▸ hn
  let σ : S ↪ ℕ := ⟨fun _ ↦ 0, fun a b _ ↦ by
    ext; rw [Finset.mem_singleton.mp a.2, Finset.mem_singleton.mp b.2]⟩
  calc ‖x n‖ₑ = ENNReal.ofReal (w 0) * ‖x n‖ₑ := by simp [hw0]
    _ = ∑ m : S, ENNReal.ofReal (w (σ m)) * ‖x m‖ₑ := by
        rw [Finset.sum_eq_single ⟨n, Finset.mem_singleton_self n⟩]
        · rfl
        · intro b _ hb; exact absurd (Subtype.ext (Finset.mem_singleton.mp b.2)) hb
        · intro h; exact absurd (Finset.mem_univ _) h
    _ ≤ lorentzENorm w P x := le_iSup_of_le S <| le_iSup_of_le hS <| le_iSup_of_le σ le_rfl

theorem lorentzENorm_single (hw_le1 : ∀ k, w k ≤ 1) (hw0 : w 0 = 1) (m : ℕ) (a : 𝕜)
    [Decidable (P m)] :
    lorentzENorm w P (Pi.single m a) = if P m then ‖a‖ₑ else 0 := by
  split_ifs with hm
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun σ ↦ ?_
      by_cases hmS : m ∈ S
      · rw [Finset.sum_eq_single ⟨m, hmS⟩]
        · simp only [Pi.single_eq_same]
          exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr (hw_le1 _))
        · intro b _ hb
          have hne : b.1 ≠ m := fun h ↦ hb (Subtype.ext h)
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · refine (Finset.sum_eq_zero fun b _ ↦ ?_).le.trans bot_le
        have hne : b.1 ≠ m := fun h ↦ hmS (h ▸ b.2)
        simp [Pi.single_eq_of_ne hne]
    · simpa using enorm_coord_le_lorentzENorm (𝕜 := 𝕜) (w := w) (P := P) hw0 hm
        (x := Pi.single m a)
  · refine le_antisymm ?_ bot_le
    refine iSup_le fun S ↦ iSup_le fun hS ↦ iSup_le fun σ ↦ ?_
    refine (Finset.sum_eq_zero fun b _ ↦ ?_).le
    have hne : b.1 ≠ m := fun h ↦ hm (h ▸ hS b.1 b.2)
    simp [Pi.single_eq_of_ne hne]

/-- Exact formula for `lorentzENorm` on indicator sequences of finite sets `A`. -/
theorem lorentzENorm_indicator [DecidablePred P] (hw_nn : ∀ k, 0 ≤ w k) (hw_anti : Antitone w)
    (A : Finset ℕ) :
    lorentzENorm w P (fun n : ℕ ↦ if n ∈ A then (1 : 𝕜) else 0) =
      ENNReal.ofReal (∑ k ∈ Finset.range (A.filter P).card, w k) := by
  classical
  let A_P : Finset ℕ := A.filter P
  refine le_antisymm ?_ ?_
  · refine iSup_le fun S ↦ iSup_le fun hS ↦ iSup_le fun σ ↦ ?_
    let S' : Finset ℕ := S.filter (· ∈ A)
    have hS'_sub : S' ⊆ A_P := fun n hn ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).2, hS n (Finset.mem_filter.mp hn).1⟩
    have hcard : S'.card ≤ A_P.card := Finset.card_le_card hS'_sub
    have hsum_eq :
        (∑ n : S, ENNReal.ofReal (w (σ n)) *
          ‖if n.1 ∈ A then (1 : 𝕜) else 0‖ₑ) =
        ENNReal.ofReal (∑ n ∈ S'.attach, w (σ ⟨n.1, (Finset.mem_filter.mp n.2).1⟩)) := by
      have h1 : ∀ n : S, ENNReal.ofReal (w (σ n)) *
          ‖if n.1 ∈ A then (1 : 𝕜) else 0‖ₑ =
          if n.1 ∈ A then ENNReal.ofReal (w (σ n)) else 0 := fun n ↦ by
        split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hw_nn _]
      refine Finset.sum_bij'
        (fun n hn ↦ ⟨n.1, Finset.mem_filter.mpr ⟨n.2, (Finset.mem_filter.mp hn).2⟩⟩)
        (fun n _ ↦ ⟨n.1, (Finset.mem_filter.mp n.2).1⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun n _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp n.2).2⟩)
        (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ rfl)
    rw [hsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    let g : S' → ℕ := fun n ↦ σ ⟨n.1, (Finset.mem_filter.mp n.2).1⟩
    have hginj : Function.Injective g := fun a b hab ↦
      Subtype.ext (congrArg (fun x : S ↦ x.1) (σ.injective hab))
    let T : Finset ℕ := S'.attach.image g
    have hTcard : T.card = S'.card := by
      rw [Finset.card_image_of_injective _
          (fun a b hab ↦ Subtype.ext (congrArg (fun x : S' ↦ x.1) (hginj hab))),
        Finset.card_attach]
    have hTg : ∑ n ∈ S'.attach, w (g n) = ∑ t ∈ T, w t :=
      (Finset.sum_image (f := w)
        fun a _ b _ hab ↦ Subtype.ext (congrArg (fun x : S' ↦ x.1) (hginj hab))).symm
    calc ∑ n ∈ S'.attach, w (σ ⟨n.1, (Finset.mem_filter.mp n.2).1⟩)
        = ∑ t ∈ T, w t := hTg
      _ ≤ ∑ k ∈ Finset.range T.card, w k := sum_le_sum_range_of_antitone hw_anti T
      _ = ∑ k ∈ Finset.range S'.card, w k := by rw [hTcard]
      _ ≤ ∑ k ∈ Finset.range A_P.card, w k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard) fun _ _ _ ↦ hw_nn _
  · have hAP : ∀ n ∈ A_P, P n := fun _ hn ↦ (Finset.mem_filter.mp hn).2
    let e : A_P ≃ Fin A_P.card :=
      (Fintype.equivFin A_P).trans (Fin.castOrderIso (Fintype.card_coe A_P)).toEquiv
    let σ : A_P ↪ ℕ := e.toEmbedding.trans Fin.valEmbedding
    have hsum :
        (∑ n : A_P, ENNReal.ofReal (w (σ n)) *
          ‖if n.1 ∈ A then (1 : 𝕜) else 0‖ₑ) =
        ENNReal.ofReal (∑ k ∈ Finset.range A_P.card, w k) := by
      have hterm : ∀ n : A_P, ENNReal.ofReal (w (σ n)) *
          ‖if n.1 ∈ A then (1 : 𝕜) else 0‖ₑ = ENNReal.ofReal (w (σ n)) := fun n ↦ by
        simp [(Finset.mem_filter.mp n.2).1]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hw_nn _]
      congr 1
      have hσ : ∀ i : A_P, w (σ i) = w (e i).1 := fun _ ↦ rfl
      simp_rw [hσ]
      rw [Equiv.sum_comp e (fun i : Fin A_P.card ↦ w i.1), Fin.sum_univ_eq_sum_range]
    exact hsum ▸ le_iSup_of_le A_P (le_iSup_of_le hAP (le_iSup_of_le σ le_rfl))

private lemma lorentzENorm_eq_iSup_equiv (hw_anti : Antitone w) (x : ℕ → 𝕜) :
    lorentzENorm w P x =
      ⨆ (S : Finset ℕ) (_ : ∀ n ∈ S, P n) (π : S ≃ Fin S.card),
        ∑ n : S, ENNReal.ofReal (w (π n)) * ‖x n‖ₑ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun S ↦ iSup_le fun hS ↦ iSup_le fun σ ↦ ?_
    let T : Finset ℕ := Finset.univ.image σ
    have hTcard : T.card = S.card := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_coe]
    let eT : Fin T.card ≃o T := T.orderIsoOfFin rfl
    let eST : S ≃ T := Equiv.ofBijective
      (fun n : S ↦ (⟨σ n, Finset.mem_image_of_mem σ (Finset.mem_univ n)⟩ : T))
      ⟨fun a b h ↦ σ.injective (congrArg (fun x : T ↦ x.1) h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨a, Subtype.ext rfl⟩⟩
    let π : S ≃ Fin S.card :=
      (eST.trans eT.toEquiv.symm).trans (Fin.castOrderIso hTcard).toEquiv
    have hle : ∀ n : S, (π n : ℕ) ≤ σ n := fun n ↦ by
      let i : Fin T.card := eT.symm (eST n)
      have hi1 : (π n : ℕ) = i.1 := by simp [π, i]
      have hi2 : eT i = eST n := eT.apply_symm_apply _
      have hi3 : (eT i : ℕ) = σ n := congrArg (fun x : T ↦ x.1) hi2
      rw [hi1, ← hi3]
      exact orderEmb_ge T.card (eT.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ T))) i
    refine (Finset.sum_le_sum fun n _ ↦
      mul_le_mul' (ENNReal.ofReal_le_ofReal (hw_anti (hle n))) le_rfl).trans ?_
    exact le_iSup_of_le S <| le_iSup_of_le hS <| le_iSup_of_le π le_rfl
  · refine iSup_le fun S ↦ iSup_le fun hS ↦ iSup_le fun π ↦ ?_
    let σ : S ↪ ℕ := π.toEmbedding.trans Fin.valEmbedding
    exact le_iSup_of_le S <| le_iSup_of_le hS <| le_iSup_of_le σ le_rfl

private lemma exists_mem_le_sum_range_gt (hw_nn : ∀ k, 0 ≤ w k) (hw_nsum : ¬ Summable w)
    (R : ℝ) : ∃ M : ℕ, R < ∑ k ∈ Finset.range M, w k := by
  by_contra hnot; push Not at hnot
  exact hw_nsum (summable_of_sum_range_le hw_nn hnot)

private lemma coord_tendsto_zero_of_lorentzENorm_lt_top (hw_nn : ∀ k, 0 ≤ w k)
    (hw_nsum : ¬ Summable w) {x : ℕ → 𝕜}
    (hx : lorentzENorm w P x < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, P n → ‖x n‖ ≤ δ := by
  by_contra hnot; push Not at hnot
  let L : ℝ := (lorentzENorm w P x).toReal
  obtain ⟨M, hM⟩ := exists_mem_le_sum_range_gt hw_nn hw_nsum (L / δ)
  have hbuild : ∀ k : ℕ, ∃ f : Fin k → ℕ,
      StrictMono f ∧ ∀ i : Fin k, P (f i) ∧ δ < ‖x (f i)‖ := fun k ↦ by
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨f, hfmono, hfprop⟩ := ih
      let N : ℕ := (Finset.univ.image f).sup id + 1
      obtain ⟨n, hnN, hnP, hnx⟩ := hnot N
      refine ⟨Fin.snoc f n, ?_, fun i ↦ ?_⟩
      · intro i j hij
        by_cases hj : j = Fin.last k
        · subst hj
          obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hij.ne
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          have hle : f i' ≤ (Finset.univ.image f).sup id :=
            Finset.le_sup (f := id) (Finset.mem_image_of_mem f (Finset.mem_univ i'))
          omega
        · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj
          have hi : i ≠ Fin.last k := fun h ↦ by
            subst h; exact absurd hij (not_lt_of_ge (Fin.le_last _))
          obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hfmono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · induction i using Fin.lastCases with
        | last => simpa using ⟨hnP, hnx⟩
        | cast i => simpa using hfprop i
  obtain ⟨f, hfmono, hfprop⟩ := hbuild M
  let S : Finset ℕ := Finset.univ.image f
  have hS : ∀ n ∈ S, P n := fun n hn ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn; exact (hfprop i).1
  have hScard : S.card = M := by
    rw [Finset.card_image_of_injective _ hfmono.injective, Finset.card_univ, Fintype.card_fin]
  let e : S ≃ Fin M := (Equiv.ofBijective
    (fun i : Fin M ↦ (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : S))
    ⟨fun a b h ↦ hfmono.injective (congrArg (fun x : S ↦ x.1) h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, Subtype.ext rfl⟩⟩).symm
  let σ : S ↪ ℕ := e.toEmbedding.trans Fin.valEmbedding
  have hlow : ENNReal.ofReal (δ * ∑ k ∈ Finset.range M, w k) ≤ lorentzENorm w P x := by
    calc ENNReal.ofReal (δ * ∑ k ∈ Finset.range M, w k)
        = ENNReal.ofReal (∑ k ∈ Finset.range M, w k * δ) := by
          rw [← Finset.sum_mul]; ring_nf
      _ = ∑ k ∈ Finset.range M, ENNReal.ofReal (w k * δ) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw_nn k) hδ.le
      _ = ∑ i : Fin M, ENNReal.ofReal (w i.1) * ENNReal.ofReal δ := by
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ENNReal.ofReal (w k * δ)) M]
          exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hw_nn i.1)
      _ = ∑ n : S, ENNReal.ofReal (w (σ n)) * ENNReal.ofReal δ := by
          exact (Equiv.sum_comp e (fun i : Fin M ↦ ENNReal.ofReal (w i.1) * ENNReal.ofReal δ)).symm
      _ ≤ ∑ n : S, ENNReal.ofReal (w (σ n)) * ‖x n‖ₑ := by
          refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_right ?_ _
          rw [← ofReal_norm]
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp n.2
          exact ENNReal.ofReal_le_ofReal (hi ▸ (hfprop i).2.le)
      _ ≤ lorentzENorm w P x := le_iSup_of_le S <| le_iSup_of_le hS <| le_iSup_of_le σ le_rfl
  have hreal := ENNReal.toReal_mono hx.ne hlow
  rw [ENNReal.toReal_ofReal (mul_nonneg hδ.le (Finset.sum_nonneg fun k _ ↦ hw_nn k))] at hreal
  have hlt : L < δ * ∑ k ∈ Finset.range M, w k := (div_lt_iff₀' hδ).mp hM
  linarith

/-- Tail convergence of `lorentzENorm` when `w` is antitone and non-summable. -/
theorem tendsto_lorentzENorm_tail_zero (hw_nn : ∀ k, 0 ≤ w k) (hw_anti : Antitone w)
    (hw_nsum : ¬ Summable w) {x : ℕ → 𝕜} (hx : lorentzENorm w P x < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, lorentzENorm w P (fun n ↦ if N ≤ n then x n else 0) ≤ ENNReal.ofReal ε := by
  classical
  let L : ℝ≥0∞ := lorentzENorm w P x
  by_cases hL0 : L = 0
  · refine ⟨0, ?_⟩
    calc lorentzENorm w P (fun n ↦ if 0 ≤ n then x n else 0)
        ≤ L := lorentzENorm_mono fun n ↦ by split_ifs <;> simp
      _ = 0 := hL0
      _ ≤ ENNReal.ofReal ε := bot_le
  · have hL_lt : L - ENNReal.ofReal (ε / 2) < lorentzENorm w P x :=
      ENNReal.sub_lt_self hx.ne hL0 (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    rw [lorentzENorm_eq_iSup_equiv hw_anti x] at hL_lt
    obtain ⟨S₀, hS₀_lt0⟩ := lt_iSup_iff.mp hL_lt
    obtain ⟨hS₀, hS₀_lt⟩ := lt_iSup_iff.mp hS₀_lt0
    obtain ⟨π₀, hπ₀⟩ := lt_iSup_iff.mp hS₀_lt
    let K : ℕ := S₀.card
    let W : ℝ := ∑ k ∈ Finset.range K, w k
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun k _ ↦ hw_nn k
    let δ : ℝ := (ε / 2) / (W + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨N₁, hN₁⟩ := coord_tendsto_zero_of_lorentzENorm_lt_top hw_nn hw_nsum hx hδ
    let N : ℕ := max (S₀.sup id + 1) N₁
    refine ⟨N, iSup_le fun S ↦ iSup_le fun hS ↦ iSup_le fun σ ↦ ?_⟩
    let S_tail : Finset ℕ := S.filter (N ≤ ·)
    let S₁ : Finset ℕ := S_tail.filter (fun n ↦ ∃ h : n ∈ S, σ ⟨n, h⟩ < K)
    let S₂ : Finset ℕ := S_tail.filter (fun n ↦ ∃ h : n ∈ S, K ≤ σ ⟨n, h⟩)
    have hsplit : (∑ n : S, ENNReal.ofReal (w (σ n)) *
        ‖if N ≤ n.1 then x n.1 else 0‖ₑ) =
        (∑ n : S₁, ENNReal.ofReal
          (w (σ ⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩)) * ‖x n.1‖ₑ) +
        (∑ n : S₂, ENNReal.ofReal
          (w (σ ⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩)) * ‖x n.1‖ₑ) := by
      have h1 : ∀ n : S, ENNReal.ofReal (w (σ n)) * ‖if N ≤ n.1 then x n.1 else 0‖ₑ =
          if N ≤ n.1 then ENNReal.ofReal (w (σ n)) * ‖x n.1‖ₑ else 0 := fun n ↦ by
        split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter]
      have hdisj : Disjoint (Finset.univ.filter fun n : S ↦ N ≤ n.1 ∧ σ n < K)
          (Finset.univ.filter fun n : S ↦ N ≤ n.1 ∧ K ≤ σ n) :=
        Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
          have hlt := (Finset.mem_filter.mp hn1).2.2
          have hge := (Finset.mem_filter.mp hn2).2.2
          omega
      have hunion : Finset.univ.filter (fun n : S ↦ N ≤ n.1) =
          (Finset.univ.filter fun n : S ↦ N ≤ n.1 ∧ σ n < K) ∪
          (Finset.univ.filter fun n : S ↦ N ≤ n.1 ∧ K ≤ σ n) := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h3 : σ n < K
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr ⟨h1, h2, not_lt.mp h3⟩
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij'
          (fun (n : S) (hn : n ∈ Finset.univ.filter fun n : S ↦ N ≤ n.1 ∧ σ n < K) ↦
            (⟨n.1, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨n.2, (Finset.mem_filter.mp hn).2.1⟩,
               ⟨n.2, (Finset.mem_filter.mp hn).2.2⟩⟩⟩ : S₁))
          (fun (n : S₁) _ ↦
            (⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩ : S))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun n _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
             (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).2,
             (Finset.mem_filter.mp n.2).2.choose_spec⟩)
          (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ rfl)
      · refine Finset.sum_bij'
          (fun (n : S) (hn : n ∈ Finset.univ.filter fun n : S ↦ N ≤ n.1 ∧ K ≤ σ n) ↦
            (⟨n.1, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨n.2, (Finset.mem_filter.mp hn).2.1⟩,
               ⟨n.2, (Finset.mem_filter.mp hn).2.2⟩⟩⟩ : S₂))
          (fun (n : S₂) _ ↦
            (⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩ : S))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun n _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
             (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).2,
             (Finset.mem_filter.mp n.2).2.choose_spec⟩)
          (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ rfl)
    have hsum₁ : (∑ n : S₁, ENNReal.ofReal
        (w (σ ⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩)) * ‖x n.1‖ₑ) ≤
        ENNReal.ofReal (ε / 2) := by
      let f₁ : S₁ → ℕ := fun n ↦ σ ⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩
      have hf₁_inj : Function.Injective f₁ := fun a b hab ↦
        Subtype.ext (congrArg (fun x : S ↦ x.1) (σ.injective hab))
      have hf₁_range : ∀ n : S₁, f₁ n ∈ Finset.range K := fun n ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp n.2).2.choose_spec
      have hf₁_sub : Finset.univ.image f₁ ⊆ Finset.range K :=
        Finset.image_subset_iff.mpr fun n _ ↦ hf₁_range n
      calc ∑ n : S₁, ENNReal.ofReal (w (f₁ n)) * ‖x n.1‖ₑ
          ≤ ∑ n : S₁, ENNReal.ofReal (w (f₁ n)) * ENNReal.ofReal δ := by
            refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_right ?_ _
            rw [← ofReal_norm]
            have hnN : N ≤ n.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).2
            have hnP : P n.1 := hS n.1 (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1
            exact ENNReal.ofReal_le_ofReal (hN₁ n.1 ((le_max_right _ _).trans hnN) hnP)
        _ = ENNReal.ofReal δ * ∑ n : S₁, ENNReal.ofReal (w (f₁ n)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ENNReal.ofReal δ * ∑ k ∈ Finset.range K, ENNReal.ofReal (w k) := by
            refine mul_le_mul_right ?_ _
            calc ∑ n : S₁, ENNReal.ofReal (w (f₁ n))
                = ∑ k ∈ Finset.univ.image f₁, ENNReal.ofReal (w k) :=
                  (Finset.sum_image (f := fun k ↦ ENNReal.ofReal (w k))
                    fun a _ b _ hab ↦ hf₁_inj hab).symm
              _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (w k) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hf₁_sub fun _ _ _ ↦ bot_le
        _ = ENNReal.ofReal (δ * W) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nn k), ← ENNReal.ofReal_mul hδ.le]
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal <| by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < W + 1)]
            nlinarith [half_pos hε]
    have hsum₂ : (∑ n : S₂, ENNReal.ofReal
        (w (σ ⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩)) * ‖x n.1‖ₑ) ≤
        ENNReal.ofReal (ε / 2) := by
      have hdisj02 : Disjoint S₀ S₂ := Finset.disjoint_left.mpr fun n hn0 hn2 ↦ by
        have h1 : n ≤ S₀.sup id := Finset.le_sup (f := id) hn0
        have h2 : N ≤ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).2
        have h3 : S₀.sup id + 1 ≤ N := le_max_left _ _
        omega
      let S' : Finset ℕ := S₀ ∪ S₂
      have hS' : ∀ n ∈ S', P n := fun n hn ↦ by
        rcases Finset.mem_union.mp hn with h | h
        · exact hS₀ n h
        · exact hS n (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      let g : S' → ℕ := fun n ↦
        if h0 : n.1 ∈ S₀ then (π₀ ⟨n.1, h0⟩).1
        else σ ⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp
          ((Finset.mem_union.mp n.2).resolve_left h0)).1).1⟩
      have hginj : Function.Injective g := fun a b hab ↦ by
        by_cases ha : a.1 ∈ S₀ <;> by_cases hb : b.1 ∈ S₀
        · simp only [g, dite_eq_left ha, dite_eq_left hb] at hab
          exact Subtype.ext (congrArg (fun x : S₀ ↦ x.1) (π₀.injective (Fin.ext hab)))
        · simp only [g, dite_eq_left ha, dite_eq_right hb] at hab
          have h1 : (π₀ ⟨a.1, ha⟩).1 < K := (π₀ ⟨a.1, ha⟩).2
          have h2 :=
            (Finset.mem_filter.mp ((Finset.mem_union.mp b.2).resolve_left hb)).2.choose_spec
          omega
        · simp only [g, dite_eq_right ha, dite_eq_left hb] at hab
          have h1 :=
            (Finset.mem_filter.mp ((Finset.mem_union.mp a.2).resolve_left ha)).2.choose_spec
          have h2 : (π₀ ⟨b.1, hb⟩).1 < K := (π₀ ⟨b.1, hb⟩).2
          omega
        · simp only [g, dite_eq_right ha, dite_eq_right hb] at hab
          exact Subtype.ext (congrArg (fun x : S ↦ x.1) (σ.injective hab))
      let σ' : S' ↪ ℕ := ⟨g, hginj⟩
      let A₀ : ℝ≥0∞ := ∑ n : S₀, ENNReal.ofReal (w (π₀ n)) * ‖x n.1‖ₑ
      let A₂ : ℝ≥0∞ := ∑ n : S₂, ENNReal.ofReal
        (w (σ ⟨n.1, (Finset.mem_filter.mp (Finset.mem_filter.mp n.2).1).1⟩)) * ‖x n.1‖ₑ
      let e : S₀ ⊕ S₂ ≃ S' :=
        { toFun := Sum.elim
            (fun n ↦ ⟨n.1, Finset.mem_union_left S₂ n.2⟩)
            (fun n ↦ ⟨n.1, Finset.mem_union_right S₀ n.2⟩)
          invFun := fun n ↦
            if h0 : n.1 ∈ S₀ then Sum.inl ⟨n.1, h0⟩
            else Sum.inr ⟨n.1, (Finset.mem_union.mp n.2).resolve_left h0⟩
          left_inv := fun z ↦ by
            cases z with
            | inl n => simp [n.2]
            | inr n =>
              have hn0 : n.1 ∉ S₀ := Finset.disjoint_right.mp hdisj02 n.2
              simp [hn0]
          right_inv := fun n ↦ by
            by_cases h0 : n.1 ∈ S₀
            · simp [h0]
            · simp [h0] }
      have hsum_union : (∑ n : S', ENNReal.ofReal (w (σ' n)) * ‖x n.1‖ₑ) = A₀ + A₂ := by
        rw [← Equiv.sum_comp e (fun n : S' ↦ ENNReal.ofReal (w (σ' n)) * ‖x n.1‖ₑ),
          Fintype.sum_sum_type]
        congr 1
        · exact Finset.sum_congr rfl fun n _ ↦ by
            simp only [e, σ', g, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk,
              Sum.elim_inl, dite_eq_left n.2]
        · exact Finset.sum_congr rfl fun n _ ↦ by
            have hn0 : n.1 ∉ S₀ := Finset.disjoint_right.mp hdisj02 n.2
            simp only [e, σ', g, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk,
              Sum.elim_inr, dite_eq_right hn0]
      have hleL : A₀ + A₂ ≤ L :=
        hsum_union ▸ le_iSup_of_le S' (le_iSup_of_le hS' (le_iSup_of_le σ' le_rfl))
      have hLle : L ≤ A₀ + ENNReal.ofReal (ε / 2) := by
        exact tsub_le_iff_right.mp hπ₀.le
      have hA₀_fin : A₀ ≠ ⊤ := by
        have hA₀_le : A₀ ≤ L := by
          dsimp only [A₀, L]
          rw [lorentzENorm_eq_iSup_equiv hw_anti x]
          exact le_iSup_of_le S₀ <| le_iSup_of_le hS₀ <| le_iSup_of_le π₀ le_rfl
        exact (lt_of_le_of_lt hA₀_le hx).ne
      exact (ENNReal.add_le_add_iff_left hA₀_fin).mp (hleL.trans hLle)
    rw [hsplit]
    calc _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hsum₁ hsum₂
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end LorentzENormAPI

/-- Combined extended norm `sepENorm x = dNorm x + dcNorm x` on `ℕ → 𝕜`. -/
noncomputable def sepENorm {𝕜 : Type*} [NormedField 𝕜] (x : ℕ → 𝕜) : ℝ≥0∞ :=
  lorentzENorm uWeight (· ∈ dyadicSet) x + lorentzENorm vWeight (· ∉ dyadicSet) x

theorem sepENorm_def {𝕜 : Type*} [NormedField 𝕜] (x : ℕ → 𝕜) :
    sepENorm x = lorentzENorm uWeight (· ∈ dyadicSet) x + lorentzENorm vWeight (· ∉ dyadicSet) x :=
  (rfl)

private lemma tendsto_sum_ennreal {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ≥0∞}
    {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (fun a ↦ f a i) atTop (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f a i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Lower semicontinuity / Fatou-type bound for `sepENorm` under coordinatewise convergence. -/
theorem sepENorm_le_of_tendsto {𝕜 : Type*} [RCLike 𝕜] {z : ℕ → 𝕜} {y : ℕ → ℕ → 𝕜}
    {L : ℝ≥0∞} (hy : ∀ n, Tendsto (fun a ↦ y a n) atTop (𝓝 (z n)))
    (hL : ∃ A : ℕ, ∀ a ≥ A, sepENorm (y a) ≤ L) :
    sepENorm z ≤ L := by
  by_cases hLtop : L = ⊤
  · rw [hLtop]; exact le_top
  obtain ⟨A, hA⟩ := hL
  have hterm : ∀ (S₁ : Finset ℕ) (_ : ∀ n ∈ S₁, n ∈ dyadicSet) (σ₁ : S₁ ↪ ℕ)
      (S₂ : Finset ℕ) (_ : ∀ n ∈ S₂, n ∉ dyadicSet) (σ₂ : S₂ ↪ ℕ),
      (∑ n : S₁, ENNReal.ofReal (uWeight (σ₁ n)) * ‖z n.1‖ₑ) +
        (∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖z n.1‖ₑ) ≤ L := by
    intro S₁ hS₁ σ₁ S₂ hS₂ σ₂
    have htend : Tendsto (fun a ↦
        (∑ n : S₁, ENNReal.ofReal (uWeight (σ₁ n)) * ‖y a n.1‖ₑ) +
        (∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖y a n.1‖ₑ)) atTop
        (𝓝 ((∑ n : S₁, ENNReal.ofReal (uWeight (σ₁ n)) * ‖z n.1‖ₑ) +
          (∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖z n.1‖ₑ))) := by
      have hterm₁ : ∀ n : S₁, Tendsto (fun a ↦ ENNReal.ofReal (uWeight (σ₁ n)) * ‖y a n.1‖ₑ)
          atTop (𝓝 (ENNReal.ofReal (uWeight (σ₁ n)) * ‖z n.1‖ₑ)) := fun n ↦ by
        simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (uWeight_nonneg _)]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp (hy n.1)))
      have hterm₂ : ∀ n : S₂, Tendsto (fun a ↦ ENNReal.ofReal (vWeight (σ₂ n)) * ‖y a n.1‖ₑ)
          atTop (𝓝 (ENNReal.ofReal (vWeight (σ₂ n)) * ‖z n.1‖ₑ)) := fun n ↦ by
        simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (vWeight_nonneg _)]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp (hy n.1)))
      exact (tendsto_sum_ennreal Finset.univ fun n _ ↦ hterm₁ n).add
        (tendsto_sum_ennreal Finset.univ fun n _ ↦ hterm₂ n)
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨A, fun a ha ↦ ?_⟩)
    calc (∑ n : S₁, ENNReal.ofReal (uWeight (σ₁ n)) * ‖y a n.1‖ₑ) +
          (∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖y a n.1‖ₑ)
        ≤ lorentzENorm uWeight (· ∈ dyadicSet) (y a) +
            lorentzENorm vWeight (· ∉ dyadicSet) (y a) :=
          add_le_add
            (le_iSup_of_le S₁ <| le_iSup_of_le hS₁ <| le_iSup_of_le σ₁ le_rfl)
            (le_iSup_of_le S₂ <| le_iSup_of_le hS₂ <| le_iSup_of_le σ₂ le_rfl)
      _ ≤ L := (sepENorm_def (y a)) ▸ hA a ha
  have hleft : lorentzENorm uWeight (· ∈ dyadicSet) z ≤ L :=
    iSup_le fun S₁ ↦ iSup_le fun hS₁ ↦ iSup_le fun σ₁ ↦ by
      have h := hterm S₁ hS₁ σ₁ ∅ (fun _ h ↦ by simp at h)
        ⟨Subtype.val, Subtype.val_injective⟩
      simpa using h
  have hstep : ∀ (S₂ : Finset ℕ) (_ : ∀ n ∈ S₂, n ∉ dyadicSet) (σ₂ : S₂ ↪ ℕ),
      (∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖z n.1‖ₑ) ≤ L := fun S₂ hS₂ σ₂ ↦ by
    have h := hterm ∅ (fun _ h ↦ by simp at h)
      ⟨Subtype.val, Subtype.val_injective⟩ S₂ hS₂ σ₂
    simpa using h
  let A_en : ℝ≥0∞ := lorentzENorm uWeight (· ∈ dyadicSet) z
  let B_en : ℝ≥0∞ := lorentzENorm vWeight (· ∉ dyadicSet) z
  have hA_ne : A_en ≠ ⊤ := (lt_of_le_of_lt hleft (lt_top_iff_ne_top.mpr hLtop)).ne
  have hmid : ∀ (S₂ : Finset ℕ) (_ : ∀ n ∈ S₂, n ∉ dyadicSet) (σ₂ : S₂ ↪ ℕ),
      A_en + (∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖z n.1‖ₑ) ≤ L := fun S₂ hS₂ σ₂ ↦ by
    let b : ℝ≥0∞ := ∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖z n.1‖ₑ
    have hb_le : b ≤ L := hstep S₂ hS₂ σ₂
    have hb_ne : b ≠ ⊤ := (lt_of_le_of_lt hb_le (lt_top_iff_ne_top.mpr hLtop)).ne
    have hA_le : A_en ≤ ENNReal.ofReal (L.toReal - b.toReal) :=
      iSup_le fun S₁ ↦ iSup_le fun hS₁ ↦ iSup_le fun σ₁ ↦ by
        let a : ℝ≥0∞ := ∑ n : S₁, ENNReal.ofReal (uWeight (σ₁ n)) * ‖z n.1‖ₑ
        have hab : a + b ≤ L := hterm S₁ hS₁ σ₁ S₂ hS₂ σ₂
        have ha_ne : a ≠ ⊤ :=
          (lt_of_le_of_lt (le_self_add.trans hab) (lt_top_iff_ne_top.mpr hLtop)).ne
        have hreal : a.toReal + b.toReal ≤ L.toReal := by
          rw [← ENNReal.toReal_add ha_ne hb_ne]; exact ENNReal.toReal_mono hLtop hab
        change a ≤ ENNReal.ofReal (L.toReal - b.toReal)
        rw [← ENNReal.ofReal_toReal ha_ne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hA_real : A_en.toReal ≤ L.toReal - b.toReal := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_le
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr (ENNReal.toReal_mono hLtop hb_le))] at hm
    change A_en + b ≤ L
    rw [← ENNReal.ofReal_toReal hA_ne, ← ENNReal.ofReal_toReal hb_ne, ← ENNReal.ofReal_toReal hLtop,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hB_le : B_en ≤ ENNReal.ofReal (L.toReal - A_en.toReal) :=
    iSup_le fun S₂ ↦ iSup_le fun hS₂ ↦ iSup_le fun σ₂ ↦ by
      let b : ℝ≥0∞ := ∑ n : S₂, ENNReal.ofReal (vWeight (σ₂ n)) * ‖z n.1‖ₑ
      have hab : A_en + b ≤ L := hmid S₂ hS₂ σ₂
      have hb_ne : b ≠ ⊤ :=
        (lt_of_le_of_lt (le_add_self.trans hab) (lt_top_iff_ne_top.mpr hLtop)).ne
      have hreal : A_en.toReal + b.toReal ≤ L.toReal := by
        rw [← ENNReal.toReal_add hA_ne hb_ne]; exact ENNReal.toReal_mono hLtop hab
      change b ≤ ENNReal.ofReal (L.toReal - A_en.toReal)
      rw [← ENNReal.ofReal_toReal hb_ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hB_ne : B_en ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB_le
  have hB_real : B_en.toReal ≤ L.toReal - A_en.toReal := by
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr (ENNReal.toReal_mono hLtop hleft))] at hm
  rw [sepENorm_def]
  change A_en + B_en ≤ L
  rw [← ENNReal.ofReal_toReal hA_ne, ← ENNReal.ofReal_toReal hB_ne,
    ← ENNReal.ofReal_toReal hLtop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end WeightsAndENorm

end Papers.arxiv_2208_13291
