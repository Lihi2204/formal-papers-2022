module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02029.GeometricAggregation

/-!
# Renewable Non-Cumulative Resource Constraints and Proposition 1 Relaxation

Formalization of the non-cumulative resource extension and its Proposition 1 relaxation bound from
Section 4 of Carrasco, Fuentes, and Moreno (`main_arXiv.tex`,
`arXiv:2209.02029`, lines 370–380):

1. **Original non-cumulative problem `\eqref{eq:OrigResourcesRenew}` (lines 370–374)**:
   `IsScheduleRenewFeasible`, `IsOrigRenewFeasibleAt`, `IsOrigRenewFeasible`,
   `origRenewOptValueAt`, `origRenewOptValue`, cumulative inclusion, and
   `scheduleEquivOrigRenewFeasibleAt`.
2. **Repaired relaxation & Proposition 1 (lines 375–379)**: `aggRenewCoeff`,
   `aggRenewCoeff_le_card_Icc_inter`, `IsAggRenewFeasible`, `IsAggRenewOptimal`,
   `aggRenewOptValue`, `aggMap_isAggRenewFeasible`, `origNPV_le_aggNPV_of_renew`, and
   `origRenewOptValue_le_aggRenewOptValue`.

## Main declarations

- `Papers.arxiv_2209_02029.IsScheduleRenewFeasible`,
  `Papers.arxiv_2209_02029.IsScheduleRenewFeasible.isScheduleFeasible`,
  `Papers.arxiv_2209_02029.IsOrigRenewFeasibleAt`,
  `Papers.arxiv_2209_02029.IsOrigRenewFeasible`,
  `Papers.arxiv_2209_02029.IsOrigRenewFeasibleAt.isOrigFeasibleAt`,
  `Papers.arxiv_2209_02029.IsOrigRenewOptimalAt`,
  `Papers.arxiv_2209_02029.IsOrigRenewOptimal`,
  `Papers.arxiv_2209_02029.origRenewOptValueAt`,
  `Papers.arxiv_2209_02029.origRenewOptValue`,
  `Papers.arxiv_2209_02029.zero_isOrigRenewFeasibleAt`,
  `Papers.arxiv_2209_02029.exists_isOrigRenewOptimalAt`,
  `Papers.arxiv_2209_02029.origRenewOptValueAt_nonneg`,
  `Papers.arxiv_2209_02029.isOrigRenewFeasibleAt_scheduleToBin_iff`,
  `Papers.arxiv_2209_02029.scheduleEquivOrigRenewFeasibleAt`.
- `Papers.arxiv_2209_02029.aggRenewCoeff`,
  `Papers.arxiv_2209_02029.aggRenewCoeff_le_card_Icc_inter`,
  `Papers.arxiv_2209_02029.IsAggRenewFeasible`, `Papers.arxiv_2209_02029.IsAggRenewOptimal`,
  `Papers.arxiv_2209_02029.aggRenewOptValue`,
  `Papers.arxiv_2209_02029.zero_isAggRenewFeasible`,
  `Papers.arxiv_2209_02029.exists_isAggRenewOptimal`,
  `Papers.arxiv_2209_02029.aggMap_isAggRenewFeasible`,
  `Papers.arxiv_2209_02029.origNPV_le_aggNPV_of_renew`,
  `Papers.arxiv_2209_02029.origRenewOptValue_le_aggRenewOptValue`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`), Section 4 (lines
  370–380): `\eqref{eq:OrigResourcesRenew}` and non-cumulative `\label{prop:UB}` counterpart.

## Formalization Notes

- Section 4 (line 376): using `aggRenewCoeff` and integer periods
  `intervalFirstPeriod ε t .. Nat.floor (tau ε t)` restores `\label{prop:UB}`; compiling
  counterexamples for the literal line 376 inequality and line 379 inapproximability are proved
  in `NonCumulativeCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Original Renewable Non-Cumulative Formulation `\eqref{eq:OrigResourcesRenew}` -/

section OrigRenewHelpers
variable {J : Type*}

private lemma sum_ite_mem_eq_mul_card_inter (A B : Finset ℕ) (q : ℝ) :
    (∑ s ∈ B, if s ∈ A then q else 0) = q * ((A ∩ B).card : ℝ) := by
  have hfil : B.filter (· ∈ A) = A ∩ B := by
    ext s; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma mem_Icc_active_iff {p u t : ℕ} (ht : 1 ≤ t) (hpu : p ≤ u) :
    t ∈ Finset.Icc (u + 1 - p) u ↔ u ∈ Finset.Icc t (t + p - 1) := by
  simp only [Finset.mem_Icc]; omega

private lemma finite_of_binary_support [Finite J] {P : (J → ℕ → ℝ) → Prop} (N : ℕ)
    (hbin : ∀ x, P x → ∀ j t, Optimization.IsBinary (x j t))
    (hsupp : ∀ x, P x → ∀ j t, N < t → x j t = 0) : Finite { x : J → ℕ → ℝ // P x } := by
  classical
  refine Finite.of_injective
    (fun (x : { x : J → ℕ → ℝ // P x }) (p : J × { t : ℕ // t ∈ Finset.Icc 0 N }) ↦
      decide (x.1 p.1 p.2.1 = 1)) fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext (funext fun j ↦
        funext fun t ↦ ?_)
  dsimp only; by_cases ht : t ∈ Finset.Icc 0 N
  · have hiff : x j t = 1 ↔ y j t = 1 := eq_iff_iff.mp
      (by simpa only [decide_eq_true_iff] using congrArg (· = true) (congr_fun hxy (j, ⟨t, ht⟩)))
    rcases hbin x hx j t with h0 | h1 <;> rcases hbin y hy j t with k0 | k1 <;> simp_all
  · rw [hsupp x hx j t (by rw [Finset.mem_Icc] at ht; omega),
      hsupp y hy j t (by rw [Finset.mem_Icc] at ht; omega)]

private lemma exists_max_of_binary_support [Finite J] {P : (J → ℕ → ℝ) → Prop} (N : ℕ)
    (hbin : ∀ x, P x → ∀ j t, Optimization.IsBinary (x j t))
    (hsupp : ∀ x, P x → ∀ j t, N < t → x j t = 0) (obj : (J → ℕ → ℝ) → ℝ)
    (hne : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → obj y ≤ obj x := by
  classical
  let _ : Finite { x : J → ℕ → ℝ // P x } := finite_of_binary_support N hbin hsupp
  have hS_fin := Set.finite_range (fun x : { x : J → ℕ → ℝ // P x } ↦ obj x.1)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨v_max, hv_mem, hv_max⟩ := hS_fin.toFinset.exists_max_image id
    ⟨obj x₀, hS_fin.mem_toFinset.mpr ⟨⟨x₀, hx₀⟩, rfl⟩⟩
  obtain ⟨⟨x_opt, hx_opt⟩, hx_eq⟩ := hS_fin.mem_toFinset.mp hv_mem
  exact ⟨x_opt, hx_opt, fun y hy ↦
    (hv_max (obj y) (hS_fin.mem_toFinset.mpr ⟨⟨y, hy⟩, rfl⟩)).trans_eq hx_eq.symm⟩

private lemma sum_Icc_scheduleToBin_renew {C : J → WithBot ℕ} {j : J} {p t : ℕ} {q : ℝ}
    (ht : 1 ≤ t) (hp : ∀ u : ℕ, C j = ↑u → p ≤ u) :
    ∑ u ∈ Finset.Icc t (t + p - 1), q * scheduleToBin C j u =
      match C j with | ⊥ => 0 | (u : ℕ) => if t ∈ Finset.Icc (u + 1 - p) u then q else 0 := by
  cases hCj : C j with
  | bot =>
    exact Finset.sum_eq_zero fun u _ ↦ by
      rw [scheduleToBin_of_ne (by rw [hCj]; exact WithBot.bot_ne_coe), mul_zero]
  | coe u₀ =>
    dsimp only; split_ifs with ht_act
    · have hu₀ : u₀ ∈ Finset.Icc t (t + p - 1) := (mem_Icc_active_iff ht (hp u₀ hCj)).mp ht_act
      refine (Finset.sum_eq_single u₀ (fun u _ hne ↦ ?_) (fun hn ↦ (hn hu₀).elim)).trans
        (by rw [scheduleToBin_of_eq hCj, mul_one])
      rw [scheduleToBin_of_ne (by rw [hCj]; exact fun h ↦ hne (WithBot.coe_eq_coe.mp h).symm),
        mul_zero]
    · refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : C j ≠ ↑u := by
        rw [hCj]; intro h
        exact ht_act ((mem_Icc_active_iff ht (hp u₀ hCj)).mpr (WithBot.coe_eq_coe.mp h ▸ hu))
      rw [scheduleToBin_of_ne hne, mul_zero]

end OrigRenewHelpers

section OrigRenew
variable {J K : Type*} [Fintype J]

/-- Feasibility of a schedule `C : J → WithBot ℕ` over `T` under `\eqref{eq:OrigResourcesRenew}`.
-/
def IsScheduleRenewFeasible (inst : ProjectInstance J K) (T : ℕ) (C : J → WithBot ℕ) : Prop :=
  (∀ j : J, ∀ t : ℕ, C j = ↑t → inst.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T) ∧
  (∀ j k : J, ∀ tj : ℕ, C j = ↑tj → inst.prec.Adj j k →
    ∃ tk : ℕ, C k = ↑tk ∧ tk + inst.procTime j ≤ tj) ∧
  (∀ t ∈ Finset.Icc 1 T, ∀ k : K, ∑ j : J, (match C j with
    | ⊥ => 0
    | (u : ℕ) => if t ∈ Finset.Icc (u + 1 - inst.procTime j) u then inst.demand j k else 0) ≤
      inst.avail t k)

lemma isScheduleRenewFeasible_def (i : ProjectInstance J K) (T : ℕ) (C : J → WithBot ℕ) :
    IsScheduleRenewFeasible i T C = ((∀ j : J, ∀ t : ℕ, C j = ↑t → i.procTime j ≤ t ∧ 1 ≤ t ∧
      t ≤ T) ∧ (∀ j k : J, ∀ tj : ℕ, C j = ↑tj → i.prec.Adj j k → ∃ tk : ℕ, C k = ↑tk ∧
      tk + i.procTime j ≤ tj) ∧ (∀ t ∈ Finset.Icc 1 T, ∀ k : K, ∑ j : J, (match C j with
      | ⊥ => 0
      | (u : ℕ) => if t ∈ Finset.Icc (u + 1 - i.procTime j) u then i.demand j k else 0) ≤
        i.avail t k)) := rfl

@[simp, grind =] theorem isScheduleRenewFeasible_iff (i : ProjectInstance J K) (T : ℕ)
    (C : J → WithBot ℕ) : IsScheduleRenewFeasible i T C ↔
      (∀ j : J, ∀ t : ℕ, C j = ↑t → i.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T) ∧
      (∀ j k : J, ∀ tj : ℕ, C j = ↑tj → i.prec.Adj j k → ∃ tk : ℕ, C k = ↑tk ∧
        tk + i.procTime j ≤ tj) ∧ (∀ t ∈ Finset.Icc 1 T, ∀ k : K, ∑ j : J, (match C j with
        | ⊥ => 0
        | (u : ℕ) => if t ∈ Finset.Icc (u + 1 - i.procTime j) u then i.demand j k else 0) ≤
          i.avail t k) := .rfl

theorem IsScheduleRenewFeasible.bounds {i : ProjectInstance J K} {T : ℕ} {C : J → WithBot ℕ}
    (hC : IsScheduleRenewFeasible i T C) {j : J} {t : ℕ} (hj : C j = ↑t) :
    i.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T := hC.1 j t hj

theorem IsScheduleRenewFeasible.prec_le {i : ProjectInstance J K} {T : ℕ} {C : J → WithBot ℕ}
    (hC : IsScheduleRenewFeasible i T C) {j k : J} {tj : ℕ} (hj : C j = ↑tj)
    (hjk : i.prec.Adj j k) : ∃ tk : ℕ, C k = ↑tk ∧ tk + i.procTime j ≤ tj := hC.2.1 j k tj hj hjk

theorem IsScheduleRenewFeasible.resources_le {i : ProjectInstance J K} {T : ℕ} {C : J → WithBot ℕ}
    (hC : IsScheduleRenewFeasible i T C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (k : K) :
    ∑ j : J, (match C j with
      | ⊥ => 0
      | (u : ℕ) => if t ∈ Finset.Icc (u + 1 - i.procTime j) u then i.demand j k else 0) ≤
      i.avail t k := hC.2.2 t ht k

/-- Leaving all jobs unscheduled (`⊥`) is renewable-feasible whenever availabilities are ≥ 0. -/
theorem isScheduleRenewFeasible_bot (i : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t, ∀ k : K, 0 ≤ i.avail t k) : IsScheduleRenewFeasible i T (fun _ ↦ ⊥) :=
  ⟨fun _ _ h ↦ absurd h WithBot.bot_ne_coe, fun _ _ _ h _ ↦ absurd h WithBot.bot_ne_coe,
    fun t _ k ↦ by simpa using hR t k⟩

/-- Every renewable non-cumulative feasible schedule is also cumulative-feasible. -/
theorem IsScheduleRenewFeasible.isScheduleFeasible {i : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} (hC : IsScheduleRenewFeasible i T C) : IsScheduleFeasible i T C := by
  rw [isScheduleFeasible_iff]; refine ⟨hC.1, hC.2.1, fun t ht k ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun s hs ↦ hC.resources_le (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Finset.mem_Icc.mp ht).2⟩) k
  refine (le_of_eq ?_).trans hsum; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases C j with
  | bot => simp
  | coe u => exact (sum_ite_mem_eq_mul_card_inter
      (Finset.Icc (u + 1 - i.procTime j) u) (Finset.Icc 1 t) (i.demand j k)).symm

/-- Feasibility of `x : J → ℕ → ℝ` over horizon `T` under `\eqref{eq:OrigResourcesRenew}`. -/
def IsOrigRenewFeasibleAt (inst : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) : Prop :=
  (∀ j t, Optimization.IsBinary (x j t)) ∧ (∀ j t, t ∉ Finset.Icc 1 T → x j t = 0) ∧
  (∀ j t, t < inst.procTime j → x j t = 0) ∧ (∀ j, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) ∧
  (∀ j k, inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
    ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - inst.procTime j), x k u) ∧
  (∀ t ∈ Finset.Icc 1 T, ∀ k, ∑ j : J, ∑ u ∈ Finset.Icc t (t + inst.procTime j - 1),
    inst.demand j k * x j u ≤ inst.avail t k)

lemma isOrigRenewFeasibleAt_def (i : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) :
    IsOrigRenewFeasibleAt i T x = ((∀ j t, Optimization.IsBinary (x j t)) ∧
      (∀ j t, t ∉ Finset.Icc 1 T → x j t = 0) ∧ (∀ j t, t < i.procTime j → x j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) ∧ (∀ j k, i.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
        ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - i.procTime j), x k u) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ k, ∑ j : J, ∑ u ∈ Finset.Icc t (t + i.procTime j - 1),
        i.demand j k * x j u ≤ i.avail t k)) := rfl

@[simp, grind =] theorem isOrigRenewFeasibleAt_iff (i : ProjectInstance J K) (T : ℕ)
    (x : J → ℕ → ℝ) : IsOrigRenewFeasibleAt i T x ↔ (∀ j t, Optimization.IsBinary (x j t)) ∧
      (∀ j t, t ∉ Finset.Icc 1 T → x j t = 0) ∧ (∀ j t, t < i.procTime j → x j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) ∧ (∀ j k, i.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
        ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - i.procTime j), x k u) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ k, ∑ j : J, ∑ u ∈ Finset.Icc t (t + i.procTime j - 1),
        i.demand j k * x j u ≤ i.avail t k) := .rfl

/-- Renewable non-cumulative MIP feasibility at the instance horizon `inst.horizon`. -/
abbrev IsOrigRenewFeasible (inst : ProjectInstance J K) (x : J → ℕ → ℝ) : Prop :=
  IsOrigRenewFeasibleAt inst inst.horizon x

section OrigRenewProj
variable {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ}

theorem IsOrigRenewFeasibleAt.binary (hx : IsOrigRenewFeasibleAt i T x) (j : J) (t : ℕ) :
    Optimization.IsBinary (x j t) := hx.1 j t

theorem IsOrigRenewFeasibleAt.nonneg (hx : IsOrigRenewFeasibleAt i T x) (j : J) (t : ℕ) :
    0 ≤ x j t := (hx.binary j t).nonneg

theorem IsOrigRenewFeasibleAt.le_one (hx : IsOrigRenewFeasibleAt i T x) (j : J) (t : ℕ) :
    x j t ≤ 1 := (hx.binary j t).le_one

theorem IsOrigRenewFeasibleAt.eq_zero_of_notMem (hx : IsOrigRenewFeasibleAt i T x) (j : J) {t : ℕ}
    (ht : t ∉ Finset.Icc 1 T) : x j t = 0 := hx.2.1 j t ht

theorem IsOrigRenewFeasibleAt.eq_zero_of_lt_procTime (hx : IsOrigRenewFeasibleAt i T x) (j : J)
    {t : ℕ} (ht : t < i.procTime j) : x j t = 0 := hx.2.2.1 j t ht

theorem IsOrigRenewFeasibleAt.sum_le_one (hx : IsOrigRenewFeasibleAt i T x) (j : J) :
    ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1 := hx.2.2.2.1 j

theorem IsOrigRenewFeasibleAt.prec_le (hx : IsOrigRenewFeasibleAt i T x) {j k : J}
    (hjk : i.prec.Adj j k) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - i.procTime j), x k u :=
  hx.2.2.2.2.1 j k hjk t ht

theorem IsOrigRenewFeasibleAt.resources_le (hx : IsOrigRenewFeasibleAt i T x) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (k : K) : ∑ j : J, ∑ u ∈ Finset.Icc t (t + i.procTime j - 1),
      i.demand j k * x j u ≤ i.avail t k := hx.2.2.2.2.2 t ht k

end OrigRenewProj

/-- Leaving all jobs unscheduled (`x = 0`) is renewable-feasible whenever availabilities are ≥ 0.
-/
theorem zero_isOrigRenewFeasibleAt (inst : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t : ℕ, ∀ k : K, 0 ≤ inst.avail t k) : IsOrigRenewFeasibleAt inst T (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp,
    fun _ _ _ _ _ ↦ by simp, fun t _ k ↦ by simpa using hR t k⟩

/-- Equivalence between `IsOrigRenewFeasibleAt` on `scheduleToBin C` and schedule feasibility. -/
theorem isOrigRenewFeasibleAt_scheduleToBin_iff {i : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} :
    IsOrigRenewFeasibleAt i T (scheduleToBin C) ↔ IsScheduleRenewFeasible i T C := by
  refine ⟨fun hx ↦ ?_, fun hC ↦ ?_⟩
  · have hbounds : ∀ j : J, ∀ t : ℕ, C j = ↑t → i.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T := by
      intro j t hCj; have h1 : scheduleToBin C j t = 1 := scheduleToBin_of_eq hCj
      exact ⟨(by by_contra hlt; linarith [hx.eq_zero_of_lt_procTime j (not_le.mp hlt)]),
        Finset.mem_Icc.mp (by by_contra hn; linarith [hx.eq_zero_of_notMem j hn])⟩
    refine ⟨hbounds, fun j k tj hCj hjk ↦ ?_, fun t ht k ↦ (le_of_eq (Finset.sum_congr rfl
      fun j _ ↦ (sum_Icc_scheduleToBin_renew (Finset.mem_Icc.mp ht).1
        fun u hu ↦ (hbounds j u hu).1).symm)).trans (hx.resources_le ht k)⟩
    have htj : tj ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(hbounds j tj hCj).2.1, (hbounds j tj hCj).2.2⟩
    have h1_le : (1 : ℝ) ≤ ∑ u ∈ Finset.Icc 1 tj, scheduleToBin C j u :=
      (scheduleToBin_of_eq hCj).symm.trans_le (Finset.single_le_sum
        (fun u _ ↦ (isBinary_scheduleToBin C j u).nonneg)
        (Finset.mem_Icc.mpr ⟨(hbounds j tj hCj).2.1, le_rfl⟩))
    obtain ⟨tk, htk_mem, htk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (lt_of_lt_of_le zero_lt_one (h1_le.trans (hx.prec_le hjk htj))).ne'
    exact ⟨tk, by by_contra hne; exact htk_ne (scheduleToBin_of_ne hne),
      by have := (Finset.mem_Icc.mp htk_mem).2; have := (hbounds j tj hCj).1; omega⟩
  · have hx := isOrigFeasibleAt_scheduleToBin_iff.mpr hC.isScheduleFeasible
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, fun t ht k ↦
      (le_of_eq (Finset.sum_congr rfl fun j _ ↦ sum_Icc_scheduleToBin_renew (Finset.mem_Icc.mp ht).1
        fun u hu ↦ (hC.bounds hu).1)).trans (hC.resources_le ht k)⟩

section OrigRenewEquivOpt
variable {i : ProjectInstance J K} {T : ℕ}

/-- If `x` is renewable MIP-feasible, `binToSchedule T x` is renewable schedule-feasible. -/
theorem isScheduleRenewFeasible_binToSchedule_of_isOrigRenewFeasibleAt {x : J → ℕ → ℝ}
    (hx : IsOrigRenewFeasibleAt i T x) : IsScheduleRenewFeasible i T (binToSchedule T x) := by
  rw [← isOrigRenewFeasibleAt_scheduleToBin_iff]
  rwa [scheduleToBin_binToSchedule hx.binary (fun j _ ht ↦ hx.eq_zero_of_notMem j ht) hx.sum_le_one]

/-- Every renewable MIP-feasible binary vector `x` is also cumulative MIP-feasible. -/
theorem IsOrigRenewFeasibleAt.isOrigFeasibleAt {x : J → ℕ → ℝ} (hx : IsOrigRenewFeasibleAt i T x) :
    IsOrigFeasibleAt i T x := by
  rw [← scheduleToBin_binToSchedule hx.binary (fun j _ ht ↦ hx.eq_zero_of_notMem j ht)
    hx.sum_le_one, isOrigFeasibleAt_scheduleToBin_iff]
  exact (isScheduleRenewFeasible_binToSchedule_of_isOrigRenewFeasibleAt hx).isScheduleFeasible

/-- Bijection between renewable schedules and solutions of `\eqref{eq:OrigResourcesRenew}`. -/
noncomputable def scheduleEquivOrigRenewFeasibleAt (inst : ProjectInstance J K) (T : ℕ) :
    { C : J → WithBot ℕ // IsScheduleRenewFeasible inst T C } ≃
      { x : J → ℕ → ℝ // IsOrigRenewFeasibleAt inst T x } where
  toFun C := ⟨scheduleToBin C.1, isOrigRenewFeasibleAt_scheduleToBin_iff.mpr C.2⟩
  invFun x :=
    ⟨binToSchedule T x.1, isScheduleRenewFeasible_binToSchedule_of_isOrigRenewFeasibleAt x.2⟩
  left_inv C := Subtype.ext
    (binToSchedule_scheduleToBin fun _ _ h ↦ ⟨(C.2.bounds h).2.1, (C.2.bounds h).2.2⟩)
  right_inv x := Subtype.ext (scheduleToBin_binToSchedule x.2.binary
    (fun j _ ht ↦ x.2.eq_zero_of_notMem j ht) x.2.sum_le_one)

@[simp] theorem scheduleEquivOrigRenewFeasibleAt_apply (i : ProjectInstance J K) (T : ℕ)
    (C : { C : J → WithBot ℕ // IsScheduleRenewFeasible i T C }) :
    (scheduleEquivOrigRenewFeasibleAt i T C).1 = scheduleToBin C.1 := rfl

@[simp] theorem scheduleEquivOrigRenewFeasibleAt_symm_apply (i : ProjectInstance J K) (T : ℕ)
    (x : { x : J → ℕ → ℝ // IsOrigRenewFeasibleAt i T x }) :
    ((scheduleEquivOrigRenewFeasibleAt i T).symm x).1 = binToSchedule T x.1 := rfl

/-- Value preservation from `scheduleNPV` to `origNPVAt` on renewable-feasible schedules. -/
theorem origNPVAt_scheduleToBin_of_renewFeasible {C : J → WithBot ℕ}
    (hC : IsScheduleRenewFeasible i T C) : origNPVAt i T (scheduleToBin C) = scheduleNPV i C :=
  origNPVAt_scheduleToBin_of_feasible hC.isScheduleFeasible

/-- Value preservation from `origNPVAt` to `scheduleNPV` on renewable MIP-feasible vectors. -/
theorem scheduleNPV_binToSchedule_of_renewFeasible {x : J → ℕ → ℝ}
    (hx : IsOrigRenewFeasibleAt i T x) : scheduleNPV i (binToSchedule T x) = origNPVAt i T x :=
  scheduleNPV_binToSchedule hx.isOrigFeasibleAt

/-- Optimality of a renewable-feasible solution `x` over horizon `T`. -/
def IsOrigRenewOptimalAt (inst : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) : Prop :=
  IsOrigRenewFeasibleAt inst T x ∧
    ∀ y : J → ℕ → ℝ, IsOrigRenewFeasibleAt inst T y → origNPVAt inst T y ≤ origNPVAt inst T x

lemma isOrigRenewOptimalAt_def (i : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) :
    IsOrigRenewOptimalAt i T x = (IsOrigRenewFeasibleAt i T x ∧
      ∀ y, IsOrigRenewFeasibleAt i T y → origNPVAt i T y ≤ origNPVAt i T x) := rfl

@[simp, grind =] theorem isOrigRenewOptimalAt_iff (i : ProjectInstance J K) (T : ℕ)
    (x : J → ℕ → ℝ) : IsOrigRenewOptimalAt i T x ↔ IsOrigRenewFeasibleAt i T x ∧
      ∀ y, IsOrigRenewFeasibleAt i T y → origNPVAt i T y ≤ origNPVAt i T x := .rfl

/-- Optimal objective value of the renewable non-cumulative MIP over horizon `T`. -/
noncomputable def origRenewOptValueAt (inst : ProjectInstance J K) (T : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ x : J → ℕ → ℝ, IsOrigRenewFeasibleAt inst T x ∧ origNPVAt inst T x = v }

lemma origRenewOptValueAt_def (i : ProjectInstance J K) (T : ℕ) : origRenewOptValueAt i T =
    sSup { v : ℝ | ∃ x : J → ℕ → ℝ, IsOrigRenewFeasibleAt i T x ∧ origNPVAt i T x = v } := rfl

@[simp] theorem origRenewOptValueAt_zero (i : ProjectInstance J K) :
    origRenewOptValueAt i 0 = 0 := by
  have hset : { v : ℝ | ∃ x, IsOrigRenewFeasibleAt i 0 x ∧ origNPVAt i 0 x = v } = {0} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; refine ⟨fun ⟨_, _, hv⟩ ↦
      hv ▸ by simp [origNPVAt_def], fun hv ↦ hv ▸ ⟨fun _ _ ↦ 0,
        ⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp,
          fun _ _ _ _ _ ↦ by simp, fun _ ht ↦ absurd ht (by simp)⟩, origNPVAt_zero i 0⟩⟩
  rw [origRenewOptValueAt_def, hset, csSup_singleton]

/-- Renewable non-cumulative optimality at the instance horizon `inst.horizon`. -/
abbrev IsOrigRenewOptimal (i : ProjectInstance J K) (x : J → ℕ → ℝ) : Prop :=
  IsOrigRenewOptimalAt i i.horizon x

/-- Optimal objective value of the renewable non-cumulative MIP at `inst.horizon`. -/
noncomputable abbrev origRenewOptValue (i : ProjectInstance J K) : ℝ :=
  origRenewOptValueAt i i.horizon

/-- Achievable `origNPVAt` values over renewable-feasible solutions are bounded above. -/
theorem origRenewNPVAt_bddAbove (i : ProjectInstance J K) (T : ℕ) :
    BddAbove { v : ℝ | ∃ x, IsOrigRenewFeasibleAt i T x ∧ origNPVAt i T x = v } :=
  BddAbove.mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.isOrigFeasibleAt, rfl⟩)
    (origNPVAt_bddAbove i T)

/-- Every renewable-feasible solution has objective value at most `origRenewOptValueAt`. -/
theorem origNPVAt_le_origRenewOptValueAt {x : J → ℕ → ℝ} (hx : IsOrigRenewFeasibleAt i T x) :
    origNPVAt i T x ≤ origRenewOptValueAt i T := le_csSup (origRenewNPVAt_bddAbove i T) ⟨x, hx, rfl⟩

/-- Any renewable-optimal solution attains `origRenewOptValueAt`. -/
theorem IsOrigRenewOptimalAt.origNPVAt_eq_origRenewOptValueAt {x : J → ℕ → ℝ}
    (hx : IsOrigRenewOptimalAt i T x) : origNPVAt i T x = origRenewOptValueAt i T :=
  le_antisymm (origNPVAt_le_origRenewOptValueAt hx.1)
    (csSup_le ⟨origNPVAt i T x, x, hx.1, rfl⟩ fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hx.2 y hy)

/-- A renewable-feasible solution is optimal iff its objective equals `origRenewOptValueAt`. -/
theorem isOrigRenewOptimalAt_iff_eq_origRenewOptValueAt {x : J → ℕ → ℝ}
    (hx : IsOrigRenewFeasibleAt i T x) :
    IsOrigRenewOptimalAt i T x ↔ origNPVAt i T x = origRenewOptValueAt i T :=
  ⟨IsOrigRenewOptimalAt.origNPVAt_eq_origRenewOptValueAt,
    fun heq ↦ ⟨hx, fun _ hy ↦ (origNPVAt_le_origRenewOptValueAt hy).trans heq.symm.le⟩⟩

/-- Whenever the renewable MIP has at least one feasible solution, an optimal solution exists. -/
theorem exists_isOrigRenewOptimalAt_of_nonempty (hne : ∃ x, IsOrigRenewFeasibleAt i T x) :
    ∃ x, IsOrigRenewOptimalAt i T x :=
  exists_max_of_binary_support T (fun _ hx ↦ hx.binary)
    (fun _ hx j _ hgt ↦ hx.eq_zero_of_notMem j (by rw [Finset.mem_Icc]; omega)) (origNPVAt i T) hne

/-- Whenever fresh availabilities are nonnegative, the renewable MIP attains its optimal value. -/
theorem exists_isOrigRenewOptimalAt (i : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t, ∀ k : K, 0 ≤ i.avail t k) : ∃ x, IsOrigRenewOptimalAt i T x :=
  exists_isOrigRenewOptimalAt_of_nonempty ⟨fun _ _ ↦ 0, zero_isOrigRenewFeasibleAt i T hR⟩

/-- Whenever fresh availabilities are nonnegative, `0 ≤ origRenewOptValueAt inst T`. -/
theorem origRenewOptValueAt_nonneg (i : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t, ∀ k : K, 0 ≤ i.avail t k) : 0 ≤ origRenewOptValueAt i T :=
  (origNPVAt_zero i T).symm.trans_le
    (origNPVAt_le_origRenewOptValueAt (zero_isOrigRenewFeasibleAt i T hR))

/-- Under nonnegative availabilities, `origRenewOptValueAt inst T ≤ origOptValueAt inst T`. -/
theorem origRenewOptValueAt_le_origOptValueAt (i : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t, ∀ k : K, 0 ≤ i.avail t k) : origRenewOptValueAt i T ≤ origOptValueAt i T := by
  obtain ⟨x, hx⟩ := exists_isOrigRenewOptimalAt i T hR
  exact hx.origNPVAt_eq_origRenewOptValueAt ▸ origNPVAt_le_origOptValueAt hx.1.isOrigFeasibleAt

end OrigRenewEquivOpt
end OrigRenew

/-! ### 2. Repaired Non-Cumulative Relaxation and Proposition 1 (Section 4, lines 375–379) -/

section AggRenewCoeff

/-- Discrete active-period lower bound in `intervalFirstPeriod ε t .. ⌊τ_t⌋` for `t ≤ u`. -/
noncomputable def aggRenewCoeff (ε : ℝ) (p t u : ℕ) : ℝ :=
  if intervalFirstPeriod ε u ≤ Nat.floor (tau ε u) then ((if u = t then min p 1 else
    min (Nat.floor (tau ε t) + 1 - intervalFirstPeriod ε t)
      (Nat.floor (tau ε t) + p - Nat.floor (tau ε u)) : ℕ) : ℝ) else 0

lemma aggRenewCoeff_def (ε : ℝ) (p t u : ℕ) : aggRenewCoeff ε p t u =
    if intervalFirstPeriod ε u ≤ Nat.floor (tau ε u) then ((if u = t then min p 1 else
      min (Nat.floor (tau ε t) + 1 - intervalFirstPeriod ε t)
        (Nat.floor (tau ε t) + p - Nat.floor (tau ε u)) : ℕ) : ℝ) else 0 := rfl

@[simp] theorem aggRenewCoeff_self (ε : ℝ) (p t : ℕ) : aggRenewCoeff ε p t t =
    if intervalFirstPeriod ε t ≤ Nat.floor (tau ε t) then ((min p 1 : ℕ) : ℝ) else 0 := by
  rw [aggRenewCoeff_def]; simp

/-- `aggRenewCoeff` is always nonnegative. -/
theorem aggRenewCoeff_nonneg (ε : ℝ) (p t u : ℕ) : 0 ≤ aggRenewCoeff ε p t u := by
  rw [aggRenewCoeff_def]; split_ifs <;> positivity

/-- `aggRenewCoeff` vanishes whenever the finishing interval `I_u` contains no integer periods. -/
theorem aggRenewCoeff_eq_zero_of_lt_firstPeriod {ε : ℝ} (p t : ℕ) {u : ℕ}
    (hu : Nat.floor (tau ε u) < intervalFirstPeriod ε u) : aggRenewCoeff ε p t u = 0 := by
  rw [aggRenewCoeff_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hu)

/-- For `0 < ε` and `0 < p`, `aggRenewCoeff ε p t u = 0` when `u ≥ intervalIdx ε (tau ε t + p)`.
-/
theorem aggRenewCoeff_eq_zero_of_intervalIdx_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    (t : ℕ) {u : ℕ} (hu : intervalIdx ε (tau ε t + (p : ℝ)) ≤ u) :
    aggRenewCoeff ε p t u = 0 := by
  have ht : t < intervalIdx ε (tau ε t + (p : ℝ)) :=
    (lt_intervalIdx_iff_tau_lt hε).mpr (by linarith [(Nat.cast_pos.mpr hp : (0 : ℝ) < (p : ℝ))])
  have hfl : Nat.floor (tau ε t) + p ≤ Nat.floor (tau ε u) := by
    rw [← Nat.floor_add_natCast (tau_pos hε t).le p]
    exact Nat.floor_mono ((intervalIdx_le_iff_le_tau hε).mp hu)
  rw [aggRenewCoeff_def]; by_cases h1 : intervalFirstPeriod ε u ≤ Nat.floor (tau ε u)
  · simp [h1, (ht.trans_le hu).ne', show Nat.floor (tau ε t) + p - Nat.floor (tau ε u) = 0 by omega]
  · simp [h1]

/-- For `1 ≤ w`, `p ≤ w`, and `I(w) = u ≥ t`, `aggRenewCoeff` is at most active periods in `I_t`.
-/
theorem aggRenewCoeff_le_card_Icc_inter {ε : ℝ} (hε : 0 < ε) {p t u w : ℕ}
    (ht : t ≤ u) (hw1 : 1 ≤ w) (hpw : p ≤ w) (hu : intervalIdx ε (w : ℝ) = u) :
    aggRenewCoeff ε p t u ≤ ((Finset.Icc (w + 1 - p) w ∩
      Finset.Icc (intervalFirstPeriod ε t) (Nat.floor (tau ε t))).card : ℝ) := by
  have haw : intervalFirstPeriod ε u ≤ w := intervalFirstPeriod_le_of_intervalIdx_eq hε hw1 hu
  have hwb : w ≤ Nat.floor (tau ε u) := Nat.le_floor (hu ▸ le_tau_intervalIdx hε (w : ℝ))
  rw [aggRenewCoeff_def]; split_ifs with h1 h2
  · subst h2; norm_cast; rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [min_eq_right hp]; exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Finset.mem_Icc.mpr ⟨haw, hwb⟩⟩⟩
  · norm_cast; have hlt : t < u := lt_of_le_of_ne ht (Ne.symm h2)
    have hbt_lt_w : Nat.floor (tau ε t) < w := (by
      rcases u with _ | u' <;> [omega; rw [intervalFirstPeriod_succ]]
      exact Nat.lt_succ_of_le (Nat.floor_mono ((tau_le_tau_iff hε).mpr (by omega))) :
        Nat.floor (tau ε t) < intervalFirstPeriod ε u).trans_le haw
    have hinter : Finset.Icc (w + 1 - p) w ∩
        Finset.Icc (intervalFirstPeriod ε t) (Nat.floor (tau ε t)) =
        Finset.Icc (max (w + 1 - p) (intervalFirstPeriod ε t)) (Nat.floor (tau ε t)) := by
      ext s; simp only [Finset.mem_inter, Finset.mem_Icc, max_le_iff]; omega
    rw [hinter, Nat.card_Icc]; omega
  · exact absurd (haw.trans hwb) h1

private lemma sum_Icc_aggMap_sub {J : Type*} {T : ℕ} {ε : ℝ} (hε : 0 < ε) (lo hi : ℕ)
    (g : ℕ → ℝ) (x : J → ℕ → ℝ) (j : J) : ∑ u ∈ Finset.Icc lo hi, g u * aggMap T ε x j u =
      ∑ u ∈ Finset.Icc 0 (aggHorizon ε T),
        (if u ∈ Finset.Icc lo hi then g u else 0) * aggMap T ε x j u := by
  let M := max hi (aggHorizon ε T)
  have hsub1 : Finset.Icc lo hi ⊆ Finset.Icc 0 M := fun u hu ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hu).2.trans (le_max_left _ _)⟩
  have hL := (Finset.sum_congr (s₁ := Finset.Icc lo hi) rfl fun u hu ↦
    (by simp [hu] : g u * aggMap T ε x j u =
      (if u ∈ Finset.Icc lo hi then g u else 0) * aggMap T ε x j u)).trans
    (Finset.sum_subset hsub1 fun _ _ hn ↦ by simp [hn])
  refine hL.trans (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _))
    fun u _ hnot ↦ ?_).symm
  have hgt : intervalIdx ε (T : ℝ) < u := by rw [Finset.mem_Icc, aggHorizon_def] at hnot; omega
  rw [aggMap_def, Finset.sum_eq_zero fun w hw ↦ by
    obtain ⟨hwI, hidx⟩ := Finset.mem_filter.mp hw
    have := intervalIdx_mono hε (Nat.cast_le.mpr (Finset.mem_Icc.mp hwI).2); omega, mul_zero]

end AggRenewCoeff

section AggRenew
variable {J K : Type*} [Fintype J]

/-- Repaired aggregated non-cumulative feasibility predicate on `0 .. T_I`. -/
def IsAggRenewFeasible (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic) (ε : ℝ)
    (X : J → ℕ → ℝ) : Prop :=
  (∀ j t, Optimization.IsBinary (X j t)) ∧ (∀ j t, aggHorizon ε inst.horizon < t → X j t = 0) ∧
  (∀ j t, t < intervalIdx ε (inst.procTime j : ℝ) → X j t = 0) ∧
  (∀ j, ∑ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), X j t ≤ 1) ∧
  (∀ j k, TransGen inst.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
    ∑ u ∈ Finset.Icc 0 t, X j u ≤
      aggPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime j k) (X k)) ∧
  (∀ j t, Nat.floor (tau ε t) < intervalFirstPeriod ε t → X j t = 0) ∧
  (∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), ∀ k, ∑ j : J,
    ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + inst.procTime j) - 1),
      inst.demand j k * aggRenewCoeff ε (inst.procTime j) t u * X j u ≤
        ∑ s ∈ Finset.Icc (intervalFirstPeriod ε t) (Nat.floor (tau ε t)), inst.avail s k)

lemma isAggRenewFeasible_def (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ)
    (X : J → ℕ → ℝ) : IsAggRenewFeasible i h ε X = ((∀ j t, Optimization.IsBinary (X j t)) ∧
      (∀ j t, aggHorizon ε i.horizon < t → X j t = 0) ∧
      (∀ j t, t < intervalIdx ε (i.procTime j : ℝ) → X j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), X j t ≤ 1) ∧
      (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon),
        ∑ u ∈ Finset.Icc 0 t, X j u ≤
          aggPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (X k)) ∧
      (∀ j t, Nat.floor (tau ε t) < intervalFirstPeriod ε t → X j t = 0) ∧
      (∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), ∀ k, ∑ j : J,
        ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + i.procTime j) - 1),
          i.demand j k * aggRenewCoeff ε (i.procTime j) t u * X j u ≤
            ∑ s ∈ Finset.Icc (intervalFirstPeriod ε t) (Nat.floor (tau ε t)), i.avail s k)) := rfl

@[simp, grind =] theorem isAggRenewFeasible_iff (i : ProjectInstance J K) (h : i.prec.IsAcyclic)
    (ε : ℝ) (X : J → ℕ → ℝ) : IsAggRenewFeasible i h ε X ↔
      (∀ j t, Optimization.IsBinary (X j t)) ∧ (∀ j t, aggHorizon ε i.horizon < t → X j t = 0) ∧
      (∀ j t, t < intervalIdx ε (i.procTime j : ℝ) → X j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), X j t ≤ 1) ∧
      (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon),
        ∑ u ∈ Finset.Icc 0 t, X j u ≤
          aggPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (X k)) ∧
      (∀ j t, Nat.floor (tau ε t) < intervalFirstPeriod ε t → X j t = 0) ∧
      (∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), ∀ k, ∑ j : J,
        ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + i.procTime j) - 1),
          i.demand j k * aggRenewCoeff ε (i.procTime j) t u * X j u ≤
            ∑ s ∈ Finset.Icc (intervalFirstPeriod ε t) (Nat.floor (tau ε t)), i.avail s k) := .rfl

section AggRenewProj
variable {i : ProjectInstance J K} {h : i.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ}

theorem IsAggRenewFeasible.binary (hX : IsAggRenewFeasible i h ε X) (j : J) (t : ℕ) :
    Optimization.IsBinary (X j t) := hX.1 j t

theorem IsAggRenewFeasible.nonneg (hX : IsAggRenewFeasible i h ε X) (j : J) (t : ℕ) :
    0 ≤ X j t := (hX.binary j t).nonneg

theorem IsAggRenewFeasible.le_one (hX : IsAggRenewFeasible i h ε X) (j : J) (t : ℕ) :
    X j t ≤ 1 := (hX.binary j t).le_one

theorem IsAggRenewFeasible.eq_zero_of_gt_aggHorizon (hX : IsAggRenewFeasible i h ε X) (j : J)
    {t : ℕ} (ht : aggHorizon ε i.horizon < t) : X j t = 0 := hX.2.1 j t ht

theorem IsAggRenewFeasible.eq_zero_of_lt_intervalIdx (hX : IsAggRenewFeasible i h ε X) (j : J)
    {t : ℕ} (ht : t < intervalIdx ε (i.procTime j : ℝ)) : X j t = 0 := hX.2.2.1 j t ht

theorem IsAggRenewFeasible.sum_le_one (hX : IsAggRenewFeasible i h ε X) (j : J) :
    ∑ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), X j t ≤ 1 := hX.2.2.2.1 j

theorem IsAggRenewFeasible.prec_le (hX : IsAggRenewFeasible i h ε X) {j k : J}
    (hjk : TransGen i.prec.Adj j k) {t : ℕ} (ht : t ∈ Finset.Icc 0 (aggHorizon ε i.horizon)) :
    ∑ u ∈ Finset.Icc 0 t, X j u ≤
      aggPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (X k) :=
  hX.2.2.2.2.1 j k hjk t ht

theorem IsAggRenewFeasible.eq_zero_of_empty_interval (hX : IsAggRenewFeasible i h ε X) (j : J)
    {t : ℕ} (ht : Nat.floor (tau ε t) < intervalFirstPeriod ε t) : X j t = 0 :=
  hX.2.2.2.2.2.1 j t ht

theorem IsAggRenewFeasible.resources_le (hX : IsAggRenewFeasible i h ε X) {t : ℕ}
    (ht : t ∈ Finset.Icc 0 (aggHorizon ε i.horizon)) (k : K) :
    ∑ j : J, ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + i.procTime j) - 1),
      i.demand j k * aggRenewCoeff ε (i.procTime j) t u * X j u ≤
        ∑ s ∈ Finset.Icc (intervalFirstPeriod ε t) (Nat.floor (tau ε t)), i.avail s k :=
  hX.2.2.2.2.2.2 t ht k

end AggRenewProj

/-- `X = 0` is feasible for the repaired non-cumulative aggregated MIP under `HasNonnegAvail`. -/
theorem zero_isAggRenewFeasible (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ)
    (hR : HasNonnegAvail i) : IsAggRenewFeasible i h ε (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp,
    fun _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ rfl,
    fun _ _ k ↦ by simpa using Finset.sum_nonneg fun s _ ↦ hR.avail_nonneg s k⟩

/-- Optimality of an interval-indexed vector `X` for the repaired non-cumulative aggregated MIP.
-/
def IsAggRenewOptimal (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ)
    (X : J → ℕ → ℝ) : Prop :=
  IsAggRenewFeasible i h ε X ∧ ∀ Y, IsAggRenewFeasible i h ε Y → aggNPV i ε Y ≤ aggNPV i ε X

lemma isAggRenewOptimal_def (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ)
    (X : J → ℕ → ℝ) : IsAggRenewOptimal i h ε X = (IsAggRenewFeasible i h ε X ∧
      ∀ Y, IsAggRenewFeasible i h ε Y → aggNPV i ε Y ≤ aggNPV i ε X) := rfl

@[simp, grind =] theorem isAggRenewOptimal_iff (i : ProjectInstance J K) (h : i.prec.IsAcyclic)
    (ε : ℝ) (X : J → ℕ → ℝ) : IsAggRenewOptimal i h ε X ↔ IsAggRenewFeasible i h ε X ∧
      ∀ Y, IsAggRenewFeasible i h ε Y → aggNPV i ε Y ≤ aggNPV i ε X := .rfl

/-- Optimal objective value of the repaired non-cumulative aggregated MIP. -/
noncomputable def aggRenewOptValue (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ X : J → ℕ → ℝ, IsAggRenewFeasible i h ε X ∧ aggNPV i ε X = v }

lemma aggRenewOptValue_def (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ) :
    aggRenewOptValue i h ε =
      sSup { v : ℝ | ∃ X : J → ℕ → ℝ, IsAggRenewFeasible i h ε X ∧ aggNPV i ε X = v } := rfl

/-- Achievable `aggNPV` values over `IsAggRenewFeasible` solutions are bounded above. -/
theorem aggRenewNPV_bddAbove (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ) :
    BddAbove { v : ℝ | ∃ X, IsAggRenewFeasible i h ε X ∧ aggNPV i ε X = v } := by
  let _ : Finite { X : J → ℕ → ℝ // IsAggRenewFeasible i h ε X } :=
    finite_of_binary_support (aggHorizon ε i.horizon) (fun _ hX ↦ hX.binary)
      fun _ hX j _ hgt ↦ hX.eq_zero_of_gt_aggHorizon j hgt
  exact BddAbove.mono (by rintro _ ⟨X, hX, rfl⟩; exact ⟨⟨X, hX⟩, rfl⟩)
    (Set.finite_range fun X : { X : J → ℕ → ℝ // IsAggRenewFeasible i h ε X } ↦
      aggNPV i ε X.1).bddAbove

section AggRenewOptAPI
variable {i : ProjectInstance J K} {h : i.prec.IsAcyclic} {ε : ℝ}

/-- Every `IsAggRenewFeasible` solution has objective value at most `aggRenewOptValue`. -/
theorem aggNPV_le_aggRenewOptValue {X : J → ℕ → ℝ} (hX : IsAggRenewFeasible i h ε X) :
    aggNPV i ε X ≤ aggRenewOptValue i h ε := le_csSup (aggRenewNPV_bddAbove i h ε) ⟨X, hX, rfl⟩

/-- Any `IsAggRenewOptimal` solution attains `aggRenewOptValue`. -/
theorem IsAggRenewOptimal.aggNPV_eq_aggRenewOptValue {X : J → ℕ → ℝ}
    (hX : IsAggRenewOptimal i h ε X) : aggNPV i ε X = aggRenewOptValue i h ε :=
  le_antisymm (aggNPV_le_aggRenewOptValue hX.1)
    (csSup_le ⟨aggNPV i ε X, X, hX.1, rfl⟩ fun _ ⟨Y, hY, heq⟩ ↦ heq ▸ hX.2 Y hY)

/-- Whenever `IsAggRenewFeasible` is nonempty, an optimal solution exists. -/
theorem exists_isAggRenewOptimal_of_nonempty (hne : ∃ X, IsAggRenewFeasible i h ε X) :
    ∃ X, IsAggRenewOptimal i h ε X :=
  exists_max_of_binary_support (aggHorizon ε i.horizon) (fun _ hX ↦ hX.binary)
    (fun _ hX j _ hgt ↦ hX.eq_zero_of_gt_aggHorizon j hgt) (aggNPV i ε) hne

/-- Under `HasNonnegAvail`, the repaired non-cumulative aggregated MIP attains its optimum. -/
theorem exists_isAggRenewOptimal (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ)
    (hR : HasNonnegAvail i) : ∃ X : J → ℕ → ℝ, IsAggRenewOptimal i h ε X :=
  exists_isAggRenewOptimal_of_nonempty ⟨fun _ _ ↦ 0, zero_isAggRenewFeasible i h ε hR⟩

/-- Under `HasNonnegAvail`, `0 ≤ aggRenewOptValue`. -/
theorem aggRenewOptValue_nonneg (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ)
    (hR : HasNonnegAvail i) : 0 ≤ aggRenewOptValue i h ε :=
  (aggNPV_zero i ε).symm.trans_le (aggNPV_le_aggRenewOptValue (zero_isAggRenewFeasible i h ε hR))

end AggRenewOptAPI

private lemma sum_Icc_ite_active_eq {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ}
    (hx : IsOrigRenewFeasibleAt i T x) (j : J) (k : K) {s : ℕ} (hs : s ∈ Finset.Icc 1 T) :
    ∑ w ∈ Finset.Icc 1 T,
      (if s ∈ Finset.Icc (w + 1 - i.procTime j) w then i.demand j k else 0) * x j w =
      ∑ w ∈ Finset.Icc s (s + i.procTime j - 1), i.demand j k * x j w := by
  have hs1 := (Finset.mem_Icc.mp hs).1
  refine (Finset.sum_subset Finset.inter_subset_left fun w hw hnot ↦ ?_).symm.trans
    ((Finset.sum_congr rfl fun w hw ↦ ?_).trans
      (Finset.sum_subset Finset.inter_subset_right fun w hw hnot ↦ by
        rw [hx.eq_zero_of_notMem j fun hwT ↦ hnot (Finset.mem_inter.mpr ⟨hwT, hw⟩), mul_zero]))
  · by_cases hlt : w < i.procTime j
    · rw [hx.eq_zero_of_lt_procTime j hlt, mul_zero]
    · split_ifs with hs_mem <;> [exact False.elim (hnot (Finset.mem_inter.mpr
        ⟨hw, (mem_Icc_active_iff hs1 (not_lt.mp hlt)).mp hs_mem⟩)); exact zero_mul _]
  · by_cases hlt : w < i.procTime j
    · rw [hx.eq_zero_of_lt_procTime j hlt, mul_zero, mul_zero]
    · split_ifs with hs_mem <;> [rfl; exact absurd
        ((mem_Icc_active_iff hs1 (not_lt.mp hlt)).mpr (Finset.mem_inter.mp hw).2) hs_mem]

/-- **Repaired Proposition 1, Part 1**: under `HasNonnegDemand`,
`HasNonnegAvail`, and `0 < ε`, `IsOrigRenewFeasible` maps via `aggMap` to `IsAggRenewFeasible`. -/
theorem aggMap_isAggRenewFeasible {inst : ProjectInstance J K} (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {ε : ℝ} (hε : 0 < ε) (hacyc : inst.prec.IsAcyclic) {x : J → ℕ → ℝ}
    (hx : IsOrigRenewFeasible inst x) :
    IsAggRenewFeasible inst hacyc ε (aggMap inst.horizon ε x) := by
  let T := inst.horizon; have hagg := aggMap_isAggFeasible hq hR hε hacyc hx.isOrigFeasibleAt
  refine ⟨hagg.binary, fun j _ hs ↦ hagg.eq_zero_of_gt_aggHorizon j hs,
    fun j _ hs ↦ hagg.eq_zero_of_lt_intervalIdx j hs, hagg.sum_le_one,
    fun _ _ hjk _ ht ↦ hagg.prec_le hjk ht, fun _ t hempty ↦ ?_, fun t _ k ↦ ?_⟩
  · rw [aggMap_def]; refine Finset.sum_eq_zero fun w hw ↦ ?_
    obtain ⟨hwI, hidx⟩ := Finset.mem_filter.mp hw
    have haw := intervalFirstPeriod_le_of_intervalIdx_eq hε (Finset.mem_Icc.mp hwI).1 hidx
    have hwb : w ≤ Nat.floor (tau ε t) := Nat.le_floor (hidx ▸ le_tau_intervalIdx hε (w : ℝ))
    omega
  · let a_t := intervalFirstPeriod ε t; let b_t := Nat.floor (tau ε t)
    have hj_le : ∀ j : J,
        ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + (inst.procTime j : ℝ)) - 1),
          inst.demand j k * aggRenewCoeff ε (inst.procTime j) t u * aggMap T ε x j u ≤
        ∑ w ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc a_t b_t,
          (if s ∈ Finset.Icc (w + 1 - inst.procTime j) w then inst.demand j k else 0) * x j w := by
      intro j; let bnd := intervalIdx ε (tau ε t + (inst.procTime j : ℝ)) - 1
      rw [sum_Icc_aggMap_sub hε t bnd _ x j, sum_Icc_mul_aggMap hε _ x j]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rw [← Finset.sum_mul, sum_ite_mem_eq_mul_card_inter
        (Finset.Icc (w + 1 - inst.procTime j) w) (Finset.Icc a_t b_t) (inst.demand j k)]
      by_cases hlt : w < inst.procTime j
      · rw [hx.eq_zero_of_lt_procTime j hlt, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (hx.nonneg j w); split_ifs with hu
        · exact mul_le_mul_of_nonneg_left (aggRenewCoeff_le_card_Icc_inter hε
            (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hw).1 (not_lt.mp hlt) rfl)
            (hq.demand_nonneg j k)
        · exact mul_nonneg (hq.demand_nonneg j k) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum fun j _ ↦ hj_le j).trans ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (one_le_intervalFirstPeriod ε t).trans (Finset.mem_Icc.mp hs).1
    rcases le_or_gt s T with hsT | hsgt
    · have hs_mem : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hs1, hsT⟩
      exact (le_of_eq (Finset.sum_congr rfl fun j _ ↦
        sum_Icc_ite_active_eq hx j k hs_mem)).trans (hx.resources_le hs_mem k)
    · rw [Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun w hw ↦ by
        split_ifs with hs_act <;> [
          (rw [Finset.mem_Icc] at hs_act; have := (Finset.mem_Icc.mp hw).2; omega);
          exact zero_mul _]]
      exact hR.avail_nonneg s k

/-- **Repaired Proposition 1, Part 2**: `origNPV ≤ aggNPV (aggMap x)`. -/
theorem origNPV_le_aggNPV_of_renew {i : ProjectInstance J K} (hr : 0 ≤ i.discountRate) {ε : ℝ}
    (hε : 0 < ε) {x : J → ℕ → ℝ} (hx : IsOrigRenewFeasible i x) :
    origNPV i x ≤ aggNPV i ε (aggMap i.horizon ε x) := origNPV_le_aggNPV hr hε hx.isOrigFeasibleAt

/-- **Non-Cumulative Relaxation Bound**: `origRenewOptValue ≤ aggRenewOptValue`. -/
theorem origRenewOptValue_le_aggRenewOptValue {i : ProjectInstance J K} (hq : HasNonnegDemand i)
    (hR : HasNonnegAvail i) (hr : 0 ≤ i.discountRate) {ε : ℝ} (hε : 0 < ε)
    (hacyc : i.prec.IsAcyclic) : origRenewOptValue i ≤ aggRenewOptValue i hacyc ε := by
  obtain ⟨x, hx_opt⟩ := exists_isOrigRenewOptimalAt i i.horizon hR
  change origRenewOptValueAt i i.horizon ≤ aggRenewOptValue i hacyc ε
  exact hx_opt.origNPVAt_eq_origRenewOptValueAt ▸ (origNPV_le_aggNPV_of_renew hr hε hx_opt.1).trans
    (aggNPV_le_aggRenewOptValue (aggMap_isAggRenewFeasible hq hR hε hacyc hx_opt.1))

end AggRenew

end Papers.arxiv_2209_02029
