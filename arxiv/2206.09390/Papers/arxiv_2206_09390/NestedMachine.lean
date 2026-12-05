module

public import Papers.arxiv_2206_09390.NestedSystem

/-!
# Full Nested Estimation Machine, Nested System Instance, and Unichain Ergodicity

Constructs the concrete $K$-block nested estimation procedure (`nestedProcedure` on `NestedState`),
proves the repaired total state-count bound (`card_nestedState_le`, `eq:Ssum`), packages it into
`NestedMarkovSystem` (`nestedSystem`), and verifies unichain ergodicity for every
$\theta \in (0, 1)$ (`isUnichain_nestedProcedure`).

## Main declarations

* `Papers.arxiv_2206_09390.NestedState`, `nestedEntry`, `nestedUpdate`, `nestedEst`: state space,
  block entry states, deterministic transitions, and blockwise estimates of the $K$-block machine.
* `Papers.arxiv_2206_09390.card_nestedState_le`: repaired state budget bound (`eq:Ssum`).
* `Papers.arxiv_2206_09390.nestedProcedure`, `nestedSystem`: canonical `EstimationProcedure` and
  `NestedMarkovSystem` instance.
* `Papers.arxiv_2206_09390.isUnichain_nestedProcedure`: finite-time reachability to block $0$
  establishing unichain ergodicity for every $\theta \in (0, 1)$.

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 2 (`eq:Ssum`, lines 178–260 & 345–360): `NestedState`, `nestedEntry`, `nestedUpdate`,
  `nestedEst`, `card_nestedState_le`, `nestedProcedure`, `nestedSystem`.
* Section 1 & Section 2 (unichain ergodicity, fn. 1): `isUnichain_nestedProcedure`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390

/-! ### 1. Full Nested Estimation Machine and Unichain Ergodicity -/

/-- State space $\bigsqcup_{k \in \mathrm{Fin}\, K} \mathrm{Fin}(N_k - 2)$ of the $K$-block nested
estimation machine (`Section 2`). -/
abbrev NestedState (K : ℕ) (ε : ℝ) :=
  Σ k : Fin K, Fin (blockLen K ε k - 2)

/-- Designated entry state $s_k$ of block $k \in \mathrm{Fin}\, K$ in `NestedState K ε`. -/
@[expose] noncomputable def nestedEntry {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) : NestedState K ε :=
  ⟨k, runsEntryIdx (blockLen K ε k) (blockInit K ε k)
    (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
    (blockInit_le_sub_one hK hε₀ hε₁ k)⟩

lemma nestedEntry_def {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) :
    nestedEntry hK hε₀ hε₁ k =
      ⟨k, runsEntryIdx (blockLen K ε k) (blockInit K ε k)
        (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
        (blockInit_le_sub_one hK hε₀ hε₁ k)⟩ := rfl

/-- Deterministic state transition function of the $K$-block nested estimation machine. -/
@[expose] noncomputable def nestedUpdate {K : ℕ} (hK : 3 ≤ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (s : NestedState K ε) (bit : Bool) : NestedState K ε :=
  match runsTransition (blockLen K ε s.1) (blockInit K ε s.1) s.2 bit with
  | .inl y => ⟨s.1, y⟩
  | .inr .exitLeft =>
    if h0 : s.1.val = 0 then
      nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩
    else
      nestedEntry hK hε₀ hε₁ ⟨s.1.val - 1, by omega⟩
  | .inr .exitRight =>
    if hK1 : s.1.val + 1 = K then
      nestedEntry hK hε₀ hε₁ ⟨K - 2, by omega⟩
    else
      nestedEntry hK hε₀ hε₁ ⟨s.1.val + 1, by omega⟩

lemma nestedUpdate_def {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (s : NestedState K ε) (bit : Bool) :
    nestedUpdate hK hε₀ hε₁ s bit =
      match runsTransition (blockLen K ε s.1) (blockInit K ε s.1) s.2 bit with
      | .inl y => ⟨s.1, y⟩
      | .inr .exitLeft =>
        if _h0 : s.1.val = 0 then
          nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩
        else
          nestedEntry hK hε₀ hε₁ ⟨s.1.val - 1, by omega⟩
      | .inr .exitRight =>
        if hK1 : s.1.val + 1 = K then
          nestedEntry hK hε₀ hε₁ ⟨K - 2, by omega⟩
        else
          nestedEntry hK hε₀ hε₁ ⟨s.1.val + 1, by omega⟩ := rfl

/-- Constant-on-blocks bias estimator $\hat{\theta}(k, x) = \frac{k + 1}{K + 2}$. -/
@[expose] noncomputable def nestedEst (K : ℕ) (ε : ℝ) (s : NestedState K ε) : ℝ :=
  blockEst K s.1

lemma nestedEst_def (K : ℕ) (ε : ℝ) (s : NestedState K ε) :
    nestedEst K ε s = blockEst K s.1 := rfl

/-- Total state count bound $\lvert\mathrm{NestedState}\, K\, \varepsilon\rvert \le
6(K + 2)^2 \log_2(2e^2/\varepsilon)$ (`eq:Ssum`). -/
theorem card_nestedState_le {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (Fintype.card (NestedState K ε) : ℝ) ≤
      6 * ((K : ℝ) + 2) ^ 2 * Real.logb 2 (2 * Real.exp 2 / ε) := by
  have hcard : Fintype.card (NestedState K ε) =
      ∑ k : Fin K, (blockLen K ε k - 2) := by
    simp [NestedState, Fintype.card_sigma]
  have hle_sum : (∑ k : Fin K, (blockLen K ε k - 2)) ≤
      ∑ k ∈ Finset.Icc 1 K, blockStates K ε k := by
    simp only [blockLen_def]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ blockStates K ε (i + 1) - 2)]
    have hmap : Finset.Icc 1 K =
        (Finset.range K).map ⟨fun i ↦ i + 1, add_left_injective 1⟩ := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hmap, Finset.sum_map]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiK : i < K := Finset.mem_range.mp hi
    change blockStates K ε (i + 1) - 2 ≤ blockStates K ε (i + 1)
    omega
  have hcast : (Fintype.card (NestedState K ε) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, (blockStates K ε k : ℝ) := by
    exact_mod_cast hcard.symm ▸ hle_sum
  exact hcast.trans (sum_blockStates_le (by omega) hε₀ hε₁)

lemma card_nestedState_pos {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    0 < Fintype.card (NestedState K ε) := by
  have : Nonempty (NestedState K ε) := ⟨nestedEntry hK hε₀ hε₁ ⟨0, by omega⟩⟩
  exact Fintype.card_pos

/-- Canonical `EstimationProcedure` on `Fin (Fintype.card (NestedState K ε))` induced by the
$K$-block nested machine. -/
@[expose] noncomputable def nestedProcedure {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) : EstimationProcedure (Fintype.card (NestedState K ε)) where
  s_init := Fintype.equivFin (NestedState K ε) (nestedEntry hK hε₀ hε₁ ⟨0, by omega⟩)
  update s b := Fintype.equivFin (NestedState K ε)
    (nestedUpdate hK hε₀ hε₁ ((Fintype.equivFin (NestedState K ε)).symm s) b)
  est s := nestedEst K ε ((Fintype.equivFin (NestedState K ε)).symm s)
  est_mem s := blockEst_mem_unit K _

lemma nestedProcedure_s_init {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (nestedProcedure hK hε₀ hε₁).s_init =
      Fintype.equivFin (NestedState K ε) (nestedEntry hK hε₀ hε₁ ⟨0, by omega⟩) := rfl

lemma nestedProcedure_update {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (s : Fin (Fintype.card (NestedState K ε))) (b : Bool) :
    (nestedProcedure hK hε₀ hε₁).update s b = Fintype.equivFin (NestedState K ε)
      (nestedUpdate hK hε₀ hε₁ ((Fintype.equivFin (NestedState K ε)).symm s) b) := rfl

lemma nestedProcedure_est {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (s : Fin (Fintype.card (NestedState K ε))) :
    (nestedProcedure hK hε₀ hε₁).est s =
      nestedEst K ε ((Fintype.equivFin (NestedState K ε)).symm s) := rfl

/-- Block exit probabilities $p_k(\theta)$ and $q_k(\theta)$ for the $K$ mini-chains under
$\mathrm{Bern}(\theta)$. -/
@[expose] noncomputable def blockRightProb (K : ℕ) (ε : ℝ) (θ : ℝ) (k : Fin K) : ℝ :=
  runsExitRightProb (blockLen K ε k) (blockInit K ε k) θ

lemma blockRightProb_def (K : ℕ) (ε : ℝ) (θ : ℝ) (k : Fin K) :
    blockRightProb K ε θ k = runsExitRightProb (blockLen K ε k) (blockInit K ε k) θ := rfl

/-- Left exit probability $q_k(\theta)$ of block $k \in \mathrm{Fin}\, K$ under
$\mathrm{Bern}(\theta)$. -/
@[expose] noncomputable def blockLeftProb (K : ℕ) (ε : ℝ) (θ : ℝ) (k : Fin K) : ℝ :=
  runsExitLeftProb (blockLen K ε k) (blockInit K ε k) θ

lemma blockLeftProb_def (K : ℕ) (ε : ℝ) (θ : ℝ) (k : Fin K) :
    blockLeftProb K ε θ k = runsExitLeftProb (blockLen K ε k) (blockInit K ε k) θ := rfl

@[simp] private theorem nestedEntry_inj {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) {j k : Fin K} :
    nestedEntry hK hε₀ hε₁ j = nestedEntry hK hε₀ hε₁ k ↔ j = k :=
  ⟨fun h ↦ congrArg Sigma.fst h, congrArg _⟩

private theorem mk_ne_nestedEntry_of_ne {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) {k j : Fin K} (hne : k ≠ j) (xv : Fin (blockLen K ε k - 2)) :
    (⟨k, xv⟩ : NestedState K ε) ≠ nestedEntry hK hε₀ hε₁ j :=
  fun h ↦ hne (congrArg Sigma.fst h)

private lemma add_ite_eq_zero {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℝ}
    (hP : ¬ P) (hQ : ¬ Q) :
    (if P then a else 0) + (if Q then b else 0) = 0 := by
  simp [hP, hQ]

private lemma sigma_snd_cast_eq {α : Type*} {β : α → Type*} {s : Sigma β} {a : α} {b : β a}
    (hs : s = ⟨a, b⟩) (ha : s.1 = a) : ha ▸ s.2 = b := by
  subst hs; rfl

private lemma nestedState_visitWeight_sum_eq {K : ℕ} (ε : ℝ) (θ : ℝ) (k : Fin K) :
    (∑ x ∈ (Finset.univ : Finset (Fin (Fintype.card (NestedState K ε)))).filter
        (fun x ↦ ((Fintype.equivFin (NestedState K ε)).symm x).1 = k),
      if h : ((Fintype.equivFin (NestedState K ε)).symm x).1 = k then
        runsVisitWeight (blockLen K ε k) (blockInit K ε k) θ
          (h ▸ ((Fintype.equivFin (NestedState K ε)).symm x).2) else 0) =
      runsExpectedExitTime (blockLen K ε k) (blockInit K ε k) θ := by
  let e := Fintype.equivFin (NestedState K ε)
  rw [runsExpectedExitTime_def]
  refine Finset.sum_bij (fun (x : Fin (Fintype.card (NestedState K ε))) hx ↦
      (Finset.mem_filter.mp hx).2 ▸ (e.symm x).2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    have hka : (e.symm a).1 = k := (Finset.mem_filter.mp ha).2
    have hkb : (e.symm b).1 = k := (Finset.mem_filter.mp hb).2
    have heq_symm : e.symm a = e.symm b := Sigma.ext (hka.trans hkb.symm) (by
      have h1 : HEq (hka ▸ (e.symm a).2) (e.symm a).2 := by cases hka; exact HEq.rfl
      have h2 : HEq (hkb ▸ (e.symm b).2) (e.symm b).2 := by cases hkb; exact HEq.rfl
      exact h1.symm.trans ((heq_of_eq hab).trans h2))
    exact e.symm.injective heq_symm
  · intro xv _
    refine ⟨e ⟨k, xv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, ?_⟩
    refine eq_of_heq ?_
    have hp : e.symm (e ⟨k, xv⟩) = ⟨k, xv⟩ := e.symm_apply_apply _
    have h1 : ∀ (k' : Fin K) (h : (e.symm (e ⟨k, xv⟩)).1 = k'),
        HEq (h ▸ (e.symm (e ⟨k, xv⟩)).2) (e.symm (e ⟨k, xv⟩)).2 := by
      intro k' h; cases h; exact HEq.rfl
    exact (h1 k _).trans (Sigma.mk.inj_iff.mp hp).2
  · intro x hx
    have hkx : ((Fintype.equivFin (NestedState K ε)).symm x).1 = k := (Finset.mem_filter.mp hx).2
    simp only [hkx, ↓reduceDIte]; rfl

/-- `NestedMarkovSystem` structure of the $K$-block nested machine on
`Fin (Fintype.card (NestedState K ε))` for $\theta \in (0, 1)$. -/
@[expose] noncomputable def nestedSystem {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    NestedMarkovSystem (Fin (Fintype.card (NestedState K ε))) K where
  P := transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ
  isStochastic := isStochasticMatrix_transitionMatrix _ ⟨hθ₀.le, hθ₁.le⟩
  blockOf s := ((Fintype.equivFin (NestedState K ε)).symm s).1
  entry k := Fintype.equivFin (NestedState K ε) (nestedEntry hK hε₀ hε₁ k)
  blockOf_entry k := by simp [nestedEntry]
  enter_through_entry x y hne hP := by
    let e := Fintype.equivFin (NestedState K ε)
    simp only [transitionMatrix_apply] at hP
    have hcases : (nestedProcedure hK hε₀ hε₁).update x false = y ∨
        (nestedProcedure hK hε₀ hε₁).update x true = y := by
      by_contra hneither
      push Not at hneither
      simp [hneither.1, hneither.2] at hP
    rcases hcases with hstep | hstep
    · dsimp [nestedProcedure, nestedUpdate] at hstep
      have hstep' := congrArg e.symm hstep
      simp only [e, Equiv.symm_apply_apply] at hstep'
      cases htr : runsTransition (blockLen K ε (e.symm x).1)
          (blockInit K ε (e.symm x).1) (e.symm x).2 false with
      | inl z =>
        rw [htr] at hstep'
        exact absurd (congrArg Sigma.fst hstep') hne
      | inr out =>
        rw [htr] at hstep'
        cases out with
        | exitLeft =>
          split_ifs at hstep' <;>
            (rw [← e.apply_symm_apply y, ← hstep']; simp only [e, Equiv.symm_apply_apply]; rfl)
        | exitRight =>
          split_ifs at hstep' <;>
            (rw [← e.apply_symm_apply y, ← hstep']; simp only [e, Equiv.symm_apply_apply]; rfl)
    · dsimp [nestedProcedure, nestedUpdate] at hstep
      have hstep' := congrArg e.symm hstep
      simp only [e, Equiv.symm_apply_apply] at hstep'
      cases htr : runsTransition (blockLen K ε (e.symm x).1)
          (blockInit K ε (e.symm x).1) (e.symm x).2 true with
      | inl z =>
        rw [htr] at hstep'
        exact absurd (congrArg Sigma.fst hstep') hne
      | inr out =>
        rw [htr] at hstep'
        cases out with
        | exitLeft =>
          split_ifs at hstep' <;>
            (rw [← e.apply_symm_apply y, ← hstep']; simp only [e, Equiv.symm_apply_apply]; rfl)
        | exitRight =>
          split_ifs at hstep' <;>
            (rw [← e.apply_symm_apply y, ← hstep']; simp only [e, Equiv.symm_apply_apply]; rfl)
  sampledP := sampledChainP K (blockRightProb K ε θ) (blockLeftProb K ε θ)
  sampledStochastic := isStochasticMatrix_sampledChainP hK
    (fun i ↦ (runsExitRightProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
      (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁).le)
    (fun i ↦ (runsExitLeftProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
      (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁).le)
    (fun i ↦ by
      rw [blockRightProb, blockLeftProb, add_comm]
      exact runsExitLeftProb_add_runsExitRightProb
        (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
        (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁)
  sampledDiagZero := sampledChainP_diag_zero K _ _
  sampledStat := sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ)
  sampledStatProb := isProbDist_sampledChainStat hK
    (fun i ↦ runsExitRightProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
      (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁)
    (fun i ↦ runsExitLeftProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
      (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁)
  sampledStatMeasure := isStationaryMeasure_sampledChainStat hK
    (fun i ↦ runsExitRightProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
      (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁)
    (fun i ↦ runsExitLeftProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
      (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁)
    (fun i ↦ by
      rw [blockRightProb, blockLeftProb, add_comm]
      exact runsExitLeftProb_add_runsExitRightProb
        (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
        (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁)
  visitWeight k s :=
    if h : ((Fintype.equivFin (NestedState K ε)).symm s).1 = k then
      runsVisitWeight (blockLen K ε k) (blockInit K ε k) θ
        (h ▸ ((Fintype.equivFin (NestedState K ε)).symm s).2)
    else 0
  visitWeight_nonneg k s := by
    split_ifs with h
    · exact (runsVisitWeight_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
        (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁ _).le
    · exact le_rfl
  visitWeight_eq_zero_of_ne k s h := by simp [h]
  visitWeight_renewal k y hy := by
    let e := Fintype.equivFin (NestedState K ε)
    rcases hys : e.symm y with ⟨ky, yv⟩
    rw [hys] at hy
    subst hy
    have hy_eq : y = e ⟨ky, yv⟩ := by rw [← hys, e.apply_symm_apply]
    simp only [e] at hys
    simp only [↓reduceDIte]
    rw [runsVisitWeight_renewal (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ ky))
      (blockInit_ge_two hK hε₀ hε₁ ky) (blockInit_le_sub_one hK hε₀ hε₁ ky) hθ₀ hθ₁ yv]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hy_ent : yv = runsEntryIdx (blockLen K ε ky) (blockInit K ε ky)
          (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ ky))
          (blockInit_le_sub_one hK hε₀ hε₁ ky)
      · have hfull : y = e (nestedEntry hK hε₀ hε₁ ky) := by
          rw [hy_eq, hy_ent]; rfl
        simp [e, hy_ent, hfull]
      · have hfull : y ≠ e (nestedEntry hK hε₀ hε₁ ky) := by
          intro h
          have h' := congrArg e.symm h
          simp only [e] at h'
          rw [hys] at h'
          simp only [Equiv.symm_apply_apply, nestedEntry] at h'
          exact hy_ent (eq_of_heq (Sigma.mk.inj h').2)
        simp [e, hy_ent, hfull]
    · have hsum_bij : (∑ x ∈ (Finset.univ : Finset (Fin (Fintype.card (NestedState K ε)))).filter
            (fun x ↦ (e.symm x).1 = ky),
          (if h : (e.symm x).1 = ky then
            runsVisitWeight (blockLen K ε ky) (blockInit K ε ky) θ (h ▸ (e.symm x).2) else 0) *
          transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ x y) =
          ∑ xv : Fin (blockLen K ε ky - 2),
            runsVisitWeight (blockLen K ε ky) (blockInit K ε ky) θ xv *
              runsInternalMatrix (blockLen K ε ky) (blockInit K ε ky) θ xv yv := by
        refine Finset.sum_bij (fun (x : Fin (Fintype.card (NestedState K ε))) hx ↦
            (Finset.mem_filter.mp hx).2 ▸ (e.symm x).2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have hka : (e.symm a).1 = ky := (Finset.mem_filter.mp ha).2
          have hkb : (e.symm b).1 = ky := (Finset.mem_filter.mp hb).2
          have heq_symm : e.symm a = e.symm b := Sigma.ext (hka.trans hkb.symm) (by
            have h1 : HEq (hka ▸ (e.symm a).2) (e.symm a).2 := by
              cases hka; exact HEq.rfl
            have h2 : HEq (hkb ▸ (e.symm b).2) (e.symm b).2 := by
              cases hkb; exact HEq.rfl
            exact h1.symm.trans ((heq_of_eq hab).trans h2))
          exact e.symm.injective heq_symm
        · intro xv _
          exact ⟨e ⟨ky, xv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩,
            sigma_snd_cast_eq (e.symm_apply_apply ⟨ky, xv⟩) _⟩
        · intro x hx
          have hkx : (e.symm x).1 = ky := (Finset.mem_filter.mp hx).2
          let xv : Fin (blockLen K ε ky - 2) := hkx ▸ (e.symm x).2
          have hx_eq : x = e ⟨ky, xv⟩ := by
            have hsig : e.symm x = ⟨ky, xv⟩ :=
              Sigma.ext hkx (by dsimp [xv]; cases hkx; exact HEq.rfl)
            rw [← hsig, e.apply_symm_apply]
          simp only [hkx, ↓reduceDIte]
          refine congrArg (fun z ↦ runsVisitWeight (blockLen K ε ky) (blockInit K ε ky) θ xv * z) ?_
          change transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ x y =
            runsInternalMatrix (blockLen K ε ky) (blockInit K ε ky) θ xv yv
          rw [hx_eq, hy_eq]
          simp only [transitionMatrix_apply, runsInternalMatrix_apply, nestedProcedure,
            nestedUpdate]
          rw [Equiv.symm_apply_apply]
          dsimp only
          simp only [e]
          refine congrArg₂ (· + ·) ?_ ?_
          · cases runsTransition (blockLen K ε ky) (blockInit K ε ky) xv false with
            | inl z => simp
            | inr out =>
              cases out with
              | exitLeft =>
                dsimp only
                refine ite_eq_right_iff.mpr fun h ↦ ?_
                have h1 := congrArg (fun s ↦ s.1.val)
                  ((Fintype.equivFin (NestedState K ε)).injective h)
                dsimp [nestedEntry] at h1
                split_ifs at h1 <;> (dsimp at h1; omega)
              | exitRight =>
                dsimp only
                refine ite_eq_right_iff.mpr fun h ↦ ?_
                have h1 := congrArg (fun s ↦ s.1.val)
                  ((Fintype.equivFin (NestedState K ε)).injective h)
                dsimp [nestedEntry] at h1
                split_ifs at h1 <;> (dsimp at h1; omega)
          · cases runsTransition (blockLen K ε ky) (blockInit K ε ky) xv true with
            | inl z => simp
            | inr out =>
              cases out with
              | exitLeft =>
                dsimp only
                refine ite_eq_right_iff.mpr fun h ↦ ?_
                have h1 := congrArg (fun s ↦ s.1.val)
                  ((Fintype.equivFin (NestedState K ε)).injective h)
                dsimp [nestedEntry] at h1
                split_ifs at h1 <;> (dsimp at h1; omega)
              | exitRight =>
                dsimp only
                refine ite_eq_right_iff.mpr fun h ↦ ?_
                have h1 := congrArg (fun s ↦ s.1.val)
                  ((Fintype.equivFin (NestedState K ε)).injective h)
                dsimp [nestedEntry] at h1
                split_ifs at h1 <;> (dsimp at h1; omega)
      exact hsum_bij.symm
  visitWeight_exit k j hkj := by
    let e := Fintype.equivFin (NestedState K ε)
    have hsum_bij : (∑ x ∈ (Finset.univ : Finset (Fin (Fintype.card (NestedState K ε)))).filter
          (fun x ↦ (e.symm x).1 = k),
        (if h : (e.symm x).1 = k then
          runsVisitWeight (blockLen K ε k) (blockInit K ε k) θ (h ▸ (e.symm x).2) else 0) *
        transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ x
          (e (nestedEntry hK hε₀ hε₁ j))) =
        ∑ xv : Fin (blockLen K ε k - 2),
          runsVisitWeight (blockLen K ε k) (blockInit K ε k) θ xv *
            transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
              (e (nestedEntry hK hε₀ hε₁ j)) := by
      refine Finset.sum_bij (fun (x : Fin (Fintype.card (NestedState K ε))) hx ↦
          (Finset.mem_filter.mp hx).2 ▸ (e.symm x).2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have hka : (e.symm a).1 = k := (Finset.mem_filter.mp ha).2
        have hkb : (e.symm b).1 = k := (Finset.mem_filter.mp hb).2
        have heq_symm : e.symm a = e.symm b := Sigma.ext (hka.trans hkb.symm) (by
          have h1 : HEq (hka ▸ (e.symm a).2) (e.symm a).2 := by cases hka; exact HEq.rfl
          have h2 : HEq (hkb ▸ (e.symm b).2) (e.symm b).2 := by cases hkb; exact HEq.rfl
          exact h1.symm.trans ((heq_of_eq hab).trans h2))
        exact e.symm.injective heq_symm
      · intro xv _
        exact ⟨e ⟨k, xv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩,
          sigma_snd_cast_eq (e.symm_apply_apply ⟨k, xv⟩) _⟩
      · intro x hx
        have hkx : (e.symm x).1 = k := (Finset.mem_filter.mp hx).2
        let xv : Fin (blockLen K ε k - 2) := hkx ▸ (e.symm x).2
        have hsig : e.symm x = ⟨k, xv⟩ :=
          Sigma.ext hkx (by dsimp [xv]; cases hkx; exact HEq.rfl)
        have hx_eq : x = e ⟨k, xv⟩ := by rw [← hsig, e.apply_symm_apply]
        simp only [hkx, ↓reduceDIte]
        exact congrArg (fun z ↦ runsVisitWeight (blockLen K ε k) (blockInit K ε k) θ xv *
          transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ z
            (e (nestedEntry hK hε₀ hε₁ j))) hx_eq
    rw [hsum_bij]
    simp only [sampledChainP_apply]
    by_cases hk0 : k.val = 0
    · split_ifs with hj1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hj_eq]
        have hstep : ∀ xv : Fin (blockLen K ε k - 2),
            transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
              (e (nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩)) =
            runsLeftExitStepProb (blockLen K ε k) (blockInit K ε k) θ xv +
              runsRightExitStepProb (blockLen K ε k) (blockInit K ε k) θ xv := by
          intro xv
          simp only [transitionMatrix_apply, runsLeftExitStepProb_def, runsRightExitStepProb_def,
            nestedProcedure, nestedUpdate]
          rw [Equiv.symm_apply_apply]
          dsimp only
          simp only [e]
          refine congrArg₂ (· + ·) ?_ ?_
          · cases htr : runsTransition (blockLen K ε k) (blockInit K ε k) xv false with
            | inl z =>
              dsimp only
              simp only [Equiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, ite_eq_right_iff]
              intro h
              have h1 := congrArg (fun s ↦ s.1.val) h
              dsimp [nestedEntry] at h1
              omega
            | inr out =>
              cases out with
              | exitLeft => simp [hk0]
              | exitRight =>
                exfalso
                simp only [runsTransition_false] at htr
                split_ifs at htr <;> simp at htr
          · cases htr : runsTransition (blockLen K ε k) (blockInit K ε k) xv true with
            | inl z =>
              dsimp only
              simp only [Equiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, ite_eq_right_iff]
              intro h
              have h1 := congrArg (fun s ↦ s.1.val) h
              dsimp [nestedEntry] at h1
              omega
            | inr out =>
              cases out with
              | exitLeft =>
                exfalso
                simp only [runsTransition_true] at htr
                split_ifs at htr <;> simp at htr
              | exitRight =>
                dsimp only
                have hneK : ¬k.val + 1 = K := by omega
                have heq1 : (⟨k.val + 1, by omega⟩ : Fin K) = ⟨1, by omega⟩ := by
                  ext; dsimp; omega
                simp [hneK, heq1]
        simp_rw [hstep, mul_add, Finset.sum_add_distrib]
        rw [sum_runsVisitWeight_mul_leftExit
              (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
              (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁,
            sum_runsVisitWeight_mul_rightExit
              (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
              (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁]
        exact runsExitLeftProb_add_runsExitRightProb
          (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
          (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁
      · refine Finset.sum_eq_zero fun xv _ ↦ ?_
        have h0 : transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
            (e (nestedEntry hK hε₀ hε₁ j)) = 0 := by
          simp only [transitionMatrix_apply, nestedProcedure, nestedUpdate]
          rw [Equiv.symm_apply_apply]
          dsimp only
          refine add_ite_eq_zero ?_ ?_
          · cases runsTransition (blockLen K ε k) (blockInit K ε k) xv false with
            | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hkj]
            | inr out =>
              cases out with
              | exitLeft => simp [e, hk0, Fin.ext_iff]; omega
              | exitRight =>
                simp only [e, Equiv.apply_eq_iff_eq, hk0, zero_add]
                split_ifs with h1K
                · omega
                · intro heq
                  exact absurd (congrArg Fin.val ((nestedEntry_inj hK hε₀ hε₁).mp heq)).symm hj1
          · cases runsTransition (blockLen K ε k) (blockInit K ε k) xv true with
            | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hkj]
            | inr out =>
              cases out with
              | exitLeft => simp [e, hk0, Fin.ext_iff]; omega
              | exitRight =>
                simp only [e, Equiv.apply_eq_iff_eq, hk0, zero_add]
                split_ifs with h1K
                · omega
                · intro heq
                  exact absurd (congrArg Fin.val ((nestedEntry_inj hK hε₀ hε₁).mp heq)).symm hj1
        rw [h0, mul_zero]
    · simp only [hk0, ↓reduceIte]
      by_cases hkK : k.val + 1 = K
      · simp only [hkK, ↓reduceIte]
        split_ifs with hjK2
        · have hj_eq : j = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq]
          have hstep : ∀ xv : Fin (blockLen K ε k - 2),
              transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
                (e (nestedEntry hK hε₀ hε₁ ⟨K - 2, by omega⟩)) =
              runsLeftExitStepProb (blockLen K ε k) (blockInit K ε k) θ xv +
                runsRightExitStepProb (blockLen K ε k) (blockInit K ε k) θ xv := by
            intro xv
            simp only [transitionMatrix_apply, runsLeftExitStepProb_def, runsRightExitStepProb_def,
              nestedProcedure, nestedUpdate]
            rw [Equiv.symm_apply_apply]
            dsimp only
            have hne_k2 : k ≠ ⟨K - 2, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            refine congrArg₂ (· + ·) ?_ ?_
            · cases htr : runsTransition (blockLen K ε k) (blockInit K ε k) xv false with
              | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hne_k2]
              | inr out =>
                cases out with
                | exitLeft =>
                  have heq2 : (⟨k.val - 1, by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ := by
                    ext; dsimp; omega
                  simp [e, hk0, heq2]
                | exitRight =>
                  exfalso
                  simp only [runsTransition_false] at htr
                  split_ifs at htr <;> simp at htr
            · cases htr : runsTransition (blockLen K ε k) (blockInit K ε k) xv true with
              | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hne_k2]
              | inr out =>
                cases out with
                | exitLeft =>
                  exfalso
                  simp only [runsTransition_true] at htr
                  split_ifs at htr <;> simp at htr
                | exitRight => simp [e, hkK]
          simp_rw [hstep, mul_add, Finset.sum_add_distrib]
          rw [sum_runsVisitWeight_mul_leftExit
                (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
                (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁,
              sum_runsVisitWeight_mul_rightExit
                (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
                (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁]
          exact runsExitLeftProb_add_runsExitRightProb
            (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
            (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁
        · refine Finset.sum_eq_zero fun xv _ ↦ ?_
          have h0 : transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
              (e (nestedEntry hK hε₀ hε₁ j)) = 0 := by
            simp only [transitionMatrix_apply, nestedProcedure, nestedUpdate]
            rw [Equiv.symm_apply_apply]
            dsimp only
            have heq_sub : (⟨k.val - 1, by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            refine add_ite_eq_zero ?_ ?_
            · cases runsTransition (blockLen K ε k) (blockInit K ε k) xv false with
              | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hkj]
              | inr out => cases out <;> simp [e, hk0, hkK, heq_sub, Fin.ext_iff] <;> omega
            · cases runsTransition (blockLen K ε k) (blockInit K ε k) xv true with
              | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hkj]
              | inr out => cases out <;> simp [e, hk0, hkK, heq_sub, Fin.ext_iff] <;> omega
          rw [h0, mul_zero]
      · simp only [hkK, ↓reduceIte]
        by_cases hjl : j.val + 1 = k.val
        · have hj_eq : j = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq]
          have hjl' : (k.val - 1) + 1 = k.val := by omega
          have hjr' : k.val - 1 ≠ k.val + 1 := by omega
          simp only [hjl', hjr', ↓reduceIte, add_zero]
          have hstep : ∀ xv : Fin (blockLen K ε k - 2),
              transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
                (e (nestedEntry hK hε₀ hε₁ ⟨k.val - 1, by omega⟩)) =
              runsLeftExitStepProb (blockLen K ε k) (blockInit K ε k) θ xv := by
            intro xv
            simp only [transitionMatrix_apply, runsLeftExitStepProb_def, nestedProcedure,
              nestedUpdate]
            rw [Equiv.symm_apply_apply]
            dsimp only
            have hne_k : k ≠ ⟨k.val - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have hne_r : (⟨k.val + 1, by omega⟩ : Fin K) ≠ ⟨k.val - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [← add_zero (if runsTransition (blockLen K ε k) (blockInit K ε k) xv false =
              Sum.inr RunsOutcome.exitLeft then 1 - θ else 0)]
            refine congrArg₂ (· + ·) ?_ ?_
            · cases runsTransition (blockLen K ε k) (blockInit K ε k) xv false with
              | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hne_k]
              | inr out => cases out <;> simp [e, hk0, hkK, hne_r]
            · cases htr : runsTransition (blockLen K ε k) (blockInit K ε k) xv true with
              | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hne_k]
              | inr out =>
                cases out with
                | exitLeft =>
                  exfalso
                  simp only [runsTransition_true] at htr
                  split_ifs at htr <;> simp at htr
                | exitRight => simp [e, hkK, hne_r]
          simp_rw [hstep]
          exact sum_runsVisitWeight_mul_leftExit
            (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
            (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁
        · by_cases hjr : j.val = k.val + 1
          · have hj_eq : j = ⟨k.val + 1, by omega⟩ := Fin.ext hjr
            rw [hj_eq]
            have hjl' : ¬ (k.val + 1) + 1 = k.val := by omega
            simp only [hjl', ↓reduceIte, zero_add]
            have hstep : ∀ xv : Fin (blockLen K ε k - 2),
                transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
                  (e (nestedEntry hK hε₀ hε₁ ⟨k.val + 1, by omega⟩)) =
                runsRightExitStepProb (blockLen K ε k) (blockInit K ε k) θ xv := by
              intro xv
              simp only [transitionMatrix_apply, runsRightExitStepProb_def, nestedProcedure,
                nestedUpdate]
              rw [Equiv.symm_apply_apply]
              dsimp only
              have hne_k : k ≠ ⟨k.val + 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne_l : (⟨k.val - 1, by omega⟩ : Fin K) ≠ ⟨k.val + 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [← zero_add (if runsTransition (blockLen K ε k) (blockInit K ε k) xv true =
                Sum.inr RunsOutcome.exitRight then θ else 0)]
              refine congrArg₂ (· + ·) ?_ ?_
              · cases htr : runsTransition (blockLen K ε k) (blockInit K ε k) xv false with
                | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hne_k]
                | inr out =>
                  cases out with
                  | exitLeft => simp [e, hk0, hne_l]
                  | exitRight =>
                    exfalso
                    simp only [runsTransition_false] at htr
                    split_ifs at htr <;> simp at htr
              · cases runsTransition (blockLen K ε k) (blockInit K ε k) xv true with
                | inl z => simp [e, mk_ne_nestedEntry_of_ne hK hε₀ hε₁ hne_k]
                | inr out => cases out <;> simp [e, hk0, hkK, hne_l]
            simp_rw [hstep]
            exact sum_runsVisitWeight_mul_rightExit
              (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
              (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁
          · simp only [hjl, hjr, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun xv _ ↦ ?_
            have h0 : transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ (e ⟨k, xv⟩)
                (e (nestedEntry hK hε₀ hε₁ j)) = 0 := by
              simp only [transitionMatrix_apply, nestedProcedure, nestedUpdate]
              rw [Equiv.symm_apply_apply]
              have hne_k : k ≠ j := hkj
              have hne_l : (⟨k.val - 1, by omega⟩ : Fin K) ≠ j := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne_r : (⟨k.val + 1, by omega⟩ : Fin K) ≠ j := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              rcases h1 : runsTransition (blockLen K ε k) (blockInit K ε k) xv false with
                _ | (_ | _) <;>
                rcases h2 : runsTransition (blockLen K ε k) (blockInit K ε k) xv true with
                  _ | (_ | _) <;>
                simp [e, hk0, hkK, hne_k, hne_l, hne_r, nestedEntry]
            rw [h0, mul_zero]
  expectedHoldTime_pos k := by
    rw [nestedState_visitWeight_sum_eq]
    exact blockExpectedHoldTime_pos hK hε₀ hε₁ k hθ₀ hθ₁

lemma nestedSystem_blockOf {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (s : Fin (Fintype.card (NestedState K ε))) :
    (nestedSystem hK hε₀ hε₁ hθ₀ hθ₁).blockOf s =
      ((Fintype.equivFin (NestedState K ε)).symm s).1 := rfl

lemma nestedSystem_sampledStat {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (nestedSystem hK hε₀ hε₁ hθ₀ hθ₁).sampledStat =
      sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ) := rfl

lemma nestedSystem_expectedHoldTime_eq {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (k : Fin K) :
    (nestedSystem hK hε₀ hε₁ hθ₀ hθ₁).expectedHoldTime k =
      blockExpectedHoldTime K ε k θ := by
  rw [NestedMarkovSystem.expectedHoldTime_def, blockExpectedHoldTime_def]
  exact nestedState_visitWeight_sum_eq ε θ k

/-- Every state in `Fin (Fintype.card (NestedState K ε))` reaches block $0$'s entry state in
finite time under $\theta \in (0, 1)$, proving that `nestedProcedure` is unichain. -/
theorem isUnichain_nestedProcedure {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ).IsUnichain := by
  let e := Fintype.equivFin (NestedState K ε)
  let P := transitionMatrix (nestedProcedure hK hε₀ hε₁).update θ
  have hP := isStochasticMatrix_transitionMatrix
    (nestedProcedure hK hε₀ hε₁).update ⟨hθ₀.le, hθ₁.le⟩
  have hstep_pos : ∀ (s : Fin (Fintype.card (NestedState K ε))) (b : Bool),
      0 < P s ((nestedProcedure hK hε₀ hε₁).update s b) := by
    intro s b; cases b
    · have h0 : 0 < 1 - θ := sub_pos.mpr hθ₁
      have h1 : 0 ≤ (if (nestedProcedure hK hε₀ hε₁).update s true =
          (nestedProcedure hK hε₀ hε₁).update s false then θ else 0) := by
        split_ifs <;> linarith
      simp only [P, transitionMatrix_apply, ↓reduceIte]; linarith
    · have h0 : 0 ≤ (if (nestedProcedure hK hε₀ hε₁).update s false =
          (nestedProcedure hK hε₀ hε₁).update s true then 1 - θ else 0) := by
        split_ifs <;> linarith
      simp only [P, transitionMatrix_apply, ↓reduceIte]; linarith
  have horbit_pos : ∀ (bits : List Bool) (s : Fin (Fintype.card (NestedState K ε))),
      0 < (P ^ bits.length) s (bits.foldl (nestedProcedure hK hε₀ hε₁).update s) := by
    intro bits; induction bits with
    | nil => intro s; simp [pow_zero]
    | cons b bs ih =>
      intro s; simp only [List.length_cons, List.foldl_cons, pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hP.1 s m) ((hP.pow bs.length).1 m _))
        ⟨(nestedProcedure hK hε₀ hε₁).update s b, Finset.mem_univ _,
          mul_pos (hstep_pos s b) (ih _)⟩
  have hexit_left_block : ∀ (k : Fin K) (xv : Fin (blockLen K ε k - 2)),
      ∃ n : ℕ, 0 < (P ^ n) (e ⟨k, xv⟩)
        (if h0 : k.val = 0 then e (nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩)
         else e (nestedEntry hK hε₀ hε₁ ⟨k.val - 1, by omega⟩)) := by
    intro k xv
    let N := blockLen K ε k
    let s := blockInit K ε k
    let stepFalse : Fin (N - 2) ⊕ RunsOutcome → Bool → Fin (N - 2) ⊕ RunsOutcome :=
      fun acc b ↦ match acc with
        | Sum.inl u => runsTransition N s u b
        | Sum.inr o => Sum.inr o
    have hN : 4 ≤ N := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k)
    have hs1 : 2 ≤ s := blockInit_ge_two hK hε₀ hε₁ k
    have hs2 : s ≤ N - 1 := blockInit_le_sub_one hK hε₀ hε₁ k
    have hstep_dec : ∀ (m : ℕ) (y : Fin (N - 2)),
        (∃ out : RunsOutcome, (List.replicate m false).foldl stepFalse (Sum.inl y) = Sum.inr out) ∨
        (∃ z : Fin (N - 2), (List.replicate m false).foldl stepFalse (Sum.inl y) = Sum.inl z ∧
          z.val + m ≤ y.val) := by
      intro m; induction m with
      | zero => intro y; exact Or.inr ⟨y, rfl, by simp⟩
      | succ m ih =>
        intro y; simp only [List.replicate_succ, List.foldl_cons, stepFalse]
        cases htr : runsTransition N s y false with
        | inr out =>
          left; refine ⟨out, ?_⟩
          clear ih
          induction m with
          | zero => rfl
          | succ m ihm => simp [List.replicate_succ, List.foldl_cons, ihm]
        | inl u =>
          have hu_le : u.val + 1 ≤ y.val := by
            have hy := y.isLt; simp only [runsTransition_false] at htr
            split_ifs at htr with h1 h2 h3 <;> simp only [Sum.inl.injEq] at htr <;>
              (subst htr; dsimp; omega)
          rcases ih u with ⟨out, hout⟩ | ⟨z, hz, hzle⟩
          · exact Or.inl ⟨out, hout⟩
          · exact Or.inr ⟨z, hz, by omega⟩
    have hex_out : ∃ m ≤ N,
        (List.replicate m false).foldl stepFalse (Sum.inl xv) = Sum.inr RunsOutcome.exitLeft := by
      rcases hstep_dec N xv with ⟨out, hout⟩ | ⟨z, _, hzle⟩
      · have hout_L : out = RunsOutcome.exitLeft := by
          have hnoR : ∀ (m : ℕ) (u : Fin (N - 2)),
              (List.replicate m false).foldl stepFalse (Sum.inl u) ≠
                Sum.inr RunsOutcome.exitRight := by
            intro m; induction m with
            | zero => intro u; simp
            | succ m ihm =>
              intro u; simp only [List.replicate_succ, List.foldl_cons, stepFalse]
              cases htr : runsTransition N s u false with
              | inl w => exact ihm w
              | inr o =>
                have ho : o = RunsOutcome.exitLeft := by
                  simp only [runsTransition_false] at htr
                  split_ifs at htr <;> simp at htr <;> exact htr.symm
                subst ho
                clear ihm
                induction m with
                | zero => simp
                | succ m ihm2 => simp [List.replicate_succ, List.foldl_cons, ihm2]
          rcases out with _ | _
          · rfl
          · exact absurd hout (hnoR N xv)
        subst hout_L
        exact ⟨N, le_rfl, hout⟩
      · have hxv : xv.val < blockLen K ε k - 2 := xv.isLt
        dsimp only [N] at hzle
        omega
    obtain ⟨m, _, hm⟩ := hex_out
    have hfirst_exit : ∀ (r : ℕ) (u : Fin (N - 2)),
        (List.replicate r false).foldl stepFalse (Sum.inl u) = Sum.inr RunsOutcome.exitLeft →
        ∃ t ≤ r, (List.replicate t false).foldl
          (nestedProcedure hK hε₀ hε₁).update (e ⟨k, u⟩) =
          (if h0 : k.val = 0 then e (nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩)
           else e (nestedEntry hK hε₀ hε₁ ⟨k.val - 1, by omega⟩)) := by
      intro r; induction r with
      | zero => intro u h; simp at h
      | succ r ihr =>
        intro u h; simp only [List.replicate_succ, List.foldl_cons, stepFalse] at h ⊢
        cases htr : runsTransition N s u false with
        | inr out =>
          rw [htr] at h
          have ho : out = RunsOutcome.exitLeft := by
            simp only [runsTransition_false] at htr
            split_ifs at htr <;> simp at htr <;> exact htr.symm
          subst ho
          refine ⟨1, by omega, ?_⟩
          have hstep1 : (nestedProcedure hK hε₀ hε₁).update (e ⟨k, u⟩) false =
              (if h0 : k.val = 0 then e (nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩)
               else e (nestedEntry hK hε₀ hε₁ ⟨k.val - 1, by omega⟩)) := by
            dsimp [nestedProcedure, nestedUpdate, e]; rw [Equiv.symm_apply_apply]
            have htr' : runsTransition (blockLen K ε k) (blockInit K ε k) u false =
                Sum.inr RunsOutcome.exitLeft := htr
            rw [htr']; dsimp only; split_ifs <;> rfl
          simpa [List.replicate] using hstep1
        | inl w =>
          rw [htr] at h
          obtain ⟨t, htr', ht⟩ := ihr w h
          refine ⟨t + 1, by omega, ?_⟩
          simp only [List.replicate_succ, List.foldl_cons]
          have hstep1 : (nestedProcedure hK hε₀ hε₁).update (e ⟨k, u⟩) false = e ⟨k, w⟩ := by
            dsimp [nestedProcedure, nestedUpdate, e]; rw [Equiv.symm_apply_apply]
            have htr' : runsTransition (blockLen K ε k) (blockInit K ε k) u false =
                Sum.inl w := htr
            rw [htr']
          rw [hstep1]; exact ht
    obtain ⟨t, _, ht⟩ := hfirst_exit m xv hm
    refine ⟨(List.replicate t false).length, ?_⟩
    have hp := horbit_pos (List.replicate t false) (e ⟨k, xv⟩)
    rwa [ht] at hp
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hP]
  refine ⟨e (nestedEntry hK hε₀ hε₁ ⟨0, by omega⟩), fun x ↦ ?_⟩
  rcases hxs : e.symm x with ⟨k, xv⟩
  have hx_eq : x = e ⟨k, xv⟩ := by rw [← hxs, e.apply_symm_apply]
  rw [hx_eq]
  obtain ⟨n₁, hn₁⟩ := hexit_left_block k xv
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceDIte] at hn₁
    obtain ⟨n₂, hn₂⟩ := hexit_left_block ⟨1, by omega⟩
      (runsEntryIdx (blockLen K ε ⟨1, by omega⟩) (blockInit K ε ⟨1, by omega⟩)
        (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ ⟨1, by omega⟩))
        (blockInit_le_sub_one hK hε₀ hε₁ ⟨1, by omega⟩))
    simp only [Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self] at hn₂
    refine ⟨n₁ + n₂, ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun m _ ↦ mul_nonneg ((hP.pow n₁).1 _ m) ((hP.pow n₂).1 m _))
      ⟨e (nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩), Finset.mem_univ _, mul_pos hn₁ hn₂⟩
  · simp only [hk0, ↓reduceDIte] at hn₁
    have hdown : ∀ m : ℕ, (hm : m < K) →
        ∃ n : ℕ, 0 < (P ^ n) (e (nestedEntry hK hε₀ hε₁ ⟨m, hm⟩))
          (e (nestedEntry hK hε₀ hε₁ ⟨0, by omega⟩)) := by
      intro m; induction m with
      | zero => intro _; exact ⟨0, by simp [pow_zero]⟩
      | succ m ihm =>
        intro hm
        obtain ⟨na, hna⟩ := hexit_left_block ⟨m + 1, hm⟩
          (runsEntryIdx (blockLen K ε ⟨m + 1, hm⟩) (blockInit K ε ⟨m + 1, hm⟩)
            (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ ⟨m + 1, hm⟩))
            (blockInit_le_sub_one hK hε₀ hε₁ ⟨m + 1, hm⟩))
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at hna
        obtain ⟨nb, hnb⟩ := ihm (by omega)
        refine ⟨na + nb, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact Finset.sum_pos' (fun z _ ↦ mul_nonneg ((hP.pow na).1 _ z) ((hP.pow nb).1 z _))
          ⟨e (nestedEntry hK hε₀ hε₁ ⟨m, by omega⟩), Finset.mem_univ _, mul_pos hna hnb⟩
    obtain ⟨n₂, hn₂⟩ := hdown (k.val - 1) (by omega)
    refine ⟨n₁ + n₂, ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun m _ ↦ mul_nonneg ((hP.pow n₁).1 _ m) ((hP.pow n₂).1 m _))
      ⟨e (nestedEntry hK hε₀ hε₁ ⟨k.val - 1, by omega⟩), Finset.mem_univ _, mul_pos hn₁ hn₂⟩

end Papers.arxiv_2206_09390
