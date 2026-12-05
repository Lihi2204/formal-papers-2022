module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.InvariantBenchmarks

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Invariance of $\mathcal{I}_{\zeta,\delta}$ and Extremal $\mathtt{A}$-Player Bounds

This module completes Section 4 (second half of Subsection 4.3 ,
Theorem , and Subsection 4.4 Corollary ) of
`arXiv:2202.00223v1` (`arXiv:2202.00223`) under standard Lean axioms:

* Unconditional $\mathtt{A}$-fixed and $\mathtt{B}$-fixed coordinate persistence along every
  trajectory starting in $\mathcal{I}_{\zeta,\delta}$;
* Preservation of the wandering-type threshold conditions $(\mathfrak{L})$ and $(\mathfrak{R})$
  over time;
* Main positive invariance theorem $\mathcal{I}_{\zeta,\delta}$;
* Explicit lower and upper bounds on the total number $A(\mathbf{x}(t))$ of $\mathtt{A}$-players
  along trajectories starting in $\mathcal{I}_{\zeta,\delta}$.

## Main declarations

* `Papers.arxiv_2202_00223.lem1`, `Papers.arxiv_2202_00223.lem10`,
  `Papers.arxiv_2202_00223.lem11`, `Papers.arxiv_2202_00223.lem12`,
  `Papers.arxiv_2202_00223.lem7`: persistence of fixed anticoordinator and coordinator types.
* `Papers.arxiv_2202_00223.lem13`, `Papers.arxiv_2202_00223.lem14`: preservation of
  conditions $(\mathfrak{L})$ and $(\mathfrak{R})$.
* `Papers.arxiv_2202_00223.th1`: positive invariance of $\mathcal{I}_{\zeta,\delta}$ for
  $(\zeta, \delta) \in \Psi$.
* `Papers.arxiv_2202_00223.cor_exremumNumberOfAPlayers`: bounds on $A(\mathbf{x}(t))$ for all
  $t \ge 0$ when $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$.
-/

@[expose] public section

namespace Papers.arxiv_2202_00223

section Helpers

variable {P : Population}

private lemma tauAnti_le_of_le {a b : Fin P.b} (h : b.val ≤ a.val) :
    P.tauAnti a ≤ P.tauAnti b :=
  (eq_or_lt_of_le h).elim (fun e ↦ (Fin.ext e : b = a) ▸ le_rfl)
    fun hlt ↦ (P.tauAnti_strictAnti (Fin.mk_lt_mk.mpr hlt : b < a)).le

private lemma tauCoord_le_of_le {a b : Fin P.b'} (h : a.val ≤ b.val) :
    P.tauCoord a ≤ P.tauCoord b :=
  (eq_or_lt_of_le h).elim (fun e ↦ (Fin.ext e : a = b) ▸ le_rfl)
    fun hlt ↦ (P.tauCoord_strictMono (Fin.mk_lt_mk.mpr hlt : a < b)).le

private lemma nat_cast_le_floor_add_one {n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (h : (n : ℝ) ≤ x + 1) :
    (n : ℤ) ≤ ⌊x⌋ + 1 := by
  have hfl0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
  rcases eq_or_ne n 0 with rfl | hn
  · omega
  · have h1 : ((n - 1 : ℕ) : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by
      rw [Int.cast_natCast, Nat.cast_sub (Nat.pos_of_ne_zero hn), Nat.cast_one]; linarith)
    omega

private lemma zTilde_sum_xCoord (P : Population) (ζ δ : ℕ) :
    ∑ j, (zTilde P ζ δ).xCoord j = P.sumNCoordLt (zetaCoordBench P ζ δ) := by
  have hstr := coordLTR_structure (zHat P ζ δ)
  change ∑ j, (zTilde P ζ δ).xCoord j =
    ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < zetaCoordBench P ζ δ), P.nCoord j
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < zetaCoordBench P ζ δ
  · simp [hj, zTilde_def, hstr.2.1 j hj]
  · simp [hj, zTilde_def, hstr.2.2.1 j (Nat.le_of_not_lt hj)]

private lemma updateAllAnti_eq_self_and_le_of_eq_nAnti {i : Fin P.b} {x : State P}
    (hx : x.xAnti i = P.nAnti i) (hu : (updateAllAnti i x).xAnti i = P.nAnti i) :
    updateAllAnti i x = x ∧ (x.numA : ℝ) ≤ P.tauAnti i + 1 := by
  have hle : (x.numA : ℝ) ≤ P.tauAnti i + 1 := by
    by_contra hgt
    obtain ⟨_, _, h0_or_fl, hbal⟩ := updateAllAnti_gt i x (not_le.mp hgt)
    rcases h0_or_fl with h0 | hfl
    · have := P.hnAnti i; omega
    · have hnum_eq : (updateAllAnti i x).numA = x.numA := by omega
      rw [hnum_eq] at hfl
      have hcast : (x.numA : ℝ) = (⌊P.tauAnti i⌋ : ℝ) + 1 := by exact_mod_cast hfl
      linarith [Int.floor_le (P.tauAnti i)]
  exact ⟨updateAllAnti_eq_self_of_xAnti_eq_nAnti i x hx hle, hle⟩

private lemma traj_xAnti_ge_of_numA_le {traj : ℕ → State P} (htraj : IsTrajectory traj)
    {s t : ℕ} (hst : s ≤ t) {r : ℕ} (hr : r < P.b)
    (hle : ∀ m, s ≤ m → m < t → ((traj m).numA : ℝ) ≤ P.tauAnti ⟨r, hr⟩ + 1)
    {k : Fin P.b} (hk : k.val ≤ r) :
    (traj s).xAnti k ≤ (traj t).xAnti k := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    have hτ : P.tauAnti ⟨r, hr⟩ ≤ P.tauAnti k := tauAnti_le_of_le hk
    have hstep := isStep_xAnti_ge_of_le (htraj t) (i := k)
      (by linarith [hle t hst (Nat.lt_succ_self t)])
    exact le_trans (ih fun m hsm hmt ↦ hle m hsm (Nat.lt_succ_of_lt hmt)) hstep

private lemma step_anti_A_eq' (x : State P) (i : Fin P.b)
    (ha : (⟨.anti i, .A⟩ : Activation P).IsValid x) :
    ∃ h : 0 < x.xAnti i, step x ⟨.anti i, .A⟩ ha =
      if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i h else x := ⟨ha, rfl⟩

private lemma step_anti_B_eq' (x : State P) (i : Fin P.b)
    (ha : (⟨.anti i, .B⟩ : Activation P).IsValid x) :
    ∃ h : x.xAnti i < P.nAnti i, step x ⟨.anti i, .B⟩ ha =
      if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then x.addAnti i h else x := ⟨ha, rfl⟩

private lemma step_coord_A_eq' (x : State P) (j : Fin P.b')
    (ha : (⟨.coord j, .A⟩ : Activation P).IsValid x) :
    ∃ h : 0 < x.xCoord j, step x ⟨.coord j, .A⟩ ha =
      if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B then x.subCoord j h else x := ⟨ha, rfl⟩

private lemma step_coord_B_eq' (x : State P) (j : Fin P.b')
    (ha : (⟨.coord j, .B⟩ : Activation P).IsValid x) :
    ∃ h : x.xCoord j < P.nCoord j, step x ⟨.coord j, .B⟩ ha =
      if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then x.addCoord j h else x := ⟨ha, rfl⟩

private lemma sumXAntiIcc_eq_of_xAnti_eq {x y : State P} (h : y.xAnti = x.xAnti) (a b : ℕ) :
    sumXAntiIcc y a b = sumXAntiIcc x a b := by
  change ∑ k ∈ _, y.xAnti k = ∑ k ∈ _, x.xAnti k
  rw [h]

private lemma isStep_sumXAntiIcc_gt {x y : State P} (hstep : IsStep x y) {a b : ℕ}
    (hgt : sumXAntiIcc x a b < sumXAntiIcc y a b) :
    ∃ r : Fin P.b, a ≤ r.val + 1 ∧ r.val + 1 ≤ b ∧
      sumXAntiIcc y a b = sumXAntiIcc x a b + 1 ∧ (x.numA : ℝ) ≤ P.tauAnti r := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | coord j =>
    exfalso
    cases c
    · obtain ⟨h, e⟩ := step_coord_A_eq' x j ha
      have heq : (step x ⟨.coord j, .A⟩ ha).xAnti = x.xAnti := by rw [e]; split_ifs <;> simp
      rw [sumXAntiIcc_eq_of_xAnti_eq heq] at hgt; omega
    · obtain ⟨h, e⟩ := step_coord_B_eq' x j ha
      have heq : (step x ⟨.coord j, .B⟩ ha).xAnti = x.xAnti := by rw [e]; split_ifs <;> simp
      rw [sumXAntiIcc_eq_of_xAnti_eq heq] at hgt; omega
  | anti r =>
    cases c
    · exfalso
      obtain ⟨h, e⟩ := step_anti_A_eq' x r ha
      have hle : sumXAntiIcc (step x ⟨.anti r, .A⟩ ha) a b ≤ sumXAntiIcc x a b := by
        change ∑ l ∈ _, _ ≤ ∑ l ∈ _, _
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [e]; split_ifs
        · by_cases hlr : l = r <;> simp [hlr]
        · exact le_rfl
      omega
    · obtain ⟨h, e⟩ := step_anti_B_eq' x r ha
      by_cases hnext : Activation.nextStrategy x ⟨.anti r, .B⟩ = .A
      · have hτ : (x.numA : ℝ) ≤ P.tauAnti r := ((lem_updateRule x).2.1 r).2.mp hnext
        have he_step : step x ⟨.anti r, .B⟩ ha = x.addAnti r h := by rw [e]; simp [hnext]
        let F := Finset.univ.filter (fun l : Fin P.b ↦ a ≤ l.val + 1 ∧ l.val + 1 ≤ b)
        by_cases hmem : r ∈ F
        · obtain ⟨hr1, hr2⟩ := (Finset.mem_filter.mp hmem).2
          refine ⟨r, hr1, hr2, ?_, hτ⟩
          rw [he_step]
          change ∑ l ∈ F, (x.addAnti r h).xAnti l = (∑ l ∈ F, x.xAnti l) + 1
          rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ x.xAnti hmem,
            State.addAnti_xAnti_same]
          have hrest : ∑ l ∈ F.erase r, (x.addAnti r h).xAnti l = ∑ l ∈ F.erase r, x.xAnti l :=
            Finset.sum_congr rfl fun l hl ↦ State.addAnti_xAnti_ne x h (Finset.ne_of_mem_erase hl)
          rw [hrest]; omega
        · exfalso
          have heq : sumXAntiIcc (step x ⟨.anti r, .B⟩ ha) a b = sumXAntiIcc x a b := by
            rw [he_step]
            change ∑ l ∈ F, (x.addAnti r h).xAnti l = ∑ l ∈ F, x.xAnti l
            exact Finset.sum_congr rfl fun l hl ↦
              State.addAnti_xAnti_ne x h (fun hlr ↦ hmem (hlr ▸ hl))
          omega
      · exfalso
        have he_step : step x ⟨.anti r, .B⟩ ha = x := by rw [e]; simp [hnext]
        rw [he_step] at hgt; omega

private lemma isStep_sumXAntiIcc_lt {x y : State P} (hstep : IsStep x y) {a b : ℕ}
    (hlt : sumXAntiIcc y a b < sumXAntiIcc x a b) :
    ∃ r : Fin P.b, a ≤ r.val + 1 ∧ r.val + 1 ≤ b ∧
      sumXAntiIcc x a b = sumXAntiIcc y a b + 1 ∧ P.tauAnti r + 1 < (x.numA : ℝ) := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | coord j =>
    exfalso
    cases c
    · obtain ⟨h, e⟩ := step_coord_A_eq' x j ha
      have heq : (step x ⟨.coord j, .A⟩ ha).xAnti = x.xAnti := by rw [e]; split_ifs <;> simp
      rw [sumXAntiIcc_eq_of_xAnti_eq heq] at hlt; omega
    · obtain ⟨h, e⟩ := step_coord_B_eq' x j ha
      have heq : (step x ⟨.coord j, .B⟩ ha).xAnti = x.xAnti := by rw [e]; split_ifs <;> simp
      rw [sumXAntiIcc_eq_of_xAnti_eq heq] at hlt; omega
  | anti r =>
    cases c
    · obtain ⟨h, e⟩ := step_anti_A_eq' x r ha
      by_cases hnext : Activation.nextStrategy x ⟨.anti r, .A⟩ = .B
      · have hτ : P.tauAnti r + 1 < (x.numA : ℝ) := ((lem_updateRule x).1 r h).2.mp hnext
        have he_step : step x ⟨.anti r, .A⟩ ha = x.subAnti r h := by rw [e]; simp [hnext]
        let F := Finset.univ.filter (fun l : Fin P.b ↦ a ≤ l.val + 1 ∧ l.val + 1 ≤ b)
        by_cases hmem : r ∈ F
        · obtain ⟨hr1, hr2⟩ := (Finset.mem_filter.mp hmem).2
          refine ⟨r, hr1, hr2, ?_, hτ⟩
          rw [he_step]
          change ∑ l ∈ F, x.xAnti l = (∑ l ∈ F, (x.subAnti r h).xAnti l) + 1
          rw [← Finset.add_sum_erase _ x.xAnti hmem, ← Finset.add_sum_erase _ _ hmem,
            State.subAnti_xAnti_same]
          have hrest : ∑ l ∈ F.erase r, (x.subAnti r h).xAnti l = ∑ l ∈ F.erase r, x.xAnti l :=
            Finset.sum_congr rfl fun l hl ↦ State.subAnti_xAnti_ne x h (Finset.ne_of_mem_erase hl)
          rw [hrest]; omega
        · exfalso
          have heq : sumXAntiIcc (step x ⟨.anti r, .A⟩ ha) a b = sumXAntiIcc x a b := by
            rw [he_step]
            change ∑ l ∈ F, (x.subAnti r h).xAnti l = ∑ l ∈ F, x.xAnti l
            exact Finset.sum_congr rfl fun l hl ↦
              State.subAnti_xAnti_ne x h (fun hlr ↦ hmem (hlr ▸ hl))
          omega
      · exfalso
        have he_step : step x ⟨.anti r, .A⟩ ha = x := by rw [e]; simp [hnext]
        rw [he_step] at hlt; omega
    · exfalso
      obtain ⟨h, e⟩ := step_anti_B_eq' x r ha
      have hge : sumXAntiIcc x a b ≤ sumXAntiIcc (step x ⟨.anti r, .B⟩ ha) a b := by
        change ∑ l ∈ _, _ ≤ ∑ l ∈ _, _
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [e]; split_ifs
        · by_cases hlr : l = r <;> simp [hlr]
        · exact le_rfl
      omega

end Helpers

/-! ### Subsection 4.3: Proving the Positive Invariance of $\mathcal{I}_{\zeta,\delta}$ -/

section InvarianceProofs

variable {P : Population} {ζ δ : ℕ}

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then all
anticoordinator types $1, \dots, \zeta$ remain at $n_i$ for all $t \ge 0$. -/
theorem lem1 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) :
    ∀ t (i : Fin P.b), i.val < ζ → (traj t).xAnti i = P.nAnti i := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => exact ((mem_ISet_iff P _ _ _ _ _).mp h0).1.1
    | succ s =>
      intro i hi
      have hA : ∀ m ≤ s, ζ ≤ benchA (traj m) := fun m hm ↦
        (le_benchA_iff (traj m) hpsi.1).mpr (ih m (Nat.lt_succ_of_le hm))
      have hnum_le : (traj s).numA ≤ (yTilde P ζ δ).numA := lem9 hpsi htraj h0 hA s le_rfl
      have hζ_b : ζ ≤ P.b := hpsi.1
      have hτ_ζ : P.tauAntiExt ζ = P.tauAnti ⟨ζ - 1, by omega⟩ := by
        have h := P.tauAntiExt_succ ⟨ζ - 1, by omega⟩
        rwa [show ζ - 1 + 1 = ζ by omega] at h
      have hτ_i : P.tauAnti ⟨ζ - 1, by omega⟩ ≤ P.tauAnti i :=
        tauAnti_le_of_le (by dsimp; omega)
      have hcast : ((traj s).numA : ℝ) ≤ ((yTilde P ζ δ).numA : ℝ) := by exact_mod_cast hnum_le
      have hhi := hpsi.2.2.2
      exact isStep_xAnti_eq_nAnti_of_le (htraj s) (ih s (Nat.lt_succ_self s) i hi) (by linarith)

private lemma zeta_le_benchA_traj (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P}
    (htraj : IsTrajectory traj) (h0 : traj 0 ∈ ISetPsi P ζ δ) (t : ℕ) :
    ζ ≤ benchA (traj t) :=
  (le_benchA_iff (traj t) hpsi.1).mpr (lem1 hpsi htraj h0 t)

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then all coordinator
types $\eta', \dots, b'$ remain at $0$ for all $t \ge 0$. -/
theorem lem10 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) :
    ∀ t (j : Fin P.b'), etaCoordBench P ζ δ ≤ j.val + 1 → (traj t).xCoord j = 0 := by
  intro t j hj
  have hC := lem90 hpsi htraj h0 (fun s _ ↦ zeta_le_benchA_traj hpsi htraj h0 s) t le_rfl
  exact (benchC_spec (traj t)).2.2 j (le_trans hC hj)

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then all
anticoordinator types $\eta, \dots, b$ remain at $0$ for all $t \ge 0$. -/
theorem lem11 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) :
    ∀ t (i : Fin P.b), etaBench P ζ δ ≤ i.val + 1 → (traj t).xAnti i = 0 := by
  intro t
  induction t with
  | zero => exact ((mem_ISet_iff P _ _ _ _ _).mp h0).1.2.1
  | succ t ih =>
    intro i hi
    have hA_t := zeta_le_benchA_traj hpsi htraj h0 t
    have hD_t := lem15 hpsi htraj h0 (fun s _ ↦ zeta_le_benchA_traj hpsi htraj h0 s) t le_rfl
    have hnum_ge : (ySeed P ζ δ).numA ≤ (traj t).numA := by
      rw [ySeed_numA, State.numA_def]
      exact Nat.add_le_add (sumNAntiLt_le_sum_of_benchA hA_t) (sumNCoordLt_le_sum_of_benchD hD_t)
    have hη1 : 1 ≤ etaBench P ζ δ := by have := zeta_lt_etaBench hpsi; omega
    have hηb : etaBench P ζ δ ≤ P.b := by have := i.isLt; omega
    have hτ_eq : P.tauAntiExt (etaBench P ζ δ) = P.tauAnti ⟨etaBench P ζ δ - 1, by omega⟩ := by
      have h := P.tauAntiExt_succ ⟨etaBench P ζ δ - 1, by omega⟩
      rwa [show etaBench P ζ δ - 1 + 1 = etaBench P ζ δ by omega] at h
    have hτ_le : P.tauAnti i ≤ P.tauAnti ⟨etaBench P ζ δ - 1, by omega⟩ :=
      tauAnti_le_of_le (by dsimp; omega)
    have hτ_lt := tauAntiExt_etaBench_lt_ySeed_numA hpsi
    have hcast : ((ySeed P ζ δ).numA : ℝ) ≤ ((traj t).numA : ℝ) := by exact_mod_cast hnum_ge
    exact isStep_xAnti_eq_zero_of_gt (htraj t) (ih i hi) (by linarith)

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then
$\sum_{i=1}^b \hat{z}_i \le \sum_{i=1}^b x_i(t)$ for all $t \ge 0$. -/
theorem lem12 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) :
    ∀ t, ∑ i, (zHat P ζ δ).xAnti i ≤ ∑ i, (traj t).xAnti i := by
  set p := benchA (zHat P ζ δ)
  set r := benchB (zHat P ζ δ)
  set η := etaBench P ζ δ
  have hζ_le_p : ζ ≤ p := zeta_le_benchA_zHat hpsi
  have hp_lt_r : p + 1 ≤ r := (benchB_spec (zHat P ζ δ)).1
  have hr_le_η : r ≤ η := benchB_zHat_le_etaBench hpsi
  have hη_le_succ : η ≤ P.b + 1 := etaBench_le_succ_b P ζ δ
  have hcoord_le : ∀ m, ∑ j, (traj m).xCoord j ≤ NCount P ζ δ := fun m ↦ by
    have hη'1 : 1 ≤ etaCoordBench P ζ δ := by have := delta_lt_etaCoordBench hpsi; omega
    exact sum_xCoord_le_sumNCoordLt_of_benchC
      ((benchC_le_iff (traj m) hη'1 (etaCoordBench_le_succ_b' P ζ δ)).mpr (lem10 hpsi htraj h0 m))
  intro t
  rcases eq_or_lt_of_le hp_lt_r with hr_eq | hr_gt
  · have hzhat_sum : ∑ i, (zHat P ζ δ).xAnti i = P.sumNAntiLt p := by
      change _ = ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < p), P.nAnti i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.b ↦ i.val < p)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < p), (zHat P ζ δ).xAnti i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < p), P.nAnti i :=
        Finset.sum_congr rfl fun i hi ↦ benchA_spec (zHat P ζ δ) i (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ ¬ i.val < p), (zHat P ζ δ).xAnti i =
          0 := Finset.sum_eq_zero fun i hi ↦
            (benchB_spec (zHat P ζ δ)).2.2 i (by have := (Finset.mem_filter.mp hi).2; omega)
      omega
    rw [hzhat_sum]
    rcases eq_or_lt_of_le hζ_le_p with hp_eq | hp_gt
    · rw [← hp_eq]
      exact sumNAntiLt_le_sum_of_benchA (zeta_le_benchA_traj hpsi htraj h0 t)
    · have hp_le_b : p ≤ P.b := by omega
      have hpref_fix : ∀ m ≤ p - ζ, antiLTRRange ζ m (zSeed P ζ δ) = zSeed P ζ δ := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ih =>
          have hstep_lt : ζ + m < P.b := by omega
          rw [antiLTRRange_succ _ hstep_lt, ih (by omega)]
          let km : Fin P.b := ⟨ζ + m, hstep_lt⟩
          have hkm_s : (zSeed P ζ δ).xAnti km = P.nAnti km := by
            rw [zSeed_xAnti]; simp [km]; omega
          have hkm_u : (updateAllAnti km (zSeed P ζ δ)).xAnti km = P.nAnti km := by
            rw [← ih (by omega), ← antiLTRRange_succ _ hstep_lt,
              ← antiLTRRange_agree_of_lt (zSeed P ζ δ) (len1 := m + 1) (len2 := P.b - ζ)
                (by omega) (by dsimp [km]; omega)]
            have hz_eq : zHat P ζ δ = antiLTRRange ζ (P.b - ζ) (zSeed P ζ δ) := by
              rw [zHat_def, antiLTRFrom_def, show ζ + 1 - 1 = ζ by omega,
                show P.b + 1 - (ζ + 1) = P.b - ζ by omega]
            rw [← hz_eq]
            exact benchA_spec (zHat P ζ δ) km (by dsimp [km]; omega)
          exact (updateAllAnti_eq_self_and_le_of_eq_nAnti hkm_s hkm_u).1
      let kp : Fin P.b := ⟨p - 1, by omega⟩
      have hkp_τ : ((zSeed P ζ δ).numA : ℝ) ≤ P.tauAnti kp + 1 := by
        have hstep_lt : ζ + (p - 1 - ζ) < P.b := by omega
        have h1 := hpref_fix (p - 1 - ζ) (by omega)
        have h2 := hpref_fix (p - ζ) (by omega)
        rw [show p - ζ = (p - 1 - ζ) + 1 by omega, antiLTRRange_succ _ hstep_lt, h1] at h2
        have hfin : (⟨ζ + (p - 1 - ζ), hstep_lt⟩ : Fin P.b) = kp := Fin.ext (by dsimp [kp]; omega)
        rw [hfin] at h2
        have hkp_s : (zSeed P ζ δ).xAnti kp = P.nAnti kp := by
          rw [zSeed_xAnti]; simp [kp]; omega
        exact (updateAllAnti_eq_self_and_le_of_eq_nAnti hkp_s (by rw [h2, hkp_s])).2
      have hzs_fl : ((zSeed P ζ δ).numA : ℤ) ≤ ⌊P.tauAntiExt p⌋ + 1 := by
        have hτ_p : P.tauAntiExt p = P.tauAnti kp := by
          have h := P.tauAntiExt_succ kp
          rwa [show kp.val + 1 = p by dsimp [kp]; omega] at h
        rw [hτ_p]
        exact nat_cast_le_floor_add_one (P.tauAnti_mem_Icc kp).1 hkp_τ
      have hzs_decomp : (zSeed P ζ δ).numA =
          P.sumNCoordLt (etaCoordBench P ζ δ - 1) + P.sumNAntiLt ζ +
            P.sumNAntiIcc (ζ + 1) p + P.sumNAntiIcc (p + 1) (η - 1) := by
        rw [zSeed_numA]
        have hpart : P.sumNAntiLt (η - 1) =
            P.sumNAntiLt ζ + P.sumNAntiIcc (ζ + 1) p + P.sumNAntiIcc (p + 1) (η - 1) := by
          change ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < η - 1), P.nAnti k =
            (∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), P.nAnti k) +
              (∑ k ∈ Finset.univ.filter
                (fun k : Fin P.b ↦ ζ + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ p), P.nAnti k) +
              ∑ k ∈ Finset.univ.filter
                (fun k : Fin P.b ↦ p + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ η - 1), P.nAnti k
          have h12 : (∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), P.nAnti k) +
              ∑ k ∈ Finset.univ.filter
                (fun k : Fin P.b ↦ ζ + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ p), P.nAnti k =
              ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < p), P.nAnti k := by
            rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ a b ↦ by omega)]
            congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]; omega
          rw [h12, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ a b ↦ by omega)]
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union]; omega
        rw [hpart]; omega
      have hcondR := (((mem_ISet_iff P _ _ _ _ _).mp h0).2 p (by omega) (by omega)).2
      have hx0_ge : P.sumNAntiIcc (ζ + 1) p ≤ sumXAntiIcc (traj 0) (ζ + 1) p := by
        change ⌊P.tauAntiExt p⌋ + 1 ≤ ((P.sumNCoordLt (etaCoordBench P ζ δ - 1) + P.sumNAntiLt ζ +
          sumXAntiIcc (traj 0) (ζ + 1) p + P.sumNAntiIcc (p + 1) (η - 1) : ℕ) : ℤ) at hcondR
        omega
      have hx0_lt_p : ∀ k : Fin P.b, k.val < p → (traj 0).xAnti k = P.nAnti k := by
        intro k hk
        by_cases hkζ : k.val < ζ
        · exact ((mem_ISet_iff P _ _ _ _ _).mp h0).1.1 k hkζ
        · by_contra hne
          have hlt_k : (traj 0).xAnti k < P.nAnti k := lt_of_le_of_ne ((traj 0).hxAnti k) hne
          let F := Finset.univ.filter (fun l : Fin P.b ↦ ζ + 1 ≤ l.val + 1 ∧ l.val + 1 ≤ p)
          have hkF : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, by omega⟩
          have hlt_sum : sumXAntiIcc (traj 0) (ζ + 1) p < P.sumNAntiIcc (ζ + 1) p :=
            Finset.sum_lt_sum (fun l _ ↦ (traj 0).hxAnti l) ⟨k, hkF, hlt_k⟩
          omega
      have htraj_lt_p : ∀ m (k : Fin P.b), k.val < p → (traj m).xAnti k = P.nAnti k := by
        intro m; induction m with
        | zero => exact hx0_lt_p
        | succ m ih =>
          intro k hk
          have hm_num : (traj m).numA ≤ (zSeed P ζ δ).numA :=
            le_trans (lem9 hpsi htraj h0 (fun s _ ↦ zeta_le_benchA_traj hpsi htraj h0 s) m le_rfl)
              (yTilde_numA_le_zSeed_numA P ζ δ)
          have hτ_le : P.tauAnti kp ≤ P.tauAnti k := tauAnti_le_of_le (by dsimp [kp]; omega)
          have hcast : ((traj m).numA : ℝ) ≤ ((zSeed P ζ δ).numA : ℝ) := by exact_mod_cast hm_num
          exact isStep_xAnti_eq_nAnti_of_le (htraj m) (ih k hk) (by linarith)
      exact sumNAntiLt_le_sum_of_benchA
        ((le_benchA_iff (traj t) hp_le_b).mpr (htraj_lt_p t))
  · have hr2_lt_b : r - 2 < P.b := by omega
    let kr : Fin P.b := ⟨r - 2, hr2_lt_b⟩
    have hkr_ne0 : (zHat P ζ δ).xAnti kr ≠ 0 := fun hz0 ↦ by
      have hle_r1 : benchB (zHat P ζ δ) ≤ r - 1 :=
        (benchB_le_iff (zHat P ζ δ) (by omega) (by omega)).mpr fun i hi ↦ by
          rcases eq_or_lt_of_le hi with he | hlt'
          · exact (Fin.ext (by dsimp [kr]; omega) : i = kr) ▸ hz0
          · exact (benchB_spec (zHat P ζ δ)).2.2 i (by omega)
      omega
    have hlem02 := lem02_from (zSeed P ζ δ) (a := ζ + 1) (i := r - 1) (by omega)
      (by rw [← zHat_def]; omega) (by rw [← zHat_def]; omega) (by omega)
    have hfin_kr : (⟨r - 1 - 1, by omega⟩ : Fin P.b) = kr := Fin.ext (by dsimp [kr]; omega)
    rw [hfin_kr, ← zHat_def] at hlem02
    have hpre_fl : ((antiLTRRange ζ (r - 1 - ζ) (zSeed P ζ δ)).numA : ℤ) =
        ⌊P.tauAnti kr⌋ + 1 := by
      simpa [show ζ + 1 - 1 = ζ by omega, show r - 1 + 1 - (ζ + 1) = r - 1 - ζ by omega] using
        hlem02.resolve_left hkr_ne0
    have hzpre_eq : (antiLTRRange ζ (r - 1 - ζ) (zSeed P ζ δ)).numA =
        (∑ i, (zHat P ζ δ).xAnti i) + P.sumNAntiIcc r (η - 1) + NCount P ζ δ := by
      set zpre := antiLTRRange ζ (r - 1 - ζ) (zSeed P ζ δ)
      rw [State.numA_def, antiLTRRange_xCoord, zSeed_sum_xCoord, ← NCount_def]
      have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin P.b ↦ i.val < r - 1) zpre.xAnti).symm
      have hsplit2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin P.b ↦ i.val < r - 1) (zHat P ζ δ).xAnti).symm
      have hag : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < r - 1), zpre.xAnti i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < r - 1), (zHat P ζ δ).xAnti i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hlt_i := (Finset.mem_filter.mp hi).2
          rw [zHat_def, antiLTRFrom_def, show ζ + 1 - 1 = ζ by omega,
            show P.b + 1 - (ζ + 1) = P.b - ζ by omega]
          exact (antiLTRRange_agree_of_lt (zSeed P ζ δ) (len1 := r - 1 - ζ) (len2 := P.b - ζ)
            (by omega) (by omega)).symm
      have hz0 : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ ¬ i.val < r - 1),
          (zHat P ζ δ).xAnti i = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          (benchB_spec (zHat P ζ δ)).2.2 i (by have := (Finset.mem_filter.mp hi).2; omega)
      have hpre_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ ¬ i.val < r - 1),
          zpre.xAnti i = P.sumNAntiIcc r (η - 1) := by
        have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ ¬ i.val < r - 1), zpre.xAnti i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ ¬ i.val < r - 1),
              (zSeed P ζ δ).xAnti i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            exact antiLTRRange_xAnti_of_not_mem (zSeed P ζ δ) (Or.inr (by omega))
        rw [hs]
        change _ = ∑ i ∈ Finset.univ.filter
          (fun i : Fin P.b ↦ r ≤ i.val + 1 ∧ i.val + 1 ≤ η - 1), P.nAnti i
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [zSeed_xAnti]; split_ifs <;> omega
      omega
    have hzhat_eq : ((∑ i, (zHat P ζ δ).xAnti i : ℕ) : ℤ) + P.sumNAntiIcc r (η - 1) +
        NCount P ζ δ = ⌊P.tauAnti kr⌋ + 1 := by
      have : (((antiLTRRange ζ (r - 1 - ζ) (zSeed P ζ δ)).numA : ℕ) : ℤ) =
          ((∑ i, (zHat P ζ δ).xAnti i : ℕ) : ℤ) + P.sumNAntiIcc r (η - 1) + NCount P ζ δ := by
        rw [hzpre_eq]; push_cast; ring
      linarith
    let Kz : ℤ := ⌊P.tauAnti kr⌋ + 1
    have hK_pos : 0 < Kz := by
      have := Int.floor_nonneg.mpr (P.tauAnti_mem_Icc kr).1; dsimp [Kz]; omega
    let K : ℕ := Kz.toNat
    have hK_cast : (K : ℤ) = Kz := Int.toNat_of_nonneg hK_pos.le
    have hK_le_τ : (K : ℝ) ≤ P.tauAnti kr + 1 := by
      have : (K : ℝ) = (⌊P.tauAnti kr⌋ : ℝ) + 1 := by
        have : (K : ℤ) = ⌊P.tauAnti kr⌋ + 1 := hK_cast
        exact_mod_cast this
      linarith [Int.floor_le (P.tauAnti kr)]
    by_cases ht_ge : K ≤ (traj t).numA
    · have h1 : K ≤ (∑ i, (traj t).xAnti i) + NCount P ζ δ := by
        have := State.numA_def (traj t)
        have := hcoord_le t
        omega
      have h2 : Kz ≤ ((∑ i, (traj t).xAnti i : ℕ) : ℤ) + NCount P ζ δ := by
        rw [← hK_cast]; exact_mod_cast h1
      have : ((∑ i, (zHat P ζ δ).xAnti i : ℕ) : ℤ) ≤ ∑ i, (traj t).xAnti i := by
        dsimp [Kz] at h2; omega
      exact_mod_cast this
    · by_cases hex : ∃ m ≤ t, K ≤ (traj m).numA
      · let S := (Finset.range (t + 1)).filter (fun m ↦ K ≤ (traj m).numA)
        obtain ⟨m0, hm0_le, hm0K⟩ := hex
        have hSne : S.Nonempty :=
          ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0K⟩⟩
        let s := S.max' hSne
        have hs_mem := Finset.max'_mem S hSne
        have hs_le_t : s ≤ t :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
        have hs_ge_K : K ≤ (traj s).numA := (Finset.mem_filter.mp hs_mem).2
        have hs_lt_t : s < t := by
          by_contra hs_ge
          have hst : s = t := by omega
          rw [hst] at hs_ge_K
          exact ht_ge hs_ge_K
        have hs1_lt : (traj (s + 1)).numA < K := by
          by_contra hge
          have hmem1 : s + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩
          have := Finset.le_max' S (s + 1) hmem1; omega
        have hs_eq_K : (traj s).numA = K := by
          have := (isStep_numA_le (htraj s)).2; omega
        have hle_after : ∀ m, s ≤ m → m < t → ((traj m).numA : ℝ) ≤ P.tauAnti kr + 1 := by
          intro m hsm hmt
          have hm_le : (traj m).numA ≤ K := by
            rcases eq_or_lt_of_le hsm with rfl | hslt
            · exact hs_eq_K.le
            · by_contra hgt
              have hmem : m ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (not_le.mp hgt).le⟩
              have := Finset.le_max' S m hmem; omega
          have : ((traj m).numA : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm_le
          linarith
        have hpref_le : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < r - 1),
            (traj s).xAnti i ≤ ∑ i, (traj t).xAnti i := by
          refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
            (Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _)
          exact traj_xAnti_ge_of_numA_le htraj hs_le_t hr2_lt_b hle_after
            (by have := (Finset.mem_filter.mp hi).2; omega)
        have htail_le : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ ¬ i.val < r - 1),
            (traj s).xAnti i ≤ P.sumNAntiIcc r (η - 1) := by
          change _ ≤ ∑ i ∈ Finset.univ.filter
            (fun i : Fin P.b ↦ r ≤ i.val + 1 ∧ i.val + 1 ≤ η - 1), P.nAnti i
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi1 : i.val < r - 1
          · simp [hi1, show ¬ r ≤ i.val + 1 by omega]
          · by_cases hi2 : i.val + 1 ≤ η - 1
            · simp [hi1, show r ≤ i.val + 1 ∧ i.val + 1 ≤ η - 1 from ⟨by omega, hi2⟩,
                (traj s).hxAnti i]
            · simp [hi1, hi2, lem11 hpsi htraj h0 s i (by omega)]
        have hsplit_s := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin P.b ↦ i.val < r - 1) (traj s).xAnti).symm
        have hs_num := State.numA_def (traj s)
        have hs_coord := hcoord_le s
        have hK_le_tot : K ≤
            (∑ i, (traj t).xAnti i) + P.sumNAntiIcc r (η - 1) + NCount P ζ δ := by omega
        have : ((∑ i, (zHat P ζ δ).xAnti i : ℕ) : ℤ) ≤ ∑ i, (traj t).xAnti i := by
          have hcast : Kz ≤ ((∑ i, (traj t).xAnti i : ℕ) : ℤ) +
              P.sumNAntiIcc r (η - 1) + NCount P ζ δ := by
            rw [← hK_cast]; exact_mod_cast hK_le_tot
          dsimp [Kz] at hcast; omega
        exact_mod_cast this
      · push Not at hex
        have hle_all : ∀ m, 0 ≤ m → m < t → ((traj m).numA : ℝ) ≤ P.tauAnti kr + 1 := by
          intro m _ hmt
          have hm_lt := hex m (by omega)
          have : ((traj m).numA : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm_lt.le
          linarith
        have hwand_ge : sumXAntiIcc (traj 0) (ζ + 1) (r - 1) ≤
            sumXAntiIcc (traj t) (ζ + 1) (r - 1) :=
          Finset.sum_le_sum fun i hi ↦
            traj_xAnti_ge_of_numA_le htraj (Nat.zero_le t) hr2_lt_b hle_all
              (by have := (Finset.mem_filter.mp hi).2.2; omega)
        have ht_ge_sub : P.sumNAntiLt ζ + sumXAntiIcc (traj t) (ζ + 1) (r - 1) ≤
            ∑ i, (traj t).xAnti i := by
          change (∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i) +
            (∑ i ∈ Finset.univ.filter
              (fun i : Fin P.b ↦ ζ + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r - 1), (traj t).xAnti i) ≤ _
          have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), (traj t).xAnti i :=
            Finset.sum_congr rfl fun i hi ↦
              (lem1 hpsi htraj h0 t i (Finset.mem_filter.mp hi).2).symm
          rw [hs1, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ a b ↦ by omega)]
          exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
        have hcondR := (((mem_ISet_iff P _ _ _ _ _).mp h0).2 (r - 1) (by omega) (by omega)).2
        have hτ_r1 : P.tauAntiExt (r - 1) = P.tauAnti kr := by
          have h := P.tauAntiExt_succ kr
          rwa [show kr.val + 1 = r - 1 by dsimp [kr]; omega] at h
        have hcondR' : Kz ≤ ((NCount P ζ δ + P.sumNAntiLt ζ +
            sumXAntiIcc (traj 0) (ζ + 1) (r - 1) + P.sumNAntiIcc r (η - 1) : ℕ) : ℤ) := by
          change ⌊P.tauAntiExt (r - 1)⌋ + 1 ≤
            ((P.sumNCoordLt (etaCoordBench P ζ δ - 1) + P.sumNAntiLt ζ +
              sumXAntiIcc (traj 0) (ζ + 1) (r - 1) +
              P.sumNAntiIcc (r - 1 + 1) (η - 1) : ℕ) : ℤ) at hcondR
          rw [hτ_r1, ← NCount_def, show r - 1 + 1 = r by omega] at hcondR
          exact hcondR
        have : ((∑ i, (zHat P ζ δ).xAnti i : ℕ) : ℤ) ≤ ∑ i, (traj t).xAnti i := by
          dsimp [Kz] at hcondR'; omega
        exact_mod_cast this

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then all coordinator
types $1, \dots, \zeta'$ remain at $n'_j$ for all $t \ge 0$. -/
theorem lem7 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) :
    ∀ t (j : Fin P.b'), j.val < zetaCoordBench P ζ δ → (traj t).xCoord j = P.nCoord j := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => exact ((mem_ISet_iff P _ _ _ _ _).mp h0).1.2.2.1
    | succ s =>
      intro j hj
      have hζ'_le : zetaCoordBench P ζ δ ≤ P.b' := benchD_le (zTilde P ζ δ)
      have hD_s : zetaCoordBench P ζ δ ≤ benchD (traj s) :=
        (le_benchD_iff (traj s) hζ'_le).mpr (ih s (Nat.lt_succ_self s))
      have hcoord_ge : ∑ l, (zTilde P ζ δ).xCoord l ≤ ∑ l, (traj s).xCoord l := by
        rw [zTilde_sum_xCoord]
        exact sumNCoordLt_le_sum_of_benchD hD_s
      have hanti_ge : ∑ i, (zTilde P ζ δ).xAnti i ≤ ∑ i, (traj s).xAnti i := by
        rw [zTilde_xAnti]
        exact lem12 hpsi htraj h0 s
      have hnum_ge : (zTilde P ζ δ).numA ≤ (traj s).numA := by
        rw [State.numA_def, State.numA_def]
        exact Nat.add_le_add hanti_ge hcoord_ge
      have hpos : 0 < benchD (coordLTR (zHat P ζ δ)) := by
        rw [← zTilde_def, ← zetaCoordBench_def]; omega
      have hstr := (coordLTR_structure (zHat P ζ δ)).2.2.2 hpos
      have hτ_le : P.tauCoord j ≤
          P.tauCoord ⟨benchD (coordLTR (zHat P ζ δ)) - 1, by
            have := benchD_le (coordLTR (zHat P ζ δ)); omega⟩ :=
        tauCoord_le_of_le (by dsimp; rw [← zTilde_def, ← zetaCoordBench_def]; omega)
      have hcast : ((coordLTR (zHat P ζ δ)).numA : ℝ) ≤ ((traj s).numA : ℝ) := by
        rw [← zTilde_def]; exact_mod_cast hnum_ge
      exact isStep_xCoord_eq_nCoord_of_ge (htraj s) (ih s (Nat.lt_succ_self s) j hj) (by linarith)

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then condition
$(\mathfrak{L})$ holds for every wandering anticoordinator index
$i \in \{\zeta + 1, \dots, \eta - 1\}$ and all $t \ge 0$. -/
theorem lem13 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) :
    ∀ t i, ζ + 1 ≤ i → i ≤ etaBench P ζ δ - 1 →
      condL P ζ (etaBench P ζ δ) (zetaCoordBench P ζ δ) (traj t) i := by
  set η := etaBench P ζ δ
  set ζ' := zetaCoordBench P ζ δ
  have hη_le_succ : η ≤ P.b + 1 := etaBench_le_succ_b P ζ δ
  have hζ'_le : ζ' ≤ P.b' := benchD_le (zTilde P ζ δ)
  intro t
  induction t with
  | zero =>
    intro i hi1 hi2
    exact (((mem_ISet_iff P _ _ _ _ _).mp h0).2 i hi1 hi2).1
  | succ t ih =>
    intro i hi1 hi2
    have iht := ih i hi1 hi2
    change ((P.sumNCoordLt ζ' + P.sumNAntiLt ζ + sumXAntiIcc (traj t) i (η - 1) : ℕ) : ℤ) ≤
      ⌊P.tauAntiExt i⌋ + 1 at iht
    change ((P.sumNCoordLt ζ' + P.sumNAntiLt ζ +
      sumXAntiIcc (traj (t + 1)) i (η - 1) : ℕ) : ℤ) ≤ ⌊P.tauAntiExt i⌋ + 1
    by_cases hle : sumXAntiIcc (traj (t + 1)) i (η - 1) ≤ sumXAntiIcc (traj t) i (η - 1)
    · omega
    · obtain ⟨r, hr1, hr2, hsum_eq, hnum_τ⟩ := isStep_sumXAntiIcc_gt (htraj t) (not_le.mp hle)
      have hi_lt_b : i - 1 < P.b := by omega
      have hτ_i : P.tauAntiExt i = P.tauAnti ⟨i - 1, hi_lt_b⟩ := by
        have h := P.tauAntiExt_succ ⟨i - 1, hi_lt_b⟩
        rwa [show i - 1 + 1 = i by omega] at h
      have hτ_le : P.tauAnti r ≤ P.tauAntiExt i := by
        rw [hτ_i]; exact tauAnti_le_of_le (by dsimp; omega)
      have hfl_t : ((traj t).numA : ℤ) ≤ ⌊P.tauAntiExt i⌋ :=
        Int.le_floor.mpr (by rw [Int.cast_natCast]; linarith)
      have hcoord_ge : P.sumNCoordLt ζ' ≤ ∑ j, (traj t).xCoord j :=
        sumNCoordLt_le_sum_of_benchD ((le_benchD_iff (traj t) hζ'_le).mpr (lem7 hpsi htraj h0 t))
      have hanti_ge : P.sumNAntiLt ζ + sumXAntiIcc (traj t) i (η - 1) ≤ ∑ k, (traj t).xAnti k := by
        change (∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), P.nAnti k) +
          (∑ k ∈ Finset.univ.filter
            (fun k : Fin P.b ↦ i ≤ k.val + 1 ∧ k.val + 1 ≤ η - 1), (traj t).xAnti k) ≤ _
        have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), P.nAnti k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), (traj t).xAnti k :=
          Finset.sum_congr rfl fun k hk ↦
            (lem1 hpsi htraj h0 t k (Finset.mem_filter.mp hk).2).symm
        rw [hs1, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ a b ↦ by omega)]
        exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
      have ht_num := State.numA_def (traj t)
      omega

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then condition
$(\mathfrak{R})$ holds for every wandering anticoordinator index
$i \in \{\zeta + 1, \dots, \eta - 1\}$ and all $t \ge 0$. -/
theorem lem14 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) :
    ∀ t i, ζ + 1 ≤ i → i ≤ etaBench P ζ δ - 1 →
      condR P ζ (etaBench P ζ δ) (etaCoordBench P ζ δ) (traj t) i := by
  set η := etaBench P ζ δ
  set η' := etaCoordBench P ζ δ
  have hη_le_succ : η ≤ P.b + 1 := etaBench_le_succ_b P ζ δ
  have hη'1 : 1 ≤ η' := by have := delta_lt_etaCoordBench hpsi; omega
  have hη'b : η' ≤ P.b' + 1 := etaCoordBench_le_succ_b' P ζ δ
  intro t
  induction t with
  | zero =>
    intro i hi1 hi2
    exact (((mem_ISet_iff P _ _ _ _ _).mp h0).2 i hi1 hi2).2
  | succ t ih =>
    intro i hi1 hi2
    have iht := ih i hi1 hi2
    change ⌊P.tauAntiExt i⌋ + 1 ≤ ((P.sumNCoordLt (η' - 1) + P.sumNAntiLt ζ +
      sumXAntiIcc (traj t) (ζ + 1) i + P.sumNAntiIcc (i + 1) (η - 1) : ℕ) : ℤ) at iht
    change ⌊P.tauAntiExt i⌋ + 1 ≤ ((P.sumNCoordLt (η' - 1) + P.sumNAntiLt ζ +
      sumXAntiIcc (traj (t + 1)) (ζ + 1) i + P.sumNAntiIcc (i + 1) (η - 1) : ℕ) : ℤ)
    by_cases hge : sumXAntiIcc (traj t) (ζ + 1) i ≤ sumXAntiIcc (traj (t + 1)) (ζ + 1) i
    · omega
    · obtain ⟨r, hr1, hr2, hsum_eq, hnum_τ⟩ := isStep_sumXAntiIcc_lt (htraj t) (not_le.mp hge)
      have hi_lt_b : i - 1 < P.b := by omega
      have hτ_i : P.tauAntiExt i = P.tauAnti ⟨i - 1, hi_lt_b⟩ := by
        have h := P.tauAntiExt_succ ⟨i - 1, hi_lt_b⟩
        rwa [show i - 1 + 1 = i by omega] at h
      have hτ_le : P.tauAntiExt i ≤ P.tauAnti r := by
        rw [hτ_i]; exact tauAnti_le_of_le (by dsimp; omega)
      have hfl_t : ⌊P.tauAntiExt i⌋ + 2 ≤ ((traj t).numA : ℤ) := by
        have hlt_fl : ⌊P.tauAntiExt i⌋ < ((traj t).numA : ℤ) - 1 :=
          Int.floor_lt.mpr (by push_cast; linarith)
        omega
      have hcoord_le : ∑ j, (traj t).xCoord j ≤ P.sumNCoordLt (η' - 1) :=
        sum_xCoord_le_sumNCoordLt_of_benchC
          ((benchC_le_iff (traj t) hη'1 hη'b).mpr (lem10 hpsi htraj h0 t))
      have hanti_le : ∑ k, (traj t).xAnti k ≤ P.sumNAntiLt ζ +
          sumXAntiIcc (traj t) (ζ + 1) i + P.sumNAntiIcc (i + 1) (η - 1) := by
        change _ ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), P.nAnti k) +
          (∑ k ∈ Finset.univ.filter
            (fun k : Fin P.b ↦ ζ + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ i), (traj t).xAnti k) +
          ∑ k ∈ Finset.univ.filter
            (fun k : Fin P.b ↦ i + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ η - 1), P.nAnti k
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk1 : k.val < ζ
        · simp [hk1, show ¬ ζ + 1 ≤ k.val + 1 by omega, show ¬ i + 1 ≤ k.val + 1 by omega,
            (traj t).hxAnti k]
        · by_cases hk2 : k.val + 1 ≤ i
          · simp [hk1, show ζ + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ i from ⟨by omega, hk2⟩,
              show ¬ i + 1 ≤ k.val + 1 by omega]
          · by_cases hk3 : k.val + 1 ≤ η - 1
            · simp [hk1, hk2, show i + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ η - 1 from ⟨by omega, hk3⟩,
                (traj t).hxAnti k]
            · simp [hk1, hk2, hk3, lem11 hpsi htraj h0 t k (by omega)]
      have ht_num := State.numA_def (traj t)
      omega

/-- Theorem 1: for every acceptable pair $(\zeta, \delta) \in \Psi$, the set
$\mathcal{I}_{\zeta,\delta}$ is positively invariant under the asynchronous population dynamics. -/
theorem th1 (hpsi : (ζ, δ) ∈ PsiSet P) : IsPosInvariant (ISetPsi P ζ δ) := by
  rw [isPosInvariant_iff_trajectory]
  intro traj htraj h0 t
  rw [mem_ISetPsi_iff, mem_ISet_iff]
  exact ⟨⟨lem1 hpsi htraj h0 t, lem11 hpsi htraj h0 t, lem7 hpsi htraj h0 t,
    lem10 hpsi htraj h0 t⟩,
    fun i hi1 hi2 ↦ ⟨lem13 hpsi htraj h0 t i hi1 hi2, lem14 hpsi htraj h0 t i hi1 hi2⟩⟩

/-! ### Subsection 4.4: Bounds on the Total Number of $\mathtt{A}$-Players -/

/-- Corollary: if $(\zeta, \delta) \in \Psi$ and
$\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$, then for all $t \ge 0$,
$\max\{\lceil \tau'_{\zeta'} \rceil + 1, \lfloor \tau_\eta \rfloor + 1\} \le A(\mathbf{x}(t)) \le
\min\{\lceil \tau'_{\eta'} \rceil - 1, \lfloor \tau_\zeta \rfloor + 1\}$. -/
theorem cor_exremumNumberOfAPlayers (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P}
    (htraj : IsTrajectory traj) (h0 : traj 0 ∈ ISetPsi P ζ δ) (t : ℕ) :
    max (⌈P.tauCoordExt (zetaCoordBench P ζ δ)⌉ + 1)
        (⌊P.tauAntiExt (etaBench P ζ δ)⌋ + 1) ≤ ((traj t).numA : ℤ) ∧
      ((traj t).numA : ℤ) ≤
        min (⌈P.tauCoordExt (etaCoordBench P ζ δ)⌉ - 1) (⌊P.tauAntiExt ζ⌋ + 1) := by
  have hlo1 : ⌈P.tauCoordExt (zetaCoordBench P ζ δ)⌉ + 1 ≤ ((traj t).numA : ℤ) := by
    rcases eq_or_lt_of_le (Nat.zero_le (zetaCoordBench P ζ δ)) with hz0 | hpos
    · rw [← hz0, P.tauCoordExt_zero]
      have hceil : ⌈(-2 : ℝ)⌉ = -2 := by exact_mod_cast Int.ceil_intCast (-2)
      rw [hceil]; omega
    · have hζ'_le : zetaCoordBench P ζ δ ≤ P.b' := benchD_le (zTilde P ζ δ)
      have hD_t : zetaCoordBench P ζ δ ≤ benchD (traj t) :=
        (le_benchD_iff (traj t) hζ'_le).mpr (lem7 hpsi htraj h0 t)
      have hzt_le : (zTilde P ζ δ).numA ≤ (traj t).numA := by
        rw [State.numA_def, State.numA_def, zTilde_xAnti, zTilde_sum_xCoord]
        exact Nat.add_le_add (lem12 hpsi htraj h0 t) (sumNCoordLt_le_sum_of_benchD hD_t)
      have hpos' : 0 < benchD (coordLTR (zHat P ζ δ)) := by
        rw [← zTilde_def, ← zetaCoordBench_def]; exact hpos
      have hstr := (coordLTR_structure (zHat P ζ δ)).2.2.2 hpos'
      let jζ' : Fin P.b' := ⟨zetaCoordBench P ζ δ - 1, by omega⟩
      have hfin : (⟨benchD (coordLTR (zHat P ζ δ)) - 1, by
          have := benchD_le (coordLTR (zHat P ζ δ)); omega⟩ : Fin P.b') = jζ' :=
        Fin.ext (by dsimp [jζ']; rw [← zTilde_def, ← zetaCoordBench_def])
      rw [hfin] at hstr
      have hτ_eq : P.tauCoordExt (zetaCoordBench P ζ δ) = P.tauCoord jζ' := by
        have h := P.tauCoordExt_succ jζ'
        rwa [show jζ'.val + 1 = zetaCoordBench P ζ δ by dsimp [jζ']; omega] at h
      have hcast : ((coordLTR (zHat P ζ δ)).numA : ℝ) ≤ ((traj t).numA : ℝ) := by
        rw [← zTilde_def]; exact_mod_cast hzt_le
      have hge1 : 1 ≤ (traj t).numA := by
        have h0_τ := (P.tauCoord_mem_Icc jζ').1
        have : (1 : ℝ) ≤ ((traj t).numA : ℝ) := by linarith
        exact_mod_cast this
      have hceil : ⌈P.tauCoordExt (zetaCoordBench P ζ δ)⌉ ≤ (((traj t).numA - 1 : ℕ) : ℤ) :=
        Int.ceil_le.mpr (by rw [Int.cast_natCast, Nat.cast_sub hge1, Nat.cast_one, hτ_eq]; linarith)
      omega
  have hlo2 : ⌊P.tauAntiExt (etaBench P ζ δ)⌋ + 1 ≤ ((traj t).numA : ℤ) := by
    have hA_t := zeta_le_benchA_traj hpsi htraj h0 t
    have hD_t := lem15 hpsi htraj h0 (fun s _ ↦ zeta_le_benchA_traj hpsi htraj h0 s) t le_rfl
    have hnum_ge : (ySeed P ζ δ).numA ≤ (traj t).numA := by
      rw [ySeed_numA, State.numA_def]
      exact Nat.add_le_add (sumNAntiLt_le_sum_of_benchA hA_t) (sumNCoordLt_le_sum_of_benchD hD_t)
    have hcast : ((ySeed P ζ δ).numA : ℝ) ≤ ((traj t).numA : ℝ) := by exact_mod_cast hnum_ge
    have hlt_fl : ⌊P.tauAntiExt (etaBench P ζ δ)⌋ < ((traj t).numA : ℤ) :=
      Int.floor_lt.mpr (lt_of_lt_of_le (tauAntiExt_etaBench_lt_ySeed_numA hpsi) hcast)
    omega
  have hnum_le_yt : (traj t).numA ≤ (yTilde P ζ δ).numA :=
    lem9 hpsi htraj h0 (fun s _ ↦ zeta_le_benchA_traj hpsi htraj h0 s) t le_rfl
  have hcast_yt : ((traj t).numA : ℝ) ≤ ((yTilde P ζ δ).numA : ℝ) :=
    by exact_mod_cast hnum_le_yt
  have hhi1 : ((traj t).numA : ℤ) ≤ ⌈P.tauCoordExt (etaCoordBench P ζ δ)⌉ - 1 := by
    have hlt_ceil : ((traj t).numA : ℤ) < ⌈P.tauCoordExt (etaCoordBench P ζ δ)⌉ :=
      Int.lt_ceil.mpr (lt_of_le_of_lt hcast_yt (yTilde_numA_lt_tauCoordExt_etaCoordBench P ζ δ))
    omega
  have hhi2 : ((traj t).numA : ℤ) ≤ ⌊P.tauAntiExt ζ⌋ + 1 := by
    have hτ0 : 0 ≤ P.tauAntiExt ζ := by
      rcases eq_or_ne ζ 0 with rfl | hζ0
      · rw [P.tauAntiExt_zero]
        have : (0 : ℝ) ≤ (P.totalPop : ℝ) := Nat.cast_nonneg _
        linarith
      · have hζ_b : ζ ≤ P.b := hpsi.1
        have h := P.tauAntiExt_succ ⟨ζ - 1, by omega⟩
        rw [show ζ - 1 + 1 = ζ by omega] at h
        rw [h]; exact (P.tauAnti_mem_Icc ⟨ζ - 1, by omega⟩).1
    exact nat_cast_le_floor_add_one hτ0 (le_trans hcast_yt hpsi.2.2.2)
  exact ⟨max_le hlo1 hlo2, le_min hhi1 hhi2⟩

end InvarianceProofs

end Papers.arxiv_2202_00223
