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

public import Papers.arxiv_2202_00223.StabilityDefs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance Threshold Bounds and Stability Necessity

This module formalizes the positive-invariance threshold bounds and the necessity direction of the
stability characterization in Section 6 of `arXiv:2202.00223v2`
(`arXiv:2202.00223`), proved under standard Lean axioms.

## Main declarations

* `tauAntiExt_lt_numA_of_isPosInvariant`, `floor_tauAntiExt_add_one_le_numA_of_isPosInvariant`,
  `numA_le_tauAntiExt_add_one_of_isPosInvariant`,
  `numA_le_floor_tauAntiExt_add_one_of_isPosInvariant`,
  `tauCoordExt_add_one_le_numA_of_isPosInvariant`,
  `ceil_tauCoordExt_add_one_le_numA_of_isPosInvariant`,
  `numA_lt_tauCoordExt_of_isPosInvariant`,
  `numA_le_ceil_tauCoordExt_sub_one_of_isPosInvariant`:
  total $\mathtt{A}$-player bounds under positive invariance of $\mathcal{I}_{p,q,q',p'}$.
* `LSet_inter_Ioc_wA_eq_empty`, `RSet_inter_Ico_vB_eq_empty`:
  unconditional benchmark disjointness identities on $\mathcal{X}_{p,q,q',p'}$.
* `th_stability_necessity`: necessity direction of the stability characterization for
  $\mathcal{I}_{p,q,q',p'}$.

## Source correspondence

* Section 6, positive-invariance bounds and necessity direction of
  `Proposition \ref{th_stability}`: `tauAntiExt_lt_numA_of_isPosInvariant`,
  `numA_le_tauAntiExt_add_one_of_isPosInvariant`,
  `tauCoordExt_add_one_le_numA_of_isPosInvariant`,
  `numA_lt_tauCoordExt_of_isPosInvariant`, `th_stability_necessity`.

## Formalization Notes

* Condition (4) of `Proposition \ref{th_stability}` in `arXiv:2202.00223v2` omits the boundary
  configuration $p = 0, p' = 1, q = b + 1, n'_1 = 1, A(\mathbf{z}) = 1$ with
  $\mathcal{L}(\mathbf{z}) = \emptyset$; `th_stability_necessity` records the sharp necessary
  disjunction.
-/

public section

namespace Papers.arxiv_2202_00223

section StepHelpers

variable {P : Population}

private lemma isStep_addAnti_of_le (x : State P) (i : Fin P.b) (hx : x.xAnti i < P.nAnti i)
    (ht : (x.numA : ℝ) ≤ P.tauAnti i) : IsStep x (x.addAnti i hx) :=
  ⟨⟨.anti i, .B⟩, hx, by
    change (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then x.addAnti i hx else x) =
      x.addAnti i hx
    simp [((lem_updateRule x).2.1 i).2.mpr ht]⟩

private lemma isStep_subAnti_of_lt (x : State P) (i : Fin P.b) (hx : 0 < x.xAnti i)
    (ht : P.tauAnti i + 1 < (x.numA : ℝ)) : IsStep x (x.subAnti i hx) :=
  ⟨⟨.anti i, .A⟩, hx, by
    change (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i hx else x) =
      x.subAnti i hx
    simp [((lem_updateRule x).1 i hx).2.mpr ht]⟩

private lemma isStep_addCoord_of_le (x : State P) (j : Fin P.b') (hx : x.xCoord j < P.nCoord j)
    (ht : P.tauCoord j ≤ (x.numA : ℝ)) : IsStep x (x.addCoord j hx) :=
  ⟨⟨.coord j, .B⟩, hx, by
    change (if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then x.addCoord j hx else x) =
      x.addCoord j hx
    simp [((lem_updateRule x).2.2.2 j).1.mpr ht]⟩

private lemma isStep_subCoord_of_lt (x : State P) (j : Fin P.b') (hx : 0 < x.xCoord j)
    (ht : (x.numA : ℝ) < P.tauCoord j + 1) : IsStep x (x.subCoord j hx) :=
  ⟨⟨.coord j, .A⟩, hx, by
    change (if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B then x.subCoord j hx else x) =
      x.subCoord j hx
    simp [((lem_updateRule x).2.2.1 j hx).2.mpr ht]⟩

/-- Case decomposition of a single asynchronous transition `IsStep x y` into either a self-loop or
a threshold-triggered increment or decrement in one anticoordinator or coordinator type. -/
theorem isStep_cases {x y : State P} (h : IsStep x y) :
    y = x ∨
    (∃ (i : Fin P.b) (hi : 0 < x.xAnti i),
      P.tauAnti i + 1 < (x.numA : ℝ) ∧ y = x.subAnti i hi) ∨
    (∃ (i : Fin P.b) (hi : x.xAnti i < P.nAnti i),
      (x.numA : ℝ) ≤ P.tauAnti i ∧ y = x.addAnti i hi) ∨
    (∃ (j : Fin P.b') (hj : 0 < x.xCoord j),
      (x.numA : ℝ) < P.tauCoord j + 1 ∧ y = x.subCoord j hj) ∨
    (∃ (j : Fin P.b') (hj : x.xCoord j < P.nCoord j),
      P.tauCoord j ≤ (x.numA : ℝ) ∧ y = x.addCoord j hj) := by
  rcases h with ⟨⟨k, c⟩, ha, hy⟩
  cases k with
  | anti i =>
    cases c
    · change (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i ha else x) = y at hy
      split_ifs at hy with hn
      · exact Or.inr (Or.inl ⟨i, ha, ((lem_updateRule x).1 i ha).2.mp hn, hy.symm⟩)
      · exact Or.inl hy.symm
    · change (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then x.addAnti i ha else x) = y at hy
      split_ifs at hy with hn
      · exact Or.inr (Or.inr (Or.inl ⟨i, ha, ((lem_updateRule x).2.1 i).2.mp hn, hy.symm⟩))
      · exact Or.inl hy.symm
  | coord j =>
    cases c
    · change (if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B then x.subCoord j ha else x) = y
        at hy
      split_ifs at hy with hn
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨j, ha, ((lem_updateRule x).2.2.1 j ha).2.mp hn, hy.symm⟩)))
      · exact Or.inl hy.symm
    · change (if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then x.addCoord j ha else x) = y
        at hy
      split_ifs at hy with hn
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨j, ha, ((lem_updateRule x).2.2.2 j).1.mp hn, hy.symm⟩)))
      · exact Or.inl hy.symm

end StepHelpers

section InvarianceBounds

variable {P : Population}

private lemma tauAntiExt_eq_of_pos_le {k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ P.b) :
    P.tauAntiExt k = P.tauAnti ⟨k - 1, by omega⟩ := by
  simpa [show k - 1 + 1 = k by omega] using P.tauAntiExt_succ ⟨k - 1, by omega⟩

private lemma tauCoordExt_eq_of_pos_le {k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ P.b') :
    P.tauCoordExt k = P.tauCoord ⟨k - 1, by omega⟩ := by
  simpa [show k - 1 + 1 = k by omega] using P.tauCoordExt_succ ⟨k - 1, by omega⟩

/-- Monotonicity bound $\tau_p \le \tau_i$ for 0-based anticoordinator index `i.val < p` when
`p ≤ P.b`. -/
theorem tauAntiExt_le_of_lt (p : ℕ) (hpb : p ≤ P.b) (i : Fin P.b) (hi : i.val < p) :
    P.tauAntiExt p ≤ P.tauAnti i := by
  rw [tauAntiExt_eq_of_pos_le (by omega) hpb]
  exact P.tauAnti_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))

/-- Monotonicity bound $\tau_i \le \tau_q$ for 0-based anticoordinator index `q ≤ i.val + 1` when
`1 ≤ q`. -/
theorem tauAnti_le_of_ge (q : ℕ) (hq1 : 1 ≤ q) (i : Fin P.b) (hq : q ≤ i.val + 1) :
    P.tauAnti i ≤ P.tauAntiExt q := by
  rw [tauAntiExt_eq_of_pos_le hq1 (by omega)]
  exact P.tauAnti_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))

/-- Monotonicity bound $\tau'_j \le \tau'_{p'}$ for 0-based coordinator index `j.val < p'` when
`p' ≤ P.b'`. -/
theorem tauCoord_le_of_lt (p' : ℕ) (hp'b : p' ≤ P.b') (j : Fin P.b') (hj : j.val < p') :
    P.tauCoord j ≤ P.tauCoordExt p' := by
  rw [tauCoordExt_eq_of_pos_le (by omega) hp'b]
  exact P.tauCoord_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))

/-- Monotonicity bound $\tau'_{q'} \le \tau'_j$ for 0-based coordinator index `q' ≤ j.val + 1` when
`1 ≤ q'`. -/
theorem tauCoordExt_le_of_ge (q' : ℕ) (hq'1 : 1 ≤ q') (j : Fin P.b') (hq' : q' ≤ j.val + 1) :
    P.tauCoordExt q' ≤ P.tauCoord j := by
  rw [tauCoordExt_eq_of_pos_le hq'1 (by omega)]
  exact P.tauCoord_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))

/-- Under `IsPosInvariant (ISet P p q q' p')`, every state `z ∈ ISet P p q q' p'` satisfies
$\tau_q < A(\mathbf{z})$ (including the boundary case $q = b + 1$ where $\tau_{b+1} = -2$). -/
theorem tauAntiExt_lt_numA_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : P.tauAntiExt q < (z.numA : ℝ) := by
  by_cases hq : q ≤ P.b
  · let iq : Fin P.b := ⟨q - 1, by rcases hquad with ⟨_, _, hqb, _⟩; omega⟩
    rw [tauAntiExt_eq_of_pos_le (by rcases hquad with ⟨_, hpq, _⟩; omega) hq]
    have hzx0 := hz.1.2.1 iq (by dsimp [iq]; omega)
    have hv : z.xAnti iq < P.nAnti iq := by rw [hzx0]; exact P.hnAnti iq
    by_contra hle; rw [not_lt] at hle
    have hy0 := (hinv hz (isStep_addAnti_of_le z iq hv hle)).1.2.1 iq (by dsimp [iq]; omega)
    rw [State.addAnti_xAnti_same, hzx0] at hy0; omega
  · rw [P.tauAntiExt_of_gt (by omega)]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ z.numA)]

/-- Integer floor form of `tauAntiExt_lt_numA_of_isPosInvariant`. -/
theorem floor_tauAntiExt_add_one_le_numA_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : ⌊P.tauAntiExt q⌋ + 1 ≤ (z.numA : ℤ) := by
  have := Int.floor_lt.mpr (by exact_mod_cast tauAntiExt_lt_numA_of_isPosInvariant hquad hinv hz)
  omega

/-- Under `IsPosInvariant (ISet P p q q' p')`, every state `z ∈ ISet P p q q' p'` satisfies
$A(\mathbf{z}) \le \tau_p + 1$ (including $p = 0$ where $\tau_0 = n$). -/
theorem numA_le_tauAntiExt_add_one_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : (z.numA : ℝ) ≤ P.tauAntiExt p + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · rw [P.tauAntiExt_zero]
    linarith [(by exact_mod_cast z.numA_le_totalPop : (z.numA : ℝ) ≤ P.totalPop)]
  · let ip : Fin P.b := ⟨p - 1, by have := hquad.1; omega⟩
    rw [tauAntiExt_eq_of_pos_le hppos hquad.1]
    have hzxn := hz.1.1 ip (by dsimp [ip]; omega)
    have hv : 0 < z.xAnti ip := by rw [hzxn]; exact P.hnAnti ip
    by_contra hlt; rw [not_le] at hlt
    have hyn := (hinv hz (isStep_subAnti_of_lt z ip hv hlt)).1.1 ip (by dsimp [ip]; omega)
    rw [State.subAnti_xAnti_same, hzxn] at hyn; have := P.hnAnti ip; omega

/-- Integer floor form of `numA_le_tauAntiExt_add_one_of_isPosInvariant`. -/
theorem numA_le_floor_tauAntiExt_add_one_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : (z.numA : ℤ) ≤ ⌊P.tauAntiExt p⌋ + 1 := by
  have hfl : (z.numA : ℤ) - 1 ≤ ⌊P.tauAntiExt p⌋ := Int.le_floor.mpr (by
    push_cast; linarith [numA_le_tauAntiExt_add_one_of_isPosInvariant hquad hinv hz])
  omega

/-- Under `IsPosInvariant (ISet P p q q' p')`, every state `z ∈ ISet P p q q' p'` satisfies
$\tau'_{p'} + 1 \le A(\mathbf{z})$ (including $p' = 0$ where $\tau'_0 = -2$). -/
theorem tauCoordExt_add_one_le_numA_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : P.tauCoordExt p' + 1 ≤ (z.numA : ℝ) := by
  rcases Nat.eq_zero_or_pos p' with rfl | hp'pos
  · rw [P.tauCoordExt_zero]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ z.numA)]
  · let jp' : Fin P.b' := ⟨p' - 1, by rcases hquad with ⟨_, _, _, hp'b, _⟩; omega⟩
    rw [tauCoordExt_eq_of_pos_le hp'pos hquad.2.2.2.1]
    have hzxn := hz.1.2.2.1 jp' (by dsimp [jp']; omega)
    have hv : 0 < z.xCoord jp' := by rw [hzxn]; exact P.hnCoord jp'
    by_contra hlt; rw [not_le] at hlt
    have hyn := (hinv hz (isStep_subCoord_of_lt z jp' hv hlt)).1.2.2.1 jp' (by dsimp [jp']; omega)
    rw [State.subCoord_xCoord_same, hzxn] at hyn; have := P.hnCoord jp'; omega

/-- Integer ceiling form of `tauCoordExt_add_one_le_numA_of_isPosInvariant`. -/
theorem ceil_tauCoordExt_add_one_le_numA_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : ⌈P.tauCoordExt p'⌉ + 1 ≤ (z.numA : ℤ) := by
  have hcl : ⌈P.tauCoordExt p'⌉ ≤ (z.numA : ℤ) - 1 := Int.ceil_le.mpr (by
    push_cast; linarith [tauCoordExt_add_one_le_numA_of_isPosInvariant hquad hinv hz])
  omega

/-- Under `IsPosInvariant (ISet P p q q' p')`, every state `z ∈ ISet P p q q' p'` satisfies
$A(\mathbf{z}) < \tau'_{q'}$ (including $q' = b' + 1$ where $\tau'_{b'+1} = n + 2$). -/
theorem numA_lt_tauCoordExt_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : (z.numA : ℝ) < P.tauCoordExt q' := by
  by_cases hq' : q' ≤ P.b'
  · let jq' : Fin P.b' := ⟨q' - 1, by rcases hquad with ⟨_, _, _, _, hp'q', _⟩; omega⟩
    rw [tauCoordExt_eq_of_pos_le (by rcases hquad with ⟨_, _, _, _, hp'q', _⟩; omega) hq']
    have hzx0 := hz.1.2.2.2 jq' (by dsimp [jq']; omega)
    have hv : z.xCoord jq' < P.nCoord jq' := by rw [hzx0]; exact P.hnCoord jq'
    by_contra hle; rw [not_lt] at hle
    have hy0 := (hinv hz (isStep_addCoord_of_le z jq' hv hle)).1.2.2.2 jq' (by dsimp [jq']; omega)
    rw [State.addCoord_xCoord_same, hzx0] at hy0; omega
  · rw [P.tauCoordExt_of_gt (by omega)]
    linarith [(by exact_mod_cast z.numA_le_totalPop : (z.numA : ℝ) ≤ P.totalPop)]

/-- Integer ceiling form of `numA_lt_tauCoordExt_of_isPosInvariant`. -/
theorem numA_le_ceil_tauCoordExt_sub_one_of_isPosInvariant {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') : (z.numA : ℤ) ≤ ⌈P.tauCoordExt q'⌉ - 1 := by
  have := Int.lt_ceil.mpr (by exact_mod_cast numA_lt_tauCoordExt_of_isPosInvariant hquad hinv hz)
  omega

end InvarianceBounds

section StabilityHelpers

variable {P : Population}

/-- Unconditional disjointness $\mathcal{L}(\mathbf{z}) \cap (p, w^{\mathtt{A}}(\mathbf{z})] =
\emptyset$ for $\mathbf{z} \in \mathcal{X}_{p,q,q',p'}$. -/
theorem LSet_inter_Ioc_wA_eq_empty {p q q' p' : ℕ} (hquad : IsQuadruple P p q q' p')
    {z : State P} (hz : z ∈ XSet P p q q' p') :
    LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (LSet_disjoint_wA hquad hz)

/-- Unconditional disjointness $\mathcal{R}(\mathbf{z}) \cap [v^{\mathtt{B}}(\mathbf{z}), q) =
\emptyset$ for $\mathbf{z} \in \mathcal{X}_{p,q,q',p'}$. -/
theorem RSet_inter_Ico_vB_eq_empty {p q q' p' : ℕ} (hquad : IsQuadruple P p q q' p')
    {z : State P} (hz : z ∈ XSet P p q q' p') :
    RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (RSet_disjoint_vB hquad hz)

private lemma inter_Ioc_eq_empty_iff {p u : ℕ} {S : Finset ℕ} :
    S ∩ Finset.Ioc p u = ∅ ↔ ∀ i ∈ S, ¬ (p < i ∧ i ≤ u) := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [Finset.mem_inter, Finset.mem_Ioc, not_and]

private lemma inter_Ico_eq_empty_iff {u q : ℕ} {S : Finset ℕ} :
    S ∩ Finset.Ico u q = ∅ ↔ ∀ i ∈ S, ¬ (u ≤ i ∧ i < q) := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [Finset.mem_inter, Finset.mem_Ico, not_and]

/-- Two states agreeing on all coordinator counts and all anticoordinator counts except `s`, where
they differ by `1`, have $L^1$ distance `1`. -/
theorem l1Dist_eq_one_of_anti_diff {x y : State P} (s : Fin P.b)
    (hC : ∀ j, x.xCoord j = y.xCoord j) (hA : ∀ i ≠ s, x.xAnti i = y.xAnti i)
    (hs : Int.natAbs ((x.xAnti s : ℤ) - y.xAnti s) = 1) : l1Dist x y = 1 := by
  rw [l1Dist_def, ← Finset.add_sum_erase Finset.univ
    (fun i : Fin P.b ↦ Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i)) (Finset.mem_univ s)]
  have h0 : ∑ i ∈ Finset.univ.erase s, Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hA i (Finset.ne_of_mem_erase hi)]; simp
  have h1 : ∑ j : Fin P.b', Int.natAbs ((x.xCoord j : ℤ) - y.xCoord j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hC j]; simp
  omega

/-- Two states agreeing on all anticoordinator counts and all coordinator counts except `s`, where
they differ by `1`, have $L^1$ distance `1`. -/
theorem l1Dist_eq_one_of_coord_diff {x y : State P} (s : Fin P.b')
    (hA : ∀ i, x.xAnti i = y.xAnti i) (hC : ∀ j ≠ s, x.xCoord j = y.xCoord j)
    (hs : Int.natAbs ((x.xCoord s : ℤ) - y.xCoord s) = 1) : l1Dist x y = 1 := by
  rw [l1Dist_def, ← Finset.add_sum_erase Finset.univ
    (fun j : Fin P.b' ↦ Int.natAbs ((x.xCoord j : ℤ) - y.xCoord j)) (Finset.mem_univ s)]
  have h0 : ∑ i : Fin P.b, Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hA i]; simp
  have h1 : ∑ j ∈ Finset.univ.erase s, Int.natAbs ((x.xCoord j : ℤ) - y.xCoord j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hC j (Finset.ne_of_mem_erase hj)]; simp
  omega

/-- Incrementing a wandering coordinator type `p' < j.val + 1 < q'` preserves membership in
`ISet P p q q' p'`. -/
theorem addCoord_mem_ISet_of_wandering {p q q' p' : ℕ} {z : State P}
    (hz : z ∈ ISet P p q q' p') (j : Fin P.b') (hp' : p' < j.val + 1) (hq' : j.val + 1 < q')
    (hj : z.xCoord j < P.nCoord j) : z.addCoord j hj ∈ ISet P p q q' p' := by
  change z.addOneCoord (j.val + 1) ⟨Nat.succ_pos _, j.isLt⟩ hj ∈ ISet P p q q' p'
  exact ⟨(addOneCoord_mem_XSet_iff hz.1 ⟨Nat.succ_pos _, j.isLt⟩ hj).mpr ⟨hp', hq'⟩, hz.2⟩

/-- Decrementing a wandering coordinator type `p' < j.val + 1 < q'` preserves membership in
`ISet P p q q' p'`. -/
theorem subCoord_mem_ISet_of_wandering {p q q' p' : ℕ} {z : State P}
    (hz : z ∈ ISet P p q q' p') (j : Fin P.b') (hp' : p' < j.val + 1) (hq' : j.val + 1 < q')
    (hj : 0 < z.xCoord j) : z.subCoord j hj ∈ ISet P p q q' p' := by
  change z.subOneCoord (j.val + 1) ⟨Nat.succ_pos _, j.isLt⟩ hj ∈ ISet P p q q' p'
  exact ⟨(subOneCoord_mem_XSet_iff hz.1 ⟨Nat.succ_pos _, j.isLt⟩ hj).mpr ⟨hp', hq'⟩, hz.2⟩

/-- Any state with a positive anticoordinator count in some type has `1 ≤ z.numA`. -/
theorem one_le_numA_of_xAnti_pos {z : State P} {i : Fin P.b} (h : 0 < z.xAnti i) :
    1 ≤ z.numA := by
  rw [State.numA_def]
  have := Finset.single_le_sum (f := z.xAnti) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega

/-- Any state with a positive coordinator count in some type has `1 ≤ z.numA`. -/
theorem one_le_numA_of_xCoord_pos {z : State P} {j : Fin P.b'} (h : 0 < z.xCoord j) :
    1 ≤ z.numA := by
  rw [State.numA_def]
  have := Finset.single_le_sum (f := z.xCoord) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega

private lemma two_le_l1Dist_of_anti_anti {y w : State P} {i1 i2 : Fin P.b} (hne : i1 ≠ i2)
    (h1 : 1 ≤ Int.natAbs ((y.xAnti i1 : ℤ) - w.xAnti i1))
    (h2 : 1 ≤ Int.natAbs ((y.xAnti i2 : ℤ) - w.xAnti i2)) : 2 ≤ l1Dist y w := by
  rw [l1Dist_def]
  have := Finset.sum_le_sum_of_subset (s := {i1, i2}) (t := Finset.univ)
    (f := fun i : Fin P.b ↦ Int.natAbs ((y.xAnti i : ℤ) - w.xAnti i)) (Finset.subset_univ _)
  rw [Finset.sum_pair hne] at this; omega

private lemma two_le_l1Dist_of_anti_coord {y w : State P} (i : Fin P.b) (j : Fin P.b')
    (h1 : 1 ≤ Int.natAbs ((y.xAnti i : ℤ) - w.xAnti i))
    (h2 : 1 ≤ Int.natAbs ((y.xCoord j : ℤ) - w.xCoord j)) : 2 ≤ l1Dist y w := by
  rw [l1Dist_def]
  have := Finset.single_le_sum (f := fun k : Fin P.b ↦ Int.natAbs ((y.xAnti k : ℤ) - w.xAnti k))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have := Finset.single_le_sum (f := fun l : Fin P.b' ↦ Int.natAbs ((y.xCoord l : ℤ) - w.xCoord l))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma two_le_l1Dist_of_coord_coord {y w : State P} {j1 j2 : Fin P.b'} (hne : j1 ≠ j2)
    (h1 : 1 ≤ Int.natAbs ((y.xCoord j1 : ℤ) - w.xCoord j1))
    (h2 : 1 ≤ Int.natAbs ((y.xCoord j2 : ℤ) - w.xCoord j2)) : 2 ≤ l1Dist y w := by
  rw [l1Dist_def]
  have := Finset.sum_le_sum_of_subset (s := {j1, j2}) (t := Finset.univ)
    (f := fun j : Fin P.b' ↦ Int.natAbs ((y.xCoord j : ℤ) - w.xCoord j)) (Finset.subset_univ _)
  rw [Finset.sum_pair hne] at this; omega

private lemma two_le_l1Dist_of_coord_two {y w : State P} (j : Fin P.b')
    (h1 : 2 ≤ Int.natAbs ((y.xCoord j : ℤ) - w.xCoord j)) : 2 ≤ l1Dist y w := by
  rw [l1Dist_def]
  have := Finset.single_le_sum (f := fun l : Fin P.b' ↦ Int.natAbs ((y.xCoord l : ℤ) - w.xCoord l))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma diff_of_anti_lt {p q q' p' : ℕ} {z w : State P} (hz : z ∈ XSet P p q q' p')
    (hw : w ∈ ISet P p q q' p') {i : Fin P.b} (hi : i.val < p) {k : ℕ}
    (hk : k = z.xAnti i - 1) : 1 ≤ Int.natAbs ((k : ℤ) - w.xAnti i) := by
  rw [hk, hw.1.1 i hi, hz.1 i hi]; have := P.hnAnti i; omega

private lemma diff_of_anti_ge {p q q' p' : ℕ} {z w : State P} (hz : z ∈ XSet P p q q' p')
    (hw : w ∈ ISet P p q q' p') {i : Fin P.b} (hi : q ≤ i.val + 1) {k : ℕ}
    (hk : k = z.xAnti i + 1) : 1 ≤ Int.natAbs ((k : ℤ) - w.xAnti i) := by
  rw [hk, hw.1.2.1 i hi, hz.2.1 i hi]; omega

private lemma diff_of_coord_lt {p q q' p' : ℕ} {z w : State P} (hz : z ∈ XSet P p q q' p')
    (hw : w ∈ ISet P p q q' p') {j : Fin P.b'} (hj : j.val < p') {k : ℕ}
    (hk : k = z.xCoord j - 1) : 1 ≤ Int.natAbs ((k : ℤ) - w.xCoord j) := by
  rw [hk, hw.1.2.2.1 j hj, hz.2.2.1 j hj]; have := P.hnCoord j; omega

private lemma diff_of_coord_ge {p q q' p' : ℕ} {z w : State P} (hz : z ∈ XSet P p q q' p')
    (hw : w ∈ ISet P p q q' p') {j : Fin P.b'} (hj : q' ≤ j.val + 1) {k : ℕ}
    (hk : k = z.xCoord j + 1) : 1 ≤ Int.natAbs ((k : ℤ) - w.xCoord j) := by
  rw [hk, hw.1.2.2.2 j hj, hz.2.2.2 j hj]; omega

private lemma not_distToSet_le_one_of_forall {y : State P} {S : Set (State P)}
    (h : ∀ w ∈ S, 2 ≤ l1Dist y w) : ¬ distToSet y S ≤ 1 := fun hd ↦ by
  obtain ⟨w, hw, _⟩ := (distToSet_le_one_iff y S).mp hd; have := h w hw; omega

private lemma tauAnti_add_one_lt_of_floor_add_two {k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ P.b)
    {n : ℕ} (hn : (n : ℤ) = ⌊P.tauAntiExt k⌋ + 2) : P.tauAnti ⟨k - 1, by omega⟩ + 1 < n := by
  rw [← tauAntiExt_eq_of_pos_le hk1 hkb]; have := Int.lt_floor_add_one (P.tauAntiExt k)
  have : (n : ℝ) = ⌊P.tauAntiExt k⌋ + 2 := (by exact_mod_cast hn); linarith

private lemma le_tauAnti_of_eq_floor {k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ P.b)
    {n : ℕ} (hn : (n : ℤ) = ⌊P.tauAntiExt k⌋) : (n : ℝ) ≤ P.tauAnti ⟨k - 1, by omega⟩ := by
  rw [← tauAntiExt_eq_of_pos_le hk1 hkb]; have := Int.floor_le (P.tauAntiExt k)
  have : (n : ℝ) = ⌊P.tauAntiExt k⌋ := (by exact_mod_cast hn); linarith

private lemma tauCoord_le_of_eq_ceil {k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ P.b')
    {n : ℕ} (hn : (n : ℤ) = ⌈P.tauCoordExt k⌉) : P.tauCoord ⟨k - 1, by omega⟩ ≤ n := by
  rw [← tauCoordExt_eq_of_pos_le hk1 hkb]; have := Int.le_ceil (P.tauCoordExt k)
  have : (n : ℝ) = ⌈P.tauCoordExt k⌉ := (by exact_mod_cast hn); linarith

private lemma lt_tauCoord_add_one_of_eq_ceil {k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ P.b')
    {n : ℕ} (hn : (n : ℤ) = ⌈P.tauCoordExt k⌉) : (n : ℝ) < P.tauCoord ⟨k - 1, by omega⟩ + 1 := by
  rw [← tauCoordExt_eq_of_pos_le hk1 hkb]; have := Int.ceil_lt_add_one (P.tauCoordExt k)
  have : (n : ℝ) = ⌈P.tauCoordExt k⌉ := (by exact_mod_cast hn); linarith

private lemma ceil_tauCoordExt_of_gt {q' : ℕ} (hgt : P.b' < q') :
    ⌈P.tauCoordExt q'⌉ = (P.totalPop : ℤ) + 2 := by
  rw [P.tauCoordExt_of_gt hgt,
    show (P.totalPop : ℝ) + 2 = ((P.totalPop + 2 : ℕ) : ℝ) by push_cast; ring, Int.ceil_natCast]
  push_cast; ring

private lemma floor_tauAntiExt_zero : ⌊P.tauAntiExt 0⌋ = (P.totalPop : ℤ) := by
  rw [P.tauAntiExt_zero, Int.floor_natCast]

private lemma distToSet_addAnti_fixed {p q q' p' : ℕ} {z : State P}
    (hz : z ∈ ISet P p q q' p') {iq : Fin P.b} (hq : q ≤ iq.val + 1)
    (hzq : z.xAnti iq < P.nAnti iq) : distToSet (z.addAnti iq hzq) (ISet P p q q' p') = 1 :=
  (distToSet_eq_one_iff _ _).mpr ⟨fun hm ↦ by
    have := hm.1.2.1 iq hq; have := hz.1.2.1 iq hq; rw [State.addAnti_xAnti_same] at *; omega,
    z, hz, by rw [l1Dist_comm]; exact l1Dist_addAnti z iq hzq⟩

private lemma distToSet_subAnti_fixed {p q q' p' : ℕ} {z : State P}
    (hz : z ∈ ISet P p q q' p') {ip : Fin P.b} (hp : ip.val < p) (hzp : 0 < z.xAnti ip) :
    distToSet (z.subAnti ip hzp) (ISet P p q q' p') = 1 :=
  (distToSet_eq_one_iff _ _).mpr ⟨fun hm ↦ by
    have := hm.1.1 ip hp; have := hz.1.1 ip hp; have := P.hnAnti ip
    rw [State.subAnti_xAnti_same] at *; omega,
    z, hz, by rw [l1Dist_comm]; exact l1Dist_subAnti z ip hzp⟩

private lemma distToSet_addCoord_fixed {p q q' p' : ℕ} {z : State P}
    (hz : z ∈ ISet P p q q' p') {jq' : Fin P.b'} (hq' : q' ≤ jq'.val + 1)
    (hzq' : z.xCoord jq' < P.nCoord jq') :
    distToSet (z.addCoord jq' hzq') (ISet P p q q' p') = 1 :=
  (distToSet_eq_one_iff _ _).mpr ⟨fun hm ↦ by
    have := hm.1.2.2.2 jq' hq'; have := hz.1.2.2.2 jq' hq'; rw [State.addCoord_xCoord_same] at *
    omega, z, hz, by rw [l1Dist_comm]; exact l1Dist_addCoord z jq' hzq'⟩

private lemma distToSet_subCoord_fixed {p q q' p' : ℕ} {z : State P}
    (hz : z ∈ ISet P p q q' p') {jp' : Fin P.b'} (hp' : jp'.val < p') (hzp' : 0 < z.xCoord jp') :
    distToSet (z.subCoord jp' hzp') (ISet P p q q' p') = 1 :=
  (distToSet_eq_one_iff _ _).mpr ⟨fun hm ↦ by
    have := hm.1.2.2.1 jp' hp'; have := hz.1.2.2.1 jp' hp'; have := P.hnCoord jp'
    rw [State.subCoord_xCoord_same] at *; omega,
    z, hz, by rw [l1Dist_comm]; exact l1Dist_subCoord z jp' hzp'⟩

end StabilityHelpers

section StabilityNecessity

variable {P : Population}

private lemma th_stability_necessity_h1 {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    (hStab : IsStable (ISet P p q q' p')) {z : State P} (hz : z ∈ ISet P p q q' p')
    (hnum : (z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1) :
    LSet P p q p' z ∩ Finset.Ioc p (benchE P p q z) = ∅ := by
  have ⟨hpb, _, _, _, _, _⟩ := hquad
  have hstep := (lem_stabilityDefinition hinv).mp hStab
  rw [inter_Ioc_eq_empty_iff]
  by_cases hEp : benchE P p q z = p
  · intro i _ hmem; omega
  · have hpE : p < benchE P p q z := lt_of_le_of_ne (benchE_ge P p q z) (Ne.symm hEp)
    set s := benchE P p q z; obtain ⟨hsq, hsb, hs⟩ := benchE_mem hpE
    set x := z.addOneAnti s (by omega) hs
    by_cases hxI : x ∈ ISet P p q q' p'
    · exact (addOneAnti_mem_ISet_iff hquad hz hpE hsq hsb hs).mp hxI
    · have hx1 : distToSet x (ISet P p q q' p') = 1 :=
        (distToSet_eq_one_iff x _).mpr ⟨hxI, z, hz, by rw [l1Dist_comm]; simp [x]⟩
      rcases hnum with hnumA | hnumC
      · have hppos : 1 ≤ p := by
          by_contra hle; have hp0 : p = 0 := by omega
          subst hp0; have := floor_tauAntiExt_zero (P := P)
          have hlex := x.numA_le_totalPop; simp only [x, State.numA_addOneAnti] at hlex; omega
        let ip : Fin P.b := ⟨p - 1, by omega⟩
        have hxp : 0 < x.xAnti ip := by
          rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp [ip]; omega),
            hz.1.1 ip (by dsimp [ip]; omega)]
          exact P.hnAnti ip
        have hxt := tauAnti_add_one_lt_of_floor_add_two hppos hpb
          (by simp only [x, State.numA_addOneAnti]; omega : (x.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 2)
        exact ((lem_stability3 hquad hz hpE hsq hs).1 p hppos le_rfl).mpr
          (hstep hx1 (isStep_subAnti_of_lt x ip hxp hxt))
      · have hq'le : q' ≤ P.b' := by
          by_contra hgt; rw [not_le] at hgt
          have := ceil_tauCoordExt_of_gt hgt; have hle := z.numA_le_totalPop; omega
        let jq' : Fin P.b' := ⟨q' - 1, by omega⟩
        have hxq' : x.xCoord jq' < P.nCoord jq' := by
          change z.xCoord jq' < P.nCoord jq'
          rw [hz.1.2.2.2 jq' (by dsimp [jq']; omega)]; exact P.hnCoord jq'
        have hxt := tauCoord_le_of_eq_ceil (by omega) hq'le
          (by simp only [x, State.numA_addOneAnti]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt q'⌉)
        exact ((lem_stability3 hquad hz hpE hsq hs).2.2.2 q' le_rfl hq'le).mpr
          (hstep hx1 (isStep_addCoord_of_le x jq' hxq' hxt))

private lemma th_stability_necessity_h2 {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    (hStab : IsStable (ISet P p q q' p')) {z : State P} (hz : z ∈ ISet P p q q' p')
    (hnum : (z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1) :
    RSet P p q q' z ∩ Finset.Ico (benchF P p q z) q = ∅ := by
  have ⟨_, _, _, hp'b, _, _⟩ := hquad
  have hstep := (lem_stabilityDefinition hinv).mp hStab
  rw [inter_Ico_eq_empty_iff]
  by_cases hFq : benchF P p q z = q
  · intro i _ hmem; omega
  · have hFq' : benchF P p q z < q := lt_of_le_of_ne (benchF_le P p q z) hFq
    set s := benchF P p q z; obtain ⟨_, hsb, hs⟩ := benchF_mem hFq'
    have hs' : 0 < z.xAnti ⟨s - 1, hsb⟩ := hs
    have hz1 := one_le_numA_of_xAnti_pos hs'; set x := z.subOneAnti s (by omega) hs'
    by_cases hxI : x ∈ ISet P p q q' p'
    · exact (subOneAnti_mem_ISet_iff hquad hz (by omega) hFq' hsb hs').mp hxI
    · have hx1 : distToSet x (ISet P p q q' p') = 1 :=
        (distToSet_eq_one_iff x _).mpr ⟨hxI, z, hz, by rw [l1Dist_comm]; simp [x]⟩
      rcases hnum with hnumA | hnumC
      · have hqle : q ≤ P.b := by
          by_contra hgt; rw [not_le] at hgt
          have hfl : ⌊P.tauAntiExt q⌋ = -2 := by rw [P.tauAntiExt_of_gt hgt]; norm_num
          omega
        let iq : Fin P.b := ⟨q - 1, by omega⟩
        have hxq : x.xAnti iq < P.nAnti iq := by
          rw [State.subOneAnti_xAnti_ne z (by omega) hs' (by dsimp [iq]; omega),
            hz.1.2.1 iq (by dsimp [iq]; omega)]
          exact P.hnAnti iq
        have hxt := le_tauAnti_of_eq_floor (by omega) hqle
          (by simp only [x, State.numA_subOneAnti]; omega : (x.numA : ℤ) = ⌊P.tauAntiExt q⌋)
        exact ((lem_stability3_sub hquad hz (by omega) hFq' hs').2.2.1 q le_rfl hqle).mpr
          (hstep hx1 (isStep_addAnti_of_le x iq hxq hxt))
      · have hp'pos : 1 ≤ p' := by
          by_contra hle; have hp'0 : p' = 0 := by omega
          subst hp'0; have hcl : ⌈P.tauCoordExt 0⌉ = -2 := by rw [P.tauCoordExt_zero]; norm_num
          omega
        let jp' : Fin P.b' := ⟨p' - 1, by omega⟩
        have hxp' : 0 < x.xCoord jp' := by
          change 0 < z.xCoord jp'; rw [hz.1.2.2.1 jp' (by dsimp [jp']; omega)]; exact P.hnCoord jp'
        have hxt := lt_tauCoord_add_one_of_eq_ceil hp'pos hp'b
          (by simp only [x, State.numA_subOneAnti]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt p'⌉)
        exact ((lem_stability3_sub hquad hz (by omega) hFq' hs').2.1 p' hp'pos le_rfl).mpr
          (hstep hx1 (isStep_subCoord_of_lt x jp' hxp' hxt))

private lemma th_stability_necessity_h3 {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    (hStab : IsStable (ISet P p q q' p')) {z : State P} (hz : z ∈ ISet P p q q' p')
    (hqsum : q + q' ≤ P.b + P.b' + 1) :
    (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2) ∧
      RSet P p q q' z ∩ Finset.Ico (wBUniform P p q z) q = ∅ := by
  have ⟨hpb, hpq, hqb, _, _, _⟩ := hquad
  have hstep := (lem_stabilityDefinition hinv).mp hStab
  have h_up_anti := numA_le_floor_tauAntiExt_add_one_of_isPosInvariant hquad hinv hz
  have h_up_coord := numA_le_ceil_tauCoordExt_sub_one_of_isPosInvariant hquad hinv hz
  have hq_or : q ≤ P.b ∨ q' ≤ P.b' := by omega
  have h3c : RSet P p q q' z ∩ Finset.Ico (wBUniform P p q z) q = ∅ := by
    rw [inter_Ico_eq_empty_iff]
    by_cases hwq : wBUniform P p q z = q
    · intro i _ hmem; omega
    · have hvq : wBUniform P p q z < q := lt_of_le_of_ne (wBUniform_le P p q z) hwq
      have hpv : p < wBUniform P p q z := wBUniform_gt hpq z
      set v := wBUniform P p q z; obtain ⟨_, hvb, hv, htauv⟩ := wBUniform_mem hvq
      rcases hq_or with hqle | hq'le
      · let iq : Fin P.b := ⟨q - 1, by omega⟩
        have hzq : z.xAnti iq < P.nAnti iq := by
          rw [hz.1.2.1 iq (by dsimp [iq]; omega)]; exact P.hnAnti iq
        set x := z.addOneAnti q ⟨by omega, hqle⟩ hzq
        have hxv : 0 < x.xAnti ⟨v - 1, hvb⟩ := by
          rw [State.addOneAnti_xAnti_ne z ⟨by omega, hqle⟩ hzq (by dsimp; omega)]; exact hv
        have hxt : P.tauAnti ⟨v - 1, hvb⟩ + 1 < (x.numA : ℝ) := by
          simp only [x, State.numA_addOneAnti, Nat.cast_add, Nat.cast_one]; linarith
        have hdist := hstep (distToSet_addAnti_fixed hz (by dsimp [iq]; omega) hzq)
          (isStep_subAnti_of_lt x ⟨v - 1, hvb⟩ hxv hxt)
        change distToSet (x.subOneAnti v ⟨by omega, by omega⟩ hxv) _ ≤ 1 at hdist
        rw [addOneAnti_subOneAnti_comm z ⟨by omega, hqle⟩ ⟨by omega, by omega⟩ hvq.ne' hzq hv]
          at hdist
        exact ((lem_stability3_sub hquad hz hpv hvq hv).2.2.1 q le_rfl hqle).mpr hdist
      · let jq' : Fin P.b' := ⟨q' - 1, by omega⟩
        have hzq' : z.xCoord jq' < P.nCoord jq' := by
          rw [hz.1.2.2.2 jq' (by dsimp [jq']; omega)]; exact P.hnCoord jq'
        set x := z.addCoord jq' hzq'
        have hxt : P.tauAnti ⟨v - 1, hvb⟩ + 1 < (x.numA : ℝ) := by
          simp only [x, State.numA_addCoord, Nat.cast_add, Nat.cast_one]; linarith
        have hdist := hstep (distToSet_addCoord_fixed hz (by dsimp [jq']; omega) hzq')
          (isStep_subAnti_of_lt x ⟨v - 1, hvb⟩ hv hxt)
        have hcomm : x.subAnti ⟨v - 1, hvb⟩ hv =
            (z.subOneAnti v ⟨by omega, by omega⟩ hv).addOneCoord q' ⟨by omega, hq'le⟩ hzq' := by
          ext i <;> rfl
        rw [hcomm] at hdist
        exact ((lem_stability3_sub hquad hz hpv hvq hv).2.2.2 q' le_rfl hq'le).mpr hdist
  have h3a : (z.numA : ℤ) ≤ ⌊P.tauAntiExt p⌋ := by
    by_contra hnot; rw [not_le] at hnot
    have hnum : (z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 := by omega
    have hppos : 1 ≤ p := by
      by_contra hle; have hp0 : p = 0 := by omega
      subst hp0; have := floor_tauAntiExt_zero (P := P); have := z.numA_le_totalPop; omega
    let ip : Fin P.b := ⟨p - 1, by omega⟩
    have hzp : 0 < z.xAnti ip := by rw [hz.1.1 ip (by dsimp [ip]; omega)]; exact P.hnAnti ip
    rcases hq_or with hqle | hq'le
    · let iq : Fin P.b := ⟨q - 1, by omega⟩
      have hzq : z.xAnti iq < P.nAnti iq := by
        rw [hz.1.2.1 iq (by dsimp [iq]; omega)]; exact P.hnAnti iq
      set x := z.addAnti iq hzq; have hipne : ip ≠ iq := Fin.ne_of_val_ne (by dsimp [ip, iq]; omega)
      have hxp : 0 < x.xAnti ip := by rw [State.addAnti_xAnti_ne z hzq hipne]; exact hzp
      have hxt := tauAnti_add_one_lt_of_floor_add_two hppos hpb
        (by simp only [x, State.numA_addAnti]; omega : (x.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 2)
      exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_anti_anti hipne
        (diff_of_anti_lt hz.1 hwI (by dsimp [ip]; omega)
          (by rw [State.subAnti_xAnti_same x ip hxp]; dsimp [x]
              rw [State.addAnti_xAnti_ne z hzq hipne]))
        (diff_of_anti_ge hz.1 hwI (by dsimp [iq]; omega)
          (by rw [State.subAnti_xAnti_ne x hxp hipne.symm]; dsimp [x]
              rw [State.addAnti_xAnti_same])))
        (hstep (distToSet_addAnti_fixed hz (by dsimp [iq]; omega) hzq)
          (isStep_subAnti_of_lt x ip hxp hxt))
    · let jq' : Fin P.b' := ⟨q' - 1, by omega⟩
      have hzq' : z.xCoord jq' < P.nCoord jq' := by
        rw [hz.1.2.2.2 jq' (by dsimp [jq']; omega)]; exact P.hnCoord jq'
      set x := z.addCoord jq' hzq'
      have hxp : 0 < x.xAnti ip := hzp
      have hxt := tauAnti_add_one_lt_of_floor_add_two hppos hpb
        (by simp only [x, State.numA_addCoord]; omega : (x.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 2)
      exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_anti_coord ip jq'
        (diff_of_anti_lt hz.1 hwI (by dsimp [ip]; omega)
          (by rw [State.subAnti_xAnti_same x ip hxp]; rfl))
        (diff_of_coord_ge hz.1 hwI (by dsimp [jq']; omega)
          (by rw [State.subAnti_xCoord]; dsimp [x]; rw [State.addCoord_xCoord_same])))
        (hstep (distToSet_addCoord_fixed hz (by dsimp [jq']; omega) hzq')
          (isStep_subAnti_of_lt x ip hxp hxt))
  have h3b : (z.numA : ℤ) ≤ ⌈P.tauCoordExt q'⌉ - 2 := by
    by_contra hnot; rw [not_le] at hnot
    have hnum : (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1 := by omega
    have hq'le : q' ≤ P.b' := by
      by_contra hgt; rw [not_le] at hgt
      have := ceil_tauCoordExt_of_gt hgt; have := z.numA_le_totalPop; omega
    let jq' : Fin P.b' := ⟨q' - 1, by omega⟩
    have hzq' : z.xCoord jq' < P.nCoord jq' := by
      rw [hz.1.2.2.2 jq' (by dsimp [jq']; omega)]; exact P.hnCoord jq'
    by_cases hqle : q ≤ P.b
    · let iq : Fin P.b := ⟨q - 1, by omega⟩
      have hzq : z.xAnti iq < P.nAnti iq := by
        rw [hz.1.2.1 iq (by dsimp [iq]; omega)]; exact P.hnAnti iq
      set x := z.addAnti iq hzq
      have hxq' : x.xCoord jq' < P.nCoord jq' := hzq'
      have hxt := tauCoord_le_of_eq_ceil (by omega) hq'le
        (by simp only [x, State.numA_addAnti]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt q'⌉)
      exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_anti_coord iq jq'
        (diff_of_anti_ge hz.1 hwI (by dsimp [iq]; omega)
          (by rw [State.addCoord_xAnti]; dsimp [x]; rw [State.addAnti_xAnti_same]))
        (diff_of_coord_ge hz.1 hwI (by dsimp [jq']; omega)
          (by rw [State.addCoord_xCoord_same x jq' hxq']; rfl)))
        (hstep (distToSet_addAnti_fixed hz (by dsimp [iq]; omega) hzq)
          (isStep_addCoord_of_le x jq' hxq' hxt))
    · have hq_eq : q = P.b + 1 := by omega
      by_cases hn2 : 2 ≤ P.nCoord jq'
      · set x := z.addCoord jq' hzq'
        have hxq' : x.xCoord jq' < P.nCoord jq' := by
          rw [State.addCoord_xCoord_same, hz.1.2.2.2 jq' (by dsimp [jq']; omega)]; omega
        have hxt := tauCoord_le_of_eq_ceil (by omega) hq'le
          (by simp only [x, State.numA_addCoord]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt q'⌉)
        exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_coord_two jq' (by
          have h1 := hwI.1.2.2.2 jq' (by dsimp [jq']; omega)
          have h2 := hz.1.2.2.2 jq' (by dsimp [jq']; omega)
          rw [State.addCoord_xCoord_same x jq' hxq']
          dsimp only [x]
          rw [State.addCoord_xCoord_same, h2, h1]; omega))
          (hstep (distToSet_addCoord_fixed hz (by dsimp [jq']; omega) hzq')
            (isStep_addCoord_of_le x jq' hxq' hxt))
      · have hn1 : P.nCoord jq' = 1 := by have := P.hnCoord jq'; omega
        by_cases hq'lt : q' < P.b'
        · let jq'1 : Fin P.b' := ⟨q', hq'lt⟩
          have hjne : jq' ≠ jq'1 := Fin.ne_of_val_ne (by dsimp [jq', jq'1]; omega)
          have hzq'1 : z.xCoord jq'1 < P.nCoord jq'1 := by
            rw [hz.1.2.2.2 jq'1 (by dsimp [jq'1]; omega)]; exact P.hnCoord jq'1
          set x := z.addCoord jq'1 hzq'1
          have hxq' : x.xCoord jq' < P.nCoord jq' := by
            rw [State.addCoord_xCoord_ne z hzq'1 hjne]; exact hzq'
          have hxt := tauCoord_le_of_eq_ceil (by omega) hq'le
            (by simp only [x, State.numA_addCoord]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt q'⌉)
          exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_coord_coord hjne
            (diff_of_coord_ge hz.1 hwI (by dsimp [jq']; omega) (by
              rw [State.addCoord_xCoord_same x jq' hxq']
              dsimp [x]; rw [State.addCoord_xCoord_ne z hzq'1 hjne]))
            (diff_of_coord_ge hz.1 hwI (by dsimp [jq'1]; omega) (by
              rw [State.addCoord_xCoord_ne x hxq' hjne.symm]
              dsimp [x]; rw [State.addCoord_xCoord_same])))
            (hstep (distToSet_addCoord_fixed hz (by dsimp [jq'1]; omega) hzq'1)
              (isStep_addCoord_of_le x jq' hxq' hxt))
        · have hq'_eq : q' = P.b' := by omega
          by_cases hwand : ∃ j : Fin P.b',
              p' < j.val + 1 ∧ j.val + 1 < q' ∧ z.xCoord j < P.nCoord j
          · obtain ⟨j, hj1, hj2, hjn⟩ := hwand
            have := numA_le_ceil_tauCoordExt_sub_one_of_isPosInvariant hquad hinv
              (addCoord_mem_ISet_of_wandering hz j hj1 hj2 hjn)
            simp only [State.numA_addCoord] at this; omega
          · push Not at hwand
            by_cases hzW : zW P p q z < nW P p q
            · have hpE : p < benchE P p q z := (p_lt_benchE_iff z).mpr hzW
              set s := benchE P p q z; obtain ⟨hsq, hsb, hs⟩ := benchE_mem hpE
              set x := z.addOneAnti s (by omega) hs
              by_cases hxI : x ∈ ISet P p q q' p'
              · have := numA_le_ceil_tauCoordExt_sub_one_of_isPosInvariant hquad hinv hxI
                simp only [x, State.numA_addOneAnti] at this; omega
              · have hx1 : distToSet x (ISet P p q q' p') = 1 :=
                  (distToSet_eq_one_iff x _).mpr ⟨hxI, z, hz, by rw [l1Dist_comm]; simp [x]⟩
                have hxt := tauCoord_le_of_eq_ceil (by omega) hq'le (by
                  simp only [x, State.numA_addOneAnti]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt q'⌉)
                have hdist := hstep hx1 (isStep_addCoord_of_le x jq' hzq' hxt)
                change distToSet (x.addOneCoord q' ⟨by omega, hq'le⟩ hzq') _ ≤ 1 at hdist
                exact hxI ((addOneAnti_mem_ISet_iff hquad hz hpE hsq hsb hs).mpr
                  (((lem_stability3 hquad hz hpE hsq hs).2.2.2 q' le_rfl hq'le).mpr hdist))
            · have hA_eq : ∀ i : Fin P.b, z.xAnti i = P.nAnti i := fun i ↦ by
                by_cases hip : i.val < p
                · exact hz.1.1 i hip
                · have := z.hxAnti i; by_contra hne
                  have := (zW_lt_nW_iff (p := p) (q := q) z).mpr ⟨i.val + 1,
                    Finset.mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩, by simp,
                    by simpa using (by omega : z.xAnti i < P.nAnti i)⟩
                  omega
              have hC_eq : ∀ j : Fin P.b', j ≠ jq' → z.xCoord j = P.nCoord j := fun j hjne ↦ by
                have hjlt : j.val + 1 < q' := by
                  have := j.isLt; by_contra; apply hjne; ext; dsimp [jq']; omega
                by_cases hjp' : j.val < p'
                · exact hz.1.2.2.1 j hjp'
                · have := hwand j (by omega) hjlt; have := z.hxCoord j; omega
              have hsumA : ∑ i : Fin P.b, z.xAnti i = ∑ i : Fin P.b, P.nAnti i :=
                Finset.sum_congr rfl fun i _ ↦ hA_eq i
              have hsumC : (∑ j : Fin P.b', z.xCoord j) + 1 = ∑ j : Fin P.b', P.nCoord j := by
                have herase : ∑ j ∈ Finset.univ.erase jq', z.xCoord j =
                    ∑ j ∈ Finset.univ.erase jq', P.nCoord j :=
                  Finset.sum_congr rfl fun j hj ↦ hC_eq j (Finset.ne_of_mem_erase hj)
                rw [← Finset.add_sum_erase Finset.univ z.xCoord (Finset.mem_univ jq'),
                  ← Finset.add_sum_erase Finset.univ P.nCoord (Finset.mem_univ jq'), herase]
                have := hz.1.2.2.2 jq' (by dsimp [jq']; omega); omega
              have hpop : z.numA + 1 = P.totalPop := by
                rw [State.numA_def, Population.totalPop_def]; omega
              have htau_mem := (P.tauCoord_mem_Icc jq').2
              rw [← Population.totalPop_def] at htau_mem
              have hlt_tau := numA_lt_tauCoordExt_of_isPosInvariant hquad hinv hz
              rw [tauCoordExt_eq_of_pos_le (by omega) hq'le] at hlt_tau
              have : (z.numA : ℝ) + 1 = P.totalPop := by exact_mod_cast hpop
              linarith
  exact ⟨le_min h3a h3b, h3c⟩

private lemma th_stability_necessity_h4 {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    (hStab : IsStable (ISet P p q q' p')) {z : State P} (hz : z ∈ ISet P p q q' p')
    (hpsum : 1 ≤ p + p') :
    ⌊P.tauAntiExt q⌋ + 2 ≤ (z.numA : ℤ) ∧
      (⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∨
        p = 0 ∧ p' = 1 ∧ q = P.b + 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1 ∧
          z.numA = 1 ∧ LSet P p q p' z = ∅) ∧
      LSet P p q p' z ∩ Finset.Ioc p (vAUniform P p q z) = ∅ := by
  have ⟨hpb, hpq, hqb, hp'b, _, _⟩ := hquad
  have hstep := (lem_stabilityDefinition hinv).mp hStab
  have h_low_anti := floor_tauAntiExt_add_one_le_numA_of_isPosInvariant hquad hinv hz
  have h_low_coord := ceil_tauCoordExt_add_one_le_numA_of_isPosInvariant hquad hinv hz
  have hp_or : 1 ≤ p ∨ 1 ≤ p' := by omega
  have h4c : LSet P p q p' z ∩ Finset.Ioc p (vAUniform P p q z) = ∅ := by
    rw [inter_Ioc_eq_empty_iff]
    by_cases hvAp : vAUniform P p q z = p
    · intro i _ hmem; omega
    · have hps : p < vAUniform P p q z := lt_of_le_of_ne (vAUniform_ge P p q z) (Ne.symm hvAp)
      set s := vAUniform P p q z; obtain ⟨hsq, hsb, hs, htaus⟩ := vAUniform_mem hps
      rcases hp_or with hppos | hp'pos
      · let ip : Fin P.b := ⟨p - 1, by omega⟩
        have hzp : 0 < z.xAnti ip := by rw [hz.1.1 ip (by dsimp [ip]; omega)]; exact P.hnAnti ip
        have hz1 := one_le_numA_of_xAnti_pos hzp; set x := z.subOneAnti p ⟨hppos, hpb⟩ hzp
        have hxs : x.xAnti ⟨s - 1, hsb⟩ < P.nAnti ⟨s - 1, hsb⟩ := by
          rw [State.subOneAnti_xAnti_ne z ⟨hppos, hpb⟩ hzp (by dsimp; omega)]; exact hs
        have hxt : (x.numA : ℝ) ≤ P.tauAnti ⟨s - 1, hsb⟩ := by
          have : (x.numA : ℝ) = (z.numA : ℝ) - 1 := by
            simp only [x, State.numA_subOneAnti]; rw [Nat.cast_sub hz1, Nat.cast_one]
          linarith
        have hdist := hstep (distToSet_subAnti_fixed hz (by dsimp [ip]; omega) hzp)
          (isStep_addAnti_of_le x ⟨s - 1, hsb⟩ hxs hxt)
        change distToSet (x.addOneAnti s ⟨by omega, by omega⟩ hxs) _ ≤ 1 at hdist
        rw [← addOneAnti_subOneAnti_comm z ⟨by omega, by omega⟩ ⟨hppos, hpb⟩ hps.ne' hs hzp]
          at hdist
        exact ((lem_stability3 hquad hz hps hsq hs).1 p hppos le_rfl).mpr hdist
      · let jp' : Fin P.b' := ⟨p' - 1, by omega⟩
        have hzp' : 0 < z.xCoord jp' := by
          rw [hz.1.2.2.1 jp' (by dsimp [jp']; omega)]; exact P.hnCoord jp'
        have hz1 := one_le_numA_of_xCoord_pos hzp'; set x := z.subCoord jp' hzp'
        have hxt : (x.numA : ℝ) ≤ P.tauAnti ⟨s - 1, hsb⟩ := by
          have : (x.numA : ℝ) = (z.numA : ℝ) - 1 := by
            simp only [x, State.numA_subCoord]; rw [Nat.cast_sub hz1, Nat.cast_one]
          linarith
        have hdist := hstep (distToSet_subCoord_fixed hz (by dsimp [jp']; omega) hzp')
          (isStep_addAnti_of_le x ⟨s - 1, hsb⟩ hs hxt)
        have hcomm : x.addAnti ⟨s - 1, hsb⟩ hs =
            (z.addOneAnti s ⟨by omega, by omega⟩ hs).subOneCoord p' ⟨hp'pos, hp'b⟩ hzp' := by
          ext i <;> rfl
        rw [hcomm] at hdist
        exact ((lem_stability3 hquad hz hps hsq hs).2.1 p' hp'pos le_rfl).mpr hdist
  have h4a : ⌊P.tauAntiExt q⌋ + 2 ≤ (z.numA : ℤ) := by
    by_contra hnot; rw [not_le] at hnot
    have hnum : (z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 := by omega
    have hqle : q ≤ P.b := by
      by_contra hgt; rw [not_le] at hgt
      have hfl : ⌊P.tauAntiExt q⌋ = -2 := by rw [P.tauAntiExt_of_gt hgt]; norm_num
      omega
    let iq : Fin P.b := ⟨q - 1, by omega⟩
    have hzq : z.xAnti iq < P.nAnti iq := by
      rw [hz.1.2.1 iq (by dsimp [iq]; omega)]; exact P.hnAnti iq
    rcases hp_or with hppos | hp'pos
    · let ip : Fin P.b := ⟨p - 1, by omega⟩
      have hzp : 0 < z.xAnti ip := by rw [hz.1.1 ip (by dsimp [ip]; omega)]; exact P.hnAnti ip
      have hz1 := one_le_numA_of_xAnti_pos hzp; set x := z.subAnti ip hzp
      have hiqne : iq ≠ ip := Fin.ne_of_val_ne (by dsimp [iq, ip]; omega)
      have hxq : x.xAnti iq < P.nAnti iq := by rw [State.subAnti_xAnti_ne z hzp hiqne]; exact hzq
      have hxt := le_tauAnti_of_eq_floor (by omega) hqle
        (by simp only [x, State.numA_subAnti]; omega : (x.numA : ℤ) = ⌊P.tauAntiExt q⌋)
      exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_anti_anti hiqne.symm
        (diff_of_anti_lt hz.1 hwI (by dsimp [ip]; omega)
          (by rw [State.addAnti_xAnti_ne x hxq hiqne.symm]; dsimp [x]
              rw [State.subAnti_xAnti_same]))
        (diff_of_anti_ge hz.1 hwI (by dsimp [iq]; omega)
          (by rw [State.addAnti_xAnti_same x iq hxq]; dsimp [x]
              rw [State.subAnti_xAnti_ne z hzp hiqne])))
        (hstep (distToSet_subAnti_fixed hz (by dsimp [ip]; omega) hzp)
          (isStep_addAnti_of_le x iq hxq hxt))
    · let jp' : Fin P.b' := ⟨p' - 1, by omega⟩
      have hzp' : 0 < z.xCoord jp' := by
        rw [hz.1.2.2.1 jp' (by dsimp [jp']; omega)]; exact P.hnCoord jp'
      have hz1 := one_le_numA_of_xCoord_pos hzp'; set x := z.subCoord jp' hzp'
      have hxq : x.xAnti iq < P.nAnti iq := hzq
      have hxt := le_tauAnti_of_eq_floor (by omega) hqle
        (by simp only [x, State.numA_subCoord]; omega : (x.numA : ℤ) = ⌊P.tauAntiExt q⌋)
      exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_anti_coord iq jp'
        (diff_of_anti_ge hz.1 hwI (by dsimp [iq]; omega)
          (by rw [State.addAnti_xAnti_same x iq hxq]; rfl))
        (diff_of_coord_lt hz.1 hwI (by dsimp [jp']; omega)
          (by rw [State.addAnti_xCoord]; dsimp [x]; rw [State.subCoord_xCoord_same])))
        (hstep (distToSet_subCoord_fixed hz (by dsimp [jp']; omega) hzp')
          (isStep_addAnti_of_le x iq hxq hxt))
  have h4b : ⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∨
      p = 0 ∧ p' = 1 ∧ q = P.b + 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1 ∧
        z.numA = 1 ∧ LSet P p q p' z = ∅ := by
    by_cases hge : ⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ)
    · exact Or.inl hge
    · right
      have hnum : (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1 := by omega
      have hp'pos : 1 ≤ p' := by
        by_contra hle; have hp'0 : p' = 0 := by omega
        subst hp'0; have hcl : ⌈P.tauCoordExt 0⌉ = -2 := by rw [P.tauCoordExt_zero]; norm_num
        omega
      let jp' : Fin P.b' := ⟨p' - 1, by omega⟩
      have hzp' : 0 < z.xCoord jp' := by
        rw [hz.1.2.2.1 jp' (by dsimp [jp']; omega)]; exact P.hnCoord jp'
      have hz1 := one_le_numA_of_xCoord_pos hzp'
      have hp_zero : p = 0 := by
        by_contra hpne; have hppos : 1 ≤ p := Nat.pos_of_ne_zero hpne
        let ip : Fin P.b := ⟨p - 1, by omega⟩
        have hzp : 0 < z.xAnti ip := by rw [hz.1.1 ip (by dsimp [ip]; omega)]; exact P.hnAnti ip
        set x := z.subAnti ip hzp
        have hxp' : 0 < x.xCoord jp' := hzp'
        have hxt := lt_tauCoord_add_one_of_eq_ceil hp'pos hp'b
          (by simp only [x, State.numA_subAnti]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt p'⌉)
        exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_anti_coord ip jp'
          (diff_of_anti_lt hz.1 hwI (by dsimp [ip]; omega)
            (by rw [State.subCoord_xAnti]; dsimp [x]; rw [State.subAnti_xAnti_same]))
          (diff_of_coord_lt hz.1 hwI (by dsimp [jp']; omega)
            (by rw [State.subCoord_xCoord_same x jp' hxp']; rfl)))
          (hstep (distToSet_subAnti_fixed hz (by dsimp [ip]; omega) hzp)
            (isStep_subCoord_of_lt x jp' hxp' hxt))
      have hn1 : P.nCoord jp' = 1 := by
        by_contra hne; have hn2 : 2 ≤ P.nCoord jp' := by have := P.hnCoord jp'; omega
        set x := z.subCoord jp' hzp'
        have hxp' : 0 < x.xCoord jp' := by
          rw [State.subCoord_xCoord_same, hz.1.2.2.1 jp' (by dsimp [jp']; omega)]; omega
        have hxt := lt_tauCoord_add_one_of_eq_ceil hp'pos hp'b
          (by simp only [x, State.numA_subCoord]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt p'⌉)
        exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_coord_two jp' (by
          have h1 := hwI.1.2.2.1 jp' (by dsimp [jp']; omega)
          have h2 := hz.1.2.2.1 jp' (by dsimp [jp']; omega)
          rw [State.subCoord_xCoord_same x jp' hxp']
          dsimp only [x]
          rw [State.subCoord_xCoord_same, h2, h1]; omega))
          (hstep (distToSet_subCoord_fixed hz (by dsimp [jp']; omega) hzp')
            (isStep_subCoord_of_lt x jp' hxp' hxt))
      have hp'_eq : p' = 1 := by
        by_contra hp'ne; have hp'gt : 1 < p' := by omega
        let jp'1 : Fin P.b' := ⟨p' - 2, by omega⟩
        have hjne : jp' ≠ jp'1 := Fin.ne_of_val_ne (by dsimp [jp', jp'1]; omega)
        have hzp'1 : 0 < z.xCoord jp'1 := by
          rw [hz.1.2.2.1 jp'1 (by dsimp [jp'1]; omega)]; exact P.hnCoord jp'1
        set x := z.subCoord jp'1 hzp'1
        have hxp' : 0 < x.xCoord jp' := by
          rw [State.subCoord_xCoord_ne z hzp'1 hjne]; exact hzp'
        have hxt := lt_tauCoord_add_one_of_eq_ceil hp'pos hp'b
          (by simp only [x, State.numA_subCoord]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt p'⌉)
        exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_coord_coord hjne
          (diff_of_coord_lt hz.1 hwI (by dsimp [jp']; omega) (by
            rw [State.subCoord_xCoord_same x jp' hxp']
            dsimp [x]; rw [State.subCoord_xCoord_ne z hzp'1 hjne]))
          (diff_of_coord_lt hz.1 hwI (by dsimp [jp'1]; omega) (by
            rw [State.subCoord_xCoord_ne x hxp' hjne.symm]; dsimp [x]
            rw [State.subCoord_xCoord_same])))
          (hstep (distToSet_subCoord_fixed hz (by dsimp [jp'1]; omega) hzp'1)
            (isStep_subCoord_of_lt x jp' hxp' hxt))
      have hwand0 : ∀ j : Fin P.b', p' < j.val + 1 → j.val + 1 < q' → z.xCoord j = 0 := by
        intro j hj1 hj2; by_contra hjne0
        have := ceil_tauCoordExt_add_one_le_numA_of_isPosInvariant hquad hinv
          (subCoord_mem_ISet_of_wandering hz j hj1 hj2 (by omega))
        simp only [State.numA_subCoord] at this; omega
      have hzW0 : zW P p q z = 0 := by
        by_contra hzWne0
        have hFq' : benchF P p q z < q := (benchF_lt_q_iff z).mpr (by omega)
        set s := benchF P p q z; obtain ⟨_, hsb, hs⟩ := benchF_mem hFq'
        have hs' : 0 < z.xAnti ⟨s - 1, hsb⟩ := hs; set x := z.subOneAnti s (by omega) hs'
        by_cases hxI : x ∈ ISet P p q q' p'
        · have := ceil_tauCoordExt_add_one_le_numA_of_isPosInvariant hquad hinv hxI
          simp only [x, State.numA_subOneAnti] at this; omega
        · have hx1 : distToSet x (ISet P p q q' p') = 1 :=
            (distToSet_eq_one_iff x _).mpr ⟨hxI, z, hz, by rw [l1Dist_comm]; simp [x]⟩
          have hxt := lt_tauCoord_add_one_of_eq_ceil hp'pos hp'b
            (by simp only [x, State.numA_subOneAnti]; omega : (x.numA : ℤ) = ⌈P.tauCoordExt p'⌉)
          have hdist := hstep hx1 (isStep_subCoord_of_lt x jp' hzp' hxt)
          change distToSet (x.subOneCoord p' ⟨hp'pos, hp'b⟩ hzp') _ ≤ 1 at hdist
          exact hxI ((subOneAnti_mem_ISet_iff hquad hz (by omega) hFq' hsb hs').mpr
            (((lem_stability3_sub hquad hz (by omega) hFq' hs').2.1 p' hp'pos le_rfl).mpr hdist))
      have hanti0 : ∀ i : Fin P.b, z.xAnti i = 0 := fun i ↦ by
        by_cases hiq : q ≤ i.val + 1
        · exact hz.1.2.1 i hiq
        · by_contra hne0
          have := i.isLt
          have := (zero_lt_zW_iff (p := p) (q := q) z).mpr ⟨i.val + 1,
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            by simp, by simpa using (by omega : 0 < z.xAnti i)⟩
          omega
      have hznum1 : z.numA = 1 := by
        have hsumA : ∑ i : Fin P.b, z.xAnti i = 0 := Finset.sum_eq_zero fun i _ ↦ hanti0 i
        have hsumC : ∑ j : Fin P.b', z.xCoord j = 1 := by
          rw [← Finset.add_sum_erase Finset.univ z.xCoord (Finset.mem_univ jp')]
          have hrest : ∑ j ∈ Finset.univ.erase jp', z.xCoord j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjgt : p' < j.val + 1 := by
                by_contra; apply Finset.ne_of_mem_erase hj; ext; dsimp [jp']; omega
              by_cases hjq' : q' ≤ j.val + 1
              · exact hz.1.2.2.2 j hjq'
              · exact hwand0 j hjgt (by omega)
          have := hz.1.2.2.1 jp' (by dsimp [jp']; omega); omega
        rw [State.numA_def, hsumA, hsumC]
      have hq_eq : q = P.b + 1 := by
        by_contra hqne; have hqle : q ≤ P.b := by omega
        let iq : Fin P.b := ⟨q - 1, by omega⟩; set x := z.subCoord jp' hzp'
        have hxq : x.xAnti iq < P.nAnti iq := by
          change z.xAnti iq < P.nAnti iq; rw [hz.1.2.1 iq (by dsimp [iq]; omega)]; exact P.hnAnti iq
        have hxt : (x.numA : ℝ) ≤ P.tauAnti iq := by
          have : x.numA = 0 := by simp only [x, State.numA_subCoord, hznum1]
          rw [this, Nat.cast_zero]; exact (P.tauAnti_mem_Icc iq).1
        exact not_distToSet_le_one_of_forall (fun w hwI ↦ two_le_l1Dist_of_anti_coord iq jp'
          (diff_of_anti_ge hz.1 hwI (by dsimp [iq]; omega)
            (by rw [State.addAnti_xAnti_same x iq hxq]; rfl))
          (diff_of_coord_lt hz.1 hwI (by dsimp [jp']; omega)
            (by rw [State.addAnti_xCoord]; dsimp [x]; rw [State.subCoord_xCoord_same])))
          (hstep (distToSet_subCoord_fixed hz (by dsimp [jp']; omega) hzp')
            (isStep_addAnti_of_le x iq hxq hxt))
      have hLempty : LSet P p q p' z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro l hlL
        have hl' := (mem_LSet_iff P p q p' z l).mp hlL
        let il : Fin P.b := ⟨l - 1, by omega⟩; set x := z.subCoord jp' hzp'
        have hzl : z.xAnti il < P.nAnti il := by rw [hanti0 il]; exact P.hnAnti il
        have hxl : x.xAnti il < P.nAnti il := hzl
        have hxt : (x.numA : ℝ) ≤ P.tauAnti il := by
          have : x.numA = 0 := by simp only [x, State.numA_subCoord, hznum1]
          rw [this, Nat.cast_zero]; exact (P.tauAnti_mem_Icc il).1
        have hdist := hstep (distToSet_subCoord_fixed hz (by dsimp [jp']; omega) hzp')
          (isStep_addAnti_of_le x il hxl hxt)
        set y := x.addAnti il hxl
        have hl1 : l1Dist (z.addOneAnti l ⟨by omega, by omega⟩ hzl) y = 1 :=
          l1Dist_eq_one_of_coord_diff jp'
            (fun i ↦ by
              dsimp only [y]; by_cases hkl : i = il
              · subst hkl; rw [State.addAnti_xAnti_same x il hxl]
                dsimp only [x]; rw [State.subCoord_xAnti]
                exact State.addOneAnti_xAnti_same z l ⟨by omega, by omega⟩ hzl
              · rw [State.addAnti_xAnti_ne x hxl hkl]
                dsimp only [x]; rw [State.subCoord_xAnti]
                exact State.addOneAnti_xAnti_ne z ⟨by omega, by omega⟩ hzl
                  (fun heq ↦ hkl (Fin.ext (by dsimp [il]; omega))))
            (fun j hkj ↦ by
              dsimp only [y]; rw [State.addAnti_xCoord x il hxl]
              dsimp only [x]; rw [State.subCoord_xCoord_ne z hzp' hkj]
              rfl)
            (by
              dsimp only [y]; rw [State.addOneAnti_xCoord, State.addAnti_xCoord x il hxl]
              dsimp only [x]
              rw [State.subCoord_xCoord_same, hz.1.2.2.1 jp' (by dsimp [jp']; omega), hn1]; decide)
        have hynotX : y ∉ XSet P p q q' p' := fun hm ↦ by
          have h1 := hm.2.2.1 jp' (by dsimp [jp']; omega); dsimp only [y] at h1
          rw [State.addAnti_xCoord x il hxl] at h1; dsimp only [x] at h1
          rw [State.subCoord_xCoord_same, hz.1.2.2.1 jp' (by dsimp [jp']; omega), hn1] at h1
          omega
        exact (l1Dist_addOneAnti_not_mem_XSet hquad hz (by omega) hl'.2.1 hzl hl1 hynotX).mpr
          hdist l hlL ⟨by omega, le_rfl⟩
      have hj0_eq : jp' = ⟨0, P.hb'⟩ := Fin.ext (by dsimp [jp']; omega)
      exact ⟨hp_zero, hp'_eq, hq_eq, hj0_eq ▸ hn1, hznum1, hLempty⟩
  exact ⟨h4a, h4b, h4c⟩

/-- Necessity direction of the stability characterization for a positively invariant set
$\mathcal{I}_{p,q,q',p'}$, including the repaired boundary disjunct when
$p = 0, p' = 1, q = b + 1, n'_1 = 1, A(\mathbf{z}) = 1$ (holds without `TauFloorStrictAnti P`,
generalizing `\eqref{assumption_tauOrdering}`). -/
theorem th_stability_necessity {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p')
    (hinv : IsPosInvariant (ISet P p q q' p')) (hStab : IsStable (ISet P p q q' p'))
    {z : State P} (hz : z ∈ ISet P p q q' p') :
    (((z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1) →
      LSet P p q p' z ∩ Finset.Ioc p (benchE P p q z) = ∅) ∧
    (((z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1) →
      RSet P p q q' z ∩ Finset.Ico (benchF P p q z) q = ∅) ∧
    (q + q' ≤ P.b + P.b' + 1 →
      (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2) ∧
      RSet P p q q' z ∩ Finset.Ico (wBUniform P p q z) q = ∅) ∧
    (1 ≤ p + p' →
      ⌊P.tauAntiExt q⌋ + 2 ≤ (z.numA : ℤ) ∧
      (⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∨
        p = 0 ∧ p' = 1 ∧ q = P.b + 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1 ∧
          z.numA = 1 ∧ LSet P p q p' z = ∅) ∧
      LSet P p q p' z ∩ Finset.Ioc p (vAUniform P p q z) = ∅) ∧
    ((zW P p q z < nW P p q →
        (RSet P p q q' z ∩ Finset.Ico (wB P p q z) (benchE P p q z)).card *
          (LSet P p q p' z ∩ Finset.Ioc (wB P p q z) (benchE P p q z)).card = 0) ∧
      (0 < zW P p q z →
        (RSet P p q q' z ∩ Finset.Ico (benchF P p q z) (vA P p q z)).card *
          (LSet P p q p' z ∩ Finset.Ioc (benchF P p q z) (vA P p q z)).card = 0)) ∧
    ((zW P p q z < nW P p q - 1 ∨ q + q' ≤ P.b + P.b' + 1) →
      LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅) ∧
    ((1 < zW P p q z ∨ 1 ≤ p + p') → RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅) := by
  have ⟨_, hpq, hqb, _, _, _⟩ := hquad; have hstep := (lem_stabilityDefinition hinv).mp hStab
  refine ⟨th_stability_necessity_h1 hquad hinv hStab hz,
    th_stability_necessity_h2 hquad hinv hStab hz,
    th_stability_necessity_h3 hquad hinv hStab hz,
    th_stability_necessity_h4 hquad hinv hStab hz, ⟨fun hzW ↦ ?_, fun hzW ↦ ?_⟩,
    fun _ ↦ LSet_inter_Ioc_wA_eq_empty hquad hz.1,
    fun _ ↦ RSet_inter_Ico_vB_eq_empty hquad hz.1⟩
  · rw [wB_eq_wBUniform_of_lt hzW]; set v := wBUniform P p q z; set s := benchE P p q z
    by_cases hvs : v < s
    · have hpv : p < v := wBUniform_gt hpq z; have hsq : s < q := benchE_lt hpq z
      obtain ⟨_, hvb, hv, htauv⟩ := wBUniform_mem (lt_trans hvs hsq)
      obtain ⟨_, hsb, hs⟩ := benchE_mem (lt_trans hpv hvs); set x := z.addOneAnti s (by omega) hs
      by_cases hxI : x ∈ ISet P p q q' p'
      · have hnoL := (addOneAnti_mem_ISet_iff hquad hz (lt_trans hpv hvs) hsq hsb hs).mp hxI
        rw [Finset.card_eq_zero.mpr (inter_Ioc_eq_empty_iff.mpr
          fun i hi ⟨hvi, his⟩ ↦ hnoL i hi ⟨lt_trans hpv hvi, his⟩), mul_zero]
      · have hx1 : distToSet x (ISet P p q q' p') = 1 :=
          (distToSet_eq_one_iff x _).mpr ⟨hxI, z, hz, by rw [l1Dist_comm]; simp [x]⟩
        have hxv : 0 < x.xAnti ⟨v - 1, hvb⟩ := by
          rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv
        have hxt : P.tauAnti ⟨v - 1, hvb⟩ + 1 < (x.numA : ℝ) := by
          simp only [x, State.numA_addOneAnti, Nat.cast_add, Nat.cast_one]; linarith
        exact (lem_stability hquad hz hpv hvs hsq hs hv).1.mpr
          (hstep hx1 (isStep_subAnti_of_lt x ⟨v - 1, hvb⟩ hxv hxt))
    · simp [Finset.Ico_eq_empty hvs]
  · rw [vA_eq_vAUniform_of_pos hzW]; set v := benchF P p q z; set s := vAUniform P p q z
    by_cases hvs : v < s
    · have hpv : p < v := p_lt_benchF hpq z; have hsq : s < q := vAUniform_lt hpq z
      obtain ⟨_, hvb, hv⟩ := benchF_mem (lt_trans hvs hsq)
      obtain ⟨_, hsb, hs, htaus⟩ := vAUniform_mem (lt_trans hpv hvs)
      have hv' : 0 < z.xAnti ⟨v - 1, hvb⟩ := hv; have hz1 := one_le_numA_of_xAnti_pos hv'
      set x := z.subOneAnti v (by omega) hv'
      by_cases hxI : x ∈ ISet P p q q' p'
      · have hnoR := (subOneAnti_mem_ISet_iff hquad hz hpv (lt_trans hvs hsq) hvb hv').mp hxI
        rw [Finset.card_eq_zero.mpr (inter_Ico_eq_empty_iff.mpr
          fun i hi ⟨hvi, his⟩ ↦ hnoR i hi ⟨hvi, lt_trans his hsq⟩), zero_mul]
      · have hx1 : distToSet x (ISet P p q q' p') = 1 :=
          (distToSet_eq_one_iff x _).mpr ⟨hxI, z, hz, by rw [l1Dist_comm]; simp [x]⟩
        have hxs : x.xAnti ⟨s - 1, hsb⟩ < P.nAnti ⟨s - 1, hsb⟩ := by
          rw [State.subOneAnti_xAnti_ne z (by omega) hv' (by dsimp; omega)]; exact hs
        have hxt : (x.numA : ℝ) ≤ P.tauAnti ⟨s - 1, hsb⟩ := by
          have : (x.numA : ℝ) = (z.numA : ℝ) - 1 := by
            simp only [x, State.numA_subOneAnti]; rw [Nat.cast_sub hz1, Nat.cast_one]
          linarith
        have hdist := hstep hx1 (isStep_addAnti_of_le x ⟨s - 1, hsb⟩ hxs hxt)
        change distToSet (x.addOneAnti s (by omega) hxs) _ ≤ 1 at hdist
        rw [← addOneAnti_subOneAnti_comm z (by omega) (by omega) hvs.ne' hs hv'] at hdist
        exact (lem_stability hquad hz hpv hvs hsq hs hv').1.mpr hdist
    · simp [Finset.Ioc_eq_empty hvs]

end StabilityNecessity

end Papers.arxiv_2202_00223
