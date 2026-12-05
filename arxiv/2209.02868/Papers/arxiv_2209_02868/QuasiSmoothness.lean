module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fumio Hazama, "Construction of smooth rhythms
through a monotone invariant measure", arXiv:2209.02868 (v1), https://arxiv.org/abs/2209.02868v1.
Original paper copyright (c) 2022 Fumio Hazama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import Papers.arxiv_2209_02868.RhythmAveraging
public import Papers.arxiv_2209_02868.StablePoints

/-!
# Characterization of Quasi-Smooth Rhythms and Equivalence with Smoothness

This module formalizes Lemma 4.1, Theorem 4.1, Theorem 4.2, and concrete witnesses from Section 4
("Main theorem and its proof") of Fumio Hazama, *Construction of smooth rhythms through a monotone
invariant measure* (`arXiv:2209.02868v1`), building on `Papers.arxiv_2209_02868.StablePoints` and
`Papers.arxiv_2209_02868.RhythmAveraging`:

1. **Max-marked dynamics and periodic points of `deformationMap`** (Lemma 4.1 & Theorem 4.1):
   among marked differences $\boldsymbol{D} \in m\mathbf{D}_N^n$ ($3 \le n$) of width at most $1$,
   `IsMaxMarked` is preserved under iteration, non-max-marked points are never periodic, and
   $Per(\mathbf{Def}_N^n)$ consists precisely of the max-marked points of width at most $1$
   (with $\boldsymbol{D}^{(n(n - 1))} = \boldsymbol{D}$).
2. **Characterization of quasi-smoothness, equivalence with smoothness, and convergence**
   (Theorems 4.1 & 4.2): a marked rhythm $\boldsymbol{A} \in m\mathbf{R}_N^n$ is quasi-smooth if
   and only if $\Delta(\boldsymbol{A})$ has width at most $1$ and is max-marked; a rhythm
   $\boldsymbol{a} \in \mathbf{R}_N^n$ is smooth if and only if it is quasi-smooth; and every
   rhythm reaches a smooth rhythm along its `reformationMap` trajectory starting from
   $\iota_0(\boldsymbol{a})$.
3. **Concrete witnesses on $m\mathbf{R}_8^3$ and $m\mathbf{R}_7^4$**: explicit verification of
   non-smoothness of $(0, 1, 2)$, smoothness and marked quasi-smoothness of $(2, (5, 7, 2))$,
   failure of marked quasi-smoothness at marker $1$ for $(5, 7, 2)$, and a non-degenerate witness
   in $m\mathbf{R}_7^4$ ($n = 4 > 3$).

## Main declarations

- `Papers.arxiv_2209_02868.IsMaxMarked.iterate_of_markedDiffWidth_le_one`,
  `Papers.arxiv_2209_02868.not_mem_periodicPts_of_markedDiffWidth_le_one_of_not_isMaxMarked`:
  preservation of `IsMaxMarked` on width-one orbits and non-periodicity of non-max-marked points
  (Lemma 4.1).
- `Papers.arxiv_2209_02868.deformationMap_iterate_mul_pred_eq_self`,
  `Papers.arxiv_2209_02868.mem_periodicPts_deformationMap_iff`,
  `Papers.arxiv_2209_02868.isQuasiSmoothMarked_iff`: periodicity bound
  $\boldsymbol{D}^{(n(n - 1))} = \boldsymbol{D}$, characterization of $Per(\mathbf{Def}_N^n)$,
  and characterization of quasi-smooth marked rhythms (Theorem 4.1).
- `Papers.arxiv_2209_02868.isSmooth_iff_isQuasiSmooth`,
  `Papers.arxiv_2209_02868.exists_iterate_reformationMap_snd_isSmooth`: equivalence of smoothness
  and quasi-smoothness and iterative construction of smooth rhythms via `reformationMap`
  (Theorem 4.2).
- `Papers.arxiv_2209_02868.isMaxMarked_iff_forall_le` and concrete witnesses on $m\mathbf{R}_8^3$
  and $m\mathbf{R}_7^4$.

## Source correspondence

Formalization of Lemma 4.1, Theorem 4.1, and Theorem 4.2 (lines 673–742) of
`rhythm_paper_another_smooth_ver2.tex` (`arXiv:2209.02868v1`):

- Lemma 4.1 (`lines 673–683`):
  `Papers.arxiv_2209_02868.IsMaxMarked.iterate_of_markedDiffWidth_le_one`,
  `Papers.arxiv_2209_02868.not_mem_periodicPts_of_markedDiffWidth_le_one_of_not_isMaxMarked`.
- Theorem 4.1 (`lines 687–725`, including $\boldsymbol{D}^{(n(n - 1))} = \boldsymbol{D}$ at
  line 721): `Papers.arxiv_2209_02868.deformationMap_iterate_mul_pred_eq_self`,
  `Papers.arxiv_2209_02868.mem_periodicPts_deformationMap_iff`,
  `Papers.arxiv_2209_02868.isQuasiSmoothMarked_iff`.
- Theorem 4.2 (`lines 731–741`, eq. (4.3)):
  `Papers.arxiv_2209_02868.isSmooth_iff_isQuasiSmooth`,
  `Papers.arxiv_2209_02868.exists_iterate_reformationMap_snd_isSmooth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02868

/-! ### Max-marked dynamics and periodic points of `deformationMap` and `reformationMap` -/

section PeriodicCharacterization

/-- Every marked difference $\boldsymbol{D} \in m\mathbf{D}_N^n$ ($3 \le n$) of width at most $1$
that is max-marked remains max-marked at every forward iterate $\boldsymbol{D}^{(\ell)}$ under
`deformationMap`. -/
theorem IsMaxMarked.iterate_of_markedDiffWidth_le_one {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hw : markedDiffWidth D ≤ 1) (hmax : IsMaxMarked D) (ℓ : ℕ) :
    IsMaxMarked ((deformationMap hn)^[ℓ] D) := by
  have hDst : IsMeasureStablePt markedDiffMeasure (deformationMap hn) D :=
    (mem_stablePts_iff _ _ _).mp (mem_stablePts_of_markedDiffWidth_le_one hn hw)
  induction ℓ with
  | zero => exact hmax
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply']
    exact (isMaxMarked_step_of_isMeasureInvariantPt hn
      (hDst.isMeasureInvariantPt_iterate ℓ) ih).2.1

/-- A marked difference $\boldsymbol{D} \in m\mathbf{D}_N^n$ ($3 \le n$) of width at most $1$ that
is not max-marked cannot be a periodic point of `deformationMap`. -/
theorem not_mem_periodicPts_of_markedDiffWidth_le_one_of_not_isMaxMarked {N n : ℕ} (hn : 3 ≤ n)
    {D : MarkedDiff N n} (hw : markedDiffWidth D ≤ 1) (hnot : ¬ IsMaxMarked D) :
    D ∉ Function.periodicPts (deformationMap hn) := by
  rintro ⟨p, hp_pos, hp_eq⟩
  have hD : D ∈ stablePts markedDiffMeasure (deformationMap hn) :=
    mem_stablePts_of_markedDiffWidth_le_one hn hw
  obtain ⟨r, hr_max⟩ := exists_iterate_isMaxMarked_of_mem_stablePts hn hD
  have hwr : markedDiffWidth ((deformationMap hn)^[r] D) ≤ 1 := by
    rw [markedDiffWidth_iterate_eq_of_mem_stablePts hn hD r]
    exact hw
  have hle : r ≤ p * (r + 1) := by nlinarith
  let m : ℕ := p * (r + 1) - r
  have hmax_mul : IsMaxMarked ((deformationMap hn)^[p * (r + 1)] D) := by
    have hsplit : p * (r + 1) = m + r := (Nat.sub_add_cancel hle).symm
    rw [hsplit, Function.iterate_add_apply]
    exact hr_max.iterate_of_markedDiffWidth_le_one hn hwr m
  have hfix : (deformationMap hn)^[p * (r + 1)] D = D := by
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate hp_eq (r + 1)
  rw [hfix] at hmax_mul
  exact hnot hmax_mul

private lemma iterate_snd_entry_of_width_le_one_of_isMaxMarked {N n : ℕ} (hn : 3 ≤ n)
    {D : MarkedDiff N n} (hw : markedDiffWidth D ≤ 1) (hmax : IsMaxMarked D) :
    ∀ m : ℕ, m ≤ n - 1 →
      ((deformationMap hn)^[m] D).2.entry (addInt D.1 (m : ℤ)) = D.2.entry D.1 ∧
        (∀ s : ℕ, s < m →
          ((deformationMap hn)^[m] D).2.entry (addInt D.1 (s : ℤ)) =
            D.2.entry (addInt D.1 ((s + 1 : ℕ) : ℤ))) ∧
        (∀ s : ℕ, m < s → s < n →
          ((deformationMap hn)^[m] D).2.entry (addInt D.1 (s : ℤ)) =
            D.2.entry (addInt D.1 (s : ℤ)))
  | 0, _ =>
    ⟨by simp, fun _ hs ↦ absurd hs (Nat.not_lt_zero _), fun _ _ _ ↦ rfl⟩
  | m + 1, hm1 => by
    obtain ⟨ih_mark, ih_lt, ih_gt⟩ :=
      iterate_snd_entry_of_width_le_one_of_isMaxMarked hn hw hmax m (by omega)
    have hDst : IsMeasureStablePt markedDiffMeasure (deformationMap hn) D :=
      (mem_stablePts_iff _ _ _).mp (mem_stablePts_of_markedDiffWidth_le_one hn hw)
    let F := (deformationMap hn)^[m] D
    have hF_inv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) F :=
      hDst.isMeasureInvariantPt_iterate m
    have hF_max : IsMaxMarked F := hmax.iterate_of_markedDiffWidth_le_one hn hw m
    have hF_step : (deformationMap hn F).2 = adjacentSwap F.1 F.2 :=
      congrArg Prod.snd (isMaxMarked_step_of_isMeasureInvariantPt hn hF_inv hF_max).1
    have hF_fst : F.1 = addInt D.1 (m : ℤ) := deformationMap_iterate_fst hn D m
    have hF_succ : addInt F.1 1 = addInt D.1 ((m + 1 : ℕ) : ℤ) := by
      rw [hF_fst, addInt_add]
      congr 1
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · rw [hF_step, ← hF_succ, adjacentSwap_entry_succ, hF_fst, ih_mark]
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | rfl
      · have hs1 : addInt D.1 (s : ℤ) ≠ F.1 := by
          rw [hF_fst]
          intro heq
          have hsm := addInt_natCast_inj_of_lt D.1 (by omega) (by omega) heq
          omega
        have hs2 : addInt D.1 (s : ℤ) ≠ addInt F.1 1 := by
          rw [hF_succ]
          intro heq
          have hsm := addInt_natCast_inj_of_lt D.1 (by omega) (by omega) heq
          omega
        rw [hF_step, adjacentSwap_entry_of_ne F.1 F.2 hs1 hs2, ih_lt s hslt]
      · rw [hF_step, ← hF_fst, adjacentSwap_entry_self, hF_succ]
        exact ih_gt (s + 1) (by omega) (by omega)
    · intro s hms hs_lt
      have hs1 : addInt D.1 (s : ℤ) ≠ F.1 := by
        rw [hF_fst]
        intro heq
        have hsm := addInt_natCast_inj_of_lt D.1 hs_lt (by omega) heq
        omega
      have hs2 : addInt D.1 (s : ℤ) ≠ addInt F.1 1 := by
        rw [hF_succ]
        intro heq
        have hsm := addInt_natCast_inj_of_lt D.1 hs_lt (by omega) heq
        omega
      rw [hF_step, adjacentSwap_entry_of_ne F.1 F.2 hs1 hs2, ih_gt s (by omega) hs_lt]

private lemma iterate_pred_snd_entry {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hw : markedDiffWidth D ≤ 1) (hmax : IsMaxMarked D) (i : Fin n) :
    ((deformationMap hn)^[n - 1] D).2.entry i = D.2.entry (addInt i 1) := by
  obtain ⟨hmark, hlt, -⟩ :=
    iterate_snd_entry_of_width_le_one_of_isMaxMarked hn hw hmax (n - 1) le_rfl
  let s : ℕ := (i - D.1).val
  have hs_lt : s < n := (i - D.1).isLt
  have hs_eq : addInt D.1 (s : ℤ) = i := by
    have : NeZero n := ⟨by omega⟩
    dsimp only [s]
    rw [addInt_coe, add_sub_cancel]
  have hs_succ : addInt D.1 ((s + 1 : ℕ) : ℤ) = addInt i 1 := by
    rw [← hs_eq, addInt_add]
    congr 1
  conv_lhs => rw [← hs_eq]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs_lt) with hslt | hseq
  · rw [hlt s hslt, hs_succ]
  · rw [hseq, hmark]
    have hn_eq : ((s + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [← hs_succ, hn_eq, addInt_natCast_self]

/-- Every max-marked difference $\boldsymbol{D} \in m\mathbf{D}_N^n$ ($3 \le n$) of width at most
$1$ satisfies $\boldsymbol{D}^{(n(n - 1))} = \boldsymbol{D}$ under `deformationMap`. -/
theorem deformationMap_iterate_mul_pred_eq_self {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hw : markedDiffWidth D ≤ 1) (hmax : IsMaxMarked D) :
    (deformationMap hn)^[n * (n - 1)] D = D := by
  have hD : D ∈ stablePts markedDiffMeasure (deformationMap hn) :=
    mem_stablePts_of_markedDiffWidth_le_one hn hw
  let G : MarkedDiff N n → MarkedDiff N n := (deformationMap hn)^[n - 1]
  have hG_iter : ∀ t : ℕ, ∀ i : Fin n,
      (G^[t] D).2.entry i = D.2.entry (addInt i (t : ℤ)) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      have hGt_eq : G^[t] D = (deformationMap hn)^[(n - 1) * t] D := by
        dsimp only [G]
        rw [Function.iterate_mul]
      have hwt : markedDiffWidth (G^[t] D) ≤ 1 := by
        rw [hGt_eq, markedDiffWidth_iterate_eq_of_mem_stablePts hn hD]
        exact hw
      have hmaxt : IsMaxMarked (G^[t] D) := by
        rw [hGt_eq]
        exact hmax.iterate_of_markedDiffWidth_le_one hn hw ((n - 1) * t)
      rw [Function.iterate_succ_apply', iterate_pred_snd_entry hn hwt hmaxt i, ih (addInt i 1),
        addInt_add]
      congr 2
      push_cast
      ring
  apply Prod.ext
  · rw [deformationMap_iterate_fst]
    have hmul : ((n * (n - 1) : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) * (n : ℤ) := by
      push_cast
      ring
    rw [hmul, addInt_mul_natCast_self]
  · apply RhythmDiff.ext
    funext i
    have hmul : n * (n - 1) = (n - 1) * n := Nat.mul_comm n (n - 1)
    rw [hmul, Function.iterate_mul]
    change (G^[n] D).2.entry i = D.2.entry i
    rw [hG_iter n i, addInt_natCast_self]

/-- Characterization of periodic points of `deformationMap`: for $3 \le n$, a marked difference
$\boldsymbol{D} \in m\mathbf{D}_N^n$ is periodic under `deformationMap` if and only if
$w(\boldsymbol{D}) \le 1$ and $\boldsymbol{D}$ is max-marked. -/
theorem mem_periodicPts_deformationMap_iff {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    D ∈ Function.periodicPts (deformationMap hn) ↔ markedDiffWidth D ≤ 1 ∧ IsMaxMarked D := by
  constructor
  · intro hper
    have hD : D ∈ stablePts markedDiffMeasure (deformationMap hn) :=
      periodicPts_subset_stablePts (isMonotoneMeasure_markedDiffMeasure hn) hper
    have hw : markedDiffWidth D ≤ 1 := markedDiffWidth_le_one_of_mem_stablePts hn hD
    refine ⟨hw, ?_⟩
    by_contra hnot
    exact not_mem_periodicPts_of_markedDiffWidth_le_one_of_not_isMaxMarked hn hw hnot hper
  · rintro ⟨hw, hmax⟩
    refine ⟨n * (n - 1), Nat.mul_pos (by omega) (by omega), ?_⟩
    exact deformationMap_iterate_mul_pred_eq_self hn hw hmax

/-- Characterization of quasi-smooth marked rhythms: for $3 \le n$, a marked rhythm
$\boldsymbol{A} \in m\mathbf{R}_N^n$ is quasi-smooth if and only if its marked difference
$\Delta(\boldsymbol{A})$ has width at most $1$ and is max-marked. -/
theorem isQuasiSmoothMarked_iff {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    IsQuasiSmoothMarked hn A ↔
      markedDiffWidth (markedDiff A) ≤ 1 ∧ IsMaxMarked (markedDiff A) := by
  rw [isQuasiSmoothMarked_iff_mem_periodicPts, mem_periodicPts_reformationMap_iff,
    mem_periodicPts_deformationMap_iff]

end PeriodicCharacterization

/-! ### Equivalence of smoothness and quasi-smoothness and iterative construction -/

section MainEquivalence

/-- For $3 \le n$, a rhythm $\boldsymbol{a} \in \mathbf{R}_N^n$ is smooth if and only if it is
quasi-smooth. -/
theorem isSmooth_iff_isQuasiSmooth {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    IsSmooth hn a ↔ IsQuasiSmooth hn a := by
  rw [isSmooth_iff_diffWidth_le_one, isQuasiSmooth_iff_exists]
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := exists_entry_eq_diffMax (by omega : 1 ≤ n) (rhythmDiff a)
    refine ⟨k, (isQuasiSmoothMarked_iff hn (markInclusion k a)).mpr ⟨?_, ?_⟩⟩
    · simpa [markedDiffWidth_def] using hw
    · simpa [markedDiffMax_def] using hk
  · rintro ⟨k, hk⟩
    have hw := ((isQuasiSmoothMarked_iff hn (markInclusion k a)).mp hk).1
    simpa [markedDiffWidth_def] using hw

/-- For $3 \le n$ and any rhythm $\boldsymbol{a} \in \mathbf{R}_N^n$, there exists
$\ell \in \mathbb{N}$ such that the rhythm part of the $\ell$-th `reformationMap` iterate of
$\iota_0(\boldsymbol{a})$ is smooth. -/
theorem exists_iterate_reformationMap_snd_isSmooth {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    ∃ ℓ : ℕ, IsSmooth hn (((reformationMap hn)^[ℓ] (markInclusion ⟨0, by omega⟩ a)).2) := by
  obtain ⟨ℓ, hper⟩ :=
    exists_iterate_mem_periodicPts (reformationMap hn) (markInclusion ⟨0, by omega⟩ a)
  let B := (reformationMap hn)^[ℓ] (markInclusion ⟨0, by omega⟩ a)
  have hqsB : IsQuasiSmoothMarked hn B := (isQuasiSmoothMarked_iff_mem_periodicPts hn B).mpr hper
  have hqs : IsQuasiSmooth hn B.2 :=
    (isQuasiSmooth_iff_exists hn B.2).mpr ⟨B.1, by rwa [markInclusion_def]⟩
  exact ⟨ℓ, (isSmooth_iff_isQuasiSmooth hn B.2).mpr hqs⟩

end MainEquivalence

/-! ### Decidable max-marked criterion and concrete witnesses on $m\mathbf{R}_8^3$ and
$m\mathbf{R}_7^4$ -/

section ConcreteWitnesses

/-- A marked difference $\boldsymbol{D} = (k, \boldsymbol{d}) \in m\mathbf{D}_N^n$ is max-marked if
and only if every entry of $\boldsymbol{d}$ is at most the marked entry $d_k$. -/
theorem isMaxMarked_iff_forall_le {N n : ℕ} (D : MarkedDiff N n) :
    IsMaxMarked D ↔ ∀ i : Fin n, (D.2.entry i).val ≤ (D.2.entry D.1).val := by
  rw [isMaxMarked_iff, markedDiffMax_def]
  constructor
  · intro hmax i
    have hle : ((D.2.entry i).val : ℤ) ≤ ((D.2.entry D.1).val : ℤ) :=
      (entry_le_diffMax D.2 i).trans_eq hmax.symm
    exact Nat.cast_le.mp hle
  · intro hle
    obtain ⟨j, hj⟩ := exists_entry_eq_diffMax (Nat.succ_le_of_lt D.1.pos) D.2
    have hge : diffMax D.2 ≤ ((D.2.entry D.1).val : ℤ) := by
      rw [← hj]
      exact Nat.cast_le.mpr (hle j)
    exact le_antisymm (entry_le_diffMax D.2 D.1) hge

/-- The initial rhythm $(0, 1, 2) \in \mathbf{R}_8^3$ of `exampleMarkedRhythm83` is not smooth
(its difference vector $(6, 1, 1)$ has width $5 > 1$). -/
theorem not_isSmooth_exampleMarkedRhythm83_snd :
    ¬ IsSmooth (by decide : 3 ≤ 3) exampleMarkedRhythm83.2 := by
  rw [isSmooth_iff_diffWidth_le_one, diffWidth_le_iff (by decide : 1 ≤ 3)]
  decide

/-- The initial rhythm $(0, 1, 2) \in \mathbf{R}_8^3$ of `exampleMarkedRhythm83` is not
quasi-smooth. -/
theorem not_isQuasiSmooth_exampleMarkedRhythm83_snd :
    ¬ IsQuasiSmooth (by decide : 3 ≤ 3) exampleMarkedRhythm83.2 := by
  rw [← isSmooth_iff_isQuasiSmooth]
  exact not_isSmooth_exampleMarkedRhythm83_snd

/-- The second `reformationMap` iterate `exampleMarkedRhythm83Two` $= (2, (5, 7, 2)) \in
m\mathbf{R}_8^3$ is a quasi-smooth marked rhythm. -/
theorem isQuasiSmoothMarked_exampleMarkedRhythm83Two :
    IsQuasiSmoothMarked (by decide : 3 ≤ 3) exampleMarkedRhythm83Two := by
  rw [isQuasiSmoothMarked_iff, markedDiffWidth_def, markedDiff_snd,
    diffWidth_le_iff (by decide : 1 ≤ 3), isMaxMarked_iff_forall_le, markedDiff_fst, markedDiff_snd]
  decide

/-- The rhythm $(5, 7, 2) \in \mathbf{R}_8^3$ of `exampleMarkedRhythm83Two` is smooth (its
difference vector $(3, 2, 3)$ has width $1$). -/
theorem isSmooth_exampleMarkedRhythm83Two_snd :
    IsSmooth (by decide : 3 ≤ 3) exampleMarkedRhythm83Two.2 := by
  rw [isSmooth_iff_diffWidth_le_one, diffWidth_le_iff (by decide : 1 ≤ 3)]
  decide

/-- Marking the smooth rhythm $(5, 7, 2) \in \mathbf{R}_8^3$ at index $1$ (where the difference
entry is $2 < 3 = \max(3, 2, 3)$) yields a marked rhythm that is not quasi-smooth, demonstrating
sharpness of `IsMaxMarked` in `isQuasiSmoothMarked_iff`. -/
theorem not_isQuasiSmoothMarked_markInclusion_one_example83Two :
    ¬ IsQuasiSmoothMarked (by decide : 3 ≤ 3) (markInclusion 1 exampleMarkedRhythm83Two.2) := by
  rw [isQuasiSmoothMarked_iff, isMaxMarked_iff_forall_le, markedDiff_fst, markedDiff_snd,
    markInclusion_fst, markInclusion_snd]
  rintro ⟨-, hmax⟩
  exact absurd hmax (by decide)

/-- Non-degenerate marked rhythm $(0, (2, 4, 5, 0)) \in m\mathbf{R}_7^4$ ($n = 4 > 3$), whose
cyclic differences $(2, 2, 1, 2)$ have width $1$ and attain their maximum $2$ at index $0$. -/
def exampleMarkedRhythm74 : MarkedRhythm 7 4 :=
  (0, Rhythm.mkOfPosDiff
    (fun i ↦ if i = 0 then 2 else if i = 1 then 4 else if i = 2 then 5 else 0)
    (by decide) (by decide))

/-- The marked rhythm `exampleMarkedRhythm74` $\in m\mathbf{R}_7^4$ ($n = 4 > 3$) is
quasi-smooth. -/
theorem isQuasiSmoothMarked_exampleMarkedRhythm74 :
    IsQuasiSmoothMarked (by decide : 3 ≤ 4) exampleMarkedRhythm74 := by
  rw [isQuasiSmoothMarked_iff, markedDiffWidth_def, markedDiff_snd,
    diffWidth_le_iff (by decide : 1 ≤ 4), isMaxMarked_iff_forall_le, markedDiff_fst, markedDiff_snd]
  decide

/-- The underlying rhythm $(2, 4, 5, 0) \in \mathbf{R}_7^4$ of `exampleMarkedRhythm74` is
smooth. -/
theorem isSmooth_exampleMarkedRhythm74_snd :
    IsSmooth (by decide : 3 ≤ 4) exampleMarkedRhythm74.2 := by
  rw [isSmooth_iff_diffWidth_le_one, diffWidth_le_iff (by decide : 1 ≤ 4)]
  decide

end ConcreteWitnesses

end Papers.arxiv_2209_02868
