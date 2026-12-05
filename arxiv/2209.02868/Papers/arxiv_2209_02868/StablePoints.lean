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

public import Papers.arxiv_2209_02868.InvariantMeasure
public import Papers.arxiv_2209_02868.SmoothRhythm

/-!
# Stable Marked Differences and Width-One Characterization

This module formalizes Proposition 4.1, Definition 4.1 (1), Corollary 4.1, and Proposition 4.2 of
Fumio Hazama, *Construction of smooth rhythms through a monotone invariant measure*
(`arXiv:2209.02868v1`):

1. **Local action of `deformationMap` on measure-invariant points**: when a marked difference
   $\boldsymbol{D} = (k, \boldsymbol{d}) \in m\mathbf{D}_N^n$ ($3 \le n$) is
   $(\mu_{m\mathbf{D}}, Def)$-invariant, $|d_k - d_{k+_n 1}| \le 1$, and $Def(k, \boldsymbol{d})$
   either fixes $\boldsymbol{d}$ (when $d_{k+_n 1} = d_k + 1$) or applies the adjacent
   transposition $ad_k$ (when $d_{k+_n 1} = d_k - 1$ or $d_{k+_n 1} = d_k$).
2. **Content invariance along stable orbits**: along the forward orbit of any
   $\mu_{m\mathbf{D}}$-stable marked difference $\boldsymbol{D} \in St(\mu_{m\mathbf{D}})$, the
   multiset content $Cont(\boldsymbol{D}^{(\ell)})$, maximum entry, and width are preserved.
3. **Width-one characterization of stable marked differences**: every
   $\mu_{m\mathbf{D}}$-stable marked difference reaches a max-marked iterate under iteration of
   `deformationMap`, and $\boldsymbol{D} \in St(\mu_{m\mathbf{D}})$ if and only if
   $w(\boldsymbol{D}) \le 1$.

## Main declarations

- `Papers.arxiv_2209_02868.abs_entry_sub_le_one_of_isMeasureInvariantPt`,
  `Papers.arxiv_2209_02868.deformationMap_eq_of_entry_succ_eq_add_one`,
  `Papers.arxiv_2209_02868.deformationMap_eq_adjacentSwap_of_sub_one_or_eq`,
  `Papers.arxiv_2209_02868.isMeasureInvariantPt_markedDiffMeasure_dichotomy`: local structure of
  `Papers.arxiv_2209_02868.deformationMap` at $(\mu_{m\mathbf{D}}, Def)$-invariant points.
- `Papers.arxiv_2209_02868.deformationMap_iterate_fst`,
  `Papers.arxiv_2209_02868.markedDiffContent_deformationMap_eq_of_isMeasureInvariantPt`,
  `Papers.arxiv_2209_02868.markedDiffContent_iterate_eq_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.markedDiffMax_iterate_eq_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.markedDiffWidth_iterate_eq_of_mem_stablePts`: marker progression and
  constancy of content, maximum, and width along stable orbits.
- `Papers.arxiv_2209_02868.isMaxMarked_step_of_isMeasureInvariantPt`,
  `Papers.arxiv_2209_02868.exists_iterate_isMaxMarked_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.markedDiffWidth_le_one_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.mem_stablePts_of_markedDiffWidth_le_one`,
  `Papers.arxiv_2209_02868.mem_stablePts_markedDiffMeasure_iff`: characterization of
  $St(\mu_{m\mathbf{D}})$ by $w(\boldsymbol{D}) \le 1$.

## Source correspondence

Formalization of Proposition 4.1, Definition 4.1 (1), Corollary 4.1, and Proposition 4.2
(lines 607–660) of `rhythm_paper_another_smooth_ver2.tex`
(`arXiv:2209.02868v1`):

- Proposition 4.1 (`lines 607–624`, eqs. (4.1)–(4.2)):
  `Papers.arxiv_2209_02868.abs_entry_sub_le_one_of_isMeasureInvariantPt`,
  `Papers.arxiv_2209_02868.deformationMap_eq_of_entry_succ_eq_add_one`,
  `Papers.arxiv_2209_02868.deformationMap_eq_adjacentSwap_of_sub_one_or_eq`,
  `Papers.arxiv_2209_02868.isMeasureInvariantPt_markedDiffMeasure_dichotomy`.
- Definition 4.1 (1) & Corollary 4.1 (`lines 629–646`):
  `Papers.arxiv_2209_02868.deformationMap_iterate_fst`,
  `Papers.arxiv_2209_02868.markedDiffContent_deformationMap_eq_of_isMeasureInvariantPt`,
  `Papers.arxiv_2209_02868.markedDiffContent_iterate_eq_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.markedDiffMax_iterate_eq_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.markedDiffWidth_iterate_eq_of_mem_stablePts`.
- Proposition 4.2 (`lines 651–660`):
  `Papers.arxiv_2209_02868.isMaxMarked_step_of_isMeasureInvariantPt`,
  `Papers.arxiv_2209_02868.exists_iterate_isMaxMarked_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.markedDiffWidth_le_one_of_mem_stablePts`,
  `Papers.arxiv_2209_02868.mem_stablePts_of_markedDiffWidth_le_one`,
  `Papers.arxiv_2209_02868.mem_stablePts_markedDiffMeasure_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02868

/-! ### Local behavior of `deformationMap` on measure-invariant points -/

section InvariantPtStructure

/-- If $\boldsymbol{D} = (k, \boldsymbol{d}) \in m\mathbf{D}_N^n$ ($3 \le n$) is invariant with
respect to `markedDiffMeasure` under `deformationMap`, then its adjacent entries at $k$ and
$k +_n 1$ differ by at most $1$. -/
theorem abs_entry_sub_le_one_of_isMeasureInvariantPt {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hInv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) D) :
    |((D.2.entry D.1).val : ℤ) - ((D.2.entry (addInt D.1 1)).val : ℤ)| ≤ 1 :=
  (isMeasureInvariantPt_markedDiffMeasure_iff hn D).mp hInv

/-- When $3 \le n$ and $d_{k+_n 1} = d_k + 1$, `deformationMap` advances the marker from $k$ to
$k +_n 1$ and leaves the difference vector $\boldsymbol{d}$ unchanged. -/
theorem deformationMap_eq_of_entry_succ_eq_add_one {N n : ℕ} (hn : 3 ≤ n) (k : Fin n)
    (d : RhythmDiff N n) (hsucc : ((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) + 1) :
    deformationMap hn (k, d) = (addInt k 1, d) := by
  apply Prod.ext
  · exact deformationMap_fst hn (k, d)
  · apply RhythmDiff.ext
    funext i
    by_cases hi1 : i = k
    · rw [hi1]
      apply Fin.ext
      have hself := coe_deformationMap_snd_entry_self hn (k, d)
      dsimp only at hself ⊢
      rw [← Nat.cast_inj (R := ℤ), hself, ← Int.cast_add, rat_floor_intCast_div_two]
      omega
    · by_cases hi2 : i = addInt k 1
      · rw [hi2]
        apply Fin.ext
        have hself := coe_deformationMap_snd_entry_succ hn (k, d)
        dsimp only at hself ⊢
        rw [← Nat.cast_inj (R := ℤ), hself, ← Int.cast_add, rat_ceil_intCast_div_two]
        omega
      · exact deformationMap_snd_entry_of_ne hn (k, d) hi1 hi2

/-- When $3 \le n$ and either $d_{k+_n 1} = d_k - 1$ or $d_{k+_n 1} = d_k$, `deformationMap`
advances the marker from $k$ to $k +_n 1$ and applies the adjacent coordinate transposition
`adjacentSwap` at $k$. -/
theorem deformationMap_eq_adjacentSwap_of_sub_one_or_eq {N n : ℕ} (hn : 3 ≤ n) (k : Fin n)
    (d : RhythmDiff N n)
    (h : ((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) - 1 ∨
      d.entry (addInt k 1) = d.entry k) :
    deformationMap hn (k, d) = (addInt k 1, adjacentSwap k d) := by
  have hval : ((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) - 1 ∨
      ((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) :=
    h.imp id (fun heq ↦ by rw [heq])
  apply Prod.ext
  · exact deformationMap_fst hn (k, d)
  · apply RhythmDiff.ext
    funext i
    by_cases hi1 : i = k
    · rw [hi1]
      apply Fin.ext
      have hself := coe_deformationMap_snd_entry_self hn (k, d)
      dsimp only at hself
      rw [adjacentSwap_entry_self, ← Nat.cast_inj (R := ℤ), hself, ← Int.cast_add,
        rat_floor_intCast_div_two]
      rcases hval with hsub | heq <;> omega
    · by_cases hi2 : i = addInt k 1
      · rw [hi2]
        apply Fin.ext
        have hself := coe_deformationMap_snd_entry_succ hn (k, d)
        dsimp only at hself
        rw [adjacentSwap_entry_succ, ← Nat.cast_inj (R := ℤ), hself, ← Int.cast_add,
          rat_ceil_intCast_div_two]
        rcases hval with hsub | heq <;> omega
      · rw [deformationMap_snd_entry_of_ne hn (k, d) hi1 hi2, adjacentSwap_entry_of_ne k d hi1 hi2]

/-- Dichotomy for $(\mu_{m\mathbf{D}}, Def)$-invariant marked differences $(k, \boldsymbol{d})$
($3 \le n$): $|d_k - d_{k+_n 1}| \le 1$, and either $d_{k+_n 1} = d_k + 1$ with
$Def(k, \boldsymbol{d}) = (k +_n 1, \boldsymbol{d})$, or $d_{k+_n 1} \in \{d_k - 1, d_k\}$ with
$Def(k, \boldsymbol{d}) = (k +_n 1, ad_k(\boldsymbol{d}))$. -/
theorem isMeasureInvariantPt_markedDiffMeasure_dichotomy {N n : ℕ} (hn : 3 ≤ n) {k : Fin n}
    {d : RhythmDiff N n}
    (hInv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) (k, d)) :
    |((d.entry k).val : ℤ) - ((d.entry (addInt k 1)).val : ℤ)| ≤ 1 ∧
      ((((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) + 1 ∧
          deformationMap hn (k, d) = (addInt k 1, d)) ∨
        ((((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) - 1 ∨
            d.entry (addInt k 1) = d.entry k) ∧
          deformationMap hn (k, d) = (addInt k 1, adjacentSwap k d))) := by
  have habs := abs_entry_sub_le_one_of_isMeasureInvariantPt hn hInv
  refine ⟨habs, ?_⟩
  have hbounds : -1 ≤ ((d.entry k).val : ℤ) - ((d.entry (addInt k 1)).val : ℤ) ∧
      ((d.entry k).val : ℤ) - ((d.entry (addInt k 1)).val : ℤ) ≤ 1 := abs_le.mp habs
  have hcases : ((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) + 1 ∨
      ((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) - 1 ∨
      ((d.entry (addInt k 1)).val : ℤ) = ((d.entry k).val : ℤ) := by omega
  rcases hcases with hadd | hsub | heq
  · exact Or.inl ⟨hadd, deformationMap_eq_of_entry_succ_eq_add_one hn k d hadd⟩
  · exact Or.inr ⟨Or.inl hsub,
      deformationMap_eq_adjacentSwap_of_sub_one_or_eq hn k d (Or.inl hsub)⟩
  · have hentry : d.entry (addInt k 1) = d.entry k := Fin.ext (Nat.cast_inj.mp heq)
    exact Or.inr ⟨Or.inr hentry,
      deformationMap_eq_adjacentSwap_of_sub_one_or_eq hn k d (Or.inr hentry)⟩

end InvariantPtStructure

/-! ### Iterated markers and content invariance along stable orbits -/

section ContentInvariance

/-- Iterating `deformationMap` $\ell$ times shifts the marker of
$\boldsymbol{D} \in m\mathbf{D}_N^n$ by $\ell$ modulo $n$. -/
@[simp]
theorem deformationMap_iterate_fst {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) (ℓ : ℕ) :
    ((deformationMap hn)^[ℓ] D).1 = addInt D.1 (ℓ : ℤ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', deformationMap_fst, ih, addInt_add]
    congr 1

/-- At any $(\mu_{m\mathbf{D}}, Def)$-invariant marked difference $\boldsymbol{D}$ ($3 \le n$),
applying `deformationMap` once preserves `markedDiffContent`. -/
theorem markedDiffContent_deformationMap_eq_of_isMeasureInvariantPt {N n : ℕ} (hn : 3 ≤ n)
    {D : MarkedDiff N n}
    (hInv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) D) :
    markedDiffContent (deformationMap hn D) = markedDiffContent D := by
  rcases D with ⟨k, d⟩
  obtain ⟨-, ⟨-, hdef⟩ | ⟨-, hdef⟩⟩ := isMeasureInvariantPt_markedDiffMeasure_dichotomy hn hInv
  · rw [hdef, markedDiffContent_mk, markedDiffContent_mk]
  · rw [hdef, markedDiffContent_mk, markedDiffContent_mk, diffContent_adjacentSwap]

/-- For any $\mu_{m\mathbf{D}}$-stable marked difference $\boldsymbol{D} \in St(\mu_{m\mathbf{D}})$
($3 \le n$) and any $\ell \in \mathbb{N}$, the $\ell$-th iterate under `deformationMap` has the
same multiset content as $\boldsymbol{D}$. -/
theorem markedDiffContent_iterate_eq_of_mem_stablePts {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hD : D ∈ stablePts markedDiffMeasure (deformationMap hn)) (ℓ : ℕ) :
    markedDiffContent ((deformationMap hn)^[ℓ] D) = markedDiffContent D := by
  rw [mem_stablePts_iff] at hD
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply',
      markedDiffContent_deformationMap_eq_of_isMeasureInvariantPt hn
        (hD.isMeasureInvariantPt_iterate ℓ),
      ih]

/-- For any $\mu_{m\mathbf{D}}$-stable marked difference $\boldsymbol{D} \in St(\mu_{m\mathbf{D}})$
($3 \le n$) and any $\ell \in \mathbb{N}$, `markedDiffMax` is preserved at the $\ell$-th iterate
under `deformationMap`. -/
theorem markedDiffMax_iterate_eq_of_mem_stablePts {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hD : D ∈ stablePts markedDiffMeasure (deformationMap hn)) (ℓ : ℕ) :
    markedDiffMax ((deformationMap hn)^[ℓ] D) = markedDiffMax D := by
  rw [markedDiffMax_def, markedDiffMax_def]
  apply diffMax_eq_of_diffContent_eq
  rw [← markedDiffContent_def, ← markedDiffContent_def]
  exact markedDiffContent_iterate_eq_of_mem_stablePts hn hD ℓ

/-- For any $\mu_{m\mathbf{D}}$-stable marked difference $\boldsymbol{D} \in St(\mu_{m\mathbf{D}})$
($3 \le n$) and any $\ell \in \mathbb{N}$, `markedDiffWidth` is preserved at the $\ell$-th iterate
under `deformationMap`. -/
theorem markedDiffWidth_iterate_eq_of_mem_stablePts {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hD : D ∈ stablePts markedDiffMeasure (deformationMap hn)) (ℓ : ℕ) :
    markedDiffWidth ((deformationMap hn)^[ℓ] D) = markedDiffWidth D := by
  rw [markedDiffWidth_def, markedDiffWidth_def]
  apply diffWidth_eq_of_diffContent_eq
  rw [← markedDiffContent_def, ← markedDiffContent_def]
  exact markedDiffContent_iterate_eq_of_mem_stablePts hn hD ℓ

end ContentInvariance

/-! ### Width bound on stable points and characterization of stability -/

section StablePtsWidth

/-- At a $(\mu_{m\mathbf{D}}, Def)$-invariant max-marked difference $\boldsymbol{F}$ ($3 \le n$),
one step of `deformationMap` swaps the adjacent coordinates at $\boldsymbol{F}.1$, preserves
`IsMaxMarked`, and leaves the old marked coordinate equal to `markedDiffMax F` or
`markedDiffMax F - 1`. -/
theorem isMaxMarked_step_of_isMeasureInvariantPt {N n : ℕ} (hn : 3 ≤ n)
    {F : MarkedDiff N n}
    (hInv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) F)
    (hmax : IsMaxMarked F) :
    deformationMap hn F = (addInt F.1 1, adjacentSwap F.1 F.2) ∧
      IsMaxMarked (deformationMap hn F) ∧
      ((((deformationMap hn F).2.entry F.1).val : ℤ) = markedDiffMax F ∨
        (((deformationMap hn F).2.entry F.1).val : ℤ) = markedDiffMax F - 1) := by
  have hMk : ((F.2.entry F.1).val : ℤ) = markedDiffMax F := (isMaxMarked_iff F).mp hmax
  have hle : ((F.2.entry (addInt F.1 1)).val : ℤ) ≤ markedDiffMax F := by
    rw [markedDiffMax_def]
    exact entry_le_diffMax F.2 (addInt F.1 1)
  have habs := abs_entry_sub_le_one_of_isMeasureInvariantPt hn hInv
  have hbounds : -1 ≤ ((F.2.entry F.1).val : ℤ) - ((F.2.entry (addInt F.1 1)).val : ℤ) ∧
      ((F.2.entry F.1).val : ℤ) - ((F.2.entry (addInt F.1 1)).val : ℤ) ≤ 1 := abs_le.mp habs
  have hsucc_pair : ((F.2.entry (addInt F.1 1)).val : ℤ) = markedDiffMax F ∨
      ((F.2.entry (addInt F.1 1)).val : ℤ) = markedDiffMax F - 1 := by omega
  have hcond : ((F.2.entry (addInt F.1 1)).val : ℤ) = ((F.2.entry F.1).val : ℤ) - 1 ∨
      F.2.entry (addInt F.1 1) = F.2.entry F.1 := by
    rcases hsucc_pair with heqM | hsubM
    · exact Or.inr (Fin.ext (Nat.cast_inj.mp (heqM.trans hMk.symm)))
    · exact Or.inl (by omega)
  have hdef : deformationMap hn F = (addInt F.1 1, adjacentSwap F.1 F.2) :=
    deformationMap_eq_adjacentSwap_of_sub_one_or_eq hn F.1 F.2 hcond
  refine ⟨hdef, ?_, ?_⟩
  · rw [isMaxMarked_iff, hdef, markedDiffMax_mk, diffMax_adjacentSwap, adjacentSwap_entry_succ,
      ← markedDiffMax_def]
    exact hMk
  · have hleft : (deformationMap hn F).2.entry F.1 = F.2.entry (addInt F.1 1) := by
      rw [hdef, adjacentSwap_entry_self]
    rw [hleft]
    exact hsucc_pair

/-- Every $\mu_{m\mathbf{D}}$-stable marked difference $\boldsymbol{D} \in m\mathbf{D}_N^n$
($3 \le n$) reaches a max-marked iterate along its forward orbit under `deformationMap`. -/
theorem exists_iterate_isMaxMarked_of_mem_stablePts {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hD : D ∈ stablePts markedDiffMeasure (deformationMap hn)) :
    ∃ r : ℕ, IsMaxMarked ((deformationMap hn)^[r] D) := by
  have hDst : IsMeasureStablePt markedDiffMeasure (deformationMap hn) D :=
    (mem_stablePts_iff _ _ _).mp hD
  obtain ⟨j, hj⟩ := exists_entry_eq_diffMax (by omega : 1 ≤ n) D.2
  let r : ℕ := (j - D.1).val
  have hr_lt : r < n := (j - D.1).isLt
  have hr_add : addInt D.1 (r : ℤ) = j := by
    have : NeZero n := ⟨by omega⟩
    dsimp only [r]
    rw [addInt_coe, add_sub_cancel]
  refine ⟨r, ?_⟩
  rcases r.eq_zero_or_pos with hr0 | hr_pos
  · rw [hr0, Function.iterate_zero, id_eq, isMaxMarked_iff, markedDiffMax_def]
    have hjD : j = D.1 := by
      rw [← hr_add, hr0]
      simp
    rwa [← hjD]
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have huntouched : ∀ t : ℕ, t ≤ r' →
        ((deformationMap hn)^[t] D).2.entry j = D.2.entry j := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hj1 : j ≠ ((deformationMap hn)^[t] D).1 := by
          rw [deformationMap_iterate_fst, ← hr_add]
          intro heq
          have hrt := addInt_natCast_inj_of_lt D.1 hr_lt (by omega) heq
          omega
        have hj2 : j ≠ addInt ((deformationMap hn)^[t] D).1 1 := by
          rw [deformationMap_iterate_fst, addInt_add, ← hr_add]
          have hcast : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by omega
          rw [hcast]
          intro heq
          have hrt := addInt_natCast_inj_of_lt D.1 hr_lt (by omega) heq
          omega
        rw [deformationMap_snd_entry_of_ne hn ((deformationMap hn)^[t] D) hj1 hj2]
        exact ih (by omega)
    let E := (deformationMap hn)^[r'] D
    have hE_succ : addInt E.1 1 = j := by
      dsimp only [E]
      rw [deformationMap_iterate_fst, addInt_add, ← hr_add]
      congr 1
      omega
    have hE_succ_val : ((E.2.entry (addInt E.1 1)).val : ℤ) = diffMax D.2 := by
      rw [hE_succ, huntouched r' le_rfl, hj]
    have hE_max : diffMax E.2 = diffMax D.2 := by
      rw [← markedDiffMax_def, ← markedDiffMax_def]
      exact markedDiffMax_iterate_eq_of_mem_stablePts hn hD r'
    have hE_le : ((E.2.entry E.1).val : ℤ) ≤ diffMax D.2 :=
      (entry_le_diffMax E.2 E.1).trans_eq hE_max
    have hE_inv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) E :=
      hDst.isMeasureInvariantPt_iterate r'
    have habs := abs_entry_sub_le_one_of_isMeasureInvariantPt hn hE_inv
    rw [hE_succ_val] at habs
    have hbounds := abs_le.mp habs
    rw [hr', Function.iterate_succ_apply', isMaxMarked_iff, deformationMap_fst,
      coe_deformationMap_snd_entry_succ hn E, hE_succ_val, ← Int.cast_add,
      rat_ceil_intCast_div_two]
    have hmax_next : markedDiffMax (deformationMap hn E) = diffMax D.2 := by
      dsimp only [E]
      rw [← Function.iterate_succ_apply' (deformationMap hn) r' D,
        markedDiffMax_iterate_eq_of_mem_stablePts hn hD (r' + 1), markedDiffMax_def]
    rw [hmax_next]
    omega

private lemma markedDiffWidth_le_one_of_mem_stablePts_of_isMaxMarked {N n : ℕ} (hn : 3 ≤ n)
    {E : MarkedDiff N n}
    (hE : E ∈ stablePts markedDiffMeasure (deformationMap hn)) (hmax : IsMaxMarked E) :
    markedDiffWidth E ≤ 1 := by
  have hEst : IsMeasureStablePt markedDiffMeasure (deformationMap hn) E :=
    (mem_stablePts_iff _ _ _).mp hE
  let M : ℤ := markedDiffMax E
  have hsweep : ∀ t : ℕ, t ≤ n - 1 →
      IsMaxMarked ((deformationMap hn)^[t] E) ∧
        ∀ s : ℕ, s < t →
          ((((deformationMap hn)^[t] E).2.entry (addInt E.1 (s : ℤ))).val : ℤ) = M ∨
            ((((deformationMap hn)^[t] E).2.entry (addInt E.1 (s : ℤ))).val : ℤ) = M - 1 := by
    intro t ht
    induction t with
    | zero => exact ⟨hmax, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨ih_max, ih_sweep⟩ := ih (by omega)
      let F := (deformationMap hn)^[t] E
      have hF_inv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) F :=
        hEst.isMeasureInvariantPt_iterate t
      have hF_M : markedDiffMax F = M := markedDiffMax_iterate_eq_of_mem_stablePts hn hE t
      obtain ⟨-, hnext_max, hleft_pair⟩ :=
        isMaxMarked_step_of_isMeasureInvariantPt hn hF_inv ih_max
      rw [Function.iterate_succ_apply']
      refine ⟨hnext_max, fun s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | rfl
      · have hs1 : addInt E.1 (s : ℤ) ≠ F.1 := by
          dsimp only [F]
          rw [deformationMap_iterate_fst]
          intro heq
          have hst := addInt_natCast_inj_of_lt E.1 (by omega) (by omega) heq
          omega
        have hs2 : addInt E.1 (s : ℤ) ≠ addInt F.1 1 := by
          dsimp only [F]
          rw [deformationMap_iterate_fst, addInt_add]
          have hcast : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by omega
          rw [hcast]
          intro heq
          have hst := addInt_natCast_inj_of_lt E.1 (by omega) (by omega) heq
          omega
        rw [deformationMap_snd_entry_of_ne hn F hs1 hs2]
        exact ih_sweep s hslt
      · have hF_fst : addInt E.1 (s : ℤ) = F.1 := (deformationMap_iterate_fst hn E s).symm
        rw [hF_fst, ← hF_M]
        exact hleft_pair
  obtain ⟨hend_max, hend_sweep⟩ := hsweep (n - 1) le_rfl
  let E' := (deformationMap hn)^[n - 1] E
  have hE'_entries : ∀ i : Fin n,
      ((E'.2.entry i).val : ℤ) = M ∨ ((E'.2.entry i).val : ℤ) = M - 1 := by
    intro i
    let s : ℕ := (i - E.1).val
    have hs_lt : s < n := (i - E.1).isLt
    have hs_eq : addInt E.1 (s : ℤ) = i := by
      have : NeZero n := ⟨by omega⟩
      dsimp only [s]
      rw [addInt_coe, add_sub_cancel]
    rw [← hs_eq]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs_lt) with hslt | hseq
    · exact hend_sweep s hslt
    · rw [hseq]
      have hfst : addInt E.1 ((n - 1 : ℕ) : ℤ) = E'.1 :=
        (deformationMap_iterate_fst hn E (n - 1)).symm
      rw [hfst]
      have hM' : ((E'.2.entry E'.1).val : ℤ) = M := by
        rw [(isMaxMarked_iff E').mp hend_max]
        exact markedDiffMax_iterate_eq_of_mem_stablePts hn hE (n - 1)
      exact Or.inl hM'
  have hwE' : markedDiffWidth E' ≤ 1 := by
    rw [markedDiffWidth_def]
    exact diffWidth_le_one_of_mem_pair (by omega : 1 ≤ n) E'.2 M hE'_entries
  have hwE'_eq : markedDiffWidth E' = markedDiffWidth E :=
    markedDiffWidth_iterate_eq_of_mem_stablePts hn hE (n - 1)
  omega

/-- Every $\mu_{m\mathbf{D}}$-stable marked difference $\boldsymbol{D} \in St(\mu_{m\mathbf{D}})$
($3 \le n$) has width at most $1$. -/
theorem markedDiffWidth_le_one_of_mem_stablePts {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hD : D ∈ stablePts markedDiffMeasure (deformationMap hn)) :
    markedDiffWidth D ≤ 1 := by
  obtain ⟨r, hr_max⟩ := exists_iterate_isMaxMarked_of_mem_stablePts hn hD
  have hEr : (deformationMap hn)^[r] D ∈ stablePts markedDiffMeasure (deformationMap hn) :=
    (mem_stablePts_iff _ _ _).mpr (((mem_stablePts_iff _ _ _).mp hD).iterate r)
  rw [← markedDiffWidth_iterate_eq_of_mem_stablePts hn hD r]
  exact markedDiffWidth_le_one_of_mem_stablePts_of_isMaxMarked hn hEr hr_max

/-- Conversely, every marked difference $\boldsymbol{D} \in m\mathbf{D}_N^n$ ($3 \le n$) of width
at most $1$ is $\mu_{m\mathbf{D}}$-stable under `deformationMap`. -/
theorem mem_stablePts_of_markedDiffWidth_le_one {N n : ℕ} (hn : 3 ≤ n) {D : MarkedDiff N n}
    (hw : markedDiffWidth D ≤ 1) :
    D ∈ stablePts markedDiffMeasure (deformationMap hn) := by
  have hstep : ∀ F : MarkedDiff N n, markedDiffWidth F ≤ 1 →
      markedDiffMeasure (deformationMap hn F) = markedDiffMeasure F ∧
        markedDiffWidth (deformationMap hn F) ≤ 1 := by
    intro F hwF
    rw [markedDiffWidth_def] at hwF
    have habs : |((F.2.entry F.1).val : ℤ) - ((F.2.entry (addInt F.1 1)).val : ℤ)| ≤ 1 :=
      (diffWidth_le_iff (by omega : 1 ≤ n) F.2).mp hwF F.1 (addInt F.1 1)
    have hInv : IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) F :=
      (isMeasureInvariantPt_markedDiffMeasure_iff hn F).mpr habs
    have hcont : diffContent (deformationMap hn F).2 = diffContent F.2 := by
      rw [← markedDiffContent_def, ← markedDiffContent_def]
      exact markedDiffContent_deformationMap_eq_of_isMeasureInvariantPt hn hInv
    refine ⟨(isMeasureInvariantPt_iff _ _ _).mp hInv, ?_⟩
    rw [markedDiffWidth_def, diffWidth_eq_of_diffContent_eq hcont]
    exact hwF
  have hiter : ∀ t : ℕ,
      markedDiffMeasure ((deformationMap hn)^[t] D) = markedDiffMeasure D ∧
        markedDiffWidth ((deformationMap hn)^[t] D) ≤ 1 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, hw⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hm, hwt⟩ := hstep ((deformationMap hn)^[t] D) ih.2
      exact ⟨hm.trans ih.1, hwt⟩
  rw [mem_stablePts_iff, isMeasureStablePt_iff]
  exact fun ℓ _ ↦ (hiter ℓ).1

/-- For $3 \le n$, a marked difference $\boldsymbol{D} \in m\mathbf{D}_N^n$ belongs to
$St(\mu_{m\mathbf{D}})$ if and only if its width satisfies $w(\boldsymbol{D}) \le 1$. -/
theorem mem_stablePts_markedDiffMeasure_iff {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    D ∈ stablePts markedDiffMeasure (deformationMap hn) ↔ markedDiffWidth D ≤ 1 :=
  ⟨markedDiffWidth_le_one_of_mem_stablePts hn, mem_stablePts_of_markedDiffWidth_le_one hn⟩

end StablePtsWidth

end Papers.arxiv_2209_02868
