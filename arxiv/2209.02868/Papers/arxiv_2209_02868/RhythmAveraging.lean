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

public import Papers.arxiv_2209_02868.MonotoneMeasure
public import Papers.arxiv_2209_02868.RhythmQuotient
public import Papers.arxiv_2209_02868.SmoothRhythm

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rhythm Averaging Map and Smoothness Criterion

This module formalizes the rhythm averaging self-map $Rav$, its difference descent, the periodicity
definition of smoothness, and a complete proof under standard Lean axioms of Hazama (2022)'s
smoothness criterion $w(d(\boldsymbol{a})) \le 1$ from Fumio Hazama, *Construction of smooth
rhythms through a monotone invariant measure* (`arXiv:2209.02868v1`):

1. **Rhythm averaging map $Rav$** (`Papers.arxiv_2209_02868.rhythmAvgMap`): the self-map
   $Rav : \mathbf{R}_N^n \to \mathbf{R}_N^n$ ($3 \le n$) sending $\boldsymbol{a}$ to the tuple
   whose $k$-th entry is $rav_N(a_k, a_{k+_n 1})$, together with its equivariance under
   `Papers.arxiv_2209_02868.rhythmTranslate`
   (`Papers.arxiv_2209_02868.isAutomorphism_rhythmAvgMap`).
2. **Difference averaging map** (`Papers.arxiv_2209_02868.diffAvgMap`): the descended self-map
   on $\mathbf{D}_N^n$ sending $\boldsymbol{d}$ to
   $(\lceil d_k / 2 \rceil + \lfloor d_{k+_n 1} / 2 \rfloor)_{k \in \mathbf{Z}_n}$
   (`Papers.arxiv_2209_02868.rhythmDiff_rhythmAvgMap`), and the periodicity equivalence
   `Papers.arxiv_2209_02868.mem_periodicPts_rhythmAvgMap_iff`.
3. **Smoothness and width-one criterion** (`Papers.arxiv_2209_02868.IsSmooth`,
   `Papers.arxiv_2209_02868.diff_mem_periodicPts_diffAvgMap_iff`,
   `Papers.arxiv_2209_02868.isSmooth_iff_diffWidth_le_one`): characterization of periodic points
   via the monotone squared-norm energy $-\sum_k d_k^2$ and proof that $\boldsymbol{a}$ is smooth
   if and only if $w(d(\boldsymbol{a})) \le 1$.

## Main declarations

- `Papers.arxiv_2209_02868.rhythmAvgMap`: rhythm averaging self-map $Rav$ on
  `Papers.arxiv_2209_02868.Rhythm`.
- `Papers.arxiv_2209_02868.diffAvgMap`: descended difference averaging map on
  `Papers.arxiv_2209_02868.RhythmDiff`.
- `Papers.arxiv_2209_02868.IsSmooth`: periodicity definition of smooth rhythms.
- `Papers.arxiv_2209_02868.isSmooth_iff_diffWidth_le_one`: Hazama (2022)'s smoothness criterion
  $w(d(\boldsymbol{a})) \le 1$.

## Source correspondence

Formalization of rhythm averaging, smoothness, and Section 4 equation (4.3) (lines 71 and 736–739)
of `rhythm_paper_another_smooth_ver2.tex` (`arXiv:2209.02868v1`):

- Rhythm averaging $Rav$ (`line 71`): `Papers.arxiv_2209_02868.rhythmAvgMap_pos_diff`,
  `Papers.arxiv_2209_02868.rhythmAvgMap_sum_sub_eq`, `Papers.arxiv_2209_02868.rhythmAvgMap`,
  `Papers.arxiv_2209_02868.rhythmAvgMap_def`, `Papers.arxiv_2209_02868.rhythmAvgMap_onset`,
  `Papers.arxiv_2209_02868.isAutomorphism_rhythmAvgMap`.
- Difference descent and periodicity (`lines 736–739`):
  `Papers.arxiv_2209_02868.diffAvg_entry_toNat_lt`,
  `Papers.arxiv_2209_02868.diffAvgMap_entry_pos`,
  `Papers.arxiv_2209_02868.diffAvgMap_sum_entry_eq`,
  `Papers.arxiv_2209_02868.diffAvgMap`, `Papers.arxiv_2209_02868.diffAvgMap_def`,
  `Papers.arxiv_2209_02868.coe_diffAvgMap_entry`,
  `Papers.arxiv_2209_02868.rhythmDiff_rhythmAvgMap`,
  `Papers.arxiv_2209_02868.mem_periodicPts_rhythmAvgMap_iff`.
- Smoothness and equation (4.3) (`lines 71, 736–739`): `Papers.arxiv_2209_02868.IsSmooth`,
  `Papers.arxiv_2209_02868.isSmooth_def`,
  `Papers.arxiv_2209_02868.isSmooth_iff_mem_periodicPts`,
  `Papers.arxiv_2209_02868.diff_mem_periodicPts_diffAvgMap_iff`,
  `Papers.arxiv_2209_02868.isSmooth_iff_diffWidth_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02868

/-! ### Rhythm averaging map $Rav$, smoothness, and smoothness criterion -/

section SmoothnessCriterion

private lemma discreteAvg_addInt_one {N : ℕ} (a b : Fin N) :
    discreteAvg (addInt a 1) (addInt b 1) = addInt (discreteAvg a b) 1 := by
  rw [discreteAvg_def, discreteAvg_def, addInt_one_sub_addInt_one, addInt_add, add_comm (1 : ℤ),
    ← addInt_add]

private lemma sum_addInt_one {n : ℕ} (g : Fin n → ℤ) :
    (∑ k : Fin n, g (addInt k 1)) = ∑ k : Fin n, g k :=
  Equiv.sum_comp (addIntEquiv 1) g

private lemma coe_rhythmAvg_diff {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    ((discreteAvg (a.onset k) (a.onset (addInt k 1)) -
        discreteAvg (a.onset (addInt k (-1))) (a.onset (addInt (addInt k (-1)) 1))).val : ℤ) =
      ⌈(((rhythmDiff a).entry k).val : ℚ) / 2⌉ +
        ⌊(((rhythmDiff a).entry (addInt k 1)).val : ℚ) / 2⌋ := by
  let d := rhythmDiff a
  have hdiff_k : a.onset k - a.onset (addInt k (-1)) = d.entry k := rfl
  have hdiff_succ : a.onset (addInt k 1) - a.onset k = d.entry (addInt k 1) := by
    rw [rhythmDiff_entry, addInt_succ_prev]
  have hk_pos : 0 < ((d.entry k).val : ℤ) := by exact_mod_cast d.entry_pos k
  have hk1_pos : 0 < ((d.entry (addInt k 1)).val : ℤ) := by
    exact_mod_cast d.entry_pos (addInt k 1)
  have hadj_lt : ((d.entry k).val : ℤ) + ((d.entry (addInt k 1)).val : ℤ) < (N : ℤ) := by
    exact_mod_cast d.adjacent_sum_lt hn k
  have hfl_k : ⌊((d.entry k).val : ℚ) / 2⌋ = ((d.entry k).val : ℤ) / 2 := by
    rw [← Int.cast_natCast, rat_floor_intCast_div_two]
  have hcl_k : ⌈((d.entry k).val : ℚ) / 2⌉ = (((d.entry k).val : ℤ) + 1) / 2 := by
    rw [← Int.cast_natCast, rat_ceil_intCast_div_two]
  have hfl_k1 : ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ =
      ((d.entry (addInt k 1)).val : ℤ) / 2 := by
    rw [← Int.cast_natCast, rat_floor_intCast_div_two]
  have hsum_k : ⌊((d.entry k).val : ℚ) / 2⌋ + ⌈((d.entry k).val : ℚ) / 2⌉ =
      ((d.entry k).val : ℤ) := by omega
  rw [addInt_prev_succ, discreteAvg_def, discreteAvg_def, hdiff_k, hdiff_succ, coe_fin_sub_eq_emod,
    val_addInt_coe, val_addInt_coe, ← Int.sub_emod]
  have hdk_mod : (((a.onset k).val : ℤ) - ((a.onset (addInt k (-1))).val : ℤ)) % (N : ℤ) =
      ((d.entry k).val : ℤ) := by
    rw [← coe_fin_sub_eq_emod, hdiff_k]
  have hsplit :
      ((a.onset k).val : ℤ) + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ -
        (((a.onset (addInt k (-1))).val : ℤ) + ⌊((d.entry k).val : ℚ) / 2⌋) =
      (((a.onset k).val : ℤ) - ((a.onset (addInt k (-1))).val : ℤ)) +
        (⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ - ⌊((d.entry k).val : ℚ) / 2⌋) := by ring
  rw [hsplit, Int.add_emod, hdk_mod, Int.add_emod_emod]
  have hrew : ((d.entry k).val : ℤ) +
      (⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ - ⌊((d.entry k).val : ℚ) / 2⌋) =
      ⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ := by omega
  rw [hrew]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Cyclic adjacent differences of the beatwise averaging tuple are strictly positive when
$3 \le n$. -/
lemma rhythmAvgMap_pos_diff {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    0 < (discreteAvg (a.onset k) (a.onset (addInt k 1)) -
      discreteAvg (a.onset (addInt k (-1))) (a.onset (addInt (addInt k (-1)) 1))).val := by
  have hcoe := coe_rhythmAvg_diff hn a k
  have hk_pos : 0 < (((rhythmDiff a).entry k).val : ℤ) := by
    exact_mod_cast (rhythmDiff a).entry_pos k
  have hk1_pos : 0 < (((rhythmDiff a).entry (addInt k 1)).val : ℤ) := by
    exact_mod_cast (rhythmDiff a).entry_pos (addInt k 1)
  have hcl_k : ⌈(((rhythmDiff a).entry k).val : ℚ) / 2⌉ =
      ((((rhythmDiff a).entry k).val : ℤ) + 1) / 2 := by
    rw [← Int.cast_natCast, rat_ceil_intCast_div_two]
  have hfl_k1 : ⌊(((rhythmDiff a).entry (addInt k 1)).val : ℚ) / 2⌋ =
      (((rhythmDiff a).entry (addInt k 1)).val : ℤ) / 2 := by
    rw [← Int.cast_natCast, rat_floor_intCast_div_two]
  omega

/-- Cyclic adjacent differences of the beatwise averaging tuple sum to $N$ in $\mathbb{Z}$ when
$3 \le n$. -/
lemma rhythmAvgMap_sum_sub_eq {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    (∑ k : Fin n,
      ((discreteAvg (a.onset k) (a.onset (addInt k 1)) -
        discreteAvg (a.onset (addInt k (-1)))
          (a.onset (addInt (addInt k (-1)) 1))).val : ℤ)) = (N : ℤ) := by
  simp_rw [coe_rhythmAvg_diff hn a]
  rw [Finset.sum_add_distrib, sum_addInt_one (fun k ↦ ⌊(((rhythmDiff a).entry k).val : ℚ) / 2⌋),
    ← Finset.sum_add_distrib]
  have hsum :
      (∑ k : Fin n,
        (⌈(((rhythmDiff a).entry k).val : ℚ) / 2⌉ +
          ⌊(((rhythmDiff a).entry k).val : ℚ) / 2⌋)) =
      ∑ k : Fin n, (((rhythmDiff a).entry k).val : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm, ← Int.cast_natCast, floor_add_ceil_intCast_div_two]
  rw [hsum]
  exact (rhythmDiff a).sum_entry_eq

/-- The rhythm averaging self-map $Rav : \mathbf{R}_N^n \to \mathbf{R}_N^n$ ($3 \le n$), sending
$\boldsymbol{a}$ to the tuple whose $k$-th entry is $rav_N(a_k, a_{k+_n 1})$. -/
def rhythmAvgMap {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) : Rhythm N n :=
  Rhythm.mkOfPosDiff (fun k ↦ discreteAvg (a.onset k) (a.onset (addInt k 1)))
    (rhythmAvgMap_pos_diff hn a) (rhythmAvgMap_sum_sub_eq hn a)

/-- Definitional unfolding of the onset tuple of `Papers.arxiv_2209_02868.rhythmAvgMap`. -/
lemma rhythmAvgMap_def {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    (rhythmAvgMap hn a).onset = fun k ↦ discreteAvg (a.onset k) (a.onset (addInt k 1)) :=
  rfl

@[simp]
lemma rhythmAvgMap_onset {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    (rhythmAvgMap hn a).onset k = discreteAvg (a.onset k) (a.onset (addInt k 1)) :=
  rfl

private lemma diffAvg_entry_bounds {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    0 < ⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ ∧
      ⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ < (N : ℤ) := by
  have hk_pos : 0 < ((d.entry k).val : ℤ) := by exact_mod_cast d.entry_pos k
  have hk1_pos : 0 < ((d.entry (addInt k 1)).val : ℤ) := by
    exact_mod_cast d.entry_pos (addInt k 1)
  have hadj_lt : ((d.entry k).val : ℤ) + ((d.entry (addInt k 1)).val : ℤ) < (N : ℤ) := by
    exact_mod_cast d.adjacent_sum_lt hn k
  have hcl_k : ⌈((d.entry k).val : ℚ) / 2⌉ = (((d.entry k).val : ℤ) + 1) / 2 := by
    rw [← Int.cast_natCast, rat_ceil_intCast_div_two]
  have hfl_k1 : ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ =
      ((d.entry (addInt k 1)).val : ℤ) / 2 := by
    rw [← Int.cast_natCast, rat_floor_intCast_div_two]
  omega

/-- Upper bound `< N` on the integer entries of `Papers.arxiv_2209_02868.diffAvgMap`. -/
lemma diffAvg_entry_toNat_lt {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    (⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋).toNat < N := by
  have hb := diffAvg_entry_bounds hn d k
  omega

/-- Positivity of the entries of `Papers.arxiv_2209_02868.diffAvgMap`. -/
lemma diffAvgMap_entry_pos {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    0 < (⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋).toNat := by
  have hb := diffAvg_entry_bounds hn d k
  omega

/-- Preservation of entry sum $N$ under `Papers.arxiv_2209_02868.diffAvgMap`. -/
lemma diffAvgMap_sum_entry_eq {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) :
    (∑ k : Fin n,
      (((⌈((d.entry k).val : ℚ) / 2⌉ +
          ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋).toNat : ℕ) : ℤ)) = (N : ℤ) := by
  have hterm : ∀ k : Fin n,
      (((⌈((d.entry k).val : ℚ) / 2⌉ +
          ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋).toNat : ℕ) : ℤ) =
        ⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ := fun k ↦ by
    have hb := diffAvg_entry_bounds hn d k
    omega
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, sum_addInt_one (fun k ↦ ⌊((d.entry k).val : ℚ) / 2⌋),
    ← Finset.sum_add_distrib]
  have hsum :
      (∑ k : Fin n, (⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry k).val : ℚ) / 2⌋)) =
        ∑ k : Fin n, ((d.entry k).val : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm, ← Int.cast_natCast, floor_add_ceil_intCast_div_two]
  rw [hsum]
  exact d.sum_entry_eq

/-- The descended difference averaging map on $\mathbf{D}_N^n$ ($3 \le n$), sending
$\boldsymbol{d}$ to $( \lceil d_k / 2 \rceil + \lfloor d_{k+_n 1} / 2 \rfloor )_{k \in
\mathbf{Z}_n}$. -/
def diffAvgMap {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) : RhythmDiff N n where
  entry k :=
    ⟨(⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋).toNat,
      diffAvg_entry_toNat_lt hn d k⟩
  entry_pos := diffAvgMap_entry_pos hn d
  sum_entry_eq := diffAvgMap_sum_entry_eq hn d

/-- Definitional characterization of `Papers.arxiv_2209_02868.diffAvgMap` on integer entry
values. -/
lemma diffAvgMap_def {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) :
    ∀ k : Fin n, (((diffAvgMap hn d).entry k).val : ℤ) =
      ⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ := fun k ↦ by
  change ((⌈((d.entry k).val : ℚ) / 2⌉ +
      ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋).toNat : ℤ) = _
  have hb := diffAvg_entry_bounds hn d k
  omega

@[simp]
lemma coe_diffAvgMap_entry {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    (((diffAvgMap hn d).entry k).val : ℤ) =
      ⌈((d.entry k).val : ℚ) / 2⌉ + ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ :=
  diffAvgMap_def hn d k

@[simp]
theorem rhythmDiff_rhythmAvgMap {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    rhythmDiff (rhythmAvgMap hn a) = diffAvgMap hn (rhythmDiff a) := by
  ext k
  rw [← Nat.cast_inj (R := ℤ), rhythmDiff_entry, rhythmAvgMap_onset, rhythmAvgMap_onset,
    coe_rhythmAvg_diff hn a k, coe_diffAvgMap_entry]

/-- The translation permutation `Papers.arxiv_2209_02868.rhythmTranslate` is an automorphism of
the dynamical system $(\mathbf{R}_N^n, Rav)$. -/
theorem isAutomorphism_rhythmAvgMap {N n : ℕ} (hn : 3 ≤ n) :
    IsAutomorphism (rhythmAvgMap (N := N) hn) rhythmTranslate := by
  rw [isAutomorphism_iff]
  intro a
  apply Rhythm.ext
  funext k
  simp only [rhythmAvgMap_onset, rhythmTranslate_onset, discreteAvg_addInt_one]

/-- Periodicity of a rhythm $\boldsymbol{a} \in \mathbf{R}_N^n$ under
`Papers.arxiv_2209_02868.rhythmAvgMap` is equivalent to periodicity of
$d(\boldsymbol{a}) \in \mathbf{D}_N^n$ under `Papers.arxiv_2209_02868.diffAvgMap`. -/
theorem mem_periodicPts_rhythmAvgMap_iff {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    a ∈ Function.periodicPts (rhythmAvgMap hn) ↔
      rhythmDiff a ∈ Function.periodicPts (diffAvgMap hn) := by
  have hauto := isAutomorphism_rhythmAvgMap (N := N) hn
  rw [mem_periodicPts_iff_mkOrbitQuotient_mem_periodicPts hauto a]
  let Fbar := quotientSystemMap (rhythmAvgMap hn) rhythmTranslate hauto
  let e := rhythmQuotientEquivDiff (N := N) hn
  have hsem : ∀ q, e (Fbar q) = diffAvgMap hn (e q) := by
    intro q
    obtain ⟨b, rfl⟩ := rhythmTranslate.mkOrbitQuotient_surjective q
    dsimp only [Fbar, e]
    rw [quotientSystemMap_mkOrbitQuotient, rhythmQuotientEquivDiff_mkOrbitQuotient,
      rhythmQuotientEquivDiff_mkOrbitQuotient, rhythmDiff_rhythmAvgMap]
  have hiter : ∀ (m : ℕ) (q), e (Fbar^[m] q) = (diffAvgMap hn)^[m] (e q) := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsem, ih]
  constructor
  · rintro ⟨m, hm_pos, hm_eq⟩
    refine ⟨m, hm_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← rhythmQuotientEquivDiff_mkOrbitQuotient hn a,
      ← hiter m (rhythmTranslate.mkOrbitQuotient a), hm_eq.eq]
  · rintro ⟨m, hm_pos, hm_eq⟩
    refine ⟨m, hm_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    apply e.injective
    rw [hiter m (rhythmTranslate.mkOrbitQuotient a), rhythmQuotientEquivDiff_mkOrbitQuotient]
    exact hm_eq.eq

/-- A rhythm $\boldsymbol{a} \in \mathbf{R}_N^n$ ($3 \le n$) is smooth if it is periodic under the
rhythm averaging map `Papers.arxiv_2209_02868.rhythmAvgMap`. -/
def IsSmooth {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) : Prop :=
  a ∈ Function.periodicPts (rhythmAvgMap hn)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.IsSmooth`. -/
lemma isSmooth_def {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    IsSmooth hn a = (a ∈ Function.periodicPts (rhythmAvgMap hn)) :=
  rfl

@[simp, grind =]
lemma isSmooth_iff_mem_periodicPts {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    IsSmooth hn a ↔ a ∈ Function.periodicPts (rhythmAvgMap hn) :=
  Iff.rfl

private lemma diffAvgMap_of_even_pair {N n : ℕ} (hn : 3 ≤ n) (q : ℤ) (e : RhythmDiff N n)
    (he : ∀ i : Fin n, ((e.entry i).val : ℤ) = 2 * q ∨ ((e.entry i).val : ℤ) = 2 * q - 1)
    (k : Fin n) :
    (diffAvgMap hn e).entry k = e.entry (addInt k 1) := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), coe_diffAvgMap_entry]
  have hcl : ⌈((e.entry k).val : ℚ) / 2⌉ = q := by
    rw [← Int.cast_natCast, rat_ceil_intCast_div_two]
    rcases he k with h | h <;> omega
  have hfl : ⌊((e.entry (addInt k 1)).val : ℚ) / 2⌋ =
      ((e.entry (addInt k 1)).val : ℤ) - q := by
    rw [← Int.cast_natCast, rat_floor_intCast_div_two]
    rcases he (addInt k 1) with h | h <;> omega
  omega

private lemma diffAvgMap_iterate_of_even_pair {N n : ℕ} (hn : 3 ≤ n) (q : ℤ)
    (d : RhythmDiff N n)
    (hd : ∀ i : Fin n, ((d.entry i).val : ℤ) = 2 * q ∨ ((d.entry i).val : ℤ) = 2 * q - 1) :
    ∀ t : ℕ, ∀ k : Fin n, ((diffAvgMap hn)^[t] d).entry k = d.entry (addInt k (t : ℤ))
  | 0, k => by simp
  | t + 1, k => by
    have ih := diffAvgMap_iterate_of_even_pair hn q d hd t
    have he : ∀ i : Fin n,
        (((diffAvgMap hn)^[t] d).entry i).val = 2 * q ∨
          (((diffAvgMap hn)^[t] d).entry i).val = 2 * q - 1 := fun i ↦ by
      rw [ih i]
      exact hd (addInt i (t : ℤ))
    rw [Function.iterate_succ_apply', diffAvgMap_of_even_pair hn q ((diffAvgMap hn)^[t] d) he k,
      ih (addInt k 1), addInt_add]
    have hrew : (1 : ℤ) + (t : ℤ) = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hrew]

private lemma diff_mem_periodicPts_of_diffWidth_le_one {N n : ℕ} (hn : 3 ≤ n)
    (d : RhythmDiff N n) (hw : diffWidth d ≤ 1) :
    d ∈ Function.periodicPts (diffAvgMap hn) := by
  let M : ℤ := diffMax d
  have hmem : ∀ i : Fin n, ((d.entry i).val : ℤ) = M ∨ ((d.entry i).val : ℤ) = M - 1 :=
    entry_eq_diffMax_or_sub_one_of_diffWidth_le_one d hw
  rcases Int.emod_two_eq_zero_or_one M with hmod | hmod
  · let q : ℤ := M / 2
    have hM : M = 2 * q := by omega
    have heven : ∀ i : Fin n,
        ((d.entry i).val : ℤ) = 2 * q ∨ ((d.entry i).val : ℤ) = 2 * q - 1 := fun i ↦ by
      rw [← hM]
      exact hmem i
    refine ⟨n, by omega, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext k
    rw [diffAvgMap_iterate_of_even_pair hn q d heven n k, addInt_natCast_self]
  · let q : ℤ := M / 2
    have hM : M = 2 * q + 1 := by omega
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one]
    ext k
    rw [← Nat.cast_inj (R := ℤ), coe_diffAvgMap_entry]
    have hcl : ⌈((d.entry k).val : ℚ) / 2⌉ = ((d.entry k).val : ℤ) - q := by
      rw [← Int.cast_natCast, rat_ceil_intCast_div_two]
      rcases hmem k with h | h <;> omega
    have hfl : ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ = q := by
      rw [← Int.cast_natCast, rat_floor_intCast_div_two]
      rcases hmem (addInt k 1) with h | h <;> omega
    omega

private def sqEnergy {N n : ℕ} (d : RhythmDiff N n) : ℤ :=
  ∑ k : Fin n, ((d.entry k).val : ℤ) ^ 2

private noncomputable def negSqEnergy {N n : ℕ} (d : RhythmDiff N n) : ℝ :=
  -(sqEnergy d : ℝ)

private lemma int_mul_sub_one_nonneg (z : ℤ) : 0 ≤ z * (z - 1) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz <;> nlinarith

private lemma int_mul_sub_one_eq_zero_iff (z : ℤ) : z * (z - 1) = 0 ↔ z = 0 ∨ z = 1 := by
  rw [mul_eq_zero, sub_eq_zero]

private lemma ceil_sub_floor_natCast_eq_zero_or_one (m : ℕ) :
    ⌈(m : ℚ) / 2⌉ - ⌊(m : ℚ) / 2⌋ = 0 ∨ ⌈(m : ℚ) / 2⌉ - ⌊(m : ℚ) / 2⌋ = 1 := by
  rw [← Int.cast_natCast, rat_ceil_intCast_div_two, rat_floor_intCast_div_two]
  omega

private lemma ceil_floor_of_add_of_sub_eq_zero_or_one {a b : ℤ}
    (h : a - b = 0 ∨ a - b = 1) :
    ⌈((a + b : ℤ) : ℚ) / 2⌉ = a ∧ ⌊((a + b : ℤ) : ℚ) / 2⌋ = b := by
  rw [rat_ceil_intCast_div_two, rat_floor_intCast_div_two]
  omega

private lemma sqEnergy_sub_diffAvgMap {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) :
    sqEnergy d - sqEnergy (diffAvgMap hn d) =
      ∑ k : Fin n,
        (⌈((d.entry k).val : ℚ) / 2⌉ - ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋) *
          (⌈((d.entry k).val : ℚ) / 2⌉ - ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ - 1) := by
  let u : Fin n → ℤ := fun k ↦ ⌈((d.entry k).val : ℚ) / 2⌉
  let v : Fin n → ℤ := fun k ↦ ⌊((d.entry k).val : ℚ) / 2⌋
  have hd_eq : ∀ k : Fin n, ((d.entry k).val : ℤ) = u k + v k := fun k ↦ by
    dsimp only [u, v]
    rw [add_comm, floor_add_ceil_natCast_div_two]
  have he_eq : ∀ k : Fin n, (((diffAvgMap hn d).entry k).val : ℤ) = u k + v (addInt k 1) :=
    fun k ↦ coe_diffAvgMap_entry hn d k
  have hsum_v : (∑ k : Fin n, v (addInt k 1)) = ∑ k : Fin n, v k := sum_addInt_one v
  have hsum_v2 : (∑ k : Fin n, (v (addInt k 1)) ^ 2) = ∑ k : Fin n, (v k) ^ 2 :=
    sum_addInt_one (fun k ↦ (v k) ^ 2)
  have hsq_d : sqEnergy d =
      2 * (∑ k : Fin n, (u k) ^ 2) + 2 * (∑ k : Fin n, (v k) ^ 2) -
        ∑ k : Fin n, (u k - v k) ^ 2 := by
    rw [sqEnergy]
    have hid : ∀ k : Fin n, ((d.entry k).val : ℤ) ^ 2 =
        2 * (u k) ^ 2 + 2 * (v k) ^ 2 - (u k - v k) ^ 2 := fun k ↦ by
      rw [hd_eq k]
      ring
    simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_e : sqEnergy (diffAvgMap hn d) =
      2 * (∑ k : Fin n, (u k) ^ 2) + 2 * (∑ k : Fin n, (v k) ^ 2) -
        ∑ k : Fin n, (u k - v (addInt k 1)) ^ 2 := by
    rw [sqEnergy]
    have hid : ∀ k : Fin n, (((diffAvgMap hn d).entry k).val : ℤ) ^ 2 =
        2 * (u k) ^ 2 + 2 * (v (addInt k 1)) ^ 2 - (u k - v (addInt k 1)) ^ 2 := fun k ↦ by
      rw [he_eq k]
      ring
    simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_v2]
  have huv_sq : ∀ k : Fin n, (u k - v k) ^ 2 = u k - v k := fun k ↦ by
    have h := ceil_sub_floor_natCast_eq_zero_or_one (d.entry k).val
    dsimp only [u, v]
    rcases h with h | h <;> nlinarith
  have hlin : (∑ k : Fin n, (u k - v k) ^ 2) = ∑ k : Fin n, (u k - v (addInt k 1)) := by
    simp_rw [huv_sq, Finset.sum_sub_distrib, hsum_v]
  rw [hsq_d, hsq_e]
  have hdiff :
      (2 * (∑ k : Fin n, (u k) ^ 2) + 2 * (∑ k : Fin n, (v k) ^ 2) -
          ∑ k : Fin n, (u k - v k) ^ 2) -
        (2 * (∑ k : Fin n, (u k) ^ 2) + 2 * (∑ k : Fin n, (v k) ^ 2) -
          ∑ k : Fin n, (u k - v (addInt k 1)) ^ 2) =
      (∑ k : Fin n, (u k - v (addInt k 1)) ^ 2) - ∑ k : Fin n, (u k - v (addInt k 1)) := by
    rw [hlin]
    ring
  rw [hdiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [u, v]
  ring

private lemma isMonotoneMeasure_negSqEnergy {N n : ℕ} (hn : 3 ≤ n) :
    IsMonotoneMeasure (diffAvgMap (N := N) hn) negSqEnergy := by
  rw [isMonotoneMeasure_iff]
  intro d
  have hnonneg : 0 ≤ sqEnergy d - sqEnergy (diffAvgMap hn d) := by
    rw [sqEnergy_sub_diffAvgMap hn d]
    exact Finset.sum_nonneg fun k _ ↦ int_mul_sub_one_nonneg _
  have hle : (sqEnergy (diffAvgMap hn d) : ℝ) ≤ (sqEnergy d : ℝ) := by exact_mod_cast (by omega :
    sqEnergy (diffAvgMap hn d) ≤ sqEnergy d)
  rw [negSqEnergy, negSqEnergy]
  linarith

private lemma sub_succ_eq_zero_or_one_of_negSqEnergy_eq {N n : ℕ} (hn : 3 ≤ n)
    (d : RhythmDiff N n) (heq : negSqEnergy (diffAvgMap hn d) = negSqEnergy d) (k : Fin n) :
    ⌈((d.entry k).val : ℚ) / 2⌉ - ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ = 0 ∨
      ⌈((d.entry k).val : ℚ) / 2⌉ - ⌊((d.entry (addInt k 1)).val : ℚ) / 2⌋ = 1 := by
  have hsq : sqEnergy d - sqEnergy (diffAvgMap hn d) = 0 := by
    rw [negSqEnergy, negSqEnergy] at heq
    have hreal : (sqEnergy (diffAvgMap hn d) : ℝ) = (sqEnergy d : ℝ) := by linarith
    have hint : sqEnergy (diffAvgMap hn d) = sqEnergy d := by exact_mod_cast hreal
    omega
  rw [sqEnergy_sub_diffAvgMap hn d] at hsq
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ int_mul_sub_one_nonneg _).mp hsq
    k (Finset.mem_univ k)
  exact (int_mul_sub_one_eq_zero_iff _).mp hzero

private lemma iterate_ceil_floor_of_mem_periodicPts {N n : ℕ} (hn : 3 ≤ n)
    (d : RhythmDiff N n) (hd : d ∈ Function.periodicPts (diffAvgMap hn)) :
    ∀ t : ℕ,
      (∀ k : Fin n,
        ⌈((((diffAvgMap hn)^[t] d).entry k).val : ℚ) / 2⌉ = ⌈((d.entry k).val : ℚ) / 2⌉ ∧
          ⌊((((diffAvgMap hn)^[t] d).entry k).val : ℚ) / 2⌋ =
            ⌊((d.entry (addInt k (t : ℤ))).val : ℚ) / 2⌋) ∧
      (∀ k : Fin n,
        ⌈((d.entry k).val : ℚ) / 2⌉ - ⌊((d.entry (addInt k ((t + 1 : ℕ) : ℤ))).val : ℚ) / 2⌋ = 0 ∨
          ⌈((d.entry k).val : ℚ) / 2⌉ -
            ⌊((d.entry (addInt k ((t + 1 : ℕ) : ℤ))).val : ℚ) / 2⌋ = 1)
  | 0 => by
    refine ⟨fun k ↦ ⟨rfl, by simp⟩, fun k ↦ ?_⟩
    have h0 := (isMonotoneMeasure_negSqEnergy (N := N) hn).iterate_succ_eq_of_mem_periodicPts hd 0
    simp only [Function.iterate_zero, id_eq] at h0
    simpa using sub_succ_eq_zero_or_one_of_negSqEnergy_eq hn d h0 k
  | t + 1 => by
    obtain ⟨ih_cf, ih_sub⟩ := iterate_ceil_floor_of_mem_periodicPts hn d hd t
    have hcf_succ : ∀ k : Fin n,
        ⌈((((diffAvgMap hn)^[t + 1] d).entry k).val : ℚ) / 2⌉ = ⌈((d.entry k).val : ℚ) / 2⌉ ∧
          ⌊((((diffAvgMap hn)^[t + 1] d).entry k).val : ℚ) / 2⌋ =
            ⌊((d.entry (addInt k ((t + 1 : ℕ) : ℤ))).val : ℚ) / 2⌋ := by
      intro k
      rw [Function.iterate_succ_apply']
      have hcoe : ((((diffAvgMap hn ((diffAvgMap hn)^[t] d)).entry k).val : ℤ)) =
          ⌈((d.entry k).val : ℚ) / 2⌉ +
            ⌊((d.entry (addInt k ((t + 1 : ℕ) : ℤ))).val : ℚ) / 2⌋ := by
        rw [coe_diffAvgMap_entry, (ih_cf k).1, (ih_cf (addInt k 1)).2, addInt_add]
        have hrew : (1 : ℤ) + (t : ℤ) = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hrew]
      rw [← Int.cast_natCast, hcoe]
      exact ceil_floor_of_add_of_sub_eq_zero_or_one (ih_sub k)
    refine ⟨hcf_succ, fun k ↦ ?_⟩
    have ht1 :=
      (isMonotoneMeasure_negSqEnergy (N := N) hn).iterate_succ_eq_of_mem_periodicPts hd (t + 1)
    rw [Function.iterate_succ_apply'] at ht1
    have hsub := sub_succ_eq_zero_or_one_of_negSqEnergy_eq hn ((diffAvgMap hn)^[t + 1] d) ht1 k
    rw [(hcf_succ k).1, (hcf_succ (addInt k 1)).2, addInt_add] at hsub
    have hrew : (1 : ℤ) + ((t + 1 : ℕ) : ℤ) = ((t + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    simpa only [hrew] using hsub

private lemma diffWidth_le_one_of_mem_periodicPts {N n : ℕ} (hn : 3 ≤ n)
    (d : RhythmDiff N n) (hd : d ∈ Function.periodicPts (diffAvgMap hn)) :
    diffWidth d ≤ 1 := by
  have hcf := iterate_ceil_floor_of_mem_periodicPts hn d hd
  have hpairs : ∀ i j : Fin n,
      ⌈((d.entry i).val : ℚ) / 2⌉ - ⌊((d.entry j).val : ℚ) / 2⌋ = 0 ∨
        ⌈((d.entry i).val : ℚ) / 2⌉ - ⌊((d.entry j).val : ℚ) / 2⌋ = 1 := by
    intro i j
    let t : ℕ := (j - addInt i 1).val
    have hij : addInt i ((t + 1 : ℕ) : ℤ) = j := by
      have : NeZero n := ⟨i.pos.ne'⟩
      have hrew : ((t + 1 : ℕ) : ℤ) = (1 : ℤ) + (t : ℤ) := by push_cast; ring
      rw [hrew, ← addInt_add]
      dsimp only [t]
      rw [addInt_coe, add_sub_cancel]
    simpa only [hij] using (hcf t).2 i
  rw [diffWidth_le_iff (by omega : 1 ≤ n) d]
  intro i j
  have hi : ((d.entry i).val : ℤ) =
      ⌈((d.entry i).val : ℚ) / 2⌉ + ⌊((d.entry i).val : ℚ) / 2⌋ := by
    rw [add_comm, floor_add_ceil_natCast_div_two]
  have hj : ((d.entry j).val : ℤ) =
      ⌈((d.entry j).val : ℚ) / 2⌉ + ⌊((d.entry j).val : ℚ) / 2⌋ := by
    rw [add_comm, floor_add_ceil_natCast_div_two]
  have hij1 := hpairs i j
  have hij2 := hpairs j i
  rw [abs_le]
  omega

/-- Characterization of periodicity under `Papers.arxiv_2209_02868.diffAvgMap`: a difference
vector $\boldsymbol{d} \in \mathbf{D}_N^n$ ($3 \le n$) is periodic under
`Papers.arxiv_2209_02868.diffAvgMap` if and only if its width satisfies
`Papers.arxiv_2209_02868.diffWidth d ≤ 1`. -/
theorem diff_mem_periodicPts_diffAvgMap_iff {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) :
    d ∈ Function.periodicPts (diffAvgMap hn) ↔ diffWidth d ≤ 1 :=
  ⟨diffWidth_le_one_of_mem_periodicPts hn d, diff_mem_periodicPts_of_diffWidth_le_one hn d⟩

/-- Smoothness criterion: for $3 \le n$, a rhythm $\boldsymbol{a} \in \mathbf{R}_N^n$ is smooth
if and only if the width of its difference vector satisfies $w(d(\boldsymbol{a})) \le 1$. -/
theorem isSmooth_iff_diffWidth_le_one {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    IsSmooth hn a ↔ diffWidth (rhythmDiff a) ≤ 1 := by
  rw [isSmooth_iff_mem_periodicPts, mem_periodicPts_rhythmAvgMap_iff,
    diff_mem_periodicPts_diffAvgMap_iff]

end SmoothnessCriterion

end Papers.arxiv_2209_02868
