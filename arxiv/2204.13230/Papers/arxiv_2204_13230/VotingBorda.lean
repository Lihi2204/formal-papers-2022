module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Saari, "Connecting Arrow's
   Theorem, Voting Theory, and the Traveling Salesperson Problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald G. Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2204_13230.CommonSpace

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Voting Profiles, Borda Projection, and Introductory Example

This module formalizes voter preference profiles, pairwise majority tallies, difference-from-average
pairwise vectors $\mathbf{d}_A^n(P)$, McGarvey integer realizability, the equivalence between the
Borda Count and orthogonal projection onto the strongly transitive subspace $\mathbb{ST}_A^n$, and
the introductory 70-voter 3-candidate profile, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13230.Ballot`, `Papers.arxiv_2204_13230.ballotRank`,
  `Papers.arxiv_2204_13230.ballotPrefers`, `Papers.arxiv_2204_13230.Profile`:
  strict linear ballots on `Fin n`, 0-indexed candidate rank, strict preference relation, and
  $N$-voter profiles.
* `Papers.arxiv_2204_13230.pairTally`, `Papers.arxiv_2204_13230.profilePairVec`,
  `Papers.arxiv_2204_13230.exists_profile_profilePairVec_eq_of_int`:
  pairwise majority tallies, difference-from-average vector $\mathbf{d}_A^n(P) \in
  \mathbb{R}_A^{\binom{n}{2}}$, and McGarvey realizability of arbitrary integer vectors in
  $\mathbb{R}_A^{\binom{n}{2}}$ by concrete voter profiles.
* `Papers.arxiv_2204_13230.bordaScore`,
  `Papers.arxiv_2204_13230.bordaScore_eq_sum_pairTally`,
  `Papers.arxiv_2204_13230.bordaScore_eq_avg_add_asymVertexSum`,
  `Papers.arxiv_2204_13230.bordaScore_sub_bordaScore`,
  `Papers.arxiv_2204_13230.bordaScore_sub_eq_mul_stProj`,
  `Papers.arxiv_2204_13230.introProfile70`:
  Borda Count $\mathcal{B}(A_j)$, equivalence between Borda score differences and the orthogonal
  projection $\mathbf{d}^n_{A, \mathrm{st}}$ onto $\mathbb{ST}_A^n$, and the introductory 70-voter
  3-candidate cyclic profile.

## Source correspondence

* Introductory 70-voter example and difference-from-average pairwise tallies (Section 1.1,
  , , , ,
  ): `Ballot`, `Profile`, `pairTally`, `profilePairVec`, `introProfile70`.
* Borda Count as orthogonal projection onto $\mathbb{ST}_A^n$ (Section 2.1, ,
  ): `bordaScore`, `bordaScore_eq_avg_add_asymVertexSum`,
  `bordaScore_sub_bordaScore`, `bordaScore_sub_eq_mul_stProj`.

## Formalization Notes

None (see `KemenyBorda.lean` and `README.md#formalization-notes` for ).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2204_13230

/-! ### 1. Voter Profiles, Pairwise Tallies, Difference Vectors, and McGarvey Realizability -/

/-- A strict linear ballot over `n` candidates, represented as `σ : Equiv.Perm (Fin n)` mapping
0-indexed rank `r : Fin n` (`0` = top choice, `n - 1` = bottom choice) to candidate `σ r`. -/
abbrev Ballot (n : ℕ) : Type := Equiv.Perm (Fin n)

/-- The 0-indexed rank `σ.symm c : Fin n` assigned to candidate `c` by ballot `σ`. -/
def ballotRank {n : ℕ} (σ : Ballot n) (c : Fin n) : Fin n := σ.symm c

theorem ballotRank_def {n : ℕ} (σ : Ballot n) (c : Fin n) :
    ballotRank σ c = σ.symm c := by rfl

@[simp, grind =]
theorem ballotRank_apply {n : ℕ} (σ : Ballot n) (r : Fin n) :
    ballotRank σ (σ r) = r := by exact σ.symm_apply_apply r

@[simp, grind =]
theorem apply_ballotRank {n : ℕ} (σ : Ballot n) (c : Fin n) :
    σ (ballotRank σ c) = c := by exact σ.apply_symm_apply c

@[simp, grind =]
theorem ballotRank_refl {n : ℕ} (c : Fin n) :
    ballotRank (Equiv.refl (Fin n)) c = c := by rfl

@[simp, grind =]
theorem ballotRank_symm {n : ℕ} (σ : Ballot n) (c : Fin n) :
    ballotRank σ.symm c = σ c := by rfl

theorem ballotRank_injective {n : ℕ} (σ : Ballot n) :
    Function.Injective (ballotRank σ) := by exact σ.symm.injective

@[simp, grind =]
theorem ballotRank_inj {n : ℕ} {σ : Ballot n} {i j : Fin n} :
    ballotRank σ i = ballotRank σ j ↔ i = j := by exact σ.symm.injective.eq_iff

/-- Ballot `σ` strictly prefers candidate `i` over candidate `j` if `i` has a strictly smaller
0-indexed rank than `j`. -/
def ballotPrefers {n : ℕ} (σ : Ballot n) (i j : Fin n) : Prop :=
  (ballotRank σ i : ℕ) < (ballotRank σ j : ℕ)

theorem ballotPrefers_def {n : ℕ} (σ : Ballot n) (i j : Fin n) :
    ballotPrefers σ i j ↔ (ballotRank σ i : ℕ) < (ballotRank σ j : ℕ) := by rfl

@[simp, grind =]
theorem ballotPrefers_iff_rank_lt {n : ℕ} (σ : Ballot n) (i j : Fin n) :
    ballotPrefers σ i j ↔ ballotRank σ i < ballotRank σ j := by rfl

instance instDecidableRelBallotPrefers {n : ℕ} (σ : Ballot n) :
    DecidableRel (ballotPrefers σ) := fun i j =>
  decidable_of_iff ((ballotRank σ i : ℕ) < (ballotRank σ j : ℕ)) (ballotPrefers_def σ i j).symm

theorem not_ballotPrefers_self {n : ℕ} (σ : Ballot n) (i : Fin n) :
    ¬ ballotPrefers σ i i := by
  rw [ballotPrefers_def]
  exact Nat.lt_irrefl _

theorem ballotPrefers_irrefl {n : ℕ} (σ : Ballot n) (i : Fin n) :
    ¬ ballotPrefers σ i i := not_ballotPrefers_self σ i

theorem ballotPrefers_asymm {n : ℕ} {σ : Ballot n} {i j : Fin n}
    (h : ballotPrefers σ i j) : ¬ ballotPrefers σ j i := by
  rw [ballotPrefers_def] at h ⊢
  exact Nat.lt_asymm h

theorem ballotPrefers_trans {n : ℕ} {σ : Ballot n} {i j k : Fin n}
    (hij : ballotPrefers σ i j) (hjk : ballotPrefers σ j k) :
    ballotPrefers σ i k := by
  rw [ballotPrefers_def] at hij hjk ⊢
  exact Nat.lt_trans hij hjk

theorem ballotPrefers_ne {n : ℕ} {σ : Ballot n} {i j : Fin n}
    (h : ballotPrefers σ i j) : i ≠ j :=
  fun heq => ballotPrefers_irrefl σ i (heq ▸ h)

theorem ballotPrefers_or_symm {n : ℕ} (σ : Ballot n) {i j : Fin n} (hij : i ≠ j) :
    ballotPrefers σ i j ∨ ballotPrefers σ j i := by
  rw [ballotPrefers_def, ballotPrefers_def]
  have hr : (ballotRank σ i : ℕ) ≠ (ballotRank σ j : ℕ) :=
    fun h => hij (ballotRank_injective σ (Fin.ext h))
  exact Nat.lt_or_gt_of_ne hr

@[grind =]
theorem not_ballotPrefers_iff_of_ne {n : ℕ} (σ : Ballot n) {i j : Fin n} (hij : i ≠ j) :
    ¬ ballotPrefers σ i j ↔ ballotPrefers σ j i :=
  ⟨fun h => (ballotPrefers_or_symm σ hij).resolve_left h, ballotPrefers_asymm⟩

@[grind =]
theorem ballotPrefers_refl_iff {n : ℕ} (i j : Fin n) :
    ballotPrefers (Equiv.refl (Fin n)) i j ↔ i < j := by
  simp [ballotPrefers_iff_rank_lt]

@[grind =]
theorem ballotPrefers_apply_iff {n : ℕ} (σ : Ballot n) (r s : Fin n) :
    ballotPrefers σ (σ r) (σ s) ↔ r < s := by
  simp [ballotPrefers_iff_rank_lt]

/-- An `N`-voter preference profile over `n` candidates. -/
abbrev Profile (N n : ℕ) : Type := Fin N → Ballot n

/-- Pairwise majority tally counting the voters `v : Fin N` who rank `i` strictly above `j`. -/
def pairTally {N n : ℕ} (P : Profile N n) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin N => ballotPrefers (P v) i j).card

theorem pairTally_def {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    pairTally P i j = (Finset.univ.filter fun v : Fin N => ballotPrefers (P v) i j).card := by rfl

theorem pairTally_eq_sum_ite {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    pairTally P i j = ∑ v : Fin N, if ballotPrefers (P v) i j then 1 else 0 := by
  rw [pairTally_def, Finset.card_filter]

@[simp, grind =]
theorem pairTally_self {N n : ℕ} (P : Profile N n) (i : Fin n) :
    pairTally P i i = 0 := by simp [pairTally]

@[simp]
theorem pairTally_empty {n : ℕ} (P : Profile 0 n) (i j : Fin n) :
    pairTally P i j = 0 := by simp [pairTally]

theorem pairTally_le {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    pairTally P i j ≤ N := by
  rw [pairTally_def]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N))
    (fun v => ballotPrefers (P v) i j)

/-- For distinct candidates `i ≠ j`, every voter ranks either `i` above `j` or `j` above `i`, so
the opposing pairwise tallies sum to `N`. -/
theorem pairTally_add_swap {N n : ℕ} (P : Profile N n) {i j : Fin n} (hij : i ≠ j) :
    pairTally P i j + pairTally P j i = N := by
  simp only [pairTally]
  have hdisj : Disjoint
      (Finset.univ.filter fun v : Fin N => ballotPrefers (P v) i j)
      (Finset.univ.filter fun v : Fin N => ballotPrefers (P v) j i) :=
    Finset.disjoint_filter.mpr fun v _ h1 h2 => ballotPrefers_asymm h1 h2
  have hunion :
      (Finset.univ.filter fun v : Fin N => ballotPrefers (P v) i j) ∪
        (Finset.univ.filter fun v : Fin N => ballotPrefers (P v) j i) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ballotPrefers_or_symm (P v) hij
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Difference-from-average pairwise comparison vector $\mathbf{d}_A^n(P) \in
\mathbb{R}_A^{\binom{n}{2}}$ of a profile `P`, whose `(i, j)` entry for `i ≠ j` equals
$\frac{1}{2}[\text{tally}(i, j) - \text{tally}(j, i)] = \text{tally}(i, j) - \frac{N}{2}$. -/
noncomputable def profilePairVec {N n : ℕ} (P : Profile N n) : AsymPairSpace n :=
  ofSkewFun (fun i j => ((pairTally P i j : ℝ) - (pairTally P j i : ℝ)) / 2)
    (fun i j => by ring)

theorem profilePairVec_def {N n : ℕ} (P : Profile N n) :
    profilePairVec P =
      ofSkewFun (fun i j => ((pairTally P i j : ℝ) - (pairTally P j i : ℝ)) / 2)
        (fun i j => by ring) := by rfl

@[simp, grind =]
theorem asymEntry_profilePairVec {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    asymEntry (profilePairVec P) i j =
      ((pairTally P i j : ℝ) - (pairTally P j i : ℝ)) / 2 :=
  asymEntry_ofSkewFun _ _ i j

theorem asymEntry_profilePairVec_of_ne {N n : ℕ} (P : Profile N n) {i j : Fin n} (hij : i ≠ j) :
    asymEntry (profilePairVec P) i j = (pairTally P i j : ℝ) - (N : ℝ) / 2 := by
  rw [asymEntry_profilePairVec]
  have hsum : (pairTally P i j : ℝ) + (pairTally P j i : ℝ) = (N : ℝ) := by
    exact_mod_cast pairTally_add_swap P hij
  linarith

@[simp, grind =]
theorem profilePairVec_empty {n : ℕ} (P : Profile 0 n) :
    profilePairVec P = 0 := by
  rw [ext_asymEntry]
  intro i j
  simp [asymEntry_profilePairVec]

/-- Concatenation of an `N₁`-voter profile and an `N₂`-voter profile into an `(N₁ + N₂)`-voter
profile. -/
def appendProfile {N₁ N₂ n : ℕ} (P₁ : Profile N₁ n) (P₂ : Profile N₂ n) :
    Profile (N₁ + N₂) n :=
  Fin.addCases P₁ P₂

theorem appendProfile_def {N₁ N₂ n : ℕ} (P₁ : Profile N₁ n) (P₂ : Profile N₂ n) :
    appendProfile P₁ P₂ = Fin.addCases P₁ P₂ := by rfl

@[simp, grind =]
theorem pairTally_appendProfile {N₁ N₂ n : ℕ} (P₁ : Profile N₁ n) (P₂ : Profile N₂ n)
    (i j : Fin n) :
    pairTally (appendProfile P₁ P₂) i j = pairTally P₁ i j + pairTally P₂ i j := by
  simp only [pairTally_eq_sum_ite, appendProfile, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right]

@[simp, grind =]
theorem profilePairVec_appendProfile {N₁ N₂ n : ℕ} (P₁ : Profile N₁ n) (P₂ : Profile N₂ n) :
    profilePairVec (appendProfile P₁ P₂) = profilePairVec P₁ + profilePairVec P₂ := by
  rw [ext_asymEntry]
  intro i j
  simp only [asymEntry_add, asymEntry_profilePairVec, pairTally_appendProfile, Nat.cast_add]
  ring

/-! #### Elementary Two-Voter Pair Profiles and McGarvey Realizability -/

private theorem two_le_of_fin_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) : 2 ≤ n := by
  by_contra hlt
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
  exact hab (Subsingleton.elim a b)

private theorem card_erase_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = n - 2 := by
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  omega

private noncomputable def elemRankFwd {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : Fin n) : Fin n :=
  have hn : 2 ≤ n := two_le_of_fin_ne hab
  let S : Finset (Fin n) := (Finset.univ.erase a).erase b
  let e : Fin (n - 2) ≃o S := S.orderIsoOfFin (card_erase_two hab)
  if hca : c = a then ⟨0, by omega⟩
  else if hcb : c = b then ⟨1, by omega⟩
  else
    have hcS : c ∈ S := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩
    ⟨2 + (e.symm ⟨c, hcS⟩ : ℕ), by have := (e.symm ⟨c, hcS⟩).2; omega⟩

private noncomputable def elemRankRev {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : Fin n) : Fin n :=
  have hn : 2 ≤ n := two_le_of_fin_ne hab
  let S : Finset (Fin n) := (Finset.univ.erase a).erase b
  let e : Fin (n - 2) ≃o S := S.orderIsoOfFin (card_erase_two hab)
  if hca : c = a then ⟨n - 2, by omega⟩
  else if hcb : c = b then ⟨n - 1, by omega⟩
  else
    have hcS : c ∈ S := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩
    ⟨(Fin.rev (e.symm ⟨c, hcS⟩) : ℕ), by have := (Fin.rev (e.symm ⟨c, hcS⟩)).2; omega⟩

private theorem val_elemRankFwd_a {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (elemRankFwd hab a : ℕ) = 0 := by simp [elemRankFwd]

private theorem val_elemRankFwd_b {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (elemRankFwd hab b : ℕ) = 1 := by simp [elemRankFwd, hab.symm]

private theorem val_elemRankFwd_other {n : ℕ} {a b c : Fin n} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (elemRankFwd hab c : ℕ) =
      2 + ((((Finset.univ.erase a).erase b).orderIsoOfFin (card_erase_two hab)).symm
        ⟨c, Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩⟩ : ℕ) := by
  simp [elemRankFwd, hca, hcb]

private theorem val_elemRankRev_a {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (elemRankRev hab a : ℕ) = n - 2 := by simp [elemRankRev]

private theorem val_elemRankRev_b {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (elemRankRev hab b : ℕ) = n - 1 := by simp [elemRankRev, hab.symm]

private theorem val_elemRankRev_other {n : ℕ} {a b c : Fin n} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (elemRankRev hab c : ℕ) =
      (Fin.rev ((((Finset.univ.erase a).erase b).orderIsoOfFin (card_erase_two hab)).symm
        ⟨c, Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩⟩) : ℕ) := by
  simp [elemRankRev, hca, hcb]

private theorem le_val_elemRankFwd_other {n : ℕ} {a b c : Fin n} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    2 ≤ (elemRankFwd hab c : ℕ) := by
  rw [val_elemRankFwd_other hab hca hcb]; omega

private theorem val_elemRankRev_other_lt {n : ℕ} {a b c : Fin n} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (elemRankRev hab c : ℕ) < n - 2 := by
  rw [val_elemRankRev_other hab hca hcb]
  exact (Fin.rev ((((Finset.univ.erase a).erase b).orderIsoOfFin (card_erase_two hab)).symm
    ⟨c, Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩⟩)).2

private theorem elemRankFwd_injective {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Function.Injective (elemRankFwd hab) := by
  intro x y hxy
  have hval := congrArg Fin.val hxy
  by_cases hxa : x = a
  · rw [hxa, val_elemRankFwd_a] at hval
    by_cases hya : y = a
    · exact hxa.trans hya.symm
    · by_cases hyb : y = b
      · rw [hyb, val_elemRankFwd_b] at hval; omega
      · have := le_val_elemRankFwd_other hab hya hyb; omega
  · by_cases hxb : x = b
    · rw [hxb, val_elemRankFwd_b] at hval
      by_cases hya : y = a
      · rw [hya, val_elemRankFwd_a] at hval; omega
      · by_cases hyb : y = b
        · exact hxb.trans hyb.symm
        · have := le_val_elemRankFwd_other hab hya hyb; omega
    · by_cases hya : y = a
      · rw [hya, val_elemRankFwd_a] at hval
        have := le_val_elemRankFwd_other hab hxa hxb; omega
      · by_cases hyb : y = b
        · rw [hyb, val_elemRankFwd_b] at hval
          have := le_val_elemRankFwd_other hab hxa hxb; omega
        · rw [val_elemRankFwd_other hab hxa hxb, val_elemRankFwd_other hab hya hyb] at hval
          have hidx :
              (((Finset.univ.erase a).erase b).orderIsoOfFin (card_erase_two hab)).symm ⟨x, _⟩ =
                (((Finset.univ.erase a).erase b).orderIsoOfFin (card_erase_two hab)).symm ⟨y, _⟩ :=
            Fin.ext (by omega)
          exact congrArg Subtype.val (OrderIso.injective _ hidx)

private theorem elemRankRev_injective {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Function.Injective (elemRankRev hab) := by
  have hn : 2 ≤ n := two_le_of_fin_ne hab
  intro x y hxy
  have hval := congrArg Fin.val hxy
  by_cases hxa : x = a
  · rw [hxa, val_elemRankRev_a] at hval
    by_cases hya : y = a
    · exact hxa.trans hya.symm
    · by_cases hyb : y = b
      · rw [hyb, val_elemRankRev_b] at hval; omega
      · have := val_elemRankRev_other_lt hab hya hyb; omega
  · by_cases hxb : x = b
    · rw [hxb, val_elemRankRev_b] at hval
      by_cases hya : y = a
      · rw [hya, val_elemRankRev_a] at hval; omega
      · by_cases hyb : y = b
        · exact hxb.trans hyb.symm
        · have := val_elemRankRev_other_lt hab hya hyb; omega
    · have := val_elemRankRev_other_lt hab hxa hxb
      by_cases hya : y = a
      · rw [hya, val_elemRankRev_a] at hval; omega
      · by_cases hyb : y = b
        · rw [hyb, val_elemRankRev_b] at hval; omega
        · rw [val_elemRankRev_other hab hxa hxb, val_elemRankRev_other hab hya hyb] at hval
          have hrev :
              Fin.rev ((((Finset.univ.erase a).erase b).orderIsoOfFin
                (card_erase_two hab)).symm ⟨x, _⟩) =
              Fin.rev ((((Finset.univ.erase a).erase b).orderIsoOfFin
                (card_erase_two hab)).symm ⟨y, _⟩) := Fin.ext hval
          exact congrArg Subtype.val (OrderIso.injective _ (Fin.rev_injective hrev))

private noncomputable def elemPairProfile {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Profile 2 n :=
  ![(Equiv.ofBijective (elemRankFwd hab)
      (Finite.injective_iff_bijective.mp (elemRankFwd_injective hab))).symm,
    (Equiv.ofBijective (elemRankRev hab)
      (Finite.injective_iff_bijective.mp (elemRankRev_injective hab))).symm]

private theorem asymEntry_profilePairVec_elemPairProfile {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (i j : Fin n) :
    asymEntry (profilePairVec (elemPairProfile hab)) i j =
      if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0 := by
  have hn : 2 ≤ n := two_le_of_fin_ne hab
  by_cases hij : i = j
  · subst hij
    have hnot1 : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
    have hnot2 : ¬ (i = b ∧ i = a) := fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
    rw [asymEntry_self, ite_eq_right hnot1, ite_eq_right hnot2]
  · rw [asymEntry_profilePairVec_of_ne _ hij, pairTally_eq_sum_ite, Fin.sum_univ_two]
    have hp0 : ballotPrefers (elemPairProfile hab 0) i j ↔
        (elemRankFwd hab i : ℕ) < (elemRankFwd hab j : ℕ) := by
      rw [ballotPrefers_def]; rfl
    have hp1 : ballotPrefers (elemPairProfile hab 1) i j ↔
        (elemRankRev hab i : ℕ) < (elemRankRev hab j : ℕ) := by
      rw [ballotPrefers_def]; rfl
    simp only [hp0, hp1]
    by_cases hia : i = a
    · rw [hia, val_elemRankFwd_a, val_elemRankRev_a]
      by_cases hjb : j = b
      · rw [hjb, val_elemRankFwd_b, val_elemRankRev_b]
        simp only [true_and, ↓reduceIte]
        split_ifs <;> try omega
        norm_num
      · have hja : j ≠ a := fun h => hij (hia.trans h.symm)
        have h1 := le_val_elemRankFwd_other hab hja hjb
        have h2 := val_elemRankRev_other_lt hab hja hjb
        simp only [true_and, hjb, ↓reduceIte, hab, false_and]
        split_ifs <;> try omega
        norm_num
    · by_cases hib : i = b
      · rw [hib, val_elemRankFwd_b, val_elemRankRev_b]
        by_cases hja : j = a
        · rw [hja, val_elemRankFwd_a, val_elemRankRev_a]
          simp only [hab.symm, false_and, true_and, ↓reduceIte]
          split_ifs <;> try omega
          norm_num
        · have hjb : j ≠ b := fun h => hij (hib.trans h.symm)
          have h1 := le_val_elemRankFwd_other hab hja hjb
          have h2 := val_elemRankRev_other_lt hab hja hjb
          simp only [hab.symm, false_and, true_and, hja, ↓reduceIte]
          split_ifs <;> try omega
          norm_num
      · have hi1 := le_val_elemRankFwd_other hab hia hib
        have hi2 := val_elemRankRev_other_lt hab hia hib
        by_cases hja : j = a
        · rw [hja, val_elemRankFwd_a, val_elemRankRev_a]
          simp only [hia, hib, false_and, ↓reduceIte]
          split_ifs <;> try omega
          norm_num
        · by_cases hjb : j = b
          · rw [hjb, val_elemRankFwd_b, val_elemRankRev_b]
            simp only [hia, hib, false_and, ↓reduceIte]
            split_ifs <;> try omega
            norm_num
          · rw [val_elemRankFwd_other hab hia hib, val_elemRankRev_other hab hia hib,
              val_elemRankFwd_other hab hja hjb, val_elemRankRev_other hab hja hjb]
            let e := ((Finset.univ.erase a).erase b).orderIsoOfFin (card_erase_two hab)
            set ui : Fin (n - 2) := e.symm
              ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩⟩
            set uj : Fin (n - 2) := e.symm
              ⟨j, Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩⟩
            have hui_ne : (ui : ℕ) ≠ (uj : ℕ) := fun h =>
              hij (congrArg Subtype.val (e.symm.injective (Fin.ext h)))
            have hrev_iff : (Fin.rev ui : ℕ) < (Fin.rev uj : ℕ) ↔ (uj : ℕ) < (ui : ℕ) := by
              simp only [Fin.val_rev]; have := ui.2; have := uj.2; omega
            simp only [hia, hib, false_and, ↓reduceIte, hrev_iff]
            rcases Nat.lt_or_gt_of_ne hui_ne with hlt | hgt
            · have h1 : 2 + (ui : ℕ) < 2 + (uj : ℕ) := by omega
              have h2 : ¬ (uj : ℕ) < (ui : ℕ) := by omega
              simp [h1, h2]
            · have h1 : ¬ (2 + (ui : ℕ) < 2 + (uj : ℕ)) := by omega
              simp [h1, hgt]

private theorem exists_profile_nat_smul_elem {n : ℕ} {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    ∃ (N : ℕ) (P : Profile N n),
      ∀ i j : Fin n,
        asymEntry (profilePairVec P) i j =
          (k : ℝ) * (if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0) := by
  induction k with
  | zero =>
    exact ⟨0, Fin.elim0, fun i j => by simp⟩
  | succ k ih =>
    obtain ⟨N, P, hP⟩ := ih
    refine ⟨N + 2, appendProfile P (elemPairProfile hab), fun i j => ?_⟩
    rw [profilePairVec_appendProfile, asymEntry_add, hP i j,
      asymEntry_profilePairVec_elemPairProfile hab i j, Nat.cast_add, Nat.cast_one]
    ring

private theorem exists_profile_int_coord {n : ℕ} (p : OrderedPair n) (z : ℤ) :
    ∃ (N : ℕ) (P : Profile N n),
      ∀ q : OrderedPair n, profilePairVec P q = if q = p then (z : ℝ) else 0 := by
  have hab : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rcases le_total 0 z with hz | hz
  · obtain ⟨N, P, hP⟩ := exists_profile_nat_smul_elem hab z.toNat
    refine ⟨N, P, fun q => ?_⟩
    rw [← asymEntry_of_lt (profilePairVec P) q.2, hP q.1.1 q.1.2]
    have hnot_rev : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := by
      rintro ⟨h1, h2⟩
      exact lt_asymm p.2 (h1 ▸ h2 ▸ q.2)
    have hz_eq : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz
    by_cases hqp : q = p
    · subst hqp; simp [hz_eq]
    · have hpair : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) :=
        fun ⟨h1, h2⟩ => hqp (Subtype.ext (Prod.ext h1 h2))
      simp [hqp, hpair, hnot_rev]
  · obtain ⟨N, P, hP⟩ := exists_profile_nat_smul_elem hab.symm (-z).toNat
    refine ⟨N, P, fun q => ?_⟩
    rw [← asymEntry_of_lt (profilePairVec P) q.2, hP q.1.1 q.1.2]
    have hnot_fwd : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := by
      rintro ⟨h1, h2⟩
      exact lt_asymm p.2 (h1 ▸ h2 ▸ q.2)
    have hz_eq : ((-z).toNat : ℝ) = -(z : ℝ) := by
      have hnn : 0 ≤ -z := by omega
      have hcast : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg hnn
      have hreal : (((-z).toNat : ℕ) : ℝ) = ((-z : ℤ) : ℝ) := by exact_mod_cast hcast
      simpa using hreal
    by_cases hqp : q = p
    · subst hqp
      simp [hab.symm, hz_eq]
    · have hpair : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) :=
        fun ⟨h1, h2⟩ => hqp (Subtype.ext (Prod.ext h1 h2))
      simp [hqp, hpair, hnot_fwd]

/-- McGarvey integer realizability: every skew-symmetric pairwise vector
$d \in \mathbb{R}_A^{\binom{n}{2}}$ with integer coordinates arises as `profilePairVec P` for some
concrete `N`-voter preference profile `P : Profile N n`. -/
theorem exists_profile_profilePairVec_eq_of_int {n : ℕ} (d : AsymPairSpace n)
    (hint : ∀ p : OrderedPair n, ∃ z : ℤ, d p = (z : ℝ)) :
    ∃ (N : ℕ) (P : Profile N n), profilePairVec P = d := by
  classical
  suffices ∀ s : Finset (OrderedPair n),
      ∃ (N : ℕ) (P : Profile N n),
        ∀ q : OrderedPair n, profilePairVec P q = if q ∈ s then d q else 0 by
    obtain ⟨N, P, hP⟩ := this Finset.univ
    refine ⟨N, P, ?_⟩
    ext q
    simpa using hP q
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, fun q => by simp⟩
  | @insert p t hpt ih =>
    obtain ⟨N₁, P₁, hP₁⟩ := ih
    obtain ⟨z, hz⟩ := hint p
    obtain ⟨N₂, P₂, hP₂⟩ := exists_profile_int_coord p z
    refine ⟨N₁ + N₂, appendProfile P₁ P₂, fun q => ?_⟩
    rw [profilePairVec_appendProfile, PiLp.add_apply, hP₁ q, hP₂ q, ← hz]
    by_cases hqp : q = p
    · subst hqp; simp [hpt]
    · simp [hqp]

/-! ### 2. Borda Count, Orthogonal Projection Equivalence, and Introductory 70-Voter Example -/

/-- The Borda Count score $\mathcal{B}(A_j)$ of candidate `j` in profile `P`, assigning
`n - 1 - r` points whenever a voter places `j` in 0-indexed rank `r`. -/
def bordaScore {N n : ℕ} (P : Profile N n) (j : Fin n) : ℝ :=
  ∑ v : Fin N, ((n - 1 - (ballotRank (P v) j : ℕ) : ℕ) : ℝ)

theorem bordaScore_def {N n : ℕ} (P : Profile N n) (j : Fin n) :
    bordaScore P j = ∑ v : Fin N, ((n - 1 - (ballotRank (P v) j : ℕ) : ℕ) : ℝ) := by rfl

@[simp, grind =]
theorem bordaScore_empty {n : ℕ} (P : Profile 0 n) (j : Fin n) :
    bordaScore P j = 0 := by simp [bordaScore]

@[simp, grind =]
theorem bordaScore_appendProfile {N₁ N₂ n : ℕ} (P₁ : Profile N₁ n) (P₂ : Profile N₂ n)
    (j : Fin n) :
    bordaScore (appendProfile P₁ P₂) j = bordaScore P₁ j + bordaScore P₂ j := by
  simp only [bordaScore, appendProfile, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- For a single ballot `σ`, the Borda points `n - 1 - ballotRank σ j` awarded to candidate `j`
equal the number of candidates strictly ranked below `j`. -/
theorem sub_ballotRank_eq_card_ballotPrefers {n : ℕ} (σ : Ballot n) (j : Fin n) :
    n - 1 - (ballotRank σ j : ℕ) =
      (Finset.univ.filter fun k : Fin n => ballotPrefers σ j k).card := by
  let r₀ : Fin n := ballotRank σ j
  have hbij :
      (Finset.univ.filter fun k : Fin n => ballotPrefers σ j k).card =
        (Finset.univ : Finset (Fin (n - 1 - (r₀ : ℕ)))).card := by
    refine Finset.card_bij
      (fun k hk => ⟨(ballotRank σ k : ℕ) - (r₀ : ℕ) - 1, by
        have hlt : (r₀ : ℕ) < (ballotRank σ k : ℕ) := (Finset.mem_filter.mp hk).2
        have hk_lt := (ballotRank σ k).2
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        have hlt₁ : (r₀ : ℕ) < (ballotRank σ k₁ : ℕ) := (Finset.mem_filter.mp hk₁).2
        have hlt₂ : (r₀ : ℕ) < (ballotRank σ k₂ : ℕ) := (Finset.mem_filter.mp hk₂).2
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact ballotRank_injective σ (Fin.ext (by omega)))
      (fun s _ => ⟨σ ⟨(r₀ : ℕ) + 1 + (s : ℕ), by have := s.2; have := r₀.2; omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballotPrefers_def,
          ballotRank_apply]
        change (r₀ : ℕ) < (r₀ : ℕ) + 1 + (s : ℕ)
        omega, by
        ext; dsimp only; rw [ballotRank_apply]; change ((r₀ : ℕ) + 1 + (s : ℕ)) - (r₀ : ℕ) - 1 = s
        omega⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- A candidate's Borda score equals the sum of its pairwise majority tallies against all other
candidates. -/
theorem bordaScore_eq_sum_pairTally {N n : ℕ} (P : Profile N n) (j : Fin n) :
    bordaScore P j = ∑ k ∈ Finset.univ.erase j, (pairTally P j k : ℝ) := by
  rw [bordaScore_def]
  have h1 : ∀ v : Fin N,
      ((n - 1 - (ballotRank (P v) j : ℕ) : ℕ) : ℝ) =
        ∑ k : Fin n, if ballotPrefers (P v) j k then (1 : ℝ) else 0 := fun v => by
    rw [sub_ballotRank_eq_card_ballotPrefers (P v) j, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have herase :
      (∑ k : Fin n, ∑ v : Fin N, if ballotPrefers (P v) j k then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.univ.erase j,
          ∑ v : Fin N, if ballotPrefers (P v) j k then (1 : ℝ) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp
  rw [herase]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairTally_eq_sum_ite, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- Borda–Projection affine formula: $\mathcal{B}(A_j) = \frac{(n - 1) N}{2} + \mathcal{S}_A(A_j)$
where $\mathcal{S}_A(A_j)$ is the vertex sum of `profilePairVec P`. -/
theorem bordaScore_eq_avg_add_asymVertexSum {N n : ℕ} (hn : 1 ≤ n) (P : Profile N n)
    (j : Fin n) :
    bordaScore P j = ((n : ℝ) - 1) * (N : ℝ) / 2 + asymVertexSum (profilePairVec P) j := by
  rw [bordaScore_eq_sum_pairTally, asymVertexSum_def,
    ← Finset.add_sum_erase _ (fun k => asymEntry (profilePairVec P) j k) (Finset.mem_univ j),
    asymEntry_self, zero_add]
  have hterm : ∀ k ∈ Finset.univ.erase j,
      (pairTally P j k : ℝ) = (N : ℝ) / 2 + asymEntry (profilePairVec P) j k := fun k hk => by
    rw [asymEntry_profilePairVec_of_ne P (Finset.ne_of_mem_erase hk).symm]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hn]
  ring

/-- Difference of Borda scores equals the difference of vertex sums $\mathcal{S}_A(A_j) -
\mathcal{S}_A(A_k)$ of `profilePairVec P`. -/
theorem bordaScore_sub_bordaScore {N n : ℕ} (P : Profile N n) (j k : Fin n) :
    bordaScore P j - bordaScore P k =
      asymVertexSum (profilePairVec P) j - asymVertexSum (profilePairVec P) k := by
  have hn : 1 ≤ n := Nat.one_le_of_lt j.2
  rw [bordaScore_eq_avg_add_asymVertexSum hn P j, bordaScore_eq_avg_add_asymVertexSum hn P k]
  ring

/-- Equivalence between the Borda Count and orthogonal projection onto $\mathbb{ST}_A^n$:
$\mathcal{B}(A_j) - \mathcal{B}(A_k) = n \cdot (\mathbf{d}^n_{A, \mathrm{st}})_{j, k}$. -/
theorem bordaScore_sub_eq_mul_stProj {N n : ℕ} (P : Profile N n) (j k : Fin n) :
    bordaScore P j - bordaScore P k =
      (n : ℝ) * asymEntry (stProj n (profilePairVec P)) j k := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt j.pos)
  rw [asymEntry_stProj, bordaScore_sub_bordaScore, mul_div_cancel₀ _ hn_ne]

/-- Ordering equivalence between Borda scores and the orthogonal projection
$\mathbf{d}^n_{A, \mathrm{st}}$. -/
theorem bordaScore_lt_iff_asymEntry_stProj_pos {N n : ℕ} (P : Profile N n) (j k : Fin n) :
    bordaScore P k < bordaScore P j ↔ 0 < asymEntry (stProj n (profilePairVec P)) j k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  have hsub := bordaScore_sub_eq_mul_stProj P j k
  constructor
  · intro hlt
    have hpos : 0 < (n : ℝ) * asymEntry (stProj n (profilePairVec P)) j k := by linarith
    exact pos_of_mul_pos_right hpos (le_of_lt hn_pos)
  · intro hpos
    have hmul : 0 < (n : ℝ) * asymEntry (stProj n (profilePairVec P)) j k := mul_pos hn_pos hpos
    linarith

/-! #### Introductory 70-Voter 3-Candidate Profile -/

private def introBallot012 : Ballot 3 := Equiv.refl (Fin 3)

private def introBallot120 : Ballot 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def introBallot201 : Ballot 3 := introBallot120.symm

/-- Introductory 70-voter profile over 3 candidates (`0, 1, 2` for $A_1, A_2, A_3$):
25 voters rank $A_1 \succ A_2 \succ A_3$, 23 rank $A_2 \succ A_3 \succ A_1$, and
22 rank $A_3 \succ A_1 \succ A_2$. -/
def introProfile70 : Profile 70 3 := fun v =>
  if (v : ℕ) < 25 then introBallot012
  else if (v : ℕ) < 48 then introBallot120
  else introBallot201

/-- Pairwise majority tallies of `introProfile70`: $47:23$ on $(A_1, A_2)$, $48:22$ on
$(A_2, A_3)$, and $45:25$ on $(A_3, A_1)$. -/
theorem pairTally_introProfile70 :
    pairTally introProfile70 0 1 = 47 ∧ pairTally introProfile70 1 0 = 23 ∧
      pairTally introProfile70 1 2 = 48 ∧ pairTally introProfile70 2 1 = 22 ∧
      pairTally introProfile70 2 0 = 45 ∧ pairTally introProfile70 0 2 = 25 := by
  decide

/-- Difference-from-average entries of `introProfile70`: $d_{1, 2} = 12$, $d_{2, 3} = 13$, and
$d_{1, 3} = -10$. -/
theorem asymEntry_profilePairVec_introProfile70 :
    asymEntry (profilePairVec introProfile70) 0 1 = 12 ∧
      asymEntry (profilePairVec introProfile70) 1 2 = 13 ∧
      asymEntry (profilePairVec introProfile70) 0 2 = -10 := by
  obtain ⟨h01, h10, h12, h21, h20, h02⟩ := pairTally_introProfile70
  simp only [asymEntry_profilePairVec, h01, h10, h12, h21, h20, h02]
  norm_num

/-- The pairwise majority comparisons of `introProfile70` form a strict cycle and fail
transitivity. -/
theorem not_isTransitivePairVec_introProfile70 :
    ¬ IsTransitivePairVec (profilePairVec introProfile70) := by
  intro htrans
  obtain ⟨h01, h12, h02⟩ := asymEntry_profilePairVec_introProfile70
  have h := htrans.pos_trans (i := 0) (j := 1) (k := 2) (by linarith) (by linarith)
  linarith

/-- Vertex sums $\mathcal{S}_A(A_j)$ of `introProfile70` equal $(2, 1, -3)$. -/
theorem asymVertexSum_introProfile70 :
    asymVertexSum (profilePairVec introProfile70) 0 = 2 ∧
      asymVertexSum (profilePairVec introProfile70) 1 = 1 ∧
      asymVertexSum (profilePairVec introProfile70) 2 = -3 := by
  obtain ⟨h01, h12, h02⟩ := asymEntry_profilePairVec_introProfile70
  have h10 : asymEntry (profilePairVec introProfile70) 1 0 = -12 := by
    rw [asymEntry_swap, h01]
  have h20 : asymEntry (profilePairVec introProfile70) 2 0 = 10 := by
    rw [asymEntry_swap, h02]; norm_num
  have h21 : asymEntry (profilePairVec introProfile70) 2 1 = -13 := by
    rw [asymEntry_swap, h12]
  simp only [asymVertexSum_def, Fin.sum_univ_three, asymEntry_self, h01, h12, h02, h10, h20, h21]
  norm_num

/-- Borda Count scores $\mathcal{B}(A_j)$ of `introProfile70` equal $(72, 71, 67)$. -/
theorem bordaScore_introProfile70 :
    bordaScore introProfile70 0 = 72 ∧
      bordaScore introProfile70 1 = 71 ∧
      bordaScore introProfile70 2 = 67 := by
  obtain ⟨hs0, hs1, hs2⟩ := asymVertexSum_introProfile70
  have hn : 1 ≤ 3 := by decide
  rw [bordaScore_eq_avg_add_asymVertexSum hn introProfile70 0,
    bordaScore_eq_avg_add_asymVertexSum hn introProfile70 1,
    bordaScore_eq_avg_add_asymVertexSum hn introProfile70 2, hs0, hs1, hs2]
  norm_num

end Papers.arxiv_2204_13230
