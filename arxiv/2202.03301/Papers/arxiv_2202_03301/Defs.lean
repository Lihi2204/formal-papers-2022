module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao
   Xia, Fang-Wei Fu, Xiangyu Chen, "Some Results on the Improved Bound and Construction of
   Optimal $(r,\delta)$ LRCs", arXiv:2202.03301 (v1), https://arxiv.org/abs/2202.03301. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.FiniteFieldIncidence.ProjectiveLineResidue
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.LocallyRepairableCode.CoordLocality
public import PaperLib.InformationTheory.LocallyRepairableCode.InfoLocality
public import Mathlib.Algebra.Field.ZMod

import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Standing Definitions, Basic Lemmas, and Projective-Plane Infrastructure

This module establishes the standing definitions and Section II preliminaries for
`arXiv:2202.03301v1` (*Some Results on the Improved Bound and Construction of Optimal $(r,\delta)$
LRCs* by B. Chen, W. Fang, Y. Chen, S.-T. Xia, F.-W. Fu, and X. Chen):

## Main declarations

* `Papers.arxiv_2202_03301.HasDisjointMdsRepairGroups`: partition of the coordinate set `ι`
  into `ℓ` pairwise disjoint $[r + \delta - 1, r, \delta]$ MDS punctured local subcodes, together
  with divisibility, all-symbol $(r, \delta)$ locality, and reindexing invariance.
* `Papers.arxiv_2202_03301.lowerRowsParam`,
  `Papers.arxiv_2202_03301.nat_sub_eq_of_eq_localityBound`,
  `Papers.arxiv_2202_03301.finrank_dual_eq_of_isOptimalInfoLocalCode`:
  exact parameter identity for the lower-part row count $u = n - k - \ell(\delta - 1)$
  (Section II, ).
* `Papers.arxiv_2202_03301.johnson_unrestricted_mul_le`,
  `Papers.arxiv_2202_03301.johnson_restricted_mul_le`:
  the two binary constant-weight Johnson bounds (Section II, , ).
* `Papers.arxiv_2202_03301.lineSubmodule`, `Papers.arxiv_2202_03301.lineEquivTwoSubspace`,
  `Papers.arxiv_2202_03301.lineInterCount`, `Papers.arxiv_2202_03301.subspaceInterCount`,
  `Papers.arxiv_2202_03301.IsSunflower`: projective-plane $PG(2, q)$ infrastructure on
  `Configuration.ofField.projectivePlane F` (`ℙ F (Fin 3 → F)`).

## Source correspondence

* `main.tex`:
  * Section I–II (lines 157–189): `HasDisjointMdsRepairGroups`.
  *  (lines 191–199): `nat_sub_eq_of_eq_localityBound`.
  *  /  (lines 203–209): `johnson_unrestricted_mul_le`,
    `johnson_restricted_mul_le`.
  * Section III.B–C (lines 381–491): $PG(2, q)$ line/subspace dictionary and intersection count.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 1, Corollary 1, and
Theorem 2/2' discrepancies proved in downstream modules).
-/

public section

namespace Papers.arxiv_2202_03301

/-! ### 1. Disjoint MDS Local Repair Groups -/

section DisjointRepairGroups

variable {F ι : Type*} [Field F] [DecidableEq F]

/-- A linear code `C : LinearCode F ι` has **disjoint `(r, δ)` MDS local repair groups** if the
coordinate index set `ι` partitions into `ℓ` pairwise disjoint subsets `S : Fin ℓ → Finset ι` of
size `r + δ - 1` such that each punctured local subcode `puncture C (S i)` is an
`[r + δ - 1, r, δ]` MDS code. -/
def HasDisjointMdsRepairGroups (C : TauCeti.LinearCode F ι) (r δ : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (S : Fin ℓ → Finset ι),
    (∀ i, (S i).card = r + δ - 1) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∀ x : ι, ∃ i, x ∈ S i) ∧
    (∀ i, TauCeti.IsMDS (TauCeti.puncture C (S i : Set ι)) ∧
      Module.finrank F (TauCeti.puncture C (S i : Set ι)) = r)

/-- Defining equivalence for `HasDisjointMdsRepairGroups`. -/
theorem hasDisjointMdsRepairGroups_def (C : TauCeti.LinearCode F ι) (r δ : ℕ) :
    HasDisjointMdsRepairGroups C r δ ↔
      ∃ (ℓ : ℕ) (S : Fin ℓ → Finset ι),
        (∀ i, (S i).card = r + δ - 1) ∧
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        (∀ x : ι, ∃ i, x ∈ S i) ∧
        (∀ i, TauCeti.IsMDS (TauCeti.puncture C (S i : Set ι)) ∧
          Module.finrank F (TauCeti.puncture C (S i : Set ι)) = r) :=
  Iff.rfl

/-- Simp characterization of `HasDisjointMdsRepairGroups`. -/
@[simp, grind =]
theorem hasDisjointMdsRepairGroups_iff {C : TauCeti.LinearCode F ι} {r δ : ℕ} :
    HasDisjointMdsRepairGroups C r δ ↔
      ∃ (ℓ : ℕ) (S : Fin ℓ → Finset ι),
        (∀ i, (S i).card = r + δ - 1) ∧
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        (∀ x : ι, ∃ i, x ∈ S i) ∧
        (∀ i, TauCeti.IsMDS (TauCeti.puncture C (S i : Set ι)) ∧
          Module.finrank F (TauCeti.puncture C (S i : Set ι)) = r) :=
  Iff.rfl

/-- Any partition of `ι` into `ℓ` pairwise disjoint `Finset`s of cardinality `m` forces
`Fintype.card ι = ℓ * m`. -/
theorem card_eq_mul_of_partition [Fintype ι] {ℓ m : ℕ} {S : Fin ℓ → Finset ι}
    (hcard : ∀ i, (S i).card = m) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcov : ∀ x : ι, ∃ i, x ∈ S i) :
    Fintype.card ι = ℓ * m := by
  classical
  have hp : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint S :=
    fun i _ j _ hij ↦ hdisj i j hij
  have huniv : (Finset.univ : Finset ι) = Finset.univ.disjiUnion S hp := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_disjiUnion, true_and, true_iff]
    exact hcov x
  rw [← Finset.card_univ, huniv, Finset.card_disjiUnion]
  simp [hcard]

/-- Disjoint `(r, δ)` MDS local repair groups enforce divisibility `(r + δ - 1) ∣ Fintype.card ι`.
-/
theorem HasDisjointMdsRepairGroups.dvd_card [Fintype ι] {C : TauCeti.LinearCode F ι} {r δ : ℕ}
    (h : HasDisjointMdsRepairGroups C r δ) :
    (r + δ - 1) ∣ Fintype.card ι := by
  rcases h with ⟨ℓ, S, hcard, hdisj, hcov, -⟩
  rw [card_eq_mul_of_partition hcard hdisj hcov]
  exact dvd_mul_left _ _

/-- Each local MDS block `puncture C (S i)` of a disjoint `(r, δ)` MDS repair-group decomposition
has exact minimum Hamming distance `δ` when `1 ≤ δ`. -/
theorem hammingMinDist_puncture_eq_of_isMDS {C : TauCeti.LinearCode F ι} {S : Finset ι}
    {r δ : ℕ} (hδ : 1 ≤ δ) (hcard : S.card = r + δ - 1)
    (hmds : TauCeti.IsMDS (TauCeti.puncture C (S : Set ι)))
    (hdim : Module.finrank F (TauCeti.puncture C (S : Set ι)) = r) :
    (TauCeti.puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist = δ := by
  have heq := hmds.hammingMinDist_eq
  have hfc : Fintype.card ↥(S : Set ι) = S.card := Fintype.card_coe S
  rw [hfc, hcard, hdim] at heq
  have _ : Nontrivial (TauCeti.puncture C (S : Set ι)) :=
    Submodule.nontrivial_iff_ne_bot.mpr hmds.ne_bot
  have hrpos : 0 < Module.finrank F (TauCeti.puncture C (S : Set ι)) := Module.finrank_pos
  omega

/-- Every linear code with disjoint `(r, δ)` MDS repair groups (`1 ≤ δ`) satisfies
all-symbol `(r, δ)` locality `TauCeti.HasAllSymbolLocality C r δ`. -/
theorem HasDisjointMdsRepairGroups.hasAllSymbolLocality {C : TauCeti.LinearCode F ι} {r δ : ℕ}
    (hδ : 1 ≤ δ) (h : HasDisjointMdsRepairGroups C r δ) :
    TauCeti.HasAllSymbolLocality C r δ := by
  rw [TauCeti.hasAllSymbolLocality_iff]
  rcases h with ⟨ℓ, S, hcard, -, hcov, hmds⟩
  intro x
  rw [TauCeti.hasCoordLocality_iff]
  obtain ⟨i, hxi⟩ := hcov x
  refine ⟨S i, hxi, (hcard i).le, ?_⟩
  rw [hammingMinDist_puncture_eq_of_isMDS hδ (hcard i) (hmds i).1 (hmds i).2]

private lemma hasDisjointMdsRepairGroups_reindex_fwd {α β : Type*}
    {D : TauCeti.LinearCode F α} (f : β ≃ α) {r δ : ℕ}
    (h : HasDisjointMdsRepairGroups D r δ) :
    HasDisjointMdsRepairGroups (TauCeti.reindex D f) r δ := by
  classical
  rcases h with ⟨ℓ, S, hcard, hdisj, hcov, hmds⟩
  let S' : Fin ℓ → Finset β := fun i ↦ (S i).map f.symm.toEmbedding
  refine ⟨ℓ, S', fun i ↦ by simpa [S'] using hcard i, ?_, ?_, fun i ↦ ?_⟩
  · intro i j hij
    exact (Finset.disjoint_map f.symm.toEmbedding).mpr (hdisj i j hij)
  · intro x
    obtain ⟨i, hi⟩ := hcov (f x)
    exact ⟨i, Finset.mem_map.mpr ⟨f x, hi, f.symm_apply_apply x⟩⟩
  · let eSub : ↥(S' i : Set β) ≃ ↥(S i : Set α) :=
      { toFun := fun x ↦ ⟨f x.1, by
          rcases Finset.mem_map.mp (Finset.mem_coe.mp x.2) with ⟨a, ha, hax⟩
          dsimp only [Equiv.toEmbedding_apply] at hax
          rw [← hax, f.apply_symm_apply]
          exact Finset.mem_coe.mpr ha⟩
        invFun := fun y ↦ ⟨f.symm y.1, Finset.mem_coe.mpr
          (Finset.mem_map.mpr ⟨y.1, Finset.mem_coe.mp y.2, rfl⟩)⟩
        left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1) }
    have hpunc : TauCeti.puncture (TauCeti.reindex D f) (S' i : Set β) =
        TauCeti.reindex (TauCeti.puncture D (S i : Set α)) eSub := by
      ext z
      simp only [TauCeti.mem_puncture, TauCeti.mem_reindex]
      constructor
      · rintro ⟨w, ⟨x, hxD, hxw⟩, hwz⟩
        refine ⟨(S i : Set α).domRestrict x, ⟨x, hxD, fun _ ↦ rfl⟩, fun j ↦ ?_⟩
        simpa [Set.domRestrict, eSub, hxw j.1] using hwz j
      · rintro ⟨y, ⟨x, hxD, hxy⟩, hyz⟩
        refine ⟨x ∘ f, ⟨x, hxD, fun _ ↦ rfl⟩, fun j ↦ ?_⟩
        exact (hxy (eSub j)).trans (hyz j)
    rw [hpunc, TauCeti.isMDS_reindex_iff]
    refine ⟨(hmds i).1, ?_⟩
    have hpe : TauCeti.IsPermutationEquivalent
        (TauCeti.reindex (TauCeti.puncture D (S i : Set α)) eSub)
        (TauCeti.puncture D (S i : Set α)) :=
      TauCeti.isPermutationEquivalent_reindex _ eSub
    rw [hpe.isMonomialEquivalent.finrank_eq]
    exact (hmds i).2

/-- Disjoint `(r, δ)` MDS local repair groups are invariant under coordinate equivalences
`e : κ ≃ ι`. -/
theorem hasDisjointMdsRepairGroups_reindex_iff {κ : Type*}
    {C : TauCeti.LinearCode F ι} (e : κ ≃ ι) {r δ : ℕ} :
    HasDisjointMdsRepairGroups (TauCeti.reindex C e) r δ ↔
      HasDisjointMdsRepairGroups C r δ := by
  constructor
  · intro h
    have h1 := hasDisjointMdsRepairGroups_reindex_fwd e.symm h
    rwa [TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl] at h1
  · exact hasDisjointMdsRepairGroups_reindex_fwd e

end DisjointRepairGroups

/-! ### 2. Lemma 1: Lower-Row Count Formula -/

section Lemma1

/-- The lower-row count formula $u = d - 1 - (\lfloor (d - \delta)/(r + \delta - 1) \rfloor + 1)
(\delta - 1)$ from Lemma 1. -/
def lowerRowsParam (d r δ : ℕ) : ℕ :=
  d - 1 - ((d - δ) / (r + δ - 1) + 1) * (δ - 1)

/-- Defining equation for `lowerRowsParam`. -/
theorem lowerRowsParam_def (d r δ : ℕ) :
    lowerRowsParam d r δ = d - 1 - ((d - δ) / (r + δ - 1) + 1) * (δ - 1) := by
  unfold lowerRowsParam
  rfl

/-- **Lemma 1**: if $n, k, d, r, \delta$ are positive integers with $k \le n$,
$(r + \delta - 1) \mid n$, and $d = n - k + 1 - (\lceil k / r \rceil - 1)(\delta - 1)$, then
$\delta \le d$ and $n - k = \ell(\delta - 1) + u$ where $\ell = n / (r + \delta - 1)$ and
$u = \mathrm{lowerRowsParam}(d, r, \delta)$. -/
theorem nat_sub_eq_of_eq_localityBound {n k d r δ : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hr : 0 < r) (hδ : 0 < δ) (hkn : k ≤ n) (hdvd : r + δ - 1 ∣ n)
    (hopt : d = TauCeti.localityBound n k r δ) :
    δ ≤ d ∧
      ((d - δ) / (r + δ - 1) + 1) * (δ - 1) ≤ d - 1 ∧
      n - k = (n / (r + δ - 1)) * (δ - 1) + lowerRowsParam d r δ := by
  obtain ⟨ℓ, hnℓ⟩ := hdvd
  have hn_eq : n = ℓ * (r + δ - 1) := by rw [hnℓ, mul_comm]
  have hdiv_n : n / (r + δ - 1) = ℓ := by
    rw [hn_eq, Nat.mul_div_cancel _ (by omega)]
  have hbound : d = n - k + 1 - ((k + r - 1) / r - 1) * (δ - 1) := by
    rw [hopt, TauCeti.localityBound_eq_nat_div n k hr δ]
  set c : ℕ := (k + r - 1) / r
  have hc_pos : 1 ≤ c := Nat.div_pos (by omega) hr
  have hstep_cr : (c - 1) * r + r = c * r := by
    have : c = (c - 1) + 1 := by omega
    calc (c - 1) * r + r = ((c - 1) + 1) * r := by ring
      _ = c * r := by rw [← this]
  have hk_range : (c - 1) * r < k ∧ k ≤ c * r := by
    have hdm := Nat.div_add_mod (k + r - 1) r
    have hmod := Nat.mod_lt (k + r - 1) hr
    change r * c + (k + r - 1) % r = k + r - 1 at hdm
    rw [mul_comm r c] at hdm
    omega
  have hle_sub : (c - 1) * (δ - 1) ≤ n - k := by
    by_contra hlt
    push Not at hlt
    have : d = 0 := by omega
    omega
  have hk_le_lr : k ≤ ℓ * r := by
    have hδ1 : 1 ≤ δ := hδ
    rcases eq_or_lt_of_le hδ1 with hδeq | hδ2
    · subst hδeq
      rw [hn_eq] at hkn
      simpa using hkn
    · by_contra hgt
      push Not at hgt
      have hc_ge : ℓ + 1 ≤ c := by
        by_contra hlt
        push Not at hlt
        have h1 : c ≤ ℓ := by omega
        have h2 : k ≤ ℓ * r := hk_range.2.trans (Nat.mul_le_mul_right r h1)
        omega
      have h1 : ℓ * (δ - 1) ≤ (c - 1) * (δ - 1) :=
        Nat.mul_le_mul_right (δ - 1) (by omega)
      have h2 : ℓ * (r + δ - 1) = ℓ * r + ℓ * (δ - 1) := by
        have hadd : r + δ - 1 = r + (δ - 1) := by omega
        rw [hadd, mul_add]
      omega
  have hc_le_l : c ≤ ℓ := by
    by_contra hgt
    push Not at hgt
    have h1 : ℓ ≤ c - 1 := by omega
    have h2 : ℓ * r ≤ (c - 1) * r := Nat.mul_le_mul_right r h1
    omega
  have hℓ_pos : 1 ≤ ℓ := hc_pos.trans hc_le_l
  have hdiff_d : d - 1 + (c - 1) * (δ - 1) = n - k := by omega
  have hrem_lt : c * r - k < r := by omega
  have hmul_c : c * (δ - 1) = (c - 1) * (δ - 1) + (δ - 1) := by
    have : c = (c - 1) + 1 := by omega
    calc c * (δ - 1) = ((c - 1) + 1) * (δ - 1) := by rw [← this]
      _ = (c - 1) * (δ - 1) + (δ - 1) := by ring
  have hmul_lc : (ℓ - c) * (r + δ - 1) = (ℓ - c) * r + (ℓ - c) * (δ - 1) := by
    have h1 : r + δ - 1 = r + (δ - 1) := by omega
    rw [h1, mul_add]
  have hmul_lr : (ℓ - c) * r + c * r = ℓ * r := by
    rw [← add_mul, Nat.sub_add_cancel hc_le_l]
  have hmul_ld : (ℓ - c) * (δ - 1) + c * (δ - 1) = ℓ * (δ - 1) := by
    rw [← add_mul, Nat.sub_add_cancel hc_le_l]
  have hn_expand : n = ℓ * r + ℓ * (δ - 1) := by
    have h1 : r + δ - 1 = r + (δ - 1) := by omega
    rw [hn_eq, h1, mul_add]
  have hd_eq : d = δ + (ℓ - c) * (r + δ - 1) + (c * r - k) := by
    have hck : k ≤ c * r := hk_range.2
    omega
  have hδ_le_d : δ ≤ d := by omega
  have hrem_lt2 : c * r - k < r + δ - 1 := by omega
  have hdiv_d : (d - δ) / (r + δ - 1) = ℓ - c := by
    have heq : d - δ = (c * r - k) + (r + δ - 1) * (ℓ - c) := by
      rw [hd_eq, mul_comm]
      omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt2, zero_add]
  have hprod_le : ((d - δ) / (r + δ - 1) + 1) * (δ - 1) ≤ d - 1 := by
    rw [hdiv_d]
    have h1 : (ℓ - c + 1) * (δ - 1) = (ℓ - c) * (δ - 1) + (δ - 1) := by ring
    have h2 : (ℓ - c) * (δ - 1) ≤ (ℓ - c) * (r + δ - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨hδ_le_d, hprod_le, ?_⟩
  rw [hdiv_n, lowerRowsParam_def, hdiv_d]
  have h1 : ℓ * (δ - 1) = (ℓ - c + 1) * (δ - 1) + (c - 1) * (δ - 1) := by
    have h2 : ℓ = (ℓ - c + 1) + (c - 1) := by omega
    calc ℓ * (δ - 1) = ((ℓ - c + 1) + (c - 1)) * (δ - 1) := by rw [← h2]
      _ = (ℓ - c + 1) * (δ - 1) + (c - 1) * (δ - 1) := by ring
  omega

/-- Code-level Lemma 1: for any optimal `(r, δ)_i` LRC `C` (`1 ≤ r`, `1 ≤ δ`) with
`(r + δ - 1) ∣ Fintype.card ι`, `n - k = (n / (r + δ - 1)) * (δ - 1) + lowerRowsParam d r δ`. -/
theorem finrank_dual_eq_of_isOptimalInfoLocalCode {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 1 ≤ δ)
    (hdvd : r + δ - 1 ∣ Fintype.card ι) (hopt : TauCeti.IsOptimalInfoLocalCode C r δ) :
    Fintype.card ι - Module.finrank F C =
      (Fintype.card ι / (r + δ - 1)) * (δ - 1) +
        lowerRowsParam (C : Set (ι → F)).hammingMinDist r δ := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hopt.ne_bot
  have hk_pos : 0 < Module.finrank F C := Module.finrank_pos
  have hk_le_n : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hd_pos : 0 < (C : Set (ι → F)).hammingMinDist := by
    have hle := TauCeti.le_hammingMinDist_of_isOptimalInfoLocalCode hr hδ hopt
    omega
  exact (nat_sub_eq_of_eq_localityBound hk_pos hd_pos hr hδ hk_le_n hdvd
    hopt.hammingMinDist_eq).2.2

/-- Exact value of `lowerRowsParam` when $d = 2\delta + 1$. -/
theorem lowerRowsParam_two_mul_add_one (r δ : ℕ) (hδ : 1 ≤ δ) :
    lowerRowsParam (2 * δ + 1) r δ =
      2 * δ - ((δ + 1) / (r + δ - 1) + 1) * (δ - 1) := by
  rw [lowerRowsParam_def]
  have h1 : 2 * δ + 1 - 1 = 2 * δ := by omega
  have h2 : 2 * δ + 1 - δ = δ + 1 := by omega
  rw [h1, h2]

/-- Exact value of `lowerRowsParam` when $d = 2\delta + 2$. -/
theorem lowerRowsParam_two_mul_add_two (r δ : ℕ) (hδ : 1 ≤ δ) :
    lowerRowsParam (2 * δ + 2) r δ =
      2 * δ + 1 - ((δ + 2) / (r + δ - 1) + 1) * (δ - 1) := by
  rw [lowerRowsParam_def]
  have h1 : 2 * δ + 2 - 1 = 2 * δ + 1 := by omega
  have h2 : 2 * δ + 2 - δ = δ + 2 := by omega
  rw [h1, h2]

/-- Exact value of `lowerRowsParam` when $d = 3\delta$. -/
theorem lowerRowsParam_three_mul (r δ : ℕ) (hδ : 1 ≤ δ) :
    lowerRowsParam (3 * δ) r δ =
      3 * δ - 1 - ((2 * δ) / (r + δ - 1) + 1) * (δ - 1) := by
  rw [lowerRowsParam_def]
  have h2 : 3 * δ - δ = 2 * δ := by omega
  rw [h2]

/-- At $r = 2, d = 2\delta + 1$ ($\delta \ge 1$), `lowerRowsParam (2 * δ + 1) 2 δ = 2`. -/
@[simp]
theorem lowerRowsParam_r_two_d_two_mul_add_one {δ : ℕ} (hδ : 1 ≤ δ) :
    lowerRowsParam (2 * δ + 1) 2 δ = 2 := by
  rw [lowerRowsParam_two_mul_add_one 2 δ hδ]
  have hdiv : (δ + 1) / (2 + δ - 1) = 1 := by
    have h : 2 + δ - 1 = δ + 1 := by omega
    rw [h, Nat.div_self (by omega)]
  rw [hdiv]
  omega

/-- At $r = 2, d = 2\delta + 2$ ($\delta \ge 2$), `lowerRowsParam (2 * δ + 2) 2 δ = 3`. -/
@[simp]
theorem lowerRowsParam_r_two_d_two_mul_add_two {δ : ℕ} (hδ : 2 ≤ δ) :
    lowerRowsParam (2 * δ + 2) 2 δ = 3 := by
  rw [lowerRowsParam_two_mul_add_two 2 δ (by omega)]
  have hdiv : (δ + 2) / (2 + δ - 1) = 1 := by
    have h1 : 2 + δ - 1 = δ + 1 := by omega
    rw [h1]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hdiv]
  omega

end Lemma1

/-! ### 3. Lemma 2: Binary Constant-Weight Johnson Bounds -/

section JohnsonBounds

/-- **Lemma 2 (, part 1 / )**: if `C : Finset (ι → ZMod 2)` is a
binary constant-weight code of weight `w` and minimum distance at least `2 * δ` (`1 ≤ δ`), then
`C.card * Nat.choose w (w - δ + 1) ≤ Nat.choose (Fintype.card ι) (w - δ + 1)`. -/
theorem johnson_unrestricted_mul_le {ι : Type*} [Fintype ι]
    {C : Finset (ι → ZMod 2)} {δ w : ℕ} (hδ : 1 ≤ δ)
    (hw : ∀ c ∈ C, hammingNorm c = w)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * δ ≤ hammingDist x y) :
    C.card * Nat.choose w (w - δ + 1) ≤ Nat.choose (Fintype.card ι) (w - δ + 1) := by
  classical
  let t : ℕ := w - δ + 1
  have hdist_tri : ∀ x y : ι → ZMod 2, hammingDist x y ≤ hammingNorm x + hammingNorm y :=
    fun x y ↦ calc
      hammingDist x y ≤ hammingDist x 0 + hammingDist 0 y := hammingDist_triangle x 0 y
      _ = hammingNorm x + hammingNorm y := by simp [hammingDist_zero_right, hammingDist_zero_left]
  by_cases hδw : δ ≤ w
  · have ht_le_w : t ≤ w := by omega
    let supp : (ι → ZMod 2) → Finset ι := fun c ↦ Finset.univ.filter fun i ↦ c i ≠ 0
    have hsupp_card : ∀ c ∈ C, (supp c).card = w := fun c hc ↦ by
      simpa [supp, hammingNorm] using hw c hc
    have hdisj : (C : Set (ι → ZMod 2)).PairwiseDisjoint
        (fun c ↦ (supp c).powersetCard t) := by
      intro x hx y hy hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hTx hTy
      rw [Finset.mem_powersetCard] at hTx hTy
      have hsub : T ⊆ supp x ∩ supp y := Finset.subset_inter hTx.1 hTy.1
      have hinter_ge : t ≤ (supp x ∩ supp y).card := hTx.2 ▸ Finset.card_le_card hsub
      have hbin_eq_one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz ↦ by
        fin_cases z
        · exact absurd rfl hz
        · rfl
      have hbin : ∀ i ∈ supp x ∩ supp y, x i = y i := fun i hi ↦ by
        simp only [Finset.mem_inter, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hbin_eq_one (x i) hi.1, hbin_eq_one (y i) hi.2]
      have hdiff_sub : Finset.univ.filter (fun i ↦ x i ≠ y i) ⊆
          (supp x \ (supp x ∩ supp y)) ∪ (supp y \ (supp x ∩ supp y)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hix : x i = 0
        · have hiy : y i ≠ 0 := fun h ↦ hi (hix.trans h.symm)
          refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
          · simp [supp, hiy]
          · simp [supp, hix]
        · by_cases hiy : y i = 0
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
            · simp [supp, hix]
            · simp [supp, hiy]
          · exact absurd
              (hbin i (Finset.mem_inter.mpr ⟨by simp [supp, hix], by simp [supp, hiy]⟩)) hi
      have hdist_le : hammingDist x y ≤ (supp x).card + (supp y).card -
          2 * (supp x ∩ supp y).card := by
        have h1 : hammingDist x y ≤
            (supp x \ (supp x ∩ supp y)).card + (supp y \ (supp x ∩ supp y)).card := by
          calc hammingDist x y
              = (Finset.univ.filter fun i ↦ x i ≠ y i).card := rfl
            _ ≤ ((supp x \ (supp x ∩ supp y)) ∪ (supp y \ (supp x ∩ supp y))).card :=
                Finset.card_le_card hdiff_sub
            _ ≤ (supp x \ (supp x ∩ supp y)).card + (supp y \ (supp x ∩ supp y)).card :=
                Finset.card_union_le _ _
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left :
          supp x ∩ supp y ⊆ supp x)
        have h3 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right :
          supp x ∩ supp y ⊆ supp y)
        omega
      have hdxy := hd x hx y hy hxy
      rw [hsupp_card x hx, hsupp_card y hy] at hdist_le
      omega
    have hbi_sub : C.biUnion (fun c ↦ (supp c).powersetCard t) ⊆
        (Finset.univ : Finset ι).powersetCard t := by
      intro T hT
      rcases Finset.mem_biUnion.mp hT with ⟨c, -, hTc⟩
      rw [Finset.mem_powersetCard] at hTc ⊢
      exact ⟨Finset.subset_univ T, hTc.2⟩
    calc C.card * Nat.choose w t
        = ∑ c ∈ C, ((supp c).powersetCard t).card := by
          rw [Finset.sum_congr rfl fun c hc ↦ by
            rw [Finset.card_powersetCard, hsupp_card c hc]]
          simp [Finset.sum_const, smul_eq_mul]
      _ = (C.biUnion fun c ↦ (supp c).powersetCard t).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset ι).powersetCard t).card := Finset.card_le_card hbi_sub
      _ = Nat.choose (Fintype.card ι) t := by rw [Finset.card_powersetCard, Finset.card_univ]
  · have ht1 : t = 1 := by simp [t]; omega
    change C.card * w.choose t ≤ (Fintype.card ι).choose t
    rw [ht1, Nat.choose_one_right, Nat.choose_one_right]
    rcases Finset.eq_empty_or_nonempty C with rfl | ⟨c₀, hc₀⟩
    · simp
    · have hC1 : C.card ≤ 1 := by
        by_contra hlt
        push Not at hlt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
        have hdxy := hd x hx y hy hxy
        have htri := hdist_tri x y
        rw [hw x hx, hw y hy] at htri
        omega
      have hw_le : w ≤ Fintype.card ι := by
        rw [← hw c₀ hc₀]
        exact hammingNorm_le_card_fintype
      calc C.card * w ≤ 1 * w := Nat.mul_le_mul_right w hC1
        _ = w := one_mul w
        _ ≤ Fintype.card ι := hw_le

/-- Maximum-size form of Lemma 2 part 1:
`maxHammingConstWeightCodeCard 2 n (2 * δ) w * Nat.choose w (w - δ + 1) ≤ Nat.choose n (w - δ + 1)`.
-/
theorem maxHammingConstWeightCodeCard_le_unrestrictedJohnson {n δ w : ℕ} (hδ : 1 ≤ δ) :
    TauCeti.maxHammingConstWeightCodeCard 2 n (2 * δ) w * Nat.choose w (w - δ + 1) ≤
      Nat.choose n (w - δ + 1) := by
  obtain ⟨C, hw, hd, hcard⟩ :=
    TauCeti.exists_hammingConstWeightCode_card_eq (q := 2) n (2 * δ) w
  rw [← hcard]
  let e : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).toEquiv.symm
  let C' : Finset (Fin n → ZMod 2) := C.image (fun x i ↦ e (x i))
  have hcard' : C'.card = C.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact funext fun i ↦ e.injective (congrFun hxy i)
  have hw' : ∀ c ∈ C', hammingNorm c = w := by
    rintro c hc
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    have hzero : ∀ i, e (x i) ≠ 0 ↔ x i ≠ 0 := fun i ↦ by
      have he0 : e 0 = 0 := by decide
      rw [← he0]
      exact e.injective.ne_iff
    simpa [hammingNorm, hzero] using hw x hx
  have hd' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → 2 * δ ≤ hammingDist x y := by
    rintro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have hne : x₀ ≠ y₀ := fun h ↦ hxy (by subst h; rfl)
    have hdist : hammingDist (fun i ↦ e (x₀ i)) (fun i ↦ e (y₀ i)) = hammingDist x₀ y₀ := by
      simp [hammingDist, e.injective.ne_iff]
    rw [hdist]
    exact hd x₀ hx₀ y₀ hy₀ hne
  rw [← hcard']
  simpa using johnson_unrestricted_mul_le hδ hw' hd'

/-- **Lemma 2 (, part 2)**: for any binary constant-weight code
`C : Finset (ι → ZMod 2)` of constant weight `w` and pairwise distance at least `2 * δ`,
`(C.card : ℝ) * (w^2 - w * n + δ * n) ≤ δ * n`. -/
theorem johnson_restricted_mul_le {ι : Type*} [Fintype ι]
    {C : Finset (ι → ZMod 2)} {δ w : ℕ}
    (hw : ∀ c ∈ C, hammingNorm c = w)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * δ ≤ hammingDist x y) :
    (C.card : ℝ) * ((w : ℝ) ^ 2 - (w : ℝ) * (Fintype.card ι : ℝ) +
      (δ : ℝ) * (Fintype.card ι : ℝ)) ≤ (δ : ℝ) * (Fintype.card ι : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos C.card with hM0 | hMpos
  · simp only [hM0, Nat.cast_zero, zero_mul]
    positivity
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hnpos
  · have hι_empty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hMpos
    have hw0 : w = 0 := by
      have hc0 := hw c₀ hc₀
      have hcard0 : hammingNorm c₀ = 0 := by
        simp [hammingNorm, Finset.univ_eq_empty]
      omega
    simp [hw0]
  · have hα : 1 < Fintype.card (ZMod 2) := by simp
    have hsum_dist := TauCeti.boundedWeight_sum_hammingDist_le hα C
    have hm_sum : (∑ i : ι, ((C.card - TauCeti.coordSymbolCount C i 0 : ℕ) : ℝ)) =
        (C.card : ℝ) * (w : ℝ) := by
      have hcoord (i : ι) :
          C.card - TauCeti.coordSymbolCount C i 0 = (C.filter fun x ↦ x i ≠ 0).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := C) (fun x : ι → ZMod 2 ↦ x i = 0)
        simp only [← TauCeti.coordSymbolCount_def C i 0, ne_eq] at hpart ⊢
        omega
      have hnat : ∑ i : ι, (C.card - TauCeti.coordSymbolCount C i 0) = C.card * w := by
        simp_rw [hcoord, Finset.card_filter]
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun x hx ↦ by
          simpa [hammingNorm, Finset.card_filter] using hw x hx).trans (by simp)
      exact_mod_cast hnat
    have hcs : ((C.card : ℝ) * (w : ℝ)) ^ 2 ≤
        (Fintype.card ι : ℝ) *
          ∑ i : ι, ((C.card - TauCeti.coordSymbolCount C i 0 : ℕ) : ℝ) ^ 2 := by
      rw [← hm_sum]
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
        (f := fun i ↦ ((C.card - TauCeti.coordSymbolCount C i 0 : ℕ) : ℝ))
    have hpair : (C.card : ℝ) * ((C.card : ℝ) - 1) * (2 * (δ : ℝ)) ≤
        ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) := by
      have hnat : C.card * (C.card - 1) * (2 * δ) ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
        calc C.card * (C.card - 1) * (2 * δ)
            = ∑ x ∈ C, (C.erase x).card * (2 * δ) := by
              rw [Finset.sum_congr rfl fun x hx ↦ by
                rw [Finset.card_erase_of_mem hx]]
              simp [Finset.sum_const, smul_eq_mul, mul_assoc]
          _ = ∑ x ∈ C, ∑ _ ∈ C.erase x, (2 * δ) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ C, ∑ y ∈ C.erase x, hammingDist x y := by
              refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
              have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
              exact hd x hx y (Finset.mem_erase.mp hy).2 hxy
          _ ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
              refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset ?_
              exact Finset.erase_subset _ _
      have hcast : ((C.card * (C.card - 1) * (2 * δ) : ℕ) : ℝ) =
          (C.card : ℝ) * ((C.card : ℝ) - 1) * (2 * (δ : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hMpos]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hnat
    have hcard_z2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
    rw [hcard_z2, hm_sum] at hsum_dist
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hnpos
    have hM_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hMpos
    have hineq : (Fintype.card ι : ℝ) * ((C.card : ℝ) * ((C.card : ℝ) - 1) * (2 * (δ : ℝ))) ≤
        (Fintype.card ι : ℝ) * (2 * ((C.card : ℝ) * ((C.card : ℝ) * (w : ℝ)))) -
          2 * ((C.card : ℝ) * (w : ℝ)) ^ 2 := by
      have h1 : (Fintype.card ι : ℝ) * (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) ≤
          (Fintype.card ι : ℝ) * (2 * ((C.card : ℝ) * ((C.card : ℝ) * (w : ℝ))) -
            2 * ∑ i : ι, ((C.card - TauCeti.coordSymbolCount C i 0 : ℕ) : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left hpair hn_pos.le
      nlinarith
    have hfactor : 2 * (C.card : ℝ) * ((C.card : ℝ) * ((w : ℝ) ^ 2 - (w : ℝ) * (Fintype.card ι : ℝ)
        + (δ : ℝ) * (Fintype.card ι : ℝ)) - (δ : ℝ) * (Fintype.card ι : ℝ)) ≤ 0 := by
      nlinarith
    have hnonpos := nonpos_of_mul_nonpos_right hfactor (by positivity : (0 : ℝ) < 2 * (C.card : ℝ))
    linarith

end JohnsonBounds

/-! ### 4. Projective Plane `PG(2, q)` Line/Subspace Dictionary & Intersection Counts -/

section ProjectivePlaneHelpers

open scoped LinearAlgebra.Projectivization

/-- Submodule of `Fin 3 → F` orthogonal to the representative of a projective point/line `l`. -/
def lineSubmodule {F : Type*} [Field F] (l : ℙ F (Fin 3 → F)) : Submodule F (Fin 3 → F) where
  carrier := {v | v ⬝ᵥ l.rep = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, add_dotProduct] at hu hv ⊢
    rw [hu, hv, zero_add]
  zero_mem' := zero_dotProduct _
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul] at hv ⊢
    rw [hv, mul_zero]

/-- Membership in `lineSubmodule l` reduces to `v ⬝ᵥ l.rep = 0`. -/
@[simp, grind =]
theorem mem_lineSubmodule_iff {F : Type*} [Field F] {l : ℙ F (Fin 3 → F)} {v : Fin 3 → F} :
    v ∈ lineSubmodule l ↔ v ⬝ᵥ l.rep = 0 := by
  unfold lineSubmodule
  rfl

/-- `lineSubmodule l` is `2`-dimensional over `F`. -/
theorem finrank_lineSubmodule {F : Type*} [Field F] (l : ℙ F (Fin 3 → F)) :
    Module.finrank F (lineSubmodule l) = 2 := by
  let f : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun v ↦ v ⬝ᵥ l.rep
      map_add' := fun u v ↦ add_dotProduct u v l.rep
      map_smul' := fun c v ↦ by simp [smul_dotProduct] }
  have hker : LinearMap.ker f = lineSubmodule l := by
    ext v
    rw [LinearMap.mem_ker, mem_lineSubmodule_iff]
    rfl
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hne : l.rep ≠ 0 := l.rep_ne_zero
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨Pi.single i (c * (l.rep i)⁻¹), ?_⟩
    change (Pi.single i (c * (l.rep i)⁻¹)) ⬝ᵥ l.rep = c
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [Pi.single_eq_same, mul_assoc, inv_mul_cancel₀ hi]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi0
      exact absurd (Finset.mem_univ i) hi0
  have hrn := f.finrank_range_add_finrank_ker
  rw [hker, hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  omega

/-- Incidence `p ∈ l` in `Configuration.ofField.projectivePlane F` coincides with membership in
`(lineSubmodule l).projectivization`. -/
theorem mem_line_iff_mem_projectivization {F : Type*} [Field F] (p l : ℙ F (Fin 3 → F)) :
    p ∈ l ↔ p ∈ (lineSubmodule l).projectivization := by
  rw [Configuration.ofField.mem_iff, ← p.mk_rep, ← l.mk_rep, Projectivization.orthogonal_mk,
    Submodule.mk_mem_projectivization_iff, mem_lineSubmodule_iff, l.mk_rep]

/-- Two projective lines with equal `lineSubmodule`s are equal. -/
theorem lineSubmodule_injective {F : Type*} [Field F] :
    Function.Injective (lineSubmodule (F := F)) := by
  intro l₁ l₂ h
  let _ := Configuration.ofField.projectivePlane F
  obtain ⟨p₁, p₂, p₃, hp₁₂, hp₁₃, hp₂₃, hp₁, hp₂, hp₃⟩ :=
    Configuration.ProjectivePlane.exists_three_points_mem (P := ℙ F (Fin 3 → F)) l₁
  have hmem : ∀ p : ℙ F (Fin 3 → F), p ∈ l₁ → p ∈ l₂ := fun p hp ↦ by
    rw [mem_line_iff_mem_projectivization, ← h, ← mem_line_iff_mem_projectivization]
    exact hp
  exact Configuration.PartialLinear.eq_of_ne_point hp₁₂ hp₁ hp₂ (hmem p₁ hp₁) (hmem p₂ hp₂)

/-- Every `2`-dimensional subspace `V` of `Fin 3 → F` equals `lineSubmodule l` for a unique
projective line `l : ℙ F (Fin 3 → F)`. -/
theorem existsUnique_line_eq_lineSubmodule {F : Type*} [Field F]
    (V : Submodule F (Fin 3 → F)) (hV : Module.finrank F V = 2) :
    ∃! l : ℙ F (Fin 3 → F), lineSubmodule l = V := by
  let b := Module.finBasis F V
  let φ : (Fin 3 → F) →ₗ[F] (Fin (Module.finrank F V) → F) :=
    { toFun := fun w j ↦ (b j : Fin 3 → F) ⬝ᵥ w
      map_add' := fun u v ↦ funext fun j ↦ dotProduct_add _ u v
      map_smul' := fun c w ↦ funext fun j ↦ by simp [dotProduct_smul] }
  have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := by
    have hrn := φ.finrank_range_add_finrank_ker
    have hfin : Module.finrank F (Fin (Module.finrank F V) → F) = 2 := by
      rw [Module.finrank_fin_fun, hV]
    have hrle : Module.finrank F (LinearMap.range φ) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq hfin
    rw [Module.finrank_fin_fun] at hrn
    omega
  have hnt : Nontrivial (LinearMap.ker φ) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨w, hw0⟩ := exists_ne (0 : LinearMap.ker φ)
  have hw_ne : (w : Fin 3 → F) ≠ 0 := Subtype.coe_ne_coe.mpr hw0
  let l₀ := Projectivization.mk F (w : Fin 3 → F) hw_ne
  have hV_le : V ≤ lineSubmodule l₀ := by
    intro v hv
    let v' : V := ⟨v, hv⟩
    have hv_sum : v = ∑ j, b.repr v' j • (b j : Fin 3 → F) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr v').symm
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := F) (w : Fin 3 → F) hw_ne
    rw [mem_lineSubmodule_iff, ← ha, hv_sum, sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, Units.smul_def, smul_eq_mul]
    have hj : (b j : Fin 3 → F) ⬝ᵥ (w : Fin 3 → F) = 0 := congrFun (LinearMap.mem_ker.mp w.2) j
    simp [hj]
  have heq : lineSubmodule l₀ = V :=
    (Submodule.eq_of_le_of_finrank_eq hV_le (by rw [finrank_lineSubmodule, hV])).symm
  exact ⟨l₀, heq, fun l hl ↦ lineSubmodule_injective (hl.trans heq.symm)⟩

/-- Explicit equivalence between projective lines in `PG(2, F)` and `2`-dimensional subspaces of
`Fin 3 → F`, preserving point incidence. -/
noncomputable def lineEquivTwoSubspace (F : Type*) [Field F] :
    ℙ F (Fin 3 → F) ≃ {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2} where
  toFun l := ⟨lineSubmodule l, finrank_lineSubmodule l⟩
  invFun V := (existsUnique_line_eq_lineSubmodule V.1 V.2).choose
  left_inv l := lineSubmodule_injective
    ((existsUnique_line_eq_lineSubmodule (lineSubmodule l) (finrank_lineSubmodule l)).choose_spec.1)
  right_inv V := Subtype.ext (existsUnique_line_eq_lineSubmodule V.1 V.2).choose_spec.1

/-- The projective subspace associated to `lineEquivTwoSubspace F l` is `lineSubmodule l`. -/
@[simp, grind =]
theorem coe_lineEquivTwoSubspace_apply {F : Type*} [Field F] (l : ℙ F (Fin 3 → F)) :
    (lineEquivTwoSubspace F l : Submodule F (Fin 3 → F)) = lineSubmodule l := by
  unfold lineEquivTwoSubspace
  rfl

/-- Applying `(lineEquivTwoSubspace F).symm V` recovers the unique line whose `lineSubmodule` is
`V.1`. -/
@[simp, grind =]
theorem lineSubmodule_lineEquivTwoSubspace_symm {F : Type*} [Field F]
    (V : {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2}) :
    lineSubmodule ((lineEquivTwoSubspace F).symm V) = V.1 :=
  (existsUnique_line_eq_lineSubmodule V.1 V.2).choose_spec.1

/-- Incidence `p ∈ l` in `PG(2, F)` reduces to membership in `(lineEquivTwoSubspace F l).1`. -/
theorem mem_line_iff_mem_lineEquivTwoSubspace {F : Type*} [Field F]
    (p l : ℙ F (Fin 3 → F)) :
    p ∈ l ↔ p ∈ (lineEquivTwoSubspace F l).1.projectivization := by
  rw [coe_lineEquivTwoSubspace_apply]
  exact mem_line_iff_mem_projectivization p l

section FinitePG2

/-- Every projective line in `PG(2, q)` contains `q + 1` points. -/
theorem ncard_points_on_line_pg2 {F : Type*} [Field F] [Fintype F] (l : ℙ F (Fin 3 → F)) :
    ({p : ℙ F (Fin 3 → F) | p ∈ l}).ncard = Fintype.card F + 1 := by
  have heq : ({p : ℙ F (Fin 3 → F) | p ∈ l} : Set (ℙ F (Fin 3 → F))) =
      ((lineSubmodule l).projectivization : Set (ℙ F (Fin 3 → F))) := by
    ext p
    exact mem_line_iff_mem_projectivization p l
  rw [heq, FiniteFieldIncidence.ncard_projectivization_of_finrank_two (finrank_lineSubmodule l),
    Nat.card_eq_fintype_card]

/-- Every projective point in `PG(2, q)` lies on `q + 1` lines. -/
theorem ncard_lines_through_point_pg2 {F : Type*} [Field F] [Fintype F] (p : ℙ F (Fin 3 → F)) :
    ({l : ℙ F (Fin 3 → F) | p ∈ l}).ncard = Fintype.card F + 1 := by
  have hsymm : ∀ l : ℙ F (Fin 3 → F), p ∈ l ↔ l ∈ p := fun l ↦ by
    rw [Configuration.ofField.mem_iff, Configuration.ofField.mem_iff,
      Projectivization.orthogonal_comm]
  have heq : ({l : ℙ F (Fin 3 → F) | p ∈ l} : Set (ℙ F (Fin 3 → F))) =
      {l : ℙ F (Fin 3 → F) | l ∈ p} := by
    ext l
    exact hsymm l
  rw [heq]
  exact ncard_points_on_line_pg2 p

/-- Number of intersection points on line `L i` among a family `L : Fin ℓ → ℙ F (Fin 3 → F)` in
`PG(2, q)`. -/
noncomputable def lineInterCount {F : Type*} [Field F] {ℓ : ℕ}
    (L : Fin ℓ → ℙ F (Fin 3 → F)) (i : Fin ℓ) : ℕ :=
  ({p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j : Fin ℓ, j ≠ i ∧ p ∈ L j}).ncard

/-- Defining equation for `lineInterCount`. -/
theorem lineInterCount_def {F : Type*} [Field F] {ℓ : ℕ}
    (L : Fin ℓ → ℙ F (Fin 3 → F)) (i : Fin ℓ) :
    lineInterCount L i =
      ({p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j : Fin ℓ, j ≠ i ∧ p ∈ L j}).ncard := by
  unfold lineInterCount
  rfl

/-- Explicit union characterization of `lineInterCount`. -/
theorem lineInterCount_eq_ncard_iUnion {F : Type*} [Field F] {ℓ : ℕ}
    (L : Fin ℓ → ℙ F (Fin 3 → F)) (i : Fin ℓ) :
    lineInterCount L i =
      (⋃ j ∈ ({j : Fin ℓ | j ≠ i} : Set (Fin ℓ)),
        ({p : ℙ F (Fin 3 → F) | p ∈ L i} ∩ {p | p ∈ L j})).ncard := by
  unfold lineInterCount
  congr 1
  ext p
  simp

/-- Number of intersection `1`-subspaces on `V i` among a family of `2`-subspaces
`V : Fin ℓ → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2}`. -/
noncomputable def subspaceInterCount {F : Type*} [Field F] {ℓ : ℕ}
    (V : Fin ℓ → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2}) (i : Fin ℓ) : ℕ :=
  (⋃ j ∈ ({j : Fin ℓ | j ≠ i} : Set (Fin ℓ)),
    ((V i).1.projectivization : Set (ℙ F (Fin 3 → F))) ∩
      ((V j).1.projectivization : Set (ℙ F (Fin 3 → F)))).ncard

/-- Defining equation for `subspaceInterCount`. -/
theorem subspaceInterCount_def {F : Type*} [Field F] {ℓ : ℕ}
    (V : Fin ℓ → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2}) (i : Fin ℓ) :
    subspaceInterCount V i =
      (⋃ j ∈ ({j : Fin ℓ | j ≠ i} : Set (Fin ℓ)),
        ((V i).1.projectivization : Set (ℙ F (Fin 3 → F))) ∩
          ((V j).1.projectivization : Set (ℙ F (Fin 3 → F)))).ncard := by
  unfold subspaceInterCount
  rfl

/-- `lineInterCount` and `subspaceInterCount` agree under `lineEquivTwoSubspace F`. -/
theorem lineInterCount_eq_subspaceInterCount {F : Type*} [Field F] {ℓ : ℕ}
    (L : Fin ℓ → ℙ F (Fin 3 → F)) (i : Fin ℓ) :
    lineInterCount L i = subspaceInterCount (fun j ↦ lineEquivTwoSubspace F (L j)) i := by
  rw [lineInterCount_eq_ncard_iUnion]
  unfold subspaceInterCount
  congr 1
  ext p
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
  exact exists₂_congr fun j _ ↦ and_congr (mem_line_iff_mem_lineEquivTwoSubspace p (L i))
    (mem_line_iff_mem_lineEquivTwoSubspace p (L j))

/-- A family of projective lines `L : Fin ℓ → ℙ F (Fin 3 → F)` forms a **sunflower** if all lines
pass through a common point in `PG(2, q)`. -/
def IsSunflower {F : Type*} [Field F] {ℓ : ℕ} (L : Fin ℓ → ℙ F (Fin 3 → F)) : Prop :=
  ∃ p : ℙ F (Fin 3 → F), ∀ i : Fin ℓ, p ∈ L i

/-- Simp characterization of `IsSunflower`. -/
@[simp, grind =]
theorem isSunflower_iff {F : Type*} [Field F] {ℓ : ℕ} {L : Fin ℓ → ℙ F (Fin 3 → F)} :
    IsSunflower L ↔ ∃ p : ℙ F (Fin 3 → F), ∀ i : Fin ℓ, p ∈ L i :=
  Iff.rfl

end FinitePG2

end ProjectivePlaneHelpers

/-! ### 5. Non-Vacuity & Negative Benchmark Witnesses -/

section SanityWitnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity positive witness: a nontrivial `[4, 2, 3]_5` extended Reed–Solomon code satisfies
`HasDisjointMdsRepairGroups` for `(r = 2, δ = 3)`. -/
theorem exists_hasDisjointMdsRepairGroups_witness :
    ∃ C : TauCeti.LinearCode (ZMod 5) (Option (Fin 3)),
      C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 3 := by
  let C := TauCeti.extendedReedSolomonCode (fun i : Fin 3 ↦ (i : ZMod 5)) 2
  have hinj : Function.Injective (fun i : Fin 3 ↦ (i : ZMod 5)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hmds : TauCeti.IsMDS C :=
    TauCeti.isMDS_extendedReedSolomonCode hinj (by omega) (by simp)
  have hdim : Module.finrank (ZMod 5) C = 2 :=
    TauCeti.finrank_extendedReedSolomonCode hinj (by simp)
  refine ⟨C, hmds.ne_bot, 1, fun _ ↦ Finset.univ, ?_, ?_, ?_, ?_⟩
  · intro _; simp
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro x; exact ⟨0, Finset.mem_univ x⟩
  · intro _
    let e : (↥((Finset.univ : Finset (Option (Fin 3))) : Set (Option (Fin 3)))) ≃
        Option (Fin 3) :=
      ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hpunc : TauCeti.puncture C
        ((Finset.univ : Finset (Option (Fin 3))) : Set (Option (Fin 3))) =
        TauCeti.reindex C e := by
      ext y
      simp only [TauCeti.mem_puncture, TauCeti.mem_reindex]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, fun j ↦ hxy j⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, fun j ↦ (hxy ⟨j.1, Finset.mem_univ _⟩).symm.symm⟩
    rw [hpunc, TauCeti.isMDS_reindex_iff]
    refine ⟨hmds, ?_⟩
    have hpe := TauCeti.isPermutationEquivalent_reindex C e
    rw [hpe.isMonomialEquivalent.finrank_eq, hdim]

/-- Negative witness: the full space `⊤ : LinearCode (ZMod 5) (Fin 4)` does not have
`HasDisjointMdsRepairGroups` for `(r = 2, δ = 3)`. -/
theorem not_hasDisjointMdsRepairGroups_top_witness :
    ¬ HasDisjointMdsRepairGroups (⊤ : TauCeti.LinearCode (ZMod 5) (Fin 4)) 2 3 := by
  rintro ⟨ℓ, S, hcard, hdisj, hcov, hmds⟩
  have h4 := card_eq_mul_of_partition hcard hdisj hcov
  rw [Fintype.card_fin] at h4
  have hℓ1 : ℓ = 1 := by omega
  subst hℓ1
  have hS0 : S 0 = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hcard 0]
  have hpunc : TauCeti.puncture (⊤ : TauCeti.LinearCode (ZMod 5) (Fin 4))
      (S 0 : Set (Fin 4)) = ⊤ := TauCeti.puncture_top _
  have hdim := (hmds 0).2
  have hfc : Fintype.card ↥(S 0 : Set (Fin 4)) = (S 0).card := Fintype.card_coe (S 0)
  rw [hpunc, finrank_top, Module.finrank_fintype_fun_eq_card, hfc, hcard 0] at hdim
  omega

end SanityWitnesses

end Papers.arxiv_2202_03301
