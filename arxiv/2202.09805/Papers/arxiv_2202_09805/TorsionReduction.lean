module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v1),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.Basic
public import Papers.arxiv_2202_09805.Decomposition
public import Papers.arxiv_2202_09805.TrajectoriesAndTrees
public import Papers.arxiv_2202_09805.MahlerCoefficients
public import Papers.arxiv_2202_09805.SupportAndDispersion
public import Papers.arxiv_2202_09805.CyclicOperators
public import Papers.arxiv_2202_09805.TorsionResidues

/-!
# Torsion Mahler Reduction and Summability Criterion

Constructive Mahler certificate `g_τ^{(h)}`, Mahler remainder `\bar{f}_τ^{(h)}`, and the complete
summability criterion for `f_τ` at a torsion Mahler tree `τ ⊂ Kˣ_t` over an algebraically closed
field `K` of characteristic zero (`2 ≤ p`), proven under standard Lean axioms.

## Main declarations

* `torsionTreeCertStep`: partial sum `g_τ^{(n)}` in the recursive torsion Mahler reduction.
* `torsionTreeCert` and `torsionTreeRem`: constructive torsion Mahler certificate `g_τ^{(h)}`
  and remainder `\bar{f}_τ^{(h)} = f_τ + Δ(g_τ^{(h)})` (`rem:tree-remainder`).
* `treeProj_add_mahlerDelta_torsionTreeCertStep`: inductive reduction identity for `1 ≤ n ≤ h`
  (`eq:residues-induction2`).
* `torsionTreeRem_eq_sum_torsionResidue`: expansion of `\bar{f}_τ^{(h)}` in terms of
  `torsionResidue` (`eq:last-f-bar`).
* `isMahlerSummable_treeProj_iff_of_isTorsionTree`: `f_τ` is Mahler summable iff
  `dres(f, τ, k) = 0` for all `k : ℕ` (`prop:tree-residues`, torsion branch).

## Source correspondence

* Section 4.3 (`arXiv:2202.09805v1`, `sec:proof`): `eq:residues-induction2`, `eq:last-f-bar`,
  `rem:tree-remainder`, and `prop:tree-residues` (torsion case).
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

section TorsionReductionAndSummability

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Partial sum `g_τ^{(n)}` in the torsion Mahler reduction (`prop:tree-residues`,
torsion branch). -/
@[expose]
noncomputable def torsionTreeCertStep {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m : ℕ) : ℕ → RatFunc K
  | 0 => 0
  | n + 1 =>
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    let _ : NeZero (cycleLength τ) :=
      (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    torsionTreeCertStep sys hp f hγ m n +
      ∑ k ∈ Finset.Icc 1 m,
        ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
          ∑ l : ZMod (cycleLength τ),
            RatFunc.C (torsionHatCoeff sys hp f hγ m k n i l) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k

@[simp]
lemma torsionTreeCertStep_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m : ℕ) :
    torsionTreeCertStep sys hp f hγ m 0 = 0 :=
  rfl

lemma torsionTreeCertStep_succ {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m n : ℕ) :
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    let _ : NeZero (cycleLength τ) :=
      (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    torsionTreeCertStep sys hp f hγ m (n + 1) =
      torsionTreeCertStep sys hp f hγ m n +
        ∑ k ∈ Finset.Icc 1 m,
          ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C (torsionHatCoeff sys hp f hγ m k n i l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k :=
  rfl

/-- Every partial certificate `torsionTreeCertStep sys hp f hγ m n` lies in `K(x)_τ`. -/
lemma torsionTreeCertStep_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m n : ℕ) :
    torsionTreeCertStep sys hp f hγ m n ∈ treeSubspace (by omega) τ := by
  have hp1 : 1 ≤ p := by omega
  induction n with
  | zero => exact (treeSubspace hp1 τ).zero_mem
  | succ n ih =>
    rw [torsionTreeCertStep_succ]
    refine (treeSubspace hp1 τ).add_mem ih ?_
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.sum_mem _ fun l _ ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mem_treeSubspace_iff]
    refine ⟨isTreeRatFunc_C_mul_X_sub_C_inv_pow _ _ hk1, fun α hα ↦ ?_⟩
    obtain ⟨r, hr⟩ := (mem_poleSet_iff_exists_pfCoeff_ne_zero _ α).mp hα
    rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ hk1] at hr
    have hα_eq : α = torsionPole sys hp γ n i l := by
      by_contra hne
      exact hr (ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.1 hne)
    rw [hα_eq]
    exact mahlerTreeOf_torsionPole sys hp hγ n i l

/-- `torsionTreeCertStep` is independent of the choice of base cycle representative `γ ∈ 𝒞(τ)`. -/
lemma torsionTreeCertStep_cyclePow {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (j : ZMod (cycleLength τ)) (m n : ℕ) :
    torsionTreeCertStep sys hp f (cyclePow_mem_mahlerCycle hγ j) m n =
      torsionTreeCertStep sys hp f hγ m n := by
  have hne_pn : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  have hne_e : NeZero (cycleLength τ) :=
    (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [torsionTreeCertStep_succ, torsionTreeCertStep_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight j) (fun l : ZMod (cycleLength τ) ↦
      RatFunc.C (torsionHatCoeff sys hp f hγ m k n i l) *
        (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k))
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [torsionHatCoeff_cyclePow sys hp f hγ j, torsionPole_cyclePow sys hp hγ j]
    rfl

private lemma filter_primitive_level_zero (p : ℕ) :
    Finset.univ.filter (IsPrimitiveLevelIndex p 0) = {(0 : ZMod (p ^ 0))} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    isPrimitiveLevelIndex_zero, true_iff]
  apply ZMod.val_injective (p ^ 0)
  have hlt : i.val < p ^ 0 := ZMod.val_lt i
  have h0 : (0 : ZMod (p ^ 0)).val = 0 := ZMod.val_zero
  simp only [pow_zero] at hlt
  omega

/-- First step (`n = 1`) of the torsion Mahler reduction, eliminating the `n = 0` cycle layer
via `𝒟_γ^{(m)} ∘ ℒ_γ^{(m)} = id` (`eq:residues-induction2` at `n = 1` and `h = 0` reduction). -/
theorem treeProj_add_mahlerDelta_torsionTreeCertStep_one {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ)
    (hsupp : some τ ∈ mahlerSupp (by omega) f) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    let h := torsionHeight hp f τ
    let m := torsionMaxOrder hp f τ
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    let _ : NeZero (cycleLength τ) :=
      (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    treeProj (by omega) τ f +
        mahlerDelta p (by omega) (torsionTreeCertStep sys hp f hγ m 1) =
      (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc 2 h,
        ∑ i : ZMod (p ^ s) with IsPrimitiveLevelIndex p s i,
          ∑ l : ZMod (cycleLength τ),
            RatFunc.C (torsionCoeff sys hp f τ γ k s i l) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ s i l : K))⁻¹ ^ k) +
      (∑ k ∈ Finset.Icc 1 m,
        ∑ i : ZMod (p ^ 1) with IsPrimitiveLevelIndex p 1 i,
          ∑ l : ZMod (cycleLength τ),
            RatFunc.C (torsionHatCoeff sys hp f hγ m k 1 i l) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ 1 i l : K))⁻¹ ^ k) := by
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  dsimp only
  set h := torsionHeight hp f τ
  set m := torsionMaxOrder hp f τ
  let G₁ : RatFunc K :=
    ∑ k ∈ Finset.Icc 1 m, ∑ l : ZMod (cycleLength τ),
      RatFunc.C (torsionCyclicInvCoeff sys hp f τ hγ m k l) *
        (RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ k
  have hcert1 : torsionTreeCertStep sys hp f hγ m 1 = G₁ := by
    rw [torsionTreeCertStep_succ, torsionTreeCertStep_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [filter_primitive_level_zero, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [torsionHatCoeff_zero]
  have hproj_split :
      treeProj hp1 τ f =
        (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc 2 h,
          ∑ i : ZMod (p ^ s) with IsPrimitiveLevelIndex p s i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C (torsionCoeff sys hp f τ γ k s i l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ s i l : K))⁻¹ ^ k) +
        (∑ k ∈ Finset.Icc 1 m,
          ∑ i : ZMod (p ^ 1) with IsPrimitiveLevelIndex p 1 i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C (torsionCoeff sys hp f τ γ k 1 i l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ 1 i l : K))⁻¹ ^ k) +
        (∑ k ∈ Finset.Icc 1 m, ∑ l : ZMod (cycleLength τ),
          RatFunc.C (torsionCoeff sys hp f τ γ k 0 0 l) *
            (RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ k) := by
    rw [treeProj_eq_sum_torsionPole sys hp f htor hsupp hγ, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrange0 : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange0, Finset.sum_insert (by simp), filter_primitive_level_zero, Finset.sum_singleton,
      add_comm]
    congr 1
    rcases Nat.eq_zero_or_pos h with hh0 | hh1
    · have hicc1 : Finset.Icc 1 h = ∅ := Finset.Icc_eq_empty (by omega)
      have hicc2 : Finset.Icc 2 h = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hicc1, hicc2, Finset.sum_empty, zero_add]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      rw [torsionCoeff_eq_zero_of_torsionHeight_lt sys hp f htor hsupp hγ k (by omega)
        (Finset.mem_filter.mp hi).2 l, map_zero, zero_mul]
    · have hicc1 : Finset.Icc 1 h = insert 1 (Finset.Icc 2 h) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hicc1, Finset.sum_insert (by simp), add_comm]
  have hdelta1 :
      mahlerDelta p hp1 G₁ =
        (∑ k ∈ Finset.Icc 1 m,
          ∑ i : ZMod (p ^ 1) with IsPrimitiveLevelIndex p 1 i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C
                (∑ s ∈ Finset.Icc k m,
                  mahlerCoeff p s k (torsionPole sys hp γ 1 i l) *
                    torsionCyclicInvCoeff sys hp f τ hγ m s l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ 1 i l : K))⁻¹ ^ k) -
        (∑ k ∈ Finset.Icc 1 m, ∑ l : ZMod (cycleLength τ),
          RatFunc.C (torsionCoeff sys hp f τ γ k 0 0 l) *
            (RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ k) := by
    rw [mahlerDelta_apply]
    dsimp only [G₁]
    rw [mahlerOp_sum_torsion_zero_layer sys hp hγ m
      (fun k l ↦ torsionCyclicInvCoeff sys hp f τ hγ m k l),
      add_sub_right_comm, add_comm]
    simp only [sub_eq_add_neg]
    congr 1
    simp_rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib (s := Finset.Icc 1 m)]
    refine Finset.sum_congr (M := RatFunc K) rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    rw [← Finset.sum_add_distrib (s := Finset.univ)]
    refine Finset.sum_congr (M := RatFunc K) rfl fun l _ ↦ ?_
    rw [← sub_eq_add_neg, ← sub_mul, ← map_sub, ← neg_sub,
      torsionCyclicInvCoeff_sub_sum_eq sys hp f hγ hk1 hkm l, map_neg, neg_mul]
  rw [hcert1, hproj_split, hdelta1]
  have hcancel :
      ∀ (A B C D : RatFunc K), (A + B + C) + (D - C) = A + (B + D) := fun A B C D ↦ by abel
  rw [hcancel]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← add_mul, ← map_add]
  simp only [torsionHatCoeff_succ, torsionHatCoeff_zero]

/-- Inductive torsion Mahler reduction identity `f_τ + Δ(g_τ^{(n)}) = \bar{f}_τ^{(n)}` for
`1 ≤ n ≤ h` (`eq:residues-induction2`). -/
theorem treeProj_add_mahlerDelta_torsionTreeCertStep {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ)
    (hsupp : some τ ∈ mahlerSupp (by omega) f) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {n : ℕ} (hn1 : 1 ≤ n) (hnh : n ≤ torsionHeight hp f τ) :
    let h := torsionHeight hp f τ
    let m := torsionMaxOrder hp f τ
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    let _ : NeZero (cycleLength τ) :=
      (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    treeProj (by omega) τ f +
        mahlerDelta p (by omega) (torsionTreeCertStep sys hp f hγ m n) =
      (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
        ∑ i : ZMod (p ^ s) with IsPrimitiveLevelIndex p s i,
          ∑ l : ZMod (cycleLength τ),
            RatFunc.C (torsionCoeff sys hp f τ γ k s i l) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ s i l : K))⁻¹ ^ k) +
      (∑ k ∈ Finset.Icc 1 m,
        ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
          ∑ l : ZMod (cycleLength τ),
            RatFunc.C (torsionHatCoeff sys hp f hγ m k n i l) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k) := by
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  dsimp only
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact treeProj_add_mahlerDelta_torsionTreeCertStep_one sys hp f htor hsupp hγ
    · set h := torsionHeight hp f τ
      set m := torsionMaxOrder hp f τ
      let L : RatFunc K :=
        ∑ k ∈ Finset.Icc 1 m,
          ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C (torsionHatCoeff sys hp f hγ m k n i l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k
      have hcert_succ :
          torsionTreeCertStep sys hp f hγ m (n + 1) =
            torsionTreeCertStep sys hp f hγ m n + L := rfl
      rw [hcert_succ, map_add, ← add_assoc, ih hn_pos (Nat.le_of_succ_le hnh), mahlerDelta_apply]
      have hcancel :
          ((∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
            ∑ i : ZMod (p ^ s) with IsPrimitiveLevelIndex p s i,
              ∑ l : ZMod (cycleLength τ),
                RatFunc.C (torsionCoeff sys hp f τ γ k s i l) *
                  (RatFunc.X - RatFunc.C (torsionPole sys hp γ s i l : K))⁻¹ ^ k) + L) +
            (mahlerOp p hp1 L - L) =
          (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
            ∑ i : ZMod (p ^ s) with IsPrimitiveLevelIndex p s i,
              ∑ l : ZMod (cycleLength τ),
                RatFunc.C (torsionCoeff sys hp f τ γ k s i l) *
                  (RatFunc.X - RatFunc.C (torsionPole sys hp γ s i l : K))⁻¹ ^ k) +
            mahlerOp p hp1 L := by
        abel
      rw [hcancel]
      have hsplit_s :
          (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
            ∑ i : ZMod (p ^ s) with IsPrimitiveLevelIndex p s i,
              ∑ l : ZMod (cycleLength τ),
                RatFunc.C (torsionCoeff sys hp f τ γ k s i l) *
                  (RatFunc.X - RatFunc.C (torsionPole sys hp γ s i l : K))⁻¹ ^ k) =
          (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 2) h,
            ∑ i : ZMod (p ^ s) with IsPrimitiveLevelIndex p s i,
              ∑ l : ZMod (cycleLength τ),
                RatFunc.C (torsionCoeff sys hp f τ γ k s i l) *
                  (RatFunc.X - RatFunc.C (torsionPole sys hp γ s i l : K))⁻¹ ^ k) +
          (∑ k ∈ Finset.Icc 1 m,
            ∑ i : ZMod (p ^ (n + 1)) with IsPrimitiveLevelIndex p (n + 1) i,
              ∑ l : ZMod (cycleLength τ),
                RatFunc.C (torsionCoeff sys hp f τ γ k (n + 1) i l) *
                  (RatFunc.X - RatFunc.C (torsionPole sys hp γ (n + 1) i l : K))⁻¹ ^ k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hIcc : Finset.Icc (n + 1) h = insert (n + 1) (Finset.Icc (n + 2) h) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
      rw [hsplit_s, add_assoc]
      congr 1
      have hmop_L :
          mahlerOp p hp1 L =
            ∑ l : ZMod (cycleLength τ),
              ∑ k ∈ Finset.Icc 1 m,
                ∑ i' : ZMod (p ^ (n + 1)) with IsPrimitiveLevelIndex p (n + 1) i',
                  RatFunc.C
                    (∑ s ∈ Finset.Icc k m,
                      mahlerCoeff p s k (torsionPole sys hp γ (n + 1) i' l) *
                        torsionHatCoeff sys hp f hγ m s n
                          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i') l) *
                    (RatFunc.X - RatFunc.C (torsionPole sys hp γ (n + 1) i' l : K))⁻¹ ^ k := by
        dsimp only [L]
        simp_rw [Finset.sum_comm
          (s := Finset.univ.filter (IsPrimitiveLevelIndex p n)) (t := Finset.univ)]
        rw [Finset.sum_comm (s := Finset.Icc 1 m) (t := Finset.univ)]
        rw [map_sum (mahlerOp p hp1) _ Finset.univ]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact mahlerOp_sum_torsion_succ_layer sys hp hγ m hn_pos l
          (fun k i ↦ torsionHatCoeff sys hp f hγ m k n i l)
      rw [hmop_L, Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 m),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ)
          (t := Finset.univ.filter (IsPrimitiveLevelIndex p (n + 1))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← add_mul, ← map_add, torsionHatCoeff_succ]

/-- The torsion Mahler certificate `g_τ^{(h)} ∈ K(x)_τ` (`rem:tree-remainder`). -/
noncomputable def torsionTreeCert {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : RatFunc K := by
  classical
  exact if hcond : IsTorsionTree τ ∧ some τ ∈ mahlerSupp (Nat.le_of_succ_le hp) f then
    let hγ := (nonempty_mahlerCycle_of_isTorsionTree hp hcond.1).some_mem
    torsionTreeCertStep sys hp f hγ (torsionMaxOrder hp f τ) (torsionHeight hp f τ)
  else 0

lemma torsionTreeCert_of_cond {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (htor : IsTorsionTree τ) (hsupp : some τ ∈ mahlerSupp (by omega) f) :
    torsionTreeCert sys hp f τ =
      let hγ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some_mem
      torsionTreeCertStep sys hp f hγ (torsionMaxOrder hp f τ) (torsionHeight hp f τ) := by
  classical
  dsimp only [torsionTreeCert]
  exact dite_eq_left ⟨htor, hsupp⟩

lemma torsionTreeCert_of_not_cond {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega))
    (h : ¬ (IsTorsionTree τ ∧ some τ ∈ mahlerSupp (by omega) f)) :
    torsionTreeCert sys hp f τ = 0 := by
  classical
  dsimp only [torsionTreeCert]
  exact dite_eq_right h

/-- The torsion Mahler remainder `\bar{f}_τ^{(h)} = f_τ + Δ(g_τ^{(h)})`
(`rem:tree-remainder`, `eq:last-f-bar`). -/
@[expose]
noncomputable def torsionTreeRem {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : RatFunc K :=
  treeProj (by omega) τ f + mahlerDelta p (by omega) (torsionTreeCert sys hp f τ)

lemma torsionTreeRem_def {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    torsionTreeRem sys hp f τ =
      treeProj (by omega) τ f + mahlerDelta p (by omega) (torsionTreeCert sys hp f τ) :=
  rfl

lemma torsionTreeRem_smul_of_ne_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {c : K} (hc : c ≠ 0) (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    torsionTreeRem sys hp (c • f) τ = c • torsionTreeRem sys hp f τ := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hpole_eq : poleSet (c • f) = poleSet f := by
    ext α
    simp only [mem_poleSet_iff_exists_pfCoeff_ne_zero, pfCoeff_smul, mul_ne_zero_iff,
      hc, ne_eq, not_false_eq_true, true_and]
  have hsing_eq : singSupp hp1 (c • f) τ = singSupp hp1 f τ := by
    ext α; rw [mem_singSupp_iff, mem_singSupp_iff, hpole_eq]
  have hsupp_eq : mahlerSupp hp1 (c • f) = mahlerSupp hp1 f := by
    ext pt; cases pt with
    | none => simp only [mem_mahlerSupp_none_iff, map_smul, ne_eq, smul_eq_zero, hc, false_or]
    | some τ' =>
      rw [mem_mahlerSupp_some_iff, mem_mahlerSupp_some_iff]
      exact exists_congr fun α ↦ by rw [mem_singSupp_iff, mem_singSupp_iff, hpole_eq]
  have hh_eq : torsionHeight hp (c • f) τ = torsionHeight hp f τ := by
    by_cases hcond : IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f
    · have hcond' : IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f) :=
        ⟨hcond.1, hsupp_eq ▸ hcond.2⟩
      obtain ⟨hmem1, hmin1⟩ := torsionHeight_spec hp (c • f) hcond'.1 hcond'.2
      obtain ⟨hmem2, hmin2⟩ := torsionHeight_spec hp f hcond.1 hcond.2
      exact le_antisymm
        (not_lt.mp fun hlt ↦ hmin1 _ hlt fun α hα ↦ hmem2 α (hsing_eq ▸ hα))
        (not_lt.mp fun hlt ↦ hmin2 _ hlt fun α hα ↦ hmem1 α (hsing_eq.symm ▸ hα))
    · have hcond' : ¬ (IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f)) :=
        fun h ↦ hcond ⟨h.1, hsupp_eq ▸ h.2⟩
      rw [torsionHeight_of_not_cond hp _ τ hcond', torsionHeight_of_not_cond hp _ τ hcond]
  have hord_eq : ∀ α : Kˣ, poleOrder (c • f) α = poleOrder f α := by
    intro α
    by_cases hα : α ∈ poleSet f
    · have hαc : α ∈ poleSet (c • f) := hpole_eq ▸ hα
      refine Nat.le_antisymm ?_ ?_
      · by_contra hlt
        have h0 :=
          pfCoeff_eq_zero_of_poleOrder_lt (f := f) (α := α) (k := poleOrder (c • f) α) (by omega)
        have hne := pfCoeff_poleOrder_ne_zero_of_mem_poleSet hαc
        rw [pfCoeff_smul, h0, mul_zero] at hne
        exact hne rfl
      · by_contra hlt
        have h0 :=
          pfCoeff_eq_zero_of_poleOrder_lt (f := c • f) (α := α) (k := poleOrder f α) (by omega)
        have hne := pfCoeff_poleOrder_ne_zero_of_mem_poleSet hα
        rw [pfCoeff_smul, mul_eq_zero] at h0
        exact hne (h0.resolve_left hc)
    · have hαc : α ∉ poleSet (c • f) := fun h ↦ hα (hpole_eq ▸ h)
      rw [(poleOrder_eq_zero_iff (c • f) α).mpr hαc, (poleOrder_eq_zero_iff f α).mpr hα]
  have hm_eq : torsionMaxOrder hp (c • f) τ = torsionMaxOrder hp f τ := by
    rw [torsionMaxOrder_def, torsionMaxOrder_def, hsing_eq]
    exact Finset.sup_congr rfl fun α _ ↦ hord_eq α
  have hinv : ∀ {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m k : ℕ) (l : ZMod (cycleLength τ)),
      torsionCyclicInvCoeff sys hp (c • f) τ hγ m k l =
        c * torsionCyclicInvCoeff sys hp f τ hγ m k l := by
    intro γ hγ m k l
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · rw [torsionCyclicInvCoeff_def, torsionCyclicInvCoeff_def,
        dite_eq_left hk, dite_eq_left hk]
      have hd_smul :
          (fun p₀ : Fin m × ZMod (cycleLength τ) ↦
            torsionCoeff sys hp (c • f) τ γ (p₀.1.1 + 1) 0 0 p₀.2) =
          c • (fun p₀ : Fin m × ZMod (cycleLength τ) ↦
            torsionCoeff sys hp f τ γ (p₀.1.1 + 1) 0 0 p₀.2) := by
        ext p₀; simp only [Pi.smul_apply, smul_eq_mul, torsionCoeff_def, pfCoeff_smul]
      rw [hd_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    · rw [torsionCyclicInvCoeff_def, torsionCyclicInvCoeff_def,
        dite_eq_right hk, dite_eq_right hk, mul_zero]
  have hhat : ∀ {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
      (m k n : ℕ) (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)),
      torsionHatCoeff sys hp (c • f) hγ m k n i l =
        c * torsionHatCoeff sys hp f hγ m k n i l := by
    intro γ hγ m k n i l
    induction n generalizing k with
    | zero => rw [torsionHatCoeff_zero, torsionHatCoeff_zero, hinv]
    | succ n ih =>
      rw [torsionHatCoeff_succ, torsionHatCoeff_succ, torsionCoeff_def, torsionCoeff_def,
        pfCoeff_smul, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [ih s]; ring
  have hcert : torsionTreeCert sys hp (c • f) τ = c • torsionTreeCert sys hp f τ := by
    dsimp only [torsionTreeCert]
    by_cases hcond : IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f
    · have hcond' : IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f) :=
        ⟨hcond.1, hsupp_eq ▸ hcond.2⟩
      rw [dite_eq_left hcond', dite_eq_left hcond, hh_eq, hm_eq]
      set hγ := (nonempty_mahlerCycle_of_isTorsionTree hp hcond.1).some_mem
      induction (torsionHeight hp f τ) with
      | zero => simp
      | succ n ih =>
        rw [torsionTreeCertStep_succ, torsionTreeCertStep_succ, ih, smul_add, Finset.smul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hhat, map_mul, ← RatFunc.smul_eq_C_mul, smul_mul_assoc]
    · have hcond' : ¬ (IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f)) := by
        rintro ⟨h1, h2⟩; exact hcond ⟨h1, hsupp_eq ▸ h2⟩
      rw [dite_eq_right hcond', dite_eq_right hcond, smul_zero]
  rw [torsionTreeRem, torsionTreeRem, map_smul, hcert, map_smul, smul_add]

lemma torsionTreeCert_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    torsionTreeCert sys hp f τ ∈ treeSubspace (by omega) τ := by
  classical
  have hp1 : 1 ≤ p := by omega
  dsimp only [torsionTreeCert]
  split_ifs with hcond
  · exact torsionTreeCertStep_mem_treeSubspace sys hp f _ _ _
  · exact (treeSubspace hp1 τ).zero_mem

lemma torsionTreeRem_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    torsionTreeRem sys hp f τ ∈ treeSubspace (by omega) τ := by
  have hp1 : 1 ≤ p := by omega
  rw [torsionTreeRem, mahlerDelta_apply, sub_eq_add_neg]
  refine (treeSubspace hp1 τ).add_mem (treeProj_mem_treeSubspace hp1 τ f) ?_
  refine (treeSubspace hp1 τ).add_mem ?_
    ((treeSubspace hp1 τ).neg_mem (torsionTreeCert_mem_treeSubspace sys hp f τ))
  exact mahlerOp_mem_treeSubspace hp1 (torsionTreeCert_mem_treeSubspace sys hp f τ)

/-- Explicit partial fraction expansion of `\bar{f}_τ^{(h)}` in terms of the torsion Mahler
discrete residues `dres(f, τ, k)` (`eq:last-f-bar`, covering both `h = 0` and `1 ≤ h`). -/
theorem torsionTreeRem_eq_sum_torsionResidue {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ) :
    torsionTreeRem sys hp f τ =
      ∑ k ∈ Finset.Icc 1 (torsionMaxOrder hp f τ),
        ∑ α ∈ (torsionResidue sys hp f τ k).support,
          RatFunc.C (torsionResidue sys hp f τ k α) *
            (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
  classical
  have hp1 : 1 ≤ p := by omega
  by_cases hf : some τ ∈ mahlerSupp hp1 f
  · set h := torsionHeight hp f τ
    set m := torsionMaxOrder hp f τ
    have hγ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some_mem
    set γ₀ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    let _ : NeZero (cycleLength τ) :=
      (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    have hrem_eq :
        torsionTreeRem sys hp f τ =
          ∑ k ∈ Finset.Icc 1 m,
            ∑ i : ZMod (p ^ h) with IsPrimitiveLevelIndex p h i,
              ∑ l : ZMod (cycleLength τ),
                RatFunc.C
                  (if h = 0 then torsionCoeff sys hp f τ γ₀ k 0 0 l
                   else torsionHatCoeff sys hp f hγ m k h i l) *
                  (RatFunc.X - RatFunc.C (torsionPole sys hp γ₀ h i l : K))⁻¹ ^ k := by
      dsimp only [torsionTreeRem, torsionTreeCert]
      rw [dite_eq_left ⟨htor, hf⟩]
      rcases Nat.eq_zero_or_pos h with hh0 | hh1
      · have hh0' : torsionHeight hp f τ = 0 := hh0
        rw [hh0', torsionTreeCertStep_zero, map_zero, add_zero,
          treeProj_eq_sum_torsionPole sys hp f htor hf hγ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hh0', zero_add, Finset.range_one, Finset.sum_singleton, filter_primitive_level_zero,
          Finset.sum_singleton]
        symm
        rw [Finset.sum_eq_single (0 : ZMod (p ^ h))]
        · simp only [hh0, ite_true]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hpole0 : torsionPole sys hp γ₀ h 0 l = torsionPole sys hp γ₀ 0 0 l := by
            rw [torsionPole_def, torsionPole_zero_level, ZMod.val_zero, pow_zero, one_mul,
              hh0, Nat.cast_zero, sub_zero]
          rw [hpole0]
        · intro i _ hi_ne
          exfalso
          apply hi_ne
          apply ZMod.val_injective (p ^ h)
          have hlt : i.val < p ^ h := ZMod.val_lt i
          have hp0 : p ^ h = 1 := by rw [hh0, pow_zero]
          rw [ZMod.val_zero]
          omega
        · intro hnot
          exfalso
          apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hh0, ZMod.val_zero⟩⟩
      · rw [treeProj_add_mahlerDelta_torsionTreeCertStep sys hp f htor hf hγ hh1 le_rfl]
        have hempty : Finset.Icc (h + 1) (torsionHeight hp f τ) = ∅ :=
          Finset.Icc_eq_empty (by omega)
        simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun l _ ↦ ?_
        rw [ite_eq_right (by omega)]
    rw [hrem_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    have hsupp_sub :
        (torsionResidue sys hp f τ k).support ⊆ torsionLevelFinset sys hp hγ h :=
      torsionResidue_support_subset sys hp f hγ k
    let P : Finset (ZMod (p ^ h) × ZMod (cycleLength τ)) :=
      (Finset.univ.filter (IsPrimitiveLevelIndex p h)) ×ˢ
        (Finset.univ : Finset (ZMod (cycleLength τ)))
    let φ : ZMod (p ^ h) × ZMod (cycleLength τ) → Kˣ :=
      fun p₀ ↦ torsionPole sys hp γ₀ h p₀.1 p₀.2
    have hφ_inj : Set.InjOn φ (P : Set _) := by
      rintro ⟨i₁, l₁⟩ hp₁' ⟨i₂, l₂⟩ hp₂' heq
      dsimp only [P, φ] at hp₁' hp₂' heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp₁' hp₂'
      have hsig :
          (⟨h, (i₁, l₁)⟩ : (n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ))) = ⟨h, (i₂, l₂)⟩ := by
        have hcyc : cyclePow (τ := τ) γ₀ l₁ = cyclePow (τ := τ) γ₀ l₂ := by
          rw [← torsionPole_pow_prime_pow sys hp hγ h i₁ l₁,
            ← torsionPole_pow_prime_pow sys hp hγ h i₂ l₂, heq]
        have hl : l₁ = l₂ := (cyclePow_bijective hγ).1 (Subtype.ext hcyc)
        subst hl
        have hroot_u :
            (sys.rootUnit (by omega) h) ^ i₁.val = (sys.rootUnit (by omega) h) ^ i₂.val := by
          rw [torsionPole_def, torsionPole_def] at heq
          exact mul_right_cancel heq
        have hroot_val : (sys.root h) ^ i₁.val = (sys.root h) ^ i₂.val := by
          have hv := congrArg Units.val hroot_u
          simpa [Units.val_pow_eq_pow_val] using hv
        have hinj := (sys.isPrimitiveRoot h).injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₁)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₂))) hroot_val
        have hi : i₁ = i₂ := ZMod.val_injective (p ^ h) hinj
        subst hi
        rfl
      cases hsig
      rfl
    have himg_sum :
        (∑ i : ZMod (p ^ h) with IsPrimitiveLevelIndex p h i,
          ∑ l : ZMod (cycleLength τ),
            RatFunc.C
              (if h = 0 then torsionCoeff sys hp f τ γ₀ k 0 0 l
               else torsionHatCoeff sys hp f hγ m k h i l) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ₀ h i l : K))⁻¹ ^ k) =
        ∑ α ∈ torsionLevelFinset sys hp hγ h,
          RatFunc.C (torsionResidue sys hp f τ k α) *
            (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
      rw [← Finset.sum_product']
      have hfin_eq : torsionLevelFinset sys hp hγ h = P.image φ := rfl
      rw [hfin_eq, Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun ⟨i, l⟩ hil ↦ ?_
      have hi : IsPrimitiveLevelIndex p h i :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hil).1).2
      rw [torsionResidue_apply_torsionPole sys hp f hγ hf hk1 hkm hi l]
    rw [himg_sum]
    symm
    refine Finset.sum_subset hsupp_sub fun α _ hnot_supp ↦ ?_
    have hzero : torsionResidue sys hp f τ k α = 0 :=
      Finsupp.notMem_support_iff.mp hnot_supp
    simp [hzero]
  · have hsing_empty : singSupp hp1 f τ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      exact hf ((mem_mahlerSupp_some_iff hp1 f τ).mpr ⟨α, hα⟩)
    have hproj0 : treeProj hp1 τ f = 0 := by
      rw [treeProj_apply, hsing_empty, Finset.sum_empty]
    have hcert0 : torsionTreeCert sys hp f τ = 0 := by
      dsimp only [torsionTreeCert]
      exact dite_eq_right_iff.mpr fun hcond ↦ absurd hcond.2 hf
    have hrem0 : torsionTreeRem sys hp f τ = 0 := by
      rw [torsionTreeRem, hproj0, hcert0, map_zero, add_zero]
    rw [hrem0]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [torsionResidue_eq_zero_of_notMem_mahlerSupp sys hp f hf k, Finsupp.support_zero,
      Finset.sum_empty]

/-- `\bar{f}_τ^{(h)} = 0` if and only if `dres(f, τ, k) = 0` for all `k : ℕ`
(`prop:tree-residues`, torsion branch). -/
theorem torsionTreeRem_eq_zero_iff {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ) :
    torsionTreeRem sys hp f τ = 0 ↔ ∀ k : ℕ, torsionResidue sys hp f τ k = 0 := by
  classical
  constructor
  · intro hrem0 k
    rcases eq_or_ne k 0 with rfl | hk0
    · exact torsionResidue_zero_order sys hp f τ
    · by_cases hkm : k ≤ torsionMaxOrder hp f τ
      · ext α
        rw [Finsupp.zero_apply]
        have hpf0 : pfCoeff (torsionTreeRem sys hp f τ) α k = 0 := by
          rw [hrem0, pfCoeff_zero]
        rw [torsionTreeRem_eq_sum_torsionResidue sys hp f htor, pfCoeff_sum] at hpf0
        simp_rw [pfCoeff_sum] at hpf0
        rw [Finset.sum_eq_single k] at hpf0
        · by_cases hα : α ∈ (torsionResidue sys hp f τ k).support
          · rw [Finset.sum_eq_single α] at hpf0
            · rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (by omega)] at hpf0
              simpa using hpf0
            · intro β _ hne
              rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (by omega)]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne.symm
            · intro hnot
              exact absurd hα hnot
          · exact Finsupp.notMem_support_iff.mp hα
        · intro r hr hne
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne.symm
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨by omega, hkm⟩) hnot
      · exact torsionResidue_eq_zero_of_torsionMaxOrder_lt sys hp f τ (by omega)
  · intro hall
    rw [torsionTreeRem_eq_sum_torsionResidue sys hp f htor]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hall k, Finsupp.support_zero, Finset.sum_empty]

omit [IsAlgClosed K] in
private lemma mahlerCoeff_root_one_mul {p : ℕ} (hp : 2 ≤ p)
    (sys : CompatibleRootsOfUnity K p) (s k : ℕ) (δ : Kˣ) :
    mahlerCoeff p s k (sys.rootUnit (by omega) 1 * δ) =
      (sys.root 1) ^ k * mahlerCoeff p s k δ := by
  have hp1 : 1 ≤ p := by omega
  rw [mahlerCoeff_eq_universal_mul, mahlerCoeff_eq_universal_mul,
    Units.val_mul, sys.coe_rootUnit, mul_zpow]
  have hzeta_p : (sys.root 1) ^ (p : ℤ) = 1 := by
    rw [zpow_natCast]
    simpa using sys.root_pow_prime_pow_self 1
  have hpow :
      (sys.root 1) ^ ((k : ℤ) - (p * s : ℤ)) = (sys.root 1) ^ k := by
    rw [zpow_sub₀ (sys.root_ne_zero hp1 1), zpow_natCast, zpow_mul, hzeta_p, one_zpow, div_one]
  rw [hpow]
  ring

/-- Height-zero torsion obstruction: when `τ ⊂ Kˣ_t`, `h(f, τ) = 0`, and `f_τ ≠ 0`, `f_τ` is not
Mahler summable (`prop:tree-residues`, subcase (2)). -/
private theorem not_isMahlerSummable_treeProj_of_torsionHeight_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p _} (htor : IsTorsionTree τ)
    (hsupp : some τ ∈ mahlerSupp _ f) (hh0 : torsionHeight hp f τ = 0) :
    ¬ IsMahlerSummable p (by omega) (treeProj (by omega) τ f) := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hγ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some_mem
  set γ₀ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some
  set m := torsionMaxOrder hp f τ
  have hm1 : 1 ≤ m := one_le_torsionMaxOrder hp f hsupp
  let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  let _ : NeZero (cycleLength τ) :=
    (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  let g₁ : RatFunc K := torsionTreeCertStep sys hp f hγ m 1
  let f_check : RatFunc K := treeProj hp1 τ f + mahlerDelta p hp1 g₁
  have hcheck_mem : f_check ∈ treeSubspace hp1 τ := by
    dsimp only [f_check]
    rw [mahlerDelta_apply, sub_eq_add_neg]
    refine (treeSubspace hp1 τ).add_mem (treeProj_mem_treeSubspace hp1 τ f) ?_
    refine (treeSubspace hp1 τ).add_mem ?_
      ((treeSubspace hp1 τ).neg_mem (torsionTreeCertStep_mem_treeSubspace sys hp f hγ m 1))
    exact mahlerOp_mem_treeSubspace hp1 (torsionTreeCertStep_mem_treeSubspace sys hp f hγ m 1)
  have hcheck_eq :
      f_check =
        ∑ k ∈ Finset.Icc 1 m,
          ∑ i : ZMod (p ^ 1) with IsPrimitiveLevelIndex p 1 i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C (torsionHatCoeff sys hp f hγ m k 1 i l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ₀ 1 i l : K))⁻¹ ^ k := by
    dsimp only [f_check, g₁]
    rw [treeProj_add_mahlerDelta_torsionTreeCertStep_one sys hp f htor hsupp hγ]
    have hicc2 : Finset.Icc 2 (torsionHeight hp f τ) = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hicc2, Finset.sum_empty, Finset.sum_const_zero, zero_add, m]
  have hcheck_ne : f_check ≠ 0 := by
    intro hzero
    let P : Finset (ZMod (p ^ 1) × ZMod (cycleLength τ)) :=
      (Finset.univ.filter (IsPrimitiveLevelIndex p 1)) ×ˢ
        (Finset.univ : Finset (ZMod (cycleLength τ)))
    let φ : ZMod (p ^ 1) × ZMod (cycleLength τ) → Kˣ :=
      fun p₀ ↦ torsionPole sys hp γ₀ 1 p₀.1 p₀.2
    have hφ_inj : Set.InjOn φ (P : Set _) := by
      rintro ⟨i₁, l₁⟩ hp₁' ⟨i₂, l₂⟩ hp₂' heq
      dsimp only [P, φ] at hp₁' hp₂' heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp₁' hp₂'
      have hcyc : cyclePow (τ := τ) γ₀ l₁ = cyclePow (τ := τ) γ₀ l₂ := by
        rw [← torsionPole_pow_prime_pow sys hp hγ 1 i₁ l₁,
          ← torsionPole_pow_prime_pow sys hp hγ 1 i₂ l₂, heq]
      have hl : l₁ = l₂ := (cyclePow_bijective hγ).1 (Subtype.ext hcyc)
      subst hl
      have hroot_u :
          (sys.rootUnit hp1 1) ^ i₁.val = (sys.rootUnit hp1 1) ^ i₂.val := by
        rw [torsionPole_def, torsionPole_def] at heq
        exact mul_right_cancel heq
      have hroot_val : (sys.root 1) ^ i₁.val = (sys.root 1) ^ i₂.val := by
        have hv := congrArg Units.val hroot_u
        simpa [Units.val_pow_eq_pow_val] using hv
      have hinj := (sys.isPrimitiveRoot 1).injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₁)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₂))) hroot_val
      have hi : i₁ = i₂ := ZMod.val_injective (p ^ 1) hinj
      subst hi
      rfl
    have htree_check :
        treePart f_check =
          ∑ α ∈ P.image φ, ∑ k ∈ Finset.Icc 1 m,
            RatFunc.C (if h : ∃ p₀ ∈ P, φ p₀ = α then
              torsionHatCoeff sys hp f hγ m k 1 (Classical.choose h).1 (Classical.choose h).2
              else 0) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
      rw [treePart_of_isTreeRatFunc ((mem_treeSubspace_iff hp1 τ _).mp hcheck_mem).1, hcheck_eq]
      symm
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_product', Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun p₀ hp₀ ↦ ?_
      have hex : ∃ p' ∈ P, φ p' = φ p₀ := ⟨p₀, hp₀, rfl⟩
      rw [dite_eq_left hex]
      have heq_p := hφ_inj (Classical.choose_spec hex).1 hp₀ (Classical.choose_spec hex).2
      rw [heq_p]
    let i₁ : ZMod (p ^ 1) := ((1 : ℕ) : ZMod (p ^ 1))
    have hi₁_val : i₁.val = 1 := by
      dsimp only [i₁]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [pow_one]; omega)]
    have hi₁_prim : IsPrimitiveLevelIndex p 1 i₁ := by
      rw [isPrimitiveLevelIndex_succ, hi₁_val]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hsum_vanish : ∀ (k : ℕ) (l : ZMod (cycleLength τ)),
        1 ≤ k → k ≤ m →
        (∑ s ∈ Finset.Icc k m,
          mahlerCoeff p s k (torsionPole sys hp γ₀ 0 0 l) *
            torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1)) = 0 := by
      intro k l hk1 hkm
      have hp₀_mem : (i₁, l + 1) ∈ P := by
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hi₁_prim⟩, Finset.mem_univ _⟩
      have huniq := pfCoeff_unique htree_check (φ (i₁, l + 1)) k
      rw [hzero, pfCoeff_zero,
        ite_eq_left ⟨Finset.mem_image_of_mem φ hp₀_mem, Finset.mem_Icc.mpr ⟨hk1, hkm⟩⟩] at huniq
      have hex : ∃ p' ∈ P, φ p' = φ (i₁, l + 1) := ⟨(i₁, l + 1), hp₀_mem, rfl⟩
      rw [dite_eq_left hex] at huniq
      have heq_p := hφ_inj (Classical.choose_spec hex).1 hp₀_mem (Classical.choose_spec hex).2
      rw [heq_p] at huniq
      have hhat := huniq.symm
      rw [torsionHatCoeff_succ,
        torsionCoeff_eq_zero_of_torsionHeight_lt sys hp f htor hsupp hγ k (by omega) hi₁_prim
          (l + 1),
        zero_add] at hhat
      simp only [torsionHatCoeff_zero] at hhat
      have hpole_rel :
          torsionPole sys hp γ₀ 1 i₁ (l + 1) =
            sys.rootUnit hp1 1 * torsionPole sys hp γ₀ 0 0 l := by
        rw [torsionPole_def, torsionPole_zero_level, hi₁_val, pow_one]
        congr 2
        push_cast
        ring
      have hzeta_k_ne : (sys.root 1) ^ k ≠ 0 := pow_ne_zero k (sys.root_ne_zero hp1 1)
      have hfactor :
          (sys.root 1) ^ k *
            (∑ s ∈ Finset.Icc k m,
              mahlerCoeff p s k (torsionPole sys hp γ₀ 0 0 l) *
                torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1)) = 0 := by
        rw [Finset.mul_sum]
        calc (∑ s ∈ Finset.Icc k m,
              (sys.root 1) ^ k *
                (mahlerCoeff p s k (torsionPole sys hp γ₀ 0 0 l) *
                  torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1)))
            = ∑ s ∈ Finset.Icc k m,
                mahlerCoeff p s k (torsionPole sys hp γ₀ 1 i₁ (l + 1)) *
                  torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [hpole_rel, mahlerCoeff_root_one_mul hp sys s k]
              ring
          _ = 0 := hhat
      exact (mul_eq_zero.mp hfactor).resolve_left hzeta_k_ne
    let c : Fin m × ZMod (cycleLength τ) → K :=
      fun p₀ ↦ torsionCyclicInvCoeff sys hp f τ hγ m (p₀.1.1 + 1) p₀.2
    have hfix : cyclicDiffOp p hp γ₀ m c = c := by
      ext ⟨k, l⟩
      rw [cyclicDiffOp_apply]
      have hsum_c :
          (∑ s ∈ Finset.filter (fun s : Fin m ↦ k.1 ≤ s.1) Finset.univ,
            mahlerCoeff p (s.1 + 1) (k.1 + 1) (cyclePow (τ := τ) γ₀ l) * c (s, l + 1)) =
          ∑ s ∈ Finset.Icc (k.1 + 1) m,
            mahlerCoeff p s (k.1 + 1) (torsionPole sys hp γ₀ 0 0 l) *
              torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1) := by
        refine Finset.sum_bij'
          (fun (s : Fin m) _ ↦ s.1 + 1)
          (fun (s : ℕ) (hs : s ∈ Finset.Icc (k.1 + 1) m) ↦
            (⟨s - 1, by have := (Finset.mem_Icc.mp hs).2; omega⟩ : Fin m))
          ?_ ?_ ?_ ?_ ?_
        · intro s hs; have := (Finset.mem_filter.mp hs).2; simp only [Finset.mem_Icc]; omega
        · intro s hs; have := Finset.mem_Icc.mp hs; simp only [Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        · intro s _; ext; dsimp only; omega
        · intro s hs; have := (Finset.mem_Icc.mp hs).1; dsimp only; omega
        · intro s _
          dsimp only [c]
          rw [torsionPole_zero_level sys hp γ₀ 0 l]
      rw [hsum_c, hsum_vanish (k.1 + 1) l (by omega) (by omega), sub_zero]
    have hc0 : c = 0 := cyclicDiffOp_no_nontrivial_fixed_point p hp hγ m hfix
    have hd0 : ∀ (k : ℕ) (l : ZMod (cycleLength τ)),
        1 ≤ k → k ≤ m → torsionCoeff sys hp f τ γ₀ k 0 0 l = 0 := by
      intro k l hk1 hkm
      rw [← torsionCyclicInvCoeff_sub_sum_eq sys hp f hγ hk1 hkm l]
      have hck : torsionCyclicInvCoeff sys hp f τ hγ m k l = c (⟨k - 1, by omega⟩, l) := by
        dsimp only [c]
        congr 1
        omega
      rw [hck, hc0, Pi.zero_apply, hsum_vanish k l hk1 hkm, sub_zero]
    have hproj0 : treeProj hp1 τ f = 0 := by
      rw [treeProj_eq_sum_torsionPole sys hp f htor hsupp hγ]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      rw [hh0, zero_add, Finset.range_one, Finset.sum_singleton, filter_primitive_level_zero,
        Finset.sum_singleton]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hd0 k l hk1 hkm, map_zero, zero_mul]
    obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff hp1 f τ).mp hsupp
    have hsing_empty : singSupp hp1 f τ = ∅ := by
      rw [← poleSet_treeProj hp1 τ f, hproj0, poleSet_zero]
    rw [hsing_empty] at hα
    exact Finset.notMem_empty α hα
  intro hsumm
  have hsumm_check : IsMahlerSummable p hp1 f_check := by
    rcases hsumm with ⟨g, hg⟩
    refine ⟨g + g₁, ?_⟩
    rw [map_add, hg]
  have hcheck_mem' := (mem_treeSubspace_iff hp1 τ _).mp hcheck_mem
  have hsupp_check : some τ ∈ mahlerSupp hp1 f_check := by
    have hne_supp : (mahlerSupp hp1 f_check).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hcheck_ne ((mahlerSupp_eq_empty_iff hp1 f_check).mp hemp)
    obtain ⟨pt, hpt⟩ := hne_supp
    cases pt with
    | none =>
      rw [mem_mahlerSupp_none_iff, laurentPart_of_isTreeRatFunc hcheck_mem'.1] at hpt
      exact absurd rfl hpt
    | some τ' =>
      obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff hp1 f_check τ').mp hpt
      rw [mem_singSupp_iff] at hα
      have htree_eq : τ' = τ := hα.2.symm.trans (hcheck_mem'.2 α hα.1)
      subst htree_eq
      exact hpt
  have hdisp_ne : mahlerDisp hp f_check (some τ) ≠ 0 :=
    mahlerDisp_ne_zero_of_isMahlerSummable hp hsumm_check hsupp_check
  have hdisp_zero : mahlerDisp hp f_check (some τ) = 0 := by
    rw [mahlerDisp_some]
    have hsing_sub :
        singSupp hp1 f_check τ ⊆ torsionLevelFinset sys hp hγ 1 := by
      intro α hα
      have hpole : α ∈ poleSet f_check := ((mem_singSupp_iff hp1 f_check τ α).mp hα).1
      obtain ⟨k, hk⟩ := (mem_poleSet_iff_exists_pfCoeff_ne_zero f_check α).mp hpole
      rw [hcheck_eq, pfCoeff_sum] at hk
      obtain ⟨r, hr, hkr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [pfCoeff_sum] at hkr
      obtain ⟨i, hi, hir⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkr
      rw [pfCoeff_sum] at hir
      obtain ⟨l, _, hilr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hir
      rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1] at hilr
      have hα_eq : α = torsionPole sys hp γ₀ 1 i l := by
        by_contra hne
        exact hilr (ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.1 hne)
      rw [hα_eq]
      exact torsionPole_mem_torsionLevelFinset sys hp hγ (Finset.mem_filter.mp hi).2 l
    have hdisj :
        ¬ ((singSupp hp1 f_check τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty := by
      rintro ⟨α, hα_sing, hα_cyc⟩
      obtain ⟨i, l, hi, rfl⟩ := (mem_torsionLevelFinset_iff sys hp hγ 1 α).mp (hsing_sub hα_sing)
      have hle :=
        min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi l (r := 0) (by simpa using hα_cyc)
      omega
    obtain ⟨d_max, ⟨α₀, hα₀_sing, hα₀d_sing⟩, _, hd_eq⟩ :=
      exists_max_treeDisp_of_disjoint_mahlerCycle hp
        ((mem_mahlerSupp_some_iff hp1 f_check τ).mp hsupp_check) hdisj
    rw [hd_eq]
    suffices hd0 : d_max = 0 by
      subst hd0
      rfl
    by_contra hd_pos
    obtain ⟨i₀, l₀, _, rfl⟩ :=
      (mem_torsionLevelFinset_iff sys hp hγ 1 α₀).mp (hsing_sub hα₀_sing)
    have hpow_cyc : (torsionPole sys hp γ₀ 1 i₀ l₀) ^ (p ^ d_max) ∈ mahlerCycle τ := by
      obtain ⟨d', hd'⟩ : ∃ d' : ℕ, d_max = d' + 1 := ⟨d_max - 1, by omega⟩
      rw [hd', add_comm d' 1, pow_add, pow_mul,
        torsionPole_pow_prime_pow sys hp hγ 1 i₀ l₀]
      exact (pow_prime_pow_mem_mahlerCycle (cyclePow_mem_mahlerCycle hγ l₀) d').1
    exact hdisj ⟨_, hα₀d_sing, hpow_cyc⟩
  exact hdisp_ne hdisp_zero

/-- For a torsion Mahler tree `τ`, the component `f_τ` is Mahler summable if and only if
`dres(f, τ, k) = 0` for every `k : ℕ` (`prop:tree-residues`, torsion case). -/
theorem isMahlerSummable_treeProj_iff_of_isTorsionTree {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ) :
    IsMahlerSummable p (by omega) (treeProj (by omega) τ f) ↔
      ∀ k : ℕ, torsionResidue sys hp f τ k = 0 := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hsumm_iff :
      IsMahlerSummable p hp1 (treeProj hp1 τ f) ↔
        IsMahlerSummable p hp1 (torsionTreeRem sys hp f τ) := by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g + torsionTreeCert sys hp f τ, ?_⟩
      rw [map_add, hg, torsionTreeRem]
    · rintro ⟨g, hg⟩
      refine ⟨g - torsionTreeCert sys hp f τ, ?_⟩
      rw [map_sub, hg, torsionTreeRem, add_sub_cancel_right]
  rw [hsumm_iff, ← torsionTreeRem_eq_zero_iff sys hp f htor]
  constructor
  · intro hsumm
    by_contra hrem_ne
    have hf_supp : some τ ∈ mahlerSupp hp1 f := by
      by_contra hf_not
      have hrem0 := (torsionTreeRem_eq_zero_iff sys hp f htor).mpr
        (fun k ↦ torsionResidue_eq_zero_of_notMem_mahlerSupp sys hp f hf_not k)
      exact hrem_ne hrem0
    rcases Nat.eq_zero_or_pos (torsionHeight hp f τ) with hh0 | hh1
    · rw [← hsumm_iff] at hsumm
      exact not_isMahlerSummable_treeProj_of_torsionHeight_zero sys hp f htor hf_supp hh0 hsumm
    · have hrem_mem := (mem_treeSubspace_iff hp1 τ _).mp
        (torsionTreeRem_mem_treeSubspace sys hp f τ)
      have hsupp_rem : some τ ∈ mahlerSupp hp1 (torsionTreeRem sys hp f τ) := by
        have hsupp_ne : (mahlerSupp hp1 (torsionTreeRem sys hp f τ)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hrem_ne ((mahlerSupp_eq_empty_iff hp1 _).mp hemp)
        obtain ⟨pt, hpt⟩ := hsupp_ne
        cases pt with
        | none =>
          rw [mem_mahlerSupp_none_iff, laurentPart_of_isTreeRatFunc hrem_mem.1] at hpt
          exact absurd rfl hpt
        | some τ' =>
          obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff hp1 _ τ').mp hpt
          rw [mem_singSupp_iff] at hα
          have htree_eq : τ' = τ := hα.2.symm.trans (hrem_mem.2 α hα.1)
          subst htree_eq
          exact hpt
      have hdisp_ne : mahlerDisp hp (torsionTreeRem sys hp f τ) (some τ) ≠ 0 :=
        mahlerDisp_ne_zero_of_isMahlerSummable hp hsumm hsupp_rem
      have hγ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some_mem
      set γ₀ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some
      set h := torsionHeight hp f τ
      have hsing_sub :
          singSupp hp1 (torsionTreeRem sys hp f τ) τ ⊆ torsionLevelFinset sys hp hγ h := by
        intro α hα
        have hpole : α ∈ poleSet (torsionTreeRem sys hp f τ) :=
          ((mem_singSupp_iff hp1 _ τ α).mp hα).1
        obtain ⟨k, hk⟩ := (mem_poleSet_iff_exists_pfCoeff_ne_zero _ α).mp hpole
        rw [torsionTreeRem_eq_sum_torsionResidue sys hp f htor, pfCoeff_sum] at hk
        obtain ⟨r, hr, hkr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        rw [pfCoeff_sum] at hkr
        obtain ⟨β, hβ_supp, hβ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkr
        rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1] at hβ_ne
        have hα_eq : α = β := by
          by_contra hne
          exact hβ_ne (ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.1 hne)
        rw [hα_eq]
        exact torsionResidue_support_subset sys hp f hγ r hβ_supp
      have hdisj :
          ¬ ((singSupp hp1 (torsionTreeRem sys hp f τ) τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty := by
        rintro ⟨α, hα_sing, hα_cyc⟩
        obtain ⟨i, l, hi, rfl⟩ := (mem_torsionLevelFinset_iff sys hp hγ h α).mp (hsing_sub hα_sing)
        have hle :=
          min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi l (r := 0) (by simpa using hα_cyc)
        omega
      obtain ⟨d_max, ⟨α₀, hα₀_sing, hα₀d_sing⟩, _, hd_eq⟩ :=
        exists_max_treeDisp_of_disjoint_mahlerCycle hp
          ((mem_mahlerSupp_some_iff hp1 _ τ).mp hsupp_rem) hdisj
      have hdisp_zero : mahlerDisp hp (torsionTreeRem sys hp f τ) (some τ) = 0 := by
        rw [mahlerDisp_some, hd_eq]
        suffices hd0 : d_max = 0 by
          subst hd0
          rfl
        by_contra hd_pos
        obtain ⟨i₀, l₀, hi₀, rfl⟩ :=
          (mem_torsionLevelFinset_iff sys hp hγ h α₀).mp (hsing_sub hα₀_sing)
        obtain ⟨i₁, l₁, hi₁, hpow_eq⟩ :=
          (mem_torsionLevelFinset_iff sys hp hγ h
            ((torsionPole sys hp γ₀ h i₀ l₀) ^ (p ^ d_max))).mp
            (hsing_sub hα₀d_sing)
        have hcyc1 : (torsionPole sys hp γ₀ h i₁ l₁) ^ (p ^ h) ∈ mahlerCycle τ := by
          rw [hpow_eq, ← pow_mul, mul_comm (p ^ d_max), pow_mul,
            torsionPole_pow_prime_pow sys hp hγ h i₀ l₀]
          exact (pow_prime_pow_mem_mahlerCycle (cyclePow_mem_mahlerCycle hγ l₀) d_max).1
        have hmin1 := min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi₁ l₁ hcyc1
        have hmin2 : h ≤ h - 1 := by
          have hcyc :
              (torsionPole sys hp γ₀ h i₁ l₁) ^ (p ^ (h - 1)) ∈ mahlerCycle τ := by
            rw [hpow_eq, ← pow_mul, ← pow_add]
            have hexp : d_max + (h - 1) = h + (d_max - 1) := by omega
            rw [hexp, pow_add, pow_mul, torsionPole_pow_prime_pow sys hp hγ h i₀ l₀]
            exact (pow_prime_pow_mem_mahlerCycle (cyclePow_mem_mahlerCycle hγ l₀) (d_max - 1)).1
          exact min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi₁ l₁ hcyc
        omega
      exact hdisp_ne hdisp_zero
  · intro hrem0
    rw [hrem0]
    exact ⟨0, map_zero _⟩

end TorsionReductionAndSummability

attribute [nolint defsWithUnderscore]
  torsionTreeCertStep torsionTreeCert torsionTreeRem

end Papers.arxiv_2202_09805
