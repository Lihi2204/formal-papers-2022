module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12375.NegativeWitness
public import Papers.arxiv_2208_12375.PivotCoupling
public import Mathlib.Basic.Real.Basic

/-!
# Main Theorems and the $O(n^2)$ Direct Network Correspondence

This module unifies the paper's intermediate algorithm analysis,
formalizes the Section 3.2 $O(n^2)$ direct planar network construction `resGrowthNetwork` from
Algorithm `\label{alg-res-growth}`, proves Theorem `\label{thm-mainGZ}` (for arbitrary real
sequences and strict ordered commutative rings) together with Theorem `\label{thm-mainGP}`
(Galvin--Pacurar characterization for monotone `a`), and establishes the boundary extensions of
`\eqref{Mae-rec}` and Remark 3 at `k = Fin.last n`.

## Main declarations

- **Intermediate algorithm synthesis**:
  `Papers.arxiv_2208_12375.claim_alg_works`.
- **Section 3.2 $O(n^2)$ network**:
  `Papers.arxiv_2208_12375.resGrowthNetwork`, `Papers.arxiv_2208_12375.resGrowthNetworkOps`,
  `Papers.arxiv_2208_12375.resGrowthNetworkOps_le`,
  `Papers.arxiv_2208_12375.resGrowthNetwork_eq_of_isRestrictedGrowth`,
  `Papers.arxiv_2208_12375.resGrowthNetwork_witness_of_not_isRestrictedGrowth`.
- **Main characterizations & boundary formulas**:
  `Papers.arxiv_2208_12375.thm_mainGZ`, `Papers.arxiv_2208_12375.thm_mainGZ_real`,
  `Papers.arxiv_2208_12375.thm_mainGP`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_succ_succ_snoc`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_eq_sum_hsymm_mul_esymm_snoc`.

## Source correspondence

- `main.tex`:
  - `\label{quest-ae}`, `\label{thm-mainGP}` (`main.tex:108-110, 125-131`): `thm_mainGZ`,
    `thm_mainGP`.
  - `\label{thm-mainGZ}` (`main.tex:175-177`): `thm_mainGZ`, `thm_mainGZ_real`.
  - `\label{Mae-rec}` & Remark 3 boundary `k = n` (`main.tex:233-235, 250-254`):
    `basisChangeMatrix_succ_succ_snoc`, `basisChangeMatrix_eq_sum_hsymm_mul_esymm_snoc`.
  - `\label{claim-alg-works}` (`main.tex:530-538`): `claim_alg_works`.
  - Section 3.2 `\label{subsec-main-proof}` (`main.tex:620-630`): `resGrowthNetwork`,
    `resGrowthNetworkOps_le`, `resGrowthNetwork_eq_of_isRestrictedGrowth`,
    `resGrowthNetwork_witness_of_not_isRestrictedGrowth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset Digraph

/-! ### Unified statement of Claim `claim-alg-works` -/

section ClaimAlgWorks

/-- **Claim**: complete specification of the intermediate pivot
algorithm on arbitrary sequences `a, e : Fin n → R` over a strict ordered commutative ring:
1. $O(n^3)$ operation bound `pivotAlgOps a e ≤ n ^ 3 + 2 * n ^ 2`;
2. never terminates with `.inconclusive`;
3. on `.tnn A`, `A` has nonnegative entries and path matrix `basisChangeMatrix R a e`,
   witnessing total nonnegativity;
4. on `.notTnn A m k₀`, `negWitnessRows A m k₀` and `negWitnessCols A m k₀` are produced in
   $O(n^2)$ operations and witness a strictly negative consecutive minor of `basisChangeMatrix`. -/
theorem claim_alg_works {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a e : Fin n → R) :
    (pivotAlgOps a e ≤ n ^ 3 + 2 * n ^ 2 ∧ pivotAlgOps a e ≤ (n + 1) ^ 3) ∧
    (∀ A m k, pivotAlgReport a e ≠ .inconclusive A m k) ∧
    (∀ A, pivotAlgReport a e = .tnn A →
      (∀ i j : Fin n, 0 ≤ A i j) ∧ gridPathMatrix A = basisChangeMatrix R a e ∧
        (basisChangeMatrix R a e).IsTotallyNonneg) ∧
    (∀ A m k₀, pivotAlgReport a e = .notTnn A m k₀ →
      let rows := negWitnessRows A m k₀; let cols := negWitnessCols A m k₀
      negWitnessOps A m k₀ ≤ (n + 1) ^ 2 ∧
        IsNegPivotWitnessAt A m k₀ ∧ StrictMono rows ∧ StrictMono cols ∧
        (∀ i : Fin (negWitnessLen A m k₀),
          (rows i.succ).1 = (rows i.castSucc).1 + 1 ∧
            (cols i.succ).1 = (cols i.castSucc).1 + 1) ∧
        (∃ P₀ ∈ TauCeti.nonIntersectingFinset
            (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
            (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
          TauCeti.pathTupleWeight (gridWeights A) P₀ < 0) ∧
        (∀ P ∈ TauCeti.nonIntersectingFinset
            (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
            (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
          TauCeti.pathTupleWeight (gridWeights A) P ≤ 0) ∧
        ((basisChangeMatrix R a e).submatrix rows cols).det < 0 ∧
        ¬ (basisChangeMatrix R a e).IsTotallyNonneg) :=
  ⟨pivotAlgOps_le a e, fun A m k ↦ pivotAlgReport_ne_inconclusive a e A m k,
    fun _ hrep ↦ pivotAlgReport_tnn_spec hrep,
    fun A m k₀ hrep ↦ ⟨negWitnessOps_le A m k₀, pivotAlgReport_notTnn_spec hrep⟩⟩

end ClaimAlgWorks

/-! ### Section 3.2 $O(n^2)$ direct planar network construction -/

section ResGrowthNetwork

section Defs

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Direct $O(n^2)$ planar grid weight array constructed from Algorithm `\label{alg-res-growth}`
(Section 3.2): in each active column `j`, puts `a j - X_j[i - j]` for `j ≤ i` up to
`firstGEIdx (a j) X_j` (when `removeFirstGE (a j) X_j = some _`) or throughout column `j`
(when `none`), and `0` elsewhere (including columns after an early halt `a k₀ < e'`). -/
def resGrowthNetwork (a e : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if _ : j ≤ i then
      if hj : (resGrowthState a e j.1).2 = none then
        let X := resGrowthList a e j.1
        have hd : i.1 - j.1 < X.length := by
          rw [resGrowthList_length hj j.2.le]; omega
        match removeFirstGE (a j) X with
        | none => a j - X[i.1 - j.1]'hd
        | some _ => if i.1 - j.1 ≤ firstGEIdx (a j) X then a j - X[i.1 - j.1]'hd else 0
      else 0
    else 0

lemma resGrowthNetwork_def (a e : Fin n → R) :
    resGrowthNetwork a e = Matrix.of fun (i j : Fin n) ↦
      if _ : j ≤ i then
        if hj : (resGrowthState a e j.1).2 = none then
          let X := resGrowthList a e j.1
          have hd : i.1 - j.1 < X.length := by
            rw [resGrowthList_length hj j.2.le]; omega
          match removeFirstGE (a j) X with
          | none => a j - X[i.1 - j.1]'hd
          | some _ => if i.1 - j.1 ≤ firstGEIdx (a j) X then a j - X[i.1 - j.1]'hd else 0
        else 0
      else 0 := rfl

@[simp]
theorem resGrowthNetwork_apply_of_lt (a e : Fin n → R) {i j : Fin n} (hij : i < j) :
    resGrowthNetwork a e i j = 0 := by
  rw [resGrowthNetwork_def, Matrix.of_apply, dite_eq_right (not_le_of_gt hij)]

theorem resGrowthNetwork_apply_of_snd_ne_none (a e : Fin n → R) {i j : Fin n}
    (hne : (resGrowthState a e j.1).2 ≠ none) : resGrowthNetwork a e i j = 0 := by
  rw [resGrowthNetwork_def, Matrix.of_apply]
  by_cases hij : j ≤ i
  · rw [dite_eq_left hij, dite_eq_right hne]
  · rw [dite_eq_right hij]

theorem resGrowthNetwork_apply_of_none (a e : Fin n → R) {i j : Fin n} (hji : j ≤ i)
    (hj : (resGrowthState a e j.1).2 = none)
    (hrem : removeFirstGE (a j) (resGrowthList a e j.1) = none) :
    resGrowthNetwork a e i j =
      a j - (resGrowthList a e j.1)[i.1 - j.1]'(by rw [resGrowthList_length hj j.2.le]; omega) := by
  rw [resGrowthNetwork_def, Matrix.of_apply, dite_eq_left hji, dite_eq_left hj]; simp [hrem]

theorem resGrowthNetwork_apply_of_some_le (a e : Fin n → R) {i j : Fin n} (hji : j ≤ i)
    (hj : (resGrowthState a e j.1).2 = none) {e' : R} {rest : List R}
    (hrem : removeFirstGE (a j) (resGrowthList a e j.1) = some (e', rest))
    (hle : i.1 - j.1 ≤ firstGEIdx (a j) (resGrowthList a e j.1)) :
    resGrowthNetwork a e i j =
      a j - (resGrowthList a e j.1)[i.1 - j.1]'(by rw [resGrowthList_length hj j.2.le]; omega) := by
  rw [resGrowthNetwork_def, Matrix.of_apply, dite_eq_left hji, dite_eq_left hj]; simp [hrem, hle]

theorem resGrowthNetwork_apply_of_some_gt (a e : Fin n → R) {i j : Fin n} (hji : j ≤ i)
    (hj : (resGrowthState a e j.1).2 = none) {e' : R} {rest : List R}
    (hrem : removeFirstGE (a j) (resGrowthList a e j.1) = some (e', rest))
    (hlt : firstGEIdx (a j) (resGrowthList a e j.1) < i.1 - j.1) :
    resGrowthNetwork a e i j = 0 := by
  rw [resGrowthNetwork_def, Matrix.of_apply, dite_eq_left hji, dite_eq_left hj]
  simp [hrem, not_le_of_gt hlt]

end Defs

section Ops

variable {n : ℕ} {R : Type*} [LinearOrder R]

/-- Operation count of constructing `resGrowthNetwork a e` directly from Algorithm
`\label{alg-res-growth}`: the $O(n^2)$ comparisons and list updates of `resGrowthOps` plus at most
`n - j` column-entry assignments per active step `j`. -/
def resGrowthNetworkOps (a e : Fin n → R) : ℕ :=
  resGrowthOps a e + (Finset.range n).sum fun j ↦
    if j < n then if (resGrowthState a e j).2 = none then n - j else 0 else 0

lemma resGrowthNetworkOps_def (a e : Fin n → R) : resGrowthNetworkOps a e =
    resGrowthOps a e + (Finset.range n).sum fun j ↦
      if j < n then if (resGrowthState a e j).2 = none then n - j else 0 else 0 := rfl

/-- Quadratic $O(n^2)$ operation bound for `resGrowthNetwork`. -/
theorem resGrowthNetworkOps_le (a e : Fin n → R) :
    resGrowthNetworkOps a e ≤ 2 * n * (n + 1) ∧ resGrowthNetworkOps a e ≤ 2 * (n + 1) ^ 2 := by
  have hsum : (Finset.range n).sum (fun j ↦
      if j < n then if (resGrowthState a e j).2 = none then n - j else 0 else 0) ≤
      (Finset.range n).sum (fun _ ↦ n) :=
    Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have h1 := (resGrowthOps_le a e).1
  have hres1 : resGrowthNetworkOps a e ≤ 2 * n * (n + 1) := by
    rw [resGrowthNetworkOps_def]; nlinarith
  exact ⟨hres1, hres1.trans (by nlinarith)⟩

end Ops

section PivotColFreeze

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]

private lemma pivotAlgState_fst_succ_eq_of_lt (a e : Fin n → R) {s : ℕ} {i j : Fin n}
    (hjs : j.1 < s) :
    (pivotAlgState a e (s + 1)).1 i j = (pivotAlgState a e s).1 i j := by
  rw [pivotAlgState_succ]
  cases hs2 : (pivotAlgState a e s).2 with
  | some _ => rfl
  | none =>
    dsimp only
    by_cases hsn : s < n
    · rw [dite_eq_left hsn]
      cases hscan : firstNonPosInCol (pivotAlgState a e s).1 ⟨s, hsn⟩ with
      | none => rfl
      | some p =>
        rcases p with ⟨m, _⟩; dsimp only
        split_ifs
        · rfl
        · exact pivotArray_apply_of_not_mem _ fun ⟨_, _, hkj, _⟩ ↦ by
            have : s ≤ j.1 := hkj; omega
        · rfl
    · rw [dite_eq_right hsn]

private lemma pivotAlgState_fst_eq_of_le_of_lt (a e : Fin n → R) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {i j : Fin n} (hj : j.1 < t₁) :
    (pivotAlgState a e t₂).1 i j = (pivotAlgState a e t₁).1 i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, pivotAlgState_fst_succ_eq_of_lt a e (by omega), ih]

end PivotColFreeze

section WitnessCongr

variable {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]

private lemma maxPosColBefore_congr {B A : Matrix (Fin n) (Fin n) R} {r k k₀ : Fin n}
    (hk : k ≤ k₀) (hcol : ∀ j : Fin n, j < k₀ → ∀ i : Fin n, B i j = A i j) :
    maxPosColBefore B r k = maxPosColBefore A r k := by
  have hpred : (fun j : Fin k.1 ↦ decide (0 < B r ⟨j.1, lt_trans j.2 k.2⟩)) =
      (fun j : Fin k.1 ↦ decide (0 < A r ⟨j.1, lt_trans j.2 k.2⟩)) :=
    funext fun j ↦ by
      rw [hcol ⟨j.1, lt_trans j.2 k.2⟩ (Fin.lt_def.mpr (lt_of_lt_of_le j.2 hk)) r]
  simp only [maxPosColBefore_def, hpred]

private lemma negWitnessMarksAux_congr {B A : Matrix (Fin n) (Fin n) R} {k₀ : Fin n}
    (hcol : ∀ j : Fin n, j < k₀ → ∀ i : Fin n, B i j = A i j) :
    ∀ (r : ℕ) (k : Fin n), k ≤ k₀ → negWitnessMarksAux B r k = negWitnessMarksAux A r k
  | 0, k, _ => by simp
  | r + 1, k, hk => by
    simp only [negWitnessMarksAux_succ]
    split_ifs with hr
    · rw [maxPosColBefore_congr hk hcol]
      cases hscan : maxPosColBefore A ⟨r, hr⟩ k with
      | none => rfl
      | some j =>
        have hjk : j < k := ((maxPosColBefore_some_iff A ⟨r, hr⟩ k j).mp hscan).1
        simp [negWitnessMarksAux_congr hcol r j (hjk.le.trans hk)]
    · rfl

end WitnessCongr

section NetworkCorrespondence

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma resGrowthNetwork_col_eq_pivotAlgState_succ (a e : Fin n → R) {j : Fin n}
    (hnone_j1 : (resGrowthState a e (j.1 + 1)).2 = none) (i : Fin n) :
    resGrowthNetwork a e i j = (pivotAlgState a e (j.1 + 1)).1 i j := by
  have hnone_j := resGrowthState_snd_eq_none_of_le (Nat.le_succ j.1) hnone_j1
  obtain ⟨hpiv_j1, _⟩ := resGrowth_pivotAlg_coupling a e (j.1 + 1) j.2 hnone_j1
  obtain ⟨hpiv_j, htri_ex⟩ := resGrowth_pivotAlg_coupling a e j.1 j.2.le hnone_j
  obtain ⟨g, hg_list, hT⟩ := htri_ex j.2
  by_cases hij : i < j
  · rw [resGrowthNetwork_apply_of_lt a e hij,
      (pivotAlgState_active_invariant a e (j.1 + 1) j.2 hpiv_j1).2.2 i j hij]
  · have hji : j ≤ i := not_lt.mp hij
    set A := (pivotAlgState a e j.1).1
    have hcol_eq : ∀ r : Fin n, j ≤ r →
        A r j = a j - (resGrowthList a e j.1)[r.1 - j.1]'(by
          have := r.isLt; rw [resGrowthList_length hnone_j j.2.le]; omega) := fun r hjr ↦ by
      have hjr' : j.1 ≤ r.1 := hjr
      have he := hT.entry_eq (l₁ := ⟨r.1 - j.1, by dsimp only; omega⟩)
        (l₂ := ⟨0, by dsimp only; omega⟩) (Nat.zero_le _)
      have hr_eq : (⟨(⟨j.1, j.2⟩ : Fin n).1 + (r.1 - j.1), by dsimp only; omega⟩ : Fin n) = r :=
        Fin.ext (by simp; omega)
      have hj_eq : (⟨(⟨j.1, j.2⟩ : Fin n).1 + 0, by dsimp only; omega⟩ : Fin n) = j :=
        Fin.ext (by simp)
      have hg_at : g ⟨r.1 - j.1, by omega⟩ =
          (resGrowthList a e j.1)[r.1 - j.1]'(by
            have := r.isLt; rw [resGrowthList_length hnone_j j.2.le]; omega) := by
        have := congrArg (fun L : List R ↦ L[r.1 - j.1]?) hg_list
        rw [List.getElem?_ofFn, dite_eq_left (by omega),
          List.getElem?_eq_getElem (by
            have := r.isLt; rw [resGrowthList_length hnone_j j.2.le]; omega)] at this
        exact Option.some.inj this
      rw [hr_eq, hj_eq] at he; simpa [hg_at] using he
    cases hrem : removeFirstGE (a j) (resGrowthList a e j.1) with
    | none =>
      have hlt_all := (removeFirstGE_none_iff _ _).mp hrem
      have hpos : ∀ r : Fin n, j ≤ r → 0 < A r j := fun r hjr ↦ by
        rw [hcol_eq r hjr, sub_pos]; exact hlt_all _ (List.getElem_mem _)
      have hscan := (firstNonPosInCol_none_iff A j).mpr hpos
      have hpiv_step := congrArg Prod.fst (pivotAlgState_succ_of_firstNonPos_none hpiv_j j.2 hscan)
      rw [resGrowthNetwork_apply_of_none a e hji hnone_j hrem, hpiv_step]
      exact (hcol_eq i hji).symm
    | some p =>
      rcases p with ⟨e', rest⟩
      obtain ⟨pref, suff, hX, hpref, hle_e', _⟩ := (removeFirstGE_eq_some_iff _ _ _ _).mp hrem
      by_cases heq : e' = a j
      · have hlen_X : pref.length + 1 + suff.length = n - j.1 := by
          have := congrArg List.length hX
          rw [resGrowthList_length hnone_j j.2.le] at this
          simp only [List.length_append, List.length_cons] at this; omega
        let m : Fin n := ⟨j.1 + pref.length, by omega⟩
        have hjm : j ≤ m := Fin.le_def.mpr (by simp [m])
        have habove : ∀ r : Fin n, j ≤ r → r < m → 0 < A r j := fun r hjr hrm ↦ by
          have hrd : r.1 - j.1 < pref.length := by
            simp [m, Fin.lt_def] at hrm; have : j.1 ≤ r.1 := hjr; omega
          rw [hcol_eq r hjr, sub_pos]
          have hmem : (resGrowthList a e j.1)[r.1 - j.1]'(by
              have := r.isLt; rw [resGrowthList_length hnone_j j.2.le]; omega) ∈ pref := by
            have := congrArg (fun L : List R ↦ L[r.1 - j.1]?) hX
            rw [List.getElem?_eq_getElem (by
                  have := r.isLt; rw [resGrowthList_length hnone_j j.2.le]; omega),
                List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hrd] at this
            rw [Option.some.inj this]; exact List.getElem_mem hrd
          exact hpref _ hmem
        have hm_zero : A m j = 0 := by
          rw [hcol_eq m hjm]
          have hget : (resGrowthList a e j.1)[m.1 - j.1]'(by
              have := m.isLt; rw [resGrowthList_length hnone_j j.2.le]; omega) = e' := by
            have hm_sub : m.1 - j.1 = pref.length := by simp [m]
            have h1 := congrArg (fun L : List R ↦ L[m.1 - j.1]?) hX
            rw [List.getElem?_eq_getElem (by
                  have := m.isLt; rw [resGrowthList_length hnone_j j.2.le]; omega),
                show (pref ++ e' :: suff)[m.1 - j.1]? = (pref ++ e' :: suff)[pref.length]? from
                  congrArg _ hm_sub,
                List.getElem?_eq_getElem (by simp),
                List.getElem_append_right le_rfl] at h1
            simpa using Option.some.inj h1
          rw [hget, heq, sub_self]
        have hscan := ((firstNonPosInCol_some_iff A j m).mpr ⟨hjm, hm_zero.le, habove⟩).2
        have htri := (isTriangleInstanceCheck_eq_true_iff A m j).mpr ⟨_, _, hT.restrict_row hjm⟩
        have hpiv_step : (pivotAlgState a e (j.1 + 1)).1 = pivotArray A m j :=
          congrArg Prod.fst (pivotAlgState_succ_of_firstNonPos_zero j.2 hpiv_j hscan hm_zero htri)
        have hfidx : firstGEIdx (a j) (resGrowthList a e j.1) = pref.length :=
          firstGEIdx_eq_prefix_len hX hpref hle_e'
        rw [hpiv_step]
        by_cases hle_idx : i.1 - j.1 ≤ firstGEIdx (a j) (resGrowthList a e j.1)
        · have hle_pref : i.1 - j.1 ≤ pref.length := hfidx ▸ hle_idx
          rcases lt_or_eq_of_le hle_pref with hlt_m | heq_m
          · rw [resGrowthNetwork_apply_of_some_le a e hji hnone_j hrem hle_idx]
            have him : i < m := Fin.lt_def.mpr (by simp [m]; omega)
            rw [pivotArray_apply_of_not_mem _ fun ⟨_, hmi, _⟩ ↦ not_le_of_gt him hmi,
              hcol_eq i hji]
          · have him_eq : i = m := Fin.ext (by simp [m]; have : j.1 ≤ i.1 := hji; omega)
            have hLHS : resGrowthNetwork a e i j = 0 := by
              rw [resGrowthNetwork_apply_of_some_le a e hji hnone_j hrem hle_idx, ← hcol_eq i hji,
                him_eq, hm_zero]
            have hRHS : pivotArray A m j i j = 0 := by
              rw [him_eq, pivotArray_apply_col _ hjm le_rfl, hm_zero]
            exact hLHS.trans hRHS.symm
        · have hlt_idx := lt_of_not_ge hle_idx
          rw [resGrowthNetwork_apply_of_some_gt a e hji hnone_j hrem hlt_idx]
          rw [hfidx] at hlt_idx
          have hmi : m ≤ i := Fin.le_def.mpr (by simp [m]; omega)
          rw [pivotArray_apply_col _ hjm hmi, hm_zero]
      · have hlt := lt_of_le_of_ne hle_e' (Ne.symm heq)
        have hsnd := congrArg Prod.snd
          (resGrowthState_succ_of_removeFirstGE_some_lt hnone_j j.2 hrem hlt)
        rw [hnone_j1] at hsnd; cases hsnd

/-- Section 3.2 correspondence (`IsRestrictedGrowth` case): when `IsRestrictedGrowth a e`,
`resGrowthNetwork a e` equals `(pivotAlgState a e n).1`, has all nonnegative entries, and has
path matrix `basisChangeMatrix R a e`, witnessing `(basisChangeMatrix R a e).IsTotallyNonneg`. -/
theorem resGrowthNetwork_eq_of_isRestrictedGrowth {a e : Fin n → R}
    (hres : IsRestrictedGrowth a e) :
    resGrowthNetwork a e = (pivotAlgState a e n).1 ∧
    (∀ i j : Fin n, 0 ≤ resGrowthNetwork a e i j) ∧
    gridPathMatrix (resGrowthNetwork a e) = basisChangeMatrix R a e ∧
    (basisChangeMatrix R a e).IsTotallyNonneg := by
  have hnone_n := (isRestrictedGrowth_iff_snd_eq_none a e).mp hres
  have hmat : resGrowthNetwork a e = (pivotAlgState a e n).1 := by
    ext i j
    have hnone_j1 := resGrowthState_snd_eq_none_of_le j.2 hnone_n
    rw [resGrowthNetwork_col_eq_pivotAlgState_succ a e hnone_j1 i,
      pivotAlgState_fst_eq_of_le_of_lt a e j.2 (Nat.lt_succ_self j.1)]
  have hrep := (pivotAlgReport_tnn_iff_isRestrictedGrowth a e).mpr hres
  have hspec := pivotAlgReport_tnn_spec hrep
  exact ⟨hmat, fun i j ↦ hmat ▸ hspec.1 i j, hmat ▸ hspec.2.1, hspec.2.2⟩

/-- Section 3.2 correspondence (`¬ IsRestrictedGrowth` case): when `¬ IsRestrictedGrowth a e`,
`resGrowthNetwork a e` agrees with `(pivotAlgState a e k₀.1).1` on all columns `< k₀` and on
column `k₀` through row `m₀`, satisfies `IsNegPivotWitnessAt`, yields the exact same consecutive
negative minor (`negWitnessRows`, `negWitnessCols`) as Algorithm `\label{alg-main}`, and carries
the exact same path-tuple weights on all non-intersecting tuples of that minor. -/
theorem resGrowthNetwork_witness_of_not_isRestrictedGrowth {a e : Fin n → R}
    (hnot : ¬ IsRestrictedGrowth a e) :
    ∃ k₀ m₀ : Fin n,
      resGrowthReport a e = k₀.1 + 1 ∧
      pivotAlgReport a e = .notTnn (pivotAlgState a e k₀.1).1 m₀ k₀ ∧
      (∀ j : Fin n, j < k₀ → ∀ i : Fin n,
        resGrowthNetwork a e i j = (pivotAlgState a e k₀.1).1 i j) ∧
      (∀ i : Fin n, i ≤ m₀ →
        resGrowthNetwork a e i k₀ = (pivotAlgState a e k₀.1).1 i k₀) ∧
      IsNegPivotWitnessAt (resGrowthNetwork a e) m₀ k₀ ∧
      negWitnessMarks (resGrowthNetwork a e) m₀ k₀ =
        negWitnessMarks (pivotAlgState a e k₀.1).1 m₀ k₀ ∧
      let rows := negWitnessRows (resGrowthNetwork a e) m₀ k₀
      let cols := negWitnessCols (resGrowthNetwork a e) m₀ k₀
      StrictMono rows ∧ StrictMono cols ∧
        (∀ i : Fin (negWitnessLen (resGrowthNetwork a e) m₀ k₀),
          (rows i.succ).1 = (rows i.castSucc).1 + 1 ∧
            (cols i.succ).1 = (cols i.castSucc).1 + 1) ∧
        (∀ P ∈ TauCeti.nonIntersectingFinset
            (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
            (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
          TauCeti.pathTupleWeight (gridWeights (resGrowthNetwork a e)) P =
            TauCeti.pathTupleWeight (gridWeights (pivotAlgState a e k₀.1).1) P) ∧
        (gridPathMatrix (resGrowthNetwork a e)).submatrix rows cols =
          (basisChangeMatrix R a e).submatrix rows cols ∧
        ((basisChangeMatrix R a e).submatrix rows cols).det < 0 ∧
        ¬ (basisChangeMatrix R a e).IsTotallyNonneg := by
  obtain ⟨k₀, m₀, e', rest, hrep, hkm, hrem, hlt, hm_idx, hpiv_rep⟩ :=
    pivotAlgReport_notTnn_of_not_isRestrictedGrowth hnot
  set A := (pivotAlgState a e k₀.1).1
  set B := resGrowthNetwork a e
  obtain ⟨k₁, hk1_rep, hnone_all, _, _, _, _, _⟩ :=
    exists_step_of_not_isRestrictedGrowth hnot
  have hk1_eq : k₁ = k₀ := Fin.ext (by omega)
  rw [hk1_eq] at hnone_all
  have hnone_k0 : (resGrowthState a e k₀.1).2 = none := hnone_all k₀.1 le_rfl
  obtain ⟨hpiv_k0, htri_ex⟩ := resGrowth_pivotAlg_coupling a e k₀.1 k₀.2.le hnone_k0
  obtain ⟨g, hg_list, hT⟩ := htri_ex k₀.2
  have hcol_lt : ∀ j : Fin n, j < k₀ → ∀ i : Fin n, B i j = A i j := fun j hjk i ↦ by
    have hnone_j1 := resGrowthState_snd_eq_none_of_le (Nat.succ_le_of_lt hjk) hnone_k0
    exact (resGrowthNetwork_col_eq_pivotAlgState_succ a e hnone_j1 i).trans
      (pivotAlgState_fst_eq_of_le_of_lt a e (Nat.succ_le_of_lt hjk) (Nat.lt_succ_self j.1)).symm
  have hcol_k0 : ∀ i : Fin n, i ≤ m₀ → B i k₀ = A i k₀ := fun i him ↦ by
    by_cases hik : i < k₀
    · exact (resGrowthNetwork_apply_of_lt a e hik).trans
        ((pivotAlgState_active_invariant a e k₀.1 k₀.2.le hpiv_k0).2.2 i k₀ hik).symm
    · have hki : k₀ ≤ i := not_lt.mp hik
      have hki' : k₀.1 ≤ i.1 := hki
      have him' : i.1 ≤ m₀.1 := him
      have hidx : i.1 - k₀.1 ≤ firstGEIdx (a k₀) (resGrowthList a e k₀.1) := by omega
      rw [show B i k₀ = resGrowthNetwork a e i k₀ from rfl,
        resGrowthNetwork_apply_of_some_le a e hki hnone_k0 hrem hidx]
      have he := hT.entry_eq (l₁ := ⟨i.1 - k₀.1, by dsimp only; omega⟩)
        (l₂ := ⟨0, by dsimp only; omega⟩) (Nat.zero_le _)
      have hi_eq : (⟨(⟨k₀.1, k₀.2⟩ : Fin n).1 + (i.1 - k₀.1), by dsimp only; omega⟩ : Fin n) = i :=
        Fin.ext (by simp; omega)
      have hk_eq : (⟨(⟨k₀.1, k₀.2⟩ : Fin n).1 + 0, by dsimp only; omega⟩ : Fin n) = k₀ :=
        Fin.ext (by simp)
      have hg_at : g ⟨i.1 - k₀.1, by omega⟩ =
          (resGrowthList a e k₀.1)[i.1 - k₀.1]'(by
            have := i.isLt; rw [resGrowthList_length hnone_k0 k₀.2.le]; omega) := by
        have := congrArg (fun L : List R ↦ L[i.1 - k₀.1]?) hg_list
        rw [List.getElem?_ofFn, dite_eq_left (by omega),
          List.getElem?_eq_getElem (by
            have := i.isLt; rw [resGrowthList_length hnone_k0 k₀.2.le]; omega)] at this
        exact Option.some.inj this
      rw [hi_eq, hk_eq] at he; simpa [hg_at] using he.symm
  have hspec := pivotAlgReport_notTnn_spec hpiv_rep
  have hWA := hspec.1
  have hWB : IsNegPivotWitnessAt B m₀ k₀ :=
    ⟨hWA.le, fun j hj i hji ↦ (hcol_lt j hj i).symm ▸ hWA.col_nonneg hj hji,
      fun j hj i₁ i₂ h1 h2 hz ↦ by
        rw [hcol_lt j hj i₂]; rw [hcol_lt j hj i₁] at hz
        exact hWA.zero_below_zero hj h1 h2 hz,
      fun i hki him ↦ (hcol_k0 i him.le).symm ▸ hWA.col_pos_above hki him,
      (hcol_k0 m₀ le_rfl).symm ▸ hWA.entry_neg⟩
  have hmarks : negWitnessMarks B m₀ k₀ = negWitnessMarks A m₀ k₀ :=
    negWitnessMarksAux_congr hcol_lt m₀.1 k₀ le_rfl
  have hdetB := det_submatrix_gridPathMatrix_lt_zero_of_negWitness hWB
  have hwalk_wt : ∀ (u₀ v₀ : Fin (n + 1)), u₀.1 ≤ m₀.1 + 1 → v₀.1 ≤ k₀.1 →
      ∀ (p : TauCeti.ArrowWalk (planarGrid n).AdjHom (gridSource n u₀) (gridSink n v₀)),
        TauCeti.pathWeight (gridWeights B) p = TauCeti.pathWeight (gridWeights A) p := by
    intro u₀ v₀ hu₀ hv₀ p
    simp only [TauCeti.pathWeight_def]
    refine congrArg List.prod (List.map_congr_left fun arr ha ↦ ?_)
    by_cases hrow : arr.1.1 = arr.2.1.1
    · rw [gridWeights_horiz B hrow arr.2.2, gridWeights_horiz A hrow arr.2.2]
    · obtain ⟨hv, hc, h1, _, _, _, hwtB⟩ := gridWeights_of_fst_ne B hrow arr.2.2
      obtain ⟨_, _, _, _, _, _, hwtA⟩ := gridWeights_of_fst_ne A hrow arr.2.2
      rw [hwtB, hwtA]
      have hj_le : arr.1.2.1 - 1 ≤ k₀.1 :=
        (col_sub_one_le_of_mem_arrows_vert ha hrow).trans hv₀
      have hr_le : arr.2.1.1.1 ≤ m₀.1 := by
        have hb := Fin.le_def.mp (mem_vertices_arrowWalk_planarGrid_bounds
          (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p ha)).2.1
        change arr.1.1.1 ≤ u₀.1 at hb; omega
      rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
      · exact hcol_lt ⟨arr.1.2.1 - 1, hc⟩ (Fin.lt_def.mpr hj_lt) ⟨arr.2.1.1, hv⟩
      · have hk_eq : (⟨arr.1.2.1 - 1, hc⟩ : Fin n) = k₀ := Fin.ext hj_eq
        rw [hk_eq]; exact hcol_k0 ⟨arr.2.1.1, hv⟩ (Fin.le_def.mpr hr_le)
  have hlen_le := negWitnessLen_le B m₀ k₀
  have hsub_eq : (gridPathMatrix B).submatrix (negWitnessRows B m₀ k₀) (negWitnessCols B m₀ k₀) =
      (basisChangeMatrix R a e).submatrix (negWitnessRows B m₀ k₀) (negWitnessCols B m₀ k₀) := by
    ext i j
    simp only [Matrix.submatrix_apply]
    have hrow_ub : (negWitnessRows B m₀ k₀ i).1 ≤ m₀.1 + 1 := by
      simp only [negWitnessRows_val]; have := i.isLt; have := hlen_le.2; omega
    have hcol_ub : (negWitnessCols B m₀ k₀ j).1 ≤ k₀.1 := by
      simp only [negWitnessCols_val]; have := j.isLt; have := hlen_le.1; omega
    have hBA : gridPathMatrix B (negWitnessRows B m₀ k₀ i) (negWitnessCols B m₀ k₀ j) =
        gridPathMatrix A (negWitnessRows B m₀ k₀ i) (negWitnessCols B m₀ k₀ j) := by
      simp only [gridPathMatrix_apply, TauCeti.totalPathWeight_def]
      exact Finset.sum_congr rfl fun p _ ↦ hwalk_wt _ _ hrow_ub hcol_ub p
    have hA_M : gridPathMatrix A = basisChangeMatrix R a e :=
      gridPathMatrix_pivotAlgState_of_none a e k₀.1 k₀.2.le hpiv_k0
    rw [hBA, hA_M]
  have hdet_lt : ((basisChangeMatrix R a e).submatrix
      (negWitnessRows B m₀ k₀) (negWitnessCols B m₀ k₀)).det < 0 := by
    rw [← hsub_eq]; exact hdetB.2.2.2.2.2
  refine ⟨k₀, m₀, hrep, hpiv_rep, hcol_lt, hcol_k0, hWB, hmarks, hdetB.1, hdetB.2.1, hdetB.2.2.1,
    fun P hP ↦ ?_, hsub_eq, hdet_lt, fun htnn ↦ not_le_of_gt hdet_lt (htnn hdetB.1 hdetB.2.1)⟩
  simp only [TauCeti.pathTupleWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ hwalk_wt _ _ ?_ ?_ (P i)
  · simp only [negWitnessRows_val]; have := i.isLt; have := hlen_le.2; omega
  · simp only [negWitnessCols_val]; have := i.isLt; have := hlen_le.1; omega

end NetworkCorrespondence

end ResGrowthNetwork

/-! ### Main Theorems and Boundary Formulas -/

section MainTheorems

/-- **Main Theorem**: over any strict ordered commutative ring `R` and
arbitrary sequences `a, e : Fin n → R`, the change-of-basis matrix `basisChangeMatrix R a e` is
totally nonnegative iff `e` is a restricted growth sequence relative to `a`. -/
theorem thm_mainGZ {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a e : Fin n → R) :
    (basisChangeMatrix R a e).IsTotallyNonneg ↔ IsRestrictedGrowth a e := by
  constructor
  · intro htnn
    by_contra hnot
    obtain ⟨_, m₀, _, _, _, _, _, _, _, hrep⟩ :=
      pivotAlgReport_notTnn_of_not_isRestrictedGrowth hnot
    exact (pivotAlgReport_notTnn_spec hrep).2.2.2.2.2.2.2 htnn
  · intro hres
    exact (pivotAlgReport_tnn_spec
      ((pivotAlgReport_tnn_iff_isRestrictedGrowth a e).mpr hres)).2.2

/-- **Main Theorem (`\label{thm-mainGZ}`, over `ℝ`)**: for arbitrary real sequences
`a, e : Fin n → ℝ`, `basisChangeMatrix ℝ a e` is totally nonnegative iff
`IsRestrictedGrowth a e`. -/
theorem thm_mainGZ_real {n : ℕ} (a e : Fin n → ℝ) :
    (basisChangeMatrix ℝ a e).IsTotallyNonneg ↔ IsRestrictedGrowth a e :=
  thm_mainGZ a e

/-- **Galvin--Pacurar Characterization**: when `a : Fin n → R` is weakly
increasing (`Monotone a`), (1) `basisChangeMatrix R a e` is totally nonnegative iff
`IsWeaklyRestrictedGrowth a e`, and (2) whenever `¬ IsWeaklyRestrictedGrowth a e`, total
nonnegativity fails at a single strictly negative entry of `basisChangeMatrix R a e`. -/
theorem thm_mainGP {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a : Fin n → R} (ha : Monotone a) (e : Fin n → R) :
    ((basisChangeMatrix R a e).IsTotallyNonneg ↔ IsWeaklyRestrictedGrowth a e) ∧
    (¬ IsWeaklyRestrictedGrowth a e → ∃ m k : Fin (n + 1), basisChangeMatrix R a e m k < 0) :=
  ⟨(thm_mainGZ a e).trans (isRestrictedGrowth_iff_isWeaklyRestrictedGrowth ha e),
   exists_neg_entry_of_not_isWeaklyRestrictedGrowth ha⟩

/-- Boundary extension of recurrence `\eqref{Mae-rec}` covering `k.succ = Fin.last n` with an
arbitrary parameter `a_extra : R` for `a_{n + 1}` (multiplying `M(m, n) = 0`). -/
theorem basisChangeMatrix_succ_succ_snoc {n : ℕ} {R : Type*} [CommRing R]
    (a e : Fin n → R) (a_extra : R) (m k : Fin n) :
    basisChangeMatrix R a e m.succ k.succ =
      basisChangeMatrix R a e m.castSucc k.castSucc +
        (Fin.snoc (α := fun _ ↦ R) a a_extra k.succ - e m) *
          basisChangeMatrix R a e m.castSucc k.succ := by
  rw [basisChangeMatrix_succ_succ]
  by_cases hk : k.1 + 1 < n
  · rw [dite_eq_left hk]
    have hsnoc : Fin.snoc (α := fun _ ↦ R) a a_extra k.succ = a ⟨k.1 + 1, hk⟩ := by
      have hk_eq : k.succ = (⟨k.1 + 1, hk⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hk_eq, Fin.snoc_castSucc]
    rw [hsnoc]
  · rw [dite_eq_right hk, zero_mul]
    have hlast : k.succ = Fin.last n := Fin.ext (by simp; omega)
    have hlt : m.castSucc < Fin.last n := Fin.castSucc_lt_last m
    rw [hlast, basisChangeMatrix_eq_zero_of_lt a e hlt, mul_zero]

/-- Boundary extension of Remark 3 covering all `k ≤ m` including `k = Fin.last n`, where any
choice `a_extra : R` for `a_{n + 1}` yields `1` via `h_0(a_1, ..., a_{n + 1}) = 1`. -/
theorem basisChangeMatrix_eq_sum_hsymm_mul_esymm_snoc {n : ℕ} {R : Type*} [CommRing R]
    (a e : Fin n → R) (a_extra : R) {m k : Fin (n + 1)} (hkm : k ≤ m) :
    basisChangeMatrix R a e m k =
      ∑ l ∈ Finset.range (m.1 - k.1 + 1),
        (-1 : R) ^ l *
          MvPolynomial.eval
            (fun j : Fin (k.1 + 1) ↦ Fin.snoc (α := fun _ ↦ R) a a_extra ⟨j.1, by omega⟩)
            (MvPolynomial.hsymm (Fin (k.1 + 1)) R (m.1 - k.1 - l)) *
          MvPolynomial.eval (fun i : Fin m.1 ↦ e ⟨i.1, by omega⟩)
            (MvPolynomial.esymm (Fin m.1) R l) := by
  by_cases hk : k.1 < n
  · rw [basisChangeMatrix_eq_sum_hsymm_mul_esymm a e hkm hk]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 2
    have hfun : (fun j : Fin (k.1 + 1) ↦ a ⟨j.1, by omega⟩) =
        (fun j : Fin (k.1 + 1) ↦ Fin.snoc (α := fun _ ↦ R) a a_extra ⟨j.1, by omega⟩) := by
      ext j
      have hj : j.1 < n := by omega
      have hidx : (⟨j.1, by omega⟩ : Fin (n + 1)) = (⟨j.1, hj⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc]
    rw [hfun]
  · have hkn : k = Fin.last n := Fin.ext (by simp; omega)
    have hmn : m = Fin.last n := le_antisymm (Fin.le_last m) (hkn ▸ hkm)
    subst hkn hmn
    simp [basisChangeMatrix_diag]

end MainTheorems

end Papers.arxiv_2208_12375
