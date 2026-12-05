module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Holmes, Thomas S. Salisbury,
   "Percolation of terraces, and enhancements for the orthant model", arXiv:2208.13115,
   https://arxiv.org/abs/2208.13115, DOI: https://doi.org/10.1090/btran/220. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13115.LocalTerrace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Local Terrace Paths to Relative Boundaries and Iterated Corner Push-Up

Formalizes decreasing axis-monotone paths to relative boundaries (`specialpath`) and iterated
corner pushing / minimal local terraces (`pushed_obvious`, `lem:minimalterrace`) from Section 2.3
of Holmes and Salisbury, *Percolation of terraces, and enhancements for the orthant model*
(`arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».IsBoxTerrace.exists_decreasing_axis_path_to_relBoundary`:
  decreasing axis-consecutive path to $\partial_R Q$ (`specialpath`).
- `Papers.«arxiv-2208.13115».PushUpStep`, `Papers.«arxiv-2208.13115».IsIteratedPushUp`,
  `Papers.«arxiv-2208.13115».exists_isIteratedPushUp`,
  `Papers.«arxiv-2208.13115».IsIteratedPushUp.subset_ground`,
  `Papers.«arxiv-2208.13115».IsIteratedPushUp.eq_boxTerraceOf_inter_upperClosureZ`,
  `Papers.«arxiv-2208.13115».IsIteratedPushUp.isBoxTerrace`,
  `Papers.«arxiv-2208.13115».IsIteratedPushUp.inter_sdiff_eq`,
  `Papers.«arxiv-2208.13115».IsIteratedPushUp.inter_upperClosureZ_minimal`,
  `Papers.«arxiv-2208.13115».IsIteratedPushUp.exists_le_mem_union_relBoundary`: iterated corner
  push-up and minimal local terrace characterization (`pushed_obvious`, `lem:minimalterrace`).
- `Papers.«arxiv-2208.13115».localTerrace_witness_fin2`: concrete non-vacuity witness on
  $\mathbb{Z}^2$.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`, Section 2.3):
  - `\label{specialpath}`: `IsBoxTerrace.exists_decreasing_axis_path_to_relBoundary`.
  - `\label{pushed_obvious}`, `\label{lem:minimalterrace}`: `PushUpStep`, `IsIteratedPushUp`,
    `exists_isIteratedPushUp`, `IsIteratedPushUp.subset_ground`,
    `IsIteratedPushUp.inter_sdiff_eq`, `IsIteratedPushUp.inter_upperClosureZ_minimal`,
    `IsIteratedPushUp.exists_le_mem_union_relBoundary`.
-/

@[expose] public section

open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2208_13115

/-! ### Decreasing Axis-Monotone Path to the Relative Boundary (`specialpath`) -/

section SpecialPath

private lemma decreasing_axis_path_props {d : ℕ} {x y : Fin d → ℤ} {n : ℕ}
    {z : Fin (n + 1) → (Fin d → ℤ)} {dir : Fin n → Fin d}
    (hz0 : z 0 = x) (hzn : z ⟨n, Nat.lt_succ_self n⟩ = y)
    (hstep : ∀ k : Fin n, z k.succ = z k.castSucc - stdBasis (dir k)) :
    y ≤ x ∧
    StrictMono (fun k ↦ intL1Dist x (z k)) ∧
    StrictAnti (fun k ↦ intL1Dist (z k) y) ∧
    (∀ k : Fin n, IsTerraceStep (z k.castSucc) (z k.succ)) ∧
    (∀ i : Fin d, Antitone (fun k ↦ z k i)) := by
  have hanti : ∀ i : Fin d, Antitone (fun k ↦ z k i) := fun i ↦
    Fin.antitone_iff_succ_le.mpr fun k ↦ by rw [hstep k]; exact sub_stdBasis_le (z k.castSucc) _ i
  have hle_order : ∀ {k₁ k₂ : Fin (n + 1)}, k₁ ≤ k₂ → z k₂ ≤ z k₁ :=
    fun h i ↦ hanti i h
  have hyx : y ≤ x := hz0 ▸ hzn ▸ hle_order (Fin.zero_le _)
  have hdec : StrictAnti (fun k ↦ intL1Dist (z k) y) :=
    Fin.strictAnti_iff_succ_lt.mpr fun k ↦ by
      have hy_le : y ≤ z k.succ := hzn ▸ hle_order (Fin.le_last k.succ)
      have hgt : y (dir k) < z k.castSucc (dir k) := by
        have h1 := hy_le (dir k)
        simp only [hstep k, sub_stdBasis_apply, ↓reduceIte] at h1; omega
      have hd := intL1Dist_sub_stdBasis_of_gt' hgt
      rw [← hstep k] at hd; omega
  have hinc : StrictMono (fun k ↦ intL1Dist x (z k)) :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      have hz_le : z k.castSucc ≤ x := hz0 ▸ hle_order (Fin.zero_le k.castSucc)
      have hgt : (-x) (dir k) < (-z k.succ) (dir k) := by
        have h1 : z k.castSucc (dir k) ≤ x (dir k) := hz_le (dir k)
        simp only [Pi.neg_apply, hstep k, sub_stdBasis_apply, ↓reduceIte]; omega
      have hd := intL1Dist_sub_stdBasis_of_gt' (x := -z k.succ) (y := -x) hgt
      have hrew : -z k.succ - stdBasis (dir k) = -z k.castSucc := by rw [hstep k]; abel
      rw [hrew, intL1Dist_neg, intL1Dist_neg, intL1Dist_comm (z k.castSucc) x,
        intL1Dist_comm (z k.succ) x] at hd
      omega
  have hTstep : ∀ k : Fin n, IsTerraceStep (z k.castSucc) (z k.succ) := fun k ↦
    Or.inr (Or.inl ⟨dir k, by rw [hstep k]; abel⟩)
  exact ⟨hyx, hinc, hdec, hTstep, hanti⟩

private def extAxisPath {d : ℕ} {n : ℕ} (z : Fin (n + 1) → (Fin d → ℤ)) (m : ℕ) (i₀ : Fin d) :
    Fin (n + m + 1) → (Fin d → ℤ) :=
  fun k ↦ if h : k.val ≤ n then z ⟨k.val, Nat.lt_succ_of_le h⟩
    else z ⟨n, Nat.lt_succ_self n⟩ - ((k.val - n : ℕ) : ℤ) • stdBasis i₀

private def extAxisDir {d : ℕ} {n : ℕ} (dir : Fin n → Fin d) (m : ℕ) (i₀ : Fin d) :
    Fin (n + m) → Fin d :=
  fun k ↦ if h : k.val < n then dir ⟨k.val, h⟩ else i₀

private lemma extAxisPath_step {d : ℕ} {n m : ℕ} {z : Fin (n + 1) → (Fin d → ℤ)}
    {dir : Fin n → Fin d} {i₀ : Fin d}
    (hstep : ∀ k : Fin n, z k.succ = z k.castSucc - stdBasis (dir k)) :
    ∀ k : Fin (n + m),
      extAxisPath z m i₀ k.succ =
        extAxisPath z m i₀ k.castSucc - stdBasis (extAxisDir dir m i₀ k) := by
  intro k
  dsimp only [extAxisPath, extAxisDir]
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hkn : k.val < n
  · simp only [Nat.succ_le_of_lt hkn, hkn.le, hkn, ↓reduceDIte]
    exact hstep ⟨k.val, hkn⟩
  · have hkn1 : ¬ k.val + 1 ≤ n := by omega
    simp only [hkn1, hkn, ↓reduceDIte]
    by_cases hkeq : k.val = n
    · simp only [hkeq.le, ↓reduceDIte]
      have ha : (⟨k.val, Nat.lt_succ_of_le hkeq.le⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
        ext; exact hkeq
      rw [ha, show k.val + 1 - n = 1 by omega]; simp
    · have hkn0 : ¬ k.val ≤ n := by omega
      simp only [hkn0, ↓reduceDIte]
      have hsub : ((k.val + 1 - n : ℕ) : ℤ) = ((k.val - n : ℕ) : ℤ) + 1 := by omega
      rw [hsub, add_zsmul, one_zsmul]; abel

private lemma extAxisPath_last {d : ℕ} {n m : ℕ} (z : Fin (n + 1) → (Fin d → ℤ)) (i₀ : Fin d) :
    extAxisPath z m i₀ ⟨n + m, Nat.lt_succ_self (n + m)⟩ =
      z ⟨n, Nat.lt_succ_self n⟩ - (m : ℤ) • stdBasis i₀ := by
  dsimp only [extAxisPath]; split_ifs with h
  · have hm : m = 0 := by omega
    subst hm; simp
  · simp

private lemma extAxisDir_monotone {d : ℕ} {n m : ℕ} {dir : Fin n → Fin d} {i₀ : Fin d}
    (hmono : Monotone dir) (hlt : ∀ k : Fin n, dir k < i₀) :
    Monotone (extAxisDir dir m i₀) := fun a b hab ↦ by
  dsimp only [extAxisDir]; split_ifs with ha hb hb
  · exact hmono hab
  · exact (hlt ⟨a.val, ha⟩).le
  · omega
  · exact le_rfl

/-- Lemma `specialpath`: if $Q, R$ are boxes in $\mathbb{Z}^d$ ($d > 0$), $\Delta$ is an
$R$-terrace, $x \in \Delta \cap Q$, and $\Delta$ has no corners in $Q^{R:o} \cap x_-$, then there
exists $y \in \Delta \cap \partial_R Q$ with $y \le x$ and a decreasing path in $\Delta \cap Q$
from $x$ to $y$ using only moves $-e_i$ with all moves along each coordinate $i$ consecutive. -/
theorem IsBoxTerrace.exists_decreasing_axis_path_to_relBoundary {d : ℕ} [NeZero d]
    {a b a' b' : Fin d → ℤ} {Δ : Set (Fin d → ℤ)} {x : Fin d → ℤ}
    (hΔ : IsBoxTerrace (Set.Icc a' b') Δ) (hx : x ∈ Δ ∩ Set.Icc a b)
    (hno : ∀ w ∈ relInterior (Set.Icc a' b') (Set.Icc a b) ∩ lowerCone x,
      ¬(w ∈ Δ ∧ ∀ i : Fin d, w - stdBasis i ∉ Δ)) :
    ∃ (y : Fin d → ℤ) (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)) (dir : Fin n → Fin d),
      y ∈ Δ ∩ relBoundary (Set.Icc a' b') (Set.Icc a b) ∧ y ≤ x ∧
      (∀ k, z k ∈ Δ ∩ Set.Icc a b) ∧ z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, z k.succ = z k.castSucc - stdBasis (dir k)) ∧
      Monotone dir ∧
      StrictMono (fun k ↦ intL1Dist x (z k)) ∧
      StrictAnti (fun k ↦ intL1Dist (z k) y) ∧
      (∀ k : Fin n, IsTerraceStep (z k.castSucc) (z k.succ)) ∧
      (∀ i : Fin d, Antitone (fun k ↦ z k i)) := by
  classical
  let Q := Set.Icc a b; let R := Set.Icc a' b'
  suffices hcore : ∃ (y : Fin d → ℤ) (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)) (dir : Fin n → Fin d),
      y ∈ Δ ∩ relBoundary R Q ∧ (∀ k, z k ∈ Δ ∩ Q) ∧
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, z k.succ = z k.castSucc - stdBasis (dir k)) ∧ Monotone dir by
    obtain ⟨y, n, z, dir, hy, hzQ, hz0, hzn, hstep, hmono⟩ := hcore
    obtain ⟨hyx, hinc, hdec, hTstep, hanti⟩ := decreasing_axis_path_props hz0 hzn hstep
    exact ⟨y, n, z, dir, hy, hyx, hzQ, hz0, hzn, hstep, hmono, hinc, hdec, hTstep, hanti⟩
  by_cases hxb : x ∈ relBoundary R Q
  · exact ⟨x, 0, fun _ ↦ x, Fin.elim0, ⟨hx.1, hxb⟩, fun _ ↦ hx, rfl, rfl,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  · have hxint : x ∈ Δ ∩ relInterior R Q := ⟨hx.1, hx.2, hxb⟩
    have hstep_ind : ∀ j : ℕ, j ≤ d →
        (∃ (y : Fin d → ℤ) (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)) (dir : Fin n → Fin d),
          y ∈ Δ ∩ relBoundary R Q ∧ (∀ k, z k ∈ Δ ∩ Q) ∧
          z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
          (∀ k : Fin n, z k.succ = z k.castSucc - stdBasis (dir k)) ∧ Monotone dir) ∨
        (∃ (u : Fin d → ℤ) (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)) (dir : Fin n → Fin d),
          u ∈ Δ ∩ relInterior R Q ∧ u ≤ x ∧ (∀ k, z k ∈ Δ ∩ relInterior R Q) ∧
          z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = u ∧
          (∀ k : Fin n, z k.succ = z k.castSucc - stdBasis (dir k)) ∧
          Monotone dir ∧ (∀ k : Fin n, (dir k).val < j) ∧
          ∀ i : Fin d, i.val < j → u - stdBasis i ∉ R ∨ u - stdBasis i ∉ upperClosureZ Δ) := by
      intro j
      induction j with
      | zero =>
        intro _
        exact Or.inr ⟨x, 0, fun _ ↦ x, Fin.elim0, hxint, le_rfl, fun _ ↦ hxint, rfl, rfl,
          fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
          fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ j ih =>
        intro hjle
        rcases ih (Nat.le_of_succ_le hjle) with hA | ⟨u, n, z, dir, huint, hux, hzint, hz0, hzn,
            hstep, hmono, hdirlt, hblock⟩
        · exact Or.inl hA
        · let i₀ : Fin d := ⟨j, hjle⟩
          have hex : ∃ k : ℕ, 1 ≤ k ∧ u - (k : ℤ) • stdBasis i₀ ∉ Δ ∩ relInterior R Q := by
            let K : ℕ := (u i₀ - a' i₀).toNat + 1
            refine ⟨K, by omega, fun hmem ↦ ?_⟩
            have hR : u - (K : ℤ) • stdBasis i₀ ∈ R := hΔ.subset hmem.1
            have h1 := hR.1 i₀
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte,
              mul_one] at h1
            have huR := (hΔ.subset huint.1).1 i₀
            omega
          let k₁ := Nat.find hex
          obtain ⟨hk₁_ge, hk₁_out⟩ := Nat.find_spec hex
          let m := k₁ - 1
          have hstay : ∀ r : ℕ, r ≤ m → u - (r : ℤ) • stdBasis i₀ ∈ Δ ∩ relInterior R Q := by
            intro r hr
            by_cases hr0 : r = 0
            · subst hr0; simpa using huint
            · by_contra hout
              have hle : k₁ ≤ r := Nat.find_min' hex ⟨by omega, hout⟩
              omega
          let u' := u - (m : ℤ) • stdBasis i₀
          have hu'int : u' ∈ Δ ∩ relInterior R Q := hstay m le_rfl
          have hu'_sub_eq : u' - stdBasis i₀ = u - (k₁ : ℤ) • stdBasis i₀ := by
            have hk : (k₁ : ℤ) = (m : ℤ) + 1 := by omega
            dsimp only [u']; rw [hk, add_zsmul, one_zsmul]; abel
          have hdir_lt_i₀ : ∀ k : Fin n, dir k < i₀ := fun k ↦ hdirlt k
          by_cases hhit : u' - stdBasis i₀ ∈ Δ ∩ relBoundary R Q
          · left
            refine ⟨u' - stdBasis i₀, n + (m + 1), extAxisPath z (m + 1) i₀,
              extAxisDir dir (m + 1) i₀, hhit, fun k ↦ ?_, by simp [extAxisPath, hz0], ?_,
              extAxisPath_step hstep, extAxisDir_monotone hmono hdir_lt_i₀⟩
            · dsimp only [extAxisPath]; split_ifs with hk
              · exact ⟨(hzint _).1, relInterior_subset R Q (hzint _).2⟩
              · have hrle : k.val - n ≤ m + 1 := by omega
                rw [hzn]
                by_cases hrm : k.val - n ≤ m
                · have hs := hstay (k.val - n) hrm
                  exact ⟨hs.1, relInterior_subset R Q hs.2⟩
                · have hreq : k.val - n = m + 1 := by omega
                  rw [hreq, show ((m + 1 : ℕ) : ℤ) = (k₁ : ℤ) by omega, ← hu'_sub_eq]
                  exact ⟨hhit.1, relBoundary_subset R Q hhit.2⟩
            · rw [extAxisPath_last, hzn, show ((m + 1 : ℕ) : ℤ) = (k₁ : ℤ) by omega, ← hu'_sub_eq]
          · right
            have hu'le : u' ≤ u := fun l ↦ by
              dsimp only [u']; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
              split_ifs <;> omega
            refine ⟨u', n + m, extAxisPath z m i₀, extAxisDir dir m i₀, hu'int, hu'le.trans hux,
              fun k ↦ ?_, by simp [extAxisPath, hz0], by rw [extAxisPath_last, hzn],
              extAxisPath_step hstep, extAxisDir_monotone hmono hdir_lt_i₀, fun k ↦ ?_,
              fun i hi ↦ ?_⟩
            · dsimp only [extAxisPath]; split_ifs with hk
              · exact hzint _
              · rw [hzn]; exact hstay (k.val - n) (by omega)
            · dsimp only [extAxisDir]; split_ifs with hk
              · exact Nat.lt_succ_of_lt (hdirlt ⟨k.val, hk⟩)
              · exact Nat.lt_succ_self j
            · by_cases hij : i.val < j
              · rcases hblock i hij with hnotR | hnotPos
                · left; intro hmemR
                  apply hnotR
                  have huR : u ∈ R := hΔ.subset huint.1
                  refine ⟨fun l ↦ ?_, (sub_stdBasis_le u i).trans huR.2⟩
                  by_cases hli : l = i
                  · subst hli
                    have h1 : a' l ≤ (u' - stdBasis l) l := hmemR.1 l
                    have h2 : u' l ≤ u l := hu'le l
                    simp only [sub_stdBasis_apply, ↓reduceIte] at h1 ⊢; omega
                  · simp only [sub_stdBasis_apply, hli, ↓reduceIte]; exact huR.1 l
                · right; intro hmemPos
                  exact hnotPos (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δ) _ hmemPos _
                    (sub_le_sub_right hu'le _))
              · have hi_eq : i = i₀ := Fin.ext (by change i.val = j; omega)
                subst hi_eq
                by_cases hmemR : u' - stdBasis i₀ ∈ R
                · right
                  have hmemQ : u' - stdBasis i₀ ∈ Q :=
                    ((mem_relInterior.mp hu'int.2).2 i₀).2 hmemR
                  have hnotΔ : u' - stdBasis i₀ ∉ Δ := fun hmemΔ ↦ by
                    by_cases hbd : u' - stdBasis i₀ ∈ relBoundary R Q
                    · exact hhit ⟨hmemΔ, hbd⟩
                    · exact hk₁_out (hu'_sub_eq ▸ ⟨hmemΔ, hmemQ, hbd⟩)
                  intro hmemPos
                  exact (isSolidAbove_iff.mp hΔ.isSolidAbove_upperClosureZ_diff _
                    ⟨hmemPos, hnotΔ⟩ u' (sub_stdBasis_le u' i₀)).2 hu'int.1
                · exact Or.inl hmemR
    rcases hstep_ind d le_rfl with hA | ⟨u, _, _, _, huint, hux, _, _, _, _, _, _, hblock⟩
    · exact hA
    · exfalso
      refine hno u ⟨huint.2, hux⟩ ⟨huint.1, fun i hiΔ ↦ ?_⟩
      rcases hblock i i.isLt with hnotR | hnotPos
      · exact hnotR (hΔ.subset hiΔ)
      · exact hnotPos (subset_upperClosureZ Δ hiΔ)

end SpecialPath

/-! ### Iterated Corner Pushing and Minimal Local Terrace
(`pushed_obvious`, `lem:minimalterrace`) -/

section MinimalTerrace

/-- A single corner push-up step in $R$ at a corner $z \in S$ of $\Delta_1$. -/
def PushUpStep {d : ℕ} (R S : Set (Fin d → ℤ)) (Δ₁ Δ₂ : Set (Fin d → ℤ)) : Prop :=
  ∃ z ∈ S, (z ∈ Δ₁ ∧ ∀ i : Fin d, z - stdBasis i ∉ Δ₁) ∧ Δ₂ = boxPushUp R Δ₁ z

lemma pushUpStep_def {d : ℕ} (R S Δ₁ Δ₂ : Set (Fin d → ℤ)) :
    PushUpStep R S Δ₁ Δ₂ ↔
      ∃ z ∈ S, (z ∈ Δ₁ ∧ ∀ i : Fin d, z - stdBasis i ∉ Δ₁) ∧ Δ₂ = boxPushUp R Δ₁ z := Iff.rfl

/-- Iterated corner push-up relation: $\Delta'$ is obtained from $\lambda_G^R$ by finitely many
corner push-up steps at corners in $Q^{R:o} \setminus A$, and has no remaining corners in
$Q^{R:o} \setminus A$. -/
def IsIteratedPushUp {d : ℕ} (R Q A G Δ' : Set (Fin d → ℤ)) : Prop :=
  Relation.ReflTransGen (PushUpStep R (relInterior R Q \ A)) (boxTerraceOf R G) Δ' ∧
  ∀ z ∈ relInterior R Q \ A, ¬(z ∈ Δ' ∧ ∀ i : Fin d, z - stdBasis i ∉ Δ')

lemma isIteratedPushUp_def {d : ℕ} (R Q A G Δ' : Set (Fin d → ℤ)) :
    IsIteratedPushUp R Q A G Δ' ↔
      Relation.ReflTransGen (PushUpStep R (relInterior R Q \ A)) (boxTerraceOf R G) Δ' ∧
      ∀ z ∈ relInterior R Q \ A, ¬(z ∈ Δ' ∧ ∀ i : Fin d, z - stdBasis i ∉ Δ') := Iff.rfl

private lemma pushUpStep_invariant {d : ℕ} {a b a' b' : Fin d → ℤ} {A G Δ' : Set (Fin d → ℤ)}
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b')
    (hsteps : Relation.ReflTransGen
      (PushUpStep (Set.Icc a' b') (relInterior (Set.Icc a' b') (Set.Icc a b) \ A))
      (boxTerraceOf (Set.Icc a' b') G) Δ') :
    let Q := Set.Icc a b
    let R := Set.Icc a' b'
    IsBoxSolidAbove R (R ∩ upperClosureZ Δ') ∧
    R ∩ upperClosureZ Δ' ⊆ G ∧
    Δ' = boxTerraceOf R (R ∩ upperClosureZ Δ') ∧
    Δ' ∩ (R \ Q) = boxTerraceOf R G ∩ (R \ Q) ∧
    (R ∩ upperClosureZ Δ') \ relInterior R Q = G \ relInterior R Q ∧
    (A ⊆ G → A ⊆ R ∩ upperClosureZ Δ') := by
  intro Q R
  induction hsteps with
  | refl =>
    have hEq : R ∩ upperClosureZ (boxTerraceOf R G) = G := by
      rw [upperClosureZ_boxTerraceOf hG hGne, Set.inter_comm, hG.2]
    rw [hEq]
    exact ⟨hG, Set.Subset.rfl, rfl, rfl, rfl, id⟩
  | @tail Δ₁ Δ₂ _ hstep ih =>
    obtain ⟨hU₁, hU₁G, hΔ₁eq, hoff₁, hagree₁, hA₁⟩ := ih
    rcases hstep with ⟨z, ⟨hzint, hznotA⟩, hzcor, rfl⟩
    let U₁ := R ∩ upperClosureZ Δ₁
    have hU₁ne : U₁ ≠ R := fun heq ↦
      hGne (Set.Subset.antisymm hG.1 (by change R ⊆ G; rw [← heq]; exact hU₁G))
    have hzcor₁ : z ∈ boxTerraceOf R U₁ ∧ ∀ i : Fin d, z - stdBasis i ∉ boxTerraceOf R U₁ := by
      rwa [← hΔ₁eq]
    have hzU₁ : z ∈ U₁ ∧ ∀ i : Fin d, z - stdBasis i ∉ U₁ :=
      corner_of_boxTerraceOf_is_corner hU₁ hzcor₁
    have hU₂ : IsBoxSolidAbove R (U₁ \ {z}) := hU₁.sdiff_singleton_of_corner hzU₁
    have hU₂ne : U₁ \ {z} ≠ R := fun heq ↦
      hU₁ne (Set.Subset.antisymm hU₁.1 (by rw [← heq]; exact Set.sdiff_subset))
    have hpush_eq : boxPushUp R Δ₁ z = boxTerraceOf R (U₁ \ {z}) := by
      rw [hΔ₁eq]; exact boxPushUp_boxTerraceOf_eq hU₁ hU₁ne z
    have hpos_eq : R ∩ upperClosureZ (boxPushUp R Δ₁ z) = U₁ \ {z} := by
      rw [hpush_eq, upperClosureZ_boxTerraceOf hU₂ hU₂ne, Set.inter_comm, hU₂.2]
    have hsand := boxPushUp_sandwich hU₁ hzcor₁
    dsimp only at hsand
    rw [← hΔ₁eq] at hsand
    refine ⟨hpos_eq ▸ hU₂, hpos_eq ▸ Set.sdiff_subset.trans hU₁G, by rw [hpos_eq, hpush_eq], ?_,
      ?_, fun hAG x hxA ↦ hpos_eq ▸ ⟨hA₁ hAG hxA, fun heq ↦ hznotA (heq ▸ hxA)⟩⟩
    · rw [← hoff₁]
      ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨hw₂, hwR, hwNotQ⟩
        rcases (hsand.2.1 hw₂).2 with ⟨hw₁, _⟩ | ⟨j, rfl⟩
        · exact ⟨hw₁, hwR, hwNotQ⟩
        · exact absurd (((mem_relInterior.mp hzint).2 j).1 hwR) hwNotQ
      · rintro ⟨hw₁, hwR, hwNotQ⟩
        have hwne : w ≠ z := fun h ↦ hwNotQ (relInterior_subset R Q (h ▸ hzint))
        exact ⟨hsand.1 ⟨hw₁, hwne⟩, hwR, hwNotQ⟩
    · rw [hpos_eq, ← hagree₁]
      ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hw, _⟩, hnot⟩ ↦ ⟨hw, hnot⟩,
        fun ⟨hw, hnot⟩ ↦ ⟨⟨hw, fun heq ↦ hnot (heq ▸ hzint)⟩, hnot⟩⟩

/-- Existence of an iterated push-up terrace `IsIteratedPushUp R Q A G Δ'` for any $R$-solid-above
set $G \ne R$ in a box $R = [a', b']$. -/
theorem exists_isIteratedPushUp {d : ℕ} {a b a' b' : Fin d → ℤ} {A G : Set (Fin d → ℤ)}
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b') :
    ∃ Δ' : Set (Fin d → ℤ), IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ' := by
  classical
  let Q := Set.Icc a b; let R := Set.Icc a' b'; let S := relInterior R Q \ A
  suffices hgen : ∀ n : ℕ, ∀ U : Set (Fin d → ℤ),
      IsBoxSolidAbove R U → U ≠ R → U.ncard ≤ n →
      ∃ Δ', Relation.ReflTransGen (PushUpStep R S) (boxTerraceOf R U) Δ' ∧
        ∀ z ∈ S, ¬(z ∈ Δ' ∧ ∀ i : Fin d, z - stdBasis i ∉ Δ') from
    hgen G.ncard G hG hGne le_rfl
  intro n
  induction n with
  | zero =>
    intro U hU _ hcard
    have hfin : U.Finite := (finite_Icc_intVec a' b').subset hU.1
    have hUempty : U = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    subst hUempty
    exact ⟨boxTerraceOf R ∅, .refl, fun _ _ h ↦ h.1.1⟩
  | succ n ih =>
    intro U hU hUne hcard
    by_cases hdone :
        ∀ z ∈ S, ¬(z ∈ boxTerraceOf R U ∧ ∀ i : Fin d, z - stdBasis i ∉ boxTerraceOf R U)
    · exact ⟨boxTerraceOf R U, .refl, hdone⟩
    · push Not at hdone
      obtain ⟨z, hzS, hzcor⟩ := hdone
      have hzU := corner_of_boxTerraceOf_is_corner hU hzcor
      have hU' : IsBoxSolidAbove R (U \ {z}) := hU.sdiff_singleton_of_corner hzU
      have hU'ne : U \ {z} ≠ R := fun heq ↦
        hUne (Set.Subset.antisymm hU.1 (by rw [← heq]; exact Set.sdiff_subset))
      have hfin : U.Finite := (finite_Icc_intVec a' b').subset hU.1
      have hlt : (U \ {z}).ncard < U.ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hzU.1]
        have hpos : 0 < U.ncard := (Set.ncard_pos hfin).mpr ⟨z, hzU.1⟩
        omega
      obtain ⟨Δ', hsteps, hno⟩ := ih (U \ {z}) hU' hU'ne (by omega)
      have hfirst : PushUpStep R S (boxTerraceOf R U) (boxTerraceOf R (U \ {z})) :=
        ⟨z, hzS, hzcor, (boxPushUp_boxTerraceOf_eq hU hUne z).symm⟩
      exact ⟨Δ', .head hfirst hsteps, hno⟩

/-- Equation `pushed_obvious`: any iterated push-up terrace $\Delta^{Q, A}$ satisfies
$\Delta^{Q, A} \subseteq G$. -/
theorem IsIteratedPushUp.subset_ground {d : ℕ} {a b a' b' : Fin d → ℤ} {A G Δ' : Set (Fin d → ℤ)}
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b')
    (hP : IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ') : Δ' ⊆ G := by
  have hinv := pushUpStep_invariant hG hGne hP.1
  calc Δ' = boxTerraceOf (Set.Icc a' b') (Set.Icc a' b' ∩ upperClosureZ Δ') := hinv.2.2.1
    _ ⊆ Set.Icc a' b' ∩ upperClosureZ Δ' := boxTerraceOf_subset _ _
    _ ⊆ G := hinv.2.1

/-- Any iterated push-up terrace $\Delta^{Q, A}$ equals $\lambda_{R \cap (\Delta^{Q, A})_+}^R$. -/
theorem IsIteratedPushUp.eq_boxTerraceOf_inter_upperClosureZ {d : ℕ} {a b a' b' : Fin d → ℤ}
    {A G Δ' : Set (Fin d → ℤ)} (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b')
    (hP : IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ') :
    Δ' = boxTerraceOf (Set.Icc a' b') (Set.Icc a' b' ∩ upperClosureZ Δ') :=
  (pushUpStep_invariant hG hGne hP.1).2.2.1

/-- Any iterated push-up terrace $\Delta^{Q, A}$ is an $R$-terrace. -/
theorem IsIteratedPushUp.isBoxTerrace {d : ℕ} {a b a' b' : Fin d → ℤ} {A G Δ' : Set (Fin d → ℤ)}
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b')
    (hP : IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ') :
    IsBoxTerrace (Set.Icc a' b') Δ' := by
  have hinv := pushUpStep_invariant hG hGne hP.1
  rw [hinv.2.2.1]; exact isBoxTerrace_boxTerraceOf hinv.1

/-- Lemma `lem:minimalterrace` part (i): $\Delta^{Q, A}$ agrees with $\lambda_G^R$ off $Q$, i.e.
$\Delta^{Q, A} \cap (R \setminus Q) = \lambda_G^R \cap (R \setminus Q)$. -/
theorem IsIteratedPushUp.inter_sdiff_eq {d : ℕ} {a b a' b' : Fin d → ℤ} {A G Δ' : Set (Fin d → ℤ)}
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b')
    (hP : IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ') :
    Δ' ∩ (Set.Icc a' b' \ Set.Icc a b) =
      boxTerraceOf (Set.Icc a' b') G ∩ (Set.Icc a' b' \ Set.Icc a b) :=
  (pushUpStep_invariant hG hGne hP.1).2.2.2.1

private lemma mem_of_mem_W_generators {d : ℕ} {R Q A G U : Set (Fin d → ℤ)}
    (hUagree : U \ relInterior R Q = G \ relInterior R Q) (hAU : A ⊆ U)
    {y : Fin d → ℤ} (hy : y ∈ (G \ Q) ∪ (G ∩ (A ∪ relBoundary R Q))) : y ∈ U := by
  rcases hy with ⟨hyG, hyNotQ⟩ | ⟨hyG, hyA | hybd⟩
  · have hyNotInt : y ∉ relInterior R Q := fun h ↦ hyNotQ (relInterior_subset R Q h)
    have hmem : y ∈ U \ relInterior R Q := by rw [hUagree]; exact ⟨hyG, hyNotInt⟩
    exact hmem.1
  · exact hAU hyA
  · have hyNotInt : y ∉ relInterior R Q := fun h ↦ h.2 hybd
    have hmem : y ∈ U \ relInterior R Q := by rw [hUagree]; exact ⟨hyG, hyNotInt⟩
    exact hmem.1

private lemma inter_upperClosureZ_eq_W {d : ℕ} [NeZero d] {a b a' b' : Fin d → ℤ}
    {A G Δ' : Set (Fin d → ℤ)} (hQR : Set.Icc a b ⊆ Set.Icc a' b')
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b') (hAG : A ⊆ G)
    (hP : IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ') :
    let Q := Set.Icc a b; let R := Set.Icc a' b'
    R ∩ upperClosureZ Δ' = R ∩ upperClosureZ ((G \ Q) ∪ (G ∩ (A ∪ relBoundary R Q))) := by
  intro Q R
  obtain ⟨hU', hU'G, hΔ'eq, _, hagree, hAU'⟩ := pushUpStep_invariant hG hGne hP.1
  have hΔ'T : IsBoxTerrace R Δ' := hP.isBoxTerrace hG hGne
  refine Set.Subset.antisymm ?_ fun x ⟨hxR, y, hy, hyx⟩ ↦
    (isBoxSolidAbove_iff.mp hU').2 y (mem_of_mem_W_generators hagree (hAU' hAG) hy) x hxR hyx
  intro x hxU'
  refine ⟨hxU'.1, ?_⟩
  have hxG : x ∈ G := hU'G hxU'
  by_cases hxQ : x ∈ Q
  · by_cases hxApos : x ∈ upperClosureZ A
    · obtain ⟨y, hyA, hyx⟩ := hxApos
      exact ⟨y, Or.inr ⟨hAG hyA, Or.inl hyA⟩, hyx⟩
    · have haQ : a ∈ Q := ⟨le_rfl, hxQ.1.trans hxQ.2⟩
      by_cases haPos : a ∈ upperClosureZ Δ'
      · have haG : a ∈ G := hU'G ⟨hQR haQ, haPos⟩
        have habd : a ∈ relBoundary R Q := by
          by_contra hnotbd
          have haa' : a = a' := funext fun i ↦ by
            rcases (((mem_relInterior_Icc_iff hQR).mp ⟨haQ, hnotbd⟩).2 i).1 with hlt | heq
            · exact absurd hlt (lt_irrefl _)
            · exact heq
          exact hGne (Set.Subset.antisymm hG.1 fun u huR ↦
            (isBoxSolidAbove_iff.mp hG).2 a haG u huR (haa' ▸ huR.1))
        exact ⟨a, Or.inr ⟨haG, Or.inr habd⟩, hxQ.1⟩
      · obtain ⟨y, hybox, hyU', i, hsub_box, hsub_not⟩ :=
          exists_decreasing_exit hxQ.1 hxU' (fun h ↦ haPos h.2)
        have hsubQ : y - stdBasis i ∈ Q := ⟨hsub_box.1, hsub_box.2.trans hxQ.2⟩
        have hyΔ' : y ∈ Δ' := by rw [hΔ'eq]; exact ⟨hyU', i, hQR hsubQ, hsub_not⟩
        have hyQ : y ∈ Q := ⟨hybox.1, hybox.2.trans hxQ.2⟩
        have hno_y : ∀ w ∈ relInterior R Q ∩ lowerCone y,
            ¬(w ∈ Δ' ∧ ∀ j : Fin d, w - stdBasis j ∉ Δ') := fun w ⟨hwint, hwy⟩ ↦
          hP.2 w ⟨hwint, fun hwA ↦ hxApos ⟨w, hwA, hwy.trans hybox.2⟩⟩
        obtain ⟨z, _, _, _, ⟨hzΔ', hzbd⟩, hzy, _, _, _, _, _, _, _, _, _⟩ :=
          hΔ'T.exists_decreasing_axis_path_to_relBoundary ⟨hyΔ', hyQ⟩ hno_y
        exact ⟨z, Or.inr ⟨hP.subset_ground hG hGne hzΔ', Or.inr hzbd⟩, hzy.trans hybox.2⟩
  · exact ⟨x, Or.inl ⟨hxG, hxQ⟩, le_rfl⟩

/-- Lemma `lem:minimalterrace` part (ii): for boxes $Q \subseteq R$ ($d > 0$), $R$-solid-above
$G \ne R$, $A \subseteq G$, and an iterated push-up terrace $\Delta^{Q, A}$, the set
$R \cap (\Delta^{Q, A})_+$ is the least $R$-solid-above set agreeing with $G$ off $Q^{R:o}$ and
containing $A$. -/
theorem IsIteratedPushUp.inter_upperClosureZ_minimal {d : ℕ} [NeZero d] {a b a' b' : Fin d → ℤ}
    {A G Δ' : Set (Fin d → ℤ)} (hQR : Set.Icc a b ⊆ Set.Icc a' b')
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b') (hAG : A ⊆ G)
    (hP : IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ') :
    let Q := Set.Icc a b
    let R := Set.Icc a' b'
    (IsBoxSolidAbove R (R ∩ upperClosureZ Δ') ∧
      (R ∩ upperClosureZ Δ') \ relInterior R Q = G \ relInterior R Q ∧
      A ⊆ R ∩ upperClosureZ Δ') ∧
    ∀ U : Set (Fin d → ℤ),
      IsBoxSolidAbove R U → U \ relInterior R Q = G \ relInterior R Q → A ⊆ U →
      R ∩ upperClosureZ Δ' ⊆ U := by
  intro Q R
  have hinv := pushUpStep_invariant hG hGne hP.1
  refine ⟨⟨hinv.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2 hAG⟩, fun U hU hUagree hAU ↦ ?_⟩
  rw [inter_upperClosureZ_eq_W hQR hG hGne hAG hP]
  intro x ⟨hxR, y, hy, hyx⟩
  exact (isBoxSolidAbove_iff.mp hU).2 y (mem_of_mem_W_generators hUagree hAU hy) x hxR hyx

/-- Lemma `lem:minimalterrace` part (iii): for boxes $Q \subseteq R$ ($d > 0$), $R$-solid-above
$G \ne R$, $A \subseteq G$, and an iterated push-up terrace $\Delta^{Q, A}$, if
$x \in \Delta^{Q, A} \cap Q$, then there exists $z \in G \cap (A \cup \partial_R Q)$ with
$z \le x$. -/
theorem IsIteratedPushUp.exists_le_mem_union_relBoundary {d : ℕ} [NeZero d] {a b a' b' : Fin d → ℤ}
    {A G Δ' : Set (Fin d → ℤ)} (hQR : Set.Icc a b ⊆ Set.Icc a' b')
    (hG : IsBoxSolidAbove (Set.Icc a' b') G) (hGne : G ≠ Set.Icc a' b') (hAG : A ⊆ G)
    (hP : IsIteratedPushUp (Set.Icc a' b') (Set.Icc a b) A G Δ') {x : Fin d → ℤ}
    (hx : x ∈ Δ' ∩ Set.Icc a b) :
    ∃ z ∈ G ∩ (A ∪ relBoundary (Set.Icc a' b') (Set.Icc a b)), z ≤ x := by
  let Q := Set.Icc a b; let R := Set.Icc a' b'
  have hxW : x ∈ R ∩ upperClosureZ ((G \ Q) ∪ (G ∩ (A ∪ relBoundary R Q))) := by
    rw [← inter_upperClosureZ_eq_W hQR hG hGne hAG hP]
    exact ⟨hQR hx.2, subset_upperClosureZ Δ' hx.1⟩
  obtain ⟨_, z, hz, hzx⟩ := hxW
  rcases hz with ⟨hzG, hzNotQ⟩ | hzGood
  · obtain ⟨z', hz'box, hz'Q, i, hsub_box, hsub_notQ⟩ := exists_decreasing_exit hzx hx.2 hzNotQ
    have hzR : z ∈ R := hG.1 hzG
    have hz'R : z' ∈ R := ⟨hzR.1.trans hz'box.1, hz'box.2.trans (hQR hx.2).2⟩
    have hsubR : z' - stdBasis i ∈ R := ⟨hzR.1.trans hsub_box.1, hsub_box.2.trans (hQR hx.2).2⟩
    have hz'G : z' ∈ G := (isBoxSolidAbove_iff.mp hG).2 z hzG z' hz'R hz'box.1
    exact ⟨z', ⟨hz'G, Or.inr ⟨hz'Q, i, Or.inr ⟨hsubR, hsub_notQ⟩⟩⟩, hz'box.2⟩
  · exact ⟨z, hzGood, hzx⟩

end MinimalTerrace

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Z}^2$ -/

section ConcreteWitness

/-- Concrete non-vacuity witness on $\mathbb{Z}^2$: on $R = [-2, 2]^2$ and $Q = [-1, 1]^2$,
$G = \{z \in R \mid 0 \le z_0 + z_1\}$ is $R$-solid above with $G \ne R$, its local terrace
$\lambda_G^R$ is a nonempty $R$-terrace, and for $A = \{(0, 0)\} \subseteq G$ there exists an
iterated push-up terrace $\Delta^{Q, A}$ satisfying the conclusions of `lem:minimalterrace`. -/
theorem localTerrace_witness_fin2 :
    let R : Set (Fin 2 → ℤ) := Set.Icc (fun _ ↦ -2) (fun _ ↦ 2)
    let Q : Set (Fin 2 → ℤ) := Set.Icc (fun _ ↦ -1) (fun _ ↦ 1)
    let G : Set (Fin 2 → ℤ) := {z ∈ R | 0 ≤ z 0 + z 1}
    let A : Set (Fin 2 → ℤ) := {0}
    Q ⊆ R ∧ IsBoxSolidAbove R G ∧ G ≠ R ∧ A ⊆ G ∧
    IsBoxTerrace R (boxTerraceOf R G) ∧ (0 : Fin 2 → ℤ) ∈ boxTerraceOf R G ∧
    ∃ Δ', IsIteratedPushUp R Q A G Δ' ∧ Δ' ⊆ G ∧ (0 : Fin 2 → ℤ) ∈ R ∩ upperClosureZ Δ' := by
  intro R Q G A
  have hQR : Q ⊆ R := fun z ⟨hlo, hhi⟩ ↦
    ⟨fun i ↦ le_trans (by omega : (-2 : ℤ) ≤ -1) (hlo i),
     fun i ↦ le_trans (hhi i) (by omega : (1 : ℤ) ≤ 2)⟩
  have hG : IsBoxSolidAbove R G := isBoxSolidAbove_iff.mpr ⟨fun _ hz ↦ hz.1, fun z hz y hy hzy ↦
    ⟨hy, by have : z 0 ≤ y 0 := hzy 0; have : z 1 ≤ y 1 := hzy 1
            have : 0 ≤ z 0 + z 1 := hz.2; omega⟩⟩
  have hGne : G ≠ R := fun heq ↦ by
    have hmem : (fun _ : Fin 2 ↦ (-2 : ℤ)) ∈ R := ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩
    rw [← heq] at hmem; have : 0 ≤ (-2 : ℤ) + (-2 : ℤ) := hmem.2; omega
  have h0G : (0 : Fin 2 → ℤ) ∈ G := ⟨⟨fun _ ↦ by change (-2 : ℤ) ≤ 0; omega,
    fun _ ↦ by change (0 : ℤ) ≤ 2; omega⟩, by simp⟩
  have hAG : A ⊆ G := fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ h0G
  have h0T : (0 : Fin 2 → ℤ) ∈ boxTerraceOf R G := by
    refine ⟨h0G, 0, ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp⟩, fun h ↦ ?_⟩
    have hsum := h.2
    simp only [sub_stdBasis_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff] at hsum; omega
  obtain ⟨Δ', hP⟩ := exists_isIteratedPushUp (a := fun _ ↦ -1) (b := fun _ ↦ 1) hG hGne
  have hmin := hP.inter_upperClosureZ_minimal hQR hG hGne hAG
  exact ⟨hQR, hG, hGne, hAG, isBoxTerrace_boxTerraceOf hG, h0T, Δ', hP,
    hP.subset_ground hG hGne, hmin.1.2.2 rfl⟩

end ConcreteWitness

end Papers.arxiv_2208_13115
