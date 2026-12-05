module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Bianchi, Richard J. Gardner, Paolo
   Gronchi, "Full rotational symmetry from reflections or rotational symmetries in finitely many
   subspaces", arXiv:2202.04004, https://arxiv.org/abs/2202.04004, DOI:
   https://doi.org/10.1512/iumj.2022.71.9818. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04004.Defs
public import Papers.arxiv_2202_04004.KroneckerPlanes
public import Papers.arxiv_2202_04004.RotationalSymmetry
public import Mathlib.Algebra.Order.Floor.Defs

import Papers.arxiv_2202_04004.LinesAndHyperplanes
import Papers.arxiv_2202_04004.PrincipalAngles
import Papers.arxiv_2202_04004.SymmetryExtension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Main Reflection Symmetry Theorems (`arXiv:2202.04004`)

Inductive reflection-symmetry theorem for `i`-dimensional subspaces with `2 ≤ i ≤ n - 2`
(`finthm_le_half`, `finthm_gt_half`, `finthm`) and existence of explicit minimal families of
`i`-dimensional reflection subspaces forcing full rotational symmetry on spheres, closed sets, and
convex bodies (`reflectionCount`, `cor21June`) for Section 3 of Gabriele Bianchi, Richard J.
Gardner, and Paolo Gronchi, *Full rotational symmetry from reflections or rotational symmetries in
finitely many subspaces* (`arXiv:2202.04004`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_04004.SatisfiesFinthmConditions`,
  `Papers.arxiv_2202_04004.satisfiesFinthmConditions_def`: geometric conditions (i)–(iii) on a
  family of `k ≥ 3` subspaces of dimension `i` with `2 * i ≤ n`.
- `Papers.arxiv_2202_04004.finthm_le_half`, `Papers.arxiv_2202_04004.finthm_gt_half`,
  `Papers.arxiv_2202_04004.finthm`: full spherical symmetry from reflections in `k ≥ 3`
  `i`-dimensional subspaces (`2 ≤ i ≤ n - 2`).
- `Papers.arxiv_2202_04004.reflectionCount`, `Papers.arxiv_2202_04004.reflectionCount_def`,
  `Papers.arxiv_2202_04004.cor21June`: existence of `reflectionCount n i` subspaces of dimension
  `i` forcing full rotational symmetry on closed subsets of the unit sphere, arbitrary closed sets,
  and convex bodies with nonempty interior.

## Source correspondence

- Section 3 (`Reflections9.tex`, lines 413–433): Theorem 3.8.
- Section 3 (`Reflections9.tex`, lines 435–454): Corollary 3.9.
-/

public section

namespace Papers.arxiv_2202_04004

open scoped Pointwise RealInnerProductSpace
open Convex Metric Module Submodule

/-! ### Main reflection theorem for intermediate-dimension subspaces -/

section Finthm

/-- Conditions (i)–(iii) for a family of `k ≥ 3` subspaces `V j` of dimension `i` in `ℝⁿ` with
`2 * i ≤ n`: each `V j` has dimension `i`, the first three subspaces form a canonical triple
`choicePlane1`, `choicePlane2`, `choicePlane3` with strictly increasing `ℚ`-linearly independent
angles in `(0, π / 2)`, the family spans `ℝⁿ`, and each subsequent subspace `V j` (`j ≥ 3`) meets
the orthogonal complement of `⨆ l < j, V l` trivially. -/
def SatisfiesFinthmConditions {n i k : ℕ} (hi : 2 * i ≤ n) (hk : 3 ≤ k)
    (V : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ j, Module.finrank ℝ (V j) = i) ∧
  (∃ (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (α : Fin i → ℝ),
    StrictMono α ∧ (∀ r, α r ∈ Set.Ioo 0 (Real.pi / 2)) ∧
    LinearIndependent ℚ (Fin.cons Real.pi α) ∧
    V ⟨0, by omega⟩ = choicePlane1 e hi ∧
    V ⟨1, by omega⟩ = choicePlane2 e hi α ∧
    V ⟨2, by omega⟩ = choicePlane3 e hi α) ∧
  ((⨆ j : Fin k, V j) = ⊤) ∧
  (∀ j : Fin k, 3 ≤ j.1 → V j ⊓ (⨆ (l : Fin k) (_ : l.1 < j.1), V l)ᗮ = ⊥)

/-- Definitional unfolding of `SatisfiesFinthmConditions`. -/
theorem satisfiesFinthmConditions_def {n i k : ℕ} (hi : 2 * i ≤ n) (hk : 3 ≤ k)
    (V : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    SatisfiesFinthmConditions hi hk V ↔
      (∀ j, Module.finrank ℝ (V j) = i) ∧
      (∃ (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (α : Fin i → ℝ),
        StrictMono α ∧ (∀ r, α r ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        LinearIndependent ℚ (Fin.cons Real.pi α) ∧
        V ⟨0, by omega⟩ = choicePlane1 e hi ∧
        V ⟨1, by omega⟩ = choicePlane2 e hi α ∧
        V ⟨2, by omega⟩ = choicePlane3 e hi α) ∧
      ((⨆ j : Fin k, V j) = ⊤) ∧
      (∀ j : Fin k, 3 ≤ j.1 → V j ⊓ (⨆ (l : Fin k) (_ : l.1 < j.1), V l)ᗮ = ⊥) := by
  rfl

private theorem iSup_lt_three {E : Type*} [AddCommMonoid E] [Module ℝ E] {k : ℕ} (hk : 3 ≤ k)
    (V : Fin k → Submodule ℝ E) :
    (⨆ (l : Fin k) (_ : l.1 < 3), V l) =
      V ⟨0, by omega⟩ ⊔ V ⟨1, by omega⟩ ⊔ V ⟨2, by omega⟩ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun l hl ↦ ?_
    have hcases : l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have heq : l = ⟨0, by omega⟩ := Fin.ext h0
      rw [heq]
      exact le_sup_of_le_left le_sup_left
    · have heq : l = ⟨1, by omega⟩ := Fin.ext h1
      rw [heq]
      exact le_sup_of_le_left le_sup_right
    · have heq : l = ⟨2, by omega⟩ := Fin.ext h2
      rw [heq]
      exact le_sup_right
  · refine sup_le (sup_le ?_ ?_) ?_
    · exact le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < 3) ↦ V l) ⟨0, by omega⟩ (by simp)
    · exact le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < 3) ↦ V l) ⟨1, by omega⟩ (by simp)
    · exact le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < 3) ↦ V l) ⟨2, by omega⟩ (by simp)

private theorem iSup_lt_succ {E : Type*} [AddCommMonoid E] [Module ℝ E] {k m : ℕ} (hm : m < k)
    (V : Fin k → Submodule ℝ E) :
    (⨆ (l : Fin k) (_ : l.1 < m + 1), V l) =
      V ⟨m, hm⟩ ⊔ (⨆ (l : Fin k) (_ : l.1 < m), V l) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun l hl ↦ ?_
    by_cases hlm : l.1 < m
    · exact le_sup_of_le_right (le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < m) ↦ V l) l hlm)
    · have heq : l = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact le_sup_left
  · refine sup_le ?_ ?_
    · exact le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < m + 1) ↦ V l) ⟨m, hm⟩ (by dsimp; omega)
    · refine iSup₂_le fun l hl ↦ ?_
      exact le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < m + 1) ↦ V l) l (by omega)

private theorem iSup_lt_eq_iSup {E : Type*} [AddCommMonoid E] [Module ℝ E] {k : ℕ}
    (V : Fin k → Submodule ℝ E) :
    (⨆ (l : Fin k) (_ : l.1 < k), V l) = ⨆ l : Fin k, V l :=
  le_antisymm (iSup₂_le fun l _ ↦ le_iSup V l)
    (iSup_le fun l ↦ le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < k) ↦ V l) l l.2)

private theorem eq_sphere_of_isGroupInvariantSet_orthogonalStabilizer_top_orthogonal {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1) (hS_ne : S.Nonempty)
    (hS_inv : IsGroupInvariantSet
      (orthogonalStabilizer (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ) S) :
    S = sphere 0 1 := by
  have hslice := (forall_sphere_inter_add_subset_iff_isGroupInvariantSet ⊤ hS_sub).mpr hS_inv
  obtain ⟨x₀, hx₀⟩ := hS_ne
  refine Set.Subset.antisymm hS_sub fun y hy ↦ hslice x₀ hx₀ ⟨hy, ?_⟩
  exact ⟨y - x₀, trivial, x₀, rfl, sub_add_cancel y x₀⟩

private theorem finthm_aux {n i k : ℕ} (hi1 : 2 ≤ i) (hi2 : 2 * i ≤ n) (hk : 3 ≤ k)
    {V : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hcond : SatisfiesFinthmConditions hi2 hk V)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_refl : (∀ j : Fin k, (V j).reflection '' S = S) ∨
      (∀ j : Fin k, (V j)ᗮ.reflection '' S = S)) :
    S = sphere 0 1 := by
  obtain ⟨hdim, ⟨e, α, _, hα_mem, hα_indep, hV0, hV1, hV2⟩, hspan, hdisj⟩ := hcond
  have hind : ∀ d : ℕ, 3 + d ≤ k →
      IsGroupInvariantSet
        (orthogonalStabilizer (⨆ (l : Fin k) (_ : l.1 < 3 + d), V l)ᗮ) S := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero, iSup_lt_three hk V, hV0, hV1, hV2]
      refine pr_sh1sh2sh3_invariant hi1 hi2 e α hα_mem hα_indep hS_sub hS_cl ?_
      rcases hS_refl with h | h
      · exact Or.inl ⟨hV0 ▸ h ⟨0, by omega⟩, hV1 ▸ h ⟨1, by omega⟩, hV2 ▸ h ⟨2, by omega⟩⟩
      · exact Or.inr ⟨hV0 ▸ h ⟨0, by omega⟩, hV1 ▸ h ⟨1, by omega⟩, hV2 ▸ h ⟨2, by omega⟩⟩
    | succ d ih =>
      intro hd
      let m : ℕ := 3 + d
      have hm_lt : m < k := by omega
      have hprev : IsGroupInvariantSet
          (orthogonalStabilizer (⨆ (l : Fin k) (_ : l.1 < m), V l)ᗮ) S := ih (by omega)
      have hsucc : (⨆ (l : Fin k) (_ : l.1 < 3 + (d + 1)), V l) =
          V ⟨m, hm_lt⟩ ⊔ (⨆ (l : Fin k) (_ : l.1 < m), V l) := by
        simpa [m, Nat.add_assoc] using iSup_lt_succ hm_lt V
      rw [hsucc]
      have hle_three :
          (⨆ (l : Fin k) (_ : l.1 < 3), V l) ≤ (⨆ (l : Fin k) (_ : l.1 < m), V l) :=
        iSup₂_le fun l hl ↦ le_iSup₂ (f := fun (l : Fin k) (_ : l.1 < m) ↦ V l) l (by omega)
      have hfin_three : Module.finrank ℝ ↥(⨆ (l : Fin k) (_ : l.1 < 3), V l) = 2 * i := by
        rw [iSup_lt_three hk V, hV0, hV1, hV2]
        exact finrank_choicePlane1_sup_choicePlane2_sup_choicePlane3 hi2 e α hα_mem
      have hfin_lt :
          Module.finrank ℝ (V ⟨m, hm_lt⟩) <
            Module.finrank ℝ ↥(⨆ (l : Fin k) (_ : l.1 < m), V l) := by
        have hmono := Submodule.finrank_mono hle_three
        rw [hfin_three] at hmono
        rw [hdim ⟨m, hm_lt⟩]
        omega
      have hdisj_m : V ⟨m, hm_lt⟩ ⊓ (⨆ (l : Fin k) (_ : l.1 < m), V l)ᗮ = ⊥ :=
        hdisj ⟨m, hm_lt⟩ (by dsimp [m]; omega)
      rcases hS_refl with h | h
      · exact extension_lemma hdisj_m hfin_lt hS_sub hS_cl (h ⟨m, hm_lt⟩) hprev
      · exact extension_lemma_orthogonal hdisj_m hfin_lt hS_sub hS_cl (h ⟨m, hm_lt⟩) hprev
  have htop_inv : IsGroupInvariantSet
      (orthogonalStabilizer (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ) S := by
    have hk_eq : 3 + (k - 3) = k := by omega
    have hinv := hind (k - 3) (by omega)
    rwa [hk_eq, iSup_lt_eq_iSup V, hspan] at hinv
  exact eq_sphere_of_isGroupInvariantSet_orthogonalStabilizer_top_orthogonal hS_sub hS_ne htop_inv

/-- Half-dimension case (`2 ≤ i`, `2 * i ≤ n`) of the reflection symmetry theorem: if `H j`
(`j : Fin k`, `k ≥ 3`) satisfy `SatisfiesFinthmConditions`, then any nonempty closed subset of the
unit sphere invariant under reflection in each `H j` equals the entire unit sphere. -/
theorem finthm_le_half {n i k : ℕ} (hi1 : 2 ≤ i) (hi2 : 2 * i ≤ n) (hk : 3 ≤ k)
    {H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hcond : SatisfiesFinthmConditions hi2 hk H)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_refl : ∀ j : Fin k, (H j).reflection '' S = S) :
    S = sphere 0 1 :=
  finthm_aux hi1 hi2 hk hcond hS_sub hS_ne hS_cl (Or.inl hS_refl)

/-- Above-half-dimension case (`n < 2 * i`, `i + 2 ≤ n`) of the reflection symmetry theorem: if the
orthogonal complements `(H j)ᗮ` (`j : Fin k`, `k ≥ 3`) satisfy `SatisfiesFinthmConditions`, then
any nonempty closed subset of the unit sphere invariant under reflection in each `H j` equals the
entire unit sphere. -/
theorem finthm_gt_half {n i k : ℕ} (hi1 : n < 2 * i) (hi2 : i + 2 ≤ n) (hk : 3 ≤ k)
    {H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hcond : SatisfiesFinthmConditions (by omega : 2 * (n - i) ≤ n) hk (fun j ↦ (H j)ᗮ))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_refl : ∀ j : Fin k, (H j).reflection '' S = S) :
    S = sphere 0 1 := by
  refine finthm_aux (by omega : 2 ≤ n - i) (by omega : 2 * (n - i) ≤ n) hk hcond hS_sub hS_ne
    hS_cl (Or.inr fun j ↦ ?_)
  simpa only [Submodule.orthogonal_orthogonal] using hS_refl j

/-- Reflection symmetry theorem for intermediate-dimension subspaces (`2 ≤ i`, `i + 2 ≤ n`,
`3 ≤ k`): if `H j` (when `2 * i ≤ n`) or `(H j)ᗮ` (when `n < 2 * i`) satisfy
`SatisfiesFinthmConditions`, then any nonempty closed subset of the unit sphere invariant under
reflection in each `H j` equals the entire unit sphere. -/
theorem finthm {n i k : ℕ} (hi1 : 2 ≤ i) (hi2 : i + 2 ≤ n) (hk : 3 ≤ k)
    (H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hcond : if h : 2 * i ≤ n then SatisfiesFinthmConditions h hk H
      else SatisfiesFinthmConditions (by omega : 2 * (n - i) ≤ n) hk (fun j ↦ (H j)ᗮ))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_refl : ∀ j : Fin k, (H j).reflection '' S = S) :
    S = sphere 0 1 := by
  split_ifs at hcond with h
  · exact finthm_le_half hi1 h hk hcond hS_sub hS_ne hS_cl hS_refl
  · exact finthm_gt_half (not_le.mp h) hi2 hk hcond hS_sub hS_ne hS_cl hS_refl

end Finthm

/-! ### Explicit subspace count and existence of minimal reflection families -/

section ReflectionCountAndCor

/-- The explicit number of `i`-dimensional reflection subspaces in `ℝⁿ` forcing full rotational
symmetry: `n` when `i = 1` or `i = n - 1`, `⌈n / i⌉ + 1` when `2 ≤ i ≤ n / 2`, and
`⌈n / (n - i)⌉ + 1` when `n / 2 < i ≤ n - 2`. -/
noncomputable def reflectionCount (n i : ℕ) : ℕ :=
  if i = 1 ∨ i + 1 = n then n
  else if 2 * i ≤ n then Nat.ceil ((n : ℝ) / (i : ℝ)) + 1
  else Nat.ceil ((n : ℝ) / ((n - i : ℕ) : ℝ)) + 1

/-- Definitional unfolding of `reflectionCount`. -/
theorem reflectionCount_def (n i : ℕ) :
    reflectionCount n i =
      if i = 1 ∨ i + 1 = n then n
      else if 2 * i ≤ n then Nat.ceil ((n : ℝ) / (i : ℝ)) + 1
      else Nat.ceil ((n : ℝ) / ((n - i : ℕ) : ℝ)) + 1 := by
  rfl

private theorem irrational_of_linearIndependent_pi_zero {α : Fin 1 → ℝ}
    (hα : LinearIndependent ℚ (Fin.cons Real.pi α)) :
    Irrational (α 0 / Real.pi) := by
  rintro ⟨q, hq⟩
  have hmul : (q : ℝ) * Real.pi = α 0 := by
    have h1 := congrArg (· * Real.pi) hq
    rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h1
  let c : Fin 2 → ℚ := ![-q, 1]
  have hsum : ∑ j : Fin 2, c j • (Fin.cons Real.pi α : Fin 2 → ℝ) j = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [c, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Rat.smul_def, Rat.cast_neg, Rat.cast_one, one_mul, neg_mul]
    linarith
  have hc0 := Fintype.linearIndependent_iff.mp hα c hsum 1
  simp [c] at hc0

private theorem exists_lines_family {n : ℕ} (hn : 2 ≤ n) :
    ∃ H : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ j, Module.finrank ℝ (H j) = 1) ∧
      (∃ a b : Fin n, IrrationalAngleLines (H a) (H b)) ∧
      ((⨆ j : Fin n, H j) = ⊤) ∧
      ¬ HasOrthogonalPartition H := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨α, _, hα_mem, hα_indep⟩ := exists_strictMono_linearIndependent_pi 1
  let θ : ℝ := α 0
  have hθ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2) := hα_mem 0
  have hθ_irr : Irrational (θ / Real.pi) := irrational_of_linearIndependent_pi_zero hα_indep
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (by linarith [hθ_mem.2, Real.pi_pos])
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have hv := congrArg Fin.val h; dsimp [j0, j1] at hv; omega
  let v : Fin n → E := fun j ↦
    if j.1 = 0 then e j0
    else if j.1 = 1 then Real.cos θ • e j0 + Real.sin θ • e j1
    else e j0 + e j
  have hv0 : v j0 = e j0 := by simp [v, j0]
  have hv1 : v j1 = Real.cos θ • e j0 + Real.sin θ • e j1 := by simp [v, j1]
  have hv_ge : ∀ j : Fin n, 2 ≤ j.1 → v j = e j0 + e j := fun j hj ↦ by
    have h0 : j.1 ≠ 0 := by omega
    have h1 : j.1 ≠ 1 := by omega
    simp [v, h0, h1]
  have hv0_norm : ‖v j0‖ = 1 := by rw [hv0]; exact e.orthonormal.1 j0
  have hv1_norm : ‖v j1‖ = 1 := by
    rw [hv1, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real,
      inner_smul_left, inner_smul_right, e.orthonormal.2 hj01, mul_zero, mul_zero, mul_zero,
      add_zero, norm_smul, norm_smul, e.orthonormal.1 j0, e.orthonormal.1 j1, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hinner0 : ∀ j : Fin n, ⟪v j0, v j⟫ ≠ 0 := by
    intro j
    rw [hv0]
    by_cases h0 : j.1 = 0
    · have hj : j = j0 := Fin.ext h0
      rw [hj, hv0, real_inner_self_eq_norm_sq, e.orthonormal.1 j0]
      norm_num
    · by_cases h1 : j.1 = 1
      · have hj : j = j1 := Fin.ext h1
        rw [hj, hv1, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, e.orthonormal.1 j0, e.orthonormal.2 hj01]
        simpa using hcos_pos.ne'
      · have hge : 2 ≤ j.1 := by omega
        have hjne : j0 ≠ j := by intro h; have hv := congrArg Fin.val h; dsimp [j0] at hv; omega
        rw [hv_ge j hge, inner_add_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j0,
          e.orthonormal.2 hjne]
        norm_num
  let H : Fin n → Submodule ℝ E := fun j ↦ ℝ ∙ v j
  have hv_ne : ∀ j : Fin n, v j ≠ 0 := fun j h0 ↦
    hinner0 j (by rw [h0, inner_zero_right])
  have hdim : ∀ j, Module.finrank ℝ (H j) = 1 := fun j ↦ finrank_span_singleton (hv_ne j)
  have hirr : ∃ a b : Fin n, IrrationalAngleLines (H a) (H b) := by
    refine ⟨j0, j1, ?_⟩
    rw [irrationalAngleLines_def]
    refine ⟨v j0, Submodule.mem_span_singleton_self _, v j1, Submodule.mem_span_singleton_self _,
      hv0_norm, hv1_norm, ?_⟩
    have hdot : ⟪v j0, v j1⟫ = Real.cos θ := by
      rw [hv0, hv1, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, e.orthonormal.1 j0, e.orthonormal.2 hj01]
      ring
    rw [hdot, Real.arccos_cos hθ_mem.1.le (by linarith [hθ_mem.2, Real.pi_pos])]
    exact hθ_irr
  have hspan : (⨆ j : Fin n, H j) = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    have he_mem : ∀ r : Fin n, e r ∈ ⨆ j : Fin n, H j := by
      intro r
      have hv_mem : ∀ j : Fin n, v j ∈ ⨆ l : Fin n, H l := fun j ↦
        le_iSup H j (Submodule.mem_span_singleton_self (v j))
      by_cases h0 : r.1 = 0
      · have hr : r = j0 := Fin.ext h0
        rw [hr, ← hv0]
        exact hv_mem j0
      · by_cases h1 : r.1 = 1
        · have hr : r = j1 := Fin.ext h1
          rw [hr]
          have hcomb : e j1 = (Real.sin θ)⁻¹ • (v j1 - Real.cos θ • v j0) := by
            rw [hv1, hv0, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
          rw [hcomb]
          exact Submodule.smul_mem _ _
            (Submodule.sub_mem _ (hv_mem j1) (Submodule.smul_mem _ _ (hv_mem j0)))
        · have hge : 2 ≤ r.1 := by omega
          have hcomb : e r = v r - v j0 := by rw [hv_ge r hge, hv0, add_sub_cancel_left]
          rw [hcomb]
          exact Submodule.sub_mem _ (hv_mem r) (hv_mem j0)
    rw [← e.sum_repr x]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (he_mem r)
  have hpart : ¬ HasOrthogonalPartition H := by
    intro hp
    rw [hasOrthogonalPartition_def] at hp
    obtain ⟨A, hA_ne, hAc_ne, horth⟩ := hp
    by_cases hj0A : j0 ∈ A
    · obtain ⟨l, hl⟩ := hAc_ne
      exact hinner0 l (horth j0 hj0A l hl (v j0) (Submodule.mem_span_singleton_self _) (v l)
        (Submodule.mem_span_singleton_self _))
    · obtain ⟨l, hl⟩ := hA_ne
      have hj0Ac : j0 ∈ Aᶜ := Finset.mem_compl.mpr hj0A
      have hzero := horth l hl j0 hj0Ac (v l) (Submodule.mem_span_singleton_self _) (v j0)
        (Submodule.mem_span_singleton_self _)
      exact hinner0 l (by rwa [real_inner_comm] at hzero)
  exact ⟨H, hdim, hirr, hspan, hpart⟩

private theorem exists_finthm_family_le_half {n i : ℕ} (hi1 : 2 ≤ i) (hi2 : 2 * i ≤ n) :
    let k := Nat.ceil ((n : ℝ) / (i : ℝ)) + 1
    ∃ (hk : 3 ≤ k) (H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      SatisfiesFinthmConditions hi2 hk H := by
  intro k
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  have hge2 : (2 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]
    exact_mod_cast hi2
  have hceil_ge2 : 2 ≤ Nat.ceil ((n : ℝ) / (i : ℝ)) := by
    exact_mod_cast hge2.trans (Nat.le_ceil ((n : ℝ) / (i : ℝ)))
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hcover : n ≤ (k - 1) * i := by
    have h1 : (n : ℝ) / (i : ℝ) ≤ ((Nat.ceil ((n : ℝ) / (i : ℝ)) : ℕ) : ℝ) :=
      Nat.le_ceil _
    have h2 : (n : ℝ) ≤ ((Nat.ceil ((n : ℝ) / (i : ℝ)) : ℕ) : ℝ) * (i : ℝ) :=
      (div_le_iff₀ hi_pos).mp h1
    have h3 : n ≤ Nat.ceil ((n : ℝ) / (i : ℝ)) * i := by exact_mod_cast h2
    dsimp [k]
    omega
  let E := EuclideanSpace ℝ (Fin n)
  let e : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨α, hα_mono, hα_mem, hα_indep⟩ := exists_strictMono_linearIndependent_pi i
  let dFun (m : ℕ) : ℕ := min ((m - 1) * i) n
  let sFun (m : ℕ) : ℕ := min i (n - dFun m)
  let w (m : ℕ) (r : Fin i) : E :=
    if hr : r.1 < sFun m then
      e ⟨r.1, by omega⟩ + e ⟨dFun m + r.1, by dsimp [sFun, dFun] at hr ⊢; omega⟩
    else e ⟨r.1, by omega⟩
  let H : Fin k → Submodule ℝ E := fun m ↦
    if m.1 = 0 then choicePlane1 e hi2
    else if m.1 = 1 then choicePlane2 e hi2 α
    else if m.1 = 2 then choicePlane3 e hi2 α
    else Submodule.span ℝ (Set.range (w m.1))
  have hH0 : H ⟨0, by omega⟩ = choicePlane1 e hi2 := by simp [H]
  have hH1 : H ⟨1, by omega⟩ = choicePlane2 e hi2 α := by simp [H]
  have hH2 : H ⟨2, by omega⟩ = choicePlane3 e hi2 α := by simp [H]
  have hH_ge : ∀ m : Fin k, 3 ≤ m.1 → H m = Submodule.span ℝ (Set.range (w m.1)) := fun m hm ↦ by
    have h0 : m.1 ≠ 0 := by omega
    have h1 : m.1 ≠ 1 := by omega
    have h2 : m.1 ≠ 2 := by omega
    dsimp only [H]
    simp only [h0, h1, h2, ↓reduceIte]
  have hd_ge : ∀ m : ℕ, 3 ≤ m → 2 * i ≤ dFun m := by
    intro m hm
    dsimp [dFun]
    have hmul : 2 * i ≤ (m - 1) * i := Nat.mul_le_mul_right i (by omega)
    exact le_min hmul hi2
  have hinner_w : ∀ (m : ℕ), 3 ≤ m → ∀ (t r : Fin i),
      ⟪e ⟨t.1, by omega⟩, w m r⟫ = if t = r then 1 else 0 := by
    intro m hm t r
    have hdm : 2 * i ≤ dFun m := hd_ge m hm
    have htr_iff : ((⟨t.1, by omega⟩ : Fin n) = ⟨r.1, by omega⟩) ↔ t = r :=
      ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ h ▸ rfl⟩
    dsimp only [w]
    by_cases hr : r.1 < sFun m
    · simp only [hr, ↓reduceDIte]
      have hne : (⟨t.1, by omega⟩ : Fin n) ≠
          ⟨dFun m + r.1, by dsimp [sFun, dFun] at hr ⊢; omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [inner_add_right, e.orthonormal.2 hne, add_zero, orthonormal_iff_ite.mp e.orthonormal]
      simp only [htr_iff]
    · simp only [hr, ↓reduceDIte]
      rw [orthonormal_iff_ite.mp e.orthonormal]
      simp only [htr_iff]
  have hw_indep : ∀ m : ℕ, 3 ≤ m → LinearIndependent ℝ (w m) := by
    intro m hm
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have h0 : ⟪e ⟨t.1, by omega⟩, ∑ r : Fin i, c r • w m r⟫ = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    simp only [inner_smul_right, hinner_w m hm t, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have hdim : ∀ m : Fin k, Module.finrank ℝ (H m) = i := by
    intro m
    by_cases h0 : m.1 = 0
    · have hm : m = ⟨0, by omega⟩ := Fin.ext h0
      rw [hm, hH0]
      exact finrank_choicePlane1 hi2 e
    · by_cases h1 : m.1 = 1
      · have hm : m = ⟨1, by omega⟩ := Fin.ext h1
        rw [hm, hH1]
        exact finrank_choicePlane2 hi2 e α
      · by_cases h2 : m.1 = 2
        · have hm : m = ⟨2, by omega⟩ := Fin.ext h2
          rw [hm, hH2]
          exact finrank_choicePlane3 hi2 e α
        · have h3 : 3 ≤ m.1 := by omega
          rw [hH_ge m h3, finrank_span_eq_card (hw_indep m.1 h3), Fintype.card_fin]
  let basisSpan (d : ℕ) (hd : d ≤ n) : Submodule ℝ E :=
    Submodule.span ℝ (Set.range fun t : Fin d ↦ e ⟨t.1, lt_of_lt_of_le t.2 hd⟩)
  have hspan_ind : ∀ m : ℕ, 3 ≤ m → m ≤ k →
      (⨆ (l : Fin k) (_ : l.1 < m), H l) = basisSpan (dFun m) (Nat.min_le_right _ _) := by
    intro m hm hmk
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = 3 + t := ⟨m - 3, by omega⟩
    induction t with
    | zero =>
      rw [Nat.add_zero, iSup_lt_three hk H, hH0, hH1, hH2,
        choicePlane1_sup_choicePlane2_sup_choicePlane3 hi2 e α hα_mem]
      have hd3 : dFun 3 = 2 * i := by
        dsimp [dFun]
        exact min_eq_left hi2
      congr 1
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨⟨r.1, by omega⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨⟨r.1, by omega⟩, rfl⟩
    | succ t ih =>
      let m0 : ℕ := 3 + t
      have hm0_lt : m0 < k := by omega
      have hih : (⨆ (l : Fin k) (_ : l.1 < m0), H l) =
          basisSpan (dFun m0) (Nat.min_le_right _ _) := ih (by omega) (by omega)
      have hstep : (⨆ (l : Fin k) (_ : l.1 < 3 + (t + 1)), H l) =
          H ⟨m0, hm0_lt⟩ ⊔ (⨆ (l : Fin k) (_ : l.1 < m0), H l) := by
        simpa [m0, Nat.add_assoc] using iSup_lt_succ hm0_lt H
      rw [hstep, hih, hH_ge ⟨m0, hm0_lt⟩ (by dsimp [m0]; omega)]
      have hd_step : dFun (3 + (t + 1)) = dFun m0 + sFun m0 := by
        have hmul : (3 + (t + 1) - 1) * i = (m0 - 1) * i + i := by
          have h1 : 3 + (t + 1) - 1 = (m0 - 1) + 1 := by dsimp [m0]; omega
          rw [h1, Nat.add_mul, one_mul]
        dsimp only [dFun, sFun]
        rw [hmul]
        omega
      have hdm0_ge : 2 * i ≤ dFun m0 := hd_ge m0 (by dsimp [m0]; omega)
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          dsimp only [w]
          split_ifs with hr
          · exact Submodule.add_mem _
              (Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩)
              (Submodule.subset_span ⟨⟨dFun m0 + r.1, by omega⟩, rfl⟩)
          · exact Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          exact Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        dsimp only
        by_cases hr : r.1 < dFun m0
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r.1, hr⟩, rfl⟩)
        · let q : Fin i := ⟨r.1 - dFun m0, by dsimp [sFun] at hd_step; omega⟩
          have hq_lt : q.1 < sFun m0 := by dsimp [q]; omega
          have hwq : w m0 q =
              e ⟨q.1, by omega⟩ + e ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right _ _)⟩ := by
            dsimp only [w]
            simp only [hq_lt, ↓reduceDIte]
            congr 2
            exact Fin.ext (by dsimp [q]; omega)
          have hmem_w : w m0 q ∈ Submodule.span ℝ (Set.range (w m0)) ⊔
              basisSpan (dFun m0) (Nat.min_le_right _ _) :=
            Submodule.mem_sup_left (Submodule.subset_span ⟨q, rfl⟩)
          have hmem_e : e ⟨q.1, by omega⟩ ∈ Submodule.span ℝ (Set.range (w m0)) ⊔
              basisSpan (dFun m0) (Nat.min_le_right _ _) :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨⟨q.1, by omega⟩, rfl⟩)
          have hcomb : e ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right _ _)⟩ =
              w m0 q - e ⟨q.1, by omega⟩ := by
            rw [hwq, add_sub_cancel_left]
          rw [hcomb]
          exact Submodule.sub_mem _ hmem_w hmem_e
  have hspan_top : (⨆ j : Fin k, H j) = ⊤ := by
    rw [← iSup_lt_eq_iSup H, hspan_ind k hk le_rfl]
    have hdk : dFun k = n := min_eq_right hcover
    refine top_le_iff.mp fun x _ ↦ ?_
    rw [← e.sum_repr x]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩
  have hdisj : ∀ j : Fin k, 3 ≤ j.1 →
      H j ⊓ (⨆ (l : Fin k) (_ : l.1 < j.1), H l)ᗮ = ⊥ := by
    intro j hj
    rw [hspan_ind j.1 hj j.2.le, hH_ge j hj, Submodule.eq_bot_iff]
    intro x ⟨hxH, hxO⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hxH
    obtain ⟨c, rfl⟩ := hxH
    have hdm : 2 * i ≤ dFun j.1 := hd_ge j.1 hj
    have hc : ∀ t : Fin i, c t = 0 := by
      intro t
      have het : e ⟨t.1, by omega⟩ ∈ basisSpan (dFun j.1) (Nat.min_le_right _ _) :=
        Submodule.subset_span ⟨⟨t.1, by omega⟩, rfl⟩
      have h0 : ⟪e ⟨t.1, by omega⟩, ∑ r : Fin i, c r • w j.1 r⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal het hxO
      rw [inner_sum] at h0
      simp only [inner_smul_right, hinner_w j.1 hj t, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    simp [hc]
  exact ⟨hk, H, hdim, ⟨e, α, hα_mono, hα_mem, hα_indep, hH0, hH1, hH2⟩, hspan_top, hdisj⟩

private theorem exists_reflection_family_sphere {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hi2 : i + 1 ≤ n) :
    ∃ H : Fin (reflectionCount n i) → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ j, Module.finrank ℝ (H j) = i) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ sphere 0 1 → S.Nonempty → IsClosed S →
        (∀ j, (H j).reflection '' S = S) → S = sphere 0 1) := by
  by_cases h1 : i = 1
  · subst h1
    have hrc : reflectionCount n 1 = n := by rw [reflectionCount_def]; simp
    obtain ⟨H, hdim, hirr, hspan, hpart⟩ := exists_lines_family hn
    refine ⟨H ∘ Fin.cast hrc, fun j ↦ hdim _, fun S hS_sub hS_ne hS_cl hS_refl ↦ ?_⟩
    refine teo_sphericalsym_lines hn H hdim hirr hspan hpart hS_sub hS_ne hS_cl fun j ↦ ?_
    have h := hS_refl (Fin.cast hrc.symm j)
    simpa [Function.comp_def] using h
  · by_cases htop : i + 1 = n
    · have hrc : reflectionCount n i = n := by rw [reflectionCount_def]; simp [htop]
      obtain ⟨V, hdimV, hirrV, hspanV, hpartV⟩ := exists_lines_family hn
      let H0 : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun j ↦ (V j)ᗮ
      have hdim0 : ∀ j, Module.finrank ℝ (H0 j) = n - 1 := by
        intro j
        have hsum := (V j).finrank_add_finrank_orthogonal
        rw [hdimV j, finrank_euclideanSpace_fin] at hsum
        dsimp only [H0]
        omega
      refine ⟨H0 ∘ Fin.cast hrc, fun j ↦ by rw [Function.comp_apply, hdim0]; omega,
        fun S hS_sub hS_ne hS_cl hS_refl ↦ ?_⟩
      refine burchard_chambers_dranovski_prop42 hn H0 hdim0
        (by simpa [H0, Submodule.orthogonal_orthogonal] using hirrV)
        (by simpa [H0, Submodule.orthogonal_orthogonal] using hspanV)
        (by simpa [H0, Submodule.orthogonal_orthogonal] using hpartV)
        hS_sub hS_ne hS_cl fun j ↦ ?_
      have h := hS_refl (Fin.cast hrc.symm j)
      simpa [Function.comp_def] using h
    · by_cases hle : 2 * i ≤ n
      · have hrc : reflectionCount n i = Nat.ceil ((n : ℝ) / (i : ℝ)) + 1 := by
          rw [reflectionCount_def]
          simp [h1, htop, hle]
        obtain ⟨hk, H, hcond⟩ := exists_finthm_family_le_half (by omega : 2 ≤ i) hle
        refine ⟨H ∘ Fin.cast hrc, fun j ↦ hcond.1 _, fun S hS_sub hS_ne hS_cl hS_refl ↦ ?_⟩
        refine finthm_le_half (by omega : 2 ≤ i) hle hk hcond hS_sub hS_ne hS_cl fun j ↦ ?_
        have h := hS_refl (Fin.cast hrc.symm j)
        simpa [Function.comp_def] using h
      · have hrc : reflectionCount n i = Nat.ceil ((n : ℝ) / ((n - i : ℕ) : ℝ)) + 1 := by
          rw [reflectionCount_def]
          simp [h1, htop, hle]
        obtain ⟨hk, V, hcond⟩ :=
          exists_finthm_family_le_half (by omega : 2 ≤ n - i) (by omega : 2 * (n - i) ≤ n)
        let H0 : Fin (Nat.ceil ((n : ℝ) / ((n - i : ℕ) : ℝ)) + 1) →
            Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun j ↦ (V j)ᗮ
        have hdim0 : ∀ j, Module.finrank ℝ (H0 j) = i := by
          intro j
          have hsum := (V j).finrank_add_finrank_orthogonal
          rw [hcond.1 j, finrank_euclideanSpace_fin] at hsum
          dsimp only [H0]
          omega
        refine ⟨H0 ∘ Fin.cast hrc, fun j ↦ hdim0 _, fun S hS_sub hS_ne hS_cl hS_refl ↦ ?_⟩
        refine finthm_gt_half (H := H0) (not_le.mp hle) (by omega : i + 2 ≤ n) hk
          (by simpa [H0, Submodule.orthogonal_orthogonal] using hcond)
          hS_sub hS_ne hS_cl fun j ↦ ?_
        have h := hS_refl (Fin.cast hrc.symm j)
        simpa [Function.comp_def] using h

/-- For `2 ≤ n` and `1 ≤ i ≤ n - 1`, there exists a family of `reflectionCount n i` subspaces of
dimension `i` in `ℝⁿ` such that reflection invariance in every subspace of the family forces:
(1) any nonempty closed subset of the unit sphere to equal the entire unit sphere,
(2) any closed subset of `ℝⁿ` to be a union of origin-centered spheres, and
(3) any convex body with nonempty interior to be an origin-centered ball. -/
theorem cor21June {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ n) :
    ∃ H : Fin (reflectionCount n i) → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ j, Module.finrank ℝ (H j) = i) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ sphere 0 1 → S.Nonempty → IsClosed S →
        (∀ j, (H j).reflection '' S = S) → S = sphere 0 1) ∧
      (∀ F : Set (EuclideanSpace ℝ (Fin n)), IsClosed F →
        (∀ j, (H j).reflection '' F = F) → IsUnionOfOriginSpheres F) ∧
      (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
        (∀ j, (H j).reflection '' (K : Set (EuclideanSpace ℝ (Fin n))) =
          (K : Set (EuclideanSpace ℝ (Fin n)))) →
        IsOriginBall (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨H, hdim, hsphere⟩ := exists_reflection_family_sphere hn hi1 hi2
  have hclosed : ∀ F : Set (EuclideanSpace ℝ (Fin n)), IsClosed F →
      (∀ j, (H j).reflection '' F = F) → IsUnionOfOriginSpheres F := by
    intro F hF_cl hF_refl
    refine isUnionOfOriginSpheres_of_radialSlice_eq fun r _ hne ↦ ?_
    exact hsphere (radialSlice F r) (fun _ hu ↦ (mem_radialSlice_iff.mp hu).1) hne
      (isClosed_radialSlice hF_cl r) fun j ↦ radialSlice_image_of_image_eq (hF_refl j) r
  refine ⟨H, hdim, hsphere, hclosed, fun K hK_int hK_refl ↦ ?_⟩
  have hK_sp : IsUnionOfOriginSpheres (K : Set (EuclideanSpace ℝ (Fin n))) :=
    hclosed (K : Set (EuclideanSpace ℝ (Fin n))) K.isCompact.isClosed hK_refl
  exact isOriginBall_of_convexBody_of_isUnionOfOriginSpheres
    (by rw [finrank_euclideanSpace_fin]; omega) K hK_int hK_sp

end ReflectionCountAndCor

end Papers.arxiv_2202_04004
