module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v1),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_08688.RationalStackBuild

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Archimedean Valuation Filtration and Layer Bases Along Ultrafilters

This module develops the Archimedean asymptotic comparison relations (`archLt`, `archLe`) along an
ultrafilter $p$ on $\mathbb{N}$ and proves the Archimedean layer decomposition theorem
(`exists_archimedean_layers`), together with non-constant pivot elimination
(`exists_nonconstPivot_decomposition`) and moving-pivot decomposition
(`exists_movingPivot_decomposition`, `exists_eventually_const_coord_set`) for finite-dimensional
subspaces of $(\mathbb{Q}^{(\kappa)})^\mathbb{N}$.

## Main declarations

- `Papers.arxiv_2210_08688.archLt`, `Papers.arxiv_2210_08688.archLe`: asymptotic dominance and
  comparability preorders on real sequences along an ultrafilter $p$.
- `Papers.arxiv_2210_08688.archLe_total_or_lt`, `Papers.arxiv_2210_08688.archLe_refl`,
  `Papers.arxiv_2210_08688.archLe_trans`: totality and preorder properties on sequences nonzero
  modulo $p$.
- `Papers.arxiv_2210_08688.exists_archimedean_layers`: ordered Archimedean layer basis
  decomposition of a finite-dimensional subspace $U \le (\mathbb{Q}^{(\kappa)})^\mathbb{N}$,
  preserving an optional prescribed nonzero vector as the distinguished pivot element of its unique
  Archimedean layer.
- `Papers.arxiv_2210_08688.IndepFromConstChi`,
  `Papers.arxiv_2210_08688.exists_nonconstPivot_decomposition`: rank-nullity elimination of
  coordinates with non-constant ultralimits, adjoining $\chi_{\nu_i}$ at each constant pivot
  coordinate $\nu_i$.
- `Papers.arxiv_2210_08688.exists_eventually_const_coord_set`,
  `Papers.arxiv_2210_08688.exists_movingPivot_decomposition`: selective-ultrafilter
  diagonalization extracting pairwise distinct moving pivot sequences $\zeta_i(n)$ and uniform
  eventual-constancy sets.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 3:
  - Proposition, Archimedean layer filtration, non-constant coordinate
    elimination, and moving-pivot extraction for rational stacks ->
    `Papers.arxiv_2210_08688.archLt`,
    `Papers.arxiv_2210_08688.archLe`,
    `Papers.arxiv_2210_08688.exists_archimedean_layers`,
    `Papers.arxiv_2210_08688.IndepFromConstChi`,
    `Papers.arxiv_2210_08688.exists_nonconstPivot_decomposition`,
    `Papers.arxiv_2210_08688.exists_eventually_const_coord_set`,
    `Papers.arxiv_2210_08688.exists_movingPivot_decomposition`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08688

section ArchimedeanPreorder

/-- A real sequence `x : ℕ → ℝ` is asymptotically dominated by `y : ℕ → ℝ` along an ultrafilter `p`
when `{n | y n = 0} ∉ p` and `n ↦ x n / y n` converges along `p` to `0`. -/
@[expose]
def archLt (p : Ultrafilter ℕ) (x y : ℕ → ℝ) : Prop :=
  {n : ℕ | y n = 0} ∉ p ∧
    Filter.Tendsto (fun n : ℕ ↦ x n / y n) (p : Filter ℕ) (nhds 0)

lemma archLt_def (p : Ultrafilter ℕ) (x y : ℕ → ℝ) :
    archLt p x y =
      ({n : ℕ | y n = 0} ∉ p ∧
        Filter.Tendsto (fun n : ℕ ↦ x n / y n) (p : Filter ℕ) (nhds 0)) := rfl

@[simp]
lemma archLt_iff {p : Ultrafilter ℕ} {x y : ℕ → ℝ} :
    archLt p x y ↔
      {n : ℕ | y n = 0} ∉ p ∧
        Filter.Tendsto (fun n : ℕ ↦ x n / y n) (p : Filter ℕ) (nhds 0) := Iff.rfl

/-- A real sequence `x : ℕ → ℝ` is at most comparable in magnitude to `y : ℕ → ℝ` along an
ultrafilter `p` when `{n | y n = 0} ∉ p` and `n ↦ x n / y n` converges along `p` to a real limit.
-/
@[expose]
def archLe (p : Ultrafilter ℕ) (x y : ℕ → ℝ) : Prop :=
  {n : ℕ | y n = 0} ∉ p ∧
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ x n / y n) (p : Filter ℕ) (nhds L)

lemma archLe_def (p : Ultrafilter ℕ) (x y : ℕ → ℝ) :
    archLe p x y =
      ({n : ℕ | y n = 0} ∉ p ∧
        ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ x n / y n) (p : Filter ℕ) (nhds L)) := rfl

@[simp]
lemma archLe_iff {p : Ultrafilter ℕ} {x y : ℕ → ℝ} :
    archLe p x y ↔
      {n : ℕ | y n = 0} ∉ p ∧
        ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ x n / y n) (p : Filter ℕ) (nhds L) := Iff.rfl

/-- Any two real sequences nonzero modulo `p` are comparable under `archLe` and `archLt`. -/
theorem archLe_total_or_lt (p : Ultrafilter ℕ) {x y : ℕ → ℝ}
    (hx : {n : ℕ | x n = 0} ∉ p) (hy : {n : ℕ | y n = 0} ∉ p) :
    archLe p x y ∨ archLt p y x := by
  rcases ultrafilter_tendsto_real_trichotomy p (fun n ↦ x n / y n) with htop | hbot | ⟨L, hL⟩
  · right
    refine ⟨hx, ?_⟩
    have hy0 : {n : ℕ | y n ≠ 0} ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hy
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (x n / y n)⁻¹) (p : Filter ℕ) (nhds 0) :=
      tendsto_inv_atTop_zero.comp htop
    refine hinv.congr' ?_
    filter_upwards [hy0] with n _
    simp [inv_div]
  · right
    refine ⟨hx, ?_⟩
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (x n / y n)⁻¹) (p : Filter ℕ) (nhds 0) :=
      tendsto_inv_atBot_zero.comp hbot
    refine hinv.congr' ?_
    filter_upwards with n
    simp [inv_div]
  · exact Or.inl ⟨hy, L, hL⟩

/-- Reflexivity of `archLe` on sequences nonzero modulo `p`. -/
theorem archLe_refl (p : Ultrafilter ℕ) {x : ℕ → ℝ} (hx : {n : ℕ | x n = 0} ∉ p) :
    archLe p x x := by
  refine ⟨hx, 1, ?_⟩
  have hx0 : {n : ℕ | x n ≠ 0} ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx0] with n hxn
  exact (div_self hxn).symm

/-- Transitivity of `archLe`. -/
theorem archLe_trans (p : Ultrafilter ℕ) {x y z : ℕ → ℝ}
    (hxy : archLe p x y) (hyz : archLe p y z) : archLe p x z := by
  rcases hxy with ⟨hy, L₁, hL₁⟩; rcases hyz with ⟨hz, L₂, hL₂⟩
  refine ⟨hz, L₁ * L₂, (hL₁.mul hL₂).congr' ?_⟩
  filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr hy] with n hyn
  have h1 : y n ≠ 0 := hyn
  field_simp

private lemma archLt_of_archLt_archLe (p : Ultrafilter ℕ) {x y z : ℕ → ℝ}
    (hxy : archLt p x y) (hyz : archLe p y z) : archLt p x z := by
  rcases hxy with ⟨hy, hL₁⟩; rcases hyz with ⟨hz, L₂, hL₂⟩
  refine ⟨hz, ?_⟩
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (x n / y n) * (y n / z n)) (p : Filter ℕ)
      (nhds (0 * L₂)) := hL₁.mul hL₂
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr hy] with n hyn
  have h1 : y n ≠ 0 := hyn
  field_simp

private lemma archLe_not_archLt_symm (p : Ultrafilter ℕ) {x y : ℕ → ℝ}
    (hxy : archLe p x y) (hyx : archLt p y x) : False := by
  rcases hxy with ⟨hy, L, hL⟩; rcases hyx with ⟨hx, h0⟩
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (x n / y n) * (y n / x n)) (p : Filter ℕ)
      (nhds (L * 0)) := hL.mul h0
  rw [mul_zero] at hmul
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (x n / y n) * (y n / x n)) (p : Filter ℕ) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr hx,
      Ultrafilter.compl_mem_iff_notMem.mpr hy] with n hxn hyn
    have h1 : x n ≠ 0 := hxn
    have h2 : y n ≠ 0 := hyn
    field_simp
  exact zero_ne_one (tendsto_nhds_unique hmul h1)

end ArchimedeanPreorder

section ArchimedeanFiltration

variable {κ : Type*}

private lemma ev_nz_of_ker_bot {p : Ultrafilter ℕ}
    {U : Submodule ℚ (ℕ → (κ →₀ ℚ))} {ζ : ℕ → κ}
    (hU_ker : U ⊓ LinearMap.ker (evalCoordUltrapowerLM p ζ) = ⊥)
    {u : ℕ → (κ →₀ ℚ)} (hu : u ∈ U) (hne : u ≠ 0) :
    {n : ℕ | (u n (ζ n) : ℝ) = 0} ∉ p := fun h0 ↦ by
  have hq0 : {n : ℕ | u n (ζ n) = 0} ∈ p :=
    Filter.mem_of_superset h0 fun _ hn ↦ Rat.cast_eq_zero.mp hn
  have hmem : u ∈ U ⊓ LinearMap.ker (evalCoordUltrapowerLM p ζ) :=
    ⟨hu, mem_ker_evalCoordUltrapowerLM_iff.mpr hq0⟩
  rw [hU_ker] at hmem
  exact hne hmem

private lemma linearIndependent_of_archLt_chain {p : Ultrafilter ℕ}
    {U : Submodule ℚ (ℕ → (κ →₀ ℚ))} {ζ : ℕ → κ}
    (hU_ker : U ⊓ LinearMap.ker (evalCoordUltrapowerLM p ζ) = ⊥)
    {k : ℕ} (r : Fin k → ℕ → (κ →₀ ℚ))
    (hr_mem : ∀ i, r i ∈ U ∧ r i ≠ 0)
    (hlt : ∀ (i j : Fin k), i.1 < j.1 →
      archLt p (fun n ↦ (r j n (ζ n) : ℝ)) (fun n ↦ (r i n (ζ n) : ℝ))) :
    LinearIndependent ℚ r := by
  classical
  let ev : (ℕ → (κ →₀ ℚ)) → (ℕ → ℝ) := fun u n ↦ (u n (ζ n) : ℝ)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  let j₀ : Fin k := S.min' hS
  have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hsum_eq : ∑ j ∈ S, c j • r j = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hc0 : c j = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [hc0]
  have hzero_ev : ∀ n : ℕ, ∑ j ∈ S, (c j : ℝ) * ev (r j) n = 0 := fun n ↦ by
    have h1 : (∑ j ∈ S, c j • r j) n (ζ n) = 0 := by rw [hsum_eq]; simp
    have h2 : (∑ j ∈ S, c j • r j) n (ζ n) = ∑ j ∈ S, c j * r j n (ζ n) := by
      rw [Finset.sum_apply]
      change (Finsupp.applyAddHom (ζ n)) (∑ j ∈ S, c j • r j n) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.smul_apply]
    rw [h2] at h1
    simpa [ev] using congrArg (Rat.cast (K := ℝ)) h1
  have hj₀_nz_mem : {n : ℕ | ev (r j₀) n ≠ 0} ∈ p :=
    Ultrafilter.compl_mem_iff_notMem.mpr
      (ev_nz_of_ker_bot hU_ker (hr_mem j₀).1 (hr_mem j₀).2)
  have hdiv_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ∑ j ∈ S, (c j : ℝ) * (ev (r j) n / ev (r j₀) n))
      (p : Filter ℕ) (nhds (c j₀ : ℝ)) := by
    have hterm : ∀ j ∈ S, Filter.Tendsto
        (fun n : ℕ ↦ (c j : ℝ) * (ev (r j) n / ev (r j₀) n))
        (p : Filter ℕ) (nhds (if j = j₀ then (c j₀ : ℝ) else 0)) := fun j hj ↦ by
      by_cases hj_eq : j = j₀
      · subst hj_eq; simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hj₀_nz_mem] with n hne; rw [div_self hne, mul_one]
      · simp only [hj_eq, ↓reduceIte]
        have hj_gt : j₀.1 < j.1 :=
          lt_of_le_of_ne (Finset.min'_le S j hj) (fun hEq ↦ hj_eq (Fin.ext hEq).symm)
        simpa using tendsto_const_nhds.mul (hlt j₀ j hj_gt).2
    have hsum_t : ∀ t : Finset (Fin k), t ⊆ S →
        Filter.Tendsto (fun n ↦ ∑ j ∈ t, (c j : ℝ) * (ev (r j) n / ev (r j₀) n))
          (p : Filter ℕ) (nhds (∑ j ∈ t, if j = j₀ then (c j₀ : ℝ) else 0)) := fun t ht ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        simpa only [Finset.sum_insert ha] using
          (hterm a (ht (Finset.mem_insert_self a t))).add
            (ih fun x hx ↦ ht (Finset.mem_insert_of_mem hx))
    have hres := hsum_t S Finset.Subset.rfl
    rw [Finset.sum_ite_eq'] at hres
    rwa [ite_eq_left (Finset.min'_mem S hS)] at hres
  have hdiv_zero : Filter.Tendsto
      (fun n : ℕ ↦ ∑ j ∈ S, (c j : ℝ) * (ev (r j) n / ev (r j₀) n))
      (p : Filter ℕ) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hj₀_nz_mem] with n _
    have hsum_eq' : ∑ j ∈ S, (c j : ℝ) * (ev (r j) n / ev (r j₀) n) =
        (∑ j ∈ S, (c j : ℝ) * ev (r j) n) / ev (r j₀) n := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq', hzero_ev n, zero_div]
  exact hcj₀ (Rat.cast_eq_zero.mp (tendsto_nhds_unique hdiv_tendsto hdiv_zero))

private lemma exists_archLe_max_in_submodule {p : Ultrafilter ℕ}
    {U : Submodule ℚ (ℕ → (κ →₀ ℚ))} [FiniteDimensional ℚ U] {ζ : ℕ → κ}
    (hU_ker : U ⊓ LinearMap.ker (evalCoordUltrapowerLM p ζ) = ⊥)
    (M : Submodule ℚ (ℕ → (κ →₀ ℚ))) (hMU : M ≤ U) (hM_ne : M ≠ ⊥) :
    ∃ w ∈ M, w ≠ 0 ∧ ∀ v ∈ M, v ≠ 0 →
      archLe p (fun n ↦ (v n (ζ n) : ℝ)) (fun n ↦ (w n (ζ n) : ℝ)) := by
  let ev : (ℕ → (κ →₀ ℚ)) → (ℕ → ℝ) := fun u n ↦ (u n (ζ n) : ℝ)
  by_contra hno
  push Not at hno
  have hstep : ∀ w : ℕ → (κ →₀ ℚ), w ∈ M ∧ w ≠ 0 →
      ∃ v : ℕ → (κ →₀ ℚ), (v ∈ M ∧ v ≠ 0) ∧ archLt p (ev w) (ev v) := by
    intro w ⟨hwM, hwne⟩
    obtain ⟨v, hvM, hvne, hnotLe⟩ := hno w hwM hwne
    rcases archLe_total_or_lt p (ev_nz_of_ker_bot hU_ker (hMU hvM) hvne)
        (ev_nz_of_ker_bot hU_ker (hMU hwM) hwne) with hle | hlt
    · exact absurd hle hnotLe
    · exact ⟨v, ⟨hvM, hvne⟩, hlt⟩
  obtain ⟨w₀, hw₀M, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
  let chain : ℕ → {w : ℕ → (κ →₀ ℚ) // w ∈ M ∧ w ≠ 0} :=
    Nat.rec ⟨w₀, hw₀M, hw₀ne⟩ fun _ cur ↦
      ⟨(hstep cur.1 cur.2).choose, (hstep cur.1 cur.2).choose_spec.1⟩
  have hchain_lt : ∀ k : ℕ, archLt p (ev (chain k).1) (ev (chain (k + 1)).1) := fun k ↦
    (hstep (chain k).1 (chain k).2).choose_spec.2
  have hchain_lt_all : ∀ a b : ℕ, a < b → archLt p (ev (chain a).1) (ev (chain b).1) := by
    intro a b hab
    induction b with
    | zero => exact absurd hab (Nat.not_lt_zero a)
    | succ d ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · exact archLt_of_archLt_archLe p (ih hlt) ⟨(hchain_lt d).1, 0, (hchain_lt d).2⟩
      · exact hchain_lt a
  let d := Module.finrank ℚ U + 1
  let r : Fin d → ℕ → (κ →₀ ℚ) := fun i ↦ (chain (d - 1 - i.1)).1
  have hr_mem : ∀ i : Fin d, r i ∈ U ∧ r i ≠ 0 := fun i ↦
    ⟨hMU (chain (d - 1 - i.1)).2.1, (chain (d - 1 - i.1)).2.2⟩
  have hr_lt : ∀ i j : Fin d, i.1 < j.1 → archLt p (ev (r j)) (ev (r i)) := fun i j hij ↦
    hchain_lt_all (d - 1 - j.1) (d - 1 - i.1) (by omega)
  have hr_li := linearIndependent_of_archLt_chain hU_ker r hr_mem hr_lt
  have hr_li_U : LinearIndependent ℚ (fun i : Fin d ↦ (⟨r i, (hr_mem i).1⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ k : Fin d, c k • r k = 0 := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
    exact (Fintype.linearIndependent_iff.mp hr_li) c hc' i
  have hcard := hr_li_U.fintype_card_le_finrank
  simp only [Fintype.card_fin, d] at hcard
  omega

private lemma exists_compl_containing_vector {M : Type*} [AddCommGroup M] [Module ℚ M]
    {w : M} {N : Submodule ℚ M} (hw : w ∉ N) :
    ∃ K : Submodule ℚ M, w ∈ K ∧ IsCompl K N := by
  let w_span : Submodule ℚ M := Submodule.span ℚ {w}
  have hw_disj : Disjoint w_span N := by
    rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    rcases Submodule.mem_span_singleton.mp hx₁ with ⟨q, rfl⟩
    by_cases hq : q = 0
    · simp [hq]
    · exact absurd ((Submodule.smul_mem_iff N hq).mp hx₂) hw
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (w_span ⊔ N)
  refine ⟨w_span ⊔ C₀, Submodule.mem_sup_left (Submodule.mem_span_singleton_self w), ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxK hxN
    rcases Submodule.mem_sup.mp hxK with ⟨a, ha, c, hc, rfl⟩
    have hc_sp : c ∈ w_span ⊔ N := by
      rw [show c = (a + c) - a by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hxN) (Submodule.mem_sup_left ha)
    have hc0 : c = 0 := hC₀.disjoint.le_bot ⟨hc_sp, hc⟩
    rw [hc0, add_zero] at hxN ⊢
    exact hw_disj.le_bot ⟨ha, hxN⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx_top : x ∈ (⊤ : Submodule ℚ M) := Submodule.mem_top
    rw [← hC₀.sup_eq_top] at hx_top
    rcases Submodule.mem_sup.mp hx_top with ⟨ab, hab, c, hc, rfl⟩
    rcases Submodule.mem_sup.mp hab with ⟨a, ha, b, hb, rfl⟩
    rw [show (a + b) + c = (a + c) + b by abel]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ha hc) hb

private lemma exists_finset_basis_containing {V : Type*} [AddCommGroup V] [Module ℚ V]
    {M : Submodule ℚ V} (K : Submodule ℚ M) [FiniteDimensional ℚ K]
    {w_star : V} (hw_M : w_star ∈ M) (hw_ne : w_star ≠ 0) (hw_K : (⟨w_star, hw_M⟩ : M) ∈ K) :
    ∃ L₀ : Finset V,
      w_star ∈ L₀ ∧
      (∀ u ∈ L₀, ∃ hu : u ∈ M, (⟨u, hu⟩ : M) ∈ K) ∧
      LinearIndependent ℚ (fun x : L₀ ↦ x.1) ∧
      Submodule.span ℚ (L₀ : Set V) = K.map M.subtype := by
  classical
  let wK : K := ⟨⟨w_star, hw_M⟩, hw_K⟩
  have hwK_ne : wK ≠ 0 := fun h0 ↦ hw_ne (congrArg (fun z : K ↦ z.1.1) h0)
  let w_span_K : Submodule ℚ K := Submodule.span ℚ {wK}
  obtain ⟨K_rest, hK_rest⟩ := Submodule.exists_isCompl w_span_K
  have _ : FiniteDimensional ℚ K_rest := FiniteDimensional.finiteDimensional_submodule K_rest
  let bK := Module.finBasis ℚ K_rest
  let eK : Option (Fin (Module.finrank ℚ K_rest)) → K := Option.elim' wK (fun t ↦ (bK t).1)
  have heK_li : LinearIndependent ℚ eK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_split : c none • wK + ∑ t, c (some t) • (bK t).1 = 0 := by
      simpa [eK, Fintype.sum_option] using hc
    have h0_none : c none • wK = 0 := by
      have hneg : c none • wK = -(∑ t, c (some t) • (bK t).1) :=
        eq_neg_of_add_eq_zero_left hc_split
      have hsum_mem : ∑ t, c (some t) • (bK t).1 ∈ K_rest :=
        Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (bK t).2
      exact hK_rest.disjoint.le_bot
        ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
          hneg ▸ Submodule.neg_mem _ hsum_mem⟩
    have h0_sum : ∑ t, c (some t) • (bK t).1 = 0 := by
      rw [h0_none, zero_add] at hc_split; exact hc_split
    have hc_some : ∀ t, c (some t) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent _
        (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using h0_sum))
    rintro (_ | t)
    · exact (smul_eq_zero.mp h0_none).resolve_right hwK_ne
    · exact hc_some t
  have heK_span : Submodule.span ℚ (Set.range eK) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_top : x ∈ w_span_K ⊔ K_rest := by rw [hK_rest.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx_top with ⟨a, ha, b, hb, rfl⟩
    rcases Submodule.mem_span_singleton.mp ha with ⟨q, rfl⟩
    have hb_rep : (⟨b, hb⟩ : K_rest) = ∑ t, bK.repr ⟨b, hb⟩ t • bK t :=
      (bK.sum_repr ⟨b, hb⟩).symm
    have hb_val : b = ∑ t, bK.repr ⟨b, hb⟩ t • (bK t).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hb_rep
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)) ?_
    rw [hb_val]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨some t, rfl⟩)
  let L₀ : Finset V := Finset.univ.image fun a ↦ (eK a).1.1
  have hL₀_li : LinearIndependent ℚ (fun x : L₀ ↦ x.1) := by
    let f_inj : Option (Fin (Module.finrank ℚ K_rest)) → V := fun a ↦ (eK a).1.1
    have hf_li : LinearIndependent ℚ f_inj := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      exact Fintype.linearIndependent_iff.mp heK_li c
        (Subtype.ext (Subtype.ext (by
          simpa [f_inj, Submodule.coe_sum, Submodule.coe_smul] using hc)))
    have hli_range := hf_li.linearIndepOn_id
    have hrange : Set.range f_inj = (L₀ : Set V) := by ext u; simp [L₀, f_inj]
    rw [hrange] at hli_range
    exact hli_range.linearIndependent
  have hL₀_inK : ∀ u ∈ L₀, ∃ hu : u ∈ M, (⟨u, hu⟩ : M) ∈ K := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩; exact ⟨(eK a).1.2, (eK a).2⟩
  refine ⟨L₀, Finset.mem_image.mpr ⟨none, Finset.mem_univ none, rfl⟩, hL₀_inK, hL₀_li, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]; intro u hu
    rcases hL₀_inK u hu with ⟨huM, huK⟩; exact ⟨⟨u, huM⟩, huK, rfl⟩
  · rintro x ⟨y, hyK, rfl⟩
    have hy_top : (⟨y, hyK⟩ : K) ∈ Submodule.span ℚ (Set.range eK) := by
      rw [heK_span]; exact Submodule.mem_top
    rcases Submodule.mem_span_set.mp hy_top with ⟨c, hc, hcsum⟩
    have hsum_val : y.1 = ∑ z ∈ c.support, c z • z.1.1 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        Submodule.coe_smul] using (congrArg (fun k : K ↦ k.1.1) hcsum).symm
    change y.1 ∈ Submodule.span ℚ (L₀ : Set V)
    rw [hsum_val]
    refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rcases hc hz with ⟨a, rfl⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩

private lemma exists_archimedean_top_layer {p : Ultrafilter ℕ}
    {U : Submodule ℚ (ℕ → (κ →₀ ℚ))} [FiniteDimensional ℚ U] {ζ : ℕ → κ}
    (hU_ker : U ⊓ LinearMap.ker (evalCoordUltrapowerLM p ζ) = ⊥)
    {pref : Option (ℕ → (κ →₀ ℚ))} (hpref : ∀ x, pref = some x → x ∈ U ∧ x ≠ 0)
    (M : Submodule ℚ (ℕ → (κ →₀ ℚ))) (hMU : M ≤ U) (hM_ne : M ≠ ⊥) :
    ∃ (L₀ : Finset (ℕ → (κ →₀ ℚ))) (w_star : ℕ → (κ →₀ ℚ)) (θ₀ : L₀ → ℝ)
      (M' : Submodule ℚ (ℕ → (κ →₀ ℚ))),
      w_star ∈ L₀ ∧
      (∀ u ∈ L₀, u ∈ M) ∧
      LinearIndependent ℚ (fun x : L₀ ↦ x.1) ∧
      LinearIndependent ℚ θ₀ ∧
      (∀ u : L₀, Filter.Tendsto (fun n : ℕ ↦ (u.1 n (ζ n) : ℝ) / (w_star n (ζ n) : ℝ))
        (p : Filter ℕ) (nhds (θ₀ u))) ∧
      M' < M ∧
      Submodule.span ℚ (L₀ : Set (ℕ → (κ →₀ ℚ))) ⊔ M' = M ∧
      Disjoint (Submodule.span ℚ (L₀ : Set (ℕ → (κ →₀ ℚ)))) M' ∧
      (∀ x, pref = some x → x ∈ M → x ∉ M' → w_star = x) ∧
      (∀ u ∈ M', ∀ u' ∈ L₀,
        Filter.Tendsto (fun n : ℕ ↦ (u n (ζ n) : ℝ) / (u' n (ζ n) : ℝ))
          (p : Filter ℕ) (nhds 0)) := by
  classical
  let ev : (ℕ → (κ →₀ ℚ)) → (ℕ → ℝ) := fun u n ↦ (u n (ζ n) : ℝ)
  have _ : FiniteDimensional ℚ M := Submodule.finiteDimensional_of_le hMU
  obtain ⟨w₀, hw₀M, hw₀ne, hw₀_max⟩ := exists_archLe_max_in_submodule hU_ker M hMU hM_ne
  let w_star : ℕ → (κ →₀ ℚ) :=
    if h : ∃ x, pref = some x ∧ x ∈ M ∧ archLe p (ev w₀) (ev x) then h.choose else w₀
  have hw_star_mem : w_star ∈ M := by
    by_cases h : ∃ x, pref = some x ∧ x ∈ M ∧ archLe p (ev w₀) (ev x)
    · simp only [w_star, dite_eq_left h]; exact h.choose_spec.2.1
    · simp only [w_star, dite_eq_right h]; exact hw₀M
  have hw_star_ne : w_star ≠ 0 := by
    by_cases h : ∃ x, pref = some x ∧ x ∈ M ∧ archLe p (ev w₀) (ev x)
    · simp only [w_star, dite_eq_left h]; exact (hpref h.choose h.choose_spec.1).2
    · simp only [w_star, dite_eq_right h]; exact hw₀ne
  have hw_star_max : ∀ v ∈ M, v ≠ 0 → archLe p (ev v) (ev w_star) := fun v hv hvne ↦ by
    by_cases h : ∃ x, pref = some x ∧ x ∈ M ∧ archLe p (ev w₀) (ev x)
    · simp only [w_star, dite_eq_left h]
      exact archLe_trans p (hw₀_max v hv hvne) h.choose_spec.2.2
    · simp only [w_star, dite_eq_right h]; exact hw₀_max v hv hvne
  have hw_star_nz : {n : ℕ | ev w_star n = 0} ∉ p :=
    ev_nz_of_ker_bot hU_ker (hMU hw_star_mem) hw_star_ne
  have hlim_ex : ∀ v : M, ∃ L : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ ev v.1 n / ev w_star n) (p : Filter ℕ) (nhds L) := fun v ↦
    if hv : v.1 = 0 then ⟨0, tendsto_const_nhds.congr fun _ ↦ by simp [ev, hv]⟩
    else (hw_star_max v.1 v.2 hv).2
  let φ : M →ₗ[ℚ] ℝ :=
    { toFun := fun v ↦ (p : Filter ℕ).limUnder (fun n : ℕ ↦ ev v.1 n / ev w_star n)
      map_add' := fun u v ↦ by
        obtain ⟨Lu, hLu⟩ := hlim_ex u; obtain ⟨Lv, hLv⟩ := hlim_ex v
        have hadd : Filter.Tendsto (fun n : ℕ ↦ ev (u + v).1 n / ev w_star n)
            (p : Filter ℕ) (nhds (Lu + Lv)) :=
          (hLu.add hLv).congr fun n ↦ by
            change (ev u.1 n / ev w_star n + ev v.1 n / ev w_star n) =
              ((u.1 n (ζ n) + v.1 n (ζ n) : ℚ) : ℝ) / ev w_star n
            simp only [ev, Rat.cast_add, add_div]
        rw [hLu.limUnder_eq, hLv.limUnder_eq, hadd.limUnder_eq]
      map_smul' := fun q v ↦ by
        obtain ⟨Lv, hLv⟩ := hlim_ex v
        have hsmul : Filter.Tendsto (fun n : ℕ ↦ ev (q • v).1 n / ev w_star n)
            (p : Filter ℕ) (nhds ((q : ℝ) * Lv)) :=
          (tendsto_const_nhds.mul hLv).congr fun n ↦ by
            change ((q : ℝ) * (ev v.1 n / ev w_star n)) =
              ((q * v.1 n (ζ n) : ℚ) : ℝ) / ev w_star n
            simp only [ev, Rat.cast_mul]; ring
        rw [hLv.limUnder_eq, hsmul.limUnder_eq]; rfl }
  have hφ_spec : ∀ v : M,
      Filter.Tendsto (fun n : ℕ ↦ ev v.1 n / ev w_star n) (p : Filter ℕ) (nhds (φ v)) := fun v ↦ by
    obtain ⟨L, hL⟩ := hlim_ex v
    have heq : φ v = L := hL.limUnder_eq
    exact heq ▸ hL
  have hw_not_ker : (⟨w_star, hw_star_mem⟩ : M) ∉ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]
    have hw_nz_mem := Ultrafilter.compl_mem_iff_notMem.mpr hw_star_nz
    have h1 : Filter.Tendsto (fun n ↦ ev w_star n / ev w_star n) (p : Filter ℕ) (nhds 1) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [hw_nz_mem] with _ hne; exact (div_self hne).symm)
    rw [tendsto_nhds_unique (hφ_spec ⟨w_star, hw_star_mem⟩) h1]
    exact one_ne_zero
  obtain ⟨K, hw_inK, hK_compl⟩ := exists_compl_containing_vector hw_not_ker
  have _ : FiniteDimensional ℚ K := FiniteDimensional.finiteDimensional_submodule K
  obtain ⟨L₀, hw_inL₀, hL₀_inK, hL₀_li, hL₀_span⟩ :=
    exists_finset_basis_containing K hw_star_mem hw_star_ne hw_inK
  have hL₀_sub : ∀ u ∈ L₀, u ∈ M := fun u hu ↦ (hL₀_inK u hu).1
  let θ₀ : L₀ → ℝ := fun u ↦ φ ⟨u.1, hL₀_sub u.1 u.2⟩
  have hθ₀_li : LinearIndependent ℚ θ₀ := by
    rw [Fintype.linearIndependent_iff]; intro c hc u
    let s : M := ∑ x : L₀, c x • ⟨x.1, hL₀_sub x.1 x.2⟩
    have hsK : s ∈ K := Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (hL₀_inK x.1 x.2).2
    have hs_ker : s ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sum]
      simpa only [map_smul] using hc
    have hs0 : s = 0 := hK_compl.disjoint.le_bot ⟨hsK, hs_ker⟩
    have hs_val : ∑ x : L₀, c x • x.1 = 0 := by
      simpa [s, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hs0
    exact Fintype.linearIndependent_iff.mp hL₀_li c hs_val u
  let M' : Submodule ℚ (ℕ → (κ →₀ ℚ)) := (LinearMap.ker φ).map M.subtype
  have hM'_lt : M' < M := lt_of_le_of_ne (Submodule.map_subtype_le M _) fun hEq ↦ by
    rcases Submodule.mem_map.mp (hEq ▸ hw_star_mem) with ⟨⟨y, hyM⟩, hyker, hy_eq⟩
    have hyeq : (⟨y, hyM⟩ : M) = ⟨w_star, hw_star_mem⟩ := Subtype.ext hy_eq
    exact hw_not_ker (hyeq ▸ hyker)
  have hM_sup_eq : Submodule.span ℚ (L₀ : Set _) ⊔ M' = M := by
    rw [hL₀_span]
    apply le_antisymm (sup_le (Submodule.map_subtype_le M K) (Submodule.map_subtype_le M _))
    intro x hxM
    have hx_top : (⟨x, hxM⟩ : M) ∈ K ⊔ LinearMap.ker φ := by
      rw [hK_compl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx_top with ⟨a, haK, b, hbker, hab⟩
    have hxeq : a.1 + b.1 = x := congrArg Subtype.val hab
    rw [← hxeq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem haK) (Submodule.mem_map_of_mem hbker)
  have hM_disj_eq : Disjoint (Submodule.span ℚ (L₀ : Set _)) M' := by
    rw [hL₀_span, Submodule.disjoint_def]; intro x hxK hxM'
    rcases Submodule.mem_map.mp hxK with ⟨a, haK, rfl⟩
    rcases Submodule.mem_map.mp hxM' with ⟨b, hbker, hab⟩
    exact congrArg Subtype.val (hK_compl.disjoint.le_bot ⟨haK, Subtype.ext hab ▸ hbker⟩)
  refine ⟨L₀, w_star, θ₀, M', hw_inL₀, hL₀_sub, hL₀_li, hθ₀_li,
    fun u ↦ hφ_spec ⟨u.1, hL₀_sub u.1 u.2⟩, hM'_lt, hM_sup_eq, hM_disj_eq, ?_, ?_⟩
  · intro x hxpref hxM hxM'
    have harch : archLe p (ev w₀) (ev x) := by
      rcases archLe_total_or_lt p (ev_nz_of_ker_bot hU_ker (hMU hw₀M) hw₀ne)
          (ev_nz_of_ker_bot hU_ker (hMU hxM) (hpref x hxpref).2) with hle | hlt
      · exact hle
      · exfalso
        have hw_eq : w_star = w₀ := by
          by_cases h : ∃ y, pref = some y ∧ y ∈ M ∧ archLe p (ev w₀) (ev y)
          · exfalso
            have hyx : h.choose = x := Option.some.inj (h.choose_spec.1.symm.trans hxpref)
            exact archLe_not_archLt_symm p (hyx ▸ h.choose_spec.2.2) hlt
          · simp only [w_star, dite_eq_right h]
        have hker : (⟨x, hxM⟩ : M) ∈ LinearMap.ker φ := by
          rw [LinearMap.mem_ker]
          exact tendsto_nhds_unique (hφ_spec ⟨x, hxM⟩) (hw_eq.symm ▸ hlt.2)
        exact hxM' (Submodule.mem_map_of_mem hker)
    have hex : ∃ x_1, pref = some x_1 ∧ x_1 ∈ M ∧ archLe p (ev w₀) (ev x_1) :=
      ⟨x, hxpref, hxM, harch⟩
    simp only [w_star, dite_eq_left hex]
    exact (Option.some.inj (hxpref.symm.trans hex.choose_spec.1)).symm
  · intro u hu u' hu'
    rcases Submodule.mem_map.mp hu with ⟨⟨y, hyM⟩, hyker, rfl⟩
    have hu_lt_wstar : archLt p (ev y) (ev w_star) :=
      ⟨hw_star_nz, LinearMap.mem_ker.mp hyker ▸ hφ_spec ⟨y, hyM⟩⟩
    have hu'_ne : u' ≠ 0 := hL₀_li.ne_zero ⟨u', hu'⟩
    have hu'_not_ker : (⟨u', hL₀_sub u' hu'⟩ : M) ∉ LinearMap.ker φ := fun hker ↦
      hu'_ne (hM_disj_eq.le_bot
        ⟨Submodule.subset_span hu', Submodule.mem_map_of_mem hker⟩)
    have hφ_nz : φ ⟨u', hL₀_sub u' hu'⟩ ≠ 0 := fun h0 ↦ hu'_not_ker (LinearMap.mem_ker.mpr h0)
    have hwstar_le_u' : archLe p (ev w_star) (ev u') :=
      ⟨ev_nz_of_ker_bot hU_ker (hMU (hL₀_sub u' hu')) hu'_ne, (φ ⟨u', hL₀_sub u' hu'⟩)⁻¹,
        ((hφ_spec ⟨u', hL₀_sub u' hu'⟩).inv₀ hφ_nz).congr fun _ ↦ by simp [inv_div]⟩
    exact (archLt_of_archLt_archLe p hu_lt_wstar hwstar_le_u').2

/-- For a nonzero finite-dimensional subspace $U \le (\mathbb{Q}^{(\kappa)})^\mathbb{N}$ on which
`evalCoordUltrapowerLM p ζ` is injective (`U ⊓ ker = ⊥`), decomposes $U$ into `l > 0` finite
Archimedean sequence layers `L : Fin l → Finset (ℕ → (κ →₀ ℚ))` with distinguished elements
`u_star j ∈ L j` and $\mathbb{Q}$-linearly independent real limit ratios `θ j : L j → ℝ` inside
each layer, while cross-layer ratios `u n (ζ n) / u' n (ζ n)` (`j' < j`) converge along `p` to `0`.
If `pref = some x` for `x ∈ U` (`x ≠ 0`), then `x` appears as `u_star j` for its unique layer `j`.
-/
theorem exists_archimedean_layers {p : Ultrafilter ℕ}
    (U : Submodule ℚ (ℕ → (κ →₀ ℚ))) [FiniteDimensional ℚ U] (hU_ne : U ≠ ⊥) (ζ : ℕ → κ)
    (hU_ker : U ⊓ LinearMap.ker (evalCoordUltrapowerLM p ζ) = ⊥)
    (pref : Option (ℕ → (κ →₀ ℚ))) (hpref : ∀ x, pref = some x → x ∈ U ∧ x ≠ 0) :
    ∃ (l : ℕ) (L : Fin l → Finset (ℕ → (κ →₀ ℚ)))
      (u_star : Fin l → ℕ → (κ →₀ ℚ)) (θ : ∀ j : Fin l, L j → ℝ),
      0 < l ∧
      (∀ j : Fin l, (L j).Nonempty) ∧
      (∀ j : Fin l, u_star j ∈ L j) ∧
      (∀ x, pref = some x → ∃ j : Fin l, u_star j = x) ∧
      (∀ j : Fin l, ∀ u ∈ L j, u ∈ U) ∧
      (∀ j₁ j₂ : Fin l, j₁ ≠ j₂ → Disjoint (L j₁) (L j₂)) ∧
      LinearIndependent ℚ (fun x : (Σ j : Fin l, L j) ↦ x.2.1) ∧
      Submodule.span ℚ (⋃ j : Fin l, (L j : Set (ℕ → (κ →₀ ℚ)))) = U ∧
      (∀ (j : Fin l) (u : L j),
        Filter.Tendsto (fun n : ℕ ↦ (u.1 n (ζ n) : ℝ) / (u_star j n (ζ n) : ℝ))
          (p : Filter ℕ) (nhds (θ j u))) ∧
      (∀ j : Fin l, LinearIndependent ℚ (θ j)) ∧
      (∀ (j' j : Fin l), j'.1 < j.1 → ∀ u ∈ L j, ∀ u' ∈ L j',
        Filter.Tendsto (fun n : ℕ ↦ (u n (ζ n) : ℝ) / (u' n (ζ n) : ℝ))
          (p : Filter ℕ) (nhds 0)) := by
  classical
  have hind : ∀ m_dim : ℕ, ∀ (M : Submodule ℚ (ℕ → (κ →₀ ℚ))),
      M ≤ U → M ≠ ⊥ → Module.finrank ℚ M = m_dim →
      ∃ (l : ℕ) (L : Fin l → Finset (ℕ → (κ →₀ ℚ)))
        (u_star : Fin l → ℕ → (κ →₀ ℚ)) (θ : ∀ j : Fin l, L j → ℝ),
        0 < l ∧
        (∀ j : Fin l, (L j).Nonempty) ∧
        (∀ j : Fin l, u_star j ∈ L j) ∧
        (∀ x, pref = some x → x ∈ M → ∃ j : Fin l, u_star j = x) ∧
        (∀ j : Fin l, ∀ u ∈ L j, u ∈ M) ∧
        (∀ j₁ j₂ : Fin l, j₁ ≠ j₂ → Disjoint (L j₁) (L j₂)) ∧
        LinearIndependent ℚ (fun x : (Σ j : Fin l, L j) ↦ x.2.1) ∧
        Submodule.span ℚ (⋃ j : Fin l, (L j : Set (ℕ → (κ →₀ ℚ)))) = M ∧
        (∀ (j : Fin l) (u : L j),
          Filter.Tendsto (fun n : ℕ ↦ (u.1 n (ζ n) : ℝ) / (u_star j n (ζ n) : ℝ))
            (p : Filter ℕ) (nhds (θ j u))) ∧
        (∀ j : Fin l, LinearIndependent ℚ (θ j)) ∧
        (∀ (j' j : Fin l), j'.1 < j.1 → ∀ u ∈ L j, ∀ u' ∈ L j',
          Filter.Tendsto (fun n : ℕ ↦ (u n (ζ n) : ℝ) / (u' n (ζ n) : ℝ))
            (p : Filter ℕ) (nhds 0)) := by
    intro m_dim
    induction m_dim using Nat.strong_induction_on with
    | ind m_dim ih =>
      intro M hMU hM_ne hM_dim
      have _ : FiniteDimensional ℚ M := Submodule.finiteDimensional_of_le hMU
      obtain ⟨L₀, w_star, θ₀, M', hw_inL₀, hL₀_sub, hL₀_li, hθ₀_li, hθ₀_tendsto,
          hM'_lt, hM_sup_eq, hM_disj_eq, hw_pref, hcross0⟩ :=
        exists_archimedean_top_layer hU_ker hpref M hMU hM_ne
      by_cases hM'_bot : M' = ⊥
      · refine ⟨1, fun _ ↦ L₀, fun _ ↦ w_star, fun _ ↦ θ₀, Nat.one_pos,
          fun _ ↦ ⟨w_star, hw_inL₀⟩, fun _ ↦ hw_inL₀, ?_, fun _ u hu ↦ hL₀_sub u hu,
          fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne, ?_, ?_,
          fun _ u ↦ hθ₀_tendsto u, fun _ ↦ hθ₀_li, fun _ _ hij ↦ absurd hij (by omega)⟩
        · intro x hxpref hxM
          refine ⟨0, hw_pref x hxpref hxM fun hxM' ↦ ?_⟩
          rw [hM'_bot] at hxM'
          exact (hpref x hxpref).2 hxM'
        · let eqv : (Σ _ : Fin 1, L₀) ≃ L₀ :=
            { toFun := fun x ↦ x.2
              invFun := fun y ↦ ⟨0, y⟩
              left_inv := fun ⟨j, y⟩ ↦ by ext <;> simp [Subsingleton.elim j 0]
              right_inv := fun _ ↦ rfl }
          exact hL₀_li.comp eqv eqv.injective
        · have hunion : (⋃ _ : Fin 1, (L₀ : Set (ℕ → (κ →₀ ℚ)))) = L₀ := by ext; simp
          rw [hunion]; rw [hM'_bot, sup_bot_eq] at hM_sup_eq; exact hM_sup_eq
      · have hM'_rank_lt : Module.finrank ℚ M' < m_dim :=
          hM_dim ▸ Submodule.finrank_lt_finrank_of_lt hM'_lt
        obtain ⟨l', L', u_star', θ', _, hL'_ne, hL'_star, hL'_pref, hL'_sub, hL'_disj,
            hL'_li, hL'_span, hL'_tendsto, hL'_θ_li, hL'_ratio⟩ :=
          ih (Module.finrank ℚ M') hM'_rank_lt M' (hM'_lt.le.trans hMU) hM'_bot rfl
        let L : Fin (l' + 1) → Finset (ℕ → (κ →₀ ℚ)) := Fin.cons L₀ L'
        let u_star : Fin (l' + 1) → ℕ → (κ →₀ ℚ) := Fin.cons w_star u_star'
        let θ : ∀ j : Fin (l' + 1), L j → ℝ := fun j ↦
          Fin.cases (motive := fun j ↦ L j → ℝ) θ₀ θ' j
        have hL_disj : ∀ j₁ j₂ : Fin (l' + 1), j₁ ≠ j₂ → Disjoint (L j₁) (L j₂) :=
          fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
            induction j₁ using Fin.cases with
            | zero =>
              induction j₂ using Fin.cases with
              | zero => exact absurd rfl hne
              | succ k =>
                change u ∈ L₀ at hu₁
                exact hL₀_li.ne_zero ⟨u, hu₁⟩
                  (hM_disj_eq.le_bot ⟨Submodule.subset_span (Finset.mem_coe.mpr hu₁),
                    hL'_sub k u hu₂⟩)
            | succ r =>
              induction j₂ using Fin.cases with
              | zero =>
                change u ∈ L₀ at hu₂
                exact hL₀_li.ne_zero ⟨u, hu₂⟩
                  (hM_disj_eq.le_bot ⟨Submodule.subset_span (Finset.mem_coe.mpr hu₂),
                    hL'_sub r u hu₁⟩)
              | succ s =>
                exact Finset.disjoint_left.mp
                  (hL'_disj r s fun hEq ↦ hne (congrArg Fin.succ hEq)) hu₁ hu₂
        have hspan_all : Submodule.span ℚ (⋃ j : Fin (l' + 1), (L j : Set _)) = M := by
          have hunion : (⋃ j : Fin (l' + 1), (L j : Set (ℕ → (κ →₀ ℚ)))) =
              (L₀ : Set _) ∪ ⋃ k : Fin l', (L' k : Set _) := by
            ext u; simp only [Set.mem_iUnion, Set.mem_union]
            exact ⟨fun ⟨j, hj⟩ ↦ Fin.cases (Or.inl) (fun k hk ↦ Or.inr ⟨k, hk⟩) j hj,
              fun h ↦ h.elim (fun hu ↦ ⟨0, hu⟩) fun ⟨k, hk⟩ ↦ ⟨k.succ, hk⟩⟩
          rw [hunion, Submodule.span_union, hL'_span, hM_sup_eq]
        have hli_all : LinearIndependent ℚ (fun x : (Σ j : Fin (l' + 1), L j) ↦ x.2.1) := by
          let eqv : L₀ ⊕ (Σ k : Fin l', L' k) ≃ (Σ j : Fin (l' + 1), L j) :=
            { toFun := Sum.elim (fun u ↦ ⟨0, u⟩) (fun x ↦ ⟨x.1.succ, x.2⟩)
              invFun := fun ⟨j, u⟩ ↦ Fin.cases (motive := fun j ↦ L j → _) Sum.inl
                (fun k v ↦ Sum.inr ⟨k, v⟩) j u
              left_inv := fun s ↦ by rcases s with u | ⟨k, v⟩ <;> rfl
              right_inv := fun ⟨j, u⟩ ↦ by induction j using Fin.cases <;> rfl }
          have hsum_li : LinearIndependent ℚ
              (Sum.elim (fun u : L₀ ↦ u.1) (fun x : (Σ k : Fin l', L' k) ↦ x.2.1)) := by
            rw [linearIndependent_sum]
            refine ⟨hL₀_li, hL'_li, ?_⟩
            refine hM_disj_eq.mono ?_ ?_
            · rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩; exact Submodule.subset_span u.2
            · rw [← hL'_span, Submodule.span_le]; rintro _ ⟨⟨k, v⟩, rfl⟩
              exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, v.2⟩)
          have hcomp : (fun x : (Σ j : Fin (l' + 1), L j) ↦ x.2.1) =
              Sum.elim (fun u : L₀ ↦ u.1) (fun x : (Σ k : Fin l', L' k) ↦ x.2.1) ∘ eqv.symm := by
            funext ⟨j, u⟩; induction j using Fin.cases <;> rfl
          rw [hcomp]
          exact hsum_li.comp eqv.symm eqv.symm.injective
        refine ⟨l' + 1, L, u_star, θ, Nat.succ_pos l', ?_, ?_, ?_, ?_, hL_disj, hli_all,
          hspan_all, ?_, ?_, ?_⟩
        · intro j; exact Fin.cases ⟨w_star, hw_inL₀⟩ hL'_ne j
        · intro j; exact Fin.cases hw_inL₀ hL'_star j
        · intro x hxpref hxM
          by_cases hxM' : x ∈ M'
          · obtain ⟨k, hk⟩ := hL'_pref x hxpref hxM'; exact ⟨k.succ, hk⟩
          · exact ⟨0, hw_pref x hxpref hxM hxM'⟩
        · intro j u hu; induction j using Fin.cases with
          | zero => exact hL₀_sub u hu | succ k => exact hM'_lt.le (hL'_sub k u hu)
        · intro j; induction j using Fin.cases with
          | zero => exact fun u ↦ hθ₀_tendsto u | succ k => exact fun u ↦ hL'_tendsto k u
        · intro j; exact Fin.cases hθ₀_li hL'_θ_li j
        · intro j' j hij u hu u' hu'
          induction j' using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl 0)
            | succ k => exact hcross0 u (hL'_sub k u hu) u' hu'
          | succ r =>
            induction j using Fin.cases with
            | zero => exact absurd hij (by simp)
            | succ s => exact hL'_ratio r s (Nat.lt_of_succ_lt_succ hij) u hu u' hu'
  obtain ⟨l, L, u_star, θ, hl, hL_ne, hL_star, hL_pref, hL_sub, hL_disj, hL_li, hL_span,
      hL_tendsto, hL_θ_li, hL_ratio⟩ :=
    hind (Module.finrank ℚ U) U le_rfl hU_ne rfl
  exact ⟨l, L, u_star, θ, hl, hL_ne, hL_star, fun x hx ↦ hL_pref x hx (hpref x hx).1, hL_sub,
    hL_disj, hL_li, hL_span, hL_tendsto, hL_θ_li, hL_ratio⟩

end ArchimedeanFiltration

section NonconstPivotElimination

variable {κ : Type*}

/-- A subspace `W ≤ ℕ → (κ →₀ ℚ)` is linearly independent from all constant characteristic
sequences modulo `p` (with trivial kernel into `Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)`) if no
nonzero combination can match a finitely supported sum of `constSeq (chi α)`. -/
@[expose]
def IndepFromConstChi (p : Ultrafilter ℕ) (W : Submodule ℚ (ℕ → (κ →₀ ℚ))) : Prop :=
  ∀ w ∈ W, ∀ c : κ →₀ ℚ,
    (w : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) =
      ∑ α ∈ c.support, c α • (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) →
      w = 0 ∧ c = 0

/-- Definitional unfolding of `IndepFromConstChi`. -/
lemma indepFromConstChi_def (p : Ultrafilter ℕ) (W : Submodule ℚ (ℕ → (κ →₀ ℚ))) :
    IndepFromConstChi p W =
      (∀ w ∈ W, ∀ c : κ →₀ ℚ,
        (w : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) =
          ∑ α ∈ c.support, c α • (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) →
          w = 0 ∧ c = 0) := rfl

/-- Logical equivalence unfolding `IndepFromConstChi`. -/
@[simp]
lemma indepFromConstChi_iff {p : Ultrafilter ℕ} {W : Submodule ℚ (ℕ → (κ →₀ ℚ))} :
    IndepFromConstChi p W ↔
      ∀ w ∈ W, ∀ c : κ →₀ ℚ,
        (w : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) =
          ∑ α ∈ c.support, c α • (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) →
          w = 0 ∧ c = 0 := Iff.rfl

private lemma chi_self_val (a : κ) : chi a a = 1 := by
  classical exact Finsupp.single_eq_same

private lemma chi_ne_val {a b : κ} (h : a ≠ b) : chi a b = 0 := by
  classical
  change Finsupp.single a (1 : ℚ) b = 0
  simp [h]

private lemma exists_nonconstPivot_step {p : Ultrafilter ℕ}
    {W₀ : Submodule ℚ (ℕ → (κ →₀ ℚ))} [FiniteDimensional ℚ W₀]
    (hW₀_ind : IndepFromConstChi p W₀) {E_prev : Finset κ}
    (hE_van : ∀ μ ∈ E_prev, ∀ w ∈ W₀, {n : ℕ | w n μ = 0} ∈ p)
    {g₀ : ℕ → (κ →₀ ℚ)} (hg₀ : g₀ ∈ W₀) {μ₀ : κ}
    (hμ₀_nonconst : ∀ c : ℚ, {n : ℕ | g₀ n μ₀ = c} ∉ p) :
    μ₀ ∉ E_prev ∧
      ∃ (U₀ W₁ : Submodule ℚ (ℕ → (κ →₀ ℚ))),
        let Y₀ := W₀ ⊔ Submodule.span ℚ {constSeq (chi μ₀)}
        FiniteDimensional ℚ W₁ ∧
        Module.finrank ℚ W₁ < Module.finrank ℚ W₀ ∧
        IndepFromConstChi p W₁ ∧
        (∀ μ ∈ insert μ₀ (E_prev : Set κ), ∀ w ∈ W₁, {n : ℕ | w n μ = 0} ∈ p) ∧
        constSeq (chi μ₀) ∈ U₀ ∧
        U₀ ≠ ⊥ ∧
        U₀ ≤ Y₀ ∧
        W₁ ≤ Y₀ ∧
        U₀ ⊔ W₁ = Y₀ ∧
        Disjoint U₀ W₁ ∧
        U₀ ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀)) = ⊥ ∧
        W₁ ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀)) := by
  classical
  have hμ₀_notE : μ₀ ∉ E_prev := fun hmem ↦ hμ₀_nonconst 0 (hE_van μ₀ hmem g₀ hg₀)
  refine ⟨hμ₀_notE, ?_⟩
  let e₀ : ℕ → (κ →₀ ℚ) := constSeq (chi μ₀)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun (congrFun h0 0) μ₀
    simp [e₀, chi_self_val] at h1
  let Y₀ : Submodule ℚ (ℕ → (κ →₀ ℚ)) := W₀ ⊔ Submodule.span ℚ {e₀}
  have _ : FiniteDimensional ℚ (Submodule.span ℚ {e₀}) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton e₀)
  have _ : FiniteDimensional ℚ Y₀ := Submodule.finiteDimensional_sup W₀ _
  let evLM := evalCoordUltrapowerLM p (constSeq μ₀)
  let W₁ : Submodule ℚ (ℕ → (κ →₀ ℚ)) := Y₀ ⊓ LinearMap.ker evLM
  have hW₁_fin : FiniteDimensional ℚ W₁ :=
    Submodule.finiteDimensional_of_le (inf_le_left : W₁ ≤ Y₀)
  let ψ : Y₀ →ₗ[ℚ] Filter.Germ (p : Filter ℕ) ℚ := evLM.comp Y₀.subtype
  have hY₀_le : Module.finrank ℚ Y₀ ≤ Module.finrank ℚ W₀ + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₀ (Submodule.span ℚ {e₀})
    let e_sp : ℚ ≃ₗ[ℚ] Submodule.span ℚ {e₀} :=
      LinearEquiv.ofBijective
        { toFun := fun q ↦ ⟨q • e₀, Submodule.smul_mem _ q (Submodule.mem_span_singleton_self e₀)⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b e₀)
          map_smul' := fun a b ↦ Subtype.ext (mul_smul a b e₀) }
        ⟨fun a b hab ↦ by
          have hsub : (a - b) • e₀ = 0 := by
            rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val hab
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he₀_ne),
        fun ⟨x, hx⟩ ↦ by
          rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩
          exact ⟨q, rfl⟩⟩
    have hsp : Module.finrank ℚ (Submodule.span ℚ {e₀}) = 1 := by
      rw [← e_sp.finrank_eq, Module.finrank_self]
    dsimp only [Y₀]
    omega
  have hker_eq : Module.finrank ℚ (LinearMap.ker ψ) = Module.finrank ℚ W₁ := by
    let e_ker : LinearMap.ker ψ ≃ₗ[ℚ] W₁ :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e_ker.finrank_eq
  have hrng_ge : 2 ≤ Module.finrank ℚ (LinearMap.range ψ) := by
    let y₁ : Y₀ := ⟨e₀, Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₀)⟩
    let y₂ : Y₀ := ⟨g₀, Submodule.mem_sup_left hg₀⟩
    let v : Fin 2 → LinearMap.range ψ := fun i ↦
      if i.1 = 0 then ⟨ψ y₁, LinearMap.mem_range_self ψ y₁⟩
      else ⟨ψ y₂, LinearMap.mem_range_self ψ y₂⟩
    have hv_li : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc_val : c 0 • ψ y₁ + c 1 • ψ y₂ = 0 := by
        simpa [Fin.sum_univ_two, v] using congrArg Subtype.val hc
      have heq_p : {n : ℕ | c 0 * e₀ n μ₀ + c 1 * g₀ n μ₀ = 0} ∈ p := by
        change c 0 • ((fun n ↦ e₀ n μ₀ : ℕ → ℚ) : Filter.Germ (p : Filter ℕ) ℚ) +
          c 1 • ((fun n ↦ g₀ n μ₀ : ℕ → ℚ) : Filter.Germ (p : Filter ℕ) ℚ) = 0 at hc_val
        rwa [← Filter.Germ.coe_smul, ← Filter.Germ.coe_smul, ← Filter.Germ.coe_add,
          ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hc_val
      have he₀_one : ∀ n : ℕ, e₀ n μ₀ = 1 := fun _ ↦ by
        simp [e₀, chi_self_val]
      have hc1_zero : c 1 = 0 := by
        by_contra hc1
        refine hμ₀_nonconst (-c 0 / c 1) (Filter.mem_of_superset heq_p fun n hn ↦ ?_)
        change c 0 * e₀ n μ₀ + c 1 * g₀ n μ₀ = 0 at hn
        change g₀ n μ₀ = -c 0 / c 1
        rw [he₀_one n, mul_one] at hn
        rw [eq_div_iff hc1]; linarith
      have hc0_zero : c 0 = 0 := by
        obtain ⟨n₀, hn₀⟩ := Filter.nonempty_of_mem heq_p
        change c 0 * e₀ n₀ μ₀ + c 1 * g₀ n₀ μ₀ = 0 at hn₀
        rw [hc1_zero, zero_mul, add_zero, he₀_one n₀, mul_one] at hn₀
        exact hn₀
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact hc0_zero
      | 1, _ => exact hc1_zero
    simpa using hv_li.fintype_card_le_finrank
  have hrank_lt : Module.finrank ℚ W₁ < Module.finrank ℚ W₀ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    omega
  have hW₁_ind : IndepFromConstChi p W₁ := by
    intro w hw c hc_eq
    rcases Submodule.mem_sup.mp hw.1 with ⟨w₀, hw₀, e_part, he_part, hw_sum⟩
    rcases Submodule.mem_span_singleton.mp he_part with ⟨q, rfl⟩
    let c' : κ →₀ ℚ := c - Finsupp.single μ₀ q
    have hsum_c' : (w₀ : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) =
        ∑ α ∈ c'.support, c' α • (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) := by
      let germ : κ → Filter.Germ (p : Filter ℕ) (κ →₀ ℚ) := fun α ↦ constSeq (chi α)
      have h1 : ∀ d : κ →₀ ℚ, ∑ α ∈ d.support, d α • germ α = d.sum (fun α r ↦ r • germ α) :=
        fun _ ↦ rfl
      rw [h1, Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _), ← h1 c,
        Finsupp.sum_single_index (zero_smul ℚ (e₀ : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))),
        ← hc_eq, ← hw_sum, Filter.Germ.coe_add, Filter.Germ.coe_smul, add_sub_cancel_right]
    obtain ⟨hw₀_0, hc'_0⟩ := hW₀_ind w₀ hw₀ c' hsum_c'
    have hw_eq : w = q • e₀ := by rw [← hw_sum, hw₀_0, zero_add]
    have hq0 : q = 0 := by
      have hker := mem_ker_evalCoordUltrapowerLM_iff.mp hw.2
      obtain ⟨n₀, hn₀⟩ := Filter.nonempty_of_mem hker
      change w n₀ μ₀ = 0 at hn₀
      rw [hw_eq] at hn₀
      simpa [e₀, chi_self_val] using hn₀
    have hc_eq_s : c = Finsupp.single μ₀ q := sub_eq_zero.mp hc'_0
    rw [hq0, Finsupp.single_zero] at hc_eq_s
    rw [hq0, zero_smul] at hw_eq
    exact ⟨hw_eq, hc_eq_s⟩
  have hW₁_van : ∀ μ ∈ insert μ₀ (E_prev : Set κ), ∀ w ∈ W₁, {n : ℕ | w n μ = 0} ∈ p := by
    intro μ hμ w hw
    rcases Set.mem_insert_iff.mp hμ with rfl | hμE
    · exact mem_ker_evalCoordUltrapowerLM_iff.mp hw.2
    · have hne : μ₀ ≠ μ := fun hEq ↦ hμ₀_notE (hEq ▸ hμE)
      rcases Submodule.mem_sup.mp hw.1 with ⟨w₀, hw₀, e_part, he_part, hw_sum⟩
      rcases Submodule.mem_span_singleton.mp he_part with ⟨q, rfl⟩
      refine Filter.mem_of_superset (hE_van μ hμE w₀ hw₀) fun n hn ↦ ?_
      change w₀ n μ = 0 at hn
      change w n μ = 0
      rw [← hw_sum]
      simp [e₀, chi_ne_val hne, hn]
  have he₀_Y₀ : e₀ ∈ Y₀ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₀)
  have he₀_not_W₁ : (⟨e₀, he₀_Y₀⟩ : Y₀) ∉ W₁.comap Y₀.subtype := by
    intro hmem
    have hker : {n : ℕ | e₀ n μ₀ = 0} ∈ p := mem_ker_evalCoordUltrapowerLM_iff.mp hmem.2
    obtain ⟨n₀, hn₀⟩ := Filter.nonempty_of_mem hker
    change e₀ n₀ μ₀ = 0 at hn₀
    simp [e₀, chi_self_val] at hn₀
  obtain ⟨U₀_sub, he₀_inU, hU₀_compl⟩ := exists_compl_containing_vector he₀_not_W₁
  let U₀ : Submodule ℚ (ℕ → (κ →₀ ℚ)) := U₀_sub.map Y₀.subtype
  have hU₀_le : U₀ ≤ Y₀ := Submodule.map_subtype_le Y₀ U₀_sub
  have he₀_U₀ : e₀ ∈ U₀ := ⟨⟨e₀, he₀_Y₀⟩, he₀_inU, rfl⟩
  have hU₀_disj : Disjoint U₀ W₁ := by
    rw [Submodule.disjoint_def]; intro x hxU hxW
    rcases Submodule.mem_map.mp hxU with ⟨a, haU, rfl⟩
    have haW : a ∈ W₁.comap Y₀.subtype := hxW
    exact congrArg Subtype.val (hU₀_compl.disjoint.le_bot ⟨haU, haW⟩)
  have hU₀_sup : U₀ ⊔ W₁ = Y₀ := by
    apply le_antisymm (sup_le hU₀_le inf_le_left)
    intro x hxY
    have hx_top : (⟨x, hxY⟩ : Y₀) ∈ U₀_sub ⊔ W₁.comap Y₀.subtype := by
      rw [hU₀_compl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx_top with ⟨a, haU, b, hbW, hab⟩
    have hxeq : a.1 + b.1 = x := congrArg Subtype.val hab
    rw [← hxeq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem haU) hbW
  have hU₀_ker : U₀ ⊓ LinearMap.ker evLM = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    exact hU₀_disj.le_bot ⟨hx.1, hU₀_le hx.1, hx.2⟩
  exact ⟨U₀, W₁, hW₁_fin, hrank_lt, hW₁_ind, hW₁_van, he₀_U₀,
    fun hbot ↦ he₀_ne ((Submodule.mem_bot ℚ).mp (hbot ▸ he₀_U₀)), hU₀_le, inf_le_left, hU₀_sup,
    hU₀_disj, hU₀_ker, inf_le_right⟩

/-- Rank-nullity constant-pivot elimination: iteratively eliminates coordinates `ν i` at which some
element is not eventually constant modulo `p`, adjoining `constSeq (chi (ν i))` at each step so
that `W_rem` has eventually constant coordinates modulo `p` everywhere. -/
theorem exists_nonconstPivot_decomposition {p : Ultrafilter ℕ}
    (W₀ : Submodule ℚ (ℕ → (κ →₀ ℚ))) [FiniteDimensional ℚ W₀]
    (hW₀_ind : IndepFromConstChi p W₀) :
    ∃ (k0 : ℕ) (ν : Fin k0 → κ) (U_c : Fin k0 → Submodule ℚ (ℕ → (κ →₀ ℚ)))
      (W_rem : Submodule ℚ (ℕ → (κ →₀ ℚ))),
      let W_ext := W₀ ⊔ Submodule.span ℚ (Set.range fun i : Fin k0 ↦ constSeq (chi (ν i)))
      Function.Injective ν ∧
      FiniteDimensional ℚ W_rem ∧
      IndepFromConstChi p W_rem ∧
      (∀ i : Fin k0, constSeq (chi (ν i)) ∈ U_c i ∧ U_c i ≠ ⊥) ∧
      (∀ i : Fin k0, U_c i ≤ W_ext) ∧
      W_rem ≤ W_ext ∧
      (⨆ i : Fin k0, U_c i) ⊔ W_rem = W_ext ∧
      (∀ i : Fin k0, Disjoint (U_c i) ((⨆ j ∈ {j : Fin k0 | i.1 < j.1}, U_c j) ⊔ W_rem)) ∧
      (∀ i : Fin k0, U_c i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i))) = ⊥) ∧
      (∀ (i i_star : Fin k0), i.1 < i_star.1 →
        U_c i_star ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i)))) ∧
      (∀ i : Fin k0, W_rem ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i)))) ∧
      (∀ w ∈ W_rem, ∀ μ : κ, ∃ c : ℚ, {n : ℕ | w n μ = c} ∈ p) := by
  classical
  have hind : ∀ d : ℕ, ∀ (W : Submodule ℚ (ℕ → (κ →₀ ℚ))) [FiniteDimensional ℚ W]
      (E_prev : Finset κ),
      Module.finrank ℚ W = d →
      IndepFromConstChi p W →
      (∀ μ ∈ E_prev, ∀ w ∈ W, {n : ℕ | w n μ = 0} ∈ p) →
      ∃ (k0 : ℕ) (ν : Fin k0 → κ) (U_c : Fin k0 → Submodule ℚ (ℕ → (κ →₀ ℚ)))
        (W_rem : Submodule ℚ (ℕ → (κ →₀ ℚ))),
        let W_ext := W ⊔ Submodule.span ℚ (Set.range fun i : Fin k0 ↦ constSeq (chi (ν i)))
        Function.Injective ν ∧
        (∀ i : Fin k0, ν i ∉ E_prev) ∧
        FiniteDimensional ℚ W_rem ∧
        IndepFromConstChi p W_rem ∧
        (∀ i : Fin k0, constSeq (chi (ν i)) ∈ U_c i ∧ U_c i ≠ ⊥) ∧
        (∀ i : Fin k0, U_c i ≤ W_ext) ∧
        W_rem ≤ W_ext ∧
        (⨆ i : Fin k0, U_c i) ⊔ W_rem = W_ext ∧
        (∀ i : Fin k0, Disjoint (U_c i) ((⨆ j ∈ {j : Fin k0 | i.1 < j.1}, U_c j) ⊔ W_rem)) ∧
        (∀ i : Fin k0, U_c i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i))) = ⊥) ∧
        (∀ (i i_star : Fin k0), i.1 < i_star.1 →
          U_c i_star ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i)))) ∧
        (∀ i : Fin k0, W_rem ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i)))) ∧
        (∀ w ∈ W_rem, ∀ μ : κ, ∃ c : ℚ, {n : ℕ | w n μ = c} ∈ p) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro W hW_fin E_prev hd hW_ind hE_van
      by_cases hall : ∀ w ∈ W, ∀ μ : κ, ∃ c : ℚ, {n : ℕ | w n μ = c} ∈ p
      · refine ⟨0, Fin.elim0, Fin.elim0, W, Function.injective_of_subsingleton _,
          fun i ↦ Fin.elim0 i, hW_fin, hW_ind, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          hall⟩
        · simp
        · simp
      · push Not at hall
        rcases hall with ⟨g₀, hg₀, μ₀, hμ₀_nonconst⟩
        obtain ⟨hμ₀_notE, U₀, W₁, hW₁_fin, hrank_lt, hW₁_ind, hW₁_van, he₀_U₀, hU₀_ne,
            hU₀_le, hW₁_le, hU₀_sup, hU₀_disj, hU₀_ker, hW₁_ker⟩ :=
          exists_nonconstPivot_step hW_ind hE_van hg₀ hμ₀_nonconst
        have hW₁_van' : ∀ μ ∈ insert μ₀ E_prev, ∀ w ∈ W₁, {n : ℕ | w n μ = 0} ∈ p := by
          intro μ hμ
          exact hW₁_van μ (by simpa using hμ)
        obtain ⟨k', ν', U', W_rem, hν'_inj, hν'_notE, hWrem_fin, hWrem_ind, hU'_mem, hU'_le,
            hWrem_le, hU'_sup, hU'_disj, hU'_ker, hU'_upper, hWrem_ker, hWrem_const⟩ :=
          @ih (Module.finrank ℚ W₁) (hd ▸ hrank_lt) W₁ hW₁_fin (insert μ₀ E_prev) rfl
            hW₁_ind hW₁_van'
        let ν : Fin (k' + 1) → κ := Fin.cons μ₀ ν'
        let U_c : Fin (k' + 1) → Submodule ℚ (ℕ → (κ →₀ ℚ)) := Fin.cons U₀ U'
        let sp' := Submodule.span ℚ (Set.range fun j : Fin k' ↦ constSeq (chi (ν' j)))
        let W_ext := W ⊔ Submodule.span ℚ (Set.range fun i : Fin (k' + 1) ↦ constSeq (chi (ν i)))
        have hsp_eq : Submodule.span ℚ (Set.range fun i : Fin (k' + 1) ↦ constSeq (chi (ν i))) =
            Submodule.span ℚ {constSeq (chi μ₀)} ⊔ sp' := by
          rw [← Submodule.span_union]; congr 1
          ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun h ↦ Or.inl h.symm)
              (fun j h ↦ Or.inr ⟨j, h⟩) i hi,
            fun h ↦ h.elim (fun hx ↦ ⟨0, hx.symm⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
        have hY₀_le_ext : W ⊔ Submodule.span ℚ {constSeq (chi μ₀)} ≤ W_ext := by
          dsimp only [W_ext]; rw [hsp_eq]
          exact sup_le le_sup_left (le_sup_of_le_right le_sup_left)
        have hW₁_ext_le : W₁ ⊔ sp' ≤ W_ext := by
          refine sup_le (hW₁_le.trans hY₀_le_ext) ?_
          dsimp only [W_ext]; rw [hsp_eq]; exact le_sup_of_le_right le_sup_right
        have hν_inj : Function.Injective ν := by
          intro a b
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => intro _; rfl
            | succ j => intro h; exact absurd h.symm (fun hEq ↦
                hν'_notE j (Finset.mem_insert.mpr (Or.inl hEq)))
          | succ i =>
            induction b using Fin.cases with
            | zero => intro h; exact absurd h (fun hEq ↦
                hν'_notE i (Finset.mem_insert.mpr (Or.inl hEq)))
            | succ j => intro h; exact congrArg Fin.succ (hν'_inj h)
        have hν_notE : ∀ i : Fin (k' + 1), ν i ∉ E_prev := fun i ↦ by
          refine Fin.cases hμ₀_notE (fun j hmem ↦ ?_) i
          exact hν'_notE j (Finset.mem_insert_of_mem hmem)
        have hU_le : ∀ i : Fin (k' + 1), U_c i ≤ W_ext := fun i ↦
          Fin.cases (hU₀_le.trans hY₀_le_ext) (fun j ↦ (hU'_le j).trans hW₁_ext_le) i
        have hsp'_ker0 : sp' ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀)) := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          rw [SetLike.mem_coe, mem_ker_evalCoordUltrapowerLM_iff]
          have hne : ν' j ≠ μ₀ := fun hEq ↦ hν'_notE j (Finset.mem_insert.mpr (Or.inl hEq))
          exact Filter.univ_mem' fun _ ↦ by simp [chi_ne_val hne]
        have hW₁_ext_ker0 : W₁ ⊔ sp' ≤
            LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀)) :=
          sup_le hW₁_ker hsp'_ker0
        have hU_sup : (⨆ i : Fin (k' + 1), U_c i) ⊔ W_rem = W_ext := by
          apply le_antisymm (sup_le (iSup_le hU_le) (hWrem_le.trans hW₁_ext_le))
          have h1 : W_ext ≤ (U₀ ⊔ W₁) ⊔ sp' := by
            rw [hU₀_sup]; dsimp only [W_ext]; rw [hsp_eq, sup_assoc]
          refine h1.trans ?_
          rw [sup_assoc, ← hU'_sup]
          refine sup_le (le_sup_of_le_left (le_iSup U_c 0)) ?_
          exact sup_le (iSup_le fun j ↦ le_sup_of_le_left (le_iSup U_c j.succ)) le_sup_right
        have htail_le : (⨆ j ∈ {j : Fin (k' + 1) | (0 : Fin (k' + 1)).1 < j.1}, U_c j) ⊔ W_rem ≤
            W₁ ⊔ sp' := by
          refine sup_le (iSup₂_le fun j hj ↦ ?_) hWrem_le
          induction j using Fin.cases with
          | zero => exact absurd hj (lt_irrefl 0)
          | succ r => exact hU'_le r
        have hU₀_disj_ext : Disjoint U₀ (W₁ ⊔ sp') := by
          rw [Submodule.disjoint_def]; intro x hxU hxWsp
          exact (Submodule.mem_bot ℚ).mp
            (hU₀_ker ▸ (⟨hxU, hW₁_ext_ker0 hxWsp⟩ : x ∈ U₀ ⊓ _))
        refine ⟨k' + 1, ν, U_c, W_rem, hν_inj, hν_notE, hWrem_fin, hWrem_ind, ?_, hU_le,
          hWrem_le.trans hW₁_ext_le, hU_sup, ?_, ?_, ?_, ?_, hWrem_const⟩
        · intro i; exact Fin.cases ⟨he₀_U₀, hU₀_ne⟩ hU'_mem i
        · intro i
          induction i using Fin.cases with
          | zero => exact hU₀_disj_ext.mono_right htail_le
          | succ r =>
            refine (hU'_disj r).mono_right (sup_le (iSup₂_le fun j hj ↦ ?_) le_sup_right)
            induction j using Fin.cases with
            | zero => exact absurd hj (by simp)
            | succ s =>
              exact le_sup_of_le_left (le_biSup U' (Nat.lt_of_succ_lt_succ hj))
        · intro i; exact Fin.cases hU₀_ker hU'_ker i
        · intro i i_star hlt
          induction i using Fin.cases with
          | zero =>
            induction i_star using Fin.cases with
            | zero => exact absurd hlt (lt_irrefl 0)
            | succ s => exact (hU'_le s).trans hW₁_ext_ker0
          | succ r =>
            induction i_star using Fin.cases with
            | zero => exact absurd hlt (by simp)
            | succ s => exact hU'_upper r s (Nat.lt_of_succ_lt_succ hlt)
        · intro i
          exact Fin.cases (hWrem_le.trans hW₁_ext_ker0) hWrem_ker i
  obtain ⟨k0, ν, U_c, W_rem, hν_inj, -, hWrem_fin, hWrem_ind, hU_mem, hU_le, hWrem_le,
      hU_sup, hU_disj, hU_ker, hU_upper, hWrem_ker, hWrem_const⟩ :=
    hind (Module.finrank ℚ W₀) W₀ ∅ rfl hW₀_ind (fun _ h ↦ absurd h (Finset.notMem_empty _))
  exact ⟨k0, ν, U_c, W_rem, hν_inj, hWrem_fin, hWrem_ind, hU_mem, hU_le, hWrem_le, hU_sup,
    hU_disj, hU_ker, hU_upper, hWrem_ker, hWrem_const⟩

end NonconstPivotElimination

section MovingPivotDecomposition

variable {κ : Type*}

private lemma nonempty_support_sdiff_of_const_coord {p : Ultrafilter ℕ}
    {W_rem : Submodule ℚ (ℕ → (κ →₀ ℚ))} (hW_ind : IndepFromConstChi p W_rem)
    (hW_const : ∀ w ∈ W_rem, ∀ μ : κ, ∃ c : ℚ, {n : ℕ | w n μ = c} ∈ p)
    {w : ℕ → (κ →₀ ℚ)} (hw : w ∈ W_rem) (hw_ne : w ≠ 0) (F : Finset κ) :
    {n : ℕ | (by classical exact ((w n).support \ F).Nonempty)} ∈ p := by
  classical
  by_contra hnot
  have hsub_mem : {n : ℕ | (w n).support ⊆ F} ∈ p := by
    refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hnot) fun n hn ↦ ?_
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.not_nonempty_iff_eq_empty,
      Finset.sdiff_eq_empty_iff_subset] using hn
  choose c_of hc_of using fun μ : κ ↦ hW_const w hw μ
  let c : κ →₀ ℚ := ∑ μ ∈ F, Finsupp.single μ (c_of μ)
  have hc_apply : ∀ μ ∈ F, c μ = c_of μ := fun μ hμ ↦ by
    simp only [c, Finset.sum_apply']
    rw [Finset.sum_eq_single μ]
    · exact Finsupp.single_eq_same
    · intro b _ hb; simp [hb]
    · exact fun habs ↦ absurd hμ habs
  have hc_out : ∀ μ ∉ F, c μ = 0 := fun μ hμ ↦ by
    simp only [c, Finset.sum_apply']
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : b ≠ μ := fun hEq ↦ hμ (hEq ▸ hb)
    simp [hne]
  have hall_eq : (⋂ μ ∈ F, {n : ℕ | w n μ = c_of μ}) ∈ p :=
    (Filter.biInter_mem F.finite_toSet).mpr fun μ _ ↦ hc_of μ
  have hev : w =ᶠ[(p : Filter ℕ)] constSeq (∑ α ∈ c.support, c α • chi α) := by
    filter_upwards [hsub_mem, hall_eq] with n hn_sub hn_val
    ext μ
    have hrhs : (∑ α ∈ c.support, c α • chi α) μ = c μ := by
      simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
      by_cases hμc : μ ∈ c.support
      · rw [Finset.sum_eq_single μ]
        · rw [chi_self_val, mul_one]
        · intro α _ hα; rw [chi_ne_val hα, mul_zero]
        · exact fun habs ↦ absurd hμc habs
      · rw [Finsupp.notMem_support_iff.mp hμc]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hne : α ≠ μ := fun hEq ↦ hμc (hEq ▸ hα)
        rw [chi_ne_val hne, mul_zero]
    rw [constSeq_apply, hrhs]
    by_cases hμF : μ ∈ F
    · rw [hc_apply μ hμF]; exact Set.mem_iInter₂.mp hn_val μ hμF
    · rw [hc_out μ hμF]; exact Finsupp.notMem_support_iff.mp fun hsupp ↦ hμF (hn_sub hsupp)
  have hmk : (w : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) =
      ∑ α ∈ c.support, c α • (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) := by
    rw [Filter.Germ.coe_eq.mpr hev]
    have hconst_sum : constSeq (∑ α ∈ c.support, c α • chi α) =
        ∑ α ∈ c.support, c α • constSeq (chi α) := by ext _ _; simp [constSeq_apply]
    rw [hconst_sum, ← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]
  exact hw_ne (hW_ind w hw c hmk).1

private lemma exists_mem_pairwise_disjoint_pivots {p : Ultrafilter ℕ} (hp : p.IsSelective)
    (S : ℕ → Finset κ) (hS : ∀ μ : κ, {n : ℕ | μ ∈ S n} ∉ p) (E : Finset κ) :
    ∃ Y ∈ p, (∀ n ∈ Y, Disjoint (S n) E) ∧
      ∀ ⦃m n : ℕ⦄, m ∈ Y → n ∈ Y → m ≠ n → Disjoint (S m) (S n) := by
  classical
  have hnot_mem : ∀ μ : κ, {n : ℕ | μ ∉ S n} ∈ p := fun μ ↦
    Ultrafilter.compl_mem_iff_notMem.mpr (hS μ)
  have hdisjE : {n : ℕ | Disjoint (S n) E} ∈ p := by
    have hEq : {n : ℕ | Disjoint (S n) E} = ⋂ μ ∈ E, {n : ℕ | μ ∉ S n} := by
      ext n; simp [Finset.disjoint_right]
    exact hEq ▸ (Filter.biInter_mem E.finite_toSet).mpr fun μ _ ↦ hnot_mem μ
  have hU : ∀ m ∈ {n : ℕ | Disjoint (S n) E}, {n : ℕ | Disjoint (S m) (S n)} ∈ p := fun m _ ↦ by
    have hEq : {n : ℕ | Disjoint (S m) (S n)} = ⋂ μ ∈ S m, {n : ℕ | μ ∉ S n} := by
      ext n; simp [Finset.disjoint_left]
    exact hEq ▸ (Filter.biInter_mem (S m).finite_toSet).mpr fun μ _ ↦ hnot_mem μ
  obtain ⟨Y, hYp, hYE, hYord⟩ := exists_mem_ordered_pairs_of_isSelective hp hdisjE hU
  refine ⟨Y, hYp, fun n hn ↦ hYE hn, fun m n hm hn hne ↦ ?_⟩
  exact (lt_or_gt_of_ne hne).elim (hYord hm hn) fun hgt ↦ (hYord hn hm hgt).symm

/-- For a finite-dimensional subspace `W_rem` whose elements are eventually constant modulo a
selective ultrafilter `p` at every coordinate, extracts a single pseudointersection `A_xi ∈ p` on
which every coordinate of every `g ∈ W_rem` is eventually constant. -/
theorem exists_eventually_const_coord_set {p : Ultrafilter ℕ} (hp : p.IsSelective)
    (W_rem : Submodule ℚ (ℕ → (κ →₀ ℚ))) [FiniteDimensional ℚ W_rem]
    (hW_const : ∀ w ∈ W_rem, ∀ μ : κ, ∃ c : ℚ, {n : ℕ | w n μ = c} ∈ p) :
    ∃ A_xi ∈ p, ∀ (μ : κ) (g : ℕ → (κ →₀ ℚ)), g ∈ W_rem →
      ∃ (c : ℚ) (N : ℕ), ∀ n ∈ A_xi, N ≤ n → g n μ = c := by
  classical
  let b := Module.finBasis ℚ W_rem
  let S_all : Set κ := ⋃ (n : ℕ) (k : Fin (Module.finrank ℚ W_rem)), (((b k).1 n).support : Set κ)
  have hS_count : S_all.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ ((b k).1 n).support.countable_toSet
  choose c_b hc_b using fun (k : Fin (Module.finrank ℚ W_rem)) (μ : κ) ↦
    hW_const (b k).1 (b k).2 μ
  have hvan_out : ∀ {μ : κ}, μ ∉ S_all → ∀ g ∈ W_rem, ∀ n : ℕ, g n μ = 0 :=
    fun {μ} hμS g hg n ↦ by
      have hg_rep : (⟨g, hg⟩ : W_rem) = ∑ k, b.repr ⟨g, hg⟩ k • b k := (b.sum_repr ⟨g, hg⟩).symm
      have hg_val : g = ∑ k, b.repr ⟨g, hg⟩ k • (b k).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg_rep
      conv_lhs => rw [hg_val]
      simp only [Finset.sum_apply, Finset.sum_apply', Pi.smul_apply, Finsupp.smul_apply,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : μ ∉ ((b k).1 n).support := fun hmem ↦
        hμS (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, hmem⟩⟩)
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  by_cases hS_empty : S_all = ∅
  · exact ⟨Set.univ, Filter.univ_mem, fun μ g hg ↦ ⟨0, 0, fun n _ _ ↦
      hvan_out (by simp [hS_empty]) g hg n⟩⟩
  · obtain ⟨enumS, henumS⟩ := hS_count.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hS_empty)
    let E_fam : ℕ → Set ℕ := fun m ↦
      ⋂ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℚ W_rem))),
        {n : ℕ | (b k).1 n (enumS m) = c_b k (enumS m)}
    have hE_mem : ∀ m : ℕ, E_fam m ∈ p := fun m ↦
      (Filter.biInter_mem Finset.univ.finite_toSet).mpr fun k _ ↦ hc_b k (enumS m)
    obtain ⟨A_xi, hA_xi_p, hA_xi_fin⟩ :=
      (Ultrafilter.isPPoint_iff_pseudointersection.mp hp.isPPoint).2 E_fam hE_mem
    refine ⟨A_xi, hA_xi_p, fun μ g hg ↦ ?_⟩
    by_cases hμS : μ ∈ S_all
    · rw [henumS] at hμS; rcases hμS with ⟨m, rfl⟩
      have hg_rep : (⟨g, hg⟩ : W_rem) = ∑ k, b.repr ⟨g, hg⟩ k • b k := (b.sum_repr ⟨g, hg⟩).symm
      have hg_val : g = ∑ k, b.repr ⟨g, hg⟩ k • (b k).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg_rep
      let N : ℕ := (hA_xi_fin m).toFinset.sup id + 1
      refine ⟨∑ k, b.repr ⟨g, hg⟩ k * c_b k (enumS m), N, fun n hnA hnN ↦ ?_⟩
      have hnE : n ∈ E_fam m := by
        by_contra hnot
        have hle : n ≤ (hA_xi_fin m).toFinset.sup id :=
          Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hA_xi_fin m)).mpr ⟨hnA, hnot⟩)
        omega
      conv_lhs => rw [hg_val]
      simp only [Finset.sum_apply, Finset.sum_apply', Pi.smul_apply, Finsupp.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Set.mem_iInter₂.mp hnE k (Finset.mem_univ k)]
    · exact ⟨0, 0, fun n _ _ ↦ hvan_out hμS g hg n⟩

/-- Moving-pivot decomposition of a finite-dimensional subspace `W_rem` independent from constant
coordinate sequences modulo `p` and eventually constant at each coordinate: decomposes `W_rem` into
upper-triangular subspaces `U i` with pairwise distinct moving pivots `ζ i n ∉ E` on `A_mov ∈ p`. -/
theorem exists_movingPivot_decomposition [Nonempty κ] {p : Ultrafilter ℕ}
    (hp : p.IsSelective) (W_rem : Submodule ℚ (ℕ → (κ →₀ ℚ))) [FiniteDimensional ℚ W_rem]
    (hW_ind : IndepFromConstChi p W_rem)
    (hW_const : ∀ w ∈ W_rem, ∀ μ : κ, ∃ c : ℚ, {n : ℕ | w n μ = c} ∈ p) (E : Finset κ) :
    ∃ (m : ℕ) (A_mov : Set ℕ) (ζ : Fin m → ℕ → κ)
      (U : Fin m → Submodule ℚ (ℕ → (κ →₀ ℚ))),
      A_mov ∈ p ∧
      (∀ i : Fin m, U i ≤ W_rem) ∧
      iSup U = W_rem ∧
      (∀ i : Fin m, Disjoint (U i) (⨆ j ∈ {j : Fin m | i.1 < j.1}, U j)) ∧
      (∀ i : Fin m, U i ≠ ⊥) ∧
      (∀ i : Fin m, U i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (ζ i)) = ⊥) ∧
      (∀ (i i_star : Fin m), i.1 < i_star.1 → ∀ g ∈ U i_star, ∀ n ∈ A_mov,
        ζ i n ∉ (g n).support) ∧
      (∀ i : Fin m, ∀ n ∈ A_mov, ζ i n ∉ E) ∧
      (∀ (i₁ i₂ : Fin m), ∀ n₁ ∈ A_mov, ∀ n₂ ∈ A_mov,
        ζ i₁ n₁ = ζ i₂ n₂ → i₁ = i₂ ∧ n₁ = n₂) := by
  classical
  have hind : ∀ d : ℕ, ∀ W₀ : Submodule ℚ (ℕ → (κ →₀ ℚ)),
      W₀ ≤ W_rem → Module.finrank ℚ W₀ = d →
      ∃ (m : ℕ) (A₁ : Set ℕ) (ζ : Fin m → ℕ → κ)
        (U : Fin m → Submodule ℚ (ℕ → (κ →₀ ℚ))),
        A₁ ∈ p ∧ (∀ i : Fin m, U i ≤ W₀) ∧ iSup U = W₀ ∧
        (∀ i : Fin m, Disjoint (U i) (⨆ j ∈ {j : Fin m | i.1 < j.1}, U j)) ∧
        (∀ i : Fin m, U i ≠ ⊥) ∧
        (∀ i : Fin m, U i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (ζ i)) = ⊥) ∧
        (∀ (i i_star : Fin m), i.1 < i_star.1 → ∀ g ∈ U i_star, ∀ n ∈ A₁,
          ζ i n ∉ (g n).support) ∧
        (∀ i : Fin m, ∀ n ∈ A₁, ∃ g ∈ W₀, ζ i n ∈ (g n).support) ∧
        (∀ i : Fin m, Set.InjOn (ζ i) A₁) ∧
        (∀ (i₁ i₂ : Fin m), ∀ n ∈ A₁, ζ i₁ n = ζ i₂ n → i₁ = i₂) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro W₀ hW₀_le hd
      by_cases hbot : W₀ = ⊥
      · exact ⟨0, Set.univ, Fin.elim0, Fin.elim0, Filter.univ_mem,
          fun i ↦ Fin.elim0 i, by simp [hbot], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      · have _ : FiniteDimensional ℚ W₀ := Submodule.finiteDimensional_of_le hW₀_le
        obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        let F_acc : ℕ → Finset κ := fun r ↦
          E ∪ (Finset.range (r + 1)).biUnion fun s ↦ (g₀ s).support
        have hU_mem : ∀ r : ℕ, {n : ℕ | (((g₀ n).support \ F_acc r).Nonempty)} ∈ p := fun r ↦
          nonempty_support_sdiff_of_const_coord hW_ind hW_const (hW₀_le hg₀_mem) hg₀_ne (F_acc r)
        have hX0 : {n : ℕ | (((g₀ n).support \ E).Nonempty)} ∈ p :=
          nonempty_support_sdiff_of_const_coord hW_ind hW_const (hW₀_le hg₀_mem) hg₀_ne E
        obtain ⟨Y₀, hY₀_p, hY₀_sub, hY₀_ord⟩ :=
          exists_mem_ordered_pairs_of_isSelective hp hX0 (fun r _ ↦ hU_mem r)
        let cand : ℕ → Finset κ := fun n ↦
          (g₀ n).support \ (E ∪ ((Finset.range n).filter (· ∈ Y₀)).biUnion fun r ↦ (g₀ r).support)
        have hcand_ne : ∀ n ∈ Y₀, (cand n).Nonempty := fun n hnY ↦ by
          let prev := (Finset.range n).filter (· ∈ Y₀)
          by_cases hprev : prev.Nonempty
          · let r₀ := prev.max' hprev
            have hr₀_mem : r₀ ∈ prev := Finset.max'_mem prev hprev
            have hr₀_lt : r₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
            have hr₀_Y : r₀ ∈ Y₀ := (Finset.mem_filter.mp hr₀_mem).2
            refine (hY₀_ord hr₀_Y hnY hr₀_lt).mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl ?_)
            refine Finset.union_subset_union Finset.Subset.rfl fun μ hμ ↦ ?_
            rcases Finset.mem_biUnion.mp hμ with ⟨s, hs_prev, hs_supp⟩
            have hs_le : s ≤ r₀ := Finset.le_max' prev s hs_prev
            exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (by omega), hs_supp⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hprev
            exact (show cand n = (g₀ n).support \ E by simp [cand, prev, hprev]) ▸ hY₀_sub hnY
        let ζ₀ : ℕ → κ := fun n ↦ if h : (cand n).Nonempty then h.choose else Classical.arbitrary κ
        have hζ₀_mem : ∀ n ∈ Y₀, ζ₀ n ∈ cand n := fun n hnY ↦ by
          dsimp only [ζ₀]; rw [dite_eq_left (hcand_ne n hnY)]; exact (hcand_ne n hnY).choose_spec
        have hζ₀_supp : ∀ n ∈ Y₀, ζ₀ n ∈ (g₀ n).support := fun n hnY ↦
          (Finset.mem_sdiff.mp (hζ₀_mem n hnY)).1
        have hζ₀_inj : Set.InjOn ζ₀ Y₀ := fun n₁ hn₁ n₂ hn₂ hEq ↦ by
          by_contra hne
          have hlt_disj : ∀ {a b : ℕ}, a ∈ Y₀ → b ∈ Y₀ → a < b → ζ₀ a ≠ ζ₀ b :=
            fun {a b} ha hb hab hEq' ↦
              (Finset.mem_sdiff.mp (hζ₀_mem b hb)).2 (Finset.mem_union.mpr (Or.inr
                (Finset.mem_biUnion.mpr ⟨a,
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, ha⟩, hEq' ▸ hζ₀_supp a ha⟩)))
          exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt_disj hn₁ hn₂ h hEq)
            (fun h ↦ hlt_disj hn₂ hn₁ h hEq.symm)
        let ker₀ := LinearMap.ker (evalCoordUltrapowerLM p ζ₀)
        let W₁ : Submodule ℚ (ℕ → (κ →₀ ℚ)) := W₀ ⊓ ker₀
        have hg₀_not_ker : g₀ ∉ ker₀ := by
          rw [mem_ker_evalCoordUltrapowerLM_iff]; intro h0
          obtain ⟨n, hnY, hn0⟩ := Filter.nonempty_of_mem (Filter.inter_mem hY₀_p h0)
          exact (Finsupp.mem_support_iff.mp (hζ₀_supp n hnY)) hn0
        have hW₁_lt : W₁ < W₀ := lt_of_le_of_ne inf_le_left fun hEq ↦
          hg₀_not_ker ((hEq ▸ hg₀_mem).2)
        have hrank_lt : Module.finrank ℚ W₁ < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hW₁_lt
        obtain ⟨m', A₁', ζ', U', hA₁'_p, hU'_le, hU'_sup, hU'_disj, hU'_ne, hU'_ker,
            hU'_not_supp, hU'_ex_supp, hU'_inj, hU'_idx_inj⟩ :=
          ih (Module.finrank ℚ W₁) hrank_lt W₁ (inf_le_left.trans hW₀_le) rfl
        obtain ⟨U₀_sub, hU₀_compl⟩ := Submodule.exists_isCompl (W₁.comap W₀.subtype)
        let U₀ : Submodule ℚ (ℕ → (κ →₀ ℚ)) := U₀_sub.map W₀.subtype
        have hU₀_le : U₀ ≤ W₀ := Submodule.map_subtype_le W₀ U₀_sub
        have hU₀_disj : Disjoint U₀ W₁ := by
          rw [Submodule.disjoint_def]; intro x hxU hxW
          rcases Submodule.mem_map.mp hxU with ⟨a, haU, rfl⟩
          exact congrArg Subtype.val (hU₀_compl.symm.disjoint.le_bot ⟨haU, hxW⟩)
        have hU₀_sup : U₀ ⊔ W₁ = W₀ := by
          apply le_antisymm (sup_le hU₀_le inf_le_left); intro x hx
          have hx_top : (⟨x, hx⟩ : W₀) ∈ U₀_sub ⊔ W₁.comap W₀.subtype :=
            hU₀_compl.symm.sup_eq_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hx_top with ⟨a, ha, b, hb, hab⟩
          have hab_val : a.1 + b.1 = x := by
            simpa only [Submodule.coe_add] using congrArg Subtype.val hab
          rw [← hab_val]
          exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ha) hb
        have hU₀_ne : U₀ ≠ ⊥ := fun h0 ↦
          hW₁_lt.ne (by rw [h0, bot_sup_eq] at hU₀_sup; exact hU₀_sup)
        have hU₀_ker : U₀ ⊓ ker₀ = ⊥ := by
          rw [eq_bot_iff]; intro x hx; exact hU₀_disj.le_bot ⟨hx.1, hU₀_le hx.1, hx.2⟩
        have _ : FiniteDimensional ℚ W₁ := Submodule.finiteDimensional_of_le inf_le_left
        let b₁ := Module.finBasis ℚ W₁
        let A_W₁ : Set ℕ := ⋂ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℚ W₁))),
          {n : ℕ | (b₁ k).1 n (ζ₀ n) = 0}
        have hA_W₁_p : A_W₁ ∈ p :=
          (Filter.biInter_mem Finset.univ.finite_toSet).mpr fun k _ ↦
            mem_ker_evalCoordUltrapowerLM_iff.mp ((b₁ k).2).2
        let A_out : Set ℕ := A₁' ∩ Y₀ ∩ A_W₁
        have hA_out_p : A_out ∈ p := Filter.inter_mem (Filter.inter_mem hA₁'_p hY₀_p) hA_W₁_p
        have hW₁_zero_at_ζ₀ : ∀ g ∈ W₁, ∀ n ∈ A_out, ζ₀ n ∉ (g n).support := by
          intro g hg n hn hsupp
          have hg_rep : (⟨g, hg⟩ : W₁) = ∑ k, b₁.repr ⟨g, hg⟩ k • b₁ k := (b₁.sum_repr ⟨g, hg⟩).symm
          have hg_val : g = ∑ k, b₁.repr ⟨g, hg⟩ k • (b₁ k).1 := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg_rep
          have h0 : g n (ζ₀ n) = 0 := by
            conv_lhs => rw [hg_val]
            simp only [Finset.sum_apply, Finset.sum_apply', Pi.smul_apply, Finsupp.smul_apply,
              smul_eq_mul]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [Set.mem_iInter₂.mp hn.2 k (Finset.mem_univ k), mul_zero]
          exact (Finsupp.mem_support_iff.mp hsupp) h0
        let ζ : Fin (m' + 1) → ℕ → κ := Fin.cons ζ₀ ζ'
        let U : Fin (m' + 1) → Submodule ℚ (ℕ → (κ →₀ ℚ)) := Fin.cons U₀ U'
        have hU_le : ∀ i : Fin (m' + 1), U i ≤ W₀ := fun i ↦
          Fin.cases hU₀_le (fun j ↦ (hU'_le j).trans inf_le_left) i
        have hU_sup : iSup U = W₀ := by
          apply le_antisymm (iSup_le hU_le); rw [← hU₀_sup, ← hU'_sup]
          exact sup_le (le_iSup U 0) (iSup_le fun j ↦ le_iSup U j.succ)
        refine ⟨m' + 1, A_out, ζ, U, hA_out_p, hU_le, hU_sup, ?_,
          fun i ↦ Fin.cases hU₀_ne hU'_ne i, fun i ↦ Fin.cases hU₀_ker hU'_ker i, ?_, ?_, ?_, ?_⟩
        · intro i
          induction i using Fin.cases with
          | zero =>
            refine hU₀_disj.mono_right (iSup₂_le fun j hj ↦ ?_)
            exact Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun k _ ↦ hU'_le k) j hj
          | succ k =>
            refine (hU'_disj k).mono_right (iSup₂_le fun j hj ↦ ?_)
            exact Fin.cases (fun h ↦ absurd h (by simp))
              (fun r h ↦ le_biSup U' (Nat.lt_of_succ_lt_succ h)) j hj
        · intro i i_star hlt g hg n hn
          induction i using Fin.cases with
          | zero =>
            exact Fin.cases (fun h ↦ absurd h (lt_irrefl 0))
              (fun s _ hgs ↦ hW₁_zero_at_ζ₀ g (hU'_le s hgs) n hn) i_star hlt hg
          | succ r =>
            exact Fin.cases (fun h ↦ absurd h (by simp))
              (fun s h hgs ↦ hU'_not_supp r s (Nat.lt_of_succ_lt_succ h) g hgs n hn.1.1)
              i_star hlt hg
        · intro i n hn
          refine Fin.cases ⟨g₀, hg₀_mem, hζ₀_supp n hn.1.2⟩ (fun j ↦ ?_) i
          obtain ⟨g, hg, hgs⟩ := hU'_ex_supp j n hn.1.1; exact ⟨g, hg.1, hgs⟩
        · intro i
          exact Fin.cases (hζ₀_inj.mono fun _ hn ↦ hn.1.2)
            (fun j ↦ (hU'_inj j).mono fun _ hn ↦ hn.1.1) i
        · intro i₁ i₂ n hn hEq
          induction i₁ using Fin.cases with
          | zero =>
            induction i₂ using Fin.cases with
            | zero => rfl
            | succ s =>
              simp only [ζ, Fin.cons_zero, Fin.cons_succ] at hEq
              obtain ⟨gs, hgs, hgss⟩ := hU'_ex_supp s n hn.1.1
              rw [← hEq] at hgss
              exact absurd hgss (hW₁_zero_at_ζ₀ gs hgs n hn)
          | succ r =>
            induction i₂ using Fin.cases with
            | zero =>
              simp only [ζ, Fin.cons_zero, Fin.cons_succ] at hEq
              obtain ⟨gr, hgr, hgrs⟩ := hU'_ex_supp r n hn.1.1
              rw [hEq] at hgrs
              exact absurd hgrs (hW₁_zero_at_ζ₀ gr hgr n hn)
            | succ s => exact congrArg Fin.succ (hU'_idx_inj r s n hn.1.1 hEq)
  obtain ⟨m, A₁, ζ, U, hA₁_p, hU_le, hU_sup, hU_disj, hU_ne, hU_ker, hU_not_supp,
      -, hU_inj, hU_idx_inj⟩ :=
    hind (Module.finrank ℚ W_rem) W_rem le_rfl rfl
  let S_piv : ℕ → Finset κ := fun n ↦
    if n ∈ A₁ then Finset.univ.image (fun i : Fin m ↦ ζ i n) else ∅
  have hS_piv_not : ∀ μ : κ, {n : ℕ | μ ∈ S_piv n} ∉ p := fun μ hmem ↦ by
    have hfin : {n : ℕ | μ ∈ S_piv n}.Finite := by
      have hcov : {n : ℕ | μ ∈ S_piv n} ⊆ ⋃ i : Fin m, {n : ℕ | n ∈ A₁ ∧ ζ i n = μ} := fun n hn ↦ by
        simp only [Set.mem_ofPred_eq, S_piv] at hn
        by_cases hnA : n ∈ A₁
        · rw [ite_eq_left hnA] at hn
          rcases Finset.mem_image.mp hn with ⟨i, _, hi⟩
          exact Set.mem_iUnion.mpr ⟨i, hnA, hi⟩
        · rw [ite_eq_right hnA] at hn; exact absurd hn (Finset.notMem_empty _)
      refine (Set.finite_iUnion fun i : Fin m ↦ ?_).subset hcov
      exact Set.Subsingleton.finite fun n₁ hn₁ n₂ hn₂ ↦
        hU_inj i hn₁.1 hn₂.1 (hn₁.2.trans hn₂.2.symm)
    exact (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp.isFree _ hfin hmem
  obtain ⟨Y_disj, hY_disj_p, hY_disjE, hY_disj_pair⟩ :=
    exists_mem_pairwise_disjoint_pivots hp S_piv hS_piv_not E
  let A_mov : Set ℕ := A₁ ∩ Y_disj
  refine ⟨m, A_mov, ζ, U, Filter.inter_mem hA₁_p hY_disj_p, hU_le, hU_sup, hU_disj, hU_ne,
    hU_ker, fun i i_star hlt g hg n hn ↦ hU_not_supp i i_star hlt g hg n hn.1, ?_, ?_⟩
  · intro i n hn
    refine Finset.disjoint_left.mp (hY_disjE n hn.2) ?_
    simp only [S_piv, ite_eq_left hn.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro i₁ i₂ n₁ hn₁ n₂ hn₂ hEq
    by_cases hn : n₁ = n₂
    · subst hn; exact ⟨hU_idx_inj i₁ i₂ n₁ hn₁.1 hEq, rfl⟩
    · have h1 : ζ i₁ n₁ ∈ S_piv n₁ := by
        simp only [S_piv, ite_eq_left hn₁.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
      have h2 : ζ i₂ n₂ ∈ S_piv n₂ := by
        simp only [S_piv, ite_eq_left hn₂.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₂)
      exact absurd (hEq ▸ h1) (Finset.disjoint_right.mp (hY_disj_pair hn₁.2 hn₂.2 hn) h2)

end MovingPivotDecomposition

end Papers.arxiv_2210_08688
