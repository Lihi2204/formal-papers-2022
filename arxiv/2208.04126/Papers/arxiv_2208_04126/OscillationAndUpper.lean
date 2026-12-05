module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04126.Normalization
public import Papers.arxiv_2208_04126.SumFunction

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillation Bounds and Upper Box Dimension of Generalized Affine FIFs

Establishes the basic monotonicity and supremum-minus-infimum properties of `oscillationOn` and
`levelOscillation`, proves the general graph box-dimension oscillation bounds,
derives the local oscillation recursion,
bounds the two-level oscillation sum $O_{k+q}(f, I)$ via the Perron root $\rho(M_k)$, and proves
the upper box-dimension bound
$\overline{\dim}_B \Gamma f \le \max\{1, 1 + \log \rho^* / \log N\}$.

## Main declarations

- `Papers.arxiv_2208_04126.oscillationOn_nonneg`, `Papers.arxiv_2208_04126.oscillationOn_mono`,
  `Papers.arxiv_2208_04126.oscillationOn_le_of_forall_dist_le`,
  `Papers.arxiv_2208_04126.oscillationOn_eq_sSup_sub`,
  `Papers.arxiv_2208_04126.levelOscillation_nonneg`,
  `Papers.arxiv_2208_04126.levelOscillation_monotone`.
- `Papers.arxiv_2208_04126.lowerBoxDim_graphOn_ge_liminf_levelOscillation`,
  `Papers.arxiv_2208_04126.upperBoxDim_graphOn_le_limsup_levelOscillation`.
- `Papers.arxiv_2208_04126.oscillationOn_sub_abs_mul_le`,
  `Papers.arxiv_2208_04126.oscillationOn_dyadicSubinterval_sub_le`,
  `Papers.arxiv_2208_04126.oscillationOn_subset_dyadicSubinterval_bounds`.
- `Papers.arxiv_2208_04126.levelOscillationVec_zero_eq_oscillationVec`,
  `Papers.arxiv_2208_04126.sum_levelOscillationVec_eq_levelOscillation`,
  `Papers.arxiv_2208_04126.levelOscillationVec_succ_le_upperScalingMatrix`,
  `Papers.arxiv_2208_04126.levelOscillation_add_le_of_notIdenticallyZero`,
  `Papers.arxiv_2208_04126.coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit`.

## Source correspondence

- `FIF-JR.tex` (Sections 4.1–4.2, lines 745–987):
  Lemma , Lemma , Corollary ,
  Corollary , Lemma , and Theorem .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped Matrix Topology

/-! ### Oscillation and Level-Oscillation API -/

section OscillationAPI

/-- Nonnegativity of `oscillationOn g U`. -/
theorem oscillationOn_nonneg (g : ℝ → ℝ) (U : Set ℝ) : 0 ≤ oscillationOn g U := by
  rw [oscillationOn_def]
  exact Real.sSup_nonneg <| by rintro d ⟨x', _, x'', _, rfl⟩; exact abs_nonneg _

/-- Monotonicity of `oscillationOn g` under set inclusion `U ⊆ V` when the difference set on `V`
is bounded above. -/
theorem oscillationOn_mono {g : ℝ → ℝ} {U V : Set ℝ} (hUV : U ⊆ V)
    (hV : BddAbove {d : ℝ | ∃ x' ∈ V, ∃ x'' ∈ V, |g x' - g x''| = d}) :
    oscillationOn g U ≤ oscillationOn g V := by
  by_cases hU : U.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hU
    rw [oscillationOn_def, oscillationOn_def]
    exact csSup_le_csSup hV ⟨0, x₀, hx₀, x₀, hx₀, by simp⟩
      fun d ⟨x', hx', x'', hx'', h⟩ ↦ ⟨x', hUV hx', x'', hUV hx'', h⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, oscillationOn_def]
    have hempty : {d : ℝ | ∃ x' ∈ (∅ : Set ℝ), ∃ x'' ∈ (∅ : Set ℝ), |g x' - g x''| = d} = ∅ := by
      ext d; simp
    rw [hempty, Real.sSup_empty]; exact oscillationOn_nonneg g V

/-- Uniform pairwise difference bound `|g x' - g x''| ≤ C` implies `oscillationOn g U ≤ C`
whenever `0 ≤ C`. -/
theorem oscillationOn_le_of_forall_dist_le {g : ℝ → ℝ} {U : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x' ∈ U, ∀ x'' ∈ U, |g x' - g x''| ≤ C) : oscillationOn g U ≤ C := by
  rw [oscillationOn_def]
  by_cases hne : {d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, |g x' - g x''| = d}.Nonempty
  · exact csSup_le hne fun d ⟨x', hx', x'', hx'', h'⟩ ↦ h' ▸ h x' hx' x'' hx''
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hC

private lemma abs_sub_le_sSup_sub_sInf_of_isCompact {S : Set ℝ} (hS : IsCompact S)
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) : |u - v| ≤ sSup S - sInf S := by
  have := le_csSup hS.bddAbove hu; have := csInf_le hS.bddBelow hu
  have := le_csSup hS.bddAbove hv; have := csInf_le hS.bddBelow hv
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma bddAbove_oscillationSet_of_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    BddAbove {d : ℝ | ∃ x' ∈ Icc a b, ∃ x'' ∈ Icc a b, |g x' - g x''| = d} := by
  by_cases hab : a ≤ b
  · exact ⟨sSup (g '' Icc a b) - sInf (g '' Icc a b), fun d ⟨x', hx', x'', hx'', h⟩ ↦
      h ▸ abs_sub_le_sSup_sub_sInf_of_isCompact (isCompact_Icc.image_of_continuousOn hg)
        ⟨x', hx', rfl⟩ ⟨x'', hx'', rfl⟩⟩
  · have hempty : {d : ℝ | ∃ x' ∈ Icc a b, ∃ x'' ∈ Icc a b, |g x' - g x''| = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hx', _, _, _⟩ ↦ hab (hx'.1.trans hx'.2)
    rw [hempty]; exact bddAbove_empty

/-- On a compact nonempty interval `[a, b]`, the oscillation of a continuous function equals
`sSup (g '' Icc a b) - sInf (g '' Icc a b)`. -/
theorem oscillationOn_eq_sSup_sub {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    oscillationOn g (Icc a b) = sSup (g '' Icc a b) - sInf (g '' Icc a b) := by
  have hcomp : IsCompact (g '' Icc a b) := isCompact_Icc.image_of_continuousOn hg
  have hne : (g '' Icc a b).Nonempty := (nonempty_Icc.mpr hab).image g
  obtain ⟨xmax, hxmax, hmax_eq⟩ := hcomp.sSup_mem hne
  obtain ⟨xmin, hxmin, hmin_eq⟩ := hcomp.sInf_mem hne
  have hle : sInf (g '' Icc a b) ≤ sSup (g '' Icc a b) :=
    csInf_le_csSup hne hcomp.bddBelow hcomp.bddAbove
  refine le_antisymm
    (oscillationOn_le_of_forall_dist_le (sub_nonneg.mpr hle) fun x' hx' x'' hx'' ↦
      abs_sub_le_sSup_sub_sInf_of_isCompact hcomp ⟨x', hx', rfl⟩ ⟨x'', hx'', rfl⟩) ?_
  have habs : |g xmax - g xmin| = sSup (g '' Icc a b) - sInf (g '' Icc a b) := by
    rw [hmax_eq, hmin_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [← habs, oscillationOn_def]
  exact le_csSup (bddAbove_oscillationSet_of_continuousOn hg) ⟨xmax, hxmax, xmin, hxmin, rfl⟩

private lemma dist_le_oscillationOn_of_continuousOn {g : ℝ → ℝ} {a b x' x'' : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hx' : x' ∈ Icc a b) (hx'' : x'' ∈ Icc a b) :
    |g x' - g x''| ≤ oscillationOn g (Icc a b) := by
  rw [oscillationOn_def]
  exact le_csSup (bddAbove_oscillationSet_of_continuousOn hg) ⟨x', hx', x'', hx'', rfl⟩

private lemma sum_Ico_sub_of_le (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a (b + 1), (f (m + 1) - f m) = f (b + 1) - f a := by
  induction hab with
  | refl => simp
  | @step c hle ih => rw [Finset.sum_Ico_succ_top (Nat.le_succ_of_le hle), ih]; ring

/-- Nonnegativity of `levelOscillation N g a b k`. -/
theorem levelOscillation_nonneg (N : ℕ) (g : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    0 ≤ levelOscillation N g a b k :=
  Finset.sum_nonneg fun j _ ↦ oscillationOn_nonneg g (subinterval N a b k j)

private lemma subinterval_endpoints_le' {N : ℕ} {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) :
    a + (j : ℝ) / (N : ℝ) ^ k * (b - a) ≤ a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a) := by
  have hfrac : (j : ℝ) / (N : ℝ) ^ k ≤ ((j : ℝ) + 1) / (N : ℝ) ^ k :=
    div_le_div_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg N) k)
  linarith [mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hab)]
private lemma subinterval_subset_Icc' {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) : subinterval N a b k j ⊆ Icc a b := by
  rw [subinterval_def]
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hj_nonneg : 0 ≤ (j : ℝ) / (N : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hNk_pos.le
  have hj_le_one : ((j : ℝ) + 1) / (N : ℝ) ^ k ≤ 1 := by
    rw [div_le_one hNk_pos]; exact_mod_cast (j.isLt : j.val + 1 ≤ N ^ k)
  exact Icc_subset_Icc (by linarith [mul_nonneg hj_nonneg (sub_nonneg.mpr hab)])
    (by linarith [mul_le_of_le_one_left (sub_nonneg.mpr hab) hj_le_one])
private lemma oscillationOn_subinterval_le_sum_succ {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (k : ℕ) (ℓ : Fin (N ^ k)) :
    oscillationOn g (subinterval N a b k ℓ) ≤
      ∑ m : Fin N, oscillationOn g (subinterval N a b (k + 1)
        ((finProdFinEquiv.trans (finCongr (pow_succ N k).symm)) (ℓ, m))) := by
  have _ : NeZero N := ⟨by omega⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk_ne : (N : ℝ) ^ k ≠ 0 := (pow_pos (Nat.cast_pos.mpr hN) k).ne'
  have hNk1_pos : (0 : ℝ) < (N : ℝ) ^ (k + 1) := pow_pos (Nat.cast_pos.mpr hN) (k + 1)
  let u : ℕ → ℝ := fun m ↦ a + ((ℓ.val * N + m : ℕ) : ℝ) / (N : ℝ) ^ (k + 1) * (b - a)
  have hu_mono : Monotone u := fun m₁ m₂ hm12 ↦ by
    have hnum : ((ℓ.val * N + m₁ : ℕ) : ℝ) ≤ ((ℓ.val * N + m₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left hm12 (ℓ.val * N)
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnum hNk1_pos.le) (sub_nonneg.mpr hab)) a
  have hu0 : u 0 = a + (ℓ : ℝ) / (N : ℝ) ^ k * (b - a) := by
    dsimp [u]; rw [Nat.cast_mul, pow_succ]; field_simp [hN_ne, hNk_ne]
  have huN : u N = a + ((ℓ : ℝ) + 1) / (N : ℝ) ^ k * (b - a) := by
    dsimp [u]; rw [Nat.cast_add, Nat.cast_mul, pow_succ]; field_simp [hN_ne, hNk_ne]
  have hsub_u : ∀ m : Fin N,
      subinterval N a b (k + 1) ((finProdFinEquiv.trans (finCongr (pow_succ N k).symm)) (ℓ, m)) =
        Icc (u m.val) (u (m.val + 1)) := fun m ↦ by
    rw [subinterval_def]; dsimp [u, finProdFinEquiv]
    have h1 : (((m.val + N * ℓ.val : ℕ) : ℝ)) = ((ℓ.val * N + m.val : ℕ) : ℝ) := by norm_cast; ring
    have h2 : (((ℓ.val * N + m.val : ℕ) : ℝ) + 1) = ((ℓ.val * N + (m.val + 1) : ℕ) : ℝ) := by
      norm_cast
    rw [h1, h2]
  have hcont_m : ∀ m : Fin N, ContinuousOn g (Icc (u m.val) (u (m.val + 1))) := fun m ↦ by
    rw [← hsub_u m]; exact hg.mono (subinterval_subset_Icc' hN hab (k + 1) _)
  rw [subinterval_def, ← hu0, ← huN]
  refine oscillationOn_le_of_forall_dist_le
    (Finset.sum_nonneg fun m _ ↦ oscillationOn_nonneg g _) fun x' hx' x'' hx'' ↦ ?_
  have hpair : ∀ x y : ℝ, x ∈ Icc (u 0) (u N) → y ∈ Icc (u 0) (u N) → x ≤ y →
      |g y - g x| ≤ ∑ m : Fin N, oscillationOn g (Icc (u m.val) (u (m.val + 1))) := by
    intro x y hx hy hxy
    let uFin : Fin (N + 1) → ℝ := fun r ↦ u r.val
    obtain ⟨r₀, hr₀⟩ := mem_iUnion.mp ((Dynamics.iUnion_Icc_eq_Icc (p := uFin)
      (fun _ _ h ↦ hu_mono h)).symm ▸ hx : x ∈ ⋃ r : Fin N, Icc (uFin r.castSucc) (uFin r.succ))
    obtain ⟨r₁, hr₁⟩ := mem_iUnion.mp ((Dynamics.iUnion_Icc_eq_Icc (p := uFin)
      (fun _ _ h ↦ hu_mono h)).symm ▸ hy : y ∈ ⋃ r : Fin N, Icc (uFin r.castSucc) (uFin r.succ))
    dsimp [uFin] at hr₀ hr₁
    by_cases hr_lt : r₁ < r₀
    · rw [le_antisymm hxy (hr₁.2.trans ((hu_mono (Nat.succ_le_of_lt hr_lt)).trans hr₀.1)),
        sub_self, abs_zero]
      exact Finset.sum_nonneg fun m _ ↦ oscillationOn_nonneg g _
    · push Not at hr_lt
      let w : ℕ → ℝ := fun m ↦ if m ≤ r₀.val then x else if r₁.val < m then y else u m
      have hw_start : w r₀.val = x := by simp [w]
      have hw_end : w (r₁.val + 1) = y := by
        dsimp [w]; split_ifs with h1 h2 <;> [omega; rfl; omega]
      have hterm_le : ∀ m ∈ Finset.Ico r₀.val (r₁.val + 1),
          |g (w (m + 1)) - g (w m)| ≤ oscillationOn g (Icc (u m) (u (m + 1))) := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        have hwm : w m ∈ Icc (u m) (u (m + 1)) := by
          dsimp [w]; split_ifs with h1 h2
          · obtain rfl := Nat.le_antisymm h1 hm.1; exact hr₀
          · omega
          · exact ⟨le_rfl, hu_mono (Nat.le_succ m)⟩
        have hwm1 : w (m + 1) ∈ Icc (u m) (u (m + 1)) := by
          dsimp [w]; split_ifs with h1 h2
          · omega
          · obtain rfl : m = r₁.val := by omega
            exact hr₁
          · exact ⟨hu_mono (Nat.le_succ m), le_rfl⟩
        exact dist_le_oscillationOn_of_continuousOn
          (hcont_m ⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hm.2) r₁.isLt⟩) hwm1 hwm
      calc |g y - g x|
          = |∑ m ∈ Finset.Ico r₀.val (r₁.val + 1), (g (w (m + 1)) - g (w m))| := by
            rw [sum_Ico_sub_of_le (fun m ↦ g (w m)) hr_lt, hw_end, hw_start]
        _ ≤ ∑ m ∈ Finset.Ico r₀.val (r₁.val + 1), |g (w (m + 1)) - g (w m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico r₀.val (r₁.val + 1),
              oscillationOn g (Icc (u m) (u (m + 1))) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ m : Fin N, oscillationOn g (Icc (u m.val) (u (m.val + 1))) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
              rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
              (fun _ _ _ ↦ oscillationOn_nonneg g _)).trans_eq
              (Fin.sum_univ_eq_sum_range (fun m ↦ oscillationOn g (Icc (u m) (u (m + 1)))) N).symm
  rw [Finset.sum_congr rfl fun m _ ↦ congrArg (oscillationOn g) (hsub_u m)]
  rcases le_total x' x'' with hle | hle
  · rw [abs_sub_comm]; exact hpair x' x'' hx' hx'' hle
  · exact hpair x'' x' hx'' hx' hle

private lemma levelOscillation_succ_le {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (k : ℕ) :
    levelOscillation N g a b k ≤ levelOscillation N g a b (k + 1) := by
  rw [levelOscillation_def, levelOscillation_def]
  refine (Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
    oscillationOn_subinterval_le_sum_succ hN hab hg k ℓ).trans_eq ?_
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (finProdFinEquiv.trans (finCongr (pow_succ N k).symm))
    (fun j ↦ oscillationOn g (subinterval N a b (k + 1) j))

/-- Monotonicity of `levelOscillation N g a b k` in `k` (, preamble). -/
theorem levelOscillation_monotone {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) {k m : ℕ} (hkm : k ≤ m) :
    levelOscillation N g a b k ≤ levelOscillation N g a b m := by
  induction hkm with
  | refl => exact le_rfl
  | @step n _ ih => exact ih.trans (levelOscillation_succ_le hN hab hg n)

end OscillationAPI

/-! ### Box Dimension Bounds via Level Oscillation -/

section BoxDimLevelOscillation

private lemma unitSubinterval_eq_Icc_scale {N : ℕ} (k : ℕ) (j : Fin (N ^ k)) :
    let ε : ℝ := (N : ℝ) ^ (-(k : ℤ))
    unitSubinterval N k j = Icc ((j.val : ℝ) * ε) (((j.val : ℝ) + 1) * ε) := by
  intro ε; rw [unitSubinterval_def, subinterval_def]
  have hε : ε = ((N : ℝ) ^ k)⁻¹ := by dsimp [ε]; rw [zpow_neg, zpow_natCast]
  simp only [zero_add, sub_zero, mul_one, hε, div_eq_mul_inv]
private lemma graphOn_unit_isBounded {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Bornology.IsBounded (graphOn 0 1 g) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hg)).isBounded
private lemma graphOn_unit_nonempty (g : ℝ → ℝ) : (graphOn 0 1 g).Nonempty :=
  ⟨(0, g 0), (0 : ℝ), left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1), rfl⟩
private lemma oscillationOn_unitSubinterval_eq {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (k : ℕ) (j : Fin (N ^ k)) :
    oscillationOn g (unitSubinterval N k j) =
      sSup (g '' unitSubinterval N k j) - sInf (g '' unitSubinterval N k j) := by
  have hab := subinterval_endpoints_le' (zero_le_one : (0 : ℝ) ≤ 1) k j
  have hsub := unitSubinterval_subset_Icc hN k j
  rw [unitSubinterval_def, subinterval_def] at hsub ⊢
  exact oscillationOn_eq_sSup_sub hab (hg.mono hsub)
private lemma isCompact_image_unitSubinterval {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (k : ℕ) (j : Fin (N ^ k)) :
    IsCompact (g '' unitSubinterval N k j) := by
  have hsub := unitSubinterval_subset_Icc hN k j
  rw [unitSubinterval_def] at hsub ⊢
  exact (isCompact_subinterval N 0 1 k j).image_of_continuousOn (hg.mono hsub)

private lemma coordSquareCount_graphOn_lower_bound {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (k : ℕ) :
    ((N ^ (k + 1) : ℕ) : ℝ) * (levelOscillation N g 0 1 (k + 1) + 1) ≤
      4 * (coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  let K : ℕ := N ^ (k + 1)
  let ε : ℝ := (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hε_pos : 0 < ε := zpow_pos (Nat.cast_pos.mpr hN1) _
  let S_all : Set (ℤ × ℤ) := {p : ℤ × ℤ | (coordSquare ε p ∩ graphOn 0 1 g).Nonempty}
  have hS_fin : S_all.Finite := by
    rcases (graphOn_unit_isBounded hg).subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
    let B : ℤ := ⌈(|R| + 1) / ε⌉ + 1
    refine (Finset.finite_toSet (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B)).subset ?_
    rintro ⟨p₁, p₂⟩ ⟨⟨a, b⟩, hsq, hgr⟩
    have hball := hR hgr
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hball
    dsimp at hball; rw [sub_zero, sub_zero] at hball
    rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc] at hsq
    have hbnd : ∀ {z : ℝ} {m : ℤ}, |z| ≤ |R| → (m : ℝ) * ε ≤ z → z ≤ ((m : ℝ) + 1) * ε →
        m ∈ Finset.Icc (-B) B := fun {z m} hz hlo hhi ↦ by
      rw [Finset.mem_Icc]
      have := Int.le_ceil ((|R| + 1) / ε)
      have hlow : -((|R| + 1) / ε) < (m : ℝ) + 1 := by
        rw [← neg_div, div_lt_iff₀ hε_pos]; have := (abs_le.mp hz).1; linarith
      have hhigh : (m : ℝ) ≤ (|R| + 1) / ε := by
        rw [le_div_iff₀ hε_pos]; have := abs_le.mp hz; nlinarith
      refine ⟨(Int.cast_le (R := ℝ)).mp ?_, (Int.cast_le (R := ℝ)).mp ?_⟩ <;>
        (dsimp [B]; push_cast; linarith)
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨hbnd ((le_max_left _ _).trans (hball.trans (le_abs_self R))) hsq.1.1 hsq.1.2,
      hbnd ((le_max_right _ _).trans (hball.trans (le_abs_self R))) hsq.2.1 hsq.2.2⟩
  let fiber : Fin K → Set ℤ := fun j ↦ {p₂ : ℤ | ((j.val : ℤ), p₂) ∈ S_all}
  have hfiber_fin : ∀ j : Fin K, (fiber j).Finite := fun j ↦
    (hS_fin.image Prod.snd).subset fun p₂ hp₂ ↦ ⟨((j.val : ℤ), p₂), hp₂, rfl⟩
  have hsum_ncard : ∑ j : Fin K, ((fiber j).ncard : ℝ) ≤ (S_all.ncard : ℝ) := by
    let sigFin : Finset (Σ _ : Fin K, ℤ) := Finset.univ.sigma fun j ↦ (hfiber_fin j).toFinset
    let emb : (Σ _ : Fin K, ℤ) → ℤ × ℤ := fun q ↦ ((q.1.val : ℤ), q.2)
    have hemb_inj : Set.InjOn emb (sigFin : Set (Σ _ : Fin K, ℤ)) := by
      rintro ⟨j₁, p₁⟩ _ ⟨j₂, p₂⟩ _ h
      exact Sigma.ext (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst h)))
        (heq_of_eq (congrArg Prod.snd h))
    have hrange_sub : ((sigFin.image emb : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ S_all := by
      rintro _ hmem
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨⟨j, p₂⟩, hmem_sig, rfl⟩
      dsimp [sigFin] at hmem_sig; rw [Finset.mem_sigma, Set.Finite.mem_toFinset] at hmem_sig
      exact hmem_sig.2
    have hcard_le : sigFin.card ≤ S_all.ncard := by
      have h1 : ((sigFin.image emb : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).ncard = sigFin.card := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hemb_inj]
      exact h1 ▸ Set.ncard_le_ncard hrange_sub hS_fin
    have hsig_card : sigFin.card = ∑ j : Fin K, (fiber j).ncard := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hsig_card] at hcard_le; exact_mod_cast hcard_le
  have hfiber_one : ∀ j : Fin K, (1 : ℝ) ≤ ((fiber j).ncard : ℝ) := fun j ↦ by
    obtain ⟨x, hx⟩ := unitSubinterval_nonempty hN1 (k + 1) j
    have hx_Icc : x ∈ Icc ((j.val : ℝ) * ε) (((j.val : ℝ) + 1) * ε) := by
      rwa [unitSubinterval_eq_Icc_scale (k + 1) j] at hx
    have hp₂_mem : (⌊g x / ε⌋ : ℤ) ∈ fiber j :=
      ⟨(x, g x), by
        rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc]
        exact ⟨hx_Icc, ⟨(le_div_iff₀ hε_pos).mp (Int.floor_le _),
          (div_lt_iff₀ hε_pos).mp (Int.lt_floor_add_one _) |>.le⟩⟩,
        ⟨x, unitSubinterval_subset_Icc hN1 (k + 1) j hx, rfl⟩⟩
    exact Nat.one_le_cast.mpr ((Set.ncard_pos (hfiber_fin j)).mpr ⟨_, hp₂_mem⟩)
  have hfiber_osc : ∀ j : Fin K,
      oscillationOn g (unitSubinterval N (k + 1) j) / ε - 2 ≤ ((fiber j).ncard : ℝ) := fun j ↦ by
    have hsub := unitSubinterval_subset_Icc hN1 (k + 1) j
    have hcomp_img := isCompact_image_unitSubinterval hN1 hg (k + 1) j
    have hne_img := (unitSubinterval_nonempty hN1 (k + 1) j).image g
    obtain ⟨xmax, hxmax, hmax_eq⟩ := hcomp_img.sSup_mem hne_img
    obtain ⟨xmin, hxmin, hmin_eq⟩ := hcomp_img.sInf_mem hne_img
    let m_j : ℝ := sInf (g '' unitSubinterval N (k + 1) j)
    let M_j : ℝ := sSup (g '' unitSubinterval N (k + 1) j)
    let lo : ℤ := ⌈m_j / ε⌉; let hi : ℤ := ⌊M_j / ε⌋ - 1
    have hbox_sub : ((Finset.Icc lo hi : Finset ℤ) : Set ℤ) ⊆ fiber j := by
      intro p₂ hp₂; rw [Finset.mem_coe, Finset.mem_Icc] at hp₂
      have hy_lo : m_j ≤ (p₂ : ℝ) * ε :=
        (div_le_iff₀ hε_pos).mp ((Int.le_ceil _).trans (Int.cast_le.mpr hp₂.1))
      have hy_hi : (p₂ : ℝ) * ε ≤ M_j := by
        have h1 : (p₂ : ℝ) ≤ (hi : ℝ) := Int.cast_le.mpr hp₂.2
        have := Int.floor_le (M_j / ε); dsimp [hi] at h1; push_cast at h1
        have := (le_div_iff₀ hε_pos).mp (by linarith : (p₂ : ℝ) ≤ M_j / ε); linarith
      have hsub_mm : uIcc xmin xmax ⊆ unitSubinterval N (k + 1) j := by
        rw [unitSubinterval_def, subinterval_def] at hxmin hxmax ⊢
        exact Icc_subset_Icc (le_min hxmin.1 hxmax.1) (max_le hxmin.2 hxmax.2)
      have hivt := intermediate_value_uIcc (hg.mono (hsub_mm.trans hsub))
      rw [hmin_eq, hmax_eq] at hivt
      obtain ⟨x, hx_I, hgx⟩ := (image_mono hsub_mm) (hivt (Icc_subset_uIcc ⟨hy_lo, hy_hi⟩))
      refine ⟨(x, g x), ?_, ⟨x, hsub hx_I, rfl⟩⟩
      have hx_scale : x ∈ Icc ((j.val : ℝ) * ε) (((j.val : ℝ) + 1) * ε) := by
        rwa [unitSubinterval_eq_Icc_scale (k + 1) j] at hx_I
      rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc, hgx]; exact ⟨hx_scale, ⟨le_rfl, by linarith⟩⟩
    have hcard_le : ((Finset.Icc lo hi).card : ℝ) ≤ ((fiber j).ncard : ℝ) := by
      have h1 := Set.ncard_le_ncard hbox_sub (hfiber_fin j)
      rw [Set.ncard_coe_finset] at h1; exact Nat.cast_le.mpr h1
    have hcard_ge : oscillationOn g (unitSubinterval N (k + 1) j) / ε - 2 ≤
        ((Finset.Icc lo hi).card : ℝ) := by
      rw [oscillationOn_unitSubinterval_eq hN1 hg (k + 1) j, Int.card_Icc]
      have htoNat : ((hi + 1 - lo : ℤ) : ℝ) ≤ (((hi + 1 - lo).toNat : ℕ) : ℝ) := by
        exact_mod_cast Int.self_le_toNat (hi + 1 - lo)
      have := Int.ceil_lt_add_one (m_j / ε); have := Int.sub_one_lt_floor (M_j / ε)
      have h3 : (M_j - m_j) / ε - 2 < ((hi + 1 - lo : ℤ) : ℝ) := by
        dsimp [hi, lo]; push_cast; rw [sub_div M_j m_j ε]; linarith
      exact h3.le.trans htoNat
    exact hcard_ge.trans hcard_le
  rw [coordSquareCount_def]
  have hN_ge_K : (K : ℝ) ≤ (S_all.ncard : ℝ) :=
    (by simp [Finset.sum_const, nsmul_eq_mul] : (K : ℝ) = ∑ _j : Fin K, (1 : ℝ)).trans_le
      ((Finset.sum_le_sum fun j _ ↦ hfiber_one j).trans hsum_ncard)
  have hdiv_eq : (∑ j : Fin K, oscillationOn g (unitSubinterval N (k + 1) j)) / ε =
      (K : ℝ) * levelOscillation N g 0 1 (k + 1) := by
    rw [div_eq_mul_inv, mul_comm, levelOscillation_def]
    simp only [unitSubinterval_def]; congr 1
    dsimp [ε, K]; rw [zpow_neg, inv_inv, Nat.cast_pow]; rfl
  have hN_ge_osc :
      (K : ℝ) * levelOscillation N g 0 1 (k + 1) - 2 * (K : ℝ) ≤ (S_all.ncard : ℝ) := by
    have heq : (K : ℝ) * levelOscillation N g 0 1 (k + 1) - 2 * (K : ℝ) =
        ∑ j : Fin K, (oscillationOn g (unitSubinterval N (k + 1) j) / ε - 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hdiv_eq]; ring
    rw [heq]; exact (Finset.sum_le_sum fun j _ ↦ hfiber_osc j).trans hsum_ncard
  dsimp [S_all, K, ε] at hN_ge_K hN_ge_osc ⊢; push_cast at hN_ge_K hN_ge_osc ⊢; linarith
private lemma coordSquareCount_graphOn_upper_bound {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (k : ℕ) :
    (coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) : ℝ) ≤
      12 * ((N ^ (k + 1) : ℕ) : ℝ) * (levelOscillation N g 0 1 (k + 1) + 1) := by
  have hN1 : 1 ≤ N := by omega
  let K : ℕ := N ^ (k + 1)
  let ε : ℝ := (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hε_pos : 0 < ε := zpow_pos (Nat.cast_pos.mpr hN1) _
  let m_of : Fin K → ℝ := fun j ↦ sInf (g '' unitSubinterval N (k + 1) j)
  let M_of : Fin K → ℝ := fun j ↦ sSup (g '' unitSubinterval N (k + 1) j)
  let boxFin : Fin K → Finset (ℤ × ℤ) := fun j ↦
    Finset.Icc ((j.val : ℤ) - 1) ((j.val : ℤ) + 1) ×ˢ
      Finset.Icc (⌊m_of j / ε⌋ - 1) ⌈M_of j / ε⌉
  have hsub : {p : ℤ × ℤ | (coordSquare ε p ∩ graphOn 0 1 g).Nonempty} ⊆
      ⋃ j : Fin K, (boxFin j : Set (ℤ × ℤ)) := by
    rintro ⟨p₁, p₂⟩ ⟨⟨x, y⟩, hsq, t, ht01, hty⟩
    obtain ⟨rfl, rfl⟩ : t = x ∧ g t = y := ⟨congrArg Prod.fst hty, congrArg Prod.snd hty⟩
    obtain ⟨j, hj⟩ := exists_mem_unitSubinterval hN1 (k + 1) ht01
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc] at hsq; dsimp only at hsq
    have ht_scale : t ∈ Icc ((j.val : ℝ) * ε) (((j.val : ℝ) + 1) * ε) := by
      rwa [unitSubinterval_eq_Icc_scale (k + 1) j] at hj
    have hcomp_img := isCompact_image_unitSubinterval hN1 hg (k + 1) j
    have hm_le : m_of j ≤ g t := csInf_le hcomp_img.bddBelow ⟨t, hj, rfl⟩
    have hM_ge : g t ≤ M_of j := le_csSup hcomp_img.bddAbove ⟨t, hj, rfl⟩
    simp only [boxFin, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← Int.cast_le (R := ℝ), Int.cast_sub, Int.cast_one, Int.cast_natCast]
      have := (mul_le_mul_iff_of_pos_right hε_pos).mp (ht_scale.1.trans hsq.1.2); linarith
    · rw [← Int.cast_le (R := ℝ), Int.cast_add, Int.cast_one, Int.cast_natCast]
      have := (mul_le_mul_iff_of_pos_right hε_pos).mp (hsq.1.1.trans ht_scale.2); linarith
    · rw [← Int.cast_le (R := ℝ), Int.cast_sub, Int.cast_one]
      have := Int.floor_le (m_of j / ε); have := div_le_div_of_nonneg_right hm_le hε_pos.le
      have := (div_le_iff₀ hε_pos).mpr hsq.2.2; linarith
    · rw [← Int.cast_le (R := ℝ)]
      exact (((le_div_iff₀ hε_pos).mpr hsq.2.1).trans
        (div_le_div_of_nonneg_right hM_ge hε_pos.le)).trans (Int.le_ceil _)
  have hbox_card : ∀ j : Fin K,
      ((boxFin j).card : ℝ) ≤ 3 * ((K : ℝ) * oscillationOn g (unitSubinterval N (k + 1) j) + 4) :=
    fun j ↦ by
      have hcomp_img := isCompact_image_unitSubinterval hN1 hg (k + 1) j
      have hmM : m_of j ≤ M_of j := csInf_le_csSup
        ((unitSubinterval_nonempty hN1 (k + 1) j).image g) hcomp_img.bddBelow hcomp_img.bddAbove
      have hcard1 : (Finset.Icc ((j.val : ℤ) - 1) ((j.val : ℤ) + 1)).card = 3 := by
        rw [Int.card_Icc]; have : ((j.val : ℤ) + 1 + 1 - ((j.val : ℤ) - 1)) = 3 := by ring
        rw [this]; rfl
      have hcard2 : ((Finset.Icc (⌊m_of j / ε⌋ - 1) ⌈M_of j / ε⌉).card : ℝ) ≤
          (K : ℝ) * oscillationOn g (unitSubinterval N (k + 1) j) + 4 := by
        rw [oscillationOn_unitSubinterval_eq hN1 hg (k + 1) j, Int.card_Icc]
        have := Int.ceil_lt_add_one (M_of j / ε); have := Int.sub_one_lt_floor (m_of j / ε)
        have hgap_lt : ((⌈M_of j / ε⌉ + 1 - (⌊m_of j / ε⌋ - 1) : ℤ) : ℝ) <
            (M_of j - m_of j) / ε + 4 := by push_cast; rw [sub_div]; linarith
        have hnonneg_int : 0 ≤ ⌈M_of j / ε⌉ + 1 - (⌊m_of j / ε⌋ - 1) := by
          rw [← Int.cast_le (R := ℝ)]; push_cast
          have := div_le_div_of_nonneg_right hmM hε_pos.le
          linarith [Int.le_ceil (M_of j / ε), Int.floor_le (m_of j / ε)]
        have hcast_toNat : (((⌈M_of j / ε⌉ + 1 - (⌊m_of j / ε⌋ - 1)).toNat : ℕ) : ℝ) =
            ((⌈M_of j / ε⌉ + 1 - (⌊m_of j / ε⌋ - 1) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg_int
        have hdiv_eq : (M_of j - m_of j) / ε = (K : ℝ) * (M_of j - m_of j) := by
          rw [div_eq_mul_inv, mul_comm]; congr 1
          dsimp [ε, K]; rw [zpow_neg, inv_inv, Nat.cast_pow]; rfl
        linarith
      dsimp [boxFin]; rw [Finset.card_product, hcard1, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hcard2 (by norm_num)
  rw [coordSquareCount_def]
  have hncard_le : ({p : ℤ × ℤ | (coordSquare ε p ∩ graphOn 0 1 g).Nonempty}.ncard : ℝ) ≤
      ∑ j : Fin K, ((boxFin j).card : ℝ) := by
    have huniv : (⋃ j : Fin K, (boxFin j : Set (ℤ × ℤ))) =
        ⋃ j ∈ Finset.univ, (boxFin j : Set (ℤ × ℤ)) := by ext x; simp
    have h1 : {p : ℤ × ℤ | (coordSquare ε p ∩ graphOn 0 1 g).Nonempty}.ncard ≤
        ∑ j : Fin K, (boxFin j).card := by
      calc {p : ℤ × ℤ | (coordSquare ε p ∩ graphOn 0 1 g).Nonempty}.ncard
          ≤ (⋃ j : Fin K, (boxFin j : Set (ℤ × ℤ))).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_iUnion fun j ↦ Finset.finite_toSet (boxFin j))
        _ = (⋃ j ∈ Finset.univ, (boxFin j : Set (ℤ × ℤ))).ncard := by rw [huniv]
        _ ≤ ∑ j : Fin K, (boxFin j : Set (ℤ × ℤ)).ncard :=
            Finset.set_ncard_biUnion_le Finset.univ (fun j : Fin K ↦ (boxFin j : Set (ℤ × ℤ)))
        _ = ∑ j : Fin K, (boxFin j).card :=
            Finset.sum_congr rfl fun j _ ↦ Set.ncard_coe_finset (boxFin j)
    exact_mod_cast h1
  have hsum_box : ∑ j : Fin K, ((boxFin j).card : ℝ) ≤
      3 * ((K : ℝ) * levelOscillation N g 0 1 (k + 1) + 4 * (K : ℝ)) := by
    refine (Finset.sum_le_sum fun j _ ↦ hbox_card j).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, levelOscillation_def]
    simp only [unitSubinterval_def]; ring
  have := levelOscillation_nonneg N g 0 1 (k + 1); have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  exact hncard_le.trans (hsum_box.trans (by nlinarith))
private lemma liminf_nat_shift_clean {a : ℕ → ℝ} {M₁ M₂ : ℝ}
    (ha : ∀ n : ℕ, M₁ ≤ a n ∧ a n ≤ M₂) (d : ℕ) :
    liminf a atTop = liminf (fun k : ℕ ↦ a (k + d)) atTop := by
  have hba : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨M₁, eventually_map.mpr (Eventually.of_forall fun n ↦ (ha n).1)⟩
  have hca : IsCoboundedUnder (· ≥ ·) atTop a := IsBoundedUnder.isCoboundedUnder_ge
    ⟨M₂, eventually_map.mpr (Eventually.of_forall fun n ↦ (ha n).2)⟩
  have hbs : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ a (k + d)) :=
    ⟨M₁, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha (k + d)).1)⟩
  have hcs : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ a (k + d)) :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨M₂, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha (k + d)).2)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le hcs ?_
    filter_upwards [(tendsto_add_atTop_nat d).eventually (eventually_lt_of_lt_liminf hb hba)]
      with k hk using le_of_lt hk
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le hca ?_
    filter_upwards [(tendsto_sub_atTop_nat d).eventually (eventually_lt_of_lt_liminf hb hbs),
      eventually_ge_atTop d] with n hn hd
    rw [Nat.sub_add_cancel hd] at hn; exact le_of_lt hn
private lemma limsup_nat_shift_clean {a : ℕ → ℝ} {M₁ M₂ : ℝ}
    (ha : ∀ n : ℕ, M₁ ≤ a n ∧ a n ≤ M₂) (d : ℕ) :
    limsup a atTop = limsup (fun k : ℕ ↦ a (k + d)) atTop := by
  have hba : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨M₂, eventually_map.mpr (Eventually.of_forall fun n ↦ (ha n).2)⟩
  have hca : IsCoboundedUnder (· ≤ ·) atTop a := IsBoundedUnder.isCoboundedUnder_le
    ⟨M₁, eventually_map.mpr (Eventually.of_forall fun n ↦ (ha n).1)⟩
  have hbs : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ a (k + d)) :=
    ⟨M₂, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha (k + d)).2)⟩
  have hcs : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ a (k + d)) :=
    IsBoundedUnder.isCoboundedUnder_le
      ⟨M₁, eventually_map.mpr (Eventually.of_forall fun k ↦ (ha (k + d)).1)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ limsup_le_of_le hca ?_
    filter_upwards [(tendsto_sub_atTop_nat d).eventually (eventually_lt_of_limsup_lt hb hbs),
      eventually_ge_atTop d] with n hn hd
    rw [Nat.sub_add_cancel hd] at hn; exact le_of_lt hn
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ limsup_le_of_le hcs ?_
    filter_upwards [(tendsto_add_atTop_nat d).eventually (eventually_lt_of_limsup_lt hb hba)]
      with k hk using le_of_lt hk
private lemma tendsto_const_div_nat_add_one_mul_log {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c / (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))))
private lemma liminf_tendsto_add {u v : ℕ → ℝ} {c M₁ M₂ : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) (hv : ∀ k : ℕ, M₁ ≤ v k ∧ v k ≤ M₂) :
    c + liminf v atTop ≤ liminf (fun k : ℕ ↦ u k + v k) atTop := by
  have hv_bdd : IsBoundedUnder (· ≥ ·) atTop v :=
    ⟨M₁, eventually_map.mpr (Eventually.of_forall fun k ↦ (hv k).1)⟩
  obtain ⟨Bu, hBu⟩ := hu.isBoundedUnder_le
  have huv_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ u k + v k) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨Bu + M₂, eventually_map.mpr
      (by filter_upwards [eventually_map.mp hBu] with k hk; linarith [(hv k).2])⟩
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  set δ : ℝ := (c + liminf v atTop - b) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hb)
  refine le_liminf_of_le huv_cobdd ?_
  filter_upwards [(tendsto_order.1 hu).1 (c - δ) (by linarith),
    eventually_lt_of_lt_liminf (by linarith : liminf v atTop - δ < liminf v atTop) hv_bdd]
    with k h1 h2; dsimp [δ] at h1 h2; linarith
private lemma limsup_tendsto_add {u v : ℕ → ℝ} {c M₁ M₂ : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) (hv : ∀ k : ℕ, M₁ ≤ v k ∧ v k ≤ M₂) :
    limsup (fun k : ℕ ↦ u k + v k) atTop ≤ c + limsup v atTop := by
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v :=
    ⟨M₂, eventually_map.mpr (Eventually.of_forall fun k ↦ (hv k).2)⟩
  obtain ⟨Bu, hBu⟩ := hu.isBoundedUnder_ge
  have huv_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ u k + v k) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨Bu + M₁, eventually_map.mpr
      (by filter_upwards [eventually_map.mp hBu] with k hk; linarith [(hv k).1])⟩
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  set δ : ℝ := (b - (c + limsup v atTop)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hb)
  refine limsup_le_of_le huv_cobdd ?_
  filter_upwards [(tendsto_order.1 hu).2 (c + δ) (by linarith),
    eventually_lt_of_limsup_lt (by linarith : limsup v atTop < limsup v atTop + δ) hv_bdd]
    with k h1 h2; dsimp [δ] at h1 h2; linarith
private lemma log_levelOscillation_div_bounded {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    ∃ M : ℝ, ∀ k : ℕ,
      0 ≤ Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N) ∧
        Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N) ≤ M := by
  have hN1 : 1 ≤ N := by omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let C : ℝ := oscillationOn g (Icc 0 1)
  have hC_nn : 0 ≤ C := oscillationOn_nonneg g (Icc 0 1)
  refine ⟨1 + Real.log (C + 1) / Real.log N, fun k ↦ ?_⟩
  have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
  have hosc_nn := levelOscillation_nonneg N g 0 1 (k + 1)
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hden_pos.le, ?_⟩
  have hosc_le : levelOscillation N g 0 1 (k + 1) ≤ ((N ^ (k + 1) : ℕ) : ℝ) * C := by
    rw [levelOscillation_def]
    refine (Finset.sum_le_sum fun j _ ↦ oscillationOn_mono
      (subinterval_subset_Icc' hN1 zero_le_one (k + 1) j)
      (bddAbove_oscillationSet_of_continuousOn hg)).trans_eq ?_
    dsimp [C]; simp [Finset.sum_const, nsmul_eq_mul]
  have hK_pos : (0 : ℝ) < ((N ^ (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hN1 (k + 1))
  have h1_le_K : (1 : ℝ) ≤ ((N ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos hN1 (k + 1)
  have hlog_le := Real.log_le_log (by linarith) (by nlinarith :
    levelOscillation N g 0 1 (k + 1) + 1 ≤ ((N ^ (k + 1) : ℕ) : ℝ) * (C + 1))
  rw [Real.log_mul hK_pos.ne' (by linarith), Nat.cast_pow, Real.log_pow, div_le_iff₀ hden_pos] at *
  have hmul : (1 + Real.log (C + 1) / Real.log N) * (((k + 1 : ℕ) : ℝ) * Real.log N) =
      ((k + 1 : ℕ) : ℝ) * Real.log N + ((k + 1 : ℕ) : ℝ) * Real.log (C + 1) := by
    field_simp [hlogN_pos.ne']
  have h1_le_k1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  linarith [mul_le_mul_of_nonneg_right h1_le_k1 (Real.log_nonneg (by linarith : 1 ≤ C + 1))]
private lemma log_coordSquareCount_seq_bounded {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    ∃ M : ℝ, ∀ n : ℕ,
      0 ≤ Real.log (coordSquareCount ((N : ℝ) ^ (-(n : ℤ))) (graphOn 0 1 g) : ℝ) /
        ((n : ℝ) * Real.log N) ∧
      Real.log (coordSquareCount ((N : ℝ) ^ (-(n : ℤ))) (graphOn 0 1 g) : ℝ) /
        ((n : ℝ) * Real.log N) ≤ M := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨M₀, hM₀⟩ := log_levelOscillation_div_bounded hN hg
  let M : ℝ := M₀ + 1 + Real.log 12 / Real.log N
  have hM_nn : 0 ≤ M := by
    have := (hM₀ 0).1.trans (hM₀ 0).2
    have := div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12)) hlogN_pos.le
    dsimp [M]; linarith
  refine ⟨M, fun n ↦ ?_⟩
  cases n with
  | zero => simp [hM_nn]
  | succ k =>
    have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
    have hosc_nn := levelOscillation_nonneg N g 0 1 (k + 1)
    have hK_pos : (0 : ℝ) < ((N ^ (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) (k + 1))
    have h1_le_K : (1 : ℝ) ≤ ((N ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) (k + 1)
    have hcnt_ge1 : (1 : ℝ) ≤
        (coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) : ℝ) := by
      have h1 := coordSquareCount_graphOn_lower_bound hN hg k
      refine Nat.one_le_cast.mpr ?_; by_contra h0; push Not at h0
      have h0' : coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) = 0 := by omega
      rw [h0', Nat.cast_zero] at h1; nlinarith
    refine ⟨div_nonneg (Real.log_nonneg hcnt_ge1) hden_pos.le, ?_⟩
    have hlog_le := Real.log_le_log (by linarith) (coordSquareCount_graphOn_upper_bound hN hg k)
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) hK_pos.ne',
      Nat.cast_pow, Real.log_pow, div_le_iff₀ hden_pos] at *
    have h1_le_k1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hosc_M : Real.log (levelOscillation N g 0 1 (k + 1) + 1) ≤
        M₀ * (((k + 1 : ℕ) : ℝ) * Real.log N) := (div_le_iff₀ hden_pos).mp (hM₀ k).2
    have hmul : M * (((k + 1 : ℕ) : ℝ) * Real.log N) =
        M₀ * (((k + 1 : ℕ) : ℝ) * Real.log N) +
          ((k + 1 : ℕ) : ℝ) * Real.log N + ((k + 1 : ℕ) : ℝ) * Real.log 12 := by
      dsimp [M]; field_simp [hlogN_pos.ne']
    linarith [mul_le_mul_of_nonneg_right h1_le_k1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12))]
/-- Lemma : for continuous $g$ on
$[0, 1]$, $\underline{\dim}_B \Gamma g \ge 1 + \varliminf_{k \to \infty}$
$\frac{\log (O_k(g, I) + 1)}{k \log N}$. -/
theorem lowerBoxDim_graphOn_ge_liminf_levelOscillation {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    1 + liminf (fun k : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + 1) + 1) /
      (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ coordLowerBoxDim (graphOn 0 1 g) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨M₂, hM₂⟩ := log_coordSquareCount_seq_bounded hN hg
  rw [coordLowerBoxDim_eq_seqLowerBoxDim hN (graphOn_unit_isBounded hg) (graphOn_unit_nonempty g),
    seqLowerBoxDim_def, liminf_nat_shift_clean hM₂ 1]
  set f_osc : ℕ → ℝ := fun k ↦
    Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N)
  set f_box : ℕ → ℝ := fun k ↦
    Real.log (coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) : ℝ) /
      (((k + 1 : ℕ) : ℝ) * Real.log N)
  obtain ⟨M₁, hM₁⟩ := log_levelOscillation_div_bounded hN hg
  have hpt : ∀ k : ℕ, (1 - Real.log 4 / (((k + 1 : ℕ) : ℝ) * Real.log N)) + f_osc k ≤ f_box k :=
    fun k ↦ by
      have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
      have hosc_nn := levelOscillation_nonneg N g 0 1 (k + 1)
      have hK_pos : (0 : ℝ) < ((N ^ (k + 1) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (pow_pos (by omega) (k + 1))
      have hcnt_pos : (0 : ℝ) <
          (coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) : ℝ) := by
        have := coordSquareCount_graphOn_lower_bound hN hg k; nlinarith
      have hlog_le := Real.log_le_log (mul_pos hK_pos (by linarith))
        (coordSquareCount_graphOn_lower_bound hN hg k)
      rw [Real.log_mul hK_pos.ne' (by linarith), Real.log_mul (by norm_num) hcnt_pos.ne',
        Nat.cast_pow, Real.log_pow] at hlog_le
      dsimp [f_osc, f_box]
      have hsub_eq : (1 - Real.log 4 / (((k + 1 : ℕ) : ℝ) * Real.log N)) +
          Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N) =
          (((k + 1 : ℕ) : ℝ) * Real.log N +
            Real.log (levelOscillation N g 0 1 (k + 1) + 1) - Real.log 4) /
            (((k + 1 : ℕ) : ℝ) * Real.log N) := by field_simp [hden_pos.ne']; ring
      rw [hsub_eq, div_le_div_iff_of_pos_right hden_pos]; push_cast at hlog_le ⊢; linarith
  have hlim_lhs : Tendsto (fun k : ℕ ↦ 1 - Real.log 4 / (((k + 1 : ℕ) : ℝ) * Real.log N))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_nat_add_one_mul_log hN (Real.log 4))
  have hcobdd_box : IsCoboundedUnder (· ≥ ·) atTop f_box :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨M₂, eventually_map.mpr (Eventually.of_forall fun k ↦ by
      simpa [f_box] using (hM₂ (k + 1)).2)⟩
  obtain ⟨Bu, hBu⟩ := hlim_lhs.isBoundedUnder_ge
  have hbdd_shift : IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ (1 - Real.log 4 / (((k + 1 : ℕ) : ℝ) * Real.log N)) + f_osc k) :=
    ⟨Bu, eventually_map.mpr
      (by filter_upwards [eventually_map.mp hBu] with k hk; linarith [(hM₁ k).1])⟩
  exact (liminf_tendsto_add hlim_lhs hM₁).trans
    (liminf_le_liminf (Eventually.of_forall hpt) hbdd_shift hcobdd_box)

/-- Lemma : for continuous $g$ on
$[0, 1]$, $\overline{\dim}_B \Gamma g \le 1 + \varlimsup_{k \to \infty}$
$\frac{\log (O_k(g, I) + 1)}{k \log N}$. -/
theorem upperBoxDim_graphOn_le_limsup_levelOscillation {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    coordUpperBoxDim (graphOn 0 1 g) ≤
      1 + limsup (fun k : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + 1) + 1) /
        (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨M₂, hM₂⟩ := log_coordSquareCount_seq_bounded hN hg
  rw [coordUpperBoxDim_eq_seqUpperBoxDim hN (graphOn_unit_isBounded hg) (graphOn_unit_nonempty g),
    seqUpperBoxDim_def, limsup_nat_shift_clean hM₂ 1]
  set f_osc : ℕ → ℝ := fun k ↦
    Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N)
  set f_box : ℕ → ℝ := fun k ↦
    Real.log (coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) : ℝ) /
      (((k + 1 : ℕ) : ℝ) * Real.log N)
  obtain ⟨M₁, hM₁⟩ := log_levelOscillation_div_bounded hN hg
  have hpt : ∀ k : ℕ, f_box k ≤ (1 + Real.log 12 / (((k + 1 : ℕ) : ℝ) * Real.log N)) + f_osc k :=
    fun k ↦ by
      have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
      have hosc_nn := levelOscillation_nonneg N g 0 1 (k + 1)
      have hK_pos : (0 : ℝ) < ((N ^ (k + 1) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (pow_pos (by omega) (k + 1))
      have hcnt_pos : (0 : ℝ) <
          (coordSquareCount ((N : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (graphOn 0 1 g) : ℝ) := by
        have := coordSquareCount_graphOn_lower_bound hN hg k; nlinarith
      have hlog_le := Real.log_le_log hcnt_pos (coordSquareCount_graphOn_upper_bound hN hg k)
      rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) hK_pos.ne',
        Nat.cast_pow, Real.log_pow] at hlog_le
      dsimp [f_osc, f_box]
      have hadd_eq : (1 + Real.log 12 / (((k + 1 : ℕ) : ℝ) * Real.log N)) +
          Real.log (levelOscillation N g 0 1 (k + 1) + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N) =
          (Real.log 12 + ((k + 1 : ℕ) : ℝ) * Real.log N +
            Real.log (levelOscillation N g 0 1 (k + 1) + 1)) /
            (((k + 1 : ℕ) : ℝ) * Real.log N) := by field_simp [hden_pos.ne']; ring
      rw [hadd_eq, div_le_div_iff_of_pos_right hden_pos]; exact hlog_le
  have hlim_rhs : Tendsto (fun k : ℕ ↦ 1 + Real.log 12 / (((k + 1 : ℕ) : ℝ) * Real.log N))
      atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_nat_add_one_mul_log hN (Real.log 12))
  have hcobdd_box : IsCoboundedUnder (· ≤ ·) atTop f_box :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ by
      simpa [f_box] using (hM₂ (k + 1)).1)⟩
  obtain ⟨Bu, hBu⟩ := hlim_rhs.isBoundedUnder_le
  have hbdd_shift : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (1 + Real.log 12 / (((k + 1 : ℕ) : ℝ) * Real.log N)) + f_osc k) :=
    ⟨Bu + M₁, eventually_map.mpr
      (by filter_upwards [eventually_map.mp hBu] with k hk; linarith [(hM₁ k).2])⟩
  exact (limsup_le_limsup (Eventually.of_forall hpt) hcobdd_box hbdd_shift).trans
    (limsup_tendsto_add hlim_rhs hM₁)

end BoxDimLevelOscillation

/-! ### Local Oscillation Recursion (Lemma `lem:of-ofl` and Corollaries `cor:1`, `cor:2`) -/

section LocalOscillationRecursion

/-- Lemma : under `(A1)`–`(A5)` with $y_0 = y_N = 0$, there exists a constant
$\beta \ge 0$ such that for every $1 \le i \le N$, every nonempty $D \subseteq I_i$, and every
$t \in D$,
$\lvert O(f, D) - \lvert S(t) \rvert O(f, L_i^{-1}(D)) \rvert \le \beta \mathrm{diam}(D)$. -/
theorem oscillationOn_sub_abs_mul_le {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    ∃ beta ≥ 0, ∀ (i : Fin N) (D : Set ℝ),
      D ⊆ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → D.Nonempty →
      ∀ t ∈ D, |oscillationOn f D -
        |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D)| ≤
        beta * Metric.diam D := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by have h := hf.1; rwa [h0, h1] at h
  have hcomp_abs : IsCompact ((fun x : ℝ ↦ |f x|) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hf_cont.abs
  let M_f : ℝ := sSup ((fun x : ℝ ↦ |f x|) '' Icc (0 : ℝ) 1)
  have hMf_nn : 0 ≤ M_f := Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _
  have habs_f_le : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M_f := fun x hx01 ↦
    le_csSup hcomp_abs.bddAbove ⟨x, hx01, rfl⟩
  let L_h : ℝ := ∑ ℓ : Fin N, (N : ℝ) * |y ℓ.succ - y ℓ.castSucc|
  have hLh_nn : 0 ≤ L_h := Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg hN_pos.le (abs_nonneg _)
  have hh_lip : ∀ (i : Fin N) {x' x'' : ℝ},
      x' ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) →
      x'' ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) →
      |piecewiseLinearInterp (uniformGrid N) y x' -
        piecewiseLinearInterp (uniformGrid N) y x''| ≤ L_h * |x' - x''| := by
    intro i x' x'' hx' hx''
    have hx'u : x' ∈ Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
      simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hx'
    have hx''u : x'' ∈ Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
      simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hx''
    rw [piecewiseLinearInterp_eq_segmentInterp hx i hx'u,
      piecewiseLinearInterp_eq_segmentInterp hx i hx''u, segmentInterp_apply, segmentInterp_apply]
    simp only [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hdiff : y i.castSucc + (y i.succ - y i.castSucc) /
        (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)) * (x' - (i : ℝ) / (N : ℝ)) -
        (y i.castSucc + (y i.succ - y i.castSucc) /
        (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)) * (x'' - (i : ℝ) / (N : ℝ))) =
        (N : ℝ) * (y i.succ - y i.castSucc) * (x' - x'') := by field_simp [hN_ne]; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hN_pos]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun ℓ : Fin N ↦ (N : ℝ) * |y ℓ.succ - y ℓ.castSucc|)
        (fun ℓ _ ↦ mul_nonneg hN_pos.le (abs_nonneg _)) (Finset.mem_univ i)) (abs_nonneg _)
  let beta : ℝ := 2 * M_f * lam + L_h
  have hbeta_nn : 0 ≤ beta :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMf_nn) hS.1.le) hLh_nn
  refine ⟨beta, hbeta_nn, fun i D hD_sub hD_ne t ht ↦ ?_⟩
  have hI_sub : Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
      ((div_le_one hN_pos).mpr (by exact_mod_cast (i.isLt : i.val + 1 ≤ N)))
  have hD_bdd : Bornology.IsBounded D := isCompact_Icc.isBounded.subset (hD_sub.trans hI_sub)
  have hinv_sub : Dynamics.fifSubInvMap (uniformGrid N) i '' D ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hxD, rfl⟩
    have hxu : x ∈ Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
      simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hD_sub hxD
    have hm := fifSubInvMap_mem_Icc_domain hx i hxu; rwa [h0, h1] at hm
  have hbdd_D : BddAbove {d : ℝ | ∃ x' ∈ D, ∃ x'' ∈ D, |f x' - f x''| = d} :=
    (bddAbove_oscillationSet_of_continuousOn hf_cont).mono
      (by
        rintro d ⟨x', hx', x'', hx'', rfl⟩
        exact ⟨x', hI_sub (hD_sub hx'), x'', hI_sub (hD_sub hx''), rfl⟩)
  have hbdd_inv : BddAbove {d : ℝ | ∃ u' ∈ Dynamics.fifSubInvMap (uniformGrid N) i '' D,
      ∃ u'' ∈ Dynamics.fifSubInvMap (uniformGrid N) i '' D, |f u' - f u''| = d} :=
    (bddAbove_oscillationSet_of_continuousOn hf_cont).mono
      (by rintro d ⟨u', hu', u'', hu'', rfl⟩; exact ⟨u', hinv_sub hu', u'', hinv_sub hu'', rfl⟩)
  have hS_mul_f : ∀ {a b z : ℝ}, a ∈ D → b ∈ D → z ∈ D →
      |(S a - S b) * f (Dynamics.fifSubInvMap (uniformGrid N) i z)| ≤
        M_f * lam * Metric.diam D := fun {a b z} ha hb hz ↦ by
    rw [abs_mul]
    have hdist_le : |a - b| ≤ Metric.diam D := by
      simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hD_bdd ha hb
    have hSab : |S a - S b| ≤ lam * Metric.diam D :=
      (hS.2 a (hI_sub (hD_sub ha)) b (hI_sub (hD_sub hb))).trans
        (mul_le_mul_of_nonneg_left hdist_le hS.1.le)
    exact (mul_le_mul hSab (habs_f_le _ (hinv_sub ⟨z, hz, rfl⟩))
      (abs_nonneg _) (mul_nonneg hS.1.le Metric.diam_nonneg)).trans_eq (by ring)
  have hpair_diff : ∀ {x' x'' : ℝ}, x' ∈ D → x'' ∈ D →
      |(f x' - f x'') - S t * (f (Dynamics.fifSubInvMap (uniformGrid N) i x') -
        f (Dynamics.fifSubInvMap (uniformGrid N) i x''))| ≤ beta * Metric.diam D := by
    intro x' x'' hx' hx''
    have hfx' := isGeneralizedAffineFIF_eq_on_Icc_of_normalized hN hy0 hyN hf i (hD_sub hx')
    have hfx'' := isGeneralizedAffineFIF_eq_on_Icc_of_normalized hN hy0 hyN hf i (hD_sub hx'')
    have hdecomp : (f x' - f x'') - S t * (f (Dynamics.fifSubInvMap (uniformGrid N) i x') -
        f (Dynamics.fifSubInvMap (uniformGrid N) i x'')) =
        (piecewiseLinearInterp (uniformGrid N) y x' -
          piecewiseLinearInterp (uniformGrid N) y x'') +
        (S x' - S t) * f (Dynamics.fifSubInvMap (uniformGrid N) i x') +
        (S t - S x'') * f (Dynamics.fifSubInvMap (uniformGrid N) i x'') := by rw [hfx', hfx'']; ring
    rw [hdecomp]
    have hdist_le : |x' - x''| ≤ Metric.diam D := by
      simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hD_bdd hx' hx''
    have := (hh_lip i (hD_sub hx') (hD_sub hx'')).trans (mul_le_mul_of_nonneg_left hdist_le hLh_nn)
    have := hS_mul_f hx' ht hx'; have := hS_mul_f ht hx'' hx''
    have := abs_add_le
      ((piecewiseLinearInterp (uniformGrid N) y x' - piecewiseLinearInterp (uniformGrid N) y x'') +
        (S x' - S t) * f (Dynamics.fifSubInvMap (uniformGrid N) i x'))
      ((S t - S x'') * f (Dynamics.fifSubInvMap (uniformGrid N) i x''))
    have := abs_add_le
      (piecewiseLinearInterp (uniformGrid N) y x' - piecewiseLinearInterp (uniformGrid N) y x'')
      ((S x' - S t) * f (Dynamics.fifSubInvMap (uniformGrid N) i x'))
    dsimp [beta]; linarith
  have hub : oscillationOn f D ≤
      |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D) +
        beta * Metric.diam D := by
    refine oscillationOn_le_of_forall_dist_le
      (add_nonneg (mul_nonneg (abs_nonneg _) (oscillationOn_nonneg _ _))
        (mul_nonneg hbeta_nn Metric.diam_nonneg)) fun x' hx' x'' hx'' ↦ ?_
    have hd := hpair_diff hx' hx''
    have htri := abs_add_le
      (S t * (f (Dynamics.fifSubInvMap (uniformGrid N) i x') -
        f (Dynamics.fifSubInvMap (uniformGrid N) i x'')))
      ((f x' - f x'') - S t * (f (Dynamics.fifSubInvMap (uniformGrid N) i x') -
        f (Dynamics.fifSubInvMap (uniformGrid N) i x'')))
    rw [add_sub_cancel, abs_mul] at htri
    have hosc_inv : |f (Dynamics.fifSubInvMap (uniformGrid N) i x') -
        f (Dynamics.fifSubInvMap (uniformGrid N) i x'')| ≤
        oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D) := by
      rw [oscillationOn_def]; exact le_csSup hbdd_inv ⟨_, ⟨x', hx', rfl⟩, _, ⟨x'', hx'', rfl⟩, rfl⟩
    nlinarith [abs_nonneg (S t)]
  have hlb : |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D) ≤
      oscillationOn f D + beta * Metric.diam D := by
    rcases eq_or_lt_of_le (abs_nonneg (S t)) with hSt0 | hSt_pos
    · rw [← hSt0, zero_mul]
      exact add_nonneg (oscillationOn_nonneg f D) (mul_nonneg hbeta_nn Metric.diam_nonneg)
    · rw [← le_div_iff₀' hSt_pos]
      refine oscillationOn_le_of_forall_dist_le
        (div_nonneg (add_nonneg (oscillationOn_nonneg f D)
          (mul_nonneg hbeta_nn Metric.diam_nonneg)) hSt_pos.le) ?_
      rintro _ ⟨x', hx', rfl⟩ _ ⟨x'', hx'', rfl⟩
      rw [le_div_iff₀' hSt_pos]
      have hd := hpair_diff hx' hx''; rw [abs_sub_comm] at hd
      have htri := abs_add_le (f x' - f x'')
        (S t * (f (Dynamics.fifSubInvMap (uniformGrid N) i x') -
          f (Dynamics.fifSubInvMap (uniformGrid N) i x'')) - (f x' - f x''))
      rw [add_sub_cancel, abs_mul] at htri
      have hosc_D : |f x' - f x''| ≤ oscillationOn f D := by
        rw [oscillationOn_def]; exact le_csSup hbdd_D ⟨x', hx', x'', hx'', rfl⟩
      linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Image of `unitSubinterval N k j` under `Dynamics.fifSubMap (uniformGrid N) i` equals
`dyadicSubinterval N k i j`. -/
theorem image_fifSubMap_unitSubinterval {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (i : Fin N)
    (j : Fin (N ^ k)) :
    Dynamics.fifSubMap (uniformGrid N) i '' unitSubinterval N k j =
      dyadicSubinterval N k i j := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  ext y
  simp only [mem_image, unitSubinterval_def, dyadicSubinterval_def, subinterval_def, mem_Icc,
    fifSubMap_uniformGrid hN1, zero_add, sub_zero, mul_one]
  have hdiff : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    field_simp [hN_ne]; ring
  rw [hdiff]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have h1 := div_le_div_of_nonneg_right hx1 hN_pos.le
    have h2 := div_le_div_of_nonneg_right hx2 hN_pos.le
    simp only [div_eq_mul_inv, one_mul] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨(N : ℝ) * (y - (i : ℝ) / (N : ℝ)), ⟨?_, ?_⟩, by field_simp [hN_ne]; ring⟩
    · have := mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) / (N : ℝ) ^ k * (1 / (N : ℝ)) ≤
        y - (i : ℝ) / (N : ℝ)) hN_pos.le
      have : (N : ℝ) * ((j : ℝ) / (N : ℝ) ^ k * (1 / (N : ℝ))) = (j : ℝ) / (N : ℝ) ^ k := by
        field_simp [hN_ne]
      linarith
    · have := mul_le_mul_of_nonneg_left (by linarith : y - (i : ℝ) / (N : ℝ) ≤
        ((j : ℝ) + 1) / (N : ℝ) ^ k * (1 / (N : ℝ))) hN_pos.le
      have : (N : ℝ) * (((j : ℝ) + 1) / (N : ℝ) ^ k * (1 / (N : ℝ))) =
          ((j : ℝ) + 1) / (N : ℝ) ^ k := by field_simp [hN_ne]
      linarith

/-- Image of `dyadicSubinterval N k i j` under `Dynamics.fifSubInvMap (uniformGrid N) i` equals
`unitSubinterval N k j`. -/
theorem image_fifSubInvMap_dyadicSubinterval {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (i : Fin N)
    (j : Fin (N ^ k)) :
    Dynamics.fifSubInvMap (uniformGrid N) i '' dyadicSubinterval N k i j =
      unitSubinterval N k j := by
  rw [← image_fifSubMap_unitSubinterval hN k i j, ← image_comp]
  have hid : (Dynamics.fifSubInvMap (uniformGrid N) i ∘ Dynamics.fifSubMap (uniformGrid N) i) =
      id := by ext x; exact Dynamics.fifSubInvMap_fifSubMap (strictMono_uniformGrid hN) i x
  rw [hid, image_id]

private lemma dyadicSubinterval_subset_part {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (i : Fin N)
    (j : Fin (N ^ k)) :
    dyadicSubinterval N k i j ⊆ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) :=
  subinterval_subset_Icc' hN (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) k j

/-- Corollary : specializing Lemma  to
$D = I_{i,j}^k$ gives
$\lvert O(f, I_{i,j}^k) - \lvert S(t) \rvert O(f, I_j^k) \rvert \le \beta N^{-k-1}$ for all
$t \in I_{i,j}^k$. -/
theorem oscillationOn_dyadicSubinterval_sub_le {N : ℕ} (hN : 2 ≤ N) {S f : ℝ → ℝ} {beta : ℝ}
    (hbeta : ∀ (i : Fin N) (D : Set ℝ),
      D ⊆ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → D.Nonempty →
      ∀ t ∈ D, |oscillationOn f D -
        |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D)| ≤
        beta * Metric.diam D)
    (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) {t : ℝ} (ht : t ∈ dyadicSubinterval N k i j) :
    |oscillationOn f (dyadicSubinterval N k i j) -
      |S t| * oscillationOn f (unitSubinterval N k j)| ≤
      beta * (N : ℝ) ^ (-(k + 1 : ℤ)) := by
  have hN1 : 1 ≤ N := by omega
  have h := hbeta i (dyadicSubinterval N k i j) (dyadicSubinterval_subset_part hN1 k i j)
    (dyadicSubinterval_nonempty hN1 k i j) t ht
  rwa [image_fifSubInvMap_dyadicSubinterval hN k i j, diam_dyadicSubinterval hN1 k i j] at h

/-- Corollary : for every nonempty $D \subseteq I_{i,j}^k$,
$\underline{s}_{i,j}^k O(f, L_i^{-1}(D)) - \beta \mathrm{diam}(D) \le O(f, D) \le
\overline{s}_{i,j}^k O(f, L_i^{-1}(D)) + \beta \mathrm{diam}(D)$. -/
theorem oscillationOn_subset_dyadicSubinterval_bounds {N : ℕ} (hN : 2 ≤ N) {S f : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Icc 0 1)) {beta : ℝ}
    (hbeta : ∀ (i : Fin N) (D : Set ℝ),
      D ⊆ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → D.Nonempty →
      ∀ t ∈ D, |oscillationOn f D -
        |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D)| ≤
        beta * Metric.diam D)
    (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) {D : Set ℝ}
    (hD : D ⊆ dyadicSubinterval N k i j) (hD_ne : D.Nonempty) :
    lowerScaleBound S N k i j *
        oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D) -
        beta * Metric.diam D ≤ oscillationOn f D ∧
      oscillationOn f D ≤
        upperScaleBound S N k i j *
          oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D) +
          beta * Metric.diam D := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨t, htD⟩ := hD_ne
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp
    (hbeta i D (hD.trans (dyadicSubinterval_subset_part hN1 k i j)) ⟨t, htD⟩ t htD)
  have hosc_nn := oscillationOn_nonneg f (Dynamics.fifSubInvMap (uniformGrid N) i '' D)
  have hlo := lowerScaleBound_le_abs S N k i j (hD htD)
  have hhi := abs_le_upperScaleBound hN1 hS_cont k i j (hD htD)
  exact ⟨by nlinarith, by nlinarith⟩

end LocalOscillationRecursion

/-! ### Two-Level Oscillation Vector Recursion and Lemma `lem:vpq` -/

section TwoLevelOscillationAndVpq

/-- Identity $V(g, k, 0) = V(g, k)$. -/
theorem levelOscillationVec_zero_eq_oscillationVec (N : ℕ) (g : ℝ → ℝ) (k : ℕ) :
    levelOscillationVec N g k 0 = oscillationVec N g k := by
  ext j
  simp only [levelOscillationVec_apply, oscillationVec_apply, levelOscillation_def,
    unitSubinterval_def, subinterval_def]
  rw [← Equiv.sum_comp (finCongr (pow_zero N)).symm, Fin.sum_univ_one]; simp

private abbrev prodFinAddEquiv (N k q : ℕ) : Fin (N ^ k) × Fin (N ^ q) ≃ Fin (N ^ (k + q)) :=
  finProdFinEquiv.trans (finCongr (pow_add N k q).symm)
private lemma subinterval_subinterval_eq_add {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) (k q : ℕ)
    (j : Fin (N ^ k)) (m : Fin (N ^ q)) :
    subinterval N (a + (j : ℝ) / (N : ℝ) ^ k * (b - a))
      (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) q m =
      subinterval N a b (k + q) (prodFinAddEquiv N k q (j, m)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNk_ne : (N : ℝ) ^ k ≠ 0 := (pow_pos hN_pos k).ne'
  have hNq_ne : (N : ℝ) ^ q ≠ 0 := (pow_pos hN_pos q).ne'
  have hpow : (N : ℝ) ^ (k + q) = (N : ℝ) ^ k * (N : ℝ) ^ q := pow_add (N : ℝ) k q
  have hdiff : (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) -
      (a + (j : ℝ) / (N : ℝ) ^ k * (b - a)) = (b - a) / (N : ℝ) ^ k := by
    field_simp [hNk_ne]; ring
  rw [subinterval_def, subinterval_def]
  dsimp [prodFinAddEquiv, finProdFinEquiv]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hdiff, hpow]
  congr 1 <;> (field_simp [hNk_ne, hNq_ne]; ring)
private lemma levelOscillation_add_eq_sum {N : ℕ} (hN : 1 ≤ N) (g : ℝ → ℝ) (a b : ℝ) (k q : ℕ) :
    levelOscillation N g a b (k + q) =
      ∑ j : Fin (N ^ k), levelOscillation N g
        (a + (j : ℝ) / (N : ℝ) ^ k * (b - a))
        (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) q := by
  rw [levelOscillation_def]
  simp_rw [levelOscillation_def, subinterval_subinterval_eq_add hN a b k q]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (prodFinAddEquiv N k q)
    (fun idx ↦ oscillationOn g (subinterval N a b (k + q) idx))).symm

/-- Decomposition $\sum_{j=0}^{N^k - 1} V(g, k, q)_j = O_{k+q}(g, [0, 1])$. -/
theorem sum_levelOscillationVec_eq_levelOscillation {N : ℕ} (hN : 1 ≤ N) (g : ℝ → ℝ)
    (k q : ℕ) :
    ∑ j : Fin (N ^ k), levelOscillationVec N g k q j = levelOscillation N g 0 1 (k + q) := by
  rw [levelOscillation_add_eq_sum hN g 0 1 k q]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [levelOscillationVec_apply]; simp only [zero_add, sub_zero, mul_one]

private lemma div_pow_sub_one_lt {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {r : ℕ} (hr : r < N ^ k) :
    r / N ^ (k - 1) < N := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1)), mul_comm]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hNk : N ^ (k - 1) * N = N ^ k := by conv_rhs => rw [hk_eq, pow_succ]
  rwa [hNk]
private lemma mul_add_lt_pow_of_lt {N k : ℕ} (hk : 1 ≤ k) {a b : ℕ}
    (ha : a < N ^ (k - 1)) (hb : b < N) : a * N + b < N ^ k := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hNk : N ^ (k - 1) * N = N ^ k := by conv_rhs => rw [hk_eq, pow_succ]
  calc a * N + b < a * N + N := Nat.add_lt_add_left hb _
    _ = (a + 1) * N := by ring
    _ ≤ N ^ (k - 1) * N := Nat.mul_le_mul_right N ha
    _ = N ^ k := hNk
private lemma mulVec_upperScalingMatrix_apply {S : ℝ → ℝ} {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (w : Fin (N ^ k) → ℝ) (r : Fin (N ^ k)) :
    (upperScalingMatrix S N k *ᵥ w) r =
      ∑ m : Fin N,
        upperScaleBound S N k ⟨r.val / N ^ (k - 1), div_pow_sub_one_lt hN hk r.isLt⟩
          ⟨(r.val % N ^ (k - 1)) * N + m.val,
            mul_add_lt_pow_of_lt hk (Nat.mod_lt r.val (pow_pos hN (k - 1))) m.isLt⟩ *
        w ⟨(r.val % N ^ (k - 1)) * N + m.val,
            mul_add_lt_pow_of_lt hk (Nat.mod_lt r.val (pow_pos hN (k - 1))) m.isLt⟩ := by
  let i₀ : Fin N := ⟨r.val / N ^ (k - 1), div_pow_sub_one_lt hN hk r.isLt⟩
  let ℓ₀ : Fin (N ^ (k - 1)) := ⟨r.val % N ^ (k - 1), Nat.mod_lt r.val (pow_pos hN (k - 1))⟩
  let idx : Fin N → Fin (N ^ k) :=
    fun m ↦ ⟨ℓ₀.val * N + m.val, mul_add_lt_pow_of_lt hk ℓ₀.isLt m.isLt⟩
  simp only [Matrix.mulVec, dotProduct]
  have h_ent : ∀ j : Fin (N ^ k),
      upperScalingMatrix S N k r j * w j =
        if j.val / N = ℓ₀.val then upperScaleBound S N k i₀ j * w j else 0 := fun j ↦ by
    rw [upperScalingMatrix_def, Matrix.of_apply]
    by_cases hcond : 0 < N ∧ j.val / N = r.val % N ^ (k - 1) ∧ r.val / N ^ (k - 1) < N
    · rw [dite_eq_left hcond, ite_eq_left hcond.2.1]
    · have hne : ¬ (j.val / N = ℓ₀.val) := fun h ↦ hcond ⟨hN, h, i₀.isLt⟩
      rw [dite_eq_right hcond, ite_eq_right hne, zero_mul]
  simp_rw [h_ent]; rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun j : Fin (N ^ k) ↦ j.val / N = ℓ₀.val) =
      Finset.univ.image idx := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hj ↦ ⟨⟨j.val % N, Nat.mod_lt j.val hN⟩, Fin.ext ?_⟩, ?_⟩
    · dsimp [idx]; have hdiv := Nat.div_add_mod j.val N; rw [hj] at hdiv; nlinarith
    · rintro ⟨m, rfl⟩
      dsimp [idx]; rw [mul_comm ℓ₀.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt m.isLt, add_zero]
  rw [hfilt, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))]

/-- Componentwise vector inequality
$V(f, k, q + 1) \le u + M_k V(f, k, q)$ (, line 931), where
$u = (\beta N^{-k}, \dots, \beta N^{-k})^T$. -/
theorem levelOscillationVec_succ_le_upperScalingMatrix {N : ℕ} (hN : 2 ≤ N) {S f : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Icc 0 1)) {beta : ℝ}
    (hbeta : ∀ (i : Fin N) (D : Set ℝ),
      D ⊆ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → D.Nonempty →
      ∀ t ∈ D, |oscillationOn f D -
        |S t| * oscillationOn f (Dynamics.fifSubInvMap (uniformGrid N) i '' D)| ≤
        beta * Metric.diam D)
    {k : ℕ} (hk : 1 ≤ k) (q : ℕ) (r : Fin (N ^ k)) :
    levelOscillationVec N f k (q + 1) r ≤
      beta * (N : ℝ) ^ (-(k : ℤ)) +
        (upperScalingMatrix S N k *ᵥ levelOscillationVec N f k q) r := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let i : Fin N := ⟨r.val / N ^ (k - 1), div_pow_sub_one_lt hN1 hk r.isLt⟩
  let ℓ : Fin (N ^ (k - 1)) := ⟨r.val % N ^ (k - 1), Nat.mod_lt r.val (pow_pos hN1 (k - 1))⟩
  let idx : Fin N → Fin (N ^ k) :=
    fun m ↦ ⟨ℓ.val * N + m.val, mul_add_lt_pow_of_lt hk ℓ.isLt m.isLt⟩
  have hdyad_bound : ∀ j : Fin (N ^ k),
      levelOscillation N f
        ((i : ℝ) / (N : ℝ) + (j : ℝ) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)))
        ((i : ℝ) / (N : ℝ) + ((j : ℝ) + 1) / (N : ℝ) ^ k *
          (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))) q ≤
        upperScaleBound S N k i j * levelOscillationVec N f k q j +
          beta * (N : ℝ) ^ (-(k + 1 : ℤ)) := fun j ↦ by
    set a_ij : ℝ := (i : ℝ) / (N : ℝ) +
      (j : ℝ) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))
    set b_ij : ℝ := (i : ℝ) / (N : ℝ) +
      ((j : ℝ) + 1) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))
    have hab_ij : a_ij ≤ b_ij :=
      subinterval_endpoints_le' (div_le_div_of_nonneg_right (by linarith) hN_pos.le) k j
    rw [levelOscillation_def]
    have hterm : ∀ s : Fin (N ^ q),
        oscillationOn f (subinterval N a_ij b_ij q s) ≤
          upperScaleBound S N k i j *
            oscillationOn f
              (subinterval N ((j : ℝ) / (N : ℝ) ^ k) (((j : ℝ) + 1) / (N : ℝ) ^ k) q s) +
            beta * Metric.diam (subinterval N a_ij b_ij q s) := fun s ↦ by
      have hcor := (oscillationOn_subset_dyadicSubinterval_bounds hN hS_cont hbeta k i j
        (subinterval_subset_Icc' hN1 hab_ij q s) (subinterval_nonempty hN1 hab_ij q s)).2
      have hsub1 := subinterval_subinterval_eq_add hN1
        ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) k q j s
      have hsub2 := subinterval_subinterval_eq_add hN1 0 1 k q j s
      simp only [zero_add, sub_zero, mul_one] at hsub2
      have himg := image_fifSubInvMap_dyadicSubinterval hN (k + q) i (prodFinAddEquiv N k q (j, s))
      rw [dyadicSubinterval_def, unitSubinterval_def, ← hsub1, ← hsub2] at himg
      rwa [himg] at hcor
    refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      levelOscillationVec_apply, levelOscillation_def]
    congr 2; simp_rw [diam_subinterval hN1 hab_ij q]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiff_ij : b_ij - a_ij = (N : ℝ) ^ (-(k + 1 : ℤ)) := by
      dsimp [a_ij, b_ij]
      have hcast : ((k + 1 : ℤ)) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, zpow_neg, zpow_natCast, pow_succ]
      field_simp [hN_ne, (pow_pos hN_pos k).ne']; ring
    rw [hdiff_ij, Nat.cast_pow]; field_simp [(pow_pos hN_pos q).ne']
  have hr_eq : (r.val : ℝ) = (i.val : ℝ) * (N : ℝ) ^ (k - 1) + (ℓ.val : ℝ) := by
    have h1 : ((N ^ (k - 1) * (r.val / N ^ (k - 1)) + r.val % N ^ (k - 1) : ℕ) : ℝ) =
        (r.val : ℝ) := by exact_mod_cast Nat.div_add_mod r.val (N ^ (k - 1))
    dsimp [i, ℓ]; push_cast at h1; linarith
  have hNk_r : (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm; conv_lhs => rw [hk_eq, pow_succ]
  have hend : ∀ (m : Fin N) (c : ℝ),
      (r : ℝ) / (N : ℝ) ^ k +
        ((m : ℝ) + c) / (N : ℝ) ^ 1 * (((r : ℝ) + 1) / (N : ℝ) ^ k - (r : ℝ) / (N : ℝ) ^ k) =
      (i : ℝ) / (N : ℝ) + ((idx m : ℝ) + c) / (N : ℝ) ^ k *
        (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)) := fun m c ↦ by
    dsimp [idx]; rw [pow_one, Nat.cast_add, Nat.cast_mul, hr_eq, hNk_r]
    field_simp [hN_ne, (pow_pos hN_pos (k - 1)).ne']; ring
  have hsplit : levelOscillationVec N f k (q + 1) r =
      ∑ m : Fin N, levelOscillation N f
        ((i : ℝ) / (N : ℝ) + (idx m : ℝ) / (N : ℝ) ^ k *
          (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)))
        ((i : ℝ) / (N : ℝ) + ((idx m : ℝ) + 1) / (N : ℝ) ^ k *
          (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))) q := by
    rw [levelOscillationVec_apply, Nat.add_comm q 1,
      levelOscillation_add_eq_sum hN1 f
        ((r : ℝ) / (N : ℝ) ^ k) (((r : ℝ) + 1) / (N : ℝ) ^ k) 1 q,
      ← Equiv.sum_comp (finCongr (pow_one N)).symm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [finCongr_symm_apply, Fin.val_cast]
    have h0 := hend m 0; simp only [add_zero] at h0; rw [h0, hend m 1]
  rw [hsplit, mulVec_upperScalingMatrix_apply hN1 hk]
  refine (Finset.sum_le_sum fun m _ ↦ hdyad_bound (idx m)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_comm]
  congr 1
  have hz : -(k + 1 : ℤ) = (-1 : ℤ) + (-(k : ℤ)) := by ring
  rw [hz, zpow_add₀ hN_ne, zpow_neg_one]; field_simp [hN_ne]
private lemma mulVec_pow_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (ρ : ℝ) (hMv : M *ᵥ v = ρ • v) (n : ℕ) :
    (M ^ n) *ᵥ v = (ρ ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, ← pow_succ]

/-- Lemma : under `(A1)`–`(A5)` and `(A6')` with $y_0 = y_N = 0$, for every
$k \ge 1$ there exists $c_k > 0$ such that for all $q \ge 1$,
$O_{k+q}(f, I) \le c_k \rho(M_k)^q$ if $\rho(M_k) > 1$, and $O_{k+q}(f, I) \le c_k q$ if
$\rho(M_k) \le 1$. -/
theorem levelOscillation_add_le_of_notIdenticallyZero {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam)
    (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c > 0, ∀ q ≥ 1, levelOscillation N f 0 1 (k + q) ≤
      if 1 < Matrix.perronRoot (upperScalingMatrix S N k) then
        c * (Matrix.perronRoot (upperScalingMatrix S N k)) ^ q
      else
        c * (q : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨beta, hbeta_nn, hbeta⟩ := oscillationOn_sub_abs_mul_le hN hy0 hyN hS hf
  let M : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ := upperScalingMatrix S N k
  let u : Fin (N ^ k) → ℝ := fun _ ↦ beta * (N : ℝ) ^ (-(k : ℤ))
  have hu_nn : ∀ r : Fin (N ^ k), 0 ≤ u r :=
    fun _ ↦ mul_nonneg hbeta_nn (zpow_nonneg (Nat.cast_nonneg N) _)
  have hM_nn : ∀ r c : Fin (N ^ k), 0 ≤ M r c := upperScalingMatrix_nonneg S N k
  have hrec : ∀ (q : ℕ) (r : Fin (N ^ k)),
      levelOscillationVec N f k (q + 1) r ≤ u r + (M *ᵥ levelOscillationVec N f k q) r :=
    fun q r ↦ levelOscillationVec_succ_le_upperScalingMatrix hN hS.continuousOn hbeta hk q r
  have hiter : ∀ (m : ℕ) (r : Fin (N ^ k)),
      levelOscillationVec N f k (m + 1) r ≤
        (∑ n ∈ Finset.range m, ((M ^ n) *ᵥ u) r) + ((M ^ m) *ᵥ levelOscillationVec N f k 1) r := by
    intro m; induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      have h1 := hrec (m + 1) r
      have hM_mul : (M *ᵥ levelOscillationVec N f k (m + 1)) r ≤
          (M *ᵥ (fun s ↦ (∑ n ∈ Finset.range m, ((M ^ n) *ᵥ u) s) +
            ((M ^ m) *ᵥ levelOscillationVec N f k 1) s)) r := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (ih s) (hM_nn r s)
      have hstep : ∀ (A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ) (w : Fin (N ^ k) → ℝ),
          ∑ x, M r x * (A *ᵥ w) x = ((M * A) *ᵥ w) r := fun A w ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrFun (Matrix.mulVec_mulVec w M A) r
      have hdist : (M *ᵥ (fun s ↦ (∑ n ∈ Finset.range m, ((M ^ n) *ᵥ u) s) +
          ((M ^ m) *ᵥ levelOscillationVec N f k 1) s)) r =
          (∑ n ∈ Finset.range m, ((M ^ (n + 1)) *ᵥ u) r) +
            ((M ^ (m + 1)) *ᵥ levelOscillationVec N f k 1) r := by
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have h := hstep (M ^ n) u; rw [← pow_succ'] at h
          simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using h
        · have h := hstep (M ^ m) (levelOscillationVec N f k 1); rw [← pow_succ'] at h
          simpa [Matrix.mulVec, dotProduct] using h
      have hrange : u r + ∑ n ∈ Finset.range m, ((M ^ (n + 1)) *ᵥ u) r =
          ∑ n ∈ Finset.range (m + 1), ((M ^ n) *ᵥ u) r := by
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]; ring
      linarith
  have _ : Nonempty (Fin (N ^ k)) := ⟨⟨0, pow_pos hN1 k⟩⟩
  obtain ⟨hρ_pos, ⟨v₀, hv₀_pos, hMv₀⟩, _⟩ := perronFrobenius_irreducible
    (upperScalingMatrix_isPrimitive hN hk hS.continuousOn hS_nz).isIrreducible
  let ρ : ℝ := Matrix.perronRoot M
  let α : ℝ := 1 + ∑ r : Fin (N ^ k), (levelOscillationVec N f k 1 r + u r) / v₀ r
  have hV1_nn : ∀ r : Fin (N ^ k), 0 ≤ levelOscillationVec N f k 1 r := fun r ↦ by
    rw [levelOscillationVec_apply]; exact levelOscillation_nonneg N f _ _ 1
  have hα_pos : 0 < α := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun r _ ↦ div_nonneg (add_nonneg (hV1_nn r) (hu_nn r)) (hv₀_pos r).le)
  let v : Fin (N ^ k) → ℝ := α • v₀
  have hMv : M *ᵥ v = ρ • v := by dsimp [v, ρ]; rw [Matrix.mulVec_smul, hMv₀, smul_comm]
  have hsum_le_v : ∀ r : Fin (N ^ k), levelOscillationVec N f k 1 r + u r ≤ v r := fun r ↦
    (div_le_iff₀ (hv₀_pos r)).mp (le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (fun s _ ↦ div_nonneg (add_nonneg (hV1_nn s) (hu_nn s)) (hv₀_pos s).le)
      (Finset.mem_univ r)))
  have hpow_le : ∀ (n : ℕ) (w : Fin (N ^ k) → ℝ), (∀ r, w r ≤ v r) →
      ∀ r : Fin (N ^ k), ((M ^ n) *ᵥ w) r ≤ (ρ ^ n) * v r := fun n w hw r ↦ by
    have h1 : ((M ^ n) *ᵥ w) r ≤ ((M ^ n) *ᵥ v) r := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hw s) (Matrix.pow_apply_nonneg hM_nn n r s)
    rwa [mulVec_pow_of_mulVec_eq_smul M v ρ hMv n, Pi.smul_apply, smul_eq_mul] at h1
  let Sv : ℝ := ∑ r : Fin (N ^ k), v r
  have hSv_pos : 0 < Sv :=
    Finset.sum_pos (fun r _ ↦ mul_pos hα_pos (hv₀_pos r)) Finset.univ_nonempty
  have hgeom_bound : ∀ q ≥ 1,
      levelOscillation N f 0 1 (k + q) ≤ Sv * ∑ n ∈ Finset.range q, ρ ^ n := by
    intro q hq
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
    rw [← sum_levelOscillationVec_eq_levelOscillation hN1 f k (m + 1)]
    have hcomp : ∀ r : Fin (N ^ k),
        levelOscillationVec N f k (m + 1) r ≤ (∑ n ∈ Finset.range (m + 1), ρ ^ n) * v r :=
      fun r ↦ by
        have := hiter m r
        have := Finset.sum_le_sum (s := Finset.range m) fun n _ ↦
          hpow_le n u (fun s ↦ by linarith [hV1_nn s, hsum_le_v s]) r
        have := hpow_le m (levelOscillationVec N f k 1)
          (fun s ↦ by linarith [hu_nn s, hsum_le_v s]) r
        rw [Finset.sum_range_succ, add_mul, Finset.sum_mul]; linarith
    exact (Finset.sum_le_sum fun r _ ↦ hcomp r).trans_eq (by rw [← Finset.mul_sum, mul_comm])
  by_cases hρ1 : 1 < ρ
  · refine ⟨Sv / (ρ - 1), div_pos hSv_pos (sub_pos.mpr hρ1), fun q hq ↦ ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hρ1 h]
    have hgeom_le : ∑ n ∈ Finset.range q, ρ ^ n ≤ ρ ^ q / (ρ - 1) := by
      rw [geom_sum_eq hρ1.ne' q]
      exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hρ1.le)
    exact (hgeom_bound q hq).trans
      ((mul_le_mul_of_nonneg_left hgeom_le hSv_pos.le).trans_eq (by ring))
  · refine ⟨Sv, hSv_pos, fun q hq ↦ ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ1]
    push Not at hρ1
    have hgeom_le : ∑ n ∈ Finset.range q, ρ ^ n ≤ (q : ℝ) :=
      (Finset.sum_le_sum fun n _ ↦ pow_le_one₀ hρ_pos.le hρ1).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    exact (hgeom_bound q hq).trans (mul_le_mul_of_nonneg_left hgeom_le hSv_pos.le)
end TwoLevelOscillationAndVpq

/-! ### Upper Box Dimension Theorem -/
section UpperBoxDimensionTheorem
private lemma tendsto_log_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
private lemma log_add_one_le_log_mul_of_ge_one {x c B : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hB : 1 ≤ B) (hxb : x ≤ c * B) :
    Real.log (x + 1) ≤ Real.log (c + 1) + Real.log B := by
  rw [← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log (by linarith) (by nlinarith)
private lemma upperBoxDim_graphOn_le_one_add_limsup_add {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {k : ℕ} (hk : 1 ≤ k) :
    coordUpperBoxDim (graphOn 0 1 g) ≤
      1 + limsup (fun q : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + (q + 1)) + 1) /
        (((q + 1 : ℕ) : ℝ) * Real.log N)) atTop := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbase := upperBoxDim_graphOn_le_limsup_levelOscillation hN hg
  set a : ℕ → ℝ := fun n ↦
    Real.log (levelOscillation N g 0 1 (n + 1) + 1) / (((n + 1 : ℕ) : ℝ) * Real.log N)
  obtain ⟨M, hM⟩ := log_levelOscillation_div_bounded hN hg
  have hshift : limsup a atTop = limsup (fun q : ℕ ↦ a (q + k)) atTop := limsup_nat_shift_clean hM k
  have hle : limsup (fun q : ℕ ↦ a (q + k)) atTop ≤
      limsup (fun q : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + (q + 1)) + 1) /
        (((q + 1 : ℕ) : ℝ) * Real.log N)) atTop := by
    have hbdd_rhs : IsBoundedUnder (· ≤ ·) atTop
        (fun q : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + (q + 1)) + 1) /
          (((q + 1 : ℕ) : ℝ) * Real.log N)) := by
      refine ⟨M * ((k + 1 : ℕ) : ℝ), eventually_map.mpr (Eventually.of_forall fun q ↦ ?_)⟩
      have hidx : q + k + 1 = k + (q + 1) := by ring
      have hM_qk := (hM (q + k)).2; rw [hidx] at hM_qk
      have hden1 : 0 < ((k + (q + 1) : ℕ) : ℝ) * Real.log N :=
        mul_pos (Nat.cast_pos.mpr (by omega)) hlogN_pos
      have hden2 : 0 < ((q + 1 : ℕ) : ℝ) * Real.log N :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos q)) hlogN_pos
      have hratio : ((k + (q + 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      dsimp only; rw [div_le_iff₀ hden2]
      calc Real.log (levelOscillation N g 0 1 (k + (q + 1)) + 1)
          ≤ M * (((k + (q + 1) : ℕ) : ℝ) * Real.log N) := (div_le_iff₀ hden1).mp hM_qk
        _ ≤ M * (((k + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) * Real.log N) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hratio hlogN_pos.le) ((hM 0).1.trans (hM 0).2)
        _ = M * ((k + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * Real.log N) := by ring
    have hcobdd_lhs : IsCoboundedUnder (· ≤ ·) atTop (fun q : ℕ ↦ a (q + k)) :=
      IsBoundedUnder.isCoboundedUnder_le
        ⟨0, eventually_map.mpr (Eventually.of_forall fun q ↦ (hM (q + k)).1)⟩
    refine limsup_le_limsup (Eventually.of_forall fun q ↦ ?_) hcobdd_lhs hbdd_rhs
    dsimp [a]; have hidx : q + k + 1 = k + (q + 1) := (by ring); rw [hidx]
    have hle_nat : ((q + 1 : ℕ) : ℝ) ≤ ((k + (q + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q + 1 ≤ k + (q + 1))
    exact div_le_div_of_nonneg_left
      (Real.log_nonneg (by linarith [levelOscillation_nonneg N g 0 1 (k + (q + 1))]))
      (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos q)) hlogN_pos)
      (mul_le_mul_of_nonneg_right hle_nat hlogN_pos.le)
  linarith
private lemma limsup_log_levelOscillation_add_le_of_tendsto {N : ℕ} (hN : 2 ≤ N) (g : ℝ → ℝ)
    (k : ℕ) {ub : ℕ → ℝ} {L : ℝ} (hub_tend : Tendsto ub atTop (𝓝 L))
    (hpt : ∀ q : ℕ,
      Real.log (levelOscillation N g 0 1 (k + (q + 1)) + 1) /
        (((q + 1 : ℕ) : ℝ) * Real.log N) ≤ ub q) :
    limsup (fun q : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + (q + 1)) + 1) /
      (((q + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ L := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun q : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + (q + 1)) + 1) /
        (((q + 1 : ℕ) : ℝ) * Real.log N)) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun q ↦
      div_nonneg (Real.log_nonneg (by linarith [levelOscillation_nonneg N g 0 1 (k + (q + 1))]))
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos q)) hlogN_pos).le)⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop ub :=
    ⟨L + 1, eventually_map.mpr (((tendsto_order.1 hub_tend).2 _ (by linarith)).mono fun _ h ↦ h.le)⟩
  have h1 := limsup_le_limsup (Eventually.of_forall hpt) hcobdd hbdd
  rwa [hub_tend.limsup_eq] at h1

/-- Theorem : under `(A1)`–`(A5)` and `(A6')`,
$\overline{\dim}_B \Gamma f \le \max\{1, 1 + \log \rho^* / \log N\}$. -/
theorem coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam)
    (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    coordUpperBoxDim (graphOn 0 1 f) ≤
      max 1 (1 + Real.log (upperSpectralLimit S N) / Real.log N) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
    have h1 : uniformGrid N (Fin.last N) = 1 := by
      simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
    have hcont := hf.1; rwa [h0, h1] at hcont
  by_cases hcase : ∃ k : ℕ, 1 ≤ k ∧ Matrix.perronRoot (upperScalingMatrix S N k) ≤ 1
  · obtain ⟨k, hk, hρ_le1⟩ := hcase
    obtain ⟨c, hc_pos, hc⟩ :=
      levelOscillation_add_le_of_notIdenticallyZero hN hy0 hyN hS hS_nz hf hk
    have hbase := upperBoxDim_graphOn_le_one_add_limsup_add hN hf_cont hk
    have hrhs_tend : Tendsto
        (fun q : ℕ ↦ Real.log (c + 1) / (((q + 1 : ℕ) : ℝ) * Real.log N) +
          (Real.log ((q + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) / Real.log N) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero, zero_div] using
        (tendsto_const_div_nat_add_one_mul_log hN (Real.log (c + 1))).add
          ((tendsto_log_div_atTop.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).div_const (Real.log N))
    have hlim_le := limsup_log_levelOscillation_add_le_of_tendsto hN f k hrhs_tend fun q ↦ by
      have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
      have hosc_le := hc (q + 1) (Nat.succ_pos q)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hρ_le1)] at hosc_le
      have hlog_le := log_add_one_le_log_mul_of_ge_one (levelOscillation_nonneg N f 0 1 _)
        hc_pos.le (by exact_mod_cast Nat.succ_pos q) hosc_le
      refine (div_le_div_of_nonneg_right hlog_le (mul_pos hq1_pos hlogN_pos).le).trans_eq ?_
      rw [add_div, div_div]
    exact (by linarith : coordUpperBoxDim (graphOn 0 1 f) ≤ 1).trans (le_max_left _ _)
  · push Not at hcase
    have hfor_k : ∀ k : ℕ, 1 ≤ k →
        coordUpperBoxDim (graphOn 0 1 f) ≤
          1 + Real.log (Matrix.perronRoot (upperScalingMatrix S N k)) / Real.log N :=
      fun k hk ↦ by
        have hρ_gt1 : 1 < Matrix.perronRoot (upperScalingMatrix S N k) := hcase k hk
        obtain ⟨c, hc_pos, hc⟩ :=
          levelOscillation_add_le_of_notIdenticallyZero hN hy0 hyN hS hS_nz hf hk
        have hbase := upperBoxDim_graphOn_le_one_add_limsup_add hN hf_cont hk
        let ρk : ℝ := Matrix.perronRoot (upperScalingMatrix S N k)
        have hrhs_tend : Tendsto
            (fun q : ℕ ↦ Real.log (c + 1) / (((q + 1 : ℕ) : ℝ) * Real.log N) +
              Real.log ρk / Real.log N) atTop (𝓝 (Real.log ρk / Real.log N)) := by
          simpa only [zero_add] using
            (tendsto_const_div_nat_add_one_mul_log hN (Real.log (c + 1))).add tendsto_const_nhds
        have hlim_le := limsup_log_levelOscillation_add_le_of_tendsto hN f k hrhs_tend fun q ↦ by
          have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
          have hosc_le := hc (q + 1) (Nat.succ_pos q)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hρ_gt1 h] at hosc_le
          have hlog_le := log_add_one_le_log_mul_of_ge_one (levelOscillation_nonneg N f 0 1 _)
            hc_pos.le (one_le_pow₀ hρ_gt1.le) hosc_le
          rw [Real.log_pow] at hlog_le
          refine (div_le_div_of_nonneg_right hlog_le (mul_pos hq1_pos hlogN_pos).le).trans_eq ?_
          rw [add_div, mul_div_mul_left _ _ hq1_pos.ne']
        dsimp [ρk] at hlim_le; linarith
    have hlim_rho := tendsto_perronRoot_upperScalingMatrix hN hS.continuousOn hS_nz
    have hspec_ge1 : 1 ≤ upperSpectralLimit S N :=
      ge_of_tendsto' hlim_rho fun m ↦ (hcase (m + 1) (Nat.succ_pos m)).le
    have hlim_dim : Tendsto
        (fun m : ℕ ↦ 1 + Real.log (Matrix.perronRoot (upperScalingMatrix S N (m + 1))) /
          Real.log N) atTop (𝓝 (1 + Real.log (upperSpectralLimit S N) / Real.log N)) :=
      tendsto_const_nhds.add
        ((Real.continuousAt_log (by linarith : upperSpectralLimit S N ≠ 0)).tendsto.comp hlim_rho
          |>.div_const _)
    exact (ge_of_tendsto' hlim_dim fun m ↦ hfor_k (m + 1) (Nat.succ_pos m)).trans (le_max_right _ _)
end UpperBoxDimensionTheorem

end Papers.arxiv_2208_04126
