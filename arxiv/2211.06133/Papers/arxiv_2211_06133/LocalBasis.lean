module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Local Piecewise-Lagrange Basis Functions and Extrapolation Operators

Formalizes 1D and 2D local piecewise-Lagrange basis functions and one-directional extrapolation
operators for the local-basis difference potentials method (`arXiv:2211.06133v1`):

1. **1D degree-1 basis (`phi1`, `phi1Node`)**: tent function on `(-h, h]`, bounds `[0, 1]`,
   support, Kronecker delta, continuity, cell partition of unity and affine reproduction on
   `[x_m, x_{m+1}]`, sharp `(h^2 / 8) * M₂` remainder, and `±1 / h` derivative jump at `0`.
2. **1D degree-3 basis (`phi3`, `phi3Node`)**: 5-branch piecewise cubic on `(-2h, 2h]`, support,
   Kronecker delta, continuity, negative witness `phi3 1 (-3 / 2) < 0`, `Lagrange.basis` cell
   identification on `Fin 4`, partition of unity, cubic reproduction, open-cell `ContDiffOn ℝ ⊤`,
   closed-form second derivatives, and degree-`≤ 3` compatibility reproduction.
3. **2D tensor bases (`phi11Node`, `phi33Node`)**: tensor products on `EuclideanSpace ℝ (Fin 2)`,
   Kronecker delta, `HasCompactSupport`, continuity, bilinear/bicubic exactness on
   `[x_m, x_{m+1}] × [y_n, y_{n+1}]`, open-cell smoothness, and `Laplacian.laplacian`.
4. **1D O2 & O4 extrapolations (`extrapO2`, `extrapO4`)**: `2 * u₀ - u₁` (affine exactness,
   `h^2 * M₂` remainder) and `4 * u₀ - 6 * u₁ + 4 * u₂ - u₃` (degree-`≤ 3` exactness,
   `h^4 * M₄` remainder), plus printed formula `extrapO4Source` and its counterexample.

## Main declarations

* `Papers.arxiv_2211_06133.phi1`, `Papers.arxiv_2211_06133.phi1Node`,
  `Papers.arxiv_2211_06133.phi1_nonneg`, `Papers.arxiv_2211_06133.phi1_le_one`,
  `Papers.arxiv_2211_06133.phi1_eq_zero_of_notMem`,
  `Papers.arxiv_2211_06133.phi1Node_kronecker`, `Papers.arxiv_2211_06133.continuous_phi1`,
  `Papers.arxiv_2211_06133.phi1Node_partition`,
  `Papers.arxiv_2211_06133.phi1Node_reproduces_affine`,
  `Papers.arxiv_2211_06133.abs_phi1_interp_sub_le`,
  `Papers.arxiv_2211_06133.hasDerivWithinAt_phi1_Iic_zero`,
  `Papers.arxiv_2211_06133.hasDerivWithinAt_phi1_Ici_zero`,
  `Papers.arxiv_2211_06133.not_differentiableAt_phi1_zero`.
* `Papers.arxiv_2211_06133.phi3`, `Papers.arxiv_2211_06133.phi3Node`,
  `Papers.arxiv_2211_06133.phi3_eq_zero_of_notMem`,
  `Papers.arxiv_2211_06133.phi3Node_kronecker`, `Papers.arxiv_2211_06133.continuous_phi3`,
  `Papers.arxiv_2211_06133.phi3_neg_witness`,
  `Papers.arxiv_2211_06133.phi3Node_eq_lagrangeBasis_on_cell`,
  `Papers.arxiv_2211_06133.phi3Node_partition`,
  `Papers.arxiv_2211_06133.phi3Node_reproduces_cubic`,
  `Papers.arxiv_2211_06133.contDiffOn_phi3Node_Ioo`,
  `Papers.arxiv_2211_06133.iteratedDeriv_two_phi3Node_on_cell`,
  `Papers.arxiv_2211_06133.sum_iteratedDeriv_two_phi3Node_reproduces_cubic`.
* `Papers.arxiv_2211_06133.gridPoint2D`, `Papers.arxiv_2211_06133.phi11Node`,
  `Papers.arxiv_2211_06133.phi11Node_kronecker`,
  `Papers.arxiv_2211_06133.hasCompactSupport_phi11Node`,
  `Papers.arxiv_2211_06133.continuous_phi11Node`,
  `Papers.arxiv_2211_06133.phi11Node_partition`,
  `Papers.arxiv_2211_06133.phi11Node_reproduces_bilinear`.
* `Papers.arxiv_2211_06133.phi33Node`, `Papers.arxiv_2211_06133.phi33Node_kronecker`,
  `Papers.arxiv_2211_06133.hasCompactSupport_phi33Node`,
  `Papers.arxiv_2211_06133.continuous_phi33Node`,
  `Papers.arxiv_2211_06133.phi33Node_partition`,
  `Papers.arxiv_2211_06133.phi33Node_reproduces_mul`,
  `Papers.arxiv_2211_06133.phi33Node_reproduces_bicubic`,
  `Papers.arxiv_2211_06133.contDiffOn_phi33Node_openCell`,
  `Papers.arxiv_2211_06133.laplacian_phi33Node_eq`.
* `Papers.arxiv_2211_06133.extrapO2`, `Papers.arxiv_2211_06133.extrapO2_reproduces_affine`,
  `Papers.arxiv_2211_06133.abs_extrapO2_sub_le`, `Papers.arxiv_2211_06133.extrapO4`,
  `Papers.arxiv_2211_06133.extrapO4_reproduces_cubic`,
  `Papers.arxiv_2211_06133.abs_extrapO4_sub_le`, `Papers.arxiv_2211_06133.extrapO4Source`,
  `Papers.arxiv_2211_06133.extrapO4Source_eq_neg_extrapO4`,
  `Papers.arxiv_2211_06133.extrapO4Source_const_ne_one`.

## Source correspondence

* `tex/schemes.tex` (`arXiv:2211.06133v1`): lines 172-176 (`phi1`),
  line 736 (derivative jump), lines 297-304 (`phi3`), lines 479-480 (compatibility equations),
  line 507 (`phi11Node`), line 766 (`phi33Node`), lines 699 & 838 (`extrapO2`, `extrapO4`).
* `tex/theory.tex` (`theory.tex:392`): `phi3_neg_witness`.

## Formalization Notes

* `tex/schemes.tex` (line 838, `arXiv:2211.06133v1`): fourth-order
  extrapolation is printed as `u_{-1} = -4 u_0 + 6 u_1 - 4 u_2 + u_3` (coefficients sum to `-1`).
  `Papers.arxiv_2211_06133.extrapO4` implements the repaired `4 * u₀ - 6 * u₁ + 4 * u₂ - u₃`,
  while `Papers.arxiv_2211_06133.extrapO4Source` records the printed formula and
  `Papers.arxiv_2211_06133.extrapO4Source_const_ne_one` witnesses its failure on the constant `1`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2211_06133

/-! ### Common Calculus and Polynomial Helpers -/

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (_ : c) :
    (if c then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (_ : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private lemma exists_deriv_eq_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (hfa : f a = 0) (hfb : f b = 0) :
    ∃ ξ ∈ Set.Ioo a b, deriv f ξ = 0 :=
  exists_hasDerivAt_eq_zero hab hf.continuousOn (hfa.trans hfb.symm) fun _ hy ↦
    ((hf.contDiffAt (Icc_mem_nhds hy.1 hy.2)).differentiableAt one_ne_zero).hasDerivAt

private lemma exists_iteratedDeriv_eq_zero_of_strictMono_zeros :
    ∀ {k : ℕ} {t : Fin (k + 2) → ℝ} {f : ℝ → ℝ}, StrictMono t →
      ContDiffOn ℝ (k + 1) f (Set.Icc (t 0) (t (Fin.last (k + 1)))) → (∀ i, f (t i) = 0) →
      ∃ ξ ∈ Set.Ioo (t 0) (t (Fin.last (k + 1))), iteratedDeriv (k + 1) f ξ = 0
  | 0, _, _, ht, hf, hz => by
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero_Icc (ht (by decide : (0 : Fin 2) < 1))
      hf (hz 0) (hz 1)
    exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hd⟩
  | k + 1, t, f, ht, hf, hz => by
    choose s hs_mem hs_deriv using fun i : Fin (k + 2) ↦
      exists_deriv_eq_zero_Icc (ht Fin.castSucc_lt_succ)
        ((hf.mono (Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _))
          (ht.monotone (Fin.le_last _)))).of_le (by norm_num)) (hz i.castSucc) (hz i.succ)
    have hsub : Set.Icc (s 0) (s (Fin.last (k + 1))) ⊆ Set.Ioo (t 0) (t (Fin.last (k + 2))) :=
      fun _ hy ↦ ⟨(hs_mem 0).1.trans_le hy.1, hy.2.trans_lt (hs_mem (Fin.last (k + 1))).2⟩
    have hf' := ((hf.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo
      (by push_cast; exact le_rfl)).mono hsub
    obtain ⟨ξ, hξ, hiter⟩ := exists_iteratedDeriv_eq_zero_of_strictMono_zeros
      (fun i j hij ↦ (hs_mem i).2.trans (lt_of_le_of_lt
        (ht.monotone (hij : i.succ ≤ j.castSucc)) (hs_mem j).1)) hf' hs_deriv
    exact ⟨ξ, hsub ⟨hξ.1.le, hξ.2.le⟩, by rwa [← iteratedDeriv_succ'] at hiter⟩

private lemma iteratedDeriv_polynomial_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t ↦ p.eval t) =
      fun t ↦ (Polynomial.derivative^[k] p).eval t from funext ih,
      Polynomial.deriv, Function.iterate_succ_apply']

private lemma derivative_iterate_eq_zero_of_natDegree_lt :
    ∀ {k : ℕ} {p : ℝ[X]}, p.natDegree < k → Polynomial.derivative^[k] p = 0
  | 0, _, hp => by omega
  | k + 1, p, hp => by
    rw [Function.iterate_succ_apply]
    by_cases h0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      clear hp; induction k <;> simp [Function.iterate_succ_apply', *]
    · exact derivative_iterate_eq_zero_of_natDegree_lt
        (by have := Polynomial.natDegree_derivative_le (p := p); omega)

private lemma iteratedDeriv_two_cubic (a₀ a₁ a₂ a₃ c x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ a₀ + a₁ * (t - c) + a₂ * (t - c) ^ 2 + a₃ * (t - c) ^ 3) x =
      2 * a₂ + 6 * a₃ * (x - c) := by
  have hd1 : deriv (fun t : ℝ ↦ a₀ + a₁ * (t - c) + a₂ * (t - c) ^ 2 + a₃ * (t - c) ^ 3) =
      fun t ↦ a₁ + 2 * a₂ * (t - c) + 3 * a₃ * (t - c) ^ 2 := funext fun t ↦
    ((((((hasDerivAt_id' t).sub_const c).const_mul a₁).const_add a₀).add
      ((((hasDerivAt_id' t).sub_const c).pow 2).const_mul a₂)).add
      ((((hasDerivAt_id' t).sub_const c).pow 3).const_mul a₃)).congr_deriv (by simp; ring) |>.deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ a₁ + 2 * a₂ * (t - c) + 3 * a₃ * (t - c) ^ 2)
      (2 * a₂ + 6 * a₃ * (x - c)) x :=
    (((((hasDerivAt_id' x).sub_const c).const_mul (2 * a₂)).const_add a₁).add
      ((((hasDerivAt_id' x).sub_const c).pow 2).const_mul (3 * a₃))).congr_deriv (by simp; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]

private lemma abs_sub_affine_le_of_vanish {u : ℝ → ℝ} {pts : Fin 3 → ℝ} (hpts : StrictMono pts)
    (hu : ContDiffOn ℝ 2 u (Set.Icc (pts 0) (pts 2))) {M₂ : ℝ}
    (hM₂ : ∀ t ∈ Set.Icc (pts 0) (pts 2), |iteratedDeriv 2 u t| ≤ M₂)
    (x_eval q₁ q₂ p₀ p₁ : ℝ) (hprod : (x_eval - q₁) * (x_eval - q₂) ≠ 0)
    (hz : ∀ i : Fin 3, u (pts i) - (p₀ + p₁ * pts i) - ((u x_eval - (p₀ + p₁ * x_eval)) /
      ((x_eval - q₁) * (x_eval - q₂))) * ((pts i - q₁) * (pts i - q₂)) = 0) :
    |(p₀ + p₁ * x_eval) - u x_eval| ≤ (|(x_eval - q₁) * (x_eval - q₂)| / 2) * M₂ := by
  set c : ℝ := (u x_eval - (p₀ + p₁ * x_eval)) / ((x_eval - q₁) * (x_eval - q₂))
  set g : ℝ → ℝ := fun t ↦ u t - (p₀ + p₁ * t) - c * ((t - q₁) * (t - q₂))
  have hL : ContDiff ℝ 2 (fun t : ℝ ↦ p₀ + p₁ * t) := by fun_prop
  have hq : ContDiff ℝ 2 (fun t : ℝ ↦ c * ((t - q₁) * (t - q₂))) := by fun_prop
  obtain ⟨ξ, hξ, hgξ⟩ := exists_iteratedDeriv_eq_zero_of_strictMono_zeros (k := 1) hpts
    ((hu.sub hL.contDiffOn).sub hq.contDiffOn) hz
  have hu_at : ContDiffAt ℝ 2 u ξ := hu.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
  have hL2 : iteratedDeriv 2 (fun t : ℝ ↦ p₀ + p₁ * t) ξ = 0 := by
    rw [show (fun t : ℝ ↦ p₀ + p₁ * t) = fun t ↦ p₀ + p₁ * (t - 0) + 0 * (t - 0) ^ 2 +
      0 * (t - 0) ^ 3 from funext fun _ ↦ by ring, iteratedDeriv_two_cubic]; ring
  have hq2 : iteratedDeriv 2 (fun t : ℝ ↦ c * ((t - q₁) * (t - q₂))) ξ = 2 * c := by
    rw [show (fun t : ℝ ↦ c * ((t - q₁) * (t - q₂))) = fun t ↦ c * q₁ * q₂ +
      (-(c * (q₁ + q₂))) * (t - 0) + c * (t - 0) ^ 2 + 0 * (t - 0) ^ 3 from
      funext fun _ ↦ by ring, iteratedDeriv_two_cubic]; ring
  have hg2 : iteratedDeriv 2 g ξ = iteratedDeriv 2 u ξ - 2 * c := by
    change iteratedDeriv 2 (fun t ↦ (u t - (p₀ + p₁ * t)) - c * ((t - q₁) * (t - q₂))) ξ = _
    rw [iteratedDeriv_fun_sub (hu_at.sub hL.contDiffAt) hq.contDiffAt,
      iteratedDeriv_fun_sub hu_at hL.contDiffAt, hL2, hq2, sub_zero]
  have hgξ' : iteratedDeriv 2 g ξ = 0 := hgξ
  have herr : p₀ + p₁ * x_eval - u x_eval =
      -(iteratedDeriv 2 u ξ / 2 * ((x_eval - q₁) * (x_eval - q₂))) := by
    have hc : u x_eval - (p₀ + p₁ * x_eval) = c * ((x_eval - q₁) * (x_eval - q₂)) := by
      dsimp only [c]; rw [div_mul_cancel₀ _ hprod]
    have h2c : 2 * c = iteratedDeriv 2 u ξ := by linarith
    rw [show p₀ + p₁ * x_eval - u x_eval = -(u x_eval - (p₀ + p₁ * x_eval)) by ring, hc,
      show c * ((x_eval - q₁) * (x_eval - q₂)) =
        (2 * c) / 2 * ((x_eval - q₁) * (x_eval - q₂)) by ring, h2c]
  rw [herr, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  calc |iteratedDeriv 2 u ξ| / 2 * |(x_eval - q₁) * (x_eval - q₂)|
      ≤ M₂ / 2 * |(x_eval - q₁) * (x_eval - q₂)| := by gcongr; exact hM₂ ξ ⟨hξ.1.le, hξ.2.le⟩
    _ = (|(x_eval - q₁) * (x_eval - q₂)| / 2) * M₂ := by ring

/-! ### 1. 1D Degree-1 Local Basis (`phi1`, `phi1Node`) -/

section Degree1

/-- One-dimensional degree-1 piecewise-linear local basis function (`tent` function). -/
noncomputable def phi1 (h ξ : ℝ) : ℝ :=
  if -h < ξ ∧ ξ ≤ 0 then (ξ + h) / h else if 0 < ξ ∧ ξ ≤ h then (ξ - h) / (-h) else 0

lemma phi1_def (h ξ : ℝ) : phi1 h ξ =
    if -h < ξ ∧ ξ ≤ 0 then (ξ + h) / h else if 0 < ξ ∧ ξ ≤ h then (ξ - h) / (-h) else 0 := rfl

private lemma phi1_eq_zero_of_nonpos {h : ℝ} (hh : h ≤ 0) (ξ : ℝ) : phi1 h ξ = 0 := by
  rw [phi1_def]; split_ifs <;> linarith

private lemma phi1_eq_max {h : ℝ} (hh : 0 < h) (ξ : ℝ) : phi1 h ξ = max (1 - |ξ| / h) 0 := by
  rw [phi1_def]; split_ifs with h1 h2
  · rw [abs_of_nonpos h1.2, max_eq_left (by rw [sub_nonneg, div_le_one hh]; linarith)]
    field_simp; ring
  · rw [abs_of_pos h2.1, max_eq_left (by rw [sub_nonneg, div_le_one hh]; exact h2.2)]
    field_simp; ring
  · refine (max_eq_right (sub_nonpos.mpr ((one_le_div hh).mpr ?_))).symm
    by_cases hle : ξ ≤ 0
    · rw [abs_of_nonpos hle]; by_contra hlt; exact h1 ⟨by linarith, hle⟩
    · rw [abs_of_pos (lt_of_not_ge hle)]; by_contra hlt; exact h2 ⟨lt_of_not_ge hle, by linarith⟩

/-- Nonnegativity of `phi1 h ξ`. -/
theorem phi1_nonneg (h ξ : ℝ) : 0 ≤ phi1 h ξ := by
  by_cases hh : 0 < h
  · rw [phi1_eq_max hh]; exact le_max_right _ _
  · rw [phi1_eq_zero_of_nonpos (not_lt.mp hh)]

/-- Upper bound `phi1 h ξ ≤ 1`. -/
theorem phi1_le_one (h ξ : ℝ) : phi1 h ξ ≤ 1 := by
  by_cases hh : 0 < h
  · rw [phi1_eq_max hh]
    exact max_le (by have := div_nonneg (abs_nonneg ξ) hh.le; linarith) zero_le_one
  · rw [phi1_eq_zero_of_nonpos (not_lt.mp hh)]; exact zero_le_one

/-- Vanishing of `phi1 h ξ` outside `(-h, h]`. -/
theorem phi1_eq_zero_of_notMem {h ξ : ℝ} (hξ : ξ ∉ Set.Ioc (-h) h) : phi1 h ξ = 0 := by
  by_cases hh : 0 < h
  · rw [phi1_def]; simp only [Set.mem_Ioc, not_and, not_le] at hξ
    split_ifs with h1 h2 <;> first | exfalso; linarith [hξ h1.1] |
      exact absurd h2.2 (not_le.mpr (hξ (by linarith))) | rfl
  · exact phi1_eq_zero_of_nonpos (not_lt.mp hh) ξ

/-- Continuity of `phi1 h` on `ℝ`. -/
theorem continuous_phi1 (h : ℝ) : Continuous (phi1 h) := by
  by_cases hh : 0 < h
  · rw [show phi1 h = fun ξ ↦ max (1 - |ξ| / h) 0 from funext (phi1_eq_max hh)]; fun_prop
  · rw [show phi1 h = fun _ ↦ 0 from funext (phi1_eq_zero_of_nonpos (not_lt.mp hh))]
    exact continuous_const

/-- Compact support of `phi1 h` on `ℝ`. -/
theorem hasCompactSupport_phi1 (h : ℝ) : HasCompactSupport (phi1 h) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|h|) (b := |h|)) ?_
  intro ξ hξ; rw [Function.mem_support] at hξ; by_contra hnot
  exact hξ (phi1_eq_zero_of_notMem fun hm ↦ hnot <| by
    rw [abs_of_pos (by linarith [hm.1, hm.2])]; exact ⟨hm.1.le, hm.2⟩)

/-- Left derivative of `phi1 h` at `0` on `(-∞, 0]` equals `1 / h` for `0 < h`. -/
theorem hasDerivWithinAt_phi1_Iic_zero {h : ℝ} (hh : 0 < h) :
    HasDerivWithinAt (phi1 h) (1 / h) (Set.Iic 0) 0 := by
  have hd : HasDerivWithinAt (fun ξ : ℝ ↦ (ξ + h) / h) (1 / h) (Set.Iic 0) 0 := by
    simpa [one_div] using ((hasDerivAt_id (0 : ℝ)).add_const h).div_const h |>.hasDerivWithinAt
  refine hd.congr_of_eventuallyEq ?_ (by rw [phi1_def, ite_true_eq ⟨by linarith, le_rfl⟩])
  filter_upwards [inter_mem_nhdsWithin (Set.Iic 0)
    (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith : -h < 0)))] with ξ hξ
  rw [phi1_def, ite_true_eq ⟨hξ.2, hξ.1⟩]

/-- Right derivative of `phi1 h` at `0` on `[0, ∞)` equals `-1 / h` for `0 < h`. -/
theorem hasDerivWithinAt_phi1_Ici_zero {h : ℝ} (hh : 0 < h) :
    HasDerivWithinAt (phi1 h) (-1 / h) (Set.Ici 0) 0 := by
  have hd : HasDerivWithinAt (fun ξ : ℝ ↦ (ξ - h) / (-h)) (-1 / h) (Set.Ici 0) 0 := by
    simpa [div_neg, neg_div] using
      ((hasDerivAt_id (0 : ℝ)).sub_const h).div_const (-h) |>.hasDerivWithinAt
  refine hd.congr_of_eventuallyEq ?_
    (by rw [phi1_def, ite_true_eq ⟨by linarith, le_rfl⟩]; field_simp; ring)
  filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (isOpen_Iio.mem_nhds hh)] with ξ hξ
  rcases eq_or_lt_of_le hξ.1 with rfl | hpos
  · rw [phi1_def, ite_true_eq ⟨by linarith, le_rfl⟩]; field_simp; ring
  · rw [phi1_def, ite_false_eq (by rintro ⟨_, hle⟩; linarith), ite_true_eq ⟨hpos, hξ.2.le⟩]

/-- `phi1 h` is not differentiable at `0` for `0 < h` (`1 / h ≠ -1 / h`). -/
theorem not_differentiableAt_phi1_zero {h : ℝ} (hh : 0 < h) : ¬ DifferentiableAt ℝ (phi1 h) 0 := by
  intro hdiff
  have h1 := (hasDerivWithinAt_phi1_Iic_zero hh).derivWithin (uniqueDiffOn_Iic 0 0 le_rfl)
  have h1' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic (0 : ℝ) 0 le_rfl)
  have h2 := (hasDerivWithinAt_phi1_Ici_zero hh).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have h2' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl)
  exact (div_ne_zero two_ne_zero hh.ne') (by
    rw [show (2 : ℝ) / h = 1 / h - (-1 / h) by ring, (h1.symm.trans h1').trans (h2'.symm.trans h2),
      sub_self])

/-- Grid-shifted 1D degree-1 local basis function centered at `x₀ + j * h`. -/
noncomputable def phi1Node (x₀ h : ℝ) (j : ℤ) (x : ℝ) : ℝ := phi1 h (x - (x₀ + (j : ℝ) * h))

lemma phi1Node_def (x₀ h : ℝ) (j : ℤ) (x : ℝ) :
    phi1Node x₀ h j x = phi1 h (x - (x₀ + (j : ℝ) * h)) := rfl

/-- Continuity of `phi1Node x₀ h j`. -/
theorem continuous_phi1Node (x₀ h : ℝ) (j : ℤ) : Continuous (phi1Node x₀ h j) :=
  (continuous_phi1 h).comp (continuous_id.sub continuous_const)

/-- Compact support of `phi1Node x₀ h j`. -/
theorem hasCompactSupport_phi1Node (x₀ h : ℝ) (j : ℤ) : HasCompactSupport (phi1Node x₀ h j) :=
  (hasCompactSupport_phi1 h).comp_homeomorph (Homeomorph.subRight (x₀ + (j : ℝ) * h))

@[simp, grind =]
theorem phi1Node_kronecker (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (j k : ℤ) :
    phi1Node x₀ h j (x₀ + (k : ℝ) * h) = if j = k then 1 else 0 := by
  rw [phi1Node_def, phi1_eq_max hh]; split_ifs with hjk
  · subst hjk; simp
  · have hdiff : (1 : ℝ) ≤ |(k : ℝ) - j| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hjk))
    rw [show x₀ + (k : ℝ) * h - (x₀ + (j : ℝ) * h) = ((k : ℝ) - j) * h by ring,
      abs_mul, abs_of_pos hh, mul_div_cancel_right₀ _ hh.ne', max_eq_right (by linarith)]

private lemma phi1Node_cell_left (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    phi1Node x₀ h m x = (x₀ + ((m + 1 : ℤ) : ℝ) * h - x) / h := by
  have h2 : x ≤ x₀ + (m : ℝ) * h + h := by simpa [add_mul, Int.cast_add, add_assoc] using hx.2
  rw [phi1Node_def, phi1_def]; rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [ite_true_eq ⟨by linarith, by linarith⟩]; push_cast; field_simp; ring
  · rw [ite_false_eq (by rintro ⟨_, hle⟩; linarith), ite_true_eq ⟨by linarith, by linarith⟩]
    push_cast; field_simp; ring

private lemma phi1Node_cell_right (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    phi1Node x₀ h (m + 1) x = (x - (x₀ + (m : ℝ) * h)) / h := by
  have h2 : x ≤ x₀ + (m : ℝ) * h + h := by simpa [add_mul, Int.cast_add, add_assoc] using hx.2
  rw [phi1Node_def, phi1_def]; rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [ite_false_eq (by push_cast; rintro ⟨ha, _⟩; linarith),
      ite_false_eq (by push_cast; rintro ⟨ha, _⟩; linarith)]; simp
  · rw [ite_true_eq (by push_cast; constructor <;> linarith)]; push_cast; field_simp; ring

/-- Partition of unity of `phi1Node` on `[x₀ + m * h, x₀ + (m + 1) * h]`. -/
theorem phi1Node_partition (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    phi1Node x₀ h m x + phi1Node x₀ h (m + 1) x = 1 := by
  rw [phi1Node_cell_left x₀ hh m hx, phi1Node_cell_right x₀ hh m hx]; push_cast; field_simp; ring

/-- Affine reproduction of `phi1Node` on `[x₀ + m * h, x₀ + (m + 1) * h]`. -/
theorem phi1Node_reproduces_affine (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) (α β : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    (α * (x₀ + (m : ℝ) * h) + β) * phi1Node x₀ h m x +
      (α * (x₀ + ((m + 1 : ℤ) : ℝ) * h) + β) * phi1Node x₀ h (m + 1) x = α * x + β := by
  rw [phi1Node_cell_left x₀ hh m hx, phi1Node_cell_right x₀ hh m hx]; push_cast; field_simp; ring

/-- Sharp `O(h^2)` remainder bound `(h^2 / 8) * M₂` for linear interpolation by `phi1Node`
on `[x₀ + m * h, x₀ + (m + 1) * h]` for any `C²` function `u`. -/
theorem abs_phi1_interp_sub_le (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) {u : ℝ → ℝ} {M₂ x : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)))
    (hM₂ : ∀ t ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h),
      |iteratedDeriv 2 u t| ≤ M₂)
    (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    |u (x₀ + (m : ℝ) * h) * phi1Node x₀ h m x +
        u (x₀ + ((m + 1 : ℤ) : ℝ) * h) * phi1Node x₀ h (m + 1) x - u x| ≤ (h ^ 2 / 8) * M₂ := by
  set a := x₀ + (m : ℝ) * h; set b := x₀ + ((m + 1 : ℤ) : ℝ) * h
  have hba : b - a = h := by push_cast [a, b]; ring
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ ((a + b) / 2) ⟨by linarith, by linarith⟩)
  rw [phi1Node_cell_left x₀ hh m hx, phi1Node_cell_right x₀ hh m hx]
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [show u a * ((b - a) / h) + u b * ((a - a) / h) - u a = 0 by rw [hba]; field_simp; ring,
      abs_zero]; positivity
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · rw [show u a * ((b - b) / h) + u b * ((b - a) / h) - u b = 0 by rw [hba]; field_simp; ring,
      abs_zero]; positivity
  set p₁ : ℝ := (u b - u a) / h; set p₀ : ℝ := (u a * b - u b * a) / h
  let pts : Fin 3 → ℝ := fun k ↦ if k = 0 then a else if k = 1 then x else b
  have hpts0 : pts 0 = a := rfl
  have hpts1 : pts (Fin.succ 0) = x := by simp [pts]
  have hpts2 : pts (Fin.succ (Fin.succ 0)) = b := by simp [pts]
  have hpts_mono : StrictMono pts := Fin.strictMono_iff_lt_succ.mpr <| fun i ↦ by
    fin_cases i <;> [exact hax; exact hxb]
  have hbound := abs_sub_affine_le_of_vanish hpts_mono
    (by simpa [hpts0, show pts 2 = b from hpts2] using hu)
    (by simpa [hpts0, show pts 2 = b from hpts2] using hM₂)
    x a b p₀ p₁ (mul_ne_zero (by linarith) (by linarith))
    (Fin.cases
      (by rw [hpts0]; dsimp only [p₀, p₁]; field_simp [hh.ne']; rw [← hba]; ring)
      (fun i ↦ Fin.cases
        (by rw [hpts1, div_mul_cancel₀ _ (mul_ne_zero (by linarith) (by linarith))]; ring)
        (fun i ↦ Fin.cases
          (by rw [hpts2]; dsimp only [p₀, p₁]; field_simp [hh.ne']; rw [← hba]; ring)
          (fun z ↦ z.elim0) i) i))
  have hL : p₀ + p₁ * x = u a * ((b - x) / h) + u b * ((x - a) / h) := by
    dsimp only [p₀, p₁]; field_simp [hh.ne']; ring
  have hquad : |(x - a) * (x - b)| ≤ h ^ 2 / 4 := by
    rw [show (x - a) * (x - b) = -((x - a) * (b - x)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith [sq_nonneg ((x - a) - (b - x)), hba]
  calc |u a * ((b - x) / h) + u b * ((x - a) / h) - u x| = |p₀ + p₁ * x - u x| := by rw [hL]
    _ ≤ (|(x - a) * (x - b)| / 2) * M₂ := hbound
    _ ≤ (h ^ 2 / 4 / 2) * M₂ := by gcongr
    _ = (h ^ 2 / 8) * M₂ := by ring

end Degree1

/-! ### 2. 1D Degree-3 Local Basis (`phi3`, `phi3Node`) -/

section Degree3

/-- One-dimensional degree-3 piecewise-cubic local basis function on step `h`. -/
noncomputable def phi3 (h ξ : ℝ) : ℝ :=
  if -2 * h < ξ ∧ ξ ≤ -h then (ξ + 3 * h) * (ξ + 2 * h) * (ξ + h) / (6 * h ^ 3)
  else if -h < ξ ∧ ξ ≤ 0 then (ξ + 2 * h) * (ξ + h) * (ξ - h) / (-2 * h ^ 3)
  else if 0 < ξ ∧ ξ ≤ h then (ξ + h) * (ξ - h) * (ξ - 2 * h) / (2 * h ^ 3)
  else if h < ξ ∧ ξ ≤ 2 * h then (ξ - h) * (ξ - 2 * h) * (ξ - 3 * h) / (-6 * h ^ 3) else 0

lemma phi3_def (h ξ : ℝ) : phi3 h ξ =
    if -2 * h < ξ ∧ ξ ≤ -h then (ξ + 3 * h) * (ξ + 2 * h) * (ξ + h) / (6 * h ^ 3)
    else if -h < ξ ∧ ξ ≤ 0 then (ξ + 2 * h) * (ξ + h) * (ξ - h) / (-2 * h ^ 3)
    else if 0 < ξ ∧ ξ ≤ h then (ξ + h) * (ξ - h) * (ξ - 2 * h) / (2 * h ^ 3)
    else if h < ξ ∧ ξ ≤ 2 * h then (ξ - h) * (ξ - 2 * h) * (ξ - 3 * h) / (-6 * h ^ 3)
    else 0 := rfl

private lemma phi3_eq_zero_of_nonpos {h : ℝ} (hh : h ≤ 0) (ξ : ℝ) : phi3 h ξ = 0 := by
  rw [phi3_def]; split_ifs <;> linarith

private lemma phi3_b1 {h ξ : ℝ} (h1 : -2 * h < ξ) (h2 : ξ ≤ -h) :
    phi3 h ξ = (ξ + 3 * h) * (ξ + 2 * h) * (ξ + h) / (6 * h ^ 3) := by
  rw [phi3_def, ite_true_eq ⟨h1, h2⟩]

private lemma phi3_b2 {h ξ : ℝ} (h1 : -h < ξ) (h2 : ξ ≤ 0) :
    phi3 h ξ = (ξ + 2 * h) * (ξ + h) * (ξ - h) / (-2 * h ^ 3) := by
  rw [phi3_def, ite_false_eq (by rintro ⟨_, b⟩; linarith), ite_true_eq ⟨h1, h2⟩]

private lemma phi3_b3 {h ξ : ℝ} (h1 : 0 < ξ) (h2 : ξ ≤ h) :
    phi3 h ξ = (ξ + h) * (ξ - h) * (ξ - 2 * h) / (2 * h ^ 3) := by
  rw [phi3_def, ite_false_eq (by rintro ⟨_, b⟩; linarith),
    ite_false_eq (by rintro ⟨_, b⟩; linarith), ite_true_eq ⟨h1, h2⟩]

private lemma phi3_b4 {h ξ : ℝ} (h1 : h < ξ) (h2 : ξ ≤ 2 * h) :
    phi3 h ξ = (ξ - h) * (ξ - 2 * h) * (ξ - 3 * h) / (-6 * h ^ 3) := by
  rw [phi3_def, ite_false_eq (by rintro ⟨_, b⟩; linarith),
    ite_false_eq (by rintro ⟨_, b⟩; linarith), ite_false_eq (by rintro ⟨_, b⟩; linarith),
    ite_true_eq ⟨h1, h2⟩]

/-- Vanishing of `phi3 h ξ` outside `(-2 * h, 2 * h]`. -/
theorem phi3_eq_zero_of_notMem {h ξ : ℝ} (hξ : ξ ∉ Set.Ioc (-2 * h) (2 * h)) : phi3 h ξ = 0 := by
  by_cases hh : 0 < h
  · rw [phi3_def]; simp only [Set.mem_Ioc, not_and, not_le] at hξ
    split_ifs with h1 h2 h3 h4 <;> first | exfalso; linarith [hξ h1.1] |
      exfalso; linarith [hξ (by linarith)] | rfl
  · exact phi3_eq_zero_of_nonpos (not_lt.mp hh) ξ

private noncomputable def phi3Glued (h ξ : ℝ) : ℝ :=
  if ξ ≤ -2 * h then 0
  else if ξ ≤ -h then (ξ + 3 * h) * (ξ + 2 * h) * (ξ + h) / (6 * h ^ 3)
  else if ξ ≤ 0 then (ξ + 2 * h) * (ξ + h) * (ξ - h) / (-2 * h ^ 3)
  else if ξ ≤ h then (ξ + h) * (ξ - h) * (ξ - 2 * h) / (2 * h ^ 3)
  else if ξ ≤ 2 * h then (ξ - h) * (ξ - 2 * h) * (ξ - 3 * h) / (-6 * h ^ 3) else 0

/-- Continuity of `phi3 h` on `ℝ`. -/
theorem continuous_phi3 (h : ℝ) : Continuous (phi3 h) := by
  by_cases hh : 0 < h
  · have heq : phi3 h = phi3Glued h := by
      ext ξ; rw [phi3Glued]
      by_cases h1 : ξ ≤ -2 * h
      · rw [phi3_eq_zero_of_notMem (by intro hm; linarith [hm.1]), ite_true_eq h1]
      · by_cases h2 : ξ ≤ -h
        · rw [phi3_b1 (lt_of_not_ge h1) h2, ite_false_eq h1, ite_true_eq h2]
        · by_cases h3 : ξ ≤ 0
          · rw [phi3_b2 (lt_of_not_ge h2) h3, ite_false_eq h1, ite_false_eq h2, ite_true_eq h3]
          · by_cases h4 : ξ ≤ h
            · rw [phi3_b3 (lt_of_not_ge h3) h4, ite_false_eq h1, ite_false_eq h2,
                ite_false_eq h3, ite_true_eq h4]
            · by_cases h5 : ξ ≤ 2 * h
              · rw [phi3_b4 (lt_of_not_ge h4) h5, ite_false_eq h1, ite_false_eq h2,
                  ite_false_eq h3, ite_false_eq h4, ite_true_eq h5]
              · rw [phi3_eq_zero_of_notMem (by intro hm; exact h5 hm.2), ite_false_eq h1,
                  ite_false_eq h2, ite_false_eq h3, ite_false_eq h4, ite_false_eq h5]
    rw [heq]
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun ξ hξ ↦ by rw [hξ]; ring)
      continuous_id continuous_const fun ξ hξ ↦ by rw [hξ, ite_true_eq (by linarith)]; ring)
      continuous_id continuous_const fun ξ hξ ↦ by rw [hξ, ite_true_eq hh.le]; field_simp; ring)
      continuous_id continuous_const fun ξ hξ ↦ by rw [hξ, ite_true_eq (by linarith)]; ring)
      continuous_id continuous_const fun ξ hξ ↦ by rw [hξ, ite_true_eq (by linarith)]; ring
  · rw [show phi3 h = fun _ ↦ 0 from funext (phi3_eq_zero_of_nonpos (not_lt.mp hh))]
    exact continuous_const

/-- Compact support of `phi3 h` on `ℝ`. -/
theorem hasCompactSupport_phi3 (h : ℝ) : HasCompactSupport (phi3 h) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 * |h|)) (b := 2 * |h|)) ?_
  intro ξ hξ; rw [Function.mem_support] at hξ; by_contra hnot
  exact hξ (phi3_eq_zero_of_notMem fun hm ↦ hnot <| by
    rw [abs_of_pos (by linarith [hm.1, hm.2])]; exact ⟨by linarith [hm.1], hm.2⟩)

/-- Explicit negative-value witness showing `phi3` fails non-negativity (`theory.tex:392`). -/
theorem phi3_neg_witness : phi3 1 (-3 / 2) < 0 := by rw [phi3_def]; norm_num

/-- Grid-shifted 1D degree-3 local basis function centered at `x₀ + j * h`. -/
noncomputable def phi3Node (x₀ h : ℝ) (j : ℤ) (x : ℝ) : ℝ := phi3 h (x - (x₀ + (j : ℝ) * h))

lemma phi3Node_def (x₀ h : ℝ) (j : ℤ) (x : ℝ) :
    phi3Node x₀ h j x = phi3 h (x - (x₀ + (j : ℝ) * h)) := rfl

/-- Continuity of `phi3Node x₀ h j`. -/
theorem continuous_phi3Node (x₀ h : ℝ) (j : ℤ) : Continuous (phi3Node x₀ h j) :=
  (continuous_phi3 h).comp (continuous_id.sub continuous_const)

/-- Compact support of `phi3Node x₀ h j`. -/
theorem hasCompactSupport_phi3Node (x₀ h : ℝ) (j : ℤ) : HasCompactSupport (phi3Node x₀ h j) :=
  (hasCompactSupport_phi3 h).comp_homeomorph (Homeomorph.subRight (x₀ + (j : ℝ) * h))

@[simp, grind =]
theorem phi3Node_kronecker (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (j k : ℤ) :
    phi3Node x₀ h j (x₀ + (k : ℝ) * h) = if j = k then 1 else 0 := by
  rw [phi3Node_def,
    show x₀ + (k : ℝ) * h - (x₀ + (j : ℝ) * h) = ((k - j : ℤ) : ℝ) * h by push_cast; ring]
  split_ifs with hjk
  · subst hjk; rw [sub_self, Int.cast_zero, zero_mul, phi3_b2 (by linarith) le_rfl]
    field_simp [hh.ne']; ring
  · by_cases hmem : ((k - j : ℤ) : ℝ) * h ∈ Set.Ioc (-2 * h) (2 * h)
    · have hlt : -2 < k - j :=
        by exact_mod_cast (by nlinarith [hmem.1, hh] : (-2 : ℝ) < (k - j : ℤ))
      have hle : k - j ≤ 2 :=
        by exact_mod_cast (by nlinarith [hmem.2, hh] : ((k - j : ℤ) : ℝ) ≤ 2)
      have hcases : k - j = -1 ∨ k - j = 1 ∨ k - j = 2 := by omega
      rcases hcases with hc | hc | hc
      · simp only [hc, Int.cast_neg, Int.cast_one, neg_one_mul]
        rw [phi3_b1 (by linarith) le_rfl]; ring
      · simp only [hc, Int.cast_one, one_mul]; rw [phi3_b3 hh le_rfl]; ring
      · simp only [hc, Int.cast_ofNat]; rw [phi3_b4 (by linarith) le_rfl]; ring
    · exact phi3_eq_zero_of_notMem hmem

private lemma cellNodes4_injective (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) :
    Function.Injective (fun k : Fin 4 ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h) := by
  intro a b hab; dsimp only at hab
  have h1 := mul_right_cancel₀ hh.ne' (add_left_cancel hab); push_cast at h1
  exact Fin.ext (Nat.cast_injective (by linarith : (a.val : ℝ) = b.val))

private lemma eval_lagrangeBasis4 (x₀ h : ℝ) (m : ℤ) (i : Fin 4) (x : ℝ) :
    (Lagrange.basis Finset.univ
      (fun k : Fin 4 ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h) i).eval x =
      let ξ := x - (x₀ + (m : ℝ) * h)
      ![ξ * (ξ - h) * (ξ - 2 * h) / (-6 * h ^ 3), (ξ + h) * (ξ - h) * (ξ - 2 * h) / (2 * h ^ 3),
        (ξ + h) * ξ * (ξ - 2 * h) / (-2 * h ^ 3), (ξ + h) * ξ * (ξ - h) / (6 * h ^ 3)] i := by
  set v : Fin 4 → ℝ := fun k ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h
  have hv0 : v 0 = x₀ + (m : ℝ) * h - h := by simp [v]; ring
  have hv1 : v 1 = x₀ + (m : ℝ) * h := by simp [v]
  have hv2 : v 2 = x₀ + (m : ℝ) * h + h := by simp [v]; ring
  have hv3 : v 3 = x₀ + (m : ℝ) * h + 2 * h := by simp [v]; ring
  have hs1 : (Fin.succ 0 : Fin 4) = 1 := rfl
  have hs2 : (Fin.succ (Fin.succ 0) : Fin 4) = 2 := rfl
  have hs3 : (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 4) = 3 := rfl
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_
    (fun z ↦ z.elim0) i) i) i) i <;>
  · first
    | rw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
    | rw [show (Finset.univ : Finset (Fin 4)).erase (Fin.succ 0) = {0, 2, 3} by decide]
    | rw [show (Finset.univ : Finset (Fin 4)).erase (Fin.succ (Fin.succ 0)) = {0, 1, 3} by decide]
    | rw [show (Finset.univ : Finset (Fin 4)).erase (Fin.succ (Fin.succ (Fin.succ 0))) =
        {0, 1, 2} by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, hs1, hs2, hs3, hv0, hv1, hv2, hv3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, inv_mul_eq_div]
    ring_nf

/-- **Cell Lagrange identification**: on `[x₀ + m * h, x₀ + (m + 1) * h]` (`0 < h`), the four
active `phi3Node` basis functions `m - 1 + i` (`i : Fin 4`) equal `Lagrange.basis` on `Fin 4`. -/
theorem phi3Node_eq_lagrangeBasis_on_cell (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) (i : Fin 4)
    {x : ℝ} (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    phi3Node x₀ h (m - 1 + (i : ℤ)) x =
      (Lagrange.basis Finset.univ
        (fun k : Fin 4 ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h) i).eval x := by
  have h2 : x ≤ x₀ + (m : ℝ) * h + h := by simpa [add_mul, Int.cast_add, add_assoc] using hx.2
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [phi3Node_kronecker x₀ hh]
    set v : Fin 4 → ℝ := fun k ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h
    have hv1 : x₀ + (m : ℝ) * h = v 1 := by simp [v]
    rw [hv1]
    by_cases hi : i = 1
    · subst hi; rw [ite_true_eq (by simp),
        Lagrange.eval_basis_self (cellNodes4_injective x₀ hh m).injOn (Finset.mem_univ 1)]
    · rw [ite_false_eq (by omega), Lagrange.eval_basis_of_ne hi (Finset.mem_univ (1 : Fin 4))]
  · rw [eval_lagrangeBasis4 x₀ h m i x, phi3Node_def]
    fin_cases i
    · rw [phi3_b4 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring_nf
    · rw [phi3_b3 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring_nf
    · rw [phi3_b2 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring_nf
    · rw [phi3_b1 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring_nf

/-- Partition of unity of the four active `phi3Node` functions on
`[x₀ + m * h, x₀ + (m + 1) * h]`. -/
theorem phi3Node_partition (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    ∑ i : Fin 4, phi3Node x₀ h (m - 1 + (i : ℤ)) x = 1 := by
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval x) (Lagrange.sum_basis
    (cellNodes4_injective x₀ hh m).injOn (Finset.univ_nonempty (α := Fin 4)))
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at hev; rw [← hev]
  exact Finset.sum_congr rfl fun i _ ↦ phi3Node_eq_lagrangeBasis_on_cell x₀ hh m i hx

private lemma natDegree_le_three_lt_four {P : ℝ[X]} (hP : P.natDegree ≤ 3) :
    P.degree < (Finset.univ : Finset (Fin 4)).card := by
  rw [Finset.card_fin]
  by_cases h0 : P = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 4
  · rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast (by omega : P.natDegree < 4)

/-- Exact reproduction of polynomials `P` of degree `≤ 3` by `phi3Node` on
`[x₀ + m * h, x₀ + (m + 1) * h]`. -/
theorem phi3Node_reproduces_cubic (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 3) {x : ℝ}
    (hx : x ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    ∑ i : Fin 4, P.eval (x₀ + ((m - 1 + (i : ℤ) : ℤ) : ℝ) * h) *
      phi3Node x₀ h (m - 1 + (i : ℤ)) x = P.eval x := by
  have hev := congrArg (fun q : ℝ[X] ↦ q.eval x)
    (Lagrange.eq_interpolate (cellNodes4_injective x₀ hh m).injOn (natDegree_le_three_lt_four hP))
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hev; conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, phi3Node_eq_lagrangeBasis_on_cell x₀ hh m i hx]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `phi3Node x₀ h j` on `(x₀ + m * h, x₀ + (m + 1) * h)`. -/
theorem contDiffOn_phi3Node_Ioo (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m j : ℤ) :
    ContDiffOn ℝ ⊤ (phi3Node x₀ h j)
      (Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) := by
  by_cases hj : ∃ i : Fin 4, j = m - 1 + (i : ℤ)
  · obtain ⟨i, rfl⟩ := hj
    have hpoly : ContDiff ℝ ⊤
        (fun x : ℝ ↦ (Lagrange.basis Finset.univ
          (fun k : Fin 4 ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h) i).eval x) := by
      simpa using (Lagrange.basis Finset.univ
        (fun k : Fin 4 ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h) i).contDiff_aeval (𝕜 := ℝ) ⊤
    exact hpoly.contDiffOn.congr fun x hx ↦
      phi3Node_eq_lagrangeBasis_on_cell x₀ hh m i ⟨hx.1.le, hx.2.le⟩
  · refine (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    rw [phi3Node_def]; refine phi3_eq_zero_of_notMem fun hm ↦ hj ?_
    have h2 : x < x₀ + (m : ℝ) * h + h := by simpa [add_mul, Int.cast_add, add_assoc] using hx.2
    have hsub : x - (x₀ + (j : ℝ) * h) = (x - (x₀ + (m : ℝ) * h)) + ((m - j : ℤ) : ℝ) * h := by
      push_cast; ring
    have hlt : -3 < m - j :=
      by exact_mod_cast (by nlinarith [hm.1, h2, hh, hsub] : (-3 : ℝ) < (m - j : ℤ))
    have hgt : m - j < 2 :=
      by exact_mod_cast (by nlinarith [hm.2, hx.1, hh, hsub] : ((m - j : ℤ) : ℝ) < 2)
    have hcases : j = m - 1 ∨ j = m ∨ j = m + 1 ∨ j = m + 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp; ring⟩, ⟨3, by simp; ring⟩]

/-- Exact Lagrange second-derivative formula for `phi3Node x₀ h (m - 1 + i)` on the open cell
`(x₀ + m * h, x₀ + (m + 1) * h)`. -/
theorem iteratedDeriv_two_phi3Node_eq_lagrange (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) (i : Fin 4)
    {x : ℝ} (hx : x ∈ Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    iteratedDeriv 2 (phi3Node x₀ h (m - 1 + (i : ℤ))) x =
      (Polynomial.derivative^[2] (Lagrange.basis Finset.univ
        (fun k : Fin 4 ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h) i)).eval x := by
  have heq : Set.EqOn (phi3Node x₀ h (m - 1 + (i : ℤ)))
      (fun t ↦ (Lagrange.basis Finset.univ
        (fun k : Fin 4 ↦ x₀ + ((m - 1 + (k : ℤ) : ℤ) : ℝ) * h) i).eval t)
      (Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :=
    fun t ht ↦ phi3Node_eq_lagrangeBasis_on_cell x₀ hh m i ⟨ht.1.le, ht.2.le⟩
  rw [heq.iteratedDeriv_of_isOpen isOpen_Ioo 2 hx, iteratedDeriv_polynomial_eval]

private lemma phi3Node_on_cell_cubic (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) (i : Fin 4) :
    let c := x₀ + (m : ℝ) * h
    let a : Fin 4 → ℝ × ℝ × ℝ × ℝ :=
      ![(0, 2 * h ^ 2 / (-6 * h ^ 3), -3 * h / (-6 * h ^ 3), 1 / (-6 * h ^ 3)),
        (1, -h ^ 2 / (2 * h ^ 3), -2 * h / (2 * h ^ 3), 1 / (2 * h ^ 3)),
        (0, -2 * h ^ 2 / (-2 * h ^ 3), -h / (-2 * h ^ 3), 1 / (-2 * h ^ 3)),
        (0, -h ^ 2 / (6 * h ^ 3), 0, 1 / (6 * h ^ 3))]
    Set.EqOn (phi3Node x₀ h (m - 1 + (i : ℤ)))
      (fun t ↦ (a i).1 + (a i).2.1 * (t - c) + (a i).2.2.1 * (t - c) ^ 2 +
        (a i).2.2.2 * (t - c) ^ 3)
      (Set.Ioo c (x₀ + ((m + 1 : ℤ) : ℝ) * h)) := by
  intro c a t ht
  rw [phi3Node_eq_lagrangeBasis_on_cell x₀ hh m i ⟨ht.1.le, ht.2.le⟩,
    eval_lagrangeBasis4 x₀ h m i t]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_
    (fun z ↦ z.elim0) i) i) i) i <;>
  · simp only [a, c, Matrix.cons_val_zero, Matrix.cons_val_succ]; field_simp [hh.ne']; ring

/-- Explicit closed-form second derivative of `phi3Node x₀ h (m - 1 + i)` on the open cell
`(x₀ + m * h, x₀ + (m + 1) * h)`. -/
theorem iteratedDeriv_two_phi3Node_on_cell (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ) (i : Fin 4)
    {x : ℝ} (hx : x ∈ Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    iteratedDeriv 2 (phi3Node x₀ h (m - 1 + (i : ℤ))) x =
      let ξ := x - (x₀ + (m : ℝ) * h)
      ![(h - ξ) / h ^ 3, (3 * ξ - 2 * h) / h ^ 3, (h - 3 * ξ) / h ^ 3, ξ / h ^ 3] i := by
  rw [(phi3Node_on_cell_cubic x₀ hh m i).iteratedDeriv_of_isOpen isOpen_Ioo 2 hx,
    iteratedDeriv_two_cubic]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_
    (fun z ↦ z.elim0) i) i) i) i <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]; field_simp [hh.ne']; ring

/-- Exact second-derivative compatibility reproduction (`schemes.tex:479-480`) for polynomials
of degree `≤ 3` on `(x₀ + m * h, x₀ + (m + 1) * h)`. -/
theorem sum_iteratedDeriv_two_phi3Node_reproduces_cubic (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (m : ℤ)
    {P : ℝ[X]} (hP : P.natDegree ≤ 3) {x : ℝ}
    (hx : x ∈ Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h)) :
    ∑ i : Fin 4, P.eval (x₀ + ((m - 1 + (i : ℤ) : ℤ) : ℝ) * h) *
        iteratedDeriv 2 (phi3Node x₀ h (m - 1 + (i : ℤ))) x =
      (Polynomial.derivative^[2] P).eval x := by
  have hderiv := congrArg (fun q : ℝ[X] ↦ (Polynomial.derivative^[2] q).eval x)
    (Lagrange.eq_interpolate (cellNodes4_injective x₀ hh m).injOn (natDegree_le_three_lt_four hP))
  simp only [Lagrange.interpolate_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
    map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at hderiv
  conv_rhs => simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [hderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_two_phi3Node_eq_lagrange x₀ hh m i hx]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

end Degree3

/-! ### 3. 2D Tensor-Product Local Bases (`phi11Node`, `phi33Node`) -/

section TensorProduct2D

/-- 2D grid node `(x₀ + j * h, y₀ + k * h)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPoint2D (x₀ y₀ h : ℝ) (j k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀ + (j : ℝ) * h, y₀ + (k : ℝ) * h]

lemma gridPoint2D_def (x₀ y₀ h : ℝ) (j k : ℤ) :
    gridPoint2D x₀ y₀ h j k = WithLp.toLp 2 ![x₀ + (j : ℝ) * h, y₀ + (k : ℝ) * h] := rfl

@[simp, grind =]
theorem gridPoint2D_zero (x₀ y₀ h : ℝ) (j k : ℤ) :
    gridPoint2D x₀ y₀ h j k 0 = x₀ + (j : ℝ) * h := rfl

@[simp, grind =]
theorem gridPoint2D_one (x₀ y₀ h : ℝ) (j k : ℤ) :
    gridPoint2D x₀ y₀ h j k 1 = y₀ + (k : ℝ) * h := rfl

private lemma hasCompactSupport_tensor_prod {f g : ℝ → ℝ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : EuclideanSpace ℝ (Fin 2) ↦ f (p 0) * g (p 1)) := by
  obtain ⟨Rf, hRf⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hf.isCompact.isBounded
  obtain ⟨Rg, hRg⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hg.isCompact.isBounded
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max Rf Rg + max Rf Rg)) ?_
  intro p hp; rw [Function.mem_support, mul_ne_zero_iff] at hp
  have hp0 : |p 0| ≤ Rf := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hRf (subset_tsupport f hp.1)
  have hp1 : |p 1| ≤ Rg := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hRg (subset_tsupport g hp.2)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 = |p 0| ^ 2 + |p 1| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  exact (by nlinarith [norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1)] :
    ‖p‖ ≤ |p 0| + |p 1|).trans (add_le_add (hp0.trans (le_max_left _ _))
    (hp1.trans (le_max_right _ _)))

/-- 2D bilinear tensor-product local basis function `phi11Node` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def phi11Node (x₀ y₀ h : ℝ) (j k : ℤ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  phi1Node x₀ h j (p 0) * phi1Node y₀ h k (p 1)

lemma phi11Node_def (x₀ y₀ h : ℝ) (j k : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    phi11Node x₀ y₀ h j k p = phi1Node x₀ h j (p 0) * phi1Node y₀ h k (p 1) := rfl

@[simp, grind =]
theorem phi11Node_kronecker (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (j k m n : ℤ) :
    phi11Node x₀ y₀ h j k (gridPoint2D x₀ y₀ h m n) = if j = m ∧ k = n then 1 else 0 := by
  rw [phi11Node_def, gridPoint2D_zero, gridPoint2D_one,
    phi1Node_kronecker x₀ hh j m, phi1Node_kronecker y₀ hh k n]
  by_cases hjm : j = m <;> by_cases hkn : k = n <;> simp [hjm, hkn]

/-- Vanishing of `phi11Node` outside the 2D support rectangle. -/
theorem phi11Node_eq_zero_of_notMem (x₀ y₀ h : ℝ) (j k : ℤ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 - (x₀ + (j : ℝ) * h) ∉ Set.Ioc (-h) h ∨
      p 1 - (y₀ + (k : ℝ) * h) ∉ Set.Ioc (-h) h) : phi11Node x₀ y₀ h j k p = 0 := by
  rw [phi11Node_def, phi1Node_def, phi1Node_def]
  rcases hp with hpx | hpy
  · rw [phi1_eq_zero_of_notMem hpx, zero_mul]
  · rw [phi1_eq_zero_of_notMem hpy, mul_zero]

/-- Compact support of `phi11Node x₀ y₀ h j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasCompactSupport_phi11Node (x₀ y₀ h : ℝ) (j k : ℤ) :
    HasCompactSupport (phi11Node x₀ y₀ h j k) :=
  hasCompactSupport_tensor_prod (hasCompactSupport_phi1Node x₀ h j)
    (hasCompactSupport_phi1Node y₀ h k)

/-- Continuity of `phi11Node x₀ y₀ h j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_phi11Node (x₀ y₀ h : ℝ) (j k : ℤ) : Continuous (phi11Node x₀ y₀ h j k) :=
  ((continuous_phi1Node x₀ h j).comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mul
    ((continuous_phi1Node y₀ h k).comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)

/-- Partition of unity of the four active `phi11Node` functions on a 2D cell. -/
theorem phi11Node_partition (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (m n : ℤ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hpx : p 0 ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h))
    (hpy : p 1 ∈ Set.Icc (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)) :
    ∑ a : Fin 2, ∑ b : Fin 2, phi11Node x₀ y₀ h (m + (a : ℤ)) (n + (b : ℤ)) p = 1 := by
  have hx : ∑ a : Fin 2, phi1Node x₀ h (m + (a : ℤ)) (p 0) = 1 := by
    rw [Fin.sum_univ_two]; simpa using phi1Node_partition x₀ hh m hpx
  have hy : ∑ b : Fin 2, phi1Node y₀ h (n + (b : ℤ)) (p 1) = 1 := by
    rw [Fin.sum_univ_two]; simpa using phi1Node_partition y₀ hh n hpy
  simp_rw [phi11Node_def, ← Finset.mul_sum, hy, mul_one, hx]

/-- Exact bilinear reproduction of `c₀₀ + c₁₀ * x + c₀₁ * y + c₁₁ * x * y` by `phi11Node`. -/
theorem phi11Node_reproduces_bilinear (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (m n : ℤ)
    (c₀₀ c₁₀ c₀₁ c₁₁ : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hpx : p 0 ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h))
    (hpy : p 1 ∈ Set.Icc (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)) :
    let B : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q ↦ c₀₀ + c₁₀ * q 0 + c₀₁ * q 1 + c₁₁ * (q 0 * q 1)
    ∑ a : Fin 2, ∑ b : Fin 2,
        B (gridPoint2D x₀ y₀ h (m + (a : ℤ)) (n + (b : ℤ))) *
          phi11Node x₀ y₀ h (m + (a : ℤ)) (n + (b : ℤ)) p = B p := by
  dsimp only
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, phi11Node_def, gridPoint2D_zero, gridPoint2D_one]
  rw [phi1Node_cell_left x₀ hh m hpx, phi1Node_cell_right x₀ hh m hpx,
    phi1Node_cell_left y₀ hh n hpy, phi1Node_cell_right y₀ hh n hpy]
  push_cast; field_simp; ring

/-- 2D bicubic tensor-product local basis function `phi33Node` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def phi33Node (x₀ y₀ h : ℝ) (j k : ℤ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  phi3Node x₀ h j (p 0) * phi3Node y₀ h k (p 1)

lemma phi33Node_def (x₀ y₀ h : ℝ) (j k : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    phi33Node x₀ y₀ h j k p = phi3Node x₀ h j (p 0) * phi3Node y₀ h k (p 1) := rfl

@[simp, grind =]
theorem phi33Node_kronecker (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (j k m n : ℤ) :
    phi33Node x₀ y₀ h j k (gridPoint2D x₀ y₀ h m n) = if j = m ∧ k = n then 1 else 0 := by
  rw [phi33Node_def, gridPoint2D_zero, gridPoint2D_one,
    phi3Node_kronecker x₀ hh j m, phi3Node_kronecker y₀ hh k n]
  by_cases hjm : j = m <;> by_cases hkn : k = n <;> simp [hjm, hkn]

/-- Vanishing of `phi33Node` outside the 2D support rectangle. -/
theorem phi33Node_eq_zero_of_notMem (x₀ y₀ h : ℝ) (j k : ℤ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 - (x₀ + (j : ℝ) * h) ∉ Set.Ioc (-2 * h) (2 * h) ∨
      p 1 - (y₀ + (k : ℝ) * h) ∉ Set.Ioc (-2 * h) (2 * h)) : phi33Node x₀ y₀ h j k p = 0 := by
  rw [phi33Node_def, phi3Node_def, phi3Node_def]
  rcases hp with hpx | hpy
  · rw [phi3_eq_zero_of_notMem hpx, zero_mul]
  · rw [phi3_eq_zero_of_notMem hpy, mul_zero]

/-- Compact support of `phi33Node x₀ y₀ h j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasCompactSupport_phi33Node (x₀ y₀ h : ℝ) (j k : ℤ) :
    HasCompactSupport (phi33Node x₀ y₀ h j k) :=
  hasCompactSupport_tensor_prod (hasCompactSupport_phi3Node x₀ h j)
    (hasCompactSupport_phi3Node y₀ h k)

/-- Continuity of `phi33Node x₀ y₀ h j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_phi33Node (x₀ y₀ h : ℝ) (j k : ℤ) : Continuous (phi33Node x₀ y₀ h j k) :=
  ((continuous_phi3Node x₀ h j).comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mul
    ((continuous_phi3Node y₀ h k).comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)

/-- Partition of unity of the sixteen active `phi33Node` functions on a 2D cell. -/
theorem phi33Node_partition (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (m n : ℤ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hpx : p 0 ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h))
    (hpy : p 1 ∈ Set.Icc (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)) :
    ∑ a : Fin 4, ∑ b : Fin 4,
      phi33Node x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) p = 1 := by
  simp_rw [phi33Node_def, ← Finset.mul_sum, phi3Node_partition y₀ hh n hpy, mul_one,
    phi3Node_partition x₀ hh m hpx]

/-- Separable cubic reproduction of `P(x) * Q(y)` by `phi33Node` on a 2D cell. -/
theorem phi33Node_reproduces_mul (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (m n : ℤ)
    {P Q : ℝ[X]} (hP : P.natDegree ≤ 3) (hQ : Q.natDegree ≤ 3)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hpx : p 0 ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h))
    (hpy : p 1 ∈ Set.Icc (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)) :
    ∑ a : Fin 4, ∑ b : Fin 4,
        (P.eval (x₀ + ((m - 1 + (a : ℤ) : ℤ) : ℝ) * h) *
            Q.eval (y₀ + ((n - 1 + (b : ℤ) : ℤ) : ℝ) * h)) *
          phi33Node x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) p =
      P.eval (p 0) * Q.eval (p 1) := by
  have hrew : ∀ a b : Fin 4,
      (P.eval (x₀ + ((m - 1 + (a : ℤ) : ℤ) : ℝ) * h) *
          Q.eval (y₀ + ((n - 1 + (b : ℤ) : ℤ) : ℝ) * h)) *
        phi33Node x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) p =
      (P.eval (x₀ + ((m - 1 + (a : ℤ) : ℤ) : ℝ) * h) * phi3Node x₀ h (m - 1 + (a : ℤ)) (p 0)) *
        (Q.eval (y₀ + ((n - 1 + (b : ℤ) : ℤ) : ℝ) * h) *
          phi3Node y₀ h (n - 1 + (b : ℤ)) (p 1)) := fun a b ↦ by rw [phi33Node_def]; ring
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul,
    phi3Node_reproduces_cubic x₀ hh m hP hpx, phi3Node_reproduces_cubic y₀ hh n hQ hpy]

/-- Exact bicubic reproduction of `∑ r s, c r s * x ^ r * y ^ s` by `phi33Node`. -/
theorem phi33Node_reproduces_bicubic (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (m n : ℤ)
    (c : Fin 4 → Fin 4 → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hpx : p 0 ∈ Set.Icc (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h))
    (hpy : p 1 ∈ Set.Icc (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)) :
    let B : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q ↦ ∑ r : Fin 4, ∑ s : Fin 4, c r s * q 0 ^ (r : ℕ) * q 1 ^ (s : ℕ)
    ∑ a : Fin 4, ∑ b : Fin 4,
        B (gridPoint2D x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ))) *
          phi33Node x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) p = B p := by
  dsimp only; simp_rw [Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, r, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hr : (Polynomial.X ^ (r : ℕ) : ℝ[X]).natDegree ≤ 3 :=
    by rw [Polynomial.natDegree_X_pow]; exact Fin.is_le r
  have hs : (Polynomial.X ^ (s : ℕ) : ℝ[X]).natDegree ≤ 3 :=
    by rw [Polynomial.natDegree_X_pow]; exact Fin.is_le s
  have hmul := phi33Node_reproduces_mul x₀ y₀ hh m n hr hs hpx hpy
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hmul
  have hrew : ∀ a b : Fin 4,
      c r s * gridPoint2D x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) 0 ^ (r : ℕ) *
          gridPoint2D x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) 1 ^ (s : ℕ) *
          phi33Node x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) p =
        c r s * (((x₀ + ((m - 1 + (a : ℤ) : ℤ) : ℝ) * h) ^ (r : ℕ) *
            (y₀ + ((n - 1 + (b : ℤ) : ℤ) : ℝ) * h) ^ (s : ℕ)) *
          phi33Node x₀ y₀ h (m - 1 + (a : ℤ)) (n - 1 + (b : ℤ)) p) := fun a b ↦ by
    simp only [gridPoint2D_zero, gridPoint2D_one]; ring
  simp_rw [hrew, ← Finset.mul_sum, hmul]; ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `phi33Node x₀ y₀ h j k` on any open grid cell. -/
theorem contDiffOn_phi33Node_openCell (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (m n j k : ℤ) :
    ContDiffOn ℝ ⊤ (phi33Node x₀ y₀ h j k)
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h) ∧
        p 1 ∈ Set.Ioo (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h) ∧
      p 1 ∈ Set.Ioo (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)}
  have hp0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((contDiffOn_phi3Node_Ioo x₀ hh m j).comp hp0.contDiffOn
    (show Set.MapsTo (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) S _ from fun _ hp ↦ hp.1)).mul
    ((contDiffOn_phi3Node_Ioo y₀ hh n k).comp hp1.contDiffOn
      (show Set.MapsTo (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) S _ from fun _ hp ↦ hp.2))

/-- Exact Laplacian of `phi33Node x₀ y₀ h j k` on any open cell
`(x₀ + m * h, x₀ + (m + 1) * h) × (y₀ + n * h, y₀ + (n + 1) * h)`. -/
theorem laplacian_phi33Node_eq (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (m n j k : ℤ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hpx : p 0 ∈ Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h))
    (hpy : p 1 ∈ Set.Ioo (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)) :
    Laplacian.laplacian (phi33Node x₀ y₀ h j k) p =
      iteratedDeriv 2 (phi3Node x₀ h j) (p 0) * phi3Node y₀ h k (p 1) +
        phi3Node x₀ h j (p 0) * iteratedDeriv 2 (phi3Node y₀ h k) (p 1) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 0 ∈ Set.Ioo (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℤ) : ℝ) * h) ∧
      q 1 ∈ Set.Ioo (y₀ + (n : ℝ) * h) (y₀ + ((n + 1 : ℤ) : ℝ) * h)}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have hcd : ContDiffAt ℝ 2 (phi33Node x₀ y₀ h j k) p :=
    ((contDiffOn_phi33Node_openCell x₀ y₀ hh m n j k).of_le le_top).contDiffAt
      (hS_open.mem_nhds ⟨hpx, hpy⟩)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) p,
    Fin.sum_univ_two]
  have hline (i : Fin 2) :
      iteratedFDeriv ℝ 2 (phi33Node x₀ y₀ h j k) p ![b i, b i] =
        iteratedDeriv 2 (fun s : ℝ ↦ phi33Node x₀ y₀ h j k (p + s • b i)) 0 := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcd' : ContDiffAt ℝ 2 (phi33Node x₀ y₀ h j k) (p + (0 : ℝ) • b i) := by simpa using hcd
    have hd := hcd'.deriv_deriv_comp_add_smul
    simp only [zero_smul, add_zero] at hd; rw [← hd, iteratedDeriv_succ, iteratedDeriv_one]
  have hb0 (s : ℝ) : phi33Node x₀ y₀ h j k (p + s • b 0) =
      phi3Node x₀ h j (p 0 + s) * phi3Node y₀ h k (p 1) := by
    rw [phi33Node_def]; simp [b, EuclideanSpace.basisFun_apply]
  have hb1 (s : ℝ) : phi33Node x₀ y₀ h j k (p + s • b 1) =
      phi3Node x₀ h j (p 0) * phi3Node y₀ h k (p 1 + s) := by
    rw [phi33Node_def]; simp [b, EuclideanSpace.basisFun_apply]
  rw [hline 0, hline 1]; simp_rw [hb0, hb1]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_add]; simp

end TensorProduct2D

/-! ### 4. 1D O2 and O4 Extrapolation Operators (`extrapO2`, `extrapO4`) -/

section Extrapolation

/-- Second-order one-directional extrapolation `u_{-1} = 2 * u₀ - u₁` (`schemes.tex:699`). -/
def extrapO2 (u₀ u₁ : ℝ) : ℝ := 2 * u₀ - u₁

lemma extrapO2_def (u₀ u₁ : ℝ) : extrapO2 u₀ u₁ = 2 * u₀ - u₁ := rfl

/-- Exactness of `extrapO2` on all affine functions `x ↦ α * x + β`. -/
theorem extrapO2_reproduces_affine (x₀ h α β : ℝ) :
    extrapO2 (α * x₀ + β) (α * (x₀ + h) + β) = α * (x₀ - h) + β := by
  rw [extrapO2_def]; ring

/-- Sharp `O(h^2)` remainder bound `h^2 * M₂` for `extrapO2` on `C²` functions on
`[x₀ - h, x₀ + h]` (`0 ≤ h`). -/
theorem abs_extrapO2_sub_le (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) {u : ℝ → ℝ} {M₂ : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc (x₀ - h) (x₀ + h)))
    (hM₂ : ∀ t ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 2 u t| ≤ M₂) :
    |extrapO2 (u x₀) (u (x₀ + h)) - u (x₀ - h)| ≤ h ^ 2 * M₂ := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [show extrapO2 (u x₀) (u (x₀ + 0)) - u (x₀ - 0) = 0 by
      simp only [add_zero, sub_zero, extrapO2_def]; ring, abs_zero]; norm_num
  set p₁ : ℝ := (u (x₀ + h) - u x₀) / h; set p₀ : ℝ := u x₀ - p₁ * x₀
  let pts : Fin 3 → ℝ := fun k ↦ if k = 0 then x₀ - h else if k = 1 then x₀ else x₀ + h
  have hpts0 : pts 0 = x₀ - h := rfl
  have hpts1 : pts (Fin.succ 0) = x₀ := by simp [pts]
  have hpts2 : pts (Fin.succ (Fin.succ 0)) = x₀ + h := by simp [pts]
  have hpts_mono : StrictMono pts := Fin.strictMono_iff_lt_succ.mpr <| fun i ↦ by
    fin_cases i <;> [change x₀ - h < x₀; change x₀ < x₀ + h] <;> linarith
  have hbound := abs_sub_affine_le_of_vanish hpts_mono
    (by simpa [hpts0, show pts 2 = x₀ + h from hpts2] using hu)
    (by simpa [hpts0, show pts 2 = x₀ + h from hpts2] using hM₂) (x₀ - h) x₀ (x₀ + h) p₀ p₁
    (mul_ne_zero (by linarith) (by linarith))
    (Fin.cases
      (by rw [hpts0, div_mul_cancel₀ _ (mul_ne_zero (by linarith) (by linarith))]; ring)
      (fun i ↦ Fin.cases
        (by rw [hpts1]; dsimp only [p₀, p₁]; ring)
        (fun i ↦ Fin.cases
          (by rw [hpts2]; dsimp only [p₀, p₁]; field_simp [hpos.ne']; ring)
          (fun z ↦ z.elim0) i) i))
  have hL : p₀ + p₁ * (x₀ - h) = extrapO2 (u x₀) (u (x₀ + h)) := by
    dsimp only [p₀, p₁, extrapO2_def]; field_simp [hpos.ne']; ring
  have hq : |(x₀ - h - x₀) * (x₀ - h - (x₀ + h))| = 2 * h ^ 2 := by
    rw [show (x₀ - h - x₀) * (x₀ - h - (x₀ + h)) = 2 * h ^ 2 by ring, abs_of_pos (by positivity)]
  calc |extrapO2 (u x₀) (u (x₀ + h)) - u (x₀ - h)| = |p₀ + p₁ * (x₀ - h) - u (x₀ - h)| := by
        rw [hL]
    _ ≤ (|(x₀ - h - x₀) * (x₀ - h - (x₀ + h))| / 2) * M₂ := hbound
    _ = h ^ 2 * M₂ := by rw [hq]; ring

/-- Repaired fourth-order one-directional extrapolation `u_{-1} = 4 * u₀ - 6 * u₁ + 4 * u₂ - u₃`,
exact on polynomials of degree `≤ 3`. -/
def extrapO4 (u₀ u₁ u₂ u₃ : ℝ) : ℝ := 4 * u₀ - 6 * u₁ + 4 * u₂ - u₃

lemma extrapO4_def (u₀ u₁ u₂ u₃ : ℝ) : extrapO4 u₀ u₁ u₂ u₃ = 4 * u₀ - 6 * u₁ + 4 * u₂ - u₃ := rfl

/-- Exactness of `extrapO4` on all polynomials of degree `≤ 3`. -/
theorem extrapO4_reproduces_cubic {P : ℝ[X]} (hP : P.natDegree ≤ 3) (x₀ h : ℝ) :
    extrapO4 (P.eval x₀) (P.eval (x₀ + h)) (P.eval (x₀ + 2 * h)) (P.eval (x₀ + 3 * h)) =
      P.eval (x₀ - h) := by
  simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, extrapO4_def]; ring

/-- Verbatim fourth-order extrapolation right-hand side printed at `schemes.tex:838`,
`-4 * u₀ + 6 * u₁ - 4 * u₂ + u₃` (equals `-extrapO4 u₀ u₁ u₂ u₃`). -/
def extrapO4Source (u₀ u₁ u₂ u₃ : ℝ) : ℝ := -4 * u₀ + 6 * u₁ - 4 * u₂ + u₃

lemma extrapO4Source_def (u₀ u₁ u₂ u₃ : ℝ) :
    extrapO4Source u₀ u₁ u₂ u₃ = -4 * u₀ + 6 * u₁ - 4 * u₂ + u₃ := rfl

/-- Relation between `extrapO4Source` and `extrapO4`. -/
theorem extrapO4Source_eq_neg_extrapO4 (u₀ u₁ u₂ u₃ : ℝ) :
    extrapO4Source u₀ u₁ u₂ u₃ = -extrapO4 u₀ u₁ u₂ u₃ := by
  rw [extrapO4Source_def, extrapO4_def]; ring

/-- Source erratum counterexample (`schemes.tex:838`): `extrapO4Source` gives `-1 ≠ 1` on `1`. -/
theorem extrapO4Source_const_ne_one :
    extrapO4Source 1 1 1 1 = -1 ∧ extrapO4Source 1 1 1 1 ≠ 1 := by
  rw [extrapO4Source_def]; constructor <;> norm_num

private lemma iteratedDeriv_four_const_mul_monic_deg4 (c : ℝ) {Q : ℝ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = 4) (ξ : ℝ) :
    iteratedDeriv 4 (fun t ↦ c * Q.eval t) ξ = 24 * c := by
  have hQ_c4 : Q.coeff 4 = 1 := by rw [← hQd]; exact hQm.coeff_natDegree
  have hrem_deg : (Polynomial.C c * Q - Polynomial.C c * Polynomial.X ^ 4).natDegree < 4 := by
    by_cases hzero : Polynomial.C c * Q - Polynomial.C c * Polynomial.X ^ 4 = 0
    · simp [hzero]
    · have hle : (Polynomial.C c * Q - Polynomial.C c * Polynomial.X ^ 4).natDegree ≤ 4 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
          hQd.le) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have hne : (Polynomial.C c * Q - Polynomial.C c * Polynomial.X ^ 4).natDegree ≠ 4 :=
        fun h4 ↦ Polynomial.leadingCoeff_ne_zero.mpr hzero
          (by rw [Polynomial.leadingCoeff, h4]; simp [hQ_c4])
      omega
  have hfun : (fun t ↦ c * Q.eval t) = fun t ↦ (Polynomial.C c * Q).eval t := by ext t; simp
  rw [hfun, iteratedDeriv_polynomial_eval,
    show Polynomial.C c * Q = Polynomial.C c * Polynomial.X ^ 4 +
      (Polynomial.C c * Q - Polynomial.C c * Polynomial.X ^ 4) by ring]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Polynomial.derivative_add]
  have hrem := derivative_iterate_eq_zero_of_natDegree_lt hrem_deg
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hrem
  rw [hrem, add_zero]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat]; ring

/-- Sharp `O(h^4)` remainder bound `h^4 * M₄` for `extrapO4` on `C⁴` functions on
`[x₀ - h, x₀ + 3 * h]` (`0 ≤ h`). -/
theorem abs_extrapO4_sub_le (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) {u : ℝ → ℝ} {M₄ : ℝ}
    (hu : ContDiffOn ℝ 4 u (Set.Icc (x₀ - h) (x₀ + 3 * h)))
    (hM₄ : ∀ t ∈ Set.Icc (x₀ - h) (x₀ + 3 * h), |iteratedDeriv 4 u t| ≤ M₄) :
    |extrapO4 (u x₀) (u (x₀ + h)) (u (x₀ + 2 * h)) (u (x₀ + 3 * h)) - u (x₀ - h)| ≤
      h ^ 4 * M₄ := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [show extrapO4 (u x₀) (u (x₀ + 0)) (u (x₀ + 2 * 0)) (u (x₀ + 3 * 0)) - u (x₀ - 0) = 0 by
      simp only [add_zero, sub_zero, mul_zero, extrapO4_def]; ring, abs_zero]; norm_num
  let nodes : Fin 4 → ℝ := fun k ↦ x₀ + (k : ℝ) * h
  have hnodes_inj : Function.Injective nodes := fun a b hab ↦
    Fin.ext (Nat.cast_injective (mul_right_cancel₀ hpos.ne' (add_left_cancel hab)))
  let P₃ : ℝ[X] := Lagrange.interpolate Finset.univ nodes (fun k ↦ u (nodes k))
  have hP₃_deg : P₃.natDegree ≤ 3 := by
    have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun k ↦ u (nodes k)) hnodes_inj.injOn
    rw [Finset.card_fin] at hlt
    by_cases h0 : P₃ = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt
      exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hlt)
  have hP₃_nodes (k : Fin 4) : P₃.eval (nodes k) = u (nodes k) :=
    Lagrange.eval_interpolate_at_node (fun k ↦ u (nodes k)) hnodes_inj.injOn (Finset.mem_univ k)
  have hP₃_extrap :
      P₃.eval (x₀ - h) = extrapO4 (u x₀) (u (x₀ + h)) (u (x₀ + 2 * h)) (u (x₀ + 3 * h)) := by
    rw [← extrapO4_reproduces_cubic hP₃_deg x₀ h,
      show P₃.eval x₀ = u x₀ by simpa [nodes] using hP₃_nodes 0,
      show P₃.eval (x₀ + h) = u (x₀ + h) by simpa [nodes] using hP₃_nodes 1,
      show P₃.eval (x₀ + 2 * h) = u (x₀ + 2 * h) by
        simpa [nodes, mul_comm (2 : ℝ) h, show x₀ + h * 2 = x₀ + 2 * h by ring] using hP₃_nodes 2,
      show P₃.eval (x₀ + 3 * h) = u (x₀ + 3 * h) by
        simpa [nodes, show x₀ + h * 3 = x₀ + 3 * h by ring] using hP₃_nodes 3]
  set c : ℝ :=
    (u (x₀ - h) - extrapO4 (u x₀) (u (x₀ + h)) (u (x₀ + 2 * h)) (u (x₀ + 3 * h))) / (24 * h ^ 4)
  let Q : ℝ[X] := ∏ k : Fin 4, (Polynomial.X - Polynomial.C (nodes k))
  set g : ℝ → ℝ := fun t ↦ u t - P₃.eval t - c * Q.eval t
  have hP_cd : ContDiff ℝ 4 (fun t ↦ P₃.eval t) := by simpa using P₃.contDiff_aeval (𝕜 := ℝ) 4
  have hQ_cd : ContDiff ℝ 4 (fun t ↦ c * Q.eval t) := by
    simpa using contDiff_const.mul (Q.contDiff_aeval (𝕜 := ℝ) 4)
  let pts : Fin 5 → ℝ := Fin.cons (x₀ - h) nodes
  have hpts_mono : StrictMono pts := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
      simp only [pts, Fin.cons_zero, Fin.cons_succ, nodes]
      have : (0 : ℝ) ≤ j' := Nat.cast_nonneg _; nlinarith
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
      simp only [pts, Fin.cons_succ, nodes]
      have hlt : (i' : ℝ) < (j' : ℝ) := by exact_mod_cast (Fin.succ_lt_succ_iff.mp hij)
      nlinarith
  have hQ_left : Q.eval (x₀ - h) = 24 * h ^ 4 := by
    simp only [Q, Fin.prod_univ_four, nodes]; simp; ring
  have hpts_zero : ∀ i : Fin 5, g (pts i) = 0 := Fin.cases
    (by simp only [pts, Fin.cons_zero, g, hP₃_extrap, hQ_left, c]; field_simp [hpos.ne']; ring)
    fun k ↦ by
      have hQ_k : Q.eval (nodes k) = 0 := by
        simp only [Q, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
        exact ⟨k, Finset.mem_univ k, by simp⟩
      simp only [pts, Fin.cons_succ, g, hP₃_nodes k, hQ_k, mul_zero, sub_self]
  have hpts0 : pts 0 = x₀ - h := rfl
  have hpts4 : pts (Fin.last 4) = x₀ + 3 * h := by change nodes 3 = x₀ + 3 * h; simp [nodes]
  obtain ⟨ξ, hξ, hgξ⟩ := exists_iteratedDeriv_eq_zero_of_strictMono_zeros (k := 3) hpts_mono
    (by rw [hpts0, hpts4]; exact (hu.sub hP_cd.contDiffOn).sub hQ_cd.contDiffOn) hpts_zero
  have hu_at : ContDiffAt ℝ 4 u ξ := hu.contDiffAt (Icc_mem_nhds (hpts0 ▸ hξ.1) (hpts4 ▸ hξ.2))
  have hP4 : iteratedDeriv 4 (fun t ↦ P₃.eval t) ξ = 0 := by
    rw [iteratedDeriv_polynomial_eval,
      derivative_iterate_eq_zero_of_natDegree_lt (by omega), Polynomial.eval_zero]
  have hQ4 : iteratedDeriv 4 (fun t ↦ c * Q.eval t) ξ = 24 * c :=
    iteratedDeriv_four_const_mul_monic_deg4 c
      (Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (nodes k)) (by simp) ξ
  have hg4 : iteratedDeriv 4 g ξ = iteratedDeriv 4 u ξ - 24 * c := by
    change iteratedDeriv 4 (fun t ↦ (u t - P₃.eval t) - c * Q.eval t) ξ = _
    rw [iteratedDeriv_fun_sub (hu_at.sub hP_cd.contDiffAt) hQ_cd.contDiffAt,
      iteratedDeriv_fun_sub hu_at hP_cd.contDiffAt, hP4, hQ4, sub_zero]
  rw [show (3 + 1 : ℕ) = 4 from rfl, hg4] at hgξ
  have herr :
      extrapO4 (u x₀) (u (x₀ + h)) (u (x₀ + 2 * h)) (u (x₀ + 3 * h)) - u (x₀ - h) =
        -(h ^ 4 * iteratedDeriv 4 u ξ) := by
    have hc : u (x₀ - h) -
        extrapO4 (u x₀) (u (x₀ + h)) (u (x₀ + 2 * h)) (u (x₀ + 3 * h)) = c * (24 * h ^ 4) := by
      dsimp only [c]; field_simp [hpos.ne']
    have h24c : 24 * c = iteratedDeriv 4 u ξ := by linarith
    rw [show c * (24 * h ^ 4) = (24 * c) * h ^ 4 by ring, h24c] at hc; linarith
  rw [herr, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hh 4)]
  exact mul_le_mul_of_nonneg_left (hM₄ ξ ⟨hpts0 ▸ hξ.1.le, hpts4 ▸ hξ.2.le⟩) (pow_nonneg hh 4)

end Extrapolation

end Papers.arxiv_2211_06133
