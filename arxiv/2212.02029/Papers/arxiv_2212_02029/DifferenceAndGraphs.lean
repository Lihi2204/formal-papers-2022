module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Livschitz, Weiqing Gu, "The LG
   Fibration", arXiv:2212.02029, https://arxiv.org/abs/2212.02029. Original paper copyright (c)
   2022 Daniel Livschitz, Weiqing Gu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02029.LGDefs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card

/-!
# Sections 5–6: Inner-Product Difference Function and Selected Graphs

Formalization of Sections 5 and 6 (lines 1025–1209) of Livschitz and Gu, *The LG Fibration*
(`arXiv:2212.02029`), verified under standard Lean axioms:

1. **Section 5**: multicomplex inner product of simple rotations, exact `n = 2` difference formula
   `diffFn_two_eq` and vanishing characterization `diffFn_two_eq_zero_iff`, plus general-`n`
   vanishing criteria (`diffFn_eq_zero_of_cos_sub_eq_s1Sign_mul` with `n = 3` sharpness witness,
   and `diffFn_eq_zero_of_sin_mul_eq_zero`).
2. **Section 6**: parametric `n = 2` LG curve `lgParamCurve` on `S²`, continuity
   `continuous_lgParamCurve`, non-differentiability locus `{0, π}` with `1` (odd `a ≥ 1`) or `2`
   (even `a ≥ 1`) image points, and `XY` cross-section rose petal counts (`a` vs. `2 * a`).
-/

public section

namespace Papers.arxiv_2212_02029

open scoped InnerProductSpace Matrix

/-! ### Section 5: Multicomplex Inner Product and Difference Function -/

section MulticomplexDifference

/-- Reduction of `Multicomplex.inner` between two simple rotation products to an inner product
against `1` and to the product of angle-difference cosines. -/
theorem multicomplex_rotProd_inner_diff (n : ℕ) (α β : Fin n → ℝ) :
    Multicomplex.inner (Multicomplex.rotProd n α) (Multicomplex.rotProd n β) =
        Multicomplex.inner (Multicomplex.rotProd n (fun k ↦ α k - β k)) 1 ∧
      Multicomplex.inner (Multicomplex.rotProd n (fun k ↦ α k - β k)) 1 =
        ∏ k : Fin n, Real.cos (α k - β k) := by
  have h1 := Multicomplex.inner_rotProd n α β
  have h2 : Multicomplex.inner (Multicomplex.rotProd n (fun k ↦ α k - β k)) 1 =
      ∏ k : Fin n, Real.cos (α k - β k) := by
    rw [← Multicomplex.rotProd_zero n, Multicomplex.inner_rotProd]
    exact Finset.prod_congr rfl fun k _ ↦ by simp
  exact ⟨h1.trans h2.symm, h2⟩

/-- Expresses `diffFn n α β` as `|Multicomplex.inner - ⟪projGen, projGen⟫_ℝ|`. -/
theorem diffFn_eq_abs_inner_sub_proj (n : ℕ) (α β : Fin n → ℝ) :
    diffFn n α β =
      |Multicomplex.inner (Multicomplex.rotProd n α) (Multicomplex.rotProd n β) -
        ⟪(projGen n ⟨Multicomplex.rotProd n α, rotProd_mem_simpleRotGroup α⟩ :
            EuclideanSpace ℝ (Fin (n + 1))),
          (projGen n ⟨Multicomplex.rotProd n β, rotProd_mem_simpleRotGroup β⟩ :
            EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ| := by
  rw [diffFn_def, Multicomplex.inner_rotProd, projGen_rotProd, projGen_rotProd]

/-- Sign product `s1Sign α₁ * s1Sign β₁` expressed via the normalized quotient modulo `π`. -/
theorem s1Sign_mul_s1Sign_eq_neg_one_zpow (α₁ β₁ : ℝ) :
    s1Sign α₁ * s1Sign β₁ =
      (-1 : ℝ) ^ ⌊(α₁ + β₁ - realModPi α₁ - realModPi β₁) / Real.pi⌋ := by
  have hdiv : (α₁ + β₁ - realModPi α₁ - realModPi β₁) / Real.pi =
      ((⌊α₁ / Real.pi⌋ + ⌊β₁ / Real.pi⌋ : ℤ) : ℝ) := by
    rw [realModPi_def, realModPi_def]; push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hdiv, Int.floor_intCast, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), s1Sign_def, s1Sign_def]

/-- Exact formula for `diffFn 2 ![α₁, α₂] ![β₁, β₂]`. -/
theorem diffFn_two_eq (α₁ α₂ β₁ β₂ : ℝ) :
    diffFn 2 ![α₁, α₂] ![β₁, β₂] =
      |Real.sin α₂ * Real.sin β₂ * (Real.cos (α₁ - β₁) - s1Sign α₁ * s1Sign β₁)| := by
  rw [diffFn_def]
  have hprod : (∏ k : Fin 2, Real.cos (![α₁, α₂] k - ![β₁, β₂] k)) =
      Real.cos (α₁ - β₁) * Real.cos (α₂ - β₂) := by rw [Fin.prod_univ_two]; rfl
  have hinner : ⟪projAngles 2 ![α₁, α₂], projAngles 2 ![β₁, β₂]⟫_ℝ =
      (Real.cos α₁ * Real.cos α₂) * (Real.cos β₁ * Real.cos β₂) +
        (Real.sin α₁ * Real.cos α₂) * (Real.sin β₁ * Real.cos β₂) +
        (Real.sin α₂ * s1Sign α₁) * (Real.sin β₂ * s1Sign β₁) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, projAngles_zero, Fin.prod_univ_two,
      show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl,
      projAngles_succ_index, show Finset.Ioi (0 : Fin 2) = {1} from by decide,
      show Finset.Iio (0 : Fin 2) = ∅ from by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ from by decide,
      show Finset.Iio (1 : Fin 2) = {0} from by decide,
      Finset.prod_singleton, Finset.prod_empty, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hprod, hinner, Real.cos_sub α₁ β₁, Real.cos_sub α₂ β₂]; congr 1; ring

/-- Vanishing characterization for `diffFn 2 ![α₁, α₂] ![β₁, β₂]`. -/
theorem diffFn_two_eq_zero_iff (α₁ α₂ β₁ β₂ : ℝ) :
    diffFn 2 ![α₁, α₂] ![β₁, β₂] = 0 ↔
      Real.sin α₂ * Real.sin β₂ = 0 ∨ Real.cos (α₁ - β₁) = s1Sign α₁ * s1Sign β₁ := by
  rw [diffFn_two_eq, abs_eq_zero, mul_eq_zero, sub_eq_zero]

private lemma cos_one_iff_of_abs_lt_pi {x : ℝ} (hx : |x| < Real.pi) : Real.cos x = 1 ↔ x = 0 := by
  rw [← Real.cos_abs x, ← Real.cos_zero]
  exact ⟨fun h ↦ abs_eq_zero.mp
    (Real.injOn_cos ⟨abs_nonneg x, hx.le⟩ ⟨le_rfl, Real.pi_pos.le⟩ h), fun h ↦ by simp [h]⟩

private lemma cos_neg_one_iff_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2 * Real.pi) :
    Real.cos x = -1 ↔ x = Real.pi := by
  have h1 : Real.cos x = -1 ↔ Real.cos (x - Real.pi) = 1 := by
    rw [Real.cos_sub_pi]; constructor <;> intro h <;> linarith
  rw [h1, cos_one_iff_of_abs_lt_pi (abs_lt.mpr ⟨by linarith, by linarith⟩), sub_eq_zero]

/-- Characterization of `Real.cos (α₁ - β₁) = s1Sign α₁ * s1Sign β₁` for `α₁, β₁ ∈ [0, 2π)`. -/
theorem cos_sub_eq_s1Sign_mul_Ico_iff {α₁ β₁ : ℝ}
    (hα : α₁ ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β₁ ∈ Set.Ico 0 (2 * Real.pi)) :
    Real.cos (α₁ - β₁) = s1Sign α₁ * s1Sign β₁ ↔ α₁ = β₁ ∨ |α₁ - β₁| = Real.pi := by
  have hsame : ∀ habs : |α₁ - β₁| < Real.pi,
      Real.cos (α₁ - β₁) = 1 ↔ α₁ = β₁ ∨ |α₁ - β₁| = Real.pi := fun habs ↦ by
    rw [cos_one_iff_of_abs_lt_pi habs]
    exact ⟨fun h ↦ Or.inl (sub_eq_zero.mp h), fun h ↦ by
      rcases h with rfl | hpi; exacts [sub_self α₁, absurd hpi habs.ne]⟩
  have hdiff : ∀ (u v : ℝ), u ∈ Set.Ico 0 Real.pi → v ∈ Set.Ico Real.pi (2 * Real.pi) →
      (Real.cos (u - v) = -1 ↔ u = v ∨ |u - v| = Real.pi) := fun u v hu hv ↦ by
    have hpos : 0 < v - u := by linarith [hu.2, hv.1]
    rw [← Real.cos_neg (u - v), neg_sub, cos_neg_one_iff_of_Ioo hpos (by linarith [hu.1, hv.2])]
    exact ⟨fun h ↦ Or.inr (by rw [abs_sub_comm, abs_of_pos hpos, h]), fun h ↦ by
      rcases h with rfl | hpi
      · linarith
      · rwa [abs_sub_comm, abs_of_pos hpos] at hpi⟩
  by_cases hα_pi : α₁ < Real.pi <;> by_cases hβ_pi : β₁ < Real.pi
  · rw [s1Sign_eq_one_of_mem_Ico ⟨hα.1, hα_pi⟩, s1Sign_eq_one_of_mem_Ico ⟨hβ.1, hβ_pi⟩, mul_one]
    exact hsame (abs_lt.mpr ⟨by linarith [hα.1, hβ_pi], by linarith [hβ.1, hα_pi]⟩)
  · rw [s1Sign_eq_one_of_mem_Ico ⟨hα.1, hα_pi⟩,
      s1Sign_eq_neg_one_of_mem_Ico ⟨not_lt.mp hβ_pi, hβ.2⟩, mul_neg_one]
    exact hdiff α₁ β₁ ⟨hα.1, hα_pi⟩ ⟨not_lt.mp hβ_pi, hβ.2⟩
  · rw [s1Sign_eq_neg_one_of_mem_Ico ⟨not_lt.mp hα_pi, hα.2⟩,
      s1Sign_eq_one_of_mem_Ico ⟨hβ.1, hβ_pi⟩, neg_one_mul, ← Real.cos_neg (α₁ - β₁), neg_sub,
      abs_sub_comm, eq_comm (a := α₁) (b := β₁)]
    exact hdiff β₁ α₁ ⟨hβ.1, hβ_pi⟩ ⟨not_lt.mp hα_pi, hα.2⟩
  · rw [s1Sign_eq_neg_one_of_mem_Ico ⟨not_lt.mp hα_pi, hα.2⟩,
      s1Sign_eq_neg_one_of_mem_Ico ⟨not_lt.mp hβ_pi, hβ.2⟩, neg_one_mul, neg_neg]
    exact hsame (abs_lt.mpr ⟨by linarith [not_lt.mp hα_pi, hβ.2],
      by linarith [not_lt.mp hβ_pi, hα.2]⟩)

/-- Vanishing characterization for `diffFn 2 ![α₁, α₂] ![β₁, β₂]` when `α₁, β₁ ∈ [0, 2π)`. -/
theorem diffFn_two_eq_zero_Ico_iff {α₁ β₁ : ℝ}
    (hα : α₁ ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β₁ ∈ Set.Ico 0 (2 * Real.pi)) (α₂ β₂ : ℝ) :
    diffFn 2 ![α₁, α₂] ![β₁, β₂] = 0 ↔
      Real.sin α₂ * Real.sin β₂ = 0 ∨ α₁ = β₁ ∨ |α₁ - β₁| = Real.pi := by
  rw [diffFn_two_eq_zero_iff, cos_sub_eq_s1Sign_mul_Ico_iff hα hβ]

/-- In dimension `n = 1`, `diffFn 1 α β` vanishes identically for all angle inputs. -/
theorem diffFn_one_eq_zero (α β : Fin 1 → ℝ) : diffFn 1 α β = 0 := by
  rw [diffFn_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.prod_univ_one, Fin.isValue, RCLike.inner_apply, conj_trivial, projAngles_zero,
    show (1 : Fin 2) = Fin.succ 0 from rfl, projAngles_succ_index,
    show Finset.Ioi (0 : Fin 1) = ∅ from by decide,
    show Finset.Iio (0 : Fin 1) = ∅ from by decide, Finset.prod_empty, mul_one]
  rw [mul_comm (Real.cos (β 0)), mul_comm (Real.sin (β 0)), ← Real.cos_sub (α 0) (β 0),
    sub_self, abs_zero]

/-- In dimension `n = 2`, `Real.cos (α 0 - β 0) = s1Sign (α 0) * s1Sign (β 0)` suffices for
`diffFn 2 α β = 0`. -/
theorem diffFn_two_eq_zero_of_cos_sub_eq_s1Sign_mul {α β : Fin 2 → ℝ}
    (h0 : Real.cos (α 0 - β 0) = s1Sign (α 0) * s1Sign (β 0)) : diffFn 2 α β = 0 := by
  rw [show α = ![α 0, α 1] from by ext i; fin_cases i <;> rfl,
    show β = ![β 0, β 1] from by ext i; fin_cases i <;> rfl, diffFn_two_eq_zero_iff]
  exact Or.inr h0

private lemma finset_Ioi_castSucc_sub {n : ℕ} (j : Fin n) :
    Finset.Ioi j.castSucc = insert (Fin.last n) ((Finset.Ioi j).map Fin.castSuccEmb) := by
  ext k; exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
    (fun m ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, Fin.le_last]) k

private lemma finset_Iio_castSucc_sub {n : ℕ} (j : Fin n) :
    Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb := by
  ext k; exact Fin.lastCases (by simp) (fun m ↦ by simp [Fin.castSucc_lt_castSucc_iff]) k

private lemma finset_Iio_last_sub (n : ℕ) :
    Finset.Iio (Fin.last n) = Finset.univ.map Fin.castSuccEmb := by
  ext k; exact Fin.lastCases (by simp) (fun j ↦ by simp) k

private lemma inner_projAngles_succ (m : ℕ) (α β : Fin (m + 2) → ℝ)
    (hα : ∀ k : Fin (m + 2), 0 < k.val → k.val < m + 1 → s1Sign (α k) = 1)
    (hβ : ∀ k : Fin (m + 2), 0 < k.val → k.val < m + 1 → s1Sign (β k) = 1) :
    ⟪projAngles (m + 2) α, projAngles (m + 2) β⟫_ℝ =
      Real.cos (α (Fin.last (m + 1))) * Real.cos (β (Fin.last (m + 1))) *
          ⟪projAngles (m + 1) (fun j ↦ α j.castSucc),
            projAngles (m + 1) (fun j ↦ β j.castSucc)⟫_ℝ +
        Real.sin (α (Fin.last (m + 1))) * Real.sin (β (Fin.last (m + 1))) *
          (s1Sign (α 0) * s1Sign (β 0)) := by
  let L : Fin (m + 2) := Fin.last (m + 1)
  have h0_eq : ∀ γ : Fin (m + 2) → ℝ,
      projAngles (m + 2) γ 0 = Real.cos (γ L) * projAngles (m + 1) (fun i ↦ γ i.castSucc) 0 :=
    fun γ ↦ by rw [projAngles_zero, projAngles_zero, Fin.prod_univ_castSucc]; ring
  have hstep : ∀ (γ : Fin (m + 2) → ℝ) (j : Fin (m + 1)), projAngles (m + 2) γ j.castSucc.succ =
      Real.cos (γ L) * projAngles (m + 1) (fun i ↦ γ i.castSucc) j.succ := fun γ j ↦ by
    rw [projAngles_succ_index, projAngles_succ_index, finset_Ioi_castSucc_sub,
      finset_Iio_castSucc_sub, Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply]; ring
  have hIoiL : Finset.Ioi L = ∅ := by ext k; simp [L, Fin.not_lt.mpr (Fin.le_last k)]
  have hL : ∀ γ : Fin (m + 2) → ℝ,
      (∀ k : Fin (m + 2), 0 < k.val → k.val < m + 1 → s1Sign (γ k) = 1) →
      projAngles (m + 2) γ L.succ = Real.sin (γ L) * s1Sign (γ 0) := fun γ hγ ↦ by
    have hones :
        (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), s1Sign (γ (Fin.castSuccEmb j))) = 1 :=
      Finset.prod_eq_one fun j hj ↦
        hγ j.castSucc (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1)) j.isLt
    rw [projAngles_succ_index, hIoiL, Finset.prod_empty, mul_one,
      show L = Fin.last (m + 1) from rfl, finset_Iio_last_sub, Finset.prod_map,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin (m + 1) ↦ s1Sign (γ (Fin.castSuccEmb j)))
        (Finset.mem_univ 0), hones, mul_one]; rfl
  rw [PiLp.inner_apply]
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  conv_rhs => lhs; rhs; rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h0_eq α, h0_eq β, hL α hα, hL β hβ]
  have hsum : (∑ x : Fin (m + 1), projAngles (m + 2) β x.castSucc.succ *
        projAngles (m + 2) α x.castSucc.succ) =
      Real.cos (α L) * Real.cos (β L) * ∑ x : Fin (m + 1),
        projAngles (m + 1) (fun j ↦ β j.castSucc) x.succ *
          projAngles (m + 1) (fun j ↦ α j.castSucc) x.succ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hstep α j, hstep β j]; ring
  rw [hsum]; ring

private lemma inner_projAngles_eq_prod_cos_aux :
    ∀ (m : ℕ) {α β : Fin (m + 1) → ℝ},
      α ∈ Multicomplex.fundamentalDomain (m + 1) →
      β ∈ Multicomplex.fundamentalDomain (m + 1) →
      Real.cos (α 0 - β 0) = s1Sign (α 0) * s1Sign (β 0) →
      (∀ k : Fin (m + 1), 0 < k.val → k.val + 1 < m + 1 → α k = β k) →
      ⟪projAngles (m + 1) α, projAngles (m + 1) β⟫_ℝ = ∏ k : Fin (m + 1), Real.cos (α k - β k)
  | 0, α, β, _, _, _, _ => by
    have h0 := diffFn_one_eq_zero α β
    rw [diffFn_def, abs_eq_zero, sub_eq_zero] at h0; exact h0.symm
  | m + 1, α, β, hα, hβ, h0, hmid => by
    have hinit : ∀ {γ : Fin (m + 2) → ℝ}, γ ∈ Multicomplex.fundamentalDomain (m + 2) →
        (fun j : Fin (m + 1) ↦ γ j.castSucc) ∈ Multicomplex.fundamentalDomain (m + 1) := by
      intro γ hγ; rw [Multicomplex.mem_fundamentalDomain_iff] at hγ ⊢
      exact ⟨fun _ ↦ hγ.1 (Nat.zero_lt_succ (m + 1)), fun k hk ↦ hγ.2 k.castSucc hk⟩
    have hsgn : ∀ {γ : Fin (m + 2) → ℝ}, γ ∈ Multicomplex.fundamentalDomain (m + 2) →
        ∀ k : Fin (m + 2), 0 < k.val → k.val < m + 1 → s1Sign (γ k) = 1 :=
      fun hγ k hk _ ↦ s1Sign_eq_one_of_mem_Ico
        ((Multicomplex.mem_fundamentalDomain_iff (m + 2) _).mp hγ |>.2 k hk)
    have hih := inner_projAngles_eq_prod_cos_aux m (hinit hα) (hinit hβ) h0
      (fun k hk1 hk2 ↦ hmid k.castSucc hk1 (by simpa using Nat.lt_succ_of_lt hk2))
    have hprod_red : (∏ j : Fin (m + 1), Real.cos (α j.castSucc - β j.castSucc)) =
        Real.cos (α 0 - β 0) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin (m + 1) ↦ Real.cos (α j.castSucc - β j.castSucc)) (Finset.mem_univ 0),
        Finset.prod_eq_one fun j hj ↦ by
          rw [hmid j.castSucc (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1))
            (Nat.succ_lt_succ j.isLt), sub_self, Real.cos_zero], mul_one]
      rfl
    rw [inner_projAngles_succ m α β (hsgn hα) (hsgn hβ), hih, hprod_red, ← h0,
      Fin.prod_univ_castSucc, hprod_red]
    simp only [Real.cos_sub]; ring

/-- Inductive inner-product identity for `projAngles` on `Multicomplex.fundamentalDomain n` when
`Real.cos (α 0 - β 0) = s1Sign (α 0) * s1Sign (β 0)` and intermediate coordinates `0 < k < n - 1`
agree (vacuous for `n = 1, 2`). -/
theorem inner_projAngles_eq_prod_cos_of_cos_sub_eq_s1Sign_mul {n : ℕ} (hn : 1 ≤ n) :
    ∀ {α β : Fin n → ℝ},
      α ∈ Multicomplex.fundamentalDomain n → β ∈ Multicomplex.fundamentalDomain n →
      Real.cos (α ⟨0, hn⟩ - β ⟨0, hn⟩) = s1Sign (α ⟨0, hn⟩) * s1Sign (β ⟨0, hn⟩) →
      (∀ k : Fin n, 0 < k.val → k.val + 1 < n → α k = β k) →
      ⟪projAngles n α, projAngles n β⟫_ℝ = ∏ k : Fin n, Real.cos (α k - β k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact fun hα hβ h0 hmid ↦ inner_projAngles_eq_prod_cos_aux m hα hβ h0 hmid

/-- General vanishing criterion for `diffFn` on `Multicomplex.fundamentalDomain n` when
`Real.cos (α 0 - β 0) = s1Sign (α 0) * s1Sign (β 0)` and intermediate coordinates `0 < k < n - 1`
agree (vacuous for `n = 1, 2`). -/
theorem diffFn_eq_zero_of_cos_sub_eq_s1Sign_mul {n : ℕ} (hn : 1 ≤ n) {α β : Fin n → ℝ}
    (hα : α ∈ Multicomplex.fundamentalDomain n) (hβ : β ∈ Multicomplex.fundamentalDomain n)
    (h0 : Real.cos (α ⟨0, hn⟩ - β ⟨0, hn⟩) = s1Sign (α ⟨0, hn⟩) * s1Sign (β ⟨0, hn⟩))
    (hmid : ∀ k : Fin n, 0 < k.val → k.val + 1 < n → α k = β k) : diffFn n α β = 0 := by
  rw [diffFn_def, inner_projAngles_eq_prod_cos_of_cos_sub_eq_s1Sign_mul hn hα hβ h0 hmid,
    sub_self, abs_zero]

/-- Sharpness witness for `n = 3`: `![0, π/2, π/4]` and `![0, 0, π/4]` lie in
`Multicomplex.fundamentalDomain 3` with `Real.cos (α 0 - β 0) = s1Sign (α 0) * s1Sign (β 0)`,
yet `diffFn 3 α β = 1 / 2 ≠ 0` because `α 1 ≠ β 1`. -/
theorem diffFn_three_cos_sub_eq_s1Sign_mul_ne_zero_witness :
    let α : Fin 3 → ℝ := ![0, Real.pi / 2, Real.pi / 4]
    let β : Fin 3 → ℝ := ![0, 0, Real.pi / 4]
    α ∈ Multicomplex.fundamentalDomain 3 ∧ β ∈ Multicomplex.fundamentalDomain 3 ∧
      Real.cos (α 0 - β 0) = s1Sign (α 0) * s1Sign (β 0) ∧
      diffFn 3 α β = 1 / 2 ∧ diffFn 3 α β ≠ 0 := by
  intro α β
  have hpi4 : Real.pi / 4 ∈ Set.Ico 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi2 : Real.pi / 2 ∈ Set.Ico 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hmem : ∀ γ : Fin 3 → ℝ, γ 0 ∈ Set.Ico 0 (2 * Real.pi) →
      γ 1 ∈ Set.Ico 0 Real.pi → γ 2 ∈ Set.Ico 0 Real.pi →
      γ ∈ Multicomplex.fundamentalDomain 3 := fun γ h0 h1 h2 ↦
    (Multicomplex.mem_fundamentalDomain_iff 3 γ).mpr
      ⟨fun _ ↦ h0, fun k hk ↦ by fin_cases k <;> [simp at hk; exact h1; exact h2]⟩
  have hα := hmem α ⟨le_rfl, Real.two_pi_pos⟩ hpi2 hpi4
  have hβ := hmem β ⟨le_rfl, Real.two_pi_pos⟩ ⟨le_rfl, Real.pi_pos⟩ hpi4
  have hdiff : diffFn 3 α β = 1 / 2 := by
    have hprod : (∏ k : Fin 3, Real.cos (α k - β k)) = 0 := by
      rw [Fin.prod_univ_three]; simp [α, β, Real.cos_pi_div_two]
    have hα0 : projAngles 3 α 0 = 0 := by
      rw [projAngles_zero, Fin.prod_univ_three]; simp [α, Real.cos_pi_div_two]
    have hα1 : projAngles 3 α (Fin.succ 0) = 0 := by rw [projAngles_succ_index]; simp [α]
    have hβ2 : projAngles 3 β (Fin.succ 1) = 0 := by rw [projAngles_succ_index]; simp [β]
    have h3 : projAngles 3 α (Fin.succ 2) = Real.sin (Real.pi / 4) ∧
        projAngles 3 β (Fin.succ 2) = Real.sin (Real.pi / 4) := by
      simp only [projAngles_succ_index, show Finset.Ioi (2 : Fin 3) = ∅ from by decide,
        show Finset.Iio (2 : Fin 3) = {0, 1} from by decide, Finset.prod_empty, mul_one,
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      exact ⟨by simp [α, s1Sign_eq_one_of_mem_Ico hpi2], by simp [β]⟩
    have hinner : ⟪projAngles 3 α, projAngles 3 β⟫_ℝ = 1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_four, show (1 : Fin 4) = Fin.succ 0 from rfl,
        show (2 : Fin 4) = Fin.succ 1 from rfl, show (3 : Fin 4) = Fin.succ 2 from rfl]
      simp only [RCLike.inner_apply, conj_trivial, hα0, hα1, hβ2, h3.1, h3.2, mul_zero, zero_mul,
        add_zero, zero_add]
      rw [Real.sin_pi_div_four, ← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [diffFn_def, hprod, hinner]; norm_num
  exact ⟨hα, hβ, by simp [α, β], hdiff, by rw [hdiff]; norm_num⟩

/-- Vanishing criterion for `diffFn` when `∀ k : Fin n, 0 < k.val → sin (α k) * sin (β k) = 0`.
-/
theorem diffFn_eq_zero_of_sin_mul_eq_zero {n : ℕ} {α β : Fin n → ℝ}
    (hsin : ∀ k : Fin n, 0 < k.val → Real.sin (α k) * Real.sin (β k) = 0) :
    diffFn n α β = 0 := by
  cases n with
  | zero => rw [diffFn_def, PiLp.inner_apply, Fin.sum_univ_one]; simp
  | succ m =>
    rw [diffFn_def]
    have hIoi0 : Finset.univ.erase (0 : Fin (m + 1)) = Finset.Ioi 0 := by ext k; simp
    have hprod : (∏ k : Fin (m + 1), Real.cos (α k - β k)) = Real.cos (α 0 - β 0) *
        ∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), Real.cos (α ℓ) * Real.cos (β ℓ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin (m + 1) ↦ Real.cos (α k - β k))
        (Finset.mem_univ 0), hIoi0]
      exact congrArg _ (Finset.prod_congr rfl fun ℓ hℓ ↦ by
        rw [Real.cos_sub, hsin ℓ (Fin.lt_def.mp (Finset.mem_Ioi.mp hℓ)), add_zero])
    have hinner : ⟪projAngles (m + 1) α, projAngles (m + 1) β⟫_ℝ = Real.cos (α 0 - β 0) *
        ∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), Real.cos (α ℓ) * Real.cos (β ℓ) := by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [projAngles_zero, projAngles_succ_index]
      have hrest : (∑ x : Fin m,
          (Real.sin (β x.succ) * (∏ ℓ ∈ Finset.Ioi x.succ, Real.cos (β ℓ)) *
            ∏ j ∈ Finset.Iio x.succ, s1Sign (β j)) *
          (Real.sin (α x.succ) * (∏ ℓ ∈ Finset.Ioi x.succ, Real.cos (α ℓ)) *
            ∏ j ∈ Finset.Iio x.succ, s1Sign (α j))) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have h0 := hsin x.succ (Fin.succ_pos x)
          linear_combination ((∏ ℓ ∈ Finset.Ioi x.succ, Real.cos (α ℓ)) *
            (∏ j ∈ Finset.Iio x.succ, s1Sign (α j)) * (∏ ℓ ∈ Finset.Ioi x.succ, Real.cos (β ℓ)) *
            (∏ j ∈ Finset.Iio x.succ, s1Sign (β j))) * h0
      simp only [hrest, add_zero, show Finset.Iio (0 : Fin (m + 1)) = ∅ from by ext k; simp,
        Finset.prod_empty, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin (m + 1) ↦ Real.cos (α k))
          (Finset.mem_univ 0), ← Finset.mul_prod_erase Finset.univ
          (fun k : Fin (m + 1) ↦ Real.cos (β k)) (Finset.mem_univ 0), hIoi0, Real.cos_sub (α 0)]
      linear_combination (Real.cos (α 0) * Real.cos (β 0) + Real.sin (α 0) * Real.sin (β 0)) *
        (Finset.prod_mul_distrib :
          (∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), Real.cos (α ℓ) * Real.cos (β ℓ)) =
            (∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), Real.cos (α ℓ)) *
              ∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), Real.cos (β ℓ)).symm
    rw [hprod, hinner, sub_self, abs_zero]

end MulticomplexDifference

/-! ### Section 6: Selected Graphs, Non-Differentiability, and Rose Curves -/

section SelectedGraphs

/-- Parametric curve of the `n = 2` LG fibration projection along `θ₂ = a * θ₁`. -/
noncomputable def lgParamCurve (a θ₁ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁),
    s1Sign θ₁ * Real.sin (a * θ₁)]

/-- Explicit formula for `lgParamCurve`. -/
theorem lgParamCurve_def (a θ₁ : ℝ) : lgParamCurve a θ₁ = !₂[Real.cos θ₁ * Real.cos (a * θ₁),
    Real.sin θ₁ * Real.cos (a * θ₁), s1Sign θ₁ * Real.sin (a * θ₁)] := by rfl

/-- Coordinate evaluation of `lgParamCurve`. -/
@[simp]
theorem lgParamCurve_apply (a θ₁ : ℝ) (i : Fin 3) : lgParamCurve a θ₁ i =
    ![Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁),
      s1Sign θ₁ * Real.sin (a * θ₁)] i := by rfl

/-- Standard polyspherical comparison curve in `ℝ³` along `θ₂ = a * θ₁`. -/
noncomputable def stdParamCurve (a θ₁ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁), Real.sin (a * θ₁)]

/-- Explicit formula for `stdParamCurve`. -/
theorem stdParamCurve_def (a θ₁ : ℝ) : stdParamCurve a θ₁ =
    !₂[Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁), Real.sin (a * θ₁)] := by
  rfl

/-- Coordinate evaluation of `stdParamCurve`. -/
@[simp]
theorem stdParamCurve_apply (a θ₁ : ℝ) (i : Fin 3) : stdParamCurve a θ₁ i =
    ![Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁), Real.sin (a * θ₁)] i := by
  rfl

/-- Identification of `lgParamCurve a θ₁` with `projGen 2` evaluated at `rotProd 2 ![θ₁, a * θ₁]`.
-/
theorem lgParamCurve_eq_projGen (a θ₁ : ℝ) :
    lgParamCurve a θ₁ =
      (projGen 2 ⟨Multicomplex.rotProd 2 ![θ₁, a * θ₁],
          rotProd_mem_simpleRotGroup ![θ₁, a * θ₁]⟩ :
        EuclideanSpace ℝ (Fin 3)) := by
  rw [projGen_rotProd]; ext i; fin_cases i
  · change Real.cos θ₁ * Real.cos (a * θ₁) = projAngles 2 ![θ₁, a * θ₁] 0
    rw [projAngles_zero, Fin.prod_univ_two]; rfl
  · change Real.sin θ₁ * Real.cos (a * θ₁) = projAngles 2 ![θ₁, a * θ₁] (Fin.succ 0)
    rw [projAngles_succ_index, show Finset.Ioi (0 : Fin 2) = {1} from by decide,
      show Finset.Iio (0 : Fin 2) = ∅ from by decide, Finset.prod_singleton,
      Finset.prod_empty, mul_one]; rfl
  · change s1Sign θ₁ * Real.sin (a * θ₁) = projAngles 2 ![θ₁, a * θ₁] (Fin.succ 1)
    rw [projAngles_succ_index, show Finset.Ioi (1 : Fin 2) = ∅ from by decide,
      show Finset.Iio (1 : Fin 2) = {0} from by decide, Finset.prod_empty,
      Finset.prod_singleton, mul_one, mul_comm]; rfl

/-- Every point of `lgParamCurve a θ₁` lies on `S²`. -/
theorem lgParamCurve_mem_sphere (a θ₁ : ℝ) :
    lgParamCurve a θ₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [lgParamCurve_eq_projGen]
  exact (projGen 2 ⟨Multicomplex.rotProd 2 ![θ₁, a * θ₁],
    rotProd_mem_simpleRotGroup ![θ₁, a * θ₁]⟩).2

/-- Specialization of `lgParamCurve` to `a = 1`. -/
theorem lgParamCurve_one (θ₁ : ℝ) : lgParamCurve 1 θ₁ =
    !₂[Real.cos θ₁ * Real.cos θ₁, Real.sin θ₁ * Real.cos θ₁, s1Sign θ₁ * Real.sin θ₁] := by
  ext i; fin_cases i <;> simp

/-- Specialization of `lgParamCurve` to `a = 2`. -/
theorem lgParamCurve_two (θ₁ : ℝ) : lgParamCurve 2 θ₁ = !₂[Real.cos θ₁ * Real.cos (2 * θ₁),
    Real.sin θ₁ * Real.cos (2 * θ₁), s1Sign θ₁ * Real.sin (2 * θ₁)] := by rw [lgParamCurve_def]

/-- On `[0, π)`, `lgParamCurve a` agrees with `stdParamCurve a`. -/
theorem lgParamCurve_eq_std_of_Ico (a : ℝ) {θ₁ : ℝ} (hθ : θ₁ ∈ Set.Ico 0 Real.pi) :
    lgParamCurve a θ₁ = stdParamCurve a θ₁ := by
  ext i; fin_cases i <;> simp [s1Sign_eq_one_of_mem_Ico hθ]

/-- On `[π, 2π)`, `lgParamCurve a` flips the third coordinate of `stdParamCurve a`. -/
theorem lgParamCurve_eq_flip_std_of_Ico (a : ℝ) {θ₁ : ℝ}
    (hθ : θ₁ ∈ Set.Ico Real.pi (2 * Real.pi)) :
    lgParamCurve a θ₁ = !₂[Real.cos θ₁ * Real.cos (a * θ₁),
      Real.sin θ₁ * Real.cos (a * θ₁), -Real.sin (a * θ₁)] := by
  ext i; fin_cases i <;> simp [s1Sign_eq_neg_one_of_mem_Ico hθ]

private lemma s1Sign_eq_on_Ioo (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k + 1 : ℤ) : ℝ) * Real.pi)) :
    s1Sign x = (-1 : ℝ) ^ k := by
  rw [s1Sign_def, Int.floor_eq_iff.mpr ⟨(le_div_iff₀ Real.pi_pos).mpr hx.1.le,
    (div_lt_iff₀ Real.pi_pos).mpr (by simpa using hx.2)⟩]

private lemma sin_nat_mul_int_mul_pi (a : ℕ) (k : ℤ) :
    Real.sin ((a : ℝ) * ((k : ℝ) * Real.pi)) = 0 := by
  rw [show (a : ℝ) * ((k : ℝ) * Real.pi) = (((a : ℤ) * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.sin_int_mul_pi ((a : ℤ) * k)

/-- Away from integer multiples of `π`, `lgParamCurve (a : ℝ)` is differentiable. -/
theorem differentiableAt_lgParamCurve_of_not_int_mul_pi (a : ℕ) {t : ℝ}
    (ht : ∀ k : ℤ, t ≠ (k : ℝ) * Real.pi) : DifferentiableAt ℝ (lgParamCurve (a : ℝ)) t := by
  let k : ℤ := ⌊t / Real.pi⌋
  have hk_lt : (k : ℝ) * Real.pi < t :=
    lt_of_le_of_ne ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le (t / Real.pi))) (ht k).symm
  have hk_upper : t < ((k + 1 : ℤ) : ℝ) * Real.pi := by
    push_cast; exact (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (t / Real.pi))
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun x ↦
    L ![Real.cos x * Real.cos ((a : ℝ) * x),
      Real.sin x * Real.cos ((a : ℝ) * x), (-1 : ℝ) ^ k * Real.sin ((a : ℝ) * x)]
  have hf_diff : DifferentiableAt ℝ f t := by
    refine L.differentiableAt.comp t (differentiableAt_pi.mpr fun i ↦ ?_)
    have ha_diff : DifferentiableAt ℝ (fun x : ℝ ↦ (a : ℝ) * x) t :=
      (differentiableAt_const _).mul differentiableAt_id
    fin_cases i
    · exact Real.differentiableAt_cos.mul (Real.differentiableAt_cos.comp t ha_diff)
    · exact Real.differentiableAt_sin.mul (Real.differentiableAt_cos.comp t ha_diff)
    · exact (differentiableAt_const _).mul (Real.differentiableAt_sin.comp t ha_diff)
  exact hf_diff.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hk_lt hk_upper] with x hx
    ext i; fin_cases i <;> simp [f, L, s1Sign_eq_on_Ioo k hx])

/-- For every `a : ℕ`, `lgParamCurve (a : ℝ)` is continuous on `ℝ`. -/
theorem continuous_lgParamCurve (a : ℕ) : Continuous (lgParamCurve (a : ℝ)) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : ∀ k : ℤ, t ≠ (k : ℝ) * Real.pi
  · exact (differentiableAt_lgParamCurve_of_not_int_mul_pi a ht).continuousAt
  · push Not at ht; obtain ⟨k, rfl⟩ := ht
    have h2 :
        ContinuousAt (fun x : ℝ ↦ s1Sign x * Real.sin ((a : ℝ) * x)) ((k : ℝ) * Real.pi) := by
      rw [ContinuousAt, sin_nat_mul_int_mul_pi, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun x : ℝ ↦ ‖s1Sign x * Real.sin ((a : ℝ) * x)‖) =
          fun x : ℝ ↦ |Real.sin ((a : ℝ) * x)| := by
        ext x; rcases s1Sign_eq_one_or_neg_one x with hs | hs <;> simp [hs]
      have hsin_cont : Continuous (fun x : ℝ ↦ |Real.sin ((a : ℝ) * x)|) :=
        continuous_abs.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      rw [hnorm]; simpa [sin_nat_mul_int_mul_pi] using
        (hsin_cont.continuousAt (x := (k : ℝ) * Real.pi)).tendsto
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_cos.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousAt
    · exact (Real.continuous_sin.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousAt
    · exact h2

/-- At every integer multiple of `π`, `lgParamCurve (a : ℝ)` is non-differentiable for `1 ≤ a`. -/
theorem not_differentiableAt_lgParamCurve_int_mul_pi {a : ℕ} (ha : 1 ≤ a) (k : ℤ) :
    ¬ DifferentiableAt ℝ (lgParamCurve (a : ℝ)) ((k : ℝ) * Real.pi) := by
  intro hdiff; let t : ℝ := (k : ℝ) * Real.pi
  have hd : HasDerivAt (fun x : ℝ ↦ lgParamCurve (a : ℝ) x 2)
      (deriv (fun x : ℝ ↦ lgParamCurve (a : ℝ) x 2) t) t :=
    (((ContinuousLinearMap.proj (2 : Fin 3)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).differentiableAt.comp
        t hdiff).hasDerivAt
  let c : ℝ := (-1 : ℝ) ^ k * ((a : ℝ) * (-1 : ℝ) ^ ((a : ℤ) * k))
  let gpos : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ k * Real.sin ((a : ℝ) * x)
  have hd_pos : HasDerivAt gpos c t := by
    have hcos : Real.cos ((a : ℝ) * t) = (-1 : ℝ) ^ ((a : ℤ) * k) := by
      rw [show (a : ℝ) * t = (((a : ℤ) * k : ℤ) : ℝ) * Real.pi by dsimp [t]; push_cast; ring,
        Real.cos_int_mul_pi]
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin ((a : ℝ) * x))
        (Real.cos ((a : ℝ) * t) * (a : ℝ)) t :=
      (Real.hasDerivAt_sin ((a : ℝ) * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (a : ℝ))
    convert hsin.const_mul ((-1 : ℝ) ^ k) using 1; rw [hcos]; dsimp [c]; ring
  have hev_pos : (fun x : ℝ ↦ lgParamCurve (a : ℝ) x 2) =ᶠ[nhdsWithin t (Set.Ioi t)] gpos := by
    filter_upwards [Ioo_mem_nhdsGT (show t < ((k + 1 : ℤ) : ℝ) * Real.pi by
      dsimp [t]; push_cast; linarith [Real.pi_pos])] with x hx
    simp [gpos, s1Sign_eq_on_Ioo k hx]
  have hev_neg :
      (fun x : ℝ ↦ lgParamCurve (a : ℝ) x 2) =ᶠ[nhdsWithin t (Set.Iio t)] (-gpos) := by
    filter_upwards [Ioo_mem_nhdsLT (show ((k - 1 : ℤ) : ℝ) * Real.pi < t by
      dsimp [t]; push_cast; linarith [Real.pi_pos])] with x hx
    have hs := s1Sign_eq_on_Ioo (k - 1) (by simpa [sub_add_cancel] using hx)
    have hpow : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num
    simp [gpos, hs, hpow]
  have h1 : deriv (fun x : ℝ ↦ lgParamCurve (a : ℝ) x 2) t = c :=
    (uniqueDiffWithinAt_Ioi t).eq_deriv _ hd.hasDerivWithinAt
      (hd_pos.hasDerivWithinAt.congr_of_eventuallyEq hev_pos
        (by simp [gpos, t, sin_nat_mul_int_mul_pi]))
  have h2 : deriv (fun x : ℝ ↦ lgParamCurve (a : ℝ) x 2) t = -c :=
    (uniqueDiffWithinAt_Iio t).eq_deriv _ hd.hasDerivWithinAt
      (hd_pos.neg.hasDerivWithinAt.congr_of_eventuallyEq hev_neg
        (by simp [gpos, t, sin_nat_mul_int_mul_pi]))
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (zpow_ne_zero ((a : ℤ) * k) (by norm_num))) (by linarith : c = 0)

/-- Exact set of non-differentiable parameter values in `[0, 2π)` for `1 ≤ a`. -/
theorem lgParamCurve_nonDiff_Ico_eq (a : ℕ) (ha : 1 ≤ a) :
    {t ∈ Set.Ico 0 (2 * Real.pi) | ¬ DifferentiableAt ℝ (lgParamCurve (a : ℝ)) t} =
      {0, Real.pi} := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨htIco, hnd⟩; by_contra hne; push Not at hne
    refine hnd (differentiableAt_lgParamCurve_of_not_int_mul_pi a fun k hk ↦ ?_)
    have hk0 : (0 : ℤ) ≤ k := by
      exact_mod_cast (by nlinarith [htIco.1, hk, Real.pi_pos] : (0 : ℝ) ≤ k)
    have hk2 : k < 2 := by
      exact_mod_cast (by nlinarith [htIco.2, hk, Real.pi_pos] : (k : ℝ) < 2)
    interval_cases k; exacts [hne.1 (by simpa using hk), hne.2 (by simpa using hk)]
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, Real.two_pi_pos⟩,
        by simpa using not_differentiableAt_lgParamCurve_int_mul_pi ha 0⟩
    · exact ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
        by simpa using not_differentiableAt_lgParamCurve_int_mul_pi ha 1⟩

/-- When `a` is odd, `lgParamCurve (a : ℝ)` is `π`-periodic. -/
theorem lgParamCurve_odd_period_pi {a : ℕ} (ha : Odd a) (t : ℝ) :
    lgParamCurve (a : ℝ) (t + Real.pi) = lgParamCurve (a : ℝ) t := by
  obtain ⟨j, rfl⟩ := ha
  have hmul : (↑(2 * j + 1) : ℝ) * (t + Real.pi) =
      (↑(2 * j + 1) : ℝ) * t + Real.pi + (j : ℝ) * (2 * Real.pi) := by push_cast; ring
  have hcos : Real.cos ((↑(2 * j + 1) : ℝ) * (t + Real.pi)) =
      -Real.cos ((↑(2 * j + 1) : ℝ) * t) := by
    rw [hmul, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hsin : Real.sin ((↑(2 * j + 1) : ℝ) * (t + Real.pi)) =
      -Real.sin ((↑(2 * j + 1) : ℝ) * t) := by
    rw [hmul, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  push_cast at hcos hsin; ext i; fin_cases i <;> simp [hcos, hsin]

/-- For odd `a ≥ 1`, the non-differentiable points in `[0, 2π)` have image cardinality `1`. -/
theorem lgParamCurve_nonDiff_image_odd_ncard {a : ℕ} (ha : Odd a) (ha1 : 1 ≤ a) :
    (lgParamCurve (a : ℝ) ''
      {t ∈ Set.Ico 0 (2 * Real.pi) |
        ¬ DifferentiableAt ℝ (lgParamCurve (a : ℝ)) t}).ncard = 1 := by
  rw [lgParamCurve_nonDiff_Ico_eq a ha1]
  have hpi : lgParamCurve (a : ℝ) Real.pi = lgParamCurve (a : ℝ) 0 := by
    simp [← lgParamCurve_odd_period_pi ha 0]
  rw [show lgParamCurve (a : ℝ) '' {0, Real.pi} = {lgParamCurve (a : ℝ) 0} from by
    ext p; simp [hpi], Set.ncard_singleton]

/-- For even `a ≥ 1`, the non-differentiable points in `[0, 2π)` have image cardinality `2`. -/
theorem lgParamCurve_nonDiff_image_even_ncard {a : ℕ} (ha : Even a) (ha1 : 1 ≤ a) :
    (lgParamCurve (a : ℝ) ''
      {t ∈ Set.Ico 0 (2 * Real.pi) | ¬ DifferentiableAt ℝ (lgParamCurve (a : ℝ)) t}).ncard =
        2 := by
  rw [lgParamCurve_nonDiff_Ico_eq a ha1]; obtain ⟨j, rfl⟩ := ha
  have hcos : Real.cos ((↑(j + j) : ℝ) * Real.pi) = 1 := by
    rw [show (↑(j + j) : ℝ) * Real.pi = (j : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi j
  have hne : lgParamCurve (↑(j + j) : ℝ) 0 ≠ lgParamCurve (↑(j + j) : ℝ) Real.pi := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp only [lgParamCurve_apply, Matrix.cons_val_zero, mul_zero, Real.cos_zero, mul_one,
      Real.cos_pi, hcos] at h0; norm_num at h0
  rw [Set.image_pair, Set.ncard_pair hne]

/-- `XY`-plane projection of `lgParamCurve` forming a rose curve. -/
noncomputable def lgParamCurveXY (a θ₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁)]

/-- Explicit formula for `lgParamCurveXY`. -/
theorem lgParamCurveXY_def (a θ₁ : ℝ) : lgParamCurveXY a θ₁ =
    !₂[Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁)] := by rfl

/-- Coordinate evaluation of `lgParamCurveXY`. -/
@[simp]
theorem lgParamCurveXY_apply (a θ₁ : ℝ) (i : Fin 2) : lgParamCurveXY a θ₁ i =
    ![Real.cos θ₁ * Real.cos (a * θ₁), Real.sin θ₁ * Real.cos (a * θ₁)] i := by rfl

/-- Euclidean norm of the `XY` cross-section curve `lgParamCurveXY a θ₁`. -/
theorem norm_lgParamCurveXY (a θ₁ : ℝ) : ‖lgParamCurveXY a θ₁‖ = |Real.cos (a * θ₁)| := by
  have hsq : ‖lgParamCurveXY a θ₁‖ ^ 2 = |Real.cos (a * θ₁)| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
    simp only [lgParamCurveXY_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination Real.cos (a * θ₁) ^ 2 * Real.cos_sq_add_sin_sq θ₁
  nlinarith [norm_nonneg (lgParamCurveXY a θ₁), abs_nonneg (Real.cos (a * θ₁))]

/-- Set of outer petal tips (unit-norm points) on the `XY` rose curve over `[0, 2π)`. -/
noncomputable def roseTips (a : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ lgParamCurveXY (a : ℝ) '' Set.Ico 0 (2 * Real.pi) | ‖p‖ = 1}

/-- Explicit formula for `roseTips`. -/
theorem roseTips_def (a : ℕ) :
    roseTips a = {p ∈ lgParamCurveXY (a : ℝ) '' Set.Ico 0 (2 * Real.pi) | ‖p‖ = 1} := by rfl

/-- Membership characterization for `roseTips`. -/
@[simp]
theorem mem_roseTips_iff (a : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ roseTips a ↔ p ∈ lgParamCurveXY (a : ℝ) '' Set.Ico 0 (2 * Real.pi) ∧ ‖p‖ = 1 := by
  rw [roseTips_def]; rfl

private noncomputable def roseTipPoint (a m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  lgParamCurveXY (a : ℝ) ((m : ℝ) * Real.pi / (a : ℝ))

private lemma roseTipPoint_mem_roseTips {a : ℕ} (ha : 1 ≤ a) (m : Fin (2 * a)) :
    roseTipPoint a m.val ∈ roseTips a := by
  rw [mem_roseTips_iff]; have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  refine ⟨⟨(m.val : ℝ) * Real.pi / (a : ℝ), ⟨by positivity, ?_⟩, rfl⟩, ?_⟩
  · rw [div_lt_iff₀ ha_pos]; have hm : (m.val : ℝ) < 2 * (a : ℝ) := by exact_mod_cast m.isLt
    nlinarith [Real.pi_pos]
  · rw [roseTipPoint, norm_lgParamCurveXY, mul_div_cancel₀ _ ha_pos.ne', Real.cos_nat_mul_pi]
    simp

private lemma mem_roseTips_exists_fin {a : ℕ} (ha : 1 ≤ a) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ roseTips a) : ∃ m : Fin (2 * a), roseTipPoint a m.val = p := by
  rw [mem_roseTips_iff] at hp; obtain ⟨⟨θ, hθ, rfl⟩, hnorm⟩ := hp
  rw [norm_lgParamCurveXY] at hnorm
  have hsq : Real.cos ((a : ℝ) * θ) ^ 2 = 1 := by rw [← sq_abs, hnorm, one_pow]
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (sq_eq_zero_iff.mp (by
    linarith [Real.sin_sq_add_cos_sq ((a : ℝ) * θ)]))
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hm0 : (0 : ℤ) ≤ m := by
    exact_mod_cast (by nlinarith [hθ.1, ha_pos, Real.pi_pos] : (0 : ℝ) ≤ m)
  have hm2a : m < 2 * (a : ℤ) := by
    exact_mod_cast (by nlinarith [hθ.2, ha_pos, Real.pi_pos] : (m : ℝ) < 2 * (a : ℝ))
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  have hθ_eq : θ = (m.toNat : ℝ) * Real.pi / (a : ℝ) := by
    rw [← Int.cast_natCast m.toNat, Int.toNat_of_nonneg hm0]
    exact (eq_div_iff ha_pos.ne').mpr (by linarith)
  rw [roseTipPoint, ← hθ_eq]

private lemma roseTipPoint_eq_iff {a : ℕ} (ha : 1 ≤ a) (m k : ℕ) :
    roseTipPoint a m = roseTipPoint a k ↔
      (2 * (a : ℤ)) ∣ ((m : ℤ) - (k : ℤ)) * ((a : ℤ) + 1) := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : ℕ → ℝ := fun j ↦ (j : ℝ) * ((a : ℝ) + 1) * Real.pi / (a : ℝ)
  have hcoord : ∀ j : ℕ, roseTipPoint a j = !₂[Real.cos (φ j), Real.sin (φ j)] := fun j ↦ by
    have hmul : (a : ℝ) * ((j : ℝ) * Real.pi / (a : ℝ)) = (j : ℝ) * Real.pi :=
      mul_div_cancel₀ _ ha_ne
    have hφ : φ j = (j : ℝ) * Real.pi / (a : ℝ) + (j : ℕ) * Real.pi := by
      dsimp [φ]; field_simp [ha_ne]; ring
    ext i; fin_cases i
    · simp [roseTipPoint, hmul, Real.cos_nat_mul_pi, hφ, Real.cos_add_nat_mul_pi]; ring
    · simp [roseTipPoint, hmul, Real.cos_nat_mul_pi, hφ, Real.sin_add_nat_mul_pi]; ring
  have hd : φ m - φ k = (((m : ℤ) - (k : ℤ)) * ((a : ℤ) + 1) : ℝ) * Real.pi / (a : ℝ) := by
    dsimp [φ]; push_cast; ring
  rw [hcoord m, hcoord k]
  constructor
  · intro heq
    have hexp : Complex.exp ((φ m : ℂ) * Complex.I) = Complex.exp ((φ k : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin,
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq :
          Real.cos (φ m) = Real.cos (φ k)),
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq :
          Real.sin (φ m) = Real.sin (φ k))]
    obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hreal : φ m - φ k = (q : ℝ) * (2 * Real.pi) := by
      have him : φ m = φ k + (q : ℝ) * (2 * Real.pi) := by
        simpa [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im] using
          congrArg Complex.im hq
      linarith
    refine ⟨q, Int.cast_injective (α := ℝ) ?_⟩
    have h1 : (((m : ℤ) - (k : ℤ)) * ((a : ℤ) + 1) : ℝ) = (φ m - φ k) * (a : ℝ) / Real.pi := by
      rw [hd]; field_simp [ha_ne, Real.pi_ne_zero]
    push_cast at h1 ⊢; rw [h1, hreal]; field_simp [ha_ne, Real.pi_ne_zero]
  · rintro ⟨q, hq⟩
    have hsub : (((m : ℤ) - (k : ℤ)) * ((a : ℤ) + 1) : ℝ) = ((2 * (a : ℤ) * q : ℤ) : ℝ) := by
      exact_mod_cast hq
    have hφ_eq : φ m = φ k + (q : ℝ) * (2 * Real.pi) := by
      have hdiff : φ m - φ k = (q : ℝ) * (2 * Real.pi) := by
        rw [hd, hsub]; push_cast; field_simp [ha_ne]
      linarith
    ext i; fin_cases i <;>
      simp [hφ_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma eq_of_sub_eq_mul_of_lt {M m k : ℕ} {q : ℤ} (hm : m < M) (hk : k < M)
    (hq : (m : ℤ) - (k : ℤ) = (M : ℤ) * q) : m = k := by
  have h1 : -(M : ℤ) < (M : ℤ) * q := by omega
  have h2 : (M : ℤ) * q < M := by omega
  have hq0 : q = 0 := by nlinarith [show (0 : ℤ) < M by omega]
  subst hq0; omega

/-- For odd `a ≥ 1`, the `XY` cross-section rose curve has exactly `a` outer petal tips. -/
theorem roseTips_odd_ncard {a : ℕ} (ha : Odd a) (ha1 : 1 ≤ a) : (roseTips a).ncard = a := by
  obtain ⟨j, hj⟩ := ha
  have ha_int : (a : ℤ) + 1 = 2 * ((j : ℤ) + 1) := by omega
  have hcop : IsCoprime (a : ℤ) ((j : ℤ) + 1) := ⟨-1, 2, by omega⟩
  have hequiv : ∀ m k : ℕ, roseTipPoint a m = roseTipPoint a k ↔
      (a : ℤ) ∣ ((m : ℤ) - (k : ℤ)) := fun m k ↦ by
    rw [roseTipPoint_eq_iff ha1 m k, ha_int,
      show ((m : ℤ) - (k : ℤ)) * (2 * ((j : ℤ) + 1)) = 2 * (((m : ℤ) - (k : ℤ)) * ((j : ℤ) + 1))
        by ring, Int.mul_dvd_mul_iff_left (by norm_num)]
    exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h _⟩
  have him : roseTips a = Set.range (fun k : Fin a ↦ roseTipPoint a k.val) := by
    ext p; constructor
    · intro hp; obtain ⟨m, rfl⟩ := mem_roseTips_exists_fin ha1 hp; have hm_lt := m.isLt
      by_cases hm : m.val < a
      · exact ⟨⟨m.val, hm⟩, rfl⟩
      · refine ⟨⟨m.val - a, by omega⟩, ?_⟩
        rw [hequiv]; refine ⟨-1, ?_⟩
        change ((m.val - a : ℕ) : ℤ) - (m.val : ℤ) = (a : ℤ) * (-1); omega
    · rintro ⟨k, rfl⟩; exact roseTipPoint_mem_roseTips ha1 ⟨k.val, by omega⟩
  have hinj : Function.Injective (fun k : Fin a ↦ roseTipPoint a k.val) := fun k₁ k₂ hk ↦
    let ⟨_, hq⟩ := (hequiv k₁.val k₂.val).mp hk
    Fin.ext (eq_of_sub_eq_mul_of_lt k₁.isLt k₂.isLt hq)
  rw [him, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- For even `a ≥ 1`, the `XY` cross-section rose curve has exactly `2 * a` outer petal tips. -/
theorem roseTips_even_ncard {a : ℕ} (ha : Even a) (ha1 : 1 ≤ a) : (roseTips a).ncard = 2 * a := by
  obtain ⟨j, hj⟩ := ha
  have hcop : IsCoprime (2 * (a : ℤ)) ((a : ℤ) + 1) :=
    ⟨(j : ℤ), 1 - (a : ℤ), by push_cast [hj]; ring⟩
  have hinj : Function.Injective (fun m : Fin (2 * a) ↦ roseTipPoint a m.val) := fun m₁ m₂ hm ↦
    let ⟨_, hq⟩ := hcop.dvd_of_dvd_mul_right ((roseTipPoint_eq_iff ha1 m₁.val m₂.val).mp hm)
    Fin.ext (eq_of_sub_eq_mul_of_lt m₁.isLt m₂.isLt hq)
  have him : roseTips a = Set.range (fun m : Fin (2 * a) ↦ roseTipPoint a m.val) := by
    ext p; exact ⟨fun hp ↦ let ⟨m, hm⟩ := mem_roseTips_exists_fin ha1 hp; ⟨m, hm⟩,
      fun ⟨m, hm⟩ ↦ hm ▸ roseTipPoint_mem_roseTips ha1 m⟩
  rw [him, Set.ncard_range_of_injective hinj, Nat.card_fin]

end SelectedGraphs

end Papers.arxiv_2212_02029
