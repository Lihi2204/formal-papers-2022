module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.VertexConfig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Polygon Templates and 2D Exactness of Vertex Configuration Domains

Formalizes Remark 2 (`rem::2D`) of Villanueva, Müller, and Houska, *Configuration-Constrained
Tube MPC*, `arXiv:2208.12554`, under standard Lean axioms.

## Main declarations

- `planarTemplate`: the normalized 2D template matrix with rows $[\cos\varphi_i, \sin\varphi_i]$.
- `planarTemplate_polyhedron_isBounded`, `planarTemplate_ones_isEntirelySimple`: boundedness and
  entire simplicity of the initial unit polygon $P(Y, \mathbf{1})$.
- `planarVertexConfigMatrix`, `planarVertexConfigDomain_eq_matrix_le`: explicit sparse cyclic
  tridiagonal conic constraint matrix $E$ characterizing $\mathbb{Y}_{\mathcal{V}}$ in 2D.
- `planar_exists_vertexConfig_eq`: exactness/universality of $\mathbb{Y}_{\mathcal{V}}$ in
  $\mathbb{R}^2$ via the support function (`eq::ysupport`).

## Source correspondence

Formalizes Section 3.5 Remark 2 (`rem::2D`, `eq::ysupport`) of `arXiv:2208.12554`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

section Planar2D

/-- The normalized 2D template matrix $Y \in \mathbb{R}^{m \times 2}$ with rows
$Y_i = [\cos \varphi_i, \sin \varphi_i]$. -/
noncomputable def planarTemplate {m : ℕ} (φ : Fin m → ℝ) : Matrix (Fin m) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then Real.cos (φ i) else Real.sin (φ i)

theorem planarTemplate_def {m : ℕ} (φ : Fin m → ℝ) :
    planarTemplate φ =
      Matrix.of fun i j ↦ if j = 0 then Real.cos (φ i) else Real.sin (φ i) := by rfl

@[simp]
theorem planarTemplate_apply {m : ℕ} (φ : Fin m → ℝ) (i : Fin m) (j : Fin 2) :
    planarTemplate φ i j = if j = 0 then Real.cos (φ i) else Real.sin (φ i) := by rfl

theorem planarTemplate_mulVec_apply {m : ℕ} (φ : Fin m → ℝ) (x : Fin 2 → ℝ) (i : Fin m) :
    (planarTemplate φ *ᵥ x) i = Real.cos (φ i) * x 0 + Real.sin (φ i) * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma fin_val_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) : ((1 : Fin m) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) : ((2 : Fin m) : ℕ) = 2 := by
  change (Fin.ofNat m 2).val = 2
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_one_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin m) = 0 := by rw [← add_sub_cancel_left i (1 : Fin m), h, sub_self]
  have hv := congrArg Fin.val h1
  rw [fin_val_one hm, Fin.val_zero] at hv
  omega

private lemma fin_add_two_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) : i + 2 ≠ i := by
  intro h
  have h2 : (2 : Fin m) = 0 := by rw [← add_sub_cancel_left i (2 : Fin m), h, sub_self]
  have hv := congrArg Fin.val h2
  rw [fin_val_two hm, Fin.val_zero] at hv
  omega

private lemma fin_add_one_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i + 1 + 1 = i + 2 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    rw [Fin.val_add, fin_val_one hm, fin_val_two hm, Nat.mod_eq_of_lt (by omega : 1 + 1 < m)])

private lemma fin_add_two_ne_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i + 2 ≠ i + 1 := by
  intro h
  rw [← fin_add_one_add_one hm i] at h
  exact fin_add_one_ne_self hm (i + 1) h

private def cyclicFin {m : ℕ} (hm : 3 ≤ m) (k : ℤ) : Fin m :=
  ⟨(k % (m : ℤ)).toNat, by
    have hm_pos : (0 : ℤ) < m := by omega
    have h1 := Int.emod_nonneg k hm_pos.ne'
    have h2 := Int.emod_lt_of_pos k hm_pos
    omega⟩

private lemma cyclicFin_coe_nat {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cyclicFin hm (i.1 : ℤ) = i := by
  ext
  have hlt : (i.1 : ℤ) < m := Int.ofNat_lt.mpr i.2
  simp [cyclicFin, Int.emod_eq_of_lt (Int.natCast_nonneg i.1) hlt]

private lemma cyclicFin_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (k : ℤ) :
    cyclicFin hm (k + 1) = cyclicFin hm k + 1 := by
  ext
  have hm_pos : (0 : ℤ) < m := by omega
  have h1 := Int.emod_nonneg k hm_pos.ne'
  have h3 := Int.emod_nonneg (k + 1) hm_pos.ne'
  rw [Fin.val_add, fin_val_one hm]
  change ((k + 1) % (m : ℤ)).toNat = ((k % (m : ℤ)).toNat + 1) % m
  zify
  simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3]
  rw [Int.add_emod, Int.emod_eq_of_lt (by norm_num : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < m)]

private lemma cyclicFin_add_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) (k : ℤ) :
    cyclicFin hm (k + 2) = cyclicFin hm k + 2 := by
  rw [show k + 2 = k + 1 + 1 by ring, cyclicFin_add_one, cyclicFin_add_one,
    fin_add_one_add_one hm]

private lemma cyclicFin_add_m {m : ℕ} (hm : 3 ≤ m) (k : ℤ) :
    cyclicFin hm (k + (m : ℤ)) = cyclicFin hm k := by
  ext; simp [cyclicFin]

private noncomputable def unwrapAngle {m : ℕ} (hm : 3 ≤ m) (φ : Fin m → ℝ) (k : ℤ) : ℝ :=
  φ (cyclicFin hm k) + ((k / (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi)

private lemma unwrapAngle_add_m {m : ℕ} (hm : 3 ≤ m) (φ : Fin m → ℝ) (k : ℤ) :
    unwrapAngle hm φ (k + (m : ℤ)) = unwrapAngle hm φ k + 2 * Real.pi := by
  have hm_pos : (0 : ℤ) < m := by omega
  have hdiv : (k + (m : ℤ)) / (m : ℤ) = k / (m : ℤ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hm_pos.ne']
  simp only [unwrapAngle, cyclicFin_add_m, hdiv, Int.cast_add, Int.cast_one]
  ring

private lemma cos_unwrapAngle {m : ℕ} (hm : 3 ≤ m) (φ : Fin m → ℝ) (k : ℤ) :
    Real.cos (unwrapAngle hm φ k) = Real.cos (φ (cyclicFin hm k)) :=
  Real.cos_add_int_mul_two_pi _ _

private lemma sin_unwrapAngle {m : ℕ} (hm : 3 ≤ m) (φ : Fin m → ℝ) (k : ℤ) :
    Real.sin (unwrapAngle hm φ k) = Real.sin (φ (cyclicFin hm k)) :=
  Real.sin_add_int_mul_two_pi _ _

private lemma sin_unwrapAngle_sub {m : ℕ} (hm : 3 ≤ m) (φ : Fin m → ℝ) (k l : ℤ) :
    Real.sin (unwrapAngle hm φ k - unwrapAngle hm φ l) =
      Real.sin (φ (cyclicFin hm k) - φ (cyclicFin hm l)) := by
  have heq : unwrapAngle hm φ k - unwrapAngle hm φ l =
      (φ (cyclicFin hm k) - φ (cyclicFin hm l)) +
        (((k / (m : ℤ) - l / (m : ℤ) : ℤ) : ℝ)) * (2 * Real.pi) := by
    simp only [unwrapAngle]; push_cast; ring
  rw [heq, Real.sin_add_int_mul_two_pi]

private lemma unwrapAngle_succ_gap {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩) (k : ℤ) :
    0 < unwrapAngle hm φ (k + 1) - unwrapAngle hm φ k ∧
      unwrapAngle hm φ (k + 1) - unwrapAngle hm φ k < Real.pi := by
  have hm_pos : (0 : ℤ) < m := by omega
  let r : ℕ := (k % (m : ℤ)).toNat
  have hr_lt : r < m := by have := Int.emod_lt_of_pos k hm_pos; omega
  have h1 := Int.emod_nonneg k hm_pos.ne'
  have hk_eq : k = (m : ℤ) * (k / (m : ℤ)) + (r : ℤ) := by
    have := Int.mul_ediv_add_emod k (m : ℤ); omega
  have hcyc : cyclicFin hm k = ⟨r, hr_lt⟩ := rfl
  by_cases hr1 : r + 1 < m
  · have hk1_div : (k + 1) / (m : ℤ) = k / (m : ℤ) := by
      conv_lhs => rw [hk_eq, add_assoc]
      rw [Int.mul_add_ediv_left _ _ hm_pos.ne']
      have : ((r : ℤ) + 1) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    have hk1_mod : ((k + 1) % (m : ℤ)).toNat = r + 1 := by
      conv_lhs => rw [hk_eq, add_assoc]
      rw [Int.mul_add_emod_self_left]
      have : ((r : ℤ) + 1) % (m : ℤ) = (r : ℤ) + 1 := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hcyc1 : cyclicFin hm (k + 1) = ⟨r + 1, hr1⟩ := by ext; exact hk1_mod
    have hdiff : unwrapAngle hm φ (k + 1) - unwrapAngle hm φ k =
        φ ⟨r + 1, hr1⟩ - φ ⟨r, hr_lt⟩ := by simp [unwrapAngle, hcyc, hcyc1, hk1_div]
    rw [hdiff]
    exact ⟨sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))), hgap ⟨r, by omega⟩⟩
  · have hr_eq : r = m - 1 := by omega
    have hk1_div : (k + 1) / (m : ℤ) = k / (m : ℤ) + 1 := by
      conv_lhs => rw [hk_eq, add_assoc]
      have hrm : (r : ℤ) + 1 = (m : ℤ) := by omega
      rw [hrm, Int.mul_add_ediv_left _ _ hm_pos.ne', Int.ediv_self hm_pos.ne']
    have hk1_mod : ((k + 1) % (m : ℤ)).toNat = 0 := by
      conv_lhs => rw [hk_eq, add_assoc]
      have hrm : (r : ℤ) + 1 = (m : ℤ) := by omega
      rw [hrm, Int.mul_add_emod_self_left, Int.emod_self]; rfl
    have hcyc1 : cyclicFin hm (k + 1) = ⟨0, by omega⟩ := by ext; exact hk1_mod
    have hcycm : cyclicFin hm k = ⟨m - 1, by omega⟩ := by ext; exact hr_eq
    have hdiff : unwrapAngle hm φ (k + 1) - unwrapAngle hm φ k =
        (φ ⟨0, by omega⟩ + 2 * Real.pi) - φ ⟨m - 1, by omega⟩ := by
      simp only [unwrapAngle, hcycm, hcyc1, hk1_div, Int.cast_add, Int.cast_one]; ring
    rw [hdiff]
    exact ⟨by linarith, by linarith⟩

private lemma unwrapAngle_strictMono {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩) :
    StrictMono (unwrapAngle hm φ) :=
  strictMono_int_of_lt_succ fun k ↦
    sub_pos.mp (unwrapAngle_succ_gap hm hmono h0 h2pi hgap hwrap k).1

private lemma cos_sin_triple_zero (α β γ : ℝ) :
    -Real.sin (γ - β) * Real.cos α + Real.sin (γ - α) * Real.cos β -
        Real.sin (β - α) * Real.cos γ = 0 ∧
      -Real.sin (γ - β) * Real.sin α + Real.sin (γ - α) * Real.sin β -
        Real.sin (β - α) * Real.sin γ = 0 := by
  constructor <;> · simp only [Real.sin_sub]; ring

private lemma planar_pair_solve_zero {α β : ℝ} (hsin : Real.sin (β - α) ≠ 0) {v : Fin 2 → ℝ}
    (ha : Real.cos α * v 0 + Real.sin α * v 1 = 0)
    (hb : Real.cos β * v 0 + Real.sin β * v 1 = 0) : v = 0 := by
  have h0 : Real.sin (β - α) * v 0 = 0 := by
    have : Real.sin (β - α) * v 0 =
        Real.sin β * (Real.cos α * v 0 + Real.sin α * v 1) -
          Real.sin α * (Real.cos β * v 0 + Real.sin β * v 1) := by simp only [Real.sin_sub]; ring
    rw [this, ha, hb]; ring
  have h1 : Real.sin (β - α) * v 1 = 0 := by
    have : Real.sin (β - α) * v 1 =
        -Real.cos β * (Real.cos α * v 0 + Real.sin α * v 1) +
          Real.cos α * (Real.cos β * v 0 + Real.sin β * v 1) := by simp only [Real.sin_sub]; ring
    rw [this, ha, hb]; ring
  ext j; fin_cases j
  · exact (mul_eq_zero.mp h0).resolve_left hsin
  · exact (mul_eq_zero.mp h1).resolve_left hsin

private lemma planar_pair_rank_two {m : ℕ} {φ : Fin m → ℝ} {i j : Fin m}
    (hsin : Real.sin (φ j - φ i) ≠ 0) :
    (submatrixRows (planarTemplate φ) {i, j}).rank = 2 := by
  have hker : LinearMap.ker (submatrixRows (planarTemplate φ) {i, j}).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hwi := congrFun hw ⟨i, Finset.mem_insert_self i {j}⟩
    have hwj := congrFun hw ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    simp only [submatrixRows_mulVec_apply, planarTemplate_mulVec_apply, Pi.zero_apply] at hwi hwj
    exact planar_pair_solve_zero hsin hwi hwj
  have hrk := (submatrixRows (planarTemplate φ) {i, j}).mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
  simpa [Matrix.rank] using hrk

private lemma planar_pair_eval_identity (α β γ yα yβ yγ : ℝ) {x : Fin 2 → ℝ}
    (hxα : Real.cos α * x 0 + Real.sin α * x 1 = yα)
    (hxβ : Real.cos β * x 0 + Real.sin β * x 1 = yβ) :
    Real.sin (β - α) * ((Real.cos γ * x 0 + Real.sin γ * x 1) - yγ) =
      -Real.sin (γ - β) * yα + Real.sin (γ - α) * yβ - Real.sin (β - α) * yγ := by
  rw [← hxα, ← hxβ]; simp only [Real.sin_sub]; ring

private lemma planar_pair_eval_one_factor (α β γ : ℝ) {x : Fin 2 → ℝ}
    (hxα : Real.cos α * x 0 + Real.sin α * x 1 = 1)
    (hxβ : Real.cos β * x 0 + Real.sin β * x 1 = 1) :
    Real.sin (β - α) * ((Real.cos γ * x 0 + Real.sin γ * x 1) - 1) =
      2 * Real.sin ((β - α) / 2) *
        (Real.cos (γ - (α + β) / 2) - Real.cos ((β - α) / 2)) := by
  rw [planar_pair_eval_identity α β γ 1 1 1 hxα hxβ]
  set δ : ℝ := (β - α) / 2
  set θ : ℝ := γ - (α + β) / 2
  have hgb : γ - β = θ - δ := by simp only [δ, θ]; ring
  have hga : γ - α = θ + δ := by simp only [δ, θ]; ring
  have hba : β - α = 2 * δ := by simp only [δ]; ring
  rw [hgb, hga, hba, Real.sin_sub, Real.sin_add, Real.sin_two_mul]
  ring

private lemma planar_cos_lt_cos_of_Ioo {δ θ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (h1 : δ < θ) (h2 : θ < 2 * Real.pi - δ) : Real.cos θ < Real.cos δ := by
  by_cases hpi : θ ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨hδ0.le, by linarith⟩ ⟨by linarith, hpi⟩ h1
  · push Not at hpi
    rw [← Real.cos_two_pi_sub]
    exact Real.strictAntiOn_cos ⟨hδ0.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma planar_cos_gt_cos_of_between {α β γ : ℝ} (hαβpi : β - α < 2 * Real.pi)
    (hαγ : α < γ) (hγβ : γ < β) :
    Real.cos ((β - α) / 2) < Real.cos (γ - (α + β) / 2) := by
  rw [← Real.cos_abs (γ - (α + β) / 2)]
  have habs : |γ - (α + β) / 2| < (β - α) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ habs

/-- For a 2D template with $m \ge 3$ strictly increasing angles in $[0, 2\pi)$ whose consecutive
and wrap-around angular gaps are strictly less than $\pi$, the recession cone is `{0}` and
$P(Y, y)$ is bounded for every $y \in \mathbb{R}^m$. -/
theorem planarTemplate_polyhedron_isBounded {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩) (y : Fin m → ℝ) :
    Bornology.IsBounded ((planarTemplate φ).halfspacePolyhedron y) := by
  refine isBounded_of_trivial_recession (fun v hv ↦ ?_) y
  have hle : ∀ i : Fin m, (planarTemplate φ *ᵥ v) i ≤ 0 := hv
  let i0 : Fin m := ⟨0, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ φ i - φ i0 < Real.pi
  have hs0 : i0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Real.pi_pos]⟩
  let k : Fin m := s.max' ⟨i0, hs0⟩
  have hk_mem : k ∈ s := Finset.max'_mem s ⟨i0, hs0⟩
  have hk_lt_m : k.1 < m - 1 := by
    by_contra hge
    have hk_eq : k = im := Fin.ext (by change k.1 = m - 1; omega)
    have hk_gap := (Finset.mem_filter.mp hk_mem).2
    rw [hk_eq] at hk_gap
    linarith
  let k1 : Fin m := ⟨k.1 + 1, by omega⟩
  have hk1_nmem : k1 ∉ s := fun hmem ↦ by
    have hle_max : k1.1 ≤ k.1 := Finset.le_max' s k1 hmem
    change k.1 + 1 ≤ k.1 at hle_max
    omega
  have hk1_ge : Real.pi ≤ φ k1 - φ i0 := by simpa [s, k1] using hk1_nmem
  have hk_pos : 0 < k.1 := by
    by_contra h0k
    have hk1_eq : k1 = ⟨1, by omega⟩ := Fin.ext (by change k.1 + 1 = 1; omega)
    rw [hk1_eq] at hk1_ge
    linarith [hgap ⟨0, by omega⟩]
  have hk_gap : φ k - φ i0 < Real.pi := (Finset.mem_filter.mp hk_mem).2
  have hk_gt : φ i0 < φ k := hmono (Fin.mk_lt_mk.mpr hk_pos)
  rcases hk1_ge.eq_or_lt with hpi_eq | hpi_gt
  · have hcos_k1 : Real.cos (φ k1) = -Real.cos (φ i0) := by
      rw [show φ k1 = φ i0 + Real.pi by linarith, Real.cos_add_pi]
    have hsin_k1 : Real.sin (φ k1) = -Real.sin (φ i0) := by
      rw [show φ k1 = φ i0 + Real.pi by linarith, Real.sin_add_pi]
    have hv0_le := hle i0; have hvk1_le := hle k1
    rw [planarTemplate_mulVec_apply] at hv0_le hvk1_le
    rw [hcos_k1, hsin_k1] at hvk1_le
    have hv0_eq : Real.cos (φ i0) * v 0 + Real.sin (φ i0) * v 1 = 0 := by linarith
    let i1 : Fin m := ⟨1, by omega⟩
    have h1_pos : 0 < φ i1 - φ i0 := sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have hsin1 : 0 < Real.sin (φ i1 - φ i0) :=
      Real.sin_pos_of_pos_of_lt_pi h1_pos (hgap ⟨0, by omega⟩)
    have hsinm : Real.sin (φ im - φ i0) < 0 := by
      rw [show Real.sin (φ im - φ i0) = -Real.sin (2 * Real.pi - (φ im - φ i0)) by
        rw [Real.sin_two_pi_sub]; ring]
      exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hcomb := cos_sin_triple_zero (φ i0) (φ i1) (φ im)
    have hlin : -Real.sin (φ im - φ i1) * (planarTemplate φ *ᵥ v) i0 +
        Real.sin (φ im - φ i0) * (planarTemplate φ *ᵥ v) i1 -
        Real.sin (φ i1 - φ i0) * (planarTemplate φ *ᵥ v) im = 0 := by
      simp only [planarTemplate_mulVec_apply]
      linear_combination (v 0) * hcomb.1 + (v 1) * hcomb.2
    rw [planarTemplate_mulVec_apply, hv0_eq, mul_zero, zero_add] at hlin
    have ht1 : 0 ≤ Real.sin (φ im - φ i0) * (planarTemplate φ *ᵥ v) i1 :=
      mul_nonneg_of_nonpos_of_nonpos hsinm.le (hle i1)
    have ht2 : 0 ≤ -(Real.sin (φ i1 - φ i0) * (planarTemplate φ *ᵥ v) im) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hsin1.le (hle im))
    have hv1_eq : (planarTemplate φ *ᵥ v) i1 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hsinm.ne
    rw [planarTemplate_mulVec_apply] at hv1_eq
    exact planar_pair_solve_zero hsin1.ne' hv0_eq hv1_eq
  · have hc3 : 0 < Real.sin (φ k - φ i0) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hk_gt) hk_gap
    have hc1 : 0 < Real.sin (φ k1 - φ k) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hmono (Fin.lt_def.mpr (Nat.lt_succ_self k.1))))
        (hgap ⟨k.1, hk_lt_m⟩)
    have hk1_lt : φ k1 < 2 * Real.pi :=
      (hmono.monotone (Nat.le_sub_one_of_lt k1.2)).trans_lt h2pi
    have hc2 : 0 < -Real.sin (φ k1 - φ i0) := by
      rw [← Real.sin_two_pi_sub]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcomb := cos_sin_triple_zero (φ i0) (φ k) (φ k1)
    have hlin : Real.sin (φ k1 - φ k) * (planarTemplate φ *ᵥ v) i0 +
        (-Real.sin (φ k1 - φ i0)) * (planarTemplate φ *ᵥ v) k +
        Real.sin (φ k - φ i0) * (planarTemplate φ *ᵥ v) k1 = 0 := by
      simp only [planarTemplate_mulVec_apply]
      linear_combination -(v 0) * hcomb.1 - (v 1) * hcomb.2
    have ht1 := mul_nonpos_of_nonneg_of_nonpos hc1.le (hle i0)
    have ht2 := mul_nonpos_of_nonneg_of_nonpos hc2.le (hle k)
    have ht3 := mul_nonpos_of_nonneg_of_nonpos hc3.le (hle k1)
    have hv0_eq : (planarTemplate φ *ᵥ v) i0 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hc1.ne'
    have hvk_eq : (planarTemplate φ *ᵥ v) k = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hc2.ne'
    rw [planarTemplate_mulVec_apply] at hv0_eq hvk_eq
    exact planar_pair_solve_zero hc3.ne' hv0_eq hvk_eq

theorem planarTemplate_polyhedron_isCompact {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩) (y : Fin m → ℝ) :
    IsCompact ((planarTemplate φ).halfspacePolyhedron y) :=
  Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_halfspacePolyhedron _ _)
    (planarTemplate_polyhedron_isBounded hm hmono h0 h2pi hgap hwrap y)

private lemma planar_sin_ne_zero_of_face {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi) {x : Fin 2 → ℝ} {i j : Fin m}
    (hij : i ≠ j)
    (hxi : Real.cos (φ i) * x 0 + Real.sin (φ i) * x 1 = 1)
    (hxj : Real.cos (φ j) * x 0 + Real.sin (φ j) * x 1 = 1) :
    Real.sin (φ j - φ i) ≠ 0 := by
  intro hsin0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hi0 : 0 ≤ φ i := h0.trans (hmono.monotone (Nat.zero_le i.1))
  have him : φ i < 2 * Real.pi :=
    (hmono.monotone (Nat.le_sub_one_of_lt i.2)).trans_lt h2pi
  have hj0 : 0 ≤ φ j := h0.trans (hmono.monotone (Nat.zero_le j.1))
  have hjm : φ j < 2 * Real.pi :=
    (hmono.monotone (Nat.le_sub_one_of_lt j.2)).trans_lt h2pi
  have hk_bnd : (-2 : ℤ) < k ∧ k < 2 := by
    exact_mod_cast (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
      (-2 : ℝ) < k ∧ (k : ℝ) < 2)
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hpi : φ j = φ i - Real.pi := by push_cast at hk; linarith
    rw [hpi, Real.cos_sub_pi, Real.sin_sub_pi] at hxj; linarith
  · rw [Int.cast_zero, zero_mul] at hk
    exact hij (hmono.injective (sub_eq_zero.mp hk.symm)).symm
  · have hpi : φ j = φ i + Real.pi := by push_cast at hk; linarith
    rw [hpi, Real.cos_add_pi, Real.sin_add_pi] at hxj; linarith

/-- For $\sigma = \mathbf{1} \in \mathbb{R}^m$, the 2D polygon $P(Y, \mathbf{1})$ is entirely
simple. -/
theorem planarTemplate_ones_isEntirelySimple {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi) :
    IsEntirelySimple (planarTemplate φ) (fun _ ↦ (1 : ℝ)) := by
  rw [isEntirelySimple_iff]
  intro I ⟨x, hx⟩
  rw [mem_face_iff_eq] at hx
  have hle_two : I.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    let e := I.orderIsoOfFin rfl
    let a := (e ⟨0, by omega⟩).1
    let b := (e ⟨1, by omega⟩).1
    let c := (e ⟨2, by omega⟩).1
    have hab : a < b := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hbc : b < c := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hxa := hx.2 a (e ⟨0, by omega⟩).2
    have hxb := hx.2 b (e ⟨1, by omega⟩).2
    have hxc := hx.2 c (e ⟨2, by omega⟩).2
    rw [planarTemplate_mulVec_apply] at hxa hxb hxc
    have ha0 : 0 ≤ φ a := h0.trans (hmono.monotone (Nat.zero_le a.1))
    have hc2 : φ c < 2 * Real.pi :=
      (hmono.monotone (Nat.le_sub_one_of_lt c.2)).trans_lt h2pi
    have h2sin : 0 < 2 * Real.sin ((φ c - φ a) / 2) :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono (hab.trans hbc)])
        (by linarith))
    have hcos_gt := planar_cos_gt_cos_of_between (by linarith) (hmono hab) (hmono hbc)
    have hid := planar_pair_eval_one_factor (φ a) (φ c) (φ b) hxa hxc
    rw [hxb, sub_self, mul_zero] at hid
    nlinarith
  have hcard_cases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
  rcases hcard_cases with h0c | h1c | h2c
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp h0c
    rw [h0c, hI_empty]
    have hbot : LinearMap.range (submatrixRows (planarTemplate φ) ∅).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro y ⟨_, rfl⟩; ext ⟨i, hi⟩
      exact (Finset.notMem_empty i hi).elim
    simp [Matrix.rank, hbot]
  · rw [h1c]
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1c
    refine le_antisymm (by
        simpa using Matrix.rank_le_card_height (submatrixRows (planarTemplate φ) {i}))
      (Nat.pos_of_ne_zero fun hzero ↦ ?_)
    have hbot := Submodule.finrank_eq_zero.mp hzero
    have hmem : submatrixRows (planarTemplate φ) {i} *ᵥ x ∈
        LinearMap.range (submatrixRows (planarTemplate φ) {i}).mulVecLin := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0i := congrFun hmem ⟨i, Finset.mem_singleton_self i⟩
    have hxi := hx.2 i (Finset.mem_singleton_self i)
    simp only [submatrixRows_mulVec_apply, Pi.zero_apply] at h0i
    linarith
  · rw [h2c]
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2c
    have hxi := hx.2 i (Finset.mem_insert_self i {j})
    have hxj := hx.2 j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    rw [planarTemplate_mulVec_apply] at hxi hxj
    exact planar_pair_rank_two (planar_sin_ne_zero_of_face hm hmono h0 h2pi hij hxi hxj)

/-- Exact description of the vertex index set of the 2D polygon $P(Y, \mathbf{1})$:
$\mathcal{V} = \{ \{i, i + 1\} \mid i \in \mathrm{Fin}\ m \}$. -/
theorem vertexIndexSet_planarTemplate_ones {m : ℕ} [NeZero m] (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩) :
    vertexIndexSet (planarTemplate φ) (fun _ ↦ (1 : ℝ)) =
      Set.range (fun i : Fin m ↦ ({i, i + 1} : Finset (Fin m))) := by
  have hu_strict := unwrapAngle_strictMono hm hmono h0 h2pi hgap hwrap
  ext I
  rw [mem_vertexIndexSet_iff, Set.mem_range]
  constructor
  · rintro ⟨hcard, ⟨x, hx⟩⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    wlog hab_lt : a < b generalizing a b
    · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab_lt) hab.symm
      rw [Finset.pair_comm a b]
      exact this b a hab.symm (Finset.pair_comm a b ▸ hcard) (Finset.pair_comm a b ▸ hx) hba
    rw [mem_face_iff_eq] at hx
    have hxa := hx.2 a (Finset.mem_insert_self a {b})
    have hxb := hx.2 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [planarTemplate_mulVec_apply] at hxa hxb
    have hsin_ne := planar_sin_ne_zero_of_face hm hmono h0 h2pi hab hxa hxb
    have hpi_ne : φ b - φ a ≠ Real.pi := fun hpi ↦ hsin_ne (by rw [hpi, Real.sin_pi])
    rcases lt_or_gt_of_ne hpi_ne with hlt_pi | hgt_pi
    · by_cases hb1 : b.1 = a.1 + 1
      · refine ⟨a, ?_⟩
        rw [show a + 1 = b from Fin.ext (by
          rw [Fin.val_add, fin_val_one hm, Nat.mod_eq_of_lt (by omega : a.1 + 1 < m), hb1])]
      · have hj_lt : a.1 + 1 < b.1 := by have : a.1 < b.1 := hab_lt; omega
        let j : Fin m := ⟨a.1 + 1, by omega⟩
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hmono hab_lt)) hlt_pi
        have hcos_gt := planar_cos_gt_cos_of_between (α := φ a) (β := φ b) (γ := φ j)
          (by linarith) (hmono (Fin.mk_lt_mk.mpr (by omega)))
          (hmono (Fin.mk_lt_mk.mpr (by omega)))
        have h2sin : 0 < 2 * Real.sin ((φ b - φ a) / 2) :=
          mul_pos two_pos
            (Real.sin_pos_of_pos_of_lt_pi (by linarith [hmono hab_lt]) (by linarith))
        have hprod_pos : 0 < Real.sin (φ b - φ a) * ((planarTemplate φ *ᵥ x) j - 1) := by
          rw [planarTemplate_mulVec_apply, planar_pair_eval_one_factor (φ a) (φ b) (φ j) hxa hxb]
          exact mul_pos h2sin (sub_pos.mpr hcos_gt)
        have hxj_le := hx.1 j
        nlinarith
    · by_cases ham : a.1 = 0 ∧ b.1 = m - 1
      · refine ⟨b, ?_⟩
        have hb1 : b + 1 = a := Fin.ext (by
          rw [Fin.val_add, fin_val_one hm, ham.1, ham.2, show m - 1 + 1 = m by omega,
            Nat.mod_self])
        rw [hb1, Finset.pair_comm]
      · have ha0 : 0 ≤ φ a := h0.trans (hmono.monotone (Nat.zero_le a.1))
        have hb_lt : φ b < 2 * Real.pi :=
          (hmono.monotone (Nat.le_sub_one_of_lt b.2)).trans_lt h2pi
        have hcomp_pi : (φ a + 2 * Real.pi) - φ b < Real.pi := by linarith
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith) hcomp_pi
        have h2sin : 0 < 2 * Real.sin (((φ a + 2 * Real.pi) - φ b) / 2) :=
          mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        have hxa' : Real.cos (φ a + 2 * Real.pi) * x 0 +
            Real.sin (φ a + 2 * Real.pi) * x 1 = 1 := by
          simpa [Real.cos_add_two_pi, Real.sin_add_two_pi] using hxa
        by_cases ha0_eq : a.1 = 0
        · let j : Fin m := ⟨m - 1, by omega⟩
          have hcos_gt := planar_cos_gt_cos_of_between (α := φ b) (β := φ a + 2 * Real.pi)
            (γ := φ j) (by linarith) (hmono (Fin.mk_lt_mk.mpr (by omega)))
            (by linarith [h2pi])
          have hprod_pos : 0 < Real.sin ((φ a + 2 * Real.pi) - φ b) *
              ((planarTemplate φ *ᵥ x) j - 1) := by
            rw [planarTemplate_mulVec_apply,
              planar_pair_eval_one_factor (φ b) (φ a + 2 * Real.pi) (φ j) hxb hxa']
            exact mul_pos h2sin (sub_pos.mpr hcos_gt)
          have hxj_le := hx.1 j
          nlinarith
        · let j : Fin m := ⟨0, by omega⟩
          have hja : φ j < φ a := hmono (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero ha0_eq))
          have hcos_gt := planar_cos_gt_cos_of_between (α := φ b) (β := φ a + 2 * Real.pi)
            (γ := φ j + 2 * Real.pi) (by linarith) (by linarith [h0]) (by linarith)
          have hprod_pos : 0 < Real.sin ((φ a + 2 * Real.pi) - φ b) *
              ((planarTemplate φ *ᵥ x) j - 1) := by
            rw [planarTemplate_mulVec_apply, ← Real.cos_add_two_pi (φ j),
              ← Real.sin_add_two_pi (φ j),
              planar_pair_eval_one_factor (φ b) (φ a + 2 * Real.pi) (φ j + 2 * Real.pi) hxb hxa']
            exact mul_pos h2sin (sub_pos.mpr hcos_gt)
          have hxj_le := hx.1 j
          nlinarith
  · rintro ⟨i, rfl⟩
    have hi_ne : i ≠ i + 1 := (fin_add_one_ne_self hm i).symm
    have hcard : ({i, i + 1} : Finset (Fin m)).card = 2 := Finset.card_pair hi_ne
    refine ⟨hcard, ?_⟩
    let α := unwrapAngle hm φ (i.1 : ℤ)
    let β := unwrapAngle hm φ ((i.1 : ℤ) + 1)
    have hgap_ab := unwrapAngle_succ_gap hm hmono h0 h2pi hgap hwrap (i.1 : ℤ)
    have hsin_ab : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi hgap_ab.1 hgap_ab.2
    have hc1 : cyclicFin hm ((i.1 : ℤ) + 1) = i + 1 := by
      rw [cyclicFin_add_one, cyclicFin_coe_nat]
    have hsin_fin : Real.sin (φ (i + 1) - φ i) ≠ 0 := by
      have := sin_unwrapAngle_sub hm φ ((i.1 : ℤ) + 1) (i.1 : ℤ)
      rw [hc1, cyclicFin_coe_nat] at this
      exact this ▸ hsin_ab.ne'
    have hrank := planar_pair_rank_two hsin_fin
    let x : Fin 2 → ℝ := vertexMatrix (planarTemplate φ) {i, i + 1} *ᵥ (fun _ ↦ 1)
    refine ⟨x, ?_⟩
    rw [mem_face_iff_eq]
    have hact : ∀ r ∈ ({i, i + 1} : Finset (Fin m)), ((planarTemplate φ) *ᵥ x) r = 1 :=
      fun r hr ↦ mulVec_vertexMatrix_apply_of_mem hcard hrank (fun _ ↦ 1) hr
    refine ⟨fun j ↦ ?_, hact⟩
    have hxi : Real.cos α * x 0 + Real.sin α * x 1 = 1 := by
      have := hact i (Finset.mem_insert_self i {i + 1})
      rwa [planarTemplate_mulVec_apply, ← cyclicFin_coe_nat hm i, ← cos_unwrapAngle,
        ← sin_unwrapAngle] at this
    have hxi1 : Real.cos β * x 0 + Real.sin β * x 1 = 1 := by
      have := hact (i + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self (i + 1)))
      rwa [planarTemplate_mulVec_apply, ← hc1, ← cos_unwrapAngle, ← sin_unwrapAngle] at this
    by_cases hj_i : j = i
    · rw [hj_i]; exact (hact i (Finset.mem_insert_self _ _)).le
    by_cases hj_i1 : j = i + 1
    · rw [hj_i1]; exact (hact (i + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).le
    let k : ℤ := if i.1 < j.1 then (j.1 : ℤ) else (j.1 : ℤ) + (m : ℤ)
    have hk_cyc : cyclicFin hm k = j := by
      dsimp only [k]; split_ifs
      · exact cyclicFin_coe_nat hm j
      · rw [cyclicFin_add_m, cyclicFin_coe_nat]
    have hji_val : j.1 ≠ i.1 := fun h ↦ hj_i (Fin.ext h)
    have hji1_val : j.1 ≠ (i.1 + 1) % m := fun h ↦
      hj_i1 (Fin.ext (by rw [Fin.val_add, fin_val_one hm]; exact h))
    have hk_gt : (i.1 : ℤ) + 1 < k := by
      dsimp only [k]; split_ifs with hij
      · have him : i.1 + 1 < m := by omega
        rw [Nat.mod_eq_of_lt him] at hji1_val; omega
      · by_cases him : i.1 + 1 < m
        · omega
        · have hi_eq : i.1 = m - 1 := by omega
          rw [hi_eq, show m - 1 + 1 = m by omega, Nat.mod_self] at hji1_val; omega
    have hk_lt : k < (i.1 : ℤ) + (m : ℤ) := by dsimp only [k]; split_ifs <;> omega
    let γ := unwrapAngle hm φ k
    have hγ_lo : β < γ := hu_strict hk_gt
    have hγ_hi : γ < α + 2 * Real.pi := by
      rw [← unwrapAngle_add_m hm φ (i.1 : ℤ)]; exact hu_strict hk_lt
    have hcos_lt := planar_cos_lt_cos_of_Ioo (δ := (β - α) / 2) (θ := γ - (α + β) / 2)
      (by linarith [hgap_ab.1]) (by linarith [hgap_ab.2]) (by linarith) (by linarith)
    have h2sin : 0 < 2 * Real.sin ((β - α) / 2) :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hgap_ab.1])
        (by linarith [hgap_ab.2]))
    have hprod_lt : Real.sin (β - α) * ((planarTemplate φ *ᵥ x) j - 1) < 0 := by
      rw [planarTemplate_mulVec_apply, ← hk_cyc, ← cos_unwrapAngle, ← sin_unwrapAngle,
        planar_pair_eval_one_factor α β γ hxi hxi1]
      exact mul_neg_of_pos_of_neg h2sin (sub_neg.mpr hcos_lt)
    nlinarith

/-- The sparse cyclic tridiagonal conic constraint matrix $E \in \mathbb{R}^{m \times m}$ for
2D template polygons. -/
noncomputable def planarVertexConfigMatrix {m : ℕ} [NeZero m] (φ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if j = i then -Real.sin (φ (i + 2) - φ (i + 1))
    else if j = i + 1 then Real.sin (φ (i + 2) - φ i)
    else if j = i + 2 then -Real.sin (φ (i + 1) - φ i)
    else 0

theorem planarVertexConfigMatrix_def {m : ℕ} [NeZero m] (φ : Fin m → ℝ) :
    planarVertexConfigMatrix φ = Matrix.of fun i j ↦
      if j = i then -Real.sin (φ (i + 2) - φ (i + 1))
      else if j = i + 1 then Real.sin (φ (i + 2) - φ i)
      else if j = i + 2 then -Real.sin (φ (i + 1) - φ i)
      else 0 := by rfl

theorem planarVertexConfigMatrix_mulVec_apply {m : ℕ} [NeZero m] (hm : 3 ≤ m) (φ : Fin m → ℝ)
    (y : Fin m → ℝ) (i : Fin m) :
    (planarVertexConfigMatrix φ *ᵥ y) i =
      -Real.sin (φ (i + 2) - φ (i + 1)) * y i +
        Real.sin (φ (i + 2) - φ i) * y (i + 1) -
        Real.sin (φ (i + 1) - φ i) * y (i + 2) := by
  have h10 := fin_add_one_ne_self hm i
  have h20 := fin_add_two_ne_self hm i
  have h21 := fin_add_two_ne_add_one hm i
  simp only [Matrix.mulVec, dotProduct, planarVertexConfigMatrix, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩)]
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩⟩)]
  have hrest : ∑ j ∈ ((Finset.univ.erase i).erase (i + 1)).erase (i + 2),
      (if j = i then -Real.sin (φ (i + 2) - φ (i + 1))
        else if j = i + 1 then Real.sin (φ (i + 2) - φ i)
        else if j = i + 2 then -Real.sin (φ (i + 1) - φ i) else 0) * y j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : j ≠ i + 2 := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ i + 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj0 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
    simp [hj0, hj1, hj2]
  rw [hrest, add_zero]
  simp only [↓reduceIte, h10, h20, h21]
  ring

private lemma cyclic_vertex_step_eq {m : ℕ} [NeZero m] (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩) (y : Fin m → ℝ) (k : ℤ) :
    let v := vertexMatrix (planarTemplate φ) {cyclicFin hm k, cyclicFin hm (k + 1)} *ᵥ y
    Real.cos (unwrapAngle hm φ k) * v 0 + Real.sin (unwrapAngle hm φ k) * v 1 =
        y (cyclicFin hm k) ∧
      Real.cos (unwrapAngle hm φ (k + 1)) * v 0 + Real.sin (unwrapAngle hm φ (k + 1)) * v 1 =
        y (cyclicFin hm (k + 1)) := by
  intro v
  set hi := cyclicFin hm k
  have hhi : hi ≠ hi + 1 := (fin_add_one_ne_self hm hi).symm
  have hcard : ({hi, hi + 1} : Finset (Fin m)).card = 2 := Finset.card_pair hhi
  have hrank : (submatrixRows (planarTemplate φ) {hi, hi + 1}).rank = 2 := by
    have hmem : ({hi, hi + 1} : Finset (Fin m)) ∈
        vertexIndexSet (planarTemplate φ) (fun _ ↦ 1) := by
      rw [vertexIndexSet_planarTemplate_ones hm hmono h0 h2pi hgap hwrap]; exact ⟨hi, rfl⟩
    rw [isEntirelySimple_iff.mp (planarTemplate_ones_isEntirelySimple hm hmono h0 h2pi) _
        (mem_vertexIndexSet_iff.mp hmem).2,
      hcard]
  have hce : ({cyclicFin hm k, cyclicFin hm (k + 1)} : Finset (Fin m)) = {hi, hi + 1} := by
    rw [cyclicFin_add_one]
  have h1 := mulVec_vertexMatrix_apply_of_mem hcard hrank y (Finset.mem_insert_self hi {hi + 1})
  have h2 := mulVec_vertexMatrix_apply_of_mem hcard hrank y
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self (hi + 1)))
  rw [← hce, planarTemplate_mulVec_apply] at h1 h2
  have hc1 : hi + 1 = cyclicFin hm (k + 1) := (cyclicFin_add_one hm k).symm
  rw [hc1] at h2
  rw [cos_unwrapAngle, sin_unwrapAngle, cos_unwrapAngle, sin_unwrapAngle]
  exact ⟨h1, h2⟩

/-- Explicit cyclic tridiagonal linear inequality characterization of the 2D vertex configuration
domain: $y \in \mathbb{Y}_{\mathcal{V}}$ if and only if $E y \le 0$. -/
theorem planarVertexConfigDomain_eq_matrix_le {m : ℕ} [NeZero m] (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩) (y : Fin m → ℝ) :
    y ∈ configDomain (planarTemplate φ) (vertexIndexSet (planarTemplate φ) (fun _ ↦ (1 : ℝ))) ↔
      planarVertexConfigMatrix φ *ᵥ y ≤ 0 := by
  have hsimple := planarTemplate_ones_isEntirelySimple hm hmono h0 h2pi
  have hV_eq := vertexIndexSet_planarTemplate_ones hm hmono h0 h2pi hgap hwrap
  have hu_strict := unwrapAngle_strictMono hm hmono h0 h2pi hgap hwrap
  let v : ℤ → Fin 2 → ℝ := fun r ↦
    vertexMatrix (planarTemplate φ) {cyclicFin hm r, cyclicFin hm (r + 1)} *ᵥ y
  have hv_per : ∀ r : ℤ, v (r + (m : ℤ)) = v r := fun r ↦ by
    simp only [v, cyclicFin_add_m, show r + (m : ℤ) + 1 = r + 1 + (m : ℤ) by ring]
  have hrow_eq : ∀ k : ℤ,
      Real.sin (unwrapAngle hm φ (k + 1) - unwrapAngle hm φ k) *
          ((planarTemplate φ *ᵥ v k) (cyclicFin hm (k + 2)) - y (cyclicFin hm (k + 2))) =
        (planarVertexConfigMatrix φ *ᵥ y) (cyclicFin hm k) := by
    intro k
    have hstep := cyclic_vertex_step_eq hm hmono h0 h2pi hgap hwrap y k
    have hid := planar_pair_eval_identity (unwrapAngle hm φ k) (unwrapAngle hm φ (k + 1))
      (unwrapAngle hm φ (k + 2)) (y (cyclicFin hm k)) (y (cyclicFin hm (k + 1)))
      (y (cyclicFin hm (k + 2))) hstep.1 hstep.2
    rw [planarTemplate_mulVec_apply, ← cos_unwrapAngle hm φ (k + 2),
      ← sin_unwrapAngle hm φ (k + 2), hid, planarVertexConfigMatrix_mulVec_apply hm]
    rw [sin_unwrapAngle_sub, sin_unwrapAngle_sub, sin_unwrapAngle_sub,
      cyclicFin_add_one, cyclicFin_add_two]
  constructor
  · intro hy i
    have hmem := (mem_vertexConfigDomain_iff hsimple).mp hy {i, i + 1}
      (by rw [hV_eq]; exact ⟨i, rfl⟩)
    rw [Matrix.mem_halfspacePolyhedron_iff] at hmem
    have hgap_i := unwrapAngle_succ_gap hm hmono h0 h2pi hgap hwrap (i.1 : ℤ)
    have hsin_i := Real.sin_pos_of_pos_of_lt_pi hgap_i.1 hgap_i.2
    have hce : ({cyclicFin hm (i.1 : ℤ), cyclicFin hm ((i.1 : ℤ) + 1)} : Finset (Fin m)) =
        {i, i + 1} := by rw [cyclicFin_add_one, cyclicFin_coe_nat]
    have hc2 : cyclicFin hm ((i.1 : ℤ) + 2) = i + 2 := by
      rw [cyclicFin_add_two, cyclicFin_coe_nat]
    have hrow := hrow_eq (i.1 : ℤ)
    rw [cyclicFin_coe_nat] at hrow
    rw [← hrow]
    change _ * ((planarTemplate φ *ᵥ v (i.1 : ℤ)) (cyclicFin hm ((i.1 : ℤ) + 2)) -
      y (cyclicFin hm ((i.1 : ℤ) + 2))) ≤ 0
    simp only [v]
    rw [hce, hc2]
    exact mul_nonpos_of_nonneg_of_nonpos hsin_i.le (sub_nonpos.mpr (hmem (i + 2)))
  · intro hEy
    rw [mem_vertexConfigDomain_iff hsimple]
    intro I hI; rw [hV_eq] at hI; rcases hI with ⟨i, rfl⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro j
    let k : ℤ := (i.1 : ℤ)
    have hce : ({cyclicFin hm k, cyclicFin hm (k + 1)} : Finset (Fin m)) = {i, i + 1} := by
      rw [cyclicFin_add_one, cyclicFin_coe_nat]
    have hstep_nonneg : ∀ r : ℤ,
        let θ := unwrapAngle hm φ (r + 1)
        let lam := -Real.sin θ * (v (r + 1) 0 - v r 0) + Real.cos θ * (v (r + 1) 1 - v r 1)
        0 ≤ lam ∧ ∀ j0 : ℤ,
          Real.cos (unwrapAngle hm φ j0) * (v (r + 1) 0 - v r 0) +
            Real.sin (unwrapAngle hm φ j0) * (v (r + 1) 1 - v r 1) =
            lam * Real.sin (unwrapAngle hm φ j0 - θ) := by
      intro r θ lam
      have hr0 := cyclic_vertex_step_eq hm hmono h0 h2pi hgap hwrap y r
      have hr1 := cyclic_vertex_step_eq hm hmono h0 h2pi hgap hwrap y (r + 1)
      have hr_orth : Real.cos θ * (v (r + 1) 0 - v r 0) +
          Real.sin θ * (v (r + 1) 1 - v r 1) = 0 := by linarith [hr0.2, hr1.1]
      have hw0 : v (r + 1) 0 - v r 0 = lam * (-Real.sin θ) := by
        calc
          v (r + 1) 0 - v r 0 = (v (r + 1) 0 - v r 0) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = lam * (-Real.sin θ) := by linear_combination Real.cos θ * hr_orth
      have hw1 : v (r + 1) 1 - v r 1 = lam * Real.cos θ := by
        calc
          v (r + 1) 1 - v r 1 = (v (r + 1) 1 - v r 1) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = lam * Real.cos θ := by linear_combination Real.sin θ * hr_orth
      have hdot_any : ∀ j0 : ℤ,
          Real.cos (unwrapAngle hm φ j0) * (v (r + 1) 0 - v r 0) +
            Real.sin (unwrapAngle hm φ j0) * (v (r + 1) 1 - v r 1) =
            lam * Real.sin (unwrapAngle hm φ j0 - θ) := fun j0 ↦ by
        rw [hw0, hw1, Real.sin_sub]; ring
      refine ⟨?_, hdot_any⟩
      have hgap_r := unwrapAngle_succ_gap hm hmono h0 h2pi hgap hwrap r
      have hsin_r := Real.sin_pos_of_pos_of_lt_pi hgap_r.1 hgap_r.2
      have hgap_r1 := unwrapAngle_succ_gap hm hmono h0 h2pi hgap hwrap (r + 1)
      have hsin_r1 : 0 < Real.sin (unwrapAngle hm φ (r + 2) - θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by simpa [θ, add_assoc] using hgap_r1.1)
          (by simpa [θ, add_assoc] using hgap_r1.2)
      have hrow_r := hrow_eq r
      have hEy_r := hEy (cyclicFin hm r)
      simp only [Pi.zero_apply] at hEy_r
      have hle_diff : (planarTemplate φ *ᵥ v r) (cyclicFin hm (r + 2)) -
          y (cyclicFin hm (r + 2)) ≤ 0 := by
        by_contra hgt; push Not at hgt
        linarith [mul_pos hsin_r hgt]
      rw [planarTemplate_mulVec_apply, ← cos_unwrapAngle hm φ (r + 2),
        ← sin_unwrapAngle hm φ (r + 2)] at hle_diff
      have hge_diff : 0 ≤ lam * Real.sin (unwrapAngle hm φ (r + 2) - θ) := by
        rw [← hdot_any (r + 2)]
        have h1 : Real.cos (unwrapAngle hm φ (r + 2)) * v (r + 1) 0 +
            Real.sin (unwrapAngle hm φ (r + 2)) * v (r + 1) 1 = y (cyclicFin hm (r + 2)) := by
          simpa [v, add_assoc] using hr1.2
        linarith
      by_contra hlam; push Not at hlam
      linarith [mul_neg_of_neg_of_pos hlam hsin_r1]
    let jZ : ℤ := if i.1 ≤ j.1 then (j.1 : ℤ) else (j.1 : ℤ) + (m : ℤ)
    have hjZ_cyc : cyclicFin hm jZ = j := by
      dsimp only [jZ]; split_ifs
      · exact cyclicFin_coe_nat hm j
      · rw [cyclicFin_add_m, cyclicFin_coe_nat]
    have hk_le_jZ : k ≤ jZ := by dsimp only [k, jZ]; split_ifs <;> omega
    have hjZ_lt_km : jZ < k + (m : ℤ) := by dsimp only [k, jZ]; split_ifs <;> omega
    have hj_step := cyclic_vertex_step_eq hm hmono h0 h2pi hgap hwrap y jZ
    have hval_j : (planarTemplate φ *ᵥ v k) j - y j =
        Real.cos (unwrapAngle hm φ jZ) * (v k 0 - v jZ 0) +
          Real.sin (unwrapAngle hm φ jZ) * (v k 1 - v jZ 1) := by
      rw [planarTemplate_mulVec_apply, ← hjZ_cyc, ← cos_unwrapAngle, ← sin_unwrapAngle]
      linarith [hj_step.1]
    rw [show vertexMatrix (planarTemplate φ) {i, i + 1} *ᵥ y = v k by simp [v, hce]]
    suffices hle0 : (planarTemplate φ *ᵥ v k) j - y j ≤ 0 by linarith
    rw [hval_j]
    by_cases hpi : unwrapAngle hm φ jZ - unwrapAngle hm φ k ≤ Real.pi
    · have htel : ∀ d : ℕ, (k + (d : ℤ) ≤ jZ) →
          Real.cos (unwrapAngle hm φ jZ) * (v (k + (d : ℤ)) 0 - v k 0) +
            Real.sin (unwrapAngle hm φ jZ) * (v (k + (d : ℤ)) 1 - v k 1) ≥ 0 := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          have hstep := hstep_nonneg (k + (d : ℤ))
          have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi
            (sub_nonneg.mpr (hu_strict.monotone (by omega : k + (d : ℤ) + 1 ≤ jZ)))
            (by linarith [hu_strict (by omega : k < k + (d : ℤ) + 1)])
          have hinc : 0 ≤ Real.cos (unwrapAngle hm φ jZ) *
              (v (k + (d : ℤ) + 1) 0 - v (k + (d : ℤ)) 0) +
              Real.sin (unwrapAngle hm φ jZ) * (v (k + (d : ℤ) + 1) 1 - v (k + (d : ℤ)) 1) := by
            rw [hstep.2 jZ]; exact mul_nonneg hstep.1 hsin_nn
          rw [show (k + ((d + 1 : ℕ) : ℤ)) = k + (d : ℤ) + 1 by push_cast; ring]
          linarith [ih (by omega)]
      have hsum := htel (jZ - k).toNat (by omega)
      rw [show k + ((jZ - k).toNat : ℤ) = jZ by omega] at hsum
      linarith
    · push Not at hpi
      have htel : ∀ d : ℕ, (jZ + (d : ℤ) ≤ k + (m : ℤ)) →
          Real.cos (unwrapAngle hm φ jZ) * (v (jZ + (d : ℤ)) 0 - v jZ 0) +
            Real.sin (unwrapAngle hm φ jZ) * (v (jZ + (d : ℤ)) 1 - v jZ 1) ≤ 0 := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          have hstep := hstep_nonneg (jZ + (d : ℤ))
          have hle_km := hu_strict.monotone (by omega : jZ + (d : ℤ) + 1 ≤ k + (m : ℤ))
          rw [unwrapAngle_add_m] at hle_km
          have hsin_le :
              Real.sin (unwrapAngle hm φ jZ - unwrapAngle hm φ (jZ + (d : ℤ) + 1)) ≤ 0 := by
            rw [show unwrapAngle hm φ jZ - unwrapAngle hm φ (jZ + (d : ℤ) + 1) =
              -(unwrapAngle hm φ (jZ + (d : ℤ) + 1) - unwrapAngle hm φ jZ) by ring, Real.sin_neg]
            exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi
              (sub_pos.mpr (hu_strict (by omega))) (by linarith)).le
          have hinc : Real.cos (unwrapAngle hm φ jZ) *
              (v (jZ + (d : ℤ) + 1) 0 - v (jZ + (d : ℤ)) 0) +
              Real.sin (unwrapAngle hm φ jZ) *
                (v (jZ + (d : ℤ) + 1) 1 - v (jZ + (d : ℤ)) 1) ≤ 0 := by
            rw [hstep.2 jZ]; exact mul_nonpos_of_nonneg_of_nonpos hstep.1 hsin_le
          rw [show (jZ + ((d + 1 : ℕ) : ℤ)) = jZ + (d : ℤ) + 1 by push_cast; ring]
          linarith [ih (by omega)]
      have hsum := htel (k + (m : ℤ) - jZ).toNat (by omega)
      rw [show jZ + ((k + (m : ℤ) - jZ).toNat : ℤ) = k + (m : ℤ) by omega, hv_per] at hsum
      exact hsum

/-- Exactness of 2D vertex configuration domains: for any nonempty 2D template polytope
$P(Y, y')$ ($y' \in \mathbb{Y}$), setting $y_i = \sup_{x \in P(Y, y')} Y_i x$ yields
$P(Y, y') = P(Y, y)$ with $y \in \mathbb{Y}_{\mathcal{V}}$ and $E y \le 0$. -/
theorem planar_exists_vertexConfig_eq {m : ℕ} [NeZero m] (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (h0 : 0 ≤ φ ⟨0, by omega⟩)
    (h2pi : φ ⟨m - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ i : Fin (m - 1), φ ⟨i.1 + 1, by omega⟩ - φ ⟨i.1, by omega⟩ < Real.pi)
    (hwrap : Real.pi < φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩)
    {y' : Fin m → ℝ} (hy' : y' ∈ naturalDomain (planarTemplate φ)) :
    let y : Fin m → ℝ := fun i ↦
      sSup ((fun x ↦ ((planarTemplate φ) *ᵥ x) i) ''
        (planarTemplate φ).halfspacePolyhedron y')
    (planarTemplate φ).halfspacePolyhedron y' = (planarTemplate φ).halfspacePolyhedron y ∧
      y ∈ configDomain (planarTemplate φ)
        (vertexIndexSet (planarTemplate φ) (fun _ ↦ (1 : ℝ))) ∧
      planarVertexConfigMatrix φ *ᵥ y ≤ 0 := by
  intro y
  have hne := mem_naturalDomain_iff.mp hy'
  have hcomp := planarTemplate_polyhedron_isCompact hm hmono h0 h2pi hgap hwrap y'
  have hcont : ∀ i : Fin m, Continuous (fun x : Fin 2 → ℝ ↦ ((planarTemplate φ) *ᵥ x) i) :=
    fun i ↦ (continuous_apply i).comp
      (LinearMap.continuous_of_finiteDimensional (planarTemplate φ).mulVecLin)
  have hattain : ∀ i : Fin m, ∃ x_i ∈ (planarTemplate φ).halfspacePolyhedron y',
      ((planarTemplate φ) *ᵥ x_i) i = y i ∧
        ∀ x ∈ (planarTemplate φ).halfspacePolyhedron y', ((planarTemplate φ) *ᵥ x) i ≤ y i := by
    intro i
    obtain ⟨xi, hxi_mem, hxi_max⟩ := hcomp.exists_isMaxOn hne (hcont i).continuousOn
    have hgre : IsGreatest
        ((fun x ↦ ((planarTemplate φ) *ᵥ x) i) '' (planarTemplate φ).halfspacePolyhedron y')
        (((planarTemplate φ) *ᵥ xi) i) :=
      ⟨⟨xi, hxi_mem, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hxi_max hx⟩
    exact ⟨xi, hxi_mem, hgre.csSup_eq.symm, fun x hx ↦ (hxi_max hx).trans hgre.csSup_eq.symm.le⟩
  have hy_le : y ≤ y' := fun i ↦ by
    obtain ⟨xi, hxi, hxi_eq, _⟩ := hattain i
    exact hxi_eq ▸ (Matrix.mem_halfspacePolyhedron_iff.mp hxi) i
  have hP_eq : (planarTemplate φ).halfspacePolyhedron y' =
      (planarTemplate φ).halfspacePolyhedron y := by
    ext x; simp only [Matrix.mem_halfspacePolyhedron_iff]
    exact ⟨fun hx i ↦ (hattain i).choose_spec.2.2 x hx, fun hx i ↦ (hx i).trans (hy_le i)⟩
  have hEy : planarVertexConfigMatrix φ *ᵥ y ≤ 0 := by
    intro i
    simp only [Pi.zero_apply]
    rw [planarVertexConfigMatrix_mulVec_apply hm]
    obtain ⟨x_mid, hx_mid_mem, hx_mid_eq, _⟩ := hattain (i + 1)
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx_mid_mem
    have hle_i := (hattain i).choose_spec.2.2 x_mid hx_mid_mem
    have hle_i2 := (hattain (i + 2)).choose_spec.2.2 x_mid hx_mid_mem
    have hc1 : cyclicFin hm ((i.1 : ℤ) + 1) = i + 1 := by
      rw [cyclicFin_add_one, cyclicFin_coe_nat]
    have hc2 : cyclicFin hm ((i.1 : ℤ) + 2) = i + 2 := by
      rw [cyclicFin_add_two, cyclicFin_coe_nat]
    have hgap1 := unwrapAngle_succ_gap hm hmono h0 h2pi hgap hwrap (i.1 : ℤ)
    have hgap2 := unwrapAngle_succ_gap hm hmono h0 h2pi hgap hwrap ((i.1 : ℤ) + 1)
    have hsin1 : 0 < Real.sin (φ (i + 1) - φ i) := by
      have := Real.sin_pos_of_pos_of_lt_pi hgap1.1 hgap1.2
      rwa [sin_unwrapAngle_sub, hc1, cyclicFin_coe_nat] at this
    have hsin2 : 0 < Real.sin (φ (i + 2) - φ (i + 1)) := by
      have := Real.sin_pos_of_pos_of_lt_pi hgap2.1 hgap2.2
      rw [show ((i.1 : ℤ) + 1) + 1 = (i.1 : ℤ) + 2 by ring] at this
      rwa [sin_unwrapAngle_sub, hc2, hc1] at this
    have hcomb := cos_sin_triple_zero (φ i) (φ (i + 1)) (φ (i + 2))
    have hzero : -Real.sin (φ (i + 2) - φ (i + 1)) * (planarTemplate φ *ᵥ x_mid) i +
        Real.sin (φ (i + 2) - φ i) * (planarTemplate φ *ᵥ x_mid) (i + 1) -
        Real.sin (φ (i + 1) - φ i) * (planarTemplate φ *ᵥ x_mid) (i + 2) = 0 := by
      simp only [planarTemplate_mulVec_apply]
      linear_combination (x_mid 0) * hcomb.1 + (x_mid 1) * hcomb.2
    rw [hx_mid_eq] at hzero
    nlinarith
  exact ⟨hP_eq,
    (planarVertexConfigDomain_eq_matrix_le hm hmono h0 h2pi hgap hwrap y).mpr hEy, hEy⟩

end Planar2D

end Papers.arxiv_2208_12554
