module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.DiscreteFluxOps

/-!
# Velocity Summation by Parts (`eq:sbp`) and 1st/5th-Order Upwind Operators

Formalization of zero-padded linear finite-difference stencils (`zeroPadEval`, `stencilFlux`),
boundary collar vanishing (`VanishesOnCollar`), velocity summation-by-parts (`HasVelSBP`),
1st- and Jiang–Shu 5th-order upwind flux-splitting operators (`upwind1PosOp`, `upwind1NegOp`,
`upwind5PosOp`, `upwind5NegOp`, `velSplitAction`, `velSplitGridOp`), and concrete witnesses for
Guo and Qiu (`arXiv:2201.10397`, Section 2 and `algorithm.tex` lines 101–112, `prop: cons`,
`eq:sbp`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2201_10397

section VelocitySBP

/-- Zero-padded evaluation of `u : Fin N → ℝ` at an integer index `z : ℤ`. -/
def zeroPadEval {N : ℕ} (u : Fin N → ℝ) (z : ℤ) : ℝ :=
  if hz : 0 ≤ z ∧ z < (N : ℤ) then u ⟨z.toNat, by omega⟩ else 0

theorem zeroPadEval_def {N : ℕ} (u : Fin N → ℝ) (z : ℤ) :
    zeroPadEval u z = if hz : 0 ≤ z ∧ z < (N : ℤ) then u ⟨z.toNat, by omega⟩ else 0 := rfl

@[simp, grind =] theorem zeroPadEval_of_mem {N : ℕ} (u : Fin N → ℝ) {z : ℤ}
    (h0 : 0 ≤ z) (hN : z < (N : ℤ)) : zeroPadEval u z = u ⟨z.toNat, by omega⟩ := by
  simp only [zeroPadEval_def, h0, hN, and_self, ↓reduceDIte]

@[simp, grind =] theorem zeroPadEval_of_not_mem {N : ℕ} (u : Fin N → ℝ) {z : ℤ}
    (hz : ¬ (0 ≤ z ∧ z < (N : ℤ))) : zeroPadEval u z = 0 := by
  simp only [zeroPadEval_def, hz, ↓reduceDIte]

@[simp] theorem zeroPadEval_zero {N : ℕ} (z : ℤ) : zeroPadEval (0 : Fin N → ℝ) z = 0 := by
  by_cases hz : 0 ≤ z ∧ z < (N : ℤ) <;> simp [hz]

theorem zeroPadEval_add {N : ℕ} (u₁ u₂ : Fin N → ℝ) (z : ℤ) :
    zeroPadEval (u₁ + u₂) z = zeroPadEval u₁ z + zeroPadEval u₂ z := by
  by_cases hz : 0 ≤ z ∧ z < (N : ℤ) <;> simp [hz]

theorem zeroPadEval_smul {N : ℕ} (c : ℝ) (u : Fin N → ℝ) (z : ℤ) :
    zeroPadEval (c • u) z = c * zeroPadEval u z := by
  by_cases hz : 0 ≤ z ∧ z < (N : ℤ) <;> simp [hz]

/-- Linear finite-difference interface flux on `Fin (N + 1)` defined by integer offsets
`S : Finset ℤ` and weights `w : ℤ → ℝ`:
`(stencilFlux N S w u) k = ∑ s ∈ S, w s * zeroPadEval u (k + s)`. -/
def stencilFlux (N : ℕ) (S : Finset ℤ) (w : ℤ → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun u k := ∑ s ∈ S, w s * zeroPadEval u ((k.1 : ℤ) + s)
  map_add' u₁ u₂ := by
    ext k; simp only [Pi.add_apply, zeroPadEval_add, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, zeroPadEval_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring

theorem stencilFlux_def (N : ℕ) (S : Finset ℤ) (w : ℤ → ℝ) :
    (stencilFlux N S w : (Fin N → ℝ) → Fin (N + 1) → ℝ) =
      fun u k ↦ ∑ s ∈ S, w s * zeroPadEval u ((k.1 : ℤ) + s) := rfl

@[simp, grind =] theorem stencilFlux_apply (N : ℕ) (S : Finset ℤ) (w : ℤ → ℝ)
    (u : Fin N → ℝ) (k : Fin (N + 1)) :
    stencilFlux N S w u k = ∑ s ∈ S, w s * zeroPadEval u ((k.1 : ℤ) + s) := rfl

/-- Boundary collar vanishing predicate of width `r : ℕ`: `u j = 0` whenever `j < r` or
`N - r ≤ j` (equivalently `N ≤ j + r`). -/
def VanishesOnCollar {N : ℕ} (r : ℕ) (u : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, j.1 < r ∨ N ≤ j.1 + r → u j = 0

theorem vanishesOnCollar_def {N : ℕ} (r : ℕ) (u : Fin N → ℝ) :
    VanishesOnCollar r u = (∀ j : Fin N, j.1 < r ∨ N ≤ j.1 + r → u j = 0) := rfl

@[simp, grind =] theorem vanishesOnCollar_iff {N : ℕ} {r : ℕ} {u : Fin N → ℝ} :
    VanishesOnCollar r u ↔ ∀ j : Fin N, j.1 < r ∨ N ≤ j.1 + r → u j = 0 := Iff.rfl

theorem vanishesOnCollar_zero {N : ℕ} (r : ℕ) : VanishesOnCollar r (0 : Fin N → ℝ) :=
  fun _ _ ↦ rfl

theorem vanishesOnCollar_add {N : ℕ} {r : ℕ} {u₁ u₂ : Fin N → ℝ}
    (h₁ : VanishesOnCollar r u₁) (h₂ : VanishesOnCollar r u₂) :
    VanishesOnCollar r (u₁ + u₂) := fun j hj ↦ by rw [Pi.add_apply, h₁ j hj, h₂ j hj, add_zero]

theorem vanishesOnCollar_smul {N : ℕ} {r : ℕ} (c : ℝ) {u : Fin N → ℝ}
    (h : VanishesOnCollar r u) : VanishesOnCollar r (c • u) := fun j hj ↦ by
  rw [Pi.smul_apply, smul_eq_mul, h j hj, mul_zero]

theorem vanishesOnCollar_sum {N : ℕ} {r : ℕ} {ι : Type*} (s : Finset ι)
    {u : ι → Fin N → ℝ} (h : ∀ l ∈ s, VanishesOnCollar r (u l)) :
    VanishesOnCollar r (∑ l ∈ s, u l) := fun j hj ↦ by
  rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun l hl ↦ h l hl j hj

theorem vanishesOnCollar_mono {N : ℕ} {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) {u : Fin N → ℝ}
    (h : VanishesOnCollar r₂ u) : VanishesOnCollar r₁ u := fun j hj ↦
  h j (hj.elim (fun hlt ↦ Or.inl (lt_of_lt_of_le hlt h12))
    (fun hge ↦ Or.inr (le_trans hge (Nat.add_le_add_left h12 j.1))))

/-- **Exact algebraic SBP telescoping identity** on `Fin (M + 1)` for any uniform grid `v`
with spacing `hv` and any numerical flux `F : (Fin (M + 1) → ℝ) → Fin (M + 2) → ℝ`. -/
theorem sum_intervalFluxDiff_mul_eq_sbp_succ {M : ℕ} {hv : ℝ} (hhv : hv ≠ 0)
    (F : (Fin (M + 1) → ℝ) → Fin (M + 2) → ℝ) (u v : Fin (M + 1) → ℝ)
    (hv_unif : ∀ k : Fin M, v k.succ - v k.castSucc = hv) :
    ∑ j : Fin (M + 1), hv * intervalFluxDiff hv F u j * v j =
      F u (Fin.last (M + 1)) * v (Fin.last M) - F u 0 * v 0 -
        hv * ∑ k : Fin M, F u k.succ.castSucc := by
  have hterm : ∀ j : Fin (M + 1),
      hv * intervalFluxDiff hv F u j * v j = F u j.succ * v j - F u j.castSucc * v j := fun j ↦ by
    rw [intervalFluxDiff_apply, mul_div_cancel₀ _ hhv, sub_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin (M + 1), F u j.succ * v j) =
      (∑ k : Fin M, F u k.succ.castSucc * v k.castSucc) +
        F u (Fin.last (M + 1)) * v (Fin.last M) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.castSucc_succ, Fin.succ_last]
  have h2 : (∑ j : Fin (M + 1), F u j.castSucc * v j) =
      F u 0 * v 0 + ∑ k : Fin M, F u k.succ.castSucc * v k.succ := by
    rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero]
  rw [h1, h2]
  have hdiff : (∑ k : Fin M, F u k.succ.castSucc * v k.castSucc) -
      ∑ k : Fin M, F u k.succ.castSucc * v k.succ = -(hv * ∑ k : Fin M, F u k.succ.castSucc) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, ← neg_sub (v k.succ) (v k.castSucc), hv_unif k, mul_neg, mul_comm]
  linear_combination hdiff

/-- **Exact algebraic SBP telescoping identity** on `Fin N` (`[NeZero N]`) for any uniform grid `v`
with spacing `hv` and any numerical flux `F : (Fin N → ℝ) → Fin (N + 1) → ℝ`. -/
theorem sum_intervalFluxDiff_mul_eq_sbp {N : ℕ} [NeZero N] {hv : ℝ} (hhv : hv ≠ 0)
    (F : (Fin N → ℝ) → Fin (N + 1) → ℝ) (u v : Fin N → ℝ)
    (hv_unif : ∀ k : Fin (N - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = hv) :
    ∑ j : Fin N, hv * intervalFluxDiff hv F u j * v j =
      F u (Fin.last N) * v ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ -
        F u 0 * v ⟨0, NeZero.pos N⟩ - hv * ∑ k : Fin (N - 1), F u ⟨k.1 + 1, by omega⟩ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact sum_intervalFluxDiff_mul_eq_sbp_succ hhv F u v fun k ↦ hv_unif k

/-- Velocity summation-by-parts predicate (`eq:sbp`): on every state `u` satisfying `P`, the linear
velocity operator `D` preserves discrete mass (`hv * (D u ⬝ᵥ 1) = 0`) and satisfies exact
velocity summation by parts (`hv * (D u ⬝ᵥ v) = -(hv * (u ⬝ᵥ 1))`). -/
def HasVelSBP {N : ℕ} (hv : ℝ) (v : Fin N → ℝ) (D : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (P : (Fin N → ℝ) → Prop) : Prop :=
  ∀ u : Fin N → ℝ, P u →
    hv * dotProduct (D u) 1 = 0 ∧ hv * dotProduct (D u) v = -(hv * dotProduct u 1)

theorem hasVelSBP_def {N : ℕ} (hv : ℝ) (v : Fin N → ℝ) (D : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (P : (Fin N → ℝ) → Prop) :
    HasVelSBP hv v D P = (∀ u : Fin N → ℝ, P u →
      hv * dotProduct (D u) 1 = 0 ∧ hv * dotProduct (D u) v = -(hv * dotProduct u 1)) := rfl

@[simp, grind =] theorem hasVelSBP_iff {N : ℕ} {hv : ℝ} {v : Fin N → ℝ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)} {P : (Fin N → ℝ) → Prop} :
    HasVelSBP hv v D P ↔ ∀ u : Fin N → ℝ, P u →
      hv * dotProduct (D u) 1 = 0 ∧ hv * dotProduct (D u) v = -(hv * dotProduct u 1) := Iff.rfl

private lemma stencilFlux_boundary_eq_zero {N r : ℕ} (S : Finset ℤ) (w : ℤ → ℝ)
    (hS : ∀ s ∈ S, -(r : ℤ) ≤ s ∧ s < (r : ℤ)) {u : Fin N → ℝ} (hu : VanishesOnCollar r u) :
    stencilFlux N S w u 0 = 0 ∧ stencilFlux N S w u (Fin.last N) = 0 := by
  refine ⟨Finset.sum_eq_zero fun s hs ↦ ?_, Finset.sum_eq_zero fun s hs ↦ ?_⟩ <;>
    have hs_bnd := hS s hs
  · simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    by_cases hmem : 0 ≤ s ∧ s < (N : ℤ)
    · have hlt : s.toNat < r := by omega
      rw [zeroPadEval_of_mem u hmem.1 hmem.2, hu ⟨s.toNat, by omega⟩ (Or.inl hlt), mul_zero]
    · rw [zeroPadEval_of_not_mem u hmem, mul_zero]
  · simp only [Fin.val_last]
    by_cases hmem : 0 ≤ (N : ℤ) + s ∧ (N : ℤ) + s < (N : ℤ)
    · have hge : N ≤ ((N : ℤ) + s).toNat + r := by omega
      rw [zeroPadEval_of_mem u hmem.1 hmem.2,
        hu ⟨((N : ℤ) + s).toNat, by omega⟩ (Or.inr hge), mul_zero]
    · rw [zeroPadEval_of_not_mem u hmem, mul_zero]

private lemma sum_interior_zeroPadEval {M r : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : VanishesOnCollar r u) {s : ℤ} (hs_lo : -(r : ℤ) ≤ s) (hs_hi : s < (r : ℤ)) :
    (∑ k : Fin M, zeroPadEval u ((k.1 : ℤ) + 1 + s)) = ∑ j : Fin (M + 1), u j := by
  let big := Finset.Ico (-(r : ℤ)) ((M : ℤ) + 1 + r)
  have h1 : (∑ k : Fin M, zeroPadEval u ((k.1 : ℤ) + 1 + s)) =
      ∑ z ∈ Finset.Ico (1 + s) ((M : ℤ) + 1 + s), zeroPadEval u z :=
    Finset.sum_bij (fun k _ ↦ (k.1 : ℤ) + 1 + s)
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
      (fun z hz ↦ by
        rcases Finset.mem_Ico.mp hz with ⟨hz1, hz2⟩
        let k : Fin M := ⟨(z - 1 - s).toNat, by omega⟩
        exact ⟨k, Finset.mem_univ _, by dsimp [k]; omega⟩) (fun _ _ ↦ rfl)
  have h2 : (∑ j : Fin (M + 1), u j) =
      ∑ z ∈ Finset.Ico (0 : ℤ) ((M : ℤ) + 1), zeroPadEval u z :=
    Finset.sum_bij (fun j _ ↦ (j.1 : ℤ))
      (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun z hz ↦ by
        rcases Finset.mem_Ico.mp hz with ⟨hz1, hz2⟩
        let j : Fin (M + 1) := ⟨z.toNat, by omega⟩
        exact ⟨j, Finset.mem_univ _, by dsimp [j]; omega⟩)
      (fun j _ ↦ by
        rw [zeroPadEval_of_mem u (Int.natCast_nonneg j.1) (Int.ofNat_lt.mpr j.isLt)]
        congr 1)
  have hext1 : ∑ z ∈ Finset.Ico (1 + s) ((M : ℤ) + 1 + s), zeroPadEval u z =
      ∑ z ∈ big, zeroPadEval u z := by
    refine Finset.sum_subset (fun z hz ↦ ?_) (fun z _ hznot ↦ ?_)
    · rcases Finset.mem_Ico.mp hz with ⟨hz1, hz2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · by_cases hzmem : 0 ≤ z ∧ z < ((M + 1 : ℕ) : ℤ)
      · rw [zeroPadEval_of_mem u hzmem.1 hzmem.2]
        rcases not_and_or.mp (Finset.mem_Ico.not.mp hznot) with hlt | hge
        · have hlt_r : z.toNat < r := by omega
          exact hu ⟨z.toNat, by omega⟩ (Or.inl hlt_r)
        · have hge_r : M + 1 ≤ z.toNat + r := by omega
          exact hu ⟨z.toNat, by omega⟩ (Or.inr hge_r)
      · exact zeroPadEval_of_not_mem u hzmem
  have hext2 : ∑ z ∈ Finset.Ico (0 : ℤ) ((M : ℤ) + 1), zeroPadEval u z =
      ∑ z ∈ big, zeroPadEval u z :=
    Finset.sum_subset (fun z hz ↦ by
        rcases Finset.mem_Ico.mp hz with ⟨hz1, hz2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      fun z _ hznot ↦ zeroPadEval_of_not_mem u (by simpa [Finset.mem_Ico] using hznot)
  rw [h1, h2, hext1, hext2]

/-- **General linear consistent stencil SBP theorem**: for any linear finite-difference stencil
flux `stencilFlux N S w` whose weights sum to `1` and whose offsets satisfy `-r ≤ s < r`, if `v`
is uniform with spacing `hv` and `u` vanishes on a boundary collar of width `r`, then
`intervalFluxDiff hv (stencilFlux N S w) u` has zero mass sum and satisfies `eq:sbp`. -/
theorem intervalFluxDiff_stencilFlux_sbp {N r : ℕ} {hv : ℝ} (v : Fin N → ℝ)
    (hv_unif : ∀ k : Fin (N - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = hv)
    (S : Finset ℤ) (w : ℤ → ℝ) (hw_sum : ∑ s ∈ S, w s = 1)
    (hS : ∀ s ∈ S, -(r : ℤ) ≤ s ∧ s < (r : ℤ)) {u : Fin N → ℝ} (hu : VanishesOnCollar r u) :
    hv * dotProduct (intervalFluxDiff hv (stencilFlux N S w) u) 1 = 0 ∧
      hv * dotProduct (intervalFluxDiff hv (stencilFlux N S w) u) v = -(hv * dotProduct u 1) := by
  by_cases hhv : hv = 0
  · simp [hhv]
  · obtain ⟨hzero, hlast⟩ := stencilFlux_boundary_eq_zero S w hS hu
    refine ⟨by rw [dotProduct_intervalFluxDiff_one hhv, hlast, hzero, sub_zero], ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [dotProduct]
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      have hsbp := sum_intervalFluxDiff_mul_eq_sbp hhv (stencilFlux (M + 1) S w) u v hv_unif
      have hdot_lhs : hv * dotProduct (intervalFluxDiff hv (stencilFlux (M + 1) S w) u) v =
          ∑ j : Fin (M + 1), hv * intervalFluxDiff hv (stencilFlux (M + 1) S w) u j * v j := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hinterior : (∑ k : Fin M, stencilFlux (M + 1) S w u ⟨k.1 + 1, by omega⟩) =
          dotProduct u 1 := by
        simp only [stencilFlux_apply]; rw [Finset.sum_comm]
        have hsum_s : ∀ s ∈ S,
            (∑ k : Fin M, w s * zeroPadEval u ((⟨k.1 + 1, by omega⟩ : Fin (M + 2)).1 + s)) =
              w s * ∑ j : Fin (M + 1), u j := fun s hs ↦ by
          rw [← Finset.mul_sum]; congr 1
          have hcast : ∀ k : Fin M,
              ((⟨k.1 + 1, by omega⟩ : Fin (M + 2)).1 : ℤ) + s = (k.1 : ℤ) + 1 + s :=
            fun k ↦ by dsimp only; push_cast; rfl
          simp_rw [hcast]; exact sum_interior_zeroPadEval hu (hS s hs).1 (hS s hs).2
        rw [Finset.sum_congr rfl hsum_s, ← Finset.sum_mul, hw_sum, one_mul]; simp [dotProduct]
      rw [hdot_lhs, hsbp, hlast, hzero, zero_mul, zero_mul, sub_zero, zero_sub]
      congr 2

/-- `HasVelSBP` version of the general linear consistent stencil SBP theorem. -/
theorem hasVelSBP_stencilFlux {N r : ℕ} {hv : ℝ} (v : Fin N → ℝ)
    (hv_unif : ∀ k : Fin (N - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = hv)
    (S : Finset ℤ) (w : ℤ → ℝ) (hw_sum : ∑ s ∈ S, w s = 1)
    (hS : ∀ s ∈ S, -(r : ℤ) ≤ s ∧ s < (r : ℤ)) :
    HasVelSBP hv v (intervalFluxDiffLM hv (stencilFlux N S w)) (VanishesOnCollar r) :=
  fun _ hu ↦ intervalFluxDiff_stencilFlux_sbp v hv_unif S w hw_sum hS hu

/-- First-order positive-wind interface flux on `Fin (N + 1)` (`u_{k-1}`). -/
def upwind1PosFlux (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) := stencilFlux N {-1} (fun _ ↦ 1)
/-- First-order negative-wind interface flux on `Fin (N + 1)` (`u_k`). -/
def upwind1NegFlux (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) := stencilFlux N {0} (fun _ ↦ 1)

theorem upwind1PosFlux_def (N : ℕ) : upwind1PosFlux N = stencilFlux N {-1} (fun _ ↦ 1) := rfl
theorem upwind1NegFlux_def (N : ℕ) : upwind1NegFlux N = stencilFlux N {0} (fun _ ↦ 1) := rfl

@[simp, grind =] theorem upwind1PosFlux_apply (N : ℕ) (u : Fin N → ℝ) (k : Fin (N + 1)) :
    upwind1PosFlux N u k = zeroPadEval u ((k.1 : ℤ) - 1) := by
  simp [upwind1PosFlux_def, sub_eq_add_neg]

@[simp, grind =] theorem upwind1NegFlux_apply (N : ℕ) (u : Fin N → ℝ) (k : Fin (N + 1)) :
    upwind1NegFlux N u k = zeroPadEval u (k.1 : ℤ) := by simp [upwind1NegFlux_def]

/-- Linear first-order positive-wind finite-difference operator `(u_j - u_{j-1}) / hv`. -/
noncomputable def upwind1PosOp {N : ℕ} (hv : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  intervalFluxDiffLM hv (upwind1PosFlux N)
/-- Linear first-order negative-wind finite-difference operator `(u_{j+1} - u_j) / hv`. -/
noncomputable def upwind1NegOp {N : ℕ} (hv : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  intervalFluxDiffLM hv (upwind1NegFlux N)

theorem upwind1PosOp_def {N : ℕ} (hv : ℝ) :
    upwind1PosOp (N := N) hv = intervalFluxDiffLM hv (upwind1PosFlux N) := rfl
theorem upwind1NegOp_def {N : ℕ} (hv : ℝ) :
    upwind1NegOp (N := N) hv = intervalFluxDiffLM hv (upwind1NegFlux N) := rfl

@[simp, grind =] theorem upwind1PosOp_apply {N : ℕ} (hv : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    upwind1PosOp hv u j = (u j - zeroPadEval u ((j.1 : ℤ) - 1)) / hv := by
  rw [upwind1PosOp_def, intervalFluxDiffLM_apply, upwind1PosFlux_apply, upwind1PosFlux_apply,
    Fin.val_succ, Fin.val_castSucc]
  have h1 : ((j.1 + 1 : ℕ) : ℤ) - 1 = (j.1 : ℤ) := by omega
  rw [h1, zeroPadEval_of_mem u (Int.natCast_nonneg j.1) (Int.ofNat_lt.mpr j.isLt)]; rfl

@[simp, grind =] theorem upwind1NegOp_apply {N : ℕ} (hv : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    upwind1NegOp hv u j = (zeroPadEval u ((j.1 : ℤ) + 1) - u j) / hv := by
  rw [upwind1NegOp_def, intervalFluxDiffLM_apply, upwind1NegFlux_apply, upwind1NegFlux_apply,
    Fin.val_succ, Fin.val_castSucc,
    zeroPadEval_of_mem u (Int.natCast_nonneg j.1) (Int.ofNat_lt.mpr j.isLt)]
  push_cast; rfl

/-- **Bridge to `NumericalAnalysis.upwindDeriv1D`**: for any speed `a : ℝ`, the first-order upwind
stencil splits cleanly as `max a 0 * upwind1PosOp hv u j + min a 0 * upwind1NegOp hv u j`. -/
theorem upwindDeriv1D_eq_upwind1 {N : ℕ} (a hv : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    NumericalAnalysis.upwindDeriv1D a (zeroPadEval u ((j.1 : ℤ) - 1)) (u j)
        (zeroPadEval u ((j.1 : ℤ) + 1)) hv =
      max a 0 * upwind1PosOp hv u j + min a 0 * upwind1NegOp hv u j := by
  rw [NumericalAnalysis.upwindDeriv1D_apply, upwind1PosOp_apply, upwind1NegOp_apply]

/-- First-order positive-wind operator `upwind1PosOp hv` satisfies `HasVelSBP` on vectors
vanishing on a width-`1` boundary collar. -/
theorem hasVelSBP_upwind1PosOp {N : ℕ} (hv : ℝ) (v : Fin N → ℝ)
    (hv_unif : ∀ k : Fin (N - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = hv) :
    HasVelSBP hv v (upwind1PosOp hv) (VanishesOnCollar 1) := by
  rw [upwind1PosOp_def, upwind1PosFlux_def]
  exact hasVelSBP_stencilFlux v hv_unif {-1} (fun _ ↦ 1) (by simp)
    (fun s hs ↦ by simp only [Finset.mem_singleton] at hs; subst hs; omega)

/-- First-order negative-wind operator `upwind1NegOp hv` satisfies `HasVelSBP` on vectors
vanishing on a width-`1` boundary collar. -/
theorem hasVelSBP_upwind1NegOp {N : ℕ} (hv : ℝ) (v : Fin N → ℝ)
    (hv_unif : ∀ k : Fin (N - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = hv) :
    HasVelSBP hv v (upwind1NegOp hv) (VanishesOnCollar 1) := by
  rw [upwind1NegOp_def, upwind1NegFlux_def]
  exact hasVelSBP_stencilFlux v hv_unif {0} (fun _ ↦ 1) (by simp)
    (fun s hs ↦ by simp only [Finset.mem_singleton] at hs; subst hs; omega)

/-- Jiang–Shu 5th-order linear positive-wind flux weights `(1/30, -13/60, 47/60, 27/60, -1/20)`
at offsets `(-3, -2, -1, 0, 1)` relative to interface `k : Fin (N + 1)`. -/
noncomputable def upwind5PosWeight (s : ℤ) : ℝ :=
  match s with
  | -3 => 1 / 30 | -2 => -13 / 60 | -1 => 47 / 60 | 0 => 27 / 60 | 1 => -1 / 20 | _ => 0

/-- Jiang–Shu 5th-order linear negative-wind flux weights `(-1/20, 27/60, 47/60, -13/60, 1/30)`
at offsets `(-2, -1, 0, 1, 2)` by mirror reflection across interface `k - 1/2`. -/
noncomputable def upwind5NegWeight (s : ℤ) : ℝ := upwind5PosWeight (-1 - s)

theorem upwind5PosWeight_def (s : ℤ) : upwind5PosWeight s =
    match s with
    | -3 => 1 / 30 | -2 => -13 / 60 | -1 => 47 / 60 | 0 => 27 / 60 | 1 => -1 / 20 | _ => 0 := rfl
theorem upwind5NegWeight_def (s : ℤ) : upwind5NegWeight s = upwind5PosWeight (-1 - s) := rfl

private lemma finset_Icc_neg3_one : Finset.Icc (-3 : ℤ) 1 = {-3, -2, -1, 0, 1} := by decide
private lemma finset_Icc_neg2_two : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide

/-- The Jiang–Shu 5th-order linear positive-wind weights sum to `1`. -/
theorem sum_upwind5PosWeight : ∑ s ∈ Finset.Icc (-3 : ℤ) 1, upwind5PosWeight s = 1 := by
  rw [finset_Icc_neg3_one, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [upwind5PosWeight]; norm_num

/-- The Jiang–Shu 5th-order linear negative-wind weights sum to `1`. -/
theorem sum_upwind5NegWeight : ∑ s ∈ Finset.Icc (-2 : ℤ) 2, upwind5NegWeight s = 1 := by
  rw [finset_Icc_neg2_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [upwind5NegWeight, upwind5PosWeight]; norm_num

/-- Linear 5th-order positive-wind interface flux on `Fin (N + 1)`. -/
noncomputable def upwind5PosFlux (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
  stencilFlux N (Finset.Icc (-3) 1) upwind5PosWeight
/-- Linear 5th-order negative-wind interface flux on `Fin (N + 1)`. -/
noncomputable def upwind5NegFlux (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
  stencilFlux N (Finset.Icc (-2) 2) upwind5NegWeight

theorem upwind5PosFlux_def (N : ℕ) :
    upwind5PosFlux N = stencilFlux N (Finset.Icc (-3) 1) upwind5PosWeight := rfl
theorem upwind5NegFlux_def (N : ℕ) :
    upwind5NegFlux N = stencilFlux N (Finset.Icc (-2) 2) upwind5NegWeight := rfl

@[simp, grind =] theorem upwind5PosFlux_apply (N : ℕ) (u : Fin N → ℝ) (k : Fin (N + 1)) :
    upwind5PosFlux N u k =
      (1 / 30) * zeroPadEval u ((k.1 : ℤ) - 3) + (-13 / 60) * zeroPadEval u ((k.1 : ℤ) - 2) +
        (47 / 60) * zeroPadEval u ((k.1 : ℤ) - 1) + (27 / 60) * zeroPadEval u (k.1 : ℤ) +
        (-1 / 20) * zeroPadEval u ((k.1 : ℤ) + 1) := by
  rw [upwind5PosFlux_def, stencilFlux_apply, finset_Icc_neg3_one,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [upwind5PosWeight]; ring_nf

@[simp, grind =] theorem upwind5NegFlux_apply (N : ℕ) (u : Fin N → ℝ) (k : Fin (N + 1)) :
    upwind5NegFlux N u k =
      (-1 / 20) * zeroPadEval u ((k.1 : ℤ) - 2) + (27 / 60) * zeroPadEval u ((k.1 : ℤ) - 1) +
        (47 / 60) * zeroPadEval u (k.1 : ℤ) + (-13 / 60) * zeroPadEval u ((k.1 : ℤ) + 1) +
        (1 / 30) * zeroPadEval u ((k.1 : ℤ) + 2) := by
  rw [upwind5NegFlux_def, stencilFlux_apply, finset_Icc_neg2_two,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [upwind5NegWeight, upwind5PosWeight]; ring_nf

/-- Linear 5th-order positive-wind finite-difference operator on `Fin N`. -/
noncomputable def upwind5PosOp {N : ℕ} (hv : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  intervalFluxDiffLM hv (upwind5PosFlux N)
/-- Linear 5th-order negative-wind finite-difference operator on `Fin N`. -/
noncomputable def upwind5NegOp {N : ℕ} (hv : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  intervalFluxDiffLM hv (upwind5NegFlux N)

theorem upwind5PosOp_def {N : ℕ} (hv : ℝ) :
    upwind5PosOp (N := N) hv = intervalFluxDiffLM hv (upwind5PosFlux N) := rfl
theorem upwind5NegOp_def {N : ℕ} (hv : ℝ) :
    upwind5NegOp (N := N) hv = intervalFluxDiffLM hv (upwind5NegFlux N) := rfl

@[simp, grind =] theorem upwind5PosOp_apply {N : ℕ} (hv : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    upwind5PosOp hv u j = (upwind5PosFlux N u j.succ - upwind5PosFlux N u j.castSucc) / hv := rfl
@[simp, grind =] theorem upwind5NegOp_apply {N : ℕ} (hv : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    upwind5NegOp hv u j = (upwind5NegFlux N u j.succ - upwind5NegFlux N u j.castSucc) / hv := rfl

/-- Interior stencil formula for `upwind5PosOp` at any cell `j` with `3 ≤ j` and `j + 2 < N`:
`(-2 u_{j-3} + 15 u_{j-2} - 60 u_{j-1} + 20 u_j + 30 u_{j+1} - 3 u_{j+2}) / (60 * hv)`. -/
theorem upwind5PosOp_interior {N : ℕ} (hv : ℝ) (u : Fin N → ℝ) (j : Fin N)
    (hj_lo : 3 ≤ j.1) (hj_hi : j.1 + 2 < N) :
    upwind5PosOp hv u j =
      ((-2 : ℝ) * u ⟨j.1 - 3, by omega⟩ + 15 * u ⟨j.1 - 2, by omega⟩ -
        60 * u ⟨j.1 - 1, by omega⟩ + 20 * u j +
        30 * u ⟨j.1 + 1, by omega⟩ - 3 * u ⟨j.1 + 2, hj_hi⟩) / (60 * hv) := by
  have hz : ∀ (z : ℤ) (k : ℕ) (hk : k < N), z = (k : ℤ) → zeroPadEval u z = u ⟨k, hk⟩ :=
    fun z k hk hzk ↦ by
      subst hzk; rw [zeroPadEval_of_mem u (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk)]
      congr 1
  rw [upwind5PosOp_apply, upwind5PosFlux_apply, upwind5PosFlux_apply,
    Fin.val_succ, Fin.val_castSucc]
  rw [hz _ (j.1 - 2) (by omega) (by omega), hz _ (j.1 - 1) (by omega) (by omega),
    hz _ j.1 j.isLt (by omega), hz _ (j.1 + 1) (by omega) (by omega),
    hz _ (j.1 + 2) hj_hi (by omega), hz _ (j.1 - 3) (by omega) (by omega),
    hz _ (j.1 - 2) (by omega) (by omega), hz _ (j.1 - 1) (by omega) (by omega),
    hz _ j.1 j.isLt (by omega), hz _ (j.1 + 1) (by omega) (by omega)]
  have hj_eq : (⟨j.1, j.isLt⟩ : Fin N) = j := rfl
  rw [hj_eq]; ring

/-- 5th-order positive-wind operator `upwind5PosOp hv` satisfies `HasVelSBP` on vectors
vanishing on a width-`3` boundary collar. -/
theorem hasVelSBP_upwind5PosOp {N : ℕ} (hv : ℝ) (v : Fin N → ℝ)
    (hv_unif : ∀ k : Fin (N - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = hv) :
    HasVelSBP hv v (upwind5PosOp hv) (VanishesOnCollar 3) := by
  rw [upwind5PosOp_def, upwind5PosFlux_def]
  exact hasVelSBP_stencilFlux v hv_unif (Finset.Icc (-3) 1) upwind5PosWeight sum_upwind5PosWeight
    fun s hs ↦ by rw [Finset.mem_Icc] at hs; exact ⟨hs.1, lt_of_le_of_lt hs.2 (by decide)⟩

/-- 5th-order negative-wind operator `upwind5NegOp hv` satisfies `HasVelSBP` on vectors
vanishing on a width-`3` boundary collar. -/
theorem hasVelSBP_upwind5NegOp {N : ℕ} (hv : ℝ) (v : Fin N → ℝ)
    (hv_unif : ∀ k : Fin (N - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = hv) :
    HasVelSBP hv v (upwind5NegOp hv) (VanishesOnCollar 3) := by
  rw [upwind5NegOp_def, upwind5NegFlux_def]
  exact hasVelSBP_stencilFlux v hv_unif (Finset.Icc (-2) 2) upwind5NegWeight sum_upwind5NegWeight
    fun s hs ↦ by
      rw [Finset.mem_Icc] at hs; exact ⟨le_trans (by decide) hs.1, lt_of_le_of_lt hs.2 (by decide)⟩

/-- Velocity-splitting action `E⁺ • D⁺ u + E⁻ • D⁻ u` with `E⁺ = max E 0` and
`E⁻ = min E 0`. -/
def velSplitAction {N : ℕ} (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (E : ℝ) (u : Fin N → ℝ) : Fin N → ℝ := max E 0 • Dp u + min E 0 • Dm u

theorem velSplitAction_def {N : ℕ} (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (E : ℝ) :
    velSplitAction Dp Dm E = fun u ↦ max E 0 • Dp u + min E 0 • Dm u := rfl

@[simp, grind =] theorem velSplitAction_apply {N : ℕ} (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (E : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    velSplitAction Dp Dm E u j = max E 0 * Dp u j + min E 0 * Dm u j := rfl

/-- **Velocity-splitting discrete moment invariance**: whenever `Dp` and `Dm` both satisfy
`HasVelSBP hv v _ P` and `P u`, the upwind split operator `E⁺ • Dp u + E⁻ • Dm u` annihilates
mass and satisfies `hv * ((E⁺ • Dp u + E⁻ • Dm u) ⬝ᵥ v) = -(E * (hv * (u ⬝ᵥ 1)))`. -/
theorem velSplitAction_moments_eq {N : ℕ} {hv : ℝ} {v : Fin N → ℝ}
    {Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)} {P : (Fin N → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dp P) (hDm : HasVelSBP hv v Dm P)
    (E : ℝ) {u : Fin N → ℝ} (hu : P u) :
    hv * dotProduct (velSplitAction Dp Dm E u) 1 = 0 ∧
      hv * dotProduct (velSplitAction Dp Dm E u) v = -(E * (hv * dotProduct u 1)) := by
  have hp := hDp u hu; have hm := hDm u hu
  have h1 : dotProduct (velSplitAction Dp Dm E u) 1 =
      max E 0 * dotProduct (Dp u) 1 + min E 0 * dotProduct (Dm u) 1 := by
    rw [velSplitAction_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
  have hv_dot : dotProduct (velSplitAction Dp Dm E u) v =
      max E 0 * dotProduct (Dp u) v + min E 0 * dotProduct (Dm u) v := by
    rw [velSplitAction_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [h1, mul_add, ← mul_assoc, mul_comm hv (max E 0), mul_assoc, hp.1,
      ← mul_assoc, mul_comm hv (min E 0), mul_assoc, hm.1]; ring
  · rw [hv_dot, mul_add, ← mul_assoc, mul_comm hv (max E 0), mul_assoc, hp.2,
      ← mul_assoc, mul_comm hv (min E 0), mul_assoc, hm.2]
    have hsplit : max E 0 + min E 0 = E := (max_add_min E 0).trans (add_zero E)
    linear_combination -(hv * dotProduct u 1) * hsplit

/-- Spatially indexed velocity-splitting operator `(E⁺ ⋆ D⁺ + E⁻ ⋆ D⁻) f` on `ιx → Fin N → ℝ`. -/
def velSplitGridOp {ιx : Type*} {N : ℕ} (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (E : ιx → ℝ) (f : ιx → Fin N → ℝ) (i : ιx) : Fin N → ℝ :=
  velSplitAction Dp Dm (E i) (f i)

theorem velSplitGridOp_def {ιx : Type*} {N : ℕ} (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (E : ιx → ℝ) : velSplitGridOp Dp Dm E = fun f i ↦ velSplitAction Dp Dm (E i) (f i) := rfl

@[simp, grind =] theorem velSplitGridOp_apply {ιx : Type*} {N : ℕ}
    (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (E : ιx → ℝ) (f : ιx → Fin N → ℝ)
    (i : ιx) (j : Fin N) :
    velSplitGridOp Dp Dm E f i j = max (E i) 0 * Dp (f i) j + min (E i) 0 * Dm (f i) j := rfl

/-- Pointwise-in-`x` discrete moment identities for `velSplitGridOp`. -/
theorem velSplitGridOp_moments_eq {ιx : Type*} {N : ℕ} {hv : ℝ} {v : Fin N → ℝ}
    {Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)} {P : (Fin N → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dp P) (hDm : HasVelSBP hv v Dm P)
    (E : ιx → ℝ) {f : ιx → Fin N → ℝ} (hf : ∀ i : ιx, P (f i)) (i : ιx) :
    hv * dotProduct (velSplitGridOp Dp Dm E f i) 1 = 0 ∧
      hv * dotProduct (velSplitGridOp Dp Dm E f i) v = -(E i * (hv * dotProduct (f i) 1)) :=
  velSplitAction_moments_eq hDp hDm (E i) (hf i)

/-- Low-rank collar-vanishing specialization: if `f i = ∑ l ∈ s, C l • U1 l i • U2 l` with
every velocity basis vector `U2 l` vanishing on a width-`r` collar, then `velSplitGridOp` with
any linear operators `Dp, Dm` satisfying `HasVelSBP hv v _ (VanishesOnCollar r)` preserves exact
local mass and momentum source moments. -/
theorem velSplitGridOp_lowRank_moments_eq {ιx ιr : Type*} {N r : ℕ} {hv : ℝ} {v : Fin N → ℝ}
    {Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)}
    (hDp : HasVelSBP hv v Dp (VanishesOnCollar r))
    (hDm : HasVelSBP hv v Dm (VanishesOnCollar r))
    (s : Finset ιr) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → Fin N → ℝ)
    (hU2 : ∀ l ∈ s, VanishesOnCollar r (U2 l)) (E : ιx → ℝ) (i : ιx) :
    let f : ιx → Fin N → ℝ := fun x ↦ ∑ l ∈ s, C l • U1 l x • U2 l
    hv * dotProduct (velSplitGridOp Dp Dm E f i) 1 = 0 ∧
      hv * dotProduct (velSplitGridOp Dp Dm E f i) v = -(E i * (hv * dotProduct (f i) 1)) := by
  intro f
  exact velSplitGridOp_moments_eq hDp hDm E (fun x ↦
    vanishesOnCollar_sum s fun l hl ↦
      vanishesOnCollar_smul (C l) (vanishesOnCollar_smul (U1 l x) (hU2 l hl))) i

/-- Positive `Fin 7` witness: `upwind5PosOp 1` and `upwind5NegOp 1` satisfy `HasVelSBP` on the
width-`3` collar-vanishing subspace, and on `![0, 0, 0, 1, 0, 0, 0]` exact `eq:sbp` yields `0`
mass and `-1` momentum change. -/
theorem upwind5PosOp_fin7_sbp_witness :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    let u : Fin 7 → ℝ := ![0, 0, 0, 1, 0, 0, 0]
    VanishesOnCollar 3 u ∧ HasVelSBP 1 v (upwind5PosOp 1) (VanishesOnCollar 3) ∧
      HasVelSBP 1 v (upwind5NegOp 1) (VanishesOnCollar 3) ∧
      1 * dotProduct (upwind5PosOp 1 u) 1 = 0 ∧
      1 * dotProduct (upwind5PosOp 1 u) v = -(1 * dotProduct u 1) ∧ 1 * dotProduct u 1 = 1 := by
  intro v u
  have hv_unif : ∀ k : Fin (7 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hu_col : VanishesOnCollar 3 u := fun j hj ↦ by fin_cases j <;> simp_all [u]
  have hSBP_pos := hasVelSBP_upwind5PosOp 1 v hv_unif
  have hsbp_u := hSBP_pos u hu_col
  have hmass : 1 * dotProduct u 1 = 1 := by
    simp only [dotProduct, Pi.one_apply, mul_one, one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, u]
    norm_num
  exact ⟨hu_col, hSBP_pos, hasVelSBP_upwind5NegOp 1 v hv_unif, hsbp_u.1, hsbp_u.2, hmass⟩

/-- Negative `Fin 7` witness: without the width-`3` boundary collar condition, `upwind5PosOp 1`
violates mass conservation on `![0, 0, 0, 0, 0, 0, 1]` (flux boundary leak `27 / 60 ≠ 0`). -/
theorem not_hasVelSBP_upwind5PosOp_fin7_unconstrained :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    ¬ HasVelSBP 1 v (upwind5PosOp 1) (fun _ ↦ True) := by
  intro v hSBP
  let u : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 0, 1]
  have hmass := (hSBP u trivial).1
  rw [upwind5PosOp_def, intervalFluxDiffLM_def] at hmass
  change 1 * dotProduct (intervalFluxDiff 1 (upwind5PosFlux 7) u) 1 = 0 at hmass
  rw [dotProduct_intervalFluxDiff_one one_ne_zero, upwind5PosFlux_apply,
    upwind5PosFlux_apply] at hmass
  simp only [Fin.val_last, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero, Int.reduceSub,
    Int.reduceAdd, zero_add] at hmass
  have hu_zero : ∀ z : ℤ, z ≠ 6 → zeroPadEval u z = 0 := fun z hz ↦ by
    by_cases hmem : 0 ≤ z ∧ z < (7 : ℤ)
    · rw [zeroPadEval_of_mem u hmem.1 hmem.2]
      have hj : ∀ j : Fin 7, j.1 ≠ 6 → u j = 0 := fun j hj ↦ by fin_cases j <;> simp_all [u]
      exact hj ⟨z.toNat, by omega⟩ (by dsimp only; omega)
    · exact zeroPadEval_of_not_mem u hmem
  rw [hu_zero 4 (by omega), hu_zero 5 (by omega), zeroPadEval_of_mem u (by omega) (by omega),
    hu_zero 7 (by omega), hu_zero 8 (by omega), hu_zero (-3) (by omega),
    hu_zero (-2) (by omega), hu_zero (-1) (by omega), hu_zero 0 (by omega),
    hu_zero 1 (by omega)] at hmass
  have hu6 : u ⟨(6 : ℤ).toNat, by omega⟩ = 1 := rfl
  rw [hu6] at hmass; norm_num at hmass

/-- Positive `Fin 4` witness: `upwind1PosOp 1` satisfies `HasVelSBP` on `VanishesOnCollar 1`
and attains exact `eq:sbp` on the active vector `![0, 1, 2, 0]`. -/
theorem upwind1PosOp_fin4_sbp_witness :
    let v : Fin 4 → ℝ := fun j ↦ (j.1 : ℝ)
    let u : Fin 4 → ℝ := ![0, 1, 2, 0]
    VanishesOnCollar 1 u ∧ HasVelSBP 1 v (upwind1PosOp 1) (VanishesOnCollar 1) ∧
      1 * dotProduct (upwind1PosOp 1 u) 1 = 0 ∧
      1 * dotProduct (upwind1PosOp 1 u) v = -(1 * dotProduct u 1) ∧ 1 * dotProduct u 1 = 3 := by
  intro v u
  have hv_unif : ∀ k : Fin (4 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hu_col : VanishesOnCollar 1 u := fun j hj ↦ by fin_cases j <;> simp_all [u]
  have hSBP := hasVelSBP_upwind1PosOp 1 v hv_unif
  have hsbp_u := hSBP u hu_col
  have hmass : 1 * dotProduct u 1 = 3 := by
    simp only [dotProduct, Pi.one_apply, mul_one, one_mul, Fin.sum_univ_four, u]; norm_num
  exact ⟨hu_col, hSBP, hsbp_u.1, hsbp_u.2, hmass⟩

/-- Negative `Fin 4` witness: without collar vanishing, `upwind1PosOp 1` violates `HasVelSBP` on
`![0, 0, 0, 1]`. -/
theorem not_hasVelSBP_upwind1PosOp_fin4_unconstrained :
    let v : Fin 4 → ℝ := fun j ↦ (j.1 : ℝ)
    ¬ HasVelSBP 1 v (upwind1PosOp 1) (fun _ ↦ True) := by
  intro v hSBP
  let u : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hmass := (hSBP u trivial).1
  rw [upwind1PosOp_def, intervalFluxDiffLM_def] at hmass
  change 1 * dotProduct (intervalFluxDiff 1 (upwind1PosFlux 4) u) 1 = 0 at hmass
  rw [dotProduct_intervalFluxDiff_one one_ne_zero, upwind1PosFlux_apply,
    upwind1PosFlux_apply] at hmass
  simp only [Fin.val_last, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero, zero_sub] at hmass
  rw [zeroPadEval_of_mem u (by omega) (by omega), zeroPadEval_of_not_mem u (by omega)] at hmass
  have hu3 : u ⟨(4 - 1 : ℤ).toNat, by omega⟩ = 1 := rfl
  rw [hu3] at hmass; norm_num at hmass

end VelocitySBP

end Papers.arxiv_2201_10397
