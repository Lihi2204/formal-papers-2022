module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A generalization
   of Iseki Formula and the transformation of $\theta_1(z, \tau)$", arXiv:2209.01131,
   https://arxiv.org/abs/2209.01131, DOI: https://doi.org/10.46298/hrj.2023.10912. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01131.ThetaTransformationBasic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Modular Transformation Law of Jacobi's First Theta Function $\theta_1(z, \tau)$

Formalization of **Theorem 2** (Eq. 13) and its proof (Eqs. 16–29) from Maher Me'meh and Ali
Saraeb, *"A generalization of Iseki Formula and the transformation of $\theta_1(z, \tau)$"*
(`arXiv:2209.01131v1`), deduced from the generalized Iseki functional equation (`theorem_1`, its
$\beta = 0, \alpha \to 1^-$ boundary identity `isekiGenLambda_boundary_eq_20`, and Dedekind's
$\eta$-multiplier law `ModularForm.eta_SL_smul_of_pos`) on the strip $0 < z < 1/c$ and extended to
all $z \in \mathbb{C}$ by analytic continuation, together with the direct endpoint verifications at
$z = 0$ and $z = 1/c$.
-/

@[expose] public section

namespace Papers.arxiv_2209_01131

open scoped Topology MatrixGroups
open Complex Filter Finset
open UpperHalfPlane hiding I

/-! ### Helper Lemmas for Infinite Products, Residue Permutations, and Gauss Sums -/

private lemma exp_tsum_log_one_sub_eq_tprod_of_slitPlane {z : ℕ → ℂ}
    (hs : Summable fun n : ℕ ↦ Complex.log (1 - z n))
    (hslit : ∀ n : ℕ, 1 - z n ∈ Complex.slitPlane) :
    Complex.exp (∑' n : ℕ, Complex.log (1 - z n)) = ∏' n : ℕ, (1 - z n) := by
  have hne : ∀ n : ℕ, 1 - z n ≠ 0 := fun n h ↦ by
    have h0 := hslit n; rw [h, Complex.mem_slitPlane_iff] at h0; simp at h0
  refine (HasProd.tprod_eq ?_).symm; rw [HasProd]
  convert (Complex.continuous_exp.tendsto _).comp hs.hasSum using 1
  ext s; simp [Complex.exp_sum, Complex.exp_log (hne _)]

private lemma summable_log_one_sub_and_slitPlane_of_norm_le {z : ℕ → ℂ} {r q : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hz : ∀ n : ℕ, ‖z n‖ ≤ r * q ^ n) :
    Summable (fun n : ℕ ↦ Complex.log (1 - z n)) ∧
      (∀ n : ℕ, 1 - z n ∈ Complex.slitPlane) := by
  have hnorm_lt : ∀ n : ℕ, ‖z n‖ < 1 := fun n ↦
    (hz n).trans_lt ((mul_le_of_le_one_right hr0 (pow_le_one₀ hq0 hq1.le)).trans_lt hr1)
  refine ⟨?_, fun n ↦ ?_⟩
  · refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (r * (1 - r)⁻¹)) fun n ↦ ?_
    have hlog_le : ‖Complex.log (1 - z n)‖ ≤ ‖z n‖ * (1 - ‖z n‖)⁻¹ := by
      simpa [Complex.logTaylor_succ, Complex.logTaylor_zero, sub_eq_add_neg] using
        Complex.norm_log_sub_logTaylor_le 0 (z := -z n) (by simpa using hnorm_lt n)
    have hle_r : ‖z n‖ ≤ r := (hz n).trans (mul_le_of_le_one_right hr0 (pow_le_one₀ hq0 hq1.le))
    calc ‖Complex.log (1 - z n)‖
        ≤ ‖z n‖ * (1 - ‖z n‖)⁻¹ := hlog_le
      _ ≤ (r * q ^ n) * (1 - r)⁻¹ :=
          mul_le_mul (hz n) (inv_anti₀ (sub_pos.mpr hr1) (sub_le_sub_left hle_r 1))
            (inv_nonneg.mpr (sub_nonneg.mpr (hnorm_lt n).le))
            (mul_nonneg hr0 (pow_nonneg hq0 n))
      _ = r * (1 - r)⁻¹ * q ^ n := by ring
  · rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hnorm_lt n)

private lemma tsum_nat_split_mod {c : ℕ} (hc : 0 < c) {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑ r ∈ range c, ∑' k : ℕ, f (k * c + r) := by
  let e : ℕ × Fin c ≃ ℕ :=
    { toFun := fun p ↦ p.1 * c + p.2.1, invFun := fun n ↦ (n / c, ⟨n % c, Nat.mod_lt n hc⟩)
      left_inv := fun ⟨k, r⟩ ↦ Prod.ext
        (by dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt r.2,
          zero_add]) (Fin.ext (by dsimp only; simp [Nat.add_mod, Nat.mod_eq_of_lt r.2]))
      right_inv := fun n ↦ by dsimp only; exact Nat.div_add_mod' n c }
  have hsum_prod := e.summable_iff.mpr hf
  have hsum_r : ∀ r : Fin c, Summable fun k : ℕ ↦ f (e (k, r)) := fun r ↦
    hf.comp_injective fun _ _ h ↦ mul_right_cancel₀ hc.ne' (Nat.add_right_cancel h)
  rw [← e.tsum_eq f]; change ∑' p : ℕ × Fin c, (f ∘ e) p = _
  rw [hsum_prod.tsum_prod' fun k ↦ hsum_prod.prod_factor k]; simp only [tsum_fintype,
    Function.comp_apply, Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun r : Fin c ↦ fun k : ℕ ↦ f (e (k, r))) (fun r _ ↦ hsum_r r)]
  exact (Finset.sum_fin_eq_sum_range _).trans
    (Finset.sum_congr rfl fun r hr ↦ by simp [e, mem_range.mp hr])

private lemma sum_range_shift_zero {α : Type*} [AddCommMonoid α] {c : ℕ} (hc : 0 < c) (f : ℕ → α) :
    (∑ k ∈ range c, f k) = f 0 + ∑ r ∈ range (c - 1), f (r + 1) := by
  have hrange : range c = insert 0 ((range (c - 1)).image (fun k : ℕ ↦ k + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · rcases k with _ | k; · exact Or.inl rfl
      exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩); · exact hc
      omega
  rw [hrange, sum_insert (by simp), sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]

private lemma sum_range_shift_last {α : Type*} [AddCommMonoid α] {c : ℕ} (hc : 0 < c) (f : ℕ → α) :
    (∑ k ∈ range c, f k) = f (c - 1) + ∑ r ∈ range (c - 1), f r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [Nat.succ_sub_one, sum_range_succ, add_comm]

private lemma coprime_not_dvd_mul_nat_add_one {c : ℕ} {x : ℤ} (hcop : IsCoprime (c : ℤ) x)
    {r : ℕ} (hr : r < c - 1) (hdvd : (c : ℤ) ∣ x * ((r : ℤ) + 1)) : False := by
  have h1 : (c : ℤ) ∣ (r : ℤ) + 1 := hcop.dvd_of_dvd_mul_left hdvd
  have hle : (c : ℤ) ≤ (r : ℤ) + 1 := Int.le_of_dvd (by omega) h1
  omega

private lemma residue_perm_mod_sub_one {c : ℕ} (hc : 0 < c) {a d : ℤ}
    (had : a * d ≡ 1 [ZMOD (c : ℤ)]) :
    ∃ φ : ℕ → ℕ, Set.BijOn φ (Finset.range (c - 1)) (Finset.range (c - 1)) ∧
      (∀ r ∈ range (c - 1),
        ((φ r : ℝ) + 1) / (c : ℝ) = Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))) ∧
      (∀ r ∈ range (c - 1),
        Int.fract (-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c : ℝ)) = 1 - ((r : ℝ) + 1) / (c : ℝ)) := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr hc
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'; obtain ⟨q0, hq0⟩ := had.symm.dvd
  have hcop_d : IsCoprime (c : ℤ) d := ⟨-q0, a, by linear_combination hq0⟩
  have hcop_a : IsCoprime (c : ℤ) a := ⟨-q0, d, by linear_combination hq0⟩
  let step : ℤ → ℕ → ℕ := fun x r ↦ ((-x * ((r : ℤ) + 1)) % (c : ℤ)).toNat - 1
  have hstep : ∀ {x : ℤ}, IsCoprime (c : ℤ) x → ∀ r ∈ range (c - 1),
      step x r ∈ range (c - 1) ∧ ((step x r : ℤ) + 1) = (-x * ((r : ℤ) + 1)) % (c : ℤ) := by
    intro x hcop r hr; set u : ℤ := -x * ((r : ℤ) + 1)
    have hnn := Int.emod_nonneg u hcZ.ne'; have hlt := Int.emod_lt_of_pos u hcZ
    have hne : u % (c : ℤ) ≠ 0 := fun h0 ↦
      coprime_not_dvd_mul_nat_add_one hcop (mem_range.mp hr)
        (dvd_neg.mp (by simpa [u, neg_mul] using Int.dvd_of_emod_eq_zero h0))
    have hto : ((u % (c : ℤ)).toNat : ℤ) = u % (c : ℤ) := Int.toNat_of_nonneg hnn
    change ((u % (c : ℤ)).toNat - 1) ∈ range (c - 1) ∧
      (((u % (c : ℤ)).toNat - 1 : ℕ) : ℤ) + 1 = u % (c : ℤ)
    rw [Finset.mem_range]; omega
  have hfract_mod : ∀ {u k : ℤ}, 0 ≤ k → k < (c : ℤ) → u ≡ k [ZMOD (c : ℤ)] →
      Int.fract ((u : ℝ) / (c : ℝ)) = (k : ℝ) / (c : ℝ) := by
    intro u k hk0 hkc hcongr; obtain ⟨q, hq⟩ := hcongr.symm.dvd
    have hR : (u : ℝ) / (c : ℝ) = (k : ℝ) / (c : ℝ) + (q : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hq; push_cast at this ⊢; field_simp [hcR]; linarith
    rw [hR, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨div_nonneg (by exact_mod_cast hk0) (Nat.cast_nonneg _),
      by rw [div_lt_one (Nat.cast_pos.mpr hc)]; exact_mod_cast hkc⟩
  have hinv : ∀ {x y : ℤ}, IsCoprime (c : ℤ) x → y * x ≡ 1 [ZMOD (c : ℤ)] →
      ∀ r ∈ range (c - 1), step y (step x r) = r := by
    intro x y hcop hyx r hr; have hr_lt := mem_range.mp hr
    have hcongr : -y * ((step x r : ℤ) + 1) ≡ (r : ℤ) + 1 [ZMOD (c : ℤ)] := by
      rw [(hstep hcop r hr).2]; refine (Int.ModEq.mul_left (-y) (Int.mod_modEq _ _)).trans ?_
      simpa [mul_assoc, neg_mul, mul_neg, neg_neg] using Int.ModEq.mul_right ((r : ℤ) + 1) hyx
    have hto : (((-y * ((step x r : ℤ) + 1)) % (c : ℤ)).toNat : ℤ) = (r : ℤ) + 1 := by
      rw [hcongr.eq.trans (Int.emod_eq_of_lt (by omega) (by omega)), Int.toNat_of_nonneg (by omega)]
    dsimp [step] at hto ⊢; omega
  refine ⟨step d, Set.BijOn.mk (fun r hr ↦ (hstep hcop_d r hr).1)
    (fun r1 hr1 r2 hr2 h12 ↦ by rw [← hinv hcop_d had r1 hr1, ← hinv hcop_d had r2 hr2, h12])
    (fun j hj ↦ ⟨step a j, (hstep hcop_a j hj).1,
      hinv hcop_a (by simpa [mul_comm] using had) j hj⟩), fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · let u : ℤ := -d * ((r : ℤ) + 1)
    have hcast : ((step d r : ℝ) + 1) / (c : ℝ) = ((u % (c : ℤ) : ℤ) : ℝ) / (c : ℝ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℝ) / (c : ℝ)) (hstep hcop_d r hr).2
      push_cast at this; exact this
    rw [hcast, show -(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ) = (u : ℝ) / (c : ℝ) by
        dsimp [u]; push_cast; rfl,
      hfract_mod (Int.emod_nonneg u hcZ.ne') (Int.emod_lt_of_pos u hcZ) (Int.mod_modEq u _).symm]
  · have hr_lt := mem_range.mp hr
    have hcongr : -(-a) * ((step d r : ℤ) + 1) ≡ (c : ℤ) - ((r : ℤ) + 1) [ZMOD (c : ℤ)] := by
      rw [(hstep hcop_d r hr).2]
      refine (Int.ModEq.mul_left (-(-a)) (Int.mod_modEq _ _)).trans ?_
      have h1 : -(-a) * (-d * ((r : ℤ) + 1)) ≡ -(a * d) * ((r : ℤ) + 1) [ZMOD (c : ℤ)] := by
        simp [mul_assoc, neg_mul, mul_neg, neg_neg]
      exact h1.trans ((Int.ModEq.mul_right ((r : ℤ) + 1) (Int.ModEq.neg had)).trans
        (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩))
    have hres := hfract_mod (by omega) (by omega) hcongr
    push_cast at hres ⊢; rw [hres]; field_simp [hcR]

private lemma sum_range_sub_one_g0 {c : ℕ} (hc : 0 < c) {a d : ℤ}
    (had : a * d ≡ 1 [ZMOD (c : ℤ)]) (v : ℂ) (x : ℝ) :
    (∑ r ∈ range (c - 1), isekiGenG0 (((r : ℝ) + 1) / (c : ℝ))
      (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))) v (x : ℂ)) =
      (Real.pi : ℂ) / 6 * (v - v⁻¹) - (Real.pi : ℂ) / (6 * (c : ℂ)) * (v - v⁻¹) +
        2 * (Real.pi : ℂ) * Complex.I * (GaussSum.dedekindSum (-d) (c : ℤ) : ℂ) +
        (Real.pi : ℂ) * (((c : ℂ) - 1) * (x : ℂ) ^ 2) / v := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  obtain ⟨φ, hφ_bij, hφ_eq, _⟩ := residue_perm_mod_sub_one hc had
  have hs1 : ∀ m : ℕ, (∑ k ∈ range m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m ↦ by
    induction m with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hs2 : ∀ m : ℕ, (∑ k ∈ range m, (k : ℝ) ^ 2) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := fun m ↦ by
    induction m with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hB1_α : (∑ r ∈ range (c - 1), ((((r : ℝ) + 1) / (c : ℝ)) - 1 / 2)) = 0 := by
    have hsum_all : (∑ k ∈ range c, ((k : ℝ) / (c : ℝ) - 1 / 2)) = -1 / 2 := by
      rw [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, hs1 c]
      field_simp [hcR]; ring
    rw [sum_range_shift_zero hc] at hsum_all
    simp only [Nat.cast_zero, zero_div, zero_sub] at hsum_all
    have hsh : (∑ r ∈ range (c - 1), (((r + 1 : ℕ) : ℝ) / (c : ℝ) - 1 / 2)) =
        ∑ r ∈ range (c - 1), (((r : ℝ) + 1) / (c : ℝ) - 1 / 2) := by simp
    linarith
  have hB2_α :
      (∑ r ∈ range (c - 1), ((((r : ℝ) + 1) / (c : ℝ)) ^ 2 - (((r : ℝ) + 1) / (c : ℝ)) + 1 / 6)) =
        1 / (6 * (c : ℝ)) - 1 / 6 := by
    have hsum_all : (∑ k ∈ range c, (((k : ℝ) / (c : ℝ)) ^ 2 - (k : ℝ) / (c : ℝ) + 1 / 6)) =
        1 / (6 * (c : ℝ)) := by
      simp_rw [sum_add_distrib, sum_sub_distrib, div_pow, ← sum_div, sum_const, card_range,
        nsmul_eq_mul]; rw [hs1 c, hs2 c]; field_simp [hcR]; ring
    rw [sum_range_shift_zero hc] at hsum_all
    simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_self, zero_add] at hsum_all
    have hsh : (∑ r ∈ range (c - 1),
        ((((r + 1 : ℕ) : ℝ) / (c : ℝ)) ^ 2 - ((r + 1 : ℕ) : ℝ) / (c : ℝ) + 1 / 6)) =
        ∑ r ∈ range (c - 1),
          ((((r : ℝ) + 1) / (c : ℝ)) ^ 2 - (((r : ℝ) + 1) / (c : ℝ)) + 1 / 6) := by
      simp
    linarith
  let βr : ℕ → ℝ := fun r ↦ Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))
  have hB1_β : (∑ r ∈ range (c - 1), (βr r - 1 / 2)) = 0 :=
    (sum_congr rfl fun r hr ↦ by dsimp [βr]; rw [← hφ_eq r hr]).trans
      ((Finset.sum_bij (fun r _ ↦ (φ r : ℕ)) hφ_bij.1 hφ_bij.2.1
        (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := hφ_bij.2.2 hb; exact ⟨a, ha, rfl⟩)
        (fun _ _ ↦ rfl)).trans hB1_α)
  have hB2_β : (∑ r ∈ range (c - 1), (βr r ^ 2 - βr r + 1 / 6)) = 1 / (6 * (c : ℝ)) - 1 / 6 :=
    (sum_congr rfl fun r hr ↦ by dsimp [βr]; rw [← hφ_eq r hr]).trans
      ((Finset.sum_bij (fun r _ ↦ (φ r : ℕ)) hφ_bij.1 hφ_bij.2.1
        (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := hφ_bij.2.2 hb; exact ⟨a, ha, rfl⟩)
        (fun _ _ ↦ rfl)).trans hB2_α)
  have hded_sum : (∑ r ∈ range (c - 1), ((((r : ℝ) + 1) / (c : ℝ)) - 1 / 2) * (βr r - 1 / 2)) =
      (GaussSum.dedekindSum (-d) (c : ℤ) : ℝ) := by
    have hpb0 : Rat.periodicBernoulli 1 0 = 0 := by rw [Rat.periodicBernoulli_one]; simp
    rw [GaussSum.dedekindSum_def, Int.natAbs_natCast, sum_range_shift_zero hc, Rat.cast_add,
      Rat.cast_sum]; simp only [Nat.cast_zero, zero_div, mul_zero, hpb0, Rat.cast_zero, zero_add]
    refine sum_congr rfl fun r hr ↦ ?_; have hr_lt := mem_range.mp hr; have hφ_r := hφ_eq r hr
    have hcQ : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
    have hfrQ : Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)) = ((φ r : ℚ) + 1) / (c : ℚ) := by
      have hQ : Int.fract (((-d : ℤ) : ℚ) * ((r + 1 : ℕ) : ℚ) / (c : ℚ)) =
          ((φ r : ℚ) + 1) / (c : ℚ) := by
        apply Rat.cast_injective (α := ℝ); rw [Rat.cast_fract]; push_cast; exact hφ_r.symm
      convert congrArg (Rat.cast : ℚ → ℝ) hQ using 1
      · rw [Rat.cast_fract]; push_cast; rfl
      · push_cast; rfl
    have hφ_lt : φ r < c - 1 := mem_range.mp (hφ_bij.1 hr)
    have hpb : ∀ {q : ℚ}, 0 < q → q < 1 → (Rat.periodicBernoulli 1 q : ℝ) = (q : ℝ) - 1 / 2 := by
      intro q hq0 hq1; rw [Rat.periodicBernoulli_one, Int.fract_eq_self.mpr ⟨hq0.le, hq1⟩,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq0.ne')]; push_cast; ring
    have h1 : (Rat.periodicBernoulli 1 (((r + 1 : ℕ) : ℚ) / (c : ℚ)) : ℝ) =
        ((r : ℝ) + 1) / (c : ℝ) - 1 / 2 := by
      rw [hpb (div_pos (Nat.cast_pos.mpr (Nat.succ_pos r)) hcQ)
        (by rw [div_lt_one hcQ]; exact_mod_cast (by omega : r + 1 < c))]
      push_cast; ring
    have h2 : (Rat.periodicBernoulli 1 ((-d : ℚ) * ((r + 1 : ℕ) : ℚ) / (c : ℚ)) : ℝ) =
        Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)) - 1 / 2 := by
      have harg : ((-d : ℤ) : ℚ) * ((r + 1 : ℕ) : ℚ) / (c : ℚ) =
          (-d : ℚ) * ((r + 1 : ℕ) : ℚ) / (c : ℚ) := by push_cast; ring
      have hq : Int.fract ((-d : ℚ) * ((r + 1 : ℕ) : ℚ) / (c : ℚ)) =
          ((φ r : ℚ) + 1) / (c : ℚ) := by
        apply Rat.cast_injective (α := ℝ); rw [Rat.cast_fract]; push_cast; exact hφ_r.symm
      rw [Rat.periodicBernoulli_one, hq,
        ite_eq_right_iff.mpr (fun h ↦ by
          have : 0 < ((φ r : ℚ) + 1) / (c : ℚ) := by positivity
          exact absurd h this.ne'),
        Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        Rat.cast_natCast, hφ_r]
      norm_num
    dsimp [βr]; rw [Rat.cast_mul, h1, h2]
  have hB2_βx : (∑ r ∈ range (c - 1),
    (((βr r : ℂ) + (x : ℂ)) ^ 2 - ((βr r : ℂ) + (x : ℂ)) + 1 / 6)) =
      ((1 / (6 * (c : ℝ)) - 1 / 6 : ℝ) : ℂ) + ((c : ℂ) - 1) * (x : ℂ) ^ 2 := by
    have hrew : (∑ r ∈ range (c - 1),
      (((βr r : ℂ) + (x : ℂ)) ^ 2 - ((βr r : ℂ) + (x : ℂ)) + 1 / 6)) =
        (((∑ r ∈ range (c - 1), (βr r ^ 2 - βr r + 1 / 6)) : ℝ) : ℂ) +
          2 * (x : ℂ) * (((∑ r ∈ range (c - 1), (βr r - 1 / 2)) : ℝ) : ℂ) +
          (∑ _r ∈ range (c - 1), (x : ℂ) ^ 2) := by
      simp only [Complex.ofReal_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      push_cast; ring
    rw [hrew, hB2_β, hB1_β, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ c),
      Nat.cast_one]
    push_cast; ring
  simp_rw [isekiGenG0_def, aeval_bernoulli_one, aeval_bernoulli_two]
  change (∑ r ∈ range (c - 1), ((Real.pi : ℂ) / v * (((βr r : ℂ) + (x : ℂ)) ^ 2 -
      ((βr r : ℂ) + (x : ℂ)) + 1 / 6) -
    (Real.pi : ℂ) * v * (((((r : ℝ) + 1) / (c : ℝ) : ℝ) : ℂ) ^ 2 -
      ((((r : ℝ) + 1) / (c : ℝ) : ℝ) : ℂ) + 1 / 6) +
    2 * Real.pi * Complex.I * (((((r : ℝ) + 1) / (c : ℝ) : ℝ) : ℂ) - 1 / 2) *
      (((βr r : ℂ) + (x : ℂ)) - 1 / 2))) = _
  have hprod_sum : (∑ r ∈ range (c - 1),
      (((((r : ℝ) + 1) / (c : ℝ) : ℝ) : ℂ) - 1 / 2) * (((βr r : ℂ) + (x : ℂ)) - 1 / 2)) =
      (GaussSum.dedekindSum (-d) (c : ℤ) : ℂ) := by
    have hrew : (∑ r ∈ range (c - 1),
        (((((r : ℝ) + 1) / (c : ℝ) : ℝ) : ℂ) - 1 / 2) * (((βr r : ℂ) + (x : ℂ)) - 1 / 2)) =
        (((∑ r ∈ range (c - 1), ((((r : ℝ) + 1) / (c : ℝ)) - 1 / 2) * (βr r - 1 / 2)) : ℝ) : ℂ) +
          (x : ℂ) * (((∑ r ∈ range (c - 1), ((((r : ℝ) + 1) / (c : ℝ)) - 1 / 2)) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      push_cast; ring
    rw [hrew, hded_sum, hB1_α]; push_cast; ring
  have hB2_αC : (∑ r ∈ range (c - 1),
      (((((r : ℝ) + 1) / (c : ℝ) : ℝ) : ℂ) ^ 2 - ((((r : ℝ) + 1) / (c : ℝ) : ℝ) : ℂ) + 1 / 6)) =
      ((1 / (6 * (c : ℝ)) - 1 / 6 : ℝ) : ℂ) := by
    have := congrArg (Complex.ofReal : ℝ → ℂ) hB2_α; push_cast at this ⊢; exact this
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [mul_assoc, ← Finset.mul_sum, hB2_βx, hB2_αC, hprod_sum]
  push_cast; simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### Strip Proof of Theorem 2 ($0 < z < 1/c$ for $c = \gamma_{1,0} > 0$, Eqs. 16–25) -/

/-- **Theorem 2** on the real open interval $0 < x < 1/c$ when $c = \gamma_{1,0} > 0$
(Me'meh–Saraeb, Section 3, Eqs. 16–25). -/
theorem thetaOne_eq_of_pos_of_mem_Ioo {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (τ : ℍ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / ((γ 1 0 : ℤ) : ℝ)) :
    jacobiThetaOne ((x : ℂ) / UpperHalfPlane.denom γ τ) (γ • τ) =
      thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * (x : ℂ) ^ 2 /
          UpperHalfPlane.denom γ τ) *
        jacobiThetaOne (x : ℂ) τ := by
  let a : ℤ := γ 0 0; let b : ℤ := γ 0 1; let c0 : ℕ := (γ 1 0).natAbs; let d : ℤ := γ 1 1
  have hc0_pos : 0 < c0 := Int.natAbs_pos.mpr hc.ne'
  have hc_eq : (γ 1 0 : ℤ) = (c0 : ℤ) := (Int.natAbs_of_nonneg hc.le).symm
  have hc0C : (c0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_pos.ne'
  have hc0R : (c0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_pos.ne'
  have hc0_ge1 : (1 : ℝ) ≤ (c0 : ℝ) := by exact_mod_cast hc0_pos
  have hx1_c0 : x < 1 / (c0 : ℝ) := by simpa [hc_eq] using hx1
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx1_c0 (div_le_one_of_le₀ hc0_ge1 (by positivity))
  have hdet : a * d - b * (c0 : ℤ) = 1 := by
    have := γ.det_coe; rw [Matrix.det_fin_two] at this; dsimp [a, b, d]; rw [← hc_eq]; exact this
  have had : a * d ≡ 1 [ZMOD (c0 : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-b, by linarith⟩
  let v : ℂ := -Complex.I * UpperHalfPlane.denom γ τ
  have hv_eq : v = -Complex.I * ((c0 : ℂ) * (τ : ℂ) + (d : ℂ)) := by
    change -Complex.I * ((((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ)) = _
    simp [hc_eq, d]
  have hv_re : 0 < v.re := by rw [hv_eq]; simp [mul_pos (Nat.cast_pos.mpr hc0_pos) τ.im_pos]
  have hv0 : v ≠ 0 := ne_zero_of_re_ne hv_re.ne'
  have hden_eq : UpperHalfPlane.denom γ τ = Complex.I * v := by
    dsimp [v]; linear_combination Complex.I_sq * UpperHalfPlane.denom γ τ
  have hden_ne : UpperHalfPlane.denom γ τ ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero Complex.I_ne_zero hv0
  have hτ_eq : -Complex.I * (τ : ℂ) = v / (c0 : ℂ) + Complex.I * (d : ℂ) / (c0 : ℂ) := by
    rw [hv_eq]; field_simp [hc0C]; ring
  have hv_inv : v⁻¹ = Complex.I / ((c0 : ℂ) * (τ : ℂ) + (d : ℂ)) := by
    rw [hv_eq, mul_inv, inv_neg, inv_I, neg_neg, div_eq_mul_inv]
  have hden_cd : (c0 : ℂ) * (τ : ℂ) + (d : ℂ) ≠ 0 := fun h ↦ hv0 (by rw [hv_eq, h, mul_zero])
  have hγτ_eq : -Complex.I * ((γ • τ : ℍ) : ℂ) =
      v⁻¹ / (c0 : ℂ) + Complex.I * ((-a : ℤ) : ℂ) / (c0 : ℂ) := by
    have hact : ((γ • τ : ℍ) : ℂ) =
        ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((c0 : ℂ) * (τ : ℂ) + (d : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [a, b, d, hc_eq]
    rw [hact, hv_inv]; push_cast
    rw [← add_div, eq_div_iff hc0C, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hden_cd,
      add_mul, div_mul_cancel₀ _ hden_cd]
    linear_combination Complex.I * (by exact_mod_cast hdet : (a : ℂ) * d - b * c0 = 1)
  let wτ : ℂ := -Complex.I * (τ : ℂ)
  have hwτ : 0 < wτ.re := by simp [wτ, τ.im_pos]
  let wγτ : ℂ := -Complex.I * ((γ • τ : ℍ) : ℂ)
  have hwγτ : 0 < wγτ.re := by
    change 0 < (-Complex.I * ((γ • τ : ℍ) : ℂ)).re
    simpa using UpperHalfPlane.im_pos (γ • τ)
  have hwγ_eq : wγτ = v⁻¹ / (c0 : ℂ) + Complex.I * ((-a : ℤ) : ℂ) / (c0 : ℂ) := hγτ_eq
  -- Express `jacobiThetaOne (x : ℂ) τ` via exponential of logarithm series
  have hlogR1 : Summable fun n : ℕ ↦
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) := by
    refine (summable_log_exp_shift (γ := x) zero_lt_one hwτ).congr fun n ↦ ?_
    simp only [e2pi_def, Complex.ofReal_one, wτ]; congr 3; congr 1; ring
  have hlogR2_tail : Summable fun n : ℕ ↦
      Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (τ : ℂ))) := by
    refine (summable_log_exp_shift (γ := -x) zero_lt_one hwτ).congr fun n ↦ ?_
    simp only [e2pi_def, Complex.ofReal_neg, Complex.ofReal_one, Nat.cast_add, Nat.cast_one, wτ]
    congr 3
    · congr 1; ring
    · congr 1; ring
  have hlogR2 : Summable fun n : ℕ ↦
      Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) :=
    (summable_nat_add_iff 1).mp hlogR2_tail
  have hslitR1 : ∀ n : ℕ, 1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) *
          (τ : ℂ)) ∈ Complex.slitPlane := fun n ↦ by
    have := slitPlane_one_sub_e2pi_exp_shift zero_lt_one x hwτ n
    simp only [e2pi_def, Complex.ofReal_one, wτ, ← Complex.exp_add] at this ⊢
    convert this using 3; ring
  have hslitR2 : ∀ n : ℕ, 1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) ∈ Complex.slitPlane := by
    rintro (_ | n)
    · simpa [e2pi_def] using one_sub_e2pi_neg_mem_slitPlane hx0 hx_lt1
    · have := slitPlane_one_sub_e2pi_exp_shift zero_lt_one (-x) hwτ n
      simp only [e2pi_def, Complex.ofReal_neg, Complex.ofReal_one, Nat.cast_add, Nat.cast_one,
        wτ, ← Complex.exp_add] at this ⊢
      convert this using 3; ring
  -- Express `jacobiThetaOne ((x : ℂ) / denom γ τ) (γ • τ)` via exponential of logarithm series
  have hx_den_eq : (x : ℂ) / UpperHalfPlane.denom γ τ = -Complex.I * (x : ℂ) / v := by
    rw [hden_eq]; field_simp [Complex.I_ne_zero, hv0]; simp [Complex.I_sq]
  have hwγ_im : ((γ • τ : ℍ) : ℂ).im = v⁻¹.re / (c0 : ℝ) := by
    have h1 : ((γ • τ : ℍ) : ℂ) = Complex.I * wγτ := by
      dsimp [wγτ]; ring_nf; simp [Complex.I_sq]
    rw [h1, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, hwγ_eq]
    have hre1 : (v⁻¹ / ((c0 : ℕ) : ℂ)).re = v⁻¹.re / (c0 : ℝ) := by
      rw [div_eq_mul_inv, show (((c0 : ℕ) : ℂ)⁻¹) = (((c0 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        mul_comm v⁻¹ _, Complex.re_ofReal_mul, inv_mul_eq_div]
    have hre2 : (Complex.I * ((-a : ℤ) : ℂ) / ((c0 : ℕ) : ℂ)).re = 0 := by
      rw [show Complex.I * ((-a : ℤ) : ℂ) / ((c0 : ℕ) : ℂ) =
        ((((-a : ℤ) : ℝ) / (c0 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.add_re, hre1, hre2, add_zero]
  have hL1_pair :
      Summable (fun n : ℕ ↦ Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * ((γ • τ : ℍ) : ℂ)))) ∧
      (∀ n : ℕ, 1 - Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * ((γ • τ : ℍ) : ℂ)) ∈
          Complex.slitPlane) := by
    have hv_inv_re : 0 < v⁻¹.re := inv_re_pos hv_re
    have hq0 : 0 ≤ Real.exp (-2 * Real.pi * (v⁻¹.re / (c0 : ℝ))) := Real.exp_nonneg _
    have hq1 : Real.exp (-2 * Real.pi * (v⁻¹.re / (c0 : ℝ))) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hpos : 0 < 2 * Real.pi * (v⁻¹.re / (c0 : ℝ)) :=
        mul_pos (mul_pos two_pos Real.pi_pos) (div_pos hv_inv_re (Nat.cast_pos.mpr hc0_pos))
      linarith
    have hr1 : Real.exp (-2 * Real.pi * ((1 / (c0 : ℝ) - x) * v⁻¹.re)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hpos : 0 < 2 * Real.pi * ((1 / (c0 : ℝ) - x) * v⁻¹.re) :=
        mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos (sub_pos.mpr hx1_c0) hv_inv_re)
      linarith
    refine summable_log_one_sub_and_slitPlane_of_norm_le (Real.exp_nonneg _) hr1 hq0 hq1 fun n ↦ ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre_x : (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)).re =
        2 * Real.pi * x * v⁻¹.re := by
      rw [hx_den_eq, show 2 * (Real.pi : ℂ) * Complex.I * (-Complex.I * (x : ℂ) / v) =
        ((2 * Real.pi * x : ℝ) : ℂ) * v⁻¹ by
          rw [div_eq_mul_inv]; ring_nf; simp only [Complex.I_sq]; push_cast; ring,
        Complex.re_ofReal_mul]
    have hre_n : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * ((γ • τ : ℍ) : ℂ)).re =
        -2 * Real.pi * ((n : ℝ) + 1) * (v⁻¹.re / (c0 : ℝ)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * ((γ • τ : ℍ) : ℂ) =
        ((2 * Real.pi * ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.I * ((γ • τ : ℍ) : ℂ)) by
          push_cast; ring,
        Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub]
      rw [← hwγ_im]; simp [mul_assoc]
    rw [hre_x, hre_n]
    exact le_of_eq (by ring)
  have hlogL1 := hL1_pair.1
  have hslitL1 := hL1_pair.2
  have hL2_pair :
      Summable (fun n : ℕ ↦ Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I *
          ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : ℍ) : ℂ)))) ∧
      (∀ n : ℕ, 1 - Complex.exp (-2 * Real.pi * Complex.I *
          ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : ℍ) : ℂ)) ∈
          Complex.slitPlane) := by
    have hv_inv_re : 0 < v⁻¹.re := inv_re_pos hv_re
    have hq0 : 0 ≤ Real.exp (-2 * Real.pi * (v⁻¹.re / (c0 : ℝ))) := Real.exp_nonneg _
    have hq1 : Real.exp (-2 * Real.pi * (v⁻¹.re / (c0 : ℝ))) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hpos : 0 < 2 * Real.pi * (v⁻¹.re / (c0 : ℝ)) :=
        mul_pos (mul_pos two_pos Real.pi_pos) (div_pos hv_inv_re (Nat.cast_pos.mpr hc0_pos))
      linarith
    have hr1 : Real.exp (-2 * Real.pi * (x * v⁻¹.re)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hpos : 0 < 2 * Real.pi * (x * v⁻¹.re) :=
        mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hx0 hv_inv_re)
      linarith
    refine summable_log_one_sub_and_slitPlane_of_norm_le (Real.exp_nonneg _) hr1 hq0 hq1 fun n ↦ ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre_x : (-2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)).re =
        -2 * Real.pi * x * v⁻¹.re := by
      rw [hx_den_eq, show -2 * (Real.pi : ℂ) * Complex.I * (-Complex.I * (x : ℂ) / v) =
        ((-2 * Real.pi * x : ℝ) : ℂ) * v⁻¹ by
          rw [div_eq_mul_inv]; ring_nf; simp only [Complex.I_sq]; push_cast; ring,
        Complex.re_ofReal_mul]
    have hre_n : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((γ • τ : ℍ) : ℂ)).re =
        -2 * Real.pi * (n : ℝ) * (v⁻¹.re / (c0 : ℝ)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((γ • τ : ℍ) : ℂ) =
        ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Complex.I * ((γ • τ : ℍ) : ℂ)) by
          push_cast; ring,
        Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub]
      rw [← hwγ_im]; simp [mul_assoc]
    rw [hre_x, hre_n]
    exact le_of_eq (by ring)
  have hlogL2 := hL2_pair.1
  have hslitL2 := hL2_pair.2
  -- Split RHS log sums modulo `c0`
  obtain ⟨φ, hφ_bij, hφ_eq1, hφ_eq2⟩ := residue_perm_mod_sub_one hc0_pos had
  let αr : ℕ → ℝ := fun r ↦ ((r : ℝ) + 1) / (c0 : ℝ)
  let βr : ℕ → ℝ := fun r ↦ Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ))
  have hR_split :
      (∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) +
      (∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) =
      (∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (-2 * Real.pi * ((k : ℂ) + 1) * v))) +
      (∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (-2 * Real.pi * (k : ℂ) * v))) -
      ∑ r ∈ range (c0 - 1), isekiGenLambda (αr r) (βr r) v (x : ℂ) := by
    rw [tsum_nat_split_mod hc0_pos hlogR1, tsum_nat_split_mod hc0_pos hlogR2,
      sum_range_shift_last hc0_pos, sum_range_shift_zero hc0_pos]
    have hR1_last : (∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((k * c0 + (c0 - 1) : ℕ) : ℂ) + 1) * (τ : ℂ)))) =
        ∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (-2 * Real.pi * ((k : ℂ) + 1) * v)) := by
      refine tsum_congr fun k ↦ ?_; congr 3
      have hcast : (((k * c0 + (c0 - 1) : ℕ) : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) * (c0 : ℂ) := by
        have : k * c0 + (c0 - 1) + 1 = (k + 1) * c0 := by
          rw [Nat.add_assoc, Nat.sub_add_cancel hc0_pos]; ring
        exact_mod_cast this
      rw [hcast, show 2 * (Real.pi : ℂ) * Complex.I * (((k + 1 : ℕ) : ℂ) * (c0 : ℂ)) * (τ : ℂ) =
        -2 * Real.pi * ((k : ℂ) + 1) * (-Complex.I * ((c0 : ℂ) * (τ : ℂ))) by push_cast; ring,
        show -Complex.I * ((c0 : ℂ) * (τ : ℂ)) = v + Complex.I * (d : ℂ) by rw [hv_eq]; ring,
        show -2 * (Real.pi : ℂ) * ((k : ℂ) + 1) * (v + Complex.I * (d : ℂ)) =
          -2 * Real.pi * ((k : ℂ) + 1) * v + (-(((k + 1 : ℕ) : ℤ) * d) : ℤ) *
            (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hR2_zero : (∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k * c0 + 0 : ℕ) : ℂ) * (τ : ℂ)))) =
        ∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (-2 * Real.pi * (k : ℂ) * v)) := by
      refine tsum_congr fun k ↦ ?_; congr 3
      rw [Nat.add_zero, Nat.cast_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (c0 : ℂ)) * (τ : ℂ) =
          -2 * Real.pi * (k : ℂ) * (-Complex.I * ((c0 : ℂ) * (τ : ℂ))) by ring,
        show -Complex.I * ((c0 : ℂ) * (τ : ℂ)) = v + Complex.I * (d : ℂ) by rw [hv_eq]; ring,
        show -2 * (Real.pi : ℂ) * (k : ℂ) * (v + Complex.I * (d : ℂ)) =
          -2 * Real.pi * (k : ℂ) * v + (-((k : ℤ) * d) : ℤ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hR2_refl : (∑ r ∈ range (c0 - 1), ∑' k : ℕ,
        Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k * c0 + (r + 1) : ℕ) : ℂ) * (τ : ℂ)))) =
        ∑ r ∈ range (c0 - 1), ∑' k : ℕ,
          Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((k * c0 + (c0 - 1 - r) : ℕ) : ℂ) * (τ : ℂ))) := by
      refine Finset.sum_bij (fun r _ ↦ c0 - 1 - 1 - r) (fun r hr ↦ ?_) (fun r1 hr1 r2 hr2 h ↦ ?_)
        (fun b hb ↦ ⟨c0 - 1 - 1 - b, ?_, ?_⟩) (fun r hr ↦ ?_)
      · rw [mem_range] at hr ⊢; omega
      · rw [mem_range] at hr1 hr2; omega
      · rw [mem_range] at hb ⊢; omega
      · rw [mem_range] at hb; omega
      · rw [mem_range] at hr
        have hidx : c0 - 1 - (c0 - 1 - 1 - r) = r + 1 := by omega
        simp only [hidx]
    rw [hR1_last, hR2_zero, hR2_refl, add_add_add_comm, ← Finset.sum_add_distrib]
    have hpair : (∑ r ∈ range (c0 - 1),
        ((∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((k * c0 + r : ℕ) : ℂ) + 1) * (τ : ℂ)))) +
          (∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((k * c0 + (c0 - 1 - r) : ℕ) : ℂ) *
                (τ : ℂ)))))) =
        -∑ r ∈ range (c0 - 1), isekiGenLambda (αr r) (βr r) v (x : ℂ) := by
      rw [← Finset.sum_neg_distrib]; refine sum_congr rfl fun r hr ↦ ?_
      have hr_lt := mem_range.mp hr
      have hα_pos : 0 < αr r := by dsimp [αr]; positivity
      have hα_lt : αr r < 1 := by
        dsimp [αr]; rw [div_lt_one (Nat.cast_pos.mpr hc0_pos)]
        exact_mod_cast (by omega : r + 1 < c0)
      have hs1 := summable_log_exp_shift (γ := βr r + x) hα_pos hv_re
      have hs2 := summable_log_exp_shift (γ := -(βr r + x)) (sub_pos.mpr hα_lt) hv_re
      have hτ1 : (c0 : ℂ) * (τ : ℂ) = Complex.I * v - (d : ℂ) := by
        rw [hv_eq]; ring_nf; simp only [Complex.I_sq]; ring
      have h1 : (∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k * c0 + r : ℕ) : ℂ) + 1) * (τ : ℂ)))) =
          ∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (-2 * Real.pi * (((k : ℂ) + (αr r : ℝ)) * v -
              Complex.I * (βr r : ℝ)))) := by
        refine tsum_congr fun k ↦ ?_; congr 3
        have hfl : -(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ) =
            βr r + (⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) :=
          (Int.fract_add_floor _).symm
        have hcast : (((k * c0 + r : ℕ) : ℂ) + 1) = (k : ℂ) * (c0 : ℂ) + ((r : ℂ) + 1) := by
          push_cast; ring
        have hmul1 : 2 * Real.pi * Complex.I * (((k * c0 + r : ℕ) : ℂ) + 1) * (τ : ℂ) =
            2 * Real.pi * Complex.I * (k : ℂ) * ((c0 : ℂ) * (τ : ℂ)) +
              2 * Real.pi * Complex.I * (((r : ℂ) + 1) / (c0 : ℂ)) * ((c0 : ℂ) * (τ : ℂ)) := by
          rw [hcast]; field_simp [hc0C]
        rw [hmul1, hτ1]
        have hflC : -((d : ℂ) * (((r : ℂ) + 1) / (c0 : ℂ))) =
            (βr r : ℂ) + ((⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hfl; push_cast at this; linear_combination this
        dsimp [αr]; push_cast
        have hlin : (2 * Real.pi * Complex.I * (k : ℂ) * (Complex.I * v - (d : ℂ)) +
              2 * Real.pi * Complex.I * (((r : ℂ) + 1) / (c0 : ℂ)) * (Complex.I * v - (d : ℂ))) =
            -2 * Real.pi * ((k : ℂ) + (((r : ℂ) + 1) / (c0 : ℂ))) * v +
              2 * Real.pi * Complex.I * (-((d : ℂ) * (((r : ℂ) + 1) / (c0 : ℂ)))) -
              2 * Real.pi * Complex.I * ((k : ℂ) * (d : ℂ)) := by
          ring_nf; simp only [Complex.I_sq]; ring
        rw [hlin, hflC]
        rw [show (-2 * (Real.pi : ℂ) * ((k : ℂ) + (((r : ℂ) + 1) / (c0 : ℂ))) * v +
            2 * Real.pi * Complex.I *
              ((βr r : ℂ) + ((⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ)) -
            2 * Real.pi * Complex.I * ((k : ℂ) * (d : ℂ))) =
            (-2 * Real.pi * (((k : ℂ) + (((r : ℂ) + 1) / (c0 : ℂ))) * v -
              Complex.I * (βr r : ℂ))) +
              ((⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋ - (k : ℤ) * d : ℤ) : ℤ) *
                (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have h2 : (∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k * c0 + (c0 - 1 - r) : ℕ) : ℂ) * (τ : ℂ)))) =
          ∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (-2 * Real.pi * (((k : ℂ) + 1 - (αr r : ℝ)) * v +
              Complex.I * (βr r : ℝ)))) := by
        refine tsum_congr fun k ↦ ?_; congr 3
        have hfl : -(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ) =
            βr r + (⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) :=
          (Int.fract_add_floor _).symm
        have hcast : ((k * c0 + (c0 - 1 - r) : ℕ) : ℂ) =
            ((k + 1 : ℕ) : ℂ) * (c0 : ℂ) - ((r : ℂ) + 1) := by
          have : k * c0 + (c0 - 1 - r) + (r + 1) = (k + 1) * c0 := by
            calc k * c0 + (c0 - 1 - r) + (r + 1) = k * c0 + c0 := by omega
              _ = (k + 1) * c0 := by ring
          have hC : ((k * c0 + (c0 - 1 - r) : ℕ) : ℂ) + ((r : ℂ) + 1) =
              ((k + 1 : ℕ) : ℂ) * (c0 : ℂ) := by exact_mod_cast this
          linear_combination hC
        have hmul2 : 2 * Real.pi * Complex.I * ((k * c0 + (c0 - 1 - r) : ℕ) : ℂ) * (τ : ℂ) =
            2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * ((c0 : ℂ) * (τ : ℂ)) -
              2 * Real.pi * Complex.I * (((r : ℂ) + 1) / (c0 : ℂ)) * ((c0 : ℂ) * (τ : ℂ)) := by
          rw [hcast]; field_simp [hc0C]
        rw [hmul2, hτ1]
        have hflC : (d : ℂ) * (((r : ℂ) + 1) / (c0 : ℂ)) =
            -(βr r : ℂ) - ((⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hfl; push_cast at this; linear_combination -this
        dsimp [αr]; push_cast
        have hlin : (2 * Real.pi * Complex.I * ((k : ℂ) + 1) * (Complex.I * v - (d : ℂ)) -
              2 * Real.pi * Complex.I * (((r : ℂ) + 1) / (c0 : ℂ)) * (Complex.I * v - (d : ℂ))) =
            -2 * Real.pi * ((k : ℂ) + 1 - (((r : ℂ) + 1) / (c0 : ℂ))) * v +
              2 * Real.pi * Complex.I * ((d : ℂ) * (((r : ℂ) + 1) / (c0 : ℂ))) -
              2 * Real.pi * Complex.I * (((k : ℂ) + 1) * (d : ℂ)) := by
          ring_nf; simp only [Complex.I_sq]; ring
        rw [hlin, hflC]
        rw [show (-2 * (Real.pi : ℂ) * ((k : ℂ) + 1 - (((r : ℂ) + 1) / (c0 : ℂ))) * v +
            2 * Real.pi * Complex.I *
              (-(βr r : ℂ) - ((⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ)) -
            2 * Real.pi * Complex.I * (((k : ℂ) + 1) * (d : ℂ))) =
            (-2 * Real.pi * (((k : ℂ) + 1 - (((r : ℂ) + 1) / (c0 : ℂ))) * v +
              Complex.I * (βr r : ℂ))) +
              ((-(⌊-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ)⌋) - ((k : ℤ) + 1) * d : ℤ) : ℤ) *
                (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1, h2]
      have hs1' : Summable fun k : ℕ ↦
          Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (-2 * Real.pi * (((k : ℂ) + (αr r : ℝ)) * v -
              Complex.I * (βr r : ℝ)))) := by
        refine hs1.congr fun k ↦ ?_; congr 2; rw [exp_term_left_eq]
        simp only [e2pi_def, Complex.ofReal_add]
      have hs2' : Summable fun k : ℕ ↦
          Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (-2 * Real.pi * (((k : ℂ) + 1 - (αr r : ℝ)) * v +
              Complex.I * (βr r : ℝ)))) := by
        refine hs2.congr fun k ↦ ?_; congr 2; rw [exp_term_right_eq]
        simp only [e2pi_def, Complex.ofReal_neg, Complex.ofReal_add]
        congr 2; push_cast; ring
      rw [isekiGenLambda_def, ← hs1'.tsum_add hs2', neg_neg]
    rw [hpair]; ring
  -- Split LHS log sums modulo `c0`
  have hL_split :
      (∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * ((γ • τ : ℍ) : ℂ)))) +
      (∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I *
          ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : ℍ) : ℂ)))) =
      (∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * (x : ℂ) / v) *
        Complex.exp (-2 * Real.pi * ((k : ℂ) + 1) / v))) +
      (∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * (x : ℂ) / v) *
        Complex.exp (-2 * Real.pi * (k : ℂ) / v))) -
      ∑ r ∈ range (c0 - 1), isekiGenLambda (1 - βr r) (αr r) v⁻¹ (-Complex.I * (x : ℂ) / v) := by
    rw [tsum_nat_split_mod hc0_pos hlogL1, tsum_nat_split_mod hc0_pos hlogL2,
      sum_range_shift_last hc0_pos, sum_range_shift_zero hc0_pos]
    have hL1_last : (∑' k : ℕ, Complex.log (1 -
        Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k * c0 + (c0 - 1) : ℕ) : ℂ) + 1) *
            ((γ • τ : ℍ) : ℂ)))) =
        ∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * (x : ℂ) / v) *
          Complex.exp (-2 * Real.pi * ((k : ℂ) + 1) / v)) := by
      refine tsum_congr fun k ↦ ?_; congr 3
      · rw [hx_den_eq]; apply cexp_eq_of_eq
        field_simp [hv0]; ring_nf; simp only [Complex.I_sq]; ring
      · have hcast : (((k * c0 + (c0 - 1) : ℕ) : ℂ) + 1) = ((k : ℂ) + 1) * (c0 : ℂ) := by
          have : k * c0 + (c0 - 1) + 1 = (k + 1) * c0 := by
            rw [Nat.add_assoc, Nat.sub_add_cancel hc0_pos]; ring
          exact_mod_cast this
        have hw_c0 : (c0 : ℂ) * wγτ = v⁻¹ + Complex.I * ((-a : ℤ) : ℂ) := by
          rw [hwγ_eq, ← add_div, mul_div_cancel₀ _ hc0C]
        rw [hcast,
          show 2 * (Real.pi : ℂ) * Complex.I * (((k : ℂ) + 1) * (c0 : ℂ)) *
              ((γ • τ : ℍ) : ℂ) =
            -2 * Real.pi * ((k : ℂ) + 1) * ((c0 : ℂ) * wγτ) by dsimp [wγτ]; ring,
          hw_c0,
          show -2 * (Real.pi : ℂ) * ((k : ℂ) + 1) * (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ)) =
            -2 * Real.pi * ((k : ℂ) + 1) / v + (-(((k + 1 : ℕ) : ℤ) * (-a)) : ℤ) *
              (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hL2_zero : (∑' k : ℕ, Complex.log (1 -
        Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k * c0 + 0 : ℕ) : ℂ) *
            ((γ • τ : ℍ) : ℂ)))) =
        ∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * (x : ℂ) / v) *
          Complex.exp (-2 * Real.pi * (k : ℂ) / v)) := by
      refine tsum_congr fun k ↦ ?_; congr 3
      · rw [hx_den_eq]; apply cexp_eq_of_eq
        field_simp [hv0]; ring_nf; simp only [Complex.I_sq]; ring
      · have hw_c0 : (c0 : ℂ) * wγτ = v⁻¹ + Complex.I * ((-a : ℤ) : ℂ) := by
          rw [hwγ_eq, ← add_div, mul_div_cancel₀ _ hc0C]
        rw [Nat.add_zero, Nat.cast_mul,
          show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (c0 : ℂ)) * ((γ • τ : ℍ) : ℂ) =
            -2 * Real.pi * (k : ℂ) * ((c0 : ℂ) * wγτ) by dsimp [wγτ]; ring,
          hw_c0,
          show -2 * (Real.pi : ℂ) * (k : ℂ) * (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ)) =
            -2 * Real.pi * (k : ℂ) / v + (-((k : ℤ) * (-a)) : ℤ) *
              (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hL1_refl : (∑ r ∈ range (c0 - 1), ∑' k : ℕ,
        Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k * c0 + r : ℕ) : ℂ) + 1) *
            ((γ • τ : ℍ) : ℂ)))) =
        ∑ r ∈ range (c0 - 1), ∑' k : ℕ,
          Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I *
              ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((k * c0 + (c0 - 1 - 1 - r) : ℕ) : ℂ) + 1) * ((γ • τ : ℍ) : ℂ))) := by
      refine Finset.sum_bij (fun r _ ↦ c0 - 1 - 1 - r) (fun r hr ↦ ?_) (fun r1 hr1 r2 hr2 h ↦ ?_)
        (fun b hb ↦ ⟨c0 - 1 - 1 - b, ?_, ?_⟩) (fun r hr ↦ ?_)
      · rw [mem_range] at hr ⊢; omega
      · rw [mem_range] at hr1 hr2; omega
      · rw [mem_range] at hb ⊢; omega
      · rw [mem_range] at hb; omega
      · rw [mem_range] at hr
        have hidx : c0 - 1 - 1 - (c0 - 1 - 1 - r) = r := by omega
        simp only [hidx]
    rw [hL1_last, hL2_zero, hL1_refl, add_add_add_comm, ← Finset.sum_add_distrib]
    have hbij_sum : (∑ j ∈ range (c0 - 1),
        ((∑' k : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((k * c0 + (c0 - 1 - 1 - j) : ℕ) : ℂ) + 1) * ((γ • τ : ℍ) : ℂ)))) +
          (∑' k : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I *
              ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((k * c0 + (j + 1) : ℕ) : ℂ) *
              ((γ • τ : ℍ) : ℂ)))))) =
        -∑ r ∈ range (c0 - 1), isekiGenLambda (1 - βr r) (αr r) v⁻¹ (-Complex.I * (x : ℂ) / v) := by
      rw [← Finset.sum_bij (fun r _ ↦ φ r) hφ_bij.1 hφ_bij.2.1
        (fun b hb ↦ by obtain ⟨r, hr, rfl⟩ := hφ_bij.2.2 hb; exact ⟨r, hr, rfl⟩)
        (fun _ _ ↦ rfl), ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun r hr ↦ ?_
      have hr_lt := mem_range.mp hr
      have hφ_lt : φ r < c0 - 1 := mem_range.mp (hφ_bij.1 hr)
      have hβ_eq : βr r = ((φ r : ℝ) + 1) / (c0 : ℝ) := (hφ_eq1 r hr).symm
      have hβ_pos : 0 < βr r := by
        rw [hβ_eq]; exact div_pos (by positivity) (Nat.cast_pos.mpr hc0_pos)
      have hβ_lt : βr r < 1 := by
        rw [hβ_eq, div_lt_one (Nat.cast_pos.mpr hc0_pos)]; exact_mod_cast (by omega : φ r + 1 < c0)
      have hβx_pos : 0 < βr r + x := add_pos hβ_pos hx0
      have hβx_lt : βr r + x < 1 := by
        have h1 : βr r ≤ 1 - 1 / (c0 : ℝ) := by
          rw [hβ_eq, le_sub_iff_add_le, ← add_div, div_le_one (Nat.cast_pos.mpr hc0_pos)]
          exact_mod_cast (by omega : φ r + 1 + 1 ≤ c0)
        linarith
      have hwγ : (c0 : ℂ) * wγτ = v⁻¹ + Complex.I * ((-a : ℤ) : ℂ) := by
        rw [hwγ_eq, ← add_div, mul_div_cancel₀ _ hc0C]
      let γ' : ℝ := Int.fract (-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ))
      have hγ'_eq : γ' = 1 - αr r := hφ_eq2 r hr
      have hfl : -((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ) =
          γ' + (⌊-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) :=
        (Int.fract_add_floor _).symm
      have hs1 := summable_log_exp_shift (γ := αr r) (sub_pos.mpr hβx_lt) (inv_re_pos hv_re)
      have hs2 := summable_log_exp_shift (γ := -αr r) hβx_pos (inv_re_pos hv_re)
      have h1 : (∑' k : ℕ, Complex.log (1 -
          Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((k * c0 + (c0 - 1 - 1 - φ r) : ℕ) : ℂ) + 1) * ((γ • τ : ℍ) : ℂ)))) =
          ∑' k : ℕ, Complex.log (1 - e2pi (αr r : ℂ) *
            Complex.exp (-2 * Real.pi * ((k : ℂ) + (1 - (βr r + x) : ℝ)) * v⁻¹)) := by
        refine tsum_congr fun k ↦ ?_; congr 2
        rw [hx_den_eq, ← Complex.exp_add]; simp only [e2pi_def, ← Complex.exp_add]
        have hcast : (((k * c0 + (c0 - 1 - 1 - φ r) : ℕ) : ℂ) + 1) =
            ((k + 1 : ℕ) : ℂ) * (c0 : ℂ) - ((φ r : ℂ) + 1) := by
          have : k * c0 + (c0 - 1 - 1 - φ r) + 1 + (φ r + 1) = (k + 1) * c0 := by
            calc k * c0 + (c0 - 1 - 1 - φ r) + 1 + (φ r + 1) = k * c0 + c0 := by omega
              _ = (k + 1) * c0 := by ring
          have hC : (((k * c0 + (c0 - 1 - 1 - φ r) : ℕ) : ℂ) + 1) + ((φ r : ℂ) + 1) =
              ((k + 1 : ℕ) : ℂ) * (c0 : ℂ) := by exact_mod_cast this
          linear_combination hC
        have harg : 2 * Real.pi * Complex.I * (((k * c0 + (c0 - 1 - 1 - φ r) : ℕ) : ℂ) + 1) *
            ((γ • τ : ℍ) : ℂ) =
            -2 * Real.pi * (((k : ℂ) + 1) - (((φ r : ℂ) + 1) / (c0 : ℂ))) * ((c0 : ℂ) * wγτ) := by
          rw [hcast]; dsimp [wγτ]; push_cast; field_simp [hc0C]
        rw [harg, hwγ]
        have hflC : ((-a : ℤ) : ℂ) * (((φ r : ℂ) + 1) / (c0 : ℂ)) =
            -(1 - (αr r : ℂ)) - ((⌊-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hfl; rw [hγ'_eq] at this
          simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
            Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_sub,
            Complex.ofReal_intCast] at this
          linear_combination -this
        have hβC : (βr r : ℂ) = ((φ r : ℂ) + 1) / (c0 : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hβ_eq; push_cast at this; exact this
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add, hβC]
        have hlin : 2 * Real.pi * Complex.I * (-Complex.I * (x : ℂ) / v) +
            -2 * Real.pi * (((k : ℂ) + 1) - (((φ r : ℂ) + 1) / (c0 : ℂ))) *
              (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ)) =
            2 * Real.pi * Complex.I * (αr r : ℂ) +
              -2 * Real.pi * ((k : ℂ) + (1 - (((φ r : ℂ) + 1) / (c0 : ℂ) + (x : ℂ)))) * v⁻¹ +
              2 * Real.pi * Complex.I *
                (((-a : ℤ) : ℂ) * (((φ r : ℂ) + 1) / (c0 : ℂ)) + (1 - (αr r : ℂ)) - 1) -
              2 * Real.pi * Complex.I * (((k : ℂ) + 1) * ((-a : ℤ) : ℂ)) := by
          rw [div_eq_mul_inv]
          calc 2 * (Real.pi : ℂ) * Complex.I * (-Complex.I * (x : ℂ) * v⁻¹) +
              -2 * Real.pi * (((k : ℂ) + 1) - (((φ r : ℂ) + 1) / (c0 : ℂ))) *
                (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ))
              = -(2 * (Real.pi : ℂ) * Complex.I ^ 2 * (x : ℂ) * v⁻¹) +
                  -2 * Real.pi * (((k : ℂ) + 1) - (((φ r : ℂ) + 1) / (c0 : ℂ))) *
                    (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ)) := by ring
            _ = _ := by rw [Complex.I_sq]; ring
        rw [hlin, hflC]
        rw [show (2 * (Real.pi : ℂ) * Complex.I * (αr r : ℂ) +
            -2 * Real.pi * ((k : ℂ) + (1 - (((φ r : ℂ) + 1) / (c0 : ℂ) + (x : ℂ)))) * v⁻¹ +
            2 * Real.pi * Complex.I *
              (-(1 - (αr r : ℂ)) -
                ((⌊-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ) +
                (1 - (αr r : ℂ)) - 1) -
            2 * Real.pi * Complex.I * (((k : ℂ) + 1) * ((-a : ℤ) : ℂ))) =
            (2 * Real.pi * Complex.I * (αr r : ℂ) +
              -2 * Real.pi * ((k : ℂ) + (1 - (((φ r : ℂ) + 1) / (c0 : ℂ) + (x : ℂ)))) * v⁻¹) +
              ((-(⌊-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ)⌋) - 1 -
                ((k : ℤ) + 1) * (-a) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have h2 : (∑' k : ℕ, Complex.log (1 -
          Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((k * c0 + (φ r + 1) : ℕ) : ℂ) *
              ((γ • τ : ℍ) : ℂ)))) =
          ∑' k : ℕ, Complex.log (1 - e2pi (-(αr r : ℂ)) *
            Complex.exp (-2 * Real.pi * ((k : ℂ) + (βr r + x : ℝ)) * v⁻¹)) := by
        refine tsum_congr fun k ↦ ?_; congr 2
        rw [hx_den_eq, ← Complex.exp_add]; simp only [e2pi_def, ← Complex.exp_add]
        have hcast : ((k * c0 + (φ r + 1) : ℕ) : ℂ) = (k : ℂ) * (c0 : ℂ) + ((φ r : ℂ) + 1) := by
          push_cast; ring
        have harg : 2 * Real.pi * Complex.I * ((k * c0 + (φ r + 1) : ℕ) : ℂ) *
            ((γ • τ : ℍ) : ℂ) =
            -2 * Real.pi * ((k : ℂ) + (((φ r : ℂ) + 1) / (c0 : ℂ))) * ((c0 : ℂ) * wγτ) := by
          rw [hcast]; dsimp [wγτ]; field_simp [hc0C]
        rw [harg, hwγ]
        have hflC : -(((-a : ℤ) : ℂ) * (((φ r : ℂ) + 1) / (c0 : ℂ))) =
            (1 - (αr r : ℂ)) + ((⌊-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hfl; rw [hγ'_eq] at this
          simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
            Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_sub,
            Complex.ofReal_intCast] at this
          linear_combination this
        have hβC : (βr r : ℂ) = ((φ r : ℂ) + 1) / (c0 : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hβ_eq; push_cast at this; exact this
        rw [Complex.ofReal_add, hβC]
        have hlin : -2 * Real.pi * Complex.I * (-Complex.I * (x : ℂ) / v) +
            -2 * Real.pi * ((k : ℂ) + (((φ r : ℂ) + 1) / (c0 : ℂ))) *
              (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ)) =
            2 * Real.pi * Complex.I * -(αr r : ℂ) +
              -2 * Real.pi * ((k : ℂ) + (((φ r : ℂ) + 1) / (c0 : ℂ) + (x : ℂ))) * v⁻¹ +
              2 * Real.pi * Complex.I *
                (-(((-a : ℤ) : ℂ) * (((φ r : ℂ) + 1) / (c0 : ℂ))) - (1 - (αr r : ℂ)) + 1) -
              2 * Real.pi * Complex.I * ((k : ℂ) * ((-a : ℤ) : ℂ)) := by
          rw [div_eq_mul_inv]
          calc -2 * (Real.pi : ℂ) * Complex.I * (-Complex.I * (x : ℂ) * v⁻¹) +
              -2 * Real.pi * ((k : ℂ) + (((φ r : ℂ) + 1) / (c0 : ℂ))) *
                (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I ^ 2 * (x : ℂ) * v⁻¹ +
                  -2 * Real.pi * ((k : ℂ) + (((φ r : ℂ) + 1) / (c0 : ℂ))) *
                    (v⁻¹ + Complex.I * ((-a : ℤ) : ℂ)) := by ring
            _ = _ := by rw [Complex.I_sq]; ring
        rw [hlin, hflC]
        rw [show (2 * (Real.pi : ℂ) * Complex.I * -(αr r : ℂ) +
            -2 * Real.pi * ((k : ℂ) + (((φ r : ℂ) + 1) / (c0 : ℂ) + (x : ℂ))) * v⁻¹ +
            2 * Real.pi * Complex.I *
              ((1 - (αr r : ℂ)) +
                ((⌊-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ)⌋ : ℤ) : ℂ) -
                (1 - (αr r : ℂ)) + 1) -
            2 * Real.pi * Complex.I * ((k : ℂ) * ((-a : ℤ) : ℂ))) =
            (2 * Real.pi * Complex.I * -(αr r : ℂ) +
              -2 * Real.pi * ((k : ℂ) + (((φ r : ℂ) + 1) / (c0 : ℂ) + (x : ℂ))) * v⁻¹) +
              ((⌊-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c0 : ℝ)⌋ + 1 -
                (k : ℤ) * (-a) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1, h2]
      have hs1' : Summable fun k : ℕ ↦ Complex.log (1 - e2pi (αr r : ℂ) *
          Complex.exp (-2 * Real.pi * ((k : ℂ) + (1 - (βr r + x) : ℝ)) * v⁻¹)) := by
        simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_sub,
          Complex.ofReal_one] using hs1
      have hs2' : Summable fun k : ℕ ↦ Complex.log (1 - e2pi (-(αr r : ℂ)) *
          Complex.exp (-2 * Real.pi * ((k : ℂ) + (βr r + x : ℝ)) * v⁻¹)) := by
        simpa only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast] using hs2
      have hlam : isekiGenLambda (1 - βr r) (αr r) v⁻¹ (-Complex.I * (x : ℂ) / v) =
          -((∑' k : ℕ, Complex.log (1 - e2pi (αr r : ℂ) *
              Complex.exp (-2 * Real.pi * ((k : ℂ) + (1 - (βr r + x) : ℝ)) * v⁻¹))) +
            (∑' k : ℕ, Complex.log (1 - e2pi (-(αr r : ℂ)) *
              Complex.exp (-2 * Real.pi * ((k : ℂ) + (βr r + x : ℝ)) * v⁻¹)))) := by
        rw [isekiGenLambda_def]; congr 1
        refine (tsum_congr fun k ↦ ?_).trans (hs1'.tsum_add hs2')
        congr 1
        · congr 2; exact exp_dual_left_eq (αr r) (βr r) x v k
        · congr 2; exact exp_dual_right_eq (αr r) (βr r) x v k
      rw [hlam, neg_neg]
    rw [hbij_sum]; ring
  -- Combine `theorem_1` over `range (c0 - 1)` with `isekiGenLambda_boundary_eq_20`
  have hsum_thm1 :
      (∑ r ∈ range (c0 - 1), isekiGenLambda (αr r) (βr r) v (x : ℂ)) -
      (∑ r ∈ range (c0 - 1), isekiGenLambda (1 - βr r) (αr r) v⁻¹ (-Complex.I * (x : ℂ) / v)) =
      ∑ r ∈ range (c0 - 1), isekiGenG0 (αr r) (βr r) v (x : ℂ) := by
    rw [← Finset.sum_sub_distrib]; refine sum_congr rfl fun r hr ↦ ?_
    have hr_lt := mem_range.mp hr
    have hφ_lt : φ r < c0 - 1 := mem_range.mp (hφ_bij.1 hr)
    have hβ_eq : βr r = ((φ r : ℝ) + 1) / (c0 : ℝ) := (hφ_eq1 r hr).symm
    have hβ_pos : 0 < βr r := by
      rw [hβ_eq]; exact div_pos (by positivity) (Nat.cast_pos.mpr hc0_pos)
    have hβx_lt : βr r + x < 1 := by
      have h1 : βr r ≤ 1 - 1 / (c0 : ℝ) := by
        rw [hβ_eq, le_sub_iff_add_le, ← add_div, div_le_one (Nat.cast_pos.mpr hc0_pos)]
        exact_mod_cast (by omega : φ r + 1 + 1 ≤ c0)
      linarith
    have hα_pos : 0 < αr r := div_pos (by positivity) (Nat.cast_pos.mpr hc0_pos)
    have hα_lt : αr r < 1 := by
      dsimp [αr]; rw [div_lt_one (Nat.cast_pos.mpr hc0_pos)]; exact_mod_cast (by omega : r + 1 < c0)
    rw [theorem_1 hα_pos hα_lt (add_pos hβ_pos hx0) hβx_lt hv_re, add_sub_cancel_left]
  have hbd20 := isekiGenLambda_boundary_eq_20 hx0 hx_lt1 hv_re
  have hg0_sum := sum_range_sub_one_g0 hc0_pos had v x
  let SL : ℂ :=
    (∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I *
        ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * ((γ • τ : ℍ) : ℂ)))) +
      (∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I *
          ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : ℍ) : ℂ))))
  let SR : ℂ :=
    (∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) +
      (∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))))
  let diffC : ℂ :=
    -(Real.pi : ℂ) / (6 * (c0 : ℂ)) * (v - v⁻¹) +
      2 * (Real.pi : ℂ) * Complex.I * (GaussSum.dedekindSum (-d) (c0 : ℤ) : ℂ) +
      (Real.pi : ℂ) * (c0 : ℂ) * (x : ℂ) ^ 2 / v -
      (Real.pi : ℂ) * (x : ℂ) / v -
      (Real.pi : ℂ) * Complex.I / 2 +
      (Real.pi : ℂ) * Complex.I * (x : ℂ)
  have hlog_diff : SL - SR = diffC := by
    dsimp only [SL, SR, diffC]
    rw [hL_split, hR_split]
    have hsub : ∀ A B C D : ℂ, (A - B) - (C - D) = (A - C) + (D - B) := fun _ _ _ _ ↦ by ring
    rw [hsub, hsum_thm1, hg0_sum]
    rw [show (∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * (x : ℂ) / v) *
        Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) / v))) +
        (∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * (x : ℂ) / v) *
          Complex.exp (-2 * Real.pi * (n : ℂ) / v))) =
        ((∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * v))) +
        (∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (-2 * Real.pi * (n : ℂ) * v)))) -
        (Real.pi : ℂ) / 6 * (v - 1 / v) +
        (Real.pi : ℂ) * (x : ℂ) ^ 2 / v -
        (Real.pi : ℂ) * (x : ℂ) / v -
        (Real.pi : ℂ) * Complex.I / 2 +
        (Real.pi : ℂ) * Complex.I * (x : ℂ) from hbd20]
    simp only [one_div]; ring
  -- Assemble the full product identity via `Complex.exp` and `ModularForm.eta_SL_smul_of_pos`
  have hθR : jacobiThetaOne (x : ℂ) τ =
      -Complex.I * Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
        (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
        Complex.exp SR := by
    dsimp only [SR]
    rw [jacobiThetaOne_eq_eta_mul_tprod, Complex.exp_add,
      exp_tsum_log_one_sub_eq_tprod_of_slitPlane hlogR1 hslitR1,
      exp_tsum_log_one_sub_eq_tprod_of_slitPlane hlogR2 hslitR2]; ring
  have hθL : jacobiThetaOne ((x : ℂ) / UpperHalfPlane.denom γ τ) (γ • τ) =
      -Complex.I * Complex.exp (Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4) *
        (ModularForm.eta ((γ • τ : ℍ) : ℂ) *
          Complex.exp (-Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12)) *
        Complex.exp SL := by
    dsimp only [SL]
    rw [jacobiThetaOne_eq_eta_mul_tprod, Complex.exp_add,
      exp_tsum_log_one_sub_eq_tprod_of_slitPlane hlogL1 hslitL1,
      exp_tsum_log_one_sub_eq_tprod_of_slitPlane hlogL2 hslitL2]; ring
  have hexp_log := congrArg Complex.exp hlog_diff
  rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _)] at hexp_log
  have hη := ModularForm.eta_SL_smul_of_pos hc τ
  rw [hθL, hθR, hη, thetaOneMultiplier_of_pos hc, hc_eq]
  have hγτ_sub_τ : Real.pi * Complex.I * (((γ • τ : ℍ) : ℂ) - (τ : ℂ)) / 6 =
      (Real.pi : ℂ) / (6 * (c0 : ℂ)) * (v - v⁻¹) +
        Real.pi * Complex.I * ((a + d : ℤ) : ℂ) / (6 * (c0 : ℂ)) := by
    have h1 : ((γ • τ : ℍ) : ℂ) =
        Complex.I * (v⁻¹ / (c0 : ℂ) + Complex.I * ((-a : ℤ) : ℂ) / (c0 : ℂ)) := by
      linear_combination Complex.I * hγτ_eq + ((γ • τ : ℍ) : ℂ) * Complex.I_sq
    have h2 : (τ : ℂ) = Complex.I * (v / (c0 : ℂ) + Complex.I * (d : ℂ) / (c0 : ℂ)) := by
      linear_combination Complex.I * hτ_eq + (τ : ℂ) * Complex.I_sq
    rw [h1, h2]; push_cast; field_simp [hc0C]; ring_nf; simp [Complex.I_sq]; ring
  have hexp_ident :
      Complex.exp (Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
      Complex.exp (Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4) *
      Complex.exp (-Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12) *
      Complex.exp SL =
      Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
      Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12) *
      Complex.exp SR *
      (-Complex.I * Complex.exp (2 * Real.pi * Complex.I *
        (((a + d : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) + GaussSum.dedekindSum (-d) (c0 : ℤ))) *
        Complex.exp (Real.pi * Complex.I * (c0 : ℂ) * (x : ℂ) ^ 2 / UpperHalfPlane.denom γ τ)) := by
    rw [hexp_log]
    have hneg_I : -Complex.I = Complex.exp (-(Real.pi : ℂ) * Complex.I / 2) := by
      rw [show -(Real.pi : ℂ) * Complex.I / 2 = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hneg_I]
    simp only [← Complex.exp_add]
    congr 1
    have hx_term : Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ) =
        (Real.pi : ℂ) * (x : ℂ) / v := by
      rw [hx_den_eq]; field_simp [hv0]; ring_nf; simp only [Complex.I_sq]; ring
    have hquad_term : Real.pi * Complex.I * (c0 : ℂ) * (x : ℂ) ^ 2 / UpperHalfPlane.denom γ τ =
        (Real.pi : ℂ) * (c0 : ℂ) * (x : ℂ) ^ 2 / v := by
      rw [hden_eq]; field_simp [hv0]
    rw [hx_term, hquad_term]
    have hq_split : Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4 +
        -Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12 =
        Real.pi * Complex.I * (τ : ℂ) / 4 + -Real.pi * Complex.I * (τ : ℂ) / 12 +
          Real.pi * Complex.I * (((γ • τ : ℍ) : ℂ) - (τ : ℂ)) / 6 := by ring
    dsimp only [diffC]
    calc (Real.pi : ℂ) * (x : ℂ) / v +
          Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4 +
          -Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12 +
          ((-(Real.pi : ℂ) / (6 * (c0 : ℂ)) * (v - v⁻¹) +
            2 * (Real.pi : ℂ) * Complex.I * (GaussSum.dedekindSum (-d) (c0 : ℤ) : ℂ) +
            (Real.pi : ℂ) * (c0 : ℂ) * (x : ℂ) ^ 2 / v -
            (Real.pi : ℂ) * (x : ℂ) / v -
            (Real.pi : ℂ) * Complex.I / 2 +
            (Real.pi : ℂ) * Complex.I * (x : ℂ)) + SR)
        = (Real.pi : ℂ) * (x : ℂ) / v +
            (Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4 +
              -Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12) +
            (-(Real.pi : ℂ) / (6 * (c0 : ℂ)) * (v - v⁻¹) +
              2 * (Real.pi : ℂ) * Complex.I * (GaussSum.dedekindSum (-d) (c0 : ℤ) : ℂ) +
              (Real.pi : ℂ) * (c0 : ℂ) * (x : ℂ) ^ 2 / v -
              (Real.pi : ℂ) * (x : ℂ) / v -
              (Real.pi : ℂ) * Complex.I / 2 +
              (Real.pi : ℂ) * Complex.I * (x : ℂ)) + SR := by ring
      _ = _ := by rw [hq_split, hγτ_sub_τ]; push_cast; ring
  have hmul_exp :
      Complex.exp (3 * Real.pi * Complex.I *
        (((a + d : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) + GaussSum.dedekindSum (-d) (c0 : ℤ))) =
      Complex.exp (Real.pi * Complex.I *
        (((a + d : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) + GaussSum.dedekindSum (-d) (c0 : ℤ))) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((a + d : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) + GaussSum.dedekindSum (-d) (c0 : ℤ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [ModularForm.dedekindEtaMultiplier_of_pos hc, hc_eq]
  set E1 := Complex.exp (Real.pi * Complex.I *
    (((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) +
      GaussSum.dedekindSum (-γ 1 1) (c0 : ℤ)))
  set E2 := Complex.exp (2 * Real.pi * Complex.I *
    (((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) +
      GaussSum.dedekindSum (-γ 1 1) (c0 : ℤ)))
  set S3 : ℂ := Complex.exp (3 * Real.pi * Complex.I *
    (((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) +
      GaussSum.dedekindSum (-γ 1 1) (c0 : ℤ)))
  have hS3 : S3 = E1 * E2 := hmul_exp
  have hexp_ident' :
      Complex.exp (Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
        Complex.exp (Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4) *
        Complex.exp (-Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12) * Complex.exp SL =
      Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
        Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12) * Complex.exp SR *
        (-Complex.I * E2 * Complex.exp (Real.pi * Complex.I * (c0 : ℂ) * (x : ℂ) ^ 2 /
          UpperHalfPlane.denom γ τ)) := hexp_ident
  calc -Complex.I * Complex.exp (Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
          Complex.exp (Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4) *
        (E1 * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ *
          Complex.exp (-Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12)) * Complex.exp SL
      = -Complex.I *
          (Complex.exp (Real.pi * Complex.I * ((x : ℂ) / UpperHalfPlane.denom γ τ)) *
            Complex.exp (Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 4) *
            Complex.exp (-Real.pi * Complex.I * ((γ • τ : ℍ) : ℂ) / 12) * Complex.exp SL) *
          (E1 * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ) := by
          ring
    _ = -Complex.I *
          (Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
            Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12) * Complex.exp SR *
            (-Complex.I * E2 * Complex.exp (Real.pi * Complex.I * (c0 : ℂ) * (x : ℂ) ^ 2 /
              UpperHalfPlane.denom γ τ))) *
          (E1 * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ) := by
          rw [hexp_ident']
    _ = -Complex.I * (E1 * E2) * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (c0 : ℂ) * (x : ℂ) ^ 2 / UpperHalfPlane.denom γ τ) *
          (-Complex.I * Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
            (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
            Complex.exp SR) := by ring
    _ = _ := by rw [← hS3]; push_cast; rfl

/-! ### Theorem 2 on $\mathbb{C}$ by Analytic Continuation and General $\mathrm{SL}_2(\mathbb{Z})$
-/

/-- **Theorem 2** for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with $c = \gamma_{1,0} > 0$, extended
from $0 < z < 1/c$ to all $z \in \mathbb{C}$ by analytic continuation (Me'meh–Saraeb, Eq. 13). -/
theorem theorem_2_of_pos {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (τ : ℍ) (z : ℂ) :
    jacobiThetaOne (z / UpperHalfPlane.denom γ τ) (γ • τ) =
      thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * z ^ 2 /
          UpperHalfPlane.denom γ τ) *
        jacobiThetaOne z τ := by
  let lhs : ℂ → ℂ := fun u ↦ jacobiThetaOne (u / UpperHalfPlane.denom γ τ) (γ • τ)
  let rhs : ℂ → ℂ := fun u ↦
    thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
      Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * u ^ 2 /
        UpperHalfPlane.denom γ τ) *
      jacobiThetaOne u τ
  have hlhs_an : AnalyticOnNhd ℂ lhs Set.univ := by
    have hdiv : AnalyticOnNhd ℂ (fun u : ℂ ↦ u / UpperHalfPlane.denom γ τ) Set.univ :=
      (by fun_prop : Differentiable ℂ
        (fun u : ℂ ↦ u / UpperHalfPlane.denom γ τ)).differentiableOn.analyticOnNhd isOpen_univ
    exact (analyticOnNhd_jacobiThetaOne (γ • τ)).comp hdiv (Set.mapsTo_univ _ _)
  have hrhs_an : AnalyticOnNhd ℂ rhs Set.univ := by
    have h1 : AnalyticOnNhd ℂ (fun u : ℂ ↦
        thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * u ^ 2 /
            UpperHalfPlane.denom γ τ)) Set.univ :=
      (by fun_prop : Differentiable ℂ _).differentiableOn.analyticOnNhd isOpen_univ
    exact h1.mul (analyticOnNhd_jacobiThetaOne τ)
  have hcR : (0 : ℝ) < ((γ 1 0 : ℤ) : ℝ) := Int.cast_pos.mpr hc
  let z₀ : ℂ := ((1 / (2 * ((γ 1 0 : ℤ) : ℝ)) : ℝ) : ℂ)
  have hfreq : ∃ᶠ u in 𝓝[≠] z₀, lhs u = rhs u := by
    rw [Metric.nhdsWithin_basis_ball.frequently_iff]
    intro r hr
    let δ : ℝ := min (r / 2) (1 / (4 * ((γ 1 0 : ℤ) : ℝ)))
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (by positivity)
    let x : ℝ := 1 / (2 * ((γ 1 0 : ℤ) : ℝ)) + δ
    have hx0 : 0 < x := by dsimp [x]; positivity
    have hx1 : x < 1 / ((γ 1 0 : ℤ) : ℝ) := by
      have hδ_le : δ ≤ 1 / (4 * ((γ 1 0 : ℤ) : ℝ)) := min_le_right _ _
      dsimp [x]
      have : 1 / (2 * ((γ 1 0 : ℤ) : ℝ)) + 1 / (4 * ((γ 1 0 : ℤ) : ℝ)) <
          1 / ((γ 1 0 : ℤ) : ℝ) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) hcR]
        nlinarith
      linarith
    refine ⟨(x : ℂ), ⟨?_, ?_⟩, thetaOne_eq_of_pos_of_mem_Ioo hc τ hx0 hx1⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show x - 1 / (2 * ((γ 1 0 : ℤ) : ℝ)) = δ by dsimp [x]; ring,
        abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · intro h0
      have := congrArg Complex.re h0
      simp only [z₀, Complex.ofReal_re, x] at this
      linarith
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an isPreconnected_univ
    (Set.mem_univ z₀) hfreq (Set.mem_univ z)

private theorem theorem_2_of_zero {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (τ : ℍ) (z : ℂ) :
    jacobiThetaOne (z / UpperHalfPlane.denom γ τ) (γ • τ) =
      thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * z ^ 2 /
          UpperHalfPlane.denom γ τ) *
        jacobiThetaOne z τ := by
  have hdet : γ 0 0 * γ 1 1 = 1 := by
    have := γ.det_coe; rw [Matrix.det_fin_two, hc] at this; linarith
  have hden : UpperHalfPlane.denom γ τ = ((γ 1 1 : ℤ) : ℂ) := by
    change (((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ) = ((γ 1 1 : ℤ) : ℂ)
    rw [hc]; simp
  have hcases := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
  have hγτ : ((γ • τ : ℍ) : ℂ) = (τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, hc]
    rcases hcases with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> simp [ha, hd, div_neg, add_comm]
  have hcpow : (-Complex.I * ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.exp (-Real.pi * Complex.I * ((γ 1 1 : ℤ) : ℂ) / 4) := by
    rcases hcases with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp only [hd, Int.cast_neg, Int.cast_one, mul_one,
      mul_neg_one, neg_neg]
    · rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log, norm_neg,
        Complex.norm_I, Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_neg_I]
      congr 1; push_cast; ring
    · rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log, Complex.norm_I,
        Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_I]; congr 1; push_cast; ring
  have hθ_shift : jacobiThetaOne z (γ • τ) =
      Complex.exp (Real.pi * Complex.I * ((γ 0 1 * γ 1 1 : ℤ) : ℂ) / 4) *
        jacobiThetaOne z τ := by
    simp only [jacobiThetaOne_def, hγτ]
    have hprod : (∏' n : ℕ, ((1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) *
        ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ)))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) *
            ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ)))) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) *
            ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ)))))) =
        ∏' n : ℕ, ((1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) := by
      refine tprod_congr fun n ↦ ?_
      have he1 : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) *
          ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) *
            ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ)) =
          2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) +
            (((n + 1 : ℕ) : ℤ) * (γ 0 1 * γ 1 1) : ℤ) * (2 * Real.pi * Complex.I) by
              push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have he0 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) *
          ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ)) =
          2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ) +
            ((n : ℤ) * (γ 0 1 * γ 1 1) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [he1, he0]
    rw [hprod, show Real.pi * Complex.I * ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ)) / 4 =
      Real.pi * Complex.I * ((γ 0 1 * γ 1 1 : ℤ) : ℂ) / 4 + Real.pi * Complex.I * (τ : ℂ) / 4 by
        ring, Complex.exp_add]
    ring
  have hneg_I : -Complex.I = Complex.exp (-(Real.pi : ℂ) * Complex.I / 2) := by
    rw [show -(Real.pi : ℂ) * Complex.I / 2 = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hc, hden, thetaOneMultiplier_def, ModularForm.dedekindEtaMultiplier_of_zero hc, hcpow]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
  rcases hcases with ⟨_, hd⟩ | ⟨_, hd⟩
  · simp only [hd, Int.cast_one, div_one, hθ_shift, ← Complex.exp_nat_mul]
    rw [hneg_I, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp only [hd, Int.cast_neg, Int.cast_one, div_neg, div_one, jacobiThetaOne_neg, hθ_shift,
      ← Complex.exp_nat_mul]
    have hneg1 : (-1 : ℂ) = Complex.exp (-(Real.pi : ℂ) * Complex.I) := by
      rw [show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    calc -(Complex.exp (Real.pi * Complex.I * ((γ 0 1 * -1 : ℤ) : ℂ) / 4) * jacobiThetaOne z τ)
        = (Complex.exp (-(Real.pi : ℂ) * Complex.I) *
            Complex.exp (Real.pi * Complex.I * ((γ 0 1 * -1 : ℤ) : ℂ) / 4)) *
            jacobiThetaOne z τ := by rw [← hneg1]; ring
      _ = (Complex.exp (-(Real.pi : ℂ) * Complex.I / 2) *
            Complex.exp (3 * (Real.pi * Complex.I *
              (((γ 0 1 * -1 : ℤ) : ℚ) / 12 + (-1 : ℚ) / 4))) *
            Complex.exp (-Real.pi * Complex.I * (-1 : ℂ) / 4)) * jacobiThetaOne z τ := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = _ := by rw [← hneg_I]; push_cast; rfl

/-- **Theorem 2** for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with $c = \gamma_{1,0} \ge 0$
(Me'meh–Saraeb, Eq. 13). -/
theorem theorem_2_of_nonneg {γ : SL(2, ℤ)} (hc : 0 ≤ γ 1 0) (τ : ℍ) (z : ℂ) :
    jacobiThetaOne (z / UpperHalfPlane.denom γ τ) (γ • τ) =
      thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * z ^ 2 /
          UpperHalfPlane.denom γ τ) *
        jacobiThetaOne z τ :=
  (eq_or_lt_of_le hc).elim (fun h ↦ theorem_2_of_zero h.symm τ z) (fun h ↦ theorem_2_of_pos h τ z)

/-- **Theorem 2** (Me'meh–Saraeb, Eq. 13) for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$,
$\tau \in \mathbb{H}$, and $z \in \mathbb{C}$, including the principal-branch square-root sign
when $c = \gamma_{1,0} < 0$ and $\mathrm{Re}(c\tau + d) > 0$. -/
theorem theorem_2 (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    jacobiThetaOne (z / UpperHalfPlane.denom γ τ) (γ • τ) =
      thetaOneMultiplier γ *
        (if 0 ≤ γ 1 0 ∨ (UpperHalfPlane.denom γ τ).re ≤ 0 then 1 else -1) *
        (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * z ^ 2 /
          UpperHalfPlane.denom γ τ) *
        jacobiThetaOne z τ := by
  by_cases hc : 0 ≤ γ 1 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hc) h, mul_one, theorem_2_of_nonneg hc τ z]
  · push Not at hc
    have hc_neg : 0 < (-γ) 1 0 := by simp [hc]
    have hsmul : ((-γ) • τ : ℍ) = γ • τ := UpperHalfPlane.ext (by simp)
    have hden_neg_γ : UpperHalfPlane.denom (-γ) τ = -UpperHalfPlane.denom γ τ := by
      simp [UpperHalfPlane.denom]; ring
    let w : ℂ := -Complex.I * UpperHalfPlane.denom (-γ) τ
    have hw_neg : -Complex.I * UpperHalfPlane.denom γ τ = -w := by
      dsimp [w]; rw [hden_neg_γ]; ring
    have hw_re : 0 < w.re := by
      have hden_im : (UpperHalfPlane.denom γ τ).im = ((γ 1 0 : ℤ) : ℝ) * τ.im := by
        simp [UpperHalfPlane.denom]
      dsimp [w]; rw [hden_neg_γ]
      simp only [mul_neg, neg_mul, neg_neg, mul_re, Complex.I_re, zero_mul, Complex.I_im,
        one_mul, zero_sub, hden_im]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc) τ.im_pos)
    have hw0 : w ≠ 0 := ne_zero_of_re_ne hw_re.ne'
    have hw_im : w.im = (UpperHalfPlane.denom γ τ).re := by
      dsimp [w]; rw [hden_neg_γ]; simp
    have hmult_neg : thetaOneMultiplier (-γ) = -Complex.I * thetaOneMultiplier γ := by
      rw [thetaOneMultiplier_def, thetaOneMultiplier_def,
        ModularForm.dedekindEtaMultiplier_of_neg hc]
      calc -Complex.I * ModularForm.dedekindEtaMultiplier (-γ) ^ 3
          = -Complex.I * ((Complex.I ^ 2) ^ 2 *
              ModularForm.dedekindEtaMultiplier (-γ) ^ 3) := by simp [Complex.I_sq]
        _ = -Complex.I * (-Complex.I *
              (-Complex.I * ModularForm.dedekindEtaMultiplier (-γ)) ^ 3) := by ring
    have hmain := theorem_2_of_pos hc_neg τ z
    simp only [UpperHalfPlane.denom] at hmain
    have hden_neg_raw :
        (((Matrix.SpecialLinearGroup.toGL
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (-γ))) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
        (((Matrix.SpecialLinearGroup.toGL
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (-γ))) 1 1 : ℝ) : ℂ) =
        -UpperHalfPlane.denom γ τ := by
      simp [UpperHalfPlane.denom]; ring
    rw [hsmul, hden_neg_raw, div_neg, jacobiThetaOne_neg, hmult_neg] at hmain
    have hmain' : jacobiThetaOne (z / UpperHalfPlane.denom γ τ) (γ • τ) =
        Complex.I * thetaOneMultiplier γ * w ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * z ^ 2 /
            UpperHalfPlane.denom γ τ) *
          jacobiThetaOne z τ := by
      have hexp_eq : Complex.exp (Real.pi * Complex.I * (((-γ) 1 0 : ℤ) : ℂ) * z ^ 2 /
          -UpperHalfPlane.denom γ τ) =
          Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * z ^ 2 /
            UpperHalfPlane.denom γ τ) := by
        congr 1; simp [div_neg, neg_div]
      have hw_neg' : -Complex.I * -UpperHalfPlane.denom γ τ = w := by
        dsimp [w]; rw [hden_neg_γ]
      rw [hexp_eq, hw_neg'] at hmain
      change -jacobiThetaOne (z / UpperHalfPlane.denom γ τ) (γ • τ) =
        -Complex.I * thetaOneMultiplier γ * w ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * z ^ 2 /
            UpperHalfPlane.denom γ τ) *
          jacobiThetaOne z τ at hmain
      linear_combination -hmain
    have hcpow_of_arg : ∀ s : ℝ, (-w).arg = w.arg + s * Real.pi →
        (-w) ^ (1 / 2 : ℂ) = Complex.exp (s * Real.pi * Complex.I / 2) * w ^ (1 / 2 : ℂ) :=
      fun s hs ↦ by
        rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0), Complex.cpow_def_of_ne_zero hw0,
          Complex.log, Complex.log, norm_neg, hs, ← Complex.exp_add]
        congr 1; push_cast; ring
    rw [hmain', hw_neg]
    by_cases hre : (UpperHalfPlane.denom γ τ).re ≤ 0
    · have harg : (-w).arg = w.arg + 1 * Real.pi := by
        rcases lt_or_eq_of_le (hw_im.trans_le hre) with hlt | heq0
        · simpa using Complex.arg_neg_eq_arg_add_pi_of_im_neg hlt
        · rw [show (-w : ℂ) = ((-w.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [heq0]),
            Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hw_re)]
          have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [heq0])
          rw [hw_real, Complex.arg_ofReal_of_nonneg hw_re.le, zero_add, one_mul]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hre) h, mul_one, hcpow_of_arg 1 harg,
        show ((1 : ℝ) : ℂ) * Real.pi * Complex.I / 2 = (Real.pi : ℂ) / 2 * Complex.I by
          push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
      ring
    · push Not at hre
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨not_le.mpr hc, not_le.mpr hre⟩),
        hcpow_of_arg (-1)
          (by linarith [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hw_im ▸ hre)]),
        show ((-1 : ℝ) : ℂ) * Real.pi * Complex.I / 2 = -((Real.pi : ℂ) / 2 * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      ring

/-! ### Direct Endpoint Verifications at $z = 0$ and $z = 1/c$ (Eqs. 26–29) -/

/-- Direct verification of **Theorem 2** at the endpoint $z = 0$, where both sides vanish by
`jacobiThetaOne_zero` (Me'meh–Saraeb, Section 3). -/
theorem theorem_2_endpoint_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    jacobiThetaOne ((0 : ℂ) / UpperHalfPlane.denom γ τ) (γ • τ) =
      thetaOneMultiplier γ *
        (if 0 ≤ γ 1 0 ∨ (UpperHalfPlane.denom γ τ).re ≤ 0 then 1 else -1) *
        (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) * (0 : ℂ) ^ 2 /
          UpperHalfPlane.denom γ τ) *
        jacobiThetaOne 0 τ := by
  simp

/-- Direct periodicity and quasi-periodicity derivation of **Theorem 2** at the endpoint
$z = 1/c$ for $c = \gamma_{1,0} > 0$ via $z' = 2(c\tau + d) + 1/c$ (Me'meh–Saraeb, Eqs. 26–29). -/
theorem theorem_2_endpoint_inv_c {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (τ : ℍ) :
    jacobiThetaOne ((1 / ((γ 1 0 : ℤ) : ℂ)) / UpperHalfPlane.denom γ τ) (γ • τ) =
      thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I / (((γ 1 0 : ℤ) : ℂ) * UpperHalfPlane.denom γ τ)) *
        jacobiThetaOne (1 / ((γ 1 0 : ℤ) : ℂ)) τ := by
  let c0 : ℕ := (γ 1 0).natAbs
  have hc0_pos : 0 < c0 := Int.natAbs_pos.mpr hc.ne'
  have hc_eq : (γ 1 0 : ℤ) = (c0 : ℤ) := (Int.natAbs_of_nonneg hc.le).symm
  have hc0C : (c0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_pos.ne'
  have hden_eq : UpperHalfPlane.denom γ τ = (c0 : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by
    change (((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ) = _
    simp [hc_eq]
  have hden_ne : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  let z' : ℂ := 2 * UpperHalfPlane.denom γ τ + 1 / (c0 : ℂ)
  have hdiv : z' / UpperHalfPlane.denom γ τ = 2 + (1 / (c0 : ℂ)) / UpperHalfPlane.denom γ τ := by
    dsimp [z']; rw [add_div, mul_div_cancel_right₀ _ hden_ne]
  have hshift_z' : z' = (2 * c0 : ℕ) * (τ : ℂ) + (1 / (c0 : ℂ) + ((2 * γ 1 1 : ℤ) : ℂ)) := by
    dsimp [z']; rw [hden_eq]; push_cast; ring
  have hper_2d : jacobiThetaOne (1 / (c0 : ℂ) + ((2 * γ 1 1 : ℤ) : ℂ)) τ =
      jacobiThetaOne (1 / (c0 : ℂ)) τ := by
    have hstep : ∀ k : ℤ, ∀ u : ℂ, jacobiThetaOne (u + (2 * k : ℤ)) τ = jacobiThetaOne u τ := by
      intro k
      induction k using Int.induction_on with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        rw [show u + ((2 * (n + 1 : ℤ) : ℤ) : ℂ) = (u + ((2 * n : ℤ) : ℂ)) + 2 by push_cast; ring,
          jacobiThetaOne_add_two, ih]
      | pred n ih =>
        intro u
        have h := ih (u - 2)
        rw [show u - 2 + ((2 * (-n : ℤ) : ℤ) : ℂ) = u + ((2 * (-n - 1 : ℤ) : ℤ) : ℂ) by
          push_cast; ring] at h
        rw [h, ← jacobiThetaOne_add_two (u - 2) τ, sub_add_cancel]
    exact hstep (γ 1 1) (1 / (c0 : ℂ))
  have hθ_z' : jacobiThetaOne z' τ =
      Complex.exp (-4 * Real.pi * Complex.I * (c0 : ℂ) ^ 2 * (τ : ℂ)) *
        jacobiThetaOne (1 / (c0 : ℂ)) τ := by
    rw [hshift_z', add_comm ((2 * c0 : ℕ) * (τ : ℂ)),
      jacobiThetaOne_add_nat_mul_tau (2 * c0) (1 / (c0 : ℂ) + ((2 * γ 1 1 : ℤ) : ℂ)) τ,
      hper_2d, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1
    have harg : -Real.pi * Complex.I *
        (2 * ((2 * c0 : ℕ) : ℂ) * (1 / (c0 : ℂ) + ((2 * γ 1 1 : ℤ) : ℂ)) +
          ((2 * c0 : ℕ) : ℂ) ^ 2 * (τ : ℂ)) =
        -4 * Real.pi * Complex.I * (c0 : ℂ) ^ 2 * (τ : ℂ) +
          (-2 - 4 * (c0 : ℤ) * γ 1 1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hc0C]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcd_ne : (c0 : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := hden_eq ▸ hden_ne
  have hexp_eq28 :
      Complex.exp (Real.pi * Complex.I * (c0 : ℂ) * z' ^ 2 / UpperHalfPlane.denom γ τ) *
        Complex.exp (-4 * Real.pi * Complex.I * (c0 : ℂ) ^ 2 * (τ : ℂ)) =
      Complex.exp (Real.pi * Complex.I / ((c0 : ℂ) * UpperHalfPlane.denom γ τ)) := by
    rw [← Complex.exp_add]
    have harg : Real.pi * Complex.I * (c0 : ℂ) * z' ^ 2 / UpperHalfPlane.denom γ τ +
        -4 * Real.pi * Complex.I * (c0 : ℂ) ^ 2 * (τ : ℂ) =
        Real.pi * Complex.I / ((c0 : ℂ) * UpperHalfPlane.denom γ τ) +
          (2 + 2 * (c0 : ℤ) * γ 1 1 : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [z']; rw [hden_eq]; push_cast; field_simp [hc0C, hcd_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc jacobiThetaOne ((1 / ((γ 1 0 : ℤ) : ℂ)) / UpperHalfPlane.denom γ τ) (γ • τ)
      = jacobiThetaOne (z' / UpperHalfPlane.denom γ τ) (γ • τ) := by
        rw [hdiv, add_comm 2, jacobiThetaOne_add_two, hc_eq]; push_cast; rfl
    _ = thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (c0 : ℂ) * z' ^ 2 / UpperHalfPlane.denom γ τ) *
          (Complex.exp (-4 * Real.pi * Complex.I * (c0 : ℂ) ^ 2 * (τ : ℂ)) *
            jacobiThetaOne (1 / (c0 : ℂ)) τ) := by
        have hthm := theorem_2_of_pos hc τ z'
        rw [hc_eq] at hthm; push_cast at hthm; rw [hthm, hθ_z']
    _ = thetaOneMultiplier γ * (-Complex.I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) *
          (Complex.exp (Real.pi * Complex.I * (c0 : ℂ) * z' ^ 2 / UpperHalfPlane.denom γ τ) *
            Complex.exp (-4 * Real.pi * Complex.I * (c0 : ℂ) ^ 2 * (τ : ℂ))) *
          jacobiThetaOne (1 / (c0 : ℂ)) τ := by ring
    _ = _ := by rw [hexp_eq28, hc_eq]; push_cast; rfl

/-- Intended-domain non-vacuity witness instantiating `theorem_2_of_pos` at $\gamma = S$,
$\tau = i \in \mathbb{H}$, and $z = 1/2$. -/
theorem theorem_2_nonvacuous_S_I_half :
    jacobiThetaOne (((1 / 2 : ℝ) : ℂ) / UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I)
        (ModularGroup.S • UpperHalfPlane.I) =
      thetaOneMultiplier ModularGroup.S *
        (-Complex.I * UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((ModularGroup.S 1 0 : ℤ) : ℂ) *
          ((1 / 2 : ℝ) : ℂ) ^ 2 / UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I) *
        jacobiThetaOne ((1 / 2 : ℝ) : ℂ) UpperHalfPlane.I :=
  theorem_2_of_pos (by simp [ModularGroup.S]) UpperHalfPlane.I ((1 / 2 : ℝ) : ℂ)

end Papers.arxiv_2209_01131
