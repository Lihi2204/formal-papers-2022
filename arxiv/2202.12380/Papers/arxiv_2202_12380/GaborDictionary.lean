module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdeněk Průša, Nicki Holighaus, Peter
   Balazs, "Fast Matching Pursuit with Multi-Gabor Dictionaries", arXiv:2202.12380 (v1),
   https://arxiv.org/abs/2202.12380, DOI: https://doi.org/10.1145/3447958. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12380.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Single Gabor Dictionaries and Twisted-Convolution Gram Kernels

This module formalizes finite discrete Gabor dictionaries and the twisted-convolution structure of
their Gram matrices, including hard-thresholded kernel truncation, fast approximate residual
updates, modulation periodicity, kernel conjugate symmetries, and window-support locality.

## Main declarations

- `ofRealVec`: coordinatewise embedding `ℝ^L → ℂ^L` preserving the `2`-norm.
- `circIdx`, `circShiftPerm`, `circNegPerm`: circular indexing modulo `L` and associated
  permutations on `Fin L`.
- `gaborPhase`: complex modulation phase `exp(2πi · num / M)`.
- `gaborAtom`, `gaborDict`, `gaborFlatEquiv`: single discrete Gabor atoms and dictionaries
  (`eq:gabdict`), unit-norm invariance, and redundancy `P / L = M / a`.
- `gaborKernel`, `gaborModFactor`, `gaborModKernel`: the Gram kernel `h = D^* g`, twisted
  modulation factor, and modulated kernel `h^{(k)}` (`eq:hkj`).
- `gabor_gram_eq_twisted_kernel`, `gabor_gram_eq_modKernel`: twisted-convolution factorization of
  the Gabor Gram matrix (`eq:GramKern`) and time-index independence (`eq:hkj`).
- `hardThresholdKernel`, `gabor_hardThresholdGram_eq_twisted_truncated_kernel`,
  `gabor_fast_residual_update_eq`: truncated-kernel Gram identity and fast approximate CDMP
  residual update (`eq:fastkernupdate`).
- `gaborModFactor_periodic`, `gaborModFactor_period_of_dvd`, `gaborModKernel_periodic`:
  `lcm(a, M) / a` periodicity of the modulation factor.
- `gaborKernel_neg_freq`, `gaborKernel_neg_time_of_even`, `gaborKernel_neg_both`: frequency,
  time (for circularly even windows), and joint reflection symmetries of the Gabor kernel.
- `gaborKernel_eq_zero_of_disjoint_support`, `gaborKernel_eq_zero_of_window_support`:
  vanishing of the kernel outside overlapping window shifts.

## Source correspondence

Formalizes Section 2.1 (`eq:gabdict`, redundancy `P / L = M / a`) and Sections 4–4.1
(`eq:GramKern`, `eq:hkj`, `eq:fastkernupdate`, support locality, conjugate symmetries, and
`lcm(a, M) / a` modulation periodicity) of `arXiv:2202.12380v1`.

## Formalization Notes

None in this module.
-/

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_12380

public section

section ComplexificationAndCircularIndex

/-- Embed a real vector `g ∈ ℝ^L` coordinatewise into `ℂ^L`. -/
def ofRealVec {L : ℕ} (g : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun l ↦ (g l : ℂ)

theorem ofRealVec_def {L : ℕ} (g : EuclideanSpace ℝ (Fin L)) :
    ofRealVec g = WithLp.toLp 2 (fun l ↦ (g l : ℂ)) := by rfl

@[simp]
theorem ofRealVec_apply {L : ℕ} (g : EuclideanSpace ℝ (Fin L)) (l : Fin L) :
    ofRealVec g l = (g l : ℂ) := by rfl

@[simp]
theorem norm_ofRealVec {L : ℕ} (g : EuclideanSpace ℝ (Fin L)) :
    ‖ofRealVec g‖ = ‖g‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [ofRealVec_apply]

/-- Circular index reduction `z ↦ z mod L` into `Fin L` for positive `L`. -/
def circIdx {L : ℕ} (hL : 0 < L) (z : ℤ) : Fin L :=
  ⟨(z % (L : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
    have hnn : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z (ne_of_gt hpos)
    have hlt : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z hpos
    omega⟩

theorem circIdx_val {L : ℕ} (hL : 0 < L) (z : ℤ) :
    (circIdx hL z).val = (z % (L : ℤ)).toNat := by rfl

theorem circIdx_val_int {L : ℕ} (hL : 0 < L) (z : ℤ) :
    ((circIdx hL z).val : ℤ) = z % (L : ℤ) := by
  rw [circIdx_val]
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt (Int.natCast_pos.mpr hL)))

theorem circIdx_eq_iff {L : ℕ} (hL : 0 < L) (z₁ z₂ : ℤ) :
    circIdx hL z₁ = circIdx hL z₂ ↔ z₁ % (L : ℤ) = z₂ % (L : ℤ) := by
  constructor
  · intro h
    simpa [circIdx_val_int] using congrArg (fun i : Fin L ↦ (i.val : ℤ)) h
  · intro h
    ext
    simp [circIdx_val, h]

@[simp]
theorem circIdx_zero {L : ℕ} (hL : 0 < L) : circIdx hL 0 = ⟨0, hL⟩ := by
  ext
  simp [circIdx_val]

@[simp]
theorem circIdx_of_fin {L : ℕ} (hL : 0 < L) (l : Fin L) : circIdx hL (l.val : ℤ) = l := by
  ext
  rw [circIdx_val, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  exact Int.toNat_natCast l.val

theorem circIdx_add_mul {L : ℕ} (hL : 0 < L) (z k : ℤ) :
    circIdx hL (z + k * (L : ℤ)) = circIdx hL z := by
  rw [circIdx_eq_iff, Int.add_mul_emod_self_right]

theorem circIdx_sub_mul {L : ℕ} (hL : 0 < L) (z k : ℤ) :
    circIdx hL (z - k * (L : ℤ)) = circIdx hL z := by
  rw [show z - k * (L : ℤ) = z + (-k) * (L : ℤ) by ring, circIdx_add_mul]

theorem exists_circIdx_val_eq_add_mul {L : ℕ} (hL : 0 < L) (z : ℤ) :
    ∃ q : ℤ, ((circIdx hL z).val : ℤ) = z + q * (L : ℤ) := by
  refine ⟨-(z / (L : ℤ)), ?_⟩
  rw [circIdx_val_int]
  linarith [Int.emod_add_mul_ediv z (L : ℤ)]

theorem circIdx_add_circIdx {L : ℕ} (hL : 0 < L) (z₁ z₂ : ℤ) :
    circIdx hL (((circIdx hL z₁).val : ℤ) + z₂) = circIdx hL (z₁ + z₂) := by
  obtain ⟨q, hq⟩ := exists_circIdx_val_eq_add_mul hL z₁
  rw [hq, show z₁ + q * (L : ℤ) + z₂ = (z₁ + z₂) + q * (L : ℤ) by ring, circIdx_add_mul]

theorem circIdx_sub_circIdx {L : ℕ} (hL : 0 < L) (z₁ z₂ : ℤ) :
    circIdx hL (((circIdx hL z₁).val : ℤ) - z₂) = circIdx hL (z₁ - z₂) := by
  rw [sub_eq_add_neg, circIdx_add_circIdx, ← sub_eq_add_neg]

theorem circIdx_neg_circIdx {L : ℕ} (hL : 0 < L) (z : ℤ) :
    circIdx hL (-((circIdx hL z).val : ℤ)) = circIdx hL (-z) := by
  obtain ⟨q, hq⟩ := exists_circIdx_val_eq_add_mul hL z
  rw [hq, show -(z + q * (L : ℤ)) = -z + (-q) * (L : ℤ) by ring, circIdx_add_mul]

theorem exists_circIdx_div_mul_eq {L a : ℕ} (hL : 0 < L) (ha : 0 < a) (haL : a ∣ L) (z : ℤ) :
    ∃ q : ℤ,
      ((circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) z).val : ℤ) * (a : ℤ) =
        z * (a : ℤ) + q * (L : ℤ) := by
  obtain ⟨q, hq⟩ := exists_circIdx_val_eq_add_mul (Nat.div_pos (Nat.le_of_dvd hL haL) ha) z
  have hLa : ((L / a : ℕ) : ℤ) * (a : ℤ) = (L : ℤ) := by exact_mod_cast Nat.div_mul_cancel haL
  exact ⟨q, by rw [hq]; linear_combination q * hLa⟩

/-- Circular shift permutation `l ↦ l - s mod L` on `Fin L`. -/
def circShiftPerm {L : ℕ} (hL : 0 < L) (s : ℤ) : Equiv.Perm (Fin L) where
  toFun l := circIdx hL ((l.val : ℤ) - s)
  invFun l := circIdx hL ((l.val : ℤ) + s)
  left_inv l := by
    dsimp
    rw [circIdx_add_circIdx, sub_add_cancel, circIdx_of_fin]
  right_inv l := by
    dsimp
    rw [circIdx_sub_circIdx, add_sub_cancel_right, circIdx_of_fin]

@[simp]
theorem circShiftPerm_apply {L : ℕ} (hL : 0 < L) (s : ℤ) (l : Fin L) :
    circShiftPerm hL s l = circIdx hL ((l.val : ℤ) - s) := by rfl

@[simp]
theorem circShiftPerm_symm_apply {L : ℕ} (hL : 0 < L) (s : ℤ) (l : Fin L) :
    (circShiftPerm hL s).symm l = circIdx hL ((l.val : ℤ) + s) := by rfl

/-- Circular negation involution `l ↦ -l mod L` on `Fin L`. -/
def circNegPerm {L : ℕ} (hL : 0 < L) : Equiv.Perm (Fin L) where
  toFun l := circIdx hL (-(l.val : ℤ))
  invFun l := circIdx hL (-(l.val : ℤ))
  left_inv l := by
    dsimp
    rw [circIdx_neg_circIdx, neg_neg, circIdx_of_fin]
  right_inv l := by
    dsimp
    rw [circIdx_neg_circIdx, neg_neg, circIdx_of_fin]

@[simp]
theorem circNegPerm_apply {L : ℕ} (hL : 0 < L) (l : Fin L) :
    circNegPerm hL l = circIdx hL (-(l.val : ℤ)) := by rfl

/-- Complex exponential modulation phase `exp(2πi * num / M)`. -/
noncomputable def gaborPhase (M : ℕ) (num : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (num : ℂ) / (M : ℂ))

theorem gaborPhase_def (M : ℕ) (num : ℤ) :
    gaborPhase M num = Complex.exp (2 * Real.pi * Complex.I * (num : ℂ) / (M : ℂ)) := by rfl

@[simp]
theorem gaborPhase_zero (M : ℕ) : gaborPhase M 0 = 1 := by simp [gaborPhase]

theorem gaborPhase_add (M : ℕ) (x y : ℤ) :
    gaborPhase M (x + y) = gaborPhase M x * gaborPhase M y := by
  rw [gaborPhase, gaborPhase, gaborPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem gaborPhase_neg (M : ℕ) (x : ℤ) : gaborPhase M (-x) = star (gaborPhase M x) := by
  rw [gaborPhase, gaborPhase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

theorem gaborPhase_sub (M : ℕ) (x y : ℤ) :
    gaborPhase M (x - y) = gaborPhase M x * star (gaborPhase M y) := by
  rw [sub_eq_add_neg, gaborPhase_add, gaborPhase_neg]

@[simp]
theorem gaborPhase_norm (M : ℕ) (x : ℤ) : ‖gaborPhase M x‖ = 1 := by
  rw [gaborPhase]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (M : ℂ) =
        (((2 * Real.pi * (x : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem gaborPhase_add_mul {M : ℕ} (hM : M ≠ 0) (x k : ℤ) :
    gaborPhase M (x + k * (M : ℤ)) = gaborPhase M x := by
  rw [gaborPhase_add]
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hone : gaborPhase M (k * (M : ℤ)) = 1 := by
    rw [gaborPhase]
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * ((k * (M : ℤ) : ℤ) : ℂ) / (M : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hMc]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hone, mul_one]

theorem gaborPhase_add_mul_of_dvd {M L : ℕ} (hM : M ≠ 0) (hML : M ∣ L) (x k : ℤ) :
    gaborPhase M (x + k * (L : ℤ)) = gaborPhase M x := by
  obtain ⟨q, rfl⟩ := hML
  rw [show x + k * ((M * q : ℕ) : ℤ) = x + (k * (q : ℤ)) * (M : ℤ) by push_cast; ring,
    gaborPhase_add_mul hM]

end ComplexificationAndCircularIndex

section SingleGaborDictionary

/-- Single discrete Gabor atom (`eq:gabdict`, Section 2.1):
`d_{m, n}(l) = g(l - n a mod L) * exp(2πi m (l - n a) / M)`. -/
noncomputable def gaborAtom {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun l ↦
    (g (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) : ℂ) *
      gaborPhase M ((m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)))

theorem gaborAtom_def {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) :
    gaborAtom hL a M g m n =
      WithLp.toLp 2 (fun l ↦
        (g (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) : ℂ) *
          gaborPhase M ((m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)))) := by rfl

@[simp]
theorem gaborAtom_apply {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) (l : Fin L) :
    gaborAtom hL a M g m n l =
      (g (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) : ℂ) *
        gaborPhase M ((m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) := by rfl

/-- When `M ∣ L`, evaluating `(l - n a)` modulo `L` inside the modulation exponential yields the
exact same Gabor atom entry. -/
theorem gaborAtom_apply_mod {L a M : ℕ} (hL : 0 < L) (hML : M ∣ L)
    (g : EuclideanSpace ℝ (Fin L)) (m : Fin M) (n : Fin (L / a)) (l : Fin L) :
    gaborAtom hL a M g m n l =
      (g (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) : ℂ) *
        gaborPhase M
          ((m.val : ℤ) * ((circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))).val : ℤ)) := by
  rw [gaborAtom_apply]
  congr 1
  obtain ⟨q, hq⟩ := exists_circIdx_val_eq_add_mul hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))
  rw [hq,
    show (m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ) + q * (L : ℤ)) =
      (m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)) + ((m.val : ℤ) * q) * (L : ℤ) by ring,
    gaborPhase_add_mul_of_dvd (Nat.ne_of_gt (Fin.pos m)) hML]

/-- Single Gabor dictionary `D_{(g, a, M)}` indexed by `(m, n) : Fin M × Fin (L / a)`. -/
noncomputable def gaborDict {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L)) :
    Fin M × Fin (L / a) → EuclideanSpace ℂ (Fin L) :=
  fun mn ↦ gaborAtom hL a M g mn.1 mn.2

theorem gaborDict_def {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L)) :
    gaborDict hL a M g = fun mn ↦ gaborAtom hL a M g mn.1 mn.2 := by rfl

@[simp]
theorem gaborDict_apply {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (mn : Fin M × Fin (L / a)) :
    gaborDict hL a M g mn = gaborAtom hL a M g mn.1 mn.2 := by rfl

/-- Column-major 1D flattening `(m, n) ↦ m + n * M` matching the paper's `c(m, n)_M = c(m + n M)`
indexing convention (`main.tex`, Sections 2 and 2.1). -/
def gaborFlatEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) where
  toFun mn := ⟨mn.1.val + mn.2.val * M, by
    calc mn.1.val + mn.2.val * M
        < M + mn.2.val * M := Nat.add_lt_add_right mn.1.isLt _
      _ = (mn.2.val + 1) * M := by ring
      _ ≤ N * M := Nat.mul_le_mul_right M mn.2.isLt
      _ = M * N := Nat.mul_comm N M⟩
  invFun p :=
    have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by
      have hp := p.isLt; simp [h] at hp
    (⟨p.val % M, Nat.mod_lt _ hM⟩,
     ⟨p.val / M, (Nat.div_lt_iff_lt_mul hM).mpr
       (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm M N))⟩)
  left_inv mn := by
    have hM : 0 < M := Fin.pos mn.1
    ext <;> dsimp
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt mn.1.isLt]
    · rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt mn.1.isLt, zero_add]
  right_inv p := by
    ext
    simpa [Nat.mul_comm] using Nat.mod_add_div p.val M

@[simp]
theorem gaborFlatEquiv_apply_val (M N : ℕ) (m : Fin M) (n : Fin N) :
    (gaborFlatEquiv M N (m, n)).val = m.val + n.val * M := by rfl

theorem gaborFlatEquiv_symm_fst_val {M N : ℕ} (p : Fin (M * N)) :
    ((gaborFlatEquiv M N).symm p).1.val = p.val % M := by rfl

theorem gaborFlatEquiv_symm_snd_val {M N : ℕ} (p : Fin (M * N)) :
    ((gaborFlatEquiv M N).symm p).2.val = p.val / M := by rfl

theorem gaborAtom_norm {L a M : ℕ} (hL : 0 < L) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) :
    ‖gaborAtom hL a M g m n‖ = ‖g‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  calc ∑ l : Fin L, ‖gaborAtom hL a M g m n l‖ ^ 2
      = ∑ l : Fin L, ‖g (circShiftPerm hL ((n.val : ℤ) * (a : ℤ)) l)‖ ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ by simp [gaborAtom_apply, circShiftPerm_apply]
    _ = ∑ l : Fin L, ‖g l‖ ^ 2 :=
        Equiv.sum_comp (circShiftPerm hL ((n.val : ℤ) * (a : ℤ))) (fun l ↦ ‖g l‖ ^ 2)

theorem gaborDict_isNormalized {L a M : ℕ} (hL : 0 < L) {g : EuclideanSpace ℝ (Fin L)}
    (hg : ‖g‖ = 1) :
    IsNormalizedDict (gaborDict hL a M g) := by
  rw [isNormalizedDict_iff]
  intro mn
  rw [gaborDict_apply, gaborAtom_norm, hg]

theorem gaborAtom_zero_zero {L a M : ℕ} (hL : 0 < L) (hM : 0 < M) (hN : 0 < L / a)
    (g : EuclideanSpace ℝ (Fin L)) :
    gaborAtom hL a M g ⟨0, hM⟩ ⟨0, hN⟩ = ofRealVec g := by
  ext l
  simp [gaborAtom_apply, ofRealVec_apply]

/-- Redundancy of a single Gabor dictionary: `P / L = (M * (L / a)) / L = M / a`
(`main.tex`, Section 2.1). -/
theorem gaborDict_redundancy {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (haL : a ∣ L) :
    ((M * (L / a) : ℕ) : ℝ) / (L : ℝ) = (M : ℝ) / (a : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hdiv : ((L / a : ℕ) : ℝ) * (a : ℝ) = (L : ℝ) := by exact_mod_cast Nat.div_mul_cancel haL
  rw [Nat.cast_mul, div_eq_div_iff hL0 ha0]
  linear_combination (M : ℝ) * hdiv

end SingleGaborDictionary

section TwistedConvolutionKernel

/-- Single-Gabor Gram kernel `h(m, n) = (D^* g)(m, n) = ⟪d_{m, n}, g⟫_ℂ` (`main.tex`,
Section 4). -/
noncomputable def gaborKernel {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) : ℂ :=
  ⟪gaborAtom hL a M g m n, ofRealVec g⟫_ℂ

theorem gaborKernel_def {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) :
    gaborKernel hL a M g m n = ⟪gaborAtom hL a M g m n, ofRealVec g⟫_ℂ := by rfl

theorem gaborKernel_eq_sum {L a M : ℕ} (hL : 0 < L) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) :
    gaborKernel hL a M g m n =
      ∑ l : Fin L,
        (g (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) : ℂ) * (g l : ℂ) *
          gaborPhase M (-((m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)))) := by
  rw [gaborKernel, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [RCLike.inner_apply, gaborAtom_apply, ofRealVec_apply]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← gaborPhase_neg]
  ring

theorem gaborKernel_eq_analysisMap {L a M : ℕ} (hL : 0 < L) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) :
    gaborKernel hL a M g m n =
      TauCeti.analysisMap ℂ (gaborDict hL a M g) (ofRealVec g) (m, n) := by
  simp [gaborKernel_def, TauCeti.analysisMap_apply]

theorem gaborKernel_eq_gram_zero {L a M : ℕ} (hL : 0 < L) (hM : 0 < M) (hN : 0 < L / a)
    (g : EuclideanSpace ℝ (Fin L)) (m : Fin M) (n : Fin (L / a)) :
    gaborKernel hL a M g m n =
      Matrix.gram ℂ (gaborDict hL a M g) (m, n) (⟨0, hM⟩, ⟨0, hN⟩) := by
  rw [Matrix.gram_apply, gaborDict_apply, gaborDict_apply, gaborAtom_zero_zero, gaborKernel_def]

/-- Twisted-convolution modulation factor `exp(2πi k (a / M) n)` (`eq:GramKern`, `eq:hkj`). -/
noncomputable def gaborModFactor (a M : ℕ) (k n : ℤ) : ℂ :=
  gaborPhase M (k * (a : ℤ) * n)

theorem gaborModFactor_def (a M : ℕ) (k n : ℤ) :
    gaborModFactor a M k n = gaborPhase M (k * (a : ℤ) * n) := by rfl

@[simp]
theorem gaborModFactor_norm (a M : ℕ) (k n : ℤ) : ‖gaborModFactor a M k n‖ = 1 :=
  gaborPhase_norm M (k * (a : ℤ) * n)

theorem gaborModFactor_mod_time {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (k z : ℤ) :
    gaborModFactor a M k ((circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) z).val : ℤ) =
      gaborModFactor a M k z := by
  rw [gaborModFactor_def, gaborModFactor_def]
  obtain ⟨q, hq⟩ := exists_circIdx_div_mul_eq hL ha haL z
  rw [show k * (a : ℤ) * ((circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) z).val : ℤ) =
        k * (a : ℤ) * z + (k * q) * (L : ℤ) by linear_combination k * hq,
    gaborPhase_add_mul_of_dvd (Nat.ne_of_gt hM) hML]

/-- Modulated Gabor kernel `h^{(k)}(m, n) = h(m, n) * exp(2πi k (a / M) n)` (`eq:hkj`). -/
noncomputable def gaborModKernel {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (k m : Fin M) (n : Fin (L / a)) : ℂ :=
  gaborKernel hL a M g m n * gaborModFactor a M (k.val : ℤ) (n.val : ℤ)

theorem gaborModKernel_def {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (k m : Fin M) (n : Fin (L / a)) :
    gaborModKernel hL a M g k m n =
      gaborKernel hL a M g m n * gaborModFactor a M (k.val : ℤ) (n.val : ℤ) := by rfl

@[simp]
theorem gaborModKernel_norm {L : ℕ} (hL : 0 < L) (a M : ℕ) (g : EuclideanSpace ℝ (Fin L))
    (k m : Fin M) (n : Fin (L / a)) :
    ‖gaborModKernel hL a M g k m n‖ = ‖gaborKernel hL a M g m n‖ := by
  rw [gaborModKernel_def, norm_mul, gaborModFactor_norm, mul_one]

/-- Twisted-convolution factorization of the single-Gabor Gram matrix (`eq:GramKern`, Section 4):
`G((m, n), (k, j)) = h(m - k mod M, n - j mod N) * exp(2πi k (a / M) (n - j))`. -/
theorem gabor_gram_eq_twisted_kernel {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (g : EuclideanSpace ℝ (Fin L))
    (m k : Fin M) (n j : Fin (L / a)) :
    Matrix.gram ℂ (gaborDict hL a M g) (m, n) (k, j) =
      gaborKernel hL a M g
        (circIdx hM ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) ((n.val : ℤ) - (j.val : ℤ))) *
        gaborModFactor a M (k.val : ℤ) ((n.val : ℤ) - (j.val : ℤ)) := by
  set hN : 0 < L / a := Nat.div_pos (Nat.le_of_dvd hL haL) ha
  set m' : Fin M := circIdx hM ((m.val : ℤ) - (k.val : ℤ))
  set n' : Fin (L / a) := circIdx hN ((n.val : ℤ) - (j.val : ℤ))
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  obtain ⟨qm, hqm⟩ := exists_circIdx_val_eq_add_mul hM ((m.val : ℤ) - (k.val : ℤ))
  obtain ⟨qn, hqn⟩ := exists_circIdx_div_mul_eq hL ha haL ((n.val : ℤ) - (j.val : ℤ))
  rw [Matrix.gram_apply, gaborDict_apply, gaborDict_apply, PiLp.inner_apply,
    gaborKernel_eq_sum, Finset.sum_mul,
    ← Equiv.sum_comp (circShiftPerm hL ((j.val : ℤ) * (a : ℤ))).symm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  set r : Fin L := (circShiftPerm hL ((j.val : ℤ) * (a : ℤ))).symm l
  have hr_sub_j : circIdx hL ((r.val : ℤ) - (j.val : ℤ) * (a : ℤ)) = l := by
    simpa [r, circShiftPerm_apply] using
      (circShiftPerm hL ((j.val : ℤ) * (a : ℤ))).apply_symm_apply l
  have hr_sub_n :
      circIdx hL ((r.val : ℤ) - (n.val : ℤ) * (a : ℤ)) =
        circIdx hL ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)) := by
    change circIdx hL (((circIdx hL ((l.val : ℤ) + (j.val : ℤ) * (a : ℤ))).val : ℤ) -
        (n.val : ℤ) * (a : ℤ)) = _
    rw [circIdx_sub_circIdx,
      show (l.val : ℤ) - (n'.val : ℤ) * (a : ℤ) =
        ((l.val : ℤ) + (j.val : ℤ) * (a : ℤ) - (n.val : ℤ) * (a : ℤ)) - qn * (L : ℤ) by
        linear_combination -hqn,
      circIdx_sub_mul]
  obtain ⟨ql, hql⟩ := exists_circIdx_val_eq_add_mul hL ((l.val : ℤ) + (j.val : ℤ) * (a : ℤ))
  have hphase :
      gaborPhase M (-((m.val : ℤ) * ((r.val : ℤ) - (n.val : ℤ) * (a : ℤ)))) *
          gaborPhase M ((k.val : ℤ) * ((r.val : ℤ) - (j.val : ℤ) * (a : ℤ))) =
        gaborPhase M (-((m'.val : ℤ) * ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)))) *
          gaborModFactor a M (k.val : ℤ) ((n.val : ℤ) - (j.val : ℤ)) := by
    rw [gaborModFactor_def, ← gaborPhase_add, ← gaborPhase_add]
    set base : ℤ :=
      -((m.val : ℤ) - (k.val : ℤ)) * ((l.val : ℤ) - ((n.val : ℤ) - (j.val : ℤ)) * (a : ℤ)) +
        (k.val : ℤ) * (a : ℤ) * ((n.val : ℤ) - (j.val : ℤ))
    have hlhs :
        -((m.val : ℤ) * ((r.val : ℤ) - (n.val : ℤ) * (a : ℤ))) +
            (k.val : ℤ) * ((r.val : ℤ) - (j.val : ℤ) * (a : ℤ)) =
          base + (((k.val : ℤ) - (m.val : ℤ)) * ql) * (L : ℤ) := by
      have hr : (r.val : ℤ) = (l.val : ℤ) + (j.val : ℤ) * (a : ℤ) + ql * (L : ℤ) := hql
      rw [hr]; simp only [base]; ring
    have hrhs :
        -((m'.val : ℤ) * ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ))) +
            (k.val : ℤ) * (a : ℤ) * ((n.val : ℤ) - (j.val : ℤ)) =
          (base + ((m.val : ℤ) - (k.val : ℤ)) * qn * (L : ℤ)) +
            (-(qm * ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)))) * (M : ℤ) := by
      have hm' : (m'.val : ℤ) = (m.val : ℤ) - (k.val : ℤ) + qm * (M : ℤ) := hqm
      have hn' : (n'.val : ℤ) * (a : ℤ) =
          ((n.val : ℤ) - (j.val : ℤ)) * (a : ℤ) + qn * (L : ℤ) := hqn
      simp only [base]
      linear_combination -((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)) * hm' +
        ((m.val : ℤ) - (k.val : ℤ)) * hn'
    rw [hlhs, hrhs, gaborPhase_add_mul_of_dvd hM0 hML, gaborPhase_add_mul hM0,
      gaborPhase_add_mul_of_dvd hM0 hML]
  rw [RCLike.inner_apply, gaborAtom_apply, gaborAtom_apply, hr_sub_j, hr_sub_n]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← gaborPhase_neg]
  linear_combination (g (circIdx hL ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ))) : ℂ) * (g l : ℂ) *
    hphase

/-- Time-index independence of the Gram matrix column (`eq:hkj`, Section 4):
`G((m, n), (k, j)) = h^{(k)}(m - k mod M, n - j mod N)`. -/
theorem gabor_gram_eq_modKernel {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (g : EuclideanSpace ℝ (Fin L))
    (m k : Fin M) (n j : Fin (L / a)) :
    Matrix.gram ℂ (gaborDict hL a M g) (m, n) (k, j) =
      gaborModKernel hL a M g k
        (circIdx hM ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) ((n.val : ℤ) - (j.val : ℤ))) := by
  rw [gabor_gram_eq_twisted_kernel hL ha hM haL hML, gaborModKernel_def,
    gaborModFactor_mod_time hL ha hM haL hML]

/-- Hard-thresholded 2D kernel: retains entries with magnitude strictly exceeding `ε`, setting all
other entries to `0`. -/
noncomputable def hardThresholdKernel {M N : ℕ} (ε : ℝ) (h : Fin M → Fin N → ℂ)
    (m : Fin M) (n : Fin N) : ℂ :=
  if ε < ‖h m n‖ then h m n else 0

theorem hardThresholdKernel_def {M N : ℕ} (ε : ℝ) (h : Fin M → Fin N → ℂ)
    (m : Fin M) (n : Fin N) :
    hardThresholdKernel ε h m n = if ε < ‖h m n‖ then h m n else 0 := by rfl

theorem gabor_gram_norm_eq_kernel_norm {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (g : EuclideanSpace ℝ (Fin L))
    (m k : Fin M) (n j : Fin (L / a)) :
    ‖Matrix.gram ℂ (gaborDict hL a M g) (m, n) (k, j)‖ =
      ‖gaborKernel hL a M g
        (circIdx hM ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) ((n.val : ℤ) - (j.val : ℤ)))‖ := by
  rw [gabor_gram_eq_twisted_kernel hL ha hM haL hML, norm_mul, gaborModFactor_norm, mul_one]

/-- Truncating the full Gabor Gram matrix at threshold `ε` agrees with shifting and modulating the
truncated kernel (`main.tex`, Section 4). -/
theorem gabor_hardThresholdGram_eq_twisted_truncated_kernel {L a M : ℕ}
    (hL : 0 < L) (ha : 0 < a) (hM : 0 < M) (haL : a ∣ L) (hML : M ∣ L)
    (ε : ℝ) (g : EuclideanSpace ℝ (Fin L)) (m k : Fin M) (n j : Fin (L / a)) :
    hardThresholdGram ε (gaborDict hL a M g) (m, n) (k, j) =
      hardThresholdKernel ε (gaborKernel hL a M g)
        (circIdx hM ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) ((n.val : ℤ) - (j.val : ℤ))) *
        gaborModFactor a M (k.val : ℤ) ((n.val : ℤ) - (j.val : ℤ)) := by
  rw [hardThresholdGram_apply, hardThresholdKernel_def,
    gabor_gram_norm_eq_kernel_norm hL ha hM haL hML,
    gabor_gram_eq_twisted_kernel hL ha hM haL hML]
  split_ifs <;> simp

/-- Time-index-independent form of the truncated Gabor Gram matrix in terms of the truncated
modulated kernel `h^{(k)}` (`eq:hkj`, `eq:fastkernupdate`). -/
theorem gabor_hardThresholdGram_eq_truncated_modKernel {L a M : ℕ}
    (hL : 0 < L) (ha : 0 < a) (hM : 0 < M) (haL : a ∣ L) (hML : M ∣ L)
    (ε : ℝ) (g : EuclideanSpace ℝ (Fin L)) (m k : Fin M) (n j : Fin (L / a)) :
    hardThresholdGram ε (gaborDict hL a M g) (m, n) (k, j) =
      hardThresholdKernel ε (gaborModKernel hL a M g k)
        (circIdx hM ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) ((n.val : ℤ) - (j.val : ℤ))) := by
  rw [gabor_hardThresholdGram_eq_twisted_truncated_kernel hL ha hM haL hML,
    hardThresholdKernel_def, hardThresholdKernel_def, gaborModKernel_norm, gaborModKernel_def,
    gaborModFactor_mod_time hL ha hM haL hML]
  split_ifs <;> simp

/-- Fast approximate CDMP residual update (`eq:fastkernupdate`, Section 4): subtracting the `(k, j)`
column of `G_ε` weighted by `c` subtracts the shifted, modulated, truncated kernel. -/
theorem gabor_fast_residual_update_eq {L a M : ℕ}
    (hL : 0 < L) (ha : 0 < a) (hM : 0 < M) (haL : a ∣ L) (hML : M ∣ L)
    (ε : ℝ) (g : EuclideanSpace ℝ (Fin L))
    (ϱ : EuclideanSpace ℂ (Fin M × Fin (L / a))) (c : ℂ)
    (m k : Fin M) (n j : Fin (L / a)) :
    (ϱ - c • matMulEuclidean (hardThresholdGram ε (gaborDict hL a M g))
      (EuclideanSpace.single (k, j) 1)) (m, n) =
      ϱ (m, n) - c * (hardThresholdKernel ε (gaborKernel hL a M g)
        (circIdx hM ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) ((n.val : ℤ) - (j.val : ℤ))) *
        gaborModFactor a M (k.val : ℤ) ((n.val : ℤ) - (j.val : ℤ))) := by
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, matMulEuclidean_single, one_mul]
  rw [gabor_hardThresholdGram_eq_twisted_truncated_kernel hL ha hM haL hML]

end TwistedConvolutionKernel

section PeriodicitySymmetryAndLocality

/-- `lcm(a, M) / a` periodicity of the modulation factor in the frequency index `k`
(`main.tex`, Section 4.1). -/
theorem gaborModFactor_periodic {a M : ℕ} (hM : 0 < M) (k n : ℤ) :
    gaborModFactor a M (k + ((Nat.lcm a M / a : ℕ) : ℤ)) n = gaborModFactor a M k n := by
  rw [gaborModFactor_def, gaborModFactor_def]
  have hdiv : ((Nat.lcm a M / a : ℕ) : ℤ) * (a : ℤ) = (Nat.lcm a M : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left a M)
  rw [show (k + ((Nat.lcm a M / a : ℕ) : ℤ)) * (a : ℤ) * n =
        k * (a : ℤ) * n + n * (Nat.lcm a M : ℤ) by linear_combination n * hdiv,
    gaborPhase_add_mul_of_dvd (Nat.ne_of_gt hM) (Nat.dvd_lcm_right a M)]

theorem gaborModFactor_mod_period {a M : ℕ} (hM : 0 < M) (k : ℕ) (n : ℤ) :
    gaborModFactor a M ((k % (Nat.lcm a M / a) : ℕ) : ℤ) n = gaborModFactor a M (k : ℤ) n := by
  set P : ℕ := Nat.lcm a M / a
  have hPa : (P : ℤ) * (a : ℤ) = (Nat.lcm a M : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left a M)
  have hk_cast : (k : ℤ) = ((k % P : ℕ) : ℤ) + (P : ℤ) * ((k / P : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div k P).symm
  rw [gaborModFactor_def, gaborModFactor_def,
    show (k : ℤ) * (a : ℤ) * n =
      ((k % P : ℕ) : ℤ) * (a : ℤ) * n + (((k / P : ℕ) : ℤ) * n) * (Nat.lcm a M : ℤ) by
      linear_combination (a : ℤ) * n * hk_cast + ((k / P : ℕ) : ℤ) * n * hPa,
    gaborPhase_add_mul_of_dvd (Nat.ne_of_gt hM) (Nat.dvd_lcm_right a M)]

/-- When `a ∣ M`, the modulation period simplifies to `M / a` (`main.tex`, Section 4.1). -/
theorem gaborModFactor_period_of_dvd {a M : ℕ} (haM : a ∣ M) :
    Nat.lcm a M / a = M / a := by
  rw [Nat.dvd_antisymm (Nat.lcm_dvd haM (dvd_refl M)) (Nat.dvd_lcm_right a M)]

/-- The modulated Gabor kernel `h^{(k)}` depends on `k` only modulo `lcm(a, M) / a`. -/
theorem gaborModKernel_periodic {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (k₁ k₂ m : Fin M) (n : Fin (L / a))
    (hk : k₁.val % (Nat.lcm a M / a) = k₂.val % (Nat.lcm a M / a)) :
    gaborModKernel hL a M g k₁ m n = gaborModKernel hL a M g k₂ m n := by
  rw [gaborModKernel_def, gaborModKernel_def,
    ← gaborModFactor_mod_period hM k₁.val (n.val : ℤ),
    ← gaborModFactor_mod_period hM k₂.val (n.val : ℤ), hk]

/-- Vertical (frequency-axis) conjugate symmetry of the Gabor kernel for any real window `g`:
`h(-m mod M, n) = conj(h(m, n))` (`main.tex`, Section 4.1). -/
theorem gaborKernel_neg_freq {L a M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (g : EuclideanSpace ℝ (Fin L)) (m : Fin M) (n : Fin (L / a)) :
    gaborKernel hL a M g (circIdx hM (-(m.val : ℤ))) n =
      star (gaborKernel hL a M g m n) := by
  obtain ⟨q, hq⟩ := exists_circIdx_val_eq_add_mul hM (-(m.val : ℤ))
  rw [gaborKernel_eq_sum, gaborKernel_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_mul', star_mul', ← gaborPhase_neg, neg_neg]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [show -(((circIdx hM (-(m.val : ℤ))).val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) =
        (m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)) +
          (-(q * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)))) * (M : ℤ) by rw [hq]; ring,
    gaborPhase_add_mul (Nat.ne_of_gt hM)]

/-- Horizontal (time-axis) conjugate symmetry of the Gabor kernel for any circularly even real
window `g`: `h(m, -n mod N) = conj(h(m, n))` (`main.tex`, Section 4.1). -/
theorem gaborKernel_neg_time_of_even {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (haL : a ∣ L)
    (hML : M ∣ L) {g : EuclideanSpace ℝ (Fin L)}
    (heven : ∀ l : Fin L, g (circIdx hL (-(l.val : ℤ))) = g l)
    (m : Fin M) (n : Fin (L / a)) :
    gaborKernel hL a M g m
      (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) (-(n.val : ℤ))) =
      star (gaborKernel hL a M g m n) := by
  set hN : 0 < L / a := Nat.div_pos (Nat.le_of_dvd hL haL) ha
  set n' : Fin (L / a) := circIdx hN (-(n.val : ℤ))
  obtain ⟨qn, hqn⟩ := exists_circIdx_div_mul_eq hL ha haL (-(n.val : ℤ))
  rw [gaborKernel_eq_sum, gaborKernel_eq_sum, star_sum, ← Equiv.sum_comp (circNegPerm hL)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  set r : Fin L := circNegPerm hL l
  have hshift :
      g (circIdx hL ((r.val : ℤ) - (n'.val : ℤ) * (a : ℤ))) =
        g (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) := by
    have hidx :
        circIdx hL ((r.val : ℤ) - (n'.val : ℤ) * (a : ℤ)) =
          circIdx hL (-((circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))).val : ℤ)) := by
      rw [circIdx_neg_circIdx]
      change circIdx hL (((circIdx hL (-(l.val : ℤ))).val : ℤ) - (n'.val : ℤ) * (a : ℤ)) = _
      rw [circIdx_sub_circIdx,
        show -(l.val : ℤ) - (n'.val : ℤ) * (a : ℤ) =
          -((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)) - qn * (L : ℤ) by linear_combination -hqn,
        circIdx_sub_mul]
    rw [hidx, heven]
  obtain ⟨ql, hql⟩ := exists_circIdx_val_eq_add_mul hL (-(l.val : ℤ))
  have hphase :
      gaborPhase M (-((m.val : ℤ) * ((r.val : ℤ) - (n'.val : ℤ) * (a : ℤ)))) =
        gaborPhase M ((m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) := by
    have hr : (r.val : ℤ) = -(l.val : ℤ) + ql * (L : ℤ) := hql
    have hn' : (n'.val : ℤ) * (a : ℤ) = -(n.val : ℤ) * (a : ℤ) + qn * (L : ℤ) := hqn
    rw [show -((m.val : ℤ) * ((r.val : ℤ) - (n'.val : ℤ) * (a : ℤ))) =
          (m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ)) +
            ((m.val : ℤ) * (qn - ql)) * (L : ℤ) by rw [hr, hn']; ring,
      gaborPhase_add_mul_of_dvd (Nat.ne_of_gt (Fin.pos m)) hML]
  have hgr : g r = g l := heven l
  rw [star_mul', star_mul', ← gaborPhase_neg, neg_neg, hgr, hshift, hphase]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- Joint time-frequency reflection identity for any real window `g` (from Hermitian symmetry of
the Gram matrix): `h(-m mod M, -n mod N) = conj(h(m, n)) * exp(2πi m (a / M) n)`. -/
theorem gaborKernel_neg_both {L a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) :
    gaborKernel hL a M g
        (circIdx hM (-(m.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) (-(n.val : ℤ))) =
      star (gaborKernel hL a M g m n) * gaborModFactor a M (m.val : ℤ) (n.val : ℤ) := by
  set hN : 0 < L / a := Nat.div_pos (Nat.le_of_dvd hL haL) ha
  have hsymm :
      star (gaborKernel hL a M g m n) =
        Matrix.gram ℂ (gaborDict hL a M g) (⟨0, hM⟩, ⟨0, hN⟩) (m, n) := by
    rw [gaborKernel_eq_gram_zero hL hM hN, Matrix.gram_apply, Matrix.gram_apply,
      Complex.star_def, inner_conj_symm]
  have htwist := gabor_gram_eq_twisted_kernel hL ha hM haL hML g ⟨0, hM⟩ m ⟨0, hN⟩ n
  simp only [Nat.cast_zero, zero_sub] at htwist
  rw [hsymm, htwist, mul_assoc]
  have hone :
      gaborModFactor a M (m.val : ℤ) (-(n.val : ℤ)) *
        gaborModFactor a M (m.val : ℤ) (n.val : ℤ) = 1 := by
    rw [gaborModFactor_def, gaborModFactor_def, ← gaborPhase_add,
      show (m.val : ℤ) * (a : ℤ) * -(n.val : ℤ) + (m.val : ℤ) * (a : ℤ) * (n.val : ℤ) = 0 by ring,
      gaborPhase_zero]
  rw [hone, mul_one]

/-- If `g` and its circular shift by `n * a` have disjoint supports, then `h(m, n) = 0`. -/
theorem gaborKernel_eq_zero_of_disjoint_support {L a M : ℕ} (hL : 0 < L)
    (g : EuclideanSpace ℝ (Fin L)) (m : Fin M) (n : Fin (L / a))
    (hdisj : ∀ l : Fin L,
      g l = 0 ∨ g (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))) = 0) :
    gaborKernel hL a M g m n = 0 := by
  rw [gaborKernel_eq_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases hdisj l with hl | hshift
  · simp [hl]
  · simp [hshift]

/-- Support locality corollary (Section 4.1): if `g` is supported in `{l | l < L_w}` with
`L_w ≤ n * a` and `n * a + L_w ≤ L`, then `h(m, n) = 0` for every frequency index `m`. -/
theorem gaborKernel_eq_zero_of_window_support {L a M L_w : ℕ} (hL : 0 < L)
    {g : EuclideanSpace ℝ (Fin L)} (hsupp : ∀ l : Fin L, L_w ≤ l.val → g l = 0)
    (m : Fin M) (n : Fin (L / a)) (hlo : L_w ≤ n.val * a) (hhi : n.val * a + L_w ≤ L) :
    gaborKernel hL a M g m n = 0 := by
  refine gaborKernel_eq_zero_of_disjoint_support hL g m n fun l ↦ ?_
  by_cases hl : L_w ≤ l.val
  · exact Or.inl (hsupp l hl)
  · right
    apply hsupp
    have hloZ : (L_w : ℤ) ≤ (n.val : ℤ) * (a : ℤ) := by exact_mod_cast hlo
    have hhiZ : (n.val : ℤ) * (a : ℤ) + (L_w : ℤ) ≤ (L : ℤ) := by exact_mod_cast hhi
    have hge : (L_w : ℤ) ≤ ((circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (a : ℤ))).val : ℤ) := by
      rw [circIdx_val_int,
        show (l.val : ℤ) - (n.val : ℤ) * (a : ℤ) =
          ((L : ℤ) + (l.val : ℤ) - (n.val : ℤ) * (a : ℤ)) + (-1) * (L : ℤ) by ring,
        Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    exact_mod_cast hge

end PeriodicitySymmetryAndLocality

end

end Papers.arxiv_2202_12380
