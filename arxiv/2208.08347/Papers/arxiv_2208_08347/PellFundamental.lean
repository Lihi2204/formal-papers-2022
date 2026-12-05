module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yoshinori Kanamura and Hyuga Yoshizaki, "Some periodic integer continued fraction expansions of
sqrt(m) and application to the Pell equations", arXiv:2208.08347 (v1),
https://arxiv.org/abs/2208.08347. Original paper copyright (c) 2022 Yoshinori Kanamura and Hyuga
Yoshizaki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.NumberTheory.Zsqrtd.SignedPell

/-!
# Fundamental Solutions of the Signed Pell Equation and RPCF Expansions of `√m`

Formalizes the group-theoretic definition of fundamental solutions of $x^2 - m y^2 = \pm 1$ for
positive non-square integers $m$ ($2 \le m$, `¬ IsSquare m`), their equivalence with the minimal
positive signed Pell solution `(Pell.fundX m, Pell.fundY m)` up to sign, and the classical regular
periodic continued fraction (RPCF) algorithm giving a fundamental solution from the $(l - 1)$-th
convergent of $\sqrt{m}$.

## Main declarations

- **Unit group isomorphism and fundamental solutions**: `fundZsqrtdUnit`, `zsqrtdUnitsMulEquiv`,
  `IsFundamentalSignedPell`, `isFundamentalSignedPell_iff_exists_mulEquiv`,
  `isFundamentalSignedPell_iff_abs_eq`, `isFundamentalSignedPell_iff_closure`,
  `IsFundamentalSignedPell.isSignedPellSolution`, `IsFundamentalSignedPell.neg_left`,
  `IsFundamentalSignedPell.neg_right`, `IsFundamentalSignedPell.abs`,
  `isFundamentalSignedPell_fund`, `isFundamentalSignedPell_of_y_eq_one`,
  `not_isFundamentalSignedPell_of_gt_fundY`, `not_isFundamentalSignedPell_of_smaller_sol`.
- **Classical RPCF expansion of $\sqrt{m}$ and fundamental-solution algorithm**: `sqrtPQ`,
  `sqrtDigit`, `sqrtPeriod`, `one_le_sqrtQ`, `sqrtQ_dvd_sub_sq`, `sqrtPQ_reduced`,
  `floor_sqrtCompleteQuot_eq_sqrtDigit`, `sqrtCompleteQuot_eq_add_inv`, `one_le_sqrtDigit_succ`,
  `cfDigit_fract_sqrt_eq_sqrtDigit`, `continuantMatrix_sqrtDigit_pell_eq`,
  `convergent_sqrt_num_eq`, `convergent_sqrt_den_eq`, `exists_sqrtQ_eq_one`,
  `sqrtPQ_add_sqrtPeriod`, `sqrtDigit_add_sqrtPeriod`, `sqrtPeriod_le_of_periodic`,
  `continuantMatrix_sqrtDigit_sqrtPeriod_eq_fund`, `isFundamentalSignedPell_sqrt_rpcf`,
  `isFundamentalSignedPell_of_rpcf_sqrt`.

## Source correspondence

- `contifrac_third_draft_ver2.tex` (Section 2.1):
  - Unit group isomorphism $\mathbb{Z}[\sqrt{m}]^\times \cong \mathbb{Z}/2\mathbb{Z} \oplus
    \mathbb{Z}$ and Definition 2.1 (fundamental solutions): `zsqrtdUnitsMulEquiv`,
    `IsFundamentalSignedPell`, `isFundamentalSignedPell_iff_exists_mulEquiv`,
    `isFundamentalSignedPell_iff_abs_eq`, `isFundamentalSignedPell_iff_closure`.
  - Classical RPCF periodicity of $\sqrt{m}$ and Definition 2.2 (convergents): `sqrtPQ`,
    `sqrtDigit`, `sqrtPeriod`, `sqrtDigit_add_sqrtPeriod`, `sqrtPeriod_le_of_periodic`,
    `convergent_sqrt_num_eq`, `convergent_sqrt_den_eq`.
  - Proposition 2.3: `isFundamentalSignedPell_sqrt_rpcf`,
    `isFundamentalSignedPell_of_rpcf_sqrt`.
-/

public section

open Pell

namespace Papers.arxiv_2208_08347

private lemma irrational_sqrt_of {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    Irrational (Real.sqrt m) :=
  (irrational_sqrt_intCast_iff_of_nonneg (by omega)).mpr hsq

private lemma one_lt_sqrt_of {m : ℤ} (hm : 2 ≤ m) : (1 : ℝ) < Real.sqrt m := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < m))

private lemma sqrt_sq_of {m : ℤ} (hm : 2 ≤ m) : Real.sqrt m ^ 2 = (m : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ m))

private lemma int_eq_one_or_neg_one_of_mul_eq_one {a b : ℤ} (h : a * b = 1) :
    a = 1 ∨ a = -1 :=
  Int.isUnit_iff.mp ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

/-! ### Unit Group Isomorphism and Fundamental Signed Pell Solutions -/

section UnitGroup

/-- The fundamental unit $x_1(m) + y_1(m)\sqrt{m} \in (\mathbb{Z}[\sqrt{m}])^\times$ for
non-square $m \ge 2$. -/
noncomputable def fundZsqrtdUnit {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) : (ℤ√m)ˣ :=
  (isUnit_fundZsqrtd hm hsq).unit

/-- Definitional formula for `fundZsqrtdUnit`. -/
theorem fundZsqrtdUnit_def {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    fundZsqrtdUnit hm hsq = (isUnit_fundZsqrtd hm hsq).unit := by rfl

/-- Underlying `ℤ√m` value of `Pell.fundZsqrtdUnit`. -/
@[simp, grind =]
theorem fundZsqrtdUnit_val {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (fundZsqrtdUnit hm hsq : ℤ√m) = fundZsqrtd m :=
  (isUnit_fundZsqrtd hm hsq).unit_spec

/-- Explicit inverse coordinates of `Pell.fundZsqrtdUnit` in `ℤ√m`. -/
theorem fundZsqrtdUnit_inv_val {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (((fundZsqrtdUnit hm hsq)⁻¹ : (ℤ√m)ˣ) : ℤ√m) =
      ⟨fundSign m * fundX m, -(fundSign m * fundY m)⟩ := by
  set w : ℤ√m := ⟨fundSign m * fundX m, -(fundSign m * fundY m)⟩
  have hmul : (fundZsqrtdUnit hm hsq : ℤ√m) * w = 1 := by
    ext
    · simp only [fundZsqrtdUnit_val, Zsqrtd.re_mul, re_fundZsqrtd, im_fundZsqrtd, Zsqrtd.re_one, w]
      linear_combination fundSign m * (fundSign_def m).symm + fundSign_sq hm hsq
    · simp only [fundZsqrtdUnit_val, Zsqrtd.im_mul, re_fundZsqrtd, im_fundZsqrtd, Zsqrtd.im_one, w]
      ring
  have h1 : (((fundZsqrtdUnit hm hsq)⁻¹ : (ℤ√m)ˣ) : ℤ√m) *
      ((fundZsqrtdUnit hm hsq : ℤ√m) * w) =
      (((fundZsqrtdUnit hm hsq)⁻¹ : (ℤ√m)ˣ) : ℤ√m) * 1 :=
    congrArg _ hmul
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at h1
  exact h1.symm

private noncomputable def zsqrtdRealHom {m : ℤ} (hm : 2 ≤ m) : ℤ√m →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt m, by rw [← sq, sqrt_sq_of hm]⟩

private lemma zsqrtdRealHom_apply {m : ℤ} (hm : 2 ≤ m) (z : ℤ√m) :
    zsqrtdRealHom hm z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt m := by
  simp [zsqrtdRealHom]

private lemma zsqrtdRealHom_injective {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    Function.Injective (zsqrtdRealHom hm) := by
  intro z w hzw
  rw [zsqrtdRealHom_apply, zsqrtdRealHom_apply] at hzw
  have him : z.im = w.im := by
    by_contra hne
    have hsub : (z.im : ℝ) - w.im ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    refine irrational_sqrt_of hm hsq ⟨((w.re - z.re : ℤ) : ℚ) / ((z.im - w.im : ℤ) : ℚ), ?_⟩
    push_cast; rw [div_eq_iff hsub]; linarith
  exact Zsqrtd.ext (by rw [him] at hzw; exact_mod_cast (by linarith : (z.re : ℝ) = w.re)) him

private lemma neg_one_pow_zmod_add {G : Type*} [Ring G] (a b : ZMod 2) :
    (-1 : Gˣ) ^ (a + b).val = (-1 : Gˣ) ^ a.val * (-1 : Gˣ) ^ b.val := by
  fin_cases a <;> fin_cases b
  · change (-1 : Gˣ) ^ ((0 : ZMod 2) + 0).val =
      (-1 : Gˣ) ^ (0 : ZMod 2).val * (-1 : Gˣ) ^ (0 : ZMod 2).val
    simp [show (0 : ZMod 2).val = 0 by decide]
  · change (-1 : Gˣ) ^ ((0 : ZMod 2) + 1).val =
      (-1 : Gˣ) ^ (0 : ZMod 2).val * (-1 : Gˣ) ^ (1 : ZMod 2).val
    simp [show (0 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
  · change (-1 : Gˣ) ^ ((1 : ZMod 2) + 0).val =
      (-1 : Gˣ) ^ (1 : ZMod 2).val * (-1 : Gˣ) ^ (0 : ZMod 2).val
    simp [show (0 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
  · change (-1 : Gˣ) ^ ((1 : ZMod 2) + 1).val =
      (-1 : Gˣ) ^ (1 : ZMod 2).val * (-1 : Gˣ) ^ (1 : ZMod 2).val
    simp [show ((1 : ZMod 2) + 1).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]

/-- Group isomorphism $(\mathbb{Z}[\sqrt{m}])^\times \simeq^* \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}$ (written multiplicatively) for non-square $m \ge 2$, sending $(-1)^\varepsilon z_1^k$
to $(\varepsilon, k)$. -/
noncomputable def zsqrtdUnitsMulEquiv {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (ℤ√m)ˣ ≃* (Multiplicative (ZMod 2) × Multiplicative ℤ) :=
  (MulEquiv.ofBijective
    ({ toFun := fun x ↦ (-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd x.1).val *
        fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd x.2)
       map_one' := by simp
       map_mul' := fun x y ↦ by
         simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
         rw [neg_one_pow_zmod_add]
         ac_rfl } :
      (Multiplicative (ZMod 2) × Multiplicative ℤ) →* (ℤ√m)ˣ)
    (by
      let f : (Multiplicative (ZMod 2) × Multiplicative ℤ) →* (ℤ√m)ˣ :=
        { toFun := fun x ↦ (-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd x.1).val *
            fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd x.2)
          map_one' := by simp
          map_mul' := fun x y ↦ by
            simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
            rw [neg_one_pow_zmod_add]; ac_rfl }
      change Function.Bijective f
      let φ := zsqrtdRealHom hm
      have hφ_fund : φ (fundZsqrtdUnit hm hsq : ℤ√m) = fundUnit m := by
        simp [φ, zsqrtdRealHom_apply, fundUnit_def]
      have hφ_zpow : ∀ k : ℤ, φ ((fundZsqrtdUnit hm hsq ^ k : (ℤ√m)ˣ) : ℤ√m) = fundUnit m ^ k :=
        fun k ↦ by
          have hz :=
            congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) (fundZsqrtdUnit hm hsq) k)
          rw [Units.val_zpow_eq_zpow_val] at hz
          change φ ((fundZsqrtdUnit hm hsq ^ k : (ℤ√m)ˣ) : ℤ√m) =
            (φ (fundZsqrtdUnit hm hsq : ℤ√m)) ^ k at hz
          rwa [hφ_fund] at hz
      have hz1 : (1 : ZMod 2).val = 1 := by decide
      refine ⟨(injective_iff_map_eq_one f).mpr fun ⟨a, b⟩ hab ↦ ?_, fun u ↦ ?_⟩
      · obtain ⟨ε, rfl⟩ := Multiplicative.ofAdd.surjective a
        obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective b
        have hval := congrArg (fun u : (ℤ√m)ˣ ↦ φ (u : ℤ√m)) hab
        simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mul,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_mul, map_pow, map_neg,
          map_one, hφ_zpow] at hval
        have hpos : 0 < fundUnit m ^ k := zpow_pos (fundUnit_pos hm hsq) k
        have hε : ε = 0 := by
          fin_cases ε
          · rfl
          · change (-1 : ℝ) ^ (1 : ZMod 2).val * fundUnit m ^ k = 1 at hval
            rw [hz1, pow_one] at hval; linarith
        have hk : k = 0 := by
          rw [hε] at hval
          simp only [ZMod.val_zero, pow_zero, one_mul] at hval
          exact (zpow_right_strictMono₀ (one_lt_fundUnit hm hsq)).injective (by simpa using hval)
        simp [hε, hk]
      · have hmul_inv : ∀ w : (ℤ√m)ˣ, φ (w : ℤ√m) * φ (((w⁻¹ : (ℤ√m)ˣ) : ℤ√m)) = 1 := fun w ↦ by
          rw [← map_mul, ← Units.val_mul]; simp
        have hφ_ne : φ (u : ℤ√m) ≠ 0 := fun h0 ↦ by
          have := hmul_inv u; rw [h0, zero_mul] at this; norm_num at this
        have hgt1 : ∀ w : (ℤ√m)ˣ, 1 < φ (w : ℤ√m) → ∃ k : ℕ, w = fundZsqrtdUnit hm hsq ^ k := by
          intro w hw
          have hsol := Zsqrtd.isUnit_iff_isSignedPellSolution.mp w.isUnit
          rw [zsqrtdRealHom_apply] at hw
          obtain ⟨k, _, hxk, hyk⟩ := (isSignedPellSolution_pos_iff_exists_pell hm hsq).mp
            ⟨hsol.x_pos_of_add_sqrt_gt_one (by omega) hw,
              hsol.y_pos_of_add_sqrt_gt_one (by omega) hw, hsol⟩
          exact ⟨k, Units.ext (Zsqrtd.ext (by simpa [pellX_def] using hxk)
            (by simpa [pellY_def] using hyk))⟩
        have hpos_unit : ∀ w : (ℤ√m)ˣ, 0 < φ (w : ℤ√m) →
            ∃ k : ℤ, w = fundZsqrtdUnit hm hsq ^ k := by
          intro w hw
          rcases lt_trichotomy (φ (w : ℤ√m)) 1 with hlt | heq | hgt
          · obtain ⟨k, hk⟩ := hgt1 w⁻¹ (by nlinarith [hmul_inv w])
            exact ⟨-(k : ℤ), by rw [zpow_neg, zpow_natCast, ← hk, inv_inv]⟩
          · exact ⟨0, Units.ext (zsqrtdRealHom_injective hm hsq (by simpa using heq))⟩
          · obtain ⟨k, hk⟩ := hgt1 w hgt; exact ⟨k, by simpa using hk⟩
        rcases lt_or_gt_of_ne hφ_ne with hneg | hpos
        · obtain ⟨k, hk⟩ := hpos_unit (-u) (by simpa [φ] using hneg)
          exact ⟨(Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd k), by
            simp [f, hz1, ← hk]⟩
        · obtain ⟨k, hk⟩ := hpos_unit u hpos
          exact ⟨(1, Multiplicative.ofAdd k), by simp [f, ← hk]⟩)).symm

/-- Inverse evaluation formula for `zsqrtdUnitsMulEquiv`. -/
@[simp]
theorem zsqrtdUnitsMulEquiv_symm_apply {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (x : Multiplicative (ZMod 2) × Multiplicative ℤ) :
    (zsqrtdUnitsMulEquiv hm hsq).symm x =
      (-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd x.1).val *
        fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd x.2) := by rfl

/-- Forward evaluation of `Pell.zsqrtdUnitsMulEquiv` on $(-1)^\varepsilon z_1^k$. -/
theorem zsqrtdUnitsMulEquiv_pow_mul_zpow {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (ε : ZMod 2) (k : ℤ) :
    zsqrtdUnitsMulEquiv hm hsq ((-1 : (ℤ√m)ˣ) ^ ε.val * fundZsqrtdUnit hm hsq ^ k) =
      (Multiplicative.ofAdd ε, Multiplicative.ofAdd k) := by
  have h : (-1 : (ℤ√m)ˣ) ^ ε.val * fundZsqrtdUnit hm hsq ^ k =
      (zsqrtdUnitsMulEquiv hm hsq).symm (Multiplicative.ofAdd ε, Multiplicative.ofAdd k) := by
    rw [zsqrtdUnitsMulEquiv_symm_apply]; rfl
  rw [h]
  exact (zsqrtdUnitsMulEquiv hm hsq).apply_symm_apply _

/-- `Pell.zsqrtdUnitsMulEquiv` sends $-1$ to $(\mathrm{ofAdd}\,1, 1)$. -/
@[simp]
theorem zsqrtdUnitsMulEquiv_neg_one {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    zsqrtdUnitsMulEquiv hm hsq (-1) = (Multiplicative.ofAdd (1 : ZMod 2), 1) := by
  simpa [show (1 : ZMod 2).val = 1 by decide] using zsqrtdUnitsMulEquiv_pow_mul_zpow hm hsq 1 0

/-- `Pell.zsqrtdUnitsMulEquiv` sends `Pell.fundZsqrtdUnit` to $(1, \mathrm{ofAdd}\,1)$. -/
@[simp]
theorem zsqrtdUnitsMulEquiv_fundZsqrtdUnit {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    zsqrtdUnitsMulEquiv hm hsq (fundZsqrtdUnit hm hsq) = (1, Multiplicative.ofAdd (1 : ℤ)) := by
  simpa using zsqrtdUnitsMulEquiv_pow_mul_zpow hm hsq 0 1

private lemma eq_one_of_sq_eq_one_mulInt {x : Multiplicative ℤ} (h : x * x = 1) : x = 1 := by
  have hadd : Multiplicative.toAdd x + Multiplicative.toAdd x = 0 := by
    simpa [← toAdd_mul] using congrArg Multiplicative.toAdd h
  simpa using congrArg Multiplicative.ofAdd (by omega : Multiplicative.toAdd x = 0)

private lemma snd_mulEquiv_zmod2_prod_int
    (f : (Multiplicative (ZMod 2) × Multiplicative ℤ) ≃*
      (Multiplicative (ZMod 2) × Multiplicative ℤ)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ (a : ZMod 2) (k : ℤ),
        (f (Multiplicative.ofAdd a, Multiplicative.ofAdd k)).2 = Multiplicative.ofAdd (s * k) := by
  let t : Multiplicative (ZMod 2) × Multiplicative ℤ := (Multiplicative.ofAdd (1 : ZMod 2), 1)
  have ht2 : t * t = 1 := Prod.ext
    (show Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2) by decide)
    (mul_one 1)
  have hft : (f t).2 = 1 := eq_one_of_sq_eq_one_mulInt <| by
    simpa using congrArg Prod.snd (by rw [← map_mul, ht2, map_one] : f t * f t = 1)
  have hfst : ∀ a : ZMod 2, (f (Multiplicative.ofAdd a, 1)).2 = 1 := fun a ↦ by
    fin_cases a
    · change (f 1).2 = 1; simp
    · exact hft
  let g : Multiplicative (ZMod 2) × Multiplicative ℤ := (1, Multiplicative.ofAdd (1 : ℤ))
  set s : ℤ := Multiplicative.toAdd (f g).2
  have hform : ∀ (a : ZMod 2) (k : ℤ),
      (f (Multiplicative.ofAdd a, Multiplicative.ofAdd k)).2 = Multiplicative.ofAdd (s * k) := by
    intro a k
    have hsplit : (Multiplicative.ofAdd a, Multiplicative.ofAdd k) =
        (Multiplicative.ofAdd a, 1) * g ^ k := by
      ext <;> simp [g, ← ofAdd_zsmul]
    rw [hsplit, map_mul, map_zpow, Prod.snd_mul, hfst a, one_mul]
    change ((f g).2) ^ k = Multiplicative.ofAdd (s * k)
    rw [show (f g).2 = Multiplicative.ofAdd s from (ofAdd_toAdd _).symm, ← ofAdd_zsmul,
      zsmul_eq_mul, mul_comm]
    rfl
  obtain ⟨⟨a, b⟩, hab⟩ := f.surjective (1, Multiplicative.ofAdd (1 : ℤ))
  have hsk : s * Multiplicative.toAdd b = 1 := by
    have h := hform (Multiplicative.toAdd a) (Multiplicative.toAdd b)
    simp only [ofAdd_toAdd] at h
    rw [congrArg Prod.snd hab] at h
    exact Multiplicative.ofAdd.injective h.symm
  exact ⟨s, int_eq_one_or_neg_one_of_mul_eq_one hsk, hform⟩

/-- A pair $(u, v) \in \mathbb{Z}^2$ is a **fundamental solution** of $x^2 - m y^2 = \pm 1$ for
positive non-square $m$ (`2 ≤ m` and `¬ IsSquare m`) if `2 ≤ m`, `¬ IsSquare m`, $(u, v)$ solves
the equation, and $u + v\sqrt{m} \in (\mathbb{Z}[\sqrt{m}])^\times$ maps to an element with second
coordinate $\pm 1$ under every isomorphism
$(\mathbb{Z}[\sqrt{m}])^\times \simeq^* \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$. -/
def IsFundamentalSignedPell (m u v : ℤ) : Prop :=
  2 ≤ m ∧ ¬ IsSquare m ∧
    ∃ h : IsSignedPellSolution m u v,
      ∀ e : (ℤ√m)ˣ ≃* (Multiplicative (ZMod 2) × Multiplicative ℤ),
        let z : (ℤ√m)ˣ :=
          (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr h).unit
        (e z).2 = Multiplicative.ofAdd (1 : ℤ) ∨
          (e z).2 = Multiplicative.ofAdd (-1 : ℤ)

/-- Definitional formula for `IsFundamentalSignedPell`. -/
theorem isFundamentalSignedPell_def (m u v : ℤ) :
    IsFundamentalSignedPell m u v =
      (2 ≤ m ∧ ¬ IsSquare m ∧
        ∃ h : IsSignedPellSolution m u v,
          ∀ e : (ℤ√m)ˣ ≃* (Multiplicative (ZMod 2) × Multiplicative ℤ),
            let z : (ℤ√m)ˣ :=
              (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr h).unit
            (e z).2 = Multiplicative.ofAdd (1 : ℤ) ∨
              (e z).2 = Multiplicative.ofAdd (-1 : ℤ)) := by
  rfl

/-- Characterizing equivalence for `IsFundamentalSignedPell`. -/
theorem isFundamentalSignedPell_iff {m u v : ℤ} :
    IsFundamentalSignedPell m u v ↔
      2 ≤ m ∧ ¬ IsSquare m ∧
        ∃ h : IsSignedPellSolution m u v,
          ∀ e : (ℤ√m)ˣ ≃* (Multiplicative (ZMod 2) × Multiplicative ℤ),
            let z : (ℤ√m)ˣ :=
              (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr h).unit
            (e z).2 = Multiplicative.ofAdd (1 : ℤ) ∨
              (e z).2 = Multiplicative.ofAdd (-1 : ℤ) := by
  rfl

/-- Every fundamental signed Pell solution solves $x^2 - m y^2 = \pm 1$. -/
theorem IsFundamentalSignedPell.isSignedPellSolution {m u v : ℤ}
    (h : IsFundamentalSignedPell m u v) : IsSignedPellSolution m u v := h.2.2.1

private lemma snd_mulEquiv_neg_one {m : ℤ}
    (e : (ℤ√m)ˣ ≃* (Multiplicative (ZMod 2) × Multiplicative ℤ)) : (e (-1)).2 = 1 :=
  eq_one_of_sq_eq_one_mulInt <| by
    simpa using congrArg Prod.snd (by rw [← map_mul, neg_one_mul, neg_neg, map_one] :
      e (-1) * e (-1) = 1)

/-- Negating the $y$-coordinate preserves `Pell.IsFundamentalSignedPell`. -/
theorem IsFundamentalSignedPell.neg_right {m u v : ℤ}
    (h : IsFundamentalSignedPell m u v) : IsFundamentalSignedPell m u (-v) := by
  obtain ⟨hm, hsq, hsol, hall⟩ := h
  refine ⟨hm, hsq, hsol.neg_right, fun e ↦ ?_⟩
  dsimp only
  set z : (ℤ√m)ˣ := (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr hsol).unit
  set z' : (ℤ√m)ˣ :=
    (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, -v⟩).mpr hsol.neg_right).unit
  have hmul : (z : ℤ√m) * (z' : ℤ√m) = ⟨u ^ 2 - m * v ^ 2, 0⟩ := by
    ext <;> simp only [z, z', IsUnit.unit_spec, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  have hinv_or : ((e z).2)⁻¹ = Multiplicative.ofAdd (1 : ℤ) ∨
      ((e z).2)⁻¹ = Multiplicative.ofAdd (-1 : ℤ) := by
    rcases hall e with h1 | h1 <;> rw [h1, ← ofAdd_neg]
    · exact Or.inr rfl
    · exact Or.inl (by simp)
  rcases hsol with h1 | h1
  · have hz' : z' = z⁻¹ :=
      eq_inv_of_mul_eq_one_right (Units.ext (by rw [Units.val_mul, hmul, h1]; rfl))
    rw [hz', map_inv]; exact hinv_or
  · have hz' : z' = (-1) * z⁻¹ := by
      have : z * z' = -1 := Units.ext (by rw [Units.val_mul, hmul, h1]; rfl)
      simpa [mul_comm] using congrArg (z⁻¹ * ·) this
    rw [hz', map_mul, Prod.snd_mul, snd_mulEquiv_neg_one e, one_mul, map_inv]
    exact hinv_or

/-- Negating the $x$-coordinate preserves `Pell.IsFundamentalSignedPell`. -/
theorem IsFundamentalSignedPell.neg_left {m u v : ℤ}
    (h : IsFundamentalSignedPell m u v) : IsFundamentalSignedPell m (-u) v := by
  obtain ⟨hm, hsq, hsol, hall⟩ := h.neg_right
  refine ⟨hm, hsq, h.isSignedPellSolution.neg_left, fun e ↦ ?_⟩
  dsimp only
  set z : (ℤ√m)ˣ := (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, -v⟩).mpr hsol).unit
  set z' : (ℤ√m)ˣ := (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨-u, v⟩).mpr
    h.isSignedPellSolution.neg_left).unit
  have hz' : z' = (-1) * z := Units.ext (by ext <;> simp [z, z'])
  rw [hz', map_mul, Prod.snd_mul, snd_mulEquiv_neg_one e, one_mul]
  exact hall e

/-- Taking absolute values of both coordinates preserves `Pell.IsFundamentalSignedPell`. -/
theorem IsFundamentalSignedPell.abs {m u v : ℤ}
    (h : IsFundamentalSignedPell m u v) : IsFundamentalSignedPell m |u| |v| := by
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
  · simpa [abs_of_nonneg hu, abs_of_nonneg hv] using h
  · simpa [abs_of_nonneg hu, abs_of_neg hv] using h.neg_right
  · simpa [abs_of_neg hu, abs_of_nonneg hv] using h.neg_left
  · simpa [abs_of_neg hu, abs_of_neg hv] using h.neg_left.neg_right

/-- Well-definedness of `Pell.IsFundamentalSignedPell`: for non-square $m \ge 2$, checking the
second-coordinate condition for a single group isomorphism suffices for all isomorphisms. -/
theorem isFundamentalSignedPell_iff_exists_mulEquiv {m u v : ℤ} (hm : 2 ≤ m)
    (hsq : ¬ IsSquare m) :
    IsFundamentalSignedPell m u v ↔
      ∃ (h : IsSignedPellSolution m u v)
        (e : (ℤ√m)ˣ ≃* (Multiplicative (ZMod 2) × Multiplicative ℤ)),
        let z : (ℤ√m)ˣ := (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr h).unit
        (e z).2 = Multiplicative.ofAdd (1 : ℤ) ∨ (e z).2 = Multiplicative.ofAdd (-1 : ℤ) := by
  refine ⟨fun ⟨_, _, h, hall⟩ ↦ ⟨h, zsqrtdUnitsMulEquiv hm hsq, hall _⟩, ?_⟩
  rintro ⟨h, e₀, he₀⟩
  refine ⟨hm, hsq, h, fun e ↦ ?_⟩
  dsimp only at he₀ ⊢
  set z : (ℤ√m)ˣ := (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr h).unit
  obtain ⟨s, hs, hform⟩ := snd_mulEquiv_zmod2_prod_int (e₀.symm.trans e)
  have hact : (e z).2 = Multiplicative.ofAdd (s * Multiplicative.toAdd (e₀ z).2) := by
    simpa [MulEquiv.trans_apply] using
      hform (Multiplicative.toAdd (e₀ z).1) (Multiplicative.toAdd (e₀ z).2)
  rw [hact]
  rcases hs with rfl | rfl <;> rcases he₀ with h1 | h1 <;> rw [h1] <;> simp

/-- Exact characterization of `Pell.IsFundamentalSignedPell` for non-square $m \ge 2$:
$(u, v)$ is fundamental iff $|u| = x_1(m)$ and $|v| = y_1(m)$. -/
theorem isFundamentalSignedPell_iff_abs_eq {m u v : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    IsFundamentalSignedPell m u v ↔ |u| = fundX m ∧ |v| = fundY m := by
  refine ⟨fun ⟨_, _, hsol, hall⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · set e := zsqrtdUnitsMulEquiv hm hsq
    set z : (ℤ√m)ˣ := (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr hsol).unit
    have hsymm : z = (-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd (e z).1).val *
        fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd (e z).2) := by
      rw [← zsqrtdUnitsMulEquiv_symm_apply hm hsq (e z)]
      exact (e.symm_apply_apply z).symm
    have hneg_abs : ∀ (w : (ℤ√m)ˣ) (ε : ZMod 2),
        (((-1 : (ℤ√m)ˣ) ^ ε.val * w : (ℤ√m)ˣ) : ℤ√m) = (w : ℤ√m) ∨
        (((-1 : (ℤ√m)ˣ) ^ ε.val * w : (ℤ√m)ˣ) : ℤ√m) = -(w : ℤ√m) := fun w ε ↦ by
      fin_cases ε
      · left
        change (((-1 : (ℤ√m)ˣ) ^ (0 : ZMod 2).val * w : (ℤ√m)ˣ) : ℤ√m) = (w : ℤ√m)
        simp [show (0 : ZMod 2).val = 0 by decide]
      · right
        change (((-1 : (ℤ√m)ˣ) ^ (1 : ZMod 2).val * w : (ℤ√m)ˣ) : ℤ√m) = -(w : ℤ√m)
        simp [show (1 : ZMod 2).val = 1 by decide]
    have hfx : 0 ≤ fundX m := by linarith [one_le_fundX m]
    have hfy : 0 ≤ fundY m := by linarith [one_le_fundY hm hsq]
    have hfs : |fundSign m| = 1 := by
      rcases fundSign_eq_one_or_neg_one hm hsq with h1 | h1 <;> simp [h1]
    have hcases := hall e
    dsimp only at hcases
    rcases hcases with h1 | h1 <;> rw [h1, toAdd_ofAdd] at hsymm
    · rcases hneg_abs (fundZsqrtdUnit hm hsq) (Multiplicative.toAdd (e z).1) with hpos | hneg
      · have hval : (⟨u, v⟩ : ℤ√m) = fundZsqrtd m := by
          have hzval : (z : ℤ√m) = ⟨u, v⟩ := rfl
          rw [← hzval, hsymm]; simpa using hpos
        have hre : u = fundX m := congrArg Zsqrtd.re hval
        have him : v = fundY m := congrArg Zsqrtd.im hval
        exact ⟨by rw [hre, abs_of_nonneg hfx], by rw [him, abs_of_nonneg hfy]⟩
      · have hval : (⟨u, v⟩ : ℤ√m) = -fundZsqrtd m := by
          have hzval : (z : ℤ√m) = ⟨u, v⟩ := rfl
          rw [← hzval, hsymm]; simpa using hneg
        have hre : u = -fundX m := congrArg Zsqrtd.re hval
        have him : v = -fundY m := congrArg Zsqrtd.im hval
        exact ⟨by rw [hre, abs_neg, abs_of_nonneg hfx], by rw [him, abs_neg, abs_of_nonneg hfy]⟩
    · have hinv := fundZsqrtdUnit_inv_val hm hsq
      rcases hneg_abs (fundZsqrtdUnit hm hsq)⁻¹ (Multiplicative.toAdd (e z).1) with hpos | hneg
      · have hval : (⟨u, v⟩ : ℤ√m) = ⟨fundSign m * fundX m, -(fundSign m * fundY m)⟩ := by
          have hzval : (z : ℤ√m) = ⟨u, v⟩ := rfl
          rw [← hzval, hsymm]; simpa [hinv] using hpos
        have hre : u = fundSign m * fundX m := congrArg Zsqrtd.re hval
        have him : v = -(fundSign m * fundY m) := congrArg Zsqrtd.im hval
        exact ⟨by rw [hre, abs_mul, hfs, one_mul, abs_of_nonneg hfx],
          by rw [him, abs_neg, abs_mul, hfs, one_mul, abs_of_nonneg hfy]⟩
      · have hval : (⟨u, v⟩ : ℤ√m) = -⟨fundSign m * fundX m, -(fundSign m * fundY m)⟩ := by
          have hzval : (z : ℤ√m) = ⟨u, v⟩ := rfl
          rw [← hzval, hsymm]; simpa [hinv] using hneg
        have hre : u = -(fundSign m * fundX m) := congrArg Zsqrtd.re hval
        have him : v = fundSign m * fundY m := by simpa using congrArg Zsqrtd.im hval
        exact ⟨by rw [hre, abs_neg, abs_mul, hfs, one_mul, abs_of_nonneg hfx],
          by rw [him, abs_mul, hfs, one_mul, abs_of_nonneg hfy]⟩
  · have hbase : IsFundamentalSignedPell m (fundX m) (fundY m) := by
      rw [isFundamentalSignedPell_iff_exists_mulEquiv hm hsq]
      refine ⟨isSignedPellSolution_fund hm hsq, zsqrtdUnitsMulEquiv hm hsq, Or.inl ?_⟩
      have heq : (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨fundX m, fundY m⟩).mpr
          (isSignedPellSolution_fund hm hsq)).unit = fundZsqrtdUnit hm hsq := Units.ext rfl
      change (zsqrtdUnitsMulEquiv hm hsq _).2 = _
      rw [heq, zsqrtdUnitsMulEquiv_fundZsqrtdUnit]
    rcases (abs_eq (by linarith [one_le_fundX m] : 0 ≤ fundX m)).mp hu with rfl | hnu <;>
      rcases (abs_eq (by linarith [one_le_fundY hm hsq] : 0 ≤ fundY m)).mp hv with rfl | hnv
    · exact hbase
    · rw [hnv]; exact hbase.neg_right
    · rw [hnu]; exact hbase.neg_left
    · rw [hnu, hnv]; exact hbase.neg_left.neg_right

/-- Subgroup-generation characterization of `Pell.IsFundamentalSignedPell`: for non-square
$m \ge 2$, $(u, v)$ is fundamental iff $z = u + v\sqrt{m} \in (\mathbb{Z}[\sqrt{m}])^\times$
together with $-1$ generates the full unit group $(\mathbb{Z}[\sqrt{m}])^\times$. -/
theorem isFundamentalSignedPell_iff_closure {m u v : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    IsFundamentalSignedPell m u v ↔
      ∃ z : (ℤ√m)ˣ, (z : ℤ√m) = ⟨u, v⟩ ∧ Subgroup.closure {(-1 : (ℤ√m)ˣ), z} = ⊤ := by
  set e := zsqrtdUnitsMulEquiv hm hsq
  refine ⟨fun ⟨_, _, hsol, hall⟩ ↦ ?_, fun ⟨z, hzval, hcl⟩ ↦ ?_⟩
  · set z : (ℤ√m)ˣ := (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr hsol).unit
    refine ⟨z, rfl, eq_top_iff.mpr fun w _ ↦ ?_⟩
    have hneg_mem : (-1 : (ℤ√m)ˣ) ∈ Subgroup.closure {(-1 : (ℤ√m)ˣ), z} :=
      Subgroup.subset_closure (by simp)
    have hz_mem : z ∈ Subgroup.closure {(-1 : (ℤ√m)ˣ), z} :=
      Subgroup.subset_closure (by simp)
    have hsymm_z : z = (-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd (e z).1).val *
        fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd (e z).2) := by
      rw [← zsqrtdUnitsMulEquiv_symm_apply hm hsq (e z)]
      exact (e.symm_apply_apply z).symm
    have hfund_mem : fundZsqrtdUnit hm hsq ∈ Subgroup.closure {(-1 : (ℤ√m)ˣ), z} := by
      have hpow_eq : fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd (e z).2) =
          ((-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd (e z).1).val)⁻¹ * z := by
        rw [← inv_mul_cancel_left ((-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd (e z).1).val)
          (fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd (e z).2)), ← hsymm_z]
      have hpow_mem : fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd (e z).2) ∈
          Subgroup.closure {(-1 : (ℤ√m)ˣ), z} := by
        rw [hpow_eq]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hneg_mem _)) hz_mem
      have hcases := hall e
      dsimp only at hcases
      rcases hcases with h1 | h1 <;> rw [h1, toAdd_ofAdd] at hpow_mem
      · simpa using hpow_mem
      · simpa using Subgroup.inv_mem _ hpow_mem
    have hsymm_w : w = (-1 : (ℤ√m)ˣ) ^ (Multiplicative.toAdd (e w).1).val *
        fundZsqrtdUnit hm hsq ^ (Multiplicative.toAdd (e w).2) := by
      rw [← zsqrtdUnitsMulEquiv_symm_apply hm hsq (e w)]
      exact (e.symm_apply_apply w).symm
    rw [hsymm_w]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hneg_mem _) (Subgroup.zpow_mem _ hfund_mem _)
  · have hsol : IsSignedPellSolution m u v :=
      Zsqrtd.isUnit_iff_isSignedPellSolution.mp (hzval ▸ z.isUnit)
    rw [isFundamentalSignedPell_iff_exists_mulEquiv hm hsq]
    refine ⟨hsol, e, ?_⟩
    dsimp only
    set k : ℤ := Multiplicative.toAdd (e z).2
    let π : (ℤ√m)ˣ →* Multiplicative ℤ := (MonoidHom.snd _ _).comp e.toMonoidHom
    have hmap : Subgroup.closure {(-1 : (ℤ√m)ˣ), z} ≤
        (Subgroup.zpowers (Multiplicative.ofAdd k)).comap π := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | hxz
      · change (e (-1)).2 ∈ Subgroup.zpowers (Multiplicative.ofAdd k)
        simp [e, zsqrtdUnitsMulEquiv_neg_one]
      · rw [show x = z from hxz]
        change (e z).2 ∈ Subgroup.zpowers (Multiplicative.ofAdd k)
        rw [show (e z).2 = Multiplicative.ofAdd k from (ofAdd_toAdd _).symm]
        exact Subgroup.mem_zpowers _
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hmap (hcl.symm ▸ Subgroup.mem_top _))
    have hnk : n * k = 1 := by
      have hπ : π (fundZsqrtdUnit hm hsq) = Multiplicative.ofAdd (1 : ℤ) := by
        simp [π, e, zsqrtdUnitsMulEquiv_fundZsqrtdUnit]
      rw [hπ, ← ofAdd_zsmul, zsmul_eq_mul] at hn
      exact Multiplicative.ofAdd.injective hn
    have hk := int_eq_one_or_neg_one_of_mul_eq_one (mul_comm n k ▸ hnk)
    have hzu : (Zsqrtd.isUnit_iff_isSignedPellSolution (z := ⟨u, v⟩).mpr hsol).unit = z :=
      Units.ext hzval.symm
    rw [hzu, show (e z).2 = Multiplicative.ofAdd k from (ofAdd_toAdd _).symm]
    rcases hk with h1 | h1 <;> simp [h1]

/-- For non-square $m \ge 2$, `(fundX m, fundY m)` is a fundamental signed Pell solution. -/
theorem isFundamentalSignedPell_fund {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    IsFundamentalSignedPell m (fundX m) (fundY m) :=
  (isFundamentalSignedPell_iff_abs_eq hm hsq).mpr
    ⟨abs_of_nonneg (by linarith [one_le_fundX m]),
      abs_of_nonneg (by linarith [one_le_fundY hm hsq])⟩

/-- Any solution $(u, 1)$ to $u^2 - m = \pm 1$ for non-square $m \ge 2$ is fundamental. -/
theorem isFundamentalSignedPell_of_y_eq_one {m u : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (hsol : u ^ 2 - m = 1 ∨ u ^ 2 - m = -1) : IsFundamentalSignedPell m u 1 := by
  have hsol_abs : IsSignedPellSolution m |u| 1 := by
    rw [isSignedPellSolution_iff, sq_abs]; simpa using hsol
  have hu1 : 1 ≤ |u| := by
    have : 1 ≤ u ^ 2 := by rcases hsol with h | h <;> omega
    nlinarith [sq_abs u, abs_nonneg u]
  obtain ⟨hx, hy⟩ := fundX_and_fundY_eq_of_isSignedPellSolution_one hm hsol_abs hu1
  exact (isFundamentalSignedPell_iff_abs_eq hm hsq).mpr ⟨hx.symm, by simp [hy]⟩

/-- Any pair $(u, v)$ with `fundY m < |v|` fails to be a fundamental signed Pell solution. -/
theorem not_isFundamentalSignedPell_of_gt_fundY {m u v : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (hgt : fundY m < |v|) : ¬ IsFundamentalSignedPell m u v := by
  rw [isFundamentalSignedPell_iff_abs_eq hm hsq]
  intro ⟨_, hv⟩; omega

/-- If there exists a positive signed Pell solution with $y' < |v|$, then $(u, v)$ is not
fundamental. -/
theorem not_isFundamentalSignedPell_of_smaller_sol {m u v : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (h : ∃ x' y' : ℤ, 1 ≤ x' ∧ 1 ≤ y' ∧ y' < |v| ∧ IsSignedPellSolution m x' y') :
    ¬ IsFundamentalSignedPell m u v := by
  obtain ⟨x', y', hx', hy', hlt, hsol'⟩ := h
  exact not_isFundamentalSignedPell_of_gt_fundY hm hsq
    ((fundY_le_of_isSignedPellSolution hm hsq hx' hy' hsol').trans_lt hlt)

/-- Positive and negative witnesses for `Pell.IsFundamentalSignedPell` at $m = 2$:
$(1, 1)$ and $(-1, 1)$ are fundamental, whereas $(3, 2)$ and $(-7, -5)$ are not. -/
theorem isFundamentalSignedPell_two_witness :
    IsFundamentalSignedPell 2 1 1 ∧ IsFundamentalSignedPell 2 (-1) 1 ∧
      ¬ IsFundamentalSignedPell 2 3 2 ∧ ¬ IsFundamentalSignedPell 2 (-7) (-5) := by
  have hsq : ¬ IsSquare (2 : ℤ) := by
    rintro ⟨r, hr⟩
    have : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
    rcases this with h | rfl | rfl | rfl | h <;> nlinarith
  have h11 : IsFundamentalSignedPell 2 1 1 :=
    isFundamentalSignedPell_of_y_eq_one le_rfl hsq (Or.inr (by norm_num))
  exact ⟨h11, h11.neg_left,
    not_isFundamentalSignedPell_of_smaller_sol le_rfl hsq
      ⟨1, 1, le_rfl, le_rfl, by norm_num, by decide⟩,
    not_isFundamentalSignedPell_of_smaller_sol le_rfl hsq
      ⟨1, 1, le_rfl, le_rfl, by norm_num, by decide⟩⟩

example :
    ¬ IsFundamentalSignedPell 4 1 0 ∧ ¬ IsFundamentalSignedPell (-1) 0 1 ∧
      ¬ IsFundamentalSignedPell 1 1 0 ∧ ¬ IsFundamentalSignedPell 0 1 0 :=
  ⟨fun h ↦ h.2.1 ⟨2, by norm_num⟩,
    fun h ↦ absurd h.1 (by norm_num),
    fun h ↦ absurd h.1 (by norm_num),
    fun h ↦ absurd h.1 (by norm_num)⟩

end UnitGroup

/-! ### Classical RPCF Expansion of `√m` and Quadratic Complete Quotients -/

section SqrtRPCF

/-- Classical quadratic complete-quotient pair $(P_k, Q_k)$ for the RPCF expansion of $\sqrt{m}$:
$(P_0, Q_0) = (0, 1)$, $a_k = \lfloor (\lfloor\sqrt{m}\rfloor + P_k) / Q_k \rfloor$,
$P_{k+1} = a_k Q_k - P_k$, $Q_{k+1} = (m - P_{k+1}^2) / Q_k$. -/
noncomputable def sqrtPQ (m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | k + 1 =>
    let pq := sqrtPQ m k
    let a : ℤ := (⌊Real.sqrt m⌋ + pq.1) / pq.2
    let P' : ℤ := a * pq.2 - pq.1
    (P', (m - P' ^ 2) / pq.2)

/-- Definitional recursion formula for `Pell.sqrtPQ`. -/
theorem sqrtPQ_def (m : ℤ) (k : ℕ) :
    sqrtPQ m k = match k with
      | 0 => (0, 1)
      | k + 1 =>
        let pq := sqrtPQ m k
        let a : ℤ := (⌊Real.sqrt m⌋ + pq.1) / pq.2
        let P' : ℤ := a * pq.2 - pq.1
        (P', (m - P' ^ 2) / pq.2) := by cases k <;> rfl

/-- Initial state `sqrtPQ m 0 = (0, 1)`. -/
@[simp, grind =] theorem sqrtPQ_zero (m : ℤ) : sqrtPQ m 0 = (0, 1) := by rfl

/-- Step recurrence for `sqrtPQ`. -/
theorem sqrtPQ_succ (m : ℤ) (k : ℕ) :
    sqrtPQ m (k + 1) =
      let pq := sqrtPQ m k
      let a : ℤ := (⌊Real.sqrt m⌋ + pq.1) / pq.2
      let P' : ℤ := a * pq.2 - pq.1
      (P', (m - P' ^ 2) / pq.2) := by rfl

/-- The $k$-th partial quotient $a_k = (\lfloor\sqrt{m}\rfloor + P_k) / Q_k$ of $\sqrt{m}$. -/
noncomputable def sqrtDigit (m : ℤ) (k : ℕ) : ℤ :=
  (⌊Real.sqrt m⌋ + (sqrtPQ m k).1) / (sqrtPQ m k).2

/-- Definitional formula for `sqrtDigit`. -/
theorem sqrtDigit_def (m : ℤ) (k : ℕ) :
    sqrtDigit m k = (⌊Real.sqrt m⌋ + (sqrtPQ m k).1) / (sqrtPQ m k).2 := by rfl

/-- Zeroth partial quotient `sqrtDigit m 0 = ⌊√m⌋`. -/
@[simp, grind =] theorem sqrtDigit_zero (m : ℤ) : sqrtDigit m 0 = ⌊Real.sqrt m⌋ := by
  simp [sqrtDigit_def]

private lemma floor_add_sqrt_div_eq {m P Q : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (hQ : 1 ≤ Q) :
    ⌊((P : ℝ) + Real.sqrt m) / Q⌋ = (⌊Real.sqrt m⌋ + P) / Q := by
  have hfl_lt : (⌊Real.sqrt m⌋ : ℝ) < Real.sqrt m :=
    lt_of_le_of_ne (Int.floor_le _) ((irrational_sqrt_of hm hsq).ne_int _).symm
  have hlt_fl : Real.sqrt m < (⌊Real.sqrt m⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  set a : ℤ := (⌊Real.sqrt m⌋ + P) / Q
  have hdm := Int.mul_ediv_add_emod (⌊Real.sqrt m⌋ + P) Q
  have hrem0 := Int.emod_nonneg (⌊Real.sqrt m⌋ + P) (by omega : Q ≠ 0)
  have hrem1 := Int.emod_lt_of_pos (⌊Real.sqrt m⌋ + P) (by omega : 0 < Q)
  rw [Int.floor_eq_iff, le_div_iff₀ hQ_pos, div_lt_iff₀ hQ_pos]
  have h1 : (a : ℝ) * Q ≤ (⌊Real.sqrt m⌋ : ℝ) + P := by
    exact_mod_cast (by nlinarith : a * Q ≤ ⌊Real.sqrt m⌋ + P)
  have h2 : (⌊Real.sqrt m⌋ : ℝ) + P + 1 ≤ ((a : ℝ) + 1) * Q := by
    exact_mod_cast (by nlinarith : ⌊Real.sqrt m⌋ + P + 1 ≤ (a + 1) * Q)
  exact ⟨by linarith, by linarith⟩

private lemma sqrt_inv_eq_of_eq {m P₁ Q₁ P₂ Q₂ : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (heq : ((P₁ : ℝ) + s * Real.sqrt m) / Q₁ = ((P₂ : ℝ) + s * Real.sqrt m) / Q₂)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) : P₁ = P₂ ∧ Q₁ = Q₂ := by
  have hQ₁R : (Q₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₁
  have hQ₂R : (Q₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₂
  have hcross : ((P₁ : ℝ) + s * Real.sqrt m) * Q₂ = ((P₂ : ℝ) + s * Real.sqrt m) * Q₁ := by
    field_simp [hQ₁R, hQ₂R] at heq; linarith
  have hQeq : Q₁ = Q₂ := by
    by_contra hne
    have hdne : (Q₂ : ℝ) - Q₁ ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
    rcases hs with rfl | rfl
    · refine irrational_sqrt_of hm hsq ⟨((P₂ * Q₁ - P₁ * Q₂ : ℤ) : ℚ) / ((Q₂ - Q₁ : ℤ) : ℚ), ?_⟩
      push_cast; rw [div_eq_iff hdne]; linarith
    · refine irrational_sqrt_of hm hsq ⟨((P₁ * Q₂ - P₂ * Q₁ : ℤ) : ℚ) / ((Q₂ - Q₁ : ℤ) : ℚ), ?_⟩
      push_cast; rw [div_eq_iff hdne]; linarith
  subst hQeq
  exact ⟨by exact_mod_cast mul_right_cancel₀ hQ₁R (by linarith : (P₁ : ℝ) * Q₁ = P₂ * Q₁), rfl⟩

private lemma sqrtPQ_step_algebra {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ)
    (hQ : 1 ≤ (sqrtPQ m k).2) (hdvd : (sqrtPQ m k).2 ∣ m - (sqrtPQ m k).1 ^ 2) :
    (sqrtPQ m (k + 1)).2 ≠ 0 ∧ (sqrtPQ m (k + 1)).2 ∣ m - (sqrtPQ m (k + 1)).1 ^ 2 ∧
      ((((sqrtPQ m k).1 : ℝ) + Real.sqrt m) / (sqrtPQ m k).2 - sqrtDigit m k)⁻¹ =
        ((sqrtPQ m (k + 1)).1 + Real.sqrt m) / (sqrtPQ m (k + 1)).2 ∧
      ((((sqrtPQ m k).1 : ℝ) - Real.sqrt m) / (sqrtPQ m k).2 - sqrtDigit m k)⁻¹ =
        ((sqrtPQ m (k + 1)).1 - Real.sqrt m) / (sqrtPQ m (k + 1)).2 := by
  set P := (sqrtPQ m k).1; set Q := (sqrtPQ m k).2; set a := sqrtDigit m k
  have hP' : (sqrtPQ m (k + 1)).1 = a * Q - P := rfl
  have hQ' : (sqrtPQ m (k + 1)).2 = (m - (sqrtPQ m (k + 1)).1 ^ 2) / Q := rfl
  set P' := (sqrtPQ m (k + 1)).1; set Q' := (sqrtPQ m (k + 1)).2
  have hdvd' : Q ∣ m - P' ^ 2 := by
    obtain ⟨t, ht⟩ := hdvd; exact ⟨a * (2 * P - a * Q) + t, by rw [hP']; linear_combination ht⟩
  have hQQ' : Q * Q' = m - P' ^ 2 := by rw [hQ']; exact Int.mul_ediv_cancel' hdvd'
  have hQ'_ne : Q' ≠ 0 := fun h0 ↦
    hsq ⟨P', by rw [h0, mul_zero] at hQQ'; linear_combination -hQQ'⟩
  have hQR : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hQ'R : (Q' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ'_ne
  have hQQ'R : (Q : ℝ) * Q' = m - (P' : ℝ) ^ 2 := by exact_mod_cast hQQ'
  have hdiff_ne : Real.sqrt m - (P' : ℝ) ≠ 0 :=
    fun h0 ↦ irrational_sqrt_of hm hsq ⟨P', by push_cast; linarith⟩
  have hsum_ne : (P' : ℝ) + Real.sqrt m ≠ 0 :=
    fun h0 ↦ irrational_sqrt_of hm hsq ⟨-P', by push_cast; linarith⟩
  refine ⟨hQ'_ne, ⟨Q, by rw [← hQQ', mul_comm]⟩, ?_, ?_⟩
  · have hsub : ((P : ℝ) + Real.sqrt m) / Q - a = (Real.sqrt m - P') / Q := by
      rw [hP']; push_cast; field_simp [hQR]; ring
    rw [hsub, inv_div]; field_simp [hdiff_ne, hQ'R]
    linear_combination hQQ'R - sqrt_sq_of hm
  · have hsub : ((P : ℝ) - Real.sqrt m) / Q - a = -((P' : ℝ) + Real.sqrt m) / Q := by
      rw [hP']; push_cast; field_simp [hQR]; ring
    rw [hsub, inv_div]; field_simp [hsum_ne, hQ'R]
    linear_combination sqrt_sq_of hm - hQQ'R

private lemma sqrtPQ_invariant {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    ∀ k : ℕ, 1 ≤ (sqrtPQ m k).2 ∧ (sqrtPQ m k).2 ∣ m - (sqrtPQ m k).1 ^ 2 ∧
      (1 ≤ k →
        1 < ((sqrtPQ m k).1 + Real.sqrt m) / (sqrtPQ m k).2 ∧
        -1 < ((sqrtPQ m k).1 - Real.sqrt m) / (sqrtPQ m k).2 ∧
        ((sqrtPQ m k).1 - Real.sqrt m) / (sqrtPQ m k).2 < 0) := by
  have ha0_ge1 : 1 ≤ ⌊Real.sqrt m⌋ := Int.le_floor.mpr (by exact_mod_cast (one_lt_sqrt_of hm).le)
  intro k
  induction k with
  | zero => exact ⟨le_rfl, one_dvd _, fun h ↦ absurd h (by omega)⟩
  | succ k ih =>
    obtain ⟨hQk, hdvd, hred⟩ := ih
    obtain ⟨hQ'_ne, hdvd', hα', hβ'⟩ := sqrtPQ_step_algebra hm hsq k hQk hdvd
    set P := (sqrtPQ m k).1; set Q := (sqrtPQ m k).2; set a := sqrtDigit m k
    set P' := (sqrtPQ m (k + 1)).1; set Q' := (sqrtPQ m (k + 1)).2
    have ha_fl : a = ⌊((P : ℝ) + Real.sqrt m) / Q⌋ := (floor_add_sqrt_div_eq hm hsq hQk).symm
    have hfr_pos : 0 < ((P : ℝ) + Real.sqrt m) / Q - a := by
      rw [ha_fl]; refine Int.fract_pos.mpr fun h0 ↦ irrational_sqrt_of hm hsq ?_
      have hQR : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      refine ⟨(Q : ℚ) * ⌊((P : ℝ) + Real.sqrt m) / Q⌋ - P, ?_⟩
      push_cast
      have hfl_eq : ((P : ℝ) + Real.sqrt m) / Q = (⌊((P : ℝ) + Real.sqrt m) / Q⌋ : ℝ) := by
        have hfl := Int.floor_add_fract (((P : ℝ) + Real.sqrt m) / Q)
        rw [h0] at hfl
        linarith
      have hmul := congrArg (· * (Q : ℝ)) hfl_eq
      rw [div_mul_cancel₀ _ hQR] at hmul
      linarith
    have hα'_gt1 : 1 < ((P' : ℝ) + Real.sqrt m) / Q' := by
      rw [← hα']; exact (one_lt_inv₀ hfr_pos).mpr (by rw [ha_fl]; exact Int.fract_lt_one _)
    have hden_lt : ((P : ℝ) - Real.sqrt m) / Q - a < -1 := by
      cases k with
      | zero =>
        have : (1 : ℝ) ≤ a := by exact_mod_cast (sqrtDigit_zero m ▸ ha0_ge1)
        simp only [P, Q, sqrtPQ_zero, Int.cast_zero, Int.cast_one, zero_sub, div_one]
        linarith [one_lt_sqrt_of hm]
      | succ k' =>
        obtain ⟨hαk, _, hβk_neg⟩ := hred (by omega)
        have : (1 : ℝ) ≤ a := by
          rw [ha_fl]; exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hαk.le)
        linarith
    have hβ'_lt : -1 < ((P' : ℝ) - Real.sqrt m) / Q' ∧ ((P' : ℝ) - Real.sqrt m) / Q' < 0 := by
      rw [← hβ']
      refine ⟨?_, inv_lt_zero.mpr (by linarith)⟩
      rw [← neg_lt_neg_iff, neg_inv, neg_neg]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hQ'_ge1 : 1 ≤ Q' := by
      have hdiff : 1 < 2 * Real.sqrt m / Q' := by
        have : ((P' : ℝ) + Real.sqrt m) / Q' - ((P' : ℝ) - Real.sqrt m) / Q' =
            2 * Real.sqrt m / Q' := by ring
        linarith
      by_contra hle
      have hQ'_neg : (Q' : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (by omega) hQ'_ne
      linarith [div_neg_of_pos_of_neg
        (by linarith [one_lt_sqrt_of hm] : 0 < 2 * Real.sqrt m) hQ'_neg]
    exact ⟨hQ'_ge1, hdvd', fun _ ↦ ⟨hα'_gt1, hβ'_lt.1, hβ'_lt.2⟩⟩

/-- Denominators `Q_k = (sqrtPQ m k).2` satisfy `1 ≤ Q_k` for non-square $m \ge 2$. -/
theorem one_le_sqrtQ {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    1 ≤ (sqrtPQ m k).2 := (sqrtPQ_invariant hm hsq k).1

/-- Divisibility `Q_k ∣ m - P_k ^ 2` for non-square $m \ge 2$. -/
theorem sqrtQ_dvd_sub_sq {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    (sqrtPQ m k).2 ∣ m - (sqrtPQ m k).1 ^ 2 := (sqrtPQ_invariant hm hsq k).2.1

/-- Reducedness and box bounds for `sqrtPQ m k` ($k \ge 1$, non-square $m \ge 2$):
$\alpha_k > 1$, $-1 < \beta_k < 0$, $1 \le P_k \le \lfloor\sqrt{m}\rfloor$, and
$Q_k \le 2\lfloor\sqrt{m}\rfloor$. -/
theorem sqrtPQ_reduced {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) {k : ℕ} (hk : 1 ≤ k) :
    1 < ((sqrtPQ m k).1 + Real.sqrt m) / (sqrtPQ m k).2 ∧
      -1 < ((sqrtPQ m k).1 - Real.sqrt m) / (sqrtPQ m k).2 ∧
      ((sqrtPQ m k).1 - Real.sqrt m) / (sqrtPQ m k).2 < 0 ∧
      1 ≤ (sqrtPQ m k).1 ∧ (sqrtPQ m k).1 ≤ ⌊Real.sqrt m⌋ ∧
      (sqrtPQ m k).2 ≤ 2 * ⌊Real.sqrt m⌋ := by
  obtain ⟨hQ, _, hred⟩ := sqrtPQ_invariant hm hsq k
  obtain ⟨hα, hβ_lo, hβ_hi⟩ := hred hk
  have hQ_pos : (0 : ℝ) < (sqrtPQ m k).2 := by exact_mod_cast (by omega : 0 < (sqrtPQ m k).2)
  have hP_pos : 0 < (sqrtPQ m k).1 := by
    have hsum : 0 < 2 * ((sqrtPQ m k).1 : ℝ) / (sqrtPQ m k).2 := by
      have : ((sqrtPQ m k).1 + Real.sqrt m) / (sqrtPQ m k).2 +
          ((sqrtPQ m k).1 - Real.sqrt m) / (sqrtPQ m k).2 =
          2 * ((sqrtPQ m k).1 : ℝ) / (sqrtPQ m k).2 := by ring
      linarith
    exact_mod_cast
      (by linarith [(div_pos_iff_of_pos_right hQ_pos).mp hsum] : (0 : ℝ) < (sqrtPQ m k).1)
  have hP_le : (sqrtPQ m k).1 ≤ ⌊Real.sqrt m⌋ := Int.le_floor.mpr <| by
    have := (div_neg_iff.mp hβ_hi).elim (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1)
    linarith
  have hQ_le : (sqrtPQ m k).2 ≤ 2 * ⌊Real.sqrt m⌋ := by
    have h1 : ((sqrtPQ m k).2 : ℝ) < (sqrtPQ m k).1 + Real.sqrt m := by
      simpa using (lt_div_iff₀ hQ_pos).mp hα
    have h4 : ((sqrtPQ m k).2 : ℝ) < (2 * ⌊Real.sqrt m⌋ + 1 : ℤ) := by
      push_cast; linarith [Int.lt_floor_add_one (Real.sqrt m),
        show ((sqrtPQ m k).1 : ℝ) ≤ ⌊Real.sqrt m⌋ by exact_mod_cast hP_le]
    exact Int.lt_add_one_iff.mp (by exact_mod_cast h4)
  exact ⟨hα, hβ_lo, hβ_hi, by omega, hP_le, hQ_le⟩

/-- The floor of the $k$-th complete quotient `(P_k + √m) / Q_k` equals `sqrtDigit m k`. -/
theorem floor_sqrtCompleteQuot_eq_sqrtDigit {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    ⌊(((sqrtPQ m k).1 : ℝ) + Real.sqrt m) / (sqrtPQ m k).2⌋ = sqrtDigit m k :=
  floor_add_sqrt_div_eq hm hsq (one_le_sqrtQ hm hsq k)

/-- Complete-quotient step identity $\alpha_k = a_k + \alpha_{k+1}^{-1}$ for non-square $m$. -/
theorem sqrtCompleteQuot_eq_add_inv {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    (((sqrtPQ m k).1 : ℝ) + Real.sqrt m) / (sqrtPQ m k).2 =
      (sqrtDigit m k : ℝ) +
        ((((sqrtPQ m (k + 1)).1 : ℝ) + Real.sqrt m) / (sqrtPQ m (k + 1)).2)⁻¹ := by
  have h := (sqrtPQ_step_algebra hm hsq k (one_le_sqrtQ hm hsq k) (sqrtQ_dvd_sub_sq hm hsq k)).2.2.1
  rw [← h, inv_inv]; ring

/-- For non-square $m \ge 2$, every partial quotient `sqrtDigit m k` is at least $1$. -/
theorem one_le_sqrtDigit {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    1 ≤ sqrtDigit m k := by
  cases k with
  | zero => rw [sqrtDigit_zero]; exact Int.le_floor.mpr (by exact_mod_cast (one_lt_sqrt_of hm).le)
  | succ k =>
    rw [← floor_sqrtCompleteQuot_eq_sqrtDigit hm hsq (k + 1)]
    exact Int.le_floor.mpr (by exact_mod_cast (sqrtPQ_reduced hm hsq (by omega)).1.le)

/-- For non-square $m \ge 2$ and $k \ge 0$, `sqrtDigit m (k + 1)` is at least $1$. -/
theorem one_le_sqrtDigit_succ {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    1 ≤ sqrtDigit m (k + 1) := one_le_sqrtDigit hm hsq (k + 1)

private lemma iterate_gaussMap_fract_sqrt {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    GenContFract.gaussMap^[k] (Int.fract (Real.sqrt m)) =
      ((((sqrtPQ m (k + 1)).1 : ℝ) + Real.sqrt m) / (sqrtPQ m (k + 1)).2)⁻¹ := by
  induction k with
  | zero =>
    have h0 := sqrtCompleteQuot_eq_add_inv hm hsq 0
    simp only [sqrtPQ_zero, Int.cast_zero, zero_add, Int.cast_one, div_one, sqrtDigit_zero] at h0
    simp only [Function.iterate_zero_apply, Int.fract]; linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, GenContFract.gaussMap_eq_fract_inv, inv_inv, Int.fract,
      floor_sqrtCompleteQuot_eq_sqrtDigit hm hsq (k + 1)]
    linarith [sqrtCompleteQuot_eq_add_inv hm hsq (k + 1)]

/-- Agreement between `GenContFract.cfDigit (Int.fract √m)` and `Pell.sqrtDigit m` at $k + 1$. -/
theorem cfDigit_fract_sqrt_eq_sqrtDigit {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    (GenContFract.cfDigit (Int.fract (Real.sqrt m)) (k + 1) : ℤ) = sqrtDigit m (k + 1) := by
  rw [GenContFract.cfDigit_succ_cast_int ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    iterate_gaussMap_fract_sqrt hm hsq k, GenContFract.gaussDigit_eq_floor_inv, inv_inv,
    floor_sqrtCompleteQuot_eq_sqrtDigit hm hsq (k + 1)]

private lemma continuantMatrix_range_succ (f : ℕ → ℤ) (k : ℕ) :
    GenContFract.continuantMatrix ((List.range (k + 1)).map f) =
      GenContFract.continuantMatrix ((List.range k).map f) * GenContFract.simpStepMatrix (f k) := by
  rw [List.range_succ, List.map_append, List.map_singleton, GenContFract.continuantMatrix_append,
    GenContFract.continuantMatrix_singleton]

private lemma continuantMatrix_sqrtDigit_mobius {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    let M := GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m))
    let α := (((sqrtPQ m (k + 1)).1 : ℝ) + Real.sqrt m) / (sqrtPQ m (k + 1)).2
    (M 0 0 : ℝ) * α + (M 0 1 : ℝ) = Real.sqrt m * ((M 1 0 : ℝ) * α + (M 1 1 : ℝ)) := by
  induction k with
  | zero =>
    have h0 := sqrtCompleteQuot_eq_add_inv hm hsq 0
    simp only [sqrtPQ_zero, Int.cast_zero, zero_add, Int.cast_one, div_one, sqrtDigit_zero] at h0
    have hα_pos : (0 : ℝ) < (((sqrtPQ m 1).1 : ℝ) + Real.sqrt m) / (sqrtPQ m 1).2 :=
      zero_lt_one.trans (sqrtPQ_reduced hm hsq le_rfl).1
    have hmul := congrArg (· * ((((sqrtPQ m 1).1 : ℝ) + Real.sqrt m) / (sqrtPQ m 1).2)) h0
    rw [add_mul, inv_mul_cancel₀ hα_pos.ne'] at hmul
    have hM0 : GenContFract.continuantMatrix ((List.range 1).map (sqrtDigit m)) =
        GenContFract.simpStepMatrix (sqrtDigit m 0) := by
      rw [List.range_one, List.map_cons, List.map_nil, GenContFract.continuantMatrix_singleton]
    change ((GenContFract.continuantMatrix ((List.range 1).map (sqrtDigit m)) 0 0 : ℤ) : ℝ) *
      _ + _ = _
    rw [hM0]; simp only [GenContFract.simpStepMatrix_zero_zero,
      GenContFract.simpStepMatrix_zero_one, GenContFract.simpStepMatrix_one_zero,
      GenContFract.simpStepMatrix_one_one, sqrtDigit_zero, Int.cast_one, Int.cast_zero,
      one_mul, add_zero]
    linarith
  | succ k ih =>
    set M := GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m))
    set M' := GenContFract.continuantMatrix ((List.range (k + 2)).map (sqrtDigit m))
    have hM' : M' = M * GenContFract.simpStepMatrix (sqrtDigit m (k + 1)) :=
      continuantMatrix_range_succ (sqrtDigit m) (k + 1)
    have h00 : M' 0 0 = M 0 0 * sqrtDigit m (k + 1) + M 0 1 := by
      rw [hM', Matrix.mul_apply, Fin.sum_univ_two]; simp
    have h01 : M' 0 1 = M 0 0 := by rw [hM', Matrix.mul_apply, Fin.sum_univ_two]; simp
    have h10 : M' 1 0 = M 1 0 * sqrtDigit m (k + 1) + M 1 1 := by
      rw [hM', Matrix.mul_apply, Fin.sum_univ_two]; simp
    have h11 : M' 1 1 = M 1 0 := by rw [hM', Matrix.mul_apply, Fin.sum_univ_two]; simp
    set α₁ := (((sqrtPQ m (k + 1)).1 : ℝ) + Real.sqrt m) / (sqrtPQ m (k + 1)).2
    set α₂ := (((sqrtPQ m (k + 2)).1 : ℝ) + Real.sqrt m) / (sqrtPQ m (k + 2)).2
    have hα₂_pos : 0 < α₂ := zero_lt_one.trans (sqrtPQ_reduced hm hsq (by omega)).1
    have hrec : α₁ * α₂ = (sqrtDigit m (k + 1) : ℝ) * α₂ + 1 := by
      have h := congrArg (· * α₂) (sqrtCompleteQuot_eq_add_inv hm hsq (k + 1))
      rwa [add_mul, inv_mul_cancel₀ hα₂_pos.ne'] at h
    change (M' 0 0 : ℝ) * α₂ + (M' 0 1 : ℝ) = Real.sqrt m * ((M' 1 0 : ℝ) * α₂ + (M' 1 1 : ℝ))
    rw [h00, h01, h10, h11]; push_cast
    linear_combination α₂ * ih - ((M 0 0 : ℝ) - Real.sqrt m * (M 1 0 : ℝ)) * hrec

/-- Pell-continuant norm identity: for non-square $m \ge 2$ and every $k \in \mathbb{N}$,
$(M_k(0,0))^2 - m (M_k(1,0))^2 = (-1)^{k + 1} Q_{k + 1}$. -/
theorem continuantMatrix_sqrtDigit_pell_eq {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    let M := GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m))
    (M 0 0) ^ 2 - m * (M 1 0) ^ 2 = (-1) ^ (k + 1) * (sqrtPQ m (k + 1)).2 := by
  set M := GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m))
  set P := (sqrtPQ m (k + 1)).1; set Q := (sqrtPQ m (k + 1)).2
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by linarith [one_le_sqrtQ hm hsq (k + 1)] : 0 < Q)
  have hmob := congrArg (· * (Q : ℝ)) (continuantMatrix_sqrtDigit_mobius hm hsq k)
  have hlin : ((M 0 0 * P + M 0 1 * Q - m * M 1 0 : ℤ) : ℝ) +
      ((M 0 0 - M 1 0 * P - M 1 1 * Q : ℤ) : ℝ) * Real.sqrt m = 0 := by
    change ((M 0 0 : ℝ) * (((P : ℝ) + Real.sqrt m) / Q) + M 0 1) * Q =
      Real.sqrt m * ((M 1 0 : ℝ) * (((P : ℝ) + Real.sqrt m) / Q) + M 1 1) * Q at hmob
    field_simp [hQ_pos.ne'] at hmob; push_cast
    linear_combination hmob + (M 1 0 : ℝ) * sqrt_sq_of hm
  have hc2 : M 0 0 - M 1 0 * P - M 1 1 * Q = 0 := by
    by_contra hne
    have hneR : (M 0 0 : ℝ) - M 1 0 * P - M 1 1 * Q ≠ 0 := by
      exact_mod_cast hne
    refine irrational_sqrt_of hm hsq ⟨-(((M 0 0 * P + M 0 1 * Q - m * M 1 0 : ℤ) : ℚ) /
      ((M 0 0 - M 1 0 * P - M 1 1 * Q : ℤ) : ℚ)), ?_⟩
    push_cast at hlin ⊢
    rw [neg_eq_iff_eq_neg, div_eq_iff hneR]; linarith
  have hc1 : M 0 0 * P + M 0 1 * Q - m * M 1 0 = 0 := by
    rw [hc2, Int.cast_zero, zero_mul, add_zero] at hlin; exact_mod_cast hlin
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (-1) ^ (k + 1) := by
    simpa [M, Matrix.det_fin_two] using
      GenContFract.det_continuantMatrix ((List.range (k + 1)).map (sqrtDigit m))
  change (M 0 0) ^ 2 - m * (M 1 0) ^ 2 = (-1) ^ (k + 1) * Q
  linear_combination M 0 0 * hc2 + M 1 0 * hc1 + Q * hdet

private lemma convergent_sqrtCompleteQuot_eq {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    ∀ k j : ℕ,
      let M := GenContFract.continuantMatrix
        ((List.range (k + 1)).map (fun i ↦ sqrtDigit m (j + i)))
      ((((sqrtPQ m j).1 : ℝ) + Real.sqrt m) / (sqrtPQ m j).2).convergent k =
        (M 0 0 : ℚ) / (M 1 0 : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [Real.convergent_zero, floor_sqrtCompleteQuot_eq_sqrtDigit hm hsq j]
    simp
  | succ k ih =>
    intro j
    have hfr : (Int.fract ((((sqrtPQ m j).1 : ℝ) + Real.sqrt m) / (sqrtPQ m j).2))⁻¹ =
        (((sqrtPQ m (j + 1)).1 : ℝ) + Real.sqrt m) / (sqrtPQ m (j + 1)).2 := by
      rw [Int.fract, floor_sqrtCompleteQuot_eq_sqrtDigit hm hsq j]
      have h := sqrtCompleteQuot_eq_add_inv hm hsq j
      rw [show (((sqrtPQ m j).1 : ℝ) + Real.sqrt m) / (sqrtPQ m j).2 - sqrtDigit m j =
        ((((sqrtPQ m (j + 1)).1 : ℝ) + Real.sqrt m) / (sqrtPQ m (j + 1)).2)⁻¹ by linarith, inv_inv]
    rw [Real.convergent_succ, floor_sqrtCompleteQuot_eq_sqrtDigit hm hsq j, hfr, ih (j + 1)]
    set l' := (List.range (k + 1)).map (fun i ↦ sqrtDigit m (j + 1 + i))
    have hlist : (List.range (k + 2)).map (fun i ↦ sqrtDigit m (j + i)) = sqrtDigit m j :: l' := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [add_zero, l']
      congr 1; apply List.map_congr_left; intro i _
      change sqrtDigit m (j + (i + 1)) = sqrtDigit m (j + 1 + i)
      rw [Nat.add_assoc, Nat.add_comm 1 i]
    have hpos' : ∀ b ∈ l', (1 : ℤ) ≤ b := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩; exact one_le_sqrtDigit hm hsq _
    have hM'00_pos : (0 : ℤ) < GenContFract.continuantMatrix l' 0 0 := by
      rw [GenContFract.continuantMatrix_zero_zero]; exact GenContFract.continuant_pos hpos'
    have hM'10_pos : (0 : ℤ) < GenContFract.continuantMatrix l' 1 0 := by
      obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil (show l' ≠ [] by simp [l'])
      rw [hbr, GenContFract.continuantMatrix_one_zero]
      exact GenContFract.continuant_pos (fun x hx ↦ hpos' x (hbr ▸ List.mem_cons_of_mem b hx))
    have h00 : GenContFract.continuantMatrix (sqrtDigit m j :: l') 0 0 =
        sqrtDigit m j * GenContFract.continuantMatrix l' 0 0 +
          GenContFract.continuantMatrix l' 1 0 := by
      rw [GenContFract.continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp
    have h10 : GenContFract.continuantMatrix (sqrtDigit m j :: l') 1 0 =
        GenContFract.continuantMatrix l' 0 0 := by
      rw [GenContFract.continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp
    have h00Q : ((GenContFract.continuantMatrix l' 0 0 : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr hM'00_pos.ne'
    have h10Q : ((GenContFract.continuantMatrix l' 1 0 : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr hM'10_pos.ne'
    dsimp only
    change ((sqrtDigit m j : ℤ) : ℚ) +
        (((GenContFract.continuantMatrix l' 0 0 : ℤ) : ℚ) /
          ((GenContFract.continuantMatrix l' 1 0 : ℤ) : ℚ))⁻¹ =
      ((GenContFract.continuantMatrix ((List.range (k + 2)).map (fun i ↦ sqrtDigit m (j + i))) 0 0 :
        ℤ) : ℚ) /
      ((GenContFract.continuantMatrix ((List.range (k + 2)).map (fun i ↦ sqrtDigit m (j + i))) 1 0 :
        ℤ) : ℚ)
    rw [hlist, h00, h10, inv_div]
    push_cast; field_simp [h00Q, h10Q]

private lemma continuantMatrix_sqrtDigit_coprime_pos {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (k : ℕ) :
    let M := GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m))
    1 ≤ M 0 0 ∧ 1 ≤ M 1 0 ∧ Nat.Coprime (M 0 0).natAbs (M 1 0).natAbs := by
  set tail := (List.range k).map (fun i ↦ sqrtDigit m (i + 1))
  have hlist : (List.range (k + 1)).map (sqrtDigit m) = sqrtDigit m 0 :: tail := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  have htail : ∀ b ∈ tail, (1 : ℤ) ≤ b := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩; exact one_le_sqrtDigit hm hsq _
  have hall : ∀ b ∈ sqrtDigit m 0 :: tail, (1 : ℤ) ≤ b := fun b hb ↦
    (List.mem_cons.mp hb).elim (fun h ↦ h ▸ one_le_sqrtDigit hm hsq 0) (htail b)
  change 1 ≤ GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m)) 0 0 ∧ _
  rw [hlist, GenContFract.continuantMatrix_zero_zero, GenContFract.continuantMatrix_one_zero]
  exact ⟨GenContFract.one_le_continuant hall, GenContFract.one_le_continuant htail,
    Int.isCoprime_iff_gcd_eq_one.mp (GenContFract.isCoprime_continuant_cons (sqrtDigit m 0) tail)⟩

/-- Reduced numerator of `(Real.sqrt m).convergent k` equals `M_k 0 0`. -/
theorem convergent_sqrt_num_eq {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    ((Real.sqrt m).convergent k).num =
      GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m)) 0 0 := by
  have hconv := convergent_sqrtCompleteQuot_eq hm hsq k 0
  simp only [sqrtPQ_zero, Int.cast_zero, zero_add, Int.cast_one, div_one] at hconv
  have heta : (fun i ↦ sqrtDigit m i) = sqrtDigit m := rfl
  rw [heta] at hconv
  obtain ⟨_, hq1, hcop⟩ := continuantMatrix_sqrtDigit_coprime_pos hm hsq k
  rw [hconv]
  exact Rat.num_div_eq_of_coprime (by omega) hcop

/-- Reduced denominator of `(Real.sqrt m).convergent k` equals `M_k 1 0`. -/
theorem convergent_sqrt_den_eq {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    (((Real.sqrt m).convergent k).den : ℤ) =
      GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m)) 1 0 := by
  have hconv := convergent_sqrtCompleteQuot_eq hm hsq k 0
  simp only [sqrtPQ_zero, Int.cast_zero, zero_add, Int.cast_one, div_one] at hconv
  have heta : (fun i ↦ sqrtDigit m i) = sqrtDigit m := rfl
  rw [heta] at hconv
  obtain ⟨_, hq1, hcop⟩ := continuantMatrix_sqrtDigit_coprime_pos hm hsq k
  rw [hconv]
  exact_mod_cast Rat.den_div_eq_of_coprime (by omega) hcop

end SqrtRPCF

/-! ### Periodicity of `√m` and Fundamental Solutions from RPCF Expansions -/

section PeriodicityAndFundamental

private lemma sqrtConj_step {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) (k : ℕ) :
    (((sqrtPQ m k).1 : ℝ) - Real.sqrt m) / (sqrtPQ m k).2 - sqrtDigit m k =
      ((((sqrtPQ m (k + 1)).1 : ℝ) - Real.sqrt m) / (sqrtPQ m (k + 1)).2)⁻¹ := by
  rw [← (sqrtPQ_step_algebra hm hsq k (one_le_sqrtQ hm hsq k) (sqrtQ_dvd_sub_sq hm hsq k)).2.2.2,
    inv_inv]

private lemma sqrtPQ_pred_eq_of_succ_eq {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (heq : sqrtPQ m (r + 1) = sqrtPQ m (s + 1)) :
    sqrtPQ m r = sqrtPQ m s := by
  have hβr := sqrtConj_step hm hsq r
  have hβs := sqrtConj_step hm hsq s
  have hred_r := sqrtPQ_reduced hm hsq hr
  have hred_s := sqrtPQ_reduced hm hsq hs
  have hfl_r : ⌊(sqrtDigit m r : ℝ) - (((sqrtPQ m r).1 : ℝ) - Real.sqrt m) / (sqrtPQ m r).2⌋ =
      sqrtDigit m r := by rw [Int.floor_eq_iff]; constructor <;> linarith [hred_r.2.1, hred_r.2.2.1]
  have hfl_s : ⌊(sqrtDigit m s : ℝ) - (((sqrtPQ m s).1 : ℝ) - Real.sqrt m) / (sqrtPQ m s).2⌋ =
      sqrtDigit m s := by rw [Int.floor_eq_iff]; constructor <;> linarith [hred_s.2.1, hred_s.2.2.1]
  have hdig : sqrtDigit m r = sqrtDigit m s := by
    rw [← hfl_r, ← hfl_s]; congr 1; rw [heq] at hβr; linarith
  have hβ_eq : (((sqrtPQ m r).1 : ℝ) + (-1) * Real.sqrt m) / (sqrtPQ m r).2 =
      (((sqrtPQ m s).1 : ℝ) + (-1) * Real.sqrt m) / (sqrtPQ m s).2 := by
    have hdigR : (sqrtDigit m r : ℝ) = (sqrtDigit m s : ℝ) := by exact_mod_cast hdig
    have hdiff : (((sqrtPQ m r).1 : ℝ) - Real.sqrt m) / (sqrtPQ m r).2 =
        (((sqrtPQ m s).1 : ℝ) - Real.sqrt m) / (sqrtPQ m s).2 := by
      rw [heq] at hβr; linarith [hdigR, hβs]
    simpa [sub_eq_add_neg] using hdiff
  have hPQ := sqrt_inv_eq_of_eq hm hsq (-1) (Or.inr rfl) hβ_eq
    (by linarith [one_le_sqrtQ hm hsq r]) (by linarith [one_le_sqrtQ hm hsq s])
  exact Prod.ext hPQ.1 hPQ.2

private lemma sqrtPQ_eq_of_succ_eq_one {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    {d : ℕ} (hd : 1 ≤ d) (heq : sqrtPQ m (d + 1) = sqrtPQ m 1) :
    sqrtPQ m d = (⌊Real.sqrt m⌋, 1) := by
  have hβd := sqrtConj_step hm hsq d
  have hβ0 := sqrtConj_step hm hsq 0
  simp only [sqrtPQ_zero, Int.cast_zero, Int.cast_one, zero_sub, div_one, sqrtDigit_zero] at hβ0
  rw [heq, ← hβ0] at hβd
  have hred := sqrtPQ_reduced hm hsq hd
  have hdig : sqrtDigit m d = 2 * ⌊Real.sqrt m⌋ := by
    have hfl_l : ⌊(sqrtDigit m d : ℝ) - (((sqrtPQ m d).1 : ℝ) - Real.sqrt m) / (sqrtPQ m d).2⌋ =
        sqrtDigit m d := by rw [Int.floor_eq_iff]; constructor <;> linarith [hred.2.1, hred.2.2.1]
    have hfl_r : ⌊(⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m⌋ = 2 * ⌊Real.sqrt m⌋ := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨by linarith [Int.floor_le (Real.sqrt m)],
        by linarith [Int.lt_floor_add_one (Real.sqrt m)]⟩
    rw [← hfl_l, ← hfl_r]; congr 1; linarith
  have hβ_eq : (((sqrtPQ m d).1 : ℝ) + (-1) * Real.sqrt m) / (sqrtPQ m d).2 =
      ((⌊Real.sqrt m⌋ : ℝ) + (-1) * Real.sqrt m) / (1 : ℤ) := by
    have hdiff : (((sqrtPQ m d).1 : ℝ) - Real.sqrt m) / (sqrtPQ m d).2 =
        (⌊Real.sqrt m⌋ : ℝ) - Real.sqrt m := by
      rw [hdig] at hβd; push_cast at hβd; linarith
    simpa [sub_eq_add_neg] using hdiff
  have hPQ := sqrt_inv_eq_of_eq hm hsq (-1) (Or.inr rfl) hβ_eq
    (by linarith [one_le_sqrtQ hm hsq d]) one_ne_zero
  exact Prod.ext hPQ.1 hPQ.2

/-- Existence of a positive index $k \ge 1$ with denominator $Q_k = 1$ in the quadratic
complete-quotient sequence of $\sqrt{m}$ for non-square $m \ge 2$. -/
theorem exists_sqrtQ_eq_one {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    ∃ k : ℕ, 1 ≤ k ∧ (sqrtPQ m k).2 = 1 := by
  let S : Finset (ℤ × ℤ) := Finset.Icc 1 ⌊Real.sqrt m⌋ ×ˢ Finset.Icc 1 (2 * ⌊Real.sqrt m⌋)
  have hmem : ∀ j : ℕ, sqrtPQ m (j + 1) ∈ S := fun j ↦ by
    have hr := sqrtPQ_reduced hm hsq (by omega : 1 ≤ j + 1)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr.2.2.2.1, hr.2.2.2.2.1⟩,
      Finset.mem_Icc.mpr ⟨one_le_sqrtQ hm hsq (j + 1), hr.2.2.2.2.2⟩⟩
  have hnot_inj : ¬ Set.InjOn (fun j ↦ sqrtPQ m (j + 1)) (Finset.range (S.card + 1) : Set ℕ) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (fun j ↦ sqrtPQ m (j + 1))
      (fun j _ ↦ Finset.mem_coe.mpr (hmem j)) hinj
    rw [Finset.card_range] at hle; omega
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall, exists_prop] at hnot_inj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hnot_inj
  wlog hij : i < j generalizing i j with H
  · exact H j hj i hi heq.symm (Ne.symm hne) (by omega)
  set d : ℕ := j - i
  have hd : 1 ≤ d := by omega
  have hshift : ∀ t : ℕ, sqrtPQ m (t + 1) = sqrtPQ m (t + d + 1) →
      sqrtPQ m 1 = sqrtPQ m (d + 1) := by
    intro t; induction t with
    | zero => intro h; simpa using h
    | succ t ih =>
      intro h
      exact ih (sqrtPQ_pred_eq_of_succ_eq hm hsq (by omega) (by omega)
        (by simpa [add_assoc, add_comm, add_left_comm] using h))
  have h1 : sqrtPQ m (d + 1) = sqrtPQ m 1 :=
    (hshift i (by simpa [d, show i + (j - i) = j by omega] using heq)).symm
  exact ⟨d, hd, congrArg Prod.snd (sqrtPQ_eq_of_succ_eq_one hm hsq hd h1)⟩

/-- Minimal period $l \ge 1$ of the RPCF expansion of $\sqrt{m}$, defined as the least $k \ge 1$
with $Q_k = 1$ (defaulting to $0$ when the set is empty). -/
noncomputable def sqrtPeriod (m : ℤ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ (sqrtPQ m k).2 = 1}

/-- Definitional formula for `sqrtPeriod`. -/
theorem sqrtPeriod_def (m : ℤ) :
    sqrtPeriod m = sInf {k : ℕ | 1 ≤ k ∧ (sqrtPQ m k).2 = 1} := by rfl

/-- For non-square $m \ge 2$, the period `sqrtPeriod m` satisfies `1 ≤ sqrtPeriod m`. -/
theorem one_le_sqrtPeriod {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) : 1 ≤ sqrtPeriod m :=
  (Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ (sqrtPQ m k).2 = 1}) (exists_sqrtQ_eq_one hm hsq)).1

/-- For non-square $m \ge 2$, the denominator at index `sqrtPeriod m` equals $1$. -/
theorem sqrtQ_sqrtPeriod {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (sqrtPQ m (sqrtPeriod m)).2 = 1 :=
  (Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ (sqrtPQ m k).2 = 1}) (exists_sqrtQ_eq_one hm hsq)).2

/-- `sqrtPeriod m` is at most any positive index $k \ge 1$ with $Q_k = 1$. -/
theorem sqrtPeriod_le_of_sqrtQ_eq_one {m : ℤ} {k : ℕ} (hk : 1 ≤ k) (hQ : (sqrtPQ m k).2 = 1) :
    sqrtPeriod m ≤ k :=
  Nat.sInf_le ⟨hk, hQ⟩

/-- Periodicity of `Pell.sqrtPQ`: for non-square $m \ge 2$ and all $n \ge 1$,
`sqrtPQ m (n + sqrtPeriod m) = sqrtPQ m n`. -/
theorem sqrtPQ_add_sqrtPeriod {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) {n : ℕ} (hn : 1 ≤ n) :
    sqrtPQ m (n + sqrtPeriod m) = sqrtPQ m n := by
  set l := sqrtPeriod m
  have hl : 1 ≤ l := one_le_sqrtPeriod hm hsq
  have hQl : (sqrtPQ m l).2 = 1 := sqrtQ_sqrtPeriod hm hsq
  have hPl : (sqrtPQ m l).1 = ⌊Real.sqrt m⌋ := by
    have hred := sqrtPQ_reduced hm hsq hl
    rw [hQl, Int.cast_one, div_one] at hred
    have h2 : (⌊Real.sqrt m⌋ - 1 : ℤ) < (sqrtPQ m l).1 := by
      exact_mod_cast (by linarith [Int.floor_le (Real.sqrt m), hred.2.1] :
        (⌊Real.sqrt m⌋ : ℝ) - 1 < (sqrtPQ m l).1)
    omega
  have hPQl : sqrtPQ m l = (⌊Real.sqrt m⌋, 1) := Prod.ext hPl hQl
  have hbase : sqrtPQ m (1 + l) = sqrtPQ m 1 := by
    rw [add_comm 1 l, sqrtPQ_succ, sqrtPQ_succ, hPQl, sqrtPQ_zero]
    ext <;> dsimp only <;> simp only [add_zero, Int.ediv_one, mul_one, sub_zero] <;> ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    rw [show k + 1 + 1 + l = (k + 1 + l) + 1 by omega, sqrtPQ_succ, ih (by omega)]; rfl

/-- Periodicity of `Pell.sqrtDigit`: for non-square $m \ge 2$ and all $n \ge 1$,
`sqrtDigit m (n + sqrtPeriod m) = sqrtDigit m n`. -/
theorem sqrtDigit_add_sqrtPeriod {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) {n : ℕ} (hn : 1 ≤ n) :
    sqrtDigit m (n + sqrtPeriod m) = sqrtDigit m n := by
  rw [sqrtDigit_def, sqrtDigit_def, sqrtPQ_add_sqrtPeriod hm hsq hn]

/-- Minimality of `Pell.sqrtPeriod`: any positive period $d$ of $n \mapsto \mathrm{sqrtDigit}\,m\,n$
for $n \ge 1$ satisfies `sqrtPeriod m ≤ d`. -/
theorem sqrtPeriod_le_of_periodic {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) {d : ℕ} (hd : 1 ≤ d)
    (hper : ∀ n, 1 ≤ n → sqrtDigit m (n + d) = sqrtDigit m n) : sqrtPeriod m ≤ d := by
  have hfr_mem : Int.fract (Real.sqrt m) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hcf_shift : ∀ k (x : ℝ) (n : ℕ), 1 ≤ n →
      GenContFract.cfDigit (GenContFract.gaussMap^[k] x) n = GenContFract.cfDigit x (k + n) := by
    intro k; induction k with
    | zero => intro x n _; simp
    | succ k ih =>
      intro x n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Function.iterate_succ_apply, ih (GenContFract.gaussMap x) (j + 1) (by omega),
        show k + (j + 1) = (k + j) + 1 by omega, GenContFract.cfDigit_gaussMap]
      congr 1; omega
  have hcf_eq : GenContFract.cfDigit (GenContFract.gaussMap^[d] (Int.fract (Real.sqrt m))) =
      GenContFract.cfDigit (Int.fract (Real.sqrt m)) := by
    ext n; cases n with
    | zero => simp
    | succ n =>
      rw [hcf_shift d _ (n + 1) (by omega), show d + (n + 1) = d + n + 1 by omega]
      have h1 := cfDigit_fract_sqrt_eq_sqrtDigit hm hsq (d + n)
      have h2 := cfDigit_fract_sqrt_eq_sqrtDigit hm hsq n
      have h3 := hper (n + 1) (by omega)
      rw [show n + 1 + d = d + n + 1 by omega] at h3
      exact_mod_cast (by rw [h1, h3, ← h2] :
        (GenContFract.cfDigit (Int.fract (Real.sqrt m)) (d + n + 1) : ℤ) =
          (GenContFract.cfDigit (Int.fract (Real.sqrt m)) (n + 1) : ℤ))
  have hpos_cf : ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit (Int.fract (Real.sqrt m)) n := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := cfDigit_fract_sqrt_eq_sqrtDigit hm hsq k
    have := one_le_sqrtDigit_succ hm hsq k; omega
  have hgm_eq : GenContFract.gaussMap^[d] (Int.fract (Real.sqrt m)) = Int.fract (Real.sqrt m) := by
    rw [GenContFract.eq_infEvalInt_of_one_le_cfDigit
        (GenContFract.iterate_gaussMap_mem_Ico hfr_mem d) (by rwa [hcf_eq]),
      hcf_eq, ← GenContFract.eq_infEvalInt_of_one_le_cfDigit hfr_mem hpos_cf]
  rw [iterate_gaussMap_fract_sqrt hm hsq d,
    show Int.fract (Real.sqrt m) = GenContFract.gaussMap^[0] (Int.fract (Real.sqrt m)) from rfl,
    iterate_gaussMap_fract_sqrt hm hsq 0] at hgm_eq
  have hα_eq : (((sqrtPQ m (d + 1)).1 : ℝ) + 1 * Real.sqrt m) / (sqrtPQ m (d + 1)).2 =
      (((sqrtPQ m 1).1 : ℝ) + 1 * Real.sqrt m) / (sqrtPQ m 1).2 := by
    simpa using inv_injective hgm_eq
  have hPQ1 := sqrt_inv_eq_of_eq hm hsq 1 (Or.inl rfl) hα_eq
    (by linarith [one_le_sqrtQ hm hsq (d + 1)]) (by linarith [one_le_sqrtQ hm hsq 1])
  exact sqrtPeriod_le_of_sqrtQ_eq_one hd
    (congrArg Prod.snd (sqrtPQ_eq_of_succ_eq_one hm hsq hd (Prod.ext hPQ1.1 hPQ1.2)))

private lemma continuantMatrix_sqrtDigit_den_mono {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    Monotone (fun k ↦ GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m)) 1 0) :=
  monotone_nat_of_le_succ fun k ↦ by
    set M := GenContFract.continuantMatrix ((List.range (k + 1)).map (sqrtDigit m))
    have hM' := continuantMatrix_range_succ (sqrtDigit m) (k + 1)
    have h10 : GenContFract.continuantMatrix ((List.range (k + 2)).map (sqrtDigit m)) 1 0 =
        M 1 0 * sqrtDigit m (k + 1) + M 1 1 := by
      rw [hM', Matrix.mul_apply, Fin.sum_univ_two]; simp [M]
    have h11_nonneg : 0 ≤ M 1 1 := by
      cases k with
      | zero => simp [M]
      | succ k' =>
        have hlist : (List.range (k' + 2)).map (sqrtDigit m) =
            sqrtDigit m 0 :: (List.range k').map (fun i ↦ sqrtDigit m (i + 1)) ++
              [sqrtDigit m (k' + 1)] := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.range_succ_eq_map,
            List.map_cons, List.map_map]; rfl
        rw [show M 1 1 = GenContFract.continuant ((List.range k').map (fun i ↦ sqrtDigit m (i + 1)))
          by simp only [M, hlist]; exact GenContFract.continuantMatrix_one_one _ _ _]
        exact (GenContFract.continuant_pos fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨i, _, rfl⟩; exact one_le_sqrtDigit hm hsq _).le
    rw [h10]
    nlinarith [(continuantMatrix_sqrtDigit_coprime_pos hm hsq k).2.1,
      one_le_sqrtDigit_succ hm hsq k]

/-- Exact identification of the $(l - 1)$-th convergent continuants of $\sqrt{m}$ ($l =
\mathrm{sqrtPeriod}\,m$) with the canonical minimal positive signed Pell solution
`(fundX m, fundY m)`. -/
theorem continuantMatrix_sqrtDigit_sqrtPeriod_eq_fund {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    let l := sqrtPeriod m
    let M := GenContFract.continuantMatrix ((List.range l).map (sqrtDigit m))
    M 0 0 = fundX m ∧ M 1 0 = fundY m := by
  set l := sqrtPeriod m
  have hl : 1 ≤ l := one_le_sqrtPeriod hm hsq
  have hlm : l - 1 + 1 = l := by omega
  set M := GenContFract.continuantMatrix ((List.range l).map (sqrtDigit m))
  have hMpell : (M 0 0) ^ 2 - m * (M 1 0) ^ 2 = (-1) ^ l := by
    have h := continuantMatrix_sqrtDigit_pell_eq hm hsq (l - 1)
    dsimp only at h; rw [hlm, sqrtQ_sqrtPeriod hm hsq, mul_one] at h; exact h
  have hMsol : IsSignedPellSolution m (M 0 0) (M 1 0) := by
    rw [isSignedPellSolution_iff, hMpell]
    rcases Nat.even_or_odd l with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hk, ← two_mul, pow_mul]; norm_num
    · right; rw [hk, pow_succ, pow_mul]; norm_num
  obtain ⟨hM00_ge, hM10_ge, _⟩ := hlm ▸ continuantMatrix_sqrtDigit_coprime_pos hm hsq (l - 1)
  have hle_M10 : fundY m ≤ M 1 0 :=
    fundY_le_of_isSignedPellSolution hm hsq hM00_ge hM10_ge hMsol
  set x := fundX m; set y := fundY m
  have hx1 : 1 ≤ x := one_le_fundX m; have hy1 : 1 ≤ y := one_le_fundY hm hsq
  have hxy_sol : IsSignedPellSolution m x y := isSignedPellSolution_fund hm hsq
  have hxy_cop : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.mp <| by
    rcases hxy_sol with h1 | h1
    · exact ⟨x, -m * y, by linear_combination h1⟩
    · exact ⟨-x, m * y, by linear_combination -h1⟩
  set q : ℚ := (x : ℚ) / (y : ℚ)
  have hq_num : q.num = x := Rat.num_div_eq_of_coprime (by omega) hxy_cop
  have hq_den : (q.den : ℤ) = y := by
    have hy0 : (0 : ℤ) < y := by omega
    exact Rat.den_div_eq_of_coprime hy0 hxy_cop
  have h2y_lt : 2 * (y : ℝ) < (x : ℝ) + (y : ℝ) * Real.sqrt m := by
    by_cases hy_eq1 : y = 1
    · rw [hy_eq1]; push_cast; linarith [show (1 : ℝ) ≤ x by exact_mod_cast hx1, one_lt_sqrt_of hm]
    · have hy2 : 2 ≤ y := by omega
      have hx_gt_y : y < x := by
        have : y ^ 2 < x ^ 2 := by rcases hxy_sol with h1 | h1 <;> nlinarith
        nlinarith
      nlinarith [show (y : ℝ) < x by exact_mod_cast hx_gt_y,
        show (0 : ℝ) < y by exact_mod_cast (by omega : 0 < y), one_lt_sqrt_of hm]
  have hleg : |Real.sqrt m - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    have hyR_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hqR : (q : ℝ) = (x : ℝ) / (y : ℝ) := by simp [q]
    have hqdenR : (q.den : ℝ) = (y : ℝ) := by exact_mod_cast hq_den
    have hsum_pos : 0 < (x : ℝ) + (y : ℝ) * Real.sqrt m := by positivity
    have hnorm : |((x : ℝ) - (y : ℝ) * Real.sqrt m) * ((x : ℝ) + (y : ℝ) * Real.sqrt m)| = 1 := by
      have heq : ((x : ℝ) - (y : ℝ) * Real.sqrt m) * ((x : ℝ) + (y : ℝ) * Real.sqrt m) =
          ((x ^ 2 - m * y ^ 2 : ℤ) : ℝ) := by
        push_cast; linear_combination -(y : ℝ) ^ 2 * sqrt_sq_of hm
      rw [heq]; rcases hxy_sol with h1 | h1 <;> rw [h1] <;> norm_num
    have hdiff : |Real.sqrt m - (x : ℝ) / (y : ℝ)| =
        1 / ((y : ℝ) * ((x : ℝ) + (y : ℝ) * Real.sqrt m)) := by
      have h1 : Real.sqrt m - (x : ℝ) / (y : ℝ) = -((x : ℝ) - (y : ℝ) * Real.sqrt m) / (y : ℝ) := by
        field_simp [hyR_pos.ne']; ring
      rw [h1, abs_div, abs_neg, abs_of_pos hyR_pos]
      rw [abs_mul, abs_of_pos hsum_pos] at hnorm
      field_simp [hyR_pos.ne', hsum_pos.ne']; linarith
    rw [hqR, hqdenR, hdiff]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent hleg
  have hpx : x = GenContFract.continuantMatrix ((List.range (j + 1)).map (sqrtDigit m)) 0 0 := by
    rw [← hq_num, hj, convergent_sqrt_num_eq hm hsq j]
  have hqy : y = GenContFract.continuantMatrix ((List.range (j + 1)).map (sqrtDigit m)) 1 0 := by
    rw [← hq_den, hj, convergent_sqrt_den_eq hm hsq j]
  have hQj1 : (sqrtPQ m (j + 1)).2 = 1 := by
    have hpell := continuantMatrix_sqrtDigit_pell_eq hm hsq j
    dsimp only at hpell; rw [← hpx, ← hqy] at hpell
    have hQpos := one_le_sqrtQ hm hsq (j + 1)
    have habs : |(sqrtPQ m (j + 1)).2| = 1 := by
      have h1 : |(-1 : ℤ) ^ (j + 1) * (sqrtPQ m (j + 1)).2| = 1 := by
        rw [← hpell]; rcases hxy_sol with h | h <;> rw [h] <;> norm_num
      simpa [abs_mul, abs_pow] using h1
    rwa [abs_of_nonneg (by omega)] at habs
  have hl_le : l ≤ j + 1 := sqrtPeriod_le_of_sqrtQ_eq_one (by omega) hQj1
  have hM10_le : M 1 0 ≤ y := by
    rw [hqy]
    simpa [M, hlm] using continuantMatrix_sqrtDigit_den_mono hm hsq (show l - 1 ≤ j by omega)
  have hy_eq : M 1 0 = fundY m := le_antisymm hM10_le hle_M10
  exact ⟨(hy_eq ▸ hMsol).eq_of_y_eq hm hxy_sol hM00_ge hx1 hy1, hy_eq⟩

/-- **Classical RPCF fundamental-solution theorem**: for non-square $m \ge 2$ with RPCF period
$l = \mathrm{sqrtPeriod}\,m$, the $(l - 1)$-th convergent continuant pair $(p_{l-1}, q_{l-1})$
is a fundamental solution of $x^2 - m y^2 = \pm 1$. -/
theorem isFundamentalSignedPell_sqrt_rpcf {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    let l := sqrtPeriod m
    let M := GenContFract.continuantMatrix ((List.range l).map (sqrtDigit m))
    IsFundamentalSignedPell m (M 0 0) (M 1 0) := by
  dsimp only
  obtain ⟨hx, hy⟩ := continuantMatrix_sqrtDigit_sqrtPeriod_eq_fund hm hsq
  rw [hx, hy]
  exact isFundamentalSignedPell_fund hm hsq

/-- **Explicit minimal-period RPCF fundamental-solution theorem**: if $\sqrt{m}$ (with non-square
$m \ge 2$) admits an RPCF expansion $[a_0; \overline{\mathrm{per}}]$ with positive integer entries
and minimal period `per`, then the continuant pair of `a0 :: per.dropLast` is a fundamental
solution of $x^2 - m y^2 = \pm 1$. -/
theorem isFundamentalSignedPell_of_rpcf_sqrt {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    {a0 : ℤ} {per : List ℤ} (hper : per ≠ []) (hpos : ∀ a ∈ per, 1 ≤ a)
    (hmin : ∀ d (hd : 0 < d) (hdl : d < per.length),
      ¬ (∀ i (hi : i < per.length), per[i] = per[i % d]'((Nat.mod_lt i hd).trans hdl)))
    (hval : GenContFract.infEvalInt a0
      (fun n ↦ if n = 0 then 0 else
        (per[(n - 1) % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper))).toNat) =
      Real.sqrt m) :
    let M := GenContFract.continuantMatrix (a0 :: per.dropLast)
    IsFundamentalSignedPell m (M 0 0) (M 1 0) := by
  dsimp only
  have hLpos : 0 < per.length := List.length_pos_of_ne_nil hper
  let a : ℕ → ℕ := fun n ↦ if n = 0 then 0 else
    (per[(n - 1) % per.length]'(Nat.mod_lt _ hLpos)).toNat
  have ha_cast : ∀ n, 1 ≤ n →
      (a n : ℤ) = per[(n - 1) % per.length]'(Nat.mod_lt _ hLpos) := fun n hn ↦ by
    have hne : n ≠ 0 := by omega
    simp only [a, hne, ↓reduceIte]
    have hge := hpos _ (List.getElem_mem (Nat.mod_lt (n - 1) hLpos))
    exact Int.toNat_of_nonneg (by omega)
  have ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n := fun n hn ↦ by
    have := hpos _ (List.getElem_mem (Nat.mod_lt (n - 1) hLpos)); have := ha_cast n hn; omega
  have hadd : Real.sqrt m = (a0 : ℝ) + GenContFract.infEvalInt 0 a := by
    rw [← hval]; exact GenContFract.infEvalInt_eq_add a0 ha_pos
  have ha0_eq : a0 = ⌊Real.sqrt m⌋ := by
    symm; rw [Int.floor_eq_iff]
    exact ⟨by linarith [GenContFract.infEvalInt_zero_pos ha_pos],
      by linarith [GenContFract.infEvalInt_zero_lt_one ha_pos]⟩
  have hfr_eq : Int.fract (Real.sqrt m) = GenContFract.infEvalInt 0 a := by
    rw [Int.fract, ← ha0_eq]; linarith
  have hdig_eq : ∀ n, 1 ≤ n →
      sqrtDigit m n = per[(n - 1) % per.length]'(Nat.mod_lt _ hLpos) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← cfDigit_fract_sqrt_eq_sqrtDigit hm hsq k, hfr_eq,
      GenContFract.cfDigit_infEvalInt_zero ha_pos (by omega)]
    exact ha_cast (k + 1) (by omega)
  have hl_le : sqrtPeriod m ≤ per.length :=
    sqrtPeriod_le_of_periodic hm hsq hLpos fun n hn ↦ by
      rw [hdig_eq (n + per.length) (by omega), hdig_eq n hn]; congr 1
      rw [show n + per.length - 1 = (n - 1) + per.length by omega, Nat.add_mod_right]
  have hper_dig : ∀ q r : ℕ, 1 ≤ r → sqrtDigit m (r + q * sqrtPeriod m) = sqrtDigit m r := by
    intro q; induction q with
    | zero => intro r _; simp
    | succ q ih =>
      intro r hr
      rw [show r + (q + 1) * sqrtPeriod m = (r + q * sqrtPeriod m) + sqrtPeriod m by ring,
        sqrtDigit_add_sqrtPeriod hm hsq (by omega), ih r hr]
  have hl_eq : sqrtPeriod m = per.length := by
    refine le_antisymm hl_le (le_of_not_gt fun hlt ↦ ?_)
    have hl_pos : 0 < sqrtPeriod m := one_le_sqrtPeriod hm hsq
    refine hmin (sqrtPeriod m) hl_pos hlt fun i hi ↦ ?_
    have h1 : per[i] = sqrtDigit m (i + 1) := by
      simpa [Nat.mod_eq_of_lt hi] using (hdig_eq (i + 1) (by omega)).symm
    have h2 : sqrtDigit m (i + 1) = sqrtDigit m (i % sqrtPeriod m + 1) := by
      have hdm : i % sqrtPeriod m + 1 + (i / sqrtPeriod m) * sqrtPeriod m = i + 1 := by
        linarith [Nat.div_add_mod i (sqrtPeriod m), mul_comm (sqrtPeriod m) (i / sqrtPeriod m)]
      rw [← hdm]; exact hper_dig (i / sqrtPeriod m) (i % sqrtPeriod m + 1) (by omega)
    have h3 : sqrtDigit m (i % sqrtPeriod m + 1) =
        per[i % sqrtPeriod m]'((Nat.mod_lt i hl_pos).trans hlt) := by
      simpa [Nat.mod_eq_of_lt ((Nat.mod_lt i hl_pos).trans hlt)] using
        hdig_eq (i % sqrtPeriod m + 1) (by omega)
    rw [h1, h2, h3]
  have hlist_eq : a0 :: per.dropLast = (List.range (sqrtPeriod m)).map (sqrtDigit m) := by
    refine List.ext_getElem (by simp [hl_eq]; omega) fun i h1 h2 ↦ ?_
    have hi : i < per.length := by simpa [hl_eq] using h2
    cases i with
    | zero => simp [ha0_eq]
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_dropLast, List.getElem_map,
        List.getElem_range]
      simpa [Nat.mod_eq_of_lt (show k < per.length by omega)] using
        (hdig_eq (k + 1) (by omega)).symm
  rw [hlist_eq]
  exact isFundamentalSignedPell_sqrt_rpcf hm hsq

end PeriodicityAndFundamental

end Papers.arxiv_2208_08347
