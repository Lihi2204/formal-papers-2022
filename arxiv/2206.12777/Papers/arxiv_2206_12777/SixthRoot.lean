module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Primitive Sixth Root of Unity and Eisenstein Sector Arithmetic

Algebraic and trigonometric foundations for the primitive sixth root of unity
$\omega = \frac{1}{2} + \frac{\sqrt{3}}{2}\mathrm{i}$, the cyclic group
$\mathfrak{W} = \{\omega^i \mid 0 \le i \le 5\}$, and digon-free Eisenstein combinations
$p + q\omega + r\overline{\omega}$ ($p, q, r \in \mathbb{N}$, $q = 0 \lor r = 0$), adapted from
Section 1 and Section 3 of Bo-Jun Yuan, Shaowei Sun, and Dijian Wang,
*Hermitian adjacency matrices of mixed multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.sixthRootOmega`: primitive sixth root of unity $\omega$.
* `Papers.arxiv_2206_12777.sixthRootsSet`, `Papers.arxiv_2206_12777.sixthRootsSubgroup`,
  `Papers.arxiv_2206_12777.finSixEquivSixthRootsSubgroup`: six-element multiplicative group
  $\mathfrak{W} \le \mathbb{C}^\times$ and explicit bijection with `Fin 6`.
* `Papers.arxiv_2206_12777.sixthRootOmega_sector_eq_iff`: uniqueness of $(p, q, r)$ in a
  digon-free Eisenstein combination $p + q\omega + r\overline{\omega}$.
* `Papers.arxiv_2206_12777.SixthRootSectorRel`,
  `Papers.arxiv_2206_12777.sixthRootOmega_pow_mul_sector_eq_iff`,
  `Papers.arxiv_2206_12777.sixthRootOmega_pow_mul_edgeWeight_alphabet_iff`: six-case rotation
  laws under multiplication by $\omega^k \in \mathfrak{W}$.
* `Papers.arxiv_2206_12777.sixthRootsSubgroup_coe_eq_star_iff`: characterization of real vs
  non-real elements of $\mathfrak{W}$ under complex conjugation.

## Source correspondence

* Section 1 (lines 160–165): `sixthRootOmega`, `sixthRootOmega_add_star`, `sixthRootOmega_sq`.
* Section 2.1 (lines 217–225): `sixthRootOmega_eq_cos_add_sin_pi_div_three`,
  `re_sixthRootOmega_zpow`.
* Section 3 (lines 318, 365–373, 608): `sixthRootsSet`, `sixthRootsSubgroup`,
  `finSixEquivSixthRootsSubgroup`, `SixthRootSectorRel`,
  `sixthRootOmega_pow_mul_sector_eq_iff`, `sixthRootOmega_pow_mul_edgeWeight_alphabet_iff`.
* Section 4 (lines 736–738): `sixthRootsSubgroup_coe_eq_star_iff`,
  `card_real_sixthRootsSubgroup`, `card_nonreal_sixthRootsSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Complex Set

/-- The primitive sixth root of unity $\omega = \frac{1}{2} + \frac{\sqrt{3}}{2}\mathrm{i}$. -/
noncomputable def sixthRootOmega : ℂ := 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I
theorem sixthRootOmega_def :
    sixthRootOmega = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := (rfl)
@[simp, grind =] theorem sixthRootOmega_re : sixthRootOmega.re = 1 / 2 := by simp [sixthRootOmega]
@[simp, grind =] theorem sixthRootOmega_im : sixthRootOmega.im = Real.sqrt 3 / 2 := by
  simp [sixthRootOmega]
private theorem sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)

/-- Complex conjugation sends $\omega$ to $\frac{1}{2} - \frac{\sqrt{3}}{2}\mathrm{i}$. -/
theorem star_sixthRootOmega :
    star sixthRootOmega = 1 / 2 - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  apply Complex.ext <;> simp [sixthRootOmega]
@[grind =] theorem sixthRootOmega_add_star : sixthRootOmega + star sixthRootOmega = 1 := by
  apply Complex.ext
  · simp; norm_num
  · simp
@[grind =] theorem star_add_sixthRootOmega : star sixthRootOmega + sixthRootOmega = 1 := by
  rw [add_comm, sixthRootOmega_add_star]
@[grind =] theorem sixthRootOmega_mul_star : sixthRootOmega * star sixthRootOmega = 1 := by
  apply Complex.ext
  · simp only [mul_re, sixthRootOmega_re, star_def, conj_re, sixthRootOmega_im, conj_im, mul_neg,
      sub_neg_eq_add, one_re]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [mul_im, sixthRootOmega_re, star_def, conj_im, sixthRootOmega_im, conj_re, one_im]
    ring
@[grind =] theorem star_mul_sixthRootOmega : star sixthRootOmega * sixthRootOmega = 1 := by
  rw [mul_comm, sixthRootOmega_mul_star]
@[simp] theorem sixthRootOmega_ne_zero : sixthRootOmega ≠ 0 :=
  fun h ↦ by simpa [h] using sixthRootOmega_mul_star
theorem inv_sixthRootOmega : sixthRootOmega⁻¹ = star sixthRootOmega :=
  inv_eq_of_mul_eq_one_right sixthRootOmega_mul_star
@[simp, grind =] theorem norm_sixthRootOmega : ‖sixthRootOmega‖ = 1 := by
  have hsq : ‖sixthRootOmega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sixthRootOmega_re, sixthRootOmega_im]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg sixthRootOmega]

/-- Minimal-polynomial relation $\omega^2 = \omega - 1$ of the primitive sixth root of unity. -/
theorem sixthRootOmega_sq : sixthRootOmega ^ 2 = sixthRootOmega - 1 := by
  have h : sixthRootOmega * (1 - sixthRootOmega) = 1 := by
    rw [sub_eq_of_eq_add' sixthRootOmega_add_star.symm, sixthRootOmega_mul_star]
  linear_combination -h
@[simp, grind =] theorem sixthRootOmega_pow_three : sixthRootOmega ^ 3 = -1 := by
  linear_combination (sixthRootOmega + 1) * sixthRootOmega_sq
theorem sixthRootOmega_pow_four : sixthRootOmega ^ 4 = -sixthRootOmega := by
  calc sixthRootOmega ^ 4 = sixthRootOmega ^ 3 * sixthRootOmega := by ring
    _ = -sixthRootOmega := by rw [sixthRootOmega_pow_three]; ring
theorem sixthRootOmega_pow_five : sixthRootOmega ^ 5 = star sixthRootOmega := by
  rw [(sub_eq_of_eq_add' sixthRootOmega_add_star.symm).symm]
  linear_combination (sixthRootOmega ^ 3 + sixthRootOmega ^ 2 - 1) * sixthRootOmega_sq
@[simp, grind =] theorem sixthRootOmega_pow_six : sixthRootOmega ^ 6 = 1 := by
  calc sixthRootOmega ^ 6 = (sixthRootOmega ^ 3) ^ 2 := by ring
    _ = 1 := by rw [sixthRootOmega_pow_three]; norm_num
theorem sixthRootOmega_pow_add_six (n : ℕ) : sixthRootOmega ^ (n + 6) = sixthRootOmega ^ n := by
  rw [pow_add, sixthRootOmega_pow_six, mul_one]
private theorem sixthRootOmega_pow_mod_six (n : ℕ) :
    sixthRootOmega ^ (n % 6) = sixthRootOmega ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 6]
  rw [pow_add, pow_mul, sixthRootOmega_pow_six, one_pow, one_mul]
theorem zpow_sixthRootOmega_add_six (z : ℤ) : sixthRootOmega ^ (z + 6) = sixthRootOmega ^ z := by
  rw [zpow_add₀ sixthRootOmega_ne_zero]; norm_cast; rw [sixthRootOmega_pow_six, mul_one]
theorem zpow_sixthRootOmega_emod_six (z : ℤ) : sixthRootOmega ^ (z % 6) = sixthRootOmega ^ z := by
  conv_rhs => rw [← Int.emod_add_mul_ediv z 6]
  rw [zpow_add₀ sixthRootOmega_ne_zero, zpow_mul]
  have h6 : sixthRootOmega ^ (6 : ℤ) = 1 := by norm_cast; exact sixthRootOmega_pow_six
  rw [h6, one_zpow, mul_one]
theorem star_sixthRootOmega_pow (n : ℕ) :
    star (sixthRootOmega ^ n) = (star sixthRootOmega) ^ n := star_pow sixthRootOmega n
theorem star_sixthRootOmega_zpow (z : ℤ) :
    star (sixthRootOmega ^ z) = sixthRootOmega ^ (-z) := by
  rw [star_zpow₀, inv_sixthRootOmega.symm, zpow_neg, inv_zpow]

/-- Trigonometric representation $\omega = \cos(\pi/3) + \sin(\pi/3)\mathrm{i}$. -/
theorem sixthRootOmega_eq_cos_add_sin_pi_div_three :
    sixthRootOmega = Complex.cos (Real.pi / 3) + Complex.sin (Real.pi / 3) * Complex.I := by
  have hpi : (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  simp [sixthRootOmega]
theorem sixthRootOmega_eq_real_cos_add_sin_pi_div_three :
    sixthRootOmega = (Real.cos (Real.pi / 3) : ℂ) + (Real.sin (Real.pi / 3) : ℂ) * Complex.I := by
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]; simp [sixthRootOmega]
theorem sixthRootOmega_zpow_eq_cos_add_sin (z : ℤ) :
    sixthRootOmega ^ z = (Real.cos ((z : ℝ) * (Real.pi / 3)) : ℂ) +
      (Real.sin ((z : ℝ) * (Real.pi / 3)) : ℂ) * Complex.I := by
  have hexp : sixthRootOmega = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact sixthRootOmega_eq_real_cos_add_sin_pi_div_three
  rw [hexp, ← Complex.exp_int_mul]
  have harg : (z : ℂ) * (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (((z : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The real part of $\omega^z$ equals $\cos(z \pi / 3)$ for every integer $z$. -/
theorem re_sixthRootOmega_zpow (z : ℤ) :
    (sixthRootOmega ^ z).re = Real.cos ((z : ℝ) * (Real.pi / 3)) := by
  rw [sixthRootOmega_zpow_eq_cos_add_sin]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]

/-- The six-element set $\mathfrak{W} = \{\omega^i \mid 0 \le i \le 5\}$ of sixth roots of unity. -/
noncomputable def sixthRootsSet : Set ℂ := {z | ∃ i : Fin 6, z = sixthRootOmega ^ (i : ℕ)}
theorem sixthRootsSet_def : sixthRootsSet = {z | ∃ i : Fin 6, z = sixthRootOmega ^ (i : ℕ)} := (rfl)
@[simp, grind =] theorem mem_sixthRootsSet_iff {z : ℂ} :
    z ∈ sixthRootsSet ↔ ∃ i : Fin 6, z = sixthRootOmega ^ (i : ℕ) := Iff.rfl
theorem sixthRootOmega_pow_mem_sixthRootsSet (n : ℕ) : sixthRootOmega ^ n ∈ sixthRootsSet :=
  ⟨⟨n % 6, Nat.mod_lt n (by decide)⟩, (sixthRootOmega_pow_mod_six n).symm⟩
theorem sixthRootOmega_zpow_mem_sixthRootsSet (z : ℤ) : sixthRootOmega ^ z ∈ sixthRootsSet := by
  have h0 : 0 ≤ z % 6 := Int.emod_nonneg z (by decide)
  refine ⟨⟨(z % 6).toNat, by have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 6); omega⟩, ?_⟩
  rw [← zpow_sixthRootOmega_emod_six z]; conv_lhs => rw [← Int.toNat_of_nonneg h0]
  rw [zpow_natCast]
theorem one_mem_sixthRootsSet : (1 : ℂ) ∈ sixthRootsSet := ⟨0, by simp⟩
theorem neg_one_mem_sixthRootsSet : (-1 : ℂ) ∈ sixthRootsSet :=
  ⟨3, sixthRootOmega_pow_three.symm⟩
theorem sixthRootOmega_mem_sixthRootsSet : sixthRootOmega ∈ sixthRootsSet :=
  ⟨1, (pow_one sixthRootOmega).symm⟩
theorem star_sixthRootOmega_mem_sixthRootsSet : star sixthRootOmega ∈ sixthRootsSet :=
  ⟨5, sixthRootOmega_pow_five.symm⟩
theorem ne_zero_of_mem_sixthRootsSet {z : ℂ} (hz : z ∈ sixthRootsSet) : z ≠ 0 := by
  rcases hz with ⟨i, rfl⟩; exact pow_ne_zero _ sixthRootOmega_ne_zero
theorem norm_eq_one_of_mem_sixthRootsSet {z : ℂ} (hz : z ∈ sixthRootsSet) : ‖z‖ = 1 := by
  rcases hz with ⟨i, rfl⟩; simp
theorem mul_star_of_mem_sixthRootsSet {z : ℂ} (hz : z ∈ sixthRootsSet) : z * star z = 1 := by
  rcases hz with ⟨i, rfl⟩; rw [star_sixthRootOmega_pow, ← mul_pow, sixthRootOmega_mul_star, one_pow]
theorem inv_eq_star_of_mem_sixthRootsSet {z : ℂ} (hz : z ∈ sixthRootsSet) : z⁻¹ = star z :=
  inv_eq_of_mul_eq_one_right (mul_star_of_mem_sixthRootsSet hz)
theorem mul_mem_sixthRootsSet {z w : ℂ} (hz : z ∈ sixthRootsSet) (hw : w ∈ sixthRootsSet) :
    z * w ∈ sixthRootsSet := by
  rcases hz with ⟨i, rfl⟩; rcases hw with ⟨j, rfl⟩
  rw [← pow_add]; exact sixthRootOmega_pow_mem_sixthRootsSet _
theorem star_mem_sixthRootsSet {z : ℂ} (hz : z ∈ sixthRootsSet) : star z ∈ sixthRootsSet := by
  rcases hz with ⟨i, rfl⟩
  rw [show star (sixthRootOmega ^ (i : ℕ)) = sixthRootOmega ^ (-(i : ℤ)) by
    simpa only [zpow_natCast] using star_sixthRootOmega_zpow (i : ℤ)]
  exact sixthRootOmega_zpow_mem_sixthRootsSet _
theorem inv_mem_sixthRootsSet {z : ℂ} (hz : z ∈ sixthRootsSet) : z⁻¹ ∈ sixthRootsSet := by
  rw [inv_eq_star_of_mem_sixthRootsSet hz]; exact star_mem_sixthRootsSet hz

/-- The multiplicative subgroup $\mathfrak{W} \le \mathbb{C}^\times$ generated by $\omega$. -/
noncomputable def sixthRootsSubgroup : Subgroup ℂˣ where
  carrier := {u : ℂˣ | (u : ℂ) ∈ sixthRootsSet}
  mul_mem' hu hv := mul_mem_sixthRootsSet hu hv
  one_mem' := one_mem_sixthRootsSet
  inv_mem' hu := by
    change ((_⁻¹ : ℂˣ) : ℂ) ∈ sixthRootsSet; rw [Units.val_inv_eq_inv_val]
    exact inv_mem_sixthRootsSet hu
theorem sixthRootsSubgroup_def :
    (sixthRootsSubgroup : Set ℂˣ) = {u : ℂˣ | (u : ℂ) ∈ sixthRootsSet} := (rfl)
@[simp, grind =] theorem mem_sixthRootsSubgroup_iff {u : ℂˣ} :
    u ∈ sixthRootsSubgroup ↔ (u : ℂ) ∈ sixthRootsSet := Iff.rfl

private theorem int_add_mul_sixthRootOmega_eq_iff {a₁ b₁ a₂ b₂ : ℤ} :
    (a₁ : ℂ) + (b₁ : ℂ) * sixthRootOmega = (a₂ : ℂ) + (b₂ : ℂ) * sixthRootOmega ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have h0 : (((a₁ - a₂ : ℤ) : ℝ) : ℂ) + (((b₁ - b₂ : ℤ) : ℝ) : ℂ) * sixthRootOmega = 0 := by
    push_cast; linear_combination h
  have him : ((b₁ - b₂ : ℤ) : ℝ) * (Real.sqrt 3 / 2) = 0 := by simpa using congrArg Complex.im h0
  have hb : ((b₁ - b₂ : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp him).resolve_right (div_ne_zero sqrt_three_ne_zero two_ne_zero)
  have ha : ((a₁ - a₂ : ℤ) : ℝ) = 0 := by simpa [hb] using congrArg Complex.re h0
  have ha' : a₁ - a₂ = 0 := by exact_mod_cast ha
  have hb' : b₁ - b₂ = 0 := by exact_mod_cast hb
  omega

private def sixthRootCoords : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

private theorem sixthRootOmega_pow_eq_coords (i : Fin 6) :
    sixthRootOmega ^ (i : ℕ) =
      ((sixthRootCoords i).1 : ℂ) + ((sixthRootCoords i).2 : ℂ) * sixthRootOmega := by
  fin_cases i
  · simp [sixthRootCoords]
  · simp [sixthRootCoords]
  · simp [sixthRootCoords, sixthRootOmega_sq]; ring
  · simp [sixthRootCoords]
  · simp [sixthRootCoords, sixthRootOmega_pow_four]
  · simp [sixthRootCoords, sixthRootOmega_pow_five,
      (sub_eq_of_eq_add' sixthRootOmega_add_star.symm).symm]; ring

/-- Distinct exponents in `Fin 6` produce distinct powers of $\omega$. -/
theorem sixthRootOmega_pow_fin_injective :
    Function.Injective fun i : Fin 6 ↦ sixthRootOmega ^ (i : ℕ) := by
  intro i j hij
  dsimp only at hij
  rw [sixthRootOmega_pow_eq_coords i, sixthRootOmega_pow_eq_coords j,
    int_add_mul_sixthRootOmega_eq_iff] at hij
  have hpair : sixthRootCoords i = sixthRootCoords j := Prod.ext hij.1 hij.2
  revert i j hpair; decide

/-- Explicit bijection between `Fin 6` and the sixth-roots-of-unity subgroup $\mathfrak{W}$. -/
noncomputable def finSixEquivSixthRootsSubgroup : Fin 6 ≃ sixthRootsSubgroup :=
  Equiv.ofBijective
    (fun i ↦ ⟨Units.mk0 (sixthRootOmega ^ (i : ℕ)) (pow_ne_zero _ sixthRootOmega_ne_zero), i, rfl⟩)
    ⟨fun _ _ hij ↦
      sixthRootOmega_pow_fin_injective (congrArg (fun x : sixthRootsSubgroup ↦ (x.1 : ℂ)) hij),
     fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext (Units.ext hi.symm)⟩⟩
@[simp, grind =] theorem coe_finSixEquivSixthRootsSubgroup_apply (i : Fin 6) :
    ((finSixEquivSixthRootsSubgroup i : ℂˣ) : ℂ) = sixthRootOmega ^ (i : ℕ) := (rfl)
/-- Finite-type instance on `sixthRootsSubgroup` transported from `Fin 6`. -/
noncomputable instance instFintypeSixthRootsSubgroup : Fintype sixthRootsSubgroup :=
  Fintype.ofEquiv (Fin 6) finSixEquivSixthRootsSubgroup
@[simp] theorem card_sixthRootsSubgroup : Fintype.card sixthRootsSubgroup = 6 := by
  rw [← Fintype.card_fin 6]; exact (Fintype.card_congr finSixEquivSixthRootsSubgroup).symm

/-- The element $-1 \in \mathfrak{W}$. -/
noncomputable def sixthRootsSubgroupNegOne : sixthRootsSubgroup :=
  ⟨Units.mk0 (-1) (by norm_num), neg_one_mem_sixthRootsSet⟩
@[simp] theorem coe_sixthRootsSubgroupNegOne :
    ((sixthRootsSubgroupNegOne : ℂˣ) : ℂ) = -1 := (rfl)

/-- An element of $\mathfrak{W}$ is fixed by complex conjugation iff it is $1$ or $-1$. -/
theorem sixthRootsSubgroup_coe_eq_star_iff (u : sixthRootsSubgroup) :
    ((u : ℂˣ) : ℂ) = star ((u : ℂˣ) : ℂ) ↔ u = 1 ∨ u = sixthRootsSubgroupNegOne := by
  obtain ⟨i, rfl⟩ := finSixEquivSixthRootsSubgroup.surjective u
  have h1_eq : (1 : sixthRootsSubgroup) = finSixEquivSixthRootsSubgroup 0 :=
    Subtype.ext (Units.ext (by simp))
  have h3_eq : sixthRootsSubgroupNegOne = finSixEquivSixthRootsSubgroup 3 :=
    Subtype.ext (Units.ext (by simp [sixthRootsSubgroupNegOne]))
  rw [h1_eq, h3_eq, finSixEquivSixthRootsSubgroup.apply_eq_iff_eq,
    finSixEquivSixthRootsSubgroup.apply_eq_iff_eq]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i
  · simp
  · refine iff_of_false (fun h ↦ ?_) (by decide)
    have him := congrArg Complex.im h; simp at him; linarith
  · refine iff_of_false (fun h ↦ ?_) (by decide)
    have him := congrArg Complex.im h; simp [sixthRootOmega_sq] at him; linarith
  · simp
  · refine iff_of_false (fun h ↦ ?_) (by decide)
    have him := congrArg Complex.im h; simp [sixthRootOmega_pow_four] at him; linarith
  · refine iff_of_false (fun h ↦ ?_) (by decide)
    have him := congrArg Complex.im h; simp [sixthRootOmega_pow_five, star_sixthRootOmega] at him
    linarith

/-- There are $2$ real elements ($1$ and $-1$) in $\mathfrak{W}$. -/
theorem card_real_sixthRootsSubgroup :
    Fintype.card {u : sixthRootsSubgroup // ((u : ℂˣ) : ℂ) = star ((u : ℂˣ) : ℂ)} = 2 := by
  classical
  have h1 : (1 : sixthRootsSubgroup) ≠ sixthRootsSubgroupNegOne := fun h ↦ by
    have := congrArg (fun x : sixthRootsSubgroup ↦ ((x : ℂˣ) : ℂ)) h
    norm_num at this
  rw [Fintype.card_subtype]
  have hfin : (Finset.univ.filter fun u : sixthRootsSubgroup ↦
      ((u : ℂˣ) : ℂ) = star ((u : ℂˣ) : ℂ)) = {1, sixthRootsSubgroupNegOne} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact sixthRootsSubgroup_coe_eq_star_iff u
  rw [hfin, Finset.card_pair h1]

/-- There are $4$ non-real elements ($\omega, \omega^2, \omega^4, \omega^5$) in $\mathfrak{W}$. -/
theorem card_nonreal_sixthRootsSubgroup :
    Fintype.card {u : sixthRootsSubgroup // ((u : ℂˣ) : ℂ) ≠ star ((u : ℂˣ) : ℂ)} = 4 := by
  classical
  have hsum := Fintype.card_subtype_compl (fun u : sixthRootsSubgroup ↦
    ((u : ℂˣ) : ℂ) = star ((u : ℂˣ) : ℂ))
  rw [card_real_sixthRootsSubgroup, card_sixthRootsSubgroup] at hsum
  omega

private theorem sector_to_int_basis (p q r : ℕ) :
    (p : ℂ) + (q : ℂ) * sixthRootOmega + (r : ℂ) * star sixthRootOmega =
      (((p : ℤ) + (r : ℤ) : ℤ) : ℂ) + (((q : ℤ) - (r : ℤ) : ℤ) : ℂ) * sixthRootOmega := by
  rw [(sub_eq_of_eq_add' sixthRootOmega_add_star.symm).symm]; push_cast; ring

/-- Digon-free Eisenstein sector uniqueness: $p + q\omega + r\overline{\omega}$ with
$p, q, r \in \mathbb{N}$ and $q = 0 \lor r = 0$ uniquely determines $(p, q, r)$. -/
theorem sixthRootOmega_sector_eq_iff {p₁ q₁ r₁ p₂ q₂ r₂ : ℕ}
    (h₁ : q₁ = 0 ∨ r₁ = 0) (h₂ : q₂ = 0 ∨ r₂ = 0) :
    (p₁ : ℂ) + (q₁ : ℂ) * sixthRootOmega + (r₁ : ℂ) * star sixthRootOmega =
        (p₂ : ℂ) + (q₂ : ℂ) * sixthRootOmega + (r₂ : ℂ) * star sixthRootOmega ↔
      p₁ = p₂ ∧ q₁ = q₂ ∧ r₁ = r₂ := by
  rw [sector_to_int_basis p₁ q₁ r₁, sector_to_int_basis p₂ q₂ r₂, int_add_mul_sixthRootOmega_eq_iff]
  omega
theorem sixthRootOmega_sector_eq_zero_iff {p q r : ℕ} (h : q = 0 ∨ r = 0) :
    (p : ℂ) + (q : ℂ) * sixthRootOmega + (r : ℂ) * star sixthRootOmega = 0 ↔
      p = 0 ∧ q = 0 ∧ r = 0 := by
  simpa using sixthRootOmega_sector_eq_iff h (Or.inl rfl) (p₂ := 0) (q₂ := 0) (r₂ := 0)

/-- Six-case admissibility and switching relation for rotating a digon-free Eisenstein combination
$p_1 + q_1\omega + r_1\overline{\omega}$ by $\omega^k$ ($k \in \mathrm{Fin}\ 6$). -/
def SixthRootSectorRel (k : Fin 6) (p₁ q₁ r₁ p₂ q₂ r₂ : ℕ) : Prop :=
  match k.1 with
  | 0 => p₁ = p₂ ∧ q₁ = q₂ ∧ r₁ = r₂
  | 1 => q₁ = 0 ∧ r₂ = 0 ∧ p₂ = r₁ ∧ q₂ = p₁
  | 2 => p₁ = 0 ∧ q₁ = 0 ∧ p₂ = 0 ∧ r₂ = 0 ∧ q₂ = r₁
  | 3 => p₁ = 0 ∧ q₁ = 0 ∧ r₁ = 0 ∧ p₂ = 0 ∧ q₂ = 0 ∧ r₂ = 0
  | 4 => p₁ = 0 ∧ r₁ = 0 ∧ p₂ = 0 ∧ q₂ = 0 ∧ r₂ = q₁
  | _ => r₁ = 0 ∧ q₂ = 0 ∧ p₂ = q₁ ∧ r₂ = p₁
theorem sixthRootSectorRel_def (k : Fin 6) (p₁ q₁ r₁ p₂ q₂ r₂ : ℕ) :
    SixthRootSectorRel k p₁ q₁ r₁ p₂ q₂ r₂ ↔
      match k.1 with
      | 0 => p₁ = p₂ ∧ q₁ = q₂ ∧ r₁ = r₂
      | 1 => q₁ = 0 ∧ r₂ = 0 ∧ p₂ = r₁ ∧ q₂ = p₁
      | 2 => p₁ = 0 ∧ q₁ = 0 ∧ p₂ = 0 ∧ r₂ = 0 ∧ q₂ = r₁
      | 3 => p₁ = 0 ∧ q₁ = 0 ∧ r₁ = 0 ∧ p₂ = 0 ∧ q₂ = 0 ∧ r₂ = 0
      | 4 => p₁ = 0 ∧ r₁ = 0 ∧ p₂ = 0 ∧ q₂ = 0 ∧ r₂ = q₁
      | _ => r₁ = 0 ∧ q₂ = 0 ∧ p₂ = q₁ ∧ r₂ = p₁ := Iff.rfl

/-- Digon-free Eisenstein rotation classification under multiplication by $\omega^k$. -/
theorem sixthRootOmega_pow_mul_sector_eq_iff (k : Fin 6) {p₁ q₁ r₁ p₂ q₂ r₂ : ℕ}
    (h₁ : q₁ = 0 ∨ r₁ = 0) (h₂ : q₂ = 0 ∨ r₂ = 0) :
    sixthRootOmega ^ (k : ℕ) *
        ((p₁ : ℂ) + (q₁ : ℂ) * sixthRootOmega + (r₁ : ℂ) * star sixthRootOmega) =
      (p₂ : ℂ) + (q₂ : ℂ) * sixthRootOmega + (r₂ : ℂ) * star sixthRootOmega ↔
        SixthRootSectorRel k p₁ q₁ r₁ p₂ q₂ r₂ := by
  have hsq := sixthRootOmega_sq
  rw [sector_to_int_basis p₁ q₁ r₁, sector_to_int_basis p₂ q₂ r₂]
  fin_cases k
  · simp only [pow_zero, one_mul, int_add_mul_sixthRootOmega_eq_iff, SixthRootSectorRel]; omega
  · rw [pow_one, show sixthRootOmega * _ = (((r₁ : ℤ) - q₁ : ℤ) : ℂ) +
        (((p₁ : ℤ) + q₁ : ℤ) : ℂ) * sixthRootOmega by push_cast; linear_combination (q₁ - r₁) * hsq]
    simp only [int_add_mul_sixthRootOmega_eq_iff, SixthRootSectorRel]; omega
  · rw [show sixthRootOmega ^ 2 * _ = ((-(p₁ : ℤ) - q₁ : ℤ) : ℂ) +
        (((p₁ : ℤ) + r₁ : ℤ) : ℂ) * sixthRootOmega by
        push_cast; linear_combination (p₁ + r₁ + (q₁ - r₁) * (sixthRootOmega + 1)) * hsq]
    simp only [int_add_mul_sixthRootOmega_eq_iff, SixthRootSectorRel]; omega
  · rw [sixthRootOmega_pow_three, show (-1 : ℂ) * _ = ((-(p₁ : ℤ) - r₁ : ℤ) : ℂ) +
        (((r₁ : ℤ) - q₁ : ℤ) : ℂ) * sixthRootOmega by push_cast; ring]
    simp only [int_add_mul_sixthRootOmega_eq_iff, SixthRootSectorRel]; omega
  · rw [sixthRootOmega_pow_four, show -sixthRootOmega * _ = (((q₁ : ℤ) - r₁ : ℤ) : ℂ) +
        ((-(p₁ : ℤ) - q₁ : ℤ) : ℂ) * sixthRootOmega by
        push_cast; linear_combination -(q₁ - r₁) * hsq]
    simp only [int_add_mul_sixthRootOmega_eq_iff, SixthRootSectorRel]; omega
  · rw [sixthRootOmega_pow_five, show star sixthRootOmega * _ = (((p₁ : ℤ) + q₁ : ℤ) : ℂ) +
        ((-(p₁ : ℤ) - r₁ : ℤ) : ℂ) * sixthRootOmega by
        rw [(sub_eq_of_eq_add' sixthRootOmega_add_star.symm).symm]
        push_cast; linear_combination -(q₁ - r₁) * hsq]
    simp only [int_add_mul_sixthRootOmega_eq_iff, SixthRootSectorRel]; omega

/-- Rotating a digon-free nonnegative Eisenstein combination into another digon-free combination
by any element of $\mathfrak{W}$ preserves the total count $p_1 + q_1 + r_1 = p_2 + q_2 + r_2$. -/
theorem add_eq_of_mem_sixthRootsSet_mul_sector_eq {u : ℂ} (hu : u ∈ sixthRootsSet)
    {p₁ q₁ r₁ p₂ q₂ r₂ : ℕ} (h₁ : q₁ = 0 ∨ r₁ = 0) (h₂ : q₂ = 0 ∨ r₂ = 0)
    (heq : u * ((p₁ : ℂ) + (q₁ : ℂ) * sixthRootOmega + (r₁ : ℂ) * star sixthRootOmega) =
      (p₂ : ℂ) + (q₂ : ℂ) * sixthRootOmega + (r₂ : ℂ) * star sixthRootOmega) :
    p₁ + q₁ + r₁ = p₂ + q₂ + r₂ := by
  rcases hu with ⟨k, rfl⟩
  have hrel := (sixthRootOmega_pow_mul_sector_eq_iff k h₁ h₂).mp heq
  fin_cases k <;> simp only [SixthRootSectorRel] at hrel <;> omega

private theorem alphabet_to_sector {w : ℂ}
    (hw : w ∈ ({1, sixthRootOmega, star sixthRootOmega} : Set ℂ)) :
    ∃ p q r : ℕ, (q = 0 ∨ r = 0) ∧
      w = (p : ℂ) + (q : ℂ) * sixthRootOmega + (r : ℂ) * star sixthRootOmega ∧
      ((w = 1 ∧ p = 1 ∧ q = 0 ∧ r = 0) ∨
       (w = sixthRootOmega ∧ p = 0 ∧ q = 1 ∧ r = 0) ∨
       (w = star sixthRootOmega ∧ p = 0 ∧ q = 0 ∧ r = 1)) := by
  rcases hw with rfl | rfl | rfl
  · exact ⟨1, 0, 0, Or.inl rfl, by simp, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨0, 1, 0, Or.inr rfl, by simp, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨0, 0, 1, Or.inl rfl, by simp, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- Single-edge specialization of the $\mathfrak{W}$-rotation law on
$\{1, \omega, \overline{\omega}\}$. -/
theorem sixthRootOmega_pow_mul_edgeWeight_alphabet_iff (k : Fin 6) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ ({1, sixthRootOmega, star sixthRootOmega} : Set ℂ))
    (hw₂ : w₂ ∈ ({1, sixthRootOmega, star sixthRootOmega} : Set ℂ)) :
    sixthRootOmega ^ (k : ℕ) * w₁ = w₂ ↔
      match k.1 with
      | 0 => w₁ = w₂
      | 1 => (w₁ = 1 ∧ w₂ = sixthRootOmega) ∨ (w₁ = star sixthRootOmega ∧ w₂ = 1)
      | 2 => w₁ = star sixthRootOmega ∧ w₂ = sixthRootOmega
      | 3 => False
      | 4 => w₁ = sixthRootOmega ∧ w₂ = star sixthRootOmega
      | _ => (w₁ = 1 ∧ w₂ = star sixthRootOmega) ∨ (w₁ = sixthRootOmega ∧ w₂ = 1) := by
  have h01 : (1 : ℂ) ≠ sixthRootOmega := fun h ↦ by
    simpa using (sixthRootOmega_sector_eq_iff (p₁ := 1) (q₁ := 0) (r₁ := 0)
      (p₂ := 0) (q₂ := 1) (r₂ := 0) (Or.inl rfl) (Or.inr rfl)).mp (by simpa using h)
  have h02 : (1 : ℂ) ≠ star sixthRootOmega := fun h ↦ by
    simpa using (sixthRootOmega_sector_eq_iff (p₁ := 1) (q₁ := 0) (r₁ := 0)
      (p₂ := 0) (q₂ := 0) (r₂ := 1) (Or.inl rfl) (Or.inl rfl)).mp (by simpa using h)
  have h12 : sixthRootOmega ≠ star sixthRootOmega := fun h ↦ by
    simpa using (sixthRootOmega_sector_eq_iff (p₁ := 0) (q₁ := 1) (r₁ := 0)
      (p₂ := 0) (q₂ := 0) (r₂ := 1) (Or.inr rfl) (Or.inl rfl)).mp (by simpa using h)
  obtain ⟨p₁, q₁, r₁, hq₁, he₁, hc₁⟩ := alphabet_to_sector hw₁
  obtain ⟨p₂, q₂, r₂, hq₂, he₂, hc₂⟩ := alphabet_to_sector hw₂
  conv_lhs => rw [he₁, he₂]
  rw [sixthRootOmega_pow_mul_sector_eq_iff k hq₁ hq₂]
  rcases hc₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hc₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    fin_cases k <;>
    simp only [SixthRootSectorRel, h01, h01.symm, h02, h02.symm, h12, h12.symm,
      and_self, and_true, true_and, and_false, or_true, or_false] <;>
    decide

end Papers.arxiv_2206_12777
