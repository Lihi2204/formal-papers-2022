module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_09939.SemigroupCharacters

/-!
# Ebanks' Classification of the Sine Addition Law on Semigroups (`arXiv:2210.09939v1`)

Algebraic classification and converse for complex-valued solutions `(h, g)` of the **sine addition
law**
$$h(xy) = h(x) g(y) + h(y) g(x) \qquad (x, y \in S)$$
on an arbitrary semigroup `S`, cited by Aserrar, Chahbi, and Elqorachi (*A variant of Wilson's
functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`, equation `\eqref{moneq}`, line 106; proof of Lemma
3.1(1) at line 162; proof of Theorem 3.3 at line 273) from Ebanks (2021, 2022), built over
`Papers.arxiv_2210_09939.SemigroupCharacters`.

## Main declarations

- `Papers.arxiv_2210_09939.IsSineAddition`, `Papers.arxiv_2210_09939.isSineAddition_def`,
  `Papers.arxiv_2210_09939.isSineAddition_iff`
- `Papers.arxiv_2210_09939.IsSineAddition.isAbelian`
- `Papers.arxiv_2210_09939.IsSineAddition.classification`
- `Papers.arxiv_2210_09939.isSineAddition_of_piecewise`

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, equation `\eqref{moneq}`,
  lines 105–109, and `\cite[Theorem 3.1]{EB2}` cited at lines 162 and 273).

## Formalization Notes

None for the sine addition law prerequisites in this module.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section SineAddition

open scoped Pointwise

/-- A pair of complex-valued functions `(h, g)` on a magma `S` satisfies the **sine addition law**
if `h (x * y) = h x * g y + h y * g x` for all `x, y : S`. -/
def IsSineAddition {S : Type*} [Mul S] (h g : S → ℂ) : Prop :=
  ∀ x y : S, h (x * y) = h x * g y + h y * g x

/-- Definitional equality for `Papers.arxiv_2210_09939.IsSineAddition`. -/
theorem isSineAddition_def {S : Type*} [Mul S] (h g : S → ℂ) :
    IsSineAddition h g = ∀ x y : S, h (x * y) = h x * g y + h y * g x :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsSineAddition`. -/
@[simp, grind =]
theorem isSineAddition_iff {S : Type*} [Mul S] (h g : S → ℂ) :
    IsSineAddition h g ↔ ∀ x y : S, h (x * y) = h x * g y + h y * g x :=
  Iff.rfl

private theorem isSineAddition_assoc_eq {S : Type*} [Semigroup S] {h g : S → ℂ}
    (hsine : IsSineAddition h g) (x y z : S) :
    h x * (g (y * z) - g y * g z) = h z * (g (x * y) - g x * g y) := by
  have hL : h ((x * y) * z) = (h x * g y + h y * g x) * g z + h z * g (x * y) := by
    rw [hsine (x * y) z, hsine x y]
  have hR : h (x * (y * z)) = h x * g (y * z) + (h y * g z + h z * g y) * g x := by
    rw [hsine x (y * z), hsine y z]
  rw [mul_assoc] at hL
  linear_combination -(hL.symm.trans hR)

/-- If `(h, g)` satisfies the sine addition law on a semigroup `S` and `h ≠ 0`, then both `h` and
`g` are abelian functions on `S`. -/
theorem IsSineAddition.isAbelian {S : Type*} [Semigroup S] {h g : S → ℂ}
    (hsine : IsSineAddition h g) (hh : h ≠ 0) : IsAbelian h ∧ IsAbelian g := by
  have hx₀ : ∃ x₀ : S, h x₀ ≠ 0 := by by_contra! hzero; exact hh (funext hzero)
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hcent_h : IsCentral h := fun x y ↦ by rw [hsine x y, hsine y x, add_comm]
  have hcent_g : IsCentral g := by
    intro x y
    by_cases hx : h x = 0
    · by_cases hy : h y = 0
      · have hxy := isSineAddition_assoc_eq hsine x y x₀
        have hyx := isSineAddition_assoc_eq hsine y x x₀
        simp only [hx, hy, zero_mul] at hxy hyx
        have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hxy.symm).resolve_left hx₀)
        have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hyx.symm).resolve_left hx₀)
        rw [h1, h2, mul_comm]
      · have hsub := mul_left_cancel₀ hy (isSineAddition_assoc_eq hsine y x y)
        linear_combination hsub
    · have hsub := mul_left_cancel₀ hx (isSineAddition_assoc_eq hsine x y x)
      linear_combination -hsub
  have hab_h : IsAbelian h := ⟨hcent_h, fun x y z ↦ by
    rw [mul_assoc, hsine x (y * z), hcent_g y z, hcent_h y z, ← hsine x (z * y), ← mul_assoc]⟩
  have hab_g : IsAbelian g := ⟨hcent_g, fun x y z ↦ by
    have hL := hsine x₀ (x * y * z)
    have hR := hsine x₀ (x * z * y)
    have hmid : h (x₀ * (x * y * z)) = h (x₀ * (x * z * y)) := by
      calc h (x₀ * (x * y * z)) = h ((x₀ * x) * (y * z)) := by simp only [mul_assoc]
        _ = h (x₀ * x) * g (y * z) + h (y * z) * g (x₀ * x) := hsine (x₀ * x) (y * z)
        _ = h (x₀ * x) * g (z * y) + h (z * y) * g (x₀ * x) := by rw [hcent_g y z, hcent_h y z]
        _ = h (x₀ * (x * z * y)) := by rw [← hsine (x₀ * x) (z * y)]; simp only [mul_assoc]
    have hdiff : h (x₀ * (x * y * z)) - h (x₀ * (x * z * y)) = 0 := sub_eq_zero.mpr hmid
    rw [hL, hR, hab_h.2 x y z] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hdiff : h x₀ * (g (x * y * z) - g (x * z * y)) = 0)).resolve_left hx₀)⟩
  exact ⟨hab_h, hab_g⟩

private theorem complex_exists_sq (z : ℂ) : ∃ α : ℂ, α ^ 2 = z := by
  let a : ℝ := √((‖z‖ + z.re) / 2)
  let sgn : ℝ := if 0 ≤ z.im then 1 else -1
  let b : ℝ := sgn * √((‖z‖ - z.re) / 2)
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [neg_le_abs z.re, abs_le.mp hre]
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [abs_le.mp hre]
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> ring
  have hsgn_abs : sgn * |z.im| = z.im := by
    dsimp [sgn]; split_ifs with him
    · rw [one_mul, abs_of_nonneg him]
    · rw [abs_of_neg (not_le.mp him)]; ring
  have hnormSq : ‖z‖ ^ 2 - z.re ^ 2 = z.im ^ 2 := by
    have hsq := Complex.norm_mul_self_eq_normSq z
    rw [Complex.normSq_apply] at hsq
    linarith [sq z.re, sq z.im, sq ‖z‖]
  refine ⟨⟨a, b⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]
    have ha2 : a * a = (‖z‖ + z.re) / 2 := Real.mul_self_sqrt h1
    have hb2 : b * b = (‖z‖ - z.re) / 2 := by
      have hr : √((‖z‖ - z.re) / 2) * √((‖z‖ - z.re) / 2) = (‖z‖ - z.re) / 2 :=
        Real.mul_self_sqrt h2
      calc b * b = sgn ^ 2 * (√((‖z‖ - z.re) / 2) * √((‖z‖ - z.re) / 2)) := by dsimp [b]; ring
        _ = (‖z‖ - z.re) / 2 := by rw [hsgn2, hr, one_mul]
    linarith
  · simp only [sq, Complex.mul_im]
    have hmul : √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = √((‖z‖ ^ 2 - z.re ^ 2) / 4) := by
      rw [← Real.sqrt_mul h1]; congr 1; ring
    have hsq : √(z.im ^ 2 / 4) = |z.im| / 2 := by
      rw [show z.im ^ 2 / 4 = (|z.im| / 2) ^ 2 by rw [← sq_abs z.im]; ring,
        Real.sqrt_sq (by positivity)]
    calc a * b + b * a = sgn * (2 * (√((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2))) := by
            dsimp [a, b]; ring
      _ = sgn * |z.im| := by rw [hmul, hnormSq, hsq]; ring_nf
      _ = z.im := hsgn_abs

private theorem isSineAddition_kappa_eq {S : Type*} [Semigroup S] {h g : S → ℂ}
    (hsine : IsSineAddition h g) (hcent_g : IsCentral g) {x₀ : S} (hx₀ : h x₀ ≠ 0) :
    ∃ κ : ℂ, ∀ x y : S, g (x * y) = g x * g y + κ * (h x * h y) := by
  let κ : ℂ := (g (x₀ * x₀) - g x₀ * g x₀) / (h x₀) ^ 2
  refine ⟨κ, fun x y ↦ ?_⟩
  have h1 : h x₀ * (g (x * y) - g x * g y) = h x * (g (y * x₀) - g y * g x₀) :=
    (isSineAddition_assoc_eq hsine x y x₀).symm
  have h2 : h x₀ * (g (x₀ * y) - g x₀ * g y) = h y * (g (x₀ * x₀) - g x₀ * g x₀) :=
    isSineAddition_assoc_eq hsine x₀ x₀ y
  have hcomm : g (y * x₀) - g y * g x₀ = g (x₀ * y) - g x₀ * g y := by
    rw [hcent_g y x₀, mul_comm (g y) (g x₀)]
  have hsq : (h x₀) ^ 2 * (g (x * y) - g x * g y) =
      (g (x₀ * x₀) - g x₀ * g x₀) * (h x * h y) := by
    calc (h x₀) ^ 2 * (g (x * y) - g x * g y)
        = h x₀ * (h x * (g (y * x₀) - g y * g x₀)) := by rw [sq, mul_assoc, h1]
      _ = h x * (h x₀ * (g (x₀ * y) - g x₀ * g y)) := by rw [hcomm]; ring
      _ = (g (x₀ * x₀) - g x₀ * g x₀) * (h x * h y) := by rw [h2]; ring
  have hx₀2 : (h x₀) ^ 2 ≠ 0 := pow_ne_zero 2 hx₀
  have hdiv : g (x * y) - g x * g y = κ * (h x * h y) := by
    calc g (x * y) - g x * g y
        = ((h x₀) ^ 2)⁻¹ * ((h x₀) ^ 2 * (g (x * y) - g x * g y)) := by field_simp [hx₀2]
      _ = ((h x₀) ^ 2)⁻¹ * ((g (x₀ * x₀) - g x₀ * g x₀) * (h x * h y)) := by rw [hsq]
      _ = κ * (h x * h y) := by dsimp [κ]; ring
  linear_combination hdiv

private theorem isSineAddition_zero_on_sdiff_primeLayer {S : Type*} [Semigroup S]
    {h χ : S → ℂ} (hsine : IsSineAddition h χ) (hχ : IsMultiplicative χ)
    {y : S} (hy : y ∈ zeroIdeal χ \ primeLayer χ) : h y = 0 := by
  have h_sq_zero : ∀ a ∈ zeroIdeal χ, ∀ b ∈ zeroIdeal χ, h (a * b) = 0 := by
    intro a ha b hb
    rw [mem_zeroIdeal_iff] at ha hb
    simp [hsine a b, ha, hb]
  rcases hy with ⟨hyI, hyP⟩
  by_cases hy2 : y ∈ zeroIdeal χ * zeroIdeal χ
  · obtain ⟨a, ha, b, hb, rfl⟩ := hy2
    exact h_sq_zero a ha b hb
  · have hnot : ∃ u v : S, u ∉ zeroIdeal χ ∧ v ∉ zeroIdeal χ ∧
        ¬ (u * y ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) ∧
          y * v ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) ∧
          u * y * v ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ)) := by
      by_contra hnone
      apply hyP
      refine ⟨⟨hyI, hy2⟩, fun u v hu hv ↦ ?_⟩
      by_contra hfail
      exact hnone ⟨u, v, hu, hv, hfail⟩
    obtain ⟨u, v, hu, hv, hfail⟩ := hnot
    have hu0 : χ u ≠ 0 := hu
    have hv0 : χ v ≠ 0 := hv
    have hy0 : χ y = 0 := hyI
    have huyI : u * y ∈ zeroIdeal χ := mul_mem_zeroIdeal_left hχ u hyI
    have hyvI : y * v ∈ zeroIdeal χ := mul_mem_zeroIdeal_right hχ v hyI
    have huyvI : u * y * v ∈ zeroIdeal χ := mul_mem_zeroIdeal_right hχ v huyI
    by_cases huy2 : u * y ∈ zeroIdeal χ * zeroIdeal χ
    · obtain ⟨a, ha, b, hb, hab⟩ := huy2
      dsimp only at hab
      have hh := h_sq_zero a ha b hb
      rw [hab, hsine u y, hy0] at hh
      exact (mul_eq_zero.mp (by linear_combination hh : χ u * h y = 0)).resolve_left hu0
    · by_cases hyv2 : y * v ∈ zeroIdeal χ * zeroIdeal χ
      · obtain ⟨a, ha, b, hb, hab⟩ := hyv2
        dsimp only at hab
        have hh := h_sq_zero a ha b hb
        rw [hab, hsine y v, hy0] at hh
        exact (mul_eq_zero.mp (by linear_combination hh : χ v * h y = 0)).resolve_left hv0
      · have huyv2 : u * y * v ∈ zeroIdeal χ * zeroIdeal χ := by
          by_contra hnot2
          exact hfail ⟨⟨huyI, huy2⟩, ⟨hyvI, hyv2⟩, ⟨huyvI, hnot2⟩⟩
        obtain ⟨a, ha, b, hb, hab⟩ := huyv2
        dsimp only at hab
        have hguy0 : χ (u * y) = 0 := huyI
        have hh := h_sq_zero a ha b hb
        rw [hab, hsine (u * y) v, hguy0, hsine u y, hy0] at hh
        exact (mul_eq_zero.mp
          (by linear_combination hh : (χ u * χ v) * h y = 0)).resolve_left (mul_ne_zero hu0 hv0)

/-- **Ebanks' classification of the sine addition law on a semigroup**: any pair `(h, g)` with
`h ≠ 0` and `g ≠ 0` satisfying `h (x * y) = h x * g y + h y * g x` on a semigroup `S` is either
built from two distinct multiplicative characters `χ₁ ≠ χ₂` via `h = c * (χ₁ - χ₂)` and
`g = (χ₁ + χ₂) / 2`, or else `g = χ` is multiplicative and `h` is given piecewise by
`χ * A` on `S \ zeroIdeal χ`, by a map `ρ` on `primeLayer χ` compatible with `χ`-scaling, and by
`0` elsewhere, with `h (x * y) = h (y * x) = 0` for `x ∉ zeroIdeal χ` and
`y ∈ zeroIdeal χ \ primeLayer χ`. -/
theorem IsSineAddition.classification {S : Type*} [Semigroup S] {h g : S → ℂ}
    (hsine : IsSineAddition h g) (hh : h ≠ 0) (hg : g ≠ 0) :
    (∃ (χ₁ χ₂ : S → ℂ) (c : ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧ χ₁ ≠ χ₂ ∧
      c ≠ 0 ∧ (∀ x, h x = c * (χ₁ x - χ₂ x)) ∧ (∀ x, g x = (χ₁ x + χ₂ x) / 2)) ∨
    (∃ (χ : S → ℂ) (hχ : IsMultiplicative χ) (A : nonZeroSubsemigroup χ hχ → ℂ)
      (ρ : primeLayer χ → ℂ),
      χ ≠ 0 ∧ g = χ ∧ IsMulAdditive A ∧
      (∀ x, h x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
        (fun hx ↦ χ x * A ⟨x, hx⟩)
        (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
          (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) ∧
      (∀ (p : primeLayer χ) (u v : nonZeroSubsemigroup χ hχ),
        ρ ⟨u.1 * p.1, mul_mem_primeLayer_left u.2 p.2⟩ = ρ p * χ u.1 ∧
        ρ ⟨p.1 * v.1, mul_mem_primeLayer_right p.2 v.2⟩ = ρ p * χ v.1 ∧
        ρ ⟨u.1 * p.1 * v.1, mul_mem_primeLayer_both u.2 p.2 v.2⟩ = ρ p * χ (u.1 * v.1)) ∧
      (∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ, h (x * y) = 0 ∧ h (y * x) = 0)) := by
  classical
  have ⟨_, hab_g⟩ := hsine.isAbelian hh
  have hx₀ : ∃ x₀ : S, h x₀ ≠ 0 := by by_contra! hzero; exact hh (funext hzero)
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨κ, hκ⟩ := isSineAddition_kappa_eq hsine hab_g.1 hx₀
  by_cases hκ0 : κ = 0
  · right
    have hχ : IsMultiplicative g := fun x y ↦ by simpa [hκ0] using hκ x y
    let A : nonZeroSubsemigroup g hχ → ℂ := fun u ↦ h u.1 / g u.1
    have hA : IsMulAdditive A := fun u v ↦ by
      have hu : g u.1 ≠ 0 := u.2
      have hv : g v.1 ≠ 0 := v.2
      change h (u.1 * v.1) / g (u.1 * v.1) = h u.1 / g u.1 + h v.1 / g v.1
      rw [hsine u.1 v.1, hχ u.1 v.1]
      field_simp [hu, hv]
    have h_diff_zero : ∀ y ∈ zeroIdeal g \ primeLayer g, h y = 0 :=
      fun _ hy ↦ isSineAddition_zero_on_sdiff_primeLayer hsine hχ hy
    let ρ : primeLayer g → ℂ := fun p ↦ h p.1
    refine ⟨g, hχ, A, ρ, hg, rfl, hA, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∉ zeroIdeal g
      · have hx0 : g x ≠ 0 := hx
        simp only [hx]; dsimp [A]; field_simp [hx0]
      · simp only [hx]
        by_cases hp : x ∈ primeLayer g
        · simp only [hp]; rfl
        · simp only [hp]; exact h_diff_zero x ⟨not_not.mp hx, hp⟩
    · intro p u v
      have hp0 : g p.1 = 0 := primeLayer_subset_zeroIdeal g p.2
      have hup0 : g (u.1 * p.1) = 0 := by rw [hχ u.1 p.1, hp0, mul_zero]
      refine ⟨by simp [ρ, hsine u.1 p.1, hp0], by simp [ρ, hsine p.1 v.1, hp0], ?_⟩
      simp only [ρ]
      rw [hsine (u.1 * p.1) v.1, hup0, hsine u.1 p.1, hp0, hχ u.1 v.1]
      ring
    · intro x _ y hy
      have hy0 : g y = 0 := hy.1
      have hhy : h y = 0 := h_diff_zero y hy
      exact ⟨by rw [hsine x y, hy0, hhy, mul_zero, zero_mul, add_zero],
        by rw [hsine y x, hy0, hhy, zero_mul, mul_zero, add_zero]⟩
  · left
    obtain ⟨α, hα⟩ := complex_exists_sq κ
    have hα0 : α ≠ 0 := fun h0 ↦ hκ0 (by rw [← hα, h0]; ring)
    let χ₁ : S → ℂ := fun x ↦ g x + α * h x
    let χ₂ : S → ℂ := fun x ↦ g x - α * h x
    have hχ₁ : IsMultiplicative χ₁ := fun x y ↦ by dsimp [χ₁]; rw [hsine x y, hκ x y, ← hα]; ring
    have hχ₂ : IsMultiplicative χ₂ := fun x y ↦ by dsimp [χ₂]; rw [hsine x y, hκ x y, ← hα]; ring
    have hne : χ₁ ≠ χ₂ := fun heq ↦ hh <| funext fun x ↦ by
      have hx := congrFun heq x
      dsimp [χ₁, χ₂] at hx
      have h2α : (2 * α) * h x = 0 := by linear_combination hx
      exact (mul_eq_zero.mp h2α).resolve_left (mul_ne_zero two_ne_zero hα0)
    refine ⟨χ₁, χ₂, (2 * α)⁻¹, hχ₁, hχ₂, hne, inv_ne_zero (mul_ne_zero two_ne_zero hα0), ?_, ?_⟩
    · intro x; dsimp [χ₁, χ₂]; field_simp [hα0]; ring
    · intro x; dsimp [χ₁, χ₂]; ring

/-- Converse to the second branch of Ebanks' classification: a piecewise function built from a
multiplicative map `χ`, an additive map `A` on `nonZeroSubsemigroup χ hχ`, and a `χ`-compatible
map `ρ` on `primeLayer χ` vanishing on products `(S \ zeroIdeal χ) * (zeroIdeal χ \ primeLayer χ)`
and `(zeroIdeal χ \ primeLayer χ) * (S \ zeroIdeal χ)` satisfies the sine addition law with `χ`. -/
theorem isSineAddition_of_piecewise {S : Type*} [Semigroup S]
    {χ : S → ℂ} (hχ : IsMultiplicative χ)
    (A : nonZeroSubsemigroup χ hχ → ℂ) (hA : IsMulAdditive A)
    (ρ : primeLayer χ → ℂ)
    (hρ : ∀ (p : primeLayer χ) (u v : nonZeroSubsemigroup χ hχ),
      ρ ⟨u.1 * p.1, mul_mem_primeLayer_left u.2 p.2⟩ = ρ p * χ u.1 ∧
      ρ ⟨p.1 * v.1, mul_mem_primeLayer_right p.2 v.2⟩ = ρ p * χ v.1)
    (hkill : ∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ,
      (∀ hxy : x * y ∈ primeLayer χ, ρ ⟨x * y, hxy⟩ = 0) ∧
      (∀ hyx : y * x ∈ primeLayer χ, ρ ⟨y * x, hyx⟩ = 0)) :
    IsSineAddition
      (fun x ↦ @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
        (fun hx ↦ χ x * A ⟨x, hx⟩)
        (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
          (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0)))
      χ := by
  classical
  intro x y; dsimp only
  by_cases hx : x ∉ zeroIdeal χ <;> by_cases hy : y ∉ zeroIdeal χ
  · have hxy : x * y ∉ zeroIdeal χ := (nonZeroSubsemigroup χ hχ).mul_mem hx hy
    split_ifs
    have hAxy := hA ⟨x, hx⟩ ⟨y, hy⟩
    change χ (x * y) * A (⟨x, hx⟩ * ⟨y, hy⟩) = χ x * A ⟨x, hx⟩ * χ y + χ y * A ⟨y, hy⟩ * χ x
    rw [hAxy, hχ x y]; ring
  · have hyI : y ∈ zeroIdeal χ := not_not.mp hy
    have hxyI : x * y ∈ zeroIdeal χ := mul_mem_zeroIdeal_left hχ x hyI
    have hxy : ¬ (x * y ∉ zeroIdeal χ) := not_not.mpr hxyI
    have hy0 : χ y = 0 := hyI
    by_cases hyp : y ∈ primeLayer χ
    · have hxyp : x * y ∈ primeLayer χ := mul_mem_primeLayer_left (hχ := hχ) hx hyp
      split_ifs
      simpa [hy0] using (hρ ⟨y, hyp⟩ ⟨x, hx⟩ ⟨x, hx⟩).1
    · split_ifs with hxyp
      · simp only [hy0, mul_zero, zero_mul, add_zero]
        exact (hkill x hx y ⟨hyI, hyp⟩).1 hxyp
      · simp [hy0]
  · have hxI : x ∈ zeroIdeal χ := not_not.mp hx
    have hxyI : x * y ∈ zeroIdeal χ := mul_mem_zeroIdeal_right hχ y hxI
    have hxy : ¬ (x * y ∉ zeroIdeal χ) := not_not.mpr hxyI
    have hx0 : χ x = 0 := hxI
    by_cases hxp : x ∈ primeLayer χ
    · have hxyp : x * y ∈ primeLayer χ := mul_mem_primeLayer_right (hχ := hχ) hxp hy
      split_ifs
      simpa [hx0] using (hρ ⟨x, hxp⟩ ⟨y, hy⟩ ⟨y, hy⟩).2
    · split_ifs with hxyp
      · simp only [hx0, mul_zero, zero_mul, zero_add]
        exact (hkill y hy x ⟨hxI, hxp⟩).2 hxyp
      · simp [hx0]
  · have hxI : x ∈ zeroIdeal χ := not_not.mp hx
    have hyI : y ∈ zeroIdeal χ := not_not.mp hy
    have hx0 : χ x = 0 := hxI
    have hy0 : χ y = 0 := hyI
    have hxyI : x * y ∈ zeroIdeal χ := mul_mem_zeroIdeal_right hχ y hxI
    have hxy : ¬ (x * y ∉ zeroIdeal χ) := not_not.mpr hxyI
    have hxyp : x * y ∉ primeLayer χ :=
      fun hp ↦ not_mem_zeroIdeal_sq_of_mem_primeLayer hp (mul_mem_zeroIdeal_sq hxI hyI)
    split_ifs <;> simp [hx0, hy0]

end SineAddition

end Papers.arxiv_2210_09939
