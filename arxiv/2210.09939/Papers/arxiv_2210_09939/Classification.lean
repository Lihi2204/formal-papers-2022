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

public import Papers.arxiv_2210_09939.CaseAnalysis

/-!
# Full Classification of Solutions of a Variant of Wilson's Functional Equation on Semigroups

Complete algebraic and topological classification of the complex-valued solutions `(f, g)` (with
`g ≠ 0`) of the variant of Wilson's functional equation
$$f(xy) + \mu(y) f(\sigma(y) x) = 2 f(x) g(y) \qquad (x, y \in S)$$
on an arbitrary semigroup `S`, where `σ : S ≃* S` is an automorphism and `μ : S →ₙ* ℂ` satisfies
`μ (x * σ x) = 1` for all `x : S`, together with the homogeneous case `g = 0` when `S * S ≠ S`,
following Aserrar, Chahbi, and Elqorachi (`arXiv:2210.09939v1`,
`youssef2.tex`, lines 235–436).

## Main declarations

- **Full classification and abelianness**:
  `Papers.arxiv_2210_09939.isWilsonVariant_classification_iff`,
  `Papers.arxiv_2210_09939.isAbelian_of_isWilsonVariant`.
- **Topological regularity**:
  `Papers.arxiv_2210_09939.continuous_right_of_isWilsonVariant`,
  `Papers.arxiv_2210_09939.continuous_caseTwo_of_continuous`,
  `Papers.arxiv_2210_09939.continuous_caseThree_of_continuous`,
  `Papers.arxiv_2210_09939.continuous_classification_of_isWilsonVariant`.
- **Homogeneous case (`g = 0`) when `S² ≠ S`**:
  `Papers.arxiv_2210_09939.exists_ne_zero_homog_of_mul_ne_univ`,
  `Papers.arxiv_2210_09939.zeroMulTwo_homog_witness`.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, lines 235–436):
  - Section 3, Theorem 3.3:
    - Algebraic classification (`g ≠ 0`):
      `Papers.arxiv_2210_09939.isWilsonVariant_classification_iff`.
    - Abelianness off Case (1): `Papers.arxiv_2210_09939.isAbelian_of_isWilsonVariant`.
    - Topological regularity off Case (1):
      `Papers.arxiv_2210_09939.continuous_right_of_isWilsonVariant`,
      `Papers.arxiv_2210_09939.continuous_caseTwo_of_continuous`,
      `Papers.arxiv_2210_09939.continuous_caseThree_of_continuous`,
      `Papers.arxiv_2210_09939.continuous_classification_of_isWilsonVariant`.
  - Section 3, Remark 3.4 (`\label{W0}`, lines 423–435):
    - `Papers.arxiv_2210_09939.exists_ne_zero_homog_of_mul_ne_univ`,
      `Papers.arxiv_2210_09939.zeroMulTwo_homog_witness`.

## Formalization Notes

- **Theorem 3.3 (`\label{Th}`, line 252) and proof (lines 416–418)**: the topological statement in
  `arXiv:2210.09939v1` omits continuity assumptions on `σ` and `μ` (Section 2 defines a topological
  semigroup without requiring `σ` or `μ` to be continuous), and line 417 writes
  `g(x) = (f(x y₀) + μ(y₀) f(σ(y₀) x)) / (2 f(y₀))` instead of applying `\eqref{A2}` to `(y₀, x)`,
  which yields `g(x) = (f(y₀ x) + μ(x) f(σ(x) y₀)) / (2 f(y₀))`. Without `Continuous σ` and
  `Continuous μ`, `f ∈ C(S)` does not imply `g ∈ C(S)` or `χ^* ∈ C(S)` in Case (2) with `β = 0`
  (for example, on `ℚˣ ⊂ ℝ` with `σ = id` and `μ(q) = (-1) ^ v₂(q)`, taking `f(q) = q` gives a
  continuous `f` and discontinuous `g`).
  `Papers.arxiv_2210_09939.continuous_right_of_isWilsonVariant` and
  `Papers.arxiv_2210_09939.continuous_classification_of_isWilsonVariant` supply the explicit
  hypotheses `(hσ : Continuous σ)` and `(hμ_cont : Continuous μ)`, while
  `Papers.arxiv_2210_09939.continuous_caseTwo_of_continuous` and
  `Papers.arxiv_2210_09939.continuous_caseThree_of_continuous` hold directly from `Continuous g`
  and `Continuous χ` without extra hypotheses on `σ` or `μ`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section Classification

private theorem false_of_not_exists_const_mul {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1) {f g : S → ℂ}
    (hfg : IsWilsonVariant σ μ f g) (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hne : ¬ ∃ c : ℂ, ∀ y : S, wilsonEven σ μ f y = c * g y) :
    False := by
  have hg_ab : IsAbelian g := isAbelian_right_of_isWilsonVariant hfg hf_ne
  by_cases hshift : ∃ a : S, wilsonShift f g a ≠ 0
  · obtain ⟨a, ha⟩ := hshift
    obtain ⟨h₁, h₂, hg_mul⟩ := exists_mul_eq_add_of_not_exists_const_mul hμ hfg hne hg_ne
    rcases (isSineAddition_wilsonShift hfg a).classification ha hg_ne with
      ⟨χ₁, χ₂, _, hχ₁, hχ₂, hne_χ, _, _, hg_avg⟩ | ⟨χ, hχ_mul, _, _, _, rfl, _, _, _, _⟩
    · exact false_of_not_exists_const_mul_two_distinct hμ hfg hf_ne hg_ne hne hχ₁ hχ₂ hne_χ
        hg_avg hg_mul
    · obtain ⟨h, hh⟩ := exists_mul_eq_add_of_isMultiplicative hfg hχ_mul hg_ne
      by_cases hh0 : h = 0
      · apply ha
        ext y
        simp [wilsonShift_apply, hh a y, hh0]
      · have hga_ne : g a ≠ 0 := by
          intro hga
          apply ha
          ext y
          simp [wilsonShift_apply, hh a y, hga]
        have hh_eq (y : S) : h y = (g a)⁻¹ * wilsonShift f g a y := by
          have hxy := hh a y
          have hsh : wilsonShift f g a y = g a * h y := by
            simp only [wilsonShift_apply]
            linear_combination hxy
          rw [hsh]
          field_simp [hga_ne]
        have hh_cent : IsCentral h := by
          have hsh_cent := (isAbelian_wilsonShift hfg a).isCentral
          intro x y
          rw [hh_eq (x * y), hh_eq (y * x), hsh_cent x y]
        have hrel (x y : S) :
            f x * g y = g x * (h y + wilsonStar σ μ f y) + wilsonStar σ μ g y * h x := by
          have h1 := hh x y
          have h2 := hh (σ y) x
          have hmain := hfg x y
          simp only [wilsonStar_apply]
          linear_combination h1 + μ y * h2 - hmain
        obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hg_ne
        dsimp only [Pi.zero_apply] at hy₀
        have hf_eq (x : S) :
            f x = ((h y₀ + wilsonStar σ μ f y₀) / g y₀) * g x +
              (wilsonStar σ μ g y₀ / g y₀) * h x := by
          have h0 := hrel x y₀
          calc f x = (g y₀)⁻¹ * (f x * g y₀) := by field_simp [hy₀]
            _ = (g y₀)⁻¹ * (g x * (h y₀ + wilsonStar σ μ f y₀) +
                  wilsonStar σ μ g y₀ * h x) := by rw [h0]
            _ = ((h y₀ + wilsonStar σ μ f y₀) / g y₀) * g x +
                  (wilsonStar σ μ g y₀ / g y₀) * h x := by
                field_simp [hy₀]
        have hf_cent : IsCentral f := by
          intro x y
          rw [hf_eq (x * y), hf_eq (y * x), hg_ab.1 x y, hh_cent x y]
        exact hne (exists_eq_const_mul_of_isCentral hfg hf_cent hg_ne)
  · push Not at hshift
    have hmul (x y : S) : f (x * y) = f x * g y := by
      have hx := congrFun (hshift x) y
      simp only [wilsonShift_apply, Pi.zero_apply, sub_eq_zero] at hx
      exact hx
    have hrel (x y : S) : f x * g y = wilsonStar σ μ f y * g x := by
      have h := hfg x y
      rw [hmul x y, hmul (σ y) x] at h
      simp only [wilsonStar_apply]
      linear_combination -h
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hg_ne
    dsimp only [Pi.zero_apply] at hy₀
    have hf_eq (x : S) : f x = (wilsonStar σ μ f y₀ / g y₀) * g x := by
      have h := hrel x y₀
      calc f x = (g y₀)⁻¹ * (f x * g y₀) := by field_simp [hy₀]
        _ = (g y₀)⁻¹ * (wilsonStar σ μ f y₀ * g x) := by rw [h]
        _ = (wilsonStar σ μ f y₀ / g y₀) * g x := by field_simp [hy₀]
    have hf_cent : IsCentral f := by
      intro x y
      rw [hf_eq (x * y), hf_eq (y * x), hg_ab.1 x y]
    exact hne (exists_eq_const_mul_of_isCentral hfg hf_cent hg_ne)

private theorem isWilsonVariant_of_caseTwo {S : Type*} [Mul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) {f g : S → ℂ} (h2 : IsWilsonCaseTwo σ μ f g) :
    IsWilsonVariant σ μ f g := by
  rcases (isWilsonCaseTwo_iff σ μ f g).mp h2 with
    ⟨χ, α, β, hχ, _, _, _, hσ2, hf, hg⟩
  have hstar_mul : IsMultiplicative (wilsonStar σ μ χ) := isMultiplicative_wilsonStar σ μ hχ
  intro x y
  rw [hf (x * y), hf (σ y * x), hf x, hg y, hχ x y, hχ (σ y) x, hstar_mul x y, hstar_mul (σ y) x]
  have hstar_y : μ y * wilsonStar σ μ χ (σ y) = wilsonStar σ μ (wilsonStar σ μ χ) y := rfl
  have hβ_term : β * (μ y * wilsonStar σ μ χ (σ y)) = β * χ y := by
    by_cases hβ0 : β = 0
    · simp [hβ0]
    · rw [hstar_y, wilsonStar_wilsonStar hμ χ y, hσ2 hβ0 y]
  simp only [wilsonStar_apply] at hβ_term
  have hstar_x : wilsonStar σ μ χ x = μ x * χ (σ x) := wilsonStar_apply σ μ χ x
  rw [hstar_x]
  simp only [wilsonStar_apply]
  linear_combination (μ x * χ (σ x)) * hβ_term

private theorem isWilsonVariant_of_caseThree {S : Type*} [Semigroup S] {σ : S ≃* S}
    {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1) {f g : S → ℂ}
    (h3 : IsWilsonCaseThree σ μ f g) :
    IsWilsonVariant σ μ f g := by
  classical
  rcases (isWilsonCaseThree_iff σ μ f g).mp h3 with
    ⟨χ, hχ, c, A, ρ, _, hA, hχ_star, hA_σ, _, hρ_σ, hgχ, hf, hρ_mul, hkill⟩
  have hmem_I_iff : ∀ z : S, σ z ∈ zeroIdeal χ ↔ z ∈ zeroIdeal χ := fun z ↦ by
    have hz := congrFun hχ_star z
    simp only [wilsonStar_apply] at hz
    rw [mem_zeroIdeal_iff, mem_zeroIdeal_iff, ← hz, mul_eq_zero, or_iff_right (mu_ne_zero hμ z)]
  have hmem_P_iff : ∀ z : S, σ z ∈ primeLayer χ ↔ z ∈ primeLayer χ :=
    mem_primeLayer_iff_of_wilsonStar_eq hμ hχ_star
  have hmem_sdiff_iff :
      ∀ z : S, σ z ∈ zeroIdeal χ \ primeLayer χ ↔ z ∈ zeroIdeal χ \ primeLayer χ :=
    mem_zeroIdeal_sdiff_primeLayer_iff_of_wilsonStar_eq hμ hχ_star
  intro x y
  rw [hgχ]
  by_cases hxI : x ∈ zeroIdeal χ
  · by_cases hyI : y ∈ zeroIdeal χ
    · have hsyI : σ y ∈ zeroIdeal χ := (hmem_I_iff y).mpr hyI
      have hxyI : x * y ∈ zeroIdeal χ := mul_mem_zeroIdeal_right hχ y hxI
      have hsyxI : σ y * x ∈ zeroIdeal χ := mul_mem_zeroIdeal_right hχ x hsyI
      have hxyP : x * y ∉ primeLayer χ :=
        fun hp ↦ not_mem_zeroIdeal_sq_of_mem_primeLayer hp (mul_mem_zeroIdeal_sq hxI hyI)
      have hsyxP : σ y * x ∉ primeLayer χ :=
        fun hp ↦ not_mem_zeroIdeal_sq_of_mem_primeLayer hp (mul_mem_zeroIdeal_sq hsyI hxI)
      have hy0 : χ y = 0 := hyI
      rw [hf (x * y), hf (σ y * x)]
      simp only [dite_eq_right (not_not.mpr hxyI), dite_eq_right hxyP,
        dite_eq_right (not_not.mpr hsyxI), dite_eq_right hsyxP, hy0, mul_zero, add_zero]
    · have hsy_not : σ y ∉ zeroIdeal χ := mt (hmem_I_iff y).mp hyI
      by_cases hxP : x ∈ primeLayer χ
      · have hxyP : x * y ∈ primeLayer χ := mul_mem_primeLayer_right (hχ := hχ) hxP hyI
        have hsyxP : σ y * x ∈ primeLayer χ := mul_mem_primeLayer_left (hχ := hχ) hsy_not hxP
        have hxyI : x * y ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hxyP
        have hsyxI : σ y * x ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hsyxP
        rw [hf (x * y), hf (σ y * x), hf x]
        simp only [dite_eq_right (not_not.mpr hxyI), dite_eq_left hxyP,
          dite_eq_right (not_not.mpr hsyxI), dite_eq_left hsyxP,
          dite_eq_right (not_not.mpr hxI), dite_eq_left hxP]
        have h1 := (hρ_mul x hxP (σ y) y hsy_not hyI).2.1
        have h2 := (hρ_mul x hxP (σ y) y hsy_not hyI).1
        have hχsy : μ y * χ (σ y) = χ y := by
          simpa only [wilsonStar_apply] using congrFun hχ_star y
        rw [h1, h2]
        linear_combination ρ ⟨x, hxP⟩ * hχsy
      · have hx_sdiff : x ∈ zeroIdeal χ \ primeLayer χ := ⟨hxI, hxP⟩
        have hxy0 : f (x * y) = 0 := (hkill y hyI x hx_sdiff).2
        have hsyx0 : f (σ y * x) = 0 := (hkill (σ y) hsy_not x hx_sdiff).1
        rw [hxy0, hsyx0, hf x]
        simp only [dite_eq_right (not_not.mpr hxI), dite_eq_right hxP, mul_zero, zero_mul, add_zero]
  · by_cases hyI : y ∈ zeroIdeal χ
    · have hy0 : χ y = 0 := hyI
      by_cases hyP : y ∈ primeLayer χ
      · have hsyP : σ y ∈ primeLayer χ := (hmem_P_iff y).mpr hyP
        have hxyP : x * y ∈ primeLayer χ := mul_mem_primeLayer_left (hχ := hχ) hxI hyP
        have hsyxP : σ y * x ∈ primeLayer χ := mul_mem_primeLayer_right (hχ := hχ) hsyP hxI
        have hxyI : x * y ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hxyP
        have hsyxI : σ y * x ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hsyxP
        rw [hf (x * y), hf (σ y * x)]
        simp only [dite_eq_right (not_not.mpr hxyI), dite_eq_left hxyP,
          dite_eq_right (not_not.mpr hsyxI), dite_eq_left hsyxP, hy0, mul_zero]
        have h1 := (hρ_mul y hyP x x hxI hxI).1
        have h2 := (hρ_mul (σ y) hsyP x x hxI hxI).2.1
        have h3 := hρ_σ y hyP hsyP
        rw [h1, h2]
        linear_combination χ x * h3
      · have hy_sdiff : y ∈ zeroIdeal χ \ primeLayer χ := ⟨hyI, hyP⟩
        have hsy_sdiff : σ y ∈ zeroIdeal χ \ primeLayer χ := (hmem_sdiff_iff y).mpr hy_sdiff
        have hxy0 : f (x * y) = 0 := (hkill x hxI y hy_sdiff).1
        have hsyx0 : f (σ y * x) = 0 := (hkill x hxI (σ y) hsy_sdiff).2
        rw [hxy0, hsyx0, hy0]
        ring
    · have hsy_not : σ y ∉ zeroIdeal χ := mt (hmem_I_iff y).mp hyI
      have hxy_not : x * y ∉ zeroIdeal χ := (nonZeroSubsemigroup χ hχ).mul_mem hxI hyI
      have hsyx_not : σ y * x ∉ zeroIdeal χ := (nonZeroSubsemigroup χ hχ).mul_mem hsy_not hxI
      rw [hf (x * y), hf (σ y * x), hf x]
      simp only [dite_eq_left hxy_not, dite_eq_left hsyx_not, dite_eq_left hxI]
      have hAxy : A ⟨x * y, hxy_not⟩ = A ⟨x, hxI⟩ + A ⟨y, hyI⟩ := hA ⟨x, hxI⟩ ⟨y, hyI⟩
      have hAsyx : A ⟨σ y * x, hsyx_not⟩ = A ⟨σ y, hsy_not⟩ + A ⟨x, hxI⟩ :=
        hA ⟨σ y, hsy_not⟩ ⟨x, hxI⟩
      have hAsy : A ⟨σ y, hsy_not⟩ = -A ⟨y, hyI⟩ := hA_σ y hyI hsy_not
      have hχsy : μ y * χ (σ y) = χ y := by
        simpa only [wilsonStar_apply] using congrFun hχ_star y
      rw [hAxy, hAsyx, hAsy, hχ x y, hχ (σ y) x]
      linear_combination χ x * (c - A ⟨y, hyI⟩ + A ⟨x, hxI⟩) * hχsy

/-- **Full classification of solutions of the variant of Wilson's functional equation** on a
semigroup `S` with automorphism `σ : S ≃* S` and multiplicative weight `μ : S →ₙ* ℂ` satisfying
`μ (x * σ x) = 1`: when `g ≠ 0`, `(f, g)` satisfies `IsWilsonVariant σ μ f g` if and only if
either `f = 0`, `(f, g)` lies in `IsWilsonCaseTwo σ μ f g`, or `(f, g)` lies in
`IsWilsonCaseThree σ μ f g`. -/
theorem isWilsonVariant_classification_iff {S : Type*} [Semigroup S] {σ : S ≃* S}
    {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1) {f g : S → ℂ} (hg : g ≠ 0) :
    IsWilsonVariant σ μ f g ↔
      f = 0 ∨ IsWilsonCaseTwo σ μ f g ∨ IsWilsonCaseThree σ μ f g := by
  constructor
  · intro hfg
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      by_cases hdep : ∃ c : ℂ, ∀ y : S, wilsonEven σ μ f y = c * g y
      · obtain ⟨c, hc⟩ := hdep
        by_cases hodd0 : wilsonOdd σ μ f = 0
        · have hf_star : wilsonStar σ μ f = f := by
            ext x
            have h := congrFun hodd0 x
            simp only [wilsonOdd_apply, Pi.zero_apply] at h
            linear_combination -2 * h
          have hf_eq : ∀ y : S, f y = c * g y := fun y ↦ by
            have h := hc y
            have he := wilsonEven_add_wilsonOdd σ μ f y
            rw [hodd0, Pi.zero_apply, add_zero] at he
            rw [← he, h]
          have hc0 : c ≠ 0 := by
            intro hc0
            apply hf
            ext y
            simp [hf_eq y, hc0]
          have hgg : IsWilsonVariant σ μ g g := fun x y ↦ by
            have h := hfg x y
            rw [hf_eq (x * y), hf_eq (σ y * x), hf_eq x] at h
            have hmul : c * (g (x * y) + μ y * g (σ y * x)) = c * (2 * g x * g y) := by
              linear_combination h
            exact mul_left_cancel₀ hc0 hmul
          have hg_star : wilsonStar σ μ g = g := by
            ext y
            have hy := congrFun hf_star y
            simp only [wilsonStar_apply, hf_eq (σ y), hf_eq y] at hy
            have hmul : c * wilsonStar σ μ g y = c * g y := by
              rw [wilsonStar_apply]
              linear_combination hy
            exact mul_left_cancel₀ hc0 hmul
          by_cases hshift : ∃ a : S, wilsonShift g g a ≠ 0
          · obtain ⟨a, ha⟩ := hshift
            rcases (isSineAddition_wilsonShift hgg a).classification ha hg with
              ⟨χ₁, χ₂, _, hχ₁, hχ₂, hne_χ, _, _, hg_avg⟩ |
              ⟨χ, hχ, _, _, _, rfl, _, _, _, _⟩
            · left
              exact isWilsonCaseTwo_of_linear_comb hμ hfg hf hχ₁ hχ₂ hne_χ (c / 2) (c / 2)
                (fun x ↦ by rw [hf_eq x, hg_avg x]; ring) hg_avg
            · right
              exact isWilsonCaseThree_of_mul_const hχ hg hg_star hc0 hf_eq
          · push Not at hshift
            obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hg
            dsimp only [Pi.zero_apply] at ha₀
            have hg_mul : IsMultiplicative g := fun x y ↦ by
              have hxy := congrFun (hshift a₀) (x * y)
              have hx := congrFun (hshift a₀) x
              have haxy := congrFun (hshift (a₀ * x)) y
              simp only [wilsonShift_apply, Pi.zero_apply, sub_eq_zero] at hxy hx haxy
              rw [mul_assoc] at haxy
              have heq : g a₀ * g (x * y) = g a₀ * (g x * g y) := by
                rw [← hxy, haxy, hx, mul_assoc]
              exact mul_left_cancel₀ ha₀ heq
            right
            exact isWilsonCaseThree_of_mul_const hg_mul hg hg_star hc0 hf_eq
        · have hsine : IsSineAddition (wilsonOdd σ μ f) g := by
            intro x y
            have h := wilsonOdd_mul_eq hfg x y
            have he1 := wilsonEven_add_wilsonOdd σ μ f x
            have he2 := wilsonEven_sub_wilsonOdd σ μ f y
            have hcx := hc x
            have hcy := hc y
            linear_combination h - g y * he1 + g x * he2 + g y * hcx - g x * hcy
          rcases hsine.classification hodd0 hg with
            ⟨χ₁, χ₂, c₁, hχ₁, hχ₂, hne_χ, _, hodd_eq, hg_avg⟩ | hodd_piece
          · left
            refine isWilsonCaseTwo_of_linear_comb hμ hfg hf hχ₁ hχ₂ hne_χ
              (c / 2 + c₁) (c / 2 - c₁) ?_ hg_avg
            intro x
            rw [← wilsonEven_add_wilsonOdd σ μ f x, hc x, hodd_eq x, hg_avg x]
            ring
          · right
            exact isWilsonCaseThree_of_wilsonOdd_piecewise hμ hfg hf c hc hodd_piece
      · exact absurd (false_of_not_exists_const_mul hμ hfg hf hg hdep) False.elim
  · rintro (rfl | h2 | h3)
    · exact isWilsonVariant_zero_left σ μ g
    · exact isWilsonVariant_of_caseTwo hμ h2
    · exact isWilsonVariant_of_caseThree hμ h3

/-- Every nonzero solution `(f, g)` of `IsWilsonVariant σ μ f g` on a semigroup `S` with `g ≠ 0`
consists of abelian functions `f` and `g`. -/
theorem isAbelian_of_isWilsonVariant {S : Type*} [Semigroup S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) {f g : S → ℂ}
    (hfg : IsWilsonVariant σ μ f g) (hf : f ≠ 0) (hg : g ≠ 0) :
    IsAbelian f ∧ IsAbelian g := by
  classical
  refine ⟨?_, isAbelian_right_of_isWilsonVariant hfg hf⟩
  rcases (isWilsonVariant_classification_iff hμ hg).mp hfg with rfl | h2 | h3
  · exact absurd rfl hf
  · rcases (isWilsonCaseTwo_iff σ μ f g).mp h2 with ⟨χ, α, β, hχ, _, _, _, _, hf_eq, _⟩
    have hstar_mul : IsMultiplicative (wilsonStar σ μ χ) := isMultiplicative_wilsonStar σ μ hχ
    have hsum : IsAbelian (α • χ + β • wilsonStar σ μ χ) :=
      (hχ.isAbelian.smul α).add (hstar_mul.isAbelian.smul β)
    have hf_fun : f = α • χ + β • wilsonStar σ μ χ := by
      ext x
      exact hf_eq x
    rwa [hf_fun]
  · rcases (isWilsonCaseThree_iff σ μ f g).mp h3 with
      ⟨χ, hχ, c, A, ρ, _, hA, _, _, _, _, _, hf_eq, hρ_mul, hkill⟩
    let h : S → ℂ := fun x ↦ @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
      (fun hx ↦ χ x * A ⟨x, hx⟩)
      (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
        (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))
    have hsine : IsSineAddition h χ := by
      refine isSineAddition_of_piecewise hχ A hA ρ ?_ ?_
      · intro p u v
        have hp := hρ_mul p.1 p.2 u.1 v.1 u.2 v.2
        exact ⟨hp.1, hp.2.1⟩
      · intro x hx y hy
        have hk := hkill x hx y hy
        refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
        · have hxyI : x * y ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hxy
          have hfx := hf_eq (x * y)
          rw [hk.1] at hfx
          simp only [dite_eq_right (not_not.mpr hxyI), dite_eq_left hxy] at hfx
          exact hfx.symm
        · have hyxI : y * x ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hyx
          have hfx := hf_eq (y * x)
          rw [hk.2] at hfx
          simp only [dite_eq_right (not_not.mpr hyxI), dite_eq_left hyx] at hfx
          exact hfx.symm
    have hab_h : IsAbelian h := by
      by_cases hh0 : h = 0
      · rw [hh0]
        exact isAbelian_zero
      · exact (hsine.isAbelian hh0).1
    have hf_fun : f = c • χ + h := by
      ext x
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf_eq x]
      by_cases hx : x ∉ zeroIdeal χ
      · simp only [h, dite_eq_left hx]
        ring
      · have hx0 : χ x = 0 := not_not.mp hx
        simp only [h, dite_eq_right hx, hx0, mul_zero, zero_add]
    rw [hf_fun]
    exact (hχ.isAbelian.smul c).add hab_h

end Classification

section TopologicalProperties

/-- On a topological magma `S`, if `(f, g)` satisfies `IsWilsonVariant σ μ f g` with `f ≠ 0`,
`f` continuous, `σ` continuous, and `μ` continuous, then `g` is continuous. -/
theorem continuous_right_of_isWilsonVariant {S : Type*} [Mul S] [TopologicalSpace S]
    [ContinuousMul S] {σ : S → S} {μ f g : S → ℂ}
    (hfg : IsWilsonVariant σ μ f g) (hf : f ≠ 0)
    (hσ : Continuous σ) (hμ_cont : Continuous μ) (hf_cont : Continuous f) :
    Continuous g := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hf
  dsimp only [Pi.zero_apply] at hy₀
  have hden : (2 * f y₀) ≠ 0 := mul_ne_zero two_ne_zero hy₀
  have hg_eq : g = fun x ↦ (2 * f y₀)⁻¹ * (f (y₀ * x) + μ x * f (σ x * y₀)) := by
    ext x
    have h := hfg y₀ x
    calc g x = (2 * f y₀)⁻¹ * (2 * f y₀ * g x) := by field_simp [hden]
      _ = (2 * f y₀)⁻¹ * (f (y₀ * x) + μ x * f (σ x * y₀)) := by rw [← h]
  rw [hg_eq]
  have h1 : Continuous (fun x : S ↦ f (y₀ * x)) :=
    hf_cont.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun x : S ↦ f (σ x * y₀)) :=
    hf_cont.comp (hσ.mul continuous_const)
  exact continuous_const.mul (h1.add (hμ_cont.mul h2))

/-- In Case (2) on a topological semigroup `S`, continuity of `g = (χ + wilsonStar σ μ χ) / 2`
implies continuity of both `χ` and `wilsonStar σ μ χ`. -/
theorem continuous_caseTwo_of_continuous {S : Type*} [Semigroup S] [TopologicalSpace S]
    [ContinuousMul S] {σ : S ≃* S} {μ : S →ₙ* ℂ} {χ g : S → ℂ}
    (hg_cont : Continuous g) (hχ : IsMultiplicative χ)
    (hne : wilsonStar σ μ χ ≠ χ) (hg : ∀ x : S, g x = (χ x + wilsonStar σ μ χ x) / 2) :
    Continuous χ ∧ Continuous (wilsonStar σ μ χ) := by
  have hstar_mul : IsMultiplicative (wilsonStar σ μ χ) := isMultiplicative_wilsonStar σ μ hχ
  have hsum : Continuous (fun x ↦ (1 / 2 : ℂ) * χ x + (1 / 2 : ℂ) * wilsonStar σ μ χ x) := by
    refine hg_cont.congr fun x ↦ ?_
    rw [hg x]
    ring
  exact hχ.continuous_of_continuous_add hstar_mul hne.symm (by norm_num) (by norm_num) hsum

/-- In Case (3) on a semigroup `S` equipped with a topology, continuity of `f` and `χ` (with
`wilsonStar σ μ χ = χ`) implies continuity of `χ`, `wilsonStar σ μ χ`, `A`, and `ρ`. -/
theorem continuous_caseThree_of_continuous {S : Type*} [Semigroup S] [TopologicalSpace S]
    {σ : S → S} {μ f χ : S → ℂ} (hχ : IsMultiplicative χ)
    {c : ℂ} {A : nonZeroSubsemigroup χ hχ → ℂ} {ρ : primeLayer χ → ℂ}
    (hf_cont : Continuous f) (hχ_cont : Continuous χ) (hχ_star : wilsonStar σ μ χ = χ)
    (hf : ∀ x : S, f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
      (fun hx ↦ χ x * (c + A ⟨x, hx⟩))
      (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
        (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) :
    Continuous χ ∧ Continuous (wilsonStar σ μ χ) ∧ Continuous A ∧ Continuous ρ := by
  classical
  refine ⟨hχ_cont, ?_, ?_, ?_⟩
  · rwa [hχ_star]
  · have hA_eq : A = fun u : nonZeroSubsemigroup χ hχ ↦ f u.1 / χ u.1 - c := by
      ext u
      have hu : u.1 ∉ zeroIdeal χ := u.2
      have hfu := hf u.1
      simp only [dite_eq_left hu] at hfu
      have hχu : χ u.1 ≠ 0 := hu
      rw [hfu]
      field_simp [hχu]
      ring
    rw [hA_eq]
    have hf_sub : Continuous (fun u : nonZeroSubsemigroup χ hχ ↦ f u.1) :=
      hf_cont.comp continuous_subtype_val
    have hχ_sub : Continuous (fun u : nonZeroSubsemigroup χ hχ ↦ χ u.1) :=
      hχ_cont.comp continuous_subtype_val
    exact (hf_sub.div hχ_sub fun u ↦ u.2).sub continuous_const
  · have hρ_eq : ρ = fun p : primeLayer χ ↦ f p.1 := by
      ext p
      have hpI : p.1 ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ p.2
      have hfp := hf p.1
      simp only [dite_eq_right (not_not.mpr hpI), dite_eq_left p.2] at hfp
      exact hfp.symm
    rw [hρ_eq]
    exact hf_cont.comp continuous_subtype_val

/-- Combined topological classification of nonzero solutions `(f, g)` of `IsWilsonVariant σ μ f g`
on a topological semigroup `S` when `f`, `σ`, and `μ` are continuous: `g` is continuous and the
witness functions `(χ, wilsonStar σ μ χ)` in Case (2), or `(χ, wilsonStar σ μ χ, A, ρ)` in
Case (3), are all continuous. -/
theorem continuous_classification_of_isWilsonVariant {S : Type*} [Semigroup S]
    [TopologicalSpace S] [ContinuousMul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) (hσ : Continuous σ) (hμ_cont : Continuous μ)
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (hf : f ≠ 0) (hg : g ≠ 0)
    (hf_cont : Continuous f) :
    Continuous g ∧
      ((∃ (χ : S → ℂ) (α β : ℂ),
        IsMultiplicative χ ∧ χ ≠ 0 ∧ (α ≠ 0 ∨ β ≠ 0) ∧ wilsonStar σ μ χ ≠ χ ∧
        (β ≠ 0 → ∀ x : S, χ (σ (σ x)) = χ x) ∧
        (∀ x : S, f x = α * χ x + β * wilsonStar σ μ χ x) ∧
        (∀ x : S, g x = (χ x + wilsonStar σ μ χ x) / 2) ∧
        Continuous χ ∧ Continuous (wilsonStar σ μ χ)) ∨
      (∃ (χ : S → ℂ) (hχ : IsMultiplicative χ) (c : ℂ) (A : nonZeroSubsemigroup χ hχ → ℂ)
        (ρ : primeLayer χ → ℂ),
        χ ≠ 0 ∧ IsMulAdditive A ∧ wilsonStar σ μ χ = χ ∧
        (∀ (u : S) (hu : u ∉ zeroIdeal χ) (hsu : σ u ∉ zeroIdeal χ),
          A ⟨σ u, hsu⟩ = -A ⟨u, hu⟩) ∧
        (c ≠ 0 ∨ A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ (p : S) (hp : p ∈ primeLayer χ) (hsp : σ p ∈ primeLayer χ),
          μ p * ρ ⟨σ p, hsp⟩ = -ρ ⟨p, hp⟩) ∧
        g = χ ∧
        (∀ x : S, f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
          (fun hx ↦ χ x * (c + A ⟨x, hx⟩))
          (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
            (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) ∧
        (∀ (p : S) (hp : p ∈ primeLayer χ) (u v : S) (hu : u ∉ zeroIdeal χ)
          (hv : v ∉ zeroIdeal χ),
          ρ ⟨u * p, mul_mem_primeLayer_left (hχ := hχ) hu hp⟩ = ρ ⟨p, hp⟩ * χ u ∧
          ρ ⟨p * v, mul_mem_primeLayer_right (hχ := hχ) hp hv⟩ = ρ ⟨p, hp⟩ * χ v ∧
          ρ ⟨u * p * v, mul_mem_primeLayer_both (hχ := hχ) hu hp hv⟩ = ρ ⟨p, hp⟩ * χ (u * v)) ∧
        (∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ, f (x * y) = 0 ∧ f (y * x) = 0) ∧
        Continuous χ ∧ Continuous (wilsonStar σ μ χ) ∧ Continuous A ∧ Continuous ρ)) := by
  have hg_cont : Continuous g := continuous_right_of_isWilsonVariant hfg hf hσ hμ_cont hf_cont
  refine ⟨hg_cont, ?_⟩
  rcases (isWilsonVariant_classification_iff hμ hg).mp hfg with rfl | h2 | h3
  · exact absurd rfl hf
  · left
    rcases (isWilsonCaseTwo_iff σ μ f g).mp h2 with
      ⟨χ, α, β, hχ, hχ_ne, hαβ, hstar_ne, hσ2, hf_eq, hg_eq⟩
    obtain ⟨hχ_cont, hstar_cont⟩ :=
      continuous_caseTwo_of_continuous hg_cont hχ hstar_ne hg_eq
    exact ⟨χ, α, β, hχ, hχ_ne, hαβ, hstar_ne, hσ2, hf_eq, hg_eq, hχ_cont, hstar_cont⟩
  · right
    rcases (isWilsonCaseThree_iff σ μ f g).mp h3 with
      ⟨χ, hχ, c, A, ρ, hχ_ne, hA, hχ_star, hA_σ, hcAρ, hρ_σ, hg_eq, hf_eq, hρ_mul, hkill⟩
    have hχ_cont : Continuous χ := hg_eq ▸ hg_cont
    obtain ⟨_, hstar_cont, hA_cont, hρ_cont⟩ :=
      continuous_caseThree_of_continuous hχ hf_cont hχ_cont hχ_star hf_eq
    exact ⟨χ, hχ, c, A, ρ, hχ_ne, hA, hχ_star, hA_σ, hcAρ, hρ_σ, hg_eq, hf_eq, hρ_mul, hkill,
      hχ_cont, hstar_cont, hA_cont, hρ_cont⟩

end TopologicalProperties

section HomogeneousRemark

open scoped Pointwise

/-- Whenever a magma `S` satisfies `S * S ≠ S` (i.e., `(Set.univ * Set.univ : Set S) ≠ Set.univ`),
there exists a nonzero function `f : S → ℂ` solving the homogeneous equation
`f (x * y) + μ y * f (σ y * x) = 0` (`IsWilsonVariant σ μ f 0`). -/
theorem exists_ne_zero_homog_of_mul_ne_univ {S : Type*} [Mul S] (σ : S → S) (μ : S → ℂ)
    (hS : (Set.univ * Set.univ : Set S) ≠ Set.univ) :
    ∃ f : S → ℂ, f ≠ 0 ∧ IsWilsonVariant σ μ f 0 := by
  classical
  have hx₀ : ∃ x₀ : S, x₀ ∉ (Set.univ * Set.univ : Set S) := by
    by_contra! hsub
    apply hS
    exact Set.eq_univ_iff_forall.mpr hsub
  obtain ⟨x₀, hx₀⟩ := hx₀
  let f : S → ℂ := fun x ↦ if x ∈ (Set.univ * Set.univ : Set S) then 0 else 1
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have h := congrFun hf0 x₀
    simp only [f, ite_eq_right hx₀, Pi.zero_apply] at h
    exact one_ne_zero h
  · intro x y
    have hxy : x * y ∈ (Set.univ * Set.univ : Set S) :=
      Set.mul_mem_mul (Set.mem_univ x) (Set.mem_univ y)
    have hsyx : σ y * x ∈ (Set.univ * Set.univ : Set S) :=
      Set.mul_mem_mul (Set.mem_univ (σ y)) (Set.mem_univ x)
    simp only [f, ite_eq_left hxy, ite_eq_left hsyx, Pi.zero_apply, mul_zero, add_zero]

/-- Explicit nonzero witness on `Papers.arxiv_2210_09939.ZeroMulTwo` (with
`σ = MulEquiv.refl ZeroMulTwo`, `μ = 1`, `g = 0`, and `Set.univ * Set.univ ≠ Set.univ`) solving
the homogeneous equation `IsWilsonVariant (MulEquiv.refl ZeroMulTwo) 1 f 0`. -/
theorem zeroMulTwo_homog_witness :
    ∃ f : ZeroMulTwo → ℂ, f .zero = 0 ∧ f .one = 1 ∧
      (Set.univ * Set.univ : Set ZeroMulTwo) ≠ Set.univ ∧
      f ≠ 0 ∧ IsWilsonVariant (MulEquiv.refl ZeroMulTwo) 1 f 0 := by
  let f : ZeroMulTwo → ℂ := fun x ↦ match x with
    | .zero => 0
    | .one => 1
  refine ⟨f, rfl, rfl, ?_, ?_, ?_⟩
  · intro htop
    have hmem : ZeroMulTwo.one ∈ (Set.univ * Set.univ : Set ZeroMulTwo) := by
      rw [htop]
      exact Set.mem_univ _
    rcases hmem with ⟨a, _, b, _, hab⟩
    change a * b = ZeroMulTwo.one at hab
    rw [ZeroMulTwo.mul_eq] at hab
    cases hab
  · intro hf0
    have h1 := congrFun hf0 .one
    simp only [f, Pi.zero_apply] at h1
    exact one_ne_zero h1
  · intro x y
    simp only [MulEquiv.coe_refl, id_eq, Pi.one_apply, Pi.zero_apply, ZeroMulTwo.mul_eq,
      mul_zero, add_zero, f]

end HomogeneousRemark

end Papers.arxiv_2210_09939
