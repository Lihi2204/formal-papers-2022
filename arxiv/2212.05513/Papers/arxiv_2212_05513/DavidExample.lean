module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Dávid Matolcsi, Máté
   Matolcsi, Gábor Somlai, "Tiling and weak tiling in $(\mathbb{Z}_p)^d$", arXiv:2212.05513,
   https://arxiv.org/abs/2212.05513. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05513.DimThreeDispersive

/-!
# Section 3 (Part 3a): Example `David`, Duality, and Complementary 4-Tuple

Formalization of the construction, Fourier transform formulas, dual triangle symmetry, and
repaired complementary 4-tuple theorem in Example `\ref{David}` (`main.tex`, lines 506–526) of
Kiss–Matolcsi–Matolcsi–Somlai, *Tiling and weak tiling in $(\mathbb{Z}_p)^d$*
(`arXiv:2212.05513`), built on `Papers.arxiv_2212_05513.DimThreeDispersive` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_05513.davidF0`, `Papers.arxiv_2212_05513.davidH0`,
  `Papers.arxiv_2212_05513.davidFHat0`, `Papers.arxiv_2212_05513.davidHHat0`,
  `Papers.arxiv_2212_05513.davidF`, `Papers.arxiv_2212_05513.davidH`,
  `Papers.arxiv_2212_05513.davidFHat`, `Papers.arxiv_2212_05513.davidHHat`: unnormalized and
  normalized functions of Example `David` attached to three planes $S_1, S_2, S_3$ in
  $(\mathbb{Z}/p\mathbb{Z})^3$.
* `Papers.arxiv_2212_05513.realDftRe_davidF0`,
  `Papers.arxiv_2212_05513.realDftRe_davidH0`,
  `Papers.arxiv_2212_05513.realDftRe_davidF`, `Papers.arxiv_2212_05513.realDftRe_davidH`:
  verified Fourier-transform formulas on non-concurrent planes ($S_1 \cap S_2 \cap S_3 = \{0\}$).
* `Papers.arxiv_2212_05513.davidFHat0_eq_dual_davidH0`,
  `Papers.arxiv_2212_05513.davidHHat0_eq_dual_davidF0`,
  `Papers.arxiv_2212_05513.david_dft_zero_eq`: dual triangle identities and origin values.
* `Papers.arxiv_2212_05513.isComplementaryQuadruple_david`: complementary 4-tuple property for
  non-concurrent planes $S_1, S_2, S_3$ for all primes $p$.

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

* Lines 506–521: `Papers.arxiv_2212_05513.davidF0`,
  `Papers.arxiv_2212_05513.davidH0`, `Papers.arxiv_2212_05513.davidFHat0`,
  `Papers.arxiv_2212_05513.davidHHat0`, `Papers.arxiv_2212_05513.davidF`,
  `Papers.arxiv_2212_05513.davidH`, `Papers.arxiv_2212_05513.davidFHat`,
  `Papers.arxiv_2212_05513.davidHHat`, `Papers.arxiv_2212_05513.realDftRe_davidF0`,
  `Papers.arxiv_2212_05513.realDftRe_davidH0`, `Papers.arxiv_2212_05513.realDftRe_davidF`,
  `Papers.arxiv_2212_05513.realDftRe_davidH`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_david`.
* Line 530 (mass formulas): `Papers.arxiv_2212_05513.david_dft_zero_eq`.

## Formalization Notes

* **Lines 506–521 (, missing non-concurrency hypothesis)**: Assuming only that
  $S_1, S_2, S_3$ are distinct 2-dimensional planes allows concurrent planes sharing a common
  line $L_0 = S_1 \cap S_2 \cap S_3$, on which $h < 0$ fails `IsComplementaryQuadruple` (disproved
  in `Papers.arxiv_2212_05513.DavidCounterexamples`). Adding $S_1 \sqcap S_2 \sqcap S_3 = \bot$
  repairs `Papers.arxiv_2212_05513.isComplementaryQuadruple_david` for all primes $p$.
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Definitions of Example `David` Functions -/

section DavidDefinitions

/-- Unnormalized primal function $f_0 = 2 \cdot 1_G - 2(1_{S_1} + 1_{S_2} + 1_{S_3}) +
p(1_{L_1} + 1_{L_2} + 1_{L_3})$ of Example `David`, with $L_1 = S_2 \cap S_3$,
$L_2 = S_1 \cap S_3$, $L_3 = S_1 \cap S_2$. -/
noncomputable def davidF0 {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  (2 : ℝ) • (1 : (Fin 3 → ZMod p) → ℝ) -
    (2 : ℝ) • (Set.indicator (S₁ : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₂ : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₃ : Set (Fin 3 → ZMod p)) 1) +
    (p : ℝ) • (Set.indicator ((S₂ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
      Set.indicator ((S₁ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
      Set.indicator ((S₁ ⊓ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1)

theorem davidF0_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidF0 S₁ S₂ S₃ = (2 : ℝ) • (1 : (Fin 3 → ZMod p) → ℝ) -
      (2 : ℝ) • (Set.indicator (S₁ : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₂ : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₃ : Set (Fin 3 → ZMod p)) 1) +
      (p : ℝ) • (Set.indicator ((S₂ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
        Set.indicator ((S₁ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
        Set.indicator ((S₁ ⊓ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1) := by rfl

@[simp, grind =]
theorem davidF0_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (x : Fin 3 → ZMod p) :
    davidF0 S₁ S₂ S₃ x = 2 -
      2 * (Set.indicator (S₁ : Set (Fin 3 → ZMod p)) 1 x +
        Set.indicator (S₂ : Set (Fin 3 → ZMod p)) 1 x +
        Set.indicator (S₃ : Set (Fin 3 → ZMod p)) 1 x) +
      (p : ℝ) * (Set.indicator ((S₂ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x +
        Set.indicator ((S₁ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x +
        Set.indicator ((S₁ ⊓ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x) := by
  simp only [davidF0_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one]

/-- Unnormalized companion function $h_0 = (1_{S_1} + 1_{S_2} + 1_{S_3}) -
2(1_{L_1} + 1_{L_2} + 1_{L_3}) + 2p \delta_0$ of Example `David`. -/
noncomputable def davidH0 {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  (Set.indicator (S₁ : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₂ : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₃ : Set (Fin 3 → ZMod p)) 1) -
    (2 : ℝ) • (Set.indicator ((S₂ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
      Set.indicator ((S₁ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
      Set.indicator ((S₁ ⊓ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1) +
    (2 * (p : ℝ)) • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1

theorem davidH0_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidH0 S₁ S₂ S₃ = (Set.indicator (S₁ : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₂ : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₃ : Set (Fin 3 → ZMod p)) 1) -
      (2 : ℝ) • (Set.indicator ((S₂ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
        Set.indicator ((S₁ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 +
        Set.indicator ((S₁ ⊓ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1) +
      (2 * (p : ℝ)) • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by rfl

@[simp, grind =]
theorem davidH0_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (x : Fin 3 → ZMod p) :
    davidH0 S₁ S₂ S₃ x = (Set.indicator (S₁ : Set (Fin 3 → ZMod p)) 1 x +
        Set.indicator (S₂ : Set (Fin 3 → ZMod p)) 1 x +
        Set.indicator (S₃ : Set (Fin 3 → ZMod p)) 1 x) -
      2 * (Set.indicator ((S₂ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x +
        Set.indicator ((S₁ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x +
        Set.indicator ((S₁ ⊓ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x) +
      2 * (p : ℝ) * Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 x := by
  simp only [davidH0_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Unnormalized dual function $\widehat{f}_0 = p^2(1_{L_1^\perp} + 1_{L_2^\perp} +
1_{L_3^\perp}) - 2p^2(1_{S_1^\perp} + 1_{S_2^\perp} + 1_{S_3^\perp}) + 2p^3 \delta_0$. -/
noncomputable def davidFHat0 {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  ((p : ℝ) ^ 2) • (Set.indicator ((S₂ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator ((S₁ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator ((S₁ ⊓ S₂).dotOrthogonal : Set (Fin 3 → ZMod p)) 1) -
    (2 * (p : ℝ) ^ 2) • (Set.indicator (S₁.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₂.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₃.dotOrthogonal : Set (Fin 3 → ZMod p)) 1) +
    (2 * (p : ℝ) ^ 3) • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1

theorem davidFHat0_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidFHat0 S₁ S₂ S₃ =
      ((p : ℝ) ^ 2) • (Set.indicator ((S₂ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator ((S₁ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator ((S₁ ⊓ S₂).dotOrthogonal : Set (Fin 3 → ZMod p)) 1) -
      (2 * (p : ℝ) ^ 2) • (Set.indicator (S₁.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₂.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₃.dotOrthogonal : Set (Fin 3 → ZMod p)) 1) +
      (2 * (p : ℝ) ^ 3) • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by rfl

@[simp, grind =]
theorem davidFHat0_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (t : Fin 3 → ZMod p) :
    davidFHat0 S₁ S₂ S₃ t = (p : ℝ) ^ 2 *
        (Set.indicator ((S₂ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
          Set.indicator ((S₁ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
          Set.indicator ((S₁ ⊓ S₂).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t) -
      2 * (p : ℝ) ^ 2 * (Set.indicator (S₁.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
        Set.indicator (S₂.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
        Set.indicator (S₃.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t) +
      2 * (p : ℝ) ^ 3 * Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 t := by
  simp only [davidFHat0_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Unnormalized dual function $\widehat{h}_0 = 2p \cdot 1_{\widehat{G}} -
2p(1_{L_1^\perp} + 1_{L_2^\perp} + 1_{L_3^\perp}) +
p^2(1_{S_1^\perp} + 1_{S_2^\perp} + 1_{S_3^\perp})$. -/
noncomputable def davidHHat0 {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  (2 * (p : ℝ)) • (1 : (Fin 3 → ZMod p) → ℝ) -
    (2 * (p : ℝ)) • (Set.indicator ((S₂ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator ((S₁ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator ((S₁ ⊓ S₂).dotOrthogonal : Set (Fin 3 → ZMod p)) 1) +
    ((p : ℝ) ^ 2) • (Set.indicator (S₁.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₂.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
      Set.indicator (S₃.dotOrthogonal : Set (Fin 3 → ZMod p)) 1)

theorem davidHHat0_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidHHat0 S₁ S₂ S₃ = (2 * (p : ℝ)) • (1 : (Fin 3 → ZMod p) → ℝ) -
      (2 * (p : ℝ)) • (Set.indicator ((S₂ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator ((S₁ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator ((S₁ ⊓ S₂).dotOrthogonal : Set (Fin 3 → ZMod p)) 1) +
      ((p : ℝ) ^ 2) • (Set.indicator (S₁.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₂.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 +
        Set.indicator (S₃.dotOrthogonal : Set (Fin 3 → ZMod p)) 1) := by rfl

@[simp, grind =]
theorem davidHHat0_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (t : Fin 3 → ZMod p) :
    davidHHat0 S₁ S₂ S₃ t = 2 * (p : ℝ) -
      2 * (p : ℝ) * (Set.indicator ((S₂ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
        Set.indicator ((S₁ ⊓ S₃).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
        Set.indicator ((S₁ ⊓ S₂).dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t) +
      (p : ℝ) ^ 2 * (Set.indicator (S₁.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
        Set.indicator (S₂.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t +
        Set.indicator (S₃.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t) := by
  simp only [davidHHat0_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, mul_assoc]

/-- Normalized primal function $f = (3p - 4)^{-1} f_0$ of Example `David`. -/
noncomputable def davidF {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  (3 * (p : ℝ) - 4)⁻¹ • davidF0 S₁ S₂ S₃

theorem davidF_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidF S₁ S₂ S₃ = (3 * (p : ℝ) - 4)⁻¹ • davidF0 S₁ S₂ S₃ := by rfl

@[simp, grind =]
theorem davidF_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (x : Fin 3 → ZMod p) :
    davidF S₁ S₂ S₃ x = (3 * (p : ℝ) - 4)⁻¹ * davidF0 S₁ S₂ S₃ x := by rfl

/-- Normalized companion function $h = (2p - 3)^{-1} h_0$ of Example `David`. -/
noncomputable def davidH {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  (2 * (p : ℝ) - 3)⁻¹ • davidH0 S₁ S₂ S₃

theorem davidH_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidH S₁ S₂ S₃ = (2 * (p : ℝ) - 3)⁻¹ • davidH0 S₁ S₂ S₃ := by rfl

@[simp, grind =]
theorem davidH_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (x : Fin 3 → ZMod p) :
    davidH S₁ S₂ S₃ x = (2 * (p : ℝ) - 3)⁻¹ * davidH0 S₁ S₂ S₃ x := by rfl

/-- Normalized dual function $\widehat{f} = (3p - 4)^{-1} \widehat{f}_0$ of Example `David`. -/
noncomputable def davidFHat {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  (3 * (p : ℝ) - 4)⁻¹ • davidFHat0 S₁ S₂ S₃

theorem davidFHat_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidFHat S₁ S₂ S₃ = (3 * (p : ℝ) - 4)⁻¹ • davidFHat0 S₁ S₂ S₃ := by rfl

@[simp, grind =]
theorem davidFHat_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (t : Fin 3 → ZMod p) :
    davidFHat S₁ S₂ S₃ t = (3 * (p : ℝ) - 4)⁻¹ * davidFHat0 S₁ S₂ S₃ t := by rfl

/-- Normalized dual function $\widehat{h} = (2p - 3)^{-1} \widehat{h}_0$ of Example `David`. -/
noncomputable def davidHHat {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (Fin 3 → ZMod p) → ℝ :=
  (2 * (p : ℝ) - 3)⁻¹ • davidHHat0 S₁ S₂ S₃

theorem davidHHat_def {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidHHat S₁ S₂ S₃ = (2 * (p : ℝ) - 3)⁻¹ • davidHHat0 S₁ S₂ S₃ := by rfl

@[simp, grind =]
theorem davidHHat_apply {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p))
    (t : Fin 3 → ZMod p) :
    davidHHat S₁ S₂ S₃ t = (2 * (p : ℝ) - 3)⁻¹ * davidHHat0 S₁ S₂ S₃ t := by rfl

end DavidDefinitions

/-! ### Triangle Geometry of Non-Concurrent Planes -/

section TriangleGeometry

private lemma inf_mem_linesThree_pair {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) : S₂ ⊓ S₃ ∈ linesThree p := by
  rw [mem_linesThree_iff]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S₂ S₃
  rw [(mem_planesThree_iff S₂).mp hS₂, (mem_planesThree_iff S₃).mp hS₃] at hadd
  have hsup : Module.finrank (ZMod p) ↥(S₂ ⊔ S₃) ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (S₂ ⊔ S₃)
  have hle : Module.finrank (ZMod p) ↥(S₂ ⊓ S₃) ≤ 2 :=
    (Submodule.finrank_mono inf_le_left).trans ((mem_planesThree_iff S₂).mp hS₂).le
  have hne2 : Module.finrank (ZMod p) ↥(S₂ ⊓ S₃) ≠ 2 := fun h2 ↦ by
    have heq : S₂ ⊓ S₃ = S₂ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (h2.trans ((mem_planesThree_iff S₂).mp hS₂).symm)
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS₁ hS₂
    have hx3 : x ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨hx, (heq ▸ hx.2).2⟩
    rw [hinf, Submodule.mem_bot] at hx3
    exact hx0 hx3
  omega

/-- For non-concurrent planes $S_1, S_2, S_3$ ($S_1 \sqcap S_2 \sqcap S_3 = \bot$), the three
pairwise intersections are lines in `linesThree p` and the three planes are pairwise distinct. -/
theorem david_triangle_lines {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    (S₂ ⊓ S₃ ∈ linesThree p ∧ S₁ ⊓ S₃ ∈ linesThree p ∧ S₁ ⊓ S₂ ∈ linesThree p) ∧
      (S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃) := by
  have hinf2 : S₂ ⊓ S₁ ⊓ S₃ = ⊥ := by rwa [inf_comm S₂ S₁]
  have hinf3 : S₃ ⊓ S₁ ⊓ S₂ = ⊥ := by rw [inf_assoc, inf_comm S₃]; exact hinf
  have hL₁ := inf_mem_linesThree_pair hS₁ hS₂ hS₃ hinf
  have hL₂ := inf_mem_linesThree_pair hS₂ hS₁ hS₃ hinf2
  have hL₃ := inf_mem_linesThree_pair hS₃ hS₁ hS₂ hinf3
  have hne12 : S₁ ≠ S₂ := fun h ↦ by
    subst h
    have hfr := (mem_linesThree_iff (S₁ ⊓ S₁)).mp hL₃
    rw [inf_idem, (mem_planesThree_iff S₁).mp hS₁] at hfr; omega
  have hne13 : S₁ ≠ S₃ := fun h ↦ by
    subst h
    have hfr := (mem_linesThree_iff (S₁ ⊓ S₁)).mp hL₂
    rw [inf_idem, (mem_planesThree_iff S₁).mp hS₁] at hfr; omega
  have hne23 : S₂ ≠ S₃ := fun h ↦ by
    subst h
    have hfr := (mem_linesThree_iff (S₂ ⊓ S₂)).mp hL₁
    rw [inf_idem, (mem_planesThree_iff S₂).mp hS₂] at hfr; omega
  exact ⟨⟨hL₁, hL₂, hL₃⟩, hne12, hne13, hne23⟩

/-- Dual triangle geometry: the orthogonal annihilators of the intersection lines form three
non-concurrent planes whose pairwise intersections are $S_1^\perp, S_2^\perp, S_3^\perp$. -/
theorem david_triangle_dual_planes {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    (S₂ ⊓ S₃).dotOrthogonal ∈ planesThree p ∧
      (S₁ ⊓ S₃).dotOrthogonal ∈ planesThree p ∧
      (S₁ ⊓ S₂).dotOrthogonal ∈ planesThree p ∧
      (S₁ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₂).dotOrthogonal = S₁.dotOrthogonal ∧
      (S₂ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₂).dotOrthogonal = S₂.dotOrthogonal ∧
      (S₂ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₃).dotOrthogonal = S₃.dotOrthogonal ∧
      (S₂ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₂).dotOrthogonal = ⊥ := by
  obtain ⟨⟨hL₁, hL₂, hL₃⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
  have hsup1 : (S₁ ⊓ S₃) ⊔ (S₁ ⊓ S₂) = S₁ := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) ?_
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S₁ ⊓ S₃) (S₁ ⊓ S₂)
    have hbot : (S₁ ⊓ S₃) ⊓ (S₁ ⊓ S₂) = ⊥ := by
      ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨⟨hx1, hx3⟩, _, hx2⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨S₁.zero_mem, S₃.zero_mem⟩,
        ⟨S₁.zero_mem, S₂.zero_mem⟩⟩⟩
      have hx : x ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hx1, hx2⟩, hx3⟩
      rwa [hinf, Submodule.mem_bot] at hx
    rw [hbot, finrank_bot, add_zero, (mem_linesThree_iff _).mp hL₂,
      (mem_linesThree_iff _).mp hL₃] at hadd
    rw [hadd, (mem_planesThree_iff S₁).mp hS₁]
  have hsup2 : (S₂ ⊓ S₃) ⊔ (S₁ ⊓ S₂) = S₂ := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_right) ?_
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S₂ ⊓ S₃) (S₁ ⊓ S₂)
    have hbot : (S₂ ⊓ S₃) ⊓ (S₁ ⊓ S₂) = ⊥ := by
      ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨⟨hx2, hx3⟩, hx1, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨S₂.zero_mem, S₃.zero_mem⟩,
        ⟨S₁.zero_mem, S₂.zero_mem⟩⟩⟩
      have hx : x ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hx1, hx2⟩, hx3⟩
      rwa [hinf, Submodule.mem_bot] at hx
    rw [hbot, finrank_bot, add_zero, (mem_linesThree_iff _).mp hL₁,
      (mem_linesThree_iff _).mp hL₃] at hadd
    rw [hadd, (mem_planesThree_iff S₂).mp hS₂]
  have hsup3 : (S₂ ⊓ S₃) ⊔ (S₁ ⊓ S₃) = S₃ := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_right inf_le_right) ?_
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S₂ ⊓ S₃) (S₁ ⊓ S₃)
    have hbot : (S₂ ⊓ S₃) ⊓ (S₁ ⊓ S₃) = ⊥ := by
      ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨⟨hx2, hx3⟩, hx1, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨S₂.zero_mem, S₃.zero_mem⟩,
        ⟨S₁.zero_mem, S₃.zero_mem⟩⟩⟩
      have hx : x ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hx1, hx2⟩, hx3⟩
      rwa [hinf, Submodule.mem_bot] at hx
    rw [hbot, finrank_bot, add_zero, (mem_linesThree_iff _).mp hL₁,
      (mem_linesThree_iff _).mp hL₂] at hadd
    rw [hadd, (mem_planesThree_iff S₃).mp hS₃]
  have hp23 : (S₁ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₂).dotOrthogonal = S₁.dotOrthogonal := by
    rw [← Submodule.dotOrthogonal_sup, hsup1]
  have hp13 : (S₂ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₂).dotOrthogonal = S₂.dotOrthogonal := by
    rw [← Submodule.dotOrthogonal_sup, hsup2]
  have hp12 : (S₂ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₃).dotOrthogonal = S₃.dotOrthogonal := by
    rw [← Submodule.dotOrthogonal_sup, hsup3]
  have hp_bot : (S₂ ⊓ S₃).dotOrthogonal ⊓ (S₁ ⊓ S₃).dotOrthogonal ⊓
      (S₁ ⊓ S₂).dotOrthogonal = ⊥ := by
    rw [hp12, ← Submodule.dotOrthogonal_sup]
    have htop : S₃ ⊔ (S₁ ⊓ S₂) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq S₃ (S₁ ⊓ S₂)
      have hbot3 : S₃ ⊓ (S₁ ⊓ S₂) = ⊥ := by rw [inf_comm, hinf]
      rw [hbot3, finrank_bot, add_zero, (mem_planesThree_iff S₃).mp hS₃,
        (mem_linesThree_iff _).mp hL₃] at hadd
      rw [hadd, Module.finrank_fin_fun]
    rw [htop, Submodule.dotOrthogonal_top]
  exact ⟨(dotOrthogonal_mem_planesThree_iff _).mpr hL₁,
    (dotOrthogonal_mem_planesThree_iff _).mpr hL₂,
    (dotOrthogonal_mem_planesThree_iff _).mpr hL₃, hp23, hp13, hp12, hp_bot⟩

end TriangleGeometry

/-! ### Pointwise Branch Values, Fourier Formulas, and Complementary 4-Tuple -/

section DavidQuadruple

/-- Evaluation of `davidF0` at the origin: $f_0(0) = 3p - 4$. -/
theorem davidF0_apply_zero {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidF0 S₁ S₂ S₃ 0 = 3 * (p : ℝ) - 4 := by
  simp [S₁.zero_mem, S₂.zero_mem, S₃.zero_mem]; ring

/-- Evaluation of `davidH0` at the origin: $h_0(0) = 2p - 3$. -/
theorem davidH0_apply_zero {p : ℕ} (S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    davidH0 S₁ S₂ S₃ 0 = 2 * (p : ℝ) - 3 := by
  simp [S₁.zero_mem, S₂.zero_mem, S₃.zero_mem]; ring

/-- Case classification of `davidF0` and `davidH0` at nonzero points $x \ne 0$ for non-concurrent
planes $S_1, S_2, S_3$: either $x$ lies on an intersection line $L_i$, in a single plane $S_i$
only, or outside $S_1 \cup S_2 \cup S_3$. -/
theorem davidF0_mem_branch {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥)
    {x : Fin 3 → ZMod p} (hx0 : x ≠ 0) :
    ((x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) ∧
        davidF0 S₁ S₂ S₃ x = (p : ℝ) - 2 ∧ davidH0 S₁ S₂ S₃ x = 0) ∨
      (((x ∈ S₁ ∧ x ∉ S₂ ∧ x ∉ S₃) ∨ (x ∈ S₂ ∧ x ∉ S₁ ∧ x ∉ S₃) ∨
          (x ∈ S₃ ∧ x ∉ S₁ ∧ x ∉ S₂)) ∧
        davidF0 S₁ S₂ S₃ x = 0 ∧ davidH0 S₁ S₂ S₃ x = 1) ∨
      ((x ∉ S₁ ∧ x ∉ S₂ ∧ x ∉ S₃) ∧
        davidF0 S₁ S₂ S₃ x = 2 ∧ davidH0 S₁ S₂ S₃ x = 0) := by
  have hall_not : ¬ (x ∈ S₁ ∧ x ∈ S₂ ∧ x ∈ S₃) := fun ⟨h1, h2, h3⟩ ↦
    hx0 (by have hx : x ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨h1, h2⟩, h3⟩; rwa [hinf, Submodule.mem_bot] at hx)
  have hd0 : Set.indicator ({0} : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) x = 0 :=
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0) _
  have ind_mem {W : Submodule (ZMod p) (Fin 3 → ZMod p)} (hxW : x ∈ W) :
      Set.indicator (W : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) x = 1 :=
    Set.indicator_of_mem (show x ∈ (W : Set _) from hxW) _
  have ind_not {W : Submodule (ZMod p) (Fin 3 → ZMod p)} (hxW : x ∉ W) :
      Set.indicator (W : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) x = 0 :=
    Set.indicator_of_notMem (show x ∉ (W : Set _) from hxW) _
  have step {v₁ v₂ v₃ v₂₃ v₁₃ v₁₂ fval hval : ℝ}
      (e1 : Set.indicator (S₁ : Set (Fin 3 → ZMod p)) 1 x = v₁)
      (e2 : Set.indicator (S₂ : Set (Fin 3 → ZMod p)) 1 x = v₂)
      (e3 : Set.indicator (S₃ : Set (Fin 3 → ZMod p)) 1 x = v₃)
      (e23 : Set.indicator ((S₂ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x = v₂₃)
      (e13 : Set.indicator ((S₁ ⊓ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x = v₁₃)
      (e12 : Set.indicator ((S₁ ⊓ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) 1 x = v₁₂)
      (hfv : 2 - 2 * (v₁ + v₂ + v₃) + (p : ℝ) * (v₂₃ + v₁₃ + v₁₂) = fval)
      (hhv : (v₁ + v₂ + v₃) - 2 * (v₂₃ + v₁₃ + v₁₂) = hval) :
      davidF0 S₁ S₂ S₃ x = fval ∧ davidH0 S₁ S₂ S₃ x = hval := by
    rw [davidF0_apply, davidH0_apply, e1, e2, e3, e23, e13, e12, hd0, mul_zero, add_zero]
    exact ⟨hfv, hhv⟩
  by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> by_cases h3 : x ∈ S₃
  · exact absurd ⟨h1, h2, h3⟩ hall_not
  · exact Or.inl ⟨Or.inr (Or.inr ⟨h1, h2⟩),
      step (ind_mem h1) (ind_mem h2) (ind_not h3) (ind_not fun h ↦ h3 h.2)
        (ind_not fun h ↦ h3 h.2) (ind_mem ⟨h1, h2⟩) (by ring) (by ring)⟩
  · exact Or.inl ⟨Or.inr (Or.inl ⟨h1, h3⟩),
      step (ind_mem h1) (ind_not h2) (ind_mem h3) (ind_not fun h ↦ h2 h.1)
        (ind_mem ⟨h1, h3⟩) (ind_not fun h ↦ h2 h.2) (by ring) (by ring)⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨h1, h2, h3⟩,
      step (ind_mem h1) (ind_not h2) (ind_not h3) (ind_not fun h ↦ h2 h.1)
        (ind_not fun h ↦ h3 h.2) (ind_not fun h ↦ h2 h.2) (by ring) (by ring)⟩)
  · exact Or.inl ⟨Or.inl ⟨h2, h3⟩,
      step (ind_not h1) (ind_mem h2) (ind_mem h3) (ind_mem ⟨h2, h3⟩)
        (ind_not fun h ↦ h1 h.1) (ind_not fun h ↦ h1 h.1) (by ring) (by ring)⟩
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨h2, h1, h3⟩),
      step (ind_not h1) (ind_mem h2) (ind_not h3) (ind_not fun h ↦ h3 h.2)
        (ind_not fun h ↦ h1 h.1) (ind_not fun h ↦ h1 h.1) (by ring) (by ring)⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨h3, h1, h2⟩),
      step (ind_not h1) (ind_not h2) (ind_mem h3) (ind_not fun h ↦ h2 h.1)
        (ind_not fun h ↦ h1 h.1) (ind_not fun h ↦ h1 h.1) (by ring) (by ring)⟩)
  · exact Or.inr (Or.inr ⟨⟨h1, h2, h3⟩,
      step (ind_not h1) (ind_not h2) (ind_not h3) (ind_not fun h ↦ h2 h.1)
        (ind_not fun h ↦ h1 h.1) (ind_not fun h ↦ h1 h.1) (by ring) (by ring)⟩)

private lemma davidF0_nonneg {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥)
    (x : Fin 3 → ZMod p) : 0 ≤ davidF0 S₁ S₂ S₃ x := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_cases hx0 : x = 0
  · subst hx0; rw [davidF0_apply_zero]; linarith
  · rcases davidF0_mem_branch hinf hx0 with ⟨_, hF, _⟩ | ⟨_, hF, _⟩ | ⟨_, hF, _⟩ <;>
      rw [hF] <;> linarith

private lemma davidH0_nonneg {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥)
    (x : Fin 3 → ZMod p) : 0 ≤ davidH0 S₁ S₂ S₃ x := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_cases hx0 : x = 0
  · subst hx0; rw [davidH0_apply_zero]; linarith
  · rcases davidF0_mem_branch hinf hx0 with ⟨_, _, hH⟩ | ⟨_, _, hH⟩ | ⟨_, _, hH⟩ <;>
      linarith

private lemma davidF0_mul_davidH0_eq_zero {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥)
    {x : Fin 3 → ZMod p} (hx0 : x ≠ 0) :
    davidF0 S₁ S₂ S₃ x * davidH0 S₁ S₂ S₃ x = 0 := by
  rcases davidF0_mem_branch hinf hx0 with ⟨_, hF, hH⟩ | ⟨_, hF, hH⟩ | ⟨_, hF, hH⟩ <;>
    rw [hF, hH] <;> ring

private lemma realDftRe_ind_submod_mul {p : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p)) (t : Fin 3 → ZMod p) :
    AddChar.realDftRe (Set.indicator (W : Set (Fin 3 → ZMod p)) 1) (ZMod.stdAddCharVec t) =
      (Nat.card W : ℝ) * Set.indicator (W.dotOrthogonal : Set (Fin 3 → ZMod p)) 1 t := by
  rw [AddChar.realDftRe_apply, AddChar.realDft_indicator_submodule_stdAddCharVec]
  by_cases ht : t ∈ W.dotOrthogonal <;> simp [ht]

/-- Discrete Fourier transform of the unnormalized function `davidF0`:
$\widehat{f_0} = p^2(1_{L_1^\perp} + 1_{L_2^\perp} + 1_{L_3^\perp}) -
2p^2(1_{S_1^\perp} + 1_{S_2^\perp} + 1_{S_3^\perp}) + 2p^3\delta_0$. -/
theorem realDftRe_davidF0 {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) (t : Fin 3 → ZMod p) :
    AddChar.realDftRe (davidF0 S₁ S₂ S₃) (ZMod.stdAddCharVec t) = davidFHat0 S₁ S₂ S₃ t := by
  obtain ⟨⟨hL₁, hL₂, hL₃⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
  have h1 := realDftRe_ind_submod_mul S₁ t
  have h2 := realDftRe_ind_submod_mul S₂ t
  have h3 := realDftRe_ind_submod_mul S₃ t
  have hl1 := realDftRe_ind_submod_mul (S₂ ⊓ S₃) t
  have hl2 := realDftRe_ind_submod_mul (S₁ ⊓ S₃) t
  have hl3 := realDftRe_ind_submod_mul (S₁ ⊓ S₂) t
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S₁).mp hS₁] at h1
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S₂).mp hS₂] at h2
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S₃).mp hS₃] at h3
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff _).mp hL₁, pow_one] at hl1
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff _).mp hL₂, pow_one] at hl2
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff _).mp hL₃, pow_one] at hl3
  have hcone : AddChar.realDftRe (1 : (Fin 3 → ZMod p) → ℝ) (ZMod.stdAddCharVec t) =
      (p : ℝ) ^ 3 * Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 t := by
    rw [AddChar.realDftRe_apply, AddChar.realDft_const_one]
    by_cases ht : t = 0
    · subst ht; rw [ZMod.stdAddCharVec_zero]
      simp only [↓reduceIte, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
        Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one,
        ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    · have hχ : ZMod.stdAddCharVec t ≠ 0 := fun h0 ↦ ht (ZMod.stdAddCharVec_injective
        (h0.trans ZMod.stdAddCharVec_zero.symm))
      simp [ht, hχ]
  rw [davidF0_def]
  simp only [AddChar.realDftRe_add, AddChar.realDftRe_sub, AddChar.realDftRe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcone, h1, h2, h3, hl1, hl2, hl3,
    davidFHat0_apply, Nat.cast_pow]
  ring

/-- Discrete Fourier transform of the unnormalized function `davidH0`:
$\widehat{h_0} = 2p \cdot 1_{\widehat{G}} - 2p(1_{L_1^\perp} + 1_{L_2^\perp} + 1_{L_3^\perp}) +
p^2(1_{S_1^\perp} + 1_{S_2^\perp} + 1_{S_3^\perp})$. -/
theorem realDftRe_davidH0 {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) (t : Fin 3 → ZMod p) :
    AddChar.realDftRe (davidH0 S₁ S₂ S₃) (ZMod.stdAddCharVec t) = davidHHat0 S₁ S₂ S₃ t := by
  obtain ⟨⟨hL₁, hL₂, hL₃⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
  have h1 := realDftRe_ind_submod_mul S₁ t
  have h2 := realDftRe_ind_submod_mul S₂ t
  have h3 := realDftRe_ind_submod_mul S₃ t
  have hl1 := realDftRe_ind_submod_mul (S₂ ⊓ S₃) t
  have hl2 := realDftRe_ind_submod_mul (S₁ ⊓ S₃) t
  have hl3 := realDftRe_ind_submod_mul (S₁ ⊓ S₂) t
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S₁).mp hS₁] at h1
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S₂).mp hS₂] at h2
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S₃).mp hS₃] at h3
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff _).mp hL₁, pow_one] at hl1
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff _).mp hL₂, pow_one] at hl2
  rw [Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff _).mp hL₃, pow_one] at hl3
  have hdel : AddChar.realDftRe (Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1)
      (ZMod.stdAddCharVec t) = 1 := by
    rw [AddChar.realDftRe_apply, AddChar.realDft_delta_zero, Pi.one_apply, Complex.one_re]
  rw [davidH0_def]
  simp only [AddChar.realDftRe_add, AddChar.realDftRe_sub, AddChar.realDftRe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdel, h1, h2, h3, hl1, hl2, hl3,
    davidHHat0_apply, Nat.cast_pow]
  ring

/-- Discrete Fourier transform of `davidF`:
`fun t ↦ AddChar.realDftRe (davidF S₁ S₂ S₃) (ZMod.stdAddCharVec t) = davidFHat S₁ S₂ S₃`. -/
theorem realDftRe_davidF {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    (fun t ↦ AddChar.realDftRe (davidF S₁ S₂ S₃) (ZMod.stdAddCharVec t)) =
      davidFHat S₁ S₂ S₃ := by
  ext t
  rw [davidF_def, AddChar.realDftRe_smul, Pi.smul_apply, smul_eq_mul,
    realDftRe_davidF0 hS₁ hS₂ hS₃ hinf t, davidFHat_apply]

/-- Discrete Fourier transform of `davidH`:
`fun t ↦ AddChar.realDftRe (davidH S₁ S₂ S₃) (ZMod.stdAddCharVec t) = davidHHat S₁ S₂ S₃`. -/
theorem realDftRe_davidH {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    (fun t ↦ AddChar.realDftRe (davidH S₁ S₂ S₃) (ZMod.stdAddCharVec t)) =
      davidHHat S₁ S₂ S₃ := by
  ext t
  rw [davidH_def, AddChar.realDftRe_smul, Pi.smul_apply, smul_eq_mul,
    realDftRe_davidH0 hS₁ hS₂ hS₃ hinf t, davidHHat_apply]

/-- Duality identity: $\widehat{f}_0$ for $(S_1, S_2, S_3)$ equals $p^2 h_0$ for the dual
triangle $((S_2 \cap S_3)^\perp, (S_1 \cap S_3)^\perp, (S_1 \cap S_2)^\perp)$. -/
theorem davidFHat0_eq_dual_davidH0 {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    davidFHat0 S₁ S₂ S₃ =
      ((p : ℝ) ^ 2) • davidH0 (S₂ ⊓ S₃).dotOrthogonal (S₁ ⊓ S₃).dotOrthogonal
        (S₁ ⊓ S₂).dotOrthogonal := by
  obtain ⟨_, _, _, hp23, hp13, hp12, _⟩ := david_triangle_dual_planes hS₁ hS₂ hS₃ hinf
  ext t
  simp only [davidFHat0_apply, Pi.smul_apply, smul_eq_mul, davidH0_apply, hp23, hp13, hp12]
  ring

/-- Duality identity: $\widehat{h}_0$ for $(S_1, S_2, S_3)$ equals $p f_0$ for the dual
triangle $((S_2 \cap S_3)^\perp, (S_1 \cap S_3)^\perp, (S_1 \cap S_2)^\perp)$. -/
theorem davidHHat0_eq_dual_davidF0 {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    davidHHat0 S₁ S₂ S₃ =
      (p : ℝ) • davidF0 (S₂ ⊓ S₃).dotOrthogonal (S₁ ⊓ S₃).dotOrthogonal
        (S₁ ⊓ S₂).dotOrthogonal := by
  obtain ⟨_, _, _, hp23, hp13, hp12, _⟩ := david_triangle_dual_planes hS₁ hS₂ hS₃ hinf
  ext t
  simp only [davidHHat0_apply, Pi.smul_apply, smul_eq_mul, davidF0_apply, hp23, hp13, hp12]
  ring

/-- Origin values of the normalized Fourier transforms:
$\widehat{f}(0) = p^2(2p - 3)/(3p - 4)$ and $\widehat{h}(0) = p(3p - 4)/(2p - 3)$. -/
theorem david_dft_zero_eq {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    davidFHat S₁ S₂ S₃ 0 = (p : ℝ) ^ 2 * (2 * (p : ℝ) - 3) / (3 * (p : ℝ) - 4) ∧
      davidHHat S₁ S₂ S₃ 0 = (p : ℝ) * (3 * (p : ℝ) - 4) / (2 * (p : ℝ) - 3) := by
  rw [davidFHat_apply, davidFHat0_eq_dual_davidH0 hS₁ hS₂ hS₃ hinf,
    davidHHat_apply, davidHHat0_eq_dual_davidF0 hS₁ hS₂ hS₃ hinf]
  simp only [Pi.smul_apply, smul_eq_mul, davidH0_apply_zero, davidF0_apply_zero]
  constructor <;> ring

/-- Repaired complementary 4-tuple theorem for Example `David`: for every prime $p$ and any
three non-concurrent 2-dimensional planes $S_1, S_2, S_3$ ($S_1 \sqcap S_2 \sqcap S_3 = \bot$),
$(f, h, \widehat{f}, \widehat{h})$ is a complementary 4-tuple on $(\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem isComplementaryQuadruple_david {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    IsComplementaryQuadruple (davidF S₁ S₂ S₃) (davidH S₁ S₂ S₃)
      (davidFHat S₁ S₂ S₃) (davidHHat S₁ S₂ S₃) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hdenF_pos : 0 < 3 * (p : ℝ) - 4 := by linarith
  have hdenH_pos : 0 < 2 * (p : ℝ) - 3 := by linarith
  have hray_F0 : IsRayType (davidF0 S₁ S₂ S₃) :=
    ((isRayType_const 1).smul 2).sub
      (((isRayType_indicator_submodule S₁).add (isRayType_indicator_submodule S₂)).add
        (isRayType_indicator_submodule S₃) |>.smul 2) |>.add
      (((isRayType_indicator_submodule (S₂ ⊓ S₃)).add
        (isRayType_indicator_submodule (S₁ ⊓ S₃))).add
        (isRayType_indicator_submodule (S₁ ⊓ S₂)) |>.smul (p : ℝ))
  have hray_H0 : IsRayType (davidH0 S₁ S₂ S₃) :=
    ((isRayType_indicator_submodule S₁).add (isRayType_indicator_submodule S₂)).add
      (isRayType_indicator_submodule S₃) |>.sub
      (((isRayType_indicator_submodule (S₂ ⊓ S₃)).add
        (isRayType_indicator_submodule (S₁ ⊓ S₃))).add
        (isRayType_indicator_submodule (S₁ ⊓ S₂)) |>.smul 2) |>.add
      (isRayType_delta_zero.smul (2 * (p : ℝ)))
  have hray_F : IsRayType (davidF S₁ S₂ S₃) := hray_F0.smul _
  have hray_H : IsRayType (davidH S₁ S₂ S₃) := hray_H0.smul _
  obtain ⟨_, _, _, _, _, _, hp_bot⟩ := david_triangle_dual_planes hS₁ hS₂ hS₃ hinf
  have hf_nn : ∀ x, 0 ≤ davidF S₁ S₂ S₃ x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hdenF_pos.le) (davidF0_nonneg hinf x)
  have hh_nn : ∀ x, 0 ≤ davidH S₁ S₂ S₃ x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hdenH_pos.le) (davidH0_nonneg hinf x)
  have hf0 : davidF S₁ S₂ S₃ 0 = 1 := by
    rw [davidF_apply, davidF0_apply_zero, inv_mul_cancel₀ hdenF_pos.ne']
  have hh0 : davidH S₁ S₂ S₃ 0 = 1 := by
    rw [davidH_apply, davidH0_apply_zero, inv_mul_cancel₀ hdenH_pos.ne']
  have hdft_f_eq := realDftRe_davidF hS₁ hS₂ hS₃ hinf
  have hdft_h_eq := realDftRe_davidH hS₁ hS₂ hS₃ hinf
  have hfHat_nn : ∀ t, 0 ≤ davidFHat S₁ S₂ S₃ t := fun t ↦ by
    rw [davidFHat_apply, davidFHat0_eq_dual_davidH0 hS₁ hS₂ hS₃ hinf, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hdenF_pos.le)
      (mul_nonneg (sq_nonneg _) (davidH0_nonneg hp_bot t))
  have hhHat_nn : ∀ t, 0 ≤ davidHHat S₁ S₂ S₃ t := fun t ↦ by
    rw [davidHHat_apply, davidHHat0_eq_dual_davidF0 hS₁ hS₂ hS₃ hinf, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hdenH_pos.le)
      (mul_nonneg (Nat.cast_nonneg p) (davidF0_nonneg hp_bot t))
  have hdft_F : ∀ γ : AddChar (Fin 3 → ZMod p) ℂ,
      (AddChar.realDft (davidF S₁ S₂ S₃) γ).im = 0 ∧
        0 ≤ (AddChar.realDft (davidF S₁ S₂ S₃) γ).re := fun γ ↦ by
    obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p 3).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply]
    refine ⟨AddChar.im_realDft_eq_zero_of_even hray_F.even _, ?_⟩
    rw [← AddChar.realDftRe_apply, congrFun hdft_f_eq t]
    exact hfHat_nn t
  have hdft_H : ∀ γ : AddChar (Fin 3 → ZMod p) ℂ,
      (AddChar.realDft (davidH S₁ S₂ S₃) γ).im = 0 ∧
        0 ≤ (AddChar.realDft (davidH S₁ S₂ S₃) γ).re := fun γ ↦ by
    obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p 3).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply]
    refine ⟨AddChar.im_realDft_eq_zero_of_even hray_H.even _, ?_⟩
    rw [← AddChar.realDftRe_apply, congrFun hdft_h_eq t]
    exact hhHat_nn t
  have hconv : AddChar.realConv (davidF S₁ S₂ S₃) (davidH S₁ S₂ S₃) = 1 := by
    apply AddChar.realDft_injective; ext γ
    obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p 3).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply, AddChar.realDft_realConv_apply, AddChar.realDft_const_one,
      AddChar.realDft_eq_ofReal_realDftRe_of_even hray_F.even,
      AddChar.realDft_eq_ofReal_realDftRe_of_even hray_H.even,
      congrFun hdft_f_eq t, congrFun hdft_h_eq t, ← Complex.ofReal_mul]
    by_cases ht : t = 0
    · subst ht; rw [ZMod.stdAddCharVec_zero]
      simp only [↓reduceIte, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
      obtain ⟨hfz, hhz⟩ := david_dft_zero_eq hS₁ hS₂ hS₃ hinf
      have hreal : davidFHat S₁ S₂ S₃ 0 * davidHHat S₁ S₂ S₃ 0 = (p : ℝ) ^ 3 := by
        rw [hfz, hhz, div_mul_div_comm, div_eq_iff (mul_ne_zero hdenF_pos.ne' hdenH_pos.ne')]
        ring
      rw [hreal, Complex.ofReal_pow, Complex.ofReal_natCast]
    · have hχ : ZMod.stdAddCharVec t ≠ 0 := fun h0 ↦ ht (ZMod.stdAddCharVec_injective
        (h0.trans ZMod.stdAddCharVec_zero.symm))
      simp only [hχ, ↓reduceIte, Complex.ofReal_eq_zero]
      rw [davidFHat_apply, davidFHat0_eq_dual_davidH0 hS₁ hS₂ hS₃ hinf,
        davidHHat_apply, davidHHat0_eq_dual_davidF0 hS₁ hS₂ hS₃ hinf]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hmul := davidF0_mul_davidH0_eq_zero hp_bot ht
      linear_combination ((3 * (p : ℝ) - 4)⁻¹ * (2 * (p : ℝ) - 3)⁻¹ * (p : ℝ) ^ 3) * hmul
  have hfp : AddChar.IsFunctionalPdTiling (davidF S₁ S₂ S₃) (davidH S₁ S₂ S₃) :=
    (AddChar.isFunctionalPdTiling_iff _ _).mpr
      ⟨hf_nn, hh_nn, hf0, hh0, hconv, hdft_F, hdft_H⟩
  have hq := isComplementaryQuadruple_of_isFunctionalPdTiling hray_F hray_H hfp
  rwa [hdft_f_eq, hdft_h_eq] at hq

end DavidQuadruple

end Papers.arxiv_2212_05513
