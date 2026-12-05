module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v2), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2205_03523.PDTI

/-!
# Perturbation Formulas for Parametrization Double Tensor Integrals

Formalizes the divided-difference and divided-sum operator perturbation formulas for the
parametrization double tensor integral $T_\psi$ (Section 4 of `arXiv:2205.03523v2`), together with
reusable general spectral-function perturbation identities and the anti-diagonal cancellation
counterexample for the divided-sum corollary.

## Main declarations

- `perturbation_of_scalar_identity`, `perturbation_add_of_scalar_identity`,
  `perturbation_sandwich_sub_of_eqOn_ne`, `perturbation_sandwich_add_of_eqOn_ne`: general spectral
  perturbation identities expressing differences and sums of two-sided spectral multiplications via
  `pdti`.
- `perturbationSymbolMinus`, `memPsi_perturbationSymbolMinus`, `thm2_perturbation_of_eqOn_ne`,
  `thm2_perturbation_norm_le_of_eqOn_ne`, `thm2_perturbation_norm_le_psiNorm_of_eqOn_ne`,
  `thm2_perturbation_eq`, `thm2_perturbation_norm_le`: divided-difference symbol, operator
  perturbation identity, and norm estimates of Theorem 2.
- `perturbationSymbolPlus`, `memPsi_perturbationSymbolPlus`, `cor3_perturbation_of_eqOn_ne`,
  `cor3_perturbation_of_eqOn`, `cor3_perturbation_eq`, `cor3_perturbation_norm_le`,
  `erratum_cor3_zero_sum_counterexample`: repaired divided-sum perturbation formulas and norm
  bounds of Corollary 3, paired with an explicit Hermitian counterexample refuting the unguarded
  claim when $\lambda_A^{k_A} + \lambda_B^{k_B} = 0$.

## Source correspondence

- `\label{thm:perturbation theory}` (Section 4, Theorem 2, lines 626–702):
  `perturbationSymbolMinus`, `memPsi_perturbationSymbolMinus`, `thm2_perturbation_of_eqOn_ne`,
  `thm2_perturbation_norm_le_of_eqOn_ne`, `thm2_perturbation_eq`, `thm2_perturbation_norm_le`.
- `\label{cor:perturbation theory}` (Section 4, Corollary 3, lines 706–740):
  `perturbationSymbolPlus`, `memPsi_perturbationSymbolPlus`, `cor3_perturbation_of_eqOn_ne`,
  `cor3_perturbation_of_eqOn`, `cor3_perturbation_eq`, `cor3_perturbation_norm_le`,
  `erratum_cor3_zero_sum_counterexample`.

## Formalization Notes

- In `\label{cor:perturbation theory}` (Section 4, lines 706–740 of `arXiv:2205.03523v2`), changing
  $-$ to $+$ in Theorem 2 on arbitrary Hermitian tensors $\mathcal{E}_{\mathcal{A}},
  \mathcal{E}_{\mathcal{B}}$ allows $\lambda_{\mathcal{A}}^{k_{\mathcal{A}}} +
  \lambda_{\mathcal{B}}^{k_{\mathcal{B}}} = 0$ without forcing $f(\lambda_{\mathcal{A}}
  ^{k_{\mathcal{A}}}) + f(\lambda_{\mathcal{B}}^{k_{\mathcal{B}}}) = 0$. Taking
  $\mathcal{E}_{\mathcal{A}} = I$, $\mathcal{E}_{\mathcal{B}} = -I$, $\mathcal{X} = I$,
  $f = g_{\mathcal{A}} = g_{\mathcal{B}} = h_{\mathcal{A}} = h_{\mathcal{B}} \equiv 1$, and all
  exponents equal to $1$ makes $\mathcal{E}_{\mathcal{A}} \star_N \mathcal{X} + \mathcal{X} \star_N
  \mathcal{E}_{\mathcal{B}} = 0$ so $T_\psi(\cdots) = 0$ for every $\psi$, whereas the left-hand
  side equals $2 I$ of norm $2$ (`erratum_cor3_zero_sum_counterexample`). Adding the anti-diagonal
  compatibility  condition $\lambda_{\mathcal{A}}^{k_{\mathcal{A}}} +
  \lambda_{\mathcal{B}}^{k_{\mathcal{B}}} = 0 \implies f(\lambda_{\mathcal{A}}^{k_{\mathcal{A}}}) +
  f(\lambda_{\mathcal{B}}^{k_{\mathcal{B}}}) = 0$ (in particular
  $\lambda_{\mathcal{A}}^{k_{\mathcal{A}}} + \lambda_{\mathcal{B}}^{k_{\mathcal{B}}} \neq 0$,
  as holds for positive-definite tensors in Section 6) restores both the operator identity and norm
  estimate.
-/

public section

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators NNReal

namespace Papers.arxiv_2205_03523

/-! ### General Spectral Perturbation Identities -/

section GeneralPerturbation

variable {N : ℕ} {I : Fin N → ℕ} {EA EB : SquareTensor N I}

/-- General two-term difference perturbation identity: if
`ψ(x, y) * (a₁(x) b₁(y) - a₂(x) b₂(y)) = u₁(x) v₁(y) - u₂(x) v₂(y)` holds for all
`(x, y) ∈ spectrum ℝ EA ×ˢ spectrum ℝ EB`, then `pdti hEA hEB ψ` maps the spectral commutator
difference `(a₁(EA) X b₁(EB) - a₂(EA) X b₂(EB))` to `(u₁(EA) X v₁(EB) - u₂(EA) X v₂(EB))`. -/
theorem perturbation_of_scalar_identity (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {a₁ b₁ a₂ b₂ u₁ v₁ u₂ v₂ : ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (hscalar : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB,
      ψ (x, y) * (a₁ x * b₁ y - a₂ x * b₂ y) = u₁ x * v₁ y - u₂ x * v₂ y)
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (spectralFunSum hEA u₁) X) (spectralFunSum hEB v₁) -
      einsteinProd (einsteinProd (spectralFunSum hEA u₂) X) (spectralFunSum hEB v₂) =
      pdti hEA hEB ψ
        (einsteinProd (einsteinProd (spectralFunSum hEA a₁) X) (spectralFunSum hEB b₁) -
          einsteinProd (einsteinProd (spectralFunSum hEA a₂) X) (spectralFunSum hEB b₂)) := by
  let ρ₁ : ℝ × ℝ → ℂ := fun p ↦ a₁ p.1 * b₁ p.2
  let ρ₂ : ℝ × ℝ → ℂ := fun p ↦ a₂ p.1 * b₂ p.2
  let ς₁ : ℝ × ℝ → ℂ := fun p ↦ u₁ p.1 * v₁ p.2
  let ς₂ : ℝ × ℝ → ℂ := fun p ↦ u₂ p.1 * v₂ p.2
  rw [← pdti_mul_sep hEA hEB u₁ v₁ X, ← pdti_mul_sep hEA hEB u₂ v₂ X,
    ← pdti_mul_sep hEA hEB a₁ b₁ X, ← pdti_mul_sep hEA hEB a₂ b₂ X]
  change pdti hEA hEB ς₁ X - pdti hEA hEB ς₂ X =
    pdti hEA hEB ψ (pdti hEA hEB ρ₁ X - pdti hEA hEB ρ₂ X)
  rw [← pdti_sub_left, ← pdti_sub_left, ← lemma4_pdti_mul]
  exact pdti_congr hEA hEB (fun x hx y hy ↦ (hscalar x hx y hy).symm) X

/-- General two-term sum perturbation identity: if
`ψ(x, y) * (a₁(x) b₁(y) + a₂(x) b₂(y)) = u₁(x) v₁(y) + u₂(x) v₂(y)` holds for all
`(x, y) ∈ spectrum ℝ EA ×ˢ spectrum ℝ EB`, then `pdti hEA hEB ψ` maps
`(a₁(EA) X b₁(EB) + a₂(EA) X b₂(EB))` to `(u₁(EA) X v₁(EB) + u₂(EA) X v₂(EB))`. -/
theorem perturbation_add_of_scalar_identity (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {a₁ b₁ a₂ b₂ u₁ v₁ u₂ v₂ : ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (hscalar : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB,
      ψ (x, y) * (a₁ x * b₁ y + a₂ x * b₂ y) = u₁ x * v₁ y + u₂ x * v₂ y)
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (spectralFunSum hEA u₁) X) (spectralFunSum hEB v₁) +
      einsteinProd (einsteinProd (spectralFunSum hEA u₂) X) (spectralFunSum hEB v₂) =
      pdti hEA hEB ψ
        (einsteinProd (einsteinProd (spectralFunSum hEA a₁) X) (spectralFunSum hEB b₁) +
          einsteinProd (einsteinProd (spectralFunSum hEA a₂) X) (spectralFunSum hEB b₂)) := by
  let ρ₁ : ℝ × ℝ → ℂ := fun p ↦ a₁ p.1 * b₁ p.2
  let ρ₂ : ℝ × ℝ → ℂ := fun p ↦ a₂ p.1 * b₂ p.2
  let ς₁ : ℝ × ℝ → ℂ := fun p ↦ u₁ p.1 * v₁ p.2
  let ς₂ : ℝ × ℝ → ℂ := fun p ↦ u₂ p.1 * v₂ p.2
  rw [← pdti_mul_sep hEA hEB u₁ v₁ X, ← pdti_mul_sep hEA hEB u₂ v₂ X,
    ← pdti_mul_sep hEA hEB a₁ b₁ X, ← pdti_mul_sep hEA hEB a₂ b₂ X]
  change pdti hEA hEB ς₁ X + pdti hEA hEB ς₂ X =
    pdti hEA hEB ψ (pdti hEA hEB ρ₁ X + pdti hEA hEB ρ₂ X)
  rw [← pdti_add_left, ← pdti_add_left, ← lemma4_pdti_mul]
  exact pdti_congr hEA hEB (fun x hx y hy ↦ (hscalar x hx y hy).symm) X

private lemma sandwich_sub_expand (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    (pA qA qB pB : ℝ → ℂ) (X : SquareTensor N I) :
    einsteinProd (einsteinProd (spectralFunSum hEA pA)
      (einsteinProd (spectralFunSum hEA qA) X - einsteinProd X (spectralFunSum hEB qB)))
      (spectralFunSum hEB pB) =
      einsteinProd (einsteinProd (spectralFunSum hEA fun x ↦ pA x * qA x) X)
        (spectralFunSum hEB pB) -
      einsteinProd (einsteinProd (spectralFunSum hEA pA) X)
        (spectralFunSum hEB fun y ↦ qB y * pB y) := by
  rw [einsteinProd_sub, sub_einsteinProd, ← einsteinProd_assoc, ← einsteinProd_spectralFunSum,
    einsteinProd_assoc (spectralFunSum hEA pA) (einsteinProd X (spectralFunSum hEB qB))
      (spectralFunSum hEB pB),
    einsteinProd_assoc X (spectralFunSum hEB qB) (spectralFunSum hEB pB),
    ← einsteinProd_assoc (spectralFunSum hEA pA) X _,
    ← einsteinProd_spectralFunSum]

private lemma sandwich_add_expand (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    (pA qA qB pB : ℝ → ℂ) (X : SquareTensor N I) :
    einsteinProd (einsteinProd (spectralFunSum hEA pA)
      (einsteinProd (spectralFunSum hEA qA) X + einsteinProd X (spectralFunSum hEB qB)))
      (spectralFunSum hEB pB) =
      einsteinProd (einsteinProd (spectralFunSum hEA fun x ↦ pA x * qA x) X)
        (spectralFunSum hEB pB) +
      einsteinProd (einsteinProd (spectralFunSum hEA pA) X)
        (spectralFunSum hEB fun y ↦ qB y * pB y) := by
  rw [einsteinProd_add, add_einsteinProd, ← einsteinProd_assoc, ← einsteinProd_spectralFunSum,
    einsteinProd_assoc (spectralFunSum hEA pA) (einsteinProd X (spectralFunSum hEB qB))
      (spectralFunSum hEB pB),
    einsteinProd_assoc X (spectralFunSum hEB qB) (spectralFunSum hEB pB),
    ← einsteinProd_assoc (spectralFunSum hEA pA) X _,
    ← einsteinProd_spectralFunSum]

/-- General sandwich divided-difference perturbation identity for arbitrary spectral functions
`eA, eB, fA, fB, gA, gB, hA, hB : ℝ → ℂ`. -/
theorem perturbation_sandwich_sub_of_eqOn_ne (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {eA eB fA fB gA gB hA hB : ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA x ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB y ≠ 0)
    (hdiag : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, eA x = eB y → fA x = fB y)
    (hψ : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, eA x ≠ eB y →
      ψ (x, y) = (hA x / gA x) * ((fA x - fB y) / (eA x - eB y)) * (hB y / gB y))
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (spectralFunSum hEA hA)
      (einsteinProd (spectralFunSum hEA fA) X - einsteinProd X (spectralFunSum hEB fB)))
      (spectralFunSum hEB hB) =
      pdti hEA hEB ψ (einsteinProd (einsteinProd (spectralFunSum hEA gA)
        (einsteinProd (spectralFunSum hEA eA) X - einsteinProd X (spectralFunSum hEB eB)))
        (spectralFunSum hEB gB)) := by
  rw [sandwich_sub_expand, sandwich_sub_expand]
  refine perturbation_of_scalar_identity hEA hEB (fun x hx y hy ↦ ?_) X
  by_cases hxy : eA x = eB y
  · rw [hxy, hdiag x hx y hy hxy]; ring
  · have hdiff : eA x - eB y ≠ 0 := sub_ne_zero.mpr hxy
    have hgx := hgA x hx; have hgy := hgB y hy
    rw [hψ x hx y hy hxy]
    field_simp [hgx, hgy, hdiff]

/-- General sandwich divided-sum perturbation identity for arbitrary spectral functions
`eA, eB, fA, fB, gA, gB, hA, hB : ℝ → ℂ`. -/
theorem perturbation_sandwich_add_of_eqOn_ne (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {eA eB fA fB gA gB hA hB : ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA x ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB y ≠ 0)
    (hanti : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, eA x + eB y = 0 → fA x + fB y = 0)
    (hψ : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, eA x + eB y ≠ 0 →
      ψ (x, y) = (hA x / gA x) * ((fA x + fB y) / (eA x + eB y)) * (hB y / gB y))
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (spectralFunSum hEA hA)
      (einsteinProd (spectralFunSum hEA fA) X + einsteinProd X (spectralFunSum hEB fB)))
      (spectralFunSum hEB hB) =
      pdti hEA hEB ψ (einsteinProd (einsteinProd (spectralFunSum hEA gA)
        (einsteinProd (spectralFunSum hEA eA) X + einsteinProd X (spectralFunSum hEB eB)))
        (spectralFunSum hEB gB)) := by
  rw [sandwich_add_expand, sandwich_add_expand]
  refine perturbation_add_of_scalar_identity hEA hEB (fun x hx y hy ↦ ?_) X
  by_cases hxy : eA x + eB y = 0
  · have hf0 := hanti x hx y hy hxy
    calc ψ (x, y) * (gA x * eA x * gB y + gA x * (eB y * gB y))
        = ψ (x, y) * (gA x * gB y * (eA x + eB y)) := by ring
      _ = 0 := by rw [hxy, mul_zero, mul_zero]
      _ = hA x * hB y * (fA x + fB y) := by rw [hf0, mul_zero]
      _ = hA x * fA x * hB y + hA x * (fB y * hB y) := by ring
  · have hgx := hgA x hx; have hgy := hgB y hy
    rw [hψ x hx y hy hxy]
    field_simp [hgx, hgy, hxy]

end GeneralPerturbation

/-! ### Theorem 2: Divided-Difference Perturbation Formula -/

section Theorem2

variable {N : ℕ} {I : Fin N → ℕ} {EA EB : SquareTensor N I}

/-- Piecewise divided-difference symbol of Theorem 2 supported on
`spectrum ℝ EA ×ˢ spectrum ℝ EB`. -/
noncomputable def perturbationSymbolMinus (EA EB : SquareTensor N I)
    (f gA gB hA hB : ℝ → ℝ) (mA nA kA mB nB kB : ℕ) (p : ℝ × ℝ) : ℂ :=
  (spectrum ℝ EA ×ˢ spectrum ℝ EB).indicator
    (fun q ↦ ((hA (q.1 ^ nA) / gA (q.1 ^ mA)) *
      ((f (q.1 ^ kA) - f (q.2 ^ kB)) / (q.1 ^ kA - q.2 ^ kB)) *
      (hB (q.2 ^ nB) / gB (q.2 ^ mB)) : ℂ)) p

/-- Explicit formula for `perturbationSymbolMinus`. -/
lemma perturbationSymbolMinus_def (EA EB : SquareTensor N I)
    (f gA gB hA hB : ℝ → ℝ) (mA nA kA mB nB kB : ℕ) (p : ℝ × ℝ) :
    perturbationSymbolMinus EA EB f gA gB hA hB mA nA kA mB nB kB p =
      (spectrum ℝ EA ×ˢ spectrum ℝ EB).indicator
        (fun q ↦ ((hA (q.1 ^ nA) / gA (q.1 ^ mA)) *
          ((f (q.1 ^ kA) - f (q.2 ^ kB)) / (q.1 ^ kA - q.2 ^ kB)) *
          (hB (q.2 ^ nB) / gB (q.2 ^ mB)) : ℂ)) p := by rfl

/-- The divided-difference symbol `perturbationSymbolMinus` belongs to $\Psi$ because it is
supported inside the finite spectral grid `(spectrum ℝ EA) ×ˢ (spectrum ℝ EB)`. -/
theorem memPsi_perturbationSymbolMinus (EA EB : SquareTensor N I)
    (f gA gB hA hB : ℝ → ℝ) (mA nA kA mB nB kB : ℕ) :
    MemPsi (perturbationSymbolMinus EA EB f gA gB hA hB mA nA kA mB nB kB) := by
  classical
  refine memPsi_of_support_subset_prod_finset
    EA.finite_real_spectrum.toFinset EB.finite_real_spectrum.toFinset fun x y hxy ↦ ?_
  rw [perturbationSymbolMinus_def] at hxy
  have hmem : (x, y) ∈ spectrum ℝ EA ×ˢ spectrum ℝ EB :=
    (Set.indicator_apply_ne_zero.mp hxy).1
  exact ⟨EA.finite_real_spectrum.mem_toFinset.mpr hmem.1,
    EB.finite_real_spectrum.mem_toFinset.mpr hmem.2⟩

/-- General divided-difference operator perturbation formula for any symbol $\psi$ agreeing with
the divided-difference quotient on off-diagonal spectral pairs. -/
theorem thm2_perturbation_of_eqOn_ne (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ} {ψ : ℝ × ℝ → ℂ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (hψ : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, x ^ kA ≠ y ^ kB →
      ψ (x, y) = ((hA (x ^ nA) / gA (x ^ mA)) *
        ((f (x ^ kA) - f (y ^ kB)) / (x ^ kA - y ^ kB)) *
        (hB (y ^ nB) / gB (y ^ mB)) : ℂ))
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X - einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB)) =
      pdti hEA hEB ψ (einsteinProd (einsteinProd (cfc gA (EA ^ mA))
        (einsteinProd (EA ^ kA) X - einsteinProd X (EB ^ kB)))
        (cfc gB (EB ^ mB))) := by
  rw [← spectralFunSum_comp_natPow_eq_cfc hEA hA nA,
    ← spectralFunSum_comp_natPow_eq_cfc hEA f kA,
    ← spectralFunSum_comp_natPow_eq_cfc hEB f kB,
    ← spectralFunSum_comp_natPow_eq_cfc hEB hB nB,
    ← spectralFunSum_comp_natPow_eq_cfc hEA gA mA,
    ← spectralFunSum_natPow hEA kA,
    ← spectralFunSum_natPow hEB kB,
    ← spectralFunSum_comp_natPow_eq_cfc hEB gB mB]
  refine perturbation_sandwich_sub_of_eqOn_ne hEA hEB
    (fun x hx ↦ Complex.ofReal_ne_zero.mpr (hgA x hx))
    (fun y hy ↦ Complex.ofReal_ne_zero.mpr (hgB y hy))
    (fun x _ y _ hxy ↦ congrArg (fun r : ℝ ↦ (f r : ℂ)) (by exact_mod_cast hxy))
    (fun x hx y hy hxy ↦ ?_) X
  have hxy' : x ^ kA ≠ y ^ kB := fun h ↦ hxy (by exact_mod_cast h)
  rw [hψ x hx y hy hxy']

/-- Spectral norm estimate corresponding to `thm2_perturbation_of_eqOn_ne` when $\psi \in \Psi$. -/
theorem thm2_perturbation_norm_le_of_eqOn_ne (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ} {ψ : ℝ × ℝ → ℂ}
    (hψ_mem : MemPsi ψ)
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (hψ : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, x ^ kA ≠ y ^ kB →
      ψ (x, y) = ((hA (x ^ nA) / gA (x ^ mA)) *
        ((f (x ^ kA) - f (y ^ kB)) / (x ^ kA - y ^ kB)) *
        (hB (y ^ nB) / gB (y ^ mB)) : ℂ))
    (X : SquareTensor N I) :
    ‖einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X - einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB))‖ ≤
      (dimProd N I : ℝ) ^ 2 * psiNorm ψ *
        ‖einsteinProd (einsteinProd (cfc gA (EA ^ mA))
          (einsteinProd (EA ^ kA) X - einsteinProd X (EB ^ kB)))
          (cfc gB (EB ^ mB))‖ := by
  rw [thm2_perturbation_of_eqOn_ne hEA hEB hgA hgB hψ X]
  exact lemma2_norm_pdti_le hEA hEB hψ_mem _

/-- Divided-difference operator perturbation identity of Theorem 2 using the canonical symbol
`perturbationSymbolMinus`. -/
theorem thm2_perturbation_eq (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X - einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB)) =
      pdti hEA hEB (perturbationSymbolMinus EA EB f gA gB hA hB mA nA kA mB nB kB)
        (einsteinProd (einsteinProd (cfc gA (EA ^ mA))
          (einsteinProd (EA ^ kA) X - einsteinProd X (EB ^ kB)))
          (cfc gB (EB ^ mB))) := by
  refine thm2_perturbation_of_eqOn_ne hEA hEB hgA hgB (fun x hx y hy _ ↦ ?_) X
  rw [perturbationSymbolMinus_def, Set.indicator_of_mem (Set.mk_mem_prod hx hy)]

/-- Spectral norm estimate of Theorem 2 using `perturbationSymbolMinus`. -/
theorem thm2_perturbation_norm_le (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (X : SquareTensor N I) :
    ‖einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X - einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB))‖ ≤
      (dimProd N I : ℝ) ^ 2 *
        psiNorm (perturbationSymbolMinus EA EB f gA gB hA hB mA nA kA mB nB kB) *
        ‖einsteinProd (einsteinProd (cfc gA (EA ^ mA))
          (einsteinProd (EA ^ kA) X - einsteinProd X (EB ^ kB)))
          (cfc gB (EB ^ mB))‖ := by
  rw [thm2_perturbation_eq hEA hEB hgA hgB X]
  exact lemma2_norm_pdti_le hEA hEB
    (memPsi_perturbationSymbolMinus EA EB f gA gB hA hB mA nA kA mB nB kB) _

end Theorem2

/-! ### Corollary 3: Divided-Sum Perturbation Formula and Zero-Sum Counterexample -/

section Corollary3

variable {N : ℕ} {I : Fin N → ℕ} {EA EB : SquareTensor N I}

/-- Piecewise divided-sum symbol of Corollary 3 supported on
`spectrum ℝ EA ×ˢ spectrum ℝ EB`. -/
noncomputable def perturbationSymbolPlus (EA EB : SquareTensor N I)
    (f gA gB hA hB : ℝ → ℝ) (mA nA kA mB nB kB : ℕ) (p : ℝ × ℝ) : ℂ :=
  (spectrum ℝ EA ×ˢ spectrum ℝ EB).indicator
    (fun q ↦ ((hA (q.1 ^ nA) / gA (q.1 ^ mA)) *
      ((f (q.1 ^ kA) + f (q.2 ^ kB)) / (q.1 ^ kA + q.2 ^ kB)) *
      (hB (q.2 ^ nB) / gB (q.2 ^ mB)) : ℂ)) p

/-- Explicit formula for `perturbationSymbolPlus`. -/
lemma perturbationSymbolPlus_def (EA EB : SquareTensor N I)
    (f gA gB hA hB : ℝ → ℝ) (mA nA kA mB nB kB : ℕ) (p : ℝ × ℝ) :
    perturbationSymbolPlus EA EB f gA gB hA hB mA nA kA mB nB kB p =
      (spectrum ℝ EA ×ˢ spectrum ℝ EB).indicator
        (fun q ↦ ((hA (q.1 ^ nA) / gA (q.1 ^ mA)) *
          ((f (q.1 ^ kA) + f (q.2 ^ kB)) / (q.1 ^ kA + q.2 ^ kB)) *
          (hB (q.2 ^ nB) / gB (q.2 ^ mB)) : ℂ)) p := by rfl

/-- The divided-sum symbol `perturbationSymbolPlus` belongs to $\Psi$ because it is supported
inside the finite spectral grid `(spectrum ℝ EA) ×ˢ (spectrum ℝ EB)`. -/
theorem memPsi_perturbationSymbolPlus (EA EB : SquareTensor N I)
    (f gA gB hA hB : ℝ → ℝ) (mA nA kA mB nB kB : ℕ) :
    MemPsi (perturbationSymbolPlus EA EB f gA gB hA hB mA nA kA mB nB kB) := by
  classical
  refine memPsi_of_support_subset_prod_finset
    EA.finite_real_spectrum.toFinset EB.finite_real_spectrum.toFinset fun x y hxy ↦ ?_
  rw [perturbationSymbolPlus_def] at hxy
  have hmem : (x, y) ∈ spectrum ℝ EA ×ˢ spectrum ℝ EB :=
    (Set.indicator_apply_ne_zero.mp hxy).1
  exact ⟨EA.finite_real_spectrum.mem_toFinset.mpr hmem.1,
    EB.finite_real_spectrum.mem_toFinset.mpr hmem.2⟩

/-- Repaired divided-sum operator perturbation formula for any symbol $\psi$ agreeing with the
divided-sum quotient away from the anti-diagonal $x^{k_A} + y^{k_B} = 0$, under the compatibility
condition $x^{k_A} + y^{k_B} = 0 \implies f(x^{k_A}) + f(y^{k_B}) = 0$. -/
theorem cor3_perturbation_of_eqOn_ne (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ} {ψ : ℝ × ℝ → ℂ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (hanti : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB,
      x ^ kA + y ^ kB = 0 → f (x ^ kA) + f (y ^ kB) = 0)
    (hψ : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, x ^ kA + y ^ kB ≠ 0 →
      ψ (x, y) = ((hA (x ^ nA) / gA (x ^ mA)) *
        ((f (x ^ kA) + f (y ^ kB)) / (x ^ kA + y ^ kB)) *
        (hB (y ^ nB) / gB (y ^ mB)) : ℂ))
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X + einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB)) =
      pdti hEA hEB ψ (einsteinProd (einsteinProd (cfc gA (EA ^ mA))
        (einsteinProd (EA ^ kA) X + einsteinProd X (EB ^ kB)))
        (cfc gB (EB ^ mB))) := by
  rw [← spectralFunSum_comp_natPow_eq_cfc hEA hA nA,
    ← spectralFunSum_comp_natPow_eq_cfc hEA f kA,
    ← spectralFunSum_comp_natPow_eq_cfc hEB f kB,
    ← spectralFunSum_comp_natPow_eq_cfc hEB hB nB,
    ← spectralFunSum_comp_natPow_eq_cfc hEA gA mA,
    ← spectralFunSum_natPow hEA kA,
    ← spectralFunSum_natPow hEB kB,
    ← spectralFunSum_comp_natPow_eq_cfc hEB gB mB]
  refine perturbation_sandwich_add_of_eqOn_ne hEA hEB
    (fun x hx ↦ Complex.ofReal_ne_zero.mpr (hgA x hx))
    (fun y hy ↦ Complex.ofReal_ne_zero.mpr (hgB y hy))
    (fun x hx y hy hxy ↦ ?_)
    (fun x hx y hy hxy ↦ ?_) X
  · have hxy' : x ^ kA + y ^ kB = 0 := by exact_mod_cast hxy
    have hf0 := hanti x hx y hy hxy'
    exact_mod_cast hf0
  · have hxy' : x ^ kA + y ^ kB ≠ 0 := fun h ↦ hxy (by exact_mod_cast h)
    rw [hψ x hx y hy hxy']

/-- Spectral norm estimate corresponding to `cor3_perturbation_of_eqOn_ne` when $\psi \in \Psi$. -/
theorem cor3_perturbation_norm_le_of_eqOn_ne (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ} {ψ : ℝ × ℝ → ℂ}
    (hψ_mem : MemPsi ψ)
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (hanti : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB,
      x ^ kA + y ^ kB = 0 → f (x ^ kA) + f (y ^ kB) = 0)
    (hψ : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB, x ^ kA + y ^ kB ≠ 0 →
      ψ (x, y) = ((hA (x ^ nA) / gA (x ^ mA)) *
        ((f (x ^ kA) + f (y ^ kB)) / (x ^ kA + y ^ kB)) *
        (hB (y ^ nB) / gB (y ^ mB)) : ℂ))
    (X : SquareTensor N I) :
    ‖einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X + einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB))‖ ≤
      (dimProd N I : ℝ) ^ 2 * psiNorm ψ *
        ‖einsteinProd (einsteinProd (cfc gA (EA ^ mA))
          (einsteinProd (EA ^ kA) X + einsteinProd X (EB ^ kB)))
          (cfc gB (EB ^ mB))‖ := by
  rw [cor3_perturbation_of_eqOn_ne hEA hEB hgA hgB hanti hψ X]
  exact lemma2_norm_pdti_le hEA hEB hψ_mem _

/-- Repaired divided-sum operator perturbation identity of Corollary 3 using
`perturbationSymbolPlus`. -/
theorem cor3_perturbation_eq (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (hanti : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB,
      x ^ kA + y ^ kB = 0 → f (x ^ kA) + f (y ^ kB) = 0)
    (X : SquareTensor N I) :
    einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X + einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB)) =
      pdti hEA hEB (perturbationSymbolPlus EA EB f gA gB hA hB mA nA kA mB nB kB)
        (einsteinProd (einsteinProd (cfc gA (EA ^ mA))
          (einsteinProd (EA ^ kA) X + einsteinProd X (EB ^ kB)))
          (cfc gB (EB ^ mB))) := by
  refine cor3_perturbation_of_eqOn_ne hEA hEB hgA hgB hanti (fun x hx y hy _ ↦ ?_) X
  rw [perturbationSymbolPlus_def, Set.indicator_of_mem (Set.mk_mem_prod hx hy)]

/-- Repaired spectral norm estimate of Corollary 3 using `perturbationSymbolPlus`. -/
theorem cor3_perturbation_norm_le (hEA : EA.IsHermitian) (hEB : EB.IsHermitian)
    {f gA gB hA hB : ℝ → ℝ} {mA nA kA mB nB kB : ℕ}
    (hgA : ∀ x ∈ spectrum ℝ EA, gA (x ^ mA) ≠ 0)
    (hgB : ∀ y ∈ spectrum ℝ EB, gB (y ^ mB) ≠ 0)
    (hanti : ∀ x ∈ spectrum ℝ EA, ∀ y ∈ spectrum ℝ EB,
      x ^ kA + y ^ kB = 0 → f (x ^ kA) + f (y ^ kB) = 0)
    (X : SquareTensor N I) :
    ‖einsteinProd (einsteinProd (cfc hA (EA ^ nA))
      (einsteinProd (cfc f (EA ^ kA)) X + einsteinProd X (cfc f (EB ^ kB))))
      (cfc hB (EB ^ nB))‖ ≤
      (dimProd N I : ℝ) ^ 2 *
        psiNorm (perturbationSymbolPlus EA EB f gA gB hA hB mA nA kA mB nB kB) *
        ‖einsteinProd (einsteinProd (cfc gA (EA ^ mA))
          (einsteinProd (EA ^ kA) X + einsteinProd X (EB ^ kB)))
          (cfc gB (EB ^ mB))‖ := by
  rw [cor3_perturbation_eq hEA hEB hgA hgB hanti X]
  exact lemma2_norm_pdti_le hEA hEB
    (memPsi_perturbationSymbolPlus EA EB f gA gB hA hB mA nA kA mB nB kB) _

/-- Counterexample refuting the unguarded divided-sum perturbation identity and norm bound of
Corollary 3 when $\lambda_A^{k_A} + \lambda_B^{k_B} = 0$: for $1 \times 1$ Hermitian tensors
$\mathcal{E}_A = I$, $\mathcal{E}_B = -I$, $\mathcal{X} = I$, and constant functions
$f = g_A = g_B = h_A = h_B \equiv 1$, the input tensor
$\mathcal{G}_A^1 (\mathcal{E}_A^1 \mathcal{X} + \mathcal{X} \mathcal{E}_B^1) \mathcal{G}_B^1$
vanishes (so $T_\psi$ maps it to $0$ for every $\psi$), while the left-hand side equals $2 I$ of
norm $2$. -/
theorem erratum_cor3_zero_sum_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1
    let EA : SquareTensor 1 I := 1
    let EB : SquareTensor 1 I := -1
    let X : SquareTensor 1 I := 1
    let oneFn : ℝ → ℝ := fun _ ↦ 1
    ∃ (hEA : EA.IsHermitian) (hEB : EB.IsHermitian),
      einsteinProd (einsteinProd (cfc oneFn (EA ^ 1))
        (einsteinProd (cfc oneFn (EA ^ 1)) X + einsteinProd X (cfc oneFn (EB ^ 1))))
        (cfc oneFn (EB ^ 1)) ≠
        pdti hEA hEB (perturbationSymbolPlus EA EB oneFn oneFn oneFn oneFn oneFn 1 1 1 1 1 1)
          (einsteinProd (einsteinProd (cfc oneFn (EA ^ 1))
            (einsteinProd (EA ^ 1) X + einsteinProd X (EB ^ 1)))
            (cfc oneFn (EB ^ 1))) ∧
      (dimProd 1 I : ℝ) ^ 2 *
        psiNorm (perturbationSymbolPlus EA EB oneFn oneFn oneFn oneFn oneFn 1 1 1 1 1 1) *
        ‖einsteinProd (einsteinProd (cfc oneFn (EA ^ 1))
          (einsteinProd (EA ^ 1) X + einsteinProd X (EB ^ 1)))
          (cfc oneFn (EB ^ 1))‖ <
        ‖einsteinProd (einsteinProd (cfc oneFn (EA ^ 1))
          (einsteinProd (cfc oneFn (EA ^ 1)) X + einsteinProd X (cfc oneFn (EB ^ 1))))
          (cfc oneFn (EB ^ 1))‖ := by
  intro I EA EB X oneFn
  have hEA : EA.IsHermitian := Matrix.isHermitian_one
  have hEB : EB.IsHermitian := Matrix.isHermitian_one.neg
  have hcA : cfc oneFn (EA ^ 1) = (1 : SquareTensor 1 I) := by
    rw [← spectralFunSum_comp_natPow_eq_cfc hEA oneFn 1]
    exact spectralFunSum_one hEA
  have hcB : cfc oneFn (EB ^ 1) = (1 : SquareTensor 1 I) := by
    rw [← spectralFunSum_comp_natPow_eq_cfc hEB oneFn 1]
    exact spectralFunSum_one hEB
  have harg : einsteinProd (einsteinProd (cfc oneFn (EA ^ 1))
      (einsteinProd (EA ^ 1) X + einsteinProd X (EB ^ 1)))
      (cfc oneFn (EB ^ 1)) = 0 := by
    simp [EA, EB, X, einsteinProd_def]
  have hlhs : einsteinProd (einsteinProd (cfc oneFn (EA ^ 1))
      (einsteinProd (cfc oneFn (EA ^ 1)) X + einsteinProd X (cfc oneFn (EB ^ 1))))
      (cfc oneFn (EB ^ 1)) = (2 : ℂ) • (1 : SquareTensor 1 I) := by
    rw [hcA, hcB]
    ext i j
    have hi : i = fun _ ↦ 0 := Subsingleton.elim _ _
    have hj : j = fun _ ↦ 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp [X, einsteinProd_def]
    norm_num
  refine ⟨hEA, hEB, ?_, ?_⟩
  · rw [harg, hlhs]
    simp only [pdti_def, einsteinProd_zero, zero_einsteinProd, smul_zero, Finset.sum_const_zero]
    intro h0
    have h00 := congr_fun (congr_fun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
    simp at h00
  · rw [harg, hlhs, norm_zero, mul_zero, norm_smul, Complex.norm_ofNat, norm_one, mul_one]
    norm_num

end Corollary3

end Papers.arxiv_2205_03523

