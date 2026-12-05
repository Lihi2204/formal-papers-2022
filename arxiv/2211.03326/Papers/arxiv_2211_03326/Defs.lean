module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Perturbation of
   discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic
   potential", arXiv:2211.03326 (v1), https://arxiv.org/abs/2211.03326. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.Spectral.LimitPeriodic.PeriodicFloquetBase
public import PaperLib.Analysis.Spectral.PeriodicSchrodinger
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Core Definitions for Discrete Schrödinger Operators with Sparse Periodic Potential

Defines the complex one-dimensional discrete Schrödinger operator on $\ell^2(\mathbb{Z};
\mathbb{C})$, the $L$-periodic sparse potential $V(n) = v$ for $L \mid n$ and $0$ otherwise,
two-sided transfer matrices $\Phi_n(E)$, the Hill discriminant $\Delta_L(E) = \mathrm{tr}
\Phi_L(E)$ and its monic polynomial lift, Floquet spectra $\sigma_\kappa(H)$, and bridges to
the canonical real-potential carriers `JacobiOperator.discreteSchrodinger`,
`PeriodicSchrodinger.discreteSchrodinger`, and `JacobiOperator.floquetDiscriminant`.

## Main declarations

- `complexDiscreteSchrodinger`, `sparsePotentialFun`, `sparsePotential`, `sparseSchrodinger`:
  whole-line discrete Schrödinger operator with complex potential and sparse $L$-periodic
  specializations.
- `IsComplexPeriodicPotential`, `periodicComplexPotentialLp`: $L$-periodic complex potentials on
  $\mathbb{Z}$ and their $\ell^\infty$ lifts.
- `stepTransfer`, `transferMat`, `det_transferMat`, `formalSol_iff_transferMat`,
  `existsUnique_formalSol`, `transferMat_add_period`: two-sided transfer matrices and difference
  equation correspondence.
- `hillDiscriminant`, `discriminant`, `floquetSpectrum`, `sparseFloquetSpectrum`,
  `hillDiscriminantPoly`, `discriminantPoly`: Hill discriminant, polynomial degree/monicity,
  and Floquet spectra.
- `complexDiscreteSchrodinger_ofReal_eq_jacobi`, `sparseSchrodinger_ofReal_eq_jacobi`,
  `hillDiscriminant_ofReal_eq_floquetDiscriminant`: bridges to canonical real carriers.

## Source correspondence

Corresponds to `SparsePeriodicPotentialArXiv.tex`
(`arXiv:2211.03326v1`), Sections 1–2 (operator definition, transfer matrices $\Phi_n(E)$,
discriminant $\Delta_L(E)$, and Floquet spectrum $\sigma_\kappa(H)$) and Section 3 ($\Delta_1$,
$\Delta_2$ base formulas).
-/

public section

noncomputable section

open scoped ENNReal Matrix
open Polynomial

namespace Papers.arxiv_2211_03326

/-! ### Complex Discrete Schrödinger Operators and Sparse Potentials -/

/-- Canonical embedding $\ell^\infty(\mathbb{Z}; \mathbb{R}) \to
\ell^\infty(\mathbb{Z}; \mathbb{C})$. -/
def ofRealLpInfty (V : lp (fun _ : ℤ ↦ ℝ) ⊤) : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  ⟨fun n ↦ (V n : ℂ), memℓp_infty ⟨‖V‖, by
    rintro _ ⟨n, rfl⟩
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero V n⟩⟩

/-- Definitional equality for `ofRealLpInfty`. -/
lemma ofRealLpInfty_def (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    (ofRealLpInfty V : ℤ → ℂ) = fun n ↦ (V n : ℂ) := by rfl

/-- Coordinate evaluation of `ofRealLpInfty`. -/
@[simp, grind =] lemma ofRealLpInfty_apply (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) :
    ofRealLpInfty V n = (V n : ℂ) := by rfl

/-- Norm preservation under `ofRealLpInfty`. -/
@[simp] lemma norm_ofRealLpInfty (V : lp (fun _ : ℤ ↦ ℝ) ⊤) : ‖ofRealLpInfty V‖ = ‖V‖ :=
  le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg V) fun n ↦ by
      simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero V n)
    (lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ by
      simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (ofRealLpInfty V) n)

/-- Bounded one-dimensional discrete Schrödinger operator $(Hu)(n) = u(n+1) + u(n-1) + V(n)u(n)$
on $\ell^2(\mathbb{Z}; \mathbb{C})$ for a complex potential $V \in \ell^\infty(\mathbb{Z};
\mathbb{C})$. -/
def complexDiscreteSchrodinger (V : lp (fun _ : ℤ ↦ ℂ) ⊤) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap +
    JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap +
    lp.diagonalCLM (p := 2) V

/-- Definitional equality for `complexDiscreteSchrodinger`. -/
lemma complexDiscreteSchrodinger_def (V : lp (fun _ : ℤ ↦ ℂ) ⊤) :
    complexDiscreteSchrodinger V =
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap +
        JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap +
        lp.diagonalCLM (p := 2) V := by rfl

/-- Coordinate evaluation of `complexDiscreteSchrodinger V ψ`. -/
@[simp, grind =] lemma complexDiscreteSchrodinger_apply (V : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    complexDiscreteSchrodinger V ψ n = ψ (n + 1) + ψ (n - 1) + V n * ψ n := by
  simp [complexDiscreteSchrodinger]

/-- Operator-norm bound $\|H_V\| \le 2 + \|V\|_\infty$. -/
theorem norm_complexDiscreteSchrodinger_le (V : lp (fun _ : ℤ ↦ ℂ) ⊤) :
    ‖complexDiscreteSchrodinger V‖ ≤ 2 + ‖V‖ := by
  have hS : ‖JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    JacobiOperator.bilateralShift.toLinearIsometry.norm_toContinuousLinearMap_le
  have hSinv : ‖JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    JacobiOperator.bilateralShift.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hD : ‖lp.diagonalCLM (p := 2) V‖ = ‖V‖ := lp.norm_diagonalCLM V
  calc ‖complexDiscreteSchrodinger V‖
      ≤ ‖JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap +
          JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap‖ +
          ‖lp.diagonalCLM (p := 2) V‖ := norm_add_le _ _
    _ ≤ (‖JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap‖ +
          ‖JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap‖) +
          ‖lp.diagonalCLM (p := 2) V‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 2 + ‖V‖ := by linarith

/-- Bridge from `complexDiscreteSchrodinger` on real potentials to
`JacobiOperator.discreteSchrodinger`. -/
theorem complexDiscreteSchrodinger_ofReal_eq_jacobi (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    complexDiscreteSchrodinger (ofRealLpInfty V) = JacobiOperator.discreteSchrodinger V := by
  ext ψ n
  simp only [complexDiscreteSchrodinger_apply, ofRealLpInfty_apply,
    JacobiOperator.discreteSchrodinger_apply]
  ring

/-- The sparse $L$-periodic complex potential function on $\mathbb{Z}$ taking value $v$ at
multiples of $L$ and $0$ elsewhere. -/
def sparsePotentialFun (L : ℕ) (v : ℂ) (n : ℤ) : ℂ :=
  if (L : ℤ) ∣ n then v else 0

/-- Definitional equality for `sparsePotentialFun`. -/
lemma sparsePotentialFun_def (L : ℕ) (v : ℂ) (n : ℤ) :
    sparsePotentialFun L v n = if (L : ℤ) ∣ n then v else 0 := by rfl

/-- Evaluation of `sparsePotentialFun` at multiples of the period. -/
@[simp] lemma sparsePotentialFun_mul_period (L : ℕ) (v : ℂ) (k : ℤ) :
    sparsePotentialFun L v (k * (L : ℤ)) = v := by
  simp [sparsePotentialFun]

/-- Evaluation of `sparsePotentialFun` at `0`. -/
@[simp] lemma sparsePotentialFun_zero (L : ℕ) (v : ℂ) : sparsePotentialFun L v 0 = v := by
  simp [sparsePotentialFun]

/-- Evaluation of `sparsePotentialFun` at strictly interior sites `0 < k < L`. -/
lemma sparsePotentialFun_of_pos_lt {L k : ℕ} (hk0 : 0 < k) (hkL : k < L) (v : ℂ) :
    sparsePotentialFun L v (k : ℤ) = 0 := by
  rw [sparsePotentialFun, ite_eq_right_iff]
  intro hd
  have h1 : (L : ℤ) ≤ (k : ℤ) := Int.le_of_dvd (Int.natCast_pos.mpr hk0) hd
  omega

/-- Periodicity of `sparsePotentialFun`. -/
lemma sparsePotentialFun_add_period (L : ℕ) (v : ℂ) (n : ℤ) :
    sparsePotentialFun L v (n + (L : ℤ)) = sparsePotentialFun L v n := by
  simp [sparsePotentialFun, Int.dvd_add_left (dvd_refl (L : ℤ))]

/-- The sparse $L$-periodic potential as an element of $\ell^\infty(\mathbb{Z}; \mathbb{C})$. -/
def sparsePotential (L : ℕ) (v : ℂ) : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  ⟨sparsePotentialFun L v, memℓp_infty ⟨‖v‖, by
    rintro _ ⟨n, rfl⟩
    dsimp only [sparsePotentialFun]
    split_ifs <;> simp⟩⟩

/-- Definitional equality for `sparsePotential`. -/
lemma sparsePotential_def (L : ℕ) (v : ℂ) :
    (sparsePotential L v : ℤ → ℂ) = sparsePotentialFun L v := by rfl

/-- Coordinate evaluation of `sparsePotential`. -/
@[simp, grind =] lemma sparsePotential_apply (L : ℕ) (v : ℂ) (n : ℤ) :
    sparsePotential L v n = sparsePotentialFun L v n := by rfl

/-- Operator/supremum norm of `sparsePotential L v` equals `‖v‖`. -/
@[simp] lemma norm_sparsePotential (L : ℕ) (v : ℂ) : ‖sparsePotential L v‖ = ‖v‖ := by
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg v) fun n ↦ ?_) ?_
  · rw [sparsePotential_apply, sparsePotentialFun_def]
    split_ifs <;> simp
  · calc ‖v‖ = ‖sparsePotential L v 0‖ := by simp
      _ ≤ ‖sparsePotential L v‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0

/-- The discrete Schrödinger operator with sparse $L$-periodic potential of amplitude $v$. -/
def sparseSchrodinger (L : ℕ) (v : ℂ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  complexDiscreteSchrodinger (sparsePotential L v)

/-- Definitional equality for `sparseSchrodinger`. -/
lemma sparseSchrodinger_def (L : ℕ) (v : ℂ) :
    sparseSchrodinger L v = complexDiscreteSchrodinger (sparsePotential L v) := by rfl

/-- Coordinate evaluation of `sparseSchrodinger`. -/
@[simp, grind =] lemma sparseSchrodinger_apply (L : ℕ) (v : ℂ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (n : ℤ) :
    sparseSchrodinger L v ψ n = ψ (n + 1) + ψ (n - 1) + sparsePotentialFun L v n * ψ n := by
  simp [sparseSchrodinger]

/-- Real-valued sparse potential function on $\mathbb{Z}$. -/
def sparsePotentialRealFun (L : ℕ) (v : ℝ) (n : ℤ) : ℝ :=
  if (L : ℤ) ∣ n then v else 0

/-- Real-valued sparse potential in $\ell^\infty(\mathbb{Z}; \mathbb{R})$. -/
def sparsePotentialReal (L : ℕ) (v : ℝ) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨sparsePotentialRealFun L v, memℓp_infty ⟨‖v‖, by
    rintro _ ⟨n, rfl⟩
    dsimp only [sparsePotentialRealFun]
    split_ifs <;> simp⟩⟩

/-- Definitional equality for `sparsePotentialRealFun`. -/
lemma sparsePotentialRealFun_def (L : ℕ) (v : ℝ) (n : ℤ) :
    sparsePotentialRealFun L v n = if (L : ℤ) ∣ n then v else 0 := by rfl

/-- Coordinate evaluation of `sparsePotentialReal`. -/
@[simp, grind =] lemma sparsePotentialReal_apply (L : ℕ) (v : ℝ) (n : ℤ) :
    sparsePotentialReal L v n = sparsePotentialRealFun L v n := by rfl

/-- `ofRealLpInfty` maps `sparsePotentialReal` to `sparsePotential`. -/
@[simp] lemma ofRealLpInfty_sparsePotentialReal (L : ℕ) (v : ℝ) :
    ofRealLpInfty (sparsePotentialReal L v) = sparsePotential L (v : ℂ) := by
  ext n
  simp only [ofRealLpInfty_apply, sparsePotentialReal_apply, sparsePotentialRealFun,
    sparsePotential_apply, sparsePotentialFun]
  split_ifs <;> simp

/-- Norm of `sparsePotentialReal L v` equals `|v|`. -/
@[simp] lemma norm_sparsePotentialReal (L : ℕ) (v : ℝ) : ‖sparsePotentialReal L v‖ = |v| := by
  rw [← norm_ofRealLpInfty, ofRealLpInfty_sparsePotentialReal, norm_sparsePotential,
    Complex.norm_real, Real.norm_eq_abs]

/-- Real `sparsePotentialReal` satisfies `JacobiOperator.IsPeriodicPotential L` when `1 ≤ L`. -/
theorem isPeriodicPotential_sparsePotentialReal {L : ℕ} (hL : 1 ≤ L) (v : ℝ) :
    JacobiOperator.IsPeriodicPotential L (sparsePotentialReal L v) :=
  JacobiOperator.isPeriodicPotential_iff.mpr ⟨hL, fun n ↦ by
    simp [sparsePotentialRealFun, Int.dvd_add_left (dvd_refl (L : ℤ))]⟩

/-- Bridge between `sparseSchrodinger L (v : ℂ)` and `JacobiOperator.discreteSchrodinger`. -/
theorem sparseSchrodinger_ofReal_eq_jacobi (L : ℕ) (v : ℝ) :
    sparseSchrodinger L (v : ℂ) = JacobiOperator.discreteSchrodinger (sparsePotentialReal L v) := by
  rw [sparseSchrodinger_def, ← ofRealLpInfty_sparsePotentialReal,
    complexDiscreteSchrodinger_ofReal_eq_jacobi]

/-- Self-adjointness of `sparseSchrodinger` for real coupling `v`. -/
theorem isSelfAdjoint_sparseSchrodinger_ofReal (L : ℕ) (v : ℝ) :
    IsSelfAdjoint (sparseSchrodinger L (v : ℂ)) := by
  rw [sparseSchrodinger_ofReal_eq_jacobi, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isSelfAdjoint_jacobiOperator _ _

/-- Complex spectrum of `sparseSchrodinger` for real `v` is the real image of its real spectrum. -/
theorem spectrum_complex_sparseSchrodinger_ofReal (L : ℕ) (v : ℝ) :
    spectrum ℂ (sparseSchrodinger L (v : ℂ)) =
      ((↑) : ℝ → ℂ) '' spectrum ℝ (sparseSchrodinger L (v : ℂ)) := by
  rw [sparseSchrodinger_ofReal_eq_jacobi, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.spectrum_complex_jacobiOperator_eq_image_real _ _

/-- Real spectrum of `sparseSchrodinger` for real `v` equals that of the canonical Jacobi
operator. -/
theorem spectrum_real_sparseSchrodinger_eq_jacobi (L : ℕ) (v : ℝ) :
    spectrum ℝ (sparseSchrodinger L (v : ℂ)) =
      spectrum ℝ (JacobiOperator.discreteSchrodinger (sparsePotentialReal L v)) := by
  rw [sparseSchrodinger_ofReal_eq_jacobi]

/-- At `v = 0`, `sparseSchrodinger L 0` equals the free discrete Laplacian
`JacobiOperator.discreteSchrodinger 0`, and its real spectrum is `[-2, 2]`. -/
theorem sparseSchrodinger_zero_eq_free (L : ℕ) :
    sparseSchrodinger L 0 = JacobiOperator.discreteSchrodinger 0 := by
  have h0 : sparsePotentialReal L 0 = 0 := by
    ext n
    simp [sparsePotentialRealFun]
  simpa [h0] using sparseSchrodinger_ofReal_eq_jacobi L 0

/-- At `v = 0`, the real spectrum of `sparseSchrodinger L 0` equals `[-2, 2]`. -/
theorem spectrum_real_sparseSchrodinger_zero (L : ℕ) :
    spectrum ℝ (sparseSchrodinger L 0) = Set.Icc (-2 : ℝ) 2 := by
  rw [sparseSchrodinger_zero_eq_free]
  exact PeriodicSchrodinger.spectrum_real_jacobi_discreteSchrodinger_zero

/-! ### Complex Periodic Potentials -/

/-- A complex potential $V : \mathbb{Z} \to \mathbb{C}$ is $L$-periodic when $1 \le L$ and
$V(n + L) = V(n)$ for all $n \in \mathbb{Z}$. -/
def IsComplexPeriodicPotential (L : ℕ) (V : ℤ → ℂ) : Prop :=
  1 ≤ L ∧ ∀ n : ℤ, V (n + (L : ℤ)) = V n

/-- Definitional equality for `IsComplexPeriodicPotential`. -/
lemma isComplexPeriodicPotential_def (L : ℕ) (V : ℤ → ℂ) :
    IsComplexPeriodicPotential L V = (1 ≤ L ∧ ∀ n : ℤ, V (n + (L : ℤ)) = V n) := by rfl

/-- Characterization of `IsComplexPeriodicPotential`. -/
@[simp] lemma isComplexPeriodicPotential_iff {L : ℕ} {V : ℤ → ℂ} :
    IsComplexPeriodicPotential L V ↔ 1 ≤ L ∧ ∀ n : ℤ, V (n + (L : ℤ)) = V n := by rfl

/-- Period lower bound `1 ≤ L` from `IsComplexPeriodicPotential`. -/
lemma IsComplexPeriodicPotential.one_le {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) : 1 ≤ L := hV.1

/-- Strict positivity `0 < L` from `IsComplexPeriodicPotential`. -/
lemma IsComplexPeriodicPotential.pos {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) : 0 < L := hV.1

/-- Shift invariance by one period. -/
lemma IsComplexPeriodicPotential.add_period {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) (n : ℤ) : V (n + (L : ℤ)) = V n := hV.2 n

/-- Shift invariance by any integer multiple of the period. -/
lemma IsComplexPeriodicPotential.add_int_mul {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) (n m : ℤ) : V (n + m * (L : ℤ)) = V n := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show n + ((k : ℤ) + 1) * (L : ℤ) = (n + (k : ℤ) * (L : ℤ)) + (L : ℤ) by ring,
      hV.add_period, ih]
  | pred k ih =>
    have hstep := hV.add_period (n + (-(k : ℤ) - 1) * (L : ℤ))
    rw [show n + (-(k : ℤ) - 1) * (L : ℤ) + (L : ℤ) = n + -(k : ℤ) * (L : ℤ) by ring, ih] at hstep
    exact hstep.symm

/-- `sparsePotentialFun L v` is `L`-periodic for `1 ≤ L`. -/
theorem isComplexPeriodicPotential_sparsePotential {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    IsComplexPeriodicPotential L (sparsePotentialFun L v) :=
  ⟨hL, sparsePotentialFun_add_period L v⟩

/-- Any real periodic potential lifts to a complex periodic potential. -/
theorem isComplexPeriodicPotential_ofReal {L : ℕ} {V : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (hV : JacobiOperator.IsPeriodicPotential L V) :
    IsComplexPeriodicPotential L (fun n ↦ (V n : ℂ)) :=
  ⟨hV.one_le, fun n ↦ by simp [hV.add_period n]⟩

/-- Any $L$-periodic complex potential belongs to $\ell^\infty(\mathbb{Z}; \mathbb{C})$. -/
theorem memℓp_infty_of_isComplexPeriodicPotential {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) : Memℓp V ⊤ := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun k : Fin L ↦ ‖V (k : ℤ)‖).bddAbove
  refine memℓp_infty ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  let r : ℤ := n % (L : ℤ)
  let q : ℤ := n / (L : ℤ)
  have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hV.pos
  have hr0 : 0 ≤ r := Int.emod_nonneg n hLpos.ne'
  have hrL : r < (L : ℤ) := Int.emod_lt_of_pos n hLpos
  have hn : n = r + q * (L : ℤ) := by
    have := Int.mul_ediv_add_emod n (L : ℤ)
    dsimp only [r, q]; linarith
  have htoNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hlt : r.toNat < L := Int.ofNat_lt.mp (by rw [htoNat]; exact hrL)
  have hVn : V n = V ((⟨r.toNat, hlt⟩ : Fin L) : ℤ) := by
    rw [hn, hV.add_int_mul r q, Fin.val_mk, htoNat]
  change ‖V n‖ ≤ C
  rw [hVn]
  exact hC ⟨⟨r.toNat, hlt⟩, rfl⟩

/-- Canonical $\ell^\infty(\mathbb{Z}; \mathbb{C})$ lift of an $L$-periodic complex potential. -/
def periodicComplexPotentialLp {L : ℕ} (V : ℤ → ℂ) (hV : IsComplexPeriodicPotential L V) :
    lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  ⟨V, memℓp_infty_of_isComplexPeriodicPotential hV⟩

/-- Coordinate evaluation of `periodicComplexPotentialLp`. -/
@[simp, grind =] lemma periodicComplexPotentialLp_apply {L : ℕ} (V : ℤ → ℂ)
    (hV : IsComplexPeriodicPotential L V) (n : ℤ) :
    periodicComplexPotentialLp V hV n = V n := by rfl

/-! ### Two-Sided Transfer Matrices $\Phi_n(E)$ and Difference Equation -/

/-- One-step transfer matrix $A_n(E) = \begin{pmatrix} E - V(n) & -1 \\ 1 & 0 \end{pmatrix}$. -/
def stepTransfer (V : ℤ → ℂ) (E : ℂ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![E - V n, -1], ![1, 0]]

/-- Definitional equality for `stepTransfer`. -/
lemma stepTransfer_def (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransfer V E n = Matrix.of ![![E - V n, -1], ![1, 0]] := by rfl

@[simp, grind =] lemma stepTransfer_apply_zero_zero (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransfer V E n 0 0 = E - V n := by rfl

@[simp, grind =] lemma stepTransfer_apply_zero_one (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransfer V E n 0 1 = -1 := by rfl

@[simp, grind =] lemma stepTransfer_apply_one_zero (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransfer V E n 1 0 = 1 := by rfl

@[simp, grind =] lemma stepTransfer_apply_one_one (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransfer V E n 1 1 = 0 := by rfl

/-- Explicit inverse $A_n(E)^{-1} = \begin{pmatrix} 0 & 1 \\ -1 & E - V(n) \end{pmatrix}$. -/
def stepTransferInv (V : ℤ → ℂ) (E : ℂ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![-1, E - V n]]

/-- Definitional equality for `stepTransferInv`. -/
lemma stepTransferInv_def (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransferInv V E n = Matrix.of ![![0, 1], ![-1, E - V n]] := by rfl

/-- $\det A_n(E) = 1$. -/
@[simp] theorem det_stepTransfer (V : ℤ → ℂ) (E : ℂ) (n : ℤ) : (stepTransfer V E n).det = 1 := by
  simp [stepTransfer, Matrix.det_fin_two]

/-- Right inverse identity $A_n(E) A_n(E)^{-1} = I$. -/
@[simp] lemma stepTransfer_mul_inv (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransfer V E n * stepTransferInv V E n = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stepTransfer, stepTransferInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left inverse identity $A_n(E)^{-1} A_n(E) = I$. -/
@[simp] lemma stepTransferInv_mul (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    stepTransferInv V E n * stepTransfer V E n = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stepTransfer, stepTransferInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Forward product $A_n(E) \cdots A_1(E)$ for $n \ge 0$. -/
def transferMatPos (V : ℤ → ℂ) (E : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => stepTransfer V E (k + 1 : ℤ) * transferMatPos V E k

/-- Backward product $A_{-k+1}(E)^{-1} \cdots A_0(E)^{-1}$ for $k \ge 0$. -/
def transferMatBack (V : ℤ → ℂ) (E : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => stepTransferInv V E (-(k : ℤ)) * transferMatBack V E k

/-- Two-sided transfer matrix $\Phi_n(E)$ for $n \in \mathbb{Z}$, matching Section 2 of the
paper: $\Phi_0(E) = I$, $\Phi_n(E) = A_n(E) \cdots A_1(E)$ for $n \ge 1$, and
$\Phi_n(E) = A_{n+1}(E)^{-1} \cdots A_0(E)^{-1}$ for $n \le -1$. -/
def transferMat (V : ℤ → ℂ) (E : ℂ) : ℤ → Matrix (Fin 2) (Fin 2) ℂ
  | (k : ℕ) => transferMatPos V E k
  | Int.negSucc k => transferMatBack V E (k + 1)

/-- $\Phi_0(E) = I$. -/
@[simp] lemma transferMat_zero (V : ℤ → ℂ) (E : ℂ) : transferMat V E 0 = 1 := by
  simp [transferMat, transferMatPos]

/-- Evaluation of `transferMat` at nonnegative integers. -/
lemma transferMat_natCast (V : ℤ → ℂ) (E : ℂ) (k : ℕ) :
    transferMat V E (k : ℤ) = transferMatPos V E k := by
  simp [transferMat]

/-- Evaluation of `transferMat` at negative integers. -/
lemma transferMat_negSucc (V : ℤ → ℂ) (E : ℂ) (k : ℕ) :
    transferMat V E (Int.negSucc k) = transferMatBack V E (k + 1) := by
  simp [transferMat]

/-- Forward step recurrence $\Phi_{n+1}(E) = A_{n+1}(E) \Phi_n(E)$ for all $n \in \mathbb{Z}$. -/
theorem transferMat_add_one (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    transferMat V E (n + 1) = stepTransfer V E (n + 1) * transferMat V E n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, ← Nat.cast_succ, transferMat_natCast, transferMat_natCast,
      transferMatPos]
    simp
  | negSucc k =>
    cases k with
    | zero =>
      rw [show Int.negSucc 0 + 1 = (0 : ℤ) by omega, transferMat_zero, transferMat_negSucc]
      change 1 = stepTransfer V E 0 * (stepTransferInv V E 0 * 1)
      simp
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega, transferMat_negSucc,
        transferMat_negSucc]
      change transferMatBack V E (k + 1) =
        stepTransfer V E (-((k + 1 : ℕ) : ℤ)) *
          (stepTransferInv V E (-((k + 1 : ℕ) : ℤ)) * transferMatBack V E (k + 1))
      rw [← mul_assoc, stepTransfer_mul_inv, one_mul]

/-- Backward step recurrence $\Phi_{n-1}(E) = A_n(E)^{-1} \Phi_n(E)$ for all $n \in \mathbb{Z}$. -/
theorem transferMat_sub_one (V : ℤ → ℂ) (E : ℂ) (n : ℤ) :
    transferMat V E (n - 1) = stepTransferInv V E n * transferMat V E n := by
  have h := transferMat_add_one V E (n - 1)
  rw [sub_add_cancel] at h
  calc transferMat V E (n - 1)
      = 1 * transferMat V E (n - 1) := (one_mul _).symm
    _ = (stepTransferInv V E n * stepTransfer V E n) * transferMat V E (n - 1) := by
      rw [stepTransferInv_mul]
    _ = stepTransferInv V E n * transferMat V E n := by rw [mul_assoc, ← h]

/-- $\det \Phi_n(E) = 1$ for every $n \in \mathbb{Z}$. -/
@[simp] theorem det_transferMat (V : ℤ → ℂ) (E : ℂ) (n : ℤ) : (transferMat V E n).det = 1 := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, transferMat_natCast]
    induction k with
    | zero => simp [transferMatPos]
    | succ k ih =>
      rw [transferMatPos, Matrix.det_mul, det_stepTransfer, one_mul, ih]
  | negSucc k =>
    have hdetInv : ∀ m : ℤ, (stepTransferInv V E m).det = 1 := fun m ↦ by
      simp [stepTransferInv, Matrix.det_fin_two]
    rw [transferMat_negSucc]
    generalize k + 1 = m
    induction m with
    | zero => simp [transferMatBack]
    | succ m ih => rw [transferMatBack, Matrix.det_mul, hdetInv, one_mul, ih]

/-- Matrix-vector equivalence for formal solutions of $u(n+1) + u(n-1) + V(n)u(n) = Eu(n)$. -/
theorem formalSol_iff_transferMat (V : ℤ → ℂ) (E : ℂ) (u : ℤ → ℂ) :
    (∀ n : ℤ, u (n + 1) + u (n - 1) + V n * u n = E * u n) ↔
      ∀ n : ℤ, ![u (n + 1), u n] = (transferMat V E n).mulVec ![u 1, u 0] := by
  constructor
  · intro hsol
    have hstep : ∀ n : ℤ, ![u (n + 1), u n] = (stepTransfer V E n).mulVec ![u n, u (n - 1)] :=
      fun n ↦ by
        ext i
        fin_cases i
        · change u (n + 1) = (stepTransfer V E n).mulVec ![u n, u (n - 1)] 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
            stepTransfer_apply_zero_zero, stepTransfer_apply_zero_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linear_combination hsol n
        · change u n = (stepTransfer V E n).mulVec ![u n, u (n - 1)] 1
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stepTransfer]
    have hback : ∀ n : ℤ,
        ![u n, u (n - 1)] = (stepTransferInv V E n).mulVec ![u (n + 1), u n] := fun n ↦ by
      rw [hstep n, Matrix.mulVec_mulVec, stepTransferInv_mul, Matrix.one_mulVec]
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [transferMat_add_one, ← Matrix.mulVec_mulVec, ← ih]
      simpa [show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring] using hstep ((k : ℤ) + 1)
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = (-(k : ℤ)) - 1 by ring, transferMat_sub_one,
        ← Matrix.mulVec_mulVec, ← ih]
      simpa [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] using hback (-(k : ℤ))
  · intro hvec n
    have hn : ![u (n + 1), u n] = (stepTransfer V E n).mulVec ![u n, u (n - 1)] := by
      have h1 := hvec n
      have h2 := hvec (n - 1)
      rw [sub_add_cancel] at h2
      have hrec : transferMat V E n = stepTransfer V E n * transferMat V E (n - 1) := by
        simpa [sub_add_cancel] using transferMat_add_one V E (n - 1)
      rw [hrec, ← Matrix.mulVec_mulVec, ← h2] at h1
      exact h1
    have h0 := congrFun hn 0
    simp only [Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      stepTransfer_apply_zero_zero, stepTransfer_apply_zero_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0
    linear_combination h0

/-- Existence and uniqueness of the formal solution to $u(n+1) + u(n-1) + V(n)u(n) = Eu(n)$
with prescribed initial values $u(1) = c_1$ and $u(0) = c_0$. -/
theorem existsUnique_formalSol (V : ℤ → ℂ) (E c₁ c₀ : ℂ) :
    ∃! u : ℤ → ℂ, u 1 = c₁ ∧ u 0 = c₀ ∧
      ∀ n : ℤ, u (n + 1) + u (n - 1) + V n * u n = E * u n := by
  let u : ℤ → ℂ := fun n ↦ ((transferMat V E n).mulVec ![c₁, c₀]) 1
  have hu_vec : ∀ n : ℤ, ![u (n + 1), u n] = (transferMat V E n).mulVec ![c₁, c₀] := fun n ↦ by
    have hnext := congrFun (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.mulVec ![c₁, c₀])
      (transferMat_add_one V E n)) 1
    rw [← Matrix.mulVec_mulVec] at hnext
    have hstep1 : ∀ w : Fin 2 → ℂ, ((stepTransfer V E (n + 1)).mulVec w) 1 = w 0 := fun w ↦ by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stepTransfer]
    ext i
    fin_cases i
    · change ((transferMat V E (n + 1)).mulVec ![c₁, c₀]) 1 =
        ((transferMat V E n).mulVec ![c₁, c₀]) 0
      rw [hnext, hstep1]
    · rfl
  have hu0 : u 0 = c₀ := by simp [u]
  have hu1 : u 1 = c₁ := by
    have := congrFun (hu_vec 0) 0
    simpa [u] using this
  refine ⟨u, ⟨hu1, hu0, (formalSol_iff_transferMat V E u).mpr fun n ↦ by
    rw [hu_vec n, hu1, hu0]⟩, fun w ⟨hw1, hw0, hwsol⟩ ↦ ?_⟩
  have hwvec := (formalSol_iff_transferMat V E w).mp hwsol
  ext n
  have := congrFun (hwvec n) 1
  simpa [u, hw1, hw0] using this

private lemma stepTransfer_add_period {L : ℕ} {V : ℤ → ℂ} (hV : IsComplexPeriodicPotential L V)
    (E : ℂ) (n : ℤ) : stepTransfer V E (n + (L : ℤ)) = stepTransfer V E n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stepTransfer, hV.add_period n]

/-- Cocycle periodicity of the transfer matrix: $\Phi_{n+L}(E) = \Phi_n(E) \Phi_L(E)$ for any
$L$-periodic potential $V$. -/
theorem transferMat_add_period {L : ℕ} {V : ℤ → ℂ} (hV : IsComplexPeriodicPotential L V)
    (E : ℂ) (n : ℤ) :
    transferMat V E (n + (L : ℤ)) = transferMat V E n * transferMat V E (L : ℤ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk : ((k : ℤ) + 1) + (L : ℤ) = ((k : ℤ) + (L : ℤ)) + 1 := by ring
    rw [hk, transferMat_add_one, transferMat_add_one, ih, ← mul_assoc]
    congr 2
    rw [show ((k : ℤ) + (L : ℤ)) + 1 = ((k : ℤ) + 1) + (L : ℤ) by ring,
      stepTransfer_add_period hV]
  | pred k ih =>
    set r : ℤ := -(k : ℤ)
    have hstep : transferMat V E (r + (L : ℤ)) =
        stepTransfer V E (r + (L : ℤ)) * transferMat V E (r - 1 + (L : ℤ)) := by
      have h1 := transferMat_add_one V E (r - 1 + (L : ℤ))
      rwa [show r - 1 + (L : ℤ) + 1 = r + (L : ℤ) by ring] at h1
    have hstep' : transferMat V E r = stepTransfer V E r * transferMat V E (r - 1) := by
      have h1 := transferMat_add_one V E (r - 1)
      rwa [sub_add_cancel] at h1
    rw [stepTransfer_add_period hV, ih, hstep'] at hstep
    have hmul := congrArg (stepTransferInv V E r * ·) hstep
    simp only [← mul_assoc, stepTransferInv_mul, one_mul] at hmul
    exact hmul.symm

/-- Nonnegative integer power cocycle formula $\Phi_{n + mL}(E) = \Phi_n(E) \Phi_L(E)^m$. -/
theorem transferMat_add_nat_mul_period {L : ℕ} {V : ℤ → ℂ} (hV : IsComplexPeriodicPotential L V)
    (E : ℂ) (n : ℤ) (m : ℕ) :
    transferMat V E (n + (m : ℤ) * (L : ℤ)) =
      transferMat V E n * (transferMat V E (L : ℤ)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + ((m + 1 : ℕ) : ℤ) * (L : ℤ) = (n + (m : ℤ) * (L : ℤ)) + (L : ℤ) by
        push_cast; ring,
      transferMat_add_period hV, ih, pow_succ, mul_assoc]

/-- Period-shift invariance of $\mathrm{tr} \Phi_L(E)$ under shifting the potential by
one site. -/
theorem trace_transferMat_shift {L : ℕ} {V : ℤ → ℂ} (hV : IsComplexPeriodicPotential L V)
    (E : ℂ) :
    (transferMat (fun n ↦ V (n + 1)) E (L : ℤ)).trace = (transferMat V E (L : ℤ)).trace := by
  have hrel : ∀ k : ℕ,
      transferMatPos (fun n ↦ V (n + 1)) E k * stepTransfer V E 1 =
        transferMatPos V E (k + 1) := fun k ↦ by
    induction k with
    | zero =>
      rw [transferMatPos, one_mul, transferMatPos, transferMatPos, mul_one]
      simp [stepTransfer]
    | succ k ih =>
      have hstep : stepTransfer (fun n ↦ V (n + 1)) E (k + 1 : ℤ) =
          stepTransfer V E ((k + 1 : ℕ) + 1 : ℤ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [stepTransfer]
      change (stepTransfer (fun n ↦ V (n + 1)) E (k + 1 : ℤ) *
          transferMatPos (fun n ↦ V (n + 1)) E k) * stepTransfer V E 1 = _
      rw [mul_assoc, ih, hstep]
      rfl
  have h1L : stepTransfer V E ((L : ℤ) + 1) = stepTransfer V E 1 := by
    simpa [add_comm] using stepTransfer_add_period hV E 1
  have hmul : transferMat (fun n ↦ V (n + 1)) E (L : ℤ) * stepTransfer V E 1 =
      stepTransfer V E 1 * transferMat V E (L : ℤ) := by
    rw [transferMat_natCast, hrel L, transferMatPos, h1L, transferMat_natCast]
  calc (transferMat (fun n ↦ V (n + 1)) E (L : ℤ)).trace
      = (transferMat (fun n ↦ V (n + 1)) E (L : ℤ) *
          (stepTransfer V E 1 * stepTransferInv V E 1)).trace := by
        rw [stepTransfer_mul_inv, mul_one]
    _ = ((stepTransfer V E 1 * transferMat V E (L : ℤ)) * stepTransferInv V E 1).trace := by
        rw [← mul_assoc, hmul]
    _ = (stepTransferInv V E 1 * (stepTransfer V E 1 * transferMat V E (L : ℤ))).trace :=
        Matrix.trace_mul_comm _ _
    _ = (transferMat V E (L : ℤ)).trace := by
        rw [← mul_assoc, stepTransferInv_mul, one_mul]

/-! ### Hill Discriminant and Floquet Spectrum -/

/-- The Hill discriminant $\Delta_L(E) = \mathrm{tr} \Phi_L(E)$. -/
def hillDiscriminant (V : ℤ → ℂ) (L : ℕ) (E : ℂ) : ℂ :=
  (transferMat V E (L : ℤ)).trace

/-- Definitional equality for `hillDiscriminant`. -/
lemma hillDiscriminant_def (V : ℤ → ℂ) (L : ℕ) (E : ℂ) :
    hillDiscriminant V L E = (transferMat V E (L : ℤ)).trace := by rfl

/-- The Hill discriminant $\Delta_L(E)$ of the sparse periodic potential with period $L$ and
coupling $v$. -/
def discriminant (L : ℕ) (v E : ℂ) : ℂ :=
  hillDiscriminant (sparsePotentialFun L v) L E

/-- Definitional equality for `discriminant`. -/
lemma discriminant_def (L : ℕ) (v E : ℂ) :
    discriminant L v E = hillDiscriminant (sparsePotentialFun L v) L E := by rfl

/-- The Floquet spectrum $\sigma_\kappa(H) = \{ E \in \mathbb{C} : \Delta_L(E) = 2\cos\kappa \}$
for a general $L$-periodic complex potential. -/
def floquetSpectrum (V : ℤ → ℂ) (L : ℕ) (κ : ℝ) : Set ℂ :=
  {E : ℂ | hillDiscriminant V L E = (2 * Real.cos κ : ℂ)}

/-- Membership characterization for `floquetSpectrum`. -/
@[simp, grind =] lemma mem_floquetSpectrum_iff (V : ℤ → ℂ) (L : ℕ) (κ : ℝ) (E : ℂ) :
    E ∈ floquetSpectrum V L κ ↔ hillDiscriminant V L E = (2 * Real.cos κ : ℂ) := by rfl

/-- The Floquet spectrum $\sigma_\kappa(H)$ for the sparse $L$-periodic operator. -/
def sparseFloquetSpectrum (L : ℕ) (v : ℂ) (κ : ℝ) : Set ℂ :=
  floquetSpectrum (sparsePotentialFun L v) L κ

/-- Membership characterization for `sparseFloquetSpectrum`. -/
@[simp, grind =] lemma mem_sparseFloquetSpectrum_iff (L : ℕ) (v : ℂ) (κ : ℝ) (E : ℂ) :
    E ∈ sparseFloquetSpectrum L v κ ↔ discriminant L v E = (2 * Real.cos κ : ℂ) := by rfl

/-- One-step polynomial transfer matrix in $M_2(\mathbb{C}[X])$. -/
def stepTransferPoly (V : ℤ → ℂ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Matrix.of ![![X - C (V n), -1], ![1, 0]]

/-- Forward polynomial transfer matrix product in $M_2(\mathbb{C}[X])$. -/
def transferMatPosPoly (V : ℤ → ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | k + 1 => stepTransferPoly V (k + 1 : ℤ) * transferMatPosPoly V k

/-- Evaluation of `transferMatPosPoly` at `E : ℂ` equals `transferMatPos`. -/
lemma eval_transferMatPosPoly (V : ℤ → ℂ) (k : ℕ) (E : ℂ) (i j : Fin 2) :
    (transferMatPosPoly V k i j).eval E = transferMatPos V E k i j := by
  induction k generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [transferMatPosPoly, transferMatPos]
  | succ k ih =>
    simp only [transferMatPosPoly, transferMatPos, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, ih]
    fin_cases i <;> fin_cases j <;> simp [stepTransferPoly, stepTransfer]

/-- The Hill discriminant as a complex polynomial in $\mathbb{C}[X]$. -/
def hillDiscriminantPoly (V : ℤ → ℂ) (L : ℕ) : ℂ[X] :=
  (transferMatPosPoly V L).trace

/-- Definitional equality for `hillDiscriminantPoly`. -/
lemma hillDiscriminantPoly_def (V : ℤ → ℂ) (L : ℕ) :
    hillDiscriminantPoly V L = transferMatPosPoly V L 0 0 + transferMatPosPoly V L 1 1 :=
  Matrix.trace_fin_two _

/-- Polynomial evaluation of `hillDiscriminantPoly` equals `hillDiscriminant`. -/
@[simp, grind =] theorem eval_hillDiscriminantPoly (V : ℤ → ℂ) (L : ℕ) (E : ℂ) :
    (hillDiscriminantPoly V L).eval E = hillDiscriminant V L E := by
  rw [hillDiscriminantPoly_def, Polynomial.eval_add, eval_transferMatPosPoly,
    eval_transferMatPosPoly, hillDiscriminant_def, transferMat_natCast, Matrix.trace_fin_two]

/-- Polynomial discriminant for the sparse periodic potential. -/
def discriminantPoly (L : ℕ) (v : ℂ) : ℂ[X] :=
  hillDiscriminantPoly (sparsePotentialFun L v) L

/-- Polynomial evaluation of `discriminantPoly` equals `discriminant`. -/
@[simp, grind =] theorem eval_discriminantPoly (L : ℕ) (v E : ℂ) :
    (discriminantPoly L v).eval E = discriminant L v E :=
  eval_hillDiscriminantPoly (sparsePotentialFun L v) L E

private lemma coeff_X_sub_C_mul_complex {P : ℂ[X]} (c : ℂ) {d k : ℕ}
    (hP : ∀ m ≥ d, P.coeff m = 0) (hk : k ≥ d + 1) : ((X - C c) * P).coeff k = 0 := by
  rw [sub_mul, coeff_sub, coeff_C_mul, hP k (by omega)]
  cases k with
  | zero => omega
  | succ k => rw [coeff_X_mul, hP k (by omega), mul_zero, sub_zero]

private lemma transferMatPosPoly_degree_props (V : ℤ → ℂ) :
    ∀ L : ℕ, 1 ≤ L →
      (∀ k > L, (transferMatPosPoly V L 0 0).coeff k = 0) ∧
      (transferMatPosPoly V L 0 0).coeff L = 1 ∧
      (∀ k ≥ L, (transferMatPosPoly V L 0 1).coeff k = 0) ∧
      (∀ k ≥ L, (transferMatPosPoly V L 1 0).coeff k = 0) ∧
      (∀ k ≥ L, (transferMatPosPoly V L 1 1).coeff k = 0)
  | 0, h => by omega
  | 1, _ => by
    have h1 : transferMatPosPoly V 1 = stepTransferPoly V 1 := by simp [transferMatPosPoly]
    refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k _ ↦ ?_⟩
    · rw [h1]; simp only [stepTransferPoly, Matrix.of_apply, Matrix.cons_val_zero, coeff_sub,
        coeff_X, coeff_C]
      simp [show 1 ≠ k by omega, show k ≠ 0 by omega]
    · rw [h1]; simp [stepTransferPoly]
    · rw [h1]; simp only [stepTransferPoly, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_neg, coeff_one]
      simp [show k ≠ 0 by omega]
    · rw [h1]; simp only [stepTransferPoly, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, coeff_one]
      simp [show k ≠ 0 by omega]
    · rw [h1]; simp [stepTransferPoly]
  | L + 2, _ => by
    obtain ⟨h00_gt, h00_lead, h01, h10, h11⟩ :=
      transferMatPosPoly_degree_props V (L + 1) (by omega)
    set M := transferMatPosPoly V (L + 1)
    have hstep00 : transferMatPosPoly V (L + 2) 0 0 =
        (X - C (V (L + 2 : ℤ))) * M 0 0 - M 1 0 := by
      simp only [transferMatPosPoly, stepTransferPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, M]
      push_cast; ring
    have hstep01 : transferMatPosPoly V (L + 2) 0 1 =
        (X - C (V (L + 2 : ℤ))) * M 0 1 - M 1 1 := by
      simp only [transferMatPosPoly, stepTransferPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, M]
      push_cast; ring
    have hstep10 : transferMatPosPoly V (L + 2) 1 0 = M 0 0 := by
      simp [transferMatPosPoly, stepTransferPoly, Matrix.mul_apply, Fin.sum_univ_two, M]
    have hstep11 : transferMatPosPoly V (L + 2) 1 1 = M 0 1 := by
      simp [transferMatPosPoly, stepTransferPoly, Matrix.mul_apply, Fin.sum_univ_two, M]
    refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hstep00, coeff_sub,
        coeff_X_sub_C_mul_complex _ (d := L + 2) (fun m hm ↦ h00_gt m (by omega)) (by omega),
        h10 k (by omega), sub_zero]
    · rw [hstep00, coeff_sub, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
        h00_lead, h00_gt (L + 2) (by omega), h10 (L + 2) (by omega)]
      ring
    · rw [hstep01, coeff_sub, coeff_X_sub_C_mul_complex _ h01 hk, h11 k (by omega), sub_zero]
    · rw [hstep10]; exact h00_gt k (by omega)
    · rw [hstep11]; exact h01 k (by omega)

/-- For $1 \le L$, `hillDiscriminantPoly V L` has degree $L$. -/
theorem natDegree_hillDiscriminantPoly (V : ℤ → ℂ) {L : ℕ} (hL : 1 ≤ L) :
    (hillDiscriminantPoly V L).natDegree = L := by
  obtain ⟨h00_gt, h00_lead, _, _, h11⟩ := transferMatPosPoly_degree_props V L hL
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [hillDiscriminantPoly_def, coeff_add, h00_gt k hk, h11 k (by omega), add_zero]
  · rw [hillDiscriminantPoly_def, coeff_add, h00_lead, h11 L le_rfl, add_zero]; exact one_ne_zero

/-- For $1 \le L$, `hillDiscriminantPoly V L` is monic. -/
theorem monic_hillDiscriminantPoly (V : ℤ → ℂ) {L : ℕ} (hL : 1 ≤ L) :
    (hillDiscriminantPoly V L).Monic := by
  obtain ⟨_, h00_lead, _, _, h11⟩ := transferMatPosPoly_degree_props V L hL
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, natDegree_hillDiscriminantPoly V hL,
    hillDiscriminantPoly_def, coeff_add, h00_lead, h11 L le_rfl, add_zero]

/-- For $1 \le L$, `discriminantPoly L v` has degree $L$. -/
theorem natDegree_discriminantPoly {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (discriminantPoly L v).natDegree = L :=
  natDegree_hillDiscriminantPoly (sparsePotentialFun L v) hL

/-- For $1 \le L$, `discriminantPoly L v` is monic. -/
theorem monic_discriminantPoly {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (discriminantPoly L v).Monic :=
  monic_hillDiscriminantPoly (sparsePotentialFun L v) hL

/-- Bridge from `hillDiscriminant` to `JacobiOperator.floquetDiscriminant` for real $L$-periodic
potentials. -/
theorem hillDiscriminant_ofReal_eq_floquetDiscriminant {L : ℕ} {V : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (hV : JacobiOperator.IsPeriodicPotential L V) (E : ℂ) :
    hillDiscriminant (fun n ↦ (V n : ℂ)) L E =
      Polynomial.aeval E (JacobiOperator.floquetDiscriminant L V) := by
  rw [JacobiOperator.aeval_floquetDiscriminant]
  have hshift : ∀ k : ℕ,
      JacobiOperator.transferProd 1 (fun n ↦ V (n + 1)) E k =
        transferMatPos (fun n ↦ (V n : ℂ)) E k := fun k ↦ by
    induction k with
    | zero => simp [transferMatPos]
    | succ k ih =>
      rw [JacobiOperator.transferProd_succ, transferMatPos, ih]
      congr 1
      ext i j
      rw [JacobiOperator.transferStep_def, stepTransfer_def]
      fin_cases i <;> fin_cases j <;> simp
  have htrans :=
    JacobiOperator.floquetDiscriminant_translatePotential_one hV
  have hev := congrArg (Polynomial.aeval E) htrans
  simp only [JacobiOperator.aeval_floquetDiscriminant] at hev
  rw [← hev,
    show JacobiOperator.transferProd 1 (JacobiOperator.translatePotential 1 V : ℤ → ℝ) E L =
      JacobiOperator.transferProd 1 (fun n ↦ V (n + 1)) E L from rfl,
    hshift L, hillDiscriminant_def, transferMat_natCast]

/-- Specialization of the real-discriminant bridge to `sparsePotentialReal`. -/
theorem discriminant_ofReal_eq_floquetDiscriminant {L : ℕ} (hL : 1 ≤ L) (v : ℝ) (E : ℂ) :
    discriminant L (v : ℂ) E =
      Polynomial.aeval E (JacobiOperator.floquetDiscriminant L (sparsePotentialReal L v)) := by
  have heq : (fun n ↦ ((sparsePotentialReal L v n : ℝ) : ℂ)) = sparsePotentialFun L (v : ℂ) := by
    ext n
    simp [sparsePotentialRealFun, sparsePotentialFun]
    split_ifs <;> rfl
  rw [discriminant_def, ← heq]
  exact hillDiscriminant_ofReal_eq_floquetDiscriminant
    (isPeriodicPotential_sparsePotentialReal hL v) E

/-- Base formula $\Delta_1(E) = E - v$ for period $L = 1$. -/
@[simp] theorem discriminant_one (v E : ℂ) : discriminant 1 v E = E - v := by
  simp [discriminant, hillDiscriminant, transferMat, transferMatPos, stepTransfer,
    sparsePotentialFun]

/-- Base formula $\Delta_2(E) = E^2 - 2 - v E$ for period $L = 2$. -/
theorem discriminant_two (v E : ℂ) : discriminant 2 v E = E ^ 2 - 2 - v * E := by
  rw [discriminant_def, hillDiscriminant_def, transferMat_natCast,
    transferMatPos, transferMatPos, transferMatPos, Matrix.trace_fin_two]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, stepTransfer_apply_zero_zero, stepTransfer_apply_zero_one,
    stepTransfer_apply_one_zero, stepTransfer_apply_one_one, mul_one, mul_zero,
    add_zero, one_mul, zero_add]
  rw [show sparsePotentialFun 2 v 1 = 0 by
      simpa using sparsePotentialFun_of_pos_lt (L := 2) (k := 1) (by omega) (by omega) v,
    show sparsePotentialFun 2 v 2 = v by
      simpa using sparsePotentialFun_mul_period 2 v 1]
  ring

end Papers.arxiv_2211_03326
