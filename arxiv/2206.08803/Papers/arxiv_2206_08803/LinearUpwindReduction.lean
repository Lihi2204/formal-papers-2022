module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Shaoshuai Chu, Michael
   Herty, Alexander Kurganov, Maria Lukacova-Medvidova, "Local Characteristic Decomposition
   Based Central-Upwind Scheme", arXiv:2206.08803, https://arxiv.org/abs/2206.08803, DOI:
   https://doi.org/10.1016/j.jcp.2022.111718. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08803.CentralUpwind1D

/-!
# Reduction of the 1-D LCD-Based Central-Upwind Scheme to the Upwind Scheme

Formalization of Lemma 3.9 and equations `(3.10)`–`(3.12)` from Section 3 of
Chertock, Chu, Herty, Kurganov, and Lukáčová-Medviďová (`arXiv:2206.08803`), proving that for a
1-D linear hyperbolic system $\mathbf{U}_t + A\mathbf{U}_x = \mathbf{0}$ with constant
diagonalizable coefficient matrix $A$, the 1-D LCD-based central-upwind scheme reduces identically
to the second-order semi-discrete upwind scheme.

## Main declarations

- `Papers.arxiv_2206_08803.posPartEig`, `Papers.arxiv_2206_08803.negPartEig`,
  `Papers.arxiv_2206_08803.fluxSplitPlus`, `Papers.arxiv_2206_08803.fluxSplitMinus`,
  `Papers.arxiv_2206_08803.fluxSplitPlus_add_fluxSplitMinus`: positive/negative eigenvalue
  matrices $\Lambda^\pm = \mathrm{diag}(\max\{\lambda_i, 0\}),\,
  \mathrm{diag}(\min\{\lambda_i, 0\})$ and flux-splitting matrices $A^\pm = R\Lambda^\pm R^{-1}$
  satisfying $A^+ + A^- = A$.
- `Papers.arxiv_2206_08803.upwindFlux1D`, `Papers.arxiv_2206_08803.upwindSemiDiscreteRhs1D`:
  second-order semi-discrete upwind numerical flux $\bm{\mathcal{F}}^{\mathrm{up}}_{j+1/2} =
  A^+\mathbf{U}^-_{j+1/2} + A^-\mathbf{U}^+_{j+1/2}$ and semi-discrete scheme.
- `Papers.arxiv_2206_08803.lcdDiffusion1D_linear_eq`,
  `Papers.arxiv_2206_08803.lcdFlux1D_linear_eq_upwindFlux1D`,
  `Papers.arxiv_2206_08803.lcdSemiDiscreteRhs1D_linear_eq_upwind`: exact reduction of the
  1-D LCD numerical diffusion, numerical flux, and semi-discrete scheme to the second-order
  semi-discrete upwind scheme on linear constant-coefficient systems.
- `Papers.arxiv_2206_08803.lcdFlux1D_linear_ne_upwind_of_le_eps`,
  `Papers.arxiv_2206_08803.lcdFlux1D_linear_ne_upwind_of_pos_eps`: sharpness witnesses showing
  that for any $\varepsilon > 0$ (including $\varepsilon = 10^{-10}$) and $0 < |\lambda_i| \le
  \varepsilon$, the desingularization cutoff zeroes out the $i$-th characteristic diffusion weight.
- `Papers.arxiv_2206_08803.lcdDiagM_linear_ne_minSign`: counterexample showing the sign error
  in `(3.10)` and the unnumbered display after `(3.11)` when $\lambda_i < 0$.
- `Papers.arxiv_2206_08803.lcd_linear_reduction_intended_domain_witness`: standing-hypothesis
  non-vacuity witness on a concrete $2 \times 2$ strictly hyperbolic system with eigenvalues
  $\lambda_0 = -1 < 0 < \lambda_1 = 2$ and $\varepsilon = 10^{-10}$.

## Source correspondence

- `Chertock-Chu-Herty-Kurganov-Lukacova.tex`:
  - Eq. `(1.2)` & Eq. `(3.9)`: linear flux $\mathbf{F}(\mathbf{U}) = A\mathbf{U}$.
  - Lemma `\label{3.9}` & Eqs. `(3.10)`–`(3.12)`: `lcdDiffusion1D_linear_eq`,
    `lcdFlux1D_linear_eq_upwindFlux1D`, `lcdSemiDiscreteRhs1D_linear_eq_upwind`.

## Formalization notes

- In Lemma `\label{3.9}` (`Chertock-Chu-Herty-Kurganov-Lukacova.tex:473–480`), the desingularization
  parameter $\varepsilon \ge 0$ from `(3.8)` must satisfy $\varepsilon < |\lambda_i|$ for every
  nonzero $\lambda_i$; otherwise modes with $0 < |\lambda_i| \le \varepsilon$ are zeroed out by
  the desingularization cutoff (`lcdFlux1D_linear_ne_upwind_of_pos_eps`).
- In `(3.10)` (`Chertock-Chu-Herty-Kurganov-Lukacova.tex:486`) and the display after `(3.11)`
  (line `509`), the diagonal matrix $M$ is written as $\mathrm{diag}(\min\{\mathrm{sign}(\lambda_i),
  0\})$ and $\Lambda^- = M\Lambda$, whereas `(3.8)` yields $M^{\mathrm{LCD}}_i =
  -\min\{\mathrm{sign}(\lambda_i), 0\} = +1$ for $\lambda_i < 0$ and $\Lambda^- =
  M^{\mathrm{LCD}}\Lambda = (-M)\Lambda$ (`lcdDiagM_linear_ne_minSign`).
-/

@[expose] public section

namespace Papers.arxiv_2206_08803

section EigenvalueSplitting

/-- Diagonal matrix $\Lambda^+ = \mathrm{diag}(\max\{\lambda_1, 0\}, \ldots, \max\{\lambda_d, 0\})$
of positive eigenvalue parts. -/
noncomputable def posPartEig {d : ℕ} (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ max (lam i) 0

/-- Diagonal matrix $\Lambda^- = \mathrm{diag}(\min\{\lambda_1, 0\}, \ldots, \min\{\lambda_d, 0\})$
of negative eigenvalue parts. -/
noncomputable def negPartEig {d : ℕ} (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ min (lam i) 0

theorem posPartEig_def {d : ℕ} (lam : Fin d → ℝ) :
    posPartEig lam = Matrix.diagonal fun i ↦ max (lam i) 0 := rfl

theorem negPartEig_def {d : ℕ} (lam : Fin d → ℝ) :
    negPartEig lam = Matrix.diagonal fun i ↦ min (lam i) 0 := rfl

/-- Decomposition $\Lambda^+ + \Lambda^- = \mathrm{diag}(\lambda_1, \ldots, \lambda_d)$. -/
theorem posPartEig_add_negPartEig {d : ℕ} (lam : Fin d → ℝ) :
    posPartEig lam + negPartEig lam = Matrix.diagonal lam := by
  ext i j
  simp only [posPartEig_def, negPartEig_def, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Right-going matrix part $A^+ = R \Lambda^+ R^{-1}$. -/
noncomputable def fluxSplitPlus {d : ℕ} (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  R * posPartEig lam * Rinv

/-- Left-going matrix part $A^- = R \Lambda^- R^{-1}$. -/
noncomputable def fluxSplitMinus {d : ℕ} (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  R * negPartEig lam * Rinv

theorem fluxSplitPlus_def {d : ℕ} (R Rinv : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    fluxSplitPlus R Rinv lam = R * posPartEig lam * Rinv := rfl

theorem fluxSplitMinus_def {d : ℕ} (R Rinv : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    fluxSplitMinus R Rinv lam = R * negPartEig lam * Rinv := rfl

/-- Exact flux splitting $A^+ + A^- = A$ whenever $R^{-1} A R = \mathrm{diag}(\lambda)$ and
$R R^{-1} = I$. -/
theorem fluxSplitPlus_add_fluxSplitMinus {d : ℕ} {A R Rinv : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hInv : R * Rinv = 1) (hDiag : Rinv * A * R = Matrix.diagonal lam) :
    fluxSplitPlus R Rinv lam + fluxSplitMinus R Rinv lam = A := by
  rw [fluxSplitPlus_def, fluxSplitMinus_def, ← Matrix.add_mul, ← Matrix.mul_add,
    posPartEig_add_negPartEig, ← hDiag]
  calc
    R * (Rinv * A * R) * Rinv = (R * Rinv) * A * (R * Rinv) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [hInv, Matrix.one_mul, Matrix.mul_one]

/-- Second-order semi-discrete upwind numerical flux
$\bm{\mathcal{F}}^{\mathrm{up}}_{j+1/2} = A^+\mathbf{U}^-_{j+1/2} + A^-\mathbf{U}^+_{j+1/2}$. -/
def upwindFlux1D {d : ℕ} (APlus AMinus : Matrix (Fin d) (Fin d) ℝ)
    (uMinus uPlus : Fin d → ℝ) : Fin d → ℝ :=
  APlus.mulVec uMinus + AMinus.mulVec uPlus

theorem upwindFlux1D_def {d : ℕ} (APlus AMinus : Matrix (Fin d) (Fin d) ℝ)
    (uMinus uPlus : Fin d → ℝ) :
    upwindFlux1D APlus AMinus uMinus uPlus = APlus.mulVec uMinus + AMinus.mulVec uPlus := rfl

/-- Second-order semi-discrete upwind ODE right-hand side
$-\frac{\bm{\mathcal{F}}^{\mathrm{up}}_{j+1/2} -
\bm{\mathcal{F}}^{\mathrm{up}}_{j-1/2}}{\Delta x}$. -/
noncomputable def upwindSemiDiscreteRhs1D {d : ℕ} (dx : ℝ)
    (upwindFlux : ℤ → (Fin d → ℝ)) (j : ℤ) : Fin d → ℝ :=
  semiDiscreteRhs1D dx upwindFlux j

theorem upwindSemiDiscreteRhs1D_def {d : ℕ} (dx : ℝ)
    (upwindFlux : ℤ → (Fin d → ℝ)) (j : ℤ) :
    upwindSemiDiscreteRhs1D dx upwindFlux j = semiDiscreteRhs1D dx upwindFlux j := rfl

end EigenvalueSplitting

section Lemma39

private lemma charSpeedPlus1D_self (x : ℝ) : charSpeedPlus1D x x = max x 0 := by
  rw [charSpeedPlus1D_def]
  rcases le_total x 0 with hx | hx <;> simp [hx]

private lemma charSpeedMinus1D_self (x : ℝ) : charSpeedMinus1D x x = min x 0 := by
  rw [charSpeedMinus1D_def]
  rcases le_total x 0 with hx | hx <;> simp [hx]

private lemma scalar_lcd_diag_identities {eps x : ℝ} (heps0 : 0 ≤ eps)
    (heps : x ≠ 0 → eps < |x|) :
    (lcdCoeffTriple eps (charSpeedPlus1D x x) (charSpeedMinus1D x x)).1 * x = max x 0 ∧
      (lcdCoeffTriple eps (charSpeedPlus1D x x) (charSpeedMinus1D x x)).2.1 * x = min x 0 ∧
      (lcdCoeffTriple eps (charSpeedPlus1D x x) (charSpeedMinus1D x x)).2.2 = 0 := by
  rw [charSpeedPlus1D_self, charSpeedMinus1D_self, lcdCoeffTriple_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : max x 0 = 0 := max_eq_right hx.le
    have hneg : min x 0 = x := min_eq_left hx.le
    have habs : |x| = -x := abs_of_neg hx
    have hlt : eps < -x := by linarith [heps hx.ne]
    have hne : -x ≠ 0 := neg_ne_zero.mpr hx.ne
    simp [hpos, hneg, hlt, div_self hne]
  · have hnot : ¬ (eps < 0) := not_lt.mpr heps0
    simp [hnot]
  · have hpos : max x 0 = x := max_eq_left hx.le
    have hneg : min x 0 = 0 := min_eq_right hx.le
    have habs : |x| = x := abs_of_pos hx
    have hlt : eps < x := by linarith [heps hx.ne']
    have hne : x ≠ 0 := hx.ne'
    simp [hpos, hneg, hlt, div_self hne]

/-- Diagonal matrix identities for the 1-D LCD-based central-upwind scheme on a
constant-coefficient linear system: $Q^{\mathrm{LCD}} = 0$,
$P^{\mathrm{LCD}} \Lambda = \Lambda^+$, and $M^{\mathrm{LCD}} \Lambda = \Lambda^-$. -/
theorem lcdDiag_linear_identities {d : ℕ} {eps : ℝ} (lam : Fin d → ℝ)
    (heps0 : 0 ≤ eps) (heps : ∀ i, lam i ≠ 0 → eps < |lam i|) :
    let lamPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    lcdDiagQ eps lamPlus lamMinus = 0 ∧
      lcdDiagP eps lamPlus lamMinus * Matrix.diagonal lam = posPartEig lam ∧
      lcdDiagM eps lamPlus lamMinus * Matrix.diagonal lam = negPartEig lam := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [lcdDiagQ_def, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with h
    · subst h; exact (scalar_lcd_diag_identities heps0 (heps i)).2.2
    · rfl
  · ext i j
    simp only [lcdDiagP_def, posPartEig_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; exact (scalar_lcd_diag_identities heps0 (heps i)).1
    · rfl
  · ext i j
    simp only [lcdDiagM_def, negPartEig_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; exact (scalar_lcd_diag_identities heps0 (heps i)).2.1
    · rfl

/-- For $\mathbf{F}(\mathbf{U}) = A\mathbf{U}$ with
$R^{-1} A R = \mathrm{diag}(\lambda_1, \ldots, \lambda_d)$, the 1-D LCD numerical diffusion
reduces to
$\mathbf{D}^{\mathrm{LCD}}_{j+1/2} = R\Lambda^+\bigl(\bm{\Gamma}^-_{j+1/2} -
\frac{\bm{\Gamma}_j + \bm{\Gamma}_{j+1}}{2}\bigr) +
R\Lambda^-\bigl(\bm{\Gamma}^+_{j+1/2} - \frac{\bm{\Gamma}_j + \bm{\Gamma}_{j+1}}{2}\bigr)$. -/
theorem lcdDiffusion1D_linear_eq {d : ℕ} {A R Rinv : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {eps : ℝ}
    (heps0 : 0 ≤ eps) (heps : ∀ i, lam i ≠ 0 → eps < |lam i|)
    (hInv1 : R * Rinv = 1) (hDiag : Rinv * A * R = Matrix.diagonal lam)
    (uCellL uCellR uMinus uPlus : Fin d → ℝ) :
    let lamPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    let gammaL := Rinv.mulVec uCellL
    let gammaR := Rinv.mulVec uCellR
    let gammaMinus := Rinv.mulVec uMinus
    let gammaPlus := Rinv.mulVec uPlus
    lcdDiffusion1D (fun V ↦ A.mulVec V) R Rinv eps lamPlus lamMinus
        uCellL uCellR uMinus uPlus gammaMinus gammaPlus =
      (R * posPartEig lam).mulVec (gammaMinus - (1 / 2 : ℝ) • (gammaL + gammaR)) +
        (R * negPartEig lam).mulVec (gammaPlus - (1 / 2 : ℝ) • (gammaL + gammaR)) := by
  dsimp only
  obtain ⟨hQ, hP, hM⟩ := lcdDiag_linear_identities lam heps0 heps
  have hAR : Rinv * A = Matrix.diagonal lam * Rinv := by
    calc
      Rinv * A = (Rinv * A) * (R * Rinv) := by rw [hInv1, Matrix.mul_one]
      _ = (Rinv * A * R) * Rinv := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam * Rinv := by rw [hDiag]
  have hDiffChar : ∀ V : Fin d → ℝ,
      Rinv.mulVec (A.mulVec V - (1 / 2 : ℝ) • (A.mulVec uCellL + A.mulVec uCellR)) =
        (Matrix.diagonal lam).mulVec
          (Rinv.mulVec V - (1 / 2 : ℝ) • (Rinv.mulVec uCellL + Rinv.mulVec uCellR)) := by
    intro V
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAR]
  rw [lcdDiffusion1D_def]
  dsimp only
  rw [hQ, Matrix.mul_zero, Matrix.zero_mulVec, add_zero]
  have hTerm1 :
      (R * lcdDiagP eps (fun i ↦ charSpeedPlus1D (lam i) (lam i))
        (fun i ↦ charSpeedMinus1D (lam i) (lam i)) * Rinv).mulVec
        (A.mulVec uMinus - (1 / 2 : ℝ) • (A.mulVec uCellL + A.mulVec uCellR)) =
      (R * posPartEig lam).mulVec
        (Rinv.mulVec uMinus - (1 / 2 : ℝ) • (Rinv.mulVec uCellL + Rinv.mulVec uCellR)) := by
    rw [← Matrix.mulVec_mulVec, hDiffChar uMinus, Matrix.mulVec_mulVec, Matrix.mul_assoc, hP]
  have hTerm2 :
      (R * lcdDiagM eps (fun i ↦ charSpeedPlus1D (lam i) (lam i))
        (fun i ↦ charSpeedMinus1D (lam i) (lam i)) * Rinv).mulVec
        (A.mulVec uPlus - (1 / 2 : ℝ) • (A.mulVec uCellL + A.mulVec uCellR)) =
      (R * negPartEig lam).mulVec
        (Rinv.mulVec uPlus - (1 / 2 : ℝ) • (Rinv.mulVec uCellL + Rinv.mulVec uCellR)) := by
    rw [← Matrix.mulVec_mulVec, hDiffChar uPlus, Matrix.mulVec_mulVec, Matrix.mul_assoc, hM]
  rw [hTerm1, hTerm2]

/-- For a linear flux $\mathbf{F}(\mathbf{U}) = A\mathbf{U}$ with constant diagonalizable matrix
$A$ ($R^{-1} A R = \mathrm{diag}(\lambda_1, \ldots, \lambda_d)$), the 1-D LCD-based central-upwind
numerical flux coincides identically with the second-order semi-discrete upwind flux
$\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2} = A^+\mathbf{U}^-_{j+1/2} + A^-\mathbf{U}^+_{j+1/2}$. -/
theorem lcdFlux1D_linear_eq_upwindFlux1D {d : ℕ} {A R Rinv : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {eps : ℝ}
    (heps0 : 0 ≤ eps) (heps : ∀ i, lam i ≠ 0 → eps < |lam i|)
    (hInv1 : R * Rinv = 1) (hDiag : Rinv * A * R = Matrix.diagonal lam)
    (uCellL uCellR uMinus uPlus : Fin d → ℝ) :
    let lamPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    lcdFlux1D (fun V ↦ A.mulVec V) R Rinv eps lamPlus lamMinus
        uCellL uCellR uMinus uPlus (Rinv.mulVec uMinus) (Rinv.mulVec uPlus) =
      upwindFlux1D (fluxSplitPlus R Rinv lam) (fluxSplitMinus R Rinv lam) uMinus uPlus := by
  dsimp only
  rw [lcdFlux1D_def, lcdDiffusion1D_linear_eq heps0 heps hInv1 hDiag]
  have hSplit := fluxSplitPlus_add_fluxSplitMinus hInv1 hDiag
  have hA_avg : (1 / 2 : ℝ) • (A.mulVec uCellL + A.mulVec uCellR) =
      (fluxSplitPlus R Rinv lam).mulVec ((1 / 2 : ℝ) • (uCellL + uCellR)) +
        (fluxSplitMinus R Rinv lam).mulVec ((1 / 2 : ℝ) • (uCellL + uCellR)) := by
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_smul, ← hSplit, Matrix.add_mulVec]
  have hPos : (R * posPartEig lam).mulVec
      (Rinv.mulVec uMinus - (1 / 2 : ℝ) • (Rinv.mulVec uCellL + Rinv.mulVec uCellR)) =
      (fluxSplitPlus R Rinv lam).mulVec (uMinus - (1 / 2 : ℝ) • (uCellL + uCellR)) := by
    symm
    rw [fluxSplitPlus_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  have hNeg : (R * negPartEig lam).mulVec
      (Rinv.mulVec uPlus - (1 / 2 : ℝ) • (Rinv.mulVec uCellL + Rinv.mulVec uCellR)) =
      (fluxSplitMinus R Rinv lam).mulVec (uPlus - (1 / 2 : ℝ) • (uCellL + uCellR)) := by
    symm
    rw [fluxSplitMinus_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  rw [hA_avg, hPos, hNeg, upwindFlux1D_def]
  simp only [Matrix.mulVec_sub]
  abel

/-- Full semi-discrete equivalence: coupled with the 1-D LCD piecewise linear reconstruction
(`lcdStateLeft1D`, `lcdStateRight1D`), the 1-D LCD-based central-upwind ODE right-hand side
`lcdSemiDiscreteRhs1D` on $\mathbf{U}_t + A\mathbf{U}_x = \mathbf{0}$ equals the second-order
semi-discrete upwind ODE right-hand side `upwindSemiDiscreteRhs1D`. -/
theorem lcdSemiDiscreteRhs1D_linear_eq_upwind {d : ℕ} {A R Rinv : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {eps dx : ℝ}
    (heps0 : 0 ≤ eps) (heps : ∀ i, lam i ≠ 0 → eps < |lam i|)
    (hInv1 : R * Rinv = 1) (hDiag : Rinv * A * R = Matrix.diagonal lam)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    let lamPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    let uMinus := fun m ↦ lcdStateLeft1D dx R Rinv Ubar m
    let uPlus := fun m ↦ lcdStateRight1D dx R Rinv Ubar m
    lcdSemiDiscreteRhs1D dx
        (fun m ↦ lcdFlux1D (fun V ↦ A.mulVec V) R Rinv eps lamPlus lamMinus
          (Ubar m) (Ubar (m + 1)) (uMinus m) (uPlus m)
          (lcdCharLeft1D dx Rinv Ubar m) (lcdCharRight1D dx Rinv Ubar m)) j =
      upwindSemiDiscreteRhs1D dx
        (fun m ↦ upwindFlux1D (fluxSplitPlus R Rinv lam) (fluxSplitMinus R Rinv lam)
          (uMinus m) (uPlus m)) j := by
  dsimp only
  have hInv2 : Rinv * R = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin d) (Fin d) ℝ rfl).mp hInv1
  rw [lcdSemiDiscreteRhs1D_def, upwindSemiDiscreteRhs1D_def, semiDiscreteRhs1D_def]
  have hflux : ∀ m : ℤ,
      lcdFlux1D (fun V ↦ A.mulVec V) R Rinv eps
        (fun i ↦ charSpeedPlus1D (lam i) (lam i)) (fun i ↦ charSpeedMinus1D (lam i) (lam i))
        (Ubar m) (Ubar (m + 1)) (lcdStateLeft1D dx R Rinv Ubar m)
        (lcdStateRight1D dx R Rinv Ubar m)
        (lcdCharLeft1D dx Rinv Ubar m) (lcdCharRight1D dx Rinv Ubar m) =
      upwindFlux1D (fluxSplitPlus R Rinv lam) (fluxSplitMinus R Rinv lam)
        (lcdStateLeft1D dx R Rinv Ubar m) (lcdStateRight1D dx R Rinv Ubar m) := by
    intro m
    rw [← mulVec_lcdStateLeft1D hInv2 Ubar m, ← mulVec_lcdStateRight1D hInv2 Ubar m]
    exact lcdFlux1D_linear_eq_upwindFlux1D heps0 heps hInv1 hDiag
      (Ubar m) (Ubar (m + 1)) (lcdStateLeft1D dx R Rinv Ubar m) (lcdStateRight1D dx R Rinv Ubar m)
  rw [hflux j, hflux (j - 1)]

/-- Universal sharpness witness for the desingularization hypothesis in the linear upwind
reduction: for every $\varepsilon > 0$ (including $\varepsilon = 10^{-10}$), choosing $d = 1$ and
$A = [\varepsilon]$ ($0 < |\lambda_0| = \varepsilon$) causes the desingularization cutoff to zero
out the diffusion, so `lcdFlux1D` evaluates to the centered average $\varepsilon \ne 0$ rather
than the upwind flux $0$. -/
theorem lcdFlux1D_linear_ne_upwind_of_pos_eps {eps : ℝ} (heps : 0 < eps) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ eps
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := fun _ ↦ eps
    let uL : Fin 1 → ℝ := fun _ ↦ 0
    let uR : Fin 1 → ℝ := fun _ ↦ 2
    let uMinus : Fin 1 → ℝ := fun _ ↦ 0
    let uPlus : Fin 1 → ℝ := fun _ ↦ 2
    lcdFlux1D (fun V ↦ A.mulVec V) R R eps
        (fun i ↦ charSpeedPlus1D (lam i) (lam i)) (fun i ↦ charSpeedMinus1D (lam i) (lam i))
        uL uR uMinus uPlus uMinus uPlus ≠
      upwindFlux1D (fluxSplitPlus R R lam) (fluxSplitMinus R R lam) uMinus uPlus := by
  dsimp only
  intro hEq
  have h0 := congr_fun hEq (0 : Fin 1)
  have hmax : charSpeedPlus1D eps eps = eps := by
    rw [charSpeedPlus1D_def]; simp [heps.le]
  have hmin : charSpeedMinus1D eps eps = 0 := by
    rw [charSpeedMinus1D_def]; simp [heps.le]
  have hcoeff : lcdCoeffTriple eps (charSpeedPlus1D eps eps) (charSpeedMinus1D eps eps) =
      (0, 0, 0) := by
    rw [hmax, hmin, lcdCoeffTriple_def, sub_zero]
    simp
  have hmin0 : min eps 0 = 0 := min_eq_right heps.le
  rw [lcdFlux1D_def, lcdDiffusion1D_def, lcdDiagP_def, lcdDiagM_def, lcdDiagQ_def,
    upwindFlux1D_def, fluxSplitPlus_def, fluxSplitMinus_def, negPartEig_def,
    hcoeff, hmin0] at h0
  simp only [Matrix.diagonal_zero, Matrix.zero_mul, Matrix.zero_mulVec, add_zero, Matrix.mulVec,
    dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add] at h0
  linarith

/-- Concrete sharpness witness for the desingularization hypothesis at $A = [1/2]$,
$\varepsilon = 1$. -/
theorem lcdFlux1D_linear_ne_upwind_of_le_eps :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let uL : Fin 1 → ℝ := fun _ ↦ 0
    let uR : Fin 1 → ℝ := fun _ ↦ 2
    let uMinus : Fin 1 → ℝ := fun _ ↦ 0
    let uPlus : Fin 1 → ℝ := fun _ ↦ 2
    lcdFlux1D (fun V ↦ A.mulVec V) R R 1
        (fun i ↦ charSpeedPlus1D (lam i) (lam i)) (fun i ↦ charSpeedMinus1D (lam i) (lam i))
        uL uR uMinus uPlus uMinus uPlus ≠
      upwindFlux1D (fluxSplitPlus R R lam) (fluxSplitMinus R R lam) uMinus uPlus := by
  dsimp only
  intro hEq
  have h0 := congr_fun hEq (0 : Fin 1)
  simp only [lcdFlux1D_def, lcdDiffusion1D_def, lcdDiagP_def, lcdDiagM_def, lcdDiagQ_def,
    lcdCoeffTriple_def, charSpeedPlus1D_def, charSpeedMinus1D_def, upwindFlux1D_def,
    fluxSplitPlus_def, fluxSplitMinus_def, posPartEig_def, negPartEig_def, Matrix.mulVec,
    dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
  norm_num at h0

/-- Counterexample demonstrating the sign discrepancy in `(3.10)` and the display after `(3.11)`
(`Chertock-Chu-Herty-Kurganov-Lukacova.tex:486,509`): for $d = 1$, $\lambda_0 = -1$, and
$\varepsilon = 0$, `(3.8)` gives $M^{\mathrm{LCD}} = [1]$ and $M^{\mathrm{LCD}}\Lambda = [-1] =
\Lambda^-$, whereas $\mathrm{diag}(\min\{\mathrm{sign}(\lambda_0), 0\}) = [-1]$ satisfies
$[-1]\Lambda = [1] \neq \Lambda^-$. -/
theorem lcdDiagM_linear_ne_minSign :
    let lam : Fin 1 → ℝ := fun _ ↦ (-1 : ℝ)
    let lamPlus : Fin 1 → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin 1 → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    let MPrinted : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.diagonal fun i ↦ if lam i < 0 then (-1 : ℝ) else 0
    lcdDiagM 0 lamPlus lamMinus ≠ MPrinted ∧
      MPrinted * Matrix.diagonal lam ≠ negPartEig lam := by
  dsimp only
  constructor
  · intro hEq
    have h0 := congr_fun (congr_fun hEq 0) 0
    simp only [lcdDiagM_def, lcdCoeffTriple_def, charSpeedPlus1D_def, charSpeedMinus1D_def,
      Matrix.diagonal_apply] at h0
    norm_num at h0
  · intro hEq
    have h0 := congr_fun (congr_fun hEq 0) 0
    simp only [negPartEig_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply] at h0
    norm_num at h0

/-- Non-vacuity witness for the intended domain of the linear upwind reduction: on the concrete
$2 \times 2$ strictly hyperbolic system with eigenvalues $\lambda_0 = -1 < 0 < \lambda_1 = 2$,
desingularization parameter $\varepsilon = 10^{-10}$, non-diagonal eigenvector matrix
$R = \begin{pmatrix} 1 & 1 \\ -1 & 2 \end{pmatrix}$, explicit inverse
$R^{-1} = \begin{pmatrix} 2/3 & -1/3 \\ 1/3 & 1/3 \end{pmatrix}$, and
$A = R\,\mathrm{diag}(-1, 2)\,R^{-1}$, all hypotheses of `lcdFlux1D_linear_eq_upwindFlux1D`
hold simultaneously and `lcdFlux1D` equals `upwindFlux1D`. -/
theorem lcd_linear_reduction_intended_domain_witness :
    let eps : ℝ := (10 : ℝ) ^ (-10 : ℤ)
    let lam : Fin 2 → ℝ := ![-1, 2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 2]
    let Rinv : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, -1 / 3; 1 / 3, 1 / 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := R * Matrix.diagonal lam * Rinv
    let lamPlus : Fin 2 → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin 2 → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    (0 ≤ eps) ∧
      (∀ i, lam i ≠ 0 → eps < |lam i|) ∧
      (R * Rinv = 1) ∧
      (Rinv * A * R = Matrix.diagonal lam) ∧
      (∀ uCellL uCellR uMinus uPlus : Fin 2 → ℝ,
        lcdFlux1D (fun V ↦ A.mulVec V) R Rinv eps lamPlus lamMinus
            uCellL uCellR uMinus uPlus (Rinv.mulVec uMinus) (Rinv.mulVec uPlus) =
          upwindFlux1D (fluxSplitPlus R Rinv lam) (fluxSplitMinus R Rinv lam) uMinus uPlus) := by
  dsimp only
  have heps0 : (0 : ℝ) ≤ (10 : ℝ) ^ (-10 : ℤ) := by positivity
  have heps : ∀ i : Fin 2, (![-1, 2] : Fin 2 → ℝ) i ≠ 0 →
      (10 : ℝ) ^ (-10 : ℤ) < |((![-1, 2] : Fin 2 → ℝ) i)| := by
    intro i _
    fin_cases i <;> norm_num
  have hInv1 : (!![(1 : ℝ), 1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![2 / 3, -1 / 3; 1 / 3, 1 / 3] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hInv2 : (!![(2 / 3 : ℝ), -1 / 3; 1 / 3, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1, 1; -1, 2] = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin 2) (Fin 2) ℝ rfl).mp hInv1
  have hDiag : (!![(2 / 3 : ℝ), -1 / 3; 1 / 3, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![1, 1; -1, 2] * Matrix.diagonal (![-1, 2] : Fin 2 → ℝ) *
        !![2 / 3, -1 / 3; 1 / 3, 1 / 3]) *
      !![1, 1; -1, 2] = Matrix.diagonal (![-1, 2] : Fin 2 → ℝ) := by
    calc
      _ = ((!![(2 / 3 : ℝ), -1 / 3; 1 / 3, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) *
            !![1, 1; -1, 2]) * Matrix.diagonal (![-1, 2] : Fin 2 → ℝ) *
            (!![2 / 3, -1 / 3; 1 / 3, 1 / 3] * !![1, 1; -1, 2]) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (![-1, 2] : Fin 2 → ℝ) := by
          rw [hInv2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨heps0, heps, hInv1, hDiag, ?_⟩
  intro uCellL uCellR uMinus uPlus
  exact lcdFlux1D_linear_eq_upwindFlux1D heps0 heps hInv1 hDiag uCellL uCellR uMinus uPlus

end Lemma39

end Papers.arxiv_2206_08803
