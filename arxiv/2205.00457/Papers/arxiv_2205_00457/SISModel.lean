module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Takashi Komatsu, Norio Konno,
   Iwao Sato, "Metzler/Zeta Correspondence", arXiv:2205.00457, https://arxiv.org/abs/2205.00457,
   DOI: https://doi.org/10.1016/j.disc.2023.113418. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.HashimotoMatrix
public import PaperLib.Combinatorics.SpectralGraph.IharaZeta
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectrum
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2205_00457.MetzlerDeterminant

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ihara–Hashimoto–Bass Bridge (Theorem 1) and Stochastic SIS CTMC Bound (Theorem 3)

This module formalizes Section 2 (`main.tex:200–222`) and Section 4 (`main.tex:314–389`) of
Ide, Komatsu, Konno, and Sato, *Metzler/Zeta Correspondence* (`arXiv:2205.00457`):

1. **Section 2 Ihara–Hashimoto–Bass determinant bridge (Theorem 1)**:
   bridges the Ihara–Selberg zeta series $\mathbf{Z}(G, X)$, its convergent complex Euler product
   $\prod_{[C]} (1 - u^{|C|})^{-1}$, the dart adjacency matrix $\mathbf{B}(G)$, the dart reversal
   involution $\mathbf{J}_0(G) = \mathbf{B}(G) \circ \mathbf{B}(G)^T$, and the edge matrix
   $\mathbf{B}(G) - \mathbf{J}_0(G)$ of a finite simple graph $G$ to Bass's vertex determinant
   $(1 - u^2)^{|E| - |V|} \det(I_N - u A(G) + u^2(D_G - I_N))$.
2. **Section 4 Stochastic SIS continuous-time Markov chain on $\{0, 1\}^V$ (`V → Bool`)**:
   constructs the genuine $2^N$-state Markov generator $Q_{\mathrm{SIS}}$ for the inhomogeneous
   SIS process with recovery rates $(\delta_v)_{v \in V}$ and infection rates
   $(\beta_e)_{e \in A(D)}$, proves `Matrix.IsMarkovGenerator Q_SIS`, derives Kolmogorov's
   forward expectation ODE, establishes the exact marginal vertex infection ODE and the
   Masuda–Preciado–Ogura arc pair differential inequality against `sisMetzlerMatrix D δ β`,
   and proves **Theorem 3**:
   $$\gamma \ge -\lambda_{\max}(\mathcal{A}).$$

## Main declarations

- `theorem1_dartInvMatrix_eq_hadamard`, `theorem1_edgeMatrix_eq`,
  `theorem1_iharaZetaSeries_mul_det`, `theorem1_hasProd_ihara_zeta`,
  `theorem1_hasProd_ihara_zeta_bass`, `theorem1_ihara_hashimoto_bass`,
  `theorem1_ihara_hashimoto_bass_of_isUnit`, `theorem1_ihara_hashimoto_bass_of_card_le`:
  Section 2 Theorem 1 bridge.
- `sisFlipRate`, `sisGenerator`, `isMarkovGenerator_sisGenerator`: the $2^N$-state SIS CTMC
  rate matrix and proof that it is a conservative Markov generator.
- `sisStateDist`, `sisExpectation`, `sisInfProb`, `sisArcSusceptiblePairProb`, `sisMomentVec`:
  exact CTMC state distribution, vertex infection marginals, and infected–susceptible arc
  pair marginals.
- `hasDerivAt_sisInfProb`, `sisMomentDeriv_le_sisMetzlerMatrix_mulVec`: exact vertex marginal
  ODE and Masuda–Preciado–Ogura Metzler differential inequality.
- `allInfectedDist`, `sisDecayRate`, `theorem3_sis_decayRate_ge_neg_spectralAbscissa`:
  all-infected initial state, exponential decay rate $\gamma$, and Theorem 3 lower bound
  $-\lambda_{\max}(\mathcal{A}) \le \gamma$.

## Source correspondence

- `main.tex`:
  - Section 2 (lines 200–222): `theorem1_dartInvMatrix_eq_hadamard`, `theorem1_edgeMatrix_eq`,
    `theorem1_iharaZetaSeries_mul_det`, `theorem1_hasProd_ihara_zeta`,
    `theorem1_hasProd_ihara_zeta_bass`, `theorem1_ihara_hashimoto_bass`,
    `theorem1_ihara_hashimoto_bass_of_isUnit`, `theorem1_ihara_hashimoto_bass_of_card_le`.
  - Section 4 (lines 314–389): `sisGenerator`, `isMarkovGenerator_sisGenerator`,
    `sisStateDist`, `sisInfProb`, `sisArcSusceptiblePairProb`, `hasDerivAt_sisInfProb`,
    `sisMomentDeriv_le_sisMetzlerMatrix_mulVec`, `sisDecayRate`, and
    `theorem3_sis_decayRate_ge_neg_spectralAbscissa` (Theorem 3).
-/

@[expose] public section

namespace Papers.arxiv_2205_00457

open Filter Finset Matrix
open scoped BigOperators Topology

/-! ### 1. Section 2 Bridge: Ihara–Hashimoto–Bass Determinant Identity (Theorem 1) -/

section Theorem1Bridge

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V]

/-- Hadamard product identity $\mathbf{J}_0(G) = \mathbf{B}(G) \circ \mathbf{B}(G)^T$
(`main.tex:202`). -/
theorem theorem1_dartInvMatrix_eq_hadamard (R : Type*) [MulZeroOneClass R] :
    G.dartInvMatrix R = (G.dartAdjMatrix R).hadamard (G.dartAdjMatrix R)ᵀ :=
  G.dartInvMatrix_eq_hadamard R

/-- Identification of the graph edge matrix $\mathbf{B}(G) - \mathbf{J}_0(G)$ with the
Hashimoto non-backtracking matrix (`main.tex:209`). -/
theorem theorem1_edgeMatrix_eq (R : Type*) [Ring R] :
    G.dartAdjMatrix R - G.dartInvMatrix R = G.hashimotoMatrix R :=
  (G.hashimotoMatrix_def R).symm

variable [Fintype V] [DecidableRel G.Adj]

/-- **Theorem 1 (First equality, formal power-series form, `main.tex:197, 216`)**:
over any commutative ring $R$, the Ihara–Selberg zeta series $\mathbf{Z}(G, X)$ satisfies
$$\mathbf{Z}(G, X) \cdot \det\bigl(I_{2M} - X(\mathbf{B}(G) - \mathbf{J}_0(G))\bigr) = 1.$$ -/
theorem theorem1_iharaZetaSeries_mul_det (R : Type*) [CommRing R] :
    G.iharaZetaSeries R *
        (1 - (PowerSeries.X : PowerSeries R) •
          (G.dartAdjMatrix R - G.dartInvMatrix R).map PowerSeries.C).det = 1 := by
  rw [theorem1_edgeMatrix_eq]
  exact G.iharaZetaSeries_mul_det_one_sub_X_smul R

/-- **Theorem 1 (First equality, convergent complex Euler product, `main.tex:197, 216`)**:
for every $u \in \mathbb{C}$ with $|u| \cdot |A(G)| < 1$, the Euler product over prime reduced
cycle classes converges unconditionally to $\det(I_{2M} - u(\mathbf{B}(G) - \mathbf{J}_0(G)))^{-1}$:
$$\prod_{[C]} (1 - u^{|C|})^{-1} =
  \det\bigl(I_{2M} - u(\mathbf{B}(G) - \mathbf{J}_0(G))\bigr)^{-1}.$$ -/
theorem theorem1_hasProd_ihara_zeta {u : ℂ} (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    HasProd (fun c : G.PrimeReducedCycleClass ↦ (1 - u ^ c.length)⁻¹)
      (1 - u • (G.dartAdjMatrix ℂ - G.dartInvMatrix ℂ)).det⁻¹ := by
  rw [theorem1_edgeMatrix_eq]
  exact G.hasProd_inv_one_sub_primeReducedCycleClass hu

/-- **Theorem 1 (Combined Euler product and Bass determinant formula, `main.tex:213–222`)**:
for every $u \in \mathbb{C}$ with $|u| \cdot |A(G)| < 1$ and $u^2 \neq 1$, the reciprocal Euler
product over prime reduced cycle classes converges unconditionally to Bass's three-term formula:
$$\prod_{[C]} (1 - u^{|C|}) =
  (1 - u^2)^{|E| - |V|} \det\bigl(I_N - u A(G) + u^2(D_G - I_N)\bigr).$$ -/
theorem theorem1_hasProd_ihara_zeta_bass {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) (hu2 : 1 - u ^ 2 ≠ 0) :
    HasProd (fun c : G.PrimeReducedCycleClass ↦ 1 - u ^ c.length)
      ((1 - u ^ 2) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
        Matrix.det (1 - u • G.adjMatrix ℂ +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : ℂ)) - 1))) := by
  have hprod := G.hasProd_one_sub_primeReducedCycleClass hu
  have hbass := G.bass_det_identity_of_isUnit (IsUnit.mk0 (1 - u ^ 2) hu2)
  rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec] at hbass
  rwa [hbass] at hprod

/-- **Theorem 1 (Ihara–Hashimoto–Bass polynomial determinant identity, `main.tex:213–222`)**:
over any commutative ring $R$ and scalar $u \in R$,
$$(1 - u^2)^N \det(I_{2M} - u(\mathbf{B} - \mathbf{J}_0)) =
(1 - u^2)^M \det(I_N - u A(G) + u^2(D_G - I_N)).$$ -/
theorem theorem1_ihara_hashimoto_bass {R : Type*} [CommRing R] (u : R) :
    (1 - u ^ 2) ^ Fintype.card V *
        Matrix.det (1 - u • (G.dartAdjMatrix R - G.dartInvMatrix R)) =
      (1 - u ^ 2) ^ #G.edgeFinset *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
  rw [theorem1_edgeMatrix_eq]
  exact G.bass_det_identity u

/-- **Theorem 1 (Unit specialization when $1 - u^2 \in R^\times$)**:
$$\det(I_{2M} - u(\mathbf{B} - \mathbf{J}_0)) =
(1 - u^2)^{M - N} \det(I_N - u A(G) + u^2(D_G - I_N)).$$ -/
theorem theorem1_ihara_hashimoto_bass_of_isUnit {R : Type*} [CommRing R] {u : R}
    (hu : IsUnit (1 - u ^ 2)) :
    Matrix.det (1 - u • (G.dartAdjMatrix R - G.dartInvMatrix R)) =
      ((hu.unit ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) : Rˣ) : R) *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
  rw [theorem1_edgeMatrix_eq]
  exact G.bass_det_identity_of_isUnit hu

/-- **Theorem 1 (Division-free specialization when $|V| \le |E|$)**:
for any graph with $N = |V| \le |E| = M$ (in particular every connected graph with at least one
cycle or $N = 1$ with $M \ge 1$) and any commutative ring $R$,
$$\det(I_{2M} - u(\mathbf{B} - \mathbf{J}_0)) =
(1 - u^2)^{M - N} \det(I_N - u A(G) + u^2(D_G - I_N)).$$ -/
theorem theorem1_ihara_hashimoto_bass_of_card_le {R : Type*} [CommRing R] (u : R)
    (hcard : Fintype.card V ≤ #G.edgeFinset) :
    Matrix.det (1 - u • (G.dartAdjMatrix R - G.dartInvMatrix R)) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
  rw [theorem1_edgeMatrix_eq]
  exact G.bass_det_identity_of_card_le u hcard

end Theorem1Bridge

/-! ### 2. Stochastic SIS Continuous-Time Markov Chain on `V → Bool` -/

section StochasticSIS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-vertex transition rate at vertex $v$ from configuration $s \in \{0, 1\}^V$:
$\delta_v$ when $v$ is infected ($s(v) = \mathrm{true}$), and
$\sum_{e=(w,v) \in A(D),\, s(w)=\mathrm{true}} \beta_e$ when $v$ is susceptible
($s(v) = \mathrm{false}$). -/
def sisFlipRate (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (s : V → Bool) (v : V) : ℝ :=
  if s v then δ v
  else ∑ e : D.arcSet, if e.1.2 = v ∧ s e.1.1 = true then β e else 0

lemma sisFlipRate_nonneg {D : Digraph V} [DecidableRel D.Adj]
    {δ : V → ℝ} {β : D.arcSet → ℝ} (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e)
    (s : V → Bool) (v : V) :
    0 ≤ sisFlipRate D δ β s v := by
  dsimp only [sisFlipRate]
  split_ifs
  · exact hδ v
  · refine Finset.sum_nonneg fun e _ ↦ ?_
    split_ifs
    · exact hβ e
    · exact le_rfl

/-- Infinitesimal generator $Q_{\mathrm{SIS}} \in \mathbb{R}^{\{0,1\}^V \times \{0,1\}^V}$ of the
$2^{|V|}$-state stochastic SIS continuous-time Markov chain on digraph $D$. -/
def sisGenerator (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  fun s s' ↦
    if s' = s then
      -(∑ v : V, sisFlipRate D δ β s v)
    else
      ∑ v : V, if s' = Function.update s v (!s v) then sisFlipRate D δ β s v else 0

omit [Fintype V] in
private lemma update_not_self_ne (s : V → Bool) (v : V) :
    Function.update s v (!s v) ≠ s := by
  intro h
  have hv := congrFun h v
  simp only [Function.update_self] at hv
  cases hsv : s v <;> simp [hsv] at hv

/-- For nonnegative recovery rates $\delta_v \ge 0$ and infection rates $\beta_e \ge 0$,
`sisGenerator D δ β` is a conservative finite-state Markov generator
(`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_sisGenerator (D : Digraph V) [DecidableRel D.Adj]
    {δ : V → ℝ} {β : D.arcSet → ℝ} (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e) :
    (sisGenerator D δ β).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isMetzler_iff]
    intro s s' hne
    dsimp only [sisGenerator]
    rw [ite_eq_right (Ne.symm hne)]
    refine Finset.sum_nonneg fun v _ ↦ ?_
    split_ifs
    · exact sisFlipRate_nonneg hδ hβ s v
    · exact le_rfl
  · intro s
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (V → Bool))
      (fun s' ↦ sisGenerator D δ β s s') (Finset.mem_univ s)
    rw [← hsplit]
    have hdiag : sisGenerator D δ β s s = -(∑ v : V, sisFlipRate D δ β s v) := by
      dsimp only [sisGenerator]
      exact ite_eq_left rfl
    have hoff :
        ∑ s' ∈ (Finset.univ : Finset (V → Bool)).erase s, sisGenerator D δ β s s' =
          ∑ v : V, sisFlipRate D δ β s v := by
      have heach :
          ∀ s' ∈ (Finset.univ : Finset (V → Bool)).erase s,
            sisGenerator D δ β s s' =
              ∑ v : V, if s' = Function.update s v (!s v) then sisFlipRate D δ β s v else 0 := by
        intro s' hs'
        have hne : s' ≠ s := (Finset.mem_erase.mp hs').1
        dsimp only [sisGenerator]
        exact ite_eq_right hne
      rw [Finset.sum_congr rfl heach, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hmem : Function.update s v (!s v) ∈ (Finset.univ : Finset (V → Bool)).erase s :=
        Finset.mem_erase.mpr ⟨update_not_self_ne s v, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (Function.update s v (!s v))]
      · simp
      · intro s' _ hne
        simp [hne]
      · intro hnot
        exact absurd hmem hnot
    rw [hdiag, hoff, neg_add_cancel]

/-- Generator action $(Q_{\mathrm{SIS}} f)(s) =
\sum_{v \in V} r_v(s)\bigl(f(s^{(v)}) - f(s)\bigr)$ on any observable
$f : \{0, 1\}^V \to \mathbb{R}$. -/
theorem sisGenerator_mulVec_apply (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (f : (V → Bool) → ℝ) (s : V → Bool) :
    (sisGenerator D δ β *ᵥ f) s =
      ∑ v : V, sisFlipRate D δ β s v * (f (Function.update s v (!s v)) - f s) := by
  change ∑ s' : V → Bool, sisGenerator D δ β s s' * f s' = _
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (V → Bool))
    (fun s' ↦ sisGenerator D δ β s s' * f s') (Finset.mem_univ s)
  rw [← hsplit]
  have hdiag : sisGenerator D δ β s s * f s =
      ∑ v : V, -(sisFlipRate D δ β s v * f s) := by
    have hd : sisGenerator D δ β s s = -(∑ v : V, sisFlipRate D δ β s v) := by
      dsimp only [sisGenerator]
      exact ite_eq_left rfl
    rw [hd, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  have hoff :
      ∑ s' ∈ (Finset.univ : Finset (V → Bool)).erase s, sisGenerator D δ β s s' * f s' =
        ∑ v : V, sisFlipRate D δ β s v * f (Function.update s v (!s v)) := by
    have heach :
        ∀ s' ∈ (Finset.univ : Finset (V → Bool)).erase s,
          sisGenerator D δ β s s' * f s' =
            ∑ v : V,
              if s' = Function.update s v (!s v) then sisFlipRate D δ β s v * f s' else 0 := by
      intro s' hs'
      have hne : s' ≠ s := (Finset.mem_erase.mp hs').1
      have hq : sisGenerator D δ β s s' =
          ∑ v : V, if s' = Function.update s v (!s v) then sisFlipRate D δ β s v else 0 := by
        dsimp only [sisGenerator]
        exact ite_eq_right hne
      rw [hq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl heach, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmem : Function.update s v (!s v) ∈ (Finset.univ : Finset (V → Bool)).erase s :=
      Finset.mem_erase.mpr ⟨update_not_self_ne s v, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (Function.update s v (!s v))]
    · simp
    · intro s' _ hne
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Exact state probability distribution $p(t) = \exp(t Q_{\mathrm{SIS}}^T) p_0$ at time $t \ge 0$
of the $2^{|V|}$-state stochastic SIS CTMC. -/
noncomputable def sisStateDist (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) : (V → Bool) → ℝ :=
  Matrix.mulVec (NormedSpace.exp (t • (sisGenerator D δ β)ᵀ)) p₀

@[simp]
theorem sisStateDist_zero (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) :
    sisStateDist D δ β p₀ 0 = p₀ := by
  simp [sisStateDist]

/-- Nonnegativity of `sisStateDist D δ β p₀ t` for all $t \ge 0$ whenever $p_0 \ge 0$ and all
rates $\delta_v, \beta_e \ge 0$. -/
theorem sisStateDist_nonneg (D : Digraph V) [DecidableRel D.Adj]
    {δ : V → ℝ} {β : D.arcSet → ℝ} (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e)
    {p₀ : (V → Bool) → ℝ} (hp₀ : ∀ s, 0 ≤ p₀ s) {t : ℝ} (ht : 0 ≤ t) (s : V → Bool) :
    0 ≤ sisStateDist D δ β p₀ t s := by
  have hQt : ((sisGenerator D δ β)ᵀ).IsMetzler :=
    (isMarkovGenerator_sisGenerator D hδ hβ).isMetzler.transpose
  exact (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg _).mp hQt t ht p₀ hp₀ s

/-- Expected value $\mathbb{E}_t[f] = \sum_{s \in \{0,1\}^V} p_t(s) f(s)$ of an observable $f$ at
time $t$. -/
noncomputable def sisExpectation (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  ∑ s : V → Bool, sisStateDist D δ β p₀ t s * f s

/-- **Kolmogorov forward expectation ODE**:
$$\frac{d}{dt} \mathbb{E}_t[f] = \mathbb{E}_t[Q_{\mathrm{SIS}} f].$$ -/
theorem hasDerivAt_sisExpectation (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ sisExpectation D δ β p₀ u f)
      (sisExpectation D δ β p₀ t (sisGenerator D δ β *ᵥ f)) t := by
  let Q := sisGenerator D δ β
  have hexp_mat :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Qᵀ)) (Qᵀ * NormedSpace.exp (t • Qᵀ)) t :=
    Matrix.hasDerivAt_exp_smul_left Qᵀ t
  have hentry : ∀ s s' : V → Bool,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Qᵀ) s s')
        ((Qᵀ * NormedSpace.exp (t • Qᵀ)) s s') t := by
    intro s s'
    exact HasFDerivAtFilter.of_isLittleOTVS (((hexp_mat.isLittleOTVS).proj s).proj s')
  have hsum :
      HasDerivAt
        (fun u : ℝ ↦
          ∑ s : V → Bool, (∑ s' : V → Bool, NormedSpace.exp (u • Qᵀ) s s' * p₀ s') * f s)
        (∑ s : V → Bool,
          (∑ s' : V → Bool, ((Qᵀ * NormedSpace.exp (t • Qᵀ)) s s') * p₀ s') * f s) t := by
    refine HasDerivAt.fun_sum fun s _ ↦ ?_
    refine (HasDerivAt.fun_sum fun s' _ ↦ ?_).mul_const (f s)
    exact (hentry s s').mul_const (p₀ s')
  have hval :
      (∑ s : V → Bool,
        (∑ s' : V → Bool, ((Qᵀ * NormedSpace.exp (t • Qᵀ)) s s') * p₀ s') * f s) =
      sisExpectation D δ β p₀ t (Q *ᵥ f) := by
    simp only [sisExpectation, sisStateDist, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, Q]
    conv_lhs =>
      enter [2, s]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    refine Finset.sum_congr rfl fun s'' _ ↦ ?_
    ring
  rw [← hval]
  simpa [sisExpectation, sisStateDist, Matrix.mulVec, dotProduct, Q] using hsum

/-! ### 3. Marginal Vertex Infection ODE and Masuda–Preciado–Ogura Pair Inequality -/

/-- Marginal vertex infection probability $p_v(t) = \mathbb{P}(X_v(t) = 1)$ at time $t$
(`main.tex:324`). -/
noncomputable def sisInfProb (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) (v : V) : ℝ :=
  ∑ s : V → Bool, if s v then sisStateDist D δ β p₀ t s else 0

/-- Joint infected–susceptible arc probability
$q_e(t) = \mathbb{P}(X_{o(e)}(t) = 1,\, X_{t(e)}(t) = 0)$ for $e = (w, v) \in A(D)$. -/
noncomputable def sisArcSusceptiblePairProb (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) (e : D.arcSet) : ℝ :=
  ∑ s : V → Bool, if s e.1.1 ∧ !s e.1.2 then sisStateDist D δ β p₀ t s else 0

/-- Stacked $(N + M)$-dimensional moment vector
$z(t) = (p(t), q(t)) \in \mathbb{R}^{V \oplus A(D)}$. -/
noncomputable def sisMomentVec (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) : V ⊕ D.arcSet → ℝ :=
  Sum.elim (sisInfProb D δ β p₀ t) (sisArcSusceptiblePairProb D δ β p₀ t)

/-- Indicator observable $s \mapsto \mathbf{1}_{s(u) = \mathrm{true}}$ of vertex $u$ being
infected. -/
def vertexIndicator (u : V) (s : V → Bool) : ℝ :=
  if s u then 1 else 0

/-- Indicator observable
$s \mapsto \mathbf{1}_{s(o(e)) = \mathrm{true},\, s(t(e)) = \mathrm{false}}$
of arc $e = (w, v)$ having infected tail and susceptible head. -/
def arcPairIndicator {D : Digraph V} (e : D.arcSet) (s : V → Bool) : ℝ :=
  if s e.1.1 ∧ !s e.1.2 then 1 else 0

private lemma sisInfProb_eq_expectation (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) (u : V) :
    sisInfProb D δ β p₀ t u = sisExpectation D δ β p₀ t (vertexIndicator u) := by
  simp only [sisInfProb, sisExpectation, vertexIndicator]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

private lemma sisArcSusceptiblePairProb_eq_expectation (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) (e : D.arcSet) :
    sisArcSusceptiblePairProb D δ β p₀ t e =
      sisExpectation D δ β p₀ t (arcPairIndicator e) := by
  simp only [sisArcSusceptiblePairProb, sisExpectation, arcPairIndicator]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

private lemma sisGenerator_mulVec_vertexIndicator (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (u : V) (s : V → Bool) :
    (sisGenerator D δ β *ᵥ vertexIndicator u) s =
      -δ u * vertexIndicator u s +
        ∑ e : D.arcSet, if e.1.2 = u then β e * arcPairIndicator e s else 0 := by
  rw [sisGenerator_mulVec_apply]
  rw [Finset.sum_eq_single u]
  · simp only [sisFlipRate, vertexIndicator, arcPairIndicator, Function.update_self]
    by_cases hsu : s u = true
    · simp only [hsu, ↓reduceIte, Bool.not_true, Bool.false_eq_true, zero_sub, mul_neg, mul_one]
      have hzero :
          (∑ e : D.arcSet,
            if e.1.2 = u then β e * (if s e.1.1 = true ∧ (!s e.1.2) = true then 1 else 0) else 0) =
            0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases he : e.1.2 = u
        · rw [he, hsu]
          simp
        · exact ite_eq_right (fun h ↦ absurd h he)
      rw [hzero, add_zero]
    · have hsu_f : s u = false := Bool.eq_false_iff.mpr hsu
      simp only [hsu_f, Bool.false_eq_true, ↓reduceIte, Bool.not_false, sub_zero, mul_one,
        mul_zero, zero_add]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.1.2 = u
      · rw [he, hsu_f]
        by_cases hsw : s e.1.1 = true <;> simp [hsw]
      · simp [he]
  · intro v _ hvu
    have hneq : u ≠ v := hvu.symm
    simp [vertexIndicator, Function.update_of_ne hneq]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- **Exact single-vertex marginal infection ODE**:
$$\frac{d}{dt} p_u(t) = -\delta_u p_u(t) + \sum_{e=(w,u) \in A(D)} \beta_e q_e(t).$$ -/
theorem hasDerivAt_sisInfProb (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (u : V) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ sisInfProb D δ β p₀ r u)
      (-δ u * sisInfProb D δ β p₀ t u +
        ∑ e : D.arcSet,
          if e.1.2 = u then β e * sisArcSusceptiblePairProb D δ β p₀ t e else 0) t := by
  have hfn : (fun r : ℝ ↦ sisInfProb D δ β p₀ r u) =
      fun r : ℝ ↦ sisExpectation D δ β p₀ r (vertexIndicator u) :=
    funext fun r ↦ sisInfProb_eq_expectation D δ β p₀ r u
  rw [hfn]
  have hd := hasDerivAt_sisExpectation D δ β p₀ (vertexIndicator u) t
  have hval :
      sisExpectation D δ β p₀ t (sisGenerator D δ β *ᵥ vertexIndicator u) =
        -δ u * sisInfProb D δ β p₀ t u +
          ∑ e : D.arcSet,
            if e.1.2 = u then β e * sisArcSusceptiblePairProb D δ β p₀ t e else 0 := by
    simp only [sisExpectation, sisGenerator_mulVec_vertexIndicator, sisInfProb_eq_expectation,
      sisArcSusceptiblePairProb_eq_expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.1.2 = u
      · simp only [ite_eq_left he]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      · simp [he]
  rwa [hval] at hd

private lemma sisGenerator_mulVec_arcPairIndicator_le (D : Digraph V) [DecidableRel D.Adj]
    {δ : V → ℝ} {β : D.arcSet → ℝ} (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e)
    (e : D.arcSet) (s : V → Bool) :
    (sisGenerator D δ β *ᵥ arcPairIndicator e) s ≤
      -(β e + δ e.1.1 + δ e.1.2) * arcPairIndicator e s +
        δ e.1.2 * vertexIndicator e.1.1 s +
        ∑ f : D.arcSet,
          if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then β f * arcPairIndicator f s else 0 := by
  let w := e.1.1
  let v := e.1.2
  have hsum_nonneg :
      0 ≤ ∑ f : D.arcSet,
        if f.1.2 = w ∧ e.1 ≠ (f.1.2, f.1.1) then β f * arcPairIndicator f s else 0 := by
    refine Finset.sum_nonneg fun f _ ↦ ?_
    split_ifs
    · refine mul_nonneg (hβ f) ?_
      dsimp only [arcPairIndicator]
      split_ifs <;> norm_num
    · exact le_rfl
  by_cases hwv : w = v
  · have hzero_ind : ∀ s' : V → Bool, arcPairIndicator e s' = 0 := by
      intro s'
      dsimp only [arcPairIndicator]
      have hwv' : e.1.1 = e.1.2 := hwv
      rw [hwv']
      cases s' e.1.2 <;> simp
    rw [sisGenerator_mulVec_apply]
    simp only [hzero_ind, sub_self, mul_zero, Finset.sum_const_zero, zero_add]
    have hdv_nonneg : 0 ≤ δ e.1.2 * vertexIndicator e.1.1 s := by
      refine mul_nonneg (hδ e.1.2) ?_
      dsimp only [vertexIndicator]
      split_ifs <;> norm_num
    exact add_nonneg hdv_nonneg hsum_nonneg
  · rw [sisGenerator_mulVec_apply]
    have h2 :
        (∑ z : V, sisFlipRate D δ β s z * (arcPairIndicator e (Function.update s z (!s z)) -
          arcPairIndicator e s)) =
          sisFlipRate D δ β s w *
              (arcPairIndicator e (Function.update s w (!s w)) - arcPairIndicator e s) +
            sisFlipRate D δ β s v *
              (arcPairIndicator e (Function.update s v (!s v)) - arcPairIndicator e s) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({w, v} : Finset V)),
        Finset.sum_pair hwv]
      intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hzw : w ≠ z := Ne.symm hz.1
      have hzv : v ≠ z := Ne.symm hz.2
      simp [arcPairIndicator, w, v, Function.update_of_ne hzw, Function.update_of_ne hzv]
    rw [h2]
    dsimp only [w, v] at *
    cases hsw : s e.1.1 <;> cases hsv : s e.1.2
    · -- Case 1: s e.1.1 = false, s e.1.2 = false
      have he_ind : arcPairIndicator e s = 0 := by
        dsimp only [arcPairIndicator]
        simp [hsw]
      have hw_ind : vertexIndicator e.1.1 s = 0 := by
        dsimp only [vertexIndicator]
        simp [hsw]
      have hupd_w : arcPairIndicator e (Function.update s e.1.1 (!false)) = 1 := by
        dsimp only [arcPairIndicator]
        simp [hsv, Function.update_of_ne (Ne.symm hwv)]
      have hupd_v : arcPairIndicator e (Function.update s e.1.2 (!false)) = 0 := by
        dsimp only [arcPairIndicator]
        simp [hsw, Function.update_of_ne hwv]
      rw [he_ind, hw_ind, hupd_w, hupd_v]
      simp only [mul_zero, zero_add, sub_zero, mul_one, sub_self, add_zero]
      have hrate_w :
          sisFlipRate D δ β s e.1.1 =
            ∑ f : D.arcSet,
              if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then β f * arcPairIndicator f s else 0 := by
        dsimp only [sisFlipRate]
        rw [ite_eq_right (by simp [hsw])]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hfw : f.1.2 = e.1.1
        · by_cases hrev : e.1 = (f.1.2, f.1.1)
          · have hf1 : f.1.1 = e.1.2 := by
              have := congrArg Prod.snd hrev
              simpa using this.symm
            rw [ite_eq_right (by intro h; simp [hf1, hsv] at h),
              ite_eq_right (by intro h; exact h.2 hrev)]
          · by_cases hsf1 : s f.1.1 = true
            · rw [ite_eq_left ⟨hfw, hsf1⟩, ite_eq_left ⟨hfw, hrev⟩]
              dsimp only [arcPairIndicator]
              rw [hfw, hsw]
              simp only [hsf1, Bool.not_false, and_self, ↓reduceIte, mul_one]
            · rw [ite_eq_right (by intro h; exact hsf1 h.2), ite_eq_left ⟨hfw, hrev⟩]
              dsimp only [arcPairIndicator]
              rw [hfw, hsw]
              simp only [hsf1, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero]
        · simp [hfw]
      exact hrate_w.le
    · -- Case 2: s e.1.1 = false, s e.1.2 = true
      have he_ind : arcPairIndicator e s = 0 := by
        dsimp only [arcPairIndicator]
        simp [hsw]
      have hw_ind : vertexIndicator e.1.1 s = 0 := by
        dsimp only [vertexIndicator]
        simp [hsw]
      have hupd_w : arcPairIndicator e (Function.update s e.1.1 (!false)) = 0 := by
        dsimp only [arcPairIndicator]
        simp [hsv, Function.update_of_ne (Ne.symm hwv)]
      have hupd_v : arcPairIndicator e (Function.update s e.1.2 (!true)) = 0 := by
        dsimp only [arcPairIndicator]
        simp [hsw, Function.update_of_ne hwv]
      rw [he_ind, hw_ind, hupd_w, hupd_v]
      simpa using hsum_nonneg
    · -- Case 3: s e.1.1 = true, s e.1.2 = false
      have he_ind : arcPairIndicator e s = 1 := by
        dsimp only [arcPairIndicator]
        simp [hsw, hsv]
      have hw_ind : vertexIndicator e.1.1 s = 1 := by
        dsimp only [vertexIndicator]
        simp [hsw]
      have hupd_w : arcPairIndicator e (Function.update s e.1.1 (!true)) = 0 := by
        dsimp only [arcPairIndicator]
        simp
      have hupd_v : arcPairIndicator e (Function.update s e.1.2 (!false)) = 0 := by
        dsimp only [arcPairIndicator]
        simp
      have hrate_w : sisFlipRate D δ β s e.1.1 = δ e.1.1 := by
        dsimp only [sisFlipRate]
        exact ite_eq_left hsw
      have hrate_v_ge : β e ≤ sisFlipRate D δ β s e.1.2 := by
        dsimp only [sisFlipRate]
        rw [ite_eq_right (by simp [hsv])]
        have he_term : (if e.1.2 = e.1.2 ∧ s e.1.1 = true then β e else 0) = β e := by
          simp [hsw]
        rw [← he_term]
        refine Finset.single_le_sum
          (f := fun f : D.arcSet ↦ if f.1.2 = e.1.2 ∧ s f.1.1 = true then β f else 0)
          (fun f _ ↦ ?_) (Finset.mem_univ e)
        split_ifs
        · exact hβ f
        · exact le_rfl
      have hsum_zero :
          (∑ f : D.arcSet,
            if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
              β f * arcPairIndicator f s
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        split_ifs with hcond
        · dsimp only [arcPairIndicator]
          simp [hcond.1, hsw]
        · rfl
      rw [he_ind, hw_ind, hupd_w, hupd_v, hrate_w, hsum_zero]
      linarith
    · -- Case 4: s e.1.1 = true, s e.1.2 = true
      have he_ind : arcPairIndicator e s = 0 := by
        dsimp only [arcPairIndicator]
        simp [hsv]
      have hw_ind : vertexIndicator e.1.1 s = 1 := by
        dsimp only [vertexIndicator]
        simp [hsw]
      have hupd_w : arcPairIndicator e (Function.update s e.1.1 (!true)) = 0 := by
        dsimp only [arcPairIndicator]
        simp
      have hupd_v : arcPairIndicator e (Function.update s e.1.2 (!true)) = 1 := by
        dsimp only [arcPairIndicator]
        simp [hsw, Function.update_of_ne hwv]
      have hrate_v : sisFlipRate D δ β s e.1.2 = δ e.1.2 := by
        dsimp only [sisFlipRate]
        exact ite_eq_left hsv
      have hsum_zero :
          (∑ f : D.arcSet,
            if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
              β f * arcPairIndicator f s
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        split_ifs with hcond
        · dsimp only [arcPairIndicator]
          simp [hcond.1, hsw]
        · rfl
      rw [he_ind, hw_ind, hupd_w, hupd_v, hrate_v, hsum_zero]
      ring_nf
      exact le_rfl

/-- Time derivative vector $z'(t) = (p'(t), q'(t)) \in \mathbb{R}^{V \oplus A(D)}$ of the stacked
SIS marginal moment vector `sisMomentVec`. -/
noncomputable def sisMomentDeriv (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) : V ⊕ D.arcSet → ℝ :=
  Sum.elim
    (fun u : V ↦ sisExpectation D δ β p₀ t (sisGenerator D δ β *ᵥ vertexIndicator u))
    (fun e : D.arcSet ↦ sisExpectation D δ β p₀ t (sisGenerator D δ β *ᵥ arcPairIndicator e))

/-- Differentiability `HasDerivAt` of the stacked moment vector `sisMomentVec` at every time $t$. -/
theorem hasDerivAt_sisMomentVec (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (sisMomentVec D δ β p₀) (sisMomentDeriv D δ β p₀ t) t := by
  rw [hasDerivAt_pi]
  intro i
  rcases i with u | e
  · have hfn : (fun r : ℝ ↦ sisMomentVec D δ β p₀ r (Sum.inl u)) =
        fun r : ℝ ↦ sisExpectation D δ β p₀ r (vertexIndicator u) :=
      funext fun r ↦ sisInfProb_eq_expectation D δ β p₀ r u
    rw [hfn]
    exact hasDerivAt_sisExpectation D δ β p₀ (vertexIndicator u) t
  · have hfn : (fun r : ℝ ↦ sisMomentVec D δ β p₀ r (Sum.inr e)) =
        fun r : ℝ ↦ sisExpectation D δ β p₀ r (arcPairIndicator e) :=
      funext fun r ↦ sisArcSusceptiblePairProb_eq_expectation D δ β p₀ r e
    rw [hfn]
    exact hasDerivAt_sisExpectation D δ β p₀ (arcPairIndicator e) t

/-- **Masuda–Preciado–Ogura Metzler differential inequality (`main.tex:355–388`)**:
for every $t \ge 0$ and every coordinate $i \in V \oplus A(D)$,
$$z'_i(t) \le (\mathcal{A} z(t))_i,$$
where $\mathcal{A} = \mathrm{sisMetzlerMatrix}\ D\ \delta\ \beta$. -/
theorem sisMomentDeriv_le_sisMetzlerMatrix_mulVec (D : Digraph V) [DecidableRel D.Adj]
    {δ : V → ℝ} {β : D.arcSet → ℝ} (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e)
    {p₀ : (V → Bool) → ℝ} (hp₀ : ∀ s, 0 ≤ p₀ s) {t : ℝ} (ht : 0 ≤ t)
    (i : V ⊕ D.arcSet) :
    sisMomentDeriv D δ β p₀ t i ≤
      (sisMetzlerMatrix D δ β *ᵥ sisMomentVec D δ β p₀ t) i := by
  have hmetz_row :
      ∀ j : V ⊕ D.arcSet,
        (sisMetzlerMatrix D δ β *ᵥ sisMomentVec D δ β p₀ t) j =
          Sum.elim
            (fun u : V ↦
              -δ u * sisInfProb D δ β p₀ t u +
                ∑ e : D.arcSet,
                  if e.1.2 = u then β e * sisArcSusceptiblePairProb D δ β p₀ t e else 0)
            (fun e : D.arcSet ↦
              -(β e + δ e.1.1 + δ e.1.2) * sisArcSusceptiblePairProb D δ β p₀ t e +
                δ e.1.2 * sisInfProb D δ β p₀ t e.1.1 +
                ∑ f : D.arcSet,
                  if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
                    β f * sisArcSusceptiblePairProb D δ β p₀ t f
                  else 0) j := by
    intro j
    rw [sisMetzlerMatrix_def]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sisMomentVec, Sum.elim_inl,
      Sum.elim_inr]
    rcases j with u | e
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        headIncidenceMatrix_mul_arcInfectionDiag, Sum.elim_inl]
      congr 1
      · rw [recoveryMatrix_def, Finset.sum_eq_single u]
        · simp
        · intro v _ hvu
          rw [Matrix.neg_apply, Matrix.diagonal_apply_ne _ hvu.symm, neg_zero, zero_mul]
        · intro hu
          exact absurd (Finset.mem_univ u) hu
      · refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> ring
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        arcTargetRecovDiag_mul_transpose_tailIncidenceMatrix, Sum.elim_inr]
      have h1 :
          (∑ x : V, (if e.1.1 = x then δ e.1.2 else 0) * sisInfProb D δ β p₀ t x) =
            δ e.1.2 * sisInfProb D δ β p₀ t e.1.1 := by
        rw [Finset.sum_eq_single e.1.1]
        · simp
        · intro x _ hxe
          simp [Ne.symm hxe]
        · intro he
          exact absurd (Finset.mem_univ e.1.1) he
      have h2 :
          (∑ f : D.arcSet,
            (((nonBacktrackingMatrix D ℝ)ᵀ * arcInfectionDiag D β - arcInfectionDiag D β -
              arcOriginRecovDiag D δ - arcTargetRecovDiag D δ) e f) *
              sisArcSusceptiblePairProb D δ β p₀ t f) =
            -(β e + δ e.1.1 + δ e.1.2) * sisArcSusceptiblePairProb D δ β p₀ t e +
              ∑ f : D.arcSet,
                if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
                  β f * sisArcSusceptiblePairProb D δ β p₀ t f
                else 0 := by
        simp only [Matrix.sub_apply]
        simp only [transpose_nonBacktrackingMatrix_mul_arcInfectionDiag]
        simp only [arcInfectionDiag_def, arcOriginRecovDiag_def, arcTargetRecovDiag_def,
          Matrix.diagonal_apply]
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset D.arcSet)
          (fun f : D.arcSet ↦
            (((if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then β f else 0) -
              (if e = f then β e else 0) - (if e = f then δ e.1.1 else 0) -
              (if e = f then δ e.1.2 else 0)) * sisArcSusceptiblePairProb D δ β p₀ t f))
          (Finset.mem_univ e)
        have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset D.arcSet)
          (fun f : D.arcSet ↦
            if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
              β f * sisArcSusceptiblePairProb D δ β p₀ t f
            else 0)
          (Finset.mem_univ e)
        rw [← hsplit, ← hsplit2]
        have hnot_self : ¬ (e.1.2 = e.1.1 ∧ e.1 ≠ (e.1.2, e.1.1)) := by
          rintro ⟨h12, hne12⟩
          apply hne12
          ext <;> simp [h12]
        have hrest :
            (∑ f ∈ (Finset.univ : Finset D.arcSet).erase e,
              ((if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then β f else 0) -
                (if e = f then β e else 0) - (if e = f then δ e.1.1 else 0) -
                (if e = f then δ e.1.2 else 0)) * sisArcSusceptiblePairProb D δ β p₀ t f) =
              ∑ f ∈ (Finset.univ : Finset D.arcSet).erase e,
                if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
                  β f * sisArcSusceptiblePairProb D δ β p₀ t f
                else 0 := by
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          have hef : e ≠ f := (Finset.mem_erase.mp hf).1.symm
          simp only [hef, ↓reduceIte, sub_zero]
          split_ifs <;> ring
        rw [hrest]
        simp only [hnot_self, ↓reduceIte]
        ring
      rw [h1, h2]
      ring
  rw [hmetz_row i]
  rcases i with u | e
  · dsimp only [sisMomentDeriv, Sum.elim_inl]
    have hval :
        sisExpectation D δ β p₀ t (sisGenerator D δ β *ᵥ vertexIndicator u) =
          -δ u * sisInfProb D δ β p₀ t u +
            ∑ e : D.arcSet,
              if e.1.2 = u then β e * sisArcSusceptiblePairProb D δ β p₀ t e else 0 := by
      simp only [sisExpectation, sisGenerator_mulVec_vertexIndicator, sisInfProb_eq_expectation,
        sisArcSusceptiblePairProb_eq_expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : f.1.2 = u
        · simp only [ite_eq_left hf]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
        · simp [hf]
    exact hval.le
  · dsimp only [sisMomentDeriv, Sum.elim_inr]
    calc sisExpectation D δ β p₀ t (sisGenerator D δ β *ᵥ arcPairIndicator e)
        ≤ ∑ s : V → Bool,
            sisStateDist D δ β p₀ t s *
              (-(β e + δ e.1.1 + δ e.1.2) * arcPairIndicator e s +
                δ e.1.2 * vertexIndicator e.1.1 s +
                ∑ f : D.arcSet,
                  if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
                    β f * arcPairIndicator f s
                  else 0) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (sisGenerator_mulVec_arcPairIndicator_le D hδ hβ e s)
            (sisStateDist_nonneg D hδ hβ hp₀ ht s)
      _ = -(β e + δ e.1.1 + δ e.1.2) * sisArcSusceptiblePairProb D δ β p₀ t e +
            δ e.1.2 * sisInfProb D δ β p₀ t e.1.1 +
            ∑ f : D.arcSet,
              if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then
                β f * sisArcSusceptiblePairProb D δ β p₀ t f
              else 0 := by
          simp only [sisInfProb_eq_expectation, sisArcSusceptiblePairProb_eq_expectation,
            sisExpectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
            · refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
          · refine Finset.sum_congr rfl fun f _ ↦ ?_
            by_cases hf : f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1)
            · simp only [ite_eq_left hf]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
            · simp [hf]

/-! ### 4. All-Infected Initial Condition and Theorem 3 Decay-Rate Lower Bound -/

/-- Initial probability distribution concentrating mass $1$ on the all-infected configuration
$s \equiv \mathrm{true}$ (`main.tex:329`). -/
noncomputable def allInfectedDist (V : Type*) : (V → Bool) → ℝ := by
  classical
  exact fun s ↦ if ∀ v, s v then 1 else 0

@[simp]
theorem allInfectedDist_apply (V : Type*) (s : V → Bool) :
    allInfectedDist V s = @ite _ (∀ v, s v) (Classical.propDecidable _) 1 0 := by
  classical
  rfl

omit [Fintype V] [DecidableEq V] in
lemma allInfectedDist_nonneg (s : V → Bool) : 0 ≤ allInfectedDist V s := by
  rw [allInfectedDist_apply]
  split_ifs <;> norm_num

lemma sisInfProb_allInfected_zero (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (v : V) :
    sisInfProb D δ β (allInfectedDist V) 0 v = 1 := by
  simp only [sisInfProb, sisStateDist_zero, allInfectedDist_apply]
  rw [Finset.sum_eq_single (fun _ : V ↦ true)]
  · simp
  · intro s _ hs
    have hnot : ¬ ∀ w : V, s w = true := fun hall ↦ hs (funext hall)
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

lemma sisArcSusceptiblePairProb_allInfected_zero (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (e : D.arcSet) :
    sisArcSusceptiblePairProb D δ β (allInfectedDist V) 0 e = 0 := by
  simp only [sisArcSusceptiblePairProb, sisStateDist_zero, allInfectedDist_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hall : ∀ w : V, s w = true
  · have he2 := hall e.1.2
    simp [he2]
  · simp [hall]

/-- Exponential survival lower bound $e^{-\delta_v t} \le p_v(t)$ for all $t \ge 0$ when all
vertices are initially infected at $t = 0$. -/
theorem exp_neg_mul_le_sisInfProb_allInfected (D : Digraph V) [DecidableRel D.Adj]
    {δ : V → ℝ} {β : D.arcSet → ℝ} (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e)
    (v : V) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-δ v * t) ≤ sisInfProb D δ β (allInfectedDist V) t v := by
  let p := fun r : ℝ ↦ sisInfProb D δ β (allInfectedDist V) r v
  let p' := fun r : ℝ ↦
    -δ v * sisInfProb D δ β (allInfectedDist V) r v +
      ∑ e : D.arcSet,
        if e.1.2 = v then β e * sisArcSusceptiblePairProb D δ β (allInfectedDist V) r e else 0
  let φ := fun r : ℝ ↦ Real.exp (δ v * r) * p r
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (Real.exp (δ v * r) * (δ v * p r + p' r)) r := by
    intro r
    have hexp :
        HasDerivAt (fun u : ℝ ↦ Real.exp (δ v * u)) (Real.exp (δ v * r) * δ v) r := by
      simpa using ((hasDerivAt_id r).const_mul (δ v)).exp
    have hp : HasDerivAt p (p' r) r := hasDerivAt_sisInfProb D δ β (allInfectedDist V) v r
    convert hexp.mul hp using 1
    ring
  have hcont : ContinuousOn φ (Set.Icc 0 t) := fun r _ ↦
    (hφ_deriv r).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc 0 t)) := fun r _ ↦
    (hφ_deriv r).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ r ∈ interior (Set.Icc 0 t), 0 ≤ deriv φ r := by
    intro r hr
    have hr0 : 0 ≤ r := (interior_subset hr).1
    rw [(hφ_deriv r).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hsum_nn :
        0 ≤ ∑ e : D.arcSet,
          if e.1.2 = v then
            β e * sisArcSusceptiblePairProb D δ β (allInfectedDist V) r e
          else 0 := by
      refine Finset.sum_nonneg fun e _ ↦ ?_
      split_ifs
      · refine mul_nonneg (hβ e) ?_
        refine Finset.sum_nonneg fun s _ ↦ ?_
        split_ifs
        · exact sisStateDist_nonneg D hδ hβ allInfectedDist_nonneg hr0 s
        · exact le_rfl
      · exact le_rfl
    dsimp only [p']
    linarith
  have hmono : MonotoneOn φ (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hnonneg
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [φ, p] at hle
  rw [mul_zero, Real.exp_zero, one_mul, sisInfProb_allInfected_zero] at hle
  calc Real.exp (-δ v * t) = Real.exp (-(δ v * t)) * 1 := by ring_nf
    _ ≤ Real.exp (-(δ v * t)) *
          (Real.exp (δ v * t) * sisInfProb D δ β (allInfectedDist V) t v) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = (Real.exp (-(δ v * t)) * Real.exp (δ v * t)) *
          sisInfProb D δ β (allInfectedDist V) t v := by
        ring
    _ = sisInfProb D δ β (allInfectedDist V) t v := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Exponential decay rate
$$\gamma = -\limsup_{t \to \infty} \frac{\log \sum_{v \in V} p_v(t)}{t}$$
of the stochastic SIS epidemic process (`main.tex:327`). -/
noncomputable def sisDecayRate (D : Digraph V) [DecidableRel D.Adj]
    (δ : V → ℝ) (β : D.arcSet → ℝ) (p₀ : (V → Bool) → ℝ) : ℝ :=
  -Filter.limsup (fun t : ℝ ↦ Real.log (∑ v : V, sisInfProb D δ β p₀ t v) / t) Filter.atTop

/-- **Theorem 3 (Masuda–Preciado–Ogura decay-rate lower bound, `main.tex:383–388`)**:
on any nonempty finite digraph $D$ with nonnegative recovery rates $\delta_v \ge 0$ and infection
rates $\beta_e \ge 0$, starting from all vertices infected at $t = 0$, the SIS exponential decay
rate satisfies
$$\gamma \ge -\lambda_{\max}(\mathcal{A}),$$
where $\mathcal{A} = \mathrm{sisMetzlerMatrix}\ D\ \delta\ \beta$. -/
theorem theorem3_sis_decayRate_ge_neg_spectralAbscissa [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {δ : V → ℝ} {β : D.arcSet → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e) :
    -(sisMetzlerMatrix D δ β).spectralAbscissa ≤ sisDecayRate D δ β (allInfectedDist V) := by
  rw [sisDecayRate, neg_le_neg_iff]
  let A := sisMetzlerMatrix D δ β
  have hA_metz : A.IsMetzler := isMetzler_sisMetzlerMatrix D hδ hβ
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum_pos : ∀ t : ℝ, 0 ≤ t → 0 < ∑ v : V, sisInfProb D δ β (allInfectedDist V) t v := by
    intro t ht
    have hv₀ : Real.exp (-δ v₀ * t) ≤ sisInfProb D δ β (allInfectedDist V) t v₀ :=
      exp_neg_mul_le_sisInfProb_allInfected D hδ hβ v₀ ht
    have hle_sum :
        sisInfProb D δ β (allInfectedDist V) t v₀ ≤
          ∑ v : V, sisInfProb D δ β (allInfectedDist V) t v :=
      Finset.single_le_sum
        (f := fun v : V ↦ sisInfProb D δ β (allInfectedDist V) t v)
        (fun v _ ↦ Finset.sum_nonneg fun s _ ↦ by
          split_ifs
          · exact sisStateDist_nonneg D hδ hβ allInfectedDist_nonneg ht s
          · exact le_rfl)
        (Finset.mem_univ v₀)
    exact (Real.exp_pos _).trans_le (hv₀.trans hle_sum)
  have hcobdd :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℝ ↦ Real.log (∑ v : V, sisInfProb D δ β (allInfectedDist V) t v) / t) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := -δ v₀) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hexp_le :
        Real.exp (-δ v₀ * t) ≤ ∑ v : V, sisInfProb D δ β (allInfectedDist V) t v :=
      (exp_neg_mul_le_sisInfProb_allInfected D hδ hβ v₀ ht.le).trans
        (Finset.single_le_sum
          (f := fun v : V ↦ sisInfProb D δ β (allInfectedDist V) t v)
          (fun v _ ↦ Finset.sum_nonneg fun s _ ↦ by
            split_ifs
            · exact sisStateDist_nonneg D hδ hβ allInfectedDist_nonneg ht.le s
            · exact le_rfl)
          (Finset.mem_univ v₀))
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    rw [le_div_iff₀ ht]
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC_pos, hexp_bound⟩ := PaperLib.Matrix.IsMetzler.exists_exp_apply_le hA_metz hε
  let z₀ := sisMomentVec D δ β (allInfectedDist V) 0
  have hz₀_nn : ∀ j : V ⊕ D.arcSet, 0 ≤ z₀ j := by
    intro j
    rcases j with v | e
    · simp [z₀, sisMomentVec, sisInfProb_allInfected_zero]
    · simp [z₀, sisMomentVec, sisArcSusceptiblePairProb_allInfected_zero]
  have hz₀_sum_ge : 1 ≤ ∑ j : V ⊕ D.arcSet, z₀ j := by
    rw [Fintype.sum_sum_type]
    have hv : (1 : ℝ) ≤ ∑ v : V, z₀ (Sum.inl v) := by
      have h1 : z₀ (Sum.inl v₀) = 1 := by
        simp [z₀, sisMomentVec, sisInfProb_allInfected_zero]
      rw [← h1]
      exact Finset.single_le_sum (fun v _ ↦ hz₀_nn (Sum.inl v)) (Finset.mem_univ v₀)
    have he : 0 ≤ ∑ e : D.arcSet, z₀ (Sum.inr e) :=
      Finset.sum_nonneg fun e _ ↦ hz₀_nn (Sum.inr e)
    linarith
  let K : ℝ := (Fintype.card V : ℝ) * C * ∑ j : V ⊕ D.arcSet, z₀ j
  have hK_pos : 0 < K := by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hupper :
      ∀ t : ℝ, 0 ≤ t →
        ∑ v : V, sisInfProb D δ β (allInfectedDist V) t v ≤
          K * Real.exp ((A.spectralAbscissa + ε) * t) := by
    intro t ht
    have hv_le :
        ∀ v : V,
          sisInfProb D δ β (allInfectedDist V) t v ≤
            C * (∑ j : V ⊕ D.arcSet, z₀ j) * Real.exp ((A.spectralAbscissa + ε) * t) := by
      intro v
      have hcomp := PaperLib.Matrix.IsMetzler.mulVec_le_exp_mulVec_of_deriv_le hA_metz ht
        (fun r _ ↦ hasDerivAt_sisMomentVec D δ β (allInfectedDist V) r)
        (fun r hr j ↦
          sisMomentDeriv_le_sisMetzlerMatrix_mulVec D hδ hβ allInfectedDist_nonneg hr.1 j)
        (Sum.inl v)
      change sisInfProb D δ β (allInfectedDist V) t v ≤
        (NormedSpace.exp (t • A) *ᵥ z₀) (Sum.inl v) at hcomp
      calc sisInfProb D δ β (allInfectedDist V) t v
          ≤ ∑ j : V ⊕ D.arcSet, NormedSpace.exp (t • A) (Sum.inl v) j * z₀ j := hcomp
        _ ≤ ∑ j : V ⊕ D.arcSet,
              (C * Real.exp ((A.spectralAbscissa + ε) * t)) * z₀ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (hexp_bound t ht (Sum.inl v) j).2 (hz₀_nn j)
        _ = C * (∑ j : V ⊕ D.arcSet, z₀ j) * Real.exp ((A.spectralAbscissa + ε) * t) := by
            rw [← Finset.mul_sum]
            ring
    calc ∑ v : V, sisInfProb D δ β (allInfectedDist V) t v
        ≤ ∑ _v : V, C * (∑ j : V ⊕ D.arcSet, z₀ j) * Real.exp ((A.spectralAbscissa + ε) * t) :=
          Finset.sum_le_sum fun v _ ↦ hv_le v
      _ = K * Real.exp ((A.spectralAbscissa + ε) * t) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [K]
          ring
  have hlim_rhs :
      Tendsto (fun t : ℝ ↦ Real.log K / t + (A.spectralAbscissa + ε))
        Filter.atTop (𝓝 (A.spectralAbscissa + ε)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const (A.spectralAbscissa + ε)
  have hlim_eq :
      Filter.limsup (fun t : ℝ ↦ Real.log K / t + (A.spectralAbscissa + ε)) Filter.atTop =
        A.spectralAbscissa + ε :=
    hlim_rhs.limsup_eq
  rw [← hlim_eq]
  refine Filter.limsup_le_limsup ?_ hcobdd hlim_rhs.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hlog := Real.log_le_log (hsum_pos t ht.le) (hupper t ht.le)
  rw [Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [div_le_iff₀ ht]
  calc Real.log (∑ v : V, sisInfProb D δ β (allInfectedDist V) t v)
      ≤ Real.log K + (A.spectralAbscissa + ε) * t := hlog
    _ = (Real.log K / t + (A.spectralAbscissa + ε)) * t := by
        field_simp [ht.ne']

end StochasticSIS

end Papers.arxiv_2205_00457
