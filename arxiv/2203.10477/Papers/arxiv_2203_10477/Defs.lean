module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Wei, Anna Zhao, "A Non-iterative
   Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation", arXiv:2203.10477v1,
   https://arxiv.org/abs/2203.10477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave1D.Basic

/-!
# Domain Decomposition Setup and Waveform Definitions for RSWR (`arXiv:2203.10477v1`)

This module formalizes the one-dimensional wave initial-boundary value problem, overlapping
two-subdomain and $N$-subdomain spatial partitions, boundary flux input/output waveforms,
corresponding waveforms, and predictive initial-boundary value problems from Section 2.1,
Section 2.2, Section 2.3, and Section 3 of Fei Wei and Anna Zhao, *A Non-iterative Overlapping
Schwarz Waveform Relaxation Algorithm for Wave Equation*, `arXiv:2203.10477v1`.

All results are proved under standard Lean axioms using the shared carrier `Wave1D.IsWave1DSolOn`
from `PaperLib.Analysis.PDE.Wave1D.Basic`.

## Main declarations

* `Papers.arxiv_2203_10477.IsTrueSolutionOn`, `Papers.arxiv_2203_10477.IsTrueSolution`:
  classical $C^2$ solution of the original wave IBVP (`main.tex:171-202`,
  and Definition 2.1).
* `Papers.arxiv_2203_10477.OverlapPartition2`,
  `Papers.arxiv_2203_10477.OverlapPartition2.overlapWidth`,
  `Papers.arxiv_2203_10477.OverlapPartition2.minTransitTime`:
  two-subdomain overlapping partition $[X_{1A}, X_{1B}] \cup [X_{2A}, X_{2B}]$ with
  $X_{1A} < X_{2A} < X_{1B} < X_{2B}$, overlap $O_{1,2} = [X_{2A}, X_{1B}]$, and characteristic
  transit time $\Delta \tau = (X_{1B} - X_{2A}) / a$ (`main.tex:213-226, 449-459`).
* `Papers.arxiv_2203_10477.OverlapPartition2.inputBoundary1`,
  `Papers.arxiv_2203_10477.OverlapPartition2.inputBoundary2`,
  `Papers.arxiv_2203_10477.OverlapPartition2.outputBoundary1`,
  `Papers.arxiv_2203_10477.OverlapPartition2.outputBoundary2`,
  `Papers.arxiv_2203_10477.OverlapPartition2.boundaryInputWaveform1`,
  `Papers.arxiv_2203_10477.OverlapPartition2.boundaryInputWaveform2`,
  `Papers.arxiv_2203_10477.OverlapPartition2.boundaryOutputWaveform1`,
  `Papers.arxiv_2203_10477.OverlapPartition2.boundaryOutputWaveform2`,
  `Papers.arxiv_2203_10477.OverlapPartition2.AreCorrespondingWaveforms`,
  `Papers.arxiv_2203_10477.OverlapChain.AreCorrespondingWaveforms`:
  input/output boundaries, boundary flux waveforms, and corresponding adjacent-subdomain boundary
  waveforms (`main.tex:256-315`, Definitions 2.2--2.6).
* `Papers.arxiv_2203_10477.IsSubdomain1DecompSolOn`,
  `Papers.arxiv_2203_10477.IsSubdomain2DecompSolOn`,
  `Papers.arxiv_2203_10477.IsSubdomain1DecompSol`,
  `Papers.arxiv_2203_10477.IsSubdomain2DecompSol`:
  Neumann-coupled subdomain wave equations (`main.tex:230-254`, ,
  ).
* `Papers.arxiv_2203_10477.IsPredictiveSol1`,
  `Papers.arxiv_2203_10477.IsPredictiveSol2`:
  predictive subdomain problems with homogeneous Neumann condition on the input boundary
  (`main.tex:368-420`, , ,
  Definition 2.7).
* `Papers.arxiv_2203_10477.OverlapChain`:
  $N$-subdomain 1D overlapping chain partition (`main.tex:317-324, 577-627`) with input/output
  boundaries, corresponding waveforms, and predictive/decomposed subdomain problems for every
  $i \in \{0, \dots, n\}$.

## Source correspondence

* `main.tex:171-202` (, Definition 2.1): `IsTrueSolutionOn`,
  `IsTrueSolution`.
* `main.tex:213-226`: `OverlapPartition2`, `OverlapPartition2.domain`,
  `OverlapPartition2.subdomain1`, `OverlapPartition2.subdomain2`, `OverlapPartition2.overlap`,
  `OverlapPartition2.overlap_eq_Icc`, `OverlapPartition2.overlap_nonempty`.
* `main.tex:230-254`:
  `IsSubdomain1DecompSolOn`, `IsSubdomain2DecompSolOn`, `IsSubdomain1DecompSol`,
  `IsSubdomain2DecompSol`, `OverlapPartition2.correspondingWaveforms_eq_iff`.
* `main.tex:256-315` (Definitions 2.2--2.6): `OverlapPartition2.inputBoundary1`,
  `OverlapPartition2.inputBoundary2`, `OverlapPartition2.outputBoundary1`,
  `OverlapPartition2.outputBoundary2`, `OverlapPartition2.boundaryInputWaveform1`,
  `OverlapPartition2.boundaryInputWaveform2`, `OverlapPartition2.boundaryOutputWaveform1`,
  `OverlapPartition2.boundaryOutputWaveform2`, `OverlapPartition2.AreCorrespondingWaveforms`,
  `OverlapPartition2.areCorrespondingWaveforms_one_two`,
  `OverlapPartition2.areCorrespondingWaveforms_two_one`,
  `OverlapPartition2.not_areCorrespondingWaveforms_same_subdomain`,
  `OverlapChain.AreCorrespondingWaveforms`, `OverlapChain.correspondingWaveforms_eq_iff`.
* `main.tex:368-420` (, ,
  Definition 2.7): `IsPredictiveSol1`, `IsPredictiveSol2`.
* `main.tex:577-627`: `OverlapChain`,
  `OverlapChain.IsChainDecompSolOn`, `OverlapChain.IsChainDecompSol`,
  `OverlapChain.IsChainPredictiveSol`.

## Formalization Notes

* In `main.tex:330`, the displayed explanation after Theorem 2.7 writes
  $\partial p_1(x, t) / \partial t |_{x = X_{1B}} = \partial p_2(x, t) / \partial x |_{x = X_{1B}}$
  with $\partial t$ on the left-hand side instead of $\partial x$, whereas Eq. (2.5)
  (`main.tex:238`), Definition 2.2 (`main.tex:258`), and `main.tex:299-303` consistently specify
  the spatial flux $\partial p_1 / \partial x |_{x = X_{1B}}$.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10477

open Filter Function Set Wave1D

/-! ### 1. Original Wave IBVP and True Solution -/

/-- A function `u : ℝ → ℝ → ℝ` is the true solution of the original 1D wave initial-boundary value
problem on a time set `I` (`0 ∈ I`) and spatial domain `[X_A, X_B]` with wave velocity `a`, left
Dirichlet data `f_A`, and right Dirichlet data `f_B` if `u` solves $\partial_t^2 u = a^2
\partial_x^2 u$ on `I ×ˢ [X_A, X_B]`, satisfies homogeneous initial conditions $u(0, x) = 0$ and
$\partial_t u(0, x) = 0$ on `[X_A, X_B]`, and matches $u(t, X_A) = f_A(t)$ and $u(t, X_B) = f_B(t)$
for all $t \in I$. -/
def IsTrueSolutionOn (a X_A X_B : ℝ) (I : Set ℝ) (f_A f_B : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsWave1DSolOn a I (Icc X_A X_B) u ∧
    (∀ x ∈ Icc X_A X_B, u 0 x = 0) ∧
    (∀ x ∈ Icc X_A X_B, timeDerivWithin I u 0 x = 0) ∧
    (∀ t ∈ I, u t X_A = f_A t) ∧
    (∀ t ∈ I, u t X_B = f_B t)

/-- Definitional unfolding of `IsTrueSolutionOn`. -/
theorem isTrueSolutionOn_def (a X_A X_B : ℝ) (I : Set ℝ) (f_A f_B : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTrueSolutionOn a X_A X_B I f_A f_B u =
      (IsWave1DSolOn a I (Icc X_A X_B) u ∧
        (∀ x ∈ Icc X_A X_B, u 0 x = 0) ∧
        (∀ x ∈ Icc X_A X_B, timeDerivWithin I u 0 x = 0) ∧
        (∀ t ∈ I, u t X_A = f_A t) ∧
        (∀ t ∈ I, u t X_B = f_B t)) := by
  rfl

@[simp, grind =]
theorem isTrueSolutionOn_iff {a X_A X_B : ℝ} {I : Set ℝ} {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsTrueSolutionOn a X_A X_B I f_A f_B u ↔
      IsWave1DSolOn a I (Icc X_A X_B) u ∧
        (∀ x ∈ Icc X_A X_B, u 0 x = 0) ∧
        (∀ x ∈ Icc X_A X_B, timeDerivWithin I u 0 x = 0) ∧
        (∀ t ∈ I, u t X_A = f_A t) ∧
        (∀ t ∈ I, u t X_B = f_B t) :=
  Iff.rfl

/-- Classical true solution of the homogeneous-initial-data 1D wave IBVP on `[0, +∞) ×ˢ [X_A, X_B]`
with Dirichlet boundary data `f_A` and `f_B`. -/
def IsTrueSolution (a X_A X_B : ℝ) (f_A f_B : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsTrueSolutionOn a X_A X_B (Ici 0) f_A f_B u

/-- Definitional unfolding of `IsTrueSolution`. -/
theorem isTrueSolution_def (a X_A X_B : ℝ) (f_A f_B : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTrueSolution a X_A X_B f_A f_B u = IsTrueSolutionOn a X_A X_B (Ici 0) f_A f_B u := by
  rfl

@[simp, grind =]
theorem isTrueSolution_iff {a X_A X_B : ℝ} {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsTrueSolution a X_A X_B f_A f_B u ↔ IsTrueSolutionOn a X_A X_B (Ici 0) f_A f_B u :=
  Iff.rfl

/-- Time-window restriction of `IsTrueSolutionOn` from `I` to `[0, T]` (`0 < T`). -/
theorem IsTrueSolutionOn.mono_Icc {a X_A X_B T : ℝ} {I : Set ℝ} {f_A f_B : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsTrueSolutionOn a X_A X_B I f_A f_B u) (hAB : X_A < X_B)
    (hT : 0 < T) (hI : UniqueDiffOn ℝ I) (hsub : Icc 0 T ⊆ I) :
    IsTrueSolutionOn a X_A X_B (Icc 0 T) f_A f_B u := by
  have hU0 : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hUΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  refine ⟨hu.1.mono hU0 hI hUΩ hUΩ hsub Subset.rfl, hu.2.1, fun x hx ↦ ?_,
    fun t ht ↦ hu.2.2.2.1 t (hsub ht), fun t ht ↦ hu.2.2.2.2 t (hsub ht)⟩
  rw [timeDerivWithin_mono hu.1.contDiffOn hU0 hI hsub ⟨le_rfl, hT.le⟩ hx]
  exact hu.2.2.1 x hx

/-! ### 2. Two-Subdomain Overlapping Partition and Waveforms -/

/-- Overlapping two-subdomain spatial partition of $\Omega = [X_{1A}, X_{2B}]$ into
$\Omega_1 = [X_{1A}, X_{1B}]$ and $\Omega_2 = [X_{2A}, X_{2B}]$ with
$X_{1A} < X_{2A} < X_{1B} < X_{2B}$. -/
@[ext]
structure OverlapPartition2 where
  /-- Left endpoint $X_A = X_{1A}$ of $\Omega_1$ and $\Omega$. -/
  X₁A : ℝ
  /-- Left endpoint $X_{2A}$ of $\Omega_2$ (output boundary in $\Omega_1$, input boundary for
  $\Omega_2$). -/
  X₂A : ℝ
  /-- Right endpoint $X_{1B}$ of $\Omega_1$ (input boundary for $\Omega_1$, output boundary in
  $\Omega_2$). -/
  X₁B : ℝ
  /-- Right endpoint $X_B = X_{2B}$ of $\Omega_2$ and $\Omega$. -/
  X₂B : ℝ
  /-- Strict left interior margin $X_{1A} < X_{2A}$. -/
  lt_left : X₁A < X₂A
  /-- Strict overlap $X_{2A} < X_{1B}$ ensuring $O_{1,2} = [X_{2A}, X_{1B}]$ has positive width. -/
  lt_overlap : X₂A < X₁B
  /-- Strict right interior margin $X_{1B} < X_{2B}$. -/
  lt_right : X₁B < X₂B

namespace OverlapPartition2

variable (P : OverlapPartition2)

/-- Full spatial domain $\Omega = [X_{1A}, X_{2B}]$. -/
@[expose] def domain : Set ℝ := Icc P.X₁A P.X₂B

/-- Left subdomain $\Omega_1 = [X_{1A}, X_{1B}]$. -/
@[expose] def subdomain1 : Set ℝ := Icc P.X₁A P.X₁B

/-- Right subdomain $\Omega_2 = [X_{2A}, X_{2B}]$. -/
@[expose] def subdomain2 : Set ℝ := Icc P.X₂A P.X₂B

/-- Overlapping region $O_{1,2} = \Omega_1 \cap \Omega_2$. -/
@[expose] def overlap : Set ℝ := P.subdomain1 ∩ P.subdomain2

/-- Width $\Delta X_{\mathrm{overlap}} = X_{1B} - X_{2A} > 0$ of the overlap region. -/
@[expose] def overlapWidth : ℝ := P.X₁B - P.X₂A

/-- Minimum time $\Delta \tau = \Delta X_{\mathrm{overlap}} / a$ required for a wave of speed $a$
to traverse the overlapping region. -/
@[expose] def minTransitTime (a : ℝ) : ℝ := P.overlapWidth / a

/-- Input boundary $x = X_{1B}$ for subdomain $\Omega_1$. -/
@[expose] def inputBoundary1 : ℝ := P.X₁B

/-- Input boundary $x = X_{2A}$ for subdomain $\Omega_2$. -/
@[expose] def inputBoundary2 : ℝ := P.X₂A

/-- Output boundary $x = X_{2A}$ in subdomain $\Omega_1$. -/
@[expose] def outputBoundary1 : ℝ := P.X₂A

/-- Output boundary $x = X_{1B}$ in subdomain $\Omega_2$. -/
@[expose] def outputBoundary2 : ℝ := P.X₁B

/-- Strict inequality $X_{1A} < X_{1B}$ on $\Omega_1$. -/
theorem lt_sub1 : P.X₁A < P.X₁B := P.lt_left.trans P.lt_overlap

/-- Strict inequality $X_{2A} < X_{2B}$ on $\Omega_2$. -/
theorem lt_sub2 : P.X₂A < P.X₂B := P.lt_overlap.trans P.lt_right

/-- Strict inequality $X_{1A} < X_{2B}$ on $\Omega$. -/
theorem lt_dom : P.X₁A < P.X₂B := P.lt_sub1.trans P.lt_right

/-- Interval characterization $O_{1,2} = \Omega_1 \cap \Omega_2 = [X_{2A}, X_{1B}]$. -/
@[simp]
theorem overlap_eq_Icc : P.overlap = Icc P.X₂A P.X₁B := by
  ext x
  simp only [overlap, subdomain1, subdomain2, mem_inter_iff, mem_Icc]
  constructor
  · rintro ⟨⟨_, hx1B⟩, ⟨hx2A, _⟩⟩
    exact ⟨hx2A, hx1B⟩
  · rintro ⟨hx2A, hx1B⟩
    exact ⟨⟨P.lt_left.le.trans hx2A, hx1B⟩, ⟨hx2A, hx1B.trans P.lt_right.le⟩⟩

/-- Nonemptiness of the overlapping region $O_{1,2}$. -/
theorem overlap_nonempty : P.overlap.Nonempty := by
  rw [P.overlap_eq_Icc]
  exact nonempty_Icc.mpr P.lt_overlap.le

/-- Union identity $\Omega_1 \cup \Omega_2 = \Omega$. -/
@[simp]
theorem subdomain1_union_subdomain2 : P.subdomain1 ∪ P.subdomain2 = P.domain := by
  ext x
  simp only [subdomain1, subdomain2, domain, mem_union, mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans P.lt_right.le⟩
    · exact ⟨P.lt_left.le.trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases hx : x ≤ P.X₁B
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr ⟨P.lt_overlap.le.trans (le_of_not_ge hx), h2⟩

/-- Subset inclusion $\Omega_1 \subseteq \Omega$. -/
theorem subdomain1_subset_domain : P.subdomain1 ⊆ P.domain :=
  Icc_subset_Icc_right P.lt_right.le

/-- Subset inclusion $\Omega_2 \subseteq \Omega$. -/
theorem subdomain2_subset_domain : P.subdomain2 ⊆ P.domain :=
  Icc_subset_Icc_left P.lt_left.le

/-- Positive overlap width $\Delta X_{\mathrm{overlap}} > 0$. -/
theorem overlapWidth_pos : 0 < P.overlapWidth :=
  sub_pos.mpr P.lt_overlap

/-- Positive minimum transit time $\Delta \tau > 0$ for $a > 0$. -/
theorem minTransitTime_pos {a : ℝ} (ha : 0 < a) : 0 < P.minTransitTime a :=
  div_pos P.overlapWidth_pos ha

/-- Distinctness of the input and output boundaries in $\Omega_1$. -/
theorem inputBoundary1_ne_outputBoundary1 : P.inputBoundary1 ≠ P.outputBoundary1 :=
  P.lt_overlap.ne'

/-- Distinctness of the input and output boundaries in $\Omega_2$. -/
theorem inputBoundary2_ne_outputBoundary2 : P.inputBoundary2 ≠ P.outputBoundary2 :=
  P.lt_overlap.ne

/-- Boundary flux input waveform $\partial_x p_1(t, X_{1B})$ for $\Omega_1$ restricted to a time
window `I`. -/
def boundaryInputWaveform1 (I : Set ℝ) (p₁ : ℝ → ℝ → ℝ) : I → ℝ :=
  I.domRestrict fun t ↦ spaceDerivWithin P.subdomain1 p₁ t P.inputBoundary1

/-- Definitional unfolding of `boundaryInputWaveform1`. -/
theorem boundaryInputWaveform1_def (I : Set ℝ) (p₁ : ℝ → ℝ → ℝ) :
    P.boundaryInputWaveform1 I p₁ =
      I.domRestrict fun t ↦ spaceDerivWithin P.subdomain1 p₁ t P.inputBoundary1 := by
  rfl

@[simp, grind =]
theorem boundaryInputWaveform1_apply (I : Set ℝ) (p₁ : ℝ → ℝ → ℝ) (t : I) :
    P.boundaryInputWaveform1 I p₁ t = spaceDerivWithin P.subdomain1 p₁ t.1 P.X₁B := by
  rfl

/-- Boundary flux input waveform $\partial_x p_2(t, X_{2A})$ for $\Omega_2$ restricted to a time
window `I`. -/
def boundaryInputWaveform2 (I : Set ℝ) (p₂ : ℝ → ℝ → ℝ) : I → ℝ :=
  I.domRestrict fun t ↦ spaceDerivWithin P.subdomain2 p₂ t P.inputBoundary2

/-- Definitional unfolding of `boundaryInputWaveform2`. -/
theorem boundaryInputWaveform2_def (I : Set ℝ) (p₂ : ℝ → ℝ → ℝ) :
    P.boundaryInputWaveform2 I p₂ =
      I.domRestrict fun t ↦ spaceDerivWithin P.subdomain2 p₂ t P.inputBoundary2 := by
  rfl

@[simp, grind =]
theorem boundaryInputWaveform2_apply (I : Set ℝ) (p₂ : ℝ → ℝ → ℝ) (t : I) :
    P.boundaryInputWaveform2 I p₂ t = spaceDerivWithin P.subdomain2 p₂ t.1 P.X₂A := by
  rfl

/-- Boundary flux output waveform $\partial_x p_1(t, X_{2A})$ in $\Omega_1$ restricted to a time
window `I`. -/
def boundaryOutputWaveform1 (I : Set ℝ) (p₁ : ℝ → ℝ → ℝ) : I → ℝ :=
  I.domRestrict fun t ↦ spaceDerivWithin P.subdomain1 p₁ t P.outputBoundary1

/-- Definitional unfolding of `boundaryOutputWaveform1`. -/
theorem boundaryOutputWaveform1_def (I : Set ℝ) (p₁ : ℝ → ℝ → ℝ) :
    P.boundaryOutputWaveform1 I p₁ =
      I.domRestrict fun t ↦ spaceDerivWithin P.subdomain1 p₁ t P.outputBoundary1 := by
  rfl

@[simp, grind =]
theorem boundaryOutputWaveform1_apply (I : Set ℝ) (p₁ : ℝ → ℝ → ℝ) (t : I) :
    P.boundaryOutputWaveform1 I p₁ t = spaceDerivWithin P.subdomain1 p₁ t.1 P.X₂A := by
  rfl

/-- Boundary flux output waveform $\partial_x p_2(t, X_{1B})$ in $\Omega_2$ restricted to a time
window `I`. -/
def boundaryOutputWaveform2 (I : Set ℝ) (p₂ : ℝ → ℝ → ℝ) : I → ℝ :=
  I.domRestrict fun t ↦ spaceDerivWithin P.subdomain2 p₂ t P.outputBoundary2

/-- Definitional unfolding of `boundaryOutputWaveform2`. -/
theorem boundaryOutputWaveform2_def (I : Set ℝ) (p₂ : ℝ → ℝ → ℝ) :
    P.boundaryOutputWaveform2 I p₂ =
      I.domRestrict fun t ↦ spaceDerivWithin P.subdomain2 p₂ t P.outputBoundary2 := by
  rfl

@[simp, grind =]
theorem boundaryOutputWaveform2_apply (I : Set ℝ) (p₂ : ℝ → ℝ → ℝ) (t : I) :
    P.boundaryOutputWaveform2 I p₂ t = spaceDerivWithin P.subdomain2 p₂ t.1 P.X₁B := by
  rfl

/-- Relational correspondence between a boundary input waveform `(x_in, w_in)` of one subdomain in
`P` on time window `I` and a boundary output waveform `(x_out, w_out)` of its adjacent subdomain in
`P` evaluated at the same spatial boundary coordinate (`x_in = x_out`). -/
def AreCorrespondingWaveforms (I : Set ℝ) (p₁ p₂ : ℝ → ℝ → ℝ)
    (x_in : ℝ) (w_in : I → ℝ) (x_out : ℝ) (w_out : I → ℝ) : Prop :=
  x_in = x_out ∧
    ((x_in = P.inputBoundary1 ∧ w_in = P.boundaryInputWaveform1 I p₁ ∧
        x_out = P.outputBoundary2 ∧ w_out = P.boundaryOutputWaveform2 I p₂) ∨
      (x_in = P.inputBoundary2 ∧ w_in = P.boundaryInputWaveform2 I p₂ ∧
        x_out = P.outputBoundary1 ∧ w_out = P.boundaryOutputWaveform1 I p₁))

/-- Definitional unfolding of `OverlapPartition2.AreCorrespondingWaveforms`. -/
theorem areCorrespondingWaveforms_def (I : Set ℝ) (p₁ p₂ : ℝ → ℝ → ℝ)
    (x_in : ℝ) (w_in : I → ℝ) (x_out : ℝ) (w_out : I → ℝ) :
    P.AreCorrespondingWaveforms I p₁ p₂ x_in w_in x_out w_out =
      (x_in = x_out ∧
        ((x_in = P.inputBoundary1 ∧ w_in = P.boundaryInputWaveform1 I p₁ ∧
            x_out = P.outputBoundary2 ∧ w_out = P.boundaryOutputWaveform2 I p₂) ∨
          (x_in = P.inputBoundary2 ∧ w_in = P.boundaryInputWaveform2 I p₂ ∧
            x_out = P.outputBoundary1 ∧ w_out = P.boundaryOutputWaveform1 I p₁))) := by
  rfl

@[simp, grind =]
theorem areCorrespondingWaveforms_iff {I : Set ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    {x_in : ℝ} {w_in : I → ℝ} {x_out : ℝ} {w_out : I → ℝ} :
    P.AreCorrespondingWaveforms I p₁ p₂ x_in w_in x_out w_out ↔
      x_in = x_out ∧
        ((x_in = P.inputBoundary1 ∧ w_in = P.boundaryInputWaveform1 I p₁ ∧
            x_out = P.outputBoundary2 ∧ w_out = P.boundaryOutputWaveform2 I p₂) ∨
          (x_in = P.inputBoundary2 ∧ w_in = P.boundaryInputWaveform2 I p₂ ∧
            x_out = P.outputBoundary1 ∧ w_out = P.boundaryOutputWaveform1 I p₁)) :=
  Iff.rfl

/-- The boundary input waveform of $\Omega_1$ at $X_{1B}$ and the boundary output waveform of
$\Omega_2$ at $X_{1B}$ are corresponding waveforms on `I`. -/
theorem areCorrespondingWaveforms_one_two (I : Set ℝ) (p₁ p₂ : ℝ → ℝ → ℝ) :
    P.AreCorrespondingWaveforms I p₁ p₂ P.inputBoundary1 (P.boundaryInputWaveform1 I p₁)
      P.outputBoundary2 (P.boundaryOutputWaveform2 I p₂) :=
  ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The boundary input waveform of $\Omega_2$ at $X_{2A}$ and the boundary output waveform of
$\Omega_1$ at $X_{2A}$ are corresponding waveforms on `I`. -/
theorem areCorrespondingWaveforms_two_one (I : Set ℝ) (p₁ p₂ : ℝ → ℝ → ℝ) :
    P.AreCorrespondingWaveforms I p₁ p₂ P.inputBoundary2 (P.boundaryInputWaveform2 I p₂)
      P.outputBoundary1 (P.boundaryOutputWaveform1 I p₁) :=
  ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Input and output waveforms evaluated at the distinct boundaries $X_{1B} \ne X_{2A}$ of the same
subdomain $\Omega_1$ are never corresponding waveforms. -/
theorem not_areCorrespondingWaveforms_same_subdomain (I : Set ℝ) (p₁ p₂ : ℝ → ℝ → ℝ)
    (w_in w_out : I → ℝ) :
    ¬ P.AreCorrespondingWaveforms I p₁ p₂ P.inputBoundary1 w_in P.outputBoundary1 w_out :=
  fun h ↦ P.inputBoundary1_ne_outputBoundary1 h.1

/-- Equality of every pair of corresponding waveforms on `I` is equivalent to the pointwise Neumann
flux transmission conditions at $X_{1B}$ and $X_{2A}$. -/
theorem correspondingWaveforms_eq_iff {I : Set ℝ} {p₁ p₂ : ℝ → ℝ → ℝ} :
    (∀ x_in w_in x_out w_out,
        P.AreCorrespondingWaveforms I p₁ p₂ x_in w_in x_out w_out → w_in = w_out) ↔
      P.boundaryInputWaveform1 I p₁ = P.boundaryOutputWaveform2 I p₂ ∧
        P.boundaryInputWaveform2 I p₂ = P.boundaryOutputWaveform1 I p₁ := by
  constructor
  · intro h
    exact ⟨h _ _ _ _ (P.areCorrespondingWaveforms_one_two I p₁ p₂),
      h _ _ _ _ (P.areCorrespondingWaveforms_two_one I p₁ p₂)⟩
  · rintro ⟨h12, h21⟩ x_in w_in x_out w_out ⟨_, hcases⟩
    rcases hcases with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
    · exact h12
    · exact h21

end OverlapPartition2

/-! ### 3. Decomposed and Predictive Subdomain Problems -/

/-- Coupled Neumann wave problem on the left subdomain $\Omega_1 = [X_{1A}, X_{1B}]$ over a time
set `I` (`0 ∈ I`): `p₁` solves the wave equation on `I ×ˢ [X₁A, X₁B]` with zero initial conditions,
left Dirichlet condition `f_A`, and boundary input waveform matching the corresponding output
waveform of `p₂` at $X_{1B}$. -/
def IsSubdomain1DecompSolOn (P : OverlapPartition2) (a : ℝ) (I : Set ℝ) (f_A : ℝ → ℝ)
    (p₁ p₂ : ℝ → ℝ → ℝ) : Prop :=
  IsWave1DSolOn a I P.subdomain1 p₁ ∧
    (∀ x ∈ P.subdomain1, p₁ 0 x = 0) ∧
    (∀ x ∈ P.subdomain1, timeDerivWithin I p₁ 0 x = 0) ∧
    (∀ t ∈ I, p₁ t P.X₁A = f_A t) ∧
    P.boundaryInputWaveform1 I p₁ = P.boundaryOutputWaveform2 I p₂

/-- Definitional unfolding of `IsSubdomain1DecompSolOn`. -/
theorem isSubdomain1DecompSolOn_def (P : OverlapPartition2) (a : ℝ) (I : Set ℝ) (f_A : ℝ → ℝ)
    (p₁ p₂ : ℝ → ℝ → ℝ) :
    IsSubdomain1DecompSolOn P a I f_A p₁ p₂ =
      (IsWave1DSolOn a I P.subdomain1 p₁ ∧
        (∀ x ∈ P.subdomain1, p₁ 0 x = 0) ∧
        (∀ x ∈ P.subdomain1, timeDerivWithin I p₁ 0 x = 0) ∧
        (∀ t ∈ I, p₁ t P.X₁A = f_A t) ∧
        P.boundaryInputWaveform1 I p₁ = P.boundaryOutputWaveform2 I p₂) := by
  rfl

@[simp, grind =]
theorem isSubdomain1DecompSolOn_iff {P : OverlapPartition2} {a : ℝ} {I : Set ℝ} {f_A : ℝ → ℝ}
    {p₁ p₂ : ℝ → ℝ → ℝ} :
    IsSubdomain1DecompSolOn P a I f_A p₁ p₂ ↔
      IsWave1DSolOn a I P.subdomain1 p₁ ∧
        (∀ x ∈ P.subdomain1, p₁ 0 x = 0) ∧
        (∀ x ∈ P.subdomain1, timeDerivWithin I p₁ 0 x = 0) ∧
        (∀ t ∈ I, p₁ t P.X₁A = f_A t) ∧
        (∀ t ∈ I, spaceDerivWithin P.subdomain1 p₁ t P.X₁B =
          spaceDerivWithin P.subdomain2 p₂ t P.X₁B) := by
  rw [isSubdomain1DecompSolOn_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    ext ⟨t, ht⟩
    exact h t ht

/-- Coupled Neumann wave problem on the right subdomain $\Omega_2 = [X_{2A}, X_{2B}]$ over a time
set `I` (`0 ∈ I`): `p₂` solves the wave equation on `I ×ˢ [X₂A, X₂B]` with zero initial conditions,
boundary input waveform matching the corresponding output waveform of `p₁` at $X_{2A}$, and right
Dirichlet condition `f_B`. -/
def IsSubdomain2DecompSolOn (P : OverlapPartition2) (a : ℝ) (I : Set ℝ) (f_B : ℝ → ℝ)
    (p₁ p₂ : ℝ → ℝ → ℝ) : Prop :=
  IsWave1DSolOn a I P.subdomain2 p₂ ∧
    (∀ x ∈ P.subdomain2, p₂ 0 x = 0) ∧
    (∀ x ∈ P.subdomain2, timeDerivWithin I p₂ 0 x = 0) ∧
    P.boundaryInputWaveform2 I p₂ = P.boundaryOutputWaveform1 I p₁ ∧
    (∀ t ∈ I, p₂ t P.X₂B = f_B t)

/-- Definitional unfolding of `IsSubdomain2DecompSolOn`. -/
theorem isSubdomain2DecompSolOn_def (P : OverlapPartition2) (a : ℝ) (I : Set ℝ) (f_B : ℝ → ℝ)
    (p₁ p₂ : ℝ → ℝ → ℝ) :
    IsSubdomain2DecompSolOn P a I f_B p₁ p₂ =
      (IsWave1DSolOn a I P.subdomain2 p₂ ∧
        (∀ x ∈ P.subdomain2, p₂ 0 x = 0) ∧
        (∀ x ∈ P.subdomain2, timeDerivWithin I p₂ 0 x = 0) ∧
        P.boundaryInputWaveform2 I p₂ = P.boundaryOutputWaveform1 I p₁ ∧
        (∀ t ∈ I, p₂ t P.X₂B = f_B t)) := by
  rfl

@[simp, grind =]
theorem isSubdomain2DecompSolOn_iff {P : OverlapPartition2} {a : ℝ} {I : Set ℝ} {f_B : ℝ → ℝ}
    {p₁ p₂ : ℝ → ℝ → ℝ} :
    IsSubdomain2DecompSolOn P a I f_B p₁ p₂ ↔
      IsWave1DSolOn a I P.subdomain2 p₂ ∧
        (∀ x ∈ P.subdomain2, p₂ 0 x = 0) ∧
        (∀ x ∈ P.subdomain2, timeDerivWithin I p₂ 0 x = 0) ∧
        (∀ t ∈ I, spaceDerivWithin P.subdomain2 p₂ t P.X₂A =
          spaceDerivWithin P.subdomain1 p₁ t P.X₂A) ∧
        (∀ t ∈ I, p₂ t P.X₂B = f_B t) := by
  rw [isSubdomain2DecompSolOn_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    ext ⟨t, ht⟩
    exact h t ht

/-- Coupled Neumann wave problem on the left subdomain $\Omega_1$ over `[0, +∞)`. -/
def IsSubdomain1DecompSol (P : OverlapPartition2) (a : ℝ) (f_A : ℝ → ℝ)
    (p₁ p₂ : ℝ → ℝ → ℝ) : Prop :=
  IsSubdomain1DecompSolOn P a (Ici 0) f_A p₁ p₂

@[simp, grind =]
theorem isSubdomain1DecompSol_iff {P : OverlapPartition2} {a : ℝ} {f_A : ℝ → ℝ}
    {p₁ p₂ : ℝ → ℝ → ℝ} :
    IsSubdomain1DecompSol P a f_A p₁ p₂ ↔ IsSubdomain1DecompSolOn P a (Ici 0) f_A p₁ p₂ :=
  Iff.rfl

/-- Coupled Neumann wave problem on the right subdomain $\Omega_2$ over `[0, +∞)`. -/
def IsSubdomain2DecompSol (P : OverlapPartition2) (a : ℝ) (f_B : ℝ → ℝ)
    (p₁ p₂ : ℝ → ℝ → ℝ) : Prop :=
  IsSubdomain2DecompSolOn P a (Ici 0) f_B p₁ p₂

@[simp, grind =]
theorem isSubdomain2DecompSol_iff {P : OverlapPartition2} {a : ℝ} {f_B : ℝ → ℝ}
    {p₁ p₂ : ℝ → ℝ → ℝ} :
    IsSubdomain2DecompSol P a f_B p₁ p₂ ↔ IsSubdomain2DecompSolOn P a (Ici 0) f_B p₁ p₂ :=
  Iff.rfl

/-- Predictive solution $\hat p_1$ of subdomain $\Omega_1$ on `[T_start, T_start + ΔT_pred]`:
Cauchy data at `T_start` match the reference solution `u` (measured on `I_u`), left boundary
matches `f_A`, and the boundary input waveform at `X₁B` is predicted to vanish identically. -/
def IsPredictiveSol1 (P : OverlapPartition2) (a T_start ΔT_pred : ℝ) (I_u : Set ℝ)
    (f_A : ℝ → ℝ) (u pHat₁ : ℝ → ℝ → ℝ) : Prop :=
  let I_pred := Icc T_start (T_start + ΔT_pred)
  IsWave1DSolOn a I_pred P.subdomain1 pHat₁ ∧
    (∀ x ∈ P.subdomain1, pHat₁ T_start x = u T_start x) ∧
    (∀ x ∈ P.subdomain1, timeDerivWithin I_pred pHat₁ T_start x =
      timeDerivWithin I_u u T_start x) ∧
    (∀ t ∈ I_pred, pHat₁ t P.X₁A = f_A t) ∧
    P.boundaryInputWaveform1 I_pred pHat₁ = 0

/-- Definitional unfolding of `IsPredictiveSol1`. -/
theorem isPredictiveSol1_def (P : OverlapPartition2) (a T_start ΔT_pred : ℝ) (I_u : Set ℝ)
    (f_A : ℝ → ℝ) (u pHat₁ : ℝ → ℝ → ℝ) :
    IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁ =
      (let I_pred := Icc T_start (T_start + ΔT_pred)
       IsWave1DSolOn a I_pred P.subdomain1 pHat₁ ∧
         (∀ x ∈ P.subdomain1, pHat₁ T_start x = u T_start x) ∧
         (∀ x ∈ P.subdomain1, timeDerivWithin I_pred pHat₁ T_start x =
           timeDerivWithin I_u u T_start x) ∧
         (∀ t ∈ I_pred, pHat₁ t P.X₁A = f_A t) ∧
         P.boundaryInputWaveform1 I_pred pHat₁ = 0) := by
  rfl

@[simp, grind =]
theorem isPredictiveSol1_iff {P : OverlapPartition2} {a T_start ΔT_pred : ℝ} {I_u : Set ℝ}
    {f_A : ℝ → ℝ} {u pHat₁ : ℝ → ℝ → ℝ} :
    IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁ ↔
      IsWave1DSolOn a (Icc T_start (T_start + ΔT_pred)) P.subdomain1 pHat₁ ∧
        (∀ x ∈ P.subdomain1, pHat₁ T_start x = u T_start x) ∧
        (∀ x ∈ P.subdomain1,
          timeDerivWithin (Icc T_start (T_start + ΔT_pred)) pHat₁ T_start x =
            timeDerivWithin I_u u T_start x) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT_pred), pHat₁ t P.X₁A = f_A t) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT_pred),
          spaceDerivWithin P.subdomain1 pHat₁ t P.X₁B = 0) := by
  rw [isPredictiveSol1_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    ext ⟨t, ht⟩
    exact h t ht

/-- Predictive solution $\hat p_2$ of subdomain $\Omega_2$ on `[T_start, T_start + ΔT_pred]`:
Cauchy data at `T_start` match `u`, the boundary input waveform at `X₂A` is predicted to vanish
identically, and right boundary matches `f_B`. -/
def IsPredictiveSol2 (P : OverlapPartition2) (a T_start ΔT_pred : ℝ) (I_u : Set ℝ)
    (f_B : ℝ → ℝ) (u pHat₂ : ℝ → ℝ → ℝ) : Prop :=
  let I_pred := Icc T_start (T_start + ΔT_pred)
  IsWave1DSolOn a I_pred P.subdomain2 pHat₂ ∧
    (∀ x ∈ P.subdomain2, pHat₂ T_start x = u T_start x) ∧
    (∀ x ∈ P.subdomain2, timeDerivWithin I_pred pHat₂ T_start x =
      timeDerivWithin I_u u T_start x) ∧
    P.boundaryInputWaveform2 I_pred pHat₂ = 0 ∧
    (∀ t ∈ I_pred, pHat₂ t P.X₂B = f_B t)

/-- Definitional unfolding of `IsPredictiveSol2`. -/
theorem isPredictiveSol2_def (P : OverlapPartition2) (a T_start ΔT_pred : ℝ) (I_u : Set ℝ)
    (f_B : ℝ → ℝ) (u pHat₂ : ℝ → ℝ → ℝ) :
    IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂ =
      (let I_pred := Icc T_start (T_start + ΔT_pred)
       IsWave1DSolOn a I_pred P.subdomain2 pHat₂ ∧
         (∀ x ∈ P.subdomain2, pHat₂ T_start x = u T_start x) ∧
         (∀ x ∈ P.subdomain2, timeDerivWithin I_pred pHat₂ T_start x =
           timeDerivWithin I_u u T_start x) ∧
         P.boundaryInputWaveform2 I_pred pHat₂ = 0 ∧
         (∀ t ∈ I_pred, pHat₂ t P.X₂B = f_B t)) := by
  rfl

@[simp, grind =]
theorem isPredictiveSol2_iff {P : OverlapPartition2} {a T_start ΔT_pred : ℝ} {I_u : Set ℝ}
    {f_B : ℝ → ℝ} {u pHat₂ : ℝ → ℝ → ℝ} :
    IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂ ↔
      IsWave1DSolOn a (Icc T_start (T_start + ΔT_pred)) P.subdomain2 pHat₂ ∧
        (∀ x ∈ P.subdomain2, pHat₂ T_start x = u T_start x) ∧
        (∀ x ∈ P.subdomain2,
          timeDerivWithin (Icc T_start (T_start + ΔT_pred)) pHat₂ T_start x =
            timeDerivWithin I_u u T_start x) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT_pred),
          spaceDerivWithin P.subdomain2 pHat₂ t P.X₂A = 0) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT_pred), pHat₂ t P.X₂B = f_B t) := by
  rw [isPredictiveSol2_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    ext ⟨t, ht⟩
    exact h t ht

/-! ### 4. $N$-Subdomain 1D Overlapping Chain Partition -/

/-- One-dimensional chain partition of $\Omega = [X_{0A}, X_{nB}]$ into $N = n + 1$ overlapping
subdomains $\Omega_i = [X_{iA}, X_{iB}]$ ($i \in \mathrm{Fin}(n + 1)$) satisfying
$X_{iA} < X_{(i+1)A} < X_{iB} < X_{(i+1)B}$. -/
@[ext]
structure OverlapChain (n : ℕ) where
  /-- Left endpoint $X_{iA}$ of subdomain $\Omega_i$. -/
  XA : Fin (n + 1) → ℝ
  /-- Right endpoint $X_{iB}$ of subdomain $\Omega_i$. -/
  XB : Fin (n + 1) → ℝ
  /-- Nondegeneracy $X_{iA} < X_{iB}$ of each subdomain. -/
  lt_sub : ∀ i : Fin (n + 1), XA i < XB i
  /-- Adjacent overlap ordering $X_{iA} < X_{(i+1)A} < X_{iB} < X_{(i+1)B}$. -/
  adj_overlap : ∀ i : Fin n,
    XA i.castSucc < XA i.succ ∧ XA i.succ < XB i.castSucc ∧ XB i.castSucc < XB i.succ

namespace OverlapChain

variable {n : ℕ} (C : OverlapChain n)

/-- Full spatial domain $\Omega = [X_{0A}, X_{nB}]$. -/
@[expose] def domain : Set ℝ := Icc (C.XA 0) (C.XB (Fin.last n))

/-- The $i$-th subdomain $\Omega_i = [X_{iA}, X_{iB}]$. -/
@[expose] def subdomain (i : Fin (n + 1)) : Set ℝ := Icc (C.XA i) (C.XB i)

/-- Overlap width $X_{iB} - X_{(i+1)A} > 0$ of the $i$-th adjacent interface $(i, i + 1)$. -/
@[expose] def adjOverlapWidth (i : Fin n) : ℝ := C.XB i.castSucc - C.XA i.succ

/-- Canonical embedding of a two-subdomain `OverlapPartition2` as an `OverlapChain 1`. -/
def ofPartition2 (P : OverlapPartition2) : OverlapChain 1 where
  XA := ![P.X₁A, P.X₂A]
  XB := ![P.X₁B, P.X₂B]
  lt_sub i := by
    fin_cases i
    · exact P.lt_sub1
    · exact P.lt_sub2
  adj_overlap i := by
    fin_cases i
    exact ⟨P.lt_left, P.lt_overlap, P.lt_right⟩

@[simp]
theorem ofPartition2_XA (P : OverlapPartition2) : (ofPartition2 P).XA = ![P.X₁A, P.X₂A] := by
  rfl

@[simp]
theorem ofPartition2_XB (P : OverlapPartition2) : (ofPartition2 P).XB = ![P.X₁B, P.X₂B] := by
  rfl

private lemma monotone_XA : Monotone C.XA := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
      have : i = 0 := Fin.le_zero_iff.mp hij
      subst this
      exact le_rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (C.adj_overlap k).1.le

private lemma monotone_XB : Monotone C.XB := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
      have : i = 0 := Fin.le_zero_iff.mp hij
      subst this
      exact le_rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (C.adj_overlap k).2.2.le

/-- Strict inequality $X_{0A} < X_{nB}$ on the global domain $\Omega$. -/
theorem lt_dom : C.XA 0 < C.XB (Fin.last n) :=
  (C.lt_sub 0).trans_le (C.monotone_XB (Fin.zero_le (Fin.last n)))

/-- Every subdomain $\Omega_i$ is contained in $\Omega = [X_{0A}, X_{nB}]$. -/
theorem subdomain_subset_domain (i : Fin (n + 1)) : C.subdomain i ⊆ C.domain :=
  Icc_subset_Icc (C.monotone_XA (Fin.zero_le i)) (C.monotone_XB (Fin.le_last i))

/-- Positive overlap width $X_{iB} - X_{(i+1)A} > 0$ on every adjacent interface. -/
theorem adjOverlapWidth_pos (i : Fin n) : 0 < C.adjOverlapWidth i :=
  sub_pos.mpr (C.adj_overlap i).2.1

/-- Adjacent overlap intersection $\Omega_i \cap \Omega_{i+1} = [X_{(i+1)A}, X_{iB}]$. -/
theorem subdomain_inter_succ (i : Fin n) :
    C.subdomain i.castSucc ∩ C.subdomain i.succ = Icc (C.XA i.succ) (C.XB i.castSucc) := by
  have h := C.adj_overlap i
  ext x
  simp only [subdomain, mem_inter_iff, mem_Icc]
  constructor
  · rintro ⟨⟨_, h1B⟩, ⟨h2A, _⟩⟩
    exact ⟨h2A, h1B⟩
  · rintro ⟨h2A, h1B⟩
    exact ⟨⟨h.1.le.trans h2A, h1B⟩, ⟨h2A, h1B.trans h.2.2.le⟩⟩

/-- Nonemptiness of every adjacent overlap $\Omega_i \cap \Omega_{i+1}$. -/
theorem subdomain_inter_succ_nonempty (i : Fin n) :
    (C.subdomain i.castSucc ∩ C.subdomain i.succ).Nonempty := by
  rw [C.subdomain_inter_succ i]
  exact nonempty_Icc.mpr (C.adj_overlap i).2.1.le

/-- Right-facing output boundary $X_{(i+1)A} \in \Omega_i$ for $0 \le i < n$. -/
@[expose] def rightOutputBoundary (i : Fin n) : ℝ := C.XA i.succ

/-- Left-facing output boundary $X_{iB} \in \Omega_{i+1}$ for $0 \le i < n$. -/
@[expose] def leftOutputBoundary (i : Fin n) : ℝ := C.XB i.castSucc

/-- Membership $X_{(i+1)A} \in \Omega_i$ of the right-facing output boundary. -/
theorem rightOutputBoundary_mem_subdomain (i : Fin n) :
    C.rightOutputBoundary i ∈ C.subdomain i.castSucc :=
  ⟨(C.adj_overlap i).1.le, (C.adj_overlap i).2.1.le⟩

/-- Membership $X_{iB} \in \Omega_{i+1}$ of the left-facing output boundary. -/
theorem leftOutputBoundary_mem_subdomain (i : Fin n) :
    C.leftOutputBoundary i ∈ C.subdomain i.succ :=
  ⟨(C.adj_overlap i).2.1.le, (C.adj_overlap i).2.2.le⟩

/-- Right boundary input waveform $\partial_x p_i(t, X_{iB})$ for $\Omega_i$ ($0 \le i < n$)
restricted to `I`. -/
def rightInputWaveform (I : Set ℝ) (p : Fin (n + 1) → ℝ → ℝ → ℝ) (i : Fin n) : I → ℝ :=
  I.domRestrict fun t ↦ spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XB i.castSucc)

/-- Left boundary input waveform $\partial_x p_{i+1}(t, X_{(i+1)A})$ for $\Omega_{i+1}$
($0 \le i < n$) restricted to `I`. -/
def leftInputWaveform (I : Set ℝ) (p : Fin (n + 1) → ℝ → ℝ → ℝ) (i : Fin n) : I → ℝ :=
  I.domRestrict fun t ↦ spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XA i.succ)

/-- Left-facing boundary output waveform $\partial_x p_{i+1}(t, X_{iB})$ in $\Omega_{i+1}$
($0 \le i < n$) restricted to `I`. -/
def leftOutputWaveform (I : Set ℝ) (p : Fin (n + 1) → ℝ → ℝ → ℝ) (i : Fin n) : I → ℝ :=
  I.domRestrict fun t ↦
    spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.leftOutputBoundary i)

/-- Right-facing boundary output waveform $\partial_x p_i(t, X_{(i+1)A})$ in $\Omega_i$
($0 \le i < n$) restricted to `I`. -/
def rightOutputWaveform (I : Set ℝ) (p : Fin (n + 1) → ℝ → ℝ → ℝ) (i : Fin n) : I → ℝ :=
  I.domRestrict fun t ↦
    spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.rightOutputBoundary i)

/-- Relational correspondence between an interior boundary input waveform `(x_in, w_in)` of a
subdomain in `C` on time window `I` and the boundary output waveform `(x_out, w_out)` of its
adjacent subdomain in `C` sharing the same spatial boundary coordinate (`x_in = x_out`). -/
def AreCorrespondingWaveforms (I : Set ℝ) (p : Fin (n + 1) → ℝ → ℝ → ℝ)
    (x_in : ℝ) (w_in : I → ℝ) (x_out : ℝ) (w_out : I → ℝ) : Prop :=
  x_in = x_out ∧
    ∃ i : Fin n,
      (x_in = C.XB i.castSucc ∧ w_in = C.rightInputWaveform I p i ∧
          x_out = C.leftOutputBoundary i ∧ w_out = C.leftOutputWaveform I p i) ∨
        (x_in = C.XA i.succ ∧ w_in = C.leftInputWaveform I p i ∧
          x_out = C.rightOutputBoundary i ∧ w_out = C.rightOutputWaveform I p i)

/-- Equality of every pair of corresponding waveforms along `C` on `I` is equivalent to the
pointwise Neumann flux transmission conditions across all $n$ adjacent subdomain interfaces. -/
theorem correspondingWaveforms_eq_iff {I : Set ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ} :
    (∀ x_in w_in x_out w_out,
        C.AreCorrespondingWaveforms I p x_in w_in x_out w_out → w_in = w_out) ↔
      (∀ i : Fin n, ∀ t ∈ I,
          spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XB i.castSucc) =
            spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XB i.castSucc)) ∧
        (∀ i : Fin n, ∀ t ∈ I,
          spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XA i.succ) =
            spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XA i.succ)) := by
  constructor
  · intro h
    refine ⟨fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · have heq := h (C.XB i.castSucc) (C.rightInputWaveform I p i)
        (C.leftOutputBoundary i) (C.leftOutputWaveform I p i)
        ⟨rfl, i, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      exact congrFun heq ⟨t, ht⟩
    · have heq := h (C.XA i.succ) (C.leftInputWaveform I p i)
        (C.rightOutputBoundary i) (C.rightOutputWaveform I p i)
        ⟨rfl, i, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      exact congrFun heq ⟨t, ht⟩
  · rintro ⟨hB, hA⟩ x_in w_in x_out w_out ⟨_, i, hcases⟩
    rcases hcases with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
    · ext ⟨t, ht⟩
      exact hB i t ht
    · ext ⟨t, ht⟩
      exact hA i t ht

/-- Decomposed $N$-subdomain system on time set `I` (`0 ∈ I`) with Neumann transmission on all
interior subdomain boundaries and outer Dirichlet data `f_A`, `f_B`. -/
def IsChainDecompSolOn (a : ℝ) (I : Set ℝ) (f_A f_B : ℝ → ℝ)
    (p : Fin (n + 1) → ℝ → ℝ → ℝ) : Prop :=
  (∀ i : Fin (n + 1), IsWave1DSolOn a I (C.subdomain i) (p i)) ∧
    (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, p i 0 x = 0) ∧
    (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, timeDerivWithin I (p i) 0 x = 0) ∧
    (∀ t ∈ I, p 0 t (C.XA 0) = f_A t) ∧
    (∀ t ∈ I, p (Fin.last n) t (C.XB (Fin.last n)) = f_B t) ∧
    (∀ x_in w_in x_out w_out,
      C.AreCorrespondingWaveforms I p x_in w_in x_out w_out → w_in = w_out)

@[simp, grind =]
theorem isChainDecompSolOn_iff {a : ℝ} {I : Set ℝ} {f_A f_B : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ → ℝ → ℝ} :
    C.IsChainDecompSolOn a I f_A f_B p ↔
      (∀ i : Fin (n + 1), IsWave1DSolOn a I (C.subdomain i) (p i)) ∧
        (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, p i 0 x = 0) ∧
        (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, timeDerivWithin I (p i) 0 x = 0) ∧
        (∀ t ∈ I, p 0 t (C.XA 0) = f_A t) ∧
        (∀ t ∈ I, p (Fin.last n) t (C.XB (Fin.last n)) = f_B t) ∧
        (∀ i : Fin n, ∀ t ∈ I,
          spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XB i.castSucc) =
            spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XB i.castSucc)) ∧
        (∀ i : Fin n, ∀ t ∈ I,
          spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XA i.succ) =
            spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XA i.succ)) := by
  unfold IsChainDecompSolOn
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ C.correspondingWaveforms_eq_iff

/-- Decomposed $N$-subdomain system on `[0, +∞)`. -/
def IsChainDecompSol (a : ℝ) (f_A f_B : ℝ → ℝ) (p : Fin (n + 1) → ℝ → ℝ → ℝ) : Prop :=
  C.IsChainDecompSolOn a (Ici 0) f_A f_B p

@[simp, grind =]
theorem isChainDecompSol_iff {a : ℝ} {f_A f_B : ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ} :
    C.IsChainDecompSol a f_A f_B p ↔ C.IsChainDecompSolOn a (Ici 0) f_A f_B p :=
  Iff.rfl

/-- Predictive $N$-subdomain family $\hat p_i$ on `[T_start, T_start + ΔT_pred]`: each $\hat p_i$
matches the Cauchy data of `u` at `T_start`, satisfies `f_A` at `XA 0` (when `i = 0`) and `f_B` at
`XB (last n)` (when `i = last n`), and sets homogeneous Neumann boundary flux `0` on every interior
input boundary ($X_{iB}$ for $i < n$, and $X_{iA}$ for $i > 0$). -/
def IsChainPredictiveSol (a T_start ΔT_pred : ℝ) (I_u : Set ℝ) (f_A f_B : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (pHat : Fin (n + 1) → ℝ → ℝ → ℝ) : Prop :=
  let I_pred := Icc T_start (T_start + ΔT_pred)
  (∀ i : Fin (n + 1), IsWave1DSolOn a I_pred (C.subdomain i) (pHat i)) ∧
    (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, pHat i T_start x = u T_start x) ∧
    (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i,
      timeDerivWithin I_pred (pHat i) T_start x = timeDerivWithin I_u u T_start x) ∧
    (∀ t ∈ I_pred, pHat 0 t (C.XA 0) = f_A t) ∧
    (∀ t ∈ I_pred, pHat (Fin.last n) t (C.XB (Fin.last n)) = f_B t) ∧
    (∀ i : Fin n, ∀ t ∈ I_pred,
      spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XB i.castSucc) = 0) ∧
    (∀ i : Fin n, ∀ t ∈ I_pred,
      spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XA i.succ) = 0)

@[simp, grind =]
theorem isChainPredictiveSol_iff {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {pHat : Fin (n + 1) → ℝ → ℝ → ℝ} :
    C.IsChainPredictiveSol a T_start ΔT_pred I_u f_A f_B u pHat ↔
      (∀ i : Fin (n + 1),
        IsWave1DSolOn a (Icc T_start (T_start + ΔT_pred)) (C.subdomain i) (pHat i)) ∧
        (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, pHat i T_start x = u T_start x) ∧
        (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i,
          timeDerivWithin (Icc T_start (T_start + ΔT_pred)) (pHat i) T_start x =
            timeDerivWithin I_u u T_start x) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT_pred), pHat 0 t (C.XA 0) = f_A t) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT_pred),
          pHat (Fin.last n) t (C.XB (Fin.last n)) = f_B t) ∧
        (∀ i : Fin n, ∀ t ∈ Icc T_start (T_start + ΔT_pred),
          spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XB i.castSucc) = 0) ∧
        (∀ i : Fin n, ∀ t ∈ Icc T_start (T_start + ΔT_pred),
          spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XA i.succ) = 0) :=
  Iff.rfl

end OverlapChain

end Papers.arxiv_2203_10477
