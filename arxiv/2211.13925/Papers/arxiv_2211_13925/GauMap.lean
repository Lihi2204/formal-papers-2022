module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Krishna Gopal Benerjee,
   Adrish Banerjee, "On DNA Codes Over the Non-Chain Ring
   $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$", arXiv:2211.13925 (v1),
   https://arxiv.org/abs/2211.13925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2211_13925.RingAndDNA

import Mathlib.Data.Fin.VecNotation

/-!
# Section III: DNA Codes over the Ring $R$, Gau Distance, and Distance-Conserving Map $\psi$

This module formalizes Section III (, including Section III-A
 and Section III-B) of Shibsankar Das, Krishna Gopal Benerjee, and Adrish
Banerjee, *"On DNA Codes Over the Non-Chain Ring $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with
$u^3=1$"* (`arXiv:2211.13925v1`).

## Main declarations

* `Papers.arxiv_2211_13925.psi`, `Papers.arxiv_2211_13925.psiEquiv`: the explicit bijective
  distance-conserving map $\psi : R \to \Sigma_{\mathrm{DNA}}^3$ from Table I.
* `Papers.arxiv_2211_13925.boxPos`, `Papers.arxiv_2211_13925.boxPos_bijective`: the 3-D box
  $\Xi$ position bijection $R \to \mathrm{Fin}\, 4 \times \mathrm{Fin}\, 4 \times \mathrm{Fin}\, 4$
  from Figure 1.
* `Papers.arxiv_2211_13925.gauDist`, `Papers.arxiv_2211_13925.gauDistReal`,
  `Papers.arxiv_2211_13925.gauMetricSpace`, `Papers.arxiv_2211_13925.vecGauDist`,
  `Papers.arxiv_2211_13925.vecGauMetricSpace`, `Papers.arxiv_2211_13925.minGauDist`: the Gau
  distance $d_{\mathrm{G}}$ on $R$ and $R^n$, real metric axioms, `MetricSpace` structures, and
  worked example on lines 188–190.
* `Papers.arxiv_2211_13925.psi_compl_eq`, `Papers.arxiv_2211_13925.psi_rev_eq`: Equations (1)
  and (2) ($\psi(x)^c = \psi(x + (2+2u+2u^2))$ and $\psi(x)^r = \psi(x^r)$).
* `Papers.arxiv_2211_13925.vecPsi`, `Papers.arxiv_2211_13925.vecPsiEquiv`: the vector extension
  $\psi : R^n \simeq \Sigma_{\mathrm{DNA}}^{3n}$ and its pullback formulas on lines 200–208.
* `Papers.arxiv_2211_13925.hammingDist_vecPsi`,
  `Papers.arxiv_2211_13925.hammingMinDist_image_vecPsi`,
  `Papers.arxiv_2211_13925.isometry_psi`, `Papers.arxiv_2211_13925.isometry_vecPsi`:
  Property 1 (, distance conservation and `Isometry` embedding into
  `Hamming`).
* `Papers.arxiv_2211_13925.property2_counterexample`,
  `Papers.arxiv_2211_13925.not_property2_linear`,
  `Papers.arxiv_2211_13925.vecPsi_symm_dnaRev_linear_comb`,
  `Papers.arxiv_2211_13925.vecPsi_symm_dnaRev_linear_comb_of_conj_eq`,
  `Papers.arxiv_2211_13925.vecPsi_symm_dnaRev_linear_comb_ofZMod`: Property 2.
* `Papers.arxiv_2211_13925.dnaCompl_mem_image_rowCode`,
  `Papers.arxiv_2211_13925.dnaRev_mem_image_rowCode`,
  `Papers.arxiv_2211_13925.satisfiesRevComplConstraint_image_rowCode`,
  `Papers.arxiv_2211_13925.satisfiesReversible_and_revCompl_image_rowCode`,
  `Papers.arxiv_2211_13925.linearCode_to_dnaCode`,
  `Papers.arxiv_2211_13925.linearCode_to_dnaCode_of_eq`: Theorem 1, Theorem 2, Corollary 1, and
  Theorem 3.
* `Papers.arxiv_2211_13925.twoGenSet`, `Papers.arxiv_2211_13925.idealTwoFinset`,
  `Papers.arxiv_2211_13925.case_I_nonconstant_gcContent`,
  `Papers.arxiv_2211_13925.case_I_exists_homopolymerRun`,
  `Papers.arxiv_2211_13925.case_II_gcContent_and_homopolymerFree`,
  `Papers.arxiv_2211_13925.homopolymerFreeAbove_vecPsi_of_mem_span`,
  `Papers.arxiv_2211_13925.gcContent_vecPsi_of_mem_span`,
  `Papers.arxiv_2211_13925.dnaCode_over_ideal_two_properties`: ideal $\langle z \rangle$,
  Case-I/Case-II analysis, Lemma 1, Lemma 2, and Theorem 4.
-/

public section

namespace Papers.arxiv_2211_13925

open Finset Matrix Submodule InformationTheory.Coding

/-! ### 1. The bijective map $\psi : R \to \Sigma_{\mathrm{DNA}}^3$ (Table I) and 3-D box $\Xi$ -/

/-- Helper constructor for a length-3 DNA sequence `(c₀, c₁, c₂)`. -/
@[expose] def dna3 (c₀ c₁ c₂ : Nucleotide) : DNAWord 3 :=
  ![c₀, c₁, c₂]

@[simp] theorem dna3_zero (c₀ c₁ c₂ : Nucleotide) : dna3 c₀ c₁ c₂ 0 = c₀ := rfl
@[simp] theorem dna3_one (c₀ c₁ c₂ : Nucleotide) : dna3 c₀ c₁ c₂ 1 = c₁ := rfl
@[simp] theorem dna3_two (c₀ c₁ c₂ : Nucleotide) : dna3 c₀ c₁ c₂ 2 = c₂ := rfl

/-- The bijective map $\psi : R \to \Sigma_{\mathrm{DNA}}^3$ defined in Table I
(, Section III-A, lines 211–229) and Figure 1. -/
@[expose] def psi (x : RingR) : DNAWord 3 :=
  match x.a.val, x.b.val, x.c.val with
  | 0, 0, 0 => dna3 .G .A .G
  | 0, 1, 0 => dna3 .A .C .A
  | 0, 2, 0 => dna3 .G .T .G
  | 0, 3, 0 => dna3 .A .G .A
  | 0, 0, 1 => dna3 .A .A .C
  | 0, 1, 1 => dna3 .A .C .C
  | 0, 2, 1 => dna3 .A .T .C
  | 0, 3, 1 => dna3 .A .A .T
  | 0, 0, 2 => dna3 .A .G .C
  | 0, 1, 2 => dna3 .A .C .T
  | 0, 2, 2 => dna3 .G .C .T
  | 0, 3, 2 => dna3 .A .G .T
  | 0, 0, 3 => dna3 .A .A .G
  | 0, 1, 3 => dna3 .A .C .G
  | 0, 2, 3 => dna3 .A .T .G
  | 0, 3, 3 => dna3 .A .G .G
  | 1, 0, 0 => dna3 .C .A .A
  | 1, 1, 0 => dna3 .C .C .A
  | 1, 2, 0 => dna3 .C .T .A
  | 1, 3, 0 => dna3 .T .A .A
  | 1, 0, 1 => dna3 .T .A .T
  | 1, 1, 1 => dna3 .C .C .C
  | 1, 2, 1 => dna3 .T .T .T
  | 1, 3, 1 => dna3 .C .G .C
  | 1, 0, 2 => dna3 .C .A .T
  | 1, 1, 2 => dna3 .C .C .T
  | 1, 2, 2 => dna3 .C .T .T
  | 1, 3, 2 => dna3 .C .G .T
  | 1, 0, 3 => dna3 .C .A .G
  | 1, 1, 3 => dna3 .C .C .G
  | 1, 2, 3 => dna3 .C .T .G
  | 1, 3, 3 => dna3 .C .G .G
  | 2, 0, 0 => dna3 .C .G .A
  | 2, 1, 0 => dna3 .T .C .A
  | 2, 2, 0 => dna3 .T .C .G
  | 2, 3, 0 => dna3 .T .G .A
  | 2, 0, 1 => dna3 .T .A .C
  | 2, 1, 1 => dna3 .T .C .C
  | 2, 2, 1 => dna3 .T .T .C
  | 2, 3, 1 => dna3 .T .G .C
  | 2, 0, 2 => dna3 .C .A .C
  | 2, 1, 2 => dna3 .T .C .T
  | 2, 2, 2 => dna3 .C .T .C
  | 2, 3, 2 => dna3 .T .G .T
  | 2, 0, 3 => dna3 .T .A .G
  | 2, 1, 3 => dna3 .T .T .A
  | 2, 2, 3 => dna3 .T .T .G
  | 2, 3, 3 => dna3 .T .G .G
  | 3, 0, 0 => dna3 .G .A .A
  | 3, 1, 0 => dna3 .G .C .A
  | 3, 2, 0 => dna3 .G .T .A
  | 3, 3, 0 => dna3 .G .G .A
  | 3, 0, 1 => dna3 .G .A .C
  | 3, 1, 1 => dna3 .G .C .C
  | 3, 2, 1 => dna3 .G .T .C
  | 3, 3, 1 => dna3 .G .G .C
  | 3, 0, 2 => dna3 .G .A .T
  | 3, 1, 2 => dna3 .A .T .T
  | 3, 2, 2 => dna3 .G .T .T
  | 3, 3, 2 => dna3 .G .G .T
  | 3, 0, 3 => dna3 .A .A .A
  | 3, 1, 3 => dna3 .G .C .G
  | 3, 2, 3 => dna3 .A .T .A
  | _, _, _ => dna3 .G .G .G

/-- The map $\psi : R \to \Sigma_{\mathrm{DNA}}^3$ is injective. -/
theorem psi_injective : Function.Injective psi := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  revert a₁ b₁ c₁ a₂ b₂ c₂
  decide

/-- The map $\psi : R \to \Sigma_{\mathrm{DNA}}^3$ is bijective (Section III-A, line 197). -/
theorem psi_bijective : Function.Bijective psi := by
  refine (Fintype.bijective_iff_injective_and_card psi).2 ⟨psi_injective, ?_⟩
  rw [RingR.card_eq]
  decide

/-- The bundled equivalence $\psi : R \simeq \Sigma_{\mathrm{DNA}}^3$. -/
noncomputable def psiEquiv : RingR ≃ DNAWord 3 :=
  Equiv.ofBijective psi psi_bijective

@[simp]
theorem psiEquiv_apply (x : RingR) : psiEquiv x = psi x := by rfl

@[simp]
theorem psiEquiv_symm_psi (x : RingR) : psiEquiv.symm (psi x) = x :=
  psiEquiv.symm_apply_apply x

@[simp]
theorem psi_psiEquiv_symm (w : DNAWord 3) : psi (psiEquiv.symm w) = w :=
  psiEquiv.apply_symm_apply w

/-- Equation (1) (, Section III-A, line 194):
$\psi(x)^c = \psi(x + (2 + 2u + 2u^2))$ for all $x \in R$. -/
theorem psi_compl_eq (x : RingR) :
    dnaCompl (psi x) = psi (x + RingR.twoAll) := by
  rcases x with ⟨a, b, c⟩
  revert a b c
  decide

/-- Equation (2) (Section III-A, line 195):
$\psi(x)^r = \psi(x^r)$ for all $x \in R$, where $x^r = c + bu + au^2$. -/
theorem psi_rev_eq (x : RingR) :
    dnaRev (psi x) = psi x.rev := by
  rcases x with ⟨a, b, c⟩
  revert a b c
  decide

/-- Reverse-complement symmetry of $\psi$:
$\psi(x)^{rc} = \psi(x^r + (2 + 2u + 2u^2))$ for all $x \in R$. -/
theorem psi_revCompl_eq (x : RingR) :
    dnaRevCompl (psi x) = psi (x.rev + RingR.twoAll) := by
  rw [dnaRevCompl_eq_dnaCompl_dnaRev, psi_rev_eq, psi_compl_eq]

/-! ### 2. The 3-D box $\Xi$ and Gau distance $d_{\mathrm{G}}$ (Section III-A) -/

/-- The position $(i, j, k) \in \{0, 1, 2, 3\}^3$ of an element $x \in R$ in the 3-D box $\Xi$
(Figure 1, , Section III-A, lines 113–118 and 181). -/
@[expose] def boxPos (x : RingR) : Fin 4 × Fin 4 × Fin 4 :=
  (Nucleotide.equivFin4 (psi x 0),
   Nucleotide.equivFin4 (psi x 1),
   Nucleotide.equivFin4 (psi x 2))

/-- The 3-D box position map `boxPos` is injective. -/
theorem boxPos_injective : Function.Injective boxPos := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  revert a₁ b₁ c₁ a₂ b₂ c₂
  decide

/-- The 3-D box $\Xi$ coordinates are in 1-to-1 correspondence with the $64$ elements of $R$
(Figure 1, ). -/
theorem boxPos_bijective : Function.Bijective boxPos := by
  refine (Fintype.bijective_iff_injective_and_card boxPos).2 ⟨boxPos_injective, ?_⟩
  rw [RingR.card_eq]
  decide

/-- Example position in Figure 1 (Section III-A, line 177): $1 + 3u + 2u^2 \mapsto (1, 3, 2)$
(`CGT`). -/
theorem boxPos_example : boxPos ⟨1, 3, 2⟩ = (1, 3, 2) := by
  decide

/-- Single-axis term $\min\{1, (t + 3t') \bmod 4\}$ of the Gau distance formula
(Section III-A, line 182). -/
@[expose] def gauAxisTerm (t t' : Fin 4) : ℕ :=
  min 1 ((t.val + 3 * t'.val) % 4)

/-- For $0 \le t, t' \le 3$, $\min\{1, (t + 3t') \bmod 4\} = 0$ if and only if $t = t'$
(Section III-A, line 183). -/
theorem gauAxisTerm_eq_zero_iff (t t' : Fin 4) :
    gauAxisTerm t t' = 0 ↔ t = t' := by
  revert t t'
  decide

/-- Symmetry of the single-axis Gau term:
$\min\{1, (t + 3t') \bmod 4\} = \min\{1, (t' + 3t) \bmod 4\}$ (Section III-A, line 183). -/
theorem gauAxisTerm_comm (t t' : Fin 4) :
    gauAxisTerm t t' = gauAxisTerm t' t := by
  revert t t'
  decide

/-- Triangle inequality for the single-axis Gau term:
$\min\{1, (t + 3t'') \bmod 4\} \le \min\{1, (t + 3t') \bmod 4\} + \min\{1, (t' + 3t'') \bmod 4\}$
(Section III-A, line 184). -/
theorem gauAxisTerm_triangle (t t' t'' : Fin 4) :
    gauAxisTerm t t'' ≤ gauAxisTerm t t' + gauAxisTerm t' t'' := by
  revert t t' t''
  decide

/-- The Gau distance $d_{\mathrm{G}}(x, y)$ between two ring elements $x, y \in R$ with positions
$(i, j, k)$ and $(i', j', k')$ in the 3-D box $\Xi$:
$d_{\mathrm{G}}(x, y) = \min\{1, (i + 3i') \bmod 4\} + \min\{1, (j + 3j') \bmod 4\} +
\min\{1, (k + 3k') \bmod 4\}$ (Section III-A, line 182). -/
@[expose] def gauDist (x y : RingR) : ℕ :=
  gauAxisTerm (boxPos x).1 (boxPos y).1 +
  gauAxisTerm (boxPos x).2.1 (boxPos y).2.1 +
  gauAxisTerm (boxPos x).2.2 (boxPos y).2.2

/-- Real-valued Gau distance $d_{\mathrm{G}} : R \times R \to \mathbb{R}$
(Section III-A, line 182). -/
def gauDistReal (x y : RingR) : ℝ :=
  (gauDist x y : ℝ)

/-- Definitional expansion of `gauDistReal`. -/
theorem gauDistReal_def (x y : RingR) : gauDistReal x y = (gauDist x y : ℝ) := by
  rfl

@[simp]
theorem gauDist_self (x : RingR) : gauDist x x = 0 := by
  rcases x with ⟨a, b, c⟩
  revert a b c
  decide

/-- Identity of indiscernibles for the Gau distance: $d_{\mathrm{G}}(x, y) = 0 \iff x = y$
(Section III-A, line 184). -/
theorem gauDist_eq_zero_iff (x y : RingR) :
    gauDist x y = 0 ↔ x = y := by
  rcases x with ⟨a₁, b₁, c₁⟩
  rcases y with ⟨a₂, b₂, c₂⟩
  revert a₁ b₁ c₁ a₂ b₂ c₂
  decide

/-- Symmetry of the Gau distance: $d_{\mathrm{G}}(x, y) = d_{\mathrm{G}}(y, x)$
(Section III-A, line 184). -/
theorem gauDist_comm (x y : RingR) :
    gauDist x y = gauDist y x := by
  dsimp [gauDist]
  rw [gauAxisTerm_comm (boxPos x).1, gauAxisTerm_comm (boxPos x).2.1,
    gauAxisTerm_comm (boxPos x).2.2]

/-- Triangle inequality for the Gau distance:
$d_{\mathrm{G}}(x, z) \le d_{\mathrm{G}}(x, y) + d_{\mathrm{G}}(y, z)$
(Section III-A, line 184). -/
theorem gauDist_triangle (x y z : RingR) :
    gauDist x z ≤ gauDist x y + gauDist y z := by
  dsimp [gauDist]
  have h1 := gauAxisTerm_triangle (boxPos x).1 (boxPos y).1 (boxPos z).1
  have h2 := gauAxisTerm_triangle (boxPos x).2.1 (boxPos y).2.1 (boxPos z).2.1
  have h3 := gauAxisTerm_triangle (boxPos x).2.2 (boxPos y).2.2 (boxPos z).2.2
  omega

@[simp]
theorem gauDistReal_self (x : RingR) : gauDistReal x x = 0 := by
  simp [gauDistReal_def]

theorem gauDistReal_nonneg (x y : RingR) : 0 ≤ gauDistReal x y := by
  rw [gauDistReal_def]
  exact Nat.cast_nonneg _

theorem gauDistReal_eq_zero_iff (x y : RingR) : gauDistReal x y = 0 ↔ x = y := by
  rw [gauDistReal_def, Nat.cast_eq_zero, gauDist_eq_zero_iff]

theorem gauDistReal_comm (x y : RingR) : gauDistReal x y = gauDistReal y x := by
  rw [gauDistReal_def, gauDistReal_def, gauDist_comm]

theorem gauDistReal_triangle (x y z : RingR) :
    gauDistReal x z ≤ gauDistReal x y + gauDistReal y z := by
  rw [gauDistReal_def, gauDistReal_def, gauDistReal_def]
  exact_mod_cast gauDist_triangle x y z

/-- The `MetricSpace` structure on $R$ induced by the real-valued Gau distance `gauDistReal`
(Section III-A, line 184; kept non-instance to avoid conflicting with canonical instances). -/
@[instance_reducible]
noncomputable def gauMetricSpace : MetricSpace RingR where
  dist := gauDistReal
  dist_self := gauDistReal_self
  dist_comm := gauDistReal_comm
  dist_triangle := gauDistReal_triangle
  eq_of_dist_eq_zero h := (gauDistReal_eq_zero_iff _ _).1 h

/-- Single-axis Gau distance agrees with the indicator of inequality under `equivFin4`. -/
theorem gauAxisTerm_equivFin4 (c₁ c₂ : Nucleotide) :
    gauAxisTerm (Nucleotide.equivFin4 c₁) (Nucleotide.equivFin4 c₂) =
      if c₁ ≠ c₂ then 1 else 0 := by
  revert c₁ c₂
  decide

/-- The Gau distance on $R$ agrees with the Hamming distance between length-3 DNA images under
$\psi$: $d_{\mathrm{G}}(x, y) = d_H(\psi(x), \psi(y))$ (Section III-A, lines 178–182). -/
theorem gauDist_eq_hammingDist_psi (x y : RingR) :
    gauDist x y = hammingDist (psi x) (psi y) := by
  dsimp [gauDist, boxPos]
  rw [gauAxisTerm_equivFin4, gauAxisTerm_equivFin4, gauAxisTerm_equivFin4, hammingDist,
    Finset.card_filter, Fin.sum_univ_three]

/-- The Gau distance dominates the discrete Hamming indicator on $R$: for any $x, y \in R$ with
$x \neq y$, $1 \le d_{\mathrm{G}}(x, y)$ (Section IV, Theorem 5 proof, line 444). -/
theorem one_le_gauDist_of_ne {x y : RingR} (h : x ≠ y) :
    1 ≤ gauDist x y := by
  have h0 : gauDist x y ≠ 0 := fun h0 ↦ h ((gauDist_eq_zero_iff x y).1 h0)
  omega

/-- The Gau distance between two length-$n$ vectors $\mathbf{x}, \mathbf{y} \in R^n$:
$d_{\mathrm{G}}(\mathbf{x}, \mathbf{y}) = \sum_{i=1}^n d_{\mathrm{G}}(x_i, y_i)$
(Section III-A, line 186). -/
@[expose] def vecGauDist {n : ℕ} (x y : Fin n → RingR) : ℕ :=
  ∑ i : Fin n, gauDist (x i) (y i)

theorem vecGauDist_def {n : ℕ} (x y : Fin n → RingR) :
    vecGauDist x y = ∑ i : Fin n, gauDist (x i) (y i) := rfl

@[simp]
theorem vecGauDist_self {n : ℕ} (x : Fin n → RingR) :
    vecGauDist x x = 0 := by
  simp [vecGauDist]

theorem vecGauDist_comm {n : ℕ} (x y : Fin n → RingR) :
    vecGauDist x y = vecGauDist y x := by
  simp [vecGauDist, gauDist_comm]

/-- Identity of indiscernibles for the vector Gau distance on $R^n$. -/
theorem vecGauDist_eq_zero_iff {n : ℕ} (x y : Fin n → RingR) :
    vecGauDist x y = 0 ↔ x = y := by
  rw [vecGauDist_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, gauDist_eq_zero_iff, funext_iff]

/-- Triangle inequality for the vector Gau distance on $R^n$. -/
theorem vecGauDist_triangle {n : ℕ} (x y z : Fin n → RingR) :
    vecGauDist x z ≤ vecGauDist x y + vecGauDist y z := by
  simp only [vecGauDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ gauDist_triangle (x i) (y i) (z i)

/-- The `MetricSpace` structure on $R^n$ induced by `vecGauDist` (kept non-instance to avoid
conflicting with the canonical Pi metric instance). -/
@[instance_reducible]
noncomputable def vecGauMetricSpace (n : ℕ) : MetricSpace (Fin n → RingR) where
  dist x y := (vecGauDist x y : ℝ)
  dist_self x := by simp
  dist_comm x y := by simp [vecGauDist_comm]
  dist_triangle x y z := by exact_mod_cast vecGauDist_triangle x y z
  eq_of_dist_eq_zero {x y} h := (vecGauDist_eq_zero_iff x y).1 (by exact_mod_cast h)

/-- For any $\mathbf{x}, \mathbf{y} \in R^n$, the vector Gau distance is at least the ring-element
Hamming distance: $d_H(\mathbf{x}, \mathbf{y}) \le d_{\mathrm{G}}(\mathbf{x}, \mathbf{y})$
(Section IV, Theorem 5 proof, lines 444–445). -/
theorem hammingDist_le_vecGauDist {n : ℕ} (x y : Fin n → RingR) :
    hammingDist x y ≤ vecGauDist x y := by
  rw [hammingDist, Finset.card_filter, vecGauDist]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : x i ≠ y i
  · simp [h, one_le_gauDist_of_ne h]
  · rw [not_ne_iff] at h
    simp [h]

/-- The minimum Gau distance $d_{\mathrm{G}}(C) = \min\{d_{\mathrm{G}}(\mathbf{x}, \mathbf{y}) :
\mathbf{x}, \mathbf{y} \in C \text{ with } \mathbf{x} \neq \mathbf{y}\}$ of a code $C \subseteq R^n$
(Section III-A, line 187). -/
noncomputable def minGauDist {n : ℕ} (C : Set (Fin n → RingR)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ vecGauDist x y = d}

theorem minGauDist_def {n : ℕ} (C : Set (Fin n → RingR)) :
    minGauDist C = sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ vecGauDist x y = d} := by
  rfl

/-- Worked example of Gau distance from Section III-A, lines 188–190:
for $\mathbf{x} = (2u, 1+3u^2, 2+u^2, 3) \in R^4$ and
$\mathbf{y} = (1+2u+u^2, 3u, 2+2u, 3u+2u^2) \in R^4$,
$d_{\mathrm{G}}(2u, 1+2u+u^2) = 2$, $d_{\mathrm{G}}(1+3u^2, 3u) = 3$,
$d_{\mathrm{G}}(2+u^2, 2+2u) = 2$, $d_{\mathrm{G}}(3, 3u+2u^2) = 3$, and
$d_{\mathrm{G}}(\mathbf{x}, \mathbf{y}) = 10$. -/
theorem example_vecGauDist_four :
    let x : Fin 4 → RingR := ![⟨0, 2, 0⟩, ⟨1, 0, 3⟩, ⟨2, 0, 1⟩, ⟨3, 0, 0⟩]
    let y : Fin 4 → RingR := ![⟨1, 2, 1⟩, ⟨0, 3, 0⟩, ⟨2, 2, 0⟩, ⟨0, 3, 2⟩]
    gauDist (x 0) (y 0) = 2 ∧
    gauDist (x 1) (y 1) = 3 ∧
    gauDist (x 2) (y 2) = 2 ∧
    gauDist (x 3) (y 3) = 3 ∧
    vecGauDist x y = 10 := by
  decide

/-! ### 3. Extension of $\psi$ to vectors $\mathbf{x} \in R^n$ and Properties 1 and 2 -/

/-- The coordinate-flattening map $\psi : R^n \to \Sigma_{\mathrm{DNA}}^{3n}$ sending
$\mathbf{x} = (x_1, \ldots, x_n) \in R^n$ to the length-$3n$ DNA concatenation
$\psi(x_1)\psi(x_2)\ldots\psi(x_n)$ (Section III-A, lines 198–210). -/
def vecPsi {n : ℕ} (x : Fin n → RingR) : DNAWord (3 * n) :=
  fun k ↦ psi (x ⟨k.1 / 3, by omega⟩) ⟨k.1 % 3, by omega⟩

theorem vecPsi_def {n : ℕ} (x : Fin n → RingR) :
    vecPsi x = fun k ↦ psi (x ⟨k.1 / 3, by omega⟩) ⟨k.1 % 3, by omega⟩ := by
  rfl

@[simp]
theorem vecPsi_block {n : ℕ} (x : Fin n → RingR) (i : Fin n) (r : Fin 3) :
    vecPsi x ⟨3 * i.1 + r.1, by omega⟩ = psi (x i) r := by
  have hi : (⟨(3 * i.1 + r.1) / 3, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have hr : (⟨(3 * i.1 + r.1) % 3, by omega⟩ : Fin 3) = r := Fin.ext (by dsimp; omega)
  dsimp [vecPsi]
  rw [hi, hr]

/-- The inverse map $\psi^{-1} : \Sigma_{\mathrm{DNA}}^{3n} \to R^n$. -/
noncomputable def vecPsiInv {n : ℕ} (w : DNAWord (3 * n)) : Fin n → RingR :=
  fun i ↦ psiEquiv.symm (fun r : Fin 3 ↦ w ⟨3 * i.1 + r.1, by omega⟩)

/-- The bundled equivalence $\psi : R^n \simeq \Sigma_{\mathrm{DNA}}^{3n}$. -/
noncomputable def vecPsiEquiv (n : ℕ) : (Fin n → RingR) ≃ DNAWord (3 * n) where
  toFun := vecPsi
  invFun := vecPsiInv
  left_inv x := by
    funext i
    simp [vecPsiInv]
  right_inv w := by
    funext k
    dsimp [vecPsi, vecPsiInv]
    have hpsi :=
      congrFun (psi_psiEquiv_symm (fun r : Fin 3 ↦ w ⟨3 * (k.1 / 3) + r.1, by omega⟩))
        ⟨k.1 % 3, by omega⟩
    dsimp at hpsi
    have hk : (⟨3 * (k.1 / 3) + k.1 % 3, by omega⟩ : Fin (3 * n)) = k :=
      Fin.ext (Nat.div_add_mod k.1 3)
    rw [hpsi, hk]

@[simp]
theorem vecPsiEquiv_apply {n : ℕ} (x : Fin n → RingR) :
    vecPsiEquiv n x = vecPsi x := by rfl

@[simp]
theorem vecPsiEquiv_symm_vecPsi {n : ℕ} (x : Fin n → RingR) :
    (vecPsiEquiv n).symm (vecPsi x) = x :=
  (vecPsiEquiv n).symm_apply_apply x

/-- Pullback of DNA complement under $\psi$:
$\psi(\mathbf{x})^c = \psi(\mathbf{x} + (\mathbf{2 + 2u + 2u^2}))$
(Section III-A, lines 204–205). -/
theorem dnaCompl_vecPsi {n : ℕ} (x : Fin n → RingR) :
    dnaCompl (vecPsi x) = vecPsi (fun i ↦ x i + RingR.twoAll) := by
  ext k
  rw [dnaCompl_apply]
  dsimp [vecPsi]
  have h := congrFun (psi_compl_eq (x ⟨k.1 / 3, by omega⟩)) ⟨k.1 % 3, by omega⟩
  rw [dnaCompl_apply] at h
  exact h

/-- Componentwise pullback formula for $\psi^{-1}(\psi(\mathbf{x})^c)$
(Section III-A, lines 204–205). -/
theorem vecPsiEquiv_symm_dnaCompl {n : ℕ} (x : Fin n → RingR) :
    (vecPsiEquiv n).symm (dnaCompl (vecPsi x)) = fun i ↦ x i + RingR.twoAll := by
  rw [dnaCompl_vecPsi, vecPsiEquiv_symm_vecPsi]

/-- Pullback of DNA reversal under $\psi$:
$\psi(\mathbf{x})^r = \psi((x_n^r, x_{n-1}^r, \ldots, x_1^r))$
(Section III-A, line 203). -/
theorem dnaRev_vecPsi {n : ℕ} (x : Fin n → RingR) :
    dnaRev (vecPsi x) = vecPsi (fun i ↦ (x i.rev).rev) := by
  ext k
  rw [dnaRev_apply]
  dsimp [vecPsi, Fin.rev]
  have hk : k.1 < 3 * n := k.2
  have hdiv : (3 * n - (k.1 + 1)) / 3 = n - (k.1 / 3 + 1) := by omega
  have hmod : (3 * n - (k.1 + 1)) % 3 = 3 - (k.1 % 3 + 1) := by omega
  have hrev := congrFun (psi_rev_eq (x ⟨n - (k.1 / 3 + 1), by omega⟩)) ⟨k.1 % 3, by omega⟩
  rw [dnaRev_apply] at hrev
  dsimp [Fin.rev] at hrev
  rw [← hrev]
  congr 1
  · congr 1
    exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Componentwise pullback formula for $\psi^{-1}(\psi(\mathbf{x})^r) = (x_n^r, \ldots, x_1^r)$
(Section III-A, line 203). -/
theorem vecPsiEquiv_symm_dnaRev {n : ℕ} (x : Fin n → RingR) :
    (vecPsiEquiv n).symm (dnaRev (vecPsi x)) = fun i ↦ (x i.rev).rev := by
  rw [dnaRev_vecPsi, vecPsiEquiv_symm_vecPsi]

/-- Pullback of DNA reverse-complement under $\psi$:
$\psi(\mathbf{x})^{rc} = \psi((x_n^r + (2+2u+2u^2), \ldots, x_1^r + (2+2u+2u^2)))$
(Section III-A, lines 206–207). -/
theorem dnaRevCompl_vecPsi {n : ℕ} (x : Fin n → RingR) :
    dnaRevCompl (vecPsi x) = vecPsi (fun i ↦ (x i.rev).rev + RingR.twoAll) := by
  rw [dnaRevCompl_eq_dnaCompl_dnaRev, dnaRev_vecPsi, dnaCompl_vecPsi]

/-- Componentwise pullback formula for $\psi^{-1}(\psi(\mathbf{x})^{rc})$
(Section III-A, lines 206–207). -/
theorem vecPsiEquiv_symm_dnaRevCompl {n : ℕ} (x : Fin n → RingR) :
    (vecPsiEquiv n).symm (dnaRevCompl (vecPsi x)) =
      fun i ↦ (x i.rev).rev + RingR.twoAll := by
  rw [dnaRevCompl_vecPsi, vecPsiEquiv_symm_vecPsi]

/-- Equivalence between `Fin n × Fin 3` and `Fin (3 * n)` via `(i, r) ↦ 3 * i + r`. -/
def prodFin3Equiv (n : ℕ) : Fin n × Fin 3 ≃ Fin (3 * n) where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)
  left_inv p := by
    ext <;> dsimp <;> omega
  right_inv k := by
    ext
    dsimp
    omega

/-- **Property 1 (Distance Conserving Property)** (, Section III-B,
line 274): the map $\psi$ is a distance-conserving map from $(R^n, d_{\mathrm{G}})$ to
$(\Sigma_{\mathrm{DNA}}^{3n}, d_H)$. -/
theorem hammingDist_vecPsi {n : ℕ} (x y : Fin n → RingR) :
    hammingDist (vecPsi x) (vecPsi y) = vecGauDist x y := by
  rw [vecGauDist]
  simp only [gauDist_eq_hammingDist_psi, hammingDist, Finset.card_filter]
  rw [← Fintype.sum_prod_type' (fun i r ↦
    (if psi (x i) r ≠ psi (y i) r then (1 : ℕ) else 0))]
  refine (Fintype.sum_equiv (prodFin3Equiv n) _ _ fun p ↦ ?_).symm
  rcases p with ⟨i, r⟩
  simp [prodFin3Equiv]

/-- **Property 1 (Isometry on $R$)** (, Section III-B, line 274):
$\psi$ is an `Isometry` from $(R, d_{\mathrm{G}})$ (`gauMetricSpace`) to
`Hamming fun _ : Fin 3 ↦ Nucleotide`. -/
theorem isometry_psi :
    @Isometry RingR (Hamming fun _ : Fin 3 ↦ Nucleotide)
      (@PseudoMetricSpace.toPseudoEMetricSpace _
        (@MetricSpace.toPseudoMetricSpace _ gauMetricSpace))
      inferInstance (Hamming.toHamming ∘ psi) := by
  refine @Isometry.of_dist_eq _ _ (@MetricSpace.toPseudoMetricSpace _ gauMetricSpace)
    inferInstance _ fun x y ↦ ?_
  change (hammingDist (psi x) (psi y) : ℝ) = gauDistReal x y
  rw [gauDistReal_def, gauDist_eq_hammingDist_psi]

/-- **Property 1 (Isometry on $R^n$)** (, Section III-B, line 274):
$\psi$ is an `Isometry` from $(R^n, d_{\mathrm{G}})$ (`vecGauMetricSpace n`) to
`Hamming fun _ : Fin (3 * n) ↦ Nucleotide`. -/
theorem isometry_vecPsi (n : ℕ) :
    @Isometry (Fin n → RingR) (Hamming fun _ : Fin (3 * n) ↦ Nucleotide)
      (@PseudoMetricSpace.toPseudoEMetricSpace _
        (@MetricSpace.toPseudoMetricSpace _ (vecGauMetricSpace n)))
      inferInstance (Hamming.toHamming ∘ vecPsi) := by
  refine @Isometry.of_dist_eq _ _ (@MetricSpace.toPseudoMetricSpace _ (vecGauMetricSpace n))
    inferInstance _ fun x y ↦ ?_
  change (hammingDist (vecPsi x) (vecPsi y) : ℝ) = (vecGauDist x y : ℝ)
  rw [hammingDist_vecPsi]

/-- **Property 1 (Minimum Distance Conservation)** (, Section III-B,
line 274): for any code $C \subseteq R^n$, the minimum Hamming distance of $\psi(C)$ equals the
minimum Gau distance of $C$. -/
theorem hammingMinDist_image_vecPsi {n : ℕ} (C : Set (Fin n → RingR)) :
    Set.hammingMinDist (vecPsi '' C) = minGauDist C := by
  simp only [Set.hammingMinDist_def, minGauDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
    refine ⟨x, hx, y, hy, fun h ↦ hne (congrArg vecPsi h), ?_⟩
    rwa [← hammingDist_vecPsi]
  · rintro ⟨x, hx, y, hy, hne, hd⟩
    refine ⟨vecPsi x, Set.mem_image_of_mem _ hx, vecPsi y, Set.mem_image_of_mem _ hy,
      (vecPsiEquiv n).injective.ne hne, ?_⟩
    rwa [hammingDist_vecPsi]

/-- Counterexample to the un-conjugated scalar formula in Property 2 (,
Section III-B, line 286) when $a \in R$ does not satisfy $\bar{a} = a$: for $n = 1$, $a = u$,
$b = 0$, $\mathbf{x} = (1)$, and $\mathbf{y} = (0)$,
$\psi^{-1}(\psi(a\mathbf{x} + b\mathbf{y})^r) = (u) \neq (1) =
a\psi^{-1}(\psi(\mathbf{x})^r) + b\psi^{-1}(\psi(\mathbf{y})^r)$. -/
theorem property2_counterexample :
    let a : RingR := RingR.u
    let b : RingR := 0
    let x : Fin 1 → RingR := fun _ ↦ 1
    let y : Fin 1 → RingR := fun _ ↦ 0
    (vecPsiEquiv 1).symm (dnaRev (vecPsi (a • x + b • y))) ≠
      a • (vecPsiEquiv 1).symm (dnaRev (vecPsi x)) +
        b • (vecPsiEquiv 1).symm (dnaRev (vecPsi y)) := by
  intro a b x y h
  have h0 := congrFun h 0
  rw [vecPsiEquiv_symm_dnaRev, vecPsiEquiv_symm_dnaRev, vecPsiEquiv_symm_dnaRev] at h0
  revert h0
  decide

/-- Literal negation of the universally quantified un-conjugated scalar formula in Property 2
(, Section III-B, line 286). -/
theorem not_property2_linear :
    ¬ (∀ (n : ℕ) (a b : RingR) (x y : Fin n → RingR),
      (vecPsiEquiv n).symm (dnaRev (vecPsi (a • x + b • y))) =
        a • (vecPsiEquiv n).symm (dnaRev (vecPsi x)) +
          b • (vecPsiEquiv n).symm (dnaRev (vecPsi y))) := by
  intro h
  exact property2_counterexample (h 1 RingR.u 0 (fun _ ↦ 1) (fun _ ↦ 0))

/-- **Property 2 (Repaired General Semilinear Property w.r.t. Reverse)**
(, Section III-B, line 286): for all $\mathbf{x}, \mathbf{y} \in R^n$
and all scalars $a, b \in R$,
$\psi^{-1}(\psi(a\mathbf{x} + b\mathbf{y})^r) =
\bar{a}\psi^{-1}(\psi(\mathbf{x})^r) + \bar{b}\psi^{-1}(\psi(\mathbf{y})^r)$. -/
theorem vecPsi_symm_dnaRev_linear_comb {n : ℕ} (a b : RingR) (x y : Fin n → RingR) :
    (vecPsiEquiv n).symm (dnaRev (vecPsi (a • x + b • y))) =
      a.conj • (vecPsiEquiv n).symm (dnaRev (vecPsi x)) +
        b.conj • (vecPsiEquiv n).symm (dnaRev (vecPsi y)) := by
  funext i
  simp only [vecPsiEquiv_symm_dnaRev, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    RingR.rev_add, RingR.rev_mul]

/-- **Property 2 (Linearity Property w.r.t. Reverse for conjugation-fixed scalars)**
(, Section III-B, line 286): for all $\mathbf{x}, \mathbf{y} \in R^n$
and scalars $a, b \in R$ with $\bar{a} = a$ and $\bar{b} = b$ (in particular all
$a, b \in \mathbb{Z}_4$),
$\psi^{-1}(\psi(a\mathbf{x} + b\mathbf{y})^r) =
a\psi^{-1}(\psi(\mathbf{x})^r) + b\psi^{-1}(\psi(\mathbf{y})^r)$. -/
theorem vecPsi_symm_dnaRev_linear_comb_of_conj_eq {n : ℕ} {a b : RingR}
    (ha : a.conj = a) (hb : b.conj = b) (x y : Fin n → RingR) :
    (vecPsiEquiv n).symm (dnaRev (vecPsi (a • x + b • y))) =
      a • (vecPsiEquiv n).symm (dnaRev (vecPsi x)) +
        b • (vecPsiEquiv n).symm (dnaRev (vecPsi y)) := by
  rw [vecPsi_symm_dnaRev_linear_comb, ha, hb]

/-- **Property 2 ($\mathbb{Z}_4$-scalar form)** (, Section III-B,
line 286): for all $a, b \in \mathbb{Z}_4$ embedded via `RingR.ofZMod` and all
$\mathbf{x}, \mathbf{y} \in R^n$, un-conjugated linearity holds. -/
theorem vecPsi_symm_dnaRev_linear_comb_ofZMod {n : ℕ} (a b : ZMod 4) (x y : Fin n → RingR) :
    (vecPsiEquiv n).symm (dnaRev (vecPsi (RingR.ofZMod a • x + RingR.ofZMod b • y))) =
      RingR.ofZMod a • (vecPsiEquiv n).symm (dnaRev (vecPsi x)) +
        RingR.ofZMod b • (vecPsiEquiv n).symm (dnaRev (vecPsi y)) :=
  vecPsi_symm_dnaRev_linear_comb_of_conj_eq (RingR.conj_ofZMod a) (RingR.conj_ofZMod b) x y

/-! ### 4. Theorems 1, 2, 3 and Corollary 1 (Section III-B) -/

/-- The constant vector ${\bf 2 + 2u + 2u^2} = (2+2u+2u^2, \ldots, 2+2u+2u^2) \in R^n$
(Section III-B, Theorem 1, line 304). -/
@[expose] def twoAllVec (n : ℕ) : Fin n → RingR :=
  fun _ ↦ RingR.twoAll

@[simp]
theorem twoAllVec_apply (n : ℕ) (i : Fin n) :
    twoAllVec n i = RingR.twoAll := rfl

/-- **Theorem 1** (, Section III-B, line 302): for any generator
matrix $\mathcal{G}$ over $R$, the DNA code $\psi(\langle \mathcal{G} \rangle)$ is closed under
complement DNA sequences if ${\bf 2 + 2u + 2u^2} \in \langle \mathcal{G} \rangle$. -/
theorem dnaCompl_mem_image_rowCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR)
    (htwo : twoAllVec n ∈ rowCode G) :
    ∀ c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)),
      dnaCompl c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [dnaCompl_vecPsi]
  exact ⟨x + twoAllVec n, (rowCode G).add_mem hx htwo, rfl⟩

/-- Pullback of DNA reversal on a single vector $\mathbf{g} \in R^n$:
$\psi^{-1}(\psi(\mathbf{g})^r) = (g_n^r, g_{n-1}^r, \ldots, g_1^r)$
(Section III-B, Theorem 2, line 324). -/
def dnaRevPullback {n : ℕ} (g : Fin n → RingR) : Fin n → RingR :=
  fun j ↦ (g j.rev).rev

theorem dnaRevPullback_def {n : ℕ} (g : Fin n → RingR) :
    dnaRevPullback g = fun j ↦ (g j.rev).rev := by
  rfl

@[simp]
theorem vecPsiEquiv_symm_dnaRev_eq_dnaRevPullback {n : ℕ} (g : Fin n → RingR) :
    (vecPsiEquiv n).symm (dnaRev (vecPsi g)) = dnaRevPullback g :=
  vecPsiEquiv_symm_dnaRev g

/-- **Theorem 2** (, Section III-B, line 322): the DNA code
$\psi(\langle \mathcal{G} \rangle)$ is closed under reverse DNA sequence if
$\psi^{-1}(\psi(\mathbf{g})^r) \in \langle \mathcal{G} \rangle$ for each row $\mathbf{g}$ of
$\mathcal{G}$. -/
theorem dnaRev_mem_image_rowCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR)
    (hrows : ∀ i : Fin k, (vecPsiEquiv n).symm (dnaRev (vecPsi (G i))) ∈ rowCode G) :
    ∀ c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)),
      dnaRev c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [dnaRev_vecPsi]
  refine ⟨fun j ↦ (y j.rev).rev, ?_, rfl⟩
  rw [SetLike.mem_coe] at hy ⊢
  rw [mem_rowCode_iff] at hy
  rcases hy with ⟨a, rfl⟩
  have hsum :
      (fun j : Fin n ↦ ((∑ i : Fin k, a i • G i) j.rev).rev) =
        ∑ i : Fin k, (a i).conj • (vecPsiEquiv n).symm (dnaRev (vecPsi (G i))) := by
    funext j
    simp only [vecPsiEquiv_symm_dnaRev_eq_dnaRevPullback, dnaRevPullback, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ← RingR.rev_mul]
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, RingR.rev_add, ih]
  rw [hsum]
  exact Submodule.sum_mem (rowCode G) fun i _ ↦ (rowCode G).smul_mem (a i).conj (hrows i)

/-- **Corollary 1** (, Section III-B, line 337, minimal closure hypothesis):
for any generator matrix $\mathcal{G}$ over $R$, the code $\psi(\langle \mathcal{G} \rangle)$
satisfies the reversible-complement constraint whenever it is closed under reverse-complement DNA
sequences (strengthening the paper's statement by dropping the redundant reversal-closure
hypothesis when only the reversible-complement constraint is asserted). -/
theorem satisfiesRevComplConstraint_image_rowCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR)
    (hrc : ∀ c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)),
      dnaRevCompl c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR))) :
    SatisfiesRevComplConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) :=
  satisfiesRevComplConstraint_of_closed hrc

/-- **Corollary 1 (Joint reversible and reversible-complement form)** (,
Section III-B, line 337): if $\psi(\langle \mathcal{G} \rangle)$ is closed under both reverse
and reverse-complement DNA sequences, then it satisfies both the reversible constraint and the
reversible-complement constraint. -/
theorem satisfiesReversible_and_revCompl_image_rowCode {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) RingR)
    (hrev : ∀ c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)),
      dnaRev c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)))
    (hrc : ∀ c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)),
      dnaRevCompl c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR))) :
    SatisfiesReversibleConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) ∧
      SatisfiesRevComplConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) :=
  ⟨satisfiesReversibleConstraint_of_closed hrev, satisfiesRevComplConstraint_of_closed hrc⟩

/-- **Corollary 1 (From Theorems 1 & 2)**: if $\psi(\langle \mathcal{G} \rangle)$ is closed under
both reverse and complement DNA sequences, then it satisfies the reversible-complement
constraint. -/
theorem satisfiesRevComplConstraint_image_rowCode_of_rev_and_compl {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) RingR)
    (hrev : ∀ c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)),
      dnaRev c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)))
    (hcompl : ∀ c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR)),
      dnaCompl c ∈ vecPsi '' (rowCode G : Set (Fin n → RingR))) :
    SatisfiesRevComplConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) :=
  satisfiesRevComplConstraint_of_rev_and_compl_closed hrev hcompl

/-- **Theorem 3** (, Section III-B, line 341): let
$C = \langle \mathcal{G} \rangle$ be a linear $(n, M, d_{\mathrm{G}})$ code over $R$ whose generator
matrix $\mathcal{G}$ satisfies the conditions of Theorem 1 and Theorem 2. Then $\psi(C)$ is a
$(3n, M, d_H)$ DNA code of length $3n$, size $M = |C|$, and minimum Hamming distance
$d_H = d_{\mathrm{G}}(C)$, satisfying both the reversible and reversible-complement constraints. -/
theorem linearCode_to_dnaCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR)
    (htwo : twoAllVec n ∈ rowCode G)
    (hrows : ∀ i : Fin k, (vecPsiEquiv n).symm (dnaRev (vecPsi (G i))) ∈ rowCode G) :
    Nat.card (vecPsi '' (rowCode G : Set (Fin n → RingR))) =
      Nat.card (rowCode G : Set (Fin n → RingR)) ∧
    Set.hammingMinDist (vecPsi '' (rowCode G : Set (Fin n → RingR))) =
      minGauDist (rowCode G : Set (Fin n → RingR)) ∧
    SatisfiesReversibleConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) ∧
    SatisfiesRevComplConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) := by
  have hcompl := dnaCompl_mem_image_rowCode G htwo
  have hrev := dnaRev_mem_image_rowCode G hrows
  have hrc := dnaRevCompl_mem_of_rev_and_compl_closed hrev hcompl
  refine ⟨?_, hammingMinDist_image_vecPsi _, satisfiesReversibleConstraint_of_closed hrev,
    satisfiesRevComplConstraint_of_closed hrc⟩
  exact Nat.card_congr (Equiv.Set.image vecPsi (rowCode G : Set (Fin n → RingR))
    (vecPsiEquiv n).injective).symm

/-- **Theorem 3 (Arbitrary linear code $C$ with generator matrix $\mathcal{G}$)**
(, Section III-B, line 341). -/
theorem linearCode_to_dnaCode_of_eq {k n : ℕ} (C : TauCeti.LinearCode RingR (Fin n))
    (G : Matrix (Fin k) (Fin n) RingR) (hCG : rowCode G = C)
    (htwo : twoAllVec n ∈ C)
    (hrows : ∀ i : Fin k, (vecPsiEquiv n).symm (dnaRev (vecPsi (G i))) ∈ C) :
    Nat.card (vecPsi '' (C : Set (Fin n → RingR))) = Nat.card (C : Set (Fin n → RingR)) ∧
    Set.hammingMinDist (vecPsi '' (C : Set (Fin n → RingR))) =
      minGauDist (C : Set (Fin n → RingR)) ∧
    SatisfiesReversibleConstraint (vecPsi '' (C : Set (Fin n → RingR))) ∧
    SatisfiesRevComplConstraint (vecPsi '' (C : Set (Fin n → RingR))) := by
  subst hCG
  exact linearCode_to_dnaCode G htwo hrows

/-! ### 5. Properties of $\langle z \rangle$ for $z \in \{2, 2u, 2u^2\}$, Lemmas 1 & 2, Theorem 4 -/

/-- The 3-element generator set $\{2, 2u, 2u^2\} \subseteq R$ (Section III-B, line 350). -/
@[expose] def twoGenSet : Finset RingR :=
  { ⟨2, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 0, 2⟩ }

/-- The 8-element principal ideal
$\langle z \rangle = \{0, 2, 2u, 2u^2, 2+2u, 2u+2u^2, 2+2u^2, 2+2u+2u^2\}$ generated by any
$z \in \{2, 2u, 2u^2\}$ (Section III-B, line 350). -/
@[expose] def idealTwoFinset : Finset RingR :=
  { ⟨0, 0, 0⟩, ⟨2, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 0, 2⟩,
    ⟨2, 2, 0⟩, ⟨0, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 2, 2⟩ }

@[simp]
theorem card_idealTwoFinset : idealTwoFinset.card = 8 := by
  decide

/-- For any $z \in \{2, 2u, 2u^2\}$, an element $x \in R$ belongs to the principal ideal
$\langle z \rangle$ if and only if $x \in \mathrm{idealTwoFinset}$ (Section III-B, line 350). -/
theorem mem_span_iff_mem_idealTwoFinset {z : RingR} (hz : z ∈ twoGenSet) (x : RingR) :
    x ∈ Ideal.span ({z} : Set RingR) ↔ x ∈ idealTwoFinset := by
  rw [Ideal.mem_span_singleton', RingR.exists_iff]
  rcases x with ⟨x₀, x₁, x₂⟩
  have hz3 : z = ⟨2, 0, 0⟩ ∨ z = ⟨0, 2, 0⟩ ∨ z = ⟨0, 0, 2⟩ := by
    simpa [twoGenSet] using hz
  rcases hz3 with rfl | rfl | rfl <;>
    (revert x₀ x₁ x₂; decide)

/-- **Case-I (Non-constant GC-content)** (Section III-B, line 351): for every
$y \in R \setminus \langle 2 \rangle$, the GC-content of $\psi(x)$ is not identical for all
$x \in \langle y \rangle$ (there exists $x \in \langle y \rangle$ with
$w_{\mathrm{GC}}(\psi(x)) \neq w_{\mathrm{GC}}(\psi(0))$). -/
theorem case_I_nonconstant_gcContent {y : RingR} (hy : y ∉ idealTwoFinset) :
    ∃ a : RingR, gcContent (psi (a * y)) ≠ gcContent (psi 0) := by
  rw [RingR.exists_iff]
  rcases y with ⟨y₀, y₁, y₂⟩
  revert y₀ y₁ y₂ hy
  decide

private theorem exists_homopolymerRun_psi_of_notMem_idealTwoFinset {y : RingR}
    (hy : y ∉ idealTwoFinset) :
    ∃ a : RingR, HasHomopolymerRun (psi (a * y)) 3 := by
  rw [RingR.exists_iff]
  rcases y with ⟨y₀, y₁, y₂⟩
  revert y₀ y₁ y₂ hy
  decide

/-- **Case-I (Homopolymers occur)** (Section III-B, line 351): for any $n \ge 1$ and every
$y \in R \setminus \langle 2 \rangle$, there exists $\mathbf{x} \in \langle y \rangle^n$ whose DNA
image $\psi(\mathbf{x})$ is not free of homopolymers of run-length greater than $2$. -/
theorem case_I_exists_homopolymerRun {n : ℕ} (hn : 1 ≤ n) {y : RingR} (hy : y ∉ idealTwoFinset) :
    ∃ x : Fin n → RingR,
      (∀ i : Fin n, x i ∈ Ideal.span ({y} : Set RingR)) ∧ ¬ HomopolymerFreeAbove (vecPsi x) 2 := by
  obtain ⟨a, nuc, s, hs, hrun⟩ := exists_homopolymerRun_psi_of_notMem_idealTwoFinset hy
  have hs0 : s.1 = 0 := by omega
  let x : Fin n → RingR := fun _ ↦ a * y
  refine ⟨x, fun _ ↦ Ideal.mem_span_singleton'.2 ⟨a, rfl⟩, ?_⟩
  rw [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ, not_not]
  refine ⟨nuc, ⟨0, Nat.zero_lt_succ (3 * n)⟩, by dsimp; omega, fun j ↦ ?_⟩
  have hcoord :
      vecPsi x ⟨(⟨0, Nat.zero_lt_succ (3 * n)⟩ : Fin (3 * n + 1)).1 + j.1, by dsimp; omega⟩ =
        psi (a * y) ⟨s.1 + j.1, by omega⟩ := by
    have hj : (⟨0 + j.1, by omega⟩ : Fin (3 * n)) =
        ⟨3 * (⟨0, hn⟩ : Fin n).1 + j.1, by dsimp; omega⟩ :=
      Fin.ext (by dsimp)
    have hlhs :
        (⟨(⟨0, Nat.zero_lt_succ (3 * n)⟩ : Fin (3 * n + 1)).1 + j.1, by dsimp; omega⟩ :
          Fin (3 * n)) = ⟨0 + j.1, by omega⟩ :=
      Fin.ext rfl
    rw [hlhs, hj, vecPsi_block]
    dsimp [x]
    congr 1
    ext
    dsimp
    omega
  rw [hcoord]
  exact hrun j

/-- **Case-II, Sub-case-I** (Section III-B, line 353): for each
$y \in \{2+2u, 2u+2u^2, 2+2u^2\}$, $2 + 2u + 2u^2 \notin \langle y \rangle$. -/
theorem case_II_subcase_I_twoAll_notMem {y : RingR}
    (hy : y ∈ ({⟨2, 2, 0⟩, ⟨0, 2, 2⟩, ⟨2, 0, 2⟩} : Finset RingR)) :
    RingR.twoAll ∉ Ideal.span ({y} : Set RingR) := by
  rw [Ideal.mem_span_singleton', RingR.exists_iff]
  rcases y with ⟨y₀, y₁, y₂⟩
  revert y₀ y₁ y₂ hy
  decide

/-- **Case-II, Sub-case-II** (Section III-B, line 354):
$\langle 2 + 2u + 2u^2 \rangle = \{0, 2 + 2u + 2u^2\}$. -/
theorem case_II_subcase_II_span_twoAll (x : RingR) :
    x ∈ Ideal.span ({RingR.twoAll} : Set RingR) ↔ x ∈ ({0, RingR.twoAll} : Finset RingR) := by
  rw [Ideal.mem_span_singleton', RingR.exists_iff]
  rcases x with ⟨x₀, x₁, x₂⟩
  revert x₀ x₁ x₂
  decide

/-- **Case-II, Sub-case-II (Cardinality)** (Section III-B, line 354):
$|\langle 2 + 2u + 2u^2 \rangle| = 2$. -/
theorem card_span_twoAll : Nat.card (Ideal.span ({RingR.twoAll} : Set RingR)) = 2 := by
  let S : Finset RingR := {0, RingR.twoAll}
  have heq : (Ideal.span ({RingR.twoAll} : Set RingR) : Set RingR) = (S : Set RingR) := by
    ext x
    simp [S, case_II_subcase_II_span_twoAll]
  change Nat.card (Ideal.span ({RingR.twoAll} : Set RingR) : Set RingR) = 2
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- Base check for Lemma 1: for every $x \in \langle 2 \rangle$, the length-3 DNA image $\psi(x)$
has no two equal adjacent nucleotides ($\psi(x)_0 \neq \psi(x)_1$ and
$\psi(x)_1 \neq \psi(x)_2$). -/
theorem psi_adj_ne_of_mem_idealTwoFinset {x : RingR} (hx : x ∈ idealTwoFinset) :
    psi x 0 ≠ psi x 1 ∧ psi x 1 ≠ psi x 2 := by
  rcases x with ⟨a, b, c⟩
  revert a b c hx
  decide

/-- **Lemma 1** (, Section III-B, line 357): for any $z \in \{2, 2u, 2u^2\}$ and
any vector $\mathbf{x} \in \langle z \rangle^n$, the DNA sequence $\psi(\mathbf{x})$ is free of all
homopolymers of run-length more than $2$. -/
theorem homopolymerFreeAbove_vecPsi_of_mem_span {n : ℕ} {z : RingR} (hz : z ∈ twoGenSet)
    {x : Fin n → RingR} (hx : ∀ i : Fin n, x i ∈ Ideal.span ({z} : Set RingR)) :
    HomopolymerFreeAbove (vecPsi x) 2 := by
  rw [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ]
  rintro ⟨nuc, s, hs, hrun⟩
  have hmem : ∀ i : Fin n, x i ∈ idealTwoFinset := fun i ↦
    (mem_span_iff_mem_idealTwoFinset hz (x i)).1 (hx i)
  have h01 : vecPsi x ⟨s.1, by omega⟩ = vecPsi x ⟨s.1 + 1, by omega⟩ := by
    have h0 := hrun ⟨0, by decide⟩
    have h1 := hrun ⟨1, by decide⟩
    dsimp at h0 h1
    exact h0.trans h1.symm
  have h12 : vecPsi x ⟨s.1 + 1, by omega⟩ = vecPsi x ⟨s.1 + 2, by omega⟩ := by
    have h1 := hrun ⟨1, by decide⟩
    have h2 := hrun ⟨2, by decide⟩
    dsimp at h1 h2
    exact h1.trans h2.symm
  have hrem : s.1 % 3 = 0 ∨ s.1 % 3 = 1 ∨ s.1 % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · have hq : s.1 / 3 < n := by omega
    let i : Fin n := ⟨s.1 / 3, hq⟩
    have e0 : (⟨s.1, by omega⟩ : Fin (3 * n)) = ⟨3 * i.1 + (0 : Fin 3).1, by omega⟩ :=
      Fin.ext (by dsimp [i]; omega)
    have e1 : (⟨s.1 + 1, by omega⟩ : Fin (3 * n)) = ⟨3 * i.1 + (1 : Fin 3).1, by omega⟩ :=
      Fin.ext (by dsimp [i]; omega)
    rw [e0, e1, vecPsi_block x i 0, vecPsi_block x i 1] at h01
    exact (psi_adj_ne_of_mem_idealTwoFinset (hmem i)).1 h01
  · have hq : s.1 / 3 < n := by omega
    let i : Fin n := ⟨s.1 / 3, hq⟩
    have e0 : (⟨s.1, by omega⟩ : Fin (3 * n)) = ⟨3 * i.1 + (1 : Fin 3).1, by omega⟩ :=
      Fin.ext (by dsimp [i]; omega)
    have e1 : (⟨s.1 + 1, by omega⟩ : Fin (3 * n)) = ⟨3 * i.1 + (2 : Fin 3).1, by omega⟩ :=
      Fin.ext (by dsimp [i]; omega)
    rw [e0, e1, vecPsi_block x i 1, vecPsi_block x i 2] at h01
    exact (psi_adj_ne_of_mem_idealTwoFinset (hmem i)).2 h01
  · have hq : (s.1 + 1) / 3 < n := by omega
    let i : Fin n := ⟨(s.1 + 1) / 3, hq⟩
    have e1 : (⟨s.1 + 1, by omega⟩ : Fin (3 * n)) = ⟨3 * i.1 + (0 : Fin 3).1, by omega⟩ :=
      Fin.ext (by dsimp [i]; omega)
    have e2 : (⟨s.1 + 2, by omega⟩ : Fin (3 * n)) = ⟨3 * i.1 + (1 : Fin 3).1, by omega⟩ :=
      Fin.ext (by dsimp [i]; omega)
    rw [e1, e2, vecPsi_block x i 0, vecPsi_block x i 1] at h12
    exact (psi_adj_ne_of_mem_idealTwoFinset (hmem i)).1 h12

/-- For every $x \in \langle 2 \rangle$, the GC-content of $\psi(x)$ is $2$
(Section III-B, Lemma 2 proof, line 384). -/
theorem gcContent_psi_of_mem_idealTwoFinset {x : RingR} (hx : x ∈ idealTwoFinset) :
    gcContent (psi x) = 2 := by
  rcases x with ⟨a, b, c⟩
  revert a b c hx
  decide

/-- The GC-content of $\psi(\mathbf{x})$ is the sum of the GC-contents of the blocks
$\psi(x_i)$: $w_{\mathrm{GC}}(\psi(\mathbf{x})) = \sum_{i=1}^n w_{\mathrm{GC}}(\psi(x_i))$
(Section III-B, Lemma 2 proof, line 384). -/
theorem gcContent_vecPsi {n : ℕ} (x : Fin n → RingR) :
    gcContent (vecPsi x) = ∑ i : Fin n, gcContent (psi (x i)) := by
  simp only [gcContent_def, Finset.card_filter]
  rw [← Fintype.sum_prod_type' (fun i r ↦
    (if (psi (x i) r).isGC = true then (1 : ℕ) else 0))]
  refine (Fintype.sum_equiv (prodFin3Equiv n) _ _ fun p ↦ ?_).symm
  rcases p with ⟨i, r⟩
  simp [prodFin3Equiv]

/-- **Lemma 2** (, Section III-B, line 379): for any $z \in \{2, 2u, 2u^2\}$, if
$\mathbf{x} \in \langle z \rangle^n$, then the GC-content of the $3n$-length DNA sequence
$\psi(\mathbf{x})$ is $2n$. -/
theorem gcContent_vecPsi_of_mem_span {n : ℕ} {z : RingR} (hz : z ∈ twoGenSet)
    {x : Fin n → RingR} (hx : ∀ i : Fin n, x i ∈ Ideal.span ({z} : Set RingR)) :
    gcContent (vecPsi x) = 2 * n := by
  rw [gcContent_vecPsi]
  have h2 : ∀ i : Fin n, gcContent (psi (x i)) = 2 := fun i ↦
    gcContent_psi_of_mem_idealTwoFinset ((mem_span_iff_mem_idealTwoFinset hz (x i)).1 (hx i))
  simp [h2, mul_comm]

/-- **Case-II (Constant GC-content and homopolymer freedom)** (Section III-B, line 352):
for every $y \in \{2+2u, 2u+2u^2, 2+2u^2, 2+2u+2u^2\}$ and every vector
$\mathbf{x} \in \langle y \rangle^n$, $\psi(\mathbf{x})$ has constant GC-content $2n$ and is free
of homopolymers of run-length more than $2$. -/
theorem case_II_gcContent_and_homopolymerFree {n : ℕ} {y : RingR}
    (hy : y ∈ ({⟨2, 2, 0⟩, ⟨0, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 2, 2⟩} : Finset RingR))
    {x : Fin n → RingR} (hx : ∀ i : Fin n, x i ∈ Ideal.span ({y} : Set RingR)) :
    gcContent (vecPsi x) = 2 * n ∧ HomopolymerFreeAbove (vecPsi x) 2 := by
  have hy_sub : Ideal.span ({y} : Set RingR) ≤ Ideal.span ({(⟨2, 0, 0⟩ : RingR)} : Set RingR) := by
    clear x hx n
    rw [Ideal.span_singleton_le_iff_mem, mem_span_iff_mem_idealTwoFinset (by decide)]
    rcases y with ⟨y₀, y₁, y₂⟩
    revert y₀ y₁ y₂ hy
    decide
  have hx2 : ∀ i : Fin n, x i ∈ Ideal.span ({(⟨2, 0, 0⟩ : RingR)} : Set RingR) :=
    fun i ↦ hy_sub (hx i)
  exact ⟨gcContent_vecPsi_of_mem_span (by decide) hx2,
    homopolymerFreeAbove_vecPsi_of_mem_span (by decide) hx2⟩

/-- If every entry of a generator matrix $\mathcal{G}$ lies in an ideal $I \subseteq R$, then every
codeword $\mathbf{x} \in \langle \mathcal{G} \rangle$ has all entries in $I$. -/
theorem mem_ideal_of_mem_rowCode {k n : ℕ} {G : Matrix (Fin k) (Fin n) RingR}
    {I : Ideal RingR} (hG : ∀ i j, G i j ∈ I) {x : Fin n → RingR} (hx : x ∈ rowCode G)
    (j : Fin n) :
    x j ∈ I := by
  rw [mem_rowCode_iff] at hx
  rcases hx with ⟨a, rfl⟩
  rw [Finset.sum_apply]
  exact Submodule.sum_mem I fun i _ ↦ I.mul_mem_left (a i) (hG i j)

/-- **Theorem 4** (, Section III-B, line 387): for any
$z \in \{2, 2u, 2u^2\}$ and any generator matrix $\mathcal{G}$ over $\langle z \rangle$ whose rows
satisfy the conditions of Theorem 1 and Theorem 2:
1. The DNA code $\psi(\langle \mathcal{G} \rangle)$ satisfies the reversible and
   reversible-complement constraints.
2. The GC-content of each DNA codeword of length $3n$ is $2n$.
3. All DNA codewords are free from all homopolymers of run-length more than $2$. -/
theorem dnaCode_over_ideal_two_properties {k n : ℕ} {z : RingR} (hz : z ∈ twoGenSet)
    (G : Matrix (Fin k) (Fin n) RingR)
    (hG : ∀ i j, G i j ∈ Ideal.span ({z} : Set RingR))
    (htwo : twoAllVec n ∈ rowCode G)
    (hrows : ∀ i : Fin k, (vecPsiEquiv n).symm (dnaRev (vecPsi (G i))) ∈ rowCode G) :
    (SatisfiesReversibleConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) ∧
     SatisfiesRevComplConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR)))) ∧
    SatisfiesGCContentConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) (2 * n) ∧
    SatisfiesHomopolymerConstraint (vecPsi '' (rowCode G : Set (Fin n → RingR))) 2 := by
  obtain ⟨_, _, hrev, hrc⟩ := linearCode_to_dnaCode G htwo hrows
  refine ⟨⟨hrev, hrc⟩, ?_, ?_⟩
  · rw [satisfiesGCContentConstraint_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact gcContent_vecPsi_of_mem_span hz (fun j ↦ mem_ideal_of_mem_rowCode hG hx j)
  · rw [satisfiesHomopolymerConstraint_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact homopolymerFreeAbove_vecPsi_of_mem_span hz (fun j ↦ mem_ideal_of_mem_rowCode hG hx j)

end Papers.arxiv_2211_13925
