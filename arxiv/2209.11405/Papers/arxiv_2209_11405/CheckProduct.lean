module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Cross, Zhiyang He, Anand Natarajan,
   Mario Szegedy, Guanyu Zhu, "Quantum Locally Testable Code with Constant Soundness",
   arXiv:2209.11405 (v3), https://arxiv.org/abs/2209.11405, DOI:
   https://doi.org/10.22331/q-2024-10-18-1501. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2209_11405.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Check Product of Classical and Quantum CSS Codes

This module formalizes Section 3 (*Check Product of Codes*) and Appendix A
(*Omitted Proofs in Section 3*) of Andrew Cross, Zhiyang He, Anand Natarajan, Mario Szegedy, and
Guanyu Zhu, *Quantum Locally Testable Code with Constant Soundness* (`arXiv:2209.11405v3`), under
standard Lean axioms:

1. **Duplicated-check motivating construction (Section 3.1, Claim 3.1, Corollary 3.2, and
   Lemma 1.1)**: `dupParityCheck` ($\bar{H} = [H, H]$), `dupCode` ($\bar{C} = \ker(\bar{H})$),
   Equation (4) (`mem_dupCode_iff`), `finrank_dupCode`, `rate_dupCode`, `hammingMinDist_dupCode`,
   row/column locality preservation, `hammingDistInf_dupCode`, `hasSoundness_dupParityCheck`,
   `dupCSSCode`, `logicalDim_dupCSSCode`, `distX_dupCSSCode`, `distZ_dupCSSCode`,
   `minDist_dupCSSCode`, `coro_dist_two`, and `thm_dist2`.
2. **General classical check products (Section 3.2, Lemma 3.3, and Appendix A)**:
   `checkProductMatrix` ($H_1 \otimes H_2$), `checkProductCode`
   ($C_1 \star C_2 = \ker(H_1 \otimes H_2)$), dual tensor characterization
   $C_1 \star C_2 = C_1 \otimes \mathbb{F}_2^{n_2} + \mathbb{F}_2^{n_1} \otimes C_2$,
   dimension formula $n_1 n_2 - (n_1 - k_1)(n_2 - k_2)$, and exact minimum distance
   $\min(d_1, d_2)$.
3. **Check product of a quantum CSS code and a classical code (Section 3.2, Definition 3.4,
   Lemma 3.5, and Appendix A)**: `CSSCode.checkProduct`
   ($Q \star C = \mathrm{CSS}(H_X \otimes H, H_Z \otimes H)$), logical dimension formula, and
   exact quantum distances $d_X(Q \star C) = \min(d(C_X), d(C))$,
   $d_Z(Q \star C) = \min(d(C_Z), d(C))$, and $d(Q \star C) = \min(d(C), \min(d(C_X), d(C_Z)))$.

## Main declarations
* `Papers.arxiv_2209_11405.dupParityCheck`, `Papers.arxiv_2209_11405.dupCode`,
  `Papers.arxiv_2209_11405.mem_dupCode_iff`, `Papers.arxiv_2209_11405.finrank_dupCode`,
  `Papers.arxiv_2209_11405.rate_dupCode`, `Papers.arxiv_2209_11405.hammingMinDist_dupCode`,
  `Papers.arxiv_2209_11405.hammingDistInf_dupCode`,
  `Papers.arxiv_2209_11405.hasSoundness_dupParityCheck`,
  `Papers.arxiv_2209_11405.isLDPCClassicalLTC_dupParityCheck`,
  `Papers.arxiv_2209_11405.dupCSSCode`, `Papers.arxiv_2209_11405.logicalDim_dupCSSCode`,
  `Papers.arxiv_2209_11405.distX_dupCSSCode`, `Papers.arxiv_2209_11405.distZ_dupCSSCode`,
  `Papers.arxiv_2209_11405.minDist_dupCSSCode`, `Papers.arxiv_2209_11405.coro_dist_two`,
  `Papers.arxiv_2209_11405.thm_dist2`,
  `Papers.arxiv_2209_11405.errata_lemma_fact17_dupCSSCode_counterexample`.
* `Papers.arxiv_2209_11405.checkProductMatrix`, `Papers.arxiv_2209_11405.checkProductCode`,
  `Papers.arxiv_2209_11405.tensorWord`, `Papers.arxiv_2209_11405.hammingNorm_tensorWord`,
  `Papers.arxiv_2209_11405.leftTensorCode`, `Papers.arxiv_2209_11405.rightTensorCode`,
  `Papers.arxiv_2209_11405.tensorProductCode`,
  `Papers.arxiv_2209_11405.generatedBy_checkProductMatrix`,
  `Papers.arxiv_2209_11405.checkProductCode_eq_sup`,
  `Papers.arxiv_2209_11405.finrank_checkProductCode`,
  `Papers.arxiv_2209_11405.hammingMinDist_checkProductCode`,
  `Papers.arxiv_2209_11405.lem_cpprop`.
* `Papers.arxiv_2209_11405.CSSCode.checkProduct`,
  `Papers.arxiv_2209_11405.CSSCode.logicalDim_checkProduct`,
  `Papers.arxiv_2209_11405.CSSCode.distX_checkProduct`,
  `Papers.arxiv_2209_11405.CSSCode.distZ_checkProduct`,
  `Papers.arxiv_2209_11405.CSSCode.minDist_checkProduct`,
  `Papers.arxiv_2209_11405.lem_cpquantum`.

## Source correspondence
* `main.tex`:
  * Claim 3.1 (`\label{clm:dup}`, Equation (4) `\label{eq:newcode}`, lines 302–323):
    `dupParityCheck`, `dupCode`, `mem_dupCode_iff`, `finrank_dupCode`, `rate_dupCode`,
    `hammingMinDist_dupCode`, `hasRowWeightLe_dupParityCheck`, `hasColWeightLe_dupParityCheck`,
    `hammingDistInf_dupCode`, `hasSoundness_dupParityCheck`, `isLDPCClassicalLTC_dupParityCheck`.
  * Corollary 3.2 (`\CoroDistTwo`, lines 324–326 and 847–852) & Lemma 1.1 (`\label{thm:dist2}`,
    lines 144–146): `dupCSSCode`, `logicalDim_dupCSSCode`, `distX_dupCSSCode`,
    `distZ_dupCSSCode`, `minDist_dupCSSCode`, `coro_dist_two`, `thm_dist2`,
    `errata_lemma_fact17_dupCSSCode_counterexample`.
  * Section 3.2, Lemma 3.3 (`\label{lem:cpprop}`, `\CheckProductProperty`, lines 339–355 and
    854–906): `checkProductMatrix`, `checkProductCode`, `tensorWord`, `leftTensorCode`,
    `rightTensorCode`, `tensorProductCode`, `generatedBy_checkProductMatrix`,
    `checkProductCode_eq_sup`, `finrank_checkProductCode`, `hammingMinDist_checkProductCode`,
    `lem_cpprop`.
  * Definition 3.4 & Lemma 3.5 (`\label{lem:cpquantum}`, `\CPDistance`, lines 357–377 and
    908–921): `CSSCode.checkProduct`, `CSSCode.logicalDim_checkProduct`,
    `CSSCode.distX_checkProduct`, `CSSCode.distZ_checkProduct`, `CSSCode.minDist_checkProduct`,
    `lem_cpquantum`.

## Formalization Notes
* **Corollary 3.2 (`\CoroDistTwo`, line 325) & Lemma 1.1 (`\label{thm:dist2}`, line 145)**:
  Because `dupParityCheck H` has classical soundness $2\rho$ (Claim 3.1) and $m_X = m_Z$,
  `dupCSSCode H = CSS([H, H], [H, H])` has componentwise classical soundness $2\rho$
  (`CSSCode.HasSoundness (2 * r)`) and Definition 2.4 quantum operator soundness $(2\rho)/2 = \rho$
  (`IsLDPCQLTC r (2 * w)` / `HasOperatorSoundness r`) under total-check normalization
  $m = m_X + m_Z$; see `coro_dist_two`, `errata_lemma_fact17_dupCSSCode_counterexample`, and
  `Papers/arxiv_2209_11405/README.md`.
-/

public section
noncomputable section
open Finset Function Matrix Set
open scoped BigOperators Kronecker

namespace Papers.arxiv_2209_11405

/-! ### Section 1: Duplicated-Check Construction (Claim 3.1, Corollary 3.2, and Lemma 1.1) -/

section DuplicatedChecks
variable {ρ ι : Type*}

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by revert a; decide

/-- The duplicated parity-check matrix
$\bar{H} = [H, H] \in \mathbb{F}_2^{\rho \times (\iota \oplus \iota)}$. -/
def dupParityCheck (H : Matrix ρ ι (ZMod 2)) : Matrix ρ (ι ⊕ ι) (ZMod 2) := Matrix.fromCols H H
/-- Definitional expansion of `dupParityCheck`. -/
theorem dupParityCheck_def (H : Matrix ρ ι (ZMod 2)) :
    dupParityCheck H = Matrix.fromCols H H := by rfl

/-- The duplicated classical code
$\bar{C} = \ker(\bar{H}) \le \mathbb{F}_2^{\iota \oplus \iota}$. -/
def dupCode [Fintype ι] (H : Matrix ρ ι (ZMod 2)) : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι) :=
  (dupParityCheck H).checkedBy
/-- Definitional expansion of `dupCode`. -/
theorem dupCode_def [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    dupCode H = (dupParityCheck H).checkedBy := by rfl

/-- Syndrome formula for `dupParityCheck H`: $\bar{H}(x, y) = H(x + y)$. -/
theorem dupParityCheck_mulVec [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (z : ι ⊕ ι → ZMod 2) :
    dupParityCheck H *ᵥ z = H *ᵥ (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) := by
  rw [dupParityCheck_def, Matrix.fromCols_mulVec, ← Matrix.mulVec_add]; rfl

/-- **Equation (4)**: a word
$z = (x, y) \in \mathbb{F}_2^{\iota \oplus \iota}$ belongs to $\bar{C} = \mathrm{dupCode}\ H$ if
and only if $x + y \in C = \ker(H)$. -/
@[simp, grind =] theorem mem_dupCode_iff [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {z : ι ⊕ ι → ZMod 2} :
    z ∈ dupCode H ↔ (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) ∈ H.checkedBy := by
  rw [dupCode_def, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff, dupParityCheck_mulVec]

/-- Shear linear isomorphism identifying `dupCode H` with `(ι → ZMod 2) × H.checkedBy` via
$z = (x, y) \mapsto (x, x + y)$. -/
def dupCodeEquiv [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    dupCode H ≃ₗ[ZMod 2] (ι → ZMod 2) × H.checkedBy where
  toFun z := ⟨fun i ↦ z.1 (Sum.inl i),
    ⟨fun i ↦ z.1 (Sum.inl i) + z.1 (Sum.inr i), mem_dupCode_iff.mp z.2⟩⟩
  map_add' _ _ := by ext i <;> simp [add_left_comm, add_assoc]
  map_smul' _ _ := by ext i <;> simp [mul_add]
  invFun p := ⟨Sum.elim p.1 (p.1 + p.2.1), mem_dupCode_iff.mpr (by
    dsimp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    have h : (fun i ↦ p.1 i + (p.1 i + p.2.1 i)) = p.2.1 :=
      funext fun i ↦ by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [h]; exact p.2.2)⟩
  left_inv z := by
    ext (i | i)
    · rfl
    · dsimp; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  right_inv p := by
    ext i
    · rfl
    · dsimp; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Claim 3.1 (Dimension of $\bar{C}$)**: $\dim \bar{C} = n + k = |\iota| + \dim(\ker H)$. -/
theorem finrank_dupCode [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    Module.finrank (ZMod 2) (dupCode H) =
      Fintype.card ι + Module.finrank (ZMod 2) H.checkedBy := by
  rw [(dupCodeEquiv H).finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

/-- **Claim 3.1 (Rate of $\bar{C}$)**: when $0 < |\iota|$, the rate of $\bar{C}$ is
$\frac{\dim \bar{C}}{2|\iota|} = \frac{1 + R}{2}$. -/
theorem rate_dupCode [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (hι : 0 < Fintype.card ι) :
    (Module.finrank (ZMod 2) (dupCode H) : ℝ) / (2 * (Fintype.card ι : ℝ)) =
      (1 + (Module.finrank (ZMod 2) H.checkedBy : ℝ) / (Fintype.card ι : ℝ)) / 2 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  rw [finrank_dupCode, Nat.cast_add]; field_simp [hne]

/-- Decomposition of `hammingNorm` on `ι ⊕ ι → ZMod 2`. -/
theorem hammingNorm_sum [Fintype ι] (z : ι ⊕ ι → ZMod 2) :
    hammingNorm z = hammingNorm (z ∘ Sum.inl) + hammingNorm (z ∘ Sum.inr) := by
  rw [hammingNorm, hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fintype.sum_sum_type]
  rfl

/-- Decomposition of `hammingNorm` across `Sum.elim u v`. -/
theorem hammingNorm_sumElim [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (Sum.elim u v) = hammingNorm u + hammingNorm v :=
  hammingNorm_sum (Sum.elim u v)

/-- Decomposition of `hammingDist` on `ι ⊕ ι → ZMod 2`. -/
theorem hammingDist_sum [Fintype ι] (z w : ι ⊕ ι → ZMod 2) :
    hammingDist z w =
      hammingDist (z ∘ Sum.inl) (w ∘ Sum.inl) + hammingDist (z ∘ Sum.inr) (w ∘ Sum.inr) := by
  rw [hammingDist, hammingDist, hammingDist, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fintype.sum_sum_type]
  rfl

/-- Each row of `dupParityCheck H` has twice the Hamming weight of the corresponding row of `H`. -/
theorem rowWeight_dupParityCheck [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ρ) :
    rowWeight (dupParityCheck H) r = 2 * rowWeight H r := by
  rw [rowWeight_def, rowWeight_def, hammingNorm_sum, two_mul]; rfl

/-- **Claim 3.1 (Row weight of $\bar{H}$)**: if `H` has row weights at most `w`, then
`dupParityCheck H` has row weights at most `2 * w`. -/
theorem hasRowWeightLe_dupParityCheck [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {w : ℕ}
    (h : HasRowWeightLe H w) : HasRowWeightLe (dupParityCheck H) (2 * w) := by
  rw [hasRowWeightLe_iff] at h ⊢
  intro r; rw [rowWeight_dupParityCheck]; exact Nat.mul_le_mul_left 2 (h r)

/-- Each column of `dupParityCheck H` has the same Hamming weight as the corresponding column of
`H`. -/
theorem colWeight_dupParityCheck [Fintype ρ] (H : Matrix ρ ι (ZMod 2)) (s : ι ⊕ ι) :
    colWeight (dupParityCheck H) s = colWeight H (Sum.elim id id s) := by
  cases s <;> (rw [colWeight_def, colWeight_def]; rfl)

/-- **Claim 3.1 (Column weight of $\bar{H}$)**: if `H` has column weights at most `w`, then
`dupParityCheck H` has column weights at most `w`. -/
theorem hasColWeightLe_dupParityCheck [Fintype ρ] {H : Matrix ρ ι (ZMod 2)} {w : ℕ}
    (h : HasColWeightLe H w) : HasColWeightLe (dupParityCheck H) w := by
  rw [hasColWeightLe_iff] at h ⊢
  intro s; rw [colWeight_dupParityCheck]; exact h _

/-- **Claim 3.1 (Locality of $\bar{H}$)**: if `H` has locality at most `w`, then `dupParityCheck H`
has locality at most `2 * w`. -/
theorem hasLocalityLe_dupParityCheck [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {w : ℕ}
    (h : HasLocalityLe H w) : HasLocalityLe (dupParityCheck H) (2 * w) := by
  rw [hasLocalityLe_iff] at h ⊢
  exact ⟨hasRowWeightLe_dupParityCheck h.1, (hasColWeightLe_dupParityCheck h.2).mono (by omega)⟩

/-- **Claim 3.1 (Point-to-code distance identity)**: for every
$z = (x, y) \in \mathbb{F}_2^{\iota \oplus \iota}$,
$d_{\mathrm{H}}((x, y), \bar{C}) = d_{\mathrm{H}}(x + y, C)$. -/
theorem hammingDistInf_dupCode [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (z : ι ⊕ ι → ZMod 2) :
    TauCeti.hammingDistInf z (dupCode H : Set (ι ⊕ ι → ZMod 2)) =
      TauCeti.hammingDistInf (fun i ↦ z (Sum.inl i) + z (Sum.inr i))
        (H.checkedBy : Set (ι → ZMod 2)) := by
  let u : ι → ZMod 2 := fun i ↦ z (Sum.inl i) + z (Sum.inr i)
  apply le_antisymm
  · obtain ⟨c, hc, hdist⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf u ⟨0, H.checkedBy.zero_mem⟩
    let w : ι ⊕ ι → ZMod 2 := Sum.elim (fun i ↦ c i + z (Sum.inr i)) (fun i ↦ z (Sum.inr i))
    have hw : w ∈ dupCode H := by
      rw [mem_dupCode_iff]
      have hsum : (fun i ↦ w (Sum.inl i) + w (Sum.inr i)) = c :=
        funext fun i ↦ by dsimp [w]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rwa [hsum]
    refine (TauCeti.hammingDistInf_le hw).trans ?_
    rw [← hdist, hammingDist_sum]
    have hR : hammingDist (z ∘ Sum.inr) (w ∘ Sum.inr) = 0 := hammingDist_self _
    have hL : hammingDist (z ∘ Sum.inl) (w ∘ Sum.inl) = hammingDist u c := by
      have hEq : ∀ a b d : ZMod 2, (a ≠ d + b) = (a + b ≠ d) := by decide
      simp only [hammingDist, Function.comp_apply, w, Sum.elim_inl, u, hEq]
    rw [hL, hR, add_zero]
  · obtain ⟨w, hw, hdist⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf z ⟨0, (dupCode H).zero_mem⟩
    let c : ι → ZMod 2 := fun i ↦ w (Sum.inl i) + w (Sum.inr i)
    have hc : c ∈ H.checkedBy := mem_dupCode_iff.mp hw
    refine (TauCeti.hammingDistInf_le hc).trans ?_
    rw [← hdist, hammingDist_sum]
    simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib, Function.comp_apply, c]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hPt : ∀ a b d e : ZMod 2,
        (if a + b ≠ d + e then 1 else 0) ≤ (if a ≠ d then 1 else 0) + (if b ≠ e then 1 else 0) := by
      decide
    exact hPt (z (Sum.inl i)) (z (Sum.inr i)) (w (Sum.inl i)) (w (Sum.inr i))

/-- **Claim 3.1 (Doubled classical soundness of $\bar{H}$)**: if `H` has classical soundness `r`,
then `dupParityCheck H` has classical soundness `2 * r`. -/
theorem hasSoundness_dupParityCheck [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {r : ℝ}
    (h : HasSoundness H r) : HasSoundness (dupParityCheck H) (2 * r) := by
  rw [hasSoundness_iff] at h ⊢
  intro z
  have hz := h (fun i ↦ z (Sum.inl i) + z (Sum.inr i))
  rw [← dupCode_def, hammingDistInf_dupCode, dupParityCheck_mulVec, Fintype.card_sum]
  push_cast; linarith

/-- **Claim 3.1 (Classical LTC preservation)**: if `H` is a classical LTC with soundness `r` and
check weight `w`, then `dupParityCheck H` is a classical LTC with soundness `2 * r` and check
weight `2 * w`. -/
theorem isClassicalLTC_dupParityCheck [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r : ℝ} {w : ℕ} (h : IsClassicalLTC H r w) :
    IsClassicalLTC (dupParityCheck H) (2 * r) (2 * w) := by
  rw [isClassicalLTC_iff] at h ⊢
  exact ⟨hasRowWeightLe_dupParityCheck h.1, hasSoundness_dupParityCheck h.2⟩

/-- **Claim 3.1 (LDPC classical LTC preservation)**: if `H` is an LDPC classical LTC with soundness
`r` and locality `w`, then `dupParityCheck H` is an LDPC classical LTC with soundness `2 * r` and
locality `2 * w`. -/
theorem isLDPCClassicalLTC_dupParityCheck [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r : ℝ} {w : ℕ} (h : IsLDPCClassicalLTC H r w) :
    IsLDPCClassicalLTC (dupParityCheck H) (2 * r) (2 * w) := by
  rw [isLDPCClassicalLTC_iff] at h ⊢
  exact ⟨hasLocalityLe_dupParityCheck h.1, hasSoundness_dupParityCheck h.2⟩

/-- The standard basis vector `Pi.single i (1 : ZMod 2)` has Hamming weight `1`. -/
theorem hammingNorm_single_one [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
  have hsub : (Finset.univ.filter fun j : ι ↦ (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j ≠ 0) =
      {i} := by ext j; by_cases hji : j = i <;> simp [Pi.single_apply, hji]
  change (Finset.univ.filter fun j : ι ↦ (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j ≠ 0).card = 1
  rw [hsub, Finset.card_singleton]

/-- The weight-`2` paired indicator word
$(\mathbf{1}_i, \mathbf{1}_i) \in \mathbb{F}_2^{\iota \oplus \iota}$. -/
def dupPairIndicator [DecidableEq ι] (i : ι) : ι ⊕ ι → ZMod 2 :=
  Sum.elim (Pi.single i 1) (Pi.single i 1)

/-- For every `i : ι`, `dupPairIndicator i` belongs to `dupCode H`. -/
theorem dupPairIndicator_mem_dupCode [Fintype ι] [DecidableEq ι] (H : Matrix ρ ι (ZMod 2))
    (i : ι) : dupPairIndicator i ∈ dupCode H := by
  rw [mem_dupCode_iff]
  have h0 : (fun j ↦ dupPairIndicator i (Sum.inl j) + dupPairIndicator i (Sum.inr j)) = 0 :=
    funext fun j ↦ CharTwo.add_self_eq_zero _
  rw [h0]; exact H.checkedBy.zero_mem

/-- Each `dupPairIndicator i` has Hamming weight `2`. -/
@[simp] theorem hammingNorm_dupPairIndicator [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (dupPairIndicator i) = 2 := by
  rw [dupPairIndicator, hammingNorm_sumElim, hammingNorm_single_one]

/-- Each `dupPairIndicator i` is nonzero. -/
theorem dupPairIndicator_ne_zero [DecidableEq ι] (i : ι) : dupPairIndicator i ≠ 0 := fun h ↦
  (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [dupPairIndicator] using congrFun h (Sum.inl i))

/-- Every vector `v : ι → ZMod 2` of Hamming weight `1` is a standard basis vector
`Pi.single i 1`. -/
theorem exists_eq_single_of_hammingNorm_eq_one [Fintype ι] [DecidableEq ι] {v : ι → ZMod 2}
    (hv : hammingNorm v = 1) : ∃ i : ι, v = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hv
  refine ⟨i, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji
    have hj : j ∈ Finset.univ.filter (fun k : ι ↦ v k ≠ 0) := by rw [hi]; simp
    rw [Pi.single_eq_same]; exact zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hj).2
  · rw [Pi.single_eq_of_ne hji]; by_contra hj0
    have hj : j ∈ Finset.univ.filter (fun k : ι ↦ v k ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
    rw [hi, Finset.mem_singleton] at hj; exact hji hj

/-- If `2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist`, then every column of `H` is
nonzero. -/
theorem col_ne_zero_of_two_le_hammingMinDist [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    (hd : 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist) (i : ι) : H.col i ≠ 0 := by
  classical
  intro hcol
  have hmem : (Pi.single i (1 : ZMod 2) : ι → ZMod 2) ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_single_one]; exact hcol
  have hne : (Pi.single i (1 : ZMod 2) : ι → ZMod 2) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h i)
  have hle := Set.hammingMinDist_le_hammingNorm H.checkedBy.zero_mem hmem hne
  rw [hammingNorm_single_one] at hle; omega

/-- **Claim 3.1 (Minimum distance of $\bar{C}$ under nonzero columns)**: if `ι` is nonempty and
every column of `H` is nonzero, then `(dupCode H : Set (ι ⊕ ι → ZMod 2)).hammingMinDist = 2`. -/
theorem hammingMinDist_dupCode_of_col_ne_zero [Fintype ι] [Nonempty ι] {H : Matrix ρ ι (ZMod 2)}
    (hcol : ∀ i : ι, H.col i ≠ 0) :
    (dupCode H : Set (ι ⊕ ι → ZMod 2)).hammingMinDist = 2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  apply le_antisymm
  · have hle := Set.hammingMinDist_le_hammingNorm (dupCode H).zero_mem
      (dupPairIndicator_mem_dupCode H i₀) (dupPairIndicator_ne_zero i₀)
    rwa [hammingNorm_dupPairIndicator] at hle
  · have hne : (dupCode H).toAddSubgroup ≠ ⊥ := fun hbot ↦
      dupPairIndicator_ne_zero i₀
        (AddSubgroup.mem_bot.mp (hbot ▸ dupPairIndicator_mem_dupCode H i₀))
    refine (Set.le_hammingMinDist_iff_hammingNorm (E := (dupCode H).toAddSubgroup) hne).mpr ?_
    intro z hz hz0; by_contra hlt; push Not at hlt
    have hpos : 0 < hammingNorm z := hammingNorm_pos_iff.mpr hz0
    have hz1 : hammingNorm z = 1 := by omega
    rw [hammingNorm_sum] at hz1
    have huv1 : hammingNorm (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) = 1 := by
      rcases (by omega :
        (hammingNorm (z ∘ Sum.inl) = 1 ∧ hammingNorm (z ∘ Sum.inr) = 0) ∨
          (hammingNorm (z ∘ Sum.inl) = 0 ∧ hammingNorm (z ∘ Sum.inr) = 1)) with ⟨h1, h0⟩ | ⟨h0, h1⟩
      · have hzero : z ∘ Sum.inr = 0 := hammingNorm_eq_zero.mp h0
        have heq : (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) = z ∘ Sum.inl :=
          funext fun i ↦ by have hi : z (Sum.inr i) = 0 := congrFun hzero i; simp [hi]
        rw [heq, h1]
      · have hzero : z ∘ Sum.inl = 0 := hammingNorm_eq_zero.mp h0
        have heq : (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) = z ∘ Sum.inr :=
          funext fun i ↦ by have hi : z (Sum.inl i) = 0 := congrFun hzero i; simp [hi]
        rw [heq, h1]
    obtain ⟨i, hi⟩ := exists_eq_single_of_hammingNorm_eq_one huv1
    have hmem : (Pi.single i (1 : ZMod 2) : ι → ZMod 2) ∈ H.checkedBy :=
      hi ▸ mem_dupCode_iff.mp hz
    rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_single_one] at hmem
    exact hcol i hmem

/-- **Claim 3.1 (Minimum distance of $\bar{C}$)**: if `ι` is nonempty and
`2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist`, then
`(dupCode H : Set (ι ⊕ ι → ZMod 2)).hammingMinDist = 2`. -/
theorem hammingMinDist_dupCode [Fintype ι] [Nonempty ι] {H : Matrix ρ ι (ZMod 2)}
    (hd : 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist) :
    (dupCode H : Set (ι ⊕ ι → ZMod 2)).hammingMinDist = 2 :=
  hammingMinDist_dupCode_of_col_ne_zero (col_ne_zero_of_two_le_hammingMinDist hd)

/-! #### Corollary 3.2 and Lemma 1.1: Duplicated CSS Quantum Code -/

/-- Self-orthogonality of `dupParityCheck H`: $\bar{H}\bar{H}^T = H H^T + H H^T = 0$ over
$\mathbb{F}_2$. -/
@[simp] theorem dupParityCheck_mul_transpose_self [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    dupParityCheck H * (dupParityCheck H)ᵀ = 0 := by
  ext r s
  simp [dupParityCheck, Matrix.mul_apply, Fintype.sum_sum_type, CharTwo.add_self_eq_zero]

/-- The duplicated CSS quantum code $\mathrm{CSS}(\bar{H}, \bar{H})$ on $2n = |\iota \oplus \iota|$
qubits. -/
def dupCSSCode [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) : CSSCode ρ ρ (ι ⊕ ι) :=
  ⟨dupParityCheck H, dupParityCheck H, dupParityCheck_mul_transpose_self H⟩

/-- Both classical component codes of `dupCSSCode H` equal `dupCode H`. -/
@[simp] theorem cX_dupCSSCode [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    (dupCSSCode H).cX = dupCode H := by rw [CSSCode.cX_def, dupCode_def]; rfl
/-- Both classical component codes of `dupCSSCode H` equal `dupCode H`. -/
@[simp] theorem cZ_dupCSSCode [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    (dupCSSCode H).cZ = dupCode H := by rw [CSSCode.cZ_def, dupCode_def]; rfl

/-- **Corollary 3.2 & Lemma 1.1 (Logical dimension of $\mathrm{CSS}(\bar{H}, \bar{H})$)**:
`(dupCSSCode H).logicalDim = 2 * Module.finrank (ZMod 2) H.checkedBy`. -/
theorem logicalDim_dupCSSCode [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    (dupCSSCode H).logicalDim = 2 * Module.finrank (ZMod 2) H.checkedBy := by
  rw [CSSCode.logicalDim_def, cX_dupCSSCode, cZ_dupCSSCode, finrank_dupCode, Fintype.card_sum]
  omega

/-- **Corollary 3.2 & Lemma 1.1 (Logical rate of $\mathrm{CSS}(\bar{H}, \bar{H})$)**:
the quantum rate $\frac{k_Q}{2n}$ equals the classical rate $\frac{k}{n}$ of $\ker(H)$. -/
theorem rate_dupCSSCode [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    ((dupCSSCode H).logicalDim : ℝ) / (Fintype.card (ι ⊕ ι) : ℝ) =
      (Module.finrank (ZMod 2) H.checkedBy : ℝ) / (Fintype.card ι : ℝ) := by
  rw [logicalDim_dupCSSCode, Fintype.card_sum]; push_cast
  have h : (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) = 2 * (Fintype.card ι : ℝ) := by ring
  rw [h, mul_div_mul_left _ _ two_ne_zero]

/-- Whenever `0 < Module.finrank (ZMod 2) H.checkedBy`, there exists a coordinate `i : ι` such that
the weight-`2` paired indicator `dupPairIndicator i` lies in `dupCode H` outside the stabilizer
row space `(dupParityCheck H).generatedBy`. -/
theorem exists_dupPairIndicator_notMem_generatedBy [Fintype ρ] [Fintype ι] [DecidableEq ι]
    {H : Matrix ρ ι (ZMod 2)} (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    ∃ i : ι, dupPairIndicator i ∉ (dupParityCheck H).generatedBy := by
  have hne_bot : H.checkedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨i, hi⟩ : ∃ i : ι, c i ≠ 0 := by by_contra h; push Not at h; exact hc0 (funext h)
  refine ⟨i, fun hgen ↦ hi ?_⟩
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hgen
  have haL : a ᵥ* H = Pi.single i 1 := funext fun j ↦ by
    simpa [dupParityCheck, dupPairIndicator] using congrFun ha (Sum.inl j)
  have hc_ker : H *ᵥ c = 0 := Matrix.mem_checkedBy_iff.mp hc
  have hdot : (a ᵥ* H) ⬝ᵥ c = 0 := by rw [← Matrix.dotProduct_mulVec, hc_ker, dotProduct_zero]
  rw [haL, single_dotProduct, one_mul] at hdot
  exact hdot

/-- **Corollary 3.2 & Lemma 1.1 ($X$-distance of $\mathrm{CSS}(\bar{H}, \bar{H})$)**: if
`0 < Module.finrank (ZMod 2) H.checkedBy` and every column of `H` is nonzero, then
`(dupCSSCode H).distX = 2`. -/
theorem distX_dupCSSCode_of_col_ne_zero [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) (hcol : ∀ i : ι, H.col i ≠ 0) :
    (dupCSSCode H).distX = 2 := by
  classical
  obtain ⟨i, hi_notMem⟩ := exists_dupPairIndicator_notMem_generatedBy hk
  have : Nonempty ι := ⟨i⟩
  apply le_antisymm
  · rw [CSSCode.distX_def, cX_dupCSSCode, CSSCode.cZDual_def]
    exact (cosetMinWeight_le (dupPairIndicator_mem_dupCode H i) hi_notMem).trans_eq
      (hammingNorm_dupPairIndicator i)
  · have hpos : 0 < (dupCSSCode H).logicalDim := by rw [logicalDim_dupCSSCode]; omega
    have hle := (dupCSSCode H).hammingMinDist_cX_le_distX
      ((dupCSSCode H).cZDual_lt_cX_iff_logicalDim_pos.mpr hpos)
    rwa [cX_dupCSSCode, hammingMinDist_dupCode_of_col_ne_zero hcol] at hle

/-- **Corollary 3.2 & Lemma 1.1 ($Z$-distance of $\mathrm{CSS}(\bar{H}, \bar{H})$)**: if
`0 < Module.finrank (ZMod 2) H.checkedBy` and every column of `H` is nonzero, then
`(dupCSSCode H).distZ = 2`. -/
theorem distZ_dupCSSCode_of_col_ne_zero [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) (hcol : ∀ i : ι, H.col i ≠ 0) :
    (dupCSSCode H).distZ = 2 := by
  have hZ : (dupParityCheck H).generatedBy = (dupCSSCode H).cZDual := by
    rw [CSSCode.cZDual_def]; rfl
  rw [CSSCode.distZ_def, cZ_dupCSSCode, CSSCode.cXDual_def]
  change cosetMinWeight (dupCode H) (dupParityCheck H).generatedBy = 2
  rw [← cX_dupCSSCode, hZ, ← CSSCode.distX_def]
  exact distX_dupCSSCode_of_col_ne_zero hk hcol

/-- **Corollary 3.2 & Lemma 1.1 (Minimum distance of $\mathrm{CSS}(\bar{H}, \bar{H})$)**: if
`0 < Module.finrank (ZMod 2) H.checkedBy` and every column of `H` is nonzero, then
`(dupCSSCode H).minDist = 2`. -/
theorem minDist_dupCSSCode_of_col_ne_zero [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) (hcol : ∀ i : ι, H.col i ≠ 0) :
    (dupCSSCode H).minDist = 2 := by
  rw [CSSCode.minDist_def, distX_dupCSSCode_of_col_ne_zero hk hcol,
    distZ_dupCSSCode_of_col_ne_zero hk hcol, min_self]

/-- **Corollary 3.2 & Lemma 1.1 ($X$-distance of $\mathrm{CSS}(\bar{H}, \bar{H})$ from classical
distance $\ge 2$)**: if `0 < Module.finrank (ZMod 2) H.checkedBy` and
`2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist`, then `(dupCSSCode H).distX = 2`. -/
theorem distX_dupCSSCode [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy)
    (hd : 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist) :
    (dupCSSCode H).distX = 2 :=
  distX_dupCSSCode_of_col_ne_zero hk (col_ne_zero_of_two_le_hammingMinDist hd)

/-- **Corollary 3.2 & Lemma 1.1 ($Z$-distance of $\mathrm{CSS}(\bar{H}, \bar{H})$ from classical
distance $\ge 2$)**: if `0 < Module.finrank (ZMod 2) H.checkedBy` and
`2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist`, then `(dupCSSCode H).distZ = 2`. -/
theorem distZ_dupCSSCode [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy)
    (hd : 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist) :
    (dupCSSCode H).distZ = 2 :=
  distZ_dupCSSCode_of_col_ne_zero hk (col_ne_zero_of_two_le_hammingMinDist hd)

/-- **Corollary 3.2 & Lemma 1.1 (Minimum distance of $\mathrm{CSS}(\bar{H}, \bar{H})$ from classical
distance $\ge 2$)**: if `0 < Module.finrank (ZMod 2) H.checkedBy` and
`2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist`, then `(dupCSSCode H).minDist = 2`. -/
theorem minDist_dupCSSCode [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy)
    (hd : 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist) :
    (dupCSSCode H).minDist = 2 :=
  minDist_dupCSSCode_of_col_ne_zero hk (col_ne_zero_of_two_le_hammingMinDist hd)

/-- **Corollary 3.2 (`\CoroDistTwo`, lines 324–326 and 847–852)**:
For any parity-check matrix `H : Matrix ρ ι (ZMod 2)` of a classical `[n, k, d]` LDPC LTC with
`0 < k`, `2 ≤ d`, soundness `r`, and locality `w`, the duplicated CSS code
`dupCSSCode H = CSS([H, H], [H, H])` on $2n = |\iota \oplus \iota|$ qubits has logical dimension
$2k$, exact quantum minimum distance $2$ ($d_X = d_Z = d = 2$), componentwise classical soundness
`2 * r`, and Definition 2.4 LDPC QLTC parameters `(r, 2 * w)` (locality `2 * w` and true
operator soundness `r`). -/
theorem coro_dist_two [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {r : ℝ} {w : ℕ}
    (hLTC : IsLDPCClassicalLTC H r w)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy)
    (hd : 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist) :
    (dupCSSCode H).logicalDim = 2 * Module.finrank (ZMod 2) H.checkedBy ∧
      (dupCSSCode H).distX = 2 ∧
      (dupCSSCode H).distZ = 2 ∧
      (dupCSSCode H).minDist = 2 ∧
      (dupCSSCode H).HasSoundness (2 * r) ∧
      (dupCSSCode H).IsLDPCQLTC r (2 * w) := by
  have hdup := isLDPCClassicalLTC_dupParityCheck hLTC
  rw [isLDPCClassicalLTC_iff] at hdup
  have hS : (dupCSSCode H).HasSoundness (2 * r) := by
    rw [CSSCode.hasSoundness_iff]
    exact ⟨hdup.2, hdup.2⟩
  have hOp : (dupCSSCode H).HasOperatorSoundness r := by
    have hhalf := (dupCSSCode H).hasOperatorSoundness_half_of_hasSoundness rfl hS
    simpa [mul_div_cancel_left₀ r (two_ne_zero : (2 : ℝ) ≠ 0)] using hhalf
  have hQ : (dupCSSCode H).IsLDPCQLTC r (2 * w) := by
    rw [CSSCode.isLDPCQLTC_iff, CSSCode.hasLocalityLe_iff]
    exact ⟨⟨hdup.1, hdup.1⟩, hOp⟩
  exact ⟨logicalDim_dupCSSCode H, distX_dupCSSCode hk hd, distZ_dupCSSCode hk hd,
    minDist_dupCSSCode hk hd, hS, hQ⟩

/-- **Lemma 1.1 (`\label{thm:dist2}`, lines 144–146)**:
Instantiating the duplicated-check construction on a classical `[n, k, d]` LDPC LTC yields a
`[[2n, 2k, 2]]` quantum LDPC locally testable CSS code with constant rate $2k / (2n) = k / n$,
componentwise classical soundness `2 * r`, and Definition 2.4 LDPC QLTC parameters `(r, 2 * w)`. -/
theorem thm_dist2 [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {r : ℝ} {w : ℕ}
    (hLTC : IsLDPCClassicalLTC H r w)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy)
    (hd : 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist) :
    (dupCSSCode H).logicalDim = 2 * Module.finrank (ZMod 2) H.checkedBy ∧
      ((dupCSSCode H).logicalDim : ℝ) / (Fintype.card (ι ⊕ ι) : ℝ) =
        (Module.finrank (ZMod 2) H.checkedBy : ℝ) / (Fintype.card ι : ℝ) ∧
      (dupCSSCode H).minDist = 2 ∧
      (dupCSSCode H).HasSoundness (2 * r) ∧
      (dupCSSCode H).IsLDPCQLTC r (2 * w) := by
  obtain ⟨hdim, -, -, hmin, hS, hQ⟩ := coro_dist_two hLTC hk hd
  exact ⟨hdim, rate_dupCSSCode H, hmin, hS, hQ⟩

private def checkedByRep2Equiv : ZMod 2 ≃ₗ[ZMod 2] rep2ParityCheck.checkedBy where
  toFun a := ⟨fun _ ↦ a, (mem_checkedBy_rep2ParityCheck_iff _).mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x.1 0
  left_inv _ := rfl
  right_inv x := Subtype.ext <| funext fun i ↦ by
    have hx := (mem_checkedBy_rep2ParityCheck_iff x.1).mp x.2
    fin_cases i
    · rfl
    · exact hx

/-- The binary repetition code `rep2ParityCheck.checkedBy` has dimension `1`. -/
theorem finrank_checkedBy_rep2ParityCheck :
    Module.finrank (ZMod 2) rep2ParityCheck.checkedBy = 1 :=
  checkedByRep2Equiv.symm.finrank_eq.trans (Module.finrank_self (ZMod 2))

/-- The binary repetition code `rep2ParityCheck.checkedBy` has minimum distance at least `2`. -/
theorem two_le_hammingMinDist_checkedBy_rep2ParityCheck :
    2 ≤ (rep2ParityCheck.checkedBy : Set (Fin 2 → ZMod 2)).hammingMinDist := by
  have h1 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ∈ rep2ParityCheck.checkedBy :=
    (mem_checkedBy_rep2ParityCheck_iff _).mpr rfl
  have hne : rep2ParityCheck.checkedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have h0 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 0 := AddSubgroup.mem_bot.mp (hbot ▸ h1)
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrFun h0 0)
  refine (Set.le_hammingMinDist_iff_hammingNorm
    (E := rep2ParityCheck.checkedBy.toAddSubgroup) hne).mpr ?_
  intro x hx hx0
  have hxEq : x 0 = x 1 := (mem_checkedBy_rep2ParityCheck_iff x).mp hx
  clear hx; revert hxEq hx0 x; decide

/-- **Positive-Dimension Counterexample Witness for Lemma 2.5 and Corollary 3.2**:
For the `[2, 1, 2]` repetition code `rep2ParityCheck` ($H_0 = [1, 1]$ with classical soundness `2`
and locality `2`), the 4-qubit duplicated CSS code `dupCSSCode rep2ParityCheck` is a non-degenerate
`[[4, 2, 2]]` CSS code with componentwise classical soundness `4` and Definition 2.4 LDPC QLTC
parameters `(2, 4)`, while strictly refuting unhalved Definition 2.4 operator soundness `4`. -/
theorem errata_lemma_fact17_dupCSSCode_counterexample :
    (dupCSSCode rep2ParityCheck).logicalDim = 2 ∧
      (dupCSSCode rep2ParityCheck).minDist = 2 ∧
      (dupCSSCode rep2ParityCheck).HasSoundness 4 ∧
      (dupCSSCode rep2ParityCheck).IsLDPCQLTC 2 4 ∧
      ¬ (dupCSSCode rep2ParityCheck).HasOperatorSoundness 4 := by
  have hk : 0 < Module.finrank (ZMod 2) rep2ParityCheck.checkedBy := by
    rw [finrank_checkedBy_rep2ParityCheck]; decide
  obtain ⟨hdim, -, -, hmin, hS, hQ⟩ :=
    coro_dist_two isLDPCClassicalLTC_rep2ParityCheck hk
      two_le_hammingMinDist_checkedBy_rep2ParityCheck
  rw [finrank_checkedBy_rep2ParityCheck] at hdim
  have h22 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h22] at hS
  refine ⟨hdim, hmin, hS, hQ, fun hOp4 ↦ ?_⟩
  rw [CSSCode.hasOperatorSoundness_iff] at hOp4
  let z : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![1, 0] ![0, 0]
  have hψ := hOp4 (cosetState (dupCSSCode rep2ParityCheck) z)
  rw [(dupCSSCode rep2ParityCheck).distExpectation_cosetState, CSSCode.totalCheckExpectation_def,
    (dupCSSCode rep2ParityCheck).checkExpectationX_cosetState, zero_add,
    (dupCSSCode rep2ParityCheck).checkExpectationZ_cosetState, cZ_dupCSSCode,
    hammingDistInf_dupCode] at hψ
  have hdist :
      TauCeti.hammingDistInf (fun i ↦ z (Sum.inl i) + z (Sum.inr i))
        (rep2ParityCheck.checkedBy : Set (Fin 2 → ZMod 2)) = 1 := by
    rw [hammingDistInf_checkedBy_rep2ParityCheck]; decide
  have hsyn : hammingNorm ((dupCSSCode rep2ParityCheck).hZ *ᵥ z) = 1 := by
    change hammingNorm (dupParityCheck rep2ParityCheck *ᵥ z) = 1
    rw [dupParityCheck_mulVec, hammingNorm_rep2ParityCheck_mulVec]; decide
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hcard1 : Fintype.card (Fin 1) = 1 := by decide
  have hpos := (dupCSSCode rep2ParityCheck).stateNormSq_cosetState_pos z
  rw [hdist, hsyn, hcard, hcard1] at hψ
  norm_num at hψ
  linarith

end DuplicatedChecks

/-! ### Section 2: General Classical Check Products (Section 3.2, Lemma 3.3, and Appendix A) -/

section GeneralCheckProducts
variable {ρ₁ ρ₂ ι₁ ι₂ : Type*}

private lemma checkedBy_eq_euclideanDual_span_rows [Fintype ι₁]
    (H : Matrix ρ₁ ι₁ (ZMod 2)) :
    H.checkedBy = (Submodule.span (ZMod 2) (Set.range H.row)).euclideanDual := by
  ext x
  rw [Matrix.mem_checkedBy_iff, Submodule.mem_euclideanDual]
  constructor
  · intro hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨r, rfl⟩
      exact congrFun hx r
    · simp
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro c a _ ha
      rw [smul_dotProduct, ha, smul_zero]
  · intro hx
    ext r
    exact hx (H.row r) (Submodule.subset_span ⟨r, rfl⟩)

private lemma checkedBy_eq_euclideanDual_generatedBy [Fintype ρ₁] [Fintype ι₁]
    (H : Matrix ρ₁ ι₁ (ZMod 2)) :
    H.checkedBy = H.generatedBy.euclideanDual := by
  ext x
  have h := SetLike.ext_iff.mp (Matrix.checkedBy_eq_orthogonal_generatedBy H) x
  simpa [Submodule.mem_euclideanDual] using h

private lemma generatedBy_eq_euclideanDual_checkedBy [Fintype ρ₁] [Fintype ι₁]
    (H : Matrix ρ₁ ι₁ (ZMod 2)) :
    H.generatedBy = H.checkedBy.euclideanDual := by
  rw [checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

/-- The Kronecker / check product parity-check matrix
$H_1 \otimes H_2 \in \mathbb{F}_2^{(\rho_1 \times \rho_2) \times (\iota_1 \times \iota_2)}$. -/
def checkProductMatrix (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    Matrix (ρ₁ × ρ₂) (ι₁ × ι₂) (ZMod 2) :=
  Matrix.kroneckerMap (· * ·) H₁ H₂

/-- Definitional expansion of `checkProductMatrix`. -/
theorem checkProductMatrix_def (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    checkProductMatrix H₁ H₂ = Matrix.kroneckerMap (· * ·) H₁ H₂ := by rfl

/-- Entrywise evaluation of `checkProductMatrix`. -/
@[simp, grind =] theorem checkProductMatrix_apply (H₁ : Matrix ρ₁ ι₁ (ZMod 2))
    (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) (r : ρ₁ × ρ₂) (i : ι₁ × ι₂) :
    checkProductMatrix H₁ H₂ r i = H₁ r.1 i.1 * H₂ r.2 i.2 := by rfl

/-- The classical check product code
$C_1 \star C_2 = \ker(H_1 \otimes H_2) \le \mathbb{F}_2^{\iota_1 \times \iota_2}$. -/
def checkProductCode [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (ι₁ × ι₂) :=
  (checkProductMatrix H₁ H₂).checkedBy

/-- Definitional expansion of `checkProductCode`. -/
theorem checkProductCode_def [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    checkProductCode H₁ H₂ = (checkProductMatrix H₁ H₂).checkedBy := by rfl

/-- The pure tensor word $u \otimes v \in \mathbb{F}_2^{\iota_1 \times \iota_2}$ with entries
$(u \otimes v)(i, j) = u_i v_j$. -/
abbrev tensorWord (u : ι₁ → ZMod 2) (v : ι₂ → ZMod 2) : ι₁ × ι₂ → ZMod 2 :=
  Coding.pureTensorCodeword u v

/-- Definitional expansion of `tensorWord`. -/
theorem tensorWord_def (u : ι₁ → ZMod 2) (v : ι₂ → ZMod 2) :
    tensorWord u v = fun p ↦ u p.1 * v p.2 :=
  Coding.pureTensorCodeword_def u v

/-- Pointwise evaluation of `tensorWord`. -/
theorem tensorWord_apply (u : ι₁ → ZMod 2) (v : ι₂ → ZMod 2) (p : ι₁ × ι₂) :
    tensorWord u v p = u p.1 * v p.2 :=
  Coding.pureTensorCodeword_apply u v p

/-- Pure tensor with zero on the left vanishes. -/
theorem tensorWord_zero_left (v : ι₂ → ZMod 2) :
    tensorWord (0 : ι₁ → ZMod 2) v = 0 :=
  Coding.pureTensorCodeword_zero_left v

/-- Pure tensor with zero on the right vanishes. -/
theorem tensorWord_zero_right (u : ι₁ → ZMod 2) :
    tensorWord u (0 : ι₂ → ZMod 2) = 0 :=
  Coding.pureTensorCodeword_zero_right u

/-- The Hamming weight of a pure tensor word factors as $|u \otimes v| = |u| \cdot |v|$. -/
theorem hammingNorm_tensorWord [Fintype ι₁] [Fintype ι₂]
    (u : ι₁ → ZMod 2) (v : ι₂ → ZMod 2) :
    hammingNorm (tensorWord u v) = hammingNorm u * hammingNorm v :=
  Coding.hammingNorm_pureTensorCodeword u v

/-- Action of `checkProductMatrix H₁ H₂` on a pure tensor word:
$(H_1 \otimes H_2)(u \otimes v) = (H_1 u) \otimes (H_2 v)$. -/
theorem checkProductMatrix_mulVec_tensorWord [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (u : ι₁ → ZMod 2) (v : ι₂ → ZMod 2) :
    checkProductMatrix H₁ H₂ *ᵥ tensorWord u v = tensorWord (H₁ *ᵥ u) (H₂ *ᵥ v) := by
  ext ⟨r₁, r₂⟩
  simp only [Matrix.mulVec, dotProduct, checkProductMatrix_apply, tensorWord_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Left vector-matrix multiplication of `checkProductMatrix H₁ H₂` by a pure tensor word:
$(a \otimes b)^T (H_1 \otimes H_2) = (a^T H_1) \otimes (b^T H_2)$. -/
theorem vecMul_checkProductMatrix_tensorWord [Fintype ρ₁] [Fintype ρ₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (a : ρ₁ → ZMod 2) (b : ρ₂ → ZMod 2) :
    tensorWord a b ᵥ* checkProductMatrix H₁ H₂ = tensorWord (a ᵥ* H₁) (b ᵥ* H₂) := by
  ext ⟨i₁, i₂⟩
  simp only [Matrix.vecMul, dotProduct, checkProductMatrix_apply, tensorWord_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  ring

/-- Row weights of `checkProductMatrix H₁ H₂` multiply. -/
theorem rowWeight_checkProductMatrix [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) (r : ρ₁ × ρ₂) :
    rowWeight (checkProductMatrix H₁ H₂) r = rowWeight H₁ r.1 * rowWeight H₂ r.2 := by
  have hrow : (checkProductMatrix H₁ H₂).row r = tensorWord (H₁.row r.1) (H₂.row r.2) := by
    ext p; simp
  rw [rowWeight_def, rowWeight_def, rowWeight_def, hrow]
  exact hammingNorm_tensorWord (H₁.row r.1) (H₂.row r.2)

/-- Column weights of `checkProductMatrix H₁ H₂` multiply. -/
theorem colWeight_checkProductMatrix [Fintype ρ₁] [Fintype ρ₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) (p : ι₁ × ι₂) :
    colWeight (checkProductMatrix H₁ H₂) p = colWeight H₁ p.1 * colWeight H₂ p.2 := by
  have hcol : (checkProductMatrix H₁ H₂).col p = tensorWord (H₁.col p.1) (H₂.col p.2) := by
    ext r; simp
  rw [colWeight_def, colWeight_def, colWeight_def, hcol]
  exact hammingNorm_tensorWord (H₁.col p.1) (H₂.col p.2)

/-- If `H₁` has row weight at most `w₁` and `H₂` has row weight at most `w₂`, then
`checkProductMatrix H₁ H₂` has row weight at most `w₁ * w₂`. -/
theorem hasRowWeightLe_checkProductMatrix [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)} {w₁ w₂ : ℕ}
    (h₁ : HasRowWeightLe H₁ w₁) (h₂ : HasRowWeightLe H₂ w₂) :
    HasRowWeightLe (checkProductMatrix H₁ H₂) (w₁ * w₂) := by
  rw [hasRowWeightLe_iff] at h₁ h₂ ⊢
  intro r; rw [rowWeight_checkProductMatrix]; exact Nat.mul_le_mul (h₁ r.1) (h₂ r.2)

/-- If `H₁` has column weight at most `w₁` and `H₂` has column weight at most `w₂`, then
`checkProductMatrix H₁ H₂` has column weight at most `w₁ * w₂`. -/
theorem hasColWeightLe_checkProductMatrix [Fintype ρ₁] [Fintype ρ₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)} {w₁ w₂ : ℕ}
    (h₁ : HasColWeightLe H₁ w₁) (h₂ : HasColWeightLe H₂ w₂) :
    HasColWeightLe (checkProductMatrix H₁ H₂) (w₁ * w₂) := by
  rw [hasColWeightLe_iff] at h₁ h₂ ⊢
  intro p; rw [colWeight_checkProductMatrix]; exact Nat.mul_le_mul (h₁ p.1) (h₂ p.2)

/-- If `H₁` has locality at most `w₁` and `H₂` has locality at most `w₂`, then
`checkProductMatrix H₁ H₂` has locality at most `w₁ * w₂`. -/
theorem hasLocalityLe_checkProductMatrix [Fintype ρ₁] [Fintype ρ₂] [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)} {w₁ w₂ : ℕ}
    (h₁ : HasLocalityLe H₁ w₁) (h₂ : HasLocalityLe H₂ w₂) :
    HasLocalityLe (checkProductMatrix H₁ H₂) (w₁ * w₂) := by
  rw [hasLocalityLe_iff] at h₁ h₂ ⊢
  exact ⟨hasRowWeightLe_checkProductMatrix h₁.1 h₂.1, hasColWeightLe_checkProductMatrix h₁.2 h₂.2⟩

/-! #### Tensor Factor Codes and Lemma 3.3 -/

/-- The tensor product code $C_1 \otimes C_2 \le \mathbb{F}_2^{\iota_1 \times \iota_2}$. -/
abbrev tensorProductCode (C₁ : TauCeti.LinearCode (ZMod 2) ι₁)
    (C₂ : TauCeti.LinearCode (ZMod 2) ι₂) :
    TauCeti.LinearCode (ZMod 2) (ι₁ × ι₂) :=
  Coding.tensorProductCode C₁ C₂

/-- The left tensor factor code
$C_1 \otimes \mathbb{F}_2^{\iota_2} \le \mathbb{F}_2^{\iota_1 \times \iota_2}$,
consisting of words whose columns all belong to $C_1$. -/
abbrev leftTensorCode (C₁ : TauCeti.LinearCode (ZMod 2) ι₁) (ι₂ : Type*) :
    TauCeti.LinearCode (ZMod 2) (ι₁ × ι₂) :=
  Coding.tensorProductCode C₁ (⊤ : TauCeti.LinearCode (ZMod 2) ι₂)

/-- The right tensor factor code
$\mathbb{F}_2^{\iota_1} \otimes C_2 \le \mathbb{F}_2^{\iota_1 \times \iota_2}$,
consisting of words whose rows all belong to $C_2$. -/
abbrev rightTensorCode (ι₁ : Type*) (C₂ : TauCeti.LinearCode (ZMod 2) ι₂) :
    TauCeti.LinearCode (ZMod 2) (ι₁ × ι₂) :=
  Coding.tensorProductCode (⊤ : TauCeti.LinearCode (ZMod 2) ι₁) C₂

/-- Membership in `leftTensorCode C₁ ι₂`. -/
theorem mem_leftTensorCode_iff [Finite ι₁] {C₁ : TauCeti.LinearCode (ZMod 2) ι₁}
    {x : ι₁ × ι₂ → ZMod 2} :
    x ∈ leftTensorCode C₁ ι₂ ↔ ∀ j : ι₂, (fun i ↦ x (i, j)) ∈ C₁ := by
  simp [Coding.mem_tensorProductCode_iff]

/-- Membership in `rightTensorCode ι₁ C₂`. -/
theorem mem_rightTensorCode_iff [Finite ι₁] {C₂ : TauCeti.LinearCode (ZMod 2) ι₂}
    {x : ι₁ × ι₂ → ZMod 2} :
    x ∈ rightTensorCode ι₁ C₂ ↔ ∀ i : ι₁, (fun j ↦ x (i, j)) ∈ C₂ := by
  simp [Coding.mem_tensorProductCode_iff]

/-- Membership in `tensorProductCode C₁ C₂`. -/
theorem mem_tensorProductCode_iff [Finite ι₁] {C₁ : TauCeti.LinearCode (ZMod 2) ι₁}
    {C₂ : TauCeti.LinearCode (ZMod 2) ι₂} {x : ι₁ × ι₂ → ZMod 2} :
    x ∈ tensorProductCode C₁ C₂ ↔
      (∀ j : ι₂, (fun i ↦ x (i, j)) ∈ C₁) ∧ (∀ i : ι₁, (fun j ↦ x (i, j)) ∈ C₂) := by
  rw [Coding.mem_tensorProductCode_iff, and_comm]

/-- For any `u ∈ C₁` and `v : ι₂ → ZMod 2`, `tensorWord u v ∈ leftTensorCode C₁ ι₂`. -/
theorem tensorWord_mem_leftTensorCode {C₁ : TauCeti.LinearCode (ZMod 2) ι₁}
    {u : ι₁ → ZMod 2} (hu : u ∈ C₁) (v : ι₂ → ZMod 2) :
    tensorWord u v ∈ leftTensorCode C₁ ι₂ :=
  Coding.pureTensorCodeword_mem_tensorProductCode hu Submodule.mem_top

/-- For any `u : ι₁ → ZMod 2` and `v ∈ C₂`, `tensorWord u v ∈ rightTensorCode ι₁ C₂`. -/
theorem tensorWord_mem_rightTensorCode {C₂ : TauCeti.LinearCode (ZMod 2) ι₂}
    (u : ι₁ → ZMod 2) {v : ι₂ → ZMod 2} (hv : v ∈ C₂) :
    tensorWord u v ∈ rightTensorCode ι₁ C₂ :=
  Coding.pureTensorCodeword_mem_tensorProductCode Submodule.mem_top hv

/-- For any `u ∈ C₁` and `v ∈ C₂`, `tensorWord u v ∈ tensorProductCode C₁ C₂`. -/
theorem tensorWord_mem_tensorProductCode {C₁ : TauCeti.LinearCode (ZMod 2) ι₁}
    {C₂ : TauCeti.LinearCode (ZMod 2) ι₂} {u : ι₁ → ZMod 2} {v : ι₂ → ZMod 2}
    (hu : u ∈ C₁) (hv : v ∈ C₂) :
    tensorWord u v ∈ tensorProductCode C₁ C₂ :=
  Coding.pureTensorCodeword_mem_tensorProductCode hu hv

/-- Dimension of `tensorProductCode C₁ C₂`:
$\dim(C_1 \otimes C_2) = \dim C_1 \cdot \dim C_2$. -/
theorem finrank_tensorProductCode [Finite ι₁] [Finite ι₂]
    (C₁ : TauCeti.LinearCode (ZMod 2) ι₁) (C₂ : TauCeti.LinearCode (ZMod 2) ι₂) :
    Module.finrank (ZMod 2) (tensorProductCode C₁ C₂) =
      Module.finrank (ZMod 2) C₁ * Module.finrank (ZMod 2) C₂ :=
  Coding.finrank_tensorProductCode C₁ C₂

/-- Dimension of `leftTensorCode C₁ ι₂`:
$\dim(C_1 \otimes \mathbb{F}_2^{\iota_2}) = k_1 |\iota_2|$. -/
theorem finrank_leftTensorCode [Finite ι₁] [Fintype ι₂]
    (C₁ : TauCeti.LinearCode (ZMod 2) ι₁) :
    Module.finrank (ZMod 2) (leftTensorCode C₁ ι₂) =
      Module.finrank (ZMod 2) C₁ * Fintype.card ι₂ := by
  rw [Coding.finrank_tensorProductCode, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Dimension of `rightTensorCode ι₁ C₂`:
$\dim(\mathbb{F}_2^{\iota_1} \otimes C_2) = |\iota_1| k_2$. -/
theorem finrank_rightTensorCode [Fintype ι₁] [Finite ι₂]
    (C₂ : TauCeti.LinearCode (ZMod 2) ι₂) :
    Module.finrank (ZMod 2) (rightTensorCode ι₁ C₂) =
      Fintype.card ι₁ * Module.finrank (ZMod 2) C₂ := by
  rw [Coding.finrank_tensorProductCode, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Syndrome of `x : ι₁ × ι₂ → ZMod 2` under `checkProductMatrix H₁ H₂` factored through `H₁` then
`H₂`. -/
theorem checkProductMatrix_mulVec_apply [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (x : ι₁ × ι₂ → ZMod 2) (r₁ : ρ₁) (r₂ : ρ₂) :
    (checkProductMatrix H₁ H₂ *ᵥ x) (r₁, r₂) =
      (H₂ *ᵥ fun j ↦ (H₁ *ᵥ fun i ↦ x (i, j)) r₁) r₂ := by
  simp only [Matrix.mulVec, dotProduct, checkProductMatrix_apply, Fintype.sum_prod_type_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Syndrome of `x : ι₁ × ι₂ → ZMod 2` under `checkProductMatrix H₁ H₂` factored through `H₂` then
`H₁`. -/
theorem checkProductMatrix_mulVec_apply_symm [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (x : ι₁ × ι₂ → ZMod 2) (r₁ : ρ₁) (r₂ : ρ₂) :
    (checkProductMatrix H₁ H₂ *ᵥ x) (r₁, r₂) =
      (H₁ *ᵥ fun i ↦ (H₂ *ᵥ fun j ↦ x (i, j)) r₂) r₁ := by
  simp only [Matrix.mulVec, dotProduct, checkProductMatrix_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `x ∈ checkProductCode H₁ H₂` if and only if for every row `r₁` of `H₁`, the `H₁`-syndrome vector
across columns belongs to `H₂.checkedBy`. -/
theorem mem_checkProductCode_iff_forall_row_left [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)} {x : ι₁ × ι₂ → ZMod 2} :
    x ∈ checkProductCode H₁ H₂ ↔
      ∀ r₁ : ρ₁, (fun j ↦ (H₁ *ᵥ fun i ↦ x (i, j)) r₁) ∈ H₂.checkedBy := by
  simp only [checkProductCode_def, Matrix.mem_checkedBy_iff, funext_iff, Prod.forall,
    Pi.zero_apply, checkProductMatrix_mulVec_apply]

/-- `x ∈ checkProductCode H₁ H₂` if and only if for every row `r₂` of `H₂`, the `H₂`-syndrome vector
across rows belongs to `H₁.checkedBy`. -/
theorem mem_checkProductCode_iff_forall_row_right [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)} {x : ι₁ × ι₂ → ZMod 2} :
    x ∈ checkProductCode H₁ H₂ ↔
      ∀ r₂ : ρ₂, (fun i ↦ (H₂ *ᵥ fun j ↦ x (i, j)) r₂) ∈ H₁.checkedBy := by
  rw [checkProductCode_def, Matrix.mem_checkedBy_iff, funext_iff, Prod.forall, forall_comm]
  simp only [Matrix.mem_checkedBy_iff, funext_iff, Pi.zero_apply,
    checkProductMatrix_mulVec_apply_symm]

/-- Every pure tensor `tensorWord u v` with `u ∈ H₁.generatedBy` and `v ∈ H₂.generatedBy` belongs
to `(checkProductMatrix H₁ H₂).generatedBy`. -/
theorem tensorWord_mem_generatedBy_checkProductMatrix [Fintype ρ₁] [Fintype ρ₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)}
    {u : ι₁ → ZMod 2} {v : ι₂ → ZMod 2}
    (hu : u ∈ H₁.generatedBy) (hv : v ∈ H₂.generatedBy) :
    tensorWord u v ∈ (checkProductMatrix H₁ H₂).generatedBy := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hu
  obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
  exact Matrix.mem_generatedBy_iff.mpr ⟨tensorWord a b,
    vecMul_checkProductMatrix_tensorWord H₁ H₂ a b⟩

private lemma span_rows_checkProductMatrix
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (checkProductMatrix H₁ H₂).row) =
      Coding.tensorProductCode
        (Submodule.span (ZMod 2) (Set.range H₁.row))
        (Submodule.span (ZMod 2) (Set.range H₂.row)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
    have hrow : (checkProductMatrix H₁ H₂).row (r₁, r₂) =
        Coding.pureTensorCodeword (H₁.row r₁) (H₂.row r₂) := by
      ext p; simp [Coding.pureTensorCodeword_apply]
    rw [hrow]
    exact Coding.pureTensorCodeword_mem_tensorProductCode
      (Submodule.subset_span ⟨r₁, rfl⟩) (Submodule.subset_span ⟨r₂, rfl⟩)
  · rw [Coding.tensorProductCode_le_iff]
    intro u hu v hv
    refine Submodule.span_induction (p := fun u _ ↦
        Coding.pureTensorCodeword u v ∈
          Submodule.span (ZMod 2) (Set.range (checkProductMatrix H₁ H₂).row))
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨r₁, rfl⟩
      refine Submodule.span_induction (p := fun v _ ↦
          Coding.pureTensorCodeword (H₁.row r₁) v ∈
            Submodule.span (ZMod 2) (Set.range (checkProductMatrix H₁ H₂).row))
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨r₂, rfl⟩
        have hrow : Coding.pureTensorCodeword (H₁.row r₁) (H₂.row r₂) =
            (checkProductMatrix H₁ H₂).row (r₁, r₂) := by
          ext p; simp [Coding.pureTensorCodeword_apply]
        rw [hrow]
        exact Submodule.subset_span ⟨(r₁, r₂), rfl⟩
      · rw [Coding.pureTensorCodeword_zero_right]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [Coding.pureTensorCodeword_add_right]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [Coding.pureTensorCodeword_smul_right]; exact Submodule.smul_mem _ c ha
    · rw [Coding.pureTensorCodeword_zero_left]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [Coding.pureTensorCodeword_add_left]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [Coding.pureTensorCodeword_smul_left]; exact Submodule.smul_mem _ c ha

/-- **Row space of $H_1 \otimes H_2$ (Appendix A, line 866)**:
`(checkProductMatrix H₁ H₂).generatedBy = tensorProductCode H₁.generatedBy H₂.generatedBy`. -/
theorem generatedBy_checkProductMatrix [Fintype ρ₁] [Fintype ρ₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    (checkProductMatrix H₁ H₂).generatedBy =
      tensorProductCode H₁.generatedBy H₂.generatedBy := by
  apply le_antisymm
  · rw [Matrix.generatedBy_le_iff]
    rintro ⟨r₁, r₂⟩
    have hrow : (checkProductMatrix H₁ H₂).row (r₁, r₂) =
        tensorWord (H₁.row r₁) (H₂.row r₂) := by
      ext p; simp
    rw [hrow]
    exact Coding.pureTensorCodeword_mem_tensorProductCode
      (H₁.row_mem_generatedBy r₁) (H₂.row_mem_generatedBy r₂)
  · rw [Coding.tensorProductCode_le_iff]
    intro u hu v hv
    exact tensorWord_mem_generatedBy_checkProductMatrix hu hv

/-- `checkProductCode H₁ H₂` coincides with the canonical check product code
`Coding.checkProductCode H₁.checkedBy H₂.checkedBy`. -/
theorem checkProductCode_eq_coding [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    checkProductCode H₁ H₂ = Coding.checkProductCode H₁.checkedBy H₂.checkedBy := by
  rw [checkProductCode_def, checkedBy_eq_euclideanDual_span_rows,
    span_rows_checkProductMatrix, Coding.euclideanDual_tensorProductCode,
    ← checkedBy_eq_euclideanDual_span_rows, ← checkedBy_eq_euclideanDual_span_rows]

/-- **Lemma 3.3(1) (`\label{lem:cpprop}`, lines 350 and 866)**:
$C_1 \star C_2 = C_1 \otimes \mathbb{F}_2^{\iota_2} + \mathbb{F}_2^{\iota_1} \otimes C_2$. -/
theorem checkProductCode_eq_sup [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    checkProductCode H₁ H₂ =
      leftTensorCode H₁.checkedBy ι₂ ⊔ rightTensorCode ι₁ H₂.checkedBy := by
  rw [checkProductCode_eq_coding, Coding.checkProductCode_def]

/-- Dimension of the row space of `checkProductMatrix H₁ H₂`. -/
theorem finrank_generatedBy_checkProductMatrix [Fintype ρ₁] [Fintype ρ₂] [Finite ι₁]
    [Finite ι₂] (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    Module.finrank (ZMod 2) (checkProductMatrix H₁ H₂).generatedBy =
      Module.finrank (ZMod 2) H₁.generatedBy * Module.finrank (ZMod 2) H₂.generatedBy := by
  rw [generatedBy_checkProductMatrix, finrank_tensorProductCode]

/-- **Lemma 3.3(2) (`\label{lem:cpprop}`, lines 351 and 866)**:
$\dim(C_1 \star C_2) = n_1 n_2 - (n_1 - k_1)(n_2 - k_2)$. -/
theorem finrank_checkProductCode [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    Module.finrank (ZMod 2) (checkProductCode H₁ H₂) =
      Fintype.card ι₁ * Fintype.card ι₂ -
        (Fintype.card ι₁ - Module.finrank (ZMod 2) H₁.checkedBy) *
          (Fintype.card ι₂ - Module.finrank (ZMod 2) H₂.checkedBy) := by
  rw [checkProductCode_eq_coding, Coding.finrank_checkProductCode]
  have hk₁ : Module.finrank (ZMod 2) H₁.checkedBy ≤ Fintype.card ι₁ :=
    (Submodule.finrank_le H₁.checkedBy).trans_eq (Module.finrank_fintype_fun_eq_card (ZMod 2))
  have hk₂ : Module.finrank (ZMod 2) H₂.checkedBy ≤ Fintype.card ι₂ :=
    (Submodule.finrank_le H₂.checkedBy).trans_eq (Module.finrank_fintype_fun_eq_card (ZMod 2))
  have hle₁ : Module.finrank (ZMod 2) H₁.checkedBy * Module.finrank (ZMod 2) H₂.checkedBy ≤
      Module.finrank (ZMod 2) H₁.checkedBy * Fintype.card ι₂ +
        Fintype.card ι₁ * Module.finrank (ZMod 2) H₂.checkedBy :=
    (Nat.mul_le_mul_left _ hk₂).trans (Nat.le_add_right _ _)
  have hle₂ : (Fintype.card ι₁ - Module.finrank (ZMod 2) H₁.checkedBy) *
      (Fintype.card ι₂ - Module.finrank (ZMod 2) H₂.checkedBy) ≤
      Fintype.card ι₁ * Fintype.card ι₂ :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  zify [hk₁, hk₂, hle₁, hle₂]
  ring

/-- Pure tensor `tensorWord y (Pi.single j 1)` with `y ∈ H₁.checkedBy` belongs to
`checkProductCode H₁ H₂`. -/
theorem tensorWord_single_right_mem_checkProductCode [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    {y : ι₁ → ZMod 2} (hy : y ∈ H₁.checkedBy) (j : ι₂) :
    tensorWord y (Pi.single j 1) ∈ checkProductCode H₁ H₂ := by
  rw [checkProductCode_def, Matrix.mem_checkedBy_iff, checkProductMatrix_mulVec_tensorWord,
    Matrix.mem_checkedBy_iff.mp hy, tensorWord_zero_left]

/-- Pure tensor `tensorWord (Pi.single i 1) z` with `z ∈ H₂.checkedBy` belongs to
`checkProductCode H₁ H₂`. -/
theorem tensorWord_single_left_mem_checkProductCode [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) {H₂ : Matrix ρ₂ ι₂ (ZMod 2)}
    (i : ι₁) {z : ι₂ → ZMod 2} (hz : z ∈ H₂.checkedBy) :
    tensorWord (Pi.single i 1) z ∈ checkProductCode H₁ H₂ := by
  rw [checkProductCode_def, Matrix.mem_checkedBy_iff, checkProductMatrix_mulVec_tensorWord,
    Matrix.mem_checkedBy_iff.mp hz, tensorWord_zero_right]

/-- **Lemma 3.3(3) (`\label{lem:cpprop}`, lines 352 and 870–906)**:
When both classical component codes $C_1 = \ker(H_1)$ and $C_2 = \ker(H_2)$ have positive
dimension, the check product code $C_1 \star C_2$ has exact minimum distance $\min(d_1, d_2)$. -/
theorem hammingMinDist_checkProductCode [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)}
    (hk₁ : 0 < Module.finrank (ZMod 2) H₁.checkedBy)
    (hk₂ : 0 < Module.finrank (ZMod 2) H₂.checkedBy) :
    (checkProductCode H₁ H₂ : Set (ι₁ × ι₂ → ZMod 2)).hammingMinDist =
      min (H₁.checkedBy : Set (ι₁ → ZMod 2)).hammingMinDist
        (H₂.checkedBy : Set (ι₂ → ZMod 2)).hammingMinDist := by
  have hne₁ : H₁.checkedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk₁; omega
  have hne₂ : H₂.checkedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk₂; omega
  obtain ⟨y, -, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₁
  obtain ⟨z, -, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₂
  obtain ⟨i₀, -⟩ : ∃ i : ι₁, y i ≠ 0 := by by_contra h; push Not at h; exact hy0 (funext h)
  obtain ⟨j₀, -⟩ : ∃ j : ι₂, z j ≠ 0 := by by_contra h; push Not at h; exact hz0 (funext h)
  have : Nonempty ι₁ := ⟨i₀⟩
  have : Nonempty ι₂ := ⟨j₀⟩
  rw [checkProductCode_eq_coding]
  exact Coding.hammingMinDist_checkProductCode hne₁ hne₂

/-- Any nonzero codeword `x ∈ checkProductCode H₁ H₂` has Hamming weight at least
$\min(d(C_1), d(C_2))$. -/
theorem min_hammingMinDist_le_hammingNorm_of_mem_checkProductCode [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)}
    {x : ι₁ × ι₂ → ZMod 2} (hx : x ∈ checkProductCode H₁ H₂) (hx0 : x ≠ 0) :
    min (H₁.checkedBy : Set (ι₁ → ZMod 2)).hammingMinDist
        (H₂.checkedBy : Set (ι₂ → ZMod 2)).hammingMinDist ≤
      hammingNorm x := by
  by_cases h₁ : H₁.checkedBy = ⊥
  · have hsub : (H₁.checkedBy : Set (ι₁ → ZMod 2)).Subsingleton := by
      intro a ha b hb; simp [h₁] at ha hb; exact ha.trans hb.symm
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub]
    exact (min_le_left _ _).trans (Nat.zero_le _)
  · by_cases h₂ : H₂.checkedBy = ⊥
    · have hsub : (H₂.checkedBy : Set (ι₂ → ZMod 2)).Subsingleton := by
        intro a ha b hb; simp [h₂] at ha hb; exact ha.trans hb.symm
      rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub]
      exact (min_le_right _ _).trans (Nat.zero_le _)
    · obtain ⟨y, -, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁
      obtain ⟨z, -, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₂
      obtain ⟨i₀, -⟩ : ∃ i : ι₁, y i ≠ 0 := by by_contra h; push Not at h; exact hy0 (funext h)
      obtain ⟨j₀, -⟩ : ∃ j : ι₂, z j ≠ 0 := by by_contra h; push Not at h; exact hz0 (funext h)
      have : Nonempty ι₁ := ⟨i₀⟩
      have : Nonempty ι₂ := ⟨j₀⟩
      have hmd : (checkProductCode H₁ H₂ : Set (ι₁ × ι₂ → ZMod 2)).hammingMinDist =
          min (H₁.checkedBy : Set (ι₁ → ZMod 2)).hammingMinDist
            (H₂.checkedBy : Set (ι₂ → ZMod 2)).hammingMinDist := by
        rw [checkProductCode_eq_coding]
        exact Coding.hammingMinDist_checkProductCode h₁ h₂
      rw [← hmd]
      exact Set.hammingMinDist_le_hammingNorm (checkProductCode H₁ H₂).zero_mem hx hx0

/-- **Lemma 3.3 (`\label{lem:cpprop}`, `\CheckProductProperty`, lines 347–354 and 854–906)**:
Combined statement of the dual tensor decomposition, dimension formula, and minimum distance of the
classical check product code $C_1 \star C_2 = \ker(H_1 \otimes H_2)$. -/
theorem lem_cpprop [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix ρ₁ ι₁ (ZMod 2)} {H₂ : Matrix ρ₂ ι₂ (ZMod 2)}
    (hk₁ : 0 < Module.finrank (ZMod 2) H₁.checkedBy)
    (hk₂ : 0 < Module.finrank (ZMod 2) H₂.checkedBy) :
    checkProductCode H₁ H₂ =
        leftTensorCode H₁.checkedBy ι₂ ⊔ rightTensorCode ι₁ H₂.checkedBy ∧
      Module.finrank (ZMod 2) (checkProductCode H₁ H₂) =
        Fintype.card ι₁ * Fintype.card ι₂ -
          (Fintype.card ι₁ - Module.finrank (ZMod 2) H₁.checkedBy) *
            (Fintype.card ι₂ - Module.finrank (ZMod 2) H₂.checkedBy) ∧
      (checkProductCode H₁ H₂ : Set (ι₁ × ι₂ → ZMod 2)).hammingMinDist =
        min (H₁.checkedBy : Set (ι₁ → ZMod 2)).hammingMinDist
          (H₂.checkedBy : Set (ι₂ → ZMod 2)).hammingMinDist :=
  ⟨checkProductCode_eq_sup H₁ H₂, finrank_checkProductCode H₁ H₂,
    hammingMinDist_checkProductCode hk₁ hk₂⟩

end GeneralCheckProducts

/-! ### Section 3: Quantum Check Product (Definition 3.4, Lemma 3.5, and Appendix A) -/

section QuantumCheckProduct
variable {ρX ρZ ιQ ρ ι : Type*}

/-- Orthogonality of the Kronecker parity-check matrices in Definition 3.4:
$(H_X \otimes H)(H_Z \otimes H)^T = (H_X H_Z^T) \otimes (H H^T) = 0$. -/
theorem checkProductMatrix_mul_transpose_checkProductMatrix
    [Fintype ρX] [Fintype ρZ] [Fintype ιQ] [Fintype ι]
    (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    checkProductMatrix Q.hX H * (checkProductMatrix Q.hZ H)ᵀ = 0 := by
  rw [checkProductMatrix_def, checkProductMatrix_def, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, Q.comm, Matrix.zero_kronecker]

/-- When `0 < Module.finrank (ZMod 2) C`, there exists a standard basis vector
`Pi.single i (1 : ZMod 2)` outside `C.euclideanDual`. -/
theorem exists_single_notMem_euclideanDual [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} (hk : 0 < Module.finrank (ZMod 2) C) :
    ∃ j : ι, (Pi.single j (1 : ZMod 2) : ι → ZMod 2) ∉ C.euclideanDual := by
  by_contra hall; push Not at hall
  have htop : C.euclideanDual = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = ∑ j : ι, v j • Pi.single j (1 : ZMod 2) := by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun j _ ↦ C.euclideanDual.smul_mem (v j) (hall j)
  have hbot : C = ⊥ := by
    rw [← Submodule.euclideanDual_euclideanDual C, htop, Submodule.euclideanDual_top_eq_bot]
  rw [hbot, finrank_bot] at hk; omega

/-- When `0 < Module.finrank (ZMod 2) H.checkedBy`, there exists `j : ι` with
`Pi.single j (1 : ZMod 2) ∉ H.generatedBy`. -/
theorem exists_single_notMem_generatedBy [Fintype ρ] [Fintype ι] [DecidableEq ι]
    {H : Matrix ρ ι (ZMod 2)} (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    ∃ j : ι, (Pi.single j (1 : ZMod 2) : ι → ZMod 2) ∉ H.generatedBy := by
  rw [generatedBy_eq_euclideanDual_checkedBy]
  exact exists_single_notMem_euclideanDual hk

/-- If `x ≠ 0` and `v ∉ H₂.generatedBy`, then
`tensorWord x v ∉ (checkProductMatrix H₁ H₂).generatedBy`. -/
theorem tensorWord_notMem_generatedBy_checkProductMatrix_of_right
    [Fintype ρX] [Fintype ρ]
    {H₁ : Matrix ρX ιQ (ZMod 2)} {H₂ : Matrix ρ ι (ZMod 2)}
    {x : ιQ → ZMod 2} {v : ι → ZMod 2} (hx0 : x ≠ 0) (hv : v ∉ H₂.generatedBy) :
    tensorWord x v ∉ (checkProductMatrix H₁ H₂).generatedBy := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : ιQ, x i ≠ 0 := by by_contra h; push Not at h; exact hx0 (funext h)
  have hxi₀ : x i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
  intro hmem; rw [generatedBy_checkProductMatrix] at hmem
  have hrow := (Coding.slice_mem_of_mem_tensorProductCode hmem).1 i₀
  have heq : (fun j ↦ tensorWord x v (i₀, j)) = v :=
    funext fun j ↦ by simp [hxi₀]
  rw [heq] at hrow; exact hv hrow

/-- If `u ∉ H₁.generatedBy` and `y ≠ 0`, then
`tensorWord u y ∉ (checkProductMatrix H₁ H₂).generatedBy`. -/
theorem tensorWord_notMem_generatedBy_checkProductMatrix_of_left
    [Fintype ρX] [Fintype ρ]
    {H₁ : Matrix ρX ιQ (ZMod 2)} {H₂ : Matrix ρ ι (ZMod 2)}
    {u : ιQ → ZMod 2} {y : ι → ZMod 2} (hu : u ∉ H₁.generatedBy) (hy0 : y ≠ 0) :
    tensorWord u y ∉ (checkProductMatrix H₁ H₂).generatedBy := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι, y j ≠ 0 := by by_contra h; push Not at h; exact hy0 (funext h)
  have hyj₀ : y j₀ = 1 := zmod2_eq_one_of_ne_zero hj₀
  intro hmem; rw [generatedBy_checkProductMatrix] at hmem
  have hcol := (Coding.slice_mem_of_mem_tensorProductCode hmem).2 j₀
  have heq : (fun i ↦ tensorWord u y (i, j₀)) = u :=
    funext fun i ↦ by simp [hyj₀]
  rw [heq] at hcol; exact hu hcol

/-- Exact coset minimum weight of `checkProductCode HX H` modulo
`(checkProductMatrix HZ H).generatedBy`. -/
theorem cosetMinWeight_checkProductCode [Fintype ρZ] [Fintype ιQ] [Fintype ρ] [Fintype ι]
    {HX : Matrix ρX ιQ (ZMod 2)} {HZ : Matrix ρZ ιQ (ZMod 2)} {H : Matrix ρ ι (ZMod 2)}
    (hkX : 0 < Module.finrank (ZMod 2) HX.checkedBy)
    (hkZ : 0 < Module.finrank (ZMod 2) HZ.checkedBy)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    cosetMinWeight (checkProductCode HX H) (checkProductMatrix HZ H).generatedBy =
      min (HX.checkedBy : Set (ιQ → ZMod 2)).hammingMinDist
        (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist := by
  classical
  have hneX : HX.checkedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have h0 : HX.checkedBy = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [h0, finrank_bot] at hkX; omega
  have hneH : H.checkedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have h0 : H.checkedBy = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [h0, finrank_bot] at hk; omega
  obtain ⟨x, hx, hx0, hdx⟩ := Set.exists_hammingNorm_eq_hammingMinDist hneX
  obtain ⟨y, hy, hy0, hdy⟩ := Set.exists_hammingNorm_eq_hammingMinDist hneH
  obtain ⟨j₀, hj₀⟩ := exists_single_notMem_generatedBy hk
  obtain ⟨i₀, hi₀⟩ := exists_single_notMem_generatedBy hkZ
  have hw₁_cX : tensorWord x (Pi.single j₀ 1) ∈ checkProductCode HX H :=
    tensorWord_single_right_mem_checkProductCode H hx j₀
  have hw₁_not : tensorWord x (Pi.single j₀ 1) ∉ (checkProductMatrix HZ H).generatedBy :=
    tensorWord_notMem_generatedBy_checkProductMatrix_of_right hx0 hj₀
  have hw₂_cX : tensorWord (Pi.single i₀ 1) y ∈ checkProductCode HX H :=
    tensorWord_single_left_mem_checkProductCode HX i₀ hy
  have hw₂_not : tensorWord (Pi.single i₀ 1) y ∉ (checkProductMatrix HZ H).generatedBy :=
    tensorWord_notMem_generatedBy_checkProductMatrix_of_left hi₀ hy0
  apply le_antisymm
  · refine le_min ?_ ?_
    · refine (cosetMinWeight_le hw₁_cX hw₁_not).trans_eq ?_
      rw [hammingNorm_tensorWord, hammingNorm_single_one, mul_one]; exact hdx
    · refine (cosetMinWeight_le hw₂_cX hw₂_not).trans_eq ?_
      rw [hammingNorm_tensorWord, hammingNorm_single_one, one_mul]; exact hdy
  · have hnonempty :
        ((checkProductCode HX H : Set (ιQ × ι → ZMod 2)) \
          ((checkProductMatrix HZ H).generatedBy : Set (ιQ × ι → ZMod 2))).Nonempty :=
      ⟨tensorWord x (Pi.single j₀ 1), hw₁_cX, hw₁_not⟩
    have hle := hammingMinDist_le_cosetMinWeight hnonempty
    rwa [hammingMinDist_checkProductCode hkX hk] at hle

variable [Fintype ρX] [Fintype ρZ] [Fintype ιQ] [Fintype ρ] [Fintype ι]

namespace CSSCode

/-- **Definition 3.4 (Check-Product of classical and quantum code, line 357)**:
Given a quantum CSS code $Q = \mathrm{CSS}(H_X, H_Z)$ and a classical parity-check matrix $H$,
their check product is $Q \star C = \mathrm{CSS}(H_X \otimes H, H_Z \otimes H)$. -/
def checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    CSSCode (ρX × ρ) (ρZ × ρ) (ιQ × ι) where
  hX := checkProductMatrix Q.hX H
  hZ := checkProductMatrix Q.hZ H
  comm := checkProductMatrix_mul_transpose_checkProductMatrix Q H

@[simp] theorem hX_checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    (Q.checkProduct H).hX = checkProductMatrix Q.hX H := by rfl

@[simp] theorem hZ_checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    (Q.checkProduct H).hZ = checkProductMatrix Q.hZ H := by rfl

@[simp] theorem cX_checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    (Q.checkProduct H).cX = checkProductCode Q.hX H := by
  rw [CSSCode.cX_def, hX_checkProduct, checkProductCode_def]

@[simp] theorem cZ_checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    (Q.checkProduct H).cZ = checkProductCode Q.hZ H := by
  rw [CSSCode.cZ_def, hZ_checkProduct, checkProductCode_def]

@[simp] theorem cXDual_checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    (Q.checkProduct H).cXDual = (checkProductMatrix Q.hX H).generatedBy := by
  rw [CSSCode.cXDual_def, hX_checkProduct]

@[simp] theorem cZDual_checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    (Q.checkProduct H).cZDual = (checkProductMatrix Q.hZ H).generatedBy := by
  rw [CSSCode.cZDual_def, hZ_checkProduct]

/-- Logical dimension of `Q.checkProduct H`:
$k(Q \star C) = n_Q n - (n_Q - k_Q)(n - k)$. -/
theorem logicalDim_checkProduct (Q : CSSCode ρX ρZ ιQ) (H : Matrix ρ ι (ZMod 2)) :
    (Q.checkProduct H).logicalDim =
      Fintype.card ιQ * Fintype.card ι -
        (Fintype.card ιQ - Q.logicalDim) *
          (Fintype.card ι - Module.finrank (ZMod 2) H.checkedBy) := by
  rw [(Q.checkProduct H).logicalDim_eq_finrank_cX_sub_finrank_cZDual, cX_checkProduct,
    cZDual_checkProduct, finrank_checkProductCode, finrank_generatedBy_checkProductMatrix]
  have hH := Submodule.finrank_add_finrank_euclideanDual H.generatedBy
  rw [← checkedBy_eq_euclideanDual_generatedBy] at hH
  have hHr : Module.finrank (ZMod 2) H.generatedBy =
      Fintype.card ι - Module.finrank (ZMod 2) H.checkedBy := by omega
  have hZX : Module.finrank (ZMod 2) Q.cZDual ≤ Module.finrank (ZMod 2) Q.cX :=
    Submodule.finrank_mono Q.cZDual_le_cX
  have hQ : Fintype.card ιQ - Q.logicalDim =
      (Fintype.card ιQ - Module.finrank (ZMod 2) Q.cX) + Module.finrank (ZMod 2) Q.cZDual := by
    have hX : Module.finrank (ZMod 2) Q.cX ≤ Fintype.card ιQ :=
      (Submodule.finrank_le Q.cX).trans_eq (Module.finrank_fintype_fun_eq_card (ZMod 2))
    rw [Q.logicalDim_eq_finrank_cX_sub_finrank_cZDual]; omega
  rw [← Q.cX_def, ← Q.cZDual_def, hHr, hQ, Nat.add_mul, Nat.sub_sub]

/-- **Lemma 3.5 ($X$-distance of $Q \star C$, lines 362–377 and 908–921)**:
When $C_X$, $C_Z$, and $C = \ker(H)$ have positive dimension,
$d_X(Q \star C) = \min(d(C_X), d(C))$. -/
theorem distX_checkProduct {Q : CSSCode ρX ρZ ιQ} {H : Matrix ρ ι (ZMod 2)}
    (hkX : 0 < Module.finrank (ZMod 2) Q.cX)
    (hkZ : 0 < Module.finrank (ZMod 2) Q.cZ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (Q.checkProduct H).distX =
      min (Q.cX : Set (ιQ → ZMod 2)).hammingMinDist
        (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist := by
  rw [CSSCode.distX_def, cX_checkProduct, cZDual_checkProduct, Q.cX_def]
  rw [Q.cX_def] at hkX
  rw [Q.cZ_def] at hkZ
  exact cosetMinWeight_checkProductCode hkX hkZ hk

/-- **Lemma 3.5 ($Z$-distance of $Q \star C$, lines 362–377 and 908–921)**:
When $C_X$, $C_Z$, and $C = \ker(H)$ have positive dimension,
$d_Z(Q \star C) = \min(d(C_Z), d(C))$. -/
theorem distZ_checkProduct {Q : CSSCode ρX ρZ ιQ} {H : Matrix ρ ι (ZMod 2)}
    (hkX : 0 < Module.finrank (ZMod 2) Q.cX)
    (hkZ : 0 < Module.finrank (ZMod 2) Q.cZ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (Q.checkProduct H).distZ =
      min (Q.cZ : Set (ιQ → ZMod 2)).hammingMinDist
        (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist := by
  rw [CSSCode.distZ_def, cZ_checkProduct, cXDual_checkProduct, Q.cZ_def]
  rw [Q.cX_def] at hkX
  rw [Q.cZ_def] at hkZ
  exact cosetMinWeight_checkProductCode hkZ hkX hk

/-- **Lemma 3.5 (`\label{lem:cpquantum}`, `\CPDistance`, lines 362–364 and 908–921)**:
When $C_X$, $C_Z$, and $C = \ker(H)$ have positive dimension, the quantum check product code
$Q \star C$ has exact quantum minimum distance $\min(d(C), \min(d(C_X), d(C_Z)))$. -/
theorem minDist_checkProduct {Q : CSSCode ρX ρZ ιQ} {H : Matrix ρ ι (ZMod 2)}
    (hkX : 0 < Module.finrank (ZMod 2) Q.cX)
    (hkZ : 0 < Module.finrank (ZMod 2) Q.cZ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (Q.checkProduct H).minDist =
      min (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist
        (min (Q.cX : Set (ιQ → ZMod 2)).hammingMinDist
          (Q.cZ : Set (ιQ → ZMod 2)).hammingMinDist) := by
  rw [CSSCode.minDist_def, Q.distX_checkProduct hkX hkZ hk, Q.distZ_checkProduct hkX hkZ hk]
  omega

end CSSCode

/-- **Lemma 3.5 (`\label{lem:cpquantum}`, `\CPDistance`, lines 362–364 and 908–921)**:
Top-level distance formula for the quantum check product code $Q \star C$. -/
theorem lem_cpquantum {Q : CSSCode ρX ρZ ιQ} {H : Matrix ρ ι (ZMod 2)}
    (hkX : 0 < Module.finrank (ZMod 2) Q.cX)
    (hkZ : 0 < Module.finrank (ZMod 2) Q.cZ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (Q.checkProduct H).minDist =
      min (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist
        (min (Q.cX : Set (ιQ → ZMod 2)).hammingMinDist
          (Q.cZ : Set (ιQ → ZMod 2)).hammingMinDist) :=
  Q.minDist_checkProduct hkX hkZ hk

end QuantumCheckProduct

end Papers.arxiv_2209_11405
