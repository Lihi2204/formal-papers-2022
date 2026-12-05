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

public import Papers.arxiv_2209_11405.CheckProduct
public import Papers.arxiv_2209_11405.Preliminaries
public import Papers.arxiv_2209_11405.RandomCSS
public import TauCeti.InformationTheory.Coding.Systematic.Basic
public import TauCeti.InformationTheory.Coding.Systematic.RowReduction

/-!
# The Check Product of a Classical LTC and a Quantum LTC

This module formalizes Section 4 (*The Check Product of a CLTC and a QLTC*),
Appendix B (*Omitted Proofs in Section 4*), and Theorem 1.2 of Andrew Cross,
Zhiyang He, Anand Natarajan, Mario Szegedy, and Guanyu Zhu,
*Quantum Locally Testable Code with Constant Soundness* (`arXiv:2209.11405v3`), in Lean with
standard axioms:

1. **Systematic parity-check matrices, Claim 4.1, and Corollary 4.2 (Section 4, Equation 6
   `\label{eq:LTCform}`, Claim 4.1 `\label{cl:tr}`, Corollary 4.2 `\label{cor:transform}`)**:
   `sysParityCheck` ($H' = [I_m \mid R]$), `sysParityCheckPerm` ($H'\Pi^{-1}$), point-to-code
   distance upper bound $d_{\mathrm{H}}(x, \ker(H'\Pi^{-1})) \le |H'\Pi^{-1} x|$, classical
   soundness $\frac{n}{m} = \frac{1}{1 - r} \ge 1$ (and $\ge \frac{1}{r}$ whenever $m \le k$, i.e.
   $r \ge 1/2$), the compiling errata counterexample `errata_claim_tr_counterexample` on the
   $[3, 1, 3]$ repetition code ($r = 1/3 < 1/2$), and transformation of arbitrary classical linear
   codes and quantum CSS codes into systematic form preserving code space, rate, and distance.
2. **Testability of check products with systematic codes (Section 4, Lemma 4.3
   `\label{lem:cpCLTC}`)**: for any classical LTC $C = \ker(H)$ with soundness $\rho \ge 0$ and
   locality $w$, and any systematic code $C_X = \ker(H_X)$ where $H_X = [I_{m_X} \mid R]\Pi^{-1}$
   has locality $w_X$, the check product $C_X \star C$ has locality $w w_X$ and classical soundness
   at least $\rho n_X / m_X$.
3. **Check product of a systematic quantum CSS code and a classical LTC (Section 4, Theorem 4.4
   `\label{thm:cp2QLTC}`, Appendix B, and Theorem 1.2 `\label{thm:scale}`)**: parameters of
   $\bar{Q} \star C$ — including both componentwise classical soundness (`CSSCode.HasSoundness`)
   and true Definition 2.4 quantum operator soundness (`CSSCode.HasOperatorSoundness` /
   `CSSCode.IsLDPCQLTC`) — and instantiation with the rate-$1/2$ linear-distance random CSS codes
   of Lemma 4.5 (`RandomCSS.lean`) to obtain QLTCs with componentwise soundness $4\rho$, true
   Definition 2.4 LDPC QLTC operator soundness $2\rho$, dimension $(1 + r) n_1 n_2 / 2$, two-sided
   distance $\Theta(\min(d_1, n_2))$, and locality $O(n_2)$.

## Main declarations
* `Papers.arxiv_2209_11405.sysParityCheck`, `Papers.arxiv_2209_11405.sysParityCheckPerm`,
  `Papers.arxiv_2209_11405.hammingDistInf_sysParityCheck_le`,
  `Papers.arxiv_2209_11405.hammingDistInf_sysParityCheckPerm_le`,
  `Papers.arxiv_2209_11405.hasSoundness_sysParityCheck`,
  `Papers.arxiv_2209_11405.hasSoundness_sysParityCheckPerm`,
  `Papers.arxiv_2209_11405.hasSoundness_sysParityCheckPerm_inv_rate_of_le`,
  `Papers.arxiv_2209_11405.errata_claim_tr_counterexample`,
  `Papers.arxiv_2209_11405.cor_transform_classical`,
  `Papers.arxiv_2209_11405.cor_transform_css`.
* `Papers.arxiv_2209_11405.hasSoundness_checkProductMatrix_sysParityCheck`,
  `Papers.arxiv_2209_11405.hasSoundness_checkProductMatrix_sysParityCheckPerm`,
  `Papers.arxiv_2209_11405.lem_cpCLTC`.
* `Papers.arxiv_2209_11405.thm_cp2QLTC_sys`,
  `Papers.arxiv_2209_11405.thm_cp2QLTC`,
  `Papers.arxiv_2209_11405.thm_scale`,
  `Papers.arxiv_2209_11405.thm_scale_asymptotic`.

## Source correspondence
* `main.tex`:
  * Equation (6) (`\label{eq:LTCform}`, line 386) & Claim 4.1 (`\label{cl:tr}`, `\SimpleForm`,
    lines 390–409): `sysParityCheck`, `sysParityCheckPerm`, `hammingDistInf_sysParityCheck_le`,
    `hammingDistInf_sysParityCheckPerm_le`, `hasSoundness_sysParityCheck`,
    `hasSoundness_sysParityCheckPerm`, `hasSoundness_sysParityCheckPerm_inv_rate_of_le`,
    `errata_claim_tr_counterexample`.
  * Corollary 4.2 (`\label{cor:transform}`, lines 412–415): `cor_transform_classical`,
    `cor_transform_css`.
  * Lemma 4.3 (`\label{lem:cpCLTC}`, `\CPTestability`, lines 422–498):
    `hasSoundness_checkProductMatrix_sysParityCheck`,
    `hasSoundness_checkProductMatrix_sysParityCheckPerm`, `lem_cpCLTC`.
  * Theorem 4.4 (`\label{thm:cp2QLTC}`, `\CPQLTC`, lines 503–512 and 1020–1031) & Theorem 1.2
    (`\label{thm:scale}`, lines 150–152 and 536–544): `thm_cp2QLTC_sys`, `thm_cp2QLTC`,
    `thm_scale`, `thm_scale_asymptotic`.

## Formalization Notes
* **Claim 4.1 (`\label{cl:tr}`, lines 390–409) and Corollary 4.2 (`\label{cor:transform}`,
  lines 412–415)**: For an $m \times n$ systematic check matrix $H' = [I_m \mid R]$ with $m$
  linearly independent rows, the proof establishes $d_{\mathrm{H}}(x, C) \le |H'x|$, yielding
  classical soundness $n / m = \frac{1}{1 - r}$ where $r = k / n = (n - m) / n$ is the rate of $C$.
  Line 400 writes $n / m = 1 / r$, which holds when $r = 1/2$ (and $n / m \ge 1 / r$ when
  $r \ge 1/2$, i.e. $m \le k$), whereas for $r < 1/2$ (such as the $[3, 1, 3]$ repetition code with
  $n = 3, m = 2, k = 1, d = 3, r = 1/3$) the exact soundness is $n / m = 3/2 < 3 = 1 / r$. See
  `errata_claim_tr_counterexample` and `Papers/arxiv_2209_11405/README.md`.
-/

public section
noncomputable section
open Finset Function Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2209_11405

/-! ### Section 1: Systematic Parity-Check Matrices, Claim 4.1, and Corollary 4.2 -/

section SystematicForm
variable {ρ κ ι : Type*}

/-- The systematic parity-check matrix
$H' = [I_\rho \mid R] \in \mathbb{F}_2^{\rho \times (\rho \oplus \kappa)}$ of Equation (6)
(`\label{eq:LTCform}`, line 386). -/
def sysParityCheck [DecidableEq ρ] (R : Matrix ρ κ (ZMod 2)) : Matrix ρ (ρ ⊕ κ) (ZMod 2) :=
  Matrix.fromCols (1 : Matrix ρ ρ (ZMod 2)) R

/-- Definitional expansion of `sysParityCheck`. -/
theorem sysParityCheck_def [DecidableEq ρ] (R : Matrix ρ κ (ZMod 2)) :
    sysParityCheck R = Matrix.fromCols (1 : Matrix ρ ρ (ZMod 2)) R := by rfl

/-- The column-permuted systematic parity-check matrix
$H'\Pi^{-1} \in \mathbb{F}_2^{\rho \times \iota}$ associated to an equivalence
`e : ι ≃ ρ ⊕ κ`. -/
def sysParityCheckPerm [DecidableEq ρ] (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) :
    Matrix ρ ι (ZMod 2) :=
  (sysParityCheck R).submatrix id e

/-- Definitional expansion of `sysParityCheckPerm`. -/
theorem sysParityCheckPerm_def [DecidableEq ρ] (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) :
    sysParityCheckPerm R e = (sysParityCheck R).submatrix id e := by rfl

/-- Syndrome evaluation for `sysParityCheck R`:
$([I_\rho \mid R] x)_r = x(\mathrm{inl}\,r) + (R x_{\mathrm{inr}})_r$. -/
theorem sysParityCheck_mulVec [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) (x : ρ ⊕ κ → ZMod 2) :
    sysParityCheck R *ᵥ x = (x ∘ Sum.inl) + R *ᵥ (x ∘ Sum.inr) := by
  rw [sysParityCheck_def, Matrix.fromCols_mulVec, Matrix.one_mulVec]

/-- Membership in `(sysParityCheck R).checkedBy` holds if and only if
$x_{\mathrm{inl}} = R x_{\mathrm{inr}}$. -/
theorem mem_checkedBy_sysParityCheck_iff [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {R : Matrix ρ κ (ZMod 2)} {x : ρ ⊕ κ → ZMod 2} :
    x ∈ (sysParityCheck R).checkedBy ↔ x ∘ Sum.inl = R *ᵥ (x ∘ Sum.inr) := by
  rw [Matrix.mem_checkedBy_iff, sysParityCheck_mulVec]
  refine ⟨fun h ↦ funext fun r ↦ CharTwo.add_eq_zero.mp (congrFun h r),
    fun h ↦ funext fun r ↦ ?_⟩
  have hr := congrFun h r
  dsimp at hr ⊢
  rw [hr, CharTwo.add_self_eq_zero]

/-- The systematic correction word $y = x + \sum_{r \in S} e_{\mathrm{inl}\,r}$ from the proof of
Claim 4.1 (lines 401–406), obtained by flipping the information-complement bits violated by `x`. -/
def sysCorrection [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) (x : ρ ⊕ κ → ZMod 2) : ρ ⊕ κ → ZMod 2 :=
  Sum.elim ((x ∘ Sum.inl) + (sysParityCheck R *ᵥ x)) (x ∘ Sum.inr)

/-- The systematic correction word `sysCorrection R x` is always a codeword in
`(sysParityCheck R).checkedBy`. -/
theorem sysCorrection_mem_checkedBy [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) (x : ρ ⊕ κ → ZMod 2) :
    sysCorrection R x ∈ (sysParityCheck R).checkedBy := by
  rw [mem_checkedBy_sysParityCheck_iff]
  change (x ∘ Sum.inl) + (sysParityCheck R *ᵥ x) = R *ᵥ (x ∘ Sum.inr)
  rw [sysParityCheck_mulVec]
  ext r
  dsimp
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The Hamming distance between `x` and `sysCorrection R x` equals the syndrome weight
`hammingNorm (sysParityCheck R *ᵥ x)`. -/
theorem hammingDist_sysCorrection [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) (x : ρ ⊕ κ → ZMod 2) :
    hammingDist x (sysCorrection R x) = hammingNorm (sysParityCheck R *ᵥ x) := by
  have hsplit : hammingDist x (sysCorrection R x) =
      hammingDist (x ∘ Sum.inl) (sysCorrection R x ∘ Sum.inl) +
        hammingDist (x ∘ Sum.inr) (sysCorrection R x ∘ Sum.inr) := by
    rw [hammingDist, hammingDist, hammingDist, Finset.card_filter, Finset.card_filter,
      Finset.card_filter, Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  have hR : hammingDist (x ∘ Sum.inr) (sysCorrection R x ∘ Sum.inr) = 0 := hammingDist_self _
  have hL : hammingDist (x ∘ Sum.inl) (sysCorrection R x ∘ Sum.inl) =
      hammingNorm (sysParityCheck R *ᵥ x) := by
    have hpt : ∀ a s : ZMod 2, (a ≠ a + s) = (s ≠ 0) := by decide
    simp [hammingDist, hammingNorm, sysCorrection, hpt]
  rw [hL, hR, add_zero]

/-- **Claim 4.1 (Core distance-to-syndrome inequality, lines 401–407)**: for every
$x \in \mathbb{F}_2^{\rho \oplus \kappa}$,
$d_{\mathrm{H}}(x, \ker[I_\rho \mid R]) \le |[I_\rho \mid R] x|$. -/
theorem hammingDistInf_sysParityCheck_le [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) (x : ρ ⊕ κ → ZMod 2) :
    TauCeti.hammingDistInf x ((sysParityCheck R).checkedBy : Set (ρ ⊕ κ → ZMod 2)) ≤
      hammingNorm (sysParityCheck R *ᵥ x) :=
  (TauCeti.hammingDistInf_le (sysCorrection_mem_checkedBy R x)).trans_eq
    (hammingDist_sysCorrection R x)

/-- Syndrome evaluation for `sysParityCheckPerm R e`. -/
theorem sysParityCheckPerm_mulVec [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ι]
    (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) (x : ι → ZMod 2) :
    sysParityCheckPerm R e *ᵥ x = sysParityCheck R *ᵥ (x ∘ e.symm) := by
  ext r
  simp only [sysParityCheckPerm, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    Function.comp_apply]
  exact Fintype.sum_equiv e (fun i ↦ sysParityCheck R r (e i) * x i)
    (fun p ↦ sysParityCheck R r p * x (e.symm p)) fun i ↦ by rw [e.symm_apply_apply]

/-- Membership in `(sysParityCheckPerm R e).checkedBy`. -/
theorem mem_checkedBy_sysParityCheckPerm_iff [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ι]
    {R : Matrix ρ κ (ZMod 2)} {e : ι ≃ ρ ⊕ κ} {x : ι → ZMod 2} :
    x ∈ (sysParityCheckPerm R e).checkedBy ↔ (x ∘ e.symm) ∈ (sysParityCheck R).checkedBy := by
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff, sysParityCheckPerm_mulVec]

/-- Reindexing along `e : ι ≃ ρ ⊕ κ` preserves `hammingDist`. -/
theorem hammingDist_comp_equiv [Fintype ρ] [Fintype κ] [Fintype ι]
    (e : ι ≃ ρ ⊕ κ) (x y : ι → ZMod 2) :
    hammingDist (x ∘ e.symm) (y ∘ e.symm) = hammingDist x y := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv e.symm
    (fun p ↦ if x (e.symm p) ≠ y (e.symm p) then 1 else 0)
    (fun i ↦ if x i ≠ y i then 1 else 0) fun p ↦ rfl

/-- Point-to-code distance under `sysParityCheckPerm R e`. -/
theorem hammingDistInf_sysParityCheckPerm_eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ι]
    (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) (x : ι → ZMod 2) :
    TauCeti.hammingDistInf x ((sysParityCheckPerm R e).checkedBy : Set (ι → ZMod 2)) =
      TauCeti.hammingDistInf (x ∘ e.symm)
        ((sysParityCheck R).checkedBy : Set (ρ ⊕ κ → ZMod 2)) := by
  apply le_antisymm
  · obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf (x ∘ e.symm)
      ⟨0, (sysParityCheck R).checkedBy.zero_mem⟩
    have hce : c ∘ e ∈ (sysParityCheckPerm R e).checkedBy := by
      rw [mem_checkedBy_sysParityCheckPerm_iff]
      have hcomp : (c ∘ e) ∘ e.symm = c := funext fun p ↦ by simp
      rwa [hcomp]
    refine (TauCeti.hammingDistInf_le hce).trans ?_
    rw [← hdist, ← hammingDist_comp_equiv e x (c ∘ e)]
    have hcomp : (c ∘ e) ∘ e.symm = c := funext fun p ↦ by simp
    rw [hcomp]
  · obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf x
      ⟨0, (sysParityCheckPerm R e).checkedBy.zero_mem⟩
    have hce : c ∘ e.symm ∈ (sysParityCheck R).checkedBy :=
      mem_checkedBy_sysParityCheckPerm_iff.mp hc
    refine (TauCeti.hammingDistInf_le hce).trans ?_
    rw [← hdist, hammingDist_comp_equiv e x c]

private lemma fintype_of_equiv_sum_right [Finite ι] (e : ι ≃ ρ ⊕ κ) : Nonempty (Fintype κ) := by
  have : Finite (ρ ⊕ κ) := Finite.of_equiv ι e
  have : Finite κ := Finite.of_injective (Sum.inr : κ → ρ ⊕ κ) Sum.inr_injective
  exact ⟨Fintype.ofFinite κ⟩

private lemma fintype_of_equiv_sum_left [Finite ι] (e : ι ≃ ρ ⊕ κ) : Nonempty (Fintype ρ) := by
  have : Finite (ρ ⊕ κ) := Finite.of_equiv ι e
  have : Finite ρ := Finite.of_injective (Sum.inl : ρ → ρ ⊕ κ) Sum.inl_injective
  exact ⟨Fintype.ofFinite ρ⟩

/-- **Claim 4.1 (Core distance-to-syndrome inequality for permuted systematic check matrix)**:
for every $x \in \mathbb{F}_2^\iota$,
$d_{\mathrm{H}}(x, \ker(H'\Pi^{-1})) \le |H'\Pi^{-1} x|$. -/
theorem hammingDistInf_sysParityCheckPerm_le [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) (x : ι → ZMod 2) :
    TauCeti.hammingDistInf x ((sysParityCheckPerm R e).checkedBy : Set (ι → ZMod 2)) ≤
      hammingNorm (sysParityCheckPerm R e *ᵥ x) := by
  obtain ⟨_⟩ := fintype_of_equiv_sum_right e
  rw [hammingDistInf_sysParityCheckPerm_eq, sysParityCheckPerm_mulVec]
  exact hammingDistInf_sysParityCheck_le R (x ∘ e.symm)

/-- **Claim 4.1 (`\label{cl:tr}`, `\SimpleForm`, lines 390–409, sharp form)**:
the systematic parity-check matrix `sysParityCheck R` has classical soundness
$\frac{|\rho \oplus \kappa|}{|\rho|} = \frac{n}{m}$. -/
theorem hasSoundness_sysParityCheck [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) :
    HasSoundness (sysParityCheck R)
      ((Fintype.card (ρ ⊕ κ) : ℝ) / (Fintype.card ρ : ℝ)) := by
  rw [hasSoundness_iff]
  intro x
  by_cases hρ : Fintype.card ρ = 0
  · simp only [hρ, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hρ' : (Fintype.card ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ
    rw [div_mul_cancel₀ _ hρ']
    have hle : (TauCeti.hammingDistInf x ((sysParityCheck R).checkedBy : Set (ρ ⊕ κ → ZMod 2)) :
        ℝ) ≤ (hammingNorm (sysParityCheck R *ᵥ x) : ℝ) := by
      exact_mod_cast hammingDistInf_sysParityCheck_le R x
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- **Claim 4.1 (`\label{cl:tr}`, `\SimpleForm`, column-permuted form)**:
for any `e : ι ≃ ρ ⊕ κ`, `sysParityCheckPerm R e` has classical soundness
$\frac{|\iota|}{|\rho|} = \frac{n}{m}$. -/
theorem hasSoundness_sysParityCheckPerm [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) :
    HasSoundness (sysParityCheckPerm R e)
      ((Fintype.card ι : ℝ) / (Fintype.card ρ : ℝ)) := by
  rw [hasSoundness_iff]
  intro x
  by_cases hρ : Fintype.card ρ = 0
  · simp only [hρ, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hρ' : (Fintype.card ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ
    rw [div_mul_cancel₀ _ hρ']
    have hle : (TauCeti.hammingDistInf x ((sysParityCheckPerm R e).checkedBy : Set (ι → ZMod 2)) :
        ℝ) ≤ (hammingNorm (sysParityCheckPerm R e *ᵥ x) : ℝ) := by
      exact_mod_cast hammingDistInf_sysParityCheckPerm_le R e x
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- Every column-permuted systematic parity-check matrix `sysParityCheckPerm R e` has classical
soundness at least `1`. -/
theorem hasSoundness_sysParityCheckPerm_one [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) :
    HasSoundness (sysParityCheckPerm R e) 1 := by
  obtain ⟨_⟩ := fintype_of_equiv_sum_right e
  rw [hasSoundness_iff]
  intro x
  rw [one_mul]
  have hcard : Fintype.card ρ ≤ Fintype.card ι := by
    rw [Fintype.card_congr e, Fintype.card_sum]
    exact Nat.le_add_right _ _
  have hcard_r : (Fintype.card ρ : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hle : (TauCeti.hammingDistInf x ((sysParityCheckPerm R e).checkedBy : Set (ι → ZMod 2)) :
      ℝ) ≤ (hammingNorm (sysParityCheckPerm R e *ᵥ x) : ℝ) := by
    exact_mod_cast hammingDistInf_sysParityCheckPerm_le R e x
  exact mul_le_mul hcard_r hle (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Claim 4.1 (`\label{cl:tr}`, reciprocal-rate bound when $m \le k$, i.e. rate $r \ge 1/2$)**:
when `Fintype.card ρ ≤ Fintype.card κ`, `sysParityCheckPerm R e` has classical soundness at least
$\frac{|\iota|}{|\kappa|} = \frac{1}{r}$. -/
theorem hasSoundness_sysParityCheckPerm_inv_rate_of_le [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ι] (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ)
    (h : Fintype.card ρ ≤ Fintype.card κ) :
    HasSoundness (sysParityCheckPerm R e)
      ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) := by
  by_cases hρ : Fintype.card ρ = 0
  · rw [hasSoundness_iff]
    intro x
    simp only [hρ, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · refine (hasSoundness_sysParityCheckPerm R e).mono ?_
    have hρ_pos : (0 : ℝ) < (Fintype.card ρ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hρ)
    have hle : (Fintype.card ρ : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast h
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hρ_pos hle

/-- Linear equivalence between `(sysParityCheck R).checkedBy` and `κ → ZMod 2` via projection onto
the information coordinates `Sum.inr`. -/
def checkedBySysParityCheckEquiv [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) :
    (sysParityCheck R).checkedBy ≃ₗ[ZMod 2] (κ → ZMod 2) where
  toFun x := x.1 ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨Sum.elim (R *ᵥ u) u, mem_checkedBy_sysParityCheck_iff.mpr rfl⟩
  left_inv x := by
    ext (r | k)
    · have hx := congrFun (mem_checkedBy_sysParityCheck_iff.mp x.2) r
      exact hx.symm
    · rfl
  right_inv _ := rfl

/-- The code checked by `sysParityCheck R` has dimension `Fintype.card κ`. -/
theorem finrank_checkedBy_sysParityCheck [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (R : Matrix ρ κ (ZMod 2)) :
    Module.finrank (ZMod 2) (sysParityCheck R).checkedBy = Fintype.card κ := by
  rw [(checkedBySysParityCheckEquiv R).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Linear equivalence between `(sysParityCheckPerm R e).checkedBy` and
`(sysParityCheck R).checkedBy`. -/
def checkedBySysParityCheckPermEquiv [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ι]
    (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) :
    (sysParityCheckPerm R e).checkedBy ≃ₗ[ZMod 2] (sysParityCheck R).checkedBy where
  toFun x := ⟨x.1 ∘ e.symm, mem_checkedBy_sysParityCheckPerm_iff.mp x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1 ∘ e, by
    rw [mem_checkedBy_sysParityCheckPerm_iff]
    have hcomp : (y.1 ∘ e) ∘ e.symm = y.1 := funext fun p ↦ by simp
    rw [hcomp]
    exact y.2⟩
  left_inv x := by ext i; simp
  right_inv y := by ext p; simp

/-- The code checked by `sysParityCheckPerm R e` has dimension `Fintype.card κ`. -/
theorem finrank_checkedBy_sysParityCheckPerm [DecidableEq ρ] [Fintype κ] [Fintype ι]
    (R : Matrix ρ κ (ZMod 2)) (e : ι ≃ ρ ⊕ κ) :
    Module.finrank (ZMod 2) (sysParityCheckPerm R e).checkedBy = Fintype.card κ := by
  obtain ⟨_⟩ := fintype_of_equiv_sum_left e
  rw [(checkedBySysParityCheckPermEquiv R e).finrank_eq, finrank_checkedBy_sysParityCheck]

/-! #### Errata Counterexample for Claim 4.1 when Rate $r < 1/2$ -/

/-- The `2 × 1` all-ones redundancy block of the systematic parity-check matrix for the
$[3, 1, 3]$ binary repetition code. -/
def rep3Redundancy : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1

/-- The `2 × 3` systematic parity-check matrix
$H' = \begin{bmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{bmatrix}$ of the $[3, 1, 3]$ binary repetition
code on `Fin 2 ⊕ Fin 1`. -/
def rep3SysParityCheck : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) (ZMod 2) :=
  sysParityCheck rep3Redundancy

/-- **Compiling Errata Counterexample for Claim 4.1**:
For the $[3, 1, 3]$ binary repetition code checked by `rep3SysParityCheck` ($n = 3$, $m = 2$,
$k = 1 > 0$, $d = 3 \ge 2$, rate $r = k / n = 1 / 3$), the rows of `rep3SysParityCheck` are
linearly independent and `rep3SysParityCheck` satisfies the sharp classical soundness bound
$n / m = \frac{1}{1 - r} = 3 / 2$, whereas soundness $1 / r = 3$ is refuted on
$x = \mathrm{Sum.elim}\ ![1, 0]\ ![0]$ (where $d_{\mathrm{H}}(x, C) = 1$ and
$|H'x| / m = 1 / 2$). -/
theorem errata_claim_tr_counterexample :
    LinearIndependent (ZMod 2) rep3SysParityCheck.row ∧
      Module.finrank (ZMod 2) rep3SysParityCheck.checkedBy = 1 ∧
      2 ≤ (rep3SysParityCheck.checkedBy : Set (Fin 2 ⊕ Fin 1 → ZMod 2)).hammingMinDist ∧
      HasSoundness rep3SysParityCheck (3 / 2) ∧
      ¬ HasSoundness rep3SysParityCheck 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.linearIndependent_row_one_fromCols rep3Redundancy
  · rw [rep3SysParityCheck, finrank_checkedBy_sysParityCheck, Fintype.card_fin]
  · have hne : rep3SysParityCheck.checkedBy.toAddSubgroup ≠ ⊥ := by
      intro hbot
      have hSub : rep3SysParityCheck.checkedBy = ⊥ := Submodule.toAddSubgroup_injective hbot
      have hdim : Module.finrank (ZMod 2) rep3SysParityCheck.checkedBy = 1 := by
        rw [rep3SysParityCheck, finrank_checkedBy_sysParityCheck, Fintype.card_fin]
      rw [hSub, finrank_bot] at hdim
      omega
    refine (Set.le_hammingMinDist_iff_hammingNorm
      (E := rep3SysParityCheck.checkedBy.toAddSubgroup) hne).mpr ?_
    have hdec : ∀ c : Fin 2 ⊕ Fin 1 → ZMod 2,
        rep3SysParityCheck *ᵥ c = 0 → c ≠ 0 → 2 ≤ hammingNorm c := by decide
    intro c hc hc0
    exact hdec c (Matrix.mem_checkedBy_iff.mp hc) hc0
  · have h := hasSoundness_sysParityCheck rep3Redundancy
    simpa [rep3SysParityCheck] using h
  · rw [hasSoundness_iff]
    intro h
    let x : Fin 2 ⊕ Fin 1 → ZMod 2 := Sum.elim ![1, 0] ![0]
    have hx := h x
    have hx_notMem : x ∉ rep3SysParityCheck.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      decide
    have hdist_pos : 1 ≤
        TauCeti.hammingDistInf x
          (rep3SysParityCheck.checkedBy : Set (Fin 2 ⊕ Fin 1 → ZMod 2)) := by
      obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf x
        ⟨0, rep3SysParityCheck.checkedBy.zero_mem⟩
      rw [← hdist, Nat.succ_le_iff, hammingDist_pos]
      intro hxc; subst hxc; exact hx_notMem hc
    have hdist_le :
        TauCeti.hammingDistInf x
          (rep3SysParityCheck.checkedBy : Set (Fin 2 ⊕ Fin 1 → ZMod 2)) ≤
        hammingNorm (rep3SysParityCheck *ᵥ x) :=
      hammingDistInf_sysParityCheck_le rep3Redundancy x
    have hsyn : hammingNorm (rep3SysParityCheck *ᵥ x) = 1 := by decide
    have hdist1 :
        TauCeti.hammingDistInf x
          (rep3SysParityCheck.checkedBy : Set (Fin 2 ⊕ Fin 1 → ZMod 2)) = 1 := by
      omega
    rw [hdist1, hsyn] at hx
    norm_num at hx

/-! #### Corollary 4.2 (`\label{cor:transform}`, lines 412–415): Systematic Transformation -/

/-- **Corollary 4.2 (Classical code transformation, lines 412–413)**:
For every finite-length classical linear code `C : TauCeti.LinearCode (ZMod 2) ι`, there exist an
information set `s : Set ι` with `Fintype.card s = Module.finrank (ZMod 2) C` and a systematic
parity-check matrix `H' : Matrix ↥(sᶜ) ι (ZMod 2)` (of the form `[I | R]` up to the coordinate
partition `Equiv.Set.sumCompl s`) such that `H'.checkedBy = C` (preserving rate and minimum
distance) and `H'` has classical soundness
$\frac{|\iota|}{|\iota| - \dim C} = \frac{1}{1 - r} \ge 1$. -/
theorem cor_transform_classical [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) :
    ∃ (s : Set ι) (_ : Fintype s) (_ : Fintype ↥(sᶜ)) (_ : DecidableEq ↥(sᶜ))
      (R : Matrix ↥(sᶜ) s (ZMod 2)) (e : ι ≃ ↥(sᶜ) ⊕ s),
      Fintype.card s = Module.finrank (ZMod 2) C ∧
        (sysParityCheckPerm R e).checkedBy = C ∧
        HasSoundness (sysParityCheckPerm R e)
          ((Fintype.card ι : ℝ) / (Fintype.card ↥(sᶜ) : ℝ)) ∧
        HasSoundness (sysParityCheckPerm R e) 1 := by
  classical
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C
  let R : Matrix ↥(sᶜ) s (ZMod 2) :=
    -(hs.generatorMatrix.submatrix id (Subtype.val : ↥(sᶜ) → ι))ᵀ
  let e : ι ≃ ↥(sᶜ) ⊕ s := (Equiv.Set.sumCompl s).symm.trans (Equiv.sumComm s ↥(sᶜ))
  have hmat : sysParityCheckPerm R e = hs.parityCheckMatrix := by
    rw [hs.parityCheckMatrix_def]
    ext r i
    simp only [sysParityCheckPerm, sysParityCheck, Matrix.submatrix_apply, id_eq, e,
      Equiv.trans_apply]
    cases (Equiv.Set.sumCompl s).symm i <;> rfl
  refine ⟨s, inferInstance, inferInstance, inferInstance, R, e, ?_, ?_, ?_, ?_⟩
  · rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]
  · rw [hmat, hs.checkedBy_parityCheckMatrix]
  · exact hasSoundness_sysParityCheckPerm R e
  · exact hasSoundness_sysParityCheckPerm_one R e

private lemma generatedBy_eq_euclideanDual_checkedBy' [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) :
    H.generatedBy = H.checkedBy.euclideanDual := by
  have hcheck : H.checkedBy = H.generatedBy.euclideanDual := by
    ext x
    have hx := SetLike.ext_iff.mp (Matrix.checkedBy_eq_orthogonal_generatedBy H) x
    simpa [Submodule.mem_euclideanDual] using hx
  rw [hcheck, Submodule.euclideanDual_euclideanDual]

/-- Two parity-check matrices `H₁` and `H₂` satisfy the CSS orthogonality condition
`H₁ * H₂ᵀ = 0` whenever `H₁.checkedBy.euclideanDual ≤ H₂.checkedBy`. -/
theorem mul_transpose_eq_zero_of_euclideanDual_checkedBy_le [Finite ρ] [Fintype ι]
    {H₁ : Matrix ρ ι (ZMod 2)} {H₂ : Matrix κ ι (ZMod 2)}
    (h : H₁.checkedBy.euclideanDual ≤ H₂.checkedBy) :
    H₁ * H₂ᵀ = 0 := by
  cases nonempty_fintype ρ
  ext r₁ r₂
  have hrow : H₁.row r₁ ∈ H₂.checkedBy :=
    h (generatedBy_eq_euclideanDual_checkedBy' H₁ ▸ H₁.row_mem_generatedBy r₁)
  have hmul := congrFun (Matrix.mem_checkedBy_iff.mp hrow) r₂
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hmul

namespace CSSCode
variable {ρX ρZ ρX' ρZ' : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ρX'] [Fintype ρZ']
  [Fintype ι]

/-- For any CSS code `Q`, `Q.cX.euclideanDual ≤ Q.cZ`. -/
theorem euclideanDual_cX_le_cZ (Q : CSSCode ρX ρZ ι) :
    Q.cX.euclideanDual ≤ Q.cZ :=
  Q.cXDual_eq_euclideanDual_cX ▸ Q.cXDual_le_cZ

/-- If two CSS codes have the same classical component codes `cX` and `cZ`, they have the same
logical dimension and quantum distances `distX`, `distZ`, and `minDist`. -/
theorem params_eq_of_cX_eq_of_cZ_eq {Q' : CSSCode ρX' ρZ' ι} {Q : CSSCode ρX ρZ ι}
    (hcX : Q'.cX = Q.cX) (hcZ : Q'.cZ = Q.cZ) :
    Q'.cXDual = Q.cXDual ∧
      Q'.cZDual = Q.cZDual ∧
      Q'.logicalDim = Q.logicalDim ∧
      Q'.distX = Q.distX ∧
      Q'.distZ = Q.distZ ∧
      Q'.minDist = Q.minDist := by
  have hcXD : Q'.cXDual = Q.cXDual := by
    rw [Q'.cXDual_eq_euclideanDual_cX, Q.cXDual_eq_euclideanDual_cX, hcX]
  have hcZD : Q'.cZDual = Q.cZDual := by
    rw [Q'.cZDual_eq_euclideanDual_cZ, Q.cZDual_eq_euclideanDual_cZ, hcZ]
  have hdim : Q'.logicalDim = Q.logicalDim := by
    rw [Q'.logicalDim_def, Q.logicalDim_def, hcX, hcZ]
  have hdX : Q'.distX = Q.distX := by
    rw [Q'.distX_def, Q.distX_def, hcX, hcZD]
  have hdZ : Q'.distZ = Q.distZ := by
    rw [Q'.distZ_def, Q.distZ_def, hcZ, hcXD]
  have hmin : Q'.minDist = Q.minDist := by
    rw [Q'.minDist_def, Q.minDist_def, hdX, hdZ]
  exact ⟨hcXD, hcZD, hdim, hdX, hdZ, hmin⟩

end CSSCode

private lemma distExpectationX_eq_zero_of_card_eq_zero {ρX ρZ ι : Type*}
    [Fintype ρX] [Fintype ρZ] [Fintype ι]
    (Q : CSSCode ρX ρZ ι) (h0 : Fintype.card ρX = 0) (ψ : QubitSpace ι) :
    Q.distExpectationX ψ = 0 := by
  classical
  have hE : IsEmpty ρX := Fintype.card_eq_zero_iff.mp h0
  rw [Q.distExpectationX_eq]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hu : u ∈ Q.cX := by
    rw [CSSCode.cX_def, Matrix.mem_checkedBy_iff]
    exact funext fun r ↦ hE.elim r
  simp [TauCeti.hammingDistInf_eq_zero_of_mem hu]

private lemma distExpectationZ_eq_zero_of_card_eq_zero {ρX ρZ ι : Type*}
    [Fintype ρX] [Fintype ρZ] [Fintype ι]
    (Q : CSSCode ρX ρZ ι) (h0 : Fintype.card ρZ = 0) (ψ : QubitSpace ι) :
    Q.distExpectationZ ψ = 0 := by
  classical
  have hE : IsEmpty ρZ := Fintype.card_eq_zero_iff.mp h0
  rw [Q.distExpectationZ_eq]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hx : x ∈ Q.cZ := by
    rw [CSSCode.cZ_def, Matrix.mem_checkedBy_iff]
    exact funext fun r ↦ hE.elim r
  simp [TauCeti.hammingDistInf_eq_zero_of_mem hx]

private lemma hasOperatorSoundness_of_hasSoundness_or_empty {ρX ρZ ι : Type*}
    [Fintype ρX] [Fintype ρZ] [Fintype ι] {Q : CSSCode ρX ρZ ι} {rX rZ c : ℝ} (hc : 0 ≤ c)
    (hX : HasSoundness Q.hX rX) (hZ : HasSoundness Q.hZ rZ)
    (hcX : Fintype.card ρX = 0 ∨
      c * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) ≤ rX * (Fintype.card ρX : ℝ))
    (hcZ : Fintype.card ρZ = 0 ∨
      c * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) ≤ rZ * (Fintype.card ρZ : ℝ)) :
    Q.HasOperatorSoundness c := by
  rw [CSSCode.hasOperatorSoundness_iff]
  intro ψ
  have hstep := mul_le_mul_of_nonneg_left (Q.distExpectation_le_cssDistExpectation ψ)
    (mul_nonneg hc (Nat.cast_nonneg (Fintype.card ρX + Fintype.card ρZ)))
  have h1 : c * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectationX ψ ≤
      (Fintype.card ι : ℝ) * Q.checkExpectationX ψ := by
    rcases hcX with h0 | hle
    · rw [distExpectationX_eq_zero_of_card_eq_zero Q h0 ψ, mul_zero]
      have hX_nn : 0 ≤ Q.checkExpectationX ψ := by
        classical
        rw [Q.checkExpectationX_eq]
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
      exact mul_nonneg (Nat.cast_nonneg _) hX_nn
    · exact (mul_le_mul_of_nonneg_right hle (Q.distExpectationX_nonneg ψ)).trans
        (Q.distExpectationX_le_checkExpectationX hX ψ)
  have h2 : c * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectationZ ψ ≤
      (Fintype.card ι : ℝ) * Q.checkExpectationZ ψ := by
    rcases hcZ with h0 | hle
    · rw [distExpectationZ_eq_zero_of_card_eq_zero Q h0 ψ, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Q.checkExpectationZ_nonneg ψ)
    · exact (mul_le_mul_of_nonneg_right hle (Q.distExpectationZ_nonneg ψ)).trans
        (Q.distExpectationZ_le_checkExpectationZ hZ ψ)
  rw [CSSCode.cssDistExpectation_def] at hstep
  rw [CSSCode.totalCheckExpectation_def]
  linarith

private lemma card_add_card_le_of_sys {ρX κX ρZ κZ ι : Type*}
    [Fintype ρX] [DecidableEq ρX] [Fintype ρZ] [DecidableEq ρZ] [Fintype ι]
    {Q : CSSCode ρX ρZ ι}
    {RX : Matrix ρX κX (ZMod 2)} {eX : ι ≃ ρX ⊕ κX}
    {RZ : Matrix ρZ κZ (ZMod 2)} {eZ : ι ≃ ρZ ⊕ κZ}
    (hX : Q.hX = sysParityCheckPerm RX eX) (hZ : Q.hZ = sysParityCheckPerm RZ eZ) :
    Fintype.card ρX + Fintype.card ρZ ≤ Fintype.card ι := by
  obtain ⟨_⟩ := fintype_of_equiv_sum_right eX
  obtain ⟨_⟩ := fintype_of_equiv_sum_right eZ
  have hrankX : Fintype.card ρX = Q.hX.rank := by
    have h1 : Module.finrank (ZMod 2) Q.hX.checkedBy = Fintype.card κX := by
      rw [hX]; exact finrank_checkedBy_sysParityCheckPerm RX eX
    have h2 := Matrix.finrank_checkedBy Q.hX
    have h3 : Q.hX.rank ≤ Fintype.card ι := Matrix.rank_le_card_width Q.hX
    have h4 : Fintype.card ι = Fintype.card ρX + Fintype.card κX := by
      rw [Fintype.card_congr eX, Fintype.card_sum]
    omega
  have hrankZ : Fintype.card ρZ = Q.hZ.rank := by
    have h1 : Module.finrank (ZMod 2) Q.hZ.checkedBy = Fintype.card κZ := by
      rw [hZ]; exact finrank_checkedBy_sysParityCheckPerm RZ eZ
    have h2 := Matrix.finrank_checkedBy Q.hZ
    have h3 : Q.hZ.rank ≤ Fintype.card ι := Matrix.rank_le_card_width Q.hZ
    have h4 : Fintype.card ι = Fintype.card ρZ + Fintype.card κZ := by
      rw [Fintype.card_congr eZ, Fintype.card_sum]
    omega
  rw [hrankX, hrankZ]
  exact Q.rank_hX_add_rank_hZ_le_card

/-- **Corollary 4.2 (Quantum CSS code transformation, lines 413–415)**:
For every quantum CSS code `Q : CSSCode ρX ρZ ι`, transforming its classical component codes
`Q.cX` and `Q.cZ` into systematic form yields systematic parity-check matrices
`sysParityCheckPerm RX eX` and `sysParityCheckPerm RZ eZ` forming a CSS code `Q'` with the exact
same component codes, stabilizer codes, logical dimension, and quantum distances (`distX`, `distZ`,
`minDist`), componentwise classical soundness
$\min\left(\frac{|\iota|}{|s_X^c|}, \frac{|\iota|}{|s_Z^c|}\right) \ge 1$, and Definition 2.4
quantum operator soundness $\frac{|\iota|}{|s_X^c| + |s_Z^c|} \ge 1$. -/
theorem cor_transform_css {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]
    (Q : CSSCode ρX ρZ ι) :
    ∃ (sX sZ : Set ι) (_ : Fintype sX) (_ : Fintype ↥(sXᶜ)) (_ : DecidableEq ↥(sXᶜ))
      (_ : Fintype sZ) (_ : Fintype ↥(sZᶜ)) (_ : DecidableEq ↥(sZᶜ))
      (RX : Matrix ↥(sXᶜ) sX (ZMod 2)) (eX : ι ≃ ↥(sXᶜ) ⊕ sX)
      (RZ : Matrix ↥(sZᶜ) sZ (ZMod 2)) (eZ : ι ≃ ↥(sZᶜ) ⊕ sZ)
      (Q' : CSSCode ↥(sXᶜ) ↥(sZᶜ) ι),
      Q'.hX = sysParityCheckPerm RX eX ∧
        Q'.hZ = sysParityCheckPerm RZ eZ ∧
        Fintype.card sX = Module.finrank (ZMod 2) Q.cX ∧
        Fintype.card sZ = Module.finrank (ZMod 2) Q.cZ ∧
        Q'.cX = Q.cX ∧
        Q'.cZ = Q.cZ ∧
        Q'.logicalDim = Q.logicalDim ∧
        Q'.distX = Q.distX ∧
        Q'.distZ = Q.distZ ∧
        Q'.minDist = Q.minDist ∧
        Q'.HasSoundness
          (min ((Fintype.card ι : ℝ) / (Fintype.card ↥(sXᶜ) : ℝ))
            ((Fintype.card ι : ℝ) / (Fintype.card ↥(sZᶜ) : ℝ))) ∧
        Q'.HasSoundness 1 ∧
        Q'.HasOperatorSoundness
          ((Fintype.card ι : ℝ) / ((Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) : ℕ) : ℝ)) ∧
        Q'.HasOperatorSoundness 1 := by
  obtain ⟨sX, _, _, _, RX, eX, hcardX, hcX, hSX, hSX1⟩ := cor_transform_classical Q.cX
  obtain ⟨sZ, _, _, _, RZ, eZ, hcardZ, hcZ, hSZ, hSZ1⟩ := cor_transform_classical Q.cZ
  have hcomm : sysParityCheckPerm RX eX * (sysParityCheckPerm RZ eZ)ᵀ = 0 := by
    apply mul_transpose_eq_zero_of_euclideanDual_checkedBy_le
    rw [hcX, hcZ]
    exact Q.euclideanDual_cX_le_cZ
  let Q' : CSSCode ↥(sXᶜ) ↥(sZᶜ) ι := ⟨sysParityCheckPerm RX eX, sysParityCheckPerm RZ eZ, hcomm⟩
  have hQ'cX : Q'.cX = Q.cX := by rw [Q'.cX_def]; exact hcX
  have hQ'cZ : Q'.cZ = Q.cZ := by rw [Q'.cZ_def]; exact hcZ
  obtain ⟨-, -, hdim, hdX, hdZ, hmin⟩ := CSSCode.params_eq_of_cX_eq_of_cZ_eq hQ'cX hQ'cZ
  have hS : Q'.HasSoundness
      (min ((Fintype.card ι : ℝ) / (Fintype.card ↥(sXᶜ) : ℝ))
        ((Fintype.card ι : ℝ) / (Fintype.card ↥(sZᶜ) : ℝ))) := by
    rw [CSSCode.hasSoundness_iff]
    exact ⟨hSX.mono (min_le_left _ _), hSZ.mono (min_le_right _ _)⟩
  have hS1 : Q'.HasSoundness 1 := by
    rw [CSSCode.hasSoundness_iff]
    exact ⟨hSX1, hSZ1⟩
  have hOp : Q'.HasOperatorSoundness
      ((Fintype.card ι : ℝ) / ((Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) : ℕ) : ℝ)) := by
    refine hasOperatorSoundness_of_hasSoundness_or_empty (by positivity) hSX hSZ ?_ ?_
    · by_cases h0 : Fintype.card ↥(sXᶜ) = 0
      · exact Or.inl h0
      · right
        have h0' : (Fintype.card ↥(sXᶜ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hsum' : ((Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        rw [div_mul_cancel₀ _ hsum', div_mul_cancel₀ _ h0']
    · by_cases h0 : Fintype.card ↥(sZᶜ) = 0
      · exact Or.inl h0
      · right
        have h0' : (Fintype.card ↥(sZᶜ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hsum' : ((Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        rw [div_mul_cancel₀ _ hsum', div_mul_cancel₀ _ h0']
  have hOp1 : Q'.HasOperatorSoundness 1 := by
    by_cases hsum : Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) = 0
    · rw [CSSCode.hasOperatorSoundness_iff]
      intro ψ
      rw [hsum, Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Q'.totalCheckExpectation_nonneg ψ)
    · refine hOp.mono ?_
      have hcard : Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) ≤ Fintype.card ι :=
        card_add_card_le_of_sys (Q := Q') rfl rfl
      have hpos : (0 : ℝ) < ((Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsum)
      exact (one_le_div hpos).mpr (by exact_mod_cast hcard)
  exact ⟨sX, sZ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, RX, eX, RZ, eZ, Q', rfl, rfl, hcardX, hcardZ, hQ'cX, hQ'cZ, hdim, hdX, hdZ,
    hmin, hS, hS1, hOp, hOp1⟩

end SystematicForm

/-! ### Section 2: Testability of Check Products with Systematic Codes (Lemma 4.3) -/

section CheckProductTestability
variable {ρX κX ιX ρC ιC : Type*}

/-- **Lemma 4.3 (Unpermuted systematic check-product soundness, lines 422–498)**:
If `H : Matrix ρC ιC (ZMod 2)` has classical soundness `ρ ≥ 0`, then for any systematic
parity-check matrix `sysParityCheck R : Matrix ρX (ρX ⊕ κX) (ZMod 2)`, the check-product matrix
`checkProductMatrix (sysParityCheck R) H` has classical soundness
`ρ * ((Fintype.card (ρX ⊕ κX) : ℝ) / (Fintype.card ρX : ℝ))`. -/
theorem hasSoundness_checkProductMatrix_sysParityCheck
    [Fintype ρX] [DecidableEq ρX] [Fintype κX] [Fintype ρC] [Fintype ιC]
    (R : Matrix ρX κX (ZMod 2)) {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hH : HasSoundness H ρ) :
    HasSoundness (checkProductMatrix (sysParityCheck R) H)
      (ρ * ((Fintype.card (ρX ⊕ κX) : ℝ) / (Fintype.card ρX : ℝ))) := by
  rw [hasSoundness_iff] at hH ⊢
  intro M
  by_cases hρX : Fintype.card ρX = 0
  · rw [Fintype.card_prod, hρX, zero_mul, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · let y : ρX → ιC → ZMod 2 := fun r j ↦ (sysParityCheck R *ᵥ fun i ↦ M (i, j)) r
    have hy_apply (r : ρX) (j : ιC) :
        y r j = M (Sum.inl r, j) + (R *ᵥ fun k ↦ M (Sum.inr k, j)) r :=
      congrFun (sysParityCheck_mulVec R (fun i ↦ M (i, j))) r
    have h_ex (r : ρX) :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf (y r) ⟨0, H.checkedBy.zero_mem⟩
    let c : ρX → ιC → ZMod 2 := fun r ↦ Classical.choose (h_ex r)
    have hc_mem (r : ρX) : c r ∈ H.checkedBy := (Classical.choose_spec (h_ex r)).1
    have hc_dist (r : ρX) :
        hammingDist (y r) (c r) =
          TauCeti.hammingDistInf (y r) (H.checkedBy : Set (ιC → ZMod 2)) :=
      (Classical.choose_spec (h_ex r)).2
    let M' : (ρX ⊕ κX) × ιC → ZMod 2 := fun p ↦
      Sum.casesOn p.1
        (fun r ↦ M (Sum.inl r, p.2) + y r p.2 + c r p.2)
        (fun k ↦ M (Sum.inr k, p.2))
    have hM'_mem : M' ∈ checkProductCode (sysParityCheck R) H := by
      rw [mem_checkProductCode_iff_forall_row_left]
      intro r
      have hrow_eq : (fun j ↦ (sysParityCheck R *ᵥ fun i ↦ M' (i, j)) r) = c r := by
        ext j
        have h1 := congrFun (sysParityCheck_mulVec R (fun i ↦ M' (i, j))) r
        dsimp [M'] at h1 ⊢
        rw [h1, hy_apply r j]
        have halg : ∀ a b d : ZMod 2, a + (a + b) + d + b = d := by decide
        exact halg (M (Sum.inl r, j)) ((R *ᵥ fun k ↦ M (Sum.inr k, j)) r) (c r j)
      rw [hrow_eq]
      exact hc_mem r
    have hdist_eq : hammingDist M M' =
        ∑ r : ρX, TauCeti.hammingDistInf (y r) (H.checkedBy : Set (ιC → ZMod 2)) := by
      rw [hammingDist, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hR :
          (∑ k : κX, ∑ j : ιC, if M (Sum.inr k, j) ≠ M' (Sum.inr k, j) then 1 else 0) = 0 := by
        simp [M']
      rw [hR, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← hc_dist r, hammingDist, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpt : ∀ a b d : ZMod 2,
          (if a ≠ a + b + d then (1 : ℕ) else 0) = (if b ≠ d then 1 else 0) := by decide
      exact hpt (M (Sum.inl r, j)) (y r j) (c r j)
    have hsyn_eq : hammingNorm (checkProductMatrix (sysParityCheck R) H *ᵥ M) =
        ∑ r : ρX, hammingNorm (H *ᵥ y r) := by
      simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun rC _ ↦ ?_
      rw [checkProductMatrix_mulVec_apply]
    have hle_inf : (TauCeti.hammingDistInf M
        ((checkProductMatrix (sysParityCheck R) H).checkedBy :
          Set ((ρX ⊕ κX) × ιC → ZMod 2)) : ℝ) ≤
        ∑ r : ρX, (TauCeti.hammingDistInf (y r) (H.checkedBy : Set (ιC → ZMod 2)) : ℝ) := by
      rw [checkProductCode_def] at hM'_mem
      have h1 : TauCeti.hammingDistInf M
          ((checkProductMatrix (sysParityCheck R) H).checkedBy :
            Set ((ρX ⊕ κX) × ιC → ZMod 2)) ≤ hammingDist M M' :=
        TauCeti.hammingDistInf_le hM'_mem
      rw [hdist_eq] at h1
      exact_mod_cast h1
    have hsum_sound :
        ρ * (Fintype.card ρC : ℝ) *
          (TauCeti.hammingDistInf M
            ((checkProductMatrix (sysParityCheck R) H).checkedBy :
              Set ((ρX ⊕ κX) × ιC → ZMod 2)) : ℝ) ≤
        (Fintype.card ιC : ℝ) *
          (hammingNorm (checkProductMatrix (sysParityCheck R) H *ᵥ M) : ℝ) := by
      calc ρ * (Fintype.card ρC : ℝ) *
            (TauCeti.hammingDistInf M
              ((checkProductMatrix (sysParityCheck R) H).checkedBy :
                Set ((ρX ⊕ κX) × ιC → ZMod 2)) : ℝ)
          ≤ ρ * (Fintype.card ρC : ℝ) *
              ∑ r : ρX, (TauCeti.hammingDistInf (y r)
                (H.checkedBy : Set (ιC → ZMod 2)) : ℝ) :=
            mul_le_mul_of_nonneg_left hle_inf (by positivity)
        _ = ∑ r : ρX, ρ * (Fintype.card ρC : ℝ) *
              (TauCeti.hammingDistInf (y r) (H.checkedBy : Set (ιC → ZMod 2)) : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ r : ρX, (Fintype.card ιC : ℝ) * (hammingNorm (H *ᵥ y r) : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ hH (y r)
        _ = (Fintype.card ιC : ℝ) *
              (hammingNorm (checkProductMatrix (sysParityCheck R) H *ᵥ M) : ℝ) := by
            rw [← Finset.mul_sum, hsyn_eq, Nat.cast_sum]
    have hρX_ne : (Fintype.card ρX : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρX
    have hcard_lhs :
        ρ * ((Fintype.card (ρX ⊕ κX) : ℝ) / (Fintype.card ρX : ℝ)) *
          (Fintype.card (ρX × ρC) : ℝ) =
        (Fintype.card (ρX ⊕ κX) : ℝ) * (ρ * (Fintype.card ρC : ℝ)) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      field_simp [hρX_ne]
    rw [hcard_lhs, Fintype.card_prod, Nat.cast_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_sound (Nat.cast_nonneg (Fintype.card (ρX ⊕ κX)))
    linarith

private lemma checkProductMatrix_submatrix_left_mulVec {α : Type*}
    [Fintype α] [Fintype ιX] [Fintype ιC]
    (H₁ : Matrix ρX α (ZMod 2)) (e : ιX ≃ α) (H₂ : Matrix ρC ιC (ZMod 2))
    (M : ιX × ιC → ZMod 2) :
    checkProductMatrix (H₁.submatrix id e) H₂ *ᵥ M =
      checkProductMatrix H₁ H₂ *ᵥ (M ∘ (Equiv.prodCongr e (Equiv.refl ιC)).symm) := by
  let eP : ιX × ιC ≃ α × ιC := Equiv.prodCongr e (Equiv.refl ιC)
  ext ⟨r₁, r₂⟩
  simp only [Matrix.mulVec, dotProduct, checkProductMatrix_apply, Matrix.submatrix_apply, id_eq,
    Function.comp_apply]
  exact Fintype.sum_equiv eP
    (fun p ↦ H₁ r₁ (e p.1) * H₂ r₂ p.2 * M p)
    (fun q ↦ H₁ r₁ q.1 * H₂ r₂ q.2 * M (eP.symm q))
    fun p ↦ by rw [eP.symm_apply_apply]; rfl

private lemma mem_checkProductCode_submatrix_left_iff {α : Type*}
    [Fintype α] [Fintype ιX] [Fintype ιC]
    {H₁ : Matrix ρX α (ZMod 2)} {e : ιX ≃ α} {H₂ : Matrix ρC ιC (ZMod 2)}
    {M : ιX × ιC → ZMod 2} :
    M ∈ checkProductCode (H₁.submatrix id e) H₂ ↔
      M ∘ (Equiv.prodCongr e (Equiv.refl ιC)).symm ∈ checkProductCode H₁ H₂ := by
  rw [checkProductCode_def, checkProductCode_def, Matrix.mem_checkedBy_iff,
    Matrix.mem_checkedBy_iff, checkProductMatrix_submatrix_left_mulVec]

private lemma hammingDist_comp_prodCongr {α : Type*} [Fintype α] [Fintype ιX] [Fintype ιC]
    (e : ιX ≃ α) (M N : ιX × ιC → ZMod 2) :
    hammingDist (M ∘ (Equiv.prodCongr e (Equiv.refl ιC)).symm)
        (N ∘ (Equiv.prodCongr e (Equiv.refl ιC)).symm) =
      hammingDist M N := by
  let eP : ιX × ιC ≃ α × ιC := Equiv.prodCongr e (Equiv.refl ιC)
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv eP.symm
    (fun q ↦ if M (eP.symm q) ≠ N (eP.symm q) then 1 else 0)
    (fun p ↦ if M p ≠ N p then 1 else 0) fun q ↦ rfl

private lemma hammingDistInf_checkProductCode_submatrix_left {α : Type*}
    [Fintype α] [Fintype ιX] [Fintype ιC]
    (H₁ : Matrix ρX α (ZMod 2)) (e : ιX ≃ α) (H₂ : Matrix ρC ιC (ZMod 2))
    (M : ιX × ιC → ZMod 2) :
    TauCeti.hammingDistInf M
        (checkProductCode (H₁.submatrix id e) H₂ : Set (ιX × ιC → ZMod 2)) =
      TauCeti.hammingDistInf (M ∘ (Equiv.prodCongr e (Equiv.refl ιC)).symm)
        (checkProductCode H₁ H₂ : Set (α × ιC → ZMod 2)) := by
  let eP : ιX × ιC ≃ α × ιC := Equiv.prodCongr e (Equiv.refl ιC)
  apply le_antisymm
  · obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf (M ∘ eP.symm)
      ⟨0, (checkProductCode H₁ H₂).zero_mem⟩
    have hce : c ∘ eP ∈ checkProductCode (H₁.submatrix id e) H₂ := by
      rw [mem_checkProductCode_submatrix_left_iff]
      have hcomp : (c ∘ eP) ∘ eP.symm = c := funext fun q ↦ by simp
      rwa [hcomp]
    refine (TauCeti.hammingDistInf_le hce).trans ?_
    rw [← hdist, ← hammingDist_comp_prodCongr e M (c ∘ eP)]
    have hcomp : (c ∘ eP) ∘ eP.symm = c := funext fun q ↦ by simp
    rw [hcomp]
  · obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf M
      ⟨0, (checkProductCode (H₁.submatrix id e) H₂).zero_mem⟩
    have hce : c ∘ eP.symm ∈ checkProductCode H₁ H₂ :=
      mem_checkProductCode_submatrix_left_iff.mp hc
    refine (TauCeti.hammingDistInf_le hce).trans ?_
    rw [← hdist, hammingDist_comp_prodCongr e M c]

/-- Reindexing the columns of `H₁` along an equivalence `e : ιX ≃ α` preserves classical soundness
of `checkProductMatrix H₁ H₂`. -/
theorem hasSoundness_checkProductMatrix_submatrix_left {α : Type*}
    [Fintype ρX] [Fintype α] [Fintype ιX] [Fintype ρC] [Fintype ιC]
    {H₁ : Matrix ρX α (ZMod 2)} (e : ιX ≃ α) {H₂ : Matrix ρC ιC (ZMod 2)} {s : ℝ}
    (h : HasSoundness (checkProductMatrix H₁ H₂) s) :
    HasSoundness (checkProductMatrix (H₁.submatrix id e) H₂) s := by
  rw [hasSoundness_iff] at h ⊢
  intro M
  have hM := h (M ∘ (Equiv.prodCongr e (Equiv.refl ιC)).symm)
  rw [← checkProductCode_def, hammingDistInf_checkProductCode_submatrix_left,
    checkProductCode_def, checkProductMatrix_submatrix_left_mulVec,
    Fintype.card_congr (Equiv.prodCongr e (Equiv.refl ιC))]
  exact hM

/-- **Lemma 4.3 (Permuted systematic check-product soundness, lines 422–498)**:
If `H : Matrix ρC ιC (ZMod 2)` has classical soundness `ρ ≥ 0`, then for any permuted systematic
parity-check matrix `sysParityCheckPerm R e : Matrix ρX ιX (ZMod 2)` (`e : ιX ≃ ρX ⊕ κX`), the
check-product matrix `checkProductMatrix (sysParityCheckPerm R e) H` has classical soundness
`ρ * ((Fintype.card ιX : ℝ) / (Fintype.card ρX : ℝ))`. -/
theorem hasSoundness_checkProductMatrix_sysParityCheckPerm
    [Fintype ρX] [DecidableEq ρX] [Fintype ιX] [Fintype ρC] [Fintype ιC]
    (R : Matrix ρX κX (ZMod 2)) (e : ιX ≃ ρX ⊕ κX) {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hH : HasSoundness H ρ) :
    HasSoundness (checkProductMatrix (sysParityCheckPerm R e) H)
      (ρ * ((Fintype.card ιX : ℝ) / (Fintype.card ρX : ℝ))) := by
  obtain ⟨_⟩ := fintype_of_equiv_sum_right e
  rw [sysParityCheckPerm_def, Fintype.card_congr e]
  exact hasSoundness_checkProductMatrix_submatrix_left e
    (hasSoundness_checkProductMatrix_sysParityCheck R hρ hH)

/-- **Lemma 4.3 (Soundness at least `ρ`, line 432 and 507)**:
Since `|ρX| ≤ |ιX|`, `checkProductMatrix (sysParityCheckPerm R e) H` has classical soundness at
least `ρ`. -/
theorem hasSoundness_checkProductMatrix_sysParityCheckPerm_ge
    [Fintype ρX] [DecidableEq ρX] [Fintype ιX] [Fintype ρC] [Fintype ιC]
    (R : Matrix ρX κX (ZMod 2)) (e : ιX ≃ ρX ⊕ κX) {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hH : HasSoundness H ρ) :
    HasSoundness (checkProductMatrix (sysParityCheckPerm R e) H) ρ := by
  obtain ⟨_⟩ := fintype_of_equiv_sum_right e
  by_cases hρX : Fintype.card ρX = 0
  · rw [hasSoundness_iff]
    intro M
    rw [Fintype.card_prod, hρX, zero_mul, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · refine (hasSoundness_checkProductMatrix_sysParityCheckPerm R e hρ hH).mono ?_
    have hcard : Fintype.card ρX ≤ Fintype.card ιX := by
      rw [Fintype.card_congr e, Fintype.card_sum]
      exact Nat.le_add_right _ _
    have hρX_pos : (0 : ℝ) < (Fintype.card ρX : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hρX)
    have h1 : (1 : ℝ) ≤ (Fintype.card ιX : ℝ) / (Fintype.card ρX : ℝ) :=
      (one_le_div hρX_pos).mpr (by exact_mod_cast hcard)
    simpa using mul_le_mul_of_nonneg_left h1 hρ

/-- **Lemma 4.3 (Reciprocal-rate soundness when `|ρX| ≤ |κX|`)**:
When `Fintype.card ρX ≤ Fintype.card κX`, `checkProductMatrix (sysParityCheckPerm R e) H` has
classical soundness at least `ρ * ((Fintype.card ιX : ℝ) / (Fintype.card κX : ℝ))`. -/
theorem hasSoundness_checkProductMatrix_sysParityCheckPerm_inv_rate_of_le
    [Fintype ρX] [DecidableEq ρX] [Fintype κX] [Fintype ιX] [Fintype ρC] [Fintype ιC]
    (R : Matrix ρX κX (ZMod 2)) (e : ιX ≃ ρX ⊕ κX) {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hH : HasSoundness H ρ) (hle : Fintype.card ρX ≤ Fintype.card κX) :
    HasSoundness (checkProductMatrix (sysParityCheckPerm R e) H)
      (ρ * ((Fintype.card ιX : ℝ) / (Fintype.card κX : ℝ))) := by
  by_cases hρX : Fintype.card ρX = 0
  · rw [hasSoundness_iff]
    intro M
    rw [Fintype.card_prod, hρX, zero_mul, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · refine (hasSoundness_checkProductMatrix_sysParityCheckPerm R e hρ hH).mono ?_
    have hρX_pos : (0 : ℝ) < (Fintype.card ρX : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hρX)
    have hdiv : (Fintype.card ιX : ℝ) / (Fintype.card κX : ℝ) ≤
        (Fintype.card ιX : ℝ) / (Fintype.card ρX : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hρX_pos (by exact_mod_cast hle)
    exact mul_le_mul_of_nonneg_left hdiv hρ

/-- **Lemma 4.3 (`\label{lem:cpCLTC}`, `\CPTestability`, lines 422–498)**:
Suppose $C = \ker(H) \le \mathbb{F}_2^{\iota_C}$ is an LDPC classical LTC with soundness
$\rho \ge 0$ and locality $w$, and let $H_X = \mathrm{sysParityCheckPerm}\ R\ e$ be a permuted
systematic parity-check matrix of locality at most $w_X$. Then $C_X \star C$ checked by
`checkProductMatrix (sysParityCheckPerm R e) H` is an LDPC classical LTC with soundness at least
$\rho |\iota_X| / |\rho_X| \ge \rho$ and locality at most $w_X w$. -/
theorem lem_cpCLTC [Fintype ρX] [DecidableEq ρX] [Fintype ιX] [Fintype ρC] [Fintype ιC]
    {R : Matrix ρX κX (ZMod 2)} {e : ιX ≃ ρX ⊕ κX} {H : Matrix ρC ιC (ZMod 2)}
    {ρ : ℝ} {wX w : ℕ} (hρ : 0 ≤ ρ)
    (hHX : HasLocalityLe (sysParityCheckPerm R e) wX)
    (hH : IsLDPCClassicalLTC H ρ w) :
    IsLDPCClassicalLTC (checkProductMatrix (sysParityCheckPerm R e) H)
        (ρ * ((Fintype.card ιX : ℝ) / (Fintype.card ρX : ℝ))) (wX * w) ∧
      IsLDPCClassicalLTC (checkProductMatrix (sysParityCheckPerm R e) H) ρ (wX * w) := by
  rw [isLDPCClassicalLTC_iff] at hH
  have hloc : HasLocalityLe (checkProductMatrix (sysParityCheckPerm R e) H) (wX * w) :=
    hasLocalityLe_checkProductMatrix hHX hH.1
  refine ⟨?_, ?_⟩
  · rw [isLDPCClassicalLTC_iff]
    exact ⟨hloc, hasSoundness_checkProductMatrix_sysParityCheckPerm R e hρ hH.2⟩
  · rw [isLDPCClassicalLTC_iff]
    exact ⟨hloc, hasSoundness_checkProductMatrix_sysParityCheckPerm_ge R e hρ hH.2⟩

end CheckProductTestability

/-! ### Section 3: Quantum Check Product with a Classical LTC (Theorem 4.4 and Theorem 1.2) -/

section QuantumCheckProductLTC
variable {ρX κX ρZ κZ ιQ ρC ιC : Type*}

/-- Every parity-check matrix `M : Matrix ρX ιQ (ZMod 2)` has row weights at most
`Fintype.card ιQ`. -/
theorem hasRowWeightLe_card_col [Fintype ιQ] (M : Matrix ρX ιQ (ZMod 2)) :
    HasRowWeightLe M (Fintype.card ιQ) := by
  rw [hasRowWeightLe_iff]
  intro r
  rw [rowWeight_def]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Every parity-check matrix `M : Matrix ρX ιQ (ZMod 2)` has column weights at most
`Fintype.card ρX`. -/
theorem hasColWeightLe_card_row [Fintype ρX] (M : Matrix ρX ιQ (ZMod 2)) :
    HasColWeightLe M (Fintype.card ρX) := by
  rw [hasColWeightLe_iff]
  intro i
  rw [colWeight_def]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Any permuted systematic parity-check matrix `sysParityCheckPerm R e : Matrix ρX ιQ (ZMod 2)`
(`e : ιQ ≃ ρX ⊕ κX`) has locality at most `Fintype.card ιQ`. -/
theorem hasLocalityLe_sysParityCheckPerm_card [Fintype ρX] [DecidableEq ρX] [Fintype ιQ]
    (R : Matrix ρX κX (ZMod 2)) (e : ιQ ≃ ρX ⊕ κX) :
    HasLocalityLe (sysParityCheckPerm R e) (Fintype.card ιQ) := by
  obtain ⟨_⟩ := fintype_of_equiv_sum_right e
  have hcard : Fintype.card ρX ≤ Fintype.card ιQ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
    exact Nat.le_add_right _ _
  rw [hasLocalityLe_iff]
  exact ⟨hasRowWeightLe_card_col _, (hasColWeightLe_card_row _).mono hcard⟩

/-- If `Q : CSSCode ρX ρZ ιQ` has locality at most `wQ` and `H : Matrix ρC ιC (ZMod 2)` has locality
at most `wC`, then `Q.checkProduct H` has locality at most `wQ * wC`. -/
theorem CSSCode.hasLocalityLe_checkProduct
    [Fintype ρX] [Fintype ρZ] [Fintype ιQ] [Fintype ρC] [Fintype ιC]
    {Q : CSSCode ρX ρZ ιQ} {H : Matrix ρC ιC (ZMod 2)} {wQ wC : ℕ}
    (hQ : Q.HasLocalityLe wQ) (hH : Papers.arxiv_2209_11405.HasLocalityLe H wC) :
    (Q.checkProduct H).HasLocalityLe (wQ * wC) := by
  rw [CSSCode.hasLocalityLe_iff] at hQ ⊢
  rw [CSSCode.hX_checkProduct, CSSCode.hZ_checkProduct]
  exact ⟨hasLocalityLe_checkProductMatrix hQ.1 hH, hasLocalityLe_checkProductMatrix hQ.2 hH⟩

/-- **Theorem 4.4 (Check product of a systematic CSS code and an LDPC CLTC, lines 503–512 and
Appendix B lines 1020–1031)**:
Given a systematic quantum CSS code `Qbar : CSSCode ρX ρZ ιQ` with
`Qbar.hX = sysParityCheckPerm RX eX` and `Qbar.hZ = sysParityCheckPerm RZ eZ` (of localities `wX`
and `wZ`), and a classical LDPC LTC `H : Matrix ρC ιC (ZMod 2)` with `IsLDPCClassicalLTC H ρ wC`
(`0 ≤ ρ`), the check product `Qbar.checkProduct H` satisfies:
1. componentwise soundness $\rho \cdot \min(|\iota_Q| / |\rho_X|, |\iota_Q| / |\rho_Z|) \ge \rho$,
2. Definition 2.4 quantum operator soundness
   $\rho \cdot \frac{|\iota_Q|}{|\rho_X| + |\rho_Z|} \ge \rho$,
3. exact minimum distance $\min(d(C), \min(d(C_X), d(C_Z)))$ when component dimensions are
   positive,
4. locality at most $\max(w_X, w_Z) w_C$ and at most $|\iota_Q| w_C$, and
5. logical dimension $|\iota_Q| |\iota_C| - (|\iota_Q| - k_Q)(|\iota_C| - k_C)$. -/
theorem thm_cp2QLTC_sys
    [Fintype ρX] [DecidableEq ρX] [Fintype ρZ] [DecidableEq ρZ]
    [Fintype ιQ] [Fintype ρC] [Fintype ιC]
    {Qbar : CSSCode ρX ρZ ιQ}
    {RX : Matrix ρX κX (ZMod 2)} {eX : ιQ ≃ ρX ⊕ κX}
    {RZ : Matrix ρZ κZ (ZMod 2)} {eZ : ιQ ≃ ρZ ⊕ κZ}
    (hX : Qbar.hX = sysParityCheckPerm RX eX)
    (hZ : Qbar.hZ = sysParityCheckPerm RZ eZ)
    {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ} {wX wZ wC : ℕ}
    (hρ : 0 ≤ ρ)
    (hlocX : HasLocalityLe Qbar.hX wX)
    (hlocZ : HasLocalityLe Qbar.hZ wZ)
    (hH : IsLDPCClassicalLTC H ρ wC)
    (hkX : 0 < Module.finrank (ZMod 2) Qbar.cX)
    (hkZ : 0 < Module.finrank (ZMod 2) Qbar.cZ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (Qbar.checkProduct H).HasSoundness
        (ρ * min ((Fintype.card ιQ : ℝ) / (Fintype.card ρX : ℝ))
          ((Fintype.card ιQ : ℝ) / (Fintype.card ρZ : ℝ))) ∧
      (Qbar.checkProduct H).HasSoundness ρ ∧
      (Qbar.checkProduct H).HasOperatorSoundness
        (ρ * ((Fintype.card ιQ : ℝ) / ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ))) ∧
      (Qbar.checkProduct H).HasOperatorSoundness ρ ∧
      (Qbar.checkProduct H).minDist =
        min (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist
          (min (Qbar.cX : Set (ιQ → ZMod 2)).hammingMinDist
            (Qbar.cZ : Set (ιQ → ZMod 2)).hammingMinDist) ∧
      (Qbar.checkProduct H).HasLocalityLe (max wX wZ * wC) ∧
      (Qbar.checkProduct H).HasLocalityLe (Fintype.card ιQ * wC) ∧
      (Qbar.checkProduct H).logicalDim =
        Fintype.card ιQ * Fintype.card ιC -
          (Fintype.card ιQ - Qbar.logicalDim) *
            (Fintype.card ιC - Module.finrank (ZMod 2) H.checkedBy) := by
  have hH_loc : HasLocalityLe H wC := (isLDPCClassicalLTC_iff.mp hH).1
  have hH_sound : HasSoundness H ρ := (isLDPCClassicalLTC_iff.mp hH).2
  have hSX : HasSoundness (Qbar.checkProduct H).hX
      (ρ * ((Fintype.card ιQ : ℝ) / (Fintype.card ρX : ℝ))) := by
    rw [CSSCode.hX_checkProduct, hX]
    exact hasSoundness_checkProductMatrix_sysParityCheckPerm RX eX hρ hH_sound
  have hSZ : HasSoundness (Qbar.checkProduct H).hZ
      (ρ * ((Fintype.card ιQ : ℝ) / (Fintype.card ρZ : ℝ))) := by
    rw [CSSCode.hZ_checkProduct, hZ]
    exact hasSoundness_checkProductMatrix_sysParityCheckPerm RZ eZ hρ hH_sound
  have hSX_ge : HasSoundness (Qbar.checkProduct H).hX ρ := by
    rw [CSSCode.hX_checkProduct, hX]
    exact hasSoundness_checkProductMatrix_sysParityCheckPerm_ge RX eX hρ hH_sound
  have hSZ_ge : HasSoundness (Qbar.checkProduct H).hZ ρ := by
    rw [CSSCode.hZ_checkProduct, hZ]
    exact hasSoundness_checkProductMatrix_sysParityCheckPerm_ge RZ eZ hρ hH_sound
  have hS_min : (Qbar.checkProduct H).HasSoundness
      (ρ * min ((Fintype.card ιQ : ℝ) / (Fintype.card ρX : ℝ))
        ((Fintype.card ιQ : ℝ) / (Fintype.card ρZ : ℝ))) := by
    rw [CSSCode.hasSoundness_iff]
    exact ⟨hSX.mono (mul_le_mul_of_nonneg_left (min_le_left _ _) hρ),
      hSZ.mono (mul_le_mul_of_nonneg_left (min_le_right _ _) hρ)⟩
  have hS_ρ : (Qbar.checkProduct H).HasSoundness ρ := by
    rw [CSSCode.hasSoundness_iff]
    exact ⟨hSX_ge, hSZ_ge⟩
  have hOp : (Qbar.checkProduct H).HasOperatorSoundness
      (ρ * ((Fintype.card ιQ : ℝ) / ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ))) := by
    refine hasOperatorSoundness_of_hasSoundness_or_empty (by positivity) hSX hSZ ?_ ?_
    · by_cases h0 : Fintype.card (ρX × ρC) = 0
      · exact Or.inl h0
      · right
        have hρX0 : Fintype.card ρX ≠ 0 := by
          rw [Fintype.card_prod] at h0; exact left_ne_zero_of_mul h0
        have hρX' : (Fintype.card ρX : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρX0
        have hsum' : ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        simp only [Fintype.card_prod, Nat.cast_add, Nat.cast_mul] at hsum' ⊢
        field_simp [hρX', hsum']
        ring_nf; rfl
    · by_cases h0 : Fintype.card (ρZ × ρC) = 0
      · exact Or.inl h0
      · right
        have hρZ0 : Fintype.card ρZ ≠ 0 := by
          rw [Fintype.card_prod] at h0; exact left_ne_zero_of_mul h0
        have hρZ' : (Fintype.card ρZ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρZ0
        have hsum' : ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        simp only [Fintype.card_prod, Nat.cast_add, Nat.cast_mul] at hsum' ⊢
        field_simp [hρZ', hsum']
        ring_nf; rfl
  have hOp_ρ : (Qbar.checkProduct H).HasOperatorSoundness ρ := by
    by_cases hsum : Fintype.card ρX + Fintype.card ρZ = 0
    · rw [CSSCode.hasOperatorSoundness_iff]
      intro ψ
      have h0 : Fintype.card (ρX × ρC) + Fintype.card (ρZ × ρC) = 0 := by
        rw [Fintype.card_prod, Fintype.card_prod, ← add_mul, hsum, zero_mul]
      rw [h0, Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) ((Qbar.checkProduct H).totalCheckExpectation_nonneg ψ)
    · refine hOp.mono ?_
      have hcard : Fintype.card ρX + Fintype.card ρZ ≤ Fintype.card ιQ :=
        card_add_card_le_of_sys hX hZ
      have hpos : (0 : ℝ) < ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsum)
      have h1 : (1 : ℝ) ≤ (Fintype.card ιQ : ℝ) / ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) :=
        (one_le_div hpos).mpr (by exact_mod_cast hcard)
      simpa using mul_le_mul_of_nonneg_left h1 hρ
  have hQ_loc_max : Qbar.HasLocalityLe (max wX wZ) := by
    rw [CSSCode.hasLocalityLe_iff]
    exact ⟨hlocX.mono (le_max_left _ _), hlocZ.mono (le_max_right _ _)⟩
  have hQ_loc_card : Qbar.HasLocalityLe (Fintype.card ιQ) := by
    rw [CSSCode.hasLocalityLe_iff, hX, hZ]
    exact ⟨hasLocalityLe_sysParityCheckPerm_card RX eX,
      hasLocalityLe_sysParityCheckPerm_card RZ eZ⟩
  exact ⟨hS_min, hS_ρ, hOp, hOp_ρ, Qbar.minDist_checkProduct hkX hkZ hk,
    Qbar.hasLocalityLe_checkProduct hQ_loc_max hH_loc,
    Qbar.hasLocalityLe_checkProduct hQ_loc_card hH_loc,
    Qbar.logicalDim_checkProduct H⟩

/-- **Theorem 4.4 (`\label{thm:cp2QLTC}`, `\CPQLTC`, lines 503–512 and 1020–1031)**:
Given any quantum CSS code `Q : CSSCode ρX ρZ ιQ` and any classical LDPC LTC
`H : Matrix ρC ιC (ZMod 2)` with `IsLDPCClassicalLTC H ρ wC` (`0 ≤ ρ`), reducing `Q` to systematic
form `Qbar : CSSCode ↥(sXᶜ) ↥(sZᶜ) ιQ` via Corollary 4.2 exposes systematic parity-check
matrices `sysParityCheckPerm RX eX` and `sysParityCheckPerm RZ eZ` with
`|s_X| = \dim Q.cX`, `|s_Z| = \dim Q.cZ`, `|s_X^c| = |\iota_Q| - \dim Q.cX`, and
`|s_Z^c| = |\iota_Q| - \dim Q.cZ`, preserves `cX`, `cZ`, `logicalDim`, and `minDist`, and gives
`Qbar.checkProduct H`:
1. componentwise classical soundness
   $\rho \cdot \min\left(\frac{|\iota_Q|}{|s_X^c|}, \frac{|\iota_Q|}{|s_Z^c|}\right) \ge \rho$,
2. Definition 2.4 LDPC QLTC parameters with operator soundness
   $\rho \cdot \frac{|\iota_Q|}{|s_X^c| + |s_Z^c|} \ge \rho$ and locality $|\iota_Q| w_C$,
3. exact minimum distance $\min(d(C), \min(d(C_X), d(C_Z)))$,
4. locality bounded by $|\iota_Q| w_C$, and
5. logical dimension $|\iota_Q| |\iota_C| - (|\iota_Q| - k_Q)(|\iota_C| - k_C)$. -/
theorem thm_cp2QLTC
    [Fintype ρX] [Fintype ρZ] [Fintype ιQ] [Fintype ρC] [Fintype ιC]
    (Q : CSSCode ρX ρZ ιQ) {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ} {wC : ℕ}
    (hρ : 0 ≤ ρ) (hH : IsLDPCClassicalLTC H ρ wC)
    (hkX : 0 < Module.finrank (ZMod 2) Q.cX)
    (hkZ : 0 < Module.finrank (ZMod 2) Q.cZ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    ∃ (sX sZ : Set ιQ) (_ : Fintype sX) (_ : Fintype ↥(sXᶜ)) (_ : DecidableEq ↥(sXᶜ))
      (_ : Fintype sZ) (_ : Fintype ↥(sZᶜ)) (_ : DecidableEq ↥(sZᶜ))
      (RX : Matrix ↥(sXᶜ) sX (ZMod 2)) (eX : ιQ ≃ ↥(sXᶜ) ⊕ sX)
      (RZ : Matrix ↥(sZᶜ) sZ (ZMod 2)) (eZ : ιQ ≃ ↥(sZᶜ) ⊕ sZ)
      (Qbar : CSSCode ↥(sXᶜ) ↥(sZᶜ) ιQ),
      Qbar.hX = sysParityCheckPerm RX eX ∧
        Qbar.hZ = sysParityCheckPerm RZ eZ ∧
        Fintype.card sX = Module.finrank (ZMod 2) Q.cX ∧
        Fintype.card sZ = Module.finrank (ZMod 2) Q.cZ ∧
        Fintype.card ↥(sXᶜ) = Fintype.card ιQ - Module.finrank (ZMod 2) Q.cX ∧
        Fintype.card ↥(sZᶜ) = Fintype.card ιQ - Module.finrank (ZMod 2) Q.cZ ∧
        Qbar.cX = Q.cX ∧
        Qbar.cZ = Q.cZ ∧
        Qbar.logicalDim = Q.logicalDim ∧
        Qbar.minDist = Q.minDist ∧
        (Qbar.checkProduct H).HasSoundness
          (ρ * min ((Fintype.card ιQ : ℝ) / (Fintype.card ↥(sXᶜ) : ℝ))
            ((Fintype.card ιQ : ℝ) / (Fintype.card ↥(sZᶜ) : ℝ))) ∧
        (Qbar.checkProduct H).HasSoundness ρ ∧
        (Qbar.checkProduct H).IsLDPCQLTC
          (ρ * ((Fintype.card ιQ : ℝ) / ((Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) : ℕ) : ℝ)))
          (Fintype.card ιQ * wC) ∧
        (Qbar.checkProduct H).IsLDPCQLTC ρ (Fintype.card ιQ * wC) ∧
        (Qbar.checkProduct H).minDist =
          min (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist
            (min (Q.cX : Set (ιQ → ZMod 2)).hammingMinDist
              (Q.cZ : Set (ιQ → ZMod 2)).hammingMinDist) ∧
        (Qbar.checkProduct H).HasLocalityLe (Fintype.card ιQ * wC) ∧
        (Qbar.checkProduct H).logicalDim =
          Fintype.card ιQ * Fintype.card ιC -
            (Fintype.card ιQ - Q.logicalDim) *
              (Fintype.card ιC - Module.finrank (ZMod 2) H.checkedBy) := by
  obtain ⟨sX, sZ, _, _, _, _, _, _, RX, eX, RZ, eZ, Qbar,
    hhX, hhZ, hcardX, hcardZ, hcX, hcZ, hdimQ, -, -, hminQ, -, -, -, -⟩ := cor_transform_css Q
  have hcardXc : Fintype.card ↥(sXᶜ) = Fintype.card ιQ - Module.finrank (ZMod 2) Q.cX := by
    have hsum : Fintype.card ιQ = Fintype.card ↥(sXᶜ) + Fintype.card sX := by
      rw [Fintype.card_congr eX, Fintype.card_sum]
    omega
  have hcardZc : Fintype.card ↥(sZᶜ) = Fintype.card ιQ - Module.finrank (ZMod 2) Q.cZ := by
    have hsum : Fintype.card ιQ = Fintype.card ↥(sZᶜ) + Fintype.card sZ := by
      rw [Fintype.card_congr eZ, Fintype.card_sum]
    omega
  have hlocX : HasLocalityLe Qbar.hX (Fintype.card ιQ) :=
    hhX ▸ hasLocalityLe_sysParityCheckPerm_card RX eX
  have hlocZ : HasLocalityLe Qbar.hZ (Fintype.card ιQ) :=
    hhZ ▸ hasLocalityLe_sysParityCheckPerm_card RZ eZ
  have hkX' : 0 < Module.finrank (ZMod 2) Qbar.cX := hcX.symm ▸ hkX
  have hkZ' : 0 < Module.finrank (ZMod 2) Qbar.cZ := hcZ.symm ▸ hkZ
  obtain ⟨hS_min, hS_ρ, hOp, hOp_ρ, hdist, -, hloc, hdim⟩ :=
    thm_cp2QLTC_sys hhX hhZ hρ hlocX hlocZ hH hkX' hkZ' hk
  rw [hcX, hcZ] at hdist
  rw [hdimQ] at hdim
  have hQLTC_op : (Qbar.checkProduct H).IsLDPCQLTC
      (ρ * ((Fintype.card ιQ : ℝ) / ((Fintype.card ↥(sXᶜ) + Fintype.card ↥(sZᶜ) : ℕ) : ℝ)))
      (Fintype.card ιQ * wC) := by
    rw [CSSCode.isLDPCQLTC_iff]
    exact ⟨hloc, hOp⟩
  have hQLTC_ρ : (Qbar.checkProduct H).IsLDPCQLTC ρ (Fintype.card ιQ * wC) := by
    rw [CSSCode.isLDPCQLTC_iff]
    exact ⟨hloc, hOp_ρ⟩
  exact ⟨sX, sZ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, RX, eX, RZ, eZ, Qbar, hhX, hhZ, hcardX, hcardZ, hcardXc, hcardZc, hcX, hcZ,
    hdimQ, hminQ, hS_min, hS_ρ, hQLTC_op, hQLTC_ρ, hdist, hloc, hdim⟩

/-! #### Theorem 1.2 (`\label{thm:scale}`, lines 150–152 and 536–544): Scalable QLTCs -/

/-- From any stacked parity-check matrix `W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)`
satisfying `IsGoodRandomCSSMatrix d W` (`1 ≤ m`) and any classical LDPC LTC
`H : Matrix ρC ιC (ZMod 2)` with `IsLDPCClassicalLTC H ρ w` (`0 ≤ ρ`,
`0 < Module.finrank (ZMod 2) H.checkedBy`), the systematic CSS code `Qbar` constructed from
`randomCodeC W` and `randomDualCodeD W` has check product `Qbar.checkProduct H` on
`4 * m * Fintype.card ιC` qubits with:
- logical dimension `2 * m * (Fintype.card ιC + Module.finrank (ZMod 2) H.checkedBy)`,
- two-sided minimum distance between `min d d₁` and `min (4 * m) d₁`,
- locality at most `(4 * m) * w`,
- componentwise classical soundness `4 * ρ`, and
- Definition 2.4 LDPC QLTC parameters `(2 * ρ, (4 * m) * w)` (with true operator soundness
  `2 * ρ`). -/
theorem exists_sysCSSCode_checkProduct_of_isGoodRandomCSSMatrix
    [Fintype ρC] [Fintype ιC] {m d : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)}
    (hW : IsGoodRandomCSSMatrix d W)
    {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ} {w : ℕ}
    (hρ : 0 ≤ ρ) (hH : IsLDPCClassicalLTC H ρ w)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    ∃ (sX sZ : Set (Fin (4 * m)))
      (_ : Fintype sX) (_ : Fintype ↥(sXᶜ)) (_ : DecidableEq ↥(sXᶜ))
      (_ : Fintype sZ) (_ : Fintype ↥(sZᶜ)) (_ : DecidableEq ↥(sZᶜ))
      (Qbar : CSSCode ↥(sXᶜ) ↥(sZᶜ) (Fin (4 * m))),
      Fintype.card (Fin (4 * m) × ιC) = 4 * m * Fintype.card ιC ∧
        Qbar.logicalDim = 2 * m ∧
        (Qbar.checkProduct H).logicalDim =
          2 * m * (Fintype.card ιC + Module.finrank (ZMod 2) H.checkedBy) ∧
        min d (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist ≤
          (Qbar.checkProduct H).minDist ∧
        (Qbar.checkProduct H).minDist ≤
          min (4 * m) (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist ∧
        (Qbar.checkProduct H).HasLocalityLe ((4 * m) * w) ∧
        (Qbar.checkProduct H).HasSoundness (4 * ρ) ∧
        (Qbar.checkProduct H).IsLDPCQLTC (2 * ρ) ((4 * m) * w) ∧
        (Qbar.checkProduct H).HasOperatorSoundness (2 * ρ) := by
  obtain ⟨sX, _, _, _, RX, eX, hcardX, hcX, -, -⟩ := cor_transform_classical (randomCodeC W)
  obtain ⟨sZ, _, _, _, RZ, eZ, hcardZ, hcZ, -, -⟩ := cor_transform_classical (randomDualCodeD W)
  have hW_li : LinearIndependent (ZMod 2) W.row :=
    ((isGoodRandomCSSMatrix_def d W).mp hW).1
  have hcomm : sysParityCheckPerm RX eX * (sysParityCheckPerm RZ eZ)ᵀ = 0 := by
    apply mul_transpose_eq_zero_of_euclideanDual_checkedBy_le
    rw [hcX, hcZ]
    exact euclideanDual_randomCodeC_le_randomDualCodeD W
  let Qbar : CSSCode ↥(sXᶜ) ↥(sZᶜ) (Fin (4 * m)) :=
    ⟨sysParityCheckPerm RX eX, sysParityCheckPerm RZ eZ, hcomm⟩
  have hQ_cX : Qbar.cX = randomCodeC W := by rw [Qbar.cX_def]; exact hcX
  have hQ_cZ : Qbar.cZ = randomDualCodeD W := by rw [Qbar.cZ_def]; exact hcZ
  have hdim_cX : Module.finrank (ZMod 2) Qbar.cX = 3 * m := by
    rw [hQ_cX, finrank_randomCodeC_fin hW_li]
  have hdim_cZ : Module.finrank (ZMod 2) Qbar.cZ = 3 * m := by
    rw [hQ_cZ, finrank_randomDualCodeD_fin hW_li]
  have hcard_sXc : Fintype.card ↥(sXᶜ) = m := by
    have hsum : Fintype.card (Fin (4 * m)) = Fintype.card ↥(sXᶜ) + Fintype.card sX := by
      rw [Fintype.card_congr eX, Fintype.card_sum]
    rw [Fintype.card_fin, hcardX, finrank_randomCodeC_fin hW_li] at hsum
    omega
  have hcard_sZc : Fintype.card ↥(sZᶜ) = m := by
    have hsum : Fintype.card (Fin (4 * m)) = Fintype.card ↥(sZᶜ) + Fintype.card sZ := by
      rw [Fintype.card_congr eZ, Fintype.card_sum]
    rw [Fintype.card_fin, hcardZ, finrank_randomDualCodeD_fin hW_li] at hsum
    omega
  have hQ_dim : Qbar.logicalDim = 2 * m := by
    rw [Qbar.logicalDim_def, hdim_cX, hdim_cZ, Fintype.card_fin]
    omega
  have hCP_dim : (Qbar.checkProduct H).logicalDim =
      2 * m * (Fintype.card ιC + Module.finrank (ZMod 2) H.checkedBy) := by
    have hk_le : Module.finrank (ZMod 2) H.checkedBy ≤ Fintype.card ιC :=
      (Submodule.finrank_le H.checkedBy).trans_eq (Module.finrank_fintype_fun_eq_card (ZMod 2))
    rw [Qbar.logicalDim_checkProduct H, Fintype.card_fin, hQ_dim]
    have hsub : 4 * m - 2 * m = 2 * m := by omega
    rw [hsub, show 4 * m * Fintype.card ιC = 2 * m * (2 * Fintype.card ιC) by ring,
      ← Nat.mul_sub]
    congr 1; omega
  have hkX : 0 < Module.finrank (ZMod 2) Qbar.cX := by omega
  have hkZ : 0 < Module.finrank (ZMod 2) Qbar.cZ := by omega
  have hd_cX : d ≤ (Qbar.cX : Set (Fin (4 * m) → ZMod 2)).hammingMinDist := by
    rw [hQ_cX]
    refine hW.le_hammingMinDist_randomCodeC ?_
    rw [Fintype.card_fin, Fintype.card_fin]; omega
  have hd_cZ : d ≤ (Qbar.cZ : Set (Fin (4 * m) → ZMod 2)).hammingMinDist := by
    rw [hQ_cZ]
    refine hW.le_hammingMinDist_randomDualCodeD ?_
    rw [Fintype.card_fin, Fintype.card_fin]; omega
  have hCP_dist :
      min d (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist ≤
        (Qbar.checkProduct H).minDist := by
    rw [Qbar.minDist_checkProduct hkX hkZ hk]
    omega
  have hCP_dist_le :
      (Qbar.checkProduct H).minDist ≤
        min (4 * m) (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist := by
    have hcX_ne_bot : Qbar.cX ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hkX; omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcX_ne_bot
    have hd_le_card : (Qbar.cX : Set (Fin (4 * m) → ZMod 2)).hammingMinDist ≤ 4 * m :=
      (Set.hammingMinDist_le_hammingNorm Qbar.cX.zero_mem hx hx0).trans
        (((Finset.card_filter_le _ _).trans_eq Finset.card_univ).trans_eq (Fintype.card_fin _))
    rw [Qbar.minDist_checkProduct hkX hkZ hk]
    omega
  have hH_loc : HasLocalityLe H w := (isLDPCClassicalLTC_iff.mp hH).1
  have hH_sound : HasSoundness H ρ := (isLDPCClassicalLTC_iff.mp hH).2
  have hlocX := hasLocalityLe_sysParityCheckPerm_card RX eX
  have hlocZ := hasLocalityLe_sysParityCheckPerm_card RZ eZ
  rw [Fintype.card_fin] at hlocX hlocZ
  have hQ_loc : Qbar.HasLocalityLe (4 * m) := by
    rw [CSSCode.hasLocalityLe_iff]
    exact ⟨hlocX, hlocZ⟩
  have hCP_loc : (Qbar.checkProduct H).HasLocalityLe ((4 * m) * w) :=
    Qbar.hasLocalityLe_checkProduct hQ_loc hH_loc
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratioX : ρ * ((Fintype.card (Fin (4 * m)) : ℝ) / (Fintype.card ↥(sXᶜ) : ℝ)) = 4 * ρ := by
    rw [Fintype.card_fin, hcard_sXc, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_ne]
  have hratioZ : ρ * ((Fintype.card (Fin (4 * m)) : ℝ) / (Fintype.card ↥(sZᶜ) : ℝ)) = 4 * ρ := by
    rw [Fintype.card_fin, hcard_sZc, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_ne]
  have hCP_sound : (Qbar.checkProduct H).HasSoundness (4 * ρ) := by
    rw [CSSCode.hasSoundness_iff]
    refine ⟨?_, ?_⟩
    · rw [CSSCode.hX_checkProduct, ← hratioX]
      exact hasSoundness_checkProductMatrix_sysParityCheckPerm RX eX hρ hH_sound
    · rw [CSSCode.hZ_checkProduct, ← hratioZ]
      exact hasSoundness_checkProductMatrix_sysParityCheckPerm RZ eZ hρ hH_sound
  have hcard_checks :
      Fintype.card (↥(sXᶜ) × ρC) = Fintype.card (↥(sZᶜ) × ρC) := by
    rw [Fintype.card_prod, Fintype.card_prod, hcard_sXc, hcard_sZc]
  have hCP_op : (Qbar.checkProduct H).HasOperatorSoundness (2 * ρ) := by
    have hhalf :=
      (Qbar.checkProduct H).hasOperatorSoundness_half_of_hasSoundness hcard_checks hCP_sound
    have h42 : (4 * ρ) / 2 = 2 * ρ := by ring
    rwa [h42] at hhalf
  have hCP_QLTC : (Qbar.checkProduct H).IsLDPCQLTC (2 * ρ) ((4 * m) * w) := by
    rw [CSSCode.isLDPCQLTC_iff]
    exact ⟨hCP_loc, hCP_op⟩
  have hcard_qubits : Fintype.card (Fin (4 * m) × ιC) = 4 * m * Fintype.card ιC := by
    rw [Fintype.card_prod, Fintype.card_fin]
  exact ⟨sX, sZ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Qbar, hcard_qubits, hQ_dim, hCP_dim, hCP_dist, hCP_dist_le, hCP_loc, hCP_sound,
    hCP_QLTC, hCP_op⟩

/-- **Theorem 1.2 (`\label{thm:scale}`, lines 150–152 and 536–544, finite-sample form)**:
Given a classical `[n₁, k₁, d₁]` LDPC LTC `H : Matrix ρC ιC (ZMod 2)` with
`IsLDPCClassicalLTC H ρ w` (`0 ≤ ρ`, `0 < k₁`), for any block parameter `m ≥ 1` and distance
threshold `d ≥ 1` satisfying the random CSS existence condition
`2 * V_2(4 * m, d - 1) ≤ 2 ^ m` of Lemma 4.5 (`exists_isGoodRandomCSSMatrix`), there exists a
systematic quantum CSS code `Qbar` on `n₂ = 4 * m` qubits whose check product `Qbar.checkProduct H`
on `n₁ n₂ = (4 * m) * |ιC|` physical qubits has:
- logical dimension `2 * m * (|ιC| + k₁) = (1 + r) n₁ n₂ / 2`,
- two-sided minimum distance between `min d d₁` and `min (4 * m) d₁`,
- locality at most `(4 * m) * w = n₂ * w`,
- componentwise classical soundness `4 * ρ`, and
- Definition 2.4 LDPC QLTC parameters `(2 * ρ, (4 * m) * w)` (with true operator soundness
  `2 * ρ`). -/
theorem thm_scale [Fintype ρC] [Fintype ιC]
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hvol : 2 * TauCeti.hammingBallVolume 2 (4 * m) (d - 1) ≤ 2 ^ m)
    {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ} {w : ℕ}
    (hρ : 0 ≤ ρ) (hH : IsLDPCClassicalLTC H ρ w)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    ∃ (sX sZ : Set (Fin (4 * m)))
      (_ : Fintype sX) (_ : Fintype ↥(sXᶜ)) (_ : DecidableEq ↥(sXᶜ))
      (_ : Fintype sZ) (_ : Fintype ↥(sZᶜ)) (_ : DecidableEq ↥(sZᶜ))
      (Qbar : CSSCode ↥(sXᶜ) ↥(sZᶜ) (Fin (4 * m))),
      Fintype.card (Fin (4 * m) × ιC) = 4 * m * Fintype.card ιC ∧
        Qbar.logicalDim = 2 * m ∧
        (Qbar.checkProduct H).logicalDim =
          2 * m * (Fintype.card ιC + Module.finrank (ZMod 2) H.checkedBy) ∧
        min d (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist ≤
          (Qbar.checkProduct H).minDist ∧
        (Qbar.checkProduct H).minDist ≤
          min (4 * m) (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist ∧
        (Qbar.checkProduct H).HasLocalityLe ((4 * m) * w) ∧
        (Qbar.checkProduct H).HasSoundness (4 * ρ) ∧
        (Qbar.checkProduct H).IsLDPCQLTC (2 * ρ) ((4 * m) * w) ∧
        (Qbar.checkProduct H).HasOperatorSoundness (2 * ρ) := by
  obtain ⟨W, hW⟩ := exists_isGoodRandomCSSMatrix hd hvol
  exact exists_sysCSSCode_checkProduct_of_isGoodRandomCSSMatrix hm hW hρ hH hk

/-- **Theorem 1.2 (`\label{thm:scale}`, lines 150–152 and 536–544, asymptotic linear-distance
form)**:
For any relative distance parameter `δ ∈ [0, 1 / 2]` with binary entropy
`Real.binEntropy δ / Real.log 2 < 1 / 4` (which exists with `δ > 0` by
`exists_pos_delta_qaryEntropyBase_lt_quarter`), for all sufficiently large `m` (`n₂ = 4 * m`) and
any classical `[n₁, k₁, d₁]` LDPC LTC `H : Matrix ρC ιC (ZMod 2)` with `IsLDPCClassicalLTC H ρ w`
(`0 ≤ ρ`, `0 < k₁`), there exists a systematic quantum CSS code `Qbar` on `4 * m` qubits whose check
product `Qbar.checkProduct H` has `4 * m * |ιC|` physical qubits, logical dimension
`2 * m * (|ιC| + k₁)`, minimum distance between `min (⌊δ * (4 * m)⌋₊ + 1) d₁` and `min (4 * m) d₁`,
locality at most `(4 * m) * w`, componentwise classical soundness `4 * ρ`, and Definition 2.4 LDPC
QLTC parameters `(2 * ρ, (4 * m) * w)` (with true operator soundness `2 * ρ`). -/
theorem thm_scale_asymptotic [Fintype ρC] [Fintype ιC]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hH_ent : Real.binEntropy δ / Real.log 2 < 1 / 4)
    {H : Matrix ρC ιC (ZMod 2)} {ρ : ℝ} {w : ℕ}
    (hρ : 0 ≤ ρ) (hH : IsLDPCClassicalLTC H ρ w)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ (sX sZ : Set (Fin (4 * m)))
        (_ : Fintype sX) (_ : Fintype ↥(sXᶜ)) (_ : DecidableEq ↥(sXᶜ))
        (_ : Fintype sZ) (_ : Fintype ↥(sZᶜ)) (_ : DecidableEq ↥(sZᶜ))
        (Qbar : CSSCode ↥(sXᶜ) ↥(sZᶜ) (Fin (4 * m))),
        Fintype.card (Fin (4 * m) × ιC) = 4 * m * Fintype.card ιC ∧
          Qbar.logicalDim = 2 * m ∧
          (Qbar.checkProduct H).logicalDim =
            2 * m * (Fintype.card ιC + Module.finrank (ZMod 2) H.checkedBy) ∧
          min (⌊δ * (4 * m : ℝ)⌋₊ + 1) (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist ≤
            (Qbar.checkProduct H).minDist ∧
          (Qbar.checkProduct H).minDist ≤
            min (4 * m) (H.checkedBy : Set (ιC → ZMod 2)).hammingMinDist ∧
          (Qbar.checkProduct H).HasLocalityLe ((4 * m) * w) ∧
          (Qbar.checkProduct H).HasSoundness (4 * ρ) ∧
          (Qbar.checkProduct H).IsLDPCQLTC (2 * ρ) ((4 * m) * w) ∧
          (Qbar.checkProduct H).HasOperatorSoundness (2 * ρ) := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_exists_isGoodRandomCSSMatrix hδ0 hδ1 hH_ent] with m hm ⟨W, hW, _⟩
  exact exists_sysCSSCode_checkProduct_of_isGoodRandomCSSMatrix hm hW hρ hH hk

end QuantumCheckProductLTC

end Papers.arxiv_2209_11405
