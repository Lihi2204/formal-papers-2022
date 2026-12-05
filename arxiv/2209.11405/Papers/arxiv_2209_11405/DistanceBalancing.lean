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
public import Papers.arxiv_2209_11405.GaugeFixing

/-!
# Gauge Fixing, Star-Graph Distance Balancing, and Theorem 1.3

This module formalizes Section 5.1 (*Modifying Stabilizer and Logical Operators*), Section 5.3
(*Preserving Soundness*), and Theorem 1.3 of Andrew Cross, Zhiyang He,
Anand Natarajan, Mario Szegedy, and Guanyu Zhu, *Quantum Locally Testable Code with Constant
Soundness* (`arXiv:2209.11405v3`), under standard Lean axioms (see
`Papers.arxiv_2209_11405.LineDistanceBalancing` for Section 5.2 line-graph distance balancing,
Lemmas 5.1–5.2, and Corollary 5.3):

1. **Gauge-fixed duplicated CSS code (Section 5.1, lines 550–571)**:
   `idDupParityCheck` ($H_Z = [I_n, I_n]$), `gaugeFixedCSSCode`
   ($Q' = \mathrm{CSS}([H, H], [I_n, I_n])$), logical dimension $k = \dim(\ker H)$, unbalanced
   distances $d_z = d(\ker H)$ (`distX`) and $d_x = 2$ (`distZ`), classical soundness $2$ of
   $H_Z = [I_n, I_n]$, and componentwise QLTC soundness $\min(2\rho, 2)$ (equal to $2\rho$ when
   $\rho \le 1$) and locality $\max(2w, 2)$.
2. **Star-graph distance balancing and preserving soundness (Section 5.3, Lemma 5.4
   `\label{lem:newpara}`, Lemma 5.5 `\label{lem:newsound}`, Table 3 `\label{tab:values}`, and
   Theorem 1.3 `\label{thm:newdistbala}`)**:
   - General star-graph parameter, star-hub fraction, two-sided $\Theta(\ell)$ hub-weight, and
     constant-average-locality bounds (`lem_newpara`), plus $X$-operator soundness $1 / 3$ via the
     bitwise counting inequality of Table 3 (`\label{tab:values}`, lines 801–828), completing
     Lemma 5.5 (`lem_newsound`) with Definition 2.4 operator soundness.
   - Full Theorem 1.3 (`thm_newdistbala`) package including `minDist` and Definition 2.4
     `CSSCode.HasOperatorSoundness`, the physical-qubit-count witness
     `errata_thm_newdistbala_qubit_count`, and the non-degenerate intended-domain witness on
     `rep2ParityCheck`.

## Main declarations
* `Papers.arxiv_2209_11405.idDupParityCheck`,
  `Papers.arxiv_2209_11405.hasSoundness_idDupParityCheck`,
  `Papers.arxiv_2209_11405.gaugeFixedCSSCode`,
  `Papers.arxiv_2209_11405.logicalDim_gaugeFixedCSSCode`,
  `Papers.arxiv_2209_11405.distX_gaugeFixedCSSCode`,
  `Papers.arxiv_2209_11405.distZ_gaugeFixedCSSCode`,
  `Papers.arxiv_2209_11405.hasSoundness_gaugeFixedCSSCode`,
  `Papers.arxiv_2209_11405.hasOperatorSoundness_min_div`.
* `Papers.arxiv_2209_11405.starGaugeCorrection`,
  `Papers.arxiv_2209_11405.card_qubits_distBalanced_gaugeFixed`,
  `Papers.arxiv_2209_11405.card_starHub_checksX`,
  `Papers.arxiv_2209_11405.card_starHub_qubits_le`,
  `Papers.arxiv_2209_11405.lem_newpara`,
  `Papers.arxiv_2209_11405.hasSoundness_hZ_starDistBalancedCSS_gaugeFixed`,
  `Papers.arxiv_2209_11405.hasSoundness_starDistBalancedCSS_gaugeFixed`,
  `Papers.arxiv_2209_11405.lem_newsound`,
  `Papers.arxiv_2209_11405.thm_newdistbala`,
  `Papers.arxiv_2209_11405.errata_thm_newdistbala_qubit_count`,
  `Papers.arxiv_2209_11405.starDistBalancedCSS_gaugeFixed_rep2ParityCheck_witness`.

## Source correspondence
* `main.tex`:
  * Section 5.1 (lines 550–571): `idDupParityCheck`, `gaugeFixedCSSCode`,
    `logicalDim_gaugeFixedCSSCode`, `distX_gaugeFixedCSSCode`, `distZ_gaugeFixedCSSCode`,
    `hasSoundness_gaugeFixedCSSCode`.
  * Lemma 5.4 (`\label{lem:newpara}`, lines 653–709), Lemma 5.5 (`\label{lem:newsound}`,
    lines 713–828), Table 3 (`\label{tab:values}`, lines 801–815), & Theorem 1.3
    (`\label{thm:newdistbala}`, lines 171–173): `lem_newpara`, `lem_newsound`,
    `hasSoundness_hZ_starDistBalancedCSS_gaugeFixed`,
    `hasSoundness_starDistBalancedCSS_gaugeFixed`, `thm_newdistbala`.

## Formalization Notes
* **Theorem 1.3 (`\label{thm:newdistbala}`, `main.tex:172`, `arXiv:2209.11405v3`)**: The summary
  statement writes the number of physical qubits of the distance-balanced quantum code as
  $N = n\ell + m(\ell - 1)$, omitting the factor of $2$ on $n\ell$ from the $2n$-qubit gauge-fixed
  base code $Q = \mathrm{CSS}([H, H], [I_n, I_n])$, whereas Lemma 5.4 (`main.tex:654`) and Lemma 5.5
  (`main.tex:727,826`) state and use the exact physical qubit count $N = 2n\ell + m(\ell - 1)$. See
  `errata_thm_newdistbala_qubit_count` and `Papers/arxiv_2209_11405/README.md`.
-/

public section
noncomputable section
open Finset Function Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2209_11405

/-! ### Section 1: Gauge-Fixed Duplicated CSS Code (Section 5.1, lines 550–571) -/

section GaugeFixedCode
variable {ρ ι : Type*}

/-- The duplicated identity parity-check matrix
$H_Z = [I_\iota, I_\iota] \in \mathbb{F}_2^{\iota \times (\iota \oplus \iota)}$. -/
def idDupParityCheck [DecidableEq ι] : Matrix ι (ι ⊕ ι) (ZMod 2) :=
  dupParityCheck (1 : Matrix ι ι (ZMod 2))

/-- Definitional expansion of `idDupParityCheck`. -/
theorem idDupParityCheck_def [DecidableEq ι] :
    (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)) =
      dupParityCheck (1 : Matrix ι ι (ZMod 2)) := by rfl

/-- Syndrome formula for `idDupParityCheck`: $[I, I](a, b) = a + b$. -/
theorem idDupParityCheck_mulVec [Fintype ι] [DecidableEq ι] (z : ι ⊕ ι → ZMod 2) :
    idDupParityCheck *ᵥ z = (z ∘ Sum.inl) + (z ∘ Sum.inr) := by
  rw [idDupParityCheck_def, dupParityCheck_mulVec, Matrix.one_mulVec]; rfl

/-- Membership in `idDupParityCheck.checkedBy` holds if and only if the left and right halves of
`z` are equal: $z = (v, v)$. -/
theorem mem_checkedBy_idDupParityCheck_iff [Fintype ι] [DecidableEq ι] {z : ι ⊕ ι → ZMod 2} :
    z ∈ (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)).checkedBy ↔
      z ∘ Sum.inl = z ∘ Sum.inr := by
  rw [Matrix.mem_checkedBy_iff, idDupParityCheck_mulVec]
  refine ⟨fun h ↦ funext fun i ↦ CharTwo.add_eq_zero.mp (congrFun h i),
    fun h ↦ funext fun i ↦ ?_⟩
  have hi := congrFun h i
  dsimp at hi ⊢
  rw [hi, CharTwo.add_self_eq_zero]

/-- Vector-matrix multiplication by `idDupParityCheck`: $v^T [I, I] = (v, v)$. -/
theorem vecMul_idDupParityCheck [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    v ᵥ* (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)) = Sum.elim v v := by
  rw [idDupParityCheck_def, dupParityCheck_def]
  ext (i | i) <;> simp

/-- The row space `idDupParityCheck.generatedBy` equals the kernel `idDupParityCheck.checkedBy`
(both are the diagonal subspace $\{(v, v) : v \in \mathbb{F}_2^\iota\}$). -/
theorem generatedBy_idDupParityCheck [Fintype ι] [DecidableEq ι] :
    (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)).generatedBy =
      (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)).checkedBy := by
  ext z
  rw [Matrix.mem_generatedBy_iff, mem_checkedBy_idDupParityCheck_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun h ↦ ⟨z ∘ Sum.inl, ?_⟩⟩
  · subst hv; rw [vecMul_idDupParityCheck]; rfl
  · rw [vecMul_idDupParityCheck]
    ext (i | i)
    · rfl
    · exact (congrFun h i)

/-- The code `idDupParityCheck.checkedBy` has dimension `Fintype.card ι`. -/
theorem finrank_checkedBy_idDupParityCheck [Fintype ι] [DecidableEq ι] :
    Module.finrank (ZMod 2) (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)).checkedBy =
      Fintype.card ι := by
  have h1 : (1 : Matrix ι ι (ZMod 2)).checkedBy = ⊥ := by
    ext x; simp [Matrix.mem_checkedBy_iff]
  rw [idDupParityCheck_def, ← dupCode_def, finrank_dupCode, h1, finrank_bot, add_zero]

/-- Point-to-code distance from `z : ι ⊕ ι → ZMod 2` to `idDupParityCheck.checkedBy` equals the
syndrome weight `hammingNorm (idDupParityCheck *ᵥ z) = hammingDist (z ∘ Sum.inl) (z ∘ Sum.inr)`. -/
theorem hammingDistInf_checkedBy_idDupParityCheck [Fintype ι] [DecidableEq ι]
    (z : ι ⊕ ι → ZMod 2) :
    TauCeti.hammingDistInf z
      ((idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)).checkedBy : Set (ι ⊕ ι → ZMod 2)) =
      hammingNorm (idDupParityCheck *ᵥ z) := by
  have h0 : ((1 : Matrix ι ι (ZMod 2)).checkedBy : Set (ι → ZMod 2)) = {0} := by
    ext x; simp [Matrix.mem_checkedBy_iff]
  rw [idDupParityCheck_mulVec, idDupParityCheck_def, ← dupCode_def, hammingDistInf_dupCode, h0]
  obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf
    (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) ⟨0, Set.mem_singleton 0⟩
  rw [Set.mem_singleton_iff] at hc
  subst hc
  rw [← hdist, hammingDist_zero_right]; rfl

/-- The parity-check matrix `idDupParityCheck = [I, I]` has classical soundness `2`. -/
theorem hasSoundness_idDupParityCheck [Fintype ι] [DecidableEq ι] :
    HasSoundness (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)) 2 := by
  rw [hasSoundness_iff]
  intro z
  rw [hammingDistInf_checkedBy_idDupParityCheck, Fintype.card_sum]
  push_cast
  linarith

/-- Every row of `idDupParityCheck = [I, I]` has Hamming weight `2`. -/
theorem rowWeight_idDupParityCheck [Fintype ι] [DecidableEq ι] (i : ι) :
    rowWeight (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)) i = 2 := by
  rw [idDupParityCheck_def, rowWeight_dupParityCheck, rowWeight_def]
  have hrow : (1 : Matrix ι ι (ZMod 2)).row i = Pi.single i 1 :=
    funext fun j ↦ by simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hrow, hammingNorm_single_one]

/-- Every column of `idDupParityCheck = [I, I]` has Hamming weight `1`. -/
theorem colWeight_idDupParityCheck [Fintype ι] [DecidableEq ι] (p : ι ⊕ ι) :
    colWeight (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)) p = 1 := by
  rw [idDupParityCheck_def, colWeight_dupParityCheck, colWeight_def]
  have hcol : (1 : Matrix ι ι (ZMod 2)).col (Sum.elim id id p) = Pi.single (Sum.elim id id p) 1 :=
    funext fun j ↦ by simp [Matrix.one_apply, Pi.single_apply]
  rw [hcol, hammingNorm_single_one]

/-- `idDupParityCheck = [I, I]` has locality at most `2`. -/
theorem hasLocalityLe_idDupParityCheck [Fintype ι] [DecidableEq ι] :
    HasLocalityLe (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)) 2 := by
  rw [hasLocalityLe_iff, hasRowWeightLe_iff, hasColWeightLe_iff]
  exact ⟨fun i ↦ (rowWeight_idDupParityCheck i).le,
    fun p ↦ by rw [colWeight_idDupParityCheck]; omega⟩

/-- Orthogonality of `dupParityCheck H = [H, H]` and `idDupParityCheck = [I, I]`:
$[H, H][I, I]^T = H + H = 0$ over $\mathbb{F}_2$. -/
@[simp] theorem dupParityCheck_mul_transpose_idDupParityCheck [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) :
    dupParityCheck H * (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2))ᵀ = 0 := by
  rw [idDupParityCheck_def, dupParityCheck_def, dupParityCheck_def]
  ext r i
  simp [Matrix.mul_apply, Fintype.sum_sum_type, CharTwo.add_self_eq_zero]

/-- The gauge-fixed duplicated CSS quantum code
$Q' = \mathrm{CSS}([H, H], [I_\iota, I_\iota])$ on $2n = |\iota \oplus \iota|$ physical qubits. -/
def gaugeFixedCSSCode [Fintype ρ] [Fintype ι] [DecidableEq ι] (H : Matrix ρ ι (ZMod 2)) :
    CSSCode ρ ι (ι ⊕ ι) :=
  ⟨dupParityCheck H, idDupParityCheck, dupParityCheck_mul_transpose_idDupParityCheck H⟩

/-- The `X`-check matrix of `gaugeFixedCSSCode H` is `dupParityCheck H`. -/
@[simp] theorem gaugeFixedCSSCode_hX [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) :
    (gaugeFixedCSSCode H).hX = dupParityCheck H := by rfl

/-- The `Z`-check matrix of `gaugeFixedCSSCode H` is `idDupParityCheck`. -/
@[simp] theorem gaugeFixedCSSCode_hZ [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) :
    (gaugeFixedCSSCode H).hZ = idDupParityCheck := by rfl

/-- The `X`-code `(gaugeFixedCSSCode H).cX` is `dupCode H`. -/
@[simp] theorem cX_gaugeFixedCSSCode [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) :
    (gaugeFixedCSSCode H).cX = dupCode H := by
  rw [CSSCode.cX_def, dupCode_def]; rfl

/-- The `Z`-code `(gaugeFixedCSSCode H).cZ` is `idDupParityCheck.checkedBy`. -/
@[simp] theorem cZ_gaugeFixedCSSCode [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) :
    (gaugeFixedCSSCode H).cZ = idDupParityCheck.checkedBy := by
  rw [CSSCode.cZ_def]; rfl

/-- Logical dimension of `gaugeFixedCSSCode H`:
`(gaugeFixedCSSCode H).logicalDim = Module.finrank (ZMod 2) H.checkedBy`. -/
theorem logicalDim_gaugeFixedCSSCode [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) :
    (gaugeFixedCSSCode H).logicalDim = Module.finrank (ZMod 2) H.checkedBy := by
  rw [CSSCode.logicalDim_def, cX_gaugeFixedCSSCode, cZ_gaugeFixedCSSCode, finrank_dupCode,
    finrank_checkedBy_idDupParityCheck, Fintype.card_sum]
  omega

/-- $Z$-logical distance `distX` of `gaugeFixedCSSCode H`: when
`0 < Module.finrank (ZMod 2) H.checkedBy`,
`(gaugeFixedCSSCode H).distX = (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist`. -/
theorem distX_gaugeFixedCSSCode [Fintype ρ] [Fintype ι] [DecidableEq ι]
    {H : Matrix ρ ι (ZMod 2)} (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (gaugeFixedCSSCode H).distX = (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist := by
  have hne : H.checkedBy.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hSub : H.checkedBy = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hSub, finrank_bot] at hk; omega
  apply le_antisymm
  · obtain ⟨c, hc_mem, hc0, hnorm⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := H.checkedBy.toAddSubgroup) hne
    have hc : c ∈ H.checkedBy := hc_mem
    let z : ι ⊕ ι → ZMod 2 := Sum.elim c 0
    have hz_cX : z ∈ (gaugeFixedCSSCode H).cX := by
      rw [cX_gaugeFixedCSSCode, mem_dupCode_iff]
      simpa [z] using hc
    have hz_not_cZDual : z ∉ (gaugeFixedCSSCode H).cZDual := by
      rw [CSSCode.cZDual_def, gaugeFixedCSSCode, generatedBy_idDupParityCheck,
        mem_checkedBy_idDupParityCheck_iff]
      intro hEq
      exact hc0 hEq
    rw [CSSCode.distX_def]
    refine (cosetMinWeight_le hz_cX hz_not_cZDual).trans_eq ?_
    rw [hammingNorm_sumElim, hammingNorm_zero, add_zero, hnorm]
    rfl
  · have hpos : 0 < (gaugeFixedCSSCode H).logicalDim := by
      rw [logicalDim_gaugeFixedCSSCode]; exact hk
    have hne_diff :
        (((gaugeFixedCSSCode H).cX : Set (ι ⊕ ι → ZMod 2)) \
          ((gaugeFixedCSSCode H).cZDual : Set (ι ⊕ ι → ZMod 2))).Nonempty :=
      Set.nonempty_of_ssubset ((gaugeFixedCSSCode H).cZDual_lt_cX_iff_logicalDim_pos.mpr hpos)
    obtain ⟨z, ⟨hz_cX, hz_not_cZDual⟩, hnorm⟩ := Nat.sInf_mem (hne_diff.image hammingNorm)
    rw [CSSCode.distX_def, cosetMinWeight_def, ← hnorm]
    let u : ι → ZMod 2 := fun i ↦ z (Sum.inl i) + z (Sum.inr i)
    have hz_dup : z ∈ dupCode H := by
      have : z ∈ (gaugeFixedCSSCode H).cX := hz_cX
      rwa [cX_gaugeFixedCSSCode] at this
    have hu_mem : u ∈ H.checkedBy := mem_dupCode_iff.mp hz_dup
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hz_not_cZDual
      change z ∈ (gaugeFixedCSSCode H).cZDual
      rw [CSSCode.cZDual_def, gaugeFixedCSSCode, generatedBy_idDupParityCheck,
        mem_checkedBy_idDupParityCheck_iff]
      exact funext fun i ↦ CharTwo.add_eq_zero.mp (congrFun hu0 i)
    have hle1 : (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm u :=
      Set.hammingMinDist_le_hammingNorm H.checkedBy.zero_mem hu_mem hu_ne
    have hle2 : hammingNorm u ≤ hammingNorm z := by
      rw [hammingNorm_sum]
      simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib, Function.comp_apply, u]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpt : ∀ a b : ZMod 2,
          (if a + b ≠ 0 then 1 else 0) ≤ (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
        decide
      exact hpt (z (Sum.inl i)) (z (Sum.inr i))
    exact hle1.trans hle2

/-- $X$-logical distance `distZ` of `gaugeFixedCSSCode H`: when
`0 < Module.finrank (ZMod 2) H.checkedBy`, `(gaugeFixedCSSCode H).distZ = 2`. -/
theorem distZ_gaugeFixedCSSCode [Fintype ρ] [Fintype ι] [DecidableEq ι]
    {H : Matrix ρ ι (ZMod 2)} (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (gaugeFixedCSSCode H).distZ = 2 := by
  obtain ⟨i, hi_notMem⟩ := exists_dupPairIndicator_notMem_generatedBy hk
  apply le_antisymm
  · have hi_cZ : dupPairIndicator i ∈ (gaugeFixedCSSCode H).cZ := by
      rw [cZ_gaugeFixedCSSCode, idDupParityCheck_def, ← dupCode_def]
      exact dupPairIndicator_mem_dupCode (1 : Matrix ι ι (ZMod 2)) i
    have hi_not_cXDual : dupPairIndicator i ∉ (gaugeFixedCSSCode H).cXDual := by
      rw [CSSCode.cXDual_def]; exact hi_notMem
    rw [CSSCode.distZ_def]
    refine (cosetMinWeight_le hi_cZ hi_not_cXDual).trans_eq ?_
    exact hammingNorm_dupPairIndicator i
  · have hpos : 0 < (gaugeFixedCSSCode H).logicalDim := by
      rw [logicalDim_gaugeFixedCSSCode]; exact hk
    have hne_diff :
        (((gaugeFixedCSSCode H).cZ : Set (ι ⊕ ι → ZMod 2)) \
          ((gaugeFixedCSSCode H).cXDual : Set (ι ⊕ ι → ZMod 2))).Nonempty :=
      Set.nonempty_of_ssubset ((gaugeFixedCSSCode H).cXDual_lt_cZ_iff_logicalDim_pos.mpr hpos)
    obtain ⟨z, ⟨hz_cZ, hz_not_cXDual⟩, hnorm⟩ := Nat.sInf_mem (hne_diff.image hammingNorm)
    rw [CSSCode.distZ_def, cosetMinWeight_def, ← hnorm]
    have hz_id : z ∈ (idDupParityCheck : Matrix ι (ι ⊕ ι) (ZMod 2)).checkedBy := by
      have : z ∈ (gaugeFixedCSSCode H).cZ := hz_cZ
      rwa [cZ_gaugeFixedCSSCode] at this
    have hz_eq : z ∘ Sum.inl = z ∘ Sum.inr := mem_checkedBy_idDupParityCheck_iff.mp hz_id
    have hz_ne : z ∘ Sum.inl ≠ 0 := by
      intro h0
      apply hz_not_cXDual
      have hz0 : z = 0 := by
        ext (j | j)
        · exact congrFun h0 j
        · exact (congrFun hz_eq j).symm.trans (congrFun h0 j)
      rw [hz0]
      exact (gaugeFixedCSSCode H).cXDual.zero_mem
    have hpos_inl : 1 ≤ hammingNorm (z ∘ Sum.inl) := hammingNorm_pos_iff.mpr hz_ne
    rw [hammingNorm_sum, ← hz_eq]
    omega

/-- If `H` has classical soundness `r`, then `gaugeFixedCSSCode H` has componentwise soundness
`min (2 * r) 2` (and soundness `2 * r` when `r ≤ 1`). -/
theorem hasSoundness_gaugeFixedCSSCode [Fintype ρ] [Fintype ι] [DecidableEq ι]
    {H : Matrix ρ ι (ZMod 2)} {r : ℝ} (h : HasSoundness H r) :
    (gaugeFixedCSSCode H).HasSoundness (min (2 * r) 2) := by
  rw [CSSCode.hasSoundness_iff]
  exact ⟨(hasSoundness_dupParityCheck h).mono (min_le_left _ _),
    hasSoundness_idDupParityCheck.mono (min_le_right _ _)⟩

end GaugeFixedCode

/-- Total-check Definition 2.4 operator soundness deduced from separate classical soundness bounds
`rX` on `Q.hX` and `rZ` on `Q.hZ`:
`min (rX * |ρX|) (rZ * |ρZ|) / (|ρX| + |ρZ|)`. -/
theorem hasOperatorSoundness_min_div {ρX ρZ ιQ : Type*}
    [Fintype ρX] [Fintype ρZ] [Fintype ιQ]
    {Q : CSSCode ρX ρZ ιQ} {rX rZ : ℝ}
    (hX : HasSoundness Q.hX rX) (hZ : HasSoundness Q.hZ rZ) :
    Q.HasOperatorSoundness
      (min (rX * (Fintype.card ρX : ℝ)) (rZ * (Fintype.card ρZ : ℝ)) /
        ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ)) := by
  refine Q.hasOperatorSoundness_of_hasSoundness hX hZ ?_ ?_
  · rcases eq_or_ne (Fintype.card ρX + Fintype.card ρZ) 0 with h0 | hne
    · have hX0 : Fintype.card ρX = 0 := by omega
      have hZ0 : Fintype.card ρZ = 0 := by omega
      simp [hX0, hZ0]
    · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hne)]; exact min_le_left _ _
  · rcases eq_or_ne (Fintype.card ρX + Fintype.card ρZ) 0 with h0 | hne
    · have hX0 : Fintype.card ρX = 0 := by omega
      have hZ0 : Fintype.card ρZ = 0 := by omega
      simp [hX0, hZ0]
    · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hne)]; exact min_le_right _ _

/-! ### Section 2: General Star-Graph Parameters (Lemma 5.4), $X$-Soundness, and Theorem 1.3 -/

section GeneralStarParameters

/-- Sum of row weights of `starRepMatrix m` equals `2 * m`. -/
theorem sum_rowWeight_starRepMatrix (m : ℕ) :
    ∑ v : Fin (m + 1), rowWeight (starRepMatrix m) v = 2 * m := by
  rw [Fin.sum_univ_castSucc]
  simp [rowWeight_starRepMatrix_castSucc, rowWeight_starRepMatrix_last, two_mul]

/-- Exact $1 / (m + 1)$ fraction of star-hub $X$-checks `(r, Fin.last m)` in `ρX × Fin (m + 1)`. -/
theorem card_starHub_checksX (ρX : Type*) [Fintype ρX] (m : ℕ) :
    (Finset.univ.filter fun p : ρX × Fin (m + 1) ↦ p.2 = Fin.last m).card * (m + 1) =
      Fintype.card (ρX × Fin (m + 1)) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp [Fintype.card_prod]

/-- At most $1 / (m + 1)$ fraction of qubits in `(ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)` are star-hub
qubits `Sum.inl (q, Fin.last m)`. -/
theorem card_starHub_qubits_le (ιQ ρX : Type*) [Fintype ιQ] [Fintype ρX] (m : ℕ) :
    Finset.card (Finset.univ.filter fun c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) ↦
        Sum.elim (fun p ↦ decide (p.2 = Fin.last m)) (fun _ ↦ false) c = true) * (m + 1) ≤
      Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fintype.card_sum, Fintype.card_prod]

variable {ρX ρZ ιQ : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ιQ]

/-- Total $X$-check weight bound for `starDistBalancedCSS Q m`: average $X$-check weight is at most
`w + 2` when `Q.hX` has row weights at most `w`. -/
theorem sum_rowWeight_hX_starDistBalancedCSS_le {Q : CSSCode ρX ρZ ιQ} {w : ℕ}
    (hRow : HasRowWeightLe Q.hX w) (m : ℕ) :
    ∑ p : ρX × Fin (m + 1), rowWeight (starDistBalancedCSS Q m).hX p ≤
      (w + 2) * Fintype.card (ρX × Fin (m + 1)) := by
  rw [hasRowWeightLe_iff] at hRow
  rw [Fintype.sum_prod_type]
  have hterm : ∀ r : ρX,
      ∑ v : Fin (m + 1), rowWeight (starDistBalancedCSS Q m).hX (r, v) ≤
        (w + 2) * (m + 1) := fun r ↦ by
    simp only [starDistBalancedCSS_def, homologicalProductCSS_hX, rowWeight_homologicalCheckX,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_rowWeight_starRepMatrix]
    have hr := hRow r
    have hmul : (m + 1) * rowWeight Q.hX r ≤ (m + 1) * w := Nat.mul_le_mul_left _ hr
    linarith
  refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  linarith

/-- Total $Z$-check weight bound for `starDistBalancedCSS Q m`: average $Z$-check weight is at most
`w + 2` when `Q` has locality at most `w`. -/
theorem sum_rowWeight_hZ_starDistBalancedCSS_le {Q : CSSCode ρX ρZ ιQ} {w : ℕ}
    (hLoc : Q.HasLocalityLe w) (m : ℕ) :
    ∑ s : (ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m), rowWeight (starDistBalancedCSS Q m).hZ s ≤
      (w + 2) * Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) := by
  rcases (CSSCode.hasLocalityLe_iff.mp hLoc) with ⟨hLocX, hLocZ⟩
  have hColX := hasColWeightLe_iff.mp (hasLocalityLe_iff.mp hLocX).2
  have hRowZ := hasRowWeightLe_iff.mp (hasLocalityLe_iff.mp hLocZ).1
  have hpt : ∀ s : (ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m),
      rowWeight (starDistBalancedCSS Q m).hZ s ≤ w + 2 := by
    rintro (⟨sz, v⟩ | ⟨q, j⟩)
    · rw [rowWeight_hZ_starDistBalancedCSS_inl]; exact (hRowZ sz).trans (Nat.le_add_right w 2)
    · rw [rowWeight_hZ_starDistBalancedCSS_inr]; have := hColX q; omega
  refine (Finset.sum_le_sum fun s _ ↦ hpt s).trans ?_
  simp [mul_comm]

/-- Total $X$-column weight bound for `starDistBalancedCSS Q m`: average $X$-degree is at most
`w + 2` when `Q.hX` has column weights at most `w`. -/
theorem sum_colWeight_hX_starDistBalancedCSS_le {Q : CSSCode ρX ρZ ιQ} {w : ℕ}
    (hCol : HasColWeightLe Q.hX w) (m : ℕ) :
    ∑ c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m), colWeight (starDistBalancedCSS Q m).hX c ≤
      (w + 2) * Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) := by
  rw [hasColWeightLe_iff] at hCol
  have hpt : ∀ c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m),
      colWeight (starDistBalancedCSS Q m).hX c ≤ w + 2 := by
    rintro (⟨q, v⟩ | ⟨r, j⟩)
    · rw [colWeight_hX_starDistBalancedCSS_inl]; exact (hCol q).trans (Nat.le_add_right w 2)
    · rw [colWeight_hX_starDistBalancedCSS_inr]; omega
  refine (Finset.sum_le_sum fun c _ ↦ hpt c).trans ?_
  simp [mul_comm]

/-- Total $Z$-column weight bound for `starDistBalancedCSS Q m`: average $Z$-degree is at most
`w + 2` when `Q.hX` has row weights at most `w` and `Q.hZ` has column weights at most `w`. -/
theorem sum_colWeight_hZ_starDistBalancedCSS_le {Q : CSSCode ρX ρZ ιQ} {w : ℕ}
    (hRowX : HasRowWeightLe Q.hX w) (hColZ : HasColWeightLe Q.hZ w) (m : ℕ) :
    ∑ c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m), colWeight (starDistBalancedCSS Q m).hZ c ≤
      (w + 2) * Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) := by
  rw [hasRowWeightLe_iff] at hRowX; rw [hasColWeightLe_iff] at hColZ
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : (∑ q : ιQ, ∑ v : Fin (m + 1),
      colWeight (starDistBalancedCSS Q m).hZ (Sum.inl (q, v))) ≤
      (w + 2) * (Fintype.card ιQ * (m + 1)) := by
    have hq : ∀ q : ιQ,
        ∑ v : Fin (m + 1), colWeight (starDistBalancedCSS Q m).hZ (Sum.inl (q, v)) ≤
          (w + 2) * (m + 1) := fun q ↦ by
      simp only [starDistBalancedCSS_def, homologicalProductCSS_hZ, colWeight_homologicalCheckZ_inl,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        sum_rowWeight_starRepMatrix]
      have hmul : (m + 1) * colWeight Q.hZ q ≤ (m + 1) * w := Nat.mul_le_mul_left _ (hColZ q)
      linarith
    refine (Finset.sum_le_sum fun q _ ↦ hq q).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; linarith
  have h2 : (∑ r : ρX, ∑ j : Fin m,
      colWeight (starDistBalancedCSS Q m).hZ (Sum.inr (r, j))) ≤
      (w + 2) * (Fintype.card ρX * m) := by
    have hr : ∀ r : ρX,
        ∑ j : Fin m, colWeight (starDistBalancedCSS Q m).hZ (Sum.inr (r, j)) ≤ (w + 2) * m :=
      fun r ↦ by
        simp only [colWeight_hZ_starDistBalancedCSS_inr, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        have := hRowX r
        have hmul : m * rowWeight Q.hX r ≤ m * (w + 2) := Nat.mul_le_mul_left _ (by omega)
        linarith
    refine (Finset.sum_le_sum fun r _ ↦ hr r).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; linarith
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  linarith

/-- **Lemma 5.4 (`\label{lem:newpara}`, `main.tex:653–709`)**: For any LDPC CSS code `Q` of
locality `w` and any `m : ℕ` ($\ell = m + 1$), `Q' = starDistBalancedCSS Q m` has
$|\iota_Q|(m + 1) + |\rho_X| m$ physical qubits, logical dimension `Q.logicalDim`, distances
`Q.distX` and `(m + 1) * Q.distZ`, an exact $1 / (m + 1)$ fraction of star-hub $X$-checks of
weight $\in [m, w + m]$, at most a $1 / (m + 1)$ fraction of star-hub qubits of $Z$-degree
$\in [m, w + m]$, constant weights/degrees on all other checks and qubits, and constant average
locality at most `w + 2`. -/
theorem lem_newpara {Q : CSSCode ρX ρZ ιQ} {w : ℕ} (hLoc : Q.HasLocalityLe w) (m : ℕ) :
    let Q' := starDistBalancedCSS Q m
    Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) =
        Fintype.card ιQ * (m + 1) + Fintype.card ρX * m ∧
      Q'.logicalDim = Q.logicalDim ∧
      Q'.distX = Q.distX ∧
      Q'.distZ = (m + 1) * Q.distZ ∧
      (Finset.univ.filter fun p : ρX × Fin (m + 1) ↦ p.2 = Fin.last m).card * (m + 1) =
        Fintype.card (ρX × Fin (m + 1)) ∧
      (∀ r, m ≤ rowWeight Q'.hX (r, Fin.last m) ∧ rowWeight Q'.hX (r, Fin.last m) ≤ w + m) ∧
      Finset.card (Finset.univ.filter fun c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) ↦
          Sum.elim (fun p ↦ decide (p.2 = Fin.last m)) (fun _ ↦ false) c = true) * (m + 1) ≤
        Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) ∧
      (∀ q, m ≤ colWeight Q'.hZ (Sum.inl (q, Fin.last m)) ∧
        colWeight Q'.hZ (Sum.inl (q, Fin.last m)) ≤ w + m) ∧
      (∀ r j, rowWeight Q'.hX (r, Fin.castSucc j) ≤ w + 1) ∧
      (∀ s, rowWeight Q'.hZ s ≤ w + 2) ∧
      (∀ c, colWeight Q'.hX c ≤ w + 2) ∧
      (∀ q j, colWeight Q'.hZ (Sum.inl (q, Fin.castSucc j)) ≤ w + 1) ∧
      (∀ r j, colWeight Q'.hZ (Sum.inr (r, j)) ≤ w) ∧
      ∑ p, rowWeight Q'.hX p ≤ (w + 2) * Fintype.card (ρX × Fin (m + 1)) ∧
      ∑ s, rowWeight Q'.hZ s ≤ (w + 2) * Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) ∧
      ∑ c, colWeight Q'.hX c ≤ (w + 2) * Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) ∧
      ∑ c, colWeight Q'.hZ c ≤ (w + 2) * Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) := by
  rcases (CSSCode.hasLocalityLe_iff.mp hLoc) with ⟨hLocX, hLocZ⟩
  rcases (hasLocalityLe_iff.mp hLocX) with ⟨hRowX, hColX⟩
  rcases (hasLocalityLe_iff.mp hLocZ) with ⟨hRowZ, hColZ⟩
  rw [hasRowWeightLe_iff] at hRowX hRowZ
  rw [hasColWeightLe_iff] at hColX hColZ
  refine ⟨by simp [Fintype.card_sum, Fintype.card_prod],
    logicalDim_starDistBalancedCSS Q m,
    distX_starDistBalancedCSS Q m,
    distZ_starDistBalancedCSS Q m,
    card_starHub_checksX ρX m,
    fun r ↦ by rw [rowWeight_hX_starDistBalancedCSS_last]; exact ⟨Nat.le_add_left _ _,
      Nat.add_le_add_right (hRowX r) m⟩,
    card_starHub_qubits_le ιQ ρX m,
    fun q ↦ by rw [colWeight_hZ_starDistBalancedCSS_inl_last]; exact ⟨Nat.le_add_left _ _,
      Nat.add_le_add_right (hColZ q) m⟩,
    fun r j ↦ by
      rw [rowWeight_hX_starDistBalancedCSS_castSucc]
      exact Nat.add_le_add_right (hRowX r) 1,
    fun s ↦ by
      rcases s with ⟨sz, v⟩ | ⟨q, j⟩
      · rw [rowWeight_hZ_starDistBalancedCSS_inl]; exact (hRowZ sz).trans (Nat.le_add_right w 2)
      · rw [rowWeight_hZ_starDistBalancedCSS_inr]; have := hColX q; omega,
    fun c ↦ by
      rcases c with ⟨q, v⟩ | ⟨r, j⟩
      · rw [colWeight_hX_starDistBalancedCSS_inl]; exact (hColX q).trans (Nat.le_add_right w 2)
      · rw [colWeight_hX_starDistBalancedCSS_inr]; omega,
    fun q j ↦ by
      rw [colWeight_hZ_starDistBalancedCSS_inl_castSucc]; exact Nat.add_le_add_right (hColZ q) 1,
    fun r j ↦ by rw [colWeight_hZ_starDistBalancedCSS_inr]; exact hRowX r,
    sum_rowWeight_hX_starDistBalancedCSS_le (hasLocalityLe_iff.mp hLocX).1 m,
    sum_rowWeight_hZ_starDistBalancedCSS_le hLoc m,
    sum_colWeight_hX_starDistBalancedCSS_le (hasLocalityLe_iff.mp hLocX).2 m,
    sum_colWeight_hZ_starDistBalancedCSS_le (hasLocalityLe_iff.mp hLocX).1
      (hasLocalityLe_iff.mp hLocZ).2 m⟩

end GeneralStarParameters

section StarDistanceBalancing
variable {ρ ι : Type*} [Fintype ρ]

private lemma hammingNorm_eq_sum_ite' {α : Type*} [Fintype α] (u : α → ZMod 2) :
    hammingNorm u = ∑ a : α, if u a ≠ 0 then 1 else 0 := by
  simp [hammingNorm, Finset.card_filter]

private lemma vecMul_dupParityCheck (H : Matrix ρ ι (ZMod 2)) (y : ρ → ZMod 2) (q : ι ⊕ ι) :
    (y ᵥ* dupParityCheck H) q = (Hᵀ *ᵥ y) (Sum.elim id id q) := by
  rw [dupParityCheck_def]
  rcases q with i | i <;> simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- The corrected 1-chain $(a^*, b^*, y) \in \ker \partial_2^T$ for `starDistBalancedCSS
(gaugeFixedCSSCode H) m` constructed by keeping `y` and the star-hub coordinate
`a (i, Fin.last m)` fixed and setting `a^* (i, v) = b^* (i, v)` to satisfy all repetition and
duplication $Z$-checks. -/
def starGaugeCorrection (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) :
    ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2
  | Sum.inr p => c (Sum.inr p)
  | Sum.inl (q, v) =>
    let i := Sum.elim id id q
    Fin.lastCases (c (Sum.inl (Sum.inl i, Fin.last m)))
      (fun j ↦ c (Sum.inl (Sum.inl i, Fin.last m)) +
        (Hᵀ *ᵥ fun r ↦ c (Sum.inr (r, j))) i) v

/-- Evaluation of `starGaugeCorrection` on `Sum.inr p`. -/
@[simp, grind =] theorem starGaugeCorrection_inr (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) (p : ρ × Fin m) :
    starGaugeCorrection H m c (Sum.inr p) = c (Sum.inr p) := by rfl

/-- Evaluation of `starGaugeCorrection` on `Sum.inl (q, Fin.last m)`. -/
@[simp, grind =] theorem starGaugeCorrection_inl_last (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) (q : ι ⊕ ι) :
    starGaugeCorrection H m c (Sum.inl (q, Fin.last m)) =
      c (Sum.inl (Sum.inl (Sum.elim id id q), Fin.last m)) := by
  simp [starGaugeCorrection]

/-- Evaluation of `starGaugeCorrection` on `Sum.inl (q, Fin.castSucc j)`. -/
@[simp, grind =] theorem starGaugeCorrection_inl_castSucc (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) (q : ι ⊕ ι) (j : Fin m) :
    starGaugeCorrection H m c (Sum.inl (q, Fin.castSucc j)) =
      c (Sum.inl (Sum.inl (Sum.elim id id q), Fin.last m)) +
        (Hᵀ *ᵥ fun r ↦ c (Sum.inr (r, j))) (Sum.elim id id q) := by
  simp [starGaugeCorrection]

/-- `starGaugeCorrection H m c` takes identical values on `Sum.inl i` and `Sum.inr i`. -/
@[simp] theorem starGaugeCorrection_inl_inr_eq (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) (i : ι) (v : Fin (m + 1)) :
    starGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) =
      starGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) := by rfl

variable [Fintype ι]

/-- Exact number of physical qubits $N = 2n(m + 1) + |\rho| m = 2n\ell + |\rho|(\ell - 1)$ of
`starDistBalancedCSS (gaugeFixedCSSCode H) m` and `lineDistBalancedCSS (gaugeFixedCSSCode H) m`. -/
theorem card_qubits_distBalanced_gaugeFixed (m : ℕ) :
    Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) =
      2 * Fintype.card ι * (m + 1) + Fintype.card ρ * m := by
  simp [Fintype.card_sum, Fintype.card_prod, two_mul]

variable [DecidableEq ι]

/-- `starGaugeCorrection H m c` lies in the $Z$-code
`(starDistBalancedCSS (gaugeFixedCSSCode H) m).cZ = \ker \partial_2^T`. -/
theorem starGaugeCorrection_mem_cZ (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) :
    starGaugeCorrection H m c ∈ (starDistBalancedCSS (gaugeFixedCSSCode H) m).cZ := by
  rw [CSSCode.cZ_def, starDistBalancedCSS_def, homologicalProductCSS_hZ, Matrix.mem_checkedBy_iff]
  ext (⟨i, v⟩ | ⟨q, j⟩)
  · rw [homologicalCheckZ_mulVec_inl, gaugeFixedCSSCode_hZ, idDupParityCheck_mulVec]
    change starGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) +
      starGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) = 0
    rw [starGaugeCorrection_inl_inr_eq, CharTwo.add_self_eq_zero]
  · rw [homologicalCheckZ_mulVec_inr, gaugeFixedCSSCode_hX, transpose_starRepMatrix_mulVec,
      starGaugeCorrection_inl_castSucc, starGaugeCorrection_inl_last]
    simp only [starGaugeCorrection_inr, vecMul_dupParityCheck]
    have hcancel : ∀ a b : ZMod 2, (a + b + a) + b = 0 := by decide
    exact hcancel _ _

private lemma zmod2_weight_pair_le (u s : ZMod 2) :
    (if u ≠ 0 then 1 else 0) + (if u + s ≠ 0 then 1 else 0) ≤
      2 * (if s ≠ 0 then 1 else 0) + 2 * (if u ≠ 0 then 1 else 0) := by
  revert u s; decide

/-- Point-to-code distance bound for `(starDistBalancedCSS (gaugeFixedCSSCode H) m).cZ`:
$d(c, \ker \partial_2^T) \le 2 |\partial_2^T(c)|$. -/
theorem hammingDistInf_cZ_starDistBalancedCSS_gaugeFixed_le (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) :
    TauCeti.hammingDistInf c ((starDistBalancedCSS (gaugeFixedCSSCode H) m).cZ : Set _) ≤
      2 * hammingNorm ((starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) := by
  refine (TauCeti.hammingDistInf_le (starGaugeCorrection_mem_cZ H m c)).trans ?_
  let syn := (starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c
  have hdist_eq : hammingDist c (starGaugeCorrection H m c) =
      ∑ i : ι, ∑ v : Fin (m + 1),
        ((if c (Sum.inl (Sum.inl i, v)) +
            starGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) ≠ 0 then 1 else 0) +
          (if c (Sum.inl (Sum.inr i, v)) +
            starGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) ≠ 0 then 1 else 0)) := by
    rw [hammingDist_eq_hammingNorm, hammingNorm_eq_sum_ite', Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hinr : (∑ p : ρ × Fin m,
        if (-c + starGaugeCorrection H m c) (Sum.inr p) ≠ 0 then 1 else 0) = 0 := by
      simp [CharTwo.add_self_eq_zero]
    rw [hinr, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [CharTwo.neg_eq]
  have hsyn_ge :
      (∑ i : ι, ((if syn (Sum.inl (i, Fin.last m)) ≠ 0 then 1 else 0) +
        ∑ j : Fin m, (2 * (if syn (Sum.inl (i, Fin.castSucc j)) ≠ 0 then 1 else 0) +
          2 * (if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0)))) ≤
      2 * hammingNorm syn := by
    have hstep1 :
        (∑ i : ι, ((if syn (Sum.inl (i, Fin.last m)) ≠ 0 then 1 else 0) +
          ∑ j : Fin m, (2 * (if syn (Sum.inl (i, Fin.castSucc j)) ≠ 0 then 1 else 0) +
            2 * (if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0)))) ≤
        ∑ i : ι, (2 * (∑ v : Fin (m + 1), if syn (Sum.inl (i, v)) ≠ 0 then 1 else 0) +
          2 * (∑ j : Fin m, if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
      omega
    refine hstep1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hammingNorm_eq_sum_ite' syn, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
    omega
  rw [hdist_eq]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsyn_ge
  rw [Fin.sum_univ_castSucc, add_comm (∑ j : Fin m, _)]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
  · have hlast_inl :
        c (Sum.inl (Sum.inl i, Fin.last m)) +
          starGaugeCorrection H m c (Sum.inl (Sum.inl i, Fin.last m)) = 0 := by
      simp [CharTwo.add_self_eq_zero]
    have hlast_inr :
        c (Sum.inl (Sum.inr i, Fin.last m)) +
          starGaugeCorrection H m c (Sum.inl (Sum.inr i, Fin.last m)) =
          syn (Sum.inl (i, Fin.last m)) := by
      simp only [syn, starDistBalancedCSS_def, homologicalProductCSS_hZ,
        homologicalCheckZ_mulVec_inl, gaugeFixedCSSCode_hZ, idDupParityCheck_mulVec,
        Pi.add_apply, Function.comp_apply, starGaugeCorrection_inl_last, Sum.elim_inr, id_eq]
      exact add_comm _ _
    rw [hlast_inl, hlast_inr]; simp
  · have hcast_inl :
        c (Sum.inl (Sum.inl i, Fin.castSucc j)) +
          starGaugeCorrection H m c (Sum.inl (Sum.inl i, Fin.castSucc j)) =
          syn (Sum.inr (Sum.inl i, j)) := by
      simp only [syn, starDistBalancedCSS_def, homologicalProductCSS_hZ,
        homologicalCheckZ_mulVec_inr, gaugeFixedCSSCode_hX, transpose_starRepMatrix_mulVec,
        vecMul_dupParityCheck, starGaugeCorrection_inl_castSucc, Sum.elim_inl, id_eq, add_assoc]
    have hcast_inr :
        c (Sum.inl (Sum.inr i, Fin.castSucc j)) +
          starGaugeCorrection H m c (Sum.inl (Sum.inr i, Fin.castSucc j)) =
          syn (Sum.inr (Sum.inl i, j)) + syn (Sum.inl (i, Fin.castSucc j)) := by
      rw [starGaugeCorrection_inl_inr_eq, ← hcast_inl]
      simp only [syn, starDistBalancedCSS_def, homologicalProductCSS_hZ,
        homologicalCheckZ_mulVec_inl, gaugeFixedCSSCode_hZ, idDupParityCheck_mulVec,
        Pi.add_apply, Function.comp_apply]
      have hring : ∀ a b g : ZMod 2, b + g = (a + g) + (a + b) := by decide
      exact hring _ _ _
    rw [hcast_inl, hcast_inr]
    exact zmod2_weight_pair_le _ _

/-- `(starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ` has classical soundness `1 / 3`. -/
theorem hasSoundness_hZ_starDistBalancedCSS_gaugeFixed (H : Matrix ρ ι (ZMod 2)) (m : ℕ) :
    HasSoundness (starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ (1 / 3) := by
  rw [hasSoundness_iff]; intro c
  have hdist :
      (TauCeti.hammingDistInf c
        ((starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ.checkedBy : Set _) : ℝ) ≤
      2 * (hammingNorm ((starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) : ℝ) := by
    rw [← CSSCode.cZ_def]
    exact_mod_cast hammingDistInf_cZ_starDistBalancedCSS_gaugeFixed_le H m c
  have hcard :
      2 * (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ) ≤
        3 * (Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) : ℝ) := by
    have hnat :
        2 * Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) ≤
          3 * Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have : 0 ≤ Fintype.card ρ * m := Nat.zero_le _
      linarith
    exact_mod_cast hnat
  have hmul1 := mul_le_mul_of_nonneg_left hdist
    (by positivity : 0 ≤ (1 / 3 : ℝ) *
      (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ))
  have hmul2 := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤
      (hammingNorm ((starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) : ℝ) / 3)
  linarith

/-- If `1 ≤ m`, `0 ≤ r ≤ 1`, and `H` has classical soundness `r`, then
`(starDistBalancedCSS (gaugeFixedCSSCode H) m).hX` has classical soundness `r / 8`. -/
theorem hasSoundness_hX_starDistBalancedCSS_gaugeFixed {H : Matrix ρ ι (ZMod 2)} {m : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hH : HasSoundness H r) :
    HasSoundness (starDistBalancedCSS (gaugeFixedCSSCode H) m).hX (r / 8) :=
  hasSoundness_hX_starDistBalancedCSS_of_two_mul hm hr0 hr1 (hasSoundness_dupParityCheck hH)

/-- If `1 ≤ m`, `0 ≤ r ≤ 1`, and `H` has classical soundness `r`, then
`starDistBalancedCSS (gaugeFixedCSSCode H) m` has quantum soundness `r / 8`. -/
theorem hasSoundness_starDistBalancedCSS_gaugeFixed {H : Matrix ρ ι (ZMod 2)} {m : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hH : HasSoundness H r) :
    (starDistBalancedCSS (gaugeFixedCSSCode H) m).HasSoundness (r / 8) := by
  rw [CSSCode.hasSoundness_iff]
  refine ⟨hasSoundness_hX_starDistBalancedCSS_gaugeFixed hm hr0 hr1 hH, ?_⟩
  exact (hasSoundness_hZ_starDistBalancedCSS_gaugeFixed H m).mono (by linarith)

/-! #### Parameters and Non-Uniform Locality of `starDistBalancedCSS (gaugeFixedCSSCode H) m` -/

/-- Logical dimension of `starDistBalancedCSS (gaugeFixedCSSCode H) m`:
`(starDistBalancedCSS (gaugeFixedCSSCode H) m).logicalDim = Module.finrank (ZMod 2) H.checkedBy`. -/
theorem logicalDim_starDistBalancedCSS_gaugeFixed (H : Matrix ρ ι (ZMod 2)) (m : ℕ) :
    (starDistBalancedCSS (gaugeFixedCSSCode H) m).logicalDim =
      Module.finrank (ZMod 2) H.checkedBy := by
  rw [logicalDim_starDistBalancedCSS, logicalDim_gaugeFixedCSSCode]

/-- $Z$-logical distance `distX` of `starDistBalancedCSS (gaugeFixedCSSCode H) m`. -/
theorem distX_starDistBalancedCSS_gaugeFixed {H : Matrix ρ ι (ZMod 2)} (m : ℕ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (starDistBalancedCSS (gaugeFixedCSSCode H) m).distX =
      (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist := by
  rw [distX_starDistBalancedCSS, distX_gaugeFixedCSSCode hk]

/-- $X$-logical distance `distZ` of `starDistBalancedCSS (gaugeFixedCSSCode H) m`:
`(starDistBalancedCSS (gaugeFixedCSSCode H) m).distZ = 2 * (m + 1)` ($2\ell$). -/
theorem distZ_starDistBalancedCSS_gaugeFixed {H : Matrix ρ ι (ZMod 2)} (m : ℕ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (starDistBalancedCSS (gaugeFixedCSSCode H) m).distZ = 2 * (m + 1) := by
  rw [distZ_starDistBalancedCSS, distZ_gaugeFixedCSSCode hk, mul_comm]

/-- Minimum distance `minDist` of `starDistBalancedCSS (gaugeFixedCSSCode H) m`. -/
theorem minDist_starDistBalancedCSS_gaugeFixed {H : Matrix ρ ι (ZMod 2)} (m : ℕ)
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (starDistBalancedCSS (gaugeFixedCSSCode H) m).minDist =
      min (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist (2 * (m + 1)) := by
  rw [CSSCode.minDist_def, distX_starDistBalancedCSS_gaugeFixed m hk,
    distZ_starDistBalancedCSS_gaugeFixed m hk]

/-- Every $Z$-check `Sum.inl (i, v)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m` has weight
`2`. -/
theorem rowWeight_hZ_starDistBalancedCSS_gaugeFixed_inl (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (i : ι) (v : Fin (m + 1)) :
    rowWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ (Sum.inl (i, v)) = 2 := by
  rw [rowWeight_hZ_starDistBalancedCSS_inl, gaugeFixedCSSCode_hZ, rowWeight_idDupParityCheck]

/-- Every $Z$-check `Sum.inr (q, j)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m` has weight
`2 + colWeight H (Sum.elim id id q)`. -/
theorem rowWeight_hZ_starDistBalancedCSS_gaugeFixed_inr (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (q : ι ⊕ ι) (j : Fin m) :
    rowWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ (Sum.inr (q, j)) =
      2 + colWeight H (Sum.elim id id q) := by
  rw [rowWeight_hZ_starDistBalancedCSS_inr, gaugeFixedCSSCode_hX, colWeight_dupParityCheck]

/-- Every qubit `Sum.inl (q, v)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m` is checked by
`colWeight H (Sum.elim id id q)` $X$-checks. -/
theorem colWeight_hX_starDistBalancedCSS_gaugeFixed_inl (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (q : ι ⊕ ι) (v : Fin (m + 1)) :
    colWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hX (Sum.inl (q, v)) =
      colWeight H (Sum.elim id id q) := by
  rw [colWeight_hX_starDistBalancedCSS_inl, gaugeFixedCSSCode_hX, colWeight_dupParityCheck]

/-- Every qubit `Sum.inr (r, j)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m` is checked by
`2` $X$-checks. -/
theorem colWeight_hX_starDistBalancedCSS_gaugeFixed_inr (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (r : ρ) (j : Fin m) :
    colWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hX (Sum.inr (r, j)) = 2 :=
  colWeight_hX_starDistBalancedCSS_inr (gaugeFixedCSSCode H) m r j

/-- Every non-hub qubit `Sum.inl (q, Fin.castSucc j)` of `starDistBalancedCSS (gaugeFixedCSSCode H)
m` is checked by `2` $Z$-checks. -/
theorem colWeight_hZ_starDistBalancedCSS_gaugeFixed_inl_castSucc (H : Matrix ρ ι (ZMod 2))
    (m : ℕ) (q : ι ⊕ ι) (j : Fin m) :
    colWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ (Sum.inl (q, Fin.castSucc j)) = 2 :=
  by rw [colWeight_hZ_starDistBalancedCSS_inl_castSucc, gaugeFixedCSSCode_hZ,
      colWeight_idDupParityCheck]

/-- Every star-hub qubit `Sum.inl (q, Fin.last m)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m`
is checked by `1 + m` ($\ell$) $Z$-checks. -/
theorem colWeight_hZ_starDistBalancedCSS_gaugeFixed_inl_last (H : Matrix ρ ι (ZMod 2))
    (m : ℕ) (q : ι ⊕ ι) :
    colWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ (Sum.inl (q, Fin.last m)) =
      1 + m := by
  rw [colWeight_hZ_starDistBalancedCSS_inl_last, gaugeFixedCSSCode_hZ, colWeight_idDupParityCheck]

/-- Every qubit `Sum.inr (r, j)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m` is checked by
`2 * rowWeight H r` $Z$-checks. -/
theorem colWeight_hZ_starDistBalancedCSS_gaugeFixed_inr (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (r : ρ) (j : Fin m) :
    colWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hZ (Sum.inr (r, j)) =
      2 * rowWeight H r := by
  rw [colWeight_hZ_starDistBalancedCSS_inr, gaugeFixedCSSCode_hX, rowWeight_dupParityCheck]

/-- Every non-hub $X$-check `(r, Fin.castSucc j)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m`
has weight `2 * rowWeight H r + 1`. -/
theorem rowWeight_hX_starDistBalancedCSS_gaugeFixed_castSucc (H : Matrix ρ ι (ZMod 2))
    (m : ℕ) (r : ρ) (j : Fin m) :
    rowWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hX (r, Fin.castSucc j) =
      2 * rowWeight H r + 1 := by
  rw [rowWeight_hX_starDistBalancedCSS_castSucc, gaugeFixedCSSCode_hX, rowWeight_dupParityCheck]

/-- Every star-hub $X$-check `(r, Fin.last m)` of `starDistBalancedCSS (gaugeFixedCSSCode H) m` has
weight `2 * rowWeight H r + m`. -/
theorem rowWeight_hX_starDistBalancedCSS_gaugeFixed_last (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (r : ρ) :
    rowWeight (starDistBalancedCSS (gaugeFixedCSSCode H) m).hX (r, Fin.last m) =
      2 * rowWeight H r + m := by
  rw [rowWeight_hX_starDistBalancedCSS_last, gaugeFixedCSSCode_hX, rowWeight_dupParityCheck]

/-- **Lemma 5.5 (`\label{lem:newsound}`, `main.tex:713–829`)**: For any parity-check matrix
`H : Matrix ρ ι (ZMod 2)` with classical soundness `r` (`0 ≤ r ≤ 1`) and `1 ≤ m`,
`Q' = starDistBalancedCSS (gaugeFixedCSSCode H) m` has $Z$-operator soundness `r / 8`,
$X$-operator soundness `1 / 3`, componentwise quantum soundness `r / 8`, and Definition 2.4
operator soundness `min ((r / 8) * |ρX'|) ((1 / 3) * |ρZ'|) / (|ρX'| + |ρZ'|)`. -/
theorem lem_newsound {H : Matrix ρ ι (ZMod 2)} {m : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hH : HasSoundness H r) :
    let Q' := starDistBalancedCSS (gaugeFixedCSSCode H) m
    HasSoundness Q'.hX (r / 8) ∧
      HasSoundness Q'.hZ (1 / 3) ∧
      Q'.HasSoundness (r / 8) ∧
      Q'.HasOperatorSoundness
        (min ((r / 8) * (Fintype.card (ρ × Fin (m + 1)) : ℝ))
            ((1 / 3) * (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ)) /
          ((Fintype.card (ρ × Fin (m + 1)) +
            Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℕ) : ℝ)) := by
  have hX := hasSoundness_hX_starDistBalancedCSS_gaugeFixed hm hr0 hr1 hH
  have hZ := hasSoundness_hZ_starDistBalancedCSS_gaugeFixed H m
  exact ⟨hX, hZ, hasSoundness_starDistBalancedCSS_gaugeFixed hm hr0 hr1 hH,
    hasOperatorSoundness_min_div hX hZ⟩

/-- **Theorem 1.3 (`\label{thm:newdistbala}`, `main.tex:171–173`)**: Given an $[n, k, d]$ classical
LDPC LTC `H : Matrix ρ ι (ZMod 2)` with soundness `r` (`0 ≤ r ≤ 1`), locality `w`, and positive
dimension `0 < k`, for any `m ≥ 1` (repetition length $\ell = m + 1 \ge 2$), the star-graph
distance-balanced quantum CSS code `Q' = starDistBalancedCSS (gaugeFixedCSSCode H) m` has
$2n(m + 1) + |\rho| m$ physical qubits, logical dimension $k = \dim(\ker H)$, distances
$d_Z = d(\ker H)$ (`distX`), $d_X = 2(m + 1) = 2\ell$ (`distZ`), and
`minDist = min d (2 * (m + 1))`, exact $1 / (m + 1)$ star-hub $X$-check fraction and
$\le 1 / (m + 1)$ star-hub qubit fraction, two-sided $\Theta(\ell)$ hub weights, constant
average locality, $Z$-check soundness `1 / 3`, componentwise quantum soundness `r / 8`, and
Definition 2.4 operator soundness. -/
theorem thm_newdistbala {H : Matrix ρ ι (ZMod 2)} {r : ℝ} {w m : ℕ}
    (hLTC : IsLDPCClassicalLTC H r w) (hk : 0 < Module.finrank (ZMod 2) H.checkedBy)
    (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let Q' := starDistBalancedCSS (gaugeFixedCSSCode H) m
    Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) =
        2 * Fintype.card ι * (m + 1) + Fintype.card ρ * m ∧
      Q'.logicalDim = Module.finrank (ZMod 2) H.checkedBy ∧
      Q'.distX = (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist ∧
      Q'.distZ = 2 * (m + 1) ∧
      Q'.minDist = min (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist (2 * (m + 1)) ∧
      (∀ i v, rowWeight Q'.hZ (Sum.inl (i, v)) = 2) ∧
      (∀ q j, rowWeight Q'.hZ (Sum.inr (q, j)) ≤ 2 + w) ∧
      (∀ q v, colWeight Q'.hX (Sum.inl (q, v)) ≤ w) ∧
      (∀ rx j, colWeight Q'.hX (Sum.inr (rx, j)) = 2) ∧
      (∀ q j, colWeight Q'.hZ (Sum.inl (q, Fin.castSucc j)) = 2) ∧
      (∀ q, colWeight Q'.hZ (Sum.inl (q, Fin.last m)) = 1 + m) ∧
      (∀ rx j, colWeight Q'.hZ (Sum.inr (rx, j)) ≤ 2 * w) ∧
      (∀ rx j, rowWeight Q'.hX (rx, Fin.castSucc j) ≤ 2 * w + 1) ∧
      (∀ rx, m ≤ rowWeight Q'.hX (rx, Fin.last m)) ∧
      (∀ rx, rowWeight Q'.hX (rx, Fin.last m) ≤ 2 * w + m) ∧
      (Finset.univ.filter fun p : ρ × Fin (m + 1) ↦ p.2 = Fin.last m).card * (m + 1) =
        Fintype.card (ρ × Fin (m + 1)) ∧
      Finset.card (Finset.univ.filter fun c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) ↦
          Sum.elim (fun p ↦ decide (p.2 = Fin.last m)) (fun _ ↦ false) c = true) * (m + 1) ≤
        Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) ∧
      ∑ p, rowWeight Q'.hX p ≤ (2 * w + 2) * Fintype.card (ρ × Fin (m + 1)) ∧
      ∑ c, colWeight Q'.hZ c ≤
        (max (2 * w) 1 + 2) * Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) ∧
      HasSoundness Q'.hZ (1 / 3) ∧
      Q'.HasSoundness (r / 8) ∧
      Q'.HasOperatorSoundness
        (min ((r / 8) * (Fintype.card (ρ × Fin (m + 1)) : ℝ))
            ((1 / 3) * (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ)) /
          ((Fintype.card (ρ × Fin (m + 1)) +
            Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℕ) : ℝ)) := by
  rcases (isLDPCClassicalLTC_iff.mp hLTC) with ⟨hLoc, hSound⟩
  rcases (hasLocalityLe_iff.mp hLoc) with ⟨hRow, hCol⟩
  rw [hasRowWeightLe_iff] at hRow; rw [hasColWeightLe_iff] at hCol
  have hRowX : HasRowWeightLe (gaugeFixedCSSCode H).hX (2 * w) :=
    (hasLocalityLe_iff.mp (hasLocalityLe_dupParityCheck hLoc)).1
  have hRowX' : HasRowWeightLe (gaugeFixedCSSCode H).hX (max (2 * w) 1) :=
    hasRowWeightLe_iff.mpr fun rx ↦ (hasRowWeightLe_iff.mp hRowX rx).trans (le_max_left _ _)
  have hColZ' : HasColWeightLe (gaugeFixedCSSCode H).hZ (max (2 * w) 1) :=
    hasColWeightLe_iff.mpr fun q ↦ by
      rw [gaugeFixedCSSCode_hZ, colWeight_idDupParityCheck]; exact le_max_right _ _
  have hNS := lem_newsound hm hr0 hr1 hSound
  refine ⟨card_qubits_distBalanced_gaugeFixed m,
    logicalDim_starDistBalancedCSS_gaugeFixed H m,
    distX_starDistBalancedCSS_gaugeFixed m hk,
    distZ_starDistBalancedCSS_gaugeFixed m hk,
    minDist_starDistBalancedCSS_gaugeFixed m hk,
    rowWeight_hZ_starDistBalancedCSS_gaugeFixed_inl H m,
    fun q j ↦ by
      rw [rowWeight_hZ_starDistBalancedCSS_gaugeFixed_inr]
      exact Nat.add_le_add_left (hCol _) 2,
    fun q v ↦ by
      rw [colWeight_hX_starDistBalancedCSS_gaugeFixed_inl]; exact hCol _,
    colWeight_hX_starDistBalancedCSS_gaugeFixed_inr H m,
    colWeight_hZ_starDistBalancedCSS_gaugeFixed_inl_castSucc H m,
    colWeight_hZ_starDistBalancedCSS_gaugeFixed_inl_last H m,
    fun rx j ↦ by
      rw [colWeight_hZ_starDistBalancedCSS_gaugeFixed_inr]
      exact Nat.mul_le_mul_left 2 (hRow rx),
    fun rx j ↦ by
      rw [rowWeight_hX_starDistBalancedCSS_gaugeFixed_castSucc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hRow rx)) 1,
    fun rx ↦ by rw [rowWeight_hX_starDistBalancedCSS_gaugeFixed_last]; exact Nat.le_add_left _ _,
    fun rx ↦ by
      rw [rowWeight_hX_starDistBalancedCSS_gaugeFixed_last]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hRow rx)) m,
    card_starHub_checksX ρ m,
    card_starHub_qubits_le (ι ⊕ ι) ρ m,
    sum_rowWeight_hX_starDistBalancedCSS_le hRowX m,
    sum_colWeight_hZ_starDistBalancedCSS_le hRowX' hColZ' m,
    hNS.2.1, hNS.2.2.1, hNS.2.2.2⟩

end StarDistanceBalancing

/-! ### Section 3: Physical Qubit Count Counterexample Witness and Intended-Domain Witness -/

section ErrataAndBenchmark

/-- For any non-empty base variable index type `ι` (`0 < Fintype.card ι`), check index type `ρ`, and
`m : ℕ` (repetition length $\ell = m + 1$), the number of physical qubits of
`starDistBalancedCSS (gaugeFixedCSSCode H) m` and `lineDistBalancedCSS (gaugeFixedCSSCode H) m` is
$2 |\iota| (m + 1) + |\rho| m = 2n\ell + |\rho|(\ell - 1)$, which is strictly greater than
$|\iota| (m + 1) + |\rho| m = n\ell + |\rho|(\ell - 1)$. -/
theorem errata_thm_newdistbala_qubit_count {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (hι : 0 < Fintype.card ι) (m : ℕ) :
    Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) =
        2 * Fintype.card ι * (m + 1) + Fintype.card ρ * m ∧
      Fintype.card ι * (m + 1) + Fintype.card ρ * m <
        Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) := by
  refine ⟨card_qubits_distBalanced_gaugeFixed m, ?_⟩
  rw [card_qubits_distBalanced_gaugeFixed]
  have : 0 < Fintype.card ι * (m + 1) := Nat.mul_pos hι (Nat.succ_pos m)
  linarith

/-- Non-degenerate intended-domain witness of `thm_newdistbala` on the 2-bit repetition classical
LTC `rep2ParityCheck` with `m = 1` ($\ell = 2$): the star-graph distance-balanced code
`starDistBalancedCSS (gaugeFixedCSSCode rep2ParityCheck) 1` has `9` physical qubits (strictly
exceeding $n\ell + |\rho|(\ell - 1) = 5$), logical dimension `1`, balanced distances `distX ≥ 2`
and `distZ = 4`, $Z$-check soundness `1 / 3`, componentwise quantum soundness `1 / 8`, and
Definition 2.4 operator soundness `1 / 40`. -/
theorem starDistBalancedCSS_gaugeFixed_rep2ParityCheck_witness :
    let Q' := starDistBalancedCSS (gaugeFixedCSSCode rep2ParityCheck) 1
    Fintype.card (((Fin 2 ⊕ Fin 2) × Fin 2) ⊕ (Fin 1 × Fin 1)) = 9 ∧
      Fintype.card (Fin 2) * 2 + Fintype.card (Fin 1) * 1 <
        Fintype.card (((Fin 2 ⊕ Fin 2) × Fin 2) ⊕ (Fin 1 × Fin 1)) ∧
      Q'.logicalDim = 1 ∧
      2 ≤ Q'.distX ∧
      Q'.distZ = 4 ∧
      HasSoundness Q'.hZ (1 / 3) ∧
      Q'.HasSoundness (1 / 8) ∧
      Q'.HasOperatorSoundness (1 / 40) := by
  have hk : 0 < Module.finrank (ZMod 2) rep2ParityCheck.checkedBy := by
    rw [finrank_checkedBy_rep2ParityCheck]; decide
  have hLTC1 : IsLDPCClassicalLTC rep2ParityCheck 1 2 :=
    isLDPCClassicalLTC_iff.mpr
      ⟨(isLDPCClassicalLTC_iff.mp isLDPCClassicalLTC_rep2ParityCheck).1,
        hasSoundness_rep2ParityCheck.mono (by norm_num)⟩
  have hthm := thm_newdistbala hLTC1 hk (m := 1) (by decide) (by norm_num) (by norm_num)
  have hOp : (starDistBalancedCSS (gaugeFixedCSSCode rep2ParityCheck) 1).HasOperatorSoundness
      (1 / 40) := by
    have h := hthm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hval :
        min ((1 / 8 : ℝ) * (Fintype.card (Fin 1 × Fin 2) : ℝ))
            ((1 / 3 : ℝ) * (Fintype.card ((Fin 2 × Fin 2) ⊕ ((Fin 2 ⊕ Fin 2) × Fin 1)) : ℝ)) /
          ((Fintype.card (Fin 1 × Fin 2) +
            Fintype.card ((Fin 2 × Fin 2) ⊕ ((Fin 2 ⊕ Fin 2) × Fin 1)) : ℕ) : ℝ) = 1 / 40 := by
      norm_num [Fintype.card_sum, Fintype.card_prod]
    rwa [hval] at h
  refine ⟨by decide, by decide, ?_, ?_, ?_, hthm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hthm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOp⟩
  · rw [hthm.2.1, finrank_checkedBy_rep2ParityCheck]
  · rw [hthm.2.2.1]; exact two_le_hammingMinDist_checkedBy_rep2ParityCheck
  · exact hthm.2.2.2.1

end ErrataAndBenchmark

end Papers.arxiv_2209_11405
