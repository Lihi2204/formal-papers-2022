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

public import Papers.arxiv_2209_11405.DistanceBalancing

/-!
# Line-Graph Distance Balancing (Lemmas 5.1–5.2 and Corollary 5.3)

This module formalizes the line-graph distance-balancing results of Section 5.2
(*Distance Balancing*) of Andrew Cross, Zhiyang He, Anand Natarajan,
Mario Szegedy, and Guanyu Zhu, *Quantum Locally Testable Code with Constant Soundness*
(`arXiv:2209.11405v3`), under standard Lean axioms:

1. **General line-graph distance balancing (Lemma 5.1 `\label{lem:oldpara}` and Lemma 5.2
   `\label{lem:oldsound}`, lines 614–621)**:
   - `lem_oldpara`: exact qubit count $|\iota_Q|(m + 1) + |\rho_X| m$, logical dimension
     invariance, unbalanced-to-balanced distance scaling (`distX = Q.distX`,
     `distZ = (m + 1) * Q.distZ`), and worst-case locality `w + 2`.
   - `hammingDistInf_cZ_lineDistBalancedCSS_le`, `hasSoundness_hZ_lineDistBalancedCSS`,
     `lem_oldsound`, and `lem_oldsound_of_hasOperatorSoundness`: general $\Omega(1 / \ell)$
     soundness preservation for any CSS code `Q`, in both componentwise and Definition 2.4
     operator-soundness forms.
2. **Gauge-fixed line-graph distance balancing (Corollary 5.3 `\label{thm:distbala}`, lines
   624–626)**:
   - `lineGaugeCorrection`, `lineGaugeCorrection_mem_cZ`,
     `hammingDistInf_cZ_lineDistBalancedCSS_gaugeFixed_le`,
     `hasSoundness_hZ_lineDistBalancedCSS_gaugeFixed`,
     `hasSoundness_hX_lineDistBalancedCSS_gaugeFixed`,
     `hasSoundness_lineDistBalancedCSS_gaugeFixed`, `thm_distbala`, and the non-degenerate
     intended-domain witness `lineDistBalancedCSS_gaugeFixed_rep2ParityCheck_witness`.

## Main declarations
* `Papers.arxiv_2209_11405.lem_oldpara`,
  `Papers.arxiv_2209_11405.hammingDistInf_cZ_lineDistBalancedCSS_le`,
  `Papers.arxiv_2209_11405.hasSoundness_hZ_lineDistBalancedCSS`,
  `Papers.arxiv_2209_11405.lem_oldsound`,
  `Papers.arxiv_2209_11405.lem_oldsound_of_hasOperatorSoundness`.
* `Papers.arxiv_2209_11405.lineGaugeCorrection`,
  `Papers.arxiv_2209_11405.hasSoundness_hZ_lineDistBalancedCSS_gaugeFixed`,
  `Papers.arxiv_2209_11405.hasSoundness_lineDistBalancedCSS_gaugeFixed`,
  `Papers.arxiv_2209_11405.thm_distbala`,
  `Papers.arxiv_2209_11405.lineDistBalancedCSS_gaugeFixed_rep2ParityCheck_witness`.

## Source correspondence
* `main.tex`:
  * Lemma 5.1 (`\label{lem:oldpara}`, lines 614–616): `lem_oldpara`.
  * Lemma 5.2 (`\label{lem:oldsound}`, lines 618–621): `hasSoundness_hZ_lineDistBalancedCSS`,
    `lem_oldsound`, `lem_oldsound_of_hasOperatorSoundness`.
  * Corollary 5.3 (`\label{thm:distbala}`, lines 624–626):
    `hasSoundness_hZ_lineDistBalancedCSS_gaugeFixed`,
    `hasSoundness_lineDistBalancedCSS_gaugeFixed`, `thm_distbala`.

## Formalization Notes
* **Corollary 5.3 (`\label{thm:distbala}`, `main.tex:625`, `arXiv:2209.11405v3`)**: The summary
  statement writes the physical qubit count as $N = n\ell + m(\ell - 1)$, omitting the factor of
  $2$ on $n\ell$ from the $2n$-qubit gauge-fixed base code $Q = \mathrm{CSS}([H, H], [I_n, I_n])$,
  whereas Lemma 5.1 (`main.tex:615`) states the exact count $N = 2n\ell + m(\ell - 1)$. See
  `errata_thm_newdistbala_qubit_count` in `Papers/arxiv_2209_11405/DistanceBalancing.lean` and
  `Papers/arxiv_2209_11405/README.md`.
-/

public section
noncomputable section
open Finset Function Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2209_11405

/-! ### Section 1: General Line-Graph Distance Balancing (Lemmas 5.1 and 5.2) -/

private lemma hammingNorm_eq_sum_ite' {α : Type*} [Fintype α] (u : α → ZMod 2) :
    hammingNorm u = ∑ a : α, if u a ≠ 0 then 1 else 0 := by
  simp [hammingNorm, Finset.card_filter]

private lemma vecMul_dupParityCheck {ρ ι : Type*} [Fintype ρ] (H : Matrix ρ ι (ZMod 2))
    (y : ρ → ZMod 2) (q : ι ⊕ ι) :
    (y ᵥ* dupParityCheck H) q = (Hᵀ *ᵥ y) (Sum.elim id id q) := by
  rw [dupParityCheck_def]
  rcases q with i | i <;> simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

private lemma add_transpose_lineReduce_mulVec_transpose_lineRep (m : ℕ)
    (w : Fin (m + 1) → ZMod 2) :
    w + (lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w) = fun _ ↦ w 0 := by
  ext u
  let eu : Fin (m + 1) → ZMod 2 := Pi.single u 1
  have hdot := congrArg (w ⬝ᵥ ·) (add_lineRepMatrix_mulVec_lineReduceMatrix m eu)
  have hlhs : w ⬝ᵥ (eu + lineRepMatrix m *ᵥ (lineReduceMatrix m *ᵥ eu)) =
      (w + (lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w)) u := by
    rw [Pi.add_apply, dotProduct_add, dotProduct_single_one, dotProduct_mulVec, dotProduct_mulVec,
      dotProduct_single_one, mulVec_transpose, mulVec_transpose]
  have hrhs : w ⬝ᵥ (fun v' : Fin (m + 1) ↦ if v' = 0 then ∑ u' : Fin (m + 1), eu u' else 0) =
      w 0 := by simp [eu, dotProduct]
  exact hlhs.symm.trans (hdot.trans hrhs)

section GeneralLineDistanceBalancing
variable {ρX ρZ ιQ : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ιQ]

/-- **Lemma 5.1 (`\label{lem:oldpara}`, `main.tex:614–616`)**: For any LDPC CSS code `Q` of
locality `w` and any `m : ℕ` ($\ell = m + 1$), `Q' = lineDistBalancedCSS Q m` has
$|\iota_Q|(m + 1) + |\rho_X| m$ physical qubits, logical dimension `Q.logicalDim`, distances
`Q.distX` and `(m + 1) * Q.distZ`, and worst-case locality at most `w + 2`. -/
theorem lem_oldpara {Q : CSSCode ρX ρZ ιQ} {w : ℕ} (hLoc : Q.HasLocalityLe w) (m : ℕ) :
    let Q' := lineDistBalancedCSS Q m
    Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) =
        Fintype.card ιQ * (m + 1) + Fintype.card ρX * m ∧
      Q'.logicalDim = Q.logicalDim ∧
      Q'.distX = Q.distX ∧
      Q'.distZ = (m + 1) * Q.distZ ∧
      Q'.HasLocalityLe (w + 2) := by
  rcases (CSSCode.hasLocalityLe_iff.mp hLoc) with ⟨hLocX, hLocZ⟩
  exact ⟨by simp [Fintype.card_sum, Fintype.card_prod],
    logicalDim_lineDistBalancedCSS Q m,
    distX_lineDistBalancedCSS Q m,
    distZ_lineDistBalancedCSS Q m,
    CSSCode.hasLocalityLe_iff.mpr (hasLocalityLe_lineDistBalancedCSS hLocX hLocZ m)⟩

/-- Anchor-averaged point-to-code distance bound for `(lineDistBalancedCSS Q m).cZ` on any CSS
code `Q`: $d(c, C_Z') \le \sum_{v_0} d(c_{v_0}, C_Z) + (m + 1) |(\partial_2^T c)_{\mathrm{inr}}|$.
-/
theorem hammingDistInf_cZ_lineDistBalancedCSS_le (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    TauCeti.hammingDistInf c ((lineDistBalancedCSS Q m).cZ : Set _) ≤
      (∑ v₀ : Fin (m + 1), TauCeti.hammingDistInf (sliceAt c v₀) (Q.cZ : Set _)) +
        (m + 1) * hammingNorm (fun p : ιQ × Fin m ↦
          ((lineDistBalancedCSS Q m).hZ *ᵥ c) (Sum.inr p)) := by
  let syn := (lineDistBalancedCSS Q m).hZ *ᵥ c
  let g : ιQ → Fin m → ZMod 2 := fun q j ↦ ((fun r ↦ c (Sum.inr (r, j))) ᵥ* Q.hX) q
  have hanchor : ∀ v₀ : Fin (m + 1),
      TauCeti.hammingDistInf c ((lineDistBalancedCSS Q m).cZ : Set _) ≤
        (m + 1) * TauCeti.hammingDistInf (sliceAt c v₀) (Q.cZ : Set _) +
          (m + 1) * hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) := fun v₀ ↦ by
    obtain ⟨x₀, hx₀, hx₀_dist⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf (sliceAt c v₀) ⟨0, Q.cZ.zero_mem⟩
    let cstar : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2 :=
      Sum.elim (fun p ↦ x₀ p.1 + ((lineReduceMatrix m)ᵀ *ᵥ g p.1) p.2 +
        ((lineReduceMatrix m)ᵀ *ᵥ g p.1) v₀) (fun p ↦ c (Sum.inr p))
    have hvec_cZ : ∀ u : Fin (m + 1), (fun q ↦ ((lineReduceMatrix m)ᵀ *ᵥ g q) u) ∈ Q.cZ :=
      fun u ↦ by
        have hEq : (fun q ↦ ((lineReduceMatrix m)ᵀ *ᵥ g q) u) =
            (fun r ↦ ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ c (Sum.inr (r, j))) u) ᵥ* Q.hX := by
          ext q
          simp only [g, Matrix.mulVec, Matrix.vecMul, dotProduct, transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hEq]
        exact Q.cXDual_le_cZ (by rw [CSSCode.cXDual_def]; exact Matrix.mem_generatedBy_iff.mpr ⟨_,
          rfl⟩)
    have hcstar_mem : cstar ∈ (lineDistBalancedCSS Q m).cZ := by
      rw [CSSCode.cZ_def, lineDistBalancedCSS_def, homologicalProductCSS_hZ,
        Matrix.mem_checkedBy_iff]
      ext (⟨sz, v⟩ | ⟨q, j⟩)
      · rw [homologicalCheckZ_mulVec_inl]
        have hmem : (fun q ↦ cstar (Sum.inl (q, v))) ∈ Q.cZ :=
          Q.cZ.add_mem (Q.cZ.add_mem hx₀ (hvec_cZ v)) (hvec_cZ v₀)
        rw [CSSCode.cZ_def, Matrix.mem_checkedBy_iff] at hmem
        exact congrFun hmem sz
      · rw [homologicalCheckZ_mulVec_inr]
        have hconst : (lineRepMatrix m)ᵀ *ᵥ
            (fun _ : Fin (m + 1) ↦ x₀ q + ((lineReduceMatrix m)ᵀ *ᵥ g q) v₀) = 0 := by
          ext k; simp [CharTwo.add_self_eq_zero]
        have hmul : (lineRepMatrix m)ᵀ *ᵥ ((lineReduceMatrix m)ᵀ *ᵥ g q) = g q := by
          rw [mulVec_mulVec, ← transpose_mul, lineReduceMatrix_mul_lineRepMatrix, transpose_one,
            one_mulVec]
        have hfun : (fun v ↦ cstar (Sum.inl (q, v))) =
            (fun _ : Fin (m + 1) ↦ x₀ q + ((lineReduceMatrix m)ᵀ *ᵥ g q) v₀) +
              (lineReduceMatrix m)ᵀ *ᵥ g q := by
          ext v; simp only [cstar, Sum.elim_inl, Pi.add_apply]; abel
        rw [hfun, mulVec_add, hconst, hmul, zero_add]
        exact CharTwo.add_self_eq_zero (g q j)
    refine (TauCeti.hammingDistInf_le hcstar_mem).trans ?_
    have hdiff : ∀ (q : ιQ) (v : Fin (m + 1)),
        c (Sum.inl (q, v)) + cstar (Sum.inl (q, v)) =
          (sliceAt c v₀ q + x₀ q) +
            (((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ syn (Sum.inr (q, j))) v +
              ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ syn (Sum.inr (q, j))) v₀) := fun q v ↦ by
      let w : Fin (m + 1) → ZMod 2 := fun u ↦ c (Sum.inl (q, u))
      have hv := congrFun (add_transpose_lineReduce_mulVec_transpose_lineRep m w) v
      have hv0 := congrFun (add_transpose_lineReduce_mulVec_transpose_lineRep m w) v₀
      dsimp at hv hv0
      have hw_diff : w v + w v₀ =
          ((lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w)) v +
            ((lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w)) v₀ := by
        have hsum : (w v + ((lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w)) v) +
            (w v₀ + ((lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w)) v₀) = 0 := by
          rw [hv, hv0, CharTwo.add_self_eq_zero]
        have hring : ∀ a b a' b' : ZMod 2, (a + b) + (a' + b') = 0 → a + a' = b + b' := by decide
        exact hring _ _ _ _ hsum
      have hsyn_q : (fun j ↦ syn (Sum.inr (q, j))) = (lineRepMatrix m)ᵀ *ᵥ w + g q := by
        ext j; simp [syn, lineDistBalancedCSS_def, homologicalCheckZ_mulVec_inr, w, g]
      rw [hsyn_q, mulVec_add, Pi.add_apply, Pi.add_apply, sliceAt_def]
      change w v + (x₀ q + ((lineReduceMatrix m)ᵀ *ᵥ g q) v + ((lineReduceMatrix m)ᵀ *ᵥ g q) v₀) =
        (w v₀ + x₀ q) +
          ((((lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w)) v +
              ((lineReduceMatrix m)ᵀ *ᵥ g q) v) +
            (((lineReduceMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ w)) v₀ +
              ((lineReduceMatrix m)ᵀ *ᵥ g q) v₀))
      have hring2 : ∀ a b x p1 p2 q1 q2 : ZMod 2, a + b = p1 + p2 →
          a + (x + q1 + q2) = (b + x) + ((p1 + q1) + (p2 + q2)) := by decide
      exact hring2 _ _ _ _ _ _ _ hw_diff
    have hpt : ∀ (q : ιQ) (v : Fin (m + 1)),
        (if c (Sum.inl (q, v)) + cstar (Sum.inl (q, v)) ≠ 0 then 1 else 0) ≤
          (if sliceAt c v₀ q + x₀ q ≠ 0 then 1 else 0) +
            hammingNorm (fun j ↦ syn (Sum.inr (q, j))) := fun q v ↦ by
      rw [hdiff q v]
      have h1 : ∀ a b : ZMod 2,
          (if a + b ≠ 0 then 1 else 0) ≤ (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
        decide
      have h2 : (if ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ syn (Sum.inr (q, j))) v +
            ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ syn (Sum.inr (q, j))) v₀ ≠ 0 then 1 else 0) ≤
          hammingNorm (fun j ↦ syn (Sum.inr (q, j))) := by
        split_ifs with h
        · refine Nat.succ_le_iff.mpr (hammingNorm_pos_iff.mpr fun hu ↦ h ?_)
          rw [hu, mulVec_zero]; simp
        · exact Nat.zero_le _
      exact (h1 _ _).trans (Nat.add_le_add_left h2 _)
    have hdist_eq : hammingDist c cstar = ∑ q : ιQ, ∑ v : Fin (m + 1),
        if c (Sum.inl (q, v)) + cstar (Sum.inl (q, v)) ≠ 0 then 1 else 0 := by
      rw [hammingDist_eq_hammingNorm, hammingNorm_eq_sum_ite', Fintype.sum_sum_type,
        Fintype.sum_prod_type]
      have hinr : (∑ p : ρX × Fin m, if (-c + cstar) (Sum.inr p) ≠ 0 then 1 else 0) = 0 := by
        simp [cstar, CharTwo.add_self_eq_zero]
      rw [hinr, add_zero]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [CharTwo.neg_eq]
    rw [hdist_eq, ← hx₀_dist]
    refine (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun v _ ↦ hpt q v).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
    have hx_eq : (∑ q : ιQ, if sliceAt c v₀ q + x₀ q ≠ 0 then 1 else 0) =
        hammingDist (sliceAt c v₀) x₀ := by
      rw [hammingDist_eq_hammingNorm, hammingNorm_eq_sum_ite']
      exact Finset.sum_congr rfl fun q _ ↦ by simp [CharTwo.neg_eq]
    have hsyn_eq : (∑ q : ιQ, hammingNorm (fun j ↦ syn (Sum.inr (q, j)))) =
        hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) := by
      simp [hammingNorm_eq_sum_ite', Fintype.sum_prod_type]
    rw [hx_eq, hsyn_eq]
  have hsum := Finset.sum_le_sum fun v₀ (_ : v₀ ∈ Finset.univ) ↦ hanchor v₀
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact Nat.le_of_mul_le_mul_left (hsum.trans_eq (mul_add (m + 1) _ _).symm) (Nat.succ_pos m)

/-- **General Lemma 5.2 ($Z$-check soundness)**: For ANY CSS code `Q : CSSCode ρX ρZ ιQ`, any
`m : ℕ`, and any `rZ ≥ 0` with `HasSoundness Q.hZ rZ`, `(lineDistBalancedCSS Q m).hZ` has
classical soundness `min (rZ * |ρZ| * (m + 1)) |ιQ| / (|ρZ| * (m + 1) + |ιQ| * m)`. -/
theorem hasSoundness_hZ_lineDistBalancedCSS {Q : CSSCode ρX ρZ ιQ} (m : ℕ) {rZ : ℝ}
    (hrZ : 0 ≤ rZ) (hZ : HasSoundness Q.hZ rZ) :
    HasSoundness (lineDistBalancedCSS Q m).hZ
      (min (rZ * (Fintype.card ρZ : ℝ) * (m + 1 : ℝ)) (Fintype.card ιQ : ℝ) /
        ((Fintype.card ρZ * (m + 1) + Fintype.card ιQ * m : ℕ) : ℝ)) := by
  rw [hasSoundness_iff]; intro c
  let Q' := lineDistBalancedCSS Q m
  let syn := Q'.hZ *ᵥ c
  have hcardZ : Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) =
      Fintype.card ρZ * (m + 1) + Fintype.card ιQ * m := by
    simp [Fintype.card_sum, Fintype.card_prod]
  rcases eq_or_ne (Fintype.card ρZ * (m + 1) + Fintype.card ιQ * m) 0 with h0 | hne
  · rw [hcardZ, h0]; simp only [CharP.cast_eq_zero, div_zero, mul_zero, zero_mul]; positivity
  have hcancel :
      min (rZ * (Fintype.card ρZ : ℝ) * (m + 1 : ℝ)) (Fintype.card ιQ : ℝ) /
          ((Fintype.card ρZ * (m + 1) + Fintype.card ιQ * m : ℕ) : ℝ) *
        (Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) : ℝ) =
      min (rZ * (Fintype.card ρZ : ℝ) * (m + 1 : ℝ)) (Fintype.card ιQ : ℝ) := by
    rw [hcardZ]; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hne)
  rw [hcancel]
  set A : ℝ := min (rZ * (Fintype.card ρZ : ℝ) * (m + 1 : ℝ)) (Fintype.card ιQ : ℝ)
  have hA0 : 0 ≤ A := le_min (by positivity) (Nat.cast_nonneg _)
  have hdist : (TauCeti.hammingDistInf c (Q'.hZ.checkedBy : Set _) : ℝ) ≤
      (∑ v₀ : Fin (m + 1), (TauCeti.hammingDistInf (sliceAt c v₀) (Q.cZ : Set _) : ℝ)) +
        (m + 1 : ℝ) * (hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) : ℝ) := by
    rw [← CSSCode.cZ_def]
    exact_mod_cast hammingDistInf_cZ_lineDistBalancedCSS_le Q m c
  have hsyn_decomp : (hammingNorm syn : ℝ) =
      (∑ v₀ : Fin (m + 1), (hammingNorm (Q.hZ *ᵥ sliceAt c v₀) : ℝ)) +
        (hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) : ℝ) := by
    have hnat : hammingNorm syn =
        (∑ v₀ : Fin (m + 1), hammingNorm (Q.hZ *ᵥ sliceAt c v₀)) +
          hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) := by
      rw [hammingNorm_eq_sum_ite' syn, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
      congr 1
      · refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        rw [hammingNorm_eq_sum_ite']
        exact Finset.sum_congr rfl fun sz _ ↦ by
          simp [syn, Q', lineDistBalancedCSS_def, homologicalCheckZ_mulVec_inl, sliceAt_def]
      · simp [hammingNorm_eq_sum_ite']
    exact_mod_cast hnat
  have hslice_sum : rZ * (Fintype.card ρZ : ℝ) *
        (∑ v₀ : Fin (m + 1), (TauCeti.hammingDistInf (sliceAt c v₀) (Q.cZ : Set _) : ℝ)) ≤
      (Fintype.card ιQ : ℝ) * (∑ v₀ : Fin (m + 1), (hammingNorm (Q.hZ *ᵥ sliceAt c v₀) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v₀ _ ↦ ?_
    rw [CSSCode.cZ_def]; exact (hasSoundness_iff.mp hZ) (sliceAt c v₀)
  have hterm1 : A * (∑ v₀ : Fin (m + 1),
      (TauCeti.hammingDistInf (sliceAt c v₀) (Q.cZ : Set _) : ℝ)) ≤
      (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) *
        (∑ v₀ : Fin (m + 1), (hammingNorm (Q.hZ *ᵥ sliceAt c v₀) : ℝ)) := by
    have hsum0 : 0 ≤ ∑ v₀ : Fin (m + 1),
        (TauCeti.hammingDistInf (sliceAt c v₀) (Q.cZ : Set _) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : A ≤ _) hsum0
    have h2 := mul_le_mul_of_nonneg_left hslice_sum (by positivity : 0 ≤ (m + 1 : ℝ))
    linarith
  have hterm2 : A * ((m + 1 : ℝ) * (hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) : ℝ)) ≤
      (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) *
        (hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right _ _ : A ≤ _) (by positivity :
      0 ≤ (m + 1 : ℝ) * (hammingNorm (fun p : ιQ × Fin m ↦ syn (Sum.inr p)) : ℝ))
    linarith
  have hcardQ : (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) ≤
      (Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ρX)) (Nat.cast_nonneg (α := ℝ) m)]
  have hmul := mul_le_mul_of_nonneg_left hdist hA0
  rw [mul_add] at hmul
  have hsum_bound : A * (TauCeti.hammingDistInf c (Q'.hZ.checkedBy : Set _) : ℝ) ≤
      (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) * (hammingNorm syn : ℝ) := by
    rw [hsyn_decomp, mul_add]
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hcardQ (Nat.cast_nonneg (α := ℝ) (hammingNorm syn))
  exact hsum_bound.trans hfinal

/-- **Lemma 5.2 (`\label{lem:oldsound}`, `main.tex:619–621`)**: For any CSS code `Q` with
componentwise soundness `R` (`0 ≤ R ≤ 2`) and any `m : ℕ`, `Q' = lineDistBalancedCSS Q m` has
$X$-check soundness `sX = R / (2 * (m + 1))`, $Z$-check soundness
`sZ = min (R * |ρZ| * (m + 1)) |ιQ| / (|ρZ| * (m + 1) + |ιQ| * m)`, componentwise soundness
`min sX sZ`, and Definition 2.4 operator soundness
`min (sX * |ρX'|) (sZ * |ρZ'|) / (|ρX'| + |ρZ'|)`. -/
theorem lem_oldsound {Q : CSSCode ρX ρZ ιQ} (m : ℕ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR2 : R ≤ 2) (hQ : Q.HasSoundness R) :
    let Q' := lineDistBalancedCSS Q m
    let sX : ℝ := R / (2 * (m + 1 : ℝ))
    let sZ : ℝ :=
      min (R * (Fintype.card ρZ : ℝ) * (m + 1 : ℝ)) (Fintype.card ιQ : ℝ) /
        ((Fintype.card ρZ * (m + 1) + Fintype.card ιQ * m : ℕ) : ℝ)
    HasSoundness Q'.hX sX ∧
      HasSoundness Q'.hZ sZ ∧
      Q'.HasSoundness (min sX sZ) ∧
      Q'.HasOperatorSoundness
        (min (sX * (Fintype.card (ρX × Fin (m + 1)) : ℝ))
            (sZ * (Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) : ℝ)) /
          ((Fintype.card (ρX × Fin (m + 1)) +
            Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) : ℕ) : ℝ)) := by
  rcases CSSCode.hasSoundness_iff.mp hQ with ⟨hQX, hQZ⟩
  have hX := hasSoundness_hX_lineDistBalancedCSS m hR0 hR2 hQX
  have hZ := hasSoundness_hZ_lineDistBalancedCSS m hR0 hQZ
  exact ⟨hX, hZ,
    CSSCode.hasSoundness_iff.mpr ⟨hX.mono (min_le_left _ _), hZ.mono (min_le_right _ _)⟩,
    hasOperatorSoundness_min_div hX hZ⟩

/-- **Lemma 5.2 (Operator-soundness form)**: If `Q` has Definition 2.4 operator soundness `R`
(`0 ≤ R ≤ 2`), then `lineDistBalancedCSS Q m` satisfies the full soundness conclusion of
`lem_oldsound`. -/
theorem lem_oldsound_of_hasOperatorSoundness {Q : CSSCode ρX ρZ ιQ} (m : ℕ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR2 : R ≤ 2) (hOp : Q.HasOperatorSoundness R) :
    let Q' := lineDistBalancedCSS Q m
    let sX : ℝ := R / (2 * (m + 1 : ℝ))
    let sZ : ℝ :=
      min (R * (Fintype.card ρZ : ℝ) * (m + 1 : ℝ)) (Fintype.card ιQ : ℝ) /
        ((Fintype.card ρZ * (m + 1) + Fintype.card ιQ * m : ℕ) : ℝ)
    HasSoundness Q'.hX sX ∧
      HasSoundness Q'.hZ sZ ∧
      Q'.HasSoundness (min sX sZ) ∧
      Q'.HasOperatorSoundness
        (min (sX * (Fintype.card (ρX × Fin (m + 1)) : ℝ))
            (sZ * (Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) : ℝ)) /
          ((Fintype.card (ρX × Fin (m + 1)) +
            Fintype.card ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m)) : ℕ) : ℝ)) :=
  lem_oldsound m hR0 hR2 (Q.hasSoundness_of_hasOperatorSoundness hR0 hOp).1

end GeneralLineDistanceBalancing

/-! ### Section 2: Gauge-Fixed Line-Graph Distance Balancing (Corollary 5.3) -/

section LineDistanceBalancing
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- The corrected 1-chain $(a^*, b^*, y) \in \ker \partial_2^T$ for `lineDistBalancedCSS
(gaugeFixedCSSCode H) m` constructed by keeping `y` and slice-`0` coordinate `a (i, 0)` fixed and
integrating `Hᵀ y` along the line graph via `(lineReduceMatrix m)ᵀ`. -/
def lineGaugeCorrection (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) :
    ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2
  | Sum.inr p => c (Sum.inr p)
  | Sum.inl (q, v) =>
    let i := Sum.elim id id q
    c (Sum.inl (Sum.inl i, 0)) +
      ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ (Hᵀ *ᵥ fun r ↦ c (Sum.inr (r, j))) i) v

/-- `lineGaugeCorrection H m c` lies in `(lineDistBalancedCSS (gaugeFixedCSSCode H) m).cZ`. -/
theorem lineGaugeCorrection_mem_cZ (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) :
    lineGaugeCorrection H m c ∈ (lineDistBalancedCSS (gaugeFixedCSSCode H) m).cZ := by
  rw [CSSCode.cZ_def, lineDistBalancedCSS_def, homologicalProductCSS_hZ, Matrix.mem_checkedBy_iff]
  ext (⟨i, v⟩ | ⟨q, j⟩)
  · rw [homologicalCheckZ_mulVec_inl, gaugeFixedCSSCode_hZ, idDupParityCheck_mulVec]
    change lineGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) +
      lineGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) = 0
    dsimp [lineGaugeCorrection]
    exact CharTwo.add_self_eq_zero _
  · rw [homologicalCheckZ_mulVec_inr, gaugeFixedCSSCode_hX]
    let i := Sum.elim id id q
    have hconst : ((lineRepMatrix m)ᵀ *ᵥ fun _ : Fin (m + 1) ↦ c (Sum.inl (Sum.inl i, 0))) = 0 := by
      ext k; simp [CharTwo.add_self_eq_zero]
    have hmul : (lineRepMatrix m)ᵀ *ᵥ
        ((lineReduceMatrix m)ᵀ *ᵥ fun k ↦ (Hᵀ *ᵥ fun r ↦ c (Sum.inr (r, k))) i) =
        fun k ↦ (Hᵀ *ᵥ fun r ↦ c (Sum.inr (r, k))) i := by
      rw [mulVec_mulVec, ← transpose_mul, lineReduceMatrix_mul_lineRepMatrix, transpose_one,
        one_mulVec]
    change ((lineRepMatrix m)ᵀ *ᵥ ((fun _ : Fin (m + 1) ↦ c (Sum.inl (Sum.inl i, 0))) +
        ((lineReduceMatrix m)ᵀ *ᵥ fun k ↦ (Hᵀ *ᵥ fun r ↦ c (Sum.inr (r, k))) i))) j +
      ((fun r ↦ c (Sum.inr (r, j))) ᵥ* dupParityCheck H) q = 0
    rw [mulVec_add, hconst, hmul, zero_add, vecMul_dupParityCheck, CharTwo.add_self_eq_zero]

private lemma ite_transpose_lineReduceMatrix_mulVec_le (m : ℕ) (u : Fin m → ZMod 2)
    (v : Fin (m + 1)) :
    (if ((lineReduceMatrix m)ᵀ *ᵥ u) v ≠ 0 then 1 else 0) ≤
      ∑ j : Fin m, if u j ≠ 0 then 1 else 0 := by
  rw [← hammingNorm_eq_sum_ite' u]
  split_ifs with h
  · refine Nat.succ_le_iff.mpr (hammingNorm_pos_iff.mpr fun hu ↦ h ?_)
    rw [hu, mulVec_zero]; rfl
  · exact Nat.zero_le _

/-- Point-to-code distance bound for `(lineDistBalancedCSS (gaugeFixedCSSCode H) m).cZ`:
$d(c, \ker \partial_2^T) \le 2(m + 1) |\partial_2^T(c)|$. -/
theorem hammingDistInf_cZ_lineDistBalancedCSS_gaugeFixed_le (H : Matrix ρ ι (ZMod 2)) (m : ℕ)
    (c : ((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m) → ZMod 2) :
    TauCeti.hammingDistInf c ((lineDistBalancedCSS (gaugeFixedCSSCode H) m).cZ : Set _) ≤
      2 * (m + 1) * hammingNorm ((lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) := by
  refine (TauCeti.hammingDistInf_le (lineGaugeCorrection_mem_cZ H m c)).trans ?_
  let syn := (lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c
  have hdiff_inl : ∀ (i : ι) (v : Fin (m + 1)),
      c (Sum.inl (Sum.inl i, v)) + lineGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) =
        ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ syn (Sum.inr (Sum.inl i, j))) v := fun i v ↦ by
    have hwv := congrFun (add_transpose_lineReduce_mulVec_transpose_lineRep m
      (fun u ↦ c (Sum.inl (Sum.inl i, u)))) v
    dsimp at hwv
    have h0 : c (Sum.inl (Sum.inl i, v)) + c (Sum.inl (Sum.inl i, 0)) =
        ((lineReduceMatrix m)ᵀ *ᵥ
          ((lineRepMatrix m)ᵀ *ᵥ fun u ↦ c (Sum.inl (Sum.inl i, u)))) v := by
      rw [← hwv, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    change c (Sum.inl (Sum.inl i, v)) +
        (c (Sum.inl (Sum.inl i, 0)) +
          ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ (Hᵀ *ᵥ fun r ↦ c (Sum.inr (r, j))) i) v) =
      ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ syn (Sum.inr (Sum.inl i, j))) v
    rw [← add_assoc, h0, ← Pi.add_apply, ← mulVec_add]
    congr 2; ext j
    simp only [syn, lineDistBalancedCSS_def, homologicalProductCSS_hZ,
      homologicalCheckZ_mulVec_inr, gaugeFixedCSSCode_hX, vecMul_dupParityCheck, Sum.elim_inl,
      id_eq, Pi.add_apply]
  have hdiff_inr : ∀ (i : ι) (v : Fin (m + 1)),
      c (Sum.inl (Sum.inr i, v)) + lineGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) =
        ((lineReduceMatrix m)ᵀ *ᵥ fun j ↦ syn (Sum.inr (Sum.inl i, j))) v +
          syn (Sum.inl (i, v)) := fun i v ↦ by
    have heq : lineGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) =
        lineGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) := by rfl
    rw [heq, ← hdiff_inl i v]
    simp only [syn, lineDistBalancedCSS_def, homologicalProductCSS_hZ,
      homologicalCheckZ_mulVec_inl, gaugeFixedCSSCode_hZ, idDupParityCheck_mulVec, Pi.add_apply,
      Function.comp_apply]
    have hring : ∀ a b g : ZMod 2, b + g = (a + g) + (a + b) := by decide
    exact hring _ _ _
  have hdist_eq : hammingDist c (lineGaugeCorrection H m c) =
      ∑ i : ι, ∑ v : Fin (m + 1),
        ((if c (Sum.inl (Sum.inl i, v)) +
            lineGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) ≠ 0 then 1 else 0) +
          (if c (Sum.inl (Sum.inr i, v)) +
            lineGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) ≠ 0 then 1 else 0)) := by
    rw [hammingDist_eq_hammingNorm, hammingNorm_eq_sum_ite', Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hinr : (∑ p : ρ × Fin m,
        if (-c + lineGaugeCorrection H m c) (Sum.inr p) ≠ 0 then 1 else 0) = 0 := by
      simp [lineGaugeCorrection, CharTwo.add_self_eq_zero]
    rw [hinr, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [CharTwo.neg_eq]
  rw [hdist_eq]
  have hpt : ∀ (i : ι) (v : Fin (m + 1)),
      (if c (Sum.inl (Sum.inl i, v)) +
          lineGaugeCorrection H m c (Sum.inl (Sum.inl i, v)) ≠ 0 then 1 else 0) +
        (if c (Sum.inl (Sum.inr i, v)) +
          lineGaugeCorrection H m c (Sum.inl (Sum.inr i, v)) ≠ 0 then 1 else 0) ≤
      2 * (∑ j : Fin m, if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0) +
        (if syn (Sum.inl (i, v)) ≠ 0 then 1 else 0) := fun i v ↦ by
    rw [hdiff_inl, hdiff_inr]
    have h2 := ite_transpose_lineReduceMatrix_mulVec_le m
      (fun j ↦ syn (Sum.inr (Sum.inl i, j))) v
    have hpt2 : ∀ a b : ZMod 2,
        (if a ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) ≤
          2 * (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by decide
    exact (hpt2 _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) _)
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦ hpt i v).trans ?_
  rw [hammingNorm_eq_sum_ite' syn, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have h1 :
      (∑ i : ι, (m + 1) * (2 * ∑ j : Fin m, if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0)) =
      2 * (m + 1) * ∑ i : ι, ∑ j : Fin m, if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, add_comm]
  have h2 :
      (∑ i : ι, ∑ v : Fin (m + 1), if syn (Sum.inl (i, v)) ≠ 0 then 1 else 0) ≤
      2 * (m + 1) * ∑ i : ι, ∑ v : Fin (m + 1), if syn (Sum.inl (i, v)) ≠ 0 then 1 else 0 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h3 :
      2 * (m + 1) * (∑ i : ι, ∑ j : Fin m, if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0) ≤
      2 * (m + 1) * ((∑ i : ι, ∑ j : Fin m, if syn (Sum.inr (Sum.inl i, j)) ≠ 0 then 1 else 0) +
        ∑ i : ι, ∑ j : Fin m, if syn (Sum.inr (Sum.inr i, j)) ≠ 0 then 1 else 0) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  exact (Nat.add_le_add h2 h3).trans_eq (mul_add (2 * (m + 1)) _ _).symm

/-- `(lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ` has classical soundness
$1 / (3(m + 1)) = \Omega(1 / \ell)$. -/
theorem hasSoundness_hZ_lineDistBalancedCSS_gaugeFixed (H : Matrix ρ ι (ZMod 2)) (m : ℕ) :
    HasSoundness (lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ (1 / (3 * (m + 1 : ℝ))) := by
  rw [hasSoundness_iff]; intro c
  have hdist :
      (TauCeti.hammingDistInf c
        ((lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ.checkedBy : Set _) : ℝ) ≤
      2 * (m + 1 : ℝ) * (hammingNorm ((lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) : ℝ) :=
    by
      rw [← CSSCode.cZ_def]
      exact_mod_cast hammingDistInf_cZ_lineDistBalancedCSS_gaugeFixed_le H m c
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
  have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hmul1 := mul_le_mul_of_nonneg_left hdist
    (by positivity : 0 ≤ (1 / (3 * (m + 1 : ℝ))) *
      (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ))
  have hcancel :
      (1 / (3 * (m + 1 : ℝ))) * (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ) *
        (2 * (m + 1 : ℝ) *
          (hammingNorm ((lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) : ℝ)) =
      2 * (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ) *
        ((hammingNorm ((lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) : ℝ) / 3) := by
    field_simp
  have hmul2 := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤
      (hammingNorm ((lineDistBalancedCSS (gaugeFixedCSSCode H) m).hZ *ᵥ c) : ℝ) / 3)
  linarith

/-- If `0 ≤ r ≤ 1` and `H` has classical soundness `r`, then
`(lineDistBalancedCSS (gaugeFixedCSSCode H) m).hX` has classical soundness $r / (m + 1)$. -/
theorem hasSoundness_hX_lineDistBalancedCSS_gaugeFixed {H : Matrix ρ ι (ZMod 2)} (m : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hH : HasSoundness H r) :
    HasSoundness (lineDistBalancedCSS (gaugeFixedCSSCode H) m).hX (r / (m + 1 : ℝ)) := by
  have h := hasSoundness_hX_lineDistBalancedCSS (Q := gaugeFixedCSSCode H) m (R := 2 * r)
    (by linarith) (by linarith) (by rw [gaugeFixedCSSCode_hX]; exact hasSoundness_dupParityCheck hH)
  have hEq : (2 * r) / (2 * (m + 1 : ℝ)) = r / (m + 1 : ℝ) := by
    have : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    field_simp
  rwa [hEq] at h

/-- If `0 ≤ r ≤ 1` and `H` has classical soundness `r`, then
`lineDistBalancedCSS (gaugeFixedCSSCode H) m` has quantum soundness
$\min(r / (m + 1), 1 / (3(m + 1)))$. -/
theorem hasSoundness_lineDistBalancedCSS_gaugeFixed {H : Matrix ρ ι (ZMod 2)} (m : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hH : HasSoundness H r) :
    (lineDistBalancedCSS (gaugeFixedCSSCode H) m).HasSoundness
      (min (r / (m + 1 : ℝ)) (1 / (3 * (m + 1 : ℝ)))) := by
  rw [CSSCode.hasSoundness_iff]
  exact ⟨(hasSoundness_hX_lineDistBalancedCSS_gaugeFixed m hr0 hr1 hH).mono (min_le_left _ _),
    (hasSoundness_hZ_lineDistBalancedCSS_gaugeFixed H m).mono (min_le_right _ _)⟩

/-- **Corollary 5.3 (`\label{thm:distbala}`, `main.tex:624–626`)**: For an $[n, k, d]$ classical
LDPC LTC `H` with soundness `r` (`0 ≤ r ≤ 1`), locality `w ≥ 1`, and `0 < k`,
`Q' = lineDistBalancedCSS (gaugeFixedCSSCode H) m` has $2n(m + 1) + |\rho| m$ physical qubits,
logical dimension $k$, balanced distances $d_Z = d(\ker H)$, $d_X = 2(m + 1)$, and
`minDist = min d (2 * (m + 1))`, worst-case locality at most $2w + 2$, componentwise quantum
soundness $\min(r / (m + 1), 1 / (3(m + 1)))$, and Definition 2.4 operator soundness. -/
theorem thm_distbala {H : Matrix ρ ι (ZMod 2)} {r : ℝ} {w m : ℕ}
    (hLTC : IsLDPCClassicalLTC H r w) (hk : 0 < Module.finrank (ZMod 2) H.checkedBy)
    (hw : 1 ≤ w) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let Q' := lineDistBalancedCSS (gaugeFixedCSSCode H) m
    Fintype.card (((ι ⊕ ι) × Fin (m + 1)) ⊕ (ρ × Fin m)) =
        2 * Fintype.card ι * (m + 1) + Fintype.card ρ * m ∧
      Q'.logicalDim = Module.finrank (ZMod 2) H.checkedBy ∧
      Q'.distX = (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist ∧
      Q'.distZ = 2 * (m + 1) ∧
      Q'.minDist = min (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist (2 * (m + 1)) ∧
      Q'.HasLocalityLe (2 * w + 2) ∧
      Q'.HasSoundness (min (r / (m + 1 : ℝ)) (1 / (3 * (m + 1 : ℝ)))) ∧
      Q'.HasOperatorSoundness
        (min ((r / (m + 1 : ℝ)) * (Fintype.card (ρ × Fin (m + 1)) : ℝ))
            ((1 / (3 * (m + 1 : ℝ))) *
              (Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℝ)) /
          ((Fintype.card (ρ × Fin (m + 1)) +
            Fintype.card ((ι × Fin (m + 1)) ⊕ ((ι ⊕ ι) × Fin m)) : ℕ) : ℝ)) := by
  rcases (isLDPCClassicalLTC_iff.mp hLTC) with ⟨hLoc, hSound⟩
  have hLocX : HasLocalityLe (gaugeFixedCSSCode H).hX (2 * w) := by
    rw [gaugeFixedCSSCode_hX]; exact hasLocalityLe_dupParityCheck hLoc
  have hLocZ : HasLocalityLe (gaugeFixedCSSCode H).hZ (2 * w) := by
    rw [gaugeFixedCSSCode_hZ]; exact hasLocalityLe_idDupParityCheck.mono (by omega)
  have hX := hasSoundness_hX_lineDistBalancedCSS_gaugeFixed m hr0 hr1 hSound
  have hZ := hasSoundness_hZ_lineDistBalancedCSS_gaugeFixed H m
  refine ⟨card_qubits_distBalanced_gaugeFixed m, ?_, ?_, ?_, ?_, ?_,
    hasSoundness_lineDistBalancedCSS_gaugeFixed m hr0 hr1 hSound,
    hasOperatorSoundness_min_div hX hZ⟩
  · rw [logicalDim_lineDistBalancedCSS, logicalDim_gaugeFixedCSSCode]
  · rw [distX_lineDistBalancedCSS, distX_gaugeFixedCSSCode hk]
  · rw [distZ_lineDistBalancedCSS, distZ_gaugeFixedCSSCode hk, mul_comm]
  · rw [CSSCode.minDist_def, distX_lineDistBalancedCSS, distX_gaugeFixedCSSCode hk,
      distZ_lineDistBalancedCSS, distZ_gaugeFixedCSSCode hk, mul_comm]
  · rw [CSSCode.hasLocalityLe_iff]
    exact hasLocalityLe_lineDistBalancedCSS hLocX hLocZ m

end LineDistanceBalancing

/-- Non-degenerate intended-domain witness of `thm_distbala` on `rep2ParityCheck` with `m = 1`
($\ell = 2$): `lineDistBalancedCSS (gaugeFixedCSSCode rep2ParityCheck) 1` is a 9-qubit LDPC QLTC
with logical dimension `1`, balanced distances `distX ≥ 2` and `distZ = 4`, locality `≤ 6`,
componentwise soundness `1 / 6`, and Definition 2.4 operator soundness `1 / 10`. -/
theorem lineDistBalancedCSS_gaugeFixed_rep2ParityCheck_witness :
    let Q' := lineDistBalancedCSS (gaugeFixedCSSCode rep2ParityCheck) 1
    Fintype.card (((Fin 2 ⊕ Fin 2) × Fin 2) ⊕ (Fin 1 × Fin 1)) = 9 ∧
      Q'.logicalDim = 1 ∧
      2 ≤ Q'.distX ∧
      Q'.distZ = 4 ∧
      Q'.HasLocalityLe 6 ∧
      Q'.HasSoundness (1 / 6) ∧
      Q'.HasOperatorSoundness (1 / 10) := by
  have hk : 0 < Module.finrank (ZMod 2) rep2ParityCheck.checkedBy := by
    rw [finrank_checkedBy_rep2ParityCheck]; decide
  have hLTC1 : IsLDPCClassicalLTC rep2ParityCheck 1 2 :=
    isLDPCClassicalLTC_iff.mpr
      ⟨(isLDPCClassicalLTC_iff.mp isLDPCClassicalLTC_rep2ParityCheck).1,
        hasSoundness_rep2ParityCheck.mono (by norm_num)⟩
  have hthm := thm_distbala hLTC1 hk (m := 1) (by decide) (by norm_num) (by norm_num)
  have hSound : (lineDistBalancedCSS (gaugeFixedCSSCode rep2ParityCheck) 1).HasSoundness
      (1 / 6) := by
    have h := hthm.2.2.2.2.2.2.1
    have hval : min ((1 : ℝ) / ((1 : ℕ) + 1 : ℝ)) (1 / (3 * ((1 : ℕ) + 1 : ℝ))) = 1 / 6 := by
      norm_num
    rwa [hval] at h
  have hOp : (lineDistBalancedCSS (gaugeFixedCSSCode rep2ParityCheck) 1).HasOperatorSoundness
      (1 / 10) := by
    have h := hthm.2.2.2.2.2.2.2
    have hval :
        min (((1 : ℝ) / ((1 : ℕ) + 1 : ℝ)) * (Fintype.card (Fin 1 × Fin 2) : ℝ))
            ((1 / (3 * ((1 : ℕ) + 1 : ℝ))) *
              (Fintype.card ((Fin 2 × Fin 2) ⊕ ((Fin 2 ⊕ Fin 2) × Fin 1)) : ℝ)) /
          ((Fintype.card (Fin 1 × Fin 2) +
            Fintype.card ((Fin 2 × Fin 2) ⊕ ((Fin 2 ⊕ Fin 2) × Fin 1)) : ℕ) : ℝ) = 1 / 10 := by
      norm_num [Fintype.card_sum, Fintype.card_prod]
    rwa [hval] at h
  refine ⟨by decide, ?_, ?_, hthm.2.2.2.1, hthm.2.2.2.2.2.1, hSound, hOp⟩
  · rw [hthm.2.1, finrank_checkedBy_rep2ParityCheck]
  · rw [hthm.2.2.1]; exact two_le_hammingMinDist_checkedBy_rep2ParityCheck

end Papers.arxiv_2209_11405
