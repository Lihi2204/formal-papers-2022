module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sibaprasad Barik, Bappa Bisai, "A
   generalization of Ando's dilation, and isometric dilations for a class of tuples of
   $q$-commuting contractions", arXiv:2210.10617, https://arxiv.org/abs/2210.10617. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10617.Defs
public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# $q$-Fuglede–Putnam Lemma, $q$-Commutation Identities, and Brehmer Reduction

This module formalizes the $q$-commuting Fuglede–Putnam lemma, algebraic $q$-commutativity
identities for ordered subset products, diagonal convergence of doubly antitone arrays, and the
SOT tail-limit co-isometry reduction for tuples in $\mathfrak{B}^{q,n}(\mathcal{H})$ from
`arXiv:2210.10617v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_10617.qFugledePutnam`: the $q$-commuting Fuglede–Putnam theorem via a
  $2 \times 2$ block operator on $H \oplus H$.
- `Papers.arxiv_2210_10617.isQCommuting_adjoint`,
  `Papers.arxiv_2210_10617.exists_unitary_scalar_comp_orderedSubsetProd`,
  `Papers.arxiv_2210_10617.exists_unitary_scalar_comp_orderedSubsetProd_pow`,
  `Papers.arxiv_2210_10617.orderedSubsetProd_pow_comp_adjoint_conj`,
  `Papers.arxiv_2210_10617.exists_unitary_scalar_erase_orderedSubsetProd`,
  `Papers.arxiv_2210_10617.orderedSubsetProd_comp_adjoint_le_single`,
  `Papers.arxiv_2210_10617.exists_unitary_scalar_orderedSubsetProd_comm`,
  `Papers.arxiv_2210_10617.norm_orderedSubsetProd_adjoint_pow_comm`,
  `Papers.arxiv_2210_10617.exists_unitary_scalar_orderedSubsetProd_union`,
  `Papers.arxiv_2210_10617.norm_orderedSubsetProd_union_adjoint_pow`,
  `Papers.arxiv_2210_10617.antitone_norm_orderedSubsetProd_adjoint_pow_sq`:
  $q$-commutation identities for adjoints, ordered subset products, powers, and disjoint unions.
- `Papers.arxiv_2210_10617.antitone_diag_tendsto`: diagonal limit lemma for doubly antitone
  nonnegative arrays.
- `Papers.arxiv_2210_10617.brehmerTailSeq`, `Papers.arxiv_2210_10617.brehmerTailLimit`,
  `Papers.arxiv_2210_10617.brehmerReductionOp`,
  `Papers.arxiv_2210_10617.brehmerReductionSpace`,
  `Papers.arxiv_2210_10617.brehmerReductionToSpace`,
  `Papers.arxiv_2210_10617.brehmerReducedTuple`,
  `Papers.arxiv_2210_10617.subtupleSzegoInv_brehmerReducedTuple_nonneg`: the SOT tail-limit
  reduction turning a tuple in $\mathfrak{B}^{q,n}(\mathcal{H})$ into a $q$-commuting contraction
  tuple whose $\overline{G}$-coordinates are co-isometries and whose $G$-subtuple preserves Szegő
  positivity.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Lemma 3.6 (`\label{fug-put}`, lines 810–825): `qFugledePutnam`.
  - Lemma 3.8 (`\label{tilde}`, lines 916–946): `brehmerTailSeq`, `brehmerTailLimit`,
    `brehmerReductionOp`, `brehmerReductionSpace`, `brehmerReductionToSpace`,
    `brehmerReducedTuple`, `norm_brehmerReducedTuple_le_one`,
    `adjoint_brehmerReducedTuple_apply_toSpace`, `isometry_adjoint_brehmerReducedTuple`,
    `isQCommuting_brehmerReducedTuple`.
  - Theorem 3.9 setup (lines 972–978): `subtupleSzegoInv_brehmerReducedTuple_nonneg`,
    `tendsto_norm_orderedSubsetProd_adjoint_pow_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section QFugledePutnam

/-- **The $q$-commuting Fuglede–Putnam theorem**: if $N$ is a normal bounded operator on a complex
Hilbert space $H$ and $X \in \mathcal{B}(H)$ satisfies $X N = q N X$ for some $q \in \mathbb{C}$,
then $X N^* = \overline{q} N^* X$. -/
theorem qFugledePutnam {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N X : H →L[ℂ] H} {q : ℂ} (hN : IsStarNormal N)
    (hcomm : X ∘L N = q • (N ∘L X)) :
    X ∘L N† = starRingEnd ℂ q • (N† ∘L X) := by
  let e : (H × H) →L[ℂ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap
  let fstL := WithLp.fstL 2 ℂ H H
  let sndL := WithLp.sndL 2 ℂ H H
  let A : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    e ∘L (0 : WithLp 2 (H × H) →L[ℂ] H).prod (X ∘L fstL)
  let B : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    e ∘L (N ∘L fstL).prod ((q • N) ∘L sndL)
  let Badj : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    e ∘L ((N†) ∘L fstL).prod ((starRingEnd ℂ q • (N†)) ∘L sndL)
  have hA_apply (x : WithLp 2 (H × H)) : A x = WithLp.toLp 2 (0, X x.fst) := rfl
  have hB_apply (x : WithLp 2 (H × H)) : B x = WithLp.toLp 2 (N x.fst, q • N x.snd) := rfl
  have hBadj_apply (x : WithLp 2 (H × H)) :
      Badj x = WithLp.toLp 2 ((N†) x.fst, starRingEnd ℂ q • (N†) x.snd) := rfl
  have hB_adj : B† = Badj := by
    symm
    refine (eq_adjoint_iff Badj B).mpr fun x y ↦ ?_
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hBadj_apply, hB_apply]
    simp only [adjoint_inner_left, inner_smul_left, inner_smul_right, Complex.conj_conj]
    rfl
  have hB_normal : IsStarNormal B := by
    rw [isStarNormal_iff]
    change B† ∘L B = B ∘L B†
    rw [hB_adj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [comp_apply, hB_apply, hBadj_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    refine congr_arg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · exact congr_arg (fun T : H →L[ℂ] H ↦ T x.fst) hN.star_comm_self
    · have hN_snd : (N†) (N x.snd) = N ((N†) x.snd) :=
        congr_arg (fun T : H →L[ℂ] H ↦ T x.snd) hN.star_comm_self
      rw [map_smul, map_smul, smul_smul, smul_smul, mul_comm (starRingEnd ℂ q) q, hN_snd]
  have hAB_comm : Commute A B := by
    change A ∘L B = B ∘L A
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [comp_apply, hA_apply, hB_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    refine congr_arg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · simp
    · exact congr_arg (fun T : H →L[ℂ] H ↦ T x.fst) hcomm
  have hAB_adj : A ∘L B† = B† ∘L A := IsStarNormal.commute_star_right hB_normal hAB_comm
  rw [hB_adj] at hAB_adj
  ext u
  have hu := congr_arg (fun z : WithLp 2 (H × H) ↦ z.snd)
    (congr_arg (fun T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) ↦ T (WithLp.toLp 2 (u, 0)))
      hAB_adj)
  simpa [comp_apply, hA_apply, hBadj_apply] using hu

end QFugledePutnam

section QCommutingAlgebra

private lemma one_comp' {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : (1 : H →L[ℂ] H) ∘L A = A :=
  one_mul A

private lemma comp_one' {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : A ∘L (1 : H →L[ℂ] H) = A :=
  mul_one A

private lemma adjoint_one' {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ((1 : H →L[ℂ] H)†) = 1 :=
  star_one (H →L[ℂ] H)

private lemma adjoint_pow_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (m : ℕ) : (A ^ m)† = (A†) ^ m :=
  star_pow A m

private lemma adjoint_smul' {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (A : H →L[ℂ] H) :
    (c • A)† = starRingEnd ℂ c • (A†) := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint, Complex.star_def]

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma one_sub_self_comp_adjoint_nonneg_of_norm_le_one {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ‖A‖ ≤ 1) : 0 ≤ (1 : H →L[ℂ] H) - A ∘L A† := by
  have hsa : IsSelfAdjoint ((1 : H →L[ℂ] H) - A ∘L A†) :=
    (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub (isPositive_self_comp_adjoint A).isSelfAdjoint
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩)
  have hnx : ‖(A†) x‖ ≤ ‖x‖ := by
    have hadj : ‖A†‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
    exact ((A†).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hadj ▸ hA))
  have hsq : ‖(A†) x‖ ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnx
  have heval : ((1 : H →L[ℂ] H) - A ∘L A†).reApplyInnerSelf x = ‖x‖ ^ 2 - ‖(A†) x‖ ^ 2 := by
    change RCLike.re ⟪x - A ((A†) x), x⟫_ℂ = _
    rw [inner_sub_left, ← adjoint_inner_right A ((A†) x) x, map_sub,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [heval]
  linarith

private lemma self_comp_adjoint_le_one_of_norm_le_one {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ‖A‖ ≤ 1) : A ∘L A† ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ← nonneg_iff_isPositive]
  exact one_sub_self_comp_adjoint_nonneg_of_norm_le_one hA

/-- Taking pointwise adjoints preserves $q$-commutativity with the same commutation matrix $q$. -/
theorem isQCommuting_adjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) :
    IsQCommuting q (fun i ↦ (T i)†) := by
  rw [isQCommuting_iff] at hT ⊢
  intro i j
  have h := congr_arg adjoint (hT j i)
  rw [adjoint_comp, adjoint_smul', adjoint_comp, ← hq.symm_conj i j] at h
  exact h

/-- Reordering a list of indices in a $q$-commuting tuple changes the ordered product by a
unimodular scalar factor. -/
theorem exists_unitary_scalar_list_prod_of_perm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (l₁.map T).prod = ω • (l₂.map T).prod := by
  rw [isQCommuting_iff] at hT
  induction hp with
  | nil => exact ⟨1, norm_one, by simp⟩
  | cons x _ ih =>
    rcases ih with ⟨ω, hω, hprod⟩
    refine ⟨ω, hω, ?_⟩
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def] at hprod ⊢
    rw [hprod, comp_smul]
  | swap x y l =>
    refine ⟨q y x, hq.norm_eq_one y x, ?_⟩
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def]
    rw [← comp_assoc, hT y x, smul_comp, comp_assoc]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ω₁, hω₁, h1⟩
    rcases ih₂ with ⟨ω₂, hω₂, h2⟩
    refine ⟨ω₁ * ω₂, by rw [norm_mul, hω₁, hω₂, mul_one], ?_⟩
    rw [h1, h2, smul_smul]

/-- For a $q$-commuting tuple $T$ and any subset $F$, $T_j$ and $T_F$ commute up to a unimodular
scalar. -/
theorem exists_unitary_scalar_comp_orderedSubsetProd {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) (j : Fin n) (F : Finset (Fin n)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ T j ∘L orderedSubsetProd T F = ω • (orderedSubsetProd T F ∘L T j) := by
  have hp : (j :: F.sort (· ≤ ·)).Perm (F.sort (· ≤ ·) ++ [j]) := by
    simpa using (List.perm_append_comm (l₁ := [j]) (l₂ := F.sort (· ≤ ·)))
  rcases exists_unitary_scalar_list_prod_of_perm hq hT hp with ⟨ω, hω, hprod⟩
  refine ⟨ω, hω, ?_⟩
  rw [orderedSubsetProd_def]
  simpa only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
    List.prod_nil, ContinuousLinearMap.mul_def, comp_one'] using hprod

/-- If $A B = \omega B A$, then $A B^m = \omega^m B^m A$ for every $m : \mathbb{N}$. -/
theorem comp_pow_of_comp_eq_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} {ω : ℂ} (h : A ∘L B = ω • (B ∘L A)) (m : ℕ) :
    A ∘L (B ^ m) = (ω ^ m) • ((B ^ m) ∘L A) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, comp_one', one_comp', one_smul]
  | succ m ih =>
    calc A ∘L (B ^ (m + 1))
        = (A ∘L B) ∘L (B ^ m) := by
          rw [pow_succ', ContinuousLinearMap.mul_def, comp_assoc]
      _ = ω • (B ∘L (A ∘L (B ^ m))) := by rw [h, smul_comp, comp_assoc]
      _ = (ω * ω ^ m) • ((B ∘L (B ^ m)) ∘L A) := by
          rw [ih, comp_smul, smul_smul, comp_assoc]
      _ = (ω ^ (m + 1)) • ((B ^ (m + 1)) ∘L A) := by
          rw [← pow_succ', ← ContinuousLinearMap.mul_def B (B ^ m), ← pow_succ']

/-- If $A B = \omega B A$, then $A^m B^l = \omega^{ml} B^l A^m$ for all $m, l : \mathbb{N}$. -/
theorem pow_comp_pow_of_comp_eq_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} {ω : ℂ} (h : A ∘L B = ω • (B ∘L A)) (m l : ℕ) :
    (A ^ m) ∘L (B ^ l) = (ω ^ (m * l)) • ((B ^ l) ∘L (A ^ m)) := by
  have h1 : A ∘L (B ^ l) = (ω ^ l) • ((B ^ l) ∘L A) := comp_pow_of_comp_eq_smul h l
  clear h
  induction m with
  | zero => rw [pow_zero, zero_mul, pow_zero, one_comp', comp_one', one_smul]
  | succ m ih =>
    calc (A ^ (m + 1)) ∘L (B ^ l)
        = (A ^ m) ∘L (A ∘L (B ^ l)) := by
          rw [pow_succ, ContinuousLinearMap.mul_def, comp_assoc]
      _ = (ω ^ l) • (((A ^ m) ∘L (B ^ l)) ∘L A) := by rw [h1, comp_smul, ← comp_assoc]
      _ = (ω ^ l * ω ^ (m * l)) • ((B ^ l) ∘L ((A ^ m) ∘L A)) := by
          rw [ih, smul_comp, smul_smul, comp_assoc]
      _ = (ω ^ ((m + 1) * l)) • ((B ^ l) ∘L (A ^ (m + 1))) := by
          rw [← ContinuousLinearMap.mul_def (A ^ m) A, ← pow_succ, ← pow_add,
            add_comm l (m * l), ← Nat.succ_mul]

/-- If $A B = \omega B A$ with $|\omega| = 1$, then $A (B B^*) A^* = B (A A^*) B^*$. -/
theorem comp_adjoint_conj_of_comp_eq_smul {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H} {ω : ℂ} (hω : ‖ω‖ = 1)
    (h : A ∘L B = ω • (B ∘L A)) :
    A ∘L (B ∘L B†) ∘L A† = B ∘L (A ∘L A†) ∘L B† := by
  have hadj : (A ∘L B)† = starRingEnd ℂ ω • (A† ∘L B†) := by
    rw [h, adjoint_smul', adjoint_comp]
  have hmul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  calc A ∘L (B ∘L B†) ∘L A†
      = (A ∘L B) ∘L ((A ∘L B)†) := by rw [adjoint_comp, comp_assoc, comp_assoc]
    _ = (ω • (B ∘L A)) ∘L (starRingEnd ℂ ω • (A† ∘L B†)) := by rw [hadj, h]
    _ = (ω * starRingEnd ℂ ω) • ((B ∘L A) ∘L (A† ∘L B†)) := by
        rw [smul_comp, comp_smul, smul_smul]
    _ = B ∘L (A ∘L A†) ∘L B† := by rw [hmul, one_smul, comp_assoc, comp_assoc]

/-- If $A B = \omega B A$ with $|\omega| = 1$, then $(A B)^m = \eta A^m B^m$ for some unimodular
scalar $\eta$. -/
theorem exists_unitary_scalar_comp_pow_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →L[ℂ] H} {ω : ℂ} (hω : ‖ω‖ = 1)
    (h : A ∘L B = ω • (B ∘L A)) (m : ℕ) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ (A ∘L B) ^ m = η • ((A ^ m) ∘L (B ^ m)) := by
  have hωne : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; exact zero_ne_one hω
  have hinv : B ∘L A = ω⁻¹ • (A ∘L B) := by
    rw [h, smul_smul, inv_mul_cancel₀ hωne, one_smul]
  induction m with
  | zero => exact ⟨1, norm_one, by simp [one_comp']⟩
  | succ m ih =>
    rcases ih with ⟨η, hη, ihm⟩
    have hpow : (B ^ m) ∘L A = (ω⁻¹ ^ m) • (A ∘L (B ^ m)) := by
      simpa [pow_one] using pow_comp_pow_of_comp_eq_smul hinv m 1
    refine ⟨η * ω⁻¹ ^ m, by rw [norm_mul, hη, one_mul, norm_pow, norm_inv, hω, inv_one, one_pow],
      ?_⟩
    calc (A ∘L B) ^ (m + 1)
        = (η • ((A ^ m) ∘L (B ^ m))) ∘L (A ∘L B) := by
          rw [pow_succ, ContinuousLinearMap.mul_def, ihm]
      _ = η • ((A ^ m) ∘L (((B ^ m) ∘L A) ∘L B)) := by simp only [smul_comp, comp_assoc]
      _ = (η * ω⁻¹ ^ m) • (((A ^ m) ∘L A) ∘L ((B ^ m) ∘L B)) := by
          rw [hpow]
          simp only [smul_comp, comp_smul, smul_smul, comp_assoc]
      _ = (η * ω⁻¹ ^ m) • ((A ^ (m + 1)) ∘L (B ^ (m + 1))) := by
          rw [← ContinuousLinearMap.mul_def (A ^ m) A, ← pow_succ,
            ← ContinuousLinearMap.mul_def (B ^ m) B, ← pow_succ]

/-- For a $q$-commuting tuple $T$, $T_j$ commutes with $T_F^m$ up to a unimodular scalar. -/
theorem exists_unitary_scalar_comp_orderedSubsetProd_pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) (j : Fin n) (F : Finset (Fin n)) (m : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      T j ∘L (orderedSubsetProd T F ^ m) = ω • ((orderedSubsetProd T F ^ m) ∘L T j) := by
  rcases exists_unitary_scalar_comp_orderedSubsetProd hq hT j F with ⟨ω, hω, hcomm⟩
  exact ⟨ω ^ m, by rw [norm_pow, hω, one_pow], comp_pow_of_comp_eq_smul hcomm m⟩

/-- Conjugation identity $T_j T_F^m (T_F^m)^* T_j^* = T_F^m (T_j T_j^*) (T_F^m)^*$ for a
$q$-commuting tuple $T$. -/
theorem orderedSubsetProd_pow_comp_adjoint_conj {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : IsQCommuting q T) (j : Fin n)
    (F : Finset (Fin n)) (m : ℕ) :
    T j ∘L (orderedSubsetProd T F ^ m) ∘L ((orderedSubsetProd T F ^ m)†) ∘L (T j)† =
      (orderedSubsetProd T F ^ m) ∘L (T j ∘L (T j)†) ∘L ((orderedSubsetProd T F ^ m)†) := by
  rcases exists_unitary_scalar_comp_orderedSubsetProd_pow hq hT j F m with ⟨ω, hω, hcomm⟩
  exact comp_adjoint_conj_of_comp_eq_smul hω hcomm

/-- For $j \in G$, $T_G$ factors as a unimodular scalar times $T_j T_{G \setminus \{j\}}$. -/
theorem exists_unitary_scalar_erase_orderedSubsetProd {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) {j : Fin n} {G : Finset (Fin n)} (hj : j ∈ G) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedSubsetProd T G = ω • (T j ∘L orderedSubsetProd T (G.erase j)) := by
  have hnodup1 : (G.sort (· ≤ ·)).Nodup := G.sort_nodup (· ≤ ·)
  have hnodup2 : (j :: (G.erase j).sort (· ≤ ·)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (G.erase j).sort_nodup (· ≤ ·)⟩
    rw [Finset.mem_sort]
    exact Finset.notMem_erase j G
  have hp : (G.sort (· ≤ ·)).Perm (j :: (G.erase j).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr fun x ↦ ?_
    simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxj : x = j
      · exact Or.inl hxj
      · exact Or.inr ⟨hxj, hx⟩
    · rintro (rfl | ⟨_, hx⟩)
      · exact hj
      · exact hx
  rcases exists_unitary_scalar_list_prod_of_perm hq hT hp with ⟨ω, hω, hprod⟩
  refine ⟨ω, hω, ?_⟩
  rw [orderedSubsetProd_def, orderedSubsetProd_def]
  simpa only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def] using hprod

/-- For $j \in G$, $T_G T_G^* = T_j (T_{G \setminus \{j\}} T_{G \setminus \{j\}}^*) T_j^*$. -/
theorem orderedSubsetProd_comp_adjoint_eq_erase {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : IsQCommuting q T) {j : Fin n}
    {G : Finset (Fin n)} (hj : j ∈ G) :
    orderedSubsetProd T G ∘L (orderedSubsetProd T G)† =
      T j ∘L (orderedSubsetProd T (G.erase j) ∘L (orderedSubsetProd T (G.erase j))†) ∘L
        (T j)† := by
  rcases exists_unitary_scalar_erase_orderedSubsetProd hq hT hj with ⟨ω, hω, hfac⟩
  have hadj : (orderedSubsetProd T G)† =
      starRingEnd ℂ ω • ((orderedSubsetProd T (G.erase j))† ∘L (T j)†) := by
    rw [hfac, adjoint_smul', adjoint_comp]
  have hmul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  rw [hadj, hfac, smul_comp, comp_smul, smul_smul, hmul, one_smul, comp_assoc, comp_assoc]

/-- For a $q$-commuting contraction tuple $T$ and $j \in G$, $T_G T_G^* \le T_j T_j^*$. -/
theorem orderedSubsetProd_comp_adjoint_le_single {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : IsQCommuting q T)
    (hcontr : ∀ i, ‖T i‖ ≤ 1) {j : Fin n} {G : Finset (Fin n)} (hj : j ∈ G) :
    orderedSubsetProd T G ∘L (orderedSubsetProd T G)† ≤ T j ∘L (T j)† := by
  rw [orderedSubsetProd_comp_adjoint_eq_erase hq hT hj]
  have hle1 : orderedSubsetProd T (G.erase j) ∘L (orderedSubsetProd T (G.erase j))† ≤ 1 :=
    self_comp_adjoint_le_one_of_norm_le_one (norm_orderedSubsetProd_le_one hcontr (G.erase j))
  rw [ContinuousLinearMap.le_def]
  have hpos : (T j ∘L (1 - orderedSubsetProd T (G.erase j) ∘L
      (orderedSubsetProd T (G.erase j))†) ∘L (T j)†).IsPositive :=
    (ContinuousLinearMap.le_def.mp hle1).conj_adjoint (T j)
  have heq : T j ∘L (T j)† -
      T j ∘L (orderedSubsetProd T (G.erase j) ∘L (orderedSubsetProd T (G.erase j))†) ∘L (T j)† =
      T j ∘L (1 - orderedSubsetProd T (G.erase j) ∘L
        (orderedSubsetProd T (G.erase j))†) ∘L (T j)† := by
    rw [sub_comp, comp_sub, one_comp', comp_assoc]
  rwa [heq]

/-- Any two ordered subset products $T_A$ and $T_B$ of a $q$-commuting tuple commute up to a
unimodular scalar. -/
theorem exists_unitary_scalar_orderedSubsetProd_comm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) (A B : Finset (Fin n)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedSubsetProd T A ∘L orderedSubsetProd T B =
        ω • (orderedSubsetProd T B ∘L orderedSubsetProd T A) := by
  have hp : (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).Perm (B.sort (· ≤ ·) ++ A.sort (· ≤ ·)) :=
    List.perm_append_comm
  rcases exists_unitary_scalar_list_prod_of_perm hq hT hp with ⟨ω, hω, hprod⟩
  refine ⟨ω, hω, ?_⟩
  rw [orderedSubsetProd_def, orderedSubsetProd_def]
  simpa only [List.map_append, List.prod_append, ContinuousLinearMap.mul_def] using hprod

/-- Any powers $T_A^m$ and $T_B^l$ of ordered subset products commute up to a unimodular
scalar. -/
theorem exists_unitary_scalar_orderedSubsetProd_pow_comm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) (A B : Finset (Fin n)) (m l : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (orderedSubsetProd T A ^ m) ∘L (orderedSubsetProd T B ^ l) =
        ω • ((orderedSubsetProd T B ^ l) ∘L (orderedSubsetProd T A ^ m)) := by
  rcases exists_unitary_scalar_orderedSubsetProd_comm hq hT A B with ⟨ω, hω, hcomm⟩
  exact ⟨ω ^ (m * l), by rw [norm_pow, hω, one_pow], pow_comp_pow_of_comp_eq_smul hcomm m l⟩

/-- Norm symmetry for adjoint powers of ordered subset products:
$\|T_A^{*m} T_B^{*l} h\| = \|T_B^{*l} T_A^{*m} h\|$. -/
theorem norm_orderedSubsetProd_adjoint_pow_comm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : IsQCommuting q T)
    (A B : Finset (Fin n)) (m l : ℕ) (h : H) :
    ‖((orderedSubsetProd T A)† ^ m) (((orderedSubsetProd T B)† ^ l) h)‖ =
      ‖((orderedSubsetProd T B)† ^ l) (((orderedSubsetProd T A)† ^ m) h)‖ := by
  rcases exists_unitary_scalar_orderedSubsetProd_pow_comm hq hT A B m l with ⟨ω, hω, hcomm⟩
  have hadj : (((orderedSubsetProd T B)† ^ l) ∘L ((orderedSubsetProd T A)† ^ m)) =
      starRingEnd ℂ ω • (((orderedSubsetProd T A)† ^ m) ∘L ((orderedSubsetProd T B)† ^ l)) := by
    have h0 := congr_arg adjoint hcomm
    rw [adjoint_comp, adjoint_smul', adjoint_comp, adjoint_pow_eq, adjoint_pow_eq] at h0
    exact h0
  have happ := congr_arg (fun L : H →L[ℂ] H ↦ ‖L h‖) hadj
  simp only [comp_apply, smul_apply, norm_smul, RCLike.norm_conj, hω, one_mul] at happ
  exact happ.symm

/-- For disjoint subsets $A, B$, $T_{A \cup B}$ equals a unimodular scalar times $T_A T_B$. -/
theorem exists_unitary_scalar_orderedSubsetProd_union {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedSubsetProd T (A ∪ B) = ω • (orderedSubsetProd T A ∘L orderedSubsetProd T B) := by
  have hnodup1 : ((A ∪ B).sort (· ≤ ·)).Nodup := (A ∪ B).sort_nodup (· ≤ ·)
  have hnodup2 : (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨A.sort_nodup (· ≤ ·), B.sort_nodup (· ≤ ·), ?_⟩
    intro x hxA y hyB hxy
    subst hxy
    exact Finset.disjoint_left.mp hdisj ((Finset.mem_sort _).mp hxA) ((Finset.mem_sort _).mp hyB)
  have hp : ((A ∪ B).sort (· ≤ ·)).Perm (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr fun x ↦ ?_
    simp only [Finset.mem_sort, List.mem_append, Finset.mem_union]
  rcases exists_unitary_scalar_list_prod_of_perm hq hT hp with ⟨ω, hω, hprod⟩
  refine ⟨ω, hω, ?_⟩
  rw [orderedSubsetProd_def, orderedSubsetProd_def, orderedSubsetProd_def]
  simpa only [List.map_append, List.prod_append, ContinuousLinearMap.mul_def] using hprod

/-- For disjoint subsets $A, B$ and $m : \mathbb{N}$, $T_{A \cup B}^m$ equals a unimodular scalar
times $T_A^m T_B^m$. -/
theorem exists_unitary_scalar_orderedSubsetProd_union_pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hT : IsQCommuting q T) {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (m : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedSubsetProd T (A ∪ B) ^ m =
        ω • ((orderedSubsetProd T A ^ m) ∘L (orderedSubsetProd T B ^ m)) := by
  rcases exists_unitary_scalar_orderedSubsetProd_union hq hT hdisj with ⟨ω₁, hω₁, hunion⟩
  rcases exists_unitary_scalar_orderedSubsetProd_comm hq hT A B with ⟨ω₂, hω₂, hcomm⟩
  rcases exists_unitary_scalar_comp_pow_eq hω₂ hcomm m with ⟨η, hη, hpow⟩
  refine ⟨ω₁ ^ m * η, by rw [norm_mul, norm_pow, hω₁, one_pow, one_mul, hη], ?_⟩
  rw [hunion, smul_pow, hpow, smul_smul]

/-- For disjoint subsets $A, B$ and $m : \mathbb{N}$,
$\|T_{A \cup B}^{*m} h\| = \|T_A^{*m} T_B^{*m} h\|$. -/
theorem norm_orderedSubsetProd_union_adjoint_pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : IsQCommuting q T) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (m : ℕ) (h : H) :
    ‖((orderedSubsetProd T (A ∪ B))† ^ m) h‖ =
      ‖((orderedSubsetProd T A)† ^ m) (((orderedSubsetProd T B)† ^ m) h)‖ := by
  rcases exists_unitary_scalar_orderedSubsetProd_union_pow hq hT hdisj m with ⟨ω, hω, hpow⟩
  have hadj : ((orderedSubsetProd T (A ∪ B))† ^ m) =
      starRingEnd ℂ ω • (((orderedSubsetProd T B)† ^ m) ∘L ((orderedSubsetProd T A)† ^ m)) := by
    have h0 := congr_arg adjoint hpow
    rw [adjoint_pow_eq, adjoint_smul', adjoint_comp, adjoint_pow_eq, adjoint_pow_eq] at h0
    exact h0
  have happ := congr_arg (fun L : H →L[ℂ] H ↦ ‖L h‖) hadj
  simp only [comp_apply, smul_apply, norm_smul, RCLike.norm_conj, hω, one_mul] at happ
  rw [happ, norm_orderedSubsetProd_adjoint_pow_comm hq hT B A m m h]

/-- For a contraction tuple $T$, $m \mapsto \|T_F^{*m} h\|^2$ is antitone. -/
theorem antitone_norm_orderedSubsetProd_adjoint_pow_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : ∀ i, ‖T i‖ ≤ 1) (F : Finset (Fin n)) (h : H) :
    Antitone (fun m ↦ ‖((orderedSubsetProd T F)† ^ m) h‖ ^ 2) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hle : ‖((orderedSubsetProd T F)† ^ (m + 1)) h‖ ≤
      ‖((orderedSubsetProd T F)† ^ m) h‖ := by
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    have hadj : ‖(orderedSubsetProd T F)†‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact norm_orderedSubsetProd_le_one hT F
    exact (((orderedSubsetProd T F)†).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hadj)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle

/-- If $f : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ is antitone in each variable and
nonnegative, and $f(l, m) \to g(l)$ as $m \to \infty$, then $g$ and the diagonal $N \mapsto
f(N, N)$ are both antitone, nonnegative, and converge to $\inf_l g(l)$. -/
theorem antitone_diag_tendsto {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf_r : ∀ l, Antitone (f l)) (hf_l : ∀ m, Antitone (fun l ↦ f l m))
    (hf_nonneg : ∀ l m, 0 ≤ f l m)
    (hg : ∀ l, Tendsto (fun m ↦ f l m) atTop (𝓝 (g l))) :
    Antitone g ∧ (∀ l, 0 ≤ g l) ∧ Antitone (fun N ↦ f N N) ∧
      Tendsto (fun N ↦ f N N) atTop (𝓝 (⨅ l, g l)) ∧ Tendsto g atTop (𝓝 (⨅ l, g l)) := by
  have hg_anti : Antitone g := fun l₁ l₂ hl ↦
    le_of_tendsto_of_tendsto (hg l₂) (hg l₁) (Eventually.of_forall fun m ↦ hf_l m hl)
  have hg_nonneg : ∀ l, 0 ≤ g l := fun l ↦
    ge_of_tendsto (hg l) (Eventually.of_forall fun m ↦ hf_nonneg l m)
  have hg_bdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨l, rfl⟩; exact hg_nonneg l⟩
  have hdiag_anti : Antitone (fun N ↦ f N N) := fun N₁ N₂ hN ↦
    (hf_r N₂ hN).trans (hf_l N₁ hN)
  have hdiag_bdd : BddBelow (Set.range fun N ↦ f N N) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; exact hf_nonneg N N⟩
  have hdiag_lim : Tendsto (fun N ↦ f N N) atTop (𝓝 (⨅ N, f N N)) :=
    tendsto_atTop_ciInf hdiag_anti hdiag_bdd
  have hg_lim : Tendsto g atTop (𝓝 (⨅ l, g l)) := tendsto_atTop_ciInf hg_anti hg_bdd
  have hinf_eq : (⨅ N, f N N) = ⨅ l, g l := by
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun l ↦ ?_
      refine ge_of_tendsto (hg l) (eventually_atTop.mpr ⟨l, fun m hm ↦ ?_⟩)
      exact (ciInf_le hdiag_bdd (max l m)).trans
        ((hf_r (max l m) (le_max_right l m)).trans (hf_l m (le_max_left l m)))
    · refine le_ciInf fun N ↦ ?_
      have hgN : g N ≤ f N N :=
        le_of_tendsto (hg N) (eventually_atTop.mpr ⟨N, fun m hm ↦ hf_r N hm⟩)
      exact (ciInf_le hg_bdd N).trans hgN
  rw [hinf_eq] at hdiag_lim
  exact ⟨hg_anti, hg_nonneg, hdiag_anti, hdiag_lim, hg_lim⟩

end QCommutingAlgebra

section BrehmerTailReduction

/-- The antitone operator sequence $m \mapsto T_{\overline{G}}^m (T_{\overline{G}}^m)^*$ used in
the Brehmer co-isometry reduction. -/
noncomputable def brehmerTailSeq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) (m : ℕ) :
    H →L[ℂ] H :=
  (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L
    ((orderedSubsetProd T (Finset.univ \ G) ^ m)†)

theorem brehmerTailSeq_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) (m : ℕ) :
    brehmerTailSeq T G m =
      (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L
        ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) := by
  rfl

theorem brehmerTailSeq_nonneg {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) (m : ℕ) :
    0 ≤ brehmerTailSeq T G m :=
  nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint _)

theorem antitone_brehmerTailSeq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : ∀ i, ‖T i‖ ≤ 1)
    (G : Finset (Fin n)) : Antitone (brehmerTailSeq T G) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  set A : H →L[ℂ] H := orderedSubsetProd T (Finset.univ \ G)
  have hA : ‖A‖ ≤ 1 := norm_orderedSubsetProd_le_one hT _
  have hle : A ∘L A† ≤ 1 := self_comp_adjoint_le_one_of_norm_le_one hA
  have hdiff : brehmerTailSeq T G m - brehmerTailSeq T G (m + 1) =
      (A ^ m) ∘L (1 - A ∘L A†) ∘L ((A ^ m)†) := by
    rw [brehmerTailSeq_def, brehmerTailSeq_def]
    change (A ^ m) ∘L ((A ^ m)†) - (A ^ (m + 1)) ∘L ((A ^ (m + 1))†) = _
    rw [pow_succ, ContinuousLinearMap.mul_def, adjoint_comp, sub_comp, comp_sub, one_comp']
    simp only [comp_assoc]
  rw [ContinuousLinearMap.le_def, hdiff]
  exact (ContinuousLinearMap.le_def.mp hle).conj_adjoint (A ^ m)

/-- The SOT limit $\mathrm{SOT\text{-}lim}_{m \to \infty} T_{\overline{G}}^m
T_{\overline{G}}^{*m}$ for a contraction tuple $T$ (defaulting to $0$ when $T$ is not a tuple
of contractions). -/
noncomputable def brehmerTailLimit {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) : H →L[ℂ] H := by
  classical
  exact if hT : ∀ i, ‖T i‖ ≤ 1 then
    (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow
      (IsSelfAdjoint.zero (H →L[ℂ] H)) (antitone_brehmerTailSeq hT G)
      (brehmerTailSeq_nonneg T G)).choose
  else 0

theorem brehmerTailLimit_nonneg {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    0 ≤ brehmerTailLimit T G := by
  classical
  by_cases hT : ∀ i, ‖T i‖ ≤ 1
  · rw [brehmerTailLimit, dite_eq_left_of_eq_true (eq_true hT)]
    exact (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow
      (IsSelfAdjoint.zero (H →L[ℂ] H)) (antitone_brehmerTailSeq hT G)
      (brehmerTailSeq_nonneg T G)).choose_spec.2.2.2
  · rw [brehmerTailLimit, dite_eq_right_of_eq_false (eq_false hT)]

theorem isSelfAdjoint_brehmerTailLimit {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    IsSelfAdjoint (brehmerTailLimit T G) :=
  (nonneg_iff_isPositive.mp (brehmerTailLimit_nonneg T G)).isSelfAdjoint

theorem tendsto_brehmerTailSeq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : ∀ i, ‖T i‖ ≤ 1)
    (G : Finset (Fin n)) (h : H) :
    Tendsto (fun m ↦ brehmerTailSeq T G m h) atTop (𝓝 (brehmerTailLimit T G h)) := by
  classical
  rw [brehmerTailLimit, dite_eq_left_of_eq_true (eq_true hT)]
  exact (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow
    (IsSelfAdjoint.zero (H →L[ℂ] H)) (antitone_brehmerTailSeq hT G)
    (brehmerTailSeq_nonneg T G)).choose_spec.2.1 h

theorem brehmerTailLimit_le_seq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : ∀ i, ‖T i‖ ≤ 1)
    (G : Finset (Fin n)) (m : ℕ) :
    brehmerTailLimit T G ≤ brehmerTailSeq T G m := by
  classical
  rw [brehmerTailLimit, dite_eq_left_of_eq_true (eq_true hT)]
  exact (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow
    (IsSelfAdjoint.zero (H →L[ℂ] H)) (antitone_brehmerTailSeq hT G)
    (brehmerTailSeq_nonneg T G)).choose_spec.2.2.1 m

/-- The positive square root $X_G = (\mathrm{SOT\text{-}lim}_{m \to \infty} T_{\overline{G}}^m
T_{\overline{G}}^{*m})^{1/2}$. -/
noncomputable def brehmerReductionOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) : H →L[ℂ] H :=
  (brehmerTailLimit T G).posSqrt

theorem brehmerReductionOp_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    brehmerReductionOp T G = (brehmerTailLimit T G).posSqrt := by
  rfl

theorem brehmerReductionOp_nonneg {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    0 ≤ brehmerReductionOp T G :=
  posSqrt_nonneg _

theorem isSelfAdjoint_brehmerReductionOp {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) :
    IsSelfAdjoint (brehmerReductionOp T G) :=
  isSelfAdjoint_posSqrt _

@[simp]
theorem adjoint_brehmerReductionOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    (brehmerReductionOp T G)† = brehmerReductionOp T G :=
  adjoint_posSqrt _

@[simp]
theorem brehmerReductionOp_comp_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    brehmerReductionOp T G ∘L brehmerReductionOp T G = brehmerTailLimit T G :=
  posSqrt_comp_posSqrt (brehmerTailLimit_nonneg T G)

/-- The closed range $\overline{\mathrm{ran}}\, X_G \subseteq H$ serving as the Hilbert space
for the reduced tuple. -/
noncomputable def brehmerReductionSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) : Submodule ℂ H :=
  (brehmerReductionOp T G).range.topologicalClosure

theorem brehmerReductionSpace_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    brehmerReductionSpace T G = (brehmerReductionOp T G).range.topologicalClosure := by
  rfl

instance completeSpace_brehmerReductionSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) : CompleteSpace (brehmerReductionSpace T G) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The canonical map $H \to \overline{\mathrm{ran}}\, X_G$ induced by $X_G$. -/
noncomputable def brehmerReductionToSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) : H →L[ℂ] brehmerReductionSpace T G :=
  (brehmerReductionOp T G).codRestrict (brehmerReductionSpace T G) fun h ↦ by
    rw [brehmerReductionSpace_def]
    exact Submodule.le_topologicalClosure _ ⟨h, rfl⟩

@[simp]
theorem coe_brehmerReductionToSpace_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) (h : H) :
    (brehmerReductionToSpace T G h : H) = brehmerReductionOp T G h := by
  rw [brehmerReductionToSpace, ContinuousLinearMap.coe_codRestrict_apply]

theorem norm_brehmerReductionToSpace_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) (h : H) :
    ‖brehmerReductionToSpace T G h‖ = ‖brehmerReductionOp T G h‖ := by
  rw [← Submodule.norm_coe, coe_brehmerReductionToSpace_apply]

theorem denseRange_brehmerReductionToSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) : DenseRange (brehmerReductionToSpace T G) := by
  rw [DenseRange, dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true]
  change x ∈ (brehmerReductionOp T G).range.topologicalClosure at hx
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  rcases hx ε hε with ⟨y, ⟨h, rfl⟩, hy⟩
  exact ⟨brehmerReductionToSpace T G h, ⟨h, rfl⟩, hy⟩

/-- Pointwise norm convergence $\|T_{\overline{G}}^{*m} h\|^2 \to \|X_G h\|^2$ as
$m \to \infty$. -/
theorem tendsto_norm_orderedSubsetProd_adjoint_pow_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : ∀ i, ‖T i‖ ≤ 1) (G : Finset (Fin n)) (h : H) :
    Tendsto (fun m ↦ ‖((orderedSubsetProd T (Finset.univ \ G))† ^ m) h‖ ^ 2) atTop
      (𝓝 (‖brehmerReductionOp T G h‖ ^ 2)) := by
  have heq : (fun m ↦ ‖((orderedSubsetProd T (Finset.univ \ G))† ^ m) h‖ ^ 2) =
      fun m ↦ RCLike.re ⟪brehmerTailSeq T G m h, h⟫_ℂ := by
    ext m
    rw [brehmerTailSeq_def, comp_apply, adjoint_pow_eq, ← adjoint_inner_right, adjoint_pow_eq,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [heq, brehmerReductionOp_def, norm_posSqrt_apply_sq (brehmerTailLimit_nonneg T G)]
  have hlim := tendsto_brehmerTailSeq hT G h
  exact ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp
    (hlim.inner (tendsto_const_nhds (x := h)))

/-- For every $j$, $T_j X_G^2 T_j^* \le X_G^2$. -/
theorem comp_brehmerTailLimit_comp_adjoint_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcontr : ∀ i, ‖T i‖ ≤ 1)
    (hcomm : IsQCommuting q T) (G : Finset (Fin n)) (j : Fin n) :
    T j ∘L brehmerTailLimit T G ∘L (T j)† ≤ brehmerTailLimit T G := by
  have hle : ∀ m, T j ∘L brehmerTailSeq T G m ∘L (T j)† ≤ brehmerTailSeq T G m := fun m ↦ by
    have hconj := orderedSubsetProd_pow_comp_adjoint_conj hq hcomm j (Finset.univ \ G) m
    have hlhs : T j ∘L brehmerTailSeq T G m ∘L (T j)† =
        (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (T j ∘L (T j)†) ∘L
          ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) := by
      rw [brehmerTailSeq_def]
      simpa only [comp_assoc] using hconj
    rw [hlhs, brehmerTailSeq_def]
    have hTj : T j ∘L (T j)† ≤ 1 := self_comp_adjoint_le_one_of_norm_le_one (hcontr j)
    rw [ContinuousLinearMap.le_def]
    have hpos : ((orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (1 - T j ∘L (T j)†) ∘L
        ((orderedSubsetProd T (Finset.univ \ G) ^ m)†)).IsPositive :=
      (ContinuousLinearMap.le_def.mp hTj).conj_adjoint _
    have heq : (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L
          ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) -
        (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (T j ∘L (T j)†) ∘L
          ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) =
        (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (1 - T j ∘L (T j)†) ∘L
          ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) := by
      rw [sub_comp, comp_sub, one_comp', comp_assoc]
    rwa [heq]
  refine ContinuousLinearMap.le_of_tendsto_pointwise (Eventually.of_forall hle)
    (fun x ↦ ?_) (fun x ↦ tendsto_brehmerTailSeq hcontr G x)
  simpa only [comp_apply, Function.comp_def] using ((T j).continuous.tendsto _).comp
    (tendsto_brehmerTailSeq hcontr G (((T j)†) x))

/-- For every $j \notin G$, $T_j X_G^2 T_j^* = X_G^2$. -/
theorem comp_brehmerTailLimit_comp_adjoint_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcontr : ∀ i, ‖T i‖ ≤ 1)
    (hcomm : IsQCommuting q T) {G : Finset (Fin n)} {j : Fin n} (hj : j ∉ G) :
    T j ∘L brehmerTailLimit T G ∘L (T j)† = brehmerTailLimit T G := by
  refine le_antisymm (comp_brehmerTailLimit_comp_adjoint_le hq hcontr hcomm G j) ?_
  have hjc : j ∈ Finset.univ \ G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have hle : ∀ m, brehmerTailSeq T G (m + 1) ≤ T j ∘L brehmerTailSeq T G m ∘L (T j)† := fun m ↦ by
    have hsingle : orderedSubsetProd T (Finset.univ \ G) ∘L
        (orderedSubsetProd T (Finset.univ \ G))† ≤ T j ∘L (T j)† :=
      orderedSubsetProd_comp_adjoint_le_single hq hcomm hcontr hjc
    have hconj : (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L
        (orderedSubsetProd T (Finset.univ \ G) ∘L (orderedSubsetProd T (Finset.univ \ G))†) ∘L
          ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) ≤
        (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (T j ∘L (T j)†) ∘L
          ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) := by
      rw [ContinuousLinearMap.le_def]
      have hpos : ((orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (T j ∘L (T j)† -
          orderedSubsetProd T (Finset.univ \ G) ∘L (orderedSubsetProd T (Finset.univ \ G))†) ∘L
            ((orderedSubsetProd T (Finset.univ \ G) ^ m)†)).IsPositive :=
        (ContinuousLinearMap.le_def.mp hsingle).conj_adjoint _
      have heq : (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (T j ∘L (T j)†) ∘L
            ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) -
          (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L
            (orderedSubsetProd T (Finset.univ \ G) ∘L (orderedSubsetProd T (Finset.univ \ G))†) ∘L
              ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) =
          (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (T j ∘L (T j)† -
            orderedSubsetProd T (Finset.univ \ G) ∘L (orderedSubsetProd T (Finset.univ \ G))†) ∘L
              ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) := by
        rw [sub_comp, comp_sub, comp_assoc]
      rwa [heq]
    have hlhs : brehmerTailSeq T G (m + 1) =
        (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L
          (orderedSubsetProd T (Finset.univ \ G) ∘L (orderedSubsetProd T (Finset.univ \ G))†) ∘L
            ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) := by
      rw [brehmerTailSeq_def, pow_succ, ContinuousLinearMap.mul_def, adjoint_comp]
      simp only [comp_assoc]
    have hrhs : (orderedSubsetProd T (Finset.univ \ G) ^ m) ∘L (T j ∘L (T j)†) ∘L
          ((orderedSubsetProd T (Finset.univ \ G) ^ m)†) =
        T j ∘L brehmerTailSeq T G m ∘L (T j)† := by
      have hc := orderedSubsetProd_pow_comp_adjoint_conj hq hcomm j (Finset.univ \ G) m
      rw [brehmerTailSeq_def]
      simpa only [comp_assoc] using hc.symm
    rwa [← hlhs, hrhs] at hconj
  refine ContinuousLinearMap.le_of_tendsto_pointwise (Eventually.of_forall hle)
    (fun x ↦ (tendsto_add_atTop_iff_nat 1).mpr (tendsto_brehmerTailSeq hcontr G x))
    (fun x ↦ ?_)
  simpa only [comp_apply, Function.comp_def] using ((T j).continuous.tendsto _).comp
    (tendsto_brehmerTailSeq hcontr G (((T j)†) x))

private lemma exists_brehmerReduced_adjoint_factor {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) (j : Fin n) :
    ∃ C : brehmerReductionSpace T G →L[ℂ] brehmerReductionSpace T G,
      C ∘L brehmerReductionToSpace T G = brehmerReductionToSpace T G ∘L (T j)† ∧ ‖C‖ ≤ 1 := by
  have hT' := mem_brehmerQClass_iff.mp hT
  have hT1 := mem_qContractionClass_iff.mp hT'.1
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := hT1.1
  have hcomm : IsQCommuting q T := hT1.2
  refine (ContinuousLinearMap.forall_norm_le_iff_exists_comp_eq
    (brehmerReductionToSpace T G ∘L (T j)†) (brehmerReductionToSpace T G) zero_le_one).mp
    fun h ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), comp_apply,
    norm_brehmerReductionToSpace_apply, norm_brehmerReductionToSpace_apply,
    brehmerReductionOp_def, norm_posSqrt_apply_sq (brehmerTailLimit_nonneg T G),
    norm_posSqrt_apply_sq (brehmerTailLimit_nonneg T G)]
  have hle := comp_brehmerTailLimit_comp_adjoint_le hq hcontr hcomm G j
  have hpos := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_left h
  have hre : RCLike.re ⟪(T j ∘L brehmerTailLimit T G ∘L (T j)†) h, h⟫_ℂ =
      RCLike.re ⟪brehmerTailLimit T G (((T j)†) h), ((T j)†) h⟫_ℂ := by
    rw [comp_apply, comp_apply, ← adjoint_inner_right (T j)]
  rw [sub_apply, inner_sub_left, map_sub, sub_nonneg, hre] at hpos
  exact hpos

/-- The reduced contraction tuple $\tilde{T}$ on $\overline{\mathrm{ran}}\, X_G$ satisfying
$\tilde{T}_j^* X_G h = X_G T_j^* h$ for all $j$ and $h \in H$, constructed via Douglas
factorization. -/
noncomputable def brehmerReducedTuple {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) (j : Fin n) :
    brehmerReductionSpace T G →L[ℂ] brehmerReductionSpace T G :=
  ((exists_brehmerReduced_adjoint_factor hq hT G j).choose)†

theorem adjoint_brehmerReducedTuple_comp_toSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) (j : Fin n) :
    (brehmerReducedTuple hq hT G j)† ∘L brehmerReductionToSpace T G =
      brehmerReductionToSpace T G ∘L (T j)† := by
  rw [brehmerReducedTuple, adjoint_adjoint]
  exact (exists_brehmerReduced_adjoint_factor hq hT G j).choose_spec.1

@[simp]
theorem adjoint_brehmerReducedTuple_apply_toSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) (j : Fin n) (h : H) :
    ((brehmerReducedTuple hq hT G j)†) (brehmerReductionToSpace T G h) =
      brehmerReductionToSpace T G (((T j)†) h) :=
  congr_arg (fun L : H →L[ℂ] brehmerReductionSpace T G ↦ L h)
    (adjoint_brehmerReducedTuple_comp_toSpace hq hT G j)

theorem norm_brehmerReducedTuple_le_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) (j : Fin n) :
    ‖brehmerReducedTuple hq hT G j‖ ≤ 1 := by
  rw [brehmerReducedTuple, ContinuousLinearMap.adjoint.norm_map]
  exact (exists_brehmerReduced_adjoint_factor hq hT G j).choose_spec.2

/-- Intertwining of ordered subset products and their adjoint powers with the reduction map
$X_G$. -/
theorem orderedSubsetProd_adjoint_pow_brehmerReducedTuple_apply_toSpace {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q)
    (hT : T ∈ brehmerQClass q H) (G F : Finset (Fin n)) (l : ℕ) (h : H) :
    ((orderedSubsetProd (brehmerReducedTuple hq hT G) F)† ^ l) (brehmerReductionToSpace T G h) =
      brehmerReductionToSpace T G (((orderedSubsetProd T F)† ^ l) h) := by
  have hsingle : ∀ x : H,
      ((orderedSubsetProd (brehmerReducedTuple hq hT G) F)†) (brehmerReductionToSpace T G x) =
        brehmerReductionToSpace T G (((orderedSubsetProd T F)†) x) := by
    have hlist : ∀ (L : List (Fin n)) (x : H),
        (((L.map (brehmerReducedTuple hq hT G)).prod)†) (brehmerReductionToSpace T G x) =
          brehmerReductionToSpace T G ((((L.map T).prod)†) x) := by
      intro L
      induction L with
      | nil =>
        intro x
        rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, adjoint_one', adjoint_one',
          one_apply_eq_self, one_apply_eq_self]
      | cons j L ih =>
        intro x
        simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def, adjoint_comp,
          comp_apply, adjoint_brehmerReducedTuple_apply_toSpace, ih]
    intro x
    rw [orderedSubsetProd_def, orderedSubsetProd_def]
    exact hlist (F.sort (· ≤ ·)) x
  induction l generalizing h with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, hsingle,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply]

/-- For every $j \notin G$, the reduced operator $\tilde{T}_j$ is a co-isometry. -/
theorem isometry_adjoint_brehmerReducedTuple {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    {G : Finset (Fin n)} {j : Fin n} (hj : j ∉ G) :
    Isometry ((brehmerReducedTuple hq hT G j)†) := by
  have hT' := mem_brehmerQClass_iff.mp hT
  have hT1 := mem_qContractionClass_iff.mp hT'.1
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := hT1.1
  have hcomm : IsQCommuting q T := hT1.2
  have heq := comp_brehmerTailLimit_comp_adjoint_eq hq hcontr hcomm hj
  have hnorm_dense : ∀ h : H,
      ‖((brehmerReducedTuple hq hT G j)†) (brehmerReductionToSpace T G h)‖ =
        ‖brehmerReductionToSpace T G h‖ := fun h ↦ by
    rw [adjoint_brehmerReducedTuple_apply_toSpace, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_brehmerReductionToSpace_apply, norm_brehmerReductionToSpace_apply,
      brehmerReductionOp_def, norm_posSqrt_apply_sq (brehmerTailLimit_nonneg T G),
      norm_posSqrt_apply_sq (brehmerTailLimit_nonneg T G)]
    have hin : RCLike.re ⟪brehmerTailLimit T G (((T j)†) h), ((T j)†) h⟫_ℂ =
        RCLike.re ⟪(T j ∘L brehmerTailLimit T G ∘L (T j)†) h, h⟫_ℂ := by
      rw [comp_apply, comp_apply, ← adjoint_inner_right (T j)]
    rw [hin, heq]
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
  have hclosed : IsClosed {z : brehmerReductionSpace T G |
      ‖((brehmerReducedTuple hq hT G j)†) z‖ = ‖z‖} :=
    isClosed_eq ((brehmerReducedTuple hq hT G j)†.continuous.norm) continuous_norm
  exact (denseRange_brehmerReductionToSpace T G).induction_on x hclosed hnorm_dense

/-- The reduced tuple $\tilde{T}$ is $q$-commuting. -/
theorem isQCommuting_brehmerReducedTuple {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) :
    IsQCommuting q (brehmerReducedTuple hq hT G) := by
  have hT' := mem_brehmerQClass_iff.mp hT
  have hT1 := mem_qContractionClass_iff.mp hT'.1
  have hadj_T : IsQCommuting q (fun i ↦ (T i)†) := isQCommuting_adjoint hq hT1.2
  rw [isQCommuting_iff] at hadj_T
  let S := brehmerReducedTuple hq hT G
  have hadj_S : IsQCommuting q (fun i ↦ (S i)†) := by
    rw [isQCommuting_iff]
    intro i j
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hclosed : IsClosed {z : brehmerReductionSpace T G |
        ((S i)† ∘L (S j)†) z = (q i j • ((S j)† ∘L (S i)†)) z} :=
      isClosed_eq (((S i)† ∘L (S j)†).continuous) ((q i j • ((S j)† ∘L (S i)†)).continuous)
    refine (denseRange_brehmerReductionToSpace T G).induction_on x hclosed fun h ↦ ?_
    simp only [comp_apply, smul_apply, S, adjoint_brehmerReducedTuple_apply_toSpace]
    rw [← map_smul]
    congr 1
    exact congr_arg (fun L : H →L[ℂ] H ↦ L h) (hadj_T i j)
  simpa only [adjoint_adjoint] using isQCommuting_adjoint hq hadj_S

theorem brehmerReducedTuple_mem_qContractionClass {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) :
    brehmerReducedTuple hq hT G ∈ qContractionClass q (brehmerReductionSpace T G) := by
  rw [mem_qContractionClass_iff]
  exact ⟨norm_brehmerReducedTuple_le_one hq hT G, isQCommuting_brehmerReducedTuple hq hT G⟩

/-- Quadratic form expansion of the sub-tuple Szegő inverse operator:
$\mathrm{re}\,\langle \mathbb{S}_{|G|}^{-1}(S(G), S(G)^*) x, x \rangle =
\sum_{F \subseteq G} (-1)^{|F|} \|S_F^* x\|^2$. -/
theorem re_inner_subtupleSzegoInv_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (S : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) (x : H) :
    RCLike.re ⟪subtupleSzegoInv S G x, x⟫_ℂ =
      ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd S F)†) x‖ ^ 2 := by
  rw [subtupleSzegoInv_def, sum_apply, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [smul_apply, comp_apply, inner_smul_left, ← adjoint_inner_right, RCLike.re_eq_complex_re]
  have hsign : starRingEnd ℂ ((-1 : ℂ) ^ F.card) = (((-1 : ℝ) ^ F.card : ℝ) : ℂ) := by
    simp
  rw [hsign, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- The $G$-subtuple of $\tilde{T}$ satisfies Szegő positivity:
$\mathbb{S}_{|G|}^{-1}(\tilde{T}(G), \tilde{T}(G)^*) \ge 0$. -/
theorem subtupleSzegoInv_brehmerReducedTuple_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hT : T ∈ brehmerQClass q H)
    (G : Finset (Fin n)) :
    0 ≤ subtupleSzegoInv (brehmerReducedTuple hq hT G) G := by
  have hT' := mem_brehmerQClass_iff.mp hT
  have hT1 := mem_qContractionClass_iff.mp hT'.1
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := hT1.1
  have hcomm : IsQCommuting q T := hT1.2
  have hposT := satisfiesBrehmerPositivity_iff.mp hT'.2 G
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_subtupleSzegoInv _ G, fun x ↦ ?_⟩
  have hclosed : IsClosed {z : brehmerReductionSpace T G |
      0 ≤ RCLike.re ⟪subtupleSzegoInv (brehmerReducedTuple hq hT G) G z, z⟫_ℂ} :=
    isClosed_le continuous_const
      ((RCLike.reCLM (K := ℂ)).continuous.comp
        ((subtupleSzegoInv (brehmerReducedTuple hq hT G) G).continuous.inner continuous_id))
  refine (denseRange_brehmerReductionToSpace T G).induction_on x hclosed fun h ↦ ?_
  change 0 ≤ RCLike.re ⟪subtupleSzegoInv (brehmerReducedTuple hq hT G) G
      (brehmerReductionToSpace T G h), brehmerReductionToSpace T G h⟫_ℂ
  rw [re_inner_subtupleSzegoInv_self]
  have hlim : Tendsto (fun m ↦ RCLike.re ⟪subtupleSzegoInv T G
        (((orderedSubsetProd T (Finset.univ \ G))† ^ m) h),
        ((orderedSubsetProd T (Finset.univ \ G))† ^ m) h⟫_ℂ) atTop
      (𝓝 (∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
        ‖((orderedSubsetProd (brehmerReducedTuple hq hT G) F)†)
          (brehmerReductionToSpace T G h)‖ ^ 2)) := by
    have heq : (fun m ↦ RCLike.re ⟪subtupleSzegoInv T G
          (((orderedSubsetProd T (Finset.univ \ G))† ^ m) h),
          ((orderedSubsetProd T (Finset.univ \ G))† ^ m) h⟫_ℂ) =
        fun m ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
          ‖((orderedSubsetProd T (Finset.univ \ G))† ^ m)
            (((orderedSubsetProd T F)†) h)‖ ^ 2 := by
      ext m
      rw [re_inner_subtupleSzegoInv_self]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [← pow_one ((orderedSubsetProd T F)†),
        norm_orderedSubsetProd_adjoint_pow_comm hq hcomm F (Finset.univ \ G) 1 m h, pow_one]
    rw [heq]
    refine tendsto_finset_sum_seq _ fun F _ ↦ ?_
    have hF := orderedSubsetProd_adjoint_pow_brehmerReducedTuple_apply_toSpace hq hT G F 1 h
    simp only [pow_one] at hF
    rw [hF, norm_brehmerReductionToSpace_apply]
    exact tendsto_const_nhds.mul
      (tendsto_norm_orderedSubsetProd_adjoint_pow_sq hcontr G (((orderedSubsetProd T F)†) h))
  refine ge_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
  exact (nonneg_iff_isPositive.mp hposT).re_inner_nonneg_left _

end BrehmerTailReduction

end Papers.arxiv_2210_10617
