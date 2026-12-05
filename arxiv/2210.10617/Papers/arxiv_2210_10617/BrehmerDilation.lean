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

public import Papers.arxiv_2210_10617.CoisometryDilation

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Isometric Dilations for the Brehmer $q$-Commuting Class

This module formalizes the Brehmer $q$-commuting isometric dilation theorem (Theorem 3.9),
Remark 3.10(1)–(2), and a concrete non-pure anti-commuting witness on $\mathbb{C}^2$ from
`arXiv:2210.10617v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_10617.hardySpaceEmptyEquiv`: canonical isometric identification
  $H^2_E(\mathbb{D}^0) \cong E$.
- `Papers.arxiv_2210_10617.brehmer_isometric_dilation`: explicit co-extension isometric
  dilation of every tuple $T \in \mathfrak{B}^{q,n}(\mathcal{H})$ to a direct sum of Hardy-space
  tuples $\bigoplus_G V_G$.
- `Papers.arxiv_2210_10617.brehmer_dilation_mem_brehmerQClass`: any doubly $q$-commuting tuple
  of isometries belongs to $\mathfrak{B}^{q,n}(\mathcal{K})$.
- `Papers.arxiv_2210_10617.pure_szego_mem_brehmerQClass` and
  `Papers.arxiv_2210_10617.brehmerReductionOp_of_isPure`: every pure tuple in
  $\mathcal{T}^{q,n}(\mathcal{H})$ satisfying Szegő positivity belongs to
  $\mathfrak{B}^{q,n}(\mathcal{H})$, and its reduction operators satisfy $X_G = 0$ for
  $G \subsetneq \{1,\dots,n\}$ and $X_{\{1,\dots,n\}} = I$.
- `Papers.arxiv_2210_10617.brehmer_dilation_witness`: concrete non-pure, non-commuting
  anti-commuting contraction pair on $\mathbb{C}^2$ satisfying Brehmer positivity and Theorem 3.9.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Theorem 3.9 (`\label{Bre-dil}`, lines 950–1020): `hardySpaceEmptyEquiv`,
    `brehmer_isometric_dilation`.
  - Remark 3.10(1)–(2) (lines 1022–1038): `brehmer_dilation_mem_brehmerQClass`,
    `pure_szego_mem_brehmerQClass`, `brehmerReductionOp_of_isPure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal

universe u

section EmptyConvention

/-- Canonical linear isometric equivalence $H^2_E(\mathbb{D}^0) \simeq E$, matching the
zero-variable Hardy space convention. -/
noncomputable def hardySpaceEmptyEquiv (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : HardyMultidisk.HardySpace (Fin 0) E ≃ₗᵢ[ℂ] E where
  toFun f := f 0
  invFun e := HardyMultidisk.constVec (Fin 0) e
  left_inv f := by
    ext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp
  right_inv e := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h := lp.norm_rpow_eq_tsum hp f
    have hsum : (∑' k : Fin 0 →₀ ℕ, ‖f k‖ ^ 2) = ‖f 0‖ ^ 2 := by
      have h0 : ∀ k : Fin 0 →₀ ℕ, k = 0 := fun k ↦ Finsupp.ext fun i ↦ Fin.elim0 i
      rw [tsum_eq_single 0 fun k hk ↦ absurd (h0 k) hk]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hsum] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

@[simp]
theorem hardySpaceEmptyEquiv_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : HardyMultidisk.HardySpace (Fin 0) E) :
    hardySpaceEmptyEquiv E f = f 0 := by
  rfl

@[simp]
theorem hardySpaceEmptyEquiv_symm_apply {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e : E) :
    (hardySpaceEmptyEquiv E).symm e = HardyMultidisk.constVec (Fin 0) e := by
  rfl

end EmptyConvention

section DirectSumAndCoextensionHelpers

private lemma adjoint_comp_self_eq_one_of_isometry {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {V : H →L[ℂ] K} (hV : Isometry V) : V† ∘L V = 1 := by
  let V' : H →ₗᵢ[ℂ] K := ⟨V.toLinearMap, fun x ↦ hV.norm_map_of_map_zero (map_zero _) x⟩
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [comp_apply, one_apply_eq_self, adjoint_inner_left]
  exact V'.inner_map_map x y

private lemma coext_list_prod_adjoint {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {P : H →L[ℂ] K} {T : Fin n → H →L[ℂ] H} {V : Fin n → K →L[ℂ] K}
    (hadj_pow : ∀ (m : Fin n) (e : ℕ), P ∘L ((T m)† ^ e) = ((V m)† ^ e) ∘L P)
    (k : Fin n →₀ ℕ) :
    ∀ L : List (Fin n),
      P ∘L ((L.map fun i ↦ T i ^ k i).prod)† = ((L.map fun i ↦ V i ^ k i).prod)† ∘L P
  | [] => by simp only [List.map_nil, List.prod_nil, ← star_eq_adjoint, star_one]; ext x; simp
  | a :: L => by
    have ih := coext_list_prod_adjoint hadj_pow k L
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def]
    rw [adjoint_comp, adjoint_comp, ← comp_assoc, ih, comp_assoc]
    simp only [← star_eq_adjoint, star_pow]
    simp only [star_eq_adjoint]
    rw [hadj_pow a (k a), ← comp_assoc]

private lemma coext_and_pow_of_isometry_intertwining {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {P : H →L[ℂ] K} {T : Fin n → H →L[ℂ] H} {V : Fin n → K →L[ℂ] K}
    (hP : Isometry P) (hinter : ∀ m : Fin n, P ∘L (T m)† = (V m)† ∘L P) :
    (∀ m : Fin n, P† ∘L V m ∘L P = T m) ∧
      (∀ k : Fin n →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k) := by
  have hcomp_one : P† ∘L P = 1 := adjoint_comp_self_eq_one_of_isometry hP
  have hcoext : ∀ m : Fin n, P† ∘L V m ∘L P = T m := fun m ↦ by
    have hadj := congrArg ContinuousLinearMap.adjoint (hinter m)
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint] at hadj
    calc P† ∘L V m ∘L P = (P† ∘L V m) ∘L P := (comp_assoc _ _ _).symm
      _ = (T m ∘L P†) ∘L P := by rw [← hadj]
      _ = T m ∘L (P† ∘L P) := comp_assoc _ _ _
      _ = T m := by rw [hcomp_one]; ext x; simp
  have hadj_pow : ∀ (m : Fin n) (e : ℕ), P ∘L ((T m)† ^ e) = ((V m)† ^ e) ∘L P := fun m e ↦ by
    induction e with
    | zero => ext x; simp
    | succ e ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ← comp_assoc, ih, comp_assoc, hinter m,
        ← comp_assoc]
      congr 1
  have hpow : ∀ k : Fin n →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k := fun k ↦ by
    have hprod_adj := coext_list_prod_adjoint hadj_pow k (List.finRange n)
    rw [← orderedTuplePow_def, ← orderedTuplePow_def] at hprod_adj
    have hadj := congrArg ContinuousLinearMap.adjoint hprod_adj
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint] at hadj
    calc P† ∘L orderedTuplePow V k ∘L P
        = (P† ∘L orderedTuplePow V k) ∘L P := (comp_assoc _ _ _).symm
      _ = (orderedTuplePow T k ∘L P†) ∘L P := by rw [← hadj]
      _ = orderedTuplePow T k ∘L (P† ∘L P) := comp_assoc _ _ _
      _ = orderedTuplePow T k := by rw [hcomp_one]; ext x; simp
  exact ⟨hcoext, hpow⟩

private lemma memℓp_of_fintype {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (f : ∀ a, E a) : Memℓp f 2 :=
  memℓp_gen (Summable.of_finite)

private lemma lp_norm_sq_eq_sum {α : Type*} [Fintype α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (f : lp E 2) :
    ‖f‖ ^ 2 = ∑ a : α, ‖f a‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at h
  exact h

private noncomputable def lpDiagOp {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    (A : ∀ a, E a →L[ℂ] E a) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ a, ‖A a‖ ≤ C) :
    lp E 2 →L[ℂ] lp E 2 :=
  let _ : Fintype α := Fintype.ofFinite α
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun a ↦ A a (f a), memℓp_of_fintype _⟩
      map_add' := fun f g ↦ by ext a; simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        ext a; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, map_smul] }
    C fun f ↦ by
      have hsq : ‖(⟨fun a ↦ A a (f a), memℓp_of_fintype _⟩ : lp E 2)‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        rw [lp_norm_sq_eq_sum, mul_pow, lp_norm_sq_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have ha : ‖A a (f a)‖ ≤ C * ‖f a‖ := (A a).le_of_opNorm_le (hA a) (f a)
        have hsqa := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr ha
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private lemma lpDiagOp_apply {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    (A : ∀ a, E a →L[ℂ] E a) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ a, ‖A a‖ ≤ C)
    (f : lp E 2) (a : α) :
    lpDiagOp A hC hA f a = A a (f a) :=
  rfl

private lemma lpDiagOp_adjoint {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)] [∀ a, CompleteSpace (E a)]
    (A : ∀ a, E a →L[ℂ] E a) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ a, ‖A a‖ ≤ C) :
    (lpDiagOp A hC hA)† =
      lpDiagOp (fun a ↦ (A a)†) hC (fun a ↦ by
        simpa only [ContinuousLinearMap.adjoint.norm_map] using hA a) := by
  refine ((eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun a ↦ ?_
  change ⟪((A a)†) (f a), g a⟫_ℂ = ⟪f a, A a (g a)⟫_ℂ
  exact adjoint_inner_left (A a) (g a) (f a)

private lemma lpDiagOp_isometry {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    (A : ∀ a, E a →L[ℂ] E a) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ a, ‖A a‖ ≤ C)
    (hiso : ∀ a, Isometry (A a)) :
    Isometry (lpDiagOp A hC hA) := by
  let _ : Fintype α := Fintype.ofFinite α
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  have hsq : ‖lpDiagOp A hC hA f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_norm_sq_eq_sum, lp_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [lpDiagOp_apply, (hiso a).norm_map_of_map_zero (map_zero _)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma lpDiagOp_comp {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    (A B : ∀ a, E a →L[ℂ] E a) {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hA : ∀ a, ‖A a‖ ≤ CA) (hB : ∀ a, ‖B a‖ ≤ CB) :
    lpDiagOp A hCA hA ∘L lpDiagOp B hCB hB =
      lpDiagOp (fun a ↦ A a ∘L B a) (mul_nonneg hCA hCB)
        (fun a ↦ (opNorm_comp_le _ _).trans (mul_le_mul (hA a) (hB a) (norm_nonneg _) hCA)) :=
  ContinuousLinearMap.ext fun _ ↦ lp.ext <| funext fun _ ↦ rfl

private lemma lpDiagOp_smul {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    (c : ℂ) (A : ∀ a, E a →L[ℂ] E a) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ a, ‖A a‖ ≤ C) :
    c • lpDiagOp A hC hA =
      lpDiagOp (fun a ↦ c • A a) (mul_nonneg (norm_nonneg c) hC)
        (fun a ↦ by
          simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hA a) (norm_nonneg c)) :=
  ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun a ↦ by
    change (c • lpDiagOp A hC hA f) a = c • A a (f a)
    rw [lp.coeFn_smul, Pi.smul_apply, lpDiagOp_apply]

private lemma lpDiagOp_congr {α : Type*} [Finite α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    {A B : ∀ a, E a →L[ℂ] E a} {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hA : ∀ a, ‖A a‖ ≤ CA) (hB : ∀ a, ‖B a‖ ≤ CB) (h : ∀ a, A a = B a) :
    lpDiagOp A hCA hA = lpDiagOp B hCB hB :=
  ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun a ↦ by
    change A a (f a) = B a (f a)
    rw [h a]

end DirectSumAndCoextensionHelpers

section MainDilationTheorem

private lemma finset_sum_neg_one_pow_card {n : ℕ} (E : Finset (Fin n)) (hE : E.Nonempty) :
    (∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card) = 0 := by
  obtain ⟨a, haE⟩ := hE
  have hdisj : Disjoint (E.erase a).powerset ((E.erase a).powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro F hF himg
    rcases Finset.mem_image.mp himg with ⟨F', _, rfl⟩
    exact Finset.notMem_erase a E (Finset.mem_powerset.mp hF (Finset.mem_insert_self a F'))
  have hinj : Set.InjOn (insert a) ((E.erase a).powerset : Set (Finset (Fin n))) := by
    intro F₁ hF₁ F₂ hF₂ heq
    have h1 : a ∉ F₁ := fun hm ↦ Finset.notMem_erase a E (Finset.mem_powerset.mp hF₁ hm)
    have h2 : a ∉ F₂ := fun hm ↦ Finset.notMem_erase a E (Finset.mem_powerset.mp hF₂ hm)
    have h3 := congrArg (fun s : Finset (Fin n) ↦ s.erase a) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3
  rw [← Finset.insert_erase haE, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  have haF : a ∉ F := fun hm ↦ Finset.notMem_erase a E (Finset.mem_powerset.mp hF hm)
  rw [Finset.card_insert_of_notMem haF, pow_succ, mul_neg_one, add_neg_cancel]

private lemma brehmer_subset_sum_identity {n : ℕ} (φ : Finset (Fin n) → ℝ) (hφ0 : φ ∅ = 1) :
    (∑ G : Finset (Fin n),
      ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * φ ((Finset.univ \ G) ∪ F)) = 1 := by
  let S : Finset (Σ _ : Finset (Fin n), Finset (Fin n)) := Finset.univ.sigma Finset.powerset
  let inv : (Σ _ : Finset (Fin n), Finset (Fin n)) → (Σ _ : Finset (Fin n), Finset (Fin n)) :=
    fun p ↦ ⟨(Finset.univ \ p.1) ∪ p.2, p.2⟩
  have hinv_mem : ∀ p ∈ S, inv p ∈ S := fun ⟨G, F⟩ hp ↦ by
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp ⊢
    exact Finset.subset_union_right
  have hinv_inv : ∀ p ∈ S, inv (inv p) = p := fun ⟨G, F⟩ hp ↦ by
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp
    simp only [inv, Sigma.ext_iff, heq_eq_eq, and_true]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, not_not]
    exact ⟨by rintro (⟨hxG, _⟩ | hxF); exacts [hxG, hp hxF],
      fun hxG ↦ by by_cases hxF : x ∈ F; exacts [Or.inr hxF, Or.inl ⟨hxG, hxF⟩]⟩
  have hsum_eq : (∑ G : Finset (Fin n),
        ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * φ ((Finset.univ \ G) ∪ F)) =
      ∑ p ∈ S, (-1 : ℝ) ^ p.2.card * φ ((Finset.univ \ p.1) ∪ p.2) :=
    Finset.sum_sigma' Finset.univ Finset.powerset
      fun G F ↦ (-1 : ℝ) ^ F.card * φ ((Finset.univ \ G) ∪ F)
  have hbij : (∑ p ∈ S, (-1 : ℝ) ^ p.2.card * φ ((Finset.univ \ p.1) ∪ p.2)) =
      ∑ p ∈ S, (-1 : ℝ) ^ p.2.card * φ p.1 :=
    Finset.sum_bij (fun p _ ↦ inv p) hinv_mem
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have := congrArg inv h
        rwa [hinv_inv p₁ hp₁, hinv_inv p₂ hp₂] at this)
      (fun p hp ↦ ⟨inv p, hinv_mem p hp, hinv_inv p hp⟩)
      (fun ⟨_, _⟩ _ ↦ rfl)
  have hsum_back : (∑ p ∈ S, (-1 : ℝ) ^ p.2.card * φ p.1) =
      ∑ E : Finset (Fin n), ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * φ E :=
    (Finset.sum_sigma' Finset.univ Finset.powerset
      fun E F ↦ (-1 : ℝ) ^ F.card * φ E).symm
  rw [hsum_eq, hbij, hsum_back]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), hφ0]
  have hzero : ∑ E ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card) * φ E = 0 :=
    Finset.sum_eq_zero fun E hE ↦ by
      rw [finset_sum_neg_one_pow_card E
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hE).1), zero_mul]
  simp [hzero]

private lemma brehmer_coiso_family {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ brehmerQClass q H) :
    ∃ (H_G : Finset (Fin n) → Type u)
      (_ : ∀ G, NormedAddCommGroup (H_G G))
      (_ : ∀ G, InnerProductSpace ℂ (H_G G))
      (_ : ∀ G, CompleteSpace (H_G G))
      (V_G : ∀ G : Finset (Fin n), Fin n →
        HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) (H_G G))
      (P'_G : ∀ G : Finset (Fin n), brehmerReductionSpace T G →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) (H_G G)),
      (∀ G i, Isometry (V_G G i)) ∧
      (∀ G j, j ∉ G → V_G G j ∈ unitary (HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) (H_G G))) ∧
      (∀ G, IsDoublyQCommuting q (V_G G)) ∧
      (∀ G i, P'_G G ∘L (brehmerReducedTuple hq hT G i)† = (V_G G i)† ∘L P'_G G) ∧
      (∀ G (x : brehmerReductionSpace T G), Tendsto
        (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
          ‖((orderedSubsetProd (brehmerReducedTuple hq hT G) F)† ^ l) x‖ ^ 2)
        atTop (𝓝 (‖P'_G G x‖ ^ 2))) ∧
      (∀ G (i : Fin n) (hi : i ∈ G),
        V_G G i = rotationalShift (fun a b ↦ q (G.orderEmbOfFin rfl a) (G.orderEmbOfFin rfl b))
          (H_G G) ((G.orderIsoOfFin rfl).symm ⟨i, hi⟩)) := by
  have hdil : ∀ G : Finset (Fin n),
      let S_G := brehmerReducedTuple hq hT G
      ∃ (H_G : Type u) (_ : NormedAddCommGroup H_G) (_ : InnerProductSpace ℂ H_G)
        (_ : CompleteSpace H_G)
        (V_G : Fin n → HardyMultidisk.HardySpace (Fin G.card) H_G →L[ℂ]
          HardyMultidisk.HardySpace (Fin G.card) H_G)
        (P'_G : brehmerReductionSpace T G →L[ℂ] HardyMultidisk.HardySpace (Fin G.card) H_G),
        (∀ i, Isometry (V_G i)) ∧
        (∀ j ∉ G, V_G j ∈ unitary (HardyMultidisk.HardySpace (Fin G.card) H_G →L[ℂ]
          HardyMultidisk.HardySpace (Fin G.card) H_G)) ∧
        IsDoublyQCommuting q V_G ∧
        (∀ i, P'_G ∘L (S_G i)† = (V_G i)† ∘L P'_G) ∧
        (∀ x : brehmerReductionSpace T G, Tendsto
          (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
            ‖((orderedSubsetProd S_G F)† ^ l) x‖ ^ 2)
          atTop (𝓝 (‖P'_G x‖ ^ 2))) ∧
        (∀ (i : Fin n) (hi : i ∈ G),
          V_G i = rotationalShift (fun a b ↦ q (G.orderEmbOfFin rfl a) (G.orderEmbOfFin rfl b))
            H_G ((G.orderIsoOfFin rfl).symm ⟨i, hi⟩)) := fun G ↦ by
    obtain ⟨H_G, i1, i2, i3, V_G, P'_G, _, h1, h2, h3, h4, h5, -, h7, -⟩ :=
      exists_coisometry_hardy_dilation hq (brehmerReducedTuple_mem_qContractionClass hq hT G) G
        (subtupleSzegoInv_brehmerReducedTuple_nonneg hq hT G)
        (fun j hj ↦ isometry_adjoint_brehmerReducedTuple hq hT hj)
    exact ⟨H_G, i1, i2, i3, V_G, P'_G, h1, h2, h3, h4, h5, h7⟩
  obtain ⟨H_G, h1⟩ := Classical.skolem.mp hdil
  obtain ⟨instN, h2⟩ := Classical.skolem.mp h1
  obtain ⟨instI, h3⟩ := Classical.skolem.mp h2
  obtain ⟨instC, h4⟩ := Classical.skolem.mp h3
  obtain ⟨V_G, h5⟩ := Classical.skolem.mp h4
  obtain ⟨P'_G, h6⟩ := Classical.skolem.mp h5
  exact ⟨H_G, instN, instI, instC, V_G, P'_G,
    fun G ↦ (h6 G).1, fun G ↦ (h6 G).2.1, fun G ↦ (h6 G).2.2.1,
    fun G ↦ (h6 G).2.2.2.1, fun G ↦ (h6 G).2.2.2.2.1, fun G ↦ (h6 G).2.2.2.2.2⟩

private lemma tendsto_finset_sum' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma brehmer_isometry_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ brehmerQClass q H)
    {H_G : Finset (Fin n) → Type u}
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    (P'_G : ∀ G : Finset (Fin n), brehmerReductionSpace T G →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (hP'G_lim : ∀ G (x : brehmerReductionSpace T G), Tendsto
      (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
        ‖((orderedSubsetProd (brehmerReducedTuple hq hT G) F)† ^ l) x‖ ^ 2)
      atTop (𝓝 (‖P'_G G x‖ ^ 2)))
    (Plin : H →ₗ[ℂ]
      lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2)
    (hPlin_apply : ∀ (h : H) (G : Finset (Fin n)),
      Plin h G = P'_G G (brehmerReductionToSpace T G h))
    (h : H) :
    ‖Plin h‖ ^ 2 = ‖h‖ ^ 2 := by
  have hT1 := mem_qContractionClass_iff.mp (mem_brehmerQClass_iff.mp hT).1
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := hT1.1
  have hcomm : IsQCommuting q T := hT1.2
  let f : Finset (Fin n) → Finset (Fin n) → ℕ → ℕ → ℝ := fun G F l m ↦
    ‖((orderedSubsetProd T (Finset.univ \ G))† ^ m) (((orderedSubsetProd T F)† ^ l) h)‖ ^ 2
  let g : Finset (Fin n) → Finset (Fin n) → ℕ → ℝ := fun G F l ↦
    ‖((orderedSubsetProd (brehmerReducedTuple hq hT G) F)† ^ l)
      (brehmerReductionToSpace T G h)‖ ^ 2
  have hdiag : ∀ G F, Tendsto (fun N ↦ f G F N N) atTop (𝓝 (⨅ l, g G F l)) ∧
      Tendsto (g G F) atTop (𝓝 (⨅ l, g G F l)) := fun G F ↦ by
    have hf_r : ∀ l, Antitone (f G F l) := fun l ↦
      antitone_norm_orderedSubsetProd_adjoint_pow_sq hcontr (Finset.univ \ G) _
    have hf_l : ∀ m, Antitone (fun l ↦ f G F l m) := fun m ↦ by
      have hswap : (fun l ↦ f G F l m) = fun l ↦
          ‖((orderedSubsetProd T F)† ^ l)
            (((orderedSubsetProd T (Finset.univ \ G))† ^ m) h)‖ ^ 2 := by
        ext l
        dsimp only [f]
        rw [norm_orderedSubsetProd_adjoint_pow_comm hq hcomm (Finset.univ \ G) F m l h]
      rw [hswap]
      exact antitone_norm_orderedSubsetProd_adjoint_pow_sq hcontr F _
    have hgf : ∀ l, Tendsto (fun m ↦ f G F l m) atTop (𝓝 (g G F l)) := fun l ↦ by
      have heq : g G F l = ‖brehmerReductionOp T G (((orderedSubsetProd T F)† ^ l) h)‖ ^ 2 := by
        simp only [g, orderedSubsetProd_adjoint_pow_brehmerReducedTuple_apply_toSpace,
          norm_brehmerReductionToSpace_apply]
      rw [heq]
      exact tendsto_norm_orderedSubsetProd_adjoint_pow_sq hcontr G _
    have hant := antitone_diag_tendsto hf_r hf_l (fun _ _ ↦ sq_nonneg _) hgf
    exact ⟨hant.2.2.2.1, hant.2.2.2.2⟩
  have hPG_norm : ∀ G : Finset (Fin n),
      ‖P'_G G (brehmerReductionToSpace T G h)‖ ^ 2 =
        ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * ⨅ l, g G F l := fun G ↦ by
    have hlim1 := hP'G_lim G (brehmerReductionToSpace T G h)
    have hlim2 : Tendsto
        (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * g G F l) atTop
        (𝓝 (∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * ⨅ l, g G F l)) :=
      tendsto_finset_sum' G.powerset fun F _ ↦ tendsto_const_nhds.mul (hdiag G F).2
    exact tendsto_nhds_unique hlim1 hlim2
  have hlim_diag : Tendsto
      (fun N ↦ ∑ G : Finset (Fin n), ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * f G F N N)
      atTop (𝓝 (‖Plin h‖ ^ 2)) := by
    rw [lp_norm_sq_eq_sum]
    simp_rw [hPlin_apply h, hPG_norm]
    exact tendsto_finset_sum' Finset.univ fun G _ ↦
      tendsto_finset_sum' G.powerset fun F _ ↦ tendsto_const_nhds.mul (hdiag G F).1
  have hconst : ∀ N : ℕ,
      (∑ G : Finset (Fin n), ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * f G F N N) = ‖h‖ ^ 2 := by
    intro N
    have hdisj : ∀ (G F : Finset (Fin n)), F ∈ G.powerset → Disjoint (Finset.univ \ G) F :=
      fun G F hF ↦ Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_powerset.mp hF hx2)
    have heq_f : (∑ G : Finset (Fin n), ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * f G F N N) =
        ∑ G : Finset (Fin n), ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
          ‖((orderedSubsetProd T ((Finset.univ \ G) ∪ F))† ^ N) h‖ ^ 2 := by
      refine Finset.sum_congr rfl fun G _ ↦ Finset.sum_congr rfl fun F hF ↦ ?_
      congr 1
      dsimp only [f]
      rw [norm_orderedSubsetProd_union_adjoint_pow hq hcomm (hdisj G F hF) N h]
    rw [heq_f]
    by_cases hh0 : ‖h‖ = 0
    · have hh : h = 0 := norm_eq_zero.mp hh0
      subst hh
      simp
    · have hnorm_ne : ‖h‖ ^ 2 ≠ 0 := pow_ne_zero 2 hh0
      let φ : Finset (Fin n) → ℝ := fun E ↦ ‖((orderedSubsetProd T E)† ^ N) h‖ ^ 2 / ‖h‖ ^ 2
      have hφ0 : φ ∅ = 1 := by
        simp [φ, orderedSubsetProd_empty, ← star_eq_adjoint, star_one, one_pow, div_self hnorm_ne]
      have hid := brehmer_subset_sum_identity φ hφ0
      have hmul : (∑ G : Finset (Fin n), ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
            ‖((orderedSubsetProd T ((Finset.univ \ G) ∪ F))† ^ N) h‖ ^ 2) =
          (∑ G : Finset (Fin n), ∑ F ∈ G.powerset,
            (-1 : ℝ) ^ F.card * φ ((Finset.univ \ G) ∪ F)) * ‖h‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun G _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        dsimp only [φ]
        rw [mul_assoc, div_mul_cancel₀ _ hnorm_ne]
      rw [hmul, hid, one_mul]
  simp_rw [hconst] at hlim_diag
  exact tendsto_nhds_unique hlim_diag tendsto_const_nhds

private noncomputable def brehmerDilationPlin {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (H_G : Finset (Fin n) → Type u)
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    (P'_G : ∀ G : Finset (Fin n), brehmerReductionSpace T G →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G)) :
    H →ₗ[ℂ] lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2 where
  toFun h := ⟨fun G ↦ P'_G G (brehmerReductionToSpace T G h), memℓp_of_fintype _⟩
  map_add' h₁ h₂ := lp.ext <| funext fun G ↦ by simp only [map_add]; rfl
  map_smul' c h := lp.ext <| funext fun G ↦ by simp only [map_smul]; rfl

private noncomputable def brehmerDilationP {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ brehmerQClass q H)
    (H_G : Finset (Fin n) → Type u)
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    (P'_G : ∀ G : Finset (Fin n), brehmerReductionSpace T G →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (hP'G_lim : ∀ G (x : brehmerReductionSpace T G), Tendsto
      (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
        ‖((orderedSubsetProd (brehmerReducedTuple hq hT G) F)† ^ l) x‖ ^ 2)
      atTop (𝓝 (‖P'_G G x‖ ^ 2))) :
    H →L[ℂ] lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2 :=
  (brehmerDilationPlin H_G P'_G).mkContinuous 1 fun h ↦ by
    rw [one_mul]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (brehmer_isometry_norm_sq hq hT P'_G hP'G_lim (brehmerDilationPlin H_G P'_G)
        (fun _ _ ↦ rfl) h))

private lemma brehmerDilationP_isometry {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ brehmerQClass q H)
    (H_G : Finset (Fin n) → Type u)
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    (P'_G : ∀ G : Finset (Fin n), brehmerReductionSpace T G →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (hP'G_lim : ∀ G (x : brehmerReductionSpace T G), Tendsto
      (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
        ‖((orderedSubsetProd (brehmerReducedTuple hq hT G) F)† ^ l) x‖ ^ 2)
      atTop (𝓝 (‖P'_G G x‖ ^ 2))) :
    Isometry (brehmerDilationP hq hT H_G P'_G hP'G_lim) :=
  AddMonoidHomClass.isometry_of_norm _ fun h ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (brehmer_isometry_norm_sq hq hT P'_G hP'G_lim (brehmerDilationPlin H_G P'_G)
        (fun _ _ ↦ rfl) h)

private noncomputable def brehmerDilationV {n : ℕ} (H_G : Finset (Fin n) → Type u)
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    (V_G : ∀ G : Finset (Fin n), Fin n →
      HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (hVG_norm : ∀ G i, ‖V_G G i‖ ≤ 1) (j : Fin n) :
    lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2 →L[ℂ]
      lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2 :=
  lpDiagOp (fun G ↦ V_G G j) zero_le_one (fun G ↦ hVG_norm G j)

private lemma brehmerDilationV_apply {n : ℕ} (H_G : Finset (Fin n) → Type u)
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    (V_G : ∀ G : Finset (Fin n), Fin n →
      HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (hVG_norm : ∀ G i, ‖V_G G i‖ ≤ 1) (G : Finset (Fin n)) (j : Fin n)
    (f : lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2) :
    brehmerDilationV H_G V_G hVG_norm j f G = V_G G j (f G) :=
  rfl

private lemma brehmerDilationV_dc {n : ℕ} {q : Fin n → Fin n → ℂ}
    (H_G : Finset (Fin n) → Type u)
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    [∀ G, CompleteSpace (H_G G)]
    (V_G : ∀ G : Finset (Fin n), Fin n →
      HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (hVG_norm : ∀ G i, ‖V_G G i‖ ≤ 1)
    (hVG_dc : ∀ G, IsDoublyQCommuting q (V_G G)) :
    IsDoublyQCommuting q (brehmerDilationV H_G V_G hVG_norm) := by
  rw [isDoublyQCommuting_iff]
  refine ⟨isQCommuting_iff.mpr fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [brehmerDilationV]
    rw [lpDiagOp_comp, lpDiagOp_comp, lpDiagOp_smul]
    exact lpDiagOp_congr _ _ _ _ fun G ↦
      isQCommuting_iff.mp (isDoublyQCommuting_iff.mp (hVG_dc G)).1 i j
  · have hadj : (brehmerDilationV H_G V_G hVG_norm j)† =
        lpDiagOp (fun G ↦ (V_G G j)†) zero_le_one
          (fun G ↦ by simpa only [ContinuousLinearMap.adjoint.norm_map] using hVG_norm G j) :=
      lpDiagOp_adjoint (fun G ↦ V_G G j) zero_le_one (fun G ↦ hVG_norm G j)
    dsimp only [brehmerDilationV] at hadj ⊢
    rw [hadj, lpDiagOp_comp, lpDiagOp_comp, lpDiagOp_smul]
    exact lpDiagOp_congr _ _ _ _ fun G ↦ (isDoublyQCommuting_iff.mp (hVG_dc G)).2 i j hij

private lemma brehmerDilationP_inter {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ brehmerQClass q H)
    (H_G : Finset (Fin n) → Type u)
    [∀ G, NormedAddCommGroup (H_G G)] [∀ G, InnerProductSpace ℂ (H_G G)]
    [∀ G, CompleteSpace (H_G G)]
    (V_G : ∀ G : Finset (Fin n), Fin n →
      HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (P'_G : ∀ G : Finset (Fin n), brehmerReductionSpace T G →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) (H_G G))
    (hVG_norm : ∀ G i, ‖V_G G i‖ ≤ 1)
    (hP'G_inter : ∀ G i, P'_G G ∘L (brehmerReducedTuple hq hT G i)† = (V_G G i)† ∘L P'_G G)
    (hP'G_lim : ∀ G (x : brehmerReductionSpace T G), Tendsto
      (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card *
        ‖((orderedSubsetProd (brehmerReducedTuple hq hT G) F)† ^ l) x‖ ^ 2)
      atTop (𝓝 (‖P'_G G x‖ ^ 2)))
    (j : Fin n) :
    brehmerDilationP hq hT H_G P'_G hP'G_lim ∘L (T j)† =
      (brehmerDilationV H_G V_G hVG_norm j)† ∘L brehmerDilationP hq hT H_G P'_G hP'G_lim := by
  have hadj : (brehmerDilationV H_G V_G hVG_norm j)† =
      lpDiagOp (fun G ↦ (V_G G j)†) zero_le_one
        (fun G ↦ by simpa only [ContinuousLinearMap.adjoint.norm_map] using hVG_norm G j) :=
    lpDiagOp_adjoint (fun G ↦ V_G G j) zero_le_one (fun G ↦ hVG_norm G j)
  rw [hadj]
  apply ContinuousLinearMap.ext
  intro h
  apply lp.ext
  funext G
  change P'_G G (brehmerReductionToSpace T G (((T j)†) h)) =
    ((V_G G j)†) (P'_G G (brehmerReductionToSpace T G h))
  rw [← adjoint_brehmerReducedTuple_apply_toSpace hq hT G j h]
  exact DFunLike.congr_fun (hP'G_inter G j) (brehmerReductionToSpace T G h)

/-- **Brehmer $q$-commuting isometric dilation theorem (Theorem 3.9)**: for every tuple
$T \in \mathfrak{B}^{q,n}(\mathcal{H})$, there exist Hilbert spaces $(\mathcal{H}_G)_{G}$,
doubly $q$-commuting tuples $V_G = (V_{G,1}, \dots, V_{G,n})$ on
$H^2_{\mathcal{H}_G}(\mathbb{D}^{|G|})$, their direct sum $V = \bigoplus_G V_G$ on
$\mathcal{K} = \bigoplus_G H^2_{\mathcal{H}_G}(\mathbb{D}^{|G|})$, and an isometry
$\Pi : \mathcal{H} \to \mathcal{K}$ such that $\Pi T_j^* = V_j^* \Pi$ (so $V$ is a doubly
$q$-commuting isometric co-extension dilation of $T$), where $V_{G,i}$ is a rotational shift for
$i \in G$ and unitary for $j \notin G$. -/
theorem brehmer_isometric_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ brehmerQClass q H) :
    ∃ (H_G : Finset (Fin n) → Type u)
      (_ : ∀ G, NormedAddCommGroup (H_G G))
      (_ : ∀ G, InnerProductSpace ℂ (H_G G))
      (_ : ∀ G, CompleteSpace (H_G G))
      (V_G : ∀ G : Finset (Fin n), Fin n →
        HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) (H_G G))
      (V : Fin n →
        lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2 →L[ℂ]
        lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2)
      (P : H →L[ℂ]
        lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2),
      Isometry P ∧
      (∀ i, Isometry (V i)) ∧
      IsDoublyQCommuting q V ∧
      V ∈ brehmerQClass q
        (lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2) ∧
      (∀ j, P ∘L (T j)† = (V j)† ∘L P) ∧
      (∀ j, P† ∘L V j ∘L P = T j) ∧
      (∀ k : Fin n →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k) ∧
      (∀ G j f, V j f G = V_G G j (f G)) ∧
      (∀ G i, Isometry (V_G G i)) ∧
      (∀ G, IsDoublyQCommuting q (V_G G)) ∧
      (∀ G (i : Fin n) (hi : i ∈ G),
        V_G G i = rotationalShift (fun a b ↦ q (G.orderEmbOfFin rfl a) (G.orderEmbOfFin rfl b))
          (H_G G) ((G.orderIsoOfFin rfl).symm ⟨i, hi⟩)) ∧
      (∀ G (j : Fin n), j ∉ G →
        V_G G j ∈ unitary (HardyMultidisk.HardySpace (Fin G.card) (H_G G) →L[ℂ]
          HardyMultidisk.HardySpace (Fin G.card) (H_G G))) := by
  obtain ⟨H_G, instN, instI, instC, V_G, P'_G, hVG_iso, hVG_unit, hVG_dc,
      hP'G_inter, hP'G_lim, hVG_rot⟩ := brehmer_coiso_family hq hT
  have hVG_norm : ∀ G i, ‖V_G G i‖ ≤ 1 := fun G i ↦
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [(hVG_iso G i).norm_map_of_map_zero (map_zero _), one_mul]
  let V := brehmerDilationV H_G V_G hVG_norm
  let P := brehmerDilationP hq hT H_G P'_G hP'G_lim
  have hV_iso : ∀ i, Isometry (V i) := fun i ↦
    lpDiagOp_isometry (fun G ↦ V_G G i) zero_le_one (fun G ↦ hVG_norm G i) (fun G ↦ hVG_iso G i)
  have hV_dc : IsDoublyQCommuting q V := brehmerDilationV_dc H_G V_G hVG_norm hVG_dc
  have hV_brehmer : V ∈ brehmerQClass q
      (lp (fun G : Finset (Fin n) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2) :=
    mem_brehmerQClass_iff.mpr
      ⟨mem_qContractionClass_iff.mpr
        ⟨fun i ↦ opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [(hV_iso i).norm_map_of_map_zero (map_zero _), one_mul],
         (isDoublyQCommuting_iff.mp hV_dc).1⟩,
       hV_dc.satisfiesBrehmerPositivity hq fun i ↦ opNorm_le_bound _ zero_le_one fun x ↦ by
         rw [(hV_iso i).norm_map_of_map_zero (map_zero _), one_mul]⟩
  have hP_iso : Isometry P := brehmerDilationP_isometry hq hT H_G P'_G hP'G_lim
  have hP_inter : ∀ j, P ∘L (T j)† = (V j)† ∘L P := fun j ↦
    brehmerDilationP_inter hq hT H_G V_G P'_G hVG_norm hP'G_inter hP'G_lim j
  obtain ⟨hcoext, hpow⟩ := coext_and_pow_of_isometry_intertwining hP_iso hP_inter
  exact ⟨H_G, instN, instI, instC, V_G, V, P,
    hP_iso, hV_iso, hV_dc, hV_brehmer, hP_inter, hcoext, hpow,
    fun G j f ↦ brehmerDilationV_apply H_G V_G hVG_norm G j f,
    hVG_iso, hVG_dc, hVG_rot, hVG_unit⟩

end MainDilationTheorem

section Remarks

/-- **Remark 3.10(1)**: any doubly $q$-commuting tuple of isometries on a Hilbert space $K$
satisfies Brehmer positivity and hence belongs to $\mathfrak{B}^{q,n}(K)$. -/
theorem brehmer_dilation_mem_brehmerQClass {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {V : Fin n → K →L[ℂ] K} (hViso : ∀ i, Isometry (V i))
    (hdq : IsDoublyQCommuting q V) :
    V ∈ brehmerQClass q K := by
  have hcontr : ∀ i, ‖V i‖ ≤ 1 := fun i ↦
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [(hViso i).norm_map_of_map_zero (map_zero _), one_mul]
  exact mem_brehmerQClass_iff.mpr
    ⟨mem_qContractionClass_iff.mpr ⟨hcontr, (isDoublyQCommuting_iff.mp hdq).1⟩,
     hdq.satisfiesBrehmerPositivity hq hcontr⟩

private lemma subtupleSzegoInv_insert_of_qComm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcomm : IsQCommuting q T)
    {G : Finset (Fin n)} {m : Fin n} (hm : m ∉ G) :
    subtupleSzegoInv T (insert m G) =
      subtupleSzegoInv T G - T m ∘L subtupleSzegoInv T G ∘L (T m)† := by
  have hinj : Set.InjOn (insert m) (G.powerset : Set (Finset (Fin n))) := by
    intro F₁ hF₁ F₂ hF₂ heq
    have h1 : m ∉ F₁ := fun h ↦ hm (Finset.mem_powerset.mp hF₁ h)
    have h2 : m ∉ F₂ := fun h ↦ hm (Finset.mem_powerset.mp hF₂ h)
    have h3 := congrArg (fun s : Finset (Fin n) ↦ s.erase m) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3
  have hdisj : Disjoint G.powerset (G.powerset.image (insert m)) := by
    rw [Finset.disjoint_left]
    intro F hF himg
    rcases Finset.mem_image.mp himg with ⟨F', _, rfl⟩
    exact hm (Finset.mem_powerset.mp hF (Finset.mem_insert_self m F'))
  rw [subtupleSzegoInv_def, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image hinj, ← subtupleSzegoInv_def, sub_eq_add_neg]
  congr 1
  rw [subtupleSzegoInv_def]
  change ∑ F ∈ G.powerset, ((-1 : ℂ) ^ (insert m F).card) •
      (orderedSubsetProd T (insert m F) ∘L (orderedSubsetProd T (insert m F))†) =
    -(T m * (∑ F ∈ G.powerset, ((-1 : ℂ) ^ F.card) •
      (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†)) * (T m)†)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hmF : m ∉ F := fun h ↦ hm (Finset.mem_powerset.mp hF h)
  obtain ⟨ω, hω, hfac⟩ := exists_unitary_scalar_erase_orderedSubsetProd hq hcomm
    (Finset.mem_insert_self m F)
  rw [Finset.erase_insert hmF] at hfac
  have hadj : (orderedSubsetProd T (insert m F))† =
      starRingEnd ℂ ω • ((orderedSubsetProd T F)† ∘L (T m)†) := by
    rw [hfac, ← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_comp, Complex.star_def]
  have hmul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  rw [Finset.card_insert_of_notMem hmF, pow_succ, mul_neg_one, neg_smul]
  congr 1
  change ((-1 : ℂ) ^ F.card) •
      (orderedSubsetProd T (insert m F) ∘L (orderedSubsetProd T (insert m F))†) =
    T m * (((-1 : ℂ) ^ F.card) • (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†)) * (T m)†
  rw [hadj, hfac, smul_comp, comp_smul, smul_smul, smul_smul, mul_assoc, hmul, mul_one,
    mul_smul_comm, smul_mul_assoc]
  simp only [ContinuousLinearMap.mul_def, comp_assoc]

/-- **Remark 3.10(2), Part A**: every pure tuple $T \in \mathcal{T}^{q,n}(\mathcal{H})$
satisfying Szegő positivity satisfies Brehmer positivity and therefore belongs to
$\mathfrak{B}^{q,n}(\mathcal{H})$. -/
theorem pure_szego_mem_brehmerQClass {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpure : OperatorDilation.IsPure T) (hpos : SatisfiesSzegoPositivity T) :
    T ∈ brehmerQClass q H := by
  have hcomm : IsQCommuting q T := (mem_qContractionClass_iff.mp hT).2
  have hdesc : ∀ k : ℕ, ∀ G : Finset (Fin n), n - G.card ≤ k → 0 ≤ subtupleSzegoInv T G := by
    intro k
    induction k with
    | zero =>
      intro G hk
      have hcard : G.card = n := by
        have hle : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
        omega
      have huniv : G = Finset.univ := Finset.eq_univ_of_card G (by rw [hcard, Fintype.card_fin])
      subst huniv
      rw [← szegoInv_eq_subtupleSzegoInv_univ]
      exact satisfiesSzegoPositivity_iff.mp hpos
    | succ k ih =>
      intro G hk
      by_cases huniv : G = Finset.univ
      · subst huniv
        rw [← szegoInv_eq_subtupleSzegoInv_univ]
        exact satisfiesSzegoPositivity_iff.mp hpos
      · have hne : (Finset.univ \ G).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
          huniv (Finset.eq_univ_iff_forall.mpr fun i ↦ by
            by_contra hi
            have : i ∈ Finset.univ \ G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
            rw [h0] at this; cases this)
        obtain ⟨m, hm_sdiff⟩ := hne
        have hm : m ∉ G := (Finset.mem_sdiff.mp hm_sdiff).2
        have hnext : 0 ≤ subtupleSzegoInv T (insert m G) :=
          ih (insert m G) (by rw [Finset.card_insert_of_notMem hm]; omega)
        have hdiff := subtupleSzegoInv_insert_of_qComm hq hcomm hm
        rw [nonneg_iff_isPositive, isPositive_def']
        refine ⟨isSelfAdjoint_subtupleSzegoInv T G, fun h ↦ ?_⟩
        let A := subtupleSzegoInv T G
        let B := subtupleSzegoInv T (insert m G)
        have hstep : ∀ p : ℕ, RCLike.re ⟪B (((T m)† ^ p) h), ((T m)† ^ p) h⟫_ℂ =
            RCLike.re ⟪A (((T m)† ^ p) h), ((T m)† ^ p) h⟫_ℂ -
              RCLike.re ⟪A (((T m)† ^ (p + 1)) h), ((T m)† ^ (p + 1)) h⟫_ℂ := fun p ↦ by
          have hB : B = A - T m ∘L A ∘L (T m)† := hdiff
          rw [hB, sub_apply, inner_sub_left, map_sub, comp_apply, comp_apply,
            ← adjoint_inner_right (T m), pow_succ', ContinuousLinearMap.mul_def, comp_apply]
        have htele : ∀ N : ℕ,
            RCLike.re ⟪A (((T m)† ^ N) h), ((T m)† ^ N) h⟫_ℂ =
              RCLike.re ⟪A h, h⟫_ℂ -
                ∑ p ∈ Finset.range N, RCLike.re ⟪B (((T m)† ^ p) h), ((T m)† ^ p) h⟫_ℂ := fun N ↦ by
          induction N with
          | zero => simp
          | succ N ihN =>
            rw [Finset.sum_range_succ, ← sub_sub, ← ihN, hstep N]
            ring
        have hle : ∀ N : ℕ, RCLike.re ⟪A (((T m)† ^ N) h), ((T m)† ^ N) h⟫_ℂ ≤
            RCLike.re ⟪A h, h⟫_ℂ := fun N ↦ by
          rw [htele N]
          have hsum_nonneg : 0 ≤ ∑ p ∈ Finset.range N,
              RCLike.re ⟪B (((T m)† ^ p) h), ((T m)† ^ p) h⟫_ℂ :=
            Finset.sum_nonneg fun p _ ↦ (nonneg_iff_isPositive.mp hnext).re_inner_nonneg_left _
          linarith
        have hlim : Tendsto (fun N ↦ RCLike.re ⟪A (((T m)† ^ N) h), ((T m)† ^ N) h⟫_ℂ)
            atTop (𝓝 0) := by
          have hp := (OperatorDilation.isPure_iff.mp hpure) m h
          have hcont : Continuous fun x : H ↦ RCLike.re ⟪A x, x⟫_ℂ :=
            (RCLike.reCLM (K := ℂ)).continuous.comp (A.continuous.inner continuous_id)
          have h0 : RCLike.re ⟪A 0, 0⟫_ℂ = 0 := by simp
          simpa only [h0, Function.comp_def] using (hcont.tendsto 0).comp hp
        exact le_of_tendsto hlim (Eventually.of_forall hle)
  exact mem_brehmerQClass_iff.mpr ⟨hT, satisfiesBrehmerPositivity_iff.mpr fun G ↦
    hdesc (n - G.card) G le_rfl⟩

private lemma norm_pow_le_one_of_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) :
    ∀ k : ℕ, ‖A ^ k‖ ≤ 1
  | 0 => by rw [pow_zero]; exact norm_id_le
  | k + 1 => by
    rw [pow_succ, ContinuousLinearMap.mul_def]
    exact (opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_pow_le_one_of_le_one hA k) hA (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))

/-- **Remark 3.10(2), Part B**: for any pure tuple $T \in \mathcal{T}^{q,n}(\mathcal{H})$,
the reduction operator satisfies $X_G = 0$ for every proper subset $G \subsetneq \{1,\dots,n\}$
and $X_{\{1,\dots,n\}} = I_{\mathcal{H}}$. -/
theorem brehmerReductionOp_of_isPure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpure : OperatorDilation.IsPure T) :
    (∀ G : Finset (Fin n), G ≠ Finset.univ → brehmerReductionOp T G = 0) ∧
      brehmerReductionOp T Finset.univ = 1 := by
  have hT' := mem_qContractionClass_iff.mp hT
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := hT'.1
  have hcomm : IsQCommuting q T := hT'.2
  refine ⟨fun G hG ↦ ?_, ?_⟩
  · have hne : (Finset.univ \ G).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hG (Finset.eq_univ_iff_forall.mpr fun i ↦ by
        by_contra hi
        have : i ∈ Finset.univ \ G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        rw [h0] at this; cases this)
    obtain ⟨m, hm⟩ := hne
    ext h
    rw [zero_apply, ← norm_eq_zero, ← sq_eq_zero_iff (a := ‖brehmerReductionOp T G h‖)]
    have hlim1 := tendsto_norm_orderedSubsetProd_adjoint_pow_sq hcontr G h
    have hle : ∀ l : ℕ, ‖((orderedSubsetProd T (Finset.univ \ G))† ^ l) h‖ ^ 2 ≤
        ‖((T m)† ^ l) h‖ ^ 2 := fun l ↦ by
      let F := Finset.univ \ G
      have hl_perm : ∀ l : ℕ, (List.replicate l (F.sort (· ≤ ·))).flatten.Perm
          (List.replicate l m ++
            (List.replicate l ((F.erase m).sort (· ≤ ·))).flatten) := fun l ↦ by
        have h1 : (F.sort (· ≤ ·)).Perm (m :: (F.erase m).sort (· ≤ ·)) := by
          refine (List.perm_ext_iff_of_nodup (F.sort_nodup _) ?_).mpr fun x ↦ ?_
          · exact List.nodup_cons.mpr ⟨by simp, (F.erase m).sort_nodup _⟩
          · simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
            exact ⟨fun hx ↦ by by_cases hxm : x = m <;> [exact Or.inl hxm; exact Or.inr ⟨hxm, hx⟩],
              by rintro (rfl | ⟨_, hx⟩) <;> [exact hm; exact hx]⟩
        induction l with
        | zero => simp
        | succ l ih =>
          simp only [List.replicate_succ, List.flatten_cons]
          exact ((h1.append ih).trans (by
            simpa only [List.cons_append] using List.Perm.cons m
              (List.perm_append_comm_assoc ((F.erase m).sort (· ≤ ·)) (List.replicate l m) _)))
      have hprod_eq : ∀ (L : List (Fin n)) (k : ℕ),
          ((List.replicate k L).flatten.map T).prod = (L.map T).prod ^ k := fun L k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih,
            pow_succ', ContinuousLinearMap.mul_def]
      have hrep_m : ∀ k : ℕ, ((List.replicate k m).map T).prod = T m ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k' ih =>
          rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, pow_succ',
            ContinuousLinearMap.mul_def]
      obtain ⟨ω, hω, heq⟩ := exists_unitary_scalar_list_prod_of_perm hq hcomm (hl_perm l)
      rw [hprod_eq, ← orderedSubsetProd_def, List.map_append, List.prod_append, hrep_m l] at heq
      have hadj := congrArg ContinuousLinearMap.adjoint heq
      simp only [← star_eq_adjoint, star_pow, star_smul, star_mul, Complex.star_def] at hadj
      simp only [star_eq_adjoint] at hadj
      have happ := DFunLike.congr_fun hadj h
      rw [happ, smul_apply, norm_smul, RCLike.norm_conj, hω, one_mul,
        ContinuousLinearMap.mul_def, comp_apply]
      have hnorm_rest : ‖(((List.replicate l ((F.erase m).sort (· ≤ ·))).flatten.map T).prod)†‖ ≤
          1 := by
        rw [ContinuousLinearMap.adjoint.norm_map, hprod_eq]
        have hF' : ‖orderedSubsetProd T (F.erase m)‖ ≤ 1 :=
          norm_orderedSubsetProd_le_one hcontr (F.erase m)
        rw [orderedSubsetProd_def] at hF'
        exact norm_pow_le_one_of_le_one hF' l
      have hn : ‖((((List.replicate l ((F.erase m).sort (· ≤ ·))).flatten.map T).prod)†)
          (((T m)† ^ l) h)‖ ≤ ‖((T m)† ^ l) h‖ :=
        (_root_.ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hnorm_rest)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
    have hzero : Tendsto (fun l : ℕ ↦ ‖((T m)† ^ l) h‖ ^ 2) atTop (𝓝 0) := by
      have hp := tendsto_zero_iff_norm_tendsto_zero.mp ((OperatorDilation.isPure_iff.mp hpure) m h)
      simpa only [sq, zero_mul] using hp.mul hp
    exact tendsto_nhds_unique hlim1 (squeeze_zero (fun _ ↦ sq_nonneg _) hle hzero)
  · have hlim : brehmerTailLimit T Finset.univ = 1 := by
      ext h
      have h1 := tendsto_brehmerTailSeq hcontr Finset.univ h
      have h2 : (fun m ↦ brehmerTailSeq T Finset.univ m h) = fun _ ↦ h := by
        ext m
        rw [brehmerTailSeq_def]
        simp [orderedSubsetProd_empty, ← star_eq_adjoint, star_one, one_pow]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    rw [brehmerReductionOp_def, hlim, posSqrt_one]

end Remarks

section NonVacuityWitness

private noncomputable def brehmerWitnessMkOp
    (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let e := EuclideanSpace.equiv (Fin 2) ℂ
  e.symm.toContinuousLinearMap ∘L f.toContinuousLinearMap ∘L e.toContinuousLinearMap

private lemma brehmerWitnessMkOp_apply
    (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (brehmerWitnessMkOp f x) i = f (fun j ↦ x j) i :=
  rfl

private noncomputable def brehmerWitnessTuple :
    Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ![brehmerWitnessMkOp
      { toFun := fun v ↦ ![v 0, -v 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp },
    brehmerWitnessMkOp
      { toFun := fun v ↦ ![(1 / 2 : ℂ) * v 1, (1 / 2 : ℂ) * v 0]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring) }]

private lemma brehmerWitnessTuple_contr (i : Fin 2) : ‖brehmerWitnessTuple i‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hnorm : ∀ y : EuclideanSpace ℂ (Fin 2), ‖y‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm, hnorm]
  fin_cases i
  · have h0 : (brehmerWitnessTuple 0 x) 0 = x 0 := rfl
    have h1 : (brehmerWitnessTuple 0 x) 1 = -x 1 := rfl
    change ‖(brehmerWitnessTuple 0 x) 0‖ ^ 2 + ‖(brehmerWitnessTuple 0 x) 1‖ ^ 2 ≤
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    rw [h0, h1, norm_neg]
  · have h0 : (brehmerWitnessTuple 1 x) 0 = (1 / 2 : ℂ) * x 1 := rfl
    have h1 : (brehmerWitnessTuple 1 x) 1 = (1 / 2 : ℂ) * x 0 := rfl
    have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    change ‖(brehmerWitnessTuple 1 x) 0‖ ^ 2 + ‖(brehmerWitnessTuple 1 x) 1‖ ^ 2 ≤
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    rw [h0, h1, norm_mul, norm_mul, hn]
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

private lemma brehmerWitnessTuple_zero_apply (x : EuclideanSpace ℂ (Fin 2)) :
    (brehmerWitnessTuple 0 x).ofLp 0 = x.ofLp 0 ∧
      (brehmerWitnessTuple 0 x).ofLp 1 = -x.ofLp 1 :=
  ⟨rfl, rfl⟩

private lemma brehmerWitnessTuple_one_apply (x : EuclideanSpace ℂ (Fin 2)) :
    (brehmerWitnessTuple 1 x).ofLp 0 = (1 / 2 : ℂ) * x.ofLp 1 ∧
      (brehmerWitnessTuple 1 x).ofLp 1 = (1 / 2 : ℂ) * x.ofLp 0 :=
  ⟨rfl, rfl⟩

private lemma brehmerWitnessTuple_adjoint (i : Fin 2) :
    (brehmerWitnessTuple i)† = brehmerWitnessTuple i := by
  refine ((eq_adjoint_iff (brehmerWitnessTuple i) (brehmerWitnessTuple i)).mpr fun x y ↦ ?_).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i
  · dsimp only; simp [brehmerWitnessTuple, brehmerWitnessMkOp_apply]
  · dsimp only; simp [brehmerWitnessTuple, brehmerWitnessMkOp_apply]; ring

private lemma brehmerWitnessTuple_01 :
    brehmerWitnessTuple 0 ∘L brehmerWitnessTuple 1 =
      -(brehmerWitnessTuple 1 ∘L brehmerWitnessTuple 0) := by
  refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun k ↦ ?_
  revert k
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [comp_apply, (brehmerWitnessTuple_zero_apply _).1, (brehmerWitnessTuple_one_apply _).1,
      neg_apply, PiLp.neg_apply, comp_apply,
      (brehmerWitnessTuple_one_apply _).1, (brehmerWitnessTuple_zero_apply _).2]
    ring
  · rw [comp_apply, (brehmerWitnessTuple_zero_apply _).2, (brehmerWitnessTuple_one_apply _).2,
      neg_apply, PiLp.neg_apply, comp_apply,
      (brehmerWitnessTuple_one_apply _).2, (brehmerWitnessTuple_zero_apply _).1]

private lemma brehmerWitnessTuple_10 :
    brehmerWitnessTuple 1 ∘L brehmerWitnessTuple 0 =
      -(brehmerWitnessTuple 0 ∘L brehmerWitnessTuple 1) := by
  refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun k ↦ ?_
  revert k
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [comp_apply, (brehmerWitnessTuple_one_apply _).1, (brehmerWitnessTuple_zero_apply _).2,
      neg_apply, PiLp.neg_apply, comp_apply,
      (brehmerWitnessTuple_zero_apply _).1, (brehmerWitnessTuple_one_apply _).1]
    ring
  · rw [comp_apply, (brehmerWitnessTuple_one_apply _).2, (brehmerWitnessTuple_zero_apply _).1,
      neg_apply, PiLp.neg_apply, comp_apply,
      (brehmerWitnessTuple_zero_apply _).2, (brehmerWitnessTuple_one_apply _).2]
    ring

private lemma brehmerWitnessTuple_anti : IsAntiCommuting brehmerWitnessTuple := by
  rw [isAntiCommuting_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact brehmerWitnessTuple_01
  · exact brehmerWitnessTuple_10
  · exact absurd rfl hij

private lemma brehmerWitnessTuple_noncomm :
    brehmerWitnessTuple 0 ∘L brehmerWitnessTuple 1 ≠
      brehmerWitnessTuple 1 ∘L brehmerWitnessTuple 0 := fun heq ↦ by
  let e := EuclideanSpace.equiv (Fin 2) ℂ
  have hval := congr_arg
    (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (A (e.symm ![0, 1])).ofLp 0) heq
  rw [comp_apply, (brehmerWitnessTuple_zero_apply _).1, (brehmerWitnessTuple_one_apply _).1,
    comp_apply, (brehmerWitnessTuple_one_apply _).1, (brehmerWitnessTuple_zero_apply _).2] at hval
  have h1 : (e.symm ![0, 1] : EuclideanSpace ℂ (Fin 2)).ofLp 1 = 1 := rfl
  rw [h1] at hval
  norm_num at hval

private lemma brehmerWitnessTuple_not_pure : ¬ OperatorDilation.IsPure brehmerWitnessTuple := by
  intro hpure
  let e := EuclideanSpace.equiv (Fin 2) ℂ
  let x₀ : EuclideanSpace ℂ (Fin 2) := e.symm ![1, 0]
  have hnorm : ∀ y : EuclideanSpace ℂ (Fin 2), ‖y‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hx₀_norm : ‖x₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hnorm]
    simp [x₀, e]
  have hT0_iso : ∀ y : EuclideanSpace ℂ (Fin 2),
      ‖brehmerWitnessTuple 0 y‖ ^ 2 = ‖y‖ ^ 2 := fun y ↦ by
    rw [hnorm, hnorm]
    have h0 : (brehmerWitnessTuple 0 y) 0 = y 0 := rfl
    have h1 : (brehmerWitnessTuple 0 y) 1 = -y 1 := rfl
    rw [h0, h1, norm_neg]
  have hpow_norm : ∀ m : ℕ, ‖((brehmerWitnessTuple 0)† ^ m) x₀‖ = 1 := fun m ↦ by
    rw [brehmerWitnessTuple_adjoint 0]
    induction m with
    | zero => simp [hx₀_norm]
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [hT0_iso, ih, one_pow]
  have hlim := tendsto_zero_iff_norm_tendsto_zero.mp
    ((OperatorDilation.isPure_iff.mp hpure) 0 x₀)
  simp_rw [hpow_norm] at hlim
  exact zero_ne_one (tendsto_nhds_unique hlim tendsto_const_nhds)

private lemma brehmerWitness_dilation_noncomm {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : Fin 2 → H →L[ℂ] H} {V : Fin 2 → K →L[ℂ] K} {P : H →L[ℂ] K}
    (hnoncomm : T 0 ∘L T 1 ≠ T 1 ∘L T 0)
    (hP_inter : ∀ j, P ∘L (T j)† = (V j)† ∘L P)
    (hcoext : ∀ j, P† ∘L V j ∘L P = T j) :
    V 0 ∘L V 1 ≠ V 1 ∘L V 0 := fun heq ↦ by
  have hcomp : ∀ i j : Fin 2, P† ∘L (V i ∘L V j) ∘L P = T i ∘L T j := fun i j ↦ by
    have hi := congrArg ContinuousLinearMap.adjoint (hP_inter i)
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint] at hi
    calc P† ∘L (V i ∘L V j) ∘L P = ((P† ∘L V i) ∘L V j) ∘L P := by simp only [comp_assoc]
      _ = (T i ∘L P†) ∘L V j ∘L P := by rw [← hi, comp_assoc]
      _ = T i ∘L (P† ∘L V j ∘L P) := by simp only [comp_assoc]
      _ = T i ∘L T j := by rw [hcoext j]
  apply hnoncomm
  calc T 0 ∘L T 1 = P† ∘L (V 0 ∘L V 1) ∘L P := (hcomp 0 1).symm
    _ = P† ∘L (V 1 ∘L V 0) ∘L P := by rw [heq]
    _ = T 1 ∘L T 0 := hcomp 1 0

/-- Non-vacuity witness for Theorem 3.9: the non-pure, non-commuting anti-commuting contraction
pair $T_0 = \mathrm{diag}(1, -1)$ (unitary) and
$T_1 = \frac{1}{2}\begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$ on $\mathbb{C}^2$ belongs to
$\mathfrak{B}^{q,2}(\mathbb{C}^2)$ and admits a non-commuting doubly anti-commuting isometric
co-extension dilation $(V_0, V_1)$. -/
theorem brehmer_dilation_witness :
    ∃ (T : Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      T 0 ∘L T 1 ≠ T 1 ∘L T 0 ∧
      T ∈ brehmerQClass (antiCommutingSystem 2) (EuclideanSpace ℂ (Fin 2)) ∧
      ¬ OperatorDilation.IsPure T ∧
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (V : Fin 2 → K →L[ℂ] K)
        (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] K),
        Isometry P ∧
        (∀ i, Isometry (V i)) ∧
        IsDoublyQCommuting (antiCommutingSystem 2) V ∧
        V ∈ brehmerQClass (antiCommutingSystem 2) K ∧
        V 0 ∘L V 1 ≠ V 1 ∘L V 0 ∧
        (∀ j, P ∘L (T j)† = (V j)† ∘L P) ∧
        (∀ j, P† ∘L V j ∘L P = T j) ∧
        (∀ k : Fin 2 →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k) := by
  have hqcomm : IsQCommuting (antiCommutingSystem 2) brehmerWitnessTuple :=
    isQCommuting_antiCommutingSystem_iff.mpr brehmerWitnessTuple_anti
  have hdc : IsDoublyQCommuting (antiCommutingSystem 2) brehmerWitnessTuple := by
    rw [isDoublyQCommuting_iff]
    refine ⟨hqcomm, fun i j hij ↦ ?_⟩
    rw [brehmerWitnessTuple_adjoint j, isQCommuting_iff.mp hqcomm i j]
    simp [antiCommutingSystem_of_ne hij]
  have hbrehmer : brehmerWitnessTuple ∈
      brehmerQClass (antiCommutingSystem 2) (EuclideanSpace ℂ (Fin 2)) :=
    mem_brehmerQClass_iff.mpr
      ⟨mem_qContractionClass_iff.mpr ⟨brehmerWitnessTuple_contr, hqcomm⟩,
       hdc.satisfiesBrehmerPositivity (isQSystem_antiCommutingSystem 2) brehmerWitnessTuple_contr⟩
  obtain ⟨H_G, instN, instI, instC, V_G, V, P, hP_iso, hV_iso, hV_dc, hV_br,
      hP_inter, hcoext, hpow, -⟩ :=
    brehmer_isometric_dilation (isQSystem_antiCommutingSystem 2) hbrehmer
  let _ := instN
  let _ := instI
  let _ := instC
  let K := lp (fun G : Finset (Fin 2) ↦ HardyMultidisk.HardySpace (Fin G.card) (H_G G)) 2
  have hV_noncomm : V 0 ∘L V 1 ≠ V 1 ∘L V 0 :=
    brehmerWitness_dilation_noncomm brehmerWitnessTuple_noncomm hP_inter hcoext
  exact ⟨brehmerWitnessTuple, brehmerWitnessTuple_noncomm, hbrehmer, brehmerWitnessTuple_not_pure,
    K, inferInstance, inferInstance, inferInstance, V, P,
    hP_iso, hV_iso, hV_dc, hV_br, hV_noncomm, hP_inter, hcoext, hpow⟩

end NonVacuityWitness

end Papers.arxiv_2210_10617
