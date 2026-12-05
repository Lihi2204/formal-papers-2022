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

public import Papers.arxiv_2210_10617.BrehmerReductions
public import Papers.arxiv_2210_10617.SzegoPositivity
public import PaperLib.Analysis.OperatorDilation.SkewCommutingExtension

/-!
# Co-isometric Hardy Dilation Lemma for $q$-Commuting Contractions

This module formalizes Lemma 3.7 of `arXiv:2210.10617v1` under standard
Lean axioms: whenever $T \in \mathcal{T}^{q,n}(\mathcal{H})$ satisfies
$\mathbb{S}_{|G|}^{-1}(T(G), T(G)^*) \ge 0$ and every $T_j$ ($j \notin G$) is a co-isometry,
there exist a Hilbert space $\mathcal{H}_G$, $q$-commuting unitaries $(U_j)_{j \notin G}$, doubly
$q$-commuting isometries $V_1, \dots, V_n$ on $H^2_{\mathcal{H}_G}(\mathbb{D}^{|G|})$ (rotational
shifts on $G$ and $(I \otimes U_j) R_{[q]_j}^2$ on $\overline{G}$), and an intertwining operator
$\Pi_G : \mathcal{H} \to H^2_{\mathcal{H}_G}(\mathbb{D}^{|G|})$.

## Main declarations

- `Papers.arxiv_2210_10617.exists_coisometry_hardy_dilation`: Lemma 3.7.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Lemma 3.7 (`\label{coisometry}`, lines 827–913): `exists_coisometry_hardy_dilation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal

universe u

section InternalUtilities

private lemma hardyCoeffCLM_comp_coordShift {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F)
    (a : ι) :
    hardyCoeffCLM ι A ∘L HardyMultidisk.coordShift ι E a =
      HardyMultidisk.coordShift ι F a ∘L hardyCoeffCLM ι A := by
  ext f k
  simp only [comp_apply, hardyCoeffCLM_apply, HardyMultidisk.coordShift_apply_coe]
  split_ifs <;> simp

private lemma hardyCoeffCLM_comp_hardyRotation {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F)
    {w : ι → ℂ} (hw : ∀ t, ‖w t‖ ≤ 1) :
    hardyCoeffCLM ι A ∘L hardyRotation ι E w = hardyRotation ι F w ∘L hardyCoeffCLM ι A := by
  ext f k
  simp only [comp_apply, hardyCoeffCLM_apply, hardyRotation_apply_of_norm_le_one hw, map_smul]

private lemma hardyCoeffCLM_comp_rotationalShift_adjoint {r : ℕ} {q : Fin r → Fin r → ℂ}
    (hq : IsQSystem q) {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (a : Fin r) :
    hardyCoeffCLM (Fin r) A ∘L (rotationalShift q E a)† =
      (rotationalShift q F a)† ∘L hardyCoeffCLM (Fin r) A := by
  have h1 : hardyCoeffCLM (Fin r) (A†) ∘L rotationalShift q F a =
      rotationalShift q E a ∘L hardyCoeffCLM (Fin r) (A†) := by
    rw [rotationalShift_def, rotationalShift_def, ← comp_assoc,
      hardyCoeffCLM_comp_coordShift (A†) a, comp_assoc, rotationalOp_def, rotationalOp_def,
      hardyCoeffCLM_comp_hardyRotation (A†) (fun t ↦ (hq.norm_qSqrt a t).le), ← comp_assoc]
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  simpa only [adjoint_comp, adjoint_hardyCoeffCLM, adjoint_adjoint] using h2.symm

private lemma linearIsometryEquiv_mem_unitary' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E) :
    (U : E →L[ℂ] E) ∈ unitary (E →L[ℂ] E) := by
  rw [Unitary.mem_iff]
  change (U : E →L[ℂ] E)† ∘L (U : E →L[ℂ] E) = 1 ∧ (U : E →L[ℂ] E) ∘L (U : E →L[ℂ] E)† = 1
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  constructor <;> ext x <;> simp

private lemma mem_unitary_hardyCoeffCLM {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    hardyCoeffCLM ι U ∈
      unitary (HardyMultidisk.HardySpace ι E →L[ℂ] HardyMultidisk.HardySpace ι E) := by
  rw [Unitary.mem_iff] at hU ⊢
  change (hardyCoeffCLM ι U)† ∘L hardyCoeffCLM ι U = 1 ∧
    hardyCoeffCLM ι U ∘L (hardyCoeffCLM ι U)† = 1
  rw [adjoint_hardyCoeffCLM, hardyCoeffCLM_comp, hardyCoeffCLM_comp]
  have h1 : U† ∘L U = 1 := hU.1
  have h2 : U ∘L U† = 1 := hU.2
  rw [h1, h2, hardyCoeffCLM_id]
  exact ⟨rfl, rfl⟩

private noncomputable def submoduleEqEquiv {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {E F : Submodule ℂ H} (h : E = F) : E ≃ₗᵢ[ℂ] F where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma sort_map_orderEmbOfFin {n : ℕ} (G : Finset (Fin n)) (A : Finset (Fin G.card)) :
    (A.map (G.orderEmbOfFin rfl).toEmbedding).sort (· ≤ ·) =
      (A.sort (· ≤ ·)).map (G.orderEmbOfFin rfl) := by
  let f : Fin G.card ↪ Fin n := (G.orderEmbOfFin rfl).toEmbedding
  have hnodup1 : ((A.map f).sort (· ≤ ·)).Nodup := (A.map f).sort_nodup (· ≤ ·)
  have hnodup2 : ((A.sort (· ≤ ·)).map f).Nodup := (A.sort_nodup (· ≤ ·)).map f.injective
  have hperm : ((A.map f).sort (· ≤ ·)).Perm ((A.sort (· ≤ ·)).map f) := by
    refine (List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr fun x ↦ ?_
    simp only [Finset.mem_sort, Finset.mem_map, List.mem_map]
  have hp1 : List.Pairwise (· ≤ ·) ((A.map f).sort (· ≤ ·)) := Finset.pairwise_sort _ _
  have hp2 : List.Pairwise (· ≤ ·) ((A.sort (· ≤ ·)).map f) :=
    List.pairwise_map.mpr
      ((Finset.pairwise_sort A (· ≤ ·)).imp (fun {a b} hab ↦ (G.orderEmbOfFin rfl).monotone hab))
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hp1 hp2

private lemma orderedSubsetProd_map_orderEmbOfFin {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n))
    (A : Finset (Fin G.card)) :
    orderedSubsetProd T (A.map (G.orderEmbOfFin rfl).toEmbedding) =
      orderedSubsetProd (fun a ↦ T (G.orderEmbOfFin rfl a)) A := by
  rw [orderedSubsetProd_def, orderedSubsetProd_def, sort_map_orderEmbOfFin, List.map_map]
  rfl

private lemma sum_powerset_orderEmbOfFin {M : Type*} [AddCommMonoid M] {n : ℕ}
    (G : Finset (Fin n)) (φ : Finset (Fin n) → M) :
    (∑ A : Finset (Fin G.card), φ (A.map (G.orderEmbOfFin rfl).toEmbedding)) =
      ∑ F ∈ G.powerset, φ F := by
  let f : Fin G.card ↪ Fin n := (G.orderEmbOfFin rfl).toEmbedding
  refine Finset.sum_bij (fun A _ ↦ A.map f) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro A _
    rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact G.orderEmbOfFin_mem rfl a
  · intro A₁ _ A₂ _ h
    exact Finset.map_injective f h
  · intro F hF
    have hFG : F ⊆ G := Finset.mem_powerset.mp hF
    refine ⟨F.preimage f f.injective.injOn, Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
    · let a : Fin G.card := (G.orderIsoOfFin rfl).symm ⟨x, hFG hx⟩
      refine ⟨a, ?_, ?_⟩
      · have hfa : f a = x := by
          change G.orderEmbOfFin rfl a = x
          rw [← Finset.coe_orderIsoOfFin_apply G rfl a]
          exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨x, hFG hx⟩)
        rwa [hfa]
      · change G.orderEmbOfFin rfl a = x
        rw [← Finset.coe_orderIsoOfFin_apply G rfl a]
        exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨x, hFG hx⟩)

private lemma szegoInv_comp_orderEmbOfFin {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) :
    szegoInv (fun a ↦ T (G.orderEmbOfFin rfl a)) = subtupleSzegoInv T G := by
  rw [szegoInv_def, subtupleSzegoInv_def, ← sum_powerset_orderEmbOfFin G]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.card_map, orderedSubsetProd_map_orderEmbOfFin]

private lemma adjoint_comp_orderedTuplePow_adjoint_list {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n r : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcomm : IsQCommuting q T)
    (m : Fin r → Fin n) (j : Fin n) (k : Fin r →₀ ℕ) :
    ∀ L : List (Fin r),
      (T j)† ∘L ((L.map fun a ↦ T (m a) ^ k a).prod)† =
        (L.map fun a ↦ q j (m a) ^ k a).prod •
          (((L.map fun a ↦ T (m a) ^ k a).prod)† ∘L (T j)†)
  | [] => by
    simp only [List.map_nil, List.prod_nil, ← star_eq_adjoint, star_one, one_smul]
    ext x; simp
  | a :: L => by
    have ih := adjoint_comp_orderedTuplePow_adjoint_list hq hcomm m j k L
    have hadj_comm : IsQCommuting q (fun i ↦ (T i)†) := isQCommuting_adjoint hq hcomm
    have hpow_comm : (T j)† ∘L ((T (m a))† ^ k a) =
        q j (m a) ^ k a • (((T (m a))† ^ k a) ∘L (T j)†) := by
      have hc := isQCommuting_iff.mp hadj_comm j (m a)
      exact comp_pow_of_comp_eq_smul hc (k a)
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def]
    rw [adjoint_comp, ← comp_assoc, ih, smul_comp, comp_assoc]
    simp only [← star_eq_adjoint, star_pow]
    simp only [star_eq_adjoint]
    rw [hpow_comm, comp_smul, smul_smul, mul_comm (L.map _).prod _, ← comp_assoc]

private lemma adjoint_comp_orderedTuplePow_adjoint {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n r : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcomm : IsQCommuting q T)
    (m : Fin r → Fin n) (j : Fin n) (k : Fin r →₀ ℕ) :
    (T j)† ∘L (orderedTuplePow (fun a ↦ T (m a)) k)† =
      monomialWeight (fun a ↦ q j (m a)) k •
        ((orderedTuplePow (fun a ↦ T (m a)) k)† ∘L (T j)†) := by
  rw [orderedTuplePow_def, adjoint_comp_orderedTuplePow_adjoint_list hq hcomm m j k]
  congr 1
  have hprod : ((List.finRange r).map fun a ↦ q j (m a) ^ k a).prod =
      ∏ a : Fin r, q j (m a) ^ k a := by
    rw [Fin.prod_univ_def]
  rw [hprod, monomialWeight_def, Finsupp.prod]
  exact (Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ by
    rw [Finsupp.notMem_support_iff.mp ha, pow_zero]).symm

private lemma comp_eq_smul_of_adjoint_comp_eq {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E} {c : ℂ}
    (h : B† ∘L A† = c • (A† ∘L B†)) :
    A ∘L B = starRingEnd ℂ c • (B ∘L A) := by
  have hadj := congrArg ContinuousLinearMap.adjoint h
  rw [adjoint_comp, adjoint_adjoint, adjoint_adjoint, ← star_eq_adjoint, star_smul,
    star_eq_adjoint, adjoint_comp, adjoint_adjoint, adjoint_adjoint, Complex.star_def] at hadj
  exact hadj

private lemma unitary_comp_adjoint_comm {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U X : E →L[ℂ] E} {c : ℂ}
    (hU : U ∈ unitary (E →L[ℂ] E)) (hc : c * starRingEnd ℂ c = 1)
    (hXU : X ∘L U = c • (U ∘L X)) :
    X ∘L U† = starRingEnd ℂ c • (U† ∘L X) := by
  have h1 := Unitary.mem_iff.mp hU
  have h1L : U† ∘L U = 1 := h1.1
  have h1R : U ∘L U† = 1 := h1.2
  have hconj : starRingEnd ℂ c * c = 1 := by rw [mul_comm]; exact hc
  have h2 := congrArg (fun L : E →L[ℂ] E ↦ U† ∘L L ∘L U†) hXU
  rw [comp_assoc X U (U†), h1R, show X ∘L (1 : E →L[ℂ] E) = X from mul_one X,
    smul_comp, comp_smul, ← comp_assoc (U†) (U ∘L X) (U†), ← comp_assoc (U†) U X, h1L,
    show (1 : E →L[ℂ] E) ∘L X = X from one_mul X] at h2
  have h3 := congrArg (starRingEnd ℂ c • ·) h2
  rw [smul_smul, hconj, one_smul] at h3
  exact h3.symm

private lemma unitary_left_comp_adjoint_comm {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U X : E →L[ℂ] E} {c d : ℂ}
    (hU : U ∈ unitary (E →L[ℂ] E)) (hc : c * starRingEnd ℂ c = 1) (hd : c = starRingEnd ℂ d)
    (hXU : X ∘L U = c • (U ∘L X)) :
    U ∘L X† = starRingEnd ℂ d • (X† ∘L U) := by
  have h := unitary_comp_adjoint_comm hU hc hXU
  have hadj := congrArg ContinuousLinearMap.adjoint h
  have hR : (starRingEnd ℂ c • (U† ∘L X))† = c • (X† ∘L U) := by
    rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_comp, adjoint_adjoint,
      Complex.star_def, Complex.conj_conj]
  rw [adjoint_comp, adjoint_adjoint, hR, hd] at hadj
  exact hadj

end InternalUtilities

section CoisoTupleConstruction

private noncomputable def coisoDilationTuple {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] {n : ℕ} (q : Fin n → Fin n → ℂ)
    (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G) :
    Fin n → HardyMultidisk.HardySpace (Fin G.card) H_G →L[ℂ]
      HardyMultidisk.HardySpace (Fin G.card) H_G := fun i ↦
  let m : Fin G.card → Fin n := G.orderEmbOfFin rfl
  let qG : Fin G.card → Fin G.card → ℂ := fun a b ↦ q (m a) (m b)
  if hi : i ∈ G then
    rotationalShift qG H_G ((G.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  else
    hardyCoeffCLM (Fin G.card) (U ⟨i, hi⟩ : H_G →L[ℂ] H_G) ∘L
      hardyRotation (Fin G.card) H_G (fun a ↦ q i (m a))

private lemma orderEmbOfFin_symm_apply {n : ℕ} (G : Finset (Fin n)) (i : Fin n) (hi : i ∈ G) :
    G.orderEmbOfFin rfl ((G.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
  rw [← Finset.coe_orderIsoOfFin_apply G rfl]
  exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

private lemma coisoDilationTuple_of_mem {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] {n : ℕ} (q : Fin n → Fin n → ℂ)
    (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G) {i : Fin n}
    (hi : i ∈ G) :
    coisoDilationTuple q G U i =
      rotationalShift (fun a b ↦ q (G.orderEmbOfFin rfl a) (G.orderEmbOfFin rfl b)) H_G
        ((G.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
  simp only [coisoDilationTuple, hi, ↓reduceDIte]

private lemma coisoDilationTuple_of_notMem {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] {n : ℕ} (q : Fin n → Fin n → ℂ)
    (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G) {j : Fin n}
    (hj : j ∉ G) :
    coisoDilationTuple q G U j =
      hardyCoeffCLM (Fin G.card) (U ⟨j, hj⟩ : H_G →L[ℂ] H_G) ∘L
        hardyRotation (Fin G.card) H_G (fun a ↦ q j (G.orderEmbOfFin rfl a)) := by
  simp only [coisoDilationTuple, hj, ↓reduceDIte]

private lemma coisoDilationTuple_mem_unitary {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] [CompleteSpace H_G] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G)
    {j : Fin n} (hj : j ∉ G) :
    coisoDilationTuple q G U j ∈
      unitary (HardyMultidisk.HardySpace (Fin G.card) H_G →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) H_G) := by
  rw [coisoDilationTuple_of_notMem q G U hj]
  exact mul_mem
    (mem_unitary_hardyCoeffCLM (linearIsometryEquiv_mem_unitary' (U ⟨j, hj⟩)))
    (mem_unitary_hardyRotation fun a ↦ hq.norm_eq_one j (G.orderEmbOfFin rfl a))

private lemma coisoDilationTuple_isometry {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] [CompleteSpace H_G] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G)
    (i : Fin n) :
    Isometry (coisoDilationTuple q G U i) := by
  by_cases hi : i ∈ G
  · rw [coisoDilationTuple_of_mem q G U hi]
    exact isometry_rotationalShift (hq.comp_map _) H_G _
  · exact (isometry_iff_adjoint_comp_self _).mpr
      (Unitary.mem_iff.mp (coisoDilationTuple_mem_unitary hq G U hi)).1

private lemma coisoDilationTuple_cross_qcomm {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G)
    {i j : Fin n} (hi : i ∈ G) (hj : j ∉ G) :
    coisoDilationTuple q G U i ∘L coisoDilationTuple q G U j =
      q i j • (coisoDilationTuple q G U j ∘L coisoDilationTuple q G U i) := by
  let m : Fin G.card → Fin n := G.orderEmbOfFin rfl
  let qG : Fin G.card → Fin G.card → ℂ := fun a b ↦ q (m a) (m b)
  have hqG : IsQSystem qG := hq.comp_map m
  let a := (G.orderIsoOfFin rfl).symm ⟨i, hi⟩
  let w : Fin G.card → ℂ := fun b ↦ q j (m b)
  have hw : ∀ b, ‖w b‖ ≤ 1 := fun b ↦ (hq.norm_eq_one j (m b)).le
  have hrot_comm : rotationalOp qG H_G a ∘L hardyRotation (Fin G.card) H_G w =
      hardyRotation (Fin G.card) H_G w ∘L rotationalOp qG H_G a := by
    rw [rotationalOp_def,
      hardyRotation_comp_of_norm_le_one (fun t ↦ (hqG.norm_qSqrt a t).le) hw,
      hardyRotation_comp_of_norm_le_one hw (fun t ↦ (hqG.norm_qSqrt a t).le)]
    congr 1; ext t; exact mul_comm _ _
  have hshift_rot : HardyMultidisk.coordShift (Fin G.card) H_G a ∘L
      hardyRotation (Fin G.card) H_G w =
      q i j • (hardyRotation (Fin G.card) H_G w ∘L
        HardyMultidisk.coordShift (Fin G.card) H_G a) := by
    have h1 := hardyRotation_comp_coordShift (E := H_G) hw a
    have h2 := congrArg (starRingEnd ℂ (w a) • ·) h1
    have hwa : w a = q j i := by
      dsimp only [w, m, a]
      rw [orderEmbOfFin_symm_apply G i hi]
    rw [smul_smul, hwa, hq.conj_mul_self j i, one_smul, hq.conj_eq_symm j i] at h2
    exact h2.symm
  rw [coisoDilationTuple_of_mem q G U hi, coisoDilationTuple_of_notMem q G U hj,
    rotationalShift_def]
  calc (HardyMultidisk.coordShift (Fin G.card) H_G a ∘L rotationalOp qG H_G a) ∘L
        (hardyCoeffCLM (Fin G.card) (U ⟨j, hj⟩ : H_G →L[ℂ] H_G) ∘L
          hardyRotation (Fin G.card) H_G w)
      = HardyMultidisk.coordShift (Fin G.card) H_G a ∘L
          hardyCoeffCLM (Fin G.card) (U ⟨j, hj⟩ : H_G →L[ℂ] H_G) ∘L
          (rotationalOp qG H_G a ∘L hardyRotation (Fin G.card) H_G w) := by
        rw [comp_assoc, ← comp_assoc (rotationalOp qG H_G a), rotationalOp_def,
          ← hardyCoeffCLM_comp_hardyRotation _ (fun t ↦ (hqG.norm_qSqrt a t).le),
          ← rotationalOp_def, comp_assoc]
    _ = hardyCoeffCLM (Fin G.card) (U ⟨j, hj⟩ : H_G →L[ℂ] H_G) ∘L
          (HardyMultidisk.coordShift (Fin G.card) H_G a ∘L hardyRotation (Fin G.card) H_G w) ∘L
          rotationalOp qG H_G a := by
        rw [hrot_comm, ← comp_assoc _ (hardyCoeffCLM _ _), ← hardyCoeffCLM_comp_coordShift,
          comp_assoc, comp_assoc]
    _ = q i j • ((hardyCoeffCLM (Fin G.card) (U ⟨j, hj⟩ : H_G →L[ℂ] H_G) ∘L
          hardyRotation (Fin G.card) H_G w) ∘L
          (HardyMultidisk.coordShift (Fin G.card) H_G a ∘L rotationalOp qG H_G a)) := by
        rw [hshift_rot]; simp only [smul_comp, comp_smul, comp_assoc]

private lemma coisoDilationTuple_isQCommuting {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G)
    (hUcomm : ∀ a b : {j : Fin n // j ∉ G},
      (U a : H_G →L[ℂ] H_G) ∘L (U b : H_G →L[ℂ] H_G) =
        q a.1 b.1 • ((U b : H_G →L[ℂ] H_G) ∘L (U a : H_G →L[ℂ] H_G))) :
    IsQCommuting q (coisoDilationTuple q G U) := by
  let m : Fin G.card → Fin n := G.orderEmbOfFin rfl
  let qG : Fin G.card → Fin G.card → ℂ := fun a b ↦ q (m a) (m b)
  have hqG : IsQSystem qG := hq.comp_map m
  rw [isQCommuting_iff]
  intro i₁ i₂
  by_cases h1 : i₁ ∈ G <;> by_cases h2 : i₂ ∈ G
  · rw [coisoDilationTuple_of_mem q G U h1, coisoDilationTuple_of_mem q G U h2]
    have hrc := isQCommuting_iff.mp
      (mem_qContractionClass_iff.mp (rotationalShift_mem_qContractionClass hqG H_G)).2
    simpa only [qG, m, orderEmbOfFin_symm_apply G i₁ h1, orderEmbOfFin_symm_apply G i₂ h2] using
      hrc ((G.orderIsoOfFin rfl).symm ⟨i₁, h1⟩) ((G.orderIsoOfFin rfl).symm ⟨i₂, h2⟩)
  · exact coisoDilationTuple_cross_qcomm hq G U h1 h2
  · have hc := congrArg (q i₁ i₂ • ·) (coisoDilationTuple_cross_qcomm hq G U h2 h1)
    rw [smul_smul, hq.mul_symm i₁ i₂, one_smul] at hc
    exact hc.symm
  · rw [coisoDilationTuple_of_notMem q G U h1, coisoDilationTuple_of_notMem q G U h2]
    let w₁ : Fin G.card → ℂ := fun a ↦ q i₁ (m a)
    let w₂ : Fin G.card → ℂ := fun a ↦ q i₂ (m a)
    have hw₁ : ∀ a, ‖w₁ a‖ ≤ 1 := fun a ↦ (hq.norm_eq_one i₁ (m a)).le
    have hw₂ : ∀ a, ‖w₂ a‖ ≤ 1 := fun a ↦ (hq.norm_eq_one i₂ (m a)).le
    have hR_comm : hardyRotation (Fin G.card) H_G w₁ ∘L hardyRotation (Fin G.card) H_G w₂ =
        hardyRotation (Fin G.card) H_G w₂ ∘L hardyRotation (Fin G.card) H_G w₁ := by
      rw [hardyRotation_comp_of_norm_le_one hw₁ hw₂, hardyRotation_comp_of_norm_le_one hw₂ hw₁]
      congr 1; ext a; exact mul_comm _ _
    have hsmul : ∀ (c : ℂ) (A : H_G →L[ℂ] H_G),
        hardyCoeffCLM (Fin G.card) (c • A) = c • hardyCoeffCLM (Fin G.card) A :=
      fun c A ↦ by ext f k; simp
    calc (hardyCoeffCLM (Fin G.card) (U ⟨i₁, h1⟩ : H_G →L[ℂ] H_G) ∘L
            hardyRotation (Fin G.card) H_G w₁) ∘L
          (hardyCoeffCLM (Fin G.card) (U ⟨i₂, h2⟩ : H_G →L[ℂ] H_G) ∘L
            hardyRotation (Fin G.card) H_G w₂)
        = (hardyCoeffCLM (Fin G.card) (U ⟨i₁, h1⟩ : H_G →L[ℂ] H_G) ∘L
            hardyCoeffCLM (Fin G.card) (U ⟨i₂, h2⟩ : H_G →L[ℂ] H_G)) ∘L
          (hardyRotation (Fin G.card) H_G w₁ ∘L hardyRotation (Fin G.card) H_G w₂) := by
          rw [comp_assoc, ← comp_assoc (hardyRotation _ _ w₁),
            ← hardyCoeffCLM_comp_hardyRotation _ hw₁]
          simp only [comp_assoc]
      _ = q i₁ i₂ • ((hardyCoeffCLM (Fin G.card) (U ⟨i₂, h2⟩ : H_G →L[ℂ] H_G) ∘L
            hardyCoeffCLM (Fin G.card) (U ⟨i₁, h1⟩ : H_G →L[ℂ] H_G)) ∘L
          (hardyRotation (Fin G.card) H_G w₂ ∘L hardyRotation (Fin G.card) H_G w₁)) := by
          rw [hardyCoeffCLM_comp, hUcomm ⟨i₁, h1⟩ ⟨i₂, h2⟩, hR_comm, hsmul,
            ← hardyCoeffCLM_comp, smul_comp]
      _ = q i₁ i₂ • ((hardyCoeffCLM (Fin G.card) (U ⟨i₂, h2⟩ : H_G →L[ℂ] H_G) ∘L
            hardyRotation (Fin G.card) H_G w₂) ∘L
          (hardyCoeffCLM (Fin G.card) (U ⟨i₁, h1⟩ : H_G →L[ℂ] H_G) ∘L
            hardyRotation (Fin G.card) H_G w₁)) := by
          rw [comp_assoc, ← comp_assoc (hardyCoeffCLM _ _) (hardyRotation _ _ w₂),
            hardyCoeffCLM_comp_hardyRotation _ hw₂]
          simp only [comp_assoc]

private lemma coisoDilationTuple_isDoublyQCommuting {H_G : Type u} [NormedAddCommGroup H_G]
    [InnerProductSpace ℂ H_G] [CompleteSpace H_G] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (G : Finset (Fin n)) (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G)
    (hUcomm : ∀ a b : {j : Fin n // j ∉ G},
      (U a : H_G →L[ℂ] H_G) ∘L (U b : H_G →L[ℂ] H_G) =
        q a.1 b.1 • ((U b : H_G →L[ℂ] H_G) ∘L (U a : H_G →L[ℂ] H_G))) :
    IsDoublyQCommuting q (coisoDilationTuple q G U) := by
  let m : Fin G.card → Fin n := G.orderEmbOfFin rfl
  let qG : Fin G.card → Fin G.card → ℂ := fun a b ↦ q (m a) (m b)
  have hqG : IsQSystem qG := hq.comp_map m
  have hqc := coisoDilationTuple_isQCommuting hq G U hUcomm
  rw [isDoublyQCommuting_iff]
  refine ⟨hqc, fun i₁ i₂ hne ↦ ?_⟩
  by_cases h2 : i₂ ∈ G
  · by_cases h1 : i₁ ∈ G
    · rw [coisoDilationTuple_of_mem q G U h1, coisoDilationTuple_of_mem q G U h2]
      have hdc := (isDoublyQCommuting_iff.mp (isDoublyQCommuting_rotationalShift hqG H_G)).2
      have hane : (G.orderIsoOfFin rfl).symm ⟨i₁, h1⟩ ≠
          (G.orderIsoOfFin rfl).symm ⟨i₂, h2⟩ := fun heq ↦
        hne (by
          have := congrArg (G.orderEmbOfFin rfl) heq
          simpa only [orderEmbOfFin_symm_apply G i₁ h1,
            orderEmbOfFin_symm_apply G i₂ h2] using this)
      simpa only [qG, m, orderEmbOfFin_symm_apply G i₁ h1,
        orderEmbOfFin_symm_apply G i₂ h2] using hdc _ _ hane
    · exact unitary_left_comp_adjoint_comm (coisoDilationTuple_mem_unitary hq G U h1)
        (hq.mul_conj_self i₂ i₁) (hq.symm_conj i₂ i₁) (isQCommuting_iff.mp hqc i₂ i₁)
  · exact unitary_comp_adjoint_comm (coisoDilationTuple_mem_unitary hq G U h2)
      (hq.mul_conj_self i₁ i₂) (isQCommuting_iff.mp hqc i₁ i₂)

end CoisoTupleConstruction

section CoisometryDilation

/-- **Co-isometric Hardy dilation lemma (Lemma 3.7)**: given $T \in \mathcal{T}^{q,n}(H)$ and
a subset $G \subseteq \{1,\dots,n\}$ such that $\mathbb{S}_{|G|}^{-1}(T(G), T(G)^*) \ge 0$ and
every $T_j$ ($j \notin G$) is a co-isometry, there exist a Hilbert space $\mathcal{H}_G$,
$q$-commuting unitaries $(U_j)_{j \notin G}$ on $\mathcal{H}_G$, doubly $q$-commuting isometries
$V = (V_1, \dots, V_n)$ on $H^2_{\mathcal{H}_G}(\mathbb{D}^{|G|})$ whose $G$-components are
rotational shifts and whose $\overline{G}$-components are $(I \otimes U_j) R_{[q]_j}^2$, and a
bounded operator $\Pi_G : H \to H^2_{\mathcal{H}_G}(\mathbb{D}^{|G|})$ intertwining $T_i^*$ with
$V_i^*$ and satisfying
$\|\Pi_G h\|^2 = \lim_{l \to \infty} \sum_{F \subseteq G} (-1)^{|F|} \|T_F^{*l} h\|^2$. -/
theorem exists_coisometry_hardy_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (G : Finset (Fin n)) (hposG : 0 ≤ subtupleSzegoInv T G)
    (hcoiso : ∀ j ∉ G, Isometry ((T j)†)) :
    let m : Fin G.card → Fin n := G.orderEmbOfFin rfl
    let qG : Fin G.card → Fin G.card → ℂ := fun a b ↦ q (m a) (m b)
    ∃ (H_G : Type u) (_ : NormedAddCommGroup H_G) (_ : InnerProductSpace ℂ H_G)
      (_ : CompleteSpace H_G)
      (V : Fin n → HardyMultidisk.HardySpace (Fin G.card) H_G →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) H_G)
      (P_G : H →L[ℂ] HardyMultidisk.HardySpace (Fin G.card) H_G)
      (U : {j : Fin n // j ∉ G} → H_G ≃ₗᵢ[ℂ] H_G),
      (∀ i, Isometry (V i)) ∧
      (∀ j ∉ G, V j ∈ unitary (HardyMultidisk.HardySpace (Fin G.card) H_G →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) H_G)) ∧
      IsDoublyQCommuting q V ∧
      (∀ i, P_G ∘L (T i)† = (V i)† ∘L P_G) ∧
      (∀ h : H, Tendsto
        (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2)
        atTop (𝓝 (‖P_G h‖ ^ 2))) ∧
      (∀ a b : {j : Fin n // j ∉ G},
        (U a : H_G →L[ℂ] H_G) ∘L (U b : H_G →L[ℂ] H_G) =
          q a.1 b.1 • ((U b : H_G →L[ℂ] H_G) ∘L (U a : H_G →L[ℂ] H_G))) ∧
      (∀ (i : Fin n) (hi : i ∈ G),
        V i = rotationalShift qG H_G ((G.orderIsoOfFin rfl).symm ⟨i, hi⟩)) ∧
      (∀ (j : Fin n) (hj : j ∉ G),
        V j = hardyCoeffCLM (Fin G.card) (U ⟨j, hj⟩ : H_G →L[ℂ] H_G) ∘L
          hardyRotation (Fin G.card) H_G (fun a ↦ q j (m a))) := by
  intro m qG
  have hT' := mem_qContractionClass_iff.mp hT
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := hT'.1
  have hcomm : IsQCommuting q T := hT'.2
  let T_G : Fin G.card → H →L[ℂ] H := fun a ↦ T (m a)
  have hqG : IsQSystem qG := hq.comp_map m
  have hTG : T_G ∈ qContractionClass qG H :=
    mem_qContractionClass_iff.mpr
      ⟨fun a ↦ hcontr (m a), isQCommuting_iff.mpr fun a b ↦ isQCommuting_iff.mp hcomm (m a) (m b)⟩
  have hszego_eq : szegoInv T_G = subtupleSzegoInv T G := szegoInv_comp_orderEmbOfFin T G
  have hposTG : SatisfiesSzegoPositivity T_G := by
    rw [satisfiesSzegoPositivity_iff, hszego_eq]
    exact hposG
  have hsp_eq : szegoDefectSpace T_G = subtupleDefectSpace T G := by
    rw [szegoDefectSpace_eq_range_szegoDefectOp hposTG, subtupleDefectSpace_def, szegoDefectOp_def,
      subtupleDefectOp_def, hszego_eq]
  have hconj_inv : ∀ j ∉ G, T j ∘L subtupleSzegoInv T G ∘L (T j)† = subtupleSzegoInv T G := by
    intro j hj
    have hTj_one : T j ∘L (T j)† = 1 := by
      simpa only [adjoint_adjoint] using (isometry_iff_adjoint_comp_self ((T j)†)).mp (hcoiso j hj)
    rw [subtupleSzegoInv_def]
    change T j * (∑ F ∈ G.powerset, ((-1 : ℂ) ^ F.card) •
        (orderedSubsetProd T F * (orderedSubsetProd T F)†)) * (T j)† = _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hstep := orderedSubsetProd_pow_comp_adjoint_conj hq hcomm j F 1
    simp only [pow_one] at hstep
    change T j ∘L (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†) ∘L (T j)† = _
    rw [comp_assoc, hstep, hTj_one]
    ext x; simp
  let D_to_space : H →L[ℂ] subtupleDefectSpace T G :=
    (subtupleDefectOp T G).codRestrict (subtupleDefectSpace T G) (subtupleDefectOp_apply_mem T G)
  have hD_coe : ∀ h : H, (D_to_space h : H) = subtupleDefectOp T G h := fun _ ↦ rfl
  have hD_norm : ∀ h : H, ‖D_to_space h‖ = ‖subtupleDefectOp T G h‖ := fun h ↦ by
    rw [← Submodule.norm_coe, hD_coe]
  have hD_dense : DenseRange D_to_space := by
    rw [DenseRange, dense_iff_closure_eq]
    ext ⟨x, hx⟩
    simp only [Set.mem_univ, iff_true]
    rw [subtupleDefectSpace_def] at hx
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    rcases hx ε hε with ⟨y, ⟨h, rfl⟩, hy⟩
    exact ⟨D_to_space h, ⟨h, rfl⟩, hy⟩
  have hD_isom : ∀ j : {j : Fin n // j ∉ G}, ∀ h : H,
      ‖D_to_space (((T j.1)†) h)‖ = ‖D_to_space h‖ := fun j h ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hD_norm, hD_norm, subtupleDefectOp_def, norm_posSqrt_apply_sq hposG,
      norm_posSqrt_apply_sq hposG]
    have hin : RCLike.re ⟪subtupleSzegoInv T G (((T j.1)†) h), ((T j.1)†) h⟫_ℂ =
        RCLike.re ⟪(T j.1 ∘L subtupleSzegoInv T G ∘L (T j.1)†) h, h⟫_ℂ := by
      rw [comp_apply, comp_apply, ← adjoint_inner_right (T j.1)]
    rw [hin, hconj_inv j.1 j.2]
  have hS_ex : ∀ j : {j : Fin n // j ∉ G},
      ∃ C : subtupleDefectSpace T G →L[ℂ] subtupleDefectSpace T G,
        C ∘L D_to_space = D_to_space ∘L (T j.1)† ∧ ‖C‖ ≤ 1 := fun j ↦
    (ContinuousLinearMap.forall_norm_le_iff_exists_comp_eq
      (D_to_space ∘L (T j.1)†) D_to_space zero_le_one).mp fun h ↦ by
        rw [one_mul, comp_apply, hD_isom j h]
  let S : {j : Fin n // j ∉ G} → subtupleDefectSpace T G →L[ℂ] subtupleDefectSpace T G :=
    fun j ↦ ((hS_ex j).choose)†
  have hS_adj_comp : ∀ j, (S j)† ∘L D_to_space = D_to_space ∘L (T j.1)† := fun j ↦ by
    simpa [S, adjoint_adjoint] using (hS_ex j).choose_spec.1
  have hS_coiso : ∀ j, Isometry ((S j)†) := fun j ↦ by
    refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
    have hclosed : IsClosed {z : subtupleDefectSpace T G | ‖((S j)†) z‖ = ‖z‖} :=
      isClosed_eq ((S j)†.continuous.norm) continuous_norm
    refine hD_dense.induction_on x hclosed fun h ↦ ?_
    have happ := DFunLike.congr_fun (hS_adj_comp j) h
    simp only [comp_apply] at happ
    rw [happ, hD_isom j h]
  let q' : {j : Fin n // j ∉ G} → {j : Fin n // j ∉ G} → ℂ := fun a b ↦ q a.1 b.1
  have hq' : OperatorDilation.IsSkewSystem q' :=
    (OperatorDilation.isSkewSystem_iff q').mpr
      ⟨fun a b ↦ hq.norm_eq_one a.1 b.1, fun a ↦ hq.diag a.1, fun a b ↦ hq.symm_conj a.1 b.1⟩
  have hS_comm : ∀ a b, S a ∘L S b = q' a b • (S b ∘L S a) := by
    have hadj_T := isQCommuting_iff.mp (isQCommuting_adjoint hq hcomm)
    have hadj_S : ∀ a b, (S a)† ∘L (S b)† = q' a b • ((S b)† ∘L (S a)†) := fun a b ↦ by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hclosed : IsClosed {z : subtupleDefectSpace T G |
          ((S a)† ∘L (S b)†) z = (q' a b • ((S b)† ∘L (S a)†)) z} :=
        isClosed_eq (((S a)† ∘L (S b)†).continuous)
          ((q' a b • ((S b)† ∘L (S a)†)).continuous)
      refine hD_dense.induction_on x hclosed fun h ↦ ?_
      have ha := DFunLike.congr_fun (hS_adj_comp a)
      have hb := DFunLike.congr_fun (hS_adj_comp b)
      simp only [comp_apply, smul_apply] at ha hb ⊢
      rw [hb h, ha (((T b.1)†) h), ha h, hb (((T a.1)†) h), ← map_smul]
      congr 1
      exact congr_arg (fun L : H →L[ℂ] H ↦ L h) (hadj_T a.1 b.1)
    intro a b
    have h := comp_eq_smul_of_adjoint_comp_eq (hadj_S b a)
    rwa [show starRingEnd ℂ (q' b a) = q' a b from (hq.symm_conj a.1 b.1).symm] at h
  obtain ⟨H_G, _, _, _, J, U, hUcomm, -, hUext⟩ :=
    OperatorDilation.exists_skewCommuting_unitary_coextension_fintype q' hq' S hS_coiso hS_comm
  let eSp : szegoDefectSpace T_G ≃ₗᵢ[ℂ] subtupleDefectSpace T G := submoduleEqEquiv hsp_eq
  let J' : szegoDefectSpace T_G →L[ℂ] H_G :=
    J.toContinuousLinearMap ∘L eSp.toLinearIsometry.toContinuousLinearMap
  have hJ'_isom : Isometry J' := J.isometry.comp eSp.isometry
  let P_G : H →L[ℂ] HardyMultidisk.HardySpace (Fin G.card) H_G :=
    hardyCoeffCLM (Fin G.card) J' ∘L szegoModelMap hqG hTG hposTG
  let V := coisoDilationTuple q G U
  have hV_unit : ∀ (j : Fin n) (hj : j ∉ G),
      V j ∈ unitary (HardyMultidisk.HardySpace (Fin G.card) H_G →L[ℂ]
        HardyMultidisk.HardySpace (Fin G.card) H_G) := fun _ hj ↦
    coisoDilationTuple_mem_unitary hq G U hj
  have hV_iso : ∀ i, Isometry (V i) := coisoDilationTuple_isometry hq G U
  have hV_dcomm : IsDoublyQCommuting q V :=
    coisoDilationTuple_isDoublyQCommuting hq G U hUcomm
  have hP_inter : ∀ i, P_G ∘L (T i)† = (V i)† ∘L P_G := fun i ↦ by
    by_cases hi : i ∈ G
    · let a := (G.orderIsoOfFin rfl).symm ⟨i, hi⟩
      have hTi : T i = T_G a := by
        simp only [T_G, a, m, orderEmbOfFin_symm_apply G i hi]
      have hVi : V i = rotationalShift qG H_G a := coisoDilationTuple_of_mem q G U hi
      rw [hTi, hVi]
      calc P_G ∘L (T_G a)†
          = hardyCoeffCLM (Fin G.card) J' ∘L (szegoModelMap hqG hTG hposTG ∘L (T_G a)†) :=
            comp_assoc _ _ _
        _ = hardyCoeffCLM (Fin G.card) J' ∘L
              ((rotationalShift qG (szegoDefectSpace T_G) a)† ∘L szegoModelMap hqG hTG hposTG) := by
            rw [szegoModelMap_comp_adjoint hqG hTG hposTG a]
        _ = (rotationalShift qG H_G a)† ∘L P_G := by
            rw [← comp_assoc, hardyCoeffCLM_comp_rotationalShift_adjoint hqG J' a, comp_assoc]
    · have hVi : V i = hardyCoeffCLM (Fin G.card) (U ⟨i, hi⟩ : H_G →L[ℂ] H_G) ∘L
          hardyRotation (Fin G.card) H_G (fun a ↦ q i (m a)) :=
        coisoDilationTuple_of_notMem q G U hi
      have hwa : ∀ a, ‖q i (m a)‖ ≤ 1 := fun a ↦ (hq.norm_eq_one i (m a)).le
      have hwa' : ∀ a, ‖starRingEnd ℂ (q i (m a))‖ ≤ 1 := fun a ↦ by
        simpa only [RCLike.norm_conj] using hwa a
      rw [hVi, adjoint_comp, adjoint_hardyRotation_of_norm_le_one hwa, adjoint_hardyCoeffCLM]
      ext h k
      have hsz : ∀ y : H, szegoModelMap hqG hTG hposTG y k =
          qTriPhase qG k • ⟨szegoDefectOp T_G (((orderedTuplePow T_G k)†) y),
            szegoDefectOp_apply_mem hposTG _⟩ := fun y ↦ by
        apply Subtype.ext
        rw [szegoModelMap_apply_coe, SetLike.val_smul]
      dsimp only [P_G]
      simp only [comp_apply]
      rw [hardyRotation_apply_of_norm_le_one hwa',
        hardyCoeffCLM_apply, hardyCoeffCLM_apply, hardyCoeffCLM_apply,
        hsz, hsz, map_smul, map_smul, map_smul, smul_smul]
      have hcomm_k := adjoint_comp_orderedTuplePow_adjoint hq hcomm m i k
      have hcomm_kh := DFunLike.congr_fun hcomm_k h
      rw [comp_apply, smul_apply, comp_apply] at hcomm_kh
      have hJ_step : ∀ y : H,
          ((U ⟨i, hi⟩ : H_G →L[ℂ] H_G)†) (J' ⟨szegoDefectOp T_G y,
            szegoDefectOp_apply_mem hposTG y⟩) =
          J' ⟨szegoDefectOp T_G (((T i)†) y), szegoDefectOp_apply_mem hposTG _⟩ := fun y ↦ by
        have hD_eq : eSp ⟨szegoDefectOp T_G y, szegoDefectOp_apply_mem hposTG y⟩ =
            D_to_space y := by
          ext; change (szegoDefectOp T_G y : H) = subtupleDefectOp T G y
          rw [szegoDefectOp_def, subtupleDefectOp_def, hszego_eq]
        have hD_eq2 : eSp ⟨szegoDefectOp T_G (((T i)†) y), szegoDefectOp_apply_mem hposTG _⟩ =
            D_to_space (((T i)†) y) := by
          ext; change (szegoDefectOp T_G (((T i)†) y) : H) = subtupleDefectOp T G (((T i)†) y)
          rw [szegoDefectOp_def, subtupleDefectOp_def, hszego_eq]
        have hU_app := DFunLike.congr_fun (hUext ⟨i, hi⟩) (D_to_space y)
        have hS_app := DFunLike.congr_fun (hS_adj_comp ⟨i, hi⟩) y
        simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hU_app hS_app
        dsimp only [J']
        rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometry.coe_toContinuousLinearMap, comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap]
        change ((U ⟨i, hi⟩ : H_G →L[ℂ] H_G)†) (J (eSp _)) = J (eSp _)
        rw [hD_eq, hU_app, hS_app, ← hD_eq2]
      have hsub_smul : ∀ (c : ℂ) (y : H),
          (⟨szegoDefectOp T_G (c • y), szegoDefectOp_apply_mem hposTG (c • y)⟩ :
            szegoDefectSpace T_G) =
          c • ⟨szegoDefectOp T_G y, szegoDefectOp_apply_mem hposTG y⟩ := fun c y ↦
        Subtype.ext (map_smul (szegoDefectOp T_G) c y)
      rw [hJ_step (((orderedTuplePow T_G k)†) h), hcomm_kh, hsub_smul, map_smul, smul_smul]
      have hcancel : monomialWeight (fun a ↦ starRingEnd ℂ (q i (m a))) k *
          monomialWeight (fun a ↦ q i (m a)) k = 1 := by
        rw [monomialWeight_mul]
        have h1 : (fun a ↦ starRingEnd ℂ (q i (m a)) * q i (m a)) = fun _ ↦ 1 := by
          ext a; exact hq.conj_mul_self i (m a)
        rw [h1, monomialWeight_def, Finsupp.prod]
        exact Finset.prod_eq_one fun a _ ↦ one_pow (k a)
      rw [mul_right_comm _ (qTriPhase qG k), hcancel, one_mul]
  have hP_lim : ∀ h : H, Tendsto
      (fun l : ℕ ↦ ∑ F ∈ G.powerset, (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2)
      atTop (𝓝 (‖P_G h‖ ^ 2)) := fun h ↦ by
    have hiso : Isometry (hardyCoeffCLM (Fin G.card) J') := isometry_hardyCoeffCLM hJ'_isom
    have hnorm : ‖P_G h‖ = ‖szegoModelMap hqG hTG hposTG h‖ := by
      simp only [P_G, comp_apply]
      exact hiso.norm_map_of_map_zero (map_zero _) _
    rw [hnorm]
    have hlim := tendsto_szegoModelMap_norm_sq hqG hTG hposTG h
    refine hlim.congr fun l ↦ ?_
    rw [← sum_powerset_orderEmbOfFin G
      (fun F ↦ (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.card_map, orderedSubsetProd_map_orderEmbOfFin]
  exact ⟨H_G, inferInstance, inferInstance, inferInstance, V, P_G, U,
    hV_iso, hV_unit, hV_dcomm, hP_inter, hP_lim, hUcomm,
    fun i hi ↦ coisoDilationTuple_of_mem q G U hi,
    fun j hj ↦ coisoDilationTuple_of_notMem q G U hj⟩

end CoisometryDilation

end Papers.arxiv_2210_10617
