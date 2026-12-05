module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.TechnicalLowerBound

/-!
# Strong Technical Lower Bound and Characteristic-Zero Characterization (Theorem 3.9)

Diagonal-slice span subspace $W_r$, exact decomposition of $\mathrm{im}((d\psi_r)_{(1,1,1,T)})$
modulo $Y_r$, and Theorem 3.9 (`\label{thm:technical-lower-bound-strong}`, including the
characteristic-zero converse) from Section 3.1 of Harm Derksen, Visu Makam, and Jeroen Zuiddam,
*Subrank and optimal reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), formalized under standard
Lean axioms.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 3.1, subspace $W_r$ and Theorem 3.9 (`\label{thm:technical-lower-bound-strong}`,
  lines 805–848): `distinctCoordTensorSubmodule`,
  `matSlotSubmodule_headSliceSpan_sup_eq_distinctCoordTensorSubmodule`,
  `range_diffPsi3_one_eq_tail_sup_distinctCoord`,
  `map_embedTopLeftCoord_sup_subrankTangentSubmodule_eq_top_iff`,
  `range_diffPsi3_one_eq_top_iff_tail_sup_distinctCoord_eq_top`,
  `technical_lower_bound_strong`, `technical_lower_bound_strong_iff`.

## Formalization notes

See `README.md#formalization-notes` §1: `main-arxiv.tex:810` writes `$n_i = r < r^2$` (a
typographical `=` for `-`); `technical_lower_bound_strong` and `technical_lower_bound_strong_iff`
formalize the intended general range `r ≤ n i` and `n i - r ≤ r ^ 2`.
-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct AlgebraicGeometry

/-! ### Diagonal-slice span subspace $W_r$ -/

/-- Subspace $W_r = \{T \in K^{r,r,r} \mid T_{ijk} = 0 \text{ if } i, j, k \text{ are pairwise
distinct}\}$ of 3-tensors supported on triples with at least two equal coordinates. -/
def distinctCoordTensorSubmodule (K : Type*) [CommSemiring K] (r : ℕ) :
    Submodule K ((Fin 3 → Fin r) → K) where
  carrier := {T | ∀ i j k : Fin r, i ≠ j → j ≠ k → i ≠ k → T (vec3Dep i j k) = 0}
  add_mem' {_ _} h₁ h₂ i j k hij hjk hik := by simp [h₁ i j k hij hjk hik, h₂ i j k hij hjk hik]
  zero_mem' _ _ _ _ _ _ := rfl
  smul_mem' _ {_} hT i j k hij hjk hik := by simp [hT i j k hij hjk hik]

theorem distinctCoordTensorSubmodule_def (K : Type*) [CommSemiring K] (r : ℕ) :
    (distinctCoordTensorSubmodule K r : Set ((Fin 3 → Fin r) → K)) =
      {T | ∀ i j k : Fin r, i ≠ j → j ≠ k → i ≠ k → T (vec3Dep i j k) = 0} := by rfl

@[simp, grind =] theorem mem_distinctCoordTensorSubmodule_iff {K : Type*} [CommSemiring K]
    {r : ℕ} {T : (Fin 3 → Fin r) → K} :
    T ∈ distinctCoordTensorSubmodule K r ↔
      ∀ i j k : Fin r, i ≠ j → j ≠ k → i ≠ k → T (vec3Dep i j k) = 0 := by rfl

theorem mem_distinctCoordTensorSubmodule_iff_vecCons {K : Type*} [CommSemiring K] {r : ℕ}
    {T : (Fin 3 → Fin r) → K} :
    T ∈ distinctCoordTensorSubmodule K r ↔
      ∀ i j k : Fin r, i ≠ j → j ≠ k → i ≠ k → T ![i, j, k] = 0 := by
  rw [mem_distinctCoordTensorSubmodule_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
  have hcons : (vec3Dep i j k : Fin 3 → Fin r) = ![i, j, k] := by ext s; fin_cases s <;> simp
  rw [hcons]

theorem mem_distinctCoordTensorSubmodule_iff_injective {K : Type*} [CommSemiring K] {r : ℕ}
    {T : (Fin 3 → Fin r) → K} :
    T ∈ distinctCoordTensorSubmodule K r ↔
      ∀ x : Fin 3 → Fin r, Function.Injective x → T x = 0 := by
  rw [mem_distinctCoordTensorSubmodule_iff]; constructor
  · intro h x hx; rw [← vec3Dep_eta x]
    exact h (x 0) (x 1) (x 2) (fun h01 ↦ by have := hx h01; omega)
      (fun h12 ↦ by have := hx h12; omega) (fun h02 ↦ by have := hx h02; omega)
  · intro h i j k hij hjk hik
    refine h (vec3Dep i j k) fun a b hab ↦ ?_; fin_cases a <;> fin_cases b <;> simp_all

private def diagMatrixSubmodule (K : Type*) [CommSemiring K] (r : ℕ) :
    Submodule K (Matrix (Fin r) (Fin r) K) where
  carrier := {M | ∀ a b : Fin r, a ≠ b → M a b = 0}
  add_mem' {_ _} h₁ h₂ a b hab := by simp [h₁ a b hab, h₂ a b hab]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {_} hM a b hab := by simp [hM a b hab]

private lemma span_scaled_diag_eq_diagMatrixSubmodule {K : Type*} [Field K] {r : ℕ}
    (f : Fin r → Matrix (Fin r) (Fin r) K) (d : Fin r → K) (hd : ∀ a, d a ≠ 0)
    (hf : ∀ a b c : Fin r, f a b c = if b = a ∧ c = a then d a else 0) :
    Submodule.span K (Set.range f) = diagMatrixSubmodule K r := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun M hM ↦ ?_
  · rintro _ ⟨a, rfl⟩ b c hbc; rw [hf a b c]
    exact ite_eq_right_iff.mpr fun ⟨hb, hc⟩ ↦ (hbc (hb.trans hc.symm)).elim
  · have hM_eq : M = ∑ a : Fin r, (M a a * (d a)⁻¹) • f a := by
      ext b c; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hf]
      by_cases hbc : b = c
      · subst hbc; rw [Finset.sum_eq_single b]
        · simp [mul_assoc, inv_mul_cancel₀ (hd b)]
        · intro a _ hab; simp [hab.symm]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · rw [hM b c hbc]; symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hcond : ¬ (b = a ∧ c = a) := fun ⟨hb, hc⟩ ↦ hbc (hb.trans hc.symm)
        simp [hcond]
    rw [hM_eq]; exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma topLeftSlice_diag_entry {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    {hr : ∀ i, r ≤ n i} {T : (∀ i : Fin 3, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr) (i j k : Fin r) :
    T (vec3Dep (Fin.castLE (hr 0) i) (Fin.castLE (hr 1) j) (Fin.castLE (hr 2) k)) =
      if i = j ∧ j = k then T (fun s ↦ Fin.castLE (hr s) i) else 0 := by
  have hcast : vec3Dep (Fin.castLE (hr 0) i) (Fin.castLE (hr 1) j) (Fin.castLE (hr 2) k) =
      fun s ↦ Fin.castLE (hr s) (vec3Dep (n := fun _ ↦ r) i j k s) := by
    ext s; fin_cases s <;> simp
  rw [hcast]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; congr 1; ext s; fin_cases s <;> simp
  · refine (mem_subrankSupportSpace_iff.mp hT).1 (vec3Dep (n := fun _ ↦ r) i j k) fun hconst ↦ h ?_
    exact ⟨by simpa using hconst 0 1, by simpa using hconst 1 2⟩

private lemma headSliceSpan_eq_diagMatrixSubmodule {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    {hr : ∀ i, r ≤ n i} {T : (∀ i : Fin 3, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr) :
    headSliceSpan1 r hr T = diagMatrixSubmodule K r ∧
    headSliceSpan2 r hr T = diagMatrixSubmodule K r ∧
    headSliceSpan3 r hr T = diagMatrixSubmodule K r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [headSliceSpan1_def]
    refine span_scaled_diag_eq_diagMatrixSubmodule _
      (fun a ↦ T (fun s ↦ Fin.castLE (hr s) a)) (mem_subrankSupportSpace_iff.mp hT).2 fun a j k ↦ ?_
    rw [topLeftSlice1_apply, topLeftSlice_diag_entry hT a j k]
    by_cases h : j = a ∧ k = a
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (a = j ∧ j = k) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, (h1.trans h2).symm⟩
      simp [h, h']
  · rw [headSliceSpan2_def]
    refine span_scaled_diag_eq_diagMatrixSubmodule _
      (fun b ↦ T (fun s ↦ Fin.castLE (hr s) b)) (mem_subrankSupportSpace_iff.mp hT).2 fun b i k ↦ ?_
    rw [topLeftSlice2_apply, topLeftSlice_diag_entry hT i b k]
    by_cases h : i = b ∧ k = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (i = b ∧ b = k) := fun ⟨h1, h2⟩ ↦ h ⟨h1, h2.symm⟩
      simp [h, h']
  · rw [headSliceSpan3_def]
    refine span_scaled_diag_eq_diagMatrixSubmodule _
      (fun c ↦ T (fun s ↦ Fin.castLE (hr s) c)) (mem_subrankSupportSpace_iff.mp hT).2 fun c i j ↦ ?_
    rw [topLeftSlice3_apply, topLeftSlice_diag_entry hT i j c]
    by_cases h : i = c ∧ j = c
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (i = j ∧ j = c) := fun ⟨h1, h2⟩ ↦ h ⟨h1.trans h2, h2⟩
      simp [h, h']

/-- For every `T ∈ X_r`, the slot-tensored sum of the first `r` top-left slice spans equals $W_r$:
$P_1[1] + P_2[2] + P_3[3] = W_r$. -/
theorem matSlotSubmodule_headSliceSpan_sup_eq_distinctCoordTensorSubmodule {K : Type*} [Field K]
    {n : Fin 3 → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} {T : (∀ i : Fin 3, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr) :
    matSlotSubmodule1 (fun _ ↦ r) (headSliceSpan1 r hr T) ⊔
      matSlotSubmodule2 (fun _ ↦ r) (headSliceSpan2 r hr T) ⊔
      matSlotSubmodule3 (fun _ ↦ r) (headSliceSpan3 r hr T) =
      distinctCoordTensorSubmodule K r := by
  obtain ⟨h1, h2, h3⟩ := headSliceSpan_eq_diagMatrixSubmodule hT
  rw [h1, h2, h3]
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) ?_
  · intro U hU i j k _ hjk _; exact mem_matSlotSubmodule1_iff.mp hU i j k hjk
  · intro U hU i j k _ _ hik; exact mem_matSlotSubmodule2_iff.mp hU j i k hik
  · intro U hU i j k hij _ _; exact mem_matSlotSubmodule3_iff.mp hU k i j hij
  · intro U hU
    let U₁ : (Fin 3 → Fin r) → K := fun x ↦ if x 1 = x 2 then U x else 0
    let U₂ : (Fin 3 → Fin r) → K := fun x ↦ if x 1 ≠ x 2 ∧ x 0 = x 2 then U x else 0
    let U₃ : (Fin 3 → Fin r) → K := fun x ↦ if x 1 ≠ x 2 ∧ x 0 ≠ x 2 ∧ x 0 = x 1 then U x else 0
    have hU₁ : U₁ ∈ matSlotSubmodule1 (fun _ ↦ r) (diagMatrixSubmodule K r) :=
      mem_matSlotSubmodule1_iff.mpr fun i j k hjk ↦ by simp [U₁, hjk]
    have hU₂ : U₂ ∈ matSlotSubmodule2 (fun _ ↦ r) (diagMatrixSubmodule K r) :=
      mem_matSlotSubmodule2_iff.mpr fun j i k hik ↦ by simp [U₂, hik]
    have hU₃ : U₃ ∈ matSlotSubmodule3 (fun _ ↦ r) (diagMatrixSubmodule K r) :=
      mem_matSlotSubmodule3_iff.mpr fun k i j hij ↦ by simp [U₃, hij]
    have hsum : U = U₁ + U₂ + U₃ := by
      ext x; simp only [Pi.add_apply, U₁, U₂, U₃]
      by_cases h12 : x 1 = x 2
      · simp [h12]
      · by_cases h02 : x 0 = x 2
        · simp [h12, h02]
        · by_cases h01 : x 0 = x 1
          · simp [h12, h01]
          · simp only [h12, h02, h01, ↓reduceIte, add_zero, and_false]
            rw [← vec3Dep_eta x]
            exact mem_distinctCoordTensorSubmodule_iff.mp hU (x 0) (x 1) (x 2) h01 h12 h02
    rw [hsum]; exact Submodule.add_mem_sup (Submodule.add_mem_sup hU₁ hU₂) hU₃

/-- Decomposition $\mathrm{im}(d) = \mathcal{X}_1[1] + \mathcal{X}_2[2] + \mathcal{X}_3[3] + W_r +
Y_r$ for every $T \in X_r$. -/
theorem range_diffPsi3_one_eq_tail_sup_distinctCoord {K : Type*} [Field K] {n : Fin 3 → ℕ}
    {r : ℕ} {hr : ∀ i, r ≤ n i} {T : (∀ i : Fin 3, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr) :
    LinearMap.range (diffPsi3 K n r hr 1 1 1 T) =
      ((matSlotSubmodule1 (fun _ ↦ r) (tailSliceSpan1 r hr T) ⊔
        matSlotSubmodule2 (fun _ ↦ r) (tailSliceSpan2 r hr T) ⊔
        matSlotSubmodule3 (fun _ ↦ r) (tailSliceSpan3 r hr T)) ⊔
        distinctCoordTensorSubmodule K r).map (embedTopLeftCoord n r hr) ⊔
        subrankTangentSubmodule K n r hr := by
  rw [range_diffPsi3_one_eq_topLeft_sup, topLeftSliceSpan1_eq_sup, topLeftSliceSpan2_eq_sup,
    topLeftSliceSpan3_eq_sup, matSlotSubmodule1_sup, matSlotSubmodule2_sup, matSlotSubmodule3_sup,
    ← matSlotSubmodule_headSliceSpan_sup_eq_distinctCoordTensorSubmodule hT]
  simp only [Submodule.map_sup]; congr 1; ac_rfl

/-- Equivalence (lines 841–846): for any subspace $V \subseteq K^{r,r,r}$ containing $W_r$,
$V + Y_r = K^{n_1,n_2,n_3}$ iff $V = K^{r,r,r}$. -/
theorem map_embedTopLeftCoord_sup_subrankTangentSubmodule_eq_top_iff {K : Type*} [CommRing K]
    {n : Fin 3 → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) {V : Submodule K ((Fin 3 → Fin r) → K)}
    (hW : distinctCoordTensorSubmodule K r ≤ V) :
    V.map (embedTopLeftCoord n r hr) ⊔ subrankTangentSubmodule K n r hr = ⊤ ↔ V = ⊤ := by
  constructor
  · intro htop; rw [eq_top_iff]; intro U _
    have hmem : embedTopLeftCoord n r hr U ∈
        V.map (embedTopLeftCoord n r hr) ⊔ subrankTangentSubmodule K n r hr := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨v, hv, rfl⟩, Y, hY, hEq⟩
    have hrest := congrArg (restrictTopLeftCoord n r hr) hEq
    simp only [map_add, restrictTopLeftCoord_embedTopLeftCoord] at hrest
    have hD : restrictTopLeftCoord n r hr Y ∈ distinctCoordTensorSubmodule K r := by
      rw [mem_distinctCoordTensorSubmodule_iff]; intro i j k hij _ _
      rw [restrictTopLeftCoord_apply]
      refine mem_subrankTangentSubmodule_iff.mp hY (vec3Dep (n := fun _ ↦ r) i j k) fun hconst ↦
        hij (by simpa using hconst 0 1)
    rw [← hrest]; exact add_mem hv (hW hD)
  · intro htop; rw [htop, embedTopLeftCoord_map_top_sup_subrankTangentSubmodule]

/-- For every $T \in X_r$, $\mathrm{im}((d\psi_r)_{(1,1,1,T)}) = K^{n_1,n_2,n_3}$ iff
$\mathcal{X}_1[1] + \mathcal{X}_2[2] + \mathcal{X}_3[3] + W_r = K^{r,r,r}$. -/
theorem range_diffPsi3_one_eq_top_iff_tail_sup_distinctCoord_eq_top {K : Type*} [Field K]
    {n : Fin 3 → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} {T : (∀ i : Fin 3, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr) :
    LinearMap.range (diffPsi3 K n r hr 1 1 1 T) = ⊤ ↔
      (matSlotSubmodule1 (fun _ ↦ r) (tailSliceSpan1 r hr T) ⊔
        matSlotSubmodule2 (fun _ ↦ r) (tailSliceSpan2 r hr T) ⊔
        matSlotSubmodule3 (fun _ ↦ r) (tailSliceSpan3 r hr T)) ⊔
        distinctCoordTensorSubmodule K r = ⊤ := by
  rw [range_diffPsi3_one_eq_tail_sup_distinctCoord hT]
  exact map_embedTopLeftCoord_sup_subrankTangentSubmodule_eq_top_iff hr le_sup_right

/-! ### Theorem 3.9 and its characteristic-zero converse -/

private lemma tailSliceSpan_eq_map_tailTopLeftSlices_aux {K : Type*} [Field K] {n : Fin 3 → ℕ}
    {r : ℕ} {hr : ∀ i, r ≤ n i} (T : subrankTangentSubmodule K n r hr) (idx : Fin 3)
    (f : Fin (n idx - r) → Matrix (Fin r) (Fin r) K)
    (hf : ∀ a z, T.1 (Function.subtypeNeLift idx
      (fun j : ({idx}ᶜ : Set (Fin 3)) ↦ Fin.castLE (hr j.1) (z j))
      ⟨r + a.1, by have := hr idx; have := a.2; omega⟩) = matHatEquiv3 K r idx (f a) z) :
    Submodule.span K (Set.range f) =
      (Submodule.span K (Set.range (tailTopLeftSlices K n r hr T idx))).map
        (matHatEquiv3 K r idx).symm.toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span K) (congrArg Set.range (funext fun a ↦ ?_))
  apply (matHatEquiv3 K r idx).injective
  rw [Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  ext z; rw [tailTopLeftSlices_apply, topLeftCoordSlice_apply]; exact (hf a z).symm

private lemma tailSliceSpan_eq_map_tailTopLeftSlices {K : Type*} [Field K] {n : Fin 3 → ℕ}
    {r : ℕ} {hr : ∀ i, r ≤ n i} (T : subrankTangentSubmodule K n r hr) :
    tailSliceSpan1 r hr T.1 = (Submodule.span K (Set.range (tailTopLeftSlices K n r hr T 0))).map
        (matHatEquiv3 K r 0).symm.toLinearMap ∧
    tailSliceSpan2 r hr T.1 = (Submodule.span K (Set.range (tailTopLeftSlices K n r hr T 1))).map
        (matHatEquiv3 K r 1).symm.toLinearMap ∧
    tailSliceSpan3 r hr T.1 = (Submodule.span K (Set.range (tailTopLeftSlices K n r hr T 2))).map
        (matHatEquiv3 K r 2).symm.toLinearMap := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tailSliceSpan1_def]
    refine tailSliceSpan_eq_map_tailTopLeftSlices_aux T 0 _ fun a z ↦ ?_
    rw [matHatEquiv3_zero, matEquivCoordHat1_apply, topLeftSlice1_apply]
    exact congrArg T.1 (funext fun s ↦ by fin_cases s <;> simp [Function.subtypeNeLift] <;> rfl)
  · rw [tailSliceSpan2_def]
    refine tailSliceSpan_eq_map_tailTopLeftSlices_aux T 1 _ fun b z ↦ ?_
    rw [matHatEquiv3_one, matEquivCoordHat2_apply, topLeftSlice2_apply]
    exact congrArg T.1 (funext fun s ↦ by fin_cases s <;> simp [Function.subtypeNeLift] <;> rfl)
  · rw [tailSliceSpan3_def]
    refine tailSliceSpan_eq_map_tailTopLeftSlices_aux T 2 _ fun c z ↦ ?_
    rw [matHatEquiv3_two, matEquivCoordHat3_apply, topLeftSlice3_apply]
    exact congrArg T.1 (funext fun s ↦ by fin_cases s <;> simp [Function.subtypeNeLift] <;> rfl)

/-- **Theorem 3.9 (forward direction)** (`\label{thm:technical-lower-bound-strong}`): over any
infinite field `K`, if for generic `(n i - r)`-dimensional subspaces `X i ⊆ Mat_{r, r}` we have
`X₁[1] + X₂[2] + X₃[3] + W_r = K^{r,r,r}`, then `r ≤ genericSubrank K n`. -/
theorem technical_lower_bound_strong {K : Type*} [Field K] [Infinite K] {n : Fin 3 → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i)
    {𝒢 : Set (∀ i : Fin 3, Grassmannian K (n i - r) (Matrix (Fin r) (Fin r) K))}
    (h𝒢 : @IsOpen _
      (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
        (fun _ ↦ Matrix (Fin r) (Fin r) K)) 𝒢)
    (hne : 𝒢.Nonempty)
    (hspan : ∀ X ∈ 𝒢,
      (matSlotSubmodule1 (fun _ ↦ r) (X 0).submodule ⊔
        matSlotSubmodule2 (fun _ ↦ r) (X 1).submodule ⊔
        matSlotSubmodule3 (fun _ ↦ r) (X 2).submodule) ⊔
        distinctCoordTensorSubmodule K r = ⊤) :
    r ≤ genericSubrank K n := by
  obtain ⟨h𝒢'_open, h𝒢'_ne⟩ := pullback_isOpen_matGrassmannian3 h𝒢 hne
  obtain ⟨U, hU_open, hU_ne, hU_mem⟩ := exists_isOpen_subrankSupport_tail_mem hr h𝒢'_open h𝒢'_ne
  refine le_genericSubrank_of_isOpen_range_diffPsi3_one_eq_top hr hU_open hU_ne fun T hT ↦ ?_
  obtain ⟨hF, hW⟩ := hU_mem T hT
  obtain ⟨h1, h2, h3⟩ := tailSliceSpan_eq_map_tailTopLeftSlices T.1
  rw [range_diffPsi3_one_eq_top_iff_tail_sup_distinctCoord_eq_top
    (mem_subrankSupportOpenSet_iff.mp T.2), h1, h2, h3]
  have hsub (i : Fin 3) :
      (Submodule.span K (Set.range (tailTopLeftSlices K n r hr T.1 i))).map
        (matHatEquiv3 K r i).symm.toLinearMap =
        (Grassmannian.mapEquiv (matHatEquiv3 K r i).symm
          (frameTupleSpan K (fun j ↦ n j - r)
            (fun j ↦ coordHatSpace K (fun _ ↦ r) j) ⟨_, hF⟩ i)).submodule := by
    rw [Grassmannian.mapEquiv_submodule, frameTupleSpan_submodule]
  rw [hsub 0, hsub 1, hsub 2]
  exact hspan (fun i ↦ Grassmannian.mapEquiv (matHatEquiv3 K r i).symm
    (frameTupleSpan K (fun j ↦ n j - r) (fun j ↦ coordHatSpace K (fun _ ↦ r) j) ⟨_, hF⟩ i)) hW

/-- **Theorem 3.9** (`\label{thm:technical-lower-bound-strong}`): over a field `K` of
characteristic zero, for `r ≤ n i` and `n i - r ≤ r ^ 2` (`i : Fin 3`), `r ≤ genericSubrank K n`
holds iff for generic `(n i - r)`-dimensional subspaces `X i ⊆ Mat_{r, r}` we have
`X₁[1] + X₂[2] + X₃[3] + W_r = K^{r,r,r}`. -/
theorem technical_lower_bound_strong_iff {K : Type*} [Field K] [CharZero K] {n : Fin 3 → ℕ}
    (r : ℕ) (hr : ∀ i : Fin 3, r ≤ n i) (hdim : ∀ i : Fin 3, n i - r ≤ r ^ 2) :
    r ≤ genericSubrank K n ↔
      ∃ 𝒢 : Set (∀ i : Fin 3, Grassmannian K (n i - r) (Matrix (Fin r) (Fin r) K)),
        @IsOpen _
          (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
            (fun _ ↦ Matrix (Fin r) (Fin r) K)) 𝒢 ∧
        𝒢.Nonempty ∧
        ∀ X ∈ 𝒢,
          (matSlotSubmodule1 (fun _ ↦ r) (X 0).submodule ⊔
            matSlotSubmodule2 (fun _ ↦ r) (X 1).submodule ⊔
            matSlotSubmodule3 (fun _ ↦ r) (X 2).submodule) ⊔
            distinctCoordTensorSubmodule K r = ⊤ := by
  refine ⟨fun hle ↦ ?_, fun ⟨𝒢, h𝒢, hne, hspan⟩ ↦
    technical_lower_bound_strong hr h𝒢 hne hspan⟩
  rw [exists_isOpen_nonempty_matSlotSubmodule_sup_eq_top_iff_exists (fun _ ↦ r) (fun i ↦ n i - r)
    (distinctCoordTensorSubmodule K r)]
  obtain ⟨U, hU_open, ⟨T₀, hT₀⟩, hU_range⟩ :=
    (le_genericSubrank_iff_exists_isOpen_range_diffPsi3_one_eq_top r hr).mp hle
  let Y := subrankTangentSubmodule K n r hr
  let _ : TopologicalSpace Y := Module.zariskiTopology K Y
  let _ : TopologicalSpace (∀ i : Fin 3, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) :=
    Module.zariskiTopology K _
  let U_amb : Set Y := Subtype.val '' U
  have hU_amb_open : IsOpen U_amb :=
    (isOpen_zariski_subrankSupportOpenSet n r hr).isOpenMap_subtype_val U hU_open
  have hU_amb_ne : U_amb.Nonempty := ⟨T₀.1, T₀, hT₀, rfl⟩
  let π := tailTopLeftSlices K n r hr
  let V_amb : Set Y :=
    π ⁻¹' fullRankFrameTupleSet K (fun i ↦ n i - r) (fun i ↦ coordHatSpace K (fun _ ↦ r) i)
  have hV_amb_open : IsOpen V_amb :=
    (isOpen_zariski_fullRankFrameTupleSet K (fun i ↦ n i - r)
      (fun i ↦ coordHatSpace K (fun _ ↦ r) i)).preimage (LinearMap.continuous_zariski π)
  have hfinrank_hat (i : Fin 3) :
      Module.finrank K (coordHatSpace K (fun _ : Fin 3 ↦ r) i) = r ^ 2 := by
    rw [← (matHatEquiv3 K r i).finrank_eq]; simp [Module.finrank_matrix, sq]
  have hV_amb_ne : V_amb.Nonempty := by
    obtain ⟨F₀, hF₀⟩ := (nonempty_fullRankFrameTupleSet_iff K (fun i ↦ n i - r)
      (fun i ↦ coordHatSpace K (fun _ ↦ r) i)).mpr fun i ↦ by rw [hfinrank_hat i]; exact hdim i
    refine ⟨⟨extendWithDiagAndTail K n r F₀,
      extendWithDiagAndTail_mem_subrankTangentSubmodule hr F₀⟩, ?_⟩
    rw [Set.mem_preimage, tailTopLeftSlices_extendWithDiagAndTail]; exact hF₀
  obtain ⟨_, ⟨T_sub, hT_subU, rfl⟩, hT_full⟩ :=
    Module.nonempty_inter_of_isOpen_zariski hU_amb_open hV_amb_open hU_amb_ne hV_amb_ne
  let F_mat : ∀ i : Fin 3, Fin (n i - r) → Matrix (Fin r) (Fin r) K :=
    fun i a ↦ (matHatEquiv3 K r i).symm (π T_sub.1 i a)
  have hF_mat : F_mat ∈ fullRankFrameTupleSet K (fun i ↦ n i - r)
      (fun _ : Fin 3 ↦ Matrix (Fin r) (Fin r) K) := mem_fullRankFrameTupleSet_iff.mpr fun i ↦
    (LinearMap.linearIndependent_iff (matHatEquiv3 K r i).symm.toLinearMap
      (matHatEquiv3 K r i).symm.ker).mpr ((mem_fullRankFrameTupleSet_iff.mp hT_full) i)
  let X := frameTupleSpan K (fun i ↦ n i - r)
    (fun _ : Fin 3 ↦ Matrix (Fin r) (Fin r) K) ⟨F_mat, hF_mat⟩
  refine ⟨X, ?_⟩
  obtain ⟨h1, h2, h3⟩ := tailSliceSpan_eq_map_tailTopLeftSlices T_sub.1
  have hXsub (i : Fin 3) :
      (X i).submodule = (Submodule.span K (Set.range (π T_sub.1 i))).map
        (matHatEquiv3 K r i).symm.toLinearMap := by
    rw [frameTupleSpan_submodule, Submodule.map_span, ← Set.range_comp]; rfl
  rw [hXsub 0, hXsub 1, hXsub 2, ← h1, ← h2, ← h3]
  exact (range_diffPsi3_one_eq_top_iff_tail_sup_distinctCoord_eq_top
    (mem_subrankSupportOpenSet_iff.mp T_sub.2)).mp (hU_range T_sub hT_subU)

end Papers.arxiv_2205_15168
