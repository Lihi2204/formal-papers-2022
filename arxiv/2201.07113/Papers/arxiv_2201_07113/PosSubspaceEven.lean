module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07113.TernaryWeights

/-!
# Even-Dimension Three-Weight Ternary Codes on $B_+(f)$ and GMMF Constructions

Formalizes the quadratic bent Walsh spectrum, constructive GMMF families realizing non-degenerate
sign-set subspaces, and even-dimension three-weight ternary linear codes on $B_+(f)$ from Section 3
(`\label{SectionConstruction}`, `main.tex:592-699`) of Rumi Melih Pelen (`arXiv:2201.07113v1`).

## Main declarations
- `isPAryBent_quadForm_iff`, `walsh_quadForm_spectrum`, `exists_quadBent_typePlus_and_typeMinus`,
  `pelenGMMF_weaklyRegular_type_and_even`, `exists_even_pelenGMMF_posSet_subspace`,
  `exists_even_pelenGMMF_negSet_subspace`, `card_bentPosPreimage_even`,
  `ker_and_finrank_posEvenCode`, `card_nonzero_bentPosPreimage_gt_pow_iff_even`,
  `posSubspaceCode_even_threeWeight`.

## Source correspondence
- Section 3 (`\label{SectionConstruction}`): `walsh_quadForm_spectrum` (Proposition `\ref{w+-}`),
  `exists_quadBent_typePlus_and_typeMinus` (Corollary `\ref{qtype}`),
  `pelenGMMF_weaklyRegular_type_and_even`, `exists_even_pelenGMMF_posSet_subspace`,
  `exists_even_pelenGMMF_negSet_subspace` (Remark `\ref{rem2}`), `card_bentPosPreimage_even`
  (`\eqref{car+}`), `ker_and_finrank_posEvenCode` (Proposition `\ref{kernel}`),
  `card_nonzero_bentPosPreimage_gt_pow_iff_even` (Remark `\ref{rem3}`), and
  `posSubspaceCode_even_threeWeight` (Theorem `\ref{even}` and Table `\ref{tabloo1}`).

## Formalization notes
In Table `\ref{tabloo1}` (`main.tex:691`), $E_{2 \cdot 3^{r-2}}$ is printed as $3^{2r-n-1} +
3^{r - n/2 - 1}$, whereas the proof at `main.tex:674` (and Examples 1–2 at `main.tex:710, 724`)
derives $3^{2r-n-1} - 3^{r - n/2 - 1} + 3^{r - n/2} - 1$.
-/

public section
namespace Papers.arxiv_2201_07113
open Finset BooleanFunction InformationTheory
open scoped BigOperators

section QuadraticAndGMMF
private lemma legendreSym_prod_val {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (d : ι → ZMod p) : legendreSym p (∏ i ∈ s, d i).val = ∏ i ∈ s, legendreSym p (d i).val := by
  classical
  have hp : p.Prime := Fact.out; have : Fact (1 < p) := ⟨hp.one_lt⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ZMod.val_one, Nat.cast_one, legendreSym.at_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, ZMod.val_mul, Int.natCast_emod,
      ← legendreSym.mod, Nat.cast_mul, legendreSym.mul]
/-- A diagonal quadratic form $Q_d(x) = \sum_i d_i x_i^2$ over an odd prime $p$ is bent iff
$d_i \ne 0$ for all $i$. -/
theorem isPAryBent_quadForm_iff {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : Fin n → ZMod p) :
    IsPAryBent (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) ↔ ∀ i : Fin n, d i ≠ 0 := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun hf i hi0 ↦ ?_, isPAryBent_quadForm hp2⟩
  let α : Fin n → ZMod p := Pi.single i 1
  have hfactor : paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) α =
      ∏ j : Fin n, ∑ t : ZMod p, pRootOfUnityZMod p (d j * t ^ 2 - α j * t) := by
    rw [paryWalshTransform_dotProductBilin, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [quadForm_def, dotProduct, ← Finset.sum_sub_distrib]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert b s hb ihs =>
      rw [Finset.sum_insert hb, Finset.prod_insert hb, pRootOfUnityZMod_add, ihs]
  have hzero_i : (∑ t : ZMod p, pRootOfUnityZMod p (d i * t ^ 2 - α i * t)) = 0 := by
    simp only [hi0, show α i = 1 from Pi.single_eq_same i 1, zero_mul, one_mul, zero_sub]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]; simpa using sum_pRootOfUnityZMod p hp.one_lt
  have hnorm := hf α
  rw [hfactor, Finset.prod_eq_zero (Finset.mem_univ i) hzero_i, norm_zero] at hnorm
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne hnorm
/-- Walsh spectrum of a diagonal quadratic bent function $Q_d$ over an odd prime $p$. -/
theorem walsh_quadForm_spectrum {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : Fin n → ZMod p}
    (hd : ∀ i : Fin n, d i ≠ 0) (α : Fin n → ZMod p) :
    let B := dotProductBilin (ZMod p) (ZMod p)
    paryWalshTransform B (quadForm d) α =
      if p % 4 = 1 then (legendreSym p (∏ i : Fin n, d i).val : ℂ) *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B (quadForm d) α)
      else (legendreSym p (∏ i : Fin n, d i).val : ℂ) * Complex.I ^ n *
        Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
        pRootOfUnityZMod p (paryBentDual B (quadForm d) α) := by
  have hp : p.Prime := Fact.out; have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  dsimp only; rw [paryWalshTransform_quadForm hp2 hd α, paryBentDual_quadForm hp2 hd α,
    ← legendreSym_prod_val Finset.univ d]
  have hI := (I_pow_pred_div_two_mod_two_pow hodd n).symm
  rw [show ((legendreSym p (∏ i : Fin n, d i).val : ℤ) : ℂ) *
        (-1 : ℂ) ^ ((p - 1) / 2 * (n / 2)) * kswBaseFactor p n =
      (legendreSym p (∏ i : Fin n, d i).val : ℂ) * (Complex.I ^ ((p - 1) / 2 % 2)) ^ n by
    rw [mul_assoc, hI]]
  by_cases hmod : p % 4 = 1
  · simp [hmod, show (p - 1) / 2 % 2 = 0 by omega]
  · simp [hmod, show (p - 1) / 2 % 2 = 1 by omega]
/-- Diagonal quadratic bent functions of type $(+)$ and $(-)$ exist for odd $p$ and $n \ge 1$. -/
theorem exists_quadBent_typePlus_and_typeMinus {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (∃ d : Fin n → ZMod p, (∀ i, d i ≠ 0) ∧
      IsBentTypePlus (dotProductBilin (ZMod p) (ZMod p)) (quadForm d)) ∧
    (∃ d : Fin n → ZMod p, (∀ i, d i ≠ 0) ∧
      IsBentTypeMinus (dotProductBilin (ZMod p) (ZMod p)) (quadForm d)) := by
  cases n with
  | zero => omega
  | succ m => exact ⟨exists_quadForm_isBentTypePlus hp2 m, exists_quadForm_isBentTypeMinus hp2 m⟩
/-- Uniform type and parity preservation for `pelenGMMF`. -/
theorem pelenGMMF_weaklyRegular_type_and_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Fintype V₁] [FiniteDimensional (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [Fintype V₂] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hwr : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z)) :
    let B := B₁.prod (B₂.prod B₂); let F := pelenGMMF B₂ fFam
    ((∀ z : V₂, IsBentTypePlus B₁ (fFam z)) → IsWeaklyRegularBent B F ∧ IsBentTypePlus B F) ∧
    ((∀ z : V₂, IsBentTypeMinus B₁ (fFam z)) → IsWeaklyRegularBent B F ∧ IsBentTypeMinus B F) ∧
    ((∀ (z : V₂) (x : V₁), fFam z x = fFam z (-x)) → (∀ z : V₂, fFam (-z) = fFam z) →
      ∀ v : V₁ × V₂ × V₂, F v = F (-v)) := by
  obtain ⟨hbent, hsign, _⟩ := pelenGMMF_bent_and_dual hp2 hB₂_symm hB₂_nd (fun z ↦ (hwr z).1)
  refine ⟨fun hplus ↦ ?_, fun hminus ↦ ?_, fun hev_x hev_z ⟨x, y, z⟩ ↦ ?_⟩
  · have hall (z : V₂) (α : V₁) : paryBentSign B₁ (fFam z) α = true := by
      obtain ⟨_, s, hs⟩ := hwr z; exact (hs α).trans ((hs 0).symm.trans (hplus z).2)
    exact ⟨(pelenGMMF_weaklyRegular_iff hp2 hB₂_symm hB₂_nd (fun z ↦ (hwr z).1)).mpr ⟨true, hall⟩,
      hbent, (hsign 0 0 0).trans (hall 0 0)⟩
  · have hall (z : V₂) (α : V₁) : paryBentSign B₁ (fFam z) α = false := by
      obtain ⟨_, s, hs⟩ := hwr z; exact (hs α).trans ((hs 0).symm.trans (hminus z).2)
    exact ⟨(pelenGMMF_weaklyRegular_iff hp2 hB₂_symm hB₂_nd (fun z ↦ (hwr z).1)).mpr ⟨false, hall⟩,
      hbent, (hsign 0 0 0).trans (hall 0 0)⟩
  · change pelenGMMF B₂ fFam (x, y, z) = pelenGMMF B₂ fFam (-x, -y, -z)
    simp [pelenGMMF_def, hev_z z, ← hev_x z x]
private def prefixCoordSubmodule (p s s₁ : ℕ) : Submodule (ZMod p) (Fin s → ZMod p) where
  carrier := {y : Fin s → ZMod p | ∀ i : Fin s, s₁ ≤ i.1 → y i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx i hi := by simp [hx i hi]
private lemma prefixCoordSubmodule_nondegenerate_and_finrank {p s s₁ : ℕ} [Fact p.Prime]
    (hs₁ : s₁ ≤ s) :
    IsNonDegenerateSubspace (dotProductBilin (ZMod p) (ZMod p)) (prefixCoordSubmodule p s s₁) ∧
      Module.finrank (ZMod p) (prefixCoordSubmodule p s s₁) = s₁ := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have hsymm : (dotProductBilin (ZMod p) (ZMod p) :
      LinearMap.BilinForm (ZMod p) (Fin s → ZMod p)).IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  refine ⟨?_, ?_⟩
  · rw [isNonDegenerateSubspace_iff hsymm.isRefl]; intro y hy hortho; ext i
    by_cases hi : s₁ ≤ i.1
    · exact hy i hi
    · have hw : (Pi.single i (1 : ZMod p) : Fin s → ZMod p) ∈ prefixCoordSubmodule p s s₁ :=
        fun k hk ↦ Pi.single_eq_of_ne (fun hki ↦ by subst hki; omega) 1
      simpa [dotProductBilin_apply_apply] using hortho (Pi.single i 1) hw
  · let e : (Fin s₁ → ZMod p) ≃ₗ[ZMod p] prefixCoordSubmodule p s s₁ :=
      { toFun := fun u ↦ ⟨fun i ↦ if h : i.1 < s₁ then u ⟨i.1, h⟩ else 0,
          fun i hi ↦ by simp [show ¬ i.1 < s₁ by omega]⟩
        invFun := fun y j ↦ y.1 ⟨j.1, by omega⟩
        left_inv := fun u ↦ by ext j; simp
        right_inv := fun y ↦ by
          ext i; dsimp only; by_cases h : i.1 < s₁ <;>
            [simp [h]; (simp only [h, ↓reduceDIte]; exact (y.2 i (by omega)).symm)]
        map_add' := fun u v ↦ by ext i; dsimp only; by_cases h : i.1 < s₁ <;> simp [h]
        map_smul' := fun c u ↦ by ext i; dsimp only; by_cases h : i.1 < s₁ <;> simp [h] }
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
private lemma exists_even_pelenGMMF_sign_subspace {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m s s₁ : ℕ}
    (hm : 1 ≤ m) (hs₁ : s₁ < s) (j₀ : ZMod p) (target : Bool) :
    ∃ (fFam : (Fin s → ZMod p) → (Fin m → ZMod p) → ZMod p)
      (W : Submodule (ZMod p) ((Fin m → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p))),
      let B := LinearMap.BilinForm.prod (dotProductBilin (ZMod p) (ZMod p))
        (LinearMap.BilinForm.prod (dotProductBilin (ZMod p) (ZMod p))
          (dotProductBilin (ZMod p) (ZMod p)))
      let F := pelenGMMF (dotProductBilin (ZMod p) (ZMod p)) fFam
      IsNonWeaklyRegularBent B F ∧ IsPAryDualBent B F ∧ (∀ v, F v = F (-v)) ∧ F 0 = j₀ ∧
      (W : Set _) = (if target then paryBentPosSet B F else paryBentNegSet B F) ∧
      IsNonDegenerateSubspace B W ∧ Module.finrank (ZMod p) W = m + s₁ + s := by
  classical
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  let B₁ : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
  let B₂ : LinearMap.BilinForm (ZMod p) (Fin s → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
  obtain ⟨⟨d_p, hd_p, hplus⟩, ⟨d_m, hd_m, hminus⟩⟩ := exists_quadBent_typePlus_and_typeMinus hp2 hm
  let d_t := if target then d_p else d_m; let d_o := if target then d_m else d_p
  have hd_t : ∀ i, d_t i ≠ 0 := fun i ↦ by dsimp [d_t]; split_ifs <;> [exact hd_p i; exact hd_m i]
  have hd_o : ∀ i, d_o i ≠ 0 := fun i ↦ by dsimp [d_o]; split_ifs <;> [exact hd_m i; exact hd_p i]
  have hs_t : paryBentSign B₁ (quadForm d_t) 0 = target := by
    cases target <;> [exact hminus.2; exact hplus.2]
  have hs_o : paryBentSign B₁ (quadForm d_o) 0 = !target := by
    cases target <;> [exact hplus.2; exact hminus.2]
  let U := prefixCoordSubmodule p s s₁
  obtain ⟨hU_nd, hU_dim⟩ := prefixCoordSubmodule_nondegenerate_and_finrank (p := p) hs₁.le
  let fFam : (Fin s → ZMod p) → (Fin m → ZMod p) → ZMod p := fun z ↦
    if z = 0 then fun x ↦ quadForm d_t x + j₀ else if z ∈ U then quadForm d_t else quadForm d_o
  have hwr_t : IsWeaklyRegularBent B₁ (quadForm d_t) := isWeaklyRegularBent_quadForm hp2 hd_t
  have hwr_o : IsWeaklyRegularBent B₁ (quadForm d_o) := isWeaklyRegularBent_quadForm hp2 hd_o
  have hshift := isPAryBent_add_const hp2 hwr_t.1 j₀
  have hwr_0 : IsWeaklyRegularBent B₁ (fun x ↦ quadForm d_t x + j₀) := by
    obtain ⟨_, s_t, hs⟩ := hwr_t; exact ⟨hshift.1, s_t, fun α ↦ (hshift.2.1 α).trans (hs α)⟩
  have hf_wr (z : Fin s → ZMod p) : IsWeaklyRegularBent B₁ (fFam z) := by
    dsimp only [fFam]; split_ifs <;> [exact hwr_0; exact hwr_t; exact hwr_o]
  have hf_sign (z : Fin s → ZMod p) :
      paryBentSign B₁ (fFam z) 0 = if z ∈ U then target else !target := by
    by_cases hz0 : z = 0
    · subst hz0; simp only [U.zero_mem, fFam, ↓reduceIte]; exact (hshift.2.1 0).trans hs_t
    · by_cases hzU : z ∈ U <;> simp [fFam, hz0, hzU, hs_t, hs_o]
  have hU_iff (z : Fin s → ZMod p) : z ∈ U ↔ paryBentSign B₁ (fFam z) 0 = target := by
    rw [hf_sign]; by_cases hzU : z ∈ U <;> cases target <;> simp [hzU]
  have hB₁_symm : B₁.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₁_nd : B₁.Nondegenerate := nondegenerate_dotProductBilin p (Fin m)
  have hB₂_symm : B₂.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₂_nd : B₂.Nondegenerate := nondegenerate_dotProductBilin p (Fin s)
  have hnwr : IsNonWeaklyRegularBent (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) := by
    rw [pelenGMMF_nonWeaklyRegular_iff (B₁ := B₁) (B₂ := B₂) hp2 hB₂_symm hB₂_nd
      (fun z ↦ (hf_wr z).1)]; right; let z₂ : Fin s → ZMod p := Pi.single ⟨s₁, hs₁⟩ 1
    have hz₂_not_U : z₂ ∉ U := fun hz₂ ↦ by simpa [z₂] using hz₂ ⟨s₁, hs₁⟩ le_rfl
    refine ⟨0, z₂, 0, 0, ?_⟩; rw [hf_sign 0, hf_sign z₂]; cases target <;> simp [U.zero_mem,
      hz₂_not_U]
  have hev : ∀ v, pelenGMMF B₂ fFam v = pelenGMMF B₂ fFam (-v) := by
    refine (pelenGMMF_weaklyRegular_type_and_even (B₁ := B₁) (B₂ := B₂) hp2 hB₂_symm hB₂_nd
      hf_wr).2.2 (fun z x ↦ by dsimp only [fFam]; split_ifs <;> simp [quadForm_neg_arg]) ?_
    intro z; dsimp only [fFam]
    have h0 : (-z = 0) ↔ (z = 0) := neg_eq_zero; have hU : (-z ∈ U) ↔ (z ∈ U) := U.neg_mem_iff
    by_cases hz0 : z = 0 <;> by_cases hzU : z ∈ U <;> simp [h0, hU, hz0, hzU]
  have hF0 : pelenGMMF B₂ fFam 0 = j₀ := by
    change pelenGMMF B₂ fFam (0, 0, 0) = j₀; simp [pelenGMMF_def, fFam]
  have hdual := pelenGMMF_dualBent_of_weaklyRegular (B₁ := B₁) (B₂ := B₂) hp2 hB₁_symm hB₁_nd
    hB₂_symm hB₂_nd hf_wr
  cases target
  · have hU_eq : (U : Set (Fin s → ZMod p)) = gmmfNegIndexSet B₁ fFam := by
      ext z; rw [SetLike.mem_coe, mem_gmmfNegIndexSet_iff, isBentTypeMinus_iff, hU_iff z]
      exact ⟨fun h ↦ ⟨(hf_wr z).1, h⟩, fun h ↦ h.2⟩
    obtain ⟨hW_set, hW_nd, hW_dim⟩ := pelenGMMF_negSet_submodule (B₁ := B₁) (B₂ := B₂) hp2
      hB₁_symm hB₁_nd hB₂_symm hB₂_nd hf_wr hU_eq hU_nd
    refine ⟨fFam, _, hnwr, hdual, hev, hF0, hW_set, hW_nd, ?_⟩
    rw [hW_dim, Module.finrank_pi, Fintype.card_fin, hU_dim, Module.finrank_pi, Fintype.card_fin]
  · have hU_eq : (U : Set (Fin s → ZMod p)) = gmmfPosIndexSet B₁ fFam := by
      ext z; rw [SetLike.mem_coe, mem_gmmfPosIndexSet_iff, isBentTypePlus_iff, hU_iff z]
      exact ⟨fun h ↦ ⟨(hf_wr z).1, h⟩, fun h ↦ h.2⟩
    obtain ⟨hW_set, hW_nd, hW_dim⟩ := pelenGMMF_posSet_submodule (B₁ := B₁) (B₂ := B₂) hp2
      hB₁_symm hB₁_nd hB₂_symm hB₂_nd hf_wr hU_eq hU_nd
    refine ⟨fFam, _, hnwr, hdual, hev, hF0, hW_set, hW_nd, ?_⟩
    rw [hW_dim, Module.finrank_pi, Fintype.card_fin, hU_dim, Module.finrank_pi, Fintype.card_fin]

/-- Constructive GMMF existence for $B_+(F)$ as a non-degenerate subspace of dimension $m+s_1+s$. -/
theorem exists_even_pelenGMMF_posSet_subspace {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m s s₁ : ℕ}
    (hm : 1 ≤ m) (hs₁ : s₁ < s) (j₀ : ZMod p) :
    let B₁ : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
    let B₂ : LinearMap.BilinForm (ZMod p) (Fin s → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
    let B := B₁.prod (B₂.prod B₂)
    ∃ (fFam : (Fin s → ZMod p) → (Fin m → ZMod p) → ZMod p)
      (W : Submodule (ZMod p) ((Fin m → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p))),
      let F := pelenGMMF B₂ fFam
      IsNonWeaklyRegularBent B F ∧ IsPAryDualBent B F ∧ (∀ v, F v = F (-v)) ∧ F 0 = j₀ ∧
      (W : Set _) = paryBentPosSet B F ∧ IsNonDegenerateSubspace B W ∧
      Module.finrank (ZMod p) W = m + s₁ + s :=
  exists_even_pelenGMMF_sign_subspace hp2 hm hs₁ j₀ true

/-- Constructive GMMF existence for $B_-(F)$ as a non-degenerate subspace of dimension $m+s_1+s$. -/
theorem exists_even_pelenGMMF_negSet_subspace {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m s s₁ : ℕ}
    (hm : 1 ≤ m) (hs₁ : s₁ < s) (j₀ : ZMod p) :
    let B₁ : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
    let B₂ : LinearMap.BilinForm (ZMod p) (Fin s → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
    let B := B₁.prod (B₂.prod B₂)
    ∃ (fFam : (Fin s → ZMod p) → (Fin m → ZMod p) → ZMod p)
      (W : Submodule (ZMod p) ((Fin m → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p))),
      let F := pelenGMMF B₂ fFam
      IsNonWeaklyRegularBent B F ∧ IsPAryDualBent B F ∧ (∀ v, F v = F (-v)) ∧ F 0 = j₀ ∧
      (W : Set _) = paryBentNegSet B F ∧ IsNonDegenerateSubspace B W ∧
      Module.finrank (ZMod p) W = m + s₁ + s :=
  exists_even_pelenGMMF_sign_subspace hp2 hm hs₁ j₀ false
end QuadraticAndGMMF

section EvenPosSubspaceCodes
private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    ∑ i : ZMod 3, g i = g 0 + g 1 + g 2 := Fin.sum_univ_three g
private lemma zmod3_shifts_ne (j : ZMod 3) : j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 :=
  ⟨fun h ↦ absurd (add_left_cancel (h.trans (add_zero j).symm)) (by decide),
   fun h ↦ absurd (add_left_cancel (h.trans (add_zero j).symm)) (by decide),
   fun h ↦ absurd (add_left_cancel h) (by decide)⟩
private lemma zmod3_ne_iff_or (x j : ZMod 3) : x ≠ j ↔ x = j + 1 ∨ x = j + 2 := by
  obtain ⟨h1, h2, _⟩ := zmod3_shifts_ne j
  refine ⟨fun hne ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ h2)⟩
  have hlt : (x - j).val < 3 := ZMod.val_lt (x - j)
  have hval : ((x - j).val : ZMod 3) = x - j := ZMod.natCast_zmod_val (x - j)
  interval_cases (x - j).val <;> norm_num at hval
  · exact absurd (sub_eq_zero.mp hval.symm) hne
  · left; linear_combination -hval
  · right; linear_combination -hval
private lemma pow_three_mul_eq {a b c : ℕ} (h : a + b = c) : 3 ^ a * 3 ^ b = 3 ^ c := by
  rw [← pow_add, h]
private lemma card_fiber_four_classes {α : Type*} [Fintype α] (wt : α → ℕ)
    (U₀ U₁ U₂ U₃ : Finset α) {w₁ w₂ w₃ : ℕ} (hord : 0 < w₁ ∧ w₁ < w₃ ∧ w₃ < w₂)
    (hcov : ∀ u : α, u ∈ U₀ ∨ u ∈ U₁ ∨ u ∈ U₂ ∨ u ∈ U₃)
    (h0 : ∀ u ∈ U₀, wt u = 0) (h1 : ∀ u ∈ U₁, wt u = w₁)
    (h2 : ∀ u ∈ U₂, wt u = w₂) (h3 : ∀ u ∈ U₃, wt u = w₃) (w : ℕ) :
    Fintype.card {u : α // wt u = w} =
      if w = 0 then U₀.card else if w = w₁ then U₁.card
      else if w = w₂ then U₂.card else if w = w₃ then U₃.card else 0 := by
  classical
  rw [Fintype.card_subtype]
  have hval (u : α) : (u ∈ U₀ ∧ wt u = 0) ∨ (u ∈ U₁ ∧ wt u = w₁) ∨
      (u ∈ U₂ ∧ wt u = w₂) ∨ (u ∈ U₃ ∧ wt u = w₃) := by
    rcases hcov u with hu | hu | hu | hu <;>
      [exact Or.inl ⟨hu, h0 u hu⟩; exact Or.inr (Or.inl ⟨hu, h1 u hu⟩);
       exact Or.inr (Or.inr (Or.inl ⟨hu, h2 u hu⟩)); exact Or.inr (Or.inr (Or.inr ⟨hu, h3 u hu⟩))]
  have eq_fin {T : Finset α} {v : ℕ} (hv : ∀ u ∈ T, wt u = v) (hnot : ∀ u, wt u = v → u ∈ T) :
      (Finset.univ.filter fun u ↦ wt u = v).card = T.card := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hnot u, hv u⟩
  by_cases c0 : w = 0
  · subst c0; simp only [↓reduceIte]; exact eq_fin h0 fun u hw ↦ by
      rcases hval u with ⟨hu, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> [exact hu; omega; omega; omega]
  · simp only [c0, ↓reduceIte]; by_cases c1 : w = w₁
    · subst c1; simp only [↓reduceIte]; exact eq_fin h1 fun u hw ↦ by
        rcases hval u with ⟨_, e⟩ | ⟨hu, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> [omega; exact hu; omega; omega]
    · simp only [c1, ↓reduceIte]; by_cases c2 : w = w₂
      · subst c2; simp only [↓reduceIte]; exact eq_fin h2 fun u hw ↦ by
          rcases hval u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨hu, _⟩ | ⟨_, e⟩ <;> [omega; omega; exact hu; omega]
      · simp only [c2, ↓reduceIte]; by_cases c3 : w = w₃
        · subst c3; simp only [↓reduceIte]; exact eq_fin h3 fun u hw ↦ by
            rcases hval u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨hu, _⟩ <;>
              [omega; omega; omega; exact hu]
        · simp only [c3, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _; rcases hval u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> omega
private lemma solve_even_ternary_coeffs (c : ZMod 3 → ℤ) (S M : ℤ) (j₀ : ZMod 3)
    (hsum : c 0 + c 1 + c 2 = 3 * S)
    (hzeta : (∑ i : ZMod 3, (c i : ℂ) * pRootOfUnityZMod 3 i) =
      (3 : ℂ) * (M : ℂ) * pRootOfUnityZMod 3 j₀) :
    c j₀ = S + 2 * M ∧ ∀ i : ZMod 3, i ≠ j₀ → c i = S - M := by
  let b : ZMod 3 → ℤ := fun i ↦ (S - M) + if i = j₀ then 3 * M else 0
  have hb_zeta : (∑ i : ZMod 3, (b i : ℂ) * pRootOfUnityZMod 3 i) =
      (3 : ℂ) * (M : ℂ) * pRootOfUnityZMod 3 j₀ := by
    have hsp (i : ZMod 3) : (b i : ℂ) * pRootOfUnityZMod 3 i =
        ((S - M : ℤ) : ℂ) * pRootOfUnityZMod 3 i +
          if i = j₀ then (3 : ℂ) * (M : ℂ) * pRootOfUnityZMod 3 j₀ else 0 := by
      dsimp only [b]; split_ifs with hi <;> [subst hi; skip] <;> push_cast <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsp i, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_pRootOfUnityZMod 3 (by decide), mul_zero, zero_add]; simp
  have hb_sum : b 0 + b 1 + b 2 = 3 * S := by
    have hrot : ∑ i : ZMod 3, b (j₀ + i) = ∑ k : ZMod 3, b k := Equiv.sum_comp (Equiv.addLeft j₀) b
    rw [← sum_zmod3 b, ← hrot, sum_zmod3 (fun i ↦ b (j₀ + i)), add_zero]
    obtain ⟨h1, h2, _⟩ := zmod3_shifts_ne j₀; simp only [b, h1, h2, ↓reduceIte]; ring
  have heq := ternary_coeff_eq_of_sum_eq c b (hzeta.trans hb_zeta.symm) (hsum.trans hb_sum.symm)
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have hj := heq j₀; simp only [b, ↓reduceIte] at hj; linarith
  · have hi' := heq i; simp only [b, hi, ↓reduceIte, add_zero] at hi'; exact hi'
variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]
  [FiniteDimensional (ZMod 3) V]
private lemma three_pow_mod_four_of_even {n : ℕ} (hn : Even n) : 3 ^ n % 4 = 1 := by
  obtain ⟨m, rfl⟩ := hn; rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
private lemma rpow_three_half_of_even {n : ℕ} (hn : Even n) :
    Complex.ofReal (((3 : ℕ) : ℝ) ^ ((n : ℝ) / 2)) = ((3 ^ (n / 2) : ℕ) : ℂ) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show (m + m) / 2 = m by omega, show (((m + m : ℕ) : ℝ) / 2) = (m : ℝ) by push_cast; ring,
    Real.rpow_natCast]; norm_cast
omit [DecidableEq V] [FiniteDimensional (ZMod 3) V] in
private lemma charSumInt_zero_eq_card (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V}
    [Fintype S] (hS : ∀ x ∈ S, -x ∈ S) : charSumInt B S 0 = (S.toFinset.card : ℤ) := by
  have hsum := sum_pRootOfUnityZMod_eq_charSumInt B hS 0
  simp only [B.zero_left, pRootOfUnityZMod_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact Int.cast_injective hsum.symm
omit [DecidableEq V] in
private lemma finrank_lt_of_nonWeaklyRegular {B : LinearMap.BilinForm (ZMod 3) V} {f : V → ZMod 3}
    (hnwr : IsNonWeaklyRegularBent B f) {W : Submodule (ZMod 3) V}
    (hW_eq : (W : Set V) = paryBentPosSet B f) :
    Module.finrank (ZMod 3) W < Module.finrank (ZMod 3) V := by
  classical
  obtain ⟨_, ⟨y, hy⟩⟩ := nonWeaklyRegular_posSet_negSet_nonempty hnwr
  have hyW : y ∉ (W : Set V) := fun h ↦
    Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B f) (hW_eq ▸ h) hy
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ (W : Set V).toFinset,
     fun heq ↦ hyW (Set.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ y))⟩)
  rw [Set.toFinset_card, Finset.card_univ] at hlt; change Fintype.card W < Fintype.card V at hlt
  rw [card_eq_pow_finrank (p := 3), card_eq_pow_finrank (p := 3)] at hlt
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp hlt
omit [DecidableEq V] in
private lemma bentPosCharSum_even_eq {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_even : Even (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hdual : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x)) (u : V)
    [Decidable (u ∈ paryBentPosSet B (paryBentDual B f))] :
    bentPosCharSum B f u = if u ∈ paryBentPosSet B (paryBentDual B f) then
        ((3 ^ (Module.finrank (ZMod 3) V / 2) : ℕ) : ℂ) * pRootOfUnityZMod 3 (f u) else 0 := by
  have hd_iff : paryBentSign B (fun α ↦ paryBentDual B f α + B α u) 0 = true ↔
      u ∈ paryBentPosSet B (paryBentDual B f) := by
    have hde := (paryBentDual_neg_and_zero_of_even (by decide) hdual.1 rfl heven).1
    rw [paryBentSign_dual_add_bilin_iff_typePlus hB_symm hdual u,
      show (fun α ↦ paryBentDual B f α + B α u) = fun α ↦ paryBentDual B f α + B u α from
        funext fun α ↦ by rw [hB_symm.eq α u],
      ← mem_posSet_iff_add_bilin_typePlus (by decide) hdual.2 hde u]
  rw [bentPosCharSum_eq (by decide) hB_symm hB_nd hdual u, rpow_three_half_of_even hn_even]
  simp only [three_pow_mod_four_of_even hn_even, ↓reduceIte]
  by_cases hu : u ∈ paryBentPosSet B (paryBentDual B f)
  · simp [hu, hd_iff.mpr hu]
  · cases hs : paryBentSign B (fun α ↦ paryBentDual B f α + B α u) 0 <;>
      [simp [hu]; exact absurd (hd_iff.mp hs) hu]
omit [DecidableEq V] in
private lemma card_bentPosPreimage_of_posSet_card {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_even : Even (Module.finrank (ZMod 3) V))
    {g : V → ZMod 3} (hg_dual : IsPAryDualBent B g) (hg_even : ∀ x : V, g x = g (-x))
    (h0_dpos : (0 : V) ∈ paryBentPosSet B (paryBentDual B g)) {r : ℕ}
    (hm : 1 ≤ Module.finrank (ZMod 3) V / 2) (hmr : Module.finrank (ZMod 3) V / 2 ≤ r)
    (hcard : (paryBentPosSet B g).toFinset.card = 3 ^ r) :
    (bentPosPreimage B g (g 0)).toFinset.card = 3 ^ (r - 1) -
        3 ^ (Module.finrank (ZMod 3) V / 2 - 1) + 3 ^ (Module.finrank (ZMod 3) V / 2) ∧
      ∀ i : ZMod 3, i ≠ g 0 → (bentPosPreimage B g i).toFinset.card =
        3 ^ (r - 1) - 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) := by
  classical
  have hr1 : 1 ≤ r := le_trans hm hmr
  have h3r : 3 ^ r = 3 * 3 ^ (r - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
  have h3m : 3 ^ (Module.finrank (ZMod 3) V / 2) =
      3 * 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hunion : (paryBentPosSet B g).toFinset =
      Finset.univ.biUnion (fun i : ZMod 3 ↦ (bentPosPreimage B g i).toFinset) := by
    ext u; simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_bentPosPreimage_iff]; exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
      (fun i : ZMod 3 ↦ (bentPosPreimage B g i).toFinset) :=
    fun _ _ _ _ hij ↦ Set.disjoint_toFinset.mpr (disjoint_bentPosPreimage B g hij)
  have hsumN : (bentPosPreimage B g 0).toFinset.card + (bentPosPreimage B g 1).toFinset.card +
      (bentPosPreimage B g 2).toFinset.card = 3 * 3 ^ (r - 1) := by
    rw [← h3r, ← hcard, hunion, Finset.card_biUnion hdisj, sum_zmod3]
  have hzeta := sum_charSumInt_mul_pRootOfUnityZMod_pos hB_symm hg_dual.1 hg_even 0
  have hsym (i : ZMod 3) : ∀ x ∈ bentPosPreimage B g i, -x ∈ bentPosPreimage B g i := fun x hx ↦ by
    rw [← Set.mem_neg, neg_bentPosPreimage_eq_of_even (by decide) hg_dual.1 hg_even i]; exact hx
  simp only [charSumInt_zero_eq_card B (hsym _)] at hzeta
  rw [bentPosCharSum_even_eq hB_symm hB_nd hn_even hg_dual hg_even 0] at hzeta
  simp only [h0_dpos, ↓reduceIte, h3m] at hzeta
  obtain ⟨hc0, hcne⟩ := solve_even_ternary_coeffs
    (fun i ↦ ((bentPosPreimage B g i).toFinset.card : ℤ)) (3 ^ (r - 1) : ℕ)
    (3 ^ (Module.finrank (ZMod 3) V / 2 - 1) : ℕ) (g 0) (by exact_mod_cast hsumN)
    (by push_cast at hzeta ⊢; exact hzeta)
  have hle : 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) ≤ 3 ^ (r - 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hmr 1)
  exact ⟨by omega, fun i hi ↦ by have := hcne i hi; omega⟩
omit [DecidableEq V] in
private lemma even_posSubspace_dim_bounds {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_even : Even (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) {W : Submodule (ZMod 3) V}
    (hW_eq : (W : Set V) = paryBentPosSet B f) :
    1 ≤ Module.finrank (ZMod 3) V / 2 ∧ Module.finrank (ZMod 3) V / 2 ≤ Module.finrank (ZMod 3) W ∧
      Module.finrank (ZMod 3) W < Module.finrank (ZMod 3) V ∧ IsBentTypePlus B f ∧
      IsBentTypePlus B (paryBentDual B f) ∧
      (paryBentPosSet B f).toFinset.card = 3 ^ Module.finrank (ZMod 3) W := by
  classical
  have hr_lt := finrank_lt_of_nonWeaklyRegular hnwr hW_eq; have ⟨m, hm⟩ := hn_even
  have hm_pos : 1 ≤ Module.finrank (ZMod 3) V / 2 := by omega
  have h0_pos : (0 : V) ∈ paryBentPosSet B f := by rw [← hW_eq]; exact W.zero_mem
  have hf_plus : IsBentTypePlus B f := ⟨hdual.1, h0_pos⟩
  have hd_plus : IsBentTypePlus B (paryBentDual B f) :=
    ((dual_type_of_even (by decide) hB_symm hB_nd hdual heven).1
      (three_pow_mod_four_of_even hn_even)).mpr hf_plus
  have hS0 := bentPosCharSum_even_eq hB_symm hB_nd hn_even hdual heven 0
  have h0_dpos : (0 : V) ∈ paryBentPosSet B (paryBentDual B f) := hd_plus.2
  simp only [h0_dpos, ↓reduceIte] at hS0
  have hnorm_eq : ‖bentPosCharSum B f 0‖ = (3 ^ (Module.finrank (ZMod 3) V / 2) : ℝ) := by
    rw [hS0, norm_mul, norm_pRootOfUnityZMod, mul_one, Complex.norm_natCast]; norm_cast
  have hcard_pos : (paryBentPosSet B f).toFinset.card = 3 ^ Module.finrank (ZMod 3) W := by
    rw [show (paryBentPosSet B f).toFinset = (W : Set V).toFinset by ext x; simp [← hW_eq],
      Set.toFinset_card]; exact card_eq_pow_finrank (p := 3)
  have hnorm_le : ‖bentPosCharSum B f 0‖ ≤ (3 ^ Module.finrank (ZMod 3) W : ℝ) := by
    rw [bentPosCharSum_def]; exact (norm_sum_le _ _).trans (by simp [hcard_pos])
  rw [hnorm_eq] at hnorm_le
  have hpow_le : 3 ^ (Module.finrank (ZMod 3) V / 2) ≤ 3 ^ Module.finrank (ZMod 3) W := by
    exact_mod_cast hnorm_le
  exact ⟨hm_pos, (Nat.pow_le_pow_iff_right (by decide)).mp hpow_le, hr_lt, hf_plus, hd_plus,
    hcard_pos⟩
/-- Preimage cardinalities $|C_i(f)|$ and $|C_i(f)^\star|$ for even $n$. -/
theorem card_bentPosPreimage_even {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3}
    (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    (∀ i : ZMod 3, (0 : V) ∈ bentPosPreimage B f i ↔ i = f 0) ∧
      (bentPosPreimage B f (f 0)).toFinset.card = 3 ^ (r - 1) - 3 ^ (n / 2 - 1) + 3 ^ (n / 2) ∧
      (∀ i : ZMod 3, i ≠ f 0 →
        (bentPosPreimage B f i).toFinset.card = 3 ^ (r - 1) - 3 ^ (n / 2 - 1)) ∧
      Fintype.card (nonzeroSubset (bentPosPreimage B f (f 0))) =
        3 ^ (r - 1) - 3 ^ (n / 2 - 1) + 3 ^ (n / 2) - 1 ∧
      (∀ i : ZMod 3, i ≠ f 0 →
        Fintype.card (nonzeroSubset (bentPosPreimage B f i)) = 3 ^ (r - 1) - 3 ^ (n / 2 - 1)) := by
  obtain ⟨hm, hmr, _, _, hd_plus, hcard_pos⟩ :=
    even_posSubspace_dim_bounds hB_symm hB_nd hn_even hnwr hdual heven hW_eq
  obtain ⟨hc_j0, hc_ne⟩ := card_bentPosPreimage_of_posSet_card hB_symm hB_nd hn_even hdual heven
    hd_plus.2 hm hmr hcard_pos
  have hf0_dual := (paryBentDual_neg_and_zero_of_even (by decide) hdual.1 rfl heven).2
  have h0_mem (i : ZMod 3) : (0 : V) ∈ bentPosPreimage B f i ↔ i = f 0 := by
    rw [mem_bentPosPreimage_iff, ← hW_eq, hf0_dual]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨W.zero_mem, h.symm⟩⟩
  refine ⟨h0_mem, hc_j0, hc_ne, ?_, fun i hi ↦ ?_⟩
  · rw [fintype_card_nonzeroSubset_of_zero_mem ((h0_mem (f 0)).mpr rfl), hc_j0]
  · rw [fintype_card_nonzeroSubset_of_zero_notMem (mt (h0_mem i).mp hi), hc_ne i hi]
/-- Defining-set size threshold for even $n$: $|C_i(f)^\star| > 3^{r-1} \iff i = f(0)$. -/
theorem card_nonzero_bentPosPreimage_gt_pow_iff_even {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_even : Even (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) (i : ZMod 3) :
    3 ^ (Module.finrank (ZMod 3) W - 1) <
        Fintype.card (nonzeroSubset (bentPosPreimage B f i)) ↔ i = f 0 := by
  obtain ⟨hm, hmr, _, _, _, _⟩ :=
    even_posSubspace_dim_bounds hB_symm hB_nd hn_even hnwr hdual heven hW_eq
  obtain ⟨_, _, _, hcard0, hcard_ne⟩ :=
    card_bentPosPreimage_even hB_symm hB_nd hn_even hnwr hdual heven W hW_eq
  have : 1 ≤ 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) := Nat.one_le_pow _ _ (by decide)
  have : 3 ^ (Module.finrank (ZMod 3) V / 2) = 3 * 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have : 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) ≤ 3 ^ (Module.finrank (ZMod 3) W - 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hmr 1)
  by_cases hi : i = f 0
  · subst hi; rw [hcard0]; exact iff_of_true (by omega) rfl
  · rw [hcard_ne i hi]; exact iff_of_false (by omega) hi
omit [DecidableEq V] in
/-- Evaluation kernel and dimension of $\mathcal{C}_{C_{f(0)}(f)}$ for even $n$. -/
theorem ker_and_finrank_posEvenCode {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3}
    (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) :
    LinearMap.ker (genericEvalMap B (bentPosPreimage B f (f 0))) = B.orthogonal W ∧
      Module.finrank (ZMod 3) (genericEvalCode B (bentPosPreimage B f (f 0))) =
        Module.finrank (ZMod 3) W := by
  classical
  obtain ⟨hm, hmr, _, _, _, _⟩ :=
    even_posSubspace_dim_bounds hB_symm hB_nd hn_even hnwr hdual heven hW_eq
  have hr1 : 1 ≤ Module.finrank (ZMod 3) W := le_trans hm hmr
  have hSW : bentPosPreimage B f (f 0) ⊆ (W : Set V) := fun _ hx ↦ hW_eq.symm ▸ hx.1
  have hgt : Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) W - 1) <
      Fintype.card (nonzeroSubset (bentPosPreimage B f (f 0))) := by
    rw [ZMod.card]; exact (card_nonzero_bentPosPreimage_gt_pow_iff_even hB_symm hB_nd hn_even hnwr
      hdual heven W hW_eq (f 0)).mpr rfl
  exact ⟨ker_genericEvalMap_eq_orthogonal_of_subset hSW hr1 hB_symm.isRefl hgt,
    finrank_genericEvalCode_eq_of_subset hSW hr1 hB_symm.isRefl hB_nd hgt⟩
/-- **Even-dimension three-weight ternary code on $B_+(f)$**: $\mathcal{C}_{C_{f(0)}(f)}$ is a
$[3^{r-1} - 3^{n/2 - 1} + 3^{n/2} - 1,\, r,\, 2 \cdot 3^{r-2}]_3$ three-weight ternary code. -/
theorem posSubspaceCode_even_threeWeight {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3}
    (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) (hW_nd : IsNonDegenerateSubspace B W)
    (hr : Module.finrank (ZMod 3) V / 2 + 1 ≤ Module.finrank (ZMod 3) W) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    let S := bentPosPreimage B f (f 0); let C := genericEvalCode B S
    let w₁ := 2 * 3 ^ (r - 2); let w₂ := 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 1))
    let w₃ := 2 * (3 ^ (r - 2) - 3 ^ (n / 2 - 2) + 3 ^ (n / 2 - 1))
    Fintype.card (nonzeroSubset S) = 3 ^ (r - 1) - 3 ^ (n / 2 - 1) + 3 ^ (n / 2) - 1 ∧
      LinearMap.ker (genericEvalMap B S) = B.orthogonal W ∧ Module.finrank (ZMod 3) C = r ∧
      (∀ u : V, (hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W) ∧
        (u ∉ B.orthogonal W →
          (u ∈ paryBentPosSet B (paryBentDual B f) → f u = f 0 →
            hammingNorm (genericEvalMap B S u) = w₁) ∧
          (u ∈ paryBentPosSet B (paryBentDual B f) → f u ≠ f 0 →
            hammingNorm (genericEvalMap B S u) = w₂) ∧
          (u ∈ paryBentNegSet B (paryBentDual B f) → hammingNorm (genericEvalMap B S u) = w₃))) ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1
        else if w = w₁ then 3 ^ (2 * r - n - 1) - 3 ^ (r - n / 2 - 1) + 3 ^ (r - n / 2) - 1
        else if w = w₂ then 2 * 3 ^ (2 * r - n - 1) - 2 * 3 ^ (r - n / 2 - 1)
        else if w = w₃ then 3 ^ r - 3 ^ (2 * r - n) else 0) ∧
      IsTWeightCode C 3 ∧ Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = w₁ := by
  classical
  let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
  have hn_def : Module.finrank (ZMod 3) V = n := rfl
  have hr_def : Module.finrank (ZMod 3) W = r := rfl
  let j₀ := f 0; let S := bentPosPreimage B f j₀; let C := genericEvalCode B S
  let w₁ := 2 * 3 ^ (r - 2); let w₂ := 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 1))
  let w₃ := 2 * (3 ^ (r - 2) - 3 ^ (n / 2 - 2) + 3 ^ (n / 2 - 1))
  obtain ⟨hm_ge1, hmr_le, hr_lt, hf_plus, hd_plus, _⟩ :=
    even_posSubspace_dim_bounds hB_symm hB_nd hn_even hnwr hdual heven hW_eq
  obtain ⟨_, hcard_S, _, hlen_S, _⟩ :=
    card_bentPosPreimage_even hB_symm hB_nd hn_even hnwr hdual heven W hW_eq
  obtain ⟨hker, hdim⟩ := ker_and_finrank_posEvenCode hB_symm hB_nd hn_even hnwr hdual heven W hW_eq
  have hr_n : n / 2 + 1 ≤ r := hr; rw [hn_def, hr_def] at hr_lt hcard_S
  have ⟨m, hm_eq⟩ := hn_even; rw [hn_def] at hm_eq
  have hS_sym : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    rw [← Set.mem_neg, neg_bentPosPreimage_eq_of_even (by decide) hdual.1 heven j₀]; exact hx
  have h3r1 : 3 ^ (r - 1) = 3 * 3 ^ (r - 2) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
  have h3m0 : 3 ^ (n / 2) = 3 * 3 ^ (n / 2 - 1) := by
    conv_lhs => rw [show n / 2 = (n / 2 - 1) + 1 by omega, pow_succ']
  have h3m1 : 3 ^ (n / 2 - 1) = 3 * 3 ^ (n / 2 - 2) := by
    conv_lhs => rw [show n / 2 - 1 = (n / 2 - 2) + 1 by omega, pow_succ']
  have hpow_lt1 : 3 ^ (n / 2 - 1) < 3 ^ (r - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow_lt2 : 3 ^ (n / 2 - 2) < 3 ^ (r - 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hwt_pos_Neg_iff (u : V) :
      u ∈ paryBentNegSet B (paryBentDual B f) ↔ u ∉ paryBentPosSet B (paryBentDual B f) := by
    rw [mem_paryBentNegSet_iff, mem_paryBentPosSet_iff]
    cases paryBentSign B (paryBentDual B f) u <;> simp
  have hw_ord : 0 < w₁ ∧ w₁ < w₃ ∧ w₃ < w₂ := by
    have : 0 < 3 ^ (r - 2) := Nat.pow_pos (by decide)
    have : 0 < 3 ^ (n / 2 - 2) := Nat.pow_pos (by decide); dsimp only [w₁, w₂, w₃]; omega
  have hwt_ne (u : V) (hu_ort : u ∉ B.orthogonal W) :
      (u ∈ paryBentPosSet B (paryBentDual B f) → f u = j₀ →
        hammingNorm (genericEvalMap B S u) = w₁) ∧
      (u ∈ paryBentPosSet B (paryBentDual B f) → f u ≠ j₀ →
        hammingNorm (genericEvalMap B S u) = w₂) ∧
      (u ∈ paryBentNegSet B (paryBentDual B f) → hammingNorm (genericEvalMap B S u) = w₃) := by
    have h3wt := three_mul_hammingNorm_genericEvalMap_eq B hS_sym u
    change (3 : ℤ) * (hammingNorm (genericEvalMap B S u) : ℤ) =
      2 * ((bentPosPreimage B f (f 0)).toFinset.card : ℤ) - 2 * charSumInt B S u at h3wt
    rw [hcard_S] at h3wt
    have hsum0 := sum_charSumInt_bentPosPreimage_eq hB_symm.isRefl hdual.1 heven W hW_eq u
    simp only [hu_ort, ↓reduceIte] at hsum0
    have hzeta := sum_charSumInt_mul_pRootOfUnityZMod_pos hB_symm hdual.1 heven u
    rw [bentPosCharSum_even_eq hB_symm hB_nd hn_even hdual heven u, hn_def] at hzeta
    have hpos_chi (hu_pos : u ∈ paryBentPosSet B (paryBentDual B f)) :
        charSumInt B (bentPosPreimage B f (f u)) u = 2 * (3 ^ (n / 2 - 1) : ℕ) ∧
          ∀ i : ZMod 3, i ≠ f u →
            charSumInt B (bentPosPreimage B f i) u = -(3 ^ (n / 2 - 1) : ℕ) := by
      have hz := hzeta; simp only [hu_pos, ↓reduceIte, h3m0] at hz
      obtain ⟨h1, h2⟩ := solve_even_ternary_coeffs
        (fun i ↦ charSumInt B (bentPosPreimage B f i) u) 0 (3 ^ (n / 2 - 1) : ℕ) (f u)
        (by simpa using hsum0) (by push_cast at hz ⊢; exact hz)
      exact ⟨by simpa using h1, fun i hi ↦ by simpa using h2 i hi⟩
    refine ⟨fun hu_p hfu ↦ ?_, fun hu_p hfu ↦ ?_, fun hu_n ↦ ?_⟩
    · dsimp only [w₁]; have hχ := (hpos_chi hu_p).1; rw [hfu] at hχ
      rw [show charSumInt B S u = 2 * ((3 ^ (n / 2 - 1) : ℕ) : ℤ) from hχ] at h3wt; omega
    · dsimp only [w₂]; have hχ := (hpos_chi hu_p).2 j₀ hfu.symm
      rw [show charSumInt B S u = -((3 ^ (n / 2 - 1) : ℕ) : ℤ) from hχ] at h3wt; omega
    · simp only [(hwt_pos_Neg_iff u).mp hu_n, ↓reduceIte] at hzeta; dsimp only [w₃]
      have hconst := eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero
        (fun i ↦ charSumInt B (bentPosPreimage B f i) u) hzeta
      have h1 := hconst 1; have h2 := hconst 2; have hj := hconst j₀
      rw [show charSumInt B S u = 0 by change charSumInt B S u = _ at hj; omega] at h3wt; omega
  have hwt_zero (u : V) : hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W := by
    refine ⟨fun hz ↦ by_contra fun ho ↦ ?_, fun ho ↦ ?_⟩
    · obtain ⟨b1, b2, b3⟩ := hwt_ne u ho
      have hpos : 0 < hammingNorm (genericEvalMap B S u) := by
        by_cases hp : u ∈ paryBentPosSet B (paryBentDual B f)
        · by_cases hf0 : f u = j₀
          · rw [b1 hp hf0]; exact hw_ord.1
          · rw [b2 hp hf0]; exact hw_ord.1.trans (hw_ord.2.1.trans hw_ord.2.2)
        · rw [b3 ((hwt_pos_Neg_iff u).mpr hp)]; exact hw_ord.1.trans hw_ord.2.1
      exact hpos.ne' hz
    · rw [LinearMap.mem_ker.mp (hker ▸ ho), hammingNorm_zero]
  have hddual_eq (u : V) : paryBentDual B (paryBentDual B f) u = f u := by
    simpa [← heven u] using paryBentDual_involutive (by decide) hB_symm hB_nd hdual (-u)
  have hd_dualBent : IsPAryDualBent B (paryBentDual B f) :=
    ⟨hdual.2, (funext hddual_eq : paryBentDual B (paryBentDual B f) = f).symm ▸ hdual.1⟩
  obtain ⟨hdual_even, hdual_0⟩ := paryBentDual_neg_and_zero_of_even (by decide) hdual.1 rfl heven
  have hd_pos_card := ((card_dual_posSet_or_negSet_of_nondegenerate (by decide) hB_symm hB_nd hdual
    heven).1 W hW_eq hW_nd).1 (three_pow_mod_four_of_even hn_even)
  have h0_ddpos : (0 : V) ∈ paryBentPosSet B (paryBentDual B (paryBentDual B f)) := by
    rw [show paryBentDual B (paryBentDual B f) = f from funext hddual_eq]; exact hf_plus.2
  obtain ⟨hd_card_j0, hd_card_ne⟩ := card_bentPosPreimage_of_posSet_card hB_symm hB_nd hn_even
    hd_dualBent hdual_even h0_ddpos hm_ge1 hmr_le hd_pos_card
  rw [hr_def] at hd_pos_card; rw [hdual_0, hn_def, hr_def] at hd_card_j0 hd_card_ne
  obtain ⟨_, _, hcos_pos, _, hconst_pos, _⟩ :=
    (dual_posSet_negSet_coset_decomp (by decide) hB_symm hB_nd hdual heven).1 W hW_eq hW_nd
  have h0_I0 : (0 : V) ∈ paryBentPosSet B f ∩ paryBentPosSet B (paryBentDual B f) :=
    ⟨hf_plus.2, hd_plus.2⟩
  have hort_sub (v : V) (hv : v ∈ B.orthogonal W) :
      v ∈ paryBentPosSet B (paryBentDual B f) ∧ f v = j₀ :=
    ⟨hcos_pos ▸ Set.mem_biUnion h0_I0 ⟨v, hv, (zero_add v).symm⟩,
     by simpa using hconst_pos (three_pow_mod_four_of_even hn_even) 0 h0_I0 v hv⟩
  have hker_card : Fintype.card (LinearMap.ker (genericEvalMap B S)) = 3 ^ (n - r) := by
    rw [hker, card_eq_pow_finrank (p := 3), LinearMap.BilinForm.finrank_orthogonal hB_nd W,
      hn_def, hr_def]
  have hort_card : (B.orthogonal W : Set V).toFinset.card = 3 ^ (n - r) := by
    rw [Set.toFinset_card]; change Fintype.card (B.orthogonal W) = 3 ^ (n - r); rwa [← hker]
  let U₀ := (B.orthogonal W : Set V).toFinset
  let U₁ := (bentPosPreimage B (paryBentDual B f) j₀).toFinset \ U₀
  let U₂ := (bentPosPreimage B (paryBentDual B f) (j₀ + 1)).toFinset ∪
    (bentPosPreimage B (paryBentDual B f) (j₀ + 2)).toFinset
  let U₃ := (paryBentNegSet B (paryBentDual B f)).toFinset
  have hcov (u : V) : u ∈ U₀ ∨ u ∈ U₁ ∨ u ∈ U₂ ∨ u ∈ U₃ := by
    by_cases ho : u ∈ B.orthogonal W
    · exact Or.inl (Set.mem_toFinset.mpr ho)
    · by_cases hup : u ∈ paryBentPosSet B (paryBentDual B f)
      · by_cases hfu : f u = j₀
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr
            ⟨Set.mem_toFinset.mpr ⟨hup, (hddual_eq u).trans hfu⟩, by simpa [U₀] using ho⟩))
        · refine Or.inr (Or.inr (Or.inl ?_))
          rcases (zmod3_ne_iff_or (f u) j₀).mp hfu with h1 | h2
          · exact Finset.mem_union_left _ (Set.mem_toFinset.mpr ⟨hup, (hddual_eq u).trans h1⟩)
          · exact Finset.mem_union_right _ (Set.mem_toFinset.mpr ⟨hup, (hddual_eq u).trans h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Set.mem_toFinset.mpr ((hwt_pos_Neg_iff u).mpr hup))))
  have hU₁_card : U₁.card = (3 ^ (r - 1) - 3 ^ (n / 2 - 1) + 3 ^ (n / 2)) - 3 ^ (n - r) := by
    have hsub : U₀ ⊆ (bentPosPreimage B (paryBentDual B f) j₀).toFinset := fun v hv ↦ by
      rw [Set.mem_toFinset] at hv ⊢; rw [mem_bentPosPreimage_iff, hddual_eq v]; exact hort_sub v hv
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hd_card_j0, hort_card]
  obtain ⟨h1_ne, h2_ne, h12_ne⟩ := zmod3_shifts_ne j₀
  have hU₂_card : U₂.card = 2 * (3 ^ (r - 1) - 3 ^ (n / 2 - 1)) := by
    rw [Finset.card_union_of_disjoint
      (Set.disjoint_toFinset.mpr (disjoint_bentPosPreimage B _ h12_ne)),
      hd_card_ne (j₀ + 1) h1_ne, hd_card_ne (j₀ + 2) h2_ne, ← two_mul]
  have hU₃_card : U₃.card = 3 ^ n - 3 ^ r := by
    have hu_pn : (paryBentPosSet B (paryBentDual B f)).toFinset ∪
        (paryBentNegSet B (paryBentDual B f)).toFinset = Finset.univ := by
      ext u; simp [Set.mem_toFinset]
    have htot := Finset.card_union_of_disjoint
      (Set.disjoint_toFinset.mpr (disjoint_paryBentPosSet_negSet B (paryBentDual B f)))
    rw [hu_pn, Finset.card_univ, card_eq_pow_finrank (p := 3), hn_def, hd_pos_card] at htot
    dsimp only [U₃]; omega
  have hw_dist (w : ℕ) : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
      if w = 0 then 1
      else if w = w₁ then 3 ^ (2 * r - n - 1) - 3 ^ (r - n / 2 - 1) + 3 ^ (r - n / 2) - 1
      else if w = w₂ then 2 * 3 ^ (2 * r - n - 1) - 2 * 3 ^ (r - n / 2 - 1)
      else if w = w₃ then 3 ^ r - 3 ^ (2 * r - n) else 0 := by
    rw [weightDistribution_genericEvalCode_eq_div B S w, hker_card,
      card_fiber_four_classes (fun u ↦ hammingNorm (genericEvalMap B S u)) U₀ U₁ U₂ U₃ hw_ord hcov
        (fun u hu ↦ (hwt_zero u).mpr (Set.mem_toFinset.mp hu))
        (fun u hu ↦ by
          obtain ⟨hm, hno⟩ := Finset.mem_sdiff.mp hu; obtain ⟨hup, hfu⟩ := Set.mem_toFinset.mp hm
          exact (hwt_ne u (by simpa [U₀] using hno)).1 hup ((hddual_eq u).symm.trans hfu))
        (fun u hu ↦ by
          rcases Finset.mem_union.mp hu with hm1 | hm2
          · obtain ⟨hup, hfu⟩ := Set.mem_toFinset.mp hm1
            have hne : f u ≠ j₀ := ((hddual_eq u).symm.trans hfu).symm ▸ h1_ne
            exact (hwt_ne u (fun ho ↦ hne (hort_sub u ho).2)).2.1 hup hne
          · obtain ⟨hup, hfu⟩ := Set.mem_toFinset.mp hm2
            have hne : f u ≠ j₀ := ((hddual_eq u).symm.trans hfu).symm ▸ h2_ne
            exact (hwt_ne u (fun ho ↦ hne (hort_sub u ho).2)).2.1 hup hne)
        (fun u hu ↦ (hwt_ne u (fun ho ↦ ((hwt_pos_Neg_iff u).mp (Set.mem_toFinset.mp hu))
          (hort_sub u ho).1)).2.2 (Set.mem_toFinset.mp hu)) w,
      hort_card, hU₁_card, hU₂_card, hU₃_card]
    have hknr_pos : 0 < 3 ^ (n - r) := Nat.pow_pos (by decide)
    have hm1 : (3 ^ (r - 1) - 3 ^ (n / 2 - 1) + 3 ^ (n / 2)) - 3 ^ (n - r) =
        (3 ^ (2 * r - n - 1) - 3 ^ (r - n / 2 - 1) + 3 ^ (r - n / 2) - 1) * 3 ^ (n - r) := by
      rw [Nat.sub_mul, Nat.add_mul, Nat.sub_mul, one_mul, pow_three_mul_eq (c := r - 1) (by omega),
        pow_three_mul_eq (c := n / 2 - 1) (by omega), pow_three_mul_eq (c := n / 2) (by omega)]
    have hm2 : 2 * (3 ^ (r - 1) - 3 ^ (n / 2 - 1)) =
        (2 * 3 ^ (2 * r - n - 1) - 2 * 3 ^ (r - n / 2 - 1)) * 3 ^ (n - r) := by
      rw [Nat.sub_mul, mul_assoc, mul_assoc, Nat.mul_sub_left_distrib,
        pow_three_mul_eq (c := r - 1) (by omega), pow_three_mul_eq (c := n / 2 - 1) (by omega)]
    have hm3 : 3 ^ n - 3 ^ r = (3 ^ r - 3 ^ (2 * r - n)) * 3 ^ (n - r) := by
      rw [Nat.sub_mul, pow_three_mul_eq (c := n) (by omega), pow_three_mul_eq (c := r) (by omega)]
    split_ifs <;> [exact Nat.div_self hknr_pos; rw [hm1, Nat.mul_div_cancel _ hknr_pos];
      rw [hm2, Nat.mul_div_cancel _ hknr_pos]; rw [hm3, Nat.mul_div_cancel _ hknr_pos];
      exact Nat.zero_div _]
  obtain ⟨htwt, hmin⟩ := isTWeightCode_three_and_minDist_of_weightDistribution C
    hw_ord.1 hw_ord.2.1 hw_ord.2.2
    (by rw [hw_dist w₁]; simp only [hw_ord.1.ne', ↓reduceIte]
        have : 3 ^ (r - n / 2 - 1) < 3 ^ (r - n / 2) := Nat.pow_lt_pow_right (by decide) (by omega)
        have : 1 ≤ 3 ^ (2 * r - n - 1) := Nat.one_le_pow _ _ (by decide); omega)
    (by rw [hw_dist w₃]
        simp only [(hw_ord.1.trans hw_ord.2.1).ne', hw_ord.2.1.ne', hw_ord.2.2.ne, ↓reduceIte]
        have : 3 ^ (2 * r - n) < 3 ^ r := Nat.pow_lt_pow_right (by decide) (by omega); omega)
    (by rw [hw_dist w₂]; simp only [(hw_ord.1.trans (hw_ord.2.1.trans hw_ord.2.2)).ne',
          (hw_ord.2.1.trans hw_ord.2.2).ne', ↓reduceIte]
        have : 3 ^ (r - n / 2 - 1) < 3 ^ (2 * r - n - 1) :=
          Nat.pow_lt_pow_right (by decide) (by omega); omega)
    (fun w hw0' h1' h3' h2' ↦ by rw [hw_dist w]; simp [hw0', h1', h2', h3'])
  exact ⟨hlen_S, hker, hdim, fun u ↦ ⟨hwt_zero u, hwt_ne u⟩, hw_dist, htwt, hmin⟩
end EvenPosSubspaceCodes
end Papers.arxiv_2201_07113
