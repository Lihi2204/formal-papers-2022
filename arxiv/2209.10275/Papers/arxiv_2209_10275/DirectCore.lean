module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MethodOfTypes
public import Papers.arxiv_2209_10275.Converse

/-!
# WAK Network Non-Asymptotic Type-Covering and Random-Binning Direct Bound

Formalization of the non-asymptotic type-covering and random-binning achievability bound
(Section V-A, Eq. (38), `main.tex:796–801`) and continuity of the strong converse objective.

## Main declarations

- `Papers.arxiv_2209_10275.exists_wakCode_typeCovering_bound`: non-asymptotic random-binning
  and type-covering achievability bound (Eq. (38), `main.tex:796–801`).
- `Papers.arxiv_2209_10275.tendsto_wakStrongConverseObj_of_pointwise`: pointwise continuity of
  the strong converse objective functional `wakStrongConverseObj`.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Section V-A, Eq. (38),
  `main.tex:796–801`): `exists_wakCode_typeCovering_bound`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

/-! ### Combinatorial sorting, random-binning collision, and type-projection helpers -/

section DirectHelpers

/-- Selecting the `K` largest weights out of `L` captures at least `K / L` of the
total weight (Eq. (33), `main.tex:753`). -/
lemma descending_top_sum_ge {L K : ℕ} (hKL : K ≤ L) (w : Fin L → ℝ) :
    ∃ I : Finset (Fin L), I.card = K ∧
      (K : ℝ) * (∑ i : Fin L, w i) ≤ (L : ℝ) * (∑ i ∈ I, w i) := by
  let S : Finset (Finset (Fin L)) := Finset.univ.powersetCard K
  have hS_ne : S.Nonempty := by
    have hle : K ≤ (Finset.univ : Finset (Fin L)).card := by simpa using hKL
    obtain ⟨I, _, hIc⟩ := Finset.exists_subset_card_eq hle
    exact ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIc⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image S (fun T ↦ ∑ i ∈ T, w i) hS_ne
  have hI_card : I.card = K := (Finset.mem_powersetCard.mp hI_mem).2
  refine ⟨I, hI_card, ?_⟩
  have hswap : ∀ i ∈ I, ∀ j ∉ I, w j ≤ w i := by
    intro i hi j hj
    let I' := insert j (I.erase i)
    have hj_not : j ∉ I.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
    have hI'_card : I'.card = K := by
      dsimp only [I']
      rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi, hI_card]
      have hpos : 0 < K := by
        rw [← hI_card]
        exact Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have hI'_mem : I' ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I', hI'_card⟩
    have hle := hI_max I' hI'_mem
    have hsum1 : ∑ a ∈ I', w a = w j + ∑ a ∈ I.erase i, w a := by
      dsimp only [I']
      exact Finset.sum_insert hj_not
    have hsum2 : ∑ a ∈ I, w a = w i + ∑ a ∈ I.erase i, w a :=
      (Finset.add_sum_erase I w hi).symm
    linarith
  have hcross : (K : ℝ) * ∑ j ∈ Finset.univ \ I, w j ≤
      ((L - K : ℕ) : ℝ) * ∑ i ∈ I, w i := by
    have h1 : (K : ℝ) * ∑ j ∈ Finset.univ \ I, w j =
        ∑ i ∈ I, ∑ j ∈ Finset.univ \ I, w j := by
      rw [Finset.sum_const, hI_card, nsmul_eq_mul]
    have h2 : ((L - K : ℕ) : ℝ) * ∑ i ∈ I, w i =
        ∑ i ∈ I, ∑ j ∈ Finset.univ \ I, w i := by
      have hsc : (Finset.univ \ I).card = L - K := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        simp [hI_card]
      rw [Finset.sum_comm, Finset.sum_const, hsc, nsmul_eq_mul]
    rw [h1, h2]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    exact hswap i hi j (Finset.mem_sdiff.mp hj).2
  have hsplit : ∑ i : Fin L, w i = (∑ i ∈ I, w i) + ∑ j ∈ Finset.univ \ I, w j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I) (f := w), add_comm]
  have hLK : ((L - K : ℕ) : ℝ) = (L : ℝ) - (K : ℝ) := by
    rw [Nat.cast_sub hKL]
  rw [hLK] at hcross
  calc
    (K : ℝ) * ∑ i : Fin L, w i
      = (K : ℝ) * ∑ i ∈ I, w i + (K : ℝ) * ∑ j ∈ Finset.univ \ I, w j := by
          rw [hsplit, mul_add]
    _ ≤ (K : ℝ) * ∑ i ∈ I, w i + ((L : ℝ) - (K : ℝ)) * ∑ i ∈ I, w i := by gcongr
    _ = (L : ℝ) * ∑ i ∈ I, w i := by ring

/-- Average random-binning success fraction: over all `F : α → Fin M₁`, the fraction of bin
assignments with no collision against `x` inside `S` is at least `1 - |(S.erase x)| / M₁`. -/
private lemma random_binning_collision_avg {α : Type*} [Fintype α] [DecidableEq α]
    {M₁ : ℕ} (hM₁ : 1 ≤ M₁) (S : Finset α) (x : α) :
    (1 - ((S.erase x).card : ℝ) / (M₁ : ℝ)) * (Fintype.card (α → Fin M₁) : ℝ) ≤
      ((Finset.univ.filter fun F : α → Fin M₁ ↦
        ∀ x' ∈ S, x' ≠ x → F x' ≠ F x).card : ℝ) := by
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsingle : ∀ x' : α, x' ≠ x →
      (M₁ : ℝ) * ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) =
        (Fintype.card (α → Fin M₁) : ℝ) := by
    intro x' hxx'
    let φ : {F : α → Fin M₁ // F x' = F x} ≃ ({z : α // z ≠ x'} → Fin M₁) :=
      { toFun := fun F z ↦ F.1 z.1
        invFun := fun g ↦ ⟨fun z ↦ if h : z = x' then g ⟨x, hxx'.symm⟩ else g ⟨z, h⟩,
          by simp⟩
        left_inv := fun F ↦ Subtype.ext <| funext fun z ↦ by
          by_cases hz : z = x' <;> simp [hz, F.2]
        right_inv := fun g ↦ funext fun ⟨z, hz⟩ ↦ by simp [hz] }
    have hcard_eq : (Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card =
        Fintype.card ({z : α // z ≠ x'} → Fin M₁) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr φ
    have hcard_mul : M₁ * Fintype.card ({z : α // z ≠ x'} → Fin M₁) =
        Fintype.card (α → Fin M₁) := by
      have hsub : Fintype.card {z : α // z ≠ x'} = Fintype.card α - 1 := by
        rw [Fintype.card_subtype_compl (fun z : α ↦ z = x'), Fintype.card_subtype_eq]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hsub]
      have hpos_a : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
      rw [← pow_succ', Nat.sub_add_cancel hpos_a]
    exact_mod_cast (by rw [hcard_eq]; exact hcard_mul)
  let Bad := Finset.univ.filter fun F : α → Fin M₁ ↦ ¬ ∀ x' ∈ S, x' ≠ x → F x' ≠ F x
  have hbad_sub : Bad ⊆ (S.erase x).biUnion fun x' ↦
      Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x := by
    intro F hF
    have hnot := (Finset.mem_filter.mp hF).2
    push Not at hnot
    obtain ⟨x', hx'S, hx'ne, heq⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨x', Finset.mem_erase.mpr ⟨hx'ne, hx'S⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ F, heq⟩⟩
  have hbad_card : (M₁ : ℝ) * (Bad.card : ℝ) ≤
      ((S.erase x).card : ℝ) * (Fintype.card (α → Fin M₁) : ℝ) := by
    have h1 : (Bad.card : ℝ) ≤
        ∑ x' ∈ S.erase x, ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    calc
      (M₁ : ℝ) * (Bad.card : ℝ)
        ≤ (M₁ : ℝ) * ∑ x' ∈ S.erase x,
            ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) :=
            mul_le_mul_of_nonneg_left h1 hM₁_pos.le
      _ = ∑ x' ∈ S.erase x,
            (M₁ : ℝ) * ((Finset.univ.filter fun F : α → Fin M₁ ↦ F x' = F x).card : ℝ) :=
            Finset.mul_sum _ _ _
      _ = ∑ _ ∈ S.erase x, (Fintype.card (α → Fin M₁) : ℝ) :=
            Finset.sum_congr rfl fun x' hx' ↦ hsingle x' (Finset.mem_erase.mp hx').1
      _ = ((S.erase x).card : ℝ) * (Fintype.card (α → Fin M₁) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcomp : ((Finset.univ.filter fun F : α → Fin M₁ ↦
      ∀ x' ∈ S, x' ≠ x → F x' ≠ F x).card : ℝ) =
      (Fintype.card (α → Fin M₁) : ℝ) - (Bad.card : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (α → Fin M₁)))
      (p := fun F ↦ ∀ x' ∈ S, x' ≠ x → F x' ≠ F x)
    have hcast : ((Finset.univ.filter fun F : α → Fin M₁ ↦
        ∀ x' ∈ S, x' ≠ x → F x' ≠ F x).card : ℝ) + (Bad.card : ℝ) =
        (Fintype.card (α → Fin M₁) : ℝ) := by
      exact_mod_cast hsum
    linarith
  rw [hcomp]
  have hbad_div : (Bad.card : ℝ) ≤
      (((S.erase x).card : ℝ) / (M₁ : ℝ)) * (Fintype.card (α → Fin M₁) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hM₁_pos, mul_comm]
    exact hbad_card
  linarith

/-- Repacking triple `n`-type membership between `(U × X × Y)` and `(X × (U × Y))`. -/
lemma typeClassFinset_repack_uxy {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq U] [DecidableEq X] [DecidableEq Y] {n : ℕ} (PUXY : PMF (U × X × Y))
    (u : Fin n → U) (x : Fin n → X) (y : Fin n → Y) :
    (fun j ↦ (x j, (u j, y j))) ∈ typeClassFinset n (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))) ↔
      (fun j ↦ (u j, x j, y j)) ∈ typeClassFinset n PUXY := by
  rw [mem_typeClassFinset_iff, mem_typeClassFinset_iff]
  let e : (U × X × Y) ≃ (X × (U × Y)) :=
    { toFun := fun w ↦ (w.2.1, (w.1, w.2.2))
      invFun := fun z ↦ (z.2.1, z.1, z.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hpmf : ∀ w : U × X × Y,
      ((PUXY.map fun z ↦ (z.2.1, (z.1, z.2.2))) (e w)).toReal = (PUXY w).toReal := fun w ↦ by
    congr 1
    rw [PMF.map_apply, tsum_eq_single w]
    · simp [e]
    · intro w' hw'
      have hne : e w ≠ (w'.2.1, (w'.1, w'.2.2)) := fun h ↦ hw' (e.injective h).symm
      simp [hne]
  have hcnt : ∀ w : U × X × Y,
      (Finset.univ.filter fun j : Fin n ↦ (x j, (u j, y j)) = e w).card =
      (Finset.univ.filter fun j : Fin n ↦ (u j, x j, y j) = w).card := fun w ↦ by
    congr 1; ext j; simp [e, Prod.ext_iff, and_left_comm]
  refine ⟨fun h w ↦ ?_, fun h z ↦ ?_⟩
  · have h1 := h (e w); rwa [hcnt w, hpmf w] at h1
  · have h1 := h (e.symm z); rw [← hcnt (e.symm z), ← hpmf (e.symm z), e.apply_symm_apply] at h1
    exact h1

private lemma typeClassFinset_proj_xu {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq U] [DecidableEq X] [DecidableEq Y] {n : ℕ} (PUXY : PMF (U × X × Y))
    {u : Fin n → U} {x : Fin n → X} {y : Fin n → Y}
    (h : (fun j ↦ (u j, x j, y j)) ∈ typeClassFinset n PUXY) :
    (fun j ↦ (x j, u j)) ∈ typeClassFinset n (PUXY.map fun w ↦ (w.2.1, w.1)) := by
  rw [mem_typeClassFinset_iff] at h ⊢
  rintro ⟨x₀, u₀⟩
  have hpmf : (PUXY.map (fun w ↦ (w.2.1, w.1)) (x₀, u₀)).toReal =
      ∑ y' : Y, (PUXY (u₀, x₀, y')).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs <;> [exact PUXY.apply_ne_top _; exact ENNReal.zero_ne_top])]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u₀]
    · rw [Finset.sum_eq_single x₀]
      · refine Finset.sum_congr rfl fun y' _ ↦ ?_; simp
      · intro x' _ hx'; simp [Prod.ext_iff, hx'.symm]
      · intro h0; exact absurd (Finset.mem_univ x₀) h0
    · intro u' _ hu'; simp [Prod.ext_iff, hu'.symm]
    · intro h0; exact absurd (Finset.mem_univ u₀) h0
  rw [hpmf, Finset.mul_sum]
  simp_rw [← h]
  norm_cast
  have hpart : (Finset.univ.filter fun j : Fin n ↦ (x j, u j) = (x₀, u₀)) =
      Finset.univ.biUnion fun y' : Y ↦
        Finset.univ.filter fun j : Fin n ↦ (u j, x j, y j) = (u₀, x₀, y') := by
    ext j; simp [Prod.ext_iff, and_comm]
  rw [hpart, Finset.card_biUnion]
  intro y₁ _ y₂ _ hne
  exact Finset.disjoint_left.mpr fun j h1 h2 ↦
    hne (congrArg (fun w : U × X × Y ↦ w.2.2)
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

/-- Projecting a joint `(U, X, Y)` `n`-type sequence onto `(X, Y)` lies in the `(X, Y)` marginal
type class. -/
lemma typeClassFinset_proj_xy {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq U] [DecidableEq X] [DecidableEq Y] {n : ℕ} (PUXY : PMF (U × X × Y))
    {u : Fin n → U} {x : Fin n → X} {y : Fin n → Y}
    (h : (fun j ↦ (u j, x j, y j)) ∈ typeClassFinset n PUXY) :
    (fun j ↦ (x j, y j)) ∈ typeClassFinset n (PUXY.map Prod.snd) := by
  rw [mem_typeClassFinset_iff] at h ⊢
  rintro ⟨x₀, y₀⟩
  have hpmf : (PUXY.map Prod.snd (x₀, y₀)).toReal = ∑ u' : U, (PUXY (u', x₀, y₀)).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs <;> [exact PUXY.apply_ne_top _; exact ENNReal.zero_ne_top])]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single y₀]
      · simp
      · intro y' _ hy'; simp [Prod.ext_iff, hy'.symm]
      · intro h0; exact absurd (Finset.mem_univ y₀) h0
    · intro x' _ hx'; simp [Prod.ext_iff, hx'.symm]
    · intro h0; exact absurd (Finset.mem_univ x₀) h0
  rw [hpmf, Finset.mul_sum]
  simp_rw [← h]
  norm_cast
  have hpart : (Finset.univ.filter fun j : Fin n ↦ (x j, y j) = (x₀, y₀)) =
      Finset.univ.biUnion fun u' : U ↦
        Finset.univ.filter fun j : Fin n ↦ (u j, x j, y j) = (u', x₀, y₀) := by
    ext j; simp [Prod.ext_iff]
  rw [hpart, Finset.card_biUnion]
  intro u₁ _ u₂ _ hne
  exact Finset.disjoint_left.mpr fun j h1 h2 ↦
    hne (congrArg Prod.fst
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

end DirectHelpers

/-! ### Non-asymptotic type-covering + random-binning achievability -/

section NonAsymptoticDirect

/-- Non-asymptotic achievability bound (Eq. (38), `main.tex:796–801`): for any `n ≥ 1`, any
empirical joint `n`-type `PUXY` supported on `P`, and code sizes `M₁, M₂ ≥ 1`, there exists a
WAK code `C : WAKCode X Y n M₁ M₂` achieving
$$P_{\mathrm{c}}(C \mid P^n) \ge (n + 1)^{-(|U||X| + 1)|Y|}
\left(1 - \frac{(n + 1)^{|U|} 2^{n H(\bar{X} \mid \bar{U})}}{M_1}\right)
2^{-n\left(D(P_{\bar{U}\bar{X}\bar{Y}} \Vert P_{\bar{U}\mid\bar{Y}} P_{XY}) +
\max\{0, I(\bar{U} \land \bar{Y}) - \frac{1}{n}\log_2 M_2 + \delta_n\}\right)}$$
where $\delta_n = \frac{(|U||Y| + 4)\log_2(n + 1)}{n}$. -/
theorem exists_wakCode_typeCovering_bound {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq U] [DecidableEq X] [DecidableEq Y] {n M₁ M₂ : ℕ}
    (hn : 1 ≤ n) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (P : PMF (X × Y))
    (PUXY : PMF (U × X × Y)) (hPUXY : IsEmpiricalType n PUXY)
    (hsupp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) :
    ∃ C : WAKCode X Y n M₁ M₂,
      ((n + 1 : ℝ) ^ (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ))) *
        (1 - (((n + 1 : ℝ) ^ Fintype.card U) *
          (2 : ℝ) ^ ((n : ℝ) * condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1))) / (M₁ : ℝ))) *
        (2 : ℝ) ^ (-(n : ℝ) *
          (klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
            max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
              Real.logb 2 M₂ / (n : ℝ) +
              ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.logb 2 (n + 1) / (n : ℝ)) 0)) ≤
        wakCorrectProb P C := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨w₀, hw₀⟩ := (typeClassFinset_nonempty_iff hn PUXY).mpr hPUXY
  let x₀ : Fin n → X := fun j ↦ (w₀ j).2.1
  let y₀ : Fin n → Y := fun j ↦ (w₀ j).2.2
  have hX_ne : Nonempty X := ⟨x₀ ⟨0, by omega⟩⟩
  have hY_ne : Nonempty Y := ⟨y₀ ⟨0, by omega⟩⟩
  let PUY := PUXY.map fun w ↦ (w.1, w.2.2)
  let PU := PUY.map Prod.fst
  let PY := PUY.map Prod.snd
  let PXY := PUXY.map Prod.snd
  let PXU := PUXY.map fun w ↦ (w.2.1, w.1)
  let PXUY := PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))
  have hPUY : IsEmpiricalType n PUY := isEmpiricalType_map hPUXY (fun w : U × X × Y ↦ (w.1, w.2.2))
  have hPY : IsEmpiricalType n PY := isEmpiricalType_map hPUY Prod.snd
  have hPXY : IsEmpiricalType n PXY := isEmpiricalType_map hPUXY Prod.snd
  have hPXU : IsEmpiricalType n PXU := isEmpiricalType_map hPUXY (fun w : U × X × Y ↦ (w.2.1, w.1))
  have hPXUY : IsEmpiricalType n PXUY :=
    isEmpiricalType_map hPUXY (fun w : U × X × Y ↦ (w.2.1, (w.1, w.2.2)))
  obtain ⟨L, u_cb, hL_pos, hL_up, hu_cb_TU, hu_cb_cov⟩ := exists_typeCoveringCodebook hn PUY hPUY
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let TY := typeClassFinset n PY
  let f : (Fin n → Y) → Fin L := fun y ↦
    if hy : y ∈ TY then Classical.choose (hu_cb_cov y hy) else ⟨0, hL_pos⟩
  have hf_cov : ∀ y ∈ TY, (fun j ↦ (u_cb (f y) j, y j)) ∈ typeClassFinset n PUY := fun y hy ↦ by
    dsimp only [f]; rw [dite_eq_left hy]
    exact Classical.choose_spec (hu_cb_cov y hy)
  let K := min L M₂
  have hK_pos : 1 ≤ K := le_min hL_pos hM₂
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨I_top, hI_card, hI_sum⟩ := descending_top_sum_ge (Nat.min_le_left L M₂)
    (fun i : Fin L ↦ ((TY.filter fun y ↦ f y = i).card : ℝ))
  let E₁ : Finset (Fin n → Y) := TY.filter fun y ↦ f y ∈ I_top
  have hE₁_card_ge : (K : ℝ) * (TY.card : ℝ) ≤ (L : ℝ) * (E₁.card : ℝ) := by
    have hsum_L : (∑ i : Fin L, ((TY.filter fun y ↦ f y = i).card : ℝ)) = (TY.card : ℝ) := by
      have hpart : TY = Finset.univ.biUnion fun i : Fin L ↦ TY.filter fun y ↦ f y = i := by
        ext y; simp
      have hcard : TY.card = ∑ i : Fin L, (TY.filter fun y ↦ f y = i).card := by
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun y h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      exact_mod_cast hcard.symm
    have hsum_I : (∑ i ∈ I_top, ((TY.filter fun y ↦ f y = i).card : ℝ)) = (E₁.card : ℝ) := by
      have hpart : E₁ = I_top.biUnion fun i : Fin L ↦ TY.filter fun y ↦ f y = i := by
        ext y
        simp only [E₁, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨f y, h2, h1, rfl⟩, fun ⟨_, ha, h1, heq⟩ ↦ ⟨h1, heq ▸ ha⟩⟩
      have hcard : E₁.card = ∑ i ∈ I_top, (TY.filter fun y ↦ f y = i).card := by
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun y h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      exact_mod_cast hcard.symm
    rw [hsum_L, hsum_I] at hI_sum
    exact hI_sum
  let eI : Fin K ≃ I_top := (I_top.equivFin.trans (finCongr hI_card)).symm
  let enc₂ : (Fin n → Y) → Fin M₂ := fun y ↦
    if hy : y ∈ E₁ then
      Fin.castLE (Nat.min_le_right L M₂) (eI.symm ⟨f y, (Finset.mem_filter.mp hy).2⟩)
    else ⟨0, hM₂⟩
  let u_hat : Fin M₂ → (Fin n → U) := fun m₂ ↦
    if hm₂ : m₂.val < K then u_cb (eI ⟨m₂.val, hm₂⟩).1 else u_cb ⟨0, hL_pos⟩
  have hu_hat_eq : ∀ y ∈ E₁, u_hat (enc₂ y) = u_cb (f y) := fun y hy ↦ by
    have hm₂ : (enc₂ y).val < K := by
      dsimp only [enc₂]
      rw [dite_eq_left hy]
      exact (eI.symm ⟨f y, (Finset.mem_filter.mp hy).2⟩).isLt
    dsimp only [u_hat]
    rw [dite_eq_left hm₂]
    have henc_val : (enc₂ y).val = (eI.symm ⟨f y, (Finset.mem_filter.mp hy).2⟩).val := by
      dsimp only [enc₂]; rw [dite_eq_left hy]; rfl
    have hfin : (⟨(enc₂ y).val, hm₂⟩ : Fin K) = eI.symm ⟨f y, (Finset.mem_filter.mp hy).2⟩ :=
      Fin.ext henc_val
    rw [hfin, Equiv.apply_symm_apply]
  let codeOf : ((Fin n → X) → Fin M₁) → WAKCode X Y n M₁ M₂ := fun F ↦
    { enc₁ := F
      enc₂ := enc₂
      dec := fun m ↦
        let S := (condTypeClassFinset n PXU (u_hat m.2)).filter fun x ↦ F x = m.1
        if hS : S.Nonempty then Classical.choose hS else x₀ }
  let E₂ : (Fin n → Y) → Finset (Fin n → X) := fun y ↦
    condTypeClassFinset n PXUY (fun j ↦ (u_cb (f y) j, y j))
  have hE₂_mem : ∀ y ∈ E₁, ∀ x ∈ E₂ y,
      (fun j ↦ (u_cb (f y) j, x j, y j)) ∈ typeClassFinset n PUXY ∧
      x ∈ condTypeClassFinset n PXU (u_cb (f y)) ∧
      (fun j ↦ (x j, y j)) ∈ typeClassFinset n PXY := by
    intro y hy x hx
    have huxy : (fun j ↦ (u_cb (f y) j, x j, y j)) ∈ typeClassFinset n PUXY :=
      (typeClassFinset_repack_uxy PUXY (u_cb (f y)) x y).mp
        ((mem_condTypeClassFinset_iff).mp hx)
    refine ⟨huxy, ?_, typeClassFinset_proj_xy PUXY huxy⟩
    rw [mem_condTypeClassFinset_iff]
    exact typeClassFinset_proj_xu PUXY huxy
  have hE₂_correct : ∀ (F : (Fin n → X) → Fin M₁) (y : Fin n → Y), y ∈ E₁ →
      ∀ x ∈ E₂ y,
      (∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x) →
      (x, y) ∈ wakCorrectSet (codeOf F) := by
    intro F y hy x hx hnocoll
    rw [wakCorrectSet_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [codeOf]
    rw [hu_hat_eq y hy]
    let S := (condTypeClassFinset n PXU (u_cb (f y))).filter fun x' ↦ F x' = F x
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨(hE₂_mem y hy x hx).2.1, rfl⟩
    have hS_ne : S.Nonempty := ⟨x, hxS⟩
    rw [dite_eq_left hS_ne]
    obtain ⟨hmin_cond, hmin_F⟩ := Finset.mem_filter.mp (Classical.choose_spec hS_ne)
    by_contra hne
    exact hnocoll (Classical.choose hS_ne) hmin_cond hne hmin_F
  -- Lower bound per-sequence probability and conditional type class cardinality
  let p_seq : ℝ := Real.exp (-(n : ℝ) *
    (pmfShannonEntropyReal PXY + discreteKLDiv (fun a ↦ (PXY a).toReal) (fun a ↦ (P a).toReal)))
  have hp_seq_eq : ∀ y ∈ E₁, ∀ x ∈ E₂ y,
      (PMF.pi (fun _ : Fin n ↦ P) (fun j ↦ (x j, y j))).toReal = p_seq := fun y hy x hx ↦
    pi_singleton_eq_exp_neg_klDiv P PXY hn (fun a ha ↦ hsupp a.1 a.2 ha)
      (hE₂_mem y hy x hx).2.2
  let c_E₂ : ℝ := (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) *
    Real.exp ((n : ℝ) * (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY))
  have hE₂_card_ge : ∀ y ∈ E₁, c_E₂ ≤ ((E₂ y).card : ℝ) := fun y hy ↦ by
    have hlow := (card_condTypeClassFinset_bounds hn PXUY hPXUY
      (by
        have h1 : PXUY.map Prod.snd = PUY := by
          dsimp only [PXUY, PUY]; rw [PMF.map_comp]; rfl
        rw [h1]
        exact hf_cov y (Finset.mem_filter.mp hy).1)).1
    have h1 : PXUY.map Prod.snd = PUY := by
      dsimp only [PXUY, PUY]; rw [PMF.map_comp]; rfl
    rw [Fintype.card_prod U Y, h1] at hlow
    exact hlow
  let c_bin : ℝ := 1 - (((n + 1 : ℝ) ^ Fintype.card U) *
    (2 : ℝ) ^ ((n : ℝ) * condEntropyBase2 PXU) / (M₁ : ℝ))
  have hbin_ge : ∀ y ∈ E₁, ∀ x ∈ E₂ y,
      c_bin * (Fintype.card ((Fin n → X) → Fin M₁) : ℝ) ≤
        ((Finset.univ.filter fun F : (Fin n → X) → Fin M₁ ↦
          ∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x).card : ℝ) := by
    intro y hy x hx
    have h1 := random_binning_collision_avg hM₁ (condTypeClassFinset n PXU (u_cb (f y))) x
    have hcard_up : (((condTypeClassFinset n PXU (u_cb (f y))).erase x).card : ℝ) ≤
        ((n + 1 : ℝ) ^ Fintype.card U) * (2 : ℝ) ^ ((n : ℝ) * condEntropyBase2 PXU) := by
      have herase : (((condTypeClassFinset n PXU (u_cb (f y))).erase x).card : ℝ) ≤
          ((condTypeClassFinset n PXU (u_cb (f y))).card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      have h_snd_eq : PXU.map Prod.snd = PUY.map Prod.fst := by
        dsimp only [PXU, PUY]; rw [PMF.map_comp, PMF.map_comp]; rfl
      have hup := (card_condTypeClassFinset_bounds hn PXU hPXU (h_snd_eq ▸ hu_cb_TU (f y))).2
      have hH_eq : Real.exp ((n : ℝ) * (pmfShannonEntropyReal PXU -
          pmfShannonEntropyReal (PXU.map Prod.snd))) =
          (2 : ℝ) ^ ((n : ℝ) * condEntropyBase2 PXU) := by
        have hcond_eq : condEntropyBase2 PXU =
            (pmfShannonEntropyReal PXU -
              pmfShannonEntropyReal (PXU.map Prod.snd)) / Real.log 2 := by
          rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
            pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
            ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, sub_div]
        rw [hcond_eq, Real.rpow_def_of_pos zero_lt_two]
        congr 1; field_simp [hlog2_pos.ne']
      rw [hH_eq] at hup
      exact herase.trans hup
    have hdiv_le : (((condTypeClassFinset n PXU (u_cb (f y))).erase x).card : ℝ) / (M₁ : ℝ) ≤
        (((n + 1 : ℝ) ^ Fintype.card U) * (2 : ℝ) ^ ((n : ℝ) * condEntropyBase2 PXU)) / (M₁ : ℝ) :=
      div_le_div_of_nonneg_right hcard_up hM₁_pos.le
    exact (mul_le_mul_of_nonneg_right (by dsimp only [c_bin]; linarith)
      (Nat.cast_nonneg _)).trans h1
  -- Average over all bin assignments F : (Fin n → X) → Fin M₁
  let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun z j ↦ (z.1 j, z.2 j)
      invFun := fun w ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have havg_sum : ((E₁.card : ℝ) * c_E₂ * p_seq * c_bin) *
      (Fintype.card ((Fin n → X) → Fin M₁) : ℝ) ≤
      ∑ F : (Fin n → X) → Fin M₁, wakCorrectProb P (codeOf F) := by
    have hF_bound : ∀ F : (Fin n → X) → Fin M₁,
        (∑ y ∈ E₁, ∑ x ∈ E₂ y,
          if ∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x
          then p_seq else 0) ≤ wakCorrectProb P (codeOf F) := by
      intro F
      rw [wakCorrectProb_def]
      calc
        (∑ y ∈ E₁, ∑ x ∈ E₂ y,
            if ∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x
            then p_seq else 0)
          ≤ ∑ y ∈ E₁, ∑ x ∈ E₂ y,
              if (x, y) ∈ wakCorrectSet (codeOf F) then p_seq else 0 := by
              refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun x hx ↦ ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (hE₂_correct F y hy x hx h1) h2
              · exact Real.exp_nonneg _
              · exact le_rfl
        _ = ∑ z ∈ E₁.biUnion fun y ↦ (E₂ y).image fun x ↦ (x, y),
              if z ∈ wakCorrectSet (codeOf F) then
                (PMF.pi (fun _ : Fin n ↦ P) (e z)).toReal else 0 := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun y hy ↦ ?_
                rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                congr 1; exact (hp_seq_eq y hy x hx).symm
              · intro y₁ _ y₂ _ hne
                refine Finset.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
                rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
                exact (Prod.mk.inj h2').2.symm
        _ ≤ ∑ z : (Fin n → X) × (Fin n → Y),
              if z ∈ wakCorrectSet (codeOf F) then
                (PMF.pi (fun _ : Fin n ↦ P) (e z)).toReal else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> positivity
        _ = ∑ z ∈ wakCorrectSet (codeOf F), (PMF.pi (fun _ : Fin n ↦ P) (e z)).toReal := by
              rw [← Finset.sum_filter]
              congr 1; ext z; simp
    calc
      ((E₁.card : ℝ) * c_E₂ * p_seq * c_bin) * (Fintype.card ((Fin n → X) → Fin M₁) : ℝ)
        = ∑ _ ∈ E₁, c_E₂ * (p_seq * (c_bin * (Fintype.card ((Fin n → X) → Fin M₁) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ E₁, ∑ x ∈ E₂ y,
            p_seq * ((Finset.univ.filter fun F : (Fin n → X) → Fin M₁ ↦
              ∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x).card : ℝ) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have h1 : ∑ x ∈ E₂ y,
                p_seq * ((Finset.univ.filter fun F : (Fin n → X) → Fin M₁ ↦
                  ∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x).card : ℝ) ≥
                ∑ _ ∈ E₂ y, p_seq * (c_bin * (Fintype.card ((Fin n → X) → Fin M₁) : ℝ)) :=
              Finset.sum_le_sum fun x hx ↦
                mul_le_mul_of_nonneg_left (hbin_ge y hy x hx) (Real.exp_nonneg _)
            rw [Finset.sum_const, nsmul_eq_mul] at h1
            have hc_nonneg : 0 ≤ c_E₂ := mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) _))
              (Real.exp_nonneg _)
            rcases le_total c_bin 0 with hcb | hcb
            · have hnonpos :
                  c_E₂ * (p_seq * (c_bin * (Fintype.card ((Fin n → X) → Fin M₁) : ℝ))) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hc_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
                    (mul_nonpos_of_nonpos_of_nonneg hcb (Nat.cast_nonneg _)))
              have hrhs_nonneg : 0 ≤ ∑ x ∈ E₂ y,
                  p_seq * ((Finset.univ.filter fun F : (Fin n → X) → Fin M₁ ↦
                    ∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x).card : ℝ) :=
                Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
              linarith
            · have h2 : c_E₂ * (p_seq * (c_bin * (Fintype.card ((Fin n → X) → Fin M₁) : ℝ))) ≤
                  ((E₂ y).card : ℝ) *
                    (p_seq * (c_bin * (Fintype.card ((Fin n → X) → Fin M₁) : ℝ))) :=
                mul_le_mul_of_nonneg_right (hE₂_card_ge y hy)
                  (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hcb (Nat.cast_nonneg _)))
              linarith
      _ = ∑ F : (Fin n → X) → Fin M₁, ∑ y ∈ E₁, ∑ x ∈ E₂ y,
            if ∀ x' ∈ condTypeClassFinset n PXU (u_cb (f y)), x' ≠ x → F x' ≠ F x
            then p_seq else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ F : (Fin n → X) → Fin M₁, wakCorrectProb P (codeOf F) :=
            Finset.sum_le_sum fun F _ ↦ hF_bound F
  have hfun_ne : (Finset.univ : Finset ((Fin n → X) → Fin M₁)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hM₁⟩, Finset.mem_univ _⟩
  have havg_sum' : (∑ _ : (Fin n → X) → Fin M₁, (E₁.card : ℝ) * c_E₂ * p_seq * c_bin) ≤
      ∑ F : (Fin n → X) → Fin M₁, wakCorrectProb P (codeOf F) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact havg_sum
  obtain ⟨F_best, _, hPc_best⟩ := Finset.exists_le_of_sum_le hfun_ne havg_sum'
  refine ⟨codeOf F_best, ?_⟩
  rcases le_total c_bin 0 with hcb | hcb
  · have hlhs_nonpos :
        ((n + 1 : ℝ) ^ (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ))) *
          c_bin *
          (2 : ℝ) ^ (-(n : ℝ) *
            (klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
              max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
                Real.logb 2 M₂ / (n : ℝ) +
                ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) *
                  Real.logb 2 (n + 1) / (n : ℝ)) 0)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _) hcb)
        (Real.rpow_nonneg zero_le_two _)
    exact hlhs_nonpos.trans (wakCorrectProb_nonneg P _)
  -- When 0 < c_bin, combine the lower bounds on E₁.card, c_E₂, and p_seq
  have hTY_low := (card_typeClassFinset_bounds PY hn hPY).1
  have hE₁_ge : ((K : ℝ) / (L : ℝ)) * (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
      Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) ≤ (E₁.card : ℝ) := by
    have h1 : ((K : ℝ) / (L : ℝ)) * (TY.card : ℝ) ≤ (E₁.card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL_rpos]
      exact hE₁_card_ge.trans_eq (mul_comm _ _)
    calc
      ((K : ℝ) / (L : ℝ)) * (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal PY)
        = ((K : ℝ) / (L : ℝ)) * ((((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
            Real.exp ((n : ℝ) * pmfShannonEntropyReal PY)) := by ring
      _ ≤ ((K : ℝ) / (L : ℝ)) * (TY.card : ℝ) :=
            mul_le_mul_of_nonneg_left hTY_low (by positivity)
      _ ≤ (E₁.card : ℝ) := h1
  let δn : ℝ := ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.logb 2 (n + 1) / (n : ℝ)
  have hKL_ratio : (2 : ℝ) ^ (-(n : ℝ) *
      max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
        Real.logb 2 M₂ / (n : ℝ) + δn) 0) ≤ (K : ℝ) / (L : ℝ) := by
    have hL_log : Real.logb 2 L ≤
        (n : ℝ) * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) + δn) := by
      have h1 := Real.log_le_log hL_rpos hL_up
      rw [Real.log_exp] at h1
      have hmi_eq : pmfShannonEntropyReal (PUY.map Prod.fst) +
          pmfShannonEntropyReal (PUY.map Prod.snd) - pmfShannonEntropyReal PUY =
          jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) * Real.log 2 := by
        rw [jointMutualInfoBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
          jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
          Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
          ← pmfShannonEntropyReal_def]
        have hf : (PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.fst = PUY.map Prod.fst := rfl
        have hs : (PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd = PUY.map Prod.snd := rfl
        have hpu : (PUXY.map fun w ↦ (w.1, w.2.2)) = PUY := rfl
        rw [hf, hs, hpu]; field_simp [hlog2_pos.ne']
      rw [hmi_eq] at h1
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have hrew : ((n : ℝ) * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) + δn)) *
          Real.log 2 =
          (n : ℝ) * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) * Real.log 2) +
            ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log (n + 1) := by
        dsimp only [δn]; rw [Real.logb]; field_simp [hn_pos.ne', hlog2_pos.ne']
      linarith
    rcases le_or_gt (L : ℝ) (M₂ : ℝ) with hLM | hML
    · have hK_eq : K = L := Nat.min_eq_left (by exact_mod_cast hLM)
      rw [hK_eq, div_self hL_rpos.ne']
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn_pos.le) (le_max_right _ _))
    · have hK_eq : K = M₂ := Nat.min_eq_right (by exact_mod_cast hML.le)
      rw [hK_eq]
      have hpos : 0 ≤ jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
          Real.logb 2 M₂ / (n : ℝ) + δn := by
        have hlog_ML : Real.logb 2 M₂ ≤ Real.logb 2 L :=
          (Real.logb_le_logb one_lt_two hM₂_pos hL_rpos).mpr hML.le
        rw [sub_add_eq_add_sub, sub_nonneg, div_le_iff₀ hn_pos]
        linarith [hL_log, hlog_ML]
      rw [max_eq_left hpos]
      have hexp_le : -(n : ℝ) * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
          Real.logb 2 M₂ / (n : ℝ) + δn) ≤ Real.logb 2 ((M₂ : ℝ) / (L : ℝ)) := by
        rw [Real.logb_div hM₂_pos.ne' hL_rpos.ne']
        have h1 : -(n : ℝ) * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
            Real.logb 2 M₂ / (n : ℝ) + δn) =
            Real.logb 2 M₂ -
              (n : ℝ) * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) + δn) := by
          field_simp [hn_pos.ne']; ring
        linarith
      calc
        (2 : ℝ) ^ (-(n : ℝ) * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
            Real.logb 2 M₂ / (n : ℝ) + δn))
          ≤ (2 : ℝ) ^ Real.logb 2 ((M₂ : ℝ) / (L : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
        _ = (M₂ : ℝ) / (L : ℝ) :=
              Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hM₂_pos hL_rpos)
  have hpoly_eq : (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
      (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) =
      (n + 1 : ℝ) ^ (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ)) := by
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [← mul_inv, ← pow_add, Real.rpow_neg hn1_pos.le, Real.rpow_natCast]
    congr 2; ring
  have hexp_eq : Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) *
      Real.exp ((n : ℝ) * (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY)) * p_seq =
      (2 : ℝ) ^ (-(n : ℝ) * (klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY)) := by
    have hPXUY_ent : pmfShannonEntropyReal PXUY = pmfShannonEntropyReal PUXY := by
      let e' : (U × X × Y) ≃ (X × (U × Y)) :=
        { toFun := fun w ↦ (w.2.1, (w.1, w.2.2))
          invFun := fun z ↦ (z.2.1, z.1, z.2.2)
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
      refine (e'.sum_comp fun z ↦ Real.negMulLog (PXUY z).toReal).symm.trans ?_
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      congr 2
      rw [PMF.map_apply, tsum_eq_single w]
      · simp [e']
      · intro w' hw'
        simp only [e', Equiv.coe_fn_mk, Prod.mk.injEq, ite_eq_right_iff, and_imp]
        intro h1 h2 h3
        exact absurd (Prod.ext h2.symm (Prod.ext h1.symm h3.symm)) hw'
    have hcmi_eq : condMutualInfoBase2 PUXY =
        (pmfShannonEntropyReal PXY - pmfShannonEntropyReal PY -
          (pmfShannonEntropyReal PUXY - pmfShannonEntropyReal PUY)) / Real.log 2 := by
      rw [condMutualInfoBase2_def, condEntropyBase2_def, condEntropyBase2_def,
        jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
        pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
        Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
      have h1 : PUXY.map Prod.snd = PXY := rfl
      have h2 : PUXY.map (fun w ↦ (w.2.1, (w.1, w.2.2))) = PXUY := rfl
      have h3 : (PUXY.map Prod.snd).map Prod.snd = PY := by
        dsimp only [PY, PUY]; rw [PMF.map_comp, PMF.map_comp]; rfl
      have h4 : (PUXY.map (fun w ↦ (w.2.1, (w.1, w.2.2)))).map Prod.snd = PUY := by
        rw [PMF.map_comp]; rfl
      rw [h1, h2, h3, h4, hPXUY_ent]; ring
    dsimp only [p_seq, PXY]
    rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos zero_lt_two, klDivBase2_def,
      hcmi_eq, hPXUY_ent]
    dsimp only [PXY]
    congr 1; field_simp [hlog2_pos.ne']; ring
  calc
    ((n + 1 : ℝ) ^ (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ))) *
        c_bin *
        (2 : ℝ) ^ (-(n : ℝ) *
          (klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
            max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
              Real.logb 2 M₂ / (n : ℝ) + δn) 0))
      = (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
          (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) *
          (Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) *
            Real.exp ((n : ℝ) * (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY)) * p_seq) *
          (2 : ℝ) ^ (-(n : ℝ) *
            max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
              Real.logb 2 M₂ / (n : ℝ) + δn) 0) * c_bin := by
          rw [hpoly_eq, hexp_eq]
          have hadd : -(n : ℝ) * (klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY) +
              -(n : ℝ) * max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
                Real.logb 2 M₂ / (n : ℝ) + δn) 0 =
              -(n : ℝ) * (klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
                max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
                  Real.logb 2 M₂ / (n : ℝ) + δn) 0) := by ring
          have hr := Real.rpow_add zero_lt_two
            (-(n : ℝ) * (klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY))
            (-(n : ℝ) * max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) -
              Real.logb 2 M₂ / (n : ℝ) + δn) 0)
          rw [hadd] at hr
          rw [hr]
          ring
    _ ≤ (((K : ℝ) / (L : ℝ)) * (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
            Real.exp ((n : ℝ) * pmfShannonEntropyReal PY)) * c_E₂ * p_seq * c_bin := by
          have hc0 : 0 ≤ (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
              (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) *
              (Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) *
                Real.exp ((n : ℝ) * (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY)) *
                p_seq) := by
            dsimp only [p_seq]; positivity
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKL_ratio hc0) hcb
          refine h1.trans_eq ?_
          dsimp only [c_E₂]; ring
    _ ≤ (E₁.card : ℝ) * c_E₂ * p_seq * c_bin := by
          refine mul_le_mul_of_nonneg_right ?_ hcb
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right hE₁_ge ?_
          exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) _)) (Real.exp_pos _).le
    _ ≤ wakCorrectProb P (codeOf F_best) := hPc_best

end NonAsymptoticDirect

/-! ### Continuity of information functionals and Theorem 2 direct part -/

section Theorem2Direct

private lemma tendsto_sum_univ {α : Type*} [Fintype α] (f : α → ℕ → ℝ) (l : α → ℝ)
    (hf : ∀ a : α, Tendsto (f a) atTop (nhds (l a))) :
    Tendsto (fun k ↦ ∑ a : α, f a k) atTop (nhds (∑ a : α, l a)) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

/-- Pointwise convergence of PMFs on a finite alphabet implies convergence of Shannon entropies. -/
lemma tendsto_pmfShannonEntropyReal_of_pointwise {α : Type*} [Fintype α]
    (Q : ℕ → PMF α) (P : PMF α)
    (hpt : ∀ a : α, Tendsto (fun k ↦ (Q k a).toReal) atTop (nhds (P a).toReal)) :
    Tendsto (fun k ↦ pmfShannonEntropyReal (Q k)) atTop (nhds (pmfShannonEntropyReal P)) := by
  simp_rw [pmfShannonEntropyReal_def]
  exact tendsto_sum_univ (fun a k ↦ Real.negMulLog (Q k a).toReal)
    (fun a ↦ Real.negMulLog (P a).toReal)
    fun a ↦ Real.continuous_negMulLog.continuousAt.tendsto.comp (hpt a)

private lemma tendsto_discreteKLDiv_of_pointwise {α : Type*} [Fintype α]
    (Q : ℕ → PMF α) (P R : PMF α)
    (hsuppQ : ∀ k (a : α), Q k a ≠ 0 → R a ≠ 0)
    (hsuppP : ∀ a : α, P a ≠ 0 → R a ≠ 0)
    (hpt : ∀ a : α, Tendsto (fun k ↦ (Q k a).toReal) atTop (nhds (P a).toReal)) :
    Tendsto (fun k ↦ discreteKLDiv (fun a ↦ (Q k a).toReal) (fun a ↦ (R a).toReal)) atTop
      (nhds (discreteKLDiv (fun a ↦ (P a).toReal) (fun a ↦ (R a).toReal))) := by
  simp_rw [discreteKLDiv_eq_sum]
  refine tendsto_sum_univ _ _ fun a ↦ ?_
  by_cases hr0 : R a = 0
  · have hq0 : ∀ k, (Q k a).toReal = 0 := fun k ↦ by
      by_contra hq; exact hsuppQ k a (fun h ↦ hq (by simp [h])) hr0
    have hp0 : (P a).toReal = 0 := by
      by_contra hp; exact hsuppP a (fun h ↦ hp (by simp [h])) hr0
    simp [hq0, hp0]
  · have hr_pos : 0 < (R a).toReal := ENNReal.toReal_pos hr0 (R.apply_ne_top a)
    have heq : ∀ x : ℝ, x * Real.log (x / (R a).toReal) =
        -(R a).toReal * Real.negMulLog (x / (R a).toReal) := fun x ↦ by
      rw [Real.negMulLog]; field_simp [hr_pos.ne']
    simp_rw [heq]
    exact ((Real.continuous_negMulLog.continuousAt.tendsto.comp
      ((hpt a).div_const (R a).toReal)).const_mul (-(R a).toReal))

/-- Pointwise convergence of PMFs on a finite alphabet is preserved under pushforward maps. -/
lemma tendsto_map_pointwise {α β : Type*} [Finite α]
    (Q : ℕ → PMF α) (P : PMF α) (f : α → β)
    (hpt : ∀ a : α, Tendsto (fun k ↦ (Q k a).toReal) atTop (nhds (P a).toReal)) (b : β) :
    Tendsto (fun k ↦ ((Q k).map f b).toReal) atTop (nhds ((P.map f b).toReal)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hrew : ∀ (M : PMF α), ((M.map f) b).toReal = ∑ a : α, if b = f a then (M a).toReal else 0 :=
    fun M ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ by
          split_ifs <;> [exact M.apply_ne_top _; exact ENNReal.zero_ne_top])]
      simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  simp_rw [hrew]
  refine tendsto_sum_univ _ _ fun a ↦ ?_
  split_ifs
  · exact hpt a
  · exact tendsto_const_nhds

private lemma wakStrongConverseObj_eq_entropy_sum {U X Y : Type*} [Fintype U] [Fintype X]
    [Fintype Y] (M : PMF (U × X × Y)) (P : PMF (X × Y)) (R₂ : ℝ)
    (hM : ∀ (x : X) (y : Y), (M.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) :
    wakStrongConverseObj M P R₂ =
      discreteKLDiv (fun a ↦ ((M.map Prod.snd) a).toReal) (fun a ↦ (P a).toReal) / Real.log 2 +
      (pmfShannonEntropyReal (M.map Prod.snd) -
        pmfShannonEntropyReal (M.map fun w ↦ w.2.2) -
        (pmfShannonEntropyReal M -
          pmfShannonEntropyReal (M.map fun w ↦ (w.1, w.2.2)))) / Real.log 2 +
      max ((pmfShannonEntropyReal (M.map Prod.fst) +
        pmfShannonEntropyReal (M.map fun w ↦ w.2.2) -
        pmfShannonEntropyReal (M.map fun w ↦ (w.1, w.2.2))) / Real.log 2 - R₂) 0 := by
  classical
  have h2 : (M.map Prod.snd).map Prod.snd = M.map fun w ↦ w.2.2 := by
    rw [PMF.map_comp]; rfl
  have h3 : (M.map (fun w ↦ (w.2.1, (w.1, w.2.2)))).map Prod.snd =
      M.map fun w ↦ (w.1, w.2.2) := by rw [PMF.map_comp]; rfl
  have h4 : (M.map (fun w ↦ (w.1, w.2.2))).map Prod.fst = M.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have h5 : (M.map (fun w ↦ (w.1, w.2.2))).map Prod.snd = M.map fun w ↦ w.2.2 := by
    rw [PMF.map_comp]; rfl
  have h6 : pmfShannonEntropyReal (M.map fun w ↦ (w.2.1, (w.1, w.2.2))) =
      pmfShannonEntropyReal M := by
    let e' : (U × X × Y) ≃ (X × (U × Y)) :=
      { toFun := fun w ↦ (w.2.1, (w.1, w.2.2))
        invFun := fun z ↦ (z.2.1, z.1, z.2.2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    refine (e'.sum_comp fun z ↦
      Real.negMulLog ((M.map fun w ↦ (w.2.1, (w.1, w.2.2))) z).toReal).symm.trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 2
    rw [PMF.map_apply, tsum_eq_single w]
    · simp [e']
    · intro w' hw'
      simp only [e', Equiv.coe_fn_mk, Prod.mk.injEq, ite_eq_right_iff, and_imp]
      intro h1 h2 h3
      exact absurd (Prod.ext h2.symm (Prod.ext h1.symm h3.symm)) hw'
  have h_cmi : condMutualInfoBase2 M =
      (pmfShannonEntropyReal (M.map Prod.snd) -
        pmfShannonEntropyReal (M.map fun w ↦ w.2.2) -
        (pmfShannonEntropyReal M -
          pmfShannonEntropyReal (M.map fun w ↦ (w.1, w.2.2)))) / Real.log 2 := by
    have h1 : M.map (fun w ↦ (w.2.1, w.2.2)) = M.map Prod.snd := rfl
    rw [condMutualInfoBase2_def, condEntropyBase2_def, condEntropyBase2_def,
      jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
      pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
      Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, h1, h2, h3, h6]
    ring
  have h_jmi : jointMutualInfoBase2 (M.map fun w ↦ (w.1, w.2.2)) =
      (pmfShannonEntropyReal (M.map Prod.fst) +
        pmfShannonEntropyReal (M.map fun w ↦ w.2.2) -
        pmfShannonEntropyReal (M.map fun w ↦ (w.1, w.2.2))) / Real.log 2 := by
    rw [jointMutualInfoBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
      jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
      Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def, h4, h5]
    ring
  rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo M P hM,
    klDivBase2_def, h_cmi, h_jmi]

/-- Pointwise convergence of joint distributions on `U × X × Y` (with fixed support inside `P`)
implies convergence of the single-letter objective `wakStrongConverseObj`. -/
lemma tendsto_wakStrongConverseObj_of_pointwise {U X Y : Type*} [Fintype U] [Fintype X]
    [Fintype Y] (Q : ℕ → PMF (U × X × Y)) (P₀ : PMF (U × X × Y)) (P : PMF (X × Y)) (R₂ : ℝ)
    (hsuppQ : ∀ k (x : X) (y : Y), (Q k).map Prod.snd (x, y) ≠ 0 → P (x, y) ≠ 0)
    (hsuppP : ∀ (x : X) (y : Y), (P₀.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0)
    (hpt : ∀ z : U × X × Y, Tendsto (fun k ↦ (Q k z).toReal) atTop (nhds (P₀ z).toReal)) :
    Tendsto (fun k ↦ wakStrongConverseObj (Q k) P R₂) atTop
      (nhds (wakStrongConverseObj P₀ P R₂)) := by
  have hrew : (fun k ↦ wakStrongConverseObj (Q k) P R₂) = fun k ↦
      discreteKLDiv (fun a ↦ (((Q k).map Prod.snd) a).toReal) (fun a ↦ (P a).toReal) / Real.log 2 +
      (pmfShannonEntropyReal ((Q k).map Prod.snd) -
        pmfShannonEntropyReal ((Q k).map fun w ↦ w.2.2) -
        (pmfShannonEntropyReal (Q k) -
          pmfShannonEntropyReal ((Q k).map fun w ↦ (w.1, w.2.2)))) / Real.log 2 +
      max ((pmfShannonEntropyReal ((Q k).map Prod.fst) +
        pmfShannonEntropyReal ((Q k).map fun w ↦ w.2.2) -
        pmfShannonEntropyReal ((Q k).map fun w ↦ (w.1, w.2.2))) / Real.log 2 - R₂) 0 :=
    funext fun k ↦ wakStrongConverseObj_eq_entropy_sum (Q k) P R₂ (hsuppQ k)
  rw [hrew, wakStrongConverseObj_eq_entropy_sum P₀ P R₂ hsuppP]
  let π₁ : U × X × Y → X × Y := Prod.snd
  let π₂ : U × X × Y → Y := fun w ↦ w.2.2
  let π₃ : U × X × Y → U × Y := fun w ↦ (w.1, w.2.2)
  let π₄ : U × X × Y → U := Prod.fst
  have h_kl := (tendsto_discreteKLDiv_of_pointwise (fun k ↦ (Q k).map π₁) (P₀.map π₁) P
    (fun k a ha ↦ hsuppQ k a.1 a.2 ha) (fun a ha ↦ hsuppP a.1 a.2 ha)
    (tendsto_map_pointwise Q P₀ π₁ hpt)).div_const (Real.log 2)
  have hH1 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q k).map π₁)
    (P₀.map π₁) (tendsto_map_pointwise Q P₀ π₁ hpt)
  have hH2 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q k).map π₂)
    (P₀.map π₂) (tendsto_map_pointwise Q P₀ π₂ hpt)
  have hH3 := tendsto_pmfShannonEntropyReal_of_pointwise Q P₀ hpt
  have hH4 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q k).map π₃)
    (P₀.map π₃) (tendsto_map_pointwise Q P₀ π₃ hpt)
  have hH5 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q k).map π₄)
    (P₀.map π₄) (tendsto_map_pointwise Q P₀ π₄ hpt)
  have h_mid := ((hH1.sub hH2).sub (hH3.sub hH4)).div_const (Real.log 2)
  have h_max : Continuous (fun x : ℝ ↦ max x 0) := continuous_id.max continuous_const
  have h_top := h_max.continuousAt.tendsto.comp
    ((((hH5.add hH2).sub hH4).div_const (Real.log 2)).sub_const R₂)
  exact (h_kl.add h_mid).add h_top

end Theorem2Direct

end Papers.arxiv_2209_10275
