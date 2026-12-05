module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Normal.Basic
public import Papers.arxiv_2205_15384.ThreeDimNormalForm

/-!
# 2-Dimensional Continued Fraction Proper Symmetry Criterion (Proposition 3)

This module formalizes Proposition 3 from Section 1 of
I. A. Tlyustangelov, *Proper symmetries of 3-dimensional continued fractions*
(`arXiv:2205.15384v1`), under standard Lean axioms:
- In dimension `n = 3` (2-dimensional continued fractions), `CF(l₁, l₂, l₃) ∈ 𝔘₂` has a proper
  palindromic symmetry if and only if there exists a cubic algebraic number `ω` (with distinct
  real conjugates `ω', ω''`) such that `(1, α, β) ~ (1, ω, ω')` and `ω + ω' + ω'' ∈ {0, 1}`.
- Whenever either condition holds, the cubic extension `ℚ(α, β)` is normal over `ℚ`.

## Main declarations

* `Papers.arxiv_2205_15384.hasProperPalindromicSymmetry_three_dim_iff`: 2-dimensional proper
  symmetry criterion together with normality of the cubic extension `ℚ(α, β)` (Proposition 3,
  ).

## Source correspondence

* Section 1, Proposition 3:
  `hasProperPalindromicSymmetry_three_dim_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2205_15384

private theorem fin3_pair_cases {j₁ j₂ : Fin 3} (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0) (hne : j₁ ≠ j₂) :
    (j₁ = 1 ∧ j₂ = 2) ∨ (j₁ = 2 ∧ j₂ = 1) := by
  fin_cases j₁ <;> fin_cases j₂
  · exact absurd rfl hj₁
  · exact absurd rfl hj₁
  · exact absurd rfl hj₁
  · exact absurd rfl hj₂
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd rfl hj₂
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

private theorem perm_fin3_three_cycle_zero_ne (τ : Equiv.Perm (Fin 3)) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : τ a = b) (hb : τ b = c) (hc : τ c = a) :
    τ 0 ≠ 0 ∧ τ (τ 0) ≠ 0 := by
  have h0 : (0 : Fin 3) = a ∨ (0 : Fin 3) = b ∨ (0 : Fin 3) = c := by
    fin_cases a
    · exact Or.inl rfl
    · fin_cases b
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hab
      · fin_cases c
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hac
        · exact absurd rfl hbc
    · fin_cases b
      · exact Or.inr (Or.inl rfl)
      · fin_cases c
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hbc
        · exact absurd rfl hac
      · exact absurd rfl hab
  rcases h0 with rfl | rfl | rfl
  · rw [ha, hb]; exact ⟨hab.symm, hac.symm⟩
  · rw [hb, hc]; exact ⟨hbc.symm, hab⟩
  · rw [hc, ha]; exact ⟨hac, hbc⟩

private theorem ringHom_eq_of_apply_eq_of_aeval_zero {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (hfin : Module.finrank ℚ K = 3)
    {p : Polynomial ℚ} (hirr : Irreducible p) (hdeg : p.natDegree = 3)
    {x : K} (hx : Polynomial.aeval x p = 0)
    {φ ψ : K →+* ℝ} (hφψ : φ x = ψ x) : φ = ψ := by
  have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmin : p * Polynomial.C p.leadingCoeff⁻¹ = minpoly ℚ x :=
    minpoly.eq_of_irreducible hirr hx
  have hdeg_min : (minpoly ℚ x).natDegree = 3 := by
    rw [← hmin,
      Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero)),
      hdeg]
  have hadj_fin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) = 3 :=
    (IntermediateField.adjoin.finrank hx_int).trans hdeg_min
  have hadj_top : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤ :=
    IntermediateField.toSubalgebra_injective
      (Subalgebra.toSubmodule_injective
        (Submodule.eq_top_of_finrank_eq (hadj_fin.trans hfin.symm)))
  let E : IntermediateField ℚ K :=
    { carrier := {z : K | φ z = ψ z}
      add_mem' := fun {a b} ha hb ↦ by change φ (a + b) = ψ (a + b); rw [map_add, map_add, ha, hb]
      zero_mem' := by change φ 0 = ψ 0; rw [map_zero, map_zero]
      mul_mem' := fun {a b} ha hb ↦ by change φ (a * b) = ψ (a * b); rw [map_mul, map_mul, ha, hb]
      one_mem' := by change φ 1 = ψ 1; rw [map_one, map_one]
      inv_mem' := fun {a} ha ↦ by change φ a⁻¹ = ψ a⁻¹; rw [map_inv₀, map_inv₀, ha]
      algebraMap_mem' := fun q ↦
        DFunLike.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ K)) (ψ.comp (algebraMap ℚ K))) q }
  have hle : IntermediateField.adjoin ℚ ({x} : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hφψ)
  rw [hadj_top] at hle
  ext z
  exact hle (IntermediateField.mem_top (x := z))

private theorem cubic_splits_and_rootSet {ω ω' ω'' : ℝ} {p : Polynomial ℚ}
    (hirr : Irreducible p) (hdeg : p.natDegree = 3)
    (hω : Polynomial.aeval ω p = 0) (hω' : Polynomial.aeval ω' p = 0)
    (hω'' : Polynomial.aeval ω'' p = 0)
    (hne01 : ω ≠ ω') (hne02 : ω ≠ ω'') (hne12 : ω' ≠ ω'') :
    (p.map (algebraMap ℚ ℝ)).Splits ∧ p.rootSet ℝ = ({ω, ω', ω''} : Set ℝ) := by
  let pR : Polynomial ℝ := p.map (algebraMap ℚ ℝ)
  have hp_ne : p ≠ 0 := hirr.ne_zero
  have hpR_ne : pR ≠ 0 := Polynomial.map_ne_zero hp_ne
  have hpR_deg : pR.natDegree = 3 := (Polynomial.natDegree_map (algebraMap ℚ ℝ)).trans hdeg
  let T : Finset ℝ := {ω, ω', ω''}
  have hT_card : T.card = 3 := by
    change (insert ω ({ω', ω''} : Finset ℝ)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hmem_roots : ∀ r : ℝ, r ∈ pR.roots.toFinset ↔ Polynomial.aeval r p = 0 := fun r ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpR_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
  have hsub : T ⊆ pR.roots.toFinset := by
    intro r hr
    rw [hmem_roots]
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · exact hω
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · exact hω'
      · rw [Finset.mem_singleton.mp hr2]
        exact hω''
  have hcard1 : T.card ≤ pR.roots.toFinset.card := Finset.card_le_card hsub
  have hcard2 : pR.roots.toFinset.card ≤ pR.roots.card := Multiset.toFinset_card_le _
  have hcard3 : pR.roots.card ≤ pR.natDegree := Polynomial.card_roots' pR
  have hroots_card : pR.roots.card = pR.natDegree := by omega
  have hT_eq : T = pR.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨Polynomial.splits_iff_card_roots.mpr hroots_card, ?_⟩
  ext r
  rw [Polynomial.mem_rootSet_of_ne hp_ne, ← hmem_roots, ← hT_eq]
  simp [T]

private theorem adjoin_pair_le_of_gl_smul {α β ω ω' μ : ℝ}
    {X : Matrix.GeneralLinearGroup (Fin 3) ℤ} (hμ : μ ≠ 0)
    (hX : glLinearEquiv X (![1, α, β] : Fin 3 → ℝ) = μ • (![1, ω, ω'] : Fin 3 → ℝ)) :
    IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ) ≤
      IntermediateField.adjoin ℚ ({α, β} : Set ℝ) := by
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β} : Set ℝ)
  have hα : α ∈ F := IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
  have hβ : β ∈ F := IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
  have hint_mem : ∀ z : ℤ, (z : ℝ) ∈ F := fun z ↦ by simp
  have hcoord_mem : ∀ i : Fin 3, glLinearEquiv X (![1, α, β] : Fin 3 → ℝ) i ∈ F := fun i ↦ by
    rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one]
    exact F.add_mem (F.add_mem (hint_mem _) (F.mul_mem (hint_mem _) hα))
      (F.mul_mem (hint_mem _) hβ)
  have hμ_mem : μ ∈ F := by
    have h0 := congr_fun hX 0
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
    exact h0 ▸ hcoord_mem 0
  have hω_mem : ω ∈ F := by
    have h1 := congr_fun hX 1
    simp only [Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul] at h1
    have hμω : μ * ω ∈ F := h1 ▸ hcoord_mem 1
    have hinv : μ⁻¹ * (μ * ω) = ω := inv_mul_cancel_left₀ hμ ω
    exact hinv ▸ F.mul_mem (F.inv_mem hμ_mem) hμω
  have hω'_mem : ω' ∈ F := by
    have h2 := congr_fun hX 2
    simp only [Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      smul_eq_mul] at h2
    have hμω' : μ * ω' ∈ F := h2 ▸ hcoord_mem 2
    have hinv : μ⁻¹ * (μ * ω') = ω' := inv_mul_cancel_left₀ hμ ω'
    exact hinv ▸ F.mul_mem (F.inv_mem hμ_mem) hμω'
  rw [IntermediateField.adjoin_le_iff]
  rintro r (rfl | rfl)
  · exact hω_mem
  · exact hω'_mem

private theorem adjoin_pair_eq_of_vecEquiv {α β ω ω' : ℝ}
    (hveq : VecEquiv (![1, α, β] : Fin 3 → ℝ) (![1, ω, ω'] : Fin 3 → ℝ)) :
    IntermediateField.adjoin ℚ ({α, β} : Set ℝ) =
      IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ) := by
  rcases hveq with ⟨X, μ, hμ, hX⟩
  obtain ⟨Y, ν, hν, hY⟩ := vecEquiv_symm ⟨X, μ, hμ, hX⟩
  exact le_antisymm (adjoin_pair_le_of_gl_smul hν hY) (adjoin_pair_le_of_gl_smul hμ hX)

private theorem three_dim_normal {α β : ℝ}
    (hcond : ∃ (ω ω' ω'' : ℝ) (p : Polynomial ℚ),
      Irreducible p ∧ p.natDegree = 3 ∧
      Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ Polynomial.aeval ω'' p = 0 ∧
      ω ≠ ω' ∧ ω ≠ ω'' ∧ ω' ≠ ω'' ∧
      VecEquiv ![1, α, β] ![1, ω, ω'] ∧ (ω + ω' + ω'' = 0 ∨ ω + ω' + ω'' = 1)) :
    Normal ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℝ)) := by
  rcases hcond with
    ⟨ω, ω', ω'', p, hirr, hdeg_p, hω, hω', hω'', hne01, hne02, hne12, hveq, hsum⟩
  obtain ⟨hp_splits, hrootSet⟩ :=
    cubic_splits_and_rootSet hirr hdeg_p hω hω' hω'' hne01 hne02 hne12
  have hF_eq1 : IntermediateField.adjoin ℚ ({α, β} : Set ℝ) =
      IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ) :=
    adjoin_pair_eq_of_vecEquiv hveq
  have hF_eq2 : IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ) =
      IntermediateField.adjoin ℚ (p.rootSet ℝ) := by
    rw [hrootSet]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro r (rfl | rfl)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
    · rw [IntermediateField.adjoin_le_iff]
      let F := IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)
      have h0 : ω ∈ F := IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
      have h1 : ω' ∈ F := IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
      have h2 : ω'' ∈ F := by
        rcases hsum with hs0 | hs1
        · have heq : ω'' = -(ω + ω') := by linarith
          rw [heq]
          exact F.neg_mem (F.add_mem h0 h1)
        · have heq : ω'' = 1 - (ω + ω') := by linarith
          rw [heq]
          exact F.sub_mem F.one_mem (F.add_mem h0 h1)
      rintro r (rfl | rfl | rfl)
      · exact h0
      · exact h1
      · exact h2
  rw [hF_eq1, hF_eq2]
  have _ : p.IsSplittingField ℚ (IntermediateField.adjoin ℚ (p.rootSet ℝ)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hp_splits
  exact Normal.of_isSplittingField p

private theorem three_dim_forward {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)}
    (hl : IsAlgebraicCF l) {α β : ℝ} (hαβ : (![1, α, β] : Fin 3 → ℝ) ∈ l 0)
    (hprop : ∃ G : Matrix.GeneralLinearGroup (Fin 3) ℤ, IsProperSymmetry hl G) :
    ∃ (ω ω' ω'' : ℝ) (p : Polynomial ℚ),
      Irreducible p ∧ p.natDegree = 3 ∧
      Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ Polynomial.aeval ω'' p = 0 ∧
      ω ≠ ω' ∧ ω ≠ ω'' ∧ ω' ≠ ω'' ∧
      VecEquiv ![1, α, β] ![1, ω, ω'] ∧ (ω + ω' + ω'' = 0 ∨ ω + ω' + ω'' = 1) := by
  rcases hprop with ⟨G, hG⟩
  obtain ⟨htr_int, hdet, hpow3⟩ := three_dim_trace_det_and_order_of_proper hl hG
  obtain ⟨X, hX⟩ := exists_normal_form_order3_three G hpow3 htr_int hdet
  let l' := mapLineFamily X⁻¹ l
  have hl' : IsAlgebraicCF l' := (isAlgebraicCF_mapLineFamily_iff X⁻¹ l).mpr hl
  rcases hl' with ⟨A', hA', hAl'⟩
  have hA'l'_span := (isEigenspaceFamily_iff.mp hAl').1
  have hS_proper : IsProperSymmetry ⟨A', hA', hAl'⟩ (X⁻¹ * G * X) := by
    have heqv := (isProperSymmetry_mapLineFamily_iff hl X⁻¹ G).mpr hG
    rwa [inv_inv] at heqv
  have hXinv_mem : glLinearEquiv X⁻¹ (![1, α, β] : Fin 3 → ℝ) ∈ l' 0 := by
    dsimp only [l']
    rw [mapLineFamily_apply]
    exact Submodule.mem_map_of_mem hαβ
  have hXinv_ne : glLinearEquiv X⁻¹ (![1, α, β] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := (glLinearEquiv X⁻¹).map_eq_zero_iff.mp h0
    simpa using congr_fun h1 0
  obtain ⟨ω, hω_mem⟩ := existsUnique_cons_one_mem_line (m := 2) hA' hAl' 0
  let v₀ : Fin 3 → ℝ := Fin.cons 1 ω
  have hv₀_mem : v₀ ∈ l' 0 := hω_mem.1
  have hv₀_eq : v₀ = ![1, ω 0, ω 1] := by ext i; fin_cases i <;> rfl
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congr_fun h0 0
  have hsp0 : Submodule.span ℝ {v₀} = l' 0 :=
    span_singleton_eq_of_finrank_eq_one ((isSpanningLineFamily_iff.mp hA'l'_span).1 0)
      hv₀_mem hv₀_ne
  obtain ⟨μ, hμ_eq⟩ : ∃ μ : ℝ, μ • v₀ = glLinearEquiv X⁻¹ (![1, α, β] : Fin 3 → ℝ) := by
    rw [← hsp0, Submodule.mem_span_singleton] at hXinv_mem
    exact hXinv_mem
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hμ_eq
    exact hXinv_ne hμ_eq.symm
  have hveq : VecEquiv ![1, α, β] ![1, ω 0, ω 1] :=
    ⟨X⁻¹, μ, hμ_ne, hv₀_eq ▸ hμ_eq.symm⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range ω)
  obtain ⟨hNF, _, hdegK, ⟨bK, hbK⟩, ⟨σ, hσ0, hσ_line⟩⟩ :=
    eigenbasis_of_isHyperbolicGL hA' hAl' hv₀_mem
  have _ : FiniteDimensional ℚ K := hNF.to_finiteDimensional
  let xK : K := ⟨ω 0, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
  let yK : K := ⟨ω 1, IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩⟩
  have hxK_irrat : ¬ ∃ q : ℚ, (q : ℝ) = ω 0 := by
    rintro ⟨q, hq⟩
    have hrat : q • bK 0 - bK 1 = 0 := Subtype.ext (by
      push_cast
      rw [hbK 0, hbK 1, Fin.cons_zero]
      change q • (1 : ℝ) - ω 0 = 0
      rw [← hq]
      simp)
    have h0 := (Fintype.linearIndependent_iff.mp bK.linearIndependent) ![q, -1, 0] (by
      rw [Fin.sum_univ_three]; simpa [sub_eq_add_neg] using hrat) 1
    norm_num at h0
  let p : Polynomial ℚ := minpoly ℚ xK
  have hint : IsIntegral ℚ xK := Algebra.IsIntegral.isIntegral xK
  have hirr : Irreducible p := minpoly.irreducible hint
  have hdeg_p_dvd : p.natDegree ∣ 3 := by
    have h1 := IntermediateField.adjoin.finrank hint
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({xK} : Set K)) K
    rw [hdegK, h1] at hmul
    exact ⟨_, hmul.symm⟩
  have hdeg_p_ne1 : p.natDegree ≠ 1 := by
    intro h1
    have hdeg_ad : Module.finrank ℚ (IntermediateField.adjoin ℚ ({xK} : Set K)) = 1 :=
      (IntermediateField.adjoin.finrank hint).trans h1
    have hbot : (⊥ : IntermediateField ℚ K) = IntermediateField.adjoin ℚ ({xK} : Set K) :=
      IntermediateField.toSubalgebra_injective
        (Subalgebra.toSubmodule_injective
          (Submodule.eq_of_le_of_finrank_le
            (fun _ hx ↦ (bot_le : (⊥ : IntermediateField ℚ K) ≤
              IntermediateField.adjoin ℚ ({xK} : Set K)) hx)
            (by simp [hdeg_ad])))
    have hmem : xK ∈ (⊥ : IntermediateField ℚ K) :=
      hbot.symm ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton xK)
    rcases IntermediateField.mem_bot.mp hmem with ⟨q, hq⟩
    exact hxK_irrat ⟨q, congr_arg Subtype.val hq⟩
  have hdeg_p : p.natDegree = 3 := by
    rcases Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) _ hdeg_p_dvd with h1 | h3
    · exact absurd h1 hdeg_p_ne1
    · exact h3
  have hxK_aeval : Polynomial.aeval xK p = 0 := minpoly.aeval ℚ xK
  have hline_eq : ∀ i : Fin 3, l' i = Submodule.span ℝ {![1, (σ i) xK, (σ i) yK]} := fun i ↦ by
    rw [hσ_line i]
    congr 1
    rw [Set.singleton_eq_singleton_iff]
    ext k; fin_cases k <;> rfl
  have hσ_inj_xK : ∀ i j : Fin 3, (σ i) xK = (σ j) xK → i = j := fun i j hij ↦
    σ.injective (ringHom_eq_of_apply_eq_of_aeval_zero hdegK hirr hdeg_p hxK_aeval hij)
  have hσ0_xK : (σ 0) xK = ω 0 := by rw [hσ0]; rfl
  let S := X⁻¹ * G * X
  let σS := permOfSym ⟨A', hA', hAl'⟩ ⟨S, hS_proper.1.1⟩
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
    perm_fin3_cycle_of_proper ⟨A', hA', hAl'⟩ hS_proper
  let j₁ : Fin 3 := σS 0
  let j₂ : Fin 3 := σS j₁
  obtain ⟨hj₁_ne0, hj₂_ne0⟩ : j₁ ≠ 0 ∧ j₂ ≠ 0 :=
    perm_fin3_three_cycle_zero_ne σS hab hac hbc ha hb hc
  have hj₁_nej₂ : j₁ ≠ j₂ := fun heq ↦ hj₁_ne0 (σS.injective heq.symm)
  have hmem_j₁ : glLinearEquiv S (![1, ω 0, ω 1] : Fin 3 → ℝ) ∈ l' j₁ := by
    rw [← map_eq_apply_permOfSym ⟨A', hA', hAl'⟩ ⟨S, hS_proper.1.1⟩ 0]
    exact Submodule.mem_map_of_mem (hv₀_eq ▸ hv₀_mem)
  have hmem_j₂ : glLinearEquiv S (glLinearEquiv S (![1, ω 0, ω 1] : Fin 3 → ℝ)) ∈ l' j₂ := by
    rw [← map_eq_apply_permOfSym ⟨A', hA', hAl'⟩ ⟨S, hS_proper.1.1⟩ j₁]
    exact Submodule.mem_map_of_mem hmem_j₁
  have hcoord1_of_mem : ∀ (j : Fin 3) (u v : ℝ),
      (![1, u, v] : Fin 3 → ℝ) ∈ l' j → (σ j) xK = u := by
    intro j u v hmem
    rw [hline_eq j, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c₀, hc₀⟩
    have h0 : c₀ = 1 := by simpa using congr_fun hc₀ 0
    have h1 : c₀ * (σ j) xK = u := by simpa using congr_fun hc₀ 1
    rwa [h0, one_mul] at h1
  have hne_01 : (σ 0) xK ≠ (σ j₁) xK := fun h ↦ hj₁_ne0 (hσ_inj_xK 0 j₁ h).symm
  have hne_02 : (σ 0) xK ≠ (σ j₂) xK := fun h ↦ hj₂_ne0 (hσ_inj_xK 0 j₂ h).symm
  have hne_12 : (σ j₁) xK ≠ (σ j₂) xK := fun h ↦ hj₁_nej₂ (hσ_inj_xK j₁ j₂ h)
  have hroot0 : Polynomial.aeval ((σ 0) xK) p = 0 := aeval_ringHom_eq_zero (σ 0) hxK_aeval
  have hroot1 : Polynomial.aeval ((σ j₁) xK) p = 0 := aeval_ringHom_eq_zero (σ j₁) hxK_aeval
  have hroot2 : Polynomial.aeval ((σ j₂) xK) p = 0 := aeval_ringHom_eq_zero (σ j₂) hxK_aeval
  rcases hX with hS0 | hS1
  · have hSj₁ : glLinearEquiv S (![1, ω 0, ω 1] : Fin 3 → ℝ) = ![1, ω 1, -ω 0 - ω 1] := by
      change glLinearEquiv (X⁻¹ * G * X) _ = _
      rw [hS0, sym3Zero_mulVec]
    have hSj₂ : glLinearEquiv S (![1, ω 1, -ω 0 - ω 1] : Fin 3 → ℝ) = ![1, -ω 0 - ω 1, ω 0] := by
      change glLinearEquiv (X⁻¹ * G * X) _ = _
      rw [hS0, sym3Zero_mulVec]
      ext k; fin_cases k <;> simp; ring
    have hσ1_eq : (σ j₁) xK = ω 1 := hcoord1_of_mem j₁ _ _ (hSj₁ ▸ hmem_j₁)
    have hσ2_eq : (σ j₂) xK = -ω 0 - ω 1 :=
      hcoord1_of_mem j₂ _ _ (hSj₂ ▸ (hSj₁ ▸ hmem_j₂))
    refine ⟨ω 0, ω 1, -ω 0 - ω 1, p, hirr, hdeg_p,
      hσ0_xK ▸ hroot0, hσ1_eq ▸ hroot1, hσ2_eq ▸ hroot2,
      by rwa [hσ0_xK, hσ1_eq] at hne_01,
      by rwa [hσ0_xK, hσ2_eq] at hne_02,
      by rwa [hσ1_eq, hσ2_eq] at hne_12,
      hveq, Or.inl (by ring)⟩
  · have hSj₁ : glLinearEquiv S (![1, ω 0, ω 1] : Fin 3 → ℝ) = ![1, ω 1, 1 - ω 0 - ω 1] := by
      change glLinearEquiv (X⁻¹ * G * X) _ = _
      rw [hS1, sym3One_mulVec]
    have hSj₂ : glLinearEquiv S (![1, ω 1, 1 - ω 0 - ω 1] : Fin 3 → ℝ) =
        ![1, 1 - ω 0 - ω 1, ω 0] := by
      change glLinearEquiv (X⁻¹ * G * X) _ = _
      rw [hS1, sym3One_mulVec]
      ext k; fin_cases k <;> simp
    have hσ1_eq : (σ j₁) xK = ω 1 := hcoord1_of_mem j₁ _ _ (hSj₁ ▸ hmem_j₁)
    have hσ2_eq : (σ j₂) xK = 1 - ω 0 - ω 1 :=
      hcoord1_of_mem j₂ _ _ (hSj₂ ▸ (hSj₁ ▸ hmem_j₂))
    refine ⟨ω 0, ω 1, 1 - ω 0 - ω 1, p, hirr, hdeg_p,
      hσ0_xK ▸ hroot0, hσ1_eq ▸ hroot1, hσ2_eq ▸ hroot2,
      by rwa [hσ0_xK, hσ1_eq] at hne_01,
      by rwa [hσ0_xK, hσ2_eq] at hne_02,
      by rwa [hσ1_eq, hσ2_eq] at hne_12,
      hveq, Or.inr (by ring)⟩

private theorem three_dim_backward {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)}
    (hl : IsAlgebraicCF l) {α β : ℝ} (hαβ : (![1, α, β] : Fin 3 → ℝ) ∈ l 0)
    (hcond : ∃ (ω ω' ω'' : ℝ) (p : Polynomial ℚ),
      Irreducible p ∧ p.natDegree = 3 ∧
      Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ Polynomial.aeval ω'' p = 0 ∧
      ω ≠ ω' ∧ ω ≠ ω'' ∧ ω' ≠ ω'' ∧
      VecEquiv ![1, α, β] ![1, ω, ω'] ∧ (ω + ω' + ω'' = 0 ∨ ω + ω' + ω'' = 1)) :
    ∃ G : Matrix.GeneralLinearGroup (Fin 3) ℤ, IsProperSymmetry hl G := by
  rcases hcond with
    ⟨ω, ω', ω'', p, hirr, hdeg_p, hω, hω', hω'', hne01, hne02, hne12, ⟨X, μ, hμ, hX⟩, hsum⟩
  obtain ⟨_, hrootSet⟩ :=
    cubic_splits_and_rootSet hirr hdeg_p hω hω' hω'' hne01 hne02 hne12
  let l' := mapLineFamily X l
  have hl' : IsAlgebraicCF l' := (isAlgebraicCF_mapLineFamily_iff X l).mpr hl
  rcases hl' with ⟨A', hA', hAl'⟩
  have hA'l'_span := (isEigenspaceFamily_iff.mp hAl').1
  have hω_mem : (![1, ω, ω'] : Fin 3 → ℝ) ∈ l' 0 := by
    have h1 : glLinearEquiv X (![1, α, β] : Fin 3 → ℝ) ∈ l' 0 := by
      change glLinearEquiv X (![1, α, β] : Fin 3 → ℝ) ∈ mapLineFamily X l 0
      rw [mapLineFamily_apply]
      exact Submodule.mem_map_of_mem hαβ
    rw [hX] at h1
    have h2 := Submodule.smul_mem (l' 0) μ⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
  have hω_cons : (Fin.cons (1 : ℝ) ![ω, ω'] : Fin 3 → ℝ) ∈ l' 0 := by
    convert hω_mem using 1
    ext i; fin_cases i <;> rfl
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range (![ω, ω'] : Fin 2 → ℝ))
  obtain ⟨hNF, _, hdegK, _, ⟨σ, hσ0, hσ_line⟩⟩ :=
    eigenbasis_of_isHyperbolicGL hA' hAl' hω_cons
  have _ : FiniteDimensional ℚ K := hNF.to_finiteDimensional
  let ωK : K := ⟨ω, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
  let ω'K : K := ⟨ω', IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩⟩
  have hω''_in_K : ω'' ∈ K := by
    rcases hsum with hs0 | hs1
    · have heq : ω'' = -(ω + ω') := by linarith
      rw [heq]
      exact K.neg_mem (K.add_mem ωK.2 ω'K.2)
    · have heq : ω'' = 1 - (ω + ω') := by linarith
      rw [heq]
      exact K.sub_mem K.one_mem (K.add_mem ωK.2 ω'K.2)
  let ω''K : K := ⟨ω'', hω''_in_K⟩
  have haeval_K : ∀ z : K, Polynomial.aeval (z : ℝ) p = 0 → Polynomial.aeval z p = 0 :=
    fun z hz ↦ K.val.injective (by
      change K.val (Polynomial.aeval z p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hz)
  have hωK_root : Polynomial.aeval ωK p = 0 := haeval_K ωK hω
  have hω'K_root : Polynomial.aeval ω'K p = 0 := haeval_K ω'K hω'
  have hω''K_root : Polynomial.aeval ω''K p = 0 := haeval_K ω''K hω''
  have hσ_root_mem : ∀ (i : Fin 3) {z : K}, Polynomial.aeval z p = 0 →
      (σ i) z = ω ∨ (σ i) z = ω' ∨ (σ i) z = ω'' := by
    intro i z hz
    have hr : (σ i) z ∈ p.rootSet ℝ :=
      (Polynomial.mem_rootSet_of_ne hirr.ne_zero).mpr (aeval_ringHom_eq_zero (σ i) hz)
    rw [hrootSet] at hr
    simpa using hr
  have hσ_inj_root : ∀ {z : K}, Polynomial.aeval z p = 0 →
      ∀ i j : Fin 3, (σ i) z = (σ j) z → i = j :=
    fun hz i j hij ↦
      σ.injective (ringHom_eq_of_apply_eq_of_aeval_zero hdegK hirr hdeg_p hz hij)
  have hσ0_ω : (σ 0) ωK = ω := by rw [hσ0]; rfl
  have hσ0_ω' : (σ 0) ω'K = ω' := by rw [hσ0]; rfl
  have hσ0_ω'' : (σ 0) ω''K = ω'' := by rw [hσ0]; rfl
  have hσ_sum : ∀ i : Fin 3, (σ i) ωK + (σ i) ω'K + (σ i) ω''K = ω + ω' + ω'' := by
    intro i
    rcases hsum with hs0 | hs1
    · have hK0 : ωK + ω'K + ω''K = 0 := Subtype.ext (by push_cast; exact hs0)
      have hi := congr_arg (σ i) hK0
      rw [map_add, map_add, map_zero] at hi
      linarith
    · have hK1 : ωK + ω'K + ω''K = 1 := Subtype.ext (by push_cast; exact hs1)
      have hi := congr_arg (σ i) hK1
      rw [map_add, map_add, map_one] at hi
      linarith
  have hσ1_ne0 : (σ 1) ωK ≠ ω := fun h ↦
    (by decide : (1 : Fin 3) ≠ 0) (hσ_inj_root hωK_root 1 0 (h.trans hσ0_ω.symm))
  have hσ2_ne0 : (σ 2) ωK ≠ ω := fun h ↦
    (by decide : (2 : Fin 3) ≠ 0) (hσ_inj_root hωK_root 2 0 (h.trans hσ0_ω.symm))
  have hσ12_ne : (σ 1) ωK ≠ (σ 2) ωK := fun h ↦
    (by decide : (1 : Fin 3) ≠ 2) (hσ_inj_root hωK_root 1 2 h)
  obtain ⟨j₁, j₂, hj₁_ne0, hj₂_ne0, hj₁_nej₂, hσj₁_ω, hσj₂_ω⟩ :
      ∃ j₁ j₂ : Fin 3, j₁ ≠ 0 ∧ j₂ ≠ 0 ∧ j₁ ≠ j₂ ∧
        (σ j₁) ωK = ω' ∧ (σ j₂) ωK = ω'' := by
    rcases hσ_root_mem 1 hωK_root with h1 | h1 | h1
    · exact absurd h1 hσ1_ne0
    · rcases hσ_root_mem 2 hωK_root with h2 | h2 | h2
      · exact absurd h2 hσ2_ne0
      · exact absurd (h1.trans h2.symm) hσ12_ne
      · exact ⟨1, 2, by decide, by decide, by decide, h1, h2⟩
    · rcases hσ_root_mem 2 hωK_root with h2 | h2 | h2
      · exact absurd h2 hσ2_ne0
      · exact ⟨2, 1, by decide, by decide, by decide, h2, h1⟩
      · exact absurd (h1.trans h2.symm) hσ12_ne
  have hσj₁_ω' : (σ j₁) ω'K = ω'' := by
    rcases hσ_root_mem j₁ hω'K_root with h | h | h
    · exfalso
      have hsum_j₁ := hσ_sum j₁
      rw [hσj₁_ω, h] at hsum_j₁
      have h'' : (σ j₁) ω''K = ω'' := by linarith
      exact hj₁_ne0 (hσ_inj_root hω''K_root j₁ 0 (h''.trans hσ0_ω''.symm))
    · exfalso
      exact hj₁_ne0 (hσ_inj_root hω'K_root j₁ 0 (h.trans hσ0_ω'.symm))
    · exact h
  have hσj₂_ω' : (σ j₂) ω'K = ω := by
    rcases hσ_root_mem j₂ hω'K_root with h | h | h
    · exact h
    · exfalso
      exact hj₂_ne0 (hσ_inj_root hω'K_root j₂ 0 (h.trans hσ0_ω'.symm))
    · exfalso
      exact hj₁_nej₂ (hσ_inj_root hω'K_root j₁ j₂ (hσj₁_ω'.trans h.symm))
  have hline_eq : ∀ i : Fin 3, l' i = Submodule.span ℝ {![1, (σ i) ωK, (σ i) ω'K]} := fun i ↦ by
    rw [hσ_line i]
    congr 1
    rw [Set.singleton_eq_singleton_iff]
    ext k; fin_cases k <;> rfl
  have hline0 : l' 0 = Submodule.span ℝ {![1, ω, ω']} := by
    rw [hline_eq 0, hσ0_ω, hσ0_ω']
  have hline_j₁ : l' j₁ = Submodule.span ℝ {![1, ω', ω'']} := by
    rw [hline_eq j₁, hσj₁_ω, hσj₁_ω']
  have hline_j₂ : l' j₂ = Submodule.span ℝ {![1, ω'', ω]} := by
    rw [hline_eq j₂, hσj₂_ω, hσj₂_ω']
  let S : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
    if ω + ω' + ω'' = 0 then sym3Zero else sym3One
  have hS_act : ∀ x y z : ℝ, x + y + z = ω + ω' + ω'' →
      glLinearEquiv S (![1, x, y] : Fin 3 → ℝ) = (![1, y, z] : Fin 3 → ℝ) := by
    intro x y z hxyz
    rcases hsum with hs0 | hs1
    · simp only [S, hs0, ↓reduceIte, sym3Zero_mulVec]
      ext k; fin_cases k
      · rfl
      · rfl
      · change -x - y = z; linarith
    · have hs0_ne : ω + ω' + ω'' ≠ 0 := by linarith
      simp only [S, hs0_ne, ↓reduceIte, sym3One_mulVec]
      ext k; fin_cases k
      · rfl
      · rfl
      · change 1 - x - y = z; linarith
  have hS0 : glLinearEquiv S (![1, ω, ω'] : Fin 3 → ℝ) = ![1, ω', ω''] :=
    hS_act ω ω' ω'' rfl
  have hS1 : glLinearEquiv S (![1, ω', ω''] : Fin 3 → ℝ) = ![1, ω'', ω] :=
    hS_act ω' ω'' ω (by ring)
  have hS2 : glLinearEquiv S (![1, ω'', ω] : Fin 3 → ℝ) = ![1, ω, ω'] :=
    hS_act ω'' ω ω' (by ring)
  let τ : Equiv.Perm (Fin 3) := (Equiv.swap 0 j₁).trans (Equiv.swap 0 j₂)
  have hτ0 : τ 0 = j₁ := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hj₁_ne0 hj₁_nej₂]
  have hτ1 : τ j₁ = j₂ := by
    simp [τ]
  have hτ2 : τ j₂ = 0 := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hj₂_ne0 hj₁_nej₂.symm]
  have huniv3 : ∀ i : Fin 3, i = 0 ∨ i = j₁ ∨ i = j₂ := by
    intro i
    rcases fin3_pair_cases hj₁_ne0 hj₂_ne0 hj₁_nej₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  have hS_perm : ∀ i : Fin 3, Submodule.map (glLinearEquiv S).toLinearMap (l' i) = l' (τ i) := by
    intro i
    rcases huniv3 i with rfl | rfl | rfl
    · rw [hτ0, hline0, hline_j₁, Submodule.map_span, Set.image_singleton]
      simp [hS0]
    · rw [hτ1, hline_j₁, hline_j₂, Submodule.map_span, Set.image_singleton]
      simp [hS1]
    · rw [hτ2, hline_j₂, hline0, Submodule.map_span, Set.image_singleton]
      simp [hS2]
  have hS_sym : S ∈ symGroup l' := mem_symGroup_of_exists_perm ⟨τ, hS_perm⟩
  let hl'_cf : IsAlgebraicCF l' := ⟨A', hA', hAl'⟩
  have hS_ndir : ¬ IsDirichletSymmetry hl'_cf S := by
    intro hdir
    rw [isDirichletSymmetry_iff] at hdir
    have h0 := (hdir.2 0).symm.trans (hS_perm 0)
    rw [hτ0] at h0
    exact hj₁_ne0 (hA'l'_span.injective h0).symm
  let w : Fin 3 → (Fin 3 → ℝ) := fun i ↦ ![1, (σ i) ωK, (σ i) ω'K]
  have hw_mem : ∀ i : Fin 3, w i ∈ l' i ∧ w i ≠ 0 := fun i ↦
    ⟨by rw [hline_eq i]; exact Submodule.subset_span rfl,
      fun h0 ↦ by simpa [w] using congr_fun h0 0⟩
  let b' := hA'l'_span.basisOfVectors w hw_mem
  have hb'_eq : ∀ i : Fin 3, b' i = w i := fun i ↦ by simp [b']
  have hw0 : w 0 = ![1, ω, ω'] := by simp [w, hσ0_ω, hσ0_ω']
  have hwj₁ : w j₁ = ![1, ω', ω''] := by simp [w, hσj₁_ω, hσj₁_ω']
  have hwj₂ : w j₂ = ![1, ω'', ω] := by simp [w, hσj₂_ω, hσj₂_ω']
  have hsum_w : b' 0 + b' 1 + b' 2 = w 0 + w j₁ + w j₂ := by
    rw [hb'_eq 0, hb'_eq 1, hb'_eq 2]
    rcases fin3_pair_cases hj₁_ne0 hj₂_ne0 hj₁_nej₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> abel
  have hfix : glLinearEquiv S (b' 0 + b' 1 + b' 2) = b' 0 + b' 1 + b' 2 := by
    rw [hsum_w, map_add, map_add, hw0, hwj₁, hwj₂, hS0, hS1, hS2]
    abel
  have hpos : ∀ i : Fin 3, 0 < b'.repr (b' 0 + b' 1 + b' 2) i := fun i ↦ by
    rw [map_add, map_add, b'.repr_self, b'.repr_self, b'.repr_self]
    fin_cases i <;> simp
  obtain ⟨x, hx_cf, hx_fix⟩ := exists_fixed_point_on_sail_of_eigenvec_one (by decide : 0 < 3)
    hl'_cf hS_sym hfix ⟨b', fun i ↦ by simpa [b'] using (hw_mem i).1, hpos⟩
  have hS_proper : IsProperSymmetry hl'_cf S :=
    (isProperSymmetry_iff hl'_cf S).mpr ⟨⟨hS_sym, hS_ndir⟩, x, hx_cf, hx_fix⟩
  refine ⟨X⁻¹ * S * X, ?_⟩
  have heqv := isProperSymmetry_mapLineFamily_iff hl X (X⁻¹ * S * X)
  have hconj : X * (X⁻¹ * S * X) * X⁻¹ = S := by group
  rw [hconj] at heqv
  exact heqv.mp hS_proper

/-- Proper palindromic symmetry criterion for algebraic 2-dimensional continued fractions
`CF(l₁, l₂, l₃) ∈ 𝔘₂` (with `l₀` spanned by `(1, α, β)`): `CF(l₁, l₂, l₃)` has a proper
palindromic symmetry if and only if there exist a cubic algebraic number `ω` and its distinct real
Galois conjugates `ω', ω''` (roots of an irreducible cubic polynomial over `ℚ`) such that
`(1, α, β) ~ (1, ω, ω')` and `ω + ω' + ω'' = 0` or `ω + ω' + ω'' = 1`; moreover, whenever either
condition holds, the cubic extension `ℚ(α, β)` is normal over `ℚ` (Proposition 3,
). -/
theorem hasProperPalindromicSymmetry_three_dim_iff
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {α β : ℝ} (hαβ : (![1, α, β] : Fin 3 → ℝ) ∈ l 0) :
    ((∃ G : Matrix.GeneralLinearGroup (Fin 3) ℤ, IsProperSymmetry hl G) ↔
      ∃ (ω ω' ω'' : ℝ) (p : Polynomial ℚ),
        Irreducible p ∧ p.natDegree = 3 ∧
        Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ Polynomial.aeval ω'' p = 0 ∧
        ω ≠ ω' ∧ ω ≠ ω'' ∧ ω' ≠ ω'' ∧
        VecEquiv ![1, α, β] ![1, ω, ω'] ∧ (ω + ω' + ω'' = 0 ∨ ω + ω' + ω'' = 1)) ∧
    ((∃ (ω ω' ω'' : ℝ) (p : Polynomial ℚ),
        Irreducible p ∧ p.natDegree = 3 ∧
        Polynomial.aeval ω p = 0 ∧ Polynomial.aeval ω' p = 0 ∧ Polynomial.aeval ω'' p = 0 ∧
        ω ≠ ω' ∧ ω ≠ ω'' ∧ ω' ≠ ω'' ∧
        VecEquiv ![1, α, β] ![1, ω, ω'] ∧ (ω + ω' + ω'' = 0 ∨ ω + ω' + ω'' = 1)) →
      Normal ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℝ))) :=
  ⟨⟨three_dim_forward hl hαβ, three_dim_backward hl hαβ⟩, three_dim_normal⟩

end Papers.arxiv_2205_15384
