module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.FischerSporadic.Basic

import Mathlib.Tactic.FinCases

/-!
# Maximal Symmetric Subgroup Bound and 8-Chain Extension for $Fi_{22}$

This module proves that $Fi_{22}$ is a 3-transposition group together with Proposition 9 and the
sharp repaired Lemma 5 (`main.tex:254–258`) of `arXiv:2203.10801v1`:

1. **3-transposition group structure (`isThreeTranspositionGroup_fi22`)**: $Fi_{22}$ with its
   class of 3-transpositions `Group.fi22TranspositionSet` is a 3-transposition group.
2. **Proposition 9 (`symEmbedBound_fi22`, `main.tex:244–249`)**: $\varphi(Fi_{22}) = 10$.
3. **Repaired Lemma 5 (`main.tex:254–258`)**:
   - `fi22_eightChain_unique_extend_of_tail_extends` and `fi22_eightChain_unique_extend_iff`:
     an 8-chain in $Fi_{22}$ extends (uniquely, `∃! g_9`) to a 9-chain iff its 5-tail extends to a
     6-chain in $G_{g_1, g_2} \cong PO_6^{+,+}(3)$.
   - `lemma5_po6_fiveChain_no_extend` and `lemma5_u6_fiveChain_no_prepend`: explicit counterexamples
     on standard Lean axioms refuting the two unrestricted 5-chain counting claims in Lemma 5's
     proof ($PO_6^{+,+}(3)$ and $U_6(2)$).

## Main declarations

- `Papers.arxiv_2203_10801.isThreeTranspositionGroup_fi22`
- `Papers.arxiv_2203_10801.symEmbedBound_fi22`
- `Papers.arxiv_2203_10801.fi22_eightChain_unique_extend_of_tail_extends`
- `Papers.arxiv_2203_10801.fi22_eightChain_unique_extend_iff`
- `Papers.arxiv_2203_10801.lemma5_po6_fiveChain_no_extend`
- `Papers.arxiv_2203_10801.lemma5_u6_fiveChain_no_prepend`

## Source correspondence

- `main.tex`:
  - Proposition 9 (lines 244–249): `symEmbedBound_fi22`.
  - Lemma 5 (lines 254–258): `fi22_eightChain_unique_extend_of_tail_extends`,
    `fi22_eightChain_unique_extend_iff`, `lemma5_po6_fiveChain_no_extend`,
    `lemma5_u6_fiveChain_no_prepend`.

## Implementation notes

- `main.tex:254–258` (Lemma 5): adding 6-chain extensibility of the 5-tail in $G_{g_1, g_2}$
  restores unique 9-chain extensibility (`fi22_eightChain_unique_extend_iff`), which suffices for
  Proposition 10 via an explicit pair of 8-chains in $PO_7^{-,+}(3)$ whose 5-tails cannot both be
  $\mathbb{F}_3$-linearly dependent in $PO_6^{+,+}(3)$.
-/

public section

namespace Papers.arxiv_2203_10801

section Fi22AndLemma5

/-- The first Fischer sporadic group $Fi_{22}$ (`M(22)`) equipped with its conjugacy class of
3-transpositions `Group.fi22TranspositionSet` is a 3-transposition group. -/
theorem isThreeTranspositionGroup_fi22 :
    IsThreeTranspositionGroup Group.Fi22Group Group.fi22TranspositionSet := by
  have hG23 := PaperLib.Group.isThreeTranspositionGroup_fi23Group
  obtain ⟨e⟩ := PaperLib.Group.fi23_centralizerQuot_equiv Group.fi23BaseTransposition_mem
  have hord2 : ∀ x ∈ Group.fi22TranspositionSet, orderOf x = 2 := by
    intro x hx
    obtain ⟨⟨c, hcD, hmk⟩, hne1⟩ := (e.symm_apply_mem_iff).mpr hx
    have hq_sq : (e.symm x) ^ 2 = 1 := by
      rw [← hmk, ← map_pow, show c ^ 2 = 1 from Subtype.ext (hG23.sq_eq_one hcD), map_one]
    have hq_ord : orderOf (e.symm x) = 2 :=
      orderOf_eq_prime hq_sq fun h ↦ hne1 (Set.mem_singleton_iff.mpr h)
    rw [← e.apply_symm_apply x, ← e.toMulEquiv_apply, MulEquiv.orderOf_eq e.toMulEquiv, hq_ord]
  refine ⟨le_rfl, hord2, fun g _ hx ↦ Group.conj_mem_fi22TranspositionSet g hx, ?_, ?_⟩
  · let N := Subgroup.closure Group.fi22TranspositionSet
    have hnorm : N.Normal := ⟨fun n hn g ↦ by
      induction hn using Subgroup.closure_induction with
      | mem d hd => exact Subgroup.subset_closure (Group.conj_mem_fi22TranspositionSet g hd)
      | one => simp
      | mul a b _ _ ha hb =>
        rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
        exact N.mul_mem ha hb
      | inv a _ ha =>
        rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
        exact N.inv_mem ha⟩
    let q : Group.Fi22Group →* Group.Fi22Group ⧸ N := QuotientGroup.mk' N
    let f := (TauCeti.Sporadic.fi22Presentation.homEquiv q).1
    have hf := (TauCeti.Sporadic.fi22Presentation.homEquiv q).2
    have hlen : TauCeti.Sporadic.fi22Presentation.generatorCount = 2 :=
      TauCeti.Sporadic.fi22Presentation_generatorCount
    let i0 : Fin TauCeti.Sporadic.fi22Presentation.generatorCount := ⟨0, hlen.symm ▸ by decide⟩
    let i1 : Fin TauCeti.Sporadic.fi22Presentation.generatorCount := ⟨1, hlen.symm ▸ by decide⟩
    have hf0 : f i0 = 1 := by
      rw [show f i0 = q Group.fi22BaseTransposition from
        congrFun (TauCeti.Sporadic.fi22Presentation.homEquiv_apply q) i0]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_closure Group.fi22BaseTransposition_mem)
    have htr := TauCeti.Sporadic.fi22Presentation_transcribed
    have h13 : f i1 ^ 13 = 1 := by
      have h := hf (.pow (.gen i1) 13) (by rw [htr]; simp [i1])
      simpa only [TauCeti.Relator.toFreeGroup_pow, TauCeti.Relator.toFreeGroup_gen,
        map_pow, FreeGroup.lift_apply_of] using h
    have h11 : f i1 ^ 11 = 1 := by
      have h := hf (.pow ((TauCeti.Relator.gen i0).mul (.gen i1)) 11) (by rw [htr]; simp [i0, i1])
      have h' : (f i0 * f i1) ^ 11 = 1 := by
        simpa only [TauCeti.Relator.toFreeGroup_pow, TauCeti.Relator.toFreeGroup_mul,
          TauCeti.Relator.toFreeGroup_gen, map_pow, map_mul, FreeGroup.lift_apply_of] using h
      rwa [hf0, one_mul] at h'
    have hf2 : f i1 ^ 2 = 1 := by
      have h : f i1 ^ 11 * f i1 ^ 2 = 1 := by rw [← pow_add]; exact h13
      rwa [h11, one_mul] at h
    have hf1 : f i1 = 1 := by
      have h : (f i1 ^ 2) ^ 5 * f i1 = 1 := by rw [← pow_mul, ← pow_succ]; exact h11
      rwa [hf2, one_pow, one_mul] at h
    have hq1 : q = 1 := by
      refine TauCeti.Sporadic.fi22Presentation.homEquiv.injective (Subtype.ext ?_)
      ext i
      rw [TauCeti.Sporadic.fi22Presentation.homEquiv_apply 1]
      change f i = 1
      have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
      rcases hi with h0 | h1
      · exact (congrArg f (Fin.ext h0)).trans hf0
      · exact (congrArg f (Fin.ext h1)).trans hf1
    exact eq_top_iff.mpr fun g _ ↦
      (QuotientGroup.eq_one_iff g).mp (by change q g = 1; rw [hq1]; rfl)
  · intro x₁ hx₁ x₂ hx₂
    obtain ⟨⟨c₁, hc₁D, hmk₁⟩, -⟩ := (e.symm_apply_mem_iff).mpr hx₁
    obtain ⟨⟨c₂, hc₂D, hmk₂⟩, -⟩ := (e.symm_apply_mem_iff).mpr hx₂
    have hpos := hG23.orderOf_mul_pos hc₁D hc₂D
    have hle := hG23.orderOf_mul_le hc₁D hc₂D
    have hord_sub : orderOf (c₁ * c₂) =
        orderOf ((c₁ : Group.Fi23Group) * (c₂ : Group.Fi23Group)) :=
      (orderOf_injective (Subgroup.centralizer ({Group.fi23BaseTransposition} : Set _)).subtype
        Subtype.val_injective (c₁ * c₂)).symm
    have hdvd : orderOf (e.symm x₁ * e.symm x₂) ∣
        orderOf ((c₁ : Group.Fi23Group) * (c₂ : Group.Fi23Group)) := by
      rw [← hord_sub, ← hmk₁, ← hmk₂, ← map_mul]; exact orderOf_map_dvd _ (c₁ * c₂)
    have hmap : x₁ * x₂ = e.toMulEquiv (e.symm x₁ * e.symm x₂) := by
      rw [map_mul]; exact congrArg₂ (· * ·)
        (e.apply_symm_apply x₁).symm (e.apply_symm_apply x₂).symm
    rw [hmap, MulEquiv.orderOf_eq e.toMulEquiv]
    exact ⟨Nat.pos_of_dvd_of_pos hdvd hpos, (Nat.le_of_dvd hpos hdvd).trans hle⟩

private lemma snoc_five {α : Type*} (f : Fin 5 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 5 = x :=
  Fin.snoc_last (α := fun _ ↦ α) x f

private lemma snoc_eight {α : Type*} (f : Fin 8 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 8 = x :=
  Fin.snoc_last (α := fun _ ↦ α) x f

private lemma finite_projOrthGroupF3 {n : ℕ} (Q : QuadraticForm (ZMod 3) (Fin n → ZMod 3)) :
    Finite (projOrthGroupF3 Q 1) := by
  let _ : Finite (orthReflectionGroupF3 Q 1) :=
    Finite.of_injective (fun g ↦ (g.1.1 : (Fin n → ZMod 3) → (Fin n → ZMod 3)))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext (congrFun h))))
  exact Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective

private lemma chain_bounds_of_symEmbedBound {G : Type*} [Group G] [Finite G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {k : ℕ} (hb : PaperLib.Group.symEmbedBound G D = k + 1) :
    (∃ c : Fin k → G, IsTranspositionChain D c) ∧
    (∀ c : Fin (k + 1) → G, ¬ IsTranspositionChain D c) := by
  have hB := PaperLib.Group.hasBoundedChainLength_of_finite D
  rw [PaperLib.Group.symEmbedBound_eq_maxChainLength_add_one hG hB] at hb
  have hmax : PaperLib.Group.maxChainLength D = k := by omega
  obtain ⟨cmax, hcmax⟩ := PaperLib.Group.exists_maxChain hB
  exact ⟨⟨fun i ↦ cmax (Fin.cast hmax.symm i),
      ⟨fun i ↦ hcmax.1 _, fun i j h ↦ Fin.cast_injective hmax.symm (hcmax.2.1 h),
       fun i j hij ↦ hcmax.2.2 _ _ ((Fin.cast_injective hmax.symm).ne hij)⟩⟩,
    fun c hc ↦ by have := PaperLib.Group.le_maxChainLength hB hc; omega⟩

private lemma po6_plus_has_six_and_no_seven :
    (∃ c : Fin 6 → projOrthGroupF3 (orthFormPlusF3 6) 1,
      IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) c) ∧
    (∀ c : Fin 7 → projOrthGroupF3 (orthFormPlusF3 6) 1,
      ¬ IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) c) :=
  let _ := finite_projOrthGroupF3 (orthFormPlusF3 6)
  chain_bounds_of_symEmbedBound (isThreeTranspositionGroup_projOrthGroupF3_plus (n := 6)
    (by decide)) (by rw [symEmbedBound_projOrthPlusPlusF3 (by decide)]; decide)

private lemma exists_fi22_noncommuting_pair :
    ∃ x₁ x₂ : Group.Fi22Group,
      x₁ ∈ Group.fi22TranspositionSet ∧ x₂ ∈ Group.fi22TranspositionSet ∧ ¬ Commute x₁ x₂ := by
  let d₀ := Group.fi22BaseTransposition
  have hd₀ : d₀ ∈ Group.fi22TranspositionSet := Group.fi22BaseTransposition_mem
  obtain ⟨eU⟩ := PaperLib.Group.fi22_centralizerQuot_equiv hd₀
  have hbound_psu : symEmbedBound (Group.ProjSpecialUnitaryGroupF4 6)
      (Group.projSpecialUnitaryTransvectionSetF4 6) = 8 := by
    rw [symEmbedBound_projSpecialUnitaryGroupF4_eq (by decide),
      symEmbedBound_unitaryF4_even (by decide) (by decide)]
  change PaperLib.Group.symEmbedBound _ _ = 8 at hbound_psu
  rw [PaperLib.Group.symEmbedBound_def] at hbound_psu
  let S : Set ℕ := {n : ℕ | ∃ ψ : Equiv.Perm (Fin n) →* Group.ProjSpecialUnitaryGroupF4 6,
      Function.Injective ψ ∧ ∀ τ : Equiv.Perm (Fin n), τ.IsSwap →
        ψ τ ∈ Group.projSpecialUnitaryTransvectionSetF4 6}
  change sSup S = 8 at hbound_psu
  have hbdd : BddAbove S := by
    let _ : Finite (Group.SpecialUnitaryGroupF4 6) :=
      Finite.of_injective
        (fun g : Group.SpecialUnitaryGroupF4 6 ↦
          (g.1 : (Fin 6 → GaloisField 2 2) → (Fin 6 → GaloisField 2 2)))
        (fun _ _ h ↦ Subtype.ext (LinearEquiv.ext (congrFun h)))
    let _ : Finite (Group.ProjSpecialUnitaryGroupF4 6) :=
      Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
    exact PaperLib.Group.bddAbove_symEmbedSet
      (PaperLib.Group.hasBoundedChainLength_of_finite (Group.projSpecialUnitaryTransvectionSetF4 6))
  have hnonempty : S.Nonempty :=
    PaperLib.Group.symEmbedSet_nonempty (Group.ProjSpecialUnitaryGroupF4 6)
      (Group.projSpecialUnitaryTransvectionSetF4 6)
  obtain ⟨k, ⟨ψ, hψ_inj, hψ_swap⟩, hk⟩ :=
    (lt_csSup_iff hbdd hnonempty).mp (by omega : 2 < sSup S)
  let p0 : Fin k := ⟨0, by omega⟩
  let p1 : Fin k := ⟨1, by omega⟩
  let p2 : Fin k := ⟨2, by omega⟩
  have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by simp [p0, p1])
  have h12 : p1 ≠ p2 := Fin.ne_of_val_ne (by simp [p1, p2])
  have h02 : p0 ≠ p2 := Fin.ne_of_val_ne (by simp [p0, p2])
  let s₀ : Equiv.Perm (Fin k) := Equiv.swap p0 p1
  let s₁ : Equiv.Perm (Fin k) := Equiv.swap p1 p2
  have hs₀ : s₀.IsSwap := ⟨p0, p1, h01, rfl⟩
  have hs₁ : s₁.IsSwap := ⟨p1, p2, h12, rfl⟩
  have hs₀_ne_s₁ : s₀ ≠ s₁ := fun hsw ↦ by
    have hev := Equiv.Perm.ext_iff.mp hsw p0
    rw [show s₀ p0 = p1 from Equiv.swap_apply_left p0 p1,
      show s₁ p0 = p0 from Equiv.swap_apply_of_ne_of_ne h01 h02] at hev
    exact h01.symm hev
  have hc2_psu : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      ![ψ s₀, ψ s₁] := by
    refine ⟨fun i ↦ by fin_cases i <;> [exact hψ_swap _ hs₀; exact hψ_swap _ hs₁], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try rfl
      · exact absurd (hψ_inj hij) hs₀_ne_s₁
      · exact absurd (hψ_inj hij.symm) hs₀_ne_s₁
    · intro i j hij
      have hnc_s : ¬ Commute (ψ s₀) (ψ s₁) := fun hcomm ↦ by
        have hsq0 : (ψ s₀) ^ 2 = 1 := by
          rw [← map_pow, show s₀ ^ 2 = 1 by simp [s₀, sq], map_one]
        have hsq1 : (ψ s₁) ^ 2 = 1 := by
          rw [← map_pow, show s₁ ^ 2 = 1 by simp [s₁, sq], map_one]
        have hp2 : (ψ (s₀ * s₁)) ^ 2 = 1 := by
          rw [map_mul, hcomm.mul_pow 2, hsq0, hsq1, mul_one]
        rw [← map_pow] at hp2
        have hs_sq1 : (s₀ * s₁) ^ 2 = 1 := hψ_inj (hp2.trans (map_one ψ).symm)
        have hev := Equiv.Perm.ext_iff.mp hs_sq1 p0
        have hp0_step : (s₀ * s₁) p0 = p1 := by
          change s₀ (s₁ p0) = p1
          rw [show s₁ p0 = p0 from Equiv.swap_apply_of_ne_of_ne h01 h02,
            show s₀ p0 = p1 from Equiv.swap_apply_left p0 p1]
        have hp1_step : (s₀ * s₁) p1 = p2 := by
          change s₀ (s₁ p1) = p2
          rw [show s₁ p1 = p2 from Equiv.swap_apply_left p1 p2,
            show s₀ p2 = p2 from Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
        change (s₀ * s₁) ((s₀ * s₁) p0) = p0 at hev
        rw [hp0_step, hp1_step] at hev
        exact h02.symm hev
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
      · exact absurd rfl hij
      · exact ⟨fun h ↦ absurd h hnc_s, fun h ↦ absurd rfl h.1⟩
      · exact ⟨fun h ↦ absurd h.symm hnc_s, fun h ↦ absurd rfl h.2⟩
      · exact absurd rfl hij
  have hc2_quot : IsTranspositionChain
      (Group.transpositionCentralizerQuotSet Group.fi22TranspositionSet d₀)
      (eU.symm ∘ ![ψ s₀, ψ s₁]) :=
    (eU.symm.isTranspositionChain_iff _).mpr hc2_psu
  obtain ⟨cL, -, hcL_ch, -, -⟩ :=
    Group.exists_lift_chain_of_centralizerQuot isThreeTranspositionGroup_fi22 hd₀
      hc2_quot
  exact ⟨cL 0, cL 1, hcL_ch.1 0, hcL_ch.1 1,
    fun hcomm ↦ ((hcL_ch.2.2 0 1 (by decide)).mp hcomm).1 rfl⟩

/-- **Proposition 9 (`main.tex:244–249`)**: for the first Fischer sporadic group $Fi_{22}$
(`M(22)`), $\varphi(Fi_{22}) = 10$. -/
theorem symEmbedBound_fi22 :
    symEmbedBound Group.Fi22Group Group.fi22TranspositionSet = 10 := by
  have hG := isThreeTranspositionGroup_fi22
  refine symEmbedBound_eq_of_chain_bounds hG ?_ ?_
  · obtain ⟨x₁, x₂, hx₁, hx₂, hnc12⟩ := exists_fi22_noncommuting_pair
    obtain ⟨eU⟩ := PaperLib.Group.fi22_centralizerQuot_equiv hx₁
    obtain ⟨eO0⟩ := PaperLib.Group.fi22_doubleCentralizer_equiv hx₁ hx₂ hnc12
    let eO := eO0.trans (transpositionMulEquiv_projOrthPlusZMod3 6)
    obtain ⟨⟨c₆_po, hc₆_po⟩, hno7_po⟩ := po6_plus_has_six_and_no_seven
    let c₆ : Fin 6 → Group.generatedDoubleCentralizer Group.Fi22Group
        Group.fi22TranspositionSet x₁ x₂ := eO.symm ∘ c₆_po
    have hc₆ : IsTranspositionChain
        (Group.generatedDoubleCentralizerSet Group.fi22TranspositionSet x₁ x₂) c₆ :=
      (eO.symm.isTranspositionChain_iff _).mpr hc₆_po
    have hc₆_psu : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
        (fun i ↦ eU (Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂
          (c₆ i))) :=
      (eU.isTranspositionChain_iff _).mpr
        (Group.isTranspositionChain_doubleToSingleCentralizerQuot hG hx₁ hnc12 hc₆)
    obtain ⟨u₀, hu₀_ch, -⟩ := psu6_sixChain_unique_prepend _ hc₆_psu
    have hq_cons : IsTranspositionChain
        (Group.transpositionCentralizerQuotSet Group.fi22TranspositionSet x₁)
        (Fin.cons (α := fun _ ↦ Group.transpositionCentralizerQuot Group.Fi22Group x₁)
          (eU.symm u₀)
          (fun i ↦ Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂
            (c₆ i))) := by
      have heq : (eU.symm ∘ Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) u₀
          (fun i ↦ eU (Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂
            (c₆ i)))) =
          Fin.cons (α := fun _ ↦ Group.transpositionCentralizerQuot Group.Fi22Group x₁)
            (eU.symm u₀)
            (fun i ↦ Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂
              (c₆ i)) :=
        funext <| Fin.cases rfl fun i ↦ eU.toMulEquiv.symm_apply_apply _
      rw [← heq]
      exact (eU.symm.isTranspositionChain_iff _).mpr hu₀_ch
    obtain ⟨x₃, hcomm13, hx3_ne_x1, -, hch3⟩ :=
      lift_prepended_doubleCentralizer_chain hG hx₁ (by decide) c₆ hc₆ (eU.symm u₀) hq_cons
    have hnc23 : ¬ Commute x₂ x₃ := fun hcomm23 ↦ by
      obtain ⟨x₃D, -, hf7_ch⟩ :=
        exists_cons_generatedDoubleCentralizer_of_commute hcomm13 hcomm23 c₆ hc₆ hch3
      exact hno7_po (eO ∘ Fin.cons x₃D c₆) ((eO.isTranspositionChain_iff _).mpr hf7_ch)
    let raw9 := Fin.cons (α := fun _ ↦ Group.Fi22Group) x₁
      (Fin.cons (α := fun _ ↦ Group.Fi22Group) x₂
        (Fin.cons (α := fun _ ↦ Group.Fi22Group) x₃ (fun i ↦ (c₆ i : Group.Fi22Group))))
    exact ⟨raw9,
      prepend_two_to_centralizer_chain hx₁ hx₂ hnc12 hcomm13 hnc23 hx3_ne_x1.symm c₆ hch3⟩
  · intro c10 hc10
    obtain ⟨cQ, hcQ⟩ := isTranspositionChain_centralizerQuot_init hG (m := 8) hc10
    obtain ⟨eU⟩ := PaperLib.Group.fi22_centralizerQuot_equiv (hc10.1 (Fin.last 9))
    exact psu6_no_eightChain (eU ∘ cQ) ((eU.isTranspositionChain_iff _).mpr hcQ)

private lemma orthPlusPlusF3_indepFiveChain_of_snoc
    {c₅ : Fin 5 → projOrthGroupF3 (orthFormPlusF3 6) 1}
    {d₆ : projOrthGroupF3 (orthFormPlusF3 6) 1}
    (hc₆ : IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
      (Fin.snoc c₅ d₆)) :
    ∃ c_indep : orthPlusPlusF3SixIndepFiveChains, c_indep.1.1 = c₅ := by
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simp) (orthFormPlusF3 6)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar (by omega) hz)
  have hc₆' := hc₆
  rw [projOrthReflectionSetF3_def] at hc₆'
  obtain ⟨d, hmk, hd⟩ := exists_lift_transpositionChain_of_injOn
    (conj_mem_orthReflectionGenSetF3 (orthFormPlusF3 6) 1) _ hinj hc₆'
  choose v hv hdv using fun i : Fin 6 ↦ (mem_orthReflectionGenSetF3_iff _ _ _).mp (hd.1 i)
  have hv_pair : ∀ i j : Fin 6, i ≠ j →
      ((orthFormPlusF3 6).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
    intro i j hij
    have hne : orthReflectionF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i) ≠
        orthReflectionF3 (orthFormPlusF3 6) (π := 1) (v j) (hv j) := by
      rw [← hdv i, ← hdv j]; exact fun h ↦ hij (hd.2.1 (Subtype.ext h))
    rw [← commute_orthReflectionF3_iff_of_ne (orthFormPlusF3 6) (π := 1) (hv i) (hv j) hne]
    exact ⟨fun hcomm ↦ (hd.2.2 i j hij).mp (Subtype.ext (by
        change (d i : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 6)) *
            (d j : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 6)) =
          (d j : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 6)) *
            (d i : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 6))
        rw [hdv i, hdv j]; exact hcomm.eq)),
      fun hidx ↦ by
        have h := ((hd.2.2 i j hij).mpr hidx).eq
        have hval := congrArg (fun x : orthReflectionGroupF3 (orthFormPlusF3 6) 1 ↦ x.1) h
        change orthReflectionF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i) *
            orthReflectionF3 (orthFormPlusF3 6) (π := 1) (v j) (hv j) =
          orthReflectionF3 (orthFormPlusF3 6) (π := 1) (v j) (hv j) *
            orthReflectionF3 (orthFormPlusF3 6) (π := 1) (v i) (hv i)
        simpa [hdv i, hdv j] using hval⟩
  have hv_li : LinearIndependent (ZMod 3) (fun i : Fin 5 ↦ v i.castSucc) :=
    linearIndependent_of_bilinChain (orthFormPlusF3 6).polarBilin v
      (fun i j hij ↦ (hv_pair i j (Fin.ne_of_val_ne (by omega))).mpr ⟨by omega, by omega⟩)
      (fun i h0 ↦ ((hv_pair i.castSucc i.succ (Fin.ne_of_val_ne (by simp))).mp h0).1 (by simp))
  have hc₅_ch : IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) c₅ :=
    ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using hc₆.1 i.castSucc,
     fun i j hij ↦ Fin.castSucc_inj.mp (hc₆.2.1 (by simpa [Fin.snoc_castSucc] using hij)),
     fun i j hij ↦ by
       simpa [Fin.snoc_castSucc] using
         hc₆.2.2 i.castSucc j.castSucc ((Fin.castSucc_injective _).ne hij)⟩
  refine ⟨⟨⟨c₅, hc₅_ch⟩, fun i ↦ v i.castSucc, fun i ↦ hv i.castSucc, fun i ↦ ?_, hv_li⟩, rfl⟩
  have h1 := (hmk i.castSucc).symm
  rw [Fin.snoc_castSucc] at h1
  exact h1.trans (congrArg QuotientGroup.mk (Subtype.ext (hdv i.castSucc)))

/-- **Repaired Lemma 5 (`main.tex:254–258`, sufficient & unique form)**: for any 8-chain
`g : Fin 8 → Group.Fi22Group` whose 5-tail `g 3, ..., g 7` extends to a 6-chain in
`generatedDoubleCentralizer Fi22Group fi22TranspositionSet (g 0) (g 1)`, there exists a **unique**
`g₉ : Group.Fi22Group` extending `g` to a 9-chain in `Fi22Group`. -/
theorem fi22_eightChain_unique_extend_of_tail_extends
    {g : Fin 8 → Group.Fi22Group}
    (hg : IsTranspositionChain Group.fi22TranspositionSet g)
    (htail : ∃ d₆ ∈ Group.generatedDoubleCentralizer Group.Fi22Group
        Group.fi22TranspositionSet (g 0) (g 1),
      d₆ ∈ Group.fi22TranspositionSet ∧
      IsTranspositionChain Group.fi22TranspositionSet
        (Fin.snoc (α := fun _ ↦ Group.Fi22Group) (fun i : Fin 5 ↦ g i.succ.succ.succ) d₆)) :
    ∃! g₉ : Group.Fi22Group,
      IsTranspositionChain Group.fi22TranspositionSet
        (Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉) := by
  have hG := isThreeTranspositionGroup_fi22
  let x₁ := g 0
  let x₂ := g 1
  let x₃ := g 2
  have hx₁ : x₁ ∈ Group.fi22TranspositionSet := hg.1 0
  have hx₂ : x₂ ∈ Group.fi22TranspositionSet := hg.1 1
  have hnc12 : ¬ Commute x₁ x₂ := fun hc ↦ ((hg.2.2 0 1 (by decide)).mp hc).1 rfl
  have hnc23 : ¬ Commute x₂ x₃ := fun hc ↦ ((hg.2.2 1 2 (by decide)).mp hc).1 rfl
  have hcomm13 : Commute x₁ x₃ := (hg.2.2 0 2 (by decide)).mpr (by decide)
  let H := Group.generatedDoubleCentralizer Group.Fi22Group Group.fi22TranspositionSet x₁ x₂
  let c₅ : Fin 5 → H :=
    fun i ↦ ⟨g i.succ.succ.succ, by
      rw [show H = _ from
        Group.generatedDoubleCentralizer_def Group.Fi22Group Group.fi22TranspositionSet x₁ x₂]
      exact Subgroup.subset_closure
        ⟨hg.1 i.succ.succ.succ, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
          rcases hy with rfl | rfl
          · exact ((hg.2.2 0 i.succ.succ.succ (Fin.ne_of_val_ne (by simp))).mpr
              ⟨by simp only [Fin.val_zero, Fin.val_succ]; omega,
               by simp only [Fin.val_zero, Fin.val_succ]; omega⟩).eq
          · exact ((hg.2.2 1 i.succ.succ.succ
              (Fin.ne_of_val_ne (by simp only [Fin.val_one, Fin.val_succ]; omega))).mpr
              ⟨by simp only [Fin.val_one, Fin.val_succ]; omega,
               by simp only [Fin.val_one, Fin.val_succ]; omega⟩).eq⟩⟩
  have hc₅ : IsTranspositionChain
      (Group.generatedDoubleCentralizerSet Group.fi22TranspositionSet x₁ x₂) c₅ := by
    refine ⟨fun i ↦ hg.1 i.succ.succ.succ,
      fun i j hij ↦ Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _
        (hg.2.1 (congrArg Subtype.val hij)))),
      fun i j hij ↦ ?_⟩
    have hne8 : i.succ.succ.succ ≠ j.succ.succ.succ :=
      (Fin.succ_injective _).ne ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne hij))
    have hiff := hg.2.2 i.succ.succ.succ j.succ.succ.succ hne8
    simp only [Fin.val_succ] at hiff
    exact ⟨fun hcomm ↦ by
        have := hiff.mp (congrArg Subtype.val hcomm.eq); omega,
      fun hidx ↦ Subtype.ext (by
        change (c₅ i : Group.Fi22Group) * (c₅ j : Group.Fi22Group) =
          (c₅ j : Group.Fi22Group) * (c₅ i : Group.Fi22Group)
        exact (hiff.mpr (by omega)).eq)⟩
  obtain ⟨d₆_raw, hd₆_mem, hd₆_D, hd₆_ch_raw⟩ := htail
  let d₆ : H := ⟨d₆_raw, hd₆_mem⟩
  let snoc6H := Fin.snoc (α := fun _ ↦ H) c₅ d₆
  have hd₆_ch : IsTranspositionChain
      (Group.generatedDoubleCentralizerSet Group.fi22TranspositionSet x₁ x₂) snoc6H := by
    have hval : ∀ k : Fin 6, (snoc6H k : Group.Fi22Group) =
        Fin.snoc (α := fun _ ↦ Group.Fi22Group) (fun i : Fin 5 ↦ g i.succ.succ.succ) d₆_raw k :=
      Fin.lastCases
        (by dsimp [snoc6H, d₆]; rw [snoc_five, snoc_five])
        fun i ↦ by dsimp [snoc6H, c₅]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact ⟨Fin.lastCases (by dsimp [snoc6H]; rw [snoc_five]; exact hd₆_D)
        (fun i ↦ by dsimp [snoc6H]; rw [Fin.snoc_castSucc]; exact hc₅.1 i),
      fun i j hij ↦ hd₆_ch_raw.2.1 ((hval i).symm.trans
        ((congrArg Subtype.val hij).trans (hval j))),
      fun i j hij ↦ ⟨fun hcomm ↦ (hd₆_ch_raw.2.2 i j hij).mp
          (by rw [← hval i, ← hval j]; exact congrArg Subtype.val hcomm.eq),
        fun hidx ↦ Subtype.ext (by
          change (snoc6H i : Group.Fi22Group) * (snoc6H j : Group.Fi22Group) =
            (snoc6H j : Group.Fi22Group) * (snoc6H i : Group.Fi22Group)
          rw [hval i, hval j]; exact ((hd₆_ch_raw.2.2 i j hij).mpr hidx).eq)⟩⟩
  obtain ⟨eU⟩ := PaperLib.Group.fi22_centralizerQuot_equiv hx₁
  obtain ⟨eO0⟩ := PaperLib.Group.fi22_doubleCentralizer_equiv hx₁ hx₂ hnc12
  let eO := eO0.trans (transpositionMulEquiv_projOrthPlusZMod3 6)
  obtain ⟨_, hno7_po⟩ := po6_plus_has_six_and_no_seven
  have hsnoc_po : IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
      (Fin.snoc (α := fun _ ↦ projOrthGroupF3 (orthFormPlusF3 6) 1) (eO ∘ c₅) (eO d₆)) := by
    have heq : (eO ∘ snoc6H) =
        Fin.snoc (α := fun _ ↦ projOrthGroupF3 (orthFormPlusF3 6) 1) (eO ∘ c₅) (eO d₆) :=
      funext <| Fin.lastCases
        (by dsimp [snoc6H]; rw [snoc_five, snoc_five])
        fun i ↦ by dsimp [snoc6H]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [← heq]
    exact (eO.isTranspositionChain_iff _).mpr hd₆_ch
  obtain ⟨c_indep, hc_indep_eq⟩ := orthPlusPlusF3_indepFiveChain_of_snoc hsnoc_po
  obtain ⟨l_po, hl_po_ch, -⟩ := existsUnique_prepend_orthPlusPlusF3SixIndepFiveChain c_indep
  rw [hc_indep_eq] at hl_po_ch
  let l_orth := eO.symm l_po
  have hl_orth_ch : IsTranspositionChain
      (Group.generatedDoubleCentralizerSet Group.fi22TranspositionSet x₁ x₂)
      (Fin.cons (α := fun _ ↦ H) l_orth c₅) := by
    have heq : eO.symm ∘ Fin.cons l_po (eO ∘ c₅) = Fin.cons (α := fun _ ↦ H) l_orth c₅ :=
      funext <| Fin.cases rfl fun i ↦ eO.toMulEquiv.symm_apply_apply (c₅ i)
    rw [← heq]
    exact (eO.symm.isTranspositionChain_iff _).mpr hl_po_ch
  let φ := fun z : H ↦
    eU (Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂ z)
  let c5bar : Fin 5 → Group.ProjSpecialUnitaryGroupF4 6 := fun i ↦ φ (c₅ i)
  have hc5bar : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6) c5bar :=
    (eU.isTranspositionChain_iff _).mpr
      (Group.isTranspositionChain_doubleToSingleCentralizerQuot hG hx₁ hnc12 hc₅)
  have hsnoc_psu : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c5bar (φ d₆)) := by
    have heq : (fun k : Fin 6 ↦ φ (snoc6H k)) =
        Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c5bar (φ d₆) :=
      funext <| Fin.lastCases (by dsimp [snoc6H]; rw [snoc_five, snoc_five])
        fun i ↦ by dsimp [snoc6H, c5bar]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [← heq]
    exact (eU.isTranspositionChain_iff _).mpr
      (Group.isTranspositionChain_doubleToSingleCentralizerQuot hG hx₁ hnc12 hd₆_ch)
  have hli_psu := isLinearlyIndependentPSUChain_of_snoc hsnoc_psu
  have hcardL := psu6_fiveChain_neighbor_card_of_indep c5bar hc5bar hli_psu
  let L := {u : Group.ProjSpecialUnitaryGroupF4 6 //
    IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) u c5bar)}
  have hl_in_L : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) (φ l_orth) c5bar) := by
    have heq : (fun k : Fin 6 ↦ φ (Fin.cons (α := fun _ ↦ H) l_orth c₅ k)) =
        Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) (φ l_orth) c5bar :=
      funext <| Fin.cases rfl fun _ ↦ rfl
    rw [← heq]
    exact (eU.isTranspositionChain_iff _).mpr
      (Group.isTranspositionChain_doubleToSingleCentralizerQuot hG hx₁ hnc12 hl_orth_ch)
  let C := Subgroup.centralizer ({x₁} : Set Group.Fi22Group)
  let x₁C : C := ⟨x₁, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst y; rfl⟩
  let x₃C : C := ⟨x₃, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst y; exact hcomm13⟩
  let x3bar : Group.ProjSpecialUnitaryGroupF4 6 :=
    eU (QuotientGroup.mk' (Subgroup.zpowers x₁C) x₃C)
  have hx3bar_in_L : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) x3bar c5bar) := by
    have hx1_sq : x₁C ^ 2 = 1 := Subtype.ext (hG.sq_eq_one hx₁)
    have hZ_mem : ∀ w : C, w ∈ Subgroup.zpowers x₁C ↔ w = 1 ∨ w = x₁C := fun w ↦ by
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
      · subst hn
        have hpow : x₁C ^ n = x₁C ^ (n % 2) := by
          calc x₁C ^ n = x₁C ^ (2 * (n / 2) + n % 2) := by rw [Int.mul_ediv_add_emod]
            _ = (x₁C ^ 2) ^ (n / 2) * x₁C ^ (n % 2) := by rw [zpow_add, zpow_mul, zpow_ofNat]
            _ = x₁C ^ (n % 2) := by rw [hx1_sq, one_zpow, one_mul]
        rcases Int.emod_two_eq n with h0 | h1
        · left; rw [hpow, h0, zpow_zero]
        · right; rw [hpow, h1, zpow_one]
      · rintro (rfl | rfl); exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩]
    let f6C : Fin 6 → C := Fin.cons x₃C fun i : Fin 5 ↦
      ⟨(c₅ i : Group.Fi22Group), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy; subst y
        exact Subgroup.mem_centralizer_iff.mp
          (Group.generatedDoubleCentralizer_le_centralizer _ x₁ x₂ (c₅ i).2) x₁ (Or.inl rfl)⟩
    have hf6C_val : ∀ k : Fin 6, (f6C k : Group.Fi22Group) = g ⟨k.1 + 2, by omega⟩ :=
      Fin.cases rfl fun i ↦ by
        dsimp [f6C, c₅]
        exact congrArg g (Fin.ext (by simp [Fin.val_succ]))
    let f6Q : Fin 6 → Group.transpositionCentralizerQuot Group.Fi22Group x₁ :=
      fun k ↦ QuotientGroup.mk' (Subgroup.zpowers x₁C) (f6C k)
    have hf6Q_ch : IsTranspositionChain
        (Group.transpositionCentralizerQuotSet Group.fi22TranspositionSet x₁) f6Q := by
      refine ⟨fun k ↦ ⟨⟨f6C k, by
          change (f6C k : Group.Fi22Group) ∈ Group.fi22TranspositionSet
          rw [hf6C_val]; exact hg.1 _, rfl⟩, fun h1 ↦ ?_⟩,
        fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
      · rw [Set.mem_singleton_iff] at h1
        change QuotientGroup.mk (f6C k) = 1 at h1
        rw [QuotientGroup.eq_one_iff, hZ_mem] at h1
        rcases h1 with h1' | hx1'
        · exact hG.ne_one (by rw [hf6C_val]; exact hg.1 _) (congrArg Subtype.val h1')
        · have heq := hg.2.1 ((hf6C_val k).symm.trans (congrArg Subtype.val hx1'))
          have hv := congrArg Fin.val heq; dsimp at hv; omega
      · change QuotientGroup.mk (f6C a) = QuotientGroup.mk (f6C b) at hab
        have hmem := (hZ_mem _).mp (QuotientGroup.eq.mp hab)
        rcases hmem with h1' | hx1'
        · have heq : g ⟨a.1 + 2, by omega⟩ = g ⟨b.1 + 2, by omega⟩ := by
            rw [← hf6C_val a, ← hf6C_val b]
            simpa [inv_mul_eq_one] using congrArg Subtype.val h1'
          have hv := congrArg Fin.val (hg.2.1 heq); dsimp at hv; exact Fin.ext (by omega)
        · exfalso
          have hprod : g ⟨a.1 + 2, by omega⟩ * g ⟨b.1 + 2, by omega⟩ = x₁ := by
            have hval : (f6C a : Group.Fi22Group)⁻¹ * (f6C b : Group.Fi22Group) = x₁ :=
              congrArg Subtype.val hx1'
            rw [hf6C_val a, hf6C_val b, hG.inv_eq_self (hg.1 _)] at hval
            exact hval
          have hab_ne : a ≠ b := fun h ↦ by
            subst h; rw [hG.mul_self_eq_one (hg.1 _)] at hprod; exact hG.ne_one hx₁ hprod.symm
          have hcomm_ab : Commute (g ⟨a.1 + 2, by omega⟩) (g ⟨b.1 + 2, by omega⟩) := by
            by_contra hnc_ab
            have ho3 := (hG.orderOf_mul_eq_three_iff (hg.1 _) (hg.1 _)).mpr hnc_ab
            rw [hprod, hG.orderOf_eq_two hx₁] at ho3; omega
          have hnonadj := (hg.2.2 ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩
            (Fin.ne_of_val_ne (by dsimp; exact fun h ↦ Fin.val_ne_of_ne hab_ne (by omega)))).mp
            hcomm_ab
          dsimp at hnonadj
          have hcase0 : ∀ k : Fin 6, k.1 ≠ 0 → g ⟨k.1 + 2, by omega⟩ * x₃ = x₁ → False := by
            intro k hk hmul
            have hcomm_k2 : Commute (g ⟨k.1 + 2, by omega⟩) x₂ :=
              (hg.2.2 ⟨k.1 + 2, by omega⟩ 1 (Fin.ne_of_val_ne (by dsimp; omega))).mpr
                (by dsimp; omega)
            have hcomm_k1 : Commute x₁ (g ⟨k.1 + 2, by omega⟩) :=
              (hg.2.2 0 ⟨k.1 + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))).mpr
                (by dsimp; omega)
            have hx3_eq : x₃ = g ⟨k.1 + 2, by omega⟩ * x₁ := by
              calc x₃ = (g ⟨k.1 + 2, by omega⟩ * g ⟨k.1 + 2, by omega⟩) * x₃ := by
                    rw [hG.mul_self_eq_one (hg.1 _), one_mul]
                _ = g ⟨k.1 + 2, by omega⟩ * x₁ := by rw [mul_assoc, hmul]
            have hx₃ : x₃ ∈ Group.fi22TranspositionSet := hg.1 2
            exact not_mul_mem_of_not_commute hG (hg.1 ⟨k.1 + 2, by omega⟩) hx₁ hx₂
              hcomm_k1.symm hcomm_k2 hnc12 (hx3_eq ▸ hx₃)
          by_cases ha0 : a.1 = 0
          · have ha_eq : g ⟨a.1 + 2, by omega⟩ = x₃ := congrArg g (Fin.ext (by dsimp; omega))
            rw [hcomm_ab.eq, ha_eq] at hprod
            exact hcase0 b (by omega) hprod
          · by_cases hb0 : b.1 = 0
            · have hb_eq : g ⟨b.1 + 2, by omega⟩ = x₃ := congrArg g (Fin.ext (by dsimp; omega))
              rw [hb_eq] at hprod
              exact hcase0 a ha0 hprod
            · have hcomm_a2 : Commute (g ⟨a.1 + 2, by omega⟩) x₂ :=
                (hg.2.2 ⟨a.1 + 2, by omega⟩ 1 (Fin.ne_of_val_ne (by dsimp; omega))).mpr
                  (by dsimp; omega)
              have hcomm_b2 : Commute (g ⟨b.1 + 2, by omega⟩) x₂ :=
                (hg.2.2 ⟨b.1 + 2, by omega⟩ 1 (Fin.ne_of_val_ne (by dsimp; omega))).mpr
                  (by dsimp; omega)
              exact hnc12 (hprod ▸ hcomm_a2.mul_left hcomm_b2)
      · have hne8 : (⟨a.1 + 2, by omega⟩ : Fin 8) ≠ ⟨b.1 + 2, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; exact fun h ↦ Fin.val_ne_of_ne hab (by omega))
        refine ⟨fun hcommQ ↦ ?_, fun hidx ↦ ?_⟩
        · by_contra hbad
          have hnc_ab : ¬ Commute (g ⟨a.1 + 2, by omega⟩) (g ⟨b.1 + 2, by omega⟩) := fun hc' ↦
            hbad (by have := (hg.2.2 _ _ hne8).mp hc'; dsimp at this; omega)
          have ho3 := (hG.orderOf_mul_eq_three_iff (hg.1 _) (hg.1 _)).mpr hnc_ab
          have hsq_a : (f6Q a) ^ 2 = 1 := by
            change (QuotientGroup.mk' (Subgroup.zpowers x₁C) (f6C a)) ^ 2 = 1
            rw [← map_pow, show f6C a ^ 2 = 1 from Subtype.ext
              (by rw [Subgroup.coe_pow, hf6C_val]; exact hG.sq_eq_one (hg.1 _)), map_one]
          have hsq_b : (f6Q b) ^ 2 = 1 := by
            change (QuotientGroup.mk' (Subgroup.zpowers x₁C) (f6C b)) ^ 2 = 1
            rw [← map_pow, show f6C b ^ 2 = 1 from Subtype.ext
              (by rw [Subgroup.coe_pow, hf6C_val]; exact hG.sq_eq_one (hg.1 _)), map_one]
          have hsq_q : (f6Q a * f6Q b) ^ 2 = 1 := by
            rw [hcommQ.mul_pow 2, hsq_a, hsq_b, mul_one]
          have hmemZ : (f6C a * f6C b) ^ 2 ∈ Subgroup.zpowers x₁C :=
            (QuotientGroup.eq_one_iff _).mp (by
              change QuotientGroup.mk' (Subgroup.zpowers x₁C) ((f6C a * f6C b) ^ 2) = 1
              rw [map_pow, map_mul]; exact hsq_q)
          have hpow4 : (g ⟨a.1 + 2, by omega⟩ * g ⟨b.1 + 2, by omega⟩) ^ 4 = 1 := by
            have hz4 : ((f6C a * f6C b) ^ 2) ^ 2 = 1 := by
              rcases (hZ_mem _).mp hmemZ with h1' | hx1'
              · rw [h1', one_pow]
              · rw [hx1', hx1_sq]
            have hval := congrArg Subtype.val hz4
            simpa only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_one, hf6C_val,
              ← pow_mul] using hval
          have hdvd : 3 ∣ 4 := ho3 ▸ orderOf_dvd_of_pow_eq_one hpow4
          omega
        · have hcomm_ab : Commute (f6C a) (f6C b) := Subtype.ext (by
            rw [Subgroup.coe_mul, Subgroup.coe_mul, hf6C_val, hf6C_val]
            exact ((hg.2.2 _ _ hne8).mpr (by dsimp; omega)).eq)
          exact hcomm_ab.map (QuotientGroup.mk' (Subgroup.zpowers x₁C))
    have heq_f6 : eU ∘ f6Q =
        Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) x3bar c5bar :=
      funext <| Fin.cases rfl fun _ ↦ rfl
    rw [← heq_f6]
    exact (eU.isTranspositionChain_iff _).mpr hf6Q_ch
  have hl_ne_x3 : (⟨φ l_orth, hl_in_L⟩ : L) ≠ ⟨x3bar, hx3bar_in_L⟩ := fun heq ↦ by
    have hmk_eq : Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂ l_orth =
        QuotientGroup.mk' (Subgroup.zpowers x₁C) x₃C :=
      eU.injective (congrArg Subtype.val heq)
    let lC : C := ⟨(l_orth : Group.Fi22Group), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst y
      exact Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer _ x₁ x₂ l_orth.2) x₁ (Or.inl rfl)⟩
    let c0C : C := ⟨(c₅ 0 : Group.Fi22Group), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst y
      exact Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer _ x₁ x₂ (c₅ 0).2) x₁ (Or.inl rfl)⟩
    have hnc_l0 : ¬ Commute (lC : Group.Fi22Group) (c0C : Group.Fi22Group) := fun hc' ↦
      ((hl_orth_ch.2.2 0 1 (by decide)).mp (Subtype.ext hc'.eq)).1 rfl
    have hl_eq_x3 : (l_orth : Group.Fi22Group) = x₃ :=
      congrArg Subtype.val
        (unique_centralizer_lift_of_not_commute hG hx₁
          (by simpa using hl_orth_ch.1 0) (hg.1 2) (by simpa using hc₅.1 0)
          hnc_l0 hmk_eq)
    have hcomm2_l : Commute x₂ (l_orth : Group.Fi22Group) :=
      Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer _ x₁ x₂ l_orth.2) x₂ (Or.inr rfl)
    exact hnc23 (hl_eq_x3 ▸ hcomm2_l)
  have hsnoc_psu : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c5bar (φ d₆)) := by
    have heq : (fun k : Fin 6 ↦ φ (snoc6H k)) =
        Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c5bar (φ d₆) :=
      funext <| Fin.lastCases
        (by dsimp [snoc6H]; rw [snoc_five, snoc_five])
        fun _ ↦ by dsimp [snoc6H, c5bar]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [← heq]
    exact (eU.isTranspositionChain_iff _).mpr
      (Group.isTranspositionChain_doubleToSingleCentralizerQuot hG hx₁ hnc12 hd₆_ch)
  obtain ⟨u₀, hu₀_ch7, -⟩ := psu6_sixChain_unique_prepend _ hsnoc_psu
  have hu₀_in_L : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) u₀ c5bar) := by
    have hinit : (fun k : Fin 6 ↦
        Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) u₀
          (Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c5bar (φ d₆)) k.castSucc) =
        Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) u₀ c5bar :=
      funext <| Fin.cases rfl fun i ↦
        Fin.snoc_castSucc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) (φ d₆) c5bar i
    rw [← hinit]
    exact ⟨fun k ↦ hu₀_ch7.1 k.castSucc,
      fun i j h ↦ Fin.castSucc_inj.mp (hu₀_ch7.2.1 h),
      fun i j hij ↦ hu₀_ch7.2.2 i.castSucc j.castSucc ((Fin.castSucc_injective _).ne hij)⟩
  have hu₀_cases : u₀ = φ l_orth ∨ u₀ = x3bar := by
    have hcardL' : Nat.card L = 2 := hcardL
    let _ : Finite L := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype L := Fintype.ofFinite L
    let _ : DecidableEq L := Classical.decEq L
    have hcard_fin : Fintype.card L = 2 := by rwa [← Nat.card_eq_fintype_card]
    let p₁ : L := ⟨φ l_orth, hl_in_L⟩
    let p₂ : L := ⟨x3bar, hx3bar_in_L⟩
    have hpair_card : ({p₁, p₂} : Finset L).card = 2 := Finset.card_pair hl_ne_x3
    have huniv : ({p₁, p₂} : Finset L) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard_fin, hpair_card])
    have hmem : (⟨u₀, hu₀_in_L⟩ : L) ∈ ({p₁, p₂} : Finset L) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact Or.inl (congrArg Subtype.val h1)
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h2))
  have hu₀_ne_l : u₀ ≠ φ l_orth := fun heq ↦ by
    rw [heq] at hu₀_ch7
    let f7D : Fin 7 → H := Fin.cons (α := fun _ ↦ H) l_orth snoc6H
    have hf7_phi : (eU ∘ fun k : Fin 7 ↦
        Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂ (f7D k)) =
        Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) (φ l_orth)
          (Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c5bar (φ d₆)) := by
      refine funext <| Fin.cases rfl fun k ↦ ?_
      change φ (snoc6H k) =
        Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c5bar (φ d₆) k
      exact Fin.lastCases
        (by dsimp [snoc6H]; rw [snoc_five, snoc_five])
        (fun i ↦ by dsimp [snoc6H, c5bar]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]) k
    have hf7_quot : IsTranspositionChain
        (Group.transpositionCentralizerQuotSet Group.fi22TranspositionSet x₁)
        (fun k ↦ Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂ (f7D k)) :=
      (eU.isTranspositionChain_iff _).mp (hf7_phi.symm ▸ hu₀_ch7)
    have hf7_ch := (isTranspositionChain_doubleToSingleCentralizerQuot_iff hG hx₁ hnc12
      (Fin.cases (hl_orth_ch.1 0) hd₆_ch.1)).mp hf7_quot
    exact hno7_po (eO ∘ f7D) ((eO.isTranspositionChain_iff _).mpr hf7_ch)
  have hu₀_eq_x3 : u₀ = x3bar := hu₀_cases.resolve_left hu₀_ne_l
  rw [hu₀_eq_x3] at hu₀_ch7
  have hcomm_x3_d6_psu : Commute x3bar (φ d₆) :=
    (hu₀_ch7.2.2 0 (Fin.last 6) (by decide)).mpr (by decide)
  have hcomm_x3_d6_quot :
      Commute (QuotientGroup.mk' (Subgroup.zpowers x₁C) x₃C)
        (Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂ d₆) := by
    have hmap : Commute (eU.symm x3bar) (eU.symm (φ d₆)) :=
      hcomm_x3_d6_psu.map eU.symm.toMulEquiv.toMonoidHom
    dsimp only [x3bar, φ] at hmap
    rwa [eU.symm_apply_apply, eU.symm_apply_apply] at hmap
  have hcomm_x3_d6 : Commute x₃ (d₆ : Group.Fi22Group) := by
    by_contra hnc_36
    have ho3 := (hG.orderOf_mul_eq_three_iff (hg.1 2) hd₆_D).mpr hnc_36
    let d₆C : C := ⟨(d₆ : Group.Fi22Group), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst y
      exact Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer _ x₁ x₂ d₆.2) x₁ (Or.inl rfl)⟩
    have hx1_sq : x₁C ^ 2 = 1 := Subtype.ext (hG.sq_eq_one hx₁)
    have hsq1 : (QuotientGroup.mk' (Subgroup.zpowers x₁C) x₃C) ^ 2 = 1 := by
      rw [← map_pow, show x₃C ^ 2 = 1 from Subtype.ext (hG.sq_eq_one (hg.1 2)), map_one]
    have hsq2 : (Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂ d₆) ^ 2 =
        1 := by
      rw [← map_pow, show d₆ ^ 2 = 1 from Subtype.ext (hG.sq_eq_one hd₆_D), map_one]
    have hsq_prod : (QuotientGroup.mk' (Subgroup.zpowers x₁C) x₃C *
        Group.doubleToSingleCentralizerQuot Group.fi22TranspositionSet x₁ x₂ d₆) ^ 2 = 1 := by
      rw [hcomm_x3_d6_quot.mul_pow 2, hsq1, hsq2, mul_one]
    have hmemZ : (x₃C * d₆C) ^ 2 ∈ Subgroup.zpowers x₁C :=
      (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (Subgroup.zpowers x₁C) ((x₃C * d₆C) ^ 2) = 1
        rw [map_pow, map_mul]; exact hsq_prod)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmemZ
    have hpow4 : (x₃ * (d₆ : Group.Fi22Group)) ^ 4 = 1 := by
      have hz4 : ((x₃C * d₆C) ^ 2) ^ 2 = 1 := by
        rw [← hn]
        calc (x₁C ^ n) ^ 2 = (x₁C ^ 2) ^ n := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          _ = 1 := by rw [hx1_sq, one_zpow]
      simpa [x₃C, d₆C, ← pow_mul] using congrArg Subtype.val hz4
    have hdvd : 3 ∣ 4 := ho3 ▸ orderOf_dvd_of_pow_eq_one hpow4
    omega
  have hcomm_1_d6 : Commute x₁ (d₆ : Group.Fi22Group) :=
    Subgroup.mem_centralizer_iff.mp
      (Group.generatedDoubleCentralizer_le_centralizer _ x₁ x₂ d₆.2) x₁ (Or.inl rfl)
  have hcomm_2_d6 : Commute x₂ (d₆ : Group.Fi22Group) :=
    Subgroup.mem_centralizer_iff.mp
      (Group.generatedDoubleCentralizer_le_centralizer _ x₁ x₂ d₆.2) x₂ (Or.inr rfl)
  have hd₆_snoc9 : IsTranspositionChain Group.fi22TranspositionSet
      (Fin.snoc (α := fun _ ↦ Group.Fi22Group) g d₆_raw) := by
    refine ⟨Fin.lastCases
        (by rw [Fin.snoc_last (α := fun _ ↦ Group.Fi22Group)]; exact hd₆_D)
        (fun i ↦ by rw [Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group)]; exact hg.1 i), ?_, ?_⟩
    · have hne_d6 : ∀ j : Fin 8, g j ≠ d₆_raw := fun j h ↦ by
        by_cases hj3 : j.1 < 3
        · rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h0 | h1 | h2
          · rw [show j = 0 from Fin.ext h0] at h
            exact hnc12 (by have hc := hcomm_2_d6.symm; dsimp [d₆] at hc; rwa [← h] at hc)
          · rw [show j = 1 from Fin.ext h1] at h
            exact hnc12 (by have hc := hcomm_1_d6; dsimp [d₆] at hc; rwa [← h] at hc)
          · rw [show j = 2 from Fin.ext h2] at h
            exact hnc23 (by have hc := hcomm_2_d6; dsimp [d₆] at hc; rwa [← h] at hc)
        · let k : Fin 5 := ⟨j.1 - 3, by omega⟩
          have hsnoc_eq : Fin.snoc (α := fun _ ↦ Group.Fi22Group)
                (fun r : Fin 5 ↦ g r.succ.succ.succ) d₆_raw k.castSucc =
              Fin.snoc (α := fun _ ↦ Group.Fi22Group)
                (fun r : Fin 5 ↦ g r.succ.succ.succ) d₆_raw (Fin.last 5) := by
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact (congrArg g (Fin.ext (by simp [k]; omega))).symm.trans h
          exact Fin.castSucc_ne_last k (hd₆_ch_raw.2.1 hsnoc_eq)
      refine Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) (fun j h ↦ by
          rw [Fin.snoc_last (α := fun _ ↦ Group.Fi22Group),
            Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group)] at h
          exact absurd h.symm (hne_d6 j)))
        (fun i ↦ Fin.lastCases (fun h ↦ by
            rw [Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group),
              Fin.snoc_last (α := fun _ ↦ Group.Fi22Group)] at h
            exact absurd h (hne_d6 i))
          (fun j h ↦ congrArg Fin.castSucc (hg.2.1 (by
            rwa [Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group),
              Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group)] at h))))
    · have hlast_comm : ∀ j : Fin 8,
          Commute (g j) d₆_raw ↔ j.1 + 1 ≠ 8 ∧ 8 + 1 ≠ j.1 := fun j ↦ by
        by_cases hj3 : j.1 < 3
        · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by
            rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h0 | h1 | h2
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hj_cases with rfl | rfl | rfl
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcomm_1_d6⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcomm_2_d6⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcomm_x3_d6⟩
        · let k : Fin 5 := ⟨j.1 - 3, by omega⟩
          have hjk : g j = g k.succ.succ.succ :=
            congrArg g (Fin.ext (by simp [k]; omega))
          have hiff := hd₆_ch_raw.2.2 k.castSucc (Fin.last 5) (Fin.castSucc_ne_last k)
          rw [Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group),
            Fin.snoc_last (α := fun _ ↦ Group.Fi22Group)] at hiff
          simp only [Fin.val_castSucc, Fin.val_last] at hiff
          rw [hjk, hiff]; dsimp [k]; omega
      refine Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_))
        (fun i ↦ Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_))
      · rw [Fin.snoc_last (α := fun _ ↦ Group.Fi22Group),
          Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group)]
        simp only [Fin.val_last, Fin.val_castSucc]
        exact Commute.symm_iff.trans ((hlast_comm j).trans And.comm)
      · rw [Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group),
          Fin.snoc_last (α := fun _ ↦ Group.Fi22Group)]
        simp only [Fin.val_last, Fin.val_castSucc]
        exact hlast_comm i
      · rw [Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group),
          Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group)]
        simpa using hg.2.2 i j (fun h ↦ hij (congrArg Fin.castSucc h))
  refine ⟨d₆_raw, hd₆_snoc9, fun g₉' hg₉' ↦ ?_⟩
  have hsnoc'0 : Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉' 0 = x₁ :=
    Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group) g₉' g (0 : Fin 8)
  have hsnoc'1 : Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉' 1 = x₂ :=
    Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group) g₉' g (1 : Fin 8)
  have hsnoc'8 : Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉' (Fin.last 8) = g₉' :=
    Fin.snoc_last (α := fun _ ↦ Group.Fi22Group) g₉' g
  have hg₉'_D : g₉' ∈ Group.fi22TranspositionSet := hsnoc'8 ▸ hg₉'.1 (Fin.last 8)
  let d₆' : H :=
    ⟨g₉', by
      rw [show H = _ from
        Group.generatedDoubleCentralizer_def Group.Fi22Group Group.fi22TranspositionSet x₁ x₂]
      exact Subgroup.subset_closure
        ⟨hg₉'_D,
         Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
           rcases hy with rfl | rfl
           · have h := (hg₉'.2.2 0 (Fin.last 8) (by decide)).mpr (by decide)
             simpa [hsnoc'0, snoc_eight] using h.eq
           · have h := (hg₉'.2.2 1 (Fin.last 8) (by decide)).mpr (by decide)
             simpa [hsnoc'1, snoc_eight] using h.eq⟩⟩
  let snoc6H' := Fin.snoc (α := fun _ ↦ H) c₅ d₆'
  have hd₆'_ch : IsTranspositionChain
      (Group.generatedDoubleCentralizerSet Group.fi22TranspositionSet x₁ x₂) snoc6H' := by
    have hval : ∀ k : Fin 6, (snoc6H' k : Group.Fi22Group) =
        Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉' k.succ.succ.succ :=
      Fin.lastCases
        (by dsimp [snoc6H', d₆']; rw [snoc_five]; exact hsnoc'8.symm)
        fun i ↦ by
          dsimp [snoc6H', c₅]; rw [Fin.snoc_castSucc]
          have hidx : i.castSucc.succ.succ.succ = i.succ.succ.succ.castSucc := rfl
          rw [hidx, Fin.snoc_castSucc]
    refine ⟨Fin.lastCases (by dsimp [snoc6H']; rw [snoc_five]; exact hg₉'_D)
        (fun i ↦ by dsimp [snoc6H']; rw [Fin.snoc_castSucc]; exact hc₅.1 i),
      fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have h := hg₉'.2.1 ((hval i).symm.trans ((congrArg Subtype.val hij).trans (hval j)))
      exact Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ h))
    · have hne9 : i.succ.succ.succ ≠ j.succ.succ.succ :=
        (Fin.succ_injective _).ne ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne hij))
      have hiff := hg₉'.2.2 i.succ.succ.succ j.succ.succ.succ hne9
      simp only [Fin.val_succ] at hiff
      exact ⟨fun hcomm ↦ by
          have hc' : Commute (Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉' i.succ.succ.succ)
              (Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉' j.succ.succ.succ) := by
            rw [← hval i, ← hval j]; exact congrArg Subtype.val hcomm.eq
          have := hiff.mp hc'; omega,
        fun hidx ↦ Subtype.ext (by
          change (snoc6H' i : Group.Fi22Group) * (snoc6H' j : Group.Fi22Group) =
            (snoc6H' j : Group.Fi22Group) * (snoc6H' i : Group.Fi22Group)
          rw [hval i, hval j]; exact (hiff.mpr (by omega)).eq)⟩
  have hsnoc_po' : IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
      (Fin.snoc (α := fun _ ↦ projOrthGroupF3 (orthFormPlusF3 6) 1) (eO ∘ c₅) (eO d₆')) := by
    have heq : (eO ∘ snoc6H') =
        Fin.snoc (α := fun _ ↦ projOrthGroupF3 (orthFormPlusF3 6) 1) (eO ∘ c₅) (eO d₆') :=
      funext <| Fin.lastCases
        (by dsimp [snoc6H']; rw [snoc_five, snoc_five])
        fun i ↦ by dsimp [snoc6H']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [← heq]
    exact (eO.isTranspositionChain_iff _).mpr hd₆'_ch
  have huniq := existsUnique_extend_orthPlusPlusF3SixIndepFiveChain c_indep
  have heO_eq : eO d₆' = eO d₆ :=
    huniq.unique (hc_indep_eq.symm ▸ hsnoc_po') (hc_indep_eq.symm ▸ hsnoc_po)
  exact congrArg Subtype.val (eO.injective heO_eq)

/-- **Repaired Lemma 5 (`main.tex:254–258`, full iff characterization)**: an 8-chain `g` in
`Fi22Group` extends to a 9-chain (and then uniquely) if and only if its 5-tail `g 3, ..., g 7`
extends to a 6-chain in `generatedDoubleCentralizer Fi22Group fi22TranspositionSet (g 0) (g 1)`. -/
theorem fi22_eightChain_unique_extend_iff
    {g : Fin 8 → Group.Fi22Group}
    (hg : IsTranspositionChain Group.fi22TranspositionSet g) :
    (∃ g₉ : Group.Fi22Group,
      IsTranspositionChain Group.fi22TranspositionSet
        (Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉)) ↔
    (∃ d₆ ∈ Group.generatedDoubleCentralizer Group.Fi22Group
        Group.fi22TranspositionSet (g 0) (g 1),
      d₆ ∈ Group.fi22TranspositionSet ∧
      IsTranspositionChain Group.fi22TranspositionSet
        (Fin.snoc (α := fun _ ↦ Group.Fi22Group) (fun i : Fin 5 ↦ g i.succ.succ.succ) d₆)) := by
  refine ⟨fun ⟨g₉, hg₉⟩ ↦ ?_, fun htail ↦ by
    obtain ⟨g₉, hg₉, -⟩ := fi22_eightChain_unique_extend_of_tail_extends hg htail
    exact ⟨g₉, hg₉⟩⟩
  have hsnoc0 : Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉ 0 = g 0 :=
    Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group) g₉ g (0 : Fin 8)
  have hsnoc1 : Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉ 1 = g 1 :=
    Fin.snoc_castSucc (α := fun _ ↦ Group.Fi22Group) g₉ g (1 : Fin 8)
  have hsnoc8 : Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉ (Fin.last 8) = g₉ :=
    Fin.snoc_last (α := fun _ ↦ Group.Fi22Group) g₉ g
  have hg₉_D : g₉ ∈ Group.fi22TranspositionSet := hsnoc8 ▸ hg₉.1 (Fin.last 8)
  refine ⟨g₉, Group.generatedDoubleCentralizer_def
      Group.Fi22Group Group.fi22TranspositionSet (g 0) (g 1) ▸ Subgroup.subset_closure
    ⟨hg₉_D,
     Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
       rcases hy with rfl | rfl
       · have h := (hg₉.2.2 0 (Fin.last 8) (by decide)).mpr (by decide)
         simpa [hsnoc0, snoc_eight] using h.eq
       · have h := (hg₉.2.2 1 (Fin.last 8) (by decide)).mpr (by decide)
         simpa [hsnoc1, snoc_eight] using h.eq⟩,
    hg₉_D, ?_⟩
  have hval : ∀ k : Fin 6,
      Fin.snoc (α := fun _ ↦ Group.Fi22Group) (fun i : Fin 5 ↦ g i.succ.succ.succ) g₉ k =
        Fin.snoc (α := fun _ ↦ Group.Fi22Group) g g₉ k.succ.succ.succ :=
    Fin.lastCases
      (by rw [Fin.snoc_last]; exact hsnoc8.symm)
      fun i ↦ by
        rw [Fin.snoc_castSucc]
        have hidx : i.castSucc.succ.succ.succ = i.succ.succ.succ.castSucc := rfl
        rw [hidx, Fin.snoc_castSucc]
  refine ⟨fun k ↦ by rw [hval k]; exact hg₉.1 _, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hval i, hval j] at hij
    exact Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ (hg₉.2.1 hij)))
  · rw [hval i, hval j]
    have hne9 : i.succ.succ.succ ≠ j.succ.succ.succ :=
      (Fin.succ_injective _).ne ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne hij))
    have hiff := hg₉.2.2 i.succ.succ.succ j.succ.succ.succ hne9
    simp only [Fin.val_succ] at hiff
    exact ⟨fun hc' ↦ by have := hiff.mp hc'; omega, fun hidx ↦ hiff.mpr (by omega)⟩

/-- **Counterexample to the unrestricted $PO_6^{+,+}(3)$ step in Lemma 5 (`main.tex:254–258`)**:
there exists a 5-chain in $PO_6^{+,+}(3)$ (whose lifted vectors are $\mathbb{F}_3$-linearly
dependent) admitting zero 6-chain extensions on either side rather than $k_6 = 1$. -/
theorem lemma5_po6_fiveChain_no_extend :
    ∃ c : Fin 5 → projOrthGroupF3 (orthFormPlusF3 6) 1,
      PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) c ∧
      (∀ d₆, ¬ PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.snoc c d₆)) ∧
      (∀ d₀, ¬ PaperLib.Group.IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1)
        (Fin.cons d₀ c)) :=
  exists_orthPlusPlusF3_six_fiveChain_no_extend

/-- **Counterexample to the unrestricted $U_6(2)$ step in Lemma 5 (`main.tex:254–258`)**: there
exists a 5-chain in $U_6(2)$ (whose isotropic centers are $\mathbb{F}_4$-linearly dependent)
admitting zero left-extending transvections rather than $2$. -/
theorem lemma5_u6_fiveChain_no_prepend :
    ∃ c : Fin 5 → (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup,
      IsTranspositionChain (unitaryTransvectionSet 6) c ∧
      ∀ g ∈ unitaryTransvectionSet 6,
        ¬ IsTranspositionChain (unitaryTransvectionSet 6)
          (Fin.cons (α := fun _ ↦ (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup) g c) :=
  exists_unitaryF4_six_fiveChain_no_prepend

end Fi22AndLemma5

end Papers.arxiv_2203_10801
