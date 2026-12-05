module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04932.PartitionQ2

/-!
# Section 5 Ideal Cover of `𝒬₃` and High-Rank Basis Extraction (`V`, `𝒥`)

This module formalizes Sections 5.2 and 5.3 (`rem:4-2-dim`, `cla:3-case3`, `cla:case2-ideal`,
`cla:VforP3`, `cla:2nd-proc`, `cla:Iexists`) of Peleg–Shpilka (arXiv:2202.04932).

## Main results

* `Papers.arxiv_2202_04932.structureCaseIII_minSpace_bounds`: Observation 5.15 (`rem:4-2-dim`).
* `Papers.arxiv_2202_04932.exists_case2_ideal_cover`: Claim 5.14 (`cla:case2-ideal`).
* `Papers.arxiv_2202_04932.exists_partQ3_ideal`: Claim 5.4 (`cla:VforP3`).
* `Papers.arxiv_2202_04932.exists_subspace_and_high_rank_basis`: Claim 5.5 (`cla:Iexists`,
  including the strengthened rank-distance property `∀ R ∈ span 𝒥, R ≠ 0 → 2 < rank_s(R|_{V=0})`).
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial

/-! ### Section 5.2: Ideal cover of `𝒬₃` (`rem:4-2-dim`, `cla:3-case3`, `cla:case2-ideal`) -/

/-- Observation 5.15 (`rem:4-2-dim`): if irreducible quadratics `Q, P` satisfy `StructureCaseIII`,
then `dim(Lin(Q)), dim(Lin(P)) ≤ 4`, `dim(Lin(Q) ∩ Lin(P)) ≥ 2`, and
`Q ∈ idealOf (Lin(Q) ∩ Lin(P))`. -/
lemma structureCaseIII_minSpace_bounds {n : ℕ} {Q P T : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous 2) (hP : P.IsHomogeneous 2)
    (hQ_irr : Irreducible Q) (hP_irr : Irreducible P)
    (hIII : StructureCaseIII Q P T) :
    Module.finrank ℂ (minSpace Q) ≤ 4 ∧
    Module.finrank ℂ (minSpace P) ≤ 4 ∧
    2 ≤ Module.finrank ℂ (minSpace Q ⊓ minSpace P : Submodule ℂ _) ∧
    Q ∈ idealOf (minSpace Q ⊓ minSpace P) := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hQ)
  have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hP)
  have := finiteDimensional_of_le_linearForms (V := minSpace Q ⊓ minSpace P)
    (inf_le_left.trans (minSpace_le_linearForms hQ))
  rcases hIII with ⟨v₁, hv₁, v₂, hv₂, hQ_id, hP_id, _⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hQ_eq⟩ := exists_quad_eq_mul_add_mul_of_mem_ideal_pair hQ hv₁ hv₂ hQ_id
  obtain ⟨w₁, hw₁, w₂, hw₂, hP_eq⟩ := exists_quad_eq_mul_add_mul_of_mem_ideal_pair hP hv₁ hv₂ hP_id
  have hMSQ := minSpace_eq_span_four_of_irreducible hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq
  have hMSP := minSpace_eq_span_four_of_irreducible hP_irr hv₁ hv₂ hw₁ hw₂ hP_eq
  have hli := linearIndependent_pair_of_irreducible_sum hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq
  have hspan_le_Q : Submodule.span ℂ ({v₁, v₂} : Set _) ≤ minSpace Q := by
    rw [hMSQ]
    exact Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  have hspan_le_P : Submodule.span ℂ ({v₁, v₂} : Set _) ≤ minSpace P := by
    rw [hMSP]
    exact Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  have hspan_le_inf : Submodule.span ℂ ({v₁, v₂} : Set _) ≤ minSpace Q ⊓ minSpace P :=
    le_inf hspan_le_Q hspan_le_P
  have hdim_pair : Module.finrank ℂ (Submodule.span ℂ ({v₁, v₂} : Set _)) = 2 := by
    have hrange : ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ)) = Set.range ![v₁, v₂] := by
      ext x; simp [or_comm]
    rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hdim4 : ∀ {a b c d : MvPolynomial (Fin n) ℂ},
      Module.finrank ℂ (Submodule.span ℂ ({a, b, c, d} : Set _)) ≤ 4 := by
    intro a b c d
    let s : Finset (MvPolynomial (Fin n) ℂ) := {a, b, c, d}
    have hs : ({a, b, c, d} : Set (MvPolynomial (Fin n) ℂ)) = (s : Set _) := by simp [s]
    rw [hs]
    refine (finrank_span_finset_le_card s).trans ?_
    calc s.card ≤ ({b, c, d} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ ({d} : Finset _).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
      _ = 4 := by simp
  refine ⟨hMSQ ▸ hdim4, hMSP ▸ hdim4, ?_, Ideal.span_mono hspan_le_inf hQ_id⟩
  rw [← hdim_pair]
  exact Submodule.finrank_mono hspan_le_inf

/-- Claim 5.14 (`cla:case2-ideal`): if every `Q ∈ 𝒜` satisfies `StructureCaseIII` with at least
`δ * |𝒞|` polynomials in a nonempty set `𝒞`, then there exists `V ≤ LinearForms n` with
`dim V ≤ 12 / δ` such that `𝒜 ⊆ idealOf V`. -/
theorem exists_case2_ideal_cover {n : ℕ} {𝒜 𝒞 : Finset (MvPolynomial (Fin n) ℂ)} {δ : ℝ}
    (hδ0 : 0 < δ) (h𝒞 : 𝒞.Nonempty)
    (hquad : ∀ Q ∈ 𝒜 ∪ 𝒞, Q.IsHomogeneous 2 ∧ Irreducible Q)
    (hdeg : ∀ Q ∈ 𝒜, δ * (𝒞.card : ℝ) ≤
      ({P : MvPolynomial (Fin n) ℂ | P ∈ 𝒞 ∧ ∃ T, StructureCaseIII Q P T}).ncard) :
    ∃ V : Submodule ℂ (MvPolynomial (Fin n) ℂ),
      V ≤ LinearForms n ∧ (Module.finrank ℂ V : ℝ) ≤ 12 / δ ∧
      ∀ Q ∈ 𝒜, Q ∈ idealOf V := by
  classical
  have := finiteDimensional_linearForms n
  -- Greedy list `L` of elements from `𝒜`, each outside the ideal of earlier `minSpace`s.
  let spanList : List (MvPolynomial (Fin n) ℂ) → Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    fun L => ⨆ Q ∈ L, minSpace Q
  have hgreedy : ∃ L : List (MvPolynomial (Fin n) ℂ),
      L.Nodup ∧ (∀ Q ∈ L, Q ∈ 𝒜) ∧
      (∀ i : Fin L.length,
        L[i] ∉ idealOf (spanList (L.take i.val))) ∧
      (∀ Q ∈ 𝒜, Q ∈ idealOf (spanList L)) := by
    suffices ∀ k : ℕ, ∀ L : List (MvPolynomial (Fin n) ℂ),
        L.Nodup → (∀ Q ∈ L, Q ∈ 𝒜) →
        (∀ i : Fin L.length, L[i] ∉ idealOf (spanList (L.take i.val))) →
        𝒜.card - L.length ≤ k →
        ∃ L' : List (MvPolynomial (Fin n) ℂ),
          L'.Nodup ∧ (∀ Q ∈ L', Q ∈ 𝒜) ∧
          (∀ i : Fin L'.length, L'[i] ∉ idealOf (spanList (L'.take i.val))) ∧
          (∀ Q ∈ 𝒜, Q ∈ idealOf (spanList L')) by
      exact this 𝒜.card [] List.nodup_nil (fun _ h => absurd h (List.not_mem_nil))
        (fun i => Fin.elim0 i) (by simp)
    intro k
    induction k with
    | zero =>
      intro L hnd hLA hnot hk
      refine ⟨L, hnd, hLA, hnot, fun Q hQ => ?_⟩
      have hsub : L.toFinset ⊆ 𝒜 := fun x hx => hLA x (List.mem_toFinset.mp hx)
      have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
      have heq : L.toFinset = 𝒜 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hQL : Q ∈ L := List.mem_toFinset.mp (heq ▸ hQ)
      have hQ_quad := (hquad Q (Finset.mem_union_left _ hQ)).1
      have hspan_le : spanList L ≤ LinearForms n :=
        iSup₂_le fun R hR =>
          minSpace_le_linearForms (hquad R (Finset.mem_union_left _ (hLA R hR))).1
      have hQ_in : Q ∈ quadInSubspace (spanList L) :=
        (mem_quadInSubspace_iff_minSpace_le hspan_le hQ_quad).mpr
          (le_iSup₂ (f := fun R (_ : R ∈ L) => minSpace R) Q hQL)
      exact quadInSubspace_le_idealOf hspan_le hQ_in
    | succ k ih =>
      intro L hnd hLA hnot hk
      by_cases hex : ∃ Q ∈ 𝒜, Q ∉ idealOf (spanList L)
      · rcases hex with ⟨Q, hQA, hQnot⟩
        have hQ_notL : Q ∉ L := by
          intro hQL
          apply hQnot
          have hV_le : spanList L ≤ LinearForms n :=
            iSup₂_le fun R hR => minSpace_le_linearForms
              (hquad R (Finset.mem_union_left _ (hLA R hR))).1
          exact quadInSubspace_le_idealOf hV_le
            ((mem_quadInSubspace_iff_minSpace_le hV_le
              (hquad Q (Finset.mem_union_left _ hQA)).1).mpr
              (le_iSup₂ (f := fun R (_ : R ∈ L) => minSpace R) Q hQL))
        let L' := L ++ [Q]
        have hnd' : L'.Nodup :=
          List.nodup_append.mpr ⟨hnd, List.nodup_singleton Q, fun x hx y hy hxy =>
            hQ_notL ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)⟩
        have hLA' : ∀ R ∈ L', R ∈ 𝒜 := fun R hR => by
          rcases List.mem_append.mp hR with h1 | h2
          · exact hLA R h1
          · exact (List.mem_singleton.mp h2) ▸ hQA
        have hnot' : ∀ i : Fin L'.length, L'[i] ∉ idealOf (spanList (L'.take i.val)) := by
          intro i
          have hlen : L'.length = L.length + 1 := by simp [L']
          by_cases hi : i.val < L.length
          · have hget : L'[i] = L[(⟨i.val, hi⟩ : Fin L.length)] := by
              simp [L', List.getElem_append_left hi]
            have htake : L'.take i.val = L.take i.val := by
              simp [L', List.take_append_of_le_length (le_of_lt hi)]
            rw [hget, htake]
            exact hnot ⟨i.val, hi⟩
          · have hieq : i.val = L.length := by omega
            have hget : L'[i] = Q := by
              simp [L', hieq]
            have htake : L'.take i.val = L := by
              simp [L', hieq]
            rw [hget, htake]
            exact hQnot
        have hk' : 𝒜.card - L'.length ≤ k := by simp [L']; omega
        exact ih L' hnd' hLA' hnot' hk'
      · push Not at hex
        exact ⟨L, hnd, hLA, hnot, hex⟩
  obtain ⟨L, hL_nd, hLA, hL_not, hL_cov⟩ := hgreedy
  -- Claim `cla:3-case3`: each `P ∈ 𝒞` has `StructureCaseIII` with at most `3` elements of `L`.
  have hle3 : ∀ P ∈ 𝒞,
      (univ.filter fun i : Fin L.length => ∃ T, StructureCaseIII L[i] P T).card ≤ 3 := by
    intro P hP
    by_contra hgt
    let S := univ.filter fun i : Fin L.length => ∃ T, StructureCaseIII L[i] P T
    have h4 : 4 ≤ S.card := by dsimp only [S]; omega
    have hsort_len : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
    have hlt0 : 0 < (S.sort (· ≤ ·)).length := by omega
    have hlt1 : 1 < (S.sort (· ≤ ·)).length := by omega
    have hlt2 : 2 < (S.sort (· ≤ ·)).length := by omega
    have hlt3 : 3 < (S.sort (· ≤ ·)).length := by omega
    let i₀ : Fin L.length := (S.sort (· ≤ ·))[0]'hlt0
    let i₁ : Fin L.length := (S.sort (· ≤ ·))[1]'hlt1
    let i₂ : Fin L.length := (S.sort (· ≤ ·))[2]'hlt2
    let i₃ : Fin L.length := (S.sort (· ≤ ·))[3]'hlt3
    have hstrict : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp
        fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    have hpw_lt := List.pairwise_iff_getElem.mp hstrict
    have h01 : i₀ < i₁ := hpw_lt 0 1 hlt0 hlt1 (by omega)
    have h12 : i₁ < i₂ := hpw_lt 1 2 hlt1 hlt2 (by omega)
    have h23 : i₂ < i₃ := hpw_lt 2 3 hlt2 hlt3 (by omega)
    have hmemS : ∀ (idx : ℕ) (hidx : idx < (S.sort (· ≤ ·)).length),
        (S.sort (· ≤ ·))[idx]'hidx ∈ S := fun idx hidx =>
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx)
    have hP_info := hquad P (Finset.mem_union_right _ hP)
    have hbounds : ∀ (i : Fin L.length), i ∈ S →
        Module.finrank ℂ (minSpace P) ≤ 4 ∧
        2 ≤ Module.finrank ℂ (minSpace L[i] ⊓ minSpace P : Submodule ℂ _) ∧
        L[i] ∈ idealOf (minSpace L[i] ⊓ minSpace P) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨T, hIII⟩
      have hLi_info := hquad L[i] (Finset.mem_union_left _ (hLA L[i] (List.getElem_mem _)))
      have hb := structureCaseIII_minSpace_bounds hLi_info.1 hP_info.1 hLi_info.2 hP_info.2 hIII
      exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩
    let U := minSpace P
    let U₀ := minSpace L[i₀] ⊓ U
    let U₁ := minSpace L[i₁] ⊓ U
    let U₂ := minSpace L[i₂] ⊓ U
    let U₃ := minSpace L[i₃] ⊓ U
    have hb₀ := hbounds i₀ (hmemS 0 hlt0)
    have hb₁ := hbounds i₁ (hmemS 1 hlt1)
    have hb₂ := hbounds i₂ (hmemS 2 hlt2)
    have hb₃ := hbounds i₃ (hmemS 3 hlt3)
    have htake_le : ∀ (j k : Fin L.length), j < k → minSpace L[j] ≤ spanList (L.take k.val) := by
      intro j k hjk
      have hmem_take : L[j] ∈ L.take k.val := by
        have hlen_t : j.val < (L.take k.val).length := by simp; omega
        have hget : (L.take k.val)[j.val]'hlen_t = L[j] := by simp
        rw [← hget]
        exact List.getElem_mem hlen_t
      exact le_iSup₂ (f := fun R (_ : R ∈ L.take k.val) => minSpace R) L[j] hmem_take
    have hnot10 : ¬ U₁ ≤ U₀ := by
      intro hle
      have hle_take : U₁ ≤ spanList (L.take i₁.val) :=
        hle.trans (inf_le_left.trans (htake_le i₀ i₁ h01))
      exact hL_not i₁ (Ideal.span_mono hle_take hb₁.2.2)
    have hnot201 : ¬ U₂ ≤ U₁ ⊔ U₀ := by
      intro hle
      have hle_take : U₂ ≤ spanList (L.take i₂.val) :=
        hle.trans (sup_le (inf_le_left.trans (htake_le i₁ i₂ h12))
          (inf_le_left.trans (htake_le i₀ i₂ (h01.trans h12))))
      exact hL_not i₂ (Ideal.span_mono hle_take hb₂.2.2)
    have hnot3012 : ¬ U₃ ≤ U₁ ⊔ U₀ ⊔ U₂ := by
      intro hle
      have hle_take : U₃ ≤ spanList (L.take i₃.val) :=
        hle.trans (sup_le (sup_le
          (inf_le_left.trans (htake_le i₁ i₃ (h12.trans h23)))
          (inf_le_left.trans (htake_le i₀ i₃ ((h01.trans h12).trans h23))))
          (inf_le_left.trans (htake_le i₂ i₃ h23)))
      exact hL_not i₃ (Ideal.span_mono hle_take hb₃.2.2)
    have : FiniteDimensional ℂ U :=
      finiteDimensional_of_le_linearForms (minSpace_le_linearForms hP_info.1)
    have hsup_eq : U₁ ⊔ U₀ ⊔ U₂ = U :=
      sup_three_subspaces_eq_of_finrank_le_four hb₀.1 inf_le_right inf_le_right inf_le_right
        hb₀.2.1 hnot10 hnot201
    exact hnot3012 (hsup_eq.symm ▸ inf_le_right)
  -- Double counting gives `L.length ≤ 3 / δ`.
  have hL_len : (L.length : ℝ) ≤ 3 / δ := by
    have hsum_eq : ∑ i : Fin L.length,
          (𝒞.filter fun P => ∃ T, StructureCaseIII L[i] P T).card =
        ∑ P ∈ 𝒞, (univ.filter fun i : Fin L.length => ∃ T, StructureCaseIII L[i] P T).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlo : (L.length : ℝ) * (δ * (𝒞.card : ℝ)) ≤
        ∑ i : Fin L.length, ((𝒞.filter fun P => ∃ T, StructureCaseIII L[i] P T).card : ℝ) := by
      calc (L.length : ℝ) * (δ * (𝒞.card : ℝ))
          = ∑ _i : Fin L.length, δ * (𝒞.card : ℝ) := by simp
        _ ≤ ∑ i : Fin L.length,
              ((𝒞.filter fun P => ∃ T, StructureCaseIII L[i] P T).card : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hset : ({P : MvPolynomial (Fin n) ℂ | P ∈ 𝒞 ∧ ∃ T, StructureCaseIII L[i] P T}) =
                ((𝒞.filter fun P => ∃ T, StructureCaseIII L[i] P T) : Set _) := by
              ext P; simp
            have hd := hdeg L[i] (hLA L[i] (List.getElem_mem _))
            rwa [hset, Set.ncard_coe_finset] at hd
    have hhi : (∑ P ∈ 𝒞, ((univ.filter fun i : Fin L.length =>
          ∃ T, StructureCaseIII L[i] P T).card : ℝ)) ≤ 3 * (𝒞.card : ℝ) := by
      have hnat : ∑ P ∈ 𝒞, (univ.filter fun i : Fin L.length =>
            ∃ T, StructureCaseIII L[i] P T).card ≤ 3 * 𝒞.card := by
        calc _ ≤ ∑ _P ∈ 𝒞, 3 := Finset.sum_le_sum fun P hP => hle3 P hP
          _ = 3 * 𝒞.card := by simp [mul_comm]
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    have hsum_R : ∑ i : Fin L.length,
          ((𝒞.filter fun P => ∃ T, StructureCaseIII L[i] P T).card : ℝ) =
        ∑ P ∈ 𝒞, ((univ.filter fun i : Fin L.length =>
          ∃ T, StructureCaseIII L[i] P T).card : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_eq]
    have hCpos : (0 : ℝ) < (𝒞.card : ℝ) := by exact_mod_cast h𝒞.card_pos
    have hcomb : (L.length : ℝ) * δ * (𝒞.card : ℝ) ≤ 3 * (𝒞.card : ℝ) := by
      rw [mul_assoc]
      exact hlo.trans (hsum_R ▸ hhi)
    have hle : (L.length : ℝ) * δ ≤ 3 := le_of_mul_le_mul_right hcomb hCpos
    exact (le_div_iff₀ hδ0).mpr hle
  -- Bound `dim(spanList L) ≤ 4 * L.length ≤ 12 / δ`.
  have hQ_dim4 : ∀ Q ∈ L, Module.finrank ℂ (minSpace Q) ≤ 4 := by
    intro Q hQL
    have hQA := hLA Q hQL
    have hpos : (0 : ℝ) < δ * (𝒞.card : ℝ) := mul_pos hδ0 (by exact_mod_cast h𝒞.card_pos)
    have hne : ({P : MvPolynomial (Fin n) ℂ | P ∈ 𝒞 ∧ ∃ T, StructureCaseIII Q P T}).Nonempty := by
      rw [← Set.ncard_pos
        (s := {P : MvPolynomial (Fin n) ℂ | P ∈ 𝒞 ∧ ∃ T, StructureCaseIII Q P T})
        (𝒞.finite_toSet.subset fun _ h => h.1)]
      have hgt : (0 : ℝ) < ({P : MvPolynomial (Fin n) ℂ |
          P ∈ 𝒞 ∧ ∃ T, StructureCaseIII Q P T}).ncard := lt_of_lt_of_le hpos (hdeg Q hQA)
      exact_mod_cast hgt
    rcases hne with ⟨P, hP, T, hIII⟩
    have hQi := hquad Q (Finset.mem_union_left _ hQA)
    have hPi := hquad P (Finset.mem_union_right _ hP)
    exact (structureCaseIII_minSpace_bounds hQi.1 hPi.1 hQi.2 hPi.2 hIII).1
  have hV_le : spanList L ≤ LinearForms n :=
    iSup₂_le fun Q hQ => minSpace_le_linearForms (hquad Q (Finset.mem_union_left _ (hLA Q hQ))).1
  have hV_dim : Module.finrank ℂ (spanList L) ≤ 4 * L.length := by
    have haux : ∀ L' : List (MvPolynomial (Fin n) ℂ),
        (∀ Q ∈ L', Q ∈ L) → Module.finrank ℂ (spanList L') ≤ 4 * L'.length := by
      intro L'
      induction L' with
      | nil =>
        intro _
        have hbot : spanList [] = ⊥ := by simp [spanList]
        rw [hbot, finrank_bot]
        simp
      | cons a t ih =>
        intro hsub
        have ha : a ∈ L := hsub a List.mem_cons_self
        have ht : ∀ Q ∈ t, Q ∈ L := fun Q hQ => hsub Q (List.mem_cons_of_mem a hQ)
        have heq : spanList (a :: t) = minSpace a ⊔ spanList t := by
          simp [spanList, iSup_or, iSup_sup_eq]
        rw [heq, List.length_cons]
        have := finiteDimensional_of_le_linearForms
          (minSpace_le_linearForms (hquad a (Finset.mem_union_left _ (hLA a ha))).1)
        have hsub_t : spanList t ≤ LinearForms n :=
          iSup₂_le fun Q hQ => minSpace_le_linearForms
            (hquad Q (Finset.mem_union_left _ (hLA Q (ht Q hQ)))).1
        have := finiteDimensional_of_le_linearForms hsub_t
        have := Submodule.finrank_sup_add_finrank_inf_eq (minSpace a) (spanList t)
        have := hQ_dim4 a ha
        have := ih ht
        omega
    exact haux L fun _ h => h
  refine ⟨spanList L, hV_le, ?_, hL_cov⟩
  have h1 : (Module.finrank ℂ (spanList L) : ℝ) ≤ 4 * (L.length : ℝ) := by exact_mod_cast hV_dim
  have h43 : (4 : ℝ) * (3 / δ) = 12 / δ := by ring
  linarith

/-- Claim 5.4 (`cla:VforP3`): for any `δ`-PSG configuration `𝒬`, there exists `V'' ≤ LinearForms n`
with `dim V'' ≤ 1200 / δ` such that `𝒬₃ ⊆ idealOf V''`. -/
theorem exists_partQ3_ideal {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)} {δ : ℝ}
    (hδ0 : 0 < δ) (h𝒬 : IsDeltaPSGConfig 𝒬 δ) :
    ∃ V'' : Submodule ℂ (MvPolynomial (Fin n) ℂ),
      V'' ≤ LinearForms n ∧ (Module.finrank ℂ V'' : ℝ) ≤ 1200 / δ ∧
      ∀ Q ∈ partQ3 𝒬 δ, Q ∈ idealOf V'' := by
  classical
  by_cases hQne : 𝒬.Nonempty
  · let 𝒬₃ : Finset (MvPolynomial (Fin n) ℂ) := 𝒬.filter fun Q => Q ∈ partQ3 𝒬 δ
    have hunion : 𝒬₃ ∪ 𝒬 = 𝒬 := Finset.union_eq_right.mpr (Finset.filter_subset _ _)
    obtain ⟨V'', hV''_le, hV''_dim, hcov⟩ :=
      exists_case2_ideal_cover (𝒜 := 𝒬₃) (𝒞 := 𝒬) (δ := δ / 100)
        (by linarith) hQne (by rw [hunion]; exact h𝒬.1)
        (fun Q hQ => by
          have hQ3 : Q ∈ partQ3 𝒬 δ := (Finset.mem_filter.mp hQ).2
          have hsub : psgNeighborsIII 𝒬 Q ⊆
              {P : MvPolynomial (Fin n) ℂ | P ∈ 𝒬 ∧ ∃ T, StructureCaseIII Q P T} :=
            fun P ⟨hPm, _, T, _, _, _, _, hIII⟩ => ⟨hPm, T, hIII⟩
          have hnc : (psgNeighborsIII 𝒬 Q).ncard ≤
              ({P : MvPolynomial (Fin n) ℂ | P ∈ 𝒬 ∧ ∃ T, StructureCaseIII Q P T}).ncard :=
            Set.ncard_le_ncard hsub (𝒬.finite_toSet.subset fun _ h => h.1)
          exact hQ3.2.trans (by exact_mod_cast hnc))
    refine ⟨V'', hV''_le, ?_, fun Q hQ => hcov Q (Finset.mem_filter.mpr ⟨hQ.1, hQ⟩)⟩
    have h1200 : 12 / (δ / 100) = 1200 / δ := by field_simp; ring
    linarith
  · refine ⟨⊥, bot_le, by simp only [finrank_bot, Nat.cast_zero]; positivity, fun Q hQ => ?_⟩
    exact absurd ⟨Q, hQ.1⟩ hQne

/-! ### Section 5.3: Covering `𝒬` by `⟨V⟩ + span 𝒥` with high rank distance (`cla:Iexists`) -/

/-- Claim 5.5 (`cla:Iexists`, including the rank-distance strengthening of `main-amir.tex:1462-1474`
and `main-amir.tex:1872`): for any `δ`-PSG configuration `𝒬`, there exist `V ≤ LinearForms n` and
`𝒥 ⊆ 𝒬` with `dim V ≤ 3010000 / δ ^ 2`, `|𝒥| ≤ 1000 / δ`, `𝒬 ⊆ span 𝒥 ⊔ ⟨V⟩`, and such that
every nonzero `R ∈ span 𝒥` satisfies `2 < sRank (restrictPerp V hV R)`. -/
theorem exists_subspace_and_high_rank_basis {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h𝒬 : IsDeltaPSGConfig 𝒬 δ) :
    ∃ (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) (hV : V ≤ LinearForms n)
      (𝒥 : Finset (MvPolynomial (Fin n) ℂ)),
      𝒥 ⊆ 𝒬 ∧
      (Module.finrank ℂ V : ℝ) ≤ 3010000 / δ ^ 2 ∧
      (𝒥.card : ℝ) ≤ 1000 / δ ∧
      (∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
        (idealOf V).restrictScalars ℂ) ∧
      (∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
        2 < sRank (restrictPerp V hV R)) := by
  classical
  have := finiteDimensional_linearForms n
  obtain ⟨ℐ, V', hℐ_sub, hℐ_card, hV'_le, hV'_dim, hQ2_cov⟩ :=
    exists_partQ2_cover hδ0 hδ1 h𝒬
  obtain ⟨V'', hV''_le, hV''_dim, hQ3_cov⟩ := exists_partQ3_ideal hδ0 h𝒬
  let V₀ : Submodule ℂ (MvPolynomial (Fin n) ℂ) := V' ⊔ V''
  have hV₀_le : V₀ ≤ LinearForms n := sup_le hV'_le hV''_le
  have hV₀_dim : (Module.finrank ℂ V₀ : ℝ) ≤ 3001200 / δ ^ 2 := by
    have := finiteDimensional_of_le_linearForms hV'_le
    have := finiteDimensional_of_le_linearForms hV''_le
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V' V''
    change Module.finrank ℂ V₀ + _ = _ at hsup
    have hle : (Module.finrank ℂ V₀ : ℝ) ≤
        (Module.finrank ℂ V' : ℝ) + (Module.finrank ℂ V'' : ℝ) := by
      exact_mod_cast (by omega : Module.finrank ℂ V₀ ≤ Module.finrank ℂ V' + Module.finrank ℂ V'')
    have h1200 : 1200 / δ ≤ 1200 / δ ^ 2 := by
      rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith
    have hsum : (3000000 : ℝ) / δ ^ 2 + 1200 / δ ^ 2 = 3001200 / δ ^ 2 := by ring
    linarith
  -- Target covered subspace for any `𝒥 ⊆ 𝒬`: `span 𝒥 ⊔ idealOf V₀`.
  let covSub : Finset (MvPolynomial (Fin n) ℂ) → Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    fun 𝒥 => Submodule.span ℂ (𝒥 : Set _) ⊔ (idealOf V₀).restrictScalars ℂ
  let covSet : Finset (MvPolynomial (Fin n) ℂ) → Finset (MvPolynomial (Fin n) ℂ) :=
    fun 𝒥 => 𝒬.filter fun Q => Q ∈ covSub 𝒥
  -- Initially `𝒬₂ ∪ 𝒬₃ ⊆ covSet ℐ`.
  have hQ23_init : ∀ Q ∈ 𝒬, Q ∈ partQ2 𝒬 δ ∨ Q ∈ partQ3 𝒬 δ → Q ∈ covSet ℐ := by
    intro Q hQm h23
    refine Finset.mem_filter.mpr ⟨hQm, ?_⟩
    rcases h23 with h2 | h3
    · have hmem := hQ2_cov Q h2
      have hq_le : quadInSubspace V' ≤ (idealOf V₀).restrictScalars ℂ := fun x hx =>
        quadInSubspace_le_idealOf hV₀_le
          ⟨Algebra.adjoin_mono (fun _ h => Submodule.mem_sup_left h) hx.1, hx.2⟩
      exact (sup_le_sup (le_refl _) hq_le) hmem
    · exact Submodule.mem_sup_right
        (Ideal.span_mono (fun _ h => Submodule.mem_sup_right h) (hQ3_cov Q h3))
  -- Claim `cla:2nd-proc`: greedy loop adding `P ∈ 𝒬 \ covSet 𝒥` with `≥ (δ/300)m` Case-(i)
  -- neighbors in `covSet 𝒥` increases `|covSet 𝒥|` by `≥ (δ/300)m` per step.
  have hstep_cov : ∀ (𝒥 : Finset (MvPolynomial (Fin n) ℂ)) (P : MvPolynomial (Fin n) ℂ),
      P ∈ 𝒬 → P ∉ covSet 𝒥 →
      (δ / 300) * (𝒬.card : ℝ) ≤ (psgNeighborsI 𝒬 P ∩ (covSet 𝒥 : Set _)).ncard →
      ((covSet 𝒥).card : ℝ) + (δ / 300) * (𝒬.card : ℝ) ≤ ((covSet (insert P 𝒥)).card : ℝ) := by
    intro 𝒥 P hPm hPnot hdegP
    let A : Finset (MvPolynomial (Fin n) ℂ) :=
      (covSet 𝒥).filter fun Q => Q ∈ psgNeighborsI 𝒬 P
    have hA_eq : (A : Set _) = psgNeighborsI 𝒬 P ∩ (covSet 𝒥 : Set _) := by
      ext Q; simp [A, and_comm]
    have hA_card : (δ / 300) * (𝒬.card : ℝ) ≤ (A.card : ℝ) := by
      rwa [← hA_eq, Set.ncard_coe_finset] at hdegP
    -- Each `Q ∈ A` yields a witness `P' ∈ 𝒬 \ covSet 𝒥` lying in `covSet (insert P 𝒥)`.
    have hwit : ∀ Q ∈ A, ∃ P' ∈ 𝒬, P' ∉ covSet 𝒥 ∧ P' ∈ covSet (insert P 𝒥) ∧
        P' ∈ Submodule.span ℂ ({P, Q} : Set _) ∧ P' ≠ P ∧ P' ≠ Q := by
      intro Q hQ
      have hQcov : Q ∈ covSet 𝒥 := (Finset.mem_filter.mp hQ).1
      have hQI : Q ∈ psgNeighborsI 𝒬 P := (Finset.mem_filter.mp hQ).2
      rcases hQI with ⟨hQm, hQP, P', hP'm, hP'P, hP'Q, hP'sp⟩
      change P' ∈ Submodule.span ℂ ({P, Q} : Set _) at hP'sp
      have hcov_mono : covSub 𝒥 ≤ covSub (insert P 𝒥) :=
        sup_le_sup (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert P 𝒥))) le_rfl
      have hP'_not : P' ∉ covSet 𝒥 := by
        intro hP'cov
        apply hPnot
        refine Finset.mem_filter.mpr ⟨hPm, ?_⟩
        have hP_sp : P ∈ Submodule.span ℂ ({Q, P'} : Set _) := by
          have hP'sp' : P' ∈ Submodule.span ℂ ({Q, P} : Set _) := by
            simpa [Set.pair_comm] using hP'sp
          exact mem_span_pair_swap (h𝒬.2.1.2 Q hQm P' hP'm hP'Q.symm) hP'sp'
        have hle : Submodule.span ℂ ({Q, P'} : Set _) ≤ covSub 𝒥 := by
          rw [Submodule.span_le]
          intro x hx
          rcases hx with hx | hx
          · rw [hx]; exact (Finset.mem_filter.mp hQcov).2
          · rw [Set.mem_singleton_iff.mp hx]; exact (Finset.mem_filter.mp hP'cov).2
        exact hle hP_sp
      have hP'_in : P' ∈ covSet (insert P 𝒥) := by
        refine Finset.mem_filter.mpr ⟨hP'm, ?_⟩
        have hle : Submodule.span ℂ ({P, Q} : Set _) ≤ covSub (insert P 𝒥) := by
          rw [Submodule.span_le]
          intro x hx
          rcases hx with hx | hx
          · rw [hx]
            exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_insert_self P 𝒥))
          · rw [Set.mem_singleton_iff.mp hx]; exact hcov_mono (Finset.mem_filter.mp hQcov).2
        exact hle hP'sp
      exact ⟨P', hP'm, hP'_not, hP'_in, hP'sp, hP'P, hP'Q⟩
    have hwit' : ∀ Q, ∃ P', Q ∈ A → P' ∈ 𝒬 ∧ P' ∉ covSet 𝒥 ∧ P' ∈ covSet (insert P 𝒥) ∧
        P' ∈ Submodule.span ℂ ({P, Q} : Set _) ∧ P' ≠ P ∧ P' ≠ Q := fun Q =>
      if hQ : Q ∈ A then let ⟨P', h⟩ := hwit Q hQ; ⟨P', fun _ => h⟩
      else ⟨0, fun h => absurd h hQ⟩
    choose f hf using hwit'
    have hfinj : Set.InjOn f (A : Set _) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      by_contra h12
      have h1 := hf Q₁ hQ₁
      have h2 := hf Q₂ hQ₂
      have hQ₁m : Q₁ ∈ 𝒬 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₁).1).1
      have hQ₂m : Q₂ ∈ 𝒬 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₂).1).1
      have hQ₁cov : Q₁ ∈ covSub 𝒥 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₁).1).2
      have hQ₂cov : Q₂ ∈ covSub 𝒥 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₂).1).2
      have hsp1 := h1.2.2.2.1
      have hsp2 : f Q₁ ∈ Submodule.span ℂ ({P, Q₂} : Set _) := heq ▸ h2.2.2.2.1
      rw [Submodule.mem_span_pair] at hsp1 hsp2
      rcases hsp1 with ⟨a₁, b₁, hab₁⟩
      rcases hsp2 with ⟨a₂, b₂, hab₂⟩
      have hcomb : (a₁ - a₂) • P = b₂ • Q₂ - b₁ • Q₁ := by
        rw [sub_smul]; linear_combination hab₁ - hab₂
      by_cases ha : a₁ = a₂
      · rw [ha, sub_self, zero_smul] at hcomb
        have hli := h𝒬.2.1.2 Q₁ hQ₁m Q₂ hQ₂m h12
        have hb₁0 : b₁ = 0 := by
          have := (Fintype.linearIndependent_iff.mp hli) ![-b₁, b₂] (by
            simpa [Fin.sum_univ_two, neg_smul, add_comm, ← sub_eq_add_neg] using hcomb.symm) 0
          simpa using this
        rw [hb₁0, zero_smul, add_zero] at hab₁
        have hliP := h𝒬.2.1.2 P hPm (f Q₁) h1.1 h1.2.2.2.2.1.symm
        have := (Fintype.linearIndependent_iff.mp hliP) ![a₁, -1] (by
          simp [Fin.sum_univ_two, hab₁]) 1
        simp at this
      · apply hPnot
        refine Finset.mem_filter.mpr ⟨hPm, ?_⟩
        have hPeq : P = (a₁ - a₂)⁻¹ • (b₂ • Q₂ - b₁ • Q₁) := by
          have := congrArg ((a₁ - a₂)⁻¹ • ·) hcomb
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha), one_smul] at this
        rw [hPeq]
        exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ hQ₂cov)
          (Submodule.smul_mem _ _ hQ₁cov))
    have hdisj : Disjoint (covSet 𝒥) (A.image f) := by
      rw [Finset.disjoint_left]
      intro x hx hximg
      rcases Finset.mem_image.mp hximg with ⟨Q, hQ, rfl⟩
      exact (hf Q hQ).2.1 hx
    have hsub_cov : covSet 𝒥 ∪ A.image f ⊆ covSet (insert P 𝒥) := by
      have hcov_mono : covSub 𝒥 ≤ covSub (insert P 𝒥) :=
        sup_le_sup (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert P 𝒥))) le_rfl
      refine Finset.union_subset ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          hcov_mono (Finset.mem_filter.mp hx).2⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨Q, hQ, rfl⟩
        exact (hf Q hQ).2.2.1
    have hcard_le : (covSet 𝒥).card + A.card ≤ (covSet (insert P 𝒥)).card := by
      rw [← Finset.card_image_of_injOn hfinj, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub_cov
    have hcardR : ((covSet 𝒥).card : ℝ) + (A.card : ℝ) ≤ ((covSet (insert P 𝒥)).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  -- Run the greedy loop starting from `𝒥 = ℐ`.
  have hproc2 : ∃ 𝒥₁ : Finset (MvPolynomial (Fin n) ℂ),
      ℐ ⊆ 𝒥₁ ∧ 𝒥₁ ⊆ 𝒬 ∧
      ((𝒥₁.card : ℝ) - (ℐ.card : ℝ)) * ((δ / 300) * (𝒬.card : ℝ)) ≤ (𝒬.card : ℝ) ∧
      ∀ P ∈ 𝒬, P ∉ covSet 𝒥₁ →
        ((psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)).ncard : ℝ) < (δ / 300) * (𝒬.card : ℝ) := by
    suffices ∀ k : ℕ, ∀ 𝒥 : Finset (MvPolynomial (Fin n) ℂ),
        ℐ ⊆ 𝒥 → 𝒥 ⊆ 𝒬 → 𝒬.card - 𝒥.card ≤ k →
        ((𝒥.card : ℝ) - (ℐ.card : ℝ)) * ((δ / 300) * (𝒬.card : ℝ)) ≤ ((covSet 𝒥).card : ℝ) →
        ∃ 𝒥₁ : Finset (MvPolynomial (Fin n) ℂ),
          ℐ ⊆ 𝒥₁ ∧ 𝒥₁ ⊆ 𝒬 ∧
          ((𝒥₁.card : ℝ) - (ℐ.card : ℝ)) * ((δ / 300) * (𝒬.card : ℝ)) ≤ (𝒬.card : ℝ) ∧
          ∀ P ∈ 𝒬, P ∉ covSet 𝒥₁ →
            ((psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)).ncard : ℝ) < (δ / 300) * (𝒬.card : ℝ) by
      exact this 𝒬.card ℐ (Finset.Subset.refl _) hℐ_sub (by simp) (by simp)
    intro k
    induction k with
    | zero =>
      intro 𝒥 hIJ hJQ hk hbd
      have hJeq : 𝒥 = 𝒬 := Finset.eq_of_subset_of_card_le hJQ (by omega)
      refine ⟨𝒥, hIJ, hJQ, hbd.trans (by exact_mod_cast Finset.card_filter_le _ _),
        fun P hPm hPnot => ?_⟩
      exact absurd (Finset.mem_filter.mpr
        ⟨hPm, Submodule.mem_sup_left (Submodule.subset_span (hJeq ▸ hPm))⟩) hPnot
    | succ k ih =>
      intro 𝒥 hIJ hJQ hk hbd
      by_cases hex : ∃ P ∈ 𝒬, P ∉ covSet 𝒥 ∧
          (δ / 300) * (𝒬.card : ℝ) ≤ (psgNeighborsI 𝒬 P ∩ (covSet 𝒥 : Set _)).ncard
      · rcases hex with ⟨P, hPm, hPnot, hdegP⟩
        have hP_notJ : P ∉ 𝒥 := fun hPJ =>
          hPnot (Finset.mem_filter.mpr ⟨hPm, Submodule.mem_sup_left (Submodule.subset_span hPJ)⟩)
        have hstep := hstep_cov 𝒥 P hPm hPnot hdegP
        have hbd' : (((insert P 𝒥).card : ℝ) - (ℐ.card : ℝ)) * ((δ / 300) * (𝒬.card : ℝ)) ≤
            ((covSet (insert P 𝒥)).card : ℝ) := by
          rw [Finset.card_insert_of_notMem hP_notJ, Nat.cast_add, Nat.cast_one]
          linarith
        exact ih (insert P 𝒥) (hIJ.trans (Finset.subset_insert _ _)) (Finset.insert_subset hPm hJQ)
          (by rw [Finset.card_insert_of_notMem hP_notJ]; omega) hbd'
      · push Not at hex
        exact ⟨𝒥, hIJ, hJQ, hbd.trans (by exact_mod_cast Finset.card_filter_le _ _), hex⟩
  obtain ⟨𝒥₁, hℐ_J1, hJ1_sub, hJ1_bd, hJ1_term⟩ := hproc2
  have hJ1_card : (𝒥₁.card : ℝ) < 900 / δ := by
    by_cases hQ0 : 𝒬.card = 0
    · have : 𝒥₁ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
        ((Finset.card_le_card hJ1_sub).trans (le_of_eq hQ0)))
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    · have hQpos : (0 : ℝ) < (𝒬.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ0
      have hdiff : ((𝒥₁.card : ℝ) - (ℐ.card : ℝ)) * (δ / 300) ≤ 1 := by
        have : (((𝒥₁.card : ℝ) - (ℐ.card : ℝ)) * (δ / 300)) * (𝒬.card : ℝ) ≤ 1 * (𝒬.card : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right this hQpos
      have h300 : (𝒥₁.card : ℝ) - (ℐ.card : ℝ) ≤ 300 / δ := by
        rw [le_div_iff₀ hδ0]; linarith
      have h900 : (600 : ℝ) / δ + 300 / δ = 900 / δ := by ring
      linarith
  -- Remainder `Rset = 𝒬 \ covSet 𝒥₁` is a `(δ / 2)`-SG vector configuration, so `dim ≤ 24 / δ`.
  let Rset : Finset (MvPolynomial (Fin n) ℂ) := 𝒬 \ covSet 𝒥₁
  have hRset_sg : IsDeltaSGVectors Rset (δ / 2) := by
    refine ⟨⟨fun v hv => h𝒬.2.1.1 v (Finset.sdiff_subset hv),
      fun u hu v hv huv => h𝒬.2.1.2 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv⟩, ?_⟩
    intro P hP
    have hPm : P ∈ 𝒬 := (Finset.mem_sdiff.mp hP).1
    have hPnot : P ∉ covSet 𝒥₁ := (Finset.mem_sdiff.mp hP).2
    have hcov_mono_IJ : covSub ℐ ≤ covSub 𝒥₁ :=
      sup_le_sup (Submodule.span_mono (Finset.coe_subset.mpr hℐ_J1)) le_rfl
    have hP_Q1 : P ∈ partQ1 𝒬 δ := by
      refine ⟨hPm, fun h2 => hPnot ?_, fun h3 => hPnot ?_⟩
      · have hm := hQ23_init P hPm (Or.inl h2)
        exact Finset.mem_filter.mpr ⟨hPm, hcov_mono_IJ (Finset.mem_filter.mp hm).2⟩
      · have hm := hQ23_init P hPm (Or.inr h3)
        exact Finset.mem_filter.mpr ⟨hPm, hcov_mono_IJ (Finset.mem_filter.mp hm).2⟩
    have hdegI := partQ1_psgNeighborsI_ge h𝒬 hP_Q1
    have hdegB := hJ1_term P hPm hPnot
    let good := {Q : MvPolynomial (Fin n) ℂ | Q ∈ Rset ∧ Q ≠ P ∧
      ∃ T ∈ Rset, T ≠ P ∧ T ≠ Q ∧ T ∈ Submodule.span ℂ ({P, Q} : Set _)}
    let bad := {Q : MvPolynomial (Fin n) ℂ | Q ∈ psgNeighborsI 𝒬 P ∧ Q ∈ Rset ∧ Q ∉ good}
    -- Injection from `bad` into `psgNeighborsI 𝒬 P ∩ covSet 𝒥₁`.
    have hbad_wit : ∀ Q ∈ bad, ∃ T ∈ psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _),
        T ∈ Submodule.span ℂ ({P, Q} : Set _) := by
      intro Q ⟨⟨hQm, hQP, T, hTm, hTP, hTQ, hTsp⟩, hQR, hQnot⟩
      have hTcov : T ∈ covSet 𝒥₁ := by
        by_contra hTnot
        exact hQnot ⟨hQR, hQP, T, Finset.mem_sdiff.mpr ⟨hTm, hTnot⟩, hTP, hTQ, hTsp⟩
      have hTI : T ∈ psgNeighborsI 𝒬 P :=
        ⟨hTm, hTP, Q, hQm, hQP, hTQ.symm,
          mem_span_pair_swap (h𝒬.2.1.2 P hPm T hTm hTP.symm) hTsp⟩
      exact ⟨T, ⟨hTI, hTcov⟩, hTsp⟩
    have hbad_wit' : ∀ Q, ∃ T, Q ∈ bad → T ∈ psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _) ∧
        T ∈ Submodule.span ℂ ({P, Q} : Set _) := fun Q =>
      if hQ : Q ∈ bad then let ⟨T, h1, h2⟩ := hbad_wit Q hQ; ⟨T, fun _ => ⟨h1, h2⟩⟩
      else ⟨0, fun h => absurd h hQ⟩
    choose g hg using hbad_wit'
    have hginj : Set.InjOn g bad := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      by_contra h12
      have h1 := hg Q₁ hQ₁
      have h2 := hg Q₂ hQ₂
      have hTm := h1.1.1.1
      have hTP := h1.1.1.2.1
      have hQ₂_sp : Q₂ ∈ Submodule.span ℂ ({P, g Q₁} : Set _) :=
        mem_span_pair_swap (h𝒬.2.1.2 P hPm (g Q₁) hTm hTP.symm) (heq ▸ h2.2)
      have hle : Submodule.span ℂ ({P, g Q₁} : Set _) ≤ Submodule.span ℂ ({P, Q₁} : Set _) := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact h1.2
      exact hQ₁.2.2 ⟨hQ₁.2.1, hQ₁.1.2.1, Q₂, hQ₂.2.1, hQ₂.1.2.1, Ne.symm h12, hle hQ₂_sp⟩
    have hbad_le : bad.ncard ≤ (psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)).ncard := by
      let badF : Finset (MvPolynomial (Fin n) ℂ) := 𝒬.filter fun Q => Q ∈ bad
      let tgtF : Finset (MvPolynomial (Fin n) ℂ) :=
        𝒬.filter fun Q => Q ∈ psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)
      have hbad_eq : (badF : Set _) = bad := by
        ext Q; simp only [badF, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => h.1.1
      have htgt_eq : (tgtF : Set _) = psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _) := by
        ext Q; simp only [tgtF, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => h.1.1
      rw [← hbad_eq, ← htgt_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
      rw [← Finset.card_image_of_injOn (hbad_eq.symm ▸ hginj)]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨Q, hQ, rfl⟩
      have h1 := hg Q (Finset.mem_filter.mp hQ).2
      exact Finset.mem_filter.mpr ⟨h1.1.1.1, h1.1⟩
    have hsplit : psgNeighborsI 𝒬 P ⊆
        (psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)) ∪ bad ∪ good := by
      intro Q hQ
      by_cases hQcov : Q ∈ covSet 𝒥₁
      · exact Or.inl (Or.inl ⟨hQ, hQcov⟩)
      · have hQR : Q ∈ Rset := Finset.mem_sdiff.mpr ⟨hQ.1, hQcov⟩
        by_cases hQg : Q ∈ good
        · exact Or.inr hQg
        · exact Or.inl (Or.inr ⟨hQ, hQR, hQg⟩)
    have hfin1 : (psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)).Finite :=
      𝒬.finite_toSet.subset fun _ h => h.1.1
    have hfin2 : bad.Finite := 𝒬.finite_toSet.subset fun _ h => h.1.1
    have hfin3 : good.Finite := 𝒬.finite_toSet.subset fun _ h => Finset.sdiff_subset h.1
    have hcard_le : (psgNeighborsI 𝒬 P).ncard ≤
        (psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)).ncard + bad.ncard + good.ncard := by
      calc (psgNeighborsI 𝒬 P).ncard
          ≤ ((psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)) ∪ bad ∪ good).ncard :=
            Set.ncard_le_ncard hsplit ((hfin1.union hfin2).union hfin3)
        _ ≤ ((psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)) ∪ bad).ncard + good.ncard :=
            Set.ncard_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    have hcardR : ((psgNeighborsI 𝒬 P).ncard : ℝ) ≤
        ((psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)).ncard : ℝ) + (bad.ncard : ℝ) +
          (good.ncard : ℝ) := by exact_mod_cast hcard_le
    have hbadR : (bad.ncard : ℝ) ≤ ((psgNeighborsI 𝒬 P ∩ (covSet 𝒥₁ : Set _)).ncard : ℝ) := by
      exact_mod_cast hbad_le
    have hRcard : (Rset.card : ℝ) - 1 ≤ (𝒬.card : ℝ) := by
      have h1 : Rset.card ≤ 𝒬.card := Finset.card_le_card Finset.sdiff_subset
      have h1R : (Rset.card : ℝ) ≤ (𝒬.card : ℝ) := by exact_mod_cast h1
      linarith
    have hgood_ge : (δ / 2) * (𝒬.card : ℝ) ≤ (good.ncard : ℝ) := by linarith
    have hδ2_pos : 0 ≤ δ / 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hRcard hδ2_pos).trans hgood_ge
  have hRset_dim :
      (Module.finrank ℂ (Submodule.span ℂ (Rset : Set (MvPolynomial (Fin n) ℂ))) : ℝ) ≤ 24 / δ := by
    have h :=
      dsw_robust_sg_vectors Rset (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1) hRset_sg
    have h24 : 12 / (δ / 2) = 24 / δ := by field_simp; ring
    linarith
  -- Extract a basis subset `B_R ⊆ Rset` spanning `Rset`, with `|B_R| ≤ 24 / δ`.
  obtain ⟨B_R_set, hBR_sub, hBR_span, hBR_li⟩ :=
    exists_linearIndependent ℂ (Rset : Set (MvPolynomial (Fin n) ℂ))
  have hBR_fin : B_R_set.Finite := Rset.finite_toSet.subset hBR_sub
  let B_R : Finset (MvPolynomial (Fin n) ℂ) := hBR_fin.toFinset
  have hBR_coe : (B_R : Set _) = B_R_set := hBR_fin.coe_toFinset
  have hBR_card : (B_R.card : ℝ) ≤ 24 / δ := by
    have h1 : B_R.card =
        Module.finrank ℂ (Submodule.span ℂ (Rset : Set (MvPolynomial (Fin n) ℂ))) := by
      have hli_coe : LinearIndepOn ℂ id (B_R : Set (MvPolynomial (Fin n) ℂ)) := by rwa [hBR_coe]
      rw [← hBR_span, ← hBR_coe, finrank_span_set_eq_card hli_coe]
      simp
    rw [h1]; exact hRset_dim
  let 𝒥₀ : Finset (MvPolynomial (Fin n) ℂ) := 𝒥₁ ∪ B_R
  have hJ0_sub : 𝒥₀ ⊆ 𝒬 := Finset.union_subset hJ1_sub
    (fun x hx => Finset.sdiff_subset (hBR_sub (hBR_coe ▸ hx)))
  have hJ0_card : (𝒥₀.card : ℝ) ≤ 1000 / δ := by
    have hle : 𝒥₀.card ≤ 𝒥₁.card + B_R.card := Finset.card_union_le _ _
    have hleR : (𝒥₀.card : ℝ) ≤ (𝒥₁.card : ℝ) + (B_R.card : ℝ) := by exact_mod_cast hle
    have h924 : 900 / δ + 24 / δ ≤ 1000 / δ := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hδ0)
    linarith
  have hJ0_cov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥₀ : Set _) ⊔ (idealOf V₀).restrictScalars ℂ := by
    intro Q hQm
    by_cases hQcov : Q ∈ covSet 𝒥₁
    · have hle : covSub 𝒥₁ ≤ Submodule.span ℂ (𝒥₀ : Set _) ⊔ (idealOf V₀).restrictScalars ℂ :=
        sup_le_sup (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)) le_rfl
      exact hle (Finset.mem_filter.mp hQcov).2
    · have hQR : Q ∈ Rset := Finset.mem_sdiff.mpr ⟨hQm, hQcov⟩
      have hQsp : Q ∈ Submodule.span ℂ (B_R : Set _) := by
        rw [hBR_coe, hBR_span]; exact Submodule.subset_span hQR
      exact Submodule.mem_sup_left
        (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hQsp)
  -- Strengthening loop (`main-amir.tex:1462-1474`): while some `0 ≠ R ∈ span 𝒥` has
  -- `sRank (restrictPerp V hV R) ≤ 2`, add `minSpace (restrictPerp V hV R)` (dim `≤ 4`) to `V`
  -- and drop one element from `𝒥`.
  have hstrength : ∀ k : ℕ, ∀ (𝒥 : Finset (MvPolynomial (Fin n) ℂ))
      (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) (hV : V ≤ LinearForms n),
      𝒥 ⊆ 𝒥₀ → 𝒥.card ≤ k →
      Module.finrank ℂ V + 4 * 𝒥.card ≤ Module.finrank ℂ V₀ + 4 * 𝒥₀.card →
      (∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set _) ⊔ (idealOf V).restrictScalars ℂ) →
      ∃ (V' : Submodule ℂ (MvPolynomial (Fin n) ℂ)) (hV' : V' ≤ LinearForms n)
        (𝒥' : Finset (MvPolynomial (Fin n) ℂ)),
        𝒥' ⊆ 𝒥₀ ∧
        Module.finrank ℂ V' ≤ Module.finrank ℂ V₀ + 4 * 𝒥₀.card ∧
        (∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥' : Set _) ⊔ (idealOf V').restrictScalars ℂ) ∧
        (∀ R ∈ Submodule.span ℂ (𝒥' : Set _), R ≠ 0 → 2 < sRank (restrictPerp V' hV' R)) := by
    intro k
    induction k with
    | zero =>
      intro 𝒥 V hV hJsub hk hdim hcov
      have h0 : 𝒥 = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨V, hV, 𝒥, hJsub, by omega, hcov, fun R hR hR0 => ?_⟩
      rw [h0, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hR
      exact absurd hR hR0
    | succ k ih =>
      intro 𝒥 V hV hJsub hk hdim hcov
      by_cases hex : ∃ R ∈ Submodule.span ℂ (𝒥 : Set _), R ≠ 0 ∧ sRank (restrictPerp V hV R) ≤ 2
      · rcases hex with ⟨R, hR, hR0, hsr⟩
        have hR2 : R.IsHomogeneous 2 := by
          refine Submodule.span_induction ?_ (isHomogeneous_zero (Fin n) ℂ 2)
            (fun _ _ _ _ ha hb => ha.add hb)
            (fun c _ _ ha => Submodule.smul_mem (QuadForms n) c ha) hR
          intro x hx; exact (h𝒬.1 x (hJ0_sub (hJsub hx))).1
        let L := restrictPerp V hV R
        have hL2 : L.IsHomogeneous 2 := restrictPerp_isHomogeneous hV hR2
        have hL_dim : Module.finrank ℂ (minSpace L) ≤ 4 :=
          (finrank_minSpace_le_two_mul_sRank hL2).trans (by dsimp only [L]; omega)
        let V₁ := V ⊔ minSpace L
        have hV₁_le : V₁ ≤ LinearForms n := sup_le hV (minSpace_le_linearForms hL2)
        have hV₁_dim : Module.finrank ℂ V₁ ≤ Module.finrank ℂ V + 4 := by
          have := finiteDimensional_of_le_linearForms hV
          have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hL2)
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (minSpace L)
          change Module.finrank ℂ V₁ + _ = _ at hsup
          omega
        have hR_idV1 : R ∈ idealOf V₁ := by
          have hsub_id : R - L ∈ idealOf V₁ :=
            Ideal.span_mono (fun _ h => Submodule.mem_sup_left h)
              (sub_restrictPerp_mem_idealOf hV R)
          have hL_id : L ∈ idealOf V₁ :=
            quadInSubspace_le_idealOf hV₁_le
              ((mem_quadInSubspace_iff_minSpace_le hV₁_le hL2).mpr le_sup_right)
          simpa using Ideal.add_mem _ hsub_id hL_id
        rw [Submodule.mem_span_finset] at hR
        rcases hR with ⟨c, _, hRsum⟩
        have hex_Q : ∃ Q₀ ∈ 𝒥, c Q₀ ≠ 0 := by
          by_contra hall; push Not at hall
          apply hR0; rw [← hRsum]
          exact Finset.sum_eq_zero fun x hx => by simp [hall x hx]
        rcases hex_Q with ⟨Q₀, hQ₀, hc0⟩
        let 𝒥₁ := 𝒥.erase Q₀
        have hcard1 : 𝒥₁.card + 1 = 𝒥.card := Finset.card_erase_add_one hQ₀
        have hQ₀_in : Q₀ ∈ Submodule.span ℂ (𝒥₁ : Set _) ⊔ (idealOf V₁).restrictScalars ℂ := by
          have hsum_eq : c Q₀ • Q₀ + ∑ x ∈ 𝒥₁, c x • x = R := by
            rw [← Finset.add_sum_erase _ _ hQ₀] at hRsum; exact hRsum
          have hQ₀_eq : Q₀ = (c Q₀)⁻¹ • R - ∑ x ∈ 𝒥₁, ((c Q₀)⁻¹ * c x) • x := by
            have h1 : c Q₀ • Q₀ = R - ∑ x ∈ 𝒥₁, c x • x := by rw [← hsum_eq]; abel
            have h2 := congrArg ((c Q₀)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_sub, Finset.smul_sum] at h2
            simpa [smul_smul] using h2
          rw [hQ₀_eq, sub_eq_add_neg, add_comm]
          refine Submodule.add_mem_sup (neg_mem (Submodule.sum_mem _ fun x hx =>
            Submodule.smul_mem _ _ (Submodule.subset_span hx))) ?_
          change (c Q₀)⁻¹ • R ∈ idealOf V₁
          rw [← C_mul']
          exact Ideal.mul_mem_left _ (C (c Q₀)⁻¹) hR_idV1
        have hcov₁ : ∀ Q ∈ 𝒬,
            Q ∈ Submodule.span ℂ (𝒥₁ : Set _) ⊔ (idealOf V₁).restrictScalars ℂ := by
          intro Q hQm
          have hle : Submodule.span ℂ (𝒥 : Set _) ⊔ (idealOf V).restrictScalars ℂ ≤
              Submodule.span ℂ (𝒥₁ : Set _) ⊔ (idealOf V₁).restrictScalars ℂ := by
            refine sup_le (Submodule.span_le.mpr fun x hx => ?_) ?_
            · by_cases hx0 : x = Q₀
              · exact hx0 ▸ hQ₀_in
              · exact Submodule.mem_sup_left (Submodule.subset_span
                  (Finset.mem_erase.mpr ⟨hx0, hx⟩))
            · intro x hx
              exact Submodule.mem_sup_right
                (Ideal.span_mono (fun _ h => Submodule.mem_sup_left h) hx)
          exact hle (hcov Q hQm)
        exact ih 𝒥₁ V₁ hV₁_le ((Finset.erase_subset _ _).trans hJsub) (by omega) (by omega) hcov₁
      · push Not at hex
        exact ⟨V, hV, 𝒥, hJsub, by omega, hcov, fun R hR hR0 => hex R hR hR0⟩
  obtain ⟨V, hV, 𝒥, hJsub, hVdim, hcov, hrank⟩ :=
    hstrength 𝒥₀.card 𝒥₀ V₀ hV₀_le (Finset.Subset.refl _) le_rfl le_rfl hJ0_cov
  refine ⟨V, hV, 𝒥, hJsub.trans hJ0_sub, ?_, ?_, hcov, hrank⟩
  · have h1 : (Module.finrank ℂ V : ℝ) ≤ (Module.finrank ℂ V₀ : ℝ) + 4 * (𝒥₀.card : ℝ) := by
      exact_mod_cast hVdim
    have h4000 : 4000 / δ ≤ 4000 / δ ^ 2 := by
      rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith
    have h4k : (4 : ℝ) * (1000 / δ) = 4000 / δ := by ring
    have htot : (3001200 : ℝ) / δ ^ 2 + 4000 / δ ^ 2 ≤ 3010000 / δ ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)
    linarith
  · exact (by exact_mod_cast Finset.card_le_card hJsub : (𝒥.card : ℝ) ≤ (𝒥₀.card : ℝ)).trans
      hJ0_card

end Papers.arxiv_2202_04932

end
