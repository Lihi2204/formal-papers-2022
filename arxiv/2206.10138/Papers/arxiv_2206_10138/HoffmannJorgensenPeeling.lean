module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.HoffmannJorgensenPrefix

/-!
# Hoffmann–Jørgensen Recursion and Group-by-Group Peeling

This module proves the first-passage peeling recursions and group-by-group peeling inequality
(`peel_group_zero_of_lt_threshold`) underlying Theorem 3.1 of Bagyan and Richards
(`arXiv:2206.10138`), proved under standard Lean axioms.

## Source correspondence

* `main.tex`, Section 3,
  lines 352–370.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

/-- **Key Step 1** for `q ≥ 1`:
`ψ(k, q, t + W) ≤ ∑_{s < k} Pr(firstPassage t s) * ψ(k - 1 - s, q - 1, W)`. -/
private theorem psi_step_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    {k q : ℕ} (hq : 1 ≤ q) {t W : ℝ} (ht : 0 ≤ t) (hW : 0 ≤ W) :
    psi P X k q (t + W) ≤
      ∑ s ∈ Finset.range k, P.real (firstPassage X t s) * psi P X (k - 1 - s) (q - 1) W := by
  let E : Set Ω :=
    {ω | t + W < walkMaxPrefix (fun i ↦ X i ω) k - maxSubsetStepSum (fun i ↦ X i ω) k q}
  let G : ℕ → Set Ω := fun s ↦
    firstPassage X t s ∩
      {ω | W < walkMaxPrefix (restartedStep (fun i ↦ X i ω) s) (k - 1 - s) -
        maxSubsetStepSum (restartedStep (fun i ↦ X i ω) s) (k - 1 - s) (q - 1)}
  have hG_meas : ∀ s, MeasurableSet (G s) := fun s ↦ by
    have h1 := measurableSet_firstPassage hX t s
    let f : Ω → (Fin (k - 1 - s) → TauCeti.PosDefMatrix m) :=
      fun ω u ↦ restartedStep (fun i ↦ X i ω) s u.val
    have hf_meas : Measurable f := by
      have heq : f = restartedTupleFn s (k - 1 - s) ∘
          (fun ω (j : Fin (s + 1 + (k - 1 - s))) ↦ X j.val ω) :=
        funext fun ω ↦ (restartedTupleFn_eq s (k - 1 - s) (fun i ↦ X i ω)).symm
      rw [heq]
      exact (measurable_restartedTupleFn s (k - 1 - s)).comp
        (measurable_pi_iff.mpr fun j ↦ hX j.val)
    have h2 : MeasurableSet (f ⁻¹' tuplePsiSet (k - 1 - s) (q - 1) W) :=
      (measurableSet_tuplePsiSet (k - 1 - s) (q - 1) W).preimage hf_meas
    have h2_eq : {ω | W < walkMaxPrefix (restartedStep (fun i ↦ X i ω) s) (k - 1 - s) -
          maxSubsetStepSum (restartedStep (fun i ↦ X i ω) s) (k - 1 - s) (q - 1)} =
        f ⁻¹' tuplePsiSet (k - 1 - s) (q - 1) W := by
      simp only [f, tuplePsiSet_def, walkMaxPrefix_def, maxSubsetStepSum_def,
        Set.preimage_ofPred_eq]
    rw [← h2_eq] at h2
    exact h1.inter h2
  have hsub : E ⊆ ⋃ s ∈ Finset.range k, G s := by
    intro ω hω
    have hsum_nn : 0 ≤ maxSubsetStepSum (fun i ↦ X i ω) k q := maxSubsetStepSum_nonneg _ _ _
    have ht_walk : t < walkMaxPrefix (fun i ↦ X i ω) k := by
      have : t + W < walkMaxPrefix (fun i ↦ X i ω) k - maxSubsetStepSum (fun i ↦ X i ω) k q := hω
      linarith
    obtain ⟨s, hsk, hs_prev, hs_gt⟩ :=
      exists_firstPassage_of_lt_walkMaxPrefix (fun i ↦ X i ω) ht ht_walk
    refine Set.mem_iUnion.mpr
      ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hsk, (mem_firstPassage_iff _ _ _ _).mpr
        ⟨hs_prev, hs_gt⟩, ?_⟩⟩
    let Xω := fun i ↦ X i ω
    let Rω := restartedStep Xω s
    have hSs : riemannianDist (posDefOne m) (partialConeProd Xω s) ≤
        t + riemannianDist (posDefOne m) (Xω s) :=
      riemannianDist_partialConeProd_le_prev_add Xω hs_prev ht
    have hwalk_bound : walkMaxPrefix Xω k ≤
        t + riemannianDist (posDefOne m) (Xω s) + walkMaxPrefix Rω (k - 1 - s) := by
      refine walkMaxPrefix_le_of_nonneg Xω k (by
        have := riemannianDist_nonneg (posDefOne m) (Xω s)
        have := walkMaxPrefix_nonneg Rω (k - 1 - s)
        linarith) fun j hjk ↦ ?_
      rcases lt_trichotomy j s with hlt | hjs | hgt
      · have := hs_prev j hlt
        have := riemannianDist_nonneg (posDefOne m) (Xω s)
        have := walkMaxPrefix_nonneg Rω (k - 1 - s)
        linarith
      · rw [hjs]
        have := walkMaxPrefix_nonneg Rω (k - 1 - s)
        linarith
      · obtain ⟨u, rfl⟩ : ∃ u, j = s + 1 + u := ⟨j - (s + 1), by omega⟩
        have huk : u < k - 1 - s := by omega
        have h1 := riemannianDist_partialConeProd_add_le Xω s u
        have h2 := riemannianDist_le_walkMaxPrefix Rω huk
        linarith
    have hsub_bound : riemannianDist (posDefOne m) (Xω s) +
        maxSubsetStepSum Rω (k - 1 - s) (q - 1) ≤ maxSubsetStepSum Xω k q :=
      step_add_maxSubsetStepSum_restarted_le Xω hsk hq
    change W < walkMaxPrefix Rω (k - 1 - s) - maxSubsetStepSum Rω (k - 1 - s) (q - 1)
    have hE_mem : t + W < walkMaxPrefix Xω k - maxSubsetStepSum Xω k q := hω
    linarith
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint G := by
    intro s₁ _ s₂ _ hne
    exact (firstPassage_pairwiseDisjoint X t trivial trivial hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hprob_G : ∀ s ∈ Finset.range k,
      P.real (G s) = P.real (firstPassage X t s) * psi P X (k - 1 - s) (q - 1) W := fun s _ ↦ by
    have hGs_eq : G s =
        ((fun ω (i : Fin (s + 1)) ↦ X i.val ω) ⁻¹' tupleFirstPassage s t) ∩
          ((fun ω (u : Fin (k - 1 - s)) ↦ restartedStep (fun i ↦ X i ω) s u.val) ⁻¹'
            tuplePsiSet (k - 1 - s) (q - 1) W) := by
      rw [← firstPassage_eq_preimage]
      simp only [G, tuplePsiSet_def, Set.preimage_ofPred_eq, walkMaxPrefix_def,
        maxSubsetStepSum_def]
    rw [hGs_eq, prob_inter_restarted_eq_mul hX hindep hident hinv s (k - 1 - s)
      (measurableSet_tupleFirstPassage s t) (measurableSet_tuplePsiSet (k - 1 - s) (q - 1) W),
      ← firstPassage_eq_preimage, ← psi_eq_prob_tuplePsiSet]
  calc
    psi P X k q (t + W) = P.real E := psi_def P X k q (t + W)
    _ ≤ P.real (⋃ s ∈ Finset.range k, G s) :=
        MeasureTheory.measureReal_mono hsub (measure_ne_top P _)
    _ = ∑ s ∈ Finset.range k, P.real (G s) :=
        MeasureTheory.measureReal_biUnion_finset hdisj fun s _ ↦ hG_meas s
    _ = ∑ s ∈ Finset.range k, P.real (firstPassage X t s) * psi P X (k - 1 - s) (q - 1) W :=
        Finset.sum_congr rfl hprob_G

private theorem prob_prefix_walk_le_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    {n r' q : ℕ} (hr' : r' + 1 < n + 1) {t W : ℝ} (ht : 0 ≤ t) :
    let N := n + 1
    let A : Set Ω := {ω | walkMaxPrefix (fun i ↦ X i ω) (r' + 1) ≤ t}
    let B : Set Ω :=
      {ω | 2 * t + W < walkMaxPrefix (restartedStep (fun i ↦ X i ω) r') (N - (r' + 1)) -
        maxSubsetStepSum (restartedStep (fun i ↦ X i ω) r') (N - (r' + 1)) q}
    P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t} * psi P X (N - (r' + 1)) q (2 * t + W) ≤
      P.real (A ∩ B) := by
  intro N A B
  let SA : Set (Fin (r' + 1) → TauCeti.PosDefMatrix m) := {T | tupleWalkMax T ≤ t}
  have hSA : MeasurableSet SA :=
    measurableSet_le (measurable_tupleWalkMax (r' + 1)) measurable_const
  have hA_eq : A = (fun ω (i : Fin (r' + 1)) ↦ X i.val ω) ⁻¹' SA := by
    simp only [A, SA, Set.preimage_ofPred_eq, walkMaxPrefix_def]
  have hB_eq : B = (fun ω (u : Fin (N - (r' + 1))) ↦
      restartedStep (fun i ↦ X i ω) r' u.val) ⁻¹' tuplePsiSet (N - (r' + 1)) q (2 * t + W) := by
    simp only [B, tuplePsiSet_def, Set.preimage_ofPred_eq, walkMaxPrefix_def, maxSubsetStepSum_def]
  have hp_le_A : P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t} ≤ P.real A := by
    refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
    have hω' : walkMaxPrefix (fun i ↦ X i ω) (n + 1) ≤ t := by
      rwa [walkMaxPrefix_succ_eq_maxWalkDist]
    refine walkMaxPrefix_le_of_nonneg (fun i ↦ X i ω) (r' + 1) ht fun j hj ↦ ?_
    exact (riemannianDist_le_walkMaxPrefix (fun i ↦ X i ω) (by omega)).trans hω'
  have hAB_prob : P.real (A ∩ B) = P.real A * psi P X (N - (r' + 1)) q (2 * t + W) := by
    rw [hA_eq, hB_eq, prob_inter_restarted_eq_mul hX hindep hident hinv r' (N - (r' + 1))
      hSA (measurableSet_tuplePsiSet (N - (r' + 1)) q (2 * t + W)),
      ← hA_eq, ← psi_eq_prob_tuplePsiSet]
  exact (mul_le_mul_of_nonneg_right hp_le_A (psi_nonneg P X _ q _)).trans_eq hAB_prob.symm

/-- **Key Step 2** for `q ≥ 1` and `r ≤ N`:
`Pr(U_N ≤ t) * ψ(N - r, q, 2t + W) ≤ ∑ s ∈ [r, N), Pr(firstPassage t s) * ψ(N - 1 - s, q - 1, W)`.
-/
private theorem psi_step_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {r q : ℕ} (hr : r ≤ n + 1) (hq : 1 ≤ q) {t W : ℝ} (ht : 0 ≤ t) (hW : 0 ≤ W) :
    P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t} * psi P X (n + 1 - r) q (2 * t + W) ≤
      ∑ s ∈ Finset.Ico r (n + 1),
        P.real (firstPassage X t s) * psi P X (n + 1 - 1 - s) (q - 1) W := by
  let N := n + 1
  let p_le : ℝ := P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t}
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hple_le1 : p_le ≤ 1 := MeasureTheory.measureReal_le_one
    have hpsi_mono : psi P X N q (2 * t + W) ≤ psi P X N q (t + W) :=
      psi_antitone_W P X N q (by linarith)
    calc
      p_le * psi P X (N - 0) q (2 * t + W)
        ≤ 1 * psi P X N q (2 * t + W) :=
          mul_le_mul_of_nonneg_right hple_le1 (psi_nonneg P X N q _)
      _ = psi P X N q (2 * t + W) := one_mul _
      _ ≤ psi P X N q (t + W) := hpsi_mono
      _ ≤ ∑ s ∈ Finset.range N, P.real (firstPassage X t s) * psi P X (N - 1 - s) (q - 1) W :=
          psi_step_one hX hindep hident hinv hq ht hW
      _ = ∑ s ∈ Finset.Ico 0 N, P.real (firstPassage X t s) * psi P X (N - 1 - s) (q - 1) W := by
          rw [Nat.Ico_zero_eq_range]
  · by_cases hrN : r = N
    · subst hrN
      rw [Nat.sub_self, psi_zero_left P X q (by linarith : 0 ≤ 2 * t + W), mul_zero,
        Finset.Ico_self, Finset.sum_empty]
    · have hr_lt : r < N := lt_of_le_of_ne hr hrN
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      let A : Set Ω := {ω | walkMaxPrefix (fun i ↦ X i ω) (r' + 1) ≤ t}
      let B : Set Ω :=
        {ω | 2 * t + W < walkMaxPrefix (restartedStep (fun i ↦ X i ω) r') (N - (r' + 1)) -
          maxSubsetStepSum (restartedStep (fun i ↦ X i ω) r') (N - (r' + 1)) q}
      have hAB_le : p_le * psi P X (N - (r' + 1)) q (2 * t + W) ≤ P.real (A ∩ B) :=
        prob_prefix_walk_le_tail hX hindep hident hinv hr_lt ht
      let G : ℕ → Set Ω := fun s ↦
        firstPassage X t s ∩
          {ω | W < walkMaxPrefix (restartedStep (fun i ↦ X i ω) s) (N - 1 - s) -
            maxSubsetStepSum (restartedStep (fun i ↦ X i ω) s) (N - 1 - s) (q - 1)}
      have hG_meas : ∀ s, MeasurableSet (G s) := fun s ↦ by
        have h1 := measurableSet_firstPassage hX t s
        let f : Ω → (Fin (N - 1 - s) → TauCeti.PosDefMatrix m) :=
          fun ω u ↦ restartedStep (fun i ↦ X i ω) s u.val
        have hf_meas : Measurable f := by
          have heq : f = restartedTupleFn s (N - 1 - s) ∘
              (fun ω (j : Fin (s + 1 + (N - 1 - s))) ↦ X j.val ω) :=
            funext fun ω ↦ (restartedTupleFn_eq s (N - 1 - s) (fun i ↦ X i ω)).symm
          rw [heq]
          exact (measurable_restartedTupleFn s (N - 1 - s)).comp
            (measurable_pi_iff.mpr fun j ↦ hX j.val)
        have h2 := (measurableSet_tuplePsiSet (N - 1 - s) (q - 1) W).preimage hf_meas
        have h2_eq : {ω | W < walkMaxPrefix (restartedStep (fun i ↦ X i ω) s) (N - 1 - s) -
              maxSubsetStepSum (restartedStep (fun i ↦ X i ω) s) (N - 1 - s) (q - 1)} =
            f ⁻¹' tuplePsiSet (N - 1 - s) (q - 1) W := by
          simp only [f, tuplePsiSet_def, walkMaxPrefix_def, maxSubsetStepSum_def,
            Set.preimage_ofPred_eq]
        rw [← h2_eq] at h2
        exact h1.inter h2
      have hsub : A ∩ B ⊆ ⋃ s ∈ Finset.Ico (r' + 1) N, G s := by
        rintro ω ⟨hAω, hBω⟩
        let Xω := fun i ↦ X i ω
        let Rr := restartedStep Xω r'
        have hpref : ∀ j < r' + 1, riemannianDist (posDefOne m) (partialConeProd Xω j) ≤ t :=
          fun j hj ↦ (riemannianDist_le_walkMaxPrefix Xω hj).trans hAω
        have hSr' : riemannianDist (posDefOne m) (partialConeProd Xω r') ≤ t :=
          hpref r' (Nat.lt_succ_self r')
        have h2t_lt : 2 * t < walkMaxPrefix Rr (N - (r' + 1)) := by
          have hsum_nn : 0 ≤ maxSubsetStepSum Rr (N - (r' + 1)) q :=
            maxSubsetStepSum_nonneg _ _ _
          have : 2 * t + W < walkMaxPrefix Rr (N - (r' + 1)) -
              maxSubsetStepSum Rr (N - (r' + 1)) q := hBω
          linarith
        obtain ⟨u₀, hu₀_lt, _⟩ :=
          (lt_walkMaxPrefix_iff_of_nonneg Rr (N - (r' + 1)) (by linarith)).mp h2t_lt
        have hex_cross : ∃ j, r' + 1 ≤ j ∧ j < N ∧
            t < riemannianDist (posDefOne m) (partialConeProd Xω j) := by
          refine ⟨r' + 1 + u₀, by omega, by omega, ?_⟩
          have htri := riemannianDist_restarted_le_add Xω r' u₀
          linarith
        obtain ⟨s, hs_Ico, hs_prev, hs_gt⟩ :=
          exists_firstPassage_Ico_of_prefix_le Xω hpref hex_cross
        have hrs : r' + 1 ≤ s := (Finset.mem_Ico.mp hs_Ico).1
        have hsN : s < N := (Finset.mem_Ico.mp hs_Ico).2
        refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
          ⟨hs_Ico, (mem_firstPassage_iff _ _ _ _).mpr ⟨hs_prev, hs_gt⟩, ?_⟩⟩
        let Rs := restartedStep Xω s
        have hSs : riemannianDist (posDefOne m) (partialConeProd Xω s) ≤
            t + riemannianDist (posDefOne m) (Xω s) :=
          riemannianDist_partialConeProd_le_prev_add Xω hs_prev ht
        have hwalk_bound : walkMaxPrefix Rr (N - (r' + 1)) ≤
            2 * t + riemannianDist (posDefOne m) (Xω s) + walkMaxPrefix Rs (N - 1 - s) := by
          refine walkMaxPrefix_le_of_nonneg Rr (N - (r' + 1)) (by
            have := riemannianDist_nonneg (posDefOne m) (Xω s)
            have := walkMaxPrefix_nonneg Rs (N - 1 - s)
            linarith) fun u hu ↦ ?_
          rcases lt_trichotomy (r' + 1 + u) s with hlt | heq | hgt
          · have h1 := riemannianDist_restarted_le_add Xω r' u
            have h2 := hs_prev (r' + 1 + u) hlt
            have := riemannianDist_nonneg (posDefOne m) (Xω s)
            have := walkMaxPrefix_nonneg Rs (N - 1 - s)
            linarith
          · have h1 := riemannianDist_restarted_le_add Xω r' u
            rw [heq] at h1
            have := walkMaxPrefix_nonneg Rs (N - 1 - s)
            linarith
          · obtain ⟨v, hv⟩ : ∃ v, r' + 1 + u = s + 1 + v := ⟨(r' + 1 + u) - (s + 1), by omega⟩
            have hv_lt : v < N - 1 - s := by omega
            have h1 := riemannianDist_restarted_le_add Xω r' u
            rw [hv] at h1
            have h2 := riemannianDist_partialConeProd_add_le Xω s v
            have h3 := riemannianDist_le_walkMaxPrefix Rs hv_lt
            linarith
        have hsub_bound : riemannianDist (posDefOne m) (Xω s) +
            maxSubsetStepSum Rs (N - 1 - s) (q - 1) ≤
            maxSubsetStepSum Rr (N - (r' + 1)) q :=
          maxSubsetStepSum_restarted_add_step_le Xω hrs hsN hq
        change W < walkMaxPrefix Rs (N - 1 - s) - maxSubsetStepSum Rs (N - 1 - s) (q - 1)
        have hB_mem : 2 * t + W < walkMaxPrefix Rr (N - (r' + 1)) -
            maxSubsetStepSum Rr (N - (r' + 1)) q := hBω
        linarith
      have hdisj : (Finset.Ico (r' + 1) N : Set ℕ).PairwiseDisjoint G := by
        intro s₁ _ s₂ _ hne
        exact (firstPassage_pairwiseDisjoint X t trivial trivial hne).mono
          Set.inter_subset_left Set.inter_subset_left
      have hprob_G : ∀ s ∈ Finset.Ico (r' + 1) N,
          P.real (G s) = P.real (firstPassage X t s) * psi P X (N - 1 - s) (q - 1) W :=
        fun s _ ↦ by
        have hGs_eq : G s =
            ((fun ω (i : Fin (s + 1)) ↦ X i.val ω) ⁻¹' tupleFirstPassage s t) ∩
              ((fun ω (u : Fin (N - 1 - s)) ↦ restartedStep (fun i ↦ X i ω) s u.val) ⁻¹'
                tuplePsiSet (N - 1 - s) (q - 1) W) := by
          rw [← firstPassage_eq_preimage]
          simp only [G, tuplePsiSet_def, Set.preimage_ofPred_eq, walkMaxPrefix_def,
            maxSubsetStepSum_def]
        rw [hGs_eq, prob_inter_restarted_eq_mul hX hindep hident hinv s (N - 1 - s)
          (measurableSet_tupleFirstPassage s t)
          (measurableSet_tuplePsiSet (N - 1 - s) (q - 1) W),
          ← firstPassage_eq_preimage, ← psi_eq_prob_tuplePsiSet]
      calc
        p_le * psi P X (N - (r' + 1)) q (2 * t + W)
          ≤ P.real (A ∩ B) := hAB_le
        _ ≤ P.real (⋃ s ∈ Finset.Ico (r' + 1) N, G s) :=
            MeasureTheory.measureReal_mono hsub (measure_ne_top P _)
        _ = ∑ s ∈ Finset.Ico (r' + 1) N, P.real (G s) :=
            MeasureTheory.measureReal_biUnion_finset hdisj fun s _ ↦ hG_meas s
        _ = ∑ s ∈ Finset.Ico (r' + 1) N,
              P.real (firstPassage X t s) * psi P X (N - 1 - s) (q - 1) W :=
            Finset.sum_congr rfl hprob_G

/-! ### Simplex sum bound `e_d(a) ≤ (∑ a)^d / d!` -/

private def simplexSum (a : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | d + 1, r, N =>
    ∑ s ∈ Finset.Ico r N, a s * simplexSum a d (s + 1) N

private theorem simplexSum_nonneg {a : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s) :
    ∀ d r N : ℕ, 0 ≤ simplexSum a d r N
  | 0, _, _ => zero_le_one
  | d + 1, _, N =>
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (ha s) (simplexSum_nonneg ha d (s + 1) N)

private theorem simplexSum_cons {a : ℕ → ℝ} {d r N : ℕ} (hrN : r < N) :
    simplexSum a (d + 1) r N = a r * simplexSum a d (r + 1) N + simplexSum a (d + 1) (r + 1) N := by
  simp only [simplexSum]
  have hIco : Finset.Ico r N = insert r (Finset.Ico (r + 1) N) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hIco, Finset.sum_insert (by simp)]

private theorem simplexSum_le_pow_div_factorial {a : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s) (N : ℕ) :
    ∀ (d r : ℕ), r ≤ N →
      simplexSum a d r N ≤ (∑ s ∈ Finset.Ico r N, a s) ^ d / (Nat.factorial d : ℝ)
  | 0, _, _ => by simp [simplexSum]
  | d + 1, r, hrN => by
    have hrec : ∀ (k r : ℕ), r ≤ N → N - r = k →
        ∀ d, simplexSum a d r N ≤ (∑ s ∈ Finset.Ico r N, a s) ^ d / (Nat.factorial d : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro r hr h0 d
        have hr_eq : r = N := by omega
        subst hr_eq
        cases d with
        | zero => simp [simplexSum]
        | succ d' => simp [simplexSum]
      | succ k ih =>
        intro r hr hk' d
        cases d with
        | zero => simp [simplexSum]
        | succ d' =>
          have hrN' : r < N := by omega
          have ih1 := ih (r + 1) (by omega) (by omega) d'
          have ih2 := ih (r + 1) (by omega) (by omega) (d' + 1)
          let x : ℝ := a r
          let S : ℝ := ∑ s ∈ Finset.Ico (r + 1) N, a s
          have hx : 0 ≤ x := ha r
          have hS : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ ha s
          have hIco : Finset.Ico r N = insert r (Finset.Ico (r + 1) N) := by
            ext y
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          have hsum_eq : ∑ s ∈ Finset.Ico r N, a s = x + S := by
            rw [hIco, Finset.sum_insert (by simp)]
          have hpoly : (d' + 1 : ℝ) * x * S ^ d' + S ^ (d' + 1) ≤ (x + S) ^ (d' + 1) := by
            rw [add_pow]
            have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (d' + 2) := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun j : ℕ ↦ x ^ j * S ^ (d' + 1 - j) * ((d' + 1).choose j : ℝ)) hsub
              fun j _ _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hx j) (pow_nonneg hS (d' + 1 - j)))
                (Nat.cast_nonneg _)
            rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
            simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_one, tsub_zero,
              Nat.choose_one_right, pow_one, Nat.add_sub_cancel, mul_one, Nat.cast_add] at hle
            linarith [show x * S ^ d' * ((d' : ℝ) + 1) = (d' + 1 : ℝ) * x * S ^ d' by ring]
          have hfac_pos : (0 : ℝ) < (Nat.factorial (d' + 1) : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hfac_d_pos : (0 : ℝ) < (Nat.factorial d' : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hfac_eq : (Nat.factorial (d' + 1) : ℝ) = (d' + 1 : ℝ) * (Nat.factorial d' : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hterm1 : (x * (S ^ d' / (Nat.factorial d' : ℝ))) *
              (Nat.factorial (d' + 1) : ℝ) = (d' + 1 : ℝ) * x * S ^ d' := by
            rw [hfac_eq]
            field_simp [hfac_d_pos.ne']
          rw [simplexSum_cons hrN', hsum_eq, le_div_iff₀ hfac_pos]
          calc
            (x * simplexSum a d' (r + 1) N + simplexSum a (d' + 1) (r + 1) N) *
                (Nat.factorial (d' + 1) : ℝ)
              ≤ (x * (S ^ d' / (Nat.factorial d' : ℝ)) +
                  S ^ (d' + 1) / (Nat.factorial (d' + 1) : ℝ)) *
                  (Nat.factorial (d' + 1) : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hfac_pos.le
                exact add_le_add (mul_le_mul_of_nonneg_left ih1 hx) ih2
            _ = (d' + 1 : ℝ) * x * S ^ d' + S ^ (d' + 1) := by
                rw [add_mul, hterm1, div_mul_cancel₀ _ hfac_pos.ne']
            _ ≤ (x + S) ^ (d' + 1) := hpoly
    exact hrec (N - r) r hrN rfl (d + 1)

/-! ### Group-by-group peeling, Theorem 3.1, Remark 3.2, and Example 3.3 -/

private theorem not_mem_hjIndexSet_pos {l : ℕ} {p_le : Fin l → ℝ} {n_grp : Fin l → ℕ}
    (hp_nn : ∀ i, 0 ≤ p_le i) (hn_pos : ∀ i, 1 ≤ n_grp i)
    {i : Fin l} (hi : i ∉ hjIndexSet p_le n_grp) :
    0 < p_le i ∧ (if i.val = 0 then 2 ≤ n_grp i else 1 ≤ n_grp i) := by
  simp only [mem_hjIndexSet_iff, not_le] at hi
  refine ⟨?_, ?_⟩
  · by_contra! h0
    have hpeq : p_le i = 0 := le_antisymm h0 (hp_nn i)
    rw [hpeq] at hi
    by_cases hval : i.val = 0
    · have hn1 : n_grp i - 1 = 0 ∨ 1 ≤ n_grp i - 1 := by omega
      rcases hn1 with hzero | hpos
      · have hneq1 : n_grp i = 1 := by have := hn_pos i; omega
        rw [ite_eq_left hval, hzero, pow_zero, hneq1, Nat.factorial_one,
          Nat.cast_one, div_one] at hi
        exact absurd hi (lt_irrefl _)
      · rw [ite_eq_left hval, zero_pow (by omega)] at hi
        have hfac_pos : (0 : ℝ) < 1 / (Nat.factorial (n_grp i) : ℝ) :=
          div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        linarith
    · rw [ite_eq_right hval, Nat.sub_zero, zero_pow (Nat.ne_of_gt (hn_pos i))] at hi
      have hfac_pos : (0 : ℝ) < 1 / (Nat.factorial (n_grp i) : ℝ) :=
        div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      linarith
  · split_ifs with hval
    · by_contra! hlt
      have hn1 : n_grp i = 1 := by
        have := hn_pos i
        omega
      rw [ite_eq_left hval, hn1, Nat.sub_self, pow_zero, Nat.factorial_one,
        Nat.cast_one, div_one] at hi
      exact absurd hi (lt_irrefl _)
    · exact hn_pos i

private theorem psi_step_base_ico {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {r : ℕ} (hr : r ≤ n + 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t} * psi P X (n + 1 - r) 0 (2 * t) ≤
      ∑ s ∈ Finset.Ico r (n + 1), P.real (firstPassage X t s) := by
  let N := n + 1
  let p_le : ℝ := P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t}
  rcases Nat.eq_zero_or_pos r with rfl | _
  · have hple_le1 : p_le ≤ 1 := MeasureTheory.measureReal_le_one
    have hpsi_mono : psi P X N 0 (2 * t) ≤ psi P X N 0 t :=
      psi_antitone_W P X N 0 (by linarith)
    calc
      p_le * psi P X (N - 0) 0 (2 * t)
        ≤ 1 * psi P X N 0 (2 * t) :=
          mul_le_mul_of_nonneg_right hple_le1 (psi_nonneg P X N 0 _)
      _ = psi P X N 0 (2 * t) := one_mul _
      _ ≤ psi P X N 0 t := hpsi_mono
      _ = P.real {ω | t < maxWalkDist (fun i ↦ X i ω) n} := psi_succ_zero_eq P X n t
      _ = P.real {ω | t < walkMaxPrefix (fun i ↦ X i ω) N} := by
          simp only [N, walkMaxPrefix_succ_eq_maxWalkDist]
      _ = ∑ s ∈ Finset.range N, P.real (firstPassage X t s) :=
          (sum_prob_firstPassage_eq hX N ht).symm
      _ = ∑ s ∈ Finset.Ico 0 N, P.real (firstPassage X t s) := by
          rw [Nat.Ico_zero_eq_range]
  · by_cases hrN : r = N
    · subst hrN
      rw [Nat.sub_self, psi_zero_left P X 0 (by linarith), mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
    · have hr_lt : r < N := lt_of_le_of_ne hr hrN
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      let A : Set Ω := {ω | walkMaxPrefix (fun i ↦ X i ω) (r' + 1) ≤ t}
      let B : Set Ω :=
        {ω | 2 * t < walkMaxPrefix (restartedStep (fun i ↦ X i ω) r') (N - (r' + 1)) -
          maxSubsetStepSum (restartedStep (fun i ↦ X i ω) r') (N - (r' + 1)) 0}
      have hAB_le : p_le * psi P X (N - (r' + 1)) 0 (2 * t) ≤ P.real (A ∩ B) := by
        simpa only [add_zero] using
          prob_prefix_walk_le_tail hX hindep hident hinv hr_lt (W := 0) ht
      have hsub : A ∩ B ⊆ ⋃ s ∈ Finset.Ico (r' + 1) N, firstPassage X t s := by
        rintro ω ⟨hAω, hBω⟩
        let Xω := fun i ↦ X i ω
        let Rr := restartedStep Xω r'
        have hpref : ∀ j < r' + 1, riemannianDist (posDefOne m) (partialConeProd Xω j) ≤ t :=
          fun j hj ↦ (riemannianDist_le_walkMaxPrefix Xω hj).trans hAω
        have h2t_lt : 2 * t < walkMaxPrefix Rr (N - (r' + 1)) := by
          have hB' : 2 * t < walkMaxPrefix Rr (N - (r' + 1)) -
              maxSubsetStepSum Rr (N - (r' + 1)) 0 := hBω
          rwa [maxSubsetStepSum_zero_right, sub_zero] at hB'
        obtain ⟨u₀, hu₀_lt, _⟩ :=
          (lt_walkMaxPrefix_iff_of_nonneg Rr (N - (r' + 1)) (by linarith)).mp h2t_lt
        have hex_cross : ∃ j, r' + 1 ≤ j ∧ j < N ∧
            t < riemannianDist (posDefOne m) (partialConeProd Xω j) := by
          refine ⟨r' + 1 + u₀, by omega, by omega, ?_⟩
          have htri := riemannianDist_restarted_le_add Xω r' u₀
          have hSr' := hpref r' (Nat.lt_succ_self r')
          linarith
        obtain ⟨s, hs_Ico, hs_prev, hs_gt⟩ :=
          exists_firstPassage_Ico_of_prefix_le Xω hpref hex_cross
        exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
          ⟨hs_Ico, (mem_firstPassage_iff _ _ _ _).mpr ⟨hs_prev, hs_gt⟩⟩⟩
      calc
        p_le * psi P X (N - (r' + 1)) 0 (2 * t)
          ≤ P.real (A ∩ B) := hAB_le
        _ ≤ P.real (⋃ s ∈ Finset.Ico (r' + 1) N, firstPassage X t s) :=
            MeasureTheory.measureReal_mono hsub (measure_ne_top P _)
        _ = ∑ s ∈ Finset.Ico (r' + 1) N, P.real (firstPassage X t s) :=
            MeasureTheory.measureReal_biUnion_finset
              (fun s₁ _ s₂ _ hne ↦ firstPassage_pairwiseDisjoint X t trivial trivial hne)
              (fun s _ ↦ measurableSet_firstPassage hX t s)

private theorem prob_firstPassage_Ico_le_p_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (n : ℕ) (r : ℕ)
    {t_val : ℝ} (ht_val : 0 ≤ t_val) :
    ∑ s ∈ Finset.Ico r (n + 1), P.real (firstPassage X t_val s) ≤
      P.real {ω | t_val < maxWalkDist (fun i ↦ X i ω) n} := by
  calc
    ∑ s ∈ Finset.Ico r (n + 1), P.real (firstPassage X t_val s)
      ≤ P.real {ω | t_val < walkMaxPrefix (fun i ↦ X i ω) (n + 1)} :=
        sum_prob_firstPassage_Ico_le hX r (n + 1) ht_val
    _ = P.real {ω | t_val < maxWalkDist (fun i ↦ X i ω) n} := by
        simp only [walkMaxPrefix_succ_eq_maxWalkDist]

private theorem peel_in_I0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) (t_val : ℝ) (ht_val : 0 ≤ t_val)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ (d q k : ℕ) (W : ℝ), 0 ≤ W → k ≤ n + 1 →
      (∀ (s : ℕ), s ≤ k → psi P X s q W ≤ C) →
      psi P X k (q + d) ((d : ℝ) * t_val + W) ≤
        (P.real {ω | t_val < maxWalkDist (fun i ↦ X i ω) n}) ^ d * C := by
  intro d
  induction d with
  | zero =>
    intro q k W _ _ hbase
    simpa using hbase k le_rfl
  | succ d ih =>
    intro q k W hW hk hbase
    have hq_ge : 1 ≤ q + (d + 1) := by omega
    have h_step1 := psi_step_one hX hindep hident hinv (k := k) hq_ge ht_val
      (add_nonneg (mul_nonneg (Nat.cast_nonneg d) ht_val) hW)
    have harg1 : t_val + ((d : ℝ) * t_val + W) = ((d + 1 : ℕ) : ℝ) * t_val + W := by
      push_cast
      ring
    rw [harg1] at h_step1
    let p_gt : ℝ := P.real {ω | t_val < maxWalkDist (fun i ↦ X i ω) n}
    have hsum_a : ∑ s ∈ Finset.range k, P.real (firstPassage X t_val s) ≤ p_gt := by
      rw [sum_prob_firstPassage_eq hX k ht_val]
      refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
      obtain ⟨j, hjk, hj⟩ := (lt_walkMaxPrefix_iff_of_nonneg (fun i ↦ X i ω) k ht_val).mp hω
      exact hj.trans_le (riemannianDist_partialConeProd_le_maxWalkDist _ (by omega))
    have hterm : ∀ s ∈ Finset.range k,
        P.real (firstPassage X t_val s) *
          psi P X (k - 1 - s) (q + (d + 1) - 1) ((d : ℝ) * t_val + W) ≤
        P.real (firstPassage X t_val s) * (p_gt ^ d * C) := by
      intro s hs
      have hsk : s < k := Finset.mem_range.mp hs
      refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
      have hsub_eq : q + (d + 1) - 1 = q + d := by omega
      rw [hsub_eq]
      exact ih q (k - 1 - s) W hW (by omega) fun s' hs' ↦ hbase s' (by omega)
    calc
      psi P X k (q + (d + 1)) (((d + 1 : ℕ) : ℝ) * t_val + W)
        ≤ ∑ s ∈ Finset.range k,
            P.real (firstPassage X t_val s) *
              psi P X (k - 1 - s) (q + (d + 1) - 1) ((d : ℝ) * t_val + W) := h_step1
      _ ≤ ∑ s ∈ Finset.range k, P.real (firstPassage X t_val s) * (p_gt ^ d * C) :=
          Finset.sum_le_sum hterm
      _ = (∑ s ∈ Finset.range k, P.real (firstPassage X t_val s)) * (p_gt ^ d * C) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ p_gt * (p_gt ^ d * C) :=
          mul_le_mul_of_nonneg_right hsum_a
            (mul_nonneg (pow_nonneg MeasureTheory.measureReal_nonneg d) hC)
      _ = p_gt ^ (d + 1) * C := by rw [pow_succ', mul_assoc]

private theorem peel_not_I0_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) (t_val : ℝ) (ht_val : 0 ≤ t_val) (C : ℝ) :
    ∀ (d q r : ℕ) (W : ℝ), 0 ≤ W → r ≤ n + 1 →
      (∀ (r' : ℕ), r ≤ r' → r' ≤ n + 1 → psi P X (n + 1 - r') q W ≤ C) →
      (P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t_val}) ^ d *
          psi P X (n + 1 - r) (q + d) (2 * (d : ℝ) * t_val + W) ≤
        simplexSum (fun s ↦ P.real (firstPassage X t_val s)) d r (n + 1) * C := by
  intro d
  induction d with
  | zero =>
    intro q r W _ hr hbase
    simpa [simplexSum] using hbase r le_rfl hr
  | succ d ih =>
    intro q r W hW hr hbase
    let N := n + 1
    let p_le : ℝ := P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t_val}
    have h_step2 := psi_step_two hX hindep hident hinv n hr (by omega : 1 ≤ q + (d + 1)) ht_val
      (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg d)) ht_val) hW)
    have harg2 : 2 * t_val + (2 * (d : ℝ) * t_val + W) =
        2 * ((d + 1 : ℕ) : ℝ) * t_val + W := by
      push_cast
      ring
    rw [harg2] at h_step2
    have hterm : ∀ s ∈ Finset.Ico r N,
        P.real (firstPassage X t_val s) *
          (p_le ^ d * psi P X (N - 1 - s) (q + (d + 1) - 1) (2 * (d : ℝ) * t_val + W)) ≤
        P.real (firstPassage X t_val s) *
          (simplexSum (fun s' ↦ P.real (firstPassage X t_val s')) d (s + 1) N * C) := by
      intro s hs
      have hs_mem := Finset.mem_Ico.mp hs
      refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
      have hidx : N - 1 - s = N - (s + 1) := by omega
      have hqidx : q + (d + 1) - 1 = q + d := by omega
      rw [hidx, hqidx]
      exact ih q (s + 1) W hW (by omega) fun r' hr' hr'N ↦ hbase r' (by omega) hr'N
    calc
      p_le ^ (d + 1) * psi P X (N - r) (q + (d + 1)) (2 * ((d + 1 : ℕ) : ℝ) * t_val + W)
        = p_le ^ d * (p_le * psi P X (N - r) (q + (d + 1))
            (2 * ((d + 1 : ℕ) : ℝ) * t_val + W)) := by
            rw [pow_succ, mul_assoc]
      _ ≤ p_le ^ d * ∑ s ∈ Finset.Ico r N,
            P.real (firstPassage X t_val s) *
              psi P X (N - 1 - s) (q + (d + 1) - 1) (2 * (d : ℝ) * t_val + W) :=
          mul_le_mul_of_nonneg_left h_step2 (pow_nonneg MeasureTheory.measureReal_nonneg d)
      _ = ∑ s ∈ Finset.Ico r N,
            P.real (firstPassage X t_val s) *
              (p_le ^ d * psi P X (N - 1 - s) (q + (d + 1) - 1) (2 * (d : ℝ) * t_val + W)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ∑ s ∈ Finset.Ico r N,
            P.real (firstPassage X t_val s) *
              (simplexSum (fun s' ↦ P.real (firstPassage X t_val s')) d (s + 1) N * C) :=
          Finset.sum_le_sum hterm
      _ = (∑ s ∈ Finset.Ico r N, P.real (firstPassage X t_val s) *
            simplexSum (fun s' ↦ P.real (firstPassage X t_val s')) d (s + 1) N) * C := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = simplexSum (fun s' ↦ P.real (firstPassage X t_val s')) (d + 1) r N * C := rfl

private theorem peel_not_I0_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) (t_val : ℝ) (ht_val : 0 ≤ t_val) (C : ℝ) (hC : 0 ≤ C)
    (d q r : ℕ) (W : ℝ) (hW : 0 ≤ W) (hr : r ≤ n + 1)
    (hp_pos : 0 < P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t_val})
    (hbase : ∀ (r' : ℕ), r ≤ r' → r' ≤ n + 1 → psi P X (n + 1 - r') q W ≤ C) :
    psi P X (n + 1 - r) (q + d) (2 * (d : ℝ) * t_val + W) ≤
      (1 / (Nat.factorial d : ℝ)) *
        (P.real {ω | t_val < maxWalkDist (fun i ↦ X i ω) n} /
          P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t_val}) ^ d * C := by
  let N := n + 1
  let p_le : ℝ := P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t_val}
  let p_gt : ℝ := P.real {ω | t_val < maxWalkDist (fun i ↦ X i ω) n}
  have hpeel := peel_not_I0_mul hX hindep hident hinv n t_val ht_val C d q r W hW hr hbase
  have hsimp := simplexSum_le_pow_div_factorial
    (a := fun s ↦ P.real (firstPassage X t_val s))
    (fun _ ↦ MeasureTheory.measureReal_nonneg) N d r hr
  have hsum_a := prob_firstPassage_Ico_le_p_gt (P := P) hX n r ht_val
  have hpow_a : (∑ s ∈ Finset.Ico r N, P.real (firstPassage X t_val s)) ^ d ≤ p_gt ^ d :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) hsum_a d
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hsimp_le : simplexSum (fun s ↦ P.real (firstPassage X t_val s)) d r N ≤
      p_gt ^ d / (Nat.factorial d : ℝ) :=
    hsimp.trans (div_le_div_of_nonneg_right hpow_a hfac_pos.le)
  have h1 : p_le ^ d * psi P X (N - r) (q + d) (2 * (d : ℝ) * t_val + W) ≤
      (p_gt ^ d / (Nat.factorial d : ℝ)) * C :=
    hpeel.trans (mul_le_mul_of_nonneg_right hsimp_le hC)
  rw [← le_div_iff₀' (pow_pos hp_pos d)] at h1
  refine h1.trans_eq ?_
  rw [div_pow, one_div]
  ring

private theorem peel_last_not_I0_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) (t_val : ℝ) (ht_val : 0 ≤ t_val) :
    ∀ (d' r : ℕ), r ≤ n + 1 →
      (P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t_val}) ^ (d' + 1) *
          psi P X (n + 1 - r) d' (2 * ((d' + 1 : ℕ) : ℝ) * t_val) ≤
        simplexSum (fun s ↦ P.real (firstPassage X t_val s)) (d' + 1) r (n + 1) := by
  intro d'
  induction d' with
  | zero =>
    intro r hr
    simpa [simplexSum] using psi_step_base_ico hX hindep hident hinv n hr ht_val
  | succ d' ih =>
    intro r hr
    let N := n + 1
    let p_le : ℝ := P.real {ω | maxWalkDist (fun i ↦ X i ω) n ≤ t_val}
    have h_step2 := psi_step_two hX hindep hident hinv n hr (by omega : 1 ≤ d' + 1) ht_val
      (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg (d' + 1))) ht_val)
    have harg2 : 2 * t_val + 2 * ((d' + 1 : ℕ) : ℝ) * t_val =
        2 * ((d' + 2 : ℕ) : ℝ) * t_val := by
      push_cast
      ring
    rw [harg2] at h_step2
    have hterm : ∀ s ∈ Finset.Ico r N,
        P.real (firstPassage X t_val s) *
          (p_le ^ (d' + 1) * psi P X (N - 1 - s) d' (2 * ((d' + 1 : ℕ) : ℝ) * t_val)) ≤
        P.real (firstPassage X t_val s) *
          simplexSum (fun s' ↦ P.real (firstPassage X t_val s')) (d' + 1) (s + 1) N := by
      intro s hs
      have hs_mem := Finset.mem_Ico.mp hs
      refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
      have hidx : N - 1 - s = N - (s + 1) := by omega
      rw [hidx]
      exact ih (s + 1) (by omega)
    calc
      p_le ^ (d' + 2) * psi P X (N - r) (d' + 1) (2 * ((d' + 2 : ℕ) : ℝ) * t_val)
        = p_le ^ (d' + 1) * (p_le * psi P X (N - r) (d' + 1)
            (2 * ((d' + 2 : ℕ) : ℝ) * t_val)) := by
            rw [pow_succ, mul_assoc]
      _ ≤ p_le ^ (d' + 1) * ∑ s ∈ Finset.Ico r N,
            P.real (firstPassage X t_val s) *
              psi P X (N - 1 - s) d' (2 * ((d' + 1 : ℕ) : ℝ) * t_val) :=
          mul_le_mul_of_nonneg_left h_step2 (pow_nonneg MeasureTheory.measureReal_nonneg (d' + 1))
      _ = ∑ s ∈ Finset.Ico r N,
            P.real (firstPassage X t_val s) *
              (p_le ^ (d' + 1) * psi P X (N - 1 - s) d' (2 * ((d' + 1 : ℕ) : ℝ) * t_val)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ∑ s ∈ Finset.Ico r N,
            P.real (firstPassage X t_val s) *
              simplexSum (fun s' ↦ P.real (firstPassage X t_val s')) (d' + 1) (s + 1) N :=
          Finset.sum_le_sum hterm
      _ = simplexSum (fun s' ↦ P.real (firstPassage X t_val s')) (d' + 2) r N := rfl

private theorem tail_groups_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {l : ℕ} {t : Fin l → ℝ} (ht : ∀ i, 0 ≤ t i)
    {n_grp : Fin l → ℕ} (hn_pos : ∀ i, 1 ≤ n_grp i) :
    let p_le := fun i ↦ P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t i}
    let p_gt := fun i ↦ P.real {ω | t i < maxWalkDist (fun k ↦ X k ω) n}
    let I₀ := hjIndexSet p_le n_grp
    ∀ (m_rem j : ℕ), 1 ≤ j → j + m_rem = l → 1 ≤ m_rem →
      ∀ (k : ℕ), k ≤ n + 1 →
      psi P X k ((∑ idx : Fin l with j ≤ idx.val, n_grp idx) - 1)
        (∑ idx : Fin l with j ≤ idx.val, (2 * (n_grp idx : ℝ)) * t idx) ≤
      (∏ idx ∈ (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) ∩ I₀,
        (p_gt idx) ^ (n_grp idx)) *
      (∏ idx ∈ (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) \ I₀,
        (1 / (Nat.factorial (n_grp idx) : ℝ)) * ((p_gt idx / p_le idx) ^ (n_grp idx))) := by
  intro p_le p_gt I₀ m_rem
  induction m_rem with
  | zero => intro _ _ _ h1; omega
  | succ m_rem ih =>
    intro j hj hjl _ k hk
    let jFin : Fin l := ⟨j, by omega⟩
    let d := n_grp jFin
    have hd : 1 ≤ d := hn_pos jFin
    have hfilt_split :
        (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) =
          insert jFin (Finset.univ.filter fun idx : Fin l ↦ j + 1 ≤ idx.val) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jFin]
      omega
    have hj_not_mem : jFin ∉ (Finset.univ.filter fun idx : Fin l ↦ j + 1 ≤ idx.val) := by
      simp [jFin]
    rcases Nat.eq_zero_or_pos m_rem with rfl | hm_pos
    · have hemp : (Finset.univ.filter fun idx : Fin l ↦ j + 1 ≤ idx.val) = ∅ := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      have hfilt_single : (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) = {jFin} := by
        rw [hfilt_split, hemp]
        rfl
      rw [hfilt_single, Finset.sum_singleton, Finset.sum_singleton]
      by_cases hjI0 : jFin ∈ I₀
      · have hI : ({jFin} ∩ I₀) = {jFin} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hjI0⟩⟩
        have hS : ({jFin} \ I₀) = ∅ := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          intro h hx
          exact hx (h ▸ hjI0)
        rw [hI, hS, Finset.prod_singleton, Finset.prod_empty, mul_one]
        have hW_ge : ((d - 1 : ℕ) : ℝ) * t jFin + t jFin ≤ 2 * (d : ℝ) * t jFin := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            exact_mod_cast (by omega : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1)
          rw [hcast]
          nlinarith [ht jFin]
        have hmono := psi_antitone_W P X k (d - 1) hW_ge
        have hpeel := peel_in_I0 hX hindep hident hinv n (t jFin) (ht jFin) (p_gt jFin)
          MeasureTheory.measureReal_nonneg (d - 1) 0 k (t jFin) (ht jFin) hk
          fun s hs ↦ by
            rw [psi_def]
            refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
            have h1 : t jFin < walkMaxPrefix (fun i ↦ X i ω) s := by
              have h0 : t jFin < walkMaxPrefix (fun i ↦ X i ω) s -
                  maxSubsetStepSum (fun i ↦ X i ω) s 0 := hω
              rwa [maxSubsetStepSum_zero_right, sub_zero] at h0
            obtain ⟨i₀, hi₀_lt, hi₀⟩ :=
              (lt_walkMaxPrefix_iff_of_nonneg (fun i ↦ X i ω) s (ht jFin)).mp h1
            exact hi₀.trans_le (riemannianDist_partialConeProd_le_maxWalkDist _ (by omega))
        rw [zero_add] at hpeel
        have hpow : p_gt jFin ^ (d - 1) * p_gt jFin = p_gt jFin ^ d := by
          rw [← pow_succ, Nat.sub_add_cancel hd]
        exact hmono.trans (hpeel.trans_eq hpow)
      · have hI : ({jFin} ∩ I₀) = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          intro h hx
          exact hjI0 (h ▸ hx)
        have hS : ({jFin} \ I₀) = {jFin} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hjI0⟩⟩
        rw [hI, hS, Finset.prod_empty, Finset.prod_singleton, one_mul]
        have hp_pos : 0 < p_le jFin :=
          (not_mem_hjIndexSet_pos (fun _ ↦ MeasureTheory.measureReal_nonneg) hn_pos hjI0).1
        have harg : 2 * (d : ℝ) * t jFin = 2 * (((d - 1) + 1 : ℕ) : ℝ) * t jFin := by
          have : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
          rw [this]
        have hpeel := peel_last_not_I0_mul hX hindep hident hinv n (t jFin) (ht jFin)
          (d - 1) (n + 1 - k) (Nat.sub_le _ _)
        have hsubk : n + 1 - (n + 1 - k) = k := by omega
        rw [hsubk, ← harg] at hpeel
        have hsimp := simplexSum_le_pow_div_factorial
          (a := fun s ↦ P.real (firstPassage X (t jFin) s))
          (fun _ ↦ MeasureTheory.measureReal_nonneg) (n + 1) d (n + 1 - k) (Nat.sub_le _ _)
        have hsum_a := prob_firstPassage_Ico_le_p_gt (P := P) hX n (n + 1 - k) (ht jFin)
        have hpow_a : (∑ s ∈ Finset.Ico (n + 1 - k) (n + 1),
            P.real (firstPassage X (t jFin) s)) ^ d ≤ p_gt jFin ^ d :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) hsum_a d
        have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
        have hsimp_le : simplexSum (fun s ↦ P.real (firstPassage X (t jFin) s))
            (d - 1 + 1) (n + 1 - k) (n + 1) ≤ p_gt jFin ^ d / (Nat.factorial d : ℝ) := by
          rw [Nat.sub_add_cancel hd]
          exact hsimp.trans (div_le_div_of_nonneg_right hpow_a hfac_pos.le)
        have hple_pow_eq : p_le jFin ^ (d - 1 + 1) = p_le jFin ^ d := by
          rw [Nat.sub_add_cancel hd]
        rw [hple_pow_eq] at hpeel
        have hdiv := hpeel.trans hsimp_le
        rw [← le_div_iff₀' (pow_pos hp_pos d)] at hdiv
        refine hdiv.trans_eq ?_
        rw [div_pow, one_div]
        ring
    · have hj_rem : 1 ≤ j + 1 ∧ (j + 1) + m_rem = l ∧ 1 ≤ m_rem :=
        ⟨by omega, by omega, hm_pos⟩
      let S_next := Finset.univ.filter fun idx : Fin l ↦ j + 1 ≤ idx.val
      let q_next := (∑ idx ∈ S_next, n_grp idx) - 1
      let W_next := ∑ idx ∈ S_next, (2 * (n_grp idx : ℝ)) * t idx
      have hW_next_nn : 0 ≤ W_next :=
        Finset.sum_nonneg fun idx _ ↦
          mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) (ht idx)
      have hq_next_ge1 : 1 ≤ ∑ idx ∈ S_next, n_grp idx := by
        calc
          1 ≤ n_grp ⟨j + 1, by omega⟩ := hn_pos _
          _ ≤ ∑ idx ∈ S_next, n_grp idx :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (by simp [S_next] : (⟨j + 1, by omega⟩ : Fin l) ∈ S_next)
      have hq_split :
          (∑ idx : Fin l with j ≤ idx.val, n_grp idx) - 1 = q_next + d := by
        rw [hfilt_split, Finset.sum_insert hj_not_mem]
        change (d + ∑ idx ∈ S_next, n_grp idx) - 1 = q_next + d
        omega
      have hW_split :
          (∑ idx : Fin l with j ≤ idx.val, (2 * (n_grp idx : ℝ)) * t idx) =
            2 * (d : ℝ) * t jFin + W_next := by
        rw [hfilt_split, Finset.sum_insert hj_not_mem]
      let C_next :=
        (∏ idx ∈ S_next ∩ I₀, (p_gt idx) ^ (n_grp idx)) *
        (∏ idx ∈ S_next \ I₀,
          (1 / (Nat.factorial (n_grp idx) : ℝ)) * ((p_gt idx / p_le idx) ^ (n_grp idx)))
      have hC_nn : 0 ≤ C_next :=
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg MeasureTheory.measureReal_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ mul_nonneg
            (div_nonneg one_pos.le (Nat.cast_nonneg _))
            (pow_nonneg
              (div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg) _))
      have hih_all : ∀ s ≤ n + 1, psi P X s q_next W_next ≤ C_next := fun s hs ↦
        ih (j + 1) hj_rem.1 hj_rem.2.1 hj_rem.2.2 s hs
      have hI_split :
          (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) ∩ I₀ =
            if jFin ∈ I₀ then insert jFin (S_next ∩ I₀) else S_next ∩ I₀ := by
        rw [hfilt_split]
        by_cases hjI0 : jFin ∈ I₀
        · simp [hjI0, Finset.insert_inter_of_mem, S_next]
        · simp [hjI0, Finset.insert_inter_of_notMem, S_next]
      have hS_split :
          (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) \ I₀ =
            if jFin ∈ I₀ then S_next \ I₀ else insert jFin (S_next \ I₀) := by
        rw [hfilt_split]
        by_cases hjI0 : jFin ∈ I₀
        · simp [hjI0, Finset.insert_sdiff_of_mem, S_next]
        · simp [hjI0, Finset.insert_sdiff_of_notMem, S_next]
      rw [hq_split, hW_split]
      by_cases hjI0 : jFin ∈ I₀
      · have hI' : (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) ∩ I₀ =
            insert jFin (S_next ∩ I₀) := by rw [hI_split, ite_eq_left hjI0]
        have hS' : (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) \ I₀ = S_next \ I₀ := by
          rw [hS_split, ite_eq_left hjI0]
        have hj_not_I : jFin ∉ S_next ∩ I₀ := fun h ↦ hj_not_mem (Finset.mem_inter.mp h).1
        rw [hI', hS', Finset.prod_insert hj_not_I, mul_assoc]
        have hW_le : (d : ℝ) * t jFin + W_next ≤ 2 * (d : ℝ) * t jFin + W_next := by
          nlinarith [ht jFin]
        have hmono := psi_antitone_W P X k (q_next + d) hW_le
        have hpeel := peel_in_I0 hX hindep hident hinv n (t jFin) (ht jFin) C_next hC_nn
          d q_next k W_next hW_next_nn hk fun s _ ↦ hih_all s (by omega)
        have hW_assoc : 2 * (d : ℝ) * t jFin = 2 * ((d : ℝ) * t jFin) := by ring
        rw [hW_assoc] at hmono
        refine (hmono.trans hpeel).trans_eq ?_
        dsimp [C_next, d, p_gt]
        ring
      · have hI' : (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) ∩ I₀ = S_next ∩ I₀ := by
          rw [hI_split, ite_eq_right hjI0]
        have hS' : (Finset.univ.filter fun idx : Fin l ↦ j ≤ idx.val) \ I₀ =
            insert jFin (S_next \ I₀) := by
          rw [hS_split, ite_eq_right hjI0]
        have hj_not_S : jFin ∉ S_next \ I₀ := fun h ↦ hj_not_mem (Finset.mem_sdiff.mp h).1
        rw [hI', hS', Finset.prod_insert hj_not_S]
        have hp_pos : 0 < p_le jFin :=
          (not_mem_hjIndexSet_pos (fun _ ↦ MeasureTheory.measureReal_nonneg) hn_pos hjI0).1
        have hpeel := peel_not_I0_div hX hindep hident hinv n (t jFin) (ht jFin) C_next hC_nn
          d q_next (n + 1 - k) W_next hW_next_nn (Nat.sub_le _ _) hp_pos
          fun r' _ _ ↦ hih_all (n + 1 - r') (Nat.sub_le _ _)
        have hsubk : n + 1 - (n + 1 - k) = k := by omega
        rw [hsubk] at hpeel
        refine hpeel.trans_eq ?_
        dsimp [C_next, d]
        ring

theorem peel_group_zero_of_lt_threshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {l : ℕ} (hl : 1 ≤ l)
    {t : Fin l → ℝ} (ht : ∀ i, 0 ≤ t i)
    {n_grp : Fin l → ℕ} (hn_pos : ∀ i, 1 ≤ n_grp i) :
    let p_le := fun i ↦ P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t i}
    let p_gt := fun i ↦ P.real {ω | t i < maxWalkDist (fun k ↦ X k ω) n}
    let I₀ := hjIndexSet p_le n_grp
    psi P X (n + 1) ((∑ i : Fin l, n_grp i) - 1)
      ((2 * (n_grp ⟨0, hl⟩ : ℝ) - 1) * t ⟨0, hl⟩ +
        ∑ idx : Fin l with 1 ≤ idx.val, (2 * (n_grp idx : ℝ)) * t idx) ≤
      (p_le ⟨0, hl⟩) ^ (if (⟨0, hl⟩ : Fin l) ∉ I₀ then 1 else 0) *
        (∏ j ∈ I₀, (p_gt j) ^ (n_grp j)) *
        (∏ j ∈ Finset.univ \ I₀,
          (1 / (Nat.factorial (n_grp j) : ℝ)) * ((p_gt j / p_le j) ^ (n_grp j))) := by
  intro p_le p_gt I₀
  let N := n + 1
  let j₀ : Fin l := ⟨0, hl⟩
  let d₀ := n_grp j₀
  have hd₀ : 1 ≤ d₀ := hn_pos j₀
  let S₁ : Finset (Fin l) := Finset.univ.filter fun idx : Fin l ↦ 1 ≤ idx.val
  have hS_univ : (Finset.univ : Finset (Fin l)) = insert j₀ S₁ := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, j₀, S₁, true_iff]
    omega
  have hj₀_not_S₁ : j₀ ∉ S₁ := by simp [j₀, S₁]
  have hI_split : I₀ = if j₀ ∈ I₀ then insert j₀ (S₁ ∩ I₀) else S₁ ∩ I₀ := by
    conv_lhs => rw [← Finset.univ_inter I₀, hS_univ]
    by_cases h0 : j₀ ∈ I₀
    · simp [h0, Finset.insert_inter_of_mem]
    · simp [h0, Finset.insert_inter_of_notMem]
  have hS_split : Finset.univ \ I₀ =
      if j₀ ∈ I₀ then S₁ \ I₀ else insert j₀ (S₁ \ I₀) := by
    rw [hS_univ]
    by_cases h0 : j₀ ∈ I₀
    · simp [h0, Finset.insert_sdiff_of_mem]
    · simp [h0, Finset.insert_sdiff_of_notMem]
  have hj₀_not_I : j₀ ∉ S₁ ∩ I₀ := fun h ↦ hj₀_not_S₁ (Finset.mem_inter.mp h).1
  have hj₀_not_S : j₀ ∉ S₁ \ I₀ := fun h ↦ hj₀_not_S₁ (Finset.mem_sdiff.mp h).1
  rcases Nat.eq_or_lt_of_le hl with hl1 | hl2
  · have hS₁_empty : S₁ = ∅ := by
      ext idx
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    have hsum_eq : ∑ i : Fin l, n_grp i = d₀ := by
      rw [hS_univ, hS₁_empty]
      change ∑ i ∈ {j₀}, n_grp i = d₀
      rw [Finset.sum_singleton]
    have hS₁_sum0 : ∑ idx ∈ S₁, (2 * (n_grp idx : ℝ)) * t idx = 0 := by
      rw [hS₁_empty, Finset.sum_empty]
    change psi P X N ((∑ i : Fin l, n_grp i) - 1)
        ((2 * (d₀ : ℝ) - 1) * t j₀ + ∑ idx ∈ S₁, (2 * (n_grp idx : ℝ)) * t idx) ≤ _
    rw [hsum_eq, hS₁_sum0, add_zero]
    by_cases h0 : j₀ ∈ I₀
    · have hI' : I₀ = {j₀} := by
        rw [hI_split, ite_eq_left h0, hS₁_empty, Finset.empty_inter]
        rfl
      have hS' : Finset.univ \ I₀ = ∅ := by
        rw [hS_split, ite_eq_left h0, hS₁_empty, Finset.empty_sdiff]
      have hnot0 : ¬ j₀ ∉ I₀ := not_not.mpr h0
      rw [ite_eq_right hnot0, pow_zero, one_mul, hS', hI', Finset.prod_singleton,
        Finset.prod_empty, mul_one]
      have hW_ge : ((d₀ - 1 : ℕ) : ℝ) * t j₀ + t j₀ ≤ (2 * (d₀ : ℝ) - 1) * t j₀ := by
        have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
        have hcast : ((d₀ - 1 : ℕ) : ℝ) = (d₀ : ℝ) - 1 := by
          exact_mod_cast (by omega : ((d₀ - 1 : ℕ) : ℤ) = (d₀ : ℤ) - 1)
        rw [hcast]
        nlinarith [ht j₀]
      have hmono := psi_antitone_W P X N (d₀ - 1) hW_ge
      have hpeel := peel_in_I0 hX hindep hident hinv n (t j₀) (ht j₀) (p_gt j₀)
        MeasureTheory.measureReal_nonneg (d₀ - 1) 0 N (t j₀) (ht j₀) le_rfl
        fun s hs ↦ by
          rw [psi_def]
          refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
          have h1 : t j₀ < walkMaxPrefix (fun i ↦ X i ω) s := by
            have h0' : t j₀ < walkMaxPrefix (fun i ↦ X i ω) s -
                maxSubsetStepSum (fun i ↦ X i ω) s 0 := hω
            rwa [maxSubsetStepSum_zero_right, sub_zero] at h0'
          obtain ⟨i₀, hi₀_lt, hi₀⟩ :=
            (lt_walkMaxPrefix_iff_of_nonneg (fun i ↦ X i ω) s (ht j₀)).mp h1
          exact hi₀.trans_le (riemannianDist_partialConeProd_le_maxWalkDist _ (by omega))
      rw [zero_add] at hpeel
      have hpow : p_gt j₀ ^ (d₀ - 1) * p_gt j₀ = p_gt j₀ ^ d₀ := by
        rw [← pow_succ, Nat.sub_add_cancel hd₀]
      exact hmono.trans (hpeel.trans_eq hpow)
    · have hI' : I₀ = ∅ := by
        rw [hI_split, ite_eq_right h0, hS₁_empty, Finset.empty_inter]
      have hS' : Finset.univ \ I₀ = {j₀} := by
        rw [hS_split, ite_eq_right h0, hS₁_empty, Finset.empty_sdiff]
        rfl
      rw [ite_eq_left h0, pow_one, hS', hI', Finset.prod_empty, mul_one,
        Finset.prod_singleton]
      have hnot := not_mem_hjIndexSet_pos (fun _ ↦ MeasureTheory.measureReal_nonneg) hn_pos h0
      have hp_pos : 0 < p_le j₀ := hnot.1
      have hd₀_ge2 : 2 ≤ d₀ := by simpa [j₀] using hnot.2
      have hstep1 := psi_step_one hX hindep hident hinv (k := N) (by omega : 1 ≤ d₀ - 1) (ht j₀)
        (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg (d₀ - 1))) (ht j₀))
      have harg_1 : t j₀ + 2 * ((d₀ - 1 : ℕ) : ℝ) * t j₀ = (2 * (d₀ : ℝ) - 1) * t j₀ := by
        have hcast : ((d₀ - 1 : ℕ) : ℝ) = (d₀ : ℝ) - 1 := by
          exact_mod_cast (by omega : ((d₀ - 1 : ℕ) : ℤ) = (d₀ : ℤ) - 1)
        rw [hcast]
        ring
      rw [harg_1] at hstep1
      have hterm : ∀ s ∈ Finset.range N,
          P.real (firstPassage X (t j₀) s) *
            psi P X (N - 1 - s) (d₀ - 2) (2 * ((d₀ - 1 : ℕ) : ℝ) * t j₀) ≤
          P.real (firstPassage X (t j₀) s) *
            (simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N /
              p_le j₀ ^ (d₀ - 1)) := by
        intro s hs
        have hsk : s < N := Finset.mem_range.mp hs
        refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
        have hlast := peel_last_not_I0_mul hX hindep hident hinv n (t j₀) (ht j₀)
          (d₀ - 2) (s + 1) (by omega)
        have hidx1 : n + 1 - (s + 1) = N - 1 - s := by omega
        have hidx2 : d₀ - 2 + 1 = d₀ - 1 := by omega
        rw [hidx1, hidx2] at hlast
        exact (le_div_iff₀' (pow_pos hp_pos (d₀ - 1))).mpr hlast
      have hsimp_prod :
          (∑ s ∈ Finset.range N,
            P.real (firstPassage X (t j₀) s) *
              simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N) =
            simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) d₀ 0 N := by
        have hd₀_eq : d₀ = (d₀ - 1) + 1 := (Nat.sub_add_cancel hd₀).symm
        conv_rhs => rw [hd₀_eq]
        simp only [simplexSum, Nat.Ico_zero_eq_range]
      have hsimp_bd := simplexSum_le_pow_div_factorial
        (a := fun s ↦ P.real (firstPassage X (t j₀) s))
        (fun _ ↦ MeasureTheory.measureReal_nonneg) N d₀ 0 (Nat.zero_le N)
      have hsum_a := prob_firstPassage_Ico_le_p_gt (P := P) hX n 0 (ht j₀)
      have hpow_a : (∑ s ∈ Finset.Ico 0 N, P.real (firstPassage X (t j₀) s)) ^ d₀ ≤
          p_gt j₀ ^ d₀ :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) hsum_a d₀
      have hfac_pos : (0 : ℝ) < (Nat.factorial d₀ : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d₀)
      have hsimp_le : simplexSum (fun s ↦ P.real (firstPassage X (t j₀) s)) d₀ 0 N ≤
          p_gt j₀ ^ d₀ / (Nat.factorial d₀ : ℝ) :=
        hsimp_bd.trans (div_le_div_of_nonneg_right hpow_a hfac_pos.le)
      have hsub_idx : (d₀ - 1) - 1 = d₀ - 2 := by omega
      rw [hsub_idx] at hstep1
      calc
        psi P X N (d₀ - 1) ((2 * (d₀ : ℝ) - 1) * t j₀)
          ≤ ∑ s ∈ Finset.range N,
              P.real (firstPassage X (t j₀) s) *
                psi P X (N - 1 - s) (d₀ - 2) (2 * ((d₀ - 1 : ℕ) : ℝ) * t j₀) := hstep1
        _ ≤ ∑ s ∈ Finset.range N,
              P.real (firstPassage X (t j₀) s) *
                (simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N /
                  p_le j₀ ^ (d₀ - 1)) := Finset.sum_le_sum hterm
        _ = simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) d₀ 0 N /
              p_le j₀ ^ (d₀ - 1) := by
            simp_rw [mul_div_assoc', ← Finset.sum_div, hsimp_prod]
        _ ≤ (p_gt j₀ ^ d₀ / (Nat.factorial d₀ : ℝ)) / p_le j₀ ^ (d₀ - 1) :=
            div_le_div_of_nonneg_right hsimp_le (pow_pos hp_pos (d₀ - 1)).le
        _ = p_le j₀ * ((1 / (Nat.factorial d₀ : ℝ)) * (p_gt j₀ / p_le j₀) ^ d₀) := by
            rw [div_pow]
            have hpow_split : p_le j₀ ^ d₀ = p_le j₀ * p_le j₀ ^ (d₀ - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hd₀, pow_succ']
            rw [hpow_split]
            field_simp [hp_pos.ne', hfac_pos.ne']
  · have hm_rem_ge1 : 1 ≤ l - 1 := by omega
    let q_next := (∑ idx ∈ S₁, n_grp idx) - 1
    let W_next := ∑ idx ∈ S₁, (2 * (n_grp idx : ℝ)) * t idx
    have hW_next_nn : 0 ≤ W_next :=
      Finset.sum_nonneg fun idx _ ↦
        mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) (ht idx)
    have hq_next_ge1 : 1 ≤ ∑ idx ∈ S₁, n_grp idx := by
      calc
        1 ≤ n_grp ⟨1, hl2⟩ := hn_pos _
        _ ≤ ∑ idx ∈ S₁, n_grp idx :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (by simp [S₁] : (⟨1, hl2⟩ : Fin l) ∈ S₁)
    have hq_split : (∑ i : Fin l, n_grp i) - 1 = q_next + d₀ := by
      rw [hS_univ, Finset.sum_insert hj₀_not_S₁]
      change (d₀ + ∑ idx ∈ S₁, n_grp idx) - 1 = q_next + d₀
      omega
    let C_next :=
      (∏ idx ∈ S₁ ∩ I₀, (p_gt idx) ^ (n_grp idx)) *
      (∏ idx ∈ S₁ \ I₀,
        (1 / (Nat.factorial (n_grp idx) : ℝ)) * ((p_gt idx / p_le idx) ^ (n_grp idx)))
    have hC_nn : 0 ≤ C_next :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg MeasureTheory.measureReal_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ mul_nonneg
          (div_nonneg one_pos.le (Nat.cast_nonneg _))
          (pow_nonneg
            (div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg) _))
    have htail : ∀ s ≤ N, psi P X s q_next W_next ≤ C_next := fun s hs ↦
      tail_groups_bound hX hindep hident hinv n ht hn_pos (l - 1) 1 le_rfl (by omega)
        hm_rem_ge1 s hs
    by_cases h0 : j₀ ∈ I₀
    · have hI_prod : (∏ j ∈ I₀, (p_gt j) ^ (n_grp j)) =
          p_gt j₀ ^ d₀ * ∏ idx ∈ S₁ ∩ I₀, (p_gt idx) ^ (n_grp idx) := by
        conv_lhs => rw [hI_split, ite_eq_left h0]
        rw [Finset.prod_insert hj₀_not_I]
      have hS_prod : (∏ j ∈ Finset.univ \ I₀,
          (1 / (Nat.factorial (n_grp j) : ℝ)) * ((p_gt j / p_le j) ^ (n_grp j))) =
          ∏ idx ∈ S₁ \ I₀,
            (1 / (Nat.factorial (n_grp idx) : ℝ)) * ((p_gt idx / p_le idx) ^ (n_grp idx)) := by
        conv_lhs => rw [hS_split, ite_eq_left h0]
      have hnot0 : ¬ j₀ ∉ I₀ := not_not.mpr h0
      rw [ite_eq_right hnot0, pow_zero, one_mul, hq_split, hI_prod, hS_prod]
      have hW_ge : (d₀ : ℝ) * t j₀ + W_next ≤ (2 * (d₀ : ℝ) - 1) * t j₀ + W_next := by
        have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
        nlinarith [ht j₀]
      have hmono := psi_antitone_W P X N (q_next + d₀) hW_ge
      have hpeel := peel_in_I0 hX hindep hident hinv n (t j₀) (ht j₀) C_next hC_nn
        d₀ q_next N W_next hW_next_nn le_rfl fun s hs ↦ htail s hs
      refine (hmono.trans hpeel).trans_eq ?_
      dsimp [C_next, d₀, p_gt]
      ring
    · have hI_prod : (∏ j ∈ I₀, (p_gt j) ^ (n_grp j)) =
          ∏ idx ∈ S₁ ∩ I₀, (p_gt idx) ^ (n_grp idx) := by
        conv_lhs => rw [hI_split, ite_eq_right h0]
      have hS_prod : (∏ j ∈ Finset.univ \ I₀,
          (1 / (Nat.factorial (n_grp j) : ℝ)) * ((p_gt j / p_le j) ^ (n_grp j))) =
          ((1 / (Nat.factorial d₀ : ℝ)) * ((p_gt j₀ / p_le j₀) ^ d₀)) *
            ∏ idx ∈ S₁ \ I₀,
              (1 / (Nat.factorial (n_grp idx) : ℝ)) * ((p_gt idx / p_le idx) ^ (n_grp idx)) := by
        conv_lhs => rw [hS_split, ite_eq_right h0]
        rw [Finset.prod_insert hj₀_not_S]
      rw [ite_eq_left h0, pow_one, hq_split, hI_prod, hS_prod]
      have hnot := not_mem_hjIndexSet_pos (fun _ ↦ MeasureTheory.measureReal_nonneg) hn_pos h0
      have hp_pos : 0 < p_le j₀ := hnot.1
      have hd₀_ge2 : 2 ≤ d₀ := by simpa [j₀] using hnot.2
      have hstep1 := psi_step_one hX hindep hident hinv (k := N)
        (by omega : 1 ≤ q_next + d₀) (ht j₀)
        (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg (d₀ - 1))) (ht j₀))
          hW_next_nn)
      have harg_1 : t j₀ + (2 * ((d₀ - 1 : ℕ) : ℝ) * t j₀ + W_next) =
          (2 * (d₀ : ℝ) - 1) * t j₀ + W_next := by
        have hcast : ((d₀ - 1 : ℕ) : ℝ) = (d₀ : ℝ) - 1 := by
          exact_mod_cast (by omega : ((d₀ - 1 : ℕ) : ℤ) = (d₀ : ℤ) - 1)
        rw [hcast]
        ring
      rw [harg_1] at hstep1
      have hterm : ∀ s ∈ Finset.range N,
          P.real (firstPassage X (t j₀) s) *
            psi P X (N - 1 - s) (q_next + (d₀ - 1)) (2 * ((d₀ - 1 : ℕ) : ℝ) * t j₀ + W_next) ≤
          P.real (firstPassage X (t j₀) s) *
            (simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N *
              C_next / p_le j₀ ^ (d₀ - 1)) := by
        intro s hs
        have hsk : s < N := Finset.mem_range.mp hs
        refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
        have hpeel := peel_not_I0_mul hX hindep hident hinv n (t j₀) (ht j₀) C_next
          (d₀ - 1) q_next (s + 1) W_next hW_next_nn (by omega)
          fun r' _ _ ↦ htail (N - r') (Nat.sub_le _ _)
        have hidx1 : n + 1 - (s + 1) = N - 1 - s := by omega
        rw [hidx1] at hpeel
        exact (le_div_iff₀' (pow_pos hp_pos (d₀ - 1))).mpr hpeel
      have hsimp_prod :
          (∑ s ∈ Finset.range N,
            P.real (firstPassage X (t j₀) s) *
              simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N) =
            simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) d₀ 0 N := by
        have hd₀_eq : d₀ = (d₀ - 1) + 1 := (Nat.sub_add_cancel hd₀).symm
        conv_rhs => rw [hd₀_eq]
        simp only [simplexSum, Nat.Ico_zero_eq_range]
      have hsimp_bd := simplexSum_le_pow_div_factorial
        (a := fun s ↦ P.real (firstPassage X (t j₀) s))
        (fun _ ↦ MeasureTheory.measureReal_nonneg) N d₀ 0 (Nat.zero_le N)
      have hsum_a := prob_firstPassage_Ico_le_p_gt (P := P) hX n 0 (ht j₀)
      have hpow_a : (∑ s ∈ Finset.Ico 0 N, P.real (firstPassage X (t j₀) s)) ^ d₀ ≤
          p_gt j₀ ^ d₀ :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) hsum_a d₀
      have hfac_pos : (0 : ℝ) < (Nat.factorial d₀ : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d₀)
      have hsimp_le : simplexSum (fun s ↦ P.real (firstPassage X (t j₀) s)) d₀ 0 N ≤
          p_gt j₀ ^ d₀ / (Nat.factorial d₀ : ℝ) :=
        hsimp_bd.trans (div_le_div_of_nonneg_right hpow_a hfac_pos.le)
      have hsub_idx : q_next + d₀ - 1 = q_next + (d₀ - 1) := by omega
      rw [hsub_idx] at hstep1
      calc
        psi P X N (q_next + d₀) ((2 * (d₀ : ℝ) - 1) * t j₀ + W_next)
          ≤ ∑ s ∈ Finset.range N,
              P.real (firstPassage X (t j₀) s) *
                psi P X (N - 1 - s) (q_next + (d₀ - 1))
                  (2 * ((d₀ - 1 : ℕ) : ℝ) * t j₀ + W_next) := hstep1
        _ ≤ ∑ s ∈ Finset.range N,
              P.real (firstPassage X (t j₀) s) *
                (simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N *
                  C_next / p_le j₀ ^ (d₀ - 1)) := Finset.sum_le_sum hterm
        _ = simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) d₀ 0 N * C_next /
              p_le j₀ ^ (d₀ - 1) := by
            have hlin : ∀ s ∈ Finset.range N,
                P.real (firstPassage X (t j₀) s) *
                  (simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N *
                    C_next / p_le j₀ ^ (d₀ - 1)) =
                (P.real (firstPassage X (t j₀) s) *
                  simplexSum (fun s' ↦ P.real (firstPassage X (t j₀) s')) (d₀ - 1) (s + 1) N) *
                    C_next / p_le j₀ ^ (d₀ - 1) := fun s _ ↦ by ring
            rw [Finset.sum_congr rfl hlin, ← Finset.sum_div, ← Finset.sum_mul, hsimp_prod]
        _ ≤ (p_gt j₀ ^ d₀ / (Nat.factorial d₀ : ℝ)) * C_next / p_le j₀ ^ (d₀ - 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsimp_le hC_nn)
              (pow_pos hp_pos (d₀ - 1)).le
        _ = p_le j₀ * (∏ idx ∈ S₁ ∩ I₀, (p_gt idx) ^ (n_grp idx)) *
              (((1 / (Nat.factorial d₀ : ℝ)) * (p_gt j₀ / p_le j₀) ^ d₀) *
                ∏ idx ∈ S₁ \ I₀,
                  (1 / (Nat.factorial (n_grp idx) : ℝ)) *
                    ((p_gt idx / p_le idx) ^ (n_grp idx))) := by
            dsimp [C_next]
            rw [div_pow]
            have hpow_split : p_le j₀ ^ d₀ = p_le j₀ * p_le j₀ ^ (d₀ - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hd₀, pow_succ']
            rw [hpow_split]
            field_simp [hp_pos.ne', hfac_pos.ne']


end Papers.arxiv_2206_10138
