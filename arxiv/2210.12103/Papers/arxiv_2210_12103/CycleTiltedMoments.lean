module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.CycleTiltedExact

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Asymptotic Tilted Joint Cycle Factorial Moments

This module completes the verification of condition `(b)` of the small subgraph conditioning
method for modulo-`5` orientations of random `9`-regular configurations (Delcourt–Huq–Prałat,
`arXiv:2210.12103`, Section 2, Equations `(674)`–`(719)`):

1. **Exact disjoint-cycle tilted sum (`sum_validOrientationCount_disjoint_cycleTuple`)**:
   combines the edge-orientation fiber formula with cyclic sink counts to express the sum of
   `validOrientationCount` over pairings extending a vertex-disjoint consistent cycle tuple.
2. **Tilted joint cycle factorial moments
   (`tendsto_integral_validOrientationCount_mul_prod_descFactorial_div`)**:
   proves that $\mathbb{E}_{\mathcal{P}_{2m, 9}}[Y(2m) \prod_{r < K} [X_{r+1}(2m)]_{j_r}] /
   \mathbb{E}_{\mathcal{P}_{2m, 9}}[Y(2m)] \to \prod_{r < K} \mu_{r+1}^{j_r}$ as $m \to \infty$.

## Main declarations

* `Papers.arxiv_2210_12103.sum_validOrientationCount_disjoint_cycleTuple`.
* `Papers.arxiv_2210_12103.tendsto_integral_validOrientationCount_mul_prod_descFactorial_div`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equations `(674)`–`(719)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics BigOperators Nat

namespace Papers.arxiv_2210_12103

private lemma tendsto_finset_prod_one {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ s, f i m) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma descFactorial_mul_factorial_self {m p : ℕ} (hp : p ≤ m) :
    m.descFactorial p * (m - p)! = m ! := by
  induction p with
  | zero => simp
  | succ d ih =>
    have hd : d ≤ m := by omega
    rw [Nat.descFactorial_succ, mul_comm (m - d), mul_assoc]
    have hsub : m - d - 1 = m - (d + 1) := by omega
    rw [← hsub, Nat.mul_factorial_pred (by omega : m - d ≠ 0)]
    exact ih hd

private lemma tendsto_central_choose_shift_div (I b c : ℕ) (hb : b ≤ I) (hc : c ≤ I) :
    Tendsto
      (fun m : ℕ ↦
        (((2 * m - 2 * I).choose ((m + c) - (I + b)) : ℝ) /
          (((2 * m).choose m : ℝ))))
      atTop (𝓝 ((1 / 2 : ℝ) ^ (2 * I))) := by
  obtain ⟨p, hp_eq⟩ : ∃ p, p = I + b - c := ⟨_, rfl⟩
  obtain ⟨q, hq_eq⟩ : ∃ q, q = I - b + c := ⟨_, rfl⟩
  have hpq : p + q = 2 * I := by omega
  have hdesc_lim : ∀ r : ℕ,
      Tendsto (fun m : ℕ ↦ ((m.descFactorial r : ℝ) / ((m : ℝ) ^ r))) atTop (𝓝 1) := by
    intro r
    have hprod_df : ∀ m : ℕ, (m.descFactorial r : ℝ) =
        ∏ t ∈ Finset.range r, ((m : ℝ) - (t : ℝ)) := by
      intro m
      induction r with
      | zero => simp
      | succ d ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, Nat.cast_mul, ih]
        by_cases hd : d ≤ m
        · rw [Nat.cast_sub hd]
        · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero]
          rw [Finset.prod_eq_zero (f := fun t : ℕ ↦ (m : ℝ) - (t : ℝ))
            (Finset.mem_range.mpr (by omega : m < d)) (sub_self (m : ℝ)), zero_mul]
    have hterm_lim : ∀ t ∈ Finset.range r,
        Tendsto (fun m : ℕ ↦ (((m : ℝ) - (t : ℝ)) / (m : ℝ))) atTop (𝓝 1) := by
      intro t _
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (t : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    have hp := tendsto_finset_prod_one (Finset.range r) hterm_lim
    refine hp.congr fun m ↦ ?_
    rw [Finset.prod_div_distrib, ← hprod_df, Finset.prod_const, Finset.card_range]
  have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop.mpr fun k ↦ eventually_atTop.mpr ⟨k, fun m hm ↦ by omega⟩
  have h2m_lim := (hdesc_lim (2 * I)).comp hmul2
  have hquot := ((hdesc_lim p).mul (hdesc_lim q)).div h2m_lim (by norm_num : (1 : ℝ) ≠ 0)
  have hlim1 := hquot.mul_const ((1 / 2 : ℝ) ^ (2 * I))
  rw [one_mul, div_one, one_mul] at hlim1
  refine hlim1.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * I + 1)] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmp : (m + c) - (I + b) = m - p := by omega
  have hmq : (2 * m - 2 * I) - (m - p) = m - q := by omega
  have hch1 : ((2 * m - 2 * I).choose (m - p) : ℝ) * (((m - p)! : ℝ) * ((m - q)! : ℝ)) =
      ((2 * m - 2 * I)! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m - p ≤ 2 * m - 2 * I)
    rw [hmq, mul_assoc] at hnat
    exact_mod_cast hnat
  have hch2 : ((2 * m).choose m : ℝ) * ((m ! : ℝ) * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hsub : 2 * m - m = m := by omega
    rw [hsub, mul_assoc] at hnat
    exact_mod_cast hnat
  have hdf_p : (m.descFactorial p : ℝ) * ((m - p)! : ℝ) = (m ! : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_self (by omega : p ≤ m)
  have hdf_q : (m.descFactorial q : ℝ) * ((m - q)! : ℝ) = (m ! : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_self (by omega : q ≤ m)
  have hdf_2I : ((2 * m).descFactorial (2 * I) : ℝ) * ((2 * m - 2 * I)! : ℝ) = ((2 * m)! : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_self (by omega : 2 * I ≤ 2 * m)
  have hpow_eq : ((m : ℝ) ^ p * (m : ℝ) ^ q) / (((2 * m : ℕ) : ℝ) ^ (2 * I)) =
      ((1 / 2 : ℝ) ^ (2 * I)) := by
    rw [← pow_add, hpq]
    push_cast
    rw [mul_pow, one_div, inv_pow]
    field_simp [hm_pos.ne']
  have hfac_ne1 : ((m - p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_ne2 : ((m - q)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch2_ne : ((2 * m).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hdf2I_ne : ((2 * m).descFactorial (2 * I) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  simp only [Pi.div_apply, Function.comp_apply, hmp]
  rw [← hpow_eq]
  have hrat :
      ((2 * m - 2 * I).choose (m - p) : ℝ) / ((2 * m).choose m : ℝ) =
      ((m.descFactorial p : ℝ) * (m.descFactorial q : ℝ)) /
        (((2 * m).descFactorial (2 * I) : ℝ)) := by
    rw [div_eq_div_iff hch2_ne hdf2I_ne]
    apply mul_right_cancel₀ (mul_ne_zero hfac_ne1 hfac_ne2)
    calc ((2 * m - 2 * I).choose (m - p) : ℝ) * ((2 * m).descFactorial (2 * I) : ℝ) *
          (((m - p)! : ℝ) * ((m - q)! : ℝ))
        = (((2 * m - 2 * I).choose (m - p) : ℝ) * (((m - p)! : ℝ) * ((m - q)! : ℝ))) *
            ((2 * m).descFactorial (2 * I) : ℝ) := by ring
      _ = ((2 * m)! : ℝ) := by rw [hch1, mul_comm, hdf_2I]
      _ = ((2 * m).choose m : ℝ) * ((m ! : ℝ) * (m ! : ℝ)) := hch2.symm
      _ = ((2 * m).choose m : ℝ) *
            (((m.descFactorial p : ℝ) * ((m - p)! : ℝ)) *
             ((m.descFactorial q : ℝ) * ((m - q)! : ℝ))) := by rw [hdf_p, hdf_q]
      _ = ((m.descFactorial p : ℝ) * (m.descFactorial q : ℝ)) *
            ((2 * m).choose m : ℝ) * (((m - p)! : ℝ) * ((m - q)! : ℝ)) := by ring
  rw [hrat]
  field_simp [hm_pos.ne', h2m_pos.ne', hdf2I_ne]

/-- Exact sum of `validOrientationCount (2 * m) σ` over all pairings `σ` extending a
vertex-disjoint consistent cycle tuple `C` (Section 2, Equations `(695)`–`(706)` of
`arXiv:2210.12103`). -/
theorem sum_validOrientationCount_disjoint_cycleTuple {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j}
    [DecidablePred (fun σ ↦ IsDistinctCycleTuple σ C)]
    (hC : IsConsistentCycleTuple C)
    (hdisj : IsDisjointCycleTuple C) (hmV : totalCycleLen K j ≤ m) :
    ∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
      (fun σ ↦ IsDistinctCycleTuple σ C),
      validOrientationCount (2 * m) σ =
    (9 * m - totalCycleLen K j)! *
      ∑ i : CycleSlot K j → Fin (m + 1),
        (∏ s : CycleSlot K j, cycleOrientSinkCount (s.1.val + 1) (i s).val) *
          7 ^ (totalCycleLen K j - 2 * ∑ s, (i s).val) *
          36 ^ (2 * m - totalCycleLen K j) *
          ∑ b ∈ Finset.range ((∑ s, (i s).val) + 1),
            ∑ c ∈ Finset.range ((∑ s, (i s).val) + 1),
              (∑ s, (i s).val).choose b * (∑ s, (i s).val).choose c *
                21 ^ (b + c) *
                (2 * m - 2 * ∑ s, (i s).val).choose
                  ((m + c) - ((∑ s, (i s).val) + b)) := by
  classical
  let P := SimpleGraph.pairingFinset (NineHalfEdge (2 * m))
  let DirSet := (Finset.univ : Finset (NineHalfEdge (2 * m) → Bool)).filter fun dir ↦
    ∀ v : Fin (2 * m),
      #{j : Fin 9 | dir ⟨v, j⟩ = true} = 2 ∨ #{j : Fin 9 | dir ⟨v, j⟩ = true} = 7
  let H := tupleHalfEdges C
  let Pos := Σ s : CycleSlot K j, Fin (s.1.val + 1)
  have hcard_pos : Fintype.card Pos = totalCycleLen K j := by
    dsimp only [Pos]
    rw [totalCycleLen_def, Fintype.card_sigma]
    simp
  let vertOf (p : Pos) : Fin (2 * m) := (C p.1).1 p.2
  have hinj_vert : Function.Injective vertOf := by
    have hunion : tupleVertexSet C = Finset.univ.image vertOf := by
      ext v; simp [Pos, vertOf]
    rw [isDisjointCycleTuple_iff] at hdisj
    rw [hunion] at hdisj
    have hcard_img : #(Finset.univ.image vertOf) = #(Finset.univ : Finset Pos) := by
      rw [hdisj, Finset.card_univ, hcard_pos]
    exact fun p₁ p₂ h ↦
      (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ p₁) (Finset.mem_univ p₂) h
  rcases hC with ⟨σ₀, hσ₀P, hσ₀C⟩
  -- Swap sum between `σ` and `dir ∈ DirSet`
  have h1 : ∀ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C),
      validOrientationCount (2 * m) σ =
      #(DirSet.filter fun dir ↦ ∀ x, dir (σ x) = !dir x) := by
    intro σ _
    rw [validOrientationCount_def]
    congr 1
    ext dir
    simp only [mem_validOrientationSet, isValidPairingOrientation_iff_inDegree_two_or_seven,
      DirSet, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pairingInDegree_def]
    tauto
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hdir_sum :
      (∑ dir ∈ DirSet, ∑ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C),
        if ∀ x, dir (σ x) = !dir x then 1 else 0) =
      ∑ dir ∈ DirSet.filter (fun dir ↦
          ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
            dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩),
        if #{x : NineHalfEdge (2 * m) | x ∉ H ∧ dir x = true} =
          9 * m - totalCycleLen K j then
          (9 * m - totalCycleLen K j)!
        else 0 := by
    rw [Finset.sum_filter (s := DirSet)]
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    by_cases hflipC : ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
        dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hflipC h, ← Finset.card_filter]
      have hfilt_eq : (P.filter fun σ ↦ IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x) =
          (P.filter fun σ ↦ IsDistinctCycleTuple σ C).filter (fun σ ↦ ∀ x, dir (σ x) = !dir x) := by
        ext σ; simp [and_assoc]
      rw [← hfilt_eq]
      exact card_pairing_extending_flipping_disjoint_eq ⟨σ₀, hσ₀P, hσ₀C⟩ hdisj (by omega) hflipC
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hflipC]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hσC := (Finset.mem_filter.mp hσ).2
      rw [ite_eq_right_iff.mpr]
      intro hall
      exfalso
      apply hflipC
      intro s t
      have hp := hall ⟨(C s).1 t, (C s).2.2 t⟩
      rwa [(hσC.1 s).2.2 t] at hp
  rw [hdir_sum]
  -- Partition `DirSet_flip` by cycle edge orientations `b : ∀ s, Fin (s.1.val + 1) → Bool`
  let EdgeOrient := ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool
  let DirFlip := DirSet.filter fun dir ↦
    ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
      dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩
  let bOf (dir : NineHalfEdge (2 * m) → Bool) : EdgeOrient :=
    fun s t ↦ dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := bOf) (t := (Finset.univ : Finset EdgeOrient))
    fun _ _ ↦ Finset.mem_univ _]
  -- Evaluate the fiber sum for each cycle edge orientation `b : EdgeOrient`
  have hfib_b : ∀ b : EdgeOrient,
      (∑ dir ∈ DirFlip.filter (fun dir ↦ bOf dir = b),
        if #{x : NineHalfEdge (2 * m) | x ∉ H ∧ dir x = true} =
          9 * m - totalCycleLen K j then
          (9 * m - totalCycleLen K j)!
        else 0) =
      let I := ∑ s : CycleSlot K j, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}
      (9 * m - totalCycleLen K j)! * 7 ^ (totalCycleLen K j - 2 * I) *
        36 ^ (2 * m - totalCycleLen K j) *
        ∑ b_cnt ∈ Finset.range (I + 1),
          ∑ c_cnt ∈ Finset.range (I + 1),
            I.choose b_cnt * I.choose c_cnt * 21 ^ (b_cnt + c_cnt) *
              (2 * m - 2 * I).choose ((m + c_cnt) - (I + b_cnt)) :=
    fun b ↦ sum_validOrientationCount_edgeOrient_fiber ⟨σ₀, hσ₀P, hσ₀C⟩ hdisj hmV b
  rw [Finset.sum_congr rfl (fun b _ ↦ hfib_b b)]
  -- Group `b : EdgeOrient` by the sink-count tuple `i : CycleSlot K j → Fin (m + 1)`
  let sinkTuple (b : EdgeOrient) : CycleSlot K j → Fin (m + 1) :=
    fun s ↦ ⟨min #{t : Fin (s.1.val + 1) | isCycleSink (b s) t} m,
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := sinkTuple)
    (t := (Finset.univ : Finset (CycleSlot K j → Fin (m + 1))))
    fun _ _ ↦ Finset.mem_univ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib_i :
      #((Finset.univ : Finset EdgeOrient).filter fun b ↦ sinkTuple b = i) =
      ∏ s : CycleSlot K j, cycleOrientSinkCount (s.1.val + 1) (i s).val := by
    let FibI := (Finset.univ : Finset EdgeOrient).filter fun b ↦ sinkTuple b = i
    have hbij_i :
        Fintype.card FibI =
        Fintype.card (∀ s : CycleSlot K j,
          {bs : Fin (s.1.val + 1) → Bool //
            #{t : Fin (s.1.val + 1) | isCycleSink bs t} = (i s).val}) := by
      refine Fintype.card_congr
        { toFun := fun ⟨b, hb⟩ s ↦ ⟨b s, by
            have hbi := congrFun (Finset.mem_filter.mp hb).2 s
            have hle : #{t : Fin (s.1.val + 1) | isCycleSink (b s) t} ≤ m := by
              have h1 : #{t : Fin (s.1.val + 1) | isCycleSink (b s) t} ≤ s.1.val + 1 :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
              have h2 : s.1.val + 1 ≤ totalCycleLen K j := by
                rw [totalCycleLen_def]
                exact Finset.single_le_sum (f := fun s : CycleSlot K j ↦ s.1.val + 1)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
              omega
            have hval := congrArg Fin.val hbi
            simpa [sinkTuple, Nat.min_eq_left hle] using hval⟩
          invFun := fun f ↦ ⟨fun s ↦ (f s).1, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, funext fun s ↦ ?_⟩
            ext
            simp [sinkTuple, (f s).2, Nat.min_eq_left (Nat.le_of_lt_succ (i s).2)]⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, hbij_i, Fintype.card_pi]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Fintype.card_subtype]
    exact card_cycleEdgeOrient_with_sinks
  have hterm_b : ∀ b ∈ (Finset.univ : Finset EdgeOrient).filter (fun b ↦ sinkTuple b = i),
      (9 * m - totalCycleLen K j)! *
        7 ^ (totalCycleLen K j - 2 * ∑ s, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}) *
        36 ^ (2 * m - totalCycleLen K j) *
        (∑ b_cnt ∈ Finset.range ((∑ s, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}) + 1),
          ∑ c_cnt ∈ Finset.range ((∑ s, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}) + 1),
            (∑ s, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}).choose b_cnt *
              (∑ s, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}).choose c_cnt *
              21 ^ (b_cnt + c_cnt) *
              (2 * m - 2 * ∑ s, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}).choose
                ((m + c_cnt) -
                  ((∑ s, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}) + b_cnt))) =
      (9 * m - totalCycleLen K j)! *
        7 ^ (totalCycleLen K j - 2 * ∑ s, (i s).val) *
        36 ^ (2 * m - totalCycleLen K j) *
        (∑ b_cnt ∈ Finset.range ((∑ s, (i s).val) + 1),
          ∑ c_cnt ∈ Finset.range ((∑ s, (i s).val) + 1),
            (∑ s, (i s).val).choose b_cnt * (∑ s, (i s).val).choose c_cnt *
              21 ^ (b_cnt + c_cnt) *
              (2 * m - 2 * ∑ s, (i s).val).choose
                ((m + c_cnt) - ((∑ s, (i s).val) + b_cnt))) := by
    intro b hb
    have hsum_eq : (∑ s : CycleSlot K j, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}) =
        ∑ s : CycleSlot K j, (i s).val := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hbi := congrFun (Finset.mem_filter.mp hb).2 s
      have hle : #{t : Fin (s.1.val + 1) | isCycleSink (b s) t} ≤ m := by
        have h1 : #{t : Fin (s.1.val + 1) | isCycleSink (b s) t} ≤ s.1.val + 1 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        have h2 : s.1.val + 1 ≤ totalCycleLen K j := by
          rw [totalCycleLen_def]
          exact Finset.single_le_sum (f := fun s : CycleSlot K j ↦ s.1.val + 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
        omega
      have hval := congrArg Fin.val hbi
      simpa [sinkTuple, Nat.min_eq_left hle] using hval
    rw [hsum_eq]
  rw [Finset.sum_congr rfl hterm_b, Finset.sum_const, smul_eq_mul, hfib_i]
  ring

private lemma tendsto_overlapping_cycleTuple_err
    (K : ℕ) (j : Fin K → ℕ)
    [∀ m v, Fintype {C : CycleTuple (2 * m) K j //
      IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v}]
    [∀ m (C : CycleTuple (2 * m) K j), DecidablePred (fun σ ↦ IsDistinctCycleTuple σ C)]
    (M_st : ℕ) (C_st : ℝ) (hC_pos : 0 < C_st)
    (hM_st : ∀ b : ℕ, M_st ≤ b →
      (2 : ℝ) ^ (2 * b) / (((2 * b).choose b : ℝ) * Real.sqrt b) ≤ C_st) :
    Tendsto
      (fun m : ℕ ↦
        (∑ v ∈ Finset.range (totalCycleLen K j),
          ∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            ∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
              (fun σ ↦ IsDistinctCycleTuple σ C.1),
              (validOrientationCount (2 * m) σ : ℝ)) /
        ((∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r)) *
          (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ))))
      atTop (𝓝 0) := by
  let V_tot := totalCycleLen K j
  let scaleFac : ℝ := ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r)
  have hscale_pos : 0 < scaleFac := Finset.prod_pos fun r _ ↦ by positivity
  suffices hsum_v : ∀ S : Finset ℕ, (∀ v ∈ S, v < V_tot) →
      Tendsto
        (fun m : ℕ ↦ ∑ v ∈ S,
          (∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            ∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
              (fun σ ↦ IsDistinctCycleTuple σ C.1),
              (validOrientationCount (2 * m) σ : ℝ)) /
          (scaleFac * (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ))))
        atTop (𝓝 0) from
    (hsum_v (Finset.range V_tot) fun _ hv ↦ Finset.mem_range.mp hv).congr'
      (Eventually.of_forall fun m ↦ (Finset.sum_div _ _ _).symm)
  intro S hS
  induction S using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    simp only [Finset.sum_insert hv]
    have hv_lt : v < V_tot := hS v (Finset.mem_insert_self v s)
    have ih0 := ih fun u hu ↦ hS u (Finset.mem_insert_of_mem hu)
    rw [show (0 : ℝ) = 0 + 0 by norm_num]
    refine Tendsto.add ?_ ih0
    let C_v := C_st * (V_tot + 1 : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * (2 : ℝ) ^ v / scaleFac
    have hsqrt_atTop : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨⌈max b 0⌉₊ ^ 2 + 1, fun m hm ↦ ?_⟩
      have hb0 : b ≤ max b 0 := le_max_left b 0
      have hceil : max b 0 ≤ (⌈max b 0⌉₊ : ℝ) := Nat.le_ceil _
      have hsq_le : ((⌈max b 0⌉₊ : ℝ)) ^ 2 ≤ (m : ℝ) := by
        have : ⌈max b 0⌉₊ ^ 2 ≤ m := by omega
        exact_mod_cast this
      calc b ≤ (⌈max b 0⌉₊ : ℝ) := hb0.trans hceil
        _ = Real.sqrt (((⌈max b 0⌉₊ : ℝ)) ^ 2) :=
            (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq_le
    have h0_lim : Tendsto (fun m : ℕ ↦ C_v / Real.sqrt (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_lim ?_ ?_
    · filter_upwards with m
      positivity
    · filter_upwards [eventually_ge_atTop (max (V_tot + 1) (max M_st 1))] with m hm
      have hmV : V_tot + 1 ≤ m := (le_max_left _ _).trans hm
      have hm_st : M_st ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
      have hm1 : 1 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hst_bd : (2 : ℝ) ^ (2 * m) / (((2 * m).choose m : ℝ) * Real.sqrt (m : ℝ)) ≤ C_st :=
        hM_st m hm_st
      have h72_div_36 : (72 : ℝ) ^ (2 * m) / (36 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m) := by
        rw [← div_pow]; congr 1; norm_num
      have hterm_le : ∀ C : {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
          (∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
            (fun σ ↦ IsDistinctCycleTuple σ C.1),
            (validOrientationCount (2 * m) σ : ℝ)) /
          (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ)) ≤
          C_st * Real.sqrt (m : ℝ) / ((m : ℝ) ^ (v + 1)) := by
        intro C
        have he_ge : v + 1 ≤ #(tupleEdgePairs C.1) := by
          have := card_vertexSet_lt_card_edgePairs_of_overlapping C.2.1 C.2.2.1
          omega
        have he_le : #(tupleEdgePairs C.1) ≤ V_tot := card_tupleEdgePairs_le C.1
        have hsum_bd :
            (∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
              (fun σ ↦ IsDistinctCycleTuple σ C.1),
              (validOrientationCount (2 * m) σ : ℝ)) ≤
            (72 : ℝ) ^ (2 * m) * (((9 * m - #(tupleEdgePairs C.1))! : ℝ)) := by
          exact_mod_cast sum_validOrientationCount_extending_le C.2.1 (by omega)
        have hfac_ratio : ∀ e : ℕ, e ≤ V_tot →
            (((9 * m - e)! : ℝ)) * ((m : ℝ) ^ e) ≤ ((9 * m)! : ℝ) := by
          intro e heV
          induction e with
          | zero => simp
          | succ d ih =>
            have hdV : d ≤ V_tot := by omega
            have hstep : (9 * m - d)! = (9 * m - d) * (9 * m - (d + 1))! := by
              have hsub : 9 * m - d = (9 * m - (d + 1)) + 1 := by omega
              rw [hsub, Nat.factorial_succ]
            have hm_le_fac : (m : ℝ) ≤ ((9 * m - d : ℕ) : ℝ) := by
              have : m ≤ 9 * m - d := by omega
              exact_mod_cast this
            calc (((9 * m - (d + 1))! : ℝ)) * ((m : ℝ) ^ (d + 1))
                = (((9 * m - (d + 1))! : ℝ) * (m : ℝ)) * ((m : ℝ) ^ d) := by ring
              _ ≤ (((9 * m - (d + 1))! : ℝ) * ((9 * m - d : ℕ) : ℝ)) * ((m : ℝ) ^ d) := by
                  gcongr
              _ = (((9 * m - d)! : ℝ)) * ((m : ℝ) ^ d) := by
                  rw [hstep, Nat.cast_mul]; ring
              _ ≤ ((9 * m)! : ℝ) := ih hdV
        have h1 := hfac_ratio #(tupleEdgePairs C.1) he_le
        have hpow_le : (m : ℝ) ^ (v + 1) ≤ (m : ℝ) ^ #(tupleEdgePairs C.1) :=
          pow_le_pow_right₀ (by exact_mod_cast hm1) he_ge
        have h2 : (((9 * m - #(tupleEdgePairs C.1))! : ℝ)) * ((m : ℝ) ^ (v + 1)) ≤
            ((9 * m)! : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (((9 * m - #(tupleEdgePairs C.1))! : ℝ)) by positivity]
        have hch_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h2m_bd : (2 : ℝ) ^ (2 * m) / ((2 * m).choose m : ℝ) ≤ C_st * Real.sqrt (m : ℝ) := by
          rw [div_le_iff₀ hch_pos]
          rw [div_le_iff₀ (by positivity)] at hst_bd
          linarith
        calc (∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
                (fun σ ↦ IsDistinctCycleTuple σ C.1),
                (validOrientationCount (2 * m) σ : ℝ)) /
              (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ))
            ≤ ((72 : ℝ) ^ (2 * m) * (((9 * m - #(tupleEdgePairs C.1))! : ℝ))) /
              (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ)) := by
              gcongr
          _ = ((72 : ℝ) ^ (2 * m) / (36 : ℝ) ^ (2 * m)) / ((2 * m).choose m : ℝ) *
                ((((9 * m - #(tupleEdgePairs C.1))! : ℝ)) / ((9 * m)! : ℝ)) := by
              ring
          _ ≤ (C_st * Real.sqrt (m : ℝ)) * (1 / ((m : ℝ) ^ (v + 1))) := by
              rw [h72_div_36]
              refine mul_le_mul h2m_bd ?_ (by positivity) (by positivity)
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
              linarith
          _ = C_st * Real.sqrt (m : ℝ) / ((m : ℝ) ^ (v + 1)) := by ring
      have hcard_bd :
          (Fintype.card {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v} : ℝ) ≤
          (V_tot + 1 : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * (2 : ℝ) ^ v * (m : ℝ) ^ v := by
        have hnat := card_overlapping_cycleTuple_le (m := m) j v (by omega)
        have hcast :
            (Fintype.card {C : CycleTuple (2 * m) K j //
              IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v} : ℝ) ≤
            ((v + 1 : ℕ) : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * ((2 * m : ℕ) : ℝ) ^ v := by
          exact_mod_cast hnat
        have hv1 : ((v + 1 : ℕ) : ℝ) ^ V_tot ≤ (V_tot + 1 : ℝ) ^ V_tot := by
          gcongr
          exact_mod_cast (by omega : v + 1 ≤ V_tot + 1)
        have h2m : ((2 * m : ℕ) : ℝ) ^ v = (2 : ℝ) ^ v * (m : ℝ) ^ v := by
          push_cast; rw [mul_pow]
        rw [h2m] at hcast
        nlinarith [show (0 : ℝ) ≤ (81 : ℝ) ^ V_tot * ((2 : ℝ) ^ v * (m : ℝ) ^ v) by positivity]
      calc (∑ C : {C : CycleTuple (2 * m) K j //
                IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
                ∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
                  (fun σ ↦ IsDistinctCycleTuple σ C.1),
                  (validOrientationCount (2 * m) σ : ℝ)) /
            (scaleFac * (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ)))
          = (∑ C : {C : CycleTuple (2 * m) K j //
                IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
                ((∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
                    (fun σ ↦ IsDistinctCycleTuple σ C.1),
                    (validOrientationCount (2 * m) σ : ℝ)) /
                  (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ)))) /
              scaleFac := by
              rw [Finset.sum_div, Finset.sum_div]
              refine Finset.sum_congr rfl fun C _ ↦ ?_
              rw [div_div, mul_comm scaleFac]
        _ ≤ ((Fintype.card {C : CycleTuple (2 * m) K j //
              IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v} : ℝ) *
              (C_st * Real.sqrt (m : ℝ) / ((m : ℝ) ^ (v + 1)))) / scaleFac := by
              refine div_le_div_of_nonneg_right ?_ hscale_pos.le
              calc ∑ C : {C : CycleTuple (2 * m) K j //
                    IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
                    ((∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
                        (fun σ ↦ IsDistinctCycleTuple σ C.1),
                        (validOrientationCount (2 * m) σ : ℝ)) /
                      (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ)))
                  ≤ ∑ _ : {C : CycleTuple (2 * m) K j //
                    IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
                    (C_st * Real.sqrt (m : ℝ) / ((m : ℝ) ^ (v + 1))) :=
                    Finset.sum_le_sum fun C _ ↦ hterm_le C
                _ = (Fintype.card {C : CycleTuple (2 * m) K j //
                      IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧
                        #(tupleVertexSet C) = v} : ℝ) *
                    (C_st * Real.sqrt (m : ℝ) / ((m : ℝ) ^ (v + 1))) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (((V_tot + 1 : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * (2 : ℝ) ^ v * (m : ℝ) ^ v) *
              (C_st * Real.sqrt (m : ℝ) / ((m : ℝ) ^ (v + 1)))) / scaleFac := by
              gcongr
        _ = C_v / Real.sqrt (m : ℝ) := by
              dsimp only [C_v]
              have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
                Real.mul_self_sqrt hm_pos.le
              rw [pow_succ']
              nth_rewrite 3 [← hsq]
              field_simp [hscale_pos.ne', hm_pos.ne', hsqrt_pos.ne']

/-- **Tilted joint cycle factorial moments** (condition `(b)` of small subgraph conditioning,
Section 2, Equations `(674)`–`(719)` of `arXiv:2210.12103`):
$$\frac{\mathbb{E}_{\mathcal{P}_{2m, 9}}\!\left[Y(2m) \prod_{r=0}^{K-1}
  [X_{r+1}(2m)]_{j_r}\right]}{\mathbb{E}_{\mathcal{P}_{2m, 9}}[Y(2m)]}
  \xrightarrow[m \to \infty]{} \prod_{r=0}^{K-1} \mu_{r+1}^{j_r}.$$ -/
theorem tendsto_integral_validOrientationCount_mul_prod_descFactorial_div
    (K : ℕ) (j : Fin K → ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (∫ σ, (validOrientationCount (2 * m) σ : ℝ) *
          (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))
          ∂(nineConfigMeasure (2 * m))) /
        (∫ σ, (validOrientationCount (2 * m) σ : ℝ) ∂(nineConfigMeasure (2 * m))))
      atTop (𝓝 (∏ r : Fin K, (muCycle r.val) ^ (j r))) := by
  classical
  let V_tot := totalCycleLen K j
  let scaleFac : ℝ := ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r)
  have hscale_pos : 0 < scaleFac := Finset.prod_pos fun r _ ↦ by positivity
  -- Stirling upper bound `2 ^ (2 * m) / ((2 * m).choose m * Real.sqrt m) ≤ C_st`
  have hst := Stirling.factorial_isEquivalent_stirling
  have hst_nat : (fun k : ℕ ↦ (k ! : ℝ)) ~[atTop]
      (fun k : ℕ ↦ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) := by
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      hst.comp_tendsto tendsto_natCast_atTop_atTop
  have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩
  have hchoose_eq :
      Tendsto (fun m : ℕ ↦
        (2 : ℝ) ^ (2 * m) / (((2 * m).choose m : ℝ) * Real.sqrt m))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
    have h2m := hst_nat.comp_tendsto hmul2
    have hm2 := hst_nat.pow 2
    have hq := hm2.div h2m
    have hdenom_ne : ∀ᶠ m : ℕ in atTop,
        (((fun k : ℕ ↦ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 /
            ((fun k : ℕ ↦ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ∘
              fun m : ℕ ↦ 2 * m)) *
          (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / (Real.sqrt Real.pi * Real.sqrt m))) m ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply]
      positivity
    have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hdenom_ne).mp
      (hq.mul (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦
        (2 : ℝ) ^ (2 * m) / (Real.sqrt Real.pi * Real.sqrt m))))
    have hlim2 : Tendsto (fun m : ℕ ↦
        ((((fun k : ℕ ↦ (k ! : ℝ)) ^ 2 / ((fun k : ℕ ↦ (k ! : ℝ)) ∘ fun m : ℕ ↦ 2 * m)) *
            (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / (Real.sqrt Real.pi * Real.sqrt m))) /
          (((fun k : ℕ ↦ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 /
              ((fun k : ℕ ↦ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ∘
                fun m : ℕ ↦ 2 * m)) *
            (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / (Real.sqrt Real.pi * Real.sqrt m)))) m *
          Real.sqrt Real.pi) atTop (𝓝 (Real.sqrt Real.pi)) := by
      simpa using hlim.mul_const (Real.sqrt Real.pi)
    refine hlim2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hch_eq : ((2 * m).choose m : ℝ) * ((m ! : ℝ) ^ 2) = ((2 * m)! : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      have hsub : 2 * m - m = m := by omega
      rw [hsub, mul_assoc, ← sq] at hnat
      exact_mod_cast hnat
    have hch_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsq2m : Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) =
        2 * Real.sqrt Real.pi * Real.sqrt m := by
      push_cast
      rw [show 2 * Real.pi * (2 * (m : ℝ)) = 4 * Real.pi * m by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsqm : (Real.sqrt (2 * Real.pi * (m : ℝ))) ^ 2 = 2 * Real.pi * m :=
      Real.sq_sqrt (by positivity)
    have hpow2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
        (2 : ℝ) ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
      push_cast; rw [mul_div_assoc, mul_pow]
    have hpowm : (((m : ℝ) / Real.exp 1) ^ m) ^ 2 = ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
      rw [← pow_mul, mul_comm m 2]
    have hpow_ne : ((m : ℝ) / Real.exp 1) ^ (2 * m) ≠ 0 := by positivity
    have hsqrt_m_ne : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
    have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi_pos
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply]
    rw [← hch_eq, hsq2m, mul_pow, hsqm, hpow2m, hpowm]
    field_simp [hch_pos.ne', hsqrt_m_ne, hsqrt_pi_ne, hm_pos.ne', hpi_pos.ne', hpow_ne]
    rw [Real.sq_sqrt hpi_pos.le, Real.sq_sqrt hm_pos.le]
  obtain ⟨M_st, hM_st⟩ := eventually_atTop.mp
    (hchoose_eq.eventually (Iio_mem_nhds (lt_add_one (Real.sqrt Real.pi))))
  let C_st : ℝ := Real.sqrt Real.pi + 1
  -- Express the ratio as a quotient of sums over `SimpleGraph.pairingFinset`
  have hratio_eq : ∀ m : ℕ,
      (∫ σ, (validOrientationCount (2 * m) σ : ℝ) *
        (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))
        ∂(nineConfigMeasure (2 * m))) /
      (∫ σ, (validOrientationCount (2 * m) σ : ℝ) ∂(nineConfigMeasure (2 * m))) =
      ((∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
        ((validOrientationCount (2 * m) σ : ℝ) *
          ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
            ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ)))) /
      (scaleFac * (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ))) := by
    intro m
    have hprob : MeasureTheory.IsProbabilityMeasure (nineConfigMeasure (2 * m)) :=
      isProbabilityMeasure_nineConfigMeasure (even_two_mul m)
    rw [integral_fintype, integral_validOrientationCount_even]
    swap; · exact MeasureTheory.Integrable.of_finite
    have hsmul : ∀ σ : NinePairing (2 * m),
        (nineConfigMeasure (2 * m)).real {σ} •
          ((validOrientationCount (2 * m) σ : ℝ) *
            ∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ)) =
        if SimpleGraph.IsPairing σ then
          (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ)⁻¹ *
            ((validOrientationCount (2 * m) σ : ℝ) *
              ∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))
        else 0 := by
      intro σ
      rw [Measure.real_def, nineConfigMeasure_def,
        SimpleGraph.configPairingMeasure_eq_uniformPairingMeasure,
        SimpleGraph.uniformPairingMeasure_singleton, smul_eq_mul]
      split_ifs <;> simp
    simp_rw [hsmul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun σ : NinePairing (2 * m) ↦ SimpleGraph.IsPairing σ) =
        SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) := by
      ext σ; simp [SimpleGraph.mem_pairingFinset]
    rw [hfilt, ← Finset.mul_sum]
    have heven9 : Even (Fintype.card (NineHalfEdge (2 * m))) :=
      ⟨9 * m, by rw [card_nineHalfEdge]; ring⟩
    have hP_pos : (0 : ℝ) < (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (SimpleGraph.pairingFinset_nonempty_iff.mpr heven9))
    have hch_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hden_pos : (0 : ℝ) <
        ((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ) := by positivity
    have hcardP : (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) *
        ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m) = ((18 * m)! : ℝ) := by
      have hnat : #(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) * (9 * m)! * 2 ^ (9 * m) =
          (18 * m)! := by
        have hcard : Fintype.card (NineHalfEdge (2 * m)) = 2 * (9 * m) := by
          rw [card_nineHalfEdge]; ring
        rw [SimpleGraph.card_pairingFinset hcard, doubleFactorial_mul_factorial_mul_two_pow (9 * m)]
        congr 1; ring
      exact_mod_cast hnat
    have hch2 : ((2 * m).choose m : ℝ) * ((m ! : ℝ) ^ 2) = ((2 * m)! : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      have hsub : 2 * m - m = m := by omega
      rw [hsub, mul_assoc, ← sq] at hnat
      exact_mod_cast hnat
    have hterm : ∀ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
        (validOrientationCount (2 * m) σ : ℝ) *
          (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ)) =
        ((validOrientationCount (2 * m) σ : ℝ) *
          ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
            ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ)) / scaleFac := by
      intro σ _
      rw [Finset.prod_mul_distrib]
      dsimp only [scaleFac]
      field_simp [hscale_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    field_simp [hP_pos.ne', hden_pos.ne', hscale_pos.ne']
    calc (∑ x ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
            (validOrientationCount (2 * m) x : ℝ) *
              ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
                ((cycleCount (2 * m) (r.val + 1) x).descFactorial (j r) : ℝ)) *
          ((m ! : ℝ) ^ 2) * ((18 * m)! : ℝ) * ((2 * m).choose m : ℝ)
        = (∑ x ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
            (validOrientationCount (2 * m) x : ℝ) *
              ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
                ((cycleCount (2 * m) (r.val + 1) x).descFactorial (j r) : ℝ)) *
          (((2 * m).choose m : ℝ) * ((m ! : ℝ) ^ 2)) * ((18 * m)! : ℝ) := by ring
      _ = (∑ x ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
            (validOrientationCount (2 * m) x : ℝ) *
              ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
                ((cycleCount (2 * m) (r.val + 1) x).descFactorial (j r) : ℝ)) *
          ((2 * m)! : ℝ) *
          ((#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) *
            ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m)) := by rw [hch2, hcardP]
      _ = _ := by ring
  -- Double-count numerator over consistent cycle tuples `C` and split disjoint vs overlapping
  classical
  have hsplit_num : ∀ m : ℕ, V_tot ≤ m →
      (∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
        ((validOrientationCount (2 * m) σ : ℝ) *
          ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
            ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))) =
      ((Fintype.card {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} : ℝ) *
        (((9 * m - V_tot)! : ℝ) *
          ∑ i : CycleSlot K j → Fin (m + 1),
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
              (7 : ℝ) ^ (V_tot - 2 * ∑ s, (i s).val) *
              (36 : ℝ) ^ (2 * m - V_tot) *
              ∑ b ∈ Finset.range ((∑ s, (i s).val) + 1),
                ∑ c ∈ Finset.range ((∑ s, (i s).val) + 1),
                  ((∑ s, (i s).val).choose b : ℝ) * ((∑ s, (i s).val).choose c : ℝ) *
                    (21 : ℝ) ^ (b + c) *
                    ((2 * m - 2 * ∑ s, (i s).val).choose
                      ((m + c) - ((∑ s, (i s).val) + b)) : ℝ))) +
      ∑ v ∈ Finset.range V_tot,
        ∑ C : {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
          ∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
            (fun σ ↦ IsDistinctCycleTuple σ C.1),
            (validOrientationCount (2 * m) σ : ℝ) := by
    intro m hmV
    suffices hnat :
        (∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
          validOrientationCount (2 * m) σ *
            ∏ r : Fin K, (2 * (r.val + 1)) ^ (j r) *
              (cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r)) =
        (Fintype.card {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} *
          ((9 * m - V_tot)! *
            ∑ i : CycleSlot K j → Fin (m + 1),
              (∏ s : CycleSlot K j, cycleOrientSinkCount (s.1.val + 1) (i s).val) *
                7 ^ (V_tot - 2 * ∑ s, (i s).val) *
                36 ^ (2 * m - V_tot) *
                ∑ b ∈ Finset.range ((∑ s, (i s).val) + 1),
                  ∑ c ∈ Finset.range ((∑ s, (i s).val) + 1),
                    (∑ s, (i s).val).choose b * (∑ s, (i s).val).choose c *
                      21 ^ (b + c) *
                      (2 * m - 2 * ∑ s, (i s).val).choose
                        ((m + c) - ((∑ s, (i s).val) + b)))) +
        ∑ v ∈ Finset.range V_tot,
          ∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            ∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
              (fun σ ↦ IsDistinctCycleTuple σ C.1),
              validOrientationCount (2 * m) σ by
      exact_mod_cast hnat
    let P := SimpleGraph.pairingFinset (NineHalfEdge (2 * m))
    let Con := {C : CycleTuple (2 * m) K j // IsConsistentCycleTuple C}
    have h1 : ∀ σ ∈ P,
        validOrientationCount (2 * m) σ *
          (∏ r : Fin K, (2 * (r.val + 1)) ^ (j r) *
            (cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r)) =
        ∑ C : Con, if IsDistinctCycleTuple σ C.1 then validOrientationCount (2 * m) σ else 0 := by
      intro σ hσP
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
        ← card_distinctCycleTuple_eq j (SimpleGraph.mem_pairingFinset.mp hσP),
        ← Fintype.card_subtype]
      congr 1
      refine Fintype.card_congr
        { toFun := fun ⟨C, hC⟩ ↦ ⟨⟨C, ⟨σ, hσP, hC⟩⟩, hC⟩
          invFun := fun ⟨⟨C, _⟩, hC⟩ ↦ ⟨C, hC⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hfib_C : ∀ C : Con,
        (∑ σ ∈ P, if IsDistinctCycleTuple σ C.1 then validOrientationCount (2 * m) σ else 0) =
        ∑ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C.1), validOrientationCount (2 * m) σ := by
      intro C; rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl fun C _ ↦ hfib_C C,
      ← Fintype.sum_subtype_add_sum_subtype (fun C : Con ↦ IsDisjointCycleTuple C.1)]
    congr 1
    · have heq_sub :
          (∑ C : {C : Con // IsDisjointCycleTuple C.1},
            ∑ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C.1.1),
              validOrientationCount (2 * m) σ) =
          ∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C},
            ∑ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C.1),
              validOrientationCount (2 * m) σ := by
        refine Finset.sum_bij
          (fun C _ ↦ (⟨C.1.1, C.1.2, C.2⟩ :
            {C : CycleTuple (2 * m) K j // IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h ↦ by cases h; rfl)
          (fun C _ ↦ ⟨⟨⟨C.1, C.2.1⟩, C.2.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [heq_sub, Finset.sum_congr rfl fun C _ ↦
        sum_validOrientationCount_disjoint_cycleTuple C.2.1 C.2.2 hmV,
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
    · have heq_sub :
          (∑ C : {C : Con // ¬ IsDisjointCycleTuple C.1},
            ∑ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C.1.1),
              validOrientationCount (2 * m) σ) =
          ∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C},
            ∑ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C.1),
              validOrientationCount (2 * m) σ := by
        refine Finset.sum_bij
          (fun C _ ↦ (⟨C.1.1, C.1.2, C.2⟩ :
            {C : CycleTuple (2 * m) K j // IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h ↦ by cases h; rfl)
          (fun C _ ↦ ⟨⟨⟨C.1, C.2.1⟩, C.2.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [heq_sub]
      let Over := {C : CycleTuple (2 * m) K j //
        IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C}
      have hmaps : ∀ C ∈ (Finset.univ : Finset Over),
          #(tupleVertexSet C.1) ∈ Finset.range V_tot := by
        intro C _
        rw [Finset.mem_range]
        have hle := card_tupleVertexSet_le C.1
        have hne : #(tupleVertexSet C.1) ≠ V_tot := C.2.2
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      refine Finset.sum_bij (fun C hC ↦ (⟨C.1, C.2.1, C.2.2, (Finset.mem_filter.mp hC).2⟩ :
          {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
        (fun C _ ↦ ⟨⟨C.1, C.2.1, C.2.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2.2.2⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
  -- Main limit: disjoint cycle tuples give `∏_{r < K} μ_{r+1}^{j_r}`
  have hmain_lim : Tendsto
      (fun m : ℕ ↦
        ((Fintype.card {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} : ℝ) *
          (((9 * m - V_tot)! : ℝ) *
            ∑ i : CycleSlot K j → Fin (m + 1),
              (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
                (7 : ℝ) ^ (V_tot - 2 * ∑ s, (i s).val) *
                (36 : ℝ) ^ (2 * m - V_tot) *
                ∑ b ∈ Finset.range ((∑ s, (i s).val) + 1),
                  ∑ c ∈ Finset.range ((∑ s, (i s).val) + 1),
                    ((∑ s, (i s).val).choose b : ℝ) * ((∑ s, (i s).val).choose c : ℝ) *
                      (21 : ℝ) ^ (b + c) *
                      ((2 * m - 2 * ∑ s, (i s).val).choose
                        ((m + c) - ((∑ s, (i s).val) + b)) : ℝ))) /
        (scaleFac * (((2 * m).choose m : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ))))
      atTop (𝓝 (∏ r : Fin K, (muCycle r.val) ^ (j r))) := by
    let SinkIdx := ∀ s : CycleSlot K j, Fin ((s.1.val + 1) / 2 + 1)
    have hmu_prod :
        (∏ r : Fin K, (muCycle r.val) ^ (j r)) =
        ((4 / 9 : ℝ) ^ V_tot * (7 : ℝ) ^ V_tot / scaleFac) *
          ∑ i : SinkIdx,
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
              ((11 / 7 : ℝ) ^ (2 * ∑ s, (i s).val)) := by
      have hslot :
          (∏ r : Fin K, (muCycle r.val) ^ (j r)) =
          ∏ s : CycleSlot K j, muCycle s.1.val := by
        rw [Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp
      rw [hslot]
      simp_rw [← sum_cycleOrientSinkCount_eq_muCycle]
      simp only [Finset.prod_mul_distrib]
      have hprod_28 :
          (∏ s : CycleSlot K j, (28 / 9 : ℝ) ^ (s.1.val + 1)) =
          (4 / 9 : ℝ) ^ V_tot * (7 : ℝ) ^ V_tot := by
        rw [Finset.prod_pow_eq_pow_sum]
        dsimp only [V_tot]; rw [totalCycleLen_def]
        rw [← mul_pow]
        congr 1; norm_num
      have hprod_den :
          (∏ s : CycleSlot K j, 1 / (2 * ((s.1.val + 1 : ℕ) : ℝ))) = 1 / scaleFac := by
        dsimp only [scaleFac]
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Fintype.prod_sigma]
        congr 1
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp
      rw [hprod_28, hprod_den]
      have hsum_prod :
          (∑ i : SinkIdx,
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
              ((11 / 7 : ℝ) ^ (2 * ∑ s, (i s).val))) =
          ∏ s : CycleSlot K j, ∑ idx : Fin ((s.1.val + 1) / 2 + 1),
            (cycleOrientSinkCount (s.1.val + 1) idx.val : ℝ) *
              ((11 / 7 : ℝ) ^ (2 * idx.val)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      rw [hsum_prod]
      have hrange_eq : ∀ s : CycleSlot K j,
          (∑ idx : Fin ((s.1.val + 1) / 2 + 1),
            (cycleOrientSinkCount (s.1.val + 1) idx.val : ℝ) *
              ((11 / 7 : ℝ) ^ (2 * idx.val))) =
          ∑ idx ∈ Finset.range ((s.1.val + 1) / 2 + 1),
            (cycleOrientSinkCount (s.1.val + 1) idx : ℝ) *
              ((11 / 7 : ℝ) ^ (2 * idx)) := by
        intro s
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun idx hi ↦ ?_
        simp [Finset.mem_range.mp hi]
      simp_rw [hrange_eq]
      ring
    rw [hmu_prod]
    -- Factor out `(2 * m).descFactorial V_tot / (9 * m).descFactorial V_tot * 2 ^ V_tot`
    have hpref_lim : Tendsto
        (fun m : ℕ ↦
          ((Fintype.card {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} : ℝ) *
            (((9 * m - V_tot)! : ℝ) * (36 : ℝ) ^ (2 * m - V_tot))) /
          (scaleFac * ((36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ))))
        atTop (𝓝 ((4 / 9 : ℝ) ^ V_tot / scaleFac)) := by
      have hdf_lim : ∀ c : ℕ, (0 : ℝ) < c →
          Tendsto (fun m : ℕ ↦ (((c * m).descFactorial V_tot : ℝ) / (((c * m : ℕ) : ℝ) ^ V_tot)))
            atTop (𝓝 1) := by
        intro c hc
        have hprod_df : ∀ m : ℕ, ((c * m).descFactorial V_tot : ℝ) =
            ∏ t ∈ Finset.range V_tot, (((c * m : ℕ) : ℝ) - (t : ℝ)) := by
          suffices hgen : ∀ n m : ℕ, ((c * m).descFactorial n : ℝ) =
              ∏ t ∈ Finset.range n, (((c * m : ℕ) : ℝ) - (t : ℝ)) from fun m ↦ hgen V_tot m
          intro n
          induction n with
          | zero => intro m; simp
          | succ d ih =>
            intro m
            rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, Nat.cast_mul]
            by_cases hd : d ≤ c * m
            · rw [ih m, Nat.cast_sub hd]
            · have hlt : c * m < d := by omega
              rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_mul,
                Finset.prod_eq_zero (f := fun t : ℕ ↦ (((c * m : ℕ) : ℝ) - (t : ℝ)))
                  (Finset.mem_range.mpr hlt) (sub_self (((c * m : ℕ) : ℝ))), zero_mul]
        have hterm_lim : ∀ t ∈ Finset.range V_tot,
            Tendsto (fun m : ℕ ↦ (((c * m : ℕ) : ℝ) - (t : ℝ)) / ((c * m : ℕ) : ℝ))
              atTop (𝓝 1) := by
          intro t _
          have hc_nat : 1 ≤ c := by
            by_contra h0; push Not at h0; interval_cases c; simp at hc
          have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (t : ℝ) / ((c * m : ℕ) : ℝ)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (t : ℝ) / ((c * m : ℕ) : ℝ))
                atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub
                ((tendsto_const_nhds (x := (t : ℝ))).div_atTop
                  (tendsto_natCast_atTop_atTop.comp
                    (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by nlinarith⟩)))
            rwa [sub_zero] at h0
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm_ne : ((c * m : ℕ) : ℝ) ≠ 0 := by
            have : 1 ≤ c * m := by nlinarith
            positivity
          field_simp [hm_ne]
        have hp := tendsto_finset_prod_one (Finset.range V_tot) hterm_lim
        refine hp.congr fun m ↦ ?_
        rw [hprod_df, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      have hq := ((hdf_lim 2 (by norm_num)).div (hdf_lim 9 (by norm_num))
        (by norm_num : (1 : ℝ) ≠ 0)).mul_const ((4 / 9 : ℝ) ^ V_tot / scaleFac)
      rw [div_one, one_mul] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
      have hm2 : V_tot ≤ 2 * m := by omega
      rw [card_disjoint_cycleTuple_eq j hm2]
      push_cast
      have hdf_9m : ((9 * m).descFactorial V_tot : ℝ) * (((9 * m - V_tot)! : ℝ)) =
          ((9 * m)! : ℝ) := by
        have hnat : ∀ k ≤ 9 * m, (9 * m).descFactorial k * (9 * m - k)! = (9 * m)! := by
          intro k hk
          induction k with
          | zero => simp
          | succ d ih =>
            rw [Nat.descFactorial_succ, mul_comm (9 * m - d), mul_assoc]
            have hsub : 9 * m - d = (9 * m - (d + 1)) + 1 := by omega
            have hfac : (9 * m - d) * (9 * m - (d + 1))! = (9 * m - d)! := by
              rw [hsub, Nat.factorial_succ]
            rw [hfac]
            exact ih (by omega)
        exact_mod_cast hnat V_tot (by omega)
      have h36_eq : (36 : ℝ) ^ (2 * m) = (36 : ℝ) ^ (2 * m - V_tot) * (36 : ℝ) ^ V_tot := by
        rw [← pow_add, Nat.sub_add_cancel hm2]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2m_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
      have h9m_ne : (9 * (m : ℝ)) ≠ 0 := by positivity
      have hfac_ne : (((9 * m - V_tot)! : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdf9_ne : ((9 * m).descFactorial V_tot : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      have hpow1 :
          (9 * (m : ℝ)) ^ V_tot * (4 / 9 : ℝ) ^ V_tot =
          (2 * (m : ℝ)) ^ V_tot * (2 : ℝ) ^ V_tot := by
        rw [← mul_pow, ← mul_pow]
        congr 1; ring
      have hpow2 : (72 : ℝ) ^ V_tot = (2 : ℝ) ^ V_tot * (36 : ℝ) ^ V_tot := by
        rw [← mul_pow]; congr 1; norm_num
      have h36V_ne : (36 : ℝ) ^ V_tot ≠ 0 := by positivity
      have h36m_ne : (36 : ℝ) ^ (2 * m - V_tot) ≠ 0 := by positivity
      simp only [Pi.div_apply]
      rw [← hdf_9m, h36_eq]
      calc (((2 * m).descFactorial V_tot : ℝ) / (2 * (m : ℝ)) ^ V_tot /
              (((9 * m).descFactorial V_tot : ℝ) / (9 * (m : ℝ)) ^ V_tot)) *
            ((4 / 9 : ℝ) ^ V_tot / scaleFac)
          = (((2 * m).descFactorial V_tot : ℝ) *
              ((9 * (m : ℝ)) ^ V_tot * (4 / 9 : ℝ) ^ V_tot)) /
            ((2 * (m : ℝ)) ^ V_tot * ((9 * m).descFactorial V_tot : ℝ) * scaleFac) := by
              field_simp [h2m_ne, h9m_ne, hdf9_ne, hscale_pos.ne']
        _ = (((2 * m).descFactorial V_tot : ℝ) *
              ((2 * (m : ℝ)) ^ V_tot * (2 : ℝ) ^ V_tot)) /
            ((2 * (m : ℝ)) ^ V_tot * ((9 * m).descFactorial V_tot : ℝ) * scaleFac) := by
              rw [hpow1]
        _ = (((2 * m).descFactorial V_tot : ℝ) * ((2 : ℝ) ^ V_tot * (36 : ℝ) ^ V_tot) *
              (((9 * m - V_tot)! : ℝ) * (36 : ℝ) ^ (2 * m - V_tot))) /
            (scaleFac * ((36 : ℝ) ^ (2 * m - V_tot) * (36 : ℝ) ^ V_tot *
              (((9 * m).descFactorial V_tot : ℝ) * (((9 * m - V_tot)! : ℝ))))) := by
              field_simp [h2m_ne, hfac_ne, hdf9_ne, hscale_pos.ne', h36V_ne, h36m_ne]
        _ = _ := by
              rw [← hpow2]
    -- Second factor: sum over `i : SinkIdx` converges to `(7^V_tot) * ∑ i, (∏ a_i) * (11/7)^(2I)`
    have hsum_lim : Tendsto
        (fun m : ℕ ↦
          ∑ i : CycleSlot K j → Fin (m + 1),
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
              (7 : ℝ) ^ (V_tot - 2 * ∑ s, (i s).val) *
              (∑ b ∈ Finset.range ((∑ s, (i s).val) + 1),
                ∑ c ∈ Finset.range ((∑ s, (i s).val) + 1),
                  ((∑ s, (i s).val).choose b : ℝ) * ((∑ s, (i s).val).choose c : ℝ) *
                    (21 : ℝ) ^ (b + c) *
                    ((2 * m - 2 * ∑ s, (i s).val).choose
                      ((m + c) - ((∑ s, (i s).val) + b)) : ℝ)) /
              (((2 * m).choose m : ℝ)))
        atTop
        (𝓝 ((7 : ℝ) ^ V_tot *
          ∑ i : SinkIdx,
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
              ((11 / 7 : ℝ) ^ (2 * ∑ s, (i s).val)))) := by
      rw [Finset.mul_sum]
      have hterm_all : ∀ i : SinkIdx,
          Tendsto
            (fun m : ℕ ↦
              (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
                (7 : ℝ) ^ (V_tot - 2 * ∑ s, (i s).val) *
                (∑ b ∈ Finset.range ((∑ s, (i s).val) + 1),
                  ∑ c ∈ Finset.range ((∑ s, (i s).val) + 1),
                    ((∑ s, (i s).val).choose b : ℝ) * ((∑ s, (i s).val).choose c : ℝ) *
                      (21 : ℝ) ^ (b + c) *
                      ((2 * m - 2 * ∑ s, (i s).val).choose
                        ((m + c) - ((∑ s, (i s).val) + b)) : ℝ)) /
                (((2 * m).choose m : ℝ)))
            atTop
            (𝓝 ((7 : ℝ) ^ V_tot *
              ((∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
                ((11 / 7 : ℝ) ^ (2 * ∑ s, (i s).val))))) := by
        intro i
        let I := ∑ s : CycleSlot K j, (i s).val
        have h2I_le : 2 * I ≤ V_tot := by
          dsimp only [I, V_tot]; rw [totalCycleLen_def]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have := (i s).2
          omega
        have hterm_lim : Tendsto
            (fun m : ℕ ↦
              ∑ b ∈ Finset.range (I + 1),
                ∑ c ∈ Finset.range (I + 1),
                  (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                    (((2 * m - 2 * I).choose ((m + c) - (I + b)) : ℝ) /
                      (((2 * m).choose m : ℝ))))
            atTop
            (𝓝 (∑ b ∈ Finset.range (I + 1),
              ∑ c ∈ Finset.range (I + 1),
                (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                  ((1 / 2 : ℝ) ^ (2 * I)))) := by
          have hsum_bc : ∀ S : Finset ℕ,
              Tendsto
                (fun m : ℕ ↦ ∑ b ∈ S, ∑ c ∈ Finset.range (I + 1),
                  (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                    (((2 * m - 2 * I).choose ((m + c) - (I + b)) : ℝ) /
                      (((2 * m).choose m : ℝ))))
                atTop
                (𝓝 (∑ b ∈ S, ∑ c ∈ Finset.range (I + 1),
                  (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                    ((1 / 2 : ℝ) ^ (2 * I)))) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert b s hb ih =>
              simp only [Finset.sum_insert hb]
              refine Tendsto.add ?_ ih
              have hsum_c : ∀ T : Finset ℕ,
                  Tendsto
                    (fun m : ℕ ↦ ∑ c ∈ T,
                      (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                        (((2 * m - 2 * I).choose ((m + c) - (I + b)) : ℝ) /
                          (((2 * m).choose m : ℝ))))
                    atTop
                    (𝓝 (∑ c ∈ T,
                      (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                        ((1 / 2 : ℝ) ^ (2 * I)))) := by
                intro T
                induction T using Finset.induction_on with
                | empty => simp
                | insert c t hc ihc =>
                  simp only [Finset.sum_insert hc]
                  by_cases hbc : b ≤ I ∧ c ≤ I
                  · exact (tendsto_const_nhds.mul
                      (tendsto_central_choose_shift_div I b c hbc.1 hbc.2)).add ihc
                  · rcases not_and_or.mp hbc with hb' | hc'
                    · have h0 : (I.choose b : ℝ) = 0 :=
                        Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))
                      have hz1 : ∀ m : ℕ,
                          (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                            (((2 * m - 2 * I).choose ((m + c) - (I + b)) : ℝ) /
                              (((2 * m).choose m : ℝ))) = 0 := fun _ ↦ by
                        rw [h0]; ring
                      have hz2 :
                          (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                            ((1 / 2 : ℝ) ^ (2 * I)) = 0 := by
                        rw [h0]; ring
                      simp_rw [hz1, hz2, zero_add]
                      exact ihc
                    · have h0 : (I.choose c : ℝ) = 0 :=
                        Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))
                      have hz1 : ∀ m : ℕ,
                          (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                            (((2 * m - 2 * I).choose ((m + c) - (I + b)) : ℝ) /
                              (((2 * m).choose m : ℝ))) = 0 := fun _ ↦ by
                        rw [h0]; ring
                      have hz2 :
                          (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                            ((1 / 2 : ℝ) ^ (2 * I)) = 0 := by
                        rw [h0]; ring
                      simp_rw [hz1, hz2, zero_add]
                      exact ihc
              exact hsum_c (Finset.range (I + 1))
          exact hsum_bc (Finset.range (I + 1))
        have hbin_sum :
            (∑ b ∈ Finset.range (I + 1),
              ∑ c ∈ Finset.range (I + 1),
                (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                  ((1 / 2 : ℝ) ^ (2 * I))) =
            (11 : ℝ) ^ (2 * I) := by
          have h1 :
              (∑ b ∈ Finset.range (I + 1),
                ∑ c ∈ Finset.range (I + 1),
                  (I.choose b : ℝ) * (I.choose c : ℝ) * (21 : ℝ) ^ (b + c) *
                    ((1 / 2 : ℝ) ^ (2 * I))) =
              (∑ b ∈ Finset.range (I + 1), (21 : ℝ) ^ b * (1 : ℝ) ^ (I - b) * (I.choose b : ℝ)) *
              (∑ c ∈ Finset.range (I + 1), (21 : ℝ) ^ c * (1 : ℝ) ^ (I - c) * (I.choose c : ℝ)) *
              ((1 / 2 : ℝ) ^ (2 * I)) := by
            simp only [one_pow, mul_one, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            rw [pow_add]; ring
          rw [h1, ← add_pow]
          calc ((21 : ℝ) + 1) ^ I * ((21 : ℝ) + 1) ^ I * ((1 / 2 : ℝ) ^ (2 * I))
              = (22 : ℝ) ^ I * (22 : ℝ) ^ I * ((1 / 2 : ℝ) ^ (2 * I)) := by norm_num
            _ = (22 : ℝ) ^ (2 * I) * ((1 / 2 : ℝ) ^ (2 * I)) := by rw [← pow_add, ← two_mul]
            _ = (11 : ℝ) ^ (2 * I) := by rw [← mul_pow]; congr 1; norm_num
        rw [hbin_sum] at hterm_lim
        have hmul_lim := hterm_lim.const_mul
          ((∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
            (7 : ℝ) ^ (V_tot - 2 * I))
        have h7_pow :
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
              (7 : ℝ) ^ (V_tot - 2 * I) * (11 : ℝ) ^ (2 * I) =
            (7 : ℝ) ^ V_tot *
              ((∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
                ((11 / 7 : ℝ) ^ (2 * I))) := by
          have h7V : (7 : ℝ) ^ V_tot = (7 : ℝ) ^ (V_tot - 2 * I) * (7 : ℝ) ^ (2 * I) := by
            rw [← pow_add, Nat.sub_add_cancel h2I_le]
          rw [h7V, div_pow]
          have h7_ne : (7 : ℝ) ^ (2 * I) ≠ 0 := by positivity
          field_simp [h7_ne]
        rw [h7_pow] at hmul_lim
        refine hmul_lim.congr' ?_
        filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
        dsimp only [I]
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        rw [mul_div_assoc]
      have hsum_sink : ∀ S : Finset SinkIdx,
          Tendsto
            (fun m : ℕ ↦ ∑ i ∈ S,
              (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
                (7 : ℝ) ^ (V_tot - 2 * ∑ s, (i s).val) *
                (∑ b ∈ Finset.range ((∑ s, (i s).val) + 1),
                  ∑ c ∈ Finset.range ((∑ s, (i s).val) + 1),
                    ((∑ s, (i s).val).choose b : ℝ) * ((∑ s, (i s).val).choose c : ℝ) *
                      (21 : ℝ) ^ (b + c) *
                      ((2 * m - 2 * ∑ s, (i s).val).choose
                        ((m + c) - ((∑ s, (i s).val) + b)) : ℝ)) /
                (((2 * m).choose m : ℝ)))
            atTop
            (𝓝 (∑ i ∈ S, (7 : ℝ) ^ V_tot *
              ((∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
                ((11 / 7 : ℝ) ^ (2 * ∑ s, (i s).val))))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact (hterm_all i).add ih
      refine (hsum_sink Finset.univ).congr' ?_
      filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
      -- Restrict `CycleSlot K j → Fin (m + 1)` to `SinkIdx`
      have hsum_restrict :
          (∑ idx : CycleSlot K j → Fin (m + 1),
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (idx s).val : ℝ)) *
              (7 : ℝ) ^ (V_tot - 2 * ∑ s, (idx s).val) *
              (∑ b ∈ Finset.range ((∑ s, (idx s).val) + 1),
                ∑ c ∈ Finset.range ((∑ s, (idx s).val) + 1),
                  ((∑ s, (idx s).val).choose b : ℝ) * ((∑ s, (idx s).val).choose c : ℝ) *
                    (21 : ℝ) ^ (b + c) *
                    ((2 * m - 2 * ∑ s, (idx s).val).choose
                      ((m + c) - ((∑ s, (idx s).val) + b)) : ℝ))) =
          ∑ idx : SinkIdx,
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (idx s).val : ℝ)) *
              (7 : ℝ) ^ (V_tot - 2 * ∑ s, (idx s).val) *
              (∑ b ∈ Finset.range ((∑ s, (idx s).val) + 1),
                ∑ c ∈ Finset.range ((∑ s, (idx s).val) + 1),
                  ((∑ s, (idx s).val).choose b : ℝ) * ((∑ s, (idx s).val).choose c : ℝ) *
                    (21 : ℝ) ^ (b + c) *
                    ((2 * m - 2 * ∑ s, (idx s).val).choose
                      ((m + c) - ((∑ s, (idx s).val) + b)) : ℝ)) := by
        let emb : SinkIdx → (CycleSlot K j → Fin (m + 1)) := fun idx s ↦
          ⟨(idx s).val, by
            have h1 := (idx s).2
            have h2 : s.1.val + 1 ≤ V_tot := by
              change s.1.val + 1 ≤ ∑ t : CycleSlot K j, (t.1.val + 1)
              exact Finset.single_le_sum (f := fun t : CycleSlot K j ↦ t.1.val + 1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
            omega⟩
        have hemb_inj : Function.Injective emb := by
          intro a b hab
          funext s
          have hs : (emb a s).val = (emb b s).val := congr_arg Fin.val (congr_fun hab s)
          exact Fin.ext hs
        symm
        calc (∑ idx : SinkIdx,
                (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (idx s).val : ℝ)) *
                  (7 : ℝ) ^ (V_tot - 2 * ∑ s, (idx s).val) *
                  (∑ b ∈ Finset.range ((∑ s, (idx s).val) + 1),
                    ∑ c ∈ Finset.range ((∑ s, (idx s).val) + 1),
                      ((∑ s, (idx s).val).choose b : ℝ) * ((∑ s, (idx s).val).choose c : ℝ) *
                        (21 : ℝ) ^ (b + c) *
                        ((2 * m - 2 * ∑ s, (idx s).val).choose
                          ((m + c) - ((∑ s, (idx s).val) + b)) : ℝ)))
            = ∑ idx ∈ Finset.univ.image emb,
                (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (idx s).val : ℝ)) *
                  (7 : ℝ) ^ (V_tot - 2 * ∑ s, (idx s).val) *
                  (∑ b ∈ Finset.range ((∑ s, (idx s).val) + 1),
                    ∑ c ∈ Finset.range ((∑ s, (idx s).val) + 1),
                      ((∑ s, (idx s).val).choose b : ℝ) * ((∑ s, (idx s).val).choose c : ℝ) *
                        (21 : ℝ) ^ (b + c) *
                        ((2 * m - 2 * ∑ s, (idx s).val).choose
                          ((m + c) - ((∑ s, (idx s).val) + b)) : ℝ)) := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
          _ = ∑ idx : CycleSlot K j → Fin (m + 1),
                (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (idx s).val : ℝ)) *
                  (7 : ℝ) ^ (V_tot - 2 * ∑ s, (idx s).val) *
                  (∑ b ∈ Finset.range ((∑ s, (idx s).val) + 1),
                    ∑ c ∈ Finset.range ((∑ s, (idx s).val) + 1),
                      ((∑ s, (idx s).val).choose b : ℝ) * ((∑ s, (idx s).val).choose c : ℝ) *
                        (21 : ℝ) ^ (b + c) *
                        ((2 * m - 2 * ∑ s, (idx s).val).choose
                          ((m + c) - ((∑ s, (idx s).val) + b)) : ℝ)) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
              have hex : ∃ s : CycleSlot K j, (s.1.val + 1) / 2 < (idx s).val := by
                by_contra hall
                push Not at hall
                apply hnot
                refine Finset.mem_image.mpr ⟨fun s ↦ ⟨(idx s).val, Nat.lt_succ_of_le (hall s)⟩,
                  Finset.mem_univ _, ?_⟩
                funext s
                rfl
              obtain ⟨s₀, hs₀⟩ := hex
              have hch0 : (s₀.1.val + 1).choose (2 * (idx s₀).val) = 0 :=
                Nat.choose_eq_zero_of_lt (by omega)
              have hs0_zero :
                  (cycleOrientSinkCount (s₀.1.val + 1) (idx s₀).val : ℝ) = 0 := by
                simp [cycleOrientSinkCount_def, hch0]
              have hprod0 :
                  (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (idx s).val : ℝ)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ s₀) hs0_zero
              rw [hprod0, zero_mul, zero_mul]
      rw [← Finset.sum_div, ← Finset.sum_div, hsum_restrict]
    have hprod_lim := hpref_lim.mul hsum_lim
    rw [show (4 / 9 : ℝ) ^ V_tot / scaleFac *
        ((7 : ℝ) ^ V_tot *
          ∑ i : SinkIdx,
            (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
              ((11 / 7 : ℝ) ^ (2 * ∑ s, (i s).val))) =
      ((4 / 9 : ℝ) ^ V_tot * (7 : ℝ) ^ V_tot / scaleFac) *
        ∑ i : SinkIdx,
          (∏ s : CycleSlot K j, (cycleOrientSinkCount (s.1.val + 1) (i s).val : ℝ)) *
            ((11 / 7 : ℝ) ^ (2 * ∑ s, (i s).val)) by ring] at hprod_lim
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
    rw [← Finset.sum_div, div_mul_div_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun idx _ ↦ ?_
      ring
    · ring
  have herr_lim := tendsto_overlapping_cycleTuple_err K j M_st C_st (by positivity)
    fun b hb ↦ le_of_lt (hM_st b hb)
  have htot_lim := hmain_lim.add herr_lim
  rw [add_zero] at htot_lim
  refine htot_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
  rw [hratio_eq m, hsplit_num m (by omega), add_div]

end Papers.arxiv_2210_12103
