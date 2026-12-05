module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import Papers.arxiv_2208_06847.SubsetConvDP
public import Papers.arxiv_2208_06847.SubsetConvPolyTime
public import CslibFrontier.Computability.Complexity.FineGrained
import Papers.arxiv_2208_06847.StreamingButterfly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 4: Exact `2 ^ n · poly(m, n)` Multi-Tape TM Algorithm for Facility Location Clustering

Certifies the multi-tape Turing-machine running time of `tmFacilityDecide` from `SubsetConvDP.lean`
and proves **Theorem 4 (`thm:`, `main.tex:1098-1101`)** of `arXiv:2208.06847`:

* `kMedianFacility_decidableInTimeO`: `KMedianFacility` is decidable on multi-tape Turing machines
  in time `O(2 ^ n · (|enc x| + n · maxMatDist x.dist + 1) ^ e)`.
* `kMedianFacility_polyDist_decidableInExpTime`,
  `metricKMedianFacility_polyDist_decidableInExpTime`, and
  `metricKMeansFacility_polyDist_decidableInExpTime`: for any polynomial distance bound
  `maxMatDist x.dist ≤ C · (n + m + 1) ^ d`, `$k$-median Facility Location` (general and metric)
  and `$k$-means Facility Location` (metric) are decidable in `DecidableInExpTime` at rate `δ = 1`,
  i.e., `2 ^ n · poly(m, n)`.
* `witness_facility_subsetConv_nondegenerate`: concrete non-degenerate 3-client, 2-facility metric
  instance certifying both `tmFacilityDecide` and `reconstructFacilityClustering`.

## Main results

* `Papers.arxiv_2208_06847.computableInO_tmFacilityDecide`
* `Papers.arxiv_2208_06847.kMedianFacility_decidableInTimeO`
* `Papers.arxiv_2208_06847.kMedianFacility_polyDist_decidableInExpTime`
* `Papers.arxiv_2208_06847.metricKMedianFacility_polyDist_decidableInExpTime`
* `Papers.arxiv_2208_06847.metricKMeansFacility_polyDist_decidableInExpTime`
* `Papers.arxiv_2208_06847.witness_facility_subsetConv_nondegenerate`

## References

* F. V. Fomin, P. A. Golovach, T. Inamdar, N. Purohit, S. Saurabh, *Exact Exponential Algorithms
  for Clustering Problems*, arXiv:2208.06847, Section 6 (Theorem 4).
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem mem_of_minNatList_eq_some {l : List ℕ} {v : ℕ} (hv : minNatList l = some v) :
    v ∈ l := by
  have haux : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs := by
    intro xs; induction xs with
    | nil => intro _; exact Or.inl rfl
    | cons b xs ih =>
      intro acc; simp only [List.foldl_cons]
      rcases ih (min acc b) with h | h
      · rw [h]; rcases min_cases acc b with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · rw [hm]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
  cases l with
  | nil => rw [minNatList_nil] at hv; cases hv
  | cons a rest =>
    rw [minNatList_cons, Option.some.injEq] at hv
    rcases haux rest a with h | h
    · rw [← hv, h]; exact List.mem_cons_self
    · rw [← hv]; exact List.mem_cons_of_mem _ h

private theorem dp_stage_invariant (x : KMedianFacilityInstance) (r : ℕ) :
    let n := boundedNatToUnary x.dist.length x.numClients
    let m := x.dist.length - n
    let M := n * maxMatDist x.dist
    let st := convStage^[r] ((n, M), buildCost1Table x.dist n m)
    st.1 = (n, M) ∧ st.2.length ≤ 2 ^ n ∧
    ∀ c ∈ st.2, c.1 ≤ n ∧ (∀ v, c.2.1 = some v → v ≤ M) ∧ (∀ v, c.2.2 = some v → v ≤ M) := by
  set n := boundedNatToUnary x.dist.length x.numClients
  set m := x.dist.length - n
  set M := n * maxMatDist x.dist
  induction r with
  | zero =>
    refine ⟨rfl, by rw [Function.iterate_zero_apply, buildCost1Table_eq, length_tabulateLSB],
      fun c hc ↦ ?_⟩
    rw [Function.iterate_zero_apply, buildCost1Table_eq] at hc
    obtain ⟨bs, _, rfl⟩ := mem_tabulateLSB n _ hc
    have hcard : (setOfBits n bs).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hmin_le : ∀ v, minNatList ((List.range m).map fun f ↦
        ∑ u ∈ setOfBits n bs, matDist x.dist u.1 (n + f)) = some v → v ≤ M := by
      intro v hv
      have hv_mem := mem_of_minNatList_eq_some hv
      simp only [List.mem_map, List.mem_range] at hv_mem
      obtain ⟨f, _, rfl⟩ := hv_mem
      calc ∑ u ∈ setOfBits n bs, matDist x.dist u.1 (n + f)
          ≤ ∑ _u ∈ setOfBits n bs, maxMatDist x.dist :=
            Finset.sum_le_sum fun u _ ↦ matDist_le_maxMatDist x.dist u.1 (n + f)
        _ = (setOfBits n bs).card * maxMatDist x.dist := by simp
        _ ≤ n * maxMatDist x.dist := Nat.mul_le_mul_right _ hcard
    exact ⟨hcard, hmin_le, hmin_le⟩
  | succ r ih =>
    dsimp only at ih ⊢
    obtain ⟨h1, hlen, hmem⟩ := ih
    rw [Function.iterate_succ_apply']
    rw [convStage_fst, convStage_snd, h1]
    have hlen_z : ∀ k, ((passStep zetaCombine)^[k]
        ((convStage^[r] ((n, M), buildCost1Table x.dist n m)).2.map
          fun c ↦ embedCell ((n, M), c))).length ≤ 2 ^ n := by
      intro k; induction k with
      | zero => simp only [Function.iterate_zero_apply, List.length_map]; exact hlen
      | succ k ihk =>
        rw [Function.iterate_succ_apply']; exact (length_passStep_le _ _).trans ihk
    have hlen_m : ∀ k, ((passStep mobiusCombine)^[k]
        (((passStep zetaCombine)^[n]
          ((convStage^[r] ((n, M), buildCost1Table x.dist n m)).2.map
            fun c ↦ embedCell ((n, M), c))).map fun c ↦ mulCell ((n, M), c))).length ≤ 2 ^ n := by
      intro k; induction k with
      | zero => simp only [Function.iterate_zero_apply, List.length_map]; exact hlen_z n
      | succ k ihk =>
        rw [Function.iterate_succ_apply']; exact (length_passStep_le _ _).trans ihk
    have hmeta_z : ∀ k, ∀ z ∈ (passStep zetaCombine)^[k]
        ((convStage^[r] ((n, M), buildCost1Table x.dist n m)).2.map
          fun c ↦ embedCell ((n, M), c)),
        z.1.1 ≤ n ∧ ∀ v, z.1.2 = some v → v ≤ M := by
      intro k; induction k with
      | zero =>
        intro z hz; simp only [Function.iterate_zero_apply, List.mem_map] at hz
        obtain ⟨c, hc, rfl⟩ := hz; exact ⟨(hmem c hc).1, (hmem c hc).2.2⟩
      | succ k ihk =>
        intro z hz; rw [Function.iterate_succ_apply'] at hz
        rcases mem_passStep zetaCombine _ hz with h | ⟨_, _, b, hb, rfl⟩
        · exact ihk z h
        · exact ihk b hb
    have hmeta_m : ∀ k, ∀ z ∈ (passStep mobiusCombine)^[k]
        (((passStep zetaCombine)^[n]
          ((convStage^[r] ((n, M), buildCost1Table x.dist n m)).2.map
            fun c ↦ embedCell ((n, M), c))).map fun c ↦ mulCell ((n, M), c)),
        z.1.1 ≤ n ∧ ∀ v, z.1.2 = some v → v ≤ M := by
      intro k; induction k with
      | zero =>
        intro z hz; simp only [Function.iterate_zero_apply, List.mem_map] at hz
        obtain ⟨c, hc, rfl⟩ := hz; exact hmeta_z n c hc
      | succ k ihk =>
        intro z hz; rw [Function.iterate_succ_apply'] at hz
        rcases mem_passStep mobiusCombine _ hz with h | ⟨_, _, b, hb, rfl⟩
        · exact ihk z h
        · exact ihk b hb
    refine ⟨rfl, by simp only [List.length_map]; exact hlen_m n, fun c hc ↦ ?_⟩
    simp only [List.mem_map] at hc
    obtain ⟨mc, hmc, rfl⟩ := hc
    obtain ⟨hpop, hg⟩ := hmeta_m n mc hmc
    refine ⟨hpop, fun v hv ↦ ?_, hg⟩
    have hmem_v := List.mem_of_find?_eq_some hv
    have := List.mem_range.mp hmem_v; omega

/-- **Multi-tape Turing-machine complexity of `tmFacilityDecide`**: runs in time and space
`O(2 ^ x.numClients · (|encKMedianFacility x| + x.numClients · maxMatDist x.dist + 1) ^ e)`. -/
theorem computableInO_tmFacilityDecide :
    ∃ e : ℕ, ComputableInO tmFacilityDecide encKMedianFacility encBool
      (fun x ↦ 2 ^ x.numClients *
        ((encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1) ^ e)
      (fun x ↦ 2 ^ x.numClients *
        ((encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1) ^ e) := by
  let encNM := encPair encUnary encUnary
  let encDPSt := encPair encNM (encList encDPCell)
  have hdist_p : ComputableInPolyTime KMedianFacilityInstance.dist encKMedianFacility
      (encList (encList encNat)) := encKMedianFacility_dist_polyTime id'
  have hn_bin_p : ComputableInPolyTime KMedianFacilityInstance.numClients encKMedianFacility
      encNat := encKMedianFacility_numClients_polyTime id'
  have hm_bin_p : ComputableInPolyTime KMedianFacilityInstance.numFacilities encKMedianFacility
      encNat := encKMedianFacility_numFacilities_polyTime id'
  have hk_bin_p : ComputableInPolyTime KMedianFacilityInstance.k encKMedianFacility encNat :=
    encKMedianFacility_k_polyTime id'
  have hb_bin_p : ComputableInPolyTime KMedianFacilityInstance.bound encKMedianFacility encNat :=
    encKMedianFacility_bound_polyTime id'
  have hdlen_p : ComputableInPolyTime (fun x : KMedianFacilityInstance ↦ x.dist.length)
      encKMedianFacility encUnary := (length_list _).comp hdist_p
  have hnU_p : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦ boundedNatToUnary x.dist.length x.numClients)
      encKMedianFacility encUnary :=
    computableInPolyTime_boundedNatToUnary.comp (hdlen_p.prod hn_bin_p)
  have hmU_p : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦
        x.dist.length - boundedNatToUnary x.dist.length x.numClients)
      encKMedianFacility encUnary := unary_sub' hdlen_p hnU_p
  have hk'_p : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦
        boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1)
      encKMedianFacility encNat :=
    unary_to_binary.comp (ComputableInDegree.unary_pred.computableInPolyTime.comp
      (computableInPolyTime_boundedNatToUnary.comp (hnU_p.prod hk_bin_p)))
  have hM_bin_p : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦
        boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist)
      encKMedianFacility encNat :=
    binary_mul' (unary_to_binary.comp hnU_p) (computableInPolyTime_maxMatDist.comp hdist_p)
  have hvalid_p : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦
        decide (x.dist.length = x.numClients + x.numFacilities) && decide (1 ≤ x.k))
      encKMedianFacility encBool :=
    bool_and.comp (((ComputableInDegree.eq encNat).computableInPolyTime.comp
      ((unary_to_binary.comp hdlen_p).prod (binary_add' hn_bin_p hm_bin_p))).prod
      (binary_le.comp ((const 1).prod hk_bin_p)))
  have hn0_p : ComputableInPolyTime (fun x : KMedianFacilityInstance ↦ decide (x.numClients = 0))
      encKMedianFacility encBool :=
    (ComputableInDegree.eq encNat).computableInPolyTime.comp (hn_bin_p.prod (const 0))
  have hm0_p : ComputableInPolyTime (fun x : KMedianFacilityInstance ↦ decide (x.numFacilities = 0))
      encKMedianFacility encBool :=
    (ComputableInDegree.eq encNat).computableInPolyTime.comp (hm_bin_p.prod (const 0))
  obtain ⟨TMb, SMb, hTMb, hSMb, hM_bin_inO⟩ := hM_bin_p.exists_computableInO
  have hMU_inO := computableInO_natToUnary_cube.comp hM_bin_inO
  obtain ⟨e1, htab1_raw⟩ := computableInO_buildCost1Table
  obtain ⟨Tp1, Sp1, hTp1, hSp1, hp1_inO⟩ := (hdist_p.prod (hnU_p.prod hmU_p)).exists_computableInO
  have htab1_inO := htab1_raw.comp hp1_inO
  obtain ⟨TnU, SnU, hTnU, hSnU, hnU_inO⟩ := hnU_p.exists_computableInO
  have hinit_st := (hnU_inO.prod hMU_inO).prod htab1_inO
  obtain ⟨ec, hconv⟩ := computableInO_convStage
  obtain ⟨Tk, Sk, hTk, hSk, hk'_inO⟩ := hk'_p.exists_computableInO
  let W (x : KMedianFacilityInstance) : ℕ :=
    (encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1
  have hbasic : ∀ x : KMedianFacilityInstance,
      let n := boundedNatToUnary x.dist.length x.numClients
      let m := x.dist.length - n
      let M := n * maxMatDist x.dist
      n ≤ x.numClients ∧ n ≤ (encKMedianFacility x).length ∧
      m ≤ (encKMedianFacility x).length ∧ M ≤ x.numClients * maxMatDist x.dist ∧
      (encList (encList encNat) x.dist).length ≤ (encKMedianFacility x).length ∧
      (encNat x.bound).length ≤ (encKMedianFacility x).length := by
    intro x
    have hdist_le : (encList (encList encNat) x.dist).length ≤ (encKMedianFacility x).length := by
      enc_len [encKMedianFacility_apply]
    have hb_le : (encNat x.bound).length ≤ (encKMedianFacility x).length := by
      enc_len [encKMedianFacility_apply]
    have hlen_le : x.dist.length ≤ (encKMedianFacility x).length :=
      (length_le_length_encList _ _).trans hdist_le
    have hn_eq : boundedNatToUnary x.dist.length x.numClients = min x.dist.length x.numClients :=
      boundedNatToUnary_eq_min _ _
    refine ⟨hn_eq ▸ min_le_right _ _, (hn_eq ▸ min_le_left _ _).trans hlen_le, by omega,
      Nat.mul_le_mul_right _ (hn_eq ▸ min_le_right _ _), hdist_le, hb_le⟩
  have hcell_le : ∀ (x : KMedianFacilityInstance) (r : ℕ),
      ∀ c ∈ (convStage^[r] ((boundedNatToUnary x.dist.length x.numClients,
        boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist),
        buildCost1Table x.dist (boundedNatToUnary x.dist.length x.numClients)
          (x.dist.length - boundedNatToUnary x.dist.length x.numClients))).2,
        (encDPCell c).length ≤ 10 * W x := by
    intro x r c hc
    obtain ⟨hpop, hf, hg⟩ := (dp_stage_invariant x r).2.2 c hc
    obtain ⟨_, hn_le, _, hM_le, _, _⟩ := hbasic x
    have hopt_le : ∀ o : Option ℕ, (∀ v, o = some v → v ≤ boundedNatToUnary x.dist.length
        x.numClients * maxMatDist x.dist) → (encOption encNat o).length ≤ W x := by
      intro o ho
      cases o with
      | none => simp [W]
      | some v =>
        simp only [encOption_some, List.length_cons, encNat_apply, Nat.size_eq_bits_len]
        have h1 : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
        have h2 := ho v rfl
        simp only [W]; omega
    rw [length_encDPCell]
    have h1 := hopt_le c.2.1 hf; have h2 := hopt_le c.2.2 hg
    simp only [W] at h1 h2 ⊢; omega
  let e_st := max ec 2 + 2
  let B_st (x : KMedianFacilityInstance) : ℕ :=
    64 * 16 ^ e_st * (2 ^ x.numClients * (W x) ^ e_st)
  have hst_bound : ∀ x r,
      let st := convStage^[r] ((boundedNatToUnary x.dist.length x.numClients,
        boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist),
        buildCost1Table x.dist (boundedNatToUnary x.dist.length x.numClients)
          (x.dist.length - boundedNatToUnary x.dist.length x.numClients))
      ((encList encDPCell st.2).length + (st.2.length + 1) *
        (st.1.1 + st.1.2 + listMax (fun c ↦ (encDPCell c).length) st.2 + 1) ^ ec) ≤ B_st x ∧
      (encDPSt st).length ≤ B_st x := by
    intro x r
    obtain ⟨hn_x, hn_le, _, hM_le, _, _⟩ := hbasic x
    obtain ⟨h1, hlen, _⟩ := dp_stage_invariant x r
    set st := convStage^[r] ((boundedNatToUnary x.dist.length x.numClients,
      boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist),
      buildCost1Table x.dist (boundedNatToUnary x.dist.length x.numClients)
        (x.dist.length - boundedNatToUnary x.dist.length x.numClients))
    have h2n : 2 ^ boundedNatToUnary x.dist.length x.numClients ≤ 2 ^ x.numClients :=
      Nat.pow_le_pow_right (by decide) hn_x
    have hW1 : 1 ≤ W x := by simp [W]
    have h2pos : 1 ≤ 2 ^ x.numClients := Nat.one_le_two_pow
    have hW_e : W x ≤ (W x) ^ e_st := Nat.le_self_pow (by dsimp [e_st]; omega) (W x)
    have h16_pos : 1 ≤ 16 ^ e_st := Nat.one_le_pow _ _ (by decide)
    set Q := 16 ^ e_st * (2 ^ x.numClients * (W x) ^ e_st)
    have hW_Q : W x ≤ Q := hW_e.trans ((Nat.le_mul_of_pos_left _ h2pos).trans
      (Nat.le_mul_of_pos_left _ h16_pos))
    have h2W_Q : 2 ^ x.numClients * W x ≤ Q :=
      (Nat.mul_le_mul_left _ hW_e).trans (Nat.le_mul_of_pos_left _ h16_pos)
    have hlm : listMax (fun c ↦ (encDPCell c).length) st.2 ≤ 10 * W x := listMax_le (hcell_le x r)
    have henc2 : (encList encDPCell st.2).length ≤ 21 * Q := by
      have hl := length_encList_le_of_forall encDPCell st.2 (10 * W x) (hcell_le x r)
      calc (encList encDPCell st.2).length ≤ st.2.length * (2 * (10 * W x) + 1) := hl
        _ ≤ 2 ^ x.numClients * (21 * W x) := Nat.mul_le_mul (hlen.trans h2n) (by omega)
        _ = 21 * (2 ^ x.numClients * W x) := by ring
        _ ≤ 21 * Q := Nat.mul_le_mul_left 21 h2W_Q
    have hpow_ec : (st.1.1 + st.1.2 + listMax (fun c ↦ (encDPCell c).length) st.2 + 1) ^ ec ≤
        16 ^ e_st * (W x) ^ e_st := by
      have hb : st.1.1 + st.1.2 + listMax (fun c ↦ (encDPCell c).length) st.2 + 1 ≤ 16 * W x := by
        rw [h1]; simp only [W] at hlm ⊢; omega
      exact (Nat.pow_le_pow_left hb ec).trans (by
        rw [mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp [e_st]; omega))
          (Nat.pow_le_pow_right hW1 (by dsimp [e_st]; omega)))
    have hterm2 : (st.2.length + 1) *
        (st.1.1 + st.1.2 + listMax (fun c ↦ (encDPCell c).length) st.2 + 1) ^ ec ≤ 2 * Q := by
      calc _ ≤ (2 * 2 ^ x.numClients) * (16 ^ e_st * (W x) ^ e_st) :=
            Nat.mul_le_mul (by omega) hpow_ec
        _ = 2 * Q := by dsimp [Q]; ring
    have henc_st : (encDPSt st).length ≤ 32 * Q := by
      simp only [encDPSt, encNM, length_encPair, h1, encUnary_apply, List.length_replicate]
      have hlin : boundedNatToUnary x.dist.length x.numClients +
          boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist ≤ W x := by
        simp only [W]; omega
      omega
    have hB : B_st x = 64 * Q := by dsimp [B_st, Q]; ring
    rw [hB]; exact ⟨by omega, by omega⟩
  have hdp_it := ComputableInO.iterate hk'_inO hinit_st hconv
    (R := B_st) (Q := B_st) (B := B_st)
    (fun x r _ ↦ (hst_bound x r).1) (fun x r _ ↦ (hst_bound x r).1)
    (fun x r _ ↦ (hst_bound x r).2)
  have hlast := (computableInO_lastElem encDPCell (0, none, none)).comp
    ((ComputableInO.snd encNM (encList encDPCell)).comp_linear hdp_it)
  have hcmp_p : ComputableInPolyTime
      (fun p : DPCell × ℕ ↦ match p.1.2.1 with | none => false | some c => decide (c ≤ p.2))
      (encPair encDPCell encNat) encBool := by
    have heq : (fun p : DPCell × ℕ ↦
        match p.1.2.1 with | none => false | some c => decide (c ≤ p.2)) =
        fun p ↦ p.1.2.1.elim false fun c ↦ decide (c ≤ p.2) := by
      funext ⟨⟨_, o, _⟩, _⟩; cases o <;> rfl
    rw [heq]
    exact optionElimWithInput ((fst _ _).comp ((snd _ _).comp (fst _ _))) (const false)
      (binary_le.comp ((snd _ _).prod ((snd _ _).comp (fst _ _))))
  obtain ⟨Tcmp, Scmp, hTcmp, hScmp, hcmp_inO⟩ := hcmp_p.exists_computableInO
  obtain ⟨Tb, Sb, hTb, hSb, hb_inO⟩ := hb_bin_p.exists_computableInO
  have hrun_inO := hcmp_inO.comp (hlast.prod hb_inO)
  obtain ⟨Tv, Sv, hTv, hSv, hv_inO⟩ := hvalid_p.exists_computableInO
  obtain ⟨Tz0, Sz0, hTz0, hSz0, hz0_inO⟩ := hn0_p.exists_computableInO
  obtain ⟨Tm0, Sm0, hTm0, hSm0, hm0_inO⟩ := hm0_p.exists_computableInO
  have hfull := hv_inO.ite (hz0_inO.ite (ComputableInO.const true)
    (hm0_inO.ite (ComputableInO.const false) hrun_inO)) (ComputableInO.const false)
  have hpoly_aux : PolyBounded (fun x : KMedianFacilityInstance ↦ (encKMedianFacility x).length)
      (fun x ↦ Tv x + Sv x + Tz0 x + Sz0 x + Tm0 x + Sm0 x + Tk x + Sk x + TnU x + SnU x +
        TMb x + SMb x + Tp1 x + Sp1 x + Tb x + Sb x) := by growth_poly
  obtain ⟨cp, dp, hcdp⟩ := hpoly_aux.exists_le
  obtain ⟨cc, dc, hcdc⟩ := (hTcmp.add hScmp).exists_le
  let e_all := max (max (e_st + 2) (max e1 dp + 2)) (max dc 4 + 2)
  let C_all := cp + cc * 24 ^ dc + 128 * 16 ^ e_st + 4 ^ e1 + 256
  have hall_bounds : ∀ x : KMedianFacilityInstance,
      let P := 2 ^ x.numClients * (W x) ^ e_all
      let tabK :=
        (convStage^[boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1]
          ((boundedNatToUnary x.dist.length x.numClients,
            boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist),
            buildCost1Table x.dist (boundedNatToUnary x.dist.length x.numClients)
              (x.dist.length - boundedNatToUnary x.dist.length x.numClients))).2
      Tv x + Sv x + Tz0 x + Sz0 x + Tm0 x + Sm0 x + Tk x + Sk x + TnU x + SnU x +
        TMb x + SMb x + Tp1 x + Sp1 x + Tb x + Sb x ≤ cp * P ∧
      (boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist + 1) ^ 3 ≤ P ∧
      boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist + 1 ≤ P ∧
      2 ^ boundedNatToUnary x.dist.length x.numClients *
        ((encList (encList encNat) x.dist).length + boundedNatToUnary x.dist.length x.numClients +
          (x.dist.length - boundedNatToUnary x.dist.length x.numClients) + 1) ^ e1 ≤ 4 ^ e1 * P ∧
      (boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1 + 1) * B_st x ≤
        64 * (16 ^ e_st * P) ∧
      B_st x ≤ 64 * (16 ^ e_st * P) ∧
      (boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1 + 1) *
        ((encNat (boundedNatToUnary
          (boundedNatToUnary x.dist.length x.numClients) x.k - 1)).length + 1) ^ 2 ≤ 4 * P ∧
      (encNat (boundedNatToUnary
        (boundedNatToUnary x.dist.length x.numClients) x.k - 1)).length ≤ P ∧
      (encList encDPCell tabK).length + (tabK.length + 1) *
        (listMax (fun a ↦ (encDPCell a).length) tabK + (encDPCell (0, none, none)).length + 1) ≤
        64 * P ∧
      (encList encDPCell tabK).length + listMax (fun a ↦ (encDPCell a).length) tabK +
        (encDPCell (0, none, none)).length + 1 ≤ 64 * P ∧
      Tcmp (tabK.foldl (fun _ a ↦ a) (0, none, none), x.bound) +
        Scmp (tabK.foldl (fun _ a ↦ a) (0, none, none), x.bound) ≤ cc * 24 ^ dc * P ∧
      (encKMedianFacility x).length ≤ P ∧ 1 ≤ P := by
    intro x
    set P := 2 ^ x.numClients * (W x) ^ e_all
    obtain ⟨hn_x, hn_le, hm_le, hM_le, hdist_le, hb_le⟩ := hbasic x
    have hW1 : 1 ≤ W x := by simp [W]
    have h2pos : 1 ≤ 2 ^ x.numClients := Nat.one_le_two_pow
    have h2n : 2 ^ boundedNatToUnary x.dist.length x.numClients ≤ 2 ^ x.numClients :=
      Nat.pow_le_pow_right (by decide) hn_x
    have hW_e : ∀ k ≤ e_all, (W x) ^ k ≤ P := fun k hk ↦
      (Nat.pow_le_pow_right hW1 hk).trans (Nat.le_mul_of_pos_left _ h2pos)
    have hP1 : 1 ≤ P := (Nat.one_le_pow _ _ hW1).trans (Nat.le_mul_of_pos_left _ h2pos)
    have hW_P : W x ≤ P := (Nat.le_self_pow (by dsimp [e_all]; omega) (W x)).trans
      (Nat.le_mul_of_pos_left _ h2pos)
    have haux : Tv x + Sv x + Tz0 x + Sz0 x + Tm0 x + Sm0 x + Tk x + Sk x + TnU x + SnU x +
        TMb x + SMb x + Tp1 x + Sp1 x + Tb x + Sb x ≤ cp * P := by
      have h1 : (encKMedianFacility x).length + 1 ≤ W x := by simp [W]
      exact (hcdp x).trans (Nat.mul_le_mul_left cp ((Nat.pow_le_pow_left h1 dp).trans
        (hW_e dp (by dsimp [e_all]; omega))))
    have hM1 : boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist + 1 ≤ W x := by
      simp only [W]; omega
    have hM3 : (boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist + 1) ^ 3 ≤ P :=
      (Nat.pow_le_pow_left hM1 3).trans (hW_e 3 (by dsimp [e_all]; omega))
    have hk'_le : boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1 + 1 ≤
        W x := by
      rw [boundedNatToUnary_eq_min]
      have := min_le_left (boundedNatToUnary x.dist.length x.numClients) x.k
      simp only [W]; omega
    have hknat : (encNat (boundedNatToUnary
        (boundedNatToUnary x.dist.length x.numClients) x.k - 1)).length ≤ W x := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : (boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1).size ≤
          boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1 :=
        Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    have htab1_b : 2 ^ boundedNatToUnary x.dist.length x.numClients *
        ((encList (encList encNat) x.dist).length + boundedNatToUnary x.dist.length x.numClients +
          (x.dist.length - boundedNatToUnary x.dist.length x.numClients) + 1) ^ e1 ≤
        4 ^ e1 * P := by
      have hb : (encList (encList encNat) x.dist).length +
          boundedNatToUnary x.dist.length x.numClients +
          (x.dist.length - boundedNatToUnary x.dist.length x.numClients) + 1 ≤ 4 * W x := by
        simp only [W]; omega
      calc _ ≤ 2 ^ x.numClients * (4 * W x) ^ e1 := Nat.mul_le_mul h2n (Nat.pow_le_pow_left hb e1)
        _ = 4 ^ e1 * (2 ^ x.numClients * (W x) ^ e1) := by rw [mul_pow]; ring
        _ ≤ 4 ^ e1 * P := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hW1 (by dsimp [e_all]; omega)))
    have hBst_mul : (boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1 + 1) *
        B_st x ≤ 64 * (16 ^ e_st * P) := by
      simp only [B_st]
      have hp : W x * (W x) ^ e_st ≤ (W x) ^ e_all := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hW1 (by dsimp [e_all]; omega)
      calc _ ≤ W x * (64 * 16 ^ e_st * (2 ^ x.numClients * (W x) ^ e_st)) :=
            Nat.mul_le_mul_right _ hk'_le
        _ = 64 * (16 ^ e_st * (2 ^ x.numClients * (W x * (W x) ^ e_st))) := by ring
        _ ≤ 64 * (16 ^ e_st * P) :=
            Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp))
    have hBst_le : B_st x ≤ 64 * (16 ^ e_st * P) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hBst_mul
    have hksq : (boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1 + 1) *
        ((encNat (boundedNatToUnary
          (boundedNatToUnary x.dist.length x.numClients) x.k - 1)).length + 1) ^ 2 ≤ 4 * P := by
      have hsq : ((encNat (boundedNatToUnary
          (boundedNatToUnary x.dist.length x.numClients) x.k - 1)).length + 1) ^ 2 ≤
          4 * (W x) ^ 2 := by
        calc _ ≤ (2 * W x) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (W x) ^ 2 := by ring
      calc _ ≤ W x * (4 * (W x) ^ 2) := Nat.mul_le_mul hk'_le hsq
        _ = 4 * (W x) ^ 3 := by ring
        _ ≤ 4 * P := Nat.mul_le_mul_left 4 (hW_e 3 (by dsimp [e_all]; omega))
    set tabK :=
      (convStage^[boundedNatToUnary (boundedNatToUnary x.dist.length x.numClients) x.k - 1]
        ((boundedNatToUnary x.dist.length x.numClients,
          boundedNatToUnary x.dist.length x.numClients * maxMatDist x.dist),
          buildCost1Table x.dist (boundedNatToUnary x.dist.length x.numClients)
            (x.dist.length - boundedNatToUnary x.dist.length x.numClients))).2
    have hlenK : tabK.length ≤ 2 ^ x.numClients := ((dp_stage_invariant x _).2.1).trans h2n
    have hlmK : listMax (fun a ↦ (encDPCell a).length) tabK ≤ 10 * W x := listMax_le (hcell_le x _)
    have hW_e1 : W x ≤ (W x) ^ e_all := Nat.le_self_pow (by dsimp [e_all]; omega) _
    have hencK : (encList encDPCell tabK).length ≤ 21 * P := by
      have hl := length_encList_le_of_forall encDPCell tabK (10 * W x) (hcell_le x _)
      calc _ ≤ tabK.length * (2 * (10 * W x) + 1) := hl
        _ ≤ 2 ^ x.numClients * (21 * W x) := Nat.mul_le_mul hlenK (by omega)
        _ = 21 * (2 ^ x.numClients * W x) := by ring
        _ ≤ 21 * P := Nat.mul_le_mul_left 21 (Nat.mul_le_mul_left _ hW_e1)
    have hdflt : (encDPCell (0, none, none)).length ≤ 10 := by decide
    have hlast_t : (encList encDPCell tabK).length + (tabK.length + 1) *
        (listMax (fun a ↦ (encDPCell a).length) tabK + (encDPCell (0, none, none)).length + 1) ≤
        64 * P := by
      have hmul : (tabK.length + 1) * (listMax (fun a ↦ (encDPCell a).length) tabK +
          (encDPCell (0, none, none)).length + 1) ≤ 42 * P := by
        calc _ ≤ (2 * 2 ^ x.numClients) * (21 * W x) := Nat.mul_le_mul (by omega) (by omega)
          _ = 42 * (2 ^ x.numClients * W x) := by ring
          _ ≤ 42 * P := Nat.mul_le_mul_left 42 (Nat.mul_le_mul_left _ hW_e1)
      omega
    have hlast_s : (encList encDPCell tabK).length + listMax (fun a ↦ (encDPCell a).length) tabK +
        (encDPCell (0, none, none)).length + 1 ≤ 64 * P := by omega
    have hcmp_b : Tcmp (tabK.foldl (fun _ a ↦ a) (0, none, none), x.bound) +
        Scmp (tabK.foldl (fun _ a ↦ a) (0, none, none), x.bound) ≤ cc * 24 ^ dc * P := by
      have hmem_l : tabK.foldl (fun _ a ↦ a) (0, none, none) = (0, none, none) ∨
          tabK.foldl (fun _ a ↦ a) (0, none, none) ∈ tabK := by
        have hfl : ∀ (xs : List DPCell) (acc : DPCell),
            xs.foldl (fun _ a ↦ a) acc = acc ∨ xs.foldl (fun _ a ↦ a) acc ∈ xs := by
          intro xs; induction xs with | nil => intro _; exact Or.inl rfl | cons a xs ih =>
            intro _; simp only [List.foldl_cons]
            rcases ih a with h | h
            · rw [h]; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ h)
        exact hfl tabK (0, none, none)
      have hlast_len : (encDPCell (tabK.foldl (fun _ a ↦ a) (0, none, none))).length ≤
          10 * W x := by
        rcases hmem_l with h | h
        · rw [h]; omega
        · exact hcell_le x _ _ h
      have hp_len : (encPair encDPCell encNat
          (tabK.foldl (fun _ a ↦ a) (0, none, none), x.bound)).length + 1 ≤ 24 * W x := by
        rw [length_encPair]; simp only [W] at hb_le hlast_len ⊢; omega
      have hpow : (24 * W x) ^ dc ≤ 24 ^ dc * P := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (hW_e dc (by dsimp [e_all]; omega))
      calc Tcmp _ + Scmp _ ≤ cc * ((encPair encDPCell encNat _).length + 1) ^ dc := hcdc _
        _ ≤ cc * (24 * W x) ^ dc := Nat.mul_le_mul_left cc (Nat.pow_le_pow_left hp_len dc)
        _ ≤ cc * (24 ^ dc * P) := Nat.mul_le_mul_left cc hpow
        _ = cc * 24 ^ dc * P := by ring
    have hencx : (encKMedianFacility x).length ≤ P :=
      (show (encKMedianFacility x).length ≤ W x by dsimp [W]; omega).trans hW_P
    exact ⟨haux, hM3, hM1.trans hW_P, htab1_b, hBst_mul, hBst_le, hksq, hknat.trans hW_P,
      hlast_t, hlast_s, hcmp_b, hencx, hP1⟩
  refine ⟨e_all, (hfull.mono (16 * C_all) (fun x ↦ ?_) (fun x ↦ ?_)).of_enc_eq fun _ ↦ rfl⟩
  · obtain ⟨haux, hM3, _, htab1, hBst, _, hksq, _, hlast_t, _, hcmp, hencx, hP1⟩ := hall_bounds x
    set P := 2 ^ x.numClients * (W x) ^ e_all
    have hK : 16 * C_all * P = 16 * (cp * P) + 16 * (cc * 24 ^ dc * P) +
        2048 * (16 ^ e_st * P) + 16 * (4 ^ e1 * P) + 4096 * P := by dsimp [C_all]; ring
    simp only [Function.comp_apply, mul_add] at hlast_t ⊢
    rw [hK]; split_ifs <;> omega
  · obtain ⟨haux, _, hM1, htab1, _, hBst, _, hknat, _, hlast_s, hcmp, hencx, hP1⟩ := hall_bounds x
    set P := 2 ^ x.numClients * (W x) ^ e_all
    have hK1 : 16 * C_all * (P + 1) = 16 * C_all * P + 16 * C_all := by ring
    have hK : 16 * C_all * P = 16 * (cp * P) + 16 * (cc * 24 ^ dc * P) +
        2048 * (16 ^ e_st * P) + 16 * (4 ^ e1 * P) + 4096 * P := by dsimp [C_all]; ring
    dsimp only [Function.comp_apply]
    rw [hK1, hK]; split_ifs <;> omega

/-! ### Theorem 4 (`thm:`, `main.tex:1098-1101`) -/

/-- **Unconditional exact exponential-time algorithm for `$k$-median Facility Location`
(`main.tex:1098-1101`)**: `KMedianFacility` is decidable on multi-tape Turing machines in time
`O(2 ^ n · (|enc x| + n · maxMatDist x.dist + 1) ^ e)`. -/
theorem kMedianFacility_decidableInTimeO :
    ∃ e : ℕ, DecidableInTimeO KMedianFacility encKMedianFacility fun x ↦
      (2 : ℝ) ^ x.numClients *
        (((encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1 : ℕ) : ℝ) ^ e := by
  obtain ⟨e, h⟩ := computableInO_tmFacilityDecide
  refine ⟨e, DecidableInTimeO.of_computableInO h (fun x ↦ (tmFacilityDecide_eq_true_iff x).symm)
    fun x ↦ ?_⟩
  push_cast
  exact le_rfl

private theorem computableInPolyTime_polyDistGuard (C d : ℕ) :
    ComputableInPolyTime (fun x : KMedianFacilityInstance ↦
      decide (x.dist.length = x.numClients + x.numFacilities) &&
      decide (maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d))
      encKMedianFacility encBool := by
  have hdist : ComputableInPolyTime KMedianFacilityInstance.dist encKMedianFacility
      (encList (encList encNat)) := encKMedianFacility_dist_polyTime id'
  have hn : ComputableInPolyTime KMedianFacilityInstance.numClients encKMedianFacility encNat :=
    encKMedianFacility_numClients_polyTime id'
  have hm : ComputableInPolyTime KMedianFacilityInstance.numFacilities encKMedianFacility
      encNat := encKMedianFacility_numFacilities_polyTime id'
  have hlen := (ComputableInDegree.eq encNat).computableInPolyTime.comp
    ((unary_to_binary.comp ((length_list _).comp hdist)).prod (binary_add' hn hm))
  have hbase : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦ x.numClients + x.numFacilities + 1)
      encKMedianFacility encNat :=
    binary_add' (binary_add' hn hm) (const 1)
  have hrhs : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦ C * (x.numClients + x.numFacilities + 1) ^ d)
      encKMedianFacility encNat :=
    binary_mul' (const C) (binary_pow.comp (hbase.prod (const d)))
  exact bool_and.comp (hlen.prod
    (binary_le.comp ((computableInPolyTime_maxMatDist.comp hdist).prod hrhs)))

/-- **Theorem 4 (`thm:`, `main.tex:1098-1101`) — `$k$-median Facility Location` (general distances,
polynomially bounded)**: for any constants `C, d : ℕ`, restricting to instances with
`maxMatDist x.dist ≤ C * (n + m + 1) ^ d` yields a multi-tape Turing-machine algorithm running in
`O(2 ^ n · poly(m, n))` (`DecidableInExpTime` at rate `δ = 1`). -/
theorem kMedianFacility_polyDist_decidableInExpTime (C d : ℕ) :
    DecidableInExpTime
      ({x : KMedianFacilityInstance |
        maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d} ∩ KMedianFacility)
      encKMedianFacility KMedianFacilityInstance.numClients 1 := by
  obtain ⟨e₀, hK⟩ := kMedianFacility_decidableInTimeO
  let p : KMedianFacilityInstance → Bool := fun x ↦
    decide (x.dist.length = x.numClients + x.numFacilities) &&
    decide (maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d)
  have hset : {x : KMedianFacilityInstance |
      maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d} ∩ KMedianFacility =
      {x | p x = true} ∩ KMedianFacility := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, p, Bool.and_eq_true, decide_eq_true_eq,
      mem_kMedianFacility_iff]
    exact ⟨fun ⟨hb, hlen, hk, hcl⟩ ↦ ⟨⟨hlen, hb⟩, hlen, hk, hcl⟩,
      fun ⟨⟨_, hb⟩, hlen, hk, hcl⟩ ↦ ⟨hb, hlen, hk, hcl⟩⟩
  rw [hset]
  obtain ⟨e₁, hinter⟩ := hK.inter (computableInPolyTime_polyDistGuard C d) (fun _ ↦ by positivity)
  let e := max ((d + 1) * e₀) e₁
  refine ⟨e, hinter.mono ((C + 2) ^ e₀ + 1) (fun x ↦ ?_) (fun _ ↦ by positivity)⟩
  simp only [one_mul, Real.rpow_natCast]
  have hL1 : (1 : ℝ) ≤ ((encKMedianFacility x).length + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ x.numClients := one_le_pow₀ (by norm_num)
  have hpoly1 : (((encKMedianFacility x).length + 1 : ℝ)) ^ e₁ ≤
      (2 : ℝ) ^ x.numClients * (((encKMedianFacility x).length + 1 : ℝ)) ^ e := by
    calc _ ≤ (((encKMedianFacility x).length + 1 : ℝ)) ^ e :=
          pow_le_pow_right₀ hL1 (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h2pos
  split_ifs with hp
  · have hpx : x.dist.length = x.numClients + x.numFacilities ∧
        maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d := by
      simpa [p, Bool.and_eq_true, decide_eq_true_eq] using hp
    have hdist_enc : (encList (encList encNat) x.dist).length ≤ (encKMedianFacility x).length := by
      enc_len [encKMedianFacility_apply]
    have hdist_le : x.dist.length ≤ (encKMedianFacility x).length :=
      (length_le_length_encList _ _).trans hdist_enc
    have hnm_le : x.numClients + x.numFacilities + 1 ≤ (encKMedianFacility x).length + 1 := by omega
    have hM_nat : (encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1 ≤
        (C + 2) * ((encKMedianFacility x).length + 1) ^ (d + 1) := by
      have h1 : x.numClients * maxMatDist x.dist ≤
          C * ((encKMedianFacility x).length + 1) ^ (d + 1) := by
        calc x.numClients * maxMatDist x.dist
            ≤ ((encKMedianFacility x).length + 1) *
                (C * (x.numClients + x.numFacilities + 1) ^ d) :=
              Nat.mul_le_mul (by omega) hpx.2
          _ ≤ ((encKMedianFacility x).length + 1) * (C * ((encKMedianFacility x).length + 1) ^ d) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hnm_le d))
          _ = C * ((encKMedianFacility x).length + 1) ^ (d + 1) := by rw [pow_succ']; ring
      have h2 : (encKMedianFacility x).length + 1 ≤ ((encKMedianFacility x).length + 1) ^ (d + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero d) _
      nlinarith
    have hM_real :
        (((encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1 : ℕ) : ℝ) ^ e₀ ≤
        ((C + 2 : ℕ) : ℝ) ^ e₀ * (((encKMedianFacility x).length + 1 : ℝ)) ^ e := by
      have hcast :
          (((encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1 : ℕ) : ℝ) ≤
          ((C + 2 : ℕ) : ℝ) * (((encKMedianFacility x).length + 1 : ℝ)) ^ (d + 1) := by
        exact_mod_cast hM_nat
      calc _ ≤ (((C + 2 : ℕ) : ℝ) * (((encKMedianFacility x).length + 1 : ℝ)) ^ (d + 1)) ^ e₀ :=
            pow_le_pow_left₀ (by positivity) hcast e₀
        _ = ((C + 2 : ℕ) : ℝ) ^ e₀ *
              (((encKMedianFacility x).length + 1 : ℝ)) ^ ((d + 1) * e₀) := by
            rw [mul_pow, ← pow_mul]
        _ ≤ ((C + 2 : ℕ) : ℝ) ^ e₀ * (((encKMedianFacility x).length + 1 : ℝ)) ^ e :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_left _ _)) (by positivity)
    have hterm1 : (2 : ℝ) ^ x.numClients *
        (((encKMedianFacility x).length + x.numClients * maxMatDist x.dist + 1 : ℕ) : ℝ) ^ e₀ ≤
        ((C + 2 : ℕ) : ℝ) ^ e₀ * ((2 : ℝ) ^ x.numClients *
          (((encKMedianFacility x).length + 1 : ℝ)) ^ e) := by
      calc _ ≤ (2 : ℝ) ^ x.numClients * (((C + 2 : ℕ) : ℝ) ^ e₀ *
              (((encKMedianFacility x).length + 1 : ℝ)) ^ e) :=
            mul_le_mul_of_nonneg_left hM_real (by positivity)
        _ = _ := by ring
    push_cast at hterm1 ⊢
    linarith [hterm1, hpoly1, show (0 : ℝ) ≤ ((C : ℝ) + 2) ^ e₀ + 1 by positivity]
  · simp only [zero_add]
    have hC1 : (1 : ℝ) ≤ (((C + 2) ^ e₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hnonneg :
        (0 : ℝ) ≤ (2 : ℝ) ^ x.numClients * (((encKMedianFacility x).length + 1 : ℝ)) ^ e := by
      positivity
    nlinarith [hpoly1, hC1, hnonneg]

/-- **Theorem 4 (`thm:`, `main.tex:1098-1101`) — Metric `$k$-median Facility Location`**:
for any polynomial distance bound `maxMatDist x.dist ≤ C * (n + m + 1) ^ d`,
`MetricKMedianFacility` is decidable in time `2 ^ n · poly(m, n)` (`δ = 1`). -/
theorem metricKMedianFacility_polyDist_decidableInExpTime (C d : ℕ) :
    DecidableInExpTime
      ({x : KMedianFacilityInstance |
        maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d} ∩ MetricKMedianFacility)
      encKMedianFacility KMedianFacilityInstance.numClients 1 := by
  obtain ⟨e₀, hK⟩ := kMedianFacility_polyDist_decidableInExpTime C d
  have hmet : ComputableInPolyTime (fun x : KMedianFacilityInstance ↦ isMetricDistBool x.dist)
      encKMedianFacility encBool :=
    computableInPolyTime_isMetricDistBool.comp (encKMedianFacility_dist_polyTime id')
  have hset : {x : KMedianFacilityInstance |
      maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d} ∩ MetricKMedianFacility =
      {x | isMetricDistBool x.dist = true} ∩
        ({x | maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d} ∩
          KMedianFacility) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isMetricDistBool_eq_true_iff,
      mem_metricKMedianFacility_iff, mem_kMedianFacility_iff]
    tauto
  rw [hset]
  obtain ⟨e₁, hinter⟩ := hK.inter hmet (fun _ ↦ by positivity)
  refine ⟨max e₀ e₁, hinter.mono 2 (fun x ↦ ?_) (fun _ ↦ by positivity)⟩
  simp only [one_mul, Real.rpow_natCast]
  have hL1 : (1 : ℝ) ≤ ((encKMedianFacility x).length + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ x.numClients := one_le_pow₀ (by norm_num)
  have h1 : (2 : ℝ) ^ x.numClients * (((encKMedianFacility x).length + 1 : ℝ)) ^ e₀ ≤
      (2 : ℝ) ^ x.numClients * (((encKMedianFacility x).length + 1 : ℝ)) ^ max e₀ e₁ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_left _ _)) (by positivity)
  have h2 : (((encKMedianFacility x).length + 1 : ℝ)) ^ e₁ ≤
      (2 : ℝ) ^ x.numClients * (((encKMedianFacility x).length + 1 : ℝ)) ^ max e₀ e₁ :=
    (pow_le_pow_right₀ hL1 (le_max_right _ _)).trans (le_mul_of_one_le_left (by positivity) h2pos)
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ x.numClients *
      (((encKMedianFacility x).length + 1 : ℝ)) ^ max e₀ e₁ := by positivity
  push_cast
  split_ifs <;> linarith

private theorem matDist_squareMatrix (D : List (List ℕ)) (i j : ℕ) :
    matDist (D.map fun row ↦ row.map fun v ↦ v * v) i j = matDist D i j * matDist D i j := by
  rw [matDist_eq_getD, matDist_eq_getD]
  by_cases hi : i < D.length
  · rw [List.getD_eq_getElem (D.map _) [] (by simp [hi]), List.getElem_map,
      List.getD_eq_getElem D [] hi]
    by_cases hj : j < D[i].length
    · rw [List.getD_eq_getElem (D[i].map _) 0 (by simp [hj]), List.getElem_map,
        List.getD_eq_getElem D[i] 0 hj]
    · rw [List.getD_eq_default (D[i].map _) 0 (by simp; omega),
        List.getD_eq_default D[i] 0 (by omega)]
  · rw [List.getD_eq_default (D.map _) [] (by simp; omega),
      List.getD_eq_default D [] (by omega)]
    simp

private theorem maxMatDist_squareMatrix_le (D : List (List ℕ)) :
    maxMatDist (D.map fun row ↦ row.map fun v ↦ v * v) ≤ maxMatDist D * maxMatDist D := by
  have hfold_le : ∀ {α : Type} (f : α → ℕ) (l : List α) (a B : ℕ),
      a ≤ B → (∀ x ∈ l, f x ≤ B) → l.foldl (fun acc x ↦ max acc (f x)) a ≤ B := by
    intro α f l; induction l with
    | nil => intro a B ha _; exact ha
    | cons x xs ih =>
      intro a B ha hx
      exact ih (max a (f x)) B (max_le ha (hx x List.mem_cons_self))
        fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
  refine hfold_le (fun row : List ℕ ↦ row.foldl max 0) _ 0 (maxMatDist D * maxMatDist D)
    (Nat.zero_le _) fun row hrow ↦ ?_
  simp only [List.mem_map] at hrow
  obtain ⟨r, hr, rfl⟩ := hrow
  refine hfold_le id _ 0 (maxMatDist D * maxMatDist D) (Nat.zero_le _) fun v hv ↦ ?_
  simp only [List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
  have hle : D[i][j] ≤ maxMatDist D := by
    have h := matDist_le_maxMatDist D i j
    rw [matDist_eq_getD] at h
    rw [List.getD_eq_getElem D [] hi, List.getD_eq_getElem D[i] 0 hj] at h
    exact h
  exact Nat.mul_le_mul hle hle

/-- **Theorem 4 (`thm:`, `main.tex:1098-1101`) — Metric `$k$-means Facility Location`**:
by squaring distances (`squareFacilityInstance`), for any polynomial distance bound
`maxMatDist x.dist ≤ C * (n + m + 1) ^ d`, `MetricKMeansFacility` is decidable in time
`2 ^ n · poly(m, n)` (`DecidableInExpTime` at `δ = 1`). -/
theorem metricKMeansFacility_polyDist_decidableInExpTime (C d : ℕ) :
    DecidableInExpTime
      ({x : KMedianFacilityInstance |
        maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d} ∩ MetricKMeansFacility)
      encKMedianFacility KMedianFacilityInstance.numClients 1 := by
  obtain ⟨e₀, hsq_dec⟩ := kMedianFacility_polyDist_decidableInExpTime (C * C) (2 * d)
  obtain ⟨g, t, c₀, hg, hmem_g, ht_le⟩ := hsq_dec.exists_computableInO
  have hmet_p : ComputableInPolyTime (fun x : KMedianFacilityInstance ↦ isMetricDistBool x.dist)
      encKMedianFacility encBool :=
    computableInPolyTime_isMetricDistBool.comp (encKMedianFacility_dist_polyTime id')
  have hguard_p := computableInPolyTime_polyDistGuard C d
  have hdec_fn : ∀ x : KMedianFacilityInstance,
      x ∈ ({x | maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d} ∩
        MetricKMeansFacility) ↔
      (isMetricDistBool x.dist &&
        (decide (x.dist.length = x.numClients + x.numFacilities) &&
          decide (maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d)) &&
        g (squareFacilityInstance x)) = true := by
    intro x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_metricKMeansFacility_iff,
      Bool.and_eq_true, isMetricDistBool_eq_true_iff, decide_eq_true_eq, ← hmem_g,
      mem_kMedianFacility_iff]
    have hcl_iff : (∃ cl : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k,
        cl.cost (fun i j ↦ x.clientFacDist i j * x.clientFacDist i j) ≤ x.bound) ↔
      (∃ cl : FacilityClustering (Fin (squareFacilityInstance x).numClients)
        (Fin (squareFacilityInstance x).numFacilities) (squareFacilityInstance x).k,
        cl.cost (squareFacilityInstance x).clientFacDist ≤ (squareFacilityInstance x).bound) := by
      have hfn : (squareFacilityInstance x).clientFacDist =
          fun i j ↦ x.clientFacDist i j * x.clientFacDist i j := by
        funext i j
        exact matDist_squareMatrix x.dist i.1 (x.numClients + j.1)
      rw [hfn]; rfl
    have hsq_bd : maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d →
        maxMatDist (squareFacilityInstance x).dist ≤
          (C * C) * ((squareFacilityInstance x).numClients +
            (squareFacilityInstance x).numFacilities + 1) ^ (2 * d) := by
      intro hbd
      have h1 := (maxMatDist_squareMatrix_le x.dist).trans (Nat.mul_le_mul hbd hbd)
      have h2 : C * (x.numClients + x.numFacilities + 1) ^ d *
          (C * (x.numClients + x.numFacilities + 1) ^ d) =
          C * C * (x.numClients + x.numFacilities + 1) ^ (2 * d) := by
        rw [two_mul, pow_add]; ring
      rw [squareFacilityInstance_dist, squareFacilityInstance_numClients,
        squareFacilityInstance_numFacilities, ← h2]
      exact h1
    constructor
    · rintro ⟨hbd, hmet, hlen, hk, hcl⟩
      have hlen_sq : (squareFacilityInstance x).dist.length =
          (squareFacilityInstance x).numClients + (squareFacilityInstance x).numFacilities := by
        rw [squareFacilityInstance_dist, List.length_map, squareFacilityInstance_numClients,
          squareFacilityInstance_numFacilities]
        exact hlen
      exact ⟨⟨hmet, hlen, hbd⟩, hsq_bd hbd, hlen_sq, hk, hcl_iff.mp hcl⟩
    · rintro ⟨⟨hmet, hlen, hbd⟩, _, _, hk, hcl⟩
      exact ⟨hbd, hmet, hlen, hk, hcl_iff.mpr hcl⟩
  obtain ⟨Ts, Ss, hTs, hSs, hsq_inO⟩ :=
    computableInPolyTime_squareFacilityInstance.exists_computableInO
  have hg_sq := hg.comp hsq_inO
  obtain ⟨Tm, Sm, hTm, hSm, hm_inO⟩ := (bool_and.comp (hmet_p.prod hguard_p)).exists_computableInO
  obtain ⟨Ta, Sa, hTa, hSa, hand_inO⟩ := ComputableInPolyTime.bool_and.exists_computableInO
  have hdec_inO := hand_inO.comp (hm_inO.prod hg_sq)
  have hpoly : PolyBounded (fun x : KMedianFacilityInstance ↦ (encKMedianFacility x).length)
      (fun x ↦ Tm x + Sm x + Ts x + Ss x +
        ((encKMedianFacility (squareFacilityInstance x)).length + 1) ^ e₀ +
        Ta ((isMetricDistBool x.dist &&
          (decide (x.dist.length = x.numClients + x.numFacilities) &&
            decide (maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d))),
          g (squareFacilityInstance x)) +
        Sa ((isMetricDistBool x.dist &&
          (decide (x.dist.length = x.numClients + x.numFacilities) &&
            decide (maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d))),
          g (squareFacilityInstance x))) := by
    growth_poly [computableInPolyTime_squareFacilityInstance]
  obtain ⟨cp, dp, hcdp⟩ := hpoly.exists_le
  refine DecidableInExpTime.of_computableInO hdec_inO hdec_fn (c₀ * cp + cp + c₀ + 4) dp fun x ↦ ?_
  simp only [one_mul, Real.rpow_natCast]
  have hp := hcdp x
  have htx := ht_le (squareFacilityInstance x)
  simp only [one_mul, Real.rpow_natCast] at htx
  have hnc : (squareFacilityInstance x).numClients = x.numClients := rfl
  rw [hnc] at htx
  have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ x.numClients := one_le_pow₀ (by norm_num)
  have hP1 : (1 : ℝ) ≤ (((encKMedianFacility x).length + 1 : ℝ)) ^ dp :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
  set b_arg : Bool × Bool :=
    (isMetricDistBool x.dist &&
      (decide (x.dist.length = x.numClients + x.numFacilities) &&
        decide (maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d)),
      g (squareFacilityInstance x))
  have hcast_p : ((Tm x + Ts x + Ta b_arg : ℕ) : ℝ) ≤
      (cp : ℝ) * (((encKMedianFacility x).length + 1 : ℝ)) ^ dp := by
    have : Tm x + Ts x + Ta b_arg ≤ cp * ((encKMedianFacility x).length + 1) ^ dp := by omega
    exact_mod_cast this
  have hcast_sq : (((encKMedianFacility (squareFacilityInstance x)).length + 1 : ℝ)) ^ e₀ ≤
      (cp : ℝ) * (((encKMedianFacility x).length + 1 : ℝ)) ^ dp := by
    have : ((encKMedianFacility (squareFacilityInstance x)).length + 1) ^ e₀ ≤
        cp * ((encKMedianFacility x).length + 1) ^ dp := by omega
    exact_mod_cast this
  have htx' : (t (squareFacilityInstance x) : ℝ) ≤
      (c₀ : ℝ) * ((2 : ℝ) ^ x.numClients * ((cp : ℝ) *
        (((encKMedianFacility x).length + 1 : ℝ)) ^ dp)) + (c₀ : ℝ) := by
    calc (t (squareFacilityInstance x) : ℝ)
        ≤ (c₀ : ℝ) * ((2 : ℝ) ^ x.numClients *
            (((encKMedianFacility (squareFacilityInstance x)).length + 1 : ℝ)) ^ e₀) +
            (c₀ : ℝ) := htx
      _ ≤ (c₀ : ℝ) * ((2 : ℝ) ^ x.numClients * ((cp : ℝ) *
            (((encKMedianFacility x).length + 1 : ℝ)) ^ dp)) + (c₀ : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcast_sq (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ x.numClients))
            (Nat.cast_nonneg c₀)) le_rfl
  have hgoal_sum : ((Tm x + (Ts x + t (squareFacilityInstance x)) + Ta b_arg : ℕ) : ℝ) =
      ((Tm x + Ts x + Ta b_arg : ℕ) : ℝ) + (t (squareFacilityInstance x) : ℝ) := by
    push_cast; ring
  dsimp only [Function.comp_apply]
  rw [show ((isMetricDistBool x.dist &&
      (decide (x.dist.length = x.numClients + x.numFacilities) &&
        decide (maxMatDist x.dist ≤ C * (x.numClients + x.numFacilities + 1) ^ d)),
      g (squareFacilityInstance x))) = b_arg from rfl, hgoal_sum]
  push_cast at hcast_p ⊢
  set Q : ℝ := (2 : ℝ) ^ x.numClients * (((encKMedianFacility x).length + 1 : ℝ)) ^ dp
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le h2pos hP1
  have hcp_le : (cp : ℝ) * (((encKMedianFacility x).length + 1 : ℝ)) ^ dp ≤ (cp : ℝ) * Q :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) h2pos) (Nat.cast_nonneg cp)
  have hc0_le : (c₀ : ℝ) ≤ (c₀ : ℝ) * Q := le_mul_of_one_le_right (Nat.cast_nonneg c₀) hQ1
  have htx'' : (t (squareFacilityInstance x) : ℝ) ≤ (c₀ : ℝ) * (cp : ℝ) * Q + (c₀ : ℝ) := by
    calc (t (squareFacilityInstance x) : ℝ) ≤ _ := htx'
      _ = (c₀ : ℝ) * (cp : ℝ) * Q + (c₀ : ℝ) := by dsimp [Q]; ring
  linarith [hcast_p, hcp_le, hc0_le, htx'', hQ1]

/-! ### Non-Degenerate Witness -/

/-- Non-degenerate 3-client, 2-facility metric witness (`k = 2`) certifying both `tmFacilityDecide`
and optimal clustering reconstruction `reconstructFacilityClustering`. -/
theorem witness_facility_subsetConv_nondegenerate :
    ∃ x : KMedianFacilityInstance,
      x.numClients = 3 ∧ x.numFacilities = 2 ∧ x.k = 2 ∧
      IsMetricDist x.dist ∧ x ∈ MetricKMedianFacility ∧
      tmFacilityDecide x = true ∧
      ∃ cl, reconstructFacilityClustering x.clientFacDist x.k = some cl ∧
        cl.cost x.clientFacDist ≤ x.bound := by
  let D : List (List ℕ) :=
    [[0, 2, 4, 1, 3],
     [2, 0, 2, 1, 1],
     [4, 2, 0, 3, 1],
     [1, 1, 3, 0, 2],
     [3, 1, 1, 2, 0]]
  let x : KMedianFacilityInstance := ⟨3, 2, D, 2, 3⟩
  have hmet : IsMetricDist D := (isMetricDistBool_eq_true_iff D).mp (by decide)
  have hmem : x ∈ MetricKMedianFacility := by
    rw [mem_metricKMedianFacility_iff]
    refine ⟨hmet, rfl, by decide, ?_⟩
    let cl : FacilityClustering (Fin 3) (Fin 2) 2 :=
      ⟨Finset.univ, by decide, fun i ↦ if i.1 = 0 then 0 else 1, fun _ ↦ Finset.mem_univ _⟩
    refine ⟨cl, ?_⟩
    decide
  have hdec : tmFacilityDecide x = true :=
    (tmFacilityDecide_eq_true_iff x).mpr (by
      rw [mem_metricKMedianFacility_iff] at hmem
      rw [mem_kMedianFacility_iff]; exact hmem.2)
  refine ⟨x, rfl, rfl, rfl, hmet, hmem, hdec, ?_⟩
  obtain ⟨_, _, _, cl0, hcl0⟩ := (mem_metricKMedianFacility_iff).mp hmem
  cases hrec : reconstructFacilityClustering x.clientFacDist x.k with
  | none =>
    have htop := (reconstructFacilityClustering_spec x.clientFacDist x.k).1.mp hrec
    let cl' : FacilityClustering {u : Fin 3 // u ∈ (Finset.univ : Finset (Fin 3))} (Fin 2) 2 :=
      ⟨cl0.centers, cl0.card_centers_le, fun u ↦ cl0.assign u.1, fun u ↦ cl0.assign_mem u.1⟩
    have hle := facilityOptCost_le x.clientFacDist cl'
    rw [htop] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
  | some cl =>
    have hopt := (reconstructFacilityClustering_spec x.clientFacDist x.k).2 cl hrec
    let cl' : FacilityClustering {u : Fin 3 // u ∈ (Finset.univ : Finset (Fin 3))} (Fin 2) 2 :=
      ⟨cl0.centers, cl0.card_centers_le, fun u ↦ cl0.assign u.1, fun u ↦ cl0.assign_mem u.1⟩
    have hle := facilityOptCost_le x.clientFacDist cl'
    rw [← hopt] at hle
    have hcost_eq : cl'.cost (fun u f ↦ x.clientFacDist u.1 f) = cl0.cost x.clientFacDist :=
      Finset.sum_coe_sort Finset.univ (fun u ↦ x.clientFacDist u (cl0.assign u))
    exact ⟨cl, rfl, (WithTop.coe_le_coe.mp hle).trans (hcost_eq.symm ▸ hcl0)⟩

end Papers.arxiv_2208_06847
