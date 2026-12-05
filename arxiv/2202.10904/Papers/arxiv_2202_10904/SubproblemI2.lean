module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.CanonicalI2
public import Papers.arxiv_2202_10904.Lingroup2
public import Papers.arxiv_2202_10904.SeparationOracle

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating Subproblem $I_2$: Lemma 7 and End-to-End Lemma 11 (`arXiv:2202.10904v1`, §5)

Formalizes Lemma 7 (`lingroup2a_constructive`: explicit repacking of any primal feasible integer
configuration vector into a genuine partition of $U_2$ using greedy $S$-filling and $M$-completion
plus $L$-trimming) and the end-to-end $I_2$ solver combining `CanonicalI2`, `Lingroup2` (Lemma 8),
`ConfigLP_I2` (`exists_basicOptimal_I2_primal`, Lemma 10, `floor_basicOptimal_I2_bound`), and
`SeparationOracle` (`approxSepOracle` and
`primalObj_le_one_add_eps_mul_dualObj_of_approxSepOracle_none`)
to achieve $(1 - 3\varepsilon)(1 - \varepsilon)\mathrm{opt}_2 - \varepsilon^{-2} k^4 - 3$ near-exact
covered bins. All results are proved under standard Lean axioms.

## Main declarations

- `repackI2OfConfigSol`, `lingroup2a_constructive`: Lemma 7 (`GRBC_arxiv.tex`,
  ), repacking any integer primal feasible configuration solution into
  `Finpartition (subproblemI2Set k s cert)`.
- `basicOptPrimalI2`, `solveSubproblemI2OfPrimal`, `solveSubproblemI2`: basic optimal primal LP
  solution (`posCoords ≤ m + 2`) and $I_2$ solver parameterized by `β`.
- `subproblemI2_approx_of_approxPrimal`, `subproblemI2_approx_of_approxSepOracle`,
  `subproblemI2_approx`, `exists_subproblemI2_approx`: Lemma 11 guarantees (via exact LP, any
  `(1 - ε)`-approximate basic primal, or `approxSepOracle`), plus existence of `β ≤ n`.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5.1, Lemma 7 (, lines 314–329); Section 5.2, Lemma 11 (lines 399–412);
  Section 5.3 (lines 427–480, separation oracle connection).
-/

public section

namespace Papers.arxiv_2202_10904

open PaperLib

section Lemma7Lingroup2a

private theorem exists_greedy_small_subset {n : ℕ} (s : Fin n → ℝ)
    (avail B₀ : Finset (Fin n)) (hB0 : binSize s B₀ < 1) :
    ∃ T ⊆ avail, binSize s B₀ + binSize s T < 1 ∧
      ∀ z ∈ avail \ T, 1 ≤ binSize s B₀ + binSize s T + s z := by
  classical
  let F := avail.powerset.filter fun T ↦ binSize s B₀ + binSize s T < 1
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa [binSize_empty] using hB0⟩⟩
  obtain ⟨T, hTF, hTmax⟩ := Finset.exists_max_image F Finset.card hFne
  obtain ⟨hTsub, hTlt⟩ := Finset.mem_filter.mp hTF
  refine ⟨T, Finset.mem_powerset.mp hTsub, hTlt, fun z hz ↦ ?_⟩
  obtain ⟨hzA, hzT⟩ := Finset.mem_sdiff.mp hz
  have hins_not : insert z T ∉ F := fun hmem ↦ by
    have hcard := hTmax (insert z T) hmem
    rw [Finset.card_insert_of_notMem hzT] at hcard; omega
  have hins_sub : insert z T ∈ avail.powerset :=
    Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hzA, Finset.mem_powerset.mp hTsub⟩)
  have hge : ¬ (binSize s B₀ + binSize s (insert z T) < 1) :=
    fun hlt ↦ hins_not (Finset.mem_filter.mpr ⟨hins_sub, hlt⟩)
  rw [not_lt, binSize_insert s hzT] at hge
  linarith

private theorem exists_greedy_small_med_packing {n : ℕ} {ι : Type*} (s : Fin n → ℝ)
    (hs_nn : ∀ j, 0 ≤ s j) {δ : ℝ} :
    ∀ (slots : List ι) [DecidableEq ι] (base : ι → Finset (Fin n))
      (availS availM : Finset (Fin n)),
      slots.Nodup → Disjoint availS availM →
      (∀ sl ∈ slots, Disjoint (base sl) availS ∧ Disjoint (base sl) availM) →
      (∀ z ∈ availS, ∀ m ∈ availM, s z ≤ s m) →
      (∀ m ∈ availM, s m < δ) →
      (∀ sl ∈ slots, binSize s (base sl) < 1) →
      (∑ sl ∈ slots.toFinset, (1 - binSize s (base sl))) ≤ binSize s availS →
      slots.length ≤ availM.card →
      ∃ addS addM : ι → Finset (Fin n),
        (∀ sl ∈ slots, addS sl ⊆ availS ∧ addM sl ⊆ availM ∧
          1 ≤ binSize s (base sl) + binSize s (addS sl) + binSize s (addM sl) ∧
          binSize s (base sl) + binSize s (addS sl) + binSize s (addM sl) < 1 + δ) ∧
        (∀ sl₁ ∈ slots, ∀ sl₂ ∈ slots, sl₁ ≠ sl₂ →
          Disjoint (addS sl₁) (addS sl₂) ∧ Disjoint (addM sl₁) (addM sl₂))
  | [], _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | sl :: rest, _, base, availS, availM, hnd, hSM, hBase, hsm, hm_lt, hlt1, hsum, hcardM => by
    classical
    obtain ⟨hsl_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hsl_mem : sl ∈ sl :: rest := List.mem_cons_self
    obtain ⟨T, hT_sub, hT_lt, hT_max⟩ :=
      exists_greedy_small_subset s availS (base sl) (hlt1 sl hsl_mem)
    have hsl_not_fin : sl ∉ rest.toFinset := by rwa [List.mem_toFinset]
    have hsum_split : (∑ r ∈ (sl :: rest).toFinset, (1 - binSize s (base r))) =
        (1 - binSize s (base sl)) + ∑ r ∈ rest.toFinset, (1 - binSize s (base r)) := by
      rw [List.toFinset_cons, Finset.sum_insert hsl_not_fin]
    have hrest_nn : 0 ≤ ∑ r ∈ rest.toFinset, (1 - binSize s (base r)) :=
      Finset.sum_nonneg fun r hr ↦ sub_nonneg.mpr
        (hlt1 r (List.mem_cons_of_mem _ (List.mem_toFinset.mp hr))).le
    have hdisj_T : Disjoint T (availS \ T) := disjoint_sdiff_self_right
    have havail_split : binSize s availS = binSize s T + binSize s (availS \ T) := by
      rw [← binSize_union_disjoint s hdisj_T, Finset.union_sdiff_of_subset hT_sub]
    have hrem_pos : 0 < binSize s (availS \ T) := by linarith
    have hrem_ne : (availS \ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hmt ↦ by
      rw [hmt, binSize_empty] at hrem_pos; exact lt_irrefl _ hrem_pos
    obtain ⟨z, hz⟩ := hrem_ne
    have hM_ne : availM.Nonempty :=
      Finset.card_pos.mp (by simp only [List.length_cons] at hcardM; omega)
    obtain ⟨m, hm⟩ := hM_ne
    have hsz_sm : s z ≤ s m := hsm z (Finset.mem_sdiff.mp hz).1 m hm
    have h1_sl : 1 ≤ binSize s (base sl) + binSize s T + binSize s ({m} : Finset (Fin n)) := by
      rw [binSize_singleton]; linarith [hT_max z hz]
    have hhi_sl : binSize s (base sl) + binSize s T + binSize s ({m} : Finset (Fin n)) < 1 + δ := by
      rw [binSize_singleton]; linarith [hm_lt m hm]
    have hrest_sum : (∑ r ∈ rest.toFinset, (1 - binSize s (base r))) ≤ binSize s (availS \ T) := by
      linarith
    have hrest_M : rest.length ≤ (availM.erase m).card := by
      rw [Finset.card_erase_of_mem hm]; simp only [List.length_cons] at hcardM; omega
    obtain ⟨addS', addM', hspec', hdisj'⟩ := exists_greedy_small_med_packing s hs_nn rest base
      (availS \ T) (availM.erase m) hrest_nd
      (Disjoint.mono Finset.sdiff_subset (Finset.erase_subset _ _) hSM)
      (fun r hr ↦ ⟨Disjoint.mono_right Finset.sdiff_subset (hBase r (List.mem_cons_of_mem _ hr)).1,
        Disjoint.mono_right (Finset.erase_subset _ _) (hBase r (List.mem_cons_of_mem _ hr)).2⟩)
      (fun z' hz' m' hm' ↦ hsm z' (Finset.mem_sdiff.mp hz').1 m' (Finset.mem_erase.mp hm').2)
      (fun m' hm' ↦ hm_lt m' (Finset.mem_erase.mp hm').2)
      (fun r hr ↦ hlt1 r (List.mem_cons_of_mem _ hr)) hrest_sum hrest_M
    let addS : ι → Finset (Fin n) := fun r ↦ if r = sl then T else addS' r
    let addM : ι → Finset (Fin n) := fun r ↦ if r = sl then {m} else addM' r
    refine ⟨addS, addM, fun r hr ↦ ?_, fun r₁ h1 r₂ h2 hne ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hrr
      · dsimp only [addS, addM]; rw [ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨hT_sub, Finset.singleton_subset_iff.mpr hm, h1_sl, hhi_sl⟩
      · have hne : r ≠ sl := fun heq ↦ hsl_not_rest (heq ▸ hrr)
        dsimp only [addS, addM]; rw [ite_eq_right hne, ite_eq_right hne]
        obtain ⟨hS', hM', h1', hhi'⟩ := hspec' r hrr
        exact ⟨hS'.trans Finset.sdiff_subset, hM'.trans (Finset.erase_subset _ _), h1', hhi'⟩
    · rcases List.mem_cons.mp h1 with rfl | hr1 <;> rcases List.mem_cons.mp h2 with rfl | hr2
      · exact absurd rfl hne
      · dsimp only [addS, addM]
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_right hne.symm]
        obtain ⟨hS', hM', _⟩ := hspec' r₂ hr2
        exact ⟨Disjoint.mono_right hS' hdisj_T,
          Finset.disjoint_singleton_left.mpr fun hm2 ↦ Finset.notMem_erase m availM (hM' hm2)⟩
      · dsimp only [addS, addM]
        rw [ite_eq_right hne, ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
        obtain ⟨hS', hM', _⟩ := hspec' r₁ hr1
        exact ⟨(Disjoint.mono_right hS' hdisj_T).symm,
          Finset.disjoint_singleton_right.mpr fun hm1 ↦ Finset.notMem_erase m availM (hM' hm1)⟩
      · have hn1 : r₁ ≠ sl := fun heq ↦ hsl_not_rest (heq ▸ hr1)
        have hn2 : r₂ ≠ sl := fun heq ↦ hsl_not_rest (heq ▸ hr2)
        dsimp only [addS, addM]
        rw [ite_eq_right hn1, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn2]
        exact hdisj' r₁ hr1 r₂ hr2 hne

private theorem sum_slot_eq {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    {xInt : BinConfigI2 sType ν δ → ℕ} (f : BinConfigI2 sType ν δ → ℝ) :
    (∑ sl : (Σ c : {c : BinConfigI2 sType ν δ // c ∈ unitConfigsI2 sType ν δ}, Fin (xInt c.1)),
        f sl.1.1) =
      ∑ c ∈ unitConfigsI2 sType ν δ, f c * (xInt c : ℝ) := by
  rw [Fintype.sum_sigma, Finset.sum_coe_sort_eq_attach]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  exact Finset.sum_attach (unitConfigsI2 sType ν δ) fun c ↦ f c * (xInt c : ℝ)

private theorem sum_slot_nat_eq {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    {xInt : BinConfigI2 sType ν δ → ℕ} (f : BinConfigI2 sType ν δ → ℕ) :
    (∑ sl : (Σ c : {c : BinConfigI2 sType ν δ // c ∈ unitConfigsI2 sType ν δ}, Fin (xInt c.1)),
        f sl.1.1) =
      ∑ c ∈ unitConfigsI2 sType ν δ, f c * xInt c := by
  rw [Fintype.sum_sigma, Finset.sum_coe_sort_eq_attach]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [Finset.sum_attach (unitConfigsI2 sType ν δ) fun c ↦ xInt c * f c]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

private theorem exists_repackI2_of_configSol {invEps k n : ℕ} (hk : 4 ≤ k) {Δ : ℝ}
    (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ)
    (xInt : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)) → ℕ)
    (hitems : ∀ i,
      (∑ c : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
          (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), c.counts i * xInt c) ≤
        nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β i)
    (hsand : (∑ c ∈ unitConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)),
        c.sandSpace * (xInt c : ℝ)) ≤ binSize s (smallFinset invEps k s β))
    (hbeta : (∑ c ∈ sandConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), xInt c) ≤ β) :
    ∃ P_out : Finpartition (subproblemI2Set k s cert),
      (∑ c ∈ unitConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
          (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), xInt c) ≤
        nebcRewardOnU2 Δ s P_out := by
  classical
  let u := fun ψ ↦ (cert ψ).2
  let δ : ℝ := 1 / (k : ℝ)
  let sType := sTypeI2 invEps k s u β
  let ν := nuI2 invEps k s u β
  let s' := roundDownSizeI2 invEps k s u β
  let L := largeFinset invEps k s β
  let M := medFinset invEps k s β
  let S := smallFinset invEps k s β
  let H' := groupedItemsI2 invEps k s u β
  let U₂ := subproblemI2Set k s cert
  let Slot := Σ c : {c : BinConfigI2 sType ν δ // c ∈ unitConfigsI2 sType ν δ}, Fin (xInt c.1)
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ (isValidSizes_iff.mp hs j).1.le
  have hs'_nn : ∀ j, 0 ≤ s' j := fun j ↦ (roundDownSizeI2_pos hs u β j).le
  have hδpos : 0 < δ := by dsimp only [δ]; positivity
  have hL_sub_U : L ⊆ U₂ := (largeFinset_subset_nonHugeFinset invEps k s β).trans
    (nonHugeFinset_subset_subproblemI2Set k s cert)
  have hM_sub_U : M ⊆ U₂ := (medFinset_subset_nonHugeFinset invEps k s β).trans
    (nonHugeFinset_subset_subproblemI2Set k s cert)
  have hS_sub_U : S ⊆ U₂ := (smallFinset_subset_nonHugeFinset invEps k s β).trans
    (nonHugeFinset_subset_subproblemI2Set k s cert)
  have hH'_sub_U : H' ⊆ U₂ := groupedItemsI2_subset_subproblemI2Set invEps k s cert β
  have hslice_all : ∀ i : Fin (distinctSizesI2 invEps k s u β).card,
      ∃ piece : Slot → Finset (Fin n),
        (∀ sl, piece sl ⊆ H'.filter fun j ↦ s' j = sType i) ∧
        (∀ sl, (piece sl).card = sl.1.1.counts i) ∧
        (∀ sl₁ sl₂, sl₁ ≠ sl₂ → Disjoint (piece sl₁) (piece sl₂)) := fun i ↦ by
    have hsum_le : (∑ sl : Slot, sl.1.1.counts i) ≤
        (H'.filter fun j ↦ s' j = sType i).card := by
      have h1 : (∑ sl : Slot, sl.1.1.counts i) =
          ∑ c ∈ unitConfigsI2 sType ν δ, c.counts i * xInt c := sum_slot_nat_eq (fun c ↦ c.counts i)
      rw [h1, ← nuI2_def invEps k s u β i]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (hitems i)
    obtain ⟨piece, hp1, hp2, hp3⟩ := exists_disjoint_slices_finset (Finset.univ : Finset Slot)
      (fun sl ↦ sl.1.1.counts i) (H'.filter fun j ↦ s' j = sType i) hsum_le
    exact ⟨piece, fun sl ↦ hp1 sl (Finset.mem_univ _), fun sl ↦ hp2 sl (Finset.mem_univ _),
      fun sl₁ sl₂ hne ↦ hp3 sl₁ (Finset.mem_univ _) sl₂ (Finset.mem_univ _) hne⟩
  let piece : Fin (distinctSizesI2 invEps k s u β).card → Slot → Finset (Fin n) :=
    fun i ↦ (hslice_all i).choose
  have hpiece_sub : ∀ i sl, piece i sl ⊆ H'.filter fun j ↦ s' j = sType i :=
    fun i ↦ (hslice_all i).choose_spec.1
  have hpiece_card : ∀ i sl, (piece i sl).card = sl.1.1.counts i :=
    fun i ↦ (hslice_all i).choose_spec.2.1
  have hpiece_disj : ∀ i sl₁ sl₂, sl₁ ≠ sl₂ → Disjoint (piece i sl₁) (piece i sl₂) :=
    fun i ↦ (hslice_all i).choose_spec.2.2
  have hpool_disj : ∀ {i₁ i₂}, i₁ ≠ i₂ →
      Disjoint (H'.filter fun j ↦ s' j = sType i₁) (H'.filter fun j ↦ s' j = sType i₂) := by
    intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (sTypeI2_injective invEps k s u β (h1.2.symm.trans h2.2))
  let binH' : Slot → Finset (Fin n) := fun sl ↦ Finset.univ.biUnion fun i ↦ piece i sl
  have hbinH'_sub_H' : ∀ sl, binH' sl ⊆ H' := fun sl ↦
    Finset.biUnion_subset.mpr fun i _ ↦ (hpiece_sub i sl).trans (Finset.filter_subset _ _)
  have hbinH'_disj : Pairwise fun sl₁ sl₂ ↦ Disjoint (binH' sl₁) (binH' sl₂) := fun sl₁ sl₂ hne ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro j h1 h2
    obtain ⟨i₁, _, hj1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨i₂, _, hj2⟩ := Finset.mem_biUnion.mp h2
    by_cases hi : i₁ = i₂
    · subst hi; exact Finset.disjoint_left.mp (hpiece_disj i₁ sl₁ sl₂ hne) hj1 hj2
    · exact Finset.disjoint_left.mp (hpool_disj hi) (hpiece_sub i₁ sl₁ hj1) (hpiece_sub i₂ sl₂ hj2)
  have hbinH'_s' : ∀ sl, binSize s' (binH' sl) = itemSum sType sl.1.1.counts := fun sl ↦ by
    rw [← sum_card_filter_mul_sTypeI2_eq (hbinH'_sub_H' sl)]
    refine congrArg (itemSum sType) (funext fun i ↦ ?_)
    have hfilt : (binH' sl).filter (fun j ↦ s' j = sType i) = piece i sl := by
      ext j; simp only [binH', Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i', hj'⟩, hsj⟩
        by_cases hi : i' = i
        · exact hi ▸ hj'
        · have hj1 := (Finset.mem_filter.mp (hpiece_sub i' sl hj')).2
          exact absurd (sTypeI2_injective invEps k s u β (hj1.symm.trans hsj)) hi
      · intro hj; exact ⟨⟨i, hj⟩, (Finset.mem_filter.mp (hpiece_sub i sl hj)).2⟩
    rw [hfilt, hpiece_card i sl]
  have hbinH'_le_s : ∀ sl, binSize s' (binH' sl) ≤ binSize s (binH' sl) := fun sl ↦ by
    simp only [binSize_def]; exact Finset.sum_le_sum fun j _ ↦ roundDownSizeI2_le invEps k s u β j
  let remSlots : List Slot := (Finset.univ.filter fun sl : Slot ↦ binSize s (binH' sl) < 1).toList
  have hrem_useSand : ∀ sl ∈ remSlots, sl.1.1.useSand = true := fun sl hsl ↦ by
    have hlt := (Finset.mem_filter.mp (Finset.mem_toList.mp hsl)).2
    rcases BinConfigI2.isUnitReward_iff.mp (mem_unitConfigsI2.mp sl.1.2) with hsT | h1
    · exact hsT
    · exfalso; linarith [hbinH'_s' sl, hbinH'_le_s sl]
  have hsum_rem : (∑ sl ∈ remSlots.toFinset, (1 - binSize s (binH' sl))) ≤ binSize s S := by
    have hsub_u : remSlots.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hterm : ∀ sl ∈ remSlots.toFinset, 1 - binSize s (binH' sl) ≤ sl.1.1.sandSpace := by
      intro sl hsl
      have hsT := hrem_useSand sl (List.mem_toFinset.mp hsl)
      rw [sl.1.1.sandSpace_of_true hsT, ← hbinH'_s' sl]
      linarith [hbinH'_le_s sl]
    have h1 : (∑ sl ∈ remSlots.toFinset, (1 - binSize s (binH' sl))) ≤
        ∑ sl : Slot, sl.1.1.sandSpace :=
      (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun sl _ _ ↦ sl.1.1.sandSpace_nonneg)
    have h2 : (∑ sl : Slot, sl.1.1.sandSpace) =
        ∑ c ∈ unitConfigsI2 sType ν δ, c.sandSpace * (xInt c : ℝ) :=
      sum_slot_eq (fun c ↦ c.sandSpace)
    exact h1.trans (h2 ▸ hsand)
  have hsand_card : (Finset.univ.filter fun sl : Slot ↦ sl.1.1.useSand = true).card ≤ β := by
    have h1 : (Finset.univ.filter fun sl : Slot ↦ sl.1.1.useSand = true).card =
        ∑ sl : Slot, if sl.1.1.useSand = true then 1 else 0 := Finset.card_filter _ _
    have h2 : (∑ sl : Slot, if sl.1.1.useSand = true then 1 else 0) =
        ∑ c ∈ unitConfigsI2 sType ν δ, (if c.useSand = true then 1 else 0) * xInt c :=
      sum_slot_nat_eq (fun c ↦ if c.useSand = true then 1 else 0)
    have hsub_su : sandConfigsI2 sType ν δ ⊆ unitConfigsI2 sType ν δ := fun c hc ↦
      mem_unitConfigsI2.mpr (BinConfigI2.isUnitReward_iff.mpr (Or.inl (mem_sandConfigsI2.mp hc)))
    have h3 : (∑ c ∈ unitConfigsI2 sType ν δ, (if c.useSand = true then 1 else 0) * xInt c) =
        ∑ c ∈ sandConfigsI2 sType ν δ, xInt c := by
      refine (Finset.sum_subset hsub_su fun c _ hc ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun c hc ↦ by simp [mem_sandConfigsI2.mp hc])
      have hf : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦ hc (mem_sandConfigsI2.mpr h)
      simp [hf]
    exact (h1 ▸ h2 ▸ h3).symm ▸ hbeta
  have hrem_M : remSlots.length ≤ M.card := by
    by_cases hmt : remSlots = []
    · simp [hmt]
    · obtain ⟨sl₀, hsl0⟩ := List.exists_mem_of_ne_nil remSlots hmt
      have hsl0_sand := hrem_useSand sl₀ hsl0
      have hsl0_pos : 0 < sl₀.1.1.sandSpace := (sl₀.1.1.sandSpace_pos_iff).mpr hsl0_sand
      have hx0 : 0 < xInt sl₀.1.1 := Fin.pos sl₀.2
      have hbinS_pos : 0 < binSize s S := by
        have hmem_u : sl₀.1.1 ∈ unitConfigsI2 sType ν δ := sl₀.1.2
        have hterm_pos : 0 < sl₀.1.1.sandSpace * (xInt sl₀.1.1 : ℝ) :=
          mul_pos hsl0_pos (by exact_mod_cast hx0)
        have hle_sum := Finset.single_le_sum
          (fun c _ ↦ mul_nonneg c.sandSpace_nonneg (Nat.cast_nonneg (xInt c))) hmem_u
        exact lt_of_lt_of_le hterm_pos (hle_sum.trans hsand)
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hS_mt ↦ by
        rw [hS_mt, binSize_empty] at hbinS_pos; exact lt_irrefl _ hbinS_pos
      rw [(card_of_smallFinset_nonempty hS_ne).1]
      have hsub_sand : remSlots.toFinset ⊆
          Finset.univ.filter fun sl : Slot ↦ sl.1.1.useSand = true := fun sl hsl ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem_useSand sl (List.mem_toFinset.mp hsl)⟩
      rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _)]
      exact (Finset.card_le_card hsub_sand).trans hsand_card
  have hdisj_H'_SM : ∀ sl, Disjoint (binH' sl) S ∧ Disjoint (binH' sl) M := fun sl ↦
    ⟨Disjoint.mono_left (hbinH'_sub_H' sl) (Disjoint.mono_right Finset.subset_union_right
        (disjoint_groupedItemsI2_med_small invEps k s u β)),
      Disjoint.mono_left (hbinH'_sub_H' sl) (Disjoint.mono_right Finset.subset_union_left
        (disjoint_groupedItemsI2_med_small invEps k s u β))⟩
  obtain ⟨addS, addM, hadd_spec, hadd_disj⟩ := exists_greedy_small_med_packing s hs_nn remSlots
    binH' S M (Finset.nodup_toList _) (disjoint_medFinset_smallFinset invEps k s β).symm
    (fun sl _ ↦ hdisj_H'_SM sl) (fun z hz m hm ↦ size_le_of_mem_smallFinset_medFinset hz hm)
    (fun m hm ↦ by
      have hm_nh := mem_nonHugeFinset_iff.mp (medFinset_subset_nonHugeFinset invEps k s β hm)
      rwa [isHuge_iff, not_le] at hm_nh)
    (fun sl hsl ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hsl)).2) hsum_rem hrem_M
  have hnosand_trim : ∀ sl : Slot, 1 ≤ binSize s (binH' sl) →
      ∃ B' ⊆ binH' sl, IsNearExactBin Δ s B' := fun sl h1 ↦ by
    have hrest_lt : binSize s (binH' sl \ L) < 1 + 4 * δ := by
      have hhuge : ∀ j ∈ binH' sl \ L, 1 / (k : ℝ) ≤ s' j := fun j hj ↦ by
        obtain ⟨hjB, hjL⟩ := Finset.mem_sdiff.mp hj
        rcases mem_groupedItemsI2_iff.mp (hbinH'_sub_H' sl hjB) with hL | ⟨ψ, hψ⟩
        · exact absurd hL hjL
        · exact le_roundDownSizeI2_of_mem_firstItems hψ
      have hs'_rest_lt : binSize s' (binH' sl \ L) < 1 + 3 * δ :=
        (binSize_mono hs'_nn Finset.sdiff_subset).trans_lt (by
          rw [hbinH'_s' sl]; exact sl.1.1.itemSum_lt)
      have hcard_lt : (binH' sl \ L).card < 2 * k :=
        card_huge_lt_two_mul (by omega : 1 ≤ k) (le_refl (1 : ℝ))
          (hs'_rest_lt.trans (by
            have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
            have : 3 * δ < 1 := by
              dsimp only [δ]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
            linarith)) hhuge
      have hdiff_le : binSize s (binH' sl \ L) - binSize s' (binH' sl \ L) ≤ δ := by
        rw [binSize_def, binSize_def, ← Finset.sum_sub_distrib]
        have hterm : ∀ j ∈ binH' sl \ L, s j - s' j ≤ 1 / (k : ℝ) ^ 3 := fun j hj ↦ by
          obtain ⟨hjB, hjL⟩ := Finset.mem_sdiff.mp hj
          rcases mem_groupedItemsI2_iff.mp (hbinH'_sub_H' sl hjB) with hL | ⟨ψ, hψ⟩
          · exact absurd hL hjL
          · exact (sub_roundDownSizeI2_lt_of_mem_firstItems (by omega : 2 ≤ k) hs hψ).le
        have hsum1 : ∑ j ∈ binH' sl \ L, (s j - s' j) ≤
            ((binH' sl \ L).card : ℝ) * (1 / (k : ℝ) ^ 3) := by
          calc ∑ j ∈ binH' sl \ L, (s j - s' j)
              ≤ ∑ _j ∈ binH' sl \ L, (1 / (k : ℝ) ^ 3) := Finset.sum_le_sum hterm
            _ = ((binH' sl \ L).card : ℝ) * (1 / (k : ℝ) ^ 3) := by simp
        have h2k : ((binH' sl \ L).card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hcard_lt.le
        have hbound : (2 * (k : ℝ)) * (1 / (k : ℝ) ^ 3) ≤ δ := by
          have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
          have hk2 : 4 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have hk3 : 2 * (k : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
            rw [pow_succ]; nlinarith
          dsimp only [δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact hsum1.trans ((mul_le_mul_of_nonneg_right h2k (by positivity)).trans hbound)
      linarith
    have hL_lt : ∀ j ∈ binH' sl ∩ L, s j < δ := fun j hj ↦ by
      have hj_nh := mem_nonHugeFinset_iff.mp
        (largeFinset_subset_nonHugeFinset invEps k s β (Finset.mem_inter.mp hj).2)
      rwa [isHuge_iff, not_le] at hj_nh
    have hδ_le_Δ : δ ≤ (1 + Δ) - 1 := by
      have h14 : δ ≤ 4 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hrest_sum_lt : ∑ j ∈ binH' sl \ L, s j < 1 + Δ := by
      rw [← binSize_def]
      have h4δ : 4 * δ = 4 / (k : ℝ) := by dsimp only [δ]; rw [mul_one_div]
      linarith
    have h1_sum : 1 ≤ ∑ j ∈ binH' sl, s j := by rwa [← binSize_def]
    obtain ⟨B', hB'sub, _, hB'1, hB'hi⟩ :=
      trimLargeItems s (binH' sl) L (1 + Δ) δ hL_lt hrest_sum_lt h1_sum hδ_le_Δ
    exact ⟨B', hB'sub, isNearExactBin_iff.mpr ⟨by simpa [binSize_def] using hB'1,
      by simpa [binSize_def] using hB'hi⟩⟩
  let finalBin : Slot → Finset (Fin n) := fun sl ↦
    if h : binSize s (binH' sl) < 1 then binH' sl ∪ addS sl ∪ addM sl
    else (hnosand_trim sl (not_lt.mp h)).choose
  have hfb_sub : ∀ sl, finalBin sl ⊆ U₂ := fun sl ↦ by
    dsimp only [finalBin]; by_cases h : binSize s (binH' sl) < 1
    · rw [dite_eq_left h]
      have hsl : sl ∈ remSlots :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨hS_sl, hM_sl, _⟩ := hadd_spec sl hsl
      exact Finset.union_subset (Finset.union_subset ((hbinH'_sub_H' sl).trans hH'_sub_U)
        (hS_sl.trans hS_sub_U)) (hM_sl.trans hM_sub_U)
    · rw [dite_eq_right h]
      exact (hnosand_trim sl (not_lt.mp h)).choose_spec.1.trans
        ((hbinH'_sub_H' sl).trans hH'_sub_U)
  have hfb_good : ∀ sl, IsNearExactBin Δ s (finalBin sl) := fun sl ↦ by
    dsimp only [finalBin]; by_cases h : binSize s (binH' sl) < 1
    · rw [dite_eq_left h]
      have hsl : sl ∈ remSlots :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨hS_sl, hM_sl, h1, hhi⟩ := hadd_spec sl hsl
      have hd1 : Disjoint (binH' sl) (addS sl) := Disjoint.mono_right hS_sl (hdisj_H'_SM sl).1
      have hd2 : Disjoint (binH' sl ∪ addS sl) (addM sl) := Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_right hM_sl (hdisj_H'_SM sl).2,
          Disjoint.mono hS_sl hM_sl (disjoint_medFinset_smallFinset invEps k s β).symm⟩
      rw [isNearExactBin_iff, binSize_union_disjoint s hd2, binSize_union_disjoint s hd1]
      have h14 : (1 : ℝ) / (k : ℝ) ≤ 4 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact ⟨h1, hhi.trans_le (by linarith)⟩
    · rw [dite_eq_right h]; exact (hnosand_trim sl (not_lt.mp h)).choose_spec.2
  have hfb_part_sub : ∀ sl,
      finalBin sl ⊆ binH' sl ∪ (if sl ∈ remSlots then addS sl ∪ addM sl else ∅) :=
    fun sl ↦ by
      dsimp only [finalBin]; by_cases h : binSize s (binH' sl) < 1
      · have hsl : sl ∈ remSlots :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [dite_eq_left h, ite_eq_left hsl, Finset.union_assoc]
      · rw [dite_eq_right h]
        exact (hnosand_trim sl (not_lt.mp h)).choose_spec.1.trans Finset.subset_union_left
  have hfb_disj : Pairwise fun sl₁ sl₂ ↦ Disjoint (finalBin sl₁) (finalBin sl₂) :=
    fun sl₁ sl₂ hne ↦ by
      refine Disjoint.mono (hfb_part_sub sl₁) (hfb_part_sub sl₂) ?_
      have hdisj_aux : ∀ (a b : Slot), Disjoint (binH' a)
          (if b ∈ remSlots then addS b ∪ addM b else ∅) := fun a b ↦ by
        by_cases hb : b ∈ remSlots
        · rw [ite_eq_left hb]
          obtain ⟨hS_b, hM_b, _⟩ := hadd_spec b hb
          exact Finset.disjoint_union_right.mpr
            ⟨Disjoint.mono_right hS_b (hdisj_H'_SM a).1,
              Disjoint.mono_right hM_b (hdisj_H'_SM a).2⟩
        · rw [ite_eq_right hb]; exact Finset.disjoint_empty_right _
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨hbinH'_disj hne, hdisj_aux sl₁ sl₂⟩, Finset.disjoint_union_right.mpr
        ⟨(hdisj_aux sl₂ sl₁).symm, ?_⟩⟩
      by_cases h1 : sl₁ ∈ remSlots <;> by_cases h2 : sl₂ ∈ remSlots
      · rw [ite_eq_left h1, ite_eq_left h2]
        obtain ⟨hS1, hM1, _⟩ := hadd_spec sl₁ h1
        obtain ⟨hS2, hM2, _⟩ := hadd_spec sl₂ h2
        obtain ⟨hdS, hdM⟩ := hadd_disj sl₁ h1 sl₂ h2 hne
        have hdSM := (disjoint_medFinset_smallFinset invEps k s β).symm
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdS, Disjoint.mono hS1 hM2 hdSM⟩,
            Finset.disjoint_union_right.mpr ⟨(Disjoint.mono hS2 hM1 hdSM).symm, hdM⟩⟩
      · rw [ite_eq_right h2]; exact Finset.disjoint_empty_right _
      · rw [ite_eq_right h1]; exact Finset.disjoint_empty_left _
      · rw [ite_eq_right h1]; exact Finset.disjoint_empty_left _
  let col : Fin n → Slot ⊕ Fin n := fun j ↦
    if h : ∃ sl : Slot, j ∈ finalBin sl then Sum.inl h.choose else Sum.inr j
  let P_out : Finpartition U₂ := subpartitionOfColoring U₂ col
  refine ⟨P_out, ?_⟩
  have hmaps : Set.MapsTo finalBin ((Finset.univ : Finset Slot) : Set Slot)
      (P_out.parts.filter (IsNearExactBin Δ s) : Set (Finset (Fin n))) := fun sl _ ↦ by
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨(mem_parts_subpartitionOfColoring_iff U₂ col (finalBin sl)).mpr
        ⟨?_, Sum.inl sl, fun j ↦ ?_⟩, hfb_good sl⟩
    · by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have h1 := (isNearExactBin_iff.mp (hfb_good sl)).1; rw [hmt, binSize_empty] at h1; linarith
    · constructor
      · intro hj; refine ⟨hfb_sub sl hj, ?_⟩
        have hex : ∃ sl', j ∈ finalBin sl' := ⟨sl, hj⟩
        dsimp only [col]; rw [dite_eq_left hex, Sum.inl.injEq]
        by_contra hne; exact Finset.disjoint_left.mp (hfb_disj hne) hex.choose_spec hj
      · rintro ⟨_, hcol⟩; dsimp only [col] at hcol
        by_cases hex : ∃ sl', j ∈ finalBin sl'
        · rw [dite_eq_left hex, Sum.inl.injEq] at hcol; exact hcol ▸ hex.choose_spec
        · rw [dite_eq_right hex] at hcol; cases hcol
  have hinj : Set.InjOn finalBin ((Finset.univ : Finset Slot) : Set Slot) :=
    fun sl₁ _ sl₂ _ heq ↦ by
    have hne : (finalBin sl₁).Nonempty := by
      by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have h1 := (isNearExactBin_iff.mp (hfb_good sl₁)).1; rw [hmt, binSize_empty] at h1; linarith
    obtain ⟨j, hj⟩ := hne
    by_contra hne_sl; exact Finset.disjoint_left.mp (hfb_disj hne_sl) hj (heq ▸ hj)
  have hcard_le := Finset.card_le_card_of_injOn finalBin hmaps hinj
  rw [Finset.card_univ, Fintype.card_sigma, Finset.sum_coe_sort_eq_attach] at hcard_le
  simp only [Fintype.card_fin] at hcard_le
  rw [Finset.sum_attach (unitConfigsI2 sType ν δ) xInt] at hcard_le
  rwa [nebcRewardOnU2_eq_card_filter]

/-- Explicit repacked partition of `subproblemI2Set k s cert` induced by an integer feasible
configuration solution `xInt`. -/
noncomputable def repackI2OfConfigSol {invEps k n : ℕ} (hk : 4 ≤ k) {Δ : ℝ}
    (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ)
    (xInt : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)) → ℕ)
    (hitems : ∀ i,
      (∑ c : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
          (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), c.counts i * xInt c) ≤
        nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β i)
    (hsand : (∑ c ∈ unitConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)),
        c.sandSpace * (xInt c : ℝ)) ≤ binSize s (smallFinset invEps k s β))
    (hbeta : (∑ c ∈ sandConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), xInt c) ≤ β) :
    Finpartition (subproblemI2Set k s cert) :=
  (exists_repackI2_of_configSol hk hδΔ hs cert β xInt hitems hsand hbeta).choose

/-- **Lemma 7 (`lingroup2a`, `GRBC_arxiv.tex` lines 314–329)**: `repackI2OfConfigSol` packs all
items of `subproblemI2Set k s cert` with near-exact covered reward at least
`∑ c ∈ unitConfigsI2, xInt c`. -/
theorem lingroup2a_constructive {invEps k n : ℕ} (hk : 4 ≤ k) {Δ : ℝ} (hδΔ : 4 / (k : ℝ) ≤ Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k) (β : ℕ)
    (xInt : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)) → ℕ)
    (hitems : ∀ i,
      (∑ c : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
          (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), c.counts i * xInt c) ≤
        nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β i)
    (hsand : (∑ c ∈ unitConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)),
        c.sandSpace * (xInt c : ℝ)) ≤ binSize s (smallFinset invEps k s β))
    (hbeta : (∑ c ∈ sandConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), xInt c) ≤ β) :
    (∑ c ∈ unitConfigsI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)), xInt c) ≤
      nebcRewardOnU2 Δ s (repackI2OfConfigSol hk hδΔ hs cert β xInt hitems hsand hbeta) :=
  (exists_repackI2_of_configSol hk hδΔ hs cert β xInt hitems hsand hbeta).choose_spec

end Lemma7Lingroup2a

section SubproblemI2Solver

/-- Basic optimal primal solution to the $I_2$ configuration LP with support size `≤ m + 2`. -/
noncomputable def basicOptPrimalI2 (invEps k : ℕ) {n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ) :
    BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)) → ℝ :=
  (exists_basicOptimal_I2_primal
    (fun i ↦ (sTypeI2_pos s hs (fun ψ ↦ (cert ψ).2) β i).le)
    (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ))
    (binSize_nonneg (fun x ↦ (isValidSizes_iff.mp hs x).1.le) (smallFinset invEps k s β))
    (Nat.cast_nonneg β)).choose

theorem basicOptPrimalI2_def (invEps k : ℕ) {n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ) :
    basicOptPrimalI2 invEps k hs cert β =
      (exists_basicOptimal_I2_primal
        (fun i ↦ (sTypeI2_pos s hs (fun ψ ↦ (cert ψ).2) β i).le)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ))
        (binSize_nonneg (fun x ↦ (isValidSizes_iff.mp hs x).1.le) (smallFinset invEps k s β))
        (Nat.cast_nonneg β)).choose := by rfl

theorem basicOptPrimalI2_spec (invEps k : ℕ) {n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ) :
    let u := fun ψ ↦ (cert ψ).2
    let sType := sTypeI2 invEps k s u β
    let ν := nuI2 invEps k s u β
    LinearProgramming.IsIneqDualOptimal (lpMatrixI2 sType ν (1 / (k : ℝ)))
      (lpRHS_I2 sType ν (1 / (k : ℝ)))
      (lpObjI2 ν (binSize s (smallFinset invEps k s β)) (β : ℝ))
      (basicOptPrimalI2 invEps k hs cert β) ∧
    (LinearProgramming.posCoords (basicOptPrimalI2 invEps k hs cert β)).card ≤
      (distinctSizesI2 invEps k s u β).card + 2 :=
  (exists_basicOptimal_I2_primal
    (fun i ↦ (sTypeI2_pos s hs (fun ψ ↦ (cert ψ).2) β i).le)
    (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ))
    (binSize_nonneg (fun x ↦ (isValidSizes_iff.mp hs x).1.le) (smallFinset invEps k s β))
    (Nat.cast_nonneg β)).choose_spec

private theorem floor_isIneqDualFeasible_I2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    {sS : ℝ} {β : ℕ} {xStar : BinConfigI2 sType ν δ → ℝ}
    (hx : LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ)
      (lpObjI2 ν sS (β : ℝ)) xStar) :
    let xInt : BinConfigI2 sType ν δ → ℕ := fun c ↦ Nat.floor (xStar c)
    (∀ i, (∑ c : BinConfigI2 sType ν δ, c.counts i * xInt c) ≤ ν i) ∧
    (∑ c ∈ unitConfigsI2 sType ν δ, c.sandSpace * (xInt c : ℝ)) ≤ sS ∧
    (∑ c ∈ sandConfigsI2 sType ν δ, xInt c) ≤ β := by
  intro xInt
  have hle : ∀ c, (xInt c : ℝ) ≤ xStar c := fun c ↦ Nat.floor_le (hx.nonneg c)
  have hfeas : LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ)
      (lpObjI2 ν sS (β : ℝ)) (fun c ↦ (xInt c : ℝ)) := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    exact ⟨fun v ↦ (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hle c) (lpMatrixI2_nonneg sType ν δ c v)).trans (hx.le v),
      fun c ↦ Nat.cast_nonneg _⟩
  obtain ⟨hi, hs, hb, _⟩ := (isIneqDualFeasible_lpMatrixI2_iff sType ν δ sS (β : ℝ) _).mp hfeas
  refine ⟨fun i ↦ ?_, hs, ?_⟩
  · have hi' : ((∑ c : BinConfigI2 sType ν δ, c.counts i * xInt c : ℕ) : ℝ) ≤ (ν i : ℝ) := by
      push_cast; exact hi i
    exact Nat.cast_le (α := ℝ).mp hi'
  · have hb' : ((∑ c ∈ sandConfigsI2 sType ν δ, xInt c : ℕ) : ℝ) ≤ (β : ℝ) := by
      push_cast; exact hb
    exact Nat.cast_le (α := ℝ).mp hb'

/-- Subproblem $I_2$ solver applied to any primal feasible configuration LP solution `xStar`,
via coordinatewise `Nat.floor` rounding and `repackI2OfConfigSol`. -/
noncomputable def solveSubproblemI2OfPrimal (invEps k : ℕ) (hk : 4 ≤ k) {n : ℕ} {Δ : ℝ}
    (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ)
    (xStar : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)) → ℝ)
    (hxStar : LinearProgramming.IsIneqDualFeasible
      (lpMatrixI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)))
      (lpObjI2 (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (binSize s (smallFinset invEps k s β)) (β : ℝ)) xStar) :
    Finpartition (subproblemI2Set k s cert) :=
  let h := floor_isIneqDualFeasible_I2 _ _ _ hxStar
  repackI2OfConfigSol hk hδΔ hs cert β (fun c ↦ Nat.floor (xStar c)) h.1 h.2.1 h.2.2

theorem solveSubproblemI2OfPrimal_def (invEps k : ℕ) (hk : 4 ≤ k) {n : ℕ} {Δ : ℝ}
    (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ)
    (xStar : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)) → ℝ)
    (hxStar : LinearProgramming.IsIneqDualFeasible
      (lpMatrixI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (1 / (k : ℝ)))
      (lpObjI2 (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (binSize s (smallFinset invEps k s β)) (β : ℝ)) xStar) :
    ∀ hitems hsand hbeta,
      solveSubproblemI2OfPrimal invEps k hk hδΔ hs cert β xStar hxStar =
        repackI2OfConfigSol hk hδΔ hs cert β (fun c ↦ Nat.floor (xStar c))
          hitems hsand hbeta :=
  fun _ _ _ ↦ rfl

/-- End-to-end subproblem $I_2$ solver parameterized by `β`: floors `basicOptPrimalI2` and
repacks via Lemma 7 (`repackI2OfConfigSol`). -/
noncomputable def solveSubproblemI2 (invEps k : ℕ) (hk : 4 ≤ k) {n : ℕ} {Δ : ℝ}
    (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ) : Finpartition (subproblemI2Set k s cert) :=
  solveSubproblemI2OfPrimal invEps k hk hδΔ hs cert β (basicOptPrimalI2 invEps k hs cert β)
    (basicOptPrimalI2_spec invEps k hs cert β).1.isIneqDualFeasible

theorem solveSubproblemI2_def (invEps k : ℕ) (hk : 4 ≤ k) {n : ℕ} {Δ : ℝ}
    (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (β : ℕ) :
    solveSubproblemI2 invEps k hk hδΔ hs cert β =
      solveSubproblemI2OfPrimal invEps k hk hδΔ hs cert β (basicOptPrimalI2 invEps k hs cert β)
        (basicOptPrimalI2_spec invEps k hs cert β).1.isIneqDualFeasible := by rfl

/-- **Lemma 11 (`GRBC_arxiv.tex` lines 399–412, general approximate primal version)**: for any
primal feasible basic vector `xStar` achieving at least `(1 - ε)` of every feasible primal
objective, `solveSubproblemI2OfPrimal` achieves at least
`(1 - 3 * ε) * (1 - ε) * rewardI2 k s P - invEps ^ 2 * k ^ 4 - 3`. -/
theorem subproblemI2_approx_of_approxPrimal {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {Δ : ℝ} (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    (P : Finpartition (subproblemI2Set k s cert))
    (hP : HasCertHalfI2 k s cert P) (hcan : IsCanonicalI2Partition k s P)
    {xStar : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)) → ℝ}
    (hxStar : LinearProgramming.IsIneqDualFeasible
      (lpMatrixI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)))
      (lpObjI2 (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (binSize s (smallFinset invEps k s (nonHugeGoodCountI2 k s P)))
        ((nonHugeGoodCountI2 k s P : ℕ) : ℝ)) xStar)
    (hcard : (LinearProgramming.posCoords xStar).card ≤
      (distinctSizesI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)).card + 2)
    (happrox : ∀ x, LinearProgramming.IsIneqDualFeasible
      (lpMatrixI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)))
      (lpObjI2 (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (binSize s (smallFinset invEps k s (nonHugeGoodCountI2 k s P)))
        ((nonHugeGoodCountI2 k s P : ℕ) : ℝ)) x →
      (1 - 1 / (invEps : ℝ)) *
        (lpRHS_I2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
          (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)) ⬝ᵥ x) ≤
        lpRHS_I2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
          (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)) ⬝ᵥ
          xStar) :
    (1 - 3 * (1 / (invEps : ℝ))) * (1 - 1 / (invEps : ℝ)) * (rewardI2 k s P : ℝ) -
        ((invEps ^ 2 * k ^ 4 : ℕ) : ℝ) - 3 ≤
      (nebcRewardOnU2 Δ s
        (solveSubproblemI2OfPrimal invEps k hk hδΔ hs cert (nonHugeGoodCountI2 k s P)
          xStar hxStar) : ℝ) := by
  let β := nonHugeGoodCountI2 k s P
  let u := fun ψ ↦ (cert ψ).2
  let sType := sTypeI2 invEps k s u β
  let ν := nuI2 invEps k s u β
  let δ : ℝ := 1 / (k : ℝ)
  let ε : ℝ := 1 / (invEps : ℝ)
  let m := (distinctSizesI2 invEps k s u β).card
  obtain ⟨b, cfg, hitems, hsand, hbeta, hpack⟩ := lingroup2 he hk hs cert hcert P hP hcan
  have h10 := one_sub_eps_mul_packing_le_approx_primal cfg hitems hsand hbeta happrox
  have h11 := (floor_basicOptimal_I2_bound sType ν δ hxStar hcard).2
  rw [lpRHS_I2_dotProduct_eq_sum, lpRHS_I2_dotProduct_eq_sum] at h11
  have hfl := floor_isIneqDualFeasible_I2 sType ν δ hxStar
  have h7 : ((∑ c ∈ unitConfigsI2 sType ν δ, Nat.floor (xStar c) : ℕ) : ℝ) ≤
      (nebcRewardOnU2 Δ s
        (solveSubproblemI2OfPrimal invEps k hk hδΔ hs cert β xStar hxStar) : ℝ) := by
    rw [solveSubproblemI2OfPrimal_def _ _ _ _ _ _ _ _ _ hfl.1 hfl.2.1 hfl.2.2]
    exact_mod_cast lingroup2a_constructive hk hδΔ hs cert β
      (fun c ↦ Nat.floor (xStar c)) hfl.1 hfl.2.1 hfl.2.2
  have hm_le : (m : ℝ) ≤ ((invEps ^ 2 * k ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast card_distinctSizesI2_le (by omega) (by omega) s u β
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 := by
    dsimp only [ε]; rw [one_div_le (by positivity) zero_lt_one, one_div_one]
    exact_mod_cast (by omega : 1 ≤ invEps)
  have hmul : (1 - ε) * ((1 - 3 * ε) * (rewardI2 k s P : ℝ) - 1) ≤
      (1 - ε) * ∑ j : Fin b, lpRHS_I2 sType ν δ (cfg j) :=
    mul_le_mul_of_nonneg_left hpack (sub_nonneg.mpr hε_le)
  have hprod : (1 - 3 * ε) * (1 - ε) * (rewardI2 k s P : ℝ) - 1 ≤
      (1 - ε) * ((1 - 3 * ε) * (rewardI2 k s P : ℝ) - 1) := by
    have hexp : (1 - ε) * ((1 - 3 * ε) * (rewardI2 k s P : ℝ) - 1) =
        (1 - 3 * ε) * (1 - ε) * (rewardI2 k s P : ℝ) - 1 + ε := by ring
    linarith
  push_cast at h7
  dsimp only [β, u, sType, ν, ε, δ] at h10 h11 h7 hmul hprod hε_nn
  linarith

/-- **Lemma 11 via `SeparationOracle`**: when `approxSepOracle` succeeds (`none`) on a nonnegative
dual vector `(yTilde, z₁, z₂)` whose objective is at most `lpRHS_I2 ⬝ᵥ xStar`,
`solveSubproblemI2OfPrimal` satisfies the full Lemma 11 guarantee. -/
theorem subproblemI2_approx_of_approxSepOracle {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {Δ : ℝ} (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    (P : Finpartition (subproblemI2Set k s cert))
    (hP : HasCertHalfI2 k s cert P) (hcan : IsCanonicalI2Partition k s P)
    {xStar : BinConfigI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)) → ℝ}
    (hxStar : LinearProgramming.IsIneqDualFeasible
      (lpMatrixI2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)))
      (lpObjI2 (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (binSize s (smallFinset invEps k s (nonHugeGoodCountI2 k s P)))
        ((nonHugeGoodCountI2 k s P : ℕ) : ℝ)) xStar)
    (hcard : (LinearProgramming.posCoords xStar).card ≤
      (distinctSizesI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)).card + 2)
    {yTilde : Fin (distinctSizesI2 invEps k s (fun ψ ↦ (cert ψ).2)
      (nonHugeGoodCountI2 k s P)).card → ℝ}
    (hyTilde : ∀ i, 0 ≤ yTilde i) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hnone : approxSepOracle n invEps k
      (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
      (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
      (1 / (k : ℝ)) yTilde z₁ z₂ = none)
    (hgap : lpObjI2 (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (binSize s (smallFinset invEps k s (nonHugeGoodCountI2 k s P)))
        ((nonHugeGoodCountI2 k s P : ℕ) : ℝ) ⬝ᵥ packDualVar yTilde z₁ z₂ ≤
      lpRHS_I2 (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P))
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) (nonHugeGoodCountI2 k s P)) (1 / (k : ℝ)) ⬝ᵥ xStar) :
    (1 - 3 * (1 / (invEps : ℝ))) * (1 - 1 / (invEps : ℝ)) * (rewardI2 k s P : ℝ) -
        ((invEps ^ 2 * k ^ 4 : ℕ) : ℝ) - 3 ≤
      (nebcRewardOnU2 Δ s
        (solveSubproblemI2OfPrimal invEps k hk hδΔ hs cert (nonHugeGoodCountI2 k s P)
          xStar hxStar) : ℝ) := by
  let β := nonHugeGoodCountI2 k s P
  let u := fun ψ ↦ (cert ψ).2
  let sType := sTypeI2 invEps k s u β
  let ν := nuI2 invEps k s u β
  let δ : ℝ := 1 / (k : ℝ)
  let ε : ℝ := 1 / (invEps : ℝ)
  have hνsum : (∑ i, ν i) ≤ max n 1 := (sum_nuI2_le invEps k s u β).trans (le_max_left n 1)
  have hs_nn : ∀ i, 0 ≤ sType i := fun i ↦ (sTypeI2_pos s hs u β i).le
  have happrox : ∀ x, LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ)
      (lpObjI2 ν (binSize s (smallFinset invEps k s β)) (β : ℝ)) x →
      (1 - ε) * (lpRHS_I2 sType ν δ ⬝ᵥ x) ≤ lpRHS_I2 sType ν δ ⬝ᵥ xStar := fun x hx ↦ by
    have hweak := primalObj_le_one_add_eps_mul_dualObj_of_approxSepOracle_none (by omega)
      (by omega) hs_nn hνsum rfl hyTilde hz₁ hz₂ hnone hx
    have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
    have hε_le : ε ≤ 1 := by
      dsimp only [ε]; rw [one_div_le (by positivity) zero_lt_one, one_div_one]
      exact_mod_cast (by omega : 1 ≤ invEps)
    have hdual_nn : 0 ≤ lpObjI2 ν (binSize s (smallFinset invEps k s β)) (β : ℝ) ⬝ᵥ
        packDualVar yTilde z₁ z₂ := by
      rw [lpObjI2_dotProduct_packDualVar]
      refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hyTilde i))
        (mul_nonneg (binSize_nonneg (fun j ↦ (isValidSizes_iff.mp hs j).1.le) _) hz₁))
        (mul_nonneg (Nat.cast_nonneg _) hz₂)
    have hmul : (1 - ε) * (lpRHS_I2 sType ν δ ⬝ᵥ x) ≤
        (1 - ε ^ 2) * (lpObjI2 ν (binSize s (smallFinset invEps k s β)) (β : ℝ) ⬝ᵥ
          packDualVar yTilde z₁ z₂) := by
      have h1 := mul_le_mul_of_nonneg_left hweak (sub_nonneg.mpr hε_le)
      linarith
    have hle1 : (1 - ε ^ 2) * (lpObjI2 ν (binSize s (smallFinset invEps k s β)) (β : ℝ) ⬝ᵥ
          packDualVar yTilde z₁ z₂) ≤
        lpObjI2 ν (binSize s (smallFinset invEps k s β)) (β : ℝ) ⬝ᵥ packDualVar yTilde z₁ z₂ := by
      nlinarith [sq_nonneg ε]
    exact hmul.trans (hle1.trans hgap)
  exact subproblemI2_approx_of_approxPrimal he hk hδΔ hs cert hcert P hP hcan hxStar hcard happrox

/-- **Lemma 11 (`GRBC_arxiv.tex` lines 401–412)**: on any canonical partition `P` satisfying
`HasCertHalfI2` with `β = nonHugeGoodCountI2 k s P`, `solveSubproblemI2` achieves at least
`(1 - 3 * ε) * (1 - ε) * rewardI2 k s P - invEps ^ 2 * k ^ 4 - 3`. -/
theorem subproblemI2_approx {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {Δ : ℝ} (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    (P : Finpartition (subproblemI2Set k s cert))
    (hP : HasCertHalfI2 k s cert P) (hcan : IsCanonicalI2Partition k s P) :
    (1 - 3 * (1 / (invEps : ℝ))) * (1 - 1 / (invEps : ℝ)) * (rewardI2 k s P : ℝ) -
        ((invEps ^ 2 * k ^ 4 : ℕ) : ℝ) - 3 ≤
      (nebcRewardOnU2 Δ s
        (solveSubproblemI2 invEps k hk hδΔ hs cert (nonHugeGoodCountI2 k s P)) : ℝ) := by
  have hspec := basicOptPrimalI2_spec invEps k hs cert (nonHugeGoodCountI2 k s P)
  rw [solveSubproblemI2_def]
  refine subproblemI2_approx_of_approxPrimal he hk hδΔ hs cert hcert P hP hcan
    hspec.1.isIneqDualFeasible hspec.2 fun x hx ↦ ?_
  have hopt := hspec.1.dotProduct_le hx
  have hx_nn : 0 ≤ lpRHS_I2 _ _ _ ⬝ᵥ x := by
    rw [lpRHS_I2_dotProduct_eq_sum]
    exact Finset.sum_nonneg fun c _ ↦ hx.nonneg c
  have hε_nn : 0 ≤ 1 / (invEps : ℝ) := by positivity
  nlinarith

/-- **Full Section 5 guarantee with guessing (`GRBC_arxiv.tex` line 299 + Lemma 11)**: for ANY
partition `P` of `subproblemI2Set k s cert` satisfying `HasCertHalfI2` (not necessarily canonical),
there exists `β ≤ n` such that `solveSubproblemI2 invEps k hk hδΔ hs cert β` achieves at least
`(1 - 3 * ε) * (1 - ε) * rewardI2 k s P - invEps ^ 2 * k ^ 4 - 3`. -/
theorem exists_subproblemI2_approx {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {Δ : ℝ} (hδΔ : 4 / (k : ℝ) ≤ Δ) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    (P : Finpartition (subproblemI2Set k s cert)) (hP : HasCertHalfI2 k s cert P) :
    ∃ β ≤ n,
      (1 - 3 * (1 / (invEps : ℝ))) * (1 - 1 / (invEps : ℝ)) * (rewardI2 k s P : ℝ) -
          ((invEps ^ 2 * k ^ 4 : ℕ) : ℝ) - 3 ≤
        (nebcRewardOnU2 Δ s (solveSubproblemI2 invEps k hk hδΔ hs cert β) : ℝ) := by
  obtain ⟨P_can, hcan, hP_can, hrew_le⟩ :=
    exists_canonical_I2_partition (by omega : 1 ≤ k) hs cert P hP
  refine ⟨nonHugeGoodCountI2 k s P_can, ?_, ?_⟩
  · exact (nonHugeGoodCountI2_le_card k s P_can).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  · have hbound := subproblemI2_approx he hk hδΔ hs cert hcert P_can hP_can hcan
    have hcoef : 0 ≤ (1 - 3 * (1 / (invEps : ℝ))) * (1 - 1 / (invEps : ℝ)) := by
      have h1 : 3 * (1 / (invEps : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast (by omega : 3 ≤ invEps)
      have h2 : 1 / (invEps : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ invEps)
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    have hrew_r : (rewardI2 k s P : ℝ) ≤ (rewardI2 k s P_can : ℝ) := by exact_mod_cast hrew_le
    nlinarith

end SubproblemI2Solver

end Papers.arxiv_2202_10904
