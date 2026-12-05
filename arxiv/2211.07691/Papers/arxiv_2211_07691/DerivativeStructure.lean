module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.Prelims
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Structure of the Space of Partial Derivatives of a Product

Formalization of Section 3 (`sec_der_structural.tex`), Appendix B (`app_der_structural.tex`),
and the introductory Proposition and Lemma (`sec_intro.tex:185-198`) of `arXiv:2211.07691`:

- `residue_linear_combination_bound` (`sec_intro.tex:185-190`, `sec_der_structural.tex:86-99`):
  `k₀ + (k / (d - k)) * ℓ₀ ≤ k - residue_k(d₁, …, dₜ)`.
- `pderiv_prod_eq_sum_polyR` (Claim 3.2, `clm:ders-as-rs`, `sec_der_structural.tex:49-55`,
  `app_der_structural.tex:3-13`).
- `polyR_eq_polyU_sub_sum` (Claim 3.3, `clm:cx`, `sec_der_structural.tex:77-82`,
  `app_der_structural.tex:15-29`).
- `span_pderivSet_prod_le` (Lemma 3.1, `lem:pdspace` / `lem:der-structure`,
  `sec_der_structural.tex:5-101`, and `sec_intro.tex:195-198`).
- `shiftedPartialDim_prod_le` and `affineProjPartialDim_prod_le` (Lemma 3.4,
  `lem:measure-upper-bd`, `sec_der_structural.tex:105-137`, `app_der_structural.tex:31-42`).
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial

variable {K : Type*} [Field K]

/-! ### Introductory Proposition: Residue bound on `(k₀, ℓ₀)` -/

/-- **Introductory Proposition** (`sec_intro.tex:185-190`, `sec_der_structural.tex:86-99`):
given degrees `ds : Fin t → ℕ` summing to `d > k`, and derivative counts `ks : Fin t → ℕ`
summing to `k`, let `S = { i | d * ks i ≤ k * ds i }`, `k₀ = ∑ i ∈ S, ks i`, and
`ℓ₀ = ∑ i ∈ Sᶜ, (ds i - ks i)`. Assuming `∀ i ∈ Sᶜ, ks i ≤ ds i`, we have
`k₀ ≤ k`, `ℓ₀ ≤ d - k`, and `k₀ + (k / (d - k)) * ℓ₀ ≤ k - residue_k(ds)`. -/
theorem residue_linear_combination_bound {t k : ℕ} {ds ks : Fin t → ℕ}
    (hkd : k < ∑ i, ds i) (hks : ∑ i, ks i = k)
    (hkle : ∀ i, (∑ j, ds j) * ks i > k * ds i → ks i ≤ ds i) :
    let d := ∑ j, ds j
    let S := Finset.univ.filter fun i : Fin t => d * ks i ≤ k * ds i
    let k₀ := ∑ i ∈ S, ks i
    let ℓ₀ := ∑ i ∈ Sᶜ, (ds i - ks i)
    k₀ ≤ k ∧ ℓ₀ ≤ d - k ∧
      (k₀ : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - residue k ds := by
  classical
  dsimp only
  set d := ∑ j, ds j with hd_def
  set S := Finset.univ.filter fun i : Fin t => d * ks i ≤ k * ds i
  set k₀ := ∑ i ∈ S, ks i
  set ℓ₀ := ∑ i ∈ Sᶜ, (ds i - ks i)
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le k) hkd
  have hdR_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hdk_pos : 0 < d - k := Nat.sub_pos_of_lt hkd
  have hdkR_pos : (0 : ℝ) < (d - k : ℕ) := by exact_mod_cast hdk_pos
  have hle_S : ∀ i ∈ S, ks i ≤ ds i := by
    intro i hi
    have h1 : d * ks i ≤ k * ds i := (Finset.mem_filter.mp hi).2
    have h2 : k * ds i ≤ d * ds i := Nat.mul_le_mul_right _ hkd.le
    exact Nat.le_of_mul_le_mul_left (h1.trans h2) hd_pos
  have hle_Sc : ∀ i ∈ Sᶜ, ks i ≤ ds i := by
    intro i hi
    have hnot : ¬ (d * ks i ≤ k * ds i) := by
      simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
    exact hkle i (Nat.lt_of_not_ge hnot)
  have hle_all : ∀ i : Fin t, ks i ≤ ds i := fun i =>
    if h : i ∈ S then hle_S i h else hle_Sc i (Finset.mem_compl.mpr h)
  have hk₀_le : k₀ ≤ k := by
    rw [← hks]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hℓ₀_le : ℓ₀ ≤ d - k := by
    have hsum_all : ∑ i : Fin t, (ds i - ks i) = d - k := by
      have h1 : ∑ i : Fin t, ((ds i - ks i) + ks i) = d := by
        calc ∑ i : Fin t, ((ds i - ks i) + ks i) = ∑ i : Fin t, ds i :=
              Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle_all i)
          _ = d := rfl
      rw [Finset.sum_add_distrib, hks] at h1
      omega
    rw [← hsum_all]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  refine ⟨hk₀_le, hℓ₀_le, ?_⟩
  have hres := residue_le_half_sum_abs k ds (fun i => (ks i : ℤ))
  -- Compute `k - k₀ - (k / (d - k)) * ℓ₀`.
  have hk_split : (k : ℝ) - (k₀ : ℝ) = ∑ i ∈ Sᶜ, (ks i : ℝ) := by
    have h1 : k₀ + ∑ i ∈ Sᶜ, ks i = k := by
      rw [← hks]; exact Finset.sum_add_sum_compl S ks
    have h1R : (k₀ : ℝ) + ∑ i ∈ Sᶜ, (ks i : ℝ) = (k : ℝ) := by exact_mod_cast h1
    linarith
  have hℓ₀_cast : (ℓ₀ : ℝ) = ∑ i ∈ Sᶜ, ((ds i : ℝ) - (ks i : ℝ)) := by
    simp only [ℓ₀, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Nat.cast_sub (hle_Sc i hi)
  have hdkR : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hkd.le
  have hstep1 :
      (k : ℝ) - (k₀ : ℝ) - (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) =
        ((d : ℝ) / ((d - k : ℕ) : ℝ)) *
          ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) := by
    rw [hk_split, hℓ₀_cast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdkR]
    have hdk_ne : (d : ℝ) - (k : ℝ) ≠ 0 := by rw [← hdkR]; exact hdkR_pos.ne'
    field_simp [hdR_pos.ne', hdk_ne]
    ring
  have hSc_pos : ∀ i ∈ Sᶜ, 0 ≤ (ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ) := by
    intro i hi
    have hnot : ¬ (d * ks i ≤ k * ds i) := by
      simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
    have hlt : k * ds i < d * ks i := Nat.lt_of_not_ge hnot
    have hltR : (k : ℝ) * (ds i : ℝ) < (d : ℝ) * (ks i : ℝ) := by exact_mod_cast hlt
    have hdiv : (k : ℝ) / (d : ℝ) * (ds i : ℝ) < (ks i : ℝ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdR_pos]; linarith
    linarith
  have hS_nonpos : ∀ i ∈ S, (ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ) ≤ 0 := by
    intro i hi
    have hle : d * ks i ≤ k * ds i := (Finset.mem_filter.mp hi).2
    have hleR : (d : ℝ) * (ks i : ℝ) ≤ (k : ℝ) * (ds i : ℝ) := by exact_mod_cast hle
    have hdiv : (ks i : ℝ) ≤ (k : ℝ) / (d : ℝ) * (ds i : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdR_pos]; linarith
    linarith
  have hsum_zero : ∑ i : Fin t, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : Fin t, (ks i : ℝ) = (k : ℝ) := by exact_mod_cast hks
    have h2 : ∑ i : Fin t, (ds i : ℝ) = (d : ℝ) := by exact_mod_cast hd_def.symm
    rw [h1, h2, div_mul_cancel₀ _ hdR_pos.ne', sub_self]
  have hhalf_abs :
      ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) =
        (1 / 2 : ℝ) * ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| := by
    have hsplit :
        ∑ i ∈ S, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) +
          ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) = 0 := by
      rw [Finset.sum_add_sum_compl, hsum_zero]
    have habs_split :
        ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| =
          ∑ i ∈ S, -((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) +
            ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) := by
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => abs_of_nonpos (hS_nonpos i hi)
      · refine Finset.sum_congr rfl fun i hi => abs_of_nonneg (hSc_pos i hi)
    rw [habs_split, Finset.sum_neg_distrib]
    linarith
  have hd_ge_dk : (1 : ℝ) ≤ (d : ℝ) / ((d - k : ℕ) : ℝ) := by
    rw [one_le_div hdkR_pos, hdkR]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsum_nonneg : 0 ≤ ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) :=
    Finset.sum_nonneg hSc_pos
  have hge :
      (1 / 2 : ℝ) * ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| ≤
        (k : ℝ) - (k₀ : ℝ) - (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) := by
    rw [hstep1, ← hhalf_abs]
    nlinarith
  have hres' : residue k ds ≤
      (1 / 2 : ℝ) * ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| := by
    simpa [hd_def] using hres
  linarith

/-! ### Claims 3.2 & 3.3 and Lemma 3.1: Structure of the space of partials of a product -/

section ProductDerivativeStructure

variable {n t k : ℕ}

/-- The set of all partial maps `κtilde : Fin t → Finset (Fin k)` supported on `A : Finset (Fin t)`
taking values in `P.powerset` such that every `i ∈ A` receives strictly more than `(k / d) * ds i`
indices (`sec_der_structural.tex:40, 53, 80`). -/
noncomputable def largePartialMaps (k : ℕ) (ds : Fin t → ℕ)
    (A : Finset (Fin t)) (P : Finset (Fin k)) : Finset (Fin t → Finset (Fin k)) :=
  let _ := Classical.decEq (Fin t → Finset (Fin k))
  (Fintype.piFinset fun i : Fin t =>
    if i ∈ A then P.powerset.filter (fun s => k * ds i < (∑ j, ds j) * s.card) else {∅})

/-- The polynomial `R_{S, κtilde}` (`sec_der_structural.tex:43`, Equation (3)):
sum over all partitions `κ` of `[k]` over `[t]` extending `κtilde` on `Sᶜ` with
`|κ_i| ≤ (k / d) * d_i` for all `i ∈ S`. -/
noncomputable def polyR (k : ℕ) (ds : Fin t → ℕ) (Q : Fin t → MvPolynomial (Fin n) K)
    (μ : Fin k → Fin n) (S : Finset (Fin t)) (κtilde : Fin t → Finset (Fin k)) :
    MvPolynomial (Fin n) K :=
  let _ := Classical.decPred fun κ : Fin t → Finset (Fin k) =>
    IsFinsetPartition Finset.univ Finset.univ κ ∧
      (∀ i ∈ Sᶜ, κ i = κtilde i) ∧
      (∀ i ∈ S, (∑ j, ds j) * (κ i).card ≤ k * ds i)
  ∑ κ ∈ (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
      (fun κ =>
        IsFinsetPartition Finset.univ Finset.univ κ ∧
        (∀ i ∈ Sᶜ, κ i = κtilde i) ∧
        (∀ i ∈ S, (∑ j, ds j) * (κ i).card ≤ k * ds i)),
    ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i)

/-- The polynomial `U_{S, κtilde}` (`sec_der_structural.tex:74`):
`U_{S, κtilde} = (∂_{μ(P_S)} ∏_{i ∈ S} Q_i) * ∏_{i ∈ Sᶜ} ∂_{μ(κtilde_i)} Q_i`,
where `P_S = [k] \ ⋃_{i ∈ Sᶜ} κtilde_i`. -/
noncomputable def polyU (Q : Fin t → MvPolynomial (Fin n) K) (μ : Fin k → Fin n)
    (S : Finset (Fin t)) (κtilde : Fin t → Finset (Fin k)) :
    MvPolynomial (Fin n) K :=
  let P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
  pderivMultiset (P_S.val.map μ) (∏ i ∈ S, Q i) *
    ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)

/-- **Claim 3.2** (`clm:ders-as-rs`, `sec_der_structural.tex:49-55`,
`app_der_structural.tex:3-13`):
`∂_{μ([k])} (∏_{i ∈ [t]} Q_i) = ∑_{S ⊆ [t]} ∑_{κtilde} R_{S, κtilde}`. -/
theorem pderiv_prod_eq_sum_polyR (ds : Fin t → ℕ) (Q : Fin t → MvPolynomial (Fin n) K)
    (μ : Fin k → Fin n) :
    pderivMultiset (Finset.univ.val.map μ) (∏ i : Fin t, Q i) =
      ∑ S : Finset (Fin t),
        ∑ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
          polyR k ds Q μ S κtilde := by
  classical
  rw [pderivMultiset_finset_prod_partitions Finset.univ μ Finset.univ Q]
  set d := ∑ j, ds j with hd_def
  -- Rewrite the nested RHS sum as a sum over `Sigma` and match via bijection with partitions `κ`.
  let allParts := (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
    (IsFinsetPartition Finset.univ Finset.univ)
  let partOf : (Fin t → Finset (Fin k)) →
      Σ S : Finset (Fin t), Fin t → Finset (Fin k) :=
    fun κ =>
      let S := Finset.univ.filter fun i : Fin t => d * (κ i).card ≤ k * ds i
      ⟨S, fun i => if i ∈ Sᶜ then κ i else ∅⟩
  -- Unfold RHS into a single sum over the sigma type of valid triples `(S, κtilde, κ)`.
  simp only [polyR, ← hd_def]
  have hrhs :
      ∑ S : Finset (Fin t), ∑ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
        ∑ κ ∈ (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
          (fun κ => IsFinsetPartition Finset.univ Finset.univ κ ∧
            (∀ i ∈ Sᶜ, κ i = κtilde i) ∧ (∀ i ∈ S, d * (κ i).card ≤ k * ds i)),
          ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) =
      ∑ κ ∈ allParts, ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
    have hinner : ∀ S : Finset (Fin t), ∀ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
        (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
          (fun κ => IsFinsetPartition Finset.univ Finset.univ κ ∧
            (∀ i ∈ Sᶜ, κ i = κtilde i) ∧ (∀ i ∈ S, d * (κ i).card ≤ k * ds i)) =
        allParts.filter (fun κ => partOf κ = ⟨S, κtilde⟩) := by
      intro S κtilde hκt
      simp only [largePartialMaps, Fintype.mem_piFinset, ← hd_def] at hκt
      ext κ
      simp only [allParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hpart, hext, hle⟩
        refine ⟨⟨hsub, hpart⟩, ?_⟩
        have hS : Finset.univ.filter (fun i : Fin t => d * (κ i).card ≤ k * ds i) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            by_contra hni
            have hmem := hκt i
            have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hni
            simp only [hi', ↓reduceIte, Finset.mem_filter] at hmem
            rw [hext i hi'] at hi
            omega
          · exact hle i
        refine Sigma.ext hS ?_
        apply heq_of_eq
        funext i
        dsimp only [partOf]
        rw [hS]
        by_cases hi : i ∈ Sᶜ
        · simp only [hi, ↓reduceIte]; exact hext i hi
        · simp only [hi, ↓reduceIte]
          have hmem := hκt i
          simp only [hi, ↓reduceIte, Finset.mem_singleton] at hmem
          exact hmem.symm
      · rintro ⟨⟨hsub, hpart⟩, heq⟩
        have hS : Finset.univ.filter (fun i : Fin t => d * (κ i).card ≤ k * ds i) = S :=
          congrArg Sigma.fst heq
        have hfun : (fun i => if i ∈ Sᶜ then κ i else ∅) = κtilde := by
          have h2 := congrArg Sigma.snd heq
          dsimp only [partOf] at h2
          rw [hS] at h2
          exact h2
        refine ⟨hsub, hpart, ?_, ?_⟩
        · intro i hi
          have := congrFun hfun i
          simpa [hi] using this
        · intro i hi
          rw [← hS, Finset.mem_filter] at hi
          exact hi.2
    calc _ = ∑ S : Finset (Fin t), ∑ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
            ∑ κ ∈ allParts.filter (fun κ => partOf κ = ⟨S, κtilde⟩),
              ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
            refine Finset.sum_congr rfl fun S _ =>
              Finset.sum_congr rfl fun κtilde hκt => by rw [hinner S κtilde hκt]
      _ = ∑ p ∈ (Finset.univ : Finset (Finset (Fin t))).sigma
              (fun S => largePartialMaps k ds Sᶜ Finset.univ),
            ∑ κ ∈ allParts.filter (fun κ => partOf κ = p),
              ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
            rw [Finset.sum_sigma]
      _ = ∑ κ ∈ allParts, ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
            refine Finset.sum_fiberwise_of_maps_to (fun κ _ => ?_) _
            rw [Finset.mem_sigma]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [largePartialMaps, partOf, Fintype.mem_piFinset]
            intro i
            by_cases hi : i ∈ (Finset.univ.filter fun j : Fin t => d * (κ j).card ≤ k * ds j)ᶜ
            · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.subset_univ _, ?_⟩
              simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at hi
              exact hi
            · simp only [hi, ↓reduceIte, Finset.mem_singleton]
  exact hrhs.symm

/-- **Claim 3.3** (`clm:cx`, `sec_der_structural.tex:77-82`, `app_der_structural.tex:15-29`):
for `S ⊆ [t]` and `κtilde ∈ largePartialMaps k ds Sᶜ univ` whose blocks on `Sᶜ` are pairwise
disjoint, letting `P_S = univ \ Sᶜ.biUnion κtilde`,
`R_{S, κtilde} = U_{S, κtilde} - ∑_{T ⊊ S} ∑_{κ''} R_{T, κ'' ⊔ κtilde}`. -/
theorem polyR_eq_polyU_sub_sum (ds : Fin t → ℕ) (Q : Fin t → MvPolynomial (Fin n) K)
    (μ : Fin k → Fin n) (S : Finset (Fin t)) (κtilde : Fin t → Finset (Fin k))
    (hκt : κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ)
    (hdisj : (Sᶜ : Set (Fin t)).PairwiseDisjoint κtilde) :
    let P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
    polyR k ds Q μ S κtilde =
      polyU Q μ S κtilde -
        ∑ T ∈ S.ssubsets,
          ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
            polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) := by
  classical
  dsimp only
  set d := ∑ j, ds j with hd_def
  set P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
  -- Show `polyU = ∑_{T ⊆ S} ∑_{κ''} polyR T (κ'' ⊔ κtilde)`, then split off `T = S`.
  suffices hU : polyU Q μ S κtilde =
      ∑ T ∈ S.powerset,
        ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
          polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) by
    have hsplit :
        ∑ T ∈ S.powerset,
          ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
            polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) =
        polyR k ds Q μ S κtilde +
          ∑ T ∈ S.ssubsets,
            ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
              polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) := by
      have hpow : S.powerset = insert S S.ssubsets := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
        exact ⟨fun h => eq_or_ssubset_of_subset h, fun h => h.elim (· ▸ subset_rfl) le_of_lt⟩
      have hnot : S ∉ S.ssubsets := by simp
      rw [hpow, Finset.sum_insert hnot]
      congr 1
      have hSdiff : S \ S = ∅ := Finset.sdiff_self S
      have huniq : largePartialMaps k ds (S \ S) P_S = {fun _ => ∅} := by
        ext κ''
        simp [largePartialMaps, funext_iff]
      rw [huniq, Finset.sum_singleton]
      simp
    rw [hU, hsplit]
    ring
  -- Prove `hU`: expand `polyU` by the product rule on `P_S` and `S`.
  rw [polyU, pderivMultiset_finset_prod_partitions P_S μ S Q, Finset.sum_mul]
  let subParts := (Fintype.piFinset fun _ : Fin t => P_S.powerset).filter (IsFinsetPartition P_S S)
  let partOfSub : (Fin t → Finset (Fin k)) →
      Σ T : Finset (Fin t), Fin t → Finset (Fin k) :=
    fun κ' =>
      let T := S.filter fun i : Fin t => d * (κ' i).card ≤ k * ds i
      ⟨T, fun i => if i ∈ S \ T then κ' i else ∅⟩
  have hκt_mem : ∀ i, i ∈ Sᶜ → k * ds i < d * (κtilde i).card := by
    intro i hi
    have hm := (Fintype.mem_piFinset.mp hκt) i
    simp only [hi, ↓reduceIte, Finset.mem_filter, ← hd_def] at hm
    exact hm.2
  have hκt_zero : ∀ i, i ∉ Sᶜ → κtilde i = ∅ := by
    intro i hi
    have hm := (Fintype.mem_piFinset.mp hκt) i
    simp only [hi, ↓reduceIte, Finset.mem_singleton] at hm
    exact hm
  -- First rewrite RHS inner `polyR` as sum over `subParts.filter (partOfSub · = ⟨T, κ''⟩)`.
  have hinner : ∀ T ∈ S.powerset, ∀ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
      polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) =
      ∑ κ' ∈ subParts.filter (fun κ' => partOfSub κ' = ⟨T, κ''⟩),
        (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
          ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i) := by
    intro T hTS κ'' hκ''
    rw [Finset.mem_powerset] at hTS
    simp only [largePartialMaps, Fintype.mem_piFinset, ← hd_def] at hκ''
    rw [polyR]
    simp only [← hd_def]
    refine Finset.sum_nbij'
      (fun κ i => if i ∈ S then κ i else ∅)
      (fun κ' i => if i ∈ S then κ' i else κtilde i) ?_ ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ
      obtain ⟨_, ⟨_, hdisjκ, hunionκ⟩, hext, hle⟩ := hκ
      have hκ_on_Sc : ∀ i ∈ Sᶜ, κ i = κtilde i := by
        intro i hi
        have hiT : i ∈ Tᶜ := by
          simp only [Finset.mem_compl] at hi ⊢
          exact fun h => hi (hTS h)
        have hnotST : i ∉ S \ T := by
          simp only [Finset.mem_sdiff, Finset.mem_compl] at hi ⊢
          exact fun h => hi h.1
        simpa [hnotST] using hext i hiT
      have hκ_sub_PS : ∀ i ∈ S, κ i ⊆ P_S := by
        intro i hi x hx
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ x, ?_⟩
        rw [Finset.mem_biUnion]
        rintro ⟨j, hj, hxj⟩
        have hne : i ≠ j := fun h => Finset.mem_compl.mp hj (h ▸ hi)
        rw [← hκ_on_Sc j hj] at hxj
        exact Finset.disjoint_left.mp (hdisjκ (Finset.mem_univ i) (Finset.mem_univ j) hne) hx hxj
      have hpartSub : IsFinsetPartition P_S S (fun i => if i ∈ S then κ i else ∅) := by
        refine ⟨fun i hi => by simp [hi], ?_, ?_⟩
        · intro i hi j hj hij
          simp only [Finset.mem_coe] at hi hj
          change Disjoint (if i ∈ S then κ i else ∅) (if j ∈ S then κ j else ∅)
          simp only [hi, hj, ↓reduceIte]
          exact hdisjκ (Finset.mem_univ i) (Finset.mem_univ j) hij
        · ext x
          simp only [P_S, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, hxi⟩
            simp only [hi, ↓reduceIte] at hxi
            exact Finset.mem_biUnion.not.mp (Finset.mem_sdiff.mp (hκ_sub_PS i hi hxi)).2
          · intro hxnot
            have hxU : x ∈ (Finset.univ : Finset (Fin t)).biUnion κ := by
              rw [hunionκ]; exact Finset.mem_univ x
            obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
            have hiS : i ∈ S := by
              by_contra hni
              have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hni
              exact hxnot ⟨i, hiSc, hκ_on_Sc i hiSc ▸ hxi⟩
            exact ⟨i, hiS, by simp [hiS, hxi]⟩
      have hT_eq : S.filter (fun i => d * (if i ∈ S then κ i else ∅).card ≤ k * ds i) = T := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiS, hle'⟩
          simp only [hiS, ↓reduceIte] at hle'
          by_contra hiT
          have hiST : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hiS, hiT⟩
          have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
          have h1 := hext i hiTc
          simp only [hiST, ↓reduceIte] at h1
          have h2 := hκ'' i
          simp only [hiST, ↓reduceIte, Finset.mem_filter] at h2
          rw [h1] at hle'
          omega
        · intro hiT
          refine ⟨hTS hiT, ?_⟩
          simp only [hTS hiT, ↓reduceIte]
          exact hle i hiT
      simp only [subParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
      refine ⟨⟨fun i => if hi : i ∈ S then by simp only [hi, ↓reduceIte]; exact hκ_sub_PS i hi
          else by simp only [hi, ↓reduceIte]; exact Finset.empty_subset _, hpartSub⟩, ?_⟩
      refine Sigma.ext hT_eq ?_
      apply heq_of_eq
      funext i
      dsimp only [partOfSub]
      rw [hT_eq]
      by_cases hi : i ∈ S \ T
      · have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
        simp only [hi, hiS, ↓reduceIte]
        simpa [hi] using hext i hiTc
      · simp only [hi, ↓reduceIte]
        have h2 := hκ'' i
        simp only [hi, ↓reduceIte, Finset.mem_singleton] at h2
        exact h2.symm
    · intro κ' hκ'
      simp only [subParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ'
      obtain ⟨⟨hsub', ⟨hzero', hdisj', hunion'⟩⟩, heq⟩ := hκ'
      have hT_eq : S.filter (fun i => d * (κ' i).card ≤ k * ds i) = T := congrArg Sigma.fst heq
      have hfun : (fun i => if i ∈ S \ T then κ' i else ∅) = κ'' := by
        have h2 := congrArg Sigma.snd heq
        dsimp only [partOfSub] at h2
        rw [hT_eq] at h2
        exact h2
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
      refine ⟨fun _ => Finset.subset_univ _, ⟨fun _ h => absurd (Finset.mem_univ _) h, ?_, ?_⟩,
        ?_, ?_⟩
      · intro i _ j _ hij
        change Disjoint (if i ∈ S then κ' i else κtilde i) (if j ∈ S then κ' j else κtilde j)
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp only [hi, hj, ↓reduceIte]; exact hdisj' hi hj hij
        · simp only [hi, hj, ↓reduceIte]
          rw [Finset.disjoint_left]
          intro x hxi hxj
          have h1 := hsub' i hxi
          rw [Finset.mem_sdiff] at h1
          exact h1.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_compl.mpr hj, hxj⟩)
        · simp only [hi, hj, ↓reduceIte]
          rw [Finset.disjoint_left]
          intro x hxi hxj
          have h1 := hsub' j hxj
          rw [Finset.mem_sdiff] at h1
          exact h1.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_compl.mpr hi, hxi⟩)
        · simp only [hi, hj, ↓reduceIte]
          exact hdisj (by simpa using hi) (by simpa using hj) hij
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x ∈ Sᶜ.biUnion κtilde
        · obtain ⟨i, hiSc, hxi⟩ := Finset.mem_biUnion.mp hx
          have hni : i ∉ S := Finset.mem_compl.mp hiSc
          exact ⟨i, by simp [hni, hxi]⟩
        · have hxPS : x ∈ P_S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [← hunion', Finset.mem_biUnion] at hxPS
          obtain ⟨i, hiS, hxi⟩ := hxPS
          exact ⟨i, by simp [hiS, hxi]⟩
      · intro i hiTc
        by_cases hiS : i ∈ S
        · have hiST : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hiS, Finset.mem_compl.mp hiTc⟩
          simp only [hiS, hiST, ↓reduceIte]
          have := congrFun hfun i
          simpa [hiST] using this
        · have hnotST : i ∉ S \ T := fun h => hiS (Finset.mem_sdiff.mp h).1
          simp only [hiS, hnotST, ↓reduceIte]
      · intro i hiT
        simp only [hTS hiT, ↓reduceIte]
        rw [← hT_eq, Finset.mem_filter] at hiT
        exact hiT.2
    · intro κ hκ
      simp only [Finset.mem_filter] at hκ
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr fun h => hi (hTS h)
        have hnotST : i ∉ S \ T := fun h => hi (Finset.mem_sdiff.mp h).1
        simpa [hnotST] using (hκ.2.2.1 i hiTc).symm
    · intro κ' hκ'
      simp only [subParts, Finset.mem_filter] at hκ'
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hκ'.1.2.1 i hi]
    · intro κ hκ
      simp only [Finset.mem_filter] at hκ
      rw [← Finset.prod_mul_prod_compl S]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hi) (hTS h)
        have hnotST : i ∉ S \ T := fun h => (Finset.mem_compl.mp hi) (Finset.mem_sdiff.mp h).1
        have h1 := hκ.2.2.1 i hiTc
        simp only [hnotST, ↓reduceIte] at h1
        rw [h1]
  -- Now reassemble the sum over `(T, κ'')` via `Finset.sum_fiberwise_of_maps_to`.
  calc ∑ κ' ∈ subParts,
        (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
          ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)
      = ∑ p ∈ S.powerset.sigma (fun T => largePartialMaps k ds (S \ T) P_S),
          ∑ κ' ∈ subParts.filter (fun κ' => partOfSub κ' = p),
            (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
              ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (fun κ' hκ' => ?_) _
          simp only [subParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ'
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ S), ?_⟩
          simp only [largePartialMaps, partOfSub, Fintype.mem_piFinset]
          intro i
          by_cases hi : i ∈ S \ S.filter (fun j : Fin t => d * (κ' j).card ≤ k * ds j)
          · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨hκ'.1 i, ?_⟩
            simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hi
            exact hi.2 hi.1
          · simp only [hi, ↓reduceIte, Finset.mem_singleton]
    _ = ∑ T ∈ S.powerset, ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
          ∑ κ' ∈ subParts.filter (fun κ' => partOfSub κ' = ⟨T, κ''⟩),
            (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
              ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i) := by
          rw [Finset.sum_sigma]
    _ = _ := by
          refine Finset.sum_congr rfl fun T hT =>
            Finset.sum_congr rfl fun κ'' hκ'' => (hinner T hT κ'' hκ'').symm

/-- Feasible `(k₀, ℓ₀)` pairs for Lemma 3.1 and Lemma 3.4:
`k₀ ≤ k`, `ℓ₀ ≤ d - k`, and `k₀ + (k / (d - k)) * ℓ₀ ≤ k - residue_k(ds)`. -/
@[expose]
def FeasibleShiftPair (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) (k₀ ℓ₀ : ℕ) : Prop :=
  let d := ∑ j, ds j
  k₀ ≤ k ∧ ℓ₀ ≤ d - k ∧
    (k₀ : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - residue k ds

theorem FeasibleShiftPair.fst_le {k t : ℕ} {ds : Fin t → ℕ} {k₀ ℓ₀ : ℕ}
    (h : FeasibleShiftPair k ds k₀ ℓ₀) : k₀ ≤ k := h.1

theorem FeasibleShiftPair.snd_le {k t : ℕ} {ds : Fin t → ℕ} {k₀ ℓ₀ : ℕ}
    (h : FeasibleShiftPair k ds k₀ ℓ₀) : ℓ₀ ≤ (∑ j, ds j) - k := h.2.1

theorem FeasibleShiftPair.residue_bound {k t : ℕ} {ds : Fin t → ℕ} {k₀ ℓ₀ : ℕ}
    (h : FeasibleShiftPair k ds k₀ ℓ₀) :
    (k₀ : ℝ) + (k : ℝ) / (((∑ j, ds j) - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - residue k ds :=
  h.2.2

/-- `(0, 0)` is always a feasible shift pair when `k < d`. -/
theorem feasibleShiftPair_zero {k t : ℕ} {ds : Fin t → ℕ} (hkd : k < ∑ j, ds j) :
    FeasibleShiftPair k ds 0 0 := by
  have hd : 0 < ∑ j, ds j := lt_of_le_of_lt (Nat.zero_le k) hkd
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  have hres := residue_le_half_k k ds hd
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The RHS target subspace `V` in Lemma 3.1 (`lem:pdspace`, `sec_der_structural.tex:8, 21`). -/
noncomputable def productDerivCoverSpace (k : ℕ) (ds : Fin t → ℕ)
    (Q : Fin t → MvPolynomial (Fin n) K) : Submodule K (MvPolynomial (Fin n) K) :=
  ⨆ (S : Finset (Fin t)),
    ⨆ (p : { p : ℕ × ℕ // FeasibleShiftPair k ds p.1 p.2 }),
      shiftedPartialSpace p.1.1 p.1.2 (∏ i ∈ S, Q i)

/-- **Lemma 3.1** (`lem:pdspace` / `lem:der-structure`, `sec_der_structural.tex:5-101`,
and `sec_intro.tex:195-198`): for homogeneous polynomials `Q₁, …, Qₜ` of degrees `d₁, …, dₜ`
with `d = ∑ dᵢ > k`, the span of `∂^k (Q₁ ⋯ Qₜ)` is contained in
`∑_{S ⊆ [t], FeasibleShiftPair k ds k₀ ℓ₀} ⟨x^{ℓ₀} · ∂^{k₀} (∏_{i ∈ S} Qᵢ)⟩`. -/
theorem span_pderivSet_prod_le {ds : Fin t → ℕ} {Q : Fin t → MvPolynomial (Fin n) K}
    (hQ : ∀ i, (Q i).IsHomogeneous (ds i)) (hkd : k < ∑ j, ds j) :
    Submodule.span K (pderivSet k (∏ i : Fin t, Q i) : Set (MvPolynomial (Fin n) K)) ≤
      productDerivCoverSpace k ds Q := by
  classical
  set d := ∑ j, ds j with hd_def
  set V := productDerivCoverSpace k ds Q
  -- First prove by strong induction on `|S|` that `polyR k ds Q μ S κtilde ∈ V`.
  have hR_mem : ∀ (m : ℕ) (μ : Fin k → Fin n) (S : Finset (Fin t)), S.card = m →
      ∀ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
        polyR k ds Q μ S κtilde ∈ V := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro μ S hSm κtilde hκt
      -- Case 0: if no valid partition extends `κtilde` on `Sᶜ`, `polyR = 0 ∈ V`.
      by_cases hnonempty : ∃ κ : Fin t → Finset (Fin k),
          IsFinsetPartition Finset.univ Finset.univ κ ∧
          (∀ i ∈ Sᶜ, κ i = κtilde i) ∧
          (∀ i ∈ S, d * (κ i).card ≤ k * ds i)
      · obtain ⟨κ₀, hpart₀, hext₀, hle₀⟩ := hnonempty
        -- Notice `S` cannot be empty (otherwise `∑ d * |κ₀ i| > ∑ k * ds i`).
        have hdisj : (Sᶜ : Set (Fin t)).PairwiseDisjoint κtilde := by
          intro i hi j hj hij
          have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr (by simpa using hi)
          have hj' : j ∈ Sᶜ := Finset.mem_compl.mpr (by simpa using hj)
          change Disjoint (κtilde i) (κtilde j)
          rw [← hext₀ i hi', ← hext₀ j hj']
          exact hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij
        -- Apply Claim 3.3 (`polyR_eq_polyU_sub_sum`).
        rw [polyR_eq_polyU_sub_sum ds Q μ S κtilde hκt hdisj]
        refine Submodule.sub_mem V ?_ (Submodule.sum_mem V fun T hT =>
          Submodule.sum_mem V fun κ'' hκ'' => ?_)
        · -- Show `polyU Q μ S κtilde ∈ V`.
          set P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
          have hPS_eq : P_S = S.biUnion κ₀ := by
            ext x
            simp only [P_S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
            constructor
            · intro hnot
              have hx : x ∈ (Finset.univ : Finset (Fin t)).biUnion κ₀ := by
                rw [hpart₀.2.2]; exact Finset.mem_univ x
              obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
              have hiS : i ∈ S := by
                by_contra hni
                exact hnot ⟨i, Finset.mem_compl.mpr hni, hext₀ i (Finset.mem_compl.mpr hni) ▸ hxi⟩
              exact ⟨i, hiS, hxi⟩
            · rintro ⟨i, hiS, hxi⟩ ⟨j, hjSc, hxj⟩
              have hij : i ≠ j := fun h => (Finset.mem_compl.mp hjSc) (h ▸ hiS)
              rw [← hext₀ j hjSc] at hxj
              exact Finset.disjoint_left.mp (hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij)
                hxi hxj
          -- If some `i ∈ Sᶜ` has `ds i < (κtilde i).card`, then `polyU = 0 ∈ V`.
          by_cases hgt : ∃ i ∈ Sᶜ, ds i < (κtilde i).card
          · obtain ⟨i, hiSc, hlt⟩ := hgt
            have hzero : pderivMultiset ((κtilde i).val.map μ) (Q i) = 0 :=
              pderivMultiset_eq_zero_of_card_gt (hQ i) (by simpa using hlt)
            have hprod0 : ∏ j ∈ Sᶜ, pderivMultiset ((κtilde j).val.map μ) (Q j) = 0 :=
              Finset.prod_eq_zero hiSc hzero
            rw [polyU, hprod0, mul_zero]
            exact Submodule.zero_mem V
          · push Not at hgt
            -- Every `i ∈ Sᶜ` has `(κtilde i).card ≤ ds i`.
            have hks_sum : ∑ i : Fin t, (κ₀ i).card = k := by
              have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin t))) (t := κ₀)
                (fun i _ j _ hij => hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij)
              rw [hpart₀.2.2, Finset.card_univ, Fintype.card_fin] at hcard
              exact hcard.symm
            have hS_eq : Finset.univ.filter (fun i : Fin t => d * (κ₀ i).card ≤ k * ds i) = S := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hle
                by_contra hni
                have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hni
                have hm := (Fintype.mem_piFinset.mp hκt) i
                simp only [hiSc, ↓reduceIte, Finset.mem_filter, ← hd_def] at hm
                rw [hext₀ i hiSc] at hle
                omega
              · exact hle₀ i
            have hkle : ∀ i : Fin t, d * (κ₀ i).card > k * ds i → (κ₀ i).card ≤ ds i := by
              intro i hi
              have hiSc : i ∈ Sᶜ := by
                rw [Finset.mem_compl]
                intro hiS
                have := hle₀ i hiS
                omega
              rw [hext₀ i hiSc]
              exact hgt i hiSc
            have hfeas := residue_linear_combination_bound hkd hks_sum hkle
            dsimp only at hfeas
            rw [← hd_def, hS_eq] at hfeas
            set k₀ := ∑ i ∈ S, (κ₀ i).card
            set ℓ₀ := ∑ i ∈ Sᶜ, (ds i - (κ₀ i).card)
            have hfeas' : FeasibleShiftPair k ds k₀ ℓ₀ := hfeas
            have hk₀_eq : P_S.card = k₀ := by
              rw [hPS_eq]
              exact Finset.card_biUnion fun i hi j hj hij =>
                hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij
            have hhom_tail :
                (∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)).IsHomogeneous ℓ₀ := by
              have hℓ₀' : ℓ₀ = ∑ i ∈ Sᶜ, (ds i - ((κtilde i).val.map μ).card) := by
                refine Finset.sum_congr rfl fun i hi => by
                  rw [Multiset.card_map, Finset.card_def, hext₀ i hi]
              rw [hℓ₀']
              exact IsHomogeneous.prod Sᶜ _ _ fun i _ =>
                isHomogeneous_pderivMultiset _ (hQ i)
            -- Every homogeneous degree-`ℓ₀` polynomial lies in `span (monomialSet K n ℓ₀)`.
            have hmem_sp : polyU Q μ S κtilde ∈ shiftedPartialSpace k₀ ℓ₀ (∏ i ∈ S, Q i) := by
              rw [polyU, mul_comm, shiftedPartialSpace_eq_span]
              set tail := ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)
              set head := pderivMultiset (P_S.val.map μ) (∏ i ∈ S, Q i)
              rw [tail.as_sum, Finset.sum_mul]
              refine Submodule.sum_mem _ fun m hm => ?_
              have hmdeg : m.degree = ℓ₀ := by
                simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                  hhom_tail (mem_support_iff.mp hm)
              have hterm : monomial m (tail.coeff m) * head =
                  tail.coeff m • (monomial m (1 : K) * head) := by
                rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
              rw [hterm]
              refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr ?_))
              rw [mem_polySetMul_iff]
              refine ⟨monomial m 1, mem_monomialSet_iff.mpr ⟨m, hmdeg, rfl⟩, head, ?_, rfl⟩
              rw [mem_pderivSet_iff]
              exact ⟨P_S.val.map μ, by rw [Multiset.card_map, ← Finset.card_def, hk₀_eq], rfl⟩
            exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem ⟨(k₀, ℓ₀), hfeas'⟩ hmem_sp)
        · -- Inductive step on `T ⊊ S`: apply `ih` with `T.card < S.card = m`.
          have hTlt : T.card < m := hSm ▸ Finset.card_lt_card (Finset.mem_ssubsets.mp hT)
          have hTS : T ⊆ S := (Finset.mem_ssubsets.mp hT).1
          refine ih T.card hTlt μ T rfl _ ?_
          simp only [largePartialMaps, Fintype.mem_piFinset] at hκt hκ'' ⊢
          intro i
          by_cases hiTc : i ∈ Tᶜ
          · simp only [hiTc, ↓reduceIte]
            by_cases hiST : i ∈ S \ T
            · simp only [hiST, ↓reduceIte]
              have hm := hκ'' i
              simp only [hiST, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset] at hm
              rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.subset_univ _, hm.2⟩
            · simp only [hiST, ↓reduceIte]
              have hiSc : i ∈ Sᶜ := by
                rw [Finset.mem_compl]
                intro hiS
                exact hiST (Finset.mem_sdiff.mpr ⟨hiS, Finset.mem_compl.mp hiTc⟩)
              have hm := hκt i
              simp only [hiSc, ↓reduceIte] at hm
              exact hm
          · simp only [hiTc, ↓reduceIte]
            have hiT : i ∈ T := Finset.notMem_compl.mp hiTc
            have hnotST : i ∉ S \ T := fun h => (Finset.mem_sdiff.mp h).2 hiT
            have hnotSc : i ∉ Sᶜ := fun h => (Finset.mem_compl.mp h) (hTS hiT)
            simp only [hnotST, ↓reduceIte]
            have hm := hκt i
            simp only [hnotSc, ↓reduceIte] at hm
            exact hm
      · -- No partition `κ` extends `κtilde` on `Sᶜ`, so the filter is empty and `polyR = 0 ∈ V`.
        have hempty :
            (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
              (fun κ => IsFinsetPartition Finset.univ Finset.univ κ ∧
                (∀ i ∈ Sᶜ, κ i = κtilde i) ∧ (∀ i ∈ S, d * (κ i).card ≤ k * ds i)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro κ hκ
          rw [Finset.mem_filter] at hκ
          exact hnonempty ⟨κ, hκ.2⟩
        rw [polyR]
        simp only [← hd_def]
        rw [hempty, Finset.sum_empty]
        exact Submodule.zero_mem V
  -- Now prove `span (pderivSet k (∏ Q)) ≤ V` using Claim 3.2 (`pderiv_prod_eq_sum_polyR`).
  rw [Submodule.span_le]
  intro q hq
  rw [Finset.mem_coe, mem_pderivSet_iff] at hq
  obtain ⟨X, hXcard, rfl⟩ := hq
  -- Represent `X` as `Finset.univ.val.map μ` for some `μ : Fin k → Fin n`.
  obtain ⟨l, rfl⟩ : ∃ l : List (Fin n), (l : Multiset (Fin n)) = X := Quotient.exists_rep X
  have hlen : l.length = k := hXcard
  let μ : Fin k → Fin n := fun i => l.get (i.cast hlen.symm)
  have hmap : Finset.univ.val.map μ = (l : Multiset (Fin n)) := by
    have h1 : (Finset.univ : Finset (Fin k)).val = Multiset.ofList (List.finRange k) := rfl
    rw [h1, Multiset.map_coe, ← List.ofFn_eq_map]
    congr 1
    exact List.ext_get (by simp [hlen]) fun i hi₁ hi₂ => by simp [μ]
  rw [← hmap, pderiv_prod_eq_sum_polyR ds Q μ]
  exact Submodule.sum_mem V fun S _ => Submodule.sum_mem V fun κtilde hκt =>
    hR_mem S.card μ S rfl κtilde hκt

/-! ### Lemma 3.4: Upper bounding `SP` and `APP` of a product -/

/-- The finite set of feasible `(k₀, ℓ₀)` pairs for Lemma 3.4. -/
noncomputable def feasibleShiftFinset (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) : Finset (ℕ × ℕ) :=
  let _ := Classical.decPred fun p : ℕ × ℕ => FeasibleShiftPair k ds p.1 p.2
  ((Finset.range (k + 1)) ×ˢ (Finset.range ((∑ j, ds j) - k + 1))).filter
    fun p => FeasibleShiftPair k ds p.1 p.2

theorem mem_feasibleShiftFinset_iff {k t : ℕ} {ds : Fin t → ℕ} {p : ℕ × ℕ} :
    p ∈ feasibleShiftFinset k ds ↔ FeasibleShiftPair k ds p.1 p.2 := by
  classical
  simp only [feasibleShiftFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · exact And.right
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h⟩

theorem card_feasibleShiftFinset_le {k t : ℕ} {ds : Fin t → ℕ} (hd2 : 2 ≤ ∑ j, ds j)
    (hkd : k < ∑ j, ds j) :
    (feasibleShiftFinset k ds).card ≤ (∑ j, ds j) ^ 2 := by
  classical
  set d := ∑ j, ds j with hd_def
  have hle : (feasibleShiftFinset k ds).card ≤ (k + 1) * (d - k + 1) := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_product, ← hd_def]
  refine hle.trans ?_
  have h1 : 4 * ((k + 1) * (d - k + 1)) ≤ (d + 2) ^ 2 := by
    zify [hkd.le]
    nlinarith [sq_nonneg ((d : ℤ) - 2 * (k : ℤ))]
  have h2 : (d + 2) ^ 2 ≤ 4 * d ^ 2 := by nlinarith
  omega

/-- Helper: `shiftedPartialSpace k ℓ P` is obtained by multiplying `x^ℓ` into `span (∂^k P)`. -/
theorem shiftedPartialSpace_le_of_span_pderiv_le {n k ℓ : ℕ} {P : MvPolynomial (Fin n) K}
    {W : Submodule K (MvPolynomial (Fin n) K)}
    (hW : Submodule.span K (pderivSet k P : Set (MvPolynomial (Fin n) K)) ≤ W) :
    shiftedPartialSpace k ℓ P ≤
      ⨆ m ∈ monomialSet K n ℓ, W.map (LinearMap.mulLeft K m) := by
  rw [shiftedPartialSpace_eq_span, Submodule.span_le]
  intro r hr
  rw [Finset.mem_coe, mem_polySetMul_iff] at hr
  obtain ⟨m, hm, q, hq, rfl⟩ := hr
  exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm
    ⟨q, hW (Submodule.subset_span hq), rfl⟩)

/-- **Lemma 3.4, Item 1** (`lem:measure-upper-bd`, `sec_der_structural.tex:105-135`):
for homogeneous polynomials `Q₁, …, Qₜ` of degrees `d₁, …, dₜ` with `d = ∑ dᵢ ≥ 1`, `k < d`,
and `ℓ ≥ 0`:
`SP_{k, ℓ}(∏ Qᵢ) ≤ 2^t * d^2 * sup_{(k₀, ℓ₀) feasible} (M(n, k₀) * M(n, ℓ₀ + ℓ))`. -/
theorem shiftedPartialDim_prod_le {ds : Fin t → ℕ} {Q : Fin t → MvPolynomial (Fin n) K}
    (hQ : ∀ i, (Q i).IsHomogeneous (ds i)) (hd : 1 ≤ ∑ j, ds j) (hkd : k < ∑ j, ds j) (ℓ : ℕ) :
    shiftedPartialDim k ℓ (∏ i : Fin t, Q i) ≤
      2 ^ t * (∑ j, ds j) ^ 2 *
        (feasibleShiftFinset k ds).sup
          (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ)) := by
  classical
  set d := ∑ j, ds j with hd_def
  set Mmax := (feasibleShiftFinset k ds).sup
    (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ))
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h00 : (0, 0) ∈ feasibleShiftFinset 0 ds :=
      mem_feasibleShiftFinset_iff.mpr (feasibleShiftPair_zero hkd)
    have hM0 : monomialCount n 0 * monomialCount n (0 + ℓ) ≤ Mmax :=
      Finset.le_sup (f := fun p : ℕ × ℕ => monomialCount n p.1 * monomialCount n (p.2 + ℓ)) h00
    have hsp0 : shiftedPartialDim 0 ℓ (∏ i : Fin t, Q i) ≤ monomialCount n ℓ := by
      rw [shiftedPartialDim_eq_finrank, shiftedPartialSpace_eq_span]
      have hcard : (polySetMul (monomialSet K n ℓ) (pderivSet 0 (∏ i : Fin t, Q i))).card ≤
          monomialCount n ℓ := by
        calc (polySetMul (monomialSet K n ℓ) (pderivSet 0 (∏ i : Fin t, Q i))).card
            ≤ (monomialSet K n ℓ).card * (pderivSet 0 (∏ i : Fin t, Q i)).card :=
              card_polySetMul_le _ _
          _ ≤ monomialCount n ℓ * monomialCount n 0 :=
              Nat.mul_le_mul (card_monomialSet n ℓ).le (card_pderivSet_le 0 _)
          _ = monomialCount n ℓ := by simp
      exact (finrank_span_finset_le_card (R := K) _).trans hcard
    have h1 : 1 ≤ 2 ^ t * d ^ 2 := Nat.mul_pos (Nat.two_pow_pos t) (by positivity)
    calc shiftedPartialDim 0 ℓ (∏ i : Fin t, Q i)
        ≤ monomialCount n ℓ := hsp0
      _ = monomialCount n 0 * monomialCount n (0 + ℓ) := by simp
      _ ≤ Mmax := hM0
      _ ≤ 2 ^ t * d ^ 2 * Mmax := Nat.le_mul_of_pos_left Mmax h1
  · have hd2 : 2 ≤ d := by omega
    let cover : Submodule K (MvPolynomial (Fin n) K) :=
      ⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
        ⨆ p ∈ feasibleShiftFinset k ds,
          shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)
    have hle_cover : shiftedPartialSpace k ℓ (∏ i : Fin t, Q i) ≤ cover := by
      have hpd := span_pderivSet_prod_le hQ hkd
      refine (shiftedPartialSpace_le_of_span_pderiv_le hpd).trans ?_
      rw [iSup_le_iff]
      intro m
      rw [iSup_le_iff]
      intro hm
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun S => iSup_le fun p => ?_
      rw [← Submodule.map_le_iff_le_comap, shiftedPartialSpace_eq_span, Submodule.map_span,
        Submodule.span_le]
      rintro r ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, mem_polySetMul_iff] at hx
      obtain ⟨m₀, hm₀, q, hq, rfl⟩ := hx
      obtain ⟨em, hem, rfl⟩ := mem_monomialSet_iff.mp hm
      obtain ⟨em₀, hem₀, rfl⟩ := mem_monomialSet_iff.mp hm₀
      have hmul : LinearMap.mulLeft K (monomial em (1 : K)) (monomial em₀ 1 * q) =
          monomial (em₀ + em) 1 * q := by
        simp only [LinearMap.mulLeft_apply, ← mul_assoc, monomial_mul_monomial, mul_one, add_comm]
      rw [hmul]
      refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem (Finset.mem_univ S)
        (Submodule.mem_iSup_of_mem p.1
          (Submodule.mem_iSup_of_mem (mem_feasibleShiftFinset_iff.mpr p.2) ?_)))
      rw [shiftedPartialSpace_eq_span]
      refine Submodule.subset_span (Finset.mem_coe.mpr (mem_polySetMul_iff.mpr ?_))
      exact ⟨monomial (em₀ + em) 1,
        mem_monomialSet_iff.mpr ⟨em₀ + em, by rw [map_add, hem₀, hem], rfl⟩,
        q, hq, rfl⟩
    have hpiece : ∀ (S : Finset (Fin t)) (p : ℕ × ℕ),
        Module.finrank K (shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) ≤
          monomialCount n p.1 * monomialCount n (p.2 + ℓ) := by
      intro S p
      have h1 := finrank_span_polySetMul_le (monomialSet K n (p.2 + ℓ))
        (pderivSet p.1 (∏ i ∈ S, Q i))
      have h2 : Module.finrank K
          (Submodule.span K (monomialSet K n (p.2 + ℓ) : Set (MvPolynomial (Fin n) K))) ≤
            monomialCount n (p.2 + ℓ) :=
        (finrank_span_finset_le_card (R := K) _).trans (card_monomialSet n (p.2 + ℓ)).le
      have h3 : Module.finrank K
          (Submodule.span K (pderivSet p.1 (∏ i ∈ S, Q i) : Set (MvPolynomial (Fin n) K))) ≤
            monomialCount n p.1 :=
        (finrank_span_finset_le_card (R := K) _).trans (card_pderivSet_le p.1 _)
      rw [shiftedPartialSpace_eq_span]
      exact (h1.trans (Nat.mul_le_mul h2 h3)).trans_eq (Nat.mul_comm _ _)
    have hfd_piece : ∀ (S : Finset (Fin t)) (p : ℕ × ℕ),
        FiniteDimensional K (shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
      fun S p => finiteDimensional_shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)
    have hfd_inner : ∀ S : Finset (Fin t),
        FiniteDimensional K ↥(⨆ p ∈ feasibleShiftFinset k ds,
          shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
      fun S => finiteDimensional_biSup (feasibleShiftFinset k ds)
        (fun p => shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i))
    have : FiniteDimensional K cover :=
      finiteDimensional_biSup (Finset.univ : Finset (Finset (Fin t)))
        (fun S => ⨆ p ∈ feasibleShiftFinset k ds,
          shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i))
    rw [shiftedPartialDim_eq_finrank]
    calc Module.finrank K (shiftedPartialSpace k ℓ (∏ i : Fin t, Q i))
        ≤ Module.finrank K cover := Submodule.finrank_mono hle_cover
      _ ≤ ∑ S : Finset (Fin t), Module.finrank K ↥(⨆ p ∈ feasibleShiftFinset k ds,
            shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
          finrank_biSup_le_sum Finset.univ _
      _ ≤ ∑ S : Finset (Fin t), ∑ p ∈ feasibleShiftFinset k ds,
            Module.finrank K (shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
          Finset.sum_le_sum fun S _ => finrank_biSup_le_sum (feasibleShiftFinset k ds) _
      _ ≤ ∑ _S : Finset (Fin t), ∑ _p ∈ feasibleShiftFinset k ds, Mmax :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun p hp =>
            (hpiece S p).trans (Finset.le_sup (f := fun p : ℕ × ℕ =>
              monomialCount n p.1 * monomialCount n (p.2 + ℓ)) hp)
      _ = 2 ^ t * (feasibleShiftFinset k ds).card * Mmax := by
          simp [Fintype.card_finset, mul_assoc]
      _ ≤ 2 ^ t * d ^ 2 * Mmax :=
          Nat.mul_le_mul_right Mmax
            (Nat.mul_le_mul_left (2 ^ t) (card_feasibleShiftFinset_le hd2 hkd))

/-- **Lemma 3.4, Item 2** (`lem:measure-upper-bd`, `sec_der_structural.tex:109`,
`app_der_structural.tex:31-42`):
`APP_{k, n₀}(∏ Qᵢ) ≤ 2^t * d^2 * sup_{(k₀, ℓ₀) feasible} (M(n, k₀) * M(n₀, ℓ₀))`. -/
theorem affineProjPartialDim_prod_le {ds : Fin t → ℕ} {Q : Fin t → MvPolynomial (Fin n) K}
    (hQ : ∀ i, (Q i).IsHomogeneous (ds i)) (hd : 1 ≤ ∑ j, ds j) (hkd : k < ∑ j, ds j) (n₀ : ℕ) :
    affineProjPartialDim k n₀ (∏ i : Fin t, Q i) ≤
      2 ^ t * (∑ j, ds j) ^ 2 *
        (feasibleShiftFinset k ds).sup
          (fun p => monomialCount n p.1 * monomialCount n₀ p.2) := by
  classical
  set d := ∑ j, ds j with hd_def
  set Mmax := (feasibleShiftFinset k ds).sup
    (fun p => monomialCount n p.1 * monomialCount n₀ p.2)
  rw [affineProjPartialDim_le_iff]
  intro A
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h00 : (0, 0) ∈ feasibleShiftFinset 0 ds :=
      mem_feasibleShiftFinset_iff.mpr (feasibleShiftPair_zero hkd)
    have hM0 : monomialCount n 0 * monomialCount n₀ 0 ≤ Mmax :=
      Finset.le_sup (f := fun p : ℕ × ℕ => monomialCount n p.1 * monomialCount n₀ p.2) h00
    have hle1 : Module.finrank K (projPartialSpace 0 A (∏ i : Fin t, Q i)) ≤ 1 := by
      have hcoe : (linearSubst A '' (pderivSet 0 (∏ i : Fin t, Q i) :
          Set (MvPolynomial (Fin n) K))) =
          (((pderivSet 0 (∏ i : Fin t, Q i)).image (linearSubst A) :
            Finset (MvPolynomial (Fin n₀) K)) : Set (MvPolynomial (Fin n₀) K)) := by
        rw [Finset.coe_image]
      rw [projPartialSpace_eq_span, hcoe]
      exact (finrank_span_finset_le_card (R := K) _).trans
        (Finset.card_image_le.trans ((card_pderivSet_le 0 _).trans (by simp)))
    have h1 : 1 ≤ 2 ^ t * d ^ 2 := Nat.mul_pos (Nat.two_pow_pos t) (by positivity)
    calc Module.finrank K (projPartialSpace 0 A (∏ i : Fin t, Q i))
        ≤ 1 := hle1
      _ = monomialCount n 0 * monomialCount n₀ 0 := by simp
      _ ≤ Mmax := hM0
      _ ≤ 2 ^ t * d ^ 2 * Mmax := Nat.le_mul_of_pos_left Mmax h1
  · have hd2 : 2 ≤ d := by omega
    let φ : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n₀) K := (linearSubst A).toLinearMap
    let piece (S : Finset (Fin t)) (p : ℕ × ℕ) : Submodule K (MvPolynomial (Fin n₀) K) :=
      Submodule.span K (polySetMul (monomialSet K n₀ p.2)
        ((pderivSet p.1 (∏ i ∈ S, Q i)).image (linearSubst A)) : Set (MvPolynomial (Fin n₀) K))
    have hlin_hom : ∀ (m : MvPolynomial (Fin n) K) (ℓ₀ : ℕ),
        m ∈ monomialSet K n ℓ₀ →
        linearSubst A m ∈
          Submodule.span K (monomialSet K n₀ ℓ₀ : Set (MvPolynomial (Fin n₀) K)) := by
      intro m ℓ₀ hm
      obtain ⟨em, hem, rfl⟩ := mem_monomialSet_iff.mp hm
      have hhom_img : (linearSubst A (monomial em (1 : K))).IsHomogeneous ℓ₀ := by
        rw [linearSubst, aeval_monomial, algebraMap_eq, map_one, one_mul, ← hem,
          Finsupp.degree, Finsupp.prod]
        exact IsHomogeneous.prod em.support _ (fun i => em i) fun i _ => by
          have hlin1 :
              (∑ j : Fin n₀, C (A i j) * (X j : MvPolynomial (Fin n₀) K)).IsHomogeneous 1 :=
            IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X K j).C_mul _
          simpa [mul_one] using hlin1.pow (em i)
      rw [(linearSubst A (monomial em 1)).as_sum]
      refine Submodule.sum_mem _ fun m' hm' => ?_
      have hsm : monomial m' ((linearSubst A (monomial em 1)).coeff m') =
          (linearSubst A (monomial em 1)).coeff m' • monomial m' (1 : K) := by
        simp [smul_monomial]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr
          (mem_monomialSet_iff.mpr ⟨m',
            by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
              hhom_img (mem_support_iff.mp hm'),
            rfl⟩)))
    have hle_cover : projPartialSpace k A (∏ i : Fin t, Q i) ≤
        ⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
          ⨆ p ∈ feasibleShiftFinset k ds, piece S p := by
      have hmap : projPartialSpace k A (∏ i : Fin t, Q i) =
          (Submodule.span K (pderivSet k (∏ i : Fin t, Q i) : Set (MvPolynomial (Fin n) K))).map
            φ := by
        rw [projPartialSpace_eq_span, Submodule.map_span]
        rfl
      rw [hmap]
      refine (Submodule.map_mono (span_pderivSet_prod_le hQ hkd)).trans ?_
      rw [productDerivCoverSpace, Submodule.map_le_iff_le_comap]
      refine iSup_le fun S => iSup_le fun p => ?_
      rw [← Submodule.map_le_iff_le_comap, shiftedPartialSpace_eq_span, Submodule.map_span,
        Submodule.span_le]
      rintro r ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, mem_polySetMul_iff] at hx
      obtain ⟨m, hm, q, hq, rfl⟩ := hx
      have h1 : linearSubst A (m * q) = linearSubst A m * linearSubst A q := map_mul _ _ _
      change linearSubst A (m * q) ∈ _
      rw [h1]
      refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem (Finset.mem_univ S)
        (Submodule.mem_iSup_of_mem p.1
          (Submodule.mem_iSup_of_mem (mem_feasibleShiftFinset_iff.mpr p.2) ?_)))
      have hm_span := hlin_hom m p.1.2 hm
      have hmul_mem :
          ∀ u ∈ Submodule.span K (monomialSet K n₀ p.1.2 : Set (MvPolynomial (Fin n₀) K)),
            u * linearSubst A q ∈ piece S p.1 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem z hz =>
          refine Submodule.subset_span (Finset.mem_coe.mpr (mem_polySetMul_iff.mpr ?_))
          exact ⟨z, hz, linearSubst A q, Finset.mem_image_of_mem _ hq, rfl⟩
        | zero => simp
        | add z₁ z₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c z _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
      exact hmul_mem _ hm_span
    have hpiece : ∀ (S : Finset (Fin t)) (p : ℕ × ℕ),
        Module.finrank K (piece S p) ≤ monomialCount n p.1 * monomialCount n₀ p.2 := by
      intro S p
      have h1 := finrank_span_polySetMul_le (monomialSet K n₀ p.2)
        ((pderivSet p.1 (∏ i ∈ S, Q i)).image (linearSubst A))
      have h2 : Module.finrank K
          (Submodule.span K (monomialSet K n₀ p.2 : Set (MvPolynomial (Fin n₀) K))) ≤
            monomialCount n₀ p.2 :=
        (finrank_span_finset_le_card (R := K) _).trans (card_monomialSet n₀ p.2).le
      have h3 : Module.finrank K
          (Submodule.span K (((pderivSet p.1 (∏ i ∈ S, Q i)).image (linearSubst A) :
            Finset (MvPolynomial (Fin n₀) K)) : Set (MvPolynomial (Fin n₀) K))) ≤
            monomialCount n p.1 :=
        (finrank_span_finset_le_card (R := K) _).trans
          (Finset.card_image_le.trans (card_pderivSet_le p.1 _))
      calc Module.finrank K (piece S p)
          ≤ monomialCount n₀ p.2 * monomialCount n p.1 := h1.trans (Nat.mul_le_mul h2 h3)
        _ = monomialCount n p.1 * monomialCount n₀ p.2 := Nat.mul_comm _ _
    have hfd_piece : ∀ S p, FiniteDimensional K (piece S p) :=
      fun _ _ => FiniteDimensional.span_of_finite K (polySetMul _ _).finite_toSet
    have hfd_inner : ∀ S : Finset (Fin t),
        FiniteDimensional K ↥(⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
      fun S => finiteDimensional_biSup (feasibleShiftFinset k ds) _
    have : FiniteDimensional K ↥(⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
        ⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
      finiteDimensional_biSup (Finset.univ : Finset (Finset (Fin t))) _
    calc Module.finrank K (projPartialSpace k A (∏ i : Fin t, Q i))
        ≤ Module.finrank K ↥(⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
            ⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
          Submodule.finrank_mono hle_cover
      _ ≤ ∑ S : Finset (Fin t),
            Module.finrank K ↥(⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
          finrank_biSup_le_sum Finset.univ _
      _ ≤ ∑ S : Finset (Fin t), ∑ p ∈ feasibleShiftFinset k ds, Module.finrank K (piece S p) :=
          Finset.sum_le_sum fun S _ => finrank_biSup_le_sum (feasibleShiftFinset k ds) _
      _ ≤ ∑ _S : Finset (Fin t), ∑ _p ∈ feasibleShiftFinset k ds, Mmax :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun p hp =>
            (hpiece S p).trans (Finset.le_sup (f := fun p : ℕ × ℕ =>
              monomialCount n p.1 * monomialCount n₀ p.2) hp)
      _ = 2 ^ t * (feasibleShiftFinset k ds).card * Mmax := by
          simp [Fintype.card_finset, mul_assoc]
      _ ≤ 2 ^ t * d ^ 2 * Mmax :=
          Nat.mul_le_mul_right Mmax
            (Nat.mul_le_mul_left (2 ^ t) (card_feasibleShiftFinset_le hd2 hkd))

end ProductDerivativeStructure

end Papers.arxiv_2211_07691
