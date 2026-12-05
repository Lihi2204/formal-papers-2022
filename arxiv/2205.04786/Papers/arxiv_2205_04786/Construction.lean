module

/- Source paper attribution (adapted work):
   Adapted from: Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   "Large subsets of Euclidean space avoiding infinite arithmetic progressions",
   arXiv:2205.04786 (2023-04-19), https://arxiv.org/abs/2205.04786,
   Proc. Amer. Math. Soc. (2023), https://doi.org/10.1090/proc/16404.
   Copyright (c) 2023 Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2205_04786.Defs

/-!
# Explicit Construction and Basic Measure Properties

API for infinite arithmetic progressions, unit intervals and axis-parallel unit cubes,
the explicit progression-avoiding set `avoidSet N`, the introductory infinite-measure example
`sqIntervalUnion`, and non-degenerate witnesses for Bradford, Kohut, and Mooroogen
(`arXiv:2205.04786`).
-/

public section

namespace Papers.arxiv_2205_04786

open MeasureTheory

section ArithProgAPI

theorem self_mem_infArithProg {E : Type*} [AddCommMonoid E] [Module ℝ E] (x Δ : E) :
    x ∈ infArithProg x Δ :=
  ⟨0, by simp⟩

theorem add_nsmul_mem_infArithProg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x Δ : E) (n : ℕ) : x + (n : ℝ) • Δ ∈ infArithProg x Δ :=
  ⟨n, rfl⟩

theorem ContainsInfArithProg.mono {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S T : Set E} (hST : S ⊆ T) (hS : ContainsInfArithProg S) :
    ContainsInfArithProg T := by
  rcases hS with ⟨x, hx, Δ, hΔ, hsub⟩
  exact ⟨x, hST hx, Δ, hΔ, hsub.trans hST⟩

theorem self_mem_twoSidedArithProg {E : Type*} [AddCommGroup E] [Module ℝ E] (x Δ : E) :
    x ∈ twoSidedArithProg x Δ :=
  ⟨0, by simp⟩

theorem infArithProg_subset_twoSidedArithProg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x Δ : E) : infArithProg x Δ ⊆ twoSidedArithProg x Δ := by
  rintro y ⟨n, rfl⟩
  exact ⟨(n : ℤ), by simp⟩

theorem not_containsInfArithProg_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Bornology.IsBounded S) :
    ¬ ContainsInfArithProg S := by
  rintro ⟨x, hx, Δ, hΔ, hsub⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hS
  have hΔpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖Δ‖)
  have hmem : x + (n : ℝ) • Δ ∈ S := hsub ⟨n, rfl⟩
  have hdist : dist (x + (n : ℝ) • Δ) x ≤ C := hC hmem hx
  have hdist_eq : dist (x + (n : ℝ) • Δ) x = (n : ℝ) * ‖Δ‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_natCast]
  have hn_mul : C < (n : ℝ) * ‖Δ‖ := (div_lt_iff₀ hΔpos).mp hn
  linarith

theorem ContainsPosGapArithProg.mono {S T : Set ℝ} (hST : S ⊆ T)
    (hS : ContainsPosGapArithProg S) : ContainsPosGapArithProg T :=
  let ⟨x, hx, Δ, hΔ, hsub⟩ := hS; ⟨x, hST hx, Δ, hΔ, hsub.trans hST⟩

theorem ContainsPosGapArithProg.containsInfArithProg {S : Set ℝ}
    (hS : ContainsPosGapArithProg S) : ContainsInfArithProg S :=
  let ⟨x, hx, Δ, hΔ, hsub⟩ := hS; ⟨x, hx, Δ, hΔ.ne', hsub⟩

theorem ContainsIrrationalGapArithProg.mono {S T : Set ℝ} (hST : S ⊆ T)
    (hS : ContainsIrrationalGapArithProg S) : ContainsIrrationalGapArithProg T :=
  let ⟨x, hx, Δ, hΔ, hsub⟩ := hS; ⟨x, hST hx, Δ, hΔ, hsub.trans hST⟩

theorem ContainsIrrationalGapArithProg.containsInfArithProg {S : Set ℝ}
    (hS : ContainsIrrationalGapArithProg S) : ContainsInfArithProg S :=
  let ⟨x, hx, Δ, hΔ, hsub⟩ := hS; ⟨x, hx, Δ, hΔ.ne_zero, hsub⟩

end ArithProgAPI

section UnitIntervalAndCube

theorem isUnitInterval_Icc (a : ℝ) : IsUnitInterval (Set.Icc a (a + 1)) :=
  ⟨a, Set.Ioo_subset_Icc_self, fun _ h ↦ h⟩

theorem isUnitInterval_Ico (a : ℝ) : IsUnitInterval (Set.Ico a (a + 1)) :=
  ⟨a, Set.Ioo_subset_Ico_self, Set.Ico_subset_Icc_self⟩

theorem isUnitInterval_Ioc (a : ℝ) : IsUnitInterval (Set.Ioc a (a + 1)) :=
  ⟨a, Set.Ioo_subset_Ioc_self, Set.Ioc_subset_Icc_self⟩

theorem isUnitInterval_Ioo (a : ℝ) : IsUnitInterval (Set.Ioo a (a + 1)) :=
  ⟨a, fun _ h ↦ h, Set.Ioo_subset_Icc_self⟩

theorem IsUnitInterval.measurableSet {I : Set ℝ} (hI : IsUnitInterval I) :
    MeasurableSet I := by
  rcases hI with ⟨a, hsub, hsup⟩
  have heq : I = Set.Ioo a (a + 1) ∪ (I ∩ {a, a + 1}) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc (hsup hx) with rfl | rfl | hoo
      · exact Or.inr ⟨hx, Or.inl rfl⟩
      · exact Or.inr ⟨hx, Or.inr rfl⟩
      · exact Or.inl hoo
    · rintro (hoo | ⟨hx, _⟩)
      · exact hsub hoo
      · exact hx
  rw [heq]
  exact measurableSet_Ioo.union (Set.Finite.measurableSet (Set.toFinite _))

theorem IsUnitInterval.volume_eq_one {I : Set ℝ} (hI : IsUnitInterval I) : volume I = 1 := by
  rcases hI with ⟨a, hsub, hsup⟩
  have h1 : volume (Set.Ioo a (a + 1)) = 1 := by rw [Real.volume_Ioo]; simp
  have h2 : volume (Set.Icc a (a + 1)) = 1 := by rw [Real.volume_Icc]; simp
  exact le_antisymm (h2 ▸ measure_mono hsup) (h1 ▸ measure_mono hsub)

theorem IsUnitInterval.exists_int_subset_Icc {I : Set ℝ} (hI : IsUnitInterval I) :
    ∃ m : ℤ, I ⊆ Set.Icc (m : ℝ) ((m : ℝ) + 2) := by
  rcases hI with ⟨a, -, hsup⟩
  refine ⟨⌊a⌋, hsup.trans (Set.Icc_subset_Icc (Int.floor_le a) ?_)⟩
  linarith [Int.lt_floor_add_one a]

theorem IsUnitInterval.exists_unitInterval_image_inv_mul {I : Set ℝ} (hI : IsUnitInterval I)
    {r : ℝ} (hr : 1 < r) :
    ∃ J : Set ℝ, IsUnitInterval J ∧ (fun x ↦ r⁻¹ * x) '' I ⊆ J := by
  rcases hI with ⟨a, -, hsup⟩
  have hr_pos : 0 < r := zero_lt_one.trans hr
  refine ⟨Set.Icc (r⁻¹ * a) (r⁻¹ * a + 1), isUnitInterval_Icc _, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hx' := hsup hx
  refine ⟨mul_le_mul_of_nonneg_left hx'.1 (inv_nonneg.mpr hr_pos.le), ?_⟩
  have hmul : r⁻¹ * x ≤ r⁻¹ * (a + 1) :=
    mul_le_mul_of_nonneg_left hx'.2 (inv_nonneg.mpr hr_pos.le)
  have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr.le
  linarith

theorem IsUnitInterval.ordConnected {I : Set ℝ} (hI : IsUnitInterval I) :
    Set.OrdConnected I := by
  rcases hI with ⟨a, hsub, hsup⟩
  rw [Set.ordConnected_iff]
  intro x hx y hy _ z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hxz
  · exact hx
  rcases eq_or_lt_of_le hz.2 with rfl | hzy
  · exact hy
  exact hsub ⟨lt_of_le_of_lt (hsup hx).1 hxz, lt_of_lt_of_le hzy (hsup hy).2⟩

theorem isUnitInterval_iff_ordConnected_volume {I : Set ℝ} :
    IsUnitInterval I ↔ Set.OrdConnected I ∧ volume I = 1 := by
  refine ⟨fun hI ↦ ⟨hI.ordConnected, hI.volume_eq_one⟩, ?_⟩
  rintro ⟨hord, hvol⟩
  have hne : I.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hvol
    exact zero_ne_one hvol
  have hbddB : BddBelow I := by
    by_contra hnb
    by_cases hna : BddAbove I
    · have hsub : Set.Iio (sSup I) ⊆ I := hord.isPreconnected.Iio_csSup_subset hnb hna
      have htop : volume I = ⊤ := top_unique (Real.volume_Iio ▸ measure_mono hsub)
      exact ENNReal.one_ne_top (hvol.symm.trans htop)
    · have huniv : I = Set.univ := hord.isPreconnected.eq_univ_of_unbounded hnb hna
      rw [huniv, Real.volume_univ] at hvol
      exact ENNReal.one_ne_top hvol.symm
  have hbddA : BddAbove I := by
    by_contra hna
    have hsub : Set.Ioi (sInf I) ⊆ I := hord.isPreconnected.Ioi_csInf_subset hbddB hna
    have htop : volume I = ⊤ := top_unique (Real.volume_Ioi ▸ measure_mono hsub)
    exact ENNReal.one_ne_top (hvol.symm.trans htop)
  have hconn : IsConnected I := ⟨hne, hord.isPreconnected⟩
  have hoo : Set.Ioo (sInf I) (sSup I) ⊆ I := hconn.Ioo_csInf_csSup_subset hbddB hbddA
  have hcc : I ⊆ Set.Icc (sInf I) (sSup I) := subset_Icc_csInf_csSup hbddB hbddA
  have hle : sInf I ≤ sSup I := Real.sInf_le_sSup I hbddB hbddA
  have hdiff : volume (Set.Icc (sInf I) (sSup I) \ Set.Ioo (sInf I) (sSup I)) = 0 := by
    rw [Set.Icc_sdiff_Ioo_same hle]; exact (Set.toFinite _).measure_zero volume
  have hvol_cc : volume (Set.Icc (sInf I) (sSup I)) = 1 :=
    le_antisymm
      ((measure_eq_measure_of_null_sdiff Set.Ioo_subset_Icc_self hdiff) ▸ hvol ▸ measure_mono hoo)
      (hvol ▸ measure_mono hcc)
  rw [Real.volume_Icc] at hvol_cc
  have hsub_eq : sSup I - sInf I = 1 := by
    have h0 : 0 ≤ sSup I - sInf I := sub_nonneg.mpr hle
    have h1 : ENNReal.ofReal (sSup I - sInf I) = ENNReal.ofReal 1 := by simpa using hvol_cc
    exact (ENNReal.ofReal_eq_ofReal_iff h0 zero_le_one).mp h1
  have hsup_eq : sSup I = sInf I + 1 := by linarith
  refine ⟨sInf I, hsup_eq ▸ hoo, hsup_eq ▸ hcc⟩

theorem isAxisUnitCube_iff {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsAxisUnitCube Q ↔
      ∃ I : Fin n → Set ℝ, (∀ i, IsUnitInterval (I i)) ∧
        Q = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i} := Iff.rfl

theorem isAxisUnitCube_closed {n : ℕ} (a : Fin n → ℝ) :
    IsAxisUnitCube {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (a i + 1)} :=
  ⟨fun i ↦ Set.Icc (a i) (a i + 1), fun i ↦ isUnitInterval_Icc (a i), rfl⟩

theorem IsAxisUnitCube.measurableSet {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisUnitCube Q) : MeasurableSet Q := by
  rcases hQ with ⟨I, hI, rfl⟩
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi I) := by ext x; simp [Set.mem_pi]
  rw [heq]
  exact (MeasurableSet.univ_pi fun i ↦ (hI i).measurableSet).preimage
    (PiLp.volume_preserving_ofLp (Fin n)).measurable

theorem IsAxisUnitCube.volume_eq_one {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisUnitCube Q) : volume Q = 1 := by
  rcases hQ with ⟨I, hI, rfl⟩
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi I) := by ext x; simp [Set.mem_pi]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ (hI i).measurableSet).nullMeasurableSet, volume_pi_pi]
  simp [fun i ↦ (hI i).volume_eq_one]

theorem isAxisUnitCube_iff_ordConnected_volume {n : ℕ} (hn : 1 ≤ n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} :
    IsAxisUnitCube Q ↔
      ∃ I : Fin n → Set ℝ, (∀ i, Set.OrdConnected (I i)) ∧
        (∀ i j, volume (I i) = volume (I j)) ∧
        volume Q = 1 ∧
        Q = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i} := by
  constructor
  · intro hQ
    have hvolQ : volume Q = 1 := hQ.volume_eq_one
    rcases hQ with ⟨I, hI, rfl⟩
    refine ⟨I, fun i ↦ (hI i).ordConnected, fun i j ↦ ?_, hvolQ, rfl⟩
    rw [(hI i).volume_eq_one, (hI j).volume_eq_one]
  · rintro ⟨I, hord, heq_vol, hvolQ, rfl⟩
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i} =
        (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi I) := by ext x; simp [Set.mem_pi]
    have hmeas : ∀ i, MeasurableSet (I i) := fun i ↦ (hord i).measurableSet
    have hprod : (∏ i : Fin n, volume (I i)) = 1 := by
      rwa [heq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
        (MeasurableSet.univ_pi hmeas).nullMeasurableSet, volume_pi_pi] at hvolQ
    have hvol_one : ∀ i : Fin n, volume (I i) = 1 := by
      intro i
      have hpow : volume (I i) ^ n = 1 := by
        calc volume (I i) ^ n
            = ∏ _j : Fin n, volume (I i) := by simp
          _ = ∏ j : Fin n, volume (I j) := Finset.prod_congr rfl fun j _ ↦ heq_vol i j
          _ = 1 := hprod
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : volume (I i) ^ n < 1 ^ n := (ENNReal.pow_lt_pow_left_iff (by omega)).mpr hlt
        rw [one_pow, hpow] at hlt1; exact lt_irrefl 1 hlt1
      · have hgt1 : 1 ^ n < volume (I i) ^ n := (ENNReal.pow_lt_pow_left_iff (by omega)).mpr hgt
        rw [one_pow, hpow] at hgt1; exact lt_irrefl 1 hgt1
    exact ⟨I, fun i ↦ (isUnitInterval_iff_ordConnected_volume).mpr ⟨hord i, hvol_one i⟩, rfl⟩

end UnitIntervalAndCube

section ExplicitConstructionAPI

theorem measurableSet_subintervalQ (N i : ℕ) : MeasurableSet (subintervalQ N i) :=
  measurableSet_Ico

theorem subintervalQ_subset_Ico {N i : ℕ} (hi : i < N) :
    subintervalQ N i ⊆ Set.Ico (0 : ℝ) 1 := by
  intro t ht
  rw [mem_subintervalQ_iff] at ht
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  have hi1 : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hi
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg i) hNpos.le) ht.1, ?_⟩
  exact lt_of_lt_of_le ht.2 ((div_le_one hNpos).mpr hi1)

theorem volume_subintervalQ {N i : ℕ} (hN : 1 ≤ N) :
    volume (subintervalQ N i) = ENNReal.ofReal (1 / (N : ℝ)) := by
  rw [subintervalQ_def, Real.volume_Ico]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNne]; ring

theorem exists_subintervalQ_mem {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ i < N, t ∈ subintervalQ N i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨⌊t * (N : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg ht.1 hNpos.le)).mpr (by nlinarith [ht.2]), ?_⟩
  rw [mem_subintervalQ_iff, div_le_iff₀ hNpos, lt_div_iff₀ hNpos]
  exact ⟨Nat.floor_le (mul_nonneg ht.1 hNpos.le), Nat.lt_floor_add_one (t * (N : ℝ))⟩

theorem measurableSet_deletedUnitInterval (N i : ℕ) :
    MeasurableSet (deletedUnitInterval N i) :=
  measurableSet_Ico.diff (measurableSet_subintervalQ N i)

theorem deletedUnitInterval_subset_Ico (N i : ℕ) :
    deletedUnitInterval N i ⊆ Set.Ico (0 : ℝ) 1 :=
  Set.sdiff_subset

theorem volume_deletedUnitInterval {N i : ℕ} (hN : 1 ≤ N) (hi : i < N) :
    volume (deletedUnitInterval N i) = ENNReal.ofReal (1 - 1 / (N : ℝ)) := by
  have hfin : volume (subintervalQ N i) ≠ ⊤ := by
    rw [volume_subintervalQ hN]; exact ENNReal.ofReal_ne_top
  rw [deletedUnitInterval_def,
    measure_sdiff (subintervalQ_subset_Ico hi)
      (measurableSet_subintervalQ N i).nullMeasurableSet hfin,
    volume_subintervalQ hN, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]

@[simp]
theorem blockEnd_one (N : ℕ) : blockEnd N 1 = 1 := by
  rw [blockEnd_def]
  simp

theorem blockEnd_strictMono (N : ℕ) : StrictMono (blockEnd N) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [blockEnd_succ]
  have hpos : 0 < (N + 1) ^ k := pow_pos (Nat.succ_pos N) k
  omega

theorem blockEnd_sub_eq_pow (N k : ℕ) :
    blockEnd N (k + 1) - blockEnd N k = (N + 1) ^ k := by
  rw [blockEnd_succ]; omega

theorem blockEnd_succ_eq_add_mul (N k : ℕ) :
    blockEnd N (k + 1) = 1 + (N + 1) * blockEnd N k := by
  induction k with
  | zero =>
    rw [blockEnd_def, blockEnd_def]
    simp
  | succ k ih =>
    have h1 : blockEnd N (k + 1 + 1) = 1 + (N + 1) * (blockEnd N k + (N + 1) ^ k) := by
      calc blockEnd N (k + 1 + 1)
          = blockEnd N (k + 1) + (N + 1) ^ (k + 1) := blockEnd_succ N (k + 1)
        _ = 1 + (N + 1) * blockEnd N k + (N + 1) ^ k * (N + 1) := by rw [ih, pow_succ]
        _ = 1 + (N + 1) * (blockEnd N k + (N + 1) ^ k) := by ring
    rwa [← blockEnd_succ N k] at h1

theorem blockEnd_div_eq {N k : ℕ} (hk : 1 ≤ k) :
    (blockEnd N k : ℝ) / ((N : ℝ) + 1) =
      (blockEnd N (k - 1) : ℝ) + 1 / ((N : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub]
  have hcast : (blockEnd N (m + 1) : ℝ) =
      1 + ((N : ℝ) + 1) * (blockEnd N m : ℝ) := by
    exact_mod_cast blockEnd_succ_eq_add_mul N m
  have hne : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [hcast]; field_simp [hne]; ring

theorem blockEnd_prev_lt_div (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (blockEnd N (k - 1) : ℝ) < (blockEnd N k : ℝ) / ((N : ℝ) + 1) := by
  rw [blockEnd_div_eq hk]
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  linarith

theorem lt_blockEnd_blockIndex_succ (N m : ℕ) :
    m < blockEnd N (blockIndex N m + 1) :=
  Nat.find_spec (exists_lt_blockEnd_succ N m)

theorem blockEnd_blockIndex_le (N m : ℕ) :
    blockEnd N (blockIndex N m) ≤ m := by
  rcases eq_or_ne (blockIndex N m) 0 with h0 | hne
  · simp [h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hlt : k < blockIndex N m := by omega
    have hnot := Nat.find_min (exists_lt_blockEnd_succ N m) hlt
    rw [hk]; exact not_lt.mp hnot

theorem blockIndex_eq_of_le_lt {N m k : ℕ}
    (hle : blockEnd N k ≤ m) (hlt : m < blockEnd N (k + 1)) :
    blockIndex N m = k := by
  refine le_antisymm (Nat.find_min' (exists_lt_blockEnd_succ N m) hlt) ?_
  by_contra hlt'
  have hsucc : blockIndex N m + 1 ≤ k := by omega
  have hmono := (blockEnd_strictMono N).monotone hsucc
  have hm := lt_blockEnd_blockIndex_succ N m
  omega

@[simp]
theorem blockIndex_zero (N : ℕ) : blockIndex N 0 = 0 :=
  blockIndex_eq_of_le_lt (by simp) (by simp)

theorem avoidPiece_zero (N : ℕ) : avoidPiece N 0 = deletedUnitInterval N 0 := by
  rw [avoidPiece_def, Int.natAbs_zero, blockIndex_zero]
  simp

theorem avoidPiece_neg_eq_translate (N : ℕ) (m : ℤ) :
    avoidPiece N m = (fun x ↦ (2 * (m : ℝ)) + x) '' avoidPiece N (-m) := by
  ext x
  simp only [mem_avoidPiece_iff, Set.mem_image]
  have hnat : (-m).natAbs = m.natAbs := Int.natAbs_neg m
  constructor
  · intro hx
    refine ⟨x - 2 * (m : ℝ), ?_, by ring⟩
    have hsub : x - 2 * (m : ℝ) - ((-m : ℤ) : ℝ) = x - (m : ℝ) := by push_cast; ring
    rwa [hsub, hnat]
  · rintro ⟨y, hy, rfl⟩
    have hsub : 2 * (m : ℝ) + y - (m : ℝ) = y - ((-m : ℤ) : ℝ) := by push_cast; ring
    rwa [hsub, ← hnat]

theorem avoidPiece_subset_Ico (N : ℕ) (m : ℤ) :
    avoidPiece N m ⊆ Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
  rintro x ⟨t, ht, rfl⟩
  have ht' := deletedUnitInterval_subset_Ico N (blockIndex N m.natAbs % N) ht
  exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩

theorem measurableSet_avoidPiece (N : ℕ) (m : ℤ) :
    MeasurableSet (avoidPiece N m) := by
  have heq : avoidPiece N m =
      (fun x : ℝ ↦ x - (m : ℝ)) ⁻¹'
        deletedUnitInterval N (blockIndex N m.natAbs % N) := by
    ext x; simp [mem_avoidPiece_iff]
  rw [heq]
  exact (measurableSet_deletedUnitInterval N _).preimage
    (measurable_id.sub measurable_const)

theorem volume_avoidPiece {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    volume (avoidPiece N m) = ENNReal.ofReal (1 - 1 / (N : ℝ)) := by
  have heq : avoidPiece N m =
      (fun x : ℝ ↦ x + (-(m : ℝ))) ⁻¹'
        deletedUnitInterval N (blockIndex N m.natAbs % N) := by
    ext x; simp [mem_avoidPiece_iff, sub_eq_add_neg]
  rw [heq, measure_preimage_add_right]
  exact volume_deletedUnitInterval hN (Nat.mod_lt _ hN)

theorem avoidSet_inter_Ico (N : ℕ) (m : ℤ) :
    avoidSet N ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1) = avoidPiece N m := by
  ext x
  simp only [Set.mem_inter_iff, mem_avoidSet_iff]
  constructor
  · rintro ⟨⟨k, hxk⟩, hxI⟩
    have hxkI := avoidPiece_subset_Ico N k hxk
    have hkm : k = m := by
      have h1 : (k : ℝ) < (m : ℝ) + 1 := lt_of_le_of_lt hxkI.1 hxI.2
      have h2 : (m : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt hxI.1 hxkI.2
      have hk1 : k ≤ m := Int.lt_add_one_iff.mp (by exact_mod_cast h1)
      have hm1 : m ≤ k := Int.lt_add_one_iff.mp (by exact_mod_cast h2)
      exact le_antisymm hk1 hm1
    exact hkm ▸ hxk
  · intro hxm
    exact ⟨⟨m, hxm⟩, avoidPiece_subset_Ico N m hxm⟩

theorem mem_avoidSet_iff_fract {N : ℕ} {x : ℝ} :
    x ∈ avoidSet N ↔
      Int.fract x ∉ subintervalQ N (blockIndex N ⌊x⌋.natAbs % N) := by
  rw [mem_avoidSet_iff]
  constructor
  · rintro ⟨m, hxm⟩
    have hxI := avoidPiece_subset_Ico N m hxm
    have hfl : ⌊x⌋ = m := Int.floor_eq_on_Ico m x hxI
    rw [mem_avoidPiece_iff, mem_deletedUnitInterval_iff] at hxm
    have hfr : Int.fract x = x - (m : ℝ) := by rw [Int.fract, hfl]
    rw [hfl, hfr]
    exact hxm.2
  · intro hnot
    refine ⟨⌊x⌋, ?_⟩
    rw [mem_avoidPiece_iff, mem_deletedUnitInterval_iff]
    have hfr : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
    rw [← hfr]
    exact ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, hnot⟩

theorem measurableSet_avoidSet (N : ℕ) : MeasurableSet (avoidSet N) :=
  MeasurableSet.iUnion fun m ↦ measurableSet_avoidPiece N m

theorem volume_avoidSet_inter_Icc {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    volume (avoidSet N ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) =
      ENNReal.ofReal (1 - 1 / (N : ℝ)) := by
  have hsub : avoidSet N ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1) ⊆
      avoidSet N ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
    Set.inter_subset_inter_right _ Set.Ico_subset_Icc_self
  have hdiff : (avoidSet N ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) \
      (avoidSet N ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)) ⊆ {((m : ℝ) + 1)} := by
    rintro x ⟨⟨_, hcc⟩, hnot⟩
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hnot ⟨‹_›, hcc.1, lt_of_le_of_ne hcc.2 hne⟩
  have hnull : volume ((avoidSet N ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) \
      (avoidSet N ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1))) = 0 :=
    measure_mono_null hdiff Real.volume_singleton
  rw [← measure_eq_measure_of_null_sdiff hsub hnull, avoidSet_inter_Ico]
  exact volume_avoidPiece hN m

end ExplicitConstructionAPI

section SqIntervalExample

theorem measurableSet_sqIntervalUnion : MeasurableSet sqIntervalUnion :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

theorem volume_sqIntervalUnion : volume sqIntervalUnion = ⊤ := by
  have hdisj : Pairwise (Function.onFun Disjoint
      fun n : ℕ ↦ Set.Ico ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij1 : i + 1 ≤ j := hlt
      have hsq : (i : ℝ) ^ 2 + 1 ≤ (j : ℝ) ^ 2 := by
        have hnat : i ^ 2 + 1 ≤ j ^ 2 := by nlinarith
        exact_mod_cast hnat
      linarith [hxi.2, hxj.1]
    · have hji1 : j + 1 ≤ i := hgt
      have hsq : (j : ℝ) ^ 2 + 1 ≤ (i : ℝ) ^ 2 := by
        have hnat : j ^ 2 + 1 ≤ i ^ 2 := by nlinarith
        exact_mod_cast hnat
      linarith [hxj.2, hxi.1]
  have hsub : (⋃ n : ℕ, Set.Ico ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1)) ⊆ sqIntervalUnion :=
    Set.iUnion_mono fun n ↦ Set.Ico_subset_Icc_self
  have hsum : volume (⋃ n : ℕ, Set.Ico ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1)) = ⊤ := by
    rw [measure_iUnion hdisj fun _ ↦ measurableSet_Ico]
    have hconst : ∀ n : ℕ, volume (Set.Ico ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1)) = 1 := by
      intro n; rw [Real.volume_Ico]; simp
    simp_rw [hconst]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact top_unique (hsum ▸ measure_mono hsub)

theorem not_containsInfArithProg_sqIntervalUnion :
    ¬ ContainsInfArithProg sqIntervalUnion := by
  rintro ⟨x, -, Δ, hΔ, hsub⟩
  rcases lt_or_gt_of_ne hΔ with hΔneg | hΔpos
  · obtain ⟨k, hk⟩ := exists_nat_gt (x / (-Δ))
    have hneg_pos : 0 < -Δ := neg_pos.mpr hΔneg
    have hlt0 : x + (k : ℝ) • Δ < 0 := by
      rw [smul_eq_mul]
      have hmul := (div_lt_iff₀ hneg_pos).mp hk
      linarith
    have hmem : x + (k : ℝ) • Δ ∈ sqIntervalUnion := hsub ⟨k, rfl⟩
    obtain ⟨n, hn, -⟩ := mem_sqIntervalUnion_iff.mp hmem
    have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (max x Δ)
    have hNx : x < (N : ℝ) := lt_of_le_of_lt (le_max_left x Δ) hN
    have hNΔ : Δ < (N : ℝ) := lt_of_le_of_lt (le_max_right x Δ) hN
    have hx_le : x ≤ (N : ℝ) ^ 2 + 1 := by
      have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) N
      linarith
    have hex : ∃ k : ℕ, ((N : ℝ) ^ 2 + 1) < x + (k : ℝ) * Δ := by
      obtain ⟨k, hk⟩ := exists_nat_gt (((N : ℝ) ^ 2 + 1 - x) / Δ)
      exact ⟨k, by linarith [(div_lt_iff₀ hΔpos).mp hk]⟩
    classical
    let k := Nat.find hex
    have hk_gt : (N : ℝ) ^ 2 + 1 < x + (k : ℝ) * Δ := Nat.find_spec hex
    have hk_ne : k ≠ 0 := by
      intro hk0
      have : (N : ℝ) ^ 2 + 1 < x := by simpa [k, hk0] using hk_gt
      linarith
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hk'_le : x + (k' : ℝ) * Δ ≤ (N : ℝ) ^ 2 + 1 := by
      have hmin : ¬ (N : ℝ) ^ 2 + 1 < x + (k' : ℝ) * Δ :=
        Nat.find_min hex (by change k' < k; rw [hk']; exact Nat.lt_succ_self k')
      exact le_of_not_gt hmin
    have hk_lt : x + (k : ℝ) * Δ < ((N + 1 : ℕ) : ℝ) ^ 2 := by
      have hstep : x + (k : ℝ) * Δ = x + (k' : ℝ) * Δ + Δ := by
        rw [hk', Nat.cast_succ]; ring
      have hsq_eq : ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1 := by
        push_cast; ring
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hmem : x + (k : ℝ) • Δ ∈ sqIntervalUnion := hsub ⟨k, rfl⟩
    obtain ⟨m, hm_lo, hm_hi⟩ := mem_sqIntervalUnion_iff.mp hmem
    rw [smul_eq_mul] at hm_lo hm_hi
    rcases le_or_gt m N with hmN | hNm
    · have hm_sq : (m : ℝ) ^ 2 + 1 ≤ (N : ℝ) ^ 2 + 1 := by
        have hcast : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left hmN 2
        linarith
      linarith
    · have hN1m : N + 1 ≤ m := hNm
      have hm_sq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left hN1m 2
      linarith

end SqIntervalExample

section Witnesses

theorem not_containsInfArithProg_Icc_witness :
    (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1) ∧ ¬ ContainsInfArithProg (Set.Icc (0 : ℝ) 1) := by
  refine ⟨?_, not_containsInfArithProg_of_isBounded (Metric.isBounded_Icc 0 1)⟩
  rw [Real.volume_Icc]; simp

theorem avoidSet_nondegenerate_witness :
    (1 / 2 : ℝ) ∈ avoidSet 2 ∧
      volume (avoidSet 2 ∩ Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [mem_avoidSet_iff]
    refine ⟨0, ?_⟩
    rw [avoidPiece_zero, mem_deletedUnitInterval_iff, mem_subintervalQ_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · have h := volume_avoidSet_inter_Icc (by decide : 1 ≤ 2) 0
    have hcast : Set.Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) = Set.Icc (0 : ℝ) 1 := by norm_num
    have heq : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rwa [hcast, heq] at h

end Witnesses

end Papers.arxiv_2205_04786
