module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sibaprasad Barik, Bappa Bisai, "A
   generalization of Ando's dilation, and isometric dilations for a class of tuples of
   $q$-commuting contractions", arXiv:2210.10617, https://arxiv.org/abs/2210.10617. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_10617.SzegoRotationalShifts

/-!
# Szegő Positivity Model Map and Isometric Dilations of Pure Tuples

This module formalizes Theorems 3.4 and 3.5 of `arXiv:2210.10617v1` under standard Lean axioms,
together with a concrete non-vacuity witness and three compiling counterexamples backing the
source discrepancies in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2210_10617.qTriPhase`, `Papers.arxiv_2210_10617.norm_qTriPhase`,
  `Papers.arxiv_2210_10617.orderedTuplePow_adjoint_add_single`,
  `Papers.arxiv_2210_10617.norm_orderedSubsetProd_adjoint_pow_eq`,
  `Papers.arxiv_2210_10617.szegoModelMap`, `Papers.arxiv_2210_10617.szegoModelMap_apply_coe`,
  `Papers.arxiv_2210_10617.norm_szegoModelMap_le`,
  `Papers.arxiv_2210_10617.szegoModelMap_comp_adjoint`,
  `Papers.arxiv_2210_10617.tendsto_szegoModelMap_norm_sq`: explicit Szegő model map
  $\Pi : H \to H^2_{\mathcal{D}_{T^*}}(\mathbb{D}^n)$, adjoint intertwining, and norm limit.
- `Papers.arxiv_2210_10617.pure_szego_isometric_dilation`: every pure $q$-commuting contraction
  tuple satisfying Szegő positivity dilates isometrically to rotational shifts on
  $H^2_{\mathcal{D}_{T^*}}(\mathbb{D}^n)$.
- `Papers.arxiv_2210_10617.szego_positivity_nonvacuity_witness`: concrete pure anti-commuting
  contraction pair on $\mathbb{C}^2$ verifying the dilation theorem.
- `Papers.arxiv_2210_10617.erratum_doublyQCommuting_diag_counterexample`,
  `Papers.arxiv_2210_10617.erratum_szego_norm_formula_nonadjoint_counterexample`,
  `Papers.arxiv_2210_10617.erratum_principal_sqrt_not_qCommuting_counterexample`: compiling
  counterexamples for the three source discrepancies in Section 3.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Theorem 3.4 (`\label{dilation for szego tuple}`, lines 723–778):
    `qTriPhase`, `szegoModelMap`, `szegoModelMap_comp_adjoint`,
    `tendsto_szegoModelMap_norm_sq`.
  - Theorem 3.5 (`\label{pure-dil}`, lines 780–792):
    `pure_szego_isometric_dilation`.

## Formalization Notes

- `main.tex` lines 570–572 and 704: the doubly $q$-commuting relation
  $T_i T_j^* = \overline{q(i,j)} T_j^* T_i$ holds for $i \neq j$, not $i = j$
  (`erratum_doublyQCommuting_diag_counterexample`).
- `main.tex` line 737: the norm limit formula requires $\|T_F^{*l} h\|^2$ as in line 775 rather
  than $\|T_F^l h\|^2$ (`erratum_szego_norm_formula_nonadjoint_counterexample`).
- `main.tex` line 602: taking the principal square root $q(m,i)^{1/2}$ for all pairs without
  conjugate symmetry $q(j,i)^{1/2} = \overline{q(i,j)^{1/2}}$ breaks $q$-commutativity of the
  rotational shifts (`erratum_principal_sqrt_not_qCommuting_counterexample`).
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal

universe u

section SzegoModel

/-- Upper-triangular phase factor $\prod_{1 \le i < j \le n} q(i,j)^{k_i k_j / 2}$ entering
the Szegő model map $\Pi$. -/
noncomputable def qTriPhase {n : ℕ} (q : Fin n → Fin n → ℂ) (k : Fin n →₀ ℕ) : ℂ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, qSqrt q i j ^ (k i * k j)

theorem qTriPhase_def {n : ℕ} (q : Fin n → Fin n → ℂ) (k : Fin n →₀ ℕ) :
    qTriPhase q k = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, qSqrt q i j ^ (k i * k j) := by
  rfl

/-- Every upper-triangular phase factor `qTriPhase q k` has modulus `1`. -/
theorem norm_qTriPhase {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (k : Fin n →₀ ℕ) : ‖qTriPhase q k‖ = 1 := by
  rw [qTriPhase_def, norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ by rw [norm_pow, hq.norm_qSqrt i j, one_pow]

private lemma qTriPhase_add_single {n : ℕ} (q : Fin n → Fin n → ℂ) (k : Fin n →₀ ℕ)
    (m : Fin n) :
    qTriPhase q (k + Finsupp.single m 1) =
      qTriPhase q k *
        ((∏ i ∈ Finset.Iio m, qSqrt q i m ^ k i) *
         (∏ j ∈ Finset.Ioi m, qSqrt q m j ^ k j)) := by
  rw [qTriPhase_def, qTriPhase_def]
  have hexp : ∀ i j : Fin n, i < j →
      (k + Finsupp.single m (1 : ℕ)) i * (k + Finsupp.single m (1 : ℕ)) j =
        k i * k j + (if i = m then k j else if j = m then k i else 0) := by
    intro i j hlt
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases him : i = m
    · have hmj : m ≠ j := him ▸ ne_of_lt hlt
      simp [him, hmj]; ring
    · by_cases hjm : j = m
      · have hmi : m ≠ i := hjm ▸ ne_of_gt hlt
        simp [him, hjm, hmi]; ring
      · have hmi : m ≠ i := Ne.symm him
        have hmj : m ≠ j := Ne.symm hjm
        simp [him, hjm, hmi, hmj]
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        qSqrt q i j ^ ((k + Finsupp.single m (1 : ℕ)) i * (k + Finsupp.single m (1 : ℕ)) j)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, qSqrt q i j ^ (k i * k j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          qSqrt q i j ^ (if i = m then k j else if j = m then k i else 0)) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ by
      rw [hexp i j (Finset.mem_Ioi.mp hj), pow_add]
  have hrow : ∀ i : Fin n,
      (∏ j ∈ Finset.Ioi i, qSqrt q i j ^ (if i = m then k j else if j = m then k i else 0)) =
        if i = m then ∏ j ∈ Finset.Ioi m, qSqrt q m j ^ k j
        else if i < m then qSqrt q i m ^ k i else 1 := fun i ↦ by
    by_cases him : i = m
    · subst him; simp
    · by_cases hilt : i < m
      · simp only [him, hilt, ↓reduceIte]
        rw [Finset.prod_eq_single m (fun j _ hjm ↦ by simp [hjm])
          (fun h ↦ absurd (Finset.mem_Ioi.mpr hilt) h)]
        simp
      · simp only [him, hilt, ↓reduceIte]
        exact Finset.prod_eq_one fun j hj ↦ by
          have hjm : j ≠ m := fun h ↦ hilt (h ▸ Finset.mem_Ioi.mp hj)
          simp [hjm]
  rw [h1]; congr 1; simp_rw [hrow]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [↓reduceIte]
  rw [mul_comm]
  congr 1
  rw [show Finset.Iio m = (Finset.univ.erase m).filter (· < m) by
      ext i
      simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ ⟨ne_of_lt h, h⟩, fun h ↦ h.2⟩,
    Finset.prod_filter]
  exact Finset.prod_congr rfl fun i hi ↦ by simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]

private lemma qTriPhase_add_single_mul_conj_monomialWeight {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (k : Fin n →₀ ℕ) (m : Fin n) :
    qTriPhase q (k + Finsupp.single m 1) *
        monomialWeight (fun j ↦ starRingEnd ℂ (qSqrt q m j)) k =
      qTriPhase q k * ∏ i ∈ Finset.Iio m, q i m ^ k i := by
  classical
  rw [qTriPhase_add_single q k m]
  have hm_eq : monomialWeight (fun j ↦ starRingEnd ℂ (qSqrt q m j)) k =
      (∏ j ∈ Finset.Iio m, starRingEnd ℂ (qSqrt q m j) ^ k j) *
        (∏ j ∈ Finset.Ioi m, starRingEnd ℂ (qSqrt q m j) ^ k j) := by
    rw [monomialWeight_def, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)
      (fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, pow_zero]),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), qSqrt_self, map_one,
      one_pow, one_mul]
    have hunion : Finset.univ.erase m = Finset.Iio m ∪ Finset.Ioi m := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      rcases lt_trichotomy j m with h | rfl | h
      · simp [h, ne_of_lt h]
      · simp
      · simp [h, ne_of_gt h]
    have hdisj : Disjoint (Finset.Iio m) (Finset.Ioi m) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
    rw [hunion, Finset.prod_union hdisj]
  have hright : (∏ j ∈ Finset.Ioi m, qSqrt q m j ^ k j) *
      (∏ j ∈ Finset.Ioi m, starRingEnd ℂ (qSqrt q m j) ^ k j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [← mul_pow, hq.qSqrt_mul_conj_self m j, one_pow]
  have hleft : (∏ i ∈ Finset.Iio m, qSqrt q i m ^ k i) *
      (∏ j ∈ Finset.Iio m, starRingEnd ℂ (qSqrt q m j) ^ k j) =
      ∏ i ∈ Finset.Iio m, q i m ^ k i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← mul_pow, qSqrt_symm_conj q i m, Complex.conj_conj, ← sq, hq.sq_qSqrt i m]
  rw [hm_eq]
  calc (qTriPhase q k *
          ((∏ i ∈ Finset.Iio m, qSqrt q i m ^ k i) *
           (∏ j ∈ Finset.Ioi m, qSqrt q m j ^ k j))) *
        ((∏ j ∈ Finset.Iio m, starRingEnd ℂ (qSqrt q m j) ^ k j) *
         (∏ j ∈ Finset.Ioi m, starRingEnd ℂ (qSqrt q m j) ^ k j))
      = qTriPhase q k *
          (((∏ i ∈ Finset.Iio m, qSqrt q i m ^ k i) *
            (∏ j ∈ Finset.Iio m, starRingEnd ℂ (qSqrt q m j) ^ k j)) *
           ((∏ j ∈ Finset.Ioi m, qSqrt q m j ^ k j) *
            (∏ j ∈ Finset.Ioi m, starRingEnd ℂ (qSqrt q m j) ^ k j))) := by ring
    _ = qTriPhase q k * ∏ i ∈ Finset.Iio m, q i m ^ k i := by rw [hleft, hright, mul_one]

private lemma pow_comp_of_qComm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H} (hcomm : IsQCommuting q T)
    (i m : Fin n) (e : ℕ) :
    (T i ^ e) ∘L T m = q i m ^ e • (T m ∘L (T i ^ e)) := by
  have hqc := isQCommuting_iff.mp hcomm
  induction e with
  | zero => ext x; simp
  | succ e ih =>
    calc (T i ^ (e + 1)) ∘L T m
        = (T i ∘L (T i ^ e)) ∘L T m := by rw [pow_succ', ContinuousLinearMap.mul_def]
      _ = T i ∘L ((T i ^ e) ∘L T m) := comp_assoc _ _ _
      _ = T i ∘L (q i m ^ e • (T m ∘L (T i ^ e))) := by rw [ih]
      _ = q i m ^ e • ((T i ∘L T m) ∘L (T i ^ e)) := by rw [comp_smul, comp_assoc]
      _ = q i m ^ e • ((q i m • (T m ∘L T i)) ∘L (T i ^ e)) := by rw [hqc i m]
      _ = (q i m ^ e * q i m) • (T m ∘L (T i ∘L (T i ^ e))) := by
          rw [smul_comp, smul_smul, comp_assoc]
      _ = q i m ^ (e + 1) • (T m ∘L (T i ^ (e + 1))) := by
          rw [← pow_succ (q i m)]; congr 2; rw [pow_succ', ContinuousLinearMap.mul_def]

private lemma list_prod_pow_comp_single {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hcomm : IsQCommuting q T) (k : Fin n →₀ ℕ) (m : Fin n) :
    ∀ L : List (Fin n),
      (L.map fun j ↦ T j ^ k j).prod ∘L T m =
        (L.map fun j ↦ q j m ^ k j).prod • (T m ∘L (L.map fun j ↦ T j ^ k j).prod)
  | [] => by ext x; simp
  | a :: L => by
    have ih := list_prod_pow_comp_single hcomm k m L
    simp only [List.map_cons, List.prod_cons]
    change ((T a ^ k a) ∘L (L.map fun j ↦ T j ^ k j).prod) ∘L T m =
      (q a m ^ k a * (L.map fun j ↦ q j m ^ k j).prod) •
        (T m ∘L ((T a ^ k a) ∘L (L.map fun j ↦ T j ^ k j).prod))
    rw [comp_assoc, ih, comp_smul, ← comp_assoc, pow_comp_of_qComm hcomm a m (k a),
      smul_comp, smul_smul, mul_comm (q a m ^ k a), comp_assoc]

private lemma list_prod_pow_add_single_of_pairwise {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hcomm : IsQCommuting q T) (k : Fin n →₀ ℕ) (m : Fin n) :
    ∀ {L : List (Fin n)}, L.Pairwise (· < ·) → m ∈ L →
      (L.map fun j ↦ T j ^ (k + Finsupp.single m (1 : ℕ)) j).prod =
        (∏ j ∈ L.toFinset with j < m, q j m ^ k j) •
          (T m ∘L (L.map fun j ↦ T j ^ k j).prod)
  | [], _, hm => by cases hm
  | a :: L, hpair, hm => by
    rw [List.pairwise_cons] at hpair
    by_cases ham : a = m
    · subst ham
      have hL : (L.map fun j ↦ T j ^ (k + Finsupp.single a (1 : ℕ)) j) =
          L.map (fun j ↦ T j ^ k j) := by
        refine List.map_congr_left fun j hj ↦ ?_
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_gt (hpair.1 j hj)), add_zero]
      have hfilt : (List.toFinset (a :: L)).filter (· < a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro j hj
        rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl | hjL
        · exact irrefl _
        · exact not_lt_of_gt (hpair.1 j hjL)
      simp only [List.map_cons, List.prod_cons, hL, hfilt, Finset.prod_empty, one_smul]
      change (T a ^ (k + Finsupp.single a (1 : ℕ)) a) ∘L _ = T a ∘L ((T a ^ k a) ∘L _)
      rw [Finsupp.add_apply, Finsupp.single_eq_same, pow_succ', ContinuousLinearMap.mul_def,
        comp_assoc]
    · have hmL : m ∈ L := (List.mem_cons.mp hm).resolve_left (Ne.symm ham)
      have ih := list_prod_pow_add_single_of_pairwise hcomm k m hpair.2 hmL
      have haL : a ∉ L := fun hmem ↦ lt_irrefl a (hpair.1 a hmem)
      have hfilt : (List.toFinset (a :: L)).filter (· < m) =
          insert a ((List.toFinset L).filter (· < m)) := by
        ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | hmem, hlt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hmem, hlt⟩
        · rintro (rfl | ⟨hmem, hlt⟩)
          · exact ⟨Or.inl rfl, hpair.1 m hmL⟩
          · exact ⟨Or.inr hmem, hlt⟩
      have ha_nmem : a ∉ (List.toFinset L).filter (· < m) := fun h ↦
        haL (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      rw [List.map_cons, List.prod_cons, Finsupp.add_apply, Finsupp.single_eq_of_ne ham,
        add_zero, ih, ContinuousLinearMap.mul_def, comp_smul, ← comp_assoc,
        pow_comp_of_qComm hcomm a m (k a), smul_comp, smul_smul, hfilt,
        Finset.prod_insert ha_nmem, comp_assoc, mul_comm (q a m ^ k a)]
      rfl

private lemma orderedTuplePow_add_single {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hcomm : IsQCommuting q T) (k : Fin n →₀ ℕ) (m : Fin n) :
    orderedTuplePow T (k + Finsupp.single m 1) =
      (∏ j ∈ Finset.Iio m, q j m ^ k j) • (T m ∘L orderedTuplePow T k) := by
  have hprod := list_prod_pow_add_single_of_pairwise hcomm k m
    (List.pairwise_lt_finRange n) (List.mem_finRange m)
  have hfilt : (List.toFinset (List.finRange n)).filter (· < m) = Finset.Iio m := by ext j; simp
  rw [hfilt] at hprod
  rw [orderedTuplePow_def, hprod, ← orderedTuplePow_def]

/-- Exact phase relation for `(orderedTuplePow T (k + Finsupp.single m 1))†`. -/
theorem orderedTuplePow_adjoint_add_single {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hcomm : IsQCommuting q T) (k : Fin n →₀ ℕ) (m : Fin n) :
    (orderedTuplePow T (k + Finsupp.single m 1))† =
      starRingEnd ℂ (∏ j ∈ Finset.Iio m, q j m ^ k j) •
        ((orderedTuplePow T k)† ∘L (T m)†) := by
  rw [orderedTuplePow_add_single hcomm k m, ← star_eq_adjoint, star_smul, star_eq_adjoint,
    adjoint_comp]
  rfl

private lemma orderedTuplePow_comp_single_unimodular {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hcomm : IsQCommuting q T) (k : Fin n →₀ ℕ) (m : Fin n) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedTuplePow T k ∘L T m = ω • orderedTuplePow T (k + Finsupp.single m 1) := by
  let ω₁ : ℂ := ∏ j ∈ Finset.Iio m, q j m ^ k j
  let ω₂ : ℂ := ((List.finRange n).map fun j ↦ q j m ^ k j).prod
  have hω₁ : ‖ω₁‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ ↦ by rw [norm_pow, hq.norm_eq_one j m, one_pow]
  have hω₂ : ‖ω₂‖ = 1 := by
    have hL : ∀ L : List (Fin n), ‖(L.map fun j ↦ q j m ^ k j).prod‖ = 1 := fun L ↦ by
      induction L with
      | nil => simp
      | cons j L ih =>
        rw [List.map_cons, List.prod_cons, norm_mul, norm_pow, hq.norm_eq_one j m, one_pow,
          one_mul, ih]
    exact hL (List.finRange n)
  refine ⟨ω₂ * starRingEnd ℂ ω₁, by rw [norm_mul, hω₂, RCLike.norm_conj, hω₁, mul_one], ?_⟩
  have hconj : starRingEnd ℂ ω₁ * ω₁ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω₁, one_pow, Complex.ofReal_one]
  have hswap : T m ∘L orderedTuplePow T k =
      starRingEnd ℂ ω₁ • orderedTuplePow T (k + Finsupp.single m 1) := by
    rw [orderedTuplePow_add_single hcomm k m, smul_smul, hconj, one_smul]
  rw [orderedTuplePow_def, list_prod_pow_comp_single hcomm k m (List.finRange n),
    ← orderedTuplePow_def, hswap, smul_smul]

private lemma orderedTuplePow_comp_list_prod_unimodular {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hcomm : IsQCommuting q T) :
    ∀ (L : List (Fin n)) (k : Fin n →₀ ℕ),
      ∃ ω : ℂ, ‖ω‖ = 1 ∧
        orderedTuplePow T k ∘L (L.map T).prod =
          ω • orderedTuplePow T (k + (L.map fun i ↦ Finsupp.single i 1).sum)
  | [], k => ⟨1, by simp, by ext x; simp⟩
  | m :: L, k => by
    obtain ⟨ω₁, hω₁, hstep⟩ := orderedTuplePow_comp_single_unimodular hq hcomm k m
    obtain ⟨ω₂, hω₂, ih⟩ :=
      orderedTuplePow_comp_list_prod_unimodular hq hcomm L (k + Finsupp.single m 1)
    refine ⟨ω₁ * ω₂, by rw [norm_mul, hω₁, hω₂, mul_one], ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change orderedTuplePow T k ∘L (T m ∘L (L.map T).prod) = _
    rw [← comp_assoc, hstep, smul_comp, ih, smul_smul, add_assoc]

private lemma orderedTuplePow_comp_orderedSubsetProd_unimodular {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcomm : IsQCommuting q T)
    (k : Fin n →₀ ℕ) (F : Finset (Fin n)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedTuplePow T k ∘L orderedSubsetProd T F =
        ω • orderedTuplePow T (k + ∑ i ∈ F, Finsupp.single i 1) := by
  obtain ⟨ω, hω, hL⟩ := orderedTuplePow_comp_list_prod_unimodular hq hcomm (F.sort (· ≤ ·)) k
  have hcoe : (↑(F.sort (· ≤ ·)) : Multiset (Fin n)) = F.1 :=
    (Multiset.coe_eq_coe.mpr (Finset.sort_perm_toList F (· ≤ ·))).trans F.coe_toList
  have hsum : ((F.sort (· ≤ ·)).map fun i ↦ Finsupp.single i 1).sum =
      ∑ i ∈ F, Finsupp.single i 1 := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, hcoe]
  rw [hsum] at hL
  exact ⟨ω, hω, by rw [orderedSubsetProd_def, hL]⟩

private lemma norm_orderedSubsetProd_adjoint_comp_pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcomm : IsQCommuting q T)
    (F : Finset (Fin n)) (k : Fin n →₀ ℕ) (h : H) :
    ‖((orderedSubsetProd T F)†) (((orderedTuplePow T k)†) h)‖ =
      ‖((orderedTuplePow T (k + ∑ i ∈ F, Finsupp.single i 1))†) h‖ := by
  obtain ⟨ω, hω, heq⟩ := orderedTuplePow_comp_orderedSubsetProd_unimodular hq hcomm k F
  have hadj := congrArg star heq
  rw [star_smul] at hadj
  change (orderedTuplePow T k ∘L orderedSubsetProd T F)† =
    starRingEnd ℂ ω • (orderedTuplePow T (k + ∑ i ∈ F, Finsupp.single i 1))† at hadj
  rw [adjoint_comp] at hadj
  have happ := DFunLike.congr_fun hadj h
  rw [comp_apply] at happ
  rw [happ, smul_apply, norm_smul, RCLike.norm_conj, hω, one_mul]

private lemma orderedSubsetProd_pow_unimodular {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hcomm : IsQCommuting q T) (F : Finset (Fin n)) (l : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedSubsetProd T F ^ l = ω • orderedTuplePow T (∑ i ∈ F, Finsupp.single i l) := by
  induction l with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ l ih =>
    obtain ⟨ω₁, hω₁, hl⟩ := ih
    obtain ⟨ω₂, hω₂, hstep⟩ :=
      orderedTuplePow_comp_orderedSubsetProd_unimodular hq hcomm (∑ i ∈ F, Finsupp.single i l) F
    refine ⟨ω₁ * ω₂, by rw [norm_mul, hω₁, hω₂, mul_one], ?_⟩
    rw [pow_succ, ContinuousLinearMap.mul_def, hl, smul_comp, hstep, smul_smul,
      ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ (Finsupp.single_add i l 1).symm

/-- Norm equality relating iterated adjoints of $T_F$ to the ordered monomial $T^{* l e_F}$. -/
theorem norm_orderedSubsetProd_adjoint_pow_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hcomm : IsQCommuting q T)
    (F : Finset (Fin n)) (l : ℕ) (h : H) :
    ‖((orderedSubsetProd T F)† ^ l) h‖ =
      ‖((orderedTuplePow T (∑ i ∈ F, Finsupp.single i l))†) h‖ := by
  obtain ⟨ω, hω, heq⟩ := orderedSubsetProd_pow_unimodular hq hcomm F l
  have hadj := congrArg star heq
  rw [star_pow, star_smul] at hadj
  change ((orderedSubsetProd T F)† ^ l) = starRingEnd ℂ ω • (orderedTuplePow T _)† at hadj
  have happ := DFunLike.congr_fun hadj h
  rw [happ, smul_apply, norm_smul, RCLike.norm_conj, hω, one_mul]

private lemma norm_szegoDefectOp_sq_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hpos : SatisfiesSzegoPositivity T) (x : H) :
    ‖szegoDefectOp T x‖ ^ 2 =
      ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)†) x‖ ^ 2 := by
  rw [szegoDefectOp_def, norm_posSqrt_apply_sq (satisfiesSzegoPositivity_iff.mp hpos),
    szegoInv_def]
  change RCLike.re ⟪(∑ F : Finset (Fin n), ((-1 : ℂ) ^ F.card) •
      (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†)) x, x⟫_ℂ = _
  rw [sum_apply, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [smul_apply, comp_apply, inner_smul_left, ← adjoint_inner_right]
  have hsign : (starRingEnd ℂ) ((-1 : ℂ) ^ F.card) = (((-1 : ℝ) ^ F.card : ℝ) : ℂ) := by
    rw [map_pow, map_neg, map_one, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_pow]
  have hre : ∀ (r : ℝ) (z : ℂ), RCLike.re ((r : ℂ) * z) = r * RCLike.re z :=
    fun r z ↦ Complex.re_ofReal_mul r z
  rw [hsign, hre, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

private noncomputable def indexCube (n l : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range l).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

private lemma mem_indexCube_iff {n l : ℕ} {k : Fin n →₀ ℕ} :
    k ∈ indexCube n l ↔ ∀ i : Fin n, k i < l := by
  rw [indexCube, Finset.mem_map]
  exact ⟨fun ⟨f, hf, hfk⟩ i ↦ hfk ▸ Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i),
    fun hk ↦ ⟨Finsupp.equivFunOnFinite k, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (hk i), Finsupp.equivFunOnFinite.symm_apply_apply k⟩⟩

private lemma tendsto_indexCube (n : ℕ) :
    Filter.Tendsto (indexCube n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun k : Fin n →₀ ℕ ↦ Finset.univ.sup k) + 1, fun l hl k hk ↦ ?_⟩
  rw [mem_indexCube_iff]
  intro i
  have h1 : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
  have h2 : Finset.univ.sup k ≤ s.sup (fun k : Fin n →₀ ℕ ↦ Finset.univ.sup k) :=
    Finset.le_sup (f := fun k : Fin n →₀ ℕ ↦ Finset.univ.sup k) hk
  omega

private def finSuccFunEquiv (n : ℕ) : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by ext <;> simp
  right_inv f := by simp

private noncomputable def finsetSuccEquiv (n : ℕ) :
    (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) where
  toFun p := if p.1 then insert 0 (p.2.map (Fin.succEmb n)) else p.2.map (Fin.succEmb n)
  invFun F := ((0 ∈ F), (F.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn)
  left_inv p := by rcases p with ⟨b, F⟩; cases b <;> ext i <;> simp [Fin.succ_ne_zero]
  right_inv F := by
    by_cases h0 : (0 : Fin (n + 1)) ∈ F <;> ext i <;> cases i using Fin.cases with
    | zero => simp [h0]
    | succ j => simp [h0]

private lemma sum_finset_succ {n : ℕ} (G : Finset (Fin (n + 1)) → ℝ) :
    ∑ F : Finset (Fin (n + 1)), G F =
      ∑ F' : Finset (Fin n), G (F'.map (Fin.succEmb n)) +
      ∑ F' : Finset (Fin n), G (insert 0 (F'.map (Fin.succEmb n))) := by
  have heq : (∑ p : Bool × Finset (Fin n), G (finsetSuccEquiv n p)) =
      ∑ F : Finset (Fin (n + 1)), G F :=
    Fintype.sum_equiv (finsetSuccEquiv n) _ G (fun _ ↦ rfl)
  rw [← heq, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp [finsetSuccEquiv]

private lemma finset_succ_alt_sum {n : ℕ} (G : Finset (Fin (n + 1)) → ℝ)
    (H0 H1 : Finset (Fin n) → ℝ)
    (h0 : ∀ F', G (F'.map (Fin.succEmb n)) = H0 F')
    (h1 : ∀ F', G (insert 0 (F'.map (Fin.succEmb n))) = H1 F') :
    (∑ F : Finset (Fin (n + 1)), (-1 : ℝ) ^ F.card * G F) =
      (∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card * H0 F') -
        ∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card * H1 F' := by
  rw [sum_finset_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun F' _ ↦ by rw [Finset.card_map, h0 F']
  · refine Finset.sum_congr rfl fun F' _ ↦ ?_
    have hn : (0 : Fin (n + 1)) ∉ F'.map (Fin.succEmb n) := by simp
    rw [Finset.card_insert_of_notMem hn, Finset.card_map, pow_succ, mul_neg_one, neg_mul, h1 F']

private lemma cube_mobius_fun : ∀ (n l : ℕ) (g : (Fin n → ℕ) → ℝ),
    ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range l),
      ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card * g (fun i ↦ k i + if i ∈ F then 1 else 0) =
    ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card * g (fun i ↦ if i ∈ F then l else 0)
  | 0, l, g => by
    have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range l) = {0} := by
      ext f; simp [funext_iff]
    have hpow : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext F; simp [Finset.eq_empty_of_isEmpty]
    rw [hpi, Finset.sum_singleton, hpow, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Finset.notMem_empty, ↓reduceIte, Pi.zero_apply, add_zero]
  | n + 1, l, g => by
    have hpi : Fintype.piFinset (fun _ : Fin (n + 1) ↦ Finset.range l) =
        (Finset.range l ×ˢ Fintype.piFinset (fun _ : Fin n ↦ Finset.range l)).map
          (finSuccFunEquiv n).toEmbedding := by
      ext f
      rw [Finset.mem_map]
      constructor
      · intro hf
        have hmem := Fintype.mem_piFinset.mp hf
        refine ⟨(f 0, Fin.tail f), ?_, (finSuccFunEquiv n).apply_symm_apply f⟩
        simp only [Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
        exact ⟨Finset.mem_range.mp (hmem 0), fun i ↦ Finset.mem_range.mp (hmem i.succ)⟩
      · rintro ⟨⟨k₀, k'⟩, hk, rfl⟩
        rw [Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset] at hk
        rw [Fintype.mem_piFinset]
        intro i; cases i using Fin.cases with
        | zero => simpa [finSuccFunEquiv, Finset.mem_range] using hk.1
        | succ j => simpa [finSuccFunEquiv, Finset.mem_range] using hk.2 j
    rw [hpi, Finset.sum_map, Finset.sum_product]
    dsimp only [Equiv.toEmbedding_apply]
    have hsplit_lhs : ∀ (k₀ : ℕ) (k' : Fin n → ℕ),
        (∑ F : Finset (Fin (n + 1)), (-1 : ℝ) ^ F.card *
          g (fun i ↦ finSuccFunEquiv n (k₀, k') i + if i ∈ F then 1 else 0)) =
        (∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card *
          g (Fin.cons k₀ (fun i ↦ k' i + if i ∈ F' then 1 else 0))) -
        (∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card *
          g (Fin.cons (k₀ + 1) (fun i ↦ k' i + if i ∈ F' then 1 else 0))) := by
      intro k₀ k'
      refine finset_succ_alt_sum _ _ _ (fun F' ↦ ?_) (fun F' ↦ ?_) <;>
        (congr 1; ext i; cases i using Fin.cases with
          | zero => simp [finSuccFunEquiv]
          | succ j => simp [finSuccFunEquiv])
    simp_rw [hsplit_lhs]
    let A : ℕ → ℝ := fun m ↦ ∑ k' ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range l),
      ∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card *
        g (Fin.cons m (fun i ↦ k' i + if i ∈ F' then 1 else 0))
    have hsub : ∀ m₁ m₂ : ℕ,
        (∑ k' ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range l),
          ((∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card *
            g (Fin.cons m₁ (fun i ↦ k' i + if i ∈ F' then 1 else 0))) -
           (∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card *
            g (Fin.cons m₂ (fun i ↦ k' i + if i ∈ F' then 1 else 0))))) = A m₁ - A m₂ :=
      fun _ _ ↦ by dsimp only [A]; rw [Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun k₀ _ ↦ hsub k₀ (k₀ + 1)), Finset.sum_range_sub' A l,
      show A 0 = ∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card *
        g (Fin.cons 0 (fun i ↦ if i ∈ F' then l else 0)) from
          cube_mobius_fun n l (fun f ↦ g (Fin.cons 0 f)),
      show A l = ∑ F' : Finset (Fin n), (-1 : ℝ) ^ F'.card *
        g (Fin.cons l (fun i ↦ if i ∈ F' then l else 0)) from
          cube_mobius_fun n l (fun f ↦ g (Fin.cons l f))]
    symm
    refine finset_succ_alt_sum _ _ _ (fun F' ↦ ?_) (fun F' ↦ ?_) <;>
      (congr 1; ext i; cases i using Fin.cases with
        | zero => simp
        | succ j => simp)

private lemma finset_sum_single_apply {n : ℕ} (F : Finset (Fin n)) (c : ℕ) (i : Fin n) :
    (∑ j ∈ F, Finsupp.single j c) i = if i ∈ F then c else 0 := by
  change Finsupp.applyAddHom i (∑ j ∈ F, Finsupp.single j c) = _
  rw [map_sum]
  by_cases hi : i ∈ F
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hi h),
      Finsupp.applyAddHom_apply, Finsupp.single_eq_same]
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [hji]

private lemma cube_sum_norm_sq_szegoDefectOp {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (l : ℕ) (h : H) :
    ∑ k ∈ indexCube n l, ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2 =
      ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2 := by
  have hcomm : IsQCommuting q T := (mem_qContractionClass_iff.mp hT).2
  have h1 : ∀ k : Fin n →₀ ℕ,
      ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2 =
        ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card *
          ‖((orderedTuplePow T (k + ∑ i ∈ F, Finsupp.single i 1))†) h‖ ^ 2 := fun k ↦ by
    rw [norm_szegoDefectOp_sq_eq hpos]
    exact Finset.sum_congr rfl fun F _ ↦ by
      rw [norm_orderedSubsetProd_adjoint_comp_pow hq hcomm F k h]
  simp_rw [h1]
  let g : (Fin n → ℕ) → ℝ := fun f ↦
    ‖((orderedTuplePow T (Finsupp.equivFunOnFinite.symm f))†) h‖ ^ 2
  have hmap : ∑ k ∈ indexCube n l, ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card *
      ‖((orderedTuplePow T (k + ∑ i ∈ F, Finsupp.single i 1))†) h‖ ^ 2 =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range l), ∑ F : Finset (Fin n),
        (-1 : ℝ) ^ F.card * g (fun i ↦ f i + if i ∈ F then 1 else 0) := by
    rw [indexCube, Finset.sum_map]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun F _ ↦ ?_
    dsimp only [Equiv.toEmbedding_apply, g]
    have heq : Finsupp.equivFunOnFinite.symm f + ∑ i ∈ F, Finsupp.single i (1 : ℕ) =
        Finsupp.equivFunOnFinite.symm (fun i ↦ f i + if i ∈ F then 1 else 0) := by
      ext i
      rw [Finsupp.add_apply, finset_sum_single_apply]
      rfl
    rw [heq]
  rw [hmap, cube_mobius_fun n l g]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [norm_orderedSubsetProd_adjoint_pow_eq hq hcomm F l h]
  have heq : ∑ i ∈ F, Finsupp.single i l =
      Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ F then l else 0) := by
    ext i; rw [finset_sum_single_apply]; rfl
  rw [heq]

private lemma summable_szegoModel_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (h : H) :
    Summable (fun k : Fin n →₀ ℕ ↦ ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2) ∧
      ∑' k : Fin n →₀ ℕ, ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2 ≤
        (2 ^ n : ℝ) * ‖h‖ ^ 2 := by
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := (mem_qContractionClass_iff.mp hT).1
  have hcube_le : ∀ l : ℕ,
      ∑ k ∈ indexCube n l, ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2 ≤
        (2 ^ n : ℝ) * ‖h‖ ^ 2 := fun l ↦ by
    rw [cube_sum_norm_sq_szegoDefectOp hq hT hpos l h]
    calc ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2
        ≤ ∑ _F : Finset (Fin n), ‖h‖ ^ 2 := by
          refine Finset.sum_le_sum fun F _ ↦ ?_
          have hsign : (-1 : ℝ) ^ F.card ≤ 1 := by
            rcases neg_one_pow_eq_or ℝ F.card with h1 | h1 <;> linarith
          let A := (orderedSubsetProd T F)†
          have hA : ‖A‖ ≤ 1 := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            exact norm_orderedSubsetProd_le_one hcontr F
          have hpow : ‖A ^ l‖ ≤ 1 := by
            induction l with
            | zero => rw [pow_zero]; exact norm_id_le
            | succ l ih =>
              rw [pow_succ, ContinuousLinearMap.mul_def]
              exact (opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (A ^ l), norm_nonneg A])
          have hnorm : ‖(A ^ l) h‖ ≤ ‖h‖ :=
            ((A ^ l).le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hpow)
          have hsq : ‖(A ^ l) h‖ ^ 2 ≤ ‖h‖ ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg h)).mpr hnorm
          exact (mul_le_mul_of_nonneg_right hsign (sq_nonneg _)).trans (by linarith)
      _ = (2 ^ n : ℝ) * ‖h‖ ^ 2 := by
          simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin]
  have hfin : ∀ s : Finset (Fin n →₀ ℕ),
      ∑ k ∈ s, ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2 ≤ (2 ^ n : ℝ) * ‖h‖ ^ 2 := by
    intro s
    let l := s.sup (fun k : Fin n →₀ ℕ ↦ Finset.univ.sup k) + 1
    have hsub : s ⊆ indexCube n l := fun k hk ↦ mem_indexCube_iff.mpr fun i ↦ by
      have h1 : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
      have h2 : Finset.univ.sup k ≤ s.sup (fun k : Fin n →₀ ℕ ↦ Finset.univ.sup k) :=
        Finset.le_sup (f := fun k : Fin n →₀ ℕ ↦ Finset.univ.sup k) hk
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (hcube_le l)
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma norm_szegoModel_coeff_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hpos : SatisfiesSzegoPositivity T)
    (h : H) (k : Fin n →₀ ℕ) :
    ‖(⟨qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h),
      (szegoDefectSpace T).smul_mem _ (szegoDefectOp_apply_mem hpos _)⟩ :
      szegoDefectSpace T)‖ ^ (2 : ℝ≥0∞).toReal =
      ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2 := by
  change ‖qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ (2 : ℝ) = _
  rw [norm_smul, norm_qTriPhase hq, one_mul, Real.rpow_two]

private lemma memℓp_szegoModel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (h : H) :
    Memℓp (fun k : Fin n →₀ ℕ ↦
      (⟨qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h),
        (szegoDefectSpace T).smul_mem _ (szegoDefectOp_apply_mem hpos _)⟩ :
        szegoDefectSpace T)) 2 := by
  refine memℓp_gen ?_
  simp_rw [norm_szegoModel_coeff_sq hq hpos h]
  exact (summable_szegoModel_norm_sq hq hT hpos h).1

private lemma szegoModelVec_norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (h : H) :
    ‖(⟨fun k ↦ ⟨qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h),
        (szegoDefectSpace T).smul_mem _ (szegoDefectOp_apply_mem hpos _)⟩,
      memℓp_szegoModel hq hT hpos h⟩ :
      HardyMultidisk.HardySpace (Fin n) (szegoDefectSpace T))‖ ≤ Real.sqrt (2 ^ n) * ‖h‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (⟨fun k ↦
    (⟨qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h),
      (szegoDefectSpace T).smul_mem _ (szegoDefectOp_apply_mem hpos _)⟩ : szegoDefectSpace T),
    memℓp_szegoModel hq hT hpos h⟩ : HardyMultidisk.HardySpace (Fin n) (szegoDefectSpace T))
  simp_rw [norm_szegoModel_coeff_sq hq hpos h] at h1
  have hsq : ‖(⟨fun k ↦ ⟨qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h),
      (szegoDefectSpace T).smul_mem _ (szegoDefectOp_apply_mem hpos _)⟩,
      memℓp_szegoModel hq hT hpos h⟩ :
      HardyMultidisk.HardySpace (Fin n) (szegoDefectSpace T))‖ ^ 2 ≤
      (Real.sqrt (2 ^ n) * ‖h‖) ^ 2 := by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h1
    rw [h1, mul_pow, Real.sq_sqrt (by positivity)]
    exact (summable_szegoModel_norm_sq hq hT hpos h).2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg h))).mp hsq

/-- Theorem 3.4 (construction): the explicit Szegő model operator
$\Pi : H \to H^2_{\mathcal{D}_{T^*}}(\mathbb{D}^n)$ defined by
$\Pi h(\bm{z}) = \sum_{\bm{k}} \bigl(\prod_{i < j} q(i,j)^{k_i k_j / 2}\bigr)
D_{T^*} T^{*\bm{k}} h \bm{z}^{\bm{k}}$. -/
noncomputable def szegoModelMap {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) :
    H →L[ℂ] HardyMultidisk.HardySpace (Fin n) (szegoDefectSpace T) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        ⟨fun k ↦ ⟨qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h),
          (szegoDefectSpace T).smul_mem _ (szegoDefectOp_apply_mem hpos _)⟩,
         memℓp_szegoModel hq hT hpos h⟩
      map_add' := fun h₁ h₂ ↦ by
        ext k
        simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add, map_add, smul_add]
      map_smul' := fun c h ↦ by
        ext k
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, SetLike.val_smul, map_smul,
          smul_comm (qTriPhase q k) c] }
    (Real.sqrt (2 ^ n)) (szegoModelVec_norm_le hq hT hpos)

@[simp]
theorem szegoModelMap_apply_coe {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (h : H) (k : Fin n →₀ ℕ) :
    ((szegoModelMap hq hT hpos h k : szegoDefectSpace T) : H) =
      qTriPhase q k • szegoDefectOp T (((orderedTuplePow T k)†) h) := by
  rfl

/-- Operator norm bound `‖szegoModelMap hq hT hpos‖ ≤ √(2^n)`. -/
theorem norm_szegoModelMap_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) :
    ‖szegoModelMap hq hT hpos‖ ≤ Real.sqrt (2 ^ n) :=
  opNorm_le_bound _ (Real.sqrt_nonneg _) (szegoModelVec_norm_le hq hT hpos)

/-- Theorem 3.4 (intertwining): $\Pi T_m^* = (M_{z_m} R_{[q]_m})^* \Pi$ for every
$m \in \{1, \dots, n\}$. -/
theorem szegoModelMap_comp_adjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (m : Fin n) :
    szegoModelMap hq hT hpos ∘L (T m)† =
      (rotationalShift q (szegoDefectSpace T) m)† ∘L szegoModelMap hq hT hpos := by
  have hcomm : IsQCommuting q T := (mem_qContractionClass_iff.mp hT).2
  ext h k
  change ((szegoModelMap hq hT hpos (((T m)†) h) k : szegoDefectSpace T) : H) =
    ((((rotationalShift q (szegoDefectSpace T) m)†) (szegoModelMap hq hT hpos h) k :
      szegoDefectSpace T) : H)
  rw [rotationalShift_adjoint_apply_coe hq m, SetLike.val_smul, szegoModelMap_apply_coe,
    szegoModelMap_apply_coe, orderedTuplePow_adjoint_add_single hcomm k m, smul_apply, map_smul,
    smul_smul, smul_smul, comp_apply, mul_comm (monomialWeight _ k) _,
    qTriPhase_add_single_mul_conj_monomialWeight hq k m, mul_assoc,
    show (∏ i ∈ Finset.Iio m, q i m ^ k i) * starRingEnd ℂ (∏ j ∈ Finset.Iio m, q j m ^ k j) =
        1 from by
      rw [map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by rw [map_pow, ← mul_pow, hq.mul_conj_self j m, one_pow],
    mul_one]

/-- Theorem 3.4 (norm limit): $\|\Pi h\|^2 = \lim_{l \to \infty} \sum_{F \subseteq \{1,\dots,n\}}
(-1)^{|F|} \|T_F^{*l} h\|^2$ for every $h \in H$. -/
theorem tendsto_szegoModelMap_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (h : H) :
    Tendsto
      (fun l : ℕ ↦ ∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2)
      atTop (𝓝 (‖szegoModelMap hq hT hpos h‖ ^ 2)) := by
  have hnorm := lp.hasSum_norm (p := 2) (by norm_num) (szegoModelMap hq hT hpos h)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  have hhas : HasSum
      (fun k : Fin n →₀ ℕ ↦ ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2)
      (‖szegoModelMap hq hT hpos h‖ ^ 2) := by
    refine hnorm.congr_fun fun k ↦ ?_
    change _ = ‖((szegoModelMap hq hT hpos h k : szegoDefectSpace T) : H)‖ ^ 2
    rw [szegoModelMap_apply_coe, norm_smul, norm_qTriPhase hq, one_mul]
  have hlim : Tendsto
      (fun l : ℕ ↦ ∑ k ∈ indexCube n l, ‖szegoDefectOp T (((orderedTuplePow T k)†) h)‖ ^ 2)
      atTop (𝓝 (‖szegoModelMap hq hT hpos h‖ ^ 2)) :=
    hhas.comp (tendsto_indexCube n)
  exact hlim.congr fun l ↦ cube_sum_norm_sq_szegoDefectOp hq hT hpos l h

end SzegoModel

section PureDilation

private lemma orderedTuplePow_add_single_pow_unimodular {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H}
    (hq : IsQSystem q) (hcomm : IsQCommuting q T) (α : Fin n →₀ ℕ) (m : Fin n) (l : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      orderedTuplePow T (α + Finsupp.single m l) = ω • ((T m ^ l) ∘L orderedTuplePow T α) := by
  induction l with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    simp only [Finsupp.single_zero, add_zero, pow_zero, one_smul]
    rw [← ContinuousLinearMap.mul_def, one_mul]
  | succ l ih =>
    obtain ⟨ω₂, hω₂, h2⟩ := ih
    have hstep := orderedTuplePow_add_single hcomm (α + Finsupp.single m l) m
    let ω₁ : ℂ := ∏ j ∈ Finset.Iio m, q j m ^ (α + Finsupp.single m l) j
    have hω₁ : ‖ω₁‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ by rw [norm_pow, hq.norm_eq_one j m, one_pow]
    refine ⟨ω₁ * ω₂, by rw [norm_mul, hω₁, hω₂, mul_one], ?_⟩
    rw [Finsupp.single_add, ← add_assoc, hstep]
    change ω₁ • (T m ∘L orderedTuplePow T (α + Finsupp.single m l)) =
      (ω₁ * ω₂) • ((T m ^ (l + 1)) ∘L orderedTuplePow T α)
    rw [h2, comp_smul, smul_smul, ← comp_assoc, pow_succ', ContinuousLinearMap.mul_def]

private lemma tendsto_orderedSubsetProd_adjoint_pow_zero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpure : OperatorDilation.IsPure T) {F : Finset (Fin n)} (hF : F.Nonempty) (h : H) :
    Tendsto (fun l : ℕ ↦ ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨m, hmF⟩ := hF
  have hcontr : ∀ i, ‖T i‖ ≤ 1 := (mem_qContractionClass_iff.mp hT).1
  have hcomm : IsQCommuting q T := (mem_qContractionClass_iff.mp hT).2
  have hle : ∀ l : ℕ, ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2 ≤ ‖((T m)† ^ l) h‖ ^ 2 := fun l ↦ by
    rw [norm_orderedSubsetProd_adjoint_pow_eq hq hcomm F l h]
    let α : Fin n →₀ ℕ := ∑ i ∈ F.erase m, Finsupp.single i l
    have hsplit : ∑ i ∈ F, Finsupp.single i l = α + Finsupp.single m l := by
      rw [← Finset.add_sum_erase F (fun i ↦ Finsupp.single i l) hmF, add_comm]
    obtain ⟨ω, hω, heq⟩ := orderedTuplePow_add_single_pow_unimodular hq hcomm α m l
    have hadj := congrArg star heq
    rw [star_smul] at hadj
    change (orderedTuplePow T (α + Finsupp.single m l))† =
      starRingEnd ℂ ω • ((T m ^ l) ∘L orderedTuplePow T α)† at hadj
    rw [adjoint_comp] at hadj
    simp only [← star_eq_adjoint, star_pow] at hadj
    simp only [star_eq_adjoint] at hadj
    have happ := DFunLike.congr_fun hadj h
    rw [hsplit, happ, smul_apply, norm_smul, RCLike.norm_conj, hω, one_mul, comp_apply]
    have hα : ‖(orderedTuplePow T α)†‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact norm_orderedTuplePow_le_one hcontr α
    have hnorm : ‖((orderedTuplePow T α)†) (((T m)† ^ l) h)‖ ≤ ‖((T m)† ^ l) h‖ :=
      (((orderedTuplePow T α)†).le_opNorm (((T m)† ^ l) h)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hα)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  have hzero : Tendsto (fun l : ℕ ↦ ‖((T m)† ^ l) h‖ ^ 2) atTop (𝓝 0) := by
    have ht := tendsto_zero_iff_norm_tendsto_zero.mp ((OperatorDilation.isPure_iff.mp hpure) m h)
    simpa only [sq, zero_mul] using ht.mul ht
  exact squeeze_zero (fun _ ↦ sq_nonneg _) hle hzero

private lemma adjoint_comp_self_eq_one_of_isometry {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {V : H →L[ℂ] K} (hV : Isometry V) : V† ∘L V = 1 := by
  let V' : H →ₗᵢ[ℂ] K := ⟨V.toLinearMap, fun x ↦ hV.norm_map_of_map_zero (map_zero _) x⟩
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [comp_apply, one_apply_eq_self, adjoint_inner_left]
  exact V'.inner_map_map x y

private lemma coext_list_prod_adjoint {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {P : H →L[ℂ] K} {T : Fin n → H →L[ℂ] H} {V : Fin n → K →L[ℂ] K}
    (hadj_pow : ∀ (m : Fin n) (e : ℕ), P ∘L ((T m)† ^ e) = ((V m)† ^ e) ∘L P)
    (k : Fin n →₀ ℕ) :
    ∀ L : List (Fin n),
      P ∘L ((L.map fun i ↦ T i ^ k i).prod)† = ((L.map fun i ↦ V i ^ k i).prod)† ∘L P
  | [] => by simp only [List.map_nil, List.prod_nil, ← star_eq_adjoint, star_one]; ext x; simp
  | a :: L => by
    have ih := coext_list_prod_adjoint hadj_pow k L
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def]
    rw [adjoint_comp, adjoint_comp, ← comp_assoc, ih, comp_assoc]
    simp only [← star_eq_adjoint, star_pow]
    simp only [star_eq_adjoint]
    rw [hadj_pow a (k a), ← comp_assoc]

private lemma coext_and_pow_of_isometry_intertwining {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {P : H →L[ℂ] K} {T : Fin n → H →L[ℂ] H} {V : Fin n → K →L[ℂ] K}
    (hP : Isometry P) (hinter : ∀ m : Fin n, P ∘L (T m)† = (V m)† ∘L P) :
    (∀ m : Fin n, P† ∘L V m ∘L P = T m) ∧
      (∀ k : Fin n →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k) := by
  have hcomp_one : P† ∘L P = 1 := adjoint_comp_self_eq_one_of_isometry hP
  have hcoext : ∀ m : Fin n, P† ∘L V m ∘L P = T m := fun m ↦ by
    have hadj := congrArg ContinuousLinearMap.adjoint (hinter m)
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint] at hadj
    calc P† ∘L V m ∘L P = (P† ∘L V m) ∘L P := (comp_assoc _ _ _).symm
      _ = (T m ∘L P†) ∘L P := by rw [← hadj]
      _ = T m ∘L (P† ∘L P) := comp_assoc _ _ _
      _ = T m := by rw [hcomp_one]; ext x; simp
  have hadj_pow : ∀ (m : Fin n) (e : ℕ), P ∘L ((T m)† ^ e) = ((V m)† ^ e) ∘L P := fun m e ↦ by
    induction e with
    | zero => ext x; simp
    | succ e ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ← comp_assoc, ih, comp_assoc, hinter m,
        ← comp_assoc]
      congr 1
  have hpow : ∀ k : Fin n →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k := fun k ↦ by
    have hprod_adj := coext_list_prod_adjoint hadj_pow k (List.finRange n)
    rw [← orderedTuplePow_def, ← orderedTuplePow_def] at hprod_adj
    have hadj := congrArg ContinuousLinearMap.adjoint hprod_adj
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint] at hadj
    calc P† ∘L orderedTuplePow V k ∘L P
        = (P† ∘L orderedTuplePow V k) ∘L P := (comp_assoc _ _ _).symm
      _ = (orderedTuplePow T k ∘L P†) ∘L P := by rw [← hadj]
      _ = orderedTuplePow T k ∘L (P† ∘L P) := comp_assoc _ _ _
      _ = orderedTuplePow T k := by rw [hcomp_one]; ext x; simp
  exact ⟨hcoext, hpow⟩

/-- Theorem 3.5: if $T \in \mathcal{T}^{q,n}(H)$ is pure and satisfies Szegő positivity, then
$\Pi := \mathrm{szegoModelMap}$ is an isometry intertwining $T_m^*$ with
$(M_{z_m} R_{[q]_m})^*$, so $(M_{z_1} R_{[q]_1}, \dots, M_{z_n} R_{[q]_n})$ on
$H^2_{\mathcal{D}_{T^*}}(\mathbb{D}^n)$ is a co-extension isometric dilation of $T$. -/
theorem pure_szego_isometric_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {T : Fin n → H →L[ℂ] H} (hT : T ∈ qContractionClass q H)
    (hpos : SatisfiesSzegoPositivity T) (hpure : OperatorDilation.IsPure T) :
    let P := szegoModelMap hq hT hpos
    let V := rotationalShift q (szegoDefectSpace T)
    Isometry P ∧
      (∀ m : Fin n, P ∘L (T m)† = (V m)† ∘L P) ∧
      (∀ m : Fin n, P† ∘L V m ∘L P = T m) ∧
      (∀ k : Fin n →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k) := by
  intro P V
  have hP_iso : Isometry P := by
    refine AddMonoidHomClass.isometry_of_norm P fun h ↦ ?_
    have hlim1 := tendsto_szegoModelMap_norm_sq hq hT hpos h
    have hsplit : ∀ l : ℕ,
        (∑ F : Finset (Fin n), (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2) =
          ‖h‖ ^ 2 + ∑ F ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2 := fun l ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      simp [orderedSubsetProd_empty, ← star_eq_adjoint, star_one, one_pow]
    have hrest : Tendsto
        (fun l : ℕ ↦ ∑ F ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2)
        atTop (𝓝 0) := by
      have hterm : ∀ F ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          Tendsto (fun l : ℕ ↦ (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2)
            atTop (𝓝 0) := fun F hF ↦ by
        have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hF).1
        simpa using tendsto_const_nhds.mul
          (tendsto_orderedSubsetProd_adjoint_pow_zero hq hT hpure hne h)
      simpa using tendsto_finsetSum _ hterm
    have hlim2 : Tendsto
        (fun l : ℕ ↦ ∑ F : Finset (Fin n),
          (-1 : ℝ) ^ F.card * ‖((orderedSubsetProd T F)† ^ l) h‖ ^ 2)
        atTop (𝓝 (‖h‖ ^ 2)) := by
      simp_rw [hsplit]
      simpa using tendsto_const_nhds.add hrest
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tendsto_nhds_unique hlim1 hlim2)
  have hinter : ∀ m : Fin n, P ∘L (T m)† = (V m)† ∘L P :=
    szegoModelMap_comp_adjoint hq hT hpos
  obtain ⟨hcoext, hpow⟩ := coext_and_pow_of_isometry_intertwining hP_iso hinter
  exact ⟨hP_iso, hinter, hcoext, hpow⟩

end PureDilation

section NonVacuityWitness

/-- Non-vacuity witness for Proposition 3.2 and Theorem 3.5: the pure self-adjoint
anti-commuting contraction pair $T_0 = \frac{1}{2}\mathrm{diag}(1, -1)$ and
$T_1 = \frac{1}{2}\begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$ on $\mathbb{C}^2$ is non-commuting,
doubly anti-commuting, pure, satisfies both Brehmer positivity and Szegő positivity, and admits an
explicit isometric dilation to rotational shifts. -/
theorem szego_positivity_nonvacuity_witness :
    ∃ (T : Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      T 0 ∘L T 1 ≠ T 1 ∘L T 0 ∧
      T ∈ qContractionClass (antiCommutingSystem 2) (EuclideanSpace ℂ (Fin 2)) ∧
      IsDoublyQCommuting (antiCommutingSystem 2) T ∧
      OperatorDilation.IsPure T ∧
      SatisfiesBrehmerPositivity T ∧
      SatisfiesSzegoPositivity T ∧
      ∃ (hT : T ∈ qContractionClass (antiCommutingSystem 2) (EuclideanSpace ℂ (Fin 2)))
        (hpos : SatisfiesSzegoPositivity T),
        let P := szegoModelMap (isQSystem_antiCommutingSystem 2) hT hpos
        let V := rotationalShift (antiCommutingSystem 2) (szegoDefectSpace T)
        Isometry P ∧
          (∀ m : Fin 2, P ∘L (T m)† = (V m)† ∘L P) ∧
          (∀ m : Fin 2, P† ∘L V m ∘L P = T m) ∧
          (∀ k : Fin 2 →₀ ℕ, P† ∘L orderedTuplePow V k ∘L P = orderedTuplePow T k) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e := EuclideanSpace.equiv (Fin 2) ℂ
  let mkOp (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) : H →L[ℂ] H :=
    e.symm.toContinuousLinearMap ∘L f.toContinuousLinearMap ∘L e.toContinuousLinearMap
  let T₀ : H →L[ℂ] H := mkOp
    { toFun := fun v ↦ ![(1 / 2 : ℂ) * v 0, -(1 / 2 : ℂ) * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring) }
  let T₁ : H →L[ℂ] H := mkOp
    { toFun := fun v ↦ ![(1 / 2 : ℂ) * v 1, (1 / 2 : ℂ) * v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring) }
  let T : Fin 2 → H →L[ℂ] H := ![T₀, T₁]
  have hmk : ∀ (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (x : H) (i : Fin 2),
      (mkOp f x) i = f (fun j ↦ x j) i := fun _ _ _ ↦ rfl
  have hnorm_sq : ∀ x : H, ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hhalf : ∀ x : H, ∀ i : Fin 2, ‖T i x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := fun x i ↦ by
    have hsq : ‖T i x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have hnn : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      fin_cases i
      · suffices ‖(T 0 x) 0‖ ^ 2 + ‖(T 0 x) 1‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 by rwa [hnorm_sq]
        have h0 : (T 0 x) 0 = (1 / 2 : ℂ) * x 0 := rfl
        have h1 : (T 0 x) 1 = -(1 / 2 : ℂ) * x 1 := rfl
        rw [h0, h1, norm_mul, norm_mul, hn, hnn, mul_pow, mul_pow, mul_pow, hnorm_sq]
        exact le_of_eq (by ring)
      · suffices ‖(T 1 x) 0‖ ^ 2 + ‖(T 1 x) 1‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 by rwa [hnorm_sq]
        have h0 : (T 1 x) 0 = (1 / 2 : ℂ) * x 1 := rfl
        have h1 : (T 1 x) 1 = (1 / 2 : ℂ) * x 0 := rfl
        rw [h0, h1, norm_mul, norm_mul, hn, mul_pow, mul_pow, mul_pow, hnorm_sq]
        exact le_of_eq (by ring)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hnorm_half : ∀ i : Fin 2, ‖T i‖ ≤ (1 / 2 : ℝ) := fun i ↦
    opNorm_le_bound _ (by norm_num) (fun x ↦ hhalf x i)
  have hnorm_le_one : ∀ i : Fin 2, ‖T i‖ ≤ 1 := fun i ↦ (hnorm_half i).trans (by norm_num)
  have hsa : ∀ i : Fin 2, (T i)† = T i := fun i ↦ by
    refine ((eq_adjoint_iff (T i) (T i)).mpr fun x y ↦ ?_).symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> (simp [T, T₀, T₁, hmk]; ring)
  have hanti : IsAntiCommuting T := by
    rw [isAntiCommuting_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ContinuousLinearMap.ext fun x ↦ e.injective <| funext fun k ↦ by
        simp only [comp_apply]
        fin_cases k <;> simp [T, T₀, T₁, mkOp]
    · exact ContinuousLinearMap.ext fun x ↦ e.injective <| funext fun k ↦ by
        simp only [comp_apply]
        fin_cases k <;> simp [T, T₀, T₁, mkOp]
    · exact absurd rfl hij
  have hqcomm : IsQCommuting (antiCommutingSystem 2) T :=
    isQCommuting_antiCommutingSystem_iff.mpr hanti
  have hT : T ∈ qContractionClass (antiCommutingSystem 2) H :=
    mem_qContractionClass_iff.mpr ⟨hnorm_le_one, hqcomm⟩
  have hdc : IsDoublyQCommuting (antiCommutingSystem 2) T := by
    rw [isDoublyQCommuting_iff]
    refine ⟨hqcomm, fun i j hij ↦ ?_⟩
    rw [hsa j, isQCommuting_iff.mp hqcomm i j]
    simp [antiCommutingSystem_of_ne hij]
  have hpure : OperatorDilation.IsPure T := by
    rw [OperatorDilation.isPure_iff]
    intro i x
    rw [tendsto_zero_iff_norm_tendsto_zero, hsa i]
    have hpow : ∀ m : ℕ, ‖(T i ^ m) x‖ ≤ (1 / 2 : ℝ) ^ m * ‖x‖ := fun m ↦ by
      have hm : ‖T i ^ m‖ ≤ (1 / 2 : ℝ) ^ m := by
        induction m with
        | zero => rw [pow_zero, pow_zero]; exact norm_id_le
        | succ m ih =>
          rw [pow_succ, pow_succ]
          exact (opNorm_comp_le _ _).trans
            (mul_le_mul ih (hnorm_half i) (norm_nonneg _) (by positivity))
      exact ((T i ^ m).le_opNorm x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg x))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const ‖x‖)
  have hnoncomm : T 0 ∘L T 1 ≠ T 1 ∘L T 0 := fun heq ↦ by
    have hes : ∀ (v : Fin 2 → ℂ) (j : Fin 2), (e.symm v) j = v j := fun _ _ ↦ rfl
    have hval := congr_arg (fun A : H →L[ℂ] H ↦ (A (e.symm ![0, 1])) 0) heq
    simp [T, T₀, T₁, hmk, hes] at hval
    norm_num at hval
  have hbrehmer : SatisfiesBrehmerPositivity T :=
    hdc.satisfiesBrehmerPositivity (isQSystem_antiCommutingSystem 2) hnorm_le_one
  have hpos : SatisfiesSzegoPositivity T := hbrehmer.satisfiesSzegoPositivity
  exact ⟨T, hnoncomm, hT, hdc, hpure, hbrehmer, hpos, hT, hpos,
    pure_szego_isometric_dilation (isQSystem_antiCommutingSystem 2) hT hpos hpure⟩

end NonVacuityWitness

section ErrataCounterexamples

/-- Erratum counterexample for omission of $i \neq j$ in the definition of doubly $q$-commuting
tuples and the rotational shift relation: on $H^2_{\mathbb{C}}(\mathbb{D}^1)$ with $q = 1$,
the rotational shift $T = M_z$ is doubly $q$-commuting for $i \neq j$, yet
$T_0 T_0^* \neq \overline{q(0,0)} T_0^* T_0$. -/
theorem erratum_doublyQCommuting_diag_counterexample :
    let q : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let T := rotationalShift q ℂ
    IsQSystem q ∧
      T ∈ qContractionClass q (HardyMultidisk.HardySpace (Fin 1) ℂ) ∧
      IsDoublyQCommuting q T ∧
      T 0 ∘L (T 0)† ≠ starRingEnd ℂ (q 0 0) • ((T 0)† ∘L T 0) := by
  intro q T
  have hq : IsQSystem q := isQSystem_iff.mpr ⟨fun _ _ ↦ by simp [q], fun _ ↦ rfl,
    fun _ _ ↦ by simp [q]⟩
  refine ⟨hq, rotationalShift_mem_qContractionClass hq ℂ,
    isDoublyQCommuting_rotationalShift hq ℂ, fun heq ↦ ?_⟩
  let c₁ : HardyMultidisk.HardySpace (Fin 1) ℂ := HardyMultidisk.constVec (Fin 1) (1 : ℂ)
  have hval := congr_arg
    (fun A : HardyMultidisk.HardySpace (Fin 1) ℂ →L[ℂ]
        HardyMultidisk.HardySpace (Fin 1) ℂ ↦ (A c₁) 0) heq
  have hlhs : ((T 0 ∘L (T 0)†) c₁) 0 = 0 := by
    have hadj : ((T 0)†) c₁ = 0 := by
      ext k
      rw [rotationalShift_adjoint_apply_coe hq 0 c₁ k, HardyMultidisk.constVec_apply]
      have hne : k + Finsupp.single (0 : Fin 1) 1 ≠ 0 := fun h0 ↦ by
        have hcoord := congr_arg (fun α : Fin 1 →₀ ℕ ↦ α 0) h0
        simp at hcoord
      simp [hne]
    rw [comp_apply, hadj, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have hrhs : ((starRingEnd ℂ (q 0 0) • ((T 0)† ∘L T 0)) c₁) 0 = 1 := by
    simp only [q, map_one, one_smul, comp_apply]
    rw [rotationalShift_adjoint_apply_coe hq 0, rotationalShift_apply_coe hq 0]
    have h1 : (1 : ℕ) ≤ ((0 : Fin 1 →₀ ℕ) + Finsupp.single (0 : Fin 1) (1 : ℕ)) 0 := by simp
    simp only [h1, ↓reduceIte, add_tsub_cancel_right]
    simp [c₁, HardyMultidisk.constVec_apply]
  rw [hlhs, hrhs] at hval
  exact zero_ne_one hval

/-- Erratum counterexample for the typo $\|T_F^l h\|^2$ in the norm limit statement of Theorem 3.4:
on $H^2_{\mathbb{C}}(\mathbb{D}^1)$ with $q = 1$, $T = M_z$, and $h = 1$, we have $\|\Pi h\|^2 = 1$
whereas $\sum_{F \subseteq \{0\}} (-1)^{|F|} \|T_F^l h\|^2 = 0$ for every $l \in \mathbb{N}$. -/
theorem erratum_szego_norm_formula_nonadjoint_counterexample :
    ∃ (hq : IsQSystem (fun _ _ : Fin 1 ↦ (1 : ℂ)))
      (hT : rotationalShift (fun _ _ : Fin 1 ↦ (1 : ℂ)) ℂ ∈
        qContractionClass (fun _ _ : Fin 1 ↦ (1 : ℂ))
          (HardyMultidisk.HardySpace (Fin 1) ℂ))
      (hpos : SatisfiesSzegoPositivity (rotationalShift (fun _ _ : Fin 1 ↦ (1 : ℂ)) ℂ)),
      let T := rotationalShift (fun _ _ : Fin 1 ↦ (1 : ℂ)) ℂ
      let h := HardyMultidisk.constVec (Fin 1) (1 : ℂ)
      ‖szegoModelMap hq hT hpos h‖ ^ 2 = 1 ∧
        (∀ l : ℕ,
          ∑ F : Finset (Fin 1), (-1 : ℝ) ^ F.card * ‖(orderedSubsetProd T F ^ l) h‖ ^ 2 = 0) ∧
        ¬ Tendsto
          (fun l : ℕ ↦
            ∑ F : Finset (Fin 1), (-1 : ℝ) ^ F.card * ‖(orderedSubsetProd T F ^ l) h‖ ^ 2)
          atTop (𝓝 (‖szegoModelMap hq hT hpos h‖ ^ 2)) := by
  let q : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
  have hq : IsQSystem q := isQSystem_iff.mpr ⟨fun _ _ ↦ by simp [q], fun _ ↦ rfl,
    fun _ _ ↦ by simp [q]⟩
  have hT : rotationalShift q ℂ ∈ qContractionClass q (HardyMultidisk.HardySpace (Fin 1) ℂ) :=
    rotationalShift_mem_qContractionClass hq ℂ
  have hpos : SatisfiesSzegoPositivity (rotationalShift q ℂ) :=
    satisfiesSzegoPositivity_rotationalShift hq ℂ
  refine ⟨hq, hT, hpos, ?_⟩
  intro T h
  have hP_iso : Isometry (szegoModelMap hq hT hpos) :=
    (pure_szego_isometric_dilation hq hT hpos (isPure_rotationalShift hq ℂ)).1
  have hPh : ‖szegoModelMap hq hT hpos h‖ ^ 2 = 1 := by
    rw [hP_iso.norm_map_of_map_zero (map_zero _)]
    simp [h]
  have hsum_zero : ∀ l : ℕ,
      ∑ F : Finset (Fin 1), (-1 : ℝ) ^ F.card * ‖(orderedSubsetProd T F ^ l) h‖ ^ 2 = 0 := by
    intro l
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext F
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ F
      · right; ext i; fin_cases i; simp [h0]
      · left; ext i; fin_cases i; simp [h0]
    have hpow_iso : Isometry (T 0 ^ l) := by
      induction l with
      | zero => rw [pow_zero]; exact isometry_id
      | succ l ih =>
        rw [pow_succ, ContinuousLinearMap.mul_def]
        exact ih.comp (isometry_rotationalShift hq ℂ 0)
    rw [huniv, Finset.sum_pair (Finset.singleton_ne_empty 0).symm]
    simp only [Finset.card_empty, pow_zero, one_mul, orderedSubsetProd_empty, one_pow,
      one_apply_eq_self, Finset.card_singleton, pow_one, neg_mul, orderedSubsetProd_singleton,
      hpow_iso.norm_map_of_map_zero (map_zero _)]
    simp [h]
  refine ⟨hPh, hsum_zero, fun ht ↦ ?_⟩
  simp_rw [hsum_zero, hPh] at ht
  exact one_ne_zero (tendsto_nhds_unique ht tendsto_const_nhds)

/-- Erratum counterexample for defining $[q]_m$ via the naive principal square root
$q(m,i)^{1/2}$ without conjugate symmetry on $i < m$: for the anti-commuting matrix
$q = \mathrm{antiCommutingSystem}\,2$, the resulting shifts commute at $(0, 1)$ instead of
anti-commuting. -/
theorem erratum_principal_sqrt_not_qCommuting_counterexample :
    let q := antiCommutingSystem 2
    let badSqrt : Fin 2 → Fin 2 → ℂ := fun i j ↦ (q i j) ^ ((1 / 2 : ℝ) : ℂ)
    let badShift : Fin 2 → HardyMultidisk.HardySpace (Fin 2) ℂ →L[ℂ]
        HardyMultidisk.HardySpace (Fin 2) ℂ :=
      fun m ↦ HardyMultidisk.coordShift (Fin 2) ℂ m ∘L
        hardyRotation (Fin 2) ℂ (badSqrt m)
    IsQSystem q ∧
      badShift 0 ∘L badShift 1 = badShift 1 ∘L badShift 0 ∧
      badShift 0 ∘L badShift 1 ≠ q 0 1 • (badShift 1 ∘L badShift 0) ∧
      ¬ IsQCommuting q badShift := by
  intro q badSqrt badShift
  have hq : IsQSystem q := isQSystem_antiCommutingSystem 2
  have hbad_norm : ∀ m t : Fin 2, ‖badSqrt m t‖ = 1 := fun m t ↦ by
    have hne : q m t ≠ 0 := hq.ne_zero m t
    have hsq : (badSqrt m t) ^ 2 = q m t := by
      simp only [badSqrt, sq, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_add]
      have hlog : Complex.log (q m t) * ↑(1 / 2 : ℝ) + Complex.log (q m t) * ↑(1 / 2 : ℝ) =
          Complex.log (q m t) := by push_cast; ring
      rw [hlog, Complex.exp_log hne]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← norm_pow, hsq, hq.norm_eq_one m t, one_pow])
  have hbad_le : ∀ m t : Fin 2, ‖badSqrt m t‖ ≤ 1 := fun m t ↦ (hbad_norm m t).le
  have hsymm : badSqrt 0 1 = badSqrt 1 0 := by simp [badSqrt, q, antiCommutingSystem_of_ne]
  have hR_comm : hardyRotation (Fin 2) ℂ (badSqrt 0) ∘L hardyRotation (Fin 2) ℂ (badSqrt 1) =
      hardyRotation (Fin 2) ℂ (badSqrt 1) ∘L hardyRotation (Fin 2) ℂ (badSqrt 0) := by
    rw [hardyRotation_comp_of_norm_le_one (hbad_le 0) (hbad_le 1),
      hardyRotation_comp_of_norm_le_one (hbad_le 1) (hbad_le 0)]
    congr 1; ext t; exact mul_comm _ _
  have hcomm : badShift 0 ∘L badShift 1 = badShift 1 ∘L badShift 0 := by
    calc badShift 0 ∘L badShift 1
        = HardyMultidisk.coordShift (Fin 2) ℂ 0 ∘L
            (hardyRotation (Fin 2) ℂ (badSqrt 0) ∘L HardyMultidisk.coordShift (Fin 2) ℂ 1) ∘L
            hardyRotation (Fin 2) ℂ (badSqrt 1) := by simp only [badShift, comp_assoc]
      _ = badSqrt 0 1 • (HardyMultidisk.coordShift (Fin 2) ℂ 0 ∘L
            HardyMultidisk.coordShift (Fin 2) ℂ 1 ∘L
            hardyRotation (Fin 2) ℂ (badSqrt 0) ∘L
            hardyRotation (Fin 2) ℂ (badSqrt 1)) := by
          rw [hardyRotation_comp_coordShift (hbad_le 0) 1]
          simp only [smul_comp, comp_smul, comp_assoc]
      _ = badSqrt 1 0 • (HardyMultidisk.coordShift (Fin 2) ℂ 1 ∘L
            HardyMultidisk.coordShift (Fin 2) ℂ 0 ∘L
            hardyRotation (Fin 2) ℂ (badSqrt 1) ∘L
            hardyRotation (Fin 2) ℂ (badSqrt 0)) := by
          rw [hsymm, hR_comm, ← comp_assoc (HardyMultidisk.coordShift (Fin 2) ℂ 0),
            HardyMultidisk.coordShift_comm 0 1, comp_assoc]
      _ = badShift 1 ∘L badShift 0 := by
          symm
          calc (HardyMultidisk.coordShift (Fin 2) ℂ 1 ∘L hardyRotation (Fin 2) ℂ (badSqrt 1)) ∘L
                (HardyMultidisk.coordShift (Fin 2) ℂ 0 ∘L hardyRotation (Fin 2) ℂ (badSqrt 0))
              = HardyMultidisk.coordShift (Fin 2) ℂ 1 ∘L
                  (hardyRotation (Fin 2) ℂ (badSqrt 1) ∘L
                    HardyMultidisk.coordShift (Fin 2) ℂ 0) ∘L
                  hardyRotation (Fin 2) ℂ (badSqrt 0) := by simp only [comp_assoc]
            _ = badSqrt 1 0 • (HardyMultidisk.coordShift (Fin 2) ℂ 1 ∘L
                  HardyMultidisk.coordShift (Fin 2) ℂ 0 ∘L
                  hardyRotation (Fin 2) ℂ (badSqrt 1) ∘L
                  hardyRotation (Fin 2) ℂ (badSqrt 0)) := by
                rw [hardyRotation_comp_coordShift (hbad_le 1) 0]
                simp only [smul_comp, comp_smul, comp_assoc]
  have hnot : badShift 0 ∘L badShift 1 ≠ q 0 1 • (badShift 1 ∘L badShift 0) := fun heq ↦ by
    have h01 : q 0 1 = -1 := antiCommutingSystem_of_ne (by decide)
    rw [← hcomm, h01] at heq
    let c₁ := HardyMultidisk.constVec (Fin 2) (1 : ℂ)
    let e01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hval := congr_arg
      (fun A : HardyMultidisk.HardySpace (Fin 2) ℂ →L[ℂ]
          HardyMultidisk.HardySpace (Fin 2) ℂ ↦ (A c₁) e01) heq
    have hc0 : (1 : ℕ) ≤ e01 0 := by simp [e01]
    have hsub0 : e01 - Finsupp.single (0 : Fin 2) 1 = Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp [e01]
    have hc1 : (1 : ℕ) ≤ (Finsupp.single (1 : Fin 2) 1) 1 := by simp
    have hsub1 : Finsupp.single (1 : Fin 2) 1 - Finsupp.single (1 : Fin 2) 1 = 0 := tsub_self _
    have hcomp : ((badShift 0 ∘L badShift 1) c₁) e01 = badSqrt 0 1 := by
      simp only [badShift, comp_apply, HardyMultidisk.coordShift_apply_coe, hc0, ↓reduceIte,
        hardyRotation_apply_of_norm_le_one (hbad_le 0), hsub0,
        hardyRotation_apply_of_norm_le_one (hbad_le 1), hc1, hsub1,
        monomialWeight_zero, monomialWeight_single, pow_one, c₁, HardyMultidisk.constVec_apply,
        smul_eq_mul, mul_one]
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, hcomp] at hval
    have hzero : (2 : ℂ) * badSqrt 0 1 = 0 := by
      simp only [neg_smul, one_smul] at hval
      linear_combination hval
    have hne : badSqrt 0 1 ≠ 0 := fun h0 ↦ by
      have hn := hbad_norm 0 1
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    exact mul_ne_zero two_ne_zero hne hzero
  exact ⟨hq, hcomm, hnot, fun hqc ↦ hnot (isQCommuting_iff.mp hqc 0 1)⟩

end ErrataCounterexamples

end Papers.arxiv_2210_10617
