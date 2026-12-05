module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09282.Completeness

/-!
# Continuum Bulk Contractions, Erratum 4a, and Discrete Cylinder Mode Contractions

Quadratic bulk contractions (–), formal disproof and repair of
Erratum 4a on  (lines 447–448), and discrete $L$-periodic cylinder completeness and
projector contraction identities for Gordon W. Semenoff, *Boundary Ferromagnetism in Zigzag Edged
Graphene*, *J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`).

## Main declarations

* `contraction_bulkWaveNegB`: bulk contraction `(\ref{id1})` on the $B$ sublattice.
* `contraction_bulkWaveNegA`: repaired bulk contraction `(\ref{id2})` on the $A$
  sublattice (**Erratum 4a**).
* `contraction_bulkWaveNegA_zero_zero_ne_paper_sign`: disproof of the unsigned
  sign in `(\ref{id2})` at $A(0, 0)$.
* `contraction_bulkWavePosA_mul_star`,
  `contraction_star_bulkWaveNegA_mul`: bulk contractions `(\ref{id3})` and
  `(\ref{id4})` on the $A$ sublattice.
* `hasSum_cylinderEdgeProjector_mul`,
  `tsum_cylinderEdgeProjector_diag`: discrete cylinder edge-projector idempotence
  and trace rank `edgeModeCount L`.

## Source correspondence

* Quadratic bulk contractions – (lines 435–461):
  `contraction_bulkWaveNegB`, `contraction_bulkWaveNegA`, `contraction_bulkWavePosA_mul_star`,
  `contraction_star_bulkWaveNegA_mul`.

## Formalization Notes

* **Erratum 4a (, lines 447–448)**: Rearranging `(\ref{c2})` yields
  $2 \int_{\Omega^+} |\phi^{(-)}(k; A)|^2\, d^2k - 1 = -\int dk_2\, |\phi^{(0)}(k_2; A)|^2$
  (`contraction_bulkWaveNegA`), rather than $+\int dk_2\, |\phi^{(0)}(k_2; A)|^2$. At $A(0, 0)$,
  the edge occupation integral is strictly positive
  (`contraction_bulkWaveNegA_zero_zero_ne_paper_sign`).
-/

@[expose] public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace Real
open MeasureTheory

/-- **Bulk contraction `(\ref{id1})`** on the $B$ sublattice ($1 \le n$):
$$2 \int_{\Omega^+} \phi^{(-)}(k; B(m, n))\phi^{(-)*}(k; B(m, n))\, d^2k - 1 = 0.$$ -/
theorem contraction_bulkWaveNegB {m n : ℤ} (hn : 1 ≤ n) :
    (2 : ℂ) *
        (∫ k in brillouinHalfZone, bulkWaveNegB k m n * star (bulkWaveNegB k m n)) - 1 = 0 := by
  have h := completeness_B (m := m) (m' := m) hn hn
  rw [ite_eq_left_iff.2 (fun hne ↦ absurd ⟨rfl, rfl⟩ hne)] at h
  have hpos_eq : (fun k : EuclideanSpace ℝ (Fin 2) ↦
      bulkWavePosB k m n * star (bulkWavePosB k m n) +
        bulkWaveNegB k m n * star (bulkWaveNegB k m n)) =
      fun k ↦ 2 * (bulkWaveNegB k m n * star (bulkWaveNegB k m n)) := by
    ext k; simp only [bulkWaveNegB_eq_bulkWavePosB]; ring
  rw [hpos_eq, integral_const_mul] at h
  linear_combination h

/-- **Repaired bulk contraction `(\ref{id2})`** on the $A$ sublattice (**Erratum 4a**):
$$2 \int_{\Omega^+} \phi^{(-)}(k; A(m, n))\phi^{(-)*}(k; A(m, n))\, d^2k - 1 =
-\int_{\mathrm{edgeK2Zone}} \phi^{(0)}(k_2; A(m, n))\phi^{(0)*}(k_2; A(m, n))\, dk_2.$$ -/
theorem contraction_bulkWaveNegA (m : ℤ) (n : ℕ) :
    (2 : ℂ) *
        (∫ k in brillouinHalfZone, bulkWaveNegA k m n * star (bulkWaveNegA k m n)) - 1 =
      -(∫ k₂ in edgeK2Zone, edgeWaveA k₂ m n * star (edgeWaveA k₂ m n)) := by
  have h := completeness_A m m n n
  rw [ite_eq_left_iff.2 (fun hne ↦ absurd ⟨rfl, rfl⟩ hne)] at h
  have hpos_eq : (fun k : EuclideanSpace ℝ (Fin 2) ↦
      bulkWavePosA k m n * star (bulkWavePosA k m n) +
        bulkWaveNegA k m n * star (bulkWaveNegA k m n)) =
      fun k ↦ 2 * (bulkWaveNegA k m n * star (bulkWaveNegA k m n)) := by
    ext k
    simp only [bulkWaveNegA_eq_neg_bulkWavePosA, RCLike.star_def, map_neg, neg_mul,
      mul_neg, neg_neg]
    ring
  rw [hpos_eq, integral_const_mul] at h
  linear_combination h

/-- **Erratum 4a disproof**: At $A(0, 0)$, the edge occupation integral
$\int_{\mathrm{edgeK2Zone}} |\phi^{(0)}(k_2; A(0, 0))|^2\, dk_2$ is strictly positive, so the
unsigned sign on line 447 of `edge_zigzag.tex` fails. -/
theorem contraction_bulkWaveNegA_zero_zero_ne_paper_sign :
    (2 : ℂ) *
        (∫ k in brillouinHalfZone, bulkWaveNegA k 0 0 * star (bulkWaveNegA k 0 0)) - 1 ≠
      ∫ k₂ in edgeK2Zone, edgeWaveA k₂ 0 0 * star (edgeWaveA k₂ 0 0) := by
  have hrepaired := contraction_bulkWaveNegA 0 0
  rw [Nat.cast_zero] at hrepaired
  rw [hrepaired]
  intro heq
  have hzero : (∫ k₂ in edgeK2Zone, edgeWaveA k₂ 0 0 * star (edgeWaveA k₂ 0 0)) = 0 := by
    linear_combination -heq / 2
  have hre : (∫ k₂ in edgeK2Zone, ‖edgeWaveA k₂ 0 0‖ ^ 2) = 0 := by
    have hsub : (fun k₂ : ℝ ↦ ((‖edgeWaveA k₂ 0 0‖ ^ 2 : ℝ) : ℂ)) =
        fun k₂ ↦ edgeWaveA k₂ 0 0 * star (edgeWaveA k₂ 0 0) := by
      ext k₂; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre' := congrArg Complex.re hzero
    have hc_eq : (∫ k₂ in edgeK2Zone, ((‖edgeWaveA k₂ 0 0‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ k₂ in edgeK2Zone, ‖edgeWaveA k₂ 0 0‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [← hsub, hc_eq, Complex.ofReal_re] at hre'
    exact hre'
  have hint_pos : 0 < ∫ k₂ in edgeK2Zone, ‖edgeWaveA k₂ 0 0‖ ^ 2 := by
    have hint_real : IntegrableOn (fun k₂ : ℝ ↦ ‖edgeWaveA k₂ 0 0‖ ^ 2) edgeK2Zone volume := by
      have hsub : (fun k₂ : ℝ ↦ ‖edgeWaveA k₂ 0 0‖ ^ 2) =
          fun k₂ ↦ (edgeWaveA k₂ 0 0 * star (edgeWaveA k₂ 0 0)).re := by
        ext k₂; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hsub]
      exact (integrableOn_edgeWaveA_mul_star 0 0 0 0).re
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_real]
    have hsub_supp : Set.Ioo (7 * Real.pi / (9 * Real.sqrt 3))
        (8 * Real.pi / (9 * Real.sqrt 3)) ⊆
        Function.support (fun k₂ : ℝ ↦ ‖edgeWaveA k₂ 0 0‖ ^ 2) ∩ edgeK2Zone := by
      intro k₂ hk₂
      have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      have hsqrt_ne : (Real.sqrt 3 : ℝ) ≠ 0 := hsqrt_pos.ne'
      have hθ1 : 7 * Real.pi / 18 < Real.sqrt 3 * k₂ / 2 := by
        have h : Real.sqrt 3 * (7 * Real.pi / (9 * Real.sqrt 3)) / 2 = 7 * Real.pi / 18 := by
          field_simp [hsqrt_ne]; ring
        nlinarith [hk₂.1, h]
      have hθ2 : Real.sqrt 3 * k₂ / 2 < 4 * Real.pi / 9 := by
        have h : Real.sqrt 3 * (8 * Real.pi / (9 * Real.sqrt 3)) / 2 = 4 * Real.pi / 9 := by
          field_simp [hsqrt_ne]; ring
        nlinarith [hk₂.2, h]
      have hmem_ico0 : 0 ≤ Real.sqrt 3 / 2 * k₂ := by linarith [Real.pi_pos]
      have hmem_icopi : Real.sqrt 3 / 2 * k₂ < Real.pi := by linarith [Real.pi_pos]
      have hlt1 : |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1 :=
        (abs_two_mul_cos_lt_one_iff_of_mem_Ico hmem_ico0 hmem_icopi).2
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsq_pos : 0 < ‖edgeWaveA k₂ 0 0‖ ^ 2 := by
        rw [norm_sq_edgeWaveA_of_lt hlt1 0 0, pow_zero, mul_one]
        have h4 : 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2 < 1 := by
          have h' := (sq_lt_one_iff_abs_lt_one _).2 hlt1; nlinarith
        exact mul_pos (div_pos hsqrt_pos (by positivity)) (by linarith)
      refine ⟨hsq_pos.ne', ?_⟩
      rw [mem_edgeK2Zone]
      refine ⟨?_, ?_⟩
      · have hneg : -2 * Real.pi / (3 * Real.sqrt 3) < 0 :=
          div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity)
        have hpos : 0 < 7 * Real.pi / (9 * Real.sqrt 3) := by positivity
        linarith [hk₂.1]
      · have hlt : 8 * Real.pi / (9 * Real.sqrt 3) < 4 * Real.pi / (3 * Real.sqrt 3) := by
          have h1 : 8 * Real.pi / (9 * Real.sqrt 3) < 12 * Real.pi / (9 * Real.sqrt 3) := by
            gcongr; linarith [Real.pi_pos]
          have h2 : 12 * Real.pi / (9 * Real.sqrt 3) = 4 * Real.pi / (3 * Real.sqrt 3) := by ring
          linarith
        linarith [hk₂.2]
    refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
    rw [Real.volume_Ioo]
    simp only [ENNReal.ofReal_pos, sub_pos]
    have h1 : 7 * Real.pi / (9 * Real.sqrt 3) < 8 * Real.pi / (9 * Real.sqrt 3) := by
      gcongr; linarith [Real.pi_pos]
    exact h1
  linarith

/-- **Bulk contraction `(\ref{id3})`**:
for all $m, m' \in \mathbb{Z}$ and $n, n' \in \mathbb{N}$,
$$\int_{\Omega^+} \phi^{(+)}(k; A(m, n))\phi^{(+)*}(k; A(m', n'))\, d^2k =
\frac{1}{2}\Bigl(\delta_{m,m'}\delta_{n,n'} -
\int_{\mathrm{edgeK2Zone}} \phi^{(0)}(k_2; A(m, n))\phi^{(0)*}(k_2; A(m', n'))\, dk_2\Bigr).$$ -/
theorem contraction_bulkWavePosA_mul_star (m m' : ℤ) (n n' : ℕ) :
    (∫ k in brillouinHalfZone, bulkWavePosA k m n * star (bulkWavePosA k m' n')) =
      (2 : ℂ)⁻¹ *
        ((if m = m' ∧ n = n' then (1 : ℂ) else 0) -
          ∫ k₂ in edgeK2Zone, edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n')) := by
  have h := completeness_A m m' n n'
  have hpos_eq : (fun k : EuclideanSpace ℝ (Fin 2) ↦
      bulkWavePosA k m n * star (bulkWavePosA k m' n') +
        bulkWaveNegA k m n * star (bulkWaveNegA k m' n')) =
      fun k ↦ 2 * (bulkWavePosA k m n * star (bulkWavePosA k m' n')) := by
    ext k
    simp only [bulkWaveNegA_eq_neg_bulkWavePosA, RCLike.star_def, map_neg, neg_mul,
      mul_neg, neg_neg]
    ring
  rw [hpos_eq, integral_const_mul] at h
  linear_combination h / 2

/-- **Bulk contraction `(\ref{id4})`**:
for all $m, m' \in \mathbb{Z}$ and $n, n' \in \mathbb{N}$,
$$\int_{\Omega^+} \phi^{(-)*}(k; A(m, n))\phi^{(-)}(k; A(m', n'))\, d^2k =
\frac{1}{2}\Bigl(\delta_{m,m'}\delta_{n,n'} -
\int_{\mathrm{edgeK2Zone}} \phi^{(0)}(k_2; A(m', n'))\phi^{(0)*}(k_2; A(m, n))\, dk_2\Bigr).$$ -/
theorem contraction_star_bulkWaveNegA_mul (m m' : ℤ) (n n' : ℕ) :
    (∫ k in brillouinHalfZone, star (bulkWaveNegA k m n) * bulkWaveNegA k m' n') =
      (2 : ℂ)⁻¹ *
        ((if m = m' ∧ n = n' then (1 : ℂ) else 0) -
          ∫ k₂ in edgeK2Zone, edgeWaveA k₂ m' n' * star (edgeWaveA k₂ m n)) := by
  have h := contraction_bulkWavePosA_mul_star m' m n' n
  have hcomm : (fun k : EuclideanSpace ℝ (Fin 2) ↦
      star (bulkWaveNegA k m n) * bulkWaveNegA k m' n') =
      fun k ↦ bulkWavePosA k m' n' * star (bulkWavePosA k m n) := by
    ext k
    simp only [bulkWaveNegA_eq_neg_bulkWavePosA, RCLike.star_def, map_neg, neg_mul,
      mul_neg, neg_neg, mul_comm]
  have heq_ite : (if m' = m ∧ n' = n then (1 : ℂ) else 0) =
      if m = m' ∧ n = n' then 1 else 0 := by
    by_cases h1 : m = m' ∧ n = n'
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd h1 h),
        ite_eq_left_iff.2 (fun h ↦ absurd ⟨h1.1.symm, h1.2.symm⟩ h)]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1),
        ite_eq_right_iff.2 (fun h ↦ absurd ⟨h.1.symm, h.2.symm⟩ h1)]
  rw [hcomm, h, heq_ite]

/-- **Discrete cylinder edge-projector idempotence**:
$\sum_{q \in \mathrm{ZigzagCylinderA}\ L} P_{\mathrm{edge}}^{(L)}(p, q)\,
P_{\mathrm{edge}}^{(L)}(q, r) = P_{\mathrm{edge}}^{(L)}(p, r)$. -/
theorem hasSum_cylinderEdgeProjector_mul {L : ℕ} [NeZero L]
    (p r : ZigzagCylinderA L) :
    HasSum (fun q : ZigzagCylinderA L ↦ cylinderEdgeProjector p q * cylinderEdgeProjector q r)
      (cylinderEdgeProjector p r) := by
  have hterm : ∀ q : ZigzagCylinderA L,
      cylinderEdgeProjector p q * cylinderEdgeProjector q r =
        ∑ ℓ : EdgeMode L, ∑ ℓ' : EdgeMode L,
          (cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' r)) *
            (cylinderEdgeWave ℓ' q * star (cylinderEdgeWave ℓ q)) := fun q ↦ by
    simp only [cylinderEdgeProjector_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    ring
  simp_rw [hterm]
  have hinner : ∀ ℓ ℓ' : EdgeMode L,
      HasSum (fun q : ZigzagCylinderA L ↦
        (cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' r)) *
          (cylinderEdgeWave ℓ' q * star (cylinderEdgeWave ℓ q)))
        ((cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' r)) *
          if ℓ' = ℓ then 1 else 0) := fun ℓ ℓ' ↦ by
    have hs := (summable_cylinderEdgeWave_mul_star ℓ' ℓ).hasSum
    rw [tsum_cylinderEdgeWave_mul_star ℓ' ℓ] at hs
    exact hs.mul_left _
  have hfin := hasSum_sum (s := (Finset.univ : Finset (EdgeMode L))) fun ℓ _ ↦
    hasSum_sum (s := (Finset.univ : Finset (EdgeMode L))) fun ℓ' _ ↦ hinner ℓ ℓ'
  have hsum_eq : (∑ ℓ : EdgeMode L, ∑ ℓ' : EdgeMode L,
      (cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' r)) *
        if ℓ' = ℓ then 1 else 0) = cylinderEdgeProjector p r := by
    rw [cylinderEdgeProjector_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [Finset.sum_ite_eq']
  simpa only [hsum_eq] using hfin

/-- **Discrete cylinder edge-band projector rank / trace**:
$\sum_{p \in \mathrm{ZigzagCylinderA}\ L} P_{\mathrm{edge}}^{(L)}(p, p) =
\mathrm{edgeModeCount}\ L$. -/
theorem tsum_cylinderEdgeProjector_diag (L : ℕ) [NeZero L] :
    ∑' p : ZigzagCylinderA L, cylinderEdgeProjector p p = (edgeModeCount L : ℂ) := by
  have hsum : ∀ ℓ : EdgeMode L,
      HasSum (fun p : ZigzagCylinderA L ↦ cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ p)) 1 :=
    fun ℓ ↦ by
      have hs := (summable_cylinderEdgeWave_mul_star ℓ ℓ).hasSum
      rw [tsum_cylinderEdgeWave_mul_star ℓ ℓ, ite_eq_left_iff.2 (fun h ↦ absurd rfl h)] at hs
      exact hs
  have htot := (hasSum_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hsum ℓ).tsum_eq
  have hcard : (∑ _ℓ : EdgeMode L, (1 : ℂ)) = (edgeModeCount L : ℂ) := by
    simp [edgeModeCount_def]
  rw [hcard] at htot
  simpa only [cylinderEdgeProjector_def] using htot

end Papers.arxiv_2211_09282

