module

public import PaperLib.Analysis.CStarModelTheory.CStarUltraproduct
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.StrictComparison
public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, "Connes implies Tsirelson:
   a simple proof", arXiv:2209.07940, https://arxiv.org/abs/2209.07940. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Matrix Sequence Algebra and Tracial Matrix Ultraproduct $M^\omega$

Formalizes Section 2 (`Connes-algebra.tex`) of Alexander Frei's *"Connes implies Tsirelson:
a simple proof"* (`arXiv:2209.07940`): the bounded matrix sequence C*-algebra
$\ell^\infty(M) = \prod_{n \ge 1}^{\ell^\infty} M_n(\mathbb{C})$, the induced ultralimit trace
$\mathrm{tr}_\omega(a) = \lim_{n \to \omega} \mathrm{tr}_n(a_n)$, the closed two-sided tracial
null ideal $c_\omega(M; \mathrm{tr}) = \{ a \in \ell^\infty(M) \mid \mathrm{tr}_\omega(a^* a) = 0
\}$, the tracial matrix ultraproduct $M^\omega = \ell^\infty(M) / c_\omega(M; \mathrm{tr})$ with
its faithful tracial state $\mathrm{tr}_\omega$, and block-diagonal matrix embeddings into
$M_{n+1}(\mathbb{C})$.

## Main declarations

- `Papers.«arxiv-2209.07940».MatrixSeqAlgebra`: bounded sequence algebra
  $\ell^\infty(M) = \prod_{n \in \mathbb{N}}^{\ell^\infty} M_{n+1}(\mathbb{C})$.
- `Papers.«arxiv-2209.07940».seqUltrafilterTrace`: ultralimit tracial state $\mathrm{tr}_\omega$
  on $\ell^\infty(M)$ along an ultrafilter $\omega$ on $\mathbb{N}$.
- `Papers.«arxiv-2209.07940».tracialNullIdeal`: closed two-sided $*$-ideal
  $c_\omega(M; \mathrm{tr})$ in $\ell^\infty(M)$.
- `Papers.«arxiv-2209.07940».MatrixTracialUltraproduct`: tracial matrix ultraproduct
  $M^\omega = \ell^\infty(M) / c_\omega(M; \mathrm{tr})$.
- `Papers.«arxiv-2209.07940».ultraproductTrace`: faithful tracial state $\mathrm{tr}_\omega$ on
  $M^\omega$.
- `Papers.«arxiv-2209.07940».blockDiagMatrixHom`: block-diagonal non-unital $*$-homomorphism
  $M_k(\mathbb{C}) \to_{\star\mathrm{na}} M_N(\mathbb{C})$ with explicit trace-defect and
  $L^2$-contraction bounds.

## Source correspondence

- `Connes-algebra.tex`, Section 2: bounded matrix sequence
  algebra $\ell^\infty(M)$, ultralimit trace $\mathrm{tr}_\omega$, tracial null ideal
  $c_\omega(M; \mathrm{tr})$, and matrix tracial ultraproduct $M^\omega$.
-/

@[expose] public noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Topology

namespace Papers.arxiv_2209_07940

open CStarAlgebra

section MatrixSequenceAlgebra

/-- The bounded matrix sequence C*-algebra
$\ell^\infty(M) = \prod_{n \in \mathbb{N}}^{\ell^\infty} M_{n+1}(\mathbb{C})$. -/
abbrev MatrixSeqAlgebra : Type :=
  CStarLpProduct (fun n : ℕ ↦ CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

theorem matrixSeqAlgebra_def :
    MatrixSeqAlgebra =
      CStarLpProduct (fun n : ℕ ↦ CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
  rfl

/-- Spectral partial order on `MatrixSeqAlgebra`. -/
scoped instance instPartialOrderMatrixSeqAlgebra : PartialOrder MatrixSeqAlgebra :=
  CStarAlgebra.spectralOrder MatrixSeqAlgebra

/-- Spectral `StarOrderedRing` structure on `MatrixSeqAlgebra`. -/
scoped instance instStarOrderedRingMatrixSeqAlgebra : StarOrderedRing MatrixSeqAlgebra :=
  CStarAlgebra.spectralOrderedRing MatrixSeqAlgebra

/-- Construct an element of `MatrixSeqAlgebra` from a uniformly norm-bounded sequence of matrices.
-/
def MatrixSeqAlgebra.mk
    (f : ∀ n : ℕ, CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hf : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) : MatrixSeqAlgebra :=
  CStarLpProduct.ofFun f hf

/-- Evaluate `a : MatrixSeqAlgebra` at coordinate `n : ℕ`. -/
def MatrixSeqAlgebra.coord (a : MatrixSeqAlgebra) (n : ℕ) :
    CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  CStarLpProduct.projStarAlgHom
    (A := fun k : ℕ ↦ CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ) n a

@[simp]
lemma MatrixSeqAlgebra.coord_mk
    (f : ∀ n : ℕ, CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hf : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) (n : ℕ) :
    (MatrixSeqAlgebra.mk f hf).coord n = f n :=
  rfl

@[scoped ext]
theorem MatrixSeqAlgebra.ext {a b : MatrixSeqAlgebra}
    (h : ∀ n : ℕ, a.coord n = b.coord n) : a = b :=
  CStarLpProduct.ext h

@[simp]
lemma MatrixSeqAlgebra.coord_zero (n : ℕ) : (0 : MatrixSeqAlgebra).coord n = 0 :=
  rfl

@[simp]
lemma MatrixSeqAlgebra.coord_one (n : ℕ) : (1 : MatrixSeqAlgebra).coord n = 1 :=
  rfl

@[simp]
lemma MatrixSeqAlgebra.coord_add (a b : MatrixSeqAlgebra) (n : ℕ) :
    (a + b).coord n = a.coord n + b.coord n :=
  rfl

@[simp]
lemma MatrixSeqAlgebra.coord_neg (a : MatrixSeqAlgebra) (n : ℕ) :
    (-a).coord n = -a.coord n :=
  rfl

@[simp]
lemma MatrixSeqAlgebra.coord_sub (a b : MatrixSeqAlgebra) (n : ℕ) :
    (a - b).coord n = a.coord n - b.coord n :=
  rfl

@[simp]
lemma MatrixSeqAlgebra.coord_mul (a b : MatrixSeqAlgebra) (n : ℕ) :
    (a * b).coord n = a.coord n * b.coord n :=
  rfl

@[simp]
lemma MatrixSeqAlgebra.coord_smul (c : ℂ) (a : MatrixSeqAlgebra) (n : ℕ) :
    (c • a).coord n = c • a.coord n :=
  rfl

@[simp]
lemma MatrixSeqAlgebra.coord_star (a : MatrixSeqAlgebra) (n : ℕ) :
    (star a).coord n = star (a.coord n) :=
  rfl

lemma MatrixSeqAlgebra.norm_coord_le (a : MatrixSeqAlgebra) (n : ℕ) :
    ‖a.coord n‖ ≤ ‖a‖ :=
  CStarLpProduct.norm_apply_le a n

lemma MatrixSeqAlgebra.norm_le_of_forall_le {a : MatrixSeqAlgebra} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ‖a.coord n‖ ≤ C) : ‖a‖ ≤ C :=
  CStarLpProduct.norm_le_of_forall_le hC h

lemma MatrixSeqAlgebra.nonneg_coord {a : MatrixSeqAlgebra} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ a.coord n := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [MatrixSeqAlgebra.coord_mul, MatrixSeqAlgebra.coord_star]
  exact star_mul_self_nonneg (y.coord n)

end MatrixSequenceAlgebra

section UltralimitTrace

private lemma normalizedTrace_eq_inv_mul_sum {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    CStarMatrix.normalizedTrace k M = (k : ℂ)⁻¹ * ∑ i : Fin k, M i i := by
  rw [CStarMatrix.normalizedTrace_apply]
  rfl

private lemma norm_normalizedTrace_le {k : ℕ} [NeZero k]
    (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖CStarMatrix.normalizedTrace k M‖ ≤ ‖M‖ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [normalizedTrace_eq_inv_mul_sum, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (k : ℝ)⁻¹ * ‖∑ i : Fin k, M i i‖
        ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖M i i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
    _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, ‖M‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ CStarMatrix.norm_entry_le_norm)
            (inv_nonneg.mpr hk_pos.le)
    _ = ‖M‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]

private lemma tendsto_normalizedTrace_coord (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    Tendsto (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) (a.coord n)) ω
      (𝓝 (limUnder (ω : Filter ℕ)
        (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) (a.coord n)))) := by
  let f : ℕ → ℂ := fun n ↦ CStarMatrix.normalizedTrace (n + 1) (a.coord n)
  have hmem : Metric.closedBall (0 : ℂ) ‖a‖ ∈ ω.map f := by
    refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun n ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_normalizedTrace_le (a.coord n)).trans (a.norm_coord_le n)
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖a‖).ultrafilter_le_nhds _
    (le_principal_iff.mpr hmem)
  exact tendsto_nhds_limUnder ⟨z, by rwa [Ultrafilter.coe_map] at hz⟩

/-- The ultralimit trace $\mathrm{tr}_\omega(a) = \lim_{n \to \omega} \mathrm{tr}_{n+1}(a_n)$ on
`MatrixSeqAlgebra` along an ultrafilter $\omega$ on $\mathbb{N}$. -/
def seqUltrafilterTrace (ω : Ultrafilter ℕ) : MatrixSeqAlgebra →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun a ↦
        limUnder (ω : Filter ℕ) (fun n ↦ CStarMatrix.normalizedTrace (n + 1) (a.coord n))
      map_add' := fun a b ↦ by
        refine tendsto_nhds_unique (tendsto_normalizedTrace_coord ω (a + b)) ?_
        have hsum :
            (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) ((a + b).coord n)) =
            (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) (a.coord n) +
              CStarMatrix.normalizedTrace (n + 1) (b.coord n)) := by
          ext n
          rw [MatrixSeqAlgebra.coord_add, map_add]
        rw [hsum]
        exact (tendsto_normalizedTrace_coord ω a).add (tendsto_normalizedTrace_coord ω b)
      map_smul' := fun c a ↦ by
        refine tendsto_nhds_unique (tendsto_normalizedTrace_coord ω (c • a)) ?_
        have hsmul :
            (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) ((c • a).coord n)) =
            (fun n : ℕ ↦ c * CStarMatrix.normalizedTrace (n + 1) (a.coord n)) := by
          ext n
          rw [MatrixSeqAlgebra.coord_smul, map_smul, smul_eq_mul]
        rw [hsmul]
        exact (tendsto_normalizedTrace_coord ω a).const_mul c }
    fun a ha ↦ by
      have hcl : IsClosed {z : ℂ | 0 ≤ z} := by
        rw [show {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | 0 = z.im} by
          ext z
          simp [Complex.nonneg_iff]]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_eq continuous_const Complex.continuous_im)
      exact hcl.mem_of_tendsto (tendsto_normalizedTrace_coord ω a)
        (Eventually.of_forall fun n ↦
          (CStarMatrix.normalizedTrace (n + 1)).map_nonneg (a.nonneg_coord ha n))

theorem seqUltrafilterTrace_apply (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    seqUltrafilterTrace ω a =
      limUnder (ω : Filter ℕ) (fun n ↦ CStarMatrix.normalizedTrace (n + 1) (a.coord n)) :=
  rfl

/-- Along the ultrafilter $\omega$, the coordinatewise normalized matrix traces converge to
`seqUltrafilterTrace ω a`. -/
theorem tendsto_seqUltrafilterTrace (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    Tendsto (fun n ↦ CStarMatrix.normalizedTrace (n + 1) (a.coord n)) ω
      (𝓝 (seqUltrafilterTrace ω a)) :=
  tendsto_normalizedTrace_coord ω a

/-- `seqUltrafilterTrace ω` is a tracial state on `MatrixSeqAlgebra`. -/
theorem isTracialState_seqUltrafilterTrace (ω : Ultrafilter ℕ) :
    (seqUltrafilterTrace ω).IsTracialState := by
  refine ⟨?_, fun a b ↦ ?_⟩
  · refine tendsto_nhds_unique (tendsto_seqUltrafilterTrace ω 1) ?_
    have hone :
        (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) ((1 : MatrixSeqAlgebra).coord n)) =
        fun _ ↦ (1 : ℂ) := by
      ext n
      rw [MatrixSeqAlgebra.coord_one,
        (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace (n + 1)).1.map_one]
    rw [hone]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (tendsto_seqUltrafilterTrace ω (a * b)) ?_
    have hcomm :
        (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) ((a * b).coord n)) =
        (fun n : ℕ ↦ CStarMatrix.normalizedTrace (n + 1) ((b * a).coord n)) := by
      ext n
      rw [MatrixSeqAlgebra.coord_mul, MatrixSeqAlgebra.coord_mul,
        (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace (n + 1)).1.map_mul_comm]
    rw [hcomm]
    exact tendsto_seqUltrafilterTrace ω (b * a)

lemma norm_seqUltrafilterTrace_le (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    ‖seqUltrafilterTrace ω a‖ ≤ ‖a‖ := by
  refine le_of_tendsto_of_tendsto (tendsto_seqUltrafilterTrace ω a).norm tendsto_const_nhds ?_
  exact Eventually.of_forall fun n ↦ (norm_normalizedTrace_le (a.coord n)).trans (a.norm_coord_le n)

@[fun_prop]
lemma continuous_seqUltrafilterTrace (ω : Ultrafilter ℕ) :
    Continuous (seqUltrafilterTrace ω) :=
  AddMonoidHomClass.continuous_of_bound (seqUltrafilterTrace ω) 1
    fun a ↦ by simpa only [one_mul] using norm_seqUltrafilterTrace_le ω a

lemma seqUltrafilterTrace_star (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    seqUltrafilterTrace ω (star a) = star (seqUltrafilterTrace ω a) :=
  map_star (seqUltrafilterTrace ω) a

private lemma cstar_star_mul_self_le_norm_sq_smul_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (x : A) :
    star x * x ≤ (((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : A)) := by
  have h1 := CStarAlgebra.star_left_conjugate_le_norm_smul
    (1 : A) (star x * x) (IsSelfAdjoint.star_mul_self x)
  simp only [star_one, one_pow, one_mul, mul_one, CStarRing.norm_star_mul_self, ← sq,
    ← Complex.coe_smul] at h1
  exact h1

private lemma cstar_conjugate_nonneg {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {h : A} (hh : 0 ≤ h) (u : A) :
    0 ≤ u * h * star u := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh
  have heq : u * (star y * y) * star u = star (y * star u) * (y * star u) := by
    simp only [star_mul, star_star, mul_assoc]
  rw [heq]
  exact star_mul_self_nonneg (y * star u)

private lemma seqUltrafilterTrace_mono (ω : Ultrafilter ℕ) {a b : MatrixSeqAlgebra}
    (hab : a ≤ b) : seqUltrafilterTrace ω a ≤ seqUltrafilterTrace ω b := by
  rw [← sub_nonneg, ← map_sub]
  exact (seqUltrafilterTrace ω).map_nonneg (sub_nonneg.mpr hab)

/-- Underlying carrier set $\{ a \in \ell^\infty(M) \mid \mathrm{tr}_\omega(a^* a) = 0 \}$ of the
closed two-sided tracial null ideal. -/
def tracialNullSet (ω : Ultrafilter ℕ) : Set MatrixSeqAlgebra :=
  { a : MatrixSeqAlgebra | seqUltrafilterTrace ω (star a * a) = 0 }

/-- The closed two-sided tracial null ideal
$c_\omega(M; \mathrm{tr}) = \{ a \in \ell^\infty(M) \mid \mathrm{tr}_\omega(a^* a) = 0 \}$. -/
def tracialNullIdeal (ω : Ultrafilter ℕ) : TwoSidedIdeal MatrixSeqAlgebra :=
  TwoSidedIdeal.mk'
    (tracialNullSet ω)
    (by simp [tracialNullSet])
    (fun {a b} ha hb ↦ by
      change seqUltrafilterTrace ω (star (a + b) * (a + b)) = 0
      change seqUltrafilterTrace ω (star a * a) = 0 at ha
      change seqUltrafilterTrace ω (star b * b) = 0 at hb
      have hpar : star (a + b) * (a + b) + star (a - b) * (a - b) =
          (2 : ℂ) • (star a * a + star b * b) := by
        simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, two_smul]
        abel
      have hsum0 : seqUltrafilterTrace ω (star (a + b) * (a + b)) +
          seqUltrafilterTrace ω (star (a - b) * (a - b)) = 0 := by
        rw [← map_add, hpar, map_smul, map_add, ha, hb, add_zero, smul_zero]
      have h1 : 0 ≤ seqUltrafilterTrace ω (star (a + b) * (a + b)) :=
        (seqUltrafilterTrace ω).map_nonneg (star_mul_self_nonneg _)
      have h2 : 0 ≤ seqUltrafilterTrace ω (star (a - b) * (a - b)) :=
        (seqUltrafilterTrace ω).map_nonneg (star_mul_self_nonneg _)
      exact le_antisymm (by
        have hle : seqUltrafilterTrace ω (star (a + b) * (a + b)) ≤
            seqUltrafilterTrace ω (star (a + b) * (a + b)) +
              seqUltrafilterTrace ω (star (a - b) * (a - b)) :=
          le_add_of_nonneg_right h2
        rwa [hsum0] at hle) h1)
    (fun {a} ha ↦ by simpa [tracialNullSet] using ha)
    (fun x {a} ha ↦ by
      change seqUltrafilterTrace ω (star (x * a) * (x * a)) = 0
      change seqUltrafilterTrace ω (star a * a) = 0 at ha
      have hle : star (x * a) * (x * a) ≤ (((‖x‖ ^ 2 : ℝ) : ℂ) • (star a * a)) := by
        have hbase : (0 : MatrixSeqAlgebra) ≤
            (((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : MatrixSeqAlgebra)) - star x * x :=
          sub_nonneg.mpr (cstar_star_mul_self_le_norm_sq_smul_one x)
        have hconj := cstar_conjugate_nonneg hbase (star a)
        rw [star_star, mul_sub, sub_mul, mul_smul_comm, mul_one,
          smul_mul_assoc, ← sub_nonneg] at hconj
        simpa [star_mul, mul_assoc] using hconj
      have hle_tr : seqUltrafilterTrace ω (star (x * a) * (x * a)) ≤ 0 := by
        calc
          seqUltrafilterTrace ω (star (x * a) * (x * a))
              ≤ seqUltrafilterTrace ω (((‖x‖ ^ 2 : ℝ) : ℂ) • (star a * a)) :=
                seqUltrafilterTrace_mono ω hle
          _ = ((‖x‖ ^ 2 : ℝ) : ℂ) • seqUltrafilterTrace ω (star a * a) :=
                (seqUltrafilterTrace ω).map_smul _ _
          _ = 0 := by rw [ha, smul_zero]
      exact le_antisymm hle_tr ((seqUltrafilterTrace ω).map_nonneg (star_mul_self_nonneg _)))
    (fun {a} y ha ↦ by
      change seqUltrafilterTrace ω (star (a * y) * (a * y)) = 0
      change seqUltrafilterTrace ω (star a * a) = 0 at ha
      have htr : ∀ u v : MatrixSeqAlgebra,
          seqUltrafilterTrace ω (u * v) = seqUltrafilterTrace ω (v * u) :=
        (isTracialState_seqUltrafilterTrace ω).map_mul_comm
      have ha_star : seqUltrafilterTrace ω (a * star a) = 0 := by
        rwa [htr a (star a)]
      have hle : y * star y ≤ (((‖star y‖ ^ 2 : ℝ) : ℂ) • (1 : MatrixSeqAlgebra)) := by
        simpa using cstar_star_mul_self_le_norm_sq_smul_one (star y)
      have hconj : a * (y * star y) * star a ≤ (((‖star y‖ ^ 2 : ℝ) : ℂ) • (a * star a)) := by
        have hbase : (0 : MatrixSeqAlgebra) ≤
            (((‖star y‖ ^ 2 : ℝ) : ℂ) • (1 : MatrixSeqAlgebra)) - y * star y :=
          sub_nonneg.mpr hle
        have hc := cstar_conjugate_nonneg hbase a
        rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc] at hc
        exact sub_nonneg.mp hc
      have hle_tr : seqUltrafilterTrace ω (star (a * y) * (a * y)) ≤ 0 := by
        calc
          seqUltrafilterTrace ω (star (a * y) * (a * y))
              = seqUltrafilterTrace ω ((a * y) * star (a * y)) := htr _ _
          _ = seqUltrafilterTrace ω (a * (y * star y) * star a) := by
                simp [star_mul, mul_assoc]
          _ ≤ seqUltrafilterTrace ω (((‖star y‖ ^ 2 : ℝ) : ℂ) • (a * star a)) :=
                seqUltrafilterTrace_mono ω hconj
          _ = ((‖star y‖ ^ 2 : ℝ) : ℂ) • seqUltrafilterTrace ω (a * star a) :=
                (seqUltrafilterTrace ω).map_smul _ _
          _ = 0 := by rw [ha_star, smul_zero]
      exact le_antisymm hle_tr ((seqUltrafilterTrace ω).map_nonneg (star_mul_self_nonneg _)))

@[simp]
theorem mem_tracialNullIdeal_iff (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    a ∈ tracialNullIdeal ω ↔ seqUltrafilterTrace ω (star a * a) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- `tracialNullIdeal ω` is norm-closed in `MatrixSeqAlgebra`. -/
scoped instance isClosed_tracialNullIdeal (ω : Ultrafilter ℕ) :
    IsClosed (tracialNullIdeal ω : Set MatrixSeqAlgebra) := by
  have hcont : Continuous (fun a : MatrixSeqAlgebra ↦ seqUltrafilterTrace ω (star a * a)) :=
    (continuous_seqUltrafilterTrace ω).comp (continuous_star.mul continuous_id)
  have hset : (tracialNullIdeal ω : Set MatrixSeqAlgebra) =
      (fun a : MatrixSeqAlgebra ↦ seqUltrafilterTrace ω (star a * a)) ⁻¹' {0} :=
    TwoSidedIdeal.coe_mk' _ _ _ _ _ _
  rw [hset]
  exact isClosed_singleton.preimage hcont

end UltralimitTrace

section MatrixUltraproduct

/-- The tracial matrix ultraproduct $M^\omega = \ell^\infty(M) / c_\omega(M; \mathrm{tr})$ along an
ultrafilter $\omega$ on $\mathbb{N}$. -/
abbrev MatrixTracialUltraproduct (ω : Ultrafilter ℕ) : Type :=
  MatrixSeqAlgebra ⧸ tracialNullIdeal ω

theorem matrixTracialUltraproduct_def (ω : Ultrafilter ℕ) :
    MatrixTracialUltraproduct ω = (MatrixSeqAlgebra ⧸ tracialNullIdeal ω) :=
  rfl

/-- Spectral partial order on `MatrixTracialUltraproduct ω`. -/
scoped instance instPartialOrderMatrixTracialUltraproduct (ω : Ultrafilter ℕ) :
    PartialOrder (MatrixTracialUltraproduct ω) :=
  CStarAlgebra.spectralOrder (MatrixTracialUltraproduct ω)

/-- Spectral `StarOrderedRing` structure on `MatrixTracialUltraproduct ω`. -/
scoped instance instStarOrderedRingMatrixTracialUltraproduct (ω : Ultrafilter ℕ) :
    StarOrderedRing (MatrixTracialUltraproduct ω) :=
  CStarAlgebra.spectralOrderedRing (MatrixTracialUltraproduct ω)

/-- Ordered additive monoid structure on `MatrixTracialUltraproduct ω`. -/
scoped instance instIsOrderedAddMonoidMatrixTracialUltraproduct (ω : Ultrafilter ℕ) :
    IsOrderedAddMonoid (MatrixTracialUltraproduct ω) :=
  StarOrderedRing.toIsOrderedAddMonoid

lemma matrixTracialUltraproduct_eq_star_mul_self_of_nonneg {A : Type*} [CStarAlgebra A] {q : A}
    (hq : @LE.le A (@Preorder.toLE A (@PartialOrder.toPreorder A (CStarAlgebra.spectralOrder A)))
      0 q) :
    ∃ r : A, q = star r * r := by
  let instPO : PartialOrder A := CStarAlgebra.spectralOrder A
  let instSOR : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq

/-- Canonical surjective quotient unital $*$-algebra homomorphism
$\ell^\infty(M) \to_{\star\mathrm{alg}} M^\omega$. -/
def matrixUltraproductQuotHom (ω : Ultrafilter ℕ) :
    MatrixSeqAlgebra →⋆ₐ[ℂ] MatrixTracialUltraproduct ω :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (tracialNullIdeal ω)

/-- The quotient homomorphism $\ell^\infty(M) \to_{\star\mathrm{alg}} M^\omega$ is surjective. -/
theorem matrixUltraproductQuotHom_surjective (ω : Ultrafilter ℕ) :
    Function.Surjective (matrixUltraproductQuotHom ω) :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective (tracialNullIdeal ω)

lemma seqUltrafilterTrace_eq_zero_of_mem_ideal (ω : Ultrafilter ℕ)
    {a : MatrixSeqAlgebra} (ha : a ∈ tracialNullIdeal ω) :
    seqUltrafilterTrace ω a = 0 := by
  rw [mem_tracialNullIdeal_iff] at ha
  have hcs := PositiveLinearMap.norm_map_star_mul_sq_le (seqUltrafilterTrace ω) 1 a
  rw [star_one, one_mul, ha, norm_zero, mul_zero] at hcs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))

/-- Underlying $\mathbb{C}$-linear functional of the ultraproduct trace on
`MatrixTracialUltraproduct ω`. -/
def ultraproductTraceLinear (ω : Ultrafilter ℕ) : MatrixTracialUltraproduct ω →ₗ[ℂ] ℂ :=
  (tracialNullIdeal ω).toSubmodule.liftQ
    (seqUltrafilterTrace ω).toLinearMap
    (fun _ ha ↦ seqUltrafilterTrace_eq_zero_of_mem_ideal ω ha)

private lemma ultraproductTraceLinear_quotHom (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    ultraproductTraceLinear ω (matrixUltraproductQuotHom ω a) = seqUltrafilterTrace ω a := by
  rw [ultraproductTraceLinear, matrixUltraproductQuotHom,
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
    ← TwoSidedIdeal.Quotient.submoduleQuotientMk_toSubmodule_eq_mk]
  exact Submodule.liftQ_apply _ _ _

/-- The induced faithful tracial state $\mathrm{tr}_\omega$ on `MatrixTracialUltraproduct ω`. -/
def ultraproductTrace (ω : Ultrafilter ℕ) : MatrixTracialUltraproduct ω →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (ultraproductTraceLinear ω) fun q hq ↦ by
    obtain ⟨r, rfl⟩ := matrixTracialUltraproduct_eq_star_mul_self_of_nonneg hq
    obtain ⟨a, rfl⟩ := matrixUltraproductQuotHom_surjective ω r
    rw [← map_star, ← map_mul, ultraproductTraceLinear_quotHom]
    exact (seqUltrafilterTrace ω).map_nonneg (star_mul_self_nonneg a)

@[simp]
theorem ultraproductTrace_quotHom (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    ultraproductTrace ω (matrixUltraproductQuotHom ω a) = seqUltrafilterTrace ω a :=
  ultraproductTraceLinear_quotHom ω a

/-- `ultraproductTrace ω` is a faithful tracial state on `MatrixTracialUltraproduct ω`. -/
theorem isTracialState_and_isFaithful_ultraproductTrace (ω : Ultrafilter ℕ) :
    (ultraproductTrace ω).IsTracialState ∧ (ultraproductTrace ω).IsFaithful := by
  have htr_seq := isTracialState_seqUltrafilterTrace ω
  refine ⟨⟨?_, fun q₁ q₂ ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rw [← map_one (matrixUltraproductQuotHom ω), ultraproductTrace_quotHom, htr_seq.map_one]
  · obtain ⟨a, rfl⟩ := matrixUltraproductQuotHom_surjective ω q₁
    obtain ⟨b, rfl⟩ := matrixUltraproductQuotHom_surjective ω q₂
    rw [← map_mul, ← map_mul, ultraproductTrace_quotHom, ultraproductTrace_quotHom,
      htr_seq.map_mul_comm]
  · obtain ⟨a, rfl⟩ := matrixUltraproductQuotHom_surjective ω q
    rw [← map_star, ← map_mul, ultraproductTrace_quotHom, ← mem_tracialNullIdeal_iff] at hq
    rw [matrixUltraproductQuotHom, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
    exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := tracialNullIdeal ω)).mpr hq

lemma ultraproductTrace_star (ω : Ultrafilter ℕ) (q : MatrixTracialUltraproduct ω) :
    ultraproductTrace ω (star q) = star (ultraproductTrace ω q) := by
  obtain ⟨a, rfl⟩ := matrixUltraproductQuotHom_surjective ω q
  rw [← map_star, ultraproductTrace_quotHom, ultraproductTrace_quotHom, seqUltrafilterTrace_star]

/-- The tracial matrix ultraproduct `MatrixTracialUltraproduct ω` is nontrivial. -/
scoped instance instNontrivialMatrixTracialUltraproduct (ω : Ultrafilter ℕ) :
    Nontrivial (MatrixTracialUltraproduct ω) := by
  refine ⟨0, 1, fun h01 ↦ ?_⟩
  have h := congrArg (ultraproductTrace ω) h01
  rw [map_zero, (isTracialState_and_isFaithful_ultraproductTrace ω).1.map_one] at h
  exact zero_ne_one h

end MatrixUltraproduct

section BlockDiagonalMatrixEmbedding

private def singleBlockEquiv (k N b : ℕ) (hk : 0 < k) (hb : b < N / k) :
    Fin k ≃ (Finset.univ.filter (fun l : Fin N ↦ l.1 / k = b)) where
  toFun r := ⟨⟨b * k + r.1, by
    have h1 : b * k + r.1 < b * k + k := add_lt_add_right r.2 (b * k)
    have h2 : (b + 1) * k ≤ (N / k) * k := Nat.mul_le_mul_right k hb
    have h3 : (N / k) * k ≤ N := Nat.div_mul_le_self N k
    linarith [show (b + 1) * k = b * k + k by ring]⟩, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm b k, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, add_zero]⟩
  invFun l := ⟨l.1.1 % k, Nat.mod_lt l.1.1 hk⟩
  left_inv r := Fin.ext (by
    dsimp
    rw [mul_comm b k, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
  right_inv l := Subtype.ext (Fin.ext (by
    have hdiv : l.1.1 / k = b := (Finset.mem_filter.mp l.2).2
    dsimp
    nth_rw 1 [← hdiv]
    rw [mul_comm (l.1.1 / k) k, Nat.div_add_mod]))

private def blockIndexEquiv (k N : ℕ) (hk : 0 < k) :
    Fin (N / k) × Fin k ≃ (Finset.univ.filter (fun i : Fin N ↦ i.1 / k < N / k)) where
  toFun p := ⟨⟨p.1.1 * k + p.2.1, by
    have h1 : p.1.1 * k + p.2.1 < p.1.1 * k + k := add_lt_add_right p.2.2 (p.1.1 * k)
    have h2 : (p.1.1 + 1) * k ≤ (N / k) * k := Nat.mul_le_mul_right k p.1.2
    have h3 : (N / k) * k ≤ N := Nat.div_mul_le_self N k
    linarith [show (p.1.1 + 1) * k = p.1.1 * k + k by ring]⟩, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm p.1.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt p.2.2, add_zero]
    exact p.1.2⟩
  invFun i := ⟨⟨i.1.1 / k, (Finset.mem_filter.mp i.2).2⟩, ⟨i.1.1 % k, Nat.mod_lt i.1.1 hk⟩⟩
  left_inv p := Prod.ext
    (Fin.ext (by
      dsimp
      rw [mul_comm p.1.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt p.2.2, add_zero]))
    (Fin.ext (by
      dsimp
      rw [mul_comm p.1.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]))
  right_inv i := Subtype.ext (Fin.ext (by
    dsimp
    rw [mul_comm (i.1.1 / k) k, Nat.div_add_mod]))

/-- Block-diagonal non-unital $*$-algebra homomorphism embedding $M_k(\mathbb{C})$ into
$M_N(\mathbb{C})$ by repeating $N / k$ diagonal copies of size $k$ and padding the remaining
$N \bmod k$ rows and columns by $0$. -/
def blockDiagMatrixHom (k N : ℕ) [NeZero k] :
    CStarMatrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) ℂ where
  toFun M :=
    let hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    CStarMatrix.ofMatrix <| Matrix.of fun i j : Fin N ↦
      if i.1 / k < N / k ∧ i.1 / k = j.1 / k then
        M ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ ⟨j.1 % k, Nat.mod_lt j.1 hk⟩
      else 0
  map_smul' c M := by
    ext i j
    simp only [CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      MonoidHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  map_zero' := by
    ext i j
    simp
  map_add' M₁ M₂ := by
    ext i j
    simp only [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_mul' M₁ M₂ := by
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    ext i j
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases hij : i.1 / k < N / k ∧ i.1 / k = j.1 / k
    · rcases hij with ⟨hiq, hij_eq⟩
      have hij' : i.1 / k < N / k ∧ i.1 / k = j.1 / k := ⟨hiq, hij_eq⟩
      rw [ite_eq_left hij']
      have hterm (l : Fin N) :
          (if i.1 / k < N / k ∧ i.1 / k = l.1 / k then
              M₁ ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ ⟨l.1 % k, Nat.mod_lt l.1 hk⟩ else 0) *
            (if l.1 / k < N / k ∧ l.1 / k = j.1 / k then
              M₂ ⟨l.1 % k, Nat.mod_lt l.1 hk⟩ ⟨j.1 % k, Nat.mod_lt j.1 hk⟩ else 0) =
          if l.1 / k = i.1 / k then
            M₁ ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ ⟨l.1 % k, Nat.mod_lt l.1 hk⟩ *
              M₂ ⟨l.1 % k, Nat.mod_lt l.1 hk⟩ ⟨j.1 % k, Nat.mod_lt j.1 hk⟩
          else 0 := by
        by_cases hlb : l.1 / k = i.1 / k
        · have hlq : l.1 / k < N / k := hlb ▸ hiq
          have hlj : l.1 / k = j.1 / k := hlb.trans hij_eq
          have h1 : i.1 / k < N / k ∧ i.1 / k = l.1 / k := ⟨hiq, hlb.symm⟩
          have h2 : l.1 / k < N / k ∧ l.1 / k = j.1 / k := ⟨hlq, hlj⟩
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hlb]
        · have hne1 : ¬ (i.1 / k < N / k ∧ i.1 / k = l.1 / k) := fun ⟨_, h⟩ ↦ hlb h.symm
          rw [ite_eq_right hne1, zero_mul, ite_eq_right hlb]
      conv_rhs =>
        arg 2
        ext l
        rw [hterm l]
      rw [← Finset.sum_filter,
        ← Finset.sum_coe_sort (Finset.univ.filter (fun l : Fin N ↦ l.1 / k = i.1 / k))]
      refine Fintype.sum_equiv (singleBlockEquiv k N (i.1 / k) hk hiq)
        (fun r : Fin k ↦
          M₁ ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ r * M₂ r ⟨j.1 % k, Nat.mod_lt j.1 hk⟩)
        (fun l : (Finset.univ.filter (fun l : Fin N ↦ l.1 / k = i.1 / k)) ↦
          M₁ ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ ⟨l.1.1 % k, Nat.mod_lt l.1.1 hk⟩ *
            M₂ ⟨l.1.1 % k, Nat.mod_lt l.1.1 hk⟩ ⟨j.1 % k, Nat.mod_lt j.1 hk⟩)
        fun r ↦ ?_
      have hr : (⟨((singleBlockEquiv k N (i.1 / k) hk hiq) r).1.1 % k,
          Nat.mod_lt _ hk⟩ : Fin k) = r := by
        ext
        change ((i.1 / k) * k + r.1) % k = r.1
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      rw [hr]
    · rw [ite_eq_right hij]
      symm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : (i.1 / k < N / k ∧ i.1 / k = l.1 / k) ∧
          (l.1 / k < N / k ∧ l.1 / k = j.1 / k)
      · exact False.elim (hij ⟨hl.1.1, hl.1.2.trans hl.2.2⟩)
      · rw [not_and_or] at hl
        rcases hl with hl | hl
        · rw [ite_eq_right hl, zero_mul]
        · rw [ite_eq_right hl, mul_zero]
  map_star' M := by
    ext i j
    simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases hij : i.1 / k < N / k ∧ i.1 / k = j.1 / k
    · have hji : j.1 / k < N / k ∧ j.1 / k = i.1 / k :=
        ⟨hij.2 ▸ hij.1, hij.2.symm⟩
      rw [ite_eq_left hij, ite_eq_left hji]
    · have hji : ¬ (j.1 / k < N / k ∧ j.1 / k = i.1 / k) :=
        fun ⟨h1, h2⟩ ↦ hij ⟨h2 ▸ h1, h2.symm⟩
      rw [ite_eq_right hij, ite_eq_right hji, star_zero]

lemma norm_blockDiagMatrixHom_le (k N : ℕ) [NeZero k]
    (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖blockDiagMatrixHom k N M‖ ≤ ‖M‖ :=
  NonUnitalStarAlgHom.norm_apply_le (blockDiagMatrixHom k N) M

/-- Normalized trace of a block-diagonal embedding scales by the fill fraction
$\lfloor N / k \rfloor k / N$. -/
theorem normalizedTrace_blockDiagMatrixHom (k N : ℕ) [NeZero k] [NeZero N]
    (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    CStarMatrix.normalizedTrace N (blockDiagMatrixHom k N M) =
      ((((N / k) * k : ℕ) : ℂ) / (N : ℂ)) * CStarMatrix.normalizedTrace k M := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [normalizedTrace_eq_inv_mul_sum, normalizedTrace_eq_inv_mul_sum]
  have hdiag (i : Fin N) :
      (blockDiagMatrixHom k N M) i i =
        if i.1 / k < N / k then
          M ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ ⟨i.1 % k, Nat.mod_lt i.1 hk⟩
        else 0 := by
    simp [blockDiagMatrixHom]
  conv_lhs =>
    arg 2
    arg 2
    ext i
    rw [hdiag i]
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
  have hbij :
      (∑ i : (Finset.univ.filter (fun i : Fin N ↦ i.1 / k < N / k)),
        M ⟨i.1.1 % k, Nat.mod_lt i.1.1 hk⟩ ⟨i.1.1 % k, Nat.mod_lt i.1.1 hk⟩) =
      ∑ p : Fin (N / k) × Fin k, M p.2 p.2 := by
    symm
    refine Fintype.sum_equiv (blockIndexEquiv k N hk)
      (fun p : Fin (N / k) × Fin k ↦ M p.2 p.2)
      (fun i : (Finset.univ.filter (fun i : Fin N ↦ i.1 / k < N / k)) ↦
        M ⟨i.1.1 % k, Nat.mod_lt i.1.1 hk⟩ ⟨i.1.1 % k, Nat.mod_lt i.1.1 hk⟩)
      fun p ↦ ?_
    have hp : (⟨((blockIndexEquiv k N hk) p).1.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = p.2 := by
      ext
      change (p.1.1 * k + p.2.1) % k = p.2.1
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
    rw [hp]
  rw [hbij, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hN0, hk0]

lemma norm_normalizedTrace_blockDiagMatrixHom_sub_le (k N : ℕ) [NeZero k] [NeZero N]
    (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖CStarMatrix.normalizedTrace N (blockDiagMatrixHom k N M) -
      CStarMatrix.normalizedTrace k M‖ ≤ ((k : ℝ) / (N : ℝ)) * ‖M‖ := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [normalizedTrace_blockDiagMatrixHom k N M]
  have hsplit : (((N / k) * k : ℕ) : ℂ) / (N : ℂ) - 1 = -(((N % k : ℕ) : ℂ) / (N : ℂ)) := by
    have hdiv : (N : ℂ) = (((N / k) * k : ℕ) : ℂ) + ((N % k : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod' N k).symm
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN0]
    linear_combination -hdiv
  have hsub : ((((N / k) * k : ℕ) : ℂ) / (N : ℂ)) * CStarMatrix.normalizedTrace k M -
      CStarMatrix.normalizedTrace k M =
      -(((N % k : ℕ) : ℂ) / (N : ℂ)) * CStarMatrix.normalizedTrace k M := by
    linear_combination CStarMatrix.normalizedTrace k M * hsplit
  rw [hsub, norm_mul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hmod_le : ((N % k : ℕ) : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt N hk).le) (Nat.cast_nonneg N)
  exact mul_le_mul hmod_le (norm_normalizedTrace_le M) (norm_nonneg _)
    (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N))

lemma matrixTracialL2NormSq_blockDiagMatrixHom_le (k N : ℕ) [NeZero k] [NeZero N]
    (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    VonNeumannAlgebra.matrixTracialL2NormSq (blockDiagMatrixHom k N M) ≤
      VonNeumannAlgebra.matrixTracialL2NormSq M := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [VonNeumannAlgebra.matrixTracialL2NormSq_apply, VonNeumannAlgebra.matrixTracialL2NormSq_apply,
    ← map_star, ← map_mul, normalizedTrace_blockDiagMatrixHom k N (star M * M)]
  have hnn : 0 ≤ CStarMatrix.normalizedTrace k (star M * M) :=
    (CStarMatrix.normalizedTrace k).map_nonneg (star_mul_self_nonneg M)
  have hre_nn : 0 ≤ (CStarMatrix.normalizedTrace k (star M * M)).re :=
    (Complex.nonneg_iff.mp hnn).1
  have hreal_prod :
      (((((N / k) * k : ℕ) : ℂ) / (N : ℂ)) * CStarMatrix.normalizedTrace k (star M * M)).re =
      (((N / k) * k : ℕ) : ℝ) / (N : ℝ) * (CStarMatrix.normalizedTrace k (star M * M)).re := by
    have hcoe : ((((N / k) * k : ℕ) : ℂ) / (N : ℂ)) =
        (((((N / k) * k : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoe, Complex.re_ofReal_mul]
  rw [hreal_prod]
  have hratio_le : (((N / k) * k : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr (Nat.div_mul_le_self N k))
  exact mul_le_of_le_one_left hre_nn hratio_le

lemma matrixTracialL2NormSq_one_sub_blockDiagMatrixHom_one_le (k N : ℕ) [NeZero k] [NeZero N] :
    VonNeumannAlgebra.matrixTracialL2NormSq (1 - blockDiagMatrixHom k N 1) ≤ (k : ℝ) / (N : ℝ) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set P := blockDiagMatrixHom k N 1
  have hP_proj : star (1 - P) * (1 - P) = 1 - P := by
    have h1 : star P = P := by rw [← map_star, star_one]
    have h2 : P * P = P := by rw [← map_mul, mul_one]
    simp [star_sub, h1, mul_sub, sub_mul, h2]
  rw [VonNeumannAlgebra.matrixTracialL2NormSq_apply, hP_proj, map_sub,
    (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace N).1.map_one,
    normalizedTrace_blockDiagMatrixHom k N 1,
    (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace k).1.map_one, mul_one]
  have hsplit : (1 : ℂ) - (((N / k) * k : ℕ) : ℂ) / (N : ℂ) = ((N % k : ℕ) : ℂ) / (N : ℂ) := by
    have hdiv : (N : ℂ) = (((N / k) * k : ℕ) : ℂ) + ((N % k : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod' N k).symm
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN0]
    linear_combination hdiv
  rw [hsplit]
  have hcoe : ((N % k : ℕ) : ℂ) / (N : ℂ) = ((((N % k : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcoe, Complex.ofReal_re]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt N hk).le) (Nat.cast_nonneg N)

end BlockDiagonalMatrixEmbedding

end Papers.arxiv_2209_07940

end
