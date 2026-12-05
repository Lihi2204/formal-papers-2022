module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikshapathi Gouda, Italo Atzeni, Antti
   Tölli, "Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive
   MIMO", arXiv:2211.07172 (v1), https://arxiv.org/abs/2211.07172. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2211_07172.Defs
public import Papers.arxiv_2211_07172.ProblemFormulation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Matrix

/-!
# High-SNR Power Allocation, Zero-Forcing Limit, and Asymptotic Rate Equivalence

Formalizes the high-SNR multi-group multicast asymptotics under standard Lean axioms: normalized
effective channels, interference-free SINR reduction, zero-forcing limits of regularized KKT
precoders, KKT stationarity and global optimality of high-SNR power allocations, constant rate
differences, single-group rate sandwiching, and vanishing normalized rate differences at high SNR.

## Source correspondence
Section III-B Proposition 1 (`pro:1`, `L426`–`L468`, `eq:snr_UE_k`, `eq:appxsmse`, `eq:ratediff`,
`JournalSC.tex:460`, `eq:ratediffAppx`) and Appendix B (`app:A2`, `L1116`–`L1130`) of
`arXiv:2211.07172v1`.

## Formalization Notes
Unnumbered inequality `JournalSC.tex:460` fails for `G ≥ 2` and Proposition 1 (`pro:1`) requires
sufficient spatial degrees of freedom; `singleGroup_rate_sandwiched` proves `G = 1`, while
`prop1_globalMin_tendsto_normalized_rate_diff` and
`prop1_globalMin_tendsto_normalized_rate_diff_of_linearIndependent` prove repaired Proposition 1 on
actual global MSE minimizers for all `G ≥ 1` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2211_07172

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

private lemma toEuclideanLin_ofLp_hs {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl
private lemma toEuclideanLin_one_hs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) : (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
  ext i; rw [congrFun (toEuclideanLin_ofLp_hs (1 : Matrix ι ι ℂ) x) i, Matrix.one_mulVec]
private lemma toEuclideanLin_mul_hs {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i; rw [congrFun (toEuclideanLin_ofLp_hs A _) i,
    show B.toEuclideanLin x = WithLp.toLp 2 (B *ᵥ x.ofLp) from rfl,
    congrFun (toEuclideanLin_ofLp_hs (A * B) x) i, Matrix.mulVec_mulVec]
private lemma continuousAt_finset_sum_hs {α β κ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset κ)
    {f : κ → α → β} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section NormEffChannel
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
/-- Normalized effective downlink channel `⟪v_k, H_kᴴ w_{g_{k'}}⟫ / (‖v_k‖ ‖w_{g_{k'}}‖)`. -/
noncomputable def normEffChannel (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k k' : Fin K) : ℂ :=
  ⟪v k, effDownlinkChannel H w k (groupOf k')⟫_ℂ /
    ((‖v k‖ : ℂ) * (‖aggPrecoder w (groupOf k')‖ : ℂ))
/-- Definitional unfolding of `normEffChannel`. -/
theorem normEffChannel_def (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k k' : Fin K) :
    normEffChannel H groupOf w v k k' = ⟪v k, effDownlinkChannel H w k (groupOf k')⟫_ℂ /
      ((‖v k‖ : ℂ) * (‖aggPrecoder w (groupOf k')‖ : ℂ)) := by rfl
/-- Under nonzero MMSE combiner and group precoder with `0 < σSq`, `normEffChannel` is positive. -/
theorem normEffChannel_mmse_nonneg_real {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (k : Fin K) (hvk : v k = mmseCombiner H groupOf σSq w k) (hv_ne : ‖v k‖ ≠ 0)
    (hw_ne : ‖aggPrecoder w (groupOf k)‖ ≠ 0) :
    (normEffChannel H groupOf w v k k).im = 0 ∧ 0 < (normEffChannel H groupOf w v k k).re := by
  have hv0 : ‖mmseCombiner H groupOf σSq w k‖ ≠ 0 := hvk ▸ hv_ne
  have him := (inner_mmseCombiner_effChannel_nonneg_real H groupOf hσ w k).1
  have hz : ⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k (groupOf k)⟫_ℂ =
      ((⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)
  rw [normEffChannel_def, hvk, hz, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_pos (inner_mmseCombiner_effChannel_pos H groupOf hσ w k (norm_ne_zero_iff.mp hv0))
    (mul_pos (lt_of_le_of_ne (norm_nonneg _) hv0.symm)
      (lt_of_le_of_ne (norm_nonneg _) hw_ne.symm))⟩
/-- When inter-group interference vanishes, `sinr` reduces to `‖w_{g_k}‖² ‖c_{k,k}‖² / σSq`. -/
theorem sinr_eq_highSnr_of_zero_interference {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (k : Fin K) (hv_ne : ‖v k‖ ≠ 0)
    (hzero : ∀ g ≠ groupOf k, ⟪v k, effDownlinkChannel H w k g⟫_ℂ = 0) : sinr H groupOf σSq w v k =
      (‖aggPrecoder w (groupOf k)‖ ^ 2 * ‖normEffChannel H groupOf w v k k‖ ^ 2) / σSq := by
  have hsum : ∑ g ∈ Finset.univ.erase (groupOf k), ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun g hg ↦ by simp [hzero g (Finset.ne_of_mem_erase hg)]
  rw [sinr_def, hsum, zero_add, normEffChannel_def, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hw : ‖aggPrecoder w (groupOf k)‖ = 0
  · have heff0 : effDownlinkChannel H w k (groupOf k) = 0 := by
      rw [effDownlinkChannel_def, norm_eq_zero.mp hw, map_zero]
    simp [hw, heff0]
  · field_simp [pow_ne_zero 2 hv_ne, pow_ne_zero 2 hw, ne_of_gt hσ]
end NormEffChannel

section ZeroForcing
variable {B K G M N : ℕ}
/-- Matrix whose `k`-th column is the effective uplink channel vector `h k`. -/
def uplinkChannelMatrix {ι : Type*} (h : Fin K → EuclideanSpace ℂ ι) : Matrix ι (Fin K) ℂ :=
  Matrix.of fun i k ↦ h k i
/-- Definitional unfolding of `uplinkChannelMatrix`. -/
theorem uplinkChannelMatrix_def {ι : Type*} (h : Fin K → EuclideanSpace ℂ ι) :
    uplinkChannelMatrix h = Matrix.of fun i k ↦ h k i := by rfl
/-- Entrywise evaluation of `uplinkChannelMatrix`. -/
@[simp] theorem uplinkChannelMatrix_apply {ι : Type*} (h : Fin K → EuclideanSpace ℂ ι) (i : ι)
    (k : Fin K) : uplinkChannelMatrix h i k = h k i := by rfl
/-- Outer-product sum expansion `U Uᴴ = ∑_k h_k h_kᴴ` of `uplinkChannelMatrix`. -/
theorem uplinkChannelMatrix_mul_conjTranspose {ι : Type*} (h : Fin K → EuclideanSpace ℂ ι) :
    uplinkChannelMatrix h * (uplinkChannelMatrix h)ᴴ = ∑ k : Fin K, outerProd (h k) := by
  ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, outerProd_apply]
/-- Regularized zero-forcing multicast precoder `(U Uᴴ + lam • I)⁻¹ ∑_{k ∈ K_g} h_k`. -/
noncomputable def zfPrecoder {ι : Type*} [Fintype ι] [DecidableEq ι] (groupOf : Fin K → Fin G)
    (h : Fin K → EuclideanSpace ℂ ι) (lam : ℝ) (g : Fin G) : EuclideanSpace ℂ ι :=
  (uplinkChannelMatrix h * (uplinkChannelMatrix h)ᴴ + (lam : ℂ) • 1)⁻¹.toEuclideanLin
    (∑ k ∈ groupMembers groupOf g, h k)
/-- Definitional unfolding of `zfPrecoder`. -/
theorem zfPrecoder_def {ι : Type*} [Fintype ι] [DecidableEq ι] (groupOf : Fin K → Fin G)
    (h : Fin K → EuclideanSpace ℂ ι) (lam : ℝ) (g : Fin G) : zfPrecoder groupOf h lam g =
      (uplinkChannelMatrix h * (uplinkChannelMatrix h)ᴴ + (lam : ℂ) • 1)⁻¹.toEuclideanLin
        (∑ k ∈ groupMembers groupOf g, h k) := by rfl
/-- Linearly independent effective uplink channels yield a positive definite Gram matrix `Uᴴ U`. -/
theorem uplinkChannelMatrix_gram_posDef_of_linearIndependent {ι : Type*} [Fintype ι]
    {h : Fin K → EuclideanSpace ℂ ι} (hlin : LinearIndependent ℂ h) :
    ((uplinkChannelMatrix h)ᴴ * uplinkChannelMatrix h).PosDef := by
  let U := uplinkChannelMatrix h; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.posSemidef_conjTranspose_mul_self U).1, fun x hx ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  exact Matrix.dotProduct_star_self_pos_iff.mpr fun h0 ↦
    hx (funext (Fintype.linearIndependent_iff.mp hlin x (by
      ext i; have hi := congrFun h0 i; dsimp [U] at hi
      simp only [Matrix.mulVec, dotProduct, uplinkChannelMatrix_apply] at hi
      simpa [mul_comm] using hi)))
private lemma reg_gram_posDef {n m : Type*} [Finite n] [Fintype m] [DecidableEq n]
    (M_mat : Matrix n m ℂ) {lam : ℝ} (hlam : 0 < lam) :
    (M_mat * M_matᴴ + (lam : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
  rw [show ((lam : ℂ) • (1 : Matrix n n ℂ)) = Matrix.diagonal fun _ ↦ (lam : ℂ) by
    ext i j; by_cases h : i = j <;> simp [h]]
  exact (Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hlam).posSemidef_add
    (Matrix.posSemidef_self_mul_conjTranspose M_mat)
/-- Matrix push-through identity `(U Uᴴ + lam • I)⁻¹ U = U (Uᴴ U + lam • I)⁻¹` for `0 < lam`. -/
theorem zf_push_through {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι (Fin K) ℂ) {lam : ℝ} (hlam : 0 < lam) :
    (U * Uᴴ + (lam : ℂ) • 1)⁻¹ * U = U * (Uᴴ * U + (lam : ℂ) • 1)⁻¹ := by
  let A : Matrix ι ι ℂ := U * Uᴴ + (lam : ℂ) • 1
  let B : Matrix (Fin K) (Fin K) ℂ := Uᴴ * U + (lam : ℂ) • 1
  let hU := reg_gram_posDef U hlam; have hA := (hU.posSemidef.posDef_iff_det_ne_zero.mp hU).isUnit
  have hB_pd : B.PosDef := by simpa [B] using reg_gram_posDef Uᴴ hlam
  have hB := (hB_pd.posSemidef.posDef_iff_det_ne_zero.mp hB_pd).isUnit
  have hcomm : A * U = U * B := by
    dsimp [A, B]; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  calc A⁻¹ * U = A⁻¹ * U * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one]
    _ = (A⁻¹ * A) * U * B⁻¹ := by simp only [Matrix.mul_assoc, hcomm]
    _ = U * B⁻¹ := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
private lemma continuousAt_gram_inv {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Q.PosDef) :
    ContinuousAt (fun lam : ℝ ↦ (Q + (lam : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹) 0 := by
  have hinv : ContinuousAt Inv.inv Q := continuousAt_matrix_inv Q (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hQ.posSemidef.posDef_iff_det_ne_zero.mp hQ))
  have hinv0 : ContinuousAt Inv.inv (Q + ((0 : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) := by
    simpa using hinv
  exact ContinuousAt.comp hinv0
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousAt
private noncomputable def zfLimitVec {ι : Type*} [Fintype ι]
    (groupOf : Fin K → Fin G) (h : Fin K → EuclideanSpace ℂ ι) (g : Fin G) : EuclideanSpace ℂ ι :=
  (uplinkChannelMatrix h * ((uplinkChannelMatrix h)ᴴ * uplinkChannelMatrix h)⁻¹).toEuclideanLin
    (WithLp.toLp 2 fun j ↦ if j ∈ groupMembers groupOf g then 1 else 0)
private lemma inner_zfLimitVec_eq_ite {ι : Type*} [Fintype ι]
    (groupOf : Fin K → Fin G) {h : Fin K → EuclideanSpace ℂ ι}
    (hQ : ((uplinkChannelMatrix h)ᴴ * uplinkChannelMatrix h).PosDef) (g : Fin G) (k : Fin K) :
    ⟪h k, zfLimitVec groupOf h g⟫_ℂ = if k ∈ groupMembers groupOf g then 1 else 0 := by
  classical
  let U := uplinkChannelMatrix h; let Q := Uᴴ * U
  let e_g : EuclideanSpace ℂ (Fin K) :=
    WithLp.toLp 2 fun j ↦ if j ∈ groupMembers groupOf g then 1 else 0
  have hUadj : ⟪h k, (U * Q⁻¹).toEuclideanLin e_g⟫_ℂ = ((Uᴴ * (U * Q⁻¹)).toEuclideanLin e_g) k := by
    rw [← toEuclideanLin_mul_hs Uᴴ, congrFun (toEuclideanLin_ofLp_hs Uᴴ _) k,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, uplinkChannelMatrix_apply,
      Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change ⟪h k, (U * Q⁻¹).toEuclideanLin e_g⟫_ℂ = _; rw [hUadj, ← Matrix.mul_assoc]
  change ((Q * Q⁻¹).toEuclideanLin e_g) k = _
  rw [Matrix.mul_nonsing_inv Q (hQ.posSemidef.posDef_iff_det_ne_zero.mp hQ).isUnit,
    toEuclideanLin_one_hs]
private lemma tendsto_zfPrecoder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (groupOf : Fin K → Fin G) {h : Fin K → EuclideanSpace ℂ ι}
    (hQ : ((uplinkChannelMatrix h)ᴴ * uplinkChannelMatrix h).PosDef) (g : Fin G) :
    Filter.Tendsto (fun lam : ℝ ↦ zfPrecoder groupOf h lam g) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (zfLimitVec groupOf h g)) := by
  let U := uplinkChannelMatrix h; let Q := Uᴴ * U
  let e_g : EuclideanSpace ℂ (Fin K) :=
    WithLp.toLp 2 fun j ↦ if j ∈ groupMembers groupOf g then 1 else 0
  have hUlin : ∀ x : EuclideanSpace ℂ (Fin K), U.toEuclideanLin x = ∑ j : Fin K, x j • h j :=
    fun x ↦ by ext i; rw [congrFun (toEuclideanLin_ofLp_hs U x) i, WithLp.ofLp_sum,
      Finset.sum_apply]; simp [U, Matrix.mulVec, dotProduct, mul_comm]
  have hw_cont : ContinuousAt (fun lam : ℝ ↦ (U * (Q + (lam : ℂ) • 1)⁻¹).toEuclideanLin e_g) 0 := by
    have hval : (fun lam : ℝ ↦ (U * (Q + (lam : ℂ) • 1)⁻¹).toEuclideanLin e_g) = fun lam : ℝ ↦
        ∑ j : Fin K, (∑ l : Fin K, (Q + (lam : ℂ) • 1)⁻¹ j l * e_g l) • h j := by
      funext lam; rw [← toEuclideanLin_mul_hs, hUlin]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • h j) ?_
      rw [congrFun (toEuclideanLin_ofLp_hs _ _) j]; simp [Matrix.mulVec, dotProduct]
    rw [hval]; exact continuousAt_finset_sum_hs Finset.univ fun j _ ↦
      (continuousAt_finset_sum_hs Finset.univ fun l _ ↦
        (((continuous_apply l).continuousAt.comp ((continuous_apply j).continuousAt.comp
          (continuousAt_gram_inv hQ))).mul continuousAt_const)).smul continuousAt_const
  have h0 : (U * (Q + ((0 : ℝ) : ℂ) • 1)⁻¹).toEuclideanLin e_g = zfLimitVec groupOf h g := by
    dsimp [zfLimitVec, U, Q, e_g]; simp
  refine (h0 ▸ hw_cont.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hUe : U.toEuclideanLin e_g = ∑ k' ∈ groupMembers groupOf g, h k' := by
    rw [hUlin]; simp [e_g, ← Finset.sum_filter, ← groupMembers_def]
  rw [zfPrecoder_def, ← hUe, toEuclideanLin_mul_hs, zf_push_through U hlam]
private lemma tendsto_inner_zfPrecoder_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (groupOf : Fin K → Fin G) {h : Fin K → EuclideanSpace ℂ ι}
    (hQ : ((uplinkChannelMatrix h)ᴴ * uplinkChannelMatrix h).PosDef) (g : Fin G) (k : Fin K) :
    Filter.Tendsto (fun lam : ℝ ↦ ⟪h k, zfPrecoder groupOf h lam g⟫_ℂ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if k ∈ groupMembers groupOf g then 1 else 0)) := by
  have hlim : Filter.Tendsto (fun lam : ℝ ↦ ⟪h k, zfPrecoder groupOf h lam g⟫_ℂ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪h k, zfLimitVec groupOf h g⟫_ℂ) :=
    Filter.Tendsto.inner tendsto_const_nhds (tendsto_zfPrecoder groupOf hQ g)
  exact inner_zfLimitVec_eq_ite groupOf hQ g k ▸ hlim
/-- Zero-forcing nullspace limit: `⟪h k, zfPrecoder groupOf h lam g⟫_ℂ → 0` for `k ∉ K_g`. -/
theorem tendsto_inner_zfPrecoder_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (groupOf : Fin K → Fin G) {h : Fin K → EuclideanSpace ℂ ι}
    (hQ : ((uplinkChannelMatrix h)ᴴ * uplinkChannelMatrix h).PosDef)
    {g : Fin G} {k : Fin K} (hk : k ∉ groupMembers groupOf g) :
    Filter.Tendsto (fun lam : ℝ ↦ ⟪h k, zfPrecoder groupOf h lam g⟫_ℂ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by simpa [hk] using tendsto_inner_zfPrecoder_ite groupOf hQ g k
/-- Zero-forcing in-group limit: `⟪h k, zfPrecoder groupOf h lam g⟫_ℂ → 1` for `k ∈ K_g`. -/
theorem tendsto_inner_zfPrecoder_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (groupOf : Fin K → Fin G) {h : Fin K → EuclideanSpace ℂ ι}
    (hQ : ((uplinkChannelMatrix h)ᴴ * uplinkChannelMatrix h).PosDef)
    {g : Fin G} {k : Fin K} (hk : k ∈ groupMembers groupOf g) :
    Filter.Tendsto (fun lam : ℝ ↦ ⟪h k, zfPrecoder groupOf h lam g⟫_ℂ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by simpa [hk] using tendsto_inner_zfPrecoder_ite groupOf hQ g k
/-- With unit UE weights and uniform BS multiplier `lam`, `optPrecoder` equals `zfPrecoder`. -/
theorem optPrecoder_uniform_eq_zfPrecoder (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (v : Fin K → EuclideanSpace ℂ (Fin N)) (lam : ℝ) (g : Fin G) :
    optPrecoder H groupOf v (fun _ ↦ 1) (fun _ ↦ lam) g =
      zfPrecoder groupOf (aggEffUplinkChannel H v) lam g := by
  rw [optPrecoder_def, zfPrecoder_def, precoderCovMatrix_def,
    uplinkChannelMatrix_mul_conjTranspose, sum_smul_conjTranspose_selectionMatrix_mul]
  have hblk : Matrix.blockDiagonal (fun _ : Fin B ↦ (lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      (lam : ℂ) • (1 : Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ) := by
    ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩; by_cases hb : b₁ = b₂ <;> by_cases hm : m₁ = m₂ <;>
      simp [Matrix.blockDiagonal_apply, Prod.ext_iff, hb, hm]
  rw [hblk]; simp
/-- Inter-group `normEffChannel` under uniform `optPrecoder` tends to `0` as `lam → 0⁺`. -/
theorem tendsto_normEffChannel_optPrecoder_zero (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (hlin : LinearIndependent ℂ (aggEffUplinkChannel H v)) {k k' : Fin K}
    (hkk' : groupOf k' ≠ groupOf k) : Filter.Tendsto (fun lam : ℝ ↦ normEffChannel H groupOf
      (splitPrecoder (optPrecoder H groupOf v (fun _ ↦ 1) (fun _ ↦ lam))) v k k')
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let h := aggEffUplinkChannel H v; let g' := groupOf k'
  have hQ := uplinkChannelMatrix_gram_posDef_of_linearIndependent hlin
  have hv_ne : ‖v k‖ ≠ 0 := fun hv0 ↦ hlin.ne_zero k (by
    rw [aggEffUplinkChannel_def, norm_eq_zero.mp hv0, map_zero])
  have hw0_ne : ‖zfLimitVec groupOf h g'‖ ≠ 0 := fun hn0 ↦ by
    have h1 := inner_zfLimitVec_eq_ite groupOf hQ g' k'
    rw [norm_eq_zero.mp hn0] at h1; simp [(mem_groupMembers groupOf g' k').mpr rfl] at h1
  have hnum := tendsto_inner_zfPrecoder_zero groupOf hQ
    (show k ∉ groupMembers groupOf g' by rw [mem_groupMembers]; exact hkk'.symm)
  have hden : Filter.Tendsto (fun lam : ℝ ↦ (‖v k‖ : ℂ) * (‖zfPrecoder groupOf h lam g'‖ : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((‖v k‖ : ℂ) * (‖zfLimitVec groupOf h g'‖ : ℂ))) :=
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_zfPrecoder groupOf hQ g').norm)
  have hquot := hnum.div hden
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv_ne) (Complex.ofReal_ne_zero.mpr hw0_ne))
  rw [zero_div] at hquot; refine hquot.congr fun lam ↦ ?_
  rw [Pi.div_apply, normEffChannel_def, aggPrecoder_splitPrecoder,
    optPrecoder_uniform_eq_zfPrecoder, effDownlinkChannel_def, aggPrecoder_splitPrecoder,
    optPrecoder_uniform_eq_zfPrecoder, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, ← aggEffUplinkChannel_def]
end ZeroForcing

private lemma inv_weighted_sum_min_unique {G : ℕ} {u p : Fin G → ℝ} {ρBs : ℝ} (hρ : 0 < ρBs)
    (hu : ∀ g : Fin G, 0 < u g) (hp : ∀ g : Fin G, 0 < p g) (hsum : ∑ g : Fin G, p g ≤ ρBs) :
    let pOpt : Fin G → ℝ := fun g ↦ ρBs * (u g / ∑ g' : Fin G, u g')
    (∑ g : Fin G, (u g) ^ 2 / pOpt g ≤ ∑ g : Fin G, (u g) ^ 2 / p g) ∧
      (∑ g : Fin G, (u g) ^ 2 / pOpt g = ∑ g : Fin G, (u g) ^ 2 / p g ↔ p = pOpt) := by
  let pOpt : Fin G → ℝ := fun g ↦ ρBs * (u g / ∑ g' : Fin G, u g')
  by_cases hG0 : G = 0
  · subst hG0; exact ⟨by simp, ⟨fun _ ↦ funext fun g ↦ g.elim0, fun _ ↦ by simp⟩⟩
  · let U := ∑ g : Fin G, u g; let s := U / ρBs
    have hU : 0 < U := Finset.sum_pos (fun g _ ↦ hu g) ⟨⟨0, Nat.pos_of_ne_zero hG0⟩, by simp⟩
    have hopt_val : ∑ g : Fin G, (u g) ^ 2 / pOpt g = U ^ 2 / ρBs := by
      have ht : ∀ g : Fin G, (u g) ^ 2 / pOpt g = u g * U / ρBs := fun g ↦ by
        dsimp [pOpt]; change (u g) ^ 2 / (ρBs * (u g / U)) = u g * U / ρBs
        field_simp [ne_of_gt (hu g), ne_of_gt hU, ne_of_gt hρ]
      simp only [ht, ← Finset.sum_div, ← Finset.sum_mul]; change U * U / ρBs = _; ring
    have hdiff : (∑ g : Fin G, (u g) ^ 2 / p g) - U ^ 2 / ρBs =
        (∑ g : Fin G, (u g - s * p g) ^ 2 / p g) + s ^ 2 * (ρBs - ∑ g : Fin G, p g) := by
      have ht : ∀ g, (u g - s * p g) ^ 2 / p g = (u g) ^ 2 / p g - 2 * s * u g + s ^ 2 * p g :=
        fun g ↦ by field_simp [ne_of_gt (hp g)]; ring
      simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ g, (u g) ^ 2 / p g) - U ^ 2 / ρBs = (∑ g, (u g) ^ 2 / p g) - 2 * s * U +
        s ^ 2 * (∑ g, p g) + s ^ 2 * (ρBs - ∑ g, p g); dsimp [s]; field_simp [ne_of_gt hρ]; ring
    have hnn1 : ∀ g, 0 ≤ (u g - s * p g) ^ 2 / p g := fun g ↦ div_nonneg (sq_nonneg _) (hp g).le
    have hsum_nn := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) ↦ hnn1 g
    have hnn2 : 0 ≤ s ^ 2 * (ρBs - ∑ g, p g) := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hsum)
    refine ⟨by rw [hopt_val]; linarith, ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
    rw [hopt_val] at heq; ext g
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ hnn1 g).mp
      (le_antisymm (by linarith) hsum_nn) g (Finset.mem_univ g)
    have hug := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hall0).resolve_right (ne_of_gt (hp g))))
    dsimp [pOpt, s] at hug ⊢; change p g = ρBs * (u g / U)
    field_simp [ne_of_gt hU, ne_of_gt hρ] at hug ⊢; linarith

section HighSnrPowerAllocation
variable {K G : ℕ} (groupOf : Fin K → Fin G)
/-- Group-level inverse effective channel norm `u_g = √(∑_{k ∈ K_g} σSq / c_k²)`. -/
noncomputable def groupInvChannelNorm (σSq : ℝ) (c : Fin K → ℝ) (g : Fin G) : ℝ :=
  Real.sqrt (∑ k ∈ groupMembers groupOf g, σSq / (c k) ^ 2)
/-- Definitional unfolding of `groupInvChannelNorm`. -/
theorem groupInvChannelNorm_def (σSq : ℝ) (c : Fin K → ℝ) (g : Fin G) :
    groupInvChannelNorm groupOf σSq c g =
      Real.sqrt (∑ k ∈ groupMembers groupOf g, σSq / (c k) ^ 2) := by rfl
/-- High-SNR sum-MSE power-allocation objective `∑_{k ∈ K} σSq / (p_{g_k} c_k²)`. -/
noncomputable def highSnrPowerObj (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) : ℝ :=
  ∑ k : Fin K, σSq / (p (groupOf k) * (c k) ^ 2)
/-- Definitional unfolding of `highSnrPowerObj`. -/
theorem highSnrPowerObj_def (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) :
    highSnrPowerObj groupOf σSq c p = ∑ k : Fin K, σSq / (p (groupOf k) * (c k) ^ 2) := by rfl
/-- Lagrangian of the high-SNR sum-MSE power-allocation problem with dual multiplier `κ`. -/
noncomputable def highSnrPowerLagrangian (σSq ρBs : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (κ : ℝ) :
    ℝ := highSnrPowerObj groupOf σSq c p + κ * ((∑ g : Fin G, p g) - ρBs)
/-- Definitional unfolding of `highSnrPowerLagrangian`. -/
theorem highSnrPowerLagrangian_def (σSq ρBs : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (κ : ℝ) :
    highSnrPowerLagrangian groupOf σSq ρBs c p κ =
      highSnrPowerObj groupOf σSq c p + κ * ((∑ g : Fin G, p g) - ρBs) := by rfl
/-- Optimal group power allocation `ρBs * (u_g / ∑_{g'} u_{g'})` for high-SNR sum-MSE. -/
noncomputable def optPowerSumMse (σSq ρBs : ℝ) (c : Fin K → ℝ) (g : Fin G) : ℝ :=
  ρBs * (groupInvChannelNorm groupOf σSq c g / ∑ g' : Fin G, groupInvChannelNorm groupOf σSq c g')
/-- Definitional unfolding of `optPowerSumMse`. -/
theorem optPowerSumMse_def (σSq ρBs : ℝ) (c : Fin K → ℝ) (g : Fin G) :
    optPowerSumMse groupOf σSq ρBs c g = ρBs *
      (groupInvChannelNorm groupOf σSq c g / ∑ g', groupInvChannelNorm groupOf σSq c g') := by rfl
/-- Optimal KKT dual multiplier `(∑_g u_g)² / ρBs²` for high-SNR sum-MSE power allocation. -/
noncomputable def optKappaSumMse (σSq ρBs : ℝ) (c : Fin K → ℝ) : ℝ :=
  (∑ g : Fin G, groupInvChannelNorm groupOf σSq c g) ^ 2 / ρBs ^ 2
/-- Definitional unfolding of `optKappaSumMse`. -/
theorem optKappaSumMse_def (σSq ρBs : ℝ) (c : Fin K → ℝ) : optKappaSumMse groupOf σSq ρBs c =
    (∑ g : Fin G, groupInvChannelNorm groupOf σSq c g) ^ 2 / ρBs ^ 2 := by rfl
/-- Positivity of `groupInvChannelNorm` when `0 < σSq`, `K_g` is nonempty, and all `c k ≠ 0`. -/
theorem groupInvChannelNorm_pos {σSq : ℝ} (hσ : 0 < σSq) {c : Fin K → ℝ}
    (hc : ∀ k : Fin K, c k ≠ 0) {g : Fin G} (hg : (groupMembers groupOf g).Nonempty) :
    0 < groupInvChannelNorm groupOf σSq c g := by
  rw [groupInvChannelNorm_def]
  exact Real.sqrt_pos.mpr (Finset.sum_pos (fun k _ ↦ div_pos hσ (sq_pos_of_ne_zero (hc k))) hg)
/-- Groupwise decomposition `highSnrPowerObj = ∑_g u_g² / p_g` for `0 ≤ σSq`. -/
theorem highSnrPowerObj_eq_sum_group {σSq : ℝ} (hσ : 0 ≤ σSq) (c : Fin K → ℝ) (p : Fin G → ℝ) :
    highSnrPowerObj groupOf σSq c p = ∑ g, (groupInvChannelNorm groupOf σSq c g) ^ 2 / p g := by
  rw [highSnrPowerObj_def, ← sum_groupMembers groupOf]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [groupInvChannelNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
    div_nonneg hσ (sq_nonneg _)), Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [(mem_groupMembers groupOf g k).mp hk, div_div, mul_comm (p g)]
/-- Partial derivative `-u_g² / p_g² + κ` of `highSnrPowerLagrangian` with respect to `p g`. -/
theorem hasDerivAt_highSnrPowerLagrangian {σSq : ℝ} (hσ : 0 ≤ σSq) (ρBs : ℝ) (c : Fin K → ℝ)
    (p : Fin G → ℝ) (κ : ℝ) (g : Fin G) (hp : p g ≠ 0) :
    HasDerivAt (fun x ↦ highSnrPowerLagrangian groupOf σSq ρBs c (Function.update p g x) κ)
      (-(groupInvChannelNorm groupOf σSq c g) ^ 2 / (p g) ^ 2 + κ) (p g) := by
  let s := Finset.univ.erase g; let uSq := (groupInvChannelNorm groupOf σSq c g) ^ 2
  let restObj := ∑ g' ∈ s, (groupInvChannelNorm groupOf σSq c g') ^ 2 / p g'
  let restPow := ∑ g' ∈ s, p g'
  have hd1 : HasDerivAt (fun x : ℝ ↦ uSq * x⁻¹ + restObj) (-uSq / (p g) ^ 2) (p g) := by
    simpa [div_eq_mul_inv, neg_mul] using ((hasDerivAt_inv hp).const_mul uSq).add_const restObj
  have hd2 : HasDerivAt (fun x : ℝ ↦ κ * (x + (restPow - ρBs))) κ (p g) := by
    simpa using ((hasDerivAt_id (p g)).add_const (restPow - ρBs)).const_mul κ
  refine (hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  have he1 : ∑ g' ∈ s, (groupInvChannelNorm groupOf σSq c g') ^ 2 / Function.update p g x g' =
      restObj := Finset.sum_congr rfl fun g' hg' ↦ by simp [Finset.ne_of_mem_erase hg']
  have he2 : ∑ g' ∈ s, Function.update p g x g' = restPow :=
    Finset.sum_congr rfl fun g' hg' ↦ by simp [Finset.ne_of_mem_erase hg']
  dsimp only [Pi.add_apply]; rw [highSnrPowerLagrangian_def,
    highSnrPowerObj_eq_sum_group groupOf hσ, ← Finset.add_sum_erase Finset.univ _ (by simp),
    ← Finset.add_sum_erase Finset.univ (Function.update p g x) (by simp),
    he1, he2, Function.update_self, div_eq_mul_inv]; dsimp [uSq]; ring
/-- Stationarity of `highSnrPowerLagrangian` in `p g > 0` for `κ > 0` holds iff `p g = u_g / √κ`. -/
theorem highSnrPowerLagrangian_stationarity_iff {σSq : ℝ} (hσ : 0 ≤ σSq) (ρBs : ℝ)
    (c : Fin K → ℝ) (p : Fin G → ℝ) {κ : ℝ} (hκ : 0 < κ) (g : Fin G) (hp : 0 < p g) :
    deriv (fun x ↦ highSnrPowerLagrangian groupOf σSq ρBs c (Function.update p g x) κ) (p g) = 0 ↔
      p g = groupInvChannelNorm groupOf σSq c g / Real.sqrt κ := by
  rw [(hasDerivAt_highSnrPowerLagrangian groupOf hσ ρBs c p κ g (ne_of_gt hp)).deriv]
  let u := groupInvChannelNorm groupOf σSq c g
  have hu_nn : 0 ≤ u := by dsimp [u]; rw [groupInvChannelNorm_def]; exact Real.sqrt_nonneg _
  have hsqrt : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  change -u ^ 2 / (p g) ^ 2 + κ = 0 ↔ p g = u / Real.sqrt κ; constructor
  · intro h; rw [neg_div] at h
    have h1 := (div_eq_iff (ne_of_gt (sq_pos_of_pos hp))).mp (by linarith : u ^ 2 / (p g) ^ 2 = κ)
    have hsq : u ^ 2 = (p g * Real.sqrt κ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ.le, h1, mul_comm]
    exact eq_div_of_mul_eq (ne_of_gt hsqrt) (by nlinarith [mul_pos hp hsqrt])
  · intro h; rw [((eq_div_iff (ne_of_gt hsqrt)).mp h).symm, mul_pow, Real.sq_sqrt hκ.le, neg_div,
      mul_div_cancel_left₀ κ (ne_of_gt (sq_pos_of_pos hp))]; ring
/-- Positivity, budget equality, and KKT stationarity of `(optPowerSumMse, optKappaSumMse)`. -/
theorem optKappaSumMse_sum_power_eq (hG_pos : 0 < G) {σSq ρBs : ℝ} (hσ : 0 < σSq)
    (hρ : 0 < ρBs) (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty)
    {c : Fin K → ℝ} (hc : ∀ k : Fin K, c k ≠ 0) :
    let pOpt := optPowerSumMse groupOf σSq ρBs c; let κOpt := optKappaSumMse groupOf σSq ρBs c
    (∀ g : Fin G, 0 < pOpt g) ∧ 0 < κOpt ∧ (∑ g : Fin G, pOpt g = ρBs) ∧ ∀ g : Fin G,
      deriv (fun x ↦ highSnrPowerLagrangian groupOf σSq ρBs c (Function.update pOpt g x) κOpt)
        (pOpt g) = 0 := by
  let u := groupInvChannelNorm groupOf σSq c
  have hu_pos : ∀ g : Fin G, 0 < u g := fun g ↦ groupInvChannelNorm_pos groupOf hσ hc (hG g)
  have hU_pos : 0 < ∑ g, u g := Finset.sum_pos (fun g _ ↦ hu_pos g) ⟨⟨0, hG_pos⟩, by simp⟩
  let pOpt := optPowerSumMse groupOf σSq ρBs c; let κOpt := optKappaSumMse groupOf σSq ρBs c
  have hp_pos : ∀ g, 0 < pOpt g := fun g ↦ by
    dsimp [pOpt]; rw [optPowerSumMse_def]; exact mul_pos hρ (div_pos (hu_pos g) hU_pos)
  have hκ_pos : 0 < κOpt := by
    dsimp [κOpt]; rw [optKappaSumMse_def]; exact div_pos (sq_pos_of_pos hU_pos) (sq_pos_of_pos hρ)
  refine ⟨hp_pos, hκ_pos, ?_, fun g ↦ ?_⟩
  · simp only [optPowerSumMse_def, ← Finset.mul_sum, ← Finset.sum_div]
    change ρBs * ((∑ g, u g) / ∑ g', u g') = ρBs; rw [div_self (ne_of_gt hU_pos), mul_one]
  · rw [highSnrPowerLagrangian_stationarity_iff groupOf hσ.le ρBs c pOpt hκ_pos g (hp_pos g)]
    have hsqrt : Real.sqrt κOpt = (∑ g' : Fin G, u g') / ρBs := by
      dsimp [κOpt]; rw [optKappaSumMse_def, ← div_pow, Real.sqrt_sq (div_pos hU_pos hρ).le]
    rw [show pOpt g = optPowerSumMse groupOf σSq ρBs c g from rfl, optPowerSumMse_def, hsqrt]
    change ρBs * (u g / ∑ g' : Fin G, u g') = u g / ((∑ g' : Fin G, u g') / ρBs)
    field_simp [ne_of_gt hU_pos, ne_of_gt hρ]
/-- Unique global optimality of `optPowerSumMse` for `highSnrPowerObj` under `∑_g p_g ≤ ρBs`. -/
theorem optPowerSumMse_isUniqueGlobalMin {σSq ρBs : ℝ} (hσ : 0 < σSq) (hρ : 0 < ρBs)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {c : Fin K → ℝ} (hc : ∀ k, c k ≠ 0)
    {p : Fin G → ℝ} (hp : ∀ g : Fin G, 0 < p g) (hsum : ∑ g : Fin G, p g ≤ ρBs) :
    highSnrPowerObj groupOf σSq c (optPowerSumMse groupOf σSq ρBs c) ≤
        highSnrPowerObj groupOf σSq c p ∧
      (highSnrPowerObj groupOf σSq c (optPowerSumMse groupOf σSq ρBs c) =
        highSnrPowerObj groupOf σSq c p ↔ p = optPowerSumMse groupOf σSq ρBs c) := by
  rw [highSnrPowerObj_eq_sum_group groupOf hσ.le c (optPowerSumMse groupOf σSq ρBs c),
    highSnrPowerObj_eq_sum_group groupOf hσ.le c p]
  exact inv_weighted_sum_min_unique hρ
    (fun g ↦ groupInvChannelNorm_pos groupOf hσ hc (hG g)) hp hsum
/-- Worst-case inverse channel quantity `max_{k ∈ K_g} (√σSq / |c_k|)` in group `g`. -/
noncomputable def groupWorstInvChannel (σSq : ℝ) (c : Fin K → ℝ) (g : Fin G) : ℝ :=
  if h : (groupMembers groupOf g).Nonempty then
    (groupMembers groupOf g).sup' h (fun k ↦ Real.sqrt σSq / |c k|) else 0
/-- Definitional unfolding of `groupWorstInvChannel`. -/
theorem groupWorstInvChannel_def (σSq : ℝ) (c : Fin K → ℝ) (g : Fin G) :
    groupWorstInvChannel groupOf σSq c g = if h : (groupMembers groupOf g).Nonempty then
      (groupMembers groupOf g).sup' h (fun k ↦ Real.sqrt σSq / |c k|) else 0 := by rfl
/-- Evaluation of `groupWorstInvChannel` on a nonempty multicast group. -/
theorem groupWorstInvChannel_of_nonempty (σSq : ℝ) (c : Fin K → ℝ) (g : Fin G)
    (hg : (groupMembers groupOf g).Nonempty) : groupWorstInvChannel groupOf σSq c g =
      (groupMembers groupOf g).sup' hg (fun k ↦ Real.sqrt σSq / |c k|) := by
  simp [groupWorstInvChannel_def, hg]
/-- High-SNR sum-group-MSE power-allocation objective `∑_g max_{k ∈ K_g} (σSq / (p_g c_k²))`. -/
noncomputable def highSnrGroupPowerObj (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) : ℝ :=
  ∑ g : Fin G, if h : (groupMembers groupOf g).Nonempty then
    (groupMembers groupOf g).sup' h (fun k ↦ σSq / (p g * (c k) ^ 2)) else 0
/-- Definitional unfolding of `highSnrGroupPowerObj`. -/
theorem highSnrGroupPowerObj_def (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) :
    highSnrGroupPowerObj groupOf σSq c p = ∑ g, if h : (groupMembers groupOf g).Nonempty then
      (groupMembers groupOf g).sup' h (fun k ↦ σSq / (p g * (c k) ^ 2)) else 0 := by rfl
/-- Optimal group power allocation for high-SNR sum-group-MSE minimization. -/
noncomputable def optPowerSumGroupMse (σSq ρBs : ℝ) (c : Fin K → ℝ) (g : Fin G) : ℝ :=
  ρBs * (groupWorstInvChannel groupOf σSq c g / ∑ g', groupWorstInvChannel groupOf σSq c g')
/-- Definitional unfolding of `optPowerSumGroupMse`. -/
theorem optPowerSumGroupMse_def (σSq ρBs : ℝ) (c : Fin K → ℝ) (g : Fin G) :
    optPowerSumGroupMse groupOf σSq ρBs c g = ρBs *
      (groupWorstInvChannel groupOf σSq c g / ∑ g', groupWorstInvChannel groupOf σSq c g') := by rfl
private lemma groupWorstInvChannel_pos {σSq : ℝ} (hσ : 0 < σSq) {c : Fin K → ℝ}
    (hc : ∀ k : Fin K, c k ≠ 0) {g : Fin G} (hg : (groupMembers groupOf g).Nonempty) :
    0 < groupWorstInvChannel groupOf σSq c g := by
  obtain ⟨k₀, hk₀⟩ := hg; rw [groupWorstInvChannel_of_nonempty groupOf σSq c g ⟨k₀, hk₀⟩]
  exact lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr hσ) (abs_pos.mpr (hc k₀)))
    (Finset.le_sup' (f := fun k ↦ Real.sqrt σSq / |c k|) hk₀)
/-- Groupwise representation `highSnrGroupPowerObj = ∑_g (groupWorstInvChannel g)² / p_g`. -/
theorem highSnrGroupPowerObj_eq_sum_group {σSq : ℝ} (hσ : 0 ≤ σSq) (c : Fin K → ℝ)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {p : Fin G → ℝ} (hp : ∀ g, 0 < p g) :
    highSnrGroupPowerObj groupOf σSq c p =
      ∑ g, (groupWorstInvChannel groupOf σSq c g) ^ 2 / p g := by
  rw [highSnrGroupPowerObj_def]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [hG g, ↓reduceDIte, groupWorstInvChannel_of_nonempty groupOf σSq c g (hG g)]
  let f : Fin K → ℝ := fun k ↦ Real.sqrt σSq / |c k|
  have hf_sq : ∀ k : Fin K, (f k) ^ 2 / p g = σSq / (p g * (c k) ^ 2) := fun k ↦ by
    dsimp [f]; rw [div_pow, Real.sq_sqrt hσ, sq_abs, div_div, mul_comm (p g)]
  refine le_antisymm (Finset.sup'_le (hG g) _ fun k hk ↦ by
    rw [← hf_sq k]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Finset.le_sup' f hk) 2) (hp g).le) ?_
  obtain ⟨k₀, hk₀, heq⟩ := Finset.exists_mem_eq_sup' (hG g) f
  rw [heq, hf_sq k₀]; exact Finset.le_sup' (f := fun k ↦ σSq / (p g * (c k) ^ 2)) hk₀
/-- Unique global optimality of `optPowerSumGroupMse` for `highSnrGroupPowerObj`. -/
theorem optPowerSumGroupMse_isUniqueGlobalMin {σSq ρBs : ℝ} (hσ : 0 < σSq) (hρ : 0 < ρBs)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {c : Fin K → ℝ} (hc : ∀ k, c k ≠ 0)
    {p : Fin G → ℝ} (hp : ∀ g : Fin G, 0 < p g) (hsum : ∑ g : Fin G, p g ≤ ρBs) :
    highSnrGroupPowerObj groupOf σSq c (optPowerSumGroupMse groupOf σSq ρBs c) ≤
        highSnrGroupPowerObj groupOf σSq c p ∧
      (highSnrGroupPowerObj groupOf σSq c (optPowerSumGroupMse groupOf σSq ρBs c) =
        highSnrGroupPowerObj groupOf σSq c p ↔ p = optPowerSumGroupMse groupOf σSq ρBs c) := by
  have hw_pos g := groupWorstInvChannel_pos groupOf hσ hc (hG g)
  have hpOpt_pos : ∀ g, 0 < optPowerSumGroupMse groupOf σSq ρBs c g := fun g ↦ by
    rw [optPowerSumGroupMse_def]; exact mul_pos hρ (div_pos (hw_pos g)
      (Finset.sum_pos (fun g' _ ↦ hw_pos g') ⟨g, Finset.mem_univ g⟩))
  rw [highSnrGroupPowerObj_eq_sum_group groupOf hσ.le c hG hpOpt_pos,
    highSnrGroupPowerObj_eq_sum_group groupOf hσ.le c hG hp]
  exact inv_weighted_sum_min_unique hρ hw_pos hp hsum
end HighSnrPowerAllocation
private lemma tendsto_const_div_logb_add_atTop (M B : ℝ) :
    Filter.Tendsto (fun ρ : ℝ ↦ M / (Real.logb 2 ρ + B)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).atTop_add tendsto_const_nhds)
private lemma tendsto_proportional_rate_diff {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Filter.Tendsto (fun ρ : ℝ ↦ |Real.logb 2 (ρ * a₁) - Real.logb 2 (ρ * a₂)| /
      Real.logb 2 (ρ * a₁)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun ρ : ℝ ↦ |Real.logb 2 (1 + ρ * a₁) - Real.logb 2 (1 + ρ * a₂)| /
      Real.logb 2 (1 + ρ * a₁)) Filter.atTop (nhds 0) := by
  have hb2 : (1 : ℝ) < 2 := by norm_num
  have hlog2_two : Real.logb 2 2 = 1 := Real.logb_self_eq_one hb2
  let B₁ := Real.logb 2 a₁; let C := |Real.logb 2 (a₁ / a₂)|
  have hL_atTop : Filter.Tendsto (fun ρ : ℝ ↦ Real.logb 2 ρ + B₁) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop hb2).atTop_add tendsto_const_nhds
  refine ⟨(tendsto_const_div_logb_add_atTop C B₁).congr' ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_logb_add_atTop (C + 1) B₁) ?_ ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [← Real.logb_div (ne_of_gt (mul_pos hρ ha₁)) (ne_of_gt (mul_pos hρ ha₂)),
      mul_div_mul_left a₁ a₂ (ne_of_gt hρ), Real.logb_mul (ne_of_gt hρ) (ne_of_gt ha₁)]
  · filter_upwards [Filter.eventually_gt_atTop (1 / a₁)] with ρ hρ
    exact div_nonneg (abs_nonneg _) (Real.logb_pos hb2 (by linarith [(div_lt_iff₀ ha₁).mp hρ])).le
  · filter_upwards [Filter.eventually_gt_atTop (max (1 / a₁) (1 / a₂)),
      hL_atTop.eventually_gt_atTop 0] with ρ hρ hL_pos
    have hρ_pos := lt_trans (div_pos zero_lt_one ha₁) (lt_of_le_of_lt (le_max_left _ _) hρ)
    have hbnd : ∀ {a : ℝ}, 0 < a → 1 ≤ ρ * a → Real.logb 2 (ρ * a) ≤ Real.logb 2 (1 + ρ * a) ∧
        Real.logb 2 (1 + ρ * a) ≤ Real.logb 2 (ρ * a) + 1 := fun {a} ha h1a ↦
      ⟨Real.logb_le_logb_of_le hb2 (mul_pos hρ_pos ha) (by linarith), by
        linarith [Real.logb_le_logb_of_le hb2 (by linarith : 0 < 1 + ρ * a)
          (by linarith : 1 + ρ * a ≤ 2 * (ρ * a)),
          Real.logb_mul (b := 2) two_ne_zero (ne_of_gt (mul_pos hρ_pos ha))]⟩
    obtain ⟨h1_lo, h1_hi⟩ := hbnd ha₁ ((div_le_iff₀ ha₁).mp ((le_max_left _ _).trans hρ.le))
    obtain ⟨h2_lo, h2_hi⟩ := hbnd ha₂ ((div_le_iff₀ ha₂).mp ((le_max_right _ _).trans hρ.le))
    have hdiff0 : Real.logb 2 (ρ * a₁) - Real.logb 2 (ρ * a₂) = Real.logb 2 (a₁ / a₂) := by
      rw [← Real.logb_div (ne_of_gt (mul_pos hρ_pos ha₁)) (ne_of_gt (mul_pos hρ_pos ha₂)),
        mul_div_mul_left a₁ a₂ (ne_of_gt hρ_pos)]
    have hnum : |Real.logb 2 (1 + ρ * a₁) - Real.logb 2 (1 + ρ * a₂)| ≤ C + 1 :=
      abs_le.mpr ⟨by dsimp [C]; linarith [neg_le_abs (Real.logb 2 (a₁ / a₂))],
        by dsimp [C]; linarith [le_abs_self (Real.logb 2 (a₁ / a₂))]⟩
    have hL_eq := Real.logb_mul (b := 2) (ne_of_gt hρ_pos) (ne_of_gt ha₁)
    exact (div_le_div_of_nonneg_right hnum (lt_of_lt_of_le (hL_eq ▸ hL_pos) h1_lo).le).trans
      (div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) zero_le_one) hL_pos (hL_eq ▸ h1_lo))
/-- Repaired single-group (`G = 1`) rate sandwich under equal-MSE fairness and MMSE combiners. -/
theorem singleGroup_rate_sandwiched {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (hG1 : G = 1) (hK : (Finset.univ : Finset (Fin K)).Nonempty)
    {σSq ρBs : ℝ} (hσ : 0 < σSq) (w_s w_sg : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v_s v_sg : Fin K → EuclideanSpace ℂ (Fin N)) (hw_s : perBsPowerFeasible ρBs w_s)
    (hw_sg : perBsPowerFeasible ρBs w_sg) (hmin_s : ∀ w v, perBsPowerFeasible ρBs w →
      weightedSumMse H groupOf σSq (fun _ ↦ 1) w_s v_s ≤
        weightedSumMse H groupOf σSq (fun _ ↦ 1) w v)
    (hmin_sg : ∀ w v, perBsPowerFeasible ρBs w →
      sumGroupMse H groupOf σSq w_sg v_sg ≤ sumGroupMse H groupOf σSq w v)
    (hfair : ∀ k₁ k₂ : Fin K, mse H groupOf σSq w_sg v_sg k₁ = mse H groupOf σSq w_sg v_sg k₂)
    (hv_s : v_s = mmseCombiner H groupOf σSq w_s)
    (hv_sg : v_sg = mmseCombiner H groupOf σSq w_sg) (k : Fin K) :
    Finset.univ.inf' hK (fun k' ↦ Real.logb 2 (1 + sinr H groupOf σSq w_s v_s k')) ≤
        Real.logb 2 (1 + sinr H groupOf σSq w_sg v_sg k) ∧
      Real.logb 2 (1 + sinr H groupOf σSq w_sg v_sg k) ≤
        Finset.univ.sup' hK (fun k' ↦ Real.logb 2 (1 + sinr H groupOf σSq w_s v_s k')) := by
  subst hG1 hv_s hv_sg; let vM := mmseCombiner H groupOf σSq
  have hmem_univ : groupMembers groupOf (0 : Fin 1) = Finset.univ := by
    ext j; simp [Fin.eq_zero (groupOf j)]
  have hG_ne : ∀ g : Fin 1, (groupMembers groupOf g).Nonempty := fun g ↦
    (Fin.eq_zero g).symm ▸ hmem_univ.symm ▸ hK
  have hsinr_pos : ∀ w v (j : Fin K), 0 < 1 + sinr H groupOf σSq w v j := fun w v j ↦ by
    rw [sinr_def]; linarith [div_nonneg (sq_nonneg ‖⟪v j, effDownlinkChannel H w j (groupOf j)⟫_ℂ‖)
      (add_nonneg (Finset.sum_nonneg (s := Finset.univ.erase (groupOf j)) fun g _ ↦
        sq_nonneg ‖⟪v j, effDownlinkChannel H w j g⟫_ℂ‖) (mul_nonneg hσ.le (sq_nonneg ‖v j‖)))]
  have hrate_le : ∀ {w₁ w₂} {j₁ j₂ : Fin K}, mse H groupOf σSq w₁ (vM w₁) j₁ ≤
      mse H groupOf σSq w₂ (vM w₂) j₂ → Real.logb 2 (1 + sinr H groupOf σSq w₂ (vM w₂) j₂) ≤
        Real.logb 2 (1 + sinr H groupOf σSq w₁ (vM w₁) j₁) := fun {w₁ w₂ j₁ j₂} hle ↦ by
    rw [mse_mmseCombiner_eq_inv_one_add_sinr H groupOf hσ w₁ j₁,
      mse_mmseCombiner_eq_inv_one_add_sinr H groupOf hσ w₂ j₂] at hle
    exact Real.logb_le_logb_of_le (by norm_num) (hsinr_pos w₂ _ j₂)
      ((one_div_le_one_div (hsinr_pos w₁ _ j₁) (hsinr_pos w₂ _ j₂)).mp hle)
  have hsg_eval : ∀ w v, sumGroupMse H groupOf σSq w v =
      Finset.univ.sup' hK (mse H groupOf σSq w v) := fun w v ↦ by
    rw [sumGroupMse_of_nonempty H groupOf σSq w v hG_ne, Fin.sum_univ_one]; simp only [hmem_univ]
  have hsg_opt : sumGroupMse H groupOf σSq w_sg (vM w_sg) = mse H groupOf σSq w_sg (vM w_sg) k := by
    rw [hsg_eval]; exact le_antisymm (Finset.sup'_le hK _ fun j _ ↦ (hfair j k).le)
      (Finset.le_sup' (f := mse H groupOf σSq w_sg (vM w_sg)) (Finset.mem_univ k))
  obtain ⟨k_max, _, hk_max⟩ := Finset.exists_mem_eq_sup' hK (mse H groupOf σSq w_s (vM w_s))
  have hmse_upper : mse H groupOf σSq w_sg (vM w_sg) k ≤ mse H groupOf σSq w_s (vM w_s) k_max := by
    have h1 := hmin_sg w_s (vM w_s) hw_s; rwa [hsg_opt, hsg_eval, hk_max] at h1
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_mem_eq_inf' hK (mse H groupOf σSq w_s (vM w_s))
  have hmse_lower : mse H groupOf σSq w_s (vM w_s) k_min ≤ mse H groupOf σSq w_sg (vM w_sg) k := by
    have hsum_le := hmin_s w_sg (vM w_sg) hw_sg
    rw [weightedSumMse_def, weightedSumMse_def] at hsum_le; simp only [one_mul] at hsum_le
    have hlow : ∑ _j : Fin K, mse H groupOf σSq w_s (vM w_s) k_min ≤
        ∑ j : Fin K, mse H groupOf σSq w_s (vM w_s) j := Finset.sum_le_sum fun j _ ↦ hk_min ▸
      Finset.inf'_le (f := mse H groupOf σSq w_s (vM w_s)) (Finset.mem_univ j)
    have hhigh : ∑ j : Fin K, mse H groupOf σSq w_sg (vM w_sg) j =
        ∑ _j : Fin K, mse H groupOf σSq w_sg (vM w_sg) k := Finset.sum_congr rfl fun j _ ↦ hfair j k
    exact le_of_mul_le_mul_left (a := (K : ℝ))
      (by simpa [Finset.sum_const, nsmul_eq_mul] using hlow.trans (hsum_le.trans_eq hhigh))
      (Nat.cast_pos.mpr (by simpa using hK.card_pos))
  let fR : Fin K → ℝ := fun k' ↦ Real.logb 2 (1 + sinr H groupOf σSq w_s (vM w_s) k')
  exact ⟨(Finset.inf'_le (f := fR) (Finset.mem_univ k_max)).trans (hrate_le hmse_upper),
    (hrate_le hmse_lower).trans (Finset.le_sup' (f := fR) (Finset.mem_univ k_min))⟩

section PropositionOne
variable {K G : ℕ} (groupOf : Fin K → Fin G)
/-- Interference-free high-SNR signal-to-noise ratio `p_{g_k} c_k² / σSq` of UE `k`. -/
noncomputable def highSnrSnr (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (k : Fin K) : ℝ :=
  p (groupOf k) * (c k) ^ 2 / σSq
/-- Definitional unfolding of `highSnrSnr`. -/
theorem highSnrSnr_def (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (k : Fin K) :
    highSnrSnr groupOf σSq c p k = p (groupOf k) * (c k) ^ 2 / σSq := by rfl
/-- High-SNR asymptotic rate `log₂(p_{g_k} c_k² / σSq)` of UE `k`. -/
noncomputable def highSnrRate (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (highSnrSnr groupOf σSq c p k)
/-- Definitional unfolding of `highSnrRate`. -/
theorem highSnrRate_def (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (k : Fin K) :
    highSnrRate groupOf σSq c p k = Real.logb 2 (highSnrSnr groupOf σSq c p k) := by rfl
/-- Exact interference-free Shannon rate `log₂(1 + p_{g_k} c_k² / σSq)` of UE `k`. -/
noncomputable def exactHighSnrRate (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + highSnrSnr groupOf σSq c p k)
/-- Definitional unfolding of `exactHighSnrRate`. -/
theorem exactHighSnrRate_def (σSq : ℝ) (c : Fin K → ℝ) (p : Fin G → ℝ) (k : Fin K) :
    exactHighSnrRate groupOf σSq c p k = Real.logb 2 (1 + highSnrSnr groupOf σSq c p k) := by rfl
private lemma highSnrRate_optPowerSumMse_eq_add {σSq ρBs : ℝ} (hσ : 0 < σSq) (hρ : 0 < ρBs)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {c : Fin K → ℝ} (hc : ∀ j, c j ≠ 0)
    (k : Fin K) : highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρBs c) k = Real.logb 2 ρBs +
      Real.logb 2 ((groupInvChannelNorm groupOf σSq c (groupOf k) * (c k) ^ 2) /
        (σSq * ∑ g' : Fin G, groupInvChannelNorm groupOf σSq c g')) := by
  let u := groupInvChannelNorm groupOf σSq c; let U := ∑ g' : Fin G, u g'
  have hu_pos : ∀ g : Fin G, 0 < u g := fun g ↦ groupInvChannelNorm_pos groupOf hσ hc (hG g)
  have hU_pos : 0 < U := Finset.sum_pos (fun g _ ↦ hu_pos g) ⟨groupOf k, Finset.mem_univ _⟩
  have hfac_pos := div_pos (mul_pos (hu_pos (groupOf k)) (sq_pos_of_ne_zero (hc k)))
    (mul_pos hσ hU_pos)
  have hsnr : highSnrSnr groupOf σSq c (optPowerSumMse groupOf σSq ρBs c) k =
      ρBs * ((u (groupOf k) * (c k) ^ 2) / (σSq * U)) := by
    rw [highSnrSnr_def, optPowerSumMse_def]
    change (ρBs * (u (groupOf k) / U)) * (c k) ^ 2 / σSq = _
    field_simp [ne_of_gt hσ, ne_of_gt hU_pos]
  rw [highSnrRate_def, hsnr, Real.logb_mul (ne_of_gt hρ) (ne_of_gt hfac_pos)]
/-- Under `optPowerSumMse`, `|highSnrRate k - highSnrRate k'|` is independent of `ρBs`. -/
theorem highSnr_rate_diff_const {σSq ρBs : ℝ} (hσ : 0 < σSq) (hρ : 0 < ρBs)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {c : Fin K → ℝ} (hc : ∀ j, c j ≠ 0)
    (k k' : Fin K) : |highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρBs c) k -
        highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρBs c) k'| =
      |Real.logb 2 ((groupInvChannelNorm groupOf σSq c (groupOf k) * (c k) ^ 2) /
        (groupInvChannelNorm groupOf σSq c (groupOf k') * (c k') ^ 2))| := by
  let u := groupInvChannelNorm groupOf σSq c; let U := ∑ g' : Fin G, u g'
  have hu_pos : ∀ g : Fin G, 0 < u g := fun g ↦ groupInvChannelNorm_pos groupOf hσ hc (hG g)
  have hd := mul_pos hσ (Finset.sum_pos (fun g _ ↦ hu_pos g) ⟨groupOf k, Finset.mem_univ _⟩)
  have hak := div_pos (mul_pos (hu_pos (groupOf k)) (sq_pos_of_ne_zero (hc k))) hd
  have hak' := div_pos (mul_pos (hu_pos (groupOf k')) (sq_pos_of_ne_zero (hc k'))) hd
  rw [highSnrRate_optPowerSumMse_eq_add groupOf hσ hρ hG hc k,
    highSnrRate_optPowerSumMse_eq_add groupOf hσ hρ hG hc k', add_sub_add_left_eq_sub,
    ← Real.logb_div (ne_of_gt hak) (ne_of_gt hak'), div_div_div_cancel_right₀ (ne_of_gt hd)]
/-- Sandwiched within-group rates have vanishing normalized difference as `ρBs → ∞`. -/
theorem tendsto_normalized_rate_diff_of_sandwiched {σSq : ℝ} (hσ : 0 < σSq)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {c : Fin K → ℝ} (hc : ∀ k', c k' ≠ 0)
    (k : Fin K) (R_sg : ℝ → ℝ) (hsand : ∀ᶠ ρBs in Filter.atTop,
      (groupMembers groupOf (groupOf k)).inf' (hG (groupOf k))
          (highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρBs c)) ≤ R_sg ρBs ∧
        R_sg ρBs ≤ (groupMembers groupOf (groupOf k)).sup' (hG (groupOf k))
          (highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρBs c))) :
    Filter.Tendsto (fun ρ : ℝ ↦ |highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρ c) k -
      R_sg ρ| / highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρ c) k)
      Filter.atTop (nhds 0) := by
  let u := groupInvChannelNorm groupOf σSq c; let U := ∑ g' : Fin G, u g'
  let B : Fin K → ℝ := fun j ↦ Real.logb 2 ((u (groupOf j) * (c j) ^ 2) / (σSq * U))
  let R_s : ℝ → Fin K → ℝ := fun ρ ↦ highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρ c)
  let Kg := groupMembers groupOf (groupOf k); let M := Kg.sup' (hG _) B - Kg.inf' (hG _) B
  have hk_mem : k ∈ Kg := (mem_groupMembers groupOf (groupOf k) k).mpr rfl
  have hlog_atTop : Filter.Tendsto (fun ρ : ℝ ↦ Real.logb 2 ρ + B k) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).atTop_add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_logb_add_atTop M (B k)) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hlog_atTop.eventually_gt_atTop 0] with ρ hρ hd
    rw [highSnrRate_optPowerSumMse_eq_add groupOf hσ hρ hG hc k]
    exact div_nonneg (abs_nonneg _) hd.le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hlog_atTop.eventually_gt_atTop 0, hsand] with ρ hρ hden ⟨hlo, hhi⟩
    have hRk_eq : ∀ j, R_s ρ j = Real.logb 2 ρ + B j :=
      fun j ↦ highSnrRate_optPowerSumMse_eq_add groupOf hσ hρ hG hc j
    have hsup_le : Kg.sup' (hG _) (R_s ρ) ≤ Real.logb 2 ρ + Kg.sup' (hG _) B :=
      Finset.sup'_le _ _ fun j hj ↦ by rw [hRk_eq j]; linarith [Finset.le_sup' B hj]
    have hinf_ge : Real.logb 2 ρ + Kg.inf' (hG _) B ≤ Kg.inf' (hG _) (R_s ρ) :=
      Finset.le_inf' _ _ fun j hj ↦ by rw [hRk_eq j]; linarith [Finset.inf'_le B hj]
    have habs : |R_s ρ k - R_sg ρ| ≤ M := abs_le.mpr
      ⟨by dsimp [M]; linarith [Finset.inf'_le (f := R_s ρ) hk_mem],
       by dsimp [M]; linarith [Finset.le_sup' (f := R_s ρ) hk_mem]⟩
    exact (div_le_div_of_nonneg_right habs ((hRk_eq k).symm ▸ hden).le).trans_eq
      (congrArg (M / ·) (hRk_eq k))
private lemma tendsto_rate_diff_of_group_weights {σSq : ℝ} (hσ : 0 < σSq)
    {c : Fin K → ℝ} (hc : ∀ j : Fin K, c j ≠ 0) {v₁ v₂ : Fin G → ℝ}
    (hv₁ : ∀ g : Fin G, 0 < v₁ g) (hv₂ : ∀ g : Fin G, 0 < v₂ g) {P₁ P₂ : ℝ → Fin G → ℝ}
    (hP₁ : ∀ ρ g, P₁ ρ g = ρ * (v₁ g / ∑ g' : Fin G, v₁ g'))
    (hP₂ : ∀ ρ g, P₂ ρ g = ρ * (v₂ g / ∑ g' : Fin G, v₂ g')) (k : Fin K) :
    Filter.Tendsto (fun ρ : ℝ ↦ |highSnrRate groupOf σSq c (P₁ ρ) k -
      highSnrRate groupOf σSq c (P₂ ρ) k| / highSnrRate groupOf σSq c (P₁ ρ) k)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun ρ : ℝ ↦ |exactHighSnrRate groupOf σSq c (P₁ ρ) k -
      exactHighSnrRate groupOf σSq c (P₂ ρ) k| / exactHighSnrRate groupOf σSq c (P₁ ρ) k)
      Filter.atTop (nhds 0) := by
  have hV₁ := Finset.sum_pos (fun g _ ↦ hv₁ g) ⟨groupOf k, Finset.mem_univ _⟩
  have hV₂ := Finset.sum_pos (fun g _ ↦ hv₂ g) ⟨groupOf k, Finset.mem_univ _⟩
  obtain ⟨h1, h2⟩ := tendsto_proportional_rate_diff
    (div_pos (mul_pos (div_pos (hv₁ (groupOf k)) hV₁) (sq_pos_of_ne_zero (hc k))) hσ)
    (div_pos (mul_pos (div_pos (hv₂ (groupOf k)) hV₂) (sq_pos_of_ne_zero (hc k))) hσ)
  exact ⟨h1.congr fun ρ ↦ by simp only [highSnrRate_def, highSnrSnr_def, hP₁, hP₂]; ring_nf,
    h2.congr fun ρ ↦ by simp only [exactHighSnrRate_def, highSnrSnr_def, hP₁, hP₂]; ring_nf⟩
/-- High-SNR asymptotic rate equivalence (`G ≥ 1`) for `highSnrRate` and `exactHighSnrRate`. -/
theorem prop1_tendsto_normalized_rate_diff {σSq : ℝ} (hσ : 0 < σSq)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {c : Fin K → ℝ} (hc : ∀ j, c j ≠ 0)
    (k : Fin K) :
    Filter.Tendsto (fun ρ : ℝ ↦ |highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρ c) k -
      highSnrRate groupOf σSq c (optPowerSumGroupMse groupOf σSq ρ c) k| /
      highSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρ c) k) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun ρ : ℝ ↦ |exactHighSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρ c) k -
      exactHighSnrRate groupOf σSq c (optPowerSumGroupMse groupOf σSq ρ c) k| /
      exactHighSnrRate groupOf σSq c (optPowerSumMse groupOf σSq ρ c) k) Filter.atTop (nhds 0) :=
  tendsto_rate_diff_of_group_weights groupOf hσ hc
    (fun g ↦ groupInvChannelNorm_pos groupOf hσ hc (hG g))
    (fun g ↦ groupWorstInvChannel_pos groupOf hσ hc (hG g))
    (optPowerSumMse_def groupOf σSq · c ·) (optPowerSumGroupMse_def groupOf σSq · c ·) k
end PropositionOne

section RepairedPropOne

/-- For `0 ≤ σSq`, per-UE MSE is always nonnegative. -/
theorem mse_nonneg {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    0 ≤ mse H groupOf σSq w v k := by
  let a := ⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ
  let rest := ∑ g ∈ Finset.univ.erase (groupOf k), ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2
  have hsplit : ∑ g : Fin G, ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 + rest :=
    (Finset.add_sum_erase Finset.univ (fun g ↦ ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2)
      (Finset.mem_univ (groupOf k))).symm
  have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [mse_def, hsplit]
  have hval : ‖a‖ ^ 2 + rest - 2 * a.re + σSq * ‖v k‖ ^ 2 + 1 =
      (a.re - 1) ^ 2 + a.im ^ 2 + rest + σSq * ‖v k‖ ^ 2 := by
    rw [hsq]; ring
  rw [hval]
  have hrest : 0 ≤ rest := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- For `0 < σSq`, every combiner `v` satisfies `1 / (1 + sinr ...) ≤ mse ...`. -/
theorem mse_ge_inv_one_add_sinr {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    1 / (1 + sinr H groupOf σSq w v k) ≤ mse H groupOf σSq w v k := by
  let a := ⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ
  let rest := ∑ g ∈ Finset.univ.erase (groupOf k), ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2
  let I := rest + σSq * ‖v k‖ ^ 2
  have hsplit : ∑ g : Fin G, ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 + rest :=
    (Finset.add_sum_erase Finset.univ (fun g ↦ ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2)
      (Finset.mem_univ (groupOf k))).symm
  by_cases hv : v k = 0
  · rw [sinr_def, mse_def, hv]
    simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_div, Finset.sum_const_zero, Complex.zero_re, sub_zero]
    norm_num
  · have hrest : 0 ≤ rest := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hI : 0 < I := add_pos_of_nonneg_of_pos hrest
      (mul_pos hσ (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    let D := ‖a‖ ^ 2 + I
    have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) hI
    have hsinr : 1 / (1 + sinr H groupOf σSq w v k) = I / D := by
      rw [sinr_def]; change 1 / (1 + ‖a‖ ^ 2 / I) = I / (‖a‖ ^ 2 + I)
      field_simp [hI.ne', hD.ne']; ring
    rw [hsinr, div_le_iff₀ hD, mse_def, hsplit]
    have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hid : (‖a‖ ^ 2 + rest - 2 * a.re + σSq * ‖v k‖ ^ 2 + 1) * D - I =
        (D - a.re) ^ 2 + a.im ^ 2 := by
      have hI_eq : I = D - (a.re ^ 2 + a.im ^ 2) := by dsimp [D]; rw [hsq]; ring
      have hrest_eq : ‖a‖ ^ 2 + rest - 2 * a.re + σSq * ‖v k‖ ^ 2 + 1 = D - 2 * a.re + 1 := by
        dsimp [D, I]; ring
      rw [hrest_eq, hI_eq]; ring
    linarith [show 0 ≤ (D - a.re) ^ 2 + a.im ^ 2 by positivity]

/-- Under per-BS power feasibility `ρBs ≥ 0` and `0 < σSq`, UE `k`'s SINR grows at most linearly
in `ρBs` uniformly over all feasible precoders `w` and combiners `v`. -/
theorem sinr_le_opNorm_mul_budget {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) {σSq ρBs : ℝ} (hσ : 0 < σSq) (hρ : 0 ≤ ρBs)
    {w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)} (hw : perBsPowerFeasible ρBs w)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    sinr H groupOf σSq w v k ≤
      (‖(aggChannel H k)ᴴ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * (B : ℝ) / σSq) * ρBs := by
  let L := (aggChannel H k)ᴴ.toEuclideanLin.toContinuousLinearMap
  by_cases hv : v k = 0
  · rw [sinr_def, hv]
    simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_div]
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hσ.le) hρ
  · have hden_pos : 0 < σSq * ‖v k‖ ^ 2 := mul_pos hσ (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have hrest : 0 ≤ ∑ g ∈ Finset.univ.erase (groupOf k),
        ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsinr_le : sinr H groupOf σSq w v k ≤
        ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ^ 2 / (σSq * ‖v k‖ ^ 2) := by
      rw [sinr_def]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
    have hpow_le : ‖aggPrecoder w (groupOf k)‖ ^ 2 ≤ (B : ℝ) * ρBs := by
      rw [norm_sq_aggPrecoder]
      calc ∑ b : Fin B, ‖w b (groupOf k)‖ ^ 2
          ≤ ∑ b : Fin B, ∑ g : Fin G, ‖w b g‖ ^ 2 := Finset.sum_le_sum fun b _ ↦
            Finset.single_le_sum (fun g _ ↦ sq_nonneg ‖w b g‖) (Finset.mem_univ (groupOf k))
        _ ≤ ∑ _b : Fin B, ρBs := Finset.sum_le_sum fun b _ ↦ (perBsPowerFeasible_iff ρBs w).mp hw b
        _ = (B : ℝ) * ρBs := by simp
    have hch : ‖effDownlinkChannel H w k (groupOf k)‖ ≤ ‖L‖ * ‖aggPrecoder w (groupOf k)‖ := by
      rw [effDownlinkChannel_def]
      exact L.le_opNorm (aggPrecoder w (groupOf k))
    have hcs : ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ≤
        ‖v k‖ * (‖L‖ * ‖aggPrecoder w (groupOf k)‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hch (norm_nonneg _))
    have hsq : ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ^ 2 ≤
        ‖v k‖ ^ 2 * (‖L‖ ^ 2 * ((B : ℝ) * ρBs)) := by
      have hsq1 : ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ^ 2 ≤
          (‖v k‖ * (‖L‖ * ‖aggPrecoder w (groupOf k)‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      have hsq2 : (‖v k‖ * (‖L‖ * ‖aggPrecoder w (groupOf k)‖)) ^ 2 =
          ‖v k‖ ^ 2 * (‖L‖ ^ 2 * ‖aggPrecoder w (groupOf k)‖ ^ 2) := by ring
      rw [hsq2] at hsq1
      exact hsq1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)) (sq_nonneg _))
    have hdiv : ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ^ 2 / (σSq * ‖v k‖ ^ 2) ≤
        (‖L‖ ^ 2 * (B : ℝ) / σSq) * ρBs := by
      refine (div_le_iff₀ hden_pos).mpr ?_
      have hvnz : ‖v k‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
      calc ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ^ 2
          ≤ ‖v k‖ ^ 2 * (‖L‖ ^ 2 * ((B : ℝ) * ρBs)) := hsq
        _ = ((‖L‖ ^ 2 * (B : ℝ) / σSq) * ρBs) * (σSq * ‖v k‖ ^ 2) := by
          field_simp [hσ.ne', hvnz]
    exact hsinr_le.trans hdiv

private lemma continuous_effDownlinkChannel {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (k : Fin K) (g : Fin G) :
    Continuous (fun w : Fin B → Fin G → EuclideanSpace ℂ (Fin M) ↦
      effDownlinkChannel H w k g) := by
  have heq : (fun w : Fin B → Fin G → EuclideanSpace ℂ (Fin M) ↦ effDownlinkChannel H w k g) =
      fun w ↦ ∑ b : Fin B, (H b k)ᴴ.toEuclideanLin (w b g) :=
    funext fun w ↦ effDownlinkChannel_eq_sum H w k g
  rw [heq, continuous_iff_continuousAt]
  intro w
  refine continuousAt_finset_sum_hs Finset.univ fun b _ ↦ ?_
  have hlin := ((H b k)ᴴ.toEuclideanLin).continuous_of_finiteDimensional
  have hcoord : Continuous (fun w : Fin B → Fin G → EuclideanSpace ℂ (Fin M) ↦ w b g) :=
    (continuous_apply g).comp (continuous_apply b)
  exact (hlin.comp hcoord).continuousAt

private lemma continuous_mmseCombiner {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    Continuous (fun w : Fin B → Fin G → EuclideanSpace ℂ (Fin M) ↦
      mmseCombiner H groupOf σSq w k) := by
  let W := Fin B → Fin G → EuclideanSpace ℂ (Fin M)
  have houter : ∀ g : Fin G,
      Continuous (fun w : W ↦ outerProd (effDownlinkChannel H w k g)) := fun g ↦ by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hi : Continuous (fun w : W ↦ (effDownlinkChannel H w k g).ofLp i) :=
      (PiLp.continuous_apply 2 _ i).comp (continuous_effDownlinkChannel H k g)
    have hj : Continuous (fun w : W ↦ (effDownlinkChannel H w k g).ofLp j) :=
      (PiLp.continuous_apply 2 _ j).comp (continuous_effDownlinkChannel H k g)
    have heq : (fun w : W ↦ outerProd (effDownlinkChannel H w k g) i j) =
        fun w ↦ (effDownlinkChannel H w k g).ofLp i *
          star ((effDownlinkChannel H w k g).ofLp j) :=
      funext fun w ↦ outerProd_apply (effDownlinkChannel H w k g) i j
    rw [heq]
    exact hi.mul hj.star
  have hcov : Continuous (fun w : W ↦ combinerCovMatrix H w σSq k) := by
    have heq : (fun w : W ↦ combinerCovMatrix H w σSq k) =
        fun w ↦ (∑ g : Fin G, outerProd (effDownlinkChannel H w k g)) + (σSq : ℂ) • 1 :=
      funext fun w ↦ combinerCovMatrix_def H w σSq k
    rw [heq, continuous_iff_continuousAt]; intro w
    have hsum : ContinuousAt (fun w : W ↦ ∑ g : Fin G, outerProd (effDownlinkChannel H w k g)) w :=
      continuousAt_finset_sum_hs Finset.univ fun g _ ↦ (houter g).continuousAt
    exact hsum.add continuousAt_const
  have hinv : Continuous (fun w : W ↦ (combinerCovMatrix H w σSq k)⁻¹) := by
    rw [continuous_iff_continuousAt]; intro w
    have hQ := combinerCovMatrix_posDef H w hσ k
    have hinvQ : ContinuousAt Inv.inv (combinerCovMatrix H w σSq k) :=
      continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hQ.posSemidef.posDef_iff_det_ne_zero.mp hQ))
    exact ContinuousAt.comp hinvQ hcov.continuousAt
  have heff := continuous_effDownlinkChannel H k (groupOf k)
  have hmul : Continuous (fun w : W ↦
      (combinerCovMatrix H w σSq k)⁻¹ *ᵥ (effDownlinkChannel H w k (groupOf k)).ofLp) :=
    hinv.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp heff)
  have hmmse_eq : (fun w : W ↦ mmseCombiner H groupOf σSq w k) = fun w ↦
      WithLp.toLp 2
        ((combinerCovMatrix H w σSq k)⁻¹ *ᵥ (effDownlinkChannel H w k (groupOf k)).ofLp) :=
    funext fun w ↦ by rw [mmseCombiner_def]; rfl
  rw [hmmse_eq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).comp hmul

private lemma continuous_mse_mmseCombiner {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    Continuous (fun w : Fin B → Fin G → EuclideanSpace ℂ (Fin M) ↦
      mse H groupOf σSq w (mmseCombiner H groupOf σSq w) k) := by
  let W := Fin B → Fin G → EuclideanSpace ℂ (Fin M)
  have hv := continuous_mmseCombiner H groupOf hσ k
  have hinn : ∀ g : Fin G, Continuous (fun w : W ↦
      ⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k g⟫_ℂ) :=
    fun g ↦ hv.inner (continuous_effDownlinkChannel H k g)
  have hsum : Continuous (fun w : W ↦
      ∑ g : Fin G, ‖⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) := by
    rw [continuous_iff_continuousAt]; intro w
    exact continuousAt_finset_sum_hs Finset.univ fun g _ ↦ ((hinn g).norm.pow 2).continuousAt
  have hre : Continuous (fun w : W ↦
      (⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re) :=
    Complex.continuous_re.comp (hinn (groupOf k))
  have hnoise : Continuous (fun w : W ↦ σSq * ‖mmseCombiner H groupOf σSq w k‖ ^ 2) :=
    continuous_const.mul (hv.norm.pow 2)
  have heq : (fun w : W ↦ mse H groupOf σSq w (mmseCombiner H groupOf σSq w) k) =
      fun w ↦ (∑ g : Fin G, ‖⟪mmseCombiner H groupOf σSq w k,
        effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) -
        2 * (⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re +
        σSq * ‖mmseCombiner H groupOf σSq w k‖ ^ 2 + 1 :=
    funext fun w ↦ mse_def H groupOf σSq w (mmseCombiner H groupOf σSq w) k
  rw [heq]
  exact ((hsum.sub (continuous_const.mul hre)).add hnoise).add continuous_const

private lemma isCompact_perBsPowerFeasible {B G M : ℕ} (ρBs : ℝ) :
    IsCompact { w : Fin B → Fin G → EuclideanSpace ℂ (Fin M) | perBsPowerFeasible ρBs w } := by
  let W := Fin B → Fin G → EuclideanSpace ℂ (Fin M)
  have hclosed : IsClosed { w : W | perBsPowerFeasible ρBs w } := by
    have heq : { w : W | perBsPowerFeasible ρBs w } =
        ⋂ b : Fin B, { w : W | ∑ g : Fin G, ‖w b g‖ ^ 2 ≤ ρBs } := by
      ext w; simp [perBsPowerFeasible_iff]
    rw [heq]; refine isClosed_iInter fun b ↦ isClosed_le ?_ continuous_const
    rw [continuous_iff_continuousAt]; intro w
    exact continuousAt_finset_sum_hs Finset.univ fun g _ ↦
      (((continuous_apply g).comp (continuous_apply b)).norm.pow 2).continuousAt
  have hbdd : Bornology.IsBounded { w : W | perBsPowerFeasible ρBs w } := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt ρBs, fun w hw ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg ρBs)]; intro b
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg ρBs)]; intro g
    exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum (fun g' _ ↦ sq_nonneg ‖w b g'‖)
      (Finset.mem_univ g)).trans ((perBsPowerFeasible_iff ρBs w).mp hw b))
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- For every `ρBs ≥ 0`, `σSq > 0`, and nonnegative weights `ω ≥ 0`, `weightedSumMse` attains a
global minimum over `perBsPowerFeasible ρBs`. -/
theorem exists_globalMin_weightedSumMse {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
    {σSq ρBs : ℝ} (hσ : 0 < σSq) (hρ : 0 ≤ ρBs) {ω : Fin K → ℝ} (hω : ∀ k, 0 ≤ ω k) :
    ∃ (wS : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
      (vS : Fin K → EuclideanSpace ℂ (Fin N)),
      perBsPowerFeasible ρBs wS ∧
        ∀ w v, perBsPowerFeasible ρBs w →
          weightedSumMse H groupOf σSq ω wS vS ≤ weightedSumMse H groupOf σSq ω w v := by
  let W := Fin B → Fin G → EuclideanSpace ℂ (Fin M)
  let S : Set W := { w | perBsPowerFeasible ρBs w }
  have hne : S.Nonempty := ⟨0, (perBsPowerFeasible_iff ρBs 0).mpr fun _ ↦ by simpa using hρ⟩
  let f : W → ℝ := fun w ↦ weightedSumMse H groupOf σSq ω w (mmseCombiner H groupOf σSq w)
  have hf : Continuous f := by
    have heq : f = fun w ↦ ∑ k : Fin K, ω k *
        mse H groupOf σSq w (mmseCombiner H groupOf σSq w) k :=
      funext fun w ↦ weightedSumMse_def H groupOf σSq ω w (mmseCombiner H groupOf σSq w)
    rw [heq, continuous_iff_continuousAt]; intro w
    exact continuousAt_finset_sum_hs Finset.univ fun k _ ↦
      (continuous_const.mul (continuous_mse_mmseCombiner H groupOf hσ k)).continuousAt
  obtain ⟨wS, hwS, hmin⟩ := (isCompact_perBsPowerFeasible ρBs).exists_isMinOn hne hf.continuousOn
  refine ⟨wS, mmseCombiner H groupOf σSq wS, hwS, fun w v hw ↦ ?_⟩
  have hle : f wS ≤ f w := hmin hw
  dsimp only [f] at hle
  refine hle.trans ?_
  rw [weightedSumMse_def, weightedSumMse_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hω k)
  have hstep := (mmseCombiner_isStrictGlobalMin_mse H groupOf hσ w v k).1 (v k)
  simpa [mse_def] using hstep

/-- For every `ρBs ≥ 0` and `σSq > 0` with nonempty multicast groups, `sumGroupMse` attains a
global minimum over `perBsPowerFeasible ρBs`. -/
theorem exists_globalMin_sumGroupMse {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty)
    {σSq ρBs : ℝ} (hσ : 0 < σSq) (hρ : 0 ≤ ρBs) :
    ∃ (wSG : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
      (vSG : Fin K → EuclideanSpace ℂ (Fin N)),
      perBsPowerFeasible ρBs wSG ∧
        ∀ w v, perBsPowerFeasible ρBs w →
          sumGroupMse H groupOf σSq wSG vSG ≤ sumGroupMse H groupOf σSq w v := by
  let W := Fin B → Fin G → EuclideanSpace ℂ (Fin M)
  let S : Set W := { w | perBsPowerFeasible ρBs w }
  have hne : S.Nonempty := ⟨0, (perBsPowerFeasible_iff ρBs 0).mpr fun _ ↦ by simpa using hρ⟩
  let f : W → ℝ := fun w ↦ sumGroupMse H groupOf σSq w (mmseCombiner H groupOf σSq w)
  have hsup : ∀ g : Fin G, Continuous (fun w : W ↦ (groupMembers groupOf g).sup' (hG g)
      (mse H groupOf σSq w (mmseCombiner H groupOf σSq w))) := fun g ↦ by
    have hge : (fun w : W ↦ (groupMembers groupOf g).sup' (hG g)
        (mse H groupOf σSq w (mmseCombiner H groupOf σSq w))) =
        (groupMembers groupOf g).sup' (hG g) fun k w ↦
          mse H groupOf σSq w (mmseCombiner H groupOf σSq w) k := by
      ext w; simp only [Finset.sup'_apply]
    rw [hge]
    exact Continuous.finset_sup' (hG g) fun k _ ↦ continuous_mse_mmseCombiner H groupOf hσ k
  have hf : Continuous f := by
    have heq : f = fun w ↦ ∑ g : Fin G, (groupMembers groupOf g).sup' (hG g)
        (mse H groupOf σSq w (mmseCombiner H groupOf σSq w)) :=
      funext fun w ↦ sumGroupMse_of_nonempty H groupOf σSq w (mmseCombiner H groupOf σSq w) hG
    rw [heq, continuous_iff_continuousAt]; intro w
    exact continuousAt_finset_sum_hs Finset.univ fun g _ ↦ (hsup g).continuousAt
  obtain ⟨wSG, hwSG, hmin⟩ := (isCompact_perBsPowerFeasible ρBs).exists_isMinOn hne hf.continuousOn
  refine ⟨wSG, mmseCombiner H groupOf σSq wSG, hwSG, fun w v hw ↦ ?_⟩
  have hle : f wSG ≤ f w := hmin hw
  dsimp only [f] at hle
  refine hle.trans ?_
  rw [sumGroupMse_of_nonempty H groupOf σSq w (mmseCombiner H groupOf σSq w) hG,
    sumGroupMse_of_nonempty H groupOf σSq w v hG]
  refine Finset.sum_le_sum fun g _ ↦ Finset.sup'_le (hG g) _ fun k hk ↦ ?_
  have hstep := (mmseCombiner_isStrictGlobalMin_mse H groupOf hσ w v k).1 (v k)
  have hkm : mse H groupOf σSq w (mmseCombiner H groupOf σSq w) k ≤
      mse H groupOf σSq w v k := by simpa [mse_def] using hstep
  exact hkm.trans (Finset.le_sup' (f := mse H groupOf σSq w v) hk)

/-- Linear independence of `aggEffUplinkChannel H v₀` yields a unit-power zero-forcing
beamformer-combiner pair `(w₀, v₀)` with zero inter-group interference and nonzero intended
signal inner product for every UE. -/
theorem zfAchievable_of_linearIndependent {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
    (hlin : ∃ v₀ : Fin K → EuclideanSpace ℂ (Fin N),
      LinearIndependent ℂ (aggEffUplinkChannel H v₀)) :
    ∃ (w₀ : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
      (v₀ : Fin K → EuclideanSpace ℂ (Fin N)),
      perBsPowerFeasible 1 w₀ ∧
        (∀ k : Fin K, ∀ g : Fin G, g ≠ groupOf k →
          ⟪v₀ k, effDownlinkChannel H w₀ k g⟫_ℂ = 0) ∧
        (∀ k : Fin K, ⟪v₀ k, effDownlinkChannel H w₀ k (groupOf k)⟫_ℂ ≠ 0) := by
  obtain ⟨v₀, hvlin⟩ := hlin
  let h := aggEffUplinkChannel H v₀
  have hQ := uplinkChannelMatrix_gram_posDef_of_linearIndependent hvlin
  let w₁ : Fin B → Fin G → EuclideanSpace ℂ (Fin M) := splitPrecoder (zfLimitVec groupOf h)
  let s : ℝ := Real.sqrt (1 + ∑ b : Fin B, ∑ g : Fin G, ‖w₁ b g‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let w₀ : Fin B → Fin G → EuclideanSpace ℂ (Fin M) := fun b g ↦ (s⁻¹ : ℝ) • w₁ b g
  have hfeas : perBsPowerFeasible 1 w₀ := by
    rw [perBsPowerFeasible_iff]; intro b
    have hsum : ∑ g : Fin G, ‖w₀ b g‖ ^ 2 = (s⁻¹) ^ 2 * ∑ g : Fin G, ‖w₁ b g‖ ^ 2 := by
      simp only [w₀, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow,
        ← Finset.mul_sum]
    have hle : ∑ g : Fin G, ‖w₁ b g‖ ^ 2 ≤ s ^ 2 := by
      let P : Fin B → ℝ := fun b' ↦ ∑ g : Fin G, ‖w₁ b' g‖ ^ 2
      have h1 : P b ≤ ∑ b' : Fin B, P b' :=
        Finset.single_le_sum (fun b' _ ↦ Finset.sum_nonneg fun g _ ↦ sq_nonneg ‖w₁ b' g‖)
          (Finset.mem_univ b)
      have hs_sq : s ^ 2 = 1 + ∑ b' : Fin B, P b' := Real.sq_sqrt (by positivity)
      dsimp [P] at h1 hs_sq
      linarith
    rw [hsum]
    calc (s⁻¹) ^ 2 * ∑ g : Fin G, ‖w₁ b g‖ ^ 2
        ≤ (s⁻¹) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = 1 := by field_simp [hs_pos.ne']
  have hinner : ∀ k g, ⟪v₀ k, effDownlinkChannel H w₀ k g⟫_ℂ =
      ((s⁻¹ : ℝ) : ℂ) * if k ∈ groupMembers groupOf g then 1 else 0 := fun k g ↦ by
    have hw_agg : aggPrecoder w₀ g = ((s⁻¹ : ℝ) : ℂ) • zfLimitVec groupOf h g := by
      ext ⟨m, b⟩
      simp [w₀, w₁, Complex.real_smul]
    rw [effDownlinkChannel_def, hw_agg, map_smul, inner_smul_right,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← aggEffUplinkChannel_def, inner_zfLimitVec_eq_ite groupOf hQ g k]
  refine ⟨w₀, v₀, hfeas, fun k g hg ↦ ?_, fun k ↦ ?_⟩
  · have hk_not : k ∉ groupMembers groupOf g := by rw [mem_groupMembers]; exact hg.symm
    rw [hinner k g]; simp [hk_not]
  · have hk_mem : k ∈ groupMembers groupOf (groupOf k) := (mem_groupMembers _ _ _).mpr rfl
    rw [hinner k (groupOf k)]; simp only [hk_mem, ↓reduceIte, mul_one]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hs_pos.ne')

/-- Repaired Proposition 1 (`pro:1`): under `0 < σSq`, nonempty groups `hG`, and zero-forcing
achievability (`hzf`), for any families `(wS ρ, vS ρ)` and `(wSG ρ, vSG ρ)` of global minimizers
of sum MSE (`weightedSumMse` with `ω = 1`, `eq:EqvprobForHi`) and sum-group MSE (`sumGroupMse`,
`eq:probForHi`) over `perBsPowerFeasible ρ`, the normalized UE rate difference
`|R_k^{S-MSE}(ρ) - R_k^{SG-MSE}(ρ)| / R_k^{S-MSE}(ρ)` converges to `0` as `ρ → ∞`. -/
theorem prop1_globalMin_tendsto_normalized_rate_diff {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {σSq : ℝ} (hσ : 0 < σSq)
    (hzf : ∃ (w₀ : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
      (v₀ : Fin K → EuclideanSpace ℂ (Fin N)),
      perBsPowerFeasible 1 w₀ ∧
        (∀ k : Fin K, ∀ g : Fin G, g ≠ groupOf k →
          ⟪v₀ k, effDownlinkChannel H w₀ k g⟫_ℂ = 0) ∧
        (∀ k : Fin K, ⟪v₀ k, effDownlinkChannel H w₀ k (groupOf k)⟫_ℂ ≠ 0))
    (wS : ℝ → Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (vS : ℝ → Fin K → EuclideanSpace ℂ (Fin N))
    (wSG : ℝ → Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (vSG : ℝ → Fin K → EuclideanSpace ℂ (Fin N))
    (hS_feas : ∀ᶠ ρ in Filter.atTop, perBsPowerFeasible ρ (wS ρ))
    (hS_min : ∀ᶠ ρ in Filter.atTop, ∀ w v, perBsPowerFeasible ρ w →
      weightedSumMse H groupOf σSq (fun _ ↦ 1) (wS ρ) (vS ρ) ≤
        weightedSumMse H groupOf σSq (fun _ ↦ 1) w v)
    (hSG_feas : ∀ᶠ ρ in Filter.atTop, perBsPowerFeasible ρ (wSG ρ))
    (hSG_min : ∀ᶠ ρ in Filter.atTop, ∀ w v, perBsPowerFeasible ρ w →
      sumGroupMse H groupOf σSq (wSG ρ) (vSG ρ) ≤ sumGroupMse H groupOf σSq w v)
    (k : Fin K) :
    Filter.Tendsto (fun ρ : ℝ ↦
      |Real.logb 2 (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k) -
        Real.logb 2 (1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k)| /
      Real.logb 2 (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k))
      Filter.atTop (nhds 0) := by
  obtain ⟨w₀, v₀, hw₀, hzero, hsig⟩ := hzf
  let a : Fin K → ℂ := fun j ↦ ⟪v₀ j, effDownlinkChannel H w₀ j (groupOf j)⟫_ℂ
  let v₁ : Fin K → EuclideanSpace ℂ (Fin N) := fun j ↦ ((star (a j))⁻¹ : ℂ) • v₀ j
  have hv₁_sig : ∀ j : Fin K, ⟪v₁ j, effDownlinkChannel H w₀ j (groupOf j)⟫_ℂ = 1 := fun j ↦ by
    dsimp [v₁]
    rw [inner_smul_left, ← Complex.star_def, star_inv₀, star_star]
    exact inv_mul_cancel₀ (hsig j)
  have hv₁_zero : ∀ j g, g ≠ groupOf j → ⟪v₁ j, effDownlinkChannel H w₀ j g⟫_ℂ = 0 :=
    fun j g hg ↦ by dsimp [v₁]; rw [inner_smul_left, hzero j g hg, mul_zero]
  let C_S : ℝ := ∑ j : Fin K, σSq * ‖v₁ j‖ ^ 2
  let C : ℝ := max C_S 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C_S 1)
  have hC_ge1 : 1 ≤ C := le_max_right C_S 1
  have hCS_le : C_S ≤ C := le_max_left C_S 1
  have htest : ∀ {ρ : ℝ}, 0 < ρ →
      ∃ (wρ : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
        (vρ : Fin K → EuclideanSpace ℂ (Fin N)),
        perBsPowerFeasible ρ wρ ∧
          weightedSumMse H groupOf σSq (fun _ ↦ 1) wρ vρ ≤ C / ρ ∧
          sumGroupMse H groupOf σSq wρ vρ ≤ C / ρ := fun {ρ} hρ ↦ by
    let wρ : Fin B → Fin G → EuclideanSpace ℂ (Fin M) := fun b g ↦ (Real.sqrt ρ : ℝ) • w₀ b g
    let vρ : Fin K → EuclideanSpace ℂ (Fin N) := fun j ↦ ((Real.sqrt ρ)⁻¹ : ℝ) • v₁ j
    have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
    have hfeas : perBsPowerFeasible ρ wρ := by
      rw [perBsPowerFeasible_iff]; intro b
      have hsq : ∑ g : Fin G, ‖wρ b g‖ ^ 2 = ρ * ∑ g : Fin G, ‖w₀ b g‖ ^ 2 := by
        simp only [wρ, norm_smul, Real.norm_eq_abs, abs_of_pos hsρ, mul_pow,
          Real.sq_sqrt hρ.le, ← Finset.mul_sum]
      rw [hsq]
      exact (mul_le_mul_of_nonneg_left ((perBsPowerFeasible_iff 1 w₀).mp hw₀ b) hρ.le).trans_eq
        (mul_one ρ)
    have hmse_val : ∀ j : Fin K, mse H groupOf σSq wρ vρ j = σSq * ‖v₁ j‖ ^ 2 / ρ := fun j ↦ by
      have heff : ∀ g, effDownlinkChannel H wρ j g = (Real.sqrt ρ : ℂ) •
          effDownlinkChannel H w₀ j g := fun g ↦ by
        rw [effDownlinkChannel_eq_sum, effDownlinkChannel_eq_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hsmul : wρ b g = (Real.sqrt ρ : ℂ) • w₀ b g := by dsimp [wρ]
        rw [hsmul, map_smul]
      have hinn : ∀ g, ⟪vρ j, effDownlinkChannel H wρ j g⟫_ℂ =
          ⟪v₁ j, effDownlinkChannel H w₀ j g⟫_ℂ := fun g ↦ by
        have hvsmul : vρ j = (((Real.sqrt ρ)⁻¹ : ℝ) : ℂ) • v₁ j := by dsimp [vρ]
        rw [heff, hvsmul, inner_smul_left, inner_smul_right, ← Complex.star_def, Complex.star_def,
          Complex.conj_ofReal]
        have hc : (((Real.sqrt ρ)⁻¹ : ℝ) : ℂ) * (Real.sqrt ρ : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsρ.ne', Complex.ofReal_one]
        rw [← mul_assoc, hc, one_mul]
      have hsum : ∑ g : Fin G, ‖⟪vρ j, effDownlinkChannel H wρ j g⟫_ℂ‖ ^ 2 = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (groupOf j))]
        have hrest : ∑ g ∈ Finset.univ.erase (groupOf j),
            ‖⟪vρ j, effDownlinkChannel H wρ j g⟫_ℂ‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun g hg ↦ by
            rw [hinn g, hv₁_zero j g (Finset.ne_of_mem_erase hg)]; simp
        rw [hrest, add_zero, hinn, hv₁_sig j]; simp
      have hvn : ‖vρ j‖ ^ 2 = ‖v₁ j‖ ^ 2 / ρ := by
        dsimp [vρ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsρ), mul_pow,
          inv_pow, Real.sq_sqrt hρ.le, div_eq_inv_mul]
      rw [mse_def, hsum, hinn, hv₁_sig j, Complex.one_re, hvn]; ring
    have hwsum : weightedSumMse H groupOf σSq (fun _ ↦ 1) wρ vρ = C_S / ρ := by
      rw [weightedSumMse_def]; simp only [one_mul, hmse_val, ← Finset.sum_div]; rfl
    have hsg_le : sumGroupMse H groupOf σSq wρ vρ ≤ C_S / ρ := by
      rw [sumGroupMse_of_nonempty H groupOf σSq wρ vρ hG, ← hwsum, weightedSumMse_def,
        ← sum_groupMembers groupOf]
      refine Finset.sum_le_sum fun g _ ↦ Finset.sup'_le (hG g) _ fun j hj ↦ ?_
      simpa only [one_mul] using
        Finset.single_le_sum (fun j' _ ↦ mse_nonneg H groupOf hσ.le wρ vρ j') hj
    exact ⟨wρ, vρ, hfeas, hwsum ▸ div_le_div_of_nonneg_right hCS_le hρ.le,
      hsg_le.trans (div_le_div_of_nonneg_right hCS_le hρ.le)⟩
  let K₀ := ‖(aggChannel H k)ᴴ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * (B : ℝ) / σSq
  let M := K₀ + 1
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let B₁ : ℝ := -(Real.logb 2 C)
  let D : ℝ := Real.logb 2 M + Real.logb 2 C
  have hb2 : (1 : ℝ) < 2 := by norm_num
  have hD_nn : 0 ≤ D := add_nonneg (Real.logb_nonneg hb2 hM_ge1) (Real.logb_nonneg hb2 hC_ge1)
  have hlog_atTop : Filter.Tendsto (fun ρ : ℝ ↦ Real.logb 2 ρ + B₁) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop hb2).atTop_add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_logb_add_atTop D B₁) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (max C 1), hS_feas, hS_min] with
        ρ hρ hwS hminS
    have hρC : C < ρ := lt_of_le_of_lt (le_max_left C 1) hρ
    have hρ_pos : 0 < ρ := lt_trans hC_pos hρC
    obtain ⟨wρ, vρ, hwρ, hS_ub, _⟩ := htest hρ_pos
    have hmse_k : mse H groupOf σSq (wS ρ) (vS ρ) k ≤ C / ρ := by
      have h1 : mse H groupOf σSq (wS ρ) (vS ρ) k ≤
          weightedSumMse H groupOf σSq (fun _ ↦ 1) (wS ρ) (vS ρ) := by
        rw [weightedSumMse_def]
        simpa only [one_mul] using Finset.single_le_sum
          (fun j _ ↦ mse_nonneg H groupOf hσ.le (wS ρ) (vS ρ) j) (Finset.mem_univ k)
      exact h1.trans ((hminS wρ vρ hwρ).trans hS_ub)
    have hinv_le : 1 / (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k) ≤ C / ρ :=
      (mse_ge_inv_one_add_sinr H groupOf hσ (wS ρ) (vS ρ) k).trans hmse_k
    have hsinr_nn : 0 ≤ sinr H groupOf σSq (wS ρ) (vS ρ) k := by rw [sinr_def]; positivity
    have hsinr_lb : ρ / C ≤ 1 + sinr H groupOf σSq (wS ρ) (vS ρ) k := by
      have h0 : 0 < 1 + sinr H groupOf σSq (wS ρ) (vS ρ) k := by linarith
      rw [one_div, inv_le_comm₀ h0 (div_pos hC_pos hρ_pos)] at hinv_le
      simpa [inv_div] using hinv_le
    have h1_le : 1 ≤ 1 + sinr H groupOf σSq (wS ρ) (vS ρ) k :=
      le_trans ((one_le_div hC_pos).mpr hρC.le) hsinr_lb
    exact div_nonneg (abs_nonneg _) (Real.logb_nonneg hb2 h1_le)
  · filter_upwards [Filter.eventually_gt_atTop (max C 1), hlog_atTop.eventually_gt_atTop 0,
        hS_feas, hS_min, hSG_feas, hSG_min] with ρ hρ hden hwS hminS hwSG hminSG
    have hρC : C < ρ := lt_of_le_of_lt (le_max_left C 1) hρ
    have hρ1 : 1 < ρ := lt_of_le_of_lt (le_max_right C 1) hρ
    have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ1
    obtain ⟨wρ, vρ, hwρ, hS_ub, hSG_ub⟩ := htest hρ_pos
    have hmse_S : mse H groupOf σSq (wS ρ) (vS ρ) k ≤ C / ρ := by
      have h1 : mse H groupOf σSq (wS ρ) (vS ρ) k ≤
          weightedSumMse H groupOf σSq (fun _ ↦ 1) (wS ρ) (vS ρ) := by
        rw [weightedSumMse_def]
        simpa only [one_mul] using Finset.single_le_sum
          (fun j _ ↦ mse_nonneg H groupOf hσ.le (wS ρ) (vS ρ) j) (Finset.mem_univ k)
      exact h1.trans ((hminS wρ vρ hwρ).trans hS_ub)
    have hmse_SG : mse H groupOf σSq (wSG ρ) (vSG ρ) k ≤ C / ρ := by
      have hk_mem : k ∈ groupMembers groupOf (groupOf k) := (mem_groupMembers _ _ _).mpr rfl
      have hgrp_nonneg : ∀ g : Fin G, 0 ≤ (groupMembers groupOf g).sup' (hG g)
          (mse H groupOf σSq (wSG ρ) (vSG ρ)) := fun g ↦ by
        obtain ⟨j, hj⟩ := hG g
        exact (mse_nonneg H groupOf hσ.le (wSG ρ) (vSG ρ) j).trans
          (Finset.le_sup' (f := mse H groupOf σSq (wSG ρ) (vSG ρ)) hj)
      have h1 : mse H groupOf σSq (wSG ρ) (vSG ρ) k ≤ sumGroupMse H groupOf σSq (wSG ρ) (vSG ρ) :=
        calc mse H groupOf σSq (wSG ρ) (vSG ρ) k
            ≤ (groupMembers groupOf (groupOf k)).sup' (hG (groupOf k))
                (mse H groupOf σSq (wSG ρ) (vSG ρ)) :=
              Finset.le_sup' (f := mse H groupOf σSq (wSG ρ) (vSG ρ)) hk_mem
          _ ≤ sumGroupMse H groupOf σSq (wSG ρ) (vSG ρ) := by
              rw [sumGroupMse_of_nonempty H groupOf σSq (wSG ρ) (vSG ρ) hG]
              exact Finset.single_le_sum (fun g _ ↦ hgrp_nonneg g) (Finset.mem_univ (groupOf k))
      exact h1.trans ((hminSG wρ vρ hwρ).trans hSG_ub)
    have hsinr_S_lb : ρ / C ≤ 1 + sinr H groupOf σSq (wS ρ) (vS ρ) k := by
      have hinv := (mse_ge_inv_one_add_sinr H groupOf hσ (wS ρ) (vS ρ) k).trans hmse_S
      have hsinr_nn : 0 ≤ sinr H groupOf σSq (wS ρ) (vS ρ) k := by rw [sinr_def]; positivity
      have h0 : 0 < 1 + sinr H groupOf σSq (wS ρ) (vS ρ) k := by linarith
      rw [one_div, inv_le_comm₀ h0 (div_pos hC_pos hρ_pos)] at hinv
      simpa [inv_div] using hinv
    have hsinr_SG_lb : ρ / C ≤ 1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k := by
      have hinv := (mse_ge_inv_one_add_sinr H groupOf hσ (wSG ρ) (vSG ρ) k).trans hmse_SG
      have hsinr_nn : 0 ≤ sinr H groupOf σSq (wSG ρ) (vSG ρ) k := by rw [sinr_def]; positivity
      have h0 : 0 < 1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k := by linarith
      rw [one_div, inv_le_comm₀ h0 (div_pos hC_pos hρ_pos)] at hinv
      simpa [inv_div] using hinv
    have hsinr_S_ub : 1 + sinr H groupOf σSq (wS ρ) (vS ρ) k ≤ M * ρ := by
      have h1 := sinr_le_opNorm_mul_budget H groupOf hσ hρ_pos.le hwS (vS ρ) k
      dsimp [M]; linarith
    have hsinr_SG_ub : 1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k ≤ M * ρ := by
      have h1 := sinr_le_opNorm_mul_budget H groupOf hσ hρ_pos.le hwSG (vSG ρ) k
      dsimp [M]; linarith
    have hlo_eq : Real.logb 2 (ρ / C) = Real.logb 2 ρ + B₁ := by
      rw [Real.logb_div hρ_pos.ne' hC_pos.ne']; dsimp [B₁]; ring
    have hhi_eq : Real.logb 2 (M * ρ) = Real.logb 2 ρ + Real.logb 2 M := by
      rw [Real.logb_mul hM_pos.ne' hρ_pos.ne']; ring
    have hRS_lo : Real.logb 2 ρ + B₁ ≤ Real.logb 2 (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k) :=
      hlo_eq ▸ Real.logb_le_logb_of_le hb2 (div_pos hρ_pos hC_pos) hsinr_S_lb
    have hRS_hi : Real.logb 2 (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k) ≤
        Real.logb 2 ρ + Real.logb 2 M :=
      (Real.logb_le_logb_of_le hb2 (lt_of_lt_of_le (div_pos hρ_pos hC_pos) hsinr_S_lb)
        hsinr_S_ub).trans_eq hhi_eq
    have hRSG_lo : Real.logb 2 ρ + B₁ ≤
        Real.logb 2 (1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k) :=
      hlo_eq ▸ Real.logb_le_logb_of_le hb2 (div_pos hρ_pos hC_pos) hsinr_SG_lb
    have hRSG_hi : Real.logb 2 (1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k) ≤
        Real.logb 2 ρ + Real.logb 2 M :=
      (Real.logb_le_logb_of_le hb2 (lt_of_lt_of_le (div_pos hρ_pos hC_pos) hsinr_SG_lb)
        hsinr_SG_ub).trans_eq hhi_eq
    have habs : |Real.logb 2 (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k) -
        Real.logb 2 (1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k)| ≤ D :=
      abs_le.mpr ⟨by dsimp [D, B₁]; linarith, by dsimp [D, B₁]; linarith⟩
    exact (div_le_div_of_nonneg_right habs (lt_of_lt_of_le hden hRS_lo).le).trans
      (div_le_div_of_nonneg_left hD_nn hden hRS_lo)

/-- Corollary of `prop1_globalMin_tendsto_normalized_rate_diff` under linear independence of
`aggEffUplinkChannel H v₀` (the paper's zero-forcing spatial-DoF condition). -/
theorem prop1_globalMin_tendsto_normalized_rate_diff_of_linearIndependent {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) {σSq : ℝ} (hσ : 0 < σSq)
    (hlin : ∃ v₀ : Fin K → EuclideanSpace ℂ (Fin N),
      LinearIndependent ℂ (aggEffUplinkChannel H v₀))
    (wS : ℝ → Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (vS : ℝ → Fin K → EuclideanSpace ℂ (Fin N))
    (wSG : ℝ → Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (vSG : ℝ → Fin K → EuclideanSpace ℂ (Fin N))
    (hS_feas : ∀ᶠ ρ in Filter.atTop, perBsPowerFeasible ρ (wS ρ))
    (hS_min : ∀ᶠ ρ in Filter.atTop, ∀ w v, perBsPowerFeasible ρ w →
      weightedSumMse H groupOf σSq (fun _ ↦ 1) (wS ρ) (vS ρ) ≤
        weightedSumMse H groupOf σSq (fun _ ↦ 1) w v)
    (hSG_feas : ∀ᶠ ρ in Filter.atTop, perBsPowerFeasible ρ (wSG ρ))
    (hSG_min : ∀ᶠ ρ in Filter.atTop, ∀ w v, perBsPowerFeasible ρ w →
      sumGroupMse H groupOf σSq (wSG ρ) (vSG ρ) ≤ sumGroupMse H groupOf σSq w v)
    (k : Fin K) :
    Filter.Tendsto (fun ρ : ℝ ↦
      |Real.logb 2 (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k) -
        Real.logb 2 (1 + sinr H groupOf σSq (wSG ρ) (vSG ρ) k)| /
      Real.logb 2 (1 + sinr H groupOf σSq (wS ρ) (vS ρ) k))
      Filter.atTop (nhds 0) :=
  prop1_globalMin_tendsto_normalized_rate_diff H groupOf hG hσ
    (zfAchievable_of_linearIndependent H groupOf hlin) wS vS wSG vSG hS_feas hS_min hSG_feas
    hSG_min k

end RepairedPropOne

end Papers.arxiv_2211_07172
end
