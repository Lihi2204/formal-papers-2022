module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.Boundedness
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences

/-!
# Global Boundedness of Homotopy Paths under `R₀`-Tensor Coercivity

Formalization under standard Lean axioms of the repaired global boundedness theorem for the
interior-point homotopy continuation zero locus `homotopyZeroSet A q v₀` (`arXiv:2205.02042`,
Section 3):

- **Global boundedness under `IsR0Tensor` and slack boundedness
  (`bounded_homotopyZeroSet_of_isR0Tensor`)**: for `2 ≤ m`, `v₀ ∈ interiorDomain ι`, an
  `R₀`-tensor `A`, and slack boundedness (`x^k` bounded implies `z₂^k` bounded along sequences in
  `homotopyZeroSet A q v₀`), the zero set `homotopyZeroSet A q v₀` is bounded.

## Source correspondence

Anchored to `output.tex`, Section 3, Theorem 3.3 (lines
301–358).
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2205_02042


private lemma dotProduct_homotopyFun₁_eq {m : ℕ} (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (v v₀ : StateSpace ι) (μ : ℝ) :
    v.1 ⬝ᵥ homotopyFun₁ m A v v₀ μ =
      (1 - μ) * (v.1 ⬝ᵥ v.2.1 - v.1 ⬝ᵥ v.2.2.1 +
          ((m : ℝ) - 1) * (Complementarity.tensorMulVec A v.1 ⬝ᵥ (v.1 - v.2.2.2))) +
        μ * (v.1 ⬝ᵥ v.1 - v.1 ⬝ᵥ v₀.1) := by
  have hquad : v.1 ⬝ᵥ
      ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
        (v.1 - v.2.2.2)) =
      Complementarity.tensorMulVec A v.1 ⬝ᵥ (v.1 - v.2.2.2) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Complementarity.tensorMulMat_partialSymmetrize_mulVec hm A v.1]
  simp only [homotopyFun₁_def, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul,
    hquad]

private lemma core_inner_product_bound {m : ℕ} (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    {p : StateSpace ι × ℝ} (hp : p ∈ homotopyZeroSet A q v₀)
    (hcoeff : ∀ i : ι, 0 ≤ (1 - p.2) * q i + p.2 * v₀.2.1 i)
    {Sp : ℝ} (hSp_pos : 0 < Sp) :
    ((m : ℝ) - 1) * (((1 - p.2) * Sp ^ (m - 1)) * Sp *
        (Complementarity.tensorMulVec A (Sp⁻¹ • p.1.1) ⬝ᵥ (Sp⁻¹ • p.1.1))) +
      p.2 * Sp ^ 2 * ((Sp⁻¹ • p.1.1) ⬝ᵥ (Sp⁻¹ • p.1.1)) ≤
    (∑ i : ι, v₀.2.2.1 i * v₀.1 i) + ((m : ℝ) - 1) * (∑ i : ι, v₀.2.2.2 i * v₀.2.1 i) +
      Sp * |(Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1| := by
  have hm_ge1 : 1 ≤ m := by omega
  have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  let C₁ : ℝ := ∑ i : ι, v₀.2.2.1 i * v₀.1 i
  let C₂ : ℝ := ∑ i : ι, v₀.2.2.2 i * v₀.2.1 i
  obtain ⟨hdom_p, ⟨hμ_pos, hμ_le1⟩, hzero⟩ := (mem_homotopyZeroSet A q v₀ p).mp hp
  have h1 := ((homotopyFun_eq_zero_iff m A q p.1 v₀ p.2).mp hzero).1
  have h2 := ((homotopyFun_eq_zero_iff m A q p.1 v₀ p.2).mp hzero).2.1
  have h3 := ((homotopyFun_eq_zero_iff m A q p.1 v₀ p.2).mp hzero).2.2.1
  have h4 := ((homotopyFun_eq_zero_iff m A q p.1 v₀ p.2).mp hzero).2.2.2
  have hdot1 : p.1.1 ⬝ᵥ homotopyFun₁ m A p.1 v₀ p.2 = 0 := by rw [h1, dotProduct_zero]
  rw [dotProduct_homotopyFun₁_eq hm A p.1 v₀ p.2] at hdot1
  have hdsub : Complementarity.tensorMulVec A p.1.1 ⬝ᵥ (p.1.1 - p.1.2.2.2) =
      Complementarity.tensorMulVec A p.1.1 ⬝ᵥ p.1.1 -
        Complementarity.tensorMulVec A p.1.1 ⬝ᵥ p.1.2.2.2 :=
    dotProduct_sub _ _ _
  rw [hdsub] at hdot1
  have hAx_sub : (1 - p.2) • Complementarity.tensorMulVec A p.1.1 =
      p.1.2.1 - (1 - p.2) • q - p.2 • v₀.2.1 := by
    ext i
    have hi := congrFun h4 i
    simp only [homotopyFun₄_apply, Pi.zero_apply] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hAx_z2 : (1 - p.2) * (Complementarity.tensorMulVec A p.1.1 ⬝ᵥ p.1.2.2.2) =
      p.1.2.1 ⬝ᵥ p.1.2.2.2 -
        ∑ i : ι, ((1 - p.2) * q i + p.2 * v₀.2.1 i) * p.1.2.2.2 i := by
    calc (1 - p.2) * (Complementarity.tensorMulVec A p.1.1 ⬝ᵥ p.1.2.2.2)
        = ((1 - p.2) • Complementarity.tensorMulVec A p.1.1) ⬝ᵥ p.1.2.2.2 := by
            rw [smul_dotProduct, smul_eq_mul]
      _ = (p.1.2.1 - (1 - p.2) • q - p.2 • v₀.2.1) ⬝ᵥ p.1.2.2.2 := by rw [hAx_sub]
      _ = p.1.2.1 ⬝ᵥ p.1.2.2.2 -
            ∑ i : ι, ((1 - p.2) * q i + p.2 * v₀.2.1 i) * p.1.2.2.2 i := by
            simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hxz1_le : (1 - p.2) * (p.1.1 ⬝ᵥ p.1.2.2.1) ≤ C₁ := by
    have hsum : p.1.1 ⬝ᵥ p.1.2.2.1 = p.2 * C₁ := by
      simp only [dotProduct, C₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrFun h2 i
      simp only [homotopyFun₂_apply, Pi.zero_apply] at hi
      linarith
    rw [hsum]
    have hC₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (le_of_lt ((mem_interiorDomain.mp hv₀).2.2.1 i))
        (le_of_lt ((mem_interiorDomain.mp hv₀).1 i))
    have hprod_le1 : (1 - p.2) * p.2 ≤ 1 := by nlinarith
    calc (1 - p.2) * (p.2 * C₁) = ((1 - p.2) * p.2) * C₁ := by ring
      _ ≤ 1 * C₁ := mul_le_mul_of_nonneg_right hprod_le1 hC₁_nonneg
      _ = C₁ := one_mul C₁
  have hwz2_le : p.1.2.1 ⬝ᵥ p.1.2.2.2 ≤ C₂ := by
    simp only [dotProduct, C₂]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := congrFun h3 i
    simp only [homotopyFun₃_apply, Pi.zero_apply] at hi
    have hpos1 : 0 ≤ (1 - p.2) * (p.1.1 i * p.1.2.1 i) :=
      mul_nonneg (by linarith)
        (mul_nonneg (le_of_lt ((mem_interiorDomain.mp hdom_p).1 i))
          (le_of_lt ((mem_interiorDomain.mp hdom_p).2.1 i)))
    have hpos2 : 0 ≤ v₀.2.2.2 i * v₀.2.1 i :=
      mul_nonneg (le_of_lt ((mem_interiorDomain.mp hv₀).2.2.2 i))
        (le_of_lt ((mem_interiorDomain.mp hv₀).2.1 i))
    nlinarith
  have hsum_z2_nonneg : 0 ≤ ((m : ℝ) - 1) *
      ∑ i : ι, ((1 - p.2) * q i + p.2 * v₀.2.1 i) * p.1.2.2.2 i :=
    mul_nonneg hm1_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hcoeff i) (le_of_lt ((mem_interiorDomain.mp hdom_p).2.2.2 i)))
  have hxw_nonneg : 0 ≤ (1 - p.2) * (p.1.1 ⬝ᵥ p.1.2.1) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (le_of_lt ((mem_interiorDomain.mp hdom_p).1 i))
        (le_of_lt ((mem_interiorDomain.mp hdom_p).2.1 i)))
  have hSp_ne : Sp ≠ 0 := ne_of_gt hSp_pos
  have hdecomp : p.1.1 = Sp • (Sp⁻¹ • p.1.1) := (smul_inv_smul₀ hSp_ne p.1.1).symm
  have hhom := Complementarity.tensorMulVec_smul hm_ge1 A Sp (Sp⁻¹ • p.1.1)
  have hAx_x : (1 - p.2) * (Complementarity.tensorMulVec A p.1.1 ⬝ᵥ p.1.1) =
      ((1 - p.2) * Sp ^ (m - 1)) * Sp *
        (Complementarity.tensorMulVec A (Sp⁻¹ • p.1.1) ⬝ᵥ (Sp⁻¹ • p.1.1)) := by
    calc (1 - p.2) * (Complementarity.tensorMulVec A p.1.1 ⬝ᵥ p.1.1)
        = (1 - p.2) *
            (Complementarity.tensorMulVec A (Sp • (Sp⁻¹ • p.1.1)) ⬝ᵥ (Sp • (Sp⁻¹ • p.1.1))) := by
            conv_lhs => rw [hdecomp]
      _ = ((1 - p.2) * Sp ^ (m - 1)) * Sp *
            (Complementarity.tensorMulVec A (Sp⁻¹ • p.1.1) ⬝ᵥ (Sp⁻¹ • p.1.1)) := by
            rw [hhom]
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
  have hxx_eq : p.2 * (p.1.1 ⬝ᵥ p.1.1) =
      p.2 * Sp ^ 2 * ((Sp⁻¹ • p.1.1) ⬝ᵥ (Sp⁻¹ • p.1.1)) := by
    calc p.2 * (p.1.1 ⬝ᵥ p.1.1)
        = p.2 * ((Sp • (Sp⁻¹ • p.1.1)) ⬝ᵥ (Sp • (Sp⁻¹ • p.1.1))) := by
            conv_lhs => rw [hdecomp]
      _ = p.2 * Sp ^ 2 * ((Sp⁻¹ • p.1.1) ⬝ᵥ (Sp⁻¹ • p.1.1)) := by
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
  have hxx0_bound : p.2 * (p.1.1 ⬝ᵥ v₀.1) ≤ Sp * |(Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1| := by
    have hrew : p.1.1 ⬝ᵥ v₀.1 = Sp * ((Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1) := by
      conv_lhs => rw [hdecomp]
      rw [smul_dotProduct, smul_eq_mul]
    rw [hrew]
    calc p.2 * (Sp * ((Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1))
        ≤ |p.2 * (Sp * ((Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1))| := le_abs_self _
      _ = p.2 * Sp * |(Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1| := by
            simp only [abs_mul, abs_of_nonneg (le_of_lt hμ_pos), abs_of_nonneg (le_of_lt hSp_pos)]
            ring
      _ ≤ 1 * Sp * |(Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1| := by
            have h1 : p.2 * Sp ≤ 1 * Sp :=
              mul_le_mul_of_nonneg_right hμ_le1 (le_of_lt hSp_pos)
            exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = Sp * |(Sp⁻¹ • p.1.1) ⬝ᵥ v₀.1| := by ring
  have hlin :
      ((m : ℝ) - 1) * ((1 - p.2) * (Complementarity.tensorMulVec A p.1.1 ⬝ᵥ p.1.1)) +
        p.2 * (p.1.1 ⬝ᵥ p.1.1) +
        ((m : ℝ) - 1) * ∑ i : ι, ((1 - p.2) * q i + p.2 * v₀.2.1 i) * p.1.2.2.2 i +
        (1 - p.2) * (p.1.1 ⬝ᵥ p.1.2.1) =
      (1 - p.2) * (p.1.1 ⬝ᵥ p.1.2.2.1) +
        ((m : ℝ) - 1) * (p.1.2.1 ⬝ᵥ p.1.2.2.2) +
        p.2 * (p.1.1 ⬝ᵥ v₀.1) := by
    linear_combination hdot1 + ((m : ℝ) - 1) * hAx_z2
  have h2_le : ((m : ℝ) - 1) * (p.1.2.1 ⬝ᵥ p.1.2.2.2) ≤ ((m : ℝ) - 1) * C₂ :=
    mul_le_mul_of_nonneg_left hwz2_le hm1_nonneg
  rw [← hAx_x, ← hxx_eq]
  linarith [hlin, hsum_z2_nonneg, hxw_nonneg, hxz1_le, h2_le, hxx0_bound]

private lemma bounded_subset_homotopyZeroSet_of_isR0Tensor {m : ℕ} (hm : 2 ≤ m)
    {ι : Type*} [Fintype ι] {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι) (hR0 : Complementarity.IsR0Tensor A)
    {S : Set (StateSpace ι × ℝ)} (hS : S ⊆ homotopyZeroSet A q v₀)
    (hslacks : ∀ s : ℕ → StateSpace ι × ℝ,
      (∀ k, s k ∈ S) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2)) :
    Bornology.IsBounded S := by
  by_contra hunb
  have hex_seq : ∀ k : ℕ, ∃ p ∈ S, (k : ℝ) < ‖p‖ := by
    intro k
    by_contra h
    push Not at h
    apply hunb
    rw [isBounded_iff_forall_norm_le]
    exact ⟨k, h⟩
  choose s hs_S hs_norm using hex_seq
  have hs : ∀ k, s k ∈ homotopyZeroSet A q v₀ := fun k ↦ hS (hs_S k)
  have hs_unb : ¬ Bornology.IsBounded (Set.range s) := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    obtain ⟨N, hN⟩ := exists_nat_gt C
    linarith [hC _ ⟨N, rfl⟩, hs_norm N]
  have hx_unb : ¬ Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) := by
    intro hx
    exact hs_unb (bounded_of_bounded_x_z2 hv₀ hs hx (hslacks s hs_S hx))
  have hι_nonempty : Nonempty ι := by
    by_contra hemp
    have hempty : IsEmpty ι := not_nonempty_iff.mp hemp
    apply hx_unb
    rw [isBounded_iff_forall_norm_le]
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [pi_norm_le_iff_of_nonneg le_rfl]
    intro i
    exact False.elim (hempty.false i)
  let S : ℕ → ℝ := fun k ↦ ∑ i : ι, (s k).1.1 i
  have hS_pos : ∀ k, 0 < S k := fun k ↦
    Finset.sum_pos
      (fun i _ ↦ (mem_interiorDomain.mp ((mem_homotopyZeroSet A q v₀ (s k)).mp (hs k)).1).1 i)
      Finset.univ_nonempty
  have hS_unb : ¬ Bornology.IsBounded (Set.range S) := by
    intro hSb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSb
    apply hx_unb
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i
    have hxi_pos := (mem_interiorDomain.mp ((mem_homotopyZeroSet A q v₀ (s k)).mp (hs k)).1).1 i
    rw [Real.norm_of_nonneg (le_of_lt hxi_pos)]
    have hle_S : (s k).1.1 i ≤ S k :=
      Finset.single_le_sum
        (fun j _ ↦ le_of_lt
          ((mem_interiorDomain.mp ((mem_homotopyZeroSet A q v₀ (s k)).mp (hs k)).1).1 j))
        (Finset.mem_univ i)
    have hS_le_C : S k ≤ C := by
      simpa [Real.norm_of_nonneg (le_of_lt (hS_pos k))] using hC _ ⟨k, rfl⟩
    exact hle_S.trans (hS_le_C.trans (le_max_left _ _))
  obtain ⟨φ, hφ_mono, hφ_top⟩ := exists_subseq_tendsto_atTop_of_pos_not_isBounded hS_pos hS_unb
  let K : Set ((ι → ℝ) × ℝ) := Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  let y : ℕ → (ι → ℝ) × ℝ := fun n ↦ ((S (φ n))⁻¹ • (s (φ n)).1.1, (s (φ n)).2)
  have hy_mem : ∀ n, y n ∈ K := by
    intro n
    obtain ⟨hdom_φ, hμ_φ, _⟩ := (mem_homotopyZeroSet A q v₀ (s (φ n))).mp (hs (φ n))
    have hx_φ := (mem_interiorDomain.mp hdom_φ).1
    refine ⟨fun i _ ↦ ⟨?_, ?_⟩, Ioc_subset_Icc_self hμ_φ⟩
    · exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hS_pos (φ n)))) (le_of_lt (hx_φ i))
    · have hle_S : (s (φ n)).1.1 i ≤ S (φ n) :=
        Finset.single_le_sum (fun j _ ↦ le_of_lt (hx_φ j)) (Finset.mem_univ i)
      dsimp only [y]
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ (hS_pos (φ n)), mul_one]
      exact hle_S
  obtain ⟨⟨ξ, μbar⟩, hξμ_mem, ψ, hψ_mono, hy_lim⟩ := hK_compact.tendsto_subseq hy_mem
  let u : ℕ → StateSpace ι × ℝ := fun n ↦ s (φ (ψ n))
  let Su : ℕ → ℝ := fun n ↦ S (φ (ψ n))
  have hu_mem : ∀ n, u n ∈ homotopyZeroSet A q v₀ := fun n ↦ hs (φ (ψ n))
  have hSu_pos : ∀ n, 0 < Su n := fun n ↦ hS_pos (φ (ψ n))
  have hSu_top : Tendsto Su atTop atTop := hφ_top.comp hψ_mono.tendsto_atTop
  have hξ_lim : Tendsto (fun n ↦ (Su n)⁻¹ • (u n).1.1) atTop (𝓝 ξ) :=
    continuous_fst.continuousAt.tendsto.comp hy_lim
  have hμ_lim : Tendsto (fun n ↦ (u n).2) atTop (𝓝 μbar) :=
    continuous_snd.continuousAt.tendsto.comp hy_lim
  have hξ_nonneg : ∀ i, 0 ≤ ξ i := fun i ↦ (hξμ_mem.1 i (Set.mem_univ i)).1
  have hξ_sum : ∑ i : ι, ξ i = 1 := by
    have hsum_eq : ∀ n, ∑ i : ι, ((Su n)⁻¹ • (u n).1.1) i = 1 := fun n ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt (hSu_pos n))
    have hsum_lim : Tendsto (fun n ↦ ∑ i : ι, ((Su n)⁻¹ • (u n).1.1) i)
        atTop (𝓝 (∑ i : ι, ξ i)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).continuousAt.tendsto.comp hξ_lim
    exact tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr fun n ↦ (hsum_eq n).symm)
  have hξ_ne_zero : ξ ≠ 0 := by
    intro h0
    rw [h0] at hξ_sum
    simp at hξ_sum
  have hm_ge1 : 1 ≤ m := by omega
  have hSu_pow_top : Tendsto (fun n ↦ (Su n) ^ (m - 1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : m - 1 ≠ 0)).comp hSu_top
  let t : ℕ → ℝ := fun n ↦ (1 - (u n).2) * (Su n) ^ (m - 1)
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n ↦
    mul_nonneg (by linarith [((mem_homotopyZeroSet A q v₀ (u n)).mp (hu_mem n)).2.1.2])
      (pow_nonneg (le_of_lt (hSu_pos n)) _)
  let C₁ : ℝ := ∑ i : ι, v₀.2.2.1 i * v₀.1 i
  let C₂ : ℝ := ∑ i : ι, v₀.2.2.2 i * v₀.2.1 i
  have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  by_cases ht_bdd : BddAbove (Set.range t)
  · obtain ⟨M, hM⟩ := ht_bdd
    have hM_nonneg : 0 ≤ M := (ht_nonneg 0).trans (hM ⟨0, rfl⟩)
    have ht_le : ∀ n, t n ≤ M := fun n ↦ hM ⟨n, rfl⟩
    have h1μ_zero : Tendsto (fun n ↦ 1 - (u n).2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop hSu_pow_top :
          Tendsto (fun n ↦ M / (Su n) ^ (m - 1)) atTop (𝓝 0))
        (fun n ↦ by linarith [((mem_homotopyZeroSet A q v₀ (u n)).mp (hu_mem n)).2.1.2])
        (fun n ↦ ?_)
      have hp_pos : 0 < (Su n) ^ (m - 1) := pow_pos (hSu_pos n) _
      rw [le_div_iff₀ hp_pos]
      exact ht_le n
    have hμ_one : Tendsto (fun n ↦ (u n).2) atTop (𝓝 1) := by
      have : Tendsto (fun n ↦ 1 - (1 - (u n).2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h1μ_zero
      simpa using this
    have hev_coeff_nonneg : ∀ᶠ n in atTop,
        ∀ i : ι, 0 ≤ (1 - (u n).2) * q i + (u n).2 * v₀.2.1 i := by
      rw [eventually_all]
      intro i
      have hlim : Tendsto (fun n ↦ (1 - (u n).2) * q i + (u n).2 * v₀.2.1 i)
          atTop (𝓝 (0 * q i + 1 * v₀.2.1 i)) :=
        (h1μ_zero.mul tendsto_const_nhds).add (hμ_one.mul tendsto_const_nhds)
      rw [zero_mul, one_mul, zero_add] at hlim
      exact (hlim.eventually (lt_mem_nhds ((mem_interiorDomain.mp hv₀).2.1 i))).mono
        fun _ h ↦ le_of_lt h
    have hnorm_sq_bound : ∀ᶠ n in atTop,
        (u n).2 * (((Su n)⁻¹ • (u n).1.1) ⬝ᵥ ((Su n)⁻¹ • (u n).1.1)) ≤
          (C₁ + ((m : ℝ) - 1) * C₂ +
              ((m : ℝ) - 1) * M * Su n *
                |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1)| +
              Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1|) / (Su n) ^ 2 := by
      filter_upwards [hev_coeff_nonneg] with n hcoeff
      have hcore := core_inner_product_bound hm hv₀ (hu_mem n) hcoeff (hSu_pos n)
      have hAx_x_bound :
          -((m : ℝ) - 1) *
              (t n * Su n *
                (Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1))) ≤
            ((m : ℝ) - 1) * M * Su n *
              |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                ((Su n)⁻¹ • (u n).1.1)| := by
        have hneg_eq :
            -((m : ℝ) - 1) *
              (t n * Su n *
                (Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1))) =
            -(((m : ℝ) - 1) *
              (t n * Su n *
                (Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1)))) := by ring
        rw [hneg_eq]
        calc -(((m : ℝ) - 1) *
                (t n * Su n *
                  (Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                    ((Su n)⁻¹ • (u n).1.1))))
            ≤ |((m : ℝ) - 1) *
                (t n * Su n *
                  (Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                    ((Su n)⁻¹ • (u n).1.1)))| := neg_le_abs _
          _ = ((m : ℝ) - 1) * t n * Su n *
                |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1)| := by
                simp only [abs_mul, abs_of_nonneg hm1_nonneg, abs_of_nonneg (ht_nonneg n),
                  abs_of_nonneg (le_of_lt (hSu_pos n))]
                ring
          _ ≤ ((m : ℝ) - 1) * M * Su n *
                |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1)| := by
                have hSu_nn : 0 ≤ Su n := le_of_lt (hSu_pos n)
                have htm : ((m : ℝ) - 1) * t n ≤ ((m : ℝ) - 1) * M :=
                  mul_le_mul_of_nonneg_left (ht_le n) hm1_nonneg
                have htmS : ((m : ℝ) - 1) * t n * Su n ≤ ((m : ℝ) - 1) * M * Su n :=
                  mul_le_mul_of_nonneg_right htm hSu_nn
                exact mul_le_mul_of_nonneg_right htmS (abs_nonneg _)
      have hquad_bound :
          (u n).2 * (Su n) ^ 2 *
              (((Su n)⁻¹ • (u n).1.1) ⬝ᵥ ((Su n)⁻¹ • (u n).1.1)) ≤
            C₁ + ((m : ℝ) - 1) * C₂ +
              ((m : ℝ) - 1) * M * Su n *
                |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1)| +
              Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1| := by
        dsimp [t] at hAx_x_bound
        linarith [hcore, hAx_x_bound]
      have hSu_ne : Su n ≠ 0 := ne_of_gt (hSu_pos n)
      have hSu_sq_pos : 0 < (Su n) ^ 2 := sq_pos_of_pos (hSu_pos n)
      rw [le_div_iff₀ hSu_sq_pos]
      calc (u n).2 * (((Su n)⁻¹ • (u n).1.1) ⬝ᵥ ((Su n)⁻¹ • (u n).1.1)) * (Su n) ^ 2
          = (u n).2 * (Su n) ^ 2 *
              (((Su n)⁻¹ • (u n).1.1) ⬝ᵥ ((Su n)⁻¹ • (u n).1.1)) := by ring
        _ ≤ C₁ + ((m : ℝ) - 1) * C₂ +
              ((m : ℝ) - 1) * M * Su n *
                |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1)| +
              Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1| := hquad_bound
    have hdot_cont : Continuous (fun z : ι → ℝ ↦ z ⬝ᵥ z) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).mul (continuous_apply i))
    have hlhs_lim : Tendsto (fun n ↦
        (u n).2 * (((Su n)⁻¹ • (u n).1.1) ⬝ᵥ ((Su n)⁻¹ • (u n).1.1)))
        atTop (𝓝 (1 * (ξ ⬝ᵥ ξ))) :=
      hμ_one.mul (hdot_cont.continuousAt.tendsto.comp hξ_lim)
    have hform_lim : Tendsto (fun n ↦
        |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ ((Su n)⁻¹ • (u n).1.1)|)
        atTop (𝓝 |Complementarity.tensorMulVec A ξ ⬝ᵥ ξ|) := by
      have hc : Continuous (fun z : ι → ℝ ↦ Complementarity.tensorMulVec A z ⬝ᵥ z) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).comp (Complementarity.continuous_tensorMulVec_right A)).mul
            (continuous_apply i)
      exact continuous_abs.continuousAt.tendsto.comp (hc.continuousAt.tendsto.comp hξ_lim)
    have hxv0_lim : Tendsto (fun n ↦ |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1|)
        atTop (𝓝 |ξ ⬝ᵥ v₀.1|) := by
      have hc : Continuous (fun z : ι → ℝ ↦ z ⬝ᵥ v₀.1) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).mul continuous_const
      exact continuous_abs.continuousAt.tendsto.comp (hc.continuousAt.tendsto.comp hξ_lim)
    have hrhs_zero : Tendsto (fun n ↦
        (C₁ + ((m : ℝ) - 1) * C₂ +
            ((m : ℝ) - 1) * M * Su n *
              |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                ((Su n)⁻¹ • (u n).1.1)| +
            Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1|) / (Su n) ^ 2)
        atTop (𝓝 0) := by
      have hSu_sq_top : Tendsto (fun n ↦ (Su n) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hSu_top
      have hp1 : Tendsto (fun n ↦ (C₁ + ((m : ℝ) - 1) * C₂) / (Su n) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hSu_sq_top
      have hp2 : Tendsto (fun n ↦
          (((m : ℝ) - 1) * M * Su n *
            |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
              ((Su n)⁻¹ • (u n).1.1)|) / (Su n) ^ 2) atTop (𝓝 0) := by
        have hrew : ∀ n,
            (((m : ℝ) - 1) * M * Su n *
              |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                ((Su n)⁻¹ • (u n).1.1)|) / (Su n) ^ 2 =
            (((m : ℝ) - 1) * M *
              |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                ((Su n)⁻¹ • (u n).1.1)|) / Su n := fun n ↦ by
          have hSu_ne : Su n ≠ 0 := ne_of_gt (hSu_pos n)
          field_simp [hSu_ne]
        simp_rw [hrew]
        exact Tendsto.div_atTop (tendsto_const_nhds.mul hform_lim) hSu_top
      have hp3 : Tendsto (fun n ↦
          (Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1|) / (Su n) ^ 2) atTop (𝓝 0) := by
        have hrew : ∀ n, (Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1|) / (Su n) ^ 2 =
            |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1| / Su n := fun n ↦ by
          have hSu_ne : Su n ≠ 0 := ne_of_gt (hSu_pos n)
          field_simp [hSu_ne]
        simp_rw [hrew]
        exact Tendsto.div_atTop hxv0_lim hSu_top
      have hsum_rew : ∀ n,
          (C₁ + ((m : ℝ) - 1) * C₂ +
              ((m : ℝ) - 1) * M * Su n *
                |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                  ((Su n)⁻¹ • (u n).1.1)| +
              Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1|) / (Su n) ^ 2 =
          (C₁ + ((m : ℝ) - 1) * C₂) / (Su n) ^ 2 +
            (((m : ℝ) - 1) * M * Su n *
              |Complementarity.tensorMulVec A ((Su n)⁻¹ • (u n).1.1) ⬝ᵥ
                ((Su n)⁻¹ • (u n).1.1)|) / (Su n) ^ 2 +
            (Su n * |((Su n)⁻¹ • (u n).1.1) ⬝ᵥ v₀.1|) / (Su n) ^ 2 := fun n ↦ by ring
      simp_rw [hsum_rew]
      simpa using (hp1.add hp2).add hp3
    have hξ_dot_le : 1 * (ξ ⬝ᵥ ξ) ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_lim hrhs_zero hnorm_sq_bound
    have hξ_eq_zero : ξ = 0 := by
      ext i
      have hsq_le : ξ i ^ 2 ≤ 0 := by
        have hle_sum : ξ i ^ 2 ≤ ξ ⬝ᵥ ξ := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ξ j)) (Finset.mem_univ i)
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    exact hξ_ne_zero hξ_eq_zero
  · have ht1_not_bdd : ¬ Bornology.IsBounded (Set.range fun n ↦ t n + 1) := by
      intro hb
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
      apply ht_bdd
      refine ⟨max C 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hpos : 0 ≤ t n + 1 := by linarith [ht_nonneg n]
      have hle := hC _ ⟨n, rfl⟩
      rw [Real.norm_of_nonneg hpos] at hle
      linarith [le_max_left C 0]
    obtain ⟨χ, hχ_mono, ht1_top⟩ :=
      exists_subseq_tendsto_atTop_of_pos_not_isBounded
        (fun n ↦ by linarith [ht_nonneg n]) ht1_not_bdd
    have ht_top : Tendsto (fun k ↦ t (χ k)) atTop atTop := by
      have hsub : Tendsto (fun k ↦ (t (χ k) + 1) + (-1)) atTop atTop :=
        ht1_top.atTop_add tendsto_const_nhds
      simpa using hsub
    have hξ_sub : Tendsto (fun k ↦ (Su (χ k))⁻¹ • (u (χ k)).1.1) atTop (𝓝 ξ) :=
      hξ_lim.comp hχ_mono.tendsto_atTop
    have hSu_sub : Tendsto (fun k ↦ Su (χ k)) atTop atTop :=
      hSu_top.comp hχ_mono.tendsto_atTop
    have hSu_pow_sub : Tendsto (fun k ↦ (Su (χ k)) ^ (m - 1)) atTop atTop :=
      hSu_pow_top.comp hχ_mono.tendsto_atTop
    have ht_ev_pos : ∀ᶠ k in atTop, 0 < t (χ k) := ht_top.eventually (eventually_gt_atTop 0)
    have hinv_t_zero : Tendsto (fun k ↦ (t (χ k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht_top
    have h1μ_div_t : Tendsto (fun k ↦ (1 - (u (χ k)).2) * (t (χ k))⁻¹) atTop (𝓝 0) := by
      have hev : ∀ᶠ k in atTop, (1 - (u (χ k)).2) * (t (χ k))⁻¹ = ((Su (χ k)) ^ (m - 1))⁻¹ := by
        filter_upwards [ht_ev_pos] with k hk
        have ht_ne : t (χ k) ≠ 0 := ne_of_gt hk
        dsimp [t] at ht_ne ⊢
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul ht_ne), one_mul]
      exact (tendsto_inv_atTop_zero.comp hSu_pow_sub).congr' (hev.mono fun _ h ↦ h.symm)
    have hμ_div_t : Tendsto (fun k ↦ (u (χ k)).2 * (t (χ k))⁻¹) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_t_zero
        (fun k ↦ mul_nonneg
          (le_of_lt ((mem_homotopyZeroSet A q v₀ (u (χ k))).mp (hu_mem (χ k))).2.1.1)
          (inv_nonneg.mpr (ht_nonneg (χ k))))
        (fun k ↦ ?_)
      exact mul_le_of_le_one_left (inv_nonneg.mpr (ht_nonneg (χ k)))
        ((mem_homotopyZeroSet A q v₀ (u (χ k))).mp (hu_mem (χ k))).2.1.2
    have hw_div_t_lim : ∀ i : ι,
        Tendsto (fun k ↦ (t (χ k))⁻¹ * (u (χ k)).1.2.1 i) atTop
          (𝓝 (Complementarity.tensorMulVec A ξ i)) := by
      intro i
      have hAx_lim : Tendsto (fun k ↦
          Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) i)
          atTop (𝓝 (Complementarity.tensorMulVec A ξ i)) :=
        ((continuous_apply i).comp
          (Complementarity.continuous_tensorMulVec_right A)).continuousAt.tendsto.comp hξ_sub
      have hlim : Tendsto (fun k ↦
          Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) i +
            ((1 - (u (χ k)).2) * (t (χ k))⁻¹) * q i +
            ((u (χ k)).2 * (t (χ k))⁻¹) * v₀.2.1 i)
          atTop (𝓝 (Complementarity.tensorMulVec A ξ i + 0 * q i + 0 * v₀.2.1 i)) :=
        (hAx_lim.add (h1μ_div_t.mul tendsto_const_nhds)).add (hμ_div_t.mul tendsto_const_nhds)
      simp only [zero_mul, add_zero] at hlim
      have hev : ∀ᶠ k in atTop,
          (t (χ k))⁻¹ * (u (χ k)).1.2.1 i =
            Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) i +
              ((1 - (u (χ k)).2) * (t (χ k))⁻¹) * q i +
              ((u (χ k)).2 * (t (χ k))⁻¹) * v₀.2.1 i := by
        filter_upwards [ht_ev_pos] with k hk
        have ht_ne : t (χ k) ≠ 0 := ne_of_gt hk
        have hSu_ne : Su (χ k) ≠ 0 := ne_of_gt (hSu_pos (χ k))
        have h4 := ((homotopyFun_eq_zero_iff m A q (u (χ k)).1 v₀ (u (χ k)).2).mp
          ((mem_homotopyZeroSet A q v₀ (u (χ k))).mp (hu_mem (χ k))).2.2).2.2.2
        have hi := congrFun h4 i
        simp only [homotopyFun₄_apply, Pi.zero_apply] at hi
        have hscale : (1 - (u (χ k)).2) * Complementarity.tensorMulVec A (u (χ k)).1.1 i =
            t (χ k) * Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) i := by
          have hdecomp : (u (χ k)).1.1 = Su (χ k) • ((Su (χ k))⁻¹ • (u (χ k)).1.1) :=
            (smul_inv_smul₀ hSu_ne (u (χ k)).1.1).symm
          have hhom := Complementarity.tensorMulVec_smul hm_ge1 A (Su (χ k))
            ((Su (χ k))⁻¹ • (u (χ k)).1.1)
          have hvec : (1 - (u (χ k)).2) • Complementarity.tensorMulVec A (u (χ k)).1.1 =
              t (χ k) • Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) := by
            calc (1 - (u (χ k)).2) • Complementarity.tensorMulVec A (u (χ k)).1.1
                = (1 - (u (χ k)).2) •
                    Complementarity.tensorMulVec A
                      (Su (χ k) • ((Su (χ k))⁻¹ • (u (χ k)).1.1)) := by
                    conv_lhs => rw [hdecomp]
              _ = t (χ k) • Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) := by
                    rw [hhom, smul_smul]
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hvec i
        have hw_eq : (u (χ k)).1.2.1 i =
            t (χ k) * Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) i +
              (1 - (u (χ k)).2) * q i + (u (χ k)).2 * v₀.2.1 i := by
          linarith
        rw [hw_eq]
        field_simp [ht_ne]
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    have hAx_nonneg : ∀ i : ι, 0 ≤ (Complementarity.tensorMulVec A ξ + 0) i := by
      intro i
      rw [Pi.add_apply, Pi.zero_apply, add_zero]
      exact ge_of_tendsto' (hw_div_t_lim i) fun k ↦
        mul_nonneg (inv_nonneg.mpr (ht_nonneg (χ k)))
          (le_of_lt ((mem_interiorDomain.mp
            ((mem_homotopyZeroSet A q v₀ (u (χ k))).mp (hu_mem (χ k))).1).2.1 i))
    have hμ_sub : Tendsto (fun k ↦ (u (χ k)).2) atTop (𝓝 μbar) :=
      hμ_lim.comp hχ_mono.tendsto_atTop
    by_cases hμbar_lt : μbar < 1
    · have hcomp : ∀ i : ι, ξ i * (Complementarity.tensorMulVec A ξ + 0) i = 0 := by
        intro i
        rw [Pi.add_apply, Pi.zero_apply, add_zero]
        have hprod_lim : Tendsto (fun k ↦
            ((Su (χ k))⁻¹ * (u (χ k)).1.1 i) * ((t (χ k))⁻¹ * (u (χ k)).1.2.1 i))
            atTop (𝓝 (ξ i * Complementarity.tensorMulVec A ξ i)) :=
          ((continuous_apply i).continuousAt.tendsto.comp hξ_sub).mul (hw_div_t_lim i)
        have htS_top : Tendsto (fun k ↦ t (χ k) * Su (χ k)) atTop atTop :=
          ht_top.atTop_mul_atTop₀ hSu_sub
        have h1μ_lim : Tendsto (fun k ↦ 1 - (u (χ k)).2) atTop (𝓝 (1 - μbar)) :=
          tendsto_const_nhds.sub hμ_sub
        have hdenom_top : Tendsto (fun k ↦ (1 - (u (χ k)).2) * (t (χ k) * Su (χ k)))
            atTop atTop :=
          h1μ_lim.pos_mul_atTop (sub_pos.mpr hμbar_lt) htS_top
        have hupper_lim : Tendsto (fun k ↦
            (v₀.2.2.2 i * v₀.2.1 i) / ((1 - (u (χ k)).2) * (t (χ k) * Su (χ k))))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hdenom_top
        have hev_1μ : ∀ᶠ k in atTop, 0 < 1 - (u (χ k)).2 :=
          h1μ_lim.eventually (lt_mem_nhds (sub_pos.mpr hμbar_lt))
        have hev_le : ∀ᶠ k in atTop,
            ((Su (χ k))⁻¹ * (u (χ k)).1.1 i) * ((t (χ k))⁻¹ * (u (χ k)).1.2.1 i) ≤
              (v₀.2.2.2 i * v₀.2.1 i) / ((1 - (u (χ k)).2) * (t (χ k) * Su (χ k))) := by
          filter_upwards [ht_ev_pos, hev_1μ] with k hk h1μ_pos
          have ht_ne : t (χ k) ≠ 0 := ne_of_gt hk
          have hSu_ne : Su (χ k) ≠ 0 := ne_of_gt (hSu_pos (χ k))
          have h1μ_ne : 1 - (u (χ k)).2 ≠ 0 := ne_of_gt h1μ_pos
          obtain ⟨hdom_k, ⟨_, hμ_le1⟩, hzero⟩ :=
            (mem_homotopyZeroSet A q v₀ (u (χ k))).mp (hu_mem (χ k))
          have h3 := ((homotopyFun_eq_zero_iff m A q (u (χ k)).1 v₀ (u (χ k)).2).mp hzero).2.2.1
          have hi := congrFun h3 i
          simp only [homotopyFun₃_apply, Pi.zero_apply] at hi
          have hzw_nonneg : 0 ≤ (u (χ k)).1.2.2.2 i * (u (χ k)).1.2.1 i :=
            mul_nonneg (le_of_lt ((mem_interiorDomain.mp hdom_k).2.2.2 i))
              (le_of_lt ((mem_interiorDomain.mp hdom_k).2.1 i))
          have hv0_nonneg : 0 ≤ v₀.2.2.2 i * v₀.2.1 i :=
            mul_nonneg (le_of_lt ((mem_interiorDomain.mp hv₀).2.2.2 i))
              (le_of_lt ((mem_interiorDomain.mp hv₀).2.1 i))
          have hprod_le : (1 - (u (χ k)).2) * ((u (χ k)).1.1 i * (u (χ k)).1.2.1 i) ≤
              v₀.2.2.2 i * v₀.2.1 i := by
            nlinarith
          have hrew : ((Su (χ k))⁻¹ * (u (χ k)).1.1 i) * ((t (χ k))⁻¹ * (u (χ k)).1.2.1 i) =
              ((1 - (u (χ k)).2) * ((u (χ k)).1.1 i * (u (χ k)).1.2.1 i)) /
                ((1 - (u (χ k)).2) * (t (χ k) * Su (χ k))) := by
            field_simp [ht_ne, hSu_ne, h1μ_ne]
          rw [hrew]
          exact div_le_div_of_nonneg_right hprod_le
            (mul_nonneg (le_of_lt h1μ_pos) (mul_nonneg (le_of_lt hk) (le_of_lt (hSu_pos (χ k)))))
        have hle0 : ξ i * Complementarity.tensorMulVec A ξ i ≤ 0 :=
          le_of_tendsto_of_tendsto hprod_lim hupper_lim hev_le
        have hge0 : 0 ≤ ξ i * Complementarity.tensorMulVec A ξ i :=
          mul_nonneg (hξ_nonneg i) (by simpa using hAx_nonneg i)
        exact le_antisymm hle0 hge0
      have hsol : Complementarity.IsTCPSolution A 0 ξ :=
        Complementarity.isTCPSolution_iff.mpr ⟨hξ_nonneg, hAx_nonneg, hcomp⟩
      exact hξ_ne_zero (hR0 ξ hsol)
    · have hμbar_eq : μbar = 1 := le_antisymm hξμ_mem.2.2 (not_lt.mp hμbar_lt)
      have hμ_one' : Tendsto (fun k ↦ (u (χ k)).2) atTop (𝓝 1) := hμbar_eq ▸ hμ_sub
      have h1μ_zero' : Tendsto (fun k ↦ 1 - (u (χ k)).2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ 1 - (u (χ k)).2) atTop (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub hμ_one'
        simpa using h1
      have hev_coeff_nonneg : ∀ᶠ k in atTop,
          ∀ i : ι, 0 ≤ (1 - (u (χ k)).2) * q i + (u (χ k)).2 * v₀.2.1 i := by
        rw [eventually_all]
        intro i
        have hlim : Tendsto (fun k ↦ (1 - (u (χ k)).2) * q i + (u (χ k)).2 * v₀.2.1 i)
            atTop (𝓝 (0 * q i + 1 * v₀.2.1 i)) :=
          (h1μ_zero'.mul tendsto_const_nhds).add (hμ_one'.mul tendsto_const_nhds)
        rw [zero_mul, one_mul, zero_add] at hlim
        exact (hlim.eventually (lt_mem_nhds ((mem_interiorDomain.mp hv₀).2.1 i))).mono
          fun _ h ↦ le_of_lt h
      have hcore_ineq : ∀ᶠ k in atTop,
          ((m : ℝ) - 1) * (t (χ k) * Su (χ k)) *
              (Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
                ((Su (χ k))⁻¹ • (u (χ k)).1.1)) +
            (u (χ k)).2 * (Su (χ k)) ^ 2 *
              (((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ ((Su (χ k))⁻¹ • (u (χ k)).1.1)) ≤
            C₁ + ((m : ℝ) - 1) * C₂ +
              Su (χ k) * |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1| := by
        filter_upwards [hev_coeff_nonneg] with k hcoeff
        have hcore := core_inner_product_bound hm hv₀ (hu_mem (χ k)) hcoeff (hSu_pos (χ k))
        dsimp [t]
        simp only [mul_assoc] at hcore ⊢
        exact hcore
      have hform_lim : Tendsto (fun k ↦
          Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
            ((Su (χ k))⁻¹ • (u (χ k)).1.1))
          atTop (𝓝 (Complementarity.tensorMulVec A ξ ⬝ᵥ ξ)) := by
        have hc : Continuous (fun z : ι → ℝ ↦ Complementarity.tensorMulVec A z ⬝ᵥ z) :=
          continuous_finsetSum Finset.univ fun i _ ↦
            ((continuous_apply i).comp (Complementarity.continuous_tensorMulVec_right A)).mul
              (continuous_apply i)
        exact hc.continuousAt.tendsto.comp hξ_sub
      have hxv0_lim : Tendsto (fun k ↦ |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1|)
          atTop (𝓝 |ξ ⬝ᵥ v₀.1|) := by
        have hc : Continuous (fun z : ι → ℝ ↦ z ⬝ᵥ v₀.1) :=
          continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_apply i).mul continuous_const
        exact continuous_abs.continuousAt.tendsto.comp (hc.continuousAt.tendsto.comp hξ_sub)
      let r : ℕ → ℝ := fun k ↦ (1 - (u (χ k)).2) * (Su (χ k)) ^ (m - 2)
      have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦
        mul_nonneg (by linarith [((mem_homotopyZeroSet A q v₀ (u (χ k))).mp (hu_mem (χ k))).2.1.2])
          (pow_nonneg (le_of_lt (hSu_pos (χ k))) _)
      have ht_eq_rS : ∀ k, t (χ k) = r k * Su (χ k) := fun k ↦ by
        dsimp [t, r]
        have hpow : (Su (χ k)) ^ (m - 1) = (Su (χ k)) ^ (m - 2) * Su (χ k) := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
        rw [hpow]
        ring
      by_cases hr_bdd : BddAbove (Set.range r)
      · obtain ⟨M', hM'⟩ := hr_bdd
        have hM'_nonneg : 0 ≤ M' := (hr_nonneg 0).trans (hM' ⟨0, rfl⟩)
        have hr_le : ∀ k, r k ≤ M' := fun k ↦ hM' ⟨k, rfl⟩
        have hform_nonneg : 0 ≤ Complementarity.tensorMulVec A ξ ⬝ᵥ ξ :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (by simpa using hAx_nonneg i) (hξ_nonneg i)
        have hmax_lim : Tendsto (fun k ↦
            max (-(Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
              ((Su (χ k))⁻¹ • (u (χ k)).1.1))) 0)
            atTop (𝓝 0) := by
          have hlim : Tendsto (fun k ↦
              max (-(Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
                ((Su (χ k))⁻¹ • (u (χ k)).1.1))) 0)
              atTop (𝓝 (max (-(Complementarity.tensorMulVec A ξ ⬝ᵥ ξ)) 0)) :=
            (hform_lim.neg.max tendsto_const_nhds)
          have hmax0 : max (-(Complementarity.tensorMulVec A ξ ⬝ᵥ ξ)) 0 = 0 :=
            max_eq_right (by linarith)
          rwa [hmax0] at hlim
        have hsq_ev : ∀ᶠ k in atTop,
            (u (χ k)).2 * (((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ ((Su (χ k))⁻¹ • (u (χ k)).1.1)) ≤
              (C₁ + ((m : ℝ) - 1) * C₂) / (Su (χ k)) ^ 2 +
                ((m : ℝ) - 1) * M' *
                  max (-(Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
                    ((Su (χ k))⁻¹ • (u (χ k)).1.1))) 0 +
                |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1| / Su (χ k) := by
          filter_upwards [hcore_ineq] with k hk_ineq
          have hSu_ne : Su (χ k) ≠ 0 := ne_of_gt (hSu_pos (χ k))
          have hSu_sq_pos : 0 < (Su (χ k)) ^ 2 := sq_pos_of_pos (hSu_pos (χ k))
          let fk : ℝ := Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
            ((Su (χ k))⁻¹ • (u (χ k)).1.1)
          have hneg_fk : -(((m : ℝ) - 1) * (t (χ k) * Su (χ k)) * fk) ≤
              ((m : ℝ) - 1) * M' * (Su (χ k)) ^ 2 * max (-fk) 0 := by
            have h1 : -(((m : ℝ) - 1) * (t (χ k) * Su (χ k)) * fk) =
                ((m : ℝ) - 1) * r k * (Su (χ k)) ^ 2 * (-fk) := by
              rw [ht_eq_rS k]; ring
            rw [h1]
            have h2 : -fk ≤ max (-fk) 0 := le_max_left _ _
            have h3 : ((m : ℝ) - 1) * r k * (Su (χ k)) ^ 2 * (-fk) ≤
                ((m : ℝ) - 1) * r k * (Su (χ k)) ^ 2 * max (-fk) 0 :=
              mul_le_mul_of_nonneg_left h2
                (mul_nonneg (mul_nonneg hm1_nonneg (hr_nonneg k)) (le_of_lt hSu_sq_pos))
            have h4 : ((m : ℝ) - 1) * r k * (Su (χ k)) ^ 2 ≤
                ((m : ℝ) - 1) * M' * (Su (χ k)) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hr_le k) hm1_nonneg) (le_of_lt hSu_sq_pos)
            exact h3.trans (mul_le_mul_of_nonneg_right h4 (le_max_right _ _))
          have hmain : (u (χ k)).2 * (Su (χ k)) ^ 2 *
                (((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ ((Su (χ k))⁻¹ • (u (χ k)).1.1)) ≤
              C₁ + ((m : ℝ) - 1) * C₂ +
                ((m : ℝ) - 1) * M' * (Su (χ k)) ^ 2 * max (-fk) 0 +
                Su (χ k) * |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1| := by
            dsimp [fk] at hneg_fk
            linarith [hk_ineq, hneg_fk]
          have hdiv_all :
              ((u (χ k)).2 * (Su (χ k)) ^ 2 *
                (((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ ((Su (χ k))⁻¹ • (u (χ k)).1.1))) /
                (Su (χ k)) ^ 2 ≤
              (C₁ + ((m : ℝ) - 1) * C₂ +
                ((m : ℝ) - 1) * M' * (Su (χ k)) ^ 2 * max (-fk) 0 +
                Su (χ k) * |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1|) / (Su (χ k)) ^ 2 :=
            div_le_div_of_nonneg_right hmain (le_of_lt hSu_sq_pos)
          have hrew_l :
              ((u (χ k)).2 * (Su (χ k)) ^ 2 *
                (((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ ((Su (χ k))⁻¹ • (u (χ k)).1.1))) /
                (Su (χ k)) ^ 2 =
              (u (χ k)).2 * (((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ ((Su (χ k))⁻¹ • (u (χ k)).1.1)) := by
            field_simp [hSu_ne]
          have hrew_r :
              (C₁ + ((m : ℝ) - 1) * C₂ +
                ((m : ℝ) - 1) * M' * (Su (χ k)) ^ 2 * max (-fk) 0 +
                Su (χ k) * |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1|) / (Su (χ k)) ^ 2 =
              (C₁ + ((m : ℝ) - 1) * C₂) / (Su (χ k)) ^ 2 +
                ((m : ℝ) - 1) * M' * max (-fk) 0 +
                |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1| / Su (χ k) := by
            field_simp [hSu_ne]
          rw [hrew_l, hrew_r] at hdiv_all
          exact hdiv_all
        have hdot_cont : Continuous (fun z : ι → ℝ ↦ z ⬝ᵥ z) :=
          continuous_finsetSum Finset.univ fun i _ ↦
            ((continuous_apply i).mul (continuous_apply i))
        have hlhs_lim : Tendsto (fun k ↦
            (u (χ k)).2 * (((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ ((Su (χ k))⁻¹ • (u (χ k)).1.1)))
            atTop (𝓝 (1 * (ξ ⬝ᵥ ξ))) :=
          hμ_one'.mul (hdot_cont.continuousAt.tendsto.comp hξ_sub)
        have hSu_sq_sub : Tendsto (fun k ↦ (Su (χ k)) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hSu_sub
        have hrhs_lim : Tendsto (fun k ↦
            (C₁ + ((m : ℝ) - 1) * C₂) / (Su (χ k)) ^ 2 +
              ((m : ℝ) - 1) * M' *
                max (-(Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
                  ((Su (χ k))⁻¹ • (u (χ k)).1.1))) 0 +
              |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1| / Su (χ k))
            atTop (𝓝 0) := by
          have hp1 : Tendsto (fun k ↦ (C₁ + ((m : ℝ) - 1) * C₂) / (Su (χ k)) ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hSu_sq_sub
          have hp2 : Tendsto (fun k ↦
              ((m : ℝ) - 1) * M' *
                max (-(Complementarity.tensorMulVec A ((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ
                  ((Su (χ k))⁻¹ • (u (χ k)).1.1))) 0) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul hmax_lim
          have hp3 : Tendsto (fun k ↦ |((Su (χ k))⁻¹ • (u (χ k)).1.1) ⬝ᵥ v₀.1| / Su (χ k))
              atTop (𝓝 0) :=
            Tendsto.div_atTop hxv0_lim hSu_sub
          simpa using (hp1.add hp2).add hp3
        have hξ_dot_le : 1 * (ξ ⬝ᵥ ξ) ≤ 0 :=
          le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hsq_ev
        have hξ_eq_zero : ξ = 0 := by
          ext i
          have hsq_le : ξ i ^ 2 ≤ 0 := by
            have hle_sum : ξ i ^ 2 ≤ ξ ⬝ᵥ ξ := by
              simp only [dotProduct, sq]
              exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ξ j)) (Finset.mem_univ i)
            linarith
          exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
        exact hξ_ne_zero hξ_eq_zero
      · have hr1_not_bdd : ¬ Bornology.IsBounded (Set.range fun k ↦ r k + 1) := by
          intro hb
          obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
          apply hr_bdd
          refine ⟨max C 0, ?_⟩
          rintro _ ⟨k, rfl⟩
          have hpos : 0 ≤ r k + 1 := by linarith [hr_nonneg k]
          have hle := hC _ ⟨k, rfl⟩
          rw [Real.norm_of_nonneg hpos] at hle
          linarith [le_max_left C 0]
        obtain ⟨σ, hσ_mono, hr1_top⟩ :=
          exists_subseq_tendsto_atTop_of_pos_not_isBounded
            (fun k ↦ by linarith [hr_nonneg k]) hr1_not_bdd
        have hr_top : Tendsto (fun j ↦ r (σ j)) atTop atTop := by
          have hsub : Tendsto (fun j ↦ (r (σ j) + 1) + (-1)) atTop atTop :=
            hr1_top.atTop_add tendsto_const_nhds
          simpa using hsub
        have ht_sub : Tendsto (fun j ↦ t (χ (σ j))) atTop atTop :=
          ht_top.comp hσ_mono.tendsto_atTop
        have hSu_sub2 : Tendsto (fun j ↦ Su (χ (σ j))) atTop atTop :=
          hSu_sub.comp hσ_mono.tendsto_atTop
        have htS_top2 : Tendsto (fun j ↦ t (χ (σ j)) * Su (χ (σ j))) atTop atTop :=
          ht_sub.atTop_mul_atTop₀ hSu_sub2
        have hform_lim2 : Tendsto (fun j ↦
            Complementarity.tensorMulVec A ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ
              ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1))
            atTop (𝓝 (Complementarity.tensorMulVec A ξ ⬝ᵥ ξ)) :=
          hform_lim.comp hσ_mono.tendsto_atTop
        have hxv0_lim2 : Tendsto (fun j ↦
            |((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ v₀.1|)
            atTop (𝓝 |ξ ⬝ᵥ v₀.1|) :=
          hxv0_lim.comp hσ_mono.tendsto_atTop
        have hcore_sub : ∀ᶠ j in atTop,
            ((m : ℝ) - 1) * (t (χ (σ j)) * Su (χ (σ j))) *
                (Complementarity.tensorMulVec A ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ
                  ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1)) ≤
              C₁ + ((m : ℝ) - 1) * C₂ +
                Su (χ (σ j)) * |((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ v₀.1| := by
          filter_upwards [hσ_mono.tendsto_atTop.eventually hcore_ineq] with j hj
          have hxx_nonneg : 0 ≤ (u (χ (σ j))).2 * (Su (χ (σ j))) ^ 2 *
              (((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ
                ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1)) := by
            refine mul_nonneg
              (mul_nonneg (le_of_lt ((mem_homotopyZeroSet A q v₀ (u (χ (σ j)))).mp
                (hu_mem (χ (σ j)))).2.1.1) (sq_nonneg _)) ?_
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
          linarith
        have ht_ev_pos2 : ∀ᶠ j in atTop, 0 < t (χ (σ j)) :=
          ht_sub.eventually (eventually_gt_atTop 0)
        have hform_ev : ∀ᶠ j in atTop,
            ((m : ℝ) - 1) *
                (Complementarity.tensorMulVec A ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ
                  ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1)) ≤
              (C₁ + ((m : ℝ) - 1) * C₂) / (t (χ (σ j)) * Su (χ (σ j))) +
                |((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ v₀.1| / t (χ (σ j)) := by
          filter_upwards [hcore_sub, ht_ev_pos2] with j hj htj
          have htj_ne : t (χ (σ j)) ≠ 0 := ne_of_gt htj
          have hSj_ne : Su (χ (σ j)) ≠ 0 := ne_of_gt (hSu_pos (χ (σ j)))
          have hden_pos : 0 < t (χ (σ j)) * Su (χ (σ j)) :=
            mul_pos htj (hSu_pos (χ (σ j)))
          have hdiv := div_le_div_of_nonneg_right hj (le_of_lt hden_pos)
          have hrew_l :
              (((m : ℝ) - 1) * (t (χ (σ j)) * Su (χ (σ j))) *
                (Complementarity.tensorMulVec A ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ
                  ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1))) /
                (t (χ (σ j)) * Su (χ (σ j))) =
              ((m : ℝ) - 1) *
                (Complementarity.tensorMulVec A ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ
                  ((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1)) := by
            field_simp [htj_ne, hSj_ne]
          have hrew_r :
              (C₁ + ((m : ℝ) - 1) * C₂ +
                Su (χ (σ j)) * |((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ v₀.1|) /
                (t (χ (σ j)) * Su (χ (σ j))) =
              (C₁ + ((m : ℝ) - 1) * C₂) / (t (χ (σ j)) * Su (χ (σ j))) +
                |((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ v₀.1| / t (χ (σ j)) := by
            field_simp [htj_ne, hSj_ne]
          rw [hrew_l, hrew_r] at hdiv
          exact hdiv
        have hrhs_zero2 : Tendsto (fun j ↦
            (C₁ + ((m : ℝ) - 1) * C₂) / (t (χ (σ j)) * Su (χ (σ j))) +
              |((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ v₀.1| / t (χ (σ j)))
            atTop (𝓝 0) := by
          have hp1 : Tendsto (fun j ↦
              (C₁ + ((m : ℝ) - 1) * C₂) / (t (χ (σ j)) * Su (χ (σ j)))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop htS_top2
          have hp2 : Tendsto (fun j ↦
              |((Su (χ (σ j)))⁻¹ • (u (χ (σ j))).1.1) ⬝ᵥ v₀.1| / t (χ (σ j))) atTop (𝓝 0) :=
            Tendsto.div_atTop hxv0_lim2 ht_sub
          simpa using hp1.add hp2
        have hform_le0 : ((m : ℝ) - 1) * (Complementarity.tensorMulVec A ξ ⬝ᵥ ξ) ≤ 0 :=
          le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hform_lim2) hrhs_zero2 hform_ev
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          linarith
        have hdot_le0 : Complementarity.tensorMulVec A ξ ⬝ᵥ ξ ≤ 0 :=
          nonpos_of_mul_nonpos_right hform_le0 hm1_pos
        have hdot_ge0 : 0 ≤ Complementarity.tensorMulVec A ξ ⬝ᵥ ξ :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (by simpa using hAx_nonneg i) (hξ_nonneg i)
        have hdot_eq0 : ∑ i : ι, (Complementarity.tensorMulVec A ξ + 0) i * ξ i = 0 := by
          simpa [dotProduct] using le_antisymm hdot_le0 hdot_ge0
        have hcomp : ∀ i : ι, ξ i * (Complementarity.tensorMulVec A ξ + 0) i = 0 := by
          intro i
          have hall := (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ ↦ mul_nonneg (hAx_nonneg j) (hξ_nonneg j))).mp hdot_eq0 i
            (Finset.mem_univ i)
          linarith
        have hsol : Complementarity.IsTCPSolution A 0 ξ :=
          Complementarity.isTCPSolution_iff.mpr ⟨hξ_nonneg, hAx_nonneg, hcomp⟩
        exact hξ_ne_zero (hR0 ξ hsol)

/-- **Repaired global boundedness under `IsR0Tensor` and slack boundedness**: for `2 ≤ m`,
`v₀ ∈ interiorDomain ι`, an `R₀`-tensor `A`, and slack boundedness (`x^k` bounded implies `z₂^k`
bounded along sequences in `homotopyZeroSet A q v₀`), the zero locus `homotopyZeroSet A q v₀` is
bounded. -/
theorem bounded_homotopyZeroSet_of_isR0Tensor {m : ℕ} (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    (hR0 : Complementarity.IsR0Tensor A)
    (hslacks : ∀ s : ℕ → StateSpace ι × ℝ,
      (∀ k, s k ∈ homotopyZeroSet A q v₀) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2)) :
    Bornology.IsBounded (homotopyZeroSet A q v₀) :=
  bounded_subset_homotopyZeroSet_of_isR0Tensor hm hv₀ hR0 Subset.rfl hslacks

/-- **Repaired global boundedness of the homotopy curve**: for `2 ≤ m`, `v₀ ∈ interiorDomain ι`,
an `R₀`-tensor `A`, and slack boundedness along sequences in `homotopyCurve A q v₀`, the
connected homotopy curve `homotopyCurve A q v₀` is bounded. -/
theorem bounded_homotopyCurve_of_isR0Tensor {m : ℕ} (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    (hR0 : Complementarity.IsR0Tensor A)
    (hslacks : ∀ s : ℕ → StateSpace ι × ℝ,
      (∀ k, s k ∈ homotopyCurve A q v₀) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2)) :
    Bornology.IsBounded (homotopyCurve A q v₀) :=
  bounded_subset_homotopyZeroSet_of_isR0Tensor hm hv₀ hR0
    (homotopyCurve_subset_homotopyZeroSet A q v₀) hslacks

section NonVacuityWitness

/-- Open neighborhood of `(1, 1, 1, 1)` inside `interiorDomain (Fin 2)` with coordinates in
`(31 / 32, 33 / 32)`. -/
def idTensorWitnessBox : Set (StateSpace (Fin 2)) :=
  {v | ∀ i : Fin 2,
    v.1 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
    v.2.1 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
    v.2.2.1 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
    v.2.2.2 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)}

/-- `idTensorWitnessBox` is open in `StateSpace (Fin 2)`. -/
theorem isOpen_idTensorWitnessBox : IsOpen idTensorWitnessBox := by
  have hpi : ∀ p : StateSpace (Fin 2) → (Fin 2 → ℝ), Continuous p →
      IsOpen {v : StateSpace (Fin 2) | ∀ i : Fin 2, p v i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)} := by
    intro p hp
    have heq : {v : StateSpace (Fin 2) | ∀ i : Fin 2, p v i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)} =
        ⋂ i : Fin 2, (fun v ↦ p v i) ⁻¹' Set.Ioo (31 / 32 : ℝ) (33 / 32) := by
      ext v; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage ((continuous_apply i).comp hp)
  have hbox : idTensorWitnessBox =
      {v : StateSpace (Fin 2) | ∀ i : Fin 2, v.1 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)} ∩
      {v : StateSpace (Fin 2) | ∀ i : Fin 2, v.2.1 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)} ∩
      {v : StateSpace (Fin 2) | ∀ i : Fin 2, v.2.2.1 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)} ∩
      {v : StateSpace (Fin 2) | ∀ i : Fin 2, v.2.2.2 i ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)} := by
    ext v; simp [idTensorWitnessBox, forall_and, and_assoc]
  rw [hbox]
  exact (((hpi _ continuous_fst).inter (hpi _ (continuous_fst.comp continuous_snd))).inter
    (hpi _ (continuous_fst.comp (continuous_snd.comp continuous_snd)))).inter
    (hpi _ (continuous_snd.comp (continuous_snd.comp continuous_snd)))

/-- `(1, 1, 1, 1)` belongs to `idTensorWitnessBox`. -/
theorem ones_mem_idTensorWitnessBox :
    (fun _ : Fin 2 ↦ (1 : ℝ), fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1) ∈ idTensorWitnessBox := by
  intro _
  norm_num

/-- Every point of `idTensorWitnessBox` lies in `interiorDomain (Fin 2)`. -/
theorem idTensorWitnessBox_subset_interiorDomain :
    idTensorWitnessBox ⊆ interiorDomain (Fin 2) := by
  intro v hv
  rw [mem_interiorDomain]
  exact ⟨fun i ↦ by linarith [(hv i).1.1], fun i ↦ by linarith [(hv i).2.1.1],
    fun i ↦ by linarith [(hv i).2.2.1.1], fun i ↦ by linarith [(hv i).2.2.2.1]⟩

private lemma idTensor_fin2_eqs {v₀ : StateSpace (Fin 2)}
    {p : StateSpace (Fin 2) × ℝ}
    (hp : p ∈ homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀) :
    ∀ i : Fin 2,
      (0 < p.1.1 i ∧ 0 < p.1.2.1 i ∧ 0 < p.1.2.2.1 i ∧ 0 < p.1.2.2.2 i ∧
        0 < p.2 ∧ p.2 ≤ 1) ∧
      ((1 - p.2) * (p.1.2.1 i - p.1.2.2.1 i + (p.1.1 i - p.1.2.2.2 i)) +
        p.2 * (p.1.1 i - v₀.1 i) = 0) ∧
      (p.1.2.2.1 i * p.1.1 i = p.2 * (v₀.2.2.1 i * v₀.1 i)) ∧
      (p.1.2.2.2 i * p.1.2.1 i + (1 - p.2) * (p.1.1 i * p.1.2.1 i) =
        p.2 * (v₀.2.2.2 i * v₀.2.1 i)) ∧
      (p.1.2.1 i = (1 - p.2) * (p.1.1 i - 1) + p.2 * v₀.2.1 i) := by
  intro i
  obtain ⟨hv_int, hμ, hzero⟩ :=
    (mem_homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀ p).mp hp
  rcases mem_interiorDomain.mp hv_int with ⟨hx, hw, hz1, hz2⟩
  have h0 :=
    (homotopyFun_eq_zero_iff 2 (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1)
      p.1 v₀ p.2).mp hzero
  have hid_sym : Complementarity.partialSymmetrize (Complementarity.idTensor 2 (Fin 2)) =
      Complementarity.idTensor 2 (Fin 2) := by
    refine Complementarity.partialSymmetrize_of_perm_invariant fun σ α ↦ ?_
    simp only [Complementarity.idTensor_apply, show (0 : ℕ) < 2 by decide, ↓reduceDIte]
    have hiff : (∀ j : Fin 2, α (σ j) = α (σ ⟨0, by decide⟩)) ↔
        (∀ j : Fin 2, α j = α ⟨0, by decide⟩) :=
      ⟨fun h j ↦ by
          have h1 := h (σ.symm j)
          have h2 := h (σ.symm ⟨0, by decide⟩)
          simp only [Equiv.apply_symm_apply] at h1 h2
          exact h1.trans h2.symm,
        fun h j ↦ (h (σ j)).trans (h (σ ⟨0, by decide⟩)).symm⟩
    simp only [Function.comp_apply, hiff]
  have hmat1 :
      Complementarity.tensorMulMat
        (Complementarity.partialSymmetrize (Complementarity.idTensor 2 (Fin 2))) p.1.1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hid_sym, Complementarity.tensorMulMat_two]
    ext a b
    rw [Complementarity.matrixOfTensor_apply, Complementarity.idTensor_apply_of_pos (by decide),
      Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp [Fin.forall_fin_two]
  refine ⟨⟨hx i, hw i, hz1 i, hz2 i, hμ.1, hμ.2⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := congrFun h0.1 i
    simp only [homotopyFun₁_apply, hmat1, Matrix.transpose_one, Matrix.one_mulVec, Pi.sub_apply,
      Nat.cast_ofNat, Pi.zero_apply] at h1
    linarith only [h1]
  · have h2 := congrFun h0.2.1 i
    simp only [homotopyFun₂_apply, Pi.zero_apply] at h2
    linarith only [h2]
  · have h3 := congrFun h0.2.2.1 i
    simp only [homotopyFun₃_apply, Pi.zero_apply] at h3
    linarith only [h3]
  · have h4 := congrFun h0.2.2.2 i
    simp only [homotopyFun₄_apply, Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 2),
      Nat.reduceSub, pow_one, Pi.zero_apply] at h4
    linarith only [h4]

/-- For `v₀ ∈ idTensorWitnessBox`, every `(v, μ)` in the zero set of `idTensor 2 (Fin 2)` with
`q = -1` satisfies `z₂ i ≤ 4 * (x i + w i) + 4` and `1 / 32 ≤ z₂ i`. -/
theorem idTensorWitnessBox_z2_bounds {v₀ : StateSpace (Fin 2)} (hv₀ : v₀ ∈ idTensorWitnessBox)
    {p : StateSpace (Fin 2) × ℝ}
    (hp : p ∈ homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀)
    (i : Fin 2) :
    (1 / 32 : ℝ) ≤ p.1.2.2.2 i ∧ p.1.2.2.2 i ≤ 4 * (p.1.1 i + p.1.2.1 i) + 4 := by
  rcases hv₀ i with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hw0_lo, hw0_hi⟩, ⟨hz10_lo, hz10_hi⟩, ⟨hz20_lo, hz20_hi⟩⟩
  rcases idTensor_fin2_eqs hp i with
    ⟨⟨hx_pos, hw_pos, hz1_pos, hz2_pos, hμ_pos, hμ_le1⟩, heq1, heq2, heq3, heq4⟩
  set x : ℝ := p.1.1 i
  set w : ℝ := p.1.2.1 i
  set z₁ : ℝ := p.1.2.2.1 i
  set z₂ : ℝ := p.1.2.2.2 i
  set μ : ℝ := p.2
  have hx0_lo' : (31 / 32 : ℝ) < v₀.1 i := hx0_lo
  have hx0_hi' : v₀.1 i < (33 / 32 : ℝ) := hx0_hi
  have hw0_lo' : (31 / 32 : ℝ) < v₀.2.1 i := hw0_lo
  have hw0_hi' : v₀.2.1 i < (33 / 32 : ℝ) := hw0_hi
  have hz10_hi' : v₀.2.2.1 i < (33 / 32 : ℝ) := hz10_hi
  have hz20_lo' : (31 / 32 : ℝ) < v₀.2.2.2 i := hz20_lo
  have hz20_hi' : v₀.2.2.2 i < (33 / 32 : ℝ) := hz20_hi
  have hz10_pos : (0 : ℝ) < v₀.2.2.1 i := by linarith only [hz10_lo]
  have hx0_pos : (0 : ℝ) < v₀.1 i := by linarith only [hx0_lo']
  have hz20_pos : (0 : ℝ) < v₀.2.2.2 i := by linarith only [hz20_lo']
  have hw0_pos : (0 : ℝ) < v₀.2.1 i := by linarith only [hw0_lo']
  set a : ℝ := v₀.2.2.1 i * v₀.1 i
  set b : ℝ := v₀.2.2.2 i * v₀.2.1 i
  have ha_lo : (961 / 1024 : ℝ) < a := by
    dsimp [a]; nlinarith only [hz10_lo, hx0_lo', hz10_pos, hx0_pos]
  have ha_hi : a < (1089 / 1024 : ℝ) := by
    dsimp [a]; nlinarith only [hz10_hi', hx0_hi', hz10_pos, hx0_pos]
  have hb_lo : (961 / 1024 : ℝ) < b := by
    dsimp [b]; nlinarith only [hz20_lo', hw0_lo', hz20_pos, hw0_pos]
  have hb_hi : b < (1089 / 1024 : ℝ) := by
    dsimp [b]; nlinarith only [hz20_hi', hw0_hi', hz20_pos, hw0_pos]
  have heq1' : (1 - μ) * z₂ = x - μ * v₀.1 i + (1 - μ) * (w - z₁) := by
    linarith only [heq1]
  refine ⟨?_, ?_⟩
  · by_cases hμ1 : μ = 1
    · rw [hμ1] at heq3 heq4
      have hw_eq : w = v₀.2.1 i := by linarith only [heq4]
      rw [hw_eq] at heq3
      have hz2_eq : z₂ = v₀.2.2.2 i :=
        mul_right_cancel₀ hw0_pos.ne' (by linarith only [heq3])
      linarith only [hz2_eq, hz20_lo']
    · have hμ_lt1 : μ < 1 := lt_of_le_of_ne hμ_le1 hμ1
      have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1
      by_cases hμ_small : μ ≤ 1 / 8
      · have hwx : (191 / 256 : ℝ) < (1 - μ) * x := by
          nlinarith only [hw_pos, hμ_pos, hμ_small, hw0_hi', heq4]
        have hx_le : (1 - μ) * x ≤ x := by nlinarith only [hμ_pos, hx_pos]
        have hx_gt : (191 / 256 : ℝ) < x := lt_of_lt_of_le hwx hx_le
        have hzx_lt : z₁ * x < (1089 / 8192 : ℝ) := by
          nlinarith only [heq2, hμ_pos, hμ_small, ha_hi]
        have hz1_mul : (191 / 256 : ℝ) * z₁ < z₁ * x := by
          nlinarith only [hx_gt, hz1_pos]
        have hz1_lt : z₁ < (3 / 16 : ℝ) := by
          linarith only [hzx_lt, hz1_mul]
        have hmul_gt : (1 / 32 : ℝ) < (1 - μ) * z₂ := by
          nlinarith only [heq1', hx_gt, hμ_pos, hμ_small, hx0_hi', hw_pos, hz1_lt, h1μ_pos]
        have h1μz_le : (1 - μ) * z₂ ≤ z₂ := by nlinarith only [hμ_pos, hz2_pos]
        linarith only [hmul_gt, h1μz_le]
      · push Not at hμ_small
        by_cases hx_le1 : x ≤ 1
        · have hw_le : w ≤ μ * v₀.2.1 i := by
            nlinarith only [h1μ_pos, hx_le1, heq4]
          have hmul_le : (z₂ + (1 - μ) * x) * w ≤ (z₂ + (1 - μ) * x) * (μ * v₀.2.1 i) :=
            mul_le_mul_of_nonneg_left hw_le (by nlinarith only [hz2_pos, h1μ_pos, hx_pos])
          have hμb_le : μ * (v₀.2.2.2 i * v₀.2.1 i) ≤ (z₂ + (1 - μ) * x) * (μ * v₀.2.1 i) := by
            nlinarith only [heq3, hmul_le]
          have hsum_ge : v₀.2.2.2 i ≤ z₂ + (1 - μ) * x := by
            have hμb' : v₀.2.2.2 i * (μ * v₀.2.1 i) ≤ (z₂ + (1 - μ) * x) * (μ * v₀.2.1 i) := by
              linarith only [hμb_le]
            exact le_of_mul_le_mul_right hμb' (mul_pos hμ_pos hw0_pos)
          have h1μx_lt : (1 - μ) * x < (7 / 8 : ℝ) := by
            nlinarith only [hμ_small, h1μ_pos, hx_pos, hx_le1]
          linarith only [hz20_lo', hsum_ge, h1μx_lt]
        · push Not at hx_le1
          by_cases hμ_34 : μ ≤ 3 / 4
          · have hw_ge : μ * v₀.2.1 i ≤ w := by
              nlinarith only [h1μ_pos, hx_le1, heq4]
            have hz1_le : z₁ ≤ μ * a := by
              nlinarith only [heq2, hx_le1, hz1_pos]
            have h1μ_w_z1 : (1 - μ) * μ * (v₀.2.1 i - a) ≤ (1 - μ) * (w - z₁) := by
              nlinarith only [h1μ_pos, hw_ge, hz1_le]
            have hprod_bound : -(1 / 10 : ℝ) < (1 - μ) * μ * (v₀.2.1 i - a) := by
              have h4 : (1 - μ) * μ ≤ 1 / 4 := by nlinarith only [sq_nonneg (μ - 1 / 2)]
              have hdiff : -(97 / 1024 : ℝ) < v₀.2.1 i - a := by
                linarith only [hw0_lo', ha_hi]
              have h1 : -(97 / 1024 : ℝ) * ((1 - μ) * μ) < (1 - μ) * μ * (v₀.2.1 i - a) := by
                nlinarith only [hdiff, mul_pos h1μ_pos hμ_pos]
              have h2 : -(97 / 4096 : ℝ) ≤ -(97 / 1024 : ℝ) * ((1 - μ) * μ) := by
                linarith only [h4]
              linarith only [h1, h2]
            have hx_sub_gt : (29 / 128 : ℝ) < x - μ * v₀.1 i := by
              nlinarith only [hx_le1, hμ_pos, hμ_34, hx0_hi']
            have hmul_gt : (1 / 32 : ℝ) < (1 - μ) * z₂ := by
              linarith only [heq1', h1μ_w_z1, hprod_bound, hx_sub_gt]
            have h1μz_le : (1 - μ) * z₂ ≤ z₂ := by nlinarith only [hμ_pos, hz2_pos]
            linarith only [hmul_gt, h1μz_le]
          · push Not at hμ_34
            by_cases hx_32 : x < 3 / 2
            · have hw_lt : w < (37 / 32 : ℝ) := by
                nlinarith only [heq4, h1μ_pos, hx_le1, hx_32, hμ_34, hμ_le1, hw0_hi']
              have hmul_gt :
                  (3 / 4 : ℝ) * (961 / 1024 : ℝ) < (z₂ + (1 - μ) * x) * (37 / 32) := by
                have h1 : (z₂ + (1 - μ) * x) * w < (z₂ + (1 - μ) * x) * (37 / 32) :=
                  mul_lt_mul_of_pos_left hw_lt (by nlinarith only [hz2_pos, h1μ_pos, hx_pos])
                have h2 : (3 / 4 : ℝ) * (961 / 1024 : ℝ) < μ * b := by
                  nlinarith only [hμ_34, hb_lo]
                linarith only [heq3, h1, h2]
              have h1μx_lt : (1 - μ) * x < (3 / 8 : ℝ) := by
                nlinarith only [hμ_34, h1μ_pos, hx_pos, hx_32]
              nlinarith only [hmul_gt, h1μx_lt]
            · push Not at hx_32
              have hz1_lt : z₁ < (3 / 4 : ℝ) := by
                have ha_pos : (0 : ℝ) < a := by linarith only [ha_lo]
                have hμa_lt : μ * a < (1089 / 1024 : ℝ) := by
                  nlinarith only [hμ_pos, hμ_le1, ha_hi, ha_pos]
                have hzx_ge : (3 / 2 : ℝ) * z₁ ≤ z₁ * x := by nlinarith only [hx_32, hz1_pos]
                linarith only [heq2, hμa_lt, hzx_ge]
              have hw_nn : 0 ≤ (1 - μ) * w := mul_nonneg (le_of_lt h1μ_pos) (le_of_lt hw_pos)
              have hmul_gt : (9 / 32 : ℝ) < (1 - μ) * z₂ := by
                nlinarith only
                  [heq1', hx_32, hμ_le1, hμ_pos, hx0_hi', hw_nn, h1μ_pos, hμ_34, hz1_lt]
              have h1μz_le : (1 - μ) * z₂ ≤ z₂ := by nlinarith only [hμ_pos, hz2_pos]
              linarith only [hmul_gt, h1μz_le]
  · by_cases hμ_34 : μ ≤ 3 / 4
    · have h1μ_ge : (1 / 4 : ℝ) ≤ 1 - μ := by linarith only [hμ_34]
      have hmul_le : (1 - μ) * z₂ ≤ x + w := by
        nlinarith only [heq1', hμ_pos, hμ_le1, hx0_pos, hz1_pos, hw_pos]
      nlinarith only [h1μ_ge, hmul_le, hz2_pos]
    · push Not at hμ_34
      have hw_ge : (1 / 3 : ℝ) < w := by
        nlinarith only [heq4, hμ_34, hμ_le1, hx_pos, hw0_lo']
      have hzw_le : z₂ * w ≤ (4 / 3 : ℝ) := by
        have hxw_nn : 0 ≤ (1 - μ) * (x * w) :=
          mul_nonneg (sub_nonneg.mpr hμ_le1) (mul_nonneg hx_pos.le hw_pos.le)
        have hb_pos : (0 : ℝ) < b := by linarith only [hb_lo]
        have hμb_le : μ * b ≤ (4 / 3 : ℝ) := by nlinarith only [hμ_pos, hμ_le1, hb_hi, hb_pos]
        linarith only [heq3, hxw_nn, hμb_le]
      have hz2_le4 : z₂ ≤ 4 := by nlinarith only [hw_ge, hzw_le, hz2_pos]
      linarith only [hz2_le4, hx_pos, hw_pos]

/-- **Non-vacuity witness for `GlobalBoundedness`**: for `m = 2`, `ι = Fin 2`,
`A = Complementarity.idTensor 2 (Fin 2)` (an `R₀`-tensor), `q = -1`, and any
`v₀ ∈ idTensorWitnessBox` (in particular `(1, 1, 1, 1)`), slack boundedness holds and both
`homotopyZeroSet A q v₀` and `homotopyCurve A q v₀` are bounded. -/
theorem isBounded_homotopyZeroSet_idTensor_fin2 {v₀ : StateSpace (Fin 2)}
    (hv₀ : v₀ ∈ idTensorWitnessBox) :
    Bornology.IsBounded
        (homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀) ∧
      Bornology.IsBounded
        (homotopyCurve (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀) := by
  have hv₀_int : v₀ ∈ interiorDomain (Fin 2) := idTensorWitnessBox_subset_interiorDomain hv₀
  have hR0 : Complementarity.IsR0Tensor (Complementarity.idTensor 2 (Fin 2)) :=
    Complementarity.isR0Tensor_idTensor (by decide : 2 ≤ 2)
  have hslacks :
      ∀ s : ℕ → StateSpace (Fin 2) × ℝ,
        (∀ k, s k ∈ homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀) →
        Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) →
        Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2) := by
    intro s hs hx
    have hw := bounded_w_of_bounded_x hs hx
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
    obtain ⟨Cw, hCw⟩ := isBounded_iff_forall_norm_le.mp hw
    rw [isBounded_iff_forall_norm_le]
    refine ⟨4 * (max Cx 0 + max Cw 0) + 4, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hzk_pos : 0 < (s k).1.2.2.2 i :=
      (mem_interiorDomain.mp
        ((mem_homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀ (s k)).mp
          (hs k)).1).2.2.2 i
    have hzk_le : (s k).1.2.2.2 i ≤ 4 * ((s k).1.1 i + (s k).1.2.1 i) + 4 :=
      (idTensorWitnessBox_z2_bounds hv₀ (hs k) i).2
    have hxi_le : (s k).1.1 i ≤ max Cx 0 :=
      (le_abs_self _).trans
        (((norm_le_pi_norm (s k).1.1 i).trans (hCx _ ⟨k, rfl⟩)).trans (le_max_left _ _))
    have hwi_le : (s k).1.2.1 i ≤ max Cw 0 :=
      (le_abs_self _).trans
        (((norm_le_pi_norm (s k).1.2.1 i).trans (hCw _ ⟨k, rfl⟩)).trans (le_max_left _ _))
    rw [Real.norm_of_nonneg (le_of_lt hzk_pos)]
    linarith
  exact ⟨bounded_homotopyZeroSet_of_isR0Tensor (by decide : 2 ≤ 2) hv₀_int hR0 hslacks,
    bounded_homotopyCurve_of_isR0Tensor (by decide : 2 ≤ 2) hv₀_int hR0
      (fun s hs hx ↦ hslacks s (fun k ↦ homotopyCurve_subset_homotopyZeroSet _ _ _ (hs k)) hx)⟩

end NonVacuityWitness

end Papers.arxiv_2205_02042

