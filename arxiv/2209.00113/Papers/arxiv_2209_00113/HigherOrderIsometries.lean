module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Maślany, "Isometries of
   combinatorial Tsirelson spaces", arXiv:2209.00113, https://arxiv.org/abs/2209.00113, DOI:
   https://doi.org/10.1090/proc/16465. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.WeakNull
public import Papers.arxiv_2209_00113.Preliminaries
public import Papers.arxiv_2209_00113.SchreierCombinatorics
public import Papers.arxiv_2209_00113.SchreierOneIsometries

import Mathlib.Data.PNat.Interval

/-!
# Classification of Linear Isometries on $T[\theta, \mathcal{S}_\alpha]$ ($\alpha \ge 2$)

This module formalizes Section 4 and the surjectivity remark of Section 1 of Natalia Maślany,
*Isometries of combinatorial Tsirelson spaces* (`arXiv:2209.00113v1`), proving that for
$\theta \in (0, 1/2]$ and every countable ordinal $2 \le \alpha < \omega_1$, the linear isometries
of $T[\theta, \mathcal{S}_\alpha]$ are precisely the coordinatewise sign-change operators
$U e_i = \varepsilon_i e_i$ ($\varepsilon_i \in \{-1, 1\}$), and deducing that every linear
isometry on $T[\theta, \mathcal{S}_\alpha]$ ($\theta \in (0, 1/2]$, $1 \le \alpha < \omega_1$) is
surjective.

## Main declarations

* `Papers.arxiv_2209_00113.signChangeOp`:
  continuous linear coordinatewise sign-change operator $(x_i) \mapsto (\varepsilon_i x_i)$ on
  `Space ℝ θ ℱ` for $\varepsilon_i \in \{-1, 1\}$.
* `Papers.arxiv_2209_00113.signChangeLinearIsometryEquiv`:
  the surjective linear isometric equivalence `Space ℝ θ ℱ ≃ₗᵢ[ℝ] Space ℝ θ ℱ` induced by a
  $\{-1, 1\}$-valued sign sequence.
* `Papers.arxiv_2209_00113.higherOrder_isometry_preserves_initial_span`:
  Section 4, Claim 1 — for $\theta \in (0, 1/2]$ and $2 \le \alpha < \omega_1$, every linear
  isometry $U$ on $T[\theta, \mathcal{S}_\alpha]$ maps $[e_1, \dots, e_n]$ into $[e_1, \dots, e_n]$
  for all $n \in \mathbb{N}_+$.
* `Papers.arxiv_2209_00113.higherOrder_isometry_basis_sign`:
  Section 4, Claim 2 — $U e_n = \pm e_n$ for all $n \in \mathbb{N}_+$.
* `Papers.arxiv_2209_00113.theorem_B`:
  Theorem B — characterization of linear isometries on
  $T[\theta, \mathcal{S}_\alpha]$ ($\theta \in (0, 1/2]$, $2 \le \alpha < \omega_1$).
* `Papers.arxiv_2209_00113.schreierOne_isometry_surjective`,
  `Papers.arxiv_2209_00113.isometry_surjective`:
  Section 1 Remark 1 — every linear isometry on $T[\theta, \mathcal{S}_\alpha]$
  ($\theta \in (0, 1/2]$, $1 \le \alpha < \omega_1$) is surjective.

## Source correspondence

- Source paper: Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*,
  `arXiv:2209.00113v1` (Proc. Amer. Math. Soc., DOI: `10.1090/proc/16465`).
- Section 4, Claim 1 (Steps 1–2, Cases 1–2): `higherOrder_isometry_preserves_initial_span`.
- Section 4, Claim 2: `higherOrder_isometry_basis_sign`.
- `\label{Th:B}`: `theorem_B`, `signChangeLinearIsometryEquiv`.
- Section 1 Remark 1: `schreierOne_isometry_surjective`, `isometry_surjective`.
-/

public section

namespace Papers.arxiv_2209_00113

open PaperLib
open CombinatorialTsirelson
open scoped BigOperators ENNReal Ordinal

/-! ### Coordinatewise sign-change linear isometries -/

section SignChange

/-- Continuous linear coordinatewise sign-change operator $(x_n)_{n=1}^\infty \mapsto
(\varepsilon_n x_n)_{n=1}^\infty$ on `Space ℝ θ ℱ` for $\varepsilon_n \in \{-1, 1\}$. -/
noncomputable def signChangeOp {θ : ℝ} {ℱ : Set (Finset ℕ+)}
    (ε : ℕ+ → ℝ) (hε : ∀ n : ℕ+, ε n = 1 ∨ ε n = -1) :
    Space ℝ θ ℱ →L[ℝ] Space ℝ θ ℱ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n ↦ ε n * x n, by
          have hle := tsirelsonENorm_mono (θ := θ) (ℱ := ℱ) (x := fun n ↦ ε n * x n) (y := ⇑x)
            fun n ↦ by
              rcases hε n with h | h <;> simp [h]
          exact lt_of_le_of_lt hle x.mem_tsirelson⟩
      map_add' := fun x y ↦ Space.ext fun n ↦ by
        simp only [Space.coe_mk, Space.add_apply, mul_add]
      map_smul' := fun c x ↦ Space.ext fun n ↦ by
        simp only [Space.coe_mk, Space.smul_apply, RingHom.id_apply]
        ring }
    1
    (fun x ↦ by
      rw [one_mul]
      exact Space.norm_le_of_norm_coord_le fun n ↦ by
        simp only [Real.norm_eq_abs]
        rcases hε n with h | h <;> simp [h])

@[simp]
theorem signChangeOp_apply {θ : ℝ} {ℱ : Set (Finset ℕ+)}
    (ε : ℕ+ → ℝ) (hε : ∀ n : ℕ+, ε n = 1 ∨ ε n = -1) (x : Space ℝ θ ℱ) (n : ℕ+) :
    signChangeOp ε hε x n = ε n * x n := by
  rfl

/-- `signChangeOp ε hε` is a self-inverse linear isometric equivalence on `Space ℝ θ ℱ`. -/
noncomputable def signChangeLinearIsometryEquiv {θ : ℝ} {ℱ : Set (Finset ℕ+)}
    (ε : ℕ+ → ℝ) (hε : ∀ n : ℕ+, ε n = 1 ∨ ε n = -1) :
    Space ℝ θ ℱ ≃ₗᵢ[ℝ] Space ℝ θ ℱ where
  toLinearEquiv :=
    { toFun := signChangeOp ε hε
      invFun := signChangeOp ε hε
      map_add' := map_add (signChangeOp ε hε)
      map_smul' := map_smul (signChangeOp ε hε)
      left_inv := fun x ↦ Space.ext fun n ↦ by
        simp only [signChangeOp_apply, ← mul_assoc]
        rcases hε n with h | h <;> simp [h]
      right_inv := fun x ↦ Space.ext fun n ↦ by
        simp only [signChangeOp_apply, ← mul_assoc]
        rcases hε n with h | h <;> simp [h] }
  norm_map' := fun x ↦ le_antisymm
    (Space.norm_le_of_norm_coord_le fun n ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, signChangeOp_apply,
        Real.norm_eq_abs]
      rcases hε n with h | h <;> simp [h])
    (Space.norm_le_of_norm_coord_le fun n ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, signChangeOp_apply,
        Real.norm_eq_abs]
      rcases hε n with h | h <;> simp [h])

/-- Two continuous linear operators on `Space ℝ θ ℱ` (`0 < θ ≤ 1`, `schreierOne ⊆ ℱ`) that agree
on all standard unit basis vectors `basisVec θ ℱ n` are equal. -/
theorem clm_eq_of_eq_on_basisVec {θ : ℝ} [Fact (0 < θ)] [Fact (θ ≤ 1)]
    {ℱ : Set (Finset ℕ+)} (hS1 : schreierOne ⊆ ℱ)
    {T₁ T₂ : Space ℝ θ ℱ →L[ℝ] Space ℝ θ ℱ}
    (h : ∀ n : ℕ+, T₁ (basisVec θ ℱ n) = T₂ (basisVec θ ℱ n)) :
    T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hexp := (Space.unconditionalBasis ℝ θ ℱ hS1).expansion x
  have h1 := hexp.map T₁.toLinearMap T₁.continuous
  have h2 := hexp.map T₂.toLinearMap T₂.continuous
  have h1' : HasSum (fun b : ℕ+ ↦
      T₂ ((Space.unconditionalBasis ℝ θ ℱ hS1).coord b x •
        (Space.unconditionalBasis ℝ θ ℱ hS1) b)) (T₁ x) := by
    convert h1 using 2 with b
    simp only [Function.comp_apply, map_smul, Space.unconditionalBasis_apply]
    have hb : T₂ (Space.basisVec ℝ θ ℱ b) = T₁ (Space.basisVec ℝ θ ℱ b) := (h b).symm
    exact congrArg (fun v ↦ (Space.unconditionalBasis ℝ θ ℱ hS1).coord b x • v) hb
  exact h1'.unique h2

end SignChange

/-! ### Section 4: Claims 1–2 and Theorem B on $T[\theta, \mathcal{S}_\alpha]$ ($\alpha \ge 2$) -/

section Section4

private lemma geometric_half_pow_sum_lt_one (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ (k + 1)) < 1 := by
  have hpow : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk, pow_succ]
      ring
  rw [hpow m]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  linarith

/-- **Claim 1 (Section 4)**: For $\theta \in (0, 1/2]$, a nested fundamental-sequence system
`sys` below $\omega_1$, a countable ordinal $2 \le \alpha < \omega_1$, any linear isometry $U$
on $T[\theta, \mathcal{S}_\alpha]$, and any $1 \le j \le n$, the image $U e_j$ has zero
coordinates beyond $n$. -/
theorem higherOrder_isometry_preserves_initial_span {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα2 : 2 ≤ α) (hα : α < ω₁)
    {U : CTSpace θ sys α →L[ℝ] CTSpace θ sys α} (hU : Isometry U)
    {n j i : ℕ+} (hj : j ≤ n) (hi : n < i) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    (U (basisVec θ (schreierFamily sys α) j)) i = 0 := by
  have hθ0 : 0 < θ := Fact.out
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  have hα1 : 1 ≤ α := le_trans (by norm_num) hα2
  have hn_pos : 0 < (n : ℕ) := n.pos
  set ℱ := schreierFamily sys α
  have hS1 : schreierOne ⊆ ℱ :=
    schreierOne_subset_schreierFamily hsys.isFundamentalSeqSystem hα1 hα
  let w : CTSpace θ sys α := restrictOp θ ℱ (Finset.Iic n) (U (basisVec θ ℱ j))
  let x : CTSpace θ sys α := U (basisVec θ ℱ j) - w
  have hx_eq_i : x i = (U (basisVec θ ℱ j)) i := by
    have hnot : i ∉ Finset.Iic n := by rw [Finset.mem_Iic]; exact not_le.mpr hi
    simp [x, w, Space.sub_apply, Space.restrictOp_apply, restrict_apply, hnot]
  have hx_vanish : ∀ r ≤ n, x r = 0 := fun r hr ↦ by
    simp [x, w, Space.sub_apply, Space.restrictOp_apply, restrict_apply, hr]
  suffices hx0 : ‖x‖ = 0 by
    have hc := Space.coord_norm_le_norm x i
    rw [hx0, hx_eq_i, norm_le_zero_iff] at hc
    exact hc
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg x)
  rw [zero_add]
  obtain ⟨γ, k_ord, hγ1, hγ, hk_ord_le, hγ_to_α, hα_to_γ⟩ :=
    exists_intermediate_schreier_ordinal hsys hα2 hα n j hj
  let ℱγ := schreierFamily sys γ
  have hregγ : IsRegular ℱγ := isRegular_schreierFamily hsys.isFundamentalSeqSystem hγ
  have hS1γ : schreierOne ⊆ ℱγ :=
    schreierOne_subset_schreierFamily hsys.isFundamentalSeqSystem hγ1 hγ
  let C : ℝ := 2 + 2 * θ⁻¹
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := δ / C
  have hε : 0 < ε := div_pos hδ hC_pos
  obtain ⟨M₀, hn_lt_M₀, hx'_approx⟩ := exists_finitely_supported_tail_approx hS1 hx_vanish hε
  let x' : CTSpace θ sys α := restrictOp θ ℱ (Finset.Ioc n M₀) x
  let t : ℕ+ := ⟨max (n : ℕ) (ceilInv θ), lt_of_lt_of_le hn_pos (le_max_left _ _)⟩
  let StepT := Σ' (k : ℕ) (jk Lk Mk : ℕ+), Lk < jk ∧ Lk < Mk ∧
    ‖U (basisVec θ ℱ jk) -
      restrictOp θ ℱ (Finset.Ioc Lk Mk) (U (basisVec θ ℱ jk))‖ < ε * ((1 / 2 : ℝ) ^ (k + 1))
  let mkStep : ℕ → ℕ+ → StepT := fun k L ↦ by
    classical
    have hεk : 0 < ε * ((1 / 2 : ℝ) ^ (k + 1)) := by positivity
    have hex := exists_finitely_supported_image_basisVec_approx hsys hα1 hα
      (lt_of_le_of_lt hθhalf (by norm_num)) U L hεk
    let jk := Classical.choose hex
    have hjk := Classical.choose_spec hex
    let Mk := Classical.choose hjk
    have hMk := Classical.choose_spec hjk
    exact ⟨k, jk, L, Mk, hMk.1, hMk.2.1, hMk.2.2⟩
  let seq : ℕ → StepT := Nat.rec (mkStep 0 (max t M₀)) fun k prev ↦
    mkStep (k + 1) (max prev.2.2.2.1 prev.2.1)
  have hseq_k : ∀ k, (seq k).1 = k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k _ => rfl
  let jseq : ℕ → ℕ+ := fun k ↦ (seq k).2.1
  let Lseq : ℕ → ℕ+ := fun k ↦ (seq k).2.2.1
  let Mseq : ℕ → ℕ+ := fun k ↦ (seq k).2.2.2.1
  have hL_lt_j : ∀ k, Lseq k < jseq k := fun k ↦ (seq k).2.2.2.2.1
  have hL_lt_M : ∀ k, Lseq k < Mseq k := fun k ↦ (seq k).2.2.2.2.2.1
  have hj_mono : StrictMono jseq := strictMono_nat_of_lt_succ fun k ↦
    lt_of_le_of_lt (le_max_right (Mseq k) (jseq k)) (hL_lt_j (k + 1))
  have ht_lt_j0 : t < jseq 0 := lt_of_le_of_lt (le_max_left t M₀) (hL_lt_j 0)
  have hM0_lt_L0 : M₀ ≤ Lseq 0 := le_max_right t M₀
  let yseq : ℕ → CTSpace θ sys α := fun k ↦
    restrictOp θ ℱ (Finset.Ioc (Lseq k) (Mseq k)) (U (basisVec θ ℱ (jseq k)))
  have hy_approx : ∀ k,
      ‖U (basisVec θ ℱ (jseq k)) - yseq k‖ < ε * ((1 / 2 : ℝ) ^ (k + 1)) := fun k ↦ by
    have h : ‖U (basisVec θ ℱ (seq k).2.1) -
        restrictOp θ ℱ (Finset.Ioc (seq k).2.2.1 (seq k).2.2.2.1) (U (basisVec θ ℱ (seq k).2.1))‖ <
        ε * ((1 / 2 : ℝ) ^ ((seq k).1 + 1)) := (seq k).2.2.2.2.2.2
    exact lt_of_lt_of_eq h (congrArg (fun idx ↦ ε * ((1 / 2 : ℝ) ^ (idx + 1))) (hseq_k k))
  -- Step 2: partition the first `m` terms of `jseq` into `n` maximal consecutive `ℱγ`-sets
  let BlkT := Σ' (st : ℕ) (len : ℕ+),
    IsMaximal ℱγ ((Finset.Iic len).image fun r : ℕ+ ↦ jseq (st + (r : ℕ) - 1))
  let mkBlk : ℕ → BlkT := fun st ↦ by
    classical
    let φst : ℕ+ → ℕ+ := fun r ↦ jseq (st + (r : ℕ) - 1)
    have hφst : StrictMono φst := fun a b hab ↦ hj_mono <| by
      have ha : 1 ≤ (a : ℕ) := a.pos
      have hlt : (a : ℕ) < (b : ℕ) := hab
      omega
    have hex := existsUnique_isMaximal_initial_schreierFamily hsys.isFundamentalSeqSystem hγ hφst
    exact ⟨st, Classical.choose hex, (Classical.choose_spec hex).1⟩
  let blks : ℕ → BlkT := Nat.rec (mkBlk 0) fun _ prev ↦ mkBlk (prev.1 + (prev.2.1 : ℕ))
  let blkStart : ℕ → ℕ := fun s ↦ (blks s).1
  let blkLen : ℕ → ℕ+ := fun s ↦ (blks s).2.1
  have hblkStart_zero : blkStart 0 = 0 := rfl
  have hblkStart_succ : ∀ s, blkStart (s + 1) = blkStart s + (blkLen s : ℕ) := fun _ ↦ rfl
  have hblkStart_mono : Monotone blkStart := monotone_nat_of_le_succ fun s ↦ by
    rw [hblkStart_succ]; omega
  let m : ℕ := blkStart (n : ℕ)
  have hm_ge_ceil : ceilInv θ ≤ m := by
    have h2 : (blkLen 0 : ℕ) ≤ blkStart 1 := by simp [hblkStart_succ, hblkStart_zero]
    have h3 : blkStart 1 ≤ m := hblkStart_mono hn_pos
    have h4 : (jseq 0 : ℕ) ≤ (blkLen 0 : ℕ) :=
      apply_one_le_of_isMaximal_initial_schreierFamily hsys.isFundamentalSeqSystem hγ1 hγ
        (fun a b hab ↦ hj_mono <| by have := a.pos; have : (a : ℕ) < (b : ℕ) := hab; omega)
        (blks 0).2.2
    have h5 : (t : ℕ) < (jseq 0 : ℕ) := ht_lt_j0
    have h6 : ceilInv θ ≤ (t : ℕ) := le_max_right _ _
    omega
  have hm_ge_n1 : (n : ℕ) + 1 ≤ m := by
    have h1 : 2 ≤ ceilInv θ := two_le_ceilInv hθ0 hθhalf
    have h2 : (n : ℕ) ≤ (t : ℕ) := le_max_left _ _
    have h3 : (t : ℕ) < (jseq 0 : ℕ) := ht_lt_j0
    have h4 : (jseq 0 : ℕ) ≤ (blkLen 0 : ℕ) :=
      apply_one_le_of_isMaximal_initial_schreierFamily hsys.isFundamentalSeqSystem hγ1 hγ
        (fun a b hab ↦ hj_mono <| by have := a.pos; have : (a : ℕ) < (b : ℕ) := hab; omega)
        (blks 0).2.2
    have h5 : (blkLen 0 : ℕ) ≤ blkStart 1 := by simp [hblkStart_succ, hblkStart_zero]
    have h6 : blkStart 1 ≤ m := hblkStart_mono hn_pos
    omega
  let B : Fin (n : ℕ) → Finset ℕ+ := fun s ↦
    (Finset.Iic (blkLen s.val)).image fun r : ℕ+ ↦ jseq (blkStart s.val + (r : ℕ) - 1)
  have hB_ne : ∀ s : Fin (n : ℕ), (B s).Nonempty := fun s ↦
    ⟨jseq (blkStart s.val), Finset.mem_image.mpr
      ⟨1, Finset.mem_Iic.mpr (blkLen s.val).pos, by simp⟩⟩
  have hB_max : ∀ s : Fin (n : ℕ), IsMaximal ℱγ (B s) := fun s ↦ (blks s.val).2.2
  have hB_lt : ∀ {s₁ s₂ : Fin (n : ℕ)}, s₁ < s₂ → FinsetLt (B s₁) (B s₂) := by
    intro s₁ s₂ hs
    rw [finsetLt_iff]
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨r₂, hr₂, rfl⟩
    rw [Finset.mem_Iic] at hr₁ hr₂
    have hr₁_pos : 1 ≤ (r₁ : ℕ) := r₁.pos
    have hr₁_le : (r₁ : ℕ) ≤ (blkLen s₁.val : ℕ) := hr₁
    have hs1 : blkStart s₁.val + (blkLen s₁.val : ℕ) ≤ blkStart s₂.val :=
      le_trans (le_of_eq (hblkStart_succ s₁.val).symm)
        (hblkStart_mono (Nat.succ_le_of_lt hs))
    have hr₂_pos : 1 ≤ (r₂ : ℕ) := r₂.pos
    exact hj_mono (by omega)
  have hB_union : Finset.univ.biUnion B = (Finset.range m).image jseq := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_image,
      Finset.mem_Iic, Finset.mem_range]
    constructor
    · rintro ⟨s, r, hr, rfl⟩
      have hr_le : (r : ℕ) ≤ (blkLen s.val : ℕ) := hr
      have hs1 : blkStart s.val + (blkLen s.val : ℕ) ≤ m :=
        le_trans (le_of_eq (hblkStart_succ s.val).symm)
          (hblkStart_mono (Nat.succ_le_of_lt s.isLt))
      have hr_pos : 1 ≤ (r : ℕ) := r.pos
      exact ⟨blkStart s.val + (r : ℕ) - 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hex_s : ∃ s : ℕ, s < (n : ℕ) ∧ blkStart s ≤ k ∧ k < blkStart (s + 1) := by
        have hrec : ∀ N : ℕ, k < blkStart N →
            ∃ s : ℕ, s < N ∧ blkStart s ≤ k ∧ k < blkStart (s + 1) := by
          intro N
          induction N with
          | zero => rw [hblkStart_zero]; omega
          | succ N ihN =>
            intro hkN
            by_cases hkN' : k < blkStart N
            · obtain ⟨s, hsN, hs1, hs2⟩ := ihN hkN'
              exact ⟨s, Nat.lt_succ_of_lt hsN, hs1, hs2⟩
            · exact ⟨N, Nat.lt_succ_self N, not_lt.mp hkN', hkN⟩
        exact hrec (n : ℕ) hk
      obtain ⟨s, hs_lt, hs1, hs2⟩ := hex_s
      rw [hblkStart_succ] at hs2
      let r : ℕ+ := ⟨k - blkStart s + 1, by omega⟩
      refine ⟨⟨s, hs_lt⟩, r, ?_, ?_⟩
      · change k - blkStart s + 1 ≤ (blkLen s : ℕ)
        omega
      · congr 1
        change blkStart s + (k - blkStart s + 1) - 1 = k
        omega
  let A : Finset ℕ+ := (Finset.range m).image jseq
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injective _ hj_mono.injective, Finset.card_range]
  have hA_low : ∀ a ∈ A, ((n : ℕ) + 1) ≤ (a : ℕ) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    have h1 : (n : ℕ) ≤ (t : ℕ) := le_max_left _ _
    have h2 : (t : ℕ) < (jseq 0 : ℕ) := ht_lt_j0
    have h3 : (jseq 0 : ℕ) ≤ (jseq k : ℕ) := hj_mono.monotone (Nat.zero_le k)
    omega
  have hA_mem_γ : A ∈ schreierSucc ℱγ := by
    dsimp only [A]
    rw [← hB_union, mem_schreierSucc_iff]
    refine Or.inr ⟨(n : ℕ), B, hn_pos, hB_ne, fun s ↦ (isMaximal_iff.mp (hB_max s)).1,
      ?_, fun {s₁ s₂} h ↦ hB_lt h, rfl⟩
    intro a ha
    have haA : a ∈ A := by
      dsimp only [A]
      rw [← hB_union]
      exact Finset.mem_biUnion.mpr ⟨⟨0, hn_pos⟩, Finset.mem_univ _, ha⟩
    have := hA_low a haA
    omega
  have hA_mem : A ∈ ℱ := hγ_to_α A hA_mem_γ fun a ha ↦
    le_trans hk_ord_le (Subtype.mk_le_mk.mpr (hA_low a ha))
  have hj_lt_A : ∀ r ∈ A, j < r := by
    intro r hr
    have h1 : (j : ℕ) ≤ (n : ℕ) := hj
    have h2 := hA_low r hr
    change (j : ℕ) < (r : ℕ)
    omega
  have hjA_notMem : insert j A ∉ ℱ := by
    intro hmem
    have hmem_γ := hα_to_γ (insert j A) hmem (Finset.mem_insert_self j A)
    have hmin0_A : (B ⟨0, hn_pos⟩).min' (hB_ne ⟨0, hn_pos⟩) ∈ A := by
      dsimp only [A]
      rw [← hB_union]
      exact Finset.mem_biUnion.mpr
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _, Finset.min'_mem _ (hB_ne ⟨0, hn_pos⟩)⟩
    dsimp only [A] at hmem_γ
    rw [← hB_union] at hmem_γ
    exact not_insert_lt_of_union_maximal_schreierSucc hregγ hn_pos hB_ne hB_max
      (fun {s₁ s₂} h ↦ hB_lt h) hj (hj_lt_A _ hmin0_A) hmem_γ
  have hnorm_lhs :
      ‖basisVec θ ℱ j + ∑ k ∈ Finset.range m, basisVec θ ℱ (jseq k)‖ = θ * (m : ℝ) := by
    have hsum : (∑ k ∈ Finset.range m, basisVec θ ℱ (jseq k)) = ∑ r ∈ A, basisVec θ ℱ r :=
      (Finset.sum_image (fun _ _ _ _ h ↦ hj_mono.injective h)).symm
    rw [hsum]
    simpa [hA_card] using norm_single_add_sum_eq hθhalf hsys hα1 hα hA_mem hj_lt_A
      (hA_card.symm ▸ hm_ge_ceil) hjA_notMem
  have hU_image :
      U (basisVec θ ℱ j + ∑ k ∈ Finset.range m, basisVec θ ℱ (jseq k)) =
        w + x + ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k)) := by
    rw [map_add, map_sum]
    have hwx : U (basisVec θ ℱ j) = w + x := by simp [x]
    rw [hwx]
  have hsum_eps : ∑ k ∈ Finset.range m, ε * ((1 / 2 : ℝ) ^ (k + 1)) < ε := by
    rw [← Finset.mul_sum]
    calc
      ε * ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ (k + 1)) < ε * 1 :=
        mul_lt_mul_of_pos_left (geometric_half_pow_sum_lt_one m) hε
      _ = ε := mul_one ε
  have hupper_approx :
      ‖w + x' + ∑ k ∈ Finset.range m, yseq k‖ ≤ θ * (m : ℝ) + 2 * ε := by
    have hdiff :
        (w + x' + ∑ k ∈ Finset.range m, yseq k) -
          (w + x + ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k))) =
        (x' - x) + ∑ k ∈ Finset.range m, (yseq k - U (basisVec θ ℱ (jseq k))) := by
      calc
        (w + x' + ∑ k ∈ Finset.range m, yseq k) -
            (w + x + ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k)))
          = (x' - x) + (∑ k ∈ Finset.range m, yseq k -
              ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k))) := by abel
        _ = (x' - x) + ∑ k ∈ Finset.range m, (yseq k - U (basisVec θ ℱ (jseq k))) := by
            rw [Finset.sum_sub_distrib]
    have hdiff_norm :
        ‖(w + x' + ∑ k ∈ Finset.range m, yseq k) -
          (w + x + ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k)))‖ ≤ 2 * ε := by
      rw [hdiff]
      have htri : ‖(x' - x) + ∑ k ∈ Finset.range m, (yseq k - U (basisVec θ ℱ (jseq k)))‖ ≤
          ‖x' - x‖ + ∑ k ∈ Finset.range m, ‖yseq k - U (basisVec θ ℱ (jseq k))‖ := by
        have h1 := norm_add_le (x' - x) (∑ k ∈ Finset.range m, (yseq k - U (basisVec θ ℱ (jseq k))))
        have h2 := norm_sum_le (Finset.range m) (fun k ↦ yseq k - U (basisVec θ ℱ (jseq k)))
        linarith
      calc
        ‖(x' - x) + ∑ k ∈ Finset.range m, (yseq k - U (basisVec θ ℱ (jseq k)))‖
          ≤ ‖x' - x‖ + ∑ k ∈ Finset.range m, ‖yseq k - U (basisVec θ ℱ (jseq k))‖ := htri
        _ ≤ ε + ∑ k ∈ Finset.range m, ε * ((1 / 2 : ℝ) ^ (k + 1)) := by
              refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
              · rw [norm_sub_rev]; exact le_of_lt hx'_approx
              · rw [norm_sub_rev]; exact le_of_lt (hy_approx k)
        _ ≤ 2 * ε := by linarith
    have hU_norm :
        ‖w + x + ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k))‖ = θ * (m : ℝ) := by
      rw [← hU_image, isometry_norm_eq hU, hnorm_lhs]
    calc
      ‖w + x' + ∑ k ∈ Finset.range m, yseq k‖
        ≤ ‖w + x + ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k))‖ +
            ‖(w + x' + ∑ k ∈ Finset.range m, yseq k) -
              (w + x + ∑ k ∈ Finset.range m, U (basisVec θ ℱ (jseq k)))‖ :=
            norm_le_insert' _ _
      _ ≤ θ * (m : ℝ) + 2 * ε := add_le_add (le_of_eq hU_norm) hdiff_norm
  -- Construct the `(m + 1)` consecutive blocks `Eblk` for `x'` and `yseq 0, ..., yseq (m - 1)`
  let Eblk : Fin (m + 1) → Finset ℕ+ := fun r ↦
    if hr : r.val = 0 then Finset.Ioc n M₀ else Finset.Ioc (Lseq (r.val - 1)) (Mseq (r.val - 1))
  let zblk : Fin (m + 1) → CTSpace θ sys α := fun r ↦
    if hr : r.val = 0 then x' else yseq (r.val - 1)
  have hE_ne : ∀ r : Fin (m + 1), (Eblk r).Nonempty := fun r ↦ by
    dsimp only [Eblk]; split_ifs
    · exact ⟨M₀, Finset.mem_Ioc.mpr ⟨hn_lt_M₀, le_rfl⟩⟩
    · exact ⟨Mseq (r.val - 1), Finset.mem_Ioc.mpr ⟨hL_lt_M (r.val - 1), le_rfl⟩⟩
  have hE_lt_succ : ∀ r : Fin m, FinsetLt (Eblk r.castSucc) (Eblk r.succ) := fun r ↦ by
    rw [finsetLt_iff]
    intro a ha b hb
    simp only [Eblk, Fin.val_castSucc, Fin.val_succ] at ha hb
    by_cases hr0 : r.val = 0
    · rw [dite_eq_left hr0] at ha
      rw [dite_eq_right (by omega : ¬ r.val + 1 = 0)] at hb
      rw [Finset.mem_Ioc] at ha hb
      have hr1 : r.val + 1 - 1 = 0 := by omega
      rw [hr1] at hb
      exact lt_of_le_of_lt ha.2 (lt_of_le_of_lt hM0_lt_L0 hb.1)
    · rw [dite_eq_right hr0] at ha
      rw [dite_eq_right (by omega : ¬ r.val + 1 = 0)] at hb
      rw [Finset.mem_Ioc] at ha hb
      have hr1 : r.val + 1 - 1 = r.val - 1 + 1 := by omega
      rw [hr1] at hb
      exact lt_of_le_of_lt ha.2 (lt_of_le_of_lt (le_max_left _ _) hb.1)
  have hE_lt : ∀ {r₁ r₂ : Fin (m + 1)}, r₁ < r₂ → FinsetLt (Eblk r₁) (Eblk r₂) := by
    intro r₁ r₂ hlt
    have hr_lt : r₁.val < r₂.val := hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r₂.val = r₁.val + 1 + k :=
      ⟨r₂.val - r₁.val - 1, by omega⟩
    induction k generalizing r₂ with
    | zero =>
      have hr₂_lt : r₂.val < m + 1 := r₂.isLt
      have heq : r₂ = ⟨r₁.val + 1, by omega⟩ := Fin.ext (by change r₂.val = r₁.val + 1; omega)
      rw [heq]
      exact hE_lt_succ ⟨r₁.val, by omega⟩
    | succ k ih =>
      have hr₂_lt : r₂.val < m + 1 := r₂.isLt
      let rmid : Fin (m + 1) := ⟨r₁.val + 1 + k, by omega⟩
      have h1 : FinsetLt (Eblk r₁) (Eblk rmid) :=
        ih (Fin.mk_lt_mk.mpr (by omega)) (by dsimp only [rmid]; omega) rfl
      have h2 : r₂ = ⟨rmid.val + 1, by change r₁.val + 1 + k + 1 < m + 1; omega⟩ :=
        Fin.ext (by change r₂.val = r₁.val + 1 + k + 1; omega)
      rw [h2]
      exact h1.trans (hE_lt_succ ⟨rmid.val, by change r₁.val + 1 + k < m; omega⟩) (hE_ne rmid)
  let bmin : Fin (m + 1) → ℕ+ := fun r ↦ (Eblk r).min' (hE_ne r)
  have hbmin_mono : StrictMono bmin := fun r₁ r₂ hrs ↦
    (finsetLt_iff.mp (hE_lt hrs)) _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)
  have hbmin_low : ∀ r : Fin (m + 1), ((n : ℕ) + 1) ≤ (bmin r : ℕ) := by
    intro r
    have hle : bmin ⟨0, Nat.succ_pos m⟩ ≤ bmin r := hbmin_mono.monotone (Fin.zero_le r)
    have hmem : bmin ⟨0, Nat.succ_pos m⟩ ∈ Finset.Ioc n M₀ :=
      Finset.min'_mem (Finset.Ioc n M₀) ⟨M₀, Finset.mem_Ioc.mpr ⟨hn_lt_M₀, le_rfl⟩⟩
    rw [Finset.mem_Ioc] at hmem
    have hlt : (n : ℕ) < (bmin ⟨0, Nat.succ_pos m⟩ : ℕ) := hmem.1
    have hle' : (bmin ⟨0, Nat.succ_pos m⟩ : ℕ) ≤ (bmin r : ℕ) := hle
    omega
  have hj_lt_bmin : ∀ k : ℕ, (hk : k + 1 < m) → jseq k < bmin ⟨k + 1 + 1, by omega⟩ := by
    intro k hk
    have hmem : bmin ⟨k + 1 + 1, by omega⟩ ∈ Finset.Ioc (Lseq (k + 1)) (Mseq (k + 1)) :=
      Finset.min'_mem (Finset.Ioc (Lseq (k + 1)) (Mseq (k + 1)))
        ⟨Mseq (k + 1), Finset.mem_Ioc.mpr ⟨hL_lt_M (k + 1), le_rfl⟩⟩
    rw [Finset.mem_Ioc] at hmem
    exact lt_of_le_of_lt (le_max_right (Mseq k) (jseq k)) hmem.1
  have hbm_mem_γ : blockMinima Eblk hE_ne ∈ schreierSucc ℱγ := by
    have hbm_eq : blockMinima Eblk hE_ne = Finset.univ.image bmin := by
      ext z; simp [mem_blockMinima_iff, bmin]
    rw [hbm_eq]
    exact bmin_image_mem_schreierSucc hregγ hS1γ hn_pos hblkStart_zero hblkStart_succ
      hblkStart_mono hj_mono (fun _ ↦ rfl) hB_max rfl hm_ge_n1 hbmin_mono hbmin_low hj_lt_bmin
  have hbm_mem : blockMinima Eblk hE_ne ∈ ℱ := by
    refine hγ_to_α _ hbm_mem_γ fun a ha ↦ ?_
    rcases mem_blockMinima_iff.mp ha with ⟨r, rfl⟩
    exact le_trans hk_ord_le (Subtype.mk_le_mk.mpr (hbmin_low r))
  have hlower_block :
      θ * (‖x'‖ + ∑ k ∈ Finset.range m, ‖yseq k‖) ≤ ‖w + x' + ∑ k ∈ Finset.range m, yseq k‖ := by
    have hsum_z : (∑ r : Fin (m + 1), zblk r) = x' + ∑ k ∈ Finset.range m, yseq k := by
      rw [Fin.sum_univ_succ]; simp [zblk, Finset.sum_range]
    have hsum_znorm : (∑ r : Fin (m + 1), ‖zblk r‖) = ‖x'‖ + ∑ k ∈ Finset.range m, ‖yseq k‖ := by
      rw [Fin.sum_univ_succ]; simp [zblk, Finset.sum_range]
    have hw_lt : FinsetLt (Finset.Iic n) (Eblk ⟨0, Nat.succ_pos m⟩) := by
      rw [finsetLt_iff]
      intro a ha b hb
      rw [Finset.mem_Iic] at ha
      have hb' : b ∈ Finset.Ioc n M₀ := hb
      rw [Finset.mem_Ioc] at hb'
      exact lt_of_le_of_lt ha hb'.1
    have hres := Space.norm_sum_block_ge ℝ θ ℱ (Nat.succ_pos m) hE_ne
      (fun {r₁ r₂} h ↦ hE_lt h) hbm_mem
      (w := w) (x := zblk)
      (Ew := Finset.Iic n)
      (fun r hr ↦ by
        by_contra hnot
        dsimp only [w] at hr
        rw [Space.restrictOp_apply, restrict_apply, ite_eq_right hnot] at hr
        exact hr rfl)
      hw_lt
      (fun r q hq ↦ by
        dsimp only [Eblk, zblk] at hq ⊢
        split_ifs at hq ⊢
        · by_contra hnot
          dsimp only [x'] at hq
          rw [Space.restrictOp_apply, restrict_apply, ite_eq_right hnot] at hq
          exact hq rfl
        · by_contra hnot
          dsimp only [yseq] at hq
          rw [Space.restrictOp_apply, restrict_apply, ite_eq_right hnot] at hq
          exact hq rfl)
    rw [hsum_znorm, hsum_z, ← add_assoc] at hres
    exact hres
  have hy_norm_ge : ∀ k : ℕ, 1 - ε * ((1 / 2 : ℝ) ^ (k + 1)) ≤ ‖yseq k‖ := fun k ↦ by
    have hU_b : ‖U (basisVec θ ℱ (jseq k))‖ = 1 := by
      rw [isometry_norm_eq hU, Space.norm_basisVec]
    have h1 : ‖U (basisVec θ ℱ (jseq k))‖ ≤
        ‖yseq k‖ + ‖U (basisVec θ ℱ (jseq k)) - yseq k‖ := norm_le_insert' _ _
    linarith [hy_approx k]
  have hx'_bound : ‖x'‖ < (2 * θ⁻¹ + 1) * ε := by
    have hsum_y : (m : ℝ) - ε < ∑ k ∈ Finset.range m, ‖yseq k‖ := by
      calc
        (m : ℝ) - ε < (m : ℝ) - ∑ k ∈ Finset.range m, ε * ((1 / 2 : ℝ) ^ (k + 1)) := by
            linarith
        _ = ∑ k ∈ Finset.range m, (1 - ε * ((1 / 2 : ℝ) ^ (k + 1))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ ∑ k ∈ Finset.range m, ‖yseq k‖ := Finset.sum_le_sum fun k _ ↦ hy_norm_ge k
    have hadd_y : ‖x'‖ + ((m : ℝ) - ε) < ‖x'‖ + ∑ k ∈ Finset.range m, ‖yseq k‖ := by linarith
    have hcomb : θ * (‖x'‖ + ((m : ℝ) - ε)) < θ * (m : ℝ) + 2 * ε :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hadd_y hθ0)
        (hlower_block.trans hupper_approx)
    have hmul := mul_lt_mul_of_pos_left hcomb (inv_pos.mpr hθ0)
    have hcancel : θ⁻¹ * (θ * (‖x'‖ + ((m : ℝ) - ε))) = ‖x'‖ + (m : ℝ) - ε := by
      rw [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul]; ring
    have hrhs : θ⁻¹ * (θ * (m : ℝ) + 2 * ε) = (m : ℝ) + (2 * θ⁻¹) * ε := by
      field_simp [hθ0.ne']
    rw [hcancel, hrhs] at hmul
    linarith
  have hlt_δ : ‖x‖ < δ := by
    have hdecomp : ‖x‖ = ‖(x - x') + x'‖ := by abel_nf
    calc
      ‖x‖ = ‖(x - x') + x'‖ := hdecomp
      _ ≤ ‖x - x'‖ + ‖x'‖ := norm_add_le _ _
      _ < ε + (2 * θ⁻¹ + 1) * ε := add_lt_add hx'_approx hx'_bound
      _ = C * ε := by dsimp only [C]; ring
      _ = δ := mul_div_cancel₀ δ hC_pos.ne'
  exact le_of_lt hlt_δ

/-- **Claim 2 (Section 4)**: For $\theta \in (0, 1/2]$, a nested fundamental-sequence system
`sys` below $\omega_1$, a countable ordinal $2 \le \alpha < \omega_1$, and any linear isometry $U$
on $T[\theta, \mathcal{S}_\alpha]$, we have $U e_n = \pm e_n$ for all $n \in \mathbb{N}_+$. -/
theorem higherOrder_isometry_basis_sign {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα2 : 2 ≤ α) (hα : α < ω₁)
    {U : CTSpace θ sys α →L[ℝ] CTSpace θ sys α} (hU : Isometry U) (n : ℕ+) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      U (basisVec θ (schreierFamily sys α) n) = s • basisVec θ (schreierFamily sys α) n := by
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  set ℱ := schreierFamily sys α
  refine PNat.strongInductionOn
    (p := fun n ↦ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U (basisVec θ ℱ n) = s • basisVec θ ℱ n)
    n fun n ih ↦ ?_
  have h_gt_n : ∀ m : ℕ+, n < m → (U (basisVec θ ℱ n)) m = 0 := fun m hm ↦
    higherOrder_isometry_preserves_initial_span hθhalf hsys hα2 hα hU le_rfl hm
  have h_lt_n : ∀ k : ℕ+, k < n → (U (basisVec θ ℱ n)) k = 0 := by
    intro k hk
    have hkn : k ≠ n := ne_of_lt hk
    obtain ⟨sk, hsk_sign, hUk⟩ := ih k hk
    have hplus : |sk + (U (basisVec θ ℱ n)) k| ≤ 1 := by
      have hc := Space.coord_norm_le_norm
        (U (basisVec θ ℱ k + (1 : ℝ) • basisVec θ ℱ n)) k
      rw [isometry_norm_eq hU,
        norm_basisVec_add_sign_smul_eq_one hθhalf hkn (Or.inl rfl)] at hc
      simp only [map_add, one_smul, hUk, Space.add_apply, Space.smul_apply,
        Space.basisVec_apply, Pi.single_eq_same, mul_one, Real.norm_eq_abs] at hc
      exact hc
    have hminus : |sk - (U (basisVec θ ℱ n)) k| ≤ 1 := by
      have hc := Space.coord_norm_le_norm
        (U (basisVec θ ℱ k + (-1 : ℝ) • basisVec θ ℱ n)) k
      rw [isometry_norm_eq hU,
        norm_basisVec_add_sign_smul_eq_one hθhalf hkn (Or.inr rfl)] at hc
      simp only [map_add, map_neg, neg_one_smul, hUk, Space.add_apply, Space.neg_apply,
        Space.smul_apply, Space.basisVec_apply, Pi.single_eq_same, mul_one, Real.norm_eq_abs] at hc
      rw [← sub_eq_add_neg] at hc
      exact hc
    rw [abs_le] at hplus hminus
    rcases hsk_sign with rfl | rfl <;> linarith
  let s : ℝ := (U (basisVec θ ℱ n)) n
  have hU_eq : U (basisVec θ ℱ n) = s • basisVec θ ℱ n := by
    refine Space.ext fun m ↦ ?_
    simp only [Space.smul_apply, Space.basisVec_apply, Pi.single_apply]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [ite_eq_right (ne_of_lt hlt), mul_zero]; exact h_lt_n m hlt
    · rw [ite_eq_left rfl, mul_one]
    · rw [ite_eq_right (ne_of_gt hgt), mul_zero]; exact h_gt_n m hgt
  have hs_abs : |s| = 1 := by
    have h1 : ‖U (basisVec θ ℱ n)‖ = 1 := by
      rw [isometry_norm_eq hU, Space.norm_basisVec]
    rw [hU_eq, norm_smul, Space.norm_basisVec, mul_one, Real.norm_eq_abs] at h1
    exact h1
  refine ⟨s, ?_, hU_eq⟩
  rcases le_or_gt 0 s with hnonneg | hneg
  · left; rwa [abs_of_nonneg hnonneg] at hs_abs
  · right; have := abs_of_neg hneg; linarith

/-- **Theorem B**: Let $\theta \in (0, 1/2]$ and let $2 \le \alpha < \omega_1$ be
a countable ordinal (with nested fundamental sequences `sys`). A bounded linear operator
$U \colon T[\theta, \mathcal{S}_\alpha] \to T[\theta, \mathcal{S}_\alpha]$ is an isometry if and
only if there exists a $\{-1, 1\}$-valued sequence $(\varepsilon_i)_{i=1}^\infty$ such that
$U e_i = \varepsilon_i e_i$ for all $i \in \mathbb{N}_+$. -/
theorem theorem_B {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα2 : 2 ≤ α) (hα : α < ω₁)
    (U : CTSpace θ sys α →L[ℝ] CTSpace θ sys α) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    Isometry U ↔
      ∃ ε : ℕ+ → ℝ, (∀ i : ℕ+, ε i = 1 ∨ ε i = -1) ∧
        ∀ i : ℕ+,
          U (basisVec θ (schreierFamily sys α) i) =
            ε i • basisVec θ (schreierFamily sys α) i := by
  classical
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  have hα1 : 1 ≤ α := le_trans (by norm_num) hα2
  set ℱ := schreierFamily sys α
  have hS1 : schreierOne ⊆ ℱ :=
    schreierOne_subset_schreierFamily hsys.isFundamentalSeqSystem hα1 hα
  constructor
  · intro hU
    have hex := fun i : ℕ+ ↦ higherOrder_isometry_basis_sign hθhalf hsys hα2 hα hU i
    refine ⟨fun i ↦ Classical.choose (hex i),
      fun i ↦ (Classical.choose_spec (hex i)).1,
      fun i ↦ (Classical.choose_spec (hex i)).2⟩
  · rintro ⟨ε, hε, hU_basis⟩
    have hU_eq : U = signChangeOp ε hε := by
      refine clm_eq_of_eq_on_basisVec hS1 fun i ↦ ?_
      rw [hU_basis i]
      ext m
      by_cases hmi : m = i <;>
        simp [signChangeOp_apply, Space.smul_apply, Space.basisVec_apply, hmi]
    rw [hU_eq]
    exact (signChangeLinearIsometryEquiv ε hε).isometry

end Section4

/-! ### Section 1 Remark: Surjectivity of every linear isometry -/

section Surjectivity

/-- **Section 1 Remark ($\alpha = 1$)**: Every linear isometry on $T[\theta, \mathcal{S}_1]$
($\theta \in (0, 1/2]$) is surjective. -/
theorem schreierOne_isometry_surjective {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    (U : CTSpaceOne θ →L[ℝ] CTSpaceOne θ) (hU : Isometry U) :
    Function.Surjective U := by
  classical
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  obtain ⟨ε, π, hε, hU_init, hU_tail⟩ := theorem_A hθhalf U hU
  let Nθ : ℕ+ := ⟨ceilInv θ, one_le_ceilInv Fact.out⟩
  let Iθ := Finset.Icc (1 : ℕ+) Nθ
  have hmem_ceil : ∀ p : Iθ, (p.1 : ℕ) ≤ ceilInv θ := fun p ↦
    Subtype.mk_le_mk.mp (Finset.mem_Icc.mp p.2).2
  let corr : Iθ → CTSpaceOne θ := fun p ↦
    ε p.1 • basisVec θ schreierOne p.1 -
      ε (π ⟨p.1, hmem_ceil p⟩).1 • basisVec θ schreierOne (π ⟨p.1, hmem_ceil p⟩).1
  let V : CTSpaceOne θ →L[ℝ] CTSpaceOne θ :=
    signChangeOp ε hε +
      ∑ p ∈ Iθ.attach,
        (coordCLM θ schreierOne (π ⟨p.1, hmem_ceil p⟩).1).smulRight (corr p)
  have hV_basis : ∀ k : ℕ+,
      V (basisVec θ schreierOne k) =
        if hk : (k : ℕ) ≤ ceilInv θ then
          ε (π.symm ⟨k, hk⟩).1 • basisVec θ schreierOne (π.symm ⟨k, hk⟩).1
        else ε k • basisVec θ schreierOne k := by
    intro k
    by_cases hk : (k : ℕ) ≤ ceilInv θ
    · rw [dite_eq_left hk]
      let q : {i : ℕ+ // (i : ℕ) ≤ ceilInv θ} := π.symm ⟨k, hk⟩
      let qp : Iθ := ⟨q.1, Finset.mem_Icc.mpr ⟨q.1.pos, Subtype.mk_le_mk.mpr q.2⟩⟩
      have hqp_mem : qp ∈ Iθ.attach := Finset.mem_attach _ _
      have hsub_qp : (⟨qp.1, hmem_ceil qp⟩ : {i : ℕ+ // (i : ℕ) ≤ ceilInv θ}) = q :=
        Subtype.ext rfl
      have hπq : (π ⟨qp.1, hmem_ceil qp⟩).1 = k := by
        rw [hsub_qp]
        exact congrArg Subtype.val (π.apply_symm_apply ⟨k, hk⟩)
      simp only [V, add_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, Space.coordCLM_apply, Space.basisVec_apply,
        Pi.single_apply]
      rw [Finset.sum_eq_single qp]
      · simp only [hπq, ↓reduceIte, one_smul, corr]
        have hsc : signChangeOp ε hε (basisVec θ schreierOne k) =
            ε k • basisVec θ schreierOne k := by
          ext m
          by_cases hmk : m = k <;>
            simp [signChangeOp_apply, Space.smul_apply, Space.basisVec_apply, hmk]
        rw [hsc]
        change ε k • basisVec θ schreierOne k +
          (ε q.1 • basisVec θ schreierOne q.1 - ε k • basisVec θ schreierOne k) =
          ε q.1 • basisVec θ schreierOne q.1
        abel
      · intro p _ hpqp
        have hne : (π ⟨p.1, hmem_ceil p⟩).1 ≠ k := by
          intro heq
          have hsub : (⟨p.1, hmem_ceil p⟩ : {i : ℕ+ // (i : ℕ) ≤ ceilInv θ}) = q :=
            π.injective (Subtype.ext (heq.trans hπq.symm))
          apply hpqp
          ext
          exact congrArg (fun x : {i : ℕ+ // (i : ℕ) ≤ ceilInv θ} ↦ x.1) hsub
        simp [hne]
      · intro hnot; exact absurd hqp_mem hnot
    · rw [dite_eq_right hk]
      simp only [V, add_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, Space.coordCLM_apply, Space.basisVec_apply,
        Pi.single_apply]
      have hsum0 :
          ∑ p ∈ Iθ.attach,
            (if (π ⟨p.1, hmem_ceil p⟩).1 = k then (1 : ℝ) else 0) • corr p = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : (π ⟨p.1, hmem_ceil p⟩).1 ≠ k := fun heq ↦
          hk (heq ▸ (π ⟨p.1, hmem_ceil p⟩).2)
        simp [hne]
      rw [hsum0, add_zero]
      ext m
      by_cases hmk : m = k <;>
        simp [signChangeOp_apply, Space.smul_apply, Space.basisVec_apply, hmk]
  have hUV : U.comp V = ContinuousLinearMap.id ℝ (CTSpaceOne θ) := by
    refine clm_eq_of_eq_on_basisVec Set.Subset.rfl fun k ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hV_basis k]
    split_ifs with hk
    · rw [map_smul, hU_init _ (π.symm ⟨k, hk⟩).2]
      have hπ : (π (π.symm ⟨k, hk⟩)).1 = k :=
        congrArg Subtype.val (π.apply_symm_apply ⟨k, hk⟩)
      rw [hπ, smul_smul]
      rcases hε (π.symm ⟨k, hk⟩).1 with h | h <;> simp [h]
    · rw [map_smul, hU_tail k (not_le.mp hk), smul_smul]
      rcases hε k with h | h <;> simp [h]
  intro y
  refine ⟨V y, ?_⟩
  have h := DFunLike.congr_fun hUV y
  simpa using h

/-- **Section 1 Remark ($1 \le \alpha < \omega_1$)**: Every linear isometry on
$T[\theta, \mathcal{S}_\alpha]$ ($\theta \in (0, 1/2]$, $1 \le \alpha < \omega_1$) is
surjective. -/
theorem isometry_surjective {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hα : α < ω₁)
    (U : CTSpace θ sys α →L[ℝ] CTSpace θ sys α) (hU : Isometry U) :
    Function.Surjective U := by
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  rcases eq_or_lt_of_le hα1 with rfl | hα_gt1
  · have hS1_eq : schreierFamily sys 1 = schreierOne := schreierFamily_one sys
    have hgoal : ∀ (ℱ : Set (Finset ℕ+)) (hℱ : ℱ = schreierOne)
        (V : CombinatorialTsirelson.Space ℝ θ ℱ →L[ℝ] CombinatorialTsirelson.Space ℝ θ ℱ),
        Isometry V → Function.Surjective V := by
      rintro _ rfl V hV
      exact schreierOne_isometry_surjective hθhalf V hV
    exact hgoal (schreierFamily sys 1) hS1_eq U hU
  · have hα2 : 2 ≤ α := by
      by_contra hnot
      have hlt2 : α < 2 := not_le.mp hnot
      have h11 : (1 : Ordinal.{0}) + 1 = 2 := by norm_num
      rw [← h11, Order.lt_add_one_iff] at hlt2
      exact not_lt_of_ge hlt2 hα_gt1
    obtain ⟨ε, hε, hU_basis⟩ := (theorem_B hθhalf hsys hα2 hα U).mp hU
    have hS1 : schreierOne ⊆ schreierFamily sys α :=
      schreierOne_subset_schreierFamily hsys.isFundamentalSeqSystem hα1 hα
    have hUU : U.comp U = ContinuousLinearMap.id ℝ (CTSpace θ sys α) := by
      refine clm_eq_of_eq_on_basisVec hS1 fun i ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hU_basis i,
        map_smul, smul_smul]
      rcases hε i with h | h <;> simp [h]
    intro y
    refine ⟨U y, ?_⟩
    have h := DFunLike.congr_fun hUU y
    simpa using h

end Surjectivity

end Papers.arxiv_2209_00113

end
