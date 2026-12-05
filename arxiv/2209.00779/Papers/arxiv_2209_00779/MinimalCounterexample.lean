module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00779.PhiReachable

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Counterexample and Claims 4.1–4.4 for Lemma 3.1

Section 4.1 (`sec:propmin`, `main.tex:604-748`) for Yusuke Kobayashi,
*Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`).

## Main definitions

- `distinctPairs`: number of distinct `(p_i, w_i)` pairs in an instance (`main.tex:609-610`).
- `MinimalCounterexample`: minimal counterexample to Lemma 3.1 minimizing `ℓ` and then
  `distinctPairs` (`main.tex:607-614`).
- `MinimalCounterexample.activeSet`, `.posSet`, `.zPos`, `.swap`.

## Main results

- `MinimalCounterexample.claim_support_subset_U`: **Claim 4.1 (`clm:03`, `main.tex:619-651`)**.
- `MinimalCounterexample.claim_no_double_on_dist_one`: **Claim 4.2 (`clm:04`, `main.tex:654-705`)**.
- `MinimalCounterexample.claim_eq_weight_of_eq_vec`: **Claim 4.3 (`clm:01`, `main.tex:708-726`)**.
- `MinimalCounterexample.obs_pos_ne_nonpos`: **Observation 4.4 (`obs:01`, `main.tex:731-735`)**.
-/

public section

namespace Papers.arxiv_2209_00779

section DistinctPairs

variable {V : Type*} [Fintype V]

/-- Number of distinct `(p_i, w_i)` pairs in an instance (`main.tex:609-610`). -/
noncomputable def distinctPairs {ℓ : ℕ} (p : Fin ℓ → (V → ℤ)) (w : Fin ℓ → ℝ) : ℕ :=
  (Finset.univ.image fun i ↦ (p i, w i)).card

theorem distinctPairs_flipVec (s : V → Bool) {ℓ : ℕ} (p : Fin ℓ → (V → ℤ)) (w : Fin ℓ → ℝ) :
    distinctPairs (fun i ↦ JumpBox.flipVec s (p i)) w = distinctPairs p w := by
  classical
  unfold distinctPairs
  refine Finset.card_bij (fun q _ ↦ (JumpBox.flipVec s q.1, q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨i, rfl⟩ := hq
    refine ⟨i, Prod.ext (funext fun v ↦ ?_) rfl⟩
    simp only [JumpBox.flipVec_apply]; cases s v <;> simp
  · intro q1 _ q2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    refine Prod.ext (funext fun v ↦ ?_) h2
    have hv := congrFun h1 v
    simp only [JumpBox.flipVec_apply] at hv
    split_ifs at hv <;> omega
  · intro q hq
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨i, rfl⟩ := hq
    refine ⟨(JumpBox.flipVec s (p i), w i), ⟨i, rfl⟩, Prod.ext (funext fun v ↦ ?_) rfl⟩
    simp only [JumpBox.flipVec_apply]; cases s v <;> simp

end DistinctPairs

/-- A minimal counterexample to Lemma 3.1 (`prop:localimprove`, `main.tex:607-614`), oriented
so that `x ≤ y` coordinatewise. -/
structure MinimalCounterexample (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The jump box `B`. -/
  B : JumpBox V
  /-- Lower endpoint `x ∈ B`. -/
  x : V → ℤ
  /-- Upper endpoint `y ∈ B`. -/
  y : V → ℤ
  /-- Number of `2`-step vectors `ℓ`. -/
  ℓ : ℕ
  /-- The `2`-step decomposition `p`. -/
  p : Fin ℓ → (V → ℤ)
  /-- Real weights `w`. -/
  w : Fin ℓ → ℝ
  /-- `x ∈ B`. -/
  hx : B.mem x
  /-- `y ∈ B`. -/
  hy : B.mem y
  /-- Coordinatewise orientation `x ≤ y`. -/
  hxy : ∀ v, x v ≤ y v
  /-- Distance `dist_B(x, y) = 4`. -/
  hdist : B.dist x y = 4
  /-- `p` is a `2`-step decomposition of `y - x`. -/
  hp : IsTwoStepDecomp x y p
  /-- No solution exists. -/
  hno : ∀ I : Finset (Fin ℓ), ¬ IsLocalImproveSol B x p w I
  /-- Minimality in `ℓ` (equivalently `‖y - x‖₁ = 2ℓ`). -/
  hmin_len : ∀ (B' : JumpBox V) (x' y' : V → ℤ) (ℓ' : ℕ) (p' : Fin ℓ' → (V → ℤ))
    (w' : Fin ℓ' → ℝ), ℓ' < ℓ → B'.mem x' → B'.mem y' → B'.dist x' y' = 4 →
    IsTwoStepDecomp x' y' p' → ∃ I : Finset (Fin ℓ'), IsLocalImproveSol B' x' p' w' I
  /-- Minimality in the number of distinct `(p_i, w_i)` pairs among instances of length `ℓ`. -/
  hmin_pairs : ∀ (B' : JumpBox V) (x' y' : V → ℤ) (p' : Fin ℓ → (V → ℤ)) (w' : Fin ℓ → ℝ),
    distinctPairs p' w' < distinctPairs p w → B'.mem x' → B'.mem y' → B'.dist x' y' = 4 →
    IsTwoStepDecomp x' y' p' → ∃ I : Finset (Fin ℓ), IsLocalImproveSol B' x' p' w' I

namespace MinimalCounterexample

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The active coordinate set `U = {v ∈ V | dist_{B(v)}(x(v), y(v)) ≥ 1}` (`main.tex:612`). -/
def activeSet (mc : MinimalCounterexample V) : Finset V :=
  Finset.univ.filter fun v ↦ 1 ≤ distCoord (mc.B.sets v) (mc.x v) (mc.y v)

/-- Positive-weight index set `I⁺ = {i ∈ [ℓ] | w_i > 0}` (`main.tex:728`). -/
noncomputable def posSet (mc : MinimalCounterexample V) : Finset (Fin mc.ℓ) :=
  Finset.univ.filter fun i ↦ 0 < mc.w i

/-- The vector `z⁺ = x + ∑_{i ∈ I⁺} p_i` (`main.tex:728`). -/
noncomputable def zPos (mc : MinimalCounterexample V) : V → ℤ :=
  mc.x + ∑ i ∈ mc.posSet, mc.p i

/-- Swap the roles of `x` and `y` and negate all axes, preserving `MinimalCounterexample`
(`rem:symmetry`, `main.tex:413-426`, `703`, `738-741`). -/
def swap (mc : MinimalCounterexample V) : MinimalCounterexample V where
  B := mc.B.flip (fun _ ↦ true)
  x := JumpBox.flipVec (fun _ ↦ true) mc.y
  y := JumpBox.flipVec (fun _ ↦ true) mc.x
  ℓ := mc.ℓ
  p := fun i ↦ JumpBox.flipVec (fun _ ↦ true) (-mc.p i)
  w := fun i ↦ -mc.w i
  hx := (mc.B.mem_flip_iff (fun _ ↦ true) mc.y).mpr mc.hy
  hy := (mc.B.mem_flip_iff (fun _ ↦ true) mc.x).mpr mc.hx
  hxy := fun v ↦ by simp only [JumpBox.flipVec_apply, ↓reduceIte]; exact neg_le_neg (mc.hxy v)
  hdist := by rw [mc.B.dist_flip, mc.B.dist_comm]; exact mc.hdist
  hp := JumpBox.isTwoStepDecomp_flipVec (fun _ ↦ true) mc.hp.neg
  hno := fun I hI ↦ by
    rw [localImproveSol_flip] at hI
    have hI' := (localImproveSol_compl mc.hdist mc.hp Iᶜ).mpr (by simpa using hI)
    exact mc.hno Iᶜ hI'
  hmin_len := mc.hmin_len
  hmin_pairs := fun B' x' y' p' w' hlt ↦ by
    have hcard : distinctPairs (fun i ↦ JumpBox.flipVec (fun _ ↦ true) (-mc.p i))
        (fun i ↦ -mc.w i) = distinctPairs mc.p mc.w := by
      unfold distinctPairs
      refine Finset.card_bij (fun q _ ↦ (JumpBox.flipVec (fun _ ↦ true) (-q.1), -q.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq ⊢
        obtain ⟨i, rfl⟩ := hq
        refine ⟨i, Prod.ext ?_ (neg_neg _).symm⟩
        ext v; simp [JumpBox.flipVec_apply]
      · intro q1 _ q2 _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        refine Prod.ext (funext fun v ↦ ?_) (by linarith)
        have hv := congrFun h1 v
        simp only [JumpBox.flipVec_apply, ↓reduceIte, Pi.neg_apply] at hv
        omega
      · intro q hq
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq ⊢
        obtain ⟨i, rfl⟩ := hq
        exact ⟨(JumpBox.flipVec (fun _ ↦ true) (-mc.p i), -mc.w i), ⟨i, rfl⟩,
          Prod.ext (funext fun v ↦ by simp [JumpBox.flipVec_apply]) (neg_neg _)⟩
    rw [hcard] at hlt
    exact mc.hmin_pairs B' x' y' p' w' hlt

/-- Every `p_i` in an oriented minimal counterexample equals `χ_a + χ_b` for some `a, b ∈ V`. -/
theorem exists_charVec_add (mc : MinimalCounterexample V) (i : Fin mc.ℓ) :
    ∃ a b : V, mc.p i = charVec a + charVec b :=
  (l1Norm_eq_two_of_nonneg_iff fun v ↦ mc.hp.coord_nonneg (mc.hxy v) i).mp (mc.hp.norm_eq i)

/-- Removing index `i` from a `Fin ℓ` sum (`ℓ = m + 1`) splits out `f i` plus the `Fin m` sum
along `succAbove`. -/
private theorem sum_eq_add_sum_succAbove {M : Type*} [AddCommMonoid M] {ℓ m : ℕ} (hm : ℓ = m + 1)
    (i : Fin ℓ) (f : Fin ℓ → M) :
    ∑ j : Fin ℓ, f j =
      f i + ∑ k : Fin m, f (finCongr hm.symm ((finCongr hm i).succAbove k)) := by
  let eFin : Fin (m + 1) ≃ Fin ℓ := finCongr hm.symm
  let i₀ : Fin (m + 1) := finCongr hm i
  have h0 : ∑ j : Fin ℓ, f j = ∑ j : Fin (m + 1), f (eFin j) := (Equiv.sum_comp eFin f).symm
  rw [h0, ← Finset.add_sum_erase Finset.univ (fun j ↦ f (eFin j)) (Finset.mem_univ i₀)]
  congr 1
  refine (Finset.sum_bij (fun k _ ↦ i₀.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
  exact ⟨k, Finset.mem_univ k, rfl⟩

omit [DecidableEq V] in
/-- Removing one `2`-step vector from a decomposition reduces `ℓ` by `1`. -/
private theorem isTwoStepDecomp_of_sub_two {x y x' y' : V → ℤ} {m : ℕ}
    {p' : Fin m → (V → ℤ)} (hnorm : ∀ k, l1Norm (p' k) = 2)
    (hl1_orig : l1Norm (y - x) = 2 * (m + 1)) (hsum : y' - x' = ∑ k : Fin m, p' k)
    (v_diff : V → ℤ) (hv2 : l1Norm v_diff = 2) (hdiff : y - x = (y' - x') + v_diff) :
    IsTwoStepDecomp x' y' p' := by
  rw [isTwoStepDecomp_iff]
  refine ⟨hnorm, ?_, hsum⟩
  have hle1 : l1Norm (y' - x') ≤ 2 * m := by
    rw [hsum]
    calc
      l1Norm (∑ k : Fin m, p' k) ≤ ∑ k : Fin m, l1Norm (p' k) := l1Norm_sum_le _ _
      _ = ∑ _k : Fin m, 2 := Finset.sum_congr rfl fun k _ ↦ hnorm k
      _ = 2 * m := by simp [Nat.mul_comm]
  have htri : l1Norm (y - x) ≤ l1Norm (y' - x') + l1Norm v_diff := by
    rw [hdiff]; exact l1Norm_add_le _ _
  omega

/-- **Claim 4.1 (`clm:03`, `main.tex:619-651`)**: Every `p_i` is supported on `U`, i.e.,
`p_i = χ_a + χ_b` with `a, b ∈ U`. -/
theorem claim_support_subset_U (mc : MinimalCounterexample V) (i : Fin mc.ℓ) :
    ∃ a ∈ mc.activeSet, ∃ b ∈ mc.activeSet, mc.p i = charVec a + charVec b := by
  obtain ⟨a, b, hab⟩ := mc.exists_charVec_add i
  suffices hmem : ∀ c : V, 0 < mc.p i c → c ∈ mc.activeSet by
    refine ⟨a, hmem a ?_, b, hmem b ?_, hab⟩
    · have := charVec_nonneg b a; simp only [hab, Pi.add_apply, charVec_self]; omega
    · have := charVec_nonneg a b; simp only [hab, Pi.add_apply, charVec_self]; omega
  intro c hpic
  by_contra hcU
  have hdc : distCoord (mc.B.sets c) (mc.x c) (mc.y c) = 0 := by
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcU; omega
  have hℓpos : 0 < mc.ℓ := Nat.pos_of_ne_zero fun h ↦ by
    have : (i : ℕ) < mc.ℓ := i.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓpos)
  let emb : Fin m ↪ Fin mc.ℓ :=
    ⟨fun k ↦ finCongr hm.symm ((finCongr hm i).succAbove k),
      (finCongr hm.symm).injective.comp Fin.succAbove_right_injective⟩
  have hi_not_range : ∀ k : Fin m, emb k ≠ i := fun k h ↦ by
    have : (finCongr hm i).succAbove k = finCongr hm i :=
      (finCongr hm.symm).injective (by simpa [emb] using h)
    exact Fin.succAbove_ne (finCongr hm i) k this
  obtain ⟨a', ha'⟩ : ∃ a' : V, mc.p i = charVec a' + charVec c := by
    have hv := congrFun hab c; simp only [Pi.add_apply, charVec_apply] at hv
    by_cases hca : c = a
    · exact ⟨b, by rw [hab, hca, add_comm]⟩
    · by_cases hcb : c = b
      · exact ⟨a, by rw [hab, hcb]⟩
      · simp [hca, hcb] at hv; omega
  have hev_yx : Even (mc.y c - mc.x c) :=
    (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap c) (mc.hx.coord c) (mc.hy.coord c)
      (mc.hxy c) hdc (mc.hxy c) le_rfl).mp (mc.hy.coord c)
  have hdiff_ge : 2 ≤ mc.y c - mc.x c := by
    have hsum : ∑ j : Fin mc.ℓ, mc.p j c = mc.y c - mc.x c := by
      have hv := congrFun mc.hp.sum_eq c; simpa [Finset.sum_apply] using hv.symm
    have hle := Finset.single_le_sum (fun j _ ↦ mc.hp.coord_nonneg (mc.hxy c) j)
      (Finset.mem_univ i)
    obtain ⟨r, hr⟩ := hev_yx; omega
  have hy_sub_mem : mc.y c - 2 ∈ mc.B.sets c :=
    (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap c) (mc.hx.coord c) (mc.hy.coord c)
      (mc.hxy c) hdc (by omega) (by omega)).mpr
      (by obtain ⟨r, hr⟩ := hev_yx; exact ⟨r - 1, by omega⟩)
  have hy_sub_dist : distCoord (mc.B.sets c) (mc.x c) (mc.y c - 2) = 0 := by
    have := distCoord_add_of_le (mc.B.sets c) (show mc.x c ≤ mc.y c - 2 by omega)
      (show mc.y c - 2 ≤ mc.y c by omega)
    omega
  let y' : V → ℤ := mc.y - (charVec c + charVec c)
  have hy'_c : y' c = mc.y c - 2 := by
    simp only [y', Pi.sub_apply, Pi.add_apply, charVec_self]; omega
  have hy'_mem : mc.B.mem y' := (mc.B.mem_iff y').mpr fun v ↦ by
    by_cases hvc : v = c
    · subst hvc; rw [hy'_c]; exact hy_sub_mem
    · have : y' v = mc.y v := by simp [y', hvc]
      rw [this]; exact mc.hy.coord v
  have hy'_dist : mc.B.dist mc.x y' = 4 := by
    have heq : mc.B.dist mc.x y' = mc.B.dist mc.x mc.y := by
      rw [mc.B.dist_eq_sum, mc.B.dist_eq_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hvc : v = c
      · subst hvc; rw [hy'_c, hy_sub_dist, hdc]
      · have : y' v = mc.y v := by simp [y', hvc]
        rw [this]
    rw [heq, mc.hdist]
  have hlift_c : ∀ (z : V → ℤ), mc.B.mem z → mc.B.dist mc.x z = 2 →
      mc.x c ≤ z c → z c ≤ mc.y c - 2 →
      mc.B.mem (z + (charVec c + charVec c)) ∧
      mc.B.dist mc.x (z + (charVec c + charVec c)) = 2 := by
    intro z hz hzd hlo hhi
    have hzc_even : Even (z c - mc.x c) :=
      (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap c) (mc.hx.coord c) (mc.hy.coord c)
        (mc.hxy c) hdc hlo (by omega)).mp (hz.coord c)
    have hzp2 : z c + 2 ∈ mc.B.sets c :=
      (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap c) (mc.hx.coord c) (mc.hy.coord c)
        (mc.hxy c) hdc (by omega) (by omega)).mpr
        (by obtain ⟨r, hr⟩ := hzc_even; exact ⟨r + 1, by omega⟩)
    refine ⟨(mc.B.mem_iff _).mpr fun v ↦ ?_, ?_⟩
    · by_cases hvc : v = c
      · subst hvc
        have : (z + (charVec v + charVec v)) v = z v + 2 := by
          simp only [Pi.add_apply, charVec_self]; omega
        rw [this]; exact hzp2
      · have : (z + (charVec c + charVec c)) v = z v := by simp [hvc]
        rw [this]; exact hz.coord v
    · have hEq : mc.B.dist mc.x (z + (charVec c + charVec c)) = mc.B.dist mc.x z := by
        rw [mc.B.dist_eq_sum, mc.B.dist_eq_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvc : v = c
        · subst hvc
          have hval : (z + (charVec v + charVec v)) v = z v + 2 := by
            simp only [Pi.add_apply, charVec_self]; omega
          have hd1 : distCoord (mc.B.sets v) (mc.x v) (z v) = 0 := by
            have := distCoord_add_of_le (mc.B.sets v) hlo (by omega : z v ≤ mc.y v); omega
          have hd2 : distCoord (mc.B.sets v) (mc.x v) (z v + 2) = 0 := by
            have := distCoord_add_of_le (mc.B.sets v) (show mc.x v ≤ z v + 2 by omega)
              (by omega : z v + 2 ≤ mc.y v)
            omega
          rw [hval, hd1, hd2]
        · have : (z + (charVec c + charVec c)) v = z v := by simp [hvc]
          rw [this]
      rw [hEq, hzd]
  have hsum_p_split := sum_eq_add_sum_succAbove hm i mc.p
  have hsum_w_split := sum_eq_add_sum_succAbove hm i mc.w
  by_cases ha'c : a' = c
  · -- Subcase 1: `p i = 2 χ_c`.
    subst ha'c
    let p' : Fin m → (V → ℤ) := fun k ↦ mc.p (emb k)
    let w' : Fin m → ℝ := fun k ↦ mc.w (emb k)
    have hsum_p' : y' - mc.x = ∑ k : Fin m, p' k := by
      ext v
      have h1 := congrFun hsum_p_split v
      have h2 := congrFun mc.hp.sum_eq v
      have h3 := congrFun ha' v
      simp only [y', p', emb, Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply] at h1 h2 h3 ⊢
      omega
    have hp' : IsTwoStepDecomp mc.x y' p' :=
      isTwoStepDecomp_of_sub_two (fun k ↦ mc.hp.norm_eq _) (by rw [mc.hp.l1Norm_eq, hm]) hsum_p'
        (charVec a' + charVec a') (l1Norm_two_charVec a')
        (by ext v; simp only [y', Pi.sub_apply, Pi.add_apply]; omega)
    obtain ⟨I, hI⟩ := mc.hmin_len mc.B mc.x y' m p' w' (by omega) mc.hx hy'_mem hy'_dist hp'
    rw [isLocalImproveSol_iff] at hI
    let J : Finset (Fin mc.ℓ) := I.map emb
    have hi_not_J : i ∉ J := by
      simp only [J, Finset.mem_map, not_exists, not_and]; intro k _ h; exact hi_not_range k h
    have hsum_J_p : ∑ j ∈ J, mc.p j = ∑ k ∈ I, p' k := by simp [J, p']
    have hsum_J_w : ∑ j ∈ J, mc.w j = ∑ k ∈ I, w' k := by simp [J, w']
    rcases le_or_gt 0 (∑ k ∈ I, w' k) with h0 | h0
    · exact mc.hno J (isLocalImproveSol_iff.mpr ⟨by rw [hsum_J_p]; exact hI.1,
        by rw [hsum_J_p]; exact hI.2.1,
        by rw [hsum_J_w]; exact (min_le_left _ _).trans h0⟩)
    · have hw_ge : ∑ k : Fin m, w' k ≤ ∑ k ∈ I, w' k := by
        have h3 := hI.2.2
        rcases le_total 0 (∑ k : Fin m, w' k) with hp0 | hn0
        · rw [min_eq_left hp0] at h3; linarith
        · rw [min_eq_right hn0] at h3; exact h3
      have hz_bet := hp'.partial_between I a'
      rw [min_eq_left (by omega), max_eq_right (by omega), hy'_c] at hz_bet
      obtain ⟨hmem_p2, hdist_p2⟩ := hlift_c (mc.x + ∑ k ∈ I, p' k) hI.1 hI.2.1 hz_bet.1 hz_bet.2
      have hJi_vec : mc.x + ∑ j ∈ insert i J, mc.p j =
          (mc.x + ∑ k ∈ I, p' k) + (charVec a' + charVec a') := by
        rw [Finset.sum_insert hi_not_J, hsum_J_p, ha']
        ext v; simp only [Pi.add_apply]; omega
      refine mc.hno (insert i J) (isLocalImproveSol_iff.mpr ⟨by rw [hJi_vec]; exact hmem_p2,
        by rw [hJi_vec]; exact hdist_p2, ?_⟩)
      change ∑ j : Fin mc.ℓ, mc.w j = mc.w i + ∑ k : Fin m, w' k at hsum_w_split
      rw [Finset.sum_insert hi_not_J, hsum_J_w, hsum_w_split]
      exact (min_le_right _ _).trans (by linarith)
  · -- Subcase 2: `a' ≠ c`, merge `p i = χ_{a'} + χ_c` with `p i' = χ_{b'} + χ_c`.
    have hpi_c : mc.p i c = 1 := by simp [ha', Ne.symm ha'c]
    have hsum_rem : ∑ k : Fin m, mc.p (emb k) c = mc.y c - mc.x c - 1 := by
      have h1 := congrFun hsum_p_split c
      have h2 := congrFun mc.hp.sum_eq c
      simp only [emb, Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply] at h1 h2 ⊢
      omega
    have hex_k' : ∃ k' : Fin m, mc.p (emb k') c = 1 := by
      by_contra h
      push Not at h
      have hdiv : (2 : ℤ) ∣ ∑ k : Fin m, mc.p (emb k) c := by
        refine Finset.dvd_sum fun k _ ↦ ?_
        obtain ⟨u, v, huv⟩ := mc.exists_charVec_add (emb k)
        have hv := congrFun huv c; simp only [Pi.add_apply, charVec_apply] at hv
        have hne1 := h k
        split_ifs at hv
        · exact ⟨1, by omega⟩
        · omega
        · omega
        · exact ⟨0, by omega⟩
      obtain ⟨r, hr⟩ := hev_yx
      obtain ⟨s, hs⟩ := hdiv
      omega
    obtain ⟨k', hk'c⟩ := hex_k'
    let i' : Fin mc.ℓ := emb k'
    obtain ⟨u', v', hu'v'⟩ := mc.exists_charVec_add i'
    obtain ⟨b', hb'⟩ : ∃ b' : V, mc.p i' = charVec b' + charVec c := by
      have hv := congrFun hu'v' c; simp only [Pi.add_apply, charVec_apply] at hv
      by_cases hcu : c = u'
      · exact ⟨v', by rw [hu'v', hcu, add_comm]⟩
      · by_cases hcv : c = v'
        · exact ⟨u', by rw [hu'v', hcv]⟩
        · simp only [hcu, hcv, ↓reduceIte] at hv; dsimp only [i'] at hv; omega
    let p' : Fin m → (V → ℤ) := fun k ↦ if k = k' then charVec a' + charVec b' else mc.p (emb k)
    let w' : Fin m → ℝ := fun k ↦ if k = k' then mc.w i + mc.w i' else mc.w (emb k)
    have hsum_p' : y' - mc.x = ∑ k : Fin m, p' k := by
      have hs1 : ∑ k : Fin m, p' k =
          (charVec a' + charVec b') + ∑ k ∈ Finset.univ.erase k', mc.p (emb k) := by
        rw [← Finset.add_sum_erase Finset.univ p' (Finset.mem_univ k')]
        congr 1
        · simp [p']
        · exact Finset.sum_congr rfl fun k hk ↦ by simp [p', (Finset.mem_erase.mp hk).1]
      have hs2 : ∑ k : Fin m, mc.p (emb k) =
          mc.p i' + ∑ k ∈ Finset.univ.erase k', mc.p (emb k) := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ mc.p (emb k)) (Finset.mem_univ k')]
      ext v
      have h1 := congrFun hsum_p_split v
      have h2 := congrFun mc.hp.sum_eq v
      have h3 := congrFun hs1 v
      have h4 := congrFun hs2 v
      have ha'v := congrFun ha' v
      have hb'v := congrFun hb' v
      simp only [y', emb, Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply] at h1 h2 h3 h4 ha'v hb'v ⊢
      omega
    have hl1_p' : ∀ k, l1Norm (p' k) = 2 := fun k ↦ by
      dsimp only [p']; split_ifs
      · exact l1Norm_charVec_add_charVec a' b'
      · exact mc.hp.norm_eq _
    have hp' : IsTwoStepDecomp mc.x y' p' :=
      isTwoStepDecomp_of_sub_two hl1_p' (by rw [mc.hp.l1Norm_eq, hm]) hsum_p'
        (charVec c + charVec c) (l1Norm_two_charVec c)
        (by ext v; simp only [y', Pi.sub_apply, Pi.add_apply]; omega)
    obtain ⟨I, hI⟩ := mc.hmin_len mc.B mc.x y' m p' w' (by omega) mc.hx hy'_mem hy'_dist hp'
    rw [isLocalImproveSol_iff] at hI
    have hsum_all_w : ∑ j : Fin mc.ℓ, mc.w j = ∑ k : Fin m, w' k := by
      change ∑ j : Fin mc.ℓ, mc.w j = mc.w i + ∑ k : Fin m, mc.w (emb k) at hsum_w_split
      rw [hsum_w_split, ← Finset.add_sum_erase Finset.univ (fun k ↦ mc.w (emb k))
        (Finset.mem_univ k'), ← Finset.add_sum_erase Finset.univ w' (Finset.mem_univ k')]
      have hrest : ∑ k ∈ Finset.univ.erase k', w' k =
          ∑ k ∈ Finset.univ.erase k', mc.w (emb k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [w', (Finset.mem_erase.mp hk).1]
      simp only [w', ↓reduceIte, hrest, i']; ring
    by_cases hk'I : k' ∈ I
    · let J0 : Finset (Fin mc.ℓ) := (I.erase k').map emb
      have hi_not_J0 : i ∉ J0 := by
        simp only [J0, Finset.mem_map, not_exists, not_and]; intro k _ h; exact hi_not_range k h
      have hi'_not_J0 : i' ∉ J0 := by
        simp only [J0, Finset.mem_map, Finset.mem_erase, not_exists, not_and]
        intro k hk h; exact hk.1 (emb.injective h)
      have hi_ne_i' : i ≠ i' := (hi_not_range k').symm
      let J : Finset (Fin mc.ℓ) := insert i (insert i' J0)
      have hi_not : i ∉ insert i' J0 := by simp [hi_ne_i', hi_not_J0]
      have hvec : mc.x + ∑ j ∈ J, mc.p j =
          (mc.x + ∑ k ∈ I, p' k) + (charVec c + charVec c) := by
        have hJ_sum : ∑ j ∈ J, mc.p j = mc.p i + mc.p i' + ∑ k ∈ I.erase k', p' k := by
          rw [Finset.sum_insert hi_not, Finset.sum_insert hi'_not_J0]
          have hJ0 : ∑ j ∈ J0, mc.p j = ∑ k ∈ I.erase k', p' k := by
            simp only [J0, Finset.sum_map]
            exact Finset.sum_congr rfl fun k hk ↦ by simp [p', (Finset.mem_erase.mp hk).1]
          rw [hJ0, add_assoc]
        have hI_sum : ∑ k ∈ I, p' k = (charVec a' + charVec b') + ∑ k ∈ I.erase k', p' k := by
          rw [← Finset.add_sum_erase I p' hk'I]; simp [p']
        ext v
        have hJv := congrFun hJ_sum v; have hIv := congrFun hI_sum v
        have ha'v := congrFun ha' v; have hb'v := congrFun hb' v
        simp only [Pi.add_apply, Finset.sum_apply] at hJv hIv ha'v hb'v ⊢
        omega
      have hwJ : ∑ j ∈ J, mc.w j = ∑ k ∈ I, w' k := by
        rw [Finset.sum_insert hi_not, Finset.sum_insert hi'_not_J0,
          ← Finset.add_sum_erase I w' hk'I]
        have hJ0 : ∑ j ∈ J0, mc.w j = ∑ k ∈ I.erase k', w' k := by
          simp only [J0, Finset.sum_map]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [w', (Finset.mem_erase.mp hk).1]
        simp only [w', ↓reduceIte, hJ0]; ring
      have hz_bet := hp'.partial_between I c
      rw [min_eq_left (by omega), max_eq_right (by omega), hy'_c] at hz_bet
      obtain ⟨hmem_p2, hdist_p2⟩ := hlift_c (mc.x + ∑ k ∈ I, p' k) hI.1 hI.2.1 hz_bet.1 hz_bet.2
      exact mc.hno J (isLocalImproveSol_iff.mpr ⟨by rw [hvec]; exact hmem_p2,
        by rw [hvec]; exact hdist_p2,
        by rw [hwJ, hsum_all_w]; exact hI.2.2⟩)
    · let J : Finset (Fin mc.ℓ) := I.map emb
      have hvec : ∑ j ∈ J, mc.p j = ∑ k ∈ I, p' k := by
        simp only [J, Finset.sum_map]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hne : k ≠ k' := fun h ↦ hk'I (h ▸ hk); simp [p', hne]
      have hwJ : ∑ j ∈ J, mc.w j = ∑ k ∈ I, w' k := by
        simp only [J, Finset.sum_map]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hne : k ≠ k' := fun h ↦ hk'I (h ▸ hk); simp [w', hne]
      exact mc.hno J (isLocalImproveSol_iff.mpr ⟨by rw [hvec]; exact hI.1,
        by rw [hvec]; exact hI.2.1,
        by rw [hwJ, hsum_all_w]; exact hI.2.2⟩)

/-- Consequence of Claim 4.1 (`main.tex:621`): `x(v) = y(v)` for all `v ∉ U`. -/
theorem eq_of_notMem_activeSet (mc : MinimalCounterexample V) {v : V}
    (hv : v ∉ mc.activeSet) : mc.x v = mc.y v := by
  have hsum : ∑ i : Fin mc.ℓ, mc.p i v = mc.y v - mc.x v := by
    have hu := congrFun mc.hp.sum_eq v; simpa [Finset.sum_apply] using hu.symm
  have hzero : ∑ i : Fin mc.ℓ, mc.p i v = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := mc.claim_support_subset_U i
    have hva : v ≠ a := fun h ↦ hv (h ▸ ha)
    have hvb : v ≠ b := fun h ↦ hv (h ▸ hb)
    simp [hab, hva, hvb]
  omega

/-- Auxiliary proof of Claim 4.2 under the assumption `0 ≤ w i`. -/
private theorem claim_no_double_on_dist_one_of_nonneg (mc : MinimalCounterexample V)
    (i : Fin mc.ℓ) {a : V} (hda : distCoord (mc.B.sets a) (mc.x a) (mc.y a) = 1)
    (hwi : 0 ≤ mc.w i) : mc.p i ≠ charVec a + charVec a := by
  intro hpi
  have hℓpos : 0 < mc.ℓ := Nat.pos_of_ne_zero fun h ↦ by
    have : (i : ℕ) < mc.ℓ := i.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓpos)
  let emb : Fin m ↪ Fin mc.ℓ :=
    ⟨fun k ↦ finCongr hm.symm ((finCongr hm i).succAbove k),
      (finCongr hm.symm).injective.comp Fin.succAbove_right_injective⟩
  have hi_not_range : ∀ k : Fin m, emb k ≠ i := fun k h ↦ by
    have : (finCongr hm i).succAbove k = finCongr hm i :=
      (finCongr hm.symm).injective (by simpa [emb] using h)
    exact Fin.succAbove_ne (finCongr hm i) k this
  have hsum_all_p := sum_eq_add_sum_succAbove hm i mc.p
  have hsum_all_w := sum_eq_add_sum_succAbove hm i mc.w
  have hya_ge : mc.x a + 2 ≤ mc.y a := by
    have hv := congrFun mc.hp.sum_eq a
    have h1 := congrFun hsum_all_p a
    have hpi_a : mc.p i a = 2 := by simp only [hpi, Pi.add_apply, charVec_self]; omega
    have hnn : 0 ≤ ∑ k : Fin m, mc.p (emb k) a :=
      Finset.sum_nonneg fun k _ ↦ mc.hp.coord_nonneg (mc.hxy a) (emb k)
    simp only [emb, Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.add_apply,
      Finset.sum_apply] at hv h1 hnn
    omega
  by_cases hx1 : mc.x a + 1 ∈ mc.B.sets a
  · -- Case 2: `x(a) + 1 ∈ B(a)`.
    have hd_x1_y : distCoord (mc.B.sets a) (mc.x a + 1) (mc.y a) = 0 := by
      have hstep : distCoord (mc.B.sets a) (mc.x a) (mc.x a + 1) = 1 := by
        rw [distCoord_succ_right, ite_eq_left ⟨mc.hx.coord a, hx1⟩]
      have hadd := distCoord_add_of_le (mc.B.sets a) (show mc.x a ≤ mc.x a + 1 by omega)
        (show mc.x a + 1 ≤ mc.y a by omega)
      omega
    have hev_yx1 : Even (mc.y a - (mc.x a + 1)) :=
      (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap a) hx1 (mc.hy.coord a)
        (by omega) hd_x1_y (by omega) le_rfl).mp (mc.hy.coord a)
    have hya_ge3 : mc.x a + 3 ≤ mc.y a := by obtain ⟨r, hr⟩ := hev_yx1; omega
    have hsum_rem : ∑ k : Fin m, mc.p (emb k) a = mc.y a - mc.x a - 2 := by
      have hv := congrFun mc.hp.sum_eq a
      have h1 := congrFun hsum_all_p a
      have hpi_a : mc.p i a = 2 := by simp only [hpi, Pi.add_apply, charVec_self]; omega
      simp only [emb, Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply] at hv h1 ⊢
      omega
    have hex_k' : ∃ k' : Fin m, mc.p (emb k') a = 1 := by
      by_contra h
      push Not at h
      have hdiv : (2 : ℤ) ∣ ∑ k : Fin m, mc.p (emb k) a := by
        refine Finset.dvd_sum fun k _ ↦ ?_
        obtain ⟨u, v, huv⟩ := mc.exists_charVec_add (emb k)
        have hvu := congrFun huv a; simp only [Pi.add_apply, charVec_apply] at hvu
        have hne1 := h k
        split_ifs at hvu
        · exact ⟨1, by omega⟩
        · omega
        · omega
        · exact ⟨0, by omega⟩
      obtain ⟨r, hr⟩ := hev_yx1
      obtain ⟨s, hs⟩ := hdiv
      omega
    obtain ⟨k', hk'a⟩ := hex_k'
    let y' : V → ℤ := mc.y - (charVec a + charVec a)
    let p' : Fin m → (V → ℤ) := fun k ↦ mc.p (emb k)
    let w' : Fin m → ℝ := fun k ↦ if k = k' then mc.w i + mc.w (emb k') else mc.w (emb k)
    have hy'a_mem : mc.y a - 2 ∈ mc.B.sets a :=
      (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap a) hx1 (mc.hy.coord a)
        (by omega) hd_x1_y (by omega) (by omega)).mpr
        (by obtain ⟨r, hr⟩ := hev_yx1; exact ⟨r - 1, by omega⟩)
    have hy'_a : y' a = mc.y a - 2 := by
      simp only [y', Pi.sub_apply, Pi.add_apply, charVec_self]; omega
    have hy'_mem : mc.B.mem y' := (mc.B.mem_iff y').mpr fun v ↦ by
      by_cases hva : v = a
      · subst hva; rw [hy'_a]; exact hy'a_mem
      · have : y' v = mc.y v := by simp [y', hva]
        rw [this]; exact mc.hy.coord v
    have hy'_dist : mc.B.dist mc.x y' = 4 := by
      have heq : mc.B.dist mc.x y' = mc.B.dist mc.x mc.y := by
        rw [mc.B.dist_eq_sum, mc.B.dist_eq_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hva : v = a
        · subst hva
          have hd_x1 : distCoord (mc.B.sets v) (mc.x v) (mc.x v + 1) = 1 := by
            rw [distCoord_succ_right, ite_eq_left ⟨mc.hx.coord v, hx1⟩]
          have hd_mid : distCoord (mc.B.sets v) (mc.x v + 1) (mc.y v - 2) = 0 := by
            have := distCoord_add_of_le (mc.B.sets v) (show mc.x v + 1 ≤ mc.y v - 2 by omega)
              (show mc.y v - 2 ≤ mc.y v by omega)
            omega
          have htot := distCoord_add_of_le (mc.B.sets v) (show mc.x v ≤ mc.x v + 1 by omega)
            (by omega : mc.x v + 1 ≤ mc.y v - 2)
          rw [hy'_a, hda]; omega
        · have : y' v = mc.y v := by simp [y', hva]
          rw [this]
      rw [heq, mc.hdist]
    have hsum_p' : y' - mc.x = ∑ k : Fin m, p' k := by
      ext v
      have h1 := congrFun mc.hp.sum_eq v
      have h2 := congrFun hsum_all_p v
      have h3 := congrFun hpi v
      simp only [y', p', emb, Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply] at h1 h2 h3 ⊢
      omega
    have hp' : IsTwoStepDecomp mc.x y' p' :=
      isTwoStepDecomp_of_sub_two (fun k ↦ mc.hp.norm_eq _) (by rw [mc.hp.l1Norm_eq, hm]) hsum_p'
        (charVec a + charVec a) (l1Norm_two_charVec a)
        (by ext v; simp only [y', Pi.sub_apply, Pi.add_apply]; omega)
    obtain ⟨I, hI⟩ := mc.hmin_len mc.B mc.x y' m p' w' (by omega) mc.hx hy'_mem hy'_dist hp'
    rw [isLocalImproveSol_iff] at hI
    have hsum_w' : ∑ k : Fin m, w' k = ∑ j : Fin mc.ℓ, mc.w j := by
      change ∑ j : Fin mc.ℓ, mc.w j = mc.w i + ∑ k : Fin m, mc.w (emb k) at hsum_all_w
      rw [hsum_all_w, ← Finset.add_sum_erase Finset.univ w' (Finset.mem_univ k'),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ mc.w (emb k)) (Finset.mem_univ k')]
      have hrest : ∑ k ∈ Finset.univ.erase k', w' k =
          ∑ k ∈ Finset.univ.erase k', mc.w (emb k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [w', (Finset.mem_erase.mp hk).1]
      simp only [w', ↓reduceIte, hrest]; ring
    by_cases hk'I : k' ∈ I
    · let J0 : Finset (Fin mc.ℓ) := I.map emb
      have hi_not_J0 : i ∉ J0 := by
        simp only [J0, Finset.mem_map, not_exists, not_and]; intro k _ h; exact hi_not_range k h
      let J : Finset (Fin mc.ℓ) := insert i J0
      set z := mc.x + ∑ k ∈ I, p' k
      have hJ_vec : mc.x + ∑ j ∈ J, mc.p j = z + (charVec a + charVec a) := by
        rw [Finset.sum_insert hi_not_J0, hpi]
        have hJ0 : ∑ j ∈ J0, mc.p j = ∑ k ∈ I, p' k := by simp [J0, p']
        rw [hJ0]; ext v; simp only [z, Pi.add_apply]; omega
      have hwJ : ∑ j ∈ J, mc.w j = ∑ k ∈ I, w' k := by
        rw [Finset.sum_insert hi_not_J0, ← Finset.add_sum_erase I w' hk'I]
        have hJ0 : ∑ j ∈ J0, mc.w j = mc.w (emb k') + ∑ k ∈ I.erase k', w' k := by
          simp only [J0, Finset.sum_map]
          rw [← Finset.add_sum_erase I (fun k ↦ mc.w (emb k)) hk'I]
          congr 1
          exact Finset.sum_congr rfl fun k hk ↦ by simp [w', (Finset.mem_erase.mp hk).1]
        simp only [w', ↓reduceIte, hJ0]; ring
      have hza_ge : mc.x a + 1 ≤ z a := by
        have hle : p' k' a ≤ ∑ k ∈ I, p' k a :=
          Finset.single_le_sum (fun k _ ↦ mc.hp.coord_nonneg (mc.hxy a) (emb k)) hk'I
        simp only [z, Pi.add_apply, Finset.sum_apply, p'] at hle ⊢; omega
      have hza_le : z a ≤ mc.y a - 2 := by
        have hb := hp'.partial_between I a
        rw [max_eq_right (by omega), hy'_a] at hb; exact hb.2
      have hza_even : Even (z a - (mc.x a + 1)) :=
        (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap a) hx1 (mc.hy.coord a)
          (by omega) hd_x1_y hza_ge (by omega)).mp (hI.1.coord a)
      have hz_p2_mem : z a + 2 ∈ mc.B.sets a :=
        (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap a) hx1 (mc.hy.coord a)
          (by omega) hd_x1_y (by omega) (by omega)).mpr
          (by obtain ⟨r, hr⟩ := hza_even; exact ⟨r + 1, by omega⟩)
      refine mc.hno J (isLocalImproveSol_iff.mpr ⟨?_, ?_, ?_⟩)
      · rw [hJ_vec]
        refine (mc.B.mem_iff _).mpr fun v ↦ ?_
        by_cases hva : v = a
        · subst hva
          have : (z + (charVec v + charVec v)) v = z v + 2 := by
            simp only [Pi.add_apply, charVec_self]; omega
          rw [this]; exact hz_p2_mem
        · have : (z + (charVec a + charVec a)) v = z v := by simp [hva]
          rw [this]; exact hI.1.coord v
      · rw [hJ_vec]
        have hEq : mc.B.dist mc.x (z + (charVec a + charVec a)) = mc.B.dist mc.x z := by
          rw [mc.B.dist_eq_sum, mc.B.dist_eq_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hva : v = a
          · subst hva
            have hval : (z + (charVec v + charVec v)) v = z v + 2 := by
              simp only [Pi.add_apply, charVec_self]; omega
            have hd_x1 : distCoord (mc.B.sets v) (mc.x v) (mc.x v + 1) = 1 := by
              rw [distCoord_succ_right, ite_eq_left ⟨mc.hx.coord v, hx1⟩]
            have hd1 : distCoord (mc.B.sets v) (mc.x v + 1) (z v) = 0 := by
              have := distCoord_add_of_le (mc.B.sets v) hza_ge (by omega : z v ≤ mc.y v); omega
            have hd2 : distCoord (mc.B.sets v) (mc.x v + 1) (z v + 2) = 0 := by
              have := distCoord_add_of_le (mc.B.sets v) (show mc.x v + 1 ≤ z v + 2 by omega)
                (by omega : z v + 2 ≤ mc.y v)
              omega
            have htot1 := distCoord_add_of_le (mc.B.sets v) (show mc.x v ≤ mc.x v + 1 by omega)
              hza_ge
            have htot2 := distCoord_add_of_le (mc.B.sets v) (show mc.x v ≤ mc.x v + 1 by omega)
              (show mc.x v + 1 ≤ z v + 2 by omega)
            rw [hval]; omega
          · have : (z + (charVec a + charVec a)) v = z v := by simp [hva]
            rw [this]
        rw [hEq]; exact hI.2.1
      · rw [hwJ, ← hsum_w']; exact hI.2.2
    · let J : Finset (Fin mc.ℓ) := I.map emb
      have hJ_vec : ∑ j ∈ J, mc.p j = ∑ k ∈ I, p' k := by simp [J, p']
      have hwJ : ∑ j ∈ J, mc.w j = ∑ k ∈ I, w' k := by
        simp only [J, Finset.sum_map]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hne : k ≠ k' := fun h ↦ hk'I (h ▸ hk); simp [w', hne]
      exact mc.hno J (isLocalImproveSol_iff.mpr ⟨by rw [hJ_vec]; exact hI.1,
        by rw [hJ_vec]; exact hI.2.1,
        by rw [hwJ, ← hsum_w']; exact hI.2.2⟩)
  · -- Case 1: `x(a) + 1 ∉ B(a)`, hence `x(a) + 2 ∈ B(a)` and `dist(x(a), x(a) + 2) = 0`.
    have hx2 : mc.x a + 2 ∈ mc.B.sets a :=
      ((mc.B.no_gap a).mem_or_mem_of_le (mc.hx.coord a) (mc.hy.coord a) hya_ge).resolve_left hx1
    let x' : V → ℤ := mc.x + (charVec a + charVec a)
    let p' : Fin m → (V → ℤ) := fun k ↦ mc.p (emb k)
    let w' : Fin m → ℝ := fun k ↦ mc.w (emb k)
    have hx'_a : x' a = mc.x a + 2 := by
      simp only [x', Pi.add_apply, charVec_self]; omega
    have hx'_mem : mc.B.mem x' := (mc.B.mem_iff x').mpr fun v ↦ by
      by_cases hva : v = a
      · subst hva; rw [hx'_a]; exact hx2
      · have : x' v = mc.x v := by simp [x', hva]
        rw [this]; exact mc.hx.coord v
    have hd_x_x' : mc.B.dist mc.x x' = 0 := by
      rw [mc.B.dist_eq_sum]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hva : v = a
      · subst hva
        have h1 : distCoord (mc.B.sets v) (mc.x v) (mc.x v + 1) = 0 := by
          have := distCoord_eq_zero_of_not_mem_right (mc.B.sets v) hx1
          rwa [show mc.x v + 1 - 1 = mc.x v by omega] at this
        have h2 : distCoord (mc.B.sets v) (mc.x v + 1) (mc.x v + 2) = 0 := by
          have := distCoord_eq_zero_of_not_mem_left (mc.B.sets v) hx1
          rwa [show mc.x v + 1 + 1 = mc.x v + 2 by omega] at this
        rw [hx'_a, ← distCoord_add_of_le (mc.B.sets v) (show mc.x v ≤ mc.x v + 1 by omega)
          (by omega), h1, h2]
        rfl
      · have : x' v = mc.x v := by simp [x', hva]
        rw [this, distCoord_self]
    have hx'_dist : mc.B.dist x' mc.y = 4 := by
      have hbet : ∀ v, (mc.x v ≤ x' v ∧ x' v ≤ mc.y v) ∨ (mc.y v ≤ x' v ∧ x' v ≤ mc.x v) := by
        intro v; left
        by_cases hva : v = a
        · subst hva; omega
        · have : x' v = mc.x v := by simp [x', hva]
          rw [this]; exact ⟨le_rfl, mc.hxy v⟩
      have hadd := mc.B.dist_add_of_between hbet
      rw [hd_x_x', mc.hdist] at hadd; omega
    have hsum_p' : mc.y - x' = ∑ k : Fin m, p' k := by
      ext v
      have h1 := congrFun mc.hp.sum_eq v
      have h2 := congrFun hsum_all_p v
      have h3 := congrFun hpi v
      simp only [x', p', emb, Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply] at h1 h2 h3 ⊢
      omega
    have hp' : IsTwoStepDecomp x' mc.y p' :=
      isTwoStepDecomp_of_sub_two (fun k ↦ mc.hp.norm_eq _) (by rw [mc.hp.l1Norm_eq, hm]) hsum_p'
        (charVec a + charVec a) (l1Norm_two_charVec a)
        (by ext v; simp only [x', Pi.sub_apply, Pi.add_apply]; omega)
    obtain ⟨I, hI⟩ := mc.hmin_len mc.B x' mc.y m p' w' (by omega) hx'_mem mc.hy hx'_dist hp'
    rw [isLocalImproveSol_iff] at hI
    let J0 : Finset (Fin mc.ℓ) := I.map emb
    have hi_not_J0 : i ∉ J0 := by
      simp only [J0, Finset.mem_map, not_exists, not_and]; intro k _ h; exact hi_not_range k h
    let J : Finset (Fin mc.ℓ) := insert i J0
    have hJ_vec : mc.x + ∑ j ∈ J, mc.p j = x' + ∑ k ∈ I, p' k := by
      rw [Finset.sum_insert hi_not_J0, hpi]
      have hJ0 : ∑ j ∈ J0, mc.p j = ∑ k ∈ I, p' k := by simp [J0, p']
      rw [hJ0]; ext v; simp only [x', Pi.add_apply]; omega
    have hbet : ∀ v, (mc.x v ≤ x' v ∧ x' v ≤ (x' + ∑ k ∈ I, p' k) v) ∨
        ((x' + ∑ k ∈ I, p' k) v ≤ x' v ∧ x' v ≤ mc.x v) := by
      intro v; left
      have hxx' : mc.x v ≤ x' v := by
        have := charVec_nonneg a v; simp only [x', Pi.add_apply]; omega
      have hx'z : x' v ≤ (x' + ∑ k ∈ I, p' k) v := by
        have hnn : 0 ≤ ∑ k ∈ I, p' k v :=
          Finset.sum_nonneg fun k _ ↦ mc.hp.coord_nonneg (mc.hxy v) (emb k)
        simp only [Pi.add_apply, Finset.sum_apply]; omega
      exact ⟨hxx', hx'z⟩
    refine mc.hno J (isLocalImproveSol_iff.mpr ⟨by rw [hJ_vec]; exact hI.1,
      by rw [hJ_vec, ← mc.B.dist_add_of_between hbet, hd_x_x', zero_add]; exact hI.2.1, ?_⟩)
    rw [Finset.sum_insert hi_not_J0]
    have hJ0 : ∑ j ∈ J0, mc.w j = ∑ k ∈ I, w' k := by simp [J0, w']
    change ∑ j : Fin mc.ℓ, mc.w j = mc.w i + ∑ k : Fin m, w' k at hsum_all_w
    rw [hJ0, hsum_all_w]
    have h3 := hI.2.2
    simp only [min_le_iff] at h3 ⊢
    rcases h3 with h3 | h3
    · left; linarith
    · right; linarith

/-- **Claim 4.2 (`clm:04`, `main.tex:654-705`)**: For any `i ∈ [ℓ]` and `a ∈ U` with
`dist_{B(a)}(x(a), y(a)) = 1`, `p_i ≠ 2 χ_a`. -/
theorem claim_no_double_on_dist_one (mc : MinimalCounterexample V) (i : Fin mc.ℓ) {a : V}
    (hda : distCoord (mc.B.sets a) (mc.x a) (mc.y a) = 1) :
    mc.p i ≠ charVec a + charVec a := by
  rcases le_total 0 (mc.w i) with hpos | hneg
  · exact mc.claim_no_double_on_dist_one_of_nonneg i hda hpos
  · intro hpi
    have hda' : distCoord (mc.swap.B.sets a) (mc.swap.x a) (mc.swap.y a) = 1 := by
      simp only [swap, JumpBox.sets_flip, JumpBox.flipVec_apply, ↓reduceIte]
      rw [distCoord_neg, distCoord_comm]
      exact hda
    have hne := mc.swap.claim_no_double_on_dist_one_of_nonneg i hda' (by simp [swap]; linarith)
    refine hne ?_
    ext v
    have hv := congrFun hpi v
    simp only [swap, JumpBox.flipVec_apply, ↓reduceIte, Pi.neg_apply, Pi.add_apply] at hv ⊢
    omega

/-- Top-`k` average inequality: for a list sorted descending, the average of the first `k`
entries is at least the average of the whole list. -/
private theorem top_k_avg_ge {L : List ℝ} (hsort : L.Pairwise (· ≥ ·)) {k : ℕ} (hk : k ≤ L.length) :
    (k : ℝ) * L.sum ≤ (L.length : ℝ) * (L.take k).sum := by
  have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  have hlen : (L.take k).length = k := List.length_take_of_le hk
  have hlen_d : (L.drop k).length = L.length - k := List.length_drop
  have hsum : L.sum = (L.take k).sum + (L.drop k).sum := by
    conv_lhs => rw [hsplit]; rw [List.sum_append]
  have hpair : ∀ x ∈ L.take k, ∀ y ∈ L.drop k, y ≤ x := by
    rw [hsplit, List.pairwise_append] at hsort
    exact fun x hx y hy ↦ hsort.2.2 x hx y hy
  have hgen : ∀ (A B : List ℝ), (∀ x ∈ A, ∀ y ∈ B, y ≤ x) →
      (A.length : ℝ) * B.sum ≤ (B.length : ℝ) * A.sum := by
    intro A
    induction A with
    | nil => intro B _; simp
    | cons a as ih =>
      intro B hAB
      have haB : B.sum ≤ (B.length : ℝ) * a := by
        clear ih
        induction B with
        | nil => simp
        | cons b bs ihB =>
          have hba : b ≤ a := hAB a (List.mem_cons_self ..) b (List.mem_cons_self ..)
          have ihB' := ihB fun x hx y hy ↦ hAB x hx y (List.mem_cons_of_mem b hy)
          simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      have ih' := ih B fun x hx y hy ↦ hAB x (List.mem_cons_of_mem a hx) y hy
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hcross := hgen (L.take k) (L.drop k) hpair
  rw [hlen, hlen_d] at hcross
  have hcast : ((L.length - k : ℕ) : ℝ) = (L.length : ℝ) - (k : ℝ) := Nat.cast_sub hk
  rw [hcast] at hcross
  rw [hsum]
  linarith

/-- **Claim 4.3 (`clm:01`, `main.tex:708-726`)**: Equal vectors in a minimal counterexample have
equal weights: `p_i = p_j → w_i = w_j`. -/
theorem claim_eq_weight_of_eq_vec (mc : MinimalCounterexample V) {i₀ j₀ : Fin mc.ℓ}
    (hpij : mc.p i₀ = mc.p j₀) : mc.w i₀ = mc.w j₀ := by
  by_contra hwij
  let Istar : Finset (Fin mc.ℓ) := Finset.univ.filter fun i ↦ mc.p i = mc.p i₀
  have hi₀ : i₀ ∈ Istar := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hj₀ : j₀ ∈ Istar := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpij.symm⟩
  have ht_pos : (0 : ℝ) < (Istar.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩
  let wstar : ℝ := (∑ i ∈ Istar, mc.w i) / (Istar.card : ℝ)
  let w' : Fin mc.ℓ → ℝ := fun i ↦ if i ∈ Istar then wstar else mc.w i
  have hpairs_lt : distinctPairs mc.p w' < distinctPairs mc.p mc.w := by
    unfold distinctPairs
    let S_out := (Finset.univ.filter fun i ↦ i ∉ Istar).image fun i ↦ (mc.p i, mc.w i)
    let S_in := Istar.image fun i ↦ (mc.p i, mc.w i)
    have hdisj : Disjoint S_out S_in := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [S_out, S_in, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      obtain ⟨i1, hi1, rfl⟩ := h1
      obtain ⟨i2, hi2, heq⟩ := h2
      have hpeq : mc.p i1 = mc.p i2 := (congrArg Prod.fst heq).symm
      have hi2' : mc.p i2 = mc.p i₀ := (Finset.mem_filter.mp hi2).2
      exact hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq.trans hi2'⟩)
    have hdisj' : (mc.p i₀, wstar) ∉ S_out := by
      simp only [S_out, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and]
      intro i hi heq
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst heq⟩)
    have hold : (Finset.univ.image fun i ↦ (mc.p i, mc.w i)) = S_out ∪ S_in := by
      ext q
      simp only [S_out, S_in, Finset.mem_image, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i ∈ Istar
        · exact Or.inr ⟨i, hi, rfl⟩
        · exact Or.inl ⟨i, hi, rfl⟩
      · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
    have hnew : (Finset.univ.image fun i ↦ (mc.p i, w' i)) = insert (mc.p i₀, wstar) S_out := by
      ext q
      simp only [S_out, Finset.mem_image, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i ∈ Istar
        · left
          have hpi := (Finset.mem_filter.mp hi).2
          simp [w', hi, hpi]
        · right
          exact ⟨i, hi, by simp [w', hi]⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨i₀, by simp [w', hi₀]⟩
        · exact ⟨i, by simp [w', hi]⟩
    have hSin_ge2 : 2 ≤ S_in.card := by
      have hsub : ({(mc.p i₀, mc.w i₀), (mc.p j₀, mc.w j₀)} : Finset ((V → ℤ) × ℝ)) ⊆ S_in := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩
        · exact Finset.mem_image.mpr ⟨j₀, hj₀, rfl⟩
      have hne : (mc.p i₀, mc.w i₀) ≠ (mc.p j₀, mc.w j₀) := fun h ↦ hwij (congrArg Prod.snd h)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard
      exact hcard
    rw [hold, hnew, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hdisj']
    omega
  obtain ⟨I', hI'⟩ := mc.hmin_pairs mc.B mc.x mc.y mc.p w' hpairs_lt mc.hx mc.hy mc.hdist mc.hp
  rw [isLocalImproveSol_iff] at hI'
  let r : Fin mc.ℓ → Fin mc.ℓ → Prop := fun a b ↦ mc.w b < mc.w a ∨ (mc.w a = mc.w b ∧ a ≤ b)
  let _ : DecidableRel r := fun a b ↦ by dsimp only [r]; infer_instance
  have hr_trans : IsTrans (Fin mc.ℓ) r := ⟨fun a b c h1 h2 ↦ by
    dsimp only [r] at h1 h2 ⊢
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, hl1.trans hl2⟩⟩
  have hr_antisymm : Std.Antisymm r := ⟨fun a b h1 h2 ↦ by
    dsimp only [r] at h1 h2
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (by rw [he2]; exact lt_irrefl _)
    · exact absurd h2 (by rw [he1]; exact lt_irrefl _)
    · exact le_antisymm hl1 hl2⟩
  have hr_total : Std.Total r := ⟨fun a b ↦ by
    dsimp only [r]
    rcases lt_trichotomy (mc.w a) (mc.w b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inl (Or.inl h)⟩
  let L : List (Fin mc.ℓ) := Istar.sort r
  have hL_nodup : L.Nodup := Finset.sort_nodup Istar r
  have hL_len : L.length = Istar.card := Finset.length_sort r
  have hL_mem : ∀ i, i ∈ L ↔ i ∈ Istar := fun i ↦ Finset.mem_sort r
  have hL_sorted : (L.map mc.w).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    refine (Finset.pairwise_sort Istar r).imp ?_
    intro a b hab
    dsimp only [r] at hab
    rcases hab with h | ⟨h, _⟩ <;> linarith
  let k : ℕ := (I' ∩ Istar).card
  have hk_le : k ≤ L.length := by rw [hL_len]; exact Finset.card_le_card Finset.inter_subset_right
  let Top : Finset (Fin mc.ℓ) := (L.take k).toFinset
  have hTop_sub : Top ⊆ Istar := fun i hi ↦
    (hL_mem i).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  have hTop_card : Top.card = k := by
    rw [List.toFinset_card_of_nodup hL_nodup.take, List.length_take_of_le hk_le]
  let I : Finset (Fin mc.ℓ) := (I' \ Istar) ∪ Top
  have hdisj_I : Disjoint (I' \ Istar) Top :=
    Finset.disjoint_of_subset_right hTop_sub Finset.sdiff_disjoint
  have hvec_eq : ∑ i ∈ I, mc.p i = ∑ i ∈ I', mc.p i := by
    have hI'_split : I' = (I' \ Istar) ∪ (I' ∩ Istar) := (Finset.sdiff_union_inter I' Istar).symm
    have hdisj' : Disjoint (I' \ Istar) (I' ∩ Istar) := Finset.disjoint_sdiff_inter I' Istar
    conv_rhs => rw [hI'_split, Finset.sum_union hdisj']
    rw [Finset.sum_union hdisj_I]
    congr 1
    have hTop_sum : ∑ i ∈ Top, mc.p i = Top.card • mc.p i₀ := by
      calc
        ∑ i ∈ Top, mc.p i = ∑ _i ∈ Top, mc.p i₀ :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hTop_sub hi)).2
        _ = Top.card • mc.p i₀ := Finset.sum_const _
    have hinter_sum : ∑ i ∈ I' ∩ Istar, mc.p i = (I' ∩ Istar).card • mc.p i₀ := by
      calc
        ∑ i ∈ I' ∩ Istar, mc.p i = ∑ _i ∈ I' ∩ Istar, mc.p i₀ :=
          Finset.sum_congr rfl fun i hi ↦
            (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        _ = (I' ∩ Istar).card • mc.p i₀ := Finset.sum_const _
    rw [hTop_sum, hinter_sum, hTop_card]
  have hsum_w'_all : ∑ i : Fin mc.ℓ, w' i = ∑ i : Fin mc.ℓ, mc.w i := by
    rw [← Finset.sum_add_sum_compl Istar w', ← Finset.sum_add_sum_compl Istar mc.w]
    congr 1
    · calc
        ∑ i ∈ Istar, w' i = ∑ _i ∈ Istar, wstar :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
        _ = (Istar.card : ℝ) * wstar := by simp
        _ = ∑ i ∈ Istar, mc.w i := mul_div_cancel₀ _ (ne_of_gt ht_pos)
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [w', Finset.mem_compl.mp hi]
  have hw_ge : ∑ i ∈ I', w' i ≤ ∑ i ∈ I, mc.w i := by
    have hI'_split : I' = (I' \ Istar) ∪ (I' ∩ Istar) := (Finset.sdiff_union_inter I' Istar).symm
    have hdisj' : Disjoint (I' \ Istar) (I' ∩ Istar) := Finset.disjoint_sdiff_inter I' Istar
    conv_lhs => rw [hI'_split, Finset.sum_union hdisj']
    rw [Finset.sum_union hdisj_I]
    have h1 : ∑ i ∈ I' \ Istar, w' i = ∑ i ∈ I' \ Istar, mc.w i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [w', (Finset.mem_sdiff.mp hi).2]
    have h2 : ∑ i ∈ I' ∩ Istar, w' i = (k : ℝ) * wstar := by
      calc
        ∑ i ∈ I' ∩ Istar, w' i = ∑ _i ∈ I' ∩ Istar, wstar :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w', (Finset.mem_inter.mp hi).2]
        _ = (k : ℝ) * wstar := by simp [k]
    have h3 : (k : ℝ) * wstar ≤ ∑ i ∈ Top, mc.w i := by
      have havg := top_k_avg_ge hL_sorted (k := k) (by rw [List.length_map]; exact hk_le)
      rw [List.length_map, hL_len, ← List.map_take] at havg
      have hLsum : (L.map mc.w).sum = ∑ i ∈ Istar, mc.w i := by
        rw [← List.sum_toFinset _ hL_nodup]
        congr 1; ext i; simp [hL_mem]
      have hTsum : ((L.take k).map mc.w).sum = ∑ i ∈ Top, mc.w i := by
        rw [← List.sum_toFinset _ hL_nodup.take]
      rw [hLsum, hTsum] at havg
      dsimp only [wstar]
      rw [mul_div_assoc', div_le_iff₀ ht_pos]
      linarith
    linarith
  exact mc.hno I (isLocalImproveSol_iff.mpr ⟨by rw [hvec_eq]; exact hI'.1,
    by rw [hvec_eq]; exact hI'.2.1,
    by rw [← hsum_w'_all]; exact hI'.2.2.trans hw_ge⟩)

/-- **Observation 4.4 (`obs:01`, `main.tex:731-735`)**: For `i ∈ I⁺` and `j ∉ I⁺`, `p_i ≠ p_j`. -/
theorem obs_pos_ne_nonpos (mc : MinimalCounterexample V) {i j : Fin mc.ℓ}
    (hi : i ∈ mc.posSet) (hj : j ∉ mc.posSet) : mc.p i ≠ mc.p j := by
  intro heq
  have hweq := mc.claim_eq_weight_of_eq_vec heq
  have h1 : 0 < mc.w i := (Finset.mem_filter.mp hi).2
  have h2 : ¬ (0 < mc.w j) := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  linarith

theorem mem_activeSet_iff (mc : MinimalCounterexample V) {v : V} :
    v ∈ mc.activeSet ↔ 1 ≤ distCoord (mc.B.sets v) (mc.x v) (mc.y v) := by
  simp [activeSet]

theorem mem_posSet_iff (mc : MinimalCounterexample V) {i : Fin mc.ℓ} :
    i ∈ mc.posSet ↔ 0 < mc.w i := by
  simp [posSet]

theorem zPos_eq (mc : MinimalCounterexample V) :
    mc.zPos = mc.x + ∑ i ∈ mc.posSet, mc.p i := by rfl

theorem zPos_between (mc : MinimalCounterexample V) (v : V) :
    mc.x v ≤ mc.zPos v ∧ mc.zPos v ≤ mc.y v := by
  have hb := mc.hp.partial_between mc.posSet v
  rwa [min_eq_left (mc.hxy v), max_eq_right (mc.hxy v)] at hb

theorem zPos_inBounds (mc : MinimalCounterexample V) : mc.B.InBounds mc.zPos :=
  (mc.B.inBounds_iff mc.zPos).mpr fun v ↦
    ⟨((mc.B.inBounds_iff mc.x).mp (JumpBox.InBounds.of_mem mc.hx) v).1.trans (mc.zPos_between v).1,
     (mc.zPos_between v).2.trans ((mc.B.inBounds_iff mc.y).mp (JumpBox.InBounds.of_mem mc.hy) v).2⟩

theorem sum_w_nonneg_of_sub (mc : MinimalCounterexample V) {I : Finset (Fin mc.ℓ)}
    (hsub : I ⊆ mc.posSet) : 0 ≤ ∑ i ∈ I, mc.w i :=
  Finset.sum_nonneg fun _i hi ↦ le_of_lt (mc.mem_posSet_iff.mp (hsub hi))

theorem sum_w_ge_all_of_sup (mc : MinimalCounterexample V) {I : Finset (Fin mc.ℓ)}
    (hsup : mc.posSet ⊆ I) : ∑ i : Fin mc.ℓ, mc.w i ≤ ∑ i ∈ I, mc.w i := by
  have hsplit := Finset.sum_add_sum_compl I mc.w
  have hcompl : ∑ i ∈ Iᶜ, mc.w i ≤ 0 := Finset.sum_nonpos fun i hi ↦ by
    have hni : i ∉ mc.posSet := fun h ↦ (Finset.mem_compl.mp hi) (hsup h)
    have hle : ¬ (0 < mc.w i) := fun h ↦ hni (mc.mem_posSet_iff.mpr h)
    linarith
  linarith

theorem contradiction_of_sub (mc : MinimalCounterexample V) {I : Finset (Fin mc.ℓ)}
    (hsub : I ⊆ mc.posSet) (hmem : mc.B.mem (mc.x + ∑ i ∈ I, mc.p i))
    (hdist : mc.B.dist mc.x (mc.x + ∑ i ∈ I, mc.p i) = 2) : False :=
  mc.hno I (isLocalImproveSol_iff.mpr ⟨hmem, hdist,
    (min_le_left _ _).trans (mc.sum_w_nonneg_of_sub hsub)⟩)

theorem contradiction_of_sup (mc : MinimalCounterexample V) {I : Finset (Fin mc.ℓ)}
    (hsup : mc.posSet ⊆ I) (hmem : mc.B.mem (mc.x + ∑ i ∈ I, mc.p i))
    (hdist : mc.B.dist mc.x (mc.x + ∑ i ∈ I, mc.p i) = 2) : False :=
  mc.hno I (isLocalImproveSol_iff.mpr ⟨hmem, hdist,
    (min_le_right _ _).trans (mc.sum_w_ge_all_of_sup hsup)⟩)

theorem contradiction_of_good_sup (mc : MinimalCounterexample V) {I₀ : Finset (Fin mc.ℓ)}
    (hsup : mc.posSet ⊆ I₀)
    (hgood : IsGoodPhi (mc.B.dist mc.x (mc.x + ∑ i ∈ I₀, mc.p i))
      (mc.B.defectCount (mc.x + ∑ i ∈ I₀, mc.p i))) : False := by
  have h4 := mc.hdist
  obtain ⟨I, hI0, hmem, hdist⟩ :=
    claim_reachable_from_good mc.hx mc.hy mc.hxy (by omega) mc.hp I₀ hgood
  exact mc.contradiction_of_sup (hsup.trans hI0) hmem hdist

/-- Equation (1) (`eq:01`, `main.tex:870-876`): if `I₁ ∩ I₂ ⊆ I⁺ ⊆ I₁ ∪ I₂` and both `I₁, I₂`
land in `B` at distance `2` from `x`, then at least one is a solution. -/
theorem contradiction_of_eq01 (mc : MinimalCounterexample V) {I₁ I₂ : Finset (Fin mc.ℓ)}
    (hinter : I₁ ∩ I₂ ⊆ mc.posSet) (hunion : mc.posSet ⊆ I₁ ∪ I₂)
    (hmem₁ : mc.B.mem (mc.x + ∑ i ∈ I₁, mc.p i))
    (hdist₁ : mc.B.dist mc.x (mc.x + ∑ i ∈ I₁, mc.p i) = 2)
    (hmem₂ : mc.B.mem (mc.x + ∑ i ∈ I₂, mc.p i))
    (hdist₂ : mc.B.dist mc.x (mc.x + ∑ i ∈ I₂, mc.p i) = 2) : False := by
  have hsum_ui : ∑ i ∈ I₁, mc.w i + ∑ i ∈ I₂, mc.w i =
      ∑ i ∈ I₁ ∪ I₂, mc.w i + ∑ i ∈ I₁ ∩ I₂, mc.w i :=
    (Finset.sum_union_inter (s₁ := I₁) (s₂ := I₂) (f := mc.w)).symm
  have h1 : 0 ≤ ∑ i ∈ I₁ ∩ I₂, mc.w i := mc.sum_w_nonneg_of_sub hinter
  have h2 : ∑ i : Fin mc.ℓ, mc.w i ≤ ∑ i ∈ I₁ ∪ I₂, mc.w i := mc.sum_w_ge_all_of_sup hunion
  have htot : ∑ i : Fin mc.ℓ, mc.w i ≤ ∑ i ∈ I₁, mc.w i + ∑ i ∈ I₂, mc.w i := by linarith
  have hor : min 0 (∑ i : Fin mc.ℓ, mc.w i) ≤ ∑ i ∈ I₁, mc.w i ∨
      min 0 (∑ i : Fin mc.ℓ, mc.w i) ≤ ∑ i ∈ I₂, mc.w i := by
    rcases le_total 0 (∑ i : Fin mc.ℓ, mc.w i) with h0 | h0
    · rw [min_eq_left h0]
      rcases le_total 0 (∑ i ∈ I₁, mc.w i) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rw [min_eq_right h0]
      rcases le_total (∑ i : Fin mc.ℓ, mc.w i) (∑ i ∈ I₁, mc.w i) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  rcases hor with hw₁ | hw₂
  · exact mc.hno I₁ (isLocalImproveSol_iff.mpr ⟨hmem₁, hdist₁, hw₁⟩)
  · exact mc.hno I₂ (isLocalImproveSol_iff.mpr ⟨hmem₂, hdist₂, hw₂⟩)

theorem sum_distCoord_activeSet (mc : MinimalCounterexample V) :
    ∑ v ∈ mc.activeSet, distCoord (mc.B.sets v) (mc.x v) (mc.y v) = 4 := by
  rw [← mc.hdist, mc.B.dist_eq_sum]
  refine Finset.sum_subset (f := fun v ↦ distCoord (mc.B.sets v) (mc.x v) (mc.y v))
    (Finset.subset_univ mc.activeSet) fun v _ hnv ↦ ?_
  rw [mc.mem_activeSet_iff] at hnv; omega

theorem card_activeSet_le_four (mc : MinimalCounterexample V) : mc.activeSet.card ≤ 4 := by
  have h4 := mc.sum_distCoord_activeSet
  have hle : mc.activeSet.card ≤
      ∑ v ∈ mc.activeSet, distCoord (mc.B.sets v) (mc.x v) (mc.y v) := by
    calc
      mc.activeSet.card = ∑ _v ∈ mc.activeSet, 1 := by simp
      _ ≤ ∑ v ∈ mc.activeSet, distCoord (mc.B.sets v) (mc.x v) (mc.y v) :=
        Finset.sum_le_sum fun v hv ↦ mc.mem_activeSet_iff.mp hv
  omega

theorem defect_subset_activeSet (mc : MinimalCounterexample V) :
    (Finset.univ.filter fun v ↦ mc.zPos v ∉ mc.B.sets v) ⊆ mc.activeSet := by
  intro v hv
  have hnv : mc.zPos v ∉ mc.B.sets v := (Finset.mem_filter.mp hv).2
  by_contra hnot
  have hxy := mc.eq_of_notMem_activeSet hnot
  have hbet := mc.zPos_between v
  have hzx : mc.zPos v = mc.x v := by omega
  exact hnv (hzx ▸ mc.hx.coord v)

theorem defectCount_zPos_le_card_U (mc : MinimalCounterexample V) :
    mc.B.defectCount mc.zPos ≤ mc.activeSet.card := by
  rw [mc.B.defectCount_eq_card]
  exact Finset.card_le_card mc.defect_subset_activeSet

theorem even_dist_add_defect_zPos (mc : MinimalCounterexample V) :
    Even (mc.B.dist mc.x mc.zPos + mc.B.defectCount mc.zPos) := by
  have hpar := mc.B.parity_lemma (JumpBox.InBounds.of_mem mc.hx) mc.zPos_inBounds
  have hq0 : mc.B.defectCount mc.x = 0 := (mc.B.defectCount_eq_zero_iff mc.x).mpr mc.hx
  have hev_l1 : Even (l1Norm (mc.zPos - mc.x)) := by
    have hsub : mc.zPos - mc.x = ∑ i ∈ mc.posSet, mc.p i := by
      ext v; simp only [zPos, Pi.add_apply, Pi.sub_apply]; omega
    rw [hsub, mc.hp.l1Norm_partial mc.posSet]
    exact ⟨mc.posSet.card, by omega⟩
  rw [hq0, l1Norm_sub_comm] at hpar
  obtain ⟨r, hr⟩ := hpar
  obtain ⟨s, hs⟩ := hev_l1
  exact ⟨r - s, by omega⟩

/-- If `dist_B(x, z⁺) > 2`, then the swapped minimal counterexample has `dist_B'(x', z'⁺) ≤ 2`
(`main.tex:738-741`). -/
theorem dist_swap_zPos_le_two (mc : MinimalCounterexample V)
    (hgt : ¬ mc.B.dist mc.x mc.zPos ≤ 2) :
    mc.swap.B.dist mc.swap.x mc.swap.zPos ≤ 2 := by
  let negSet : Finset (Fin mc.ℓ) := mc.swap.posSet
  let zMinus : V → ℤ := mc.y - ∑ i ∈ negSet, mc.p i
  have hsw_z : mc.swap.zPos = JumpBox.flipVec (fun _ ↦ true) zMinus := by
    ext v
    simp only [swap, zPos, zMinus, negSet, JumpBox.flipVec_apply, ↓reduceIte, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Finset.sum_neg_distrib]
    omega
  have hdist_eq : mc.swap.B.dist mc.swap.x mc.swap.zPos = mc.B.dist zMinus mc.y := by
    rw [hsw_z]
    simp only [swap]
    rw [mc.B.dist_flip, mc.B.dist_comm]
  rw [hdist_eq]
  have hsub_compl : negSet ⊆ mc.posSetᶜ := fun i hi ↦ by
    have h1 : 0 < -mc.w i := mc.swap.mem_posSet_iff.mp hi
    refine Finset.mem_compl.mpr fun h2 ↦ ?_
    have h3 : 0 < mc.w i := mc.mem_posSet_iff.mp h2
    linarith
  have hbet1 : ∀ v, (mc.x v ≤ mc.zPos v ∧ mc.zPos v ≤ mc.y v) ∨
      (mc.y v ≤ mc.zPos v ∧ mc.zPos v ≤ mc.x v) := fun v ↦ Or.inl (mc.zPos_between v)
  have hadd1 := mc.B.dist_add_of_between hbet1
  have hbet2 : ∀ v, (mc.zPos v ≤ zMinus v ∧ zMinus v ≤ mc.y v) ∨
      (mc.y v ≤ zMinus v ∧ zMinus v ≤ mc.zPos v) := fun v ↦ by
    left
    have hsum_le : ∑ i ∈ negSet, mc.p i v ≤ ∑ i ∈ mc.posSetᶜ, mc.p i v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_compl fun i _ _ ↦
        mc.hp.coord_nonneg (mc.hxy v) i
    have hsum_nn : 0 ≤ ∑ i ∈ negSet, mc.p i v :=
      Finset.sum_nonneg fun i _ ↦ mc.hp.coord_nonneg (mc.hxy v) i
    have hsplit := Finset.sum_add_sum_compl mc.posSet (fun i ↦ mc.p i v)
    have htot := congrFun mc.hp.sum_eq v
    simp only [zPos, zMinus, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hsplit htot ⊢
    omega
  have hadd2 := mc.B.dist_add_of_between hbet2
  have h4 := mc.hdist
  omega

end MinimalCounterexample

end Papers.arxiv_2209_00779
