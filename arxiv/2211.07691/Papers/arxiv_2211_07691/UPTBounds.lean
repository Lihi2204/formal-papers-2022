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

public import Papers.arxiv_2211_07691.UPTDecomp
public import Papers.arxiv_2211_07691.LowDepthResidue
public import Papers.arxiv_2211_07691.HardWordPoly
public import Papers.arxiv_2211_07691.HardNW
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Unique-Parse-Tree (UPT) Formula Lower Bounds

Formalization of Section 5.3 (`sec_upt_lb.tex:192-221`) and Intro Theorem 2
(`sec_intro.tex:69-71`) of `arXiv:2211.07691`:

- **Theorem 5.6** (`thm:upt_lb_IMM`): `upt_formula_imm_lb` (general bound
  `2^{-O(d)} * (n / (2d))^{(log_3 d - 10) / 216}`) and `upt_formula_imm_lb_log_deg`
  (`n^{(log_3 d - 10) / 864}` whenever `d ≤ ε log n log log n` and `4 d^2 ≤ n`).
- **Intro Theorem 2** (`thm:uptLB`): `intro_theorem_upt_imm_lb` (specialization to
  `IMM_{n, ⌊log₂ n⌋}` yielding `n^{Ω(log log n)}`).
- **Theorem 5.7** (`thm: UPT lb for NW`): `upt_formula_stitchedNW_lb` and
  `upt_formula_stitchedNW_lb_log_deg` for UPT formulas computing `stitchedNWPoly K q d` (using
  `y_j ↦ 0` for `j ≠ k` via `IsUPTFormula.subst`, followed by `∂_{y_k}` and projection to the
  `x`-variables on the log-product decomposition).
- Unconditional non-degenerate UPT witness: `exists_upt_formula_imm_witness` constructing a
  balanced binary-multiplication UPT formula computing `IMM_{n, d}` for any `n ≥ 1, d ≥ 1`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Helper lemmas for `IMM` nonzero degree and residue perturbation -/

section UPTHelpers

/-- `imm K n d` is nonzero for any `n ≥ 1` and `d ≥ 1` (over a nontrivial semiring / field `K`). -/
theorem imm_ne_zero (n d : ℕ) [NeZero n] (hd : 1 ≤ d) : imm K n d ≠ 0 := by
  classical
  let φ : Fin d × Fin n × Fin n → K := fun t => if t.2.1 = 0 ∧ t.2.2 = 0 then 1 else 0
  have heval : aeval φ (imm K n d) = 1 := by
    unfold imm
    have hmap : ∀ (m : ℕ) (hm : 1 ≤ m)
        (A : Fin m → Matrix (Fin n) (Fin n) (MvPolynomial (Fin d × Fin n × Fin n) K)),
        (∀ i a b, aeval φ (A i a b) = if a = 0 ∧ b = 0 then 1 else 0) →
        ∀ a b, aeval φ ((List.ofFn A).prod a b) = if a = 0 ∧ b = 0 then 1 else 0 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro A hA a b
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        exact hA 0 a b
      | succ m hm ih =>
        intro A hA a b
        rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, map_sum]
        have hterm : ∀ c : Fin n,
            aeval φ (A 0 a c * (List.ofFn fun i : Fin m => A i.succ).prod c b) =
              if c = 0 ∧ a = 0 ∧ b = 0 then 1 else 0 := by
          intro c
          rw [map_mul, hA 0 a c, ih (fun i => A i.succ) (fun i => hA i.succ) c b]
          split_ifs <;> simp_all
        simp_rw [hterm]
        rw [Finset.sum_eq_single (0 : Fin n)]
        · simp only [true_and]
        · intro c _ hc; simp only [hc, false_and, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
    have h1 := hmap d hd (immMatrix K n d) (fun i a b => by simp [immMatrix, φ]) 0 0
    simpa using h1
  intro h0
  rw [h0, map_zero] at heval
  exact zero_ne_one heval

/-- `imm K n d` is homogeneous of degree `d`. -/
private theorem isHomogeneous_imm (n d : ℕ) [NeZero n] : (imm K n d).IsHomogeneous d := by
  have h := projection_imm (K := K) (n := n) (d := d)
    (Sum.inl : Fin d × Fin n × Fin n → (Fin d × Fin n × Fin n) ⊕ K)
  have hproj : projection (K := K)
      (Sum.inl : Fin d × Fin n × Fin n → (Fin d × Fin n × Fin n) ⊕ K) = AlgHom.id K _ :=
    algHom_ext fun v => by simp
  have hid : projection (Sum.inl : Fin d × Fin n × Fin n → (Fin d × Fin n × Fin n) ⊕ K)
      (imm K n d) = imm K n d := AlgHom.congr_fun hproj (imm K n d)
  rw [hid] at h
  rw [h]
  refine IsHomogeneous.sum _ _ _ fun p _ => ?_
  split_ifs
  · have hprod := IsHomogeneous.prod Finset.univ
      (fun i : Fin d =>
        (X (i, p i.castSucc, p i.succ) : MvPolynomial (Fin d × Fin n × Fin n) K))
      (fun _ => 1) fun _ _ => isHomogeneous_X K _
    simpa using hprod
  · exact isHomogeneous_zero _ _ _

/-- `distToInt` is 1-Lipschitz: `|distToInt x - distToInt y| ≤ |x - y|`. -/
theorem abs_distToInt_sub_le (x y : ℝ) : |distToInt x - distToInt y| ≤ |x - y| := by
  have hle : ∀ a b : ℝ, distToInt a - distToInt b ≤ |a - b| := by
    intro a b
    obtain ⟨z, hz⟩ := distToInt_eq_abs_sub_round b
    have ha := distToInt_le_abs_sub_int a z
    rw [hz]
    have htri := abs_add_le (a - b) (b - (z : ℝ))
    have hsum : (a - b) + (b - (z : ℝ)) = a - (z : ℝ) := by ring
    rw [hsum] at htri
    linarith [abs_sub_comm (z : ℝ) a, abs_sub_comm (z : ℝ) b]
  rw [abs_le]
  exact ⟨by linarith [hle y x, abs_sub_comm x y], hle x y⟩

/-- Dropping a single degree-`1` entry or decrementing a single entry of `ds` by `1` (reducing the
total sum from `d + 1` to `d`) decreases `residue k` by at most `1 / 2` (when `2 * k ≤ d`). -/
theorem residue_decrement_one_ge {t d k : ℕ} {ds : Fin t → ℕ}
    (hsum : ∑ j, ds j = d + 1) (h2k : 2 * k ≤ d) (r : Fin t) (hr : 1 ≤ ds r) :
    let ds' : Fin t → ℕ := fun j => if j = r then ds r - 1 else ds j
    residue k ds - (1 / 2 : ℝ) ≤ residue k ds' := by
  dsimp only
  set ds' : Fin t → ℕ := fun j => if j = r then ds r - 1 else ds j
  have hsum' : ∑ j, ds' j = d := by
    have h1 : (∑ j, ds' j) + 1 = ∑ j, ds j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ ds (Finset.mem_univ r)]
      have hrest : ∑ j ∈ Finset.univ.erase r, ds' j = ∑ j ∈ Finset.univ.erase r, ds j :=
        Finset.sum_congr rfl fun j hj => by simp [ds', (Finset.mem_erase.mp hj).1]
      rw [hrest]
      simp only [ds', ↓reduceIte]
      omega
    omega
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hk0 : k = 0 := by omega
    subst hk0; rw [residue_zero_left, residue_zero_left]; norm_num
  · have hdR_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hd1R_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
    obtain ⟨ks', _, hks'_eq⟩ := exists_residue_minimizer (k := k) (ds := ds') (by omega)
    rw [hsum'] at hks'_eq
    have hres_ub := residue_le_half_sum_abs k ds (fun j => (ks' j : ℤ))
    rw [hsum] at hres_ub
    have hdiff_sum :
        ∑ j : Fin t,
          (|(ks' j : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ)| -
            |(ks' j : ℝ) - (k : ℝ) / (d : ℝ) * (ds' j : ℝ)|) ≤ 1 := by
      have hterm : ∀ j : Fin t,
          |(ks' j : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ)| -
            |(ks' j : ℝ) - (k : ℝ) / (d : ℝ) * (ds' j : ℝ)| ≤
          (k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (ds j : ℝ) +
            if j = r then (k : ℝ) / (d : ℝ) else 0 := by
        intro j
        have htri := abs_sub_abs_le_abs_sub
          ((ks' j : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ))
          ((ks' j : ℝ) - (k : ℝ) / (d : ℝ) * (ds' j : ℝ))
        have hsub_eq :
            ((ks' j : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ)) -
              ((ks' j : ℝ) - (k : ℝ) / (d : ℝ) * (ds' j : ℝ)) =
              (k : ℝ) / (d : ℝ) * (ds' j : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ) := by
          ring
        rw [hsub_eq, abs_sub_comm ((k : ℝ) / (d : ℝ) * (ds' j : ℝ))] at htri
        refine htri.trans ?_
        by_cases hj : j = r
        · subst hj
          simp only [ds', ↓reduceIte]
          have hsub : ((ds j - 1 : ℕ) : ℝ) = (ds j : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (R := ℝ) hr
          rw [hsub]
          have hrew : (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ) -
              (k : ℝ) / (d : ℝ) * ((ds j : ℝ) - 1) =
              -(k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (ds j : ℝ) + (k : ℝ) / (d : ℝ) := by
            push_cast; field_simp [hdR_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]; ring
          rw [hrew]
          calc |-(k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (ds j : ℝ) + (k : ℝ) / (d : ℝ)|
              ≤ |-(k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (ds j : ℝ)| + |(k : ℝ) / (d : ℝ)| :=
                abs_add_le _ _
            _ = (k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (ds j : ℝ) + (k : ℝ) / (d : ℝ) := by
                rw [neg_div, neg_mul, abs_neg, abs_of_nonneg (by positivity),
                  abs_of_nonneg (by positivity)]
        · simp only [ds', hj, ↓reduceIte, add_zero]
          have hrew : (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ) - (k : ℝ) / (d : ℝ) * (ds j : ℝ) =
              -((k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (ds j : ℝ)) := by
            push_cast; field_simp [hdR_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]; ring
          rw [hrew, abs_neg, abs_of_nonneg (by positivity)]
      calc ∑ j : Fin t,
            (|(ks' j : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ)| -
              |(ks' j : ℝ) - (k : ℝ) / (d : ℝ) * (ds' j : ℝ)|)
          ≤ ∑ j : Fin t, ((k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (ds j : ℝ) +
              if j = r then (k : ℝ) / (d : ℝ) else 0) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (k : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) * (∑ j : Fin t, (ds j : ℝ)) +
              (k : ℝ) / (d : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
            simp
        _ = 2 * (k : ℝ) / (d : ℝ) := by
            have hcast : ∑ j : Fin t, (ds j : ℝ) = ((d + 1 : ℕ) : ℝ) := by
              exact_mod_cast hsum
            rw [hcast]
            field_simp [hdR_pos.ne', hd1R_pos.ne']
            ring
        _ ≤ 1 := by
            rw [div_le_one hdR_pos]
            exact_mod_cast h2k
    rw [Finset.sum_sub_distrib] at hdiff_sum
    have hcast_eq :
        ∑ j : Fin t, |((ks' j : ℤ) : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ)| =
          ∑ j : Fin t, |(ks' j : ℝ) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) * (ds j : ℝ)| := by
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hcast_eq] at hres_ub
    linarith

end UPTHelpers

/-! ### Theorem 5.6 and Intro Theorem 2: UPT formula lower bound for `IMM` -/

section Theorem56

/-- **Theorem 5.6 (`thm:upt_lb_IMM`, general degree)** (`sec_upt_lb.tex:194-205`):
for `n ≥ 2 ^ 101`, `d ≥ 270`, and any UPT formula `C` computing `IMM_{n, d}` over any field `K`,
`((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * d)) ^ ((Real.logb 3 d - 10) / 216) ≤ C.nodeCount`. -/
theorem upt_formula_imm_lb {n d N : ℕ} [NeZero n] (hn : 2 ^ 101 ≤ n) (hd : 270 ≤ d)
    (e : Fin N → Fin d × Fin n × Fin n) (T : BinTree)
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n d)
    (hupt : IsUPTFormula C T) :
    ((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 10) / 216) ≤
      (C.nodeCount : ℝ) := by
  classical
  -- First, since `imm K n d ≠ 0` is homogeneous of degree `d` and `C` is UPT with tree `T`,
  -- we have `T.leaves = d`.
  have hT_leaves : T.leaves = d := by
    have h1 : (imm K n d).IsHomogeneous T.leaves := by
      rw [← hC]; exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_of_isUPTFormula hupt)
    have h2 : (imm K n d).IsHomogeneous d := isHomogeneous_imm n d
    have hne : imm K n d ≠ 0 := imm_ne_zero n d (by omega)
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
    have hc : (imm K n d).coeff m ≠ 0 := mem_support_iff.mp hm
    exact (h1 hc).symm.trans (h2 hc)
  have hrh : T.IsRightHeavy := by rw [hupt.2.1]; exact BinTree.canon_isRightHeavy T
  -- If `d ≤ 3 ^ 10`, the exponent `(log_3 d - 10) / 216 ≤ 0`, wait: `n / (2d)` could be `< 1` if
  -- `d`
  -- is huge? No, `2 ^ 101 > 2 * 3 ^ 10 = 118098`, so `n / (2d) ≥ 1`, hence `LHS ≤ 1 ≤ C.nodeCount`!
  by_cases hd10 : d ≤ 3 ^ 10
  · have hlog : Real.logb 3 (d : ℝ) ≤ 10 := by
      have hR : (d : ℝ) ≤ (3 : ℝ) ^ (10 : ℕ) := by exact_mod_cast hd10
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) / (2 * (d : ℝ)) := by
      rw [one_le_div (by positivity)]
      have hnat : 2 * d ≤ n := by
        have : 2 * 3 ^ 10 ≤ 2 ^ 101 := by decide
        omega
      exact_mod_cast hnat
    have hrpow_le1 : ((n : ℝ) / (2 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 10) / 216) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnd_ge1 (by linarith)
    have hinv_le1 : ((16796160 : ℝ) ^ d)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hnc1 : (1 : ℝ) ≤ (C.nodeCount : ℝ) := by
      have : 1 ≤ C.nodeCount := by
        cases C with
        | input _ => simp [Cslib.Circuits.Formula.nodeCount_input]
        | gate _ _ => rw [Cslib.Circuits.Formula.nodeCount_gate]; omega
      exact_mod_cast this
    calc ((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 10) / 216)
        ≤ 1 * 1 := mul_le_mul hinv_le1 hrpow_le1 (by positivity) (by norm_num)
      _ = 1 := one_mul 1
      _ ≤ (C.nodeCount : ℝ) := hnc1
  · push Not at hd10
    set h := Nat.log 2 n
    have hh_ge : 101 ≤ h := Nat.le_log_of_pow_le (by norm_num) hn
    have h2h_le : 2 ^ h ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2h_half : (n : ℝ) / 2 ≤ ((2 ^ h : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * 2 ^ h := by rw [pow_succ'] at hn_lt; omega
      have hR : (n : ℝ) ≤ 2 * ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    set L := degseq T
    set k := uptK L
    obtain ⟨hk_lo, hk_hi⟩ := uptK_bounds hrh (by omega : 270 ≤ T.leaves)
    have hd30 : d ≤ 30 * k := hT_leaves ▸ uptK_mul_thirty_ge hrh (by omega : 270 ≤ T.leaves)
    rw [hT_leaves] at hk_lo hk_hi
    change d / 30 ≤ k at hk_lo
    change 26 * k ≤ d at hk_hi
    have hk1 : 1 ≤ k := by omega
    have h2k : 2 * k ≤ d := by omega
    obtain ⟨w, n₀, hw_unb, hw_bal, hNw_lo, _, hn₀_2d, h3n₀_le, hn₀_form, hhard⟩ :=
      wordPoly_hard_sp_app (K := K) (by omega : 100 < h) hk1 hd30 h2k
    set Nw := Fintype.card (WordVar w)
    let f : WordVar w ≃ Fin Nw := Fintype.equivFin (WordVar w)
    obtain ⟨C', hC'_poly, _, hC'_nc, _, hC'_upt_fn⟩ :=
      exists_formula_wordPolyAllSinks_of_imm_balanced hw_unb hw_bal h2h_le e f C hC
    have hC'_upt : IsUPTFormula C' T := hC'_upt_fn T hupt
    obtain ⟨s, Q, hs_le, hQ_hom, hdecomp⟩ := upt_log_product_decomp hC'_upt
    have hres_T := upt_residue_lb hrh
    rw [hT_leaves] at hres_T
    have hγ_nn : 0 ≤ (Real.logb 3 (d : ℝ) - 10) / 216 := by
      have hR : (3 : ℝ) ^ (10 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd10.le
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      push_cast at hlog
      linarith
    have hsum_L : ∑ j : Fin L.length, L.get j = d := by
      rw [← List.sum_ofFn]
      have heq : List.ofFn (fun j : Fin L.length => L.get j) = L := List.ofFn_get L
      rw [heq, (degseq_nat_props hrh).1, hT_leaves]
    have hpos_L : ∀ j : Fin L.length, 1 ≤ L.get j := fun j =>
      (degseq_nat_props hrh).2.1 (L.get j) (List.get_mem L j)
    have hSP := (hhard f).2
    have hlb := high_residue_sp_size_lb hk1 (by omega : k < d)
      (by exact_mod_cast (show d ≤ n₀ by omega))
      (by exact_mod_cast (show n₀ ≤ Nw by omega))
      (by norm_num : (1 : ℝ) ≤ 2) (by positivity : (0 : ℝ) < ((4860 : ℝ) ^ d)⁻¹)
      hγ_nn hn₀_form (fun i j => hQ_hom i j) (fun _ j => hpos_L j)
      (fun _ => hsum_L) (fun _ => hres_T) (hC'_poly.symm.trans hdecomp) hSP
    have hNw_ge_half : (n : ℝ) / 2 ≤ (Nw : ℝ) := by
      have h1 : 2 ^ h ≤ Nw := (Nat.le_mul_of_pos_left (2 ^ h) (by omega : 0 < k)).trans hNw_lo
      exact h2h_half.trans (by exact_mod_cast h1)
    have hratio_ge : (n : ℝ) / (2 * (d : ℝ)) ≤ (Nw : ℝ) / (d : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hNw_ge_half (Nat.cast_nonneg d)
    have hconst : ((4860 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ = ((16796160 : ℝ) ^ d)⁻¹ := by
      rw [← mul_inv, ← mul_pow]; norm_num
    have hs_C : (s : ℝ) ≤ (C.nodeCount : ℝ) := by exact_mod_cast (hs_le.trans hC'_nc)
    calc ((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 10) / 216)
        ≤ ((4860 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ *
            ((Nw : ℝ) / (d : ℝ)) ^ ((Real.logb 3 (d : ℝ) - 10) / 216) := by
          rw [hconst]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hratio_ge hγ_nn) (by positivity)
      _ ≤ (s : ℝ) := hlb
      _ ≤ (C.nodeCount : ℝ) := hs_C

/-- **Theorem 5.6 (`d = O(log n log log n)` regime)** (`sec_upt_lb.tex:194-205`):
whenever `n ≥ 2 ^ 101`, `d ≥ 3 ^ 11`, `4 * d^2 ≤ n`, and
`25 * d ≤ ((Real.logb 3 d - 10) / 864) * Real.logb 2 n` (which holds whenever
`d ≤ ε * log₂ n * log₂ (log₂ n)` for a sufficiently small constant `ε > 0`), any UPT formula `C`
computing `IMM_{n, d}` satisfies `n ^ ((Real.logb 3 d - 10) / 864) ≤ C.nodeCount`. -/
theorem upt_formula_imm_lb_log_deg {n d N : ℕ} [NeZero n] (hn : 2 ^ 101 ≤ n) (hd : 3 ^ 11 ≤ d)
    (hd_sq : 4 * d ^ 2 ≤ n)
    (hd_log : 25 * (d : ℝ) ≤ (Real.logb 3 (d : ℝ) - 10) / 864 * Real.logb 2 n)
    (e : Fin N → Fin d × Fin n × Fin n) (T : BinTree)
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n d)
    (hupt : IsUPTFormula C T) :
    (n : ℝ) ^ ((Real.logb 3 (d : ℝ) - 10) / 864) ≤ (C.nodeCount : ℝ) := by
  have hbase := upt_formula_imm_lb hn (by omega : 270 ≤ d) e T C hC hupt
  set γ : ℝ := (Real.logb 3 (d : ℝ) - 10) / 216
  have hγ_nn : 0 ≤ γ := by
    have hR : (3 : ℝ) ^ (11 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog
    dsimp only [γ]; linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / (2 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (2 * (d : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have : (4 * d ^ 2 : ℝ) ≤ n := by exact_mod_cast hd_sq
      linarith
    have h1 : 2 * (d : ℝ) ≤ Real.sqrt n := by
      calc 2 * (d : ℝ) = Real.sqrt ((2 * (d : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hsq
    calc Real.sqrt n * (2 * (d : ℝ)) ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hpow_half : (n : ℝ) ^ (γ / 2) ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ := by
    calc (n : ℝ) ^ (γ / 2) = (Real.sqrt n) ^ γ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hγ_nn
  have hγ4_eq : γ / 4 = (Real.logb 3 (d : ℝ) - 10) / 864 := by dsimp only [γ]; ring
  have h25 : (16796160 : ℝ) ^ d ≤ (n : ℝ) ^ (γ / 4) := by
    have h16 : (16796160 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
    have hpow2 : (16796160 : ℝ) ^ d ≤ (2 : ℝ) ^ (25 * (d : ℝ)) := by
      calc (16796160 : ℝ) ^ d ≤ ((2 : ℝ) ^ (25 : ℕ)) ^ d := pow_le_pow_left₀ (by norm_num) h16 d
        _ = (2 : ℝ) ^ ((25 * d : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
        _ = (2 : ℝ) ^ (25 * (d : ℝ)) := by push_cast; rfl
    have hγ4 : (n : ℝ) ^ (γ / 4) = (2 : ℝ) ^ ((γ / 4) * Real.logb 2 n) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [hγ4]
    exact hpow2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hγ4_eq ▸ hd_log))
  have hstep : (n : ℝ) ^ (γ / 4) ≤ ((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * (d : ℝ))) ^ γ := by
    rw [le_inv_mul_iff₀ (by positivity)]
    calc (16796160 : ℝ) ^ d * (n : ℝ) ^ (γ / 4)
        ≤ (n : ℝ) ^ (γ / 4) * (n : ℝ) ^ (γ / 4) := by gcongr
      _ = (n : ℝ) ^ (γ / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ := hpow_half
  rw [← hγ4_eq]
  exact hstep.trans hbase

private theorem pow_le_of_le_pow {a b c d : ℕ} (ha : 0 < a) (hbc : b ≤ c) (hcd : a ^ c ≤ d) :
    a ^ b ≤ d :=
  (Nat.pow_le_pow_right ha hbc).trans hcd

/-- **Intro Theorem 2 (`thm:uptLB`)** (`sec_intro.tex:69-71`):
for sufficiently large `n` (`3 ^ 100000 ≤ Nat.log 2 n`), any UPT formula computing
`IMM_{n, Nat.log 2 n}` has size at least `n ^ ((Real.logb 3 (Nat.log 2 n) - 10) / 864) =
  n^{Ω(log log n)}`. -/
theorem intro_theorem_upt_imm_lb {n N : ℕ} [NeZero n] (hn_log : 3 ^ 22000 ≤ Nat.log 2 n)
    (e : Fin N → Fin (Nat.log 2 n) × Fin n × Fin n) (T : BinTree)
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n (Nat.log 2 n))
    (hupt : IsUPTFormula C T) :
    (n : ℝ) ^ ((Real.logb 3 ((Nat.log 2 n : ℕ) : ℝ) - 10) / 864) ≤ (C.nodeCount : ℝ) := by
  have hd_ge11 : 3 ^ 11 ≤ Nat.log 2 n := pow_le_of_le_pow (by decide) (by decide) hn_log
  have h2d_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (NeZero.ne n)
  have h101_le : 101 ≤ Nat.log 2 n := le_trans (by decide : 101 ≤ 3 ^ 11) hd_ge11
  have hn_ge : 2 ^ 101 ≤ n := (Nat.pow_le_pow_right two_pos h101_le).trans h2d_le
  have hd_sq : 4 * (Nat.log 2 n) ^ 2 ≤ n := by
    have h1 : ∀ m : ℕ, 10 ≤ m → 4 * m ^ 2 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [pow_succ]
        have h2 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
        have hstep : 4 * (m + 1) ^ 2 ≤ 4 * m ^ 2 * 2 := by nlinarith
        exact hstep.trans (Nat.mul_le_mul_right 2 ih)
    exact (h1 (Nat.log 2 n) (le_trans (by decide : 10 ≤ 3 ^ 11) hd_ge11)).trans h2d_le
  have hlog2n : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by
    have hR : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast h2d_le
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hlog3d : (22000 : ℝ) ≤ Real.logb 3 ((Nat.log 2 n : ℕ) : ℝ) := by
    have hR : (3 : ℝ) ^ (22000 : ℕ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hn_log
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    exact_mod_cast this
  have hd_log :
      25 * ((Nat.log 2 n : ℕ) : ℝ) ≤
        (Real.logb 3 ((Nat.log 2 n : ℕ) : ℝ) - 10) / 864 * Real.logb 2 n := by
    have h25_le : (25 : ℝ) ≤ (Real.logb 3 ((Nat.log 2 n : ℕ) : ℝ) - 10) / 864 := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  exact upt_formula_imm_lb_log_deg hn_ge hd_ge11 hd_sq hd_log e T C hC hupt

end Theorem56

/-! ### Theorem 5.7: UPT formula lower bound for stitched `NW` -/

section Theorem57

private theorem finset_prod_monomial_one {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (monomial (f i) (1 : R) : MvPolynomial σ R)) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finsupp.add_apply, ih, Finset.sum_insert hb]

/-- `stitchedNWPoly K q d` is nonzero whenever `q` is prime and `2 ≤ d ≤ q`. -/
private theorem stitchedNWPoly_ne_zero_of_prime {q d : ℕ} (hq : q.Prime) (hd2 : 2 ≤ d)
    (hdq : d ≤ q) :
    @stitchedNWPoly K _ q d ⟨hq.ne_zero⟩ ≠ 0 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let k₀ : Fin (d + 1) := ⟨d / 30, by omega⟩
  have hk₀_cond : d / 30 ≤ (k₀ : ℕ) ∧ (k₀ : ℕ) ≤ (d + 1) / 2 := by dsimp only [k₀]; omega
  let m₀ : ((Fin d × Fin q) ⊕ Fin (d + 1)) →₀ ℕ :=
    Finsupp.single (Sum.inr k₀) 1 + ∑ i : Fin d, Finsupp.single (Sum.inl (i, ⟨0, hq.pos⟩)) 1
  have hX_mon : ∀ v : (Fin d × Fin q) ⊕ Fin (d + 1),
      (X v : MvPolynomial ((Fin d × Fin q) ⊕ Fin (d + 1)) K) =
        monomial (Finsupp.single v 1) 1 := fun _ => rfl
  have hcoeff : (stitchedNWPoly K q d).coeff m₀ = 1 := by
    rw [stitchedNWPoly_eq_sum, coeff_sum]
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀_cond, and_self, ↓reduceIte, nwPoly_eq_sum, map_sum, Finset.mul_sum, coeff_sum]
      rw [Finset.sum_eq_single (fun _ : Fin (k₀ : ℕ) => (0 : ZMod q))]
      · have hmon : X (Sum.inr k₀) * (rename Sum.inl)
            (∏ i : Fin d, (X (i, ⟨(∑ j : Fin (k₀ : ℕ), (0 : ZMod q) *
              ((i : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩) :
              MvPolynomial (Fin d × Fin q) K)) = monomial m₀ (1 : K) := by
          rw [map_prod]
          simp only [zero_mul, Finset.sum_const_zero, ZMod.val_zero, rename_X]
          simp_rw [hX_mon, finset_prod_monomial_one, MvPolynomial.monomial_mul_monomial, one_mul]
          rfl
        rw [hmon, coeff_monomial]; simp
      · intro c _ hc0
        have hmon : X (Sum.inr k₀) * (rename Sum.inl)
            (∏ i : Fin d, (X (i, ⟨(∑ j : Fin (k₀ : ℕ), c j *
              ((i : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩) :
              MvPolynomial (Fin d × Fin q) K)) =
            monomial (Finsupp.single (Sum.inr k₀) 1 +
              ∑ i : Fin d, Finsupp.single (Sum.inl (i,
                ⟨(∑ j : Fin (k₀ : ℕ), c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val,
                  ZMod.val_lt _⟩)) 1) (1 : K) := by
          rw [map_prod]; simp only [rename_X]
          simp_rw [hX_mon, finset_prod_monomial_one, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hmon, coeff_monomial]
        have hne : Finsupp.single (Sum.inr k₀) 1 +
            ∑ i : Fin d, Finsupp.single (Sum.inl (i,
              ⟨(∑ j : Fin (k₀ : ℕ), c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val,
                ZMod.val_lt _⟩)) 1 ≠ m₀ := by
          intro heq
          apply hc0
          let P : Polynomial (ZMod q) := ∑ j : Fin (k₀ : ℕ), Polynomial.monomial (j : ℕ) (c j)
          have hP_eval : ∀ i : Fin d, P.eval ((i : ℕ) : ZMod q) = 0 := by
            intro i
            have h1 := congrArg (fun g : ((Fin d × Fin q) ⊕ Fin (d + 1)) →₀ ℕ =>
              g (Sum.inl (i, ⟨0, hq.pos⟩))) heq
            simp only [m₀, Finsupp.add_apply, finsupp_sum_apply] at h1
            have hr0 :
                (Finsupp.single (Sum.inr k₀ : (Fin d × Fin q) ⊕ Fin (d + 1)) (1 : ℕ))
                  (Sum.inl (i, (⟨0, hq.pos⟩ : Fin q))) = 0 := by
              simp
            have hRHS1 :
                (∑ u : Fin d,
                  (Finsupp.single
                    (Sum.inl (u, (⟨0, hq.pos⟩ : Fin q)) : (Fin d × Fin q) ⊕ Fin (d + 1)) (1 : ℕ))
                    (Sum.inl (i, (⟨0, hq.pos⟩ : Fin q)))) = 1 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro u _ hui; simp [hui]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hr0, zero_add, hRHS1] at h1
            rw [Finset.sum_eq_single i] at h1
            · have hval0 : (∑ j : Fin (k₀ : ℕ), c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val = 0 := by
                by_contra hne0
                simp [hne0] at h1
              have hz : (∑ j : Fin (k₀ : ℕ), c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)) = 0 :=
                ZMod.val_injective q (by simpa using hval0)
              dsimp only [P]
              rw [← Polynomial.coe_evalRingHom, map_sum]
              simpa [Polynomial.eval_monomial] using hz
            · intro u _ hui; simp [hui]
            · intro h; exact absurd (Finset.mem_univ i) h
          have hP0 : P = 0 := by
            by_contra hPne
            have hk₀_pos : 0 < (k₀ : ℕ) := by
              by_contra h0
              apply hPne
              exact Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)
            have hdeg_lt : P.natDegree < (k₀ : ℕ) := by
              refine lt_of_le_of_lt
                (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (n := (k₀ : ℕ) - 1)
                  fun j _ => ?_)
                (by omega)
              have hlt : (Polynomial.monomial (j : ℕ) (c j)).natDegree < (k₀ : ℕ) :=
                (Polynomial.natDegree_monomial_le _).trans_lt j.2
              omega
            let R : Finset (ZMod q) := Finset.univ.image fun i : Fin d => ((i : ℕ) : ZMod q)
            have hR_card : R.card = d := by
              rw [Finset.card_image_of_injOn]
              · simp
              · intro a _ b _ hab
                have hv := congrArg ZMod.val hab
                rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le a.2 hdq),
                  ZMod.val_natCast_of_lt (lt_of_lt_of_le b.2 hdq)] at hv
                exact Fin.ext hv
            have hR_sub : R.val ⊆ P.roots := by
              intro x hx
              rw [Finset.mem_val, Finset.mem_image] at hx
              obtain ⟨i, _, rfl⟩ := hx
              rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, hP_eval i]
            have hle1 : R.card ≤ P.roots.card :=
              Multiset.card_le_card ((Multiset.le_iff_subset R.nodup).mpr hR_sub)
            have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
            have : (k₀ : ℕ) ≤ d := by dsimp only [k₀]; omega
            omega
          funext j
          have hc := congrArg (fun Q : Polynomial (ZMod q) => Q.coeff (j : ℕ)) hP0
          have hcoeff_sum : ∀ (s : Finset (Fin (k₀ : ℕ)))
              (f : Fin (k₀ : ℕ) → Polynomial (ZMod q)) (m : ℕ),
              (∑ b ∈ s, f b).coeff m = ∑ b ∈ s, (f b).coeff m := fun s f m => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
          dsimp only [P] at hc
          rw [hcoeff_sum, Polynomial.coeff_zero] at hc
          rw [Finset.sum_eq_single j] at hc
          · simpa [Polynomial.coeff_monomial] using hc
          · intro b _ hbj
            simp [Polynomial.coeff_monomial, Fin.val_injective.ne hbj]
          · intro h; exact absurd (Finset.mem_univ j) h
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hik
      split_ifs
      · rw [nwPoly_eq_sum, map_sum, Finset.mul_sum, coeff_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [map_prod]; simp only [rename_X]
        have hmon : X (Sum.inr i) * ∏ u : Fin d,
            (X (Sum.inl (u, ⟨(∑ j : Fin (i : ℕ), c j * ((u : ℕ) : ZMod q) ^ (j : ℕ)).val,
              ZMod.val_lt _⟩)) : MvPolynomial ((Fin d × Fin q) ⊕ Fin (d + 1)) K) =
            monomial (Finsupp.single (Sum.inr i) 1 + ∑ u : Fin d,
              Finsupp.single (Sum.inl (u, ⟨(∑ j : Fin (i : ℕ), c j *
                ((u : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩)) 1) (1 : K) := by
          simp_rw [hX_mon, finset_prod_monomial_one, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hmon, coeff_monomial]
        have hne : Finsupp.single (Sum.inr i) 1 + ∑ u : Fin d,
            Finsupp.single (Sum.inl (u, ⟨(∑ j : Fin (i : ℕ), c j *
              ((u : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩)) 1 ≠ m₀ := by
          intro heq
          have hi := congrArg (fun g : ((Fin d × Fin q) ⊕ Fin (d + 1)) →₀ ℕ => g (Sum.inr i)) heq
          simp only [m₀, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply] at hi
          have h1 : (Finsupp.single (Sum.inr k₀ : (Fin d × Fin q) ⊕ Fin (d + 1)) (1 : ℕ))
              (Sum.inr i) = 0 := by
            simp [Sum.inr.injEq, Ne.symm hik]
          have h2 : ∑ u : Fin d,
              (Finsupp.single
                (Sum.inl (u, (⟨0, hq.pos⟩ : Fin q)) : (Fin d × Fin q) ⊕ Fin (d + 1)) (1 : ℕ))
                (Sum.inr i) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          rw [h1, h2] at hi
          omega
        simp [hne]
      · simp
    · intro h; exact absurd (Finset.mem_univ k₀) h
  intro h0
  simp [h0] at hcoeff

/-- **Theorem 5.7 (`thm: UPT lb for NW`)** (`sec_upt_lb.tex:215-221`):
for `270 ≤ d ≤ (1/150) (log₂ n / log₂ log₂ n)²`, prime `n / (2 d) ≤ q ≤ n / d`, and any UPT
formula `C : SPFormula K N` computing `rename e (stitchedNWPoly K q d)` over any field `K`,
`((2488320 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (4 * d)) ^ ((Real.logb 3 d - 118) / 216) ≤ C.nodeCount`. -/
theorem upt_formula_stitchedNW_lb {n q d N : ℕ}
    (hd_lo : 270 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hq_prime : q.Prime) (hq_lo : n / (2 * d) ≤ q) (hq_hi : q ≤ n / d)
    (e : (Fin d × Fin q) ⊕ Fin (d + 1) ≃ Fin N)
    (ex : Fin d × Fin q ≃ Fin (q * d))
    (T : BinTree) (C : SPFormula K N)
    (hC : C.polynomial = rename e (@stitchedNWPoly K _ q d ⟨hq_prime.ne_zero⟩))
    (hupt : IsUPTFormula C T) :
    ((2488320 : ℝ) ^ d)⁻¹ *
        ((n : ℝ) / (4 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 118) / 216) ≤
      (C.nodeCount : ℝ) := by
  classical
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  have hd4 : d ^ 4 ≤ n := deg_pow_four_le_n (by omega : 120 ≤ d) hd_hi
  have hd2_le_4 : 2 * d ^ 2 ≤ d ^ 4 := by
    have h1 : d ^ 2 ≤ d ^ 3 := by nlinarith
    have h2 : 2 * d ^ 2 ≤ d ^ 3 := by nlinarith
    nlinarith
  have hdq : d ≤ q := by
    have h1 : 2 * d ^ 2 ≤ n := hd2_le_4.trans hd4
    have h2 : d ≤ n / (2 * d) := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr (by nlinarith)
    exact h2.trans hq_lo
  -- Handle `d ≤ 3 ^ 118` trivially since `LHS ≤ 1 ≤ C.nodeCount`.
  by_cases hd118 : Real.logb 3 (d : ℝ) ≤ 118
  · have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) / (4 * (d : ℝ)) := by
      rw [one_le_div (by positivity)]
      have h4d : 4 * d ≤ n := (by nlinarith : 4 * d ≤ 2 * d ^ 2).trans (hd2_le_4.trans hd4)
      exact_mod_cast h4d
    have hrpow_le1 : ((n : ℝ) / (4 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 118) / 216) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnd_ge1 (by linarith)
    have hinv_le1 : ((2488320 : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hnc1 : (1 : ℝ) ≤ (C.nodeCount : ℝ) := by
      have : 1 ≤ C.nodeCount := by
        cases C with
        | input _ => simp [Cslib.Circuits.Formula.nodeCount_input]
        | gate _ _ => rw [Cslib.Circuits.Formula.nodeCount_gate]; omega
      exact_mod_cast this
    calc _ ≤ 1 * 1 := mul_le_mul hinv_le1 hrpow_le1 (by positivity) (by norm_num)
      _ ≤ (C.nodeCount : ℝ) := by linarith
  · push Not at hd118
    -- Since `C.polynomial = rename e (stitchedNWPoly K q d) ≠ 0`, `T.leaves = d + 1`.
    have hT_leaves : T.leaves = d + 1 := by
      have h1 : C.polynomial.IsHomogeneous T.leaves := isHomogeneous_of_isUPTFormula hupt
      have h2 : C.polynomial.IsHomogeneous (d + 1) := by
        rw [hC]; exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_stitchedNWPoly K q d)
      have hne : C.polynomial ≠ 0 := by
        rw [hC]
        intro h0
        have hst : stitchedNWPoly K q d = 0 := by
          have := congrArg (rename e.symm) h0
          simpa [rename_rename] using this
        exact stitchedNWPoly_ne_zero_of_prime hq_prime (by omega) hdq hst
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
      have hc : C.polynomial.coeff m ≠ 0 := mem_support_iff.mp hm
      exact (h1 hc).symm.trans (h2 hc)
    have hrh : T.IsRightHeavy := by rw [hupt.2.1]; exact BinTree.canon_isRightHeavy T
    set L := degseq T
    set t := L.length
    set k := uptK L
    have hsum_L : L.sum = d + 1 := by rw [(degseq_nat_props hrh).1, hT_leaves]
    obtain ⟨hk_lo_T, hk_hi_T⟩ := uptK_bounds hrh (by omega : 270 ≤ T.leaves)
    have hk_30_T : d + 1 ≤ 30 * k := hT_leaves ▸ uptK_mul_thirty_ge hrh (by omega : 270 ≤ T.leaves)
    rw [hT_leaves] at hk_lo_T hk_hi_T
    change (d + 1) / 30 ≤ k at hk_lo_T
    change 26 * k ≤ d + 1 at hk_hi_T
    have hk_ge_30 : d / 30 ≤ k := by omega
    have hk_le_half : k ≤ (d + 1) / 2 := by omega
    have hk_lo : d ≤ 30 * k := by omega
    have hk_hi : (k : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8 := by
      have hdR : (270 : ℝ) ≤ d := by exact_mod_cast hd_lo
      have h1 : (26 * k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hk_hi_T
      have hsq : Real.sqrt d ≤ (d : ℝ) / 16 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      linarith
    have hk1 : 1 ≤ k := by omega
    have h2k : 2 * k ≤ d := by omega
    -- Step 1: Zero all `y_j` for `j ≠ k` via `SPFormula.subst`, preserving `IsUPTFormula C' T`.
    let kFin : Fin (d + 1) := ⟨k, by omega⟩
    let ρ : Fin N → Option (Fin N) := fun v =>
      match e.symm v with
      | .inl _ => some v
      | .inr i => if i = kFin then some v else none
    let C' := SPFormula.subst ρ C
    have hC'_upt : IsUPTFormula C' T := hupt.subst ρ
    have hC'_nc : C'.nodeCount ≤ C.nodeCount := by simp [C']
    have hC'_poly : C'.polynomial =
        X (e (Sum.inr kFin)) * rename (e ∘ Sum.inl) (nwPoly K q d k) := by
      dsimp only [C']
      rw [SPFormula.polynomial_subst, hC, stitchedNWPoly_eq_sum, map_sum, map_sum]
      rw [Finset.sum_eq_single kFin]
      · have hcond : d / 30 ≤ (kFin : ℕ) ∧ (kFin : ℕ) ≤ (d + 1) / 2 := ⟨hk_ge_30, hk_le_half⟩
        simp only [hcond, and_self, ↓reduceIte, map_mul, rename_X, aeval_X, ρ,
          Equiv.symm_apply_apply]
        congr 1
        rw [rename_rename, aeval_rename, rename_eq_aeval]
        congr 1
        congr 1
        funext p
        simp
      · intro i _ hik
        split_ifs
        · simp [ρ, hik]
        · simp
      · intro h; exact absurd (Finset.mem_univ kFin) h
    -- Step 2: Apply Lemma 5.2 to `C'`, then apply `π_x ∘ ∂_{y_k}` to extract a degree-`d`
    -- decomposition of `rename ex (nwPoly K q d k)` with `s * t` summands!
    obtain ⟨s, Q, hs_le, hQ_hom, hdecomp⟩ := upt_log_product_decomp hC'_upt
    let πx : MvPolynomial (Fin N) K →ₐ[K] MvPolynomial (Fin (q * d)) K :=
      aeval fun v =>
        match e.symm v with
        | .inl p => X (ex p)
        | .inr _ => 0
    have hπx_hom : ∀ (m : ℕ) (P : MvPolynomial (Fin N) K), P.IsHomogeneous m →
        (πx P).IsHomogeneous m := fun m P hP => by
      refine isHomogeneous_aeval_degree_one (fun v => ?_) hP
      cases e.symm v with
      | inl p => exact isHomogeneous_X K (ex p)
      | inr _ => exact isHomogeneous_zero _ _ _
    have hLHS_deriv : πx (pderiv (e (Sum.inr kFin)) C'.polynomial) =
        rename ex (nwPoly K q d k) := by
      rw [hC'_poly, Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
      have hkill : pderiv (e (Sum.inr kFin)) (rename (e ∘ Sum.inl) (nwPoly K q d k)) = 0 := by
        rw [nwPoly_eq_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [map_prod, pderiv_finset_prod]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [rename_X, pderiv_X]
        have hne : ∀ p : Fin d × Fin q, (e ∘ Sum.inl) p ≠ e (Sum.inr kFin) := fun p h =>
          Sum.inl_ne_inr (e.injective h)
        rw [Pi.single_eq_of_ne (hne _), mul_zero]
      rw [hkill, mul_zero, zero_add]
      have hcomp : πx.comp (rename (e ∘ Sum.inl)) = rename ex :=
        algHom_ext fun p => by simp [πx]
      exact AlgHom.congr_fun hcomp (nwPoly K q d k)
    -- Apply `πx ∘ pderiv y_k` to `∑ i, ∏ j, Q i j`.
    have hRHS_deriv :
        rename ex (nwPoly K q d k) =
          ∑ i : Fin s, ∑ r : Fin t,
            πx (pderiv (e (Sum.inr kFin)) (Q i r)) *
              ∏ j ∈ Finset.univ.erase r, πx (Q i j) := by
      rw [← hLHS_deriv, hdecomp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderiv_finset_prod, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_prod, mul_comm (∏ x ∈ Finset.univ.erase r, πx (Q i x))]
    -- Package each `(i, r)` as a product of positive-degree homogeneous factors summing to `d`:
    -- if `L.get r = 1`, `πx (pderiv y_k (Q i r))` is a constant absorbed into the remaining `t - 1`
    -- factors!
    have hL_pos : ∀ j : Fin t, 1 ≤ L.get j := fun j =>
      (degseq_nat_props hrh).2.1 (L.get j) (List.get_mem L j)
    have hL_sum : ∑ j : Fin t, L.get j = d + 1 := by
      rw [← List.sum_ofFn, List.ofFn_get, hsum_L]
    have ht_ge2 : 2 ≤ t := by
      have hlog := (degseq_spec hrh).2.2.2.2.2.2.2.1
      rw [hT_leaves] at hlog
      have h1 : (2 : ℝ) ≤ (t : ℝ) := by
        have h118 : (118 : ℝ) < Real.logb 3 ((d + 1 : ℕ) : ℝ) :=
          hd118.trans (Real.logb_lt_logb (by norm_num) (by positivity) (by push_cast; linarith))
        linarith
      exact_mod_cast h1
    have hres_T := upt_residue_lb hrh
    rw [hT_leaves] at hres_T
    have hres_d : (Real.logb 3 (d : ℝ) - 10) / 216 ≤ residue k (fun j : Fin t => L.get j) := by
      have hmono : Real.logb 3 (d : ℝ) ≤ Real.logb 3 ((d + 1 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
      linarith
    have hpack_one : ∀ (i : Fin s) (r : Fin t),
        ∃ (t' : ℕ) (ds' : Fin t' → ℕ) (Q' : Fin t' → MvPolynomial (Fin (q * d)) K),
          (∀ j, (Q' j).IsHomogeneous (ds' j)) ∧
          (∀ j, 1 ≤ ds' j) ∧
          (∑ j, ds' j = d) ∧
          (Real.logb 3 (d : ℝ) - 118) / 216 ≤ residue k ds' ∧
          πx (pderiv (e (Sum.inr kFin)) (Q i r)) * ∏ j ∈ Finset.univ.erase r, πx (Q i j) =
            ∏ j : Fin t', Q' j := by
      intro i r
      have hdec := residue_decrement_one_ge hL_sum h2k r (hL_pos r)
      have hres_dec : (Real.logb 3 (d : ℝ) - 118) / 216 ≤
          residue k (fun j : Fin t => if j = r then L.get r - 1 else L.get j) := by
        linarith
      have hderiv_hom : (πx (pderiv (e (Sum.inr kFin)) (Q i r))).IsHomogeneous (L.get r - 1) := by
        refine hπx_hom _ _ ?_
        have hQhom := hQ_hom i r
        intro m hm
        rw [coeff_pderiv] at hm
        have hne : (Q i r).coeff (m + Finsupp.single (e (Sum.inr kFin)) 1) ≠ 0 :=
          left_ne_zero_of_mul hm
        have hdeg := hQhom hne
        have hdeg' : (m + Finsupp.single (e (Sum.inr kFin)) 1).degree = L.get r := by
          simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hdeg
        rw [map_add, Finsupp.degree_single] at hdeg'
        have hm_deg : m.degree = L.get r - 1 := by omega
        simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hm_deg
      by_cases hr1 : L.get r = 1
      · -- Drop slot `r` (degree `0`) and absorb the constant `πx (∂_{y_k} (Q i r))` into `r0 ≠ r`.
        let S := Finset.univ.erase r
        have hS_card : S.card = t - 1 := by simp [S]
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨r0, hr0⟩ := hS_ne
        let eqS : Fin (t - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
        let ds' : Fin (t - 1) → ℕ := fun u => L.get (eqS u).1
        let Q' : Fin (t - 1) → MvPolynomial (Fin (q * d)) K := fun u =>
          if (eqS u).1 = r0 then πx (pderiv (e (Sum.inr kFin)) (Q i r)) * πx (Q i (eqS u).1)
          else πx (Q i (eqS u).1)
        have hsum_ds' : ∑ u : Fin (t - 1), ds' u = d := by
          dsimp only [ds']
          rw [Equiv.sum_comp eqS (fun x : S => L.get x.1), Finset.sum_coe_sort S (fun j => L.get j)]
          have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin t => L.get j) (Finset.mem_univ r)
          rw [hL_sum] at h1
          change L.get r + ∑ j ∈ S, L.get j = d + 1 at h1
          omega
        have hres_le :
            residue k (fun j : Fin t => if j = r then L.get r - 1 else L.get j) ≤
              residue k ds' := by
          set ds'' : Fin t → ℕ := fun j => if j = r then L.get r - 1 else L.get j
          have hsum_if : ∑ j : Fin t, ds'' j = d := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            have hrest : ∑ j ∈ S, ds'' j = ∑ j ∈ S, L.get j :=
              Finset.sum_congr rfl fun j hj => by simp [ds'', (Finset.mem_erase.mp hj).1]
            rw [show Finset.univ.erase r = S from rfl, hrest]
            simp only [ds'', ↓reduceIte, hr1, Nat.sub_self, zero_add]
            have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin t => L.get j)
              (Finset.mem_univ r)
            rw [hL_sum] at h1
            change L.get r + ∑ j ∈ S, L.get j = d + 1 at h1
            omega
          obtain ⟨ks', _, hks'_eq⟩ := exists_residue_minimizer (k := k) (ds := ds') (by omega)
          rw [hsum_ds'] at hks'_eq
          let ks'' : Fin t → ℤ := fun j =>
            if h : j = r then 0
            else (ks' (eqS.symm ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩) : ℤ)
          have hub := residue_le_half_sum_abs k ds'' ks''
          rw [hsum_if] at hub
          refine hub.trans (le_of_eq ?_)
          rw [hks'_eq]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hr_zero : |((ks'' r : ℤ) : ℝ) - (k : ℝ) / (d : ℝ) * (ds'' r : ℝ)| = 0 := by
            simp only [ks'', ds'', ↓reduceDIte, ↓reduceIte, Int.cast_zero]
            rw [hr1]
            simp
          rw [hr_zero, zero_add, ← Finset.sum_coe_sort S]
          rw [← Equiv.sum_comp eqS]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hne : (eqS u).1 ≠ r := (Finset.mem_erase.mp (eqS u).2).1
          simp only [ks'', ds'', ds', hne, ↓reduceDIte, ↓reduceIte, Int.cast_natCast]
          have hsub_eq : (⟨(eqS u).1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩ : S) = eqS u :=
            Subtype.ext rfl
          rw [hsub_eq, Equiv.symm_apply_apply]
        refine ⟨t - 1, ds', Q', ?_, fun u => hL_pos _, hsum_ds', hres_dec.trans hres_le, ?_⟩
        · intro u
          dsimp only [Q', ds']
          split_ifs
          · have h0 : (πx (pderiv (e (Sum.inr kFin)) (Q i r))).IsHomogeneous 0 := by
              rw [hr1, Nat.sub_self] at hderiv_hom
              exact hderiv_hom
            simpa using h0.mul (hπx_hom _ _ (hQ_hom i (eqS u).1))
          · exact hπx_hom _ _ (hQ_hom i (eqS u).1)
        · dsimp only [Q']
          rw [Equiv.prod_comp eqS (fun x : S =>
            if x.1 = r0 then πx (pderiv (e (Sum.inr kFin)) (Q i r)) * πx (Q i x.1)
            else πx (Q i x.1)),
            Finset.prod_coe_sort S (fun j : Fin t =>
              if j = r0 then πx (pderiv (e (Sum.inr kFin)) (Q i r)) * πx (Q i j)
              else πx (Q i j))]
          conv_rhs => rw [← Finset.mul_prod_erase S _ hr0]
          conv_lhs => rw [← Finset.mul_prod_erase S (fun j => πx (Q i j)) hr0]
          simp only [↓reduceIte, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · -- Keep all `t` slots with degree `L.get r - 1 ≥ 1` at slot `r`!
        let ds' : Fin t → ℕ := fun j => if j = r then L.get r - 1 else L.get j
        let Q' : Fin t → MvPolynomial (Fin (q * d)) K := fun j =>
          if j = r then πx (pderiv (e (Sum.inr kFin)) (Q i r)) else πx (Q i j)
        have hsum_ds' : ∑ j : Fin t, ds' j = d := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hrest : ∑ j ∈ Finset.univ.erase r, ds' j = ∑ j ∈ Finset.univ.erase r, L.get j :=
            Finset.sum_congr rfl fun j hj => by simp [ds', (Finset.mem_erase.mp hj).1]
          rw [hrest]
          simp only [ds', ↓reduceIte]
          have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin t => L.get j) (Finset.mem_univ r)
          rw [hL_sum] at h1
          have hlr := hL_pos r
          omega
        refine ⟨t, ds', Q', ?_, ?_, hsum_ds', hres_dec, ?_⟩
        · intro j; dsimp only [Q', ds']; split_ifs with hj
          · subst hj; exact hderiv_hom
          · exact hπx_hom _ _ (hQ_hom i j)
        · intro j; dsimp only [ds']; split_ifs with hj
          · have := hL_pos r; omega
          · exact hL_pos j
        · rw [← Finset.mul_prod_erase Finset.univ Q' (Finset.mem_univ r)]
          simp only [Q', ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    choose tF dsF QF hQF_hom hdsF_pos hdsF_sum hdsF_res hQF_prod using hpack_one
    let eqP : Fin s × Fin t ≃ Fin (s * t) := finProdFinEquiv
    have hdecomp_nw : rename ex (nwPoly K q d k) =
        ∑ u : Fin (s * t), ∏ j : Fin (tF (eqP.symm u).1 (eqP.symm u).2),
          QF (eqP.symm u).1 (eqP.symm u).2 j := by
      rw [hRHS_deriv]
      symm
      rw [Equiv.sum_comp eqP.symm (fun p : Fin s × Fin t =>
          ∏ j : Fin (tF p.1 p.2), QF p.1 p.2 j), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => (hQF_prod i r).symm
    -- Step 3: Apply `high_residue_sp_size_lb` + `nwPoly_hard_sp`!
    let N_x := q * d
    have hN_lo : n ≤ 4 * N_x := by
      have hdiv : n ≤ 2 * d * (n / (2 * d)) + 2 * d := by
        have := Nat.div_add_mod n (2 * d); have := Nat.mod_lt n (show 0 < 2 * d by omega); omega
      have h1 : 2 * d * (n / (2 * d)) ≤ 2 * N_x := by
        calc 2 * d * (n / (2 * d)) ≤ 2 * d * q := Nat.mul_le_mul_left _ hq_lo
          _ = 2 * N_x := by dsimp only [N_x]; ring
      have h2 : 2 * d ≤ 2 * N_x := by
        calc 2 * d = 2 * (1 * d) := by ring
          _ ≤ 2 * (q * d) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d hq_prime.one_le)
      omega
    have hN_hi : N_x ≤ n :=
      (Nat.mul_le_mul_right d hq_hi).trans (Nat.div_mul_le_self n d)
    obtain ⟨_, hn₀_le_N, _, _⟩ := nw_param_bounds (by omega : 120 ≤ d) hd_hi hN_lo hN_hi hk_lo hk_hi
    have hn₀_le_N' :
        2 * ((d - k : ℕ) : ℝ) * (((q * d : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) ≤
          ((q * d : ℕ) : ℝ) :=
      hn₀_le_N.trans (div_le_self (Nat.cast_nonneg N_x) (by
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        linarith))
    have hdn₀ : (d : ℝ) ≤
        2 * ((d - k : ℕ) : ℝ) * (((q * d : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) := by
      have hd_le_2dk : (d : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) := by
        exact_mod_cast (show d ≤ 2 * (d - k) by omega)
      have hNk_ge1 : (1 : ℝ) ≤ ((q * d : ℕ) : ℝ) / (k : ℝ) := by
        rw [one_le_div (by exact_mod_cast hk1)]
        have : k ≤ q * d := by
          calc k ≤ d := by omega
            _ = 1 * d := (one_mul d).symm
            _ ≤ q * d := Nat.mul_le_mul_right d hq_prime.one_le
        exact_mod_cast this
      have hrpow_ge1 : (1 : ℝ) ≤ (((q * d : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) :=
        Real.one_le_rpow hNk_ge1 (by positivity)
      calc (d : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) * 1 := by linarith
        _ ≤ 2 * ((d - k : ℕ) : ℝ) *
              (((q * d : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity)
    have hSP := nwPoly_hard_sp (K := K) (by omega : 120 ≤ d) hd_hi hq_prime hq_lo hq_hi hk_lo
      hk_hi ex
    dsimp only at hSP
    have hγ_nn : 0 ≤ (Real.logb 3 (d : ℝ) - 118) / 216 := by linarith
    have hlb := high_residue_sp_size_lb hk1 (by omega : k < d) hdn₀ hn₀_le_N'
      (by norm_num : (1 : ℝ) ≤ 2) (by positivity : (0 : ℝ) < ((360 : ℝ) ^ d)⁻¹)
      hγ_nn le_rfl (fun u j => hQF_hom _ _ j) (fun u j => hdsF_pos _ _ j)
      (fun u => hdsF_sum _ _) (fun u => hdsF_res _ _) hdecomp_nw hSP
    -- Absorb the `t ≤ d + 1 ≤ 2 ^ d` factor into `2488320 = 2 * 1244160`.
    have ht_le_2d : (t : ℝ) ≤ (2 : ℝ) ^ d := by
      have ht_le : t ≤ d + 1 := by
        calc t = ∑ _j : Fin t, 1 := by simp
          _ ≤ ∑ j : Fin t, L.get j := Finset.sum_le_sum fun j _ => hL_pos j
          _ = d + 1 := hL_sum
      have hd1_2d : d + 1 ≤ 2 ^ d := by
        have h : ∀ m : ℕ, 2 ≤ m → m + 1 ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => decide
          | succ m hm ih => rw [pow_succ]; omega
        exact h d (by omega)
      exact_mod_cast ht_le.trans hd1_2d
    have hratio_ge : (n : ℝ) / (4 * (d : ℝ)) ≤ (N_x : ℝ) / (d : ℝ) := by
      rw [div_mul_eq_div_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
      have hNR : (n : ℝ) ≤ 4 * (N_x : ℝ) := by exact_mod_cast hN_lo
      linarith
    have hconst : ((2488320 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ d =
      ((360 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ := by
      have h1 : (2488320 : ℝ) = 2 * (360 * (1728 * 2)) := by norm_num
      rw [h1, mul_pow, mul_pow, mul_inv, mul_inv]
      have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [h2ne]
    have hst_ub : ((s * t : ℕ) : ℝ) ≤ (C.nodeCount : ℝ) * (2 : ℝ) ^ d := by
      rw [Nat.cast_mul]
      have hsC : (s : ℝ) ≤ (C.nodeCount : ℝ) := by exact_mod_cast (hs_le.trans hC'_nc)
      exact mul_le_mul hsC ht_le_2d (Nat.cast_nonneg t) (Nat.cast_nonneg _)
    have hmul := calc ((2488320 : ℝ) ^ d)⁻¹ *
            ((n : ℝ) / (4 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 118) / 216) * (2 : ℝ) ^ d
        = (((2488320 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ d) *
            ((n : ℝ) / (4 * (d : ℝ))) ^ ((Real.logb 3 (d : ℝ) - 118) / 216) := by ring
      _ ≤ ((360 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ *
            ((N_x : ℝ) / (d : ℝ)) ^ ((Real.logb 3 (d : ℝ) - 118) / 216) := by
          rw [hconst]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hratio_ge hγ_nn) (by positivity)
      _ ≤ ((s * t : ℕ) : ℝ) := hlb
      _ ≤ (C.nodeCount : ℝ) * (2 : ℝ) ^ d := hst_ub
    exact le_of_mul_le_mul_right hmul (by positivity)

end Theorem57

/-! ### Unconditional non-degenerate UPT witness computing `IMM_{n, d}` -/

section UPTWitness

/-- Build a binary-multiplication UPT formula computing the `(a, b)` entry of the product of a
range of `m ≥ 1` matrices `M_{off}, …, M_{off + m - 1}`, all sharing the same balanced parse tree
`balancedTree m`. -/
private def balancedTree : ℕ → BinTree
  | 0 => .leaf
  | 1 => .leaf
  | m + 2 =>
    let k := (m + 2) / 2
    .node (balancedTree k) (balancedTree (m + 2 - k))

private theorem balancedTree_leaves : ∀ m, 1 ≤ m → (balancedTree m).leaves = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => unfold balancedTree; rfl
    | m' + 2 =>
      unfold balancedTree
      set k := (m' + 2) / 2
      have hk1 : 1 ≤ k := by omega
      have hklt : k < m' + 2 := by omega
      have hr1 : 1 ≤ m' + 2 - k := by omega
      have hrlt : m' + 2 - k < m' + 2 := by omega
      rw [BinTree.leaves_node, ih k hklt hk1, ih (m' + 2 - k) hrlt hr1]
      omega

/-- Unconditional non-degenerate witness for Theorems 5.6 and Intro Theorem 2: for **any**
`n ≥ 1` and `d ≥ 1`, there exists an explicit UPT formula `C` (with canonical balanced binary tree
`(balancedTree d).canon`) computing `imm K n d`. -/
theorem exists_upt_formula_imm_witness (n d : ℕ) [NeZero n] (hd : 1 ≤ d) :
    ∃ (N : ℕ) (e : Fin N ≃ Fin d × Fin n × Fin n) (T : BinTree) (C : SPFormula K N),
      IsUPTFormula C T ∧ rename e C.polynomial = imm K n d := by
  classical
  let N := Fintype.card (Fin d × Fin n × Fin n)
  let e : Fin N ≃ Fin d × Fin n × Fin n := (Fintype.equivFin _).symm
  -- Build by strong induction on `m ≥ 1` a UPT formula for every `(off, a, b)` with `off + m ≤ d`
  -- computing the `(a, b)` entry of `∏_{i < m} M_{off + i}`, with parse trees all equal to
  -- `balancedTree m` (hence canonical parse tree `(balancedTree m).canon`).
  have hbuild : ∀ (m : ℕ), 1 ≤ m → ∀ (off : ℕ) (hoff : off + m ≤ d) (a b : Fin n),
      ∃ F : SPFormula K N,
        IsUPTFormula F (balancedTree m).canon ∧
        rename e F.polynomial =
          (List.ofFn fun i : Fin m =>
            Matrix.of fun r c : Fin n =>
              (X (⟨off + i.1, by omega⟩, r,
                c) : MvPolynomial (Fin d × Fin n × Fin n) K)).prod a b := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm off hoff a b
      match m with
      | 0 => omega
      | 1 =>
        refine ⟨.input (e.symm (⟨off, by omega⟩, a, b)), ?_, ?_⟩
        · refine ⟨trivial, by unfold balancedTree; rfl, fun P hP => ?_⟩
          simp only [parseTrees_input, Finset.mem_singleton] at hP
          subst hP; unfold balancedTree; rfl
        · rw [SPFormula.polynomial_input, rename_X, Equiv.apply_symm_apply, List.ofFn_succ,
            List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
          simp
      | m' + 2 =>
        set k := (m' + 2) / 2
        have hk1 : 1 ≤ k := by omega
        have hklt : k < m' + 2 := by omega
        have hr1 : 1 ≤ m' + 2 - k := by omega
        have hrlt : m' + 2 - k < m' + 2 := by omega
        have hL : ∀ c : Fin n, ∃ FL : SPFormula K N,
            IsUPTFormula FL (balancedTree k).canon ∧
            rename e FL.polynomial =
              (List.ofFn fun i : Fin k =>
                Matrix.of fun r s : Fin n =>
                  (X (⟨off + i.1, by omega⟩, r, s) :
                    MvPolynomial (Fin d × Fin n × Fin n) K)).prod a c :=
          fun c => ih k hklt hk1 off (by omega) a c
        have hR : ∀ c : Fin n, ∃ FR : SPFormula K N,
            IsUPTFormula FR (balancedTree (m' + 2 - k)).canon ∧
            rename e FR.polynomial =
              (List.ofFn fun i : Fin (m' + 2 - k) =>
                Matrix.of fun r s : Fin n =>
                  (X (⟨off + k + i.1, by omega⟩, r, s) :
                    MvPolynomial (Fin d × Fin n × Fin n) K)).prod c b :=
          fun c => ih (m' + 2 - k) hrlt hr1 (off + k) (by omega) c b
        choose FL hFL_upt hFL_poly using hL
        choose FR hFR_upt hFR_poly using hR
        let term (c : Fin n) : SPFormula K N :=
          SPFormula.mul fun u : Fin 2 => if u = 0 then FL c else FR c
        let F : SPFormula K N := SPFormula.add (fun _ => (1 : K)) term
        refine ⟨F, ?_, ?_⟩
        · refine ⟨fun c => ⟨rfl, fun u => by fin_cases u <;> simp [(hFL_upt c).1, (hFR_upt c).1]⟩,
            (BinTree.canon_canon _).symm, fun P hP => ?_⟩
          simp only [F, term, SPFormula.add, SPFormula.mul, parseTrees_add_gate,
            parseTrees_mul_two_gate, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_product] at hP
          obtain ⟨c, ⟨P₁, P₂⟩, ⟨hP₁, hP₂⟩, rfl⟩ := hP
          have hc1 : P₁.canon = (balancedTree k).canon := (hFL_upt c).2.2 P₁ hP₁
          have hc2 : P₂.canon = (balancedTree (m' + 2 - k)).canon := (hFR_upt c).2.2 P₂ hP₂
          have hiso : (BinTree.node P₁ P₂).IsIso (balancedTree (m' + 2)) := by
            unfold balancedTree
            exact Or.inl ⟨BinTree.isIso_iff_canon_eq.mpr hc1, BinTree.isIso_iff_canon_eq.mpr hc2⟩
          exact BinTree.isIso_iff_canon_eq.mp hiso
        · dsimp only [F, term]
          rw [SPFormula.polynomial_add, map_sum]
          have hterm_poly : ∀ c : Fin n,
              rename e (C (1 : K) * (SPFormula.mul (fun u : Fin 2 => if u =
                0 then FL c else FR c)).polynomial) =
                (List.ofFn fun i : Fin k =>
                  Matrix.of fun r s : Fin n =>
                    (X (⟨off + i.1, by omega⟩, r,
                      s) : MvPolynomial (Fin d × Fin n × Fin n) K)).prod a c *
                (List.ofFn fun i : Fin (m' + 2 - k) =>
                  Matrix.of fun r s : Fin n =>
                    (X (⟨off + k +
                      i.1, by omega⟩, r,
                        s) : MvPolynomial (Fin d × Fin n × Fin n) K)).prod c b := by
            intro c
            rw [C_1, one_mul, SPFormula.polynomial_mul, Fin.prod_univ_two, map_mul]
            simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hFL_poly c, hFR_poly c]
          simp_rw [hterm_poly]
          rw [← Matrix.mul_apply, ← List.prod_append]
          refine congrArg
            (fun L : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d × Fin n × Fin n) K)) =>
              L.prod a b) ?_
          refine List.ext_getElem
            (by rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]
                omega)
            fun idx h1 h2 => ?_
          simp only [List.length_ofFn] at h2
          rw [List.getElem_ofFn]
          by_cases hlt : idx < k
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            simp only [List.length_ofFn]
            refine Matrix.ext fun r s => ?_
            simp only [Matrix.of_apply]
            refine congrArg (X (R := K)) (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
  obtain ⟨F, hF_upt, hF_poly⟩ := hbuild d hd 0 (by omega) 0 0
  refine ⟨N, e, (balancedTree d).canon, F, hF_upt, ?_⟩
  rw [hF_poly]
  unfold imm
  refine congrArg
    (fun L : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d × Fin n × Fin n) K)) =>
      L.prod 0 0) ?_
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]) fun idx h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]
  ext r s
  simp [immMatrix]

end UPTWitness

end Papers.arxiv_2211_07691
