module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.AdditiveComb

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semantic entailment equals linear span for high-distance systems

This module proves Corollary `\ref{implClaim}` (`gacr.tex:721-743`) of Fedor Part, *Lower Bounds
for Subset Sum in Resolution with Modular Counting* (`arXiv:2202.08214`): for any prime `p ≥ 5`
and any `m`-equation linear system `M x = a` over `ZMod p` with minimum code distance
`d_M ≥ C_{I, p} * m^3` (`C_{I, p} = 6 * C_{E, p}`), a linear equation `f = b` is semantically
entailed by `M x = a` over `{0, 1}^n` if and only if it belongs to the linear span of `M x = a`.

The proof handles `m = 0` directly, `m = 1` via a sharp 2-dimensional surjectivity lemma combining
line growth with Cauchy–Davenport on the 1-dimensional quotient, and `m ≥ 2` by splitting at
`d - ⌈C_{E, p} * m^3⌉` (noting `5 m^3 ≥ (m + 1)^3` for all `m ≥ 2`).
-/

public section

namespace Papers.arxiv_2202_08214

open Finset Matrix
open scoped Pointwise

/-- Sharp 2-dimensional surjectivity lemma used for the `m = 1` case of Corollary
`\ref{implClaim}`: if `M` is a `2 × n` matrix over `ZMod p` (`p ≥ 5`) with
`d_M > 6 * C_{E, p} - (p - 1)`, then `M({0, 1}^n) = (ZMod p)^2`. -/
private theorem eccSat_dim_two_sharp {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {M : Matrix (Fin 2) (Fin n) (ZMod p)} {d : ℕ} (hM : HasMatrixMinDist M d)
    (hd : 6 * C_E p - ((p - 1 : ℕ) : ℝ) < (d : ℝ)) (a : Fin 2 → ZMod p) :
    ∃ x : Fin n → Bool, M *ᵥ boolVec p x = a := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let t₁ : ℕ := Nat.floor (2 * C_E p)
  let t₂ : ℕ := p - 1
  let t : ℕ := t₁ + t₂
  have hCE_ge : (3 / 2 : ℝ) * (p : ℝ) < C_E p := by
    have hlog := three_halves_lt_log_of_five_le hp5
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hmul := mul_lt_mul_of_pos_left hlog hp_pos
    linarith [p_mul_log_le_C_E hp2]
  have ht1_ge_p : p ≤ t₁ := by
    have h1 : (p : ℝ) ≤ 2 * C_E p := by linarith [p_le_C_E_of_three_le (by omega : 3 ≤ p)]
    exact Nat.le_floor h1
  have ht1_ratio : (p : ℝ) ^ 2 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ t₁ := by
    have hsucc : C_E p * (2 : ℝ) ≤ ((t₁ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (2 * C_E p)
      push_cast at this ⊢
      linarith
    have h1 := pow_le_one_add_inv_pow_of_C_E hp2 hsucc
    have h1' : (p : ℝ) ^ 2 ≤ ((p + 1 : ℝ) / (p : ℝ)) ^ (t₁ + 1) := by
      have heq : (1 : ℝ) + 1 / (p : ℝ) = ((p + 1 : ℝ) / (p : ℝ)) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        field_simp
      rw [heq, Real.rpow_natCast] at h1
      exact h1
    exact h1'.trans (ratio_pow_ge_next_pow hp2 ht1_ge_p)
  have ht_pos : 0 < t := by omega
  have h2tm : (t - 1) * 2 < d := by
    have ht1_le : (t₁ : ℝ) ≤ 2 * C_E p := Nat.floor_le (by linarith [C_E_pos hp2])
    have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
    have hbound : ((t - 1 : ℕ) : ℝ) * 2 < (d : ℝ) := by
      rw [Nat.cast_sub ht_pos, Nat.cast_one]
      have ht_cast : (t : ℝ) = (t₁ : ℝ) + ((p - 1 : ℕ) : ℝ) := by exact_mod_cast rfl
      have hd' : 6 * C_E p - ((p : ℝ) - 1) < (d : ℝ) := hp_sub ▸ hd
      rw [ht_cast, hp_sub]
      linarith
    exact_mod_cast hbound
  obtain ⟨cols, hdisj, hbasis⟩ := exists_disjoint_col_bases hM t (Or.inr h2tm)
  -- First `t₁` blocks yield a full line `a₁ + ZMod p • v₁` in `(ZMod p)^2`.
  let As₁ : List (Finset (Fin 2 → ZMod p)) :=
    ((List.finRange t).take t₁).map fun i ↦ (cols i).image fun j ↦ M.col j
  have hlen₁ : As₁.length = t₁ := by simp [As₁, t]
  have hspan₁ : ∀ A ∈ As₁, Submodule.span (ZMod p) (A : Set (Fin 2 → ZMod p)) = ⊤ := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    exact (hbasis i).2
  obtain ⟨v₁, hv₁_ne, a₁, ha₁⟩ := exists_line_outside_span_of_ratio_pow
    (S := ∅) (by simp) hspan₁ (hlen₁ ▸ ht1_ratio)
  have hv₁0 : v₁ ≠ 0 := fun h0 ↦ hv₁_ne (h0 ▸ Submodule.zero_mem _)
  -- Pick a nonzero linear functional `φ : (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p` with `φ v₁ = 0`.
  let φ : (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun u := v₁ 1 * u 0 - v₁ 0 * u 1
      map_add' u w := by simp; ring
      map_smul' c u := by simp; ring }
  have hφ_ker : ∀ u : Fin 2 → ZMod p, φ u = 0 → u ∈ Submodule.span (ZMod p) ({v₁} : Set _) := by
    intro u hu
    rw [Submodule.mem_span_singleton]
    by_cases h0 : v₁ 0 ≠ 0
    · refine ⟨u 0 * (v₁ 0)⁻¹, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [mul_assoc, inv_mul_cancel₀ h0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        have hrel : v₁ 1 * u 0 = v₁ 0 * u 1 := sub_eq_zero.mp hu
        calc u 0 * (v₁ 0)⁻¹ * v₁ 1 = (v₁ 1 * u 0) * (v₁ 0)⁻¹ := by ring
          _ = (v₁ 0 * u 1) * (v₁ 0)⁻¹ := by rw [hrel]
          _ = u 1 := by rw [mul_comm (v₁ 0) (u 1), mul_assoc, mul_inv_cancel₀ h0, mul_one]
    · push Not at h0
      have h1 : v₁ 1 ≠ 0 := by
        intro h1'
        apply hv₁0
        funext i; fin_cases i <;> assumption
      refine ⟨u 1 * (v₁ 1)⁻¹, funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
        have hrel : v₁ 1 * u 0 = 0 := by simpa [φ, h0] using hu
        exact ((mul_eq_zero.mp hrel).resolve_left h1).symm
      · simp [mul_assoc, inv_mul_cancel₀ h1]
  -- From each remaining block, pick a column `wIdx i` with `φ (M.col (wIdx i)) ≠ 0`.
  have hpick_w : ∀ i : Fin t, ∃ j ∈ cols i, φ (M.col j) ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hle : Submodule.span (ZMod p) (((cols i).image fun j ↦ M.col j : Finset _) :
        Set (Fin 2 → ZMod p)) ≤ Submodule.span (ZMod p) ({v₁} : Set _) := by
      rw [Submodule.span_le]
      rintro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact hφ_ker _ (hall j hj)
    rw [(hbasis i).2] at hle
    have hdim := Submodule.finrank_mono hle
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      finrank_span_singleton hv₁0] at hdim
    omega
  choose wIdx hwIdx_mem hwIdx_ne using hpick_w
  let L₂ : List (Fin t) := (List.finRange t).drop t₁
  have hL₂_len : L₂.length = p - 1 := by simp [L₂, t, t₂]
  have hcd_list : ∀ (L : List (Fin t)),
      min p (L.length + 1) ≤
        (finsetSum (L.map fun i ↦ ({0, φ (M.col (wIdx i))} : Finset (ZMod p)))).card := by
    intro L
    induction L with
    | nil => simp [finsetSum_nil]
    | cons i₀ L' ih =>
      simp only [List.map_cons, finsetSum_cons, List.length_cons]
      have hcd := ZMod.cauchy_davenport hp
        (s := ({0, φ (M.col (wIdx i₀))} : Finset (ZMod p)))
        (t := finsetSum (L'.map fun i ↦ ({0, φ (M.col (wIdx i))} : Finset (ZMod p))))
        ⟨0, by simp⟩
        ⟨0, zero_mem_finsetSum fun B hB ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB; simp⟩
      have hpair : ({0, φ (M.col (wIdx i₀))} : Finset (ZMod p)).card = 2 :=
        Finset.card_pair (Ne.symm (hwIdx_ne i₀))
      rw [hpair] at hcd
      omega
  have hfull_phi : finsetSum (L₂.map fun i ↦ ({0, φ (M.col (wIdx i))} : Finset (ZMod p))) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    have hge := hcd_list L₂
    rw [hL₂_len] at hge
    have hmin : min p (p - 1 + 1) = p := by omega
    rw [hmin] at hge
    have hle := Finset.card_le_univ
      (finsetSum (L₂.map fun i ↦ ({0, φ (M.col (wIdx i))} : Finset (ZMod p))))
    rw [ZMod.card p] at hle ⊢
    omega
  have hlift : ∀ (L : List (Fin t)) (z : ZMod p),
      z ∈ finsetSum (L.map fun i ↦ ({0, φ (M.col (wIdx i))} : Finset (ZMod p))) →
      ∃ u ∈ finsetSum (L.map fun i ↦
        insert (0 : Fin 2 → ZMod p) ((cols i).image fun j ↦ M.col j)), φ u = z := by
    intro L
    induction L with
    | nil =>
      intro z hz
      simp only [List.map_nil, finsetSum_nil, Finset.mem_singleton] at hz
      subst hz
      exact ⟨0, by simp [finsetSum_nil], map_zero φ⟩
    | cons i₀ L' ih =>
      intro z hz
      simp only [List.map_cons, finsetSum_cons, Finset.mem_add, Finset.mem_insert,
        Finset.mem_singleton] at hz
      obtain ⟨c, hc, z', hz', rfl⟩ := hz
      obtain ⟨u', hu', hφu'⟩ := ih z' hz'
      simp only [List.map_cons, finsetSum_cons]
      rcases hc with rfl | rfl
      · exact ⟨0 + u', Finset.add_mem_add (Finset.mem_insert_self _ _) hu', by simp [hφu']⟩
      · refine ⟨M.col (wIdx i₀) + u', Finset.add_mem_add ?_ hu', by simp [hφu']⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨wIdx i₀, hwIdx_mem i₀, rfl⟩)
  have hmem_z : φ (a - a₁) ∈ finsetSum (L₂.map fun i ↦
      ({0, φ (M.col (wIdx i))} : Finset (ZMod p))) := by
    rw [hfull_phi]; exact Finset.mem_univ _
  obtain ⟨u₂, hu₂_mem, hφu₂⟩ := hlift L₂ (φ (a - a₁)) hmem_z
  have hker : φ (a - a₁ - u₂) = 0 := by rw [map_sub, hφu₂, sub_self]
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hφ_ker _ hker)
  have ha_eq : a = (a₁ + α • v₁) + u₂ := by rw [hα]; abel
  have hsplit : (List.finRange t).map (fun i ↦
      insert (0 : Fin 2 → ZMod p) ((cols i).image fun j ↦ M.col j)) =
      As₁.map (insert 0) ++ L₂.map (fun i ↦
        insert (0 : Fin 2 → ZMod p) ((cols i).image fun j ↦ M.col j)) := by
    have h1 : List.finRange t = (List.finRange t).take t₁ ++ L₂ :=
      (List.take_append_drop t₁ (List.finRange t)).symm
    conv_lhs => rw [h1, List.map_append]
    simp [As₁, List.map_map, Function.comp_def]
  have ha_mem : a ∈ finsetSum ((List.finRange t).map fun i ↦
      insert (0 : Fin 2 → ZMod p) ((cols i).image fun j ↦ M.col j)) := by
    rw [hsplit, finsetSum_append, ha_eq]
    exact Finset.add_mem_add (ha₁ α) hu₂_mem
  obtain ⟨x, _, hx⟩ :=
    exists_boolVec_of_mem_finsetSum_cols hdisj (List.finRange t) (List.nodup_finRange t) ha_mem
  exact ⟨x, hx⟩

/-- **Corollary `\ref{implClaim}` (`gacr.tex:721-726`, subspace form)**: over a prime field
`ZMod p` (`p ≥ 5`), if a subspace `P` of linear equations has dimension `m` and minimum weight
`ω(P) ≥ C_{I, p} * m^3`, then every linear equation `e` semantically entailed by `P` over
`{0, 1}^n` already belongs to `P`. -/
theorem implClaim_submodule {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {P : Submodule (ZMod p) (LinEq p n)} {d : ℕ}
    (hP : HasMinWeight P d)
    (hd : C_I p * (Module.finrank (ZMod p) P : ℝ) ^ 3 ≤ (d : ℝ))
    {e : LinEq p n} (hent : BoolEntails (P : Set (LinEq p n)) e) :
    e ∈ P := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set m := Module.finrank (ZMod p) P
  by_contra hnot
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hPbot : P = ⊥ := Submodule.finrank_eq_zero.mp hm0
    have hall : ∀ x : Fin n → Bool, e.BoolSat x := fun x ↦
      (boolEntails_iff _ _).mp hent x fun d' hd' ↦ by
        change d' ∈ P at hd'
        rw [hPbot, Submodule.mem_bot] at hd'
        subst hd'
        simp [LinEq.boolSat_iff]
    have hrhs0 : e.rhs = 0 := by
      have h0 := (LinEq.boolSat_iff e (fun _ ↦ false)).mp (hall (fun _ ↦ false))
      simpa [LinEq.evalForm_eq_sum, boolVec_apply] using h0.symm
    have hcoeff0 : e.coeff = 0 := by
      funext i
      have hi := (LinEq.boolSat_iff e _).mp (hall (fun j ↦ decide (j = i)))
      rw [LinEq.evalForm_eq_sum, hrhs0] at hi
      have hsum : (∑ j : Fin n, e.coeff j * boolVec p (fun k ↦ decide (k = i)) j) = e.coeff i := by
        rw [Finset.sum_eq_single i]
        · simp [boolVec_apply]
        · intro j _ hji; simp [boolVec_apply, hji]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hsum] at hi
      exact hi
    have he0 : e = 0 := LinEq.ext hcoeff0 hrhs0
    exact hnot (he0 ▸ P.zero_mem)
  -- Pick a minimal-weight coset representative `e' = e + g` (`g ∈ P`), so `e' ∉ P`.
  let coset : Finset (LinEq p n) := Finset.univ.filter fun u ↦ u - e ∈ P
  have hcoset_ne : coset.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨e', he'_mem, he'_min⟩ := Finset.exists_min_image coset LinEq.weight hcoset_ne
  have he'_sub : e' - e ∈ P := (Finset.mem_filter.mp he'_mem).2
  have he'_notP : e' ∉ P := fun h ↦ hnot (by simpa using P.sub_mem h he'_sub)
  have he'_ent : BoolEntails (P : Set (LinEq p n)) e' := by
    rw [boolEntails_iff]
    intro x hx
    have h1 := (LinEq.boolSat_iff _ _).mp ((boolEntails_iff _ _).mp hent x hx)
    have h2 := (LinEq.boolSat_iff _ _).mp (hx (e' - e) he'_sub)
    have heq : e' = e + (e' - e) := by abel
    rw [heq, LinEq.boolSat_iff, LinEq.evalForm_add, LinEq.add_rhs, h1, h2]
  let B : Module.Basis (Fin m) (ZMod p) P := Module.finBasisOfFinrankEq (ZMod p) P rfl
  let M : Matrix (Fin m) (Fin n) (ZMod p) := Matrix.of fun i j ↦ (B i).1.coeff j
  let a : Fin m → ZMod p := fun i ↦ (B i).1.rhs
  have hsys_eq : systemSpace M a = P := by
    apply le_antisymm
    · intro u hu
      obtain ⟨y, hy1, hy2⟩ := (mem_systemSpace_iff M a u).mp hu
      have hu_eq : u = ∑ i : Fin m, y i • (B i).1 := by
        ext j
        · simp [← hy1, M, Matrix.vecMul, dotProduct, Finset.sum_apply]
        · simp [← hy2, a, dotProduct]
      rw [hu_eq]
      exact Submodule.sum_mem _ fun i _ ↦ P.smul_mem _ (B i).2
    · intro u hu
      let y : Fin m → ZMod p := fun i ↦ B.repr ⟨u, hu⟩ i
      have hcomb : (⟨u, hu⟩ : P) = ∑ i : Fin m, y i • B i :=
        (B.sum_repr ⟨u, hu⟩).symm
      have hu_eq : u = ∑ i : Fin m, y i • (B i).1 := by
        simpa using congrArg (Subtype.val (p := (· ∈ P))) hcomb
      rw [mem_systemSpace_iff]
      refine ⟨y, ?_, ?_⟩
      · funext j
        rw [hu_eq]
        simp [M, Matrix.vecMul, dotProduct, Finset.sum_apply]
      · rw [hu_eq]
        simp [a, dotProduct]
  have hM_dist : HasMatrixMinDist M d := by
    rw [hasMatrixMinDist_iff]
    intro y hy
    let u : LinEq p n := ∑ i : Fin m, y i • (B i).1
    have huP : u ∈ P := Submodule.sum_mem _ fun i _ ↦ P.smul_mem _ (B i).2
    have hu_ne : u ≠ 0 := by
      intro h0
      have hB0 : ∑ i : Fin m, y i • B i = 0 := Subtype.ext (by simpa [u] using h0)
      have hy0 : ∀ i, y i = 0 := Fintype.linearIndependent_iff.mp B.linearIndependent y hB0
      exact hy (funext hy0)
    have hcoeff : u.coeff = y ᵥ* M := by
      funext j
      simp [u, M, Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [← hcoeff, ← LinEq.weight_eq_hammingNorm]
    exact hP.le_weight huP hu_ne
  have he'_coeff_ne : e'.coeff ≠ 0 := by
    intro h0
    have hrhs_ne : e'.rhs ≠ 0 := fun hr ↦ he'_notP ((LinEq.ext h0 hr : e' = 0) ▸ P.zero_mem)
    have hdE : C_E p * (m : ℝ) ^ 3 ≤ (d : ℝ) := by
      have : 0 ≤ C_E p * (m : ℝ) ^ 3 := mul_nonneg (le_of_lt (C_E_pos hp2)) (by positivity)
      rw [C_I_eq] at hd; linarith
    obtain ⟨x, hx⟩ := eccSat hM_dist hdE a
    have hsatP : ∀ u ∈ P, u.BoolSat x := by
      intro u hu
      rw [← hsys_eq, mem_systemSpace_iff] at hu
      obtain ⟨y, hy1, hy2⟩ := hu
      rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum, ← hy1, ← hy2]
      have hdot : (∑ j : Fin n, (y ᵥ* M) j * boolVec p x j) = y ⬝ᵥ (M *ᵥ boolVec p x) := by
        simpa [dotProduct] using (Matrix.dotProduct_mulVec y M (boolVec p x)).symm
      rw [hdot, hx]
    have he'_sat := (LinEq.boolSat_iff e' x).mp ((boolEntails_iff _ _).mp he'_ent x hsatP)
    simp [LinEq.evalForm_eq_sum, h0] at he'_sat
    exact hrhs_ne he'_sat.symm
  have hfalsify_of_low_wt : ∀ (k_rem : ℕ), e'.weight + k_rem ≤ d →
      (∀ (M' : Matrix (Fin m) (Fin n) (ZMod p)) (a' : Fin m → ZMod p),
        HasMatrixMinDist M' k_rem → ∃ x : Fin n → Bool, M' *ᵥ boolVec p x = a') → False := by
    intro k_rem hwt_le hsolve
    have hj_ex : ∃ j₀ : Fin n, e'.coeff j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact he'_coeff_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hj_ex
    let b₀ : Bool := decide (e'.rhs = 0)
    let supp_e : Finset (Fin n) := Finset.univ.filter fun j ↦ e'.coeff j ≠ 0
    let ρ : PartialAssign n :=
      fun j ↦ if j ∈ supp_e then some (if j = j₀ then b₀ else false) else none
    have hρ_supp : ρ.supp = supp_e := by
      ext j
      rw [PartialAssign.mem_supp_iff]
      by_cases hj : j ∈ supp_e <;> simp [ρ, hj]
    have hρ_card : ρ.supp.card = e'.weight := by
      rw [hρ_supp, LinEq.weight_eq_hammingNorm]; rfl
    have he'_false : ∀ x : Fin n → Bool, ρ.Agrees x → ¬ e'.BoolSat x := by
      intro x hag hsat
      have hsum : e'.evalForm (boolVec p x) = e'.coeff j₀ * boolToZMod p b₀ := by
        rw [LinEq.evalForm_eq_sum]
        rw [Finset.sum_eq_single j₀]
        · have hx0 : x j₀ = b₀ :=
            (PartialAssign.agrees_iff ρ x).mp hag j₀ b₀ (by simp [ρ, supp_e, hj₀])
          simp [boolVec_apply, hx0]
        · intro j _ hjj
          by_cases hj : e'.coeff j = 0
          · simp [hj]
          · have hxj : x j = false :=
              (PartialAssign.agrees_iff ρ x).mp hag j false (by simp [ρ, supp_e, hj, hjj])
            simp [boolVec_apply, hxj]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [LinEq.boolSat_iff, hsum] at hsat
      by_cases hr0 : e'.rhs = 0
      · simp only [b₀, hr0, decide_true, boolToZMod_true, mul_one] at hsat
        exact hj₀ hsat
      · simp only [b₀, hr0, decide_false, boolToZMod_false, mul_zero] at hsat
        exact hr0 hsat.symm
    let M' : Matrix (Fin m) (Fin n) (ZMod p) :=
      Matrix.of fun i j ↦ (LinEq.restrictLin ρ ⟨M i, a i⟩).coeff j
    let a' : Fin m → ZMod p := fun i ↦ (LinEq.restrictLin ρ ⟨M i, a i⟩).rhs
    have hM'_dist : HasMatrixMinDist M' k_rem := by
      rw [hasMatrixMinDist_iff]
      intro y hy
      have hrow : y ᵥ* M' = formRestrictLin p ρ (y ᵥ* M) := by
        funext j
        simp only [Matrix.vecMul, dotProduct, M', Matrix.of_apply, LinEq.restrictLin_coeff,
          formRestrictLin_apply]
        split_ifs
        · simp
        · rfl
      have hwt_sub : hammingNorm (y ᵥ* M) ≤ hammingNorm (y ᵥ* M') + ρ.supp.card := by
        let eq0 : LinEq p n := ⟨y ᵥ* M, 0⟩
        have h := LinEq.weight_le_weight_restrictLin_add_card_supp ρ eq0
        have hcoeff_eq : (LinEq.restrictLin ρ eq0).coeff = y ᵥ* M' := by
          rw [hrow]; funext j; simp [eq0]
        simpa [eq0, LinEq.weight_eq_hammingNorm, hcoeff_eq] using h
      have hge := hM_dist.le_hammingNorm hy
      omega
    obtain ⟨x, hx⟩ := hsolve M' a' hM'_dist
    let x' := ρ.extend x
    have hsatP : ∀ u ∈ P, u.BoolSat x' := by
      intro u hu
      rw [← hsys_eq, mem_systemSpace_iff] at hu
      obtain ⟨y, hy1, hy2⟩ := hu
      have hu_eq : u = ∑ i : Fin m, y i • LinEq.mk (M i) (a i) := by
        ext j
        · simp [← hy1, Matrix.vecMul, dotProduct, Finset.sum_apply]
        · simp [← hy2, dotProduct]
      rw [hu_eq]
      have hrow_sat : ∀ i : Fin m, (LinEq.mk (M i) (a i)).BoolSat x' := fun i ↦ by
        have hi : (LinEq.restrictLin ρ ⟨M i, a i⟩).BoolSat x := by
          rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum]
          simpa [M', a', Matrix.mulVec, dotProduct] using congrFun hx i
        exact (LinEq.boolSat_restrictLin_extend_iff ρ x ⟨M i, a i⟩).mp hi
      exact LinEq.boolSat_mem_span (S := Set.range fun i : Fin m ↦ LinEq.mk (M i) (a i))
        (by rintro _ ⟨i, rfl⟩; exact hrow_sat i)
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact he'_false x' (ρ.agrees_extend x) ((boolEntails_iff _ _).mp he'_ent x' hsatP)
  let Mext : Matrix (Fin (m + 1)) (Fin n) (ZMod p) :=
    Matrix.of fun i j ↦ Fin.lastCases e'.coeff (fun i' ↦ M i') i j
  let aext : Fin (m + 1) → ZMod p :=
    Fin.lastCases (e'.rhs + 1) a
  have hMext_dist : HasMatrixMinDist Mext (min d e'.weight) := by
    rw [hasMatrixMinDist_iff]
    intro y hy
    let c : ZMod p := y (Fin.last m)
    let y₀ : Fin m → ZMod p := fun i ↦ y i.castSucc
    have hvec : y ᵥ* Mext = c • e'.coeff + y₀ ᵥ* M := by
      funext j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Mext, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        c, y₀]
      ring
    rw [hvec]
    by_cases hc : c = 0
    · have hy₀ : y₀ ≠ 0 := by
        intro h0
        apply hy
        funext i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · exact hc
        · exact congrFun h0 i'
      simp only [hc, zero_smul, zero_add]
      exact (min_le_left d e'.weight).trans (hM_dist.le_hammingNorm hy₀)
    · let g : LinEq p n := ∑ i : Fin m, (c⁻¹ * y₀ i) • (B i).1
      have hgP : g ∈ P := Submodule.sum_mem _ fun i _ ↦ P.smul_mem _ (B i).2
      have hmem_coset : e' + g ∈ coset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have : e' + g - e = (e' - e) + g := by abel
        rw [this]
        exact P.add_mem he'_sub hgP
      have hmin := he'_min (e' + g) hmem_coset
      have hcoeff_eq : c • (e' + g).coeff = c • e'.coeff + y₀ ᵥ* M := by
        funext j
        simp only [LinEq.add_coeff, Pi.smul_apply, Pi.add_apply, smul_eq_mul, g, Matrix.vecMul,
          dotProduct, M, Matrix.of_apply, Finset.sum_apply, LinEq.sum_coeff, LinEq.smul_coeff]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      have hwt_eq : hammingNorm (c • e'.coeff + y₀ ᵥ* M) = (e' + g).weight := by
        rw [← hcoeff_eq, LinEq.weight_eq_hammingNorm]
        exact hammingNorm_smul (fun _ _ _ h ↦ mul_left_cancel₀ hc h) (e' + g).coeff
      rw [hwt_eq]
      exact (min_le_right d e'.weight).trans hmin
  have hcontra_of_ext_sat : (∃ x : Fin n → Bool, Mext *ᵥ boolVec p x = aext) → False := by
    rintro ⟨x, hx⟩
    have hsatP : ∀ u ∈ P, u.BoolSat x := by
      intro u hu
      rw [← hsys_eq, mem_systemSpace_iff] at hu
      obtain ⟨y, hy1, hy2⟩ := hu
      have hu_eq : u = ∑ i : Fin m, y i • LinEq.mk (M i) (a i) := by
        ext j
        · simp [← hy1, Matrix.vecMul, dotProduct, Finset.sum_apply]
        · simp [← hy2, dotProduct]
      rw [hu_eq]
      have hrow_sat : ∀ i : Fin m, (LinEq.mk (M i) (a i)).BoolSat x := fun i ↦ by
        rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum]
        simpa [Mext, aext, Matrix.mulVec, dotProduct] using congrFun hx i.castSucc
      exact LinEq.boolSat_mem_span (S := Set.range fun i : Fin m ↦ LinEq.mk (M i) (a i))
        (by rintro _ ⟨i, rfl⟩; exact hrow_sat i)
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have he'_sat := (LinEq.boolSat_iff e' x).mp ((boolEntails_iff _ _).mp he'_ent x hsatP)
    have hlast := congrFun hx (Fin.last m)
    have hlast' : e'.evalForm (boolVec p x) = e'.rhs + 1 := by
      rw [LinEq.evalForm_eq_sum]
      simpa [Mext, aext, Matrix.mulVec, dotProduct] using hlast
    rw [he'_sat] at hlast'
    exact one_ne_zero (by linear_combination -hlast')
  by_cases hm2 : 2 ≤ m
  · let k_rem : ℕ := Nat.ceil (C_E p * (m : ℝ) ^ 3)
    by_cases hlow : e'.weight + k_rem ≤ d
    · exact hfalsify_of_low_wt k_rem hlow fun M' a' hM' ↦ eccSat hM' (Nat.le_ceil _) a'
    · push Not at hlow
      have hwt_ge : C_E p * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ ((min d e'.weight : ℕ) : ℝ) := by
        have hCE_pos : 0 < C_E p := C_E_pos hp2
        have h5m3 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ 5 * (m : ℝ) ^ 3 := by
          have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          push_cast
          nlinarith [sq_nonneg ((m : ℝ) - 2)]
        have hd_ge : C_E p * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) := by
          rw [C_I_eq] at hd; nlinarith
        have hk_lt : (k_rem : ℝ) < C_E p * (m : ℝ) ^ 3 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hlowN : d + 1 ≤ e'.weight + k_rem := by omega
        have hlowR' : (d : ℝ) + 1 ≤ (e'.weight : ℝ) + (k_rem : ℝ) := by exact_mod_cast hlowN
        have he'_ge : C_E p * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (e'.weight : ℝ) := by
          rw [C_I_eq] at hd; nlinarith
        rw [Nat.cast_min]
        exact le_min hd_ge he'_ge
      exact hcontra_of_ext_sat (eccSat hMext_dist hwt_ge aext)
  · have hm1 : m = 1 := by omega
    by_cases hlow : e'.weight + (p - 1) ≤ d
    · refine hfalsify_of_low_wt (p - 1) hlow fun M' a' hM' ↦ ?_
      let i0 : Fin m := ⟨0, by omega⟩
      have hwt0 : p - 1 ≤ hammingNorm (M' i0) := by
        have h := hM'.le_hammingNorm (y := fun _ ↦ 1)
          (by intro h0; exact one_ne_zero (congrFun h0 i0))
        have heq : (fun _ : Fin m ↦ (1 : ZMod p)) ᵥ* M' = M' i0 := by
          funext j
          simp only [Matrix.vecMul, dotProduct]
          rw [Finset.sum_eq_single i0]
          · simp
          · intro i _ hi; exact absurd (Fin.ext (by omega)) hi
          · intro hmem; exact absurd (Finset.mem_univ i0) hmem
        rwa [heq] at h
      obtain ⟨x, hx⟩ := exists_boolVec_eval_eq_of_weight_ge hwt0 (a' i0)
      refine ⟨x, funext fun i ↦ ?_⟩
      have hi : i = i0 := Fin.ext (by omega)
      subst hi
      simpa [Matrix.mulVec, dotProduct] using hx
    · push Not at hlow
      have hbound : 6 * C_E p - ((p - 1 : ℕ) : ℝ) < ((min d e'.weight : ℕ) : ℝ) := by
        have hp_sub_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
        have hd' : 6 * C_E p ≤ (d : ℝ) := by
          rw [C_I_eq, hm1] at hd
          simpa using hd
        have hlowR : (d : ℝ) < (e'.weight : ℝ) + ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hlow
        rw [Nat.cast_min]
        exact lt_min (by linarith) (by linarith)
      let e2 : Fin 2 ≃ Fin (m + 1) := finCongr (by omega)
      let M2 : Matrix (Fin 2) (Fin n) (ZMod p) := fun i j ↦ Mext (e2 i) j
      let a2 : Fin 2 → ZMod p := fun i ↦ aext (e2 i)
      have hM2_dist : HasMatrixMinDist M2 (min d e'.weight) := by
        rw [hasMatrixMinDist_iff]
        intro y hy
        let y' : Fin (m + 1) → ZMod p := fun i ↦ y (e2.symm i)
        have hy' : y' ≠ 0 := fun h0 ↦ hy (funext fun i ↦ by
          have := congrFun h0 (e2 i); simpa [y'] using this)
        have hvec : y ᵥ* M2 = y' ᵥ* Mext := by
          funext j
          simp only [Matrix.vecMul, dotProduct, M2, y']
          exact Fintype.sum_equiv e2 _ _ fun i ↦ by simp
        rw [hvec]
        exact hMext_dist.le_hammingNorm hy'
      obtain ⟨x, hx⟩ := eccSat_dim_two_sharp hp5 hM2_dist hbound a2
      refine hcontra_of_ext_sat ⟨x, funext fun i ↦ ?_⟩
      have hi := congrFun hx (e2.symm i)
      simpa [M2, a2, Matrix.mulVec, dotProduct] using hi

/-- **Corollary `\ref{implClaim}` (`gacr.tex:721-726`, matrix form)**: every `m`-equation linear
system `M x = a` over `ZMod p` (`p ≥ 5`) with `d_M ≥ C_{I, p} * m^3` semantically entails
`f = b` over `{0, 1}^n` only if `f = b` lies in the linear span of `M x = a`. -/
theorem implClaim {p m n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {M : Matrix (Fin m) (Fin n) (ZMod p)} {a : Fin m → ZMod p}
    {d : ℕ} (hM : HasMatrixMinDist M d) (hd : C_I p * (m : ℝ) ^ 3 ≤ (d : ℝ))
    {e : LinEq p n} (hent : BoolEntails (systemSpace M a : Set (LinEq p n)) e) :
    e ∈ systemSpace M a := by
  have hdim_le : Module.finrank (ZMod p) (systemSpace M a) ≤ m := by
    have hcard : (Set.range fun i : Fin m ↦ LinEq.mk (M i) (a i)).toFinset.card ≤ m := by
      calc (Set.range fun i : Fin m ↦ LinEq.mk (M i) (a i)).toFinset.card
          = (Finset.univ.image fun i : Fin m ↦ LinEq.mk (M i) (a i)).card := by
            congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = m := Finset.card_fin m
    calc Module.finrank (ZMod p) (systemSpace M a)
        ≤ (Set.range fun i : Fin m ↦ LinEq.mk (M i) (a i)).toFinset.card := by
          rw [systemSpace_eq_span]
          exact finrank_span_le_card
            (R := ZMod p) (s := Set.range fun i : Fin m ↦ LinEq.mk (M i) (a i))
      _ ≤ m := hcard
  have hd' : C_I p * (Module.finrank (ZMod p) (systemSpace M a) : ℝ) ^ 3 ≤ (d : ℝ) := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hCI : 0 ≤ C_I p := le_of_lt (C_I_pos hp2)
    have hdimR : (Module.finrank (ZMod p) (systemSpace M a) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hdim_le
    calc C_I p * (Module.finrank (ZMod p) (systemSpace M a) : ℝ) ^ 3
        ≤ C_I p * (m : ℝ) ^ 3 := by gcongr
      _ ≤ (d : ℝ) := hd
  exact implClaim_submodule hp5 (hM.hasMinWeight_systemSpace a) hd' hent

end Papers.arxiv_2202_08214
