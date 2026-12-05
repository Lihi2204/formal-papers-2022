module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kay Barshad, Aviv Gibali, and Simeon Reich, "Unrestricted Douglas-Rachford algorithms for solving
convex feasibility problems in Hilbert space", arXiv:2204.00275 (staged source arXiv051122.tex),
https://arxiv.org/abs/2204.00275. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_00275.Algorithm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Main Theorems and Remarks of Barshad–Gibali–Reich

This module formalizes the main theorems (`thm1`, `thm2`, and `thm3`) and remarks (`rem:` (a)–(d),
plus the alternative proof remark in Section 5) from Sections 3 and 5 of Barshad–Gibali–Reich
(`arXiv:2204.00275`, `arXiv051122.tex`), together with
intended-domain joint non-vacuity checks on both `EuclideanSpace ℝ (Fin 2)` and the
infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `UnrestrictedDouglasRachford.thm1_part1`: Theorem `thm1` (i) on weak convergence of $(x_n)$ via
  a weakly regular residual bound $\|S x_n - x_n\| \to 0$.
- `UnrestrictedDouglasRachford.thm1_part2`,
  `UnrestrictedDouglasRachford.thm1_part2_via_unrestrictedProd`: Theorem `thm1` (ii) on weak
  convergence of $(y_n)$ to a solution of the CFP, proved both via Opial's theorem and via the
  Section 5 unrestricted-product remark.
- `UnrestrictedDouglasRachford.thm2_part1`, `UnrestrictedDouglasRachford.thm2_part2`: Theorem `thm2`
  (i) and (ii) on weak convergence of $M$-quasi-periodic unrestricted DR algorithms.
- `UnrestrictedDouglasRachford.thm3_part1`, `UnrestrictedDouglasRachford.thm3_part2`: Theorem `thm3`
  (i) (repaired to require $n \in \{0, \dots, j_f\}$) and (ii) on weak convergence of
  $M$-quasi-periodic unrestricted products interlacing $S_n$ or $Q$ with strongly nonexpansive maps.
- `UnrestrictedDouglasRachford.thm1_part1_strong_of_finiteDimensional`,
  `UnrestrictedDouglasRachford.thm1_part2_strong_of_finiteDimensional`,
  `UnrestrictedDouglasRachford.thm2_part1_strong_of_finiteDimensional`,
  `UnrestrictedDouglasRachford.thm2_part2_strong_of_finiteDimensional`,
  `UnrestrictedDouglasRachford.thm3_part1_strong_of_finiteDimensional`,
  `UnrestrictedDouglasRachford.thm3_part2_strong_of_finiteDimensional`: Remark (a) on strong
  convergence in finite-dimensional Hilbert spaces.
- `UnrestrictedDouglasRachford.thm1_part1_of_nonexpansive`: Remark (b) specializing `thm1` (i) to
  nonexpansive operators $S$.
- `UnrestrictedDouglasRachford.cyclicDR_isQuasiPeriodic`,
  `UnrestrictedDouglasRachford.cyclicDR_weakConvergence`: Remark (c) deriving weak convergence of
  the cyclic $r$-set DR algorithm from `thm2`.
- `UnrestrictedDouglasRachford.thm3_part1_of_relaxedFNE_averaged_or_proj`,
  `UnrestrictedDouglasRachford.thm3_part2_of_relaxedFNE_averaged_or_proj`: Remark (d) specializing
  `thm3` to $\lambda$-relaxed firmly nonexpansive operators, averaged operators, and projections.
- `UnrestrictedDouglasRachford.witness_euclideanFinTwo_cyclic_interlaced`,
  `UnrestrictedDouglasRachford.witness_lpTwo_infiniteDim`: concrete finite- and infinite-dimensional
  intended-domain joint non-vacuity checks.

## Source correspondence

Anchored to `arXiv051122.tex`:
- Section 3 and Section 5:
  -  (i): `thm1_part1`.
  -  (ii): `thm1_part2`, and Section 5 remark: `thm1_part2_via_unrestrictedProd`.
  -  (i), (ii): `thm2_part1`, `thm2_part2`.
  -  (i) (repaired), (ii): `thm3_part1`, `thm3_part2`.
  -  (a): `*_strong_of_finiteDimensional`; (b): `thm1_part1_of_nonexpansive`;
    (c): `cyclicDR_isQuasiPeriodic`, `cyclicDR_weakConvergence`;
    (d): `thm3_part1_of_relaxedFNE_averaged_or_proj`,
    `thm3_part2_of_relaxedFNE_averaged_or_proj`.

## Formalization Notes

- In Theorem  (i) (`arXiv051122.tex`, line 567) and the proof of
  (lines 834–836), the index range $\{1, \dots, j_f\}$ omits $n = 0$. `thm3_part1` formalizes the
  repaired statement with `Set.Icc 0 j_f`; see `Papers/arxiv_2204_00275/Errata.lean` and
  `README.md#formalization-notes` for a compiling counterexample to the unamended range.
-/

@[expose] public section

open Filter Topology PaperLib.StronglyNonexpansive

namespace UnrestrictedDouglasRachford

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Weak convergence of the unrestricted DR algorithm via weak regularity**: if there exists a
weakly regular operator $S : E \to E$ on a real Hilbert space $E$ with
$\emptyset \ne \mathrm{Fix}(S) \subseteq \bigcap_{i=0}^{m-1} C_i$ and the unrestricted DR sequence
$(x_n)$ satisfies $\|S(x_n) - x_n\| \to 0$, then $(x_n)$ converges weakly to a unique point
$x_* \in \bigcap_{i=0}^{m-1} C_i$. -/
theorem thm1_part1 {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ)
    {S : E → E} (hS : MonotoneOperator.IsWeaklyDemiclosedAtZero S)
    (hS_fix : (Function.fixedPoints S).Nonempty)
    (hS_sub : Function.fixedPoints S ⊆ ⋂ i : Fin m, C i)
    (x₀ : E)
    (hres : Tendsto (fun n ↦
      ‖S (unrestrictedDRSeq C hne hcl hconv f r x₀ n) -
        unrestrictedDRSeq C hne hcl hconv f r x₀ n‖) atTop (𝓝 0)) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedDRSeq C hne hcl hconv f r x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) := by
  have hsub_steps :=
    (iInter_subset_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv f r 0).1
  have hfix_sub : Function.fixedPoints S ⊆
      ⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n) :=
    hS_sub.trans hsub_steps
  have hT_qne : ∀ n : ℕ,
      IsQuasiNonexpansiveOn Set.univ (unrestrictedDRStep C hne hcl hconv f r n) := fun n ↦ by
    obtain ⟨z, hz⟩ := hS_fix
    have hz_n : z ∈ Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n) :=
      Set.mem_iInter.mp (hfix_sub hz) n
    refine ⟨⟨z, Set.mem_univ z, hz_n⟩, fun x _ w hw ↦ ?_⟩
    have hd := (lipschitzWith_one_unrestrictedDRStep C hne hcl hconv f r n).dist_le_mul x w
    rw [hw.2.eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hd
    exact hd
  have hres' : Tendsto (fun n ↦
      ‖S (stepSeq x₀ (unrestrictedDRStep C hne hcl hconv f r) n) -
        stepSeq x₀ (unrestrictedDRStep C hne hcl hconv f r) n‖) atTop (𝓝 0) := by
    simpa only [← unrestrictedDRSeq_def] using hres
  obtain ⟨x_star, ⟨hx_fix, hx_lim⟩, _⟩ :=
    genOpial_tendsto_toWeakSpace_univ hS hS_fix (unrestrictedDRStep C hne hcl hconv f r)
      hT_qne hfix_sub x₀ hres'
  have hx_lim' : Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedDRSeq C hne hcl hconv f r x₀ n))
      atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
    simpa only [← unrestrictedDRSeq_def] using hx_lim
  refine ⟨x_star, ⟨hS_sub hx_fix, hx_lim'⟩, fun y ⟨_, hy_lim⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hx_lim')

/-- **Weak convergence of the composite unrestricted DR algorithm**: if $r > 1$,
$f(\{1, \dots, j_f\}) = \mathrm{Fin}\, m$, and $\mathrm{int}(\bigcap_i C_i) \ne \emptyset$, then
the alternative unrestricted DR sequence $y_n = Q^n(y_0)$ converges weakly to a unique point
$y_* \in \bigcap_{i=0}^{m-1} C_i$. -/
theorem thm1_part2 {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) {r j_f : ℕ} (hr : 1 < r) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) (y₀ : E) :
    ∃! y_star : E, y_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ n)) atTop
        (𝓝 (toWeakSpace ℝ E y_star)) := by
  let Q : E → E := compositeUnrestrictedDR C hne hcl hconv f r j_f
  have hQ_sne :=
    (compositeUnrestrictedDR_averaged_and_stronglyNonexpansive C hne hcl hconv f r j_f).2
  have hQ_fix_eq := fixedPoints_compositeUnrestrictedDR_eq_iInter C hne hcl hconv hr hj_f hint
  have hQ_fix : (Function.fixedPoints Q).Nonempty := by
    rw [hQ_fix_eq]
    exact hint.mono interior_subset
  have hQ_areg : IsAsymptoticallyRegularOn Set.univ Q :=
    hQ_sne.isAsymptoticallyRegularOn hQ_fix
  obtain ⟨y_star, ⟨hy_fix, hy_lim⟩, huniq⟩ :=
    opial_tendsto_toWeakSpace_univ hQ_sne.lipschitzWith_one hQ_areg hQ_fix y₀
  rw [hQ_fix_eq] at hy_fix
  refine ⟨y_star, ⟨hy_fix, hy_lim.congr fun n ↦ ?_⟩, fun z ⟨hz_mem, hz_lim⟩ ↦ ?_⟩
  · rw [← altUnrestrictedDRSeq_def]
  · refine huniq z ⟨hQ_fix_eq.symm ▸ hz_mem, hz_lim.congr fun n ↦ ?_⟩
    rw [altUnrestrictedDRSeq_def]

/-- **Composite unrestricted DR convergence via unrestricted products**: derives weak convergence of
$y_n = Q^n(y_0)$ to a unique point in $\bigcap_{i=0}^{m-1} C_i$ from the Dye–Reich
$M$-quasi-periodic unrestricted product theorem applied cyclically to $S_0, \dots, S_{j_f}$. -/
theorem thm1_part2_via_unrestrictedProd {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) {r j_f : ℕ} (hr : 1 < r) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) (y₀ : E) :
    ∃! y_star : E, y_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ n)) atTop
        (𝓝 (toWeakSpace ℝ E y_star)) := by
  let T : Fin (j_f + 1) → E → E := fun i ↦ unrestrictedDRStep C hne hcl hconv f r i.1
  let h : ℕ → Fin (j_f + 1) := fun n ↦ ⟨n % (j_f + 1), Nat.mod_lt n (Nat.succ_pos j_f)⟩
  have hT_sne : ∀ i : Fin (j_f + 1), IsStronglyNonexpansive (T i) := fun i ↦
    (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f r i.1).2
  have hper : ∀ n : ℕ, h (n + (j_f + 1)) = h n := fun n ↦
    Fin.ext (Nat.add_mod_right n (j_f + 1))
  have hqp : IsQuasiPeriodic (j_f + 1) h := isQuasiPeriodic_of_periodic (Nat.succ_pos j_f) hper
  have honto : Function.Surjective h := fun i ↦ ⟨i.1, Fin.ext (Nat.mod_eq_of_lt i.2)⟩
  have heq := iInter_eq_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv hr hj_f hint
  have hfix_T_eq : (⋂ i : Fin (j_f + 1), Function.fixedPoints (T i)) = ⋂ i : Fin m, C i := by
    have hprefix :
        (⋂ i : Fin (j_f + 1), Function.fixedPoints (T i)) =
          ⋂ n ∈ Set.Icc 0 j_f, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n) := by
      ext z
      simp only [Set.mem_iInter, Set.mem_Icc, T]
      exact ⟨fun h n hn ↦ h ⟨n, Nat.lt_succ_of_le hn.2⟩,
        fun h i ↦ h i.1 ⟨Nat.zero_le _, by omega⟩⟩
    rw [hprefix, ← heq.2, ← heq.1]
  have hfix_T : (⋂ i : Fin (j_f + 1), Function.fixedPoints (T i)).Nonempty := by
    rw [hfix_T_eq]
    exact hint.mono interior_subset
  obtain ⟨y_star, ⟨hy_fix, hy_lim⟩, _⟩ :=
    tendsto_toWeakSpace_unrestrictedProd_of_isQuasiPeriodic T hT_sne hfix_T hqp honto y₀
  have hperiod_shift : ∀ (n : ℕ) (z : E),
      rangeOpProd (fun k ↦ T (h k.toNat)) ((n * (j_f + 1) : ℕ) : ℤ)
        ((n * (j_f + 1) + j_f : ℕ) : ℤ) z =
        compositeUnrestrictedDR C hne hcl hconv f r j_f z := by
    intro n z
    have hstep_congr : ∀ s : ℕ, (hs : s ≤ j_f + 1) →
        rangeOpProd (fun k ↦ T (h k.toNat)) ((n * (j_f + 1) : ℕ) : ℤ)
          ((n * (j_f + 1) + s : ℕ) - 1) z =
          finComp s (fun i : Fin s ↦
            unrestrictedDRStep C hne hcl hconv f r i.1) z := by
      intro s hs
      induction s with
      | zero =>
        rw [rangeOpProd_of_lt _ (by omega), finComp_zero]
      | succ s ih =>
        have hle : ((n * (j_f + 1) : ℕ) : ℤ) ≤ ((n * (j_f + 1) + (s + 1) : ℕ) : ℤ) - 1 := by
          omega
        rw [rangeOpProd_of_le _ hle, finComp_succ_last, Function.comp_apply, Function.comp_apply]
        have hsub : ((n * (j_f + 1) + (s + 1) : ℕ) : ℤ) - 1 - 1 =
            ((n * (j_f + 1) + s : ℕ) : ℤ) - 1 := by omega
        rw [hsub, ih (Nat.le_of_succ_le hs)]
        have hidx : (((n * (j_f + 1) + (s + 1) : ℕ) : ℤ) - 1).toNat = n * (j_f + 1) + s := by
          omega
        have hmod : (n * (j_f + 1) + s) % (j_f + 1) = s := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (by omega)
        have hT_eq : T (h (((n * (j_f + 1) + (s + 1) : ℕ) : ℤ) - 1).toNat) =
            unrestrictedDRStep C hne hcl hconv f r s := by
          dsimp only [T, h]
          rw [hidx]
          congr 2
        rw [hT_eq]
        rfl
    have heq_int : ((n * (j_f + 1) + j_f : ℕ) : ℤ) =
        ((n * (j_f + 1) + (j_f + 1) : ℕ) : ℤ) - 1 := by omega
    rw [heq_int, hstep_congr (j_f + 1) le_rfl, compositeUnrestrictedDR_def]
  have hprod_eq : ∀ n : ℕ,
      unrestrictedProd T h (n * (j_f + 1) + j_f) y₀ =
        altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [zero_mul, zero_add, unrestrictedProd_eq_rangeOpProd, altUnrestrictedDRSeq_succ,
        altUnrestrictedDRSeq_zero]
      simpa only [zero_mul, zero_add, Nat.cast_zero] using hperiod_shift 0 y₀
    | succ n ih =>
      have hle_idx : n * (j_f + 1) + j_f ≤ (n + 1) * (j_f + 1) + j_f := by nlinarith
      rw [unrestrictedProd_split T h hle_idx, Function.comp_apply, ih]
      have hsucc_eq : ((n * (j_f + 1) + j_f : ℕ) : ℤ) + 1 = ((n + 1) * (j_f + 1) : ℕ) := by
        push_cast; ring
      have htail_eq : (((n + 1) * (j_f + 1) + j_f : ℕ) : ℤ) =
          (((n + 1) * (j_f + 1) + j_f : ℕ) : ℤ) := rfl
      rw [hsucc_eq, htail_eq, hperiod_shift (n + 1), ← altUnrestrictedDRSeq_succ]
  have hsubseq_tend : Tendsto (fun n ↦ n * (j_f + 1) + j_f) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by nlinarith⟩
  have hlim_succ : Tendsto
      (fun n ↦ toWeakSpace ℝ E (altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ (n + 1)))
      atTop (𝓝 (toWeakSpace ℝ E y_star)) :=
    (hy_lim.comp hsubseq_tend).congr fun n ↦ congrArg (toWeakSpace ℝ E) (hprod_eq n)
  have hlim_full : Tendsto
      (fun n ↦ toWeakSpace ℝ E (altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ n))
      atTop (𝓝 (toWeakSpace ℝ E y_star)) :=
    (tendsto_add_atTop_iff_nat 1).mp hlim_succ
  rw [hfix_T_eq] at hy_fix
  refine ⟨y_star, ⟨hy_fix, hlim_full⟩, fun z ⟨_, hz_lim⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hz_lim hlim_full)

/-- **Weak convergence of $M$-quasi-periodic unrestricted DR (common fixed point)**: if the
sequence of shifted families $n \mapsto \{C_{m,r}(n)(j)\}$ is $M$-quasi-periodic and
$\bigcap_{i=0}^{m-1} C_i \ne \emptyset$, then the unrestricted DR sequence $(x_n)$ converges
weakly to a unique common fixed point of $\{S_n\}_{n \ge 0}$. -/
theorem thm2_part1 {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) {r M : ℕ}
    (hqp : IsQuasiPeriodic M (shiftedFamily C f r))
    (hne_inter : (⋂ i : Fin m, C i).Nonempty) (x₀ : E) :
    ∃! x_star : E,
      x_star ∈ (⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedDRSeq C hne hcl hconv f r x₀ n)) atTop
          (𝓝 (toWeakSpace ℝ E x_star)) := by
  let S : ℕ → E → E := unrestrictedDRStep C hne hcl hconv f r
  let F : Set (E → E) := Set.range S
  have hS_range_eq : F = S '' Set.Icc 0 (M - 1) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range S _)
    rintro _ ⟨k, rfl⟩
    have hk_mem : shiftedFamily C f r k ∈ (shiftedFamily C f r) '' Set.Icc 0 (M - 1) := by
      have h0 : 0 + M - 1 = M - 1 := by omega
      rw [← h0, hqp.2 0]
      exact Set.mem_range_self k
    obtain ⟨j, hj, hjk⟩ := hk_mem
    exact ⟨j, hj, unrestrictedDRStep_congr_shiftedFamily C hne hcl hconv f r hjk⟩
  have hF_fin : F.Finite := by
    rw [hS_range_eq]
    exact (Set.finite_Icc 0 (M - 1)).image S
  have hF_finite : Finite ↥F := hF_fin.to_subtype
  obtain ⟨p, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥F
  let T : Fin p → E → E := fun i ↦ (e.symm i).1
  let h : ℕ → Fin p := fun n ↦ e ⟨S n, Set.mem_range_self n⟩
  have hS_eq : ∀ n : ℕ, S n = T (h n) := fun n ↦ by
    dsimp only [T, h]
    rw [Equiv.symm_apply_apply]
  have hT_sne : ∀ i : Fin p, IsStronglyNonexpansive (T i) := fun i ↦ by
    obtain ⟨n, hn⟩ := (e.symm i).2
    have hTi : T i = S n := hn.symm
    rw [hTi]
    exact (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f r n).2
  have honto : Function.Surjective h := fun i ↦ by
    obtain ⟨n, hn⟩ := (e.symm i).2
    refine ⟨n, ?_⟩
    dsimp only [h]
    have hsub : (⟨S n, Set.mem_range_self n⟩ : ↥F) = e.symm i := Subtype.ext hn
    rw [hsub, Equiv.apply_symm_apply]
  have hqp_h : IsQuasiPeriodic M h := by
    refine ⟨hqp.1, fun n ↦ Set.Subset.antisymm (Set.image_subset_range h _) ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk_mem : shiftedFamily C f r k ∈ (shiftedFamily C f r) '' Set.Icc n (n + M - 1) := by
      rw [hqp.2 n]
      exact Set.mem_range_self k
    obtain ⟨j, hj, hjk⟩ := hk_mem
    refine ⟨j, hj, ?_⟩
    dsimp only [h]
    have hSj : S j = S k := unrestrictedDRStep_congr_shiftedFamily C hne hcl hconv f r hjk
    exact congrArg e (Subtype.ext hSj)
  have hfix_eq :
      (⋂ i : Fin p, Function.fixedPoints (T i)) =
        ⋂ n : ℕ, Function.fixedPoints (S n) := by
    ext z
    simp only [Set.mem_iInter]
    constructor
    · intro hz n
      rw [hS_eq n]
      exact hz (h n)
    · intro hz i
      obtain ⟨n, hn⟩ := (e.symm i).2
      have hTi : T i = S n := hn.symm
      rw [hTi]
      exact hz n
  have hfix_T : (⋂ i : Fin p, Function.fixedPoints (T i)).Nonempty := by
    rw [hfix_eq]
    exact hne_inter.mono
      (iInter_subset_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv f r 0).1
  obtain ⟨x_star, ⟨hx_fix, hx_lim⟩, _⟩ :=
    tendsto_toWeakSpace_unrestrictedProd_of_isQuasiPeriodic T hT_sne hfix_T hqp_h honto x₀
  have hseq_eq : ∀ n : ℕ,
      unrestrictedDRSeq C hne hcl hconv f r x₀ (n + 1) = unrestrictedProd T h n x₀ :=
    fun n ↦ unrestrictedDRSeq_succ_eq_unrestrictedProd C hne hcl hconv f r x₀ T h hS_eq n
  have hlim_succ : Tendsto
      (fun n ↦ toWeakSpace ℝ E (unrestrictedDRSeq C hne hcl hconv f r x₀ (n + 1)))
      atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
    hx_lim.congr fun n ↦ congrArg (toWeakSpace ℝ E) (hseq_eq n).symm
  have hlim_full : Tendsto
      (fun n ↦ toWeakSpace ℝ E (unrestrictedDRSeq C hne hcl hconv f r x₀ n))
      atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
    (tendsto_add_atTop_iff_nat 1).mp hlim_succ
  rw [hfix_eq] at hx_fix
  refine ⟨x_star, ⟨hx_fix, hlim_full⟩, fun y ⟨_, hy_lim⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hlim_full)

/-- **Weak convergence of $M$-quasi-periodic unrestricted DR (CFP solution)**: if $r > 1$, $f$ is
surjective onto $\mathrm{Fin}\, m$, the shifted families are $M$-quasi-periodic, and
$\mathrm{int}(\bigcap_{i=0}^{m-1} C_i) \ne \emptyset$, then the unrestricted DR sequence $(x_n)$
converges weakly to a unique point $x_* \in \bigcap_{i=0}^{m-1} C_i$. -/
theorem thm2_part2 {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {f : ℕ → Fin m} (hf : Function.Surjective f) {r M : ℕ} (hr : 1 < r)
    (hqp : IsQuasiPeriodic M (shiftedFamily C f r))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) (x₀ : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedDRSeq C hne hcl hconv f r x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) := by
  have heq := iInter_eq_iInter_fixedPoints_of_surjective C hne hcl hconv hf hr hint
  have hne_inter : (⋂ i : Fin m, C i).Nonempty := hint.mono interior_subset
  obtain ⟨x_star, ⟨hx_fix, hx_lim⟩, huniq⟩ := thm2_part1 C hne hcl hconv f hqp hne_inter x₀
  rw [← heq] at hx_fix
  exact ⟨x_star, ⟨hx_fix, hx_lim⟩, fun y ⟨hy_mem, hy_lim⟩ ↦ huniq y ⟨heq ▸ hy_mem, hy_lim⟩⟩

/-- **Weak convergence of interlaced unrestricted products containing $S_0, \dots, S_{j_f}$**: if
$\mathrm{int}(\bigcap_i C_i) \ne \emptyset$, $r > 1$, $f(\{1, \dots, j_f\}) = \mathrm{Fin}\, m$,
$(T_j)_{j=0}^{k-1}$ are strongly nonexpansive with a common fixed point,
$h : \mathbb{N} \to \mathrm{Fin}\, k$ is $M$-quasi-periodic onto $\mathrm{Fin}\, k$, and
$S_n \in \{T_j\}_{j=0}^{k-1}$ for every $n \in \{0, \dots, j_f\}$, then $(P_n x)$ converges weakly
to a unique point $x_* \in \bigcap_{i=0}^{m-1} C_i$. -/
theorem thm3_part1 {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty)
    {r M j_f k : ℕ} (hr : 1 < r) (f : ℕ → Fin m) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (T : Fin k → E → E) (hT : ∀ j : Fin k, IsStronglyNonexpansive (T j))
    (hfix : (⋂ j : Fin k, Function.fixedPoints (T j)).Nonempty)
    {h : ℕ → Fin k} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (hmem : ∀ n ∈ Set.Icc 0 j_f, unrestrictedDRStep C hne hcl hconv f r n ∈ Set.range T)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) := by
  obtain ⟨x_star, ⟨hx_fix, hx_lim⟩, _⟩ :=
    tendsto_toWeakSpace_unrestrictedProd_of_isQuasiPeriodic T hT hfix hqp honto x
  have heq := iInter_eq_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv hr hj_f hint
  have hx_steps :
      x_star ∈ ⋂ n ∈ Set.Icc 0 j_f,
        Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n) := by
    rw [Set.mem_iInter]
    intro n
    rw [Set.mem_iInter]
    intro hn
    obtain ⟨j, hj⟩ := hmem n hn
    rw [← hj]
    exact Set.mem_iInter.mp hx_fix j
  have hx_inter : x_star ∈ ⋂ i : Fin m, C i := by
    rw [heq.1, heq.2]
    exact hx_steps
  refine ⟨x_star, ⟨hx_inter, hx_lim⟩, fun y ⟨_, hy_lim⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hx_lim)

/-- **Weak convergence of interlaced unrestricted products containing $Q$**: if
$\mathrm{int}(\bigcap_i C_i) \ne \emptyset$, $r > 1$, $f(\{1, \dots, j_f\}) = \mathrm{Fin}\, m$,
$(T_j)_{j=0}^{k-1}$ are strongly nonexpansive with a common fixed point,
$h : \mathbb{N} \to \mathrm{Fin}\, k$ is $M$-quasi-periodic onto $\mathrm{Fin}\, k$, and
$Q = S_{j_f} \cdots S_0$ belongs to $\{T_j\}_{j=0}^{k-1}$, then $(P_n x)$ converges weakly to a
unique point $x_* \in \bigcap_{i=0}^{m-1} C_i$. -/
theorem thm3_part2 {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty)
    {r M j_f k : ℕ} (hr : 1 < r) (f : ℕ → Fin m) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (T : Fin k → E → E) (hT : ∀ j : Fin k, IsStronglyNonexpansive (T j))
    (hfix : (⋂ j : Fin k, Function.fixedPoints (T j)).Nonempty)
    {h : ℕ → Fin k} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (hQ : compositeUnrestrictedDR C hne hcl hconv f r j_f ∈ Set.range T)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) := by
  obtain ⟨x_star, ⟨hx_fix, hx_lim⟩, _⟩ :=
    tendsto_toWeakSpace_unrestrictedProd_of_isQuasiPeriodic T hT hfix hqp honto x
  have hfixQ := fixedPoints_compositeUnrestrictedDR_eq_iInter C hne hcl hconv hr hj_f hint
  obtain ⟨j, hj⟩ := hQ
  have hx_Q : x_star ∈ Function.fixedPoints (compositeUnrestrictedDR C hne hcl hconv f r j_f) := by
    rw [← hj]
    exact Set.mem_iInter.mp hx_fix j
  rw [hfixQ] at hx_Q
  refine ⟨x_star, ⟨hx_Q, hx_lim⟩, fun y ⟨_, hy_lim⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hx_lim)

end MainTheorems

/-! ### Finite-Dimensional Strong Convergence, Cyclic Specialization, and Operator Classes -/

section Remarks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Strong convergence of unrestricted DR via weak regularity in finite dimensions**: on a
finite-dimensional real Hilbert space, weak convergence under a weakly regular residual bound
upgrades to norm convergence. -/
theorem thm1_part1_strong_of_finiteDimensional [FiniteDimensional ℝ E] {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ)
    {S : E → E} (hS : MonotoneOperator.IsWeaklyDemiclosedAtZero S)
    (hS_fix : (Function.fixedPoints S).Nonempty)
    (hS_sub : Function.fixedPoints S ⊆ ⋂ i : Fin m, C i)
    (x₀ : E)
    (hres : Tendsto (fun n ↦
      ‖S (unrestrictedDRSeq C hne hcl hconv f r x₀ n) -
        unrestrictedDRSeq C hne hcl hconv f r x₀ n‖) atTop (𝓝 0)) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (unrestrictedDRSeq C hne hcl hconv f r x₀) atTop (𝓝 x_star) := by
  obtain ⟨x_star, ⟨hx_mem, hx_weak⟩, _⟩ :=
    thm1_part1 C hne hcl hconv f r hS hS_fix hS_sub x₀ hres
  have hx_strong := tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨x_star, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- **Strong convergence of composite unrestricted DR in finite dimensions**: on a
finite-dimensional real Hilbert space, $(y_n)$ converges in norm to a unique point in
$\bigcap_{i=0}^{m-1} C_i$. -/
theorem thm1_part2_strong_of_finiteDimensional [FiniteDimensional ℝ E] {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) {r j_f : ℕ} (hr : 1 < r) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) (y₀ : E) :
    ∃! y_star : E, y_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀) atTop (𝓝 y_star) := by
  obtain ⟨y_star, ⟨hy_mem, hy_weak⟩, _⟩ :=
    thm1_part2 C hne hcl hconv f hr hj_f hint y₀
  have hy_strong := tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hy_weak
  exact ⟨y_star, ⟨hy_mem, hy_strong⟩, fun z ⟨_, hz⟩ ↦ tendsto_nhds_unique hz hy_strong⟩

/-- **Strong convergence of $M$-quasi-periodic unrestricted DR (common fixed point) in finite
dimensions**: on a finite-dimensional real Hilbert space, $(x_n)$ converges in norm to a unique
common fixed point of $\{S_n\}_{n \ge 0}$. -/
theorem thm2_part1_strong_of_finiteDimensional [FiniteDimensional ℝ E] {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) {r M : ℕ}
    (hqp : IsQuasiPeriodic M (shiftedFamily C f r))
    (hne_inter : (⋂ i : Fin m, C i).Nonempty) (x₀ : E) :
    ∃! x_star : E,
      x_star ∈ (⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) ∧
        Tendsto (unrestrictedDRSeq C hne hcl hconv f r x₀) atTop (𝓝 x_star) := by
  obtain ⟨x_star, ⟨hx_mem, hx_weak⟩, _⟩ := thm2_part1 C hne hcl hconv f hqp hne_inter x₀
  have hx_strong := tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨x_star, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- **Strong convergence of $M$-quasi-periodic unrestricted DR (CFP solution) in finite
dimensions**: on a finite-dimensional real Hilbert space with nonempty interior intersection,
$(x_n)$ converges in norm to a unique point in $\bigcap_{i=0}^{m-1} C_i$. -/
theorem thm2_part2_strong_of_finiteDimensional [FiniteDimensional ℝ E] {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {f : ℕ → Fin m} (hf : Function.Surjective f) {r M : ℕ} (hr : 1 < r)
    (hqp : IsQuasiPeriodic M (shiftedFamily C f r))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) (x₀ : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (unrestrictedDRSeq C hne hcl hconv f r x₀) atTop (𝓝 x_star) := by
  obtain ⟨x_star, ⟨hx_mem, hx_weak⟩, _⟩ := thm2_part2 C hne hcl hconv hf hr hqp hint x₀
  have hx_strong := tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨x_star, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- **Strong convergence of interlaced products containing $S_0, \dots, S_{j_f}$ in finite
dimensions**: on a finite-dimensional real Hilbert space, $(P_n x)$ converges in norm to a unique
point in $\bigcap_{i=0}^{m-1} C_i$. -/
theorem thm3_part1_strong_of_finiteDimensional [FiniteDimensional ℝ E] {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty)
    {r M j_f k : ℕ} (hr : 1 < r) (f : ℕ → Fin m) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (T : Fin k → E → E) (hT : ∀ j : Fin k, IsStronglyNonexpansive (T j))
    (hfix : (⋂ j : Fin k, Function.fixedPoints (T j)).Nonempty)
    {h : ℕ → Fin k} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (hmem : ∀ n ∈ Set.Icc 0 j_f, unrestrictedDRStep C hne hcl hconv f r n ∈ Set.range T)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ unrestrictedProd T h n x) atTop (𝓝 x_star) := by
  obtain ⟨x_star, ⟨hx_mem, hx_weak⟩, _⟩ :=
    thm3_part1 C hne hcl hconv hint hr f hj_f T hT hfix hqp honto hmem x
  have hx_strong := tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨x_star, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- **Strong convergence of interlaced products containing $Q$ in finite dimensions**: on a
finite-dimensional real Hilbert space, $(P_n x)$ converges in norm to a unique point in
$\bigcap_{i=0}^{m-1} C_i$. -/
theorem thm3_part2_strong_of_finiteDimensional [FiniteDimensional ℝ E] {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty)
    {r M j_f k : ℕ} (hr : 1 < r) (f : ℕ → Fin m) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (T : Fin k → E → E) (hT : ∀ j : Fin k, IsStronglyNonexpansive (T j))
    (hfix : (⋂ j : Fin k, Function.fixedPoints (T j)).Nonempty)
    {h : ℕ → Fin k} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (hQ : compositeUnrestrictedDR C hne hcl hconv f r j_f ∈ Set.range T)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ unrestrictedProd T h n x) atTop (𝓝 x_star) := by
  obtain ⟨x_star, ⟨hx_mem, hx_weak⟩, _⟩ :=
    thm3_part2 C hne hcl hconv hint hr f hj_f T hT hfix hqp honto hQ x
  have hx_strong := tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨x_star, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- **Weak convergence of unrestricted DR with a nonexpansive residual operator**: specializes
weak convergence under a weakly regular operator $S$ to any nonexpansive ($1$-Lipschitz) operator
$S : E \to E$. -/
theorem thm1_part1_of_nonexpansive {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ)
    {S : E → E} (hS : LipschitzWith 1 S)
    (hS_fix : (Function.fixedPoints S).Nonempty)
    (hS_sub : Function.fixedPoints S ⊆ ⋂ i : Fin m, C i)
    (x₀ : E)
    (hres : Tendsto (fun n ↦
      ‖S (unrestrictedDRSeq C hne hcl hconv f r x₀ n) -
        unrestrictedDRSeq C hne hcl hconv f r x₀ n‖) atTop (𝓝 0)) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedDRSeq C hne hcl hconv f r x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) :=
  thm1_part1 C hne hcl hconv f r hS.isWeaklyDemiclosedAtZero hS_fix hS_sub x₀ hres

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- **Quasi-periodicity of the cyclic shifted family**: the cyclic selection map
$f(n) := n \bmod m$ produces an $m$-quasi-periodic shifted family $C_{m,r}$ whenever $m > 0$. -/
theorem cyclicDR_isQuasiPeriodic {m : ℕ} (hm : 0 < m) (C : Fin m → Set E) (r : ℕ) :
    IsQuasiPeriodic m (shiftedFamily C (fun n ↦ ⟨n % m, Nat.mod_lt n hm⟩) r) := by
  refine isQuasiPeriodic_of_periodic hm fun n ↦ funext fun j ↦ ?_
  rw [shiftedFamily_apply, shiftedFamily_apply]
  congr 2
  have hmul_add : (r - 1) * (n + m) + j.1 = ((r - 1) * n + j.1) + (r - 1) * m := by ring
  rw [hmul_add, Nat.add_mul_mod_self_right]

/-- **Weak convergence of the cyclic $r$-set DR algorithm**: under
$\mathrm{int}(\bigcap_{i=0}^{m-1} C_i) \ne \emptyset$, $m > 0$, and $r > 1$, the cyclic $r$-set
Douglas–Rachford algorithm converges weakly to a unique point $x_* \in \bigcap_{i=0}^{m-1} C_i$. -/
theorem cyclicDR_weakConvergence {m : ℕ} (hm : 0 < m) (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {r : ℕ} (hr : 1 < r) (hint : (interior (⋂ i : Fin m, C i)).Nonempty) (x₀ : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E
        (unrestrictedDRSeq C hne hcl hconv (fun n ↦ ⟨n % m, Nat.mod_lt n hm⟩) r x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) := by
  let f : ℕ → Fin m := fun n ↦ ⟨n % m, Nat.mod_lt n hm⟩
  have hf : Function.Surjective f := fun i ↦ ⟨i.1, Fin.ext (Nat.mod_eq_of_lt i.2)⟩
  exact thm2_part2 C hne hcl hconv hf hr (cyclicDR_isQuasiPeriodic hm C r) hint x₀

private lemma isStronglyNonexpansive_of_relaxedFNE_averaged_or_proj {T : E → E}
    (h : (∃ lam ∈ Set.Ioo (0 : ℝ) 2, ∃ U : E → E,
        IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U) ∨
      (∃ a : ℝ, IsAveraged a T) ∨
      (∃ (K : Set E) (hneK : K.Nonempty) (hclK : IsClosed K) (hconvK : Convex ℝ K),
        T = GameTheory.hilbertProjection K hneK hclK.isComplete hconvK)) :
    IsStronglyNonexpansive T := by
  rcases h with ⟨lam, hlam, U, hU, rfl⟩ | ⟨a, havg⟩ | ⟨K, hneK, hclK, hconvK, rfl⟩
  · exact isStronglyNonexpansive_krasnoselskiiAvg_of_isFirmlyNonexpansive hU hlam
  · exact havg.isStronglyNonexpansive
  · exact (isFirmlyNonexpansive_iff_isAveraged_one_half.mp
      (GameTheory.isFirmlyNonexpansive_hilbertProjection K hneK hclK.isComplete
        hconvK)).isStronglyNonexpansive

/-- **Interlaced unrestricted products of relaxed firmly nonexpansive, averaged, and projection
operators (covering $S_0, \dots, S_{j_f}$)**: weak convergence to a unique point in
$\bigcap_{i=0}^{m-1} C_i$ when each $T_j$ is a $\lambda$-relaxation ($\lambda \in (0, 2)$) of a
firmly nonexpansive operator, an averaged operator, or a metric projection onto a nonempty closed
convex set. -/
theorem thm3_part1_of_relaxedFNE_averaged_or_proj {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty)
    {r M j_f k : ℕ} (hr : 1 < r) (f : ℕ → Fin m) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (T : Fin k → E → E)
    (hT : ∀ j : Fin k,
      (∃ lam ∈ Set.Ioo (0 : ℝ) 2, ∃ U : E → E,
          IsFirmlyNonexpansive U ∧ T j = krasnoselskiiAvg lam U) ∨
        (∃ a : ℝ, IsAveraged a (T j)) ∨
        (∃ (K : Set E) (hneK : K.Nonempty) (hclK : IsClosed K) (hconvK : Convex ℝ K),
          T j = GameTheory.hilbertProjection K hneK hclK.isComplete hconvK))
    (hfix : (⋂ j : Fin k, Function.fixedPoints (T j)).Nonempty)
    {h : ℕ → Fin k} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (hmem : ∀ n ∈ Set.Icc 0 j_f, unrestrictedDRStep C hne hcl hconv f r n ∈ Set.range T)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) :=
  thm3_part1 C hne hcl hconv hint hr f hj_f T
    (fun j ↦ isStronglyNonexpansive_of_relaxedFNE_averaged_or_proj (hT j)) hfix hqp honto hmem x

/-- **Interlaced unrestricted products of relaxed firmly nonexpansive, averaged, and projection
operators (containing $Q$)**: weak convergence to a unique point in $\bigcap_{i=0}^{m-1} C_i$ when
each $T_j$ is a $\lambda$-relaxation ($\lambda \in (0, 2)$) of a firmly nonexpansive operator, an
averaged operator, or a metric projection onto a nonempty closed convex set. -/
theorem thm3_part2_of_relaxedFNE_averaged_or_proj {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty)
    {r M j_f k : ℕ} (hr : 1 < r) (f : ℕ → Fin m) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (T : Fin k → E → E)
    (hT : ∀ j : Fin k,
      (∃ lam ∈ Set.Ioo (0 : ℝ) 2, ∃ U : E → E,
          IsFirmlyNonexpansive U ∧ T j = krasnoselskiiAvg lam U) ∨
        (∃ a : ℝ, IsAveraged a (T j)) ∨
        (∃ (K : Set E) (hneK : K.Nonempty) (hclK : IsClosed K) (hconvK : Convex ℝ K),
          T j = GameTheory.hilbertProjection K hneK hclK.isComplete hconvK))
    (hfix : (⋂ j : Fin k, Function.fixedPoints (T j)).Nonempty)
    {h : ℕ → Fin k} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (hQ : compositeUnrestrictedDR C hne hcl hconv f r j_f ∈ Set.range T)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) :=
  thm3_part2 C hne hcl hconv hint hr f hj_f T
    (fun j ↦ isStronglyNonexpansive_of_relaxedFNE_averaged_or_proj (hT j)) hfix hqp honto hQ x

end Remarks

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete finite-dimensional joint non-vacuity check on `EuclideanSpace ℝ (Fin 2)`: three
distinct shifted closed balls with nonempty interior intersection satisfy all hypotheses of
`thm1_part2`, `thm2_part2`, `cyclicDR_weakConvergence`, and `thm3_part1_strong_of_finiteDimensional`
(interlacing the step operators $S_0, S_1, S_2$ with a metric projection $P_{C_0}$). -/
theorem witness_euclideanFinTwo_cyclic_interlaced :
    let E := EuclideanSpace ℝ (Fin 2)
    let C : Fin 3 → Set E :=
      ![Metric.closedBall 0 2, Metric.closedBall (EuclideanSpace.single 0 (1 / 2)) 2,
        Metric.closedBall (EuclideanSpace.single 1 (1 / 2)) 2]
    let hne : ∀ i, (C i).Nonempty := fun i ↦ by
      fin_cases i
      · exact ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      · exact ⟨EuclideanSpace.single 0 (1 / 2), Metric.mem_closedBall_self (by norm_num)⟩
      · exact ⟨EuclideanSpace.single 1 (1 / 2), Metric.mem_closedBall_self (by norm_num)⟩
    let hcl : ∀ i, IsClosed (C i) := fun i ↦ by fin_cases i <;> exact Metric.isClosed_closedBall
    let hconv : ∀ i, Convex ℝ (C i) := fun i ↦ by fin_cases i <;> exact convex_closedBall _ _
    let f : ℕ → Fin 3 := fun n ↦ ⟨n % 3, Nat.mod_lt n (by norm_num)⟩
    let T : Fin 4 → E → E :=
      ![unrestrictedDRStep C hne hcl hconv f 2 0,
        unrestrictedDRStep C hne hcl hconv f 2 1,
        unrestrictedDRStep C hne hcl hconv f 2 2,
        GameTheory.hilbertProjection (C 0) (hne 0) (hcl 0).isComplete (hconv 0)]
    let h : ℕ → Fin 4 := fun n ↦ ⟨n % 4, Nat.mod_lt n (by norm_num)⟩
    (∃! x_star : E, x_star ∈ ⋂ i : Fin 3, C i ∧
      Tendsto (unrestrictedDRSeq C hne hcl hconv f 2 (EuclideanSpace.single 0 5)) atTop
        (𝓝 x_star)) ∧
    (∃! x_star : E, x_star ∈ ⋂ i : Fin 3, C i ∧
      Tendsto (fun n ↦ unrestrictedProd T h n (EuclideanSpace.single 0 5)) atTop (𝓝 x_star)) := by
  intro E C hne hcl hconv f T h
  have hint : (interior (⋂ i : Fin 3, C i)).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball (0 : E) (1 / 2), fun y hy ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Set.mem_iInter]
    intro i
    fin_cases i
    · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
    · refine Metric.mem_closedBall.mpr ?_
      have hs : ‖(EuclideanSpace.single 0 (1 / 2 : ℝ) : E)‖ = 1 / 2 := by simp
      calc dist y (EuclideanSpace.single 0 (1 / 2))
          = ‖y - EuclideanSpace.single 0 (1 / 2)‖ := dist_eq_norm _ _
        _ ≤ ‖y‖ + ‖(EuclideanSpace.single 0 (1 / 2 : ℝ) : E)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    · refine Metric.mem_closedBall.mpr ?_
      have hs : ‖(EuclideanSpace.single 1 (1 / 2 : ℝ) : E)‖ = 1 / 2 := by simp
      calc dist y (EuclideanSpace.single 1 (1 / 2))
          = ‖y - EuclideanSpace.single 1 (1 / 2)‖ := dist_eq_norm _ _
        _ ≤ ‖y‖ + ‖(EuclideanSpace.single 1 (1 / 2 : ℝ) : E)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
  have hf : Function.Surjective f := fun i ↦ ⟨i.1, Fin.ext (Nat.mod_eq_of_lt i.2)⟩
  have hcyc_weak := cyclicDR_weakConvergence (by norm_num : 0 < 3) C hne hcl hconv
    (by norm_num : 1 < 2) hint (EuclideanSpace.single 0 5)
  obtain ⟨x_star1, ⟨hx1_mem, hx1_weak⟩, _⟩ := hcyc_weak
  have hx1_strong := tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx1_weak
  refine ⟨⟨x_star1, ⟨hx1_mem, hx1_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx1_strong⟩, ?_⟩
  have hj_f : f '' Set.Icc 1 3 = Set.univ := by
    ext i
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_univ, iff_true]
    fin_cases i
    · exact ⟨3, ⟨by norm_num, by norm_num⟩, by decide⟩
    · exact ⟨1, ⟨by norm_num, by norm_num⟩, by decide⟩
    · exact ⟨2, ⟨by norm_num, by norm_num⟩, by decide⟩
  have hT_sne : ∀ j : Fin 4, IsStronglyNonexpansive (T j) := fun j ↦ by
    fin_cases j
    · exact (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f 2 0).2
    · exact (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f 2 1).2
    · exact (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f 2 2).2
    · exact (isFirmlyNonexpansive_iff_isAveraged_one_half.mp
        (GameTheory.isFirmlyNonexpansive_hilbertProjection (C 0) (hne 0)
          (hcl 0).isComplete (hconv 0))).isStronglyNonexpansive
  have hfix : (⋂ j : Fin 4, Function.fixedPoints (T j)).Nonempty := by
    refine ⟨0, Set.mem_iInter.mpr fun j ↦ ?_⟩
    have h0_inter : (0 : E) ∈ ⋂ i : Fin 3, C i :=
      Set.mem_iInter.mpr fun i ↦ by
        fin_cases i
        · exact Metric.mem_closedBall_self (by norm_num)
        · have hs : ‖(EuclideanSpace.single 0 (1 / 2 : ℝ) : E)‖ = 1 / 2 := by simp
          dsimp [C]
          rw [Metric.mem_closedBall, dist_zero_left]
          linarith
        · have hs : ‖(EuclideanSpace.single 1 (1 / 2 : ℝ) : E)‖ = 1 / 2 := by simp
          dsimp [C]
          rw [Metric.mem_closedBall, dist_zero_left]
          linarith
    have h0_steps :=
      (iInter_subset_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv f 2 3).1 h0_inter
    fin_cases j
    · exact Set.mem_iInter.mp h0_steps 0
    · exact Set.mem_iInter.mp h0_steps 1
    · exact Set.mem_iInter.mp h0_steps 2
    · exact GameTheory.hilbertProjection_eq_self (hne 0) (hcl 0).isComplete (hconv 0)
        (Set.mem_iInter.mp h0_inter 0)
  have hqp : IsQuasiPeriodic 4 h :=
    isQuasiPeriodic_of_periodic (by norm_num) fun n ↦ Fin.ext (Nat.add_mod_right n 4)
  have honto : Function.Surjective h := fun i ↦ ⟨i.1, Fin.ext (Nat.mod_eq_of_lt i.2)⟩
  have hmem : ∀ n ∈ Set.Icc 0 3, unrestrictedDRStep C hne hcl hconv f 2 n ∈ Set.range T := by
    intro n hn
    rcases hn with ⟨_, hn3⟩
    interval_cases n
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · refine ⟨0, ?_⟩
      refine unrestrictedDRStep_congr_shiftedFamily C hne hcl hconv f 2 (funext fun j ↦ ?_)
      fin_cases j <;> simp [shiftedFamily_apply, f]
  exact thm3_part1_strong_of_finiteDimensional C hne hcl hconv hint (by norm_num) f hj_f
    T hT_sne hfix hqp honto hmem (EuclideanSpace.single 0 5)

/-- Infinite-dimensional Hilbert-space joint non-vacuity check on `lp (fun _ : ℕ ↦ ℝ) 2`:
two distinct shifted closed balls with nonempty interior intersection satisfy `thm2_part2`,
`thm3_part1`, and `thm3_part2` in infinite dimension. -/
theorem witness_lpTwo_infiniteDim :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let v₀ : E := lp.single 2 0 (1 : ℝ)
    let C : Fin 2 → Set E := ![Metric.closedBall 0 2, Metric.closedBall v₀ 2]
    let hne : ∀ i, (C i).Nonempty := fun i ↦ by
      fin_cases i
      · exact ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      · exact ⟨v₀, Metric.mem_closedBall_self (by norm_num)⟩
    let hcl : ∀ i, IsClosed (C i) := fun i ↦ by fin_cases i <;> exact Metric.isClosed_closedBall
    let hconv : ∀ i, Convex ℝ (C i) := fun i ↦ by fin_cases i <;> exact convex_closedBall _ _
    let f : ℕ → Fin 2 := fun n ↦ ⟨n % 2, Nat.mod_lt n (by norm_num)⟩
    let Q : E → E := compositeUnrestrictedDR C hne hcl hconv f 2 2
    (∃! x_star : E, x_star ∈ ⋂ i : Fin 2, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E
        (unrestrictedDRSeq C hne hcl hconv f 2 (lp.single 2 1 5) n)) atTop
        (𝓝 (toWeakSpace ℝ E x_star))) ∧
    (∃! x_star : E, x_star ∈ ⋂ i : Fin 2, C i ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd (fun _ : Fin 1 ↦ Q) (fun _ ↦ 0) n
        (lp.single 2 1 5))) atTop (𝓝 (toWeakSpace ℝ E x_star))) := by
  intro E v₀ C hne hcl hconv f Q
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀]
    rw [lp.norm_single] <;> norm_num
  have hint : (interior (⋂ i : Fin 2, C i)).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball (0 : E) (1 / 2), fun y hy ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Set.mem_iInter]
    intro i
    fin_cases i
    · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
    · refine Metric.mem_closedBall.mpr ?_
      calc dist y v₀ = ‖y - v₀‖ := dist_eq_norm _ _
        _ ≤ ‖y‖ + ‖v₀‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
  have h1 := cyclicDR_weakConvergence (by norm_num : 0 < 2) C hne hcl hconv
    (by norm_num : 1 < 2) hint (lp.single 2 1 5)
  have hj_f : f '' Set.Icc 1 2 = Set.univ := by
    ext i
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_univ, iff_true]
    fin_cases i
    · exact ⟨2, ⟨by norm_num, by norm_num⟩, by decide⟩
    · exact ⟨1, ⟨by norm_num, by norm_num⟩, by decide⟩
  have hQ_sne : ∀ j : Fin 1, IsStronglyNonexpansive ((fun _ : Fin 1 ↦ Q) j) := fun _ ↦
    (compositeUnrestrictedDR_averaged_and_stronglyNonexpansive C hne hcl hconv f 2 2).2
  have h0_inter : (0 : E) ∈ ⋂ i : Fin 2, C i := by
    rw [Set.mem_iInter]
    intro i
    fin_cases i
    · exact Metric.mem_closedBall_self (by norm_num)
    · exact Metric.mem_closedBall.mpr (by rw [dist_zero_left, hv₀_norm]; norm_num)
  have hQ_fix : (⋂ j : Fin 1, Function.fixedPoints ((fun _ : Fin 1 ↦ Q) j)).Nonempty := by
    refine ⟨0, Set.mem_iInter.mpr fun _ ↦ ?_⟩
    rw [fixedPoints_compositeUnrestrictedDR_eq_iInter C hne hcl hconv (by norm_num) hj_f hint]
    exact h0_inter
  have hqp1 : IsQuasiPeriodic 1 (fun _ : ℕ ↦ (0 : Fin 1)) :=
    isQuasiPeriodic_of_periodic one_pos fun _ ↦ rfl
  have honto1 : Function.Surjective (fun _ : ℕ ↦ (0 : Fin 1)) :=
    fun i ↦ ⟨0, (Fin.fin_one_eq_zero i).symm⟩
  have hQ_mem : Q ∈ Set.range (fun _ : Fin 1 ↦ Q) := ⟨0, rfl⟩
  exact ⟨h1, thm3_part2 C hne hcl hconv hint (by norm_num) f hj_f (fun _ ↦ Q) hQ_sne hQ_fix
    hqp1 honto1 hQ_mem (lp.single 2 1 5)⟩

end NonVacuityWitnesses

end UnrestrictedDouglasRachford
