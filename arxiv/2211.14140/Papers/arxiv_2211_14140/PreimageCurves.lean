module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.SymbolicAPI

/-!
# Continuous Preimage-Curve Tracking for Piecewise Contractions (`arXiv:2211.14140v1`)

This module formalizes the continuous preimage-curve tracking theorem for injective piecewise
contractions without singular connections from Section 2 of José Pedro Gaivão, *Hausdorff dimension
of the exceptional set of interval piecewise affine contractions* (`arXiv:2211.14140v1`), proved
under standard Lean axioms strictly inside `namespace Papers.arxiv_2211_14140`.

For $k \ge 2$, an injective IFS $\Phi$, ordered breakpoints $a \in \Omega_k$ with no singular
connection, and a sufficiently large bound $M > 0$ whose branch images $\Phi_i(\pm M)$ avoid
$Q_a^{(m)}$, each cumulative preimage union $Q_{a + \delta}^{(r)} \cap [-M + 1, M - 1]$
($r \le m$) is parametrized for small $|\delta| < \varepsilon$ by finitely many continuous curves
$x_\alpha(\delta)$ that are pairwise distinct at $\delta = 0$.

## Main declarations

- `Papers.arxiv_2211_14140.exists_branch_curves_preimageUnion`

## Source correspondence

- Section 2 (`lem:entropy`): `exists_branch_curves_preimageUnion`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter
open scoped NNReal Topology

private lemma branch_breakpoint_notMem_preimageUnion {k m : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k)
    (hns : ¬ HasSingularConnection Φ a) (i : Fin k) (j : Fin (k - 1)) :
    Φ i (a j) ∉ preimageUnion Φ a m := by
  intro hmem
  rw [mem_preimageUnion_iff] at hmem
  obtain ⟨u, _, hu⟩ := hmem
  rw [mem_preimageLevel_iff] at hu
  have hex : ∃ r : ℕ, (piecewiseContraction Φ a)^[r] (Φ i (a j)) ∈ singularSet a := ⟨u, hu⟩
  classical
  let r := Nat.find hex
  obtain ⟨η, _, hword⟩ := exists_word_of_forall_notMem_singularSet hk Φ ha
    (y := Φ i (a j)) (r := r) fun t ht ↦ Nat.find_min hex ht
  rw [← wordMap_succ_cons] at hword
  exact hns (hasSingularConnection_iff.mpr ⟨r + 1, by omega, Fin.cons i η,
    (piecewiseContraction Φ a)^[r] (Φ i (a j)),
    ⟨a j, mem_singularSet_iff.mpr ⟨j, rfl⟩, hword.symm⟩, Nat.find_spec hex⟩)

private lemma preimageUnion_succ_eq_singularSet_union {k : ℕ} (Φ : Fin k → ℝ → ℝ)
    (a : Fin (k - 1) → ℝ) (r : ℕ) :
    preimageUnion Φ a (r + 1) =
      singularSet a ∪ (piecewiseContraction Φ a ⁻¹' preimageUnion Φ a r) := by
  ext x
  simp only [mem_preimageUnion_iff, Set.mem_union, Set.mem_preimage, mem_preimageLevel_iff]
  refine ⟨fun ⟨i, hi, hxi⟩ ↦ ?_, ?_⟩
  · cases i with
    | zero => exact Or.inl hxi
    | succ j =>
      rw [Function.iterate_succ_apply] at hxi
      exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, hxi⟩
  · rintro (hx0 | ⟨j, hj, hxj⟩)
    · exact ⟨0, Nat.zero_lt_succ r, hx0⟩
    · refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rwa [Function.iterate_succ_apply]

private lemma exists_continuous_local_inv_Icc {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hinj : Function.Injective φ) {u v : ℝ} (huv : u < v) :
    let A := min (φ u) (φ v)
    let B := max (φ u) (φ v)
    φ '' Set.Icc u v = Set.Icc A B ∧
      ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ∀ y ∈ Set.Ioo A B, ψ y ∈ Set.Ioo u v ∧ φ (ψ y) = y := by
  intro A B
  have hmaps : MapsTo φ (Set.Icc u v) (Set.Icc A B) := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have hut : u < t :=
        lt_of_le_of_ne ht.1 fun h ↦ by cases h; exact (min_le_left _ _).not_gt hlt
      have htv :=
        lt_of_le_of_ne ht.2 fun h ↦ by cases h; exact (min_le_right _ _).not_gt hlt
      rcases le_total (φ u) (φ v) with huvφ | hvuφ
      · have hAu : A = φ u := min_eq_left huvφ
        obtain ⟨s, hs, hφs⟩ :=
          intermediate_value_Icc htv.le hcont.continuousOn ⟨by linarith, huvφ⟩
        have := hinj hφs
        linarith [hs.1]
      · have hAv : A = φ v := min_eq_right hvuφ
        obtain ⟨s, hs, hφs⟩ :=
          intermediate_value_Icc' hut.le hcont.continuousOn ⟨by linarith, hvuφ⟩
        have := hinj hφs
        linarith [hs.2]
    · by_contra! hgt
      have hut : u < t :=
        lt_of_le_of_ne ht.1 fun h ↦ by cases h; exact (le_max_left _ _).not_gt hgt
      have htv :=
        lt_of_le_of_ne ht.2 fun h ↦ by cases h; exact (le_max_right _ _).not_gt hgt
      rcases le_total (φ u) (φ v) with huvφ | hvuφ
      · have hBv : B = φ v := max_eq_right huvφ
        obtain ⟨s, hs, hφs⟩ :=
          intermediate_value_Icc hut.le hcont.continuousOn ⟨huvφ, by linarith⟩
        have := hinj hφs
        linarith [hs.2]
      · have hBu : B = φ u := max_eq_left hvuφ
        obtain ⟨s, hs, hφs⟩ :=
          intermediate_value_Icc' htv.le hcont.continuousOn ⟨hvuφ, by linarith⟩
        have := hinj hφs
        linarith [hs.1]
  have himg : φ '' Set.Icc u v = Set.Icc A B := by
    apply Set.Subset.antisymm (Set.image_subset_iff.mpr hmaps)
    intro y hy
    rcases le_total (φ u) (φ v) with huvφ | hvuφ
    · exact intermediate_value_Icc huv.le hcont.continuousOn
        ⟨(min_eq_left huvφ) ▸ hy.1, (max_eq_right huvφ) ▸ hy.2⟩
    · exact intermediate_value_Icc' huv.le hcont.continuousOn
        ⟨(min_eq_right hvuφ) ▸ hy.1, (max_eq_left hvuφ) ▸ hy.2⟩
  have hbij : Set.BijOn φ (Set.Icc u v) (Set.Icc A B) := ⟨hmaps, hinj.injOn, himg.superset⟩
  have : CompactSpace (Set.Icc u v) := isCompact_iff_compactSpace.mp isCompact_Icc
  let he : Set.Icc u v ≃ₜ Set.Icc A B := Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv φ)
    ((hcont.comp continuous_subtype_val).subtype_mk _)
  let clamp : ℝ → Set.Icc A B := fun y ↦
    ⟨max A (min B y), le_max_left A _, max_le min_le_max (min_le_left B y)⟩
  refine ⟨himg, fun y ↦ (he.symm (clamp y) : ℝ),
    continuous_subtype_val.comp (he.symm.continuous.comp (by fun_prop)), fun y hy ↦ ?_⟩
  have hclamp_y : clamp y = ⟨y, hy.1.le, hy.2.le⟩ := by
    ext
    dsimp [clamp]
    rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
  have hφ_ψ : φ (he.symm (clamp y) : ℝ) = y := by
    have h1 := congr_arg Subtype.val (he.apply_symm_apply (clamp y))
    change φ (he.symm (clamp y) : ℝ) = (clamp y : ℝ) at h1
    rw [hclamp_y] at h1
    rw [hclamp_y]
    exact h1
  have hmem_Icc := (he.symm (clamp y)).2
  have hne_u : (he.symm (clamp y) : ℝ) ≠ u := fun hu_eq ↦ by
    have hφu : φ u = y := hu_eq ▸ hφ_ψ
    rcases le_total (φ u) (φ v) with huvφ | hvuφ
    · exact ne_of_lt hy.1 ((min_eq_left huvφ).trans hφu)
    · exact ne_of_gt hy.2 ((max_eq_left hvuφ).trans hφu)
  have hne_v : (he.symm (clamp y) : ℝ) ≠ v := fun hv_eq ↦ by
    have hφv : φ v = y := hv_eq ▸ hφ_ψ
    rcases le_total (φ u) (φ v) with huvφ | hvuφ
    · exact ne_of_gt hy.2 ((max_eq_right huvφ).trans hφv)
    · exact ne_of_lt hy.1 ((min_eq_right hvuφ).trans hφv)
  exact ⟨⟨lt_of_le_of_ne hmem_Icc.1 hne_u.symm, lt_of_le_of_ne hmem_Icc.2 hne_v⟩, hφ_ψ⟩

private lemma mem_openPiece_shiftBreakpoints_of_bounds {k : ℕ} (hk : 2 ≤ k)
    (a : Fin (k - 1) → ℝ) (i : Fin k) (δ y : ℝ)
    (hlo : (if i.1 = 0 then True else a ⟨i.1 - 1, by omega⟩ + |δ| < y))
    (hhi : (if hk1 : i.1 < k - 1 then y < a ⟨i.1, hk1⟩ - |δ| else True)) :
    y ∈ openPiece (shiftBreakpoints a δ) i := by
  have habs1 : -|δ| ≤ δ := neg_abs_le δ
  have habs2 : δ ≤ |δ| := le_abs_self δ
  rw [openPiece_def, dite_eq_left hk]
  split_ifs with h0 hk1
  · rw [Set.mem_Iio, shiftBreakpoints_apply]
    have hlt_k1 : i.1 < k - 1 := by omega
    rw [dite_eq_left hlt_k1] at hhi
    rw [show (⟨0, by omega⟩ : Fin (k - 1)) = ⟨i.1, hlt_k1⟩ from Fin.ext h0.symm]
    linarith
  · rw [ite_eq_right h0] at hlo
    rw [dite_eq_left hk1] at hhi
    simp only [Set.mem_Ioo, shiftBreakpoints_apply]
    exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right h0] at hlo
    simp only [Set.mem_Ioi, shiftBreakpoints_apply]
    rw [show (⟨k - 2, by omega⟩ : Fin (k - 1)) = ⟨i.1 - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)]
    linarith

/-- Given $k \ge 2$, an injective IFS $\Phi$, ordered breakpoints $a \in \Omega_k$ without
singular connections, a bound $M > \max(2 r_\Phi + 3, \max_j |a_j| + 2)$ whose branch images
$\Phi_i(\pm M)$ avoid $Q_a^{(m)}$, and any $r \le m$, there exist $\varepsilon \in (0, 1)$ and
finitely many continuous curves $x_\alpha : \mathbb{R} \to \mathbb{R}$ ($\alpha \in \Lambda$) with
pairwise distinct values at $\delta = 0$ that parametrize $Q_{a + \delta}^{(r)}$ inside
$[-M + 1, M - 1]$ for all $|\delta| < \varepsilon$. -/
theorem exists_branch_curves_preimageUnion {k m : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) (hns : ¬ HasSingularConnection Φ a)
    {M : ℝ} (hMr : 2 * ifsRadius Φ + 3 < M) (hMa : ∀ j : Fin (k - 1), |a j| + 2 < M)
    (hMM : ∀ i : Fin k, Φ i (-M) ∉ preimageUnion Φ a m ∧ Φ i M ∉ preimageUnion Φ a m) :
    ∀ r ≤ m, ∃ (ε : ℝ) (_ : 0 < ε) (_ : ε < 1) (Λ : Type) (_ : Fintype Λ)
      (x : Λ → ℝ → ℝ),
      (∀ α : Λ, Continuous (x α)) ∧ Function.Injective (fun α : Λ ↦ x α 0) ∧
      ∀ δ : ℝ, |δ| < ε → preimageUnion Φ (shiftBreakpoints a δ) r ∩ Set.Icc (-M + 1) (M - 1) ⊆
          Set.range (fun α : Λ ↦ x α δ) ∧
        Set.range (fun α : Λ ↦ x α δ) ⊆ preimageUnion Φ (shiftBreakpoints a δ) r := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1 / 2, by norm_num, by norm_num, Empty, inferInstance, Empty.elim,
      fun α ↦ Empty.elim α, fun α ↦ Empty.elim α, fun δ _ ↦ ?_⟩
    simp only [preimageUnion_zero, Set.empty_inter]
    exact ⟨Set.empty_subset _, fun _ h ↦ by rcases h with ⟨⟨⟩, _⟩⟩
  | succ r ih =>
    intro hrm
    obtain ⟨ε_r, hε_r_pos, hε_r_lt1, Λ_r, hFin_r, x_r, hx_cont, hx_inj, hx_cov⟩ := ih (by omega)
    let : Fintype Λ_r := hFin_r
    let lo : Fin k → ℝ := fun i ↦ if i.1 = 0 then -M else a ⟨i.1 - 1, by omega⟩
    let hi : Fin k → ℝ := fun i ↦ if hik : i.1 < k - 1 then a ⟨i.1, hik⟩ else M
    have hlo_lt_hi : ∀ i : Fin k, lo i < hi i := fun i ↦ by
      dsimp [lo, hi]
      split_ifs with h0 hk1 hk1'
      · have hMa0 := hMa ⟨0, by omega⟩
        have h0' := abs_lt.mp (by linarith : |a ⟨0, by omega⟩| < M)
        rw [show (⟨i.1, hk1⟩ : Fin (k - 1)) = ⟨0, by omega⟩ from Fin.ext h0]
        linarith [h0'.1]
      · omega
      · exact (mem_omegaSimplex_iff.mp ha)
          (show (⟨i.1 - 1, by omega⟩ : Fin (k - 1)) < ⟨i.1, hk1'⟩ from
            show i.1 - 1 < i.1 by omega)
      · have hMaL := hMa ⟨i.1 - 1, by omega⟩
        have hlast := abs_lt.mp (by linarith : |a ⟨i.1 - 1, by omega⟩| < M)
        linarith [hlast.2]
    have hlo_not_mem : ∀ i : Fin k, Φ i (lo i) ∉ preimageUnion Φ a m := fun i ↦ by
      dsimp [lo]
      split_ifs
      · exact (hMM i).1
      · exact branch_breakpoint_notMem_preimageUnion hk ha hns i _
    have hhi_not_mem : ∀ i : Fin k, Φ i (hi i) ∉ preimageUnion Φ a m := fun i ↦ by
      dsimp [hi]
      split_ifs
      · exact branch_breakpoint_notMem_preimageUnion hk ha hns i _
      · exact (hMM i).2
    have hx_at_zero : ∀ α : Λ_r, x_r α 0 ∈ preimageUnion Φ a r := fun α ↦ by
      have h := (hx_cov 0 (by simpa using hε_r_pos)).2 ⟨α, rfl⟩
      rwa [shiftBreakpoints_zero] at h
    let A_b : Fin k → ℝ := fun i ↦ min (Φ i (lo i)) (Φ i (hi i))
    let B_b : Fin k → ℝ := fun i ↦ max (Φ i (lo i)) (Φ i (hi i))
    have hinv_data : ∀ i : Fin k, Φ i '' Set.Icc (lo i) (hi i) = Set.Icc (A_b i) (B_b i) ∧
        ∃ ψ : ℝ → ℝ, Continuous ψ ∧
          ∀ y ∈ Set.Ioo (A_b i) (B_b i), ψ y ∈ Set.Ioo (lo i) (hi i) ∧ Φ i (ψ y) = y :=
      fun i ↦ exists_continuous_local_inv_Icc (hΦ.isHyperbolicIFS.continuous i)
        (hΦ.injective i) (hlo_lt_hi i)
    let ψ_b : Fin k → ℝ → ℝ := fun i ↦ (hinv_data i).2.choose
    have hψ_cont : ∀ i : Fin k, Continuous (ψ_b i) := fun i ↦ (hinv_data i).2.choose_spec.1
    have hψ_spec : ∀ (i : Fin k) {y : ℝ}, y ∈ Set.Ioo (A_b i) (B_b i) →
        ψ_b i y ∈ Set.Ioo (lo i) (hi i) ∧ Φ i (ψ_b i y) = y :=
      fun i _ hy ↦ (hinv_data i).2.choose_spec.2 _ hy
    have hpair_step : ∀ (α : Λ_r) (i : Fin k), ∃ ε_pair : ℝ, 0 < ε_pair ∧ ε_pair < ε_r ∧
          (∀ δ : ℝ, |δ| < ε_pair → (x_r α 0 ∈ Set.Ioo (A_b i) (B_b i) →
              ψ_b i (x_r α δ) ∈ openPiece (shiftBreakpoints a δ) i ∧
              Φ i (ψ_b i (x_r α δ)) = x_r α δ ∧
              ∀ z ∈ closure (openPiece (shiftBreakpoints a δ) i) ∩ Set.Icc (-M + 1) (M - 1),
                Φ i z = x_r α δ → z = ψ_b i (x_r α δ)) ∧
            (x_r α 0 ∉ Set.Ioo (A_b i) (B_b i) →
              ∀ z ∈ closure (openPiece (shiftBreakpoints a δ) i) ∩ Set.Icc (-M + 1) (M - 1),
                Φ i z ≠ x_r α δ)) := fun α i ↦ by
      have hnear_Icc : ∀ (δ z : ℝ),
          z ∈ closure (openPiece (shiftBreakpoints a δ) i) ∩ Set.Icc (-M + 1) (M - 1) →
          ∃ z₀ ∈ Set.Icc (lo i) (hi i), |z - z₀| ≤ |δ| := fun δ z ⟨hz_cl, hz_M⟩ ↦ by
        have hlo_le : lo i - |δ| ≤ z := by
          rw [openPiece_def, dite_eq_left hk] at hz_cl
          split_ifs at hz_cl with h0 hk1
          · dsimp [lo]
            rw [ite_eq_left h0]
            linarith [hz_M.1, abs_nonneg δ]
          · dsimp [lo]
            rw [ite_eq_right h0]
            have hcc := closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc hz_cl
            have hsh := hcc.1
            rw [shiftBreakpoints_apply] at hsh
            linarith [neg_abs_le δ]
          · dsimp [lo]
            rw [ite_eq_right h0]
            rw [closure_Ioi, Set.mem_Ici, shiftBreakpoints_apply] at hz_cl
            rw [show (⟨k - 2, by omega⟩ : Fin (k - 1)) = ⟨i.1 - 1, by omega⟩ from
              Fin.ext (by dsimp; omega)] at hz_cl
            linarith [neg_abs_le δ]
        have hhi_ge : z ≤ hi i + |δ| := by
          rw [openPiece_def, dite_eq_left hk] at hz_cl
          split_ifs at hz_cl with h0 hk1
          · dsimp [hi]
            have hlt_k1 : i.1 < k - 1 := by omega
            split_ifs
            rw [closure_Iio, Set.mem_Iic, shiftBreakpoints_apply] at hz_cl
            rw [show (⟨0, by omega⟩ : Fin (k - 1)) = ⟨i.1, hlt_k1⟩ from
              Fin.ext h0.symm] at hz_cl
            linarith [le_abs_self δ]
          · dsimp [hi]
            split_ifs
            have hcc := closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc hz_cl
            have hsh := hcc.2
            rw [shiftBreakpoints_apply] at hsh
            linarith [le_abs_self δ]
          · dsimp [hi]
            split_ifs
            linarith [hz_M.2, abs_nonneg δ]
        by_cases hlt_lo : z < lo i
        · exact ⟨lo i, Set.left_mem_Icc.mpr (hlo_lt_hi i).le,
            by rw [abs_of_neg (sub_neg.mpr hlt_lo)]; linarith⟩
        · by_cases hgt_hi : hi i < z
          · exact ⟨hi i, Set.right_mem_Icc.mpr (hlo_lt_hi i).le,
              by rw [abs_of_pos (sub_pos.mpr hgt_hi)]; linarith⟩
          · exact ⟨z, ⟨not_lt.mp hlt_lo, not_lt.mp hgt_hi⟩, by simp⟩
      by_cases hx_in : x_r α 0 ∈ Set.Ioo (A_b i) (B_b i)
      · obtain ⟨hy0_Ioo, _⟩ := hψ_spec i hx_in
        let η_y := min (ψ_b i (x_r α 0) - lo i) (hi i - ψ_b i (x_r α 0))
        have hη_y : 0 < η_y := lt_min (sub_pos.mpr hy0_Ioo.1) (sub_pos.mpr hy0_Ioo.2)
        have hcont_x := (hx_cont α).continuousAt (x := 0)
        have hcont_ψx := ((hψ_cont i).comp (hx_cont α)).continuousAt (x := 0)
        rw [Metric.continuousAt_iff] at hcont_x hcont_ψx
        obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := hcont_x (min (x_r α 0 - A_b i) (B_b i - x_r α 0))
          (lt_min (sub_pos.mpr hx_in.1) (sub_pos.mpr hx_in.2))
        obtain ⟨δ₂, hδ₂_pos, hδ₂_spec⟩ := hcont_ψx (η_y / 2) (by linarith)
        let ε_p := min (ε_r / 2) (min δ₁ (min δ₂ (η_y / 2)))
        refine ⟨ε_p, by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith),
          fun δ hδ ↦ ⟨fun _ ↦ ?_, fun hnot ↦ (hnot hx_in).elim⟩⟩
        have hδ_δ₁ : |δ| < δ₁ := lt_of_lt_of_le hδ ((min_le_right _ _).trans (min_le_left _ _))
        have hδ_δ₂ : |δ| < δ₂ :=
          lt_of_lt_of_le hδ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hδ_η : |δ| < η_y / 2 :=
          lt_of_lt_of_le hδ
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hxδ_dist := hδ₁_spec (by simpa [Real.dist_eq] using hδ_δ₁)
        rw [Real.dist_eq] at hxδ_dist
        have hxδ_Ioo : x_r α δ ∈ Set.Ioo (A_b i) (B_b i) := by
          have hb := abs_lt.mp hxδ_dist
          exact ⟨by linarith [hb.1, min_le_left (x_r α 0 - A_b i) (B_b i - x_r α 0)],
            by linarith [hb.2, min_le_right (x_r α 0 - A_b i) (B_b i - x_r α 0)]⟩
        obtain ⟨_, hφ_ψδ⟩ := hψ_spec i hxδ_Ioo
        have hψδ_dist := hδ₂_spec (by simpa [Real.dist_eq] using hδ_δ₂)
        rw [Real.dist_eq] at hψδ_dist
        dsimp only [Function.comp_apply] at hψδ_dist
        have hψδ_b := abs_lt.mp hψδ_dist
        have hψδ_open : ψ_b i (x_r α δ) ∈ openPiece (shiftBreakpoints a δ) i := by
          have hm1 : η_y ≤ ψ_b i (x_r α 0) - lo i := min_le_left _ _
          have hm2 : η_y ≤ hi i - ψ_b i (x_r α 0) := min_le_right _ _
          refine mem_openPiece_shiftBreakpoints_of_bounds hk a i δ (ψ_b i (x_r α δ)) ?_ ?_
          · split_ifs with h0
            dsimp [lo] at hm1
            rw [ite_eq_right h0] at hm1
            linarith [hψδ_b.1]
          · split_ifs with hk1
            dsimp [hi] at hm2
            rw [dite_eq_left hk1] at hm2
            linarith [hψδ_b.2]
        exact ⟨hψδ_open, hφ_ψδ, fun z _ hφz ↦ hΦ.injective i (hφz.trans hφ_ψδ.symm)⟩
      · have hx_not_Icc : x_r α 0 ∉ Set.Icc (A_b i) (B_b i) := fun hxIcc ↦ by
          have hx_r_m := preimageUnion_mono Φ a (by omega : r ≤ m) (hx_at_zero α)
          have hneA : x_r α 0 ≠ A_b i := by
            dsimp [A_b]
            rcases min_cases (Φ i (lo i)) (Φ i (hi i)) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; exact fun heq ↦ hlo_not_mem i (heq ▸ hx_r_m)
            · rw [h]; exact fun heq ↦ hhi_not_mem i (heq ▸ hx_r_m)
          have hneB : x_r α 0 ≠ B_b i := by
            dsimp [B_b]
            rcases max_cases (Φ i (lo i)) (Φ i (hi i)) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; exact fun heq ↦ hlo_not_mem i (heq ▸ hx_r_m)
            · rw [h]; exact fun heq ↦ hhi_not_mem i (heq ▸ hx_r_m)
          exact hx_in ⟨lt_of_le_of_ne hxIcc.1 hneA.symm, lt_of_le_of_ne hxIcc.2 hneB⟩
        have hsep : ∃ η : ℝ, 0 < η ∧ ∀ w ∈ Set.Icc (A_b i) (B_b i), η ≤ |x_r α 0 - w| := by
          have hAB : A_b i ≤ B_b i := min_le_max
          have hneA : x_r α 0 ≠ A_b i := fun h ↦ hx_not_Icc ⟨h.ge, h ▸ hAB⟩
          rcases lt_or_gt_of_ne hneA with hltA | hgtA
          · refine ⟨A_b i - x_r α 0, sub_pos.mpr hltA, fun w hw ↦ ?_⟩
            rw [abs_of_neg (sub_neg.mpr (lt_of_lt_of_le hltA hw.1)), neg_sub]
            linarith [hw.1]
          · have hgtB : B_b i < x_r α 0 := by
              by_contra! hleB
              exact hx_not_Icc ⟨hgtA.le, hleB⟩
            refine ⟨x_r α 0 - B_b i, sub_pos.mpr hgtB, fun w hw ↦ ?_⟩
            rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hw.2 hgtB))]
            linarith [hw.2]
        obtain ⟨η, hη_pos, hη_spec⟩ := hsep
        have hcont_x := (hx_cont α).continuousAt (x := 0)
        rw [Metric.continuousAt_iff] at hcont_x
        obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := hcont_x (η / 2) (by linarith)
        let ε_p := min (ε_r / 2) (min δ₁ (η / 2))
        refine ⟨ε_p, by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith),
          fun δ hδ ↦ ⟨fun h_in ↦ (hx_in h_in).elim, fun _ z hz hφz ↦ ?_⟩⟩
        have hδ_δ₁ : |δ| < δ₁ := lt_of_lt_of_le hδ ((min_le_right _ _).trans (min_le_left _ _))
        have hδ_η : |δ| < η / 2 := lt_of_lt_of_le hδ ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨z₀, hz₀_Icc, hzz₀⟩ := hnear_Icc δ z hz
        have hfar := hη_spec (Φ i z₀) ((hinv_data i).1 ▸ ⟨z₀, hz₀_Icc, rfl⟩)
        have hxδ_dist := hδ₁_spec (by simpa [Real.dist_eq] using hδ_δ₁)
        rw [Real.dist_eq] at hxδ_dist
        have hd := dist_branch_le_ifsLambda_mul hΦ.isHyperbolicIFS i z z₀
        rw [Real.dist_eq, Real.dist_eq, hφz] at hd
        have hlam_le : ifsLambda Φ * |z - z₀| ≤ |δ| := by
          nlinarith [(ifsLambda_lt_one hΦ.isHyperbolicIFS).le, ifsLambda_nonneg Φ,
            abs_nonneg (z - z₀)]
        have htri : |x_r α 0 - Φ i z₀| ≤ |x_r α 0 - x_r α δ| + |x_r α δ - Φ i z₀| := by
          simpa using abs_add_le (x_r α 0 - x_r α δ) (x_r α δ - Φ i z₀)
        rw [abs_sub_comm (x_r α 0) (x_r α δ)] at htri
        linarith
    choose ε_pair hε_pair_pos hε_pair_lt hε_pair_spec using hpair_step
    let ε_succ : ℝ := if hne : (Finset.univ : Finset (Λ_r × Fin k)).Nonempty then
      (Finset.univ : Finset (Λ_r × Fin k)).inf' hne fun p ↦ ε_pair p.1 p.2 else ε_r / 2
    have hε_succ_pos : 0 < ε_succ := by
      dsimp [ε_succ]
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hε_pair_pos p.1 p.2
      · linarith
    have hε_succ_lt_r : ε_succ < ε_r := by
      dsimp [ε_succ]
      split_ifs with hne
      · obtain ⟨p, hp⟩ := hne
        exact lt_of_le_of_lt (Finset.inf'_le _ hp) (hε_pair_lt p.1 p.2)
      · linarith
    have hε_succ_le_pair : ∀ (α : Λ_r) (i : Fin k), ε_succ ≤ ε_pair α i := fun α i ↦ by
      have hne : (Finset.univ : Finset (Λ_r × Fin k)).Nonempty := ⟨(α, i), Finset.mem_univ _⟩
      dsimp [ε_succ]
      rw [dite_eq_left hne]
      exact Finset.inf'_le _ (Finset.mem_univ (α, i))
    let Λ_succ := Fin (k - 1) ⊕ {p : Λ_r × Fin k // x_r p.1 0 ∈ Set.Ioo (A_b p.2) (B_b p.2)}
    let x_succ : Λ_succ → ℝ → ℝ := fun β δ ↦ match β with
      | Sum.inl j => a j + δ
      | Sum.inr p => ψ_b p.1.2 (x_r p.1.1 δ)
    have hψ_zero_open : ∀ p : {p : Λ_r × Fin k // x_r p.1 0 ∈ Set.Ioo (A_b p.2) (B_b p.2)},
        ψ_b p.1.2 (x_r p.1.1 0) ∈ openPiece a p.1.2 := fun p ↦ by
      have h0 := ((hε_pair_spec p.1.1 p.1.2 0 (by simpa using hε_pair_pos p.1.1 p.1.2)).1 p.2).1
      rwa [shiftBreakpoints_zero] at h0
    have hns_branch : ∀ (j : Fin (k - 1)) (i : Fin k), a j ∉ openPiece a i := fun j i hm ↦ by
      have hu : a j ∈ ⋃ l : Fin k, openPiece a l := Set.mem_iUnion.mpr ⟨i, hm⟩
      rw [iUnion_openPiece_eq_compl_singularSet hk ha] at hu
      exact hu (mem_singularSet_iff.mpr ⟨j, rfl⟩)
    refine ⟨ε_succ, hε_succ_pos, lt_trans hε_succ_lt_r hε_r_lt1, Λ_succ, inferInstance, x_succ,
      ?_, ?_, ?_⟩
    · intro β
      cases β with
      | inl j => dsimp [x_succ]; fun_prop
      | inr p => dsimp [x_succ]; exact (hψ_cont p.1.2).comp (hx_cont p.1.1)
    · intro β₁ β₂ heq0
      cases β₁ with
      | inl j₁ => cases β₂ with
        | inl j₂ =>
          dsimp [x_succ] at heq0
          rw [add_zero, add_zero] at heq0
          exact congr_arg Sum.inl ((mem_omegaSimplex_iff.mp ha).injective heq0)
        | inr p₂ =>
          dsimp [x_succ] at heq0
          rw [add_zero] at heq0
          have hm := hψ_zero_open p₂
          rw [← heq0] at hm
          exact (hns_branch j₁ p₂.1.2 hm).elim
      | inr p₁ => cases β₂ with
        | inl j₂ =>
          dsimp [x_succ] at heq0
          rw [add_zero] at heq0
          have hm := hψ_zero_open p₁
          rw [heq0] at hm
          exact (hns_branch j₂ p₁.1.2 hm).elim
        | inr p₂ =>
          dsimp [x_succ] at heq0
          have hm₁ := hψ_zero_open p₁
          have hm₂ := hψ_zero_open p₂
          rw [heq0] at hm₁
          have hi_eq : p₁.1.2 = p₂.1.2 := by
            by_contra! hne_i
            exact Set.disjoint_left.mp (pairwise_disjoint_openPiece hk ha hne_i) hm₁ hm₂
          have hφ₁ := (hψ_spec p₁.1.2 p₁.2).2
          have hφ₂ := (hψ_spec p₂.1.2 p₂.2).2
          rw [heq0, hi_eq] at hφ₁
          rw [show p₁ = p₂ from Subtype.ext (Prod.ext (hx_inj (hφ₁.symm.trans hφ₂)) hi_eq)]
    · intro δ hδ
      have hδ_r : |δ| < ε_r := lt_trans hδ hε_succ_lt_r
      refine ⟨?_, ?_⟩
      · rintro z ⟨hz_u, hz_M⟩
        rw [preimageUnion_succ_eq_singularSet_union] at hz_u
        rcases hz_u with hz_sing | hz_pre
        · obtain ⟨j, rfl⟩ := mem_singularSet_iff.mp hz_sing
          exact ⟨Sum.inl j, (shiftBreakpoints_apply a δ j).symm⟩
        · have hfz_M : piecewiseContraction Φ (shiftBreakpoints a δ) z ∈
              Set.Icc (-M + 1) (M - 1) := by
            obtain ⟨i, hi⟩ := exists_branch_eq_piecewiseContraction (by omega) Φ
              (shiftBreakpoints a δ) z
            rw [hi, Set.mem_Icc]
            have hb := branch_abs_le_ifsRadius hΦ.isHyperbolicIFS i z
            have hz_abs : |z| ≤ M - 1 :=
              abs_le.mpr ⟨by linarith [hz_M.1], by linarith [hz_M.2]⟩
            have hr_nn := ifsRadius_nonneg hΦ.isHyperbolicIFS
            have hlam0 := ifsLambda_nonneg Φ
            have hlam1 := ifsLambda_lt_one hΦ.isHyperbolicIFS
            have habs : |Φ i z| ≤ M - 1 := by nlinarith
            have hpair := abs_le.mp habs
            exact ⟨by linarith [hpair.1], by linarith [hpair.2]⟩
          obtain ⟨α, hα⟩ := (hx_cov δ hδ_r).1 ⟨hz_pre, hfz_M⟩
          have ha_sh := (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ)).mpr ha
          have hpiece : ∃ i : Fin k, z ∈ closure (openPiece (shiftBreakpoints a δ) i) ∧
              piecewiseContraction Φ (shiftBreakpoints a δ) z = Φ i z := by
            by_cases hlt0 : z < shiftBreakpoints a δ ⟨0, by omega⟩
            · refine ⟨⟨0, by omega⟩, subset_closure (by rwa [openPiece_first hk]),
                piecewiseContraction_of_lt_first hk Φ ha_sh hlt0⟩
            · by_cases hge_last : shiftBreakpoints a δ ⟨k - 2, by omega⟩ ≤ z
              · refine ⟨⟨k - 1, by omega⟩, by rwa [openPiece_last hk, closure_Ioi],
                  piecewiseContraction_of_last_le hk Φ ha_sh hge_last⟩
              · push Not at hlt0 hge_last
                classical
                have hex : ∃ j : ℕ, ∃ hj : j < k - 1, z < shiftBreakpoints a δ ⟨j, hj⟩ :=
                  ⟨k - 2, by omega, hge_last⟩
                let j := Nat.find hex
                obtain ⟨hj_lt, hj_z⟩ := Nat.find_spec hex
                have hj_pos : 1 ≤ j := by
                  by_contra! hj0
                  rw [show (⟨j, hj_lt⟩ : Fin (k - 1)) = ⟨0, by omega⟩ from
                    Fin.ext (show j = 0 by omega)] at hj_z
                  exact hlt0.not_gt hj_z
                have hprev : shiftBreakpoints a δ ⟨j - 1, by omega⟩ ≤ z := by
                  by_contra! hlt_prev
                  exact Nat.find_min hex (by omega) ⟨by omega, hlt_prev⟩
                refine ⟨⟨j, by omega⟩, ?_,
                  piecewiseContraction_of_mem_Ico hk Φ ha_sh j hj_pos hj_lt ⟨hprev, hj_z⟩⟩
                rw [openPiece_mid hk _ hj_pos hj_lt, closure_Ioo (ne_of_lt
                  ((mem_omegaSimplex_iff.mp ha_sh)
                    (show (⟨j - 1, by omega⟩ : Fin (k - 1)) < ⟨j, hj_lt⟩ from
                      show j - 1 < j by omega)))]
                exact ⟨hprev, hj_z.le⟩
          obtain ⟨i, hz_cl_i, hfi⟩ := hpiece
          have hφiz : Φ i z = x_r α δ := hfi.symm.trans hα.symm
          have hδ_p : |δ| < ε_pair α i := lt_of_lt_of_le hδ (hε_succ_le_pair α i)
          have hx_in : x_r α 0 ∈ Set.Ioo (A_b i) (B_b i) := by
            by_contra hnot
            exact (hε_pair_spec α i δ hδ_p).2 hnot z ⟨hz_cl_i, hz_M⟩ hφiz
          have hz_eq := ((hε_pair_spec α i δ hδ_p).1 hx_in).2.2 z ⟨hz_cl_i, hz_M⟩ hφiz
          exact ⟨Sum.inr ⟨(α, i), hx_in⟩, hz_eq.symm⟩
      · rintro _ ⟨β, rfl⟩
        rw [preimageUnion_succ_eq_singularSet_union]
        cases β with
        | inl j => exact Or.inl (mem_singularSet_iff.mpr ⟨j, shiftBreakpoints_apply a δ j⟩)
        | inr p =>
          have hδ_p : |δ| < ε_pair p.1.1 p.1.2 := lt_of_lt_of_le hδ (hε_succ_le_pair p.1.1 p.1.2)
          obtain ⟨hopen_p, hφ_p, _⟩ := (hε_pair_spec p.1.1 p.1.2 δ hδ_p).1 p.2
          have ha_sh := (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ)).mpr ha
          exact Or.inr (by
            rw [Set.mem_preimage, piecewiseContraction_eq_of_mem_openPiece hk Φ ha_sh hopen_p,
              hφ_p]
            exact (hx_cov δ hδ_r).2 ⟨p.1.1, rfl⟩)

end Papers.arxiv_2211_14140
