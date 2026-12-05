module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdeněk Průša, Nicki Holighaus, Peter
   Balazs, "Fast Matching Pursuit with Multi-Gabor Dictionaries", arXiv:2202.12380 (v1),
   https://arxiv.org/abs/2202.12380, DOI: https://doi.org/10.1145/3447958. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12380.Defs
public import Papers.arxiv_2202_12380.GaborDictionary

/-!
# Multi-Gabor Dictionaries, Common-Grid Cross-Kernels, and Fast Block Updates

This module formalizes finite multi-Gabor dictionaries, their block Gram matrices and overlap
operators, the common-grid twisted-convolution factorization of cross-Gram matrices, optimal
grid compatibility, truncated cross-Gram equivalence, and the fast approximate CDMP block
residual update.

## Main declarations

- `GaborSubdict`, `MultiGaborIdx`, `multiGaborDict`, `multiGaborDict_isNormalized`: multi-Gabor
  dictionary concatenating `W` normalized discrete Gabor sub-dictionaries.
- `crossGram`, `multiGabor_gram_block`, `crossGram_eq_overlapOperator_apply`, `crossGram_self`:
  cross-Gram blocks `G_{w, v} = D_w^* D_v` linked to `Matrix.gram` and `TauCeti.overlapOperator`.
- `crossKernel`, `crossModKernel`, `commonTimeStep`, `commonFreqBins`: common-grid cross-kernel
  `h_{w, v} = D_{(g_w, a_c, M_c)}^* g_v` on the grid `(gcd(a_w, a_v), lcm(M_w, M_v))`.
- `crossGram_eq_twisted_crossKernel`, `crossGram_eq_crossModKernel`: twisted-convolution
  factorization of any cross-Gram matrix via subsampled common-grid cross-kernels and
  time-index-independent modulated cross-kernels.
- `crossGram_eq_twisted_crossKernel_of_eq_grid`: direct twisted-convolution specialization when
  `a_w = a_v` and `M_w = M_v`.
- `IsGridCompatible`, `IsGridCompatible.commonTimeStep_eq`, `IsGridCompatible.commonFreqBins_eq`,
  `crossGram_eq_twisted_crossKernel_of_compatible`: optimal pairwise grid compatibility
  (`a_c = min(a_w, a_v)`, `M_c = max(M_w, M_v)`) and Algorithm 3 subsampling strides.
- `hardThresholdGram_multiGabor_eq_twisted_truncated_crossKernel`,
  `hardThresholdGram_multiGabor_eq_truncated_crossModKernel`, `multiGaborFastBlockUpdate`,
  `multiGaborFastBlockUpdate_eq_hardThresholdGram_update`, `multiGaborFastResidualUpdate`,
  `multiGaborFastResidualUpdate_eq_cdmpMatrixStep_coeffRes`: truncated cross-Gram equivalence and
  exactness of Algorithm 3 (`alg:resupdate`).
- `example_two_gabor_compatible`, `example_two_gabor_exists`: the two-dictionary compatible-grid
  example `(a_1, M_1) = (4 a_min, 8 a_min)` and `(a_2, M_2) = (a_min, 2 a_min)`.

## Source correspondence

Formalizes Section 2.1 (multi-Gabor dictionary concatenation and pairwise parameter compatibility),
Section 4.2 (`sec:multi`, block Gram matrix, common-grid cross-kernels, subsampling strides, and
the two-dictionary example of `fig:update`), and Algorithm 3 (`alg:resupdate`) of
`arXiv:2202.12380v1`.

## Formalization Notes

None in this module.
-/

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_12380

public section

section MultiGaborDictionary

/-- Normalized discrete Gabor sub-dictionary `D_{(g, a, M)}` on signals of length `L`
(`main.tex`, Section 2.1). -/
@[ext]
structure GaborSubdict (L : ℕ) where
  /-- Real window vector `g ∈ ℝ^L`. -/
  window : EuclideanSpace ℝ (Fin L)
  /-- Time step (hop size) `a`. -/
  timeStep : ℕ
  /-- Number of frequency bins `M`. -/
  freqBins : ℕ
  /-- Unit `2`-norm normalization `‖g‖ = 1`. -/
  window_norm : ‖window‖ = 1
  /-- Positivity of the time step `a > 0`. -/
  timeStep_pos : 0 < timeStep
  /-- Positivity of the number of frequency bins `M > 0`. -/
  freqBins_pos : 0 < freqBins
  /-- Divisibility `a ∣ L`. -/
  timeStep_dvd : timeStep ∣ L
  /-- Divisibility `M ∣ L`. -/
  freqBins_dvd : freqBins ∣ L

variable {L W : ℕ}

/-- Number of time shifts `N = L / a` of a Gabor sub-dictionary. -/
abbrev GaborSubdict.numShifts (s : GaborSubdict L) : ℕ := L / s.timeStep

theorem GaborSubdict.numShifts_pos (s : GaborSubdict L) (hL : 0 < L) : 0 < s.numShifts :=
  Nat.div_pos (Nat.le_of_dvd hL s.timeStep_dvd) s.timeStep_pos

/-- Time-frequency index type `Fin M × Fin N` of a Gabor sub-dictionary. -/
abbrev GaborSubdict.Idx (s : GaborSubdict L) : Type := Fin s.freqBins × Fin s.numShifts

/-- The Gabor sub-dictionary `D_{(g, a, M)}` indexed by `(m, n) : s.Idx`. -/
noncomputable def GaborSubdict.dict (hL : 0 < L) (s : GaborSubdict L) :
    s.Idx → EuclideanSpace ℂ (Fin L) :=
  gaborDict hL s.timeStep s.freqBins s.window

theorem GaborSubdict.dict_def (hL : 0 < L) (s : GaborSubdict L) :
    s.dict hL = gaborDict hL s.timeStep s.freqBins s.window := by rfl

@[simp]
theorem GaborSubdict.dict_apply (hL : 0 < L) (s : GaborSubdict L) (p : s.Idx) :
    s.dict hL p = gaborAtom hL s.timeStep s.freqBins s.window p.1 p.2 := by
  rw [GaborSubdict.dict_def, gaborDict_apply]

theorem GaborSubdict.dict_isNormalized (hL : 0 < L) (s : GaborSubdict L) :
    IsNormalizedDict (s.dict hL) := by
  rw [GaborSubdict.dict_def]
  exact gaborDict_isNormalized hL s.window_norm

/-- Index type `(w : Fin W) × (dicts w).Idx` of a multi-Gabor dictionary concatenating `W`
sub-dictionaries (`main.tex`, Section 2.1). -/
abbrev MultiGaborIdx (dicts : Fin W → GaborSubdict L) : Type := (w : Fin W) × (dicts w).Idx

/-- Multi-Gabor dictionary `[D_1 | D_2 | ... | D_W]` (`main.tex`, Section 2.1). -/
noncomputable def multiGaborDict (hL : 0 < L) (dicts : Fin W → GaborSubdict L) :
    MultiGaborIdx dicts → EuclideanSpace ℂ (Fin L) :=
  fun ⟨w, p⟩ ↦ (dicts w).dict hL p

@[simp]
theorem multiGaborDict_apply (hL : 0 < L) (dicts : Fin W → GaborSubdict L)
    (w : Fin W) (p : (dicts w).Idx) :
    multiGaborDict hL dicts ⟨w, p⟩ = (dicts w).dict hL p := by rfl

/-- Every atom of a multi-Gabor dictionary has unit `2`-norm. -/
theorem multiGaborDict_isNormalized (hL : 0 < L) (dicts : Fin W → GaborSubdict L) :
    IsNormalizedDict (multiGaborDict hL dicts) := by
  rw [isNormalizedDict_iff]
  rintro ⟨w, p⟩
  rw [multiGaborDict_apply]
  exact ((dicts w).dict_isNormalized hL).norm_eq_one p

/-- Cross-Gram matrix `G_{w, v} = D_w^* D_v` between two Gabor sub-dictionaries (`main.tex`,
Section 4.2). -/
noncomputable def crossGram (hL : 0 < L) (sw sv : GaborSubdict L) : Matrix sw.Idx sv.Idx ℂ :=
  Matrix.of fun p q ↦ ⟪sw.dict hL p, sv.dict hL q⟫_ℂ

theorem crossGram_def (hL : 0 < L) (sw sv : GaborSubdict L) :
    crossGram hL sw sv = Matrix.of (fun p q ↦ ⟪sw.dict hL p, sv.dict hL q⟫_ℂ) := by rfl

@[simp]
theorem crossGram_apply (hL : 0 < L) (sw sv : GaborSubdict L) (p : sw.Idx) (q : sv.Idx) :
    crossGram hL sw sv p q = ⟪sw.dict hL p, sv.dict hL q⟫_ℂ := by rfl

/-- Block structure of the multi-Gabor Gram matrix: the `(w, v)` block equals `G_{w, v}`
(`main.tex`, Section 4.2). -/
theorem multiGabor_gram_block (hL : 0 < L) (dicts : Fin W → GaborSubdict L)
    (w v : Fin W) (p : (dicts w).Idx) (q : (dicts v).Idx) :
    Matrix.gram ℂ (multiGaborDict hL dicts) ⟨w, p⟩ ⟨v, q⟩ =
      crossGram hL (dicts w) (dicts v) p q := by
  rw [Matrix.gram_apply, multiGaborDict_apply, multiGaborDict_apply, crossGram_apply]

/-- Action of the cross-Gram matrix `G_{w, v}` agrees with the canonical overlap operator
`TauCeti.overlapOperator ℂ (sw.dict hL) (sv.dict hL)`. -/
theorem crossGram_eq_overlapOperator_apply (hL : 0 < L) (sw sv : GaborSubdict L)
    (c : EuclideanSpace ℂ sv.Idx) (p : sw.Idx) :
    ∑ q, crossGram hL sw sv p q * c q =
      TauCeti.overlapOperator ℂ (sw.dict hL) (sv.dict hL) c p := by
  simp [TauCeti.overlapOperator_apply, crossGram_apply]

theorem crossGram_toEuclideanLin (hL : 0 < L) (sw sv : GaborSubdict L) :
    Matrix.toEuclideanLin (crossGram hL sw sv) =
      TauCeti.overlapOperator ℂ (sw.dict hL) (sv.dict hL) := by
  rw [TauCeti.overlapOperator_eq_toEuclideanLin, crossGram_def]

/-- Diagonal block identity `G_{w, w} = Matrix.gram ℂ (sw.dict hL)`. -/
theorem crossGram_self (hL : 0 < L) (sw : GaborSubdict L) :
    crossGram hL sw sw = Matrix.gram ℂ (sw.dict hL) := by
  ext p q
  rw [crossGram_apply, Matrix.gram_apply]

/-- Conjugate-transpose symmetry `G_{w, v}^* = G_{v, w}`. -/
theorem crossGram_conjTranspose (hL : 0 < L) (sw sv : GaborSubdict L) :
    (crossGram hL sw sv)ᴴ = crossGram hL sv sw := by
  ext q p
  rw [Matrix.conjTranspose_apply, crossGram_apply, crossGram_apply, Complex.star_def,
    inner_conj_symm]

end MultiGaborDictionary

section CommonGridCrossKernel

variable {L : ℕ}

/-- Common-grid cross-kernel `h_{w, v} = D_{(g_w, a_c, M_c)}^* g_v` (`main.tex`, Section 4.2). -/
noncomputable def crossKernel (hL : 0 < L) (ac Mc : ℕ)
    (gw gv : EuclideanSpace ℝ (Fin L)) (m : Fin Mc) (n : Fin (L / ac)) : ℂ :=
  ⟪gaborAtom hL ac Mc gw m n, ofRealVec gv⟫_ℂ

theorem crossKernel_def (hL : 0 < L) (ac Mc : ℕ)
    (gw gv : EuclideanSpace ℝ (Fin L)) (m : Fin Mc) (n : Fin (L / ac)) :
    crossKernel hL ac Mc gw gv m n = ⟪gaborAtom hL ac Mc gw m n, ofRealVec gv⟫_ℂ := by rfl

theorem crossKernel_self {a M : ℕ} (hL : 0 < L) (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a)) :
    crossKernel hL a M g g m n = gaborKernel hL a M g m n := by
  rw [crossKernel_def, gaborKernel_def]

theorem crossKernel_eq_sum {ac Mc : ℕ} (hL : 0 < L) (gw gv : EuclideanSpace ℝ (Fin L))
    (m : Fin Mc) (n : Fin (L / ac)) :
    crossKernel hL ac Mc gw gv m n =
      ∑ l : Fin L,
        (gw (circIdx hL ((l.val : ℤ) - (n.val : ℤ) * (ac : ℤ))) : ℂ) * (gv l : ℂ) *
          gaborPhase Mc (-((m.val : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * (ac : ℤ)))) := by
  rw [crossKernel_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [RCLike.inner_apply, gaborAtom_apply, ofRealVec_apply]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← gaborPhase_neg]
  ring

theorem crossKernel_eq_analysisMap {ac Mc : ℕ} (hL : 0 < L)
    (gw gv : EuclideanSpace ℝ (Fin L)) (m : Fin Mc) (n : Fin (L / ac)) :
    crossKernel hL ac Mc gw gv m n =
      TauCeti.analysisMap ℂ (gaborDict hL ac Mc gw) (ofRealVec gv) (m, n) := by
  simp [crossKernel_def, TauCeti.analysisMap_apply]

/-- Modulated common-grid cross-kernel
`h_{w, v}^{(k)}(m, n) = h_{w, v}(m, n) * exp(2πi k (a_c / M_c) n)` (`main.tex`, Section 4.2
and Algorithm 3). -/
noncomputable def crossModKernel (hL : 0 < L) (ac Mc : ℕ)
    (gw gv : EuclideanSpace ℝ (Fin L)) (k m : Fin Mc) (n : Fin (L / ac)) : ℂ :=
  crossKernel hL ac Mc gw gv m n * gaborModFactor ac Mc (k.val : ℤ) (n.val : ℤ)

theorem crossModKernel_def (hL : 0 < L) (ac Mc : ℕ)
    (gw gv : EuclideanSpace ℝ (Fin L)) (k m : Fin Mc) (n : Fin (L / ac)) :
    crossModKernel hL ac Mc gw gv k m n =
      crossKernel hL ac Mc gw gv m n * gaborModFactor ac Mc (k.val : ℤ) (n.val : ℤ) := by rfl

@[simp]
theorem crossModKernel_norm (hL : 0 < L) (ac Mc : ℕ)
    (gw gv : EuclideanSpace ℝ (Fin L)) (k m : Fin Mc) (n : Fin (L / ac)) :
    ‖crossModKernel hL ac Mc gw gv k m n‖ = ‖crossKernel hL ac Mc gw gv m n‖ := by
  rw [crossModKernel_def, norm_mul, gaborModFactor_norm, mul_one]

/-- Common time step `a_c = gcd(a_w, a_v)` (`main.tex`, Section 4.2). -/
def commonTimeStep (sw sv : GaborSubdict L) : ℕ := Nat.gcd sw.timeStep sv.timeStep

theorem commonTimeStep_def (sw sv : GaborSubdict L) :
    commonTimeStep sw sv = Nat.gcd sw.timeStep sv.timeStep := by rfl

/-- Common frequency bin count `M_c = lcm(M_w, M_v)` (`main.tex`, Section 4.2). -/
def commonFreqBins (sw sv : GaborSubdict L) : ℕ := Nat.lcm sw.freqBins sv.freqBins

theorem commonFreqBins_def (sw sv : GaborSubdict L) :
    commonFreqBins sw sv = Nat.lcm sw.freqBins sv.freqBins := by rfl

theorem commonTimeStep_pos (sw sv : GaborSubdict L) : 0 < commonTimeStep sw sv :=
  Nat.gcd_pos_of_pos_left sv.timeStep sw.timeStep_pos

theorem commonFreqBins_pos (sw sv : GaborSubdict L) : 0 < commonFreqBins sw sv :=
  Nat.lcm_pos sw.freqBins_pos sv.freqBins_pos

theorem commonTimeStep_dvd_left (sw sv : GaborSubdict L) : commonTimeStep sw sv ∣ sw.timeStep :=
  Nat.gcd_dvd_left sw.timeStep sv.timeStep

theorem commonTimeStep_dvd_right (sw sv : GaborSubdict L) : commonTimeStep sw sv ∣ sv.timeStep :=
  Nat.gcd_dvd_right sw.timeStep sv.timeStep

theorem commonTimeStep_dvd (sw sv : GaborSubdict L) : commonTimeStep sw sv ∣ L :=
  dvd_trans (commonTimeStep_dvd_left sw sv) sw.timeStep_dvd

theorem freqBins_dvd_common_left (sw sv : GaborSubdict L) : sw.freqBins ∣ commonFreqBins sw sv :=
  Nat.dvd_lcm_left sw.freqBins sv.freqBins

theorem freqBins_dvd_common_right (sw sv : GaborSubdict L) : sv.freqBins ∣ commonFreqBins sw sv :=
  Nat.dvd_lcm_right sw.freqBins sv.freqBins

theorem commonFreqBins_dvd (sw sv : GaborSubdict L) : commonFreqBins sw sv ∣ L :=
  Nat.lcm_dvd sw.freqBins_dvd sv.freqBins_dvd

theorem commonNumShifts_pos (hL : 0 < L) (sw sv : GaborSubdict L) :
    0 < L / commonTimeStep sw sv :=
  Nat.div_pos (Nat.le_of_dvd hL (commonTimeStep_dvd sw sv)) (commonTimeStep_pos sw sv)

private theorem gaborPhase_mul_cancel {μ M : ℕ} (hμ : μ ≠ 0) (x : ℤ) :
    gaborPhase (μ * M) ((μ : ℤ) * x) = gaborPhase M x := by
  rw [gaborPhase_def, gaborPhase_def]
  congr 1
  have hμc : (μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hμ
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((μ : ℂ) * (x : ℂ)) =
        (μ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) by ring,
    mul_div_mul_left _ _ hμc]

private theorem mul_div_lt_of_dvd {a b x : ℕ} (hb : 0 < b) (hab : a ∣ b) (hx : x < a) :
    x * (b / a) < b := by
  have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le x) hx
  calc x * (b / a) < a * (b / a) :=
        Nat.mul_lt_mul_of_pos_right hx (Nat.div_pos (Nat.le_of_dvd hb hab) ha)
    _ = b := Nat.mul_div_cancel' hab

private theorem mul_div_lt_div_of_dvd {a a' x : ℕ} (ha' : 0 < a') (ha'a : a' ∣ a)
    (haL : a ∣ L) (hx : x < L / a) :
    x * (a / a') < L / a' := by
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hx
  have hdiv_eq : (L / a) * (a / a') = L / a' := by
    apply Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt ha')
    rw [mul_assoc, Nat.div_mul_cancel ha'a, Nat.div_mul_cancel haL]
  rw [← hdiv_eq]
  exact Nat.mul_lt_mul_of_pos_right hx (Nat.div_pos (Nat.le_of_dvd ha ha'a) ha')

/-- Frequency index of an atom from `sv` embedded into the common frequency grid
`Fin (commonFreqBins sw sv)`. -/
def commonFreqIdxRight (sw sv : GaborSubdict L) (k : Fin sv.freqBins) :
    Fin (commonFreqBins sw sv) :=
  ⟨k.val * (commonFreqBins sw sv / sv.freqBins),
    mul_div_lt_of_dvd (commonFreqBins_pos sw sv) (freqBins_dvd_common_right sw sv) k.isLt⟩

@[simp]
theorem commonFreqIdxRight_val (sw sv : GaborSubdict L) (k : Fin sv.freqBins) :
    (commonFreqIdxRight sw sv k).val = k.val * (commonFreqBins sw sv / sv.freqBins) := by rfl

/-- Refining a Gabor atom onto a finer time-frequency grid `(a', M')` with `a' ∣ a` and `M ∣ M'`
preserves the atom vector identically. -/
theorem gaborAtom_refine {a M a' M' : ℕ} (hL : 0 < L) (hM : 0 < M)
    (ha'a : a' ∣ a) (hMM' : M ∣ M') (g : EuclideanSpace ℝ (Fin L))
    (m : Fin M) (n : Fin (L / a))
    (hm : m.val * (M' / M) < M') (hn : n.val * (a / a') < L / a') :
    gaborAtom hL a M g m n =
      gaborAtom hL a' M' g ⟨m.val * (M' / M), hm⟩ ⟨n.val * (a / a'), hn⟩ := by
  ext l
  rw [gaborAtom_apply, gaborAtom_apply]
  have hM'_pos : 0 < M' := lt_of_le_of_lt (Nat.zero_le _) hm
  have hμ_ne : M' / M ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hM'_pos hMM') hM)
  have ha_eq : ((n.val * (a / a') : ℕ) : ℤ) * (a' : ℤ) = (n.val : ℤ) * (a : ℤ) := by
    exact_mod_cast (show n.val * (a / a') * a' = n.val * a by
      rw [mul_assoc, Nat.div_mul_cancel ha'a])
  rw [ha_eq]
  congr 1
  rw [← gaborPhase_mul_cancel hμ_ne, Nat.div_mul_cancel hMM']
  congr 1; push_cast; ring

/-- Same-grid twisted-convolution identity for the inner product of Gabor atoms with distinct real
windows `gw` and `gv` on a shared grid `(a, M)`. -/
theorem inner_gaborAtom_eq_twisted_crossKernel {a M : ℕ} (hL : 0 < L) (ha : 0 < a) (hM : 0 < M)
    (haL : a ∣ L) (hML : M ∣ L) (gw gv : EuclideanSpace ℝ (Fin L))
    (m k : Fin M) (n j : Fin (L / a)) :
    ⟪gaborAtom hL a M gw m n, gaborAtom hL a M gv k j⟫_ℂ =
      crossKernel hL a M gw gv
        (circIdx hM ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL haL) ha) ((n.val : ℤ) - (j.val : ℤ))) *
        gaborModFactor a M (k.val : ℤ) ((n.val : ℤ) - (j.val : ℤ)) := by
  set hN : 0 < L / a := Nat.div_pos (Nat.le_of_dvd hL haL) ha
  set m' : Fin M := circIdx hM ((m.val : ℤ) - (k.val : ℤ))
  set n' : Fin (L / a) := circIdx hN ((n.val : ℤ) - (j.val : ℤ))
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  obtain ⟨qm, hqm⟩ := exists_circIdx_val_eq_add_mul hM ((m.val : ℤ) - (k.val : ℤ))
  obtain ⟨qn, hqn⟩ := exists_circIdx_div_mul_eq hL ha haL ((n.val : ℤ) - (j.val : ℤ))
  rw [PiLp.inner_apply, crossKernel_eq_sum, Finset.sum_mul,
    ← Equiv.sum_comp (circShiftPerm hL ((j.val : ℤ) * (a : ℤ))).symm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  set r : Fin L := (circShiftPerm hL ((j.val : ℤ) * (a : ℤ))).symm l
  have hr_eq : r = circIdx hL ((l.val : ℤ) + (j.val : ℤ) * (a : ℤ)) :=
    circShiftPerm_symm_apply hL ((j.val : ℤ) * (a : ℤ)) l
  have hr_sub_j : circIdx hL ((r.val : ℤ) - (j.val : ℤ) * (a : ℤ)) = l := by
    simpa [r, circShiftPerm_apply] using
      (circShiftPerm hL ((j.val : ℤ) * (a : ℤ))).apply_symm_apply l
  have hr_sub_n :
      circIdx hL ((r.val : ℤ) - (n.val : ℤ) * (a : ℤ)) =
        circIdx hL ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)) := by
    rw [hr_eq, circIdx_sub_circIdx,
      show (l.val : ℤ) - (n'.val : ℤ) * (a : ℤ) =
        ((l.val : ℤ) + (j.val : ℤ) * (a : ℤ) - (n.val : ℤ) * (a : ℤ)) - qn * (L : ℤ) by
        linear_combination -hqn,
      circIdx_sub_mul]
  obtain ⟨ql, hql⟩ := exists_circIdx_val_eq_add_mul hL ((l.val : ℤ) + (j.val : ℤ) * (a : ℤ))
  have hphase :
      gaborPhase M (-((m.val : ℤ) * ((r.val : ℤ) - (n.val : ℤ) * (a : ℤ)))) *
          gaborPhase M ((k.val : ℤ) * ((r.val : ℤ) - (j.val : ℤ) * (a : ℤ))) =
        gaborPhase M (-((m'.val : ℤ) * ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)))) *
          gaborModFactor a M (k.val : ℤ) ((n.val : ℤ) - (j.val : ℤ)) := by
    rw [gaborModFactor_def, ← gaborPhase_add, ← gaborPhase_add]
    set base : ℤ :=
      -((m.val : ℤ) - (k.val : ℤ)) * ((l.val : ℤ) - ((n.val : ℤ) - (j.val : ℤ)) * (a : ℤ)) +
        (k.val : ℤ) * (a : ℤ) * ((n.val : ℤ) - (j.val : ℤ))
    have hlhs :
        -((m.val : ℤ) * ((r.val : ℤ) - (n.val : ℤ) * (a : ℤ))) +
            (k.val : ℤ) * ((r.val : ℤ) - (j.val : ℤ) * (a : ℤ)) =
          base + (((k.val : ℤ) - (m.val : ℤ)) * ql) * (L : ℤ) := by
      have hr : (r.val : ℤ) = (l.val : ℤ) + (j.val : ℤ) * (a : ℤ) + ql * (L : ℤ) := by
        rw [hr_eq]; exact hql
      rw [hr]; simp only [base]; ring
    have hrhs :
        -((m'.val : ℤ) * ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ))) +
            (k.val : ℤ) * (a : ℤ) * ((n.val : ℤ) - (j.val : ℤ)) =
          (base + ((m.val : ℤ) - (k.val : ℤ)) * qn * (L : ℤ)) +
            (-(qm * ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)))) * (M : ℤ) := by
      have hm' : (m'.val : ℤ) = (m.val : ℤ) - (k.val : ℤ) + qm * (M : ℤ) := hqm
      have hn' : (n'.val : ℤ) * (a : ℤ) =
          ((n.val : ℤ) - (j.val : ℤ)) * (a : ℤ) + qn * (L : ℤ) := hqn
      simp only [base]
      linear_combination -((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ)) * hm' +
        ((m.val : ℤ) - (k.val : ℤ)) * hn'
    rw [hlhs, hrhs, gaborPhase_add_mul_of_dvd hM0 hML, gaborPhase_add_mul hM0,
      gaborPhase_add_mul_of_dvd hM0 hML]
  rw [RCLike.inner_apply, gaborAtom_apply, gaborAtom_apply, hr_sub_j, hr_sub_n]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← gaborPhase_neg]
  linear_combination (gw (circIdx hL ((l.val : ℤ) - (n'.val : ℤ) * (a : ℤ))) : ℂ) * (gv l : ℂ) *
    hphase

private theorem crossGram_eq_twisted_crossKernel_of_grid {ac Mc : ℕ} (hL : 0 < L)
    (hac : 0 < ac) (hMc : 0 < Mc) (hMcL : Mc ∣ L) (sw sv : GaborSubdict L)
    (haw : ac ∣ sw.timeStep) (hav : ac ∣ sv.timeStep)
    (hMw : sw.freqBins ∣ Mc) (hMv : sv.freqBins ∣ Mc)
    (m : Fin sw.freqBins) (n : Fin sw.numShifts)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) :
    crossGram hL sw sv (m, n) (k, j) =
      crossKernel hL ac Mc sw.window sv.window
        (circIdx hMc ((m.val : ℤ) * ((Mc / sw.freqBins : ℕ) : ℤ) -
          (k.val : ℤ) * ((Mc / sv.freqBins : ℕ) : ℤ)))
        (circIdx (Nat.div_pos (Nat.le_of_dvd hL (dvd_trans haw sw.timeStep_dvd)) hac)
          ((n.val : ℤ) * ((sw.timeStep / ac : ℕ) : ℤ) -
            (j.val : ℤ) * ((sv.timeStep / ac : ℕ) : ℤ))) *
      gaborModFactor ac Mc ((k.val : ℤ) * ((Mc / sv.freqBins : ℕ) : ℤ))
        ((n.val : ℤ) * ((sw.timeStep / ac : ℕ) : ℤ) -
          (j.val : ℤ) * ((sv.timeStep / ac : ℕ) : ℤ)) := by
  have hmw : m.val * (Mc / sw.freqBins) < Mc := mul_div_lt_of_dvd hMc hMw m.isLt
  have hnw : n.val * (sw.timeStep / ac) < L / ac :=
    mul_div_lt_div_of_dvd hac haw sw.timeStep_dvd n.isLt
  have hkv : k.val * (Mc / sv.freqBins) < Mc := mul_div_lt_of_dvd hMc hMv k.isLt
  have hjv : j.val * (sv.timeStep / ac) < L / ac :=
    mul_div_lt_div_of_dvd hac hav sv.timeStep_dvd j.isLt
  rw [crossGram_apply, GaborSubdict.dict_apply, GaborSubdict.dict_apply,
    gaborAtom_refine hL sw.freqBins_pos haw hMw sw.window m n hmw hnw,
    gaborAtom_refine hL sv.freqBins_pos hav hMv sv.window k j hkv hjv,
    inner_gaborAtom_eq_twisted_crossKernel hL hac hMc (dvd_trans haw sw.timeStep_dvd) hMcL]
  push_cast
  rfl

/-- **Main common-grid cross-Gram theorem (`sec:multi`, `main.tex`, Section 4.2)**:
for any two Gabor sub-dictionaries `sw, sv`, every entry of `G_{w, v}` factors as a subsampled
and modulated evaluation of the common-grid cross-kernel `h_{w, v}` on
`(a_c, M_c) = (gcd(a_w, a_v), lcm(M_w, M_v))`. -/
theorem crossGram_eq_twisted_crossKernel (hL : 0 < L) (sw sv : GaborSubdict L)
    (m : Fin sw.freqBins) (n : Fin sw.numShifts)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) :
    crossGram hL sw sv (m, n) (k, j) =
      crossKernel hL (commonTimeStep sw sv) (commonFreqBins sw sv) sw.window sv.window
        (circIdx (commonFreqBins_pos sw sv)
          ((m.val : ℤ) * ((commonFreqBins sw sv / sw.freqBins : ℕ) : ℤ) -
            (k.val : ℤ) * ((commonFreqBins sw sv / sv.freqBins : ℕ) : ℤ)))
        (circIdx (commonNumShifts_pos hL sw sv)
          ((n.val : ℤ) * ((sw.timeStep / commonTimeStep sw sv : ℕ) : ℤ) -
            (j.val : ℤ) * ((sv.timeStep / commonTimeStep sw sv : ℕ) : ℤ))) *
      gaborModFactor (commonTimeStep sw sv) (commonFreqBins sw sv)
        ((k.val : ℤ) * ((commonFreqBins sw sv / sv.freqBins : ℕ) : ℤ))
        ((n.val : ℤ) * ((sw.timeStep / commonTimeStep sw sv : ℕ) : ℤ) -
          (j.val : ℤ) * ((sv.timeStep / commonTimeStep sw sv : ℕ) : ℤ)) :=
  crossGram_eq_twisted_crossKernel_of_grid hL (commonTimeStep_pos sw sv) (commonFreqBins_pos sw sv)
    (commonFreqBins_dvd sw sv) sw sv (commonTimeStep_dvd_left sw sv)
    (commonTimeStep_dvd_right sw sv) (freqBins_dvd_common_left sw sv)
    (freqBins_dvd_common_right sw sv) m n k j

/-- Time-index-independent modulated cross-kernel form of the cross-Gram matrix (`main.tex`,
Section 4.2 and Algorithm 3). -/
theorem crossGram_eq_crossModKernel (hL : 0 < L) (sw sv : GaborSubdict L)
    (m : Fin sw.freqBins) (n : Fin sw.numShifts)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) :
    crossGram hL sw sv (m, n) (k, j) =
      crossModKernel hL (commonTimeStep sw sv) (commonFreqBins sw sv) sw.window sv.window
        (commonFreqIdxRight sw sv k)
        (circIdx (commonFreqBins_pos sw sv)
          ((m.val : ℤ) * ((commonFreqBins sw sv / sw.freqBins : ℕ) : ℤ) -
            (k.val : ℤ) * ((commonFreqBins sw sv / sv.freqBins : ℕ) : ℤ)))
        (circIdx (commonNumShifts_pos hL sw sv)
          ((n.val : ℤ) * ((sw.timeStep / commonTimeStep sw sv : ℕ) : ℤ) -
            (j.val : ℤ) * ((sv.timeStep / commonTimeStep sw sv : ℕ) : ℤ))) := by
  rw [crossGram_eq_twisted_crossKernel, crossModKernel_def]
  congr 1
  have hk : ((commonFreqIdxRight sw sv k).val : ℤ) =
      (k.val : ℤ) * ((commonFreqBins sw sv / sv.freqBins : ℕ) : ℤ) := by
    simp [commonFreqIdxRight_val]
  rw [hk]
  exact (gaborModFactor_mod_time hL (commonTimeStep_pos sw sv) (commonFreqBins_pos sw sv)
    (commonTimeStep_dvd sw sv) (commonFreqBins_dvd sw sv) _ _).symm

theorem crossGram_norm_eq_crossKernel_norm (hL : 0 < L) (sw sv : GaborSubdict L)
    (m : Fin sw.freqBins) (n : Fin sw.numShifts)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) :
    ‖crossGram hL sw sv (m, n) (k, j)‖ =
      ‖crossKernel hL (commonTimeStep sw sv) (commonFreqBins sw sv) sw.window sv.window
        (circIdx (commonFreqBins_pos sw sv)
          ((m.val : ℤ) * ((commonFreqBins sw sv / sw.freqBins : ℕ) : ℤ) -
            (k.val : ℤ) * ((commonFreqBins sw sv / sv.freqBins : ℕ) : ℤ)))
        (circIdx (commonNumShifts_pos hL sw sv)
          ((n.val : ℤ) * ((sw.timeStep / commonTimeStep sw sv : ℕ) : ℤ) -
            (j.val : ℤ) * ((sv.timeStep / commonTimeStep sw sv : ℕ) : ℤ)))‖ := by
  rw [crossGram_eq_twisted_crossKernel, norm_mul, gaborModFactor_norm, mul_one]

/-- When two Gabor sub-dictionaries share the same time-frequency grid (`a_w = a_v` and
`M_w = M_v`), the common grid coincides with that grid and all subsampling strides equal `1`
(`main.tex`, Section 4.2). -/
theorem commonGrid_of_eq_grid {sw sv : GaborSubdict L}
    (ha : sw.timeStep = sv.timeStep) (hM : sw.freqBins = sv.freqBins) :
    commonTimeStep sw sv = sw.timeStep ∧
    commonFreqBins sw sv = sw.freqBins ∧
    sw.timeStep / commonTimeStep sw sv = 1 ∧
    sv.timeStep / commonTimeStep sw sv = 1 ∧
    commonFreqBins sw sv / sw.freqBins = 1 ∧
    commonFreqBins sw sv / sv.freqBins = 1 := by
  have hac : commonTimeStep sw sv = sw.timeStep := by rw [commonTimeStep_def, ← ha, Nat.gcd_self]
  have hMc : commonFreqBins sw sv = sw.freqBins := by rw [commonFreqBins_def, ← hM, Nat.lcm_self]
  refine ⟨hac, hMc, ?_, ?_, ?_, ?_⟩
  · rw [hac, Nat.div_self sw.timeStep_pos]
  · rw [hac, ← ha, Nat.div_self sw.timeStep_pos]
  · rw [hMc, Nat.div_self sw.freqBins_pos]
  · rw [hMc, ← hM, Nat.div_self sw.freqBins_pos]

/-- Equal-grid corollary (`main.tex`, Section 4.2): when `a_w = a_v` and `M_w = M_v`, the
cross-Gram matrix has direct twisted-convolution structure with kernel `h_{w, v} = D_w^* g_v`. -/
theorem crossGram_eq_twisted_crossKernel_of_eq_grid (hL : 0 < L) (sw sv : GaborSubdict L)
    (ha : sw.timeStep = sv.timeStep) (hM : sw.freqBins = sv.freqBins)
    (m : Fin sw.freqBins) (n : Fin sw.numShifts)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) :
    crossGram hL sw sv (m, n) (k, j) =
      crossKernel hL sw.timeStep sw.freqBins sw.window sv.window
        (circIdx sw.freqBins_pos ((m.val : ℤ) - (k.val : ℤ)))
        (circIdx (sw.numShifts_pos hL) ((n.val : ℤ) - (j.val : ℤ))) *
      gaborModFactor sw.timeStep sw.freqBins (k.val : ℤ) ((n.val : ℤ) - (j.val : ℤ)) := by
  have hk : k.val < sw.freqBins := by rw [hM]; exact k.isLt
  have hj : j.val < sw.numShifts := by
    dsimp only [GaborSubdict.numShifts]; rw [ha]; exact j.isLt
  have hatom :
      gaborAtom hL sv.timeStep sv.freqBins sv.window k j =
        gaborAtom hL sw.timeStep sw.freqBins sv.window ⟨k.val, hk⟩ ⟨j.val, hj⟩ := by
    ext l
    simp [gaborAtom_apply, ha, hM]
  rw [crossGram_apply, GaborSubdict.dict_apply, GaborSubdict.dict_apply, hatom]
  exact inner_gaborAtom_eq_twisted_crossKernel hL sw.timeStep_pos sw.freqBins_pos
    sw.timeStep_dvd sw.freqBins_dvd sw.window sv.window m ⟨k.val, hk⟩ n ⟨j.val, hj⟩

/-- Optimal pairwise grid-compatibility condition (`main.tex`, Sections 2.1 and 4.2):
`min(a_w, a_v)` divides both `a_w` and `a_v`, and both `M_w` and `M_v` divide `max(M_w, M_v)`. -/
def IsGridCompatible (sw sv : GaborSubdict L) : Prop :=
  min sw.timeStep sv.timeStep ∣ sw.timeStep ∧
  min sw.timeStep sv.timeStep ∣ sv.timeStep ∧
  sw.freqBins ∣ max sw.freqBins sv.freqBins ∧
  sv.freqBins ∣ max sw.freqBins sv.freqBins

@[simp]
theorem isGridCompatible_iff {sw sv : GaborSubdict L} :
    IsGridCompatible sw sv ↔
      min sw.timeStep sv.timeStep ∣ sw.timeStep ∧
      min sw.timeStep sv.timeStep ∣ sv.timeStep ∧
      sw.freqBins ∣ max sw.freqBins sv.freqBins ∧
      sv.freqBins ∣ max sw.freqBins sv.freqBins := by
  exact Iff.rfl

/-- Under optimal grid compatibility, `commonTimeStep sw sv = min(a_w, a_v)`. -/
theorem IsGridCompatible.commonTimeStep_eq {sw sv : GaborSubdict L}
    (h : IsGridCompatible sw sv) :
    commonTimeStep sw sv = min sw.timeStep sv.timeStep := by
  rw [isGridCompatible_iff] at h
  rw [commonTimeStep_def]
  apply Nat.dvd_antisymm
  · rcases le_total sw.timeStep sv.timeStep with hle | hle
    · rw [min_eq_left hle]; exact Nat.gcd_dvd_left _ _
    · rw [min_eq_right hle]; exact Nat.gcd_dvd_right _ _
  · exact Nat.dvd_gcd h.1 h.2.1

/-- Under optimal grid compatibility, `commonFreqBins sw sv = max(M_w, M_v)`. -/
theorem IsGridCompatible.commonFreqBins_eq {sw sv : GaborSubdict L}
    (h : IsGridCompatible sw sv) :
    commonFreqBins sw sv = max sw.freqBins sv.freqBins := by
  rw [isGridCompatible_iff] at h
  rw [commonFreqBins_def]
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd h.2.2.1 h.2.2.2
  · rcases le_total sw.freqBins sv.freqBins with hle | hle
    · rw [max_eq_right hle]; exact Nat.dvd_lcm_right _ _
    · rw [max_eq_left hle]; exact Nat.dvd_lcm_left _ _

theorem IsGridCompatible.timeStride_left {sw sv : GaborSubdict L} (h : IsGridCompatible sw sv) :
    sw.timeStep / commonTimeStep sw sv = sw.timeStep / min sw.timeStep sv.timeStep := by
  rw [h.commonTimeStep_eq]

theorem IsGridCompatible.freqStride_left {sw sv : GaborSubdict L} (h : IsGridCompatible sw sv) :
    commonFreqBins sw sv / sw.freqBins = max sw.freqBins sv.freqBins / sw.freqBins := by
  rw [h.commonFreqBins_eq]

/-- Algorithm 3 time-stride formula (`alg:resupdate`): `a_w / a_v` when `a_v ≤ a_w`, else `1`. -/
theorem IsGridCompatible.timeStride_eq_ite {sw sv : GaborSubdict L} (h : IsGridCompatible sw sv) :
    sw.timeStep / commonTimeStep sw sv =
      if sw.timeStep < sv.timeStep then 1 else sw.timeStep / sv.timeStep := by
  rw [h.timeStride_left]
  split_ifs with hlt
  · rw [min_eq_left (le_of_lt hlt), Nat.div_self sw.timeStep_pos]
  · rw [min_eq_right (le_of_not_gt hlt)]

/-- Algorithm 3 frequency-stride formula (`alg:resupdate`): `M_v / M_w` when `M_w ≤ M_v`,
else `1`. -/
theorem IsGridCompatible.freqStride_eq_ite {sw sv : GaborSubdict L} (h : IsGridCompatible sw sv) :
    commonFreqBins sw sv / sw.freqBins =
      if sv.freqBins < sw.freqBins then 1 else sv.freqBins / sw.freqBins := by
  rw [h.freqStride_left]
  split_ifs with hlt
  · rw [max_eq_left (le_of_lt hlt), Nat.div_self sw.freqBins_pos]
  · rw [max_eq_right (le_of_not_gt hlt)]

/-- Compatible-grid cross-Gram corollary (`main.tex`, Section 4.2): under `IsGridCompatible sw sv`,
the cross-Gram matrix factors directly on `(min(a_w, a_v), max(M_w, M_v))`. -/
theorem crossGram_eq_twisted_crossKernel_of_compatible (hL : 0 < L)
    {sw sv : GaborSubdict L} (hcompat : IsGridCompatible sw sv)
    (m : Fin sw.freqBins) (n : Fin sw.numShifts)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) :
    crossGram hL sw sv (m, n) (k, j) =
      crossKernel hL (min sw.timeStep sv.timeStep) (max sw.freqBins sv.freqBins)
          sw.window sv.window
        (circIdx (lt_max_of_lt_left sw.freqBins_pos)
          ((m.val : ℤ) * ((max sw.freqBins sv.freqBins / sw.freqBins : ℕ) : ℤ) -
            (k.val : ℤ) * ((max sw.freqBins sv.freqBins / sv.freqBins : ℕ) : ℤ)))
        (circIdx
          (Nat.div_pos
            (Nat.le_of_dvd hL (dvd_trans (isGridCompatible_iff.mp hcompat).1 sw.timeStep_dvd))
            (lt_min sw.timeStep_pos sv.timeStep_pos))
          ((n.val : ℤ) * ((sw.timeStep / min sw.timeStep sv.timeStep : ℕ) : ℤ) -
            (j.val : ℤ) * ((sv.timeStep / min sw.timeStep sv.timeStep : ℕ) : ℤ))) *
      gaborModFactor (min sw.timeStep sv.timeStep) (max sw.freqBins sv.freqBins)
        ((k.val : ℤ) * ((max sw.freqBins sv.freqBins / sv.freqBins : ℕ) : ℤ))
        ((n.val : ℤ) * ((sw.timeStep / min sw.timeStep sv.timeStep : ℕ) : ℤ) -
          (j.val : ℤ) * ((sv.timeStep / min sw.timeStep sv.timeStep : ℕ) : ℤ)) := by
  have hc := isGridCompatible_iff.mp hcompat
  have hmax_dvd : max sw.freqBins sv.freqBins ∣ L := by
    rw [← hcompat.commonFreqBins_eq]; exact commonFreqBins_dvd sw sv
  exact crossGram_eq_twisted_crossKernel_of_grid hL (lt_min sw.timeStep_pos sv.timeStep_pos)
    (lt_max_of_lt_left sw.freqBins_pos) hmax_dvd sw sv hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 m n k j

end CommonGridCrossKernel

section TruncatedCrossGramAndFastUpdate

variable {L W : ℕ}

/-- Hard-thresholding the full multi-Gabor Gram matrix at threshold `ε` agrees blockwise with
shifting, subsampling, and modulating the hard-thresholded common-grid cross-kernel
(`main.tex`, Section 4.2 and Algorithm 3). -/
theorem hardThresholdGram_multiGabor_eq_twisted_truncated_crossKernel (hL : 0 < L)
    (dicts : Fin W → GaborSubdict L) (ε : ℝ) (w v : Fin W)
    (m : Fin (dicts w).freqBins) (n : Fin (dicts w).numShifts)
    (k : Fin (dicts v).freqBins) (j : Fin (dicts v).numShifts) :
    hardThresholdGram ε (multiGaborDict hL dicts) ⟨w, (m, n)⟩ ⟨v, (k, j)⟩ =
      hardThresholdKernel ε
        (crossKernel hL (commonTimeStep (dicts w) (dicts v))
          (commonFreqBins (dicts w) (dicts v)) (dicts w).window (dicts v).window)
        (circIdx (commonFreqBins_pos (dicts w) (dicts v))
          ((m.val : ℤ) * ((commonFreqBins (dicts w) (dicts v) / (dicts w).freqBins : ℕ) : ℤ) -
            (k.val : ℤ) * ((commonFreqBins (dicts w) (dicts v) / (dicts v).freqBins : ℕ) : ℤ)))
        (circIdx (commonNumShifts_pos hL (dicts w) (dicts v))
          ((n.val : ℤ) * (((dicts w).timeStep / commonTimeStep (dicts w) (dicts v) : ℕ) : ℤ) -
            (j.val : ℤ) * (((dicts v).timeStep / commonTimeStep (dicts w) (dicts v) : ℕ) : ℤ))) *
      gaborModFactor (commonTimeStep (dicts w) (dicts v)) (commonFreqBins (dicts w) (dicts v))
        ((k.val : ℤ) * ((commonFreqBins (dicts w) (dicts v) / (dicts v).freqBins : ℕ) : ℤ))
        ((n.val : ℤ) * (((dicts w).timeStep / commonTimeStep (dicts w) (dicts v) : ℕ) : ℤ) -
          (j.val : ℤ) * (((dicts v).timeStep / commonTimeStep (dicts w) (dicts v) : ℕ) : ℤ)) := by
  rw [hardThresholdGram_apply, hardThresholdKernel_def, multiGabor_gram_block,
    crossGram_norm_eq_crossKernel_norm, crossGram_eq_twisted_crossKernel]
  split_ifs <;> simp

/-- Time-index-independent modulated truncated cross-kernel form of the hard-thresholded
multi-Gabor Gram matrix (`main.tex`, Algorithm 3). -/
theorem hardThresholdGram_multiGabor_eq_truncated_crossModKernel (hL : 0 < L)
    (dicts : Fin W → GaborSubdict L) (ε : ℝ) (w v : Fin W)
    (m : Fin (dicts w).freqBins) (n : Fin (dicts w).numShifts)
    (k : Fin (dicts v).freqBins) (j : Fin (dicts v).numShifts) :
    hardThresholdGram ε (multiGaborDict hL dicts) ⟨w, (m, n)⟩ ⟨v, (k, j)⟩ =
      hardThresholdKernel ε
        (crossModKernel hL (commonTimeStep (dicts w) (dicts v))
          (commonFreqBins (dicts w) (dicts v)) (dicts w).window (dicts v).window
          (commonFreqIdxRight (dicts w) (dicts v) k))
        (circIdx (commonFreqBins_pos (dicts w) (dicts v))
          ((m.val : ℤ) * ((commonFreqBins (dicts w) (dicts v) / (dicts w).freqBins : ℕ) : ℤ) -
            (k.val : ℤ) * ((commonFreqBins (dicts w) (dicts v) / (dicts v).freqBins : ℕ) : ℤ)))
        (circIdx (commonNumShifts_pos hL (dicts w) (dicts v))
          ((n.val : ℤ) * (((dicts w).timeStep / commonTimeStep (dicts w) (dicts v) : ℕ) : ℤ) -
            (j.val : ℤ) *
              (((dicts v).timeStep / commonTimeStep (dicts w) (dicts v) : ℕ) : ℤ))) := by
  rw [hardThresholdGram_apply, hardThresholdKernel_def, multiGabor_gram_block,
    crossGram_eq_crossModKernel]

/-- Fast block residual update for a single sub-dictionary `sw` given a selected atom `(k, j)`
from sub-dictionary `sv` with coefficient `c`, subtracting the subsampled modulated truncated
cross-kernel (`singleDictionaryResidualUpdate`, Algorithm 3 `alg:resupdate`). -/
noncomputable def multiGaborFastBlockUpdate (hL : 0 < L) (ε : ℝ)
    (sw sv : GaborSubdict L) (ϱw : EuclideanSpace ℂ sw.Idx) (c : ℂ)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) : EuclideanSpace ℂ sw.Idx :=
  WithLp.toLp 2 fun mn ↦
    ϱw mn - c * hardThresholdKernel ε
      (crossModKernel hL (commonTimeStep sw sv) (commonFreqBins sw sv) sw.window sv.window
        (commonFreqIdxRight sw sv k))
      (circIdx (commonFreqBins_pos sw sv)
        ((mn.1.val : ℤ) * ((commonFreqBins sw sv / sw.freqBins : ℕ) : ℤ) -
          (k.val : ℤ) * ((commonFreqBins sw sv / sv.freqBins : ℕ) : ℤ)))
      (circIdx (commonNumShifts_pos hL sw sv)
        ((mn.2.val : ℤ) * ((sw.timeStep / commonTimeStep sw sv : ℕ) : ℤ) -
          (j.val : ℤ) * ((sv.timeStep / commonTimeStep sw sv : ℕ) : ℤ)))

@[simp]
theorem multiGaborFastBlockUpdate_apply (hL : 0 < L) (ε : ℝ)
    (sw sv : GaborSubdict L) (ϱw : EuclideanSpace ℂ sw.Idx) (c : ℂ)
    (k : Fin sv.freqBins) (j : Fin sv.numShifts) (mn : sw.Idx) :
    multiGaborFastBlockUpdate hL ε sw sv ϱw c k j mn =
      ϱw mn - c * hardThresholdKernel ε
        (crossModKernel hL (commonTimeStep sw sv) (commonFreqBins sw sv) sw.window sv.window
          (commonFreqIdxRight sw sv k))
        (circIdx (commonFreqBins_pos sw sv)
          ((mn.1.val : ℤ) * ((commonFreqBins sw sv / sw.freqBins : ℕ) : ℤ) -
            (k.val : ℤ) * ((commonFreqBins sw sv / sv.freqBins : ℕ) : ℤ)))
        (circIdx (commonNumShifts_pos hL sw sv)
          ((mn.2.val : ℤ) * ((sw.timeStep / commonTimeStep sw sv : ℕ) : ℤ) -
            (j.val : ℤ) * ((sv.timeStep / commonTimeStep sw sv : ℕ) : ℤ))) := by rfl

/-- Exactness of `multiGaborFastBlockUpdate` (`alg:resupdate`, `main.tex`, Section 4.2):
the subsampled modulated truncated cross-kernel update agrees entrywise with subtracting the
`⟨v, (k, j)⟩` column of the hard-thresholded multi-Gabor Gram matrix `G_ε`. -/
theorem multiGaborFastBlockUpdate_eq_hardThresholdGram_update (hL : 0 < L)
    (dicts : Fin W → GaborSubdict L) (ε : ℝ)
    (ϱ : EuclideanSpace ℂ (MultiGaborIdx dicts)) (c : ℂ)
    (w v : Fin W) (m : Fin (dicts w).freqBins) (n : Fin (dicts w).numShifts)
    (k : Fin (dicts v).freqBins) (j : Fin (dicts v).numShifts) :
    multiGaborFastBlockUpdate hL ε (dicts w) (dicts v)
        (WithLp.toLp 2 fun p ↦ ϱ ⟨w, p⟩) c k j (m, n) =
      ϱ ⟨w, (m, n)⟩ -
        c * hardThresholdGram ε (multiGaborDict hL dicts) ⟨w, (m, n)⟩ ⟨v, (k, j)⟩ := by
  rw [multiGaborFastBlockUpdate_apply,
    hardThresholdGram_multiGabor_eq_truncated_crossModKernel]

/-- Full multi-Gabor fast coefficient-domain residual update applying `multiGaborFastBlockUpdate`
to every sub-dictionary block `w : Fin W` (Algorithm 3 `alg:resupdate`). -/
noncomputable def multiGaborFastResidualUpdate (hL : 0 < L)
    (dicts : Fin W → GaborSubdict L) (ε : ℝ)
    (ϱ : EuclideanSpace ℂ (MultiGaborIdx dicts)) (c : ℂ)
    (v : Fin W) (k : Fin (dicts v).freqBins) (j : Fin (dicts v).numShifts) :
    EuclideanSpace ℂ (MultiGaborIdx dicts) :=
  WithLp.toLp 2 fun ⟨w, mn⟩ ↦
    multiGaborFastBlockUpdate hL ε (dicts w) (dicts v)
      (WithLp.toLp 2 fun p ↦ ϱ ⟨w, p⟩) c k j mn

@[simp]
theorem multiGaborFastResidualUpdate_apply (hL : 0 < L)
    (dicts : Fin W → GaborSubdict L) (ε : ℝ)
    (ϱ : EuclideanSpace ℂ (MultiGaborIdx dicts)) (c : ℂ)
    (v : Fin W) (k : Fin (dicts v).freqBins) (j : Fin (dicts v).numShifts)
    (w : Fin W) (mn : (dicts w).Idx) :
    multiGaborFastResidualUpdate hL dicts ε ϱ c v k j ⟨w, mn⟩ =
      multiGaborFastBlockUpdate hL ε (dicts w) (dicts v)
        (WithLp.toLp 2 fun p ↦ ϱ ⟨w, p⟩) c k j mn := by rfl

/-- Connecting Algorithm 3 directly to one iteration of `cdmpMatrixStep` with `G_ε`. -/
theorem multiGaborFastResidualUpdate_eq_cdmpMatrixStep_coeffRes (hL : 0 < L)
    (dicts : Fin W → GaborSubdict L) (ε : ℝ)
    (sel : EuclideanSpace ℂ (MultiGaborIdx dicts) → MultiGaborIdx dicts)
    (s : CdmpState (MultiGaborIdx dicts)) :
    multiGaborFastResidualUpdate hL dicts ε s.coeffRes (s.coeffRes (sel s.coeffRes))
        (sel s.coeffRes).1 (sel s.coeffRes).2.1 (sel s.coeffRes).2.2 =
      (cdmpMatrixStep (hardThresholdGram ε (multiGaborDict hL dicts)) sel s).coeffRes := by
  ext ⟨w, m, n⟩
  rw [multiGaborFastResidualUpdate_apply,
    multiGaborFastBlockUpdate_eq_hardThresholdGram_update, cdmpMatrixStep_coeffRes_apply]

end TruncatedCrossGramAndFastUpdate

section TwoGaborExample

/-- Two-dictionary compatible-grid example from Section 4.2 (`main.tex`, `fig:update` and
`crossupdate2.tex`): for any `a_min > 0` with `8 * a_min ∣ L` and `0 < L`, two Gabor
sub-dictionaries with `(a_1, M_1) = (4 * a_min, 8 * a_min)` and `(a_2, M_2) = (a_min, 2 * a_min)`
are grid-compatible with common grid `(a_c, M_c) = (a_min, 8 * a_min)`, redundancies
`M_1 / a_1 = M_2 / a_2 = 2`, and subsampling strides `(α_1, μ_1) = (4, 1)` and
`(α_2, μ_2) = (1, 4)`. -/
theorem example_two_gabor_compatible {L a_min : ℕ} (hL : 0 < L) (ha_min : 0 < a_min)
    (hdiv : 8 * a_min ∣ L) (g₁ g₂ : EuclideanSpace ℝ (Fin L))
    (hg₁ : ‖g₁‖ = 1) (hg₂ : ‖g₂‖ = 1) :
    ∃ s₁ s₂ : GaborSubdict L,
      s₁.window = g₁ ∧ s₂.window = g₂ ∧
      s₁.timeStep = 4 * a_min ∧ s₁.freqBins = 8 * a_min ∧
      s₂.timeStep = a_min ∧ s₂.freqBins = 2 * a_min ∧
      0 < s₁.numShifts ∧ 0 < s₂.numShifts ∧
      IsGridCompatible s₁ s₂ ∧
      commonTimeStep s₁ s₂ = a_min ∧
      commonFreqBins s₁ s₂ = 8 * a_min ∧
      s₁.timeStep ∣ s₁.freqBins ∧
      s₂.timeStep ∣ s₂.freqBins ∧
      s₁.freqBins / s₁.timeStep = 2 ∧
      s₂.freqBins / s₂.timeStep = 2 ∧
      s₁.timeStep / commonTimeStep s₁ s₂ = 4 ∧
      commonFreqBins s₁ s₂ / s₁.freqBins = 1 ∧
      s₂.timeStep / commonTimeStep s₁ s₂ = 1 ∧
      commonFreqBins s₁ s₂ / s₂.freqBins = 4 := by
  let s₁ : GaborSubdict L :=
    { window := g₁, timeStep := 4 * a_min, freqBins := 8 * a_min, window_norm := hg₁,
      timeStep_pos := by omega, freqBins_pos := by omega,
      timeStep_dvd := dvd_trans ⟨2, by ring⟩ hdiv, freqBins_dvd := hdiv }
  let s₂ : GaborSubdict L :=
    { window := g₂, timeStep := a_min, freqBins := 2 * a_min, window_norm := hg₂,
      timeStep_pos := ha_min, freqBins_pos := by omega,
      timeStep_dvd := dvd_trans ⟨8, by ring⟩ hdiv,
      freqBins_dvd := dvd_trans ⟨4, by ring⟩ hdiv }
  have hcompat : IsGridCompatible s₁ s₂ := by
    rw [isGridCompatible_iff]
    dsimp only [s₁, s₂]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [min_eq_right (by omega : a_min ≤ 4 * a_min)]; exact ⟨4, by ring⟩
    · rw [min_eq_right (by omega : a_min ≤ 4 * a_min)]
    · rw [max_eq_left (by omega : 2 * a_min ≤ 8 * a_min)]
    · rw [max_eq_left (by omega : 2 * a_min ≤ 8 * a_min)]; exact ⟨4, by ring⟩
  have hac : commonTimeStep s₁ s₂ = a_min := by
    rw [hcompat.commonTimeStep_eq]; dsimp only [s₁, s₂]; exact min_eq_right (by omega)
  have hMc : commonFreqBins s₁ s₂ = 8 * a_min := by
    rw [hcompat.commonFreqBins_eq]; dsimp only [s₁, s₂]; exact max_eq_left (by omega)
  refine ⟨s₁, s₂, rfl, rfl, rfl, rfl, rfl, rfl, s₁.numShifts_pos hL, s₂.numShifts_pos hL,
    hcompat, hac, hMc, ⟨2, by dsimp only [s₁]; ring⟩, ⟨2, by dsimp only [s₂]; ring⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s₁]
    rw [show 8 * a_min = 2 * (4 * a_min) by ring, Nat.mul_div_cancel _ (by omega)]
  · dsimp only [s₂]; exact Nat.mul_div_cancel 2 ha_min
  · rw [hac]; dsimp only [s₁]; exact Nat.mul_div_cancel 4 ha_min
  · rw [hMc]; dsimp only [s₁]; exact Nat.div_self (by omega)
  · rw [hac]; dsimp only [s₂]; exact Nat.div_self ha_min
  · rw [hMc]; dsimp only [s₂]
    rw [show 8 * a_min = 4 * (2 * a_min) by ring, Nat.mul_div_cancel _ (by omega)]

/-- Concrete non-vacuity witness for the two-dictionary compatible-grid example of Section 4.2. -/
theorem example_two_gabor_exists {L a_min : ℕ} (hL : 0 < L) (ha_min : 0 < a_min)
    (hdiv : 8 * a_min ∣ L) :
    ∃ s₁ s₂ : GaborSubdict L,
      IsGridCompatible s₁ s₂ ∧
      commonTimeStep s₁ s₂ = a_min ∧
      commonFreqBins s₁ s₂ = 8 * a_min ∧
      s₁.timeStep / commonTimeStep s₁ s₂ = 4 ∧
      commonFreqBins s₁ s₂ / s₁.freqBins = 1 ∧
      s₂.timeStep / commonTimeStep s₁ s₂ = 1 ∧
      commonFreqBins s₁ s₂ / s₂.freqBins = 4 := by
  let g : EuclideanSpace ℝ (Fin L) := EuclideanSpace.single ⟨0, hL⟩ (1 : ℝ)
  have hg : ‖g‖ = 1 := by simp [g]
  obtain ⟨s₁, s₂, -, -, -, -, -, -, -, -, hcompat, hac, hMc, -, -, -, -, hα₁, hμ₁, hα₂, hμ₂⟩ :=
    example_two_gabor_compatible hL ha_min hdiv g g hg hg
  exact ⟨s₁, s₂, hcompat, hac, hMc, hα₁, hμ₁, hα₂, hμ₂⟩

end TwoGaborExample

end

end Papers.arxiv_2202_12380
