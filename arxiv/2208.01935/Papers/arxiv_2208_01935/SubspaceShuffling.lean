module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weidong Li, Haifan Yin, Ziao Qin, Yandi
   Cao, Merouane Debbah, "A Multi-Dimensional Matrix Pencil-Based Channel Prediction Method for
   Massive MIMO with Mobility", arXiv:2208.01935 (v1), https://arxiv.org/abs/2208.01935.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01935.UnitaryMatrixPencil

import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Subspace Shuffling Permutations and Vandermonde Decompositions

This module formalizes the row-shuffling permutations `shuffleLeftHorizPerm` and
`shuffleLeftVertPerm`, their real, unitary, centrosymmetric permutation matrices
`shuffleLeftHorizMat` (`S_{left,h}`) and `shuffleLeftVertMat` (`S_{left,v}`), and the
three-axis `vandermondeBlock` decompositions of the flattened 3-D angle-delay and angle-Doppler
signal subspaces (`arXiv:2208.01935v1`, Section III.A–B, Eqs. `Shuffling_matrix_h`–
`Shuffling_matrix_v`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2208_01935

/-- Linearization equivalence from `Fin K × (Fin R × Fin L)` to `Fin (K * (R * L))`. -/
@[expose] def equivKRL (L R K : ℕ) : Fin K × (Fin R × Fin L) ≃ Fin (K * (R * L)) :=
  (Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv

/-- Linearization equivalence from `Fin L × (Fin K × Fin R)` to `Fin (K * (R * L))`. -/
@[expose] def equivLKR (L R K : ℕ) : Fin L × (Fin K × Fin R) ≃ Fin (K * (R * L)) :=
  ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by ring))

/-- Linearization equivalence from `Fin R × (Fin K × Fin L)` to `Fin (K * (R * L))`. -/
@[expose] def equivRKL (L R K : ℕ) : Fin R × (Fin K × Fin L) ≃ Fin (K * (R * L)) :=
  ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by ring))

/-- Coordinate permutation sending `(l, (k, r))` to `(k, (r, l))`. -/
@[expose] def swapLKRtoKRL (L R K : ℕ) : Fin L × (Fin K × Fin R) ≃ Fin K × (Fin R × Fin L) where
  toFun x := (x.2.1, (x.2.2, x.1))
  invFun y := (y.2.2, (y.1, y.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate permutation sending `(r, (k, l))` to `(k, (r, l))`. -/
@[expose] def swapRKLtoKRL (L R K : ℕ) : Fin R × (Fin K × Fin L) ≃ Fin K × (Fin R × Fin L) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, (y.1, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Row-shuffling permutation `Fin (K * (R * L)) ≃ Fin (K * (R * L))` sending linearized
`(l, (k, r))` positions to `(k, (r, l))` positions (Eq. `Shuffling_matrix_h`). -/
@[expose] def shuffleLeftHorizPerm (L R K : ℕ) : Equiv.Perm (Fin (K * (R * L))) :=
  (equivLKR L R K).symm.trans ((swapLKRtoKRL L R K).trans (equivKRL L R K))

private lemma shuffleLeftHorizPerm_eq_trans (L R K : ℕ) :
    shuffleLeftHorizPerm L R K =
      (equivLKR L R K).symm.trans ((swapLKRtoKRL L R K).trans (equivKRL L R K)) :=
  rfl

/-- Row-shuffling permutation `Fin (K * (R * L)) ≃ Fin (K * (R * L))` sending linearized
`(r, (k, l))` positions to `(k, (r, l))` positions (Eq. `Shuffling_matrix_v`). -/
@[expose] def shuffleLeftVertPerm (L R K : ℕ) : Equiv.Perm (Fin (K * (R * L))) :=
  (equivRKL L R K).symm.trans ((swapRKLtoKRL L R K).trans (equivKRL L R K))

private lemma shuffleLeftVertPerm_eq_trans (L R K : ℕ) :
    shuffleLeftVertPerm L R K =
      (equivRKL L R K).symm.trans ((swapRKLtoKRL L R K).trans (equivKRL L R K)) :=
  rfl

/-- Entrywise index formula for `shuffleLeftHorizPerm`. -/
@[simp, grind =]
theorem shuffleLeftHorizPerm_apply (L R K : ℕ) (i : Fin (K * (R * L))) :
    (shuffleLeftHorizPerm L R K i : ℕ) =
      (((i : ℕ) % (K * R)) / R) * (R * L) + ((i : ℕ) % R) * L + (i : ℕ) / (K * R) := by
  have hK : 0 < K := Nat.pos_of_mul_pos_right i.pos
  have hRL : 0 < R * L := Nat.pos_of_mul_pos_left i.pos
  have hR : 0 < R := Nat.pos_of_mul_pos_right hRL
  have hL : 0 < L := Nat.pos_of_mul_pos_left hRL
  have hKR : 0 < K * R := Nat.mul_pos hK hR
  have hi : (i : ℕ) < (K * R) * L := by rw [show (K * R) * L = K * (R * L) by ring]; exact i.isLt
  have hl : (i : ℕ) / (K * R) < L := Nat.div_lt_of_lt_mul hi
  have hk : ((i : ℕ) % (K * R)) / R < K :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ hKR) (mul_comm K R))
  have hr : (i : ℕ) % R < R := Nat.mod_lt _ hR
  let x : Fin L × (Fin K × Fin R) :=
    (⟨(i : ℕ) / (K * R), hl⟩, ⟨((i : ℕ) % (K * R)) / R, hk⟩, ⟨(i : ℕ) % R, hr⟩)
  have hx : equivLKR L R K x = i := by
    ext
    simp only [equivLKR, Equiv.trans_apply, Equiv.prodCongrRight_apply, finProdFinEquiv,
      Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, x]
    have h1 := Nat.div_add_mod (i : ℕ) (K * R)
    have h2 := Nat.div_add_mod ((i : ℕ) % (K * R)) R
    have h3 : (i : ℕ) % (K * R) % R = (i : ℕ) % R := Nat.mod_mod_of_dvd _ (dvd_mul_left R K)
    rw [h3] at h2
    linear_combination h1 + h2
  nth_rw 1 [← hx]
  rw [shuffleLeftHorizPerm_eq_trans, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.trans_apply]
  simp only [swapLKRtoKRL, Equiv.coe_fn_mk, equivKRL, Equiv.trans_apply,
    Equiv.prodCongrRight_apply, finProdFinEquiv, x]
  ring

/-- Entrywise index formula for `shuffleLeftVertPerm`. -/
@[simp, grind =]
theorem shuffleLeftVertPerm_apply (L R K : ℕ) (i : Fin (K * (R * L))) :
    (shuffleLeftVertPerm L R K i : ℕ) =
      (((i : ℕ) % (K * L)) / L) * (R * L) + ((i : ℕ) / (K * L)) * L + (i : ℕ) % L := by
  have hK : 0 < K := Nat.pos_of_mul_pos_right i.pos
  have hRL : 0 < R * L := Nat.pos_of_mul_pos_left i.pos
  have hR : 0 < R := Nat.pos_of_mul_pos_right hRL
  have hL : 0 < L := Nat.pos_of_mul_pos_left hRL
  have hKL : 0 < K * L := Nat.mul_pos hK hL
  have hi : (i : ℕ) < (K * L) * R := by rw [show (K * L) * R = K * (R * L) by ring]; exact i.isLt
  have hr : (i : ℕ) / (K * L) < R := Nat.div_lt_of_lt_mul hi
  have hk : ((i : ℕ) % (K * L)) / L < K :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ hKL) (mul_comm K L))
  have hl : (i : ℕ) % L < L := Nat.mod_lt _ hL
  let x : Fin R × (Fin K × Fin L) :=
    (⟨(i : ℕ) / (K * L), hr⟩, ⟨((i : ℕ) % (K * L)) / L, hk⟩, ⟨(i : ℕ) % L, hl⟩)
  have hx : equivRKL L R K x = i := by
    ext
    simp only [equivRKL, Equiv.trans_apply, Equiv.prodCongrRight_apply, finProdFinEquiv,
      Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, x]
    have h1 := Nat.div_add_mod (i : ℕ) (K * L)
    have h2 := Nat.div_add_mod ((i : ℕ) % (K * L)) L
    have h3 : (i : ℕ) % (K * L) % L = (i : ℕ) % L := Nat.mod_mod_of_dvd _ (dvd_mul_left L K)
    rw [h3] at h2
    linear_combination h1 + h2
  nth_rw 1 [← hx]
  rw [shuffleLeftVertPerm_eq_trans, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.trans_apply]
  simp only [swapRKLtoKRL, Equiv.coe_fn_mk, equivKRL, Equiv.trans_apply,
    Equiv.prodCongrRight_apply, finProdFinEquiv, x]
  ring

private lemma finProdFinEquiv_rev {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).rev = finProdFinEquiv (a.rev, b.rev) := by
  ext
  simp only [Fin.val_rev, finProdFinEquiv, Equiv.coe_fn_mk]
  have ha := a.isLt
  have hb := b.isLt
  have hlt : (b : ℕ) + n * (a : ℕ) + 1 ≤ m * n := by nlinarith
  zify [hlt, show (a : ℕ) + 1 ≤ m by omega, show (b : ℕ) + 1 ≤ n by omega]
  ring

private lemma finCongr_rev {m n : ℕ} (h : m = n) (i : Fin m) :
    (finCongr h i).rev = finCongr h i.rev := by
  subst h; rfl

private lemma shuffleLeftHorizPerm_rev (L R K : ℕ) (i : Fin (K * (R * L))) :
    (shuffleLeftHorizPerm L R K i).rev = shuffleLeftHorizPerm L R K i.rev := by
  obtain ⟨⟨l, k, r⟩, rfl⟩ := (equivLKR L R K).surjective i
  have hrev : (equivLKR L R K (l, (k, r))).rev = equivLKR L R K (l.rev, (k.rev, r.rev)) := by
    simp only [equivLKR, Equiv.trans_apply, Equiv.prodCongrRight_apply, finCongr_rev,
      finProdFinEquiv_rev]
  rw [hrev]
  simp only [shuffleLeftHorizPerm_eq_trans, Equiv.trans_apply, Equiv.symm_apply_apply,
    swapLKRtoKRL, Equiv.coe_fn_mk, equivKRL, Equiv.prodCongrRight_apply, finProdFinEquiv_rev]

private lemma shuffleLeftVertPerm_rev (L R K : ℕ) (i : Fin (K * (R * L))) :
    (shuffleLeftVertPerm L R K i).rev = shuffleLeftVertPerm L R K i.rev := by
  obtain ⟨⟨r, k, l⟩, rfl⟩ := (equivRKL L R K).surjective i
  have hrev : (equivRKL L R K (r, (k, l))).rev = equivRKL L R K (r.rev, (k.rev, l.rev)) := by
    simp only [equivRKL, Equiv.trans_apply, Equiv.prodCongrRight_apply, finCongr_rev,
      finProdFinEquiv_rev]
  rw [hrev]
  simp only [shuffleLeftVertPerm_eq_trans, Equiv.trans_apply, Equiv.symm_apply_apply,
    swapRKLtoKRL, Equiv.coe_fn_mk, equivKRL, Equiv.prodCongrRight_apply, finProdFinEquiv_rev]

/-- Complex permutation matrix associated with `σ : Equiv.Perm (Fin μ)`. -/
@[expose] def permMatrixOf {μ : ℕ} (σ : Equiv.Perm (Fin μ)) : Matrix (Fin μ) (Fin μ) ℂ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

/-- Left horizontal shuffling permutation matrix `S_{left,h}` (Eq. `Shuffling_matrix_h`). -/
@[expose] def shuffleLeftHorizMat (L R K : ℕ) :
    Matrix (Fin (K * (R * L))) (Fin (K * (R * L))) ℂ :=
  permMatrixOf (shuffleLeftHorizPerm L R K)

/-- Entrywise evaluation of `shuffleLeftHorizMat`. -/
@[simp, grind =]
theorem shuffleLeftHorizMat_apply (L R K : ℕ) (i j : Fin (K * (R * L))) :
    shuffleLeftHorizMat L R K i j = if shuffleLeftHorizPerm L R K i = j then 1 else 0 :=
  rfl

/-- Left vertical shuffling permutation matrix `S_{left,v}` (Eq. `Shuffling_matrix_v`). -/
@[expose] def shuffleLeftVertMat (L R K : ℕ) :
    Matrix (Fin (K * (R * L))) (Fin (K * (R * L))) ℂ :=
  permMatrixOf (shuffleLeftVertPerm L R K)

/-- Entrywise evaluation of `shuffleLeftVertMat`. -/
@[simp, grind =]
theorem shuffleLeftVertMat_apply (L R K : ℕ) (i j : Fin (K * (R * L))) :
    shuffleLeftVertMat L R K i j = if shuffleLeftVertPerm L R K i = j then 1 else 0 :=
  rfl

private lemma permMatrixOf_map_star {μ : ℕ} (σ : Equiv.Perm (Fin μ)) :
    (permMatrixOf σ).map star = permMatrixOf σ := by
  ext i j
  simp only [Matrix.map_apply, permMatrixOf, Matrix.of_apply]
  split_ifs <;> simp

private lemma permMatrixOf_mul_conjTranspose {μ : ℕ} (σ : Equiv.Perm (Fin μ)) :
    permMatrixOf σ * (permMatrixOf σ)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, permMatrixOf, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h.symm)
      simp [hij, hne]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma antiId_mul_permMatrixOf_of_rev {μ : ℕ} (σ : Equiv.Perm (Fin μ))
    (hrev : ∀ i : Fin μ, (σ i).rev = σ i.rev) :
    antiId μ * permMatrixOf σ = permMatrixOf σ * antiId μ := by
  ext i j
  rw [Matrix.antiId_mul_apply, Matrix.mul_antiId_apply]
  simp only [permMatrixOf, Matrix.of_apply, ← hrev i]
  by_cases h : (σ i).rev = j
  · subst h; simp
  · have h' : σ i ≠ j.rev := fun heq ↦ h (by rw [heq, Fin.rev_rev])
    simp [h, h']

/-- `shuffleLeftHorizMat` has real entries. -/
theorem shuffleLeftHorizMat_map_star (L R K : ℕ) :
    (shuffleLeftHorizMat L R K).map star = shuffleLeftHorizMat L R K :=
  permMatrixOf_map_star _

/-- `shuffleLeftHorizMat` is unitary. -/
theorem shuffleLeftHorizMat_mul_conjTranspose (L R K : ℕ) :
    shuffleLeftHorizMat L R K * (shuffleLeftHorizMat L R K)ᴴ = 1 :=
  permMatrixOf_mul_conjTranspose _

/-- `shuffleLeftHorizMat` is centrosymmetric (`Υ * S = S * Υ`). -/
theorem antiId_mul_shuffleLeftHorizMat (L R K : ℕ) :
    antiId (K * (R * L)) * shuffleLeftHorizMat L R K =
      shuffleLeftHorizMat L R K * antiId (K * (R * L)) :=
  antiId_mul_permMatrixOf_of_rev _ (shuffleLeftHorizPerm_rev L R K)

/-- `shuffleLeftVertMat` has real entries. -/
theorem shuffleLeftVertMat_map_star (L R K : ℕ) :
    (shuffleLeftVertMat L R K).map star = shuffleLeftVertMat L R K :=
  permMatrixOf_map_star _

/-- `shuffleLeftVertMat` is unitary. -/
theorem shuffleLeftVertMat_mul_conjTranspose (L R K : ℕ) :
    shuffleLeftVertMat L R K * (shuffleLeftVertMat L R K)ᴴ = 1 :=
  permMatrixOf_mul_conjTranspose _

/-- `shuffleLeftVertMat` is centrosymmetric (`Υ * S = S * Υ`). -/
theorem antiId_mul_shuffleLeftVertMat (L R K : ℕ) :
    antiId (K * (R * L)) * shuffleLeftVertMat L R K =
      shuffleLeftVertMat L R K * antiId (K * (R * L)) :=
  antiId_mul_permMatrixOf_of_rev _ (shuffleLeftVertPerm_rev L R K)

/-- Flattened 2-D left angular steering factor of size `(R * L) × P`. -/
@[expose] noncomputable def mp2dLeftFlat {P : ℕ} (L R : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin (R * L)) (Fin P) ℂ :=
  Matrix.of fun rl p ↦
    horizSignature arr (paths p) ^ ((rl : ℕ) % L) *
      vertSignature arr (paths p) ^ ((rl : ℕ) / L)

/-- Entrywise evaluation of `mp2dLeftFlat`. -/
@[simp, grind =]
theorem mp2dLeftFlat_apply {P : ℕ} (L R : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (rl : Fin (R * L)) (p : Fin P) :
    mp2dLeftFlat L R arr paths rl p =
      horizSignature arr (paths p) ^ ((rl : ℕ) % L) *
        vertSignature arr (paths p) ^ ((rl : ℕ) / L) :=
  rfl

/-- Inner `(K * R) × P` factor for horizontal-outer 3-D angle-delay decomposition. -/
@[expose] noncomputable def mpHorizInner {P : ℕ} (R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Matrix (Fin (K * R)) (Fin P) ℂ :=
  Matrix.of fun kr p ↦
    vertSignature arr (paths p) ^ ((kr : ℕ) % R) *
      delayPhase arr (paths p) t ^ ((kr : ℕ) / R)

/-- Entrywise evaluation of `mpHorizInner`. -/
@[simp, grind =]
theorem mpHorizInner_apply {P : ℕ} (R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (kr : Fin (K * R)) (p : Fin P) :
    mpHorizInner R K arr paths t kr p =
      vertSignature arr (paths p) ^ ((kr : ℕ) % R) *
        delayPhase arr (paths p) t ^ ((kr : ℕ) / R) :=
  rfl

/-- Inner `(K * L) × P` factor for vertical-outer 3-D angle-delay decomposition. -/
@[expose] noncomputable def mpVertInner {P : ℕ} (L K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Matrix (Fin (K * L)) (Fin P) ℂ :=
  Matrix.of fun kl p ↦
    horizSignature arr (paths p) ^ ((kl : ℕ) % L) *
      delayPhase arr (paths p) t ^ ((kl : ℕ) / L)

/-- Entrywise evaluation of `mpVertInner`. -/
@[simp, grind =]
theorem mpVertInner_apply {P : ℕ} (L K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (kl : Fin (K * L)) (p : Fin P) :
    mpVertInner L K arr paths t kl p =
      horizSignature arr (paths p) ^ ((kl : ℕ) % L) *
        delayPhase arr (paths p) t ^ ((kl : ℕ) / L) :=
  rfl

/-- Inner `(Q * R) × P` factor for horizontal-outer 3-D angle-Doppler decomposition. -/
@[expose] noncomputable def mpDopplerHorizInner {P : ℕ} (R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin (Q * R)) (Fin P) ℂ :=
  Matrix.of fun qr p ↦
    vertSignature arr (paths p) ^ ((qr : ℕ) % R) *
      dopplerPhase arr (paths p) ^ ((qr : ℕ) / R)

/-- Entrywise evaluation of `mpDopplerHorizInner`. -/
@[simp, grind =]
theorem mpDopplerHorizInner_apply {P : ℕ} (R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (qr : Fin (Q * R)) (p : Fin P) :
    mpDopplerHorizInner R Q arr paths qr p =
      vertSignature arr (paths p) ^ ((qr : ℕ) % R) *
        dopplerPhase arr (paths p) ^ ((qr : ℕ) / R) :=
  rfl

/-- Inner `(Q * L) × P` factor for vertical-outer 3-D angle-Doppler decomposition. -/
@[expose] noncomputable def mpDopplerVertInner {P : ℕ} (L Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin (Q * L)) (Fin P) ℂ :=
  Matrix.of fun ql p ↦
    horizSignature arr (paths p) ^ ((ql : ℕ) % L) *
      dopplerPhase arr (paths p) ^ ((ql : ℕ) / L)

/-- Entrywise evaluation of `mpDopplerVertInner`. -/
@[simp, grind =]
theorem mpDopplerVertInner_apply {P : ℕ} (L Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (ql : Fin (Q * L)) (p : Fin P) :
    mpDopplerVertInner L Q arr paths ql p =
      horizSignature arr (paths p) ^ ((ql : ℕ) % L) *
        dopplerPhase arr (paths p) ^ ((ql : ℕ) / L) :=
  rfl

private lemma exp_delay_pow_eq (arr : WidebandMimoArray) (path : PropagationPath) (t : ℝ)
    (k : ℕ) :
    Complex.exp (Complex.I * ((k : ℝ) : ℂ) *
        ((-2 * Real.pi * arr.subcarrierSpacing * pathDelay arr path t : ℝ) : ℂ)) =
      delayPhase arr path t ^ k := by
  rw [delayPhase_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_horiz_pow_eq (arr : WidebandMimoArray) (path : PropagationPath) (l : ℕ) :
    Complex.exp (Complex.I * ((l : ℝ) : ℂ) *
        ((2 * Real.pi * arr.horizSpacing * Real.cos path.eod * Real.sin path.aod /
          arr.wavelength : ℝ) : ℂ)) =
      horizSignature arr path ^ l := by
  rw [horizSignature_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_vert_pow_eq (arr : WidebandMimoArray) (path : PropagationPath) (r : ℕ) :
    Complex.exp (Complex.I * ((r : ℝ) : ℂ) *
        ((2 * Real.pi * arr.vertSpacing * Real.sin path.eod / arr.wavelength : ℝ) : ℂ)) =
      vertSignature arr path ^ r := by
  rw [vertSignature_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_doppler_pow_eq (arr : WidebandMimoArray) (path : PropagationPath) (q : ℕ) :
    Complex.exp (Complex.I * ((q : ℝ) : ℂ) *
        ((2 * Real.pi * dopplerShiftFreq arr path * arr.samplePeriod : ℝ) : ℂ)) =
      dopplerPhase arr path ^ q := by
  rw [dopplerPhase_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma shuffleLeftHorizPerm_decomp {L R K : ℕ} (i : Fin (L * (K * R))) :
    let j := (shuffleLeftHorizPerm L R K (finCongr (by ring) i) : ℕ)
    j % L = (i : ℕ) / (K * R) ∧
      (j % (R * L)) / L = (i : ℕ) % R ∧
      j / (R * L) = ((i : ℕ) % (K * R)) / R := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right i.pos
  have hKR : 0 < K * R := Nat.pos_of_mul_pos_left i.pos
  have hR : 0 < R := Nat.pos_of_mul_pos_left hKR
  have hl : (i : ℕ) / (K * R) < L :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm L (K * R)))
  have hk : ((i : ℕ) % (K * R)) / R < K :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ hKR) (mul_comm K R))
  have hr : (i : ℕ) % R < R := Nat.mod_lt _ hR
  let x : Fin L × (Fin K × Fin R) :=
    (⟨(i : ℕ) / (K * R), hl⟩, ⟨((i : ℕ) % (K * R)) / R, hk⟩, ⟨(i : ℕ) % R, hr⟩)
  have hx : equivLKR L R K x = finCongr (by ring) i := by
    ext
    simp only [equivLKR, Equiv.trans_apply, Equiv.prodCongrRight_apply, finProdFinEquiv,
      Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, x]
    have h1 := Nat.div_add_mod (i : ℕ) (K * R)
    have h2 := Nat.div_add_mod ((i : ℕ) % (K * R)) R
    have h3 : (i : ℕ) % (K * R) % R = (i : ℕ) % R := Nat.mod_mod_of_dvd _ (dvd_mul_left R K)
    rw [h3] at h2
    linear_combination h1 + h2
  have hval : (shuffleLeftHorizPerm L R K (finCongr (by ring) i) : ℕ) =
      ((i : ℕ) % (K * R)) / R * (R * L) + (i : ℕ) % R * L + (i : ℕ) / (K * R) := by
    rw [← hx, shuffleLeftHorizPerm_eq_trans, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.trans_apply]
    simp only [swapLKRtoKRL, Equiv.coe_fn_mk, equivKRL, Equiv.trans_apply,
      Equiv.prodCongrRight_apply, finProdFinEquiv, x]
    ring
  dsimp only; rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((i : ℕ) % (K * R)) / R * (R * L) + (i : ℕ) % R * L + (i : ℕ) / (K * R) =
      (i : ℕ) / (K * R) + (((i : ℕ) % (K * R)) / R * R + (i : ℕ) % R) * L by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  · rw [show ((i : ℕ) % (K * R)) / R * (R * L) + (i : ℕ) % R * L + (i : ℕ) / (K * R) =
      ((i : ℕ) % R * L + (i : ℕ) / (K * R)) + ((i : ℕ) % (K * R)) / R * (R * L) by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith),
      show ((i : ℕ) % R * L + (i : ℕ) / (K * R)) = (i : ℕ) / (K * R) + (i : ℕ) % R * L by ring,
      Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hl, zero_add]
  · rw [show ((i : ℕ) % (K * R)) / R * (R * L) + (i : ℕ) % R * L + (i : ℕ) / (K * R) =
      ((i : ℕ) % R * L + (i : ℕ) / (K * R)) + ((i : ℕ) % (K * R)) / R * (R * L) by ring,
      Nat.add_mul_div_right _ _ (Nat.mul_pos hR hL),
      Nat.div_eq_of_lt (by nlinarith), zero_add]

private lemma shuffleLeftVertPerm_decomp {L R K : ℕ} (i : Fin (R * (K * L))) :
    let j := (shuffleLeftVertPerm L R K (finCongr (by ring) i) : ℕ)
    j % L = (i : ℕ) % L ∧
      (j % (R * L)) / L = (i : ℕ) / (K * L) ∧
      j / (R * L) = ((i : ℕ) % (K * L)) / L := by
  have hR : 0 < R := Nat.pos_of_mul_pos_right i.pos
  have hKL : 0 < K * L := Nat.pos_of_mul_pos_left i.pos
  have hL : 0 < L := Nat.pos_of_mul_pos_left hKL
  have hr : (i : ℕ) / (K * L) < R :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm R (K * L)))
  have hk : ((i : ℕ) % (K * L)) / L < K :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ hKL) (mul_comm K L))
  have hl : (i : ℕ) % L < L := Nat.mod_lt _ hL
  let x : Fin R × (Fin K × Fin L) :=
    (⟨(i : ℕ) / (K * L), hr⟩, ⟨((i : ℕ) % (K * L)) / L, hk⟩, ⟨(i : ℕ) % L, hl⟩)
  have hx : equivRKL L R K x = finCongr (by ring) i := by
    ext
    simp only [equivRKL, Equiv.trans_apply, Equiv.prodCongrRight_apply, finProdFinEquiv,
      Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, x]
    have h1 := Nat.div_add_mod (i : ℕ) (K * L)
    have h2 := Nat.div_add_mod ((i : ℕ) % (K * L)) L
    have h3 : (i : ℕ) % (K * L) % L = (i : ℕ) % L := Nat.mod_mod_of_dvd _ (dvd_mul_left L K)
    rw [h3] at h2
    linear_combination h1 + h2
  have hval : (shuffleLeftVertPerm L R K (finCongr (by ring) i) : ℕ) =
      ((i : ℕ) % (K * L)) / L * (R * L) + (i : ℕ) / (K * L) * L + (i : ℕ) % L := by
    rw [← hx, shuffleLeftVertPerm_eq_trans, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.trans_apply]
    simp only [swapRKLtoKRL, Equiv.coe_fn_mk, equivKRL, Equiv.trans_apply,
      Equiv.prodCongrRight_apply, finProdFinEquiv, x]
    ring
  dsimp only; rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((i : ℕ) % (K * L)) / L * (R * L) + (i : ℕ) / (K * L) * L + (i : ℕ) % L =
      (i : ℕ) % L + (((i : ℕ) % (K * L)) / L * R + (i : ℕ) / (K * L)) * L by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  · rw [show ((i : ℕ) % (K * L)) / L * (R * L) + (i : ℕ) / (K * L) * L + (i : ℕ) % L =
      ((i : ℕ) / (K * L) * L + (i : ℕ) % L) + ((i : ℕ) % (K * L)) / L * (R * L) by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith),
      show ((i : ℕ) / (K * L) * L + (i : ℕ) % L) = (i : ℕ) % L + (i : ℕ) / (K * L) * L by ring,
      Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hl, zero_add]
  · rw [show ((i : ℕ) % (K * L)) / L * (R * L) + (i : ℕ) / (K * L) * L + (i : ℕ) % L =
      ((i : ℕ) / (K * L) * L + (i : ℕ) % L) + ((i : ℕ) % (K * L)) / L * (R * L) by ring,
      Nat.add_mul_div_right _ _ (Nat.mul_pos hR hL),
      Nat.div_eq_of_lt (by nlinarith), zero_add]

private lemma permMatrixOf_mul_apply {μ : ℕ} {n : Type*} (σ : Equiv.Perm (Fin μ))
    (A : Matrix (Fin μ) n ℂ) (i : Fin μ) (j : n) :
    (permMatrixOf σ * A) i j = A (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [permMatrixOf]
  · intro k _ hk; simp [permMatrixOf, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Delay-outer `vandermondeBlock` representation of `mp3dLeftFlat`. -/
theorem mp3dLeftFlat_eq_vandermondeBlock_delay {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    mp3dLeftFlat L R K arr paths t =
      vandermondeBlock K (R * L) (mp2dLeftFlat L R arr paths)
        (fun p ↦ -2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t) := by
  ext idx p
  simp only [mp3dLeftFlat_apply, vandermondeBlock_apply, mp2dLeftFlat_apply, exp_delay_pow_eq,
    Nat.mod_mod_of_dvd _ (dvd_mul_left L R)]

/-- Horizontal-outer `vandermondeBlock` representation of `shuffleLeftHorizMat * mp3dLeftFlat`. -/
theorem shuffleLeftHorizMat_mul_mp3dLeftFlat {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    Matrix.reindex (finCongr (by ring : K * (R * L) = L * (K * R))) (Equiv.refl (Fin P))
        (shuffleLeftHorizMat L R K * mp3dLeftFlat L R K arr paths t) =
      vandermondeBlock L (K * R) (mpHorizInner R K arr paths t)
        (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength) := by
  ext i p
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    finCongr_symm, shuffleLeftHorizMat, permMatrixOf_mul_apply, mp3dLeftFlat_apply,
    vandermondeBlock_apply, mpHorizInner_apply, exp_horiz_pow_eq,
    Nat.mod_mod_of_dvd _ (dvd_mul_left R K)]
  rcases shuffleLeftHorizPerm_decomp (L := L) (R := R) (K := K) i with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]; ring

/-- Vertical-outer `vandermondeBlock` representation of `shuffleLeftVertMat * mp3dLeftFlat`. -/
theorem shuffleLeftVertMat_mul_mp3dLeftFlat {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    Matrix.reindex (finCongr (by ring : K * (R * L) = R * (K * L))) (Equiv.refl (Fin P))
        (shuffleLeftVertMat L R K * mp3dLeftFlat L R K arr paths t) =
      vandermondeBlock R (K * L) (mpVertInner L K arr paths t)
        (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) := by
  ext i p
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    finCongr_symm, shuffleLeftVertMat, permMatrixOf_mul_apply, mp3dLeftFlat_apply,
    vandermondeBlock_apply, mpVertInner_apply, exp_vert_pow_eq,
    Nat.mod_mod_of_dvd _ (dvd_mul_left L K)]
  rcases shuffleLeftVertPerm_decomp (L := L) (R := R) (K := K) i with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]; ring

/-- Doppler-outer `vandermondeBlock` representation of `mp3dDopplerLeftFlat`. -/
theorem mp3dDopplerLeftFlat_eq_vandermondeBlock_doppler {P : ℕ} (L R Q : ℕ)
    (arr : WidebandMimoArray) (paths : Fin P → PropagationPath) :
    mp3dDopplerLeftFlat L R Q arr paths =
      vandermondeBlock Q (R * L) (mp2dLeftFlat L R arr paths)
        (fun p ↦ 2 * Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) := by
  ext idx p
  simp only [mp3dDopplerLeftFlat_apply, vandermondeBlock_apply, mp2dLeftFlat_apply,
    exp_doppler_pow_eq, Nat.mod_mod_of_dvd _ (dvd_mul_left L R)]

/-- Horizontal-outer `vandermondeBlock` representation of
`shuffleLeftHorizMat * mp3dDopplerLeftFlat`. -/
theorem shuffleLeftHorizMat_mul_mp3dDopplerLeftFlat {P : ℕ} (L R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    Matrix.reindex (finCongr (by ring : Q * (R * L) = L * (Q * R))) (Equiv.refl (Fin P))
        (shuffleLeftHorizMat L R Q * mp3dDopplerLeftFlat L R Q arr paths) =
      vandermondeBlock L (Q * R) (mpDopplerHorizInner R Q arr paths)
        (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength) := by
  ext i p
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    finCongr_symm, shuffleLeftHorizMat, permMatrixOf_mul_apply, mp3dDopplerLeftFlat_apply,
    vandermondeBlock_apply, mpDopplerHorizInner_apply, exp_horiz_pow_eq,
    Nat.mod_mod_of_dvd _ (dvd_mul_left R Q)]
  rcases shuffleLeftHorizPerm_decomp (L := L) (R := R) (K := Q) i with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]; ring

/-- Vertical-outer `vandermondeBlock` representation of
`shuffleLeftVertMat * mp3dDopplerLeftFlat`. -/
theorem shuffleLeftVertMat_mul_mp3dDopplerLeftFlat {P : ℕ} (L R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    Matrix.reindex (finCongr (by ring : Q * (R * L) = R * (Q * L))) (Equiv.refl (Fin P))
        (shuffleLeftVertMat L R Q * mp3dDopplerLeftFlat L R Q arr paths) =
      vandermondeBlock R (Q * L) (mpDopplerVertInner L Q arr paths)
        (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) := by
  ext i p
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    finCongr_symm, shuffleLeftVertMat, permMatrixOf_mul_apply, mp3dDopplerLeftFlat_apply,
    vandermondeBlock_apply, mpDopplerVertInner_apply, exp_vert_pow_eq,
    Nat.mod_mod_of_dvd _ (dvd_mul_left L Q)]
  rcases shuffleLeftVertPerm_decomp (L := L) (R := R) (K := Q) i with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]; ring

/-- Subspace identity `reindex ((Qᴴ S Q) (Qᴴ E T)) = Qᴴ reindex(S E) T`. -/
theorem shuffled_subspace_eq {μ₁ μ₂ P : ℕ} (h : μ₁ = μ₂)
    (S : Matrix (Fin μ₁) (Fin μ₁) ℂ) (E : Matrix (Fin μ₁) (Fin P) ℂ)
    (T : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin μ₁) (Fin P) ℂ)
    (hU : U_s = (umpTransform μ₁)ᴴ * E * T) :
    Matrix.reindex (finCongr h) (Equiv.refl (Fin P))
        ((umpTransform μ₁)ᴴ * S * umpTransform μ₁ * U_s) =
      (umpTransform μ₂)ᴴ *
        (Matrix.reindex (finCongr h) (Equiv.refl (Fin P)) (S * E)) * T := by
  subst h
  have hQ : umpTransform μ₁ * (umpTransform μ₁)ᴴ = 1 := umpTransform_mul_conjTranspose_self μ₁
  have hreindex : ∀ (M : Matrix (Fin μ₁) (Fin P) ℂ),
      Matrix.reindex (finCongr rfl) (Equiv.refl (Fin P)) M = M := fun M ↦ by ext i p; simp
  rw [hreindex, hreindex, hU]
  calc
    (umpTransform μ₁)ᴴ * S * umpTransform μ₁ * ((umpTransform μ₁)ᴴ * E * T)
        = (umpTransform μ₁)ᴴ * S * (umpTransform μ₁ * (umpTransform μ₁)ᴴ) * E * T := by
          simp only [Matrix.mul_assoc]
    _ = (umpTransform μ₁)ᴴ * (S * E) * T := by
          rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Papers.arxiv_2208_01935
