module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.Substructures

/-!
# Structural Characterization of `SP` Mixed Graphs and Singularity of `L(M_G)`

Formalizes Lemma 2.9, Theorem 2.10, and Theorem 2.11 of `arXiv:2207.07214`:

1. **Lemma 2.9 (`walk_sub_mod_six_eq_zero_of_isSP`)**: in an `SP` mixed graph, every walk between
   two vertices in the same partition class satisfies `a - b ≡ 0 (mod 6)`.
2. **Theorem 2.10 (`isSP_iff_forall_cycle_phi4`)**: a mixed graph is `SP` if and only if all of
   its mixed cycles belong to `Φ₄`.
3. **Theorem 2.11 (`isSP_iff_det_hermitianLapSecond_eq_zero`)**: a finite connected mixed graph
   is `SP` if and only if its Hermitian Laplacian matrix of the second kind `L(M_G)` is singular,
   proved directly via the nullspace characterization `L *ᵥ ξ = 0 ↔ Sᴴ *ᵥ ξ = 0`.

## Main declarations

- `walk_zmod6_eq_of_isSP`, `walk_sub_mod_six_eq_zero_of_isSP` (Lemma 2.9)
- `isSP_iff_forall_cycle_phi4` (Theorem 2.10)
- `hermitianLapSecond_mulVec_eq_zero_iff`, `det_hermitianLapSecond_eq_zero_of_isSP`,
  `isSP_of_det_hermitianLapSecond_eq_zero`, `isSP_iff_det_hermitianLapSecond_eq_zero`
  (Theorem 2.11)

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Lemma 2.9 (lines 402–404): `walk_sub_mod_six_eq_zero_of_isSP`.
  - Theorem 2.10 (lines 406–442): `isSP_iff_forall_cycle_phi4`.
  - Theorem 2.11 (lines 446–467): `isSP_iff_det_hermitianLapSecond_eq_zero`.

## Formalization Notes

None for the results in this module; the connectedness hypothesis in Theorem 2.11 reflects the
paper's standing assumption (Section 1, line 48).
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Lemma 2.9 and Theorem 2.10: Walks and Cycles in `SP` Mixed Graphs -/

section Lemma29AndTheorem210

variable {V : Type*}

/-- Along any walk `p` from `u` to `v` in an `SP` mixed graph with partition map `f : V → ZMod 6`,
the color difference `f v - f u` equals `(a - b : ZMod 6)`. -/
theorem walk_zmod6_eq_of_isSP (X : MixedGraph V) [DecidableRel X.arc]
    {f : V → ZMod 6} (hdig : ∀ ⦃x y : V⦄, X.digon.Adj x y → f x = f y)
    (harc : ∀ ⦃x y : V⦄, X.arc x y → f y = f x + 1)
    {u v : V} (p : X.underlyingGraph.Walk u v) :
    f v - f u = (((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) : ZMod 6) := by
  induction p with
  | nil => simp
  | @cons x y z hadj q ih =>
    simp only [walkForwardCount_cons, walkBackwardCount_cons]
    rcases hadj with hd | ha | ha'
    · have hxy : f x = f y := hdig hd
      simp only [X.disjoint_digon_arc hd, X.disjoint_digon_arc_symm hd, ↓reduceIte, zero_add]
      rw [hxy, ih]
    · have hxy : f y = f x + 1 := harc ha
      simp only [ha, X.arc_asymm ha, ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one,
        Int.cast_add, Int.cast_one]
      have : f z - f x = 1 + (f z - f y) := by rw [hxy]; ring
      rw [this, ih]; ring
    · have hxy : f x = f y + 1 := harc ha'
      simp only [ha', X.arc_asymm ha', ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one,
        Int.cast_add, Int.cast_one]
      have : f z - f x = (f z - f y) - 1 := by rw [hxy]; ring
      rw [this, ih]; ring

/-- **Lemma 2.9** (lines 402–404): in an `SP` mixed graph with partition map `f : V → ZMod 6`,
any walk connecting two vertices `u, v` in the same part (`f u = f v`) satisfies
`(a - b) % 6 = 0`. -/
theorem walk_sub_mod_six_eq_zero_of_isSP (X : MixedGraph V) [DecidableRel X.arc]
    {f : V → ZMod 6} (hdig : ∀ ⦃x y : V⦄, X.digon.Adj x y → f x = f y)
    (harc : ∀ ⦃x y : V⦄, X.arc x y → f y = f x + 1)
    {u v : V} (huv : f u = f v) (p : X.underlyingGraph.Walk u v) :
    ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) % 6 = 0 := by
  have hz := walk_zmod6_eq_of_isSP X hdig harc p
  rw [huv, sub_self] at hz
  have hz' :
      Int.cast ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) = (0 : ZMod 6) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hz.symm
  have hdvd : ((6 : ℕ) : ℤ) ∣ ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp hz'
  exact Int.emod_eq_zero_of_dvd hdvd

private def stepZMod6 (X : MixedGraph V) [DecidableRel X.arc] (u v : V) :
    Multiplicative (ZMod 6) :=
  if X.arc u v then Multiplicative.ofAdd (1 : ZMod 6)
  else if X.arc v u then Multiplicative.ofAdd (-1 : ZMod 6)
  else Multiplicative.ofAdd (0 : ZMod 6)

private lemma stepZMod6_mul_swap (X : MixedGraph V) [DecidableRel X.arc] ⦃u v : V⦄
    (h : X.underlyingGraph.Adj u v) :
    stepZMod6 X u v * stepZMod6 X v u = 1 := by
  unfold stepZMod6
  rcases h with hd | ha | ha'
  · simp [X.disjoint_digon_arc hd, X.disjoint_digon_arc_symm hd]
  · simp [ha, X.arc_asymm ha]
  · simp [ha', X.arc_asymm ha']

private lemma walkProd_stepZMod6 (X : MixedGraph V) [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u v) :
    X.underlyingGraph.walkProd (stepZMod6 X) p =
      Multiplicative.ofAdd
        (((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) : ZMod 6) := by
  induction p with
  | nil => simp
  | @cons x y _ hadj q ih =>
    rw [SimpleGraph.walkProd_cons, ih]
    simp only [walkForwardCount_cons, walkBackwardCount_cons, stepZMod6]
    rcases hadj with hd | ha | ha'
    · simp [X.disjoint_digon_arc hd, X.disjoint_digon_arc_symm hd]
    · simp only [ha, X.arc_asymm ha, ↓reduceIte, zero_add, ← ofAdd_add, Nat.cast_add,
        Nat.cast_one, Int.cast_add, Int.cast_one]
      congr 1; ring
    · simp only [ha', X.arc_asymm ha', ↓reduceIte, zero_add, ← ofAdd_add, Nat.cast_add,
        Nat.cast_one, Int.cast_add, Int.cast_one]
      congr 1; ring

/-- **Theorem 2.10** (lines 406–442): a mixed graph `X` has property `SP` if and only if every
mixed cycle in `X` belongs to `Φ₄`. -/
theorem isSP_iff_forall_cycle_phi4 (X : MixedGraph V) [DecidableRel X.arc] :
    IsSP X ↔
      ∀ ⦃u : V⦄ (p : X.underlyingGraph.Walk u u), p.IsCycle → walkPhiClass X p = .phi4 := by
  rw [isSP_iff]
  constructor
  · rintro ⟨f, hdig, harc⟩ u p _
    rw [walkPhiClass_def, phiClassOfDiff_eq_phi4_iff]
    exact walk_sub_mod_six_eq_zero_of_isSP X hdig harc rfl p
  · intro hcyc
    have h1 : ∀ ⦃u : V⦄ (p : X.underlyingGraph.Walk u u),
        p.IsCycle → X.underlyingGraph.walkProd (stepZMod6 X) p = 1 := by
      intro u p hp
      rw [walkProd_stepZMod6]
      have hphi : walkPhiClass X p = .phi4 := hcyc p hp
      rw [walkPhiClass_def, phiClassOfDiff_eq_phi4_iff] at hphi
      have hz :
          Int.cast ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) = (0 : ZMod 6) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mpr (Int.dvd_of_emod_eq_zero hphi)
      rw [Int.cast_sub] at hz
      rw [hz]; rfl
    obtain ⟨s, _, hs⟩ :=
      SimpleGraph.exists_walkProd_potential_of_forall_isCycle (stepZMod6_mul_swap X) h1
    refine ⟨fun v ↦ Multiplicative.toAdd (s v), fun u v hd ↦ ?_, fun u v ha ↦ ?_⟩
    · have hsv := hs (X.adj_underlyingGraph_of_digon hd)
      have hstep : stepZMod6 X u v = 1 := by
        simp [stepZMod6, X.disjoint_digon_arc hd, X.disjoint_digon_arc_symm hd]
      rw [hstep, mul_one] at hsv
      exact (congrArg Multiplicative.toAdd hsv).symm
    · have hsv := hs (X.adj_underlyingGraph_of_arc ha)
      have hstep : stepZMod6 X u v = Multiplicative.ofAdd (1 : ZMod 6) := by
        simp [stepZMod6, ha]
      rw [hstep] at hsv
      simpa using congrArg Multiplicative.toAdd hsv

end Lemma29AndTheorem210

/-! ### 2. Theorem 2.11: Direct Eigenvector Characterization of `L(M_G)` Singularity -/

section Theorem211

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma star_omega2_zmod6_step (a : ZMod 6) :
    star omega2 * (star omega2) ^ a.val = (star omega2) ^ (a + 1).val := by
  have hlt : a.val < 6 := a.val_lt
  have hval : (a + 1).val = (a.val + 1) % 6 := ZMod.val_add a 1
  rw [hval]
  by_cases h5 : a.val = 5
  · rw [h5]; norm_num
    calc star omega2 * (star omega2) ^ 5 = (star omega2) ^ 6 := by ring
      _ = 1 := star_omega2_pow_six
  · have hmod : (a.val + 1) % 6 = a.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, pow_succ']

private lemma star_omega2_zmod6_injective :
    Function.Injective (fun a : ZMod 6 ↦ (star omega2) ^ a.val) := by
  intro a b hab
  dsimp only at hab
  have h1 : (star omega2) ^ ((a.val : ℤ) - (b.val : ℤ)) = 1 := by
    rw [zpow_sub₀ star_omega2_ne_zero, zpow_natCast, zpow_natCast, hab,
      div_self (pow_ne_zero _ star_omega2_ne_zero)]
  rw [star_omega2_zpow, omega2_zpow_eq_one_iff] at h1
  have ha := a.val_lt
  have hb := b.val_lt
  have hveq : a.val = b.val := by omega
  exact ZMod.val_injective 6 hveq

private lemma dotProduct_star_mulVec_eq_sum_norm_sq (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (o : DigonOrientation X) (ξ : V → ℂ) :
    dotProduct (star ξ) (hermitianLapSecond X *ᵥ ξ) =
      ∑ e : X.underlyingGraph.edgeFinset,
        ((‖((incidenceS X o)ᴴ *ᵥ ξ) e‖ ^ 2 : ℝ) : ℂ) := by
  rw [← incidenceS_mul_conjTranspose X o, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hvec : star ξ ᵥ* incidenceS X o = star ((incidenceS X o)ᴴ *ᵥ ξ) := by
    ext e
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
      Matrix.conjTranspose_apply, star_star, mul_comm]
  rw [hvec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- Nullspace characterization for `L(M_G)` (Theorem 2.11, line 448): `L(M_G) *ᵥ ξ = 0` iff
`S(M_G)ᴴ *ᵥ ξ = 0`, iff `ξ v = ξ u` on every digon `u ↔ v` and `ξ v = star omega2 * ξ u` on
every directed arc `u → v`. -/
theorem hermitianLapSecond_mulVec_eq_zero_iff (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (ξ : V → ℂ) :
    hermitianLapSecond X *ᵥ ξ = 0 ↔
      (∀ ⦃u v : V⦄, X.digon.Adj u v → ξ v = ξ u) ∧
      (∀ ⦃u v : V⦄, X.arc u v → ξ v = star omega2 * ξ u) := by
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  have hS_iff : hermitianLapSecond X *ᵥ ξ = 0 ↔ (incidenceS X o)ᴴ *ᵥ ξ = 0 := by
    constructor
    · intro hL
      have hsum := dotProduct_star_mulVec_eq_sum_norm_sq X o ξ
      rw [hL, dotProduct_zero] at hsum
      have hreal : ∑ e : X.underlyingGraph.edgeFinset, ‖((incidenceS X o)ᴴ *ᵥ ξ) e‖ ^ 2 = 0 := by
        exact_mod_cast hsum.symm
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hreal
      ext e
      have he := hreal e (Finset.mem_univ e)
      rw [sq_eq_zero_iff, norm_eq_zero] at he
      exact he
    · intro hS
      rw [← incidenceS_mul_conjTranspose X o, ← Matrix.mulVec_mulVec, hS, Matrix.mulVec_zero]
  rw [hS_iff]
  have hcol : ∀ (u v : V) (e : X.underlyingGraph.edgeFinset), e.1 = s(u, v) →
      ((incidenceS X o)ᴴ *ᵥ ξ) e =
        star (incidenceSEntry X o u s(u, v)) * ξ u +
        star (incidenceSEntry X o v s(u, v)) * ξ v := by
    intro u v e he
    have huv : u ≠ v := X.underlyingGraph.ne_of_adj (by
      have := SimpleGraph.mem_edgeFinset.mp e.2; rwa [he] at this)
    rw [Matrix.mulVec, dotProduct]
    have hsupp : ∀ w : V, w ∉ ({u, v} : Finset V) →
        (incidenceS X o)ᴴ e w * ξ w = 0 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hnot : w ∉ e.1 := by rw [he, Sym2.mem_iff]; push Not; exact hw
      simp [Matrix.conjTranspose_apply, incidenceSEntry_of_notMem X o hnot]
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun w _ hw ↦ hsupp w hw),
      Finset.sum_pair huv]
    simp [Matrix.conjTranspose_apply, he]
  constructor
  · intro hS
    refine ⟨fun u v hd ↦ ?_, fun u v ha ↦ ?_⟩
    · let e : X.underlyingGraph.edgeFinset :=
        ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (X.adj_underlyingGraph_of_digon hd)⟩
      have he0 : ((incidenceS X o)ᴴ *ᵥ ξ) e = 0 := congrFun hS e
      rw [hcol u v e rfl] at he0
      rcases (o.digon_iff).mp hd with hdir | hdir
      · rw [incidenceSEntry_digon_left X o hdir, incidenceSEntry_digon_right X o hdir] at he0
        simp only [star_one, star_neg, one_mul, neg_mul] at he0
        linear_combination -he0
      · rw [Sym2.eq_swap, incidenceSEntry_digon_right X o hdir,
          incidenceSEntry_digon_left X o hdir] at he0
        simp only [star_one, star_neg, one_mul, neg_mul] at he0
        linear_combination he0
    · let e : X.underlyingGraph.edgeFinset :=
        ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (X.adj_underlyingGraph_of_arc ha)⟩
      have he0 : ((incidenceS X o)ᴴ *ᵥ ξ) e = 0 := congrFun hS e
      rw [hcol u v e rfl, incidenceSEntry_arc_left X o ha,
        incidenceSEntry_arc_right X o ha] at he0
      simp only [star_one, star_neg, star_star, one_mul, neg_mul] at he0
      have h1 : ξ u = omega2 * ξ v := by linear_combination he0
      calc ξ v = (star omega2 * omega2) * ξ v := by rw [star_mul_omega2, one_mul]
        _ = star omega2 * (omega2 * ξ v) := by ring
        _ = star omega2 * ξ u := by rw [← h1]
  · rintro ⟨hdig, harc⟩
    ext e
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      let e : X.underlyingGraph.edgeFinset := ⟨s(u, v), heMem⟩
      change ((incidenceS X o)ᴴ *ᵥ ξ) e = 0
      rw [hcol u v e rfl]
      have hadj : X.underlyingGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp heMem
      rcases hadj with hd | ha | ha'
      · rcases (o.digon_iff).mp hd with hdir | hdir
        · rw [incidenceSEntry_digon_left X o hdir, incidenceSEntry_digon_right X o hdir, hdig hd]
          simp
        · rw [Sym2.eq_swap, incidenceSEntry_digon_right X o hdir,
            incidenceSEntry_digon_left X o hdir, hdig hd]
          simp
      · rw [incidenceSEntry_arc_left X o ha, incidenceSEntry_arc_right X o ha, harc ha]
        simp only [star_one, star_neg, star_star, one_mul, neg_mul]
        calc ξ u + -(omega2 * (star omega2 * ξ u))
            = ξ u - (omega2 * star omega2) * ξ u := by ring
          _ = 0 := by rw [omega2_mul_star]; ring
      · rw [Sym2.eq_swap, incidenceSEntry_arc_right X o ha', incidenceSEntry_arc_left X o ha',
          harc ha']
        simp only [star_one, star_neg, star_star, one_mul, neg_mul]
        calc -(omega2 * (star omega2 * ξ v)) + ξ v
            = -(omega2 * star omega2) * ξ v + ξ v := by ring
          _ = 0 := by rw [omega2_mul_star]; ring

/-- If a nonempty finite mixed graph `X` is `SP`, then `hermitianLapSecond X` is singular
(converse direction of Theorem 2.11, lines 461–467). -/
theorem det_hermitianLapSecond_eq_zero_of_isSP [Nonempty V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hSP : IsSP X) :
    (hermitianLapSecond X).det = 0 := by
  obtain ⟨f, hdig, harc⟩ := (isSP_iff X).mp hSP
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun v ↦ (star omega2) ^ (f v).val, ?_, ?_⟩
  · intro hzero
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h0 : (star omega2) ^ (f v₀).val = 0 := congrFun hzero v₀
    exact pow_ne_zero _ star_omega2_ne_zero h0
  · rw [hermitianLapSecond_mulVec_eq_zero_iff]
    refine ⟨fun u v hd ↦ by rw [hdig hd], fun u v ha ↦ ?_⟩
    rw [harc ha, star_omega2_zmod6_step]

/-- If `X` is a finite connected mixed graph and `hermitianLapSecond X` is singular, then `X` is
`SP` (forward direction of Theorem 2.11, lines 448–459). -/
theorem isSP_of_det_hermitianLapSecond_eq_zero (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hconn : X.underlyingGraph.Connected) (hdet : (hermitianLapSecond X).det = 0) :
    IsSP X := by
  obtain ⟨ξ, hξne, hLξ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨hdig, harc⟩ := (hermitianLapSecond_mulVec_eq_zero_iff X ξ).mp hLξ
  have hv₀ : ∃ v₀ : V, ξ v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hξne (funext hall)
  obtain ⟨v₀, hξ₀⟩ := hv₀
  have hwalk : ∀ ⦃u v : V⦄ (p : X.underlyingGraph.Walk u v),
      ∃ k : ZMod 6, ξ v = (star omega2) ^ k.val * ξ u := by
    intro u v p
    induction p with
    | nil => exact ⟨0, by simp⟩
    | @cons x y z hadj q ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hadj with hd | ha | ha'
      · exact ⟨k, by rw [hk, hdig hd]⟩
      · refine ⟨k + 1, ?_⟩
        rw [hk, harc ha]
        calc (star omega2) ^ k.val * (star omega2 * ξ x)
            = (star omega2 * (star omega2) ^ k.val) * ξ x := by ring
          _ = (star omega2) ^ (k + 1).val * ξ x := by rw [star_omega2_zmod6_step]
      · refine ⟨k - 1, ?_⟩
        have hstep : ξ x = star omega2 * ξ y := harc ha'
        have hmul : star omega2 * (star omega2) ^ (k - 1).val = (star omega2) ^ k.val := by
          simpa using star_omega2_zmod6_step (k - 1)
        rw [hk, hstep]
        calc (star omega2) ^ k.val * ξ y
            = (star omega2 * (star omega2) ^ (k - 1).val) * ξ y := by rw [← hmul]
          _ = (star omega2) ^ (k - 1).val * (star omega2 * ξ y) := by ring
  have hex : ∀ v : V, ∃ k : ZMod 6, ξ v = (star omega2) ^ k.val * ξ v₀ := fun v ↦
    hwalk (hconn v₀ v).some
  choose f hf using hex
  rw [isSP_iff]
  refine ⟨f, fun u v hd ↦ ?_, fun u v ha ↦ ?_⟩
  · apply star_omega2_zmod6_injective
    apply mul_right_cancel₀ hξ₀
    rw [← hf u, ← hf v, hdig hd]
  · apply star_omega2_zmod6_injective
    apply mul_right_cancel₀ hξ₀
    rw [← hf v, harc ha, hf u, ← mul_assoc, star_omega2_zmod6_step]

/-- **Theorem 2.11** (lines 446–467): a finite connected mixed graph `X` is `SP` if and only if
its Hermitian Laplacian matrix of the second kind `L(M_G)` is singular. -/
theorem isSP_iff_det_hermitianLapSecond_eq_zero (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hconn : X.underlyingGraph.Connected) :
    IsSP X ↔ (hermitianLapSecond X).det = 0 :=
  have _ : Nonempty V := hconn.nonempty
  ⟨det_hermitianLapSecond_eq_zero_of_isSP X, isSP_of_det_hermitianLapSecond_eq_zero X hconn⟩

end Theorem211

end Papers.arxiv_2207_07214
