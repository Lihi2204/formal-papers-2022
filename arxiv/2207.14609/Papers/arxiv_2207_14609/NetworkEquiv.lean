module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14609.NetworkDefs

/-!
# Recursive Subnetwork Peeling and Low-Depth Space Equivalences

This module establishes the recursive penultimate-layer subnetwork decomposition
(`SourceReLUNetwork.subnetwork`, `SourceReLUNetwork.eval_succ`) of Plonka, Riebe, and Kolomoitsev
(`arXiv:2207.14609`, `\label{Lrec}` and `\label{flkl}`) and proves the exact set-level
identifications between the general $(m+1)$-layer `deepSpace` and the explicit low-depth spaces at
$L = 2, 3, 4$ (`deepSpace_one`, `deepSpace_two`, `deepSpace_three`).

## Main declarations

* `Papers.arxiv_2207_14609.SourceReLUNetwork.subnetwork`
* `Papers.arxiv_2207_14609.SourceReLUNetwork.eval_succ`
* `Papers.arxiv_2207_14609.deepSpace_one`, `Papers.arxiv_2207_14609.deepSpace_two`,
  `Papers.arxiv_2207_14609.deepSpace_three`

## Source correspondence

* `Relu_spline.tex`, lines 246–250, 330–339, 953–981, 1125, 1357–1366: Equations `\label{lone}`,
  `\label{twol3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix

/-! ### Recursive Penultimate Subnetwork Peeling -/

private lemma preActivation_congr {m : ℕ} {n : Fin m → ℕ} (net : SourceReLUNetwork n) (t : ℝ)
    {a b : Fin (m + 2)} (hab : a = b) (r : Fin (netWidth n a)) :
    net.preActivation t a r = net.preActivation t b (r.cast (congrArg (netWidth n) hab)) := by
  subst hab
  rfl

private lemma fin_cast_heq {a b : ℕ} (h : a = b) (x : Fin a) : x.cast h ≍ x := by
  subst h
  rfl

private lemma netWidth_init_castSucc {k : ℕ} (n : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    netWidth (Fin.init n) i.castSucc = netWidth n i.castSucc.castSucc := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change netWidth (Fin.init n) j.castSucc.succ = netWidth n j.castSucc.castSucc.succ
    rw [netWidth_hidden, netWidth_hidden, Fin.init]

/-- Extraction of the $j$-th scalar subnetwork $f_{L-1,j} \in \mathcal{Y}_{n_1,\ldots,n_k}$ at the
penultimate hidden layer of a $(k+2)$-layer network. -/
def SourceReLUNetwork.subnetwork {k : ℕ} {n : Fin (k + 1) → ℕ}
    (net : SourceReLUNetwork n) (j : Fin (n (Fin.last k))) :
    SourceReLUNetwork (Fin.init n) where
  weight i :=
    if hi : i.val < k then
      have hrow : netWidth (Fin.init n) i.succ = netWidth n i.castSucc.succ := by
        let r : Fin k := ⟨i.val, hi⟩
        have hir : i = r.castSucc := rfl
        rw [hir, netWidth_hidden, netWidth_hidden, Fin.init]
      have hcol := netWidth_init_castSucc n i
      Matrix.of fun r c ↦ net.weight i.castSucc (r.cast hrow) (c.cast hcol)
    else
      have hik : i = Fin.last k := by
        ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      have hrow : n (Fin.last k) = netWidth n (Fin.last k).castSucc.succ :=
        (netWidth_hidden n (Fin.last k)).symm
      have hcol : netWidth (Fin.init n) i.castSucc =
          netWidth n (Fin.last k).castSucc.castSucc := by
        rw [hik, netWidth_init_castSucc]
      Matrix.of fun _ c ↦ net.weight (Fin.last k).castSucc (j.cast hrow) (c.cast hcol)
  bias i :=
    if hi : i.val < k then
      have hrow : netWidth (Fin.init n) i.succ = netWidth n i.castSucc.succ := by
        let r : Fin k := ⟨i.val, hi⟩
        have hir : i = r.castSucc := rfl
        rw [hir, netWidth_hidden, netWidth_hidden, Fin.init]
      fun r ↦ net.bias i.castSucc (r.cast hrow)
    else
      have hrow : n (Fin.last k) = netWidth n (Fin.last k).castSucc.succ :=
        (netWidth_hidden n (Fin.last k)).symm
      fun _ ↦ net.bias (Fin.last k).castSucc (j.cast hrow)
  source r :=
    if hr : r.val + 1 < k then
      have hrow : netWidth (Fin.init n) r.succ.succ = netWidth n r.castSucc.succ.succ := by
        let q : Fin k := ⟨r.val + 1, hr⟩
        let q' : Fin (k + 1) := ⟨r.val + 1, by omega⟩
        have h1 : r.succ.succ = q.castSucc.succ := by ext; simp [q]
        have h2 : r.castSucc.succ.succ = q'.castSucc.succ := by ext; simp [q']
        rw [h1, h2, netWidth_hidden, netWidth_hidden]
        rfl
      fun u ↦ net.source r.castSucc (u.cast hrow)
    else
      have hidx : r.castSucc.succ.succ = (Fin.last k).castSucc.succ := by
        ext
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        omega
      have hrow : n (Fin.last k) = netWidth n r.castSucc.succ.succ := by
        rw [hidx, netWidth_hidden]
      fun _ ↦ net.source r.castSucc (j.cast hrow)

/-- Recursive output decomposition: for a network with $k + 1$ hidden layers
($k \ge 1$), its output is an affine combination of ReLU activations of the $n_{k+1}$ penultimate
subnetworks in $\mathcal{Y}_{n_1,\ldots,n_k}$. -/
theorem SourceReLUNetwork.eval_succ {k : ℕ} (hk : 1 ≤ k) {n : Fin (k + 1) → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) :
    let hlastW : n (Fin.last k) = netWidth n (Fin.last k).castSucc.succ :=
      (netWidth_hidden n (Fin.last k)).symm
    let houtW : 1 = netWidth n (Fin.last (k + 2)) := (netWidth_last n).symm
    net.eval t =
      t * net.source (Fin.last k) ((0 : Fin 1).cast houtW) +
        net.bias (Fin.last (k + 1)) ((0 : Fin 1).cast houtW) +
        ∑ j : Fin (n (Fin.last k)),
          net.weight (Fin.last (k + 1)) ((0 : Fin 1).cast houtW) (j.cast hlastW) *
            relu ((net.subnetwork j).eval t) := by
  have hprefix : ∀ (i : Fin (k + 1)) (j : Fin (n (Fin.last k)))
      (r : Fin (netWidth (Fin.init n) i.castSucc)),
      (net.subnetwork j).preActivation t i.castSucc r =
        net.preActivation t i.castSucc.castSucc (r.cast (netWidth_init_castSucc n i)) := by
    intro i
    refine Fin.induction ?_ ?_ i
    · intro j r
      change (net.subnetwork j).preActivation t 0 r = net.preActivation t 0 _
      simp
    · intro p ih j r
      by_cases hp0 : p.val = 0
      · have hpz : p = ⟨0, hk⟩ := Fin.ext hp0
        subst hpz
        have h1 : (⟨0, hk⟩ : Fin k).succ.castSucc = (0 : Fin (k + 1)).succ := rfl
        have h2 : (⟨0, hk⟩ : Fin k).succ.castSucc.castSucc = (0 : Fin (k + 2)).succ := rfl
        rw [preActivation_congr _ t h1, preActivation_congr _ t h2,
          SourceReLUNetwork.preActivation_first_apply, SourceReLUNetwork.preActivation_first_apply]
        have hlt : (0 : Fin (k + 1)).val < k := by simp; omega
        simp only [SourceReLUNetwork.subnetwork, hlt, ↓reduceDIte, Matrix.of_apply]
        rfl
      · let q : Fin k := ⟨p.val - 1, by omega⟩
        have h1 : p.succ.castSucc = q.succ.succ := by
          ext; simp only [Fin.val_castSucc, Fin.val_succ, q]; omega
        have h2 : p.succ.castSucc.castSucc = q.castSucc.succ.succ := by
          ext; simp only [Fin.val_castSucc, Fin.val_succ, q]; omega
        rw [preActivation_congr _ t h1, preActivation_congr _ t h2,
          SourceReLUNetwork.preActivation_succ_succ_apply,
          SourceReLUNetwork.preActivation_succ_succ_apply]
        have hqlt : q.succ.val < k := by simp only [Fin.val_succ, q]; omega
        have hqsrc : q.val + 1 < k := by simp only [q]; omega
        have hc1 : q.castSucc.succ = p.castSucc.castSucc := by
          ext; simp only [Fin.val_castSucc, Fin.val_succ, q]; omega
        have hc2 : q.castSucc.castSucc.succ = p.castSucc.castSucc.castSucc := by
          ext; simp only [Fin.val_castSucc, Fin.val_succ, q]; omega
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hw : (net.subnetwork j).weight q.succ
                (r.cast (congrArg (netWidth (Fin.init n)) h1))
                (c.cast (netWidth_hidden (Fin.init n) q).symm) =
                net.weight q.castSucc.succ
                  ((r.cast (netWidth_init_castSucc n p.succ)).cast
                    (congrArg (netWidth n) h2))
                  (c.cast (netWidth_hidden n q.castSucc).symm) := by
              simp only [SourceReLUNetwork.subnetwork, hqlt, ↓reduceDIte, Matrix.of_apply]
              congr 1
            rw [hw]
            congr 2
            have hp_ih := ih j ((c.cast (netWidth_hidden (Fin.init n) q).symm).cast
              (congrArg (netWidth (Fin.init n)) hc1))
            rw [← preActivation_congr _ t hc1] at hp_ih
            rw [hp_ih, preActivation_congr _ t hc2.symm]
            congr 1
          · congr 1
            simp only [SourceReLUNetwork.subnetwork, hqsrc, ↓reduceDIte]
            congr 1
        · simp only [SourceReLUNetwork.subnetwork, hqlt, ↓reduceDIte]
          congr 1
  have hsub : ∀ j : Fin (n (Fin.last k)),
      (net.subnetwork j).eval t =
        net.preActivation t (Fin.last k).castSucc.succ
          (j.cast (netWidth_hidden n (Fin.last k)).symm) := by
    intro j
    let rlast : Fin k := ⟨k - 1, by omega⟩
    have hlast1 : Fin.last (k + 1) = rlast.succ.succ := by
      ext; simp only [Fin.val_last, Fin.val_succ, rlast]; omega
    have hlast2 : (Fin.last k).castSucc.succ = rlast.castSucc.succ.succ := by
      ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, rlast]; omega
    rw [SourceReLUNetwork.eval_def, preActivation_congr _ t hlast1,
      preActivation_congr _ t hlast2, SourceReLUNetwork.preActivation_succ_succ_apply,
      SourceReLUNetwork.preActivation_succ_succ_apply]
    have hnlt : ¬ (rlast.succ.val < k) := by simp [rlast]; omega
    have hnlt_src : ¬ (rlast.val + 1 < k) := by simp [rlast]; omega
    have hrlast_eq : rlast.castSucc.succ = (Fin.last k).castSucc := by
      ext; simp [rlast]; omega
    have hc1 : rlast.castSucc.succ = (Fin.last k).castSucc := hrlast_eq
    have hc2 : rlast.castSucc.castSucc.succ = (Fin.last k).castSucc.castSucc := by
      ext; simp [rlast]; omega
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hw : (net.subnetwork j).weight rlast.succ
            (((0 : Fin 1).cast (netWidth_last (Fin.init n)).symm).cast
              (congrArg (netWidth (Fin.init n)) hlast1))
            (c.cast (netWidth_hidden (Fin.init n) rlast).symm) =
            net.weight rlast.castSucc.succ
              ((j.cast (netWidth_hidden n (Fin.last k)).symm).cast
                (congrArg (netWidth n) hlast2))
              (c.cast (netWidth_hidden n rlast.castSucc).symm) := by
          simp only [SourceReLUNetwork.subnetwork, hnlt, ↓reduceDIte, Matrix.of_apply]
          congr 1
          · exact hrlast_eq.symm
          · exact (fin_cast_heq _ _).trans
              ((fin_cast_heq _ _).symm.trans (fin_cast_heq _ _).symm)
          · exact (fin_cast_heq _ _).trans
              ((fin_cast_heq _ _).trans (fin_cast_heq _ _).symm)
        rw [hw]
        congr 2
        have hp := hprefix (Fin.last k) j
          ((c.cast (netWidth_hidden (Fin.init n) rlast).symm).cast
            (congrArg (netWidth (Fin.init n)) hc1))
        rw [← preActivation_congr _ t hc1] at hp
        rw [hp, preActivation_congr _ t hc2.symm]
        congr 1
      · congr 1
        simp only [SourceReLUNetwork.subnetwork, hnlt_src, ↓reduceDIte]
        congr 1
    · simp only [SourceReLUNetwork.subnetwork, hnlt, ↓reduceDIte]
      congr 1
      · exact hrlast_eq.symm
      · exact (fin_cast_heq _ _).trans
          ((fin_cast_heq _ _).symm.trans (fin_cast_heq _ _).symm)
  have htop : Fin.last (k + 2) = (Fin.last k).succ.succ := rfl
  rw [SourceReLUNetwork.eval_def, preActivation_congr _ t htop,
    SourceReLUNetwork.preActivation_succ_succ_apply]
  have hsum : (∑ c : Fin (n (Fin.last k)),
      net.weight (Fin.last k).succ
        (((0 : Fin 1).cast (netWidth_last n).symm).cast (congrArg (netWidth n) htop))
        (c.cast (netWidth_hidden n (Fin.last k)).symm) *
        relu (net.preActivation t (Fin.last k).castSucc.succ
          (c.cast (netWidth_hidden n (Fin.last k)).symm))) =
      ∑ j : Fin (n (Fin.last k)),
        net.weight (Fin.last (k + 1)) ((0 : Fin 1).cast (netWidth_last n).symm)
          (j.cast (netWidth_hidden n (Fin.last k)).symm) *
          relu ((net.subnetwork j).eval t) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsub]
    rfl
  rw [hsum]
  change _ + net.source (Fin.last k) ((0 : Fin 1).cast (netWidth_last n).symm) * t +
    net.bias (Fin.last (k + 1)) ((0 : Fin 1).cast (netWidth_last n).symm) = _
  ring

/-! ### Equivalences at $L = 2, 3, 4$ (`deepSpace_one`, `deepSpace_two`, `deepSpace_three`) -/


private lemma fin_cast_symm_self {a b : ℕ} (h : a = b) (x : Fin b) :
    (x.cast h.symm).cast h = x := by
  ext; simp

private lemma preActivation_succ_succ_apply_eq {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) (j : Fin m) {w : ℕ}
    (hw : netWidth n j.castSucc.succ = w) (r : Fin (netWidth n j.succ.succ)) :
    net.preActivation t j.succ.succ r =
      (∑ k : Fin w,
        net.weight j.succ r (k.cast hw.symm) *
          relu (net.preActivation t j.castSucc.succ (k.cast hw.symm))) +
        net.source j r * t + net.bias j.succ r := by
  have hnw : n j = w := (netWidth_hidden n j).symm.trans hw
  subst hnw
  exact net.preActivation_succ_succ_apply t j r

/-- Equivalence of the general $(m+1)$-layer space at $m = 1$ ($L = 2$) with `shallowSpace`. -/
@[simp]
theorem deepSpace_one (n₁ : ℕ) :
    deepSpace ![n₁] = shallowSpace n₁ := by
  ext f
  simp only [mem_deepSpace_iff, mem_shallowSpace_iff]
  have hw1 : netWidth ![n₁] (0 : Fin 1).castSucc.succ = n₁ := netWidth_hidden ![n₁] 0
  let z₀ : Fin (netWidth ![n₁] 0) := (0 : Fin 1).cast (netWidth_zero ![n₁]).symm
  let z₂ : Fin (netWidth ![n₁] (Fin.last 2)) := (0 : Fin 1).cast (netWidth_last ![n₁]).symm
  constructor
  · rintro ⟨net, rfl⟩
    refine ⟨net.source 0 z₂, net.bias (0 : Fin 1).succ z₂,
      fun j ↦ net.weight 0 (j.cast hw1.symm) z₀,
      fun j ↦ net.weight (0 : Fin 1).succ z₂ (j.cast hw1.symm),
      fun j ↦ net.bias 0 (j.cast hw1.symm), ?_⟩
    ext t
    rw [SourceReLUNetwork.eval_def]
    change net.preActivation t (0 : Fin 1).succ.succ z₂ = _
    rw [preActivation_succ_succ_apply_eq net t 0 hw1 z₂, shallowEval_apply]
    have hsum : (∑ k : Fin n₁,
        net.weight (0 : Fin 1).succ z₂ (k.cast hw1.symm) *
          relu (net.preActivation t (0 : Fin 1).castSucc.succ (k.cast hw1.symm))) =
        ∑ k : Fin n₁,
          net.weight (0 : Fin 1).succ z₂ (k.cast hw1.symm) *
            relu (net.weight 0 (k.cast hw1.symm) z₀ * t + net.bias 0 (k.cast hw1.symm)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 2).succ (k.cast hw1.symm)) = _
      rw [SourceReLUNetwork.preActivation_first_apply]
    rw [hsum]
    ring
  · rintro ⟨c₂, b₂, A₁, A₂, b₁, rfl⟩
    let net : SourceReLUNetwork ![n₁] :=
      { weight := Fin.cases (Matrix.of fun r _ ↦ A₁ (r.cast hw1))
          (Fin.cases (Matrix.of fun _ c ↦ A₂ (c.cast hw1)) fun i ↦ Fin.elim0 i)
        bias := Fin.cases (fun r ↦ b₁ (r.cast hw1))
          (Fin.cases (fun _ ↦ b₂) fun i ↦ Fin.elim0 i)
        source := Fin.cases (fun _ ↦ c₂) fun i ↦ Fin.elim0 i }
    refine ⟨net, ?_⟩
    ext t
    rw [SourceReLUNetwork.eval_def]
    change net.preActivation t (0 : Fin 1).succ.succ z₂ = _
    rw [preActivation_succ_succ_apply_eq net t 0 hw1 z₂, shallowEval_apply]
    have hsum : (∑ k : Fin n₁,
        net.weight (0 : Fin 1).succ z₂ (k.cast hw1.symm) *
          relu (net.preActivation t (0 : Fin 1).castSucc.succ (k.cast hw1.symm))) =
        ∑ k : Fin n₁, A₂ k * relu (A₁ k * t + b₁ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 2).succ (k.cast hw1.symm)) = _
      rw [SourceReLUNetwork.preActivation_first_apply]
      dsimp only [net]
      simp only [Fin.cases_zero, Fin.cases_succ, Matrix.of_apply, fin_cast_symm_self]
    rw [hsum]
    dsimp only [net]
    simp only [Fin.cases_zero, Fin.cases_succ]
    ring

/-- Equivalence of the general $(m+1)$-layer space at $m = 2$ ($L = 3$) with `twoHiddenSpace`. -/
@[simp]
theorem deepSpace_two (n₁ n₂ : ℕ) :
    deepSpace ![n₁, n₂] = twoHiddenSpace n₁ n₂ := by
  ext f
  simp only [mem_deepSpace_iff, mem_twoHiddenSpace_iff]
  have hw1 : netWidth ![n₁, n₂] (0 : Fin 2).castSucc.succ = n₁ := netWidth_hidden ![n₁, n₂] 0
  have hw2 : netWidth ![n₁, n₂] (1 : Fin 2).castSucc.succ = n₂ := netWidth_hidden ![n₁, n₂] 1
  let z₀ : Fin (netWidth ![n₁, n₂] 0) := (0 : Fin 1).cast (netWidth_zero ![n₁, n₂]).symm
  let z₃ : Fin (netWidth ![n₁, n₂] (Fin.last 3)) :=
    (0 : Fin 1).cast (netWidth_last ![n₁, n₂]).symm
  constructor
  · rintro ⟨net, rfl⟩
    refine ⟨net.source 1 z₃, net.bias (1 : Fin 2).succ z₃,
      fun k ↦ net.weight 0 (k.cast hw1.symm) z₀,
      fun k ↦ net.bias 0 (k.cast hw1.symm),
      Matrix.of fun j k ↦ net.weight (0 : Fin 2).succ (j.cast hw2.symm) (k.cast hw1.symm),
      fun j ↦ net.weight (1 : Fin 2).succ z₃ (j.cast hw2.symm),
      fun j ↦ net.source 0 (j.cast hw2.symm),
      fun j ↦ net.bias (0 : Fin 2).succ (j.cast hw2.symm), ?_⟩
    ext t
    rw [SourceReLUNetwork.eval_def]
    change net.preActivation t (1 : Fin 2).succ.succ z₃ = _
    rw [preActivation_succ_succ_apply_eq net t 1 hw2 z₃, twoHiddenEval_apply]
    have hsum : (∑ j : Fin n₂,
        net.weight (1 : Fin 2).succ z₃ (j.cast hw2.symm) *
          relu (net.preActivation t (1 : Fin 2).castSucc.succ (j.cast hw2.symm))) =
        ∑ j : Fin n₂,
          net.weight (1 : Fin 2).succ z₃ (j.cast hw2.symm) *
            relu ((∑ k : Fin n₁,
              net.weight (0 : Fin 2).succ (j.cast hw2.symm) (k.cast hw1.symm) *
                relu (net.weight 0 (k.cast hw1.symm) z₀ * t + net.bias 0 (k.cast hw1.symm))) +
              net.source 0 (j.cast hw2.symm) * t + net.bias (0 : Fin 2).succ (j.cast hw2.symm)) :=
      by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 2).succ.succ (j.cast hw2.symm)) = _
      rw [preActivation_succ_succ_apply_eq net t 0 hw1 (j.cast hw2.symm)]
      congr 2; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 3).succ (k.cast hw1.symm)) = _
      rw [SourceReLUNetwork.preActivation_first_apply]
    rw [hsum]
    simp only [Matrix.of_apply]
    ring
  · rintro ⟨c₃, b₃, A₁, b₁, A₂, A₃, c₂, b₂, rfl⟩
    let net : SourceReLUNetwork ![n₁, n₂] :=
      { weight := Fin.cases (Matrix.of fun r _ ↦ A₁ (r.cast hw1))
          (Fin.cases (Matrix.of fun r c ↦ A₂ (r.cast hw2) (c.cast hw1))
            (Fin.cases (Matrix.of fun _ c ↦ A₃ (c.cast hw2)) fun i ↦ Fin.elim0 i))
        bias := Fin.cases (fun r ↦ b₁ (r.cast hw1))
          (Fin.cases (fun r ↦ b₂ (r.cast hw2))
            (Fin.cases (fun _ ↦ b₃) fun i ↦ Fin.elim0 i))
        source := Fin.cases (fun r ↦ c₂ (r.cast hw2))
          (Fin.cases (fun _ ↦ c₃) fun i ↦ Fin.elim0 i) }
    refine ⟨net, ?_⟩
    ext t
    rw [SourceReLUNetwork.eval_def]
    change net.preActivation t ((0 : Fin 1).succ).succ.succ z₃ = _
    rw [preActivation_succ_succ_apply_eq net t ((0 : Fin 1).succ) hw2 z₃, twoHiddenEval_apply]
    have hsum : (∑ j : Fin n₂,
        net.weight ((0 : Fin 1).succ).succ z₃ (j.cast hw2.symm) *
          relu (net.preActivation t ((0 : Fin 1).succ).castSucc.succ (j.cast hw2.symm))) =
        ∑ j : Fin n₂, A₃ j *
          relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 2).succ.succ (j.cast hw2.symm)) = _
      rw [preActivation_succ_succ_apply_eq net t 0 hw1 (j.cast hw2.symm)]
      have hw2_apply : net.weight ((0 : Fin 1).succ).succ z₃ (j.cast hw2.symm) = A₃ j := by
        dsimp only [net]
        simp only [Fin.cases_succ, Fin.cases_zero, Matrix.of_apply, fin_cast_symm_self]
      have hs0_apply : net.source 0 (j.cast hw2.symm) = c₂ j := by
        dsimp only [net]
        simp only [Fin.cases_zero, fin_cast_symm_self]
      have hb1_apply : net.bias (0 : Fin 2).succ (j.cast hw2.symm) = b₂ j := by
        dsimp only [net]
        simp only [Fin.cases_succ, Fin.cases_zero, fin_cast_symm_self]
      rw [hw2_apply, hs0_apply, hb1_apply]
      congr 2; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 3).succ (k.cast hw1.symm)) = _
      rw [SourceReLUNetwork.preActivation_first_apply]
      dsimp only [net]
      simp only [Fin.cases_succ, Fin.cases_zero, Matrix.of_apply, fin_cast_symm_self]
    rw [hsum]
    dsimp only [net]
    simp only [Fin.cases_succ, Fin.cases_zero]
    ring

/-- Equivalence of the general $(m+1)$-layer space at $m = 3$ ($L = 4$) with
`threeHiddenSpace`. -/
@[simp]
theorem deepSpace_three (n₁ n₂ n₃ : ℕ) :
    deepSpace ![n₁, n₂, n₃] = threeHiddenSpace n₁ n₂ n₃ := by
  ext f
  simp only [mem_deepSpace_iff, mem_threeHiddenSpace_iff]
  have hw1 : netWidth ![n₁, n₂, n₃] (0 : Fin 3).castSucc.succ = n₁ :=
    netWidth_hidden ![n₁, n₂, n₃] 0
  have hw2 : netWidth ![n₁, n₂, n₃] ((0 : Fin 2).succ).castSucc.succ = n₂ :=
    netWidth_hidden ![n₁, n₂, n₃] ((0 : Fin 2).succ)
  have hw3 : netWidth ![n₁, n₂, n₃] ((0 : Fin 1).succ.succ).castSucc.succ = n₃ :=
    netWidth_hidden ![n₁, n₂, n₃] ((0 : Fin 1).succ.succ)
  let z₀ : Fin (netWidth ![n₁, n₂, n₃] 0) :=
    (0 : Fin 1).cast (netWidth_zero ![n₁, n₂, n₃]).symm
  let z₄ : Fin (netWidth ![n₁, n₂, n₃] (Fin.last 4)) :=
    (0 : Fin 1).cast (netWidth_last ![n₁, n₂, n₃]).symm
  constructor
  · rintro ⟨net, rfl⟩
    refine ⟨net.source ((0 : Fin 1).succ.succ) z₄,
      net.bias ((0 : Fin 1).succ.succ).succ z₄,
      fun k ↦ net.weight 0 (k.cast hw1.symm) z₀,
      fun k ↦ net.bias 0 (k.cast hw1.symm),
      Matrix.of fun j k ↦ net.weight (0 : Fin 3).succ (j.cast hw2.symm) (k.cast hw1.symm),
      fun j ↦ net.source 0 (j.cast hw2.symm),
      fun j ↦ net.bias (0 : Fin 3).succ (j.cast hw2.symm),
      Matrix.of fun r j ↦ net.weight ((0 : Fin 2).succ).succ (r.cast hw3.symm) (j.cast hw2.symm),
      fun r ↦ net.weight ((0 : Fin 1).succ.succ).succ z₄ (r.cast hw3.symm),
      fun r ↦ net.source ((0 : Fin 2).succ) (r.cast hw3.symm),
      fun r ↦ net.bias ((0 : Fin 2).succ).succ (r.cast hw3.symm), ?_⟩
    ext t
    rw [SourceReLUNetwork.eval_def]
    change net.preActivation t ((0 : Fin 1).succ.succ).succ.succ z₄ = _
    rw [preActivation_succ_succ_apply_eq net t ((0 : Fin 1).succ.succ) hw3 z₄,
      threeHiddenEval_apply]
    have hsum : (∑ r : Fin n₃,
        net.weight ((0 : Fin 1).succ.succ).succ z₄ (r.cast hw3.symm) *
          relu (net.preActivation t ((0 : Fin 1).succ.succ).castSucc.succ (r.cast hw3.symm))) =
        ∑ r : Fin n₃, net.weight ((0 : Fin 1).succ.succ).succ z₄ (r.cast hw3.symm) * relu (
          (∑ j : Fin n₂,
            net.weight ((0 : Fin 2).succ).succ (r.cast hw3.symm) (j.cast hw2.symm) * relu (
              (∑ k : Fin n₁, net.weight (0 : Fin 3).succ (j.cast hw2.symm) (k.cast hw1.symm) *
                relu (net.weight 0 (k.cast hw1.symm) z₀ * t + net.bias 0 (k.cast hw1.symm))) +
              net.source 0 (j.cast hw2.symm) * t + net.bias (0 : Fin 3).succ (j.cast hw2.symm))) +
          net.source ((0 : Fin 2).succ) (r.cast hw3.symm) * t +
          net.bias ((0 : Fin 2).succ).succ (r.cast hw3.symm)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change _ * relu (net.preActivation t ((0 : Fin 2).succ).succ.succ (r.cast hw3.symm)) = _
      rw [preActivation_succ_succ_apply_eq net t ((0 : Fin 2).succ) hw2 (r.cast hw3.symm)]
      congr 2; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 3).succ.succ (j.cast hw2.symm)) = _
      rw [preActivation_succ_succ_apply_eq net t 0 hw1 (j.cast hw2.symm)]
      congr 2; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 4).succ (k.cast hw1.symm)) = _
      rw [SourceReLUNetwork.preActivation_first_apply]
    rw [hsum]
    simp only [Matrix.of_apply]
    ring
  · rintro ⟨c₄, b₄, A₁, b₁, A₂, c₂, b₂, A₃, A₄, c₃, b₃, rfl⟩
    let net : SourceReLUNetwork ![n₁, n₂, n₃] :=
      { weight := Fin.cases (Matrix.of fun r _ ↦ A₁ (r.cast hw1))
          (Fin.cases (Matrix.of fun r c ↦ A₂ (r.cast hw2) (c.cast hw1))
            (Fin.cases (Matrix.of fun r c ↦ A₃ (r.cast hw3) (c.cast hw2))
              (Fin.cases (Matrix.of fun _ c ↦ A₄ (c.cast hw3)) fun i ↦ Fin.elim0 i)))
        bias := Fin.cases (fun r ↦ b₁ (r.cast hw1))
          (Fin.cases (fun r ↦ b₂ (r.cast hw2))
            (Fin.cases (fun r ↦ b₃ (r.cast hw3))
              (Fin.cases (fun _ ↦ b₄) fun i ↦ Fin.elim0 i)))
        source := Fin.cases (fun r ↦ c₂ (r.cast hw2))
          (Fin.cases (fun r ↦ c₃ (r.cast hw3))
            (Fin.cases (fun _ ↦ c₄) fun i ↦ Fin.elim0 i)) }
    refine ⟨net, ?_⟩
    ext t
    rw [SourceReLUNetwork.eval_def]
    change net.preActivation t ((0 : Fin 1).succ.succ).succ.succ z₄ = _
    rw [preActivation_succ_succ_apply_eq net t ((0 : Fin 1).succ.succ) hw3 z₄,
      threeHiddenEval_apply]
    have hsum : (∑ r : Fin n₃,
        net.weight ((0 : Fin 1).succ.succ).succ z₄ (r.cast hw3.symm) *
          relu (net.preActivation t ((0 : Fin 1).succ.succ).castSucc.succ (r.cast hw3.symm))) =
        ∑ r : Fin n₃, A₄ r * relu (
          (∑ j : Fin n₂, A₃ r j * relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) +
            c₂ j * t + b₂ j)) + c₃ r * t + b₃ r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change _ * relu (net.preActivation t ((0 : Fin 2).succ).succ.succ (r.cast hw3.symm)) = _
      rw [preActivation_succ_succ_apply_eq net t ((0 : Fin 2).succ) hw2 (r.cast hw3.symm)]
      have hw3_apply : net.weight ((0 : Fin 1).succ.succ).succ z₄ (r.cast hw3.symm) = A₄ r := by
        dsimp only [net]
        simp only [Fin.cases_succ, Fin.cases_zero, Matrix.of_apply, fin_cast_symm_self]
      have hs1_apply : net.source ((0 : Fin 2).succ) (r.cast hw3.symm) = c₃ r := by
        dsimp only [net]
        simp only [Fin.cases_succ, Fin.cases_zero, fin_cast_symm_self]
      have hb2_apply : net.bias ((0 : Fin 2).succ).succ (r.cast hw3.symm) = b₃ r := by
        dsimp only [net]
        simp only [Fin.cases_succ, Fin.cases_zero, fin_cast_symm_self]
      rw [hw3_apply, hs1_apply, hb2_apply]
      congr 2; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 3).succ.succ (j.cast hw2.symm)) = _
      rw [preActivation_succ_succ_apply_eq net t 0 hw1 (j.cast hw2.symm)]
      have hw2_apply :
          net.weight ((0 : Fin 2).succ).succ (r.cast hw3.symm) (j.cast hw2.symm) = A₃ r j := by
        dsimp only [net]
        simp only [Fin.cases_succ, Fin.cases_zero, Matrix.of_apply, fin_cast_symm_self]
      have hs0_apply : net.source 0 (j.cast hw2.symm) = c₂ j := by
        dsimp only [net]
        simp only [Fin.cases_zero, fin_cast_symm_self]
      have hb1_apply : net.bias (0 : Fin 3).succ (j.cast hw2.symm) = b₂ j := by
        dsimp only [net]
        simp only [Fin.cases_succ, Fin.cases_zero, fin_cast_symm_self]
      rw [hw2_apply, hs0_apply, hb1_apply]
      congr 2; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ * relu (net.preActivation t (0 : Fin 4).succ (k.cast hw1.symm)) = _
      rw [SourceReLUNetwork.preActivation_first_apply]
      dsimp only [net]
      simp only [Fin.cases_succ, Fin.cases_zero, Matrix.of_apply, fin_cast_symm_self]
    rw [hsum]
    dsimp only [net]
    simp only [Fin.cases_succ, Fin.cases_zero]
    ring

end Papers.arxiv_2207_14609
