module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.CEmbedded

import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Discrete
import Papers.arxiv_2211_16545.Katetov

/-!
# Closed Copies of $\mathbb{N}$ in Powers of $\mathbb{R}$

This module formalizes the Section 2 subsection *"Closed copies of $\mathbb{N}$ in powers of
$\mathbb{R}$"* (`main.tex`, lines 245–323) of Alan Dow, Klaas
Pieter Hart, Jan van Mill, and Hans Vermeer, *Some realcompact spaces* (`arXiv:2211.16545`):

- `isRealcompactSpace_nat` and `exists_isClosedEmbedding_isCEmbedded_pi_real_nat`: $\mathbb{N}$ is
  realcompact and embeds as a closed $C$-embedded subspace into a power of $\mathbb{R}$.
- `isRealcompactSpace_pi_real` and
  `exists_realcompact_closedCopyOfNat_cStar_not_c_iff_exists_pi_real`: every power
  $\mathbb{R}^\kappa$ is realcompact, and realcompact examples of closed $C^*$-embedded
  non-$C$-embedded copies of $\mathbb{N}$ exist if and only if they exist in powers
  $\mathbb{R}^\kappa$.
- `exists_uniform_countable_factor_of_homeomorph_nat_of_isCEmbedded_pi_real` and
  `exists_uniform_countable_factor_of_isCEmbedded_pi_real`: any $C$-embedded copy of $\mathbb{N}$
  in $\mathbb{R}^\kappa$ is closed and factors uniformly through a single countable coordinate set
  $I \subseteq \kappa$.
- `exists_countable_factor_unitInterval_of_isCStarEmbedded_pi_real`,
  `isCEmbedded_of_homeomorph_nat_of_exists_uniform_countable_factor_pi_real`,
  `isCEmbedded_of_exists_uniform_countable_factor_pi_real`,
  `not_exists_uniform_countable_factor_of_not_isCEmbedded_pi_real`, and
  `countable_factor_varies_of_isCStarEmbedded_of_not_isCEmbedded_pi_real`: function-dependent vs.
  uniform countable-coordinate factorization for $[0, 1]$-valued maps.
- `isCStarEmbedded_of_isClosed_pi_real_countable`: every closed subset of $\mathbb{R}^\kappa$ for
  countable $\kappa$ is $C^*$-embedded.
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology TopologicalSpace

universe u

section PowersOfReal

/-- The discrete space $\mathbb{N}$ of natural numbers is realcompact. -/
theorem isRealcompactSpace_nat : IsRealcompactSpace ℕ :=
  IsRealcompactSpace.of_regularSpace_lindelofSpace

/-- The discrete space $\mathbb{N}$ admits a closed $C$-embedded topological embedding into a power
of $\mathbb{R}$. -/
theorem exists_isClosedEmbedding_isCEmbedded_pi_real_nat :
    ∃ (κ : Type) (f : ℕ → κ → ℝ), IsClosedEmbedding f ∧ IsCEmbedded (Set.range f) :=
  ⟨C(ℕ, ℝ), fun n φ ↦ φ n,
    isClosedEmbedding_eval_of_isRealcompactSpace isRealcompactSpace_nat,
    isCEmbedded_range_eval_of_isRealcompactSpace isRealcompactSpace_nat⟩

/-- Every Cartesian power $\mathbb{R}^\kappa$ is realcompact. -/
theorem isRealcompactSpace_pi_real (κ : Type u) : IsRealcompactSpace (κ → ℝ) :=
  (isRealcompactSpace_iff (κ → ℝ)).mpr ⟨κ, id, IsClosedEmbedding.id⟩

/-- The existence of a realcompact space in `Type u` containing a closed copy of $\mathbb{N}$ that
is $C^*$-embedded but not $C$-embedded is equivalent to the existence of a power $\mathbb{R}^\kappa$
($\kappa : \mathrm{Type}\ u$) containing such a closed copy of $\mathbb{N}$. -/
theorem exists_realcompact_closedCopyOfNat_cStar_not_c_iff_exists_pi_real :
    (∃ (X : Type u) (_ : TopologicalSpace X),
      IsRealcompactSpace X ∧
      ∃ N : Set X, IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N) ↔
    (∃ (κ : Type u) (N : Set (κ → ℝ)),
      IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N) := by
  refine ⟨?_, fun ⟨κ, N, hN, hCs, hNC⟩ ↦
    ⟨κ → ℝ, inferInstance, isRealcompactSpace_pi_real κ, N, hN, hCs, hNC⟩⟩
  rintro ⟨X, _, hX, N, hN, hCs, hNC⟩
  let ev : X → (C(X, ℝ) → ℝ) := fun x f ↦ f x
  have hev : IsClosedEmbedding ev := isClosedEmbedding_eval_of_isRealcompactSpace hX
  have hev_c : IsCEmbedded (Set.range ev) := isCEmbedded_range_eval_of_isRealcompactSpace hX
  obtain ⟨hN_cl, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp hN
  refine ⟨C(X, ℝ), ev '' N, ?_,
    IsCStarEmbedded.image_of_isEmbedding hev.isEmbedding hev_c.isCStarEmbedded hCs,
    fun hC ↦ hNC (IsCEmbedded.of_image_of_isEmbedding hev.isEmbedding hC)⟩
  rw [isClosedCopyOfNat_iff]
  exact ⟨hev.isClosedMap N hN_cl, ⟨(hev.isEmbedding.homeomorphImage N).symm.trans e⟩⟩

private lemma isClosed_of_homeomorph_nat_of_isCEmbedded {X : Type*} [TopologicalSpace X]
    [T2Space X] {N : Set X} (hN : Nonempty (N ≃ₜ ℕ)) (hC : IsCEmbedded N) : IsClosed N := by
  classical
  obtain ⟨e⟩ := hN
  have : DiscreteTopology N := e.isEmbedding.discreteTopology
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_contra hxN
  let φ : C(N, ℝ) := ⟨fun a ↦ (e a : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨f, hf⟩ := isCEmbedded_iff.mp hC φ
  let r : ℝ := f x
  let ψ : C(N, ℝ) :=
    ⟨fun a ↦ if (e a : ℝ) = r then 0 else ((e a : ℝ) - r)⁻¹, continuous_of_discreteTopology⟩
  obtain ⟨G, hG⟩ := isCEmbedded_iff.mp hC ψ
  let S : Set X := {y : X | ∃ hy : y ∈ N, (e ⟨y, hy⟩ : ℝ) ≠ r}
  have hS_sub : S ⊆ {z : X | G z * (f z - r) = 1} := by
    rintro y ⟨hy, hne⟩
    have hGy : G y = ((e ⟨y, hy⟩ : ℝ) - r)⁻¹ := by
      simpa [ψ, hne] using hG ⟨y, hy⟩
    have hfy : f y = (e ⟨y, hy⟩ : ℝ) := by simpa [φ] using hf ⟨y, hy⟩
    change G y * (f y - r) = 1
    rw [hGy, hfy, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  have hx_clS : x ∈ closure S := by
    let T : Set X := {y : X | ∃ hy : y ∈ N, (e ⟨y, hy⟩ : ℝ) = r}
    have hT_sub : T.Subsingleton := by
      rintro y₁ ⟨hy₁, h₁⟩ y₂ ⟨hy₂, h₂⟩
      exact congrArg Subtype.val (e.injective (Nat.cast_injective (h₁.trans h₂.symm)))
    have hTc : IsClosed T := hT_sub.finite.isClosed
    have hxT : x ∉ T := fun ⟨hy, _⟩ ↦ hxN hy
    rw [mem_closure_iff]
    intro U hUo hxU
    obtain ⟨y, ⟨hyU, hyT⟩, hyN⟩ :=
      mem_closure_iff.mp hx (U ∩ Tᶜ) (hUo.inter hTc.isOpen_compl) ⟨hxU, hxT⟩
    exact ⟨y, hyU, hyN, fun heq ↦ hyT ⟨hyN, heq⟩⟩
  have hF_closed : IsClosed {z : X | G z * (f z - r) = 1} :=
    isClosed_eq (G.continuous.mul (f.continuous.sub continuous_const)) continuous_const
  have hxF : G x * (f x - r) = 1 := closure_minimal hS_sub hF_closed hx_clS
  have hzero : G x * (f x - r) = 0 := by simp [r]
  linarith

/-- If $N \subseteq \mathbb{R}^\kappa$ is homeomorphic to $\mathbb{N}$ and $C$-embedded in
$\mathbb{R}^\kappa$, then $N$ is closed in $\mathbb{R}^\kappa$ and there exists a single countable
coordinate subset $I \subseteq \kappa$ such that $\pi_I : \mathbb{R}^\kappa \to \mathbb{R}^I$ is
injective on $N$, $\pi_I(N)$ is a closed $C$-embedded copy of $\mathbb{N}$ in $\mathbb{R}^I$, and
every $h \in C(N, \mathbb{R})$ extends continuously to $\mathbb{R}^\kappa$ factoring through
$\pi_I$. -/
theorem exists_uniform_countable_factor_of_homeomorph_nat_of_isCEmbedded_pi_real
    {κ : Type u} {N : Set (κ → ℝ)} (hN : Nonempty (N ≃ₜ ℕ)) (hC : IsCEmbedded N) :
    IsClosed N ∧ ∃ I : Set κ, I.Countable ∧
      Set.InjOn (fun (x : κ → ℝ) (i : I) ↦ x i.1) N ∧
      IsClosedCopyOfNat ((fun (x : κ → ℝ) (i : I) ↦ x i.1) '' N) ∧
      IsCEmbedded ((fun (x : κ → ℝ) (i : I) ↦ x i.1) '' N) ∧
      ∀ h : C(N, ℝ), ∃ g : C(I → ℝ, ℝ), ∀ a : N, g (fun i ↦ a.1 i.1) = h a := by
  refine ⟨isClosed_of_homeomorph_nat_of_isCEmbedded hN hC, ?_⟩
  obtain ⟨e⟩ := hN
  have hdiscN : DiscreteTopology N := e.isEmbedding.discreteTopology
  let φ : C(N, ℝ) := ⟨fun a ↦ (e a : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨f, hf⟩ := isCEmbedded_iff.mp hC φ
  obtain ⟨I, hI_cnt, g₀, hg₀⟩ := exists_countable_factor_pi_real f
  let π : (κ → ℝ) → (I → ℝ) := fun x i ↦ x i.1
  have hg₀_on_N : ∀ a : N, g₀ (π a.1) = (e a : ℝ) := fun a ↦
    (hg₀ a.1).symm.trans (hf a)
  have hinj : Set.InjOn π N := fun x hx y hy hxy ↦ by
    have hcast : (e ⟨x, hx⟩ : ℝ) = (e ⟨y, hy⟩ : ℝ) :=
      (hg₀_on_N ⟨x, hx⟩).symm.trans ((congrArg g₀ hxy).trans (hg₀_on_N ⟨y, hy⟩))
    exact congrArg Subtype.val (e.injective (Nat.cast_injective hcast))
  let seq : ℕ → I → ℝ := fun n ↦ π (e.symm n).1
  have hseq_range : Set.range seq = π '' N := by
    ext y
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨(e.symm n).1, (e.symm n).2, hn⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨e ⟨x, hx⟩, by simp [seq, hxy]⟩⟩
  have hseq_val : ∀ n : ℕ, g₀ (seq n) = (n : ℝ) := fun n ↦ by
    simpa [seq] using hg₀_on_N (e.symm n)
  have hπN_closed : IsClosed (π '' N) := by
    have hlf : LocallyFinite (fun n : ℕ ↦ ({seq n} : Set (I → ℝ))) := fun y ↦ by
      let V : Set (I → ℝ) := {z : I → ℝ | g₀ z < g₀ y + 1}
      refine ⟨V, (isOpen_lt g₀.continuous continuous_const).mem_nhds (by simp),
        (Set.finite_le_nat ⌈max (g₀ y + 1) 0⌉₊).subset fun n ⟨z, hz_eq, hzV⟩ ↦ ?_⟩
      subst hz_eq
      have hn_lt : (n : ℝ) < g₀ y + 1 := by simpa [V, hseq_val n] using hzV
      exact (Nat.ceil_natCast n).symm.le.trans
        (Nat.ceil_mono (hn_lt.le.trans (le_max_left _ _)))
    have heq : π '' N = ⋃ n : ℕ, ({seq n} : Set (I → ℝ)) := by
      rw [← hseq_range]; ext y; simp
    exact heq ▸ hlf.isClosed_iUnion fun _ ↦ isClosed_singleton
  have hπN_disc : DiscreteTopology ↥(π '' N) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, x, hx, rfl⟩
    let k : ℕ := e ⟨x, hx⟩
    let W : Set (I → ℝ) := {z : I → ℝ | (k : ℝ) - 1 / 2 < g₀ z ∧ g₀ z < (k : ℝ) + 1 / 2}
    have hWo : IsOpen W :=
      (isOpen_lt continuous_const g₀.continuous).inter (isOpen_lt g₀.continuous continuous_const)
    refine isOpen_induced_iff.mpr ⟨W, hWo, Set.ext fun ⟨_, y, hy, rfl⟩ ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, W, Set.mem_ofPred_eq]
    rw [hg₀_on_N ⟨y, hy⟩]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · have hm_eq : e ⟨y, hy⟩ = k := by
        have h1 : (k : ℝ) - 1 < (e ⟨y, hy⟩ : ℝ) := by linarith
        have h2 : (e ⟨y, hy⟩ : ℝ) < (k : ℝ) + 1 := by linarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (e ⟨y, hy⟩ : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · have hle : (k : ℝ) + 1 ≤ e ⟨y, hy⟩ := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      exact congrArg (fun a : N ↦ π a.1) (e.injective hm_eq)
    · have hxy_N : (⟨y, hy⟩ : N) = ⟨x, hx⟩ := Subtype.ext (hinj hy hx hxy)
      change (k : ℝ) - 1 / 2 < (e ⟨y, hy⟩ : ℝ) ∧ (e ⟨y, hy⟩ : ℝ) < (k : ℝ) + 1 / 2
      rw [hxy_N]
      exact ⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩
  have hseq_inj : Injective seq := fun m n hmn ↦
    Nat.cast_injective ((hseq_val m).symm.trans ((congrArg g₀ hmn).trans (hseq_val n)))
  have hπN_copy : IsClosedCopyOfNat (π '' N) := by
    rw [isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite]
    exact ⟨hπN_closed, hπN_disc, hseq_range ▸ Set.countable_range seq,
      hseq_range ▸ Set.infinite_range_of_injective hseq_inj⟩
  have : Countable I := hI_cnt.to_subtype
  have hπN_cemb : IsCEmbedded (π '' N) := hπN_closed.isCEmbedded
  refine ⟨I, hI_cnt, hinj, hπN_copy, hπN_cemb, fun h ↦ ?_⟩
  let eπ : N ≃ ↥(π '' N) := hinj.bijOn_image.equiv
  obtain ⟨g, hg⟩ := isCEmbedded_iff.mp hπN_cemb ⟨h ∘ eπ.symm, continuous_of_discreteTopology⟩
  refine ⟨g, fun a ↦ ?_⟩
  have ha_eq : (eπ a).1 = π a.1 := rfl
  change g (π a.1) = h a
  rw [← ha_eq, hg (eπ a)]
  simp

/-- If $N \subseteq \mathbb{R}^\kappa$ is a closed $C$-embedded copy of $\mathbb{N}$, then there
exists a single countable coordinate subset $I \subseteq \kappa$ such that the projection
$\pi_I : \mathbb{R}^\kappa \to \mathbb{R}^I$ is injective on $N$, $\pi_I(N)$ is a closed
$C$-embedded copy of $\mathbb{N}$ in $\mathbb{R}^I$, and every continuous function $h \in C(N,
\mathbb{R})$ admits a continuous extension to $\mathbb{R}^\kappa$ factoring through $\pi_I$. -/
theorem exists_uniform_countable_factor_of_isCEmbedded_pi_real {κ : Type u} {N : Set (κ → ℝ)}
    (hN : IsClosedCopyOfNat N) (hC : IsCEmbedded N) :
    ∃ I : Set κ, I.Countable ∧
      Set.InjOn (fun (x : κ → ℝ) (i : I) ↦ x i.1) N ∧
      IsClosedCopyOfNat ((fun (x : κ → ℝ) (i : I) ↦ x i.1) '' N) ∧
      IsCEmbedded ((fun (x : κ → ℝ) (i : I) ↦ x i.1) '' N) ∧
      ∀ h : C(N, ℝ), ∃ g : C(I → ℝ, ℝ), ∀ a : N, g (fun i ↦ a.1 i.1) = h a :=
  (exists_uniform_countable_factor_of_homeomorph_nat_of_isCEmbedded_pi_real
    (isClosedCopyOfNat_iff.mp hN).2 hC).2

/-- If $N \subseteq \mathbb{R}^\kappa$ is $C^*$-embedded in $\mathbb{R}^\kappa$, then every
continuous map $h \in C(N, [0, 1])$ admits a continuous extension $f \in C(\mathbb{R}^\kappa,
[0, 1])$ factoring through a countable coordinate subset $I \subseteq \kappa$. -/
theorem exists_countable_factor_unitInterval_of_isCStarEmbedded_pi_real {κ : Type u}
    {N : Set (κ → ℝ)} (hCs : IsCStarEmbedded N) (h : C(N, unitInterval)) :
    ∃ (f : C(κ → ℝ, unitInterval)) (I : Set κ),
      I.Countable ∧ (∀ a : N, f a = h a) ∧
      ∃ g : C(I → ℝ, unitInterval), ∀ x : κ → ℝ, f x = g (fun i ↦ x i.1) := by
  classical
  obtain ⟨f, hf⟩ := isCStarEmbedded_iff_unitInterval.mp hCs h
  let fR : C(κ → ℝ, ℝ) := ⟨fun x ↦ (f x : ℝ), continuous_subtype_val.comp f.continuous⟩
  obtain ⟨I, hI_cnt, gR, hgR⟩ := exists_countable_factor_pi_real fR
  have hgR_mem : ∀ y : I → ℝ, gR y ∈ unitInterval := fun y ↦ by
    let x : κ → ℝ := fun k ↦ if hk : k ∈ I then y ⟨k, hk⟩ else 0
    have hx_eq : (fun i : I ↦ x i.1) = y := funext fun ⟨k, hk⟩ ↦ by simp [x, hk]
    rw [← hx_eq, ← hgR x]
    exact (f x).2
  let g : C(I → ℝ, unitInterval) := ⟨fun y ↦ ⟨gR y, hgR_mem y⟩, gR.continuous.subtype_mk _⟩
  exact ⟨f, I, hI_cnt, hf, g, fun x ↦ Subtype.ext (hgR x)⟩

/-- If $N \subseteq \mathbb{R}^\kappa$ is homeomorphic to $\mathbb{N}$ and there exists a single
countable subset $I \subseteq \kappa$ through which every $h \in C(N, [0, 1])$ extends continuously,
then $N$ is closed and $C$-embedded in $\mathbb{R}^\kappa$. -/
theorem isCEmbedded_of_homeomorph_nat_of_exists_uniform_countable_factor_pi_real
    {κ : Type u} {N : Set (κ → ℝ)} (hN : Nonempty (N ≃ₜ ℕ)) {I : Set κ} (hI : I.Countable)
    (hfac : ∀ h : C(N, unitInterval),
      ∃ g : C(I → ℝ, unitInterval), ∀ a : N, g (fun i ↦ a.1 i.1) = h a) :
    IsClosed N ∧ IsCEmbedded N := by
  obtain ⟨e⟩ := hN
  have hdiscN : DiscreteTopology N := e.isEmbedding.discreteTopology
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / 2 ^ n
  have ht_anti : StrictAnti t := strictAnti_nat_of_succ_lt fun n ↦
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self n))
  have ht_mem : ∀ n : ℕ, t n ∈ unitInterval := fun n ↦
    ⟨by positivity, div_le_one (by positivity) |>.mpr (one_le_pow₀ (by norm_num))⟩
  let h₀ : C(N, unitInterval) := ⟨fun a ↦ ⟨t (e a), ht_mem (e a)⟩, continuous_of_discreteTopology⟩
  obtain ⟨g₀, hg₀⟩ := hfac h₀
  let π : (κ → ℝ) → (I → ℝ) := fun x i ↦ x i.1
  have hπ_cont : Continuous π := continuous_pi fun i ↦ continuous_apply i.1
  have hg₀_val : ∀ a : N, (g₀ (π a.1) : ℝ) = t (e a) := fun a ↦ congrArg Subtype.val (hg₀ a)
  have hinj : Set.InjOn π N := fun x hx y hy hxy ↦ by
    have ht_eq : t (e ⟨x, hx⟩) = t (e ⟨y, hy⟩) :=
      (hg₀_val ⟨x, hx⟩).symm.trans ((congrArg (fun z ↦ (g₀ z : ℝ)) hxy).trans (hg₀_val ⟨y, hy⟩))
    exact congrArg Subtype.val (e.injective (ht_anti.injective ht_eq))
  have hπN_disc : DiscreteTopology ↥(π '' N) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, x, hx, rfl⟩
    have hg₀R_cont : Continuous (fun z : I → ℝ ↦ (g₀ z : ℝ)) :=
      continuous_subtype_val.comp g₀.continuous
    rcases hk : e ⟨x, hx⟩ with _ | m
    · let W : Set (I → ℝ) := {z : I → ℝ | (3 / 4 : ℝ) < (g₀ z : ℝ)}
      refine isOpen_induced_iff.mpr ⟨W, isOpen_lt continuous_const hg₀R_cont,
        Set.ext fun ⟨_, y, hy, rfl⟩ ↦ ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, W, Set.mem_ofPred_eq]
      rw [hg₀_val ⟨y, hy⟩]
      refine ⟨fun hgt ↦ ?_, fun hxy ↦ ?_⟩
      · have hy0 : e ⟨y, hy⟩ = 0 := by
          by_contra hne
          have hle : t (e ⟨y, hy⟩) ≤ t 1 := ht_anti.antitone (Nat.pos_of_ne_zero hne)
          have ht1 : t 1 = 1 / 2 := by norm_num [t]
          rw [ht1] at hle
          linarith
        exact congrArg (fun a : N ↦ π a.1) (e.injective (hy0.trans hk.symm))
      · have hxy_N : (⟨y, hy⟩ : N) = ⟨x, hx⟩ := Subtype.ext (hinj hy hx hxy)
        rw [hxy_N, hk]
        norm_num [t]
    · let r_lo : ℝ := (t (m + 1) + t (m + 2)) / 2
      let r_hi : ℝ := (t m + t (m + 1)) / 2
      have hlt_lo : t (m + 2) < t (m + 1) := ht_anti (Nat.lt_succ_self (m + 1))
      have hlt_hi : t (m + 1) < t m := ht_anti (Nat.lt_succ_self m)
      let W : Set (I → ℝ) := {z : I → ℝ | r_lo < (g₀ z : ℝ) ∧ (g₀ z : ℝ) < r_hi}
      have hWo : IsOpen W :=
        (isOpen_lt continuous_const hg₀R_cont).inter (isOpen_lt hg₀R_cont continuous_const)
      refine isOpen_induced_iff.mpr ⟨W, hWo, Set.ext fun ⟨_, y, hy, rfl⟩ ↦ ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, W, Set.mem_ofPred_eq]
      rw [hg₀_val ⟨y, hy⟩]
      refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hxy ↦ ?_⟩
      · have hym : e ⟨y, hy⟩ = m + 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : t m ≤ t (e ⟨y, hy⟩) := ht_anti.antitone (Nat.lt_succ_iff.mp hlt)
            dsimp [r_hi] at hhi
            linarith
          · have hle : t (e ⟨y, hy⟩) ≤ t (m + 2) := ht_anti.antitone (Nat.succ_le_of_lt hgt)
            dsimp [r_lo] at hlo
            linarith
        exact congrArg (fun a : N ↦ π a.1) (e.injective (hym.trans hk.symm))
      · have hxy_N : (⟨y, hy⟩ : N) = ⟨x, hx⟩ := Subtype.ext (hinj hy hx hxy)
        rw [hxy_N, hk]
        exact ⟨by dsimp [r_lo]; linarith, by dsimp [r_hi]; linarith⟩
  have hπN_cs : IsCStarEmbedded (π '' N) := by
    rw [isCStarEmbedded_iff_unitInterval]
    intro φ
    obtain ⟨g, hg⟩ := hfac ⟨fun a ↦ φ ⟨π a.1, a.1, a.2, rfl⟩, continuous_of_discreteTopology⟩
    refine ⟨g, ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    exact hg ⟨x, hx⟩
  have : Countable I := hI.to_subtype
  have hπN_c : IsCEmbedded (π '' N) :=
    hπN_cs.isCEmbedded_of_discreteTopology_of_metrizableSpace
  have hC : IsCEmbedded N := by
    rw [isCEmbedded_iff]
    intro ψ
    let eπ : N ≃ ↥(π '' N) := hinj.bijOn_image.equiv
    obtain ⟨G, hG⟩ := isCEmbedded_iff.mp hπN_c ⟨ψ ∘ eπ.symm, continuous_of_discreteTopology⟩
    refine ⟨G.comp ⟨π, hπ_cont⟩, fun a ↦ ?_⟩
    have ha_eq : π a.1 = (eπ a).1 := rfl
    change G (π a.1) = ψ a
    rw [ha_eq, hG (eπ a)]
    simp
  exact ⟨isClosed_of_homeomorph_nat_of_isCEmbedded ⟨e⟩ hC, hC⟩

/-- If $N \subseteq \mathbb{R}^\kappa$ is a closed copy of $\mathbb{N}$ and there exists a single
countable subset $I \subseteq \kappa$ through which every $h \in C(N, [0, 1])$ extends continuously,
then $N$ is $C$-embedded in $\mathbb{R}^\kappa$. -/
theorem isCEmbedded_of_exists_uniform_countable_factor_pi_real {κ : Type u} {N : Set (κ → ℝ)}
    (hN : IsClosedCopyOfNat N) {I : Set κ} (hI : I.Countable)
    (hfac : ∀ h : C(N, unitInterval),
      ∃ g : C(I → ℝ, unitInterval), ∀ a : N, g (fun i ↦ a.1 i.1) = h a) :
    IsCEmbedded N :=
  (isCEmbedded_of_homeomorph_nat_of_exists_uniform_countable_factor_pi_real
    (isClosedCopyOfNat_iff.mp hN).2 hI hfac).2

/-- If $N \subseteq \mathbb{R}^\kappa$ is a closed copy of $\mathbb{N}$ that is not $C$-embedded in
$\mathbb{R}^\kappa$, then no single countable subset $I \subseteq \kappa$ suffices to factor
continuous extensions of all bounded functions $h \in C(N, [0, 1])$. -/
theorem not_exists_uniform_countable_factor_of_not_isCEmbedded_pi_real {κ : Type u}
    {N : Set (κ → ℝ)} (hN : IsClosedCopyOfNat N) (hNC : ¬ IsCEmbedded N) :
    ¬ ∃ I : Set κ, I.Countable ∧
      ∀ h : C(N, unitInterval),
        ∃ g : C(I → ℝ, unitInterval), ∀ a : N, g (fun i ↦ a.1 i.1) = h a :=
  fun ⟨_, hI, hfac⟩ ↦ hNC (isCEmbedded_of_exists_uniform_countable_factor_pi_real hN hI hfac)

/-- When $N \subseteq \mathbb{R}^\kappa$ is a closed copy of $\mathbb{N}$ that is $C^*$-embedded
but not $C$-embedded in $\mathbb{R}^\kappa$, every continuous map $h \in C(N, [0, 1])$ extends
continuously to $\mathbb{R}^\kappa$ through some countable coordinate subset $I_h \subseteq \kappa$,
yet no single countable subset $I \subseteq \kappa$ works uniformly for all $h \in C(N, [0, 1])$. -/
theorem countable_factor_varies_of_isCStarEmbedded_of_not_isCEmbedded_pi_real {κ : Type u}
    {N : Set (κ → ℝ)} (hN : IsClosedCopyOfNat N) (hCs : IsCStarEmbedded N)
    (hNC : ¬ IsCEmbedded N) :
    (∀ h : C(N, unitInterval), ∃ I : Set κ, I.Countable ∧
      ∃ g : C(I → ℝ, unitInterval), ∀ a : N, g (fun i ↦ a.1 i.1) = h a) ∧
    ¬ ∃ I : Set κ, I.Countable ∧
      ∀ h : C(N, unitInterval),
        ∃ g : C(I → ℝ, unitInterval), ∀ a : N, g (fun i ↦ a.1 i.1) = h a :=
  ⟨fun h ↦ by
    obtain ⟨f, I, hI, hf, g, hg⟩ :=
      exists_countable_factor_unitInterval_of_isCStarEmbedded_pi_real hCs h
    exact ⟨I, hI, g, fun a ↦ (hg a.1).symm.trans (hf a)⟩,
    not_exists_uniform_countable_factor_of_not_isCEmbedded_pi_real hN hNC⟩

/-- Every closed subset $F \subseteq \mathbb{R}^\kappa$ of a countable power of $\mathbb{R}$ is
$C^*$-embedded in $\mathbb{R}^\kappa$. -/
theorem isCStarEmbedded_of_isClosed_pi_real_countable {κ : Type u} [Countable κ]
    {F : Set (κ → ℝ)} (hF : IsClosed F) : IsCStarEmbedded F :=
  hF.isCEmbedded.isCStarEmbedded

end PowersOfReal

end Papers.arxiv_2211_16545
