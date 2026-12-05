module

public import Papers.arxiv_2209_06374.KoopmanDynamics
public import PaperLib.Optimization.MonotoneOperator.DouglasRachford
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Shift Equivalence via Koopman Semi-Conjugacy (Algorithms 6 and 7)

Formalization of Section 3.4 of William T. Redman, Maria Fonoberova,
Ryan Mohr, Ioannis G. Kevrekidis, and Igor Mezić,
*"Algorithmic (Semi-)Conjugacy via Koopman Operator Theory"* (`arXiv:2209.06374v1`):

1. **Algorithms 6 and 7 and the shift semi-conjugacy**: definitions `algo6Step` on
   $H \times H \times H$ and `algo7Step` on $H \times H$ for arbitrary proximal operators
   $\mathrm{prox}_f, \mathrm{prox}_g : H \to H$ over an additive commutative group $H$, together
   with the shift map `shift67 prox_f (x₁, x₂, x₃) = (x₃, prox_f x₃)`, proving exact global
   semi-conjugacy
   `semiconj_shift67_algo6_algo7` and non-injectivity on nontrivial spaces
   `not_injective_shift67`.
2. **Trajectory shift correspondence and invariant sets**: along any trajectory of Algorithm 6
   starting from $x^0$, the shifted Algorithm 7 trajectory starting from
   $(\xi_1^0, \xi_2^0) = (x_3^0, \mathrm{prox}_f(x_3^0)) = (x_3^0, x_1^1)$ satisfies
   $\xi_1^k = x_3^k$ and $\xi_2^k = x_1^{k+1}$ for all $k \in \mathbb{N}$
   (`iterate_algo7_shift67_eq`), matching the paper's observation that ignoring $x_1^0$, the two
   algorithms generate the exact same sequence of updates. Moreover, `shift67 prox_f` maps
   $H \times H \times H$ surjectively onto the invariant set
   $N_{\mathrm{inv}} = \{(\xi_1, \xi_2) \mid \xi_2 = \mathrm{prox}_f(\xi_1)\}$ of Algorithm 7,
   which captures every iterate $k \ge 1$ of Algorithm 7.
3. **Koopman spectral preservation and Douglas–Rachford / $\ell_2$-norm specialization**:
   unconditional Koopman eigenvalue preservation on the invariant manifold
   (`hasEigenvalue_koopmanOp_algo7InvariantSet_imp_algo6`) and specialization to canonical
   Moreau–Yosida proximal operators (`VariationalAnalysis.proximalOp`), Douglas–Rachford resolvent
   splitting (`MonotoneOperator.drOperator` at $\lambda = 1$), and the $\ell_2$-norm objective
   $g = \|\cdot\|_2$ from Figure 5 (,
   `semiconj_shift67_proximalOp_norm`, `algo6Step_proximalOp_norm_snd_eq`).

## Main declarations

- `algo6Step`, `algo7Step`, `shift67`, `semiconj_shift67_algo6_algo7`,
  `iterate_shift67_algo6_algo7`, `iterate_algo7_shift67_eq`, `not_injective_shift67`
- `algo6ImageSet`, `algo7InvariantSet`, `iterate_algo6_mem_imageSet`,
  `iterate_algo7_mem_invariantSet`, `mapsTo_algo6_imageSet`, `mapsTo_algo7_invariantSet`,
  `surjOn_shift67_invariantSet`, `semiconj_shift67_algo7InvariantSet`
- `hasEigenvalue_koopmanOp_algo7InvariantSet_imp_algo6`, `algo6Step_snd_snd_eq_drOperator`,
  `semiconj_shift67_proximalOp`, `semiconj_shift67_proximalOp_norm`,
  `algo6Step_proximalOp_norm_snd_eq`

## Source correspondence

- : `algo6Step`
- : `algo7Step`
- : `shift67`, `semiconj_shift67_algo6_algo7`,
  `iterate_algo7_shift67_eq`, `not_injective_shift67`
- Invariant-set semi-conjugacy and spectral preservation (Section 3.4, p. 5):
  `surjOn_shift67_invariantSet`, `semiconj_shift67_algo7InvariantSet`,
  `hasEigenvalue_koopmanOp_algo7InvariantSet_imp_algo6`
- Specialization to `VariationalAnalysis.proximalOp`, `MonotoneOperator.drOperator`, and
  Figure 5 (, $g = \|\cdot\|_2$):
  `algo6Step_snd_snd_eq_drOperator`, `semiconj_shift67_proximalOp`,
  `semiconj_shift67_proximalOp_norm`, `algo6Step_proximalOp_norm_snd_eq`

## Formalization Notes

None.
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2209_06374

/-! ### 1. Algorithms 6 and 7 and the Shift Semi-Conjugacy -/

section Algo6And7

/-- One iteration of Algorithm 6 on $H \times H \times H$:
$x_1^{k+1} = \mathrm{prox}_f(x_3^k)$,
$x_2^{k+1} = \mathrm{prox}_g(2 x_1^{k+1} - x_3^k)$,
$x_3^{k+1} = x_3^k + x_2^{k+1} - x_1^{k+1}$. -/
def algo6Step {H : Type*} [AddCommGroup H] (prox_f prox_g : H → H)
    (x : H × H × H) : H × H × H :=
  let x₁' := prox_f x.2.2
  let x₂' := prox_g (x₁' + x₁' - x.2.2)
  (x₁', x₂', x.2.2 + x₂' - x₁')

/-- One iteration of Algorithm 7 on $H \times H$:
$\xi_1^{k+1} = \mathrm{prox}_g(-\xi_1^k + 2\xi_2^k) + \xi_1^k - \xi_2^k$,
$\xi_2^{k+1} = \mathrm{prox}_f(\xi_1^{k+1})$. -/
def algo7Step {H : Type*} [AddCommGroup H] (prox_f prox_g : H → H)
    (ξ : H × H) : H × H :=
  let ξ₁' := prox_g (-ξ.1 + (ξ.2 + ξ.2)) + ξ.1 - ξ.2
  (ξ₁', prox_f ξ₁')

/-- Shift transformation mapping $(x_1, x_2, x_3)$
to $(x_3, \mathrm{prox}_f(x_3))$ (which equals $(x_3^k, x_1^{k+1})$ along any trajectory of
Algorithm 6). -/
def shift67 {H : Type*} (prox_f : H → H) (x : H × H × H) : H × H :=
  (x.2.2, prox_f x.2.2)

/-- Exact global semi-conjugacy $h \circ T_6 = T_7 \circ h$ between Algorithms 6 and 7 for
arbitrary maps $\mathrm{prox}_f, \mathrm{prox}_g : H \to H$ on an additive commutative group $H$. -/
theorem semiconj_shift67_algo6_algo7 {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) :
    Function.Semiconj (shift67 prox_f)
      (algo6Step prox_f prox_g) (algo7Step prox_f prox_g) := by
  intro x
  dsimp only [shift67, algo6Step, algo7Step]
  have harg : -x.2.2 + (prox_f x.2.2 + prox_f x.2.2) =
      prox_f x.2.2 + prox_f x.2.2 - x.2.2 := by abel
  have hval : x.2.2 + prox_g (prox_f x.2.2 + prox_f x.2.2 - x.2.2) - prox_f x.2.2 =
      prox_g (-x.2.2 + (prox_f x.2.2 + prox_f x.2.2)) + x.2.2 - prox_f x.2.2 := by
    rw [harg]
    abel
  ext <;> dsimp <;> rw [hval]

/-- Along any $k \in \mathbb{N}$ iterations, `shift67 prox_f` intertwines the iterates of
Algorithms 6 and 7. -/
theorem iterate_shift67_algo6_algo7 {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) (k : ℕ) (x₀ : H × H × H) :
    shift67 prox_f ((algo6Step prox_f prox_g)^[k] x₀) =
      (algo7Step prox_f prox_g)^[k] (shift67 prox_f x₀) :=
  (semiconj_shift67_algo6_algo7 prox_f prox_g).iterate_right k x₀

/-- Componentwise trajectory shift identity (`Section 3.4`, Eq. (14)): starting Algorithm 7 from
$(\xi_1^0, \xi_2^0) = (x_3^0, \mathrm{prox}_f(x_3^0)) = (x_3^0, x_1^1)$, we have
$\xi_1^k = x_3^k$ and $\xi_2^k = x_1^{k+1}$ for every $k \in \mathbb{N}$. -/
theorem iterate_algo7_shift67_eq {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) (k : ℕ) (x₀ : H × H × H) :
    ((algo7Step prox_f prox_g)^[k] (shift67 prox_f x₀)).1 =
        ((algo6Step prox_f prox_g)^[k] x₀).2.2 ∧
      ((algo7Step prox_f prox_g)^[k] (shift67 prox_f x₀)).2 =
        ((algo6Step prox_f prox_g)^[k + 1] x₀).1 := by
  have h := iterate_shift67_algo6_algo7 prox_f prox_g k x₀
  refine ⟨?_, ?_⟩
  · exact (congrArg Prod.fst h).symm
  · rw [iterate_succ_apply']
    exact (congrArg Prod.snd h).symm

/-- `shift67 prox_f` is not injective whenever $H$ is nontrivial (e.g., mapping $(a, a, a)$
and $(b, a, a)$—or $(a, 0, 0)$ and $(b, 0, 0)$ when $0 \in H$—for $a \neq b$ to the same pair
$(a, \mathrm{prox}_f(a))$), confirming that `shift67` is a non-injective semi-conjugacy. -/
theorem not_injective_shift67 (H : Type*) [Nontrivial H] (prox_f : H → H) :
    ¬ Function.Injective (shift67 prox_f) := by
  intro hinj
  obtain ⟨a, b, hab⟩ := exists_pair_ne H
  have heq : shift67 prox_f (a, a, a) = shift67 prox_f (b, a, a) := rfl
  exact hab (congrArg Prod.fst (hinj heq))

end Algo6And7

/-! ### 2. Invariant Subsets, Koopman Spectrum, and Douglas–Rachford Specialization -/

section InvariantManifolds

/-- The 1-step image set $\mathrm{range}(T_6)$ of Algorithm 6. -/
def algo6ImageSet {H : Type*} [AddCommGroup H] (prox_f prox_g : H → H) :
    Set (H × H × H) :=
  Set.range (algo6Step prox_f prox_g)

/-- The invariant manifold
$N_{\mathrm{inv}} = \{(\xi_1, \xi_2) \in H \times H \mid \xi_2 = \mathrm{prox}_f(\xi_1)\}$
of Algorithm 7. -/
def algo7InvariantSet {H : Type*} (prox_f : H → H) : Set (H × H) :=
  {ξ | ξ.2 = prox_f ξ.1}

/-- Every iterate $k \ge 1$ of Algorithm 6 lies in `algo6ImageSet prox_f prox_g`. -/
theorem iterate_algo6_mem_imageSet {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) (x₀ : H × H × H) {k : ℕ} (hk : 1 ≤ k) :
    (algo6Step prox_f prox_g)^[k] x₀ ∈ algo6ImageSet prox_f prox_g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, iterate_succ_apply']
  exact ⟨(algo6Step prox_f prox_g)^[m] x₀, rfl⟩

/-- Every iterate $k \ge 1$ of Algorithm 7 lies in `algo7InvariantSet prox_f`. -/
theorem iterate_algo7_mem_invariantSet {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) (ξ₀ : H × H) {k : ℕ} (hk : 1 ≤ k) :
    (algo7Step prox_f prox_g)^[k] ξ₀ ∈ algo7InvariantSet prox_f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, iterate_succ_apply']
  rfl

/-- `algo6ImageSet` is forward invariant under `algo6Step`. -/
theorem mapsTo_algo6_imageSet {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) :
    Set.MapsTo (algo6Step prox_f prox_g)
      (algo6ImageSet prox_f prox_g) (algo6ImageSet prox_f prox_g) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨algo6Step prox_f prox_g y, rfl⟩

/-- `algo7InvariantSet` is forward invariant under `algo7Step`. -/
theorem mapsTo_algo7_invariantSet {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) :
    Set.MapsTo (algo7Step prox_f prox_g)
      (algo7InvariantSet prox_f) (algo7InvariantSet prox_f) := by
  intro ξ _
  rfl

/-- `shift67 prox_f` maps $H \times H \times H$ surjectively onto `algo7InvariantSet prox_f`. -/
theorem surjOn_shift67_invariantSet {H : Type*} [Zero H] (prox_f : H → H) :
    Set.SurjOn (shift67 prox_f) Set.univ (algo7InvariantSet prox_f) := by
  intro ξ hξ
  refine ⟨(0, 0, ξ.1), trivial, ?_⟩
  ext
  · rfl
  · exact hξ.symm

/-- `shift67 prox_f` induces a surjective semi-conjugacy from Algorithm 6 on $H \times H \times H$
onto the restriction of Algorithm 7 to `algo7InvariantSet prox_f`. -/
theorem semiconj_shift67_algo7InvariantSet {H : Type*} [AddCommGroup H]
    (prox_f prox_g : H → H) :
    IsDynamicalSemiconj
      (fun x : H × H × H ↦ (⟨shift67 prox_f x, rfl⟩ : algo7InvariantSet prox_f))
      (algo6Step prox_f prox_g)
      ((mapsTo_algo7_invariantSet prox_f prox_g).restrict _ _ _) := by
  intro x
  ext
  · exact congrArg Prod.fst (semiconj_shift67_algo6_algo7 prox_f prox_g x)
  · exact congrArg Prod.snd (semiconj_shift67_algo6_algo7 prox_f prox_g x)

/-- Every Koopman eigenvalue of Algorithm 7 restricted to `algo7InvariantSet prox_f` is a Koopman
eigenvalue of Algorithm 6. -/
theorem hasEigenvalue_koopmanOp_algo7InvariantSet_imp_algo6 (𝕜 : Type*) {H : Type*}
    [CommRing 𝕜] [AddCommGroup H] (prox_f prox_g : H → H) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue
      (koopmanOp 𝕜 (V := 𝕜) ((mapsTo_algo7_invariantSet prox_f prox_g).restrict _ _ _)) lam) :
    Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) (algo6Step prox_f prox_g)) lam := by
  refine hasEigenvalue_koopmanOp_of_semiconj
    (semiconj_shift67_algo7InvariantSet prox_f prox_g) (fun ξ ↦ ?_) hlam
  obtain ⟨x, _, hx⟩ := surjOn_shift67_invariantSet prox_f ξ.2
  exact ⟨x, Subtype.ext hx⟩

/-- Specialization to canonical Moreau–Yosida proximal operators `VariationalAnalysis.proximalOp`
and Douglas–Rachford splitting `MonotoneOperator.drOperator`: when $\mathrm{prox}_f = J_A$ and
$\mathrm{prox}_g = J_B$ on a real vector space $H$, the third component $x_3^{k+1}$ of
Algorithm 6 coincides with the Douglas–Rachford operator `MonotoneOperator.drOperator B A 1 1`. -/
theorem algo6Step_snd_snd_eq_drOperator {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (x : H × H × H) :
    (algo6Step (MonotoneOperator.resolvent A 1) (MonotoneOperator.resolvent B 1) x).2.2 =
      MonotoneOperator.drOperator B A 1 1 x.2.2 := by
  rw [MonotoneOperator.drOperator_eq_add_smul_sub]
  dsimp only [algo6Step]
  have h2 : (2 : ℝ) • MonotoneOperator.resolvent A 1 x.2.2 =
      MonotoneOperator.resolvent A 1 x.2.2 + MonotoneOperator.resolvent A 1 x.2.2 :=
    two_smul ℝ _
  rw [one_smul, h2]
  abel

/-- Canonical instantiation of `semiconj_shift67_algo6_algo7` for Moreau–Yosida proximal operators
`VariationalAnalysis.proximalOp f 1` and `VariationalAnalysis.proximalOp g 1` on a normed real
space $H$. -/
theorem semiconj_shift67_proximalOp {H : Type*} [NormedAddCommGroup H]
    (f g : H → EReal) :
    Function.Semiconj (shift67 (VariationalAnalysis.proximalOp f 1))
      (algo6Step (VariationalAnalysis.proximalOp f 1) (VariationalAnalysis.proximalOp g 1))
      (algo7Step (VariationalAnalysis.proximalOp f 1) (VariationalAnalysis.proximalOp g 1)) :=
  semiconj_shift67_algo6_algo7 _ _

/-- Trajectory shift correspondence (`Section 3.4`, Eq. (14)) specialized to Moreau–Yosida
proximal operators `VariationalAnalysis.proximalOp`. -/
theorem iterate_algo7_shift67_proximalOp_eq {H : Type*} [NormedAddCommGroup H]
    (f g : H → EReal) (k : ℕ) (x₀ : H × H × H) :
    ((algo7Step (VariationalAnalysis.proximalOp f 1) (VariationalAnalysis.proximalOp g 1))^[k]
        (shift67 (VariationalAnalysis.proximalOp f 1) x₀)).1 =
      ((algo6Step (VariationalAnalysis.proximalOp f 1)
          (VariationalAnalysis.proximalOp g 1))^[k] x₀).2.2 ∧
    ((algo7Step (VariationalAnalysis.proximalOp f 1) (VariationalAnalysis.proximalOp g 1))^[k]
        (shift67 (VariationalAnalysis.proximalOp f 1) x₀)).2 =
      ((algo6Step (VariationalAnalysis.proximalOp f 1)
          (VariationalAnalysis.proximalOp g 1))^[k + 1] x₀).1 :=
  iterate_algo7_shift67_eq _ _ k x₀

/-- Koopman eigenvalue preservation (`Lemma 1`, Section 3.4) specialized to Moreau–Yosida
proximal operators on the invariant manifold `algo7InvariantSet`. -/
theorem hasEigenvalue_koopmanOp_algo7InvariantSet_proximalOp_imp_algo6 (𝕜 : Type*) {H : Type*}
    [CommRing 𝕜] [NormedAddCommGroup H] (f g : H → EReal) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue
      (koopmanOp 𝕜 (V := 𝕜)
        ((mapsTo_algo7_invariantSet (VariationalAnalysis.proximalOp f 1)
          (VariationalAnalysis.proximalOp g 1)).restrict _ _ _)) lam) :
    Module.End.HasEigenvalue
      (koopmanOp 𝕜 (V := 𝕜)
        (algo6Step (VariationalAnalysis.proximalOp f 1)
          (VariationalAnalysis.proximalOp g 1))) lam :=
  hasEigenvalue_koopmanOp_algo7InvariantSet_imp_algo6 𝕜 _ _ hlam

/-- Instantiation of `semiconj_shift67_proximalOp` for the $\ell_2$-norm objective
$g = \|\cdot\|_2$ from Figure 5. -/
theorem semiconj_shift67_proximalOp_norm {H : Type*} [NormedAddCommGroup H]
    (f : H → EReal) :
    Function.Semiconj (shift67 (VariationalAnalysis.proximalOp f 1))
      (algo6Step (VariationalAnalysis.proximalOp f 1)
        (VariationalAnalysis.proximalOp (fun z : H ↦ (‖z‖ : EReal)) 1))
      (algo7Step (VariationalAnalysis.proximalOp f 1)
        (VariationalAnalysis.proximalOp (fun z : H ↦ (‖z‖ : EReal)) 1)) :=
  semiconj_shift67_proximalOp f _

/-- Closed-form block soft-thresholding update for the second coordinate $x_2^{k+1}$ of
Algorithm 6 when $g = \|\cdot\|_2$ on a real inner product space (,
Figure 5). -/
theorem algo6Step_proximalOp_norm_snd_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (x : H × H × H) :
    (algo6Step (VariationalAnalysis.proximalOp f 1)
      (VariationalAnalysis.proximalOp (fun z : H ↦ (‖z‖ : EReal)) 1) x).2.1 =
      let y := (2 : ℝ) • VariationalAnalysis.proximalOp f 1 x.2.2 - x.2.2
      if ‖y‖ ≤ 1 then 0 else (1 - (1 : ℝ) / ‖y‖) • y := by
  dsimp only [algo6Step]
  rw [← two_smul ℝ (VariationalAnalysis.proximalOp f 1 x.2.2),
    VariationalAnalysis.proximalOp_norm zero_lt_one]
  simp only [NNReal.coe_one]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

end InvariantManifolds

end Papers.arxiv_2209_06374
