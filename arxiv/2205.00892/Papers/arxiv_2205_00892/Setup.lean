module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Banach
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.GraphDimension.HolderOscillation

/-!
# Setup and Preliminaries for arXiv:2205.00892

Formalizes Section 2 preliminaries and the vector-valued Fractal Interpolation Function (FIF)
setup from Manuj Verma, Amit Priyadarshi, and Saurabh Verma, *"Vector-valued fractal functions:
Fractal dimension and Fractional calculus"* (`arXiv:2205.00892`):

- `proposition_loc_dim` (Section 2, Proposition `\ref{loc}`): upper bound on the Hausdorff
  dimension of a finite Borel measure via $\mu$-a.e. upper bounds on the lower local dimension.
- `theorem_holder_graph_dim` (Section 2, Falconer's theorem): upper box dimension bound
  $\overline{\dim}_B(G(f)) \le 2 - \sigma$ for $\sigma$-Hölder continuous functions on $[0, 1]$.
- `FIFSetup`: data points $\{(x_i, \mathbf{y}_i)\}_{i=0}^N$ with $x_0 < x_1 < \dots < x_N$,
  vertical scaling factors $\alpha_k \in (-1, 1)$, continuous perturbations
  $q_k : J \to \mathbb{R}^M$ satisfying endpoint join-up conditions, the resulting FIF
  $h : \mathbb{R} \to \mathbb{R}^M$, its functional and self-referential equations, and its
  graph $G(h)$.
- `FIFSetup.shearedSpace` and `theorem_W_K` (Section 3, Theorem `\ref{W_K}`): the sheared metric
  $d_*$ on $J \times \mathbb{R}^M$, completeness of $(J \times \mathbb{R}^M, d_*)$, and strict
  contractivity of each branch map $W_k(t, \mathbf{z}) = (P_k(t), F_k(t, \mathbf{z}))$ with
  contraction ratio $\max\{|a_k|, |\alpha_k|\} < 1$ when $N \ge 2$ (at least three nodes).
-/

@[expose] public section

namespace Papers.arxiv_2205_00892

open Dynamics MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 2 Preliminaries -/

/-- **Section 2, Proposition `\ref{loc}`** (Falconer, *Techniques in Fractal Geometry*):
for any finite Borel measure $\mu$ on a second-countable metric space $X$ (in particular
$\mathbb{R}^n$), the Hausdorff dimension of $\mu$ is bounded above by the infimum of all $s$
such that $\underline{\dim}_{\mathrm{loc}}\mu(x) \le s$ for $\mu$-almost every $x$. -/
theorem proposition_loc_dim {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    upperMeasureHausdorffDim μ ≤
      sInf {s : ℝ≥0∞ | ∀ᵐ x ∂μ, lowerPointwiseDim μ x ≤ s} := by
  refine le_sInf fun s hs ↦ ?_
  by_cases hs_top : s = ⊤
  · subst hs_top; exact le_top
  · lift s to ℝ≥0 using hs_top
    have hs' : ∀ᵐ x ∂μ, lowerPointwiseDim μ x ≤ ENNReal.ofReal (s : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]; exact hs
    simpa only [ENNReal.ofReal_coe_nnreal] using
      upperMeasureHausdorffDim_le_of_ae_lowerPointwiseDim_le s.coe_nonneg hs'

/-- **Section 2, Theorem (Falconer)**: if $f : [0, 1] \to \mathbb{R}$ is Hölder continuous with
exponent $\sigma \in (0, 1)$, then $\overline{\dim}_B(G(f)) \le 2 - \sigma$. -/
theorem theorem_holder_graph_dim {f : ℝ → ℝ} {σ : ℝ≥0} {C : ℝ≥0}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hf : HolderOnWith C σ f (Icc (0 : ℝ) 1)) :
    Metric.upperBoxDim (Set.graphOn f (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal (2 - (σ : ℝ)) := by
  have h := upperBoxDim_graphOn_Icc_le_of_holderOnWith hσ0 hσ1.le hf
  simpa only [sub_zero] using h

/-! ### Section 2.2 Vector-Valued Fractal Interpolation Functions -/

/-- Data defining a vector-valued affine-horizontal Fractal Interpolation Function (FIF) on
$J = [x_0, x_N]$ with $N + 1$ partition nodes $x_0 < x_1 < \dots < x_N$ ($N \ge 1$) and values
in $\mathbb{R}^M$ (`EuclideanSpace ℝ (Fin M)`). Note that the paper indexes nodes from $1$ to $N$
with $T = \{1, \dots, N-1\}$; here `N` denotes the number of subintervals (`Fin N` $= T$). -/
structure FIFSetup (N M : ℕ) [NeZero N] where
  /-- Strictly increasing partition nodes $x_0 < x_1 < \dots < x_N$. -/
  x : Fin (N + 1) → ℝ
  /-- Interpolation ordinates $\mathbf{y}_i \in \mathbb{R}^M$. -/
  y : Fin (N + 1) → EuclideanSpace ℝ (Fin M)
  /-- Vertical scaling factors $\alpha_k \in (-1, 1)$ for $k \in \mathrm{Fin}\,N$. -/
  α : Fin N → ℝ
  /-- Continuous vertical perturbation maps $q_k : J \to \mathbb{R}^M$. -/
  q : Fin N → ℝ → EuclideanSpace ℝ (Fin M)
  /-- Strict monotonicity of the partition nodes. -/
  hx_strict : StrictMono x
  /-- Vertical contractivity $|\alpha_k| < 1$ for all $k \in \mathrm{Fin}\,N$. -/
  hα_contr : IsRBVerticallyContractive α
  /-- Continuity of each $q_k$ on $J = [x_0, x_N]$. -/
  hq_cont : ∀ k : Fin N, ContinuousOn (q k) (Icc (x 0) (x (Fin.last N)))
  /-- Endpoint join-up conditions $q_k(x_0) = \mathbf{y}_k - \alpha_k \mathbf{y}_0$ and
  $q_k(x_N) = \mathbf{y}_{k+1} - \alpha_k \mathbf{y}_N$. -/
  hq_join : IsBanachFIFEndpointJoined x y α q

namespace FIFSetup

variable {N M : ℕ} [NeZero N] (S : FIFSetup N M)

/-- The compact base interval $J = [x_0, x_N]$. -/
def domain : Set ℝ := Icc (S.x 0) (S.x (Fin.last N))

lemma domain_def : S.domain = Icc (S.x 0) (S.x (Fin.last N)) := rfl

/-- The $k$-th subinterval $J_k = [x_k, x_{k+1}]$. -/
def subInterval (k : Fin N) : Set ℝ := Icc (S.x k.castSucc) (S.x k.succ)

lemma subInterval_def (k : Fin N) : S.subInterval k = Icc (S.x k.castSucc) (S.x k.succ) := rfl

/-- Nonemptiness of the base interval $J = [x_0, x_N]$. -/
lemma domain_nonempty : S.domain.Nonempty :=
  nonempty_Icc.mpr (S.hx_strict.monotone (Fin.zero_le _))

/-- Strict inequality $x_0 < x_N$ between the endpoints of $J$. -/
lemma x_zero_lt_last : S.x 0 < S.x (Fin.last N) :=
  S.hx_strict (Fin.lt_def.mpr (NeZero.pos N))

/-- Horizontal scaling factor $a_k = (x_{k+1} - x_k) / (x_N - x_0) \in (0, 1)$. -/
noncomputable def a (k : Fin N) : ℝ := fifScaleCoeff S.x k

lemma a_def (k : Fin N) : S.a k = fifScaleCoeff S.x k := rfl

/-- Horizontal shift $d_k = x_k - a_k x_0$. -/
noncomputable def d (k : Fin N) : ℝ := fifShiftCoeff S.x k

lemma d_def (k : Fin N) : S.d k = fifShiftCoeff S.x k := rfl

/-- Affine horizontal contraction $P_k(t) = a_k t + d_k$ mapping $J$ onto $J_k$. -/
noncomputable def P (k : Fin N) (t : ℝ) : ℝ := fifSubMap S.x k t

lemma P_def (k : Fin N) : S.P k = fifSubMap S.x k := rfl

lemma P_apply (k : Fin N) (t : ℝ) : S.P k t = fifSubMap S.x k t := rfl

/-- Inverse affine map $P_k^{-1}(t) = (t - d_k) / a_k$ mapping $J_k$ onto $J$. -/
noncomputable def PInv (k : Fin N) (t : ℝ) : ℝ := fifSubInvMap S.x k t

lemma PInv_def (k : Fin N) : S.PInv k = fifSubInvMap S.x k := rfl

lemma PInv_apply (k : Fin N) (t : ℝ) : S.PInv k t = fifSubInvMap S.x k t := rfl

/-- Vertical branch map $F_k(t, \mathbf{z}) = \alpha_k \mathbf{z} + q_k(t)$. -/
noncomputable def F (k : Fin N) (t : ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  S.α k • z + S.q k t

/-- Full IFS branch map $W_k(t, \mathbf{z}) = (P_k(t), F_k(t, \mathbf{z}))$ on
$\mathbb{R} \times \mathbb{R}^M$. -/
noncomputable def W (k : Fin N) (p : ℝ × EuclideanSpace ℝ (Fin M)) :
    ℝ × EuclideanSpace ℝ (Fin M) :=
  (S.P k p.1, S.F k p.1 p.2)

/-- Positivity of the horizontal scaling factor $a_k > 0$. -/
lemma a_pos (k : Fin N) : 0 < S.a k := fifScaleCoeff_pos S.hx_strict k

/-- For $N \ge 2$ (at least three partition nodes), $a_k < 1$ for every $k \in \mathrm{Fin}\,N$. -/
lemma a_lt_one (hN : 2 ≤ N) (k : Fin N) : S.a k < 1 :=
  fifScaleCoeff_lt_one_of_two_le hN S.hx_strict k

/-- Left endpoint identity $P_k(x_0) = x_k$. -/
lemma P_zero (k : Fin N) : S.P k (S.x 0) = S.x k.castSucc :=
  fifSubMap_zero S.x k

/-- Right endpoint identity $P_k(x_N) = x_{k+1}$. -/
lemma P_last (k : Fin N) : S.P k (S.x (Fin.last N)) = S.x k.succ :=
  fifSubMap_last S.hx_strict k

/-- Image identity $P_k(J) = J_k$. -/
lemma image_P_domain (k : Fin N) : S.P k '' S.domain = S.subInterval k :=
  image_fifSubMap_Icc S.hx_strict k

/-- $P_k$ maps $J$ into $J$. -/
lemma P_mem_domain (k : Fin N) {t : ℝ} (ht : t ∈ S.domain) : S.P k t ∈ S.domain :=
  fifSubMap_mem_domain S.hx_strict k ht

/-- Left-inverse identity $P_k^{-1}(P_k(t)) = t$. -/
lemma PInv_P (k : Fin N) (t : ℝ) : S.PInv k (S.P k t) = t :=
  fifSubInvMap_fifSubMap S.hx_strict k t

/-- Right-inverse identity $P_k(P_k^{-1}(t)) = t$. -/
lemma P_PInv (k : Fin N) (t : ℝ) : S.P k (S.PInv k t) = t :=
  fifSubMap_fifSubInvMap S.hx_strict k t

/-- $P_k^{-1}$ maps $J_k$ into $J$. -/
lemma PInv_mem_domain (k : Fin N) {t : ℝ} (ht : t ∈ S.subInterval k) :
    S.PInv k t ∈ S.domain := by
  have himg : t ∈ S.P k '' S.domain := (S.image_P_domain k).symm ▸ ht
  rcases himg with ⟨s, hs, rfl⟩
  simpa only [S.PInv_P k s] using hs

/-- The unique vector-valued Fractal Interpolation Function $h : \mathbb{R} \to \mathbb{R}^M$
associated with `S`. -/
noncomputable def h : ℝ → EuclideanSpace ℝ (Fin M) :=
  univariateBanachFIF S.hx_strict S.hα_contr S.hq_cont S.hq_join

/-- Continuity of the FIF $h$ on $J = [x_0, x_N]$. -/
lemma continuousOn_h : ContinuousOn S.h S.domain :=
  continuousOn_univariateBanachFIF S.hx_strict S.hα_contr S.hq_cont S.hq_join

/-- Interpolation property $h(x_i) = \mathbf{y}_i$ at every partition node
$i \in \mathrm{Fin}(N+1)$. -/
lemma h_node (i : Fin (N + 1)) : S.h (S.x i) = S.y i :=
  univariateBanachFIF_node S.hx_strict S.hα_contr S.hq_cont S.hq_join i

/-- Forward functional equation $h(P_k(t)) = \alpha_k h(t) + q_k(t)$ for $t \in J$. -/
lemma h_functional (k : Fin N) {t : ℝ} (ht : t ∈ S.domain) :
    S.h (S.P k t) = S.α k • S.h t + S.q k t :=
  univariateBanachFIF_fifSubMap_eq S.hx_strict S.hα_contr S.hq_cont S.hq_join k ht

/-- Self-referential equation $h(t) = \alpha_k h(P_k^{-1}(t)) + q_k(P_k^{-1}(t))$ for
$t \in J_k$. -/
lemma h_selfRef (k : Fin N) {t : ℝ} (ht : t ∈ S.subInterval k) :
    S.h t = S.α k • S.h (S.PInv k t) + S.q k (S.PInv k t) :=
  univariateBanachFIF_functional_eq S.hx_strict S.hα_contr S.hq_cont S.hq_join k ht

/-- Uniqueness characterization: any continuous function $g : \mathbb{R} \to \mathbb{R}^M$ on $J$
satisfying $g(P_k(t)) = \alpha_k g(t) + q_k(t)$ for all $k \in \mathrm{Fin}\,N$ and $t \in J$
coincides with $h$ on $J$. -/
lemma eqOn_h_iff {g : ℝ → EuclideanSpace ℝ (Fin M)} (hg : ContinuousOn g S.domain) :
    EqOn g S.h S.domain ↔
      ∀ k : Fin N, ∀ t ∈ S.domain, g (S.P k t) = S.α k • g t + S.q k t :=
  eqOn_univariateBanachFIF_iff S.hx_strict S.hα_contr S.hq_cont S.hq_join hg

/-- The graph $G(h) = \{(t, h(t)) : t \in J\} \subset \mathbb{R} \times \mathbb{R}^M$ of the FIF.
-/
noncomputable def graph : Set (ℝ × EuclideanSpace ℝ (Fin M)) := Set.graphOn S.h S.domain

lemma graph_def : S.graph = Set.graphOn S.h S.domain := rfl

/-- $G(h)$ equals `Dynamics.univariateBanachFIFGraph`. -/
lemma graph_eq_univariateBanachFIFGraph :
    S.graph = univariateBanachFIFGraph S.hx_strict S.hα_contr S.hq_cont S.hq_join := by
  ext ⟨t, z⟩
  simp [graph, Set.graphOn, domain, univariateBanachFIFGraph_def, h, eq_comm]

/-- Self-similarity of the FIF graph: $G(h) = \bigcup_{k \in \mathrm{Fin}\,N} W_k(G(h))$. -/
lemma iUnion_W_image_graph : (⋃ k : Fin N, S.W k '' S.graph) = S.graph := by
  ext ⟨t, z⟩
  simp only [mem_iUnion, mem_image, graph, Set.mem_graphOn, W, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨s, z'⟩, ⟨hs, hz'⟩, rfl, rfl⟩
    dsimp only at hs hz' ⊢
    subst hz'
    exact ⟨S.P_mem_domain k hs, S.h_functional k hs⟩
  · rintro ⟨ht, rfl⟩
    have ht_u : t ∈ ⋃ k : Fin N, S.subInterval k :=
      (iUnion_Icc_eq_Icc S.hx_strict.monotone).symm ▸ ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht_u
    have hs : S.PInv k t ∈ S.domain := S.PInv_mem_domain k hk
    refine ⟨k, (S.PInv k t, S.h (S.PInv k t)), ⟨hs, rfl⟩, S.P_PInv k t, ?_⟩
    exact (S.h_selfRef k hk).symm

/-! ### Section 3 Sheared Graph Space `(J × ℝ^M, d_*)` and Theorem `\ref{W_K}` -/

/-- The sheared graph space $(J \times \mathbb{R}^M, d_*)$ carrying the metric
$d_*((t_1, \mathbf{z}_1), (t_2, \mathbf{z}_2)) = |t_1 - t_2| + \|(\mathbf{z}_1 - h(t_1)) -
(\mathbf{z}_2 - h(t_2))\|$. -/
noncomputable abbrev shearedSpace :=
  ShearedGraphSpace (S.x 0) (S.x (Fin.last N))
    (fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ S.h t.1)

/-- The sheared branch map $W_k$ acting on `S.shearedSpace`. -/
noncomputable def shearedW (k : Fin N) : S.shearedSpace → S.shearedSpace :=
  shearedFIFBranch S.hx_strict S.α S.q
    (fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ S.h t.1) k

/-- **Section 3, Theorem `\ref{W_K}`**: for $N \ge 2$ (at least three partition nodes so
$a_k \in (0, 1)$), each branch map $W_k : (J \times \mathbb{R}^M, d_*) \to (J \times \mathbb{R}^M,
d_*)$ is a strict contraction with contraction ratio $\max\{|a_k|, |\alpha_k|\} < 1$. -/
theorem theorem_W_K (hN : 2 ≤ N) (k : Fin N) :
    ContractingWith (Real.toNNReal (max |S.a k| |S.α k|)) (S.shearedW k) := by
  have ha_eq : |S.a k| = fifScaleCoeff S.x k := abs_of_pos (S.a_pos k)
  rw [ha_eq]
  exact contractingWith_shearedFIFBranch_of_two_le hN S.hx_strict
    (S.hα_contr.abs_lt_one k) fun t ↦ S.h_functional k t.2

/-- The sheared FIF branch family forms a hyperbolic IFS on $(J \times \mathbb{R}^M, d_*)$ when
$N \ge 2$, and its attractor projects onto $G(h)$. -/
theorem sheared_ifs_attractor_eq (hN : 2 ≤ N) :
    let hw := isHyperbolicIFS_shearedFIFBranch_of_two_le
      (h := fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ S.h t.1)
      hN S.hx_strict S.hα_contr (fun k t ↦ S.h_functional k t.2)
    have _ : Nonempty (Icc (S.x 0) (S.x (Fin.last N))) :=
      ⟨⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩⟩
    (fun r : S.shearedSpace ↦ (r.toProd.1.1, r.toProd.2)) ''
        (hw.attractor : Set S.shearedSpace) = S.graph := by
  intro hw _
  rw [S.graph_eq_univariateBanachFIFGraph]
  exact (shearedBanachFIFAttractor_eq S.hx_strict S.hα_contr S.hq_cont S.hq_join hw).2

end FIFSetup

end Papers.arxiv_2205_00892
