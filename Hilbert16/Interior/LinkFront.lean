module

public import Hilbert16.Interior.LinkRadius
public import Hilbert16.Interior.LinkDecode

@[expose] public section

/-! # Displaced opposing layers at a growing passage length -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q} {O : Domain Q} {K : Set Q} {ρ : ℝ}
    {G : B.Kit O K ρ ρ} {A : Germ B p} (h : Fits A G)
    {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Model.Point Q n}

def Germ.length (A : Germ B p) : Model.Point Q n →L[ℝ] ℝ := A.T.grid.s • slot 0

include h in
theorem front (H : Bridge.Clock C (A.length ∘ q ∘ C.back)) {d : ℝ}
    (hs : closedBall p d ⊆ O.U) (hd : d < G.cap)
    (hk : ∀ᶠ i in atTop, dist (key (hits C q i)) (Anchor p) ≤ d/2) (hp : 0 < d) :
    Displaced C q (endpoint (B.model true).field) := by
  let k := keyCLM (Q := Q) (n := n)
  let D := param (coordinates (Base Q)) (n+1)
  have hb : ∀ᶠ i in atTop, ‖k (hits C q i)‖ ≤ d/2 + ‖Anchor (n := n) p‖ := by
    filter_upwards [hk] with i hi
    rw [dist_eq_norm] at hi
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hi _)
  obtain ⟨Y⟩ := Links.key C q k D hb
  have hy : dist Y.value (Anchor p) ≤ d/2 :=
    le_of_tendsto ((limit_hits C q Y.limit).dist tendsto_const_nhds) hk
  have hv : d ≤ A.d := hd.le.trans (G.small.trans h.small)
  have hm := A.T.inside Y.value (hy.trans ((half_le_self hp.le).trans ((hv.trans A.narrow).trans A.small)))
  refine Y.one (Links.layer A.T.D) A.length H (isOpen_ball.mem_nhds hm) isClosed_closedBall A.analytic ?_
  have hu := (Y.limit.dist tendsto_const_nhds).eventually_lt_const (hy.trans_lt (half_lt_self hp))
  have hr := (high C q A.length H).eventually_gt_atTop (A.T.grid.s * max 1 A.T.threshold)
  filter_upwards [hu,hr] with u hu hr
  let x := arg C q u
  change dist (key x) (Anchor p) < d at hu
  have hl : max 1 A.T.threshold < Model.slots 0 x := (mul_lt_mul_iff_right₀ A.T.grid.pos).mp hr
  have hf := in_domain G hs hd hu.le ((le_max_left _ _).trans_lt hl)
  have he := h.endpoint hf ((le_max_right _ _).trans_lt hl)
  have ht := substitute trim analytic_trim (same B true) (w := x)
    (G.solves true (Model.domain_sub O G.subset G.pos hf.1.1))
  let s := (A.T.endpoint (Model.slots 0 x) (key x)).re
  change |s| ≤ A.r ∧ A.T.endpoint (Model.slots 0 x) (key x) = s ∧
    endpoint (B.model true).field (freeze x) = decode B A.H (key x,s) at he
  refine ⟨s,?_,he.2.1,analytic_endpoint ht.1,ht.2.trans he.2.2⟩
  change dist (key x,s) (Anchor p,0) ≤ A.r
  rw [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨hu.le.trans (hv.trans A.narrow),he.1⟩

end Hilbert16.Interior.Links.Normal
