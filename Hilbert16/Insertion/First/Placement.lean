module

public import Hilbert16.Insertion.First.Direction
public import Hilbert16.Insertion.First.Rank
public import Hilbert16.Insertion.PlacementFormula

@[expose] public section

/-! Select the initial solve from bounds at the unperturbed
centre. The chosen finite-depth correction preserves the width
up to a factor tending to one. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)

abbrev start : C.Start v.W v.c σ hσ P.position := P.active

theorem projects : ∀ᶠ i in atTop, (C.upper v.W).original (P.position i) = X.box.atHit (σ i) := by
  filter_upwards [P.original] with i hi
  rw [position,C.raise_original,hi]
  exact Prod.ext rfl (A.read_coords _)

theorem picked_pivot :
    (pivot C.C ∘ (C.upper v.W).original ∘ P.position) =ᶠ[atTop] C.site.w ∘ σ :=
  P.projects.mono fun _ hi => (congrArg _ hi).trans (read_pivot C.C _)

include w a hτ hv hu in
theorem signed : P.start.field ∈ K.algebra P.top.chart :=
  P.start.signed_of_widths w a N (P.widths hτ hv hu)

include d w a hτ hv hu in
theorem escaped (hb : Core X.box.ranges X.graph.state) (hn : ∀ᶠ i in atTop, C.site.w (σ i) ≠ 0) :
    ∃ S : P.start.Return, S.Escape := by
  apply P.start.escape d w (P.signed w a hτ hv hu) hb
  filter_upwards [P.picked_pivot,hn] with i hi hn
  exact fun he => hn (hi.symm.trans he)

variable {b : Exponent (B.system.n+1)}
include hτ in
theorem picked_width (he : 0 < b) (hμ : N.Visible (B.chart.values (B.chart.W.monomial b) ∘ τ)) :
    Tendsto (fun i => B.system.W.monomial b ((C.upper v.W).physical (P.position i)) /
      B.chart.W.monomial b (B.box.atHit (τ i))) atTop (𝓝 1) := by
  change N.Visible (B.graph.W.monomial b ∘ B.box.atHit ∘ τ) at hμ
  change Tendsto (fun i => _ / B.graph.W.monomial b (B.box.atHit (τ i))) _ _
  rw [B.graph.mono] at hμ ⊢
  exact P.ratio hτ (B.system.weight_roots he) hμ

include d w a hτ hv hu in
theorem bounded (he : 0 < b) (hμ : N.Visible (B.chart.values (B.chart.W.monomial b) ∘ τ)) {M : ℝ}
    (hr : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * B.chart.W.monomial b (B.box.atHit (τ i))) :
    ∃ S : P.start.Return, S.Bounded b := by
  apply P.start.bounded d w a (P.signed w a hτ hv hu) he (M := 2*|M|)
  filter_upwards [P.picked_pivot,hr,(P.picked_width hτ he hμ).eventually (eventually_ge_nhds (show (1/2:ℝ)<1 by norm_num))]
    with i hi hr ht
  let u := B.system.W.monomial b ((C.upper v.W).physical (P.position i))
  let q := B.chart.W.monomial b (B.box.atHit (τ i))
  have h₁ : 0 < u := B.system.W.pos _ _
  have h₂ : 0 < q := B.chart.W.pos _ _
  have hb : q ≤ 2*u := by
    have hh : (1/2:ℝ)*q ≤ u := (le_div_iff₀ h₂).mp ht
    linarith
  change |(pivot C.C ∘ (C.upper v.W).original ∘ P.position) i / u| ≤ _
  rw [hi,abs_div,abs_of_pos h₁,div_le_iff₀ h₁]
  calc
    _ ≤ M*q := hr
    _ ≤ |M| * (2*u) := mul_le_mul (le_abs_self M) hb h₂.le (abs_nonneg _)
    _ = _ := by ring

end Hilbert16.Insertion.Vertex.Centre.Placement
