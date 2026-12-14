module

public import Hilbert16.Insertion.First.Ready

@[expose] public section

/-! Choose the trial accuracy and depth before choosing an
outer solution or a caller's visibility floor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)

variable {τ : ℕ → ℕ} {e : Exponent (I.Y.system.n+1)} {L N : HitFloor}

theorem width_order (he : I.lift.width = I.Y.chart.W.monomial e) : 0 < e := by
  have ht := I.lift.small.comp I.Y.box.hits
  rw [he] at ht
  rcases lt_trichotomy e 0 with hn|rfl|hp
  · exact (not_tendsto_nhds_of_tendsto_atTop ((I.Y.chart.W.large hn _).comp I.Y.box.hits) _ ht).elim
  · rw [Scales.one] at ht
    exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) ht)).elim
  exact hp

structure Choice (hτ : StrictMono τ) (e : Exponent (I.Y.system.n+1)) (N : HitFloor) where
  L : HitFloor
  v : View C.lower {C.C.H} I.Y L ∅
  align : v.address =ᶠ[I.Y.box.nearby] I.lift.forward
  s : v.Surface
  t : C.Raised (input_goes v)
  r : Trials v s t
  n : ℕ
  k : ℕ
  P : Placement r (I.lift.inc.comp hτ) τ N n k
  ready : P.Ready
  replay : ∀ S : P.start.Return, P.Accurate S → Nonempty (P.Replay S e)

include d w a hb hr in
theorem choose (hτ : StrictMono τ) (he : I.lift.width = I.Y.chart.W.monomial e) (hL : L.Visible C.site.mass)
    (hs : N.Visible (L.r ∘ I.lift.σ ∘ τ)) (hμ : N.Visible (I.lift.widths ∘ τ)) {M : ℝ}
    (hm : ∀ᶠ i in atTop, |I.lift.heights (τ i)| ≤ M * N.r i) : Nonempty (I.Choice hτ e N) := by
  let J := L.pull I.result.R.inc.tendsto_atTop
  have hv : N.Visible (J.r ∘ τ) := by
    rw [I.index] at hs
    exact hs
  have hu : N.Visible (I.Y.chart.values (I.Y.chart.W.monomial e) ∘ τ) := by rwa [← he]
  obtain ⟨v,s,hv',sq,hW,ord⟩ := I.ordered_square d w a hL hb
  obtain ⟨t⟩ := C.raised_contact (input_goes v)
  obtain ⟨r⟩ := exists_trials v s d w hb t
  have hi : ∀ᶠ i in atTop, v.address (I.Y.box.atHit (τ i)) = A.rest.atHit (I.lift.σ (τ i)) :=
    hτ.tendsto_atTop.eventually (((I.Y.box.hits.eventually (hv'.filter_mono I.Y.box.ranges_le_nearby)).and I.lift.hit).mono
      fun _ h => h.1.trans h.2)
  have hf (j : ℕ) (hj : j ≤ m) : Core I.Y.box.ranges (C.oldCoefficient v.W e j ∘ v.p) :=
    (I.coefficient_core ⟨L,hL⟩ d w j hj).germ (eventually_bind.mp (I.coefficient_eq v hv' he j).symm)
  have ht := I.lift.inc.comp hτ
  obtain ⟨k₀,hk⟩ := r.placed_control d w hτ.tendsto_atTop hv hb ht sq hi hm
  have h := hr r ht N hb hτ (I.width_order he) hf ord sq hW hv hu hi hm
  obtain ⟨k,hk₀,hn⟩ := ((eventually_ge_atTop k₀).and h).exists
  obtain ⟨n,hp,hc,⟨P⟩⟩ := (hn.and (hk.and (r.place ht d w a hb sq hτ.tendsto_atTop hi hv hm k))).exists
  exact ⟨J,v,hv',s,t,r,n,k,P,⟨hb,hτ.tendsto_atTop,hv,hW,sq,hc k hk₀ P⟩,hp P⟩

end Hilbert16.Insertion.Vertex.Centre.Image

