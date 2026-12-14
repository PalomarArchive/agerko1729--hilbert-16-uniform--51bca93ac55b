module

public import Hilbert16.Flags.Segment.Fence
public import Hilbert16.Flags.Segment.Drift
public import Hilbert16.Flags.Zone.Budget
public import Hilbert16.Flags.FrozenRing

@[expose] public section

/-! An entire flank can be displaced using a slightly weaker
side buffer. The envelope of every family of vector displacements
preserves both border filters. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder

namespace TargetFamily
variable {U : L.TargetFamily m B («Y»:=ι→ℂ)} {k : ℕ}
omit [l.NeBot] in
lemma TargetJets.pull_border {γ : Type} {s : Filter γ} {π : γ → β} (h : P.TargetJets bg Q)
    (hπ : Tendsto π s m) : (P.reindex hπ).TargetJets bg (Q ∘ π) :=
  ⟨h.pos,hπ.eventually h.place,hπ.eventually h.target,(hπ.eventually h.reach).mono fun _ h => ⟨h.target,h.center,h.speed⟩⟩

omit [l.NeBot] in
lemma receding_pull {γ : Type} {s : Filter γ} {π : γ → β} (h : Gaussian.Request.Receding Q y C m)
    (hπ : Tendsto π s m) : Gaussian.Request.Receding (Q ∘ π) y C s :=
  ⟨h.value.comp hπ,h.jets.comp hπ,h.height.comp hπ,hπ.eventually h.accurate⟩

include hc

theorem Shift.rims (h : P.Shift U k) (S : P.Attains bg univ)
    (hU : U.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (hk : p ≤ (k:ℝ)) (i : Fin (n+1)) : P.rim i p ≤ U.rim i (p+1) := by
  let r := P.rim i p
  have he : Tendsto id r m := tendsto_id.mono_left (P.rim_le i p)
  have hw (A : ℝ) (ha : M ≤ A) : ∀ᶠ x in r,U.place x ∈ L.targetZone (U.anchor x) (U.background x) A B (p+1) i :=
    ((h.reindex he).zone (S.reindex he) (by linarith [hc.fixed.large]) hp (lt_add_one p) hk (P.rim_zone i p A)).mono
      fun _ h => h.1
  have hv : ∀ᶠ x in r,∀ j < i,0 ≤ ((U.point x).1 j).re := by
    have hh := (hU.pull_border he).budget_zone (receding_pull ht he) hc.analytic hc.symm hc.fixed le_rfl
      (hp.trans (lt_add_one p).le) (hw M le_rfl)
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact ((hh.large j hj.le).eventually_ge_atTop 0).mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  refine le_inf (le_inf (P.rim_le i p) (le_iInf fun A => le_principal_iff.mpr ?_)) (map_le_iff_le_comap.mp ?_)
  · filter_upwards [hw (max M A) (le_max_left _ _),hv] with x hx hy
    exact ⟨hx.1,hx.2.trans (U.wall_antitone i hy (p+1) (le_max_right ..))⟩
  have ha : Tendsto (fun x => U.margin i x-P.margin i x) r (𝓝 0) :=
    (h.reindex he).margin_close (S.reindex he) ((P.rim_zone i p M).mono fun _ h => h.1.2.1)
  change Tendsto (U.margin i) r (𝓝 0)
  simpa only [sub_add_cancel,add_zero] using ha.add (P.rim_margin i p)

omit hc [l.NeBot] [Fintype ι]
variable (P) {γ : Type} (u : γ → β)
theorem border_comap (p i side) :
    comap u (P.border p i side) ≤ (P.reindex (tendsto_comap (f:=u))).border p i side := by
  cases side
  · intro s hs
    apply eventually_comap.mpr
    apply eventually_bind.mpr
    filter_upwards [eventually_bind.mp hs] with ε he
    refine eventually_inf_principal.mpr ?_
    filter_upwards [eventually_comap.mp (eventually_inf_principal.mp he)] with x hx hw z hz
    subst x
    exact hx z rfl hw
  have h : Tendsto u (comap u (P.rim i p)) (P.rim i p) := tendsto_comap
  exact le_inf (le_inf (comap_mono (P.rim_le i p)) (le_iInf fun A => le_principal_iff.mpr (h.eventually (P.rim_zone i p A))))
    (map_le_iff_le_comap.mp ((P.rim_margin i p).comp h))

end TargetFamily
end Hilbert16.Flags.Layout









