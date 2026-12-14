module

public import Hilbert16.Flags.Intrinsic.DeckSelect
public import Hilbert16.Flags.ProfileOrigin

@[expose] public section

/-! Restoring the seam profile and prescribing its first Taylor
coefficients preserve the exact phase and all geometric margins
at an interpolated point. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {B : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)} {D : L.Deck m ι}
  (h : P.Origin bg y T φ d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (ha : D.a = T.anchor)

include h hg ha
theorem Origin.selects
    (ht : ∀ᶠ x in m,D.seed x (T.place x)=T.ord x)
    (he : ∀ᶠ x in m,D.seed x ∘ Complex.ofReal =ᶠ[𝓝 (T.place x).re] ψ x ∘ Complex.ofReal)
    (hc : ∀ᶠ x in m,Contact k (ψ x) (φ x) (T.place x).re) (hk : 1 ≤ k) :
    D.Selects bg T := by
  refine ⟨ha,ht,?_,h.seed.height⟩
  have hs := ArcCenters.near_background hg h.seed.value
  filter_upwards [ht,he,hc,h.target.reach,h.seed.regular,hs] with x ht he hc hu hr hs
  let Q := request d (φ x) (T.place x) (T.ord x)
  have h₀ : lift Q.center = φ x (T.place x).re := hr.2.self_of_nhds
  have h₁ : lift (Q.jets 0) = deriv (φ x) ((T.place x).re:ℂ) := by
    change lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hr.1 hr.2,iteratedDeriv_one]
  change T.Reaches bg x (lift Q.center) (lift (Q.jets 0)) at hu
  rw [h₀,h₁] at hu
  refine ⟨fun i hi => (congrArg (bg i) ht).trans (hu.target i hi),
    fun i hi => (congrArg (bg i) (he.self_of_nhds.trans hc.base)).trans (hu.center i hi),fun i hi => ?_⟩
  have hd : HasDerivAt (ψ x) (deriv (φ x) ((T.place x).re:ℂ)) ((T.place x).re:ℂ) := by
    have hh := hc.agrees 1 hk
    rw [iteratedDeriv_one,iteratedDeriv_one] at hh
    rw [← hh];exact hc.left.differentiableAt.hasDerivAt
  have hh := (hs i hi).differentiableAt.hasFDerivAt
  rw [← hc.base] at hh
  have hj := (hh.comp_hasDerivAt _ hd).comp_ofReal
  rw [hc.base] at hj
  exact ⟨_,hj.congr_of_eventuallyEq (he.fun_comp (bg i)),hu.speed i hi⟩

omit h hg ha in
def interpolant (y : ι→ℝ) (T : L.TargetFamily m B (Y:=ι→ℂ)) (φ : β→ℂ→ι→ℂ) (d : ℕ) (x : β) :=
  (request d (φ x) (T.place x) (T.ord x)).path y 1 0

theorem Origin.interpolated (hd : k+2 ≤ d)
    (hc : ∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re)
    (he : D.seed = fun x => predictFrom k (ψ x) (interpolant y T φ d x)) :
    D.Selects bg T := by
  refine h.selects hg ha ?_ (.of_forall fun x => .of_forall fun t => ?_) hc (by omega)
  · obtain ⟨C,hC⟩ := h.seed.accurate
    filter_upwards [h.seed.regular,hC,hc] with x hx hC hc
    have hu := request_contact (d:=d) (y:=y) (b:=T.ord x) hx.1 hx.2
    have hv : Contact (k+2) (interpolant y T φ d x) (φ x) (T.place x).re :=
      ⟨hu.left,hu.right,fun j hj => hu.agrees j (hj.trans hd)⟩
    simp only [he,(hc.trans hv.symm).hit le_rfl]
    exact (request d (φ x) (T.place x) (T.ord x)).hits y 1 one_ne_zero (request_close hx.1 hx.2 hC)
  change D.seed x t=ψ x t
  simp only [he,predictFrom_axis]

end Hilbert16.Flags.Layout.Profile
