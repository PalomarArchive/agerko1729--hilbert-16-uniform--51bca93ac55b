module

public import Hilbert16.Flags.Intrinsic.OriginSelect
public import Hilbert16.Flags.Intrinsic.SelectedChannels
public import Hilbert16.Flags.Variations.Restored

@[expose] public section

/-! A restored deck uses a lower-order geometric seed and an
independently interpolated input to each of its restored rows.
On choosing a larger side and angular margin it captures the
independent sample at every level. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t : ℕ}
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : P.Origin bg y T φ d)

def Origin.packet (h : P.Origin bg y T φ d) (ψ : β → ℂ → ι→ℂ) (t k : ℕ) : L.Deck m ι :=
  restored P L bg T.anchor h.far t k ψ (interpolant y T φ d)

local notation "D" => h.packet ψ t k
local notation "J" => interpolant y T φ d
private def Origin.atPilot (h : P.Origin bg y T φ d) (ψ : β → ℂ → ι→ℂ) (k : ℕ) : L.Deck m ι :=
  { h.packet ψ k k with seed := fun x => predictFrom k (ψ x) (interpolant y T φ d x) }
local notation "E" => h.atPilot ψ k

variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hc : ∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) (hd : k+2 ≤ d)

include h hg hc hd
private theorem Origin.pilot : (E).Selects bg T := h.interpolated hg rfl hd hc rfl

theorem Origin.raw_packet (i : Fin (n+1)) : (D).raw bg i ∘ T.select =ᶠ[m] P.regained bg T i := by
  filter_upwards [(h.pilot hg hc hd).targets] with x hx
  change predictFrom k (ψ x) (J x) (T.place x) = T.ord x at hx
  change L.jointPoint bg (T.anchor x) (T.place x,
    P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg (T.anchor x) (T.place x,predictFrom k (ψ x) (J x) (T.place x))))) = _
  rw [hx];rfl

theorem Origin.shift_packet [l.NeBot] (ht : t ≤ k) (hl : Tendsto T.select m (late m B)) :
    T.Shift (((D).sample bg B).reindex hl) t := by
  let Q := fun x => request d (φ x) (T.place x) (T.ord x)
  let X := ((D).sample bg B).reindex hl
  obtain ⟨C,hC⟩ := h.seed.recedes
  refine h.target.compare_shift (U:=X) hC hg rfl rfl ?_ t ?_
  · filter_upwards [h.target.reach,(h.pilot hg hc hd).jets] with x hx he
    have ha (j) : X.background x j ∘ Complex.ofReal = Deck.background bg (E).seed x j ∘ Complex.ofReal := by
      funext u
      change bg j (predict t (ψ x) u) = bg j (predictFrom k (ψ x) (J x) u)
      rw [predict_axis,predictFrom_axis]
    refine ⟨fun _ _ => rfl,fun j hj => ?_,fun j hj => ?_⟩
    · exact (hx.center j hj).trans ((he.center j hj).symm.trans (congrFun (ha j) _).symm)
    obtain ⟨v,hv,hw⟩ := he.speed j hj
    change HasDerivAt (X.background x j ∘ Complex.ofReal) _ (T.place x).re
    rw [ha,(hx.speed j hj).unique hw]
    exact hv
  obtain ⟨c,hc'⟩ := (h.seed.lower (by omega : t ≤ d)).accurate
  refine IsBigO.of_bound c ?_
  filter_upwards [hc',hc] with x hx hc
  change ‖predict t (ψ x) (T.place x) - T.ord x‖ ≤ c * ‖|(T.place x).im|^(t+3)‖
  rw [hc.forecast (by omega : t+2 ≤ k+2),norm_sub_rev,Real.norm_eq_abs,abs_pow,abs_abs];exact hx

theorem Origin.contains_packet [l.NeBot] (ht : t ≤ k)
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hu : p ≤ (t:ℝ)) : (D).Contains bg T A p q := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  obtain ⟨V⟩ := h.target.attains hC hg hs univ_mem
  have hl := (h.pilot hg hc hd).late
  exact contains_of_shift hl (h.shift_packet hg hc hd ht hl) V hA hp hq hu

end Hilbert16.Flags.Layout.Profile
