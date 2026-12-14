module

public import Hilbert16.Flags.Variations.OrdinaryCapture

@[expose] public section

/-! Trial discs on the solved terminal section. Analyticity
and local capture are uniform in the retained free slots. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

def tipArc (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (v : Y) (x : X) (t : ℂ) : X := point L bg x (P.restore L bg 0 (shift v x t))

theorem tipArc_zero (h : P.OrdinaryReady y) (x : X) (hb : L.Balanced bg x)
    (hs : P.solves 0 x) : P.tipArc L bg v x 0 = x := by
  have hr : P.Root L bg 0 x x.2 := ⟨by rw [sub_self];apply offset_zero,(h.same (x:=point L bg x x.2) (x':=x) rfl).mpr hs⟩
  have he : P.restore L bg 0 x = x.2 := hr.restore_eq fun w hw _ => by
    rw [sub_self,norm_zero] at hw; exact sub_eq_zero.mp (norm_eq_zero.mp (hw.antisymm (norm_nonneg _)))
  rw [tipArc,show shift v x 0 = x by simp [shift],he];exact hb.fixed

theorem OrdinaryReady.tipArc_snd (h : P.OrdinaryReady y) (x : X) (t : ℂ) :
    (P.tipArc L bg v x t).2 = P.ordinary L bg (x.2+t • v) := h.restore_eq _

variable {κ : Type} {m : Filter (κ × ℂ)} {z : κ → Point n (ι → ℂ)}
local notation "γ" => fun r => tipArc P L bg v (z r)


variable (h : P.OrdinaryReady y) (ht : Tendsto (fun a : κ × ℂ => (z a.1).2 + a.2 • v) m (𝓝 y))
include h ht

theorem OrdinaryReady.arc_base : Tendsto (fun x => (uncurry (γ) x).2) m (𝓝 y) := by
  have ha := (h.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp ht
  rw [h.value] at ha
  exact ha.congr' (.of_forall fun x => (h.tipArc_snd ..).symm)

theorem OrdinaryReady.arc_smooth : Sliding L 0 bg m (γ) := by
  refine ⟨.of_forall fun x => .of_forall fun t => ⟨L.rebuild_balanced bg _,fun j _ hj => ?_⟩,?_⟩
  · change L.regenerated bg j _ = L.regenerated bg j _
    rw [L.regenerated_free bg hj,L.regenerated_free bg hj]
  filter_upwards [ht.eventually (h.analytic (L:=L) (bg:=bg)).eventually_analyticAt] with x hx
  have he : Prod.snd ∘ P.tipArc L bg v (z x.1) =
      P.ordinary L bg ∘ (fun t => (z x.1).2+t • v) := funext fun t => h.tipArc_snd _ t
  rw [he]
  exact (hx.comp (f:=fun t : ℂ => (z x.1).2+t • v) (by fun_prop)).restrictScalars.differentiableAt

theorem OrdinaryReady.arc_roots :
    ∀ᶠ x in m,∀ᶠ t in 𝓝 x.2,P.Root L bg 0 (shift v (z x.1) t) (P.tipArc L bg v (z x.1) t).2 := by
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (h.near (L:=L) (bg:=bg)))] with x hx
  have hc : ContinuousAt (fun t : ℂ => (z x.1).2+t • v) x.2 := by fun_prop
  filter_upwards [hc.eventually hx] with t ht
  rw [h.tipArc_snd,h.root_iff];exact ht

theorem OrdinaryReady.tip (d : ℂ) : TipFollowing m (γ) y (fun _ => d) (P.motion L bg v) d := by
  have hg := h.arc_smooth (L:=L) (bg:=bg) ht
  have hr := h.arc_roots (L:=L) (bg:=bg) ht
  apply h.follows hg (h.arc_base ht) (hr.mono fun _ hx => hx.mono fun _ ht => ht.2)
  refine ((velocity_offset (P:=P) (v:=v) hg.smooth ?_).mono fun _ h => h d)
  filter_upwards [hr] with x hx
  refine ⟨(z x.1).2,0,hx.mono fun t h => ?_⟩
  rw [sub_zero];exact h.1

end Hilbert16.Flags.Layout.Profile
