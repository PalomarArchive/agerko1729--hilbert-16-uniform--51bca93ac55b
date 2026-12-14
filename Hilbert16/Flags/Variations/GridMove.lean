module

public import Hilbert16.Flags.Variations.MoveTip
public import Hilbert16.Flags.PinGrid
public import Hilbert16.Flags.ProfileReturns
public import Hilbert16.Flags.SightInspection

@[expose] public section

/-! The true section on a lifted target agrees with the arc
through either end of the original edge. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response TrialSegment Spectrum Implicit Deck TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
variable {M A B p : ℝ} {d k r : ℕ} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
  {P : Profile n ι} {v : ι→ℂ} {R : L.Register bg y} {W : Set α} {a b : β→Point n (ι→ℂ)}
local notation "𝒂" => (P.regained bg T i)
local notation "𝒃" => (P.lowerAt bg T i)
local notation "S" => (T.sweep bg v (T.heightPow k))
local notation "𝒦" => (discs e (T.heightPow k))
local notation "𝒢" => (fun x => P.arc L bg i v (a x))
local notation "Γ" => (fun x => P.swing L bg i v (b x))
attribute [local irreducible] sampleBorder

theorem Landing.tip_move (ht : P.Landing bg y T φ k) (ho : P.OrdinaryReady (Complexify.lift y))
    (he : e ≤ m) (hb : b =ᶠ[e] P.lowerAt bg T 0) :
    (fun x => P.tipArc L bg v (b x) 0) =ᶠ[e] b ∧
    uncurry (fun x => P.tipArc L bg v (b x)) =ᶠ[𝒦] P.lowerAt bg S 0 ∧
    Tendsto (Prod.snd ∘ b) e (𝓝 (Complexify.lift y)) := by
  have hh : Tendsto (fun x : β × ℂ => x.2) 𝒦 (𝓝 0) := by
    refine squeeze_zero_norm' discs.width ?_
    have hv := ((ht.seed.height.mono_left he).abs.pow (k+3)).comp (discs.base (r:=T.heightPow k))
    simpa only [abs_zero,zero_pow (by omega : k+3≠0),comp_def,heightPow] using hv
  obtain ⟨_,ha⟩ := ht.seed.recedes
  have hu : Tendsto T.ord e (𝓝 (Complexify.lift y)) := ha.target_limit.mono_left he
  have hv := (ho.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp hu
  rw [ho.value] at hv
  simp only [lowerAt,↓reduceIte] at hb ⊢
  have hw : uncurry (fun x => P.tipArc L bg v (b x)) =ᶠ[𝒦] bottom S bg (P.ordinary L bg) := by
    have hm := ho.move_tip (L:=L) (bg:=bg) (ξ:=T.anchor ∘ Prod.fst) (u:=T.place ∘ Prod.fst)
      (hu.comp discs.base) hh v
    filter_upwards [hm,discs.base.eventually hb] with x hm hb
    change P.tipArc L bg v (b x.1) x.2 = _
    rw [hb];exact hm
  refine ⟨?_,hw,hv.congr' (hb.symm.fun_comp Prod.snd)⟩
  filter_upwards [discs.every.mp hw,hb] with x hw hb
  have he := hw 0 (by simp [heightPow])
  refine he.trans ?_
  rw [hb]
  change L.jointPoint bg _ (_,P.ordinary L bg (T.ord x+0 • v)) = _
  rw [zero_smul,add_zero];rfl

theorem Grid.arc_move (h : ∀ᶠ x in e,P.Grid L bg v i (proposed bg T x) (T.heightPow k x))
    (ha : a =ᶠ[e] 𝒂) :
    (fun x => 𝒢 x 0) =ᶠ[e] a ∧ uncurry 𝒢 =ᶠ[𝒦] P.regained bg S i ∧ P.Captured L bg i v a 𝒦 := by
  have hh : ∀ᶠ x in 𝒦,𝒢 x.1 x.2 = P.regained bg S i x ∧
      ∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (a x.1)) x.2) r := by
    filter_upwards [discs.base.eventually h,discs.base.eventually ha,discs.width] with x h ha hw
    rw [ha]
    exact h.move hw
  refine ⟨?_,hh.mono fun _ h => h.1,hh.mono fun _ h => h.2⟩
  filter_upwards [discs.every.mp hh,ha] with x hx ha
  have he := (hx 0 (by simp [heightPow])).1
  rw [←regained_disc] at he
  exact he.trans ((regained_zero v x).trans ha.symm)

end Hilbert16.Flags.Layout.Profile
