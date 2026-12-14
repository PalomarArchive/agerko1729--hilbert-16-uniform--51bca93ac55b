module

public import Hilbert16.Flags.JointLift
public import Hilbert16.Flags.JointDiscs

@[expose] public section

/-! Lifting the full ordered profile by a scalar trial through
the preceding one, with a common trial radius at all layers. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))


omit [Fintype ι] in
theorem height_take (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrs : r < s) (C : ℝ) :
    ∀ᶠ x in e,C * R s x ≤ R r x := by
  let E := {x | (T.place x).im ≠ 0}
  have he : ∀ᶠ x in e ⊓ 𝓟 E,C * R s x < R r x :=
    height_gain (hh.mono_left inf_le_left) (eventually_inf_principal.mpr (.of_forall fun _ h => h)) hrs C
  filter_upwards [eventually_inf_principal.mp he] with x hx
  by_cases h : (T.place x).im = 0
  · rw [height_zero h s,height_zero h r,mul_zero]
  · exact (hx h).le

variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "Λ" => (discs e (R s))
local notation "𝒯" => (T.sweep bg v (R s))

structure Move (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (v : Y) (D : Tree n Y (n+1))
    (F : Y →L[ℂ] ℂ) (y : ι→ℝ) (i : Fin (n+1)) (s : ℕ) (e : Filter β) : Prop where
  lifted : ∀ᶠ x in e,P.Lifted bg T v D F i s x
  captured : P.Captured L bg i v (proposed bg T) (discs e (T.heightPow s))
  inspected : P.Inspected bg (T.sweep bg v (T.heightPow s)) i v D y (discs e (T.heightPow s))

theorem Move.of_disc (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrd : r < d) (hsd : s < d)
    (ha : ∀ᶠ x in e,(P.step v D).Accurate bg T i k d x)
    (hi : P.Inspected bg 𝒯 i v D y Λ) (hr : ∀ᶠ x in Λ,P.Accurate bg 𝒯 i r 0 x) :
    P.Move bg T v D F y i s e := by
  have hc := accurate_disc hr
  refine ⟨?_,hc.mono fun _ h => ⟨_,h⟩,hi⟩
  filter_upwards [ha,discs.every.mp hc,height_take hh hsd ‖F‖,height_take hh hrd (1+‖F‖*‖v‖)]
    with x ha hc hu hv
  exact lift_at hF ha hc hu hv

theorem Move.mono (h : P.Move bg T v D F y i s e) {e' : Filter β} (he : e' ≤ e) :
    P.Move bg T v D F y i s e' :=
  ⟨h.lifted.filter_mono he,h.captured.filter_mono (discs.mono_base he),h.inspected.mono (discs.mono_base he)⟩

end Profile
end Hilbert16.Flags.Layout
