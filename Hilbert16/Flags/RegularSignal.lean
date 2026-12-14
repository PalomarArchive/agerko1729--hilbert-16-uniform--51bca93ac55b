module

public import Hilbert16.Flags.PilotAdvance

@[expose] public section

/-! Adding one regular scalar constraint to a triangular
profile. The latent projection removes its new direction. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric


variable {M : ℝ} {t : PanelGate l} {J : Set (ι→ℂ)} {Z₀ : L.Register bg y} [l.NeBot]
local notation "b" => P.ordinary L bg
local notation "V" => rawTriple L bg y P g b
local notation "C" => GateTriple.register V t
local notation "S" => GateRegister.register (GateTriple.toGateRegister V) t
local notation "Λ" => moving l B
local notation "T" => Profile.motion L bg P (lift v)
local notation "hD" => Panels.Differentiates (Register.panel Z₀) J (GraphTangent.sense L bg T) (GraphTangent.atTip T) (n+1)

structure RegularSignal (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (y : ι→ℝ)
    (P : Profile n ι) (g : α→E→Y) (v : ι→ℝ) (D : Tree n Y (n+1)) (c : ℝ) : Prop where
  clean : D.Clean
  axial : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x
  layers : RealLayers D y
  tip : (P.step (lift v) D).TipSymmetry
  zero : D.centerValue (lift y)=0
  slope : (P.motion L bg (lift v)).partialTip D (lift y)=(c:ℂ)
  unit : c ≠ 0

variable (h : RegularSignal L bg y P g v D c) (hr : Readiness L bg y P g M)
include h
omit [l.NeBot] in
lemma RegularSignal.nonzero : (T).partialTip D (lift y)≠0 := by
  rw [h.slope]
  exact ofReal_ne_zero.mpr h.unit

include hr
omit [l.NeBot] in
theorem RegularSignal.ordinary (hj : b ⁻¹' J ∈ 𝓝 (lift y)) (hf : D.Legal J) :
    (P₁).OrdinaryReady (lift y) := by
  have he := mem_of_mem_nhds hj
  change b (lift y) ∈ J at he
  rw [hr.ready.value] at he
  have ha : AnalyticAt ℂ D.centerValue (lift y) := by
    rw [Tree.center_array];exact hf.analytic_array _ _ he
  exact hr.ready.extend h.clean ha h.zero h.nonzero

theorem RegularSignal.advances (ht : (C).Fewer Z₀) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hd : hD) (hf : Z₀.panel.Fits J D) (B : ℝ) : Advance L B y v bg g D c :=
  hr.advance ht hj hd hf h.clean h.layers h.axial h.zero h.slope h.unit B

theorem RegularSignal.solved {w' : Y→L[ℂ]ℂ} (ht : (C).Fewer Z₀)
    (hj : b ⁻¹' J ∈ 𝓝 (lift y)) (hd : hD) (hf : Z₀.panel.Fits J D)
    (hk : ∀ᶠ u in atTop,P.Checks ((V).register u) (lift v) D)
    (hw : ∀ w ∈ (P₁).offsets,w-w' w • lift v ∈ P.offsets) :
    Readiness L bg y P₁ g₁ M := by
  have ht' : (C).panel.Checked D := ht.checked hf.checked
  obtain ⟨u,hk,he⟩ := (hk.and ((V).checked ht')).exists
  have hs := hr.pivot_prepared hj hk ⟨hf.legal,he⟩ h.clean h.axial h.zero
  have hq : (P₁).Reflects y := ⟨hr.reflects,funext fun _ => conj_ofReal _,h.layers⟩
  refine hr.step hq h.tip (fun B => (hr.sectionAt B).advance (h.advances hr ht hj hd hf B))
    (h.ordinary hr hj hf.legal) hs hw

end Hilbert16.Flags.RealProfile

