module

public import Hilbert16.Flags.AxisSymmetric

@[expose] public section

/-! The enlarged derivative register may contain more
sights than the working register. A single enlarged
register supplies arbitrarily many ordinary jets. -/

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
variable (h : Readiness L bg y P g M)
include h

lemma Readiness.survey (ht : (C).Fewer Z₀) (hj : b ⁻¹' J ∈ 𝓝 (lift y)) (B : ℝ) :
    Survey L B y bg g b Z₀ J := by
  have hs := (h.packet.adequate t).opens.survey h.context h.carrier h.ready.analytic hj B
  intro E' hE hc H he N
  exact hs E' ⟨hE.legal,((V).pair t).checked (ht.checked hE.checked)⟩ hc H he N

theorem Readiness.advance (ht : (C).Fewer Z₀) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hd : hD) (hf : Z₀.panel.Fits J D) (hc : D.Clean) (hr : RealLayers D y)
    (ha : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x)
    (hu : D.centerValue (lift y)=0) (hv : (T).partialTip D (lift y)=(c:ℂ)) (hn : c ≠ 0) (B : ℝ) :
    Advance L B y v bg g D c := by
  have he := mem_of_mem_nhds hj
  change b (lift y) ∈ J at he
  have hh := h.hol (axis_moves L bg g y B) ha
  exact (h.survey ht hj B).pivot (h.sectionAt B) h.ready.analytic he hf hc hh hd (h.real hr ha B)
    (by rwa [h.ready.value]) (by rwa [h.ready.value]) hn

omit h [l.NeBot] in
lemma checks_fewer {R' : L.Register bg y} (ht : R'.Fewer Z₀) (hc : P.Checks Z₀ (lift v) D) :
    P.Checks R' (lift v) D := by
  have hs (Q : Profile n ι) (hQ : Q.Safety Z₀) : Q.Safety R' := by
    induction Q with
    | empty => trivial
    | step Q w H ih => exact ⟨ih hQ.1,fun i z hz => hQ.2 i z (ht.1 i hz)⟩
  obtain ⟨hc,K,hK,hk⟩ := hc
  exact ⟨hs _ hc,K,hK,fun i z hz => hk i z (ht.1 i hz)⟩

lemma Readiness.pivot_prepared (hj : b ⁻¹' J ∈ 𝓝 (lift y)) (hd : P.Checks C (lift v) D)
    (hf : (C).panel.Fits J D) (hc : D.Clean)
    (ha : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x)
    (hu : D.centerValue (lift y)=0) : PivotPrepared P L bg y (lift v) D := by
  have hp := (V).pair t
  have he : Pivotal L bg P g b y v ((V).samples t) ((V).individuals t) J D :=
    ⟨h.sectionAt,fun B => h.hol (axis_moves L bg g y B) ha,h.ready.analytic,hj,
      ⟨hf.legal,hp.checked hf.checked⟩,hc,by rwa [h.ready.value],checks_fewer hp hd⟩
  exact he.prepared h.context (h.packet.adequate t)

end Hilbert16.Flags.RealProfile

