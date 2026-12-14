module

public import Hilbert16.Flags.AxisFilter

@[expose] public section

/-! Reflection of a restored equation on the real axis.
Only the last central row is used for the implicit choice. -/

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


variable {M : ℝ}

lemma reflects_field (hc : L.FreezeContext M y bg) (hd : RealLayers D y) :
    ∀ᶠ t in 𝓝 (lift y),∀ a (u : ℝ),conj ∘ t=t → (D.root (L.jointPoint bg a (u,t))).im=0 := by
  filter_upwards [hc.symm,hd] with t hs hd a u he
  let w := L.jointPoint bg a (u,t)
  have hm : mirrorSample w=w := by
    rw [←L.joint_mirror bg a hs,conj_ofReal,he]
  have hz := hd w.1 (Fin.last n)
  rw [D.centerRow_last] at hz
  change D.root (mirrorSample w)=conj (D.root w) at hz
  rw [hm] at hz
  exact conj_eq_iff_im.mp hz.symm

theorem Readiness.real [l.NeBot] (h : Readiness L bg y P g M) (hd : RealLayers D y)
    (hh : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x) (B : ℝ) :
    RealField (moving l B) y (field L bg g D) := by
  have hg := h.carrier B
  have hs := hg.states 0
  have he := hs.center.eventually ((reflects_field h.context hd).eventually_nhds)
  have ht := hg.charts.analytic (h.hol (axis_moves L bg g y B) hh)
  filter_upwards [ht,hg.charts,he,eventually_all.mpr hs.field] with x ht hc he hr
  have hw : ContinuousAt (g x.1.1 ∘ enter) (parameter x) :=
    hc.analytic.continuousAt.comp enter.continuous.continuousAt
  refine ⟨ht,?_⟩
  filter_upwards [hw.tendsto.eventually he,eventually_all.mpr (fun j => (hr j).2)] with w he hr
  exact he x.1.1 w.1 (funext fun j => conj_eq_iff_im.mpr (hr j))

end Hilbert16.Flags.RealProfile
