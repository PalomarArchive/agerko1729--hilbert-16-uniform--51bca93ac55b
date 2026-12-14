module

public import Hilbert16.Flags.Intrinsic.RegisterTriple
public import Hilbert16.Flags.Intrinsic.GateOrder

@[expose] public section

/-! Gate conditions on additional families impose a finite
delay. Increasing the delay makes room for recovery of the
central rows on a subsequently chosen family. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
attribute [local irreducible] sampleBorder

structure GateTriple extends L.GateRegister bg y where
  rays : ℕ → ℕ → Set (L.RaySet bg y)

namespace GateTriple
variable {L bg y} (R : L.GateTriple bg y) (t : PanelGate l)

def groups : Set (L.RaySet bg y) := {P |
  ∃ F : L.RaySet bg y,∃ d k v,F ∈ R.rays d k ∧ t.Enables F.A F.B F.U d k ∧
    F.a ∈ t.anchors F.A F.B F.U ∧ t.predictor F.A F.B F.U ≤ v ∧ P=F.delay v}

def register [l.NeBot] := Outward.triple (R.samples t) (R.individuals t) (R.groups t)

variable {t} {g : PanelGate l}
lemma groups_anti : Antitone R.groups := by
  rintro t b h _ ⟨P,d,k,v,hP,hk,ha,hv,rfl⟩
  exact ⟨P,d,k,v,hP,hk.weaken h,h.2.2.2 _ _ _ ha,(h.2.1 _ _ _).trans hv,rfl⟩

variable [l.NeBot]
lemma fewer (h : t ≤ g) : (R.register g).Fewer (R.register t) :=
  Outward.triple_mono (R.samples_anti h) (R.individuals_anti h) (R.groups_anti h)

lemma pair (t : PanelGate l) : (R.toGateRegister.register t).Fewer (R.register t) :=
  Outward.triple_left ..

lemma batch (t : PanelGate l) : (RaySet.register (R.groups t)).Fewer (R.register t) :=
  Outward.triple_right ..

lemma checked {q : ℕ} {U : Tree n (ι→ℂ) q} (h : (R.register t).panel.Checked U) :
    ∀ᶠ b in atTop,(R.register b).panel.Checked U :=
  (eventually_ge_atTop t).mono fun _ hb => (R.fewer hb).checked h

end GateTriple
end Hilbert16.Flags.Layout
