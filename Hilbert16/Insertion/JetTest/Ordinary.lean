module

public import Hilbert16.Insertion.JetTest.Pure

@[expose] public section

/-! Restrictions of ordinary analytic germs to the hit sequence. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {l : Filter ℕ} {f g : ℝ → ℝ}
variable {G : D.Y → ℝ}

def Germ (D : Box) (u v : D.Scalar) := ∀ᶠ i in atTop,u =ᶠ[𝓝 (D.atHit i)] v

lemma Germ.sample (h : Germ D u v) (k : ℕ) (a : D.Y) :
    D.sampleJet u k a =ᶠ[atTop] D.sampleJet v k a := by
  filter_upwards [h] with i hi
  let p := fun t:ℝ => (D.x i,D.y i+t • a)
  have hp : ContinuousAt p 0 := by unfold p; fun_prop
  have ht : p 0 = D.atHit i := by simp [p,atHit]
  rw [← ht] at hi
  exact (hi.comp_tendsto hp.tendsto).iteratedDeriv_eq k

lemma Germ.smooth (h : Germ D u v) (hv : Smooth D v) : Smooth D u :=
  (h.and hv).mono (fun _ hi => hi.2.congr hi.1.symm)

structure Ordinary (D : Box) (u : D.Scalar) (G : D.Y → ℝ) : Prop where
  smooth : Smooth D u
  analytic : AnalyticAt ℝ G D.b
  sample : ∀ k a,Tendsto (D.sampleJet u k a) atTop (𝓝 (axial G k a D.b))

namespace Ordinary

lemma of_limits (h : D.Limits u G) : Ordinary D u G :=
  ⟨D.hits.eventually h.analytic,h.ordinary,h.sample⟩

lemma congr (h : Ordinary D v G) (he : Germ D u v) : Ordinary D u G :=
  ⟨he.smooth h.smooth,h.analytic,fun k a => (h.sample k a).congr' (he.sample k a).symm⟩

lemma lift (h : AnalyticAt ℝ G D.b) : Ordinary D (G ∘ Prod.snd) G :=
  ⟨(D.hy.eventually h.eventually_analyticAt).mono fun i hi => hi.comp_of_eq (analyticAt_snd (p:=D.atHit i)) rfl,h,
    fun k a => (axial_analytic h k a).continuousAt.tendsto.comp D.hy⟩

lemma controlled (h : Ordinary D u G) : Controlled D u :=
  ⟨h.smooth,fun k a => ⟨_,(h.sample k a).norm.eventually (eventually_le_nhds (lt_add_one _))⟩⟩

lemma pure (h : Ordinary D u G) (hl : l≤atTop) : Pure E l u (E.profile G) := by
  refine ⟨h.smooth,E.analytic_profile h.analytic,fun k => ?_⟩
  have he := (h.sample k E.dir).mono_left hl
  rw [← E.read_coords D.b,Axis.dir,E.axial_vertical] at he
  exact he

lemma independent (h : Ordinary D u G) {c : ℝ} (he : E.profile G =ᶠ[𝓝 E.t] fun _ => c) :
    Independent E u := by
  intro k hk
  have ht := (h.pure (E:=E) le_rfl).sample k
  simpa [jet,he.iteratedDeriv_eq,iteratedDeriv_const,Nat.ne_of_gt hk] using ht

end Ordinary

def coord (E : D.Axis) (y : D.Y) := (E.coords y).2
def Transverse (E : D.Axis) (u : D.Scalar) := Germ D u (coord E ∘ Prod.snd)

lemma Transverse.ordinary (h : Transverse E u) : Ordinary D u (coord E) := by
  have ha : AnalyticAt ℝ (coord E) D.b :=
    analyticAt_snd.comp ((E.e.symm.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  exact (Ordinary.lift ha).congr h

lemma Transverse.pure (h : Transverse E u) (hl : l≤atTop) : Pure E l u id := by
  have he : E.profile (coord E)=id := by funext t; simp [coord,Axis.profile]
  rw [← he]; exact h.ordinary.pure hl

end Hilbert16.Insertion.JetTest

