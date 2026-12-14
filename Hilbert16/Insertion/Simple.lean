module

public import Hilbert16.Insertion.Bounded

@[expose] public section

/-! The regular coordinate case of the visible reference lift. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {L : HitFloor} {D : Chart}
  {P : Language} (C : A.Simple F) {R : Insert A.rest L D} (V : Signed R (B.values F))

namespace Simple
def project := A.put ∘ C.restore ∘ V.point

theorem anchor : ∀ᶠ i in atTop, V.point (D.box.atHit i) ∈ C.U ∧
    project C V (D.box.atHit i) = B.box.atHit (R.σ i) := by
  have hz := V.height.comp (tendsto_id.prodMk D.box.hy)
  have hw : Tendsto (fun i => A.field F (A.rest.atHit (R.σ i),A.z (R.σ i))) atTop (𝓝 0) := by
    refine hz.congr' ?_
    filter_upwards [V.hits] with i hi
    exact (congrArg Prod.snd hi).trans (congrArg F (Prod.ext rfl (A.read_coords _).symm))
  have ha := C.anchor (A.rest.hits.comp R.inc.tendsto_atTop) (A.z_limit.comp R.inc.tendsto_atTop) hw
  filter_upwards [ha,V.hits] with i ha hi
  let p := A.rest.atHit (R.σ i)
  let z := A.z (R.σ i)
  have he : A.put (p,z) = B.box.atHit (R.σ i) := Prod.ext rfl (A.read_coords _)
  have hi' : V.point (D.box.atHit i) = (p,A.field F (p,z)) :=
    hi.trans (congrArg (Prod.mk p) (congrArg F he.symm))
  simp only [project,comp_apply,hi']
  exact ⟨ha.1,(congrArg A.put ha.2).trans he⟩

def change : B.box.Change D.box where
  σ := R.σ
  inc := R.inc
  dim := R.dim.trans_eq A.dim
  map := project C V
  hit := (anchor C V).mono fun _ h => h.2
  cont := by
    filter_upwards [anchor C V,V.cont] with i hi hc
    exact (A.analytic _).continuousAt.comp ((C.analytic _ hi.1).continuousAt.comp hc)
  unique := by
    filter_upwards [anchor C V,V.cont,V.unique] with i hi hc hu
    filter_upwards [hc.eventually (C.box.openSet.eventually_mem hi.1),hu] with z hz hu he
    exact hu (C.injOn hz hi.1 (A.injective he))
  fixed := R.fixed
  ordinary := by
    have hh := A.put_limit.comp (R.large.prodMk (C.limit.comp V.large))
    have he := tendsto_snd.comp hh
    exact he

theorem monomial : D.Monomial (Prod.snd ∘ V.point) := by
  have he : D.box.Stable (fun _ => V.ε) := ⟨V.ε,V.nz,tendsto_const_nhds⟩
  exact (Chart.monomial_of_stable (B := D) he).mul R.mono

def lift (h : P.records.Valid B D (change C V) F) : P.SimpleLift C :=
  ⟨D,change C V,h,V.point,V.large,Eventually.of_forall fun _ => rfl,monomial V⟩

include C in
theorem exists_change (hn : ∀ᶠ i in atTop, B.values F i ≠ 0) (ht : Tendsto (B.values F) atTop (𝓝 0)) :
    ∃ (E : Chart) (T : B.box.Change E.box), E.Monomial (F ∘ T.map) := by
  let M : HitFloor := ⟨fun i => |B.values F i|,hn.mono fun _ hi => abs_pos.mpr hi,by simpa using ht.abs⟩
  let T := raw A.rest M
  obtain ⟨σ,hs,⟨V⟩⟩ := T.sign (v := B.values F) (Eventually.of_forall fun _ => rfl)
  refine ⟨_,change C V,(monomial V).congr ?_⟩
  filter_upwards [V.large.eventually C.large] with q hq
  exact (C.apply_restore hq).symm

end Simple
end Hilbert16.Insertion
