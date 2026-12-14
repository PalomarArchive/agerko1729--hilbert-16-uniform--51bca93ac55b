module

public import Hilbert16.Flags.Intrinsic.Restrict

@[expose] public section

/-! To replay a scalar solve on a larger layout, lift the smaller
ordinary chart by exactly one parameter. The old dependent node
equalities still hold at every trial value of that parameter. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Enlarges
open Elimination Flags
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {A : B.Axis} {u : A.rest.Scalar} {H : StateGraph D A.rest}
  {I : StateGraph E J} (V : H.Enlarges I)

abbrev parameter (A : B.Axis) : Parameter := ⟨id,strictMono_id,fun _ => A.t,A.t,tendsto_const_nhds⟩
local notation "Q" => Parameter.box (parameter A) J

def trialOrd (z : J.Y × ℝ) := A.read (V.second z.1,z.2)
def trial (z : (Q).X × (Q).Y) : B.X × B.Y := (V.first z.1,V.trialOrd z.2)

def sectionMap (u : A.rest.Scalar) (z : J.X × J.Y) : (Q).X × (Q).Y :=
  (z.1,z.2,u (V.old z))

lemma trial_section (x) : V.trial (V.sectionMap u x) = A.plan u (V.old x) := rfl

lemma trial_base : V.trialOrd (J.b,A.t) = B.b := by
  change A.read (V.second J.b,A.t) = _
  rw [V.base]
  exact A.read_coords _

lemma trial_affine : Affine V.trialOrd := by
  have ha : Affine A.read := ⟨A.e.toContinuousLinearMap,A.origin,fun _ => add_comm _ _⟩
  exact ha.comp ((V.affine.comp Affine.fst).pair Affine.snd)

lemma trial_linear : Affine V.trial :=
  ((Affine.linear V.first).comp Affine.fst).pair (V.trial_affine.comp Affine.snd)

lemma trial_goes : Tendsto V.trial (Q).ranges B.ranges := by
  have h := (V.trial_affine.analytic (J.b,A.t)).continuousAt.tendsto
  rw [V.trial_base] at h
  exact (V.inputs.comp tendsto_fst).prodMk (h.comp tendsto_snd)

lemma center : V.fill (J.b,H.c) = I.c := by
  have : J.ranges.NeBot := J.hits.neBot
  have hh := (V.reshape.analytic (J.b,H.c)).continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds (H.target.comp V.goes))
  exact tendsto_nhds_unique (hh.congr' (V.track.filter_mono J.ranges_le_nearby).symm) I.target

structure Restoration (G : StateGraph D B) (V : H.Enlarges I) where
  top : StateGraph E (Q)
  free : top.free = I.free
  same : top.c = I.c
  track : top.state =ᶠ[(Q).nearby] fun x => V.fill (x.2.1,G.state (V.trial x))
  larger : G.Enlarges top
  projects : larger.old = V.trial

lemma restoration (h : G.Restricts u H) : Nonempty (V.Restoration G) := by
  let f := fun x : (Q).X × (Q).Y => V.fill (x.2.1,G.state (V.trial x))
  have hb : Tendsto (fun x : (Q).X × (Q).Y => x.2.1) (Q).ranges (𝓝 J.b) := (continuous_fst.tendsto _).comp tendsto_snd
  have ht : Tendsto f (Q).ranges (𝓝 I.c) := by
    rw [← V.center,h.center]
    exact (V.reshape.analytic _).continuousAt.tendsto.comp (hb.prodMk_nhds (G.target.comp V.trial_goes))
  have hu : ∀ᶠ x in (Q).ranges,AnalyticAt ℝ f x := by
    filter_upwards [V.trial_goes.eventually G.analytic] with x hx
    exact (V.reshape.analytic _).comp ((analyticAt_fst.comp analyticAt_snd).prod (hx.comp (V.trial_linear.analytic _)))
  obtain ⟨T,he,hc,hs⟩ := exists_state (J:=Q) I.free I.inputs I.total f I.c ht hu
  have hT : T.state =ᶠ[(Q).nearby] f := eventually_bind.mpr hs
  let R : G.Enlarges T :=
    { first := V.first
      second := V.trialOrd
      fill w := V.fill (w.1.1,w.2)
      affine := V.trial_affine
      reshape := V.reshape.comp ((Affine.fst.comp Affine.fst).pair Affine.snd)
      inputs := V.inputs
      base := V.trial_base
      index := V.index
      nodes i x v y := by rw [← h.first,he];exact V.nodes i x v.1 y
      track := hT }
  exact ⟨⟨T,he,hc,hT,R,rfl⟩⟩

end Hilbert16.Insertion.StateGraph.Enlarges
