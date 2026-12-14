module

public import Hilbert16.Flags.Intrinsic.ArrivalEnds
public import Hilbert16.Flags.Intrinsic.VoyageLimits

@[expose] public section

/-! The crossed equations can be traversed on either one
forward ray or a filtered family at a single anchor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b
variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)}
    (h : Readiness L bg y P g M) {t : PanelGate l}
local notation "c" => D.centerValue (lift y)
local notation "Q" => Outward.together (GateRegister.samples G t) (GateRegister.individuals G t) (GateTriple.groups R t)
attribute [local irreducible] Moving.MasterTrial Moving.Tracks Moving.Similar

def OutTests (Q₀ : L.Outward bg y) (D : Tree n Y (n+1)) (A B U : ℝ) (V : Set α) :=
  ∀ {β : Type} {m : Filter β} {p : ℝ} {r : Option ℝ}
    (T : L.Moving m A B U p r) {W : Fin (n+1) → β × ℂ → ℂ} {X : ℕ → β × ℂ → Point n Y},
    (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest Q₀ W X → T.EdgeDecay W X 0 D le_rfl

variable (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y)) (hh : ContinuousAt D.centerValue (lift y))
    (hf : ((rawTriple L bg y P g (P.ordinary L bg)).register t).panel.Fits J D) {V : Set α}
include h hj hh hf

lemma Readiness.fixed_complete {F : TestPath.FixedSet L bg y}
    (hw : F ∈ (G).individuals t) (ha : F.a ∈ V) (he : OutTests Q D F.A F.B F.U V) : F.Complete D J c := by
  have hg := hw
  obtain ⟨d,k,hk,_,_⟩ := hg
  obtain ⟨u⟩ := GeneratesRay.arrives hk
  obtain ⟨φ,_,_,_,_,hp⟩ := hk.2.2
  have ho := F.outward (S:=(G).samples t) hw hp.side hk.2.1.1
  have hd := he F.T.moving (.of_forall fun _ => ha) (ho.extend (Outward.together_left _ _ _))
  obtain ⟨hs,hg⟩ := F.accepted hw
  have hv : F.T.moving.Visits F.phases F.inputs ((G).register t).panel J :=
    Moving.visit F.hc F.hA F.hU _ hp.similar (u.ends h.ready hj) hp.restore hp.track hp.trial
      (fun i => .inl (hs i)) (fun i => ⟨.inl (.inl (hg i)),i,rfl,false,(hp.trial i).narrow_single F.hc F.hU⟩)
  have hi : F.T.moving.TravelsIndividually F.phases F.inputs ((G).register t).panel J := by
    refine .of_forall fun _ => ⟨0,?_⟩
    rw [Moving.delay_zero]
    exact hv
  refine ⟨hv.traversal hi hp.weight (u.ground (.of_forall fun _ => rfl)) (((R).pair t).fits hf),
    hp.side,hd.error hp.side,u.limit h.ready hh⟩

lemma Readiness.batch_limited {F : L.RaySet bg y} {d k q v : ℕ}
    (hk : GeneratesBatch L bg y P g b d k F) (hen : t.Enables F.A F.B F.U d k)
    (ha : F.a ∈ t.anchors F.A F.B F.U) (hq : t.predictor F.A F.B F.U ≤ q) (hv : q+2*D.trimCost ≤ v)
    (hc : D.Cleared J 0) (hw : F.a ∈ V) (he : OutTests Q D F.A F.B F.U V) : (F.delay v).Limited D c := by
  let A := F.delay q
  have hA : A ∈ (R).groups t := ⟨F,d,k,q,hk,hen,ha,hq,rfl⟩
  obtain ⟨u⟩ := GeneratesBatch.arrives hk q
  have hp := A.tests
  have ht := Moving.visit A.hc A.hA A.hU (RaySet.register ((R).groups t)) hp.similar (u.ends h.ready hj)
    hp.restore hp.track hp.trial (A.accepted hA).1 (A.accepted hA).2
  have hout := (A.outward hA).extend (Outward.together_right ((G).samples t) ((G).individuals t) _)
  have hd := he A.T (A.same.mono fun _ hx => hx.symm ▸ hw) hout
  obtain ⟨u₀⟩ := GeneratesBatch.arrives hk 0
  rw [Moving.delay_zero] at u₀
  have hi := hk.2.2.2 t hen ha J (u₀.ends h.ready hj)
  have hb := ((R).batch t).fits hf
  have htr : A.T.Traversal A.W A.X J D := by
    refine ⟨hf.legal,ht.travel hb le_rfl,ht.ends,ht.phase,hp.weight,?_,u.ground A.same⟩
    filter_upwards [hi] with a hi
    obtain ⟨w,hw⟩ := hi
    obtain ⟨K,hK,he⟩ := hw.ends
    exact (F.T.D a).selections_delayed w _ (fun p z => F.X p (a,z)) hf.legal
      (hw.travel (((R).pair t).fits hf) le_rfl) hK he hw.phase
  exact F.delay_limited hv hc htr hp.side (hd.error hp.side) (u.limit h.ready hh)

end Hilbert16.Flags.RealProfile
