module

public import Hilbert16.Interior.Rapid
public import Hilbert16.Interior.LinkTwinFinal
public import Hilbert16.Interior.LinkRegular
public import Hilbert16.Interior.LinkActionSupplyG
public import Hilbert16.Interior.LinkActionSupplyH
public import Hilbert16.Insertion.ChannelsFinal

@[expose] public section

/-! # Remaining separated-clock tests for the finite geometric atlas -/

noncomputable section
namespace Hilbert16.Interior.Bridge

theorem Supply.widen {T S : Set Atom} (h : Supply T) (k : T ⊆ S) : Supply S where
  box := by
    intro Q n B p hb hf
    obtain ⟨O,K,r,A,hp,hm,hA⟩ := h.box Q B hb hf
    exact ⟨O,K,r,A,hp,hm,fun b => (hA b).widen k⟩
  root := by
    intro Q n B p hw hr hf hu hp
    obtain ⟨O,K,r,A,hp,hm,hA⟩ := h.root Q B hw hr hf hu hp
    exact ⟨O,K,r,A,hp,hm,hA.widen k⟩
  large := by
    intro Q n B up p hr hf
    obtain ⟨O,K,r,A,hp,hm,hA⟩ := h.large Q B up hr hf
    exact ⟨O,K,r,A,hp,hm,hA.widen k⟩
  two := by
    intro Q m n C p f hp hl hf
    obtain ⟨O,K,d,r,G,hp,hm,hK,hd,hG⟩ := h.two Q C hp hl hf
    exact ⟨O,K,d,r,G,hp,hm,hK,hd,hG.widen k⟩
  annulus := by
    intro Q m n A E β p f ha he hb hf
    obtain ⟨O,K,d,r,G,δ,hp,hm,hK,hδ,hs,hG⟩ := h.annulus Q A E β ha he hb hf
    exact ⟨O,K,d,r,G,δ,hp,hm,hK,hδ,hs,hG.widen k⟩

end Hilbert16.Interior.Bridge

namespace Hilbert16.Interior.Links

theorem Relax.full {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) {p : Q} (hw : B.weighted = false) (hr : Bridge.ordinary B.toBox)
    (hf : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0)) :
    ∃ O K ρ, ∃ G : B.Kit O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧
      Bridge.Code {a | a.Channels Bridge.sourceRings} (G.domain Domain.whole).U (endpoint B.F) :=
  Relax.supply hw hr hf hu hp (Relax.both B hw hr.1 hf (Relax.rapid B hw hr.1 hf))

structure Separated : Prop where
  action : ∀ (Q : FiniteSpace) {n} (E : Profile n) (up : Bool) {p : Q.X} {f : KernelArg Q.X n → ℝ},
    Bridge.listed E → AnalyticAt ℝ f (p,0,0) → Action.BeyondG E up f p
  annulus : ∀ (Q : FiniteSpace) {m n} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    {p : Q.X} {f : KernelArg (Q.X × Amplitudes m) n → ℝ}, Bridge.listed S → Bridge.listed E →
    (∀ i, Bridge.rational (β i)) → AnalyticAt ℝ f ((p,0),0,0) → Action.BeyondH S E β f p

theorem Separated.supply_source (h : Separated) : Bridge.Supply {a | a.Channels Bridge.sourceRings} where
  box := by
    intro Q n B p hr hf
    exact Normal.supply hf hr
  root := by
    intro Q n B p hw hr hf hu hp
    exact Relax.full B hw hr hf hu hp
  large := by
    intro Q n B up p hg hf
    exact Action.supplyG B up hf (h.action Q B.layers up hg hf)
  two := by
    intro Q m n C p f hp hl hf
    exact Twin.supply C hp hl hf
  annulus := by
    intro Q m n S E β p f hs he hb hf
    exact Action.supplyH S E β he hf (h.annulus Q S E β hs he hb hf)

theorem Separated.supply (h : Separated) : Bridge.Supply {a | a.Channels Bridge.mobileRings} :=
  h.supply_source.widen (fun _ ha => Bridge.Atom.Channels.mobile ha)

theorem Separated.theoremA (h : Separated) (he : Bridge.InitialElimination Bridge.mobileRings) : TheoremA :=
  Bridge.theoremA_of_channels h.supply (fun _ ha => ha) he

end Hilbert16.Interior.Links
