module

public import Hilbert16.Interior.BridgeRadii

@[expose] public section

/-! # The independent transfer classes supply every local shape -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Bridge

theorem supply_transfers : Supply transfers := by
  constructor
  · intro Q n B p hg h
    obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,ha⟩ := near_box h.eventually_analyticAt
    obtain ⟨A⟩ := B.kit O hk hs hρ hρ ha
    exact ⟨O,K,ρ,A,ho,hm,fun b => Code.atom (.transfer (TransferAtom.box Q A hk b hg))⟩
  · intro Q n B p hw hg h hu hp
    have ht : ContinuousAt (fun w : KernelArg Q.X n => (w.1,w.2.1)) (p,0,0) := by fun_prop
    obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,ha⟩ := near_box (h.eventually_analyticAt.and
      (ht.tendsto.eventually (hu.eventually_analyticAt.and (hu.continuousAt (Ioi_mem_nhds hp)))))
    have hi (v) (hv : v ∈ K ×ˢ closedBall (0:Amplitudes n) ρ) :=
      (ha (v.1,v.2,0) ⟨hv.1,hv.2,neg_nonpos.mpr hρ.le,hρ.le⟩).2
    obtain ⟨A⟩ := B.kit O hk hs hρ hρ
      ⟨fun w hw => (ha w hw).1,fun v hv => (hi v hv).1,fun v hv => (hi v hv).2.le⟩
    exact ⟨O,K,ρ,A,ho,hm,Code.atom (.transfer (TransferAtom.root Q A hk hw hg))⟩
  · intro Q n B up p hg h
    obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,ha⟩ := near_box h.eventually_analyticAt
    obtain ⟨G⟩ := Envelope.construct B.layers hk hρ hρ ha
    let A : Additive.Kit B O K ρ ρ := ⟨G,hs,1,1/4,zero_le_one,by norm_num,by norm_num⟩
    exact ⟨O,K,ρ,A,ho,hm,Code.atom (.transfer (TransferAtom.large Q A hk zero_lt_one (by norm_num [A]) up hg))⟩
  · intro Q m n C p f hc hg h
    obtain ⟨O,K,d,ρ,ho,hm,hs,hk,hd,_,⟨G⟩⟩ := local_envelope C.envelope h
    exact ⟨O,K,d,ρ,G,ho,hm,hs,hd,Code.atom (.transfer (TransferAtom.two Q C hc hg G hk hs hd))⟩
  intro Q m n S E β p f hg hf hw h
  obtain ⟨O,K,d,ρ,ho,hm,hs,hk,hd,_,⟨G⟩⟩ := local_envelope E h
  obtain ⟨q,hq,hb⟩ := Additive.threshold E β
  let A : Additive.Annulus.Kit f K d ρ ρ S E β := ⟨G,hd,q,hq,hb⟩
  have he : (0:ℝ) < 1/4 := by norm_num
  have hj : (1:ℝ)/4 < 1/2 := by norm_num
  exact ⟨O,K,d,ρ,A,1/4,ho,hm,hs,he,hj,Code.atom (.transfer (TransferAtom.annulus Q A hk hs he hj hg hf hw))⟩

end Hilbert16.Interior.Bridge
