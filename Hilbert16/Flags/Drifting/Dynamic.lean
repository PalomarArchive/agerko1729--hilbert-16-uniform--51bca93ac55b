module

public import Hilbert16.Flags.Drifting.Motion

@[expose] public section

/-! Moving-test geometry with only two bounded derivatives off
the seam. Two further assumptions concern the antiholomorphic
derivative, cubic damping on the wide strip and exponential
damping through first order on a slightly larger tested side. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {M A U p q r W : ℝ} {N : ℕ}

theorem Fixed.dynamic (H : L.Fixed M) (B Y : ℝ)
    (hA : M ≤ A) (hW : max 2 (extent M+1) ≤ W)
    (hp : 2 ≤ p) (hq : p < q) (hU : q ≤ U) (hr : r ∈ Ioc (0:ℝ) 1) (hN : U+1 < (N:ℝ)) :
    ∀ᶠ a in l,∀ b,L.Drifting a b (B+1) W Y → L.WideDecay a b (B+1) W Y →
      L.DriftDecay a b A (B+1) U q r → ∃ D : L.Dynamic a b A B U p (r/2), D.M = M ∧ D.N = N := by
  classical
  obtain ⟨K,hK,hcost,hproxy⟩ := choose_cost B M
  have hW' := (le_max_left _ _).trans hW
  have ht : ∀ᶠ a in l, ∀ i : Fin (n+1), i ≠ 0 → ∀ b, L.Drifting a b B W Y → L.Along a b M A B 2 U 1 N i 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (H.drift_along hi hW' hA hN one_pos).mono fun _ hh _ => hh
  filter_upwards [ht,L.drift_rates B W Y,eventually_all.mpr (H.drift_strip (B := B) (Y := Y) hW' hA hN one_pos),
    eventually_all.mpr (L.drift_wide (B+1) W Y hK),
    eventually_all.mpr (H.drift_shield (B := B) (Y := Y) hA hp hq hU hW' hr.1 hK)]
      with a ht hr' hs hw hd b hb he hg
  have hb' := hb.restrict (show B ≤ B+1 by linarith)
  have h i := hd i b hb hg
  choose P hP using fun i => (h i).band hK.le hcost
  refine ⟨⟨M,N,H,hA,⟨hp,hq.le.trans hU⟩,hN,fun i u hu => (hr' b hb' u hu i).1,
    fun i j hj u hu => (hr' b hb' u hu i).2 _ hj,fun i hi => ht i hi b hb',
    fun i u hu => L.path_real _ (hb'.real ((sub_lt_self _ one_pos).trans_le hu)) i,
    P,fun i => (hP i).log,fun i => (hP i).side,fun i => (hP i).outer,fun i => (hP i).left,
    fun i => (hP i).level,?_,Shield.motion h hP (fun i => hw i b hb he) hW hK.le hproxy
      ⟨hp.trans hq.le,hU⟩ ⟨hr.1.le,hr.2⟩⟩,rfl,rfl⟩
  intro i z hz
  have hu := (h i).inner.shape.at_height hz.1
  have hv := hs i b hb' _ hz.1 _ ((le_div_iff₀ hu.turn.rate).mpr hz.2.1) (by
    simpa only [phase,point_re_im] using hz.2.2)
  simpa only [sideRe,point_re_im] using hv

end Hilbert16.Flags.Layout
