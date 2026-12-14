module

public import Hilbert16.Flags.Intrinsic.RayLimits

@[expose] public section

/-! Central controls on the three classes of observations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
attribute [local irreducible] sampleBorder Moving.points

namespace Register
variable {P Q : L.Register bg y}

omit [l.NeBot] in
lemma Limits.fewer (h : P.Fewer Q) (hh : Q.Limits D c) : P.Limits D c :=
  ⟨fun i hi u hu => hh.active i hi u (h.1 i hu),fun i hi u hu => hh.edge i hi u (h.2 _ hu),
    fun i hi u hu => hh.exclude i hi u (h.2 _ hu)⟩

omit [l.NeBot] in
lemma Limits.join (h : P.Limits D c) (g : Q.Limits D c) : (P.join Q).Limits D c :=
  ⟨fun i hi u hu => hu.elim (h.active i hi u) (g.active i hi u),
    fun i hi u hu => hu.elim (h.edge i hi u) (g.edge i hi u),
    fun i hi u hu => hu.elim (h.exclude i hi u) (g.exclude i hi u)⟩
end Register

namespace Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}

theorem triple_limits (hc : D.Cleared J 0) (he : ∀ P ∈ E,P.Complete D J c) (hr : ∀ P ∈ H,P.Limited D c)
    (hv : ∀ P ∈ S,P.D.Coverage bg P.B P.A P.p c D le_rfl)
    (hb : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (hz : ∀ P ∈ S,Tendsto (fun x => D.centerValue (P.base x).2) (Deck.late P.m P.B) (𝓝 c)) :
    (triple S E H).Limits D c := by
  have hm := Deck.SampleSet.limits (TestPath.FixedSet.limits hc he) hc hv hb hz
  refine Register.Limits.fewer (testing_fewer ..) (limits (E:=allSamples S E H) (hm.join (RaySet.inner_limits hr)) ?_)
  rintro i e ((⟨P,hp,s,hw,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
  · have hh : s ≤ Deck.late P.m P.B := ((hu 1 one_pos).trans inf_le_left).trans inf_le_left
    exact (hv P hp).adjacent hc ((hb P hp).filter_mono hh) ((hz P hp).mono_left hh) hw hu
  · exact (he P hp).flank hc i
  exact (hr P hp).flank i

theorem triple_ends (hs : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (he : ∀ P ∈ E,∀ᶠ x in P.T.moving.points 0 (P.T.moving.zone 0),(P.inputs 0 x).2 ∈ J)
    (hr : ∀ P ∈ H,∀ᶠ x in P.T.points 0 (P.T.zone 0),(P.X 0 x).2 ∈ J) : (triple S E H).EndsIn J := by
  have hu : (innerTriple S E H).EndsIn J := by
    rintro j (hj|⟨P,hp,i,hi,s,h₁,h₂,rfl⟩)
    · exact Deck.SampleSet.ends (TestPath.FixedSet.ends he) hs j hj
    have : i=0 := Fin.ext hi
    subst i
    exact (hr P hp).filter_mono (h₁.trans (P.T.flank_le 0 0))
  have hh : ((together S E H).register (innerTriple S E H)).EndsIn J := by
    refine ends (E:=allSamples S E H) hu ?_
    rintro e ((⟨P,hp,s,hw,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
    · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).2 ∈ J
      rw [Deck.previous,ite_eq_left rfl]
      exact (hs P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
    · exact (he P hp).filter_mono (P.T.moving.flank_le 0 0)
    exact (hr P hp).filter_mono (P.T.flank_le 0 0)
  exact fun j hj => hh j ((testing_fewer ..).2 _ hj)

end Outward
end Hilbert16.Flags.Layout
