module

public import Hilbert16.Flags.Intrinsic.ActiveLift
public import Hilbert16.Flags.Intrinsic.GateAnchors
public import Hilbert16.Flags.Intrinsic.RegisterRestriction
public import Hilbert16.Flags.ProfileReturns

@[expose] public section

/-! Transfer of ambient derivative tests across one scalar
solve with enough independent accuracy for restoration. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Profile TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {M A B U p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
  {F : (ι→ℂ)→L[ℂ]ℂ} {i : Fin (n+1)} {d k s : ℕ} {W : Set α} {r : Option ℝ}
attribute [local irreducible] sampleBorder Moving.points
local notation "Y" => (ι→ℂ)
local notation "N" => P.step v D

lemma Moving.nonempty_zone (T : L.Moving m A B U p r) [m.NeBot] (i : Fin (n+1)) (k : ℕ) :
    (T.points k (T.zone i)).NeBot := by
  have hm : Tendsto (fun x => (x,(T.stage k x:ℂ))) m (T.points k (T.core i 1)) := by
    intro V hV
    change ∀ᶠ x in m,(x,(T.stage k x:ℂ)) ∈ V
    filter_upwards [T.every.mp hV] with x hx
    have hu := (T.back k x).le
    exact hx _ ⟨hu,by simpa using ((T.D x).levels i ⟨one_pos,le_rfl⟩).pos _ hu |>.le⟩ le_rfl
  exact (hm.mono_right (T.core_zone i k ⟨one_pos,le_rfl⟩)).neBot

lemma Deck.late.nonempty [m.NeBot] (B : ℝ) : (Deck.late m B).NeBot :=
  (Deck.late.arrives (m:=m) (B:=B) (t:=fun _ => ((-B:ℝ):ℂ)) tendsto_id (.of_forall fun _ => le_rfl) tendsto_const_nhds).neBot

def Profile.LiftsTo (P : Profile n ι) (Q : L.Register bg y) (A B p : ℝ) (W : Set α) (d : ℕ) :=
  0 < d ∧ ∀ {β : Type} {m : Filter β} [m.NeBot] {X : L.TargetFamily m B («Y»:=Y)} {φ : β→ℂ→Y},
    P.Landing bg y X φ d → (∀ᶠ x in m,X.anchor x ∈ W) →
    ∀ {i : Fin (n+1)} {u : L.Sight bg y i},u.Follows P X A (p+1) → u ∈ Q.restrictions.active i

variable [l.NeBot] {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
local notation "Q" => Outward.triple S E H

theorem Profile.Pulses.lifts (hp : P.Pulses L bg y B A (p+1) v D F)
    (hc : L.FreezeContext M y bg) (ha : 0 ≤ A) (hq : 2≤p+1)
    (hr : ∃ k>0,∃ W ∈ l,P.Returns L bg y B A (p+1+1) k W S E H) :
    ∃ V ∈ l,∃ d,(N).LiftsTo Q A B p V d := by
  obtain ⟨k,hk,W,hW,hw⟩ := hr
  obtain ⟨t,ht⟩ := exists_nat_gt (p+1)
  obtain ⟨s,hks,hts,d,hd,hs,V,hV,hv⟩ := ((eventually_ge_atTop k).and ((eventually_ge_atTop t).and hp.pins)).exists
  refine ⟨V∩W,inter_mem hV hW,d,hs.trans_le hd,?_⟩
  intro β m hm X φ hx hz i u hu
  have he := hu.previous hc ha hq (ht.le.trans (Nat.cast_le.mpr hts)) hd hx (hz.mono fun _ h => h.1) hv
  have hh : Tendsto (fun x => (x,(0:ℂ))) m (discs m (X.heightPow s)) := by
    intro O ho
    exact (discs.every.mp ho).mono fun x h => h _ (by simp [heightPow])
  let _ := hh.neBot
  obtain ⟨w,h₁,h₂⟩ := (hw ((((hx.previous.lower hs hd).sweep v).lower hk hks))
    (discs.base.eventually (hz.mono fun _ h => h.2))).sights i
  exact ⟨w,h₁,he.restrict h₂⟩

end Hilbert16.Flags.Layout
