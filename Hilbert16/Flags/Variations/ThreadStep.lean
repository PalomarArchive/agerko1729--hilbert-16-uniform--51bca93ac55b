module

public import Hilbert16.Flags.Variations.Thread

@[expose] public section

/-! A smaller set of junctions can be enlarged by all sufficiently
short translations in one ordinary direction. The fields still
satisfy the original active tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify TrialSegment Implicit
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {P : Profile n ι} {C R : L.Register bg y} {v : ι→ℂ} {J : Set (ι→ℂ)}
  {j k : Junction n (ι→ℂ)} {s : j.ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "𝒜" => (fun x => P.arc L bg i v (j.before x))
local notation "𝒢" => (fun x => P.swing L bg i v (j.after x))
local notation "ℰ" => (discs j.l (radiusAt i ∘ j.before))
local notation "Z" => (Complex.re ∘ j.phase)
local notation "T" => (P.motion L bg v)
attribute [local irreducible] sampleBorder

namespace Threaded
variable (h : P.Threaded C R v) {W : j.ι→ℂ}
local notation "𝓦" => (P.thread C R v)

theorem trialRing : (𝓦).panel.trialRing J q = C.panel.trialRing J q := by
  cases q with
  | zero =>
    ext F
    constructor
    · rintro ⟨D,hD,rfl⟩;exact ⟨D,⟨hD.legal,C.fields_zero⟩,rfl⟩
    rintro ⟨D,hD,rfl⟩;exact ⟨D,⟨hD.legal,(𝓦).fields_zero⟩,rfl⟩
  | succ q => rfl

include h

theorem advance (hj : j∈R.edge i.val) (hs : Rate j.l Z 2 s) (hw : NearPhase j.l j.phase W) :
    ∀ᶠ a in atTop,Rate j.l Z 2 (s+shortStep W a) ∧ Tendsto (insertChord s (shortStep W a)) (zone j.l) ℰ := by
  have hz := hw.large j.large
  filter_upwards [eventually_ge_atTop (2:ℝ)] with a ha
  have hv := hs.add (hw.symm.rate hz ((shortStep_rate hz a).weaken ha)) j.large
  exact ⟨hv,chord_discs ((h.width hj hs).and (h.width hj hv))⟩

theorem crosses (hj : j∈R.edge i.val) (hs : Rate j.l Z 2 s) (hw : NearPhase j.l j.phase W)
    {D : Tree n Y (i.val+1)} (hd : (𝓦).panel.Fits J D) :
    ∀ᶠ a in atTop,
      let x := fun t => 𝒜 t (s t+shortStep W a t)
      let z := fun t => 𝒢 t (s t+shortStep W a t)
      Tree.Crossing x z (heightRow i ∘ x) j.l D := by
  filter_upwards [h.advance hj hs hw] with a ha
  exact hd.checked.2.1 _ (h.shifted hj ha.1)

variable [l.NeBot] {M : ℝ} (hc : L.FreezeContext M y bg) (ho : C.Watches hc)
  (hp : P.valid L bg C J) (hg : P.Safety C) (ht : P.OrdinaryReady (lift y)) (hy : lift y ∈ J)
include hc ho hp hg ht hy

theorem discs_at (hj : j∈R.edge i.val) (hs : Rate j.l Z 2 s) (hw : NearPhase j.l j.phase W)
    (u w : j.ι→X) (hu : (fun x => 𝒜 x (s x)) =ᶠ[j.l] u) (hv : (fun x => 𝒢 x (s x)) =ᶠ[j.l] w)
    (he : (Junction.mk j.ι j.l W (hw.large j.large) u w) ∈ (𝓦).edge i.val) :
    Nonempty ((𝓦).panel.TwoDiscs J i.val ((T).sense L bg)
      (Junction.mk j.ι j.l W (hw.large j.large) u w) ((T).chargeSpeed L bg i.isLt)) := by
  let k := Junction.mk j.ι j.l W (hw.large j.large) u w
  have hS := h.sweep _ _ hj
  have hV := h.valid hp
  have hm := h.refines.linked h.linked i k he
  obtain ⟨_,hb⟩ := hm.2
  obtain ⟨H,hH⟩ := hc.border_active (.inl rfl) hb.le
  have ha := hw.action j.large discs.base (hS.actions hc h.linked ho hp hg)
  have ha' : (𝓦).panel.DiscTrial J i.val ((T).sense L bg) k ℰ 𝒢 := by
    have hd := hS.trial hc h.linked ho hp hg ht hy
    unfold Panels.DiscTrial
    rw [trialRing]
    exact ⟨hw.action j.large discs.base hd.1,fun _ hf => (hw.pull discs.base).rate (j.large.comp discs.base) (hd.2 _ hf)⟩
  refine ⟨(hV.2 v).twoDiscs (p:=k) hV.1 i.isLt he (c:=s) (d:=s) ha ha' hu hv hm.1.1.symm
    (hH.exacts.and hH.late) ((h.advance hj hs hw).mono fun _ ha => ⟨ha.2,ha.2⟩) ?_⟩
  exact fun D hD => h.crosses hj hs hw hD

end Threaded
end Hilbert16.Flags.Layout.Profile
