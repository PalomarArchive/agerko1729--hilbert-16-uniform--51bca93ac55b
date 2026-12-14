module

public import Hilbert16.Flags.RegisterVisit
public import Hilbert16.Flags.IndividualZone

@[expose] public section

/-! Registration on one path that advances to infinity at a
fixed anchor. The input depends on the geometric position only. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}

local notation "ℛ" => T.points 0 (T.zone i)

variable [l.NeBot] {M : ℝ} {y : ι→ℝ}
  (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n (ι→ℂ))
  (Q : L.Register bg y)

def Registered [m.NeBot] (hv : ∀ i,T.MasterTrial y bg i (X (i.val+1))) (hw : T.Similar W) :=
  (∀ i,(hv i).sight hc hA hp ∈ Q.active i) ∧ (∀ i,hw.joint X i ∈ Q.edge i.val)

def FixedAcceptance (a : β) :=
  ∀ (hv : ∀ i,(T.D a).moving.MasterTrial y bg i (restrictAt a (X (i.val+1))))
    (hw : (T.D a).moving.Similar (fun i => restrictAt a (W i))),
    (T.D a).moving.Registered hc hA hp (fun i => restrictAt a (W i)) (fun j => restrictAt a (X j)) Q hv hw

variable {T W X Q}

theorem visit_each (hr : ∀ i,T.Restores bg i (X (i.val+1)))
    (ht : ∀ i,∀ᶠ a in m,(T.D a).moving.Tracks i (restrictAt a (X (i.val+1))))
    (hv : ∀ i,∀ᶠ a in m,(T.D a).moving.MasterTrial y bg i (restrictAt a (X (i.val+1))))
    (hw : ∀ᶠ a in m,(T.D a).moving.Similar (fun i => restrictAt a (W i)))
    (hq : ∀ᶠ a in m,T.FixedAcceptance hc hA hp W X Q a)
    {J : Set (ι→ℂ)} (he : ∃ K ⊆ J,T.Endpoints X K) : T.TravelsIndividually W X Q.panel J := by
  obtain ⟨K,hK,hc',he⟩ := he
  filter_upwards [eventually_all.mpr fun i => (hr i).each,eventually_all.mpr ht,eventually_all.mpr hv,hw,hq,T.each he]
    with a hr ht hv hw hq he
  obtain ⟨hs,hj⟩ := hq hv hw
  refine ⟨0,?_⟩
  rw [delay_zero]
  exact visit hc hA hp Q hw ⟨K,hK,hc',he⟩ hr ht hv hs hj

end Hilbert16.Flags.Layout.Moving


