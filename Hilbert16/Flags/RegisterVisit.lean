module

public import Hilbert16.Flags.FirstRegister

@[expose] public section

/-! The two parts of the register give active regularity
and the joint narrow estimates on a moving family. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Moving
variable {drift : Option ℝ} {T : L.Moving m A B U p drift} {x : β × ℂ → Point n (ι→ℂ)}
    [l.NeBot] [m.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
    (h : T.MasterTrial y bg i x)

def MasterTrial.sight : L.Sight bg y i where
  β := β × ℂ
  point := x
  place := Prod.snd
  region := fun δ => T.points 0 (T.active i δ)
  site := (TestPath.small_parameters (by norm_num : (0:ℝ) < 1/2)).mono fun _ hδ => h.site hc hA hp hδ

omit [m.NeBot] in
theorem MasterTrial.first : h.sight hc hA hp ∈ (Register.first L M bg y).active i := by
  rintro F ⟨s,hs⟩
  exact (h.freezes hc hA hp (hs A hA)).mono fun _ he => ⟨s,he⟩

theorem MasterTrial.near {F : Point n (ι→ℂ) → ℂ} (hr : T.Restores bg i x) (ht : T.Tracks i x)
    (hf : (h.sight hc hA hp).Tests F) : T.NearRow i (F ∘ x) := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ) < 1/2),hf] with δ he hh
  obtain ⟨s,hs⟩ := hh
  exact hr.activeRow ht h hc hA hp he hs

variable {W : Fin (n+1) → β × ℂ → ℂ} {z : ℕ → β × ℂ → Point n (ι→ℂ)} {J : Set (ι→ℂ)}

def Similar.joint (hu : T.Similar W) (z : ℕ → β × ℂ → Point n (ι→ℂ)) (i : Fin (n+1)) : Junction n Y :=
  ⟨β × ℂ,T.narrow i 0,W i,hu.narrow_large i 0,z (i.val+1),z i.val⟩

theorem visit (C : L.Register bg y) (hu : T.Similar W)
    (he : ∃ K ⊆ J,T.Endpoints z K)
    (hr : ∀ i,T.Restores bg i (z (i.val+1))) (ht : ∀ i,T.Tracks i (z (i.val+1)))
    (hm : ∀ i,T.MasterTrial y bg i (z (i.val+1)))
    (hs : ∀ i,(hm i).sight hc hA hp ∈ C.active i)
    (hj : ∀ i,hu.joint z i ∈ C.edge i.val) : T.Visits W z C.panel J := by
  refine ⟨?_,fun i D hD => hD.checked.2.1 _ (hj i),he,hu⟩
  rintro i _ ⟨D,hD,rfl⟩
  exact (hm i).near hc hA hp (hr i) (ht i) (C.fields_at.mp hD.root _ (hs i))

end Moving
end Hilbert16.Flags.Layout
