module

public import Hilbert16.Flags.ProfileStored

@[expose] public section

/-! Closing a complete motion record at a single ordinary
germ and carrying it to smaller ordinary domains. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {y : ι→ℝ} {P : Profile n ι}
    {C H : L.Register bg y} {J K : Set (ι→ℂ)}
    {D : Tree n (ι→ℂ) (n+1)} {m : Filter β} {R : β → L.Register bg y}
    {v : ι→ℂ}
open scoped Classical
local notation "Y" => (ι→ℂ)

namespace Profile

def Archived (P : Profile n ι) (C : L.Register bg y) (J : Set Y) :=
  P.valid L bg C J ∧ P.Stored C J

lemma valid.transport (h : P.valid L bg C J) (hk : K⊆J) (ht : ∀ q ≤ n+1,C.panel.Transports H.panel J K q) :
    P.valid L bg H K :=
  ⟨h.1.transfer ht,fun w => ⟨fun x hx => (h.2 w).1 x (hk hx),
    fun q hq j => (ht _ (by omega)).uncharged ((h.2 w).2 q hq j)⟩⟩

namespace Archived
variable (h : P.Archived C J)
include h
theorem transport (hk : K⊆J) (ht : ∀ q ≤ n+1,C.panel.Transports H.panel J K q) :
    P.Archived H K := ⟨h.1.transport hk ht,h.2.transport (ht _ le_rfl)⟩

theorem restrict (ht : H.Refines C) (hk : K⊆J) : P.Archived H K :=
  h.transport hk (fun _ _ => ht.transports hk _)

theorem step (hf : C.panel.Fits J D) (hc : D.Clean) (hv : (P.motion L bg v).partialTip D (lift y)≠0)
    (hd : ∀ w,Nonempty ((P.motion L bg w).Derivative L bg D C J))
    (hi : (P.motion L bg v).UnitSlopes L bg D C J) : (P.step v D).Archived C J := by
  have ht : C.Refines C := Register.Fewer.refines ⟨fun _ => Subset.rfl,fun _ => Subset.rfl⟩
  have hs w := (hd w).some.slopes
  exact ⟨⟨h.1.1,fun w => (h.1.2 w).constrain (h.1.2 v) (hs w) (hs v) hi Subset.rfl
    (fun _ _ => ht.transports Subset.rfl _)⟩,h.2.step hf hc hv (hd v) (fun _ => hd _)⟩

end Archived
end Profile

namespace GraphTangent
variable {T : GraphTangent n ι}
def Derivative.restrict (h : T.Derivative L bg D C J) (hr : H.Refines C) (hk : K⊆J) :
    T.Derivative L bg D H K :=
  ⟨h.tree,⟨h.fits.legal.restrict hk,hr.checked h.fits.checked⟩,h.clean,h.tip,h.rows⟩

theorem UnitSlopes.restrict (h : T.UnitSlopes L bg D C J) (hr : H.Refines C) (hk : K⊆J) :
    T.UnitSlopes L bg D H K :=
  ⟨fun _ hx => h.tip _ (hk hx),fun q hq => (hr.transports hk q).uncharged (h.row q hq)⟩

end GraphTangent
end Hilbert16.Flags.Layout
