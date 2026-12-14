module

public import Hilbert16.Flags.ProfileSaved

@[expose] public section

/-! Certificates for a scalar solve on an observed
register with a nonvanishing central denominator. -/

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

structure Passage (P : Profile n ι) (C : L.Register bg y) (J : Set Y) (v : Y) (D : Tree n Y (n+1)) : Prop where
  fits : C.panel.Fits J D
  old : P.Archived C J
  next : (P.step v D).Archived C J
  unit : (P.motion L bg v).UnitSlopes L bg D C J
  checks : P.Checks C v D
  safety : P.Safety C
  limited : ∀ w,P.Limited C w
  slope : ∃ E : (P.motion L bg v).Derivative L bg D C J,C.Limits E.tree (E.tree.centerValue (lift y))

theorem passage_of_limits (hr : H.Refines C) (hk : K⊆J)
    (hp : P.Archived C J) (hf : C.panel.Fits J D) (hc : D.Clean)
    (hn : (P.motion L bg v).partialTip D (lift y)≠0)
    (hd : ∀ w,Nonempty ((P.motion L bg w).Derivative L bg D C J))
    (E : (P.motion L bg v).Derivative L bg D C J)
    (he : H.Limits E.tree (E.tree.centerValue (lift y)))
    (ht : ∀ x∈K,(P.motion L bg v).partialTip D x≠0)
    (hs : (P.step v D).Safety H) (hh : P.Safety H ∧ ∀ w,P.Limited H w) :
    P.Passage H K v D := by
  have hz : {z : ℂ | z ≠ 0} ∈ 𝓝 (E.tree.centerValue (lift y)) := by
    rw [E.tip];exact eventually_ne_nhds hn
  have hf' : H.panel.Fits K D := ⟨hf.legal.restrict hk,hr.checked hf.checked⟩
  have h₀ := hp.restrict hr hk
  have h₁ := (E.restrict hr hk).unit ht (he.inside le_rfl hz)
  have hd' w := (hd w).some.restrict hr hk
  exact ⟨hf',h₀,h₀.step hf' hc hn (fun w => ⟨hd' w⟩) h₁,h₁,⟨hs,hh.2 _⟩,hh.1,hh.2,E.restrict hr hk,he⟩

end Profile
end Hilbert16.Flags.Layout

