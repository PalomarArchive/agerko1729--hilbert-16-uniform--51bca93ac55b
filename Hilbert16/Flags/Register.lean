module

public import Hilbert16.Flags.SightLimit

@[expose] public section

/-! Active sectors control the jets of fields, while a
separate collection of junctions controls transitions.
Both collections can be restricted to a graph. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
structure Register (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι → ℝ) where
  active : ∀ i,Set (L.Sight bg y i)
  edge : ℕ → Set (Junction n (ι→ℂ))

namespace Register
variable (C : L.Register bg y) {F : Point n (ι→ℂ) → ℂ} {q : ℕ}

def panel : Panels n Y where
  casesAt := C.edge
  fields := fun q => ⨅ i,⨅ (_:i.val+1=q),⨅ s ∈ C.active i,s.ring
  scalar := by
    intro q z
    simp only [Subring.mem_iInf]
    exact fun i _ s _ => Sight.Tests.constant s z

theorem fields_iff : F ∈ C.panel.fields q ↔ ∀ (i : Fin (n+1)),i.val+1=q → ∀ s ∈ C.active i,s.Tests F := by
  simp only [panel,Subring.mem_iInf];rfl

theorem fields_zero : F ∈ C.panel.fields 0 := C.fields_iff.mpr fun _ h => by omega

theorem fields_at : F ∈ C.panel.fields (i.val+1) ↔ ∀ s ∈ C.active i,s.Tests F := by
  rw [fields_iff]
  exact ⟨fun h => h i rfl,fun h k hk => (Fin.ext (Nat.succ.inj hk)).symm ▸ h⟩

theorem mono {D : L.Register bg y} (h : ∀ i,D.active i ⊆ C.active i) :
    C.panel.fields q ≤ D.panel.fields q :=
  fun _ hm => D.fields_iff.mpr fun i hi s hs => (C.fields_iff.mp hm) i hi s (h i hs)

theorem sense (h : F ∈ C.panel.fields q) (v : X) : Response.sense L bg v F ∈ C.panel.fields q :=
  C.fields_iff.mpr fun i hi s hs => ((C.fields_iff.mp h) i hi s hs).sense v

def Reaches (i : Fin (n+1)) (F : Ω) (a : ℂ) := ∀ s ∈ C.active i,s.Reaches F a

theorem operation {a : ℂ} {g : ℂ → ℂ} (h : F ∈ C.panel.fields (i.val+1))
    (ht : C.Reaches i F a) (ha : AnalyticAt ℂ g a) : g ∘ F ∈ C.panel.fields (i.val+1) :=
  C.fields_at.mpr fun s hs => (C.fields_at.mp h s hs).apply (ht s hs) ha

end Register
end Hilbert16.Flags.Layout
