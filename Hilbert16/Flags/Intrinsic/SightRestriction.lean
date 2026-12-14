module

public import Hilbert16.Flags.RegisterVisit

@[expose] public section

/-! A sight may be restricted to a smaller filter, or realized
by another family having the same point and height samples there. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Sight
open Transfer Complexify Response
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {i : Fin (n+1)}
  (P Q : L.Sight bg y i)
local notation "X" => Point n (ι→ℂ)

def inputs (δ : ℝ) := map (fun x => (P.point x,P.place x)) (P.region δ)

def Refines := ∀ S ∈ 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),∃ ε ∈ S,P.inputs δ ≤ Q.inputs ε

lemma Refines.refl : P.Refines P := fun _ h => Filter.Eventually.mono h fun _ hz => ⟨_,hz,le_rfl⟩

variable {P Q} {R : L.Sight bg y i} {F : Point n (ι→ℂ) → ℂ} {c : ℂ}

lemma Refines.trans (h : P.Refines Q) (g : Q.Refines R) : P.Refines R := by
  intro S hs
  filter_upwards [h _ (g S hs)] with δ ht
  obtain ⟨ε,⟨η,hη,hε⟩,hδ⟩ := ht
  exact ⟨η,hη,hδ.trans hε⟩

lemma Refines.of_mono (h : ∀ᶠ δ in 𝓝[>] (0:ℝ),P.inputs δ ≤ Q.inputs δ) : P.Refines Q := by
  intro S hs
  filter_upwards [hs,h] with δ hs h
  exact ⟨δ,hs,h⟩

lemma Refines.tests (h : P.Refines Q) (hf : Q.Tests F) : P.Tests F := by
  filter_upwards [h _ hf] with δ ht
  obtain ⟨ε,⟨S,hS⟩,he⟩ := ht
  refine ⟨S,fun N => ?_⟩
  obtain ⟨r,hr,C,hC⟩ := hS N
  let U := {v : X × ℂ | L.FrozenAt bg i F S N r (jetPrice i v.1 v.2 C) v.1}
  exact ⟨r,hr,C,he (show U ∈ Q.inputs ε from hC)⟩

lemma Refines.reaches (h : P.Refines Q) (hf : Q.Reaches F c) : P.Reaches F c := by
  filter_upwards [h _ hf] with δ ht
  obtain ⟨ε,hε,he⟩ := ht
  intro S hs
  exact he (show (F ∘ Prod.fst) ⁻¹' S ∈ Q.inputs ε from hε hs)

lemma Refines.first {M : ℝ} (h : P.Refines Q) (hq : Q ∈ (Register.first L M bg y).active i) :
    P ∈ (Register.first L M bg y).active i := fun _ hf => h.tests (hq _ hf)

end Hilbert16.Flags.Layout.Sight
