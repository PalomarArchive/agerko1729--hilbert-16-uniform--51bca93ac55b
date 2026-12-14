module

public import Hilbert16.Flags.Segment.AtMotion
public import Hilbert16.Flags.PanelTravel

@[expose] public section

/-! Freezing on a chosen collection of active inputs. For
instance, these may be inputs on an implicit graph, so
a unit of the restricted algebra need not be invertible
off that graph. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ

structure Sight (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι → ℝ) (i : Fin (n+1)) where
  β : Type
  point : β → Point n (ι→ℂ)
  place : β → ℂ
  region : ℝ → Filter β
  site : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ H : Site L i point place (region δ),Active H bg (lift y)

namespace Sight
variable (P : L.Sight bg y i) {F G : Point n (ι→ℂ) → ℂ}

def Tests (F : Ω) := ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ S,samples L i P.point P.place bg F S (P.region δ)

theorem Tests.constant (z : ℂ) : P.Tests (fun _ => z) := by
  filter_upwards [P.site] with δ h
  obtain ⟨H,_⟩ := h
  exact ⟨⟨fun _ => z,fun _ _ => z⟩,H.restore (.constant z) (.of_forall fun _ => .of_forall fun _ _ _ _ => rfl)⟩

variable {P}

theorem Tests.sense (h : P.Tests F) (v : X) : P.Tests (sense L bg v F) := by
  filter_upwards [P.site,h] with δ h hh
  obtain ⟨H,hH⟩ := h
  obtain ⟨S,hs⟩ := hh
  exact ⟨_,hH.sense v hs⟩

theorem Tests.add (h : P.Tests F) (k : P.Tests G) : P.Tests (F + G) := by
  filter_upwards [P.site,h,k] with δ h hf hg
  obtain ⟨H,_⟩ := h
  obtain ⟨S,hS⟩ := hf
  obtain ⟨T,hT⟩ := hg
  obtain ⟨p,hp⟩ := H.equivalent.mp hS
  obtain ⟨q,hq⟩ := H.equivalent.mp hT
  let K : RowFormula n Y := ⟨S.live + T.live,S.frozen + T.frozen⟩
  refine ⟨K,H.restore (S:=K) (p.add q) ?_⟩
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· + ·) (hp a ha hy) (hq a ha hy)

theorem Tests.mul (h : P.Tests F) (k : P.Tests G) : P.Tests (F * G) := by
  filter_upwards [P.site,h,k] with δ h hf hg
  obtain ⟨H,_⟩ := h
  obtain ⟨S,hS⟩ := hf
  obtain ⟨T,hT⟩ := hg
  obtain ⟨p,hp⟩ := H.equivalent.mp hS
  obtain ⟨q,hq⟩ := H.equivalent.mp hT
  let K : RowFormula n Y := ⟨S.live * T.live,S.frozen * T.frozen⟩
  refine ⟨K,H.restore (S:=K) (p.mul q) ?_⟩
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· * ·) (hp a ha hy) (hq a ha hy)

def ring (P : L.Sight bg y i) : Subring Ω where
  carrier := {F | P.Tests F}
  one_mem' := Tests.constant P 1
  zero_mem' := Tests.constant P 0
  add_mem' := Tests.add
  mul_mem' := Tests.mul
  neg_mem' := by
    intro f hf
    rw [show -f = (fun _ : X => (-1:ℂ))*f from funext fun x => (neg_one_mul (f x)).symm]
    exact (Tests.constant P (-1)).mul hf

end Sight
end Hilbert16.Flags.Layout
