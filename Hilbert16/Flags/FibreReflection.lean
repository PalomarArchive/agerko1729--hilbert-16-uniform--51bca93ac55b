module

public import Hilbert16.Flags.FibrePacket
public import Hilbert16.Flags.Intrinsic.MirrorRays
public import Hilbert16.Flags.Variations.RayLinked
public import Hilbert16.Flags.Variations.FibreLinked

@[expose] public section

/-! The fixed-anchor tests retain symmetry and the quantitative
connection of each pair of consecutive rows. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving (m ×ˢ e) A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
local notation "𝒰" => SProd.sprod e (atTop : Filter ℝ)

variable {T}
omit [Fintype ι] in
lemma Reflects.fibre (h : T.Reflects i g) : ∀ᶠ a in m,(T.fibre a).Reflects i (focus a g) := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.slicing h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.fibre a).active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)

end Hilbert16.Flags.Layout.Moving

open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck (l ×ˢ m) ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late (SProd.sprod l m) B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "t" => (Fin.val i+1)
local notation "F" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

open Moving RealProfile

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : (α × β) × ℂ → Point n (ι→ℂ))
local notation "W" => (D.phase bg ε)
local notation "Z" => D.route bg ε base
variable (he : D.Held bg A B p ε d) (hr : D.Batches bg y d) (h₀ : D.a=Prod.fst)
attribute [local irreducible] sampleBorder

local notation "O" => OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base
local notation "O₁" => OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base
local notation "𝒰" => SProd.sprod m (atTop : Filter ℝ)
variable {a : α}


include h hR H G hU
theorem Bounds.reflect_fibres (h₁ : base ∘ reflectArg =ᶠ[Ω] star ∘ base) :
    ∀ᶠ a in l,∀ f : O a,∀ ha,(f.packet H hU base ha).Reflects := by
  have hb : T.Reflects 0 base := .of_forall fun δ => h₁.filter_mono
    ((T.active_zone 0 δ 0).trans (h.late hR))
  filter_upwards [hb.fibre,eventually_all.mpr (fun i => (G.reflect_actual h hR H i).fibre)] with a h₀ hi f ha
  exact ⟨h₀,hi⟩

theorem Bounds.linked_fibres :
    ∀ᶠ a in l,∀ f : O a,∀ ha,(f.packet H hU base ha).Linked := by
  filter_upwards [(G.linked H base h hR).fibre] with a hl f ha
  exact hl

end Deck
end Hilbert16.Flags.Layout
