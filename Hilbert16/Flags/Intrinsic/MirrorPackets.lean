module

public import Hilbert16.Flags.Intrinsic.MirrorMixed
public import Hilbert16.Flags.OutwardVisit

@[expose] public section

/-! Reflected moving rows remain reflected on every late
individual trajectory, for some common small angular margin. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}


namespace Moving
variable {U A p : ℝ} {r : Option ℝ} (T : L.Moving m A B U p r)
  {i : Fin (n+1)} {X : β × ℂ → Point n (ι→ℂ)}

def Reflects (i : Fin (n+1)) (X : β × ℂ → Point n (ι→ℂ)) := ∀ᶠ δ in 𝓝[>] (0:ℝ),
  X ∘ reflectArg =ᶠ[T.points 0 (T.active i δ)] star ∘ X

variable {T}
omit [Fintype ι] in
theorem Reflects.each (h : T.Reflects i X) :
    ∀ᶠ a in m,(T.D a).moving.Reflects i (restrictAt a X) := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.individual h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.D a).moving.active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)

end Moving

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
local notation "P₀" => (D.raw bg i)
local notation "W₀" => (coord i ∘ P₀)
local notation "W" => (D.phase bg ε)

local notation "Z" => D.route bg ε base
local notation "P₁" => D.previous bg base i
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
open Moving Outward
attribute [local irreducible] sampleBorder

variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
local notation "Q₀" => mixedRegister S E
local notation "O" => OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base



include h hR H G
omit [m.NeBot] in
theorem Bounds.reflect_actual (i : Fin (n+1)) : T.Reflects i (D.actual bg ε (i.val+1)) := by
  obtain ⟨η,hη,hr⟩ := ((TestPath.small_parameters one_pos).and (H.reflect_raw i)).exists
  filter_upwards [G.read h hR H (i:=i),TestPath.small_parameters (half_pos hη.1)] with δ hd hδ
  have hv := hδ.2.trans_lt (half_lt_self hη.1)
  have hh := hr.filter_mono (G.active h hR H ⟨hδ.1,hv.le.trans hη.2⟩ hv)
  exact (hd.comp_tendsto (T.reflect_active i 0 δ)).trans (hh.trans (hd.symm.fun_comp star))

include hU
omit [m.NeBot] in
theorem Bounds.reflect_packets (h₀ : base ∘ reflectArg =ᶠ[Ω] star ∘ base) :
    ∀ᶠ a in m,∀ f : O a,(f.packet H hU base).Reflects := by
  have hb : T.Reflects 0 base := .of_forall fun δ => h₀.filter_mono
    ((T.active_zone 0 δ 0).trans (h.late hR))
  filter_upwards [hb.each,eventually_all.mpr (fun i => (G.reflect_actual h hR H i).each)] with a h₀ hi f
  exact ⟨h₀,hi,fun _ => .rfl⟩

end Deck
end Hilbert16.Flags.Layout
