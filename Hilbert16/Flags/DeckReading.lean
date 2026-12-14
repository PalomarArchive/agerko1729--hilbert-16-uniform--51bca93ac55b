module

public import Hilbert16.Flags.DeckView
public import Hilbert16.Flags.Segment.Contact

@[expose] public section

/-! On every sufficiently narrow active region the geometric
test reads the exact corresponding restored branch. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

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

variable {η : ℝ}
include h hR H G
omit [m.NeBot] in
lemma Bounds.active (hd : δ ∈ Ioc (0:ℝ) 1) (he : δ < η) :
    T.points 0 (T.active i δ) ≤ D.active bg B i A p η := by
  have ht := T.active_zone i δ 0
  have hh := G.sample (i:=i) h hR 0 (.of_forall fun _ => .inl rfl)
  obtain ⟨S⟩ := hh.1.attains H.analytic H.symmetry
  have hr := (eventually_all.mpr (hh.2.symm.reverse_if S hd.1.le he)).filter_mono ht
  have h₀ := (zone.here.filter_mono (G.zone h hR)).filter_mono ht
  refine le_inf (ht.trans (h.late hR)) (le_principal_iff.mpr ?_)
  filter_upwards [hr,h₀,(h.origin (i:=i)).active hd] with x hr hz ha
  exact ⟨hz,fun j hj hv => ha.2 j hj (hr j ⟨⟨ha.1.1.1,hv.1.2⟩,hv.2⟩)⟩

omit [m.NeBot] in
lemma Bounds.reading : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.points 0 (T.active i δ),
    (fun z => g (x.1,z)) =ᶠ[𝓝 x.2] (fun z => D.raw bg i (x.1,z)) := by
  have hp := H.draft.own H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small i
  filter_upwards [TestPath.small_parameters (by linarith [G.small.1] : 0 < ε/8)] with δ hδ
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ.1,by linarith [hδ.2,G.small.2]⟩
  filter_upwards [hp.filter_mono (G.active h hR H hd (by linarith [hδ.2,G.small.1]))] with x hx
  filter_upwards [hx] with z hz
  exact congrArg (fun s => L.jointPoint bg (D.a x.1) (z,s)) hz

omit [m.NeBot] in
lemma Bounds.read : ∀ᶠ δ in 𝓝[>] (0:ℝ),g =ᶠ[T.points 0 (T.active i δ)] D.raw bg i :=
  (G.reading h hR H).mono fun _ hh => hh.mono fun _ hx => hx.eq_of_nhds

omit [m.NeBot] in
lemma Bounds.pair {s : Filter (β × ℂ)}
    (hs : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ T.points 0 (T.active i δ) ∧ s ≤ T.points 0 (T.active (prev i) δ)) :
    (∀ η>0,s ≤ D.overlap bg B i A p η) ∧ g =ᶠ[s] D.raw bg i ∧
      D.actual bg ε ((prev i).val+1) =ᶠ[s] D.raw bg (prev i) := by
  have hd := (TestPath.small_parameters one_pos).and ((G.read h hR H (i:=i)).and (G.read h hR H (i:=prev i)))
  obtain ⟨δ,hδ,h₁,h₂⟩ := hd.exists
  refine ⟨fun η hη => ?_,h₁.filter_mono (hs δ hδ).1,h₂.filter_mono (hs δ hδ).2⟩
  have ht : min δ (η/2) ∈ Ioc (0:ℝ) 1 := ⟨lt_min hδ.1 (half_pos hη),(min_le_left _ _).trans hδ.2⟩
  have hu := (min_le_right δ _).trans_lt (half_lt_self hη)
  exact le_inf ((hs _ ht).1.trans (G.active h hR H ht hu)) ((hs _ ht).2.trans (G.active h hR H ht hu))

lemma Bounds.narrow : (∀ η>0,T.narrow i 0 ≤ D.overlap bg B i A p η) ∧
    g =ᶠ[T.narrow i 0] D.raw bg i ∧ D.actual bg ε ((prev i).val+1) =ᶠ[T.narrow i 0] D.raw bg (prev i) :=
  G.pair h hR H (fun _ hd => ⟨fun _ he => (T.collar_active i 0 hd).mono (fun _ hh => hh he),T.narrow_child i 0 hd⟩)

lemma Bounds.flank : (∀ η>0,T.flank i 0 ≤ D.overlap bg B i A p η) ∧
    g =ᶠ[T.flank i 0] D.raw bg i ∧ D.actual bg ε ((prev i).val+1) =ᶠ[T.flank i 0] D.raw bg (prev i) :=
  G.pair h hR H (fun _ hd => ⟨T.flank_active i 0 hd,T.flank_child_active i 0 hd⟩)

end Deck
end Hilbert16.Flags.Layout


