module

public import Hilbert16.Flags.Intrinsic.MirrorZone
public import Hilbert16.Flags.Intrinsic.MirrorSight
public import Hilbert16.Flags.Intrinsic.RegisterDeck

@[expose] public section

/-! Reflection maps each active sampling of a restored deck
to itself and conjugates all its physical coordinates. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B M p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}

def reflectArg (x : β × ℂ) := (x.1,conj x.2)

namespace Deck
variable {D : L.Deck m ι} (H : D.Data bg y M A B p d k) (i : Fin (n+1))
local notation "Ω" => late m B
local notation "b" => background bg D.seed

theorem late.reflectArg : Tendsto reflectArg (late m B) (late m B) := by
  refine late.arrives late.far late.low ?_
  have ht := (late.height (m:=m) (B:=B)).neg
  rw [neg_zero] at ht
  exact ht

include H
theorem Data.mirrorMatch :
    ∀ᶠ x in Ω,L.MirrorMatch (D.a x.1) (b x.1) (b x.1) x.2 := by
  filter_upwards [H.draft.symmetric,H.draft.jets.value.eventually H.symmetry] with x hx hs
  refine ⟨fun j hj => ?_,fun _ => rfl⟩
  exact (congrArg (bg j) hx).trans (hs j hj)

theorem Data.reflect_active (δ : ℝ) : Tendsto reflectArg (D.active bg B i A p δ) (D.active bg B i A p δ) := by
  refine tendsto_inf.mpr ⟨late.reflectArg.mono_left inf_le_left,tendsto_principal.mpr ?_⟩
  have hu : ∀ᶠ x in D.active bg B i A p δ,x.2 ∈ L.targetActive (D.a x.1) (b x.1) A B p i δ :=
    le_principal_iff.mp inf_le_right
  filter_upwards [H.mirrorMatch.filter_mono inf_le_left,hu] with x hx hu
  exact (hx.active i).mpr hu

theorem Data.reflect_overlap (δ : ℝ) :
    Tendsto reflectArg (D.overlap bg B i A p δ) (D.overlap bg B i A p δ) :=
  tendsto_inf.mpr ⟨(H.reflect_active i δ).mono_left inf_le_left,(H.reflect_active (prev i) δ).mono_left inf_le_right⟩

variable [l.NeBot]

theorem Data.reflect_raw : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    D.raw bg i ∘ reflectArg =ᶠ[D.active bg B i A p δ] star ∘ D.raw bg i := by
  filter_upwards [H.rows.regular i,H.site (i:=i)] with δ hr hz
  obtain ⟨Z,hZ⟩ := hz
  filter_upwards [hr,hZ.base.eventually H.symmetry] with x hr hs
  change L.jointPoint bg (D.a x.1) (conj x.2,D.row i x.1 (conj x.2)) = _
  rw [hr.2]
  exact L.joint_mirror bg _ hs

theorem Data.reflect_sight : (H.sight i).Reflected (H.sight i) := by
  refine Sight.Reflected.of_mono ((H.reflect_raw i).mono fun δ hd => ?_)
  intro S hS
  change ∀ᶠ x in D.active bg B i A p δ,(D.raw bg i x,x.2) ∈ S at hS
  change ∀ᶠ x in D.active bg B i A p δ,(star (D.raw bg i x),conj x.2) ∈ S
  filter_upwards [(H.reflect_active i δ).eventually hS,hd] with x hx hd
  change D.raw bg i (reflectArg x) = star (D.raw bg i x) at hd
  rwa [hd] at hx

end Deck
end Hilbert16.Flags.Layout
