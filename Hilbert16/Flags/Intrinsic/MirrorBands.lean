module

public import Hilbert16.Flags.Intrinsic.MirrorDeck

@[expose] public section

/-! A moving test path reflects on the whole sector.
This covers both of its signed transition filters. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n k : ℕ}
  {L : Layout f l n} {A B U p δ : ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ} {r : Option ℝ}
  {i : Fin (n+1)} {z : ℂ}

namespace TestPath
variable (D : L.TestPath a b A B U p r)

theorem mirrorMatch (hz : z ∈ D.zone i) : L.MirrorMatch a b b z := by
  have hs := D.zone_sector i hz
  have hv := (le_div_iff₀ (D.rate_pos i hs.1)).mpr hs.2.1
  have hr := (D.shape i).symmetric z.re (by linarith [hs.1]) z.im hv
  rw [point_re_im] at hr
  exact ⟨hr,fun _ => rfl⟩

theorem reflect_zone : conj z ∈ D.zone i ↔ z ∈ D.zone i := by
  simp [zone,CauchyGreen.Band.W,CauchyGreen.widened,CauchyGreen.closedTube]

theorem reflect_core : conj z ∈ D.core i δ ↔ z ∈ D.core i δ := by
  simp [core,CauchyGreen.closedTube]

theorem reflect_margin (hz : z ∈ D.zone i) : D.margin i (conj z) = D.margin i z := by
  simp only [margin,conj_re,(D.mirrorMatch hz).angle]

end TestPath

namespace Moving
variable (T : L.Moving m A B U p r) {O : β → Set ℂ}

theorem reflect_points (h : ∀ᶠ x in T.points k O,conj x.2 ∈ O x.1) :
    Tendsto reflectArg (T.points k O) (T.points k O) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_comap.mono_left inf_le_left),tendsto_principal.mpr ?_⟩
  exact (h.and (T.here k O)).mono fun _ hx => ⟨hx.1,hx.2.2⟩

theorem reflect_zone (i : Fin (n+1)) (k : ℕ) :
    Tendsto reflectArg (T.points k (T.zone i)) (T.points k (T.zone i)) :=
  T.reflect_points ((T.here k _).mono fun x hx => (T.D x.1).reflect_zone.mpr hx.1)

theorem reflect_active (i : Fin (n+1)) (k : ℕ) (δ : ℝ) :
    Tendsto reflectArg (T.points k (T.active i δ)) (T.points k (T.active i δ)) := by
  refine T.reflect_points ((T.here k _).mono fun x hx => ?_)
  exact ⟨(T.D x.1).reflect_zone.mpr hx.1.1,fun j hj he => hx.1.2 j hj ((T.D x.1).reflect_core.mp he)⟩

theorem reflect_flank (i : Fin (n+1)) (k : ℕ) : Tendsto reflectArg (T.flank i k) (T.flank i k) := by
  rintro S ⟨ε,he,h⟩
  refine ⟨ε,he,?_⟩
  filter_upwards [(T.reflect_zone i k).eventually h,T.here k (T.zone i)] with x hx hh ht
  exact hx (((T.D x.1).reflect_margin hh.1).trans_lt ht)

theorem reflect_collar [m.NeBot] (i : Fin (n+1)) (k : ℕ) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto reflectArg (T.points k (T.collar i δ)) (T.points k (T.collar i δ)) := by
  apply T.reflect_points
  filter_upwards [T.here k _,(T.here k (T.zone i)).filter_mono (T.collar_zone i k hδ)] with x hx hh
  exact (((T.D x.1).mirrorMatch hh.1).collar i).mpr hx.1

theorem reflect_narrow [m.NeBot] (i : Fin (n+1)) (k : ℕ) : Tendsto reflectArg (T.narrow i k) (T.narrow i k) := by
  intro S h
  change ∀ᶠ δ in 𝓝[>] (0:ℝ),S ∈ T.points k (T.collar i δ) at h
  exact (h.and (TestPath.small_parameters one_pos)).mono fun _ hx => T.reflect_collar i k hx.2 hx.1

end Moving
end Hilbert16.Flags.Layout
