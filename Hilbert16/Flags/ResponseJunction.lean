module

public import Hilbert16.Flags.ResponseBorder

@[expose] public section

/-! The two filters used in transition estimates both
give the required separation and cutoff compensation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)

variable {L} {A B U p : ℝ} (T : L.Moving m A B U p)
    (ord : β × ℂ → Y)

lemma narrowBorder [m.NeBot] : T.Border b (T.narrow b 0) :=
  ⟨fun _ h => Moving.tiny.mono (fun _ hd => (T.collar_border b hd).annulus h),
    Moving.tiny.mono (fun _ hd => (T.collar_border b hd).collar),
    fun ha => Moving.tiny.mono (fun _ hd => (T.collar_border b hd).narrow ha)⟩

lemma narrowHeight [m.NeBot] {j : Fin (n+1)} (hj : j < b) : T.re j =o[T.narrow b 0] T.re b := by
  refine IsLittleO.of_bound fun c hc => ?_
  have hg := ((T.re_large j 0).mono_left ((T.narrow_zone b 0).trans (T.zone_le hj.le 0)))
  have he : ∀ᶠ t in T.narrow b 0,T.re j t ≤ c*T.re b t := by
    refine Moving.tiny.mono fun ε hε => ?_
    exact (T.core_order hj ⟨half_pos hε.1,by linarith [hε.2]⟩ hc 0).filter_mono (T.collar_core b 0 hε)
  filter_upwards [he,hg.eventually_ge_atTop 0,(T.narrow_large b 0).eventually_ge_atTop 0] with t ht hj hb
  rwa [Real.norm_of_nonneg hj,Real.norm_of_nonneg hb]

lemma eventually_le {f g : β → ℝ} (h : f =o[m] g) (hg : Tendsto g m atTop) : ∀ᶠ t in m,f t ≤ g t := by
  filter_upwards [h.bound one_pos,hg.eventually_ge_atTop 0] with t ht hg
  rw [one_mul,Real.norm_of_nonneg hg,Real.norm_eq_abs] at ht
  exact (le_abs_self _).trans ht

theorem narrowOverlap [m.NeBot] : Overlap L b (T.point ord) (T.narrow b 0) := by
  refine ⟨fun j hj => (T.re_large j 0).mono_left ((T.narrow_zone b 0).trans (T.zone_le hj 0)),
    fun _ hj => narrowHeight b T hj,fun j hj => ?_,borderCost ord (narrowBorder b T)⟩
  refine scale_slow (T.narrow_zone b 0) j hj ?_
  rcases hj.eq_or_lt with rfl|hj
  · exact .of_forall fun _ => le_rfl
  exact eventually_le (narrowHeight b T hj) (T.narrow_large _ _)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L)
    (bg : Fin (n+1) → Y → ℂ) (J : Set Y)

theorem sideOverlap : Overlap L b id (L.sideFilter bg J b) := by
  refine ⟨fun _ hj => L.side_large bg J b hj,fun _ hj => L.side_separated bg J b hj le_rfl,
    fun j hj d hd => ?_,fun j s hj hu hl hs C => ?_⟩
  · have ht : ∀ᶠ z in L.sideFilter bg J b, height j z ≤ height b z := by
      rcases hj.eq_or_lt with rfl|hj
      · exact .of_forall fun _ => le_rfl
      exact eventually_le (L.side_separated bg J b hj le_rfl) (L.side_large bg J b le_rfl)
    obtain ⟨k,hk⟩ := ht
    refine ⟨k,?_⟩
    filter_upwards [hk] with A ha β m _ B U p T ord K hi
    exact scale_slow (T.flank_border b k).zone j hj (ha T hi) _ hd
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact borderCost ord (T.flank_border b 0) j s hj hu hl hs C

end Hilbert16.Flags.Response
