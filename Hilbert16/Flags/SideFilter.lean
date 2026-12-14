module

public import Hilbert16.Flags.ZoneRecovery

@[expose] public section

/-! As the buffer threshold increases, the real parts of all slower
scales become separated even at the side of the current band. -/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))

def sideFilter : Filter (Point n Y) where
  sets := {s | ∃ k, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.flank i k, T.point ord x ∈ s}
  univ_sets := ⟨0,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => univ_mem⟩
  sets_of_superset := by
    rintro s t ⟨k,h⟩ ht
    refine ⟨k,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord K hi
    exact (h T hi).mono fun _ hx => ht hx
  inter_sets := by
    rintro s t ⟨j,h⟩ ⟨k,g⟩
    refine ⟨max j k,?_⟩
    filter_upwards [h,g] with A h g β m _ B U p T ord K hi
    exact ((h T hi).filter_mono (T.flank_later _ (le_max_left j k))).and ((g T hi).filter_mono (T.flank_later _ (le_max_right j k)))

def coord (i : Fin (n+1)) (w : Point n Y) := w.1 i
def height (i : Fin (n+1)) (w : Point n Y) := (w.1 i).re

lemma side_mem : ∀ᶠ w in L.sideFilter bg J i, w.2 ∈ J := by
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact (((hi.band.higher (Fin.zero_le _)).mem.filter_mono (T.flank_le _ _))).mono fun _ hx => hi.subset hx

lemma side_mono {K : Set Y} (h : K ⊆ J) : L.sideFilter bg K i ≤ L.sideFilter bg J i := by
  rintro s ⟨d,hs⟩
  refine ⟨d,?_⟩
  filter_upwards [hs] with A hs β m _ B U p T ord W hi
  exact hs T (hi.mono h)

lemma side_large {j : Fin (n+1)} (hj : j ≤ i) : Tendsto (height j) (L.sideFilter bg J i) atTop := by
  intro s hs
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact ((T.re_large _ _).mono_left ((T.flank_le _ _).trans (T.zone_le hj 0))).eventually hs

theorem side_separated {j k : Fin (n+1)} (hj : j < k) (hk : k ≤ i) :
    height j =o[L.sideFilter bg J i] height k := by
  apply IsLittleO.of_bound
  intro c hc
  refine ⟨0,?_⟩
  filter_upwards [eventually_ge_atTop (1/c)] with A hA β m _ B U p T ord K hi
  have ht := (T.flank_le i 0).trans (T.zone_le hk 0)
  have hn : ∀ᶠ x in T.points 0 (T.zone k), ∀ u ∈ Finset.Iio k, 0 ≤ T.re u x :=
    (eventually_all_finset _).mpr fun u hu => ((T.re_large u 0).eventually_ge_atTop 0).filter_mono
      (T.zone_le (Finset.mem_Iio.mp hu).le 0)
  have ha : 0 < A := (one_div_pos.mpr hc).trans_le hA
  have hb : 1/A ≤ c := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hA)
  filter_upwards [hn.filter_mono ht,(T.buffer k 0).filter_mono ht,((T.re_large k 0).eventually_ge_atTop 0).filter_mono ht]
    with x hn hbuf hpos
  change ‖T.re j x‖ ≤ c * ‖T.re k x‖
  rw [Real.norm_of_nonneg (hn _ (Finset.mem_Iio.mpr hj)),Real.norm_of_nonneg hpos]
  refine (Finset.single_le_sum hn (Finset.mem_Iio.mpr hj)).trans (?_ : _ ≤ c * T.re k x)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hpos)
  rw [one_div_mul_eq_div,le_div_iff₀ ha,mul_comm]
  exact hbuf

end Hilbert16.Flags.Layout


