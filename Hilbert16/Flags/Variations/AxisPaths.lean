module

public import Hilbert16.Flags.Variations.AxisSide
public import Hilbert16.Flags.ZoneOpen

@[expose] public section

/-! A smooth draft suffices for the openness of the top
layer along the real seam. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed


theorem Draft.axis_paths [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg) :
    ∀ᶠ x in Ω,∀ i,ContDiffAt ℝ 3 (L.path (D.a x.1) ((b) x.1) i) x.2.re ∧
      ContinuousAt (L.rate (D.a x.1) ((b) x.1) i) x.2.re := by
  have hq := h.jets.value.comp late.axis
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [late.axis.eventually h.jets.smooth,ArcCenters.near_background hc.analytic hq,
    (D.far.comp late.far).eventually (L.holomorphic_strip B 0 0 (Fin.last n)),late.low] with x ht hg hf hl
  intro i
  have hj : AnalyticAt ℂ (L.jointPath (D.a x.1) bg i) ((x.2.re:ℂ),D.seed x.1 x.2.re) := by
    refine L.jointPath_analytic («b» := fun _ _ => 0) (fun j _ => hg j) (fun j _ _ => ?_)
    simpa only [point_zero,Function.comp_apply] using (hf _ h₀ _ hl 0 (by simp)).2.2 j (Fin.le_last _)
  have hw : ContDiffAt ℝ 3 (L.path (D.a x.1) ((b) x.1) i) x.2.re := by
    change ContDiffAt ℝ 3 (L.path _ (fun j => bg j ∘ D.seed x.1) i) _
    rw [joint_path_comp]
    have hp : ContDiffAt ℝ 3 (fun z => (z,D.seed x.1 z)) x.2.re := contDiffAt_id.prodMk ht
    exact ContDiffAt.comp (f := fun z => (z,D.seed x.1 z)) _ hj.restrictScalars.contDiffAt hp
  have hv : ContDiffAt ℝ 3 (L.realPath (D.a x.1) ((b) x.1) i) x.2.re :=
    reCLM.contDiff.contDiffAt.comp _ (hw.comp _ ofRealCLM.contDiff.contDiffAt)
  exact ⟨hw,(hv.derivWithin (m := 1) (by norm_num)).continuousAt⟩

theorem Draft.near_top [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) {U : β × ℂ → Prop}
    (hu : ∀ᶠ x in D.active bg (B+1) (Fin.last n) A p δ,U x) :
    ∀ᶠ x in Ω,∀ᶠ t in 𝓝 (x.2.re:ℂ),U (x.1,t) := by
  let i := Fin.last n
  have ht := late.near_axis (lt_add_one B) (eventually_inf_principal.mp hu)
  filter_upwards [ht,h.axis_side hc hA hp i,h.axis_paths hc,late.low] with x hu hs hf hl
  have he : (x.2.re:ℂ) ∈ L.strictZone (D.a x.1) ((b) x.1) A B p i := by
    have hh : |(L.path (D.a x.1) ((b) x.1) i x.2.re).im| < Real.pi/2 := by rw [hs.2.1,abs_zero];positivity
    have hv : |(x.2.re:ℂ).im| * L.rate (D.a x.1) ((b) x.1) i x.2.re < 2 := by simp
    exact ⟨⟨⟨hl,hv.le,hh.le⟩,hs.2.2.le⟩,hh,hs.2.2,hv⟩
  filter_upwards [hu,neighbor_zone he (hf i).2 (fun j _ => (hf j).1.continuousAt) hs.1] with t hu hw
  exact hu ⟨hw,fun j hj => ((Fin.le_last j).not_gt hj).elim⟩

end Hilbert16.Flags.Layout.Deck
