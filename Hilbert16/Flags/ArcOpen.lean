module

public import Hilbert16.Flags.TargetOpen

@[expose] public section

/-! Openness of the angular region of a buffered predictor
follows from the real and complex implicit germs. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {P bg w F φ} {v : β → ℝ} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
local notation "H" => P.equation bg w F φ

include hg in
omit [l.NeBot] in
lemma near_background {q : β → ι → ℂ} (hq : Tendsto q m (𝓝 (lift y))) :
    ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (q x) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hh : L.dep i
  · exact (hq.eventually (hg i hh).eventually_analyticAt).mono fun _ h _ => h
  exact .of_forall fun _ hj => (hh hj).elim

include hv in
omit [l.NeBot] in
lemma Around.regular (hb : P.Around φ) :
    ∀ᶠ x in m,AnalyticAt ℂ (φ x) (P.atHeight v x) := by
  obtain ⟨r,hr,_,_,h⟩ := hb
  filter_upwards [h,hv.abs.eventually_le_const (by simpa using hr.1)] with x hx hv
  refine (hx _ ?_).1
  have he := DiscEstimate.vertical_norm (P.atHeight v x)
  simp only [atHeight,point_re,point_im] at he
  simpa only [Metric.mem_closedBall,dist_eq_norm,atHeight,he] using hv

section
variable (d : ℕ)
local notation "S" => P.provision bg w F φ d
local notation "X" => P.scene bg S v
include hg hs hp hi ha hb hv
theorem Data.regionsAt (hd : 0 < d) :
    (∃ Q : β → Gaussian.Request ι d,∃ C,Gaussian.Request.Receding Q y C m ∧ (X).TargetJets bg Q) ∧
    (∀ᶠ x in m,ContinuousAt (S x) (P.atHeight v x) ∧ ∀ i,ContinuousAt (L.rate (P.a x) ((X).background x) i) (P.u x)) := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  let R := Corrects.proxy hg hs hp ha h
  obtain ⟨C,hC⟩ := Corrects.entry hg hs hp ha h hb hv d
  have hr := R.recedes hg hs hp hv (R.predicts hC)
  refine ⟨⟨_,C,hr,Corrects.provision_jets hg hs hp ha h v d (by omega)⟩,?_⟩
  have hq := ((analytic_lift y).continuousAt.tendsto.comp (P.solved hg hs hp).near).congr'
    (R.value.mono fun _ h => h.symm)
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [Corrects.agrees hg hs hp ha h,Corrects.seam_identity hg hs hp ha h d,
    hb.regular hv,R.regular,near_background hg hq,P.far.eventually (L.holomorphic_strip B 0 0 (Fin.last n)),P.lower]
    with x he hh ht ha hg hf hl
  refine ⟨ht.continuousAt.add ((he.continuous_seed d (point_re _ _)).smul continuousAt_const),fun i => ?_⟩
  have hj : AnalyticAt ℂ (L.jointPath (P.a x) bg i) ((P.u x:ℂ),R.path x (P.u x:ℂ)) := by
    refine L.jointPath_analytic (b := fun _ _ => 0) (fun j _ => hg j) (fun j _ _ => ?_)
    simpa only [point_zero] using (hf _ h₀ _ hl 0 (by simp)).2.2 j (Fin.le_last _)
  have hv : AnalyticAt ℝ (L.realPath (P.a x) ((X).background x) i) (P.u x) := by
    have hd : AnalyticAt ℂ (fun z => L.jointPath (P.a x) bg i (z,R.path x z)) (P.u x:ℂ) :=
      hj.comp_of_eq (analyticAt_id.prod ha) rfl
    have hr := (reCLM.analyticAt _).comp ((hd.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt (P.u x)))
    refine hr.congr ?_
    filter_upwards [hh.1] with u he
    change _ = (L.path (P.a x) (fun j => bg j ∘ S x) i u).re
    rw [joint_path_comp]
    exact congrArg (fun a => (L.jointPath (P.a x) bg i (u,a)).re) he.symm
  exact hv.deriv.continuousAt

end

local notation "S" => P.provision bg w F φ 3
local notation "X" => P.scene bg S v
include hg hs hp hi ha hb hv
theorem Data.padded_open (hc : P.buffered bg w F φ v) : ∃ ε > 0,∀ᶠ x in m,
    L.Tight (P.a x) ((X).background x) (Fin.last n) (P.atHeight v x) ∧
    L.targetCore (P.a x) ((X).background x) (B+1) (Fin.last n) (1+ε) ∈ 𝓝 (P.atHeight v x) := by
  obtain ⟨ε,he,hc⟩ := hc
  obtain ⟨⟨Q,C,hr,hQ⟩,ht⟩ := ha.regionsAt hg hs hp hi hb hv 3 (by omega)
  obtain ⟨U⟩ := hQ.attains hr hg hs univ_mem
  have hu := U.tight (ε := 1+ε) (by linarith) hc
  refine ⟨ε/2,half_pos he,?_⟩
  filter_upwards [hc,ht,hu,near_background hg (hr.target_limit.congr' hQ.target)] with x hc ht hu hj
  have h₀ : (P.atHeight v x).re = P.u x := point_re _ _
  change L.Tight (P.a x) ((X).background x) (Fin.last n) (P.atHeight v x) at hu
  refine ⟨hu,hu.core (by linarith [hc.1.1]) (lt_of_lt_of_le (by linarith) hc.2) ?_ ?_⟩
  · rw [h₀];exact ht.2 _
  change ContinuousAt (L.path (P.a x) (fun j => bg j ∘ S x) _) _
  rw [joint_path_comp]
  exact (L.jointPath_analytic (fun j _ => hj j) hu.2.2).continuousAt.comp_of_eq (continuousAt_id.prodMk ht.1) rfl

end Hilbert16.Flags.Layout.ArcCenters






