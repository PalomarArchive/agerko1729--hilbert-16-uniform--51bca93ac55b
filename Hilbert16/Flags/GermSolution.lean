module

public import Hilbert16.Flags.GermValue

@[expose] public section

/-! Transfer germs on a simple implicit graph and in a full neighborhood of it. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : E)

def below (x : Point n (Y × E)) : Point n Y := (x.1,x.2.1)
def insertArg (v : Point n Y → E) (x : Point n Y) : Point n (Y × E) := append (x,v x)
def graphArg (v : Y → E) (x : Y) := (x,v x)

lemma ambient_below [CompleteSpace Y] :
    Tendsto below (L.ambient (liftBG bg E) (y,b)) (L.ambient bg y) :=
  L.ambient_map bg (x := (y,b)) analyticAt_fst

lemma ambient_arg : Tendsto (fun x => x.2.2) (L.ambient (liftBG bg E) (y,b)) (𝓝 b) :=
  continuous_snd.continuousAt.tendsto.comp (L.ambient_snd (liftBG bg E) (y,b))

lemma ambient_insert [LocallyCompactSpace E] {v : Point n Y → E}
    (hv : Tendsto v (L.ambient bg y) (𝓝 b)) :
    Tendsto (insertArg v) (L.ambient bg y) (L.ambient (liftBG bg E) (y,b)) :=
  (L.ambient_append bg y b).comp (tendsto_id.prodMk hv)

variable [NormedSpace ℝ Y] [NormedSpace ℝ E]
structure Solution (F : Point n (Y × E) → E) (g : Y × E → E) where
  value : Point n Y → E
  center : Y → E
  limit : Tendsto value (L.ambient bg y) (𝓝 b)
  base : center y = b
  analytic : AnalyticAt ℂ center y
  unique : ∀ᶠ x in L.ambient (liftBG bg E) (y,b), F x = 0 ↔ value (below x) = x.2.2
  central : ∀ᶠ x in 𝓝 (y,b), g x = 0 ↔ center x.1 = x.2
  eval : ∀ {H h}, L.GermValue (liftBG bg E) (y,b) H h →
    L.GermValue bg y (H ∘ insertArg value) (h ∘ graphArg center)

variable {L bg y b} {F : Point n (Y × E) → E} {g : Y × E → E}

namespace Solution
variable (s : L.Solution bg y b F g)

lemma lift [LocallyCompactSpace E] :
    Tendsto (insertArg s.value) (L.ambient bg y) (L.ambient (liftBG bg E) (y,b)) :=
  L.ambient_insert bg y b s.limit

lemma liftCenter : Tendsto (graphArg s.center) (𝓝 y) (𝓝 (y,b)) := by
  have ha := s.analytic.continuousAt.tendsto
  rw [s.base] at ha
  exact tendsto_id.prodMk_nhds ha

lemma solves [LocallyCompactSpace E] : ∀ᶠ x in L.ambient bg y, F (insertArg s.value x) = 0 :=
  (s.lift.eventually s.unique).mono fun _ h => h.mpr rfl

lemma solves_center : ∀ᶠ x in 𝓝 y, g (graphArg s.center x) = 0 :=
  (s.liftCenter.eventually s.central).mono fun _ h => h.mpr rfl

lemma evalMap [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Point n (Y × E) → Z} {h : Y × E → Z}
    (hu : L.GermMap (liftBG bg E) (y,b) H h) :
    L.GermMap bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center) := fun p => s.eval (hu p)

lemma presented [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] : L.GermMap bg y s.value s.center :=
  fun p => s.eval (GermValue.ordinary ((p.analyticAt _).comp analyticAt_snd))

end Solution

variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ} {b : ℂ}

theorem GermValue.solve (h : L.GermValue (liftBG bg ℂ) (y,b) F g)
    (hz : g (y,b) = 0) (hd : deriv (fun z => g (y,z)) b ≠ 0) :
    Nonempty (L.Solution bg y b F g) := by
  obtain ⟨D,hD,hf,hg⟩ := h
  have he : baseFiber D y =ᶠ[𝓝 b] (fun z => g (y,z)) :=
    hg.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [← he.deriv_eq] at hd
  obtain ⟨v⟩ := hD.implicit_branch (hg.self_of_nhds.trans hz) hd
  refine ⟨⟨v.value,v.center,v.limit,v.base,v.analytic,?_,?_,?_⟩⟩
  · have hh := ((L.ambient_below bg y b).prodMk (L.ambient_arg bg y b)).eventually v.uniqueness
    filter_upwards [hf,hh] with x hf hh
    rw [← hf]; exact hh
  · filter_upwards [hg,continuous_fst.continuousAt.tendsto.eventually v.central,
      continuous_snd.continuousAt.tendsto.eventually (ball_mem_nhds b v.pos)] with x hg hv ht
    rw [← hg]
    change baseFiber D x.1 x.2 = 0 ↔ v.center x.1 = x.2
    exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun he => by rw [← he]; exact hv.zero⟩
  intro H u hu
  obtain ⟨E,hE,hh,hc⟩ := hu
  obtain ⟨G,hG,hr,ht⟩ := v.evaluate hD hE
  have hb := v.analytic.continuousAt.tendsto
  rw [v.base] at hb
  exact ⟨G,hG,hr.trans (hh.comp_tendsto (L.ambient_insert bg y b v.limit)),
    ht.trans (hc.comp_tendsto (tendsto_id.prodMk_nhds hb))⟩

end Hilbert16.Flags.Layout


