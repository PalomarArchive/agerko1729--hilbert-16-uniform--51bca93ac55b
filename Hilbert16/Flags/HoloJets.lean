module

public import Hilbert16.Flags.SliceBounds
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
# Jets for holomorphic tests

Cauchy's estimate on fixed small discs supplies the test bounds.
The derivative along a line agrees with the complex derivative
multiplied by the appropriate power of the direction.
-/

open Filter Asymptotics Function Set Complex Metric
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

theorem iteratedDeriv_line {f : ℂ → ℂ} {s : ℝ → ℂ} {e : ℂ} {v : ℝ}
    (hs : ∀ t, HasDerivAt s e t) (hf : AnalyticAt ℂ f (s v)) (k : ℕ) :
    iteratedDeriv k (f ∘ s) v = e^k * iteratedDeriv k f (s v) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have he : deriv (f ∘ s) =ᶠ[𝓝 v] (fun t => e * (deriv f ∘ s) t) := by
      filter_upwards [(hs v).continuousAt.eventually hf.eventually_analyticAt] with t ht
      exact (ht.differentiableAt.hasDerivAt.scomp _ (hs t)).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he.iteratedDeriv_eq,
      iteratedDeriv_const_mul_field,ih hf.deriv,pow_succ',mul_assoc]

theorem iteratedDeriv_re {f : ℝ → ℂ} {v : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f v) :
    iteratedDeriv k (fun t => (f t).re) v = (iteratedDeriv k f v).re := by
  change iteratedDeriv k (reCLM ∘ f) v = _
  rw [iteratedDeriv_eq_iteratedFDeriv,reCLM.iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem disc_in_window {B : ℝ} {z : ℂ} (hu : -B ≤ z.re) (hv : |z.im| ≤ 1/2) :
    closedBall z (1/4) ⊆ window B := by
  intro s hs
  rw [mem_closedBall,dist_eq_norm] at hs
  have hre := (abs_re_le_norm _).trans hs
  have him := (abs_im_le_norm _).trans hs
  simp only [sub_re,sub_im,abs_le] at hre him hv
  exact ⟨by linarith, abs_lt.mpr ⟨by linarith,by linarith⟩⟩

namespace Layout

variable {α β γ : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i j : Fin (n+1)}
  {B M : ℝ} {b : Fin (n+1) → ℂ → ℂ}

theorem Holo.cauchy (h : L.Holo B M b) (hi : L.dep i) {z : ℂ}
    (hu : -B ≤ z.re) (hv : |z.im| ≤ 1/2) (k : ℕ) :
    ‖iteratedDeriv k (b i) z‖ ≤ k.factorial * M / (1/4:ℝ)^k := by
  have hh := disc_in_window hu hv
  have hf : DifferentiableOn ℂ (b i) (window B) :=
    fun s hs => (h.analytic s hs i hi).differentiableAt.differentiableWithinAt
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
    (hf.diffContOnCl_ball hh) (fun s hs => h.bounded s (hh (sphere_subset_closedBall hs)) i hi)

namespace Ray

def horizontal (R : L.Ray g) : R.Slice 0 g where
  samplePt a := (a,0)
  far := slab_graph (by simp)
  time := R.height
  direction := 1

def vertical (R : L.Ray g) (w : β → ℝ) : R.Slice w (slab g w) where
  samplePt := id
  far := tendsto_id
  time := Prod.snd
  direction := I

theorem horizontal_line (R : L.Ray g) (a : β) (v : ℝ) : R.horizontal.line a v = v := by
  simp [Slice.line,Slice.atPt,Slice.idx,horizontal]

theorem vertical_line (R : L.Ray g) (p : β × ℝ) (v : ℝ) :
    (R.vertical w).line p v = point (R.height p.1) v := by
  simp only [Slice.line,Slice.atPt,Slice.idx,vertical,id_eq,point]
  ring

namespace Slice

variable (S : R.Slice w q)

theorem line_deriv (a : γ) (v : ℝ) : HasDerivAt (S.line a) S.direction v := by
  have hh := (((ofRealCLM.hasFDerivAt (x := v)).hasDerivAt.sub_const
    (S.time a : ℂ)).const_mul S.direction).const_add (S.atPt a)
  simp only [ofRealCLM_apply,ofReal_one,mul_one] at hh
  exact hh

theorem line_analytic (a : γ) (v : ℝ) : AnalyticAt ℝ (S.line a) v :=
  analyticAt_const.add (analyticAt_const.mul ((ofRealCLM.analyticAt _).sub analyticAt_const))

theorem holo_at {B : β → ℝ} (hh : ∀ᶠ a in g, L.Holo (B a) M (R.test a) ∧ -B a ≤ R.height a)
    (hw : Tendsto w g (𝓝 0)) (hi : L.dep i) (m : ℕ) : Jet m q S.time (S.test i) 1 1 := by
  have hu : ∀ᶠ a in q, L.Holo (B (S.idx a)) M (R.test (S.idx a)) ∧
      -B (S.idx a) ≤ (S.atPt a).re ∧ |(S.atPt a).im| ≤ 1/2 := by
    filter_upwards [S.tends.eventually hh,S.far.eventually slab_width,
      S.tends.eventually (hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))]
      with a ha hv hw
    simp only [atPt,point_re,point_im]
    exact ⟨ha.1,ha.2,hv.trans hw.le⟩
  have he : ∀ᶠ a in q, AnalyticAt ℂ (R.test (S.idx a) i) (S.line a (S.time a)) := by
    filter_upwards [hu] with a ha
    rw [line_time]
    exact ha.1.analytic _ ((disc_in_window ha.2.1 ha.2.2) (mem_closedBall_self (by norm_num))) i hi
  refine ⟨he.mono (fun a ha => ((ha.restrictScalars (𝕜 := ℝ)).comp
    (S.line_analytic a _)).contDiffAt),fun k _ => ?_⟩
  refine IsBigO.of_bound (‖S.direction^k‖ * (k.factorial*M / (1/4:ℝ)^k)) ?_
  filter_upwards [he,hu] with a he hu
  change ‖iteratedDeriv k (R.test (S.idx a) i ∘ S.line a) (S.time a)‖ ≤ _
  simp only [iteratedDeriv_line (S.line_deriv a) he,line_time,norm_mul,cost,
    Pi.one_apply,one_pow,mul_one,norm_one]
  exact mul_le_mul_of_nonneg_left (hu.1.cauchy hi hu.2.1 hu.2.2 k) (norm_nonneg _)

theorem holo_test (hh : ∀ᶠ a in g, L.Holo B M (R.test a) ∧ -B ≤ R.height a)
    (hw : Tendsto w g (𝓝 0)) (hi : L.dep i) (m : ℕ) : Jet m q S.time (S.test i) 1 1 :=
  S.holo_at (B := fun _ => B) hh hw hi m

end Slice
end Ray

variable (L)

theorem forward_bounds [l.NeBot] {w : L.Packet B M → ℝ}
    (S : (L.forward B M).Slice w q) (m : ℕ) (hw : Width (L.packets B M) w ((L.forward B M).D i)) :
    S.Bounds m i := by
  have h := L.forward_smooth B M
  refine S.bounds h i hw (L.forward_controlled hw) (fun j _ hj => ?_)
  exact S.holo_test (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
    (hw.zero (h.D_grows i)) hj m

end Layout
end Hilbert16.Flags
