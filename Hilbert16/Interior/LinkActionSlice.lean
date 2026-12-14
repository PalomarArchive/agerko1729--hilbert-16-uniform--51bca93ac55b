module

public import Hilbert16.Interior.LinkActionOrbit
public import Hilbert16.Interior.LinkStable
public import Hilbert16.Interior.LinkCut

@[expose] public section

/-! # Reading additive root trajectories one corrected-time slice at a time -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (E : Profile n) (up : Bool) (f : KernelArg Q n → ℝ) (p : Q)

def plane := Transfer.RealForm.scalar.prod Transfer.RealForm.scalar

abbrev space (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (n : ℕ) :=
  (coordinates Q).prod ((Transfer.RealForm.scalar.pi (Fin n)).prod plane)

def localG := perturb up f (scale E up (weights E up))
abbrev LawG := Stable.Equation (space Q n) (localG E up f) (p,0,0)

theorem neutral : Region 0 := ⟨le_rfl,by norm_num⟩

theorem lawG (hf : AnalyticAt ℝ f (p,0,0)) : Nonempty (LawG E up f p) := by
  refine Stable.equation _ _ _ (fun t ht => ?_)
  let x : Ordinary Q n × Plane := ((p,0,0),t,0)
  have hy : AnalyticAt ℝ (fun w : Ordinary Q n × Plane => w.1.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have ht' : AnalyticAt ℝ (fun w : Ordinary Q n × Plane => w.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hw := analytic_scale E up (weights E up) hy neutral (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)) ht' ht
  refine (analyticG up hy neutral ht' ht).mul (difference (analyticAt_fst.comp analyticAt_fst) hw
    (analyticAt_snd.comp analyticAt_snd) ?_ hf)
  simpa [x,scale_zero] using hf

def partG (u d : ℝ) (x : Point Q n) : Ordinary Q n :=
  (x.1.1,transmit E up (weights E up) x.1.2.1 (Y x) u d,cut (Y x) (base up u d) d)

omit [FiniteDimensional ℝ Q] in
theorem slicedG (x : Point Q n) {r u d t : ℝ} (h : GoodG E up f r x)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    HasDerivAt (fun t => pathG E up f x (u+d*t))
      (-(d*length x.1.2.2)*pathG E up f x (u+d*t) + localG E up f (partG E up u d x,t,pathG E up f x (u+d*t))) t := by
  have hy : Region (Y x) := h.path.strict.region
  have he := (h.path.normalized.2 _ (Relax.inside hu hv hd ht)).1
  refine (he.comp t (((hasDerivAt_id' t).const_mul d).const_add u)).congr_deriv ?_
  simp only [root,localG,perturb,partG,hy.restrictG up hu hd hv ht,
    restrict_profiles E up (weights E up) _ hy hu hd hv ht,target,pack]
  unfold Y
  ring

theorem size_cut {y : Plane} (hy : Region y) {u d ε : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (he : d*y.1 ≤ ε)
    (hs : |y.2| ≤ ε) : ‖cut y u d‖ ≤ ε := by
  obtain ⟨hp,hh,hv⟩ := hy.cut_size hu hd
  change max |(cut y u d).1| |(cut y u d).2| ≤ ε
  rw [abs_of_nonneg hp]
  exact max_le (hh.trans he) (hv.trans hs)

theorem sample {n : ℕ} (A : ℝ → Amplitudes n) (e : Fin n → Bool) {r u d : ℝ}
    (h : ∀ t ∈ Time, ‖A t‖ ≤ r) (hu : u ∈ Time) (hv : u+d ∈ Time) :
    ‖fun i => A (u+d*start (e i)) i‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h _ hu))).mpr fun i => ?_
  have ht : u+d*start (e i) ∈ Time := by cases e i <;> simp [start,hu,hv]
  exact (norm_le_pi_norm (A _) i).trans (h _ ht)

variable {p} (H : LawG E up f p)

theorem stageG {x : Point Q n} {u d r : ℝ} (h : GoodG E up f r x) (hr : r ≤ H.ε)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (hL : H.D.far < d*length x.1.2.2)
    (hp : dist x.1.1 p ≤ H.ε) (he : d*(Y x).1 ≤ H.ε) (hs : |(Y x).2| ≤ H.ε) :
    dist (partG E up u d x,pathG E up f x u) ((p,0,0),0) ≤ H.ε ∧
    H.D.endpt (↑(d*length x.1.2.2),((space Q n).prod Transfer.RealForm.scalar).toC
      (partG E up u d x,pathG E up f x u)) = pathG E up f x (u+d) := by
  have hy : dist (partG E up u d x) (p,0,0) ≤ H.ε := by
    simp only [partG,Prod.dist_eq,max_le_iff,dist_zero_right]
    exact ⟨hp,(sample _ E.endAt h.slow hu hv).trans hr,size_cut h.path.strict.region (base_pos up hu hv) hd he hs⟩
  refine ⟨by simpa only [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs] using
    And.intro hy ((h.path.bound _ hu).trans hr),?_⟩
  have hh := H.read hL hy (z := fun t => pathG E up f x (u+d*t)) (fun t ht =>
    ⟨(h.path.bound _ (Relax.inside hu hv hd ht)).trans hr,slicedG E up f x h hu hd hv ht⟩)
  simpa only [mul_zero,add_zero,mul_one] using hh

end Hilbert16.Interior.Links.Action
