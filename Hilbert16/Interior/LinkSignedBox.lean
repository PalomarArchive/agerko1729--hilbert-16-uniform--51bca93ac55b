module

public import Hilbert16.Interior.LinkDamping

@[expose] public section

/-! # A fixed signed collar and state bound for unweighted damping -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} (B : Damped Q n) {K : Set Q} {ρ r δ : ℝ}

def collar (K : Set Q) (δ : ℝ) : Set (Point Q n) :=
  {x | x.1.1 ∈ K ∧ ‖x.1.2.1‖ ≤ δ ∧ -δ ≤ x.1.2.2.1 ∧ -δ ≤ x.1.2.2.2 ∧ |x.2| ≤ δ}

theorem thin (E : Profile n) (hd : 0 < δ) : ∃ d > (0:ℝ), d ≤ δ ∧
    ∀ a : Amplitudes n, ‖a‖ ≤ d → ∀ L : ℝ, |L| ≤ d → ‖adjust E true a L‖ ≤ δ := by
  let f := fun w : Amplitudes n × ℝ => adjust E true w.1 w.2
  have ha : Continuous f := continuous_pi (fun i =>
    ((continuous_apply i).comp continuous_fst).mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg))
  have he : f (0,0) = 0 := by ext; simp [f,adjust]
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (ha.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖f (0,0)‖ < δ by simpa [he]))
  refine ⟨min (r/2) δ,lt_min (half_pos hr) hd,min_le_right _ _,fun a ha L hL => ?_⟩
  have hu : dist (a,L) (0,0) < r := by
    rw [Prod.dist_eq,dist_zero_right,dist_zero_right,Real.norm_eq_abs]
    exact (max_le ha hL).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  exact (h hu).le

theorem reach (hd : 0 < δ) :
    ∃ d > (0:ℝ), d ≤ δ ∧ ∀ x ∈ collar (n := n) K d, ∃ e b, (param B e b x.1,x.2) ∈ Model.corner K δ := by
  obtain ⟨d,hp,hle,he⟩ := thin B.layers hd
  refine ⟨d,hp,hle,fun x ⟨hx,ha,hL,hW,hz⟩ => ?_⟩
  obtain ⟨e,he',h₀,h₃⟩ : ∃ e : Bool, ‖adjust B.layers e x.1.2.1 x.1.2.2.1‖ ≤ δ ∧
      0 ≤ (if e then -x.1.2.2.1 else x.1.2.2.1) ∧ |if e then (-1:ℝ) else 1| ≤ 2 := by
    rcases le_total 0 x.1.2.2.1 with hh|hh
    · exact ⟨false,ha.trans hle,hh,by norm_num⟩
    exact ⟨true,he _ ha _ (abs_le.mpr ⟨hL,hh.trans hp.le⟩),neg_nonneg.mpr hh,by norm_num⟩
  obtain ⟨b,h₄,h₁⟩ : ∃ b : Bool, 0 ≤ (if b then 0 else x.1.2.2.2) ∧ |if b then -x.1.2.2.2 else 0| ≤ δ := by
    rcases le_total 0 x.1.2.2.2 with hh|hh
    · exact ⟨false,hh,by simpa using hd.le⟩
    refine ⟨true,le_rfl,?_⟩
    simpa only [↓reduceIte,abs_neg] using (abs_le.mpr ⟨hW,hh.trans hp.le⟩).trans hle
  exact ⟨e,b,hx,he',h₀,h₄,h₃,h₁,show |(0:ℝ)| ≤ δ by simpa using hd.le,hz.trans hle⟩

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

def Safe (K : Set Q) (d r : ℝ) :=
  ∀ x ∈ collar K d, x ∈ valid B.F ∧ ∀ t ∈ Time, |solution B.F x t| ≤ r

theorem room (hb : B.weighted = false) (hK : IsCompact K) (hρ : 0 < ρ) (hr : 0 < r)
    (h : B.Regular K ρ r) : ∃ d > (0:ℝ), d ≤ ρ ∧ Safe B K d r := by
  choose s hs hsmall hh using fun e => (signed B e).box hK hρ hr (regular B e h)
  let c := min (s true) (s false)
  have he (e) : c ≤ s e := by cases e; exact min_le_right _ _; exact min_le_left _ _
  obtain ⟨d,hd,hle,hreach⟩ := reach (K := K) B (lt_min (hs true) (hs false))
  refine ⟨d,hd,hle.trans ((he true).trans (hsmall true)),fun x hx => ?_⟩
  obtain ⟨e,b,hb'⟩ := hreach _ hx
  obtain ⟨hv,ht,_⟩ := hh e _ (corner_mono K (he e) hb')
  have hm := signed_solves B hb e b (w := x) (solves hv)
  have he : x ∈ valid B.F := ⟨_,hm⟩
  refine ⟨he,fun t h => ?_⟩
  rw [(solves he).unique hm h]
  exact (ht _ h).le

end Hilbert16.Interior.Links.Relax

