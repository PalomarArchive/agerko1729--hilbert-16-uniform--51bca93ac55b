module

public import Hilbert16.Insertion.AxialGap
public import Hilbert16.Insertion.SimpleRoot

@[expose] public section

/-! A regular solve in the signed algebra can be certified from
derivative comparisons at the hits only. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

variable {K : GraphRules} {B : Vertex K} {F G : B.box.Scalar} {A : B.box.Axis}
  {p : ℕ → B.points} {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) {c : ℝ} (hc : 0 < c)
  (h : ∀ k, Implicit.Jets atTop u c p B.box.atHit k F G)
include hu hc h
theorem sample_difference (k : ℕ) (v : B.box.Y) :
    Tendsto (fun i => axial F k (0,v) (p i) - B.box.sampleJet G k v i) atTop (𝓝 0) := by
  simp only [sample_full]
  exact rate_zero (axial_gap (h k) hu _) hu hc

theorem sample_limit {k : ℕ} {v : B.box.Y} {b : ℝ}
    (ht : Tendsto (fun i => axial F k (0,v) (p i)) atTop (𝓝 b)) :
    Tendsto (B.box.sampleJet G k v) atTop (𝓝 b) := by
  simpa only [sub_sub_cancel,sub_zero] using ht.sub (sample_difference hu hc h k v)

theorem sample_bound (ht : ∀ k v, ∃ M : ℝ, ∀ᶠ i in atTop, ‖axial F k (0,v) (p i)‖ ≤ M) :
    B.box.JetBound G := by
  intro k v
  obtain ⟨M,ht⟩ := ht k v
  have hs := (sample_difference hu hc h k v).norm
  rw [norm_zero] at hs
  refine ⟨M+1,?_⟩
  filter_upwards [ht,hs.eventually (eventually_le_nhds zero_lt_one)] with i hi hh
  linarith [norm_sub_norm_le (B.box.sampleJet G k v i) (axial F k (0,v) (p i)),
    norm_sub_rev (B.box.sampleJet G k v i) (axial F k (0,v) (p i))]

omit hu hc h
theorem sample_simple (W : K.WidthRules) (hf : G ∈ K.algebra B.chart)
    (hb : B.box.JetBound G) (hz : ∀ᶠ i in atTop, G (B.box.atHit i) = 0)
    {d : ℝ} (hd : d ≠ 0) (ht : Tendsto (B.box.sampleJet G 1 A.dir) atTop (𝓝 d)) :
    ∃ (C : A.Simple G) (H : StateGraph B.system A.rest), K.good H ∧ K.Section B.graph H C ∧
      H.push =ᶠ[A.rest.nearby] B.graph.push ∘ ZeroGraph.embed C := by
  have hs := GraphRules.Signed.intro B.graph B.good hf
  have hv := hs.limit_of_jets hb (tendsto_const_nhds.congr' (hz.mono fun _ he => he.symm))
  obtain ⟨g,_,hg⟩ := hs.limits_of_jets hb
  have he : axial g 1 A.dir B.box.b = d := tendsto_nhds_unique (hg.sample _ _) ht
  have hh : Tendsto (vertical (A.field G) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 d) := by
    rw [← he,← A.read_coords B.box.b,Axis.dir,A.axial_vertical]
    exact A.vertical_limit hg 1
  have hc : Nonempty (A.Simple G) := by
    have hv' : Tendsto (vertical (A.field G) 0) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := by
      rw [vertical_zero]; exact hv.comp A.put_limit
    simpa only [Nat.sub_self,vertical_zero] using contact one_pos hd (A.analytic_field hg) hh hv'
  obtain ⟨C⟩ := hc
  obtain ⟨H,hH,_,_,he,hp⟩ := W.simple_graph B.good hf C hv hd hh
  exact ⟨C,H,hH,⟨ZeroGraph.root C hv hd hh,hp⟩,he⟩

end Hilbert16.Insertion
