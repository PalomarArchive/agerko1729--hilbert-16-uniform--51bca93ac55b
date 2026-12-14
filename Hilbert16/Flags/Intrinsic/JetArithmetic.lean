module

public import Hilbert16.Flags.Intrinsic.Jetted

@[expose] public section

/-! Analytic composition of bounded signed inputs retains their
ambient jet estimates after deleting the formally zero terms. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {f : B.Scalar}

section
variable (p : G.Probe (incline B.Y) bg Prod.snd)
include p

theorem Probe.jet_trim (hf : f ∈ (G.jetPresented bg).ring) (hb : B.BoundedValues f) :
    ∃ U, D.M.LocalJetResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f := by
  obtain ⟨U,J,hj,⟨hu,k,M,hf⟩,he⟩ := hf
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := Metric.ball_mem_nhds (incline B.Y B.b) hr
  have ht := hu.restrict hj
  have hv := p.negative_development hk (convex_ball _ _).isPreconnected ht he hb
  classical
  let a := incline B.Y B.b
  let K := Metric.ball a r
  let g := fun y : ComplexSpace B.Y => if y ∈ K then y else a
  have hK (y) (hy : y ∈ K) : g y = y := ite_eq_left hy
  have hg (y) : g y ∈ K := by
    by_cases hy : y ∈ K
    · rwa [hK y hy]
    rw [show g y = a from ite_eq_right hy]; exact Metric.mem_ball_self hr
  have ha : AnalyticOnNhd ℂ g K := fun y hy =>
    analyticAt_id.congr ((Metric.isOpen_ball.eventually_mem hy).mono fun x hx => (hK x hx).symm)
  have hu := (ht.trim hv).mapOrd ha (fun x _ => hg x)
  have hu' : D.M.Development bg K (U.trim.mapOrd g) :=
    hu.change (fun x hx i _ => congrArg (bg i) (hK x hx))
  have hu'' : D.M.FreezingSinceTree k M bg K (U.trim.mapOrd g) le_rfl :=
    ((hf.restrict hj).trim.mapOrd ha (fun x _ => hg x)).change fun y hy =>
      (Metric.isOpen_ball.eventually_mem hy).mono fun x hx i _ => congrArg (bg i) (hK x hx)
  refine ⟨U.trim.mapOrd g,⟨_,hk,hu',hv.trim_clean hg,k,M,hu''⟩,?_⟩
  rw [Tree.mapOrd_root,Tree.trim_root]
  have hp := ((incline B.Y).continuous.continuousAt.tendsto.comp p.limit.self_of_nhds).eventually hk
  filter_upwards [hp,he] with w hw he
  have hh : Prod.map id g (G.pointAt (incline B.Y) Prod.snd w) = G.pointAt (incline B.Y) Prod.snd w :=
    Prod.ext rfl (hK _ hw)
  exact (congrArg U.root hh).trans he

end

variable (h : G.Probe (incline B.Y) bg Prod.snd)
include h

lemma Probe.jet_finite {c : ℝ} (hf : f ∈ (G.jetPresented bg).ring) (ht : Tendsto f B.nearby (𝓝 c)) :
    ∃ U, D.M.LocalJetResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f ∧ U.centerValue (incline B.Y B.b) = c := by
  obtain ⟨U,hu,he⟩ := h.jet_trim hf (Box.bounded_of_limit (ht.mono_left B.ranges_le_nearby))
  have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
  exact ⟨U,hu,he,tendsto_nhds_unique ((hu.core.at_base.2.2.comp h.interior).congr' he)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)⟩

theorem Probe.jet_operates : (G.jetPresented bg).Operates := by
  classical
  intro I _ F b s hf ht hs
  choose U hu he hc using fun i => h.jet_finite (hf i) (tendsto_pi_nhds.mp ht i)
  obtain ⟨V,hv,he'⟩ := Complexify.exists_local hs
  have hm : Tree.tipFeed U (incline B.Y B.b) = Complexify.lift b := by
    rw [Tree.center_feed]
    exact funext hc
  have hd := LocalJetResolved.operation hu (hm.symm ▸ hv)
  refine ⟨_,_,hd.choose_spec.1,hd.choose_spec.2.jetted,?_⟩
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually he'] with w hw hh
  exact (congrArg V (funext hw)).trans hh

lemma Probe.jet_ordinary {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) :
    g ∘ Prod.snd ∈ (G.jetPresented bg).ring := by
  obtain ⟨V,hv,he⟩ := extend_local hg
  have hh := G.jetPresented_atom bg 0 (F:=Complex.ofReal ∘ g ∘ Prod.snd) hv (h.limit.self_of_nhds.eventually he)
  simpa [jetPresented,Scales.one,Pi.mul_def] using hh

theorem Probe.jet_composition [Fintype I] {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ (G.jetPresented bg).ring := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply h.jet_operates (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := h.jet_ordinary (p₁.analyticAt _)
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ (G.jetPresented bg).ring :=
    h.jet_operates (fun i => G.jetPresented_monomial _ (s i)) (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine (G.jetPresented bg).germ ((G.jetPresented bg).ring.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp

theorem Probe.jet_regular (hf : G.W.Regular f) : f ∈ (G.jetPresented bg).ring := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine (G.jetPresented bg).germ ?_ he
  rw [Scales.generated_eq_sum]
  exact (G.jetPresented bg).ring.sum_mem (fun i _ => (G.jetPresented bg).ring.mul_mem
    (G.jetPresented_monomial _ _) (h.jet_composition A.pos (ht i)))

omit h in
theorem InitialValue.jetted {F} (hF : G.InitialValue bg F) (hg : G.Linked bg) : G.JetPresented bg F := by
  induction hF with
  | input h =>
    obtain ⟨U,⟨J,hj,hu⟩,he,_⟩ := h.germ
    exact ⟨U,J,hj,hu.jetted,hg.probe.interior.eventually he⟩
  | constant c => exact G.jetPresented_const bg c
  | ordinary hf => exact hg.probe.jet_regular hf
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | congr _ he ih => exact ih.congr he

end Hilbert16.Insertion.StateGraph
