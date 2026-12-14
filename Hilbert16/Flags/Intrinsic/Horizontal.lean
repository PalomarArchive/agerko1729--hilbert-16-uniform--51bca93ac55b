module

public import Hilbert16.Flags.Intrinsic.Seam
public import Hilbert16.Flags.SpanGrowth

@[expose] public section

/-! A divergent horizontal derivative contradicts the continuation
of the bounded field along short segments in the free variables. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α E : Type} {B : Box} {D : System α} {G : StateGraph D B} {R : B.GermRing}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : B.Scalar} (v : B.X)

lemma analytic_horizontal (q : B.X × B.Y) (t : ℝ) : AnalyticAt ℝ (horizontal v q) t :=
  (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod analyticAt_const

lemma TraceOnBlur.shift {g : B.X × B.Y → E} (P : TraceOnBlur (B:=B) g) :
    ∀ᶠ y in 𝓝 B.b,(∀ᶠ z in alongFree B y,AnalyticAt ℝ (P.value ∘ horizontal v z.1) z.2) ∧
      ∃ c,Tendsto (P.value ∘ uncurry (horizontal v)) (alongFree B y) (𝓝 c) := by
  filter_upwards [B.blur_near P.analytic,P.limit] with y ha hb
  have h := horizontal_blur v y
  obtain ⟨c,hc⟩ := hb
  exact ⟨(h.eventually ha).mono (fun z hz => hz.comp_of_eq (analytic_horizontal v z.1 z.2) rfl),c,hc.comp h⟩

lemma Reports.state_trace (h : G.Reports R) (hs : ∀ p : D.box.Y →L[ℝ] ℝ,p ∘ G.state ∈ R.full) :
    Nonempty (TraceOnBlur (B:=B) G.state) := by
  let p (i : D.f.ordinary) : D.box.Y →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let T (i) := (h.trace (hs (p i)) (((p i).continuous.tendsto _).comp G.target)).some
  refine ⟨⟨fun x i => (T i).value x,?_,?_,?_⟩⟩
  · exact (eventually_all.mpr fun i => (T i).reads).mono (fun _ he => funext he)
  · exact (eventually_all.mpr fun i => (T i).analytic).mono (fun _ he => AnalyticAt.pi he)
  filter_upwards [eventually_all.mpr fun i => (T i).limit] with y h
  choose c hc using h
  exact ⟨c,tendsto_pi_nhds.mpr hc⟩

variable (T : TraceOnBlur (B:=B) G.state)

def TraceOnBlur.lifted (w : (B.X × B.Y) × ℝ) := (G.free (w.1.1 + w.2 • v),T.value (horizontal v w.1 w.2))

lemma TraceOnBlur.lifted_last (w) :
    D.W.Z (Fin.last D.n) (T.lifted v w) = D.W.Z (Fin.last D.n) (G.span v w) := by
  change D.node (Fin.last D.n).rev _ = D.node (Fin.last D.n).rev _
  rw [Fin.rev_last,D.free_node D.M.zero_free]
  rfl

lemma TraceOnBlur.growth {a : Exponent (D.n+1)} (ha : a < 0) {y : B.Y} {c : D.box.Y}
    (hc : Tendsto (T.value ∘ uncurry (horizontal v)) (alongFree B y) (𝓝 c))
    {s : (B.X × B.Y) × ℝ → ℝ} {k : ℝ} (hs : Tendsto s (alongFree B y) (𝓝 k)) (hk : k ≠ 0) :
    ∀ᶠ w in alongFree B y,G.W.Z (Fin.last D.n) w.1 ≤ |D.W.monomial a (T.lifted v w)*s w| := by
  have hv : Tendsto (T.lifted v) (alongFree B y) (D.box.drift ×ˢ 𝓝 c) := (G.span_drift v y).prodMk hc
  have ht := ((D.thickScales.outgrows_last ha c).comp hv).atTop_mul_pos (abs_pos.mpr hk) hs.abs
  filter_upwards [G.span_last_large v y,ht.eventually_ge_atTop 2] with w hw ht
  rw [abs_mul,abs_of_pos (D.W.pos _ _)]
  refine hw.2.trans ?_
  change 2 ≤ D.W.monomial a (T.lifted v w) / D.W.Z (Fin.last D.n) (T.lifted v w) * |s w| at ht
  rwa [T.lifted_last v,div_mul_eq_mul_div,le_div_iff₀ hw.1] at ht

lemma Reports.directional_order (h : G.Reports R) (T : TraceOnBlur (B:=B) G.state)
    (hf : f ∈ R.full) (hb : B.BoundedValues f) (S : G.Seam (Scales.diff f (v,0))) : 0 ≤ S.index := by
  by_contra! hn
  obtain ⟨_,_,ht⟩ := (h.asymptotic hf).bounded hb
  obtain ⟨P⟩ := h.trace hf ht.self_of_nhds
  let U := fun q => P.value ∘ horizontal v q
  let H := fun q t => D.W.monomial S.index (T.lifted v (q,t)) * S.value (horizontal v q t)
  have he : ∀ᶠ q in B.ranges,deriv (U q) =ᶠ[𝓝 0] H q := by
    filter_upwards [eventually_bind.mp S.reads,eventually_bind.mp P.reads,eventually_bind.mp T.reads,
      eventually_bind.mp (Box.GermRing.analytic hf)] with q hs hp hr ha
    have hu := horizontal_zero v q
    have hU : U q =ᶠ[𝓝 (0:ℝ)] f ∘ horizontal v q := hu.eventually hp
    filter_upwards [hU.deriv,hu.eventually hs,hu.eventually hr,hu.eventually ha] with t he hs hr ha
    rw [he,(ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (deriv_horizontal v q t)).deriv]
    have hd : T.lifted v (q,t) = G.push (horizontal v q t) := Prod.ext rfl hr
    change _ = D.W.monomial S.index (T.lifted v (q,t)) * S.value (horizontal v q t)
    rw [hd,hs,Scales.normalize,Pi.div_apply,G.mono,comp_apply,mul_div_cancel₀ _ (D.W.pos _ _).ne']
    rfl
  apply S.nonzero
  filter_upwards [P.shift v,T.shift v,B.blur_near S.analytic,S.limit,Box.ordinary_near he] with y hP hT hS hL he
  have : (B.free ×ˢ 𝓝 y).NeBot := (B.hx.prodMk (tendsto_const_nhds (x:=y))).neBot
  by_contra hk
  have hL := hL.comp (horizontal_blur v y)
  obtain ⟨c,hc⟩ := hT.2
  obtain ⟨a,ha⟩ := hP.2
  have hh : ∀ᶠ w in alongFree B y,AnalyticAt ℝ (H w.1) w.2 := by
    filter_upwards [hT.1,(horizontal_blur v y).eventually hS] with w ht hs
    have he := analytic_horizontal v w.1 w.2
    have hd : AnalyticAt ℝ (fun t => T.lifted v (w.1,t)) w.2 :=
      ((G.free.analyticAt _).comp (analyticAt_fst.comp he)).prod ht
    exact ((D.W.analytic_monomial (fun i => (D.spec i.rev).1 _) _).comp hd).mul (hs.comp_of_eq he rfl)
  exact slope_contradiction (f:=U) (g:=H) hP.1 hh he ha (G.W.grows y _) (T.growth v hn hc hL hk)

end Hilbert16.Insertion.StateGraph
