module

public import Hilbert16.Flags.DevelopPull
public import Hilbert16.Flags.DevelopProbe

@[expose] public section

/-! Signed arithmetic on arbitrary pinned graphs, with a derivative-free
trimming criterion on the canonical complexification. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {f g : B.Scalar}

def Presented (f : B.Scalar) := ∃ (U : Tree D.n Y (D.n+1)) (J : Set Y), J ∈ 𝓝 (ξ B.b) ∧
  D.M.Development bg J U ∧
    ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w

lemma presented_atom (e : Exponent (D.n+1)) {a : Y → ℂ} (ha : AnalyticAt ℂ a (ξ B.b))
    (he : ∀ᶠ w in B.nearby, a (ξ (τ w)) = f w) : G.Presented ξ bg τ (G.W.monomial e * f) := by
  have hu : AnalyticOnNhd ℂ a {y | AnalyticAt ℂ a y} := fun _ h => h
  refine ⟨Tree.atom le_rfl e a,_,ha.eventually_analyticAt,Development.atom _ hu,?_⟩
  filter_upwards [he] with w he
  rw [Tree.atom_root,Tree.atomFn,point_character,Pi.mul_apply,Complex.ofReal_mul]
  exact congrArg (_ * ·) he

lemma presented_const (c : ℝ) : G.Presented ξ bg τ (fun _ => c) := by
  have hh := G.presented_atom ξ bg τ 0 (a := fun _ => (c:ℂ)) (f := fun _ => c) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  rwa [Scales.one,one_mul] at hh

lemma presented_monomial (e : Exponent (D.n+1)) : G.Presented ξ bg τ (G.W.monomial e) := by
  have hh := G.presented_atom ξ bg τ e (a := fun _ => 1) (f := 1) analyticAt_const (Eventually.of_forall fun _ => rfl)
  rwa [mul_one] at hh

variable {G ξ bg τ}
namespace Presented
variable (hf : G.Presented ξ bg τ f)
include hf

omit [IsScalarTower ℝ ℂ Y] in
lemma congr (he : f =ᶠ[B.nearby] g) : G.Presented ξ bg τ g := by
  obtain ⟨D,J,hj,hd,hf⟩ := hf
  exact ⟨D,J,hj,hd,(hf.and he).mono fun _ h => h.1.trans (congrArg Complex.ofReal h.2)⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma add (hg : G.Presented ξ bg τ g) : G.Presented ξ bg τ (f+g) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.plus V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).plus (he.restrict inter_subset_right),?_⟩
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]

omit [IsScalarTower ℝ ℂ Y] in
lemma mul (hg : G.Presented ξ bg τ g) : G.Presented ξ bg τ (f*g) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.product V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).product (he.restrict inter_subset_right),?_⟩
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]

lemma neg : G.Presented ξ bg τ (-f) :=
  ((G.presented_const ξ bg τ (-1)).mul hf).congr (.of_forall fun _ => neg_one_mul _)

lemma normalize (e : Exponent (D.n+1)) : G.Presented ξ bg τ (G.W.normalize e f) := by
  refine (hf.mul (G.presented_monomial ξ bg τ (-e))).congr (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]

end Presented

variable [CompleteSpace Y] (h : G.Probe ξ bg τ)
include h

section
variable {J : Set B.Y} {U : Tree D.n Y (D.n+1)} {f : B.Scalar}
  (hj : J ∈ 𝓝 B.b) (hc : ContinuousOn ξ J) (hd : D.M.Development bg (ξ '' J) U)
  (hv : ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w)
include hj hc hd hv

omit hv [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Probe.developed_diagonal_near 
    {v : Exponent (D.n+1)} {g : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) U v g d) (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' J)) :
    g false ∘ ξ =ᶠ[𝓝 B.b] g true ∘ ξ := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin] with y hj hp
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  have he : ∀ᶠ _ in k, g false (ξ y) = g true (ξ y) :=
    hp (fun z => D.pinned_developed_diagonal (z := z) hj hc hd hf
      (fun σ => (ha σ _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt))
  exact he.exists.choose_spec


omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Probe.developed_null_local (hn : U.Null (ξ '' J)) :
    f =ᶠ[B.nearby] 0 := by
  have he := h.local_pin.self_of_nhds (fun z => D.pinned_developed_null (z := z) hj hc hd hn)
  filter_upwards [hv,he] with p hp he
  exact Complex.ofReal_eq_zero.mp (hp.symm.trans he)

omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Probe.developed_normalized {v : Exponent (D.n+1)} {g : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) U v g d) (ha : AnalyticOnNhd ℂ g (ξ '' J)) :
    ∀ᶠ y in 𝓝 B.b, (g (ξ y)).im = 0 ∧
      Tendsto (G.W.normalize v f) ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (g (ξ y)).re) := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin,Box.ordinary_near (eventually_bind.mp hv)] with y hj hp he
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have ht : Tendsto (fun w => U.root (G.pointAt ξ τ w) / G.W.monomial v w) k (𝓝 (g (ξ y))) := by
    rw [G.mono]
    intro s hs
    exact hp (fun z => (D.pinned_developed_first (z := z) hj hc hd hf
      (ha _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt).eventually hs)
  have hu : Tendsto (fun w => (G.W.normalize v f w : ℂ)) k (𝓝 (g (ξ y))) := by
    refine ht.congr' ?_
    filter_upwards [eventually_bind.mpr he] with w hw
    rw [hw,Scales.normalize,Pi.div_apply,Complex.ofReal_div]
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hu) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp hu⟩

end

theorem Probe.presented_order (hf : G.Presented ξ bg τ f) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) := by
  obtain ⟨U,J,hj,hd,hv⟩ := hf
  have ht := h.analytic.eventually_analyticAt.and (h.analytic.continuousAt.tendsto.eventually hj)
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ht
  let K := Metric.ball B.b r
  have he : ξ '' K ⊆ J := image_subset_iff.mpr fun _ hx => (hu hx).2
  have ha : AnalyticOnNhd ℝ ξ K := fun _ hx => (hu hx).1
  have hk : K ∈ 𝓝 B.b := Metric.ball_mem_nhds _ hr
  have hl := hd.restrict he
  by_cases hn : U.Null (ξ '' K)
  · exact .inl (h.developed_null_local hk ha.continuousOn hl hv hn)
  have he' (v) (g : Bool → Y → ℂ) (d) (hg : Tree.Lead (ξ '' K) U v g d)
      (hj : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' K)) : EqOn (g false) (g true) (ξ '' K) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Read.analytic_slice ha (hj false)).eqOn_of_preconnected_of_eventuallyEq
      (Read.analytic_slice ha (hj true)) (convex_ball _ _).isPreconnected (mem_of_mem_nhds hk)
      (h.developed_diagonal_near hk ha.continuousOn hl hg hj) hx
  obtain ⟨v,g,d,hf,hg,_,⟨a,hk',rfl⟩,hne⟩ := hl.legal.first hn he'
  have ht := h.developed_normalized hk ha.continuousOn hl hv hf hg
  have hj := Read.analytic_slice ha hg
  let c := fun y => (g (ξ y)).re
  have hne' : ¬ c =ᶠ[𝓝 B.b] 0 := by
    intro hz
    have he : g ∘ ξ =ᶠ[𝓝 B.b] 0 := (hz.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hne (hj.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_of_mem_nhds hk) he hk')
  refine .inr ⟨⟨v,c,(Complex.reCLM.analyticAt _).comp (hj _ (mem_of_mem_nhds hk)),hne',?_⟩⟩
  filter_upwards [ht] with y ht
  exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)

end Hilbert16.Insertion.StateGraph


namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {τ : B.X × B.Y → B.Y} {f : B.Scalar}
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {J : Set (ComplexSpace B.Y)}
  (p : G.Probe (incline B.Y) bg τ)
include p

theorem Probe.negative_development (hj : J ∈ 𝓝 (incline B.Y B.b)) (hc : IsPreconnected J)
    (hu : D.M.Development bg J U)
    (he : U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f)
    (hb : B.BoundedValues f) : U.Cleared J 0 := by
  by_cases hz : U.Null J
  · exact hz.cleared 0
  let K := incline B.Y ⁻¹' J
  have hk : K ∈ 𝓝 B.b := (incline B.Y).continuous.continuousAt.tendsto hj
  have hl : incline B.Y '' K ⊆ J := image_preimage_subset _ _
  have he' (v) (g : Bool → ComplexSpace B.Y → ℂ) (d) (hg : Tree.Lead J U v g d)
      (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) J) : EqOn (g false) (g true) J := by
    have ht := p.developed_diagonal_near hk (incline B.Y).continuous.continuousOn (hu.restrict hl)
      (hg.restrict hl) (fun σ => (ha σ).mono hl)
    have h₀ : (g false - g true) ∘ incline B.Y =ᶠ[𝓝 B.b] 0 :=
      ht.mono fun _ h => sub_eq_zero.mpr h
    have hd : AnalyticOnNhd ℂ (g false - g true) J := (ha false).sub (ha true)
    have hy := mem_of_mem_nhds hj
    exact fun _ hx => sub_eq_zero.mp
      (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hy (uniqueness (hd _ hy) h₀) hx)
  obtain ⟨v,g,d,hg,ha,u,hu',hn⟩ := hu.legal.first hz he'
  have hc' := hg.cleared.mono hl
  obtain ⟨d',hd'⟩ := hc'.first
  rw [hg.at_order] at hd'
  have ht := p.developed_normalized hk (incline B.Y).continuous.continuousOn (hu.restrict hl) he hd' (ha.mono hl)
  let c := fun y => (g (incline B.Y y)).re
  have h₀ := ha _ (mem_of_mem_nhds hj)
  have hne : ¬ c =ᶠ[𝓝 B.b] 0 := by
    intro he
    have h : g ∘ incline B.Y =ᶠ[𝓝 B.b] 0 := (he.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (mem_of_mem_nhds hj) (uniqueness h₀ h) hu')
  have hac : AnalyticAt ℝ c B.b := (Complex.reCLM.analyticAt _).comp
    ((h₀.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hv : B.Converges (G.W.normalize v f) c := by
    filter_upwards [ht] with y ht
    exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
  let H : G.W.First f := ⟨v,c,hac,hne,hv⟩
  exact hg.cleared.lower (H.nonneg hb)

theorem Probe.bounded_trim (hf : G.Presented (incline B.Y) bg τ f) (hb : B.BoundedValues f) :
    ∃ U, D.M.LocalResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f := by
  obtain ⟨U,J,hj,hu,he⟩ := hf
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
  refine ⟨U.trim.mapOrd g,⟨_,hk,hu',hv.trim_clean hg⟩,?_⟩
  rw [Tree.mapOrd_root,Tree.trim_root]
  have hp := ((incline B.Y).continuous.continuousAt.tendsto.comp p.limit.self_of_nhds).eventually hk
  filter_upwards [hp,he] with w hw he
  have hh : Prod.map id g (G.pointAt (incline B.Y) τ w) = G.pointAt (incline B.Y) τ w :=
    Prod.ext rfl (hK _ hw)
  exact (congrArg U.root hh).trans he

end Hilbert16.Insertion.StateGraph
