module

public import Hilbert16.Interior.SceneTinyLabel
public import Hilbert16.Interior.SceneVariation

@[expose] public section

/-! # A small annular time power gives a genuine entry-centered rule -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal

variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

theorem uniform_near {E : Type} [PseudoMetricSpace E] {p : E} {ok : E × ℝ → Prop}
    (h : ∀ᶠ w in 𝓝 (p,0), ok w) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 p, ∀ z : ℝ, |z| < δ → ok (w,z) := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Metric.ball_mem_nhds p hδ] with w hw z hz
  apply h
  simpa only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff]
    using And.intro (Metric.mem_ball.mp hw) hz

namespace Tiny
variable {O : Domain (Q A)} {K : Set (Q A)} {ρ : ℝ} (G : (B A).Kit O K ρ ρ)

def ok (x : Point (RegularField d)) (v : ℝ) :=
  let a := args A (target A x.1,v)
  a.1 ∈ O.U ∧ ‖(B A).X a (A.t x)‖ < G.cap ∧ |(B A).gain a (A.t x)| < G.cap

theorem near (ho : (A.point,0) ∈ O.U) (hp : Tendsto A.price U.tested (𝓝 0)) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.v x-v| < δ → ok A G x v := by
  let W := (Q A × ℝ) × ℝ
  let p : Q A × ℝ := ((A.point,0),0)
  let u := fun w : W => shift A w.1.1 w.2
  let v := fun w : W => w.1.2*Real.exp (-(A.k:ℝ)*w.2)
  have hu : Tendsto u (𝓝 (p,0)) (𝓝 ((A.point,0),0)) :=
    Collect.limit A.r A.β 0 (continuousAt_fst.tendsto.comp continuousAt_fst.tendsto) continuousAt_snd.tendsto
  have hv : Tendsto v (𝓝 (p,0)) (𝓝 0) := by
    have he : ContinuousAt v (p,0) := by unfold v; fun_prop
    simpa only [v,p,zero_mul] using he.tendsto
  have h := (hu.fst_nhds.prodMk_nhds (hu.snd_nhds.prodMk_nhds hv)).eventually (near_input ho G.pos)
  obtain ⟨δ,hδ,ht⟩ := uniform_near h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(A.limit.prodMk_nhds hp).eventually ht] with x hx y hy
  have hh := hx _ hy
  change (shift A (A.current x) (A.v x-y)).1 ∈ O.U ∧ ‖(shift A (A.current x) (A.v x-y)).2‖ < G.cap ∧
    |A.price x*Real.exp (-(A.k:ℝ)*(A.v x-y))| < G.cap at hh
  rw [← fields,← gain] at hh
  exact hh

theorem test (hl : A.l ≠ 0) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P)
    (g : P →L[ℝ] Param A) {a : RegularField d} {p : P} {S : Set Plane} {x y : Plane}
    (hq : g p = target A a) (hR : D.Regular p (oriented A.dir a.V) S) (hF : OnFrame A.t A.v D p a S)
    (he : ∀ u ∈ S, speed A.v (a,u) (oriented A.dir a.V u) = A.ratio (a,u)*speed A.t (a,u) (oriented A.dir a.V u))
    (hx : x ∈ S) (hy : y ∈ S) (h₁ : ok A G (a,x) (A.v (a,x))) (h₂ : ok A G (a,y) (A.v (a,x))) :
    (Entry.small (label A G D g)).test p (oriented A.dir a.V) S x y := by
  let L := label A G D g
  have hg (u) (hu : u ∈ S) : L.g (p,u) = args A (target A a,A.v (a,u)) := by
    change args A (g p,D.state p u) = _
    rw [hq,hF.state _ hu]
  have ht (w u) (hu : u ∈ S) : L.D.time (p,w) u = A.t (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ S) (u) (hu : u ∈ S) : L.D.state (p,w) u = A.v (a,u)-A.v (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hrel : L.Relation p (oriented A.dir a.V) S := by
    refine fun w hw => ⟨hR.centered hw,fun u hu _ => ?_⟩
    dsimp only
    rw [hg w hw,ht w u hu,hs w hw u hu]
    change fderiv ℝ (D.centered.state (p,w)) u _ = (B A).gain _ _*(B A).f (_, (B A).X _ _, _)*D.speed _ _ _
    rw [Frame.center_derivative,equation A (a,u) (A.v (a,w)),Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have hc : |L.peakGain p x y| < G.cap := by
    simp only [Box.Label.peakGain,Box.amount,peak,hg _ hx,ht x x hx,ht x y hy]
    split
    · exact h₁.2.2
    exact h₂.2.2
  have hw : (B A).weighted = true := by simp [B,Scene.box,hl]
  refine ⟨hrel,?_,(B A).gains_of_tiny hw hc,?_,?_,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [hg _ hx,ht _ _ hx]; exact h₁.2.1
  · rw [hg _ hx,ht _ _ hy]; exact h₂.2.1
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.pos

open Bridge (Code Formula)

theorem coded_args : Formula univ (args A) := by
  have hv : Formula univ (Collect.extract (Q := A.Q.X) A.r A.β 0) := by
    refine (Code.first.pair (Code.pi fun i => ?_)).pair (Code.pi fun i => ?_)
    · by_cases h : Collect.rate A.r A.β 0 i = 0
      · simpa only [Collect.extract,h,↓reduceIte] using (Code.second.proj i : Formula (univ : Set (Q A)) _)
      simpa only [Collect.extract,h,↓reduceIte] using (Code.const (0:ℝ) : Formula (univ : Set (Q A)) _)
    by_cases h : Collect.rate A.r A.β 0 i = 0
    · simpa only [Collect.extract,h,↓reduceIte] using (Code.const (0:ℝ) : Formula (univ : Set (Q A)) _)
    simpa only [Collect.extract,h,↓reduceIte] using (Code.second.proj i : Formula (univ : Set (Q A)) _)
  have hg : Formula univ (fun w : Param A × ℝ => Collect.initial A.r A.β 0 w.1.1 w.2) :=
    ((Code.first.fst.pair Code.second).map (Damping.formula_monomials A.β)).map hv
  exact hg.fst.pair (hg.snd.pair (Code.first.snd.mul ((Code.const _).mul Code.second).exp))

end Tiny

theorem Sheet.tiny (hl : A.l ≠ 0) (hp : Tendsto A.price U.tested (𝓝 0)) : covered U := by
  intro M hM
  obtain ⟨O,K,ρ,G,ho,hO,hC⟩ := hM.box (pack (Tiny.Q A)) (Tiny.B A) (box_grid _ (Collect.nonzero A.r A.β 0) A.l (Tiny.kernel A)) (Tiny.analytic A)
  obtain ⟨δ,hδ,he⟩ := Tiny.near A G ho hp
  obtain ⟨v,hv,hr⟩ := A.primitive hl hp
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  refine A.frame.cover (Tiny.target A) ((A.slope A.dir).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.small (pack (Tiny.Q A)) A.n (Tiny.label A G D g),Bridge.small _ hD.centered
      (((Bridge.Code.first.apply g).pair hD.center_input).map (Tiny.coded_args A)) hO hC,?_⟩
  intro a p S hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hb := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.v (a,y)-A.v (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact Tiny.test A G hl D g hq hR hF (fun u hu => (he u hu).1) hr.start hr.stop
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)

end Hilbert16.Interior.Scene
