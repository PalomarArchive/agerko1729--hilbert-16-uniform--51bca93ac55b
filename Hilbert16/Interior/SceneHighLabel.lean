module

public import Hilbert16.Interior.SceneHigh

@[expose] public section

/-! # Uniform endpoint margins and independent annular transfer in action time -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.High.Data
open Dulac Diagonal Hilbert16.Interior.Additive Hilbert16.Interior.Scene.Affine

variable {d : ℕ} {U : Generic (RegularField d)} (A : High.Data U)

abbrev Param := W A.Q.X A.m A.n × ℝ
def target (x : RegularField d) : A.Param := (A.a x,A.γ x)
def S := profile A.u A.slow
def E := High.quick A.r A.e A.quick
def κ := weights A.β
abbrev Kit (K : Set A.Q.X) (h ρ : ℝ) :=
  Annulus.Kit (Affine.kernel 0 A.r A.F) K h ρ ρ A.S A.E A.κ

variable {O : Domain A.Q.X} {K : Set A.Q.X} {h ρ : ℝ} (G : A.Kit K h ρ)

theorem bound (ho : A.p ∈ O.U) (hk : O.U ⊆ K) :
    ∀ᶠ x in U.tested, |A.err x| ≤ G.G.C*‖(A.atPoint x).2‖ := by
  filter_upwards [A.limit.eventually (near_anchor ho G.slowPos G.G.radius)] with x hx
  let y := A.atPoint x
  have hr := G.G.bound y.1 ⟨hk hx.1,mem_closedBall_zero_iff.mpr hx.2.1.le⟩ y.2 hx.2.2.le 0
    (by simpa using G.G.radius.le)
  simp only [Affine.kernel,slide_zero] at hr
  exact hr

def good (O : Domain A.Q.X) (x : Point (RegularField d)) (v : ℝ) :=
  let y := High.view A.u A.r A.β A.e A.slow A.quick (args 0 A.r (A.a x.1) (A.γ x.1) v) (A.w x)
  y.1.1 ∈ O.U ∧ ‖y.1.2‖ < (ListData.slow A.S).cap G.slowCap ∧
    ‖y.2‖ < (ListData.quick A.E A.κ).cap G.fastCap

theorem near (ho : A.p ∈ O.U) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.dev x-v| < δ → A.good G O x v := by
  let p : W A.Q.X A.m A.n := ((A.p,0),0)
  have hs := (analytic_slide 0 A.r (p,0)).continuousAt.tendsto
  rw [slide_zero] at hs
  obtain ⟨δ,hδ,he⟩ := uniform_near (hs.eventually (near_anchor ho
    ((ListData.slow A.S).positive G.slow_pos) ((ListData.quick A.E A.κ).positive G.fast_pos)))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [A.limit.eventually he] with x hx v hv
  have hh := hx (v-A.dev x) (by rwa [abs_sub_comm])
  have he : slide 0 A.r (A.atPoint x) (v-A.dev x) =
      High.view A.u A.r A.β A.e A.slow A.quick (args 0 A.r (A.a x.1) (A.γ x.1) v) (A.w x) := by
    rw [atPoint,slide_first,High.fields,dev]
    congr 1; ring
  unfold good
  rw [← he]
  exact hh

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hk : O.U ⊆ K) (D : Frame P) (g : P →L[ℝ] A.Param)

def tilt : P →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp g

def label {a : ℝ} (ha : 0 < a) (hb : a < 1/2) : Annulus.Label P A.Q.X A.m A.n where
  S := A.S
  E := A.E
  β := A.κ
  f := Affine.kernel 0 A.r A.F
  O := O
  K := K
  sub := hk
  d := h
  ρ := ρ
  R := ρ
  A := G
  δ := a
  pos := ha
  small := hb.le
  D := (D.clamp (A.tilt g)).centered
  g w := args 0 A.r (g w.1).1 (g w.1).2 (D.z w)
  analytic _ h := (analytic_args 0 A.r _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod ((D.clamp (A.tilt g)).analytic_z _ ((mem_both _ _ _).mp h).1))
  positive _ h := ((D.mem_clamp (A.tilt g) _).mp ((mem_both _ _ _).mp h).2).2.1
  detune _ h := ((D.mem_clamp (A.tilt g) _).mp ((mem_both _ _ _).mp h).2).2.2

theorem test {c : ℝ} (ha : 0 < c) (hb : c < 1/2) {a : RegularField d} {p : P} {T : Set Plane} {x y : Plane}
    (hq : g p = A.target a) (hR : D.Regular p (oriented A.b a.V) T) (hF : OnFrame A.w A.dev D p a T)
    (he : ∀ u ∈ T, speed A.dev (a,u) (A.V (a,u)) = A.err (a,u)*speed A.w (a,u) (A.V (a,u)))
    (hx : x ∈ T) (hy : y ∈ T) (hc : ∀ u ∈ T, G.low < A.w (a,u) ∧ |A.γ a/A.w (a,u)| < c)
    (h₁ : A.good G O (a,x) (A.dev (a,x))) (h₂ : A.good G O (a,y) (A.dev (a,x))) :
    (Entry.annulus (A.label G hk D g ha hb)).test p (oriented A.b a.V) T x y := by
  let L := A.label G hk D g ha hb
  have hg (u) (hu : u ∈ T) : L.g (p,u) = args 0 A.r (A.a a) (A.γ a) (A.dev (a,u)) := by
    change args 0 A.r (g p).1 (g p).2 (D.state p u) = _
    rw [hq,hF.state _ hu]; rfl
  have ht (w u) (hu : u ∈ T) : L.D.time (p,w) u = A.w (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ T) (u) (hu : u ∈ T) : L.D.state (p,w) u = A.dev (a,u)-A.dev (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hv (u s) : Annulus.velocity L.S L.E L.β L.f (args 0 A.r (A.a a) (A.γ a) s) (A.w (a,u)) (A.dev (a,u)-s) =
      A.err (a,u) := High.field_eq _ _ _ _ A.slow A.quick _ _ _ _ _ _
  have hr : (D.clamp (A.tilt g)).Regular p (oriented A.b a.V) T := by
    refine hR.clamp _ fun u hu => ?_
    rw [hF.time _ hu,show A.tilt g p = A.γ a from congrArg Prod.snd hq]
    exact ⟨G.positive.trans (hc _ hu).1,(hc _ hu).2.trans hb⟩
  have hrel : L.Relation p (oriented A.b a.V) T := by
    refine fun w hw => ⟨hr.centered hw,fun u hu _ => ?_⟩
    rw [hg w hw,ht w u hu,hs w hw u hu,hv]
    change fderiv ℝ (D.centered.state (p,w)) u _ = _*D.speed _ _ _
    rw [Frame.center_derivative,Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have small (u) (hu : u ∈ T) (hs : A.good G O (a,u) (A.dev (a,x))) : L.Small p x u := by
    unfold Annulus.Label.Small
    rw [hg x hx,ht _ _ hu]
    exact hs.2
  refine ⟨hrel,?_,?_,?_,small _ hx h₁,small _ hy h₂,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [ht _ _ hx]; exact (hc _ hx).1
  · rw [hg _ hx,ht _ _ hx]; exact (hc _ hx).2
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.G.pos

include A in
theorem covered : Scene.covered U := by
  intro M hM
  obtain ⟨O,K,h,ρ,G,c,ho,hO,hk,ha,hb,hC⟩ := hM.annulus A.Q A.S A.E A.κ (profile_grid _ A.slow)
    (profile_grid _ (fun i => div_ne_zero (orient_ne (A.quick i) A.e) (by norm_num : (4:ℚ) ≠ 0))) (fun i => ⟨A.β i,rfl⟩) (analytic_kernel 0 A.r A.analytic)
  have hq := G.positive
  obtain ⟨δ,hδ,he⟩ := A.near G ho
  obtain ⟨v,hv,hr⟩ := A.primitive (A.bound G ho hk)
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  have hc : ∀ᶠ x in U.tested, G.low < A.w x ∧ |A.γ x.1/A.w x| < c := by
    filter_upwards [A.pos,A.high.eventually_lt_const (inv_pos.mpr hq),
      A.small.abs.eventually_lt_const (show |(0:ℝ)| < c by simpa using ha)] with x hp hi hd
    exact ⟨(inv_lt_inv₀ hp hq).mp hi,hd⟩
  refine A.centered.cover A.target ((A.dev_speed.and hc).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.annulus A.Q A.m A.n (A.label G hk D g ha hb),Bridge.annulus _ (hD.clamp (A.tilt g)).centered
      (((Bridge.Code.first.apply g).pair (hD.clamp (A.tilt g)).center_input).map (formula_args 0 A.r)) hO hC,?_⟩
  intro a p T hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hv := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.dev (a,y)-A.dev (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact A.test G hk D g ha hb hq hR hF (fun u hu => (he u hu).1.1.2) hr.start hr.stop (fun u hu => (he u hu).1.2)
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)

end Hilbert16.Interior.Scene.High.Data
