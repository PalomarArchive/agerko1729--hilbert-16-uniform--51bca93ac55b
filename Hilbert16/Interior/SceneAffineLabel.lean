module

public import Hilbert16.Interior.SceneAffine

@[expose] public section

/-! # Uniform margins at both ends of a two-clock passage -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Bridge (Formula Code)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {m n : ℕ}

theorem formula_args (u : Fin m → ℚ) (β : Fin n → ℚ) :
    Formula univ (fun w : (W Q m n × ℝ) × ℝ => args u β w.1.1 w.1.2 w.2) :=
  ((Code.first.fst.fst.pair .second).map (Damping.formula_monomials u)).pair
    (((Code.first.fst.pair .second).map (Damping.formula_monomials β)).snd.pair Code.first.snd)

end Hilbert16.Interior.Scene.Affine

namespace Hilbert16.Interior.Scene.Affine.Data
open Dulac Diagonal TwoClock

variable {d : ℕ} {U : Generic (RegularField d)} (A : Data U)

abbrev Param := W A.Q.X A.m A.n × ℝ
def target (x : RegularField d) : A.Param := (A.a x,A.c x)
abbrev Kit (K : Set A.Q.X) (h ρ : ℝ) :=
  Envelope (Affine.kernel A.u A.β A.F) (TwoClock.working K h) ρ ρ A.C.envelope

variable {O : Domain A.Q.X} {K : Set A.Q.X} {h ρ : ℝ} (G : A.Kit K h ρ)

theorem bound (ho : A.p ∈ O.U) (hk : O.U ⊆ K) (hd : 0 < h) :
    ∀ᶠ x in U.tested, |A.err x| ≤ G.C*‖(A.atPoint x).2‖ := by
  filter_upwards [A.limit.eventually (near_anchor ho hd G.radius)] with x hx
  let y := A.atPoint x
  have hr := G.bound y.1 ⟨hk hx.1,mem_closedBall_zero_iff.mpr hx.2.1.le⟩ y.2 hx.2.2.le 0
    (by simpa using G.radius.le)
  simp only [Affine.kernel,slide_zero] at hr
  exact hr

def good (O : Domain A.Q.X) (x : Point (RegularField d)) (v : ℝ) :=
  let b := view A.C (args A.u A.β (A.a x.1) (A.c x.1) v) (A.t x)
  b.1.1 ∈ O.U ∧ ‖b.1.2‖ < h ∧ ‖b.2‖ < G.cap

theorem near (ho : A.p ∈ O.U) (hd : 0 < h) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.dev x-v| < δ → A.good G O x v := by
  let p : W A.Q.X A.m A.n := ((A.p,0),0)
  have hs := (analytic_slide A.u A.β (p,0)).continuousAt.tendsto
  rw [slide_zero] at hs
  obtain ⟨δ,hδ,he⟩ := uniform_near (hs.eventually (near_anchor ho hd G.pos))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [A.limit.eventually he] with x hx v hv
  have hh := hx (v-A.dev x) (by rwa [abs_sub_comm])
  have he : slide A.u A.β (A.atPoint x) (v-A.dev x) = view A.C (args A.u A.β (A.a x.1) (A.c x.1) v) (A.t x) := by
    rw [atPoint,current_slide,C,fields]
    simp only [dev,residual,angle,Pi.zero_apply,sub_zero]
    congr 1; ring
  unfold good
  rw [← he]
  exact hh

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hk : O.U ⊆ K) (hd : 0 < h) (D : Frame P) (g : P →L[ℝ] A.Param)

def label : TwoClock.Label P A.Q.X A.m A.n where
  C := A.C
  f := Affine.kernel A.u A.β A.F
  O := O
  K := K
  sub := hk
  d := h
  ρ := ρ
  R := ρ
  G := G
  pos := hd
  D := D.centered
  g w := args A.u A.β (g w.1).1 (g w.1).2 (D.z w)
  analytic _ h := (analytic_args A.u A.β _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod (D.analytic_z _ ((mem_both _ _ _).mp h).1))

theorem test {a : RegularField d} {p : P} {S : Set Plane} {x y : Plane}
    (hq : g p = A.target a) (hR : D.Regular p (oriented A.b a.V) S) (hF : OnFrame A.t A.dev D p a S)
    (he : ∀ u ∈ S, speed A.dev (a,u) (A.w (a,u)) = A.err (a,u)*speed A.t (a,u) (A.w (a,u)))
    (hx : x ∈ S) (hy : y ∈ S) (hc : A.C.slopes (A.c a))
    (h₁ : A.good G O (a,x) (A.dev (a,x))) (h₂ : A.good G O (a,y) (A.dev (a,x))) :
    (Entry.two (A.label G hk hd D g)).test p (oriented A.b a.V) S x y := by
  let L := A.label G hk hd D g
  have hg (u) (hu : u ∈ S) : L.g (p,u) = args A.u A.β (A.a a) (A.c a) (A.dev (a,u)) := by
    change args A.u A.β (g p).1 (g p).2 (D.state p u) = _
    rw [hq,hF.state _ hu]; rfl
  have ht (w u) (hu : u ∈ S) : L.D.time (p,w) u = A.t (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ S) (u) (hu : u ∈ S) : L.D.state (p,w) u = A.dev (a,u)-A.dev (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hv (u s) : L.C.velocity L.f (args A.u A.β (A.a a) (A.c a) s) (A.t (a,u)) (A.dev (a,u)-s) =
      A.err (a,u) := by
    simp only [dev,residual,angle,Pi.zero_apply,sub_zero]
    exact Affine.field_eq _ _ _ _ _ A.quick _ _ _ _ _ _
  have hrel : L.Relation p (oriented A.b a.V) S := by
    refine fun w hw => ⟨hR.centered hw,fun u hu _ => ?_⟩
    rw [hg w hw,ht w u hu,hs w hw u hu,hv]
    change fderiv ℝ (D.centered.state (p,w)) u _ = _*D.speed _ _ _
    rw [Frame.center_derivative,Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have small (u) (hu : u ∈ S) (hs : A.good G O (a,u) (A.dev (a,x))) : L.Small p x u := by
    unfold Label.Small
    rw [hg x hx,ht _ _ hu]
    exact hs.2
  refine ⟨hrel,?_,?_,small _ hx h₁,small _ hy h₂,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [hg _ hx]; exact hc
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.pos

theorem pure_cone : Bridge.pure A.C := by
  intro i
  have h := slow_rate A.u A.σ i 0
  have k := slow_rate A.u A.σ i 1
  simp only [mul_zero,add_zero] at h
  simp only [h,mul_one,zero_add] at k
  exact ⟨h,k.symm ▸ abs_pos.mpr (mul_ne_zero (show (A.u i:ℝ) ≠ 0 by exact_mod_cast A.slow i) A.active)⟩

theorem lattice : Bridge.lattice A.C := by
  have h (q : ℚ) (b : Bool) : Bridge.rational (rate b (q:ℝ)) := by
    cases b
    · exact ⟨q,rfl⟩
    exact ⟨-q,by simp [rate]⟩
  have k (q : ℚ) (b : Bool) : Bridge.rational (rate b ((q:ℝ)*A.σ)/|A.σ|) := by
    rcases lt_or_gt_of_ne A.active with hn|hp
    · rw [abs_of_neg hn,show rate b ((q:ℝ)*A.σ)/(-A.σ) = rate b ((-q:ℚ):ℝ) by
        cases b <;> simp [rate,div_neg_eq_neg_div,neg_div,A.active]]
      exact h _ _
    rw [abs_of_pos hp,show rate b ((q:ℝ)*A.σ)/A.σ = rate b (q:ℝ) by
      cases b <;> simp [rate,neg_div,A.active]]
    exact h _ _
  exact ⟨|A.σ|,abs_pos.mpr A.active,fun _ => k _ _,fun _ => ⟨h _ _,k _ _⟩⟩

include A in
theorem covered : Scene.covered U := by
  intro M hM
  obtain ⟨O,K,h,ρ,G,ho,hO,hk,hd,hC⟩ := hM.two A.Q A.C A.pure_cone A.lattice (analytic_kernel A.u A.β A.analytic)
  obtain ⟨δ,hδ,he⟩ := A.near G ho hd
  obtain ⟨v,hv,hr⟩ := A.primitive (A.bound G ho hk hd)
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  have hc := A.positive.mp (A.speed_limit.eventually (neighborhood A.u A.r A.β A.σ A.l A.quick A.slow A.active))
  have hF : LocalFrame U A.t A.dev A.b := A.frame.residual _ _ A.smooth
  refine hF.cover A.target ((A.dev_speed.and hc).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.two A.Q A.m A.n (A.label G hk hd D g),Bridge.two _ hD.centered
      (((Bridge.Code.first.apply g).pair hD.center_input).map (formula_args A.u A.β)) hO hC,?_⟩
  intro a p S hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hb := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.dev (a,y)-A.dev (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact A.test G hk hd D g hq hR hF (fun u hu => (he u hu).1.1.2) hr.start hr.stop hx.1.2
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)

end Hilbert16.Interior.Scene.Affine.Data
