module

public import Hilbert16.Flags.GraphReading
public import Hilbert16.Flags.ImplicitFamily

@[expose] public section

/-! Signed transfer expressions on a linked graph. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)

lemma point_character (e : Exponent (D.n+1)) (w : B.X × B.Y) :
    Generated.character (fun j (t : Point D.n Y) => t.1 (down le_rfl j)) (.ofAdd e)
      (G.pointAt ξ τ w) = G.W.monomial e w := by
  change Complex.exp (-∑ j, ofLex e j • (G.W.Z j.rev.rev w : ℂ)) = _
  simp [Scales.monomial,Scales.charge,Finset.sum_apply,Complex.real_smul]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f g : B.Scalar}

def Expresses (f : B.Scalar) := ∃ (U : Tree D.n Y (D.n+1)) (J : Set Y), J ∈ 𝓝 (ξ B.b) ∧
  D.M.Certified bg J U le_rfl ∧ (∀ᶠ A in atTop, D.M.HoloAll A bg J U.root) ∧
    ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w

lemma expresses_atom (e : Exponent (D.n+1)) {a : Y → ℂ} (ha : AnalyticAt ℂ a (ξ B.b))
    (he : ∀ᶠ w in B.nearby, a (ξ (τ w)) = f w) : G.Expresses ξ bg τ (G.W.monomial e * f) := by
  have hu : AnalyticOnNhd ℂ a {y | AnalyticAt ℂ a y} := fun _ h => h
  refine ⟨Tree.atom le_rfl e a,_,ha.eventually_analyticAt,certified_atom _ _ hu,Eventually.of_forall fun _ => holo_atom e hu,?_⟩
  filter_upwards [he] with w he
  rw [Tree.atom_root,Tree.atomFn,point_character,Pi.mul_apply,Complex.ofReal_mul]
  exact congrArg (_ * ·) he

lemma expresses_const (c : ℝ) : G.Expresses ξ bg τ (fun _ => c) := by
  have hh := G.expresses_atom ξ bg τ 0 (a := fun _ => (c:ℂ)) (f := fun _ => c) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  rwa [Scales.one,one_mul] at hh

lemma expresses_monomial (e : Exponent (D.n+1)) : G.Expresses ξ bg τ (G.W.monomial e) := by
  have hh := G.expresses_atom ξ bg τ e (a := fun _ => 1) (f := 1) analyticAt_const (Eventually.of_forall fun _ => rfl)
  rwa [mul_one] at hh

variable {G ξ bg τ}
namespace Expresses
variable (hf : G.Expresses ξ bg τ f)
include hf

lemma congr (he : f =ᶠ[B.nearby] g) : G.Expresses ξ bg τ g := by
  obtain ⟨D,J,hj,hd,hh,hf⟩ := hf
  exact ⟨D,J,hj,hd,hh,(hf.and he).mono fun _ h => h.1.trans (congrArg Complex.ofReal h.2)⟩

lemma add (hg : G.Expresses ξ bg τ g) : G.Expresses ξ bg τ (f+g) := by
  obtain ⟨U,J,hj,hd,hh,hf⟩ := hf
  obtain ⟨V,K,hk,he,hi,hg⟩ := hg
  refine ⟨U.plus V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).plus (he.restrict inter_subset_right),?_,?_⟩
  · rw [Tree.plus_root]
    filter_upwards [hh,hi] with A hh hi using HoloAll.add (hh.restrict inter_subset_left) (hi.restrict inter_subset_right)
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]

lemma mul (hg : G.Expresses ξ bg τ g) : G.Expresses ξ bg τ (f*g) := by
  obtain ⟨U,J,hj,hd,hh,hf⟩ := hf
  obtain ⟨V,K,hk,he,hi,hg⟩ := hg
  refine ⟨U.product V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).product (he.restrict inter_subset_right),?_,?_⟩
  · rw [Tree.product_root]
    filter_upwards [hh,hi] with A hh hi using HoloAll.mul (hh.restrict inter_subset_left) (hi.restrict inter_subset_right)
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]

lemma neg : G.Expresses ξ bg τ (-f) :=
  ((G.expresses_const ξ bg τ (-1)).mul hf).congr (.of_forall fun _ => neg_one_mul _)

lemma normalize (e : Exponent (D.n+1)) : G.Expresses ξ bg τ (G.W.normalize e f) := by
  refine (hf.mul (G.expresses_monomial ξ bg τ (-e))).congr (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]

end Expresses

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] (h : G.Probe ξ bg τ)
include h

omit [IsScalarTower ℝ ℂ Y] in
theorem Probe.expresses {F : Point D.n Y → ℂ} {g : Y → ℂ} (hf : D.M.GermValue bg (ξ B.b) F g)
    (he : ∀ᶠ w in B.nearby, F (G.pointAt ξ τ w) = f w) : G.Expresses ξ bg τ f := by
  obtain ⟨U,⟨J,hj,hu⟩,hv,_⟩ := hf
  exact ⟨U,J,hj,hu.tree,hu.holo,((h.ambient.eventually hv).and he).mono fun _ h => h.1.trans h.2⟩

theorem Probe.order (hf : G.Expresses ξ bg τ f) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) := by
  obtain ⟨U,J,hj,hd,hh,hv⟩ := hf
  have ht := h.analytic.eventually_analyticAt.and (h.analytic.continuousAt.tendsto.eventually hj)
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ht
  let K := Metric.ball B.b r
  have he : ξ '' K ⊆ J := image_subset_iff.mpr fun _ hx => (hu hx).2
  have ha : AnalyticOnNhd ℝ ξ K := fun _ hx => (hu hx).1
  have hk : K ∈ 𝓝 B.b := Metric.ball_mem_nhds _ hr
  have hl := hd.restrict he
  by_cases hn : U.Null (ξ '' K)
  · exact .inl (h.null_local hk ha.continuousOn hl hv (hh.mono fun _ hh => hh.restrict he) hn)
  have he' (v) (g : Bool → Y → ℂ) (d) (hg : Tree.Lead (ξ '' K) U v g d)
      (hj : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' K)) : EqOn (g false) (g true) (ξ '' K) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Read.analytic_slice ha (hj false)).eqOn_of_preconnected_of_eventuallyEq
      (Read.analytic_slice ha (hj true)) (convex_ball _ _).isPreconnected (mem_of_mem_nhds hk)
      (h.diagonal_near hk ha.continuousOn hl hg hj) hx
  obtain ⟨v,g,d,hf,hg,_,⟨a,hk',rfl⟩,hne⟩ := hl.legal.first hn he'
  have ht := h.normalized hk ha.continuousOn hl hv hf hg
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
