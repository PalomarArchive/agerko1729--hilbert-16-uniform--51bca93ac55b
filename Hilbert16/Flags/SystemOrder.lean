module

public import Hilbert16.Flags.SystemReading
public import Hilbert16.Flags.FeedAtom

@[expose] public section

/-! Detect a signed leading term or an identity on an arbitrary full flag chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y q} {J : Set Y}

lemma Clean.first_zero (h : D.Clean) (hl : D.Legal J) : ∃ d, First J D 0 D.centerValue d := by
  induction D with
  | pair f => exact ⟨0,First.pair f (fun _ _ => congrFun h _)⟩
  | step V S H ih =>
    obtain ⟨d,hd⟩ := ih 0 h.2 (hl.2 0)
    have he t (ht : t < 0) : (H t).Null J := by
      rw [hl.1 t (fun hs => ht.not_ge (h.1 hs))]
      intro w y _ σ
      rw [zero_sideArray]; rfl
    refine ⟨3*(budget S 0).card+1+d,?_⟩
    rw [← cons_zero]
    exact First.step he hd

end Hilbert16.Transfer.Tree

namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {C : System α} {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {y : C.box.Y}
  (h : C.Reading ξ bg J D)

include h

theorem Reading.center_limit (hd : D.Clean) :
    Tendsto (fun w => D.root (C.pointAt ξ w)) C.box.nearby (𝓝 (D.centerValue (ξ C.box.b))) := by
  obtain ⟨d,hf⟩ := hd.first_zero h.tree.legal
  have ha := h.tree.legal.analytic_array (0 : Exponent (C.n+1)).toList _ (mem_image_of_mem _ h.mem)
  rw [← Tree.center_array] at ha
  have ht := h.norm_near hf h.mem ha.continuousAt
  simp only [Scales.one,Pi.one_apply,Complex.ofReal_one,div_one] at ht
  exact ht

variable (hv : ∀ᶠ w in C.box.nearby, D.root (C.pointAt ξ w) = g w)
include hv

theorem Reading.null_local (hn : D.Null (ξ '' J)) : g =ᶠ[C.box.nearby] 0 := by
  filter_upwards [h.null_near hn h.mem,hv] with w hw he
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)

theorem Reading.normalized {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (ha : AnalyticOnNhd ℂ f (ξ '' J)) :
    ∀ᶠ y in 𝓝 C.box.b, (f (ξ y)).im = 0 ∧
      Tendsto (C.W.normalize e g) ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (f (ξ y)).re) := by
  filter_upwards [h.isOpen.eventually_mem h.mem,Box.ordinary_near (eventually_bind.mp hv)] with y hy he
  let l := (C.box.free ×ˢ 𝓝 y).bind 𝓝
  have ht : Tendsto (fun w => (C.W.normalize e g w:ℂ)) l (𝓝 (f (ξ y))) := by
    refine (h.norm_near hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt).congr' ?_
    filter_upwards [eventually_bind.mpr he] with w hw
    rw [hw,Scales.normalize,Pi.div_apply,Complex.ofReal_div]
  have hu : C.box.free ×ˢ 𝓝 y ≤ l := fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds
  have : l.NeBot := ((C.box.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hu).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp ht⟩

variable [IsScalarTower ℝ ℂ Y]

omit hv in
def Reading.series := D.formal (Read.slice h.analytic h.mem)

omit hv in
theorem Reading.series_zero : h.series = 0 ↔ D.Null (ξ '' J) :=
  Tree.formal_slice_zero h.tree.legal h.analytic h.isOpen h.conn h.mem h.diagonal

theorem Reading.first (hn : h.series ≠ 0) :
    ∃ P : C.W.First g, IsLeast {e | h.series.coeff e ≠ 0} P.order ∧
      h.series.coeff P.order = AnalyticGerm.of (fun y => (P.coeff y : ℂ))
        ((Complex.ofRealCLM.analyticAt _).comp P.analytic) ∧
      ∀ᶠ y in 𝓝 C.box.b, Tendsto (C.W.normalize P.order g) ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (P.coeff y)) := by
  obtain ⟨v,f,d,hf,ha,y,hy,hne⟩ := h.tree.legal.first (mt h.series_zero.mpr hn) h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ (f ∘ ξ) J := Read.analytic_slice h.analytic ha
  have ht := h.normalized hv hf ha
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    obtain ⟨z,hz',rfl⟩ := hy
    have he : f ∘ ξ =ᶠ[𝓝 C.box.b] 0 := (hz.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hne (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem he hz')
  have hl : C.box.Converges (C.W.normalize v g) a := by
    filter_upwards [ht] with y ht
    exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
  let P : C.W.First g := ⟨v,a,(Complex.reCLM.analyticAt _).comp (hh _ h.mem),hb,hl⟩
  have he : h.series.coeff v = (Read.slice h.analytic h.mem).map f := by
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal,hf.at_order]
  refine ⟨P,⟨?_,?_⟩,?_,ht.mono (fun _ h => h.2)⟩
  · intro hz
    have hz' := (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem ha).mp (he.symm.trans hz)
    exact hne (hz' hy)
  · intro t hne
    by_contra! hl
    apply hne
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal]
    exact (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem (h.tree.legal.analytic_array _)).mpr (hf.before t hl)
  refine he.trans ?_
  rw [Read.slice_eq h.analytic h.mem ha]
  refine (AnalyticGerm.of_eq (hh _ h.mem) ((Complex.ofRealCLM.analyticAt _).comp P.analytic)).mpr ?_
  exact ht.mono fun _ ht => Complex.ext rfl ht.1

theorem Reading.zero_iff : h.series = 0 ↔ g =ᶠ[C.box.nearby] 0 := by
  refine ⟨fun hz => h.null_local hv (h.series_zero.mp hz),fun he => ?_⟩
  by_contra hn
  obtain ⟨P,_⟩ := h.first hv hn
  exact P.not_zero (he.filter_mono C.box.ranges_le_nearby)

theorem Reading.identity_or_first : C.box.Identical g ∨ Nonempty (C.W.First g) := by
  by_cases hz : h.series = 0
  · exact Or.inl (Box.identical_of_nearby ((h.zero_iff hv).mp hz))
  obtain ⟨P,_⟩ := h.first hv hz
  exact Or.inr ⟨P⟩

end Hilbert16.Insertion.System
