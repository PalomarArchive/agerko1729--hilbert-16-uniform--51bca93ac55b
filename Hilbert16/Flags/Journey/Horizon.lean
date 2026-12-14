module

public import Hilbert16.Flags.Holomorphic

@[expose] public section

/-! Variable left endpoints on the forward ray. A left endpoint
may advance while the prepared anchor stays fixed. -/

noncomputable section
open Function Filter Set Topology Asymptotics Complex
namespace Hilbert16.Flags.Layout
variable {α β : Type*} {l : Filter α} {m : Filter β}
  {f : Frame α} {n : ℕ} (L : Layout f l n)

structure Horizon (m : Filter β) where
  a : β → α
  B : β → ℝ
  limit : ℝ
  upper : ∀ᶠ x in m, B x ≤ limit
  far : L.Approach m a (-B)

namespace Horizon
variable {L} (H : L.Horizon m) {i : Fin (n+1)} {M : ℝ}

def fixed {a : α} (ha : L.FixedAnchor a) : L.Horizon (atBot : Filter ℝ) where
  a := fun _ => a
  B := id
  limit := 0
  upper := eventually_le_atBot 0
  far := .inr ⟨a,ha,.rfl,tendsto_neg_atBot_atTop⟩

def bump (d : ℝ) : L.Horizon m where
  a := H.a
  B := fun x => H.B x + d
  limit := H.limit + d
  upper := H.upper.mono fun _ hx => add_le_add_left hx d
  far := H.far.forward (C := d) (.of_forall fun x => by
    change -H.B x - d ≤ -(H.B x + d)
    linarith)

abbrev Packet (M : ℝ) := Σ x : β, {b // L.Holo (H.B x) M b} × Ici (-(H.B x))

abbrev packets (M : ℝ) : Filter (H.Packet M) := comap Sigma.fst m

theorem packets_iff {P : H.Packet M → Prop} :
    (∀ᶠ p in H.packets M, P p) ↔
      ∀ᶠ x in m, ∀ b (h : L.Holo (H.B x) M b) u (hu : -H.B x ≤ u), P ⟨x,⟨b,h⟩,⟨u,hu⟩⟩ := by
  rw [packets, eventually_comap]
  constructor
  · exact fun h => h.mono fun x hx b hb u hu => hx ⟨x,⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  intro h
  filter_upwards [h] with x hx
  rintro ⟨a',⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  exact hx b hb u hu

def forward (M : ℝ) : L.Ray (H.packets M) where
  anchor p := H.a p.1
  height p := p.2.2.1
  far := (H.far.comp tendsto_comap).forward (C := 0) (.of_forall fun p => by
    change -H.B p.1 - 0 ≤ p.2.2.1
    rw [sub_zero]
    exact p.2.2.2)
  backstep := H.limit
  lower := by
    filter_upwards [(tendsto_comap : Tendsto Sigma.fst (H.packets M) m).eventually H.upper] with p hp
    exact (neg_le_neg hp).trans p.2.2.2
  test p := p.2.1.1
  real p := p.2.1.2.real (real_mem_window p.2.2.2)
  bounded i hi := by
    refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
    rw [norm_one, mul_one]
    exact (abs_re_le_norm _).trans (p.2.1.2.bounded _ (real_mem_window p.2.2.2) i hi)

theorem forward_smooth (M : ℝ) : (H.forward M).Smooth := by
  let R := H.forward M
  have hd : ∀ p : H.Packet M, ∀ i, L.dep i →
      HasDerivAt (R.bgFn i p) (deriv (R.test p i) (R.height p)).re (R.height p) :=
    fun p i hi => (p.2.1.2.analytic _ (real_mem_window p.2.2.2) i hi).differentiableAt.hasDerivAt.real_of_complex
  refine ⟨Eventually.of_forall fun p => ?_,
    Eventually.of_forall fun p i hi => (hd _ _ hi).differentiableAt, fun i hi => ?_⟩
  · have hu : -H.B p.1-1 < R.height p := (real_mem_window p.2.2.2).1
    exact (eventually_gt_nhds hu).mono fun u hu => p.2.1.2.real (by simpa [window] using hu)
  refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
  rw [Ray.bgD, (hd p i hi).deriv, norm_one, mul_one]
  exact (abs_re_le_norm _).trans (p.2.1.2.rate _ (real_mem_window p.2.2.2) i hi)

theorem forward_window [l.NeBot] {w : H.Packet M → ℝ}
    (hw : Width (H.packets M) w ((H.forward M).D i)) :
    ∀ᶠ p in slab (H.packets M) w, point ((H.forward M).height p.1) p.2 ∈ window (H.B p.1.1) := by
  have hh := hw.zero ((H.forward_smooth M).D_grows i)
  filter_upwards [slab_width, slab_fst.eventually (hh.eventually (gt_mem_nhds one_pos))]
    with p hp hw
  rw [window, mem_ofPred_eq, point_re, point_im]
  exact ⟨(real_mem_window p.1.2.2.2).1,hp.trans_lt hw⟩

theorem forward_controlled [l.NeBot] {w : H.Packet M → ℝ}
    (hw : Width (H.packets M) w ((H.forward M).D i)) :
    (H.forward M).Controlled w i := by
  let R := H.forward M
  have hh : ∀ᶠ p in slab (H.packets M) w, ∀ j, L.dep j →
      DifferentiableAt ℝ (R.B j p.1) p.2 ∧ ‖slope (R.B j) p‖ ≤ M := by
    filter_upwards [H.forward_window hw] with p hp j hj
    have hd := hasDerivAt_point (p.1.2.1.2.analytic _ hp j hj).differentiableAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show slope (R.B j) p = _ from hd.deriv, norm_mul, norm_I, one_mul]
    exact p.1.2.1.2.rate _ hp j hj
  refine ⟨fun j _ hj => hh.mono fun _ hp => (hp j hj).1, fun j _ hj => IsBigO.of_bound M ?_⟩
  filter_upwards [hh] with p hp
  rw [norm_one, mul_one]
  exact (hp j hj).2

/-- Uniformly along the forward ray and in the tests. -/
theorem holomorphic_strip [l.NeBot] (M C : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in m, let a := H.a x; let B := H.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ v, |v| ≤ C / L.rate a b i u →
      point u v ∈ window B ∧ 0 < (L.path a b i (point u v)).re ∧
        ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) (point u v) := by
  let R := H.forward M
  have h := H.forward_smooth M
  have hw := h.width C i
  have hb := H.forward_controlled hw
  have hs := H.forward_window hw
  have ha := h.analytic_slab hw hb (hs.mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hp := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  have hh := H.packets_iff.mp (slab_iff.mp (hs.and (hp.and ha)))
  filter_upwards [hh] with x ha a B b hb u hu v hv
  obtain ⟨hs,hp,ha⟩ := ha b hb u hu v hv
  exact ⟨hs,zero_lt_one.trans_le hp.1,ha⟩

theorem holomorphic_sides [l.NeBot] (M : ℝ) {C A ε : ℝ} (hc : Real.pi/2 < C)
    (ha : 0 ≤ A) (he : 0 < ε) (U : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in m, let a := H.a x; let B := H.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ K ∈ Icc 2 U,
      SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε := by
  have h := H.forward_smooth M
  exact H.packets_iff.mp (h.side_segment hc (H.forward_controlled (h.width C i)) he ha U)

end Horizon
end Hilbert16.Flags.Layout


