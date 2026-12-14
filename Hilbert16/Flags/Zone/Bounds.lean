module

public import Hilbert16.Flags.Zone.Reserve

@[expose] public section

/-! Side reserves depend only on the reached real jet and target
values. They pass to a moving, possibly nonholomorphic trial. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {e : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A p q : ℝ} {i : Fin (n+1)} {d : ℕ} (P : L.TargetFamily m B (Y := Y))

def side (i : Fin (n+1)) (A q : ℝ) (x : β) :=
  L.sideFn (P.anchor x) (P.background x) i A q (P.place x)

structure ZoneBounds (i : Fin (n+1)) (A p q : ℝ) (d : ℕ) : Prop where
  forward : P.ForwardBounds i
  width : ∀ᶠ x in m, |(P.place x).im| * P.speed i x < 2
  angle : ∀ᶠ x in m, |(P.path i x).im| ≤ Real.pi/2
  large : ∀ᶠ x in m, 2 ≤ (P.path i x).re
  amplitude : ∀ j ≤ i, (Complex.exp ∘ P.path j) =O[m] P.weight i
  cosine : ∀ᶠ x in m, zoneReserve p q d ≤ Real.cos (P.path i x).im * P.speed i x^(d+1)
  reserve : ∀ᶠ x in m, zoneReserve p q d * P.weight i x ≤ (P.side i A q x).re * P.speed i x^(d+1)

variable {P}
lemma ZoneBounds.reindex (h : P.ZoneBounds i A p q d) {π : γ → β} (hπ : Tendsto π e m) :
    (P.reindex hπ).ZoneBounds i A p q d :=
  ⟨h.forward.reindex hπ,hπ.eventually h.width,hπ.eventually h.angle,hπ.eventually h.large,
    fun j hj => (h.amplitude j hj).comp_tendsto hπ,hπ.eventually h.cosine,hπ.eventually h.reserve⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y} (h : P.Attains bg K)
include h

lemma Attains.weight_mono {j} (hj : j ≤ i) : P.weight j =O[m] P.weight i := by
  rcases hj.eq_or_lt with rfl|hj
  · exact isBigO_refl _ _
  obtain ⟨M,hm⟩ := h.control B
  have hh := P.front_packets ((((P.front.forward_smooth M).rates i).gaps j hj).grows.eventually_ge_atTop 0)
  refine IsBigO.of_bound' ?_
  filter_upwards [hh,hm,P.lower,h.matchAt] with x ha hb hu he
  simp only [weight, Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,← he.1.ray]
  exact sub_nonneg.mp (ha _ hb hu)

theorem Attains.zone_bounds (ha : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    P.ZoneBounds i A p q d := by
  have hf := h.forward_bounds (hc.mono fun _ hh => hh.1.2.1)
  obtain ⟨M,hm⟩ := h.control B
  have hs := P.front.forward_smooth M
  have hw := hs.width 2 i
  have hx := hs.zone_reserve hw (P.front.forward_controlled hw) ha hp hq hd
  have hh := P.front_packets (slab_iff.mp (eventually_inf_principal.mp hx))
  have hv : ∀ᶠ x in m, |(P.place x).im| * P.speed i x < 2 ∧ 2 ≤ (P.path i x).re ∧
      zoneReserve p q d ≤ Real.cos (P.path i x).im * P.speed i x^(d+1) ∧
      zoneReserve p q d * P.weight i x ≤ (P.side i A q x).re * P.speed i x^(d+1) := by
    filter_upwards [hh,hm,h.rates,h.matchAt,hc,(hf.grows i).eventually_gt_atTop 0]
      with x hh hm hr he hc hi
    let a := P.anchor x
    let z := P.place x
    let b := h.test x
    have hy : |z.im| ≤ 2 / L.rate a b i z.re := by
      rw [hr,le_div_iff₀ hi]; exact hc.1.2.1
    have ht := hh b hm hc.1.1 z.im hy
    let v := Flags.point z.re z.im
    change |(L.path a b i v).im| ≤ Real.pi/2 → 0 ≤ (L.sideFn a b i A p v).re →
      |z.im| * L.rate a b i z.re < 2 ∧ 2 ≤ (L.path a b i v).re ∧
      zoneReserve p q d ≤ Real.cos (L.path a b i v).im * L.rate a b i z.re^(d+1) ∧
      zoneReserve p q d * Real.exp (L.realPath a b i z.re) ≤
        (L.sideFn a b i A q v).re * L.rate a b i z.re^(d+1) at ht
    simp only [v,point_re_im,a,b,z,hr,he.1.path,he.1.side,he.1.ray] at ht
    exact ht hc.1.2.2 hc.2
  exact ⟨hf,hv.mono fun _ hh => hh.1,hc.mono fun _ hh => hh.1.2.2,hv.mono fun _ hh => hh.2.1,
    fun j hj => (hf.size j hj).trans (h.weight_mono hj),
    hv.mono fun _ hh => hh.2.2.1,hv.mono fun _ hh => hh.2.2.2⟩
end Hilbert16.Flags.Layout.TargetFamily
