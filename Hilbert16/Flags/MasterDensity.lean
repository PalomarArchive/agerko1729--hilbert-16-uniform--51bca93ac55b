module

public import Hilbert16.Flags.Drifting.Dynamic
public import Hilbert16.Flags.TargetShape

@[expose] public section

/-! Cauchy-Green adjustment of the geometry requires a
finite exponential rate in the logarithm on the side. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p q r : ℝ} {k : ℕ}


def ThinDrift (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (A B q C : ℝ) : Prop :=
  ∀ i z,z ∈ L.targetZone a b A B q i → L.baseJet b i z ≤ Real.exp (-(C*L.realPath a b i z.re))

lemma JetProfile.thin (h : L.JetProfile a b i A p q k z) {C : ℝ}
    (hd : L.ThinDrift a b A B q C) (hz : z ∈ L.targetZone a b A B q i)
    (hk : k+productCost k ≤ C) (ht : 0 ≤ L.realPath a b i z.re)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    jetNorm (dbar (L.objectAt a b i A p q o)) z ≤ Real.exp (-(productCost k*L.realPath a b i z.re)) := by
  refine (h o).error.trans ((mul_le_mul_of_nonneg_left (hd i z hz) (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk ht]

lemma thin_product {D K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (h : L.BandScope a b i B A q)
    (hd : L.ThinDrift a b A (B+1) q D) (hk : k+productCost k ≤ D)
    (hprof : ∀ z ∈ L.angularStrip a b i (B+1) 2,L.JetProfile a b i A p q k z)
    (hlarge : ∀ u, -(B+1) ≤ u → max (max 2 (C/K)) u ≤ L.realPath a b i u)
    (hm : ∀ z ∈ L.bandOuter a b i B, ∀ H : ℝ, 2 ≤ H → jetNorm (L.sideFn a b i A q) z ≤ H →
      ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ C*H^2)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    L.DensityBound a b i B A q K (L.objectAt a b i A p q o) := by
  intro z hz
  let F := L.objectAt a b i A p q o
  let x := L.realPath a b i z.re
  let t := Real.exp x
  rcases lt_or_ge (L.flank a b i A q z) 0 with hs|hs
  · refine ⟨0,jetNorm (dbar F) z,by rw [zero_mul]; positivity,?_,iterated_le_jetNorm _ _⟩
    intro j _
    rw [((h.mask_vanish hz hs).iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  have hz' := envelope_closed hz
  have hv : L.FirstSector a b (B+1) 2 i z :=
    ⟨hz'.1,(le_div_iff₀ (h.interval _ hz'.1).turn.rate).mp hz'.2,(h.sector hz' hs).1.le⟩
  obtain ⟨hh,hu⟩ := max_le_iff.mp (hlarge _ hv.1)
  obtain ⟨ht,hc⟩ := max_le_iff.mp hh
  have he : x ≤ t := by linarith [Real.add_one_le_exp x]
  have ht' := ht.trans he
  have hh := hprof _ hz'
  have hp := hh.thin hd ⟨hv,hs⟩ hk (by linarith) o
  have hb : jetNorm (L.sideFn a b i A q) z ≤ t^(k+1) :=
    (hh (.inr (some false))).regular.trans (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨C*(t^(k+1))^2,jetNorm (dbar F) z,?_,
    hm z hz _ (ht'.trans (le_self_pow₀ (by linarith) (by omega))) hb,iterated_le_jetNorm _ _⟩
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (absorb_product hK (hc.trans he) hu k)


variable {M W Y K : ℝ}

theorem Fixed.master_density [l.NeBot] (H : L.Fixed M)
    (hA : M ≤ A) (hp : 2 ≤ p) (hq : p < q) (hU : q ≤ U) (hW : 2 ≤ W)
    (hK : 0 < K) (i : Fin (n+1)) :
    ∀ᶠ D in atTop,∀ᶠ a in l,∀ b,L.Drifting a b (B+1) W Y → L.ThinDrift a b A (B+1) q D →
      L.BandScope a b i B A p ∧ L.BandScope a b i B A q ∧
      closedTube (-B) (L.sideLevel a b i A p + thickness (L.velocity a b i)) ⊆ L.bandInner a b i B A q ∧
      L.DensityBound a b i B A q K (Complex.exp ∘ L.path a b i) ∧
      L.DensityBound a b i B A q K (L.sideFn a b i A p) := by
  obtain ⟨k,hk⟩ := L.drift_profile (A := A) i (B+1) W Y hW (by linarith : 0 ≤ p) (by linarith : 0 ≤ q)
  filter_upwards [eventually_ge_atTop ((k:ℝ)+productCost k)] with D hD
  obtain ⟨C,hC,hmask⟩ := L.mask_bound
  let R := L.driftRay (B+1) W Y
  have hl := L.driftPackets_iff.mp (((R.grows i).1.eventually_ge_atTop (max 2 (C/K))).and (R.slow_floor i))
  have ha := H.pos.le.trans hA
  filter_upwards [L.drift_scope i B W Y U hW ha,L.drift_buffer i B W Y hW ha hp hq,hk,hl]
    with a hg hb hk hl b hh hd
  have hi := hg b hh p ⟨hp,hq.le.trans hU⟩
  have ho := hg b hh q ⟨hp.trans hq.le,hU⟩
  have hb := hi.thick_inner (by norm_num : (1:ℝ)<8) (hb b hh)
  have hl' (u) (hu : -(B+1) ≤ u) : max (max 2 (C/K)) u ≤ L.realPath a b i u := by
    obtain ⟨hg,he⟩ := hl b hh u hu
    refine max_le hg ?_
    exact (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u]).trans he
  have hf := thin_product hK hC ho hd hD (hk b hh) hl' (hmask ho)
  exact ⟨hi,ho,hb,hf (.inr none),hf (.inr (some true))⟩

end Hilbert16.Flags.Layout

