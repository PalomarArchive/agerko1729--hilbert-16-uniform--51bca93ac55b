module

public import Hilbert16.Flags.Drifting.Product

@[expose] public section

/-! Damping estimates for both sides of the band construction. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p q r M K W Y : ℝ}

structure Shield (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (A B U p q r K : ℝ) (i : Fin (n+1)) : Prop where
  inner : L.BandScope a b i B A p
  outer : L.BandScope a b i B A q
  buffer : closedTube (-B) (L.sideLevel a b i A p + thickness (L.velocity a b i)) ⊆ L.bandInner a b i B A q
  scale : L.DensityBound a b i B A q K (Complex.exp ∘ L.path a b i)
  side : L.DensityBound a b i B A q K (L.sideFn a b i A p)
  defect : 0 < r → ∀ z,L.FirstSector a b B 2 i z → 0 ≤ (L.sideFn a b i A q z).re →
    ∀ j ≤ i,L.Damped a b A B U (r/2) i z (dbar (L.path a b j) z)

theorem Fixed.drift_shield [l.NeBot] (H : L.Fixed M)
    (hA : M ≤ A) (hp : 2 ≤ p) (hq : p < q) (hU : q ≤ U) (hW : 2 ≤ W)
    (hr : 0 < r) (hK : 0 < K) (i : Fin (n+1)) :
    ∀ᶠ a in l,∀ b,L.Drifting a b (B+1) W Y → L.DriftDecay a b A (B+1) U q r →
      L.Shield a b A B U p q r K i := by
  obtain ⟨k,hk⟩ := L.drift_profile (A := A) i (B+1) W Y hW (by linarith : 0 ≤ p) (by linarith : 0 ≤ q)
  have hk' : (k:ℝ) ≤ productCost k := by unfold productCost; linarith [Nat.cast_nonneg (α := ℝ) k]
  have he := H.drift_reserve (B := B+1) (Y := Y) hA (hp.trans (hq.le.trans hU)) hW hr
    ((Nat.cast_nonneg k).trans hk') i
  obtain ⟨C,hC,hmask⟩ := L.mask_bound
  let R := L.driftRay (B+1) W Y
  have hl := L.driftPackets_iff.mp (((R.grows i).1.eventually_ge_atTop (max 2 (C/K))).and (R.slow_floor i))
  have ha := H.pos.le.trans hA
  filter_upwards [L.drift_scope i B W Y U hW ha,L.drift_buffer i B W Y hW ha hp hq,he,hk,hl]
    with a hg hb he hk hl b hh hd
  have hi := hg b hh p ⟨hp,hq.le.trans hU⟩
  have ho := hg b hh q ⟨hp.trans hq.le,hU⟩
  have hb := hi.thick_inner (by norm_num : (1:ℝ)<8) (hb b hh)
  have hl' (u) (hu : -(B+1) ≤ u) : max (max 2 (C/K)) u ≤ L.realPath a b i u := by
    obtain ⟨hg,he⟩ := hl b hh u hu
    refine max_le hg ?_
    exact (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u]).trans he
  have hf := mask_product hK hC ho hd (he b hh) (hk b hh) hl' (hmask ho)
  refine ⟨hi,ho,hb,hf (.inr none),hf (.inr (some true)),?_⟩
  intro _ z hz hs j hj
  have hz' : L.FirstSector a b (B+1) 2 i z := ⟨by linarith [hz.1],hz.2⟩
  have hm := hk b hh z ⟨hz'.1,(le_div_iff₀ (ho.interval _ hz'.1).turn.rate).mpr hz.2.1⟩
  have hx : 0 ≤ L.realPath a b i z.re := le_trans (by norm_num : (0:ℝ)≤2)
    ((le_max_left 2 _).trans ((le_max_left _ _).trans (hl' _ hz'.1)))
  exact (hm.survives hd (he b hh) hk' hz' hs hx (.inl ⟨j,hj⟩)).1.backstep hz.1
end Hilbert16.Flags.Layout
