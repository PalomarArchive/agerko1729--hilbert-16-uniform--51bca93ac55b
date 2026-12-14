module

public import Hilbert16.Flags.Drifting.Shield

@[expose] public section

/-! Constructing both Cauchy-Green adjustments for a
nonholomorphic flag path. -/

noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p q r K : ℝ}

def AdjustmentCost (B K : ℝ) : Prop := (2+1/Real.pi)*(2*K)*Real.exp (B+1) ≤ 1/4

theorem BandScope.adjust {F : ℂ → ℂ} (h : L.BandScope a b i B A q)
    (hK : 0 ≤ K) (hs : AdjustmentCost B K)
    (hf : ∀ z ∈ L.bandOuter a b i B, ContDiffAt ℝ 2 F z)
    (hg : ∀ z ∈ L.bandOuter a b i B,F (conj z) = conj (F z))
    (he : L.DensityBound a b i B A q K F) :
    Nonempty (Adjustment (L.bandOuter a b i B) (L.bandInner a b i B A q) 1 F (1/4)) := by
  have ho := h.geometry le_rfl
  have hΩ : ∀ z ∈ L.bandOuter a b i B, -(B+1) < z.re ∧ |z.im| < 1/2 :=
    fun z hz => ⟨by linarith [hz.1],ho.env_width z hz⟩
  obtain ⟨P,_⟩ := adjustment_of_defects (n := 1) (δ := 1/4) zero_le_one hK
    ho.env_open h.inner_open (fun _ hz => hz.1) hΩ
    (fun z hz => (hf z hz).contDiffWithinAt) h.mask_smooth h.mask_support
    (fun _ hz => BandScope.mask_one hz) h.mask_symm hg he (by simpa only [AdjustmentCost,pow_one,neg_neg] using hs)
  exact ⟨P⟩

structure DriftBand (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (A B p q : ℝ) (P : Band) : Prop where
  log : P.f = L.path a b i
  side : P.L = L.sideFn a b i A p
  outer : P.O = envelope (-B) (L.rate a b i)
  inner : P.D = L.bandInner a b i B A q
  left : P.b = -B
  level : P.v = L.sideLevel a b i A p
  sector : ∀ z ∈ P.W,L.FirstSector a b B 2 i z
  buffer : ∀ z ∈ P.W,0 ≤ (L.sideFn a b i A q z).re

theorem Shield.band (h : L.Shield a b A B U p q r K i)
    (hK : 0 ≤ K) (hs : AdjustmentCost B K) :
    ∃ P,L.DriftBand a b i A B p q P := by
  have hg := h.inner.geometry le_rfl
  obtain ⟨X⟩ := h.outer.adjust hK hs (fun z hz => (hg.hf z hz).cexp)
    (fun z hz => by rw [(hg.sym z hz).1,exp_conj]) h.scale
  obtain ⟨Y⟩ := h.outer.adjust hK hs hg.hL (fun z hz => (hg.sym z hz).2) h.side
  have hi := h.inner.geometry (m := 1) (by omega)
  let P := hi.band le_rfl hi.env_open h.outer.inner_open (fun _ hz => hz.1)
    Subset.rfl BandGeometry.env_sym h.buffer ⟨by norm_num,le_rfl⟩ X Y
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro z hz
    obtain ⟨ho,ha,_⟩ := hi.thick_sector (hi.widen le_rfl hz)
    have hr := (hi.segment _ hz.1).turn.rate
    exact ⟨hz.1,(le_div_iff₀ hr).mp ho.2.le,ha⟩
  intro z hz
  exact zero_le_one.trans (h.buffer (hi.widen le_rfl hz)).2.2.le

end Hilbert16.Flags.Layout
