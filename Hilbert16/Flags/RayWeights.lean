module

public import Hilbert16.Flags.PhaseIsolation
public import Hilbert16.Realization.Moving.Zero

@[expose] public section

/-! The phase in a normalization can be specified separately
from the phase defining the geometry of the working band.
On the real ray they must agree eventually. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}


open CauchyGreen
variable {O : Set ℂ} {F G : ℂ → ℂ}

theorem Listed.mul_growth (hh : D.Listed i O F) (h : D.Growth i O G) (hs : far O ≤ far (D.zone i)) :
    D.Listed i O (G*F) := by
  have h₀ := ((far_mem _).mono (D.zone_sector i)).filter_mono hs
  obtain ⟨C,hc,K,hk,hg⟩ := h
  apply hh.mul_log (add_nonneg hc hk)
  filter_upwards [h₀,hg] with z hz hg
  have hv : 0 ≤ L.realPath a b i z.re := le_trans (by norm_num) (D.rates i _ hz.1).large
  exact hg.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hk (D.nonneg hz),mul_nonneg (add_nonneg hc hk) hv]))

theorem Regular.product (h : D.Regular i O F) (ht : D.Regular i O G) (hs : far O ≤ far (D.zone i)) :
    D.Regular i O (F*G) := by
  refine ⟨(h.smooth.and ht.smooth).mono (fun _ h => h.1.mul h.2),?_,
    ((ht.defects.mul_growth h.growth hs).add (h.defects.mul_growth ht.growth hs)).congr ?_⟩
  · obtain ⟨C,hc,K,hk,h⟩ := h.growth
    obtain ⟨C',hc',K',hk',ht⟩ := ht.growth
    refine ⟨C+C',add_nonneg hc hc',K+K',add_nonneg hk hk',?_⟩
    filter_upwards [h,ht] with z h ht
    rw [Pi.mul_apply,norm_mul,add_mul,add_add_add_comm,Real.exp_add]
    exact mul_le_mul h ht (norm_nonneg _) (Real.exp_pos _).le
  filter_upwards [h.smooth,ht.smooth] with z hf hg
  exact (dbar_mul (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)).symm

variable (D)
structure Weights (W : Fin (n+1) → ℂ → ℂ) : Prop where
  ray : ∀ i,∀ᶠ u : ℝ in atTop,W i u = D.Z i u
  regular : ∀ i t ε,ε ∈ Ioc (0:ℝ) 1 → D.Regular i (D.core i ε) (weight (W i) t)

variable {D} {W : Fin (n+1) → ℂ → ℂ} (H : D.Node R)
def Node.withWeight (W : Fin (n+1) → ℂ → ℂ) (t : ℝ) := weight (W H.index) t * H.G

omit [Zero Y] in
theorem Node.real_weight (hW : D.Weights W) (t : ℝ) : ((D.chart R).level H).Normalizes t (H.withWeight W t) := by
  filter_upwards [hW.ray H.index,H.weighted_ray t] with u hu hw
  simpa only [Node.withWeight,Node.weighted,Pi.mul_apply,weight,hu] using hw

omit [Zero Y] in
theorem Node.regular_weight (hW : D.Weights W) (t : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) :
    D.Regular H.index (D.core H.index ε) (H.withWeight W t) :=
  (hW.regular _ t _ he).product (H.regular.restrict (D.core_zone H.index he)) (D.core_zone _ he)


end Hilbert16.Flags.Layout.TestPath
