module

public import Hilbert16.Flags.BandLanding

@[expose] public section

/-! On buffered sectors the crude width bound is
strict. The independent free paths are holomorphic. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {bg : Fin (n+1) → Y → ℂ} {a : α} {i : Fin (n+1)}

lemma joint_path_comp (ψ : ℂ → Y) :
    L.path a (fun j => bg j ∘ ψ) i = fun z => L.jointPath a bg i (z,ψ z) :=
  funext fun _ => (L.jointPath_at (fun _ _ => rfl) _).symm

def Tight (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  |z.im| * L.rate a b i z.re < 2 ∧ |(L.path a b i z).im| < Real.pi/2 ∧
    ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a (fun _ _ => 0) j) z

lemma Tight.core {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {ε : ℝ}
    (h : L.Tight a b i z) (hu : -B < z.re) (hm : ε < L.rate a b i z.re*L.cosine a b i z)
    (hr : ContinuousAt (L.rate a b i) z.re) (hp : ContinuousAt (L.path a b i) z) :
    L.targetCore a b B i ε ∈ 𝓝 z := by
  have hs := hr.comp continuous_re.continuousAt
  have hi := continuous_im.continuousAt.comp hp
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hu),
      (continuous_im.continuousAt.abs.mul hs).eventually (gt_mem_nhds h.1),
      hi.abs.eventually (gt_mem_nhds h.2.1),
      (hs.mul (Real.continuous_cos.continuousAt.comp hi)).eventually (lt_mem_nhds hm)] with w hu hs hi hm
  exact ⟨⟨hu.le,hs.le,hi.le⟩,hm.le⟩

namespace TargetFamily
variable {P : L.TargetFamily m B (Y := Y)} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {K : Set Y} (h : P.Attains bg K)
include h

theorem Attains.tight {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    ∀ᶠ x in m,L.Tight (P.anchor x) (P.background x) i (P.place x) := by
  obtain ⟨M,hm⟩ := h.control B
  let δ := (2-Real.pi/2)/4
  have hd : 0 < δ := by unfold δ; linarith [Real.pi_lt_four]
  have hf := h.forward_bounds (hc.mono fun _ hx => hx.1.2.1)
  obtain ⟨k,_,hk⟩ := P.front_estimate M 2 0 (le_refl i)
  filter_upwards [hm,h.rates,h.matchAt,(hk δ hd),P.front_strip M 2 i,hc,
    (hf.grows i).eventually_gt_atTop 0] with x hm hr he hk ha hc hu
  have hs : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (h.test x) i (P.place x).re := by
    rw [hr,le_div_iff₀ hu]
    exact hc.1.2.1
  have hv := (hk _ hm ⟨hc.1.1,hs⟩).phase_error
  rw [he.1.path,hr] at hv
  let s := (P.path i x).im
  let t := (P.place x).im * P.speed i x
  have ht : |t| = |(P.place x).im| * P.speed i x := by unfold t; rw [abs_mul,abs_of_pos hu]
  have hv' : |t|-|s| ≤ δ*2 := by
    rw [abs_sub_comm] at hv
    exact (abs_sub_abs_le_abs_sub t s).trans (hv.trans (mul_le_mul_of_nonneg_left hc.1.2.1 hd.le))
  have hq : |s| < Real.pi/2 := by
    refine lt_of_le_of_ne hc.1.2.2 ?_
    intro he
    have hw : ε ≤ P.speed i x * Real.cos s := hc.2
    rw [← Real.cos_abs,he,Real.cos_pi_div_two,mul_zero] at hw
    exact hε.not_ge hw
  refine ⟨?_,hq,fun j hj hj' => ?_⟩
  · change |(P.place x).im| * P.speed i x < 2
    rw [← ht];unfold δ at hv';linarith [Real.pi_lt_four]
  have hh := (ha _ hm hc.1.1 _ hs).2.2 _ hj
  have he : L.path (P.anchor x) (h.test x) j = L.path (P.anchor x) (fun _ _ => 0) j :=
    funext fun z => L.free_path_independent _ _ _ z hj'
  rwa [point_re_im,he] at hh

end TargetFamily
end Hilbert16.Flags.Layout
