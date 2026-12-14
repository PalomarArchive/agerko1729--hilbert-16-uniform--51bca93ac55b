module

public import Hilbert16.Flags.ResponseCoordinates
public import Hilbert16.Flags.Segment.Rate

@[expose] public section

/-! Multiplication adds rates, including for real derivatives of
complex-valued amplitudes and their exponential weights. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Response.Orders
open Implicit
variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}
  {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ} {n : ℕ}
  {x z : ι → X} {F G : ι → X → ℂ}

theorem move (h : Orders l U a n x F) (he : x =ᶠ[l] z) : Orders l U a n z F :=
  ⟨(h.smooth.and he).mono fun _ h => h.2 ▸ h.1,
    fun k hk => (h.bound k hk).congr (he.mono fun i h => congrArg (iteratedFDeriv ℝ k (F i)) h)⟩

theorem weaken (h : Orders l U a n x F) (hb : b ≤ a) : Orders l U b n x F :=
  ⟨h.smooth,fun k hk => (h.bound k hk).weaken hb⟩

include hu

theorem sub (h : Orders l U a n x F) (hg : Orders l U a n x G) : Orders l U a n x (F-G) := by
  refine (h.add hu (hg.scale (Rate.const hu (-1:ℂ)))).congr (.of_forall fun i => .of_forall fun w => ?_)
  simp [sub_eq_add_neg]

theorem mul (h : Orders l U a n x F) (hg : Orders l U b n x G) : Orders l U (a+b) n x (F*G) := by
  refine ⟨(h.smooth.and hg.smooth).mono fun i hi => hi.1.mul hi.2,fun k hk c hc => ?_⟩
  let e := (a+b-c)/3
  have he : 0 < e := div_pos (sub_pos.mpr hc) (by norm_num)
  filter_upwards [h.smooth,hg.smooth,h.uniform (sub_lt_self a he),hg.uniform (sub_lt_self b he),
    Rate.const hu ((2:ℝ)^k) _ (neg_lt_zero.mpr he)] with i hi hj hv hw hs
  calc
    _ ≤ (2:ℝ)^k * Real.exp (-(a-e)*U i)*Real.exp (-(b-e)*U i) :=
      Transfer.Gevrey.jet_mul hi hj hk (fun j hj => hv _ (hj.trans hk)) (fun j hj => hw _ (hj.trans hk))
    _ ≤ Real.exp (-(-e)*U i) * Real.exp (-(a-e)*U i) * Real.exp (-(b-e)*U i) := by
      gcongr; exact (le_abs_self _).trans hs
    _ = _ := by rw [← Real.exp_add,← Real.exp_add];congr 1;unfold e;ring

theorem exponential (h : Orders l U 0 n x F) (he : Rate l U a (fun i => Complex.exp (F i (x i)))) :
    Orders l U a n x (fun i => Complex.exp ∘ F i) := by
  let G := F - (fun i _ => F i (x i))
  have hh : Orders l U 0 n x G := h.sub hu (const h.value)
  have hb : Rate l U 0 (fun i => Complex.exp (G i (x i))) := by
    simpa [G] using Rate.const hu (1:ℂ)
  have hc := (const (x:=x) he).mul hu (hh.exp hu hb)
  rw [add_zero] at hc
  refine hc.congr (.of_forall fun i => .of_forall fun w => ?_)
  simp [G,← Complex.exp_add]

end Hilbert16.Flags.Response.Orders
