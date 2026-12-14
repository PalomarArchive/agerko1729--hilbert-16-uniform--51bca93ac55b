module

public import Hilbert16.Flags.SeamCurve

@[expose] public section

/-! Mixed derivatives of the sampled trial equal the jets
of the ordinary directional derivatives with the scalar
trial held frozen. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)

def along (v : ι→ℝ) (g : ℂ→Y) (z : V) := displace v (arc g z.1,z.2)
def trial (v : ι→ℝ) (g : ℂ→Y) (H : E → ℂ) := H ∘ along v g

variable {g : ℂ→ι→ℂ} {z : V} {H : ℂ × (ι→ℂ) → ℂ}

lemma along_analytic (hg : AnalyticAt ℂ g z.1) : AnalyticAt ℂ (along v g) z :=
  (move_analytic _).comp ((analyticAt_fst.prod (hg.comp analyticAt_fst)).prod analyticAt_snd)

lemma slot_analytic {w : E} (h : AnalyticAt ℂ H w) (j : ℕ) : AnalyticAt ℂ ((partialSlot v)^[j] H) w := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ((ContinuousLinearMap.apply ℂ ℂ (direction v)).analyticAt _).comp ih.fderiv

lemma trial_deriv (hg : AnalyticAt ℂ g z.1) (h : AnalyticAt ℂ H (along v g z)) :
    dy (trial v g H) z = partialSlot v H (along v g z) := by
  have ht : AnalyticAt ℂ (trial v g H) z := h.comp (along_analytic hg)
  exact (vertical_eq ht).symm.trans (vertical_trial h)

lemma trial_jet (hg : AnalyticAt ℂ g z.1) (h : AnalyticAt ℂ H (along v g z)) (j : ℕ) :
    mix (trial v g H) 0 j =ᶠ[𝓝 z] trial v g ((partialSlot v)^[j] H) := by
  induction j with
  | zero => exact .rfl
  | succ j ih =>
    have hu := (along_analytic (v:=v) hg).continuousAt.tendsto
    filter_upwards [eventually_eventually_nhds.mpr ih,(continuous_fst.tendsto _).eventually hg.eventually_analyticAt,
       hu.eventually h.eventually_analyticAt] with w he hg h
    have he' : mix (trial v g H) 0 j =ᶠ[𝓝 w] trial v g ((partialSlot v)^[j] H) := he
    rw [iterate_succ_apply']
    exact (DFunLike.congr_fun he'.fderiv_eq _).trans (trial_deriv hg (slot_analytic h j))

omit [Fintype ι] in
lemma along_shift (w : ℂ) (t : β→ℝ) (x : β) :
    along v (φ x) (w,(t x:ℂ)) = arc (shiftArc v φ t x) w := by
  simp [along,displace,arc,direction,shiftArc,Prod.smul_mk,Prod.mk_add_mk]

structure Senses (e : Filter (α × ℝ)) (y v : ι→ℝ) (F : α→E→ℂ) (N : ℕ) : Prop where
  regular : RealField e y F
  orders : ∀ j ≤ N,∃ c,Observes e y (slot v F j) c (N-j)

variable (hs : Senses e y v F N) (ha : Tendsto (fun x => (a x,u x)) m e) (h : Curves m u φ y N)
  {t : β→ℝ} {r : β→ℂ→ℂ} (ht : Tendsto t m (𝓝 0)) (hr : ∀ᶠ x in m,r x (u x) = t x)
include hs ha h ht hr
local notation "H₀" => (fun x => trial v (φ x) (F (a x)))

theorem Senses.slow : SlowThrough m z₀ r H₀ N := by
  have he := h.shift (v:=v) ht
  have hh : ∀ᶠ x in m,AnalyticAt ℂ (F (a x)) (along v (φ x) (u x, r x (u x))) := by
    filter_upwards [hr,(he.reaches ha).eventually hs.regular,he.enter (a:=a)] with x hr hx hv
    rw [hr,along_shift,←hv]
    exact hx.1
  refine SlowThrough.of_slices ?_ ?_
  · filter_upwards [hh,h.regular] with x hh hp
    exact hh.comp (along_analytic hp.1)
  intro j hj
  obtain ⟨c,hc⟩ := hs.orders j hj
  refine ⟨c,(hc ha (he.weaken (Nat.sub_le ..))).congr ?_⟩
  filter_upwards [hh,h.regular,hr] with x hh hp hr
  have hq := trial_jet hp.1 hh j
  have hz : Tendsto (fun w : ℂ => (w,r x (u x))) (𝓝 (u x:ℂ)) (𝓝 ((u x:ℂ),r x (u x))) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hz.eventually hq] with w hw
  change _ = mix _ 0 j (w,r x (u x))
  rw [hw,trial,comp_apply,hr,along_shift]
  rfl

end Hilbert16.Flags.RealProfile


