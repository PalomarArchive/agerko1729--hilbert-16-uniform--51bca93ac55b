module

public import Hilbert16.Interior.TwoRates

@[expose] public section

/-! # The logarithmic-annulus graph and the centred scalar field -/

namespace Hilbert16.Interior.TwoClock

open Dulac Set Filter Function Assembly
open scoped Topology

noncomputable section

abbrev Info (Q : Type) (m n : ℕ) := Ordinary Q m × Amplitudes n × ℝ

namespace Cone

variable {m n : ℕ} {Q : Type} (C : Cone m n) (f : KernelArg (Ordinary Q m) n → ℝ)

def coeff (w : Info Q m n × Plane) : Input Q m n :=
  let a := w.1
  let k := a.2.2
  let L := w.2.2-w.2.1
  ((a.1.1,C.slow.coeff a.1.2 k w.2),C.fast.coeff a.2.1 k w.2,L,k*L)

def velocity (a : Info Q m n) (t z : ℝ) :=
  let u := (a.1.1,C.slow.physical a.1.2 a.2.2 t)
  f (u,C.fast.physical a.2.1 a.2.2 t,z)-f (u,0,z)

theorem field_eq (a : Info Q m n) (u v s z : ℝ) :
    C.kernel.field f (C.coeff (a,u,v),s,z) = (v-u)*C.velocity f a (u+(v-u)*s) z := by
  simp only [Residual.field,kernel,coeff,velocity,Rates.identity,zero_mul,sub_zero]

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem analytic_coeff (w : Info Q m n × Plane) : AnalyticAt ℝ C.coeff w := by
  have hx : AnalyticAt ℝ (fun q : Info Q m n × Plane => q.1.1) w := analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun q : Info Q m n × Plane => q.1.2) w := analyticAt_snd.comp analyticAt_fst
  have hk := analyticAt_snd.comp hy
  have hL : AnalyticAt ℝ (fun q : Info Q m n × Plane => q.2.2-q.2.1) w :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  have ha := C.slow.analytic_coeff (analyticAt_snd.comp hx) analyticAt_snd hk
  have hb := C.fast.analytic_coeff (analyticAt_fst.comp hy) analyticAt_snd hk
  exact ((analyticAt_fst.comp hx).prod ha).prod (hb.prod (hL.prod (hk.mul hL)))

end Cone
end
end Hilbert16.Interior.TwoClock
