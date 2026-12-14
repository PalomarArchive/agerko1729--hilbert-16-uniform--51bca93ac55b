module

public import Hilbert16.Transfer.Residue.Select

@[expose] public section

/-! Small-slope expansions and the pole regions for each
fixed coefficient of the actual scalar transfer. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}

structure Small (R : Grid) : Prop where
  rates : L.Generators R.S
  fast : L.Positive (height 0) (2*F.A)

namespace Small
variable {F} {R : Grid} (h : F.Small R) {T H B δ : ℝ} {n : ℕ}
include h

lemma endpoint (hz : R.Zone F.A T c z) (hy : y ∈ J) :
    AnalyticAt ℂ F.endpt ((c,z),y) ∧ ‖F.endpt ((c,z),y)‖ ≤ ∑' w, F.B.weightOf w := by
  have hf := F.cone_analytic (R.open_zone F.A T) (fun _ ht => ⟨T,ht.cone F.B.pos h.rates h.fast⟩)
  have ha := fun w => F.cone_term hy w (hz.cone F.B.pos h.rates h.fast w)
  refine ⟨hf _ ⟨hz,hy⟩,?_⟩
  rw [F.eq_sum]
  exact (F.B.summable.of_norm_bounded ha).hasSum.norm_le_of_bounded F.B.summable.hasSum ha

lemma protect (hc : R.Good c) (hδ : 0 < δ) (hv : δ ≤ |c.im|) (ha : a ∈ R.S)
    (he : ‖value a c‖ ≤ F.A*(n+1)/2) : F.Protected (R.cost F.B.pos n δ) a c :=
  fun w => ⟨hc.safe F.B.pos hδ hv ha he (h.rates.costs w),hc.spread h.rates h.fast w⟩

theorem analytic (hc : R.Good c) (hv : c.im ≠ 0) (ha : s.1 ∈ R.S) (hy : y ∈ J) :
    AnalyticAt ℂ (F.pole s) (c,y) := by
  let δ := |c.im|/2
  have hd : 0 < δ := half_pos (abs_pos.mpr hv)
  have ht := F.B.pos
  obtain ⟨n,hn⟩ := exists_nat_gt (2*‖value s.1 c‖/F.A)
  rw [div_lt_iff₀ ht] at hn
  have he : ‖value s.1 c‖ < F.A*(n+1)/2 := by linarith
  refine analytic_pole (G := R.cost ht n δ) ?_ hy
  filter_upwards [R.open_good.eventually_mem hc,
    continuousAt_const.eventually_lt Complex.continuous_im.continuousAt.abs (half_lt_self (abs_pos.mpr hv)),
    (analytic_value s.1 c).continuousAt.norm.eventually_lt continuousAt_const he] with u hu hi hu'
  exact h.protect hu hd hi.le ha hu'.le

theorem estimate (hz : R.Zone F.A T c z) (hy : y ∈ J) (hδ : 0 < δ) (hv : δ ≤ |c.im|)
    (hn : 2*H+1 ≤ F.A*(n+1)/2) (hb : B*‖c‖ ≤ 1) (he : H*z.re/2 ≤ B*(c*z).re) :
    ‖F.endpt ((c,z),y) - F.keep (R.cut F.B.pos H B) ((c,z),y)‖ ≤
      ((R.cost F.B.pos n δ).constant*∑' w,F.B.weightOf w)*Real.exp (-H*z.re/4) := by
  have hn' := hz.select F.B.pos hδ hv hn hb he h.rates h.fast
  convert residue_estimate hy (hz.cone F.B.pos h.rates h.fast) hn' using 2
  congr 1
  ring

end Small
end Family

lemma Input.small [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ}
    (H : Input L Q p f) {R : Residue.Grid} (hg : L.Generators R.S) (hp : L.Fast Q (height 0) (2*H.A)) :
    H.family.Small R := ⟨hg.raise _ _,hp.raise _ _⟩

end Hilbert16.Transfer.Cluster

