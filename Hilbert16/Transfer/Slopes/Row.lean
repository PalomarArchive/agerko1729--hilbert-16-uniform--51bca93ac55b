module

public import Hilbert16.Transfer.Slopes.Leading

@[expose] public section

/-! The leading action and its released, cutoff-independent rows. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Cluster
def cell (j k : ℕ) (x : Point n Y) := Complex.exp (-((P.R.ω*j:ℝ):ℂ) * (P.D.low r x - P.R.K*P.W x)) *
  P.Q x^k * P.admits.packet j k (P.phase x)

def row (j : ℕ) := ∑ k ∈ P.admits.degrees j, P.cell j k
def frequency (j : ℕ) := (j:ℝ)*P.R.ω*P.ρ

lemma cell_eq (x : Point n Y) (hm : P.slope x*P.Q x = P.W x) (j k) :
    P.fullTerm j k x = Complex.exp (-(P.frequency j:ℂ)*x.1 r) * P.cell j k x := by
  have he : -Cluster.value (P.R.charge j 0) (P.slope x)*P.Q x =
      -(P.frequency j:ℂ)*x.1 r - ((P.R.ω*j:ℝ):ℂ) * (P.D.low r x-P.R.K*P.W x) := by
    unfold frequency Cluster.value Residue.Grid.charge
    rw [← hm]
    simp only [Q,View.Clock.high,Nat.cast_zero,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_zero]
    ring
  rw [fullTerm,prefactor,Family.Small.prefactor,he,sub_eq_add_neg,Complex.exp_add,cell,← neg_mul]
  ring

lemma full_eq (x : Point n Y) (hm : P.slope x*P.Q x=P.W x) (N) :
    P.full N x = ∑ j ∈ Finset.range (N+1), Complex.exp (-(P.frequency j:ℂ)*x.1 r) * P.row j x := by
  simp only [full,row,Finset.sum_apply,Finset.mul_sum,P.cell_eq x hm]

variable (h : T.Inputs bg J K ord) (hs : P.Safe A) {edge : Filter (β × ℂ)} (he : T.Border r edge)
include h hs he

theorem extract (d : ℝ) {N : ℕ} (hN : 0 < N) (hv : 16*|d| < P.frequency N) :
    Expansion.Estimate edge (T.re r) (T.eval ord P.value -
      ∑ j ∈ Finset.range (N+1), Expansion.weight (T.Z r) (-P.frequency j) * T.eval ord (P.row j)) d := by
  unfold frequency at hv
  have ht := he.zone
  have hl := (P.leading h hs he N hN).weaken (((T.re_large r 0).eventually_ge_atTop 0).filter_mono ht)
    (show d ≤ P.R.ω*N*P.ρ/16 by linarith [le_abs_self d])
  refine hl.mono ?_
  filter_upwards [(P.ratio_mul h hs).filter_mono ht] with x hx
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,Expansion.weight,Complex.ofReal_neg,Moving.eval,
    P.full_eq _ hx]
  exact le_rfl

end SmallSlope
end Hilbert16.Flags.Layout
