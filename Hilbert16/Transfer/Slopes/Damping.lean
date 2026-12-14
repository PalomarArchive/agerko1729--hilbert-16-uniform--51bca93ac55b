module

public import Hilbert16.Transfer.Slopes.Packet

@[expose] public section

/-! The first slow release when its index dominates the
slope index. Coefficients are independent of the cutoff. -/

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
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable {q : Fin (n+1)} {a b : ℕ}


def pieceAt (t q : Fin (n+1)) (a b j : ℕ) (x : Point n Y) :=
  P.admits.piece a b j (P.slopeAt t q x,x.2)
def slowWeight (j : ℕ) (x : Point n Y) := Complex.exp (-((P.R.ω*j:ℝ):ℂ)*P.E.low P.s x)
def slowTerm (t q : Fin (n+1)) (a b j : ℕ) := P.slowWeight j*P.pieceAt t q a b j
def slowFreq (j : ℕ) := (j:ℝ)*P.R.ω*P.σ

lemma slow_eq (t q : Fin (n+1)) (a b j : ℕ) (x : Point n Y) :
    Complex.exp (-(P.slowFreq j:ℂ)*x.1 P.s)*P.slowTerm t q a b j x =
      P.admits.entry a b j ((P.slopeAt t q x,P.admits.damping (P.W x)),x.2) := by
  simp only [slowTerm,Pi.mul_apply,slowWeight,pieceAt,Cluster.Family.Small.entry,
    Cluster.Family.Small.damping,← Complex.exp_nat_mul,← mul_assoc,← Complex.exp_add]
  rw [mul_comm]
  congr 2
  simp only [W,View.Clock.high,slowFreq,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord) (hs : P.Prepared A)
  (hk : t ≤ P.s) (hq : q ≤ P.s)
include ht h hs hk hq

theorem Saturated.slow_extract (a b : ℕ) {edge : Filter (β × ℂ)} (he : T.Border P.s edge) (d : ℝ)
    {N : ℕ} (hN : 4*(|d|+1) < P.slowFreq N) : Expansion.Estimate edge (T.re P.s)
      (T.eval ord (P.packetAt t q a b) -
        ∑ j ∈ Finset.range N,Expansion.weight (T.Z P.s) (-P.slowFreq j)*T.eval ord (P.slowTerm t q a b j)) d := by
  refine ⟨0,?_⟩
  have hv := he.annulus
  have hu := he.zone
  have hw := ht.factor_small h hk P.lt (ht.unitAt h hs P.lt hq) (P.admits.count a)
  filter_upwards [(ht.packetReserve h hs hk P.lt le_rfl hq (P.admits.count a)).filter_mono hv,
    he.small ((PoleSmall.const 2).mul hw) one_pos,(slow_lower h hs le_rfl).filter_mono hv,
    ((T.re_large P.s 0).eventually_ge_atTop 0).filter_mono hu,(h.band.higher (Fin.zero_le _)).mem.filter_mono hu]
    with x hx hb hs' h₀ hy
  have hp := hx.tail (h.subset hy) (P.admits.count_ok a) b N
  have hc := (le_abs_self _).trans hb
  have hh (j : ℕ) : (Expansion.weight (T.Z P.s) (-P.slowFreq j)*T.eval ord (P.slowTerm t q a b j)) x =
      P.admits.entry a b j ((T.eval ord (P.slopeAt t q) x,P.admits.damping (T.eval ord P.W x)),ord x) := by
    rw [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg]
    exact P.slow_eq t q a b j (T.point ord x)
  simp only [Pi.sub_apply,Finset.sum_apply,hh]
  refine hp.trans ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold slowFreq at hN
  have hf : 0 ≤ (N:ℝ)*P.R.ω := mul_nonneg (Nat.cast_nonneg _) P.R.pos.le
  linarith only [mul_le_mul_of_nonneg_left hs' hf,mul_le_mul_of_nonneg_right hN.le h₀,
    mul_le_mul_of_nonneg_right (le_abs_self d) h₀]

end SmallSlope
end Hilbert16.Flags.Layout
