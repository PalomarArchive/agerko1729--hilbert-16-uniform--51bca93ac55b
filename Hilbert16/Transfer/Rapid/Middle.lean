module

public import Hilbert16.Transfer.Rapid.Base

@[expose] public section

/-! Pulled-back rapid packets on the meromorphic side of
the turn. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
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

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}

def rapidAt (S : Scheme F' P.R.ω) (t q : Fin (n+1)) (a : ℕ) (x : Point n Y) :=
  S.packet a (P.slopeAt t q x,P.baseAt x)

variable {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t) (hk : t ≤ i) (hi : i < r) (hv : P.s ≤ i) (hq : q ≤ i)

include hi in
omit [m.NeBot] in
lemma rapid_price (a : ℕ) : T.PoleSmall i (fun x => Cluster.Rapid.rate P.R.ω (T.breadth t x/128) a) := by
  let u := Cluster.Rapid.base P.R.ω a
  have hh : T.PoleSmall i (fun x => u/(T.breadth t x/128)) := by
    refine ((PoleSmall.const (128*u)).mul PoleSmall.inverse_height).mono ?_
    filter_upwards [T.breadth_pos hi 0 t,(T.speed_large t 0 _).eventually_ge_atTop 1] with x hx hy
    have hw : 0 < |x.2.im| := pos_of_mul_pos_left hx (zero_le_one.trans hy)
    have hb : |x.2.im| ≤ T.breadth t x := le_mul_of_one_le_right hw.le hy
    change |u/(T.breadth t x/128)| ≤ |128*u * |x.2.im|⁻¹|
    rw [div_div_eq_mul_div,mul_comm u,← div_eq_mul_inv,abs_div,abs_div,abs_of_pos hx,abs_of_pos hw]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hw hb
  exact hh.pow _

include S ht hk hi hv hq

lemma Saturated.rapid_validAt [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (a : ℕ) : P.Valid i (P.rapidAt S t q a) := by
  intro β m _ A B U p T ord K h hs
  have hu := ht.slope_hol h hs.1 hi ((L.child_lt ht.dep).le.trans hk) hq
  have he := ht.rapid_reserve S h hs.1 hk hi hv hq a
  have hm := (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)
  have hh : T.AnnularHol ord i (P.rapidAt S t q a) := by
    filter_upwards [hu,he,hm,base_hol h hs.1 hv] with x hu he hm hw
    have hg := S.packet_hol (he.mem (h.subset hm))
    simp only [Scheme.phase,inv_inv] at hg
    exact hg.comp_of_eq (hu.prod hw) rfl
  have hg : T.PoleSmall i (fun x => ‖T.eval ord (P.rapidAt S t q a) x‖) := by
    refine (((rapid_price (P := P) (t := t) hi a).mul (PoleSmall.const (∑' w,F'.B.weightOf w))).mul (PoleSmall.const 2)).mono ?_
    filter_upwards [he,hm] with x he hm
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    have hx := (S.powers (he.mem (h.subset hm)) le_rfl).price
    simp only [Scheme.phase,inv_inv] at hx
    exact hx
  exact ⟨hh.regular h.band (hi.trans_le (Fin.le_last _)) (hg.growth (.of_forall fun _ => le_rfl)),hh.joint,hg⟩

lemma Saturated.rapid_limitAt (ha : a=0) : P.Converges i (P.rapidAt S t q a) S.origin := by
  subst a
  intro β m _ A B U p T ord K h hs k hk' y hy ho
  have he := ht.rapid_reserve S h hs.1 hk hi hv hq 0
  have hc := spin_small h hk (ht.unitAt h hs.1 hi hq)
  exact S.packet_limit (h.subset hy) ho (hc.mono_left hk') ((slow_large h hs.1 hv).mono_left hk')
    ((he.filter_mono hk').mono fun _ hx => ⟨_,hx⟩)

omit hv in
lemma Saturated.rapid_profile [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hB : P.Window t C) (a j k : ℕ) :
    P.Supports (P.pull t q (S.piece a j k)) i.isLt (a=0∧j=0∧k=0) S.origin := by
  let H := S.profile P.R a j k
  by_cases hz : a=0∧j=0∧k=0
  swap
  · exact (ht.supports_profile hB hk hi hq H (o := False) False.elim).produces.supports hz
  obtain ⟨rfl,rfl,rfl⟩ := hz
  refine ht.supports_profile hB hk hi hq H ?_
  intro _ i hk hi q hq β m _ A B U p T ord K h hs k hk' y hy ho
  have hc := spin_small h hk (ht.unitAt h hs.1 hi hq)
  refine S.piece_limit (h.subset hy) ho (hc.mono_left hk') ?_
  filter_upwards [(ht.pieceMargin h hs.1 hk hi hq).filter_mono hk'] with x hx
  exact (disk hx (d := T.eval ord (P.slopeAt t q) x) (by rw [sub_self,norm_zero]; linarith [hx.positive])).strong.imp LT.lt.le LT.lt.le

end SmallSlope
end Hilbert16.Flags.Layout
