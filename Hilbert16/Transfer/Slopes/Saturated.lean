module

public import Hilbert16.Transfer.Slopes.Phases

@[expose] public section

/-! Saturation of the clock ratio. The conclusion also
applies to partially released units. -/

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


structure Saturated (t : Fin (n+1)) : Prop where
  lt : t < r
  dep : L.dep t
  split : L.coeff r - L.coeff P.s = L.coeff t

def shift (t : Fin (n+1)) (y : Y) := bg P.s y + bg t y - bg r y
def spinRate (t : Fin (n+1)) (u : Point n Y → ℂ) (x : Point n Y) :=
  u x*Complex.exp (P.shift t x.2) / x.1 t

omit [m.NeBot] in
lemma spinRate_at (t : Fin (n+1)) (u : Point n Y → ℂ) (x : β × ℂ) :
    T.eval ord (P.spinRate t u) x = T.eval ord u x * Complex.exp (P.shift t (ord x)) * Complex.exp (-T.logScale t x) := by
  rw [Complex.exp_neg]; rfl

variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord)
include ht h

omit [m.NeBot] in
theorem Saturated.equal : T.eval ord (P.spinRate t P.unit) =ᶠ[T.points 0 (T.zone 0)] T.eval ord P.slope := by
  filter_upwards [h.background] with x hx
  have ha := T.layer_sub (S := Finset.univ) (L.coeff r) (L.coeff P.s) x
  rw [ht.split] at ha
  have eq : P.shift t (ord x) - T.logScale t x = T.logScale P.s x - T.logScale r x := by
    rw [shift,T.log_rewrite ht.dep,T.log_rewrite P.dep,T.log_rewrite V.dep,hx _ ht.dep,hx _ V.dep,hx _ P.dep,ha]; ring
  rw [P.factor_at,P.spinRate_at,mul_assoc,← Complex.exp_add,← sub_eq_add_neg,eq,Complex.exp_sub]
  rfl

omit [m.NeBot] in
lemma Saturated.shift : ∀ᶠ x in T.points 0 (T.zone 0), |(P.shift t (ord x)).im| ≤ T.breadth t x/256 := by
  have hb (j) (hj : L.dep j) := h.imaginary hj t (by norm_num : (0:ℝ)<1/768)
  filter_upwards [hb _ V.dep,hb _ P.dep,hb _ ht.dep] with x h₁ h₂ h₃
  rw [SmallSlope.shift,Complex.sub_im,Complex.add_im]
  exact (abs_sub _ _).trans (by linarith [abs_add_le (bg P.s (ord x)).im (bg t (ord x)).im])

variable {u : Point n Y → ℂ} (hk : t ≤ i) (hi : i < r)
  (hu : PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t) (T.eval ord u) (P.σ/P.ρ))
include hk hi hu

theorem Saturated.spin : ∀ᶠ x in T.points 0 (T.annulus i),
    Grid.Spin (T.eval ord u x*Complex.exp (P.shift t (ord x))) (T.logScale t x) (T.breadth t x) := by
  have he := (T.annulus_zone i 0).trans (T.zone_le hk 0)
  refine hu.spin (div_pos P.slow P.rate) ?_ ((ht.shift h).filter_mono (he.trans (T.zone_le (Fin.zero_le _) 0)))
  have hv := he.trans (T.sectors 0 t)
  filter_upwards [T.breadth_pos hi 0 t,(T.here _ _).filter_mono hv] with x hp hz
  exact ⟨hp,hz.1.2.1,hz.1.2.2,(T.D x.1).phase_lower hz.1⟩

theorem Saturated.across : ∀ᶠ x in T.points 0 (T.annulus i),
    let c := T.eval ord (P.spinRate t u) x
    0 < |c.im| ∧ -‖c‖/8 < c.re ∧ T.breadth t x / 8 * ‖c‖ ≤ |c.im| := by
  filter_upwards [ht.spin h hk hi hu] with x hx
  rw [P.spinRate_at]
  have ha := hx.across
  have hv : 0 < ‖(T.eval ord u x*Complex.exp (P.shift t (ord x))) * Complex.exp (-T.logScale t x)‖ := by
    rw [norm_mul]; exact mul_pos hx.upos (norm_pos_iff.mpr (Complex.exp_ne_zero _))
  exact ⟨(mul_pos (by linarith [hx.pos]) hv).trans_le ha,hx.real,ha⟩

omit hk hi hu in
theorem Saturated.vertical (hp : PhaseLimit (T.points 0 (T.annulus t)) (T.breadth t) (T.eval ord u) (P.σ/P.ρ))
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in T.points 0 (T.collar t ε), Grid.vertical (T.eval ord (P.spinRate t u) x) := by
  have hv := T.collar_annulus t 0 he
  filter_upwards [(ht.spin h le_rfl ht.lt hp).filter_mono hv,T.collar_narrow t 0 he (by norm_num : (0:ℝ)<1/8)] with x hx hb
  rw [P.spinRate_at]
  apply hx.vertical
  rw [T.radial,mul_comm (1/8:ℝ)] at hb
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp hb

end SmallSlope
end Hilbert16.Flags.Layout

