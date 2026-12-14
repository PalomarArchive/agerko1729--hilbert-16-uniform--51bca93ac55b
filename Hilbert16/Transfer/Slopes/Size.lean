module

public import Hilbert16.Transfer.Slopes.Partial

@[expose] public section

/-! Size and angular margin of a partial clock ratio. -/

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


lemma shift_hol (t) : AnalyticOnNhd ℂ (P.shift t) J := fun _ hy =>
  ((V.analytic _ _ hy).add (V.analytic _ _ hy)).sub (V.analytic _ _ hy)

variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord)
  {u : Point n Y → ℂ} (hk : t ≤ i) (hi : i < r)
  (hu : PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t) (T.eval ord u) (P.σ/P.ρ))
include h hu

lemma spin_size : ∃ C ≥ (1:ℝ), ∀ᶠ x in T.points 0 (T.annulus i),
    1 ≤ C*(‖T.eval ord (P.spinRate t u) x‖*T.modulus t x) ∧
    ‖T.eval ord (P.spinRate t u) x‖*T.modulus t x ≤ C := by
  have hh := h.band.higher (Fin.zero_le i)
  obtain ⟨M,hM⟩ := (hh.compact.image_of_continuousOn ((P.shift_hol t).continuousOn.mono h.subset).norm).bddAbove
  let a := P.σ/P.ρ
  have ha : 0 < a := div_pos P.slow P.rate
  have hn : Tendsto (fun x => ‖T.eval ord u x‖) (T.points 0 (T.annulus i)) (𝓝 a) := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg (div_pos P.slow P.rate).le] using hu.value.norm
  let lo := a/2*Real.exp (-M)
  let w := 2*a*Real.exp M
  let C := max 1 (max lo⁻¹ w)
  have hp : 0 < lo := mul_pos (half_pos ha) (Real.exp_pos _)
  refine ⟨C,le_max_left _ _,?_⟩
  filter_upwards [hh.mem.filter_mono (T.annulus_zone _ _),hn.eventually_const_le (half_lt_self ha),
    hn.eventually_le_const (by linarith : a < 2*a)] with x hx hv hw
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans (hM (mem_image_of_mem _ hx)))
  have hz : ‖T.eval ord (P.spinRate t u) x‖*T.modulus t x =
      ‖T.eval ord u x‖*Real.exp (P.shift t (ord x)).re := by
    change ‖T.eval ord u x * Complex.exp (P.shift t (ord x))/T.Z t x‖ * _ = _
    rw [norm_div,norm_mul,Complex.norm_exp,← T.modulus_eq,div_mul_cancel₀]
    exact Real.exp_ne_zero _
  rw [hz]
  have hl : lo ≤ ‖T.eval ord u x‖*Real.exp (P.shift t (ord x)).re :=
    mul_le_mul hv (Real.exp_le_exp.mpr he.1) (Real.exp_pos _).le (norm_nonneg _)
  have hh' : ‖T.eval ord u x‖*Real.exp (P.shift t (ord x)).re ≤ w :=
    mul_le_mul hw (Real.exp_le_exp.mpr he.2) (Real.exp_pos _).le (by positivity)
  refine ⟨?_,hh'.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  rw [← inv_mul_cancel₀ hp.ne']
  exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hl hp.le (zero_le_one.trans (le_max_left _ _))

include hk

lemma spin_small : Tendsto (T.eval ord (P.spinRate t u)) (T.points 0 (T.annulus i)) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := spin_size h hu
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [((T.re_large t 0).eventually_gt_atTop (C/ε)).filter_mono
    ((T.annulus_zone _ _).trans (T.zone_le hk 0)),hC] with x hx hC
  rw [dist_zero_right]
  have ht : T.re t x ≤ T.modulus t x := by rw [T.modulus_eq]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  exact lt_of_mul_lt_mul_right (hC.2.trans_lt (by linarith [(div_lt_iff₀ he).mp (hx.trans_le ht)]))
    (show 0 ≤ T.modulus t x from (Real.exp_pos _).le)

include ht hi

lemma Saturated.margin : ∀ᶠ x in T.points 0 (T.annulus i),
    P.R.Margin (T.eval ord (P.spinRate t u) x) (T.breadth t x) := by
  have ha := ((spin_small h hk hu).norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/16)
  filter_upwards [ht.spin h hk hi hu,ha] with x hx ha
  rw [P.spinRate_at] at ha ⊢
  refine ⟨hx.pos,hx.short,?_,ha,hx.real_margin,hx.across⟩
  rw [norm_mul]
  exact mul_pos hx.upos (norm_pos_iff.mpr (Complex.exp_ne_zero _))

end SmallSlope
end Hilbert16.Flags.Layout
